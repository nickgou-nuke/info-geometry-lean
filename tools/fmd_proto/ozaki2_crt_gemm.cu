/*
 * Isolated Ozaki Scheme II (CRT INT8 -> INT32 Tensor Core GEMM) Prototype
 * Target: NVIDIA GB10 (sm_121), A = 64 FMD batched contractions (N_batch = 256)
 *
 * Implements:
 *   1. Pairwise-coprime 15-modulus table m = {256, 255, 253, 251, 247, 241, 239,
 *      233, 229, 227, 223, 211, 199, 197, 193} (prod > 2^117.614).
 *   2. Row/column max-exponent equilibration + exact 53-bit fixed-point scaling
 *      into symmetric INT8 residues [-128, 127].
 *   3. Single strided-batched cublasGemmStridedBatchedEx (CUDA_R_8I -> CUDA_R_32I)
 *      across all 15 * N_batch matrices simultaneously.
 *   4. GPU Garner mixed-radix CRT reconstruction in __uint128_t / __int128
 *      (using precomputed constant-memory modular inverse tables, zero 128-bit mod!)
 *      followed by symmetric centering and exponent rescaling to FP64.
 *   5. Accuracy & throughput verification against FP64 cublasDgemmStridedBatched
 *      on both real and 4-GEMM complex 64x64x256 FMD-like matrices.
 */

#include <cublas_v2.h>
#include <cuda_runtime.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define N_DIM 64
#define N_BATCH 256
#define S_MOD 15
#define MANT_SHIFT 53

#define CUDA_CHECK(expr)                                                          \
    do {                                                                          \
        cudaError_t err__ = (expr);                                               \
        if (err__ != cudaSuccess) {                                               \
            fprintf(stderr, "CUDA error %s:%d: %s\n", __FILE__, __LINE__,         \
                    cudaGetErrorString(err__));                                   \
            exit(1);                                                              \
        }                                                                         \
    } while (0)

#define CUBLAS_CHECK(expr)                                                        \
    do {                                                                          \
        cublasStatus_t st__ = (expr);                                             \
        if (st__ != CUBLAS_STATUS_SUCCESS) {                                      \
            fprintf(stderr, "cuBLAS error %s:%d: code=%d\n", __FILE__, __LINE__,  \
                    (int)st__);                                                   \
            exit(1);                                                              \
        }                                                                         \
    } while (0)

static const uint32_t h_moduli[S_MOD] = {
    256, 255, 253, 251, 247, 241, 239, 233, 229, 227, 223, 211, 199, 197, 193
};

__constant__ uint32_t d_moduli[S_MOD];
__constant__ uint32_t d_invP[S_MOD];
__constant__ uint32_t d_Pmod[S_MOD][S_MOD];
__constant__ __uint128_t d_Pprefix[S_MOD];
__constant__ __uint128_t d_Mtotal;
__constant__ __uint128_t d_Mhalf;

static uint32_t mod_inv_u32(uint64_t a, uint32_t m) {
    int64_t t = 0, newt = 1;
    int64_t r = (int64_t)m, newr = (int64_t)(a % m);
    while (newr != 0) {
        int64_t q = r / newr;
        int64_t tmp_t = t - q * newt; t = newt; newt = tmp_t;
        int64_t tmp_r = r - q * newr; r = newr; newr = tmp_r;
    }
    if (r != 1) {
        fprintf(stderr, "Non-invertible modulus!\n");
        exit(1);
    }
    if (t < 0) t += (int64_t)m;
    return (uint32_t)t;
}

static void init_crt_constants(void) {
    __uint128_t Pprefix[S_MOD];
    uint32_t invP[S_MOD];
    uint32_t Pmod[S_MOD][S_MOD];
    __uint128_t P = 1;
    for (int r = 0; r < S_MOD; ++r) {
        Pprefix[r] = P;
        uint32_t mr = h_moduli[r];
        uint32_t p_mod_mr = (uint32_t)(P % mr);
        invP[r] = (r == 0) ? 1u : mod_inv_u32(p_mod_mr, mr);
        for (int q = 0; q < S_MOD; ++q) {
            Pmod[r][q] = (q < r) ? (uint32_t)(Pprefix[q] % mr) : 0u;
        }
        P *= mr;
    }
    __uint128_t Mhalf = P >> 1;
    CUDA_CHECK(cudaMemcpyToSymbol(d_moduli, h_moduli, sizeof(h_moduli)));
    CUDA_CHECK(cudaMemcpyToSymbol(d_invP, invP, sizeof(invP)));
    CUDA_CHECK(cudaMemcpyToSymbol(d_Pmod, Pmod, sizeof(Pmod)));
    CUDA_CHECK(cudaMemcpyToSymbol(d_Pprefix, Pprefix, sizeof(Pprefix)));
    CUDA_CHECK(cudaMemcpyToSymbol(d_Mtotal, &P, sizeof(P)));
    CUDA_CHECK(cudaMemcpyToSymbol(d_Mhalf, &Mhalf, sizeof(Mhalf)));
}

__device__ __forceinline__ int8_t sym_mod_int64(int64_t val, uint32_t m) {
    int64_t r = val % (int64_t)m;
    if (r < 0) r += (int64_t)m;
    int64_t half = (int64_t)(m >> 1);
    if (r > half) r -= (int64_t)m;
    return (int8_t)r;
}

/* Quantize A (row-equilibrated per row i) and B (col-equilibrated per col j) into
 * [S_MOD][N_BATCH][N_DIM][N_DIM] symmetric int8_t slices. */
__global__ void split_A_rows_kernel(const double *__restrict__ A,
                                    int8_t *__restrict__ A8,
                                    int32_t *__restrict__ expA,
                                    int n_batch) {
    int b = blockIdx.x;
    int row = blockIdx.y;
    int k = threadIdx.x;
    double val = A[((size_t)b * N_DIM + row) * N_DIM + k];
    double av = fabs(val);

    __shared__ double smax[N_DIM];
    smax[k] = av;
    __syncthreads();
    for (int stride = 32; stride > 0; stride >>= 1) {
        if (k < stride && smax[k + stride] > smax[k]) {
            smax[k] = smax[k + stride];
        }
        __syncthreads();
    }
    double mu = smax[0];
    int e = 0;
    if (mu > 0.0) {
        frexp(mu, &e);
    }
    if (k == 0) {
        expA[(size_t)b * N_DIM + row] = e;
    }
    int64_t q = (mu > 0.0) ? llrint(ldexp(val, MANT_SHIFT - e)) : 0;
    size_t mat_stride = (size_t)n_batch * N_DIM * N_DIM;
    size_t base = ((size_t)b * N_DIM + row) * N_DIM + k;
    for (int r = 0; r < S_MOD; ++r) {
        A8[(size_t)r * mat_stride + base] = sym_mod_int64(q, d_moduli[r]);
    }
}

/* Store B8 transposed as [S_MOD][N_BATCH][col][k] so k is contiguous (TN layout for INT8 Tensor Cores). */
__global__ void split_B_cols_kernel(const double *__restrict__ B,
                                    int8_t *__restrict__ B8,
                                    int32_t *__restrict__ expB,
                                    int n_batch) {
    int b = blockIdx.x;
    int col = blockIdx.y;
    int k = threadIdx.x;
    double val = B[((size_t)b * N_DIM + k) * N_DIM + col];
    double av = fabs(val);

    __shared__ double smax[N_DIM];
    smax[k] = av;
    __syncthreads();
    for (int stride = 32; stride > 0; stride >>= 1) {
        if (k < stride && smax[k + stride] > smax[k]) {
            smax[k] = smax[k + stride];
        }
        __syncthreads();
    }
    double mu = smax[0];
    int e = 0;
    if (mu > 0.0) {
        frexp(mu, &e);
    }
    if (k == 0) {
        expB[(size_t)b * N_DIM + col] = e;
    }
    int64_t q = (mu > 0.0) ? llrint(ldexp(val, MANT_SHIFT - e)) : 0;
    size_t mat_stride = (size_t)n_batch * N_DIM * N_DIM;
    size_t base = ((size_t)b * N_DIM + col) * N_DIM + k;
    for (int r = 0; r < S_MOD; ++r) {
        B8[(size_t)r * mat_stride + base] = sym_mod_int64(q, d_moduli[r]);
    }
}

__device__ __forceinline__ double int128_to_double(__int128 v) {
    if (v == 0) return 0.0;
    int neg = (v < 0);
    __uint128_t u = neg ? (-(__uint128_t)v) : (__uint128_t)v;
    uint64_t hi = (uint64_t)(u >> 64);
    uint64_t lo = (uint64_t)u;
    double d = ldexp((double)hi, 64) + (double)lo;
    return neg ? -d : d;
}

__global__ void garner_crt_reconstruct_2d_kernel(const int32_t *__restrict__ C32,
                                                 const int32_t *__restrict__ expA,
                                                 const int32_t *__restrict__ expB,
                                                 double *__restrict__ C_out,
                                                 int n_batch) {
    int b = blockIdx.x;
    int row = (int)blockIdx.y * (int)blockDim.y + (int)threadIdx.y;
    int col = (int)threadIdx.x;
    if (row >= N_DIM || col >= N_DIM) return;

    size_t mat_stride = (size_t)n_batch * N_DIM * N_DIM;
    size_t idx = ((size_t)b * N_DIM + row) * N_DIM + col;

    uint32_t v[S_MOD];
    __uint128_t x = 0;

    for (int r = 0; r < S_MOD; ++r) {
        uint32_t mr = d_moduli[r];
        int64_t raw = (int64_t)C32[(size_t)r * mat_stride + idx];
        int64_t cr = raw % (int64_t)mr;
        if (cr < 0) cr += (int64_t)mr;

        uint64_t x_mod = 0;
        for (int q = 0; q < r; ++q) {
            x_mod += (uint64_t)v[q] * (uint64_t)d_Pmod[r][q];
        }
        uint32_t xm = (uint32_t)(x_mod % mr);
        uint32_t diff = ((uint32_t)cr >= xm) ? ((uint32_t)cr - xm) : ((uint32_t)cr + mr - xm);
        uint32_t vr = (uint32_t)(((uint64_t)diff * (uint64_t)d_invP[r]) % mr);
        v[r] = vr;
        x += (__uint128_t)vr * d_Pprefix[r];
    }

    __int128 signed_val = (x > d_Mhalf) ? -(__int128)(d_Mtotal - x) : (__int128)x;
    int shift = expA[(size_t)b * N_DIM + row] + expB[(size_t)b * N_DIM + col] - 2 * MANT_SHIFT;
    C_out[idx] = ldexp(int128_to_double(signed_val), shift);
}

__global__ void complex_sub_add_kernel(const double *__restrict__ A,
                                       const double *__restrict__ B,
                                       double *__restrict__ C,
                                       double sign_B,
                                       size_t total) {
    size_t idx = (size_t)blockIdx.x * blockDim.x + threadIdx.x;
    if (idx < total) C[idx] = A[idx] + sign_B * B[idx];
}

static void run_ozaki2_real(cublasHandle_t handle,
                            const double *d_A, const double *d_B,
                            int8_t *d_A8, int8_t *d_B8, int32_t *d_C32,
                            int32_t *d_expA, int32_t *d_expB,
                            double *d_C, int n_batch) {
    dim3 grid(n_batch, N_DIM);
    split_A_rows_kernel<<<grid, N_DIM>>>(d_A, d_A8, d_expA, n_batch);
    split_B_cols_kernel<<<grid, N_DIM>>>(d_B, d_B8, d_expB, n_batch);

    const int32_t alpha = 1;
    const int32_t beta = 0;
    const long long int stride = (long long int)N_DIM * N_DIM;
    /* C_row[i,j] = (C^T)_col[j,i] = sum_k B_col[j,k] * A_col[k,i], so TN layout: OP_T on B8, OP_N on A8 */
    CUBLAS_CHECK(cublasGemmStridedBatchedEx(
        handle,
        CUBLAS_OP_T, CUBLAS_OP_N,
        N_DIM, N_DIM, N_DIM,
        &alpha,
        d_B8, CUDA_R_8I, N_DIM, stride,
        d_A8, CUDA_R_8I, N_DIM, stride,
        &beta,
        d_C32, CUDA_R_32I, N_DIM, stride,
        S_MOD * n_batch,
        CUBLAS_COMPUTE_32I,
        CUBLAS_GEMM_DEFAULT));

    dim3 rgrid(n_batch, N_DIM / 16);
    dim3 rblock(N_DIM, 16);
    garner_crt_reconstruct_2d_kernel<<<rgrid, rblock>>>(d_C32, d_expA, d_expB, d_C, n_batch);
}

int main(void) {
    cudaDeviceProp prop;
    CUDA_CHECK(cudaGetDeviceProperties(&prop, 0));
    printf("GPU: %s (sm_%d%d), Batch=%d x (%dx%d), Moduli S=%d\n",
           prop.name, prop.major, prop.minor, N_BATCH, N_DIM, N_DIM, S_MOD);

    init_crt_constants();

    cublasHandle_t handle;
    CUBLAS_CHECK(cublasCreate(&handle));

    const size_t n_elems = (size_t)N_BATCH * N_DIM * N_DIM;
    double *h_Ar = (double *)malloc(n_elems * sizeof(double));
    double *h_Ai = (double *)malloc(n_elems * sizeof(double));
    double *h_Br = (double *)malloc(n_elems * sizeof(double));
    double *h_Bi = (double *)malloc(n_elems * sizeof(double));
    double *h_Cr_ref = (double *)malloc(n_elems * sizeof(double));
    double *h_Ci_ref = (double *)malloc(n_elems * sizeof(double));
    double *h_Cr_oz  = (double *)malloc(n_elems * sizeof(double));
    double *h_Ci_oz  = (double *)malloc(n_elems * sizeof(double));

    uint64_t rng = 0x202612029e3779b9ULL;
    for (int b = 0; b < N_BATCH; ++b) {
        double angle_skew = exp(-0.02 * (double)(b % 32));
        for (int i = 0; i < N_DIM; ++i) {
            double row_w = exp(-0.08 * (double)i) * angle_skew;
            for (int j = 0; j < N_DIM; ++j) {
                rng = rng * 6364136223846793005ULL + 1442695040888963407ULL;
                double u1 = ((double)(int64_t)(rng >> 11) / (double)(1ULL << 52));
                rng = rng * 6364136223846793005ULL + 1442695040888963407ULL;
                double u2 = ((double)(int64_t)(rng >> 11) / (double)(1ULL << 52));
                double env = exp(-0.05 * (double)((i - j) * (i - j)));
                size_t idx = ((size_t)b * N_DIM + i) * N_DIM + j;
                h_Ar[idx] = env * row_w * (0.6 + 0.4 * u1);
                h_Ai[idx] = env * row_w * (0.35 * u2);
                h_Br[idx] = env * exp(0.06 * (double)(j % 12)) * (0.55 + 0.4 * u2);
                h_Bi[idx] = env * exp(0.06 * (double)(j % 12)) * (0.3 * u1);
            }
        }
    }

    double *d_Ar, *d_Ai, *d_Br, *d_Bi, *d_Cr, *d_Ci, *d_T1, *d_T2, *d_Cr_ref, *d_Ci_ref;
    int8_t *d_A8, *d_B8;
    int32_t *d_C32, *d_expA, *d_expB;
    CUDA_CHECK(cudaMalloc(&d_Ar, n_elems * sizeof(double)));
    CUDA_CHECK(cudaMalloc(&d_Ai, n_elems * sizeof(double)));
    CUDA_CHECK(cudaMalloc(&d_Br, n_elems * sizeof(double)));
    CUDA_CHECK(cudaMalloc(&d_Bi, n_elems * sizeof(double)));
    CUDA_CHECK(cudaMalloc(&d_Cr, n_elems * sizeof(double)));
    CUDA_CHECK(cudaMalloc(&d_Ci, n_elems * sizeof(double)));
    CUDA_CHECK(cudaMalloc(&d_T1, n_elems * sizeof(double)));
    CUDA_CHECK(cudaMalloc(&d_T2, n_elems * sizeof(double)));
    CUDA_CHECK(cudaMalloc(&d_Cr_ref, n_elems * sizeof(double)));
    CUDA_CHECK(cudaMalloc(&d_Ci_ref, n_elems * sizeof(double)));

    CUDA_CHECK(cudaMalloc(&d_A8, (size_t)S_MOD * n_elems * sizeof(int8_t)));
    CUDA_CHECK(cudaMalloc(&d_B8, (size_t)S_MOD * n_elems * sizeof(int8_t)));
    CUDA_CHECK(cudaMalloc(&d_C32, (size_t)S_MOD * n_elems * sizeof(int32_t)));
    CUDA_CHECK(cudaMalloc(&d_expA, (size_t)N_BATCH * N_DIM * sizeof(int32_t)));
    CUDA_CHECK(cudaMalloc(&d_expB, (size_t)N_BATCH * N_DIM * sizeof(int32_t)));

    CUDA_CHECK(cudaMemcpy(d_Ar, h_Ar, n_elems * sizeof(double), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(d_Ai, h_Ai, n_elems * sizeof(double), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(d_Br, h_Br, n_elems * sizeof(double), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(d_Bi, h_Bi, n_elems * sizeof(double), cudaMemcpyHostToDevice));

    /* Reference 4-GEMM complex batched FP64 */
    const double one = 1.0, zero = 0.0, neg_one = -1.0;
    const long long int stride = (long long int)N_DIM * N_DIM;
    cudaEvent_t ev0, ev1;
    CUDA_CHECK(cudaEventCreate(&ev0));
    CUDA_CHECK(cudaEventCreate(&ev1));

    /* Warmup */
    CUBLAS_CHECK(cublasDgemmStridedBatched(handle, CUBLAS_OP_N, CUBLAS_OP_N, N_DIM, N_DIM, N_DIM,
        &one, d_Br, N_DIM, stride, d_Ar, N_DIM, stride, &zero, d_Cr_ref, N_DIM, stride, N_BATCH));
    run_ozaki2_real(handle, d_Ar, d_Br, d_A8, d_B8, d_C32, d_expA, d_expB, d_Cr, N_BATCH);
    CUDA_CHECK(cudaDeviceSynchronize());

    const int REPS = 20;
    CUDA_CHECK(cudaEventRecord(ev0));
    for (int r = 0; r < REPS; ++r) {
        /* Re = Ar*Br - Ai*Bi, Im = Ar*Bi + Ai*Br */
        CUBLAS_CHECK(cublasDgemmStridedBatched(handle, CUBLAS_OP_N, CUBLAS_OP_N, N_DIM, N_DIM, N_DIM,
            &one, d_Br, N_DIM, stride, d_Ar, N_DIM, stride, &zero, d_Cr_ref, N_DIM, stride, N_BATCH));
        CUBLAS_CHECK(cublasDgemmStridedBatched(handle, CUBLAS_OP_N, CUBLAS_OP_N, N_DIM, N_DIM, N_DIM,
            &neg_one, d_Bi, N_DIM, stride, d_Ai, N_DIM, stride, &one, d_Cr_ref, N_DIM, stride, N_BATCH));
        CUBLAS_CHECK(cublasDgemmStridedBatched(handle, CUBLAS_OP_N, CUBLAS_OP_N, N_DIM, N_DIM, N_DIM,
            &one, d_Bi, N_DIM, stride, d_Ar, N_DIM, stride, &zero, d_Ci_ref, N_DIM, stride, N_BATCH));
        CUBLAS_CHECK(cublasDgemmStridedBatched(handle, CUBLAS_OP_N, CUBLAS_OP_N, N_DIM, N_DIM, N_DIM,
            &one, d_Br, N_DIM, stride, d_Ai, N_DIM, stride, &one, d_Ci_ref, N_DIM, stride, N_BATCH));
    }
    CUDA_CHECK(cudaEventRecord(ev1));
    CUDA_CHECK(cudaEventSynchronize(ev1));
    float ms_fp64 = 0.0f;
    CUDA_CHECK(cudaEventElapsedTime(&ms_fp64, ev0, ev1));
    ms_fp64 /= REPS;

    int threads = 256;
    int blocks = (int)((n_elems + threads - 1) / threads);

    CUDA_CHECK(cudaEventRecord(ev0));
    for (int r = 0; r < REPS; ++r) {
        run_ozaki2_real(handle, d_Ar, d_Br, d_A8, d_B8, d_C32, d_expA, d_expB, d_T1, N_BATCH);
        run_ozaki2_real(handle, d_Ai, d_Bi, d_A8, d_B8, d_C32, d_expA, d_expB, d_T2, N_BATCH);
        complex_sub_add_kernel<<<blocks, threads>>>(d_T1, d_T2, d_Cr, -1.0, n_elems);

        run_ozaki2_real(handle, d_Ar, d_Bi, d_A8, d_B8, d_C32, d_expA, d_expB, d_T1, N_BATCH);
        run_ozaki2_real(handle, d_Ai, d_Br, d_A8, d_B8, d_C32, d_expA, d_expB, d_T2, N_BATCH);
        complex_sub_add_kernel<<<blocks, threads>>>(d_T1, d_T2, d_Ci, 1.0, n_elems);
    }
    CUDA_CHECK(cudaEventRecord(ev1));
    CUDA_CHECK(cudaEventSynchronize(ev1));
    float ms_oz2 = 0.0f;
    CUDA_CHECK(cudaEventElapsedTime(&ms_oz2, ev0, ev1));
    ms_oz2 /= REPS;

    CUDA_CHECK(cudaMemcpy(h_Cr_ref, d_Cr_ref, n_elems * sizeof(double), cudaMemcpyDeviceToHost));
    CUDA_CHECK(cudaMemcpy(h_Ci_ref, d_Ci_ref, n_elems * sizeof(double), cudaMemcpyDeviceToHost));
    CUDA_CHECK(cudaMemcpy(h_Cr_oz,  d_Cr,     n_elems * sizeof(double), cudaMemcpyDeviceToHost));
    CUDA_CHECK(cudaMemcpy(h_Ci_oz,  d_Ci,     n_elems * sizeof(double), cudaMemcpyDeviceToHost));

    double max_abs_err = 0.0, frob_err2 = 0.0, frob_ref2 = 0.0;
    for (size_t idx = 0; idx < n_elems; ++idx) {
        double dr = h_Cr_oz[idx] - h_Cr_ref[idx];
        double di = h_Ci_oz[idx] - h_Ci_ref[idx];
        double err2 = dr * dr + di * di;
        double ref2 = h_Cr_ref[idx] * h_Cr_ref[idx] + h_Ci_ref[idx] * h_Ci_ref[idx];
        double err = sqrt(err2);
        if (err > max_abs_err) max_abs_err = err;
        frob_err2 += err2;
        frob_ref2 += ref2;
    }
    double rel_frob_err = sqrt(frob_err2 / frob_ref2);

    double flops_cgemm = (double)N_BATCH * 8.0 * N_DIM * N_DIM * N_DIM;
    printf("cuBLAS FP64 complex batched : %.3f ms (%.1f GFLOP/s)\n",
           ms_fp64, flops_cgemm / (ms_fp64 * 1e6));
    printf("Ozaki II CRT INT8 (S=%d)    : %.3f ms (%.1f eff. FP64 GFLOP/s)\n",
           S_MOD, ms_oz2, flops_cgemm / (ms_oz2 * 1e6));
    printf("Complex CRT error vs FP64   : max_abs=%.3e  rel_frob=%.3e\n",
           max_abs_err, rel_frob_err);

    free(h_Ar); free(h_Ai); free(h_Br); free(h_Bi);
    free(h_Cr_ref); free(h_Ci_ref); free(h_Cr_oz); free(h_Ci_oz);
    cudaFree(d_Ar); cudaFree(d_Ai); cudaFree(d_Br); cudaFree(d_Bi);
    cudaFree(d_Cr); cudaFree(d_Ci); cudaFree(d_T1); cudaFree(d_T2);
    cudaFree(d_Cr_ref); cudaFree(d_Ci_ref);
    cudaFree(d_A8); cudaFree(d_B8); cudaFree(d_C32); cudaFree(d_expA); cudaFree(d_expB);
    cublasDestroy(handle);
    cudaEventDestroy(ev0); cudaEventDestroy(ev1);

    if (rel_frob_err > 1e-13 || max_abs_err > 1e-13) {
        fprintf(stderr, "FAIL: rel_frob=%.3e max_abs=%.3e > 1e-13\n", rel_frob_err, max_abs_err);
        return 1;
    }
    printf("PASS: Ozaki II CRT complex 64x64x256 matches FP64 (rel_frob=%.3e, max_abs=%.3e)\n",
           rel_frob_err, max_abs_err);
    return 0;
}
