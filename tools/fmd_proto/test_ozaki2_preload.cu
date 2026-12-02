#include <cublas_v2.h>
#include <cuda_runtime.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define CUDA_CHECK(expr)                                                  \
    do {                                                                  \
        cudaError_t err__ = (expr);                                       \
        if (err__ != cudaSuccess) {                                       \
            fprintf(stderr, "CUDA error %s:%d: %s\n", __FILE__, __LINE__, \
                    cudaGetErrorString(err__));                           \
            exit(1);                                                      \
        }                                                                 \
    } while (0)

#define CUBLAS_CHECK(expr)                                                \
    do {                                                                  \
        cublasStatus_t st__ = (expr);                                     \
        if (st__ != CUBLAS_STATUS_SUCCESS) {                              \
            fprintf(stderr, "cuBLAS error %s:%d: code=%d\n", __FILE__,    \
                    __LINE__, (int)st__);                                 \
            exit(1);                                                      \
        }                                                                 \
    } while (0)

static double prng_next(uint64_t *rng) {
    *rng = (*rng) * 6364136223846793005ULL + 1442695040888963407ULL;
    return (double)(int64_t)((*rng) >> 11) / (double)(1ULL << 52);
}

static void cpu_dgemm_ref(
    cublasOperation_t ta, cublasOperation_t tb,
    int M, int N, int K,
    double alpha, const double *A, int lda,
    const double *B, int ldb,
    double beta, double *C, int ldc) {
    for (int j = 0; j < N; ++j) {
        for (int i = 0; i < M; ++i) {
            double acc = 0.0;
            for (int k = 0; k < K; ++k) {
                double av = (ta == CUBLAS_OP_N) ? A[i + (size_t)k * lda] : A[k + (size_t)i * lda];
                double bv = (tb == CUBLAS_OP_N) ? B[k + (size_t)j * ldb] : B[j + (size_t)k * ldb];
                acc += av * bv;
            }
            size_t cidx = i + (size_t)j * ldc;
            double old = (beta == 0.0) ? 0.0 : beta * C[cidx];
            C[cidx] = alpha * acc + old;
        }
    }
}

static void cpu_zgemm_ref(
    cublasOperation_t ta, cublasOperation_t tb,
    int M, int N, int K,
    cuDoubleComplex alpha, const cuDoubleComplex *A, int lda,
    const cuDoubleComplex *B, int ldb,
    cuDoubleComplex beta, cuDoubleComplex *C, int ldc) {
    for (int j = 0; j < N; ++j) {
        for (int i = 0; i < M; ++i) {
            double ar = 0.0, ai = 0.0;
            for (int k = 0; k < K; ++k) {
                cuDoubleComplex a = (ta == CUBLAS_OP_N) ? A[i + (size_t)k * lda] : A[k + (size_t)i * lda];
                cuDoubleComplex b = (tb == CUBLAS_OP_N) ? B[k + (size_t)j * ldb] : B[j + (size_t)k * ldb];
                if (ta == CUBLAS_OP_C) a.y = -a.y;
                if (tb == CUBLAS_OP_C) b.y = -b.y;
                ar += a.x * b.x - a.y * b.y;
                ai += a.x * b.y + a.y * b.x;
            }
            double vr = alpha.x * ar - alpha.y * ai;
            double vi = alpha.x * ai + alpha.y * ar;
            size_t cidx = i + (size_t)j * ldc;
            if (beta.x != 0.0 || beta.y != 0.0) {
                cuDoubleComplex c0 = C[cidx];
                vr += beta.x * c0.x - beta.y * c0.y;
                vi += beta.x * c0.y + beta.y * c0.x;
            }
            C[cidx] = make_cuDoubleComplex(vr, vi);
        }
    }
}

static int check_real(const char *tag, const double *got, const double *ref,
                      int M, int N, int ldc, long long int strideC, int batch) {
    double max_abs = 0.0, frob_err2 = 0.0, frob_ref2 = 0.0;
    for (int b = 0; b < batch; ++b) {
        for (int j = 0; j < N; ++j) {
            for (int i = 0; i < M; ++i) {
                size_t idx = (size_t)b * (size_t)strideC + (size_t)j * (size_t)ldc + (size_t)i;
                double d = got[idx] - ref[idx];
                double r = ref[idx];
                if (fabs(d) > max_abs) max_abs = fabs(d);
                frob_err2 += d * d;
                frob_ref2 += r * r;
            }
        }
    }
    double rel_frob = sqrt(frob_err2 / (frob_ref2 > 0.0 ? frob_ref2 : 1.0));
    int ok = (rel_frob < 1e-13 && max_abs < 1e-12);
    printf("[%s] %-36s max_abs=%.3e  rel_frob=%.3e\n",
           ok ? "PASS" : "FAIL", tag, max_abs, rel_frob);
    return ok ? 0 : 1;
}

static int check_complex(const char *tag, const cuDoubleComplex *got, const cuDoubleComplex *ref,
                         int M, int N, int ldc, long long int strideC, int batch) {
    double max_abs = 0.0, frob_err2 = 0.0, frob_ref2 = 0.0;
    for (int b = 0; b < batch; ++b) {
        for (int j = 0; j < N; ++j) {
            for (int i = 0; i < M; ++i) {
                size_t idx = (size_t)b * (size_t)strideC + (size_t)j * (size_t)ldc + (size_t)i;
                double dr = got[idx].x - ref[idx].x;
                double di = got[idx].y - ref[idx].y;
                double e2 = dr * dr + di * di;
                double r2 = ref[idx].x * ref[idx].x + ref[idx].y * ref[idx].y;
                double e = sqrt(e2);
                if (e > max_abs) max_abs = e;
                frob_err2 += e2;
                frob_ref2 += r2;
            }
        }
    }
    double rel_frob = sqrt(frob_err2 / (frob_ref2 > 0.0 ? frob_ref2 : 1.0));
    int ok = (rel_frob < 1e-13 && max_abs < 1e-12);
    printf("[%s] %-36s max_abs=%.3e  rel_frob=%.3e\n",
           ok ? "PASS" : "FAIL", tag, max_abs, rel_frob);
    return ok ? 0 : 1;
}

int main(void) {
    cublasHandle_t handle;
    CUBLAS_CHECK(cublasCreate(&handle));

    uint64_t rng = 0x517cc1b727220a95ULL;
    int fails = 0;

    /* 1. Rectangular non-multiple-of-16 cublasDgemm with T/N + alpha/beta */
    {
        const int M = 67, N = 53, K = 71;
        const int lda = K + 5, ldb = K + 3, ldc = M + 7;
        double *hA = (double *)calloc((size_t)lda * M, sizeof(double));
        double *hB = (double *)calloc((size_t)ldb * N, sizeof(double));
        double *hC0 = (double *)calloc((size_t)ldc * N, sizeof(double));
        double *hC_ref = (double *)calloc((size_t)ldc * N, sizeof(double));
        double *hC_got = (double *)calloc((size_t)ldc * N, sizeof(double));
        for (int j = 0; j < M; ++j)
            for (int i = 0; i < K; ++i)
                hA[i + (size_t)j * lda] = exp(-0.02 * i) * (0.4 + 0.6 * prng_next(&rng));
        for (int j = 0; j < N; ++j)
            for (int i = 0; i < K; ++i)
                hB[i + (size_t)j * ldb] = exp(0.015 * (j % 16)) * (0.5 + 0.5 * prng_next(&rng));
        for (int j = 0; j < N; ++j)
            for (int i = 0; i < M; ++i) {
                hC0[i + (size_t)j * ldc] = 0.25 * prng_next(&rng);
                hC_ref[i + (size_t)j * ldc] = hC0[i + (size_t)j * ldc];
            }
        double alpha = 1.375, beta = -0.625;
        cpu_dgemm_ref(CUBLAS_OP_T, CUBLAS_OP_N, M, N, K, alpha, hA, lda, hB, ldb, beta, hC_ref, ldc);

        double *dA, *dB, *dC;
        CUDA_CHECK(cudaMalloc(&dA, (size_t)lda * M * sizeof(double)));
        CUDA_CHECK(cudaMalloc(&dB, (size_t)ldb * N * sizeof(double)));
        CUDA_CHECK(cudaMalloc(&dC, (size_t)ldc * N * sizeof(double)));
        CUDA_CHECK(cudaMemcpy(dA, hA, (size_t)lda * M * sizeof(double), cudaMemcpyHostToDevice));
        CUDA_CHECK(cudaMemcpy(dB, hB, (size_t)ldb * N * sizeof(double), cudaMemcpyHostToDevice));
        CUDA_CHECK(cudaMemcpy(dC, hC0, (size_t)ldc * N * sizeof(double), cudaMemcpyHostToDevice));

        CUBLAS_CHECK(cublasDgemm(handle, CUBLAS_OP_T, CUBLAS_OP_N, M, N, K,
                                 &alpha, dA, lda, dB, ldb, &beta, dC, ldc));
        CUDA_CHECK(cudaMemcpy(hC_got, dC, (size_t)ldc * N * sizeof(double), cudaMemcpyDeviceToHost));
        fails += check_real("cublasDgemm(T,N,67x53x71)", hC_got, hC_ref, M, N, ldc, 0, 1);

        cudaFree(dA); cudaFree(dB); cudaFree(dC);
        free(hA); free(hB); free(hC0); free(hC_ref); free(hC_got);
    }

    /* 2. Batched FMD-like cublasDgemmStridedBatched (64x64x64, batch=256) */
    {
        const int M = 64, N = 64, K = 64, B = 256;
        const long long int stride = (long long int)M * N;
        size_t tot = (size_t)B * M * N;
        double *hA = (double *)malloc(tot * sizeof(double));
        double *hB = (double *)malloc(tot * sizeof(double));
        double *hC_ref = (double *)calloc(tot, sizeof(double));
        double *hC_got = (double *)calloc(tot, sizeof(double));
        for (int b = 0; b < B; ++b) {
            for (size_t k = 0; k < (size_t)M * N; ++k) {
                hA[(size_t)b * stride + k] = (0.5 + 0.5 * prng_next(&rng));
                hB[(size_t)b * stride + k] = (0.5 + 0.5 * prng_next(&rng));
            }
            cpu_dgemm_ref(CUBLAS_OP_N, CUBLAS_OP_T, M, N, K, 1.0,
                          hA + (size_t)b * stride, M, hB + (size_t)b * stride, N,
                          0.0, hC_ref + (size_t)b * stride, M);
        }
        double *dA, *dB, *dC;
        CUDA_CHECK(cudaMalloc(&dA, tot * sizeof(double)));
        CUDA_CHECK(cudaMalloc(&dB, tot * sizeof(double)));
        CUDA_CHECK(cudaMalloc(&dC, tot * sizeof(double)));
        CUDA_CHECK(cudaMemcpy(dA, hA, tot * sizeof(double), cudaMemcpyHostToDevice));
        CUDA_CHECK(cudaMemcpy(dB, hB, tot * sizeof(double), cudaMemcpyHostToDevice));
        double one = 1.0, zero = 0.0;
        CUBLAS_CHECK(cublasDgemmStridedBatched(handle, CUBLAS_OP_N, CUBLAS_OP_T, M, N, K,
                                               &one, dA, M, stride, dB, N, stride,
                                               &zero, dC, M, stride, B));
        CUDA_CHECK(cudaMemcpy(hC_got, dC, tot * sizeof(double), cudaMemcpyDeviceToHost));
        fails += check_real("cublasDgemmStridedBatched(64x64x256)", hC_got, hC_ref, M, N, M, stride, B);
        cudaFree(dA); cudaFree(dB); cudaFree(dC);
        free(hA); free(hB); free(hC_ref); free(hC_got);
    }

    /* 3. Complex cublasZgemm with CUBLAS_OP_C and CUBLAS_OP_N (67x53x71) */
    {
        const int M = 67, N = 53, K = 71;
        const int lda = K + 2, ldb = K + 4, ldc = M + 3;
        cuDoubleComplex *hA = (cuDoubleComplex *)calloc((size_t)lda * M, sizeof(cuDoubleComplex));
        cuDoubleComplex *hB = (cuDoubleComplex *)calloc((size_t)ldb * N, sizeof(cuDoubleComplex));
        cuDoubleComplex *hC0 = (cuDoubleComplex *)calloc((size_t)ldc * N, sizeof(cuDoubleComplex));
        cuDoubleComplex *hC_ref = (cuDoubleComplex *)calloc((size_t)ldc * N, sizeof(cuDoubleComplex));
        cuDoubleComplex *hC_got = (cuDoubleComplex *)calloc((size_t)ldc * N, sizeof(cuDoubleComplex));
        for (int j = 0; j < M; ++j)
            for (int i = 0; i < K; ++i)
                hA[i + (size_t)j * lda] = make_cuDoubleComplex(0.6 * prng_next(&rng), -0.4 * prng_next(&rng));
        for (int j = 0; j < N; ++j)
            for (int i = 0; i < K; ++i)
                hB[i + (size_t)j * ldb] = make_cuDoubleComplex(0.5 * prng_next(&rng), 0.35 * prng_next(&rng));
        for (int j = 0; j < N; ++j)
            for (int i = 0; i < M; ++i) {
                hC0[i + (size_t)j * ldc] = make_cuDoubleComplex(0.1 * prng_next(&rng), 0.1 * prng_next(&rng));
                hC_ref[i + (size_t)j * ldc] = hC0[i + (size_t)j * ldc];
            }
        cuDoubleComplex alpha = make_cuDoubleComplex(0.75, -0.5);
        cuDoubleComplex beta = make_cuDoubleComplex(0.25, 0.125);
        cpu_zgemm_ref(CUBLAS_OP_C, CUBLAS_OP_N, M, N, K, alpha, hA, lda, hB, ldb, beta, hC_ref, ldc);

        cuDoubleComplex *dA, *dB, *dC;
        CUDA_CHECK(cudaMalloc(&dA, (size_t)lda * M * sizeof(cuDoubleComplex)));
        CUDA_CHECK(cudaMalloc(&dB, (size_t)ldb * N * sizeof(cuDoubleComplex)));
        CUDA_CHECK(cudaMalloc(&dC, (size_t)ldc * N * sizeof(cuDoubleComplex)));
        CUDA_CHECK(cudaMemcpy(dA, hA, (size_t)lda * M * sizeof(cuDoubleComplex), cudaMemcpyHostToDevice));
        CUDA_CHECK(cudaMemcpy(dB, hB, (size_t)ldb * N * sizeof(cuDoubleComplex), cudaMemcpyHostToDevice));
        CUDA_CHECK(cudaMemcpy(dC, hC0, (size_t)ldc * N * sizeof(cuDoubleComplex), cudaMemcpyHostToDevice));
        CUBLAS_CHECK(cublasZgemm(handle, CUBLAS_OP_C, CUBLAS_OP_N, M, N, K,
                                 &alpha, dA, lda, dB, ldb, &beta, dC, ldc));
        CUDA_CHECK(cudaMemcpy(hC_got, dC, (size_t)ldc * N * sizeof(cuDoubleComplex), cudaMemcpyDeviceToHost));
        fails += check_complex("cublasZgemm(C,N,67x53x71)", hC_got, hC_ref, M, N, ldc, 0, 1);
        cudaFree(dA); cudaFree(dB); cudaFree(dC);
        free(hA); free(hB); free(hC0); free(hC_ref); free(hC_got);
    }

    /* 4. Batched complex cublasZgemmStridedBatched (64x64x128) */
    {
        const int M = 64, N = 64, K = 64, B = 128;
        const long long int stride = (long long int)M * N;
        size_t tot = (size_t)B * M * N;
        cuDoubleComplex *hA = (cuDoubleComplex *)malloc(tot * sizeof(cuDoubleComplex));
        cuDoubleComplex *hB = (cuDoubleComplex *)malloc(tot * sizeof(cuDoubleComplex));
        cuDoubleComplex *hC_ref = (cuDoubleComplex *)calloc(tot, sizeof(cuDoubleComplex));
        cuDoubleComplex *hC_got = (cuDoubleComplex *)calloc(tot, sizeof(cuDoubleComplex));
        cuDoubleComplex alpha = make_cuDoubleComplex(1.0, 0.0);
        cuDoubleComplex beta = make_cuDoubleComplex(0.0, 0.0);
        for (int b = 0; b < B; ++b) {
            for (size_t k = 0; k < (size_t)M * N; ++k) {
                hA[(size_t)b * stride + k] = make_cuDoubleComplex(0.5 * prng_next(&rng), 0.3 * prng_next(&rng));
                hB[(size_t)b * stride + k] = make_cuDoubleComplex(0.4 * prng_next(&rng), -0.25 * prng_next(&rng));
            }
            cpu_zgemm_ref(CUBLAS_OP_N, CUBLAS_OP_C, M, N, K, alpha,
                          hA + (size_t)b * stride, M, hB + (size_t)b * stride, N,
                          beta, hC_ref + (size_t)b * stride, M);
        }
        cuDoubleComplex *dA, *dB, *dC;
        CUDA_CHECK(cudaMalloc(&dA, tot * sizeof(cuDoubleComplex)));
        CUDA_CHECK(cudaMalloc(&dB, tot * sizeof(cuDoubleComplex)));
        CUDA_CHECK(cudaMalloc(&dC, tot * sizeof(cuDoubleComplex)));
        CUDA_CHECK(cudaMemcpy(dA, hA, tot * sizeof(cuDoubleComplex), cudaMemcpyHostToDevice));
        CUDA_CHECK(cudaMemcpy(dB, hB, tot * sizeof(cuDoubleComplex), cudaMemcpyHostToDevice));
        CUBLAS_CHECK(cublasZgemmStridedBatched(handle, CUBLAS_OP_N, CUBLAS_OP_C, M, N, K,
                                               &alpha, dA, M, stride, dB, N, stride,
                                               &beta, dC, M, stride, B));
        CUDA_CHECK(cudaMemcpy(hC_got, dC, tot * sizeof(cuDoubleComplex), cudaMemcpyDeviceToHost));
        fails += check_complex("cublasZgemmStridedBatched(N,C,64x64x128)",
                               hC_got, hC_ref, M, N, M, stride, B);
        cudaFree(dA); cudaFree(dB); cudaFree(dC);
        free(hA); free(hB); free(hC_ref); free(hC_got);
    }

    /* 5. cublasGemmEx (FP64, 48x40x52, N/T) */
    {
        const int M = 48, N = 40, K = 52;
        double *hA = (double *)malloc((size_t)M * K * sizeof(double));
        double *hB = (double *)malloc((size_t)N * K * sizeof(double));
        double *hC_ref = (double *)calloc((size_t)M * N, sizeof(double));
        double *hC_got = (double *)calloc((size_t)M * N, sizeof(double));
        for (size_t i = 0; i < (size_t)M * K; ++i) hA[i] = 0.3 + 0.6 * prng_next(&rng);
        for (size_t i = 0; i < (size_t)N * K; ++i) hB[i] = 0.4 + 0.5 * prng_next(&rng);
        cpu_dgemm_ref(CUBLAS_OP_N, CUBLAS_OP_T, M, N, K, 1.0, hA, M, hB, N, 0.0, hC_ref, M);

        double *dA, *dB, *dC;
        CUDA_CHECK(cudaMalloc(&dA, (size_t)M * K * sizeof(double)));
        CUDA_CHECK(cudaMalloc(&dB, (size_t)N * K * sizeof(double)));
        CUDA_CHECK(cudaMalloc(&dC, (size_t)M * N * sizeof(double)));
        CUDA_CHECK(cudaMemcpy(dA, hA, (size_t)M * K * sizeof(double), cudaMemcpyHostToDevice));
        CUDA_CHECK(cudaMemcpy(dB, hB, (size_t)N * K * sizeof(double), cudaMemcpyHostToDevice));
        double one = 1.0, zero = 0.0;
        CUBLAS_CHECK(cublasGemmEx(
            handle, CUBLAS_OP_N, CUBLAS_OP_T, M, N, K,
            &one, dA, CUDA_R_64F, M, dB, CUDA_R_64F, N,
            &zero, dC, CUDA_R_64F, M, CUBLAS_COMPUTE_64F, CUBLAS_GEMM_DEFAULT));
        CUDA_CHECK(cudaMemcpy(hC_got, dC, (size_t)M * N * sizeof(double), cudaMemcpyDeviceToHost));
        fails += check_real("cublasGemmEx(F64,N,T,48x40x52)", hC_got, hC_ref, M, N, M, 0, 1);
        cudaFree(dA); cudaFree(dB); cudaFree(dC);
        free(hA); free(hB); free(hC_ref); free(hC_got);
    }

    /* 6. cublasGemmStridedBatchedEx (C64, 32x32x48 x 16) */
    {
        const int M = 32, N = 32, K = 48, B = 16;
        const long long int stA = (long long int)M * K;
        const long long int stB = (long long int)K * N;
        const long long int stC = (long long int)M * N;
        cuDoubleComplex *hA = (cuDoubleComplex *)malloc((size_t)B * stA * sizeof(cuDoubleComplex));
        cuDoubleComplex *hB = (cuDoubleComplex *)malloc((size_t)B * stB * sizeof(cuDoubleComplex));
        cuDoubleComplex *hC_ref = (cuDoubleComplex *)calloc((size_t)B * stC, sizeof(cuDoubleComplex));
        cuDoubleComplex *hC_got = (cuDoubleComplex *)calloc((size_t)B * stC, sizeof(cuDoubleComplex));
        cuDoubleComplex one = make_cuDoubleComplex(1.0, 0.0);
        cuDoubleComplex zero = make_cuDoubleComplex(0.0, 0.0);
        for (int b = 0; b < B; ++b) {
            for (long long int i = 0; i < stA; ++i)
                hA[b * stA + i] = make_cuDoubleComplex(0.4 * prng_next(&rng), -0.3 * prng_next(&rng));
            for (long long int i = 0; i < stB; ++i)
                hB[b * stB + i] = make_cuDoubleComplex(0.5 * prng_next(&rng), 0.25 * prng_next(&rng));
            cpu_zgemm_ref(CUBLAS_OP_N, CUBLAS_OP_N, M, N, K, one,
                          hA + b * stA, M, hB + b * stB, K, zero, hC_ref + b * stC, M);
        }
        cuDoubleComplex *dA, *dB, *dC;
        CUDA_CHECK(cudaMalloc(&dA, (size_t)B * stA * sizeof(cuDoubleComplex)));
        CUDA_CHECK(cudaMalloc(&dB, (size_t)B * stB * sizeof(cuDoubleComplex)));
        CUDA_CHECK(cudaMalloc(&dC, (size_t)B * stC * sizeof(cuDoubleComplex)));
        CUDA_CHECK(cudaMemcpy(dA, hA, (size_t)B * stA * sizeof(cuDoubleComplex), cudaMemcpyHostToDevice));
        CUDA_CHECK(cudaMemcpy(dB, hB, (size_t)B * stB * sizeof(cuDoubleComplex), cudaMemcpyHostToDevice));
        CUBLAS_CHECK(cublasGemmStridedBatchedEx(
            handle, CUBLAS_OP_N, CUBLAS_OP_N, M, N, K,
            &one, dA, CUDA_C_64F, M, stA, dB, CUDA_C_64F, K, stB,
            &zero, dC, CUDA_C_64F, M, stC, B, CUBLAS_COMPUTE_64F, CUBLAS_GEMM_DEFAULT));
        CUDA_CHECK(cudaMemcpy(hC_got, dC, (size_t)B * stC * sizeof(cuDoubleComplex), cudaMemcpyDeviceToHost));
        fails += check_complex("cublasGemmStridedBatchedEx(C64,32x32x48x16)",
                               hC_got, hC_ref, M, N, M, stC, B);
        cudaFree(dA); cudaFree(dB); cudaFree(dC);
        free(hA); free(hB); free(hC_ref); free(hC_got);
    }

    cublasDestroy(handle);
    printf("SUMMARY: fails=%d\n", fails);
    return fails ? 1 : 0;
}
