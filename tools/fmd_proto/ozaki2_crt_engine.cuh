#ifndef OZAKI2_CRT_ENGINE_CUH
#define OZAKI2_CRT_ENGINE_CUH

#include <cublas_v2.h>
#include <cuda_runtime.h>
#include <math.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

namespace ozaki2 {

static constexpr int MAX_MODULI = 16;
static constexpr int MANT_SHIFT = 53;

static const uint32_t kHostModuli[MAX_MODULI] = {
    256, 255, 253, 251, 247, 241, 239, 233,
    229, 227, 223, 211, 199, 197, 193, 191
};

__constant__ uint32_t c_moduli[MAX_MODULI];
__constant__ uint64_t c_barrett_mu[MAX_MODULI];
__constant__ uint32_t c_barrett_mu32[MAX_MODULI];
/* Ceiling reciprocal used only by the bounded seven-byte __dp4a path. */
__constant__ uint32_t c_dp4a_mu32_ceil[MAX_MODULI];
__constant__ uint32_t c_dp4a_wlo[MAX_MODULI];
__constant__ uint32_t c_dp4a_whi[MAX_MODULI];
__constant__ uint32_t c_invP[MAX_MODULI];
__constant__ uint32_t c_Pmod[MAX_MODULI][MAX_MODULI];
__constant__ __uint128_t c_Pprefix[MAX_MODULI];
__constant__ __uint128_t c_Mtotal[2]; /* index 0 -> S=15, index 1 -> S=16 */
__constant__ __uint128_t c_Mhalf[2];

typedef cublasStatus_t (*cublasGemmStridedBatchedExFn)(
    cublasHandle_t, cublasOperation_t, cublasOperation_t,
    int, int, int, const void *,
    const void *, cudaDataType, int, long long int,
    const void *, cudaDataType, int, long long int,
    const void *,
    void *, cudaDataType, int, long long int,
    int, cublasComputeType_t, cublasGemmAlgo_t);

struct EngineState {
    pthread_mutex_t mu = PTHREAD_MUTEX_INITIALIZER;
    bool constants_inited = false;

    int8_t *d_A8 = nullptr;
    int8_t *d_B8 = nullptr;
    int32_t *d_C32 = nullptr;
    int32_t *d_expA = nullptr;
    int32_t *d_expB = nullptr;
    double *d_tmpC = nullptr;

    size_t cap_A8 = 0;
    size_t cap_B8 = 0;
    size_t cap_C32 = 0;
    size_t cap_expA = 0;
    size_t cap_expB = 0;
    size_t cap_tmpC = 0;
};

inline EngineState &get_state() {
    static EngineState st;
    return st;
}

inline uint32_t mod_inv_u32(uint64_t a, uint32_t m) {
    int64_t t = 0, newt = 1;
    int64_t r = (int64_t)m, newr = (int64_t)(a % m);
    while (newr != 0) {
        int64_t q = r / newr;
        int64_t tmp_t = t - q * newt; t = newt; newt = tmp_t;
        int64_t tmp_r = r - q * newr; r = newr; newr = tmp_r;
    }
    if (r != 1) {
        fprintf(stderr, "[ozaki2] non-invertible modulus!\n");
        abort();
    }
    if (t < 0) t += (int64_t)m;
    return (uint32_t)t;
}

inline void ensure_constants_inited() {
    EngineState &st = get_state();
    if (st.constants_inited) return;

    __uint128_t Pprefix[MAX_MODULI];
    uint64_t barrett_mu[MAX_MODULI];
    uint32_t barrett_mu32[MAX_MODULI];
    uint32_t dp4a_mu32_ceil[MAX_MODULI];
    uint32_t dp4a_wlo[MAX_MODULI];
    uint32_t dp4a_whi[MAX_MODULI];
    uint32_t invP[MAX_MODULI];
    uint32_t Pmod[MAX_MODULI][MAX_MODULI];
    __uint128_t Mtotal[2] = {0, 0};
    __uint128_t Mhalf[2] = {0, 0};

    __uint128_t P = 1;
    for (int r = 0; r < MAX_MODULI; ++r) {
        Pprefix[r] = P;
        uint32_t mr = kHostModuli[r];
        barrett_mu[r] = (r == 0) ? 0ULL : (uint64_t)((((__uint128_t)1) << 64) / (uint64_t)mr);
        barrett_mu32[r] = (r == 0) ? 0u : (uint32_t)((1ULL << 32) / (uint64_t)mr);
        dp4a_mu32_ceil[r] = (r == 0) ? 0u :
            (uint32_t)(((1ULL << 32) + (uint64_t)mr - 1ULL) / (uint64_t)mr);
        uint32_t wlo = 0u;
        uint32_t whi = 0u;
        if (r > 0) {
            uint32_t w = 1u;
            for (int b = 0; b < 7; ++b) {
                if (b < 4) {
                    wlo |= (w << (8 * b));
                } else {
                    whi |= (w << (8 * (b - 4)));
                }
                w = (uint32_t)(((uint64_t)w * 256ULL) % (uint64_t)mr);
            }
        }
        dp4a_wlo[r] = wlo;
        dp4a_whi[r] = whi;
        uint32_t p_mod_mr = (uint32_t)(P % mr);
        invP[r] = (r == 0) ? 1u : mod_inv_u32(p_mod_mr, mr);
        for (int q = 0; q < MAX_MODULI; ++q) {
            Pmod[r][q] = (q < r) ? (uint32_t)(Pprefix[q] % mr) : 0u;
        }
        P *= mr;
        if (r == 14) {
            Mtotal[0] = P;
            Mhalf[0] = P >> 1;
        } else if (r == 15) {
            Mtotal[1] = P;
            Mhalf[1] = P >> 1;
        }
    }

    cudaMemcpyToSymbol(c_moduli, kHostModuli, sizeof(kHostModuli));
    cudaMemcpyToSymbol(c_barrett_mu, barrett_mu, sizeof(barrett_mu));
    cudaMemcpyToSymbol(c_barrett_mu32, barrett_mu32, sizeof(barrett_mu32));
    cudaMemcpyToSymbol(c_dp4a_mu32_ceil, dp4a_mu32_ceil, sizeof(dp4a_mu32_ceil));
    cudaMemcpyToSymbol(c_dp4a_wlo, dp4a_wlo, sizeof(dp4a_wlo));
    cudaMemcpyToSymbol(c_dp4a_whi, dp4a_whi, sizeof(dp4a_whi));
    cudaMemcpyToSymbol(c_invP, invP, sizeof(invP));
    cudaMemcpyToSymbol(c_Pmod, Pmod, sizeof(Pmod));
    cudaMemcpyToSymbol(c_Pprefix, Pprefix, sizeof(Pprefix));
    cudaMemcpyToSymbol(c_Mtotal, Mtotal, sizeof(Mtotal));
    cudaMemcpyToSymbol(c_Mhalf, Mhalf, sizeof(Mhalf));
    st.constants_inited = true;
}

template <typename T>
inline cudaError_t ensure_buf(T **ptr, size_t *cap, size_t needed) {
    if (needed <= *cap) return cudaSuccess;
    if (*ptr) {
        cudaFree(*ptr);
        *ptr = nullptr;
        *cap = 0;
    }
    cudaError_t err = cudaMalloc((void **)ptr, needed * sizeof(T));
    if (err == cudaSuccess) *cap = needed;
    return err;
}

__device__ __forceinline__ uint32_t mod_barrett_u64(uint64_t u, uint32_t m, uint64_t mu) {
    uint64_t q = __umul64hi(u, mu);
    uint64_t rem = u - q * (uint64_t)m;
    if (rem >= (uint64_t)m) rem -= (uint64_t)m;
    return (uint32_t)rem;
}

__device__ __forceinline__ uint32_t mod_barrett_u32(uint32_t u, uint32_t m, uint32_t mu32) {
    uint32_t q = __umulhi(u, mu32);
    uint32_t rem = u - q * m;
    if (rem >= m) rem -= m;
    return rem;
}

/* For the seven-byte dot accumulator (u <= 7*255*255), the ceiling
 * reciprocal has a kernel-proved exact quotient for every non-special source
 * modulus. The zero correction count is specific to this bounded path. */
__device__ __forceinline__ uint32_t mod_barrett_dp4a_u32(uint32_t u, uint32_t m, uint32_t mu32_ceil) {
    uint32_t q = __umulhi(u, mu32_ceil);
    return u - q * m;
}

__device__ __forceinline__ uint32_t mod_barrett_i64_pos(int64_t val, int r) {
    if (r == 0) return (uint32_t)(val & 255);
    uint32_t m = c_moduli[r];
    uint64_t u = (val < 0) ? ((uint64_t)(-(val + 1)) + 1ULL) : (uint64_t)val;
    uint32_t rem = mod_barrett_u64(u, m, c_barrett_mu[r]);
    return (val < 0 && rem != 0) ? (m - rem) : rem;
}

__device__ __forceinline__ int8_t sym_mod_barrett_i64(int64_t val, int r) {
    if (r == 0) return (int8_t)(val & 255);
    uint32_t m = c_moduli[r];
    uint32_t rem = mod_barrett_i64_pos(val, r);
    int32_t signed_r = (rem > (m >> 1)) ? ((int32_t)rem - (int32_t)m) : (int32_t)rem;
    return (int8_t)signed_r;
}

__device__ __forceinline__ void prep_dp4a_mag(
    int64_t val, uint32_t &lo4, uint32_t &hi4, uint32_t &neg, bool &fast) {
    neg = (val < 0) ? 1u : 0u;
    uint64_t u = neg ? ((uint64_t)(-(val + 1)) + 1ULL) : (uint64_t)val;
    fast = ((u >> 56) == 0ULL);
    lo4 = (uint32_t)u;
    hi4 = (uint32_t)(u >> 32);
}

__device__ __forceinline__ int8_t sym_mod_dp4a_parts(
    int64_t val, uint32_t lo4, uint32_t hi4, uint32_t neg, bool fast, int r) {
    if (r == 0) return (int8_t)(val & 255);
    if (!fast) return sym_mod_barrett_i64(val, r);
    uint32_t m = c_moduli[r];
    uint32_t acc = __dp4a((unsigned int)lo4, (unsigned int)c_dp4a_wlo[r], 0u);
    acc = __dp4a((unsigned int)hi4, (unsigned int)c_dp4a_whi[r], (unsigned int)acc);
    uint32_t rem = mod_barrett_dp4a_u32(acc, m, c_dp4a_mu32_ceil[r]);
    if (neg && rem != 0u) rem = m - rem;
    int32_t signed_r = (rem > (m >> 1)) ? ((int32_t)rem - (int32_t)m) : (int32_t)rem;
    return (int8_t)signed_r;
}

__device__ __forceinline__ int8_t sym_mod_int64(int64_t val, uint32_t m) {
    int64_t r = val % (int64_t)m;
    if (r < 0) r += (int64_t)m;
    int64_t half = (int64_t)(m >> 1);
    if (r > half) r -= (int64_t)m;
    return (int8_t)r;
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

/* Quantize column-major op(A) (shape M x K) into A8[S_MOD, batch, M_pad, K_pad]
 * with K_pad contiguous (so each batch is col-major K_pad x M_pad). */
template <int S_MOD>
__global__ void split_opA_colmajor_kernel(
    const double *__restrict__ A,
    int8_t *__restrict__ A8,
    int32_t *__restrict__ expA,
    int M, int K, int M_pad, int K_pad,
    int lda, long long int strideA, int transa) {
    int i = (int)blockIdx.x;
    int b = (int)blockIdx.y;
    int tid = (int)threadIdx.x;
    size_t mat_stride = (size_t)gridDim.y * (size_t)M_pad * (size_t)K_pad;
    size_t row_base = ((size_t)b * (size_t)M_pad + (size_t)i) * (size_t)K_pad;

    if (i >= M) {
        if (tid == 0) expA[(size_t)b * (size_t)M_pad + (size_t)i] = 0;
        for (int k = tid; k < K_pad; k += blockDim.x) {
            for (int r = 0; r < S_MOD; ++r) {
                A8[(size_t)r * mat_stride + row_base + (size_t)k] = 0;
            }
        }
        return;
    }

    const double *Ab = A + (size_t)b * (size_t)strideA;
    double local_max = 0.0;
    for (int k = tid; k < K; k += blockDim.x) {
        double v = transa ? Ab[(size_t)k + (size_t)i * (size_t)lda]
                          : Ab[(size_t)i + (size_t)k * (size_t)lda];
        double av = fabs(v);
        if (av > local_max) local_max = av;
    }

    __shared__ double smax[256];
    smax[tid] = local_max;
    __syncthreads();
    for (int s = 128; s > 0; s >>= 1) {
        if (tid < s && smax[tid + s] > smax[tid]) smax[tid] = smax[tid + s];
        __syncthreads();
    }

    __shared__ int s_e;
    __shared__ bool s_nonzero;
    if (tid == 0) {
        double mu = smax[0];
        int e = 0;
        if (mu > 0.0) {
            frexp(mu, &e);
            s_nonzero = true;
        } else {
            s_nonzero = false;
        }
        s_e = e;
        expA[(size_t)b * (size_t)M_pad + (size_t)i] = e;
    }
    __syncthreads();

    int e = s_e;
    bool nz = s_nonzero;
    for (int k = tid; k < K_pad; k += blockDim.x) {
        int64_t q = 0;
        uint32_t lo4 = 0u, hi4 = 0u, neg = 0u;
        bool fast = true;
        if (nz && k < K) {
            double v = transa ? Ab[(size_t)k + (size_t)i * (size_t)lda]
                              : Ab[(size_t)i + (size_t)k * (size_t)lda];
            q = llrint(ldexp(v, MANT_SHIFT - e));
            prep_dp4a_mag(q, lo4, hi4, neg, fast);
        }
        #pragma unroll
        for (int r = 0; r < S_MOD; ++r) {
            A8[(size_t)r * mat_stride + row_base + (size_t)k] =
                nz && (k < K) ? sym_mod_dp4a_parts(q, lo4, hi4, neg, fast, r) : (int8_t)0;
        }
    }
}

/* Quantize column-major op(B) (shape K x N) into B8[S_MOD, batch, N_pad, K_pad]
 * with K_pad contiguous (col-major K_pad x N_pad). */
template <int S_MOD>
__global__ void split_opB_colmajor_kernel(
    const double *__restrict__ B,
    int8_t *__restrict__ B8,
    int32_t *__restrict__ expB,
    int K, int N, int K_pad, int N_pad,
    int ldb, long long int strideB, int transb) {
    int j = (int)blockIdx.x;
    int b = (int)blockIdx.y;
    int tid = (int)threadIdx.x;
    size_t mat_stride = (size_t)gridDim.y * (size_t)N_pad * (size_t)K_pad;
    size_t col_base = ((size_t)b * (size_t)N_pad + (size_t)j) * (size_t)K_pad;

    if (j >= N) {
        if (tid == 0) expB[(size_t)b * (size_t)N_pad + (size_t)j] = 0;
        for (int k = tid; k < K_pad; k += blockDim.x) {
            for (int r = 0; r < S_MOD; ++r) {
                B8[(size_t)r * mat_stride + col_base + (size_t)k] = 0;
            }
        }
        return;
    }

    const double *Bb = B + (size_t)b * (size_t)strideB;
    double local_max = 0.0;
    for (int k = tid; k < K; k += blockDim.x) {
        double v = transb ? Bb[(size_t)j + (size_t)k * (size_t)ldb]
                          : Bb[(size_t)k + (size_t)j * (size_t)ldb];
        double av = fabs(v);
        if (av > local_max) local_max = av;
    }

    __shared__ double smax[256];
    smax[tid] = local_max;
    __syncthreads();
    for (int s = 128; s > 0; s >>= 1) {
        if (tid < s && smax[tid + s] > smax[tid]) smax[tid] = smax[tid + s];
        __syncthreads();
    }

    __shared__ int s_e;
    __shared__ bool s_nonzero;
    if (tid == 0) {
        double mu = smax[0];
        int e = 0;
        if (mu > 0.0) {
            frexp(mu, &e);
            s_nonzero = true;
        } else {
            s_nonzero = false;
        }
        s_e = e;
        expB[(size_t)b * (size_t)N_pad + (size_t)j] = e;
    }
    __syncthreads();

    int e = s_e;
    bool nz = s_nonzero;
    for (int k = tid; k < K_pad; k += blockDim.x) {
        int64_t q = 0;
        uint32_t lo4 = 0u, hi4 = 0u, neg = 0u;
        bool fast = true;
        if (nz && k < K) {
            double v = transb ? Bb[(size_t)j + (size_t)k * (size_t)ldb]
                              : Bb[(size_t)k + (size_t)j * (size_t)ldb];
            q = llrint(ldexp(v, MANT_SHIFT - e));
            prep_dp4a_mag(q, lo4, hi4, neg, fast);
        }
        #pragma unroll
        for (int r = 0; r < S_MOD; ++r) {
            B8[(size_t)r * mat_stride + col_base + (size_t)k] =
                nz && (k < K) ? sym_mod_dp4a_parts(q, lo4, hi4, neg, fast, r) : (int8_t)0;
        }
    }
}

/* Reconstruct column-major C32[S_MOD, batch, N_pad, M_pad] -> C[M, N] with ldc. */
template <int S_MOD>
__global__ void garner_crt_reconstruct_colmajor_kernel(
    const int32_t *__restrict__ C32,
    const int32_t *__restrict__ expA,
    const int32_t *__restrict__ expB,
    double *__restrict__ C,
    int M, int N, int M_pad, int N_pad,
    int ldc, long long int strideC,
    double alpha, double beta, int has_beta) {
    int i = (int)blockIdx.x * (int)blockDim.x + (int)threadIdx.x;
    int j = (int)blockIdx.y * (int)blockDim.y + (int)threadIdx.y;
    int b = (int)blockIdx.z;
    if (i >= M || j >= N) return;

    size_t mat_stride = (size_t)gridDim.z * (size_t)M_pad * (size_t)N_pad;
    size_t c32_idx = ((size_t)b * (size_t)N_pad + (size_t)j) * (size_t)M_pad + (size_t)i;

    uint32_t v[S_MOD];
    __uint128_t x = 0;
    #pragma unroll
    for (int r = 0; r < S_MOD; ++r) {
        uint32_t mr = c_moduli[r];
        uint32_t mu32 = c_barrett_mu32[r];
        int64_t raw = (int64_t)C32[(size_t)r * mat_stride + c32_idx];
        uint32_t cr = mod_barrett_i64_pos(raw, r);

        uint32_t x_mod = 0u;
        for (int q = 0; q < r; ++q) {
            x_mod += v[q] * c_Pmod[r][q];
        }
        uint32_t xm = (r == 0) ? (x_mod & 255u) : mod_barrett_u32(x_mod, mr, mu32);
        uint32_t diff = (cr >= xm) ? (cr - xm) : (cr + mr - xm);
        uint32_t prod = diff * c_invP[r];
        uint32_t vr = (r == 0) ? (prod & 255u) : mod_barrett_u32(prod, mr, mu32);
        v[r] = vr;
        x += (__uint128_t)vr * c_Pprefix[r];
    }

    int midx = (S_MOD == 16) ? 1 : 0;
    __int128 signed_val = (x > c_Mhalf[midx]) ? -(__int128)(c_Mtotal[midx] - x) : (__int128)x;
    int shift = expA[(size_t)b * (size_t)M_pad + (size_t)i] +
                expB[(size_t)b * (size_t)N_pad + (size_t)j] - 2 * MANT_SHIFT;
    double val = alpha * ldexp(int128_to_double(signed_val), shift);

    size_t out_idx = (size_t)b * (size_t)strideC + (size_t)j * (size_t)ldc + (size_t)i;
    if (has_beta) {
        C[out_idx] = val + beta * C[out_idx];
    } else {
        C[out_idx] = val;
    }
}

__global__ void scale_beta_real_kernel(
    double *__restrict__ C, int M, int N, int ldc, long long int strideC, double beta) {
    int i = (int)blockIdx.x * (int)blockDim.x + (int)threadIdx.x;
    int j = (int)blockIdx.y * (int)blockDim.y + (int)threadIdx.y;
    int b = (int)blockIdx.z;
    if (i >= M || j >= N) return;
    size_t idx = (size_t)b * (size_t)strideC + (size_t)j * (size_t)ldc + (size_t)i;
    C[idx] = (beta == 0.0) ? 0.0 : (beta * C[idx]);
}

template <int S_MOD>
__global__ void split_opA_complex_gauss_kernel(
    const cuDoubleComplex *__restrict__ A,
    int8_t *__restrict__ A8,
    int32_t *__restrict__ expA,
    int M, int K, int M_pad, int K_pad,
    int lda, long long int strideA, int op) {
    int i = (int)blockIdx.x;
    int b = (int)blockIdx.y;
    int tid = (int)threadIdx.x;
    size_t mat_stride = (size_t)gridDim.y * (size_t)M_pad * (size_t)K_pad;
    size_t slot_stride = (size_t)S_MOD * mat_stride;
    size_t row_base = ((size_t)b * (size_t)M_pad + (size_t)i) * (size_t)K_pad;

    if (i >= M) {
        if (tid == 0) expA[(size_t)b * (size_t)M_pad + (size_t)i] = 0;
        for (int k = tid; k < K_pad; k += blockDim.x) {
            for (int r = 0; r < S_MOD; ++r) {
                size_t idx0 = (size_t)r * mat_stride + row_base + (size_t)k;
                A8[idx0] = 0;
                A8[slot_stride + idx0] = 0;
                A8[2 * slot_stride + idx0] = 0;
            }
        }
        return;
    }

    const cuDoubleComplex *Ab = A + (size_t)b * (size_t)strideA;
    double local_max = 0.0;
    for (int k = tid; k < K; k += blockDim.x) {
        cuDoubleComplex z = (op == CUBLAS_OP_N)
                                ? Ab[(size_t)i + (size_t)k * (size_t)lda]
                                : Ab[(size_t)k + (size_t)i * (size_t)lda];
        double ar = fabs(z.x);
        double ai = fabs(z.y);
        if (ar > local_max) local_max = ar;
        if (ai > local_max) local_max = ai;
    }

    __shared__ double smax[256];
    smax[tid] = local_max;
    __syncthreads();
    for (int s = 128; s > 0; s >>= 1) {
        if (tid < s && smax[tid + s] > smax[tid]) smax[tid] = smax[tid + s];
        __syncthreads();
    }

    __shared__ int s_e;
    __shared__ bool s_nonzero;
    if (tid == 0) {
        double mu = smax[0];
        int e = 0;
        if (mu > 0.0) {
            frexp(mu, &e);
            s_nonzero = true;
        } else {
            s_nonzero = false;
        }
        s_e = e;
        expA[(size_t)b * (size_t)M_pad + (size_t)i] = e;
    }
    __syncthreads();

    int e = s_e;
    bool nz = s_nonzero;
    for (int k = tid; k < K_pad; k += blockDim.x) {
        int64_t qr = 0;
        int64_t qi = 0;
        int64_t qs = 0;
        uint32_t lo4_r = 0u, hi4_r = 0u, neg_r = 0u;
        uint32_t lo4_i = 0u, hi4_i = 0u, neg_i = 0u;
        uint32_t lo4_s = 0u, hi4_s = 0u, neg_s = 0u;
        bool fast_r = true, fast_i = true, fast_s = true;
        if (nz && k < K) {
            cuDoubleComplex z = (op == CUBLAS_OP_N)
                                    ? Ab[(size_t)i + (size_t)k * (size_t)lda]
                                    : Ab[(size_t)k + (size_t)i * (size_t)lda];
            double im = (op == CUBLAS_OP_C) ? -z.y : z.y;
            qr = llrint(ldexp(z.x, MANT_SHIFT - e));
            qi = llrint(ldexp(im, MANT_SHIFT - e));
            qs = qr + qi;
            prep_dp4a_mag(qr, lo4_r, hi4_r, neg_r, fast_r);
            prep_dp4a_mag(qi, lo4_i, hi4_i, neg_i, fast_i);
            prep_dp4a_mag(qs, lo4_s, hi4_s, neg_s, fast_s);
        }
        #pragma unroll
        for (int r = 0; r < S_MOD; ++r) {
            size_t idx0 = (size_t)r * mat_stride + row_base + (size_t)k;
            if (nz && k < K) {
                A8[idx0] = sym_mod_dp4a_parts(qr, lo4_r, hi4_r, neg_r, fast_r, r);
                A8[slot_stride + idx0] = sym_mod_dp4a_parts(qi, lo4_i, hi4_i, neg_i, fast_i, r);
                A8[2 * slot_stride + idx0] = sym_mod_dp4a_parts(qs, lo4_s, hi4_s, neg_s, fast_s, r);
            } else {
                A8[idx0] = 0;
                A8[slot_stride + idx0] = 0;
                A8[2 * slot_stride + idx0] = 0;
            }
        }
    }
}

template <int S_MOD>
__global__ void split_opB_complex_gauss_kernel(
    const cuDoubleComplex *__restrict__ B,
    int8_t *__restrict__ B8,
    int32_t *__restrict__ expB,
    int K, int N, int K_pad, int N_pad,
    int ldb, long long int strideB, int op) {
    int j = (int)blockIdx.x;
    int b = (int)blockIdx.y;
    int tid = (int)threadIdx.x;
    size_t mat_stride = (size_t)gridDim.y * (size_t)N_pad * (size_t)K_pad;
    size_t slot_stride = (size_t)S_MOD * mat_stride;
    size_t col_base = ((size_t)b * (size_t)N_pad + (size_t)j) * (size_t)K_pad;

    if (j >= N) {
        if (tid == 0) expB[(size_t)b * (size_t)N_pad + (size_t)j] = 0;
        for (int k = tid; k < K_pad; k += blockDim.x) {
            for (int r = 0; r < S_MOD; ++r) {
                size_t idx0 = (size_t)r * mat_stride + col_base + (size_t)k;
                B8[idx0] = 0;
                B8[slot_stride + idx0] = 0;
                B8[2 * slot_stride + idx0] = 0;
            }
        }
        return;
    }

    const cuDoubleComplex *Bb = B + (size_t)b * (size_t)strideB;
    double local_max = 0.0;
    for (int k = tid; k < K; k += blockDim.x) {
        cuDoubleComplex z = (op == CUBLAS_OP_N)
                                ? Bb[(size_t)k + (size_t)j * (size_t)ldb]
                                : Bb[(size_t)j + (size_t)k * (size_t)ldb];
        double ar = fabs(z.x);
        double ai = fabs(z.y);
        if (ar > local_max) local_max = ar;
        if (ai > local_max) local_max = ai;
    }

    __shared__ double smax[256];
    smax[tid] = local_max;
    __syncthreads();
    for (int s = 128; s > 0; s >>= 1) {
        if (tid < s && smax[tid + s] > smax[tid]) smax[tid] = smax[tid + s];
        __syncthreads();
    }

    __shared__ int s_e;
    __shared__ bool s_nonzero;
    if (tid == 0) {
        double mu = smax[0];
        int e = 0;
        if (mu > 0.0) {
            frexp(mu, &e);
            s_nonzero = true;
        } else {
            s_nonzero = false;
        }
        s_e = e;
        expB[(size_t)b * (size_t)N_pad + (size_t)j] = e;
    }
    __syncthreads();

    int e = s_e;
    bool nz = s_nonzero;
    for (int k = tid; k < K_pad; k += blockDim.x) {
        int64_t qr = 0;
        int64_t qi = 0;
        int64_t qs = 0;
        uint32_t lo4_r = 0u, hi4_r = 0u, neg_r = 0u;
        uint32_t lo4_i = 0u, hi4_i = 0u, neg_i = 0u;
        uint32_t lo4_s = 0u, hi4_s = 0u, neg_s = 0u;
        bool fast_r = true, fast_i = true, fast_s = true;
        if (nz && k < K) {
            cuDoubleComplex z = (op == CUBLAS_OP_N)
                                    ? Bb[(size_t)k + (size_t)j * (size_t)ldb]
                                    : Bb[(size_t)j + (size_t)k * (size_t)ldb];
            double im = (op == CUBLAS_OP_C) ? -z.y : z.y;
            qr = llrint(ldexp(z.x, MANT_SHIFT - e));
            qi = llrint(ldexp(im, MANT_SHIFT - e));
            qs = qr + qi;
            prep_dp4a_mag(qr, lo4_r, hi4_r, neg_r, fast_r);
            prep_dp4a_mag(qi, lo4_i, hi4_i, neg_i, fast_i);
            prep_dp4a_mag(qs, lo4_s, hi4_s, neg_s, fast_s);
        }
        #pragma unroll
        for (int r = 0; r < S_MOD; ++r) {
            size_t idx0 = (size_t)r * mat_stride + col_base + (size_t)k;
            if (nz && k < K) {
                B8[idx0] = sym_mod_dp4a_parts(qr, lo4_r, hi4_r, neg_r, fast_r, r);
                B8[slot_stride + idx0] = sym_mod_dp4a_parts(qi, lo4_i, hi4_i, neg_i, fast_i, r);
                B8[2 * slot_stride + idx0] = sym_mod_dp4a_parts(qs, lo4_s, hi4_s, neg_s, fast_s, r);
            } else {
                B8[idx0] = 0;
                B8[slot_stride + idx0] = 0;
                B8[2 * slot_stride + idx0] = 0;
            }
        }
    }
}

template <int S_MOD>
__global__ void garner_crt_reconstruct_complex_gauss_kernel(
    const int32_t *__restrict__ C32,
    const int32_t *__restrict__ expA,
    const int32_t *__restrict__ expB,
    cuDoubleComplex *__restrict__ C,
    int M, int N, int M_pad, int N_pad,
    int ldc, long long int strideC,
    cuDoubleComplex alpha, cuDoubleComplex beta, int has_beta) {
    int i = (int)blockIdx.x * (int)blockDim.x + (int)threadIdx.x;
    int j = (int)blockIdx.y * (int)blockDim.y + (int)threadIdx.y;
    int b = (int)blockIdx.z;
    if (i >= M || j >= N) return;

    size_t mat_stride = (size_t)gridDim.z * (size_t)M_pad * (size_t)N_pad;
    size_t slot_stride = (size_t)S_MOD * mat_stride;
    size_t c32_idx = ((size_t)b * (size_t)N_pad + (size_t)j) * (size_t)M_pad + (size_t)i;

    uint32_t v_re[S_MOD];
    uint32_t v_im[S_MOD];
    __uint128_t x_re = 0;
    __uint128_t x_im = 0;
    #pragma unroll
    for (int r = 0; r < S_MOD; ++r) {
        uint32_t mr = c_moduli[r];
        uint32_t mu32 = c_barrett_mu32[r];
        size_t base_idx = (size_t)r * mat_stride + c32_idx;
        int64_t p1 = (int64_t)C32[base_idx];
        int64_t p2 = (int64_t)C32[slot_stride + base_idx];
        int64_t p3 = (int64_t)C32[2 * slot_stride + base_idx];

        uint32_t cre = mod_barrett_i64_pos(p1 - p2, r);
        uint32_t cim = mod_barrett_i64_pos(p3 - p1 - p2, r);

        uint32_t x_mod_re = 0u;
        uint32_t x_mod_im = 0u;
        for (int q = 0; q < r; ++q) {
            uint32_t pmod = c_Pmod[r][q];
            x_mod_re += v_re[q] * pmod;
            x_mod_im += v_im[q] * pmod;
        }
        uint32_t xm_re = (r == 0) ? (x_mod_re & 255u) : mod_barrett_u32(x_mod_re, mr, mu32);
        uint32_t xm_im = (r == 0) ? (x_mod_im & 255u) : mod_barrett_u32(x_mod_im, mr, mu32);
        uint32_t diff_re = (cre >= xm_re) ? (cre - xm_re) : (cre + mr - xm_re);
        uint32_t diff_im = (cim >= xm_im) ? (cim - xm_im) : (cim + mr - xm_im);
        uint32_t prod_re = diff_re * c_invP[r];
        uint32_t prod_im = diff_im * c_invP[r];
        uint32_t vr_re = (r == 0) ? (prod_re & 255u) : mod_barrett_u32(prod_re, mr, mu32);
        uint32_t vr_im = (r == 0) ? (prod_im & 255u) : mod_barrett_u32(prod_im, mr, mu32);
        v_re[r] = vr_re;
        v_im[r] = vr_im;
        x_re += (__uint128_t)vr_re * c_Pprefix[r];
        x_im += (__uint128_t)vr_im * c_Pprefix[r];
    }

    int midx = (S_MOD == 16) ? 1 : 0;
    __int128 signed_re = (x_re > c_Mhalf[midx]) ? -(__int128)(c_Mtotal[midx] - x_re) : (__int128)x_re;
    __int128 signed_im = (x_im > c_Mhalf[midx]) ? -(__int128)(c_Mtotal[midx] - x_im) : (__int128)x_im;
    int shift = expA[(size_t)b * (size_t)M_pad + (size_t)i] +
                expB[(size_t)b * (size_t)N_pad + (size_t)j] - 2 * MANT_SHIFT;
    double pr = ldexp(int128_to_double(signed_re), shift);
    double pi = ldexp(int128_to_double(signed_im), shift);

    double vr = alpha.x * pr - alpha.y * pi;
    double vi = alpha.x * pi + alpha.y * pr;

    size_t c_idx = (size_t)b * (size_t)strideC + (size_t)j * (size_t)ldc + (size_t)i;
    if (has_beta) {
        cuDoubleComplex cur = C[c_idx];
        vr += beta.x * cur.x - beta.y * cur.y;
        vi += beta.x * cur.y + beta.y * cur.x;
    }
    C[c_idx] = make_cuDoubleComplex(vr, vi);
}

__global__ void scale_beta_complex_kernel(
    cuDoubleComplex *__restrict__ C, int M, int N, int ldc, long long int strideC,
    cuDoubleComplex beta) {
    int i = (int)blockIdx.x * (int)blockDim.x + (int)threadIdx.x;
    int j = (int)blockIdx.y * (int)blockDim.y + (int)threadIdx.y;
    int b = (int)blockIdx.z;
    if (i >= M || j >= N) return;
    size_t idx = (size_t)b * (size_t)strideC + (size_t)j * (size_t)ldc + (size_t)i;
    if (beta.x == 0.0 && beta.y == 0.0) {
        C[idx] = make_cuDoubleComplex(0.0, 0.0);
    } else {
        cuDoubleComplex cur = C[idx];
        C[idx] = make_cuDoubleComplex(beta.x * cur.x - beta.y * cur.y,
                                      beta.x * cur.y + beta.y * cur.x);
    }
}

inline cublasStatus_t run_dgemm_strided_batched(
    cublasHandle_t handle,
    cublasGemmStridedBatchedExFn real_gemm_ex,
    int num_moduli,
    cublasOperation_t transa,
    cublasOperation_t transb,
    int M, int N, int K,
    double alpha,
    const double *A, int lda, long long int strideA,
    const double *B, int ldb, long long int strideB,
    double beta,
    double *C, int ldc, long long int strideC,
    int batchCount) {
    if (M <= 0 || N <= 0 || batchCount <= 0) return CUBLAS_STATUS_SUCCESS;

    cudaStream_t stream = nullptr;
    cublasGetStream(handle, &stream);

    if (K <= 0 || alpha == 0.0) {
        dim3 block(32, 8, 1);
        dim3 grid((M + 31) / 32, (N + 7) / 8, batchCount);
        scale_beta_real_kernel<<<grid, block, 0, stream>>>(C, M, N, ldc, strideC, beta);
        return (cudaGetLastError() == cudaSuccess) ? CUBLAS_STATUS_SUCCESS : CUBLAS_STATUS_EXECUTION_FAILED;
    }

    int S = (num_moduli <= 15) ? 15 : 16;
    int M_pad = (M + 15) & ~15;
    int N_pad = (N + 15) & ~15;
    int K_pad = (K + 15) & ~15;

    EngineState &st = get_state();
    pthread_mutex_lock(&st.mu);
    ensure_constants_inited();

    size_t need_A8 = (size_t)S * (size_t)batchCount * (size_t)M_pad * (size_t)K_pad;
    size_t need_B8 = (size_t)S * (size_t)batchCount * (size_t)N_pad * (size_t)K_pad;
    size_t need_C32 = (size_t)S * (size_t)batchCount * (size_t)M_pad * (size_t)N_pad;
    size_t need_expA = (size_t)batchCount * (size_t)M_pad;
    size_t need_expB = (size_t)batchCount * (size_t)N_pad;

    if (ensure_buf(&st.d_A8, &st.cap_A8, need_A8) != cudaSuccess ||
        ensure_buf(&st.d_B8, &st.cap_B8, need_B8) != cudaSuccess ||
        ensure_buf(&st.d_C32, &st.cap_C32, need_C32) != cudaSuccess ||
        ensure_buf(&st.d_expA, &st.cap_expA, need_expA) != cudaSuccess ||
        ensure_buf(&st.d_expB, &st.cap_expB, need_expB) != cudaSuccess) {
        pthread_mutex_unlock(&st.mu);
        return CUBLAS_STATUS_ALLOC_FAILED;
    }

    int ta = (transa != CUBLAS_OP_N) ? 1 : 0;
    int tb = (transb != CUBLAS_OP_N) ? 1 : 0;

    dim3 gridA(M_pad, batchCount, 1);
    dim3 gridB(N_pad, batchCount, 1);
    if (S == 16) {
        split_opA_colmajor_kernel<16><<<gridA, 256, 0, stream>>>(
            A, st.d_A8, st.d_expA, M, K, M_pad, K_pad, lda, strideA, ta);
        split_opB_colmajor_kernel<16><<<gridB, 256, 0, stream>>>(
            B, st.d_B8, st.d_expB, K, N, K_pad, N_pad, ldb, strideB, tb);
    } else {
        split_opA_colmajor_kernel<15><<<gridA, 256, 0, stream>>>(
            A, st.d_A8, st.d_expA, M, K, M_pad, K_pad, lda, strideA, ta);
        split_opB_colmajor_kernel<15><<<gridB, 256, 0, stream>>>(
            B, st.d_B8, st.d_expB, K, N, K_pad, N_pad, ldb, strideB, tb);
    }

    const int32_t one_i32 = 1;
    const int32_t zero_i32 = 0;
    const long long int strideA8 = (long long int)M_pad * K_pad;
    const long long int strideB8 = (long long int)N_pad * K_pad;
    const long long int strideC32 = (long long int)M_pad * N_pad;

    cublasStatus_t gemm_st = real_gemm_ex(
        handle,
        CUBLAS_OP_T, CUBLAS_OP_N,
        M_pad, N_pad, K_pad,
        &one_i32,
        st.d_A8, CUDA_R_8I, K_pad, strideA8,
        st.d_B8, CUDA_R_8I, K_pad, strideB8,
        &zero_i32,
        st.d_C32, CUDA_R_32I, M_pad, strideC32,
        S * batchCount,
        CUBLAS_COMPUTE_32I,
        CUBLAS_GEMM_DEFAULT);
    if (gemm_st != CUBLAS_STATUS_SUCCESS) {
        pthread_mutex_unlock(&st.mu);
        return gemm_st;
    }

    int has_beta = (beta != 0.0) ? 1 : 0;
    dim3 rblock(32, 8, 1);
    dim3 rgrid((M + 31) / 32, (N + 7) / 8, batchCount);
    if (S == 16) {
        garner_crt_reconstruct_colmajor_kernel<16><<<rgrid, rblock, 0, stream>>>(
            st.d_C32, st.d_expA, st.d_expB, C, M, N, M_pad, N_pad, ldc, strideC, alpha, beta, has_beta);
    } else {
        garner_crt_reconstruct_colmajor_kernel<15><<<rgrid, rblock, 0, stream>>>(
            st.d_C32, st.d_expA, st.d_expB, C, M, N, M_pad, N_pad, ldc, strideC, alpha, beta, has_beta);
    }

    cudaError_t cerr = cudaGetLastError();
    pthread_mutex_unlock(&st.mu);
    return (cerr == cudaSuccess) ? CUBLAS_STATUS_SUCCESS : CUBLAS_STATUS_EXECUTION_FAILED;
}

inline cublasStatus_t run_zgemm_strided_batched(
    cublasHandle_t handle,
    cublasGemmStridedBatchedExFn real_gemm_ex,
    int num_moduli,
    cublasOperation_t transa,
    cublasOperation_t transb,
    int M, int N, int K,
    cuDoubleComplex alpha,
    const cuDoubleComplex *A, int lda, long long int strideA,
    const cuDoubleComplex *B, int ldb, long long int strideB,
    cuDoubleComplex beta,
    cuDoubleComplex *C, int ldc, long long int strideC,
    int batchCount) {
    if (M <= 0 || N <= 0 || batchCount <= 0) return CUBLAS_STATUS_SUCCESS;

    cudaStream_t stream = nullptr;
    cublasGetStream(handle, &stream);

    if (K <= 0 || (alpha.x == 0.0 && alpha.y == 0.0)) {
        dim3 block(32, 8, 1);
        dim3 grid((M + 31) / 32, (N + 7) / 8, batchCount);
        scale_beta_complex_kernel<<<grid, block, 0, stream>>>(C, M, N, ldc, strideC, beta);
        return (cudaGetLastError() == cudaSuccess) ? CUBLAS_STATUS_SUCCESS : CUBLAS_STATUS_EXECUTION_FAILED;
    }

    int S = (num_moduli <= 15) ? 15 : 16;
    int M_pad = (M + 15) & ~15;
    int N_pad = (N + 15) & ~15;
    int K_pad = (K + 15) & ~15;

    EngineState &st = get_state();
    pthread_mutex_lock(&st.mu);
    ensure_constants_inited();

    size_t need_A8 = 3 * (size_t)S * (size_t)batchCount * (size_t)M_pad * (size_t)K_pad;
    size_t need_B8 = 3 * (size_t)S * (size_t)batchCount * (size_t)N_pad * (size_t)K_pad;
    size_t need_C32 = 3 * (size_t)S * (size_t)batchCount * (size_t)M_pad * (size_t)N_pad;
    size_t need_expA = (size_t)batchCount * (size_t)M_pad;
    size_t need_expB = (size_t)batchCount * (size_t)N_pad;

    if (ensure_buf(&st.d_A8, &st.cap_A8, need_A8) != cudaSuccess ||
        ensure_buf(&st.d_B8, &st.cap_B8, need_B8) != cudaSuccess ||
        ensure_buf(&st.d_C32, &st.cap_C32, need_C32) != cudaSuccess ||
        ensure_buf(&st.d_expA, &st.cap_expA, need_expA) != cudaSuccess ||
        ensure_buf(&st.d_expB, &st.cap_expB, need_expB) != cudaSuccess) {
        pthread_mutex_unlock(&st.mu);
        return CUBLAS_STATUS_ALLOC_FAILED;
    }

    dim3 gridA(M_pad, batchCount, 1);
    dim3 gridB(N_pad, batchCount, 1);
    if (S == 16) {
        split_opA_complex_gauss_kernel<16><<<gridA, 256, 0, stream>>>(
            A, st.d_A8, st.d_expA, M, K, M_pad, K_pad, lda, strideA, (int)transa);
        split_opB_complex_gauss_kernel<16><<<gridB, 256, 0, stream>>>(
            B, st.d_B8, st.d_expB, K, N, K_pad, N_pad, ldb, strideB, (int)transb);
    } else {
        split_opA_complex_gauss_kernel<15><<<gridA, 256, 0, stream>>>(
            A, st.d_A8, st.d_expA, M, K, M_pad, K_pad, lda, strideA, (int)transa);
        split_opB_complex_gauss_kernel<15><<<gridB, 256, 0, stream>>>(
            B, st.d_B8, st.d_expB, K, N, K_pad, N_pad, ldb, strideB, (int)transb);
    }

    const int32_t one_i32 = 1;
    const int32_t zero_i32 = 0;
    const long long int strideA8 = (long long int)M_pad * K_pad;
    const long long int strideB8 = (long long int)N_pad * K_pad;
    const long long int strideC32 = (long long int)M_pad * N_pad;

    cublasStatus_t gemm_st = real_gemm_ex(
        handle,
        CUBLAS_OP_T, CUBLAS_OP_N,
        M_pad, N_pad, K_pad,
        &one_i32,
        st.d_A8, CUDA_R_8I, K_pad, strideA8,
        st.d_B8, CUDA_R_8I, K_pad, strideB8,
        &zero_i32,
        st.d_C32, CUDA_R_32I, M_pad, strideC32,
        3 * S * batchCount,
        CUBLAS_COMPUTE_32I,
        CUBLAS_GEMM_DEFAULT);
    if (gemm_st != CUBLAS_STATUS_SUCCESS) {
        pthread_mutex_unlock(&st.mu);
        return gemm_st;
    }

    int has_beta = (beta.x != 0.0 || beta.y != 0.0) ? 1 : 0;
    dim3 rblock(32, 8, 1);
    dim3 rgrid((M + 31) / 32, (N + 7) / 8, batchCount);
    if (S == 16) {
        garner_crt_reconstruct_complex_gauss_kernel<16><<<rgrid, rblock, 0, stream>>>(
            st.d_C32, st.d_expA, st.d_expB, C, M, N, M_pad, N_pad, ldc, strideC, alpha, beta, has_beta);
    } else {
        garner_crt_reconstruct_complex_gauss_kernel<15><<<rgrid, rblock, 0, stream>>>(
            st.d_C32, st.d_expA, st.d_expB, C, M, N, M_pad, N_pad, ldc, strideC, alpha, beta, has_beta);
    }

    cudaError_t cerr = cudaGetLastError();
    pthread_mutex_unlock(&st.mu);
    return (cerr == cudaSuccess) ? CUBLAS_STATUS_SUCCESS : CUBLAS_STATUS_EXECUTION_FAILED;
}

} /* namespace ozaki2 */

#endif /* OZAKI2_CRT_ENGINE_CUH */
