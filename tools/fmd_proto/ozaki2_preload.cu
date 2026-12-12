#include "ozaki2_crt_engine.cuh"

#include <dlfcn.h>
#include <string.h>

namespace {

typedef cublasStatus_t (*cublasDgemm_v2_fn)(
    cublasHandle_t, cublasOperation_t, cublasOperation_t,
    int, int, int, const double *, const double *, int,
    const double *, int, const double *, double *, int);

typedef cublasStatus_t (*cublasZgemm_v2_fn)(
    cublasHandle_t, cublasOperation_t, cublasOperation_t,
    int, int, int, const cuDoubleComplex *, const cuDoubleComplex *, int,
    const cuDoubleComplex *, int, const cuDoubleComplex *, cuDoubleComplex *, int);

typedef cublasStatus_t (*cublasDgemmStridedBatched_fn)(
    cublasHandle_t, cublasOperation_t, cublasOperation_t,
    int, int, int, const double *, const double *, int, long long int,
    const double *, int, long long int, const double *, double *, int, long long int, int);

typedef cublasStatus_t (*cublasZgemmStridedBatched_fn)(
    cublasHandle_t, cublasOperation_t, cublasOperation_t,
    int, int, int, const cuDoubleComplex *, const cuDoubleComplex *, int, long long int,
    const cuDoubleComplex *, int, long long int, const cuDoubleComplex *,
    cuDoubleComplex *, int, long long int, int);

struct Config {
    bool enabled = true;
    int num_moduli = 0; /* 0 = auto (S=15 for max_dim <= 1024, S=16 for max_dim > 1024) */
    int min_dim = 250;  /* N_crit harmonic-mean threshold */
    int thresh_m = 1;
    int thresh_n = 1;
    int thresh_k = 1;
    bool verbose = false;
    bool loaded = false;
};

pthread_mutex_t g_init_mu = PTHREAD_MUTEX_INITIALIZER;
Config g_cfg;
cublasDgemm_v2_fn g_real_dgemm = nullptr;
cublasZgemm_v2_fn g_real_zgemm = nullptr;
cublasDgemmStridedBatched_fn g_real_dgemm_batched = nullptr;
cublasZgemmStridedBatched_fn g_real_zgemm_batched = nullptr;
ozaki2::cublasGemmStridedBatchedExFn g_real_gemm_ex = nullptr;

thread_local bool g_in_ozaki2 = false;

int parse_env_int(const char *name, int fallback) {
    const char *v = getenv(name);
    if (!v || !*v) return fallback;
    return atoi(v);
}

int parse_num_moduli_env() {
    const char *v = getenv("OZAKI2_NUM_MODULI");
    if (!v || !*v || strcmp(v, "auto") == 0) return 0;
    int nm = atoi(v);
    if (nm <= 0) return 0;
    return (nm <= 15) ? 15 : 16;
}

int select_moduli(int m, int n, int k) {
    if (g_cfg.num_moduli == 15 || g_cfg.num_moduli == 16) {
        return g_cfg.num_moduli;
    }
    int max_dim = (m > n) ? ((m > k) ? m : k) : ((n > k) ? n : k);
    return (max_dim <= 1024) ? 15 : 16;
}

void init_interceptor() {
    if (g_cfg.loaded) return;
    pthread_mutex_lock(&g_init_mu);
    if (!g_cfg.loaded) {
        const char *mode = getenv("OZAKI2_MODE");
        if (mode && (strcmp(mode, "dgemm") == 0 || strcmp(mode, "passthrough") == 0)) {
            g_cfg.enabled = false;
        }
        g_cfg.num_moduli = parse_num_moduli_env();
        g_cfg.min_dim = parse_env_int("OZAKI2_MIN_DIM", 250);
        g_cfg.thresh_m = parse_env_int("OZAKI2_THRESHOLD_M", 1);
        g_cfg.thresh_n = parse_env_int("OZAKI2_THRESHOLD_N", 1);
        g_cfg.thresh_k = parse_env_int("OZAKI2_THRESHOLD_K", 1);
        g_cfg.verbose = (parse_env_int("OZAKI2_VERBOSE", 0) != 0);

        g_real_dgemm = (cublasDgemm_v2_fn)dlsym(RTLD_NEXT, "cublasDgemm_v2");
        g_real_zgemm = (cublasZgemm_v2_fn)dlsym(RTLD_NEXT, "cublasZgemm_v2");
        g_real_dgemm_batched = (cublasDgemmStridedBatched_fn)dlsym(RTLD_NEXT, "cublasDgemmStridedBatched");
        g_real_zgemm_batched = (cublasZgemmStridedBatched_fn)dlsym(RTLD_NEXT, "cublasZgemmStridedBatched");
        g_real_gemm_ex = (ozaki2::cublasGemmStridedBatchedExFn)dlsym(RTLD_NEXT, "cublasGemmStridedBatchedEx");
        if (g_cfg.verbose) {
            fprintf(stderr,
                    "[ozaki2_preload] initialized: enabled=%d S=%d (0=auto) min_dim=%d thresh=(%d,%d,%d)\n",
                    (int)g_cfg.enabled, g_cfg.num_moduli, g_cfg.min_dim,
                    g_cfg.thresh_m, g_cfg.thresh_n, g_cfg.thresh_k);
        }
        g_cfg.loaded = true;
    }
    pthread_mutex_unlock(&g_init_mu);
}

bool should_intercept(cublasHandle_t handle, int m, int n, int k) {
    init_interceptor();
    if (g_in_ozaki2 || !g_cfg.enabled || !g_real_gemm_ex) return false;
    if (m < g_cfg.thresh_m || n < g_cfg.thresh_n || k < g_cfg.thresh_k) return false;
    /* Guard INT32 accumulation K * 128^2 < 2^31 -> K <= 65536 */
    if (k > 65536) return false;
    double denom = (double)m * (double)n + (double)n * (double)k + (double)k * (double)m;
    if (denom <= 0.0) return false;
    if (3.0 * (double)m * (double)n * (double)k < (double)g_cfg.min_dim * denom) return false;
    cublasPointerMode_t pmode = CUBLAS_POINTER_MODE_HOST;
    if (cublasGetPointerMode(handle, &pmode) != CUBLAS_STATUS_SUCCESS) return false;
    return pmode == CUBLAS_POINTER_MODE_HOST;
}

struct ReentrancyGuard {
    bool prev;
    ReentrancyGuard() : prev(g_in_ozaki2) { g_in_ozaki2 = true; }
    ~ReentrancyGuard() { g_in_ozaki2 = prev; }
};

} /* namespace */

extern "C" __attribute__((visibility("default"))) cublasStatus_t cublasDgemm_v2(
    cublasHandle_t handle,
    cublasOperation_t transa, cublasOperation_t transb,
    int m, int n, int k,
    const double *alpha,
    const double *A, int lda,
    const double *B, int ldb,
    const double *beta,
    double *C, int ldc) {
    init_interceptor();
    if (!should_intercept(handle, m, n, k)) {
        if (!g_real_dgemm) return CUBLAS_STATUS_NOT_INITIALIZED;
        return g_real_dgemm(handle, transa, transb, m, n, k, alpha, A, lda, B, ldb, beta, C, ldc);
    }
    if (!alpha || !beta) return CUBLAS_STATUS_INVALID_VALUE;
    int S = select_moduli(m, n, k);
    if (g_cfg.verbose) {
        fprintf(stderr, "[ozaki2_preload] cublasDgemm_v2 (%dx%dx%d, S=%d)\n",
                m, n, k, S);
    }
    ReentrancyGuard guard;
    return ozaki2::run_dgemm_strided_batched(
        handle, g_real_gemm_ex, S,
        transa, transb, m, n, k,
        *alpha, A, lda, 0, B, ldb, 0, *beta, C, ldc, 0, 1);
}

extern "C" __attribute__((visibility("default"))) cublasStatus_t cublasDgemmStridedBatched(
    cublasHandle_t handle,
    cublasOperation_t transa, cublasOperation_t transb,
    int m, int n, int k,
    const double *alpha,
    const double *A, int lda, long long int strideA,
    const double *B, int ldb, long long int strideB,
    const double *beta,
    double *C, int ldc, long long int strideC,
    int batchCount) {
    init_interceptor();
    if (!should_intercept(handle, m, n, k) || batchCount <= 0) {
        if (!g_real_dgemm_batched) return CUBLAS_STATUS_NOT_INITIALIZED;
        return g_real_dgemm_batched(
            handle, transa, transb, m, n, k,
            alpha, A, lda, strideA, B, ldb, strideB, beta, C, ldc, strideC, batchCount);
    }
    if (!alpha || !beta) return CUBLAS_STATUS_INVALID_VALUE;
    int S = select_moduli(m, n, k);
    if (g_cfg.verbose) {
        fprintf(stderr, "[ozaki2_preload] cublasDgemmStridedBatched (%dx%dx%d x %d, S=%d)\n",
                m, n, k, batchCount, S);
    }
    ReentrancyGuard guard;
    return ozaki2::run_dgemm_strided_batched(
        handle, g_real_gemm_ex, S,
        transa, transb, m, n, k,
        *alpha, A, lda, strideA, B, ldb, strideB, *beta, C, ldc, strideC, batchCount);
}

extern "C" __attribute__((visibility("default"))) cublasStatus_t cublasZgemm_v2(
    cublasHandle_t handle,
    cublasOperation_t transa, cublasOperation_t transb,
    int m, int n, int k,
    const cuDoubleComplex *alpha,
    const cuDoubleComplex *A, int lda,
    const cuDoubleComplex *B, int ldb,
    const cuDoubleComplex *beta,
    cuDoubleComplex *C, int ldc) {
    init_interceptor();
    if (!should_intercept(handle, m, n, k)) {
        if (!g_real_zgemm) return CUBLAS_STATUS_NOT_INITIALIZED;
        return g_real_zgemm(handle, transa, transb, m, n, k, alpha, A, lda, B, ldb, beta, C, ldc);
    }
    if (!alpha || !beta) return CUBLAS_STATUS_INVALID_VALUE;
    int S = select_moduli(m, n, k);
    if (g_cfg.verbose) {
        fprintf(stderr, "[ozaki2_preload] cublasZgemm_v2 (%dx%dx%d, S=%d)\n",
                m, n, k, S);
    }
    ReentrancyGuard guard;
    return ozaki2::run_zgemm_strided_batched(
        handle, g_real_gemm_ex, S,
        transa, transb, m, n, k,
        *alpha, A, lda, 0, B, ldb, 0, *beta, C, ldc, 0, 1);
}

extern "C" __attribute__((visibility("default"))) cublasStatus_t cublasGemmEx(
    cublasHandle_t handle,
    cublasOperation_t transa, cublasOperation_t transb,
    int m, int n, int k,
    const void *alpha,
    const void *A, cudaDataType_t Atype, int lda,
    const void *B, cudaDataType_t Btype, int ldb,
    const void *beta,
    void *C, cudaDataType_t Ctype, int ldc,
    cublasComputeType_t computeType,
    cublasGemmAlgo_t algo) {
    init_interceptor();
    bool is_f64 = (Atype == CUDA_R_64F && Btype == CUDA_R_64F && Ctype == CUDA_R_64F);
    bool is_c64 = (Atype == CUDA_C_64F && Btype == CUDA_C_64F && Ctype == CUDA_C_64F);
    if ((is_f64 || is_c64) && should_intercept(handle, m, n, k)) {
        if (!alpha || !beta) return CUBLAS_STATUS_INVALID_VALUE;
        int S = select_moduli(m, n, k);
        if (g_cfg.verbose) {
            fprintf(stderr, "[ozaki2_preload] cublasGemmEx (%s %dx%dx%d, S=%d)\n",
                    is_f64 ? "D" : "Z", m, n, k, S);
        }
        ReentrancyGuard guard;
        if (is_f64) {
            return ozaki2::run_dgemm_strided_batched(
                handle, g_real_gemm_ex, S,
                transa, transb, m, n, k,
                *reinterpret_cast<const double *>(alpha),
                reinterpret_cast<const double *>(A), lda, 0,
                reinterpret_cast<const double *>(B), ldb, 0,
                *reinterpret_cast<const double *>(beta),
                reinterpret_cast<double *>(C), ldc, 0, 1);
        }
        return ozaki2::run_zgemm_strided_batched(
            handle, g_real_gemm_ex, S,
            transa, transb, m, n, k,
            *reinterpret_cast<const cuDoubleComplex *>(alpha),
            reinterpret_cast<const cuDoubleComplex *>(A), lda, 0,
            reinterpret_cast<const cuDoubleComplex *>(B), ldb, 0,
            *reinterpret_cast<const cuDoubleComplex *>(beta),
            reinterpret_cast<cuDoubleComplex *>(C), ldc, 0, 1);
    }
    typedef cublasStatus_t (*cublasGemmExFn)(
        cublasHandle_t, cublasOperation_t, cublasOperation_t,
        int, int, int, const void *, const void *, cudaDataType_t, int,
        const void *, cudaDataType_t, int, const void *, void *, cudaDataType_t, int,
        cublasComputeType_t, cublasGemmAlgo_t);
    static cublasGemmExFn real_gemm_ex_single =
        (cublasGemmExFn)dlsym(RTLD_NEXT, "cublasGemmEx");
    if (!real_gemm_ex_single) return CUBLAS_STATUS_NOT_INITIALIZED;
    return real_gemm_ex_single(handle, transa, transb, m, n, k,
                               alpha, A, Atype, lda, B, Btype, ldb,
                               beta, C, Ctype, ldc, computeType, algo);
}

extern "C" __attribute__((visibility("default"))) cublasStatus_t cublasGemmStridedBatchedEx(
    cublasHandle_t handle,
    cublasOperation_t transa, cublasOperation_t transb,
    int m, int n, int k,
    const void *alpha,
    const void *A, cudaDataType_t Atype, int lda, long long int strideA,
    const void *B, cudaDataType_t Btype, int ldb, long long int strideB,
    const void *beta,
    void *C, cudaDataType_t Ctype, int ldc, long long int strideC,
    int batchCount,
    cublasComputeType_t computeType,
    cublasGemmAlgo_t algo) {
    init_interceptor();
    bool is_f64 = (Atype == CUDA_R_64F && Btype == CUDA_R_64F && Ctype == CUDA_R_64F);
    bool is_c64 = (Atype == CUDA_C_64F && Btype == CUDA_C_64F && Ctype == CUDA_C_64F);
    if ((is_f64 || is_c64) && batchCount > 0 && should_intercept(handle, m, n, k)) {
        if (!alpha || !beta) return CUBLAS_STATUS_INVALID_VALUE;
        int S = select_moduli(m, n, k);
        if (g_cfg.verbose) {
            fprintf(stderr, "[ozaki2_preload] cublasGemmStridedBatchedEx (%s %dx%dx%d x %d, S=%d)\n",
                    is_f64 ? "D" : "Z", m, n, k, batchCount, S);
        }
        ReentrancyGuard guard;
        if (is_f64) {
            return ozaki2::run_dgemm_strided_batched(
                handle, g_real_gemm_ex, S,
                transa, transb, m, n, k,
                *reinterpret_cast<const double *>(alpha),
                reinterpret_cast<const double *>(A), lda, strideA,
                reinterpret_cast<const double *>(B), ldb, strideB,
                *reinterpret_cast<const double *>(beta),
                reinterpret_cast<double *>(C), ldc, strideC, batchCount);
        }
        return ozaki2::run_zgemm_strided_batched(
            handle, g_real_gemm_ex, S,
            transa, transb, m, n, k,
            *reinterpret_cast<const cuDoubleComplex *>(alpha),
            reinterpret_cast<const cuDoubleComplex *>(A), lda, strideA,
            reinterpret_cast<const cuDoubleComplex *>(B), ldb, strideB,
            *reinterpret_cast<const cuDoubleComplex *>(beta),
            reinterpret_cast<cuDoubleComplex *>(C), ldc, strideC, batchCount);
    }
    if (!g_real_gemm_ex) return CUBLAS_STATUS_NOT_INITIALIZED;
    return g_real_gemm_ex(handle, transa, transb, m, n, k,
                          alpha, A, Atype, lda, strideA, B, Btype, ldb, strideB,
                          beta, C, Ctype, ldc, strideC, batchCount, computeType, algo);
}

extern "C" __attribute__((visibility("default"))) cublasStatus_t cublasZgemmStridedBatched(
    cublasHandle_t handle,
    cublasOperation_t transa, cublasOperation_t transb,
    int m, int n, int k,
    const cuDoubleComplex *alpha,
    const cuDoubleComplex *A, int lda, long long int strideA,
    const cuDoubleComplex *B, int ldb, long long int strideB,
    const cuDoubleComplex *beta,
    cuDoubleComplex *C, int ldc, long long int strideC,
    int batchCount) {
    init_interceptor();
    if (!should_intercept(handle, m, n, k) || batchCount <= 0) {
        if (!g_real_zgemm_batched) return CUBLAS_STATUS_NOT_INITIALIZED;
        return g_real_zgemm_batched(
            handle, transa, transb, m, n, k,
            alpha, A, lda, strideA, B, ldb, strideB, beta, C, ldc, strideC, batchCount);
    }
    if (!alpha || !beta) return CUBLAS_STATUS_INVALID_VALUE;
    int S = select_moduli(m, n, k);
    if (g_cfg.verbose) {
        fprintf(stderr, "[ozaki2_preload] cublasZgemmStridedBatched (%dx%dx%d x %d, S=%d)\n",
                m, n, k, batchCount, S);
    }
    ReentrancyGuard guard;
    return ozaki2::run_zgemm_strided_batched(
        handle, g_real_gemm_ex, S,
        transa, transb, m, n, k,
        *alpha, A, lda, strideA, B, ldb, strideB, *beta, C, ldc, strideC, batchCount);
}
