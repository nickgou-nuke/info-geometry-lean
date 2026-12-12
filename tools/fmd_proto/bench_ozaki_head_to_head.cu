#include <cublas_v2.h>
#include <cuda_runtime.h>
#include <dlfcn.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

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

typedef cublasStatus_t (*dgemm_fn_t)(
    cublasHandle_t, cublasOperation_t, cublasOperation_t,
    int, int, int, const double *, const double *, int,
    const double *, int, const double *, double *, int);

typedef cublasStatus_t (*zgemm_fn_t)(
    cublasHandle_t, cublasOperation_t, cublasOperation_t,
    int, int, int, const cuDoubleComplex *, const cuDoubleComplex *, int,
    const cuDoubleComplex *, int, const cuDoubleComplex *, cuDoubleComplex *, int);

typedef cublasStatus_t (*dgemm_batched_fn_t)(
    cublasHandle_t, cublasOperation_t, cublasOperation_t,
    int, int, int, const double *, const double *, int, long long int,
    const double *, int, long long int, const double *, double *, int, long long int, int);

typedef cublasStatus_t (*zgemm_batched_fn_t)(
    cublasHandle_t, cublasOperation_t, cublasOperation_t,
    int, int, int, const cuDoubleComplex *, const cuDoubleComplex *, int, long long int,
    const cuDoubleComplex *, int, long long int, const cuDoubleComplex *,
    cuDoubleComplex *, int, long long int, int);

static double prng_next(uint64_t *rng) {
    *rng = (*rng) * 6364136223846793005ULL + 1442695040888963407ULL;
    return (double)(int64_t)((*rng) >> 11) / (double)(1ULL << 52);
}

struct BenchCase {
    const char *name;
    int M, N, K;
    int batch;
    int reps;
    bool is_complex;
};

static void run_case(
    cublasHandle_t handle,
    dgemm_fn_t ref_dgemm, zgemm_fn_t ref_zgemm,
    dgemm_batched_fn_t ref_dgemm_b, zgemm_batched_fn_t ref_zgemm_b,
    const BenchCase &bc) {
    int M = bc.M, N = bc.N, K = bc.K, B = bc.batch;
    long long int strideA = (long long int)M * K;
    long long int strideB = (long long int)K * N;
    long long int strideC = (long long int)M * N;
    size_t nA = (size_t)B * (size_t)strideA;
    size_t nB = (size_t)B * (size_t)strideB;
    size_t nC = (size_t)B * (size_t)strideC;

    cudaEvent_t ev0, ev1;
    CUDA_CHECK(cudaEventCreate(&ev0));
    CUDA_CHECK(cudaEventCreate(&ev1));

    uint64_t rng = 0x9e3779b97f4a7c15ULL ^ (uint64_t)(M * 131 + B * 17 + (bc.is_complex ? 7 : 0));

    if (!bc.is_complex) {
        double *hA = (double *)malloc(nA * sizeof(double));
        double *hB = (double *)malloc(nB * sizeof(double));
        double *hC = (double *)malloc(nC * sizeof(double));
        double *hRef = (double *)malloc(nC * sizeof(double));
        for (int b = 0; b < B; ++b) {
            double sc = exp(-0.02 * (double)(b % 16));
            for (int k = 0; k < K; ++k) {
                for (int i = 0; i < M; ++i) {
                    hA[(size_t)b * strideA + (size_t)k * M + i] =
                        sc * exp(-0.01 * (double)((i - k) * (i - k) % 32)) * (0.4 + 0.6 * prng_next(&rng));
                }
            }
            for (int j = 0; j < N; ++j) {
                for (int k = 0; k < K; ++k) {
                    hB[(size_t)b * strideB + (size_t)j * K + k] =
                        exp(0.015 * (double)(j % 16)) * (0.4 + 0.6 * prng_next(&rng));
                }
            }
        }
        double *dA, *dB, *dC, *dRef;
        CUDA_CHECK(cudaMalloc(&dA, nA * sizeof(double)));
        CUDA_CHECK(cudaMalloc(&dB, nB * sizeof(double)));
        CUDA_CHECK(cudaMalloc(&dC, nC * sizeof(double)));
        CUDA_CHECK(cudaMalloc(&dRef, nC * sizeof(double)));
        CUDA_CHECK(cudaMemcpy(dA, hA, nA * sizeof(double), cudaMemcpyHostToDevice));
        CUDA_CHECK(cudaMemcpy(dB, hB, nB * sizeof(double), cudaMemcpyHostToDevice));

        double one = 1.0, zero = 0.0;
        if (B == 1) {
            CUBLAS_CHECK(ref_dgemm(handle, CUBLAS_OP_N, CUBLAS_OP_N, M, N, K,
                                   &one, dA, M, dB, K, &zero, dRef, M));
            CUBLAS_CHECK(cublasDgemm(handle, CUBLAS_OP_N, CUBLAS_OP_N, M, N, K,
                                     &one, dA, M, dB, K, &zero, dC, M));
        } else {
            CUBLAS_CHECK(ref_dgemm_b(handle, CUBLAS_OP_N, CUBLAS_OP_N, M, N, K,
                                     &one, dA, M, strideA, dB, K, strideB, &zero, dRef, M, strideC, B));
            CUBLAS_CHECK(cublasDgemmStridedBatched(handle, CUBLAS_OP_N, CUBLAS_OP_N, M, N, K,
                                                   &one, dA, M, strideA, dB, K, strideB, &zero, dC, M, strideC, B));
        }
        CUDA_CHECK(cudaDeviceSynchronize());

        CUDA_CHECK(cudaEventRecord(ev0));
        for (int r = 0; r < bc.reps; ++r) {
            if (B == 1) {
                CUBLAS_CHECK(cublasDgemm(handle, CUBLAS_OP_N, CUBLAS_OP_N, M, N, K,
                                         &one, dA, M, dB, K, &zero, dC, M));
            } else {
                CUBLAS_CHECK(cublasDgemmStridedBatched(handle, CUBLAS_OP_N, CUBLAS_OP_N, M, N, K,
                                                       &one, dA, M, strideA, dB, K, strideB, &zero, dC, M, strideC, B));
            }
        }
        CUDA_CHECK(cudaEventRecord(ev1));
        CUDA_CHECK(cudaEventSynchronize(ev1));
        float ms = 0.0f;
        CUDA_CHECK(cudaEventElapsedTime(&ms, ev0, ev1));
        ms /= bc.reps;

        CUDA_CHECK(cudaMemcpy(hC, dC, nC * sizeof(double), cudaMemcpyDeviceToHost));
        CUDA_CHECK(cudaMemcpy(hRef, dRef, nC * sizeof(double), cudaMemcpyDeviceToHost));
        double max_abs = 0.0, frob_err2 = 0.0, frob_ref2 = 0.0;
        for (size_t i = 0; i < nC; ++i) {
            double d = hC[i] - hRef[i];
            if (fabs(d) > max_abs) max_abs = fabs(d);
            frob_err2 += d * d;
            frob_ref2 += hRef[i] * hRef[i];
        }
        double rel_frob = sqrt(frob_err2 / (frob_ref2 > 0.0 ? frob_ref2 : 1.0));
        double gflops = ((double)B * 2.0 * M * N * K) / (ms * 1e6);
        printf("%-22s | Real    | %4dx%4dx%4d x%3d | %8.3f ms | %8.1f GFLOP/s | max=%.2e | rel=%.2e\n",
               bc.name, M, N, K, B, ms, gflops, max_abs, rel_frob);

        cudaFree(dA); cudaFree(dB); cudaFree(dC); cudaFree(dRef);
        free(hA); free(hB); free(hC); free(hRef);
    } else {
        cuDoubleComplex *hA = (cuDoubleComplex *)malloc(nA * sizeof(cuDoubleComplex));
        cuDoubleComplex *hB = (cuDoubleComplex *)malloc(nB * sizeof(cuDoubleComplex));
        cuDoubleComplex *hC = (cuDoubleComplex *)malloc(nC * sizeof(cuDoubleComplex));
        cuDoubleComplex *hRef = (cuDoubleComplex *)malloc(nC * sizeof(cuDoubleComplex));
        for (int b = 0; b < B; ++b) {
            double sc = exp(-0.02 * (double)(b % 16));
            for (size_t k = 0; k < (size_t)strideA; ++k) {
                hA[(size_t)b * strideA + k] = make_cuDoubleComplex(
                    sc * (0.4 + 0.5 * prng_next(&rng)),
                    sc * (0.35 * prng_next(&rng)));
            }
            for (size_t k = 0; k < (size_t)strideB; ++k) {
                hB[(size_t)b * strideB + k] = make_cuDoubleComplex(
                    0.45 + 0.5 * prng_next(&rng),
                    -0.3 * prng_next(&rng));
            }
        }
        cuDoubleComplex *dA, *dB, *dC, *dRef;
        CUDA_CHECK(cudaMalloc(&dA, nA * sizeof(cuDoubleComplex)));
        CUDA_CHECK(cudaMalloc(&dB, nB * sizeof(cuDoubleComplex)));
        CUDA_CHECK(cudaMalloc(&dC, nC * sizeof(cuDoubleComplex)));
        CUDA_CHECK(cudaMalloc(&dRef, nC * sizeof(cuDoubleComplex)));
        CUDA_CHECK(cudaMemcpy(dA, hA, nA * sizeof(cuDoubleComplex), cudaMemcpyHostToDevice));
        CUDA_CHECK(cudaMemcpy(dB, hB, nB * sizeof(cuDoubleComplex), cudaMemcpyHostToDevice));

        cuDoubleComplex one = make_cuDoubleComplex(1.0, 0.0);
        cuDoubleComplex zero = make_cuDoubleComplex(0.0, 0.0);
        if (B == 1) {
            CUBLAS_CHECK(ref_zgemm(handle, CUBLAS_OP_N, CUBLAS_OP_N, M, N, K,
                                   &one, dA, M, dB, K, &zero, dRef, M));
            CUBLAS_CHECK(cublasZgemm(handle, CUBLAS_OP_N, CUBLAS_OP_N, M, N, K,
                                     &one, dA, M, dB, K, &zero, dC, M));
        } else {
            CUBLAS_CHECK(ref_zgemm_b(handle, CUBLAS_OP_N, CUBLAS_OP_N, M, N, K,
                                     &one, dA, M, strideA, dB, K, strideB, &zero, dRef, M, strideC, B));
            CUBLAS_CHECK(cublasZgemmStridedBatched(handle, CUBLAS_OP_N, CUBLAS_OP_N, M, N, K,
                                                   &one, dA, M, strideA, dB, K, strideB, &zero, dC, M, strideC, B));
        }
        CUDA_CHECK(cudaDeviceSynchronize());

        CUDA_CHECK(cudaEventRecord(ev0));
        for (int r = 0; r < bc.reps; ++r) {
            if (B == 1) {
                CUBLAS_CHECK(cublasZgemm(handle, CUBLAS_OP_N, CUBLAS_OP_N, M, N, K,
                                         &one, dA, M, dB, K, &zero, dC, M));
            } else {
                CUBLAS_CHECK(cublasZgemmStridedBatched(handle, CUBLAS_OP_N, CUBLAS_OP_N, M, N, K,
                                                       &one, dA, M, strideA, dB, K, strideB, &zero, dC, M, strideC, B));
            }
        }
        CUDA_CHECK(cudaEventRecord(ev1));
        CUDA_CHECK(cudaEventSynchronize(ev1));
        float ms = 0.0f;
        CUDA_CHECK(cudaEventElapsedTime(&ms, ev0, ev1));
        ms /= bc.reps;

        CUDA_CHECK(cudaMemcpy(hC, dC, nC * sizeof(cuDoubleComplex), cudaMemcpyDeviceToHost));
        CUDA_CHECK(cudaMemcpy(hRef, dRef, nC * sizeof(cuDoubleComplex), cudaMemcpyDeviceToHost));
        double max_abs = 0.0, frob_err2 = 0.0, frob_ref2 = 0.0;
        for (size_t i = 0; i < nC; ++i) {
            double dr = hC[i].x - hRef[i].x;
            double di = hC[i].y - hRef[i].y;
            double e2 = dr * dr + di * di;
            double r2 = hRef[i].x * hRef[i].x + hRef[i].y * hRef[i].y;
            double e = sqrt(e2);
            if (e > max_abs) max_abs = e;
            frob_err2 += e2;
            frob_ref2 += r2;
        }
        double rel_frob = sqrt(frob_err2 / (frob_ref2 > 0.0 ? frob_ref2 : 1.0));
        double gflops = ((double)B * 8.0 * M * N * K) / (ms * 1e6);
        printf("%-22s | Complex | %4dx%4dx%4d x%3d | %8.3f ms | %8.1f GFLOP/s | max=%.2e | rel=%.2e\n",
               bc.name, M, N, K, B, ms, gflops, max_abs, rel_frob);

        cudaFree(dA); cudaFree(dB); cudaFree(dC); cudaFree(dRef);
        free(hA); free(hB); free(hC); free(hRef);
    }

    CUDA_CHECK(cudaEventDestroy(ev0));
    CUDA_CHECK(cudaEventDestroy(ev1));
}

int main(int argc, char **argv) {
    const char *label = (argc > 1) ? argv[1] : "run";

    void *lib = dlopen("libcublas.so", RTLD_LAZY | RTLD_LOCAL);
    if (!lib) {
        fprintf(stderr, "dlopen(libcublas.so) failed: %s\n", dlerror());
        return 1;
    }
    dgemm_fn_t ref_dgemm = (dgemm_fn_t)dlsym(lib, "cublasDgemm_v2");
    zgemm_fn_t ref_zgemm = (zgemm_fn_t)dlsym(lib, "cublasZgemm_v2");
    dgemm_batched_fn_t ref_dgemm_b = (dgemm_batched_fn_t)dlsym(lib, "cublasDgemmStridedBatched");
    zgemm_batched_fn_t ref_zgemm_b = (zgemm_batched_fn_t)dlsym(lib, "cublasZgemmStridedBatched");
    if (!ref_dgemm || !ref_zgemm || !ref_dgemm_b || !ref_zgemm_b) {
        fprintf(stderr, "Failed to resolve reference cuBLAS symbols\n");
        return 1;
    }

    cudaDeviceProp prop;
    CUDA_CHECK(cudaGetDeviceProperties(&prop, 0));
    printf("=== %s (GPU: %s sm_%d%d) ===\n", label, prop.name, prop.major, prop.minor);

    cublasHandle_t handle;
    CUBLAS_CHECK(cublasCreate(&handle));

    const BenchCase cases[] = {
        {"batch_64x256_real",    64,   64,   64,   256, 20, false},
        {"batch_64x256_cplx",    64,   64,   64,   256, 15, true},
        {"batch_128x64_real",   128,  128,  128,    64, 15, false},
        {"batch_128x64_cplx",   128,  128,  128,    64, 10, true},
        {"single_256_real",     256,  256,  256,     1, 20, false},
        {"single_256_cplx",     256,  256,  256,     1, 15, true},
        {"single_512_real",     512,  512,  512,     1, 15, false},
        {"single_512_cplx",     512,  512,  512,     1, 10, true},
        {"single_1024_real",   1024, 1024, 1024,     1, 10, false},
        {"single_1024_cplx",   1024, 1024, 1024,     1,  6, true},
        {"single_2048_real",    2048, 2048, 2048,     1,  6, false},
        {"single_2048_cplx",    2048, 2048, 2048,     1,  4, true},
        {"fmd_unfold_4096x256_r", 4096, 256, 4096,    1,  6, false},
        {"fmd_unfold_4096x256_z", 4096, 256, 4096,    1,  4, true},
        {"thin_8192x64_real",     8192,  64,   64,    1, 15, false},
        {"thin_8192x64_cplx",     8192,  64,   64,    1, 10, true},
    };
    int n_cases = (int)(sizeof(cases) / sizeof(cases[0]));
    for (int i = 0; i < n_cases; ++i) {
        run_case(handle, ref_dgemm, ref_zgemm, ref_dgemm_b, ref_zgemm_b, cases[i]);
    }

    cublasDestroy(handle);
    dlclose(lib);
    return 0;
}
