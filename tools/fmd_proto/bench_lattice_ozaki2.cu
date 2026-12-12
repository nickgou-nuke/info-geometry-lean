/*
 * Reproducible GB10 (sm_121) Benchmark & Verification Suite for 24D Lattice-Quantized Ozaki-II CRT GEMM
 *
 * Build command:
 *   /usr/local/cuda/bin/nvcc -O3 -arch=sm_121 -ccbin /usr/bin/g++ \
 *     -I/home/goutev/repos/info-geometry-lean/tools/fmd_proto \
 *     /home/goutev/repos/info-geometry-lean/tools/fmd_proto/bench_lattice_ozaki2.cu \
 *     -o /tmp/bench_lattice_ozaki2 -lcublas -lm
 *
 * Run command:
 *   /tmp/bench_lattice_ozaki2
 */

#include <cublas_v2.h>
#include <cuda_runtime.h>
#include <float.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <vector>

#include "ozaki2_crt_engine.cuh"
#include "lattice_quantizer_24d.cuh"

static_assert(__LDBL_MANT_DIG__ == 113, "Requires IEEE binary128 long double");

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

/* Deterministic LCG PRNG matching bench_ozaki_head_to_head.cu */
static inline double prng_next(uint64_t *rng) {
    *rng = (*rng) * 6364136223846793005ULL + 1442695040888963407ULL;
    return (double)(int64_t)((*rng) >> 11) / (double)(1ULL << 52);
}

static inline double prng_uniform01(uint64_t *rng) {
    *rng = (*rng) * 6364136223846793005ULL + 1442695040888963407ULL;
    return (double)((*rng) >> 11) * 0x1.0p-53;
}

static inline double prng_normal(uint64_t *rng) {
    double u1 = prng_uniform01(rng);
    double u2 = prng_uniform01(rng);
    if (u1 < 1e-15) u1 = 1e-15;
    return sqrt(-2.0 * log(u1)) * cos(6.283185307179586476925286766559 * u2);
}

static inline long double ulp_f64(long double r) {
    long double ar = fabsl(r);
    if (ar < ldexpl(1.0L, -1022)) {
        return ldexpl(1.0L, -1074);
    }
    int exp = 0;
    frexpl(ar, &exp);
    return ldexpl(1.0L, exp - 1 - 52);
}

static inline double err_ulp_f64(double c, long double ref) {
    if (!isfinite(c)) return INFINITY;
    return (double)(fabsl((long double)c - ref) / ulp_f64(ref));
}

/* ============================================================================
 * GPU Kernels for Self-Test Parity and Suite A MSE Benchmark
 * ============================================================================ */

__global__ void gpu_quantize_test_kernel(
    const double *__restrict__ in_vecs,
    int64_t *__restrict__ out_e8_int2,
    int64_t *__restrict__ out_leech_num,
    int num_vecs) {
    int idx = (int)blockIdx.x * (int)blockDim.x + (int)threadIdx.x;
    if (idx >= num_vecs) return;
    const double *v = in_vecs + (size_t)idx * 24;
    int64_t *qe8 = out_e8_int2 + (size_t)idx * 24;
    int64_t *ql  = out_leech_num + (size_t)idx * 24;
    ozaki2_lattice::quantize_e8_3_int2_f64(v, qe8);
    ozaki2_lattice::quantize_leech24_num_f64(v, ql);
}

__global__ void gpu_e8_8d_test_kernel(
    const double *__restrict__ in_vecs,
    int64_t *__restrict__ out_e8_int2,
    int num_blocks) {
    int idx = (int)blockIdx.x * (int)blockDim.x + (int)threadIdx.x;
    if (idx >= num_blocks) return;
    ozaki2_lattice::quantize_e8_int2_f64(in_vecs + (size_t)idx * 8, out_e8_int2 + (size_t)idx * 8);
}

__global__ void gpu_suite_a_mse_kernel(
    const double *__restrict__ in_vecs,
    double *__restrict__ sqerr_z24,
    double *__restrict__ sqerr_e8,
    double *__restrict__ sqerr_leech,
    int num_vecs) {
    int idx = (int)blockIdx.x * (int)blockDim.x + (int)threadIdx.x;
    if (idx >= num_vecs) return;
    const double *v = in_vecs + (size_t)idx * 24;
    double qe8[24], ql[24];
    ozaki2_lattice::quantize_e8_3_24d_f64(v, qe8);
    ozaki2_lattice::quantize_leech24_f64(v, ql);
    double ez = 0.0, ee = 0.0, el = 0.0;
    for (int r = 0; r < 24; ++r) {
        double dz = v[r] - (double)llrint(v[r]);
        double de = v[r] - qe8[r];
        double dl = v[r] - ql[r];
        ez += dz * dz;
        ee += de * de;
        el += dl * dl;
    }
    sqerr_z24[idx] = ez;
    sqerr_e8[idx] = ee;
    sqerr_leech[idx] = el;
}

/* ============================================================================
 * Independent 8,192-Coset D24 Brute-Force Oracle (Host Binary128)
 * ============================================================================ */

static void build_lean_golay_codewords(std::vector<uint32_t> &cw_out) {
    cw_out.resize(4096);
    for (uint32_t mask = 0; mask < 4096; ++mask) {
        uint32_t w = 0u;
        for (int b = 0; b < 12; ++b) {
            if ((mask >> b) & 1u) w ^= ozaki2_lattice::kLeanGolayGen[b];
        }
        cw_out[mask] = w;
    }
}

static void brute_force_leech24_num_oracle(
    const double y[24], const std::vector<uint32_t> &golay_cw, int64_t a_best[24]) {
    const long double s8 = sqrtl(8.0L);
    long double w[24];
    int64_t q8[24];
    for (int i = 0; i < 24; ++i) {
        long double wy = (long double)y[i] * s8;
        int64_t q = 8LL * llrintl(wy * 0.125L);
        q8[i] = q;
        w[i] = wy - (long double)q;
    }

    long double best_d2 = 1e300L;
    int64_t best_rel[24];

    for (int t = 0; t < 2; ++t) {
        int64_t z0[24][2];
        long double cost0[24][2], flip_pen[24][2];
        int par0[24][2];
        for (int i = 0; i < 24; ++i) {
            for (int c = 0; c < 2; ++c) {
                long double m = (long double)(t + 2 * c);
                long double u = (w[i] - m) * 0.25L;
                int64_t z = llrintl(u);
                long double diff = u - (long double)z;
                z0[i][c] = z;
                cost0[i][c] = 16.0L * diff * diff;
                flip_pen[i][c] = 16.0L * (1.0L - 2.0L * fabsl(diff));
                if (flip_pen[i][c] < 0.0L) flip_pen[i][c] = 0.0L;
                par0[i][c] = (int)(z & 1LL);
            }
        }

        for (size_t idx = 0; idx < golay_cw.size(); ++idx) {
            uint32_t cw = golay_cw[idx];
            long double d2 = 0.0L;
            int par = 0;
            long double min_pen = 1e300L;
            int flip_i = 0;
            for (int i = 0; i < 24; ++i) {
                int c = (cw >> i) & 1u;
                d2 += cost0[i][c];
                par ^= par0[i][c];
                if (flip_pen[i][c] < min_pen) {
                    min_pen = flip_pen[i][c];
                    flip_i = i;
                }
            }
            if (par != t) d2 += min_pen;
            if (d2 < best_d2) {
                best_d2 = d2;
                for (int i = 0; i < 24; ++i) {
                    int c = (cw >> i) & 1u;
                    int64_t z = z0[i][c];
                    if (par != t && i == flip_i) {
                        long double m = (long double)(t + 2 * c);
                        long double u = (w[i] - m) * 0.25L;
                        z += (u >= (long double)z) ? 1LL : -1LL;
                    }
                    best_rel[i] = (int64_t)(t + 2 * c) + 4LL * z;
                }
            }
        }
    }

    for (int i = 0; i < 24; ++i) a_best[i] = best_rel[i] + q8[i];
}

static long double e8_dist2_ld(const double y[8], const int64_t q2[8]) {
    long double d2 = 0.0L;
    for (int i = 0; i < 8; ++i) {
        long double diff = (long double)y[i] - 0.5L * (long double)q2[i];
        d2 += diff * diff;
    }
    return d2;
}

static void brute_force_e8_int2_oracle(const double y[8], int64_t q2_best[8]) {
    /* Exhaustive over all 2^8 = 256 parity choices around floor/ceil for D_8 and D_8 + 0.5
     * evaluated in IEEE binary128 long double so |y[i]| >= 2^52 has zero y - 0.5 rounding error. */
    long double best_d2 = 1e300L;
    for (int half = 0; half < 2; ++half) {
        long double shift = half ? 0.5L : 0.0L;
        int64_t base[8];
        for (int i = 0; i < 8; ++i) base[i] = (int64_t)floorl((long double)y[i] - shift);
        for (int mask = 0; mask < 256; ++mask) {
            int64_t cand[8];
            int par = 0;
            long double d2 = 0.0L;
            for (int i = 0; i < 8; ++i) {
                cand[i] = base[i] + ((mask >> i) & 1);
                par ^= (int)(cand[i] & 1LL);
                long double diff = (long double)y[i] - ((long double)cand[i] + shift);
                d2 += diff * diff;
            }
            if (par == 0 && d2 < best_d2) {
                best_d2 = d2;
                for (int i = 0; i < 8; ++i) q2_best[i] = 2LL * cand[i] + half;
            }
        }
    }
}

/* ============================================================================
 * Self-Tests (Abort if any fail)
 * ============================================================================ */

static void run_self_tests(cublasHandle_t handle) {
    printf("=== Self-Tests ===\n");

    /* 1. Binary128 SQRT8_HI + SQRT8_LO precision check */
    long double s8_ref = sqrtl(8.0L);
    long double s8_dd = (long double)ozaki2_lattice::SQRT8_HI + (long double)ozaki2_lattice::SQRT8_LO;
    long double s8_err = fabsl(s8_dd - s8_ref);
    long double is8_ref = 1.0L / sqrtl(8.0L);
    long double is8_dd = (long double)ozaki2_lattice::INV_SQRT8_HI + (long double)ozaki2_lattice::INV_SQRT8_LO;
    long double is8_err = fabsl(is8_dd - is8_ref);
    printf("[SelfTest 1] SQRT8 double-double err = %.3Le (expect < 1e-30), INV_SQRT8 err = %.3Le\n",
           s8_err, is8_err);
    if (s8_err > 1e-30L || is8_err > 1e-31L) {
        fprintf(stderr, "FAIL: SQRT8 double-double precision check failed!\n");
        exit(1);
    }

    /* 2. Paley H24 orthogonality check */
    for (int i = 0; i < 24; ++i) {
        for (int j = 0; j < 24; ++j) {
            int s1 = 0, s2 = 0;
            for (int k = 0; k < 24; ++k) {
                s1 += (int)ozaki2_lattice::kH24[k][i] * (int)ozaki2_lattice::kH24[k][j];
                s2 += (int)ozaki2_lattice::kH24[i][k] * (int)ozaki2_lattice::kH24[j][k];
            }
            int expected = (i == j) ? 24 : 0;
            if (s1 != expected || s2 != expected) {
                fprintf(stderr, "FAIL: H24 orthogonality failed at (%d,%d): %d / %d\n", i, j, s1, s2);
                exit(1);
            }
        }
    }
    uint64_t rng = 0x123456789abcdef0ULL;
    double max_q24_rt_err = 0.0;
    for (int t = 0; t < 50; ++t) {
        double x[24], y[24], z[24];
        for (int i = 0; i < 24; ++i) x[i] = prng_normal(&rng) * 100.0;
        ozaki2_lattice::apply_q24_t(x, y);
        ozaki2_lattice::apply_q24(y, z);
        for (int i = 0; i < 24; ++i) {
            double e = fabs(z[i] - x[i]);
            if (e > max_q24_rt_err) max_q24_rt_err = e;
        }
    }
    printf("[SelfTest 2] Paley H24^T H24 = 24 I_24 exact; Q24 roundtrip max_err = %.3e\n", max_q24_rt_err);
    if (max_q24_rt_err > 1e-12) {
        fprintf(stderr, "FAIL: Q24 roundtrip error too high!\n");
        exit(1);
    }

    /* 3. E8 and Leech24 8,192-coset oracle + membership + Host/GPU parity */
    std::vector<uint32_t> golay_cw;
    build_lean_golay_codewords(golay_cw);

    const int N_TEST = 500;
    std::vector<double> test_vecs(N_TEST * 24);
    for (int v = 0; v < N_TEST; ++v) {
        if (v < 4) {
            /* Deep holes and special points in Lambda_24 */
            for (int i = 0; i < 24; ++i) test_vecs[v * 24 + i] = 0.0;
            if (v == 0) {
                test_vecs[v * 24 + 0] = 4.0 / sqrt(8.0);
            } else if (v == 1) {
                for (int i = 0; i < 4; ++i) test_vecs[v * 24 + i] = 2.0 / sqrt(8.0);
            } else if (v == 2) {
                test_vecs[v * 24 + 0] = 1.5 / sqrt(8.0);
                for (int i = 1; i < 24; ++i) test_vecs[v * 24 + i] = 0.5 / sqrt(8.0);
            } else {
                for (int i = 0; i < 24; ++i) test_vecs[v * 24 + i] = 1.0 / sqrt(8.0);
            }
        } else if (v < 100) {
            /* Large 10^15-scale vectors (mantissa stress test up to ~2^50..2^53) */
            double scale = (v < 50) ? 1e15 : ldexp(1.0, 52);
            for (int i = 0; i < 24; ++i) {
                test_vecs[v * 24 + i] = scale * (0.5 + prng_uniform01(&rng));
            }
        } else {
            /* Random uniform and Gaussian vectors */
            double scale = (v < 300) ? 10.0 : 1.0;
            for (int i = 0; i < 24; ++i) {
                test_vecs[v * 24 + i] = (v < 300) ? scale * (prng_uniform01(&rng) * 2.0 - 1.0)
                                                  : prng_normal(&rng);
            }
        }
    }

    /* Run GPU quantization kernel on the exact same 500 vectors */
    double *d_vecs = nullptr;
    int64_t *d_e8 = nullptr, *d_leech = nullptr;
    CUDA_CHECK(cudaMalloc(&d_vecs, N_TEST * 24 * sizeof(double)));
    CUDA_CHECK(cudaMalloc(&d_e8, N_TEST * 24 * sizeof(int64_t)));
    CUDA_CHECK(cudaMalloc(&d_leech, N_TEST * 24 * sizeof(int64_t)));
    CUDA_CHECK(cudaMemcpy(d_vecs, test_vecs.data(), N_TEST * 24 * sizeof(double), cudaMemcpyHostToDevice));
    gpu_quantize_test_kernel<<<(N_TEST + 127) / 128, 128>>>(d_vecs, d_e8, d_leech, N_TEST);
    CUDA_CHECK(cudaDeviceSynchronize());

    std::vector<int64_t> gpu_e8(N_TEST * 24), gpu_leech(N_TEST * 24);
    CUDA_CHECK(cudaMemcpy(gpu_e8.data(), d_e8, N_TEST * 24 * sizeof(int64_t), cudaMemcpyDeviceToHost));
    CUDA_CHECK(cudaMemcpy(gpu_leech.data(), d_leech, N_TEST * 24 * sizeof(int64_t), cudaMemcpyDeviceToHost));
    CUDA_CHECK(cudaFree(d_vecs));
    CUDA_CHECK(cudaFree(d_e8));
    CUDA_CHECK(cudaFree(d_leech));

    long double max_d2_gap_e8 = 0.0L;
    long double max_d2_gap_leech = 0.0L;
    int leech_exact_vec_matches = 0;
    int e8_exact_vec_matches = 0;
    int e8_membership_pass = 0;
    int gpu_host_e8_mismatches = 0;
    int gpu_host_leech_mismatches = 0;
    int leech_membership_pass = 0;
    const long double s8 = sqrtl(8.0L);

    for (int v = 0; v < N_TEST; ++v) {
        const double *y = &test_vecs[v * 24];

        /* E8 check (3 blocks of 8) across ALL 500 vectors (including 1e15 and 2^52) */
        int64_t e8_host[24], e8_or[24];
        ozaki2_lattice::quantize_e8_3_int2_f64(y, e8_host);
        bool e8_vec_ok = true;
        bool e8_mem_ok = true;
        for (int blk = 0; blk < 3; ++blk) {
            if (!ozaki2_lattice::verify_e8_int2(e8_host + blk * 8)) e8_mem_ok = false;
            brute_force_e8_int2_oracle(y + blk * 8, e8_or + blk * 8);
            long double d2_got = e8_dist2_ld(y + blk * 8, e8_host + blk * 8);
            long double d2_or  = e8_dist2_ld(y + blk * 8, e8_or + blk * 8);
            long double gap = fabsl(d2_got - d2_or);
            if (gap > max_d2_gap_e8) max_d2_gap_e8 = gap;
            if (d2_got > d2_or + 1e-18L || gap > 1e-18L) e8_vec_ok = false;
        }
        if (e8_mem_ok) ++e8_membership_pass;
        if (e8_vec_ok) ++e8_exact_vec_matches;
        for (int i = 0; i < 24; ++i) {
            if (e8_host[i] != gpu_e8[v * 24 + i]) ++gpu_host_e8_mismatches;
        }

        /* Leech check */
        int64_t l_host[24], l_or[24];
        ozaki2_lattice::quantize_leech24_num_f64(y, l_host);
        if (!ozaki2_lattice::verify_leech24_num(l_host)) {
            fprintf(stderr, "FAIL: Leech membership check failed at vec %d!\n", v);
            exit(1);
        }
        ++leech_membership_pass;

        for (int i = 0; i < 24; ++i) {
            if (l_host[i] != gpu_leech[v * 24 + i]) ++gpu_host_leech_mismatches;
        }

        brute_force_leech24_num_oracle(y, golay_cw, l_or);
        long double d2_cs = 0.0L, d2_or = 0.0L;
        bool vec_eq = true;
        for (int i = 0; i < 24; ++i) {
            long double wy = (long double)y[i] * s8;
            long double dc = wy - (long double)l_host[i];
            long double dor = wy - (long double)l_or[i];
            d2_cs += dc * dc;
            d2_or += dor * dor;
            if (l_host[i] != l_or[i]) vec_eq = false;
        }
        long double gap = fabsl(d2_cs - d2_or);
        if (gap > max_d2_gap_leech) max_d2_gap_leech = gap;
        if (vec_eq || gap < 1e-18L) ++leech_exact_vec_matches;
    }

    /* Adversarial [2^52, 2^52+1000) E8 checks (adv_e8_2p52_plus1_5coords + 1000 random vectors) */
    const int N_ADV_E8 = 1001;
    std::vector<double> adv_e8_vecs(N_ADV_E8 * 8);
    for (int i = 0; i < 5; ++i) adv_e8_vecs[i] = 0x1.0p52 + 1.0;
    for (int i = 5; i < 8; ++i) adv_e8_vecs[i] = 0.0;
    for (int v = 1; v < N_ADV_E8; ++v) {
        for (int i = 0; i < 8; ++i) {
            uint64_t r = (uint64_t)(prng_uniform01(&rng) * 1000.0);
            adv_e8_vecs[v * 8 + i] = (double)(0x10000000000000ULL + r);
        }
    }
    double *d_adv_e8 = nullptr;
    int64_t *d_adv_e8_out = nullptr;
    CUDA_CHECK(cudaMalloc(&d_adv_e8, N_ADV_E8 * 8 * sizeof(double)));
    CUDA_CHECK(cudaMalloc(&d_adv_e8_out, N_ADV_E8 * 8 * sizeof(int64_t)));
    CUDA_CHECK(cudaMemcpy(d_adv_e8, adv_e8_vecs.data(), N_ADV_E8 * 8 * sizeof(double), cudaMemcpyHostToDevice));
    gpu_e8_8d_test_kernel<<<(N_ADV_E8 + 127) / 128, 128>>>(d_adv_e8, d_adv_e8_out, N_ADV_E8);
    CUDA_CHECK(cudaDeviceSynchronize());
    std::vector<int64_t> gpu_adv_e8(N_ADV_E8 * 8);
    CUDA_CHECK(cudaMemcpy(gpu_adv_e8.data(), d_adv_e8_out, N_ADV_E8 * 8 * sizeof(int64_t), cudaMemcpyDeviceToHost));
    CUDA_CHECK(cudaFree(d_adv_e8));
    CUDA_CHECK(cudaFree(d_adv_e8_out));

    int adv_e8_exact = 0;
    int adv_e8_mem_pass = 0;
    int adv_e8_gpu_diff = 0;
    long double adv_e8_max_gap = 0.0L;
    for (int v = 0; v < N_ADV_E8; ++v) {
        const double *yv = &adv_e8_vecs[v * 8];
        int64_t qh[8], qo[8];
        ozaki2_lattice::quantize_e8_int2_f64(yv, qh);
        brute_force_e8_int2_oracle(yv, qo);
        if (ozaki2_lattice::verify_e8_int2(qh)) ++adv_e8_mem_pass;
        for (int i = 0; i < 8; ++i) {
            if (qh[i] != gpu_adv_e8[v * 8 + i]) ++adv_e8_gpu_diff;
        }
        long double d2_got = e8_dist2_ld(yv, qh);
        long double d2_or  = e8_dist2_ld(yv, qo);
        long double gap = fabsl(d2_got - d2_or);
        if (gap > adv_e8_max_gap) adv_e8_max_gap = gap;
        if (v == 0 && (fabsl(d2_got - 1.0L) > 1e-18L || fabsl(d2_or - 1.0L) > 1e-18L)) {
            fprintf(stderr, "FAIL: adv_e8_2p52_plus1_5coords d2_got=%.6Lf d2_or=%.6Lf (expected 1.0)\n",
                    d2_got, d2_or);
            exit(1);
        }
        if (gap <= 1e-18L) ++adv_e8_exact;
    }

    printf("[SelfTest 3] E8 oracle: %d/%d exact (max |d2_got - d2_or| = %.3Le, mem=%d/%d); adv_[2^52,2^52+1000): %d/%d exact (max_gap=%.3Le, mem=%d/%d, gpu_diff=%d); Leech 8192-coset oracle: %d/%d exact (max |d2_cs - d2_or| = %.3Le); membership=%d/%d; GPU/Host diff=(%d,%d)\n",
           e8_exact_vec_matches, N_TEST, max_d2_gap_e8, e8_membership_pass, N_TEST,
           adv_e8_exact, N_ADV_E8, adv_e8_max_gap, adv_e8_mem_pass, N_ADV_E8, adv_e8_gpu_diff,
           leech_exact_vec_matches, N_TEST, max_d2_gap_leech,
           leech_membership_pass, N_TEST,
           gpu_host_e8_mismatches, gpu_host_leech_mismatches);
    if (e8_exact_vec_matches != N_TEST || e8_membership_pass != N_TEST ||
        adv_e8_exact != N_ADV_E8 || adv_e8_mem_pass != N_ADV_E8 || adv_e8_gpu_diff != 0 ||
        leech_exact_vec_matches != N_TEST ||
        gpu_host_e8_mismatches != 0 || gpu_host_leech_mismatches != 0 ||
        leech_membership_pass != N_TEST) {
        fprintf(stderr, "FAIL: Lattice oracle / parity / membership self-test failed!\n");
        exit(1);
    }

    /* 4. QUANT_Z24 (S=16, b=53) parity vs unmodified ozaki2::run_dgemm_strided_batched */
    {
        const int M = 70, N = 64, K = 70, B = 4;
        size_t nA = (size_t)B * M * K, nB = (size_t)B * K * N, nC = (size_t)B * M * N;
        std::vector<double> hA(nA), hB(nB), hC1(nC), hC2(nC);
        for (size_t i = 0; i < nA; ++i) hA[i] = prng_normal(&rng);
        for (size_t i = 0; i < nB; ++i) hB[i] = prng_normal(&rng);

        double *dA, *dB, *dC1, *dC2;
        CUDA_CHECK(cudaMalloc(&dA, nA * sizeof(double)));
        CUDA_CHECK(cudaMalloc(&dB, nB * sizeof(double)));
        CUDA_CHECK(cudaMalloc(&dC1, nC * sizeof(double)));
        CUDA_CHECK(cudaMalloc(&dC2, nC * sizeof(double)));
        CUDA_CHECK(cudaMemcpy(dA, hA.data(), nA * sizeof(double), cudaMemcpyHostToDevice));
        CUDA_CHECK(cudaMemcpy(dB, hB.data(), nB * sizeof(double), cudaMemcpyHostToDevice));

        CUBLAS_CHECK(ozaki2::run_dgemm_strided_batched(
            handle, cublasGemmStridedBatchedEx, 16, CUBLAS_OP_N, CUBLAS_OP_N,
            M, N, K, 1.0, dA, M, M * K, dB, K, K * N, 0.0, dC1, M, M * N, B));
        CUBLAS_CHECK(ozaki2_lattice::run_dgemm_lattice(
            handle, cublasGemmStridedBatchedEx, 16, ozaki2_lattice::QUANT_Z24, 53,
            CUBLAS_OP_N, CUBLAS_OP_N, M, N, K, 1.0, dA, M, M * K, dB, K, K * N, 0.0, dC2, M, M * N, B));
        CUDA_CHECK(cudaDeviceSynchronize());

        CUDA_CHECK(cudaMemcpy(hC1.data(), dC1, nC * sizeof(double), cudaMemcpyDeviceToHost));
        CUDA_CHECK(cudaMemcpy(hC2.data(), dC2, nC * sizeof(double), cudaMemcpyDeviceToHost));
        CUDA_CHECK(cudaFree(dA)); CUDA_CHECK(cudaFree(dB));
        CUDA_CHECK(cudaFree(dC1)); CUDA_CHECK(cudaFree(dC2));

        double max_diff = 0.0, norm2 = 0.0;
        for (size_t i = 0; i < nC; ++i) {
            double d = fabs(hC1[i] - hC2[i]);
            if (d > max_diff) max_diff = d;
            norm2 += hC1[i] * hC1[i];
        }
        double rel = max_diff / (sqrt(norm2) > 0.0 ? sqrt(norm2) : 1.0);
        printf("[SelfTest 4] QUANT_Z24(S=16,b=53) vs ozaki2 baseline (70x64x70 x4): max_abs=%.3e, rel=%.3e\n",
               max_diff, rel);
        if (rel > 1e-15) {
            fprintf(stderr, "FAIL: QUANT_Z24 parity mismatch!\n");
            exit(1);
        }
    }

    /* 5. Extreme-scale subnormal (1e-318 * 1e305) & near-DBL_MAX (1e307 * 1e-300) GEMMs for
     *    QUANT_Z24, QUANT_E8_UNIMOD, QUANT_LEECH_UNIMOD, and QUANT_H24_Z24 (S=16, b=53). */
    {
        struct ExtremeScaleCase {
            const char *name;
            double scaleA;
            double scaleB;
        };
        const ExtremeScaleCase cases[] = {
            {"subnormal_1e-318_x_1e305", 1e-318, 1e305},
            {"subnormal_1e305_x_1e-318", 1e305,  1e-318},
            {"nearmax_1e307_x_1e-300",   1e307,  1e-300},
            {"nearmax_1e-300_x_1e307",   1e-300, 1e307},
        };
        struct ModeEntry {
            const char *name;
            ozaki2_lattice::QuantMode mode;
        };
        const ModeEntry modes[] = {
            {"Z24",          ozaki2_lattice::QUANT_Z24},
            {"E8_UNIMOD",    ozaki2_lattice::QUANT_E8_UNIMOD},
            {"LEECH_UNIMOD", ozaki2_lattice::QUANT_LEECH_UNIMOD},
            {"H24_Z24",      ozaki2_lattice::QUANT_H24_Z24},
        };
        const int M = 17, N = 19, K = 49;
        const size_t nA = (size_t)M * K, nB = (size_t)K * N, nC = (size_t)M * N;
        std::vector<double> hA(nA), hB(nB), hC(nC);
        std::vector<long double> hRef128(nC);

        double *dA = nullptr, *dB = nullptr, *dC = nullptr;
        CUDA_CHECK(cudaMalloc(&dA, nA * sizeof(double)));
        CUDA_CHECK(cudaMalloc(&dB, nB * sizeof(double)));
        CUDA_CHECK(cudaMalloc(&dC, nC * sizeof(double)));

        double worst_rel = 0.0;
        for (int ci = 0; ci < 4; ++ci) {
            for (int k = 0; k < K; ++k) {
                for (int i = 0; i < M; ++i) {
                    /* Include an all-zero row at i == M - 1 to test zero-row pre-normalization. */
                    double v = (i == M - 1) ? 0.0 : cases[ci].scaleA * (0.5 + prng_uniform01(&rng));
                    hA[(size_t)k * M + i] = v;
                }
            }
            for (int j = 0; j < N; ++j) {
                for (int k = 0; k < K; ++k) {
                    /* Include an all-zero col at j == N - 1 to test zero-col pre-normalization. */
                    double v = (j == N - 1) ? 0.0 : cases[ci].scaleB * (0.5 + prng_uniform01(&rng));
                    hB[(size_t)j * K + k] = v;
                }
            }
            for (int j = 0; j < N; ++j) {
                for (int i = 0; i < M; ++i) {
                    long double acc = 0.0L;
                    for (int k = 0; k < K; ++k) {
                        acc += (long double)hA[(size_t)k * M + i] * (long double)hB[(size_t)j * K + k];
                    }
                    hRef128[(size_t)j * M + i] = acc;
                }
            }

            CUDA_CHECK(cudaMemcpy(dA, hA.data(), nA * sizeof(double), cudaMemcpyHostToDevice));
            CUDA_CHECK(cudaMemcpy(dB, hB.data(), nB * sizeof(double), cudaMemcpyHostToDevice));

            for (int mi = 0; mi < 4; ++mi) {
                CUBLAS_CHECK(ozaki2_lattice::run_dgemm_lattice(
                    handle, cublasGemmStridedBatchedEx, 16, modes[mi].mode, 53,
                    CUBLAS_OP_N, CUBLAS_OP_N, M, N, K,
                    1.0, dA, M, M * K, dB, K, K * N, 0.0, dC, M, M * N, 1));
                CUDA_CHECK(cudaDeviceSynchronize());
                CUDA_CHECK(cudaMemcpy(hC.data(), dC, nC * sizeof(double), cudaMemcpyDeviceToHost));

                long double err2 = 0.0L, ref2 = 0.0L;
                for (size_t idx = 0; idx < nC; ++idx) {
                    if (!isfinite(hC[idx])) {
                        fprintf(stderr, "FAIL: SelfTest 5 non-finite output (%s, %s)\n",
                                cases[ci].name, modes[mi].name);
                        exit(1);
                    }
                    long double d = (long double)hC[idx] - hRef128[idx];
                    err2 += d * d;
                    ref2 += hRef128[idx] * hRef128[idx];
                }
                double rel_frob = (double)sqrtl(err2 / (ref2 > 0.0L ? ref2 : 1.0L));
                if (rel_frob > worst_rel) worst_rel = rel_frob;
                if (rel_frob >= 1e-14) {
                    fprintf(stderr, "FAIL: SelfTest 5 (%s, %s) rel_frob=%.3e (expect < 1e-14)\n",
                            cases[ci].name, modes[mi].name, rel_frob);
                    exit(1);
                }
            }
        }
        CUDA_CHECK(cudaFree(dA));
        CUDA_CHECK(cudaFree(dB));
        CUDA_CHECK(cudaFree(dC));
        printf("[SelfTest 5] Extreme-scale subnormal (1e-318*1e305) & near-DBL_MAX (1e307*1e-300) across Z24/E8/Leech/H24_Z24 (S=16,b=53): worst rel_frob = %.3e (< 1e-14)\n",
               worst_rel);
    }
    printf("All Self-Tests PASSED.\n\n");
}

/* ============================================================================
 * Suite A: Pure Unimodular 24D Voronoi Quantization MSE Comparison
 * ============================================================================ */

static void run_suite_a(bool *suite_a_ok) {
    printf("=== Suite A: Pure Unimodular 24D Voronoi Quantization MSE ===\n");
    const int N_UNIF = 200000;
    std::vector<double> h_unif((size_t)N_UNIF * 24);
    uint64_t rng = 0xabcdef0123456789ULL;
    for (size_t i = 0; i < h_unif.size(); ++i) {
        h_unif[i] = 40.0 * prng_uniform01(&rng) - 20.0; /* [-20, 20]^24 */
    }

    double *d_in = nullptr, *d_ez = nullptr, *d_ee = nullptr, *d_el = nullptr;
    CUDA_CHECK(cudaMalloc(&d_in, h_unif.size() * sizeof(double)));
    CUDA_CHECK(cudaMalloc(&d_ez, N_UNIF * sizeof(double)));
    CUDA_CHECK(cudaMalloc(&d_ee, N_UNIF * sizeof(double)));
    CUDA_CHECK(cudaMalloc(&d_el, N_UNIF * sizeof(double)));
    CUDA_CHECK(cudaMemcpy(d_in, h_unif.data(), h_unif.size() * sizeof(double), cudaMemcpyHostToDevice));

    gpu_suite_a_mse_kernel<<<(N_UNIF + 127) / 128, 128>>>(d_in, d_ez, d_ee, d_el, N_UNIF);
    CUDA_CHECK(cudaDeviceSynchronize());

    std::vector<double> h_ez(N_UNIF), h_ee(N_UNIF), h_el(N_UNIF);
    CUDA_CHECK(cudaMemcpy(h_ez.data(), d_ez, N_UNIF * sizeof(double), cudaMemcpyDeviceToHost));
    CUDA_CHECK(cudaMemcpy(h_ee.data(), d_ee, N_UNIF * sizeof(double), cudaMemcpyDeviceToHost));
    CUDA_CHECK(cudaMemcpy(h_el.data(), d_el, N_UNIF * sizeof(double), cudaMemcpyDeviceToHost));

    double sum_z = 0.0, sum_e = 0.0, sum_l = 0.0;
    double max_el = 0.0;
    for (int i = 0; i < N_UNIF; ++i) {
        sum_z += h_ez[i];
        sum_e += h_ee[i];
        sum_l += h_el[i];
        if (h_el[i] > max_el) max_el = h_el[i];
    }
    double mse_z = sum_z / (24.0 * N_UNIF);
    double mse_e = sum_e / (24.0 * N_UNIF);
    double mse_l = sum_l / (24.0 * N_UNIF);
    double ratio_e = mse_z / mse_e;
    double ratio_l = mse_z / mse_l;
    printf("Uniform [-20, 20]^24 (N = %d vectors):\n", N_UNIF);
    printf("  Z^24      : MSE/dim = %.6f (theory 1/12 = 0.083333)\n", mse_z);
    printf("  E8^3      : MSE/dim = %.6f (theory 929/12960 = 0.071682) | MSE(Z^24)/MSE(E8^3)   = %.4fx\n", mse_e, ratio_e);
    printf("  Lambda_24 : MSE/dim = %.6f (theory 0.065771)             | MSE(Z^24)/MSE(Lambda) = %.4fx | max||x-q||^2 = %.4f (<= 2.0)\n",
           mse_l, ratio_l, max_el);

    /* Matrix block test: 512 rows x 48 cols scaled to [-2^52, 2^52] / 2^52? No, scaled by ldexp(v, b - e) at b = 20 */
    const int MB = 4096; /* 512 * 8 blocks of 24 */
    std::vector<double> h_mat((size_t)MB * 24);
    for (int i = 0; i < MB; ++i) {
        double raw[24], mx = 0.0;
        for (int r = 0; r < 24; ++r) {
            raw[r] = prng_normal(&rng);
            if (fabs(raw[r]) > mx) mx = fabs(raw[r]);
        }
        int e = 0;
        if (mx > 0.0) frexp(mx, &e);
        for (int r = 0; r < 24; ++r) {
            h_mat[(size_t)i * 24 + r] = ldexp(raw[r], 20 - e);
        }
    }
    CUDA_CHECK(cudaMemcpy(d_in, h_mat.data(), h_mat.size() * sizeof(double), cudaMemcpyHostToDevice));
    gpu_suite_a_mse_kernel<<<(MB + 127) / 128, 128>>>(d_in, d_ez, d_ee, d_el, MB);
    CUDA_CHECK(cudaDeviceSynchronize());
    CUDA_CHECK(cudaMemcpy(h_ez.data(), d_ez, MB * sizeof(double), cudaMemcpyDeviceToHost));
    CUDA_CHECK(cudaMemcpy(h_ee.data(), d_ee, MB * sizeof(double), cudaMemcpyDeviceToHost));
    CUDA_CHECK(cudaMemcpy(h_el.data(), d_el, MB * sizeof(double), cudaMemcpyDeviceToHost));

    double mz2 = 0.0, me2 = 0.0, ml2 = 0.0;
    for (int i = 0; i < MB; ++i) {
        mz2 += h_ez[i];
        me2 += h_ee[i];
        ml2 += h_el[i];
    }
    mz2 /= (24.0 * MB);
    me2 /= (24.0 * MB);
    ml2 /= (24.0 * MB);
    printf("Scaled Matrix Blocks (4096 blocks, b=20):\n");
    printf("  Z^24      : MSE/dim = %.6f\n", mz2);
    printf("  E8^3      : MSE/dim = %.6f | MSE(Z^24)/MSE(E8^3)   = %.4fx\n", me2, mz2 / me2);
    printf("  Lambda_24 : MSE/dim = %.6f | MSE(Z^24)/MSE(Lambda) = %.4fx\n\n", ml2, mz2 / ml2);

    CUDA_CHECK(cudaFree(d_in));
    CUDA_CHECK(cudaFree(d_ez));
    CUDA_CHECK(cudaFree(d_ee));
    CUDA_CHECK(cudaFree(d_el));

    *suite_a_ok = (ratio_e >= 1.14 && ratio_e <= 1.19 &&
                   ratio_l >= 1.24 && ratio_l <= 1.30 &&
                   max_el <= 2.0 + 1e-12);
}

/* ============================================================================
 * Suite B: End-to-End CRT GEMM Benchmark on GB10
 * ============================================================================ */

enum MatrixFamily {
    FAM_SKEWED_POS = 0,
    FAM_GAUSSIAN   = 1,
    FAM_RADEMACHER = 2,
    FAM_HEAVY_TAIL = 3
};

static const char *family_name(MatrixFamily fam) {
    switch (fam) {
        case FAM_SKEWED_POS: return "skewed_pos";
        case FAM_GAUSSIAN:   return "gaussian";
        case FAM_RADEMACHER: return "rademacher";
        case FAM_HEAVY_TAIL: return "heavy_tail";
        default:             return "unknown";
    }
}

struct SizeSpec {
    const char *name;
    int M, N, K, B;
    int reps;
    int b_lim_z24;
    int b_lim_e8;
    int b_lim_leech;
};

struct ConfigSpec {
    const char *label;
    bool is_cublas_fp64;
    bool is_ozaki2_ref;
    ozaki2_lattice::QuantMode mode;
    int S;
    int b_offset; /* >=0: exact b = b_offset; -1: b_lim_z24; -2: b_lim_e8; -3: b_lim_leech */
};

static void generate_matrices(
    MatrixFamily fam, int M, int N, int K, int B,
    double *hA, double *hB) {
    long long int strideA = (long long int)M * K;
    long long int strideB = (long long int)K * N;
    uint64_t rng = 0x9e3779b97f4a7c15ULL ^ (uint64_t)(M * 131 + K * 37 + B * 17 + (int)fam * 997);

    for (int b = 0; b < B; ++b) {
        double sc = exp(-0.02 * (double)(b % 16));
        if (fam == FAM_SKEWED_POS) {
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
        } else if (fam == FAM_GAUSSIAN) {
            for (size_t idx = 0; idx < (size_t)strideA; ++idx) {
                hA[(size_t)b * strideA + idx] = sc * prng_normal(&rng);
            }
            for (size_t idx = 0; idx < (size_t)strideB; ++idx) {
                hB[(size_t)b * strideB + idx] = prng_normal(&rng);
            }
        } else if (fam == FAM_RADEMACHER) {
            for (size_t idx = 0; idx < (size_t)strideA; ++idx) {
                hA[(size_t)b * strideA + idx] = (prng_uniform01(&rng) < 0.5) ? 1.0 : -1.0;
            }
            for (size_t idx = 0; idx < (size_t)strideB; ++idx) {
                hB[(size_t)b * strideB + idx] = (prng_uniform01(&rng) < 0.5) ? 1.0 : -1.0;
            }
        } else {
            /* FAM_HEAVY_TAIL: 1 outlier (~1e3) per 24D block, rest O(1) Gaussian */
            for (int k = 0; k < K; ++k) {
                for (int i = 0; i < M; ++i) {
                    double v = prng_normal(&rng);
                    if ((k % 24) == (i % 24)) v *= 1000.0;
                    hA[(size_t)b * strideA + (size_t)k * M + i] = sc * v;
                }
            }
            for (int j = 0; j < N; ++j) {
                for (int k = 0; k < K; ++k) {
                    double v = prng_normal(&rng);
                    if ((k % 24) == ((j + 7) % 24)) v *= 1000.0;
                    hB[(size_t)b * strideB + (size_t)j * K + k] = v;
                }
            }
        }
    }
}

struct SamplePoint {
    int b, i, j;
    long double ref128;
};

static void compute_binary128_samples(
    int M, int N, int K, int B,
    const double *hA, const double *hB,
    bool &is_full,
    std::vector<SamplePoint> &samples) {
    long long int strideA = (long long int)M * K;
    long long int strideB = (long long int)K * N;
    uint64_t total_ops = (uint64_t)B * (uint64_t)M * (uint64_t)N * (uint64_t)K;
    samples.clear();

    if (total_ops <= (1ULL << 27)) {
        is_full = true;
        samples.reserve((size_t)B * M * N);
        for (int b = 0; b < B; ++b) {
            const double *Ab = hA + (size_t)b * strideA;
            const double *Bb = hB + (size_t)b * strideB;
            for (int j = 0; j < N; ++j) {
                for (int i = 0; i < M; ++i) {
                    long double acc = 0.0L;
                    for (int k = 0; k < K; ++k) {
                        acc += (long double)Ab[(size_t)k * M + i] * (long double)Bb[(size_t)j * K + k];
                    }
                    samples.push_back({b, i, j, acc});
                }
            }
        }
    } else {
        is_full = false;
        const int S_M = (M < 64) ? M : 64;
        const int S_N = (N < 64) ? N : 64;
        samples.reserve((size_t)S_M * S_N);
        for (int sj = 0; sj < S_N; ++sj) {
            int j = (sj == S_N - 1) ? (N - 1) : (int)(((long long)sj * N) / S_N);
            for (int si = 0; si < S_M; ++si) {
                int i = (si == S_M - 1) ? (M - 1) : (int)(((long long)si * M) / S_M);
                int b = 0;
                const double *Ab = hA + (size_t)b * strideA;
                const double *Bb = hB + (size_t)b * strideB;
                long double acc = 0.0L;
                for (int k = 0; k < K; ++k) {
                    acc += (long double)Ab[(size_t)k * M + i] * (long double)Bb[(size_t)j * K + k];
                }
                samples.push_back({b, i, j, acc});
            }
        }
    }
}

static void run_suite_b(cublasHandle_t handle, bool suite_a_ok) {
    printf("=== Suite B: End-to-End CRT GEMM Benchmark on NVIDIA GB10 (sm_121) ===\n");

    const SizeSpec sizes[] = {
        {"batch_64x256",       64,   64,   64, 256, 2, 47, 46, 46},
        {"single_256",        256,  256,  256,   1, 2, 46, 45, 45},
        {"single_512",        512,  512,  512,   1, 2, 46, 45, 44},
        {"single_1024",      1024, 1024, 1024,   1, 2, 45, 44, 44},
        {"single_2048",      2048, 2048, 2048,   1, 2, 45, 44, 43},
        {"fmd_unfold_4096",  4096,  256, 4096,   1, 2, 44, 43, 43},
    };
    const int n_sizes = (int)(sizeof(sizes) / sizeof(sizes[0]));

    const ConfigSpec configs[] = {
        {"cublas_fp64",           true,  false, ozaki2_lattice::QUANT_Z24,          0,  0},
        {"ozaki2_ref_S16_b53",    false, true,  ozaki2_lattice::QUANT_Z24,         16, 53},
        {"Z24_S16_b53",           false, false, ozaki2_lattice::QUANT_Z24,         16, 53},
        {"E8_unimod_S16_b53",     false, false, ozaki2_lattice::QUANT_E8_UNIMOD,   16, 53},
        {"Leech_unimod_S16_b53",  false, false, ozaki2_lattice::QUANT_LEECH_UNIMOD,16, 53},
        {"H24_Z24_S16_b53",       false, false, ozaki2_lattice::QUANT_H24_Z24,     16, 53},
        {"Z24_S13_b53_wrap",      false, false, ozaki2_lattice::QUANT_Z24,         13, 53},
        {"E8_unimod_S13_b53_wr",  false, false, ozaki2_lattice::QUANT_E8_UNIMOD,   13, 53},
        {"Leech_unimod_S13_b53",  false, false, ozaki2_lattice::QUANT_LEECH_UNIMOD,13, 53},
        {"Z24_S13_blim",          false, false, ozaki2_lattice::QUANT_Z24,         13, -1},
        {"E8_unimod_S13_blim",    false, false, ozaki2_lattice::QUANT_E8_UNIMOD,   13, -2},
        {"Leech_unimod_S13_blim", false, false, ozaki2_lattice::QUANT_LEECH_UNIMOD,13, -3},
        {"E8_sublat_S13_blim",    false, false, ozaki2_lattice::QUANT_E8_SUBLAT,   13, -1},
        {"Leech_sublat_S13_blim", false, false, ozaki2_lattice::QUANT_LEECH_SUBLAT,13, -1},
        {"H24_Z24_S13_blim",      false, false, ozaki2_lattice::QUANT_H24_Z24,     13, -1},
    };
    const int n_configs = (int)(sizeof(configs) / sizeof(configs[0]));

    /* Track global pass/fail across all matrices and sizes */
    bool s16_z24_all_pass = true;
    bool s16_e8_all_pass = true;
    bool s16_leech_all_pass = true;
    std::vector<bool> s13_cfg_all_pass(n_configs, true);

    cudaEvent_t ev0, ev1;
    CUDA_CHECK(cudaEventCreate(&ev0));
    CUDA_CHECK(cudaEventCreate(&ev1));

    const MatrixFamily families[4] = {FAM_SKEWED_POS, FAM_GAUSSIAN, FAM_RADEMACHER, FAM_HEAVY_TAIL};

    for (int fi = 0; fi < 4; ++fi) {
        MatrixFamily fam = families[fi];
        for (int si = 0; si < n_sizes; ++si) {
            const SizeSpec &sz = sizes[si];
            int M = sz.M, N = sz.N, K = sz.K, B = sz.B;
            long long int strideA = (long long int)M * K;
            long long int strideB = (long long int)K * N;
            long long int strideC = (long long int)M * N;
            size_t nA = (size_t)B * strideA;
            size_t nB = (size_t)B * strideB;
            size_t nC = (size_t)B * strideC;

            std::vector<double> hA(nA), hB(nB), hC(nC), hRef(nC);
            generate_matrices(fam, M, N, K, B, hA.data(), hB.data());

            bool is_full_128 = false;
            std::vector<SamplePoint> samples128;
            compute_binary128_samples(M, N, K, B, hA.data(), hB.data(), is_full_128, samples128);

            double *dA = nullptr, *dB = nullptr, *dC = nullptr, *dRef = nullptr;
            CUDA_CHECK(cudaMalloc(&dA, nA * sizeof(double)));
            CUDA_CHECK(cudaMalloc(&dB, nB * sizeof(double)));
            CUDA_CHECK(cudaMalloc(&dC, nC * sizeof(double)));
            CUDA_CHECK(cudaMalloc(&dRef, nC * sizeof(double)));
            CUDA_CHECK(cudaMemcpy(dA, hA.data(), nA * sizeof(double), cudaMemcpyHostToDevice));
            CUDA_CHECK(cudaMemcpy(dB, hB.data(), nB * sizeof(double), cudaMemcpyHostToDevice));

            double one = 1.0, zero = 0.0;
            if (B == 1) {
                CUBLAS_CHECK(cublasDgemm(handle, CUBLAS_OP_N, CUBLAS_OP_N, M, N, K, &one, dA, M, dB, K, &zero, dRef, M));
            } else {
                CUBLAS_CHECK(cublasDgemmStridedBatched(handle, CUBLAS_OP_N, CUBLAS_OP_N, M, N, K,
                                                       &one, dA, M, strideA, dB, K, strideB, &zero, dRef, M, strideC, B));
            }
            CUDA_CHECK(cudaDeviceSynchronize());
            CUDA_CHECK(cudaMemcpy(hRef.data(), dRef, nC * sizeof(double), cudaMemcpyDeviceToHost));

            printf("\n--- [%s] %s (%dx%dx%d x%d, bin128=%s:%zu) ---\n",
                   family_name(fam), sz.name, M, N, K, B,
                   is_full_128 ? "full" : "sampled", samples128.size());
            printf("%-23s | %3s | %2s | %8s | %9s | %9s | %9s | %9s | %9s | %s\n",
                   "Config", "S", "b", "ms", "GFLOP/s", "max_abs", "rel_frob", "max_ulp", "rms_ulp", "Status");

            double s16_z24_rel = 1e-14, s16_z24_mulp = 1.0;

            for (int ci = 0; ci < n_configs; ++ci) {
                const ConfigSpec &cfg = configs[ci];
                int b_use = cfg.b_offset;
                if (cfg.b_offset == -1) b_use = sz.b_lim_z24;
                else if (cfg.b_offset == -2) b_use = sz.b_lim_e8;
                else if (cfg.b_offset == -3) b_use = sz.b_lim_leech;

                auto invoke_once = [&]() {
                    if (cfg.is_cublas_fp64) {
                        if (B == 1) {
                            CUBLAS_CHECK(cublasDgemm(handle, CUBLAS_OP_N, CUBLAS_OP_N, M, N, K, &one, dA, M, dB, K, &zero, dC, M));
                        } else {
                            CUBLAS_CHECK(cublasDgemmStridedBatched(handle, CUBLAS_OP_N, CUBLAS_OP_N, M, N, K,
                                                                   &one, dA, M, strideA, dB, K, strideB, &zero, dC, M, strideC, B));
                        }
                    } else if (cfg.is_ozaki2_ref) {
                        CUBLAS_CHECK(ozaki2::run_dgemm_strided_batched(
                            handle, cublasGemmStridedBatchedEx, cfg.S, CUBLAS_OP_N, CUBLAS_OP_N,
                            M, N, K, 1.0, dA, M, strideA, dB, K, strideB, 0.0, dC, M, strideC, B));
                    } else {
                        CUBLAS_CHECK(ozaki2_lattice::run_dgemm_lattice(
                            handle, cublasGemmStridedBatchedEx, cfg.S, cfg.mode, b_use,
                            CUBLAS_OP_N, CUBLAS_OP_N, M, N, K, 1.0, dA, M, strideA, dB, K, strideB, 0.0, dC, M, strideC, B));
                    }
                };

                /* Warmup + timed reps */
                invoke_once();
                CUDA_CHECK(cudaDeviceSynchronize());

                CUDA_CHECK(cudaEventRecord(ev0));
                for (int r = 0; r < sz.reps; ++r) {
                    invoke_once();
                }
                CUDA_CHECK(cudaEventRecord(ev1));
                CUDA_CHECK(cudaEventSynchronize(ev1));
                float ms = 0.0f;
                CUDA_CHECK(cudaEventElapsedTime(&ms, ev0, ev1));
                ms /= sz.reps;

                CUDA_CHECK(cudaMemcpy(hC.data(), dC, nC * sizeof(double), cudaMemcpyDeviceToHost));

                double max_abs = 0.0, frob_err2 = 0.0, frob_ref2 = 0.0;
                for (size_t i = 0; i < nC; ++i) {
                    double d = hC[i] - hRef[i];
                    double ad = fabs(d);
                    if (ad > max_abs || !isfinite(ad)) max_abs = ad;
                    frob_err2 += d * d;
                    frob_ref2 += hRef[i] * hRef[i];
                }
                double rel_frob = sqrt(frob_err2 / (frob_ref2 > 0.0 ? frob_ref2 : 1.0));

                double max_ulp = 0.0, sum_ulp2 = 0.0;
                for (size_t si2 = 0; si2 < samples128.size(); ++si2) {
                    const SamplePoint &sp = samples128[si2];
                    double got = hC[(size_t)sp.b * strideC + (size_t)sp.j * M + sp.i];
                    double u = err_ulp_f64(got, sp.ref128);
                    if (u > max_ulp) max_ulp = u;
                    sum_ulp2 += u * u;
                }
                double rms_ulp = sqrt(sum_ulp2 / (double)samples128.size());
                double gflops = ((double)B * 2.0 * M * N * K) / (ms * 1e6);

                if (strcmp(cfg.label, "Z24_S16_b53") == 0) {
                    s16_z24_rel = rel_frob;
                    s16_z24_mulp = max_ulp;
                }

                const char *status_str = "INFO";
                bool check_ulp_strict = (fam == FAM_SKEWED_POS);
                if (cfg.is_cublas_fp64) {
                    status_str = "REF";
                } else if (cfg.S == 16) {
                    bool ok = isfinite(max_abs) && (rel_frob <= 1e-14) &&
                              (!check_ulp_strict || ((max_ulp <= 32.0) && (rms_ulp <= 8.0)));
                    status_str = ok ? "PASS" : "FAIL";
                    if (strcmp(cfg.label, "Z24_S16_b53") == 0 && !ok) s16_z24_all_pass = false;
                    if (strcmp(cfg.label, "E8_unimod_S16_b53") == 0 && !ok) s16_e8_all_pass = false;
                    if (strcmp(cfg.label, "Leech_unimod_S16_b53") == 0 && !ok) s16_leech_all_pass = false;
                } else if (cfg.S == 13) {
                    bool ok = isfinite(max_abs) &&
                              (rel_frob <= 1e-14) &&
                              (rel_frob <= 2.0 * fmax(s16_z24_rel, 1e-16)) &&
                              (!check_ulp_strict || ((max_ulp <= 32.0) && (rms_ulp <= 8.0) &&
                                                     (max_ulp <= 2.0 * s16_z24_mulp + 1.0)));
                    status_str = ok ? "PASS" : "FAIL";
                    if (!ok) s13_cfg_all_pass[ci] = false;
                }

                printf("%-23s | %3d | %2d | %8.3f | %9.1f | %9.2e | %9.2e | %9.2f | %9.2f | %s\n",
                       cfg.label,
                       cfg.is_cublas_fp64 ? 0 : cfg.S,
                       cfg.is_cublas_fp64 ? 53 : b_use,
                       ms, gflops, max_abs, rel_frob, max_ulp, rms_ulp, status_str);
            }

            CUDA_CHECK(cudaFree(dA));
            CUDA_CHECK(cudaFree(dB));
            CUDA_CHECK(cudaFree(dC));
            CUDA_CHECK(cudaFree(dRef));
        }
    }

    CUDA_CHECK(cudaEventDestroy(ev0));
    CUDA_CHECK(cudaEventDestroy(ev1));

    bool any_s13_passed = false;
    printf("\n=== Final Accuracy Bar Verdict ===\n");
    printf("Suite A (24D Lattice Quantization Variance Reduction): %s\n",
           suite_a_ok ? "PASS (E8^3 ~1.16x, Lambda_24 ~1.27x)" : "FAIL");
    printf("S = 16 Full FP64 Bar (rel_frob <= 1e-14 across all 24 tests; max_ulp <= 32, rms_ulp <= 8 on skewed_pos):\n");
    printf("  Z24 (S=16, b=53)          : %s\n", s16_z24_all_pass ? "PASS" : "FAIL");
    printf("  E8_unimod (S=16, b=53)    : %s\n", s16_e8_all_pass ? "PASS" : "FAIL");
    printf("  Leech_unimod (S=16, b=53) : %s\n", s16_leech_all_pass ? "PASS" : "FAIL");
    printf("S = 13 vs S = 16 Full FP64 Accuracy Bar (across all 24 matrix family x size cases):\n");
    for (int ci = 0; ci < n_configs; ++ci) {
        if (configs[ci].S == 13) {
            printf("  %-23s : %s\n", configs[ci].label, s13_cfg_all_pass[ci] ? "PASS" : "FAIL");
            if (s13_cfg_all_pass[ci]) any_s13_passed = true;
        }
    }
    printf("OVERALL R3 HYPOTHESIS VERDICT (Can S=13 match S=16 full FP64 accuracy via 24D lattice quantization?): %s\n",
           any_s13_passed ? "PASS" : "FAIL");
    if (!suite_a_ok || !s16_z24_all_pass || !s16_e8_all_pass || !s16_leech_all_pass) {
        fprintf(stderr, "ERROR: Required S=16 baseline or Suite A shaping gain invariant failed!\n");
        exit(1);
    }
}

int main() {
    cudaDeviceProp prop;
    CUDA_CHECK(cudaGetDeviceProperties(&prop, 0));
    printf("GPU: %s (sm_%d%d), LDBL_MANT_DIG=%d\n\n",
           prop.name, prop.major, prop.minor, __LDBL_MANT_DIG__);

    cublasHandle_t handle;
    CUBLAS_CHECK(cublasCreate(&handle));

    run_self_tests(handle);

    bool suite_a_ok = false;
    run_suite_a(&suite_a_ok);
    run_suite_b(handle, suite_a_ok);

    CUBLAS_CHECK(cublasDestroy(handle));
    return 0;
}
