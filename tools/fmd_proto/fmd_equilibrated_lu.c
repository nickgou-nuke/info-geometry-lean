/*
 * Isolated FMD A=64 Complex Overlap Equilibration + FP32 LU + FP64 Refinement
 *
 * Self-contained prototype benchmarking:
 *   1. Phase-preserving two-sided Ruiz / Sinkhorn diagonal equilibration D_L S D_R
 *      computed from |S_ij| in positive real arithmetic.
 *   2. Pivoted complex FP32 LU factorization & solve with ARM NEON (aarch64)
 *      vectorized Schur-complement rank-1 updates (plus portable scalar fallback).
 *   3. Exact diagonal unscaling X_0 = D_R (S')^{-1} D_L and 1-2 steps of FP64
 *      residual iterative refinement: R = I - S X_k, X_{k+1} = X_k + D_R (S')^{-1} D_L R.
 *   4. Determinant scaling verification: det(D_L S D_R) = (prod u_i)(prod v_j) det(S).
 */

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#if defined(__ARM_NEON) || defined(__aarch64__)
#include <arm_neon.h>
#define USE_NEON 1
#else
#define USE_NEON 0
#endif

#define N_FMD 64
#define ALIGN_N 64

typedef struct {
    double re[N_FMD][N_FMD];
    double im[N_FMD][N_FMD];
} cmat64_t;

typedef struct {
    float re[N_FMD][N_FMD] __attribute__((aligned(64)));
    float im[N_FMD][N_FMD] __attribute__((aligned(64)));
} cmat32_t;

static double now_sec(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + 1e-9 * (double)ts.tv_nsec;
}

/* Generate an ill-conditioned rotated non-Hermitian complex overlap-like matrix S
 * mimicking FMD Euler-projected Gaussian wavepacket overlaps with strong condition skew. */
static void build_test_overlap(cmat64_t *S, uint64_t seed) {
    cmat64_t L_fac, R_fac;
    uint64_t st = seed;
    auto_rng: (void)0;
    for (int i = 0; i < N_FMD; ++i) {
        for (int j = 0; j < N_FMD; ++j) {
            double dist2 = 0.08 * (double)((i - j) * (i - j));
            double amp = exp(-dist2);
            st = st * 6364136223846793005ULL + 1442695040888963407ULL;
            double ang = 0.35 * ((double)(int64_t)(st >> 33) / (double)(1ULL << 31));
            double row_scale = exp(-0.14 * (double)i); /* strong ~e^-9 dynamic range skew */
            double col_scale = exp(0.09 * (double)(j % 16));
            L_fac.re[i][j] = amp * cos(ang) * row_scale;
            L_fac.im[i][j] = amp * sin(ang) * row_scale;
            R_fac.re[i][j] = amp * cos(-0.7 * ang) * col_scale;
            R_fac.im[i][j] = amp * sin(-0.7 * ang) * col_scale;
        }
        /* Keep strong complex diagonal phase + positive modulus weight */
        L_fac.re[i][i] += 0.45 * exp(-0.14 * (double)i);
        R_fac.re[i][i] += 0.45 * exp(0.09 * (double)(i % 16));
    }
    for (int i = 0; i < N_FMD; ++i) {
        for (int j = 0; j < N_FMD; ++j) {
            double sr = 0.0, si = 0.0;
            for (int k = 0; k < N_FMD; ++k) {
                /* S = L^H * R (non-Hermitian when L != R) */
                double lr = L_fac.re[k][i];
                double li = -L_fac.im[k][i];
                double rr = R_fac.re[k][j];
                double ri = R_fac.im[k][j];
                sr += lr * rr - li * ri;
                si += lr * ri + li * rr;
            }
            S->re[i][j] = sr;
            S->im[i][j] = si;
        }
    }
    (void)&&auto_rng;
}

/* Pure FP64 pivoted complex LU (Doolittle in-place) + log(|det|) and phase */
static int lu64_factor(cmat64_t *A, int piv[N_FMD], double *logdet_abs, double *det_re, double *det_im) {
    int sign = 1;
    for (int i = 0; i < N_FMD; ++i) piv[i] = i;

    for (int k = 0; k < N_FMD; ++k) {
        int p = k;
        double best = A->re[k][k] * A->re[k][k] + A->im[k][k] * A->im[k][k];
        for (int i = k + 1; i < N_FMD; ++i) {
            double mag2 = A->re[i][k] * A->re[i][k] + A->im[i][k] * A->im[i][k];
            if (mag2 > best) {
                best = mag2;
                p = i;
            }
        }
        if (best == 0.0) return -1;
        if (p != k) {
            int tmp = piv[k]; piv[k] = piv[p]; piv[p] = tmp;
            sign = -sign;
            for (int j = 0; j < N_FMD; ++j) {
                double tr = A->re[k][j]; A->re[k][j] = A->re[p][j]; A->re[p][j] = tr;
                double ti = A->im[k][j]; A->im[k][j] = A->im[p][j]; A->im[p][j] = ti;
            }
        }
        double pr = A->re[k][k], pi = A->im[k][k];
        double denom = pr * pr + pi * pi;
        double inv_r = pr / denom, inv_i = -pi / denom;
        for (int i = k + 1; i < N_FMD; ++i) {
            double ar = A->re[i][k], ai = A->im[i][k];
            double lr = ar * inv_r - ai * inv_i;
            double li = ar * inv_i + ai * inv_r;
            A->re[i][k] = lr;
            A->im[i][k] = li;
            for (int j = k + 1; j < N_FMD; ++j) {
                double ur = A->re[k][j], ui = A->im[k][j];
                A->re[i][j] -= lr * ur - li * ui;
                A->im[i][j] -= lr * ui + li * ur;
            }
        }
    }

    if (logdet_abs || det_re || det_im) {
        double ld = 0.0;
        double dr = (double)sign, di = 0.0;
        for (int i = 0; i < N_FMD; ++i) {
            double xr = A->re[i][i], xi = A->im[i][i];
            double mag = hypot(xr, xi);
            ld += log(mag);
            double nr = dr * xr - di * xi;
            double ni = dr * xi + di * xr;
            dr = nr; di = ni;
        }
        if (logdet_abs) *logdet_abs = ld;
        if (det_re) *det_re = dr;
        if (det_im) *det_im = di;
    }
    return 0;
}

static void lu64_solve_mat(const cmat64_t *LU, const int piv[N_FMD], const cmat64_t *B, cmat64_t *X) {
    /* Solve A X = B with A = P^T L U */
    for (int col = 0; col < N_FMD; ++col) {
        double yr[N_FMD], yi[N_FMD];
        for (int i = 0; i < N_FMD; ++i) {
            int row = piv[i];
            double sr = B->re[row][col], si = B->im[row][col];
            for (int k = 0; k < i; ++k) {
                sr -= LU->re[i][k] * yr[k] - LU->im[i][k] * yi[k];
                si -= LU->re[i][k] * yi[k] + LU->im[i][k] * yr[k];
            }
            yr[i] = sr;
            yi[i] = si;
        }
        for (int i = N_FMD - 1; i >= 0; --i) {
            double sr = yr[i], si = yi[i];
            for (int k = i + 1; k < N_FMD; ++k) {
                sr -= LU->re[i][k] * X->re[k][col] - LU->im[i][k] * X->im[k][col];
                si -= LU->re[i][k] * X->im[k][col] + LU->im[i][k] * X->re[k][col];
            }
            double ur = LU->re[i][i], ui = LU->im[i][i];
            double denom = ur * ur + ui * ui;
            X->re[i][col] = (sr * ur + si * ui) / denom;
            X->im[i][col] = (si * ur - sr * ui) / denom;
        }
    }
}

/* Two-sided Ruiz + Sinkhorn-style diagonal equilibration on real modulus |S_ij| */
static void compute_equilibration(const cmat64_t *S, double u[N_FMD], double v[N_FMD]) {
    double mag[N_FMD][N_FMD];
    for (int i = 0; i < N_FMD; ++i) {
        u[i] = 1.0;
        v[i] = 1.0;
        for (int j = 0; j < N_FMD; ++j) {
            mag[i][j] = hypot(S->re[i][j], S->im[i][j]);
        }
    }
    /* Alternating Ruiz (sqrt row/col inf-norm) steps preserve phases and force entries into [-1, 1] */
    for (int it = 0; it < 6; ++it) {
        for (int i = 0; i < N_FMD; ++i) {
            double rmax = 0.0;
            for (int j = 0; j < N_FMD; ++j) {
                double val = u[i] * mag[i][j] * v[j];
                if (val > rmax) rmax = val;
            }
            if (rmax > 0.0) u[i] /= sqrt(rmax);
        }
        for (int j = 0; j < N_FMD; ++j) {
            double cmax = 0.0;
            for (int i = 0; i < N_FMD; ++i) {
                double val = u[i] * mag[i][j] * v[j];
                if (val > cmax) cmax = val;
            }
            if (cmax > 0.0) v[j] /= sqrt(cmax);
        }
    }
}

/* FP32 pivoted complex LU with ARM NEON vectorized rank-1 Schur update */
static int lu32_factor(cmat32_t *A, int piv[N_FMD], double *logdet_abs, double *det_re, double *det_im) {
    int sign = 1;
    for (int i = 0; i < N_FMD; ++i) piv[i] = i;

    for (int k = 0; k < N_FMD; ++k) {
        int p = k;
        float best = A->re[k][k] * A->re[k][k] + A->im[k][k] * A->im[k][k];
        for (int i = k + 1; i < N_FMD; ++i) {
            float mag2 = A->re[i][k] * A->re[i][k] + A->im[i][k] * A->im[i][k];
            if (mag2 > best) {
                best = mag2;
                p = i;
            }
        }
        if (best == 0.0f) return -1;
        if (p != k) {
            int tmp = piv[k]; piv[k] = piv[p]; piv[p] = tmp;
            sign = -sign;
            for (int j = 0; j < N_FMD; ++j) {
                float tr = A->re[k][j]; A->re[k][j] = A->re[p][j]; A->re[p][j] = tr;
                float ti = A->im[k][j]; A->im[k][j] = A->im[p][j]; A->im[p][j] = ti;
            }
        }
        float pr = A->re[k][k], pi = A->im[k][k];
        float denom = pr * pr + pi * pi;
        float inv_r = pr / denom, inv_i = -pi / denom;
        for (int i = k + 1; i < N_FMD; ++i) {
            float ar = A->re[i][k], ai = A->im[i][k];
            float lr = ar * inv_r - ai * inv_i;
            float li = ar * inv_i + ai * inv_r;
            A->re[i][k] = lr;
            A->im[i][k] = li;

            int j = k + 1;
#if USE_NEON
            float32x4_t vlr = vdupq_n_f32(lr);
            float32x4_t vli = vdupq_n_f32(li);
            for (; j + 4 <= N_FMD; j += 4) {
                float32x4_t vur = vld1q_f32(&A->re[k][j]);
                float32x4_t vui = vld1q_f32(&A->im[k][j]);
                float32x4_t vair = vld1q_f32(&A->re[i][j]);
                float32x4_t vaii = vld1q_f32(&A->im[i][j]);
                /* A[i][j] -= (lr + i*li) * (ur + i*ui) */
                float32x4_t prd_r = vfmsq_f32(vmulq_f32(vlr, vur), vli, vui);
                float32x4_t prd_i = vfmaq_f32(vmulq_f32(vlr, vui), vli, vur);
                vst1q_f32(&A->re[i][j], vsubq_f32(vair, prd_r));
                vst1q_f32(&A->im[i][j], vsubq_f32(vaii, prd_i));
            }
#endif
            for (; j < N_FMD; ++j) {
                float ur = A->re[k][j], ui = A->im[k][j];
                A->re[i][j] -= lr * ur - li * ui;
                A->im[i][j] -= lr * ui + li * ur;
            }
        }
    }

    if (logdet_abs || det_re || det_im) {
        double ld = 0.0;
        double dr = (double)sign, di = 0.0;
        for (int i = 0; i < N_FMD; ++i) {
            double xr = (double)A->re[i][i], xi = (double)A->im[i][i];
            ld += log(hypot(xr, xi));
            double nr = dr * xr - di * xi;
            double ni = dr * xi + di * xr;
            dr = nr; di = ni;
        }
        if (logdet_abs) *logdet_abs = ld;
        if (det_re) *det_re = dr;
        if (det_im) *det_im = di;
    }
    return 0;
}

/* Solve S'_32 * Z = B64 using FP32 LU factors, accumulating Z in FP64 */
static void lu32_solve_rhs64(const cmat32_t *LU, const int piv[N_FMD], const cmat64_t *B, cmat64_t *Z) {
    for (int col = 0; col < N_FMD; ++col) {
        float yr[N_FMD], yi[N_FMD];
        for (int i = 0; i < N_FMD; ++i) {
            int row = piv[i];
            float sr = (float)B->re[row][col], si = (float)B->im[row][col];
            for (int k = 0; k < i; ++k) {
                sr -= LU->re[i][k] * yr[k] - LU->im[i][k] * yi[k];
                si -= LU->re[i][k] * yi[k] + LU->im[i][k] * yr[k];
            }
            yr[i] = sr;
            yi[i] = si;
        }
        for (int i = N_FMD - 1; i >= 0; --i) {
            float sr = yr[i], si = yi[i];
            for (int k = i + 1; k < N_FMD; ++k) {
                float zk_r = (float)Z->re[k][col];
                float zk_i = (float)Z->im[k][col];
                sr -= LU->re[i][k] * zk_r - LU->im[i][k] * zk_i;
                si -= LU->re[i][k] * zk_i + LU->im[i][k] * zk_r;
            }
            float ur = LU->re[i][i], ui = LU->im[i][i];
            float denom = ur * ur + ui * ui;
            Z->re[i][col] = (double)((sr * ur + si * ui) / denom);
            Z->im[i][col] = (double)((si * ur - sr * ui) / denom);
        }
    }
}

/* Compute Frobenius residual ||I - S * X||_F and max-entry ||I - S * X||_inf */
static void residual_norms(const cmat64_t *S, const cmat64_t *X, double *frob, double *max_norm) {
    double sum2 = 0.0, mx = 0.0;
    for (int i = 0; i < N_FMD; ++i) {
        for (int j = 0; j < N_FMD; ++j) {
            double sr = (i == j) ? 1.0 : 0.0;
            double si = 0.0;
            for (int k = 0; k < N_FMD; ++k) {
                sr -= S->re[i][k] * X->re[k][j] - S->im[i][k] * X->im[k][j];
                si -= S->re[i][k] * X->im[k][j] + S->im[i][k] * X->re[k][j];
            }
            double m2 = sr * sr + si * si;
            double m = sqrt(m2);
            sum2 += m2;
            if (m > mx) mx = m;
        }
    }
    *frob = sqrt(sum2);
    *max_norm = mx;
}

/* Solve S X = I via equilibrated FP32 LU + n_refine FP64 residual iterative refinement steps. */
static void solve_equilibrated_ir(const cmat64_t *S, int n_refine, cmat64_t *X_out, double *logdet_scaled_diff) {
    double u[N_FMD], v[N_FMD];
    compute_equilibration(S, u, v);

    cmat32_t S32_eq;
    for (int i = 0; i < N_FMD; ++i) {
        for (int j = 0; j < N_FMD; ++j) {
            double w = u[i] * v[j];
            S32_eq.re[i][j] = (float)(w * S->re[i][j]);
            S32_eq.im[i][j] = (float)(w * S->im[i][j]);
        }
    }

    int piv[N_FMD];
    double logdet_eq = 0.0;
    if (lu32_factor(&S32_eq, piv, &logdet_eq, NULL, NULL) != 0) {
        fprintf(stderr, "Singular equilibrated matrix!\n");
        exit(1);
    }

    if (logdet_scaled_diff) {
        double log_scale = 0.0;
        for (int i = 0; i < N_FMD; ++i) log_scale += log(u[i]) + log(v[i]);
        *logdet_scaled_diff = logdet_eq - log_scale;
    }

    /* S X = I <=> (D_L S D_R) (D_R^{-1} X D_L^{-1}) = I  => X = D_R * (S')^{-1} * D_L */
    cmat64_t B, Z;
    memset(&B, 0, sizeof(B));
    for (int i = 0; i < N_FMD; ++i) B.re[i][i] = 1.0;

    /* Initial equilibrated solve X_0 = D_R * (S')^{-1} * D_L */
    cmat64_t RHS;
    for (int i = 0; i < N_FMD; ++i)
        for (int j = 0; j < N_FMD; ++j) {
            RHS.re[i][j] = u[i] * B.re[i][j];
            RHS.im[i][j] = u[i] * B.im[i][j];
        }
    lu32_solve_rhs64(&S32_eq, piv, &RHS, &Z);
    for (int i = 0; i < N_FMD; ++i)
        for (int j = 0; j < N_FMD; ++j) {
            X_out->re[i][j] = v[i] * Z.re[i][j];
            X_out->im[i][j] = v[i] * Z.im[i][j];
        }

    /* FP64 Iterative Refinement: R = I - S * X_k, dX = D_R * (S')^{-1} * (D_L * R) */
    cmat64_t R, dZ;
    for (int step = 0; step < n_refine; ++step) {
        for (int i = 0; i < N_FMD; ++i) {
            for (int j = 0; j < N_FMD; ++j) {
                double sr = (i == j) ? 1.0 : 0.0, si = 0.0;
                for (int k = 0; k < N_FMD; ++k) {
                    sr -= S->re[i][k] * X_out->re[k][j] - S->im[i][k] * X_out->im[k][j];
                    si -= S->re[i][k] * X_out->im[k][j] + S->im[i][k] * X_out->re[k][j];
                }
                R.re[i][j] = u[i] * sr;
                R.im[i][j] = u[i] * si;
            }
        }
        lu32_solve_rhs64(&S32_eq, piv, &R, &dZ);
        for (int i = 0; i < N_FMD; ++i)
            for (int j = 0; j < N_FMD; ++j) {
                X_out->re[i][j] += v[i] * dZ.re[i][j];
                X_out->im[i][j] += v[i] * dZ.im[i][j];
            }
    }
}

int main(void) {
    printf("FMD A=%d Complex Overlap Benchmark (NEON=%d)\n", N_FMD, USE_NEON);
    cmat64_t S, I64, X64, X_naive32, X_ir0, X_ir1, X_ir2;
    build_test_overlap(&S, 20261202ULL);
    memset(&I64, 0, sizeof(I64));
    for (int i = 0; i < N_FMD; ++i) I64.re[i][i] = 1.0;

    /* 1. Pure FP64 baseline */
    cmat64_t LU64 = S;
    int piv64[N_FMD];
    double logdet64 = 0.0;
    double t0 = now_sec();
    lu64_factor(&LU64, piv64, &logdet64, NULL, NULL);
    lu64_solve_mat(&LU64, piv64, &I64, &X64);
    double t_fp64 = (now_sec() - t0) * 1e3;

    /* 2. Naive FP32 without equilibration */
    cmat32_t LU32_raw;
    for (int i = 0; i < N_FMD; ++i)
        for (int j = 0; j < N_FMD; ++j) {
            LU32_raw.re[i][j] = (float)S.re[i][j];
            LU32_raw.im[i][j] = (float)S.im[i][j];
        }
    int piv32[N_FMD];
    t0 = now_sec();
    lu32_factor(&LU32_raw, piv32, NULL, NULL, NULL);
    lu32_solve_rhs64(&LU32_raw, piv32, &I64, &X_naive32);
    double t_naive32 = (now_sec() - t0) * 1e3;

    /* 3. Equilibrated FP32 LU + 0, 1, 2, 3 FP64 IR steps */
    double logdet_est = 0.0;
    solve_equilibrated_ir(&S, 0, &X_ir0, &logdet_est);
    solve_equilibrated_ir(&S, 1, &X_ir1, NULL);

    t0 = now_sec();
    const int REPS = 20;
    for (int r = 0; r < REPS; ++r) {
        solve_equilibrated_ir(&S, 2, &X_ir2, NULL);
    }
    double t_ir2 = ((now_sec() - t0) * 1e3) / REPS;

    double f64, m64, fn32, mn32, fi0, mi0, fi1, mi1, fi2, mi2;
    residual_norms(&S, &X64, &f64, &m64);
    residual_norms(&S, &X_naive32, &fn32, &mn32);
    residual_norms(&S, &X_ir0, &fi0, &mi0);
    residual_norms(&S, &X_ir1, &fi1, &mi1);
    residual_norms(&S, &X_ir2, &fi2, &mi2);

    printf("FP64 LU baseline          : frob=%.3e  max=%.3e  time=%.3f ms\n", f64, m64, t_fp64);
    printf("Naive FP32 LU (no equil.) : frob=%.3e  max=%.3e  time=%.3f ms\n", fn32, mn32, t_naive32);
    printf("Equil FP32 LU (0 IR steps): frob=%.3e  max=%.3e\n", fi0, mi0);
    printf("Equil FP32 LU + 1 FP64 IR : frob=%.3e  max=%.3e\n", fi1, mi1);
    printf("Equil FP32 LU + 2 FP64 IR : frob=%.3e  max=%.3e  time=%.3f ms\n", fi2, mi2, t_ir2);
    printf("Log|det(S)| check         : fp64=%.10f  unscaled_eq32=%.10f  diff=%.3e\n",
           logdet64, logdet_est, fabs(logdet64 - logdet_est));

    if (mi2 > 1e-12) {
        fprintf(stderr, "FAIL: max residual %.3e exceeds 1e-12 threshold\n", mi2);
        return 1;
    }
    printf("PASS: Equilibrated FP32 LU + 2 FP64 IR steps achieved max residual %.3e\n", mi2);
    return 0;
}
