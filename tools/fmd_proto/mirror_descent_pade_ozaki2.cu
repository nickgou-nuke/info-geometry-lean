/*
 * Synthetic constrained entropic matrix-optimization benchmark on NVIDIA
 * GB10 (sm_121), not an FMD calculation or measured FMD workload:
 *   1. Zero-log matrix mirror descent with Higham [13/13] Padé
 *      scaling-and-squaring, floating-point trace normalization, and shared
 *      synthetic constraints.
 *   2. Linearized Chambolle-Pock PDHG + Lambert-W_0 / Wright-Omega spectral
 *      prox, with a Frobenius step-size bound whose hypotheses are documented
 *      in InfoGeometry/Canonical/MatrixPDHGSpectralLift.lean.
 *   3. Ozaki II CRT contractions compared with native cuBLAS FP64.
 *
 * Results are scoped to this generated finite test problem. They do not
 * establish FMD speedup, general convergence, or IEEE floating-point exactness.
 */

#include "ozaki2_crt_engine.cuh"

#include <cublas_v2.h>
#include <cuda_runtime.h>
#include <dlfcn.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define N_DIM 64
#define N_OMEGA 128
#define M_SYM 7
#define JACOBI_MAX_SWEEPS 14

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

/* ---------------- CPU Reference Spectral Exp ---------------- */

static void cpu_jacobi_symeig_64(const double *M_in, double *d_out, double *U_out) {
    double A[N_DIM][N_DIM];
    double V[N_DIM][N_DIM];
    for (int i = 0; i < N_DIM; ++i) {
        for (int j = 0; j < N_DIM; ++j) {
            A[i][j] = 0.5 * (M_in[i * N_DIM + j] + M_in[j * N_DIM + i]);
            V[i][j] = (i == j) ? 1.0 : 0.0;
        }
    }
    for (int sweep = 0; sweep < 24; ++sweep) {
        double off2 = 0.0;
        for (int p = 0; p < N_DIM; ++p)
            for (int q = p + 1; q < N_DIM; ++q)
                off2 += A[p][q] * A[p][q];
        if (off2 < 1e-30) break;
        for (int p = 0; p < N_DIM; ++p) {
            for (int q = p + 1; q < N_DIM; ++q) {
                double apq = A[p][q];
                if (fabs(apq) < 1e-18) continue;
                double tau = (A[q][q] - A[p][p]) / (2.0 * apq);
                double t = (tau >= 0.0) ? (1.0 / (tau + sqrt(1.0 + tau * tau)))
                                        : (-1.0 / (-tau + sqrt(1.0 + tau * tau)));
                double c = 1.0 / sqrt(1.0 + t * t);
                double s = t * c;
                A[p][p] -= t * apq;
                A[q][q] += t * apq;
                A[p][q] = 0.0;
                A[q][p] = 0.0;
                for (int r = 0; r < N_DIM; ++r) {
                    if (r != p && r != q) {
                        double arp = A[r][p], arq = A[r][q];
                        A[r][p] = c * arp - s * arq;
                        A[p][r] = A[r][p];
                        A[r][q] = s * arp + c * arq;
                        A[q][r] = A[r][q];
                    }
                    double vrp = V[r][p], vrq = V[r][q];
                    V[r][p] = c * vrp - s * vrq;
                    V[r][q] = s * vrp + c * vrq;
                }
            }
        }
    }
    for (int i = 0; i < N_DIM; ++i) d_out[i] = A[i][i];
    for (int i = 0; i < N_DIM; ++i)
        for (int j = 0; j < N_DIM; ++j)
            U_out[i * N_DIM + j] = V[i][j];
}

static void cpu_exp_sym_64(const double *X, double *E) {
    double d[N_DIM], U[N_DIM * N_DIM];
    cpu_jacobi_symeig_64(X, d, U);
    for (int i = 0; i < N_DIM; ++i) {
        for (int j = 0; j < N_DIM; ++j) {
            double s = 0.0;
            for (int k = 0; k < N_DIM; ++k) {
                s += U[i * N_DIM + k] * exp(d[k]) * U[j * N_DIM + k];
            }
            E[i * N_DIM + j] = s;
        }
    }
}

static int all_finite(const double *x, size_t count) {
    for (size_t i = 0; i < count; ++i)
        if (!isfinite(x[i])) return 0;
    return 1;
}

/* ---------------- Device Higham [13/13] Pade Matrix Exponential ---------------- */

/* Fused scaling-and-squaring implementation.  The six 64x64 work matrices
 * A, A2, A4, A6, Q, and R live in one block's dynamic shared memory from the
 * initial load through the final output.  Q/R are reused for the rational
 * solve and squaring, so the kernel has no global intermediate-matrix
 * roundtrips.  For N_DIM=64 and padded stride 65 this requires 200,708 bytes
 * per block (about 196.4 KiB), not 32 KiB total. */
__global__ void pade13_fused_kernel(
    const double *__restrict__ X_in,
    double *__restrict__ L_log,
    double *__restrict__ rho_out,
    double *__restrict__ rho_bar,
    const double *__restrict__ rho_prev,
    double *__restrict__ max_trace_error_per_node,
    double A_mass,
    int do_mass_norm,
    int n_batch) {
    extern __shared__ double smem[];
    constexpr int stride = N_DIM + 1;
    constexpr int mat_size = N_DIM * stride;
    double *A = smem;
    double *A2 = A + mat_size;
    double *A4 = A2 + mat_size;
    double *A6 = A4 + mat_size;
    double *Q = A6 + mat_size;
    double *R = Q + mat_size;
    double *col_sums = R + mat_size;
    double *diag_buf = col_sums + N_DIM;
    int *s_piv = reinterpret_cast<int *>(diag_buf + N_DIM);

    const int b = static_cast<int>(blockIdx.x);
    if (b >= n_batch) return;
    const int tid = static_cast<int>(threadIdx.x);
    const size_t base = static_cast<size_t>(b) * N_DIM * N_DIM;

    double col_sum = 0.0;
    for (int i = 0; i < N_DIM; ++i) {
        const double x = X_in[base + static_cast<size_t>(i) * N_DIM + tid];
        A[i * stride + tid] = x;
        col_sum += fabs(x);
    }
    col_sums[tid] = col_sum;
    __syncthreads();

    if (tid == 0) {
        double norm1 = 0.0;
        for (int j = 0; j < N_DIM; ++j)
            if (col_sums[j] > norm1) norm1 = col_sums[j];
        constexpr double theta13 = 2.685960175574076;
        int s = 0;
        if (norm1 > theta13) s = static_cast<int>(ceil(log2(norm1 / theta13)));
        *s_piv = s;
    }
    __syncthreads();

    const int s = *s_piv;
    const double scale = s > 0 ? ldexp(1.0, -s) : 1.0;
    for (int i = 0; i < N_DIM; ++i) A[i * stride + tid] *= scale;
    __syncthreads();

    /* A2 = A*A; A4 = A2*A2; A6 = A2*A4. */
    for (int i = 0; i < N_DIM; ++i) {
        double acc = 0.0;
        for (int k = 0; k < N_DIM; ++k)
            acc = fma(A[i * stride + k], A[k * stride + tid], acc);
        A2[i * stride + tid] = acc;
    }
    __syncthreads();
    for (int i = 0; i < N_DIM; ++i) {
        double acc = 0.0;
        for (int k = 0; k < N_DIM; ++k)
            acc = fma(A2[i * stride + k], A2[k * stride + tid], acc);
        A4[i * stride + tid] = acc;
    }
    __syncthreads();
    for (int i = 0; i < N_DIM; ++i) {
        double acc = 0.0;
        for (int k = 0; k < N_DIM; ++k)
            acc = fma(A2[i * stride + k], A4[k * stride + tid], acc);
        A6[i * stride + tid] = acc;
    }
    __syncthreads();

    constexpr double b0  = 64764752532480000.0;
    constexpr double b1  = 32382376266240000.0;
    constexpr double b2  = 7771770303897600.0;
    constexpr double b3  = 1187353796428800.0;
    constexpr double b4  = 129060195264000.0;
    constexpr double b5  = 10559470521600.0;
    constexpr double b6  = 670442572800.0;
    constexpr double b7  = 33522128640.0;
    constexpr double b8  = 1323241920.0;
    constexpr double b9  = 40840800.0;
    constexpr double b10 = 960960.0;
    constexpr double b11 = 16380.0;
    constexpr double b12 = 182.0;
    constexpr double b13 = 1.0;

    /* Q = T_odd; R = A6*T_odd + b7*A6 + b5*A4 + b3*A2 + b1*I. */
    for (int i = 0; i < N_DIM; ++i)
        Q[i * stride + tid] = b13 * A6[i * stride + tid] +
                              b11 * A4[i * stride + tid] +
                              b9 * A2[i * stride + tid];
    __syncthreads();
    for (int i = 0; i < N_DIM; ++i) {
        double acc = 0.0;
        for (int k = 0; k < N_DIM; ++k)
            acc = fma(A6[i * stride + k], Q[k * stride + tid], acc);
        R[i * stride + tid] = acc + b7 * A6[i * stride + tid] +
            b5 * A4[i * stride + tid] + b3 * A2[i * stride + tid] +
            ((i == tid) ? b1 : 0.0);
    }
    __syncthreads();

    /* Q = U = A*R.  A is then reused for T_even. */
    for (int i = 0; i < N_DIM; ++i) {
        double acc = 0.0;
        for (int k = 0; k < N_DIM; ++k)
            acc = fma(A[i * stride + k], R[k * stride + tid], acc);
        Q[i * stride + tid] = acc;
    }
    __syncthreads();

    /* A = T_even; R = V = A6*T_even + b6*A6 + b4*A4 + b2*A2 + b0*I. */
    for (int i = 0; i < N_DIM; ++i)
        A[i * stride + tid] = b12 * A6[i * stride + tid] +
                              b10 * A4[i * stride + tid] +
                              b8 * A2[i * stride + tid];
    __syncthreads();
    for (int i = 0; i < N_DIM; ++i) {
        double acc = 0.0;
        for (int k = 0; k < N_DIM; ++k)
            acc = fma(A6[i * stride + k], A[k * stride + tid], acc);
        R[i * stride + tid] = acc + b6 * A6[i * stride + tid] +
            b4 * A4[i * stride + tid] + b2 * A2[i * stride + tid] +
            ((i == tid) ? b0 : 0.0);
    }
    __syncthreads();

    /* Form Q=V-U and R=V+U, then solve Q*R^{-1}=exp(A) by Gauss--Jordan. */
    for (int i = 0; i < N_DIM; ++i) {
        const double v = R[i * stride + tid];
        const double u = Q[i * stride + tid];
        Q[i * stride + tid] = v - u;
        R[i * stride + tid] = v + u;
    }
    __syncthreads();

    for (int k = 0; k < N_DIM; ++k) {
        if (tid == 0) {
            int best = k;
            double best_v = fabs(Q[k * stride + k]);
            for (int r = k + 1; r < N_DIM; ++r) {
                const double candidate = fabs(Q[r * stride + k]);
                if (candidate > best_v) { best_v = candidate; best = r; }
            }
            *s_piv = best;
        }
        __syncthreads();
        const int pivot = *s_piv;
        if (pivot != k) {
            double tmp = Q[k * stride + tid];
            Q[k * stride + tid] = Q[pivot * stride + tid];
            Q[pivot * stride + tid] = tmp;
            tmp = R[k * stride + tid];
            R[k * stride + tid] = R[pivot * stride + tid];
            R[pivot * stride + tid] = tmp;
        }
        __syncthreads();
        if (tid == 0) col_sums[0] = 1.0 / Q[k * stride + k];
        __syncthreads();
        const double inv_pivot = col_sums[0];
        Q[k * stride + tid] *= inv_pivot;
        R[k * stride + tid] *= inv_pivot;
        __syncthreads();
        col_sums[tid] = Q[tid * stride + k];
        __syncthreads();
        for (int r = 0; r < N_DIM; ++r) {
            if (r != k) {
                const double factor = col_sums[r];
                Q[r * stride + tid] -= factor * Q[k * stride + tid];
                R[r * stride + tid] -= factor * R[k * stride + tid];
            }
        }
        __syncthreads();
    }

    double *cur = R;
    double *next = Q;
    for (int it = 0; it < s; ++it) {
        for (int i = 0; i < N_DIM; ++i) {
            double acc = 0.0;
            for (int k = 0; k < N_DIM; ++k)
                acc = fma(cur[i * stride + k], cur[k * stride + tid], acc);
            next[i * stride + tid] = acc;
        }
        __syncthreads();
        double *tmp = cur;
        cur = next;
        next = tmp;
    }

    for (int i = tid + 1; i < N_DIM; ++i) {
        const double sym = 0.5 * (cur[tid * stride + i] + cur[i * stride + tid]);
        cur[tid * stride + i] = sym;
        cur[i * stride + tid] = sym;
    }
    __syncthreads();
    diag_buf[tid] = cur[tid * stride + tid];
    __syncthreads();
    for (int step = N_DIM / 2; step > 0; step >>= 1) {
        if (tid < step) diag_buf[tid] += diag_buf[tid + step];
        __syncthreads();
    }

    const double trace = diag_buf[0];
    const double ratio = do_mass_norm ? A_mass / trace : 1.0;
    const double log_ratio = do_mass_norm ? log(ratio) : 0.0;
    if (do_mass_norm && max_trace_error_per_node != nullptr) {
        diag_buf[tid] = ratio * cur[tid * stride + tid];
        __syncthreads();
        for (int step = N_DIM / 2; step > 0; step >>= 1) {
            if (tid < step) diag_buf[tid] += diag_buf[tid + step];
            __syncthreads();
        }
        if (tid == 0) {
            const double error = fabs(diag_buf[0] - A_mass);
            if (error > max_trace_error_per_node[b])
                max_trace_error_per_node[b] = error;
        }
        __syncthreads();
    }
    for (int i = 0; i < N_DIM; ++i) {
        const size_t idx = base + static_cast<size_t>(i) * N_DIM + tid;
        const double val = ratio * cur[i * stride + tid];
        rho_out[idx] = val;
        if (rho_bar != nullptr && rho_prev != nullptr)
            rho_bar[idx] = 2.0 * val - rho_prev[idx];
        if (do_mass_norm && L_log != nullptr && i == tid)
            L_log[idx] += log_ratio;
    }
}

/* Step 1: Compute A = 2^{-s} X, A2 = A^2, A4 = A2^2, A6 = A2*A4,
 * and V - U, V + U using 66.5 KB dynamic shared memory + global A1/A2/A4/A6 buffers.
 * One block (64 threads) per matrix b in [0, n_batch). */
__global__ void pade13_poly_kernel(
    const double *__restrict__ X_in,
    double *__restrict__ g_A1,
    double *__restrict__ g_A2,
    double *__restrict__ g_A4,
    double *__restrict__ g_A6,
    double *__restrict__ g_Q, /* V - U */
    double *__restrict__ g_R, /* V + U */
    int *__restrict__ g_s,
    int n_batch) {
    extern __shared__ double smem[];
    const int stride = N_DIM + 1;
    double *W0 = smem;                  /* N_DIM * stride = 4160 doubles */
    double *W1 = smem + N_DIM * stride; /* N_DIM * stride = 4160 doubles */
    double *col_norms = smem + 2 * N_DIM * stride; /* 64 doubles */
    int *s_pow = (int *)(col_norms + N_DIM);

    int b = (int)blockIdx.x;
    if (b >= n_batch) return;
    int col = (int)threadIdx.x;
    size_t base = (size_t)b * N_DIM * N_DIM;

    double csum = 0.0;
    for (int i = 0; i < N_DIM; ++i) {
        double v = X_in[base + (size_t)i * N_DIM + col];
        W0[i * stride + col] = v;
        csum += fabs(v);
    }
    col_norms[col] = csum;
    __syncthreads();

    if (col == 0) {
        double norm1 = 0.0;
        for (int j = 0; j < N_DIM; ++j)
            if (col_norms[j] > norm1) norm1 = col_norms[j];
        const double theta13 = 2.685960175574076;
        int s = 0;
        if (norm1 > theta13) {
            s = (int)ceil(log2(norm1 / theta13));
            if (s < 0) s = 0;
        }
        *s_pow = s;
        g_s[b] = s;
    }
    __syncthreads();

    int s = *s_pow;
    double scale = (s > 0) ? ldexp(1.0, -s) : 1.0;
    for (int i = 0; i < N_DIM; ++i) {
        double v = W0[i * stride + col] * scale;
        W0[i * stride + col] = v;
        g_A1[base + (size_t)i * N_DIM + col] = v;
    }
    __syncthreads();

    /* W1 = A2 = W0 * W0 */
    for (int i = 0; i < N_DIM; ++i) {
        double acc = 0.0;
        for (int k = 0; k < N_DIM; ++k) acc = fma(W0[i * stride + k], W0[k * stride + col], acc);
        W1[i * stride + col] = acc;
        g_A2[base + (size_t)i * N_DIM + col] = acc;
    }
    __syncthreads();

    /* W0 = A4 = W1 * W1 */
    for (int i = 0; i < N_DIM; ++i) {
        double acc = 0.0;
        for (int k = 0; k < N_DIM; ++k) acc = fma(W1[i * stride + k], W1[k * stride + col], acc);
        W0[i * stride + col] = acc;
        g_A4[base + (size_t)i * N_DIM + col] = acc;
    }
    __syncthreads();

    /* Form A6 = W1(A2) * W0(A4) into g_A6 */
    for (int i = 0; i < N_DIM; ++i) {
        double acc = 0.0;
        for (int k = 0; k < N_DIM; ++k) acc = fma(W1[i * stride + k], W0[k * stride + col], acc);
        g_A6[base + (size_t)i * N_DIM + col] = acc;
    }
    __syncthreads();

    const double b0  = 64764752532480000.0;
    const double b1  = 32382376266240000.0;
    const double b2  = 7771770303897600.0;
    const double b3  = 1187353796428800.0;
    const double b4  = 129060195264000.0;
    const double b5  = 10559470521600.0;
    const double b6  = 670442572800.0;
    const double b7  = 33522128640.0;
    const double b8  = 1323241920.0;
    const double b9  = 40840800.0;
    const double b10 = 960960.0;
    const double b11 = 16380.0;
    const double b12 = 182.0;
    const double b13 = 1.0;

    /* T_odd = b13*A6 + b11*A4 + b9*A2 -> W0, and A6 -> W1 */
    for (int i = 0; i < N_DIM; ++i) {
        double a2 = g_A2[base + (size_t)i * N_DIM + col];
        double a4 = W0[i * stride + col];
        double a6 = g_A6[base + (size_t)i * N_DIM + col];
        W1[i * stride + col] = a6;
        W0[i * stride + col] = b13 * a6 + b11 * a4 + b9 * a2;
    }
    __syncthreads();

    /* W_odd = A6 * T_odd + b7*A6 + b5*A4 + b3*A2 + b1*I -> g_Q temporarily */
    for (int i = 0; i < N_DIM; ++i) {
        double acc = 0.0;
        for (int k = 0; k < N_DIM; ++k) acc = fma(W1[i * stride + k], W0[k * stride + col], acc);
        double a2 = g_A2[base + (size_t)i * N_DIM + col];
        double a4 = g_A4[base + (size_t)i * N_DIM + col];
        double a6 = W1[i * stride + col];
        g_Q[base + (size_t)i * N_DIM + col] =
            acc + b7 * a6 + b5 * a4 + b3 * a2 + ((i == col) ? b1 : 0.0);
    }
    __syncthreads();

    /* Load A1 -> W1, W_odd -> W0, compute U = A1 * W_odd -> g_R temporarily */
    for (int i = 0; i < N_DIM; ++i) {
        W1[i * stride + col] = g_A1[base + (size_t)i * N_DIM + col];
        W0[i * stride + col] = g_Q[base + (size_t)i * N_DIM + col];
    }
    __syncthreads();
    for (int i = 0; i < N_DIM; ++i) {
        double acc = 0.0;
        for (int k = 0; k < N_DIM; ++k) acc = fma(W1[i * stride + k], W0[k * stride + col], acc);
        g_R[base + (size_t)i * N_DIM + col] = acc; /* U */
    }
    __syncthreads();

    /* Load A6 -> W1, T_even = b12*A6 + b10*A4 + b8*A2 -> W0 */
    for (int i = 0; i < N_DIM; ++i) {
        double a2 = g_A2[base + (size_t)i * N_DIM + col];
        double a4 = g_A4[base + (size_t)i * N_DIM + col];
        double a6 = g_A6[base + (size_t)i * N_DIM + col];
        W1[i * stride + col] = a6;
        W0[i * stride + col] = b12 * a6 + b10 * a4 + b8 * a2;
    }
    __syncthreads();

    /* V = A6 * T_even + b6*A6 + b4*A4 + b2*A2 + b0*I; write Q = V - U, R = V + U */
    for (int i = 0; i < N_DIM; ++i) {
        double acc = 0.0;
        for (int k = 0; k < N_DIM; ++k) acc = fma(W1[i * stride + k], W0[k * stride + col], acc);
        double a2 = g_A2[base + (size_t)i * N_DIM + col];
        double a4 = g_A4[base + (size_t)i * N_DIM + col];
        double a6 = W1[i * stride + col];
        double v_val = acc + b6 * a6 + b4 * a4 + b2 * a2 + ((i == col) ? b0 : 0.0);
        double u_val = g_R[base + (size_t)i * N_DIM + col];
        g_Q[base + (size_t)i * N_DIM + col] = v_val - u_val;
        g_R[base + (size_t)i * N_DIM + col] = v_val + u_val;
    }
}

/* Step 2: Pivoted Gauss-Jordan solve (V - U) R = (V + U) + s squarings entirely in 66.5 KB SMEM,
 * optionally applying Step B trace normalization A_target / Tr(exp) and updating L_q in place. */
__global__ void pade13_solve_square_norm_kernel(
    const double *__restrict__ g_Q,
    const double *__restrict__ g_R,
    const int *__restrict__ g_s,
    double *__restrict__ L_log,   /* optional in/out: log state updated by +log(A/Z) I */
    double *__restrict__ rho_out, /* normalized exp output */
    double *__restrict__ rho_bar, /* optional over-relaxation output 2*rho_out - rho_prev */
    const double *__restrict__ rho_prev,
    double A_mass,
    int do_mass_norm,
    int n_batch) {
    extern __shared__ double smem[];
    const int stride = N_DIM + 1;
    double *Q = smem;
    double *R = smem + N_DIM * stride;
    double *col_k = smem + 2 * N_DIM * stride; /* 64 doubles */
    double *diag_buf = col_k + N_DIM;          /* 64 doubles */
    int *s_piv = (int *)(diag_buf + N_DIM);    /* 1 int */

    int b = (int)blockIdx.x;
    if (b >= n_batch) return;
    int tid = (int)threadIdx.x;
    size_t base = (size_t)b * N_DIM * N_DIM;

    for (int i = 0; i < N_DIM; ++i) {
        Q[i * stride + tid] = g_Q[base + (size_t)i * N_DIM + tid];
        R[i * stride + tid] = g_R[base + (size_t)i * N_DIM + tid];
    }
    __syncthreads();

    /* Pivoted Gauss-Jordan eliminating Q -> I on [Q | R] */
    for (int k = 0; k < N_DIM; ++k) {
        if (tid == 0) {
            int best = k;
            double best_v = fabs(Q[k * stride + k]);
            for (int r = k + 1; r < N_DIM; ++r) {
                double av = fabs(Q[r * stride + k]);
                if (av > best_v) {
                    best_v = av;
                    best = r;
                }
            }
            *s_piv = best;
        }
        __syncthreads();

        int piv = *s_piv;
        if (piv != k) {
            double tq = Q[k * stride + tid];
            Q[k * stride + tid] = Q[piv * stride + tid];
            Q[piv * stride + tid] = tq;

            double tr = R[k * stride + tid];
            R[k * stride + tid] = R[piv * stride + tid];
            R[piv * stride + tid] = tr;
        }
        __syncthreads();

        /* Broadcast the pivot inverse before any thread overwrites Q[k,k].
         * Loading Q[k,k] independently here races with thread `tid == k`
         * writing its normalized diagonal entry.  col_k is scratch until the
         * pivot column is copied below. */
        if (tid == 0) col_k[0] = 1.0 / Q[k * stride + k];
        __syncthreads();
        double inv_kk = col_k[0];
        Q[k * stride + tid] *= inv_kk;
        R[k * stride + tid] *= inv_kk;
        __syncthreads();

        /* Copy pivot column before row updates */
        col_k[tid] = Q[tid * stride + k];
        __syncthreads();

        for (int r = 0; r < N_DIM; ++r) {
            if (r != k) {
                double f = col_k[r];
                Q[r * stride + tid] -= f * Q[k * stride + tid];
                R[r * stride + tid] -= f * R[k * stride + tid];
            }
        }
        __syncthreads();
    }

    /* Repeated squaring R <- R * R s times, ping-ponging R <-> Q */
    int s = g_s[b];
    double *cur = R;
    double *nxt = Q;
    for (int it = 0; it < s; ++it) {
        for (int i = 0; i < N_DIM; ++i) {
            double acc = 0.0;
            for (int k = 0; k < N_DIM; ++k) {
                acc = fma(cur[i * stride + k], cur[k * stride + tid], acc);
            }
            nxt[i * stride + tid] = acc;
        }
        __syncthreads();
        double *tmp = cur;
        cur = nxt;
        nxt = tmp;
    }

    /* Symmetrize exp output and compute trace Z_q */
    for (int i = tid + 1; i < N_DIM; ++i) {
        double sym = 0.5 * (cur[tid * stride + i] + cur[i * stride + tid]);
        cur[tid * stride + i] = sym;
        cur[i * stride + tid] = sym;
    }
    __syncthreads();

    diag_buf[tid] = cur[tid * stride + tid];
    __syncthreads();
    for (int st = N_DIM / 2; st > 0; st >>= 1) {
        if (tid < st) diag_buf[tid] += diag_buf[tid + st];
        __syncthreads();
    }

    double Z = diag_buf[0];
    double ratio = do_mass_norm ? (A_mass / Z) : 1.0;
    double log_ratio = do_mass_norm ? log(ratio) : 0.0;

    /* This mirror path enforces the local trace constraint by scaling the
     * primal exponential and shifting its carried log-state.  Do not also
     * update a chemical-potential array here: mirror_log_step_kernel would
     * add that scalar shift again on the next iteration.  The separate PDHG
     * path retains its explicit baryon multiplier update. */
    for (int i = 0; i < N_DIM; ++i) {
        double val = ratio * cur[i * stride + tid];
        size_t idx = base + (size_t)i * N_DIM + tid;
        rho_out[idx] = val;
        if (rho_bar != nullptr && rho_prev != nullptr) {
            rho_bar[idx] = 2.0 * val - rho_prev[idx];
        }
        if (do_mass_norm && L_log != nullptr && i == tid) {
            L_log[idx] += log_ratio;
        }
    }
}

/* ---------------- Mirror Descent Log-Update & Coupled J^pi Kernels ---------------- */

__global__ void mirror_log_step_kernel(
    double *__restrict__ L_log,
    const double *__restrict__ H_eff,
    const double *__restrict__ P_sym, /* [M_SYM][N_OMEGA][64][64] */
    const double *__restrict__ weights,
    const double *__restrict__ mu_arr,
    const double *__restrict__ lam_arr, /* [M_SYM] */
    double tau,
    double beta,
    int n_omega) {
    int q = (int)blockIdx.x;
    if (q >= n_omega) return;
    int col = (int)threadIdx.x;
    int row_blk = (int)blockIdx.y; /* 0..7, 8 rows per block */
    int r0 = row_blk * 8;

    double w_prev = beta / (tau + beta);
    double gamma = (tau * beta) / (tau + beta);
    double id_shift = tau / (tau + beta);
    double mu_q = mu_arr[q];
    double w_q = weights[q];
    size_t mat_sz = (size_t)N_DIM * N_DIM;
    size_t q_off = (size_t)q * mat_sz;

    for (int r = r0; r < r0 + 8 && r < N_DIM; ++r) {
        size_t idx = q_off + (size_t)r * N_DIM + col;
        double g_val = H_eff[idx] - ((r == col) ? mu_q : 0.0);
        for (int a = 0; a < M_SYM; ++a) {
            double p_val = P_sym[(size_t)a * n_omega * mat_sz + idx];
            g_val -= w_q * lam_arr[a] * p_val;
        }
        L_log[idx] = w_prev * L_log[idx] - gamma * g_val - ((r == col) ? id_shift : 0.0);
    }
}

/* ---------------- Chambolle-Pock PDHG + Lambert-W_0 Kernels ---------------- */

__host__ __device__ __forceinline__ double lambert_w_prox_scalar(double d, double tau, double beta) {
    double ratio = beta / tau;
    double log_ratio = log(ratio);
    double z = ratio * d + log_ratio - 1.0;

    double u;
    if (z >= 1.5) {
        double lz = log(z);
        u = lz - lz / (z + 1.0);
    } else if (z <= -1.5) {
        u = z - exp(z);
    } else {
        u = 0.5 * (z - 1.0);
    }

    for (int it = 0; it < 7; ++it) {
        double eu = exp(u);
        double g = eu + u - z;
        double gp = eu + 1.0;
        double denom = gp - 0.5 * g * eu / gp;
        double du = g / denom;
        u -= du;
        if (fabs(du) <= 1e-15 * (1.0 + fabs(u))) break;
    }
    return exp(u - log_ratio);
}

__device__ __forceinline__ void tournament_pair(int r, int t, int &p, int &q) {
    if (t == 0) {
        p = 0;
        q = r + 1;
    } else {
        int a = (r + t) % (N_DIM - 1) + 1;
        int b = (r + (N_DIM - 1) - t) % (N_DIM - 1) + 1;
        p = (a < b) ? a : b;
        q = (a < b) ? b : a;
    }
}

__global__ void compute_pdhg_grad_step_kernel(
    const double *__restrict__ H_eff,
    const double *__restrict__ P_sym,
    const double *__restrict__ weights,
    const double *__restrict__ mu_arr,
    const double *__restrict__ lam_arr,
    double *__restrict__ grad_step,
    double tau,
    int n_omega) {
    int q = (int)blockIdx.x;
    if (q >= n_omega) return;
    int col = (int)threadIdx.x;
    int row_blk = (int)blockIdx.y;
    int r0 = row_blk * 8;

    double mu_q = mu_arr[q];
    double w_q = weights[q];
    size_t mat_sz = (size_t)N_DIM * N_DIM;
    size_t q_off = (size_t)q * mat_sz;

    for (int r = r0; r < r0 + 8 && r < N_DIM; ++r) {
        size_t idx = q_off + (size_t)r * N_DIM + col;
        double g = H_eff[idx] - ((r == col) ? mu_q : 0.0);
        for (int a = 0; a < M_SYM; ++a) {
            g -= w_q * lam_arr[a] * P_sym[(size_t)a * n_omega * mat_sz + idx];
        }
        grad_step[idx] = tau * g;
    }
}

__global__ void batched_spectral_lambert_prox_kernel(
    const double *__restrict__ rho_cur,
    const double *__restrict__ grad_step,
    double *__restrict__ rho_next,
    double *__restrict__ rho_bar,
    double *__restrict__ min_nu_out,
    double tau,
    double beta) {
    extern __shared__ double smem[];
    const int stride = N_DIM + 1;
    double *A = smem;
    double *V = smem + N_DIM * stride;
    int *p_arr = (int *)(V + N_DIM * stride);
    int *q_arr = p_arr + 32;
    double *c_arr = (double *)(q_arr + 32);
    double *s_arr = c_arr + 32;
    double *nu_arr = s_arr + 32;
    double *off_red = nu_arr + N_DIM;

    int b = (int)blockIdx.x;
    int tid = (int)threadIdx.x;
    size_t base = (size_t)b * N_DIM * N_DIM;

    for (int i = 0; i < N_DIM; ++i) {
        A[i * stride + tid] = rho_cur[base + i * N_DIM + tid] - grad_step[base + i * N_DIM + tid];
        V[i * stride + tid] = (i == tid) ? 1.0 : 0.0;
    }
    __syncthreads();

    for (int i = tid + 1; i < N_DIM; ++i) {
        double sym = 0.5 * (A[tid * stride + i] + A[i * stride + tid]);
        A[tid * stride + i] = sym;
        A[i * stride + tid] = sym;
    }
    __syncthreads();

    for (int sweep = 0; sweep < JACOBI_MAX_SWEEPS; ++sweep) {
        double local_max = 0.0;
        for (int j = tid + 1; j < N_DIM; ++j) {
            double v = fabs(A[tid * stride + j]);
            if (v > local_max) local_max = v;
        }
        off_red[tid] = local_max;
        __syncthreads();
        for (int s = N_DIM / 2; s > 0; s >>= 1) {
            if (tid < s && off_red[tid + s] > off_red[tid]) off_red[tid] = off_red[tid + s];
            __syncthreads();
        }
        if (off_red[0] < 1e-13) break;

        for (int round = 0; round < N_DIM - 1; ++round) {
            if (tid < 32) {
                int p, q;
                tournament_pair(round, tid, p, q);
                p_arr[tid] = p;
                q_arr[tid] = q;
                double apq = A[p * stride + q];
                double app = A[p * stride + p];
                double aqq = A[q * stride + q];
                if (fabs(apq) > 1e-16) {
                    double theta = 0.5 * (aqq - app) / apq;
                    double t = (theta >= 0.0)
                                   ? 1.0 / (theta + sqrt(1.0 + theta * theta))
                                   : -1.0 / (-theta + sqrt(1.0 + theta * theta));
                    double c = 1.0 / sqrt(1.0 + t * t);
                    c_arr[tid] = c;
                    s_arr[tid] = t * c;
                } else {
                    c_arr[tid] = 1.0;
                    s_arr[tid] = 0.0;
                }
            }
            __syncthreads();

            for (int t = 0; t < 32; ++t) {
                int p = p_arr[t], q = q_arr[t];
                double c = c_arr[t], s = s_arr[t];
                double apj = A[p * stride + tid], aqj = A[q * stride + tid];
                A[p * stride + tid] = c * apj - s * aqj;
                A[q * stride + tid] = s * apj + c * aqj;
            }
            __syncthreads();

            for (int t = 0; t < 32; ++t) {
                int p = p_arr[t], q = q_arr[t];
                double c = c_arr[t], s = s_arr[t];
                double aip = A[tid * stride + p], aiq = A[tid * stride + q];
                A[tid * stride + p] = c * aip - s * aiq;
                A[tid * stride + q] = s * aip + c * aiq;
                double vip = V[tid * stride + p], viq = V[tid * stride + q];
                V[tid * stride + p] = c * vip - s * viq;
                V[tid * stride + q] = s * vip + c * viq;
            }
            __syncthreads();
        }
    }

    double d_k = A[tid * stride + tid];
    double nu_k = lambert_w_prox_scalar(d_k, tau, beta);
    nu_arr[tid] = nu_k;
    off_red[tid] = nu_k;
    __syncthreads();
    for (int s = N_DIM / 2; s > 0; s >>= 1) {
        if (tid < s && off_red[tid + s] < off_red[tid]) off_red[tid] = off_red[tid + s];
        __syncthreads();
    }
    if (tid == 0) min_nu_out[b] = off_red[0];

    for (int i = 0; i < N_DIM; ++i) {
        double acc = 0.0;
        for (int k = 0; k < N_DIM; ++k) acc += V[i * stride + k] * nu_arr[k] * V[tid * stride + k];
        double cur = rho_cur[base + i * N_DIM + tid];
        rho_next[base + i * N_DIM + tid] = acc;
        rho_bar[base + i * N_DIM + tid] = 2.0 * acc - cur;
    }
}

/* Shared Euler-quadrature dual update:
 *   mu_q += sigma * (A_mass - Tr(rho_bar_q))   [when update_mu != 0]
 *   lam_a += sigma * (c_a - sum_q w_q Tr(P_{a,q} rho_bar_q)) */
__global__ void euler_coupled_dual_mass_kernel(
    const double *__restrict__ rho_bar,
    double *__restrict__ mu_arr,
    double A_mass,
    double sigma,
    int n_omega) {
    int q = (int)blockIdx.x * blockDim.x + threadIdx.x;
    if (q >= n_omega) return;
    size_t q_off = (size_t)q * N_DIM * N_DIM;
    double tr = 0.0;
    for (int i = 0; i < N_DIM; ++i) tr += rho_bar[q_off + (size_t)i * N_DIM + i];
    mu_arr[q] += sigma * (A_mass - tr);
}

__global__ void euler_coupled_sym_partial_kernel(
    const double *__restrict__ P_sym,   /* [M_SYM][N_OMEGA][64][64] */
    const double *__restrict__ rho_bar, /* [N_OMEGA][64][64] */
    const double *__restrict__ weights, /* [N_OMEGA] */
    double *__restrict__ per_node_contrib, /* [M_SYM][N_OMEGA] */
    int n_omega) {
    int q = (int)blockIdx.x;
    int a = (int)blockIdx.y;
    int tid = (int)threadIdx.x; /* 0..127 */
    __shared__ double ssum[128];

    size_t mat_sz = (size_t)N_DIM * N_DIM;
    size_t q_off = (size_t)q * mat_sz;
    size_t p_off = ((size_t)a * n_omega + q) * mat_sz;

    double local = 0.0;
    for (size_t idx = tid; idx < mat_sz; idx += 128) {
        local = fma(P_sym[p_off + idx], rho_bar[q_off + idx], local);
    }
    ssum[tid] = local;
    __syncthreads();
    for (int s = 64; s > 0; s >>= 1) {
        if (tid < s) ssum[tid] += ssum[tid + s];
        __syncthreads();
    }
    if (tid == 0) {
        per_node_contrib[(size_t)a * n_omega + q] = weights[q] * ssum[0];
    }
}

__global__ void euler_coupled_sym_reduce_update_kernel(
    const double *__restrict__ per_node_contrib,
    const double *__restrict__ c_target,
    double *__restrict__ lam_arr,
    double *__restrict__ sym_res_out,
    const double *__restrict__ sigma_arr,
    int do_update,
    int n_omega) {
    int a = (int)threadIdx.x;
    if (a >= M_SYM) return;
    double sum = 0.0;
    for (int q = 0; q < n_omega; ++q) {
        sum += per_node_contrib[(size_t)a * n_omega + q];
    }
    double r = c_target[a] - sum;
    if (sym_res_out) sym_res_out[a] = r;
    if (do_update && sigma_arr) lam_arr[a] += sigma_arr[a] * r;
}

/* Compute batched 64x64 trace from Ozaki II CRT matrix products Tr(P * rho) = diag sums */
__global__ void sum_diag_from_products_kernel(
    const double *__restrict__ Prod, /* [M_SYM][N_OMEGA][64][64] */
    const double *__restrict__ weights,
    double *__restrict__ per_node_contrib,
    int n_omega) {
    int q = (int)blockIdx.x * blockDim.x + threadIdx.x;
    int a = (int)blockIdx.y;
    if (q >= n_omega || a >= M_SYM) return;
    size_t mat_sz = (size_t)N_DIM * N_DIM;
    size_t off = ((size_t)a * n_omega + q) * mat_sz;
    double tr = 0.0;
    for (int i = 0; i < N_DIM; ++i) tr += Prod[off + (size_t)i * N_DIM + i];
    per_node_contrib[(size_t)a * n_omega + q] = weights[q] * tr;
}

/* ---------------- Main Experiment & Benchmark ---------------- */

int main(void) {
    int pade_finite = 1;
    cudaDeviceProp prop;
    CUDA_CHECK(cudaGetDeviceProperties(&prop, 0));
    printf("GPU: %s (sm_%d%d), OptInSMEM=%zu B\n",
           prop.name, prop.major, prop.minor, prop.sharedMemPerBlockOptin);

    size_t pade_smem = (2 * N_DIM * (N_DIM + 1) + 2 * N_DIM) * sizeof(double) + sizeof(int);
    size_t pade_fused_smem =
        (6 * N_DIM * (N_DIM + 1) + 2 * N_DIM) * sizeof(double) + sizeof(int);
    if (pade_fused_smem > prop.sharedMemPerBlockOptin) {
        fprintf(stderr, "Fused Pade needs %zu shared bytes/block; device opt-in limit is %zu\n",
                pade_fused_smem, prop.sharedMemPerBlockOptin);
        return 2;
    }
    size_t jacobi_smem =
        (2 * N_DIM * (N_DIM + 1) + 32 * 2 + N_DIM * 2) * sizeof(double) + 64 * sizeof(int);
    CUDA_CHECK(cudaFuncSetAttribute(
        pade13_poly_kernel, cudaFuncAttributeMaxDynamicSharedMemorySize, (int)pade_smem));
    CUDA_CHECK(cudaFuncSetAttribute(
        pade13_solve_square_norm_kernel, cudaFuncAttributeMaxDynamicSharedMemorySize, (int)pade_smem));
    CUDA_CHECK(cudaFuncSetAttribute(
        pade13_fused_kernel, cudaFuncAttributeMaxDynamicSharedMemorySize, (int)pade_fused_smem));
    CUDA_CHECK(cudaFuncSetAttribute(
        batched_spectral_lambert_prox_kernel, cudaFuncAttributeMaxDynamicSharedMemorySize, (int)jacobi_smem));

    cublasHandle_t handle;
    CUBLAS_CHECK(cublasCreate(&handle));

    void *lib_cublas = dlopen("libcublas.so", RTLD_LAZY | RTLD_LOCAL);
    ozaki2::cublasGemmStridedBatchedExFn real_gemm_ex =
        (ozaki2::cublasGemmStridedBatchedExFn)dlsym(lib_cublas, "cublasGemmStridedBatchedEx");
    if (!real_gemm_ex) {
        fprintf(stderr, "Failed to locate cublasGemmStridedBatchedEx\n");
        return 1;
    }

    /* ---------- Test 1: Validate GPU Higham [13/13] Pade exp vs CPU Spectral exp ---------- */
    {
        uint64_t trng = 0x123456789abcdef0ULL;
        const int TB = 8;
        size_t sz = (size_t)TB * N_DIM * N_DIM;
        double *hX = (double *)malloc(sz * sizeof(double));
        double *hE_gpu = (double *)malloc(sz * sizeof(double));
        double *hE_ref = (double *)malloc(N_DIM * N_DIM * sizeof(double));
        for (int b = 0; b < TB; ++b) {
            /* Several deterministic cases write only their diagonal or 2x2
             * blocks.  Clear the full matrix first so the intended spectrum
             * is independent of allocator contents. */
            memset(hX + (size_t)b * N_DIM * N_DIM, 0,
                   (size_t)N_DIM * N_DIM * sizeof(double));
            if (b == 0) {
                for (int i = 0; i < N_DIM; ++i)
                    hX[(size_t)b * N_DIM * N_DIM + i * N_DIM + i] =
                        0.1 * (i + 1) / N_DIM;
            } else if (b == 6) {
                /* Orthogonal 2x2 rotations of paired eigenvalues spanning
                 * [-50, 50], giving a non-diagonal stiff symmetric matrix. */
                for (int p = 0; p < N_DIM / 2; ++p) {
                    const int i = 2 * p, j = i + 1;
                    const double d0 = -50.0 + 100.0 * i / (N_DIM - 1);
                    const double d1 = -50.0 + 100.0 * j / (N_DIM - 1);
                    const double angle = 0.13 + 0.017 * p;
                    const double c = cos(angle), s = sin(angle);
                    hX[(size_t)b * N_DIM * N_DIM + i * N_DIM + i] = c*c*d0 + s*s*d1;
                    hX[(size_t)b * N_DIM * N_DIM + j * N_DIM + j] = s*s*d0 + c*c*d1;
                    hX[(size_t)b * N_DIM * N_DIM + i * N_DIM + j] = c*s*(d0-d1);
                    hX[(size_t)b * N_DIM * N_DIM + j * N_DIM + i] = c*s*(d0-d1);
                }
            } else if (b == 7) {
                for (int i = 0; i < N_DIM; ++i)
                    hX[(size_t)b * N_DIM * N_DIM + i * N_DIM + i] =
                        -50.0 + 100.0 * i / (N_DIM - 1);
            } else {
                const double sc = 0.5 + 0.6 * b;
                for (int i = 0; i < N_DIM; ++i) {
                    for (int j = i; j < N_DIM; ++j) {
                        const double v = sc * exp(-0.08 * (j - i)) * prng_next(&trng);
                        hX[(size_t)b * N_DIM * N_DIM + i * N_DIM + j] = v;
                        hX[(size_t)b * N_DIM * N_DIM + j * N_DIM + i] = v;
                    }
                }
            }
        }
        double *dX, *dA1, *dA2, *dA4, *dA6, *dQ, *dR, *dE, *dE_fused;
        int *ds;
        CUDA_CHECK(cudaMalloc(&dX, sz * sizeof(double)));
        CUDA_CHECK(cudaMalloc(&dA1, sz * sizeof(double)));
        CUDA_CHECK(cudaMalloc(&dA2, sz * sizeof(double)));
        CUDA_CHECK(cudaMalloc(&dA4, sz * sizeof(double)));
        CUDA_CHECK(cudaMalloc(&dA6, sz * sizeof(double)));
        CUDA_CHECK(cudaMalloc(&dQ, sz * sizeof(double)));
        CUDA_CHECK(cudaMalloc(&dR, sz * sizeof(double)));
        CUDA_CHECK(cudaMalloc(&dE, sz * sizeof(double)));
        CUDA_CHECK(cudaMalloc(&dE_fused, sz * sizeof(double)));
        CUDA_CHECK(cudaMalloc(&ds, TB * sizeof(int)));
        CUDA_CHECK(cudaMemcpy(dX, hX, sz * sizeof(double), cudaMemcpyHostToDevice));

        pade13_poly_kernel<<<TB, N_DIM, pade_smem>>>(dX, dA1, dA2, dA4, dA6, dQ, dR, ds, TB);
        pade13_solve_square_norm_kernel<<<TB, N_DIM, pade_smem>>>(
            dQ, dR, ds, nullptr, dE, nullptr, nullptr, 1.0, 0, TB);
        pade13_fused_kernel<<<TB, N_DIM, pade_fused_smem>>>(
            dX, nullptr, dE_fused, nullptr, nullptr, nullptr, 1.0, 0, TB);
        CUDA_CHECK(cudaMemcpy(hE_gpu, dE, sz * sizeof(double), cudaMemcpyDeviceToHost));
        double *hE_fused = (double *)malloc(sz * sizeof(double));
        CUDA_CHECK(cudaMemcpy(hE_fused, dE_fused, sz * sizeof(double), cudaMemcpyDeviceToHost));

        double max_rel_two_kernel = 0.0;
        double max_rel_fused = 0.0;
        double max_rel_between = 0.0;
        double max_stiff_diagonal_rel = 0.0;
        pade_finite = all_finite(hE_gpu, sz) && all_finite(hE_fused, sz);
        for (int b = 0; b < TB; ++b) {
            cpu_exp_sym_64(hX + (size_t)b * N_DIM * N_DIM, hE_ref);
            if (!all_finite(hE_ref, N_DIM * N_DIM)) pade_finite = 0;
            double err2 = 0.0, fused_err2 = 0.0, between_err2 = 0.0, ref2 = 0.0;
            for (int k = 0; k < N_DIM * N_DIM; ++k) {
                const size_t idx = (size_t)b * N_DIM * N_DIM + k;
                double d = hE_gpu[idx] - hE_ref[k];
                err2 += d * d;
                d = hE_fused[idx] - hE_ref[k];
                fused_err2 += d * d;
                d = hE_fused[idx] - hE_gpu[idx];
                between_err2 += d * d;
                ref2 += hE_ref[k] * hE_ref[k];
            }
            const double rel = sqrt(err2 / ref2);
            const double fused_rel = sqrt(fused_err2 / ref2);
            const double between_rel = sqrt(between_err2 / ref2);
            if (!isfinite(ref2) || !(ref2 > 0.0) || !isfinite(rel) ||
                !isfinite(fused_rel) || !isfinite(between_rel))
                pade_finite = 0;
            if (rel > max_rel_two_kernel) max_rel_two_kernel = rel;
            if (fused_rel > max_rel_fused) max_rel_fused = fused_rel;
            if (between_rel > max_rel_between) max_rel_between = between_rel;
        }
        for (int i = 0; i < N_DIM; ++i) {
            const double eig = -50.0 + 100.0 * i / (N_DIM - 1);
            const double expected = exp(eig);
            const double got = hE_fused[(size_t)7 * N_DIM * N_DIM + i * N_DIM + i];
            const double rel = fabs(got - expected) / expected;
            if (!isfinite(got) || !isfinite(rel)) pade_finite = 0;
            if (rel > max_stiff_diagonal_rel) max_stiff_diagonal_rel = rel;
        }
        printf("Pade [13/13] exp(X), spectra/norms from 0.1 to 50: two-kernel rel=%.3e, fused rel=%.3e, fused-vs-two-kernel=%.3e, stiff diagonal max rel=%.3e\n",
               max_rel_two_kernel, max_rel_fused, max_rel_between, max_stiff_diagonal_rel);
        cudaFree(dX); cudaFree(dA1); cudaFree(dA2); cudaFree(dA4);
        cudaFree(dA6); cudaFree(dQ); cudaFree(dR); cudaFree(dE); cudaFree(dE_fused); cudaFree(ds);
        free(hX); free(hE_gpu); free(hE_fused); free(hE_ref);
        if (!pade_finite || max_rel_two_kernel > 1e-12 || max_rel_fused > 1e-12 ||
            max_rel_between > 1e-12 || max_stiff_diagonal_rel > 1e-12) {
            fprintf(stderr, "FAIL: Pade [13/13] exp comparison is non-finite or exceeds 1e-12 relative Frobenius error\n");
            return 1;
        }
    }

    /* ---------- Setup Shared Euler-Quadrature J^pi Constrained Problem ---------- */
    const size_t mat_sz = (size_t)N_DIM * N_DIM;
    const size_t n_elems = (size_t)N_OMEGA * mat_sz;

    double *h_H = (double *)malloc(n_elems * sizeof(double));
    double *h_P = (double *)malloc((size_t)M_SYM * n_elems * sizeof(double));
    double *h_P_tiled = (double *)malloc((size_t)M_SYM * n_elems * sizeof(double));
    double *h_rho0 = (double *)malloc(n_elems * sizeof(double));
    double *h_L0 = (double *)calloc(n_elems, sizeof(double));
    double *h_rho_gt = (double *)malloc(n_elems * sizeof(double));
    double *h_w = (double *)malloc(N_OMEGA * sizeof(double));
    double *h_c = (double *)calloc(M_SYM, sizeof(double));

    double w_sum = 0.0;
    for (int q = 0; q < N_OMEGA; ++q) {
        double theta = M_PI * (q + 0.5) / (double)N_OMEGA;
        h_w[q] = sin(theta);
        w_sum += h_w[q];
    }
    for (int q = 0; q < N_OMEGA; ++q) h_w[q] /= w_sum;

    uint64_t rng = 0xfeedfacecafebeefULL;
    double L_sym_a_sq[M_SYM] = {0.0};
    double L_sym_frob_sq = 0.0;
    for (int q = 0; q < N_OMEGA; ++q) {
        double phase = 0.04 * (q % 32);
        for (int i = 0; i < N_DIM; ++i) {
            for (int j = 0; j < N_DIM; ++j) {
                size_t idx = (size_t)q * mat_sz + i * N_DIM + j;
                h_rho0[idx] = (i == j) ? 1.0 : 0.0; /* Tr(rho0_q) = 64 = A */
                h_L0[idx] = 0.0;                    /* exp(0) = I_64 */
                if (j >= i) {
                    double hval = (i == j) ? (0.4 + 0.025 * i + 0.1 * sin(phase + 0.1 * i))
                                           : (0.08 * exp(-0.2 * (j - i)) * cos(phase + 0.2 * (i + j)));
                    h_H[idx] = hval;
                    h_H[(size_t)q * mat_sz + j * N_DIM + i] = hval;
                }
            }
        }
        /* Positive-definite feasible target state rho_gt[q] with Tr(rho_gt[q]) = 64 */
        double tr_gt = 0.0;
        for (int i = 0; i < N_DIM; ++i) {
            for (int j = 0; j < N_DIM; ++j) {
                size_t idx = (size_t)q * mat_sz + i * N_DIM + j;
                double v = (i == j) ? (1.0 + 0.25 * cos(0.15 * (i + q)))
                                    : (0.03 * exp(-0.3 * abs(i - j)) * sin(0.1 * (i + j + q)));
                h_rho_gt[idx] = v;
                if (i == j) tr_gt += v;
            }
        }
        for (size_t k = 0; k < mat_sz; ++k) h_rho_gt[(size_t)q * mat_sz + k] *= (64.0 / tr_gt);

        for (int a = 0; a < M_SYM; ++a) {
            double p_frob2 = 0.0;
            for (int i = 0; i < N_DIM; ++i) {
                for (int j = i; j < N_DIM; ++j) {
                    double pv = 0.0;
                    if (a == 0) {
                        pv = (i == j) ? ((i < 32 ? 0.12 : -0.12) * (1.0 + 0.08 * cos(0.1 * q + i))) : 0.0;
                    } else if (a == 1) {
                        pv = (i == j) ? (((i % 2 == 0) ? 0.10 : -0.10) * (1.0 + 0.08 * sin(0.1 * q + i))) : 0.0;
                    } else if (i == j) pv = 0.06 * cos(0.3 * (a + 1) * (i + 1) + 0.05 * q);
                    else if (j == i + a) pv = 0.04 * sin(0.2 * i + 0.07 * q);
                    else pv = 0.004 * exp(-0.15 * (j - i)) * prng_next(&rng);

                    size_t p_idx = ((size_t)a * N_OMEGA + q) * mat_sz + i * N_DIM + j;
                    size_t p_sym_idx = ((size_t)a * N_OMEGA + q) * mat_sz + j * N_DIM + i;
                    h_P[p_idx] = pv;
                    h_P[p_sym_idx] = pv;
                    p_frob2 += (i == j) ? pv * pv : 2.0 * pv * pv;
                }
            }
            L_sym_a_sq[a] += h_w[q] * h_w[q] * p_frob2;
            L_sym_frob_sq += h_w[q] * h_w[q] * p_frob2;
            double tr_p = 0.0;
            for (size_t k = 0; k < mat_sz; ++k) {
                tr_p += h_P[((size_t)a * N_OMEGA + q) * mat_sz + k] *
                        h_rho_gt[(size_t)q * mat_sz + k];
            }
            h_c[a] += h_w[q] * tr_p;
        }
    }
    memcpy(h_P_tiled, h_P, (size_t)M_SYM * n_elems * sizeof(double));

    double L_frob_sq = (double)N_DIM + L_sym_frob_sq;
    const double A_mass = 64.0;
    const double beta = 2.0;
    /* Per-mode Pock-Chambolle preconditioned steps:
     *   sigma_mu        = 0.50 / (tau * ||I_64||_F^2)
     *   sigma_lam[a]    = (0.40 / M_SYM) / (tau * L_sym_a_sq[a])
     * Total dual-to-primal norm ratio sum <= 0.50 + 0.40 = 0.90 < 1. */
    double tau = 0.35;
    double sigma_mu = 0.55 / (tau * (double)N_DIM);
    double h_sigma_pdhg[M_SYM], h_sigma_md[M_SYM];
    double gamma = (tau * beta) / (tau + beta);
    for (int a = 0; a < M_SYM; ++a) {
        h_sigma_pdhg[a] = (0.35 / M_SYM) / (tau * L_sym_a_sq[a]);
        h_sigma_md[a] = (0.45 / M_SYM) / (gamma * 2.0 * L_sym_a_sq[a]);
    }
    const int N_ITERS = 300;

    printf("Problem: N_OMEGA=%d x (64x64) real sym, M_SYM=%d shared J^pi + Tr(rho_q)=64, beta=%.1f\n",
           N_OMEGA, M_SYM, beta);
    printf("Certified Frobenius norm^2: ||I_64||_F^2=%d, L_sym^2=%.5f (total=%.5f) -> tau=%.3f, "
           "sigma_mu=%.5f, sigma_lam[0..6] in [%.2f, %.2f]\n",
           N_DIM, L_sym_frob_sq, L_frob_sq, tau, sigma_mu, h_sigma_pdhg[0], h_sigma_pdhg[M_SYM - 1]);

    double *d_H, *d_P, *d_w, *d_c, *d_rho_tiled, *d_prod_oz, *d_sigma_pdhg, *d_sigma_md;
    CUDA_CHECK(cudaMalloc(&d_H, n_elems * sizeof(double)));
    CUDA_CHECK(cudaMalloc(&d_P, (size_t)M_SYM * n_elems * sizeof(double)));
    CUDA_CHECK(cudaMalloc(&d_w, N_OMEGA * sizeof(double)));
    CUDA_CHECK(cudaMalloc(&d_c, M_SYM * sizeof(double)));
    CUDA_CHECK(cudaMalloc(&d_rho_tiled, (size_t)M_SYM * n_elems * sizeof(double)));
    CUDA_CHECK(cudaMalloc(&d_prod_oz, (size_t)M_SYM * n_elems * sizeof(double)));
    CUDA_CHECK(cudaMalloc(&d_sigma_pdhg, M_SYM * sizeof(double)));
    CUDA_CHECK(cudaMalloc(&d_sigma_md, M_SYM * sizeof(double)));

    CUDA_CHECK(cudaMemcpy(d_H, h_H, n_elems * sizeof(double), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(d_P, h_P, (size_t)M_SYM * n_elems * sizeof(double), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(d_w, h_w, N_OMEGA * sizeof(double), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(d_c, h_c, M_SYM * sizeof(double), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(d_sigma_pdhg, h_sigma_pdhg, M_SYM * sizeof(double), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(d_sigma_md, h_sigma_md, M_SYM * sizeof(double), cudaMemcpyHostToDevice));

    /* Workspace buffers */
    double *d_L, *d_rho_cur, *d_rho_next, *d_rho_bar, *d_grad, *d_mu, *d_lam;
    double *d_contrib, *d_res, *d_min_nu, *d_mass_err;

    CUDA_CHECK(cudaMalloc(&d_L, n_elems * sizeof(double)));
    CUDA_CHECK(cudaMalloc(&d_rho_cur, n_elems * sizeof(double)));
    CUDA_CHECK(cudaMalloc(&d_rho_next, n_elems * sizeof(double)));
    CUDA_CHECK(cudaMalloc(&d_rho_bar, n_elems * sizeof(double)));
    CUDA_CHECK(cudaMalloc(&d_grad, n_elems * sizeof(double)));
    CUDA_CHECK(cudaMalloc(&d_mu, N_OMEGA * sizeof(double)));
    CUDA_CHECK(cudaMalloc(&d_lam, M_SYM * sizeof(double)));
    CUDA_CHECK(cudaMalloc(&d_contrib, (size_t)M_SYM * N_OMEGA * sizeof(double)));
    CUDA_CHECK(cudaMalloc(&d_res, M_SYM * sizeof(double)));
    CUDA_CHECK(cudaMalloc(&d_min_nu, N_OMEGA * sizeof(double)));
    CUDA_CHECK(cudaMalloc(&d_mass_err, N_OMEGA * sizeof(double)));

    cudaEvent_t ev0, ev1;
    CUDA_CHECK(cudaEventCreate(&ev0));
    CUDA_CHECK(cudaEventCreate(&ev1));

    /* Compute initial shared J^pi residual */
    CUDA_CHECK(cudaMemcpy(d_rho_cur, h_rho0, n_elems * sizeof(double), cudaMemcpyHostToDevice));
    dim3 pgrid(N_OMEGA, M_SYM);
    euler_coupled_sym_partial_kernel<<<pgrid, 128>>>(d_P, d_rho_cur, d_w, d_contrib, N_OMEGA);
    euler_coupled_sym_reduce_update_kernel<<<1, 32>>>(d_contrib, d_c, d_lam, d_res, nullptr, 0, N_OMEGA);
    double h_res0[M_SYM];
    CUDA_CHECK(cudaMemcpy(h_res0, d_res, M_SYM * sizeof(double), cudaMemcpyDeviceToHost));
    double rms_init = 0.0;
    for (int a = 0; a < M_SYM; ++a) rms_init += h_res0[a] * h_res0[a];
    rms_init = sqrt(rms_init / M_SYM);

    /* ---------- Solver 1: Zero-Log Matrix Mirror Descent (Pade [13/13] + Step B + Ozaki II) ---------- */
    CUDA_CHECK(cudaMemcpy(d_L, h_L0, n_elems * sizeof(double), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(d_rho_cur, h_rho0, n_elems * sizeof(double), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemset(d_mu, 0, N_OMEGA * sizeof(double)));
    CUDA_CHECK(cudaMemset(d_lam, 0, M_SYM * sizeof(double)));
    CUDA_CHECK(cudaMemset(d_mass_err, 0, N_OMEGA * sizeof(double)));

    dim3 ggrid(N_OMEGA, 8);

    CUDA_CHECK(cudaEventRecord(ev0));
    for (int it = 0; it < N_ITERS; ++it) {
        mirror_log_step_kernel<<<ggrid, N_DIM>>>(
            d_L, d_H, d_P, d_w, d_mu, d_lam, tau, beta, N_OMEGA);
        pade13_fused_kernel<<<N_OMEGA, N_DIM, pade_fused_smem>>>(
            d_L, d_L, d_rho_next, d_rho_bar, d_rho_cur, d_mass_err,
            A_mass, 1, N_OMEGA);
        euler_coupled_sym_partial_kernel<<<pgrid, 128>>>(d_P, d_rho_bar, d_w, d_contrib, N_OMEGA);
        euler_coupled_sym_reduce_update_kernel<<<1, 32>>>(
            d_contrib, d_c, d_lam, d_res, d_sigma_md, 1, N_OMEGA);
        double *tmp = d_rho_cur;
        d_rho_cur = d_rho_next;
        d_rho_next = tmp;
    }
    CUDA_CHECK(cudaEventRecord(ev1));
    CUDA_CHECK(cudaEventSynchronize(ev1));
    float ms_md = 0.0f;
    CUDA_CHECK(cudaEventElapsedTime(&ms_md, ev0, ev1));

    double *h_rho_md = (double *)malloc(n_elems * sizeof(double));
    CUDA_CHECK(cudaMemcpy(h_rho_md, d_rho_cur, n_elems * sizeof(double), cudaMemcpyDeviceToHost));
    euler_coupled_sym_partial_kernel<<<pgrid, 128>>>(d_P, d_rho_cur, d_w, d_contrib, N_OMEGA);
    euler_coupled_sym_reduce_update_kernel<<<1, 32>>>(d_contrib, d_c, d_lam, d_res, nullptr, 0, N_OMEGA);
    double h_res_md[M_SYM];
    CUDA_CHECK(cudaMemcpy(h_res_md, d_res, M_SYM * sizeof(double), cudaMemcpyDeviceToHost));

    double max_mass_err_md = 0.0, max_abs_res_md = 0.0, rms_md = 0.0;
    double h_mass_err_md[N_OMEGA];
    CUDA_CHECK(cudaMemcpy(h_mass_err_md, d_mass_err,
                          N_OMEGA * sizeof(double), cudaMemcpyDeviceToHost));
    int finite_md = all_finite(h_rho_md, n_elems) &&
                    all_finite(h_res_md, M_SYM) &&
                    all_finite(h_mass_err_md, N_OMEGA);
    for (int q = 0; q < N_OMEGA; ++q)
        if (h_mass_err_md[q] > max_mass_err_md) max_mass_err_md = h_mass_err_md[q];
    for (int q = 0; q < N_OMEGA; ++q) {
        double tr = 0.0;
        for (int i = 0; i < N_DIM; ++i) tr += h_rho_md[(size_t)q * mat_sz + i * N_DIM + i];
        if (fabs(tr - A_mass) > max_mass_err_md) max_mass_err_md = fabs(tr - A_mass);
    }
    for (int a = 0; a < M_SYM; ++a) {
        const double abs_res = fabs(h_res_md[a]);
        if (abs_res > max_abs_res_md) max_abs_res_md = abs_res;
        rms_md += h_res_md[a] * h_res_md[a];
    }
    rms_md = sqrt(rms_md / M_SYM);

    /* ---------- Ozaki II CRT numerical comparison on final synthetic contractions ---------- */
    for (int a = 0; a < M_SYM; ++a) {
        CUDA_CHECK(cudaMemcpy(d_rho_tiled + (size_t)a * n_elems, d_rho_cur,
                              n_elems * sizeof(double), cudaMemcpyDeviceToDevice));
    }
    CUBLAS_CHECK(ozaki2::run_dgemm_strided_batched(
        handle, real_gemm_ex, 16,
        CUBLAS_OP_N, CUBLAS_OP_N, N_DIM, N_DIM, N_DIM,
        1.0, d_P, N_DIM, mat_sz, d_rho_tiled, N_DIM, mat_sz,
        0.0, d_prod_oz, N_DIM, mat_sz, M_SYM * N_OMEGA));
    dim3 sgrid((N_OMEGA + 63) / 64, M_SYM);
    sum_diag_from_products_kernel<<<sgrid, 64>>>(d_prod_oz, d_w, d_contrib, N_OMEGA);
    euler_coupled_sym_reduce_update_kernel<<<1, 32>>>(d_contrib, d_c, d_lam, d_res, nullptr, 0, N_OMEGA);
    double h_res_oz[M_SYM];
    CUDA_CHECK(cudaMemcpy(h_res_oz, d_res, M_SYM * sizeof(double), cudaMemcpyDeviceToHost));
    int finite_oz = all_finite(h_res_oz, M_SYM);
    double max_oz_diff = 0.0;
    for (int a = 0; a < M_SYM; ++a) {
        double d = fabs(h_res_oz[a] - h_res_md[a]);
        if (d > max_oz_diff) max_oz_diff = d;
    }

    /* ---------- Solver 2: Chambolle-Pock PDHG + Lambert-W_0 (Certified Frobenius Step) ---------- */
    CUDA_CHECK(cudaMemcpy(d_rho_cur, h_rho0, n_elems * sizeof(double), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemset(d_mu, 0, N_OMEGA * sizeof(double)));
    CUDA_CHECK(cudaMemset(d_lam, 0, M_SYM * sizeof(double)));

    CUDA_CHECK(cudaEventRecord(ev0));
    for (int it = 0; it < N_ITERS; ++it) {
        compute_pdhg_grad_step_kernel<<<ggrid, N_DIM>>>(
            d_H, d_P, d_w, d_mu, d_lam, d_grad, tau, N_OMEGA);
        batched_spectral_lambert_prox_kernel<<<N_OMEGA, N_DIM, jacobi_smem>>>(
            d_rho_cur, d_grad, d_rho_next, d_rho_bar, d_min_nu, tau, beta);
        euler_coupled_dual_mass_kernel<<<(N_OMEGA + 63) / 64, 64>>>(
            d_rho_bar, d_mu, A_mass, sigma_mu, N_OMEGA);
        euler_coupled_sym_partial_kernel<<<pgrid, 128>>>(d_P, d_rho_bar, d_w, d_contrib, N_OMEGA);
        euler_coupled_sym_reduce_update_kernel<<<1, 32>>>(
            d_contrib, d_c, d_lam, d_res, d_sigma_pdhg, 1, N_OMEGA);
        double *tmp = d_rho_cur;
        d_rho_cur = d_rho_next;
        d_rho_next = tmp;
    }
    CUDA_CHECK(cudaEventRecord(ev1));
    CUDA_CHECK(cudaEventSynchronize(ev1));
    float ms_pdhg = 0.0f;
    CUDA_CHECK(cudaEventElapsedTime(&ms_pdhg, ev0, ev1));

    double *h_rho_pdhg = (double *)malloc(n_elems * sizeof(double));
    double h_min_nu[N_OMEGA], h_res_pdhg[M_SYM];
    CUDA_CHECK(cudaMemcpy(h_rho_pdhg, d_rho_cur, n_elems * sizeof(double), cudaMemcpyDeviceToHost));
    CUDA_CHECK(cudaMemcpy(h_min_nu, d_min_nu, N_OMEGA * sizeof(double), cudaMemcpyDeviceToHost));
    euler_coupled_sym_partial_kernel<<<pgrid, 128>>>(d_P, d_rho_cur, d_w, d_contrib, N_OMEGA);
    euler_coupled_sym_reduce_update_kernel<<<1, 32>>>(d_contrib, d_c, d_lam, d_res, nullptr, 0, N_OMEGA);
    CUDA_CHECK(cudaMemcpy(h_res_pdhg, d_res, M_SYM * sizeof(double), cudaMemcpyDeviceToHost));
    int finite_pdhg = all_finite(h_rho_pdhg, n_elems) &&
                      all_finite(h_min_nu, N_OMEGA) &&
                      all_finite(h_res_pdhg, M_SYM);

    double max_mass_err_pdhg = 0.0, max_abs_res_pdhg = 0.0;
    double rms_pdhg = 0.0, global_min_nu = 1e30;
    for (int q = 0; q < N_OMEGA; ++q) {
        if (h_min_nu[q] < global_min_nu) global_min_nu = h_min_nu[q];
        double tr = 0.0;
        for (int i = 0; i < N_DIM; ++i) tr += h_rho_pdhg[(size_t)q * mat_sz + i * N_DIM + i];
        if (fabs(tr - A_mass) > max_mass_err_pdhg) max_mass_err_pdhg = fabs(tr - A_mass);
    }
    for (int a = 0; a < M_SYM; ++a) {
        const double abs_res = fabs(h_res_pdhg[a]);
        if (abs_res > max_abs_res_pdhg) max_abs_res_pdhg = abs_res;
        rms_pdhg += h_res_pdhg[a] * h_res_pdhg[a];
    }
    rms_pdhg = sqrt(rms_pdhg / M_SYM);

    /* Compare final densities between Mirror Descent (Pade) and Chambolle-Pock PDHG (Lambert-W) */
    double diff2 = 0.0, ref2 = 0.0;
    for (size_t k = 0; k < n_elems; ++k) {
        double d = h_rho_md[k] - h_rho_pdhg[k];
        diff2 += d * d;
        ref2 += h_rho_md[k] * h_rho_md[k];
    }
    double rel_solvers = sqrt(diff2 / ref2);

    printf("\n=== GB10 (sm_121) Synthetic Coupled Euler-Constraint Benchmark (%d iters x %d matrices) ===\n",
           N_ITERS, N_OMEGA);
    printf("Initial shared J^pi constraint RMS     : %.3e\n", rms_init);
    printf("Zero-Log Matrix Mirror Descent (Pade)  : %.3f ms (%.2f us/mat-iter) | "
           "max|Tr-64|=%.3e | J^pi max=%.3e RMS=%.3e (%.1fx)\n",
           ms_md, (ms_md * 1000.0) / (N_ITERS * N_OMEGA),
           max_mass_err_md, max_abs_res_md, rms_md, rms_init / rms_md);
    printf("PDHG + Lambert-W_0 (14-sweep Jacobi)   : %.3f ms (%.2f us/mat-iter) | "
           "max|Tr-64|=%.3e | J^pi max=%.3e RMS=%.3e (%.1fx) | min_nu=%.3e\n",
           ms_pdhg, (ms_pdhg * 1000.0) / (N_ITERS * N_OMEGA),
           max_mass_err_pdhg, max_abs_res_pdhg, rms_pdhg,
           rms_init / rms_pdhg, global_min_nu);
    printf("Ozaki II CRT (S=16) vs FP64 constraint : max|dRes|=%.3e\n", max_oz_diff);
    printf("Mirror (Pade) vs PDHG (Lambert-W) rho  : rel_frob=%.3e\n", rel_solvers);

    int ok = pade_finite && finite_md && finite_pdhg && finite_oz && isfinite(rel_solvers) &&
             isfinite(rms_md) && isfinite(rms_pdhg) && isfinite(max_oz_diff) &&
             isfinite(global_min_nu) &&
             (max_mass_err_md < 1e-11) && (max_abs_res_md < 1e-6) &&
             (max_mass_err_pdhg < 1e-11) && (max_abs_res_pdhg < 1e-6) &&
             (global_min_nu > 0.0) && (max_oz_diff < 1e-12);

    cudaFree(d_H); cudaFree(d_P); cudaFree(d_w); cudaFree(d_c);
    cudaFree(d_rho_tiled); cudaFree(d_prod_oz); cudaFree(d_sigma_pdhg); cudaFree(d_sigma_md);
    cudaFree(d_L); cudaFree(d_rho_cur); cudaFree(d_rho_next); cudaFree(d_rho_bar);
    cudaFree(d_grad); cudaFree(d_mu); cudaFree(d_lam);
    cudaFree(d_contrib); cudaFree(d_res); cudaFree(d_min_nu);
    cudaFree(d_mass_err);
    free(h_H); free(h_P); free(h_P_tiled); free(h_rho0); free(h_L0);
    free(h_rho_gt); free(h_w); free(h_c); free(h_rho_md); free(h_rho_pdhg);
    cudaEventDestroy(ev0); cudaEventDestroy(ev1);
    cublasDestroy(handle);
    dlclose(lib_cublas);

    if (!ok) {
        fprintf(stderr, "FAIL: convergence/accuracy gate failed!\n");
        return 1;
    }
    printf("PASS: finite synthetic-problem checks passed (not general convergence or FMD validation).\n");
    return 0;
}
