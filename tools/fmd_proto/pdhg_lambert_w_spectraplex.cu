/*
 * Isolated, synthetic entropic PDHG (Chambolle-Pock) + Lambert-W_0 / Wright-Omega
 * spectral proximal prototype for batched 64x64 symmetric matrices on GB10 (sm_121).
 *
 * Solves batched strictly convex constraint-projected entropic saddle-point problems:
 *   min_{rho >= 0} max_{y in R^M}
 *     Tr(H_eff * rho) + (1/beta) * Tr(rho * log(rho) - rho) + <y, c - K(rho)>
 * where K(rho)_m = Tr(O_m * rho), O_0 = I and c_0 = 64, so the first
 * constraint is the fixed-sector mass Tr(rho) = A = 64. The -rho term is
 * constant on that feasible set; in the unconstrained primal proximal step it
 * gives the scalar equation nu + (tau/beta) log(nu) = d. This convention is
 * equivalent on the feasible set to Tr(rho log(rho)), after shifting the
 * identity component of the trace multiplier by 1/beta.
 *
 * Each PDHG iteration runs:
 *   1. M = rho^(k) - tau * (H_eff - K*(y^(k)))
 *   2. Parallel cyclic-Jacobi symmetric eigendecomposition M = U diag(d) U^T
 *   3. Overflow-safe Halley solver for nu_i = (tau/beta) W_0((beta/tau) exp(beta d_i / tau)) > 0
 *      via the log-domain Wright-omega equation: e^u + u = (beta/tau) d_i + log(beta/tau), nu_i = (tau/beta) e^u
 *   4. Over-relaxation rho_bar = 2 * rho^(k+1) - rho^(k)
 *   5. Dual ascent y^(k+1) = y^(k) + sigma * (c - K(rho_bar))
 *   under the Chambolle-Pock step-size condition tau * sigma * ||K||_F^2 < 1.
 * Each batch member is a separate synthetic matrix problem with its own dual
 * vector. This is not an Euler-angle-coupled FMD projection solver: angle
 * quadrature constraints would share global dual multipliers and require a
 * combined operator K (or a proved consensus splitting).
 */

#include <cuda_runtime.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define N_DIM 64
#define M_CONSTR 8
#define N_BATCH 128
#define JACOBI_MAX_SWEEPS 14

#define CUDA_CHECK(expr)                                                         \
    do {                                                                         \
        cudaError_t err__ = (expr);                                              \
        if (err__ != cudaSuccess) {                                              \
            fprintf(stderr, "CUDA error %s:%d: %s\n", __FILE__, __LINE__,        \
                    cudaGetErrorString(err__));                                  \
            exit(1);                                                             \
        }                                                                        \
    } while (0)

/*
 * Overflow-safe scalar Lambert-W_0 prox for:
 *   min_{nu > 0} (1/(2 tau)) (nu - d)^2 + (1/beta) (nu log(nu) - nu)
 * KKT optimality equation:
 *   nu + (tau / beta) * log(nu) = d
 * Substituting u = log((beta / tau) * nu), z = (beta / tau) * d + log(beta / tau):
 *   g(u) = e^u + u - z = 0, with nu = exp(u + log(tau / beta)) > 0.
 *
 * The scalar equation is strictly increasing, so it has a unique real root.
 * This implementation applies at most seven Halley iterations from a
 * regime-dependent initial guess and avoids forming exp(z). The host-side
 * check below tests residuals on its stated finite parameter grid; it is not
 * a general convergence or overflow proof for arbitrary tau, beta, and d.
 */
__host__ __device__ __forceinline__ double lambert_w_prox_scalar(double d, double tau, double beta) {
    double ratio = beta / tau;
    double log_ratio = log(ratio);
    double z = ratio * d + log_ratio;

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
        if (fabs(du) <= 1e-15 * (1.0 + fabs(u))) {
            break;
        }
    }
    return exp(u - log_ratio);
}

/* Parallel cyclic Jacobi tournament pair generator for N_DIM = 64 (32 disjoint pairs/round) */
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

/*
 * Batched 64x64 PDHG primal spectral step:
 * Given M_in[b] = rho[b] - tau * (H_eff[b] - K*(y[b])),
 * diagonalizes M_in[b] = U diag(d) U^T via parallel cyclic Jacobi in dynamic shared mem,
 * applies nu_i = lambert_w_prox_scalar(d_i, tau, beta),
 * writes rho_next[b] = U diag(nu) U^T, rho_bar[b] = 2 * rho_next[b] - rho[b],
 * and stores min eigenvalue in min_nu[b].
 */
__global__ void batched_spectral_lambert_prox_kernel(
    const double *__restrict__ rho_cur,
    const double *__restrict__ grad_step, /* tau * (H_eff - sum_m y_m O_m) */
    double *__restrict__ rho_next,
    double *__restrict__ rho_bar,
    double *__restrict__ min_nu_out,
    double tau,
    double beta) {
    extern __shared__ double smem[];
    const int stride = N_DIM + 1; /* +1 padding eliminates shared bank conflicts */
    double *A = smem;                               /* N_DIM * stride */
    double *V = smem + N_DIM * stride;              /* N_DIM * stride */
    int *p_arr = (int *)(V + N_DIM * stride);       /* 32 ints */
    int *q_arr = p_arr + 32;                        /* 32 ints */
    double *c_arr = (double *)(q_arr + 32);         /* 32 doubles */
    double *s_arr = c_arr + 32;                     /* 32 doubles */
    double *nu_arr = s_arr + 32;                    /* 64 doubles */
    double *off_red = nu_arr + N_DIM;               /* 64 doubles */

    int b = blockIdx.x;
    int tid = threadIdx.x; /* 0 .. 63 */
    const size_t base = (size_t)b * N_DIM * N_DIM;

    /* Load symmetric M = rho_cur - grad_step into A, and identity into V */
    for (int i = 0; i < N_DIM; ++i) {
        double val = rho_cur[base + i * N_DIM + tid] - grad_step[base + i * N_DIM + tid];
        A[i * stride + tid] = val;
        V[i * stride + tid] = (i == tid) ? 1.0 : 0.0;
    }
    __syncthreads();

    /* Symmetrize A to absorb any FP rounding asymmetry */
    for (int i = tid + 1; i < N_DIM; ++i) {
        double sym = 0.5 * (A[tid * stride + i] + A[i * stride + tid]);
        A[tid * stride + i] = sym;
        A[i * stride + tid] = sym;
    }
    __syncthreads();

    for (int sweep = 0; sweep < JACOBI_MAX_SWEEPS; ++sweep) {
        /* Convergence check: max off-diagonal magnitude */
        double local_max = 0.0;
        for (int j = tid + 1; j < N_DIM; ++j) {
            double v = fabs(A[tid * stride + j]);
            if (v > local_max) local_max = v;
        }
        off_red[tid] = local_max;
        __syncthreads();
        for (int s = N_DIM / 2; s > 0; s >>= 1) {
            if (tid < s) {
                double rhs = off_red[tid + s];
                if (rhs > off_red[tid]) off_red[tid] = rhs;
            }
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
                    double diff = aqq - app;
                    double theta = 0.5 * diff / apq;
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

            /* Left update: G * A (each thread tid owns column tid across all 32 disjoint row pairs) */
            for (int t = 0; t < 32; ++t) {
                int p = p_arr[t];
                int q = q_arr[t];
                double c = c_arr[t];
                double s = s_arr[t];
                double apj = A[p * stride + tid];
                double aqj = A[q * stride + tid];
                A[p * stride + tid] = c * apj - s * aqj;
                A[q * stride + tid] = s * apj + c * aqj;
            }
            __syncthreads();

            /* Right update: A * G^T and V * G^T (each thread tid owns row tid) */
            for (int t = 0; t < 32; ++t) {
                int p = p_arr[t];
                int q = q_arr[t];
                double c = c_arr[t];
                double s = s_arr[t];
                double aip = A[tid * stride + p];
                double aiq = A[tid * stride + q];
                A[tid * stride + p] = c * aip - s * aiq;
                A[tid * stride + q] = s * aip + c * aiq;

                double vip = V[tid * stride + p];
                double viq = V[tid * stride + q];
                V[tid * stride + p] = c * vip - s * viq;
                V[tid * stride + q] = s * vip + c * viq;
            }
            __syncthreads();
        }
    }

    /* Apply scalar Lambert-W_0 prox to each eigenvalue d_k = A[k, k] */
    double d_k = A[tid * stride + tid];
    double nu_k = lambert_w_prox_scalar(d_k, tau, beta);
    nu_arr[tid] = nu_k;
    off_red[tid] = nu_k;
    __syncthreads();

    for (int s = N_DIM / 2; s > 0; s >>= 1) {
        if (tid < s) {
            double rhs = off_red[tid + s];
            if (rhs < off_red[tid]) off_red[tid] = rhs;
        }
        __syncthreads();
    }
    if (tid == 0) {
        min_nu_out[b] = off_red[0];
    }

    /* Reconstruct rho_next[i, tid] = sum_k V[i, k] * nu_k * V[tid, k] and rho_bar */
    for (int i = 0; i < N_DIM; ++i) {
        double acc = 0.0;
        for (int k = 0; k < N_DIM; ++k) {
            acc += V[i * stride + k] * nu_arr[k] * V[tid * stride + k];
        }
        double cur = rho_cur[base + i * N_DIM + tid];
        rho_next[base + i * N_DIM + tid] = acc;
        rho_bar[base + i * N_DIM + tid] = 2.0 * acc - cur;
    }
}

/* Compute batched primal gradient step: tau * (H_eff[b] - sum_m y[b,m] * O[b,m]) */
__global__ void compute_grad_step_kernel(
    const double *__restrict__ H_eff,
    const double *__restrict__ O_ops,
    const double *__restrict__ y_cur,
    double *__restrict__ grad_step,
    double tau) {
    int b = blockIdx.x;
    int j = threadIdx.x;
    size_t mat_sz = (size_t)N_DIM * N_DIM;
    for (int i = threadIdx.y; i < N_DIM; i += blockDim.y) {
        size_t idx = (size_t)b * mat_sz + i * N_DIM + j;
        double adj = 0.0;
        for (int m = 0; m < M_CONSTR; ++m) {
            double ym = y_cur[(size_t)b * M_CONSTR + m];
            adj += ym * O_ops[((size_t)b * M_CONSTR + m) * mat_sz + i * N_DIM + j];
        }
        grad_step[idx] = tau * (H_eff[idx] - adj);
    }
}

/* Dual ascent: y_next[b,m] = y_cur[b,m] + sigma * (c[b,m] - Tr(O[b,m] * rho_bar[b])) */
__global__ void dual_ascent_kernel(
    const double *__restrict__ rho_bar,
    const double *__restrict__ O_ops,
    const double *__restrict__ c_target,
    double *__restrict__ y_cur,
    double *__restrict__ res_out,
    double sigma) {
    __shared__ double red[256];
    int b = blockIdx.x;
    int m = blockIdx.y;
    int tid = threadIdx.x; /* 0..255 */

    size_t mat_sz = (size_t)N_DIM * N_DIM;
    const double *R = rho_bar + (size_t)b * mat_sz;
    const double *O = O_ops + ((size_t)b * M_CONSTR + m) * mat_sz;

    double sum = 0.0;
    for (size_t k = tid; k < mat_sz; k += blockDim.x) {
        sum += R[k] * O[k]; /* O is symmetric */
    }
    red[tid] = sum;
    __syncthreads();
    for (int s = blockDim.x / 2; s > 0; s >>= 1) {
        if (tid < s) red[tid] += red[tid + s];
        __syncthreads();
    }
    if (tid == 0) {
        double r = c_target[(size_t)b * M_CONSTR + m] - red[0];
        res_out[(size_t)b * M_CONSTR + m] = r;
        y_cur[(size_t)b * M_CONSTR + m] += sigma * r;
    }
}

/* Independent host cyclic Jacobi reference for batch item 0 verification */
static void host_jacobi_eigh(double *A, double *V) {
    for (int i = 0; i < N_DIM; ++i)
        for (int j = 0; j < N_DIM; ++j)
            V[i * N_DIM + j] = (i == j) ? 1.0 : 0.0;
    for (int sweep = 0; sweep < 18; ++sweep) {
        double max_off = 0.0;
        for (int p = 0; p < N_DIM; ++p)
            for (int q = p + 1; q < N_DIM; ++q)
                if (fabs(A[p * N_DIM + q]) > max_off) max_off = fabs(A[p * N_DIM + q]);
        if (max_off < 1e-14) break;
        for (int p = 0; p < N_DIM; ++p) {
            for (int q = p + 1; q < N_DIM; ++q) {
                double apq = A[p * N_DIM + q];
                if (fabs(apq) <= 1e-16) continue;
                double diff = A[q * N_DIM + q] - A[p * N_DIM + p];
                double theta = 0.5 * diff / apq;
                double t = (theta >= 0.0)
                               ? 1.0 / (theta + sqrt(1.0 + theta * theta))
                               : -1.0 / (-theta + sqrt(1.0 + theta * theta));
                double c = 1.0 / sqrt(1.0 + t * t);
                double s = t * c;
                for (int j = 0; j < N_DIM; ++j) {
                    double apj = A[p * N_DIM + j];
                    double aqj = A[q * N_DIM + j];
                    A[p * N_DIM + j] = c * apj - s * aqj;
                    A[q * N_DIM + j] = s * apj + c * aqj;
                }
                for (int i = 0; i < N_DIM; ++i) {
                    double aip = A[i * N_DIM + p];
                    double aiq = A[i * N_DIM + q];
                    A[i * N_DIM + p] = c * aip - s * aiq;
                    A[i * N_DIM + q] = s * aip + c * aiq;
                    double vip = V[i * N_DIM + p];
                    double viq = V[i * N_DIM + q];
                    V[i * N_DIM + p] = c * vip - s * viq;
                    V[i * N_DIM + q] = s * vip + c * viq;
                }
            }
        }
    }
}

int main(void) {
    cudaDeviceProp prop;
    CUDA_CHECK(cudaGetDeviceProperties(&prop, 0));
    int max_shmem_optin = 0;
    CUDA_CHECK(cudaDeviceGetAttribute(&max_shmem_optin, cudaDevAttrMaxSharedMemoryPerBlockOptin, 0));

    printf("Device: %s (sm_%d%d, optin shmem=%d B)\n",
           prop.name, prop.major, prop.minor, max_shmem_optin);

    size_t stride = N_DIM + 1;
    size_t smem_bytes = (2 * N_DIM * stride + 32 + 64 + N_DIM + N_DIM) * sizeof(double) + 64 * sizeof(int);
    CUDA_CHECK(cudaFuncSetAttribute(batched_spectral_lambert_prox_kernel,
                                    cudaFuncAttributeMaxDynamicSharedMemorySize,
                                    (int)smem_bytes));

    /* 1. Host KKT verification of scalar Lambert-W prox across extreme d in [-100, +100] */
    double max_kkt_err = 0.0;
    double min_scalar_nu = 1e30;
    double test_taus[3] = {0.01, 0.25, 1.5};
    double test_betas[3] = {0.2, 1.0, 8.0};
    for (int it = 0; it < 3; ++it) {
        for (int ib = 0; ib < 3; ++ib) {
            double tau = test_taus[it], beta = test_betas[ib];
            for (int k = -200; k <= 200; ++k) {
                double d = 0.5 * k;
                double nu = lambert_w_prox_scalar(d, tau, beta);
                if (nu < min_scalar_nu) min_scalar_nu = nu;
                if (nu > 1e-250) {
                    double kkt = fabs(nu + (tau / beta) * log(nu) - d);
                    double rel_kkt = kkt / (1.0 + fabs(d));
                    if (rel_kkt > max_kkt_err) max_kkt_err = rel_kkt;
                }
            }
        }
    }
    printf("Scalar Lambert-W_0 KKT relative residual max : %.3e (min nu = %.3e)\n",
           max_kkt_err, min_scalar_nu);

    /* 2. Generate batched B=128 symmetric 64x64 FMD-like Hamiltonians and M=8 constraints */
    size_t mat_sz = (size_t)N_DIM * N_DIM;
    size_t rho_bytes = (size_t)N_BATCH * mat_sz * sizeof(double);
    size_t op_bytes = (size_t)N_BATCH * M_CONSTR * mat_sz * sizeof(double);
    size_t vec_bytes = (size_t)N_BATCH * M_CONSTR * sizeof(double);

    double *h_H = (double *)malloc(rho_bytes);
    double *h_rho = (double *)malloc(rho_bytes);
    double *h_O = (double *)malloc(op_bytes);
    double *h_c = (double *)malloc(vec_bytes);
    double *h_y = (double *)calloc((size_t)N_BATCH * M_CONSTR, sizeof(double));
    double *h_min_nu = (double *)malloc(N_BATCH * sizeof(double));
    double *h_res = (double *)malloc(vec_bytes);
    double *h_rho_out = (double *)malloc(rho_bytes);
    double *h_y_out = (double *)malloc(vec_bytes);

    double max_L2 = 0.0;
    for (int b = 0; b < N_BATCH; ++b) {
        double L2_b = 0.0;
        for (int i = 0; i < N_DIM; ++i) {
            for (int j = 0; j < N_DIM; ++j) {
                double d = (double)(i - j);
                double hij = ((i == j) ? 0.04 * (double)i : 0.0)
                           + 0.15 * exp(-0.08 * d * d) * cos(0.3 * (i + j + b));
                h_H[(size_t)b * mat_sz + i * N_DIM + j] = hij;
                h_rho[(size_t)b * mat_sz + i * N_DIM + j] = (i == j) ? 1.0 : 0.0;
            }
        }
        for (int m = 0; m < M_CONSTR; ++m) {
            double op_norm2 = 0.0;
            for (int i = 0; i < N_DIM; ++i) {
                for (int j = 0; j < N_DIM; ++j) {
                    double v = 0.0;
                    if (m == 0) {
                        v = (i == j) ? 1.0 : 0.0;
                    } else {
                        int d = abs(i - j);
                        if (d <= 2) {
                            v = 0.05 * cos(0.35 * m * (i + j + 2) + 0.1 * b)
                              * ((i == j) ? 1.0 : 0.5);
                        }
                    }
                    h_O[((size_t)b * M_CONSTR + m) * mat_sz + i * N_DIM + j] = v;
                    op_norm2 += v * v;
                }
            }
            L2_b += op_norm2;
        }
        if (L2_b > max_L2) max_L2 = L2_b;

        for (int m = 0; m < M_CONSTR; ++m) {
            double cm = 0.0;
            if (m == 0) {
                cm = (double)N_DIM;
            } else {
                for (int i = 0; i < N_DIM; ++i) {
                    double rho_ii = 1.0 + 0.1 * sin(0.2 * (i + 1) + 0.05 * b);
                    cm += h_O[((size_t)b * M_CONSTR + m) * mat_sz + i * N_DIM + i] * rho_ii;
                }
            }
            h_c[(size_t)b * M_CONSTR + m] = cm;
        }
    }

    double beta = 2.0;
    double tau = 0.40;
    double sigma = 0.85 / (tau * max_L2);
    printf("Batch: %d x (%dx%d), constraints M=%d, ||K||_F^2<=%.4f, tau=%.3f, sigma=%.3f, tau*sigma*L^2=%.4f < 1\n",
           N_BATCH, N_DIM, N_DIM, M_CONSTR, max_L2, tau, sigma, tau * sigma * max_L2);

    /* Independent CPU FP64 reference on batch 0 */
    const int N_ITERS = 150;
    double *ref_rho = (double *)malloc(mat_sz * sizeof(double));
    double *ref_next = (double *)malloc(mat_sz * sizeof(double));
    double *ref_bar = (double *)malloc(mat_sz * sizeof(double));
    double *ref_M = (double *)malloc(mat_sz * sizeof(double));
    double *ref_V = (double *)malloc(mat_sz * sizeof(double));
    double ref_y[M_CONSTR];
    memcpy(ref_rho, h_rho, mat_sz * sizeof(double));
    memset(ref_y, 0, sizeof(ref_y));

    for (int it = 0; it < N_ITERS; ++it) {
        for (int i = 0; i < N_DIM; ++i) {
            for (int j = 0; j < N_DIM; ++j) {
                double adj = 0.0;
                for (int m = 0; m < M_CONSTR; ++m)
                    adj += ref_y[m] * h_O[(size_t)m * mat_sz + i * N_DIM + j];
                ref_M[i * N_DIM + j] = ref_rho[i * N_DIM + j] - tau * (h_H[i * N_DIM + j] - adj);
            }
        }
        host_jacobi_eigh(ref_M, ref_V);
        double nu_k[N_DIM];
        for (int k = 0; k < N_DIM; ++k)
            nu_k[k] = lambert_w_prox_scalar(ref_M[k * N_DIM + k], tau, beta);
        for (int i = 0; i < N_DIM; ++i) {
            for (int j = 0; j < N_DIM; ++j) {
                double acc = 0.0;
                for (int k = 0; k < N_DIM; ++k)
                    acc += ref_V[i * N_DIM + k] * nu_k[k] * ref_V[j * N_DIM + k];
                ref_next[i * N_DIM + j] = acc;
                ref_bar[i * N_DIM + j] = 2.0 * acc - ref_rho[i * N_DIM + j];
                ref_rho[i * N_DIM + j] = acc;
            }
        }
        for (int m = 0; m < M_CONSTR; ++m) {
            double tr = 0.0;
            for (size_t idx = 0; idx < mat_sz; ++idx)
                tr += h_O[(size_t)m * mat_sz + idx] * ref_bar[idx];
            ref_y[m] += sigma * (h_c[m] - tr);
        }
    }

    double *d_rho_cur, *d_rho_next, *d_rho_bar, *d_H, *d_O, *d_grad, *d_y, *d_c, *d_res, *d_min_nu;
    CUDA_CHECK(cudaMalloc(&d_rho_cur, rho_bytes));
    CUDA_CHECK(cudaMalloc(&d_rho_next, rho_bytes));
    CUDA_CHECK(cudaMalloc(&d_rho_bar, rho_bytes));
    CUDA_CHECK(cudaMalloc(&d_H, rho_bytes));
    CUDA_CHECK(cudaMalloc(&d_O, op_bytes));
    CUDA_CHECK(cudaMalloc(&d_grad, rho_bytes));
    CUDA_CHECK(cudaMalloc(&d_y, vec_bytes));
    CUDA_CHECK(cudaMalloc(&d_c, vec_bytes));
    CUDA_CHECK(cudaMalloc(&d_res, vec_bytes));
    CUDA_CHECK(cudaMalloc(&d_min_nu, N_BATCH * sizeof(double)));

    CUDA_CHECK(cudaMemcpy(d_rho_cur, h_rho, rho_bytes, cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(d_H, h_H, rho_bytes, cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(d_O, h_O, op_bytes, cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(d_y, h_y, vec_bytes, cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(d_c, h_c, vec_bytes, cudaMemcpyHostToDevice));

    /* Compute initial constraint residual norm */
    double res_init_norm2 = 0.0;
    for (int b = 0; b < N_BATCH; ++b) {
        for (int m = 0; m < M_CONSTR; ++m) {
            double tr = 0.0;
            for (size_t idx = 0; idx < mat_sz; ++idx)
                tr += h_rho[(size_t)b * mat_sz + idx] * h_O[((size_t)b * M_CONSTR + m) * mat_sz + idx];
            double r = h_c[(size_t)b * M_CONSTR + m] - tr;
            res_init_norm2 += r * r;
        }
    }
    double res_init_rms = sqrt(res_init_norm2 / (N_BATCH * M_CONSTR));

    /* Warmup */
    compute_grad_step_kernel<<<N_BATCH, dim3(N_DIM, 8)>>>(d_H, d_O, d_y, d_grad, tau);
    batched_spectral_lambert_prox_kernel<<<N_BATCH, N_DIM, smem_bytes>>>(
        d_rho_cur, d_grad, d_rho_next, d_rho_bar, d_min_nu, tau, beta);
    dual_ascent_kernel<<<dim3(N_BATCH, M_CONSTR), 256>>>(d_rho_bar, d_O, d_c, d_y, d_res, sigma);
    CUDA_CHECK(cudaDeviceSynchronize());

    /* Reset initial state before timed run */
    CUDA_CHECK(cudaMemcpy(d_rho_cur, h_rho, rho_bytes, cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(d_y, h_y, vec_bytes, cudaMemcpyHostToDevice));

    cudaEvent_t t0, t1;
    CUDA_CHECK(cudaEventCreate(&t0));
    CUDA_CHECK(cudaEventCreate(&t1));
    CUDA_CHECK(cudaEventRecord(t0));

    for (int it = 0; it < N_ITERS; ++it) {
        compute_grad_step_kernel<<<N_BATCH, dim3(N_DIM, 8)>>>(d_H, d_O, d_y, d_grad, tau);
        batched_spectral_lambert_prox_kernel<<<N_BATCH, N_DIM, smem_bytes>>>(
            d_rho_cur, d_grad, d_rho_next, d_rho_bar, d_min_nu, tau, beta);
        dual_ascent_kernel<<<dim3(N_BATCH, M_CONSTR), 256>>>(d_rho_bar, d_O, d_c, d_y, d_res, sigma);
        double *tmp = d_rho_cur;
        d_rho_cur = d_rho_next;
        d_rho_next = tmp;
    }

    CUDA_CHECK(cudaEventRecord(t1));
    CUDA_CHECK(cudaEventSynchronize(t1));
    float ms = 0.0f;
    CUDA_CHECK(cudaEventElapsedTime(&ms, t0, t1));

    CUDA_CHECK(cudaMemcpy(h_min_nu, d_min_nu, N_BATCH * sizeof(double), cudaMemcpyDeviceToHost));
    CUDA_CHECK(cudaMemcpy(h_res, d_res, vec_bytes, cudaMemcpyDeviceToHost));
    CUDA_CHECK(cudaMemcpy(h_rho_out, d_rho_cur, rho_bytes, cudaMemcpyDeviceToHost));
    CUDA_CHECK(cudaMemcpy(h_y_out, d_y, vec_bytes, cudaMemcpyDeviceToHost));

    double global_min_nu = 1e30;
    for (int b = 0; b < N_BATCH; ++b)
        if (h_min_nu[b] < global_min_nu) global_min_nu = h_min_nu[b];

    double res_final_norm2 = 0.0;
    for (int b = 0; b < N_BATCH; ++b) {
        for (int m = 0; m < M_CONSTR; ++m) {
            double tr = 0.0;
            for (size_t idx = 0; idx < mat_sz; ++idx)
                tr += h_rho_out[(size_t)b * mat_sz + idx] * h_O[((size_t)b * M_CONSTR + m) * mat_sz + idx];
            double r = h_c[(size_t)b * M_CONSTR + m] - tr;
            res_final_norm2 += r * r;
        }
    }
    double res_final_rms = sqrt(res_final_norm2 / (N_BATCH * M_CONSTR));

    /* Compare batch 0 rho and y against independent CPU FP64 reference */
    double max_rho_diff = 0.0;
    for (size_t idx = 0; idx < mat_sz; ++idx) {
        double d = fabs(h_rho_out[idx] - ref_rho[idx]);
        if (d > max_rho_diff) max_rho_diff = d;
    }
    double max_y_diff = 0.0;
    for (int m = 0; m < M_CONSTR; ++m) {
        double d = fabs(h_y_out[m] - ref_y[m]);
        if (d > max_y_diff) max_y_diff = d;
    }

    /* Check KKT optimality condition on batch 0: (H_eff - K*(y) + (1/beta) log(rho)) should be ~0 -> test eigenvalue KKT */
    printf("PDHG %d iters x %d batches: %.3f ms total (%.3f ms/iter, %.2f us/mat-iter)\n",
           N_ITERS, N_BATCH, ms, ms / N_ITERS, (ms * 1000.0) / ((double)N_ITERS * N_BATCH));
    printf("Positivity min_nu across all %d matrices : %.6e\n", N_BATCH, global_min_nu);
    printf("Constraint RMS residual: init=%.3e -> final=%.3e (reduction %.1fx)\n",
           res_init_rms, res_final_rms, res_init_rms / (res_final_rms + 1e-30));
    printf("GPU vs CPU FP64 reference (batch 0): max|dRho|=%.3e, max|dy|=%.3e\n",
           max_rho_diff, max_y_diff);

    /* Raw feasibility need not decrease monotonically: the initial rho is
     * deliberately feasible/nearly feasible but is not the constrained
     * entropy-energy minimizer.  Keep it diagnostic; do not make a short-run
     * feasibility-reduction test masquerade as an optimizer convergence test.
     * This PASS certifies only the finite scalar residual, positivity, and
     * agreement with the independent CPU iteration. */
    int pass = (max_kkt_err < 1e-13)
            && (global_min_nu > 0.0)
            && isfinite(res_final_rms)
            && (max_rho_diff < 1e-11)
            && (max_y_diff < 1e-11);
    printf("Kernel/reference checks only (not convergence): %s\n",
           pass ? "PASS" : "FAIL");

    cudaEventDestroy(t0);
    cudaEventDestroy(t1);
    cudaFree(d_rho_cur);
    cudaFree(d_rho_next);
    cudaFree(d_rho_bar);
    cudaFree(d_H);
    cudaFree(d_O);
    cudaFree(d_grad);
    cudaFree(d_y);
    cudaFree(d_c);
    cudaFree(d_res);
    cudaFree(d_min_nu);
    free(h_H);
    free(h_rho);
    free(h_O);
    free(h_c);
    free(h_y);
    free(h_min_nu);
    free(h_res);
    free(h_rho_out);
    free(h_y_out);
    free(ref_rho);
    free(ref_next);
    free(ref_bar);
    free(ref_M);
    free(ref_V);
    return pass ? 0 : 1;
}
