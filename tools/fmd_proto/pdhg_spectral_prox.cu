/*
 * Batched spectral proximal kernel for the Frobenius-proximal entropy step
 *
 * Given M = rho_k - tau G with symmetric eigendecomposition U diag(d) U^T,
 * compute the unique positive eigenvalues nu satisfying
 *
 *     nu + (tau/beta) (1 + log nu) = d,
 *
 * then reconstruct rho_{k+1} = U diag(nu) U^T.  The scalar solve is done in
 * x = log(nu), by fixed-iteration bisection.  This avoids overflow in the
 * explicit Lambert-W argument.  The eigendecomposition is an input contract:
 * call a symmetric eigensolver on M before these kernels.  This file does not
 * claim a fused eigensolver or a benchmarked FMD/GEMM implementation.
 *
 * Input d must be finite, tau,beta > 0, and d/(tau/beta) >= -700 so the
 * positive answer is representable in FP64.  U is row-major per batch, with
 * eigenvectors in columns: U[b,i,k] = U_{ik}.
 */
#include <cuda_runtime.h>
#include <cmath>
#include <cstdio>
#include <cstdlib>

#define CUDA_CHECK(call) do { \
  cudaError_t e = (call); \
  if (e != cudaSuccess) { \
    std::fprintf(stderr, "%s:%d: %s\n", __FILE__, __LINE__, cudaGetErrorString(e)); \
    std::exit(1); \
  } \
} while (0)

namespace fmd_pdhg {

__device__ __forceinline__ double prox_log_eigenvalue(double d, double a) {
  // Solve exp(x) + a(1+x) = d.  For d/a >= -700, the root exceeds -702.
  double lo = fmin(-700.0, d / a - 2.0);
  double hi = fmax(1.0, log(fabs(d) + a + 1.0) + 2.0);
  for (int it = 0; it < 96; ++it) {
    const double mid = lo + (hi - lo) * 0.5;
    const double e = exp(mid);
    const double f = e + a * (1.0 + mid) - d;
    if (f < 0.0) lo = mid;
    else hi = mid;
  }
  return exp(lo + (hi - lo) * 0.5);
}

// One thread per eigenvalue.  `d` may be a packed [batch][n] array.
__global__ void entropy_prox_eigenvalues(const double* __restrict__ d,
                                         double* __restrict__ nu,
                                         int count, double tau, double beta) {
  const int i = blockIdx.x * blockDim.x + threadIdx.x;
  if (i < count) nu[i] = prox_log_eigenvalue(d[i], tau / beta);
}

// One thread per output entry; suitable as a correctness/reference kernel.
// A tuned implementation can replace this reconstruction without changing
// the scalar proximal map above.
__global__ void reconstruct_symmetric_batch(const double* __restrict__ U,
                                             const double* __restrict__ nu,
                                             double* __restrict__ rho,
                                             int batch, int n) {
  const size_t total = (size_t)batch * n * n;
  const size_t q = (size_t)blockIdx.x * blockDim.x + threadIdx.x;
  if (q >= total) return;
  const int j = (int)(q % n);
  const int i = (int)((q / n) % n);
  const int b = (int)(q / ((size_t)n * n));
  const size_t matrixBase = (size_t)b * n * n;
  double sum = 0.0;
  for (int k = 0; k < n; ++k)
    sum = fma(U[matrixBase + (size_t)i * n + k] * nu[(size_t)b * n + k],
              U[matrixBase + (size_t)j * n + k], sum);
  rho[q] = sum;
}

// Safe launcher for already-computed symmetric eigensystems.  Returns scratch
// eigenvalues in `nu`; caller owns all buffers and stream lifetime.
void launch_entropy_prox(const double* d, const double* U, double* nu,
                         double* rho, int batch, int n,
                         double tau, double beta, cudaStream_t stream = 0) {
  if (batch <= 0 || n <= 0 || !(tau > 0.0) || !(beta > 0.0)) {
    std::fprintf(stderr, "invalid PDHG dimensions or step sizes\n");
    std::abort();
  }
  const int count = batch * n;
  entropy_prox_eigenvalues<<<(count + 127) / 128, 128, 0, stream>>>(
      d, nu, count, tau, beta);
  reconstruct_symmetric_batch<<<((size_t)batch*n*n + 127) / 128, 128, 0, stream>>>(
      U, nu, rho, batch, n);
}

} // namespace fmd_pdhg

#ifdef FMD_PDHG_SELF_TEST
int main() {
  constexpr int n = 3, batch = 1;
  const double tau = 1.0, beta = 1.0;
  const double hD[n] = {-2.0, 0.0, 3.0};
  const double hU[n*n] = {1,0,0, 0,1,0, 0,0,1};
  double *d, *U, *nu, *rho;
  CUDA_CHECK(cudaMalloc(&d, sizeof(hD)));
  CUDA_CHECK(cudaMalloc(&U, sizeof(hU)));
  CUDA_CHECK(cudaMalloc(&nu, sizeof(hD)));
  CUDA_CHECK(cudaMalloc(&rho, sizeof(hU)));
  CUDA_CHECK(cudaMemcpy(d, hD, sizeof(hD), cudaMemcpyHostToDevice));
  CUDA_CHECK(cudaMemcpy(U, hU, sizeof(hU), cudaMemcpyHostToDevice));
  fmd_pdhg::launch_entropy_prox(d, U, nu, rho, batch, n, tau, beta);
  CUDA_CHECK(cudaDeviceSynchronize());
  double hNu[n], hRho[n*n];
  CUDA_CHECK(cudaMemcpy(hNu, nu, sizeof(hNu), cudaMemcpyDeviceToHost));
  CUDA_CHECK(cudaMemcpy(hRho, rho, sizeof(hRho), cudaMemcpyDeviceToHost));
  for (int i = 0; i < n; ++i) {
    const double residual = hNu[i] + (tau/beta) * (1.0 + std::log(hNu[i])) - hD[i];
    if (!(hNu[i] > 0.0) || std::abs(residual) > 2e-13 ||
        std::abs(hRho[i*n+i] - hNu[i]) > 2e-13) {
      std::fprintf(stderr, "self-test failed at %d: nu=%.17g residual=%.3g\n", i, hNu[i], residual);
      return 1;
    }
    for (int j = 0; j < n; ++j)
      if (i != j && std::abs(hRho[i*n+j]) > 2e-13) return 2;
  }
  CUDA_CHECK(cudaFree(d)); CUDA_CHECK(cudaFree(U));
  CUDA_CHECK(cudaFree(nu)); CUDA_CHECK(cudaFree(rho));
  std::puts("spectral entropy-prox smoke test passed");
  return 0;
}
#endif
