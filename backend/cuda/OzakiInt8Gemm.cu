// SPDX-License-Identifier: Apache-2.0
//
// Signed INT8 modular GEMM for the Julia Ozaki/Drazin reference pipeline.
// Inputs and outputs use column-major storage. The caller supplies values in
// [-128, 127]; cuBLAS performs the exact INT32 dot-product accumulation.

#include <cuda_runtime.h>
#include <cublas_v2.h>

#include <cstdint>
#include <limits>
#include <vector>

namespace {

int round_up_four(int value) {
    if (value < 0 || value > std::numeric_limits<int>::max() - 3) return -1;
    return (value + 3) & ~3;
}

struct DeviceBuffer {
    void* ptr = nullptr;
    ~DeviceBuffer() { if (ptr != nullptr) cudaFree(ptr); }
    bool allocate(std::size_t bytes) {
        return bytes == 0 || cudaMalloc(&ptr, bytes) == cudaSuccess;
    }
};

} // namespace

extern "C" {

/*
 * Compute C = A*B for signed INT8 matrices A[m,k], B[k,n], returning INT32
 * C[m,n]. All arrays are compact column-major on entry/exit. The function
 * pads each dimension to a multiple of four before invoking cuBLAS so that
 * the INT8 Tensor Op path receives aligned dimensions and leading strides.
 *
 * Return codes: 0 success; -1 invalid dimensions/overflow bound; -2 no INT8
 * Tensor Core-capable device; -1000-cudaError on CUDA failure;
 * -2000-cublasStatus on cuBLAS failure.
 */
int ozaki_int8_gemm_tensor_op(int m, int n, int k,
                              const int8_t* A, const int8_t* B,
                              int32_t* C) {
  try {
    if (m < 0 || n < 0 || k < 0) return -1;
    // For signed residues |a_i b_i| <= 128^2. This strict bound keeps every
    // partial sum inside signed INT32, including the final accumulation.
    if (k >= (1 << 17)) return -1;
    if (m == 0 || n == 0 || k == 0) {
        if (m != 0 && n != 0 && C == nullptr) return -1;
        for (int64_t i = 0; i < static_cast<int64_t>(m) * n; ++i) C[i] = 0;
        return 0;
    }
    if (A == nullptr || B == nullptr || C == nullptr) return -1;

    const int mp = round_up_four(m);
    const int np = round_up_four(n);
    const int kp = round_up_four(k);
    if (mp < 0 || np < 0 || kp < 0) return -1;
    const std::size_t max_size = std::numeric_limits<std::size_t>::max();
    if (static_cast<std::size_t>(mp) > max_size / static_cast<std::size_t>(kp) ||
        static_cast<std::size_t>(kp) > max_size / static_cast<std::size_t>(np) ||
        static_cast<std::size_t>(mp) > max_size / static_cast<std::size_t>(np))
        return -1;
    const std::size_t a_count = static_cast<std::size_t>(mp) * kp;
    const std::size_t b_count = static_cast<std::size_t>(kp) * np;
    const std::size_t c_count = static_cast<std::size_t>(mp) * np;
    if (a_count > std::numeric_limits<std::size_t>::max() / sizeof(int8_t) ||
        b_count > std::numeric_limits<std::size_t>::max() / sizeof(int8_t) ||
        c_count > std::numeric_limits<std::size_t>::max() / sizeof(int32_t))
        return -1;

    int device = 0;
    cudaError_t ce = cudaGetDevice(&device);
    if (ce != cudaSuccess) return -1000 - static_cast<int>(ce);
    cudaDeviceProp properties{};
    ce = cudaGetDeviceProperties(&properties, device);
    if (ce != cudaSuccess) return -1000 - static_cast<int>(ce);
    if (properties.major < 8) return -2;

    std::vector<int8_t> Ap(a_count, 0), Bp(b_count, 0);
    for (int j = 0; j < k; ++j)
        for (int i = 0; i < m; ++i)
            Ap[static_cast<std::size_t>(j) * mp + i] =
                A[static_cast<std::size_t>(j) * m + i];
    for (int j = 0; j < n; ++j)
        for (int i = 0; i < k; ++i)
            Bp[static_cast<std::size_t>(j) * kp + i] =
                B[static_cast<std::size_t>(j) * k + i];

    DeviceBuffer dA, dB, dC;
    if (!dA.allocate(a_count * sizeof(int8_t)) ||
        !dB.allocate(b_count * sizeof(int8_t)) ||
        !dC.allocate(c_count * sizeof(int32_t)))
        return -1000 - static_cast<int>(cudaGetLastError());
    ce = cudaMemcpy(dA.ptr, Ap.data(), a_count * sizeof(int8_t), cudaMemcpyHostToDevice);
    if (ce != cudaSuccess) return -1000 - static_cast<int>(ce);
    ce = cudaMemcpy(dB.ptr, Bp.data(), b_count * sizeof(int8_t), cudaMemcpyHostToDevice);
    if (ce != cudaSuccess) return -1000 - static_cast<int>(ce);

    cublasHandle_t handle = nullptr;
    cublasStatus_t bs = cublasCreate(&handle);
    if (bs != CUBLAS_STATUS_SUCCESS) return -2000 - static_cast<int>(bs);
    const int32_t alpha = 1;
    const int32_t beta = 0;
    bs = cublasGemmEx(handle,
                      CUBLAS_OP_N, CUBLAS_OP_N,
                      mp, np, kp,
                      &alpha,
                      dA.ptr, CUDA_R_8I, mp,
                      dB.ptr, CUDA_R_8I, kp,
                      &beta,
                      dC.ptr, CUDA_R_32I, mp,
                      CUBLAS_COMPUTE_32I,
                      CUBLAS_GEMM_DEFAULT_TENSOR_OP);
    if (bs != CUBLAS_STATUS_SUCCESS) {
        cublasDestroy(handle);
        return -2000 - static_cast<int>(bs);
    }
    ce = cudaDeviceSynchronize();
    if (ce != cudaSuccess) {
        cublasDestroy(handle);
        return -1000 - static_cast<int>(ce);
    }
    std::vector<int32_t> Cp(c_count);
    ce = cudaMemcpy(Cp.data(), dC.ptr, c_count * sizeof(int32_t), cudaMemcpyDeviceToHost);
    cublasDestroy(handle);
    if (ce != cudaSuccess) return -1000 - static_cast<int>(ce);
    for (int j = 0; j < n; ++j)
        for (int i = 0; i < m; ++i)
            C[static_cast<std::size_t>(j) * m + i] =
                Cp[static_cast<std::size_t>(j) * mp + i];
    return 0;
  } catch (...) {
    // No C++ exception may cross the C ABI into Julia or Lean.
    return -3;
  }
}

} // extern "C"
