# DGX Spark, residue matrix products, and the current CUDA backend

Source review: 2026-12-03, repository base
`e2aa23c786c63c8992e8936346ed5f7782e4e164`.

## Decision

The repository's existing CUDA workload is a custom lift/projection pipeline
around a complex FP64 cuBLAS multiplication with `M = 4`, `K = 4`, and `N` equal
to the pixel count. It is not the balanced, large-inner-dimension GEMM for which
the proposed 16-modulus throughput estimate was calculated. Correct its layout
contract before using it as a numerical or performance baseline.

Ozaki II is a useful candidate for sufficiently large dense integer/fixed-point
matrix products. The native Lean contribution in this change concerns exact
integer products, centered reconstruction, and accumulation bounds. Hardware
performance, floating-point conversion, and GPU execution require separate
evidence.

## Claim inventory

| Intake claim | Source-grounded disposition |
|---|---|
| GB10 has compute capability 12.1 | Confirmed by NVIDIA's device list [1]. |
| Native FP64 is about 0.46 TFLOPS | A clock-derived peak is consistent with the official 64:1 FP32/FP64 ratio and the GB10 whitepaper. Using 6144 FP32 lanes, two operations per FMA, and 2.4 GHz gives 0.4608 TFLOPS. This is not a sustained benchmark [2,3]. |
| INT8/FP8/FP6 each deliver 237.7 TOp/s and FP4 delivers 475.4 TOp/s | These exact dense rates are assumptions in the intake, not a complete official GB10 instruction/accumulator-specific table established by this review. NVIDIA's advertised 1 PFLOP is sparse FP4 [3,4]. |
| 16 INT8 / 30 FP8 or FP6 / 59 FP4 GEMMs at K = 16384 | Supported for the constructions and numerical conditions of Mazumder et al. [5]. Their benchmark GPUs are B200, B300 and RTX PRO 6000, not GB10. |
| The 59-GEMM FP4 construction has 19 moduli | Not established by the reviewed configuration text. The older base-13 construction explicitly has 19 moduli and 75 GEMMs [5,6]. |
| 14.8 TFLOPS and approximately 32x acceleration on Spark | Conditional compute-only arithmetic using the assumed INT8 peak and 16 calls. It excludes conversion, reduction, reconstruction, memory traffic, kernel efficiency and precision adaptation. No Spark end-to-end benchmark was run. |
| INT32 accumulation is exact | Requires an intermediate no-overflow bound. PTX specifies wrapping or saturation on overflow [7]. |
| FP8/FP4 MMA has FP32 accumulation | Warp MMA specifies at least single precision accumulation; ordering, rounding and subnormal treatment are not fully specified. Instruction semantics and accumulator type must accompany a throughput comparison [7]. |
| CUDA 13.4.2 introduces the newer cuBLAS Ozaki-II path | Supported. Toolkit and library versions must be distinguished: the Toolkit 13.4.2 component table lists cuBLAS 13.8.0.4 [8,9]. |
| cublasSetEmulationStrategy alone enables Ozaki II | Incomplete. Enable fixed-point emulation separately. Strategy selects when enabled emulation is used; the library chooses its algorithm and precision [9,10]. |
| All residue intermediates remain in L2 | Not established. NVIDIA documents workspace-saving tiling. GB10 has 24 MiB L2; two full 4096-square INT8 operand planes alone occupy 32 MiB [3,9]. |
| GB10 CPU reaches 6.5 TOPS | A primary paper reports this for its exact INT8 GEMM kernel. It is not 6.5 TFLOPS of complete FP64 emulation, and tested one-ulp errors are not a universal correct-rounding theorem [11]. |

For the intake's assumed peaks, the arithmetic-only quotients are
`237.7 / 16 = 14.85625`, `237.7 / 30 = 7.92333...`, and
`475.4 / 59 = 8.05763...`. These are model outputs, not measurements.

## Actual repository workload

`backend/cuda/CMakeLists.txt` selects `backend/cuda/src/tensor_core_isp.cu`.
The similarly named `backend/cuda/tensor_core_isp.cu` is a near-duplicate outside
that target's source list. The active source constructs

\[
D(t)=\operatorname{diag}(c+s,c-s,c-s,c+s),\quad
c=\cosh(t/2),\quad s=\sinh(t/2),
\]

and calls `cublasZgemm` with dimensions `(4, N, 4)` and leading dimensions 4.
Its lift and projection are custom CUDA kernels. All populated components in
this path are real despite the complex storage.

The intended exact-real operation simplifies to

\[
p\longmapsto\operatorname{sigmoid}\!\left(
e^{-t/2}\operatorname{logit}(\operatorname{clamp}(p))\right).
\]

This observation motivates a fused real implementation to benchmark later. It
does not assert bitwise equality between floating-point evaluation orders, or
identify this finite transformation with general Tomita--Takesaki modular flow.

### Reproduced layout counterexample

The lift writes `component * N + pixel`; the projection reads `2 * N + pixel`.
The GEMM declares column-major `4 x N` storage and expects
`component + 4 * pixel`. These contracts disagree.

With `N = 4`, identical input logits equal to 1, and diagonal coefficients
`(2, 1/2, 1/2, 2)`, a host simulation of the source's exact index arithmetic
produces pre-sigmoid filtered energies `(2, 1/2, 1/2, 2)`. The intended
pre-sigmoid result is `(1/2, 1/2, 1/2, 1/2)`. This is a source-level counterexample; no GPU execution
was needed or claimed. A repair can make the lift/projection use interleaved
column-major indexing, or change the matrix orientation and GEMM consistently.

Other observed details:

- CMake hardcodes architectures 80 and 90 and enables `-use_fast_math`.
- The code uses `CUBLAS_TENSOR_OP_MATH`, with no fixed-point emulation opt-in.
- It performs explicit CPU copies, H2D and D2H copies, and synchronization.
  Comments about zero-copy or zero overhead exceed the implementation.
- `InfoGeometry.Hardware.TensorCoreFlow` exposes opaque FFI declarations. It
  contains no execution-refinement or numerical-error theorem.
- No CUDA toolkit or GPU device tools were available in the review environment;
  CUDA compilation and hardware performance remain untested here.

## Native mathematical contract

Carrier: rectangular native `Matrix` values over `Int`, with native `ZMod P`
coefficient reduction and `ZMod.valMinAbs` centered representatives. Products
retain their original order.

For `A : Matrix M K Int`, `B : Matrix K N Int`, and nonnegative magnitude bounds
`a` and `b`, the central statements are

\[
\pi_P(AB)=\pi_P(A)\pi_P(B),\qquad
|(AB)_{ij}|\le |K|ab.
\]

For every finite subset `s` of a dot product's indices, the stronger local bound
is `|sum (a_k * b_k)| <= s.card * a * b`. Consequently every such partial sum
is inside the signed INT32 interval when the right-hand side is at most
`2^31 - 1`. In the intake's centered-residue example,

\[
16384\cdot119^2=232013824<2147483647.
\]

If `2 * |K| * a * b < P`, centered decoding of the product modulo `P` recovers
the exact integer product. `crt_decode_residue_products` also constructs the
reconstruction from separate pairwise-coprime channels using the actual inverse
of Mathlib's `ZMod.prodEquivPi`. Its centered output equals the original ordered
integer matrix product. The equivalence is noncomputable Mathlib infrastructure;
this is not an optimized executable Garner/CRT routine.

Existing owners inspected before adding this result:

- `Omega.Conclusion.MomentFiniteGoodPrimesCrtReconstruction`: bounded signed
  scalar uniqueness given divisibility of a difference.
- `InfoGeometry.Canonical.FiniteHeisenbergCRT`: finite cocycle-group CRT, not
  an integer matrix decoder.
- `InfoGeometry.OperatorAlgebra.PeirceSpine.RingHomTransport`: preservation of
  commutators, anticommutators and ordered Peirce expressions by ring maps.
- `InfoGeometry.SuperGrassmannian.FiniteFreeCoefficientChange`: coefficient
  change and naturality for finite free modules.
- `InfoGeometry.Clifford.Cl55IntegerRealMatrixBridge`: integer-to-real matrix
  transport in its specified finite dimension.

Native Mathlib's coefficient-map and centered-representative APIs own the
algebraic construction. Commutative residue coefficients do not make matrices
commute. The integral Clifford order also must not be identified with the full
integer matrix ring: `InfoGeometry.Algebra.IntegralChiralCliffordOrder` proves
the relevant parity obstruction.

### Explicit boundaries

Exact multiplication of integer mantissas does not recover information lost in
shared-exponent truncation. For original real matrices with
`A = A_q + E_A`, `B = B_q + E_B`,

\[
AB-A_qB_q=A_qE_B+E_AB_q+E_AE_B.
\]

Those conversion errors, final binary64 rounding, exceptional values, actual
PTX execution, memory layouts and measured throughput are further obligations.
They are not assumptions hidden inside the integer theorem.

## Practical evaluation route

For a separate dense-GEMM experiment, enable fixed-point emulation using the
documented math mode and retain dynamic mantissa control. The documented
strategy is then a policy choice, for example:

```cpp
cublasSetMathMode(handle, CUBLAS_FP64_EMULATED_FIXEDPOINT_MATH);
cublasSetEmulationStrategy(handle, CUBLAS_EMULATION_STRATEGY_PERFORMANT);
```

Production code must check both return statuses. Equivalent environment
controls are `CUBLAS_EMULATE_DOUBLE_PRECISION=1` and
`CUBLAS_EMULATION_STRATEGY=performant`. This is an API recipe, not a benchmark
executed in this change. Log device identity, Toolkit and library versions,
matrix dimensions, dynamic range, effective precision, workspace, conversion
and reconstruction time, and end-to-end error. Compare the actual `(4,N,4)`
workload separately from balanced large GEMMs.

## Primary sources

1. [NVIDIA CUDA compute capabilities](https://developer.nvidia.com/cuda/gpus).
2. [CUDA Programming Guide: compute capabilities](https://docs.nvidia.com/cuda/cuda-programming-guide/05-appendices/compute-capabilities.html).
3. [NVIDIA GB10 Superchip White Paper, April 2026](https://www.nvidia.com/content/dam/en-zz/Solutions/dgx-spark/nvidia-gb10-superchip-whitepaper.pdf).
4. [DGX Spark hardware overview](https://docs.nvidia.com/dgx/dgx-spark/hardware.html).
5. [Mazumder, Calotoiu and Hoefler, arXiv:2609.37693v1](https://arxiv.org/html/2609.37693v1).
6. [DGEMM with Ozaki Scheme I/II on FP4 Tensor Cores, arXiv:2608.06812](https://arxiv.org/abs/2608.06812).
7. [NVIDIA PTX ISA, matrix multiply-accumulate instructions](https://docs.nvidia.com/cuda/parallel-thread-execution/index.html#warp-level-matrix-instructions-mma).
8. [CUDA Toolkit 13.4.2 component versions](https://docs.nvidia.com/cuda/archive/13.4.2/cuda-toolkit-release-notes/index.html).
9. [NVIDIA: faster scientific simulations with new FP64 algorithms in cuBLAS](https://developer.nvidia.com/blog/faster-scientific-simulations-with-new-fp64-algorithms-in-nvidia-cublas/).
10. [cuBLAS floating-point emulation documentation](https://docs.nvidia.com/cuda/cublas/index.html#floating-point-emulation).
11. [Kouya, Ozaki Scheme II Is Fast on CPUs Too, arXiv:2609.27831](https://arxiv.org/abs/2609.27831).
12. [RIKEN-RCCS/GEMMul8 source and documentation](https://github.com/RIKEN-RCCS/GEMMul8).

The original intake is retained in `docs/intake/20261203-dgx-spark-ozaki.md`.
The seven native theorems compiled with warnings treated as errors under the
repository's pinned Lean 4.34.1 and Mathlib revision. All ten owned declarations
(including three generated declarations) passed the transitive axiom audit.
The [verification record](../verification/residue-matrix-exactness/README.md)
contains the exact command, source hashes, declaration audit, independent
semantic review, and remaining root-build and GPU-execution limitations.
