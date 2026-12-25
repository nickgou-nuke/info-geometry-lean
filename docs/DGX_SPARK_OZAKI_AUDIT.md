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

Exact multiplication of integer mantissas does not by itself bound the error
introduced before the integer GEMM. The Lean owner
`Canonical.OzakiBinary64DyadicBridge` now defines floor quantization
`q_p(x) = floor(2^p x) / 2^p` and proves
`0 ≤ x - q_p(x) < 2^-p`. It also proves the finite dot-product estimate

\[
\left|\sum_{i<K} a_i b_i-\sum_{i<K}q_p(a_i)q_p(b_i)\right|
\le K\bigl(\delta B+(A+\delta)\delta\bigr),
\quad \delta=2^{-p},\quad |a_i|\le A,\ |b_i|\le B.
\]

This adds a proved error contract for the specified uniform floor quantizer;
it does not assert that cuBLAS uses this exact quantizer or fixed scale. The
Julia `ozaki_fixedpoint_gemm` reference converts each finite binary floating
input to its exact rational value, applies the same integer-floor quantizer,
performs the existing checked CRT product, and returns the exact rational
represented product and the bound. Its tests check the bound against exact
rational products. These are CPU reference calculations, not cuBLAS or Tensor
Core launches.

For any different fixed-point conversion, write the inputs as
`A = A_q + E_A`, `B = B_q + E_B`; then

\[
AB-A_qB_q=A_qE_B+E_AB_q+E_AE_B.
\]

The particular conversion-error bound, final binary64 rounding, exceptional
values, actual PTX execution, memory layouts and measured throughput remain
separate obligations. They are not assumptions hidden inside either integer
theorem. NVIDIA describes automatic dynamic precision and native-FP64 fallback
when a requested mantissa budget is exceeded in its [cuBLAS algorithm
overview](https://developer.nvidia.com/blog/faster-scientific-simulations-with-new-fp64-algorithms-in-nvidia-cublas/).

## Two-product modular complex multiplication

The NVIDIA cuBLAS update describes two distinct algorithmic ingredients:
Ozaki-II uses CRT to multiply quantized integer operands, while the 2M method
reduces a complex product to two real products when the modulus admits a square
root of `-1`. The 2M source contract is an odd modulus `m`, an element `s` with
`s² = -1 (mod m)`, and the inverse of `2 (mod m)`. With
`A± = Ar ± s Ai` and `B± = Br ± s Bi`, the two modular products reconstruct

\[
\operatorname{Re}(AB)=2^{-1}(A_+B_+ + A_-B_-),\qquad
\operatorname{Im}(AB)=2^{-1}s(A_-B_- - A_+B_+).
\]

The Lean theorem `twoM_matrix_product_reconstruct` proves this identity for
rectangular matrices over a commutative ring, conditional on the stated square
root and half-inverse equations. It keeps matrix multiplication order intact.
It does not prove that every modulus admits such an `s`, or that `2` is
invertible in a particular coefficient ring. The Julia routine
`ozaki_crt_gemm_2m` takes the per-modulus roots explicitly, checks these
conditions, performs BigInt modular products, and separately CRT-decodes the
real and imaginary entries under centered bounds. Its tests use moduli 5, 13,
and 17. `ozaki_cline_drazin_lift_2m` feeds this multiplication into finite
Newton--Schulz/Cline iteration, including its matrix powers and outer products.
These are reference calculations, not cuBLAS or Tensor Core launches.

The Lean composition is explicit as well. `OzakiTwoMCRTProduct` reduces
integer matrix entries into each `ZMod m`, proves the two channel products
congruent to the real and imaginary coordinates of the Gaussian-integer matrix
product, and applies the existing Garner theorem independently to recover each
coordinate under its centered bound. `OzakiTwoMComplexDrazin` feeds that
Gaussian-integer GEMM into the finite Newton--Schulz iteration and Cline lift.
Its hypotheses include valid roots of `-1`, inverses of two, pairwise-coprime
positive moduli, and componentwise range certificates for every visited product
in the finite orbit. It composes exact finite arithmetic; it does not establish
that those certificates hold automatically for arbitrary inputs, nor does it
prove a floating-point or device refinement.

The finite CRT route now has a separate exact refinement theorem to the native
Cline--Schulz lift, under the per-product range premises. The companion residual
theorem applies to arbitrary seeds and identifies its exact finite error as a
Drazin sandwich of the Newton--Schulz residual power. The equality-to-Drazin
theorem additionally assumes a reflexive/inner seed for the selected power;
the existing Newton--Schulz owner proves such a seed is fixed at every finite
iterate. Neither theorem establishes convergence from an approximate seed,
automatic satisfaction of the range premises, or a device implementation.
The Julia BigInt reference now evaluates the same finite residual through 2M
CRT and tests a zero seed against the nonzero Drazin inverse at steps 0, 1,
and 4; it checks the exact error remains `-1`, rather than treating iteration
count as a convergence guarantee.

The integer identity is also separate from the floating-point error analysis:
the cuBLAS post combines 2M with Ozaki-II after input scaling and quantization,
and describes automatic dynamic precision plus native-FP64 fallback when a
mantissa budget is exceeded. Neither those library policies, binary64
correct-rounding claims, nor vendor performance results follow from the Lean
matrix identity or the Julia BigInt test. See NVIDIA's [cuBLAS algorithm
overview](https://developer.nvidia.com/blog/faster-scientific-simulations-with-new-fp64-algorithms-in-nvidia-cublas/)
and Caday's [2M multiplication paper](https://arxiv.org/html/2609.05419v2).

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

## Later workbench GPU execution (2026-12-23)

The separate `ge64-model` CUDA test lane was subsequently run with
`julia --project=dmrg_env test/gpu/run_gpu_tests.jl` from that checkout. The
runner reported `NVIDIA GB10` and completed with 5,117 passed, zero failed,
zero errors, zero broken, and zero skipped. Its in-process suite included the
128-by-128 index-2 Drazin iteration through `backend=:gpu_ozaki2`, followed by
five further hyperpower updates checking radical invariance. The algebraic
stress subprocess also reported a relative error of `4.39e-16` for a 512-cubed
Ozaki GEMM and `4.98e-16` for its 256-square complex GPU-dispatch comparison.
These are observed results for the test inputs, not general error bounds or
throughput claims.

This run used the custom `ge64-model` Ozaki library and its CUDA extension, not
NVIDIA's cuBLAS 13.4.2 automatic 2M/Ozaki-II implementation described above.
The test source was modified in the dirty workbench checkout at revision
`0c4e83b85cd160140babdd8ab2e9c13a959c8168`. The checked-in source calls the
native Ozaki C API with CUDA device pointers, but its referenced kernel header
is absent; no device trace or disassembly was captured to verify the emitted
Tensor Core instruction or operand format. The iterative solver transfers
matrices between host and device for individual products rather than keeping
the full iteration resident on the device.

This execution validates the workbench's tested finite floating-point path on
the observed GB10 setup. It does not refine the Gaussian-integer 2M/CRT Lean
theorems to that FFI, prove input quantization and rounding behavior, or show
that the separately tested Gaussian-integer reference is the algorithm used by
the GPU solver. The earlier “no GPU execution” note above describes the
2026-12-03 source-review snapshot; this later run supersedes that runtime status
for the `ge64-model` test lane only.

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
13. [Caday, The 2M Multiplication Algorithm for Complex Matrices, arXiv:2609.05419v2](https://arxiv.org/html/2609.05419v2).

The original intake is retained in `docs/intake/20261203-dgx-spark-ozaki.md`.
The seven native theorems compiled with warnings treated as errors under the
repository's pinned Lean 4.34.1 and Mathlib revision. All ten owned declarations
(including three generated declarations) passed the transitive axiom audit.
The [verification record](../verification/residue-matrix-exactness/README.md)
contains the exact command, source hashes, declaration audit, independent
semantic review, and remaining root-build and GPU-execution limitations.
