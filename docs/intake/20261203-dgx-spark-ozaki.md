# Original DGX Spark / Ozaki-II intake

Provided by the user on 2026-12-03. The following text is preserved as the input
claim set, not as verified repository documentation. Its claims are reviewed in
`docs/DGX_SPARK_OZAKI_AUDIT.md`.

---

On the **NVIDIA DGX Spark** (powered by the **GB10 Grace Blackwell Superchip**, compute capability `sm_121`), native GPU FP64 is heavily throttled to **~0.46 TFLOPS** (a 1:64 ratio against FP32), making **Ozaki Scheme II residue rings on its 5th-generation Tensor Cores the primary way to get high-throughput double-precision math on the GPU**. [[1](https://www.techpowerup.com/gpu-specs/gb10.c4342), [2](https://www.techpowerup.com/gpu-specs/pny-dgx-spark.b13053)]

**1. GB10 Hardware Rates & Ring Selection**

Because the GB10 GPU is built on client/workstation Blackwell silicon (`sm_121`) rather than data-center B200/B300 silicon (`sm_100`/`sm_103`), its Tensor Core rates determine which algebraic ring gives the highest FP64 throughput: [[1](https://docs.nvidia.com/dgx/dgx-spark/hardware.html), [2](https://www.techpowerup.com/gpu-specs/pny-dgx-spark.b13053)]

| **Precision Format** | **GB10 Dense Peak Rate** | **Optimal Ozaki II Ring / Scheme (K = 2¹⁴)** | **Effective Emulated FP64 Ceiling (Compute-Bound)** |
| --- | --- | --- | --- |
| **Native FP64** | **0.464 TFLOPS** (vector) | Direct IEEE-754 FP64 | ~0.43 TFLOPS |
| **INT8** | **237.7 TOPS** | **16 coprime moduli** (\(\prod_{i=1}^{16}\mathbb Z/m_i\mathbb Z\), \(m_i\le239\)), 1 GEMM/modulus | **~14.8 TFLOPS** (237.7 / 16) |
| **FP8 (`E4M3`)** | **237.7 TFLOPS** | **20 coprime moduli** (15 one-limb + 5 two-limb Toom), **30 GEMMs** | **~7.9 TFLOPS** (237.7 / 30) |
| **FP6 (`E2M3`)** | **237.7 TFLOPS** | Same 20-modulus configuration as E4M3, **30 GEMMs** | **~7.9 TFLOPS** (237.7 / 30) |
| **FP4 (`E2M1`)** | **475.4 TFLOPS** (dense) | **19 coprime moduli** (mixed 1- & 2-limb Toom), **59 GEMMs** | **~8.0 TFLOPS** (475.4 / 59) |

- **Why INT8 wins on GB10:** Unlike the data-center **B300** (which throttles INT8 to 167 TOPS, forcing users onto FP4's 59-GEMM scheme), the GB10 keeps **INT8 at full 237.7 TOPS**—matching FP8/FP6 and half of dense FP4. Because INT8 needs only **16 GEMMs** (vs. 30 for FP8 and 59 for FP4) and uses exact `INT32` accumulation (Λ = 2³¹-1), the 16-modulus INT8 residue ring delivers nearly **2× higher effective FP64 throughput** than FP4 or FP8 on DGX Spark. [[1](https://www.techpowerup.com/gpu-specs/pny-dgx-spark.b13053)]
- **Instruction set note (`sm_121`):** Like the RTX PRO 6000 (`sm_120`), GB10 uses warp-level `mma` instructions rather than `tcgen05.mma`, where NVIDIA's PTX ISA guarantees full single-precision (`FP32`) accumulation for low-precision float formats (`E4M3`/`E2M1`) and exact `INT32` accumulation for `INT8`.

**2. The Memory Bandwidth Bottleneck on DGX Spark**

While Tensor Core math via Ozaki II boosts peak compute from **0.46 TFLOPS to ~14.8 TFLOPS (~32×)**, DGX Spark uses **128 GB LPDDR5X unified memory at 273 GB/s** rather than HBM3e: [[1](https://docs.nvidia.com/dgx/dgx-spark/hardware.html), [2](https://www.techpowerup.com/gpu-specs/pny-dgx-spark.b13053)]

- **Arithmetic intensity threshold:** To stay compute-bound on Ozaki II INT8 (16 GEMMs + modular reduction/CRT reconstruction), matrix dimensions need to be large (typically M, N, K ≥ 4096).
- **Workspace management:** Materializing all 16 residue matrices at once increases memory traffic over the 273 GB/s LPDDR5X bus; using tiled/streamed residue generation (as implemented in **cuBLAS 13.4.2+** via `cublasSetEmulationStrategy` or open-source **GEMMul8**) keeps intermediate residue planes inside L2 cache (24 MB on GB10). [[1](https://developer.nvidia.com/blog/faster-scientific-simulations-with-new-fp64-algorithms-in-nvidia-cublas/), [2](https://docs.nvidia.com/dgx/dgx-spark/hardware.html), [3](https://www.techpowerup.com/gpu-specs/gb10.c4342)]
- **CPU fallback option:** GB10 also pairs the GPU with a **20-core Arm CPU (10 Cortex-X925 + 10 Cortex-A725)** supporting **Arm SVE2 `i8mm` (`SMMLA`)**, which benchmarks show can sustain ~6.5 TOPS of INT8 Ozaki II directly on the CPU cores with zero host-to-device copy overhead over the coherent NVLink-C2C memory pool. [[1](https://www.pcspecialist.nl/files/landing/pdfs/nvidia-dgx-spark-datasheet.pdf), [2](https://docs.nvidia.com/dgx/dgx-spark/hardware.html)]

Are you running a **standard BLAS/cuBLAS workload** on DGX Spark (where CUDA 13.4+ `cublasSetEmulationStrategy` can enable Ozaki-II automatically), or writing **custom CUDA/CUTLASS kernels** for a specific matrix shape?
