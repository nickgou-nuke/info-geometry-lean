# Contract: three-sector overlap factorization, boost cancellation, and rapidity-boosted conditioning

Owner: `InfoGeometry.Canonical.RelativisticFMDThreeSectorOverlap` (+ `...Audit`).
Reused owners: `InfoGeometry.Canonical.LoxodromicHorizonThreeProjectorFlow` (`P1`, `P0`, `P2`, `K3`, `K1`, `eta4`, `loxodromicFlow`).
Numerical harness: `tools/fmd_proto/fmd_equilibrated_lu.c` (`--rapidity`).

## Carrier and scope
- Real `4 × 4` stage in `(t, x, y, z)` coordinates (`Matrix (Fin 4) (Fin 4) ℝ`), plus arbitrary finite `ι × ι` matrices over a commutative ring for general two-sided diagonal scaling (`det_two_sided_diagonal_scaling`) and over `ℝ` for exponential rapidity unscaling (`diagonal_exp_boost_cancel`).
- Explicit light-cone basis change `lightconeBasis` conjugating `sectorScale w` to `diag (w₀, w₁, w₁, w₂)` (since `P₁, P₂` are not diagonal in `(t, x, y, z)`).

## Proved (BUCKET 1)
| Claim | Declaration |
|---|---|
| `sectorScale` algebra, transpose, light-cone diagonalization, `det (sectorScale w) = w₀ w₁² w₂` | `sectorScale_mul`, `sectorScale_transpose`, `sectorScale_lightcone`, `det_sectorScale` |
| Two-sided `sectorScale` determinant rule | `det_two_sided_sectorScale` |
| Matrix exponential `exp (ζ K₃) = boost ζ = loxodromicFlow 1 ζ 0`, `det = 1`, `boost_mul` | `exp_smul_K3`, `boost_eq_loxodromicFlow`, `det_boost`, `boost_mul` |
| Nine-block overlap expansion `sectorScale w * S * sectorScale w' = ∑ᵢⱼ wᵢ w'ⱼ (Pᵢ S Pⱼ)` and `B(ζ) S B(ζ)` grade expansion | `sector_two_sided_expansion`, `sector_block_decomposition`, `sectorProj_block_extract`, `boost_overlap_expansion` |
| Boost cancellation `B(ζ) S B(ζ) = S ↔ BoostNeutral S` for `ζ ≠ 0`; Minkowski `η` is neutral while `I₄` is not (`B(ζ) I₄ B(ζ) = B(2ζ)`) | `boost_invariant_iff`, `eta4_boostNeutral`, `boost_preserves_eta`, `one_not_boostNeutral`, `boost_euclidean_gram` |
| Two-sided unscaling cancels `boost ζ` on `4 × 4` kernels; noncommutativity witness `[P₁, K₁] ≠ 0` | `boost_unscale_cancel`, `P1_K1_noncommutative` |
| General `ι × ι` two-sided diagonal determinant rule `det (D_L S D_R) = (∏ d_L) det S (∏ d_R)` and `D_∓ (D_± S₀ D_±) D_∓ = S₀` | `det_two_sided_diagonal_scaling`, `diagonal_exp_boost_cancel` |

## Numerical prototype (`tools/fmd_proto/fmd_equilibrated_lu.c --rapidity`)
- Synthetic `A = 64` complex overlap kernels (`N_FMD = 64`) for `Z ∈ [0, 6]` with `ζᵢ = ±Z` in both `pure` (single outgoing sector, exact `D S₀ D`) and `mixed` (all three sectors populated) modes.
- Compares raw condition number `κ₁(S)` vs Ruiz-equilibrated `κ₁(D_L S D_R)`, FP64 LU residual, naive FP32 LU residual, and equilibrated FP32 LU + 2 FP64 iterative-refinement residual.

## Not formalized / Open (BUCKET 3)
- Analytic 4D spacetime Gaussian overlap integrals (`I^{(⊥)}, I^{(+)}, I^{(-)}`) and Dirac/Majorana many-body RFMD wavefunctions.
- Automated condition-number bounds or rounding-error guarantees for Ruiz equilibration in mixed-sector regimes.
