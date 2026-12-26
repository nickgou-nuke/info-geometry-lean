/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weil-Weight Metric Restriction & H-Orthogonal Complement Invariance

For any matrix `F : Matrix (Fin d) (Fin d) ℂ` preserving a positive-definite Hermitian
metric `H : Matrix (Fin d) (Fin d) ℂ` up to a positive Weil weight factor `q ^ w`
(`Fᴴ * H * F = (q ^ w : ℂ) • H` with `0 < q`), this module proves:

1. **Eigenvalue Norm Localization (`weilWeight_eigenvalue_norm`)**:
   Every eigenvalue `α` of `F` satisfies `‖α‖ ^ 2 = q ^ w` (`‖α‖ = √(q ^ w)`).
2. **Invariant-Subspace Restriction (`restrictedMetric_posDef`, `restrictedMetric_scaled`)**:
   For any injective embedding `U : Matrix (Fin d) (Fin r) ℂ` of an `F`-invariant subspace
   (`F * U = U * F_W`), the restricted metric `Uᴴ * H * U` is positive definite and satisfies
   `F_Wᴴ * (Uᴴ * H * U) * F_W = (q ^ w : ℂ) • (Uᴴ * H * U)`, so every eigenvalue of `F_W`
   inherits `‖α‖ ^ 2 = q ^ w`.
3. **Weil-Maschke Orthogonal Complement Invariance (`weilWeight_orthogonal_complement_invariant`)**:
   The `H`-orthogonal complement `{y | Uᴴ *ᵥ (H *ᵥ y) = 0}` is automatically `F`-invariant.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.NumberTheory.WeilWeightSubspaceRestriction

open Matrix
open scoped ComplexOrder

private theorem quad_conj_eq {d r : ℕ}
    (A : Matrix (Fin d) (Fin r) ℂ) (H : Matrix (Fin d) (Fin d) ℂ) (v : Fin r → ℂ) :
    star (A *ᵥ v) ⬝ᵥ (H *ᵥ (A *ᵥ v)) = star v ⬝ᵥ ((Aᴴ * H * A) *ᵥ v) := by
  rw [Matrix.star_mulVec]
  simp only [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, Matrix.mul_assoc]

/-- **Eigenvalue Norm Localization for Arbitrary Weil Weight `w`**:
if `Fᴴ * H * F = (q ^ w : ℂ) • H` with `H.PosDef` and `0 < q`, then every eigenvalue
`α` of `F` satisfies `‖α‖ ^ 2 = q ^ w` and `‖α‖ = Real.sqrt (q ^ w)`. -/
theorem weilWeight_eigenvalue_norm {d : ℕ}
    (F H : Matrix (Fin d) (Fin d) ℂ) (hH : H.PosDef)
    {q w : ℝ} (hq : 0 < q)
    (hscale : Fᴴ * H * F = ((q ^ w : ℝ) : ℂ) • H)
    {v : Fin d → ℂ} (hv : v ≠ 0) {α : ℂ} (heig : F *ᵥ v = α • v) :
    ‖α‖ ^ 2 = q ^ w ∧ ‖α‖ = Real.sqrt (q ^ w) := by
  have h1 : star (F *ᵥ v) ⬝ᵥ (H *ᵥ (F *ᵥ v)) =
      ((q ^ w : ℝ) : ℂ) * (star v ⬝ᵥ (H *ᵥ v)) := by
    rw [quad_conj_eq, hscale, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [heig, Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul,
    smul_smul, RCLike.star_def, mul_comm ((starRingEnd ℂ) α), Complex.mul_conj,
    ← Complex.sq_norm] at h1
  have hre := congrArg RCLike.re h1
  simp only [smul_eq_mul, RCLike.re_to_complex, Complex.re_ofReal_mul] at hre
  have hv_pos : 0 < (star v ⬝ᵥ (H *ᵥ v)).re := hH.re_dotProduct_pos hv
  have hsq : ‖α‖ ^ 2 = q ^ w := by
    have hsub : (‖α‖ ^ 2 - q ^ w) * (star v ⬝ᵥ (H *ᵥ v)).re = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hv_pos.ne')
  have hqw_nonneg : 0 ≤ q ^ w := (Real.rpow_pos_of_pos hq w).le
  have hsqrt : ‖α‖ = Real.sqrt (q ^ w) := by
    have h := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg α)] at h
  exact ⟨hsq, hsqrt⟩

/-- Restricted Hermitian metric `Uᴴ * H * U` on a subspace embedded via `U`. -/
def restrictedMetric {d r : ℕ} (H : Matrix (Fin d) (Fin d) ℂ)
    (U : Matrix (Fin d) (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ :=
  Uᴴ * H * U

/-- Restriction of a positive-definite Hermitian metric along an injective linear map
remains positive definite. -/
theorem restrictedMetric_posDef {d r : ℕ}
    (H : Matrix (Fin d) (Fin d) ℂ) (hH : H.PosDef)
    (U : Matrix (Fin d) (Fin r) ℂ)
    (hU : ∀ x : Fin r → ℂ, U *ᵥ x = 0 → x = 0) :
    (restrictedMetric H U).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · have hHerm : H.IsHermitian := hH.1
    rw [Matrix.IsHermitian, restrictedMetric, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hHerm.eq,
      Matrix.mul_assoc]
  · have hUx : U *ᵥ x ≠ 0 := fun h0 => hx (hU x h0)
    have hpos : 0 < star (U *ᵥ x) ⬝ᵥ (H *ᵥ (U *ᵥ x)) := hH.dotProduct_mulVec_pos hUx
    rwa [quad_conj_eq] at hpos

/-- Any `F`-invariant subspace (`F * U = U * F_W`) inherits the exact same Weil-weight
scaling law for the restricted metric `restrictedMetric H U`. -/
theorem restrictedMetric_scaled {d r : ℕ}
    (F H : Matrix (Fin d) (Fin d) ℂ)
    (U : Matrix (Fin d) (Fin r) ℂ) (F_W : Matrix (Fin r) (Fin r) ℂ)
    {q w : ℝ} (hscale : Fᴴ * H * F = ((q ^ w : ℝ) : ℂ) • H)
    (hinv : F * U = U * F_W) :
    F_Wᴴ * restrictedMetric H U * F_W = ((q ^ w : ℝ) : ℂ) • restrictedMetric H U := by
  unfold restrictedMetric
  calc
    F_Wᴴ * (Uᴴ * H * U) * F_W
        = (U * F_W)ᴴ * H * (U * F_W) := by
          rw [Matrix.conjTranspose_mul]
          simp only [Matrix.mul_assoc]
    _ = (F * U)ᴴ * H * (F * U) := by rw [hinv]
    _ = Uᴴ * (Fᴴ * H * F) * U := by
          rw [Matrix.conjTranspose_mul]
          simp only [Matrix.mul_assoc]
    _ = Uᴴ * (((q ^ w : ℝ) : ℂ) • H) * U := by rw [hscale]
    _ = ((q ^ w : ℝ) : ℂ) • (Uᴴ * H * U) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul]

/-- Every eigenvalue of the restricted operator `F_W` on an `F`-invariant subspace
inherits `‖α‖ ^ 2 = q ^ w` and `‖α‖ = √(q ^ w)`. -/
theorem weilWeight_subspace_eigenvalue_norm {d r : ℕ}
    (F H : Matrix (Fin d) (Fin d) ℂ) (hH : H.PosDef)
    (U : Matrix (Fin d) (Fin r) ℂ) (hU : ∀ x : Fin r → ℂ, U *ᵥ x = 0 → x = 0)
    (F_W : Matrix (Fin r) (Fin r) ℂ)
    {q w : ℝ} (hq : 0 < q)
    (hscale : Fᴴ * H * F = ((q ^ w : ℝ) : ℂ) • H)
    (hinv : F * U = U * F_W)
    {v : Fin r → ℂ} (hv : v ≠ 0) {α : ℂ} (heig : F_W *ᵥ v = α • v) :
    ‖α‖ ^ 2 = q ^ w ∧ ‖α‖ = Real.sqrt (q ^ w) :=
  weilWeight_eigenvalue_norm F_W (restrictedMetric H U)
    (restrictedMetric_posDef H hH U hU) hq
    (restrictedMetric_scaled F H U F_W hscale hinv) hv heig

private theorem scaled_posDef_mulVec_injective {r : ℕ}
    (F_W H_W : Matrix (Fin r) (Fin r) ℂ) (hH : H_W.PosDef)
    {q w : ℝ} (hq : 0 < q)
    (hscale : F_Wᴴ * H_W * F_W = ((q ^ w : ℝ) : ℂ) • H_W) :
    ∀ x : Fin r → ℂ, F_W *ᵥ x = 0 → x = 0 := by
  intro x hx
  by_contra hne
  have h1 : star (F_W *ᵥ x) ⬝ᵥ (H_W *ᵥ (F_W *ᵥ x)) =
      ((q ^ w : ℝ) : ℂ) * (star x ⬝ᵥ (H_W *ᵥ x)) := by
    rw [quad_conj_eq, hscale, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [hx, Matrix.mulVec_zero, dotProduct_zero] at h1
  have hre := congrArg RCLike.re h1.symm
  have hsub : q ^ w * (star x ⬝ᵥ (H_W *ᵥ x)).re = 0 := by
    simpa [RCLike.re_to_complex, Complex.re_ofReal_mul] using hre.symm
  have hqw : 0 < q ^ w := Real.rpow_pos_of_pos hq w
  have hx_pos : 0 < (star x ⬝ᵥ (H_W *ᵥ x)).re := hH.re_dotProduct_pos hne
  exact (mul_pos hqw hx_pos).ne' hsub

/-- **Weil-Maschke Orthogonal Complement Invariance**:
if `F` preserves `H > 0` up to `q ^ w` (`q > 0`) and leaves `U` invariant (`F * U = U * F_W`),
then the `H`-orthogonal complement `{y | Uᴴ *ᵥ (H *ᵥ y) = 0}` is also `F`-invariant. -/
theorem weilWeight_orthogonal_complement_invariant {d r : ℕ}
    (F H : Matrix (Fin d) (Fin d) ℂ) (hH : H.PosDef)
    (U : Matrix (Fin d) (Fin r) ℂ) (hU : ∀ x : Fin r → ℂ, U *ᵥ x = 0 → x = 0)
    (F_W : Matrix (Fin r) (Fin r) ℂ)
    {q w : ℝ} (hq : 0 < q)
    (hscale : Fᴴ * H * F = ((q ^ w : ℝ) : ℂ) • H)
    (hinv : F * U = U * F_W)
    (y : Fin d → ℂ) (hy : Uᴴ *ᵥ (H *ᵥ y) = 0) :
    Uᴴ *ᵥ (H *ᵥ (F *ᵥ y)) = 0 := by
  have hHW : (restrictedMetric H U).PosDef := restrictedMetric_posDef H hH U hU
  have hscaleW := restrictedMetric_scaled F H U F_W hscale hinv
  have hFW_inj : ∀ x : Fin r → ℂ, F_W *ᵥ x = 0 → x = 0 :=
    scaled_posDef_mulVec_injective F_W (restrictedMetric H U) hHW hq hscaleW
  have hdet_ne : F_W.det ≠ 0 := by
    intro hdet
    obtain ⟨x, hx_ne, hx0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    exact hx_ne (hFW_inj x hx0)
  have hdet_conj_ne : F_Wᴴ.det ≠ 0 := by
    rw [Matrix.det_conjTranspose]
    exact star_ne_zero.mpr hdet_ne
  have hFWH_inj : ∀ x : Fin r → ℂ, F_Wᴴ *ᵥ x = 0 → x = 0 := by
    intro x hx
    by_contra hne
    exact hdet_conj_ne (Matrix.exists_mulVec_eq_zero_iff.mp ⟨x, hne, hx⟩)
  apply hFWH_inj
  calc
    F_Wᴴ *ᵥ (Uᴴ *ᵥ (H *ᵥ (F *ᵥ y)))
        = (F_Wᴴ * Uᴴ * H * F) *ᵥ y := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = ((U * F_W)ᴴ * H * F) *ᵥ y := by
          rw [Matrix.conjTranspose_mul]
    _ = ((F * U)ᴴ * H * F) *ᵥ y := by rw [hinv]
    _ = (Uᴴ * (Fᴴ * H * F)) *ᵥ y := by
          rw [Matrix.conjTranspose_mul]
          simp only [Matrix.mul_assoc]
    _ = (Uᴴ * (((q ^ w : ℝ) : ℂ) • H)) *ᵥ y := by rw [hscale]
    _ = ((q ^ w : ℝ) : ℂ) • (Uᴴ *ᵥ (H *ᵥ y)) := by
          rw [Matrix.mul_smul, Matrix.smul_mulVec, Matrix.mulVec_mulVec]
    _ = 0 := by rw [hy, smul_zero]

end InfoGeometry.NumberTheory.WeilWeightSubspaceRestriction
