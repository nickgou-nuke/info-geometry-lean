/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Quantization.ParaKahlerSuperGrassmannianKilling
import InfoGeometry.Synthesis.UnifiedKahlerParaKahlerCayleyBridge
import InfoGeometry.Synthesis.KZGaudinRichardsonMajoranaBridge
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Mixed-Hessian Para-Kähler Construction & Concrete Instantiations

Constructs `ParaKahlerTriple (2 * n)` directly on top of
`InfoGeometry.Quantization.ParaKahlerSuperGrassmannianKilling.ParaKahlerTriple`
from any invertible mixed Hessian block `H ∈ GL(n, ℝ)`:

```text
  G = ⎡ 0   H ⎤   g = ⎡ 0     (Hᵀ)⁻¹ ⎤   Ω = ⎡  0   H ⎤   ω = ⎡  0   -(Hᵀ)⁻¹ ⎤   K = ⎡ I   0 ⎤
      ⎣ Hᵀ  0 ⎦       ⎣ H⁻¹    0     ⎦       ⎣ -Hᵀ  0 ⎦       ⎣ H⁻¹   0      ⎦       ⎣ 0  -I ⎦
```

1. **General `mixedHessianParaKahlerTriple`**: reuses `ParaKahlerTriple` directly via
   `Matrix.fromBlocks` and `Matrix.reindex` (`Fin n ⊕ Fin n ≃ Fin (2 * n)`), proving
   symmetry, skew-symmetry, inverses, `K = G ω = Ω g`, `K² = 1`, anti-isometry, and
   bi-Lagrangian / isotropic Peirce slices (by delegating to `ParaKahlerTriple`).
2. **Para-Kähler Gauge Invariance**: adding purely chiral/anti-chiral gauge terms
   `f(z) + g(w)` leaves both the finite mixed second difference and the analytic
   mixed second derivative `∂_z ∂_w` strictly unchanged.
3. **Concrete Instantiations**:
   - `flatLegendreParaKahlerTriple n` (`H = I_n`).
   - `puncturedSphereParaKahlerTriple z w hzw` (`n = 1`, `H = (z - w)⁻²`), with
     `puncturedSphere_mixedDeriv_eq` linking directly to the polarized Fubini–Study
     potential `log (w - z)` from `UnifiedKahlerParaKahlerCayleyBridge`.
   - `cauchyGaudinParaKahlerTriple j t z hj htz` (`H = diag(2 j_a / (t_a - z_a)²)`),
     linking to the Richardson–Gaudin / KZ coordinate layer.
4. **Non-Commutativity Witness**: `flatLegendre1_K_mul_G_ne_G_mul_K` (`K * G ≠ G * K`).
-/

set_option autoImplicit false

namespace InfoGeometry.Synthesis.MixedHessianParaKahlerBridge

open scoped Matrix
open InfoGeometry.Quantization.ParaKahlerSuperGrassmannianKilling

-- ============================================================================
-- Section 1: General Mixed-Hessian Block Construction of `ParaKahlerTriple`
-- ============================================================================

section MixedHessianBlock

/-- Canonical index equivalence `Fin n ⊕ Fin n ≃ Fin (2 * n)`. -/
def sumFinEquivTwoMul (n : ℕ) : Fin n ⊕ Fin n ≃ Fin (2 * n) :=
  finSumFinEquiv.trans (finCongr (by omega))

/-- Block matrix `G = [[0, H], [Hᵀ, 0]]` reindexed to `Fin (2 * n)`. -/
def mixedG {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
  Matrix.reindex (sumFinEquivTwoMul n) (sumFinEquivTwoMul n)
    (Matrix.fromBlocks 0 H H.transpose 0)

/-- Block matrix `g = [[0, (Hᵀ)⁻¹], [H⁻¹, 0]]` reindexed to `Fin (2 * n)`. -/
def mixedg {n : ℕ} (H_inv : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
  Matrix.reindex (sumFinEquivTwoMul n) (sumFinEquivTwoMul n)
    (Matrix.fromBlocks 0 H_inv.transpose H_inv 0)

/-- Block matrix `Ω = [[0, H], [-Hᵀ, 0]]` reindexed to `Fin (2 * n)`. -/
def mixedΩ {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
  Matrix.reindex (sumFinEquivTwoMul n) (sumFinEquivTwoMul n)
    (Matrix.fromBlocks 0 H (-H.transpose) 0)

/-- Block matrix `ω = [[0, -(Hᵀ)⁻¹], [H⁻¹, 0]]` reindexed to `Fin (2 * n)`. -/
def mixedω {n : ℕ} (H_inv : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
  Matrix.reindex (sumFinEquivTwoMul n) (sumFinEquivTwoMul n)
    (Matrix.fromBlocks 0 (-H_inv.transpose) H_inv 0)

/-- Block paracomplex involution `K = [[I_n, 0], [0, -I_n]]` reindexed to `Fin (2 * n)`. -/
def mixedK (n : ℕ) : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
  Matrix.reindex (sumFinEquivTwoMul n) (sumFinEquivTwoMul n)
    (Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) 0 0 (-1))

/-- **Mixed-Hessian Para-Kähler Construction Theorem**:
    For any invertible `n × n` real matrix `H` with two-sided inverse `H_inv`,
    `(mixedG H, mixedg H_inv, mixedΩ H, mixedω H_inv, mixedK n)` is a `ParaKahlerTriple (2 * n)`. -/
def mixedHessianParaKahlerTriple {n : ℕ}
    (H H_inv : Matrix (Fin n) (Fin n) ℝ)
    (hL : H_inv * H = 1) (hR : H * H_inv = 1) : ParaKahlerTriple (2 * n) where
  G := mixedG H
  g := mixedg H_inv
  Ω := mixedΩ H
  ω := mixedω H_inv
  K := mixedK n
  G_symm := by
    unfold mixedG
    rw [Matrix.reindex_apply, Matrix.transpose_submatrix]
    congr 1
    simp [Matrix.fromBlocks_transpose]
  g_symm := by
    unfold mixedg
    rw [Matrix.reindex_apply, Matrix.transpose_submatrix]
    congr 1
    simp [Matrix.fromBlocks_transpose]
  Ω_skew := by
    unfold mixedΩ
    rw [Matrix.reindex_apply, Matrix.transpose_submatrix]
    change (Matrix.fromBlocks 0 H (-H.transpose) 0).transpose.submatrix _ _ =
      (-Matrix.fromBlocks 0 H (-H.transpose) 0).submatrix _ _
    congr 1
    simp [Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg]
  ω_skew := by
    unfold mixedω
    rw [Matrix.reindex_apply, Matrix.transpose_submatrix]
    change (Matrix.fromBlocks 0 (-H_inv.transpose) H_inv 0).transpose.submatrix _ _ =
      (-Matrix.fromBlocks 0 (-H_inv.transpose) H_inv 0).submatrix _ _
    congr 1
    simp [Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg]
  Gg := by
    unfold mixedG mixedg
    rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
    have htr : H.transpose * H_inv.transpose = 1 := by
      rw [← Matrix.transpose_mul, hL, Matrix.transpose_one]
    have hm : Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) ℝ) H H.transpose 0 *
        Matrix.fromBlocks 0 H_inv.transpose H_inv 0 = 1 := by
      rw [Matrix.fromBlocks_multiply]
      simp [hR, htr, Matrix.fromBlocks_one]
    rw [hm, Matrix.submatrix_one_equiv]
  gG := by
    unfold mixedG mixedg
    rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
    have htr : H_inv.transpose * H.transpose = 1 := by
      rw [← Matrix.transpose_mul, hR, Matrix.transpose_one]
    have hm : Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) ℝ) H_inv.transpose H_inv 0 *
        Matrix.fromBlocks 0 H H.transpose 0 = 1 := by
      rw [Matrix.fromBlocks_multiply]
      simp [hL, htr, Matrix.fromBlocks_one]
    rw [hm, Matrix.submatrix_one_equiv]
  Ωω := by
    unfold mixedΩ mixedω
    rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
    have htr : H.transpose * H_inv.transpose = 1 := by
      rw [← Matrix.transpose_mul, hL, Matrix.transpose_one]
    have hm : Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) ℝ) H (-H.transpose) 0 *
        Matrix.fromBlocks 0 (-H_inv.transpose) H_inv 0 = 1 := by
      rw [Matrix.fromBlocks_multiply]
      simp [hR, htr, Matrix.fromBlocks_one]
    rw [hm, Matrix.submatrix_one_equiv]
  ωΩ := by
    unfold mixedΩ mixedω
    rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
    have htr : H_inv.transpose * H.transpose = 1 := by
      rw [← Matrix.transpose_mul, hR, Matrix.transpose_one]
    have hm : Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) ℝ) (-H_inv.transpose) H_inv 0 *
        Matrix.fromBlocks 0 H (-H.transpose) 0 = 1 := by
      rw [Matrix.fromBlocks_multiply]
      simp [hL, htr, Matrix.fromBlocks_one]
    rw [hm, Matrix.submatrix_one_equiv]
  K_eq_Gω := by
    unfold mixedK mixedG mixedω
    rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply,
        Matrix.submatrix_mul_equiv]
    have htr : H.transpose * H_inv.transpose = 1 := by
      rw [← Matrix.transpose_mul, hL, Matrix.transpose_one]
    congr 1
    rw [Matrix.fromBlocks_multiply]
    simp [hR, htr]
  K_eq_Ωg := by
    unfold mixedK mixedΩ mixedg
    rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply,
        Matrix.submatrix_mul_equiv]
    have htr : H.transpose * H_inv.transpose = 1 := by
      rw [← Matrix.transpose_mul, hL, Matrix.transpose_one]
    congr 1
    rw [Matrix.fromBlocks_multiply]
    simp [hR, htr]
  K_sq := by
    unfold mixedK
    rw [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
    have hm : Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) 0 0 (-1) *
        Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) 0 0 (-1) =
        (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) := by
      rw [Matrix.fromBlocks_multiply]
      simp [Matrix.fromBlocks_one]
    rw [hm, Matrix.submatrix_one_equiv]

/-- Anti-isometry and bi-Lagrangian/isotropic Peirce slices for every mixed-Hessian
    `ParaKahlerTriple`, inherited directly from `ParaKahlerTriple`. -/
theorem mixedHessian_geometry_summary {n : ℕ}
    (H H_inv : Matrix (Fin n) (Fin n) ℝ)
    (hL : H_inv * H = 1) (hR : H * H_inv = 1) :
    let P := mixedHessianParaKahlerTriple H H_inv hL hR
    P.K * P.G * P.K.transpose = -P.G ∧
    P.K * P.Ω * P.K.transpose = -P.Ω ∧
    (P.projPlus * P.Ω * P.projPlus.transpose = 0 ∧
      P.projPlus * P.G * P.projPlus.transpose = 0) ∧
    (P.projMinus * P.Ω * P.projMinus.transpose = 0 ∧
      P.projMinus * P.G * P.projMinus.transpose = 0) := by
  intro P
  exact ⟨P.K_mul_G_mul_K_transpose,
    P.K_mul_Ω_mul_K_transpose,
    P.biLagrangian_isotropic_plus,
    P.biLagrangian_isotropic_minus⟩

end MixedHessianBlock

-- ============================================================================
-- Section 2: Para-Kähler Gauge Invariance (`K(z, w) ↦ K(z, w) + f(z) + g(w)`)
-- ============================================================================

section GaugeInvariance

/-- Finite mixed second difference of a bivariate potential `K(z, w)`. -/
def mixedSecondDiff {n : ℕ} (K : (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (z w dz dw : Fin n → ℝ) : ℝ :=
  K (z + dz) (w + dw) - K (z + dz) w - K z (w + dw) + K z w

/-- **Discrete Para-Kähler Gauge Invariance**: adding any chiral/anti-chiral gauge
    `f(z) + g(w)` leaves the mixed second difference strictly unchanged. -/
theorem mixedSecondDiff_gauge_invariant {n : ℕ}
    (K : (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (f g : (Fin n → ℝ) → ℝ)
    (z w dz dw : Fin n → ℝ) :
    mixedSecondDiff (fun a b => K a b + f a + g b) z w dz dw =
      mixedSecondDiff K z w dz dw := by
  unfold mixedSecondDiff
  ring

/-- **Analytic Para-Kähler Gauge Invariance (1D)**: adding `f(z) + g(w)` leaves
    `∂_z (∂_w K)` strictly unchanged whenever `K z ·` and `g` are differentiable. -/
theorem mixedDeriv_gauge_invariant
    (K : ℝ → ℝ → ℝ) (f g : ℝ → ℝ) (z0 w0 : ℝ)
    (hK : ∀ z, DifferentiableAt ℝ (fun w => K z w) w0)
    (hg : DifferentiableAt ℝ g w0) :
    deriv (fun z => deriv (fun w => K z w + f z + g w) w0) z0 =
      deriv (fun z => deriv (fun w => K z w) w0) z0 := by
  have hinner : (fun z => deriv (fun w => K z w + f z + g w) w0) =
      (fun z => deriv (fun w => K z w) w0 + deriv g w0) := by
    funext z
    have h1 : HasDerivAt (fun w => K z w + f z) (deriv (fun w => K z w) w0) w0 :=
      (hK z).hasDerivAt.add_const (f z)
    exact (h1.add hg.hasDerivAt).deriv
  rw [hinner, deriv_add_const (deriv g w0)]

end GaugeInvariance

-- ============================================================================
-- Section 3: Concrete Instantiations
-- ============================================================================

section Instantiations

/-- Flat Legendre para-Kähler triple (`H = I_n`). -/
def flatLegendreParaKahlerTriple (n : ℕ) : ParaKahlerTriple (2 * n) :=
  mixedHessianParaKahlerTriple (1 : Matrix (Fin n) (Fin n) ℝ) 1 (one_mul 1) (one_mul 1)

/-- `Inhabited` instance witness for `ParaKahlerTriple (2 * n)`. -/
instance (n : ℕ) : Inhabited (ParaKahlerTriple (2 * n)) :=
  ⟨flatLegendreParaKahlerTriple n⟩

/-- Punctured-sphere / polarized Fubini–Study `2 × 2` para-Kähler triple
    with scalar mixed Hessian `H(z, w) = (z - w)⁻²` for `z ≠ w`. -/
noncomputable def puncturedSphereParaKahlerTriple (z w : ℝ) (hzw : z ≠ w) :
    ParaKahlerTriple (2 * 1) :=
  mixedHessianParaKahlerTriple
    (Matrix.of fun (_ _ : Fin 1) => (1 : ℝ) / (z - w) ^ 2)
    (Matrix.of fun (_ _ : Fin 1) => (z - w) ^ 2)
    (by
      have hne : z - w ≠ 0 := sub_ne_zero.mpr hzw
      ext i j; fin_cases i; fin_cases j
      simp [Matrix.mul_apply]
      field_simp [hne])
    (by
      have hne : z - w ≠ 0 := sub_ne_zero.mpr hzw
      ext i j; fin_cases i; fin_cases j
      simp [Matrix.mul_apply]
      field_simp [hne])

/-- Exact mixed second derivative of the polarized Fubini–Study potential
    `K(z, w) = log (w - z)` on `{z < w}`: `∂_z ∂_w log(w - z) = (z - w)⁻²`. -/
theorem puncturedSphere_mixedDeriv_eq {z w : ℝ} (hzw : z < w) :
    deriv (fun a => deriv (fun b => Real.log (b - a)) w) z = 1 / (z - w) ^ 2 := by
  have hinner : ∀ a : ℝ, a < w → deriv (fun b => Real.log (b - a)) w = 1 / (w - a) := by
    intro a haw
    have hsub : HasDerivAt (fun b : ℝ => b - a) 1 w := (hasDerivAt_id w).sub_const a
    have hlog : HasDerivAt (fun b : ℝ => Real.log (b - a)) (1 / (w - a)) w :=
      hsub.log (ne_of_gt (sub_pos.mpr haw))
    exact hlog.deriv
  have hev : (fun a => deriv (fun b => Real.log (b - a)) w) =ᶠ[nhds z]
      (fun a => (w - a)⁻¹) := by
    filter_upwards [gt_mem_nhds hzw] with a ha
    simpa [one_div] using hinner a ha
  rw [hev.deriv_eq]
  have hne : w - z ≠ 0 := ne_of_gt (sub_pos.mpr hzw)
  have hsub : HasDerivAt (fun a : ℝ => w - a) (-1) z := (hasDerivAt_id z).const_sub w
  have hinv : HasDerivAt (fun a : ℝ => (w - a)⁻¹) (-(-1) / (w - z) ^ 2) z := hsub.inv hne
  rw [hinv.deriv]
  have hsq : (w - z) ^ 2 = (z - w) ^ 2 := by ring
  rw [hsq]
  ring

/-- Links the polarized Fubini–Study identity from `UnifiedKahlerParaKahlerCayleyBridge`
    directly to the punctured-sphere `ParaKahlerTriple` mixed Hessian `H(z, w) = (z - w)⁻²`. -/
theorem polarized_fubini_study_paraKahler_link {z w : ℝ} (hw : 0 < w) (hzw : z < w) :
    Real.log (1 + z * (-1 / w)) = Real.log (w - z) - Real.log w ∧
    deriv (fun a => deriv (fun b => Real.log (b - a)) w) z = 1 / (z - w) ^ 2 :=
  ⟨UnifiedKahlerParaKahlerCayleyBridge.polarized_fubini_study_log hw hzw,
    puncturedSphere_mixedDeriv_eq hzw⟩

/-- Diagonal Cauchy–Gaudin para-Kähler triple with mixed Hessian
    `H_{aa}(t, z) = 2 j_a / (t_a - z_a)²` for `j_a ≠ 0` and `t_a ≠ z_a`. -/
noncomputable def cauchyGaudinParaKahlerTriple {n : ℕ}
    (j t z : Fin n → ℝ)
    (hj : ∀ a, j a ≠ 0) (htz : ∀ a, t a ≠ z a) : ParaKahlerTriple (2 * n) :=
  mixedHessianParaKahlerTriple
    (Matrix.diagonal fun a => 2 * j a / (t a - z a) ^ 2)
    (Matrix.diagonal fun a => (t a - z a) ^ 2 / (2 * j a))
    (by
      rw [Matrix.diagonal_mul_diagonal]
      convert Matrix.diagonal_one using 1
      congr 1; funext a
      have h1 : j a ≠ 0 := hj a
      have h2 : t a - z a ≠ 0 := sub_ne_zero.mpr (htz a)
      field_simp [h1, h2])
    (by
      rw [Matrix.diagonal_mul_diagonal]
      convert Matrix.diagonal_one using 1
      congr 1; funext a
      have h1 : j a ≠ 0 := hj a
      have h2 : t a - z a ≠ 0 := sub_ne_zero.mpr (htz a)
      field_simp [h1, h2])

/-- Non-commutativity witness (OpenGauss T16): on `flatLegendreParaKahlerTriple 1`,
    the paracomplex involution `K` and split metric `G` strictly do not commute
    (`K * G ≠ G * K`). -/
theorem flatLegendre1_K_mul_G_ne_G_mul_K :
    let P := flatLegendreParaKahlerTriple 1
    P.K * P.G ≠ P.G * P.K := by
  intro P h
  dsimp [P, flatLegendreParaKahlerTriple, mixedHessianParaKahlerTriple, mixedK, mixedG] at h
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv] at h
  have h01 := congrArg (fun M : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℝ =>
    M (sumFinEquivTwoMul 1 (Sum.inl 0)) (sumFinEquivTwoMul 1 (Sum.inr 0))) h
  simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Matrix.fromBlocks_multiply, Matrix.transpose_one, Matrix.fromBlocks_apply₁₂] at h01
  simp at h01
  norm_num at h01

end Instantiations

-- ============================================================================
-- Section 4: Axiom Footprint Verification
-- ============================================================================

#print axioms mixedHessianParaKahlerTriple
#print axioms mixedHessian_geometry_summary
#print axioms mixedSecondDiff_gauge_invariant
#print axioms mixedDeriv_gauge_invariant
#print axioms flatLegendreParaKahlerTriple
#print axioms puncturedSphereParaKahlerTriple
#print axioms puncturedSphere_mixedDeriv_eq
#print axioms polarized_fubini_study_paraKahler_link
#print axioms cauchyGaudinParaKahlerTriple
#print axioms flatLegendre1_K_mul_G_ne_G_mul_K

end InfoGeometry.Synthesis.MixedHessianParaKahlerBridge
