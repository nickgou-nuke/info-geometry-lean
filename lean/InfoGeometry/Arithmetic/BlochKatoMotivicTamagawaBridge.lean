/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Arithmetic.LanglandsArtinPurityReciprocity
import InfoGeometry.Arithmetic.ElladicDeligneWeightsWeakLefschetzBridge
import InfoGeometry.Canonical.AdelicSmithBKMBerezinianLoss
import InfoGeometry.Automorphic.GlobalNonAbelianLanglandsBridge

/-!
# Bloch-Kato / Tamagawa Number Motivic Bridge

Unifies four preexisting owners in `InfoGeometry` around the structure of the
Bloch-Kato (Tamagawa number) conjecture for motives `H^i(X)(n)`:

1. **Metric Weil-Weight Purity & Tate Twists** (bridging
   `LanglandsArtinPurityReciprocity` to `ElladicDeligneWeightsWeakLefschetzBridge.IsPureOfWeight`):
   - `weilWeightMetric_implies_isPureOfWeight`: `Fᴴ H F = q^w H` (`H > 0`, `q > 0`) implies
     `IsPureOfWeight w q α` for every eigenvalue `α` of `F`.
   - `weilWeightMetric_tensor_isPureOfWeight`: tensor products satisfy `IsPureOfWeight (w₁ + w₂) q`.
   - `weilWeightMetric_tateTwist_shift`: Tate-twisting `F ↦ q^(-n) • F` shifts the metric
     weight to `w - 2 * n` and eigenvalues to `IsPureOfWeight (w - 2 * n) q`.
   - `weilWeightMetric_subrep_isPureOfWeight`: invariant subrepresentations inherit `IsPureOfWeight w q`.

2. **Graded Motivic Berezinian Euler Factors**:
   - `motivicLocalZetaInv F_even F_odd X = glnLocalInvEuler F_even X / glnLocalInvEuler F_odd X`
   - `motivicLocalZetaInv_eq_spectralBerezinian`: exact identification with
     `GradedSpectralResolvent.spectralBerezinian`.
   - `motivicLocalZetaInv_tateTwist`: `motivicLocalZetaInv F_even F_odd (q^(-n) * X)` equals
     `motivicLocalZetaInv (q^(-n) • F_even) (q^(-n) • F_odd) X`.

3. **Tamagawa-Adjusted Deligne Period Rationality** (bridging
   `GlobalNonAbelianLanglandsBridge.GlobalReductiveAutomorphicDatum` and
   `AdelicSmithBKMBerezinianLoss.SmithDecomposition`):
   - `tamagawaDeligneFactor D f hS := D.normalizedSpecialValue f * (S.det.natAbs : ℝ)`
   - `tamagawaDeligneFactor_is_rational`: strictly rational (`∈ ℚ`)
   - `tamagawaDeligneFactor_eq_smith_prod`: equals `normalizedSpecialValue f * ∏ i, |(hS.d i)|`
   - `tamagawaDeligneFactor_unimodular_invariant`: invariant under left/right unimodular
     transformations `U, V ∈ GL_r(ℤ)`.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Arithmetic.BlochKatoMotivicTamagawaBridge

open Matrix
open InfoGeometry.Arithmetic.LanglandsArtinPurityReciprocity
open InfoGeometry.Arithmetic.ElladicDeligneWeightsWeakLefschetzBridge
open InfoGeometry.Canonical.AdelicSmithBKMBerezinianLoss
open InfoGeometry.Canonical.GradedSpectralResolvent
open InfoGeometry.Automorphic.GlobalNonAbelianLanglandsBridge
open scoped Kronecker BigOperators ComplexOrder

/-! ## 1. Metric Weil-Weight Purity & Tate-Twist Shifts -/

/-- Positive-definite Hermitian metric scaling `Fᴴ H F = q^w H` directly certifies
    `ElladicDeligneWeightsWeakLefschetzBridge.IsPureOfWeight w q α` on every eigenvalue `α`. -/
theorem weilWeightMetric_implies_isPureOfWeight {d : ℕ}
    (F H : Matrix (Fin d) (Fin d) ℂ) (hH : H.PosDef)
    (q : ℝ) (hq : 0 < q) (w : ℝ)
    (hscale : Fᴴ * H * F = ((q ^ w : ℝ) : ℂ) • H)
    {α : ℂ} {v : Fin d → ℂ} (hv : v ≠ 0) (heig : F *ᵥ v = α • v) :
    IsPureOfWeight w q α :=
  weilWeightEigenvalueNorm F H hH q hq w hscale hv heig

/-- Tensor product of Weil-weight pure operators satisfies `IsPureOfWeight (w₁ + w₂) q`. -/
theorem weilWeightMetric_tensor_isPureOfWeight {d₁ d₂ : ℕ}
    (F₁ H₁ : Matrix (Fin d₁) (Fin d₁) ℂ) (hH₁ : H₁.PosDef) (w₁ : ℝ)
    (F₂ H₂ : Matrix (Fin d₂) (Fin d₂) ℂ) (hH₂ : H₂.PosDef) (w₂ : ℝ)
    (q : ℝ) (hq : 0 < q)
    (hs₁ : F₁ᴴ * H₁ * F₁ = ((q ^ w₁ : ℝ) : ℂ) • H₁)
    (hs₂ : F₂ᴴ * H₂ * F₂ = ((q ^ w₂ : ℝ) : ℂ) • H₂)
    {α : ℂ} {v : Fin d₁ × Fin d₂ → ℂ} (hv : v ≠ 0)
    (heig : (F₁ ⊗ₖ F₂) *ᵥ v = α • v) :
    IsPureOfWeight (w₁ + w₂) q α := by
  obtain ⟨hH12, hs12⟩ := weilWeightMetric_tensor_preserved F₁ H₁ hH₁ w₁ F₂ H₂ hH₂ w₂ q hq hs₁ hs₂
  have h1 : star ((F₁ ⊗ₖ F₂) *ᵥ v) ⬝ᵥ ((H₁ ⊗ₖ H₂) *ᵥ ((F₁ ⊗ₖ F₂) *ᵥ v)) =
      ((q ^ (w₁ + w₂) : ℝ) : ℂ) * (star v ⬝ᵥ ((H₁ ⊗ₖ H₂) *ᵥ v)) := by
    calc star ((F₁ ⊗ₖ F₂) *ᵥ v) ⬝ᵥ ((H₁ ⊗ₖ H₂) *ᵥ ((F₁ ⊗ₖ F₂) *ᵥ v))
        = (star v ᵥ* (F₁ ⊗ₖ F₂)ᴴ) ⬝ᵥ ((H₁ ⊗ₖ H₂) *ᵥ ((F₁ ⊗ₖ F₂) *ᵥ v)) := by
          rw [Matrix.star_mulVec]
      _ = star v ⬝ᵥ ((F₁ ⊗ₖ F₂)ᴴ *ᵥ ((H₁ ⊗ₖ H₂) *ᵥ ((F₁ ⊗ₖ F₂) *ᵥ v))) := by
          rw [← Matrix.dotProduct_mulVec]
      _ = star v ⬝ᵥ (((F₁ ⊗ₖ F₂)ᴴ * (H₁ ⊗ₖ H₂) * (F₁ ⊗ₖ F₂)) *ᵥ v) := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      _ = ((q ^ (w₁ + w₂) : ℝ) : ℂ) * (star v ⬝ᵥ ((H₁ ⊗ₖ H₂) *ᵥ v)) := by
          rw [hs12, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [heig, Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul,
    smul_smul, RCLike.star_def, mul_comm ((starRingEnd ℂ) α), Complex.mul_conj,
    ← Complex.sq_norm] at h1
  have hre := congrArg RCLike.re h1
  simp only [smul_eq_mul, RCLike.re_to_complex, Complex.re_ofReal_mul] at hre
  have hv_pos : 0 < (star v ⬝ᵥ ((H₁ ⊗ₖ H₂) *ᵥ v)).re := by
    simpa [RCLike.re_to_complex] using hH12.re_dotProduct_pos hv
  have hsq : ‖α‖ ^ 2 = q ^ (w₁ + w₂) := by
    have hsub : (‖α‖ ^ 2 - q ^ (w₁ + w₂)) * (star v ⬝ᵥ ((H₁ ⊗ₖ H₂) *ᵥ v)).re = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hv_pos.ne')
  have hsqrt := congrArg Real.sqrt hsq
  rw [Real.sqrt_sq (norm_nonneg α)] at hsqrt
  unfold IsPureOfWeight
  rw [hsqrt, Real.sqrt_eq_rpow, ← Real.rpow_mul hq.le, ← div_eq_mul_one_div]

/-- Tate twist `H^i(X)(n)`: scaling `F ↦ ((q ^ (-n) : ℝ) : ℂ) • F` shifts the metric
    purity weight from `w` to `w - 2 * n`. -/
theorem weilWeightMetric_tateTwist_shift {d : ℕ}
    (F H : Matrix (Fin d) (Fin d) ℂ)
    (q : ℝ) (hq : 0 < q) (w n : ℝ)
    (hscale : Fᴴ * H * F = ((q ^ w : ℝ) : ℂ) • H) :
    (((q ^ (-n) : ℝ) : ℂ) • F)ᴴ * H * (((q ^ (-n) : ℝ) : ℂ) • F) =
      ((q ^ (w - 2 * n) : ℝ) : ℂ) • H := by
  have hconj : (((q ^ (-n) : ℝ) : ℂ) • F)ᴴ = ((q ^ (-n) : ℝ) : ℂ) • Fᴴ := by
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
  rw [hconj, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, hscale, smul_smul]
  have hpow : q ^ (-n) * q ^ (-n) * q ^ w = q ^ (w - 2 * n) := by
    rw [← Real.rpow_add hq, ← Real.rpow_add hq]
    rw [sub_eq_add_neg, add_comm w (-(2 * n)), two_mul, neg_add]
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, hpow]

/-- Invariant subrepresentations inherit `IsPureOfWeight w q` on all eigenvalues. -/
theorem weilWeightMetric_subrep_isPureOfWeight {d r : ℕ}
    (F H : Matrix (Fin d) (Fin d) ℂ) (hH : H.PosDef)
    (q : ℝ) (hq : 0 < q) (w : ℝ)
    (hscale : Fᴴ * H * F = ((q ^ w : ℝ) : ℂ) • H)
    (V : Matrix (Fin d) (Fin r) ℂ) (hV_inj : ∀ u : Fin r → ℂ, V *ᵥ u = 0 → u = 0)
    (F_sub : Matrix (Fin r) (Fin r) ℂ) (hinter : F * V = V * F_sub)
    {α : ℂ} {u : Fin r → ℂ} (hu : u ≠ 0) (heig : F_sub *ᵥ u = α • u) :
    IsPureOfWeight w q α := by
  obtain ⟨hHV_pos, hHV_scale⟩ :=
    weilWeightMetric_subrep_preserved F H hH q w hscale V hV_inj F_sub hinter
  exact weilWeightEigenvalueNorm F_sub (Vᴴ * H * V) hHV_pos q hq w hHV_scale hu heig

/-! ## 2. Graded Motivic Berezinian Euler Factors -/

/-- Graded local inverse zeta factor `det(1 - X F_even) / det(1 - X F_odd)` for even/odd
    cohomological degrees (e.g., `H⁰ ⊕ H²` vs `H¹` for an elliptic curve). -/
def motivicLocalZetaInv {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (F_even : Matrix ι ι ℂ) (F_odd : Matrix κ κ ℂ) (X : ℂ) : ℂ :=
  glnLocalInvEuler F_even X / glnLocalInvEuler F_odd X

theorem motivicLocalZetaInv_eq_spectralBerezinian {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (F_even : Matrix ι ι ℂ) (F_odd : Matrix κ κ ℂ) (X : ℂ) :
    motivicLocalZetaInv F_even F_odd X =
      spectralBerezinian (X • F_even) (X • F_odd) 1 := by
  unfold motivicLocalZetaInv glnLocalInvEuler spectralBerezinian spectralDet pencil
  simp only [one_smul]

theorem motivicLocalZetaInv_tateTwist {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (F_even : Matrix ι ι ℂ) (F_odd : Matrix κ κ ℂ) (c X : ℂ) :
    motivicLocalZetaInv F_even F_odd (c * X) =
      motivicLocalZetaInv (c • F_even) (c • F_odd) X := by
  unfold motivicLocalZetaInv glnLocalInvEuler
  rw [smul_smul, smul_smul, mul_comm X c]

/-! ## 3. Tamagawa-Adjusted Deligne Period Rationality -/

/-- Tamagawa-adjusted Deligne special-value ratio combining the rational Deligne period
    `D.normalizedSpecialValue f` with the Smith integral determinant index `S.det.natAbs`. -/
def tamagawaDeligneFactor {Cusp : Type*} {r : ℕ}
    (D : GlobalReductiveAutomorphicDatum Cusp) (f : Cusp)
    {S : Matrix (Fin r) (Fin r) ℤ} (_hS : SmithDecomposition S) : ℝ :=
  D.normalizedSpecialValue f * (S.det.natAbs : ℝ)

theorem tamagawaDeligneFactor_is_rational {Cusp : Type*} {r : ℕ}
    (D : GlobalReductiveAutomorphicDatum Cusp) (f : Cusp)
    {S : Matrix (Fin r) (Fin r) ℤ} (hS : SmithDecomposition S) :
    ∃ q : ℚ, tamagawaDeligneFactor D f hS = (q : ℝ) := by
  obtain ⟨q, hq⟩ := D.normalizedSpecialValue_is_rational f
  refine ⟨q * (S.det.natAbs : ℚ), ?_⟩
  unfold tamagawaDeligneFactor
  rw [hq, Rat.cast_mul, Rat.cast_natCast]

theorem tamagawaDeligneFactor_eq_smith_prod {Cusp : Type*} {r : ℕ}
    (D : GlobalReductiveAutomorphicDatum Cusp) (f : Cusp)
    {S : Matrix (Fin r) (Fin r) ℤ} (hS : SmithDecomposition S) :
    tamagawaDeligneFactor D f hS =
      D.normalizedSpecialValue f * ∏ i : Fin r, ((hS.d i).natAbs : ℝ) := by
  unfold tamagawaDeligneFactor
  rw [smith_det_natAbs hS, Nat.cast_prod]

theorem tamagawaDeligneFactor_unimodular_invariant {Cusp : Type*} {r : ℕ}
    (D : GlobalReductiveAutomorphicDatum Cusp) (f : Cusp)
    {S : Matrix (Fin r) (Fin r) ℤ} (hS : SmithDecomposition S)
    (U V : (Matrix (Fin r) (Fin r) ℤ)ˣ) :
    let S' := U.val * S * V.val
    let hS' : SmithDecomposition S' :=
      ⟨hS.U * U⁻¹, V⁻¹ * hS.V, hS.d, by
        simp only [S', Units.val_mul, Matrix.mul_assoc]
        calc hS.U.val * (U.inv * (U.val * (S * (V.val * (V.inv * hS.V.val)))))
            = hS.U.val * ((U.inv * U.val) * (S * ((V.val * V.inv) * hS.V.val))) := by
              simp only [Matrix.mul_assoc]
          _ = hS.U.val * S * hS.V.val := by
              rw [show U.inv * U.val = (1 : Matrix (Fin r) (Fin r) ℤ) from U.inv_mul,
                show V.val * V.inv = (1 : Matrix (Fin r) (Fin r) ℤ) from V.mul_inv,
                Matrix.one_mul, Matrix.one_mul, Matrix.mul_assoc]
          _ = Matrix.diagonal hS.d := hS.hUV, hS.hdvd⟩
    tamagawaDeligneFactor D f hS' = tamagawaDeligneFactor D f hS := by
  intro S' hS'
  rw [tamagawaDeligneFactor_eq_smith_prod D f hS', tamagawaDeligneFactor_eq_smith_prod D f hS]

end InfoGeometry.Arithmetic.BlochKatoMotivicTamagawaBridge
