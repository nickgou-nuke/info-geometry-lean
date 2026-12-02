import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.LinearAlgebra.Matrix.Hermitian
import InfoGeometry.Algebra.FiniteSpinAlgebra
import InfoGeometry.Canonical.ComplexRiccatiSL2
/-!
# Corrected Apollonius/Riccati coordinate bridge for the Riemann strip

This owner extracts the exact rational identities, global Riccati ODE flow on
`(0, 1)`, and self-adjoint critical-line Rayleigh-quotient realization:

  w(s) = s / (s - 1),   d log w / ds = 1 / (s * (1 - s)),   h(z) = 1/4 - z^2.

Note that whether all nontrivial zeros of the Riemann zeta function lie on the
critical line remains the open Riemann Hypothesis outside this finite module.
-/

noncomputable section

namespace InfoGeometry.Arithmetic.RiemannApolloniusRiccatiBridge

open Complex
open InfoGeometry.Canonical.ComplexRiccatiSL2

/-- Centered coordinate around the functional-equation midpoint. -/
def centered (s : ℂ) : ℂ := s - (1 / 2 : ℂ)

/-- Recover the original Riemann coordinate from the centered coordinate. -/
def uncentered (z : ℂ) : ℂ := z + (1 / 2 : ℂ)

@[simp] theorem uncentered_centered (s : ℂ) :
    uncentered (centered s) = s := by
  simp [uncentered, centered]

@[simp] theorem centered_uncentered (z : ℂ) :
    centered (uncentered z) = z := by
  simp [uncentered, centered]

/-- The reflection involution becomes parity in centered coordinates. -/
theorem centered_reflection (s : ℂ) :
    centered (1 - s) = - centered s := by
  simp [centered]
  ring

/-- The reflection-ratio / Apollonius coordinate with foci 0 and 1. -/
def apolloniusRatio (s : ℂ) : ℂ :=
  s / (s - 1)

/-! The coefficient of the logarithmic dipole one-form
`d log (s / (s - 1))`, on the punctured affine chart. -/
def dipoleFormCoefficient (s : ℂ) : ℂ :=
  1 / (s - 1) - 1 / s

theorem dipoleFormCoefficient_eq_rational (s : ℂ)
    (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    dipoleFormCoefficient s = 1 / (s * (s - 1)) := by
  unfold dipoleFormCoefficient
  field_simp [hs0, sub_ne_zero.mpr hs1]
  ring

theorem dipoleFormCoefficient_residue_numerators :
    (1 - 1 : ℂ) = 0 ∧ ((1 : ℂ) - 0) = 1 := by
  norm_num

/- The dipole coefficient is even under the affine reflection `s ↦ 1 - s`.

This is the algebraic replacement for an orientation statement: it is a
pointwise identity on the punctured affine chart, and does not assert a
contour integral or a global cohomology theorem.
-/
theorem dipoleFormCoefficient_reflection (s : ℂ)
    (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    dipoleFormCoefficient (1 - s) = dipoleFormCoefficient s := by
  unfold dipoleFormCoefficient
  have hs : 1 - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  have hsm1 : (1 - s) - 1 ≠ 0 := by
    intro h
    apply hs0
    have h' : -s = 0 := by
      calc
        -s = (1 - s) - 1 := by ring
        _ = 0 := h
    exact neg_eq_zero.mp h'
  field_simp [hs, hsm1, hs0, sub_ne_zero.mpr hs1]
  ring

/- The reflected pullback of the one-form has the opposite orientation.

Here the factor `-1` is the derivative of `s ↦ 1 - s`; this is a
pointwise pullback identity and does not require a global contour model.
-/
theorem dipoleFormCoefficient_reflected_pullback (s : ℂ)
    (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    - dipoleFormCoefficient (1 - s) = - dipoleFormCoefficient s := by
  rw [dipoleFormCoefficient_reflection s hs0 hs1]

theorem dipoleFormCoefficient_reflected_pullback_eq
    (s : ℂ) (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    (-1 : ℂ) * dipoleFormCoefficient (1 - s) =
      (-1 : ℂ) * dipoleFormCoefficient s := by
  rw [dipoleFormCoefficient_reflection s hs0 hs1]

/- Algebraic local-residue readouts for the two punctures. -/
theorem dipoleFormCoefficient_mul_sub_one (s : ℂ) (hs1 : s ≠ 1) :
    (s - 1) * dipoleFormCoefficient s = 1 - (s - 1) / s := by
  unfold dipoleFormCoefficient
  field_simp [sub_ne_zero.mpr hs1]

theorem dipoleFormCoefficient_mul_at_zero (s : ℂ) (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    s * dipoleFormCoefficient s = s / (s - 1) - 1 := by
  unfold dipoleFormCoefficient
  field_simp [hs0, sub_ne_zero.mpr hs1]

theorem dipoleFormCoefficient_residue_at_zero :
    ∀ s : ℂ, s ≠ 0 → s ≠ 1 →
      s * dipoleFormCoefficient s = s / (s - 1) - 1 := by
  intro s hs0 hs1
  exact dipoleFormCoefficient_mul_at_zero s hs0 hs1

/-- Rational inverse of the Apollonius coordinate. -/
def invApolloniusRatio (w : ℂ) : ℂ :=
  w / (w - 1)

/-- Exact inverse on the affine chart away from the pole `s = 1`. -/
theorem invApolloniusRatio_apolloniusRatio
    (s : ℂ) (hs : s ≠ 1) :
    invApolloniusRatio (apolloniusRatio s) = s := by
  unfold invApolloniusRatio apolloniusRatio
  have hsm1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  field_simp [hsm1]
  ring

/-- Reflection is multiplicative inversion in the ratio coordinate. -/
theorem apolloniusRatio_reflection
    (s : ℂ) (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    apolloniusRatio (1 - s) = (apolloniusRatio s)⁻¹ := by
  unfold apolloniusRatio
  have hs : s ≠ 0 := hs0
  have hsm1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  field_simp [hs, hsm1]
  ring

/-- The affine reflection has the unique fixed point `s = 1/2`. -/
theorem reflection_fixed_iff (s : ℂ) :
    1 - s = s ↔ s = (1 / 2 : ℂ) := by
  constructor
  · intro h
    have h' : s + s = 1 := by
      linear_combination -h
    calc
      s = (s + s) / 2 := by ring
      _ = 1 / 2 := by rw [h']
  · intro h
    subst s
    norm_num

/-- The exact inverse logarithmic transition factor in the original coordinate. -/
def logarithmicScale (s : ℂ) : ℂ :=
  s * (1 - s)

/-- In centered coordinates the scale factor is `1/4 - z^2`. -/
theorem logarithmicScale_centered (s : ℂ) :
    logarithmicScale s = (1 / 4 : ℂ) - centered s ^ 2 := by
  unfold logarithmicScale centered
  ring

/-- The same scale factor expressed directly in centered coordinates. -/
def centeredScale (z : ℂ) : ℂ :=
  (1 / 4 : ℂ) - z ^ 2

@[simp] theorem centeredScale_pos_half :
    centeredScale (1 / 2 : ℂ) = 0 := by
  norm_num [centeredScale]

@[simp] theorem centeredScale_neg_half :
    centeredScale (-1 / 2 : ℂ) = 0 := by
  norm_num [centeredScale]

/-- The only algebraic zeros of the centered scale factor are `±1/2`. -/
theorem centeredScale_eq_zero_iff (z : ℂ) :
    centeredScale z = 0 ↔ z = (1 / 2 : ℂ) ∨ z = (-1 / 2 : ℂ) := by
  unfold centeredScale
  constructor
  · intro h
    have hfac : ((1 / 2 : ℂ) - z) * ((1 / 2 : ℂ) + z) = 0 := by
      calc
        ((1 / 2 : ℂ) - z) * ((1 / 2 : ℂ) + z) = (1 / 4 : ℂ) - z ^ 2 := by ring
        _ = 0 := h
    rcases mul_eq_zero.mp hfac with hminus | hplus
    · left
      exact (sub_eq_zero.mp hminus).symm
    · right
      field_simp at hplus ⊢
      linear_combination hplus
  · rintro (rfl | rfl) <;> norm_num

/-- The centered scale factor is literally an `sl2` Riccati vector field. -/
theorem centeredScale_eq_riccatiField (z : ℂ) :
    centeredScale z = riccatiField 0 (1 / 4 : ℂ) 1 z := by
  simp [centeredScale, riccatiField]

/-- The corresponding traceless `2 x 2` Riccati generator. -/
def apolloniusRiccatiGenerator : M2C :=
  riccatiMatrix 0 (1 / 4 : ℂ) 1

/-- Its determinant is the expected negative quarter. -/
theorem apolloniusRiccatiGenerator_det :
    Matrix.det apolloniusRiccatiGenerator = -(1 / 4 : ℂ) := by
  simp [apolloniusRiccatiGenerator, riccatiMatrix_det]

/-- The generator squares to one quarter of the identity. -/
theorem apolloniusRiccatiGenerator_sq :
    apolloniusRiccatiGenerator * apolloniusRiccatiGenerator =
      (1 / 4 : ℂ) • (1 : M2C) := by
  simpa [apolloniusRiccatiGenerator] using
    (riccatiMatrix_sq (0 : ℂ) (1 / 4 : ℂ) (1 : ℂ))

/-- Master finite packet for the corrected rational/Riccati coordinate layer. -/
theorem apollonius_riccati_packet (s z : ℂ) :
    centered (1 - s) = - centered s ∧
    logarithmicScale s = (1 / 4 : ℂ) - centered s ^ 2 ∧
    centeredScale z = riccatiField 0 (1 / 4 : ℂ) 1 z ∧
    (centeredScale z = 0 ↔ z = (1 / 2 : ℂ) ∨ z = (-1 / 2 : ℂ)) :=
  ⟨centered_reflection s,
    logarithmicScale_centered s,
    centeredScale_eq_riccatiField z,
    centeredScale_eq_zero_iff z⟩

/-! ## Global Riccati ODE flow and finite self-adjoint critical-line realization -/

/-- Exact global solution of the logistic/Riccati ODE `s'(t) = s(t) (1 - s(t))` on `(0, 1)`. -/
def apolloniusFlow (t : ℝ) (s₀ : ℝ) : ℝ :=
  (s₀ * Real.exp t) / (s₀ * Real.exp t + (1 - s₀))

theorem apolloniusFlow_denom_pos (t : ℝ) {s₀ : ℝ} (hs₀ : s₀ ∈ Set.Ioo (0 : ℝ) 1) :
    0 < s₀ * Real.exp t + (1 - s₀) := by
  have h1 : 0 < s₀ * Real.exp t := mul_pos hs₀.1 (Real.exp_pos t)
  have h2 : 0 < 1 - s₀ := sub_pos.mpr hs₀.2
  linarith

theorem apolloniusFlow_mem_Ioo (t : ℝ) {s₀ : ℝ} (hs₀ : s₀ ∈ Set.Ioo (0 : ℝ) 1) :
    apolloniusFlow t s₀ ∈ Set.Ioo (0 : ℝ) 1 := by
  have hden : 0 < s₀ * Real.exp t + (1 - s₀) := apolloniusFlow_denom_pos t hs₀
  have hnum : 0 < s₀ * Real.exp t := mul_pos hs₀.1 (Real.exp_pos t)
  have h1m : 0 < 1 - s₀ := sub_pos.mpr hs₀.2
  refine ⟨div_pos hnum hden, ?_⟩
  change (s₀ * Real.exp t) / (s₀ * Real.exp t + (1 - s₀)) < 1
  rw [div_lt_one hden]
  linarith

@[simp] theorem apolloniusFlow_zero (s₀ : ℝ) :
    apolloniusFlow 0 s₀ = s₀ := by
  simp [apolloniusFlow]

theorem apolloniusFlow_add (t₁ t₂ : ℝ) {s₀ : ℝ} (hs₀ : s₀ ∈ Set.Ioo (0 : ℝ) 1) :
    apolloniusFlow (t₁ + t₂) s₀ = apolloniusFlow t₁ (apolloniusFlow t₂ s₀) := by
  have hden₂ : 0 < s₀ * Real.exp t₂ + (1 - s₀) := apolloniusFlow_denom_pos t₂ hs₀
  have hmem₂ := apolloniusFlow_mem_Ioo t₂ hs₀
  have hden₁ : 0 < apolloniusFlow t₂ s₀ * Real.exp t₁ + (1 - apolloniusFlow t₂ s₀) :=
    apolloniusFlow_denom_pos t₁ hmem₂
  have hden₁₂ : 0 < s₀ * Real.exp (t₁ + t₂) + (1 - s₀) := apolloniusFlow_denom_pos (t₁ + t₂) hs₀
  unfold apolloniusFlow
  rw [Real.exp_add]
  field_simp [hden₂.ne', hden₁₂.ne']
  ring

/-- Global ODE witness: `d/dt (apolloniusFlow t s₀) = apolloniusFlow t s₀ * (1 - apolloniusFlow t s₀)`. -/
theorem hasDerivAt_apolloniusFlow (t : ℝ) {s₀ : ℝ} (hs₀ : s₀ ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun τ => apolloniusFlow τ s₀)
      (apolloniusFlow t s₀ * (1 - apolloniusFlow t s₀)) t := by
  have hnum : HasDerivAt (fun τ => s₀ * Real.exp τ) (s₀ * Real.exp t) t :=
    (Real.hasDerivAt_exp t).const_mul s₀
  have hden_deriv : HasDerivAt (fun τ => s₀ * Real.exp τ + (1 - s₀)) (s₀ * Real.exp t) t := by
    exact hnum.add_const (1 - s₀)
  have hden_ne : s₀ * Real.exp t + (1 - s₀) ≠ 0 := (apolloniusFlow_denom_pos t hs₀).ne'
  have hquot := hnum.div hden_deriv hden_ne
  convert hquot using 1
  · funext τ
    simp [apolloniusFlow, div_eq_mul_inv, add_comm]
  · unfold apolloniusFlow
    field_simp [hden_ne]

/-- Shifted skew-Hermitian operator `1/2 I + i H` whose Rayleigh quotients lie strictly on `Re = 1/2`. -/
def criticalLineOp {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  ((1 / 2 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) + Complex.I • H

/-- For any finite-dimensional Hermitian matrix `H` and unit state `ψ† ⬝ᵥ ψ = 1`,
the Rayleigh expectation of `1/2 + i H` has real part identically equal to `1/2`. -/
theorem criticalLineOp_real_rayleigh_on_critical_line {n : ℕ}
    {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian)
    {ψ : Fin n → ℂ} (hunit : dotProduct (star ψ) ψ = 1) :
    (dotProduct (star ψ) ((criticalLineOp H).mulVec ψ)).re = (1 / 2 : ℝ) := by
  have hreal_H : (dotProduct (star ψ) (H.mulVec ψ)).im = 0 := by
    have hconj : star (dotProduct (star ψ) (H.mulVec ψ)) = dotProduct (star ψ) (H.mulVec ψ) :=
      hH.star_dotProduct_mulVec_comm ψ ψ
    have him := congrArg Complex.im hconj
    change -(dotProduct (star ψ) (H.mulVec ψ)).im = (dotProduct (star ψ) (H.mulVec ψ)).im at him
    linarith
  unfold criticalLineOp
  rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, dotProduct_smul, dotProduct_smul, hunit, smul_eq_mul, smul_eq_mul,
    mul_one, Complex.add_re]
  simp [hreal_H]

end InfoGeometry.Arithmetic.RiemannApolloniusRiccatiBridge

end noncomputable section
