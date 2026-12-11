/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Arithmetic.RealDoubledDirichletReadout
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Certified inverses of actual arithmetic readouts on the real doubled carrier

The existing readout is `scalarOp a b = a • 1 + b • clockAxis`, acting on
`DoubledSpace E`. Its multiplication law and both inverse equations are
proved here in real coordinates. For a nonzero coordinate pair the resulting
`Units` value has inverse `scalarOp (a / (a^2+b^2)) (-b / (a^2+b^2))`.

For a nontrivial seed, invertibility is equivalent to nonvanishing of the
actual Mathlib Dirichlet L-value or zeta value. These are value operators;
this file makes no assertion about a Hilbert--Pólya spectrum. The algebraic
inverse is specific to the central real coefficients of this scalar readout,
and is not an inverse formula for arbitrary noncommuting operator coefficients.
-/

noncomputable section

namespace InfoGeometry.Arithmetic.RealDoubledDirichletReadout

open InfoGeometry.Krein

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

@[simp] theorem scalarOp_zero_zero :
    scalarOp (E := E) 0 0 = 0 := by
  apply ContinuousLinearMap.ext
  intro u
  apply DoubledSpace.ext <;> simp [scalarOp]

@[simp] theorem scalarOp_one_zero :
    scalarOp (E := E) 1 0 = 1 := by
  apply ContinuousLinearMap.ext
  intro u
  apply DoubledSpace.ext <;> simp [scalarOp]

/-- Multiplication of the existing real value operators is derived from
their concrete action on both sheets. -/
theorem scalarOp_mul (a b c d : ℝ) :
    scalarOp (E := E) a b * scalarOp c d =
      scalarOp (a * c - b * d) (a * d + b * c) := by
  apply ContinuousLinearMap.ext
  intro u
  change scalarOp a b (scalarOp c d u) =
    scalarOp (a * c - b * d) (a * d + b * c) u
  have hu : to_doubled (WithLp.fst u) (WithLp.snd u) = u := by
    apply DoubledSpace.ext <;> rfl
  rw [← hu]
  simp only [scalarOp_apply]
  apply DoubledSpace.ext <;>
    simp only [fst_to_doubled, snd_to_doubled, smul_sub, smul_add,
      sub_smul, add_smul, smul_smul] <;> abel

/-- Scalar readouts commute with each other inside the ambient endomorphism ring. -/
theorem scalarOp_commute (a b c d : ℝ) :
    Commute (scalarOp (E := E) a b) (scalarOp c d) := by
  change scalarOp (E := E) a b * scalarOp c d = scalarOp c d * scalarOp a b
  rw [scalarOp_mul, scalarOp_mul]
  congr 1 <;> ring

/-- The real inverse denominator vanishes exactly at the zero coordinate pair. -/
theorem scalarOp_denominator_eq_zero_iff (a b : ℝ) :
    a ^ 2 + b ^ 2 = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have ha : a ^ 2 = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb : b ^ 2 = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    exact ⟨sq_eq_zero_iff.mp ha, sq_eq_zero_iff.mp hb⟩
  · rintro ⟨rfl, rfl⟩
    simp

/-- The denominator of the explicit inverse is certified nonzero. -/
theorem scalarOp_denominator_ne_zero (a b : ℝ) (h : a ≠ 0 ∨ b ≠ 0) :
    a ^ 2 + b ^ 2 ≠ 0 := by
  intro hzero
  obtain ⟨ha, hb⟩ := (scalarOp_denominator_eq_zero_iff a b).mp hzero
  exact h.elim (fun h => h ha) (fun h => h hb)

/-- The displayed real formula is a right inverse under the exact nonzero condition. -/
theorem scalarOp_mul_inverseFormula (a b : ℝ) (h : a ≠ 0 ∨ b ≠ 0) :
    scalarOp (E := E) a b *
      scalarOp (a / (a ^ 2 + b ^ 2)) (-b / (a ^ 2 + b ^ 2)) = 1 := by
  have hden := scalarOp_denominator_ne_zero a b h
  rw [scalarOp_mul]
  have hreal : a * (a / (a ^ 2 + b ^ 2)) -
      b * (-b / (a ^ 2 + b ^ 2)) = 1 := by
    field_simp [hden]
    ring
  have himag : a * (-b / (a ^ 2 + b ^ 2)) +
      b * (a / (a ^ 2 + b ^ 2)) = 0 := by ring
  rw [hreal, himag, scalarOp_one_zero]

/-- The same formula is also a left inverse. -/
theorem scalarOp_inverseFormula_mul (a b : ℝ) (h : a ≠ 0 ∨ b ≠ 0) :
    scalarOp (E := E) (a / (a ^ 2 + b ^ 2)) (-b / (a ^ 2 + b ^ 2)) *
      scalarOp a b = 1 := by
  rw [← (scalarOp_commute (E := E) a b (a / (a ^ 2 + b ^ 2))
    (-b / (a ^ 2 + b ^ 2))).eq]
  exact scalarOp_mul_inverseFormula a b h

/-- A constructed Mathlib unit: both inverse equations are proofs, not input fields. -/
def scalarOpUnit (a b : ℝ) (h : a ≠ 0 ∨ b ≠ 0) :
    (DoubledSpace E →L[ℝ] DoubledSpace E)ˣ where
  val := scalarOp a b
  inv := scalarOp (a / (a ^ 2 + b ^ 2)) (-b / (a ^ 2 + b ^ 2))
  val_inv := scalarOp_mul_inverseFormula a b h
  inv_val := scalarOp_inverseFormula_mul a b h

@[simp] theorem scalarOpUnit_val (a b : ℝ) (h : a ≠ 0 ∨ b ≠ 0) :
    (scalarOpUnit (E := E) a b h : DoubledSpace E →L[ℝ] DoubledSpace E) =
      scalarOp a b := rfl

@[simp] theorem scalarOpUnit_inv_val (a b : ℝ) (h : a ≠ 0 ∨ b ≠ 0) :
    Units.val ((scalarOpUnit (E := E) a b h)⁻¹) =
      scalarOp (a / (a ^ 2 + b ^ 2)) (-b / (a ^ 2 + b ^ 2)) := rfl

/-- For a nontrivial seed, every nonzero scalar readout is invertible. This
does not assert that every nonzero continuous linear endomorphism is invertible. -/
theorem scalarOp_isUnit_iff [Nontrivial E] (a b : ℝ) :
    IsUnit (scalarOp (E := E) a b) ↔ a ≠ 0 ∨ b ≠ 0 := by
  constructor
  · intro h
    by_cases ha : a = 0
    · right
      intro hb
      exact h.ne_zero ((scalarOp_eq_zero_iff a b).mpr ⟨ha, hb⟩)
    · exact Or.inl ha
  · intro h
    exact ⟨scalarOpUnit a b h, rfl⟩

theorem scalarOp_isUnit_iff_ne_zero [Nontrivial E] (a b : ℝ) :
    IsUnit (scalarOp (E := E) a b) ↔ scalarOp (E := E) a b ≠ 0 := by
  constructor
  · exact fun h => h.ne_zero
  · intro h
    apply (scalarOp_isUnit_iff a b).mpr
    by_cases ha : a = 0
    · right
      intro hb
      exact h ((scalarOp_eq_zero_iff a b).mpr ⟨ha, hb⟩)
    · exact Or.inl ha

private theorem complex_coordinates_ne_zero (z : ℂ) (h : z ≠ 0) :
    z.re ≠ 0 ∨ z.im ≠ 0 := by
  by_cases hre : z.re = 0
  · right
    intro him
    exact h (Complex.ext hre him)
  · exact Or.inl hre

/-- The actual L-value supplies the two real coefficients of a certified unit. -/
def dirichletReadoutUnit {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (sigma height : ℝ)
    (h : χ.LFunction ⟨sigma, height⟩ ≠ 0) :
    (DoubledSpace E →L[ℝ] DoubledSpace E)ˣ :=
  scalarOpUnit _ _ (complex_coordinates_ne_zero _ h)

@[simp] theorem dirichletReadoutUnit_val {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (sigma height : ℝ)
    (h : χ.LFunction ⟨sigma, height⟩ ≠ 0) :
    (dirichletReadoutUnit (E := E) χ sigma height h :
      DoubledSpace E →L[ℝ] DoubledSpace E) = dirichletReadout χ sigma height := rfl

/-- Invertibility of this real operator is equivalent to actual L-value nonvanishing. -/
theorem dirichletReadout_isUnit_iff [Nontrivial E]
    {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (sigma height : ℝ) :
    IsUnit (dirichletReadout (E := E) χ sigma height) ↔
      χ.LFunction ⟨sigma, height⟩ ≠ 0 := by
  change IsUnit (scalarOp (E := E) _ _) ↔ _
  rw [scalarOp_isUnit_iff_ne_zero]
  exact dirichletReadout_ne_zero_iff χ sigma height

/-- The actual zeta value supplies the two real coefficients of a certified unit. -/
def zetaReadoutUnit (sigma height : ℝ)
    (h : riemannZeta ⟨sigma, height⟩ ≠ 0) :
    (DoubledSpace E →L[ℝ] DoubledSpace E)ˣ :=
  scalarOpUnit _ _ (complex_coordinates_ne_zero _ h)

@[simp] theorem zetaReadoutUnit_val (sigma height : ℝ)
    (h : riemannZeta ⟨sigma, height⟩ ≠ 0) :
    (zetaReadoutUnit (E := E) sigma height h :
      DoubledSpace E →L[ℝ] DoubledSpace E) = zetaReadout sigma height := rfl

theorem zetaReadout_isUnit_iff [Nontrivial E] (sigma height : ℝ) :
    IsUnit (zetaReadout (E := E) sigma height) ↔
      riemannZeta ⟨sigma, height⟩ ≠ 0 := by
  change IsUnit (scalarOp (E := E) _ _) ↔ _
  rw [scalarOp_isUnit_iff_ne_zero]
  exact not_congr (zetaReadout_eq_zero_iff sigma height)

/-- A native Mathlib consequence independent of the optional GRH dependency. -/
theorem zetaReadout_isUnit_of_one_lt [Nontrivial E]
    (sigma height : ℝ) (hs : 1 < sigma) :
    IsUnit (zetaReadout (E := E) sigma height) := by
  apply (zetaReadout_isUnit_iff sigma height).mpr
  exact riemannZeta_ne_zero_of_one_lt_re hs

end InfoGeometry.Arithmetic.RealDoubledDirichletReadout
