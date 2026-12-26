/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Krein.BenderMannheimPTPaisUhlenbeckResonance
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic

/-!
# Finite pseudo-unitary evolution

Algebraic and matrix-exponential statements motivated by Mannheim,
*Time Advance and Probability Conservation in PT-Symmetric Quantum
Mechanics*, §§II–III. The conserved form may be indefinite. A conserved
form alone does not give a positive probability norm.
-/

noncomputable section

namespace InfoGeometry.Krein.MannheimPseudoUnitaryFlow

open scoped Matrix.Norms.Operator
open NormedSpace Matrix
open InfoGeometry.Krein.BenderMannheimPTPaisUhlenbeckResonance

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Pseudo-Hermiticity intertwines the exponential flow with its adjoint.
The scalar in the exponent is required to be purely imaginary. -/
theorem exp_pseudoUnitary
    (H V : Matrix n n ℂ) (h : Hᴴ * V = V * H)
    (z : ℂ) (hz : star z = -z) :
    (exp (z • H))ᴴ * V * exp (z • H) = V := by
  have hs : SemiconjBy V ((-z) • H) ((-z) • Hᴴ) := by
    change V * ((-z) • H) = ((-z) • Hᴴ) * V
    simpa only [mul_smul_comm, smul_mul_assoc] using
      congrArg (fun X : Matrix n n ℂ => (-z) • X) h.symm
  have hstar : (z • H)ᴴ = (-z) • Hᴴ := by
    rw [Matrix.conjTranspose_smul, hz]
  rw [← Matrix.exp_conjTranspose, hstar]
  calc
    exp ((-z) • Hᴴ) * V * exp (z • H) =
        V * exp ((-z) • H) * exp (z • H) := by
          exact congrArg (fun x : Matrix n n ℂ => x * exp (z • H)) hs.exp_right.eq.symm
    _ = V := by
      rw [mul_assoc, ← Matrix.exp_add_of_commute _ _
        (((Commute.refl H).smul_left (-z)).smul_right z)]
      simp

/-- Schrödinger evolution with `ℏ = 1` preserves the given metric. -/
theorem schrodinger_metric
    (H V : Matrix n n ℂ) (h : Hᴴ * V = V * H) (t : ℝ) :
    (exp (((-Complex.I) * (t : ℂ)) • H))ᴴ * V *
      exp (((-Complex.I) * (t : ℂ)) • H) = V := by
  apply exp_pseudoUnitary H V h
  simp

omit [DecidableEq n] in
/-- A nonzero diagonal pairing of an eigenvector forces its eigenvalue
to be real. No positivity assumption is needed. -/
theorem eigenvalue_real_of_nonnull
    (H V : Matrix n n ℂ) (h : Hᴴ * V = V * H)
    (v : n → ℂ) (E : ℂ) (hv : H *ᵥ v = E • v)
    (hn : dotProduct (star v) (V *ᵥ v) ≠ 0) : star E = E := by
  have he : star E * dotProduct (star v) (V *ᵥ v) =
      E * dotProduct (star v) (V *ᵥ v) := by
    calc
      star E * dotProduct (star v) (V *ᵥ v) =
          dotProduct (star (H *ᵥ v)) (V *ᵥ v) := by
            simp [hv, star_smul, smul_dotProduct]
      _ = dotProduct (star v) ((Hᴴ * V) *ᵥ v) := by
            have hvec : star (H *ᵥ v) = Matrix.vecMul (star v) Hᴴ := by
              ext j
              simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, mul_comm]
            rw [hvec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec]
      _ = E * dotProduct (star v) (V *ᵥ v) := by
            rw [h, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul,
              dotProduct_smul]
            rfl
  exact mul_right_cancel₀ hn he

/-- Closed `M₂(ℂ)` matrix non-commutativity witness reused from
`BenderMannheimPTPaisUhlenbeckResonance`. -/
theorem matrix2_noncommutative :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A :=
  pt_matrix2_noncommutative

/-- The two-state Hamiltonian in Mannheim's equation (3.1). -/
def model (s : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1 + Complex.I, (s : ℂ); (s : ℂ), 1 - Complex.I]

/-- The exchange matrix defines a nondegenerate indefinite form, reusing `pauliX2`. -/
abbrev exchange : Matrix (Fin 2) (Fin 2) ℂ := pauliX2

theorem exchange_sq : exchange ^ 2 = 1 := by
  rw [pow_two]
  exact pauliX2_sq

theorem model_pseudoHermitian (s : ℝ) :
    (model s)ᴴ * exchange = exchange * model s := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [model, exchange, pauliX2, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, map_add, sub_eq_add_neg]

theorem model_isPseudoHermitian (s : ℝ) :
    IsPseudoHermitian exchange (model s) :=
  model_pseudoHermitian s

/-- The model's actual exponential preserves the exchange pairing. -/
theorem model_flow (s t : ℝ) :
    (exp (((-Complex.I) * (t : ℂ)) • model s))ᴴ * exchange *
      exp (((-Complex.I) * (t : ℂ)) • model s) = exchange :=
  schrodinger_metric _ _ (model_pseudoHermitian s) t

/-- The traceless part squares to the discriminant of the model. -/
theorem model_shift_sq (s : ℝ) :
    (model s - 1) ^ 2 = ((s ^ 2 - 1 : ℝ) : ℂ) • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [model, pow_two, Matrix.mul_apply, Matrix.one_apply,
      Fin.sum_univ_two] <;> ring_nf

/-- At the exceptional point the shifted Hamiltonian is nilpotent. -/
theorem model_exceptional_sq : (model 1 - 1) ^ 2 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [model, pow_two, Matrix.mul_apply, Matrix.one_apply,
      Fin.sum_univ_two, Complex.I_mul_I]

theorem model_exceptional_nonzero : model 1 - 1 ≠ 0 := by
  intro h
  have hh := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 0 1) h
  norm_num [model, Matrix.one_apply] at hh

/-- The derivative of the continuous resonance phase is Lorentzian. -/
theorem resonance_phase_deriv (E E₀ Γ : ℝ) (hΓ : 0 < Γ) :
    HasDerivAt (fun x : ℝ => Real.arctan ((x - E₀) / Γ))
      (Γ / ((E - E₀) ^ 2 + Γ ^ 2)) E := by
  have hd := (Real.hasDerivAt_arctan ((E - E₀) / Γ)).comp E
    (((hasDerivAt_id E).sub_const E₀).div_const Γ)
  have he : 1 / (1 + ((E - E₀) / Γ) ^ 2) * (1 / Γ) =
      Γ / ((E - E₀) ^ 2 + Γ ^ 2) := by
    have hg : Γ ≠ 0 := ne_of_gt hΓ
    have hs : (E - E₀) ^ 2 + Γ ^ 2 ≠ 0 := ne_of_gt (by positivity)
    field_simp
    ring
  simpa only [Function.comp_def, id_eq, he] using hd

/-- Opposite phase branches give opposite time shifts in units of ℏ. -/
theorem opposite_resonance_shifts (E E₀ Γ ℏ : ℝ) (hΓ : 0 < Γ) :
    HasDerivAt (fun x : ℝ => ℏ * Real.arctan ((x - E₀) / Γ))
      (ℏ * Γ / ((E - E₀) ^ 2 + Γ ^ 2)) E ∧
    HasDerivAt (fun x : ℝ => -(ℏ * Real.arctan ((x - E₀) / Γ)))
      (-(ℏ * Γ / ((E - E₀) ^ 2 + Γ ^ 2))) E := by
  have hd := (resonance_phase_deriv E E₀ Γ hΓ).const_mul ℏ
  have he : ℏ * (Γ / ((E - E₀) ^ 2 + Γ ^ 2)) =
      ℏ * Γ / ((E - E₀) ^ 2 + Γ ^ 2) := by ring
  have hp := he ▸ hd
  refine ⟨hp, ?_⟩
  convert hp.neg using 1

end InfoGeometry.Krein.MannheimPseudoUnitaryFlow
