/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.SouriauWeylContactMetriplectic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Souriau–Weyl–Contact–Metriplectic Finite Matrix Witnesses

Concrete `Fin 2` (`p = ![1/3, 2/3]` and uniform equilibrium `p = ![1/2, 1/2]`) and
`Fin 3` (`p = ![1/2, 1/3, 1/6]`) witnesses verifying:
1. Non-commuting `H, F` with exact energy conservation `Ḣ = 0`, strict entropy production
   `Ṡ = γ ‖Ξ_ρ‖_{g_ρ}^2 > 0` away from equilibrium (`p = ![1/3, 2/3]` and `![1/2, 1/3, 1/6]`),
   and equilibrium vanishing `Ṡ = 0` at `p = ![1/2, 1/2]`.
2. Non-vanishing Souriau–Poisson / contact differential `contactDifferential` on off-diagonal
   matrix units `E₀₁, E₁₀ ∈ ker (contactForm ρ)` (`souriauPoisson rho E₀₁ E₁₀ ≠ 0`).
3. Trap T16 non-commutativity witnesses in `Matrix (Fin 2) (Fin 2) ℝ` and `Matrix (Fin 3) (Fin 3) ℝ`.
-/

set_option autoImplicit false

namespace InfoGeometry.Physics.SouriauWeylContactMetriplecticWitness

open KuboMoriBogoliubov
open InfoGeometry.Canonical.CoarseGrainedOrbitFibration
open InfoGeometry.Canonical.SouriauBKMPeirceReduction
open InfoGeometry.Canonical.SouriauWeylEntropodynamics
open InfoGeometry.Canonical.EntropodynamicThreeWaySplit
open InfoGeometry.Canonical.SouriauWeylContactMetriplectic

noncomputable section

section Fin2Witness

/-- Non-equilibrium faithful `Fin 2` state `ρ₂ = diag(1/3, 2/3)`. -/
def rho2 : FaithfulDensityState (Fin 2) where
  eigenvalues := ![1 / 3, 2 / 3]
  p_pos i := by fin_cases i <;> norm_num
  p_sum := by
    simp [Fin.sum_univ_two]
    norm_num

/-- Uniform equilibrium faithful `Fin 2` state `ρ₂,eq = diag(1/2, 1/2)`. -/
def rho2Eq : FaithfulDensityState (Fin 2) where
  eigenvalues := ![1 / 2, 1 / 2]
  p_pos i := by fin_cases i <;> norm_num
  p_sum := by
    simp [Fin.sum_univ_two]
    norm_num

/-- Off-diagonal symmetric `2 × 2` Hamiltonian observable `H₂ = E₀₁ + E₁₀`. -/
def H2 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

/-- Diagonal `2 × 2` observable `F₂ = diag(1, -1)` non-commuting with `H₂`. -/
def F2 : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]

/-- Upper off-diagonal `2 × 2` matrix unit `E₀₁`. -/
def E01_2 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]

/-- Lower off-diagonal `2 × 2` matrix unit `E₁₀`. -/
def E10_2 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 1, 0]

theorem H2_F2_noncomm : H2 * F2 ≠ F2 * H2 := by
  intro h
  have h01 := congr_fun (congr_fun h 0) 1
  simp [H2, F2, Matrix.mul_apply, Fin.sum_univ_two] at h01
  norm_num at h01

theorem H2_meanScore_rho2 : meanScore rho2 H2 = 0 := by
  unfold meanScore
  rw [rho2.bkmBilinForm_one_left]
  simp [H2, Fin.sum_univ_two]

theorem H2_iso_rho2 : entropyDifferential rho2 (kuboResponse rho2 H2) = 0 := by
  unfold entropyDifferential
  simp [kuboResponse, H2, Fin.sum_univ_two]

/-- Concrete `Fin 2` non-equilibrium witness (`p = ![1/3, 2/3]`):
`H₂` and `F₂` do not commute, `Ḣ = 0`, and `Ṡ = γ ‖Ξ_ρ‖_{g_ρ}^2 > 0` for any `γ > 0`. -/
theorem fin2_nonequilibrium_metriplectic_witness (γ : ℝ) (hγ : 0 < γ) :
    H2 * F2 ≠ F2 * H2 ∧
    (souriauWeylMetriplecticSystem rho2 H2 γ hγ.le).poisson H2 H2 +
      (souriauWeylMetriplecticSystem rho2 H2 γ hγ.le).metric H2 (modularScore rho2) = 0 ∧
    (souriauWeylMetriplecticSystem rho2 H2 γ hγ.le).poisson (modularScore rho2) H2 +
        (souriauWeylMetriplecticSystem rho2 H2 γ hγ.le).metric
          (modularScore rho2) (modularScore rho2) =
      γ * densityMetric rho2 (entropyGradient rho2) (entropyGradient rho2) ∧
    0 < (souriauWeylMetriplecticSystem rho2 H2 γ hγ.le).poisson (modularScore rho2) H2 +
        (souriauWeylMetriplecticSystem rho2 H2 γ hγ.le).metric
          (modularScore rho2) (modularScore rho2) := by
  have hiso := souriauWeylMetriplectic_entropy_production_of_iso rho2 H2 γ hγ.le
    H2_meanScore_rho2 H2_iso_rho2
  have hne : rho2.eigenvalues 0 ≠ rho2.eigenvalues 1 := by
    simp [rho2]
    norm_num
  refine ⟨H2_F2_noncomm,
    souriauWeylMetriplectic_energy_conservation rho2 H2 γ hγ.le,
    hiso.1,
    hiso.2.2.mpr ⟨hγ, 0, 1, hne⟩⟩

/-- Concrete `Fin 2` uniform equilibrium witness (`p = ![1/2, 1/2]`):
`Ξ_ρ = 0`, `Ṡ = 0` for any `H` and `γ ≥ 0`, and the radial component vanishes. -/
theorem fin2_equilibrium_vanishing_witness (H ρ_dot : Matrix (Fin 2) (Fin 2) ℝ)
    (γ : ℝ) (hγ : 0 ≤ γ) :
    entropyGradient rho2Eq = 0 ∧
    (souriauWeylMetriplecticSystem rho2Eq H γ hγ).poisson (modularScore rho2Eq) H +
        (souriauWeylMetriplecticSystem rho2Eq H γ hγ).metric
          (modularScore rho2Eq) (modularScore rho2Eq) = 0 ∧
    radialPart rho2Eq ρ_dot = 0 := by
  have hconst : ∀ i j : Fin 2, rho2Eq.eigenvalues i = rho2Eq.eigenvalues j := by
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  have hgrad : entropyGradient rho2Eq = 0 := (gradient_zero_iff_constant rho2Eq).mpr hconst
  obtain ⟨hprod, _⟩ := souriauWeylMetriplectic_entropy_production rho2Eq H γ hγ
  have hzero : (souriauWeylMetriplecticSystem rho2Eq H γ hγ).poisson (modularScore rho2Eq) H +
      (souriauWeylMetriplecticSystem rho2Eq H γ hγ).metric
        (modularScore rho2Eq) (modularScore rho2Eq) = 0 := by
    rw [hprod]
    unfold energyOrthogProj
    dsimp only
    split_ifs <;> simp [hgrad, metric_symm rho2Eq 0, metric_zero_right]
  exact ⟨hgrad, hzero, radial_zero_at_equilibrium rho2Eq hconst ρ_dot⟩

/-- Concrete `Fin 2` contact non-degeneracy witness:
`E₀₁, E₁₀ ∈ ker (contactForm ρ₂)` and `contactDifferential rho2 (0, E₀₁) (0, E₁₀) = -1/3 ≠ 0`. -/
theorem fin2_contact_nonvanishing_witness :
    contactForm rho2.densityMatrix (0, E01_2) = 0 ∧
    contactForm rho2.densityMatrix (0, E10_2) = 0 ∧
    contactDifferential rho2 (0, E01_2) (0, E10_2) = -(1 / 3) ∧
    contactDifferential rho2 (0, E01_2) (0, E10_2) ≠ 0 ∧
    souriauPoisson rho2 E01_2 E10_2 ≠ 0 := by
  have hc1 : contactForm rho2.densityMatrix (0, E01_2) = 0 := by
    simp [contactForm, FaithfulDensityState.densityMatrix, rho2, E01_2,
      Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
  have hc2 : contactForm rho2.densityMatrix (0, E10_2) = 0 := by
    simp [contactForm, FaithfulDensityState.densityMatrix, rho2, E10_2,
      Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
  have hd : contactDifferential rho2 (0, E01_2) (0, E10_2) = -(1 / 3) := by
    simp [contactDifferential, souriauPoisson, FaithfulDensityState.densityMatrix,
      rho2, E01_2, E10_2, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hd_ne : contactDifferential rho2 (0, E01_2) (0, E10_2) ≠ 0 := by
    rw [hd]
    norm_num
  exact ⟨hc1, hc2, hd, hd_ne, hd_ne⟩

end Fin2Witness

section Fin3Witness

/-- Non-equilibrium faithful `Fin 3` state `ρ₃ = diag(1/2, 1/3, 1/6)`. -/
def rho3 : FaithfulDensityState (Fin 3) where
  eigenvalues := ![1 / 2, 1 / 3, 1 / 6]
  p_pos i := by fin_cases i <;> norm_num
  p_sum := by
    simp [Fin.sum_univ_three]
    norm_num

/-- Off-diagonal symmetric `3 × 3` Hamiltonian observable `H₃ = E₀₁ + E₁₀`. -/
def H3 : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 1, 0, 0; 0, 0, 0]

/-- Diagonal `3 × 3` observable `F₃ = diag(1, -1, 0)` non-commuting with `H₃`. -/
def F3 : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, -1, 0; 0, 0, 0]

/-- Upper off-diagonal `3 × 3` matrix unit `E₀₁`. -/
def E01_3 : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 0, 0, 0; 0, 0, 0]

/-- Lower off-diagonal `3 × 3` matrix unit `E₁₀`. -/
def E10_3 : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 0; 1, 0, 0; 0, 0, 0]

theorem H3_F3_noncomm : H3 * F3 ≠ F3 * H3 := by
  intro h
  have h01 := congr_fun (congr_fun h 0) 1
  simp [H3, F3, Matrix.mul_apply, Fin.sum_univ_three] at h01
  norm_num at h01

theorem H3_meanScore_rho3 : meanScore rho3 H3 = 0 := by
  unfold meanScore
  rw [rho3.bkmBilinForm_one_left]
  simp [H3, Fin.sum_univ_three]

theorem H3_iso_rho3 : entropyDifferential rho3 (kuboResponse rho3 H3) = 0 := by
  unfold entropyDifferential
  simp [kuboResponse, H3, Fin.sum_univ_three]

/-- Concrete `Fin 3` non-equilibrium witness (`p = ![1/2, 1/3, 1/6]`):
`H₃` and `F₃` do not commute, `Ḣ = 0`, and `Ṡ = γ ‖Ξ_ρ‖_{g_ρ}^2 > 0` for any `γ > 0`. -/
theorem fin3_nonequilibrium_metriplectic_witness (γ : ℝ) (hγ : 0 < γ) :
    H3 * F3 ≠ F3 * H3 ∧
    (souriauWeylMetriplecticSystem rho3 H3 γ hγ.le).poisson H3 H3 +
      (souriauWeylMetriplecticSystem rho3 H3 γ hγ.le).metric H3 (modularScore rho3) = 0 ∧
    (souriauWeylMetriplecticSystem rho3 H3 γ hγ.le).poisson (modularScore rho3) H3 +
        (souriauWeylMetriplecticSystem rho3 H3 γ hγ.le).metric
          (modularScore rho3) (modularScore rho3) =
      γ * densityMetric rho3 (entropyGradient rho3) (entropyGradient rho3) ∧
    0 < (souriauWeylMetriplecticSystem rho3 H3 γ hγ.le).poisson (modularScore rho3) H3 +
        (souriauWeylMetriplecticSystem rho3 H3 γ hγ.le).metric
          (modularScore rho3) (modularScore rho3) := by
  have hiso := souriauWeylMetriplectic_entropy_production_of_iso rho3 H3 γ hγ.le
    H3_meanScore_rho3 H3_iso_rho3
  have hne : rho3.eigenvalues 0 ≠ rho3.eigenvalues 1 := by
    simp [rho3]
  refine ⟨H3_F3_noncomm,
    souriauWeylMetriplectic_energy_conservation rho3 H3 γ hγ.le,
    hiso.1,
    hiso.2.2.mpr ⟨hγ, 0, 1, hne⟩⟩

/-- Concrete `Fin 3` contact non-degeneracy witness:
`E₀₁, E₁₀ ∈ ker (contactForm ρ₃)` and `contactDifferential rho3 (0, E₀₁) (0, E₁₀) = 1/6 ≠ 0`. -/
theorem fin3_contact_nonvanishing_witness :
    contactForm rho3.densityMatrix (0, E01_3) = 0 ∧
    contactForm rho3.densityMatrix (0, E10_3) = 0 ∧
    contactDifferential rho3 (0, E01_3) (0, E10_3) = 1 / 6 ∧
    contactDifferential rho3 (0, E01_3) (0, E10_3) ≠ 0 ∧
    souriauPoisson rho3 E01_3 E10_3 ≠ 0 := by
  have hc1 : contactForm rho3.densityMatrix (0, E01_3) = 0 := by
    simp [contactForm, FaithfulDensityState.densityMatrix, rho3, E01_3,
      Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three]
  have hc2 : contactForm rho3.densityMatrix (0, E10_3) = 0 := by
    simp [contactForm, FaithfulDensityState.densityMatrix, rho3, E10_3,
      Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three]
  have hd : contactDifferential rho3 (0, E01_3) (0, E10_3) = 1 / 6 := by
    simp [contactDifferential, souriauPoisson, FaithfulDensityState.densityMatrix,
      rho3, E01_3, E10_3, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three]
    norm_num
  have hd_ne : contactDifferential rho3 (0, E01_3) (0, E10_3) ≠ 0 := by
    rw [hd]
    norm_num
  exact ⟨hc1, hc2, hd, hd_ne, hd_ne⟩

/-- Concrete `Fin 3` dynamical 3-way metriplectic decomposition witness:
`ρ_dot = (E₀₁ + E₁₀) + Ξ_ρ` has `Tr(ρ_dot) = 0`, nontrivial orbit generator,
`radialCoefficient = 1 > 0`, and strictly positive entropy production `Ṡ > 0`. -/
theorem fin3_dynamical_three_way_witness :
    let ρ_dot := E01_3 + E10_3 + entropyGradient rho3
    Matrix.trace ρ_dot = 0 ∧
    orbitPart rho3.eigenvalues ρ_dot ≠ 0 ∧
    radialCoefficient rho3 ρ_dot = 1 ∧
    0 < entropyDifferential rho3 ρ_dot := by
  dsimp only
  have htr : Matrix.trace (E01_3 + E10_3 + entropyGradient rho3) = 0 := by
    rw [Matrix.trace_add, Matrix.trace_add, gradient_trace_zero]
    simp [E01_3, E10_3, Matrix.trace, Fin.sum_univ_three]
  have horb : orbitPart rho3.eigenvalues (E01_3 + E10_3 + entropyGradient rho3) ≠ 0 := by
    intro h
    have h01 := congr_fun (congr_fun h 0) 1
    simp [orbitPart, centralizerPart, rho3, E01_3, E10_3, gradient_diagonal] at h01
  have hne : rho3.eigenvalues 0 ≠ rho3.eigenvalues 1 := by
    simp [rho3]
  have hgrad_ne : entropyGradient rho3 ≠ 0 := by
    intro hzero
    exact hne ((gradient_zero_iff_constant rho3).mp hzero 0 1)
  have horth : densityMetric rho3 (E01_3 + E10_3) (entropyGradient rho3) = 0 := by
    unfold densityMetric
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    by_cases hij : i = j
    · subst hij
      simp [E01_3, E10_3]
      fin_cases i <;> simp
    · simp [gradient_diagonal, Ne.symm hij]
  have hcoeff : radialCoefficient rho3 (E01_3 + E10_3 + entropyGradient rho3) = 1 := by
    unfold radialCoefficient
    rw [ite_eq_right hgrad_ne]
    have hadd : densityMetric rho3 (E01_3 + E10_3 + entropyGradient rho3) (entropyGradient rho3) =
        densityMetric rho3 (entropyGradient rho3) (entropyGradient rho3) := by
      rw [metric_symm, metric_add_right, metric_symm rho3 (entropyGradient rho3) (E01_3 + E10_3),
        horth, zero_add]
    rw [hadd, div_self (densityMetric_strict rho3 _ hgrad_ne).ne']
  have hdyn := dynamical_three_way_metriplectic_decomposition rho3
    (E01_3 + E10_3 + entropyGradient rho3) htr
  have hpos : 0 < entropyDifferential rho3 (E01_3 + E10_3 + entropyGradient rho3) :=
    hdyn.2.2.2.2.2.2.2.2.1 (by rw [hcoeff]; exact zero_lt_one) ⟨0, 1, hne⟩
  exact ⟨htr, horb, hcoeff, hpos⟩

end Fin3Witness

section NoncommutativityWitnesses

/-- Closed `2 × 2` real matrix non-commutativity witness (Trap T16). -/
theorem witness_matrix2_noncomm :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A :=
  ⟨H2, F2, H2_F2_noncomm⟩

/-- Closed `3 × 3` real matrix non-commutativity witness matching `Fin 3` dimension (Trap T16). -/
theorem witness_matrix3_noncomm :
    ∃ A B : Matrix (Fin 3) (Fin 3) ℝ, A * B ≠ B * A :=
  ⟨H3, F3, H3_F3_noncomm⟩

end NoncommutativityWitnesses

end

end InfoGeometry.Physics.SouriauWeylContactMetriplecticWitness
