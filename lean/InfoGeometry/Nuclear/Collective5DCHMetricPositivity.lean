/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 5D Collective Hamiltonian (5DCH) Metric Positivity & Pauli–Podolsky Volume Density

Formalizes the strict positivity and geometric well-posedness of the 5-dimensional Bohr/Quadrupole
Collective Hamiltonian (5DCH) metric on the open triaxial sextant `β₂ > 0, 0 < γ < π / 3`:

1. **Bohr / Inglis–Belyaev Moments of Inertia `𝒥_k > 0`**:
   - `bohrInertia β₂ B γ k = 4 β₂² B sin²(γ - 2π k / 3)` (`k = 1, 2, 3`) is strictly positive
     for all `β₂ > 0`, `B > 0`, and `0 < γ < π / 3`.
   - Proves the exact trigonometric product identity
     `sin(γ - 2π/3) * sin(γ - 4π/3) * sin γ = -(1/4) * sin(3γ)`.
2. **Sylvester Vibrational Mass Positive-Definiteness & Covariant Inverse Tensor**:
   - Given `B_bb > 0` and `D = B_bb * B_gg - B_bg² > 0`, proves `B_gg > 0`,
     `det g_vib = β₂² * D > 0`, and strict quadratic form positivity
     `B_bb v₁² + 2 B_bg v₁ v₂ + B_gg v₂² > 0` and inverse-mass positivity
     `vᵀ B_vib⁻¹ v > 0` for `(v₁, v₂) ≠ (0, 0)`.
3. **Inglis–Belyaev Cranking Sum Positivity**:
   - Proves nonnegativity and strict positivity of the cranking inertia
     `𝒥_IB = 2 ∑_{μ,ν} |M_{μν}|² / (E_μ + E_ν)` when `E_μ > 0` and some `M_{μ₀ν₀} ≠ 0`,
     and positive semidefiniteness of the `2 × 2` Inglis–Belyaev moment tensor `ℳ_{(n),αβ}`.
4. **Pauli–Podolsky 5D Volume Density Positivity**:
   - Proves `w(β₂, γ) = β₂ √D √(𝒥₁ 𝒥₂ 𝒥₃) > 0` on `β₂ > 0, 0 < γ < π/3`, and establishes the
     exact identity `w = 2 β₂⁴ sin(3γ) √(D B₁ B₂ B₃)`.
-/

set_option autoImplicit false

namespace InfoGeometry.Nuclear.Collective5DCHMetricPositivity

noncomputable section

section BohrMomentsOfInertia

/-- Bohr rotational moment of inertia `𝒥_κ = 4 β₂² B_κ sin²(γ - 2π κ / 3)`. -/
def bohrInertia (β₂ B angle : ℝ) : ℝ :=
  4 * β₂ ^ 2 * B * (Real.sin angle) ^ 2

theorem sin_pos_on_sextant {γ : ℝ} (hγ0 : 0 < γ) (hγpi : γ < Real.pi / 3) :
    0 < Real.sin γ :=
  Real.sin_pos_of_pos_of_lt_pi hγ0 (lt_trans hγpi (by linarith [Real.pi_pos]))

theorem sin_sub_two_pi_div_three_neg_on_sextant {γ : ℝ} (hγ0 : 0 < γ) (hγpi : γ < Real.pi / 3) :
    Real.sin (γ - 2 * Real.pi / 3) < 0 := by
  refine Real.sin_neg_of_neg_of_neg_pi_lt ?_ ?_
  · linarith [hγpi, Real.pi_pos]
  · linarith [hγ0, Real.pi_pos]

theorem sin_sub_four_pi_div_three_pos_on_sextant {γ : ℝ} (hγ0 : 0 < γ) (hγpi : γ < Real.pi / 3) :
    0 < Real.sin (γ - 4 * Real.pi / 3) := by
  have hshift : γ - 4 * Real.pi / 3 = (γ + 2 * Real.pi / 3) - 2 * Real.pi := by ring
  rw [hshift, Real.sin_sub_two_pi]
  refine Real.sin_pos_of_pos_of_lt_pi ?_ ?_
  · linarith [hγ0, Real.pi_pos]
  · linarith [hγpi, Real.pi_pos]

theorem bohrInertia_pos {β₂ B angle : ℝ}
    (hβ : 0 < β₂) (hB : 0 < B) (hsin : Real.sin angle ≠ 0) :
    0 < bohrInertia β₂ B angle := by
  unfold bohrInertia
  have hsq : 0 < (Real.sin angle) ^ 2 := sq_pos_of_ne_zero hsin
  exact mul_pos (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hβ)) hB) hsq

/-- All three triaxial Bohr moments of inertia `𝒥₁, 𝒥₂, 𝒥₃` are strictly positive on the open
triaxial sextant `β₂ > 0, 0 < γ < π / 3` whenever `B₁, B₂, B₃ > 0`. -/
theorem bohrInertias_pos_on_sextant {β₂ γ B₁ B₂ B₃ : ℝ}
    (hβ : 0 < β₂) (hγ0 : 0 < γ) (hγpi : γ < Real.pi / 3)
    (hB₁ : 0 < B₁) (hB₂ : 0 < B₂) (hB₃ : 0 < B₃) :
    0 < bohrInertia β₂ B₁ (γ - 2 * Real.pi / 3) ∧
    0 < bohrInertia β₂ B₂ (γ - 4 * Real.pi / 3) ∧
    0 < bohrInertia β₂ B₃ γ := by
  refine ⟨?_, ?_, ?_⟩
  · exact bohrInertia_pos hβ hB₁ (sin_sub_two_pi_div_three_neg_on_sextant hγ0 hγpi).ne
  · exact bohrInertia_pos hβ hB₂ (sin_sub_four_pi_div_three_pos_on_sextant hγ0 hγpi).ne'
  · exact bohrInertia_pos hβ hB₃ (sin_pos_on_sextant hγ0 hγpi).ne'

/-- Exact triple-sine identity `sin(3γ) = 3 sin γ - 4 sin³ γ`. -/
theorem sin_three_mul_eq (γ : ℝ) :
    Real.sin (3 * γ) = 3 * Real.sin γ - 4 * (Real.sin γ) ^ 3 := by
  rw [show (3 : ℝ) * γ = 2 * γ + γ by ring, Real.sin_add, Real.sin_two_mul, Real.cos_two_mul']
  linear_combination 3 * Real.sin γ * Real.sin_sq_add_cos_sq γ

/-- Exact Bohr product identity on the triaxial sextant:
`sin(γ - 2π/3) * sin(γ - 4π/3) * sin γ = -(1/4) * sin(3γ)`. -/
theorem triple_sin_bohr_product (γ : ℝ) :
    Real.sin (γ - 2 * Real.pi / 3) * Real.sin (γ - 4 * Real.pi / 3) * Real.sin γ =
      -(1 / 4) * Real.sin (3 * γ) := by
  have h1 : Real.sin (γ - 2 * Real.pi / 3) =
      -(1 / 2) * Real.sin γ - (Real.sqrt 3 / 2) * Real.cos γ := by
    have h2pi3 : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [Real.sin_sub, h2pi3, Real.sin_pi_sub, Real.cos_pi_sub,
      Real.sin_pi_div_three, Real.cos_pi_div_three]
    ring
  have h2 : Real.sin (γ - 4 * Real.pi / 3) =
      -(1 / 2) * Real.sin γ + (Real.sqrt 3 / 2) * Real.cos γ := by
    have hshift : γ - 4 * Real.pi / 3 = (γ + 2 * Real.pi / 3) - 2 * Real.pi := by ring
    have h2pi3 : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [hshift, Real.sin_sub_two_pi, Real.sin_add, h2pi3, Real.sin_pi_sub, Real.cos_pi_sub,
      Real.sin_pi_div_three, Real.cos_pi_div_three]
    ring
  rw [h1, h2, sin_three_mul_eq]
  have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hcs : (Real.cos γ) ^ 2 = 1 - (Real.sin γ) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq γ]
  calc
    (-(1 / 2) * Real.sin γ - Real.sqrt 3 / 2 * Real.cos γ) *
        (-(1 / 2) * Real.sin γ + Real.sqrt 3 / 2 * Real.cos γ) * Real.sin γ
        = ((1 / 4) * Real.sin γ ^ 2 - ((Real.sqrt 3) ^ 2 / 4) * (Real.cos γ) ^ 2) *
            Real.sin γ := by ring
    _ = ((1 / 4) * Real.sin γ ^ 2 - (3 / 4) * (1 - Real.sin γ ^ 2)) * Real.sin γ := by
        rw [hsq3, hcs]
    _ = -(1 / 4) * (3 * Real.sin γ - 4 * Real.sin γ ^ 3) := by ring

end BohrMomentsOfInertia

section SylvesterVibrationalMetric

/-- Vibrational `2 × 2` mass determinant `D = B_bb * B_gg - B_bg²`. -/
def vibrationalDet (B_bb B_bg B_gg : ℝ) : ℝ :=
  B_bb * B_gg - B_bg ^ 2

/-- Covariant `(β₂, γ)` vibrational metric matrix
`g_vib = [[B_bb, β₂ B_bg], [β₂ B_bg, β₂² B_gg]]`. -/
def covariantVibMetric (β₂ B_bb B_bg B_gg : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![B_bb, β₂ * B_bg; β₂ * B_bg, β₂ ^ 2 * B_gg]

theorem covariantVibMetric_det (β₂ B_bb B_bg B_gg : ℝ) :
    (covariantVibMetric β₂ B_bb B_bg B_gg) 0 0 *
        (covariantVibMetric β₂ B_bb B_bg B_gg) 1 1 -
      (covariantVibMetric β₂ B_bb B_bg B_gg) 0 1 *
        (covariantVibMetric β₂ B_bb B_bg B_gg) 1 0 =
      β₂ ^ 2 * vibrationalDet B_bb B_bg B_gg := by
  simp [covariantVibMetric, vibrationalDet]
  ring

theorem vibrational_Bgg_pos {B_bb B_bg B_gg : ℝ}
    (hBbb : 0 < B_bb) (hD : 0 < vibrationalDet B_bb B_bg B_gg) :
    0 < B_gg := by
  unfold vibrationalDet at hD
  have hmul : 0 < B_bb * B_gg := by nlinarith [sq_nonneg B_bg]
  exact (mul_pos_iff_of_pos_left hBbb).mp hmul

/-- **Sylvester `2 × 2` Vibrational Mass Positive-Definiteness**:
whenever `B_bb > 0` and `D = B_bb B_gg - B_bg² > 0`, the quadratic form
`B_bb v₁² + 2 B_bg v₁ v₂ + B_gg v₂²` is strictly positive for all `(v₁, v₂) ≠ (0, 0)`. -/
theorem vibrational_quadratic_form_pos {B_bb B_bg B_gg v₁ v₂ : ℝ}
    (hBbb : 0 < B_bb) (hD : 0 < vibrationalDet B_bb B_bg B_gg)
    (hv : v₁ ≠ 0 ∨ v₂ ≠ 0) :
    0 < B_bb * v₁ ^ 2 + 2 * B_bg * v₁ * v₂ + B_gg * v₂ ^ 2 := by
  have hcomp : B_bb * (B_bb * v₁ ^ 2 + 2 * B_bg * v₁ * v₂ + B_gg * v₂ ^ 2) =
      (B_bb * v₁ + B_bg * v₂) ^ 2 + vibrationalDet B_bb B_bg B_gg * v₂ ^ 2 := by
    unfold vibrationalDet
    ring
  have hrhs_pos :
      0 < (B_bb * v₁ + B_bg * v₂) ^ 2 + vibrationalDet B_bb B_bg B_gg * v₂ ^ 2 := by
    rcases hv with hv1 | hv2
    · by_cases h2 : v₂ = 0
      · subst h2
        have h1 : B_bb * v₁ ≠ 0 := mul_ne_zero hBbb.ne' hv1
        have hsq : 0 < (B_bb * v₁ + B_bg * 0) ^ 2 := by
          simpa using sq_pos_of_ne_zero h1
        linarith
      · have hsq2 : 0 < v₂ ^ 2 := sq_pos_of_ne_zero h2
        have ht2 : 0 < vibrationalDet B_bb B_bg B_gg * v₂ ^ 2 := mul_pos hD hsq2
        nlinarith [sq_nonneg (B_bb * v₁ + B_bg * v₂)]
    · have hsq2 : 0 < v₂ ^ 2 := sq_pos_of_ne_zero hv2
      have ht2 : 0 < vibrationalDet B_bb B_bg B_gg * v₂ ^ 2 := mul_pos hD hsq2
      nlinarith [sq_nonneg (B_bb * v₁ + B_bg * v₂)]
  have hmul : 0 < B_bb * (B_bb * v₁ ^ 2 + 2 * B_bg * v₁ * v₂ + B_gg * v₂ ^ 2) := by
    rw [hcomp]
    exact hrhs_pos
  exact (mul_pos_iff_of_pos_left hBbb).mp hmul

/-- **Inverse Mass Tensor Positive-Definiteness** (entering the Pauli–Podolsky covariant kinetic
form `∇_covᵀ B_vib⁻¹ ∇_cov`): if `B_bb > 0` and `D > 0`, then `B_vib⁻¹` is strictly positive
definite for all `(g₁, g₂) ≠ (0, 0)`. -/
theorem inverse_vibrational_quadratic_form_pos {B_bb B_bg B_gg g₁ g₂ : ℝ}
    (hBbb : 0 < B_bb) (hD : 0 < vibrationalDet B_bb B_bg B_gg)
    (hg : g₁ ≠ 0 ∨ g₂ ≠ 0) :
    0 < (B_gg * g₁ ^ 2 - 2 * B_bg * g₁ * g₂ + B_bb * g₂ ^ 2) /
        vibrationalDet B_bb B_bg B_gg := by
  have hBgg : 0 < B_gg := vibrational_Bgg_pos hBbb hD
  have hD' : vibrationalDet B_gg (-B_bg) B_bb = vibrationalDet B_bb B_bg B_gg := by
    unfold vibrationalDet
    ring
  have hnum : 0 < B_gg * g₁ ^ 2 + 2 * (-B_bg) * g₁ * g₂ + B_bb * g₂ ^ 2 :=
    vibrational_quadratic_form_pos hBgg (by rw [hD']; exact hD) hg
  have hnum' : 0 < B_gg * g₁ ^ 2 - 2 * B_bg * g₁ * g₂ + B_bb * g₂ ^ 2 := by
    linarith
  exact div_pos hnum' hD

end SylvesterVibrationalMetric

section InglisBelyaevPositivity

/-- Inglis–Belyaev rotational cranking inertia:
`𝒥_IB = 2 ∑_{μ,ν} |M_{μν}|² / (E_μ + E_ν)`. -/
def inglisBelyaevCranking {m : ℕ} (E : Fin m → ℝ) (M : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  2 * ∑ μ : Fin m, ∑ ν : Fin m, (M μ ν) ^ 2 / (E μ + E ν)

theorem inglisBelyaevCranking_nonneg {m : ℕ} {E : Fin m → ℝ}
    (hE : ∀ μ, 0 < E μ) (M : Matrix (Fin m) (Fin m) ℝ) :
    0 ≤ inglisBelyaevCranking E M := by
  unfold inglisBelyaevCranking
  refine mul_nonneg (by norm_num) ?_
  refine Finset.sum_nonneg fun μ _ => Finset.sum_nonneg fun ν _ => ?_
  exact div_nonneg (sq_nonneg _) (le_of_lt (add_pos (hE μ) (hE ν)))

/-- **Strict Positivity of Inglis–Belyaev Cranking Inertia**: whenever quasiparticle energies
`E_μ > 0` and at least one pair `(μ₀, ν₀)` has nonzero cranking matrix element `M μ₀ ν₀ ≠ 0`,
`𝒥_IB > 0`. -/
theorem inglisBelyaevCranking_pos {m : ℕ} {E : Fin m → ℝ}
    (hE : ∀ μ, 0 < E μ) (M : Matrix (Fin m) (Fin m) ℝ)
    {μ₀ ν₀ : Fin m} (hM : M μ₀ ν₀ ≠ 0) :
    0 < inglisBelyaevCranking E M := by
  unfold inglisBelyaevCranking
  refine mul_pos (by norm_num) ?_
  have hterm : 0 < (M μ₀ ν₀) ^ 2 / (E μ₀ + E ν₀) :=
    div_pos (sq_pos_of_ne_zero hM) (add_pos (hE μ₀) (hE ν₀))
  have hle_inner : (M μ₀ ν₀) ^ 2 / (E μ₀ + E ν₀) ≤
      ∑ ν : Fin m, (M μ₀ ν) ^ 2 / (E μ₀ + E ν) := by
    refine Finset.single_le_sum (f := fun ν => (M μ₀ ν) ^ 2 / (E μ₀ + E ν)) ?_
      (Finset.mem_univ ν₀)
    intro ν _
    exact div_nonneg (sq_nonneg _) (le_of_lt (add_pos (hE μ₀) (hE ν)))
  have hle_outer : ∑ ν : Fin m, (M μ₀ ν) ^ 2 / (E μ₀ + E ν) ≤
      ∑ μ : Fin m, ∑ ν : Fin m, (M μ ν) ^ 2 / (E μ + E ν) := by
    refine Finset.single_le_sum (f := fun μ => ∑ ν : Fin m, (M μ ν) ^ 2 / (E μ + E ν)) ?_
      (Finset.mem_univ μ₀)
    intro μ _
    exact Finset.sum_nonneg fun ν _ => div_nonneg (sq_nonneg _) (le_of_lt (add_pos (hE μ) (hE ν)))
  exact lt_of_lt_of_le hterm (le_trans hle_inner hle_outer)

private lemma scalar_quad_entry (v₁ v₂ a b d : ℝ) :
    v₁ ^ 2 * (a * a / d) + 2 * v₁ * v₂ * (a * b / d) + v₂ ^ 2 * (b * b / d) =
      (v₁ * a + v₂ * b) ^ 2 / d := by
  ring

/-- Perturbative cranking moment tensor entry `ℳ_{(n)}(Q_a, Q_b)`. -/
def crankingMoment {m : ℕ} (n : ℕ) (E : Fin m → ℝ)
    (Q_a Q_b : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  ∑ μ : Fin m, ∑ ν : Fin m, (Q_a μ ν * Q_b μ ν) / (E μ + E ν) ^ n

/-- Positive semidefiniteness of the `2 × 2` Inglis–Belyaev quadrupole moment tensor `ℳ_{(n)}`. -/
theorem crankingMoment_quadratic_nonneg {m : ℕ} (n : ℕ) {E : Fin m → ℝ}
    (hE : ∀ μ, 0 < E μ) (Q₀ Q₂ : Matrix (Fin m) (Fin m) ℝ) (v₁ v₂ : ℝ) :
    0 ≤ v₁ ^ 2 * crankingMoment n E Q₀ Q₀ +
        2 * v₁ * v₂ * crankingMoment n E Q₀ Q₂ +
        v₂ ^ 2 * crankingMoment n E Q₂ Q₂ := by
  have hsum :
      v₁ ^ 2 * crankingMoment n E Q₀ Q₀ +
        2 * v₁ * v₂ * crankingMoment n E Q₀ Q₂ +
        v₂ ^ 2 * crankingMoment n E Q₂ Q₂ =
      ∑ μ : Fin m, ∑ ν : Fin m,
        (v₁ * Q₀ μ ν + v₂ * Q₂ μ ν) ^ 2 / (E μ + E ν) ^ n := by
    unfold crankingMoment
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
    exact scalar_quad_entry v₁ v₂ (Q₀ μ ν) (Q₂ μ ν) ((E μ + E ν) ^ n)
  rw [hsum]
  refine Finset.sum_nonneg fun μ _ => Finset.sum_nonneg fun ν _ => ?_
  exact div_nonneg (sq_nonneg _) (pow_nonneg (le_of_lt (add_pos (hE μ) (hE ν))) n)

end InglisBelyaevPositivity

section PauliPodolskyVolumeDensity

/-- Pauli–Podolsky 5D collective volume weight:
`w(β₂, γ) = β₂ √D √(𝒥₁ 𝒥₂ 𝒥₃)`. -/
def pauliPodolskyWeight (β₂ D B₁ B₂ B₃ γ : ℝ) : ℝ :=
  β₂ * Real.sqrt D *
    Real.sqrt (bohrInertia β₂ B₁ (γ - 2 * Real.pi / 3) *
      bohrInertia β₂ B₂ (γ - 4 * Real.pi / 3) *
      bohrInertia β₂ B₃ γ)

/-- **Strict Positivity of the Pauli–Podolsky Volume Element** on the open triaxial sextant
`β₂ > 0, 0 < γ < π / 3` whenever `D > 0` and `B₁, B₂, B₃ > 0`. -/
theorem pauliPodolskyWeight_pos {β₂ D B₁ B₂ B₃ γ : ℝ}
    (hβ : 0 < β₂) (hD : 0 < D) (hB₁ : 0 < B₁) (hB₂ : 0 < B₂) (hB₃ : 0 < B₃)
    (hγ0 : 0 < γ) (hγpi : γ < Real.pi / 3) :
    0 < pauliPodolskyWeight β₂ D B₁ B₂ B₃ γ := by
  have ⟨hJ1, hJ2, hJ3⟩ := bohrInertias_pos_on_sextant hβ hγ0 hγpi hB₁ hB₂ hB₃
  unfold pauliPodolskyWeight
  have hprod : 0 < bohrInertia β₂ B₁ (γ - 2 * Real.pi / 3) *
      bohrInertia β₂ B₂ (γ - 4 * Real.pi / 3) * bohrInertia β₂ B₃ γ :=
    mul_pos (mul_pos hJ1 hJ2) hJ3
  exact mul_pos (mul_pos hβ (Real.sqrt_pos.mpr hD)) (Real.sqrt_pos.mpr hprod)

/-- **Exact Pauli–Podolsky `sin(3γ)` Volume Formula**: on `β₂ ≥ 0, D ≥ 0, B_κ ≥ 0, 0 ≤ γ ≤ π/3`,
`w(β₂, γ) = 2 β₂⁴ sin(3γ) √(D B₁ B₂ B₃)`. -/
theorem pauliPodolskyWeight_eq_sin3gamma {β₂ D B₁ B₂ B₃ γ : ℝ}
    (hβ : 0 ≤ β₂) (hD : 0 ≤ D) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hB₃ : 0 ≤ B₃)
    (hγ0 : 0 ≤ γ) (hγpi : γ ≤ Real.pi / 3) :
    pauliPodolskyWeight β₂ D B₁ B₂ B₃ γ =
      2 * β₂ ^ 4 * Real.sin (3 * γ) * Real.sqrt (D * B₁ * B₂ * B₃) := by
  have h3γ_nonneg : 0 ≤ Real.sin (3 * γ) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg (by norm_num) hγ0) (by linarith [hγpi])
  have hprod_sin :
      Real.sin (γ - 2 * Real.pi / 3) * Real.sin (γ - 4 * Real.pi / 3) * Real.sin γ =
        -(1 / 4) * Real.sin (3 * γ) :=
    triple_sin_bohr_product γ
  have h_inside :
      bohrInertia β₂ B₁ (γ - 2 * Real.pi / 3) *
        bohrInertia β₂ B₂ (γ - 4 * Real.pi / 3) *
        bohrInertia β₂ B₃ γ =
      (2 * β₂ ^ 3 * Real.sin (3 * γ)) ^ 2 * (B₁ * B₂ * B₃) := by
    unfold bohrInertia
    calc
      (4 * β₂ ^ 2 * B₁ * Real.sin (γ - 2 * Real.pi / 3) ^ 2) *
          (4 * β₂ ^ 2 * B₂ * Real.sin (γ - 4 * Real.pi / 3) ^ 2) *
          (4 * β₂ ^ 2 * B₃ * Real.sin γ ^ 2)
          = 64 * β₂ ^ 6 * (B₁ * B₂ * B₃) *
              (Real.sin (γ - 2 * Real.pi / 3) * Real.sin (γ - 4 * Real.pi / 3) * Real.sin γ) ^ 2 := by
            ring
      _ = 64 * β₂ ^ 6 * (B₁ * B₂ * B₃) * (-(1 / 4) * Real.sin (3 * γ)) ^ 2 := by
            rw [hprod_sin]
      _ = (2 * β₂ ^ 3 * Real.sin (3 * γ)) ^ 2 * (B₁ * B₂ * B₃) := by ring
  have hcoeff_nonneg : 0 ≤ 2 * β₂ ^ 3 * Real.sin (3 * γ) :=
    mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hβ 3)) h3γ_nonneg
  have hB_nonneg : 0 ≤ B₁ * B₂ * B₃ := mul_nonneg (mul_nonneg hB₁ hB₂) hB₃
  unfold pauliPodolskyWeight
  rw [h_inside, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hcoeff_nonneg]
  have hD_sqrt : Real.sqrt D * Real.sqrt (B₁ * B₂ * B₃) = Real.sqrt (D * B₁ * B₂ * B₃) := by
    rw [← Real.sqrt_mul hD]
    congr 1
    ring
  calc
    β₂ * Real.sqrt D * (2 * β₂ ^ 3 * Real.sin (3 * γ) * Real.sqrt (B₁ * B₂ * B₃))
        = 2 * β₂ ^ 4 * Real.sin (3 * γ) * (Real.sqrt D * Real.sqrt (B₁ * B₂ * B₃)) := by ring
    _ = 2 * β₂ ^ 4 * Real.sin (3 * γ) * Real.sqrt (D * B₁ * B₂ * B₃) := by rw [hD_sqrt]

end PauliPodolskyVolumeDensity

section ConcreteGridPointWitness

/-- Data record for a single 5DCH collective mesh point `(β₂, γ)`. -/
structure Collective5DCHPoint where
  beta2 : ℝ
  gamma : ℝ
  B_bb : ℝ
  B_bg : ℝ
  B_gg : ℝ
  B1 : ℝ
  B2 : ℝ
  B3 : ℝ

/-- Constructive triaxial inhabitant of `Collective5DCHPoint` (`β₂ = 1/4, γ = π/6`). -/
def defaultCollective5DCHPoint : Collective5DCHPoint where
  beta2 := 1 / 4
  gamma := Real.pi / 6
  B_bb := 20
  B_bg := 2
  B_gg := 10
  B1 := 15
  B2 := 15
  B3 := 15

theorem defaultCollective5DCHPoint_pos :
    0 < vibrationalDet defaultCollective5DCHPoint.B_bb
          defaultCollective5DCHPoint.B_bg defaultCollective5DCHPoint.B_gg ∧
    0 < pauliPodolskyWeight defaultCollective5DCHPoint.beta2
          (vibrationalDet defaultCollective5DCHPoint.B_bb
            defaultCollective5DCHPoint.B_bg defaultCollective5DCHPoint.B_gg)
          defaultCollective5DCHPoint.B1 defaultCollective5DCHPoint.B2
          defaultCollective5DCHPoint.B3 defaultCollective5DCHPoint.gamma := by
  have hD : 0 < vibrationalDet defaultCollective5DCHPoint.B_bb
      defaultCollective5DCHPoint.B_bg defaultCollective5DCHPoint.B_gg := by
    simp [defaultCollective5DCHPoint, vibrationalDet]
    norm_num
  refine ⟨hD, ?_⟩
  refine pauliPodolskyWeight_pos ?_ hD ?_ ?_ ?_ ?_ ?_
  · simp [defaultCollective5DCHPoint]
  · simp [defaultCollective5DCHPoint]
  · simp [defaultCollective5DCHPoint]
  · simp [defaultCollective5DCHPoint]
  · simp [defaultCollective5DCHPoint]; positivity
  · simp [defaultCollective5DCHPoint]; linarith [Real.pi_pos]

end ConcreteGridPointWitness

end

end InfoGeometry.Nuclear.Collective5DCHMetricPositivity
