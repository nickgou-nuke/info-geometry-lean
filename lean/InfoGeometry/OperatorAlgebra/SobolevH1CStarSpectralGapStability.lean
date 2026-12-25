/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Sobolev H¹ Domain Coercivity and C⋆-Algebraic Spectral-Gap Stability

This module formalizes two complementary operator-algebraic stability theorems:

1. **Part A — Unbounded $H^1$ Domain via `LinearPMap` & Kato–Rellich Form Stability**:
   Given an unbounded linear operator `D : E →ₗ.[ℝ] G` with domain `D.domain : Submodule ℝ E`,
   we define the Sobolev $H^1$ graph norm squared
   `sobolevH1NormSq D u = ‖D u‖ ^ 2 + ‖(u : E)‖ ^ 2`, prove its norm-squared properties
   (nonnegativity, definiteness, scaling, parallelogram identity, and triangle inequality), and
   prove two-sided Kato–Rellich form-bounded perturbation bounds, semiboundedness, Gårding-type
   shifted coercivity, and $H^1$ norm equivalence for `q₀ u + v u` when
   `|v u| ≤ a * ‖D u‖ ^ 2 + b * ‖(u : E)‖ ^ 2` with `0 ≤ a < 1` and `b < c`.
   We also connect bounded perturbations `V : E →L[ℝ] E` to Kato–Rellich form bounds and
   provide a concrete non-trivial partially defined `LinearPMap` witness.

2. **Part B — $C^*$-Algebraic Resolvent Neumann Persistence & Variational Rayleigh Gap Stability**:
   - In any unital `NormedRing R` with `[HasSummableGeomSeries R]` and `[NormOneClass R]`
     (and specifically any nontrivial unital `CStarAlgebra A`), if `(z - H)` is a unit with
     `‖(z - H)⁻¹‖ ≤ δ⁻¹` (`δ > 0`) and `‖V‖ < δ`, then `z - (H + V)` remains invertible with
     `‖(z - (H + V))⁻¹‖ ≤ (δ - ‖V‖)⁻¹` and resolvent stability bound
     `‖(z - (H + V))⁻¹ - (z - H)⁻¹‖ ≤ (δ - ‖V‖)⁻¹ * ‖V‖ * δ⁻¹`.
   - On a real or complex Hilbert space (`[RCLike 𝕜]`), if `H` has ground-state energy at most `E₀`
     on a trial vector `x₀ ≠ 0` and satisfies `Re ⟪x, H x⟫ ≥ (E₀ + Δ) * ‖x‖ ^ 2` on `P⊥`
     (either `P x = 0` or `x ∈ Kᗮ`), then any bounded perturbation `V` leaves the variational
     Rayleigh spectral gap bounded below by `Δ - 2 * ‖V‖` (strictly positive for `‖V‖ < Δ / 2`).
-/

namespace InfoGeometry.OperatorAlgebra.SobolevH1CStarSpectralGapStability

/-! ### Part A: Unbounded $H^1$ Domain via `LinearPMap` & Kato–Rellich Form Stability -/

section SobolevH1

variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- The squared Sobolev $H^1$ graph norm `‖D u‖^2 + ‖u‖^2` on the operator domain `D.domain`. -/
def sobolevH1NormSq (D : E →ₗ.[ℝ] G) (u : D.domain) : ℝ :=
  ‖D u‖ ^ 2 + ‖(u : E)‖ ^ 2

/-- The Sobolev $H^1$ graph norm `√(‖D u‖^2 + ‖u‖^2)` on `D.domain`. -/
noncomputable def sobolevH1Norm (D : E →ₗ.[ℝ] G) (u : D.domain) : ℝ :=
  Real.sqrt (sobolevH1NormSq D u)

/-- The weighted unperturbed quadratic form `q₀(u) = ‖D u‖^2 + c * ‖u‖^2` on `D.domain`. -/
def unperturbedForm (D : E →ₗ.[ℝ] G) (c : ℝ) (u : D.domain) : ℝ :=
  ‖D u‖ ^ 2 + c * ‖(u : E)‖ ^ 2

theorem sobolevH1NormSq_nonneg (D : E →ₗ.[ℝ] G) (u : D.domain) :
    0 ≤ sobolevH1NormSq D u := by
  unfold sobolevH1NormSq
  positivity

theorem sobolevH1Norm_nonneg (D : E →ₗ.[ℝ] G) (u : D.domain) :
    0 ≤ sobolevH1Norm D u :=
  Real.sqrt_nonneg _

theorem sobolevH1Norm_sq (D : E →ₗ.[ℝ] G) (u : D.domain) :
    sobolevH1Norm D u ^ 2 = sobolevH1NormSq D u :=
  Real.sq_sqrt (sobolevH1NormSq_nonneg D u)

theorem sobolevH1NormSq_eq_zero_iff (D : E →ₗ.[ℝ] G) (u : D.domain) :
    sobolevH1NormSq D u = 0 ↔ u = 0 := by
  constructor
  · intro hu
    unfold sobolevH1NormSq at hu
    have hnorm : ‖(u : E)‖ = 0 := by
      nlinarith [sq_nonneg ‖D u‖, norm_nonneg (u : E)]
    exact Subtype.ext (norm_eq_zero.mp hnorm)
  · rintro rfl
    simp [sobolevH1NormSq]

theorem sobolevH1Norm_eq_zero_iff (D : E →ₗ.[ℝ] G) (u : D.domain) :
    sobolevH1Norm D u = 0 ↔ u = 0 := by
  rw [sobolevH1Norm, Real.sqrt_eq_zero (sobolevH1NormSq_nonneg D u),
    sobolevH1NormSq_eq_zero_iff]

theorem sobolevH1NormSq_smul (D : E →ₗ.[ℝ] G) (r : ℝ) (u : D.domain) :
    sobolevH1NormSq D (r • u) = r ^ 2 * sobolevH1NormSq D u := by
  unfold sobolevH1NormSq
  rw [D.map_smul, Submodule.coe_smul, norm_smul, norm_smul, Real.norm_eq_abs,
    mul_pow, mul_pow, sq_abs]
  ring

theorem sobolevH1Norm_smul (D : E →ₗ.[ℝ] G) (r : ℝ) (u : D.domain) :
    sobolevH1Norm D (r • u) = |r| * sobolevH1Norm D u := by
  unfold sobolevH1Norm
  rw [sobolevH1NormSq_smul, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq_eq_abs]

theorem sobolevH1NormSq_parallelogram (D : E →ₗ.[ℝ] G) (u v : D.domain) :
    sobolevH1NormSq D (u + v) + sobolevH1NormSq D (u - v) =
      2 * (sobolevH1NormSq D u + sobolevH1NormSq D v) := by
  unfold sobolevH1NormSq
  rw [D.map_add, D.map_sub, Submodule.coe_add, Submodule.coe_sub]
  have hD := parallelogram_law_with_norm ℝ (D u) (D v)
  have hE := parallelogram_law_with_norm ℝ (u : E) (v : E)
  linarith

theorem sobolevH1Norm_add_le (D : E →ₗ.[ℝ] G) (u v : D.domain) :
    sobolevH1Norm D (u + v) ≤ sobolevH1Norm D u + sobolevH1Norm D v := by
  rw [← sq_le_sq₀ (sobolevH1Norm_nonneg D (u + v))
    (add_nonneg (sobolevH1Norm_nonneg D u) (sobolevH1Norm_nonneg D v))]
  rw [sobolevH1Norm_sq]
  have haddD : ‖D (u + v)‖ ^ 2 ≤ (‖D u‖ + ‖D v‖) ^ 2 := by
    rw [D.map_add]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
  have haddE : ‖((u + v : D.domain) : E)‖ ^ 2 ≤ (‖(u : E)‖ + ‖(v : E)‖) ^ 2 := by
    rw [Submodule.coe_add]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
  have hcs :
      ‖D u‖ * ‖D v‖ + ‖(u : E)‖ * ‖(v : E)‖ ≤
        sobolevH1Norm D u * sobolevH1Norm D v := by
    rw [← sq_le_sq₀ (by positivity)
      (mul_nonneg (sobolevH1Norm_nonneg D u) (sobolevH1Norm_nonneg D v))]
    rw [mul_pow, sobolevH1Norm_sq, sobolevH1Norm_sq]
    unfold sobolevH1NormSq
    nlinarith [sq_nonneg (‖D u‖ * ‖(v : E)‖ - ‖(u : E)‖ * ‖D v‖)]
  calc
    sobolevH1NormSq D (u + v)
        = ‖D (u + v)‖ ^ 2 + ‖((u + v : D.domain) : E)‖ ^ 2 := rfl
    _ ≤ (‖D u‖ + ‖D v‖) ^ 2 + (‖(u : E)‖ + ‖(v : E)‖) ^ 2 := add_le_add haddD haddE
    _ = sobolevH1NormSq D u + sobolevH1NormSq D v +
          2 * (‖D u‖ * ‖D v‖ + ‖(u : E)‖ * ‖(v : E)‖) := by
        unfold sobolevH1NormSq
        ring
    _ ≤ sobolevH1Norm D u ^ 2 + sobolevH1Norm D v ^ 2 +
          2 * (sobolevH1Norm D u * sobolevH1Norm D v) := by
        rw [sobolevH1Norm_sq, sobolevH1Norm_sq]
        linarith
    _ = (sobolevH1Norm D u + sobolevH1Norm D v) ^ 2 := by ring

theorem unperturbedForm_one (D : E →ₗ.[ℝ] G) (u : D.domain) :
    unperturbedForm D 1 u = sobolevH1NormSq D u := by
  simp [unperturbedForm, sobolevH1NormSq]

theorem unperturbedForm_equiv_sobolevH1NormSq (D : E →ₗ.[ℝ] G) {c : ℝ} (hc : 0 < c)
    (u : D.domain) :
    0 < min 1 c ∧
      min 1 c * sobolevH1NormSq D u ≤ unperturbedForm D c u ∧
        unperturbedForm D c u ≤ max 1 c * sobolevH1NormSq D u := by
  refine ⟨lt_min one_pos hc, ?_, ?_⟩
  · unfold sobolevH1NormSq unperturbedForm
    have h1 : min 1 c * ‖D u‖ ^ 2 ≤ 1 * ‖D u‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_left 1 c) (sq_nonneg _)
    have h2 : min 1 c * ‖(u : E)‖ ^ 2 ≤ c * ‖(u : E)‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_right 1 c) (sq_nonneg _)
    linarith
  · unfold sobolevH1NormSq unperturbedForm
    have h1 : 1 * ‖D u‖ ^ 2 ≤ max 1 c * ‖D u‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (le_max_left 1 c) (sq_nonneg _)
    have h2 : c * ‖(u : E)‖ ^ 2 ≤ max 1 c * ‖(u : E)‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (le_max_right 1 c) (sq_nonneg _)
    linarith

/-- **Kato–Rellich Two-Sided Form Bounds**:
If `|v u| ≤ a * ‖D u‖^2 + b * ‖u‖^2` on `D.domain`, then `q₀ u + v u` is sandwiched between
`(1 - a) * ‖D u‖^2 + (c - b) * ‖u‖^2` and `(1 + a) * ‖D u‖^2 + (c + b) * ‖u‖^2`. -/
theorem kato_rellich_form_bounds (D : E →ₗ.[ℝ] G) (c a b : ℝ) (v : D.domain → ℝ)
    (hv : ∀ u : D.domain, |v u| ≤ a * ‖D u‖ ^ 2 + b * ‖(u : E)‖ ^ 2) (u : D.domain) :
    (1 - a) * ‖D u‖ ^ 2 + (c - b) * ‖(u : E)‖ ^ 2 ≤ unperturbedForm D c u + v u ∧
      unperturbedForm D c u + v u ≤ (1 + a) * ‖D u‖ ^ 2 + (c + b) * ‖(u : E)‖ ^ 2 := by
  have hab := abs_le.mp (hv u)
  unfold unperturbedForm
  constructor <;> linarith [hab.1, hab.2]

/-- **Kato–Rellich Semiboundedness**:
For `a ≤ 1`, a form-bounded perturbation leaves `q₀ u + v u` bounded below by `(c - b) * ‖u‖^2`. -/
theorem kato_rellich_semibounded (D : E →ₗ.[ℝ] G) (c a b : ℝ) (v : D.domain → ℝ)
    (ha : a ≤ 1) (hv : ∀ u : D.domain, |v u| ≤ a * ‖D u‖ ^ 2 + b * ‖(u : E)‖ ^ 2)
    (u : D.domain) :
    (c - b) * ‖(u : E)‖ ^ 2 ≤ unperturbedForm D c u + v u := by
  have hlow := (kato_rellich_form_bounds D c a b v hv u).1
  have hD : 0 ≤ (1 - a) * ‖D u‖ ^ 2 := mul_nonneg (sub_nonneg.mpr ha) (sq_nonneg _)
  linarith

/-- **Gårding-Type Shifted $H^1$ Coercivity**:
For `a < 1` and any shift `s` with `b < c + s`, the shifted form `q₀ u + v u + s * ‖u‖^2`
is strictly coercive with respect to `sobolevH1NormSq D`. -/
theorem kato_rellich_shifted_h1_coercivity (D : E →ₗ.[ℝ] G) {c a b s : ℝ}
    (ha : a < 1) (hs : b < c + s) (v : D.domain → ℝ)
    (hv : ∀ u : D.domain, |v u| ≤ a * ‖D u‖ ^ 2 + b * ‖(u : E)‖ ^ 2) :
    0 < min (1 - a) (c + s - b) ∧
      ∀ u : D.domain,
        min (1 - a) (c + s - b) * sobolevH1NormSq D u ≤
          unperturbedForm D c u + v u + s * ‖(u : E)‖ ^ 2 := by
  refine ⟨lt_min (sub_pos.mpr ha) (sub_pos.mpr (by linarith [hs])), fun u => ?_⟩
  have hlow := (kato_rellich_form_bounds D c a b v hv u).1
  have h1 : min (1 - a) (c + s - b) * ‖D u‖ ^ 2 ≤ (1 - a) * ‖D u‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
  have h2 : min (1 - a) (c + s - b) * ‖(u : E)‖ ^ 2 ≤ (c + s - b) * ‖(u : E)‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
  unfold sobolevH1NormSq
  linarith

/-- **Kato–Rellich $H^1$ Norm Equivalence on `D.domain`**:
When `0 ≤ a < 1` and `b < c`, the perturbed quadratic form `q₀ u + v u` is equivalent to the
Sobolev $H^1$ graph norm squared `sobolevH1NormSq D u` on all of `D.domain`. -/
theorem kato_rellich_h1_norm_equivalence (D : E →ₗ.[ℝ] G) {c a b : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a < 1) (hcb : b < c) (v : D.domain → ℝ)
    (hv : ∀ u : D.domain, |v u| ≤ a * ‖D u‖ ^ 2 + b * ‖(u : E)‖ ^ 2) :
    0 < min (1 - a) (c - b) ∧
      0 < max (1 + a) (c + b) ∧
      ∀ u : D.domain,
        min (1 - a) (c - b) * sobolevH1NormSq D u ≤ unperturbedForm D c u + v u ∧
          unperturbedForm D c u + v u ≤ max (1 + a) (c + b) * sobolevH1NormSq D u := by
  have hmin_pos : 0 < min (1 - a) (c - b) := lt_min (sub_pos.mpr ha1) (sub_pos.mpr hcb)
  have hmax_pos : 0 < max (1 + a) (c + b) :=
    lt_of_lt_of_le (by linarith [ha0]) (le_max_left _ _)
  refine ⟨hmin_pos, hmax_pos, fun u => ?_⟩
  obtain ⟨hlow, hhigh⟩ := kato_rellich_form_bounds D c a b v hv u
  unfold sobolevH1NormSq
  refine ⟨?_, ?_⟩
  · have h1 : min (1 - a) (c - b) * ‖D u‖ ^ 2 ≤ (1 - a) * ‖D u‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
    have h2 : min (1 - a) (c - b) * ‖(u : E)‖ ^ 2 ≤ (c - b) * ‖(u : E)‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
    linarith
  · have h1 : (1 + a) * ‖D u‖ ^ 2 ≤ max (1 + a) (c + b) * ‖D u‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
    have h2 : (c + b) * ‖(u : E)‖ ^ 2 ≤ max (1 + a) (c + b) * ‖(u : E)‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
    linarith

/-- Any bounded operator `V : E →L[ℝ] E` induces a Kato–Rellich form-bounded perturbation with
`a = 0` and `b = ‖V‖`. -/
theorem bounded_clm_form_bound (D : E →ₗ.[ℝ] G) (V : E →L[ℝ] E) (u : D.domain) :
    |inner ℝ (u : E) (V u)| ≤ 0 * ‖D u‖ ^ 2 + ‖V‖ * ‖(u : E)‖ ^ 2 := by
  have h1 : |inner ℝ (u : E) (V u)| ≤ ‖(u : E)‖ * ‖V u‖ := abs_real_inner_le_norm _ _
  have h2 : ‖V u‖ ≤ ‖V‖ * ‖(u : E)‖ := V.le_opNorm _
  have h3 : ‖(u : E)‖ * ‖V u‖ ≤ ‖(u : E)‖ * (‖V‖ * ‖(u : E)‖) :=
    mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
  nlinarith [h1, h3]

/-- **Bridge Theorem**: A bounded perturbation `V : E →L[ℝ] E` with `‖V‖ < c` preserves
$H^1$-coercivity and $H^1$ norm equivalence on the unbounded operator domain `D.domain`. -/
theorem bounded_clm_kato_rellich_h1_stability (D : E →ₗ.[ℝ] G) (V : E →L[ℝ] E) {c : ℝ}
    (hVc : ‖V‖ < c) :
    0 < min (1 - (0 : ℝ)) (c - ‖V‖) ∧
      0 < max (1 + (0 : ℝ)) (c + ‖V‖) ∧
      ∀ u : D.domain,
        min (1 - (0 : ℝ)) (c - ‖V‖) * sobolevH1NormSq D u ≤
            unperturbedForm D c u + inner ℝ (u : E) (V u) ∧
          unperturbedForm D c u + inner ℝ (u : E) (V u) ≤
            max (1 + (0 : ℝ)) (c + ‖V‖) * sobolevH1NormSq D u :=
  kato_rellich_h1_norm_equivalence D (le_refl 0) zero_lt_one hVc
    (fun u => inner ℝ (u : E) (V u)) (bounded_clm_form_bound D V)

/-- If an unbounded operator `H₀ : E →ₗ.[ℝ] E` dominates `unperturbedForm D c` on `D.domain`,
then adding a bounded perturbation `V` with `‖V‖ < c` preserves strict $H^1$ coercivity. -/
theorem unbounded_operator_bounded_perturbation_h1_coercive
    (D : E →ₗ.[ℝ] G) (H₀ : E →ₗ.[ℝ] E) (V : E →L[ℝ] E) {c : ℝ}
    (hdom : D.domain ≤ H₀.domain)
    (hform : ∀ u : D.domain, unperturbedForm D c u ≤ inner ℝ (u : E) (H₀ ⟨(u : E), hdom u.2⟩))
    (hVc : ‖V‖ < c) :
    0 < min 1 (c - ‖V‖) ∧
      ∀ u : D.domain,
        min 1 (c - ‖V‖) * sobolevH1NormSq D u ≤
          inner ℝ (u : E) (H₀ ⟨(u : E), hdom u.2⟩ + V (u : E)) := by
  have hstab := bounded_clm_kato_rellich_h1_stability D V hVc
  refine ⟨by simpa only [sub_zero] using hstab.1, fun u => ?_⟩
  have hlow := (hstab.2.2 u).1
  have hmin : min 1 (c - ‖V‖) = min (1 - (0 : ℝ)) (c - ‖V‖) := by simp only [sub_zero]
  rw [hmin]
  calc
    min (1 - (0 : ℝ)) (c - ‖V‖) * sobolevH1NormSq D u
        ≤ unperturbedForm D c u + inner ℝ (u : E) (V (u : E)) := hlow
    _ ≤ inner ℝ (u : E) (H₀ ⟨(u : E), hdom u.2⟩) + inner ℝ (u : E) (V (u : E)) :=
        add_le_add_left (hform u) _
    _ = inner ℝ (u : E) (H₀ ⟨(u : E), hdom u.2⟩ + V (u : E)) := (inner_add_right _ _ _).symm

/-- Concrete partially defined `LinearPMap` witness on a proper submodule of `EuclideanSpace ℝ (Fin 2)`,
satisfying the Kato–Rellich $H^1$ equivalence hypotheses with `a = 1/2`, `b = 1`, `c = 2`. -/
theorem concrete_linearPMap_h1_witness :
    let e0 : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]
    let p : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {e0}
    let D : EuclideanSpace ℝ (Fin 2) →ₗ.[ℝ] ℝ := (EuclideanSpace.proj 0).toLinearMap.toPMap p
    D.domain ≠ ⊤ ∧
      ∀ u : D.domain,
        min (1 - (1 / 2 : ℝ)) (2 - 1) * sobolevH1NormSq D u ≤
            unperturbedForm D 2 u + (-(1 / 2 : ℝ) * ‖D u‖ ^ 2) ∧
          unperturbedForm D 2 u + (-(1 / 2 : ℝ) * ‖D u‖ ^ 2) ≤
            max (1 + (1 / 2 : ℝ)) (2 + 1) * sobolevH1NormSq D u := by
  intro e0 p D
  constructor
  · intro htop
    let e1 : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 1]
    have hmem : e1 ∈ p := by
      change e1 ∈ D.domain
      rw [htop]
      trivial
    rw [Submodule.mem_span_singleton] at hmem
    rcases hmem with ⟨r, hr⟩
    have h2 : r * (![1, 0] : Fin 2 → ℝ) 1 = (![0, 1] : Fin 2 → ℝ) 1 := by
      simpa [e0, e1] using congrArg (fun v => v 1) hr
    norm_num at h2
  · intro u
    have hv : ∀ w : D.domain,
        |-(1 / 2 : ℝ) * ‖D w‖ ^ 2| ≤ (1 / 2 : ℝ) * ‖D w‖ ^ 2 + 1 * ‖(w : EuclideanSpace ℝ (Fin 2))‖ ^ 2 := by
      intro w
      have hneg : -(1 / 2 : ℝ) ≤ 0 := by norm_num
      rw [abs_mul, abs_of_nonpos hneg, abs_of_nonneg (sq_nonneg _)]
      linarith [sq_nonneg (‖(w : EuclideanSpace ℝ (Fin 2))‖)]
    exact (kato_rellich_h1_norm_equivalence D (by norm_num) (by norm_num) (by norm_num)
      (fun w => -(1 / 2 : ℝ) * ‖D w‖ ^ 2) hv).2.2 u

end SobolevH1

/-! ### Part B1: Resolvent Neumann Persistence in Unital Normed Rings and C⋆-Algebras -/

section ResolventNeumann

section GeneralNormedRing

variable {R : Type*} [NormedRing R] [HasSummableGeomSeries R] [NormOneClass R] [Nontrivial R]

/-- Norm bound for the Neumann inverse `(1 - t)⁻¹` in any normed ring with summable
geometric series and `‖1‖ = 1`. -/
theorem norm_oneSub_inv_le (t : R) (ht : ‖t‖ < 1) :
    ‖((Units.oneSub t ht)⁻¹ : Rˣ).val‖ ≤ (1 - ‖t‖)⁻¹ := by
  change ‖∑' n : ℕ, t ^ n‖ ≤ (1 - ‖t‖)⁻¹
  have h := tsum_geometric_le_of_norm_lt_one t ht
  rw [norm_one, sub_self, zero_add] at h
  exact h

/-- Explicit perturbed unit `(u : R) - V` constructed via the Neumann series when
`‖(↑u⁻¹ : R)‖ ≤ δ⁻¹` and `‖V‖ < δ`. -/
noncomputable def perturbedSubUnit (u : Rˣ) {δ : ℝ} (hδ : 0 < δ)
    (hu : ‖(↑u⁻¹ : R)‖ ≤ δ⁻¹) {V : R} (hV : ‖V‖ < δ) : Rˣ :=
  let h_lt : ‖-V‖ < ‖(↑u⁻¹ : R)‖⁻¹ := by
    have hpos : 0 < ‖(↑u⁻¹ : R)‖ := Units.norm_pos u⁻¹
    have hinv : δ ≤ ‖(↑u⁻¹ : R)‖⁻¹ := (le_inv_comm₀ hpos hδ).mp hu
    rw [norm_neg]
    exact lt_of_lt_of_le hV hinv
  (u.add (-V) h_lt).copy ((u : R) - V) (sub_eq_add_neg _ _) _ rfl

@[simp]
theorem perturbedSubUnit_val (u : Rˣ) {δ : ℝ} (hδ : 0 < δ)
    (hu : ‖(↑u⁻¹ : R)‖ ≤ δ⁻¹) {V : R} (hV : ‖V‖ < δ) :
    (perturbedSubUnit u hδ hu hV : R) = (u : R) - V :=
  rfl

theorem norm_perturbedSubUnit_inv_le (u : Rˣ) {δ : ℝ} (hδ : 0 < δ)
    (hu : ‖(↑u⁻¹ : R)‖ ≤ δ⁻¹) {V : R} (hV : ‖V‖ < δ) :
    ‖((perturbedSubUnit u hδ hu hV)⁻¹ : Rˣ).val‖ ≤ (δ - ‖V‖)⁻¹ := by
  have hpos : 0 < ‖(↑u⁻¹ : R)‖ := Units.norm_pos u⁻¹
  have hinv : δ ≤ ‖(↑u⁻¹ : R)‖⁻¹ := (le_inv_comm₀ hpos hδ).mp hu
  have h_lt : ‖-V‖ < ‖(↑u⁻¹ : R)‖⁻¹ := by
    rw [norm_neg]
    exact lt_of_lt_of_le hV hinv
  have h_small : ‖-((↑u⁻¹ : R) * (-V))‖ < 1 := by
    calc
      ‖-((↑u⁻¹ : R) * (-V))‖ = ‖(↑u⁻¹ : R) * V‖ := by simp only [mul_neg, neg_neg]
      _ ≤ ‖(↑u⁻¹ : R)‖ * ‖V‖ := norm_mul_le _ _
      _ ≤ δ⁻¹ * ‖V‖ := mul_le_mul_of_nonneg_right hu (norm_nonneg V)
      _ < δ⁻¹ * δ := mul_lt_mul_of_pos_left hV (inv_pos.mpr hδ)
      _ = 1 := inv_mul_cancel₀ (ne_of_gt hδ)
  have h_inv_eq :
      ((perturbedSubUnit u hδ hu hV)⁻¹ : Rˣ).val =
        ((Units.oneSub (-((↑u⁻¹ : R) * (-V))) h_small)⁻¹ : Rˣ).val * (↑u⁻¹ : R) := by
    change ((u * Units.oneSub (-((↑u⁻¹ : R) * (-V))) h_small)⁻¹ : Rˣ).val = _
    simp only [mul_inv_rev, Units.val_mul]
  have h_sub_pos : 0 < 1 - δ⁻¹ * ‖V‖ := by
    have : δ⁻¹ * ‖V‖ < 1 := by
      calc
        δ⁻¹ * ‖V‖ < δ⁻¹ * δ := mul_lt_mul_of_pos_left hV (inv_pos.mpr hδ)
        _ = 1 := inv_mul_cancel₀ (ne_of_gt hδ)
    linarith
  have h_norm_le : ‖-((↑u⁻¹ : R) * (-V))‖ ≤ δ⁻¹ * ‖V‖ := by
    calc
      ‖-((↑u⁻¹ : R) * (-V))‖ = ‖(↑u⁻¹ : R) * V‖ := by simp only [mul_neg, neg_neg]
      _ ≤ ‖(↑u⁻¹ : R)‖ * ‖V‖ := norm_mul_le _ _
      _ ≤ δ⁻¹ * ‖V‖ := mul_le_mul_of_nonneg_right hu (norm_nonneg V)
  have h_oneSub_le :
      ‖((Units.oneSub (-((↑u⁻¹ : R) * (-V))) h_small)⁻¹ : Rˣ).val‖ ≤ (1 - δ⁻¹ * ‖V‖)⁻¹ := by
    refine (norm_oneSub_inv_le _ h_small).trans ?_
    exact inv_anti₀ h_sub_pos (sub_le_sub_left h_norm_le 1)
  calc
    ‖((perturbedSubUnit u hδ hu hV)⁻¹ : Rˣ).val‖
        = ‖((Units.oneSub (-((↑u⁻¹ : R) * (-V))) h_small)⁻¹ : Rˣ).val * (↑u⁻¹ : R)‖ := by
          rw [h_inv_eq]
    _ ≤ ‖((Units.oneSub (-((↑u⁻¹ : R) * (-V))) h_small)⁻¹ : Rˣ).val‖ * ‖(↑u⁻¹ : R)‖ := norm_mul_le _ _
    _ ≤ (1 - δ⁻¹ * ‖V‖)⁻¹ * δ⁻¹ :=
        mul_le_mul h_oneSub_le hu (norm_nonneg _) (inv_nonneg.mpr (le_of_lt h_sub_pos))
    _ = (δ - ‖V‖)⁻¹ := by
        have hδne : δ ≠ 0 := ne_of_gt hδ
        have hsubne : δ - ‖V‖ ≠ 0 := ne_of_gt (sub_pos.mpr hV)
        field_simp

/-- **Second Resolvent Identity** in a unital ring for `(u : R) = z - H` and `(v : R) = z - (H + V)`. -/
theorem second_resolvent_identity {z H V : R} (u v : Rˣ)
    (hu : (u : R) = z - H) (hv : (v : R) = z - (H + V)) :
    (↑v⁻¹ : R) - (↑u⁻¹ : R) = (↑v⁻¹ : R) * V * (↑u⁻¹ : R) := by
  have huv : (u : R) - (v : R) = V := by
    rw [hu, hv]
    abel
  calc
    (↑v⁻¹ : R) - (↑u⁻¹ : R)
        = (↑v⁻¹ : R) * (u : R) * (↑u⁻¹ : R) - (↑v⁻¹ : R) * (v : R) * (↑u⁻¹ : R) := by
          rw [mul_assoc (↑v⁻¹ : R) (u : R) (↑u⁻¹ : R), Units.mul_inv, mul_one,
            Units.inv_mul, one_mul]
    _ = (↑v⁻¹ : R) * ((u : R) - (v : R)) * (↑u⁻¹ : R) := by
          rw [← sub_mul, ← mul_sub]
    _ = (↑v⁻¹ : R) * V * (↑u⁻¹ : R) := by rw [huv]

/-- **Resolvent Neumann Persistence** in any unital `NormedRing` with summable geometric series
and `‖1‖ = 1`: if `z - H` is invertible with `‖(z - H)⁻¹‖ ≤ δ⁻¹` (`δ > 0`) and `‖V‖ < δ`,
then `z - (H + V)` is invertible with `‖(z - (H + V))⁻¹‖ ≤ (δ - ‖V‖)⁻¹` and satisfies the
second-resolvent Lipschitz error bound `(δ - ‖V‖)⁻¹ * ‖V‖ * δ⁻¹`. -/
theorem resolvent_neumann_persistence (z H V : R) {δ : ℝ} (hδ : 0 < δ)
    (hunit : IsUnit (z - H)) (hres : ‖Ring.inverse (z - H)‖ ≤ δ⁻¹) (hV : ‖V‖ < δ) :
    IsUnit (z - (H + V)) ∧
      ‖Ring.inverse (z - (H + V))‖ ≤ (δ - ‖V‖)⁻¹ ∧
      ‖Ring.inverse (z - (H + V)) - Ring.inverse (z - H)‖ ≤
        (δ - ‖V‖)⁻¹ * ‖V‖ * δ⁻¹ := by
  let u : Rˣ := hunit.unit
  have hu_val : (u : R) = z - H := hunit.unit_spec
  have hu_inv : Ring.inverse (z - H) = (↑u⁻¹ : R) := by
    rw [← hu_val, Ring.inverse_unit]
  have hu : ‖(↑u⁻¹ : R)‖ ≤ δ⁻¹ := hu_inv ▸ hres
  let v : Rˣ := perturbedSubUnit u hδ hu hV
  have hv_val : (v : R) = z - (H + V) := by
    rw [perturbedSubUnit_val, hu_val]
    abel
  have hv_inv : Ring.inverse (z - (H + V)) = (↑v⁻¹ : R) := by
    rw [← hv_val, Ring.inverse_unit]
  have hv_norm : ‖(↑v⁻¹ : R)‖ ≤ (δ - ‖V‖)⁻¹ := norm_perturbedSubUnit_inv_le u hδ hu hV
  refine ⟨⟨v, hv_val⟩, hv_inv ▸ hv_norm, ?_⟩
  rw [hv_inv, hu_inv, second_resolvent_identity u v hu_val hv_val]
  calc
    ‖(↑v⁻¹ : R) * V * (↑u⁻¹ : R)‖
        ≤ ‖(↑v⁻¹ : R) * V‖ * ‖(↑u⁻¹ : R)‖ := norm_mul_le _ _
    _ ≤ (‖(↑v⁻¹ : R)‖ * ‖V‖) * ‖(↑u⁻¹ : R)‖ :=
        mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ ((δ - ‖V‖)⁻¹ * ‖V‖) * δ⁻¹ := by
        refine mul_le_mul ?_ hu (norm_nonneg _) (mul_nonneg (inv_nonneg.mpr (le_of_lt (sub_pos.mpr hV))) (norm_nonneg V))
        exact mul_le_mul_of_nonneg_right hv_norm (norm_nonneg V)

end GeneralNormedRing

section CStarAlgebraResolvent

/-- **C⋆-Algebraic Resolvent Neumann Persistence**:
For any nontrivial unital `CStarAlgebra A`, complex spectral parameter `z : ℂ`, unperturbed
element `H : A`, and perturbation `V : A`, if `z • 1 - H` is invertible with
`‖(z • 1 - H)⁻¹‖ ≤ δ⁻¹` (`δ > 0`) and `‖V‖ < δ`, then `z • 1 - (H + V)` is invertible with
resolvent bound `(δ - ‖V‖)⁻¹` and Lipschitz stability bound `(δ - ‖V‖)⁻¹ * ‖V‖ * δ⁻¹`. -/
theorem cstar_resolvent_neumann_persistence {A : Type*} [CStarAlgebra A] [Nontrivial A]
    (z : ℂ) (H V : A) {δ : ℝ} (hδ : 0 < δ)
    (hunit : IsUnit (z • (1 : A) - H))
    (hres : ‖Ring.inverse (z • (1 : A) - H)‖ ≤ δ⁻¹) (hV : ‖V‖ < δ) :
    IsUnit (z • (1 : A) - (H + V)) ∧
      ‖Ring.inverse (z • (1 : A) - (H + V))‖ ≤ (δ - ‖V‖)⁻¹ ∧
      ‖Ring.inverse (z • (1 : A) - (H + V)) - Ring.inverse (z • (1 : A) - H)‖ ≤
        (δ - ‖V‖)⁻¹ * ‖V‖ * δ⁻¹ :=
  resolvent_neumann_persistence (z • (1 : A)) H V hδ hunit hres hV

/-- Specialization to bounded operators `E →L[ℂ] E` on a complex Hilbert space `E`
(which form a unital `CStarAlgebra`). -/
theorem hilbert_clm_resolvent_neumann_persistence
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [Nontrivial E]
    (z : ℂ) (H V : E →L[ℂ] E) {δ : ℝ} (hδ : 0 < δ)
    (hunit : IsUnit (z • (1 : E →L[ℂ] E) - H))
    (hres : ‖Ring.inverse (z • (1 : E →L[ℂ] E) - H)‖ ≤ δ⁻¹) (hV : ‖V‖ < δ) :
    IsUnit (z • (1 : E →L[ℂ] E) - (H + V)) ∧
      ‖Ring.inverse (z • (1 : E →L[ℂ] E) - (H + V))‖ ≤ (δ - ‖V‖)⁻¹ ∧
      ‖Ring.inverse (z • (1 : E →L[ℂ] E) - (H + V)) -
        Ring.inverse (z • (1 : E →L[ℂ] E) - H)‖ ≤
        (δ - ‖V‖)⁻¹ * ‖V‖ * δ⁻¹ :=
  cstar_resolvent_neumann_persistence z H V hδ hunit hres hV

end CStarAlgebraResolvent

end ResolventNeumann

/-! ### Part B2: Variational Rayleigh Spectral-Gap Persistence on Hilbert Space -/

section RayleighSpectralGap

section RCLikeHilbert

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- The real Rayleigh quotient `Re ⟪x, T x⟫ / ‖x‖^2` of a bounded operator `T : E →L[𝕜] E`. -/
noncomputable def rayleighQuotient (T : E →L[𝕜] E) (x : E) : ℝ :=
  RCLike.re (inner 𝕜 x (T x)) / ‖x‖ ^ 2

theorem abs_re_inner_clm_le (V : E →L[𝕜] E) (x : E) :
    |RCLike.re (inner 𝕜 x (V x))| ≤ ‖V‖ * ‖x‖ ^ 2 := by
  have h1 : |RCLike.re (inner 𝕜 x (V x))| ≤ ‖inner 𝕜 x (V x)‖ := RCLike.abs_re_le_norm _
  have h2 : ‖inner 𝕜 x (V x)‖ ≤ ‖x‖ * ‖V x‖ := norm_inner_le_norm x (V x)
  have h3 : ‖V x‖ ≤ ‖V‖ * ‖x‖ := V.le_opNorm x
  have h4 : ‖x‖ * ‖V x‖ ≤ ‖x‖ * (‖V‖ * ‖x‖) :=
    mul_le_mul_of_nonneg_left h3 (norm_nonneg x)
  nlinarith [h1, h2, h4]

theorem re_inner_add_perturbation_bounds (H V : E →L[𝕜] E) (x : E) :
    RCLike.re (inner 𝕜 x (H x)) - ‖V‖ * ‖x‖ ^ 2 ≤ RCLike.re (inner 𝕜 x ((H + V) x)) ∧
      RCLike.re (inner 𝕜 x ((H + V) x)) ≤ RCLike.re (inner 𝕜 x (H x)) + ‖V‖ * ‖x‖ ^ 2 := by
  have hV := abs_le.mp (abs_re_inner_clm_le V x)
  have hadd : RCLike.re (inner 𝕜 x ((H + V) x)) =
      RCLike.re (inner 𝕜 x (H x)) + RCLike.re (inner 𝕜 x (V x)) := by
    rw [ContinuousLinearMap.add_apply, inner_add_right, map_add]
  rw [hadd]
  constructor <;> linarith [hV.1, hV.2]

theorem rayleighQuotient_add_perturbation_bounds (H V : E →L[𝕜] E) {x : E} (hx : x ≠ 0) :
    rayleighQuotient H x - ‖V‖ ≤ rayleighQuotient (H + V) x ∧
      rayleighQuotient (H + V) x ≤ rayleighQuotient H x + ‖V‖ := by
  have hnorm2 : 0 < ‖x‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx)
  obtain ⟨hlow, hhigh⟩ := re_inner_add_perturbation_bounds H V x
  unfold rayleighQuotient
  constructor
  · rw [sub_le_iff_le_add, div_le_iff₀ hnorm2]
    have hmul : (RCLike.re (inner 𝕜 x ((H + V) x)) / ‖x‖ ^ 2 + ‖V‖) * ‖x‖ ^ 2 =
        RCLike.re (inner 𝕜 x ((H + V) x)) + ‖V‖ * ‖x‖ ^ 2 := by
      field_simp
    linarith
  · rw [div_le_iff₀ hnorm2]
    have hmul : (RCLike.re (inner 𝕜 x (H x)) / ‖x‖ ^ 2 + ‖V‖) * ‖x‖ ^ 2 =
        RCLike.re (inner 𝕜 x (H x)) + ‖V‖ * ‖x‖ ^ 2 := by
      field_simp
    linarith

/-- **Subspace Rayleigh Coercivity Persistence on `P⊥`** (`P x = 0`):
If `Re ⟪x, H x⟫ ≥ Δ * ‖x‖^2` on `P⊥`, then `Re ⟪x, (H + V) x⟫ ≥ (Δ - ‖V‖) * ‖x‖^2` on `P⊥`. -/
theorem rayleigh_subspace_coercivity_persistence (H V P : E →L[𝕜] E) (Δ : ℝ)
    (hgap : ∀ x : E, P x = 0 → Δ * ‖x‖ ^ 2 ≤ RCLike.re (inner 𝕜 x (H x)))
    (x : E) (hx : P x = 0) :
    (Δ - ‖V‖) * ‖x‖ ^ 2 ≤ RCLike.re (inner 𝕜 x ((H + V) x)) := by
  have hlow := (re_inner_add_perturbation_bounds H V x).1
  have hH := hgap x hx
  nlinarith

/-- **Subspace Rayleigh Persistence on `Kᗮ`** (`Submodule.orthogonal`):
If `Re ⟪x, H x⟫ ≥ (E₀ + Δ) * ‖x‖^2` on `Kᗮ`, then `Re ⟪x, (H + V) x⟫ ≥ (E₀ + Δ - ‖V‖) * ‖x‖^2`
on `Kᗮ`. -/
theorem rayleigh_orthogonal_gap_persistence (H V : E →L[𝕜] E) (K : Submodule 𝕜 E) (E₀ Δ : ℝ)
    (hgap : ∀ x : E, x ∈ Kᗮ → (E₀ + Δ) * ‖x‖ ^ 2 ≤ RCLike.re (inner 𝕜 x (H x)))
    (x : E) (hx : x ∈ Kᗮ) :
    (E₀ + Δ - ‖V‖) * ‖x‖ ^ 2 ≤ RCLike.re (inner 𝕜 x ((H + V) x)) := by
  have hlow := (re_inner_add_perturbation_bounds H V x).1
  have hH := hgap x hx
  nlinarith

/-- **Variational Rayleigh Spectral-Gap Persistence (`Δ - 2 * ‖V‖`)**:
Suppose `x₀ ≠ 0` is a ground-state witness with `Re ⟪x₀, H x₀⟫ ≤ E₀ * ‖x₀‖^2`, and on `P⊥`
(`P x = 0`) we have `Re ⟪x, H x⟫ ≥ (E₀ + Δ) * ‖x‖^2`. Then for every nonzero `x` with `P x = 0`,
the perturbed Rayleigh spectral gap satisfies
`rayleighQuotient (H + V) x - rayleighQuotient (H + V) x₀ ≥ Δ - 2 * ‖V‖`.
In particular, when `‖V‖ < Δ / 2`, the gap remains strictly positive. -/
theorem variational_spectral_gap_persistence (H V P : E →L[𝕜] E) (E₀ Δ : ℝ)
    {x₀ : E} (hx₀ : x₀ ≠ 0)
    (hground : RCLike.re (inner 𝕜 x₀ (H x₀)) ≤ E₀ * ‖x₀‖ ^ 2)
    (hexc : ∀ x : E, P x = 0 → (E₀ + Δ) * ‖x‖ ^ 2 ≤ RCLike.re (inner 𝕜 x (H x)))
    {x : E} (hx : x ≠ 0) (hPx : P x = 0) :
    Δ - 2 * ‖V‖ ≤ rayleighQuotient (H + V) x - rayleighQuotient (H + V) x₀ := by
  have hx₀_pos : 0 < ‖x₀‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx₀)
  have hx_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx)
  have hq₀ : rayleighQuotient H x₀ ≤ E₀ := by
    unfold rayleighQuotient
    exact (div_le_iff₀ hx₀_pos).mpr hground
  have hqx : E₀ + Δ ≤ rayleighQuotient H x := by
    unfold rayleighQuotient
    exact (le_div_iff₀ hx_pos).mpr (hexc x hPx)
  have hb₀ := (rayleighQuotient_add_perturbation_bounds H V hx₀).2
  have hbx := (rayleighQuotient_add_perturbation_bounds H V hx).1
  linarith

/-- Strict positivity of the perturbed variational spectral gap when `‖V‖ < Δ / 2`. -/
theorem variational_spectral_gap_pos (H V P : E →L[𝕜] E) {E₀ Δ : ℝ}
    (hV : ‖V‖ < Δ / 2)
    {x₀ : E} (hx₀ : x₀ ≠ 0)
    (hground : RCLike.re (inner 𝕜 x₀ (H x₀)) ≤ E₀ * ‖x₀‖ ^ 2)
    (hexc : ∀ x : E, P x = 0 → (E₀ + Δ) * ‖x‖ ^ 2 ≤ RCLike.re (inner 𝕜 x (H x)))
    {x : E} (hx : x ≠ 0) (hPx : P x = 0) :
    0 < Δ - 2 * ‖V‖ ∧
      rayleighQuotient (H + V) x₀ < rayleighQuotient (H + V) x := by
  have hpos : 0 < Δ - 2 * ‖V‖ := by linarith [hV]
  have hgap := variational_spectral_gap_persistence H V P E₀ Δ hx₀ hground hexc hx hPx
  exact ⟨hpos, by linarith⟩

/-- **Variational Spectral-Gap Persistence on Orthogonal Complement `Kᗮ`** with global
lower-bound tracking:
1. Global lower bound shifts by at most `-‖V‖`: `Re ⟪y, (H + V) y⟫ ≥ (E₀ - ‖V‖) * ‖y‖^2`.
2. Excited subspace `Kᗮ` lower bound shifts by at most `-‖V‖`: `Re ⟪x, (H + V) x⟫ ≥ (E₀ + Δ - ‖V‖) * ‖x‖^2`.
3. Ground-to-excited Rayleigh gap satisfies `rayleighQuotient (H + V) x - rayleighQuotient (H + V) x₀ ≥ Δ - 2 * ‖V‖ > 0` whenever `‖V‖ < Δ / 2`. -/
theorem variational_spectral_gap_persistence_orthogonal
    (H V : E →L[𝕜] E) (K : Submodule 𝕜 E) {E₀ Δ : ℝ} (hV : ‖V‖ < Δ / 2)
    (hglobal : ∀ y : E, E₀ * ‖y‖ ^ 2 ≤ RCLike.re (inner 𝕜 y (H y)))
    {x₀ : E} (hx₀ : x₀ ≠ 0)
    (hground : RCLike.re (inner 𝕜 x₀ (H x₀)) ≤ E₀ * ‖x₀‖ ^ 2)
    (hexc : ∀ x : E, x ∈ Kᗮ → (E₀ + Δ) * ‖x‖ ^ 2 ≤ RCLike.re (inner 𝕜 x (H x))) :
    (∀ y : E, (E₀ - ‖V‖) * ‖y‖ ^ 2 ≤ RCLike.re (inner 𝕜 y ((H + V) y))) ∧
      (∀ x : E, x ∈ Kᗮ → (E₀ + Δ - ‖V‖) * ‖x‖ ^ 2 ≤ RCLike.re (inner 𝕜 x ((H + V) x))) ∧
      0 < Δ - 2 * ‖V‖ ∧
      (∀ x : E, x ≠ 0 → x ∈ Kᗮ →
        Δ - 2 * ‖V‖ ≤ rayleighQuotient (H + V) x - rayleighQuotient (H + V) x₀ ∧
          rayleighQuotient (H + V) x₀ < rayleighQuotient (H + V) x) := by
  have hpos : 0 < Δ - 2 * ‖V‖ := by linarith [hV]
  refine ⟨fun y => ?_, fun x hxK => rayleigh_orthogonal_gap_persistence H V K E₀ Δ hexc x hxK,
    hpos, fun x hx hxK => ?_⟩
  · have hlow := (re_inner_add_perturbation_bounds H V y).1
    have hHy := hglobal y
    nlinarith
  · have hx₀_pos : 0 < ‖x₀‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx₀)
    have hx_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx)
    have hq₀ : rayleighQuotient H x₀ ≤ E₀ := by
      unfold rayleighQuotient
      exact (div_le_iff₀ hx₀_pos).mpr hground
    have hqx : E₀ + Δ ≤ rayleighQuotient H x := by
      unfold rayleighQuotient
      exact (le_div_iff₀ hx_pos).mpr (hexc x hxK)
    have hb₀ := (rayleighQuotient_add_perturbation_bounds H V hx₀).2
    have hbx := (rayleighQuotient_add_perturbation_bounds H V hx).1
    have hgap : Δ - 2 * ‖V‖ ≤ rayleighQuotient (H + V) x - rayleighQuotient (H + V) x₀ := by
      linarith
    exact ⟨hgap, by linarith⟩

end RCLikeHilbert

section RealHilbertSpecializations

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Clean real-Hilbert specialization of `P⊥` Rayleigh coercivity persistence without `RCLike.re`. -/
theorem real_rayleigh_gap_persistence (H V P : E →L[ℝ] E) {Δ : ℝ}
    (hV : ‖V‖ < Δ / 2)
    (hgap : ∀ x : E, P x = 0 → Δ * ‖x‖ ^ 2 ≤ inner ℝ x (H x)) :
    0 < Δ - 2 * ‖V‖ ∧
      ∀ x : E, P x = 0 → (Δ - ‖V‖) * ‖x‖ ^ 2 ≤ inner ℝ x ((H + V) x) := by
  refine ⟨by linarith [hV], fun x hx => ?_⟩
  simpa only [RCLike.re_to_real] using
    rayleigh_subspace_coercivity_persistence H V P Δ
      (fun y hy => by simpa only [RCLike.re_to_real] using hgap y hy) x hx

/-- Clean real-Hilbert specialization of the `Δ - 2 * ‖V‖` variational spectral gap bound. -/
theorem real_variational_spectral_gap_persistence (H V P : E →L[ℝ] E) (E₀ Δ : ℝ)
    (hV : ‖V‖ < Δ / 2)
    {x₀ : E} (hx₀ : x₀ ≠ 0)
    (hground : inner ℝ x₀ (H x₀) ≤ E₀ * ‖x₀‖ ^ 2)
    (hexc : ∀ x : E, P x = 0 → (E₀ + Δ) * ‖x‖ ^ 2 ≤ inner ℝ x (H x))
    {x : E} (hx : x ≠ 0) (hPx : P x = 0) :
    0 < Δ - 2 * ‖V‖ ∧
      Δ - 2 * ‖V‖ ≤
        inner ℝ x ((H + V) x) / ‖x‖ ^ 2 - inner ℝ x₀ ((H + V) x₀) / ‖x₀‖ ^ 2 := by
  have h := variational_spectral_gap_pos H V P hV hx₀
    (by simpa only [RCLike.re_to_real] using hground)
    (fun y hy => by simpa only [RCLike.re_to_real] using hexc y hy)
    hx hPx
  have hgap := variational_spectral_gap_persistence H V P E₀ Δ hx₀
    (by simpa only [RCLike.re_to_real] using hground)
    (fun y hy => by simpa only [RCLike.re_to_real] using hexc y hy)
    hx hPx
  simpa only [rayleighQuotient, RCLike.re_to_real] using ⟨h.1, hgap⟩

end RealHilbertSpecializations

end RayleighSpectralGap

end InfoGeometry.OperatorAlgebra.SobolevH1CStarSpectralGapStability
