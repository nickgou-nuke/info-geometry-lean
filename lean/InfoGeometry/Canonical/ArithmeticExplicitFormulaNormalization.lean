/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.SynthesisFaithfulnessCriterion

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Canonical.ArithmeticExplicitFormulaNormalization
open SynthesisFaithfulnessCriterion

variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
variable {I Test : Type*} {W : I → Type*}
  [∀ i, AddCommGroup (W i)] [∀ i, Module R (W i)]

/-- The reflected difference is odd; no Hermitian structure on V is needed. -/
theorem difference_odd (T : V →ₗ[R] V) (hT : ∀ v, T (T v) = v) (v : V) :
    T (v - T v) = -(v - T v) := by
  rw [map_sub, hT, neg_sub]

/-- Test data and normalization identity are distinct from the proof of the
actual arithmetic explicit formula. The test packet need not be odd globally:
only the two stage observations are prescribed. -/
structure OddTestRealization (T : V →ₗ[R] V)
    (S : ∀ i, V →ₗ[R] W i) (B : ∀ i, W i → W i → ℝ)
    (Weil : Test → ℝ) where
  eval : Test → V
  correction : I → Test → ℝ
  formula : ∀ i g, Weil g = twisted (B i) (S i) T (eval g) + correction i g
  localize : ∀ i u, T u = -u → ∀ ε : ℝ, 0 < ε →
    ∃ g : Test, S i (eval g) = S i u ∧
      S i (T (eval g)) = -(S i u) ∧ correction i g ≤ ε

/-- Constructive witness of `OddTestRealization` over `ℝ` (Gate 2.5 / T17). -/
def witnessOddTestRealization :
    OddTestRealization (LinearMap.id : ℝ →ₗ[ℝ] ℝ)
      (fun _ : Unit => (LinearMap.id : ℝ →ₗ[ℝ] ℝ))
      (fun _ (x y : ℝ) => x * y) (fun x : ℝ => x ^ 2) where
  eval := id
  correction _ _ := 0
  formula _ g := by
    simp [twisted, sq]
  localize _ u hu ε hε := by
    have hu0 : u = 0 := eq_zero_of_neg_eq hu.symm
    refine ⟨0, ?_, ?_, ?_⟩
    · simp [hu0]
    · simp [hu0]
    · exact hε.le

instance : Inhabited (OddTestRealization (LinearMap.id : ℝ →ₗ[ℝ] ℝ)
    (fun _ : Unit => (LinearMap.id : ℝ →ₗ[ℝ] ℝ))
    (fun _ (x y : ℝ) => x * y) (fun x : ℝ => x ^ 2)) :=
  ⟨witnessOddTestRealization⟩

/-- An arbitrarily small *upper* correction at a fixed stage suffices.
No all-stage transfer, global interpolation or convergence of operators. -/
theorem odd_energy_nonpos (T : V →ₗ[R] V)
    (S : ∀ i, V →ₗ[R] W i) (B : ∀ i, W i → W i → ℝ)
    (Weil : Test → ℝ) (E : OddTestRealization T S B Weil)
    (hneg : ∀ i x y, B i x (-y) = -B i x y)
    (hWeil : ∀ g, 0 ≤ Weil g) (i : I) (u : V) (hu : T u = -u) :
    B i (S i u) (S i u) ≤ 0 := by
  by_contra hn
  have hp : 0 < B i (S i u) (S i u) := lt_of_not_ge hn
  obtain ⟨g, hg, htg, hc⟩ :=
    E.localize i u hu (B i (S i u) (S i u) / 2) (by linarith)
  have he := E.formula i g
  unfold twisted at he
  rw [hg, htg, hneg] at he
  have hw := hWeil g
  linarith

theorem odd_observation_zero (T : V →ₗ[R] V)
    (S : ∀ i, V →ₗ[R] W i) (B : ∀ i, W i → W i → ℝ)
    (Weil : Test → ℝ) (E : OddTestRealization T S B Weil)
    (hneg : ∀ i x y, B i x (-y) = -B i x y)
    (hpos : ∀ i x, x ≠ 0 → 0 < B i x x)
    (hWeil : ∀ g, 0 ≤ Weil g) (i : I) (u : V) (hu : T u = -u) :
    S i u = 0 := by
  by_contra hn
  exact (not_lt_of_ge (odd_energy_nonpos T S B Weil E hneg hWeil i u hu))
    (hpos i _ hn)

/-- Arithmetic explicit-formula normalization, conditional on concrete test
localization and the stated realization identity, with only joint separation. -/
theorem weil_positivity_implies_reflection_id (T : V →ₗ[R] V)
    (hT : ∀ v, T (T v) = v)
    (S : ∀ i, V →ₗ[R] W i) (B : ∀ i, W i → W i → ℝ)
    (Weil : Test → ℝ) (E : OddTestRealization T S B Weil)
    (hneg : ∀ i x y, B i x (-y) = -B i x y)
    (hpos : ∀ i x, x ≠ 0 → 0 < B i x x)
    (ht : FamilyTransverse S T) (hWeil : ∀ g, 0 ≤ Weil g) :
    T = LinearMap.id := by
  ext v
  have hz : ∀ i, S i (v - T v) = 0 := fun i =>
    odd_observation_zero T S B Weil E hneg hpos hWeil i _ (difference_odd T hT v)
  exact (sub_eq_zero.mp (ht v hz)).symm

/-- Stronger exact nonpositive counterterm assumption implies the approximate
upper bound used above. -/
def ofNonpositive (T : V →ₗ[R] V)
    (S : ∀ i, V →ₗ[R] W i) (B : ∀ i, W i → W i → ℝ)
    (Weil : Test → ℝ) (eval : Test → V) (C : I → Test → ℝ)
    (hf : ∀ i g, Weil g = twisted (B i) (S i) T (eval g) + C i g)
    (hc : ∀ i u, T u = -u → ∃ g, S i (eval g) = S i u ∧
      S i (T (eval g)) = -(S i u) ∧ C i g ≤ 0) :
    OddTestRealization T S B Weil where
  eval := eval
  correction := C
  formula := hf
  localize i u hu ε hε := by
    obtain ⟨g, hg, ht, h⟩ := hc i u hu
    exact ⟨g, hg, ht, h.trans hε.le⟩

/-- Obstruction: a family of reflection-invariant probes cannot separate
reflected differences unless the reflection was already trivial. -/
theorem invariant_family_obstruction (T : V →ₗ[R] V)
    (S : ∀ i, V →ₗ[R] W i) (hS : ∀ i v, S i (T v) = S i v)
    (ht : FamilyTransverse S T) : T = LinearMap.id := by
  ext v
  have hz : ∀ i, S i (v - T v) = 0 := by
    intro i
    rw [map_sub, hS i v, sub_self]
  exact (sub_eq_zero.mp (ht v hz)).symm

/-- Even positive global data with a positive correction can mask nonzero
odd responses. This numerical obstruction does not depend on RH. -/
theorem positive_correction_masks_odd :
    ∃ energy correction : ℝ, 0 < energy ∧ 0 ≤ -energy + correction := by
  exact ⟨1, 1, by norm_num, by norm_num⟩

end InfoGeometry.Canonical.ArithmeticExplicitFormulaNormalization
