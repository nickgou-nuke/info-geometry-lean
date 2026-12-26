/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Physics.SynthesisUniversalQuotient
import InfoGeometry.Canonical.KuboMoriBogoliubovPositiveForm
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Canonical.CoarseGrainedOrbitFibration
open KuboMoriBogoliubov
open scoped BigOperators Matrix

section Abstract
variable {E V W : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- Orthogonal coarse-graining for a specified response metric, not an
assumption that an arbitrary linear map is a quantum channel. -/
structure OrthogonalCoarseGraining (B : LinearMap.BilinForm ℝ E) where
  P : E →ₗ[ℝ] E
  idempotent : ∀ x, P (P x) = P x
  selfAdjoint : ∀ x y, B (P x) y = B x (P y)

namespace OrthogonalCoarseGraining
variable {B : LinearMap.BilinForm ℝ E} (C : OrthogonalCoarseGraining B)

def vertical (x : E) : E := x - C.P x

theorem vertical_killed (x : E) : C.P (C.vertical x) = 0 := by
  rw [vertical, map_sub, C.idempotent, sub_self]

theorem decomposition (x : E) : C.P x + C.vertical x = x := by
  unfold vertical
  abel

theorem horizontal_vertical (x y : E) : B (C.P x) (C.vertical y) = 0 := by
  rw [C.selfAdjoint, C.vertical_killed, map_zero]

theorem vertical_horizontal (x y : E) : B (C.vertical x) (C.P y) = 0 := by
  rw [← C.selfAdjoint, C.vertical_killed, map_zero]
  rfl

theorem pythagoras (x : E) :
    B x x = B (C.P x) (C.P x) + B (C.vertical x) (C.vertical x) := by
  calc
    _ = B (C.P x + C.vertical x) (C.P x + C.vertical x) := by simp only [C.decomposition]
    _ = _ := by
      simp only [map_add, LinearMap.add_apply, C.horizontal_vertical,
        C.vertical_horizontal, add_zero, zero_add]

theorem coarse_le_fine (hB : ∀ x, 0 ≤ B x x) (x : E) :
    B (C.P x) (C.P x) ≤ B x x := by
  conv_rhs => rw [C.pythagoras]
  exact le_add_of_nonneg_right (hB (C.vertical x))

theorem coarse_eq_iff (hp : ∀ x, x ≠ 0 → 0 < B x x) (x : E) :
    B (C.P x) (C.P x) = B x x ↔ C.P x = x := by
  constructor
  · intro h
    have hz : B (C.vertical x) (C.vertical x) = 0 := by
      have hh : B x x = B (C.P x) (C.P x) + B (C.vertical x) (C.vertical x) := C.pythagoras x
      linarith
    have hv : C.vertical x = 0 := by
      by_contra hn
      exact (ne_of_gt (hp _ hn)) hz
    exact (sub_eq_zero.mp hv).symm
  · intro h
    rw [h]

theorem pullback_monotonicity (hB : ∀ x, 0 ≤ B x x) (S : V →ₗ[ℝ] E) (v : V) :
    B ((C.P.comp S) v) ((C.P.comp S) v) ≤ B (S v) (S v) :=
  C.coarse_le_fine hB (S v)

end OrthogonalCoarseGraining

theorem nested_kernel (S : V →ₗ[ℝ] E) (Pi : E →ₗ[ℝ] W) :
    S.ker ≤ (Pi.comp S).ker := by
  intro v hv
  change Pi (S v) = 0
  rw [show S v = 0 from hv, map_zero]

end Abstract

section ModelWitnesses

/-- Constructive `Inhabited` instance for `OrthogonalCoarseGraining` (Trap T17). -/
instance : Inhabited (OrthogonalCoarseGraining (0 : LinearMap.BilinForm ℝ ℝ)) where
  default :=
    { P := LinearMap.id
      idempotent := fun _ => rfl
      selfAdjoint := fun _ _ => rfl }

/-- Constructive `Inhabited` instance for `FaithfulDensityState (Fin 1)` (Trap T17).
(`Inhabited (FaithfulDensityState Unit)` is also provided by `KuboMoriBogoliubovMetric`.) -/
instance : Inhabited (FaithfulDensityState (Fin 1)) where
  default :=
    { eigenvalues _ := 1
      p_pos _ := one_pos
      p_sum := by simp }

/-- Synthesis-level pullback monotonicity connecting `SynthesisUniversalQuotient.synthesisLinear`
with `OrthogonalCoarseGraining`. -/
theorem synthesis_coarseGraining_monotonicity
    {ι I : Type*} [Fintype ι] [Fintype I]
    {B : LinearMap.BilinForm ℝ (Matrix ι ι ℝ)}
    (C : OrthogonalCoarseGraining B)
    (hB : ∀ X, 0 ≤ B X X)
    (F : I → Matrix ι ι ℝ) (v : I → ℝ) :
    B ((C.P.comp (InfoGeometry.Physics.SynthesisUniversalQuotient.synthesisLinear F)) v)
        ((C.P.comp (InfoGeometry.Physics.SynthesisUniversalQuotient.synthesisLinear F)) v) ≤
      B (InfoGeometry.Physics.SynthesisUniversalQuotient.synthesisLinear F v)
        (InfoGeometry.Physics.SynthesisUniversalQuotient.synthesisLinear F v) :=
  C.pullback_monotonicity hB
    (InfoGeometry.Physics.SynthesisUniversalQuotient.synthesisLinear F) v

end ModelWitnesses

section Density
variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℝ

/-- All directions commuting with the density, retaining the entire
degenerate eigenspaces rather than just diagonal entries. -/
def centralizerPart (p : n → ℝ) (X : Mat) : Mat :=
  Matrix.of fun i j => if p i = p j then X i j else 0

def orbitPart (p : n → ℝ) (X : Mat) : Mat := X - centralizerPart p X

/-- Inverse gap only where nonzero; the zero-frequency centralizer is
kept separately. For symmetric `X` this generator is skew-symmetric. -/
def orbitGenerator (p : n → ℝ) (X : Mat) : Mat :=
  Matrix.of fun i j => if p i = p j then 0 else X i j / (p j - p i)

omit [Fintype n] [DecidableEq n] in
theorem orbit_generator_skew (p : n → ℝ) (X : Mat) (hX : Xᵀ = X) :
    (orbitGenerator p X)ᵀ = -(orbitGenerator p X) := by
  ext i j
  have hx : X j i = X i j := congrArg (fun M : Mat => M i j) hX
  by_cases h : p i = p j
  · simp only [Matrix.transpose_apply, Matrix.neg_apply, orbitGenerator, Matrix.of_apply,
      ite_eq_left h, ite_eq_left h.symm, neg_zero]
  · have hn : p j ≠ p i := Ne.symm h
    simp only [Matrix.transpose_apply, Matrix.neg_apply, orbitGenerator, Matrix.of_apply,
      ite_eq_right h, ite_eq_right hn]
    rw [hx, show p i - p j = -(p j - p i) by ring, div_neg]

theorem centralizer_commutes (p : n → ℝ) (X : Mat) :
    Commute (Matrix.diagonal p) (centralizerPart p X) := by
  show Matrix.diagonal p * centralizerPart p X = centralizerPart p X * Matrix.diagonal p
  ext i j
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases h : p i = p j <;> simp [centralizerPart, h, mul_comm]

theorem orbit_part_commutator (p : n → ℝ) (X : Mat) :
    orbitPart p X = orbitGenerator p X * Matrix.diagonal p -
      Matrix.diagonal p * orbitGenerator p X := by
  ext i j
  simp only [orbitPart, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
    centralizerPart, orbitGenerator, Matrix.of_apply]
  by_cases h : p i = p j
  · simp [h]
  · rw [ite_eq_right h, ite_eq_right h, sub_zero]
    have hn : p j - p i ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    field_simp [hn]

/-- Native logarithmic-mean weights of the existing faithful density owner. -/
def kuboResponse (rho : FaithfulDensityState n) (X : Mat) : Mat :=
  Matrix.of fun i j => rho.bkmWeight j i * X i j

def inverseResponse (rho : FaithfulDensityState n) (X : Mat) : Mat :=
  Matrix.of fun i j => X i j / rho.bkmWeight j i

theorem response_inverse (rho : FaithfulDensityState n) (X : Mat) :
    kuboResponse rho (inverseResponse rho X) = X := by
  ext i j
  change rho.bkmWeight j i * (X i j / rho.bkmWeight j i) = X i j
  field_simp [(rho.bkm_weight_pos j i).ne']

theorem inverse_response (rho : FaithfulDensityState n) (X : Mat) :
    inverseResponse rho (kuboResponse rho X) = X := by
  ext i j
  change (rho.bkmWeight j i * X i j) / rho.bkmWeight j i = X i j
  field_simp [(rho.bkm_weight_pos j i).ne']

/-- Inverse response is the density-tangent metric, not the observable
susceptibility. This distinction matters for orthogonality. -/
def densityMetric (rho : FaithfulDensityState n) (X Y : Mat) : ℝ :=
  ∑ i, ∑ j, X j i * Y j i / rho.bkmWeight i j

theorem densityMetric_response (rho : FaithfulDensityState n) (X L : Mat) :
    densityMetric rho X (kuboResponse rho L) = ∑ i, ∑ j, X j i * L j i := by
  unfold densityMetric
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change X j i * (rho.bkmWeight i j * L j i) / rho.bkmWeight i j = X j i * L j i
  field_simp [(rho.bkm_weight_pos i j).ne']

theorem densityMetric_nonnegative (rho : FaithfulDensityState n) (X : Mat) :
    0 ≤ densityMetric rho X X := by
  unfold densityMetric
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    div_nonneg (mul_self_nonneg _) (rho.bkm_weight_pos i j).le

theorem density_orthogonal (rho : FaithfulDensityState n) (X Y : Mat) :
    densityMetric rho (orbitPart rho.eigenvalues X)
      (centralizerPart rho.eigenvalues Y) = 0 := by
  unfold densityMetric
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  by_cases h : rho.eigenvalues j = rho.eigenvalues i <;>
    simp [orbitPart, centralizerPart, h]

theorem horizontal_score_commutes (rho : FaithfulDensityState n) (X : Mat) :
    Commute (Matrix.diagonal rho.eigenvalues)
      (inverseResponse rho (centralizerPart rho.eigenvalues X)) := by
  show Matrix.diagonal rho.eigenvalues * inverseResponse rho
    (centralizerPart rho.eigenvalues X) = inverseResponse rho
    (centralizerPart rho.eigenvalues X) * Matrix.diagonal rho.eigenvalues
  ext i j
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases h : rho.eigenvalues i = rho.eigenvalues j <;>
    simp [inverseResponse, centralizerPart, h, mul_comm]

/-- Actual vertical/centralizer density split with the certified inverse
Kubo response. If `X` is symmetric, `orbit_generator_skew` supplies the real
orthogonal Lie algebra generator. -/
theorem orbit_bkm_decomposition (rho : FaithfulDensityState n) (X : Mat) :
    ∃ A L : Mat,
      Commute (Matrix.diagonal rho.eigenvalues) L ∧
      X = (A * Matrix.diagonal rho.eigenvalues - Matrix.diagonal rho.eigenvalues * A) +
        kuboResponse rho L ∧
      densityMetric rho (A * Matrix.diagonal rho.eigenvalues - Matrix.diagonal rho.eigenvalues * A)
        (kuboResponse rho L) = 0 := by
  refine ⟨orbitGenerator rho.eigenvalues X,
    inverseResponse rho (centralizerPart rho.eigenvalues X), horizontal_score_commutes rho X, ?_, ?_⟩
  · rw [response_inverse, ← orbit_part_commutator]
    unfold orbitPart
    abel
  · rw [response_inverse, ← orbit_part_commutator]
    exact density_orthogonal rho X X

end Density

section NoncommutativityWitness

/-- Closed `2 × 2` real matrix non-commutativity witness (Trap T16). -/
theorem coarseGrainedOrbit_noncomm_witness_real :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A := by
  refine ⟨!![0, 1; 1, 0], !![1, 1; 1, 0], ?_⟩
  intro h
  have h01 := congr_fun (congr_fun h 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h01

end NoncommutativityWitness

end InfoGeometry.Canonical.CoarseGrainedOrbitFibration
