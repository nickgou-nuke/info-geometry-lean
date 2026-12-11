/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Algebra.ZornAlternativeLaws
import InfoGeometry.Canonical.ParaComplexNeutralForm
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Tactic.Linarith

/-!
# The concrete real Zorn Peirce neutral form

The off-diagonal six-plane is a native submodule of the actual Zorn carrier.
Its involution reuses `zornWheelJ`; its metric is the normalized existing
`zornEmergentMetric`. All conditions of the generic neutral-form interface
are proved, including nondegeneracy. The fundamental alternating form is
identified with the existing chiral supertrace of the actual commutator.

These are statements on a real vector space. They do not assert integrability,
closedness of a homogeneous differential form, or para-Kähler geometry on a
quotient manifold.
-/

noncomputable section

namespace InfoGeometry.Canonical.ZornPeirceParaHermitian

open InfoGeometry.Algebra
open InfoGeometry.Algebra.ZornVectorMatrix
open InfoGeometry.Canonical.ParaComplexConnection

/-- The actual off-diagonal Peirce six-plane. -/
def peirceSpace : Submodule ℝ (ZornVectorMatrix ℝ) where
  carrier := {X | X.a = 0 ∧ X.b = 0}
  zero_mem' := ⟨rfl, rfl⟩
  add_mem' := by
    intro X Y hX hY
    change X.a + Y.a = 0 ∧ X.b + Y.b = 0
    simp [hX.1, hX.2, hY.1, hY.2]
  smul_mem' := by
    intro c X hX
    change c * X.a = 0 ∧ c * X.b = 0
    simp [hX.1, hX.2]

/-- Coordinates on the actual submodule, with inverse given by the existing velocity. -/
def coordinates : peirceSpace ≃ₗ[ℝ] ZornVec3 ℝ × ZornVec3 ℝ where
  toFun X := (X.val.v, X.val.w)
  invFun u := ⟨zornVelocityQ u.1 u.2, rfl, rfl⟩
  left_inv X := by
    apply Subtype.ext
    ext i <;> simp [zornVelocityQ, X.property.1, X.property.2]
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance : FiniteDimensional ℝ peirceSpace :=
  FiniteDimensional.of_injective coordinates.toLinearMap coordinates.injective

theorem peirceSpace_finrank : Module.finrank ℝ peirceSpace = 6 := by
  rw [coordinates.finrank_eq]
  simp [Module.finrank_prod, ZornVec3]

/-- The existing wheel map restricted and bundled on the actual six-plane. -/
def tau : peirceSpace →ₗ[ℝ] peirceSpace where
  toFun X := ⟨zornWheelJ X.val.v X.val.w, rfl, rfl⟩
  map_add' X Y := by
    apply Subtype.ext
    ext i <;> simp [zornWheelJ, zvm_add_def, add]
    ring
  map_smul' c X := by
    apply Subtype.ext
    ext i <;> simp [zornWheelJ, zvm_smul_def, smul]

/-- The actual Zorn wheel is the two-copy grading in the Peirce coordinates. -/
theorem coordinates_tau (X : peirceSpace) :
    coordinates (tau X) = (splitProduct (V := ZornVec3 ℝ)).tau (coordinates X) := rfl

theorem tau_sq (X : peirceSpace) : tau (tau X) = X := by
  apply coordinates.injective
  rw [coordinates_tau, coordinates_tau]
  exact (splitProduct (V := ZornVec3 ℝ)).tau_sq (coordinates X)

/-- A constructed instance of the existing linear para-complex interface. -/
def paraComplex : ParaComplexStructure peirceSpace where
  tau := tau
  tau_sq := tau_sq

/-- The native form is minus one half the owner metric, matching norm polarization. -/
def metric : LinearMap.BilinForm ℝ peirceSpace :=
  let f : peirceSpace → peirceSpace → ℝ :=
    fun X Y => (-1 / 2 : ℝ) * zornEmergentMetric X.val Y.val
  LinearMap.mk₂ ℝ f
    (by
      intro X Y Z
      have h : f (X + Y) Z = f X Z + f Y Z := by
        simp [f, zornEmergentMetric, zvm_add_def, add, ZornVec3.dot,
          Fin.sum_univ_three]
        ring
      exact h)
    (by
      intro c X Y
      have h : f (c • X) Y = c • f X Y := by
        simp [f, zornEmergentMetric, zvm_smul_def, smul, ZornVec3.dot,
          Fin.sum_univ_three, smul_eq_mul]
        ring
      exact h)
    (by
      intro X Y Z
      have h : f X (Y + Z) = f X Y + f X Z := by
        simp [f, zornEmergentMetric, zvm_add_def, add, ZornVec3.dot,
          Fin.sum_univ_three]
        ring
      exact h)
    (by
      intro c X Y
      have h : f X (c • Y) = c • f X Y := by
        simp [f, zornEmergentMetric, zvm_smul_def, smul, ZornVec3.dot,
          Fin.sum_univ_three, smul_eq_mul]
        ring
      exact h)

theorem metric_symmetric (X Y : peirceSpace) : metric X Y = metric Y X := by
  simp [metric, zornEmergentMetric, ZornVec3.dot_comm]
  ring

theorem metric_self_eq_norm (X : peirceSpace) :
    metric X X = ZornVectorMatrix.norm X.val := by
  simp [metric, zornEmergentMetric, ZornVectorMatrix.norm, X.property.1, X.property.2,
    ZornVec3.dot_comm]
  ring

theorem metric_anti_isometry (X Y : peirceSpace) :
    metric (tau X) (tau Y) = -metric X Y := by
  simp [metric, tau, zornWheelJ, zornEmergentMetric, ZornVec3.dot_neg_left,
    ZornVec3.dot_neg_right]
  ring

/-- The full metric is nondegenerate; upper/lower basis probes detect every coordinate. -/
theorem metric_nondegenerate (X : peirceSpace)
    (h : ∀ Y, metric X Y = 0) : X = 0 := by
  have hv : X.val.v = 0 := by
    funext i
    have hi := h ⟨V i, rfl, rfl⟩
    simp [metric, zornEmergentMetric, V] at hi
    exact hi
  have hw : X.val.w = 0 := by
    funext i
    have hi := h ⟨U i, rfl, rfl⟩
    simp [metric, zornEmergentMetric, U] at hi
    exact hi
  apply Subtype.ext
  ext i <;> simp [X.property.1, X.property.2, hv, hw]

/-- All fields are concrete proofs on the actual Zorn submodule. -/
def neutralDatum : ParaComplexNeutralForm.Datum paraComplex where
  form := metric
  symmetric := metric_symmetric
  anti_isometry := metric_anti_isometry

/-- Cross nondegeneracy is derived by the existing owner from ambient nondegeneracy. -/
def nondegenerateDatum : ParaComplexNeutralForm.NondegenerateDatum paraComplex :=
  ParaComplexNeutralForm.Datum.toNondegenerateDatum paraComplex neutralDatum
    metric_nondegenerate

/-- Half the actual Gamma commutator, rather than Gamma conjugation. -/
theorem tau_eq_half_commutator (X : peirceSpace) :
    (tau X).val = (1 / 2 : ℝ) • (zornGamma * X.val - X.val * zornGamma) := by
  have hx : zornVelocityQ X.val.v X.val.w = X.val := by
    ext i <;> simp [zornVelocityQ, X.property.1, X.property.2]
  have h := zorn_orientability_flow_clifford_casimir_and_affine_wavelet
    (0 : ℝ) 0 0 0 0 X.val.v X.val.w 0 0
  change zornWheelJ X.val.v X.val.w = _
  rw [← hx, h.1, h.2.1, _root_.sub_neg_eq_add, ← two_smul ℝ,
    _root_.smul_smul]
  norm_num [zornVelocityQ]

theorem mem_plusEigenspace_iff (X : peirceSpace) :
    X ∈ plusEigenspace paraComplex ↔ X.val.w = 0 := by
  rw [ParaComplexConnection.mem_plusEigenspace_iff]
  constructor
  · intro h
    have hw := congrArg (fun Y : peirceSpace => Y.val.w) h
    funext i
    have hi := congrFun hw i
    change -X.val.w i = X.val.w i at hi
    change X.val.w i = 0
    linarith
  · intro hw
    apply Subtype.ext
    ext i <;> simp [paraComplex, tau, zornWheelJ, X.property.1, X.property.2, hw]

theorem mem_minusEigenspace_iff (X : peirceSpace) :
    X ∈ minusEigenspace paraComplex ↔ X.val.v = 0 := by
  rw [ParaComplexConnection.mem_minusEigenspace_iff]
  constructor
  · intro h
    have hv := congrArg (fun Y : peirceSpace => Y.val.v) h
    funext i
    have hi := congrFun hv i
    change X.val.v i = -X.val.v i at hi
    change X.val.v i = 0
    linarith
  · intro hv
    apply Subtype.ext
    ext i <;> simp [paraComplex, tau, zornWheelJ, zvm_neg_def, neg,
      X.property.1, X.property.2, hv]

theorem peircePlus_coe (X : peirceSpace) :
    (peircePlus paraComplex X).val = zornPeirce12 X.val := by
  ext i <;> simp [peircePlus, paraComplex, tau, zornWheelJ, zornPeirce12,
    zvm_add_def, zvm_smul_def, add, smul, X.property.1, X.property.2]
  ring

theorem peirceMinus_coe (X : peirceSpace) :
    (peirceMinus paraComplex X).val = zornPeirce21 X.val := by
  ext i <;> simp [peirceMinus, paraComplex, tau, zornWheelJ, zornPeirce21,
    _root_.sub_eq_add_neg, zvm_add_def, zvm_neg_def, zvm_smul_def,
    add, neg, smul, X.property.1, X.property.2]
  ring

/-- The two isotropic eigenspaces each have dimension three. -/
theorem peirce_eigenspace_finranks :
    Module.finrank ℝ (plusEigenspace paraComplex) = 3 ∧
      Module.finrank ℝ (minusEigenspace paraComplex) = 3 := by
  have hs := ParaComplexNeutralForm.finrank_peirce_sum paraComplex
  have he := ParaComplexNeutralForm.finrank_peirce_eq paraComplex nondegenerateDatum
  rw [peirceSpace_finrank] at hs
  omega

/-- The fundamental bilinear form of the constructed neutral metric and involution. -/
def fundamentalForm : LinearMap.BilinForm ℝ peirceSpace :=
  metric.compl₁₂ tau LinearMap.id

theorem fundamentalForm_curvature (X Y : peirceSpace) :
    fundamentalForm X Y = (-1 / 2 : ℝ) * zornEmergentCurvature X.val Y.val := by
  simp [fundamentalForm, metric, tau, zornWheelJ, zornEmergentMetric,
    zornEmergentCurvature, ZornVec3.dot_neg_left]
  ring

/-- The precise normalization of the existing chiral supertrace. -/
theorem fundamentalForm_supertrace (X Y : peirceSpace) :
    fundamentalForm X Y = (-1 / 4 : ℝ) * zornSupertrace (zornComm X.val Y.val) := by
  have h := (zorn_scalar_readout_associator_and_supertrace_curvature
    X.val Y.val (0 : ZornVectorMatrix ℝ) 0 0 0).1
  rw [fundamentalForm_curvature, h]
  ring

theorem fundamentalForm_isAlt : fundamentalForm.IsAlt := by
  intro X
  rw [fundamentalForm_curvature]
  simp [zornEmergentCurvature, ZornVec3.dot_comm]

theorem fundamentalForm_nondegenerate (X : peirceSpace)
    (h : ∀ Y, fundamentalForm X Y = 0) : X = 0 := by
  have ht : tau X = 0 := metric_nondegenerate (tau X) h
  have hh := congrArg tau ht
  simpa only [tau_sq, map_zero] using hh

theorem fundamentalForm_upper_lower :
    fundamentalForm ⟨U 0, rfl, rfl⟩ ⟨V 0, rfl, rfl⟩ = (-1 / 2 : ℝ) := by
  rw [fundamentalForm_curvature]
  norm_num [zornEmergentCurvature, U, V, ZornVec3.basis]

end InfoGeometry.Canonical.ZornPeirceParaHermitian

end
