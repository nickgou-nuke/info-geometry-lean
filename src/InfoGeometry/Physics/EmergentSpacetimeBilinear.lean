/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.LinearAlgebra.Matrix.Trace
import InfoGeometry.Algebra.FiniteSpinAlgebra
import InfoGeometry.Clifford.Cl55DyadicMoritaBridge
import InfoGeometry.Physics.MatrixTraceBimodulePairingNative
import InfoGeometry.Clifford.CliffordReadoutBilinear

/-!
# Finite Cl(5,5) Krein bilinear readout

This owner formalizes only the finite kernel-checkable layer:

* a real `32 = 16 + 16` signature operator on the native spinor carrier;
* the associated Krein bra and rank-one density dyad;
* scalar operator readout by matrix trace;
* a symmetric anticommutator metric shadow;
* transport of both readouts through the already-proved
  `cl55SpinorAlgEquiv : Cl55 ≃ₐ[ℝ] Matrix (Fin 32) (Fin 32) ℝ`.

No theorem here identifies the coordinate readout with a spacetime manifold,
Einstein metric, Tomita--Takesaki modular conjugation, or gravitational field.
Those require separate analytic/geometric bridge data.
-/

noncomputable section

namespace InfoGeometry.Physics.EmergentSpacetimeBilinear

open Matrix
open InfoGeometry.Clifford.Clifford55
open InfoGeometry.Clifford.SpinorRep

abbrev Spinor32 : Type := InfoGeometry.Clifford.Clifford55.Spinor32
abbrev Mat32 : Type := InfoGeometry.Clifford.Clifford55.Mat32

/-- Coordinate sign for the fixed `16 + 16` Krein splitting. -/
def kreinSign (i : Fin 32) : ℝ :=
  if (i : Nat) < 16 then 1 else -1

/-- Diagonal fundamental symmetry with `16` positive and `16` negative entries. -/
def kreinEta : Mat32 :=
  Matrix.diagonal kreinSign

@[simp] theorem kreinEta_diag (i : Fin 32) :
    kreinEta i i = kreinSign i := by
  simp [kreinEta]

/-- The coordinate Krein dual of a real spinor.  This identifies the algebraic
row functional with its coefficient vector in the standard basis. -/
def kreinBra (psi : Spinor32) : Spinor32 :=
  fun i => kreinSign i * psi i

/-- Rank-one Krein density dyad `|psi><psi|_eta`. -/
def kreinDensity (psi : Spinor32) : Mat32 :=
  ketBra psi (kreinBra psi)

@[simp] theorem kreinDensity_apply (psi : Spinor32) (i j : Fin 32) :
    kreinDensity psi i j = psi i * (kreinSign j * psi j) := by
  rfl

/-- Scalar state/operator readout `Tr(rho_eta(psi) A)`. -/
def spacetimeCoordinate (psi : Spinor32) (A : Mat32) : ℝ :=
  Matrix.trace (kreinDensity psi * A)

@[simp] theorem spacetimeCoordinate_zero_operator (psi : Spinor32) :
    spacetimeCoordinate psi 0 = 0 := by
  simp [spacetimeCoordinate]

/-- The finite metric shadow obtained from the symmetrized operator product. -/
def emergentMetric (psi : Spinor32) (A B : Mat32) : ℝ :=
  (1 / 2 : ℝ) *
    (spacetimeCoordinate psi (A * B) + spacetimeCoordinate psi (B * A))

/-- The anticommutator metric shadow is symmetric by construction. -/
theorem emergentMetric_symm (psi : Spinor32) (A B : Mat32) :
    emergentMetric psi A B = emergentMetric psi B A := by
  simp [emergentMetric, add_comm]

/-- The coordinate readout is exactly the native trace pairing of the Krein
density with the supplied operator. -/
theorem spacetimeCoordinate_eq_tracePairingNative (psi : Spinor32) (A : Mat32) :
    spacetimeCoordinate psi A = tracePairingNative (kreinDensity psi) A := by
  rfl

/-- Pull the scalar coordinate readout back to the native Clifford carrier. -/
def cliffordCoordinate (psi : Spinor32) (x : Cl55) : ℝ :=
  spacetimeCoordinate psi (cl55SpinorAlgEquiv x)

/-- Pull the symmetric anticommutator metric shadow back to `Cl(5,5)`. -/
def cliffordMetric (psi : Spinor32) (x y : Cl55) : ℝ :=
  emergentMetric psi (cl55SpinorAlgEquiv x) (cl55SpinorAlgEquiv y)

/-- Clifford-side metric symmetry. -/
theorem cliffordMetric_symm (psi : Spinor32) (x y : Cl55) :
    cliffordMetric psi x y = cliffordMetric psi y x := by
  exact emergentMetric_symm psi (cl55SpinorAlgEquiv x) (cl55SpinorAlgEquiv y)

/-- The Clifford pullback is the expectation of the native algebra product,
using multiplicativity of `cl55SpinorAlgEquiv`. -/
theorem cliffordMetric_eq_product_readout (psi : Spinor32) (x y : Cl55) :
    cliffordMetric psi x y =
      (1 / 2 : ℝ) *
        (cliffordCoordinate psi (x * y) + cliffordCoordinate psi (y * x)) := by
  simp [cliffordMetric, emergentMetric, cliffordCoordinate, map_mul]

/-- The finite readout depends only on the dyadic density and the operator image;
this is the exact bridge to the preceding Morita reconstruction owner. -/
theorem cliffordCoordinate_dyadic_readback (psi : Spinor32) (x : Cl55) :
    cliffordCoordinate psi x =
      Matrix.trace (kreinDensity psi * cl55SpinorAlgEquiv x) := by
  rfl

/-! ## Native grade-one restriction and its exact degeneracy criterion

The scalar below is the signed Krein norm squared, not the positive Euclidean
norm squared.  Nonzero spinors can have zero scalar readout.  The metric here
is on the existing ten-dimensional vector carrier `V55`; no identification
with a tangent bundle or a four-dimensional spacetime is asserted.
-/

local instance : Invertible (2 : ℝ) :=
  invertibleOfNonzero (two_ne_zero : (2 : ℝ) ≠ 0)

/-- The state unit readout is exactly its signed Krein norm squared. -/
theorem spacetimeCoordinate_one_eq_signed_norm (psi : Spinor32) :
    spacetimeCoordinate psi (1 : Mat32) =
      ∑ i : Fin 32, kreinSign i * (psi i) ^ 2 := by
  simp only [spacetimeCoordinate, mul_one, Matrix.trace, Matrix.diag_apply,
    kreinDensity_apply]
  apply Finset.sum_congr rfl
  intro i hi
  simpa only [pow_two] using mul_left_comm (psi i) (kreinSign i) (psi i)

@[simp] theorem cliffordCoordinate_one (psi : Spinor32) :
    cliffordCoordinate psi (1 : Cl55) = spacetimeCoordinate psi (1 : Mat32) := by
  simp [cliffordCoordinate]

/-- The existing Clifford readout as a real linear functional. -/
def cliffordCoordinateLinear (psi : Spinor32) : Cl55 →ₗ[ℝ] ℝ where
  toFun := cliffordCoordinate psi
  map_add' x y := by
    simp only [cliffordCoordinate, map_add, spacetimeCoordinate,
      Matrix.mul_add, Matrix.trace_add]
  map_smul' c x := by
    simp [cliffordCoordinate, spacetimeCoordinate, map_smul, Matrix.mul_smul]

@[simp] theorem cliffordCoordinateLinear_apply (psi : Spinor32) (x : Cl55) :
    cliffordCoordinateLinear psi x = cliffordCoordinate psi x := rfl

/-- On native Clifford vectors, the anticommutator metric is the associated
bilinear form multiplied by the state unit readout. -/
theorem cliffordMetric_ι55 (psi : Spinor32) (v w : V55) :
    cliffordMetric psi (ι55 v) (ι55 w) =
      spacetimeCoordinate psi (1 : Mat32) * QuadraticMap.associated Q55 v w := by
  rw [cliffordMetric_eq_product_readout]
  simpa only [cliffordCoordinateLinear_apply, cliffordCoordinate_one] using
    InfoGeometry.Clifford.CliffordReadoutBilinear.gradeOne_anticommutator_readout
      Q55 (cliffordCoordinateLinear psi) v w

/-- Exact diagonal readout, retaining the native quadratic form's sign. -/
theorem cliffordMetric_ι55_self (psi : Spinor32) (v : V55) :
    cliffordMetric psi (ι55 v) (ι55 v) =
      spacetimeCoordinate psi (1 : Mat32) * Q55 v := by
  rw [cliffordMetric_ι55, QuadraticMap.associated_eq_self_apply ℝ Q55]

/-- Both quadratic factors of the diagonal readout in the existing coordinates. -/
theorem cliffordMetric_ι55_self_eq_signed_norm (psi : Spinor32) (v : V55) :
    cliffordMetric psi (ι55 v) (ι55 v) =
      (∑ i : Fin 32, kreinSign i * (psi i) ^ 2) *
        ((∑ i : Fin 5, (v.1 i) ^ 2) - ∑ i : Fin 5, (v.2 i) ^ 2) := by
  rw [cliffordMetric_ι55_self, spacetimeCoordinate_one_eq_signed_norm, Q55_apply]

/-- Coordinate formula for the bilinear form associated with the existing
native split quadratic form. -/
theorem Q55_associated_apply (v w : V55) :
    QuadraticMap.associated Q55 v w =
      (∑ i : Fin 5, v.1 i * w.1 i) - ∑ i : Fin 5, v.2 i * w.2 i := by
  rw [QuadraticMap.associated_apply, invOf_smul_eq_iff, two_smul]
  change QuadraticMap.polar Q55 v w =
    ((∑ i : Fin 5, v.1 i * w.1 i) - ∑ i : Fin 5, v.2 i * w.2 i) +
      ((∑ i : Fin 5, v.1 i * w.1 i) - ∑ i : Fin 5, v.2 i * w.2 i)
  simp [QuadraticMap.polar, Q55_apply, Fin.sum_univ_succ] <;> ring

/-- Nondegeneracy of the actual native `Q55` associated form, proved by
pairing against each existing positive and negative coordinate vector. -/
theorem Q55_associated_nondegenerate :
    (QuadraticMap.associated Q55).Nondegenerate := by
  constructor
  · intro v hv
    apply Prod.ext
    · funext i
      have hi := hv (e_pos i)
      simpa [Q55_associated_apply, e_pos, mul_ite, ite_mul] using hi
    · funext i
      have hi := hv (f_neg i)
      simpa [Q55_associated_apply, f_neg, mul_ite, ite_mul] using hi
  · intro v hv
    apply Prod.ext
    · funext i
      have hi := hv (e_pos i)
      simpa [Q55_associated_apply, e_pos, mul_ite, ite_mul] using hi
    · funext i
      have hi := hv (f_neg i)
      simpa [Q55_associated_apply, f_neg, mul_ite, ite_mul] using hi

/-- The actual native grade-one metric bundled as a real bilinear form. -/
def gradeOneMetric (psi : Spinor32) : LinearMap.BilinForm ℝ V55 :=
  InfoGeometry.Clifford.CliffordReadoutBilinear.gradeOneReadoutBilin
    Q55 (cliffordCoordinateLinear psi)

@[simp] theorem gradeOneMetric_apply (psi : Spinor32) (v w : V55) :
    gradeOneMetric psi v w = cliffordMetric psi (ι55 v) (ι55 w) := by
  rw [cliffordMetric_eq_product_readout]
  rfl

/-- The scalar relation holds as an equality of bilinear forms. -/
theorem gradeOneMetric_eq_smul_associated (psi : Spinor32) :
    gradeOneMetric psi =
      spacetimeCoordinate psi (1 : Mat32) • QuadraticMap.associated Q55 := by
  simpa only [gradeOneMetric, cliffordCoordinateLinear_apply,
    cliffordCoordinate_one] using
    InfoGeometry.Clifford.CliffordReadoutBilinear.gradeOneReadoutBilin_eq_smul_associated
      Q55 (cliffordCoordinateLinear psi)

/-- The native split base form is nondegenerate, so only a zero state unit
readout can make its grade-one anticommutator metric degenerate. -/
theorem gradeOneMetric_nondegenerate_iff (psi : Spinor32) :
    (gradeOneMetric psi).Nondegenerate ↔
      spacetimeCoordinate psi (1 : Mat32) ≠ 0 := by
  rw [gradeOneMetric_eq_smul_associated]
  exact InfoGeometry.Core.bilinForm_smul_nondegenerate_iff
    (QuadraticMap.associated Q55) Q55_associated_nondegenerate
    (spacetimeCoordinate psi (1 : Mat32))

/-- The nondegeneracy criterion in the concrete spinor coordinates. -/
theorem gradeOneMetric_nondegenerate_iff_signed_norm_ne_zero (psi : Spinor32) :
    (gradeOneMetric psi).Nondegenerate ↔
      (∑ i : Fin 32, kreinSign i * (psi i) ^ 2) ≠ 0 := by
  rw [gradeOneMetric_nondegenerate_iff, spacetimeCoordinate_one_eq_signed_norm]

/-- A zero signed unit readout annihilates the entire grade-one metric. -/
theorem gradeOneMetric_eq_zero_of_unit_readout_eq_zero
    (psi : Spinor32) (hpsi : spacetimeCoordinate psi (1 : Mat32) = 0) :
    gradeOneMetric psi = 0 := by
  rw [gradeOneMetric_eq_smul_associated, hpsi, zero_smul]

end InfoGeometry.Physics.EmergentSpacetimeBilinear

end noncomputable section

