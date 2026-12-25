/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.OperatorAlgebra.PeirceSpine.Basic
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Module.Submodule.LinearMap

set_option autoImplicit false

/-!
# Homogeneous quasi-Peirce algebra and additive observable forms

For `E * E = λ • E`, the homogeneous complement is `Q = λ • 1 - E`
and the grading is `Z = E + E - λ • 1`. Left multiplication by `Z`
squares to `λ ^ 2 • id`; its anticommuting locus is a native submodule.
The statements use an associative, possibly noncommutative algebra, with no
division by `λ` or by two. The four observable forms use an arbitrary additive
homomorphism; scalar factors therefore remain inside that homomorphism.

This source is a new reconstruction from the saved theorem inventory. It must
receive its own native validation and does not inherit historical acceptance.
-/

namespace InfoGeometry.Algebraic.HomogeneousQuasiPeirce

open InfoGeometry.OperatorAlgebra.PeirceSpine

section RingIdentities

variable {A : Type*} [Ring A] {Z X Y : A}

/-- Anticommutation is preserved by multiplication on the left by the grading. -/
theorem mul_anticommutes (hX : anticomm Z X = 0) :
    anticomm Z (Z * X) = 0 := by
  calc
    anticomm Z (Z * X) = Z * anticomm Z X := by
      unfold anticomm
      noncomm_ring
    _ = 0 := by rw [hX, mul_zero]

/-- A Jordan product with a graded left input becomes a weighted commutator. -/
theorem anticomm_left_mul (hY : anticomm Z Y = 0) :
    anticomm (Z * X) Y = Z * InfoGeometry.OperatorAlgebra.PeirceSpine.comm X Y := by
  have hYZ : Y * Z = -(Z * Y) := by
    exact eq_neg_of_add_eq_zero_right hY
  unfold anticomm InfoGeometry.OperatorAlgebra.PeirceSpine.comm
  calc
    Z * X * Y + Y * (Z * X) = Z * X * Y + (Y * Z) * X := by
      rw [mul_assoc Y Z X]
    _ = Z * (X * Y - Y * X) := by rw [hYZ]; noncomm_ring

/-- The corresponding right-input identity has the opposite sign. -/
theorem anticomm_right_mul (hX : anticomm Z X = 0) :
    anticomm X (Z * Y) = -(Z * InfoGeometry.OperatorAlgebra.PeirceSpine.comm X Y) := by
  have hXZ : X * Z = -(Z * X) := eq_neg_of_add_eq_zero_right hX
  unfold anticomm InfoGeometry.OperatorAlgebra.PeirceSpine.comm
  calc
    X * (Z * Y) + Z * Y * X = (X * Z) * Y + Z * Y * X := by
      rw [mul_assoc X Z Y]
    _ = -(Z * (X * Y - Y * X)) := by rw [hXZ]; noncomm_ring

theorem comm_left_mul (hY : anticomm Z Y = 0) :
    InfoGeometry.OperatorAlgebra.PeirceSpine.comm (Z * X) Y = Z * anticomm X Y := by
  have hYZ : Y * Z = -(Z * Y) := eq_neg_of_add_eq_zero_right hY
  unfold InfoGeometry.OperatorAlgebra.PeirceSpine.comm anticomm
  calc
    Z * X * Y - Y * (Z * X) = Z * X * Y - (Y * Z) * X := by
      rw [mul_assoc Y Z X]
    _ = Z * (X * Y + Y * X) := by rw [hYZ]; noncomm_ring

theorem comm_right_mul (hX : anticomm Z X = 0) :
    InfoGeometry.OperatorAlgebra.PeirceSpine.comm X (Z * Y) = -(Z * anticomm X Y) := by
  have hXZ : X * Z = -(Z * X) := eq_neg_of_add_eq_zero_right hX
  unfold InfoGeometry.OperatorAlgebra.PeirceSpine.comm anticomm
  calc
    X * (Z * Y) - Z * Y * X = (X * Z) * Y - Z * Y * X := by
      rw [mul_assoc X Z Y]
    _ = -(Z * (X * Y + Y * X)) := by rw [hXZ]; noncomm_ring

/-- The double action retains the full noncommutative product and `Z²`. -/
theorem anticomm_mul_mul (hX : X * Z = -(Z * X)) :
    (Z * X) * (Z * Y) = -((Z * Z) * (X * Y)) := by
  calc
    (Z * X) * (Z * Y) = Z * (X * (Z * Y)) := by rw [mul_assoc]
    _ = Z * ((X * Z) * Y) := by congr 1; exact (mul_assoc X Z Y).symm
    _ = (Z * (X * Z)) * Y := by exact (mul_assoc Z (X * Z) Y).symm
    _ = (Z * (-(Z * X))) * Y := by rw [hX]
    _ = -(Z * (Z * X) * Y) := by rw [mul_neg, neg_mul]
    _ = -((Z * Z) * (X * Y)) := by congr 1; simp only [mul_assoc]

theorem anticomm_products_mul (hX : anticomm Z X = 0) (hY : anticomm Z Y = 0) :
    anticomm (Z * X) (Z * Y) = -(Z * Z * anticomm X Y) := by
  rw [anticomm_left_mul (mul_anticommutes hY), comm_right_mul hX]
  noncomm_ring

end RingIdentities

section Homogeneous

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- The polynomial quasi-idempotent relation, including the zero parameter. -/
def QuasiIdempotent (lam : R) (E : A) : Prop := E * E = lam • E

def homogeneousComplement (lam : R) (E : A) : A := lam • 1 - E

def homogeneousGrading (lam : R) (E : A) : A := E + E - lam • 1

theorem add_complement (lam : R) (E : A) :
    E + homogeneousComplement lam E = lam • (1 : A) := by
  unfold homogeneousComplement
  abel

theorem grading_eq_sub_complement (lam : R) (E : A) :
    homogeneousGrading lam E = E - homogeneousComplement lam E := by
  unfold homogeneousGrading homogeneousComplement
  abel

variable {lam : R} {E : A}

theorem mul_complement_eq_zero (hE : QuasiIdempotent lam E) :
    E * homogeneousComplement lam E = 0 := by
  change E * (lam • 1 - E) = 0
  rw [mul_sub, mul_smul_comm, mul_one, hE, sub_self]

theorem complement_mul_eq_zero (hE : QuasiIdempotent lam E) :
    homogeneousComplement lam E * E = 0 := by
  change (lam • 1 - E) * E = 0
  rw [sub_mul, smul_mul_assoc, one_mul, hE, sub_self]

theorem complement_quasiIdempotent (hE : QuasiIdempotent lam E) :
    QuasiIdempotent lam (homogeneousComplement lam E) := by
  change homogeneousComplement lam E * homogeneousComplement lam E =
    lam • homogeneousComplement lam E
  calc
    homogeneousComplement lam E * homogeneousComplement lam E =
        (lam • 1 - E) * homogeneousComplement lam E := rfl
    _ = lam • homogeneousComplement lam E := by
      rw [sub_mul, mul_complement_eq_zero hE, smul_mul_assoc, one_mul, sub_zero]

theorem grading_mul (hE : QuasiIdempotent lam E) :
    homogeneousGrading lam E * E = lam • E := by
  rw [grading_eq_sub_complement, sub_mul, complement_mul_eq_zero hE, sub_zero]
  exact hE

theorem mul_grading (hE : QuasiIdempotent lam E) :
    E * homogeneousGrading lam E = lam • E := by
  rw [grading_eq_sub_complement, mul_sub, mul_complement_eq_zero hE, sub_zero]
  exact hE

theorem grading_mul_complement (hE : QuasiIdempotent lam E) :
    homogeneousGrading lam E * homogeneousComplement lam E =
      -(lam • homogeneousComplement lam E) := by
  have hQ : homogeneousComplement lam E * homogeneousComplement lam E =
      lam • homogeneousComplement lam E := complement_quasiIdempotent hE
  rw [grading_eq_sub_complement, sub_mul, mul_complement_eq_zero hE, hQ, zero_sub]

theorem complement_mul_grading (hE : QuasiIdempotent lam E) :
    homogeneousComplement lam E * homogeneousGrading lam E =
      -(lam • homogeneousComplement lam E) := by
  have hQ : homogeneousComplement lam E * homogeneousComplement lam E =
      lam • homogeneousComplement lam E := complement_quasiIdempotent hE
  rw [grading_eq_sub_complement, mul_sub, complement_mul_eq_zero hE, hQ, zero_sub]

/-- The scalar-square law is valid without cancelling or inverting a scalar. -/
theorem grading_sq (hE : QuasiIdempotent lam E) :
    homogeneousGrading lam E * homogeneousGrading lam E = lam ^ 2 • (1 : A) := by
  have hQ : homogeneousComplement lam E * homogeneousComplement lam E =
      lam • homogeneousComplement lam E := complement_quasiIdempotent hE
  calc
    homogeneousGrading lam E * homogeneousGrading lam E =
        (E - homogeneousComplement lam E) * (E - homogeneousComplement lam E) := by
      rw [grading_eq_sub_complement]
    _ = E * E - E * homogeneousComplement lam E - homogeneousComplement lam E * E +
        homogeneousComplement lam E * homogeneousComplement lam E := by noncomm_ring
    _ = lam • E + lam • homogeneousComplement lam E := by
      rw [hE, mul_complement_eq_zero hE, complement_mul_eq_zero hE, hQ]
      abel
    _ = lam • (E + homogeneousComplement lam E) := (smul_add _ _ _).symm
    _ = lam ^ 2 • (1 : A) := by rw [add_complement, smul_smul, pow_two]

/-- Homogeneous double commutation equals the sum of the two ordered corners. -/
theorem double_comm_eq_corners (hE : QuasiIdempotent lam E) (S : A) :
    InfoGeometry.OperatorAlgebra.PeirceSpine.comm E (InfoGeometry.OperatorAlgebra.PeirceSpine.comm E S) = E * S * homogeneousComplement lam E +
      homogeneousComplement lam E * S * E := by
  calc
    InfoGeometry.OperatorAlgebra.PeirceSpine.comm E (InfoGeometry.OperatorAlgebra.PeirceSpine.comm E S) =
        (E * E) * S + S * (E * E) - (E * S * E + E * S * E) := by
      unfold InfoGeometry.OperatorAlgebra.PeirceSpine.comm
      noncomm_ring
    _ = lam • (E * S) + lam • (S * E) - (E * S * E + E * S * E) := by
      rw [hE, smul_mul_assoc, mul_smul_comm]
    _ = E * S * homogeneousComplement lam E + homogeneousComplement lam E * S * E := by
      simp only [homogeneousComplement, sub_mul, mul_sub, smul_mul_assoc,
        mul_smul_comm, one_mul, mul_one]
      abel

theorem grading_comm_eq_double_comm (hE : QuasiIdempotent lam E) (S : A) :
    homogeneousGrading lam E * InfoGeometry.OperatorAlgebra.PeirceSpine.comm E S = InfoGeometry.OperatorAlgebra.PeirceSpine.comm E (InfoGeometry.OperatorAlgebra.PeirceSpine.comm E S) := by
  calc
    homogeneousGrading lam E * InfoGeometry.OperatorAlgebra.PeirceSpine.comm E S =
        (E * E) * S + (E * E) * S - (E * S * E + E * S * E) -
          (lam • (1 : A)) * E * S + (lam • (1 : A)) * S * E := by
      unfold homogeneousGrading InfoGeometry.OperatorAlgebra.PeirceSpine.comm
      noncomm_ring
    _ = lam • (E * S) + lam • (S * E) - (E * S * E + E * S * E) := by
      rw [hE]
      simp only [smul_mul_assoc, one_mul]
      abel
    _ = InfoGeometry.OperatorAlgebra.PeirceSpine.comm E (InfoGeometry.OperatorAlgebra.PeirceSpine.comm E S) := by
      rw [double_comm_eq_corners hE]
      simp only [homogeneousComplement, sub_mul, mul_sub, smul_mul_assoc,
        mul_smul_comm, one_mul, mul_one]
      abel

/-- The global three-way identity; the corner sum has no extra factor of two. -/
theorem homogeneous_three_way_law (hE : QuasiIdempotent lam E) (S : A) :
    homogeneousGrading lam E * InfoGeometry.OperatorAlgebra.PeirceSpine.comm E S = InfoGeometry.OperatorAlgebra.PeirceSpine.comm E (InfoGeometry.OperatorAlgebra.PeirceSpine.comm E S) ∧
      InfoGeometry.OperatorAlgebra.PeirceSpine.comm E (InfoGeometry.OperatorAlgebra.PeirceSpine.comm E S) = E * S * homogeneousComplement lam E +
        homogeneousComplement lam E * S * E :=
  ⟨grading_comm_eq_double_comm hE S, double_comm_eq_corners hE S⟩

/-- Native left multiplication on the actual algebra. -/
def homogeneousOperator (lam : R) (E : A) : A →ₗ[R] A :=
  LinearMap.mulLeft R (homogeneousGrading lam E)

@[simp] theorem homogeneousOperator_apply (lam : R) (E X : A) :
    homogeneousOperator lam E X = homogeneousGrading lam E * X := rfl

theorem homogeneousOperator_sq (hE : QuasiIdempotent lam E) :
    homogeneousOperator lam E ∘ₗ homogeneousOperator lam E =
      lam ^ 2 • (LinearMap.id : A →ₗ[R] A) := by
  ext X
  change homogeneousGrading lam E * (homogeneousGrading lam E * X) = lam ^ 2 • X
  rw [← mul_assoc, grading_sq hE, smul_mul_assoc, one_mul]

theorem homogeneousOperator_sq_one {E : A} (hE : QuasiIdempotent (1 : R) E) :
    homogeneousOperator (1 : R) E ∘ₗ homogeneousOperator (1 : R) E = LinearMap.id := by
  simpa using homogeneousOperator_sq hE

theorem homogeneousOperator_sq_zero {E : A} (hE : QuasiIdempotent (0 : R) E) :
    homogeneousOperator (0 : R) E ∘ₗ homogeneousOperator (0 : R) E = 0 := by
  simpa using homogeneousOperator_sq hE

/-- The anticommuting locus is the kernel of an actual linear map. -/
def horizon (lam : R) (E : A) : Submodule R A :=
  LinearMap.ker (LinearMap.mulLeft R (homogeneousGrading lam E) +
    LinearMap.mulRight R (homogeneousGrading lam E))

theorem mem_horizon_iff (lam : R) (E X : A) :
    X ∈ horizon lam E ↔ anticomm (homogeneousGrading lam E) X = 0 := Iff.rfl

theorem grading_anticomm_eq (lam : R) (E X : A) :
    anticomm (homogeneousGrading lam E) X =
      (2 : ℕ) • (E * X + X * E) - (2 : ℕ) • (lam • X) := by
  simp only [anticomm, homogeneousGrading, add_mul, sub_mul, mul_add, mul_sub,
    smul_mul_assoc, mul_smul_comm, one_mul, mul_one, two_nsmul]
  abel

/-- This equation keeps its characteristic-two information; no cancellation occurs. -/
theorem mem_horizon_iff_homogeneous (lam : R) (E X : A) :
    X ∈ horizon lam E ↔ (2 : ℕ) • (E * X + X * E) = (2 : ℕ) • (lam • X) := by
  rw [mem_horizon_iff, grading_anticomm_eq, sub_eq_zero]

theorem homogeneousOperator_mem_horizon {X : A} (hX : X ∈ horizon lam E) :
    homogeneousOperator lam E X ∈ horizon lam E := by
  exact mul_anticommutes hX

/-- Restriction to the native anticommuting submodule. -/
def horizonOperator (lam : R) (E : A) : horizon lam E →ₗ[R] horizon lam E :=
  (homogeneousOperator lam E).restrict (fun _ hX => homogeneousOperator_mem_horizon hX)

@[simp] theorem horizonOperator_apply (lam : R) (E : A) (X : horizon lam E) :
    (horizonOperator lam E X : A) = homogeneousOperator lam E X := rfl

theorem horizonOperator_sq (hE : QuasiIdempotent lam E) :
    horizonOperator lam E ∘ₗ horizonOperator lam E =
      lam ^ 2 • (LinearMap.id : horizon lam E →ₗ[R] horizon lam E) := by
  apply LinearMap.ext
  intro X
  apply Subtype.ext
  change homogeneousGrading lam E * (homogeneousGrading lam E * (X : A)) = lam ^ 2 • (X : A)
  rw [← mul_assoc, grading_sq hE, smul_mul_assoc, one_mul]

theorem upper_corner_mul_eq_zero (hE : QuasiIdempotent lam E) (S T : A) :
    (E * S * homogeneousComplement lam E) * (E * T * homogeneousComplement lam E) = 0 := by
  calc
    (E * S * homogeneousComplement lam E) * (E * T * homogeneousComplement lam E) =
        E * S * (homogeneousComplement lam E * E) * T * homogeneousComplement lam E := by
      noncomm_ring
    _ = 0 := by rw [complement_mul_eq_zero hE]; simp

theorem lower_corner_mul_eq_zero (hE : QuasiIdempotent lam E) (S T : A) :
    (homogeneousComplement lam E * S * E) * (homogeneousComplement lam E * T * E) = 0 := by
  calc
    (homogeneousComplement lam E * S * E) * (homogeneousComplement lam E * T * E) =
        homogeneousComplement lam E * S * (E * homogeneousComplement lam E) * T * E := by
      noncomm_ring
    _ = 0 := by rw [mul_complement_eq_zero hE]; simp

theorem homogeneousOperator_upper_corner (hE : QuasiIdempotent lam E) (S : A) :
    homogeneousOperator lam E (E * S * homogeneousComplement lam E) =
      lam • (E * S * homogeneousComplement lam E) := by
  change homogeneousGrading lam E * (E * S * homogeneousComplement lam E) = _
  rw [← mul_assoc, ← mul_assoc, grading_mul hE]
  simp only [smul_mul_assoc]

theorem homogeneousOperator_lower_corner (hE : QuasiIdempotent lam E) (S : A) :
    homogeneousOperator lam E (homogeneousComplement lam E * S * E) =
      -(lam • (homogeneousComplement lam E * S * E)) := by
  change homogeneousGrading lam E * (homogeneousComplement lam E * S * E) = _
  rw [← mul_assoc, ← mul_assoc, grading_mul_complement hE]
  simp only [neg_mul, smul_mul_assoc]

theorem upper_corner_mul_grading (hE : QuasiIdempotent lam E) (S : A) :
    (E * S * homogeneousComplement lam E) * homogeneousGrading lam E =
      -(lam • (E * S * homogeneousComplement lam E)) := by
  rw [mul_assoc, complement_mul_grading hE]
  simp only [mul_neg, mul_smul_comm]

theorem lower_corner_mul_grading (hE : QuasiIdempotent lam E) (S : A) :
    (homogeneousComplement lam E * S * E) * homogeneousGrading lam E =
      lam • (homogeneousComplement lam E * S * E) := by
  rw [mul_assoc, mul_grading hE]
  simp only [mul_smul_comm]

theorem upper_corner_mem_horizon (hE : QuasiIdempotent lam E) (S : A) :
    E * S * homogeneousComplement lam E ∈ horizon lam E := by
  rw [mem_horizon_iff]
  change homogeneousOperator lam E (E * S * homogeneousComplement lam E) +
    (E * S * homogeneousComplement lam E) * homogeneousGrading lam E = 0
  rw [homogeneousOperator_upper_corner hE, upper_corner_mul_grading hE, add_neg_cancel]

theorem lower_corner_mem_horizon (hE : QuasiIdempotent lam E) (S : A) :
    homogeneousComplement lam E * S * E ∈ horizon lam E := by
  rw [mem_horizon_iff]
  change homogeneousOperator lam E (homogeneousComplement lam E * S * E) +
    (homogeneousComplement lam E * S * E) * homogeneousGrading lam E = 0
  rw [homogeneousOperator_lower_corner hE, lower_corner_mul_grading hE, neg_add_cancel]

end Homogeneous

section AdditiveForms

variable {A M : Type*} [Ring A] [AddCommGroup M]

/-- Pull back an additive observable along actual left multiplication. -/
def leftWeighted (φ : A →+ M) (Z : A) : A →+ M :=
  φ.comp (AddMonoidHom.mulLeft Z)

@[simp] theorem leftWeighted_apply (φ : A →+ M) (Z X : A) :
    leftWeighted φ Z X = φ (Z * X) := rfl

/-- The symmetric, unnormalised Jordan readout, additive in each argument. -/
def jordanPair (φ : A →+ M) : A →+ A →+ M where
  toFun X :=
    { toFun := fun Y => φ (anticomm X Y)
      map_zero' := by simp [anticomm]
      map_add' := by
        intro Y Z
        simp only [anticomm, mul_add, add_mul, map_add]
        abel }
  map_zero' := by ext Y; simp [anticomm]
  map_add' := by
    intro X Y
    ext Z
    change φ (anticomm (X + Y) Z) = φ (anticomm X Z) + φ (anticomm Y Z)
    simp only [anticomm, mul_add, add_mul, map_add]
    abel

/-- The alternating commutator readout, additive in each argument. -/
def commutatorPair (φ : A →+ M) : A →+ A →+ M where
  toFun X :=
    { toFun := fun Y => φ (InfoGeometry.OperatorAlgebra.PeirceSpine.comm X Y)
      map_zero' := by simp [InfoGeometry.OperatorAlgebra.PeirceSpine.comm]
      map_add' := by
        intro Y Z
        simp only [InfoGeometry.OperatorAlgebra.PeirceSpine.comm, mul_add, add_mul, map_sub, map_add]
        abel }
  map_zero' := by ext Y; simp [InfoGeometry.OperatorAlgebra.PeirceSpine.comm]
  map_add' := by
    intro X Y
    ext Z
    change φ (InfoGeometry.OperatorAlgebra.PeirceSpine.comm (X + Y) Z) =
      φ (InfoGeometry.OperatorAlgebra.PeirceSpine.comm X Z) +
        φ (InfoGeometry.OperatorAlgebra.PeirceSpine.comm Y Z)
    simp only [InfoGeometry.OperatorAlgebra.PeirceSpine.comm, mul_add, add_mul, map_sub, map_add]
    abel

def twistedJordanPair (φ : A →+ M) (Z : A) : A →+ A →+ M :=
  jordanPair (leftWeighted φ Z)

def twistedCommutatorPair (φ : A →+ M) (Z : A) : A →+ A →+ M :=
  commutatorPair (leftWeighted φ Z)

@[simp] theorem jordanPair_apply (φ : A →+ M) (X Y : A) :
    jordanPair φ X Y = φ (anticomm X Y) := rfl

@[simp] theorem commutatorPair_apply (φ : A →+ M) (X Y : A) :
    commutatorPair φ X Y = φ (InfoGeometry.OperatorAlgebra.PeirceSpine.comm X Y) := rfl

@[simp] theorem twistedJordanPair_apply (φ : A →+ M) (Z X Y : A) :
    twistedJordanPair φ Z X Y = φ (Z * anticomm X Y) := rfl

@[simp] theorem twistedCommutatorPair_apply (φ : A →+ M) (Z X Y : A) :
    twistedCommutatorPair φ Z X Y = φ (Z * InfoGeometry.OperatorAlgebra.PeirceSpine.comm X Y) := rfl

theorem jordanPair_symm (φ : A →+ M) (X Y : A) :
    jordanPair φ X Y = jordanPair φ Y X := by
  simp only [jordanPair_apply, anticomm, add_comm]

theorem commutatorPair_skew (φ : A →+ M) (X Y : A) :
    commutatorPair φ X Y = -commutatorPair φ Y X := by
  simp only [commutatorPair_apply, InfoGeometry.OperatorAlgebra.PeirceSpine.comm, map_sub]
  abel

theorem commutatorPair_self (φ : A →+ M) (X : A) :
    commutatorPair φ X X = 0 := by simp [InfoGeometry.OperatorAlgebra.PeirceSpine.comm]

theorem twistedJordanPair_symm (φ : A →+ M) (Z X Y : A) :
    twistedJordanPair φ Z X Y = twistedJordanPair φ Z Y X :=
  jordanPair_symm (leftWeighted φ Z) X Y

theorem twistedCommutatorPair_skew (φ : A →+ M) (Z X Y : A) :
    twistedCommutatorPair φ Z X Y = -twistedCommutatorPair φ Z Y X :=
  commutatorPair_skew (leftWeighted φ Z) X Y

theorem twistedCommutatorPair_self (φ : A →+ M) (Z X : A) :
    twistedCommutatorPair φ Z X X = 0 := commutatorPair_self (leftWeighted φ Z) X

variable (φ : A →+ M) {Z X Y : A}

theorem jordanPair_left_mul (hY : anticomm Z Y = 0) :
    jordanPair φ (Z * X) Y = twistedCommutatorPair φ Z X Y := by
  simp only [jordanPair_apply, twistedCommutatorPair_apply, anticomm_left_mul hY]

theorem jordanPair_right_mul (hX : anticomm Z X = 0) :
    jordanPair φ X (Z * Y) = -twistedCommutatorPair φ Z X Y := by
  rw [jordanPair_apply, anticomm_right_mul hX, map_neg, twistedCommutatorPair_apply]

theorem jordanPair_skew_compatibility
    (hX : anticomm Z X = 0) (hY : anticomm Z Y = 0) :
    jordanPair φ (Z * X) Y + jordanPair φ X (Z * Y) = 0 := by
  rw [jordanPair_left_mul φ hY, jordanPair_right_mul φ hX, add_neg_cancel]

theorem twistedJordanPair_left_mul (hY : anticomm Z Y = 0) :
    twistedJordanPair φ Z (Z * X) Y = φ (Z * Z * InfoGeometry.OperatorAlgebra.PeirceSpine.comm X Y) := by
  rw [twistedJordanPair_apply, anticomm_left_mul hY, ← mul_assoc]

theorem twistedJordanPair_right_mul (hX : anticomm Z X = 0) :
    twistedJordanPair φ Z X (Z * Y) = -φ (Z * Z * InfoGeometry.OperatorAlgebra.PeirceSpine.comm X Y) := by
  rw [twistedJordanPair_apply, anticomm_right_mul hX, mul_neg, map_neg, ← mul_assoc]

theorem twistedJordanPair_skew_compatibility
    (hX : anticomm Z X = 0) (hY : anticomm Z Y = 0) :
    twistedJordanPair φ Z (Z * X) Y + twistedJordanPair φ Z X (Z * Y) = 0 := by
  rw [twistedJordanPair_left_mul φ hY, twistedJordanPair_right_mul φ hX, add_neg_cancel]

/-- Vanishing of both ordered products annihilates all four observable readouts. -/
theorem quartet_eq_zero_of_products_eq_zero (hXY : X * Y = 0) (hYX : Y * X = 0) :
    jordanPair φ X Y = 0 ∧ twistedCommutatorPair φ Z X Y = 0 ∧
      twistedJordanPair φ Z X Y = 0 ∧ commutatorPair φ X Y = 0 := by
  simp [anticomm, InfoGeometry.OperatorAlgebra.PeirceSpine.comm, hXY, hYX]

end AdditiveForms

section HomogeneousForms

variable {R A M : Type*} [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M]
variable (φ : A →+ M) {lam : R} {E X Y : A}

/-- The second fundamental form carries `λ²` inside an arbitrary additive readout. -/
theorem homogeneous_twistedJordanPair_left (hE : QuasiIdempotent lam E)
    (hY : Y ∈ horizon lam E) :
    twistedJordanPair φ (homogeneousGrading lam E) (homogeneousOperator lam E X) Y =
      φ (lam ^ 2 • InfoGeometry.OperatorAlgebra.PeirceSpine.comm X Y) := by
  rw [homogeneousOperator_apply, twistedJordanPair_left_mul φ hY,
    grading_sq hE, smul_mul_assoc, one_mul]

theorem homogeneous_jordanPair_anti_invariance (hE : QuasiIdempotent lam E)
    (hX : X ∈ horizon lam E) (hY : Y ∈ horizon lam E) :
    jordanPair φ (homogeneousOperator lam E X) (homogeneousOperator lam E Y) =
      -φ (lam ^ 2 • anticomm X Y) := by
  rw [jordanPair_apply, homogeneousOperator_apply, homogeneousOperator_apply,
    anticomm_products_mul hX hY, map_neg, grading_sq hE, smul_mul_assoc, one_mul]

theorem homogeneous_twistedJordanPair_anti_invariance (hE : QuasiIdempotent lam E)
    (hX : X ∈ horizon lam E) (hY : Y ∈ horizon lam E) :
    twistedJordanPair φ (homogeneousGrading lam E)
      (homogeneousOperator lam E X) (homogeneousOperator lam E Y) =
      -φ (lam ^ 2 • (homogeneousGrading lam E * anticomm X Y)) := by
  rw [twistedJordanPair_apply, homogeneousOperator_apply, homogeneousOperator_apply,
    anticomm_products_mul hX hY, mul_neg, map_neg, grading_sq hE,
    smul_mul_assoc, one_mul, mul_smul_comm]

theorem jordanPair_anti_invariance_one (hE : QuasiIdempotent (1 : R) E)
    (hX : X ∈ horizon (1 : R) E) (hY : Y ∈ horizon (1 : R) E) :
    jordanPair φ (homogeneousOperator (1 : R) E X) (homogeneousOperator (1 : R) E Y) =
      -jordanPair φ X Y := by
  simpa using homogeneous_jordanPair_anti_invariance φ hE hX hY

theorem twistedJordanPair_anti_invariance_one (hE : QuasiIdempotent (1 : R) E)
    (hX : X ∈ horizon (1 : R) E) (hY : Y ∈ horizon (1 : R) E) :
    twistedJordanPair φ (homogeneousGrading (1 : R) E)
      (homogeneousOperator (1 : R) E X) (homogeneousOperator (1 : R) E Y) =
      -twistedJordanPair φ (homogeneousGrading (1 : R) E) X Y := by
  simpa using homogeneous_twistedJordanPair_anti_invariance φ hE hX hY

theorem twistedJordanPair_left_one (hE : QuasiIdempotent (1 : R) E)
    (hY : Y ∈ horizon (1 : R) E) :
    twistedJordanPair φ (homogeneousGrading (1 : R) E)
      (homogeneousOperator (1 : R) E X) Y = commutatorPair φ X Y := by
  simpa using homogeneous_twistedJordanPair_left φ hE hY

theorem upper_corner_quartet_eq_zero (hE : QuasiIdempotent lam E) (S T : A) :
    let X := E * S * homogeneousComplement lam E
    let Y := E * T * homogeneousComplement lam E
    jordanPair φ X Y = 0 ∧ twistedCommutatorPair φ (homogeneousGrading lam E) X Y = 0 ∧
      twistedJordanPair φ (homogeneousGrading lam E) X Y = 0 ∧ commutatorPair φ X Y = 0 :=
  quartet_eq_zero_of_products_eq_zero φ
    (upper_corner_mul_eq_zero hE S T) (upper_corner_mul_eq_zero hE T S)

theorem lower_corner_quartet_eq_zero (hE : QuasiIdempotent lam E) (S T : A) :
    let X := homogeneousComplement lam E * S * E
    let Y := homogeneousComplement lam E * T * E
    jordanPair φ X Y = 0 ∧ twistedCommutatorPair φ (homogeneousGrading lam E) X Y = 0 ∧
      twistedJordanPair φ (homogeneousGrading lam E) X Y = 0 ∧ commutatorPair φ X Y = 0 :=
  quartet_eq_zero_of_products_eq_zero φ
    (lower_corner_mul_eq_zero hE S T) (lower_corner_mul_eq_zero hE T S)

end HomogeneousForms

section CyclicForms

variable {A M : Type*} [Ring A] [AddCommGroup M]
variable (τ : A →+ M) (hcyc : ∀ X Y : A, τ (X * Y) = τ (Y * X))
include hcyc

theorem commutatorPair_eq_zero_of_cyclic (X Y : A) : commutatorPair τ X Y = 0 := by
  simp only [commutatorPair_apply, InfoGeometry.OperatorAlgebra.PeirceSpine.comm, map_sub, hcyc X Y, sub_self]

theorem jordanPair_eq_double_of_cyclic (X Y : A) :
    jordanPair τ X Y = τ (X * Y) + τ (X * Y) := by
  rw [jordanPair_apply, anticomm, map_add, hcyc Y X]

/-- Weighted reversal uses cyclicity and one actual anticommutation hypothesis. -/
theorem cyclic_weighted_reverse {Z X : A} (hX : anticomm Z X = 0) (Y : A) :
    τ (Z * Y * X) = -τ (Z * X * Y) := by
  have hXZ : X * Z = -(Z * X) := eq_neg_of_add_eq_zero_right hX
  calc
    τ (Z * Y * X) = τ (X * (Z * Y)) := hcyc (Z * Y) X
    _ = τ ((X * Z) * Y) := by rw [mul_assoc]
    _ = -τ (Z * X * Y) := by rw [hXZ, neg_mul, map_neg]

theorem twistedJordanPair_eq_zero_of_cyclic {Z X : A}
    (hX : anticomm Z X = 0) (Y : A) : twistedJordanPair τ Z X Y = 0 := by
  rw [twistedJordanPair_apply, anticomm, mul_add, map_add]
  simp only [← mul_assoc]
  rw [cyclic_weighted_reverse τ hcyc hX Y, add_neg_cancel]

theorem twistedCommutatorPair_eq_double_of_cyclic {Z X : A}
    (hX : anticomm Z X = 0) (Y : A) :
    twistedCommutatorPair τ Z X Y = τ (Z * X * Y) + τ (Z * X * Y) := by
  rw [twistedCommutatorPair_apply, InfoGeometry.OperatorAlgebra.PeirceSpine.comm, mul_sub, map_sub]
  simp only [← mul_assoc]
  rw [cyclic_weighted_reverse τ hcyc hX Y, sub_neg_eq_add]

theorem oddPair_eq_zero_of_cyclic {Z X : A} (hX : anticomm Z X = 0) (Y : A) :
    twistedJordanPair τ Z X Y = 0 ∧ commutatorPair τ X Y = 0 :=
  ⟨twistedJordanPair_eq_zero_of_cyclic τ hcyc hX Y,
    commutatorPair_eq_zero_of_cyclic τ hcyc X Y⟩

end CyclicForms

end InfoGeometry.Algebraic.HomogeneousQuasiPeirce
