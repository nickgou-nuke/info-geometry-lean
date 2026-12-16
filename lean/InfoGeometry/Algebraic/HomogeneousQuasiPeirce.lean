/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Tactic.NoncommRing

/-!
# Homogeneous quasi-Peirce algebra and additive observable pairs

An associative `R`-algebra and the relation `E * E = lam • E` suffice for the
homogeneous complement, grading, and anticommuting horizon. No scalar is inverted.
The observable quartet consists of curried additive homomorphisms; scalar
bilinearity, nondegeneracy, and manifold geometry are not asserted.
-/

set_option autoImplicit false

namespace InfoGeometry.Algebraic.HomogeneousQuasiPeirce

/-- Left multiplication by `Z` preserves its anticommuting locus. -/
theorem mul_anticommutes {A : Type*} [Ring A] {Z X : A}
    (hX : X * Z = -(Z * X)) : (Z * X) * Z = -(Z * (Z * X)) := by
  rw [mul_assoc, hX, mul_neg]

section Homogeneous

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- The homogeneous idempotent equation, including the square-zero parameter. -/
def QuasiIdempotent (E : A) (lam : R) : Prop := E * E = lam • E

/-- The homogeneous complementary element. -/
def homogeneousComplement (E : A) (lam : R) : A := lam • (1 : A) - E

/-- The division-free grading element. -/
def homogeneousGrading (E : A) (lam : R) : A := E + E - lam • (1 : A)

theorem add_complement (E : A) (lam : R) :
    E + homogeneousComplement E lam = lam • (1 : A) := by
  unfold homogeneousComplement
  abel

theorem grading_eq_sub_complement (E : A) (lam : R) :
    homogeneousGrading E lam = E - homogeneousComplement E lam := by
  unfold homogeneousGrading homogeneousComplement
  abel

/-- The anticommutator expansion, valid without cancelling two. -/
theorem grading_anticomm_eq (E : A) (lam : R) (X : A) :
    X * homogeneousGrading E lam + homogeneousGrading E lam * X =
      (2 : R) • (E * X + X * E) - (2 * lam) • X := by
  rw [two_smul, two_mul, add_smul]
  unfold homogeneousGrading
  simp only [mul_sub, mul_add, sub_mul, add_mul, mul_smul_comm,
    smul_mul_assoc, mul_one, one_mul]
  abel

theorem mul_complement_eq_zero {E : A} {lam : R} (hE : QuasiIdempotent E lam) :
    E * homogeneousComplement E lam = 0 := by
  change E * (lam • (1 : A) - E) = 0
  rw [mul_sub, mul_smul_comm, mul_one, hE, sub_self]

theorem complement_mul_eq_zero {E : A} {lam : R} (hE : QuasiIdempotent E lam) :
    homogeneousComplement E lam * E = 0 := by
  change (lam • (1 : A) - E) * E = 0
  rw [sub_mul, smul_mul_assoc, one_mul, hE, sub_self]

theorem complement_quasiIdempotent {E : A} {lam : R}
    (hE : QuasiIdempotent E lam) : QuasiIdempotent (homogeneousComplement E lam) lam := by
  change homogeneousComplement E lam * (lam • (1 : A) - E) =
    lam • homogeneousComplement E lam
  rw [mul_sub, mul_smul_comm, mul_one, complement_mul_eq_zero hE, sub_zero]

theorem grading_mul {E : A} {lam : R} (hE : QuasiIdempotent E lam) :
    homogeneousGrading E lam * E = lam • E := by
  change (E + E - lam • (1 : A)) * E = lam • E
  rw [sub_mul, add_mul, smul_mul_assoc, one_mul, hE]
  abel

theorem mul_grading {E : A} {lam : R} (hE : QuasiIdempotent E lam) :
    E * homogeneousGrading E lam = lam • E := by
  change E * (E + E - lam • (1 : A)) = lam • E
  rw [mul_sub, mul_add, mul_smul_comm, mul_one, hE]
  abel

theorem grading_mul_complement {E : A} {lam : R} (hE : QuasiIdempotent E lam) :
    homogeneousGrading E lam * homogeneousComplement E lam =
      -(lam • homogeneousComplement E lam) := by
  rw [grading_eq_sub_complement, sub_mul, mul_complement_eq_zero hE,
    complement_quasiIdempotent hE, zero_sub]

theorem complement_mul_grading {E : A} {lam : R} (hE : QuasiIdempotent E lam) :
    homogeneousComplement E lam * homogeneousGrading E lam =
      -(lam • homogeneousComplement E lam) := by
  rw [grading_eq_sub_complement, mul_sub, complement_mul_eq_zero hE,
    complement_quasiIdempotent hE, zero_sub]

theorem grading_sq {E : A} {lam : R} (hE : QuasiIdempotent E lam) :
    homogeneousGrading E lam * homogeneousGrading E lam = (lam * lam) • (1 : A) := by
  calc
    homogeneousGrading E lam * homogeneousGrading E lam =
        E * E - E * homogeneousComplement E lam - homogeneousComplement E lam * E +
          homogeneousComplement E lam * homogeneousComplement E lam := by
      rw [grading_eq_sub_complement]
      noncomm_ring
    _ = lam • E + lam • homogeneousComplement E lam := by
      rw [hE, mul_complement_eq_zero hE, complement_mul_eq_zero hE,
        complement_quasiIdempotent hE]
      abel
    _ = lam • (E + homogeneousComplement E lam) := (smul_add lam E _).symm
    _ = (lam * lam) • (1 : A) := by rw [add_complement, smul_smul]

/-- Left multiplication by the homogeneous grading, as a native linear map. -/
def homogeneousOperator (E : A) (lam : R) : A →ₗ[R] A where
  toFun X := homogeneousGrading E lam * X
  map_add' X Y := mul_add _ X Y
  map_smul' r X := mul_smul_comm r _ X

@[simp] theorem homogeneousOperator_apply (E : A) (lam : R) (X : A) :
    homogeneousOperator E lam X = homogeneousGrading E lam * X := rfl

theorem homogeneousOperator_sq {E : A} {lam : R} (hE : QuasiIdempotent E lam)
    (X : A) : homogeneousOperator E lam (homogeneousOperator E lam X) = (lam * lam) • X := by
  change homogeneousGrading E lam * (homogeneousGrading E lam * X) = _
  rw [← mul_assoc, grading_sq hE, smul_mul_assoc, one_mul]

theorem homogeneousOperator_sq_one {E : A} (hE : QuasiIdempotent E (1 : R))
    (X : A) : homogeneousOperator E (1 : R) (homogeneousOperator E (1 : R) X) = X := by
  simpa using homogeneousOperator_sq hE X

theorem homogeneousOperator_sq_zero {E : A} (hE : QuasiIdempotent E (0 : R))
    (X : A) : homogeneousOperator E (0 : R) (homogeneousOperator E (0 : R) X) = 0 := by
  simpa using homogeneousOperator_sq hE X

/-- The actual anticommuting locus, without cancellation of two. -/
def horizon (E : A) (lam : R) : Submodule R A where
  carrier := {X | X * homogeneousGrading E lam = -(homogeneousGrading E lam * X)}
  zero_mem' := by simp
  add_mem' {X Y} hX hY := by
    change (X + Y) * homogeneousGrading E lam = -(homogeneousGrading E lam * (X + Y))
    rw [add_mul, mul_add, hX, hY, neg_add]
  smul_mem' r X hX := by
    change (r • X) * homogeneousGrading E lam = -(homogeneousGrading E lam * (r • X))
    rw [smul_mul_assoc, mul_smul_comm, hX, smul_neg]

@[simp] theorem mem_horizon_iff (E : A) (lam : R) (X : A) :
    X ∈ horizon E lam ↔ X * homogeneousGrading E lam = -(homogeneousGrading E lam * X) :=
  Iff.rfl

theorem mem_horizon_iff_homogeneous (E : A) (lam : R) (X : A) :
    X ∈ horizon E lam ↔ (2 : R) • (E * X + X * E) = (2 * lam) • X := by
  rw [mem_horizon_iff]
  constructor
  · intro hX
    apply sub_eq_zero.mp
    rw [← grading_anticomm_eq E lam X, hX]
    simp
  · intro hX
    apply eq_neg_iff_add_eq_zero.mpr
    rw [grading_anticomm_eq, hX, sub_self]

theorem homogeneousOperator_mem_horizon {E : A} {lam : R} {X : A}
    (hX : X ∈ horizon E lam) : homogeneousOperator E lam X ∈ horizon E lam := by
  exact mul_anticommutes ((mem_horizon_iff E lam X).mp hX)

/-- Restriction of the homogeneous operator to its invariant native submodule. -/
def horizonOperator (E : A) (lam : R) : horizon E lam →ₗ[R] horizon E lam where
  toFun X := ⟨homogeneousOperator E lam X, homogeneousOperator_mem_horizon X.property⟩
  map_add' X Y := by
    apply Subtype.ext
    exact (homogeneousOperator E lam).map_add X Y
  map_smul' r X := by
    apply Subtype.ext
    exact (homogeneousOperator E lam).map_smul r X

@[simp] theorem horizonOperator_apply (E : A) (lam : R) (X : horizon E lam) :
    (horizonOperator E lam X : A) = homogeneousOperator E lam X := rfl

theorem horizonOperator_sq {E : A} {lam : R} (hE : QuasiIdempotent E lam) :
    (horizonOperator E lam).comp (horizonOperator E lam) =
      (lam * lam) • (LinearMap.id : horizon E lam →ₗ[R] horizon E lam) := by
  apply LinearMap.ext
  intro X
  apply Subtype.ext
  change homogeneousOperator E lam (homogeneousOperator E lam (X : A)) = (lam * lam) • (X : A)
  exact homogeneousOperator_sq hE X

theorem grading_comm_eq_double_comm {E : A} {lam : R}
    (hE : QuasiIdempotent E lam) (S : A) :
    homogeneousGrading E lam * (E * S - S * E) =
      E * (E * S - S * E) - (E * S - S * E) * E := by
  have hdouble : E * (E * S - S * E) - (E * S - S * E) * E =
      lam • (E * S) + lam • (S * E) - (E * S * E + E * S * E) := by
    calc
      _ = (E * E) * S + S * (E * E) - (E * S * E + E * S * E) := by noncomm_ring
      _ = _ := by rw [hE, smul_mul_assoc, mul_smul_comm]
  rw [hdouble]
  calc
    _ = (E * E) * S + (E * E) * S - (E * S * E + E * S * E) -
        (lam • (1 : A)) * (E * S) + (lam • (1 : A)) * (S * E) := by
      unfold homogeneousGrading
      noncomm_ring
    _ = _ := by
      rw [hE]
      simp only [smul_mul_assoc, one_mul]
      abel

theorem double_comm_eq_corners {E : A} {lam : R}
    (hE : QuasiIdempotent E lam) (S : A) :
    E * (E * S - S * E) - (E * S - S * E) * E =
      E * S * homogeneousComplement E lam + homogeneousComplement E lam * S * E := by
  calc
    _ = (E * E) * S + S * (E * E) - (E * S * E + E * S * E) := by noncomm_ring
    _ = lam • (E * S) + lam • (S * E) - (E * S * E + E * S * E) := by
      rw [hE, smul_mul_assoc, mul_smul_comm]
    _ = _ := by
      unfold homogeneousComplement
      simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
      abel

/-- The global three-way identity; the corner sum has no extra factor of two. -/
theorem homogeneous_three_way_law {E : A} {lam : R}
    (hE : QuasiIdempotent E lam) (S : A) :
    homogeneousGrading E lam * (E * S - S * E) =
        E * (E * S - S * E) - (E * S - S * E) * E ∧
      E * (E * S - S * E) - (E * S - S * E) * E =
        E * S * homogeneousComplement E lam + homogeneousComplement E lam * S * E :=
  ⟨grading_comm_eq_double_comm hE S, double_comm_eq_corners hE S⟩

theorem homogeneousOperator_upper_corner {E : A} {lam : R}
    (hE : QuasiIdempotent E lam) (S : A) :
    homogeneousOperator E lam (E * S * homogeneousComplement E lam) =
      lam • (E * S * homogeneousComplement E lam) := by
  simp only [homogeneousOperator_apply, ← mul_assoc, grading_mul hE, smul_mul_assoc]

theorem homogeneousOperator_lower_corner {E : A} {lam : R}
    (hE : QuasiIdempotent E lam) (S : A) :
    homogeneousOperator E lam (homogeneousComplement E lam * S * E) =
      -(lam • (homogeneousComplement E lam * S * E)) := by
  simp only [homogeneousOperator_apply, ← mul_assoc, grading_mul_complement hE,
    neg_mul, smul_mul_assoc]

theorem upper_corner_mul_grading {E : A} {lam : R}
    (hE : QuasiIdempotent E lam) (S : A) :
    (E * S * homogeneousComplement E lam) * homogeneousGrading E lam =
      -(lam • (E * S * homogeneousComplement E lam)) := by
  calc
    _ = E * S * (homogeneousComplement E lam * homogeneousGrading E lam) := mul_assoc _ _ _
    _ = _ := by rw [complement_mul_grading hE, mul_neg, mul_smul_comm]

theorem lower_corner_mul_grading {E : A} {lam : R}
    (hE : QuasiIdempotent E lam) (S : A) :
    (homogeneousComplement E lam * S * E) * homogeneousGrading E lam =
      lam • (homogeneousComplement E lam * S * E) := by
  calc
    _ = homogeneousComplement E lam * S * (E * homogeneousGrading E lam) := mul_assoc _ _ _
    _ = _ := by rw [mul_grading hE, mul_smul_comm]

theorem upper_corner_mem_horizon {E : A} {lam : R}
    (hE : QuasiIdempotent E lam) (S : A) :
    E * S * homogeneousComplement E lam ∈ horizon E lam := by
  change (E * S * homogeneousComplement E lam) * homogeneousGrading E lam =
    -(homogeneousOperator E lam (E * S * homogeneousComplement E lam))
  rw [upper_corner_mul_grading hE, homogeneousOperator_upper_corner hE]

theorem lower_corner_mem_horizon {E : A} {lam : R}
    (hE : QuasiIdempotent E lam) (S : A) :
    homogeneousComplement E lam * S * E ∈ horizon E lam := by
  change (homogeneousComplement E lam * S * E) * homogeneousGrading E lam =
    -(homogeneousOperator E lam (homogeneousComplement E lam * S * E))
  rw [lower_corner_mul_grading hE, homogeneousOperator_lower_corner hE, neg_neg]

theorem upper_corner_mul_eq_zero {E : A} {lam : R}
    (hE : QuasiIdempotent E lam) (S T : A) :
    (E * S * homogeneousComplement E lam) * (E * T * homogeneousComplement E lam) = 0 := by
  calc
    _ = E * S * (homogeneousComplement E lam * E) * T * homogeneousComplement E lam := by
      noncomm_ring
    _ = 0 := by rw [complement_mul_eq_zero hE]; simp

theorem lower_corner_mul_eq_zero {E : A} {lam : R}
    (hE : QuasiIdempotent E lam) (S T : A) :
    (homogeneousComplement E lam * S * E) * (homogeneousComplement E lam * T * E) = 0 := by
  calc
    _ = homogeneousComplement E lam * S * (E * homogeneousComplement E lam) * T * E := by
      noncomm_ring
    _ = 0 := by rw [mul_complement_eq_zero hE]; simp

end Homogeneous

section RingSwaps

variable {A : Type*} [Ring A]

/-- The first Jordan--Lie swap needs anticommutation of the second input only. -/
theorem anticomm_left_mul {Z X Y : A} (hY : Y * Z = -(Z * Y)) :
    (Z * X) * Y + Y * (Z * X) = Z * (X * Y - Y * X) := by
  calc
    _ = Z * (X * Y) + (Y * Z) * X := by noncomm_ring
    _ = _ := by rw [hY]; noncomm_ring

theorem anticomm_right_mul {Z X Y : A} (hX : X * Z = -(Z * X)) :
    X * (Z * Y) + (Z * Y) * X = -(Z * (X * Y - Y * X)) := by
  calc
    _ = (X * Z) * Y + Z * (Y * X) := by noncomm_ring
    _ = _ := by rw [hX]; noncomm_ring

theorem comm_left_mul {Z X Y : A} (hY : Y * Z = -(Z * Y)) :
    (Z * X) * Y - Y * (Z * X) = Z * (X * Y + Y * X) := by
  calc
    _ = Z * (X * Y) - (Y * Z) * X := by noncomm_ring
    _ = _ := by rw [hY]; noncomm_ring

theorem comm_right_mul {Z X Y : A} (hX : X * Z = -(Z * X)) :
    X * (Z * Y) - (Z * Y) * X = -(Z * (X * Y + Y * X)) := by
  calc
    _ = (X * Z) * Y - Z * (Y * X) := by noncomm_ring
    _ = _ := by rw [hX]; noncomm_ring

theorem anticomm_mul_mul {Z X Y : A} (hX : X * Z = -(Z * X)) :
    (Z * X) * (Z * Y) = -((Z * Z) * (X * Y)) := by
  calc
    _ = Z * (X * Z) * Y := by noncomm_ring
    _ = _ := by rw [hX]; noncomm_ring

end RingSwaps

section Quartet

variable {A M : Type*} [Ring A] [AddCommGroup M]

/-- Composition of an additive readout with left multiplication. -/
def leftWeighted (φ : A →+ M) (Z : A) : A →+ M where
  toFun X := φ (Z * X)
  map_zero' := by simp
  map_add' X Y := by simp only [mul_add, map_add]

@[simp] theorem leftWeighted_apply (φ : A →+ M) (Z X : A) :
    leftWeighted φ Z X = φ (Z * X) := rfl

/-- The Jordan readout, additive in each argument. -/
def jordanPair (φ : A →+ M) : A →+ A →+ M where
  toFun X :=
    { toFun := fun Y => φ (X * Y + Y * X)
      map_zero' := by simp
      map_add' := by
        intro Y W
        simp only [mul_add, add_mul, map_add]
        abel }
  map_zero' := by
    ext Y
    simp
  map_add' X Z := by
    ext Y
    change φ ((X + Z) * Y + Y * (X + Z)) = φ (X * Y + Y * X) + φ (Z * Y + Y * Z)
    simp only [mul_add, add_mul, map_add]
    abel

@[simp] theorem jordanPair_apply (φ : A →+ M) (X Y : A) :
    jordanPair φ X Y = φ (X * Y + Y * X) := rfl

/-- The commutator readout, additive in each argument. -/
def commutatorPair (φ : A →+ M) : A →+ A →+ M where
  toFun X :=
    { toFun := fun Y => φ (X * Y - Y * X)
      map_zero' := by simp
      map_add' := by
        intro Y W
        simp only [mul_add, add_mul, map_sub, map_add]
        abel }
  map_zero' := by
    ext Y
    simp
  map_add' X Z := by
    ext Y
    change φ ((X + Z) * Y - Y * (X + Z)) = φ (X * Y - Y * X) + φ (Z * Y - Y * Z)
    simp only [mul_add, add_mul, map_sub, map_add]
    abel

@[simp] theorem commutatorPair_apply (φ : A →+ M) (X Y : A) :
    commutatorPair φ X Y = φ (X * Y - Y * X) := rfl

/-- The grading-weighted Jordan readout. -/
def twistedJordanPair (φ : A →+ M) (Z : A) : A →+ A →+ M :=
  jordanPair (leftWeighted φ Z)

/-- The grading-weighted commutator readout. -/
def twistedCommutatorPair (φ : A →+ M) (Z : A) : A →+ A →+ M :=
  commutatorPair (leftWeighted φ Z)

@[simp] theorem twistedJordanPair_apply (φ : A →+ M) (Z X Y : A) :
    twistedJordanPair φ Z X Y = φ (Z * (X * Y + Y * X)) := rfl

@[simp] theorem twistedCommutatorPair_apply (φ : A →+ M) (Z X Y : A) :
    twistedCommutatorPair φ Z X Y = φ (Z * (X * Y - Y * X)) := rfl

theorem jordanPair_symm (φ : A →+ M) (X Y : A) :
    jordanPair φ X Y = jordanPair φ Y X := by
  simp only [jordanPair_apply, add_comm]

theorem twistedJordanPair_symm (φ : A →+ M) (Z X Y : A) :
    twistedJordanPair φ Z X Y = twistedJordanPair φ Z Y X :=
  jordanPair_symm (leftWeighted φ Z) X Y

theorem commutatorPair_skew (φ : A →+ M) (X Y : A) :
    commutatorPair φ X Y = -commutatorPair φ Y X := by
  change φ (X * Y - Y * X) = -φ (Y * X - X * Y)
  rw [← map_neg]
  congr 1
  abel

theorem twistedCommutatorPair_skew (φ : A →+ M) (Z X Y : A) :
    twistedCommutatorPair φ Z X Y = -twistedCommutatorPair φ Z Y X :=
  commutatorPair_skew (leftWeighted φ Z) X Y

@[simp] theorem commutatorPair_self (φ : A →+ M) (X : A) :
    commutatorPair φ X X = 0 := by simp

@[simp] theorem twistedCommutatorPair_self (φ : A →+ M) (Z X : A) :
    twistedCommutatorPair φ Z X X = 0 := by simp

theorem jordanPair_left_mul (φ : A →+ M) {Z X Y : A}
    (hY : Y * Z = -(Z * Y)) :
    jordanPair φ (Z * X) Y = twistedCommutatorPair φ Z X Y := by
  change φ ((Z * X) * Y + Y * (Z * X)) = φ (Z * (X * Y - Y * X))
  rw [anticomm_left_mul hY]

theorem jordanPair_right_mul (φ : A →+ M) {Z X Y : A}
    (hX : X * Z = -(Z * X)) :
    jordanPair φ X (Z * Y) = -twistedCommutatorPair φ Z X Y := by
  change φ (X * (Z * Y) + (Z * Y) * X) = -φ (Z * (X * Y - Y * X))
  rw [anticomm_right_mul hX, map_neg]

theorem jordanPair_skew_compatibility (φ : A →+ M) {Z X Y : A}
    (hX : X * Z = -(Z * X)) (hY : Y * Z = -(Z * Y)) :
    jordanPair φ (Z * X) Y + jordanPair φ X (Z * Y) = 0 := by
  rw [jordanPair_left_mul φ hY, jordanPair_right_mul φ hX, add_neg_cancel]

theorem twistedJordanPair_left_mul (φ : A →+ M) {Z X Y : A}
    (hY : Y * Z = -(Z * Y)) :
    twistedJordanPair φ Z (Z * X) Y = φ ((Z * Z) * (X * Y - Y * X)) := by
  change φ (Z * ((Z * X) * Y + Y * (Z * X))) = _
  rw [anticomm_left_mul hY, ← mul_assoc]

theorem twistedJordanPair_right_mul (φ : A →+ M) {Z X Y : A}
    (hX : X * Z = -(Z * X)) :
    twistedJordanPair φ Z X (Z * Y) = -φ ((Z * Z) * (X * Y - Y * X)) := by
  change φ (Z * (X * (Z * Y) + (Z * Y) * X)) = _
  rw [anticomm_right_mul hX, mul_neg, map_neg, ← mul_assoc]

theorem twistedJordanPair_skew_compatibility (φ : A →+ M) {Z X Y : A}
    (hX : X * Z = -(Z * X)) (hY : Y * Z = -(Z * Y)) :
    twistedJordanPair φ Z (Z * X) Y + twistedJordanPair φ Z X (Z * Y) = 0 := by
  rw [twistedJordanPair_left_mul φ hY, twistedJordanPair_right_mul φ hX, add_neg_cancel]

theorem quartet_eq_zero_of_products_eq_zero (φ : A →+ M) (Z : A) {X Y : A}
    (hXY : X * Y = 0) (hYX : Y * X = 0) :
    jordanPair φ X Y = 0 ∧ twistedCommutatorPair φ Z X Y = 0 ∧
      twistedJordanPair φ Z X Y = 0 ∧ commutatorPair φ X Y = 0 := by
  simp [hXY, hYX]

theorem commutatorPair_eq_zero_of_cyclic (φ : A →+ M)
    (hcyclic : ∀ X Y : A, φ (X * Y) = φ (Y * X)) (X Y : A) :
    commutatorPair φ X Y = 0 := by
  simp only [commutatorPair_apply, map_sub, hcyclic X Y, sub_self]

theorem cyclic_weighted_reverse (φ : A →+ M)
    (hcyclic : ∀ U V : A, φ (U * V) = φ (V * U)) {Z X Y : A}
    (hX : X * Z = -(Z * X)) :
    φ (Z * (Y * X)) = -φ (Z * (X * Y)) := by
  calc
    _ = φ ((Z * Y) * X) := congrArg φ (mul_assoc Z Y X).symm
    _ = φ (X * (Z * Y)) := hcyclic _ _
    _ = φ (-(Z * (X * Y))) := by rw [← mul_assoc, hX, neg_mul, mul_assoc]
    _ = _ := map_neg φ _

theorem twistedJordanPair_eq_zero_of_cyclic (φ : A →+ M)
    (hcyclic : ∀ U V : A, φ (U * V) = φ (V * U)) {Z X Y : A}
    (hX : X * Z = -(Z * X)) : twistedJordanPair φ Z X Y = 0 := by
  rw [twistedJordanPair_apply, mul_add, map_add,
    cyclic_weighted_reverse φ hcyclic hX, add_neg_cancel]

theorem oddPair_eq_zero_of_cyclic (φ : A →+ M)
    (hcyclic : ∀ U V : A, φ (U * V) = φ (V * U)) {Z X Y : A}
    (hX : X * Z = -(Z * X)) :
    twistedJordanPair φ Z X Y = 0 ∧ commutatorPair φ X Y = 0 :=
  ⟨twistedJordanPair_eq_zero_of_cyclic φ hcyclic hX,
    commutatorPair_eq_zero_of_cyclic φ hcyclic X Y⟩

theorem jordanPair_eq_double_of_cyclic (φ : A →+ M)
    (hcyclic : ∀ U V : A, φ (U * V) = φ (V * U)) (X Y : A) :
    jordanPair φ X Y = φ (X * Y) + φ (X * Y) := by
  rw [jordanPair_apply, map_add, hcyclic Y X]

theorem twistedCommutatorPair_eq_double_of_cyclic (φ : A →+ M)
    (hcyclic : ∀ U V : A, φ (U * V) = φ (V * U)) {Z X Y : A}
    (hX : X * Z = -(Z * X)) :
    twistedCommutatorPair φ Z X Y = φ (Z * (X * Y)) + φ (Z * (X * Y)) := by
  rw [twistedCommutatorPair_apply, mul_sub, map_sub, cyclic_weighted_reverse φ hcyclic hX]
  abel

end Quartet

section HomogeneousQuartet

variable {R A M : Type*} [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M]

/-- The homogeneous factor remains inside a merely additive readout. -/
theorem homogeneous_twistedJordanPair_left (φ : A →+ M) {E : A} {lam : R}
    (hE : QuasiIdempotent E lam) {X Y : A} (hY : Y ∈ horizon E lam) :
    twistedJordanPair φ (homogeneousGrading E lam) (homogeneousOperator E lam X) Y =
      φ ((lam * lam) • (X * Y - Y * X)) := by
  rw [homogeneousOperator_apply, twistedJordanPair_left_mul φ hY,
    grading_sq hE, smul_mul_assoc, one_mul]

theorem twistedJordanPair_left_one (φ : A →+ M) {E : A}
    (hE : QuasiIdempotent E (1 : R)) {X Y : A} (hY : Y ∈ horizon E (1 : R)) :
    twistedJordanPair φ (homogeneousGrading E (1 : R))
        (homogeneousOperator E (1 : R) X) Y = commutatorPair φ X Y := by
  simpa using homogeneous_twistedJordanPair_left φ hE (X := X) hY

theorem homogeneous_jordanPair_anti_invariance (φ : A →+ M) {E : A} {lam : R}
    (hE : QuasiIdempotent E lam) {X Y : A}
    (hX : X ∈ horizon E lam) (hY : Y ∈ horizon E lam) :
    jordanPair φ (homogeneousOperator E lam X) (homogeneousOperator E lam Y) =
      -φ ((lam * lam) • (X * Y + Y * X)) := by
  have hp : (homogeneousGrading E lam * X) * (homogeneousGrading E lam * Y) =
      -((lam * lam) • (X * Y)) := by
    rw [anticomm_mul_mul hX, grading_sq hE, smul_mul_assoc, one_mul]
  have hq : (homogeneousGrading E lam * Y) * (homogeneousGrading E lam * X) =
      -((lam * lam) • (Y * X)) := by
    rw [anticomm_mul_mul hY, grading_sq hE, smul_mul_assoc, one_mul]
  change φ ((homogeneousGrading E lam * X) * (homogeneousGrading E lam * Y) +
    (homogeneousGrading E lam * Y) * (homogeneousGrading E lam * X)) = _
  rw [hp, hq, ← map_neg]
  congr 1
  rw [smul_add, neg_add]

theorem homogeneous_twistedJordanPair_anti_invariance (φ : A →+ M)
    {E : A} {lam : R} (hE : QuasiIdempotent E lam) {X Y : A}
    (hX : X ∈ horizon E lam) (hY : Y ∈ horizon E lam) :
    twistedJordanPair φ (homogeneousGrading E lam)
        (homogeneousOperator E lam X) (homogeneousOperator E lam Y) =
      -φ ((lam * lam) • (homogeneousGrading E lam * (X * Y + Y * X))) := by
  change jordanPair (leftWeighted φ (homogeneousGrading E lam))
    (homogeneousOperator E lam X) (homogeneousOperator E lam Y) = _
  rw [homogeneous_jordanPair_anti_invariance _ hE hX hY, leftWeighted_apply, mul_smul_comm]

theorem jordanPair_anti_invariance_one (φ : A →+ M) {E : A}
    (hE : QuasiIdempotent E (1 : R)) {X Y : A}
    (hX : X ∈ horizon E (1 : R)) (hY : Y ∈ horizon E (1 : R)) :
    jordanPair φ (homogeneousOperator E (1 : R) X) (homogeneousOperator E (1 : R) Y) =
      -jordanPair φ X Y := by
  simpa using homogeneous_jordanPair_anti_invariance φ hE hX hY

theorem twistedJordanPair_anti_invariance_one (φ : A →+ M) {E : A}
    (hE : QuasiIdempotent E (1 : R)) {X Y : A}
    (hX : X ∈ horizon E (1 : R)) (hY : Y ∈ horizon E (1 : R)) :
    twistedJordanPair φ (homogeneousGrading E (1 : R))
        (homogeneousOperator E (1 : R) X) (homogeneousOperator E (1 : R) Y) =
      -twistedJordanPair φ (homogeneousGrading E (1 : R)) X Y := by
  simpa using homogeneous_twistedJordanPair_anti_invariance φ hE hX hY

theorem upper_corner_quartet_eq_zero (φ : A →+ M) {E : A} {lam : R}
    (hE : QuasiIdempotent E lam) (S T : A) :
    jordanPair φ (E * S * homogeneousComplement E lam) (E * T * homogeneousComplement E lam) = 0 ∧
      twistedCommutatorPair φ (homogeneousGrading E lam)
        (E * S * homogeneousComplement E lam) (E * T * homogeneousComplement E lam) = 0 ∧
      twistedJordanPair φ (homogeneousGrading E lam)
        (E * S * homogeneousComplement E lam) (E * T * homogeneousComplement E lam) = 0 ∧
      commutatorPair φ (E * S * homogeneousComplement E lam) (E * T * homogeneousComplement E lam) = 0 :=
  quartet_eq_zero_of_products_eq_zero φ _
    (upper_corner_mul_eq_zero hE S T) (upper_corner_mul_eq_zero hE T S)

theorem lower_corner_quartet_eq_zero (φ : A →+ M) {E : A} {lam : R}
    (hE : QuasiIdempotent E lam) (S T : A) :
    jordanPair φ (homogeneousComplement E lam * S * E) (homogeneousComplement E lam * T * E) = 0 ∧
      twistedCommutatorPair φ (homogeneousGrading E lam)
        (homogeneousComplement E lam * S * E) (homogeneousComplement E lam * T * E) = 0 ∧
      twistedJordanPair φ (homogeneousGrading E lam)
        (homogeneousComplement E lam * S * E) (homogeneousComplement E lam * T * E) = 0 ∧
      commutatorPair φ (homogeneousComplement E lam * S * E) (homogeneousComplement E lam * T * E) = 0 :=
  quartet_eq_zero_of_products_eq_zero φ _
    (lower_corner_mul_eq_zero hE S T) (lower_corner_mul_eq_zero hE T S)

end HomogeneousQuartet

end InfoGeometry.Algebraic.HomogeneousQuasiPeirce
