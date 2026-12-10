/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Algebra.Algebra.Basic
import InfoGeometry.Algebra.FiniteSpinAlgebra
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.RingTheory.Idempotents
import Mathlib.Tactic

set_option autoImplicit false

/-!
# Idempotent corner commutant

Let `A` be a unital associative algebra and let `e : A` satisfy `e * e = e`.
The principal left ideal

`Ae = {x : A | x * e = x}`

carries the restricted left action of `A`.  This file proves the exact
regular-ideal analogue of the usual evaluation-at-the-unit commutant theorem:
every `R`-linear endomorphism of `Ae` commuting with all restricted left
multiplications is right multiplication by its value at `e`.

That value lies in the corner

`eAe = {c : A | e * c = c ∧ c * e = c}`.

Thus the commutant carrier is canonically equivalent to the corner carrier.
No primitivity, simplicity, finite-dimensionality, norm, or topology is used.
Primitivity is needed only in later specializations that identify `eAe` with a
division algebra or with the scalar field.
-/

namespace InfoGeometry.Algebra.IdempotentCornerCommutant

section CornerCarrier

variable {A : Type*} [Semiring A]

/-- The algebraic corner carrier `eAe`, recorded by its two support equations. -/
def Corner (e : A) :=
  {c : A // e * c = c ∧ c * e = c}

/-- The principal left ideal `Ae = {x : A | x * e = x}`. -/
def principalLeftIdeal (e : A) : Set A :=
  {x : A | x * e = x}

/-- The principal right ideal `eA = {y : A | e * y = y}`. -/
def principalRightIdeal (e : A) : Set A :=
  {y : A | e * y = y}

/-- Multiplication inherited by the corner carrier. -/
def cornerMul (e : A) (c d : Corner e) : Corner e :=
  ⟨c.1 * d.1, by
    constructor
    · calc
        e * (c.1 * d.1) = (e * c.1) * d.1 := by rw [← mul_assoc]
        _ = c.1 * d.1 := by rw [c.2.1]
    · calc
        (c.1 * d.1) * e = c.1 * (d.1 * e) := by rw [mul_assoc]
        _ = c.1 * d.1 := by rw [d.2.2]⟩

/-- The idempotent itself is the internal unit of its corner. -/
def cornerUnit (e : A) (he : e * e = e) : Corner e :=
  ⟨e, he, he⟩

@[simp]
theorem cornerMul_val (e : A) (c d : Corner e) :
    (cornerMul e c d).1 = c.1 * d.1 :=
  rfl

@[simp]
theorem cornerUnit_val (e : A) (he : e * e = e) :
    (cornerUnit e he).1 = e :=
  rfl

end CornerCarrier

section LinearCommutant

variable {R A : Type*}
variable [Semiring R] [Semiring A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]

/-- The principal left ideal `Ae`, viewed as an `R`-submodule of `A`. -/
def principalLeftIdealSubmodule (e : A) : Submodule R A where
  carrier := {x | x * e = x}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change (x + y) * e = x + y
    rw [add_mul, hx, hy]
  smul_mem' := by
    intro r x hx
    change (r • x) * e = r • x
    rw [smul_mul_assoc, hx]

/-- The native carrier of the principal left ideal `Ae`. -/
abbrev PrincipalLeftIdeal (e : A) : Type _ :=
  ↥(principalLeftIdealSubmodule (R := R) e)

/-- The idempotent, regarded as the distinguished vector of `Ae`. -/
def idempotentVector (e : A) (he : e * e = e) :
    PrincipalLeftIdeal (R := R) e :=
  ⟨e, he⟩

/-- A corner element is automatically an element of the principal left ideal. -/
def cornerToLeftIdeal (e : A) (c : Corner e) :
    PrincipalLeftIdeal (R := R) e :=
  ⟨c.1, c.2.2⟩

/-- Restricted left multiplication by `a : A` on the principal left ideal `Ae`. -/
def leftAction (e a : A) :
    Module.End R (PrincipalLeftIdeal (R := R) e) where
  toFun x :=
    ⟨a * x.1, by
      calc
        (a * x.1) * e = a * (x.1 * e) := by rw [mul_assoc]
        _ = a * x.1 := by rw [x.2]⟩
  map_add' x y := by
    apply Subtype.ext
    simp [mul_add]
  map_smul' r x := by
    apply Subtype.ext
    simp [mul_smul_comm]

/-- Right multiplication by a corner element on `Ae`. -/
def rightCornerAction (e : A) (c : Corner e) :
    Module.End R (PrincipalLeftIdeal (R := R) e) where
  toFun x :=
    ⟨x.1 * c.1, by
      calc
        (x.1 * c.1) * e = x.1 * (c.1 * e) := by rw [mul_assoc]
        _ = x.1 * c.1 := by rw [c.2.2]⟩
  map_add' x y := by
    apply Subtype.ext
    simp [add_mul]
  map_smul' r x := by
    apply Subtype.ext
    simp [smul_mul_assoc]

@[simp]
theorem leftAction_apply (e a : A)
    (x : PrincipalLeftIdeal (R := R) e) :
    ((leftAction (R := R) e a x : PrincipalLeftIdeal (R := R) e) : A) =
      a * (x : A) :=
  rfl

@[simp]
theorem rightCornerAction_apply (e : A) (c : Corner e)
    (x : PrincipalLeftIdeal (R := R) e) :
    ((rightCornerAction (R := R) e c x : PrincipalLeftIdeal (R := R) e) : A) =
      (x : A) * c.1 :=
  rfl

@[simp]
theorem leftAction_idempotentVector (e : A) (he : e * e = e) :
    leftAction (R := R) e e (idempotentVector (R := R) e he) =
      idempotentVector (R := R) e he := by
  apply Subtype.ext
  exact he

@[simp]
theorem rightCornerAction_idempotentVector
    (e : A) (he : e * e = e) (c : Corner e) :
    rightCornerAction (R := R) e c (idempotentVector (R := R) e he) =
      cornerToLeftIdeal (R := R) e c := by
  apply Subtype.ext
  exact c.2.1

/-- Pointwise commutant of the restricted left regular action on `Ae`. -/
def leftIdealCommutant (e : A) :
    Set (Module.End R (PrincipalLeftIdeal (R := R) e)) :=
  {T | ∀ (a : A) (x : PrincipalLeftIdeal (R := R) e),
    T (leftAction (R := R) e a x) =
      leftAction (R := R) e a (T x)}

/-- Every corner right action commutes with every restricted left action. -/
theorem rightCornerAction_mem_leftIdealCommutant
    (e : A) (c : Corner e) :
    rightCornerAction (R := R) e c ∈ leftIdealCommutant (R := R) e := by
  intro a x
  apply Subtype.ext
  exact mul_assoc a (x : A) c.1

/-- Corner multiplication is represented in the opposite order by composition. -/
theorem rightCornerAction_cornerMul
    (e : A) (c d : Corner e) :
    rightCornerAction (R := R) e (cornerMul e c d) =
      (rightCornerAction (R := R) e d).comp
        (rightCornerAction (R := R) e c) := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact (mul_assoc (x : A) c.1 d.1).symm

/-- The internal corner unit acts identically on `Ae`. -/
@[simp]
theorem rightCornerAction_cornerUnit
    (e : A) (he : e * e = e) :
    rightCornerAction (R := R) e (cornerUnit e he) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact x.2

/--
Evaluate a commuting endomorphism at `e`.  The result is automatically supported
by `e` on both sides and hence belongs to the corner `eAe`.
-/
def cornerOfCommutant
    (e : A) (he : e * e = e)
    (T : Module.End R (PrincipalLeftIdeal (R := R) e))
    (hT : T ∈ leftIdealCommutant (R := R) e) : Corner e := by
  refine ⟨(T (idempotentVector (R := R) e he)).1, ?_, ?_⟩
  · have h := hT e (idempotentVector (R := R) e he)
    rw [leftAction_idempotentVector (R := R) e he] at h
    simpa [leftAction] using (congrArg Subtype.val h).symm
  · exact (T (idempotentVector (R := R) e he)).2

@[simp]
theorem cornerOfCommutant_val
    (e : A) (he : e * e = e)
    (T : Module.End R (PrincipalLeftIdeal (R := R) e))
    (hT : T ∈ leftIdealCommutant (R := R) e) :
    (cornerOfCommutant (R := R) e he T hT).1 =
      (T (idempotentVector (R := R) e he)).1 :=
  rfl

/--
Every endomorphism commuting with the restricted left action is right
multiplication by its value at the idempotent.
-/
theorem eq_rightCornerAction_of_mem_leftIdealCommutant
    (e : A) (he : e * e = e)
    (T : Module.End R (PrincipalLeftIdeal (R := R) e))
    (hT : T ∈ leftIdealCommutant (R := R) e) :
    T = rightCornerAction (R := R) e
      (cornerOfCommutant (R := R) e he T hT) := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  have h := hT (x : A) (idempotentVector (R := R) e he)
  have hx :
      leftAction (R := R) e (x : A) (idempotentVector (R := R) e he) = x := by
    apply Subtype.ext
    exact x.2
  rw [hx] at h
  simpa [leftAction, rightCornerAction] using congrArg Subtype.val h

/-- The corner action is faithful; evaluation at `e` recovers the corner element. -/
theorem rightCornerAction_injective
    (e : A) (he : e * e = e) :
    Function.Injective (rightCornerAction (R := R) e) := by
  intro c d h
  apply Subtype.ext
  have hApply := congrArg
    (fun T : Module.End R (PrincipalLeftIdeal (R := R) e) =>
      T (idempotentVector (R := R) e he)) h
  have hVal := congrArg Subtype.val hApply
  change e * c.1 = e * d.1 at hVal
  rw [c.2.1, d.2.1] at hVal
  exact hVal

/-- Exact range characterization of the commutant on the principal left ideal. -/
theorem leftIdealCommutant_eq_rightCornerRange
    (e : A) (he : e * e = e) :
    leftIdealCommutant (R := R) e =
      {T | ∃ c : Corner e, T = rightCornerAction (R := R) e c} := by
  ext T
  constructor
  · intro hT
    exact ⟨cornerOfCommutant (R := R) e he T hT,
      eq_rightCornerAction_of_mem_leftIdealCommutant (R := R) e he T hT⟩
  · rintro ⟨c, rfl⟩
    exact rightCornerAction_mem_leftIdealCommutant (R := R) e c

/--
Canonical carrier equivalence between the corner `eAe` and the full commutant
of the restricted left action on `Ae`.

The separate theorem `rightCornerAction_cornerMul` records that multiplication
is transported with the opposite order.
-/
def cornerEquivLeftIdealCommutant
    (e : A) (he : e * e = e) :
    Corner e ≃
      {T : Module.End R (PrincipalLeftIdeal (R := R) e) //
        T ∈ leftIdealCommutant (R := R) e} where
  toFun c :=
    ⟨rightCornerAction (R := R) e c,
      rightCornerAction_mem_leftIdealCommutant (R := R) e c⟩
  invFun T :=
    cornerOfCommutant (R := R) e he T.1 T.2
  left_inv c := by
    apply rightCornerAction_injective (R := R) e he
    exact
      (eq_rightCornerAction_of_mem_leftIdealCommutant
        (R := R) e he
        (rightCornerAction (R := R) e c)
        (rightCornerAction_mem_leftIdealCommutant (R := R) e c)).symm
  right_inv T := by
    apply Subtype.ext
    exact
      (eq_rightCornerAction_of_mem_leftIdealCommutant
        (R := R) e he T.1 T.2).symm

end LinearCommutant

/-! ## Partial matrix units and their supported corner -/

namespace MatrixUnitCorner

variable {R : Type*} [Ring R] [StarRing R] {n : ℕ}

/-- Predicate specifying a finite family of matrix units inside a unital star ring. -/
def PartialMatrixUnitsLaws (R : Type*) [Ring R] [StarRing R] (n : ℕ)
    (e : Fin n → Fin n → R) : Prop :=
  (∀ i j k l, e i j * e k l = if j = k then e i l else 0) ∧
  (∀ i j, star (e i j) = e j i)

/-- A finite family of matrix units inside a unital star ring. The support need
not be the ambient identity. -/
def PartialMatrixUnits (R : Type*) [Ring R] [StarRing R] (n : ℕ) : Type _ :=
  { e : Fin n → Fin n → R // PartialMatrixUnitsLaws R n e }

private theorem zeroMatrixUnitMulRule {R : Type*} [Ring R] {n : ℕ}
    (j k : Fin n) : (0 : R) * 0 = if j = k then (0 : R) else 0 := by
  simp

private theorem zeroMatrixUnitStarRule {R : Type*} [Ring R] [StarRing R]
    : star (0 : R) = (0 : R) := by
  simp

/-- The zero family is a valid, possibly degenerate matrix-unit system. This
inhabitant asserts only consistency of the defining equations; nonzero cuts
are separate hypotheses in faithfulness results. -/
instance : Inhabited (PartialMatrixUnits R n) where
  default :=
    ⟨fun _ _ => 0,
      ⟨fun _ j k _ => zeroMatrixUnitMulRule j k,
       fun _ _ => zeroMatrixUnitStarRule⟩⟩

namespace PartialMatrixUnits

variable (M : PartialMatrixUnits R n)

/-- Underlying `(i, j)` matrix-unit element. -/
def e (i j : Fin n) : R := M.1 i j

theorem mul_rule (i j k l : Fin n) :
    M.e i j * M.e k l = if j = k then M.e i l else 0 :=
  M.2.1 i j k l

theorem star_rule (i j : Fin n) : star (M.e i j) = M.e j i :=
  M.2.2 i j

/-- Idempotence of one diagonal matrix unit. -/
theorem diagonalIdempotent (i : Fin n) : IsIdempotentElem (M.e i i) := by
  change M.e i i * M.e i i = M.e i i
  simpa using M.mul_rule i i i i

/-- The diagonal corner inherits the ambient involution because its diagonal
matrix unit is self-adjoint. -/
instance diagonalCornerStarRing (i : Fin n) :
    StarRing (M.diagonalIdempotent i).Corner where
  star a := by
    refine ⟨star a.val, ?_⟩
    apply (Subsemigroup.mem_corner_iff (M.diagonalIdempotent i)).2
    constructor
    · calc
        M.e i i * star a.val = star (M.e i i) * star a.val := by rw [M.star_rule]
        _ = star (a.val * M.e i i) := (star_mul _ _).symm
        _ = star a.val := by rw [(Subsemigroup.mem_corner_iff (M.diagonalIdempotent i)).mp a.2 |>.2]
    · calc
        star a.val * M.e i i = star a.val * star (M.e i i) := by rw [M.star_rule]
        _ = star (M.e i i * a.val) := (star_mul _ _).symm
        _ = star a.val := by rw [(Subsemigroup.mem_corner_iff (M.diagonalIdempotent i)).mp a.2 |>.1]
  star_involutive a := by apply Subtype.ext; simp
  star_mul a b := by
    apply Subtype.ext
    change star (a.val * b.val) = star b.val * star a.val
    exact star_mul _ _
  star_add a b := by
    apply Subtype.ext
    change star (a.val + b.val) = star a.val + star b.val
    exact star_add _ _

/-- The support is the sum of the diagonal matrix units. -/
def support : R := ∑ i : Fin n, M.e i i

/-- The support is idempotent, including the empty (`n = 0`) case. -/
theorem support_mul_self : M.support * M.support = M.support := by
  change (∑ i : Fin n, M.e i i) * (∑ j : Fin n, M.e j j) = _
  calc
    (∑ i : Fin n, M.e i i) * (∑ j : Fin n, M.e j j) =
        ∑ i : Fin n, ∑ j : Fin n, M.e i i * M.e j j := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
    _ =
        ∑ i : Fin n, ∑ j : Fin n, if i = j then M.e i j else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [M.mul_rule]
    _ = ∑ i : Fin n, M.e i i := by simp

/-- The support is self-adjoint, so it is a projection in the supplied star
ring. -/
theorem star_support : star M.support = M.support := by
  rw [support]
  simp_rw [star_sum, M.star_rule]

/-- The supported corner inherits the ambient involution from the
self-adjoint support projection. -/
instance supportCornerStarRing :
    StarRing (show IsIdempotentElem M.support from M.support_mul_self).Corner where
  star a := by
    refine ⟨star a.val, ?_⟩
    apply (Subsemigroup.mem_corner_iff M.support_mul_self).2
    constructor
    · calc
        M.support * star a.val = star M.support * star a.val := by rw [M.star_support]
        _ = star (a.val * M.support) := (star_mul _ _).symm
        _ = star a.val := by rw [(Subsemigroup.mem_corner_iff M.support_mul_self).mp a.2 |>.2]
    · calc
        star a.val * M.support = star a.val * star M.support := by rw [M.star_support]
        _ = star (M.support * a.val) := (star_mul _ _).symm
        _ = star a.val := by rw [(Subsemigroup.mem_corner_iff M.support_mul_self).mp a.2 |>.1]
  star_involutive a := by apply Subtype.ext; simp
  star_mul a b := by
    apply Subtype.ext
    change star (a.val * b.val) = star b.val * star a.val
    exact star_mul _ _
  star_add a b := by
    apply Subtype.ext
    change star (a.val + b.val) = star a.val + star b.val
    exact star_add _ _

theorem support_mul_unit (a b : Fin n) : M.support * M.e a b = M.e a b := by
  rw [support, Finset.sum_mul]
  calc
    (∑ i : Fin n, M.e i i * M.e a b) =
        ∑ i : Fin n, if i = a then M.e i b else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [M.mul_rule]
    _ = M.e a b := by simp

theorem unit_mul_support (a b : Fin n) : M.e a b * M.support = M.e a b := by
  rw [support, Finset.mul_sum]
  calc
    (∑ i : Fin n, M.e a b * M.e i i) =
        ∑ i : Fin n, if b = i then M.e a i else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [M.mul_rule]
    _ = M.e a b := by simp

/-- Outside the unital case, the support complement is a nonzero annihilator
of every matrix unit. In particular it commutes with the represented matrix
units, witnessing why an ambient commutant is larger than the support corner. -/
theorem support_complement_witness (hP : M.support ≠ 1) :
    1 - M.support ≠ 0 ∧
      (∀ i j, (1 - M.support) * M.e i j = M.e i j * (1 - M.support)) ∧
      M.support * (1 - M.support) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    exact hP (sub_eq_zero.mp h).symm
  · intro i j
    have hleft : (1 - M.support) * M.e i j = 0 := by
      rw [sub_mul, one_mul, M.support_mul_unit, sub_self]
    have hright : M.e i j * (1 - M.support) = 0 := by
      rw [mul_sub, mul_one, M.unit_mul_support, sub_self]
    rw [hleft, hright]
  · rw [mul_sub, mul_one, M.support_mul_self, sub_self]

/-- When the matrix-unit support is proper, its complement commutes with all
matrix units but is not an element of the supported corner. This makes the
ambient-centralizer versus corner-carrier distinction explicit. -/
theorem support_complement_commutes_but_is_outside_corner
    (hP : M.support ≠ 1) :
    (∀ i j, (1 - M.support) * M.e i j = M.e i j * (1 - M.support)) ∧
      ¬ ∃ x : (show IsIdempotentElem M.support from M.support_mul_self).Corner,
        x.val = 1 - M.support := by
  refine ⟨(M.support_complement_witness hP).2.1, ?_⟩
  rintro ⟨x, hx⟩
  rcases (Subsemigroup.mem_corner_iff M.support_mul_self).mp x.2 with ⟨hleft, _⟩
  change M.support * x.val = x.val at hleft
  rw [hx, (M.support_complement_witness hP).2.2] at hleft
  exact (M.support_complement_witness hP).1 hleft.symm

/-- The permutation representation in the native support corner,
`σ ↦ ∑ i e_(σ i),i`. -/
def permOp (σ : Equiv.Perm (Fin n)) :
    (show IsIdempotentElem M.support from M.support_mul_self).Corner := by
  refine ⟨∑ i : Fin n, M.e (σ i) i, ?_⟩
  apply (Subsemigroup.mem_corner_iff M.support_mul_self).2
  constructor
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact M.support_mul_unit (σ i) i
  · rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    exact M.unit_mul_support (σ i) i

/-- The identity permutation is represented by the corner identity. -/
theorem permOp_one : M.permOp (1 : Equiv.Perm (Fin n)) = 1 := by
  apply Subtype.ext
  change (∑ i : Fin n, M.e i i) = M.support
  rfl

/-- Matrix-unit multiplication makes `permOp` a group homomorphism at the
level of its underlying multiplication. -/
theorem permOp_mul (σ τ : Equiv.Perm (Fin n)) :
    M.permOp (σ * τ) = M.permOp σ * M.permOp τ := by
  apply Subtype.ext
  change (∑ i : Fin n, M.e (σ (τ i)) i) =
    (∑ j : Fin n, M.e (σ j) j) * (∑ i : Fin n, M.e (τ i) i)
  rw [Finset.sum_mul]
  calc
    (∑ i : Fin n, M.e (σ (τ i)) i) =
        ∑ j : Fin n, ∑ i : Fin n, M.e (σ j) j * M.e (τ i) i := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      calc
        M.e (σ (τ i)) i = ∑ j : Fin n, if j = τ i then M.e (σ j) i else 0 := by simp
        _ = ∑ j : Fin n, M.e (σ j) j * M.e (τ i) i := by
          apply Finset.sum_congr rfl
          intro j _
          rw [M.mul_rule]
    _ = ∑ j : Fin n, M.e (σ j) j * (∑ i : Fin n, M.e (τ i) i) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum]

/-- The star of a represented permutation is represented by its inverse. -/
theorem star_permOp (σ : Equiv.Perm (Fin n)) :
    star (M.permOp σ).val = (M.permOp σ⁻¹).val := by
  change star (∑ i : Fin n, M.e (σ i) i) = ∑ i : Fin n, M.e (σ⁻¹ i) i
  rw [star_sum]
  have hstar : (∑ i : Fin n, star (M.e (σ i) i)) =
      ∑ i : Fin n, M.e i (σ i) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [M.star_rule]
  rw [hstar]
  calc
    (∑ i : Fin n, M.e i (σ i)) =
        ∑ j : Fin n, M.e (σ⁻¹ j) j := by
      simpa using (Equiv.sum_comp σ (fun j : Fin n => M.e (σ⁻¹ j) j))
    _ = ∑ j : Fin n, M.e (σ⁻¹ j) j := rfl

/-- The diagonal cuts are all nonzero exactly when their support idempotent is
nonzero. No cardinality assumption is needed. -/
theorem diagonal_nonzero_iff_support_nonzero :
    Nonempty (Fin n) → ((∀ i : Fin n, M.e i i ≠ 0) ↔ M.support ≠ 0) := by
  intro hne
  constructor
  · intro hdiag hs
    obtain ⟨i⟩ := hne
    have hzero : M.e i i = 0 := by
      rw [← M.support_mul_unit i i, hs, zero_mul]
    exact hdiag i hzero
  · intro hs i hzero
    apply hs
    rw [support]
    apply Finset.sum_eq_zero
    intro j _
    calc
      M.e j j = M.e j i * M.e i j := by simpa using (M.mul_rule j i i j).symm
      _ = (M.e j i * M.e i i) * M.e i j := by
        have hji : M.e j i * M.e i i = M.e j i := by
          simpa using M.mul_rule j i i i
        rw [hji]
      _ = 0 := by rw [hzero]; simp

/-- Unconditional boundary including the empty index type: diagonal
nonvanishing is vacuous when there are no indices; otherwise it is equivalent
to nonvanishing of the support. -/
theorem diagonal_nonzero_iff_empty_or_support_nonzero :
    (∀ i : Fin n, M.e i i ≠ 0) ↔ IsEmpty (Fin n) ∨ M.support ≠ 0 := by
  classical
  by_cases hne : Nonempty (Fin n)
  · have hiff := M.diagonal_nonzero_iff_support_nonzero hne
    constructor
    · intro hdiag
      exact Or.inr (hiff.mp hdiag)
    · rintro (hempty | hsupport)
      · obtain ⟨i⟩ := hne
        exact (hempty.false i).elim
      · exact hiff.mpr hsupport
  · have hempty : IsEmpty (Fin n) := not_nonempty_iff.mp hne
    constructor
    · intro _
      exact Or.inl hempty
    · intro _ i
      exact False.elim (hempty.false i)

/-- For `2 ≤ n`, the permutation representation is faithful exactly when
every diagonal matrix unit is nonzero. -/
theorem permOp_injective_iff (htwo : ∃ i j : Fin n, i ≠ j) :
    Function.Injective M.permOp ↔ ∀ i : Fin n, M.e i i ≠ 0 := by
  constructor
  · intro hinj i hi
    have hall_zero : ∀ a b : Fin n, M.e a b = 0 := by
      intro a b
      calc
        M.e a b = M.e a i * M.e i b := by simpa using (M.mul_rule a i i b).symm
        _ = (M.e a i * M.e i i) * M.e i b := by
          have hai : M.e a i * M.e i i = M.e a i := by
            simpa using M.mul_rule a i i i
          rw [hai]
        _ = 0 := by rw [hi]; simp
    obtain ⟨i0, i1, hi01⟩ := htwo
    have hswap : Equiv.swap i0 i1 ≠ (1 : Equiv.Perm (Fin n)) := by
      intro h
      have hval := congrArg (fun σ : Equiv.Perm (Fin n) => σ i0) h
      have hs : Equiv.swap i0 i1 i0 = i1 := by
        simp
      rw [hs] at hval
      exact hi01 hval.symm
    have heq : M.permOp (Equiv.swap i0 i1) = M.permOp 1 := by
      apply Subtype.ext
      simp only [permOp]
      calc
        (∑ k : Fin n, M.e (Equiv.swap i0 i1 k) k) = 0 :=
          Finset.sum_eq_zero (fun k _ => hall_zero _ _)
        _ = ∑ k : Fin n, M.e k k := by
          symm
          exact Finset.sum_eq_zero (fun k _ => hall_zero _ _)
    exact hswap (hinj heq)
  · intro hdiag σ τ hστ
    apply Equiv.ext
    intro i
    have hval := congrArg Subtype.val hστ
    have hmul : ∀ π : Equiv.Perm (Fin n),
        (M.permOp π).val * M.e i i = M.e (π i) i := by
      intro π
      change (∑ k : Fin n, M.e (π k) k) * M.e i i = M.e (π i) i
      rw [Finset.sum_mul]
      calc
        (∑ k : Fin n, M.e (π k) k * M.e i i) =
            ∑ k : Fin n, if k = i then M.e (π k) i else 0 := by
          apply Finset.sum_congr rfl
          intro k _
          rw [M.mul_rule]
        _ = M.e (π i) i := by simp
    have heq : M.e (σ i) i = M.e (τ i) i := by
      rw [← hmul σ, ← hmul τ, hval]
    by_contra hστi
    have hzero : M.e (σ i) i = 0 := by
      have hleft : M.e (σ i) (σ i) * M.e (σ i) i = M.e (σ i) i := by
        rw [M.mul_rule]
        simp
      have hright : M.e (σ i) (σ i) * M.e (τ i) i = 0 := by
        rw [M.mul_rule]
        simp [hστi]
      rw [← hleft, heq, hright]
    have hdiagzero : M.e (σ i) (σ i) = 0 := by
      calc
        M.e (σ i) (σ i) = M.e (σ i) i * M.e i (σ i) := by
          rw [M.mul_rule]
          simp
        _ = 0 := by rw [hzero]; simp
    exact hdiag (σ i) hdiagzero

/-- Embed a matrix with coefficients in the base diagonal corner into the
support corner using the matrix units `e_(i,i₀)` and `e_(i₀,j)`. -/
def cornerMatrixMap (i₀ : Fin n)
    (A : Matrix (Fin n) (Fin n) (M.diagonalIdempotent i₀).Corner) :
    (show IsIdempotentElem M.support from M.support_mul_self).Corner := by
  let value : R := ∑ i : Fin n, ∑ j : Fin n,
    M.e i i₀ * (A i j).val * M.e i₀ j
  refine ⟨value, ?_⟩
  apply (Subsemigroup.mem_corner_iff M.support_mul_self).2
  constructor
  · dsimp [value]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    calc
      M.support * (M.e i i₀ * (A i j).val * M.e i₀ j) =
          (M.support * M.e i i₀) * (A i j).val * M.e i₀ j := by noncomm_ring
      _ = M.e i i₀ * (A i j).val * M.e i₀ j := by rw [M.support_mul_unit]
  · dsimp [value]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    calc
      (M.e i i₀ * (A i j).val * M.e i₀ j) * M.support =
          M.e i i₀ * (A i j).val * (M.e i₀ j * M.support) := by noncomm_ring
      _ = M.e i i₀ * (A i j).val * M.e i₀ j := by rw [M.unit_mul_support]

/-- Read a support-corner element as matrix coefficients in the base corner. -/
def cornerMatrixRead (i₀ : Fin n)
    (x : (show IsIdempotentElem M.support from M.support_mul_self).Corner) :
    Matrix (Fin n) (Fin n) (M.diagonalIdempotent i₀).Corner := fun i j => by
  let value : R := M.e i₀ i * x.val * M.e j i₀
  refine ⟨value, ?_⟩
  apply (Subsemigroup.mem_corner_iff (M.diagonalIdempotent i₀)).2
  constructor
  · dsimp [value]
    calc
      M.e i₀ i₀ * (M.e i₀ i * x.val * M.e j i₀) =
          (M.e i₀ i₀ * M.e i₀ i) * x.val * M.e j i₀ := by noncomm_ring
      _ = M.e i₀ i * x.val * M.e j i₀ := by
        rw [M.mul_rule]
        simp
  · dsimp [value]
    calc
      (M.e i₀ i * x.val * M.e j i₀) * M.e i₀ i₀ =
          M.e i₀ i * x.val * (M.e j i₀ * M.e i₀ i₀) := by noncomm_ring
      _ = M.e i₀ i * x.val * M.e j i₀ := by
        rw [M.mul_rule]
        simp

/-- The embedding is additive. -/
theorem cornerMatrixMap_add (i₀ : Fin n)
    (A B : Matrix (Fin n) (Fin n) (M.diagonalIdempotent i₀).Corner) :
    M.cornerMatrixMap i₀ (A + B) = M.cornerMatrixMap i₀ A + M.cornerMatrixMap i₀ B := by
  apply Subtype.ext
  change (∑ i : Fin n, ∑ j : Fin n,
      M.e i i₀ * ((A i j).val + (B i j).val) * M.e i₀ j) =
    (∑ i : Fin n, ∑ j : Fin n, M.e i i₀ * (A i j).val * M.e i₀ j) +
      ∑ i : Fin n, ∑ j : Fin n, M.e i i₀ * (B i j).val * M.e i₀ j
  simp only [mul_add, add_mul, Finset.sum_add_distrib]

/-- The embedding preserves zero. -/
@[simp] theorem cornerMatrixMap_zero (i₀ : Fin n) :
    M.cornerMatrixMap i₀ (0 : Matrix (Fin n) (Fin n) (M.diagonalIdempotent i₀).Corner) = 0 := by
  apply Subtype.ext
  change (∑ i : Fin n, ∑ j : Fin n,
      M.e i i₀ * (0 : R) * M.e i₀ j) = 0
  simp

/-- Coercing a finite sum of matrix coefficients from the base corner to `R`
commutes with summation. The map is non-unital: its identity is `e i₀ i₀`,
not the ambient identity of `R`. -/
private def diagonalCornerInclusion (i₀ : Fin n) : (M.diagonalIdempotent i₀).Corner →ₙ+* R :=
  NonUnitalSubsemiringClass.subtype (NonUnitalRing.corner (M.e i₀ i₀))

private theorem diagonalCorner_sum_val (i₀ : Fin n) (s : Finset (Fin n))
    (f : Fin n → (M.diagonalIdempotent i₀).Corner) :
    (∑ k ∈ s, f k).val = ∑ k ∈ s, (f k).val := by
  change M.diagonalCornerInclusion i₀ (∑ k ∈ s, f k) = _
  rw [map_sum]
  rfl

/-- The coordinate embedding preserves matrix multiplication. The middle
matrix-unit product contracts the two finite indices, and the corner identity
acts on each coefficient. -/
theorem cornerMatrixMap_mul (i₀ : Fin n)
    (A B : Matrix (Fin n) (Fin n) (M.diagonalIdempotent i₀).Corner) :
    M.cornerMatrixMap i₀ (A * B) = M.cornerMatrixMap i₀ A * M.cornerMatrixMap i₀ B := by
  apply Subtype.ext
  have hentry (i j : Fin n) :
      ((A * B) i j).val = ∑ k : Fin n, (A i k).val * (B k j).val := by
    change (∑ k : Fin n, A i k * B k j).val = _
    rw [diagonalCorner_sum_val]
    change (∑ k : Fin n, (A i k).val * (B k j).val) = _
    rfl
  change (∑ i : Fin n, ∑ j : Fin n,
      M.e i i₀ * ((A * B) i j).val * M.e i₀ j) =
    (∑ i : Fin n, ∑ j : Fin n, M.e i i₀ * (A i j).val * M.e i₀ j) *
      ∑ k : Fin n, ∑ l : Fin n, M.e k i₀ * (B k l).val * M.e i₀ l
  simp_rw [hentry]
  have hcorner (i j : Fin n) :
      (A i j).val * M.e i₀ i₀ = (A i j).val := by
    exact (Subsemigroup.mem_corner_iff (M.diagonalIdempotent i₀)).mp (A i j).2 |>.2
  have hcontract (i : Fin n) :
      (∑ j : Fin n, M.e i i₀ * (A i j).val * M.e i₀ j) *
          (∑ k : Fin n, ∑ l : Fin n, M.e k i₀ * (B k l).val * M.e i₀ l) =
        ∑ j : Fin n, ∑ l : Fin n,
          M.e i i₀ * (A i j).val * (B j l).val * M.e i₀ l := by
    have hterm (j k l : Fin n) :
        (M.e i i₀ * (A i j).val * M.e i₀ j) *
            (M.e k i₀ * (B k l).val * M.e i₀ l) =
          if j = k then
            M.e i i₀ * ((A i j).val * (B k l).val) * M.e i₀ l else 0 := by
      rw [show (M.e i i₀ * (A i j).val * M.e i₀ j) *
          (M.e k i₀ * (B k l).val * M.e i₀ l) =
        M.e i i₀ * (A i j).val * (M.e i₀ j * M.e k i₀) *
          (B k l).val * M.e i₀ l by noncomm_ring]
      rw [M.mul_rule i₀ j k i₀]
      by_cases hjk : j = k
      · subst k
        simp only [ite_true]
        calc
          M.e i i₀ * (A i j).val * M.e i₀ i₀ * (B j l).val * M.e i₀ l =
              M.e i i₀ * ((A i j).val * M.e i₀ i₀) * (B j l).val * M.e i₀ l := by
            noncomm_ring
          _ = M.e i i₀ * (A i j).val * (B j l).val * M.e i₀ l := by rw [hcorner]
          _ = M.e i i₀ * ((A i j).val * (B j l).val) * M.e i₀ l := by noncomm_ring
      · simp [hjk]
    calc
      (∑ j : Fin n, M.e i i₀ * (A i j).val * M.e i₀ j) *
          (∑ k : Fin n, ∑ l : Fin n, M.e k i₀ * (B k l).val * M.e i₀ l) =
        ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          (M.e i i₀ * (A i j).val * M.e i₀ j) *
            (M.e k i₀ * (B k l).val * M.e i₀ l) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.mul_sum]
      _ = ∑ j : Fin n, ∑ l : Fin n, ∑ k : Fin n,
          if j = k then
            M.e i i₀ * ((A i j).val * (B k l).val) * M.e i₀ l else 0 := by
        simp_rw [hterm]
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.sum_comm]
      _ = ∑ j : Fin n, ∑ l : Fin n,
          M.e i i₀ * ((A i j).val * (B j l).val) * M.e i₀ l := by
        simp
      _ = ∑ j : Fin n, ∑ l : Fin n,
          M.e i i₀ * (A i j).val * (B j l).val * M.e i₀ l := by
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro l _
        noncomm_ring
  calc
    (∑ i : Fin n, ∑ j : Fin n,
        M.e i i₀ * (∑ k : Fin n, (A i k).val * (B k j).val) * M.e i₀ j) =
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        M.e i i₀ * (A i k).val * (B k j).val * M.e i₀ j := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      noncomm_ring
    _ = ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n,
        M.e i i₀ * (A i j).val * (B j l).val * M.e i₀ l := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = (∑ i : Fin n, ∑ j : Fin n, M.e i i₀ * (A i j).val * M.e i₀ j) *
        ∑ k : Fin n, ∑ l : Fin n, M.e k i₀ * (B k l).val * M.e i₀ l := by
      symm
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      exact hcontract i

/-- The coordinate embedding maps the matrix identity to the support identity. -/
@[simp] theorem cornerMatrixMap_one (i₀ : Fin n) :
    M.cornerMatrixMap i₀ (1 : Matrix (Fin n) (Fin n) (M.diagonalIdempotent i₀).Corner) = 1 := by
  apply Subtype.ext
  change (∑ i : Fin n, ∑ j : Fin n,
      M.e i i₀ * ((1 : Matrix (Fin n) (Fin n) (M.diagonalIdempotent i₀).Corner) i j).val *
        M.e i₀ j) = M.support
  have hcoe (i j : Fin n) :
      ((if i = j then (1 : (M.diagonalIdempotent i₀).Corner) else 0).val) =
        if i = j then M.e i₀ i₀ else 0 := by
    by_cases h : i = j
    · simp only [ite_eq_left h]
      rfl
    · simp only [ite_eq_right h]
      rfl
  simp only [Matrix.one_apply, hcoe, mul_ite, ite_mul, mul_zero, zero_mul]
  rw [support]
  apply Finset.sum_congr rfl
  intro i _
  simp
  calc
    M.e i i₀ * M.e i₀ i₀ * M.e i₀ i = M.e i i₀ * M.e i₀ i := by
      rw [M.mul_rule]
      simp
    _ = M.e i i := by rw [M.mul_rule]; simp

/-- The coordinate embedding as a unital ring homomorphism. -/
def cornerMatrixRingHom (i₀ : Fin n) :
    Matrix (Fin n) (Fin n) (M.diagonalIdempotent i₀).Corner →+*
      (show IsIdempotentElem M.support from M.support_mul_self).Corner where
  toFun := M.cornerMatrixMap i₀
  map_one' := M.cornerMatrixMap_one i₀
  map_mul' := M.cornerMatrixMap_mul i₀
  map_zero' := M.cornerMatrixMap_zero i₀
  map_add' := M.cornerMatrixMap_add i₀

/-- The coordinate maps are inverse on matrices: the matrix-unit relations
select precisely the `(i,j)` entry, and the corner identity reduces the two
remaining diagonal factors. -/
theorem cornerMatrixRead_cornerMatrixMap (i₀ : Fin n)
    (A : Matrix (Fin n) (Fin n) (M.diagonalIdempotent i₀).Corner) :
    M.cornerMatrixRead i₀ (M.cornerMatrixMap i₀ A) = A := by
  ext i j
  apply Subtype.ext
  change M.e i₀ i *
    (∑ a : Fin n, ∑ b : Fin n,
      M.e a i₀ * (A a b).val * M.e i₀ b) * M.e j i₀ = (A i j).val
  simp only [Finset.mul_sum, Finset.sum_mul]
  calc
    (∑ a : Fin n, ∑ b : Fin n,
      M.e i₀ i * (M.e a i₀ * (A a b).val * M.e i₀ b) * M.e j i₀) =
      ∑ a : Fin n, ∑ b : Fin n,
        if a = i then if b = j then (A a b).val else 0 else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      rw [show M.e i₀ i * (M.e a i₀ * (A a b).val * M.e i₀ b) * M.e j i₀ =
        (M.e i₀ i * M.e a i₀) * (A a b).val * (M.e i₀ b * M.e j i₀) by noncomm_ring]
      rw [M.mul_rule, M.mul_rule]
      by_cases ha : i = a
      · subst a
        by_cases hb : b = j
        · subst b
          simp
          rcases (Subsemigroup.mem_corner_iff (M.diagonalIdempotent i₀)).mp
              (A i j).2 with ⟨hleft, hright⟩
          calc
            M.e i₀ i₀ * (A i j).val * M.e i₀ i₀ =
                (A i j).val * M.e i₀ i₀ := by rw [hleft]
            _ = (A i j).val := hright
        · simp [hb]
      · have hai : a ≠ i := Ne.symm ha
        by_cases hb : b = j <;> simp [ha, hai, hb]
    _ = (A i j).val := by simp

/-- The coordinate maps are inverse on the supported corner. -/
theorem cornerMatrixMap_cornerMatrixRead (i₀ : Fin n)
    (x : (show IsIdempotentElem M.support from M.support_mul_self).Corner) :
    M.cornerMatrixMap i₀ (M.cornerMatrixRead i₀ x) = x := by
  apply Subtype.ext
  change (∑ i : Fin n, ∑ j : Fin n,
      M.e i i₀ * (M.e i₀ i * x.val * M.e j i₀) * M.e i₀ j) = x.val
  calc
    (∑ i : Fin n, ∑ j : Fin n,
        M.e i i₀ * (M.e i₀ i * x.val * M.e j i₀) * M.e i₀ j) =
      (∑ i : Fin n, M.e i i) * x.val * (∑ j : Fin n, M.e j j) := by
      symm
      rw [Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [show M.e i i₀ * (M.e i₀ i * x.val * M.e j i₀) * M.e i₀ j =
        (M.e i i₀ * M.e i₀ i) * x.val * (M.e j i₀ * M.e i₀ j) by noncomm_ring]
      rw [M.mul_rule, M.mul_rule]
      simp
    _ = x.val := by
      rcases (Subsemigroup.mem_corner_iff M.support_mul_self).mp x.2 with ⟨hxleft, hxright⟩
      change M.support * x.val = x.val at hxleft
      change x.val * M.support = x.val at hxright
      change M.support * x.val * M.support = x.val
      rw [hxleft, hxright]

/-- The coordinate embedding is bijective, with inverse given by reading the
matrix-unit coefficients. This states the reusable property of the map
directly; the ring and star-ring equivalences below add their respective laws. -/
theorem cornerMatrixMap_bijective (i₀ : Fin n) :
    Function.Bijective (M.cornerMatrixMap i₀) := by
  constructor
  · intro A B h
    calc
      A = M.cornerMatrixRead i₀ (M.cornerMatrixMap i₀ A) :=
        (M.cornerMatrixRead_cornerMatrixMap i₀ A).symm
      _ = M.cornerMatrixRead i₀ (M.cornerMatrixMap i₀ B) := by rw [h]
      _ = B := M.cornerMatrixRead_cornerMatrixMap i₀ B
  · intro x
    exact ⟨M.cornerMatrixRead i₀ x, M.cornerMatrixMap_cornerMatrixRead i₀ x⟩

/-- Partial matrix units identify the full matrix ring over a diagonal corner
with the ring supported by the sum of the diagonal cuts. -/
noncomputable def cornerMatrixRingEquiv (i₀ : Fin n) :
    Matrix (Fin n) (Fin n) (M.diagonalIdempotent i₀).Corner ≃+*
      (show IsIdempotentElem M.support from M.support_mul_self).Corner :=
  RingEquiv.ofBijective (M.cornerMatrixRingHom i₀)
    (M.cornerMatrixMap_bijective i₀)

/-- The matrix-unit corner identification also preserves the involution.
Thus this is an algebraic star-ring equivalence, with no norm or closure claim. -/
noncomputable def cornerMatrixStarRingEquiv (i₀ : Fin n) :
    Matrix (Fin n) (Fin n) (M.diagonalIdempotent i₀).Corner ≃⋆+*
      (show IsIdempotentElem M.support from M.support_mul_self).Corner := by
  refine ⟨M.cornerMatrixRingEquiv i₀, ?_⟩
  intro A
  apply Subtype.ext
  change ∑ i : Fin n, ∑ j : Fin n,
      M.e i i₀ * ((star A) i j).val * M.e i₀ j =
    star (∑ i : Fin n, ∑ j : Fin n,
      M.e i i₀ * (A i j).val * M.e i₀ j)
  simp only [star_sum, star_mul, M.star_rule, Matrix.star_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  noncomm_ring

end PartialMatrixUnits
end MatrixUnitCorner

end InfoGeometry.Algebra.IdempotentCornerCommutant

