/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.CayleyDicksonEmbedding
import InfoGeometry.Algebra.FiniteSpinAlgebra
import Mathlib.Algebra.Module.Prod

/-!
# Cayley--Dickson coordinate tower over a nonassociative base

This owner builds a recursive pair-coordinate carrier from a `NonAssocRing` and
`StarRing` base, with the usual Cayley--Dickson product. It supplies recursive
ring/star and module structures, finite-dimensional rank doubling, index-aware
star-preserving embeddings, first-coordinate projections, and the level-one
identification with the repository's existing `AlbertStep` at parameter `-1`.

`AlbertStep` itself assumes an associative ring, so it is only used for the
level-one comparison; the recursive carrier is the repository-native product
type. The finrank theorem assumes the base module is finite, as finrank does not
record the cardinal dimension of an infinite free module.
-/

set_option autoImplicit false

namespace InfoGeometry.Canonical

open AlbertCayleyDickson
open AlbertStep

variable {F A : Type*} [CommRing F] [Ring A] [Algebra F A] [StarRing A] {γ : F}

noncomputable def coordEquiv (γ : F) : AlbertStep F A γ ≃ A × A where
  toFun x := (x.p, x.q)
  invFun x := ⟨x.1, x.2⟩
  left_inv x := by cases x; rfl
  right_inv x := by cases x; rfl

noncomputable def coordAddEquiv (γ : F) : AlbertStep F A γ ≃+ A × A where
  toEquiv := coordEquiv (F := F) (A := A) γ
  map_add' _ _ := rfl

noncomputable instance : AddCommGroup (AlbertStep F A γ) :=
  Equiv.addCommGroup (coordEquiv (F := F) (A := A) γ)

noncomputable instance : Module F (AlbertStep F A γ) :=
  AddEquiv.module F (coordAddEquiv (F := F) (A := A) γ)

end InfoGeometry.Canonical

namespace InfoGeometry.Canonical.CayleyDicksonTower

universe u v

/-! ### Iterated coordinate carrier

`AlbertStep` requires an associative `Ring` at each input level, so it cannot
itself be iterated through the nonassociative octonion stage. The recursive
carrier below keeps the same pair coordinates and Cayley--Dickson product,
while requiring only `NonAssocRing` and `StarRing` at the base. At level one,
its product is the existing Albert product with parameter `-1`; a compatibility
lemma is given below.
-/

/-- Recursive Cayley--Dickson coordinate carrier. -/
def CayleyDicksonIter (A : Type u) : ℕ → Type u
  | 0 => A
  | k + 1 => CayleyDicksonIter A k × CayleyDicksonIter A k

instance instZeroIter {A : Type u} [Zero A] : ∀ k, Zero (CayleyDicksonIter A k)
  | 0 => (inferInstance : Zero A)
  | k + 1 => ⟨(instZeroIter k).zero, (instZeroIter k).zero⟩

instance instOneIter {A : Type u} [Zero A] [One A] : ∀ k, One (CayleyDicksonIter A k)
  | 0 => (inferInstance : One A)
  | k + 1 => ⟨(instOneIter k).one, (instZeroIter k).zero⟩

instance instAddIter {A : Type u} [Add A] : ∀ k, Add (CayleyDicksonIter A k)
  | 0 => (inferInstance : Add A)
  | k + 1 => ⟨fun x y => ((instAddIter k).add x.1 y.1, (instAddIter k).add x.2 y.2)⟩

instance instNegIter {A : Type u} [Neg A] : ∀ k, Neg (CayleyDicksonIter A k)
  | 0 => (inferInstance : Neg A)
  | k + 1 => ⟨fun x => ((instNegIter k).neg x.1, (instNegIter k).neg x.2)⟩

instance instSubIter {A : Type u} [Sub A] : ∀ k, Sub (CayleyDicksonIter A k)
  | 0 => (inferInstance : Sub A)
  | k + 1 => ⟨fun x y => ((instSubIter k).sub x.1 y.1, (instSubIter k).sub x.2 y.2)⟩

instance instNatCastIter {A : Type u} [Zero A] [NatCast A] :
    ∀ k, NatCast (CayleyDicksonIter A k)
  | 0 => (inferInstance : NatCast A)
  | k + 1 => ⟨fun n => ((instNatCastIter k).natCast n, (instZeroIter k).zero)⟩

instance instIntCastIter {A : Type u} [Zero A] [IntCast A] :
    ∀ k, IntCast (CayleyDicksonIter A k)
  | 0 => (inferInstance : IntCast A)
  | k + 1 => ⟨fun z => ((instIntCastIter k).intCast z, (instZeroIter k).zero)⟩

instance instSMulIter {R : Type v} {A : Type u} [SMul R A] :
    ∀ k, SMul R (CayleyDicksonIter A k)
  | 0 => (inferInstance : SMul R A)
  | k + 1 => ⟨fun r x => ((instSMulIter k).smul r x.1, (instSMulIter k).smul r x.2)⟩

instance instStarIter {A : Type u} [Neg A] [Star A] :
    ∀ k, Star (CayleyDicksonIter A k)
  | 0 => (inferInstance : Star A)
  | k + 1 => ⟨fun x => ((instStarIter k).star x.1, (instNegIter k).neg x.2)⟩

instance instMulIter {A : Type u} [Mul A] [Add A] [Sub A] [Neg A] [Star A] :
    ∀ k, Mul (CayleyDicksonIter A k)
  | 0 => (inferInstance : Mul A)
  | k + 1 => ⟨fun x y =>
      ((instSubIter k).sub ((instMulIter k).mul x.1 y.1)
        ((instMulIter k).mul ((instStarIter k).star y.2) x.2),
       (instAddIter k).add ((instMulIter k).mul y.2 x.1)
        ((instMulIter k).mul x.2 ((instStarIter k).star y.1)))⟩

@[simp] theorem add_fst_iter {A : Type u} [Add A] (k : ℕ)
    (x y : CayleyDicksonIter A (k + 1)) : (x + y).1 = x.1 + y.1 := rfl

@[simp] theorem add_snd_iter {A : Type u} [Add A] (k : ℕ)
    (x y : CayleyDicksonIter A (k + 1)) : (x + y).2 = x.2 + y.2 := rfl

@[simp] theorem neg_fst_iter {A : Type u} [Neg A] (k : ℕ)
    (x : CayleyDicksonIter A (k + 1)) : (-x).1 = -x.1 := rfl

@[simp] theorem neg_snd_iter {A : Type u} [Neg A] (k : ℕ)
    (x : CayleyDicksonIter A (k + 1)) : (-x).2 = -x.2 := rfl

@[simp] theorem sub_fst_iter {A : Type u} [Sub A] (k : ℕ)
    (x y : CayleyDicksonIter A (k + 1)) : (x - y).1 = x.1 - y.1 := rfl

@[simp] theorem sub_snd_iter {A : Type u} [Sub A] (k : ℕ)
    (x y : CayleyDicksonIter A (k + 1)) : (x - y).2 = x.2 - y.2 := rfl

@[simp] theorem star_fst_iter {A : Type u} [Neg A] [Star A] (k : ℕ)
    (x : CayleyDicksonIter A (k + 1)) : (star x).1 = star x.1 := rfl

@[simp] theorem star_snd_iter {A : Type u} [Neg A] [Star A] (k : ℕ)
    (x : CayleyDicksonIter A (k + 1)) : (star x).2 = -x.2 := rfl

@[simp] theorem smul_fst_iter {R : Type v} {A : Type u} [SMul R A] (k : ℕ)
    (r : R) (x : CayleyDicksonIter A (k + 1)) : (r • x).1 = r • x.1 := rfl

@[simp] theorem smul_snd_iter {R : Type v} {A : Type u} [SMul R A] (k : ℕ)
    (r : R) (x : CayleyDicksonIter A (k + 1)) : (r • x).2 = r • x.2 := rfl

@[simp] theorem mul_fst_iter {A : Type u} [Mul A] [Add A] [Sub A] [Neg A] [Star A]
    (k : ℕ) (x y : CayleyDicksonIter A (k + 1)) :
    (x * y).1 = x.1 * y.1 - star y.2 * x.2 := rfl

@[simp] theorem mul_snd_iter {A : Type u} [Mul A] [Add A] [Sub A] [Neg A] [Star A]
    (k : ℕ) (x y : CayleyDicksonIter A (k + 1)) :
    (x * y).2 = y.2 * x.1 + x.2 * star y.1 := rfl

@[simp] theorem zero_fst_iter {A : Type u} [Zero A] (k : ℕ) :
    (0 : CayleyDicksonIter A (k + 1)).1 = 0 := rfl

@[simp] theorem zero_snd_iter {A : Type u} [Zero A] (k : ℕ) :
    (0 : CayleyDicksonIter A (k + 1)).2 = 0 := rfl

@[simp] theorem one_fst_iter {A : Type u} [Zero A] [One A] (k : ℕ) :
    (1 : CayleyDicksonIter A (k + 1)).1 = 1 := rfl

@[simp] theorem one_snd_iter {A : Type u} [Zero A] [One A] (k : ℕ) :
    (1 : CayleyDicksonIter A (k + 1)).2 = 0 := rfl

/-- Pair constructor for the iterated coordinate carrier. -/
def mkIter {A : Type u} {k : ℕ} (a b : CayleyDicksonIter A k) :
    CayleyDicksonIter A (k + 1) := (a, b)

@[simp] theorem mkIter_fst {A : Type u} {k : ℕ} (a b : CayleyDicksonIter A k) :
    (mkIter a b).1 = a := rfl

@[simp] theorem mkIter_snd {A : Type u} {k : ℕ} (a b : CayleyDicksonIter A k) :
    (mkIter a b).2 = b := rfl

@[simp] theorem mkIter_mul {A : Type u} [Mul A] [Add A] [Sub A] [Neg A] [Star A]
    {k : ℕ} (a b c d : CayleyDicksonIter A k) :
    mkIter a b * mkIter c d =
      mkIter (a * c - star d * b) (d * a + b * star c) := rfl

@[simp] theorem mkIter_star {A : Type u} [Neg A] [Star A] {k : ℕ}
    (a b : CayleyDicksonIter A k) : star (mkIter a b) = mkIter (star a) (-b) := rfl

instance instAddCommMonoidIter {A : Type u} [AddCommMonoid A] (k : ℕ) :
    AddCommMonoid (CayleyDicksonIter A k) where
  add := (instAddIter k).add
  zero := (instZeroIter k).zero
  nsmul := (instSMulIter (R := ℕ) k).smul
  add_assoc := by induction k with
    | zero => exact fun x y z => add_assoc (G := A) x y z
    | succ k ih => exact fun x y z => Prod.ext (ih _ _ _) (ih _ _ _)
  zero_add := by induction k with
    | zero => exact fun x => zero_add (M := A) x
    | succ k ih => exact fun x => Prod.ext (ih _) (ih _)
  add_zero := by induction k with
    | zero => exact fun x => add_zero (M := A) x
    | succ k ih => exact fun x => Prod.ext (ih _) (ih _)
  nsmul_zero := by induction k with
    | zero => exact fun x => zero_nsmul (M := A) x
    | succ k ih => exact fun x => Prod.ext (ih _) (ih _)
  nsmul_succ := by induction k with
    | zero => exact fun n x => succ_nsmul (M := A) x n
    | succ k ih => exact fun n x => Prod.ext (ih _ _) (ih _ _)
  add_comm := by induction k with
    | zero => exact fun x y => add_comm (G := A) x y
    | succ k ih => exact fun x y => Prod.ext (ih _ _) (ih _ _)

instance instAddCommGroupIter {A : Type u} [AddCommGroup A] (k : ℕ) :
    AddCommGroup (CayleyDicksonIter A k) where
  __ := instAddCommMonoidIter k
  neg := (instNegIter k).neg
  sub := (instSubIter k).sub
  zsmul := (instSMulIter (R := ℤ) k).smul
  neg_add_cancel := by induction k with
    | zero => exact fun x => neg_add_cancel (G := A) x
    | succ k ih => exact fun x => Prod.ext (ih _) (ih _)
  sub_eq_add_neg := by induction k with
    | zero => exact fun x y => sub_eq_add_neg (G := A) x y
    | succ k ih => exact fun x y => Prod.ext (ih _ _) (ih _ _)
  zsmul_zero' := by induction k with
    | zero => exact fun x => zero_zsmul (G := A) x
    | succ k ih => exact fun x => Prod.ext (ih _) (ih _)
  zsmul_succ' := by induction k with
    | zero => exact fun n x => SubNegMonoid.zsmul_succ' (G := A) n x
    | succ k ih => exact fun n x => Prod.ext (ih _ _) (ih _ _)
  zsmul_neg' := by induction k with
    | zero => exact fun n x => SubNegMonoid.zsmul_neg' (G := A) n x
    | succ k ih => exact fun n x => Prod.ext (ih _ _) (ih _ _)

instance instAddCommGroupWithOneIter {A : Type u} [AddCommGroupWithOne A] (k : ℕ) :
    AddCommGroupWithOne (CayleyDicksonIter A k) where
  __ := instAddCommGroupIter k
  one := (instOneIter k).one
  natCast := (instNatCastIter k).natCast
  intCast := (instIntCastIter k).intCast
  natCast_zero := by induction k with
    | zero => exact Nat.cast_zero (R := A)
    | succ k ih => exact Prod.ext ih rfl
  natCast_succ n := by induction k with
    | zero => exact Nat.cast_succ (R := A) n
    | succ k ih =>
        refine Prod.ext ih ?_
        change (0 : CayleyDicksonIter A k) = 0 + 0
        exact (add_zero (0 : CayleyDicksonIter A k)).symm
  intCast_ofNat n := by induction k with
    | zero => exact Int.cast_natCast (R := A) n
    | succ k ih => exact Prod.ext ih rfl
  intCast_negSucc n := by induction k with
    | zero => exact Int.cast_negSucc (R := A) n
    | succ k ih =>
        refine Prod.ext ih ?_
        change (0 : CayleyDicksonIter A k) = -(0 : CayleyDicksonIter A k)
        exact neg_zero.symm

instance instStarAddMonoidIter {A : Type u} [NonAssocRing A] [StarRing A] (k : ℕ) :
    StarAddMonoid (CayleyDicksonIter A k) where
  star_involutive := by
    induction k with
    | zero => exact fun x => star_star (R := A) x
    | succ k ih =>
        intro x
        change (star (star x.1), -(-x.2)) = (x.1, x.2)
        exact Prod.ext (ih x.1) (neg_neg x.2)
  star_add := by
    induction k with
    | zero => exact fun x y => star_add (R := A) x y
    | succ k ih =>
        intro x y
        change (star (x.1 + y.1), -(x.2 + y.2)) =
          (star x.1 + star y.1, -x.2 + -y.2)
        exact Prod.ext (ih x.1 y.1) (neg_add _ _)

private theorem ringAxiomsIter {A : Type u} [NonAssocRing A] [StarRing A] (k : ℕ) :
    star (1 : CayleyDicksonIter A k) = 1 ∧
      (∀ x : CayleyDicksonIter A k, 0 * x = 0) ∧
      (∀ x : CayleyDicksonIter A k, x * 0 = 0) ∧
      (∀ x : CayleyDicksonIter A k, 1 * x = x) ∧
      (∀ x : CayleyDicksonIter A k, x * 1 = x) ∧
      (∀ x y z : CayleyDicksonIter A k, x * (y + z) = x * y + x * z) ∧
      (∀ x y z : CayleyDicksonIter A k, (x + y) * z = x * z + y * z) := by
  induction k with
  | zero =>
      exact ⟨star_one (R := A), (fun x : A => zero_mul (M₀ := A) x),
        (fun x : A => mul_zero (M₀ := A) x), (fun x : A => one_mul (M := A) x),
        (fun x : A => mul_one (M := A) x), (fun x y z : A => left_distrib (R := A) x y z),
        (fun x y z : A => right_distrib (R := A) x y z)⟩
  | succ k ih =>
      obtain ⟨hs, hzL, hzR, hoL, hoR, hl, hr⟩ := ih
      refine ⟨Prod.ext hs (by simp [one_snd_iter, zero_snd_iter]), ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro x
        apply Prod.ext
        · simp [mul_fst_iter, zero_fst_iter, zero_snd_iter, hzL, hzR]
        · simp [mul_snd_iter, zero_fst_iter, zero_snd_iter, hzL, hzR]
      · intro x
        apply Prod.ext
        · simp [mul_fst_iter, zero_fst_iter, zero_snd_iter, hzL, hzR]
        · simp [mul_snd_iter, zero_fst_iter, zero_snd_iter, hzL, hzR]
      · intro x
        apply Prod.ext
        · simp [mul_fst_iter, one_fst_iter, one_snd_iter, zero_fst_iter,
            zero_snd_iter, hzR, hoL]
        · simp [mul_snd_iter, one_fst_iter, one_snd_iter, zero_fst_iter,
            zero_snd_iter, hzL, hoR]
      · intro x
        apply Prod.ext
        · simp [mul_fst_iter, one_fst_iter, one_snd_iter, zero_fst_iter,
            zero_snd_iter, hzL, hoR, hs]
        · simp [mul_snd_iter, one_fst_iter, one_snd_iter, zero_fst_iter,
            zero_snd_iter, hzL, hoR, hs]
      · intro x y z
        apply Prod.ext
        · simp [mul_fst_iter, mul_snd_iter, add_fst_iter, add_snd_iter,
            star_add, hl, hr] <;> abel
        · simp [mul_fst_iter, mul_snd_iter, add_fst_iter, add_snd_iter,
            star_add, hl, hr] <;> abel
      · intro x y z
        apply Prod.ext
        · simp [mul_fst_iter, mul_snd_iter, add_fst_iter, add_snd_iter,
            hl, hr] <;> abel
        · simp [mul_fst_iter, mul_snd_iter, add_fst_iter, add_snd_iter,
            hl, hr] <;> abel

instance instNonAssocRingIter {A : Type u} [NonAssocRing A] [StarRing A] (k : ℕ) :
    NonAssocRing (CayleyDicksonIter A k) where
  __ := instAddCommGroupWithOneIter k
  mul := (instMulIter k).mul
  left_distrib := (ringAxiomsIter (A := A) k).2.2.2.2.2.1
  right_distrib := (ringAxiomsIter (A := A) k).2.2.2.2.2.2
  zero_mul := (ringAxiomsIter (A := A) k).2.1
  mul_zero := (ringAxiomsIter (A := A) k).2.2.1
  one_mul := (ringAxiomsIter (A := A) k).2.2.2.1
  mul_one := (ringAxiomsIter (A := A) k).2.2.2.2.1

instance instStarRingIter {A : Type u} [NonAssocRing A] [StarRing A] (k : ℕ) :
    StarRing (CayleyDicksonIter A k) where
  __ := instStarAddMonoidIter k
  star_mul := by
    induction k with
    | zero => exact star_mul (R := A)
    | succ k ih =>
        intro x y
        apply Prod.ext
        · simp [mul_fst_iter, star_fst_iter, star_snd_iter, ih,
            star_sub, star_add, star_neg, neg_mul, mul_neg, star_star]
        · simp [mul_snd_iter, star_snd_iter, star_fst_iter, ih,
            star_add, neg_add, star_star]

section LinearStructure

variable {R : Type v} {A : Type u}

instance instDistribMulActionIter [Monoid R] [AddCommMonoid A] [DistribMulAction R A]
    (k : ℕ) : DistribMulAction R (CayleyDicksonIter A k) := by
  induction k with
  | zero => change DistribMulAction R A; exact inferInstance
  | succ k ih =>
      letI : DistribMulAction R (CayleyDicksonIter A k) := ih
      exact Prod.distribMulAction

instance instModuleIter [Semiring R] [AddCommMonoid A] [Module R A]
    (k : ℕ) : Module R (CayleyDicksonIter A k) := by
  induction k with
  | zero => change Module R A; exact inferInstance
  | succ k ih =>
      letI : Module R (CayleyDicksonIter A k) := ih
      exact Prod.instModule

def zeroLinearEquiv [Semiring R] [AddCommMonoid A] [Module R A] :
    CayleyDicksonIter A 0 ≃ₗ[R] A where
  toFun x := x
  invFun x := x
  map_add' _ _ := rfl
  map_smul' r x := by change r • x = r • x; rfl
  left_inv _ := rfl
  right_inv _ := rfl

def linearEquivProdIter [Semiring R] [AddCommMonoid A] [Module R A] (k : ℕ) :
    CayleyDicksonIter A (k + 1) ≃ₗ[R] CayleyDicksonIter A k × CayleyDicksonIter A k where
  toFun x := x
  invFun x := x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

instance instModuleFreeIter [Semiring R] [AddCommMonoid A] [Module R A]
    [Module.Free R A] (k : ℕ) : Module.Free R (CayleyDicksonIter A k) := by
  induction k with
  | zero => exact Module.Free.of_equiv (zeroLinearEquiv (R := R) (A := A)).symm
  | succ k ih =>
      letI : Module.Free R (CayleyDicksonIter A k) := ih
      exact Module.Free.of_equiv (linearEquivProdIter (R := R) (A := A) k).symm

instance instModuleFiniteIter [Semiring R] [AddCommMonoid A] [Module R A]
    [Module.Finite R A] (k : ℕ) : Module.Finite R (CayleyDicksonIter A k) := by
  induction k with
  | zero => change Module.Finite R A; exact inferInstance
  | succ k ih =>
      letI : Module.Finite R (CayleyDicksonIter A k) := ih
      exact Module.Finite.equiv (linearEquivProdIter (R := R) (A := A) k).symm

theorem finrank_cayleyDicksonIter [Semiring R] [StrongRankCondition R]
    [AddCommMonoid A] [Module R A] [Module.Free R A] [Module.Finite R A] (k : ℕ) :
    Module.finrank R (CayleyDicksonIter A k) = 2 ^ k * Module.finrank R A := by
  induction k with
  | zero => rw [(zeroLinearEquiv (R := R) (A := A)).finrank_eq, pow_zero, one_mul]
  | succ k ih =>
      rw [(linearEquivProdIter (R := R) (A := A) k).finrank_eq]
      rw [Module.finrank_prod, ih]
      rw [pow_succ']
      ring

end LinearStructure

section Embeddings

variable {A : Type u} [NonAssocRing A] [StarRing A]

def stepEmbed (k : ℕ) : CayleyDicksonIter A k →+* CayleyDicksonIter A (k + 1) where
  toFun x := (x, 0)
  map_one' := Prod.ext rfl rfl
  map_mul' x y := by
    apply Prod.ext
    · change x * y = x * y - star (0 : CayleyDicksonIter A k) * 0
      simp
    · change 0 = 0 * x + 0 * star y
      simp
  map_zero' := Prod.ext rfl rfl
  map_add' x y := Prod.ext rfl (add_zero _).symm

@[simp] theorem stepEmbed_apply (k : ℕ) (x : CayleyDicksonIter A k) :
    stepEmbed k x = (x, 0) := rfl

@[simp] theorem star_stepEmbed (k : ℕ) (x : CayleyDicksonIter A k) :
    star (stepEmbed k x) = stepEmbed k (star x) := Prod.ext rfl neg_zero

theorem stepEmbed_injective (k : ℕ) : Function.Injective (stepEmbed (A := A) k) :=
  fun _ _ h => congrArg Prod.fst h

private theorem smul_zero_iter {R : Type*} [Semiring R] [Module R A]
    (k : ℕ) (r : R) : r • (0 : CayleyDicksonIter A k) = 0 := by
  induction k with
  | zero =>
      change r • (0 : A) = 0
      exact smul_zero r
  | succ k ih =>
      exact Prod.ext ih ih

@[simp] theorem stepEmbed_smul {R : Type*} [Semiring R] [Module R A]
    (k : ℕ) (r : R) (x : CayleyDicksonIter A k) :
    stepEmbed k (r • x) = r • stepEmbed k x := by
  apply Prod.ext
  · rfl
  · change 0 = r • (0 : CayleyDicksonIter A k)
    exact (smul_zero_iter (A := A) k r).symm

/-- Transport a level along an equality of its natural-number indices. -/
def castRingEquiv {a b : ℕ} (h : a = b) :
    CayleyDicksonIter A a ≃+* CayleyDicksonIter A b := by
  subst h
  exact RingEquiv.refl _

@[simp] theorem castRingEquiv_map_star {a b : ℕ} (h : a = b)
    (x : CayleyDicksonIter A a) : castRingEquiv (A := A) h (star x) =
      star (castRingEquiv (A := A) h x) := by
  subst h
  rfl

@[simp] theorem castRingEquiv_map_smul {R : Type*} [SMul R A] {a b : ℕ}
    (h : a = b) (r : R) (x : CayleyDicksonIter A a) :
    castRingEquiv (A := A) h (r • x) = r • castRingEquiv (A := A) h x := by
  subst h
  rfl

/-- Iterated star-preserving embedding, with the associativity cast made explicit at each step. -/
def iterEmbed (m : ℕ) : (k : ℕ) → CayleyDicksonIter A m →+* CayleyDicksonIter A (m + k)
  | 0 => RingHom.id _
  | k + 1 =>
      (castRingEquiv (A := A) (Nat.add_assoc m k 1)).toRingHom.comp
        ((stepEmbed (m + k)).comp (iterEmbed m k))

@[simp] theorem iterEmbed_zero (m : ℕ) (x : CayleyDicksonIter A m) :
    iterEmbed m 0 x = x := rfl

@[simp] theorem iterEmbed_succ (m k : ℕ) (x : CayleyDicksonIter A m) :
    iterEmbed m (k + 1) x =
      castRingEquiv (A := A) (Nat.add_assoc m k 1)
        (stepEmbed (m + k) (iterEmbed m k x)) := rfl

@[simp] theorem star_iterEmbed (m k : ℕ) (x : CayleyDicksonIter A m) :
    star (iterEmbed m k x) = iterEmbed m k (star x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [iterEmbed_succ, ← castRingEquiv_map_star, star_stepEmbed, ih, iterEmbed_succ]

@[simp] theorem iterEmbed_smul {R : Type*} [Semiring R] [Module R A]
    (m k : ℕ) (r : R) (x : CayleyDicksonIter A m) :
    iterEmbed m k (r • x) = r • iterEmbed m k x := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [iterEmbed_succ, ih, stepEmbed_smul, castRingEquiv_map_smul, ← iterEmbed_succ]

theorem iterEmbed_injective (m k : ℕ) : Function.Injective (iterEmbed (A := A) m k) := by
  induction k with
  | zero => exact Function.injective_id
  | succ k ih =>
      intro x y hxy
      have h₁ := (castRingEquiv (A := A) (Nat.add_assoc m k 1)).injective
        (by simpa [iterEmbed_succ] using hxy)
      exact ih ((stepEmbed_injective (A := A) (m + k)) h₁)

/-- The directed-system embedding between any ordered pair of levels. -/
def iterEmbedLe {m n : ℕ} (h : m ≤ n) :
    CayleyDicksonIter A m →+* CayleyDicksonIter A n :=
  (castRingEquiv (A := A) (Nat.add_sub_cancel' h)).toRingHom.comp
    (iterEmbed m (n - m))

theorem iterEmbedLe_injective {m n : ℕ} (h : m ≤ n) :
    Function.Injective (iterEmbedLe (A := A) h) :=
  (castRingEquiv (A := A) (Nat.add_sub_cancel' h)).injective.comp
    (iterEmbed_injective (A := A) m (n - m))

@[simp] theorem star_iterEmbedLe {m n : ℕ} (h : m ≤ n) (x : CayleyDicksonIter A m) :
    star (iterEmbedLe (A := A) h x) = iterEmbedLe (A := A) h (star x) := by
  change star (castRingEquiv (A := A) (Nat.add_sub_cancel' h) (iterEmbed m (n - m) x)) =
    castRingEquiv (A := A) (Nat.add_sub_cancel' h) (iterEmbed m (n - m) (star x))
  rw [← castRingEquiv_map_star, star_iterEmbed]

@[simp] theorem iterEmbedLe_smul {R : Type*} [Semiring R] [Module R A]
    {m n : ℕ} (h : m ≤ n) (r : R) (x : CayleyDicksonIter A m) :
    iterEmbedLe (A := A) h (r • x) = r • iterEmbedLe (A := A) h x := by
  simp [iterEmbedLe, iterEmbed_smul, castRingEquiv_map_smul]

end Embeddings

section Projections

variable (R : Type v) {A : Type u} [Semiring R]

def stepProj [AddCommMonoid A] [Module R A] (k : ℕ) :
    CayleyDicksonIter A (k + 1) →ₗ[R] CayleyDicksonIter A k where
  toFun x := x.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Projection from an iterated level to its base coordinate, obtained by composing
the first-coordinate projections. -/
def baseProj [AddCommMonoid A] [Module R A] (k : ℕ) :
    CayleyDicksonIter A k →ₗ[R] A :=
  Nat.rec (zeroLinearEquiv (R := R) (A := A)).toLinearMap
    (fun n π => π.comp (stepProj R n)) k

@[simp] theorem baseProj_zero [AddCommMonoid A] [Module R A] (x : CayleyDicksonIter A 0) :
    baseProj R 0 x = x := rfl

@[simp] theorem baseProj_succ [AddCommMonoid A] [Module R A] (k : ℕ)
    (x : CayleyDicksonIter A (k + 1)) :
    baseProj R (k + 1) x = baseProj R k x.1 := rfl

@[simp] theorem stepProj_stepEmbed [NonAssocRing A] [StarRing A] [Module R A]
    (k : ℕ) (x : CayleyDicksonIter A k) : stepProj R k (stepEmbed k x) = x := rfl

@[simp] theorem stepProj_inr [AddCommMonoid A] [Module R A]
    (k : ℕ) (x : CayleyDicksonIter A k) : stepProj R k (0, x) = 0 := rfl

@[simp] theorem stepProj_star [NonAssocRing A] [StarRing A] [Module R A]
    (k : ℕ) (x : CayleyDicksonIter A (k + 1)) :
    stepProj R k (star x) = star (stepProj R k x) := rfl

theorem stepProj_mul_star [NonAssocRing A] [StarRing A] [Module R A]
    (k : ℕ) (x y : CayleyDicksonIter A (k + 1)) :
    stepProj R k (x * star y) = x.1 * star y.1 + star y.2 * x.2 := by
  simp [stepProj, mul_fst_iter, star_fst_iter, star_snd_iter, sub_neg_eq_add, neg_mul]

@[simp] theorem stepProj_one [AddCommMonoid A] [Module R A] [One A]
    (k : ℕ) : stepProj R k (1 : CayleyDicksonIter A (k + 1)) = 1 := rfl

@[simp] theorem baseProj_star [NonAssocRing A] [StarRing A] [Module R A]
    (k : ℕ) (x : CayleyDicksonIter A k) :
    baseProj R k (star x) = star (baseProj R k x) := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [baseProj_succ] using ih x.1

@[simp] theorem baseProj_one [AddCommMonoid A] [Module R A] [One A]
    (k : ℕ) : baseProj R k (1 : CayleyDicksonIter A k) = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [baseProj_succ] using ih

theorem baseProj_stepEmbed [NonAssocRing A] [StarRing A] [Module R A]
    (k : ℕ) (x : CayleyDicksonIter A k) :
    baseProj R (k + 1) (stepEmbed k x) = baseProj R k x := by
  rw [baseProj_succ, stepEmbed_apply]

theorem baseProj_inr [AddCommMonoid A] [Module R A]
    (k : ℕ) (x : CayleyDicksonIter A k) : baseProj R (k + 1) (mkIter 0 x) = 0 := by
  rw [baseProj_succ]
  exact map_zero (baseProj R k)

end Projections

section AlbertCompatibility

open AlbertCayleyDickson

variable {F A : Type*} [CommRing F] [Ring A] [Algebra F A] [StarRing A]

/-- Coordinate identification of level one with the existing parameterized Albert carrier. -/
def levelOneAlbertEquiv (γ : F) : CayleyDicksonIter A 1 ≃ AlbertStep F A γ where
  toFun x := ⟨x.1, x.2⟩
  invFun x := (x.p, x.q)
  left_inv x := by cases x; rfl
  right_inv x := by cases x; rfl

/-- At parameter `-1`, the level-one recursive product is precisely the Albert product. -/
theorem levelOneAlbert_mul_neg_one (x y : CayleyDicksonIter A 1) :
    levelOneAlbertEquiv (A := A) (-1 : F) (x * y) =
      AlbertStep.mul (levelOneAlbertEquiv (A := A) (-1 : F) x)
        (levelOneAlbertEquiv (A := A) (-1 : F) y) := by
  rcases x with ⟨x₁, x₂⟩
  rcases y with ⟨y₁, y₂⟩
  apply AlbertStep.ext
  · change x₁ * y₁ - star y₂ * x₂ =
      x₁ * y₁ + ((-1 : F) • (star y₂ * x₂))
    simp [sub_eq_add_neg]
  · rfl

end AlbertCompatibility

end InfoGeometry.Canonical.CayleyDicksonTower
