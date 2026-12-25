/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
module

public import InfoGeometry.Digit436.Virtual
public import Mathlib.Algebra.Group.Pi.Lemmas
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Int.NatPrime
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Relative Grothendieck group of finite families over a base

Implements $K_0(\mathrm{FinSet}/A) \simeq_+ \mathbb{Z}^A$ natively using
`GrothendieckAddGroup (A → ℕ)`. A finite family $\pi : X \to A$ maps to the
fiber-cardinality function $a \mapsto |\pi^{-1}(a)|$. Forgetting the base
is summation over $A$, which collapses distinct fiber excesses into the same
total count.
-/

namespace InfoGeometry.Arithmetic.RelativeVirtual

open Algebra InfoGeometry.Arithmetic.PointCount

noncomputable section

/-- Additive group completion of fiber-cardinality functions over a base `A`. -/
abbrev RelativeVirtual (A : Type*) := GrothendieckAddGroup (A → ℕ)

/-- Class of a finite map `π : X → A` via its fiber cardinalities. -/
def fiberClass {A X : Type*} [Fintype X] [DecidableEq A] (π : X → A) :
    RelativeVirtual A :=
  GrothendieckAddGroup.of (fun a => Fintype.card {x // π x = a})

/-- Natural-to-integer inclusion on `A`-indexed functions. -/
def natToIntHom (A : Type*) : (A → ℕ) →+ (A → ℤ) where
  toFun f a := (f a : ℤ)
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The fiber-count homomorphism `K₀(FinSet / A) →+ (A → ℤ)`. -/
def fiberCount (A : Type*) : RelativeVirtual A →+ (A → ℤ) :=
  GrothendieckAddGroup.lift (natToIntHom A)

@[simp]
theorem fiberCount_of (A : Type*) (f : A → ℕ) :
    fiberCount A (GrothendieckAddGroup.of f) = fun a => (f a : ℤ) :=
  DFunLike.congr_fun (GrothendieckAddGroup.lift.symm_apply_apply (natToIntHom A)) f

theorem fiberCount_fiberClass {A X : Type*} [Fintype X] [DecidableEq A]
    (π : X → A) (a : A) :
    fiberCount A (fiberClass π) a = (Fintype.card {x // π x = a} : ℤ) := by
  rw [fiberClass, fiberCount_of]

private theorem of_sub_of_eq_of_add {M : Type*} [AddCommMonoid M]
    {u₁ v₁ u₂ v₂ : M} (h : u₁ + v₂ = u₂ + v₁) :
    GrothendieckAddGroup.of u₁ - GrothendieckAddGroup.of v₁ =
      GrothendieckAddGroup.of u₂ - GrothendieckAddGroup.of v₂ := by
  rw [sub_eq_sub_iff_add_eq_add, ← map_add, ← map_add, h]

private theorem toNat_sub_neg_toNat (z : ℤ) :
    (z.toNat : ℤ) - ((-z).toNat : ℤ) = z := by
  rcases le_total 0 z with hz | hz
  · have hn : (-z).toNat = 0 := Int.toNat_of_nonpos (Int.neg_nonpos_of_nonneg hz)
    rw [hn, Int.ofNat_zero, sub_zero, Int.toNat_of_nonneg hz]
  · have hp : z.toNat = 0 := Int.toNat_of_nonpos hz
    have hn : ((-z).toNat : ℤ) = -z := Int.toNat_of_nonneg (Int.neg_nonneg_of_nonpos hz)
    rw [hp, Int.ofNat_zero, zero_sub, hn, neg_neg]

private theorem toNat_add_split (x y : ℤ) :
    x.toNat + y.toNat + (-(x + y)).toNat = (x + y).toNat + (-x).toNat + (-y).toNat := by
  apply Int.ofNat.inj
  have hx := toNat_sub_neg_toNat x
  have hy := toNat_sub_neg_toNat y
  have hxy := toNat_sub_neg_toNat (x + y)
  change ((x.toNat + y.toNat + (-(x + y)).toNat : ℕ) : ℤ) =
    (((x + y).toNat + (-x).toNat + (-y).toNat : ℕ) : ℤ)
  simp only [Nat.cast_add]
  have hx' : (x.toNat : ℤ) = x + ((-x).toNat : ℤ) := eq_add_of_sub_eq hx
  have hy' : (y.toNat : ℤ) = y + ((-y).toNat : ℤ) := eq_add_of_sub_eq hy
  have hxy' : ((x + y).toNat : ℤ) - (x + y) = ((-(x + y)).toNat : ℤ) :=
    (congrArg (fun z : ℤ => ((x + y).toNat : ℤ) - z) hxy.symm).trans (by ring)
  calc
    (x.toNat : ℤ) + (y.toNat : ℤ) + ((-(x + y)).toNat : ℤ)
        = (x + ((-x).toNat : ℤ)) + (y + ((-y).toNat : ℤ)) + (((x + y).toNat : ℤ) - (x + y)) := by
      rw [← hx', ← hy', hxy']
    _ = ((x + y).toNat : ℤ) + ((-x).toNat : ℤ) + ((-y).toNat : ℤ) := by ring

/-- Integer-to-relative-virtual inverse homomorphism. -/
def intToRel (A : Type*) : (A → ℤ) →+ RelativeVirtual A where
  toFun g := GrothendieckAddGroup.of (fun a => (g a).toNat) -
    GrothendieckAddGroup.of (fun a => (-g a).toNat)
  map_zero' := by simp
  map_add' g h := by
    rw [← add_sub_add_comm, ← map_add, ← map_add]
    apply of_sub_of_eq_of_add
    funext a
    dsimp only [Pi.add_apply]
    rw [← add_assoc]
    exact (toNat_add_split (g a) (h a)).symm

/-- Relative Grothendieck equivalence `K₀(FinSet / A) ≃+ (A → ℤ)`. -/
def relativeCountEquiv (A : Type*) : RelativeVirtual A ≃+ (A → ℤ) where
  toFun := fiberCount A
  invFun := intToRel A
  left_inv x := by
    have hid : (intToRel A).comp (fiberCount A) = AddMonoidHom.id (RelativeVirtual A) := by
      apply GrothendieckAddGroup.lift.symm.injective
      ext f
      change intToRel A (fiberCount A (GrothendieckAddGroup.of f)) = GrothendieckAddGroup.of f
      rw [fiberCount_of]
      change GrothendieckAddGroup.of (fun a => ((f a : ℤ)).toNat) -
          GrothendieckAddGroup.of (fun a => (-(f a : ℤ)).toNat) =
        GrothendieckAddGroup.of f
      have hpos : (fun a => ((f a : ℤ)).toNat) = f := by
        funext a; exact Int.toNat_natCast (f a)
      have hneg : (fun a => (-(f a : ℤ)).toNat) = 0 := by
        funext a; exact Int.toNat_of_nonpos (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg _))
      rw [hpos, hneg, map_zero, sub_zero]
    exact DFunLike.congr_fun hid x
  right_inv g := by
    funext a
    change fiberCount A (GrothendieckAddGroup.of (fun b => (g b).toNat) -
      GrothendieckAddGroup.of (fun b => (-g b).toNat)) a = g a
    rw [map_sub, Pi.sub_apply, fiberCount_of, fiberCount_of]
    exact toNat_sub_neg_toNat (g a)
  map_add' := map_add (fiberCount A)

/-- Forgetting the base `A` sums fiber counts into `Virtual = K₀(FinSet)`. -/
def forgetBase (A : Type*) [Fintype A] : RelativeVirtual A →+ Virtual :=
  GrothendieckAddGroup.lift
    { toFun := fun f => GrothendieckAddGroup.of (∑ a, f a)
      map_zero' := by simp
      map_add' := fun f g => by simp [Finset.sum_add_distrib] }

@[simp]
theorem forgetBase_of (A : Type*) [Fintype A] (f : A → ℕ) :
    forgetBase A (GrothendieckAddGroup.of f) = GrothendieckAddGroup.of (∑ a, f a) := by
  exact DFunLike.congr_fun (GrothendieckAddGroup.lift.symm_apply_apply _) f

theorem forgetBase_fiberClass {A X : Type*} [Fintype A] [Fintype X] [DecidableEq A]
    (π : X → A) :
    forgetBase A (fiberClass π) = finiteClass X := by
  rw [fiberClass, forgetBase_of, finiteClass]
  congr 1
  exact ((Fintype.card_congr (Equiv.sigmaFiberEquiv π)).symm.trans Fintype.card_sigma).symm

theorem count_forgetBase (A : Type*) [Fintype A] (x : RelativeVirtual A) :
    count (forgetBase A x) = ∑ a, fiberCount A x a := by
  have h : count.comp (forgetBase A) =
      { toFun := fun y => ∑ a, fiberCount A y a
        map_zero' := by simp
        map_add' := fun y z => by simp [Finset.sum_add_distrib] } := by
      apply GrothendieckAddGroup.lift.symm.injective
      ext f
      change count (forgetBase A (GrothendieckAddGroup.of f)) =
        ∑ a, fiberCount A (GrothendieckAddGroup.of f) a
      rw [forgetBase_of, fiberCount_of]
      rw [← Fintype.card_fin (∑ a, f a)]
      exact (count_finiteClass (Fin (∑ a, f a))).trans (by rw [Fintype.card_fin, Nat.cast_sum])
  exact DFunLike.congr_fun h x

/-- An explicit witness showing `RelativeVirtual` detects fiber excesses lost by `forgetBase`. -/
theorem relative_strictly_finer :
    ∃ π : Fin 4 → Fin 2,
      fiberClass π - fiberClass (id : Fin 2 → Fin 2) ≠ fiberClass (id : Fin 2 → Fin 2) ∧
      forgetBase (Fin 2) (fiberClass π) - forgetBase (Fin 2) (fiberClass (id : Fin 2 → Fin 2)) =
        forgetBase (Fin 2) (fiberClass (id : Fin 2 → Fin 2)) := by
  let π : Fin 4 → Fin 2 := fun i => if i.val < 3 then 0 else 1
  refine ⟨π, ?_, ?_⟩
  · intro heq
    have hc := congrArg (fun x => fiberCount (Fin 2) x 0) heq
    simp only [map_sub, Pi.sub_apply, fiberCount_fiberClass] at hc
    have hπ0 : Fintype.card {x : Fin 4 // π x = 0} = 3 := by decide
    have hid0 : Fintype.card {x : Fin 2 // id x = 0} = 1 := by decide
    rw [hπ0, hid0] at hc
    norm_num at hc
  · rw [forgetBase_fiberClass, forgetBase_fiberClass]
    apply countEquiv.injective
    simp only [map_sub]
    change count (finiteClass (Fin 4)) - count (finiteClass (Fin 2)) =
      count (finiteClass (Fin 2))
    rw [count_finiteClass, count_finiteClass, Fintype.card_fin, Fintype.card_fin]
    norm_num

end

end InfoGeometry.Arithmetic.RelativeVirtual
