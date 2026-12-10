/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Modular.ConstructiveAlgebraicConnesCocycle
import InfoGeometry.Erlangen.ErlangenRosettaIntertwining
import InfoGeometry.OperatorAlgebra.OperatorialKillingErlangenClosure
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Star.StarRingHom
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Abel

/-!
# Constructive Symplectization, Crossed Product, and Scale Decomposition

This module provides a strictly constructive (`0 Classical.choice`, `0 custom axioms`)
pure-Mathlib formalization filling the algebraic symplectization/crossed-product layer and
intertwining:

1. **Part 1 — Choice-Free Algebraic `ℤ`-Crossed Product (`SkewLaurentCrossedProduct A σ`)**:
   Built without `Finsupp`, `Finset.sum`, `[DecidableEq A]`, or `Equiv.Perm.zpow`, via
   `ofStarRingEquiv` (`iterStarRingEquiv`/`zpowStarRingEquiv`), `BoundedSeq A`,
   `Quotient (boundedSetoid A)`, and recursive `sumIntRange`. Includes `Ring`, `StarRing`,
   `embedAlg`, `embedAlg_injective`, `embedUnitary`, covariance, `conditionalExpectation`,
   Connes 1-cocycle `*-isomorphism` `connesCocycleIso` (with M1), and `Kˣ`-valued `dualScale`
   / `dualScaleStarEquiv`.
2. **Part 2 — Symplectization & Density-Orbit Scale Decomposition**:
   `scaleNormalizer G K ω`, `scaleChar : scaleNormalizer G K ω →* Kˣ`, normal kernel
   `unitStabilizer`, `fixingSubgroup_eq_ker_scaleChar` and `stabilizer_eq_ker_scaleChar` under
   faithful scaling, symplectization cone `sympEval` invariance, choice-free `CosetQuotient H N`
   and `cosetEquivOfSection` (avoiding Mathlib's `QuotientGroup`), and `scaleDualAction`
   intertwining `scaleChar` with `dualScale`.
3. **Part 3 — Log-Jacobian, Operatorial Killing & Beltrami/Dilaton Rosetta Synthesis**:
   Additive `logScaleCocycle` via M2's `surprisalGen`, M1 `AlgebraicConnesCocycle` /
   `AlgebraicKMSTrace` intertwining, `scaledStateMetricSubgroup` normalizing M2b's
   `ncOperatorialKillingLieSubalgebra` with unimodular kernel `stateMetricAutomorphismSubgroup`,
   local `@[instance_reducible] Ring (ParabolicOp R)` and `Algebra R (ParabolicOp R)`, and
   unimodular kernel theorems for `Mat2Op`, `ParabolicOp`, and `beltramiShearVec`.
4. **Part 4 — Concrete Noncommuting Witnesses (Trap T16)**:
   Constructive noncommuting witnesses on `IntMat2` (M1), `Mat2 ℤ` (`areaForm2` `SL₂(ℤ)` vs
   `GL₂(ℤ)`), and `ParabolicOp ℤ` (`3×3`).
-/

set_option autoImplicit false

namespace InfoGeometry.Modular.ConstructiveSymplectizationCrossedProduct

open InfoGeometry.Modular.ConstructiveAlgebraicConnesCocycle

private theorem ite_eq_left_of_true {α : Type*} {P : Prop} [Decidable P]
    (h : P) (a b : α) : (if P then a else b) = a :=
  ite_eq_left_of_eq_true a b (eq_true h)

private theorem ite_eq_right_of_false {α : Type*} {P : Prop} [Decidable P]
    (h : ¬P) (a b : α) : (if P then a else b) = b :=
  ite_eq_right_of_eq_false a b (eq_false h)

-- ============================================================================
-- Part 1: Choice-Free Algebraic ℤ-Crossed Product
-- ============================================================================

section ModularFlowFromEquiv

/-- Iterate a `StarRingEquiv` `k : ℕ` times without `Equiv.Perm.zpow`. -/
def iterStarRingEquiv {A : Type*} [Ring A] [StarRing A] (α : A ≃⋆+* A) :
    ℕ → (A ≃⋆+* A)
  | 0 => StarRingEquiv.refl
  | k + 1 => (iterStarRingEquiv α k).trans α

theorem iterStarRingEquiv_zero {A : Type*} [Ring A] [StarRing A]
    (α : A ≃⋆+* A) (x : A) :
    iterStarRingEquiv α 0 x = x :=
  rfl

theorem iterStarRingEquiv_succ_apply {A : Type*} [Ring A] [StarRing A]
    (α : A ≃⋆+* A) (k : ℕ) (x : A) :
    iterStarRingEquiv α (k + 1) x = α (iterStarRingEquiv α k x) :=
  rfl

theorem iterStarRingEquiv_apply_self {A : Type*} [Ring A] [StarRing A]
    (α : A ≃⋆+* A) (k : ℕ) (x : A) :
    iterStarRingEquiv α k (α x) = α (iterStarRingEquiv α k x) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterStarRingEquiv_succ_apply, iterStarRingEquiv_succ_apply, ih]

theorem iterStarRingEquiv_add {A : Type*} [Ring A] [StarRing A]
    (α : A ≃⋆+* A) (m n : ℕ) (x : A) :
    iterStarRingEquiv α (m + n) x =
      iterStarRingEquiv α m (iterStarRingEquiv α n x) := by
  induction m with
  | zero => rw [zero_add]; rfl
  | succ m ih =>
    rw [Nat.succ_add, iterStarRingEquiv_succ_apply, iterStarRingEquiv_succ_apply, ih]

/-- Integer power of a `StarRingEquiv` avoiding `Equiv.Perm.zpow`. -/
def zpowStarRingEquiv {A : Type*} [Ring A] [StarRing A] (α : A ≃⋆+* A) :
    ℤ → (A ≃⋆+* A)
  | Int.ofNat k => iterStarRingEquiv α k
  | Int.negSucc k => iterStarRingEquiv α.symm (k + 1)

theorem zpowStarRingEquiv_zero {A : Type*} [Ring A] [StarRing A]
    (α : A ≃⋆+* A) (x : A) :
    zpowStarRingEquiv α 0 x = x :=
  rfl

theorem zpowStarRingEquiv_one_add {A : Type*} [Ring A] [StarRing A]
    (α : A ≃⋆+* A) (n : ℤ) (x : A) :
    zpowStarRingEquiv α (1 + n) x = α (zpowStarRingEquiv α n x) := by
  cases n with
  | ofNat k =>
    change iterStarRingEquiv α (1 + k) x = α (iterStarRingEquiv α k x)
    rw [add_comm 1 k, iterStarRingEquiv_succ_apply]
  | negSucc k =>
    cases k with
    | zero =>
      change iterStarRingEquiv α 0 x = α (α.symm x)
      exact (α.apply_symm_apply x).symm
    | succ k =>
      have h1 : (1 : ℤ) + Int.negSucc (k + 1) = Int.negSucc k := by omega
      rw [h1]
      change iterStarRingEquiv α.symm (k + 1) x =
        α (iterStarRingEquiv α.symm (k + 1 + 1) x)
      rw [iterStarRingEquiv_succ_apply (α := α.symm) (k + 1) x, α.apply_symm_apply]

theorem zpowStarRingEquiv_neg_one_add {A : Type*} [Ring A] [StarRing A]
    (α : A ≃⋆+* A) (n : ℤ) (x : A) :
    zpowStarRingEquiv α (-1 + n) x = α.symm (zpowStarRingEquiv α n x) := by
  cases n with
  | ofNat k =>
    cases k with
    | zero => rfl
    | succ k =>
      have h1 : (-1 : ℤ) + ((k + 1 : ℕ) : ℤ) = (k : ℤ) := by omega
      change zpowStarRingEquiv α ((-1 : ℤ) + ((k + 1 : ℕ) : ℤ)) x = _
      rw [h1]
      change iterStarRingEquiv α k x = α.symm (iterStarRingEquiv α (k + 1) x)
      rw [iterStarRingEquiv_succ_apply, α.symm_apply_apply]
  | negSucc k =>
    have h1 : (-1 : ℤ) + Int.negSucc k = Int.negSucc (k + 1) := by omega
    rw [h1]
    change iterStarRingEquiv α.symm (k + 2) x = α.symm (iterStarRingEquiv α.symm (k + 1) x)
    rw [iterStarRingEquiv_succ_apply]

theorem zpowStarRingEquiv_add {A : Type*} [Ring A] [StarRing A]
    (α : A ≃⋆+* A) (m n : ℤ) (x : A) :
    zpowStarRingEquiv α (m + n) x =
      zpowStarRingEquiv α m (zpowStarRingEquiv α n x) := by
  induction m using Int.induction_on with
  | zero => rw [zero_add]; rfl
  | succ k ih =>
    have h1 : ((k : ℤ) + 1) + n = 1 + (k + n) := by omega
    have h2 : (k : ℤ) + 1 = 1 + k := by omega
    rw [h1, h2, zpowStarRingEquiv_one_add, zpowStarRingEquiv_one_add, ih]
  | pred k ih =>
    have h1 : (-(k : ℤ) - 1) + n = -1 + (-(k : ℤ) + n) := by omega
    have h2 : -(k : ℤ) - 1 = -1 + -(k : ℤ) := by omega
    rw [h1, h2, zpowStarRingEquiv_neg_one_add, zpowStarRingEquiv_neg_one_add, ih]

/-- Build an `AlgebraicModularFlow ℤ A` from a single `StarRingEquiv` without `Classical.choice`. -/
def ofStarRingEquiv {A : Type*} [Ring A] [StarRing A] (α : A ≃⋆+* A) :
    AlgebraicModularFlow ℤ A where
  act := zpowStarRingEquiv α
  act_zero := zpowStarRingEquiv_zero α
  act_add := zpowStarRingEquiv_add α

theorem ofStarRingEquiv_one {A : Type*} [Ring A] [StarRing A] (α : A ≃⋆+* A) (x : A) :
    ofStarRingEquiv α 1 x = α x :=
  rfl

end ModularFlowFromEquiv

section SumIntRange

/-- Recursive summation of `F : ℤ → B` over `[a, a + m)`, avoiding `Finset.sum`. -/
def sumIntRange {B : Type*} [AddCommMonoid B] (F : ℤ → B) : ℤ → ℕ → B
  | _, 0 => 0
  | a, m + 1 => sumIntRange F a m + F (a + m)

theorem sumIntRange_zero {B : Type*} [AddCommMonoid B] (F : ℤ → B) (a : ℤ) :
    sumIntRange F a 0 = 0 :=
  rfl

theorem sumIntRange_succ_right {B : Type*} [AddCommMonoid B] (F : ℤ → B) (a : ℤ) (m : ℕ) :
    sumIntRange F a (m + 1) = sumIntRange F a m + F (a + m) :=
  rfl

theorem sumIntRange_succ_left {B : Type*} [AddCommMonoid B] (F : ℤ → B) (a : ℤ) :
    ∀ m : ℕ, sumIntRange F a (m + 1) = F a + sumIntRange F (a + 1) m
  | 0 => by dsimp [sumIntRange]; rw [add_zero, zero_add, add_zero]
  | m + 1 => by
    have ih := sumIntRange_succ_left F a m
    dsimp [sumIntRange] at ih ⊢
    rw [ih, add_assoc]
    have hidx : a + ((m : ℤ) + 1) = (a + 1) + (m : ℤ) := by omega
    rw [hidx]

theorem sumIntRange_split {B : Type*} [AddCommMonoid B] (F : ℤ → B) (a : ℤ) (m : ℕ) :
    ∀ n : ℕ, sumIntRange F a (m + n) = sumIntRange F a m + sumIntRange F (a + m) n
  | 0 => by dsimp [sumIntRange]; rw [add_zero]
  | n + 1 => by
    rw [← Nat.add_assoc, sumIntRange_succ_right, sumIntRange_split F a m n,
      sumIntRange_succ_right, add_assoc]
    have hidx : a + ((m + n : ℕ) : ℤ) = (a + (m : ℤ)) + (n : ℤ) := by omega
    rw [hidx]

theorem sumIntRange_eq_zero_of_vanish {B : Type*} [AddCommMonoid B]
    (F : ℤ → B) (a : ℤ) : ∀ m : ℕ,
    (∀ k : ℤ, a ≤ k → k < a + (m : ℤ) → F k = 0) → sumIntRange F a m = 0
  | 0, _ => rfl
  | m + 1, h => by
    dsimp [sumIntRange]
    have h1 := sumIntRange_eq_zero_of_vanish F a m (fun k hk1 hk2 => h k hk1 (by omega))
    have h2 := h (a + m) (by omega) (by omega)
    rw [h1, h2, zero_add]

theorem sumIntRange_congr {B : Type*} [AddCommMonoid B]
    {F G : ℤ → B} (a : ℤ) : ∀ m : ℕ,
    (∀ k : ℤ, a ≤ k → k < a + (m : ℤ) → F k = G k) →
    sumIntRange F a m = sumIntRange G a m
  | 0, _ => rfl
  | m + 1, h => by
    dsimp [sumIntRange]
    rw [sumIntRange_congr a m (fun k hk1 hk2 => h k hk1 (by omega)),
      h (a + m) (by omega) (by omega)]

theorem sumIntRange_shift {B : Type*} [AddCommMonoid B]
    (F : ℤ → B) (a s : ℤ) : ∀ m : ℕ,
    sumIntRange (fun k => F (k + s)) a m = sumIntRange F (a + s) m
  | 0 => rfl
  | m + 1 => by
    dsimp [sumIntRange]
    rw [sumIntRange_shift F a s m]
    have hidx : a + (m : ℤ) + s = (a + s) + (m : ℤ) := by omega
    rw [hidx]

theorem sumIntRange_add {B : Type*} [AddCommMonoid B]
    (F G : ℤ → B) (a : ℤ) : ∀ m : ℕ,
    sumIntRange (fun k => F k + G k) a m = sumIntRange F a m + sumIntRange G a m
  | 0 => by dsimp [sumIntRange]; rw [add_zero]
  | m + 1 => by
    dsimp [sumIntRange]
    rw [sumIntRange_add F G a m]
    abel

theorem sumIntRange_neg {B : Type*} [AddCommGroup B]
    (F : ℤ → B) (a : ℤ) : ∀ m : ℕ,
    sumIntRange (fun k => -F k) a m = -sumIntRange F a m
  | 0 => by dsimp [sumIntRange]; rw [neg_zero]
  | m + 1 => by
    dsimp [sumIntRange]
    rw [sumIntRange_neg F a m, neg_add]

theorem mul_sumIntRange {B : Type*} [Ring B] (c : B) (F : ℤ → B) (a : ℤ) : ∀ m : ℕ,
    c * sumIntRange F a m = sumIntRange (fun k => c * F k) a m
  | 0 => by dsimp [sumIntRange]; rw [mul_zero]
  | m + 1 => by
    dsimp [sumIntRange]
    rw [mul_add, mul_sumIntRange c F a m]

theorem sumIntRange_mul {B : Type*} [Ring B] (F : ℤ → B) (c : B) (a : ℤ) : ∀ m : ℕ,
    sumIntRange F a m * c = sumIntRange (fun k => F k * c) a m
  | 0 => by dsimp [sumIntRange]; rw [zero_mul]
  | m + 1 => by
    dsimp [sumIntRange]
    rw [add_mul, sumIntRange_mul F c a m]

theorem map_sumIntRange {B C : Type*} [AddCommMonoid B] [AddCommMonoid C]
    (φ : B →+ C) (F : ℤ → B) (a : ℤ) : ∀ m : ℕ,
    φ (sumIntRange F a m) = sumIntRange (fun k => φ (F k)) a m
  | 0 => φ.map_zero
  | m + 1 => by
    dsimp [sumIntRange]
    rw [φ.map_add, map_sumIntRange φ F a m]

theorem sumIntRange_comm {B : Type*} [AddCommMonoid B]
    (H : ℤ → ℤ → B) (a b : ℤ) (m : ℕ) : ∀ n : ℕ,
    sumIntRange (fun j => sumIntRange (fun k => H j k) b n) a m =
      sumIntRange (fun k => sumIntRange (fun j => H j k) a m) b n
  | 0 => by
    dsimp [sumIntRange]
    exact sumIntRange_eq_zero_of_vanish _ a m (fun _ _ _ => rfl)
  | n + 1 => by
    dsimp [sumIntRange]
    rw [sumIntRange_add, sumIntRange_comm H a b m n]

theorem sumIntRange_widen {B : Type*} [AddCommMonoid B]
    (F : ℤ → B) (a a' : ℤ) (m m' : ℕ)
    (hle : a' ≤ a) (hhi : a + (m : ℤ) ≤ a' + (m' : ℤ))
    (hvan : ∀ k : ℤ, a' ≤ k → k < a' + (m' : ℤ) → (k < a ∨ a + (m : ℤ) ≤ k) → F k = 0) :
    sumIntRange F a m = sumIntRange F a' m' := by
  let d1 : ℕ := (a - a').toNat
  let d2 : ℕ := (a' + (m' : ℤ) - (a + (m : ℤ))).toNat
  have hm' : m' = d1 + m + d2 := by
    have hd1_eq : (d1 : ℤ) = a - a' := Int.toNat_of_nonneg (sub_nonneg.mpr hle)
    have hd2_eq : (d2 : ℤ) = a' + (m' : ℤ) - (a + (m : ℤ)) :=
      Int.toNat_of_nonneg (sub_nonneg.mpr hhi)
    omega
  have ha : a' + (d1 : ℤ) = a := by omega
  have ham : a' + ((d1 + m : ℕ) : ℤ) = a + (m : ℤ) := by omega
  rw [hm', sumIntRange_split, sumIntRange_split, ha, ham]
  have hz1 : sumIntRange F a' d1 = 0 := by
    apply sumIntRange_eq_zero_of_vanish
    intro k hk1 hk2
    exact hvan k hk1 (by omega) (Or.inl (by omega))
  have hz2 : sumIntRange F (a + (m : ℤ)) d2 = 0 := by
    apply sumIntRange_eq_zero_of_vanish
    intro k hk1 hk2
    exact hvan k (by omega) (by omega) (Or.inr hk1)
  rw [hz1, hz2, zero_add, add_zero]

theorem sumIntRange_single {B : Type*} [AddCommMonoid B]
    (F : ℤ → B) (a : ℤ) (m : ℕ) (k₀ : ℤ)
    (hlo : a ≤ k₀) (hhi : k₀ < a + (m : ℤ))
    (hzero : ∀ k : ℤ, a ≤ k → k < a + (m : ℤ) → k ≠ k₀ → F k = 0) :
    sumIntRange F a m = F k₀ := by
  have hs : sumIntRange F k₀ 1 = sumIntRange F a m := by
    apply sumIntRange_widen F k₀ a 1 m hlo (by rw [Nat.cast_one]; exact Int.add_one_le_of_lt hhi)
    intro k hk1 hk2 hor
    exact hzero k hk1 hk2 (by omega)
  rw [← hs]
  dsimp [sumIntRange]
  rw [add_zero, zero_add]

end SumIntRange

section SkewLaurentCarrier

/-- Bounded-support `ℤ → A` sequence avoiding `Finsupp` and `[DecidableEq A]`. -/
structure BoundedSeq (A : Type*) [Zero A] where
  coeff : ℤ → A
  bound : ℕ
  vanish : ∀ n : ℤ, bound ≤ n.natAbs → coeff n = 0

instance (A : Type*) [Zero A] : Inhabited (BoundedSeq A) where
  default := ⟨fun _ => 0, 0, fun _ _ => rfl⟩

/-- Concrete constructive witness of `BoundedSeq ℤ` (zero sequence). -/
def zeroBoundedSeqInt : BoundedSeq ℤ := ⟨fun _ => 0, 0, fun _ _ => rfl⟩

/-- Extensional equivalence relation on `BoundedSeq A`. -/
def boundedSetoid (A : Type*) [Zero A] : Setoid (BoundedSeq A) where
  r f g := ∀ n : ℤ, f.coeff n = g.coeff n
  iseqv :=
    { refl := fun _ _ => rfl
      symm := fun h n => (h n).symm
      trans := fun h₁ h₂ n => (h₁ n).trans (h₂ n) }

/-- Choice-free algebraic `ℤ`-crossed product `A ⋊_σ ℤ` built over `Quotient (boundedSetoid A)`. -/
structure SkewLaurentCrossedProduct (A : Type*) [Ring A] [StarRing A]
    (_σ : AlgebraicModularFlow ℤ A) where
  toQuot : Quotient (boundedSetoid A)

instance (A : Type*) [Ring A] [StarRing A] (σ : AlgebraicModularFlow ℤ A) :
    Inhabited (SkewLaurentCrossedProduct A σ) where
  default := ⟨Quotient.mk (boundedSetoid A) default⟩

namespace SkewLaurentCrossedProduct

variable {A : Type*} [Ring A] [StarRing A]

/-- Coefficient extraction at degree `n : ℤ`. -/
def coeff {σ : AlgebraicModularFlow ℤ A}
    (x : SkewLaurentCrossedProduct A σ) (n : ℤ) : A :=
  Quotient.liftOn x.toQuot (fun f => f.coeff n) (fun _ _ h => h n)

/-- Construct an element of `SkewLaurentCrossedProduct A σ` from a `BoundedSeq A`. -/
def mkCP (σ : AlgebraicModularFlow ℤ A) (f : BoundedSeq A) :
    SkewLaurentCrossedProduct A σ :=
  ⟨Quotient.mk (boundedSetoid A) f⟩

@[simp]
theorem coeff_mkCP (σ : AlgebraicModularFlow ℤ A) (f : BoundedSeq A) (n : ℤ) :
    coeff (mkCP σ f) n = f.coeff n :=
  rfl

@[ext]
theorem ext_coeff {σ : AlgebraicModularFlow ℤ A}
    {x y : SkewLaurentCrossedProduct A σ}
    (h : ∀ n : ℤ, coeff x n = coeff y n) : x = y := by
  rcases x with ⟨qx⟩
  rcases y with ⟨qy⟩
  congr 1
  induction qx using Quotient.ind with
  | _ f =>
    induction qy using Quotient.ind with
    | _ g => exact Quotient.sound h

/-- Single-mode bounded sequence supported at degree `k : ℤ`. -/
def singleSeq (k : ℤ) (a : A) : BoundedSeq A where
  coeff n := if n = k then a else 0
  bound := k.natAbs + 1
  vanish n hn := by
    have hne : n ≠ k := by
      intro h
      subst h
      omega
    exact ite_eq_right_of_false hne a 0

/-- Single-mode element `a * u_k` in `SkewLaurentCrossedProduct A σ`. -/
def single (σ : AlgebraicModularFlow ℤ A) (k : ℤ) (a : A) :
    SkewLaurentCrossedProduct A σ :=
  mkCP σ (singleSeq k a)

@[simp]
theorem coeff_single_self (σ : AlgebraicModularFlow ℤ A) (k : ℤ) (a : A) :
    coeff (single σ k a) k = a :=
  ite_eq_left_of_true rfl a 0

@[simp]
theorem coeff_single_ne (σ : AlgebraicModularFlow ℤ A) {k n : ℤ} (a : A) (h : n ≠ k) :
    coeff (single σ k a) n = 0 :=
  ite_eq_right_of_false h a 0

theorem coeff_single (σ : AlgebraicModularFlow ℤ A) (k n : ℤ) (a : A) :
    coeff (single σ k a) n = if n = k then a else 0 :=
  rfl

/-- Bounded-sequence addition. -/
def addSeq (f g : BoundedSeq A) : BoundedSeq A where
  coeff n := f.coeff n + g.coeff n
  bound := max f.bound g.bound
  vanish n hn := by
    have hf : f.bound ≤ n.natAbs := le_trans (le_max_left _ _) hn
    have hg : g.bound ≤ n.natAbs := le_trans (le_max_right _ _) hn
    rw [f.vanish n hf, g.vanish n hg, add_zero]

/-- Bounded-sequence negation. -/
def negSeq (f : BoundedSeq A) : BoundedSeq A where
  coeff n := -f.coeff n
  bound := f.bound
  vanish n hn := by rw [f.vanish n hn, neg_zero]

/-- Bounded-sequence subtraction. -/
def subSeq (f g : BoundedSeq A) : BoundedSeq A where
  coeff n := f.coeff n - g.coeff n
  bound := max f.bound g.bound
  vanish n hn := by
    have hf : f.bound ≤ n.natAbs := le_trans (le_max_left _ _) hn
    have hg : g.bound ≤ n.natAbs := le_trans (le_max_right _ _) hn
    rw [f.vanish n hf, g.vanish n hg, sub_zero]

/-- Twisted convolution product of bounded sequences relative to `σ`. -/
def mulSeq (σ : AlgebraicModularFlow ℤ A) (f g : BoundedSeq A) : BoundedSeq A where
  coeff n := sumIntRange (fun k => f.coeff k * σ k (g.coeff (n - k)))
    (-(f.bound : ℤ)) (2 * f.bound)
  bound := f.bound + g.bound
  vanish n hn := by
    apply sumIntRange_eq_zero_of_vanish
    intro k hk1 hk2
    cases lt_or_ge k.natAbs f.bound with
    | inl hk =>
      have hnk : g.bound ≤ (n - k).natAbs := by omega
      rw [g.vanish (n - k) hnk, map_zero, mul_zero]
    | inr hk =>
      rw [f.vanish k hk, zero_mul]

/-- Involution on bounded sequences relative to `σ`. -/
def starSeq (σ : AlgebraicModularFlow ℤ A) (f : BoundedSeq A) : BoundedSeq A where
  coeff n := σ n (star (f.coeff (-n)))
  bound := f.bound
  vanish n hn := by
    have hn' : f.bound ≤ (-n).natAbs := by omega
    rw [f.vanish (-n) hn', star_zero, map_zero]

private theorem mulSeq_coeff_widen (σ : AlgebraicModularFlow ℤ A)
    (f g : BoundedSeq A) (n : ℤ) (M : ℕ) (hM : f.bound ≤ M) :
    (mulSeq σ f g).coeff n =
      sumIntRange (fun k => f.coeff k * σ k (g.coeff (n - k))) (-(M : ℤ)) (2 * M) := by
  dsimp [mulSeq]
  apply sumIntRange_widen _ (-(f.bound : ℤ)) (-(M : ℤ)) (2 * f.bound) (2 * M)
    (Int.neg_le_neg (Int.ofNat_le.mpr hM))
    (by
      have hMz : (f.bound : ℤ) ≤ (M : ℤ) := Int.ofNat_le.mpr hM
      omega)
  intro k hk1 hk2 hor
  have hkb : f.bound ≤ k.natAbs := by omega
  rw [f.vanish k hkb, zero_mul]

private theorem mulSeq_well_defined (σ : AlgebraicModularFlow ℤ A)
    {f₁ f₂ g₁ g₂ : BoundedSeq A}
    (hf : boundedSetoid A f₁ f₂) (hg : boundedSetoid A g₁ g₂) :
    boundedSetoid A (mulSeq σ f₁ g₁) (mulSeq σ f₂ g₂) := by
  intro n
  let M := max f₁.bound f₂.bound
  rw [mulSeq_coeff_widen σ f₁ g₁ n M (le_max_left _ _),
    mulSeq_coeff_widen σ f₂ g₂ n M (le_max_right _ _)]
  apply sumIntRange_congr
  intro k _ _
  rw [hf k, hg (n - k)]

instance (σ : AlgebraicModularFlow ℤ A) : Zero (SkewLaurentCrossedProduct A σ) :=
  ⟨mkCP σ ⟨fun _ => 0, 0, fun _ _ => rfl⟩⟩

instance (σ : AlgebraicModularFlow ℤ A) : One (SkewLaurentCrossedProduct A σ) :=
  ⟨single σ 0 1⟩

instance (σ : AlgebraicModularFlow ℤ A) : Add (SkewLaurentCrossedProduct A σ) where
  add x y :=
    ⟨Quotient.liftOn₂ x.toQuot y.toQuot
      (fun f g => Quotient.mk (boundedSetoid A) (addSeq f g))
      (fun _ _ _ _ hf hg => Quotient.sound (fun n => by
        dsimp [addSeq]; rw [hf n, hg n]))⟩

instance (σ : AlgebraicModularFlow ℤ A) : Neg (SkewLaurentCrossedProduct A σ) where
  neg x :=
    ⟨Quotient.liftOn x.toQuot
      (fun f => Quotient.mk (boundedSetoid A) (negSeq f))
      (fun _ _ hf => Quotient.sound (fun n => by
        dsimp [negSeq]; rw [hf n]))⟩

instance (σ : AlgebraicModularFlow ℤ A) : Sub (SkewLaurentCrossedProduct A σ) where
  sub x y :=
    ⟨Quotient.liftOn₂ x.toQuot y.toQuot
      (fun f g => Quotient.mk (boundedSetoid A) (subSeq f g))
      (fun _ _ _ _ hf hg => Quotient.sound (fun n => by
        dsimp [subSeq]; rw [hf n, hg n]))⟩

instance (σ : AlgebraicModularFlow ℤ A) : Mul (SkewLaurentCrossedProduct A σ) where
  mul x y :=
    ⟨Quotient.liftOn₂ x.toQuot y.toQuot
      (fun f g => Quotient.mk (boundedSetoid A) (mulSeq σ f g))
      (fun _ _ _ _ hf hg => Quotient.sound (mulSeq_well_defined σ hf hg))⟩

instance (σ : AlgebraicModularFlow ℤ A) : Star (SkewLaurentCrossedProduct A σ) where
  star x :=
    ⟨Quotient.liftOn x.toQuot
      (fun f => Quotient.mk (boundedSetoid A) (starSeq σ f))
      (fun _ _ hf => Quotient.sound (fun n => by
        dsimp [starSeq]; rw [hf (-n)]))⟩

@[simp]
theorem coeff_zero (σ : AlgebraicModularFlow ℤ A) (n : ℤ) :
    coeff (0 : SkewLaurentCrossedProduct A σ) n = 0 :=
  rfl

@[simp]
theorem coeff_one (σ : AlgebraicModularFlow ℤ A) (n : ℤ) :
    coeff (1 : SkewLaurentCrossedProduct A σ) n = if n = 0 then 1 else 0 :=
  rfl

theorem coeff_add {σ : AlgebraicModularFlow ℤ A}
    (x y : SkewLaurentCrossedProduct A σ) (n : ℤ) :
    coeff (x + y) n = coeff x n + coeff y n := by
  rcases x with ⟨qx⟩
  rcases y with ⟨qy⟩
  induction qx using Quotient.ind with
  | _ f =>
    induction qy using Quotient.ind with
    | _ g => rfl

theorem coeff_neg {σ : AlgebraicModularFlow ℤ A}
    (x : SkewLaurentCrossedProduct A σ) (n : ℤ) :
    coeff (-x) n = -coeff x n := by
  rcases x with ⟨qx⟩
  induction qx using Quotient.ind with
  | _ f => rfl

theorem coeff_sub {σ : AlgebraicModularFlow ℤ A}
    (x y : SkewLaurentCrossedProduct A σ) (n : ℤ) :
    coeff (x - y) n = coeff x n - coeff y n := by
  rcases x with ⟨qx⟩
  rcases y with ⟨qy⟩
  induction qx using Quotient.ind with
  | _ f =>
    induction qy using Quotient.ind with
    | _ g => rfl

theorem coeff_star {σ : AlgebraicModularFlow ℤ A}
    (x : SkewLaurentCrossedProduct A σ) (n : ℤ) :
    coeff (star x) n = σ n (star (coeff x (-n))) := by
  rcases x with ⟨qx⟩
  induction qx using Quotient.ind with
  | _ f => rfl

theorem coeff_mul_rep {σ : AlgebraicModularFlow ℤ A}
    (f g : BoundedSeq A) (n : ℤ) :
    coeff (mkCP σ f * mkCP σ g) n =
      sumIntRange (fun k => f.coeff k * σ k (g.coeff (n - k)))
        (-(f.bound : ℤ)) (2 * f.bound) :=
  rfl

theorem coeff_mul_widen {σ : AlgebraicModularFlow ℤ A}
    (f g : BoundedSeq A) (n : ℤ) (M : ℕ) (hM : f.bound ≤ M) :
    coeff (mkCP σ f * mkCP σ g) n =
      sumIntRange (fun k => f.coeff k * σ k (g.coeff (n - k)))
        (-(M : ℤ)) (2 * M) :=
  mulSeq_coeff_widen σ f g n M hM

private theorem cp_mul_assoc (σ : AlgebraicModularFlow ℤ A)
    (x y z : SkewLaurentCrossedProduct A σ) :
    (x * y) * z = x * (y * z) := by
  rcases x with ⟨qx⟩
  rcases y with ⟨qy⟩
  rcases z with ⟨qz⟩
  induction qx using Quotient.ind with
  | _ fx =>
    induction qy using Quotient.ind with
    | _ fy =>
      induction qz using Quotient.ind with
      | _ fz =>
        ext n
        change coeff ((mkCP σ fx * mkCP σ fy) * mkCP σ fz) n =
          coeff (mkCP σ fx * (mkCP σ fy * mkCP σ fz)) n
        have hL : coeff ((mkCP σ fx * mkCP σ fy) * mkCP σ fz) n =
            sumIntRange (fun j => sumIntRange (fun k =>
              fx.coeff j * σ j (fy.coeff (k - j)) * σ k (fz.coeff (n - k)))
              (-((fx.bound : ℤ) + (fy.bound : ℤ))) (2 * (fx.bound + fy.bound)))
              (-(fx.bound : ℤ)) (2 * fx.bound) := by
          change (mulSeq σ (mulSeq σ fx fy) fz).coeff n = _
          dsimp [mulSeq]
          have h1 : sumIntRange (fun k =>
              sumIntRange (fun j => fx.coeff j * σ j (fy.coeff (k - j)))
                (-(fx.bound : ℤ)) (2 * fx.bound) * σ k (fz.coeff (n - k)))
              (-(↑(fx.bound + fy.bound) : ℤ)) (2 * (fx.bound + fy.bound)) =
            sumIntRange (fun k =>
              sumIntRange (fun j => fx.coeff j * σ j (fy.coeff (k - j)) *
                σ k (fz.coeff (n - k)))
                (-(fx.bound : ℤ)) (2 * fx.bound))
              (-(↑(fx.bound + fy.bound) : ℤ)) (2 * (fx.bound + fy.bound)) := by
            apply sumIntRange_congr
            intro k _ _
            exact sumIntRange_mul _ _ _ _
          rw [Nat.cast_add] at h1
          rw [h1, sumIntRange_comm]
        have hR : coeff (mkCP σ fx * (mkCP σ fy * mkCP σ fz)) n =
            sumIntRange (fun j => sumIntRange (fun k =>
              fx.coeff j * σ j (fy.coeff (k - j)) * σ k (fz.coeff (n - k)))
              (-((fx.bound : ℤ) + (fy.bound : ℤ))) (2 * (fx.bound + fy.bound)))
              (-(fx.bound : ℤ)) (2 * fx.bound) := by
          change (mulSeq σ fx (mulSeq σ fy fz)).coeff n = _
          dsimp [mulSeq]
          apply sumIntRange_congr
          intro j hj1 hj2
          have hσ : (σ j).toAddMonoidHom
              (sumIntRange (fun l => fy.coeff l * σ l (fz.coeff (n - j - l)))
                (-(fy.bound : ℤ)) (2 * fy.bound)) =
              sumIntRange (fun l => σ j (fy.coeff l * σ l (fz.coeff (n - j - l))))
                (-(fy.bound : ℤ)) (2 * fy.bound) :=
            map_sumIntRange (σ j).toAddMonoidHom _ _ _
          change fx.coeff j * (σ j).toAddMonoidHom _ = _
          rw [hσ, mul_sumIntRange]
          have hterm : sumIntRange (fun l =>
              fx.coeff j * σ j (fy.coeff l * σ l (fz.coeff (n - j - l))))
              (-(fy.bound : ℤ)) (2 * fy.bound) =
            sumIntRange (fun l =>
              fx.coeff j * σ j (fy.coeff l) * σ (j + l) (fz.coeff (n - (j + l))))
              (-(fy.bound : ℤ)) (2 * fy.bound) := by
            apply sumIntRange_congr
            intro l _ _
            rw [map_mul (σ j), σ.act_add j l, mul_assoc]
            have hsub : n - j - l = n - (j + l) := by omega
            rw [hsub]
          rw [hterm]
          have hshift :
              sumIntRange (fun l =>
                fx.coeff j * σ j (fy.coeff ((l + j) - j)) * σ (l + j) (fz.coeff (n - (l + j))))
                (-(fy.bound : ℤ)) (2 * fy.bound) =
              sumIntRange (fun k =>
                fx.coeff j * σ j (fy.coeff (k - j)) * σ k (fz.coeff (n - k)))
                (-(fy.bound : ℤ) + j) (2 * fy.bound) :=
            sumIntRange_shift (fun k =>
              fx.coeff j * σ j (fy.coeff (k - j)) * σ k (fz.coeff (n - k)))
              (-(fy.bound : ℤ)) j (2 * fy.bound)
          have hcongr :
              sumIntRange (fun l =>
                fx.coeff j * σ j (fy.coeff l) * σ (j + l) (fz.coeff (n - (j + l))))
                (-(fy.bound : ℤ)) (2 * fy.bound) =
              sumIntRange (fun l =>
                fx.coeff j * σ j (fy.coeff ((l + j) - j)) * σ (l + j) (fz.coeff (n - (l + j))))
                (-(fy.bound : ℤ)) (2 * fy.bound) := by
            apply sumIntRange_congr
            intro l _ _
            have hid : l + j - j = l := by omega
            have hcomm : j + l = l + j := by omega
            rw [hid, hcomm]
          rw [hcongr, hshift]
          apply sumIntRange_widen _ (-(fy.bound : ℤ) + j)
            (-((fx.bound : ℤ) + (fy.bound : ℤ))) (2 * fy.bound) (2 * (fx.bound + fy.bound))
            (by omega) (by omega)
          intro k _ _ hor
          have hkj : fy.bound ≤ (k - j).natAbs := by omega
          rw [fy.vanish (k - j) hkj, map_zero, mul_zero, zero_mul]
        rw [hL, hR]

instance instRing (σ : AlgebraicModularFlow ℤ A) : Ring (SkewLaurentCrossedProduct A σ) where
  add := (· + ·)
  add_assoc x y z := by ext n; simp only [coeff_add, add_assoc]
  zero := 0
  zero_add x := by ext n; simp only [coeff_add, coeff_zero, zero_add]
  add_zero x := by ext n; simp only [coeff_add, coeff_zero, add_zero]
  nsmul := nsmulRec
  neg := Neg.neg
  zsmul := zsmulRec
  sub := (· - ·)
  sub_eq_add_neg x y := by ext n; simp only [coeff_sub, coeff_add, coeff_neg, sub_eq_add_neg]
  neg_add_cancel x := by ext n; simp only [coeff_add, coeff_neg, coeff_zero, neg_add_cancel]
  add_comm x y := by ext n; simp only [coeff_add, add_comm]
  mul := (· * ·)
  left_distrib x y z := by
    rcases x with ⟨qx⟩
    rcases y with ⟨qy⟩
    rcases z with ⟨qz⟩
    induction qx using Quotient.ind with
    | _ fx =>
      induction qy using Quotient.ind with
      | _ fy =>
        induction qz using Quotient.ind with
        | _ fz =>
          ext n
          have hL : coeff (mkCP σ fx * (mkCP σ fy + mkCP σ fz)) n =
              sumIntRange (fun k => fx.coeff k * σ k (fy.coeff (n - k) + fz.coeff (n - k)))
                (-(fx.bound : ℤ)) (2 * fx.bound) := rfl
          have hR1 : coeff (mkCP σ fx * mkCP σ fy) n =
              sumIntRange (fun k => fx.coeff k * σ k (fy.coeff (n - k)))
                (-(fx.bound : ℤ)) (2 * fx.bound) := rfl
          have hR2 : coeff (mkCP σ fx * mkCP σ fz) n =
              sumIntRange (fun k => fx.coeff k * σ k (fz.coeff (n - k)))
                (-(fx.bound : ℤ)) (2 * fx.bound) := rfl
          change coeff (mkCP σ fx * (mkCP σ fy + mkCP σ fz)) n =
            coeff (mkCP σ fx * mkCP σ fy) n + coeff (mkCP σ fx * mkCP σ fz) n
          rw [hL, hR1, hR2, ← sumIntRange_add]
          apply sumIntRange_congr
          intro k _ _
          rw [map_add (σ k), mul_add]
  right_distrib x y z := by
    rcases x with ⟨qx⟩
    rcases y with ⟨qy⟩
    rcases z with ⟨qz⟩
    induction qx using Quotient.ind with
    | _ fx =>
      induction qy using Quotient.ind with
      | _ fy =>
        induction qz using Quotient.ind with
        | _ fz =>
          ext n
          let M := max fx.bound fy.bound
          have hL : coeff ((mkCP σ fx + mkCP σ fy) * mkCP σ fz) n =
              sumIntRange (fun k => (fx.coeff k + fy.coeff k) * σ k (fz.coeff (n - k)))
                (-(M : ℤ)) (2 * M) := rfl
          change coeff ((mkCP σ fx + mkCP σ fy) * mkCP σ fz) n =
            coeff (mkCP σ fx * mkCP σ fz) n + coeff (mkCP σ fy * mkCP σ fz) n
          rw [hL, coeff_mul_widen fx fz n M (le_max_left _ _),
            coeff_mul_widen fy fz n M (le_max_right _ _), ← sumIntRange_add]
          apply sumIntRange_congr
          intro k _ _
          rw [add_mul]
  zero_mul x := by
    rcases x with ⟨qx⟩
    induction qx using Quotient.ind with
    | _ fx =>
      ext n
      change (mulSeq σ ⟨fun _ => 0, 0, fun _ _ => rfl⟩ fx).coeff n = 0
      rfl
  mul_zero x := by
    rcases x with ⟨qx⟩
    induction qx using Quotient.ind with
    | _ fx =>
      ext n
      change (mulSeq σ fx ⟨fun _ => 0, 0, fun _ _ => rfl⟩).coeff n = 0
      dsimp [mulSeq]
      exact sumIntRange_eq_zero_of_vanish _ _ _ (fun k _ _ => by rw [map_zero, mul_zero])
  mul_assoc := cp_mul_assoc σ
  one := 1
  one_mul x := by
    rcases x with ⟨qx⟩
    induction qx using Quotient.ind with
    | _ fx =>
      ext n
      change (mulSeq σ (singleSeq 0 1) fx).coeff n = fx.coeff n
      dsimp [mulSeq]
      change sumIntRange (fun k => (if k = 0 then (1 : A) else 0) * σ k (fx.coeff (n - k)))
        (-(1 : ℤ)) 2 = fx.coeff n
      rw [sumIntRange_single _ (-(1 : ℤ)) 2 0 (by omega) (by omega)
        (fun k _ _ hk => by rw [ite_eq_right_of_false hk, zero_mul])]
      rw [ite_eq_left_of_true rfl, one_mul, sub_zero, σ.act_zero]
  mul_one x := by
    rcases x with ⟨qx⟩
    induction qx using Quotient.ind with
    | _ fx =>
      ext n
      change (mulSeq σ fx (singleSeq 0 1)).coeff n = fx.coeff n
      dsimp [mulSeq]
      change sumIntRange (fun k => fx.coeff k * σ k (if n - k = 0 then (1 : A) else 0))
        (-(fx.bound : ℤ)) (2 * fx.bound) = fx.coeff n
      cases lt_or_ge n.natAbs fx.bound with
      | inl hn =>
        rw [sumIntRange_single _ (-(fx.bound : ℤ)) (2 * fx.bound) n (by omega) (by omega)]
        · rw [sub_self, ite_eq_left_of_true rfl, map_one, mul_one]
        · intro k _ _ hkne
          have hnz : n - k ≠ 0 := by omega
          rw [ite_eq_right_of_false hnz, map_zero, mul_zero]
      | inr hn =>
        rw [fx.vanish n hn]
        apply sumIntRange_eq_zero_of_vanish
        intro k _ _
        by_cases hkn : k = n
        · subst hkn
          rw [fx.vanish k hn, zero_mul]
        · have hnz : n - k ≠ 0 := by omega
          rw [ite_eq_right_of_false hnz, map_zero, mul_zero]
  natCast n := single σ 0 (n : A)
  natCast_zero := by
    ext k
    change coeff (single σ 0 ((0 : ℕ) : A)) k = coeff (0 : SkewLaurentCrossedProduct A σ) k
    rw [Nat.cast_zero, coeff_single, coeff_zero]
    by_cases hk : k = 0
    · rw [ite_eq_left_of_true hk]
    · rw [ite_eq_right_of_false hk]
  natCast_succ n := by
    ext k
    rw [coeff_add, coeff_single, coeff_single, coeff_one, Nat.cast_succ]
    by_cases hk : k = 0
    · rw [ite_eq_left_of_true hk, ite_eq_left_of_true hk, ite_eq_left_of_true hk]
    · rw [ite_eq_right_of_false hk, ite_eq_right_of_false hk, ite_eq_right_of_false hk, add_zero]
  intCast z := single σ 0 (z : A)
  intCast_ofNat n := by
    ext k
    change coeff (single σ 0 ((Int.ofNat n : ℤ) : A)) k =
      coeff (single σ 0 (n : A)) k
    simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
  intCast_negSucc n := by
    ext k
    change coeff (single σ 0 ((Int.negSucc n : ℤ) : A)) k =
      coeff (-(single σ 0 ((n + 1 : ℕ) : A))) k
    rw [coeff_neg, coeff_single, coeff_single, Int.cast_negSucc]
    by_cases hk : k = 0
    · rw [ite_eq_left_of_true hk, ite_eq_left_of_true hk]
    · rw [ite_eq_right_of_false hk, ite_eq_right_of_false hk, neg_zero]

instance instStarRing (σ : AlgebraicModularFlow ℤ A) :
    StarRing (SkewLaurentCrossedProduct A σ) where
  star_involutive x := by
    ext n
    rw [coeff_star, coeff_star, neg_neg, map_star (σ (-n)), star_star, act_neg_right]
  star_mul x y := by
    rcases x with ⟨qx⟩
    rcases y with ⟨qy⟩
    induction qx using Quotient.ind with
    | _ fx =>
      induction qy using Quotient.ind with
      | _ fy =>
        ext n
        change σ n (star (coeff (mkCP σ fx * mkCP σ fy) (-n))) =
          coeff (star (mkCP σ fy) * star (mkCP σ fx)) n
        let M := fx.bound + fy.bound + n.natAbs
        have hL1 : coeff (mkCP σ fx * mkCP σ fy) (-n) =
            sumIntRange (fun k => fx.coeff k * σ k (fy.coeff (-n - k))) (-(M : ℤ)) (2 * M) :=
          coeff_mul_widen fx fy (-n) M (by omega)
        have hL : σ n (star (coeff (mkCP σ fx * mkCP σ fy) (-n))) =
            sumIntRange (fun k =>
              σ (n + k) (star (fy.coeff (-n - k))) * σ n (star (fx.coeff k)))
              (-(M : ℤ)) (2 * M) := by
          rw [hL1]
          let φ : A →+ A :=
            { toFun := fun a => σ n (star a)
              map_zero' := by rw [star_zero, map_zero]
              map_add' := fun a b => by rw [star_add, map_add] }
          change φ (sumIntRange _ _ _) = _
          rw [map_sumIntRange]
          apply sumIntRange_congr
          intro k _ _
          change σ n (star (fx.coeff k * σ k (fy.coeff (-n - k)))) = _
          rw [star_mul, ← map_star (σ k), map_mul (σ n), ← σ.act_add n k]
        have hR1 : coeff (star (mkCP σ fy) * star (mkCP σ fx)) n =
            sumIntRange (fun j =>
              (starSeq σ fy).coeff j * σ j ((starSeq σ fx).coeff (n - j)))
              (-(M : ℤ)) (2 * M) :=
          coeff_mul_widen (starSeq σ fy) (starSeq σ fx) n M (by
            dsimp [starSeq]; omega)
        have hR : coeff (star (mkCP σ fy) * star (mkCP σ fx)) n =
            sumIntRange (fun j =>
              σ j (star (fy.coeff (-j))) * σ n (star (fx.coeff (j - n))))
              (-(M : ℤ)) (2 * M) := by
          rw [hR1]
          apply sumIntRange_congr
          intro j _ _
          dsimp [starSeq]
          rw [← σ.act_add j (n - j)]
          have hjn : j + (n - j) = n := by omega
          have hnj : -(n - j) = j - n := by omega
          rw [hjn, hnj]
        rw [hL, hR]
        have hshift :
            sumIntRange (fun k =>
              σ (n + k) (star (fy.coeff (-n - k))) * σ n (star (fx.coeff k)))
              (-(M : ℤ)) (2 * M) =
            sumIntRange (fun j =>
              σ j (star (fy.coeff (-j))) * σ n (star (fx.coeff (j - n))))
              (-(M : ℤ) + n) (2 * M) := by
          have hc :
              sumIntRange (fun k =>
                σ (n + k) (star (fy.coeff (-n - k))) * σ n (star (fx.coeff k)))
                (-(M : ℤ)) (2 * M) =
              sumIntRange (fun k =>
                σ (k + n) (star (fy.coeff (-(k + n)))) * σ n (star (fx.coeff ((k + n) - n))))
                (-(M : ℤ)) (2 * M) := by
            apply sumIntRange_congr
            intro k _ _
            have h1 : n + k = k + n := by omega
            have h2 : -n - k = -(k + n) := by omega
            have h3 : (k + n) - n = k := by omega
            rw [h1, h2, h3]
          rw [hc]
          exact sumIntRange_shift (fun j =>
            σ j (star (fy.coeff (-j))) * σ n (star (fx.coeff (j - n))))
            (-(M : ℤ)) n (2 * M)
        rw [hshift]
        let M' := fx.bound + fy.bound + 2 * n.natAbs + 1
        have hLw :
            sumIntRange (fun j =>
              σ j (star (fy.coeff (-j))) * σ n (star (fx.coeff (j - n))))
              (-(M : ℤ) + n) (2 * M) =
            sumIntRange (fun j =>
              σ j (star (fy.coeff (-j))) * σ n (star (fx.coeff (j - n))))
              (-(M' : ℤ)) (2 * M') := by
          apply sumIntRange_widen _ (-(M : ℤ) + n) (-(M' : ℤ)) (2 * M) (2 * M')
            (by omega) (by omega)
          intro j _ _ hor
          have hjb : fx.bound ≤ (j - n).natAbs := by omega
          rw [fx.vanish (j - n) hjb, star_zero, map_zero, mul_zero]
        have hRw :
            sumIntRange (fun j =>
              σ j (star (fy.coeff (-j))) * σ n (star (fx.coeff (j - n))))
              (-(M : ℤ)) (2 * M) =
            sumIntRange (fun j =>
              σ j (star (fy.coeff (-j))) * σ n (star (fx.coeff (j - n))))
              (-(M' : ℤ)) (2 * M') := by
          apply sumIntRange_widen _ (-(M : ℤ)) (-(M' : ℤ)) (2 * M) (2 * M')
            (by omega) (by omega)
          intro j _ _ hor
          have hjb : fy.bound ≤ (-j).natAbs := by omega
          rw [fy.vanish (-j) hjb, star_zero, map_zero, zero_mul]
        rw [hLw, hRw]
  star_add x y := by
    ext n
    rw [coeff_star, coeff_add, coeff_add, coeff_star, coeff_star, star_add, map_add]

theorem single_mul_single (σ : AlgebraicModularFlow ℤ A) (m n : ℤ) (a b : A) :
    single σ m a * single σ n b = single σ (m + n) (a * σ m b) := by
  ext k
  change (mulSeq σ (singleSeq m a) (singleSeq n b)).coeff k =
    (singleSeq (m + n) (a * σ m b)).coeff k
  dsimp [mulSeq]
  by_cases hkm : k = m + n
  · subst hkm
    change sumIntRange (fun j => (if j = m then a else 0) *
        σ j (if (m + n) - j = n then b else 0))
      (-((m.natAbs + 1 : ℕ) : ℤ)) (2 * (m.natAbs + 1)) =
      if m + n = m + n then a * σ m b else 0
    rw [sumIntRange_single _ (-((m.natAbs + 1 : ℕ) : ℤ)) (2 * (m.natAbs + 1)) m
      (by omega) (by omega)]
    · rw [ite_eq_left_of_true rfl, ite_eq_left_of_true rfl]
      have hsub : (m + n) - m = n := by omega
      rw [hsub, ite_eq_left_of_true rfl]
    · intro j _ _ hjm
      rw [ite_eq_right_of_false hjm, zero_mul]
  · change sumIntRange (fun j => (if j = m then a else 0) *
        σ j (if k - j = n then b else 0))
      (-((m.natAbs + 1 : ℕ) : ℤ)) (2 * (m.natAbs + 1)) =
      if k = m + n then a * σ m b else 0
    rw [ite_eq_right_of_false hkm]
    apply sumIntRange_eq_zero_of_vanish
    intro j _ _
    by_cases hjm : j = m
    · subst hjm
      have hnz : k - j ≠ n := by omega
      rw [ite_eq_right_of_false hnz, map_zero, mul_zero]
    · rw [ite_eq_right_of_false hjm, zero_mul]

/-- Canonical `*-ring` embedding `A →⋆ₙ+* SkewLaurentCrossedProduct A σ` at degree `0`. -/
def embedAlg (σ : AlgebraicModularFlow ℤ A) : A →⋆ₙ+* SkewLaurentCrossedProduct A σ where
  toFun a := single σ 0 a
  map_mul' a b := by
    rw [single_mul_single, add_zero, σ.act_zero]
  map_zero' := by
    ext n
    rw [coeff_single, coeff_zero]
    by_cases hn : n = 0
    · rw [ite_eq_left_of_true hn]
    · rw [ite_eq_right_of_false hn]
  map_add' a b := by
    ext n
    rw [coeff_add, coeff_single, coeff_single, coeff_single]
    by_cases hn : n = 0
    · rw [ite_eq_left_of_true hn, ite_eq_left_of_true hn, ite_eq_left_of_true hn]
    · rw [ite_eq_right_of_false hn, ite_eq_right_of_false hn, ite_eq_right_of_false hn, add_zero]
  map_star' a := by
    ext n
    rw [coeff_star, coeff_single, coeff_single]
    by_cases hn : n = 0
    · subst hn
      rw [neg_zero, ite_eq_left_of_true rfl, ite_eq_left_of_true rfl, σ.act_zero]
    · have hnn : -n ≠ 0 := by omega
      rw [ite_eq_right_of_false hn, ite_eq_right_of_false hnn, star_zero, map_zero]

theorem embedAlg_one (σ : AlgebraicModularFlow ℤ A) : embedAlg σ 1 = 1 :=
  rfl

/-- Unital `RingHom` view of `embedAlg : A →+* SkewLaurentCrossedProduct A σ`. -/
def embedAlgRingHom (σ : AlgebraicModularFlow ℤ A) : A →+* SkewLaurentCrossedProduct A σ where
  toFun a := embedAlg σ a
  map_one' := embedAlg_one σ
  map_mul' a b := (embedAlg σ).map_mul' a b
  map_zero' := (embedAlg σ).map_zero'
  map_add' a b := (embedAlg σ).map_add' a b

@[simp]
theorem coeff_embedAlg (σ : AlgebraicModularFlow ℤ A) (a : A) (n : ℤ) :
    coeff (embedAlg σ a) n = if n = 0 then a else 0 :=
  rfl

theorem embedAlg_injective (σ : AlgebraicModularFlow ℤ A) :
    Function.Injective (embedAlg σ) := by
  intro a b h
  have h0 := congrArg (fun x => coeff x 0) h
  simpa [coeff_embedAlg] using h0

/-- Implementing shift unitary `u_n` at degree `n : ℤ`. -/
def embedUnitary (σ : AlgebraicModularFlow ℤ A) (n : ℤ) :
    SkewLaurentCrossedProduct A σ :=
  single σ n 1

@[simp]
theorem coeff_embedUnitary (σ : AlgebraicModularFlow ℤ A) (n k : ℤ) :
    coeff (embedUnitary σ n) k = if k = n then 1 else 0 :=
  rfl

theorem embedUnitary_zero (σ : AlgebraicModularFlow ℤ A) :
    embedUnitary σ 0 = 1 :=
  rfl

theorem embedUnitary_add (σ : AlgebraicModularFlow ℤ A) (m n : ℤ) :
    embedUnitary σ (m + n) = embedUnitary σ m * embedUnitary σ n := by
  dsimp [embedUnitary]
  rw [single_mul_single, map_one, mul_one]

theorem embedUnitary_star (σ : AlgebraicModularFlow ℤ A) (n : ℤ) :
    star (embedUnitary σ n) = embedUnitary σ (-n) := by
  ext k
  rw [coeff_star, coeff_embedUnitary, coeff_embedUnitary]
  by_cases hk : k = -n
  · subst hk
    rw [neg_neg, ite_eq_left_of_true rfl, ite_eq_left_of_true rfl, star_one, map_one]
  · have hnk : -k ≠ n := by omega
    rw [ite_eq_right_of_false hk, ite_eq_right_of_false hnk, star_zero, map_zero]

theorem embedUnitary_unitary (σ : AlgebraicModularFlow ℤ A) (n : ℤ) :
    embedUnitary σ n * star (embedUnitary σ n) = 1 ∧
      star (embedUnitary σ n) * embedUnitary σ n = 1 := by
  rw [embedUnitary_star, ← embedUnitary_add, ← embedUnitary_add, add_neg_cancel,
    neg_add_cancel, embedUnitary_zero]
  exact ⟨rfl, rfl⟩

/-- Fundamental covariance relation in the crossed product: `u_n * embedAlg a = embedAlg (σ n a) * u_n`. -/
theorem covariance (σ : AlgebraicModularFlow ℤ A) (n : ℤ) (a : A) :
    embedUnitary σ n * embedAlg σ a = embedAlg σ (σ n a) * embedUnitary σ n := by
  change single σ n 1 * single σ 0 a = single σ 0 (σ n a) * single σ n 1
  rw [single_mul_single, single_mul_single, add_zero, zero_add, one_mul, map_one, mul_one]

/-- Canonical conditional expectation `E : SkewLaurentCrossedProduct A σ →+ A` extracting degree `0`. -/
def conditionalExpectation (σ : AlgebraicModularFlow ℤ A) :
    SkewLaurentCrossedProduct A σ →+ A where
  toFun x := coeff x 0
  map_zero' := coeff_zero σ 0
  map_add' x y := coeff_add x y 0

@[simp]
theorem conditionalExpectation_apply (σ : AlgebraicModularFlow ℤ A)
    (x : SkewLaurentCrossedProduct A σ) :
    conditionalExpectation σ x = coeff x 0 :=
  rfl

theorem conditionalExpectation_embedAlg (σ : AlgebraicModularFlow ℤ A) (a : A) :
    conditionalExpectation σ (embedAlg σ a) = a := by
  change (if (0 : ℤ) = 0 then a else 0) = a
  exact ite_eq_left_of_true rfl a 0

theorem conditionalExpectation_bimodule (σ : AlgebraicModularFlow ℤ A)
    (a b : A) (x : SkewLaurentCrossedProduct A σ) :
    conditionalExpectation σ (embedAlg σ a * x * embedAlg σ b) =
      a * conditionalExpectation σ x * b := by
  rcases x with ⟨qx⟩
  induction qx using Quotient.ind with
  | _ fx =>
    change coeff ((single σ 0 a * mkCP σ fx) * single σ 0 b) 0 = a * fx.coeff 0 * b
    have hL : ∀ k : ℤ, coeff (single σ 0 a * mkCP σ fx) k = a * fx.coeff k := by
      intro k
      change (mulSeq σ (singleSeq 0 a) fx).coeff k = a * fx.coeff k
      dsimp [mulSeq]
      change sumIntRange (fun j => (if j = 0 then a else 0) * σ j (fx.coeff (k - j)))
        (-(1 : ℤ)) 2 = a * fx.coeff k
      rw [sumIntRange_single _ (-(1 : ℤ)) 2 0 (by omega) (by omega)
        (fun j _ _ hj => by rw [ite_eq_right_of_false hj, zero_mul])]
      rw [ite_eq_left_of_true rfl, sub_zero, σ.act_zero]
    change (mulSeq σ (mulSeq σ (singleSeq 0 a) fx) (singleSeq 0 b)).coeff 0 = a * fx.coeff 0 * b
    dsimp [mulSeq]
    change sumIntRange (fun j => (mulSeq σ (singleSeq 0 a) fx).coeff j *
        σ j (if 0 - j = 0 then b else 0))
      (-((1 + fx.bound : ℕ) : ℤ)) (2 * (1 + fx.bound)) = a * fx.coeff 0 * b
    rw [sumIntRange_single _ (-((1 + fx.bound : ℕ) : ℤ)) (2 * (1 + fx.bound)) 0
      (by omega) (by omega)]
    · rw [sub_zero, ite_eq_left_of_true rfl, σ.act_zero]
      have h0 := hL 0
      change (mulSeq σ (singleSeq 0 a) fx).coeff 0 = a * fx.coeff 0 at h0
      rw [h0]
    · intro j _ _ hj
      have hnj : 0 - j ≠ 0 := by omega
      rw [ite_eq_right_of_false hnj, map_zero, mul_zero]

theorem conditionalExpectation_unitary_conj (σ : AlgebraicModularFlow ℤ A)
    (n : ℤ) (x : SkewLaurentCrossedProduct A σ) :
    conditionalExpectation σ (embedUnitary σ n * x * embedUnitary σ (-n)) =
      σ n (conditionalExpectation σ x) := by
  rcases x with ⟨qx⟩
  induction qx using Quotient.ind with
  | _ fx =>
    change coeff ((single σ n 1 * mkCP σ fx) * single σ (-n) 1) 0 = σ n (fx.coeff 0)
    have hL : ∀ k : ℤ, coeff (single σ n 1 * mkCP σ fx) k = σ n (fx.coeff (k - n)) := by
      intro k
      change (mulSeq σ (singleSeq n 1) fx).coeff k = σ n (fx.coeff (k - n))
      dsimp [mulSeq]
      change sumIntRange (fun j => (if j = n then (1 : A) else 0) * σ j (fx.coeff (k - j)))
        (-((n.natAbs + 1 : ℕ) : ℤ)) (2 * (n.natAbs + 1)) = σ n (fx.coeff (k - n))
      rw [sumIntRange_single _ (-((n.natAbs + 1 : ℕ) : ℤ)) (2 * (n.natAbs + 1)) n
        (by omega) (by omega)]
      · rw [ite_eq_left_of_true rfl, one_mul]
      · intro j _ _ hjn
        rw [ite_eq_right_of_false hjn, zero_mul]
    change (mulSeq σ (mulSeq σ (singleSeq n 1) fx) (singleSeq (-n) 1)).coeff 0 = σ n (fx.coeff 0)
    dsimp [mulSeq]
    let B := (mulSeq σ (singleSeq n 1) fx).bound
    change sumIntRange (fun j => (mulSeq σ (singleSeq n 1) fx).coeff j *
        σ j (if 0 - j = -n then (1 : A) else 0))
      (-(B : ℤ)) (2 * B) = σ n (fx.coeff 0)
    cases lt_or_ge n.natAbs B with
    | inl hlt =>
      rw [sumIntRange_single _ (-(B : ℤ)) (2 * B) n (by omega) (by omega)]
      · have h0n : 0 - n = -n := by omega
        rw [h0n, ite_eq_left_of_true rfl, map_one, mul_one]
        have hn := hL n
        change (mulSeq σ (singleSeq n 1) fx).coeff n = σ n (fx.coeff (n - n)) at hn
        rw [hn, sub_self]
      · intro j _ _ hjn
        have hnz : 0 - j ≠ -n := by omega
        rw [ite_eq_right_of_false hnz, map_zero, mul_zero]
    | inr hge =>
      have hn := hL n
      change (mulSeq σ (singleSeq n 1) fx).coeff n = σ n (fx.coeff (n - n)) at hn
      rw [sub_self] at hn
      have hvan : (mulSeq σ (singleSeq n 1) fx).coeff n = 0 :=
        (mulSeq σ (singleSeq n 1) fx).vanish n hge
      rw [hvan] at hn
      rw [← hn]
      apply sumIntRange_eq_zero_of_vanish
      intro j _ _
      by_cases hjn : j = n
      · subst hjn
        rw [hvan, zero_mul]
      · have hnz : 0 - j ≠ -n := by omega
        rw [ite_eq_right_of_false hnz, map_zero, mul_zero]

theorem conditionalExpectation_star (σ : AlgebraicModularFlow ℤ A)
    (x : SkewLaurentCrossedProduct A σ) :
    conditionalExpectation σ (star x) = star (conditionalExpectation σ x) := by
  change coeff (star x) 0 = star (coeff x 0)
  rw [coeff_star, neg_zero, σ.act_zero]

end SkewLaurentCrossedProduct

end SkewLaurentCarrier

-- ============================================================================
-- Part 1B: Connes 1-Cocycle Crossed-Product *-Isomorphism (M1 Intertwining)
-- ============================================================================

section ConnesCocycleIso

open SkewLaurentCrossedProduct

variable {A : Type*} [Ring A] [StarRing A]

/-- Forward sequence map multiplying degree-`n` coefficient on the right by `star (c.u n)`. -/
def cocycleFwdSeq {σ : AlgebraicModularFlow ℤ A} (c : AlgebraicConnesCocycle σ)
    (f : BoundedSeq A) : BoundedSeq A where
  coeff n := f.coeff n * star (c.u n)
  bound := f.bound
  vanish n hn := by rw [f.vanish n hn, zero_mul]

/-- Backward sequence map multiplying degree-`n` coefficient on the right by `c.u n`. -/
def cocycleBwdSeq {σ : AlgebraicModularFlow ℤ A} (c : AlgebraicConnesCocycle σ)
    (f : BoundedSeq A) : BoundedSeq A where
  coeff n := f.coeff n * c.u n
  bound := f.bound
  vanish n hn := by rw [f.vanish n hn, zero_mul]

/-- Constructive `*-isomorphism` `A ⋊_σ ℤ ≃⋆+* A ⋊_{σ^c} ℤ` induced by an
`AlgebraicConnesCocycle σ`. -/
def connesCocycleIso {σ : AlgebraicModularFlow ℤ A} (c : AlgebraicConnesCocycle σ) :
    SkewLaurentCrossedProduct A σ ≃⋆+*
      SkewLaurentCrossedProduct A (perturbedFlow c) where
  toFun x :=
    ⟨Quotient.liftOn x.toQuot
      (fun f => Quotient.mk (boundedSetoid A) (cocycleFwdSeq c f))
      (fun _ _ hf => Quotient.sound (fun n => by
        dsimp [cocycleFwdSeq]; rw [hf n]))⟩
  invFun y :=
    ⟨Quotient.liftOn y.toQuot
      (fun f => Quotient.mk (boundedSetoid A) (cocycleBwdSeq c f))
      (fun _ _ hf => Quotient.sound (fun n => by
        dsimp [cocycleBwdSeq]; rw [hf n]))⟩
  left_inv x := by
    rcases x with ⟨qx⟩
    induction qx using Quotient.ind with
    | _ f =>
      ext n
      change (f.coeff n * star (c.u n)) * c.u n = f.coeff n
      rw [mul_assoc, c.unitary_right n, mul_one]
  right_inv y := by
    rcases y with ⟨qy⟩
    induction qy using Quotient.ind with
    | _ f =>
      ext n
      change (f.coeff n * c.u n) * star (c.u n) = f.coeff n
      rw [mul_assoc, c.unitary_left n, mul_one]
  map_mul' x y := by
    rcases x with ⟨qx⟩
    rcases y with ⟨qy⟩
    induction qx using Quotient.ind with
    | _ fx =>
      induction qy using Quotient.ind with
      | _ fy =>
        ext n
        change (mulSeq σ fx fy).coeff n * star (c.u n) =
          (mulSeq (perturbedFlow c) (cocycleFwdSeq c fx) (cocycleFwdSeq c fy)).coeff n
        dsimp [mulSeq, cocycleFwdSeq]
        rw [sumIntRange_mul]
        apply sumIntRange_congr
        intro k _ _
        rw [perturbedFlow_apply]
        have hk : k + (n - k) = n := by omega
        have hstar : star (c.u n) = σ k (star (c.u (n - k))) * star (c.u k) := by
          have h := cocycle_star_add c k (n - k)
          rw [hk] at h
          exact h
        rw [hstar, map_mul (σ k)]
        calc
          fx.coeff k * σ k (fy.coeff (n - k)) * (σ k (star (c.u (n - k))) * star (c.u k))
              = fx.coeff k * 1 * σ k (fy.coeff (n - k)) *
                  (σ k (star (c.u (n - k))) * star (c.u k)) := by
                rw [mul_one]
          _ = fx.coeff k * (star (c.u k) * c.u k) * σ k (fy.coeff (n - k)) *
                (σ k (star (c.u (n - k))) * star (c.u k)) := by
                rw [c.unitary_right k]
          _ = (fx.coeff k * star (c.u k)) *
                (c.u k * (σ k (fy.coeff (n - k)) * σ k (star (c.u (n - k)))) * star (c.u k)) := by
                simp only [mul_assoc]
  map_add' x y := by
    rcases x with ⟨qx⟩
    rcases y with ⟨qy⟩
    induction qx using Quotient.ind with
    | _ fx =>
      induction qy using Quotient.ind with
      | _ fy =>
        ext n
        change (fx.coeff n + fy.coeff n) * star (c.u n) =
          fx.coeff n * star (c.u n) + fy.coeff n * star (c.u n)
        rw [add_mul]
  map_star' x := by
    rcases x with ⟨qx⟩
    induction qx using Quotient.ind with
    | _ fx =>
      ext n
      change coeff (mkCP (perturbedFlow c) (cocycleFwdSeq c (starSeq σ fx))) n =
        coeff (star (mkCP (perturbedFlow c) (cocycleFwdSeq c fx))) n
      rw [coeff_mkCP, coeff_star, coeff_mkCP]
      dsimp [cocycleFwdSeq, starSeq]
      rw [perturbedFlow_apply, star_mul, star_star, map_mul (σ n)]
      have hinv : σ n (c.u (-n)) = star (c.u n) := by
        have h := cocycle_inv c n
        calc
          σ n (c.u (-n)) = σ n (σ (-n) (star (c.u n))) := by rw [h]
          _ = star (c.u n) := act_neg_right σ n (star (c.u n))
      calc
        σ n (star (fx.coeff (-n))) * star (c.u n)
            = 1 * (σ n (star (fx.coeff (-n))) * star (c.u n)) := (one_mul _).symm
        _ = (c.u n * star (c.u n)) * (σ n (star (fx.coeff (-n))) * star (c.u n)) := by
              rw [c.unitary_left n]
        _ = (c.u n * σ n (c.u (-n))) * (σ n (star (fx.coeff (-n))) * star (c.u n)) := by
              rw [hinv]
        _ = c.u n * (σ n (c.u (-n)) * σ n (star (fx.coeff (-n)))) * star (c.u n) := by
              simp only [mul_assoc]

theorem connesCocycleIso_embedAlg {σ : AlgebraicModularFlow ℤ A}
    (c : AlgebraicConnesCocycle σ) (a : A) :
    connesCocycleIso c (embedAlg σ a) = embedAlg (perturbedFlow c) a := by
  ext n
  change (if n = 0 then a else 0) * star (c.u n) = if n = 0 then a else 0
  by_cases hn : n = 0
  · subst hn
    rw [ite_eq_left_of_true rfl, cocycle_zero_eq_one c, star_one, mul_one]
  · rw [ite_eq_right_of_false hn, zero_mul]

theorem connesCocycleIso_embedUnitary {σ : AlgebraicModularFlow ℤ A}
    (c : AlgebraicConnesCocycle σ) (n : ℤ) :
    connesCocycleIso c (embedUnitary σ n) =
      embedAlg (perturbedFlow c) (star (c.u n)) * embedUnitary (perturbedFlow c) n := by
  have hR : embedAlg (perturbedFlow c) (star (c.u n)) * embedUnitary (perturbedFlow c) n =
      single (perturbedFlow c) n (star (c.u n)) := by
    change single (perturbedFlow c) 0 (star (c.u n)) * single (perturbedFlow c) n 1 =
      single (perturbedFlow c) n (star (c.u n))
    rw [single_mul_single, zero_add, map_one, mul_one]
  rw [hR]
  ext k
  change (if k = n then (1 : A) else 0) * star (c.u k) = if k = n then star (c.u n) else 0
  by_cases hk : k = n
  · subst hk
    rw [ite_eq_left_of_true rfl, ite_eq_left_of_true rfl, one_mul]
  · rw [ite_eq_right_of_false hk, ite_eq_right_of_false hk, zero_mul]

theorem connesCocycleIso_symm_embedUnitary {σ : AlgebraicModularFlow ℤ A}
    (c : AlgebraicConnesCocycle σ) (n : ℤ) :
    (connesCocycleIso c).symm (embedUnitary (perturbedFlow c) n) =
      embedAlg σ (c.u n) * embedUnitary σ n := by
  have hR : embedAlg σ (c.u n) * embedUnitary σ n = single σ n (c.u n) := by
    change single σ 0 (c.u n) * single σ n 1 = single σ n (c.u n)
    rw [single_mul_single, zero_add, map_one, mul_one]
  rw [hR]
  ext k
  change (if k = n then (1 : A) else 0) * c.u k = if k = n then c.u n else 0
  by_cases hk : k = n
  · subst hk
    rw [ite_eq_left_of_true rfl, ite_eq_left_of_true rfl, one_mul]
  · rw [ite_eq_right_of_false hk, ite_eq_right_of_false hk, zero_mul]

theorem connesCocycleIso_conditionalExpectation {σ : AlgebraicModularFlow ℤ A}
    (c : AlgebraicConnesCocycle σ) (x : SkewLaurentCrossedProduct A σ) :
    conditionalExpectation (perturbedFlow c) (connesCocycleIso c x) =
      conditionalExpectation σ x := by
  rcases x with ⟨qx⟩
  induction qx using Quotient.ind with
  | _ f =>
    change f.coeff 0 * star (c.u 0) = f.coeff 0
    rw [cocycle_zero_eq_one c, star_one, mul_one]

theorem connesCocycleIso_chain {σ : AlgebraicModularFlow ℤ A}
    (c₁ : AlgebraicConnesCocycle σ)
    (c₂ : AlgebraicConnesCocycle (perturbedFlow c₁))
    (x : SkewLaurentCrossedProduct A σ) (n : ℤ) :
    coeff (connesCocycleIso c₂ (connesCocycleIso c₁ x)) n =
      coeff (connesCocycleIso (chain_cocycles c₁ c₂) x) n := by
  rcases x with ⟨qx⟩
  induction qx using Quotient.ind with
  | _ f =>
    change (f.coeff n * star (c₁.u n)) * star (c₂.u n) = f.coeff n * star (c₂.u n * c₁.u n)
    rw [star_mul, mul_assoc]

end ConnesCocycleIso

-- ============================================================================
-- Part 1C: Kˣ-Valued Dual Scale Action on SkewLaurentCrossedProduct
-- ============================================================================

section DualScaleAction

open SkewLaurentCrossedProduct

/-- Sequence-level `Kˣ`-valued dual scale action `(n, a) ↦ (n, (c^n : K) • a)`. -/
def dualScaleSeq {K A : Type*} [CommRing K] [Ring A] [Algebra K A]
    (c : Kˣ) (f : BoundedSeq A) : BoundedSeq A where
  coeff n := ((c ^ n : Kˣ) : K) • f.coeff n
  bound := f.bound
  vanish n hn := by rw [f.vanish n hn, smul_zero]

/-- `Kˣ`-valued dual scale ring automorphism on `SkewLaurentCrossedProduct A σ`. -/
def dualScale {K A : Type*} [CommRing K] [Ring A] [StarRing A] [Algebra K A]
    {σ : AlgebraicModularFlow ℤ A}
    (hσK : ∀ (n : ℤ) (k : K) (a : A), σ n (k • a) = k • σ n a)
    (c : Kˣ) :
    SkewLaurentCrossedProduct A σ ≃+* SkewLaurentCrossedProduct A σ where
  toFun x :=
    ⟨Quotient.liftOn x.toQuot
      (fun f => Quotient.mk (boundedSetoid A) (dualScaleSeq c f))
      (fun _ _ hf => Quotient.sound (fun n => by
        dsimp [dualScaleSeq]; rw [hf n]))⟩
  invFun x :=
    ⟨Quotient.liftOn x.toQuot
      (fun f => Quotient.mk (boundedSetoid A) (dualScaleSeq c⁻¹ f))
      (fun _ _ hf => Quotient.sound (fun n => by
        dsimp [dualScaleSeq]; rw [hf n]))⟩
  left_inv x := by
    rcases x with ⟨qx⟩
    induction qx using Quotient.ind with
    | _ f =>
      ext n
      change ((c⁻¹ ^ n : Kˣ) : K) • (((c ^ n : Kˣ) : K) • f.coeff n) = f.coeff n
      rw [smul_smul, ← Units.val_mul, inv_zpow, inv_mul_cancel, Units.val_one, one_smul]
  right_inv x := by
    rcases x with ⟨qx⟩
    induction qx using Quotient.ind with
    | _ f =>
      ext n
      change ((c ^ n : Kˣ) : K) • (((c⁻¹ ^ n : Kˣ) : K) • f.coeff n) = f.coeff n
      rw [smul_smul, ← Units.val_mul, inv_zpow, mul_inv_cancel, Units.val_one, one_smul]
  map_mul' x y := by
    rcases x with ⟨qx⟩
    rcases y with ⟨qy⟩
    induction qx using Quotient.ind with
    | _ fx =>
      induction qy using Quotient.ind with
      | _ fy =>
        ext n
        change ((c ^ n : Kˣ) : K) • (mulSeq σ fx fy).coeff n =
          (mulSeq σ (dualScaleSeq c fx) (dualScaleSeq c fy)).coeff n
        dsimp [mulSeq, dualScaleSeq]
        let smulHom : A →+ A :=
          { toFun := fun a => ((c ^ n : Kˣ) : K) • a
            map_zero' := smul_zero _
            map_add' := smul_add _ }
        change smulHom (sumIntRange _ _ _) = _
        rw [map_sumIntRange]
        apply sumIntRange_congr
        intro k _ _
        change ((c ^ n : Kˣ) : K) • (fx.coeff k * σ k (fy.coeff (n - k))) =
          (((c ^ k : Kˣ) : K) • fx.coeff k) * σ k (((c ^ (n - k) : Kˣ) : K) • fy.coeff (n - k))
        rw [hσK, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, ← Units.val_mul,
          ← zpow_add]
        have hkn : k + (n - k) = n := by omega
        rw [hkn]
  map_add' x y := by
    rcases x with ⟨qx⟩
    rcases y with ⟨qy⟩
    induction qx using Quotient.ind with
    | _ fx =>
      induction qy using Quotient.ind with
      | _ fy =>
        ext n
        change ((c ^ n : Kˣ) : K) • (fx.coeff n + fy.coeff n) =
          ((c ^ n : Kˣ) : K) • fx.coeff n + ((c ^ n : Kˣ) : K) • fy.coeff n
        rw [smul_add]

theorem coeff_dualScale {K A : Type*} [CommRing K] [Ring A] [StarRing A] [Algebra K A]
    {σ : AlgebraicModularFlow ℤ A}
    (hσK : ∀ (n : ℤ) (k : K) (a : A), σ n (k • a) = k • σ n a)
    (c : Kˣ) (x : SkewLaurentCrossedProduct A σ) (n : ℤ) :
    coeff (dualScale hσK c x) n = ((c ^ n : Kˣ) : K) • coeff x n := by
  rcases x with ⟨qx⟩
  induction qx using Quotient.ind with
  | _ f => rfl

theorem dualScale_one {K A : Type*} [CommRing K] [Ring A] [StarRing A] [Algebra K A]
    {σ : AlgebraicModularFlow ℤ A}
    (hσK : ∀ (n : ℤ) (k : K) (a : A), σ n (k • a) = k • σ n a)
    (x : SkewLaurentCrossedProduct A σ) :
    dualScale hσK (1 : Kˣ) x = x := by
  ext n
  rw [coeff_dualScale, one_zpow, Units.val_one, one_smul]

theorem dualScale_mul {K A : Type*} [CommRing K] [Ring A] [StarRing A] [Algebra K A]
    {σ : AlgebraicModularFlow ℤ A}
    (hσK : ∀ (n : ℤ) (k : K) (a : A), σ n (k • a) = k • σ n a)
    (c₁ c₂ : Kˣ) (x : SkewLaurentCrossedProduct A σ) :
    dualScale hσK (c₁ * c₂) x = dualScale hσK c₁ (dualScale hσK c₂ x) := by
  ext n
  rw [coeff_dualScale, coeff_dualScale, coeff_dualScale, mul_zpow, Units.val_mul, mul_smul]

theorem dualScale_embedAlg {K A : Type*} [CommRing K] [Ring A] [StarRing A] [Algebra K A]
    {σ : AlgebraicModularFlow ℤ A}
    (hσK : ∀ (n : ℤ) (k : K) (a : A), σ n (k • a) = k • σ n a)
    (c : Kˣ) (a : A) :
    dualScale hσK c (embedAlg σ a) = embedAlg σ a := by
  ext n
  rw [coeff_dualScale, coeff_embedAlg]
  by_cases hn : n = 0
  · subst hn; rw [ite_eq_left_of_true rfl, zpow_zero, Units.val_one, one_smul]
  · rw [ite_eq_right_of_false hn, smul_zero]

theorem dualScale_embedUnitary {K A : Type*} [CommRing K] [Ring A] [StarRing A] [Algebra K A]
    {σ : AlgebraicModularFlow ℤ A}
    (hσK : ∀ (n : ℤ) (k : K) (a : A), σ n (k • a) = k • σ n a)
    (c : Kˣ) (n : ℤ) :
    dualScale hσK c (embedUnitary σ n) =
      embedAlg σ (((c ^ n : Kˣ) : K) • (1 : A)) * embedUnitary σ n := by
  have hR : embedAlg σ (((c ^ n : Kˣ) : K) • (1 : A)) * embedUnitary σ n =
      single σ n (((c ^ n : Kˣ) : K) • (1 : A)) := by
    change single σ 0 (((c ^ n : Kˣ) : K) • (1 : A)) * single σ n 1 =
      single σ n (((c ^ n : Kˣ) : K) • (1 : A))
    rw [single_mul_single, zero_add, map_one, mul_one]
  rw [hR]
  ext k
  rw [coeff_dualScale, coeff_embedUnitary, coeff_single]
  by_cases hk : k = n
  · subst hk; rw [ite_eq_left_of_true rfl, ite_eq_left_of_true rfl]
  · rw [ite_eq_right_of_false hk, ite_eq_right_of_false hk, smul_zero]

theorem dualScale_conditionalExpectation {K A : Type*}
    [CommRing K] [Ring A] [StarRing A] [Algebra K A]
    {σ : AlgebraicModularFlow ℤ A}
    (hσK : ∀ (n : ℤ) (k : K) (a : A), σ n (k • a) = k • σ n a)
    (c : Kˣ) (x : SkewLaurentCrossedProduct A σ) :
    conditionalExpectation σ (dualScale hσK c x) = conditionalExpectation σ x := by
  change coeff (dualScale hσK c x) 0 = coeff x 0
  rw [coeff_dualScale, zpow_zero, Units.val_one, one_smul]

private theorem selfAdjoint_unit_inv_star {K : Type*} [CommRing K] [StarRing K]
    (c : Kˣ) (hsa : star (c : K) = (c : K)) :
    star ((c⁻¹ : Kˣ) : K) = ((c⁻¹ : Kˣ) : K) := by
  have h1 : (c : K) * star ((c⁻¹ : Kˣ) : K) = 1 := by
    calc
      (c : K) * star ((c⁻¹ : Kˣ) : K)
          = star (c : K) * star ((c⁻¹ : Kˣ) : K) := by rw [hsa]
      _ = star (((c⁻¹ : Kˣ) : K) * (c : K)) := (star_mul _ _).symm
      _ = star (1 : K) := by rw [Units.inv_mul]
      _ = 1 := star_one K
  calc
    star ((c⁻¹ : Kˣ) : K) = 1 * star ((c⁻¹ : Kˣ) : K) := (one_mul _).symm
    _ = ((c⁻¹ : Kˣ) : K) * (c : K) * star ((c⁻¹ : Kˣ) : K) := by rw [Units.inv_mul]
    _ = ((c⁻¹ : Kˣ) : K) * ((c : K) * star ((c⁻¹ : Kˣ) : K)) := mul_assoc _ _ _
    _ = ((c⁻¹ : Kˣ) : K) * 1 := by rw [h1]
    _ = ((c⁻¹ : Kˣ) : K) := mul_one _

private theorem selfAdjoint_zpow_star {K : Type*} [CommRing K] [StarRing K]
    (c : Kˣ) (hsa : star (c : K) = (c : K)) (n : ℤ) :
    star ((c ^ n : Kˣ) : K) = ((c ^ n : Kˣ) : K) := by
  have hsainv := selfAdjoint_unit_inv_star c hsa
  cases n with
  | ofNat k =>
    induction k with
    | zero =>
      change star ((c ^ (0 : ℤ) : Kˣ) : K) = ((c ^ (0 : ℤ) : Kˣ) : K)
      rw [zpow_zero, Units.val_one, star_one]
    | succ k ih =>
      have hsucc : (Int.ofNat (k + 1) : ℤ) = Int.ofNat k + 1 := rfl
      rw [hsucc, zpow_add, zpow_one, Units.val_mul, star_mul, hsa, ih, mul_comm]
  | negSucc k =>
    rw [zpow_negSucc, ← inv_pow]
    induction (k + 1) with
    | zero => rw [pow_zero, Units.val_one, star_one]
    | succ m ih => rw [pow_succ, Units.val_mul, star_mul, hsainv, ih, mul_comm]

/-- Self-adjoint dilaton scaling (`star c = c`) satisfies the inverse-twist `star` law. -/
theorem dualScale_star_twist {K A : Type*}
    [CommRing K] [StarRing K] [Ring A] [StarRing A] [Algebra K A] [StarModule K A]
    {σ : AlgebraicModularFlow ℤ A}
    (hσK : ∀ (n : ℤ) (k : K) (a : A), σ n (k • a) = k • σ n a)
    (c : Kˣ) (hsa : star (c : K) = (c : K))
    (x : SkewLaurentCrossedProduct A σ) :
    star (dualScale hσK c x) = dualScale hσK c⁻¹ (star x) := by
  ext n
  rw [coeff_star, coeff_dualScale, coeff_dualScale, coeff_star, star_smul,
    selfAdjoint_zpow_star c hsa (-n), hσK, inv_zpow, zpow_neg]

/-- Unitary dual scale `*-automorphism` when `(c : K) * star (c : K) = 1`. -/
def dualScaleStarEquiv {K A : Type*}
    [CommRing K] [StarRing K] [Ring A] [StarRing A] [Algebra K A] [StarModule K A]
    {σ : AlgebraicModularFlow ℤ A}
    (hσK : ∀ (n : ℤ) (k : K) (a : A), σ n (k • a) = k • σ n a)
    (c : Kˣ) (hunit : (c : K) * star (c : K) = 1) :
    SkewLaurentCrossedProduct A σ ≃⋆+* SkewLaurentCrossedProduct A σ where
  toRingEquiv := dualScale hσK c
  map_star' x := by
    ext n
    change coeff (dualScale hσK c (star x)) n = coeff (star (dualScale hσK c x)) n
    rw [coeff_dualScale, coeff_star, coeff_star, coeff_dualScale, star_smul,
      unitary_zpow_star_left c hunit (-n), neg_neg, hσK]

/-- Special case: self-adjoint involution scaling (`star c = c` and `c * c = 1`, e.g., `c = ±1`)
gives a `StarRingEquiv`. -/
def dualScaleStarEquiv_of_selfAdjoint_sq_one {K A : Type*}
    [CommRing K] [StarRing K] [Ring A] [StarRing A] [Algebra K A] [StarModule K A]
    {σ : AlgebraicModularFlow ℤ A}
    (hσK : ∀ (n : ℤ) (k : K) (a : A), σ n (k • a) = k • σ n a)
    (c : Kˣ) (hsa : star (c : K) = (c : K)) (hsq : c * c = 1) :
    SkewLaurentCrossedProduct A σ ≃⋆+* SkewLaurentCrossedProduct A σ :=
  dualScaleStarEquiv hσK c (by
    rw [hsa, ← Units.val_mul, hsq, Units.val_one])

end DualScaleAction

-- ============================================================================
-- Part 2: Symplectization & Density-Orbit Scale Decomposition
-- ============================================================================

section SymplectizationAndScaleDecomposition

section GeneralScaleNormalizer

variable (G K : Type*) {V : Type*}
  [CommRing K] [Group G] [AddCommGroup V] [Module K V]
  [DistribMulAction G V] [SMulCommClass G K V]

/-- The witnessed scale normalizer subgroup `{ (g, c) ∈ G × Kˣ | g • ω = (c : K) • ω }`. -/
def scaleNormalizer (ω : V) : Subgroup (G × Kˣ) where
  carrier := { p | p.1 • ω = (p.2 : K) • ω }
  one_mem' := by
    change (1 : G) • ω = ((1 : Kˣ) : K) • ω
    rw [one_smul, Units.val_one, one_smul]
  mul_mem' {p q} hp hq := by
    change p.1 • ω = (p.2 : K) • ω at hp
    change q.1 • ω = (q.2 : K) • ω at hq
    change (p.1 * q.1) • ω = ((p.2 * q.2 : Kˣ) : K) • ω
    calc
      (p.1 * q.1) • ω = p.1 • (q.1 • ω) := mul_smul p.1 q.1 ω
      _ = p.1 • ((q.2 : K) • ω) := by rw [hq]
      _ = (q.2 : K) • (p.1 • ω) := smul_comm p.1 (q.2 : K) ω
      _ = (q.2 : K) • ((p.2 : K) • ω) := by rw [hp]
      _ = ((q.2 : K) * (p.2 : K)) • ω := smul_smul (q.2 : K) (p.2 : K) ω
      _ = ((p.2 : K) * (q.2 : K)) • ω := by rw [mul_comm]
      _ = ((p.2 * q.2 : Kˣ) : K) • ω := by rw [Units.val_mul]
  inv_mem' {p} hp := by
    change p.1 • ω = (p.2 : K) • ω at hp
    change p.1⁻¹ • ω = ((p.2⁻¹ : Kˣ) : K) • ω
    calc
      p.1⁻¹ • ω = p.1⁻¹ • ((((p.2⁻¹ : Kˣ) : K) * (p.2 : K)) • ω) := by
            rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
      _ = p.1⁻¹ • (((p.2⁻¹ : Kˣ) : K) • ((p.2 : K) • ω)) := by
            rw [smul_smul]
      _ = ((p.2⁻¹ : Kˣ) : K) • (p.1⁻¹ • ((p.2 : K) • ω)) := by
            rw [smul_comm]
      _ = ((p.2⁻¹ : Kˣ) : K) • (p.1⁻¹ • (p.1 • ω)) := by rw [← hp]
      _ = ((p.2⁻¹ : Kˣ) : K) • ω := by rw [← mul_smul, inv_mul_cancel, one_smul]

@[simp]
theorem mem_scaleNormalizer_iff (ω : V) (p : G × Kˣ) :
    p ∈ scaleNormalizer G K ω ↔ p.1 • ω = (p.2 : K) • ω :=
  Iff.rfl

/-- The multiplicative scale character `scaleChar : scaleNormalizer G K ω →* Kˣ`. -/
def scaleChar (ω : V) : scaleNormalizer G K ω →* Kˣ :=
  (MonoidHom.snd G Kˣ).comp (scaleNormalizer G K ω).subtype

@[simp]
theorem scaleChar_apply (ω : V) (p : scaleNormalizer G K ω) :
    scaleChar G K ω p = p.1.2 :=
  rfl

theorem scaleChar_one (ω : V) : scaleChar G K ω 1 = 1 :=
  (scaleChar G K ω).map_one

theorem scaleChar_mul (ω : V) (p q : scaleNormalizer G K ω) :
    scaleChar G K ω (p * q) = scaleChar G K ω p * scaleChar G K ω q :=
  (scaleChar G K ω).map_mul p q

theorem scaleChar_inv (ω : V) (p : scaleNormalizer G K ω) :
    scaleChar G K ω p⁻¹ = (scaleChar G K ω p)⁻¹ :=
  (scaleChar G K ω).map_inv p

/-- Projection `scaleNormalizer G K ω →* G`. -/
def projG (ω : V) : scaleNormalizer G K ω →* G :=
  (MonoidHom.fst G Kˣ).comp (scaleNormalizer G K ω).subtype

@[simp]
theorem projG_apply (ω : V) (p : scaleNormalizer G K ω) :
    projG G K ω p = p.1.1 :=
  rfl

/-- Unimodular subgroup `unitStabilizer G K ω` (`c = 1`) inside `scaleNormalizer G K ω`. -/
def unitStabilizer (ω : V) : Subgroup (scaleNormalizer G K ω) where
  carrier := { p | p.1.2 = 1 }
  one_mem' := rfl
  mul_mem' {p q} hp hq := by
    change p.1.2 = 1 at hp
    change q.1.2 = 1 at hq
    change p.1.2 * q.1.2 = 1
    rw [hp, hq, mul_one]
  inv_mem' {p} hp := by
    change p.1.2 = 1 at hp
    change (p.1.2)⁻¹ = 1
    rw [hp, inv_one]

theorem unitStabilizer_eq_ker_scaleChar (ω : V) :
    unitStabilizer G K ω = (scaleChar G K ω).ker := by
  ext p
  rfl

instance unitStabilizer_normal (ω : V) : (unitStabilizer G K ω).Normal := by
  rw [unitStabilizer_eq_ker_scaleChar]
  exact MonoidHom.normal_ker (scaleChar G K ω)

theorem unitStabilizer_le_stabilizer (ω : V) :
    unitStabilizer G K ω ≤ (MulAction.stabilizer G ω).comap (projG G K ω) := by
  intro p hp
  change p.1.2 = 1 at hp
  change p.1.1 • ω = ω
  have hmem : p.1.1 • ω = (p.1.2 : K) • ω := p.2
  rw [hmem, hp, Units.val_one, one_smul]

theorem stabilizer_eq_ker_scaleChar (ω : V)
    (hfaith : ∀ c : Kˣ, (c : K) • ω = ω → c = 1) :
    (MulAction.stabilizer G ω).comap (projG G K ω) = (scaleChar G K ω).ker := by
  ext p
  constructor
  · intro hp
    change p.1.1 • ω = ω at hp
    have hmem : p.1.1 • ω = (p.1.2 : K) • ω := p.2
    rw [hp] at hmem
    exact hfaith p.1.2 hmem.symm
  · intro hp
    rw [← unitStabilizer_eq_ker_scaleChar] at hp
    exact unitStabilizer_le_stabilizer G K ω hp

/-- Scaling `ω ↦ (c₀ : K) • ω` preserves `scaleNormalizer` identically. -/
theorem scaleNormalizer_smul_unit (c₀ : Kˣ) (ω : V) :
    scaleNormalizer G K ((c₀ : K) • ω) = scaleNormalizer G K ω := by
  ext ⟨g, c⟩
  constructor
  · intro h
    change g • ((c₀ : K) • ω) = (c : K) • ((c₀ : K) • ω) at h
    rw [smul_comm g (c₀ : K) ω] at h
    change g • ω = (c : K) • ω
    calc
      g • ω = (1 : K) • (g • ω) := (one_smul K (g • ω)).symm
      _ = (((c₀⁻¹ : Kˣ) : K) * (c₀ : K)) • (g • ω) := by
            rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      _ = ((c₀⁻¹ : Kˣ) : K) • ((c₀ : K) • (g • ω)) :=
            (smul_smul ((c₀⁻¹ : Kˣ) : K) (c₀ : K) (g • ω)).symm
      _ = ((c₀⁻¹ : Kˣ) : K) • ((c : K) • ((c₀ : K) • ω)) := by rw [h]
      _ = ((c₀⁻¹ : Kˣ) : K) • (((c : K) * (c₀ : K)) • ω) := by rw [← smul_smul]
      _ = (((c₀⁻¹ : Kˣ) : K) * ((c : K) * (c₀ : K))) • ω :=
            smul_smul ((c₀⁻¹ : Kˣ) : K) ((c : K) * (c₀ : K)) ω
      _ = (((c₀⁻¹ : Kˣ) : K) * (c₀ : K) * (c : K)) • ω := by
            rw [mul_comm (c : K) (c₀ : K), mul_assoc]
      _ = (1 * (c : K)) • ω := by
            rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      _ = (c : K) • ω := by rw [one_mul]
  · intro h
    change g • ω = (c : K) • ω at h
    change g • ((c₀ : K) • ω) = (c : K) • ((c₀ : K) • ω)
    rw [smul_comm g (c₀ : K) ω, h, smul_smul, mul_comm (c₀ : K) (c : K), ← smul_smul]

theorem scaleChar_smul_unit (c₀ : Kˣ) (ω : V) (p : G × Kˣ)
    (hp : p ∈ scaleNormalizer G K ω) :
    let hp' : p ∈ scaleNormalizer G K ((c₀ : K) • ω) :=
      (scaleNormalizer_smul_unit G K c₀ ω).symm ▸ hp
    scaleChar G K ((c₀ : K) • ω) ⟨p, hp'⟩ = scaleChar G K ω ⟨p, hp⟩ :=
  rfl

/-- Conjugation isomorphism `scaleNormalizer G K ω ≃* scaleNormalizer G K (h • ω)` along `h : G`. -/
def scaleNormalizerConjEquiv (h : G) (ω : V) :
    scaleNormalizer G K ω ≃* scaleNormalizer G K (h • ω) where
  toFun p :=
    ⟨(h * p.1.1 * h⁻¹, p.1.2), by
      change (h * p.1.1 * h⁻¹) • (h • ω) = (p.1.2 : K) • (h • ω)
      have hp : p.1.1 • ω = (p.1.2 : K) • ω := p.2
      calc
        (h * p.1.1 * h⁻¹) • (h • ω) = (h * p.1.1) • (h⁻¹ • (h • ω)) :=
              mul_smul (h * p.1.1) h⁻¹ (h • ω)
        _ = (h * p.1.1) • ((h⁻¹ * h) • ω) := by rw [← mul_smul h⁻¹ h ω]
        _ = (h * p.1.1) • ω := by rw [inv_mul_cancel, one_smul]
        _ = h • (p.1.1 • ω) := mul_smul h p.1.1 ω
        _ = h • ((p.1.2 : K) • ω) := by rw [hp]
        _ = (p.1.2 : K) • (h • ω) := smul_comm h (p.1.2 : K) ω⟩
  invFun q :=
    ⟨(h⁻¹ * q.1.1 * h, q.1.2), by
      change (h⁻¹ * q.1.1 * h) • ω = (q.1.2 : K) • ω
      have hq : q.1.1 • (h • ω) = (q.1.2 : K) • (h • ω) := q.2
      calc
        (h⁻¹ * q.1.1 * h) • ω = h⁻¹ • (q.1.1 • (h • ω)) := by rw [mul_smul, mul_smul]
        _ = h⁻¹ • ((q.1.2 : K) • (h • ω)) := by rw [hq]
        _ = (q.1.2 : K) • (h⁻¹ • (h • ω)) := smul_comm h⁻¹ (q.1.2 : K) (h • ω)
        _ = (q.1.2 : K) • ω := by rw [← mul_smul, inv_mul_cancel, one_smul]⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · change h⁻¹ * (h * p.1.1 * h⁻¹) * h = p.1.1
      calc
        h⁻¹ * (h * p.1.1 * h⁻¹) * h = (h⁻¹ * h) * p.1.1 * (h⁻¹ * h) := by
              simp only [mul_assoc]
        _ = 1 * p.1.1 * 1 := by rw [inv_mul_cancel]
        _ = p.1.1 := by rw [one_mul, mul_one]
    · rfl
  right_inv q := by
    apply Subtype.ext
    apply Prod.ext
    · change h * (h⁻¹ * q.1.1 * h) * h⁻¹ = q.1.1
      calc
        h * (h⁻¹ * q.1.1 * h) * h⁻¹ = (h * h⁻¹) * q.1.1 * (h * h⁻¹) := by
              simp only [mul_assoc]
        _ = 1 * q.1.1 * 1 := by rw [mul_inv_cancel]
        _ = q.1.1 := by rw [one_mul, mul_one]
    · rfl
  map_mul' p q := by
    apply Subtype.ext
    apply Prod.ext
    · change h * (p.1.1 * q.1.1) * h⁻¹ = (h * p.1.1 * h⁻¹) * (h * q.1.1 * h⁻¹)
      calc
        h * (p.1.1 * q.1.1) * h⁻¹ = h * (p.1.1 * 1 * q.1.1) * h⁻¹ := by rw [mul_one]
        _ = h * (p.1.1 * (h⁻¹ * h) * q.1.1) * h⁻¹ := by rw [inv_mul_cancel]
        _ = (h * p.1.1 * h⁻¹) * (h * q.1.1 * h⁻¹) := by simp only [mul_assoc]
    · rfl

theorem scaleChar_conjEquiv (h : G) (ω : V) (p : scaleNormalizer G K ω) :
    scaleChar G K (h • ω) (scaleNormalizerConjEquiv G K h ω p) = scaleChar G K ω p :=
  rfl

/-- Symplectization cone evaluation `(ω, s) ↦ (s : K) • ω` on `V × Kˣ`. -/
def sympEval (p : V × Kˣ) : V :=
  (p.2 : K) • p.1

/-- Compensated symplectization action `(g, c) • (ω, s) = (g • ω, c⁻¹ * s)`. -/
def sympAct (g : G × Kˣ) (p : V × Kˣ) : V × Kˣ :=
  (g.1 • p.1, g.2⁻¹ * p.2)

theorem sympEval_invariant_of_mem_scaleNormalizer (ω : V) (s : Kˣ)
    {p : G × Kˣ} (hp : p ∈ scaleNormalizer G K ω) :
    sympEval K (sympAct G K p (ω, s)) = sympEval K (ω, s) := by
  change (((p.2⁻¹ * s : Kˣ) : K)) • (p.1 • ω) = (s : K) • ω
  have hmem : p.1 • ω = (p.2 : K) • ω := hp
  rw [hmem, smul_smul, ← Units.val_mul, mul_assoc p.2⁻¹ s p.2, mul_comm s p.2, ← mul_assoc p.2⁻¹ p.2 s,
    inv_mul_cancel, one_mul]

/-- Scaled density-orbit `{ v ∈ V | ∃ g c, v = (c : K) • (g • ω) }`. -/
def scaleOrbit (ω : V) : Set V :=
  { v | ∃ (g : G) (c : Kˣ), v = (c : K) • (g • ω) }

theorem scaleOrbit_smul_unit (c₀ : Kˣ) (ω : V) :
    scaleOrbit G K ((c₀ : K) • ω) = scaleOrbit G K ω := by
  ext v
  constructor
  · rintro ⟨g, c, rfl⟩
    refine ⟨g, c * c₀, ?_⟩
    rw [smul_comm g (c₀ : K) ω, smul_smul, Units.val_mul]
  · rintro ⟨g, c, rfl⟩
    refine ⟨g, c * c₀⁻¹, ?_⟩
    rw [smul_comm g (c₀ : K) ω, smul_smul, ← Units.val_mul, mul_assoc c c₀⁻¹ c₀,
      inv_mul_cancel, mul_one]

theorem scale_mem_pureOrbit_of_mem_scaleNormalizer (ω : V)
    {g : G} {c : Kˣ} (hmem : (g, c) ∈ scaleNormalizer G K ω) :
    (c : K) • ω ∈ MulAction.orbit G ω :=
  ⟨g, hmem⟩

/-- Choice-free coset fiber equivalence `(scaleChar G K ω).ker ≃ { x // scaleChar x = scaleChar h }`. -/
def scaleFiberEquiv (ω : V) (h : scaleNormalizer G K ω) :
    ↥(scaleChar G K ω).ker ≃
      { x : scaleNormalizer G K ω // scaleChar G K ω x = scaleChar G K ω h } where
  toFun k :=
    ⟨k.1 * h, by
      rw [scaleChar_mul, k.2, one_mul]⟩
  invFun x :=
    ⟨x.1 * h⁻¹, by
      change scaleChar G K ω (x.1 * h⁻¹) = 1
      rw [scaleChar_mul, scaleChar_inv, x.2, mul_inv_cancel]⟩
  left_inv k := by
    apply Subtype.ext
    exact mul_inv_cancel_right k.1 h
  right_inv x := by
    apply Subtype.ext
    exact inv_mul_cancel_right x.1 h

end GeneralScaleNormalizer

section RingFixingSubgroup

variable (G K : Type*) {A : Type*}
  [CommRing K] [Group G] [Ring A] [Algebra K A]
  [MulSemiringAction G A] [SMulCommClass G K A]

/-- Explicit `@[instance_reducible]` `MulSemiringAction` of `scaleNormalizer G K ω` on `A`. -/
@[instance_reducible]
def scaleNormalizerMulSemiringAction (ω : A) :
    MulSemiringAction (scaleNormalizer G K ω) A where
  smul p a := p.1.1 • a
  one_smul a := one_smul G a
  mul_smul p q a := mul_smul p.1.1 q.1.1 a
  smul_zero p := smul_zero p.1.1
  smul_add p a b := smul_add p.1.1 a b
  smul_one p := MulSemiringAction.smul_one p.1.1
  smul_mul p a b := MulSemiringAction.smul_mul p.1.1 a b

theorem unitStabilizer_le_fixingSubgroup (ω : A) :
    letI := scaleNormalizerMulSemiringAction G K ω
    unitStabilizer G K ω ≤
      InfoGeometry.Canonical.OperatorErlangenFixedPoints.fixingSubgroup
        (G := scaleNormalizer G K ω) (A := A) {ω} := by
  letI := scaleNormalizerMulSemiringAction G K ω
  intro p hp a ha
  rw [Set.mem_singleton_iff.mp ha]
  change p.1.1 • ω = ω
  have hmem : p.1.1 • ω = (p.1.2 : K) • ω := p.2
  have hp1 : p.1.2 = 1 := hp
  rw [hmem, hp1, Units.val_one, one_smul]

theorem fixingSubgroup_eq_ker_scaleChar (ω : A)
    (hfaith : ∀ c : Kˣ, (c : K) • ω = ω → c = 1) :
    letI := scaleNormalizerMulSemiringAction G K ω
    InfoGeometry.Canonical.OperatorErlangenFixedPoints.fixingSubgroup
      (G := scaleNormalizer G K ω) (A := A) {ω} = (scaleChar G K ω).ker := by
  letI := scaleNormalizerMulSemiringAction G K ω
  ext p
  constructor
  · intro hp
    have hω : p.1.1 • ω = ω := hp ω (Set.mem_singleton ω)
    have hmem : p.1.1 • ω = (p.1.2 : K) • ω := p.2
    rw [hω] at hmem
    exact hfaith p.1.2 hmem.symm
  · intro hp
    rw [← unitStabilizer_eq_ker_scaleChar] at hp
    exact unitStabilizer_le_fixingSubgroup G K ω hp

theorem fixingSubgroup_normal_of_faithful_scale (ω : A)
    (hfaith : ∀ c : Kˣ, (c : K) • ω = ω → c = 1) :
    letI := scaleNormalizerMulSemiringAction G K ω
    (InfoGeometry.Canonical.OperatorErlangenFixedPoints.fixingSubgroup
      (G := scaleNormalizer G K ω) (A := A) {ω}).Normal := by
  letI := scaleNormalizerMulSemiringAction G K ω
  rw [fixingSubgroup_eq_ker_scaleChar G K ω hfaith]
  exact MonoidHom.normal_ker (scaleChar G K ω)

end RingFixingSubgroup

section ChoiceFreeCosetQuotient

/-- Choice-free left/right coset setoid for a subgroup `N ≤ H` (replacing Mathlib's `QuotientGroup`). -/
def cosetSetoid (H : Type*) [Group H] (N : Subgroup H) : Setoid H where
  r x y := x⁻¹ * y ∈ N
  iseqv :=
    { refl := fun x => by rw [inv_mul_cancel]; exact N.one_mem
      symm := fun {x y} h => by
        have hinv := N.inv_mem h
        rwa [mul_inv_rev, inv_inv] at hinv
      trans := fun {x y z} hxy hyz => by
        have hmul := N.mul_mem hxy hyz
        have hid : (x⁻¹ * y) * (y⁻¹ * z) = x⁻¹ * z := by
          calc
            (x⁻¹ * y) * (y⁻¹ * z) = x⁻¹ * (y * y⁻¹) * z := by simp only [mul_assoc]
            _ = x⁻¹ * 1 * z := by rw [mul_inv_cancel]
            _ = x⁻¹ * z := by rw [mul_one]
        rwa [hid] at hmul }

/-- Choice-free quotient `H / N` built directly on Lean core `Quotient`. -/
structure CosetQuotient (H : Type*) [Group H] (N : Subgroup H) where
  toQuot : Quotient (cosetSetoid H N)

instance (H : Type*) [Group H] (N : Subgroup H) : Inhabited (CosetQuotient H N) where
  default := ⟨Quotient.mk (cosetSetoid H N) 1⟩

/-- Concrete constructive witness of `CosetQuotient ℤˣ ⊥`. -/
def unitCosetQuotientInt : CosetQuotient ℤˣ ⊥ :=
  ⟨Quotient.mk (cosetSetoid ℤˣ ⊥) 1⟩

/-- Canonical projection `H → CosetQuotient H N`. -/
def cosetMk {H : Type*} [Group H] {N : Subgroup H} (x : H) : CosetQuotient H N :=
  ⟨Quotient.mk (cosetSetoid H N) x⟩

theorem cosetMk_eq_iff {H : Type*} [Group H] {N : Subgroup H} {x y : H} :
    cosetMk (N := N) x = cosetMk (N := N) y ↔ x⁻¹ * y ∈ N := by
  constructor
  · intro h
    have hq : Quotient.mk (cosetSetoid H N) x = Quotient.mk (cosetSetoid H N) y :=
      congrArg CosetQuotient.toQuot h
    exact Quotient.exact hq
  · intro h
    exact congrArg CosetQuotient.mk (Quotient.sound h)

/-- Choice-free `Group` structure on `CosetQuotient H N` when `[N.Normal]`. -/
@[instance_reducible]
def cosetQuotientGroup (H : Type*) [Group H] (N : Subgroup H) [hN : N.Normal] :
    Group (CosetQuotient H N) where
  mul a b :=
    ⟨Quotient.liftOn₂ a.toQuot b.toQuot
      (fun x y => Quotient.mk (cosetSetoid H N) (x * y))
      (fun x₁ y₁ x₂ y₂ hx hy => Quotient.sound (by
        change (x₁ * y₁)⁻¹ * (x₂ * y₂) ∈ N
        change x₁⁻¹ * x₂ ∈ N at hx
        change y₁⁻¹ * y₂ ∈ N at hy
        have hconj : y₁⁻¹ * (x₁⁻¹ * x₂) * y₁ ∈ N := by
          have hc := hN.conj_mem _ hx y₁⁻¹
          rwa [inv_inv] at hc
        have hmul := N.mul_mem hconj hy
        have hid : (y₁⁻¹ * (x₁⁻¹ * x₂) * y₁) * (y₁⁻¹ * y₂) = (x₁ * y₁)⁻¹ * (x₂ * y₂) := by
          rw [mul_inv_rev]
          calc
            (y₁⁻¹ * (x₁⁻¹ * x₂) * y₁) * (y₁⁻¹ * y₂)
                = y₁⁻¹ * x₁⁻¹ * x₂ * (y₁ * y₁⁻¹) * y₂ := by simp only [mul_assoc]
            _ = y₁⁻¹ * x₁⁻¹ * x₂ * 1 * y₂ := by rw [mul_inv_cancel]
            _ = (y₁⁻¹ * x₁⁻¹) * (x₂ * y₂) := by rw [mul_one]; simp only [mul_assoc]
        rwa [hid] at hmul))⟩
  one := cosetMk 1
  inv a :=
    ⟨Quotient.liftOn a.toQuot
      (fun x => Quotient.mk (cosetSetoid H N) x⁻¹)
      (fun x y hxy => Quotient.sound (by
        change (x⁻¹)⁻¹ * y⁻¹ ∈ N
        change x⁻¹ * y ∈ N at hxy
        have hinv : y⁻¹ * x ∈ N := by
          have h' := N.inv_mem hxy
          rwa [mul_inv_rev, inv_inv] at h'
        have hconj := hN.conj_mem _ hinv x
        have hid : x * (y⁻¹ * x) * x⁻¹ = (x⁻¹)⁻¹ * y⁻¹ := by
          rw [inv_inv]
          calc
            x * (y⁻¹ * x) * x⁻¹ = x * y⁻¹ * (x * x⁻¹) := by simp only [mul_assoc]
            _ = x * y⁻¹ * 1 := by rw [mul_inv_cancel]
            _ = x * y⁻¹ := mul_one _
        rwa [hid] at hconj))⟩
  mul_assoc a b c := by
    rcases a with ⟨qa⟩
    rcases b with ⟨qb⟩
    rcases c with ⟨qc⟩
    induction qa using Quotient.ind with
    | _ x =>
      induction qb using Quotient.ind with
      | _ y =>
        induction qc using Quotient.ind with
        | _ z => exact congrArg CosetQuotient.mk (congrArg (Quotient.mk _) (mul_assoc x y z))
  one_mul a := by
    rcases a with ⟨qa⟩
    induction qa using Quotient.ind with
    | _ x => exact congrArg CosetQuotient.mk (congrArg (Quotient.mk _) (one_mul x))
  mul_one a := by
    rcases a with ⟨qa⟩
    induction qa using Quotient.ind with
    | _ x => exact congrArg CosetQuotient.mk (congrArg (Quotient.mk _) (mul_one x))
  inv_mul_cancel a := by
    rcases a with ⟨qa⟩
    induction qa using Quotient.ind with
    | _ x => exact congrArg CosetQuotient.mk (congrArg (Quotient.mk _) (inv_mul_cancel x))

/-- Choice-free First Isomorphism `CosetQuotient H N ≃* M` from an explicit section `sec : M → H`. -/
def cosetEquivOfSection {H M : Type*} [Group H] [Group M]
    (φ : H →* M) (N : Subgroup H) [N.Normal] (hker : N = φ.ker)
    (sec : M → H) (hsec : ∀ m : M, φ (sec m) = m) :
    letI := cosetQuotientGroup H N
    CosetQuotient H N ≃* M :=
  letI := cosetQuotientGroup H N
  { toFun := fun q =>
      Quotient.liftOn q.toQuot φ (fun x y h => by
        rw [hker] at h
        change φ (x⁻¹ * y) = 1 at h
        rw [φ.map_mul, φ.map_inv] at h
        exact inv_mul_eq_one.mp h)
    invFun := fun m => cosetMk (sec m)
    left_inv := fun q => by
      rcases q with ⟨qq⟩
      induction qq using Quotient.ind with
      | _ x =>
        change cosetMk (sec (φ x)) = cosetMk x
        rw [cosetMk_eq_iff, hker]
        change φ ((sec (φ x))⁻¹ * x) = 1
        rw [φ.map_mul, φ.map_inv, hsec (φ x), inv_mul_cancel]
    right_inv := fun m => hsec m
    map_mul' := fun q₁ q₂ => by
      rcases q₁ with ⟨qq₁⟩
      rcases q₂ with ⟨qq₂⟩
      induction qq₁ using Quotient.ind with
      | _ x =>
        induction qq₂ using Quotient.ind with
        | _ y => exact φ.map_mul x y }

end ChoiceFreeCosetQuotient

section ScaleDualAction

/-- Dual scale crossed-product automorphism induced by `scaleChar G K ω`. -/
def scaleDualAction (G K : Type*) {V A : Type*}
    [CommRing K] [Group G] [AddCommGroup V] [Module K V]
    [DistribMulAction G V] [SMulCommClass G K V]
    [Ring A] [StarRing A] [Algebra K A]
    {σ : AlgebraicModularFlow ℤ A}
    (hσK : ∀ (n : ℤ) (k : K) (a : A), σ n (k • a) = k • σ n a)
    (ω : V) (p : scaleNormalizer G K ω) :
    SkewLaurentCrossedProduct A σ ≃+* SkewLaurentCrossedProduct A σ :=
  dualScale hσK (scaleChar G K ω p)

theorem scaleDualAction_mul (G K : Type*) {V A : Type*}
    [CommRing K] [Group G] [AddCommGroup V] [Module K V]
    [DistribMulAction G V] [SMulCommClass G K V]
    [Ring A] [StarRing A] [Algebra K A]
    {σ : AlgebraicModularFlow ℤ A}
    (hσK : ∀ (n : ℤ) (k : K) (a : A), σ n (k • a) = k • σ n a)
    (ω : V) (p q : scaleNormalizer G K ω) (x : SkewLaurentCrossedProduct A σ) :
    scaleDualAction G K hσK ω (p * q) x =
      scaleDualAction G K hσK ω p (scaleDualAction G K hσK ω q x) := by
  change dualScale hσK (scaleChar G K ω (p * q)) x =
    dualScale hσK (scaleChar G K ω p) (dualScale hσK (scaleChar G K ω q) x)
  rw [scaleChar_mul, dualScale_mul]

theorem scaleDualAction_eq_id_of_mem_unitStabilizer (G K : Type*) {V A : Type*}
    [CommRing K] [Group G] [AddCommGroup V] [Module K V]
    [DistribMulAction G V] [SMulCommClass G K V]
    [Ring A] [StarRing A] [Algebra K A]
    {σ : AlgebraicModularFlow ℤ A}
    (hσK : ∀ (n : ℤ) (k : K) (a : A), σ n (k • a) = k • σ n a)
    (ω : V) {p : scaleNormalizer G K ω} (hp : p ∈ unitStabilizer G K ω)
    (x : SkewLaurentCrossedProduct A σ) :
    scaleDualAction G K hσK ω p x = x := by
  have h1 : scaleChar G K ω p = 1 := hp
  change dualScale hσK (scaleChar G K ω p) x = x
  rw [h1, dualScale_one]

theorem conditionalExpectation_scaleDualAction (G K : Type*) {V A : Type*}
    [CommRing K] [Group G] [AddCommGroup V] [Module K V]
    [DistribMulAction G V] [SMulCommClass G K V]
    [Ring A] [StarRing A] [Algebra K A]
    {σ : AlgebraicModularFlow ℤ A}
    (hσK : ∀ (n : ℤ) (k : K) (a : A), σ n (k • a) = k • σ n a)
    (ω : V) (p : scaleNormalizer G K ω) (x : SkewLaurentCrossedProduct A σ) :
    SkewLaurentCrossedProduct.conditionalExpectation σ (scaleDualAction G K hσK ω p x) =
      SkewLaurentCrossedProduct.conditionalExpectation σ x :=
  dualScale_conditionalExpectation hσK (scaleChar G K ω p) x

end ScaleDualAction

end SymplectizationAndScaleDecomposition

-- ============================================================================
-- Part 3: Log-Jacobian, Operatorial Killing & Beltrami/Dilaton Rosetta Synthesis
-- ============================================================================

section RosettaSynthesis

section LogJacobianAndConnesKMS

open InfoGeometry.Modular
open InfoGeometry.Erlangen

/-- Embed a scalar unit `c : Kˣ` into `Aˣ` via `algebraMap K A`. -/
def algUnit (K : Type*) {A : Type*} [CommRing K] [Ring A] [Algebra K A] (c : Kˣ) : Aˣ :=
  Units.map (algebraMap K A).toMonoidHom c

@[simp]
theorem algUnit_val (K : Type*) {A : Type*} [CommRing K] [Ring A] [Algebra K A] (c : Kˣ) :
    ((algUnit K (A := A) c : Aˣ) : A) = algebraMap K A (c : K) :=
  rfl

@[simp]
theorem algUnit_inv_val (K : Type*) {A : Type*} [CommRing K] [Ring A] [Algebra K A] (c : Kˣ) :
    ((algUnit K (A := A) c)⁻¹ : Aˣ).val = algebraMap K A ((c⁻¹ : Kˣ) : K) := by
  have h : (algUnit K (A := A) c)⁻¹ = algUnit K (A := A) c⁻¹ :=
    ((Units.map (algebraMap K A).toMonoidHom).map_inv c).symm
  rw [h, algUnit_val]

/-- On central scalar units `algUnit K c`, `surprisalGen` is strictly additive. -/
theorem surprisalGen_algUnit_add {K A : Type*} [CommRing K] [Ring A] [Algebra K A]
    (D : NoncommutativeRN.NoncommutativeDerivation A) (c₁ c₂ : Kˣ) :
    ErlangenRosettaIntertwining.surprisalGen D (algUnit K (A := A) (c₁ * c₂)) =
      ErlangenRosettaIntertwining.surprisalGen D (algUnit K (A := A) c₁) +
        ErlangenRosettaIntertwining.surprisalGen D (algUnit K (A := A) c₂) := by
  have hm : algUnit K (A := A) (c₁ * c₂) = algUnit K (A := A) c₁ * algUnit K (A := A) c₂ :=
    (Units.map (algebraMap K A).toMonoidHom).map_mul c₁ c₂
  rw [hm, ErlangenRosettaIntertwining.surprisalGen_mul]
  have hcomm :
      ((algUnit K (A := A) c₂)⁻¹ : Aˣ).val *
          ErlangenRosettaIntertwining.surprisalGen D (algUnit K (A := A) c₁) *
          ((algUnit K (A := A) c₂ : Aˣ) : A) =
        ErlangenRosettaIntertwining.surprisalGen D (algUnit K (A := A) c₁) := by
    rw [algUnit_val, ← Algebra.commutes ((c₂ : Kˣ) : K), ← mul_assoc,
      ← algUnit_val K (A := A), Units.mul_inv, one_mul]
  rw [hcomm]

/-- Log-Jacobian cocycle `scaleNormalizer G K ω →* Multiplicative A` induced by `scaleChar`. -/
def logScaleCocycle (G K : Type*) {V A : Type*}
    [CommRing K] [Group G] [AddCommGroup V] [Module K V]
    [DistribMulAction G V] [SMulCommClass G K V]
    [Ring A] [Algebra K A]
    (D : NoncommutativeRN.NoncommutativeDerivation A) (ω : V) :
    scaleNormalizer G K ω →* Multiplicative A where
  toFun p := Multiplicative.ofAdd
    (ErlangenRosettaIntertwining.surprisalGen D (algUnit K (A := A) (scaleChar G K ω p)))
  map_one' := by
    change Multiplicative.ofAdd
      (ErlangenRosettaIntertwining.surprisalGen D (algUnit K (A := A) (scaleChar G K ω 1))) = 1
    rw [scaleChar_one]
    have h1 : algUnit K (A := A) (1 : Kˣ) = 1 :=
      (Units.map (algebraMap K A).toMonoidHom).map_one
    rw [h1, ErlangenRosettaIntertwining.surprisalGen_one]
    rfl
  map_mul' p q := by
    change Multiplicative.ofAdd
      (ErlangenRosettaIntertwining.surprisalGen D (algUnit K (A := A) (scaleChar G K ω (p * q)))) =
      Multiplicative.ofAdd
        (ErlangenRosettaIntertwining.surprisalGen D (algUnit K (A := A) (scaleChar G K ω p)) +
          ErlangenRosettaIntertwining.surprisalGen D (algUnit K (A := A) (scaleChar G K ω q)))
    rw [scaleChar_mul, surprisalGen_algUnit_add]

theorem logScaleCocycle_eq_zero_of_mem_unitStabilizer (G K : Type*) {V A : Type*}
    [CommRing K] [Group G] [AddCommGroup V] [Module K V]
    [DistribMulAction G V] [SMulCommClass G K V]
    [Ring A] [Algebra K A]
    (D : NoncommutativeRN.NoncommutativeDerivation A) (ω : V)
    {p : scaleNormalizer G K ω} (hp : p ∈ unitStabilizer G K ω) :
    Multiplicative.toAdd (logScaleCocycle G K D ω p) = 0 := by
  have h1 : scaleChar G K ω p = 1 := hp
  change ErlangenRosettaIntertwining.surprisalGen D (algUnit K (A := A) (scaleChar G K ω p)) = 0
  rw [h1]
  have hu : algUnit K (A := A) (1 : Kˣ) = 1 :=
    (Units.map (algebraMap K A).toMonoidHom).map_one
  rw [hu, ErlangenRosettaIntertwining.surprisalGen_one]

/-- Unit wrapper for an `AlgebraicConnesCocycle σ` value `c.u t`. -/
def connesCocycleUnit {A : Type*} [Ring A] [StarRing A]
    {σ : AlgebraicModularFlow ℤ A} (c : AlgebraicConnesCocycle σ) (t : ℤ) : Aˣ where
  val := c.u t
  inv := star (c.u t)
  val_inv := c.unitary_left t
  inv_val := c.unitary_right t

/-- First-quantized surprisal cocycle law along an `AlgebraicConnesCocycle σ`. -/
theorem surprisalGen_connesCocycle {A : Type*} [Ring A] [StarRing A]
    {σ : AlgebraicModularFlow ℤ A} (c : AlgebraicConnesCocycle σ)
    (D : NoncommutativeRN.NoncommutativeDerivation A)
    (hDσ : ∀ (s : ℤ) (x : A), D (σ s x) = σ s (D x))
    (s t : ℤ) :
    ErlangenRosettaIntertwining.surprisalGen D (connesCocycleUnit c (s + t)) =
      σ s (star (c.u t)) * ErlangenRosettaIntertwining.surprisalGen D (connesCocycleUnit c s) *
          σ s (c.u t) +
        σ s (ErlangenRosettaIntertwining.surprisalGen D (connesCocycleUnit c t)) := by
  let v : Aˣ := Units.map (σ s).toMonoidHom (connesCocycleUnit c t)
  have hmul : connesCocycleUnit c (s + t) = connesCocycleUnit c s * v := by
    apply Units.ext
    change c.u (s + t) = c.u s * σ s (c.u t)
    exact c.cocycle_id s t
  have hvinv : (v⁻¹ : Aˣ).val = σ s (star (c.u t)) := by
    have hv : v⁻¹ = Units.map (σ s).toMonoidHom (connesCocycleUnit c t)⁻¹ :=
      ((Units.map (σ s).toMonoidHom).map_inv _).symm
    rw [hv]
    rfl
  have hsurp : ErlangenRosettaIntertwining.surprisalGen D v =
      σ s (ErlangenRosettaIntertwining.surprisalGen D (connesCocycleUnit c t)) := by
    dsimp [ErlangenRosettaIntertwining.surprisalGen, NoncommutativeRN.dlogL]
    change -(σ s (star (c.u t)) * D (σ s (c.u t))) =
      σ s (-(star (c.u t) * D (c.u t)))
    rw [hDσ s (c.u t), ← map_mul (σ s), map_neg (σ s)]
  rw [hmul, ErlangenRosettaIntertwining.surprisalGen_mul, hvinv, hsurp]
  rfl

/-- Any `σ 1`-fixed surprisal generator `K = surprisalGen D u` annihilates `adK K` under an
`AlgebraicKMSTrace σ R`. -/
theorem kms_adK_surprisalGen_zero {A R : Type*} [Ring A] [StarRing A] [AddCommGroup R]
    {σ : AlgebraicModularFlow ℤ A} (τ : AlgebraicKMSTrace σ R)
    (D : NoncommutativeRN.NoncommutativeDerivation A) (u : Aˣ)
    (hfix : σ 1 (ErlangenRosettaIntertwining.surprisalGen D u) =
      ErlangenRosettaIntertwining.surprisalGen D u)
    (X : A) :
    τ (DualExponential.adK (ErlangenRosettaIntertwining.surprisalGen D u) X) = 0 := by
  dsimp [DualExponential.adK]
  rw [sub_eq_add_neg, τ.toAddMonoidHom.map_add, τ.toAddMonoidHom.map_neg,
    kms_tracial_on_fixed τ hfix X, add_neg_cancel]

end LogJacobianAndConnesKMS

section StateMetricScalingAndKilling

open InfoGeometry.Modular
open InfoGeometry.Erlangen
open InfoGeometry.OperatorAlgebra

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- Subgroup of `Aut(A) × Rˣ` scaling state `ω` and metric `g` by the same unit factor `c : Rˣ`. -/
def scaledStateMetricSubgroup (ω : A →ₗ[R] R) (g : A →ₗ[R] A →ₗ[R] R) :
    Subgroup ((A ≃ₐ[R] A) × Rˣ) where
  carrier :=
    { p | (∀ a : A, ω (p.1 a) = (p.2 : R) * ω a) ∧
          (∀ x y : A, g (p.1 x) (p.1 y) = (p.2 : R) * g x y) }
  one_mem' := by
    refine ⟨fun a => ?_, fun x y => ?_⟩
    · change ω a = (1 : R) * ω a; rw [one_mul]
    · change g x y = (1 : R) * g x y; rw [one_mul]
  mul_mem' {p q} hp hq := by
    refine ⟨fun a => ?_, fun x y => ?_⟩
    · change ω (p.1 (q.1 a)) = ((p.2 * q.2 : Rˣ) : R) * ω a
      rw [hp.1 (q.1 a), hq.1 a, Units.val_mul, mul_assoc]
    · change g (p.1 (q.1 x)) (p.1 (q.1 y)) = ((p.2 * q.2 : Rˣ) : R) * g x y
      rw [hp.2 (q.1 x) (q.1 y), hq.2 x y, Units.val_mul, mul_assoc]
  inv_mem' {p} hp := by
    refine ⟨fun a => ?_, fun x y => ?_⟩
    · change ω (p.1.symm a) = ((p.2⁻¹ : Rˣ) : R) * ω a
      have h1 := hp.1 (p.1.symm a)
      rw [p.1.apply_symm_apply] at h1
      calc
        ω (p.1.symm a) = 1 * ω (p.1.symm a) := (one_mul _).symm
        _ = (((p.2⁻¹ : Rˣ) : R) * (p.2 : R)) * ω (p.1.symm a) := by
              rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
        _ = ((p.2⁻¹ : Rˣ) : R) * ((p.2 : R) * ω (p.1.symm a)) := mul_assoc _ _ _
        _ = ((p.2⁻¹ : Rˣ) : R) * ω a := by rw [← h1]
    · change g (p.1.symm x) (p.1.symm y) = ((p.2⁻¹ : Rˣ) : R) * g x y
      have h2 := hp.2 (p.1.symm x) (p.1.symm y)
      rw [p.1.apply_symm_apply, p.1.apply_symm_apply] at h2
      calc
        g (p.1.symm x) (p.1.symm y) = 1 * g (p.1.symm x) (p.1.symm y) := (one_mul _).symm
        _ = (((p.2⁻¹ : Rˣ) : R) * (p.2 : R)) * g (p.1.symm x) (p.1.symm y) := by
              rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
        _ = ((p.2⁻¹ : Rˣ) : R) * ((p.2 : R) * g (p.1.symm x) (p.1.symm y)) := mul_assoc _ _ _
        _ = ((p.2⁻¹ : Rˣ) : R) * g x y := by rw [← h2]

/-- Scale character on `scaledStateMetricSubgroup ω g`. -/
def scaledStateMetricChar (ω : A →ₗ[R] R) (g : A →ₗ[R] A →ₗ[R] R) :
    scaledStateMetricSubgroup ω g →* Rˣ :=
  (MonoidHom.snd (A ≃ₐ[R] A) Rˣ).comp (scaledStateMetricSubgroup ω g).subtype

theorem conjDerivation_mem_ncOperatorialKilling_of_scaled
    (ω : A →ₗ[R] R) (g : A →ₗ[R] A →ₗ[R] R)
    {p : (A ≃ₐ[R] A) × Rˣ} (hp : p ∈ scaledStateMetricSubgroup ω g)
    {δ : InfoGeometry.Algebra.NonAssocDerivation.derivations R A}
    (hδ : δ ∈ ncOperatorialKillingLieSubalgebra ω g) :
    conjDerivation p.1 δ ∈ ncOperatorialKillingLieSubalgebra ω g := by
  refine ⟨fun a => ?_, fun x y => ?_⟩
  · change ω (p.1 ((δ : Module.End R A) (p.1.symm a))) = 0
    rw [hp.1 ((δ : Module.End R A) (p.1.symm a)), hδ.1 (p.1.symm a), mul_zero]
  · change g (p.1 ((δ : Module.End R A) (p.1.symm x))) y +
        g x (p.1 ((δ : Module.End R A) (p.1.symm y))) = 0
    calc
      g (p.1 ((δ : Module.End R A) (p.1.symm x))) y +
          g x (p.1 ((δ : Module.End R A) (p.1.symm y))) =
          g (p.1 ((δ : Module.End R A) (p.1.symm x))) (p.1 (p.1.symm y)) +
            g (p.1 (p.1.symm x)) (p.1 ((δ : Module.End R A) (p.1.symm y))) := by
              rw [p.1.apply_symm_apply, p.1.apply_symm_apply]
      _ = (p.2 : R) * g ((δ : Module.End R A) (p.1.symm x)) (p.1.symm y) +
            (p.2 : R) * g (p.1.symm x) ((δ : Module.End R A) (p.1.symm y)) := by
              rw [hp.2, hp.2]
      _ = (p.2 : R) * (g ((δ : Module.End R A) (p.1.symm x)) (p.1.symm y) +
            g (p.1.symm x) ((δ : Module.End R A) (p.1.symm y))) := by
              rw [← mul_add]
      _ = (p.2 : R) * 0 := by rw [hδ.2 (p.1.symm x) (p.1.symm y)]
      _ = 0 := mul_zero _

theorem mem_stateMetricAutomorphismSubgroup_of_mem_ker_scaledStateMetricChar
    (ω : A →ₗ[R] R) (g : A →ₗ[R] A →ₗ[R] R)
    {p : scaledStateMetricSubgroup ω g}
    (hp : p ∈ (scaledStateMetricChar ω g).ker) :
    p.1.1 ∈ stateMetricAutomorphismSubgroup ω g := by
  rw [mem_stateMetricAutomorphismSubgroup_iff]
  change p.1.2 = 1 at hp
  refine ⟨fun a => ?_, fun x y => ?_⟩
  · rw [p.2.1 a, hp, Units.val_one, one_mul]
  · rw [p.2.2 x y, hp, Units.val_one, one_mul]

theorem unitPair_mem_scaledStateMetricSubgroup_iff
    (ω : A →ₗ[R] R) (g : A →ₗ[R] A →ₗ[R] R) (α : A ≃ₐ[R] A) :
    (α, (1 : Rˣ)) ∈ scaledStateMetricSubgroup ω g ↔
      α ∈ stateMetricAutomorphismSubgroup ω g := by
  rw [mem_stateMetricAutomorphismSubgroup_iff]
  constructor
  · intro h
    refine ⟨fun a => ?_, fun x y => ?_⟩
    · have ha := h.1 a
      change ω (α a) = (1 : R) * ω a at ha
      rwa [one_mul] at ha
    · have hxy := h.2 x y
      change g (α x) (α y) = (1 : R) * g x y at hxy
      rwa [one_mul] at hxy
  · intro h
    refine ⟨fun a => ?_, fun x y => ?_⟩
    · change ω (α a) = (1 : R) * ω a
      rw [one_mul, h.1 a]
    · change g (α x) (α y) = (1 : R) * g x y
      rw [one_mul, h.2 x y]

theorem mem_ker_scaledStateMetricChar_iff_stateMetricAutomorphism
    (ω : A →ₗ[R] R) (g : A →ₗ[R] A →ₗ[R] R)
    (hfaith : ∀ c : Rˣ, (∀ a : A, (c : R) * ω a = ω a) →
      (∀ x y : A, (c : R) * g x y = g x y) → c = 1)
    (p : scaledStateMetricSubgroup ω g) :
    p ∈ (scaledStateMetricChar ω g).ker ↔ p.1.1 ∈ stateMetricAutomorphismSubgroup ω g := by
  constructor
  · exact mem_stateMetricAutomorphismSubgroup_of_mem_ker_scaledStateMetricChar ω g
  · intro haut
    rw [mem_stateMetricAutomorphismSubgroup_iff] at haut
    change p.1.2 = 1
    apply hfaith p.1.2
    · intro a; rw [← p.2.1 a, haut.1 a]
    · intro x y; rw [← p.2.2 x y, haut.2 x y]

/-- Action of `(α, c) ∈ scaledStateMetricSubgroup ω g` on `surprisalGen D u`:
automorphism conjugation commutes with `surprisalGen`, while central scalar units shift
additively (and vanish when `D` is `R`-linear). -/
theorem scaledState_surprisalGen_conj
    (α : A ≃ₐ[R] A)
    (D : NoncommutativeRN.NoncommutativeDerivation A) (u : Aˣ) :
    ErlangenRosettaIntertwining.surprisalGen
      (ErlangenRosettaIntertwining.ringEquivConjDerivation α.toRingEquiv D)
      (Units.map α.toMonoidHom u) =
      α (ErlangenRosettaIntertwining.surprisalGen D u) := by
  dsimp [ErlangenRosettaIntertwining.surprisalGen, NoncommutativeRN.dlogL,
    ErlangenRosettaIntertwining.ringEquivConjDerivation]
  have hinv : ((Units.map α.toMonoidHom u)⁻¹ : Aˣ).val = α ((u⁻¹ : Aˣ).val) := by
    have h1 : Units.map α.toMonoidHom u⁻¹ = (Units.map α.toMonoidHom u)⁻¹ :=
      ((Units.map α.toMonoidHom).map_inv u).symm
    rw [← h1]
    rfl
  have hback : α.toRingEquiv.symm ((Units.map α.toMonoidHom u : Aˣ).val) = (u : A) :=
    α.symm_apply_apply (u : A)
  change -(((Units.map α.toMonoidHom u)⁻¹ : Aˣ).val *
      α (D (α.toRingEquiv.symm ((Units.map α.toMonoidHom u : Aˣ).val)))) =
    α (-((u⁻¹ : Aˣ).val * D (u : A)))
  rw [hinv, hback, ← map_mul α, map_neg α]

theorem scaledState_surprisalGen_central_shift
    (D : NoncommutativeRN.NoncommutativeDerivation A) (c : Rˣ) (u : Aˣ) :
    ErlangenRosettaIntertwining.surprisalGen D (algUnit R (A := A) c * u) =
      (u⁻¹ : Aˣ).val *
        ErlangenRosettaIntertwining.surprisalGen D (algUnit R (A := A) c) * (u : A) +
      ErlangenRosettaIntertwining.surprisalGen D u :=
  ErlangenRosettaIntertwining.surprisalGen_mul D (algUnit R (A := A) c) u

theorem scaledState_surprisalGen_central_invariant_of_linear
    (D : NoncommutativeRN.NoncommutativeDerivation A)
    (hDR : ∀ r : R, D (algebraMap R A r) = 0)
    (c : Rˣ) (u : Aˣ) :
    ErlangenRosettaIntertwining.surprisalGen D (algUnit R (A := A) c * u) =
      ErlangenRosettaIntertwining.surprisalGen D u := by
  rw [scaledState_surprisalGen_central_shift]
  have h0 : ErlangenRosettaIntertwining.surprisalGen D (algUnit R (A := A) c) = 0 := by
    dsimp [ErlangenRosettaIntertwining.surprisalGen, NoncommutativeRN.dlogL]
    rw [hDR (c : R), mul_zero, neg_zero]
  rw [h0, mul_zero, zero_mul, zero_add]

end StateMetricScalingAndKilling

section UnimodularBeltramiDilatonParabolic

open InfoGeometry.Erlangen
open InfoGeometry.OperatorAlgebra
open InfoGeometry.OperatorAlgebra.PeirceSpine
open InfoGeometry.OperatorAlgebra.PeirceSpine.SouriauMetriplecticParabolicPoset

section ParabolicRingSection

variable {R : Type*} [CommRing R]

@[instance_reducible]
private def parabolicNsmul (n : ℕ) (X : ParabolicOp R) : ParabolicOp R :=
  ⟨n • X.a00, n • X.a01, n • X.a02,
   n • X.a10, n • X.a11, n • X.a12,
   n • X.a20, n • X.a21, n • X.a22⟩

@[instance_reducible]
private def parabolicZsmul (z : ℤ) (X : ParabolicOp R) : ParabolicOp R :=
  ⟨z • X.a00, z • X.a01, z • X.a02,
   z • X.a10, z • X.a11, z • X.a12,
   z • X.a20, z • X.a21, z • X.a22⟩

@[instance_reducible]
instance parabolicRing : Ring (ParabolicOp R) where
  add := (· + ·)
  add_assoc X Y Z := by ext <;> exact _root_.add_assoc _ _ _
  zero := 0
  zero_add X := by ext <;> exact _root_.zero_add _
  add_zero X := by ext <;> exact _root_.add_zero _
  nsmul := parabolicNsmul
  nsmul_zero X := by ext <;> exact _root_.zero_nsmul _
  nsmul_succ n X := by ext <;> exact _root_.succ_nsmul _ _
  neg := Neg.neg
  zsmul := parabolicZsmul
  zsmul_zero' X := by ext <;> exact _root_.zero_zsmul _
  zsmul_succ' n X := by
    ext <;>
    · change ((n + 1 : ℕ) : ℤ) • _ = (n : ℤ) • _ + _
      rw [Nat.cast_succ, _root_.add_zsmul, _root_.one_zsmul]
  zsmul_neg' n X := by
    ext <;>
    · change (Int.negSucc n : ℤ) • _ = -(((n + 1 : ℕ) : ℤ) • _)
      rw [Int.negSucc_eq, _root_.neg_smul, Nat.cast_succ]
  sub := (· - ·)
  sub_eq_add_neg X Y := by ext <;> exact _root_.sub_eq_add_neg _ _
  neg_add_cancel X := by ext <;> exact _root_.neg_add_cancel _
  add_comm X Y := by ext <;> exact _root_.add_comm _ _
  mul := (· * ·)
  left_distrib X Y Z := by
    ext <;>
    · simp only [ParabolicOp.mul_mk, ParabolicOp.add_mk]
      ring
  right_distrib X Y Z := by
    ext <;>
    · simp only [ParabolicOp.mul_mk, ParabolicOp.add_mk]
      ring
  zero_mul X := by
    ext <;>
    · simp only [ParabolicOp.mul_mk, ParabolicOp.zero_mk]
      ring
  mul_zero X := by
    ext <;>
    · simp only [ParabolicOp.mul_mk, ParabolicOp.zero_mk]
      ring
  mul_assoc X Y Z := by
    ext <;>
    · simp only [ParabolicOp.mul_mk]
      ring
  one := 1
  one_mul X := by
    ext <;>
    · simp only [ParabolicOp.mul_mk, ParabolicOp.one_mk]
      ring
  mul_one X := by
    ext <;>
    · simp only [ParabolicOp.mul_mk, ParabolicOp.one_mk]
      ring
  natCast n := ⟨n, 0, 0, 0, n, 0, 0, 0, n⟩
  natCast_zero := by ext <;> first | exact _root_.Nat.cast_zero | rfl
  natCast_succ n := by
    ext <;> first
      | (change ((n + 1 : ℕ) : R) = (n : R) + 1; exact Nat.cast_succ n)
      | (change (0 : R) = 0 + 0; exact (add_zero 0).symm)
  intCast z := ⟨z, 0, 0, 0, z, 0, 0, 0, z⟩
  intCast_ofNat n := by ext <;> first | exact Int.cast_natCast n | rfl
  intCast_negSucc n := by
    ext <;> first
      | (change (Int.negSucc n : R) = -((n + 1 : ℕ) : R); exact Int.cast_negSucc n)
      | (change (0 : R) = -0; exact neg_zero.symm)

@[instance_reducible]
instance parabolicModule : Module R (ParabolicOp R) where
  smul := ErlangenRosettaIntertwining.parabolicSmul
  one_smul X := by ext <;> exact _root_.one_mul _
  mul_smul r s X := by ext <;> exact _root_.mul_assoc _ _ _
  smul_zero r := by ext <;> exact MulZeroClass.mul_zero _
  smul_add r X Y := by ext <;> exact _root_.mul_add _ _ _
  add_smul r s X := by ext <;> exact _root_.add_mul _ _ _
  zero_smul X := by ext <;> exact MulZeroClass.zero_mul _

@[instance_reducible]
instance parabolicAlgebra : Algebra R (ParabolicOp R) where
  algebraMap :=
    { toFun := fun r => ⟨r, 0, 0, 0, r, 0, 0, 0, r⟩
      map_one' := rfl
      map_mul' := fun r s => by ext <;> simp only [ParabolicOp.mul_mk] <;> ring
      map_zero' := rfl
      map_add' := fun r s => by ext <;> simp only [ParabolicOp.add_mk] <;> ring }
  commutes' r X := by
    ext <;>
    · dsimp only [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
      simp only [ParabolicOp.mul_mk]
      ring
  smul_def' r X := by
    ext <;>
    · change r * _ = _
      dsimp only [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
      simp only [ParabolicOp.mul_mk]
      ring

@[instance_reducible]
instance parabolicStar : Star (ParabolicOp R) where
  star := ErlangenRosettaIntertwining.parabolicTranspose

@[instance_reducible]
instance parabolicStarRing : StarRing (ParabolicOp R) where
  star_involutive X := by ext <;> rfl
  star_mul X Y := by
    ext <;>
    · simp only [star, ErlangenRosettaIntertwining.parabolicTranspose, ParabolicOp.mul_mk]
      ring
  star_add X Y := by ext <;> rfl

variable (R) in
/-- `R`-linear trace functional on `ParabolicOp R`. -/
def parabolicTraceLinearMap : ParabolicOp R →ₗ[R] R where
  toFun := ErlangenRosettaIntertwining.parabolicTrace
  map_add' X Y := by
    dsimp [ErlangenRosettaIntertwining.parabolicTrace]
    ring
  map_smul' r X := by
    dsimp [ErlangenRosettaIntertwining.parabolicTrace]
    change r * X.a00 + r * X.a11 + r * X.a22 = r * (X.a00 + X.a11 + X.a22)
    ring

theorem parabolicTraceLinearMap_mul_comm (X Y : ParabolicOp R) :
    parabolicTraceLinearMap R (X * Y) = parabolicTraceLinearMap R (Y * X) := by
  dsimp [parabolicTraceLinearMap, ErlangenRosettaIntertwining.parabolicTrace]
  change (X * Y).a00 + (X * Y).a11 + (X * Y).a22 = (Y * X).a00 + (Y * X).a11 + (Y * X).a22
  simp only [ParabolicOp.mul_mk]
  ring

theorem parabolic_innerDerivationEnd_mem_ncOperatorialKilling (K : ParabolicOp R) :
    innerDerivationEnd R K ∈
      ncOperatorialKillingLieSubalgebra (parabolicTraceLinearMap R)
        (trMetricOfState (parabolicTraceLinearMap R)) :=
  innerDerivationEnd_mem_ncOperatorialKilling_of_cyclic
    (parabolicTraceLinearMap R) (parabolicTraceLinearMap_mul_comm) K

theorem parabolic_conjAlgEquivOfUnit_mem_stateMetric (u : (ParabolicOp R)ˣ) :
    conjAlgEquivOfUnit R u ∈
      stateMetricAutomorphismSubgroup (parabolicTraceLinearMap R)
        (trMetricOfState (parabolicTraceLinearMap R)) :=
  conjAlgEquivOfUnit_mem_stateMetric_of_cyclic
    (parabolicTraceLinearMap R) (parabolicTraceLinearMap_mul_comm) u

theorem mat2Op_tracelessPart_trace_zero (inv2 : R) (h2 : (2 : R) * inv2 = 1)
    (A : ErlangenRosettaIntertwining.Mat2Op R) :
    ErlangenRosettaIntertwining.Mat2Op.trace
      (ErlangenRosettaIntertwining.Mat2Op.tracelessPart inv2 A) = 0 :=
  ErlangenRosettaIntertwining.Mat2Op.trace_tracelessPart inv2 h2 A

theorem mat2Op_dilatonPart_eq_zero_iff_trace_zero (inv2 : R) (h2 : (2 : R) * inv2 = 1)
    (A : ErlangenRosettaIntertwining.Mat2Op R) :
    ErlangenRosettaIntertwining.Mat2Op.dilatonPart inv2 A = 0 ↔
      ErlangenRosettaIntertwining.Mat2Op.trace A = 0 := by
  constructor
  · intro h
    have htr : ErlangenRosettaIntertwining.Mat2Op.trace
        (ErlangenRosettaIntertwining.Mat2Op.dilatonPart inv2 A) =
        ErlangenRosettaIntertwining.Mat2Op.trace (0 : ErlangenRosettaIntertwining.Mat2Op R) :=
      congrArg ErlangenRosettaIntertwining.Mat2Op.trace h
    rw [ErlangenRosettaIntertwining.Mat2Op.trace_dilatonPart inv2 h2] at htr
    change ErlangenRosettaIntertwining.Mat2Op.trace A = (0 : R) + (0 : R) at htr
    rwa [add_zero] at htr
  · intro h
    ext
    · change inv2 * ErlangenRosettaIntertwining.Mat2Op.trace A * 1 = 0
      rw [h, mul_zero, zero_mul]
    · change inv2 * ErlangenRosettaIntertwining.Mat2Op.trace A * 0 = 0
      rw [mul_zero]
    · change inv2 * ErlangenRosettaIntertwining.Mat2Op.trace A * 0 = 0
      rw [mul_zero]
    · change inv2 * ErlangenRosettaIntertwining.Mat2Op.trace A * 1 = 0
      rw [h, mul_zero, zero_mul]

theorem parabolic_tracelessPart3_trace_zero (inv3 : R) (h3 : (3 : R) * inv3 = 1)
    (A : ParabolicOp R) :
    ErlangenRosettaIntertwining.parabolicTrace
      (ErlangenRosettaIntertwining.tracelessPart3 inv3 A) = 0 :=
  ErlangenRosettaIntertwining.parabolicTrace_tracelessPart3 inv3 h3 A

theorem parabolic_dilatonPart3_eq_zero_iff_trace_zero (inv3 : R) (h3 : (3 : R) * inv3 = 1)
    (A : ParabolicOp R) :
    ErlangenRosettaIntertwining.dilatonPart3 inv3 A = 0 ↔
      ErlangenRosettaIntertwining.parabolicTrace A = 0 := by
  constructor
  · intro h
    have htr : ErlangenRosettaIntertwining.parabolicTrace
        (ErlangenRosettaIntertwining.dilatonPart3 inv3 A) =
        ErlangenRosettaIntertwining.parabolicTrace (0 : ParabolicOp R) :=
      congrArg ErlangenRosettaIntertwining.parabolicTrace h
    rw [ErlangenRosettaIntertwining.parabolicTrace_dilatonPart3 inv3 h3] at htr
    change ErlangenRosettaIntertwining.parabolicTrace A = (0 : R) + (0 : R) + (0 : R) at htr
    rwa [add_zero, add_zero] at htr
  · intro h
    ext <;>
    · change _ = (0 : R)
      dsimp [ErlangenRosettaIntertwining.dilatonPart3,
        ErlangenRosettaIntertwining.parabolicSmul]
      rw [h, mul_zero]
      try exact zero_mul _

end ParabolicRingSection

/-- Beltrami contact-volume square theorem: when `(g, lam ^ 2) ∈ scaleNormalizer G K ω` and
`lam ^ 2 = 1`, it lies in `unitStabilizer G K ω` (`scaleChar = 1`), matching the weight-2
scaling of `contactVolume_scale_weight` for `beltramiShearVec`. -/
theorem beltramiShearVec_contactVolume_unimodular
    (G K : Type*) {V : Type*}
    [CommRing K] [Group G] [AddCommGroup V] [Module K V]
    [DistribMulAction G V] [SMulCommClass G K V]
    (ω : V) (g : G) (lam : Kˣ)
    (hmem : (g, lam ^ 2) ∈ scaleNormalizer G K ω)
    (hsq : lam ^ 2 = 1) :
    (⟨(g, lam ^ 2), hmem⟩ : scaleNormalizer G K ω) ∈ unitStabilizer G K ω ∧
      scaleChar G K ω ⟨(g, lam ^ 2), hmem⟩ = 1 :=
  ⟨hsq, hsq⟩

theorem beltramiShearVec_contactVolume_preserved_of_sq_one
    {R : Type*} [CommRing R] (D : ErlangenRosettaIntertwining.CommDeriv3 R)
    (s c σ lam : R) (hsq : lam ^ 2 = 1)
    (hlam : ∀ i, D.d0 (lam * ErlangenRosettaIntertwining.beltramiShearVec s c σ i) =
        lam * D.d0 (ErlangenRosettaIntertwining.beltramiShearVec s c σ i) ∧
      D.d1 (lam * ErlangenRosettaIntertwining.beltramiShearVec s c σ i) =
        lam * D.d1 (ErlangenRosettaIntertwining.beltramiShearVec s c σ i) ∧
      D.d2 (lam * ErlangenRosettaIntertwining.beltramiShearVec s c σ i) =
        lam * D.d2 (ErlangenRosettaIntertwining.beltramiShearVec s c σ i))
    (u₀ u₁ u₂ : Fin 3 → R) :
    let α := ErlangenRosettaIntertwining.beltramiShearVec s c σ
    ErlangenRosettaIntertwining.oneWedgeTwo3 (fun i => lam * α i)
        (ErlangenRosettaIntertwining.twoFormFromCurl
          (ErlangenRosettaIntertwining.curl3 D (fun i => lam * α i))) u₀ u₁ u₂ =
      ErlangenRosettaIntertwining.oneWedgeTwo3 α
        (ErlangenRosettaIntertwining.twoFormFromCurl
          (ErlangenRosettaIntertwining.curl3 D α)) u₀ u₁ u₂ := by
  have hc := ErlangenRosettaIntertwining.contactVolume_scale_weight D
    (ErlangenRosettaIntertwining.beltramiShearVec s c σ) lam hlam u₀ u₁ u₂
  change ErlangenRosettaIntertwining.oneWedgeTwo3
      (fun i => lam * ErlangenRosettaIntertwining.beltramiShearVec s c σ i)
      (ErlangenRosettaIntertwining.twoFormFromCurl
        (ErlangenRosettaIntertwining.curl3 D
          (fun i => lam * ErlangenRosettaIntertwining.beltramiShearVec s c σ i))) u₀ u₁ u₂ =
    ErlangenRosettaIntertwining.oneWedgeTwo3 (ErlangenRosettaIntertwining.beltramiShearVec s c σ)
      (ErlangenRosettaIntertwining.twoFormFromCurl
        (ErlangenRosettaIntertwining.curl3 D
          (ErlangenRosettaIntertwining.beltramiShearVec s c σ))) u₀ u₁ u₂
  rw [hc.2, hsq, one_mul]

end UnimodularBeltramiDilatonParabolic

end RosettaSynthesis

-- ============================================================================
-- Part 4: Concrete Noncommuting Witnesses (Trap T16, 0 Classical.choice)
-- ============================================================================

section ConcreteNoncommutingWitnesses

section IntMat2CrossedWitness

open SkewLaurentCrossedProduct

theorem intMat2_modularFlow_zLinear (n : ℤ) (k : ℤ) (a : IntMat2) :
    mat2ModularFlow n (k • a) = k • mat2ModularFlow n a :=
  map_zsmul (mat2ModularFlow n) k a

/-- T16 noncommutativity witness inside `SkewLaurentCrossedProduct IntMat2 mat2ModularFlow`. -/
theorem intMat2Crossed_noncomm :
    embedUnitary mat2ModularFlow 1 * embedAlg mat2ModularFlow ⟨matX⟩ ≠
      embedAlg mat2ModularFlow ⟨matX⟩ * embedUnitary mat2ModularFlow 1 := by
  intro h
  rw [covariance] at h
  have h1 := congrArg (fun x => coeff x 1) h
  rw [show (embedAlg mat2ModularFlow (mat2ModularFlow 1 ⟨matX⟩) *
      embedUnitary mat2ModularFlow 1) =
      single mat2ModularFlow 1 (mat2ModularFlow 1 ⟨matX⟩) from by
        change single mat2ModularFlow 0 (mat2ModularFlow 1 ⟨matX⟩) * single mat2ModularFlow 1 1 =
          single mat2ModularFlow 1 (mat2ModularFlow 1 ⟨matX⟩)
        rw [single_mul_single, zero_add, map_one, mul_one],
    show (embedAlg mat2ModularFlow ⟨matX⟩ * embedUnitary mat2ModularFlow 1) =
      single mat2ModularFlow 1 ⟨matX⟩ from by
        change single mat2ModularFlow 0 ⟨matX⟩ * single mat2ModularFlow 1 1 =
          single mat2ModularFlow 1 ⟨matX⟩
        rw [single_mul_single, zero_add, map_one, mul_one],
    coeff_single_self, coeff_single_self] at h1
  exact mat2ModularFlow_nontrivial h1

theorem intMat2DualScale_neg_one_nontrivial :
    dualScale intMat2_modularFlow_zLinear (-1 : ℤˣ) (embedUnitary mat2ModularFlow 1) ≠
      embedUnitary mat2ModularFlow 1 := by
  intro h
  have h1 := congrArg (fun x => coeff x 1) h
  rw [coeff_dualScale, coeff_embedUnitary, ite_eq_left_of_true rfl, zpow_one] at h1
  have h00 := congrArg (fun M : IntMat2 => M.toMatrix 0 0) h1
  change (((-1 : ℤˣ) : ℤ) • (1 : IntMat2)).toMatrix 0 0 = (1 : IntMat2).toMatrix 0 0 at h00
  rw [show ((-1 : ℤˣ) : ℤ) = -1 from rfl, neg_one_zsmul, intMat2_neg_apply, intMat2_one_00] at h00
  omega

theorem intMat2DualScale_neg_one_conditionalExpectation
    (x : SkewLaurentCrossedProduct IntMat2 mat2ModularFlow) :
    conditionalExpectation mat2ModularFlow
      (dualScale intMat2_modularFlow_zLinear (-1 : ℤˣ) x) =
      conditionalExpectation mat2ModularFlow x :=
  dualScale_conditionalExpectation intMat2_modularFlow_zLinear (-1 : ℤˣ) x

/-- `dualScaleStarEquiv` at `-1 : ℤˣ` on `SkewLaurentCrossedProduct IntMat2 mat2ModularFlow`. -/
def intMat2DualScaleNegOneStarEquiv :
    SkewLaurentCrossedProduct IntMat2 mat2ModularFlow ≃⋆+*
      SkewLaurentCrossedProduct IntMat2 mat2ModularFlow :=
  dualScaleStarEquiv_of_selfAdjoint_sq_one intMat2_modularFlow_zLinear (-1 : ℤˣ) rfl (by decide)

theorem intMat2ConnesIso_nontrivial :
    connesCocycleIso mat2InnerCocycle (embedUnitary mat2ModularFlow 1) ≠
      embedUnitary (perturbedFlow mat2InnerCocycle) 1 := by
  intro h
  have h1 := congrArg (fun x => coeff x 1) h
  rw [connesCocycleIso_embedUnitary] at h1
  have hL : coeff (embedAlg (perturbedFlow mat2InnerCocycle) (star (mat2InnerCocycle.u 1)) *
      embedUnitary (perturbedFlow mat2InnerCocycle) 1) 1 = star (mat2InnerCocycle.u 1) := by
    change coeff (single (perturbedFlow mat2InnerCocycle) 0 (star (mat2InnerCocycle.u 1)) *
      single (perturbedFlow mat2InnerCocycle) 1 1) 1 = _
    rw [single_mul_single, zero_add, map_one, mul_one, coeff_single_self]
  rw [hL, coeff_embedUnitary, ite_eq_left_of_true rfl] at h1
  have h2 := congrArg star h1
  rw [star_star, star_one] at h2
  exact mat2InnerCocycle_nontrivial h2

/-- Lift of `mat2KMSTrace` to `SkewLaurentCrossedProduct IntMat2 mat2ModularFlow` via
`conditionalExpectation`. -/
def intMat2KMSTraceCP : SkewLaurentCrossedProduct IntMat2 mat2ModularFlow →+ ℤ :=
  mat2KMSTrace.toAddMonoidHom.comp (conditionalExpectation mat2ModularFlow)

theorem intMat2KMSTraceCP_nontrivial_noncomm :
    intMat2KMSTraceCP (embedAlg mat2ModularFlow ⟨matX⟩ * embedAlg mat2ModularFlow ⟨matY⟩) ≠
      intMat2KMSTraceCP (embedAlg mat2ModularFlow ⟨matY⟩ * embedAlg mat2ModularFlow ⟨matX⟩) := by
  change mat2KMSTrace (conditionalExpectation mat2ModularFlow
      (embedAlg mat2ModularFlow ⟨matX⟩ * embedAlg mat2ModularFlow ⟨matY⟩)) ≠
    mat2KMSTrace (conditionalExpectation mat2ModularFlow
      (embedAlg mat2ModularFlow ⟨matY⟩ * embedAlg mat2ModularFlow ⟨matX⟩))
  rw [← map_mul (embedAlg mat2ModularFlow), ← map_mul (embedAlg mat2ModularFlow),
    conditionalExpectation_embedAlg, conditionalExpectation_embedAlg]
  exact mat2KMSTrace_nontracial

end IntMat2CrossedWitness

section Mat2GL2SymplectizationWitness

open InfoGeometry.OperatorAlgebra

/-- Symplectic area 2-form `u 0 * v 1 - u 1 * v 0` on `Fin 2 → ℤ`. -/
def areaForm2 : (Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ) →ₗ[ℤ] ℤ :=
  LinearMap.mk₂ ℤ (fun u v => u 0 * v 1 - u 1 * v 0)
    (fun u₁ u₂ v => by change (u₁ 0 + u₂ 0) * v 1 - (u₁ 1 + u₂ 1) * v 0 = _; ring)
    (fun c u v => by change (c * u 0) * v 1 - (c * u 1) * v 0 = _; ring)
    (fun u v₁ v₂ => by change u 0 * (v₁ 1 + v₂ 1) - u 1 * (v₁ 0 + v₂ 0) = _; ring)
    (fun c u v => by change u 0 * (c * v 1) - u 1 * (c * v 0) = _; ring)

/-- Action of `Mat2 ℤ` on column vectors `Fin 2 → ℤ`. -/
def mat2ApplyVec (M : Mat2 ℤ) (v : Fin 2 → ℤ) : Fin 2 → ℤ
  | 0 => M.a00 * v 0 + M.a01 * v 1
  | 1 => M.a10 * v 0 + M.a11 * v 1

theorem mat2ApplyVec_one (v : Fin 2 → ℤ) : mat2ApplyVec (1 : Mat2 ℤ) v = v := by
  funext i
  match i with
  | 0 => dsimp [mat2ApplyVec]; change 1 * v 0 + 0 * v 1 = v 0; ring
  | 1 => dsimp [mat2ApplyVec]; change 0 * v 0 + 1 * v 1 = v 1; ring

theorem mat2ApplyVec_mul (M N : Mat2 ℤ) (v : Fin 2 → ℤ) :
    mat2ApplyVec (M * N) v = mat2ApplyVec M (mat2ApplyVec N v) := by
  funext i
  match i with
  | 0 =>
    dsimp [mat2ApplyVec]
    change (M.a00 * N.a00 + M.a01 * N.a10) * v 0 + (M.a00 * N.a01 + M.a01 * N.a11) * v 1 =
      M.a00 * (N.a00 * v 0 + N.a01 * v 1) + M.a01 * (N.a10 * v 0 + N.a11 * v 1)
    ring
  | 1 =>
    dsimp [mat2ApplyVec]
    change (M.a10 * N.a00 + M.a11 * N.a10) * v 0 + (M.a10 * N.a01 + M.a11 * N.a11) * v 1 =
      M.a10 * (N.a00 * v 0 + N.a01 * v 1) + M.a11 * (N.a10 * v 0 + N.a11 * v 1)
    ring

/-- Determinant of `Mat2 ℤ`. -/
def mat2Det (M : Mat2 ℤ) : ℤ := M.a00 * M.a11 - M.a01 * M.a10

theorem mat2Det_mul (M N : Mat2 ℤ) : mat2Det (M * N) = mat2Det M * mat2Det N := by
  dsimp [mat2Det]
  change (M.a00 * N.a00 + M.a01 * N.a10) * (M.a10 * N.a01 + M.a11 * N.a11) -
      (M.a00 * N.a01 + M.a01 * N.a11) * (M.a10 * N.a00 + M.a11 * N.a10) =
    (M.a00 * M.a11 - M.a01 * M.a10) * (N.a00 * N.a11 - N.a01 * N.a10)
  ring

theorem areaForm2_pullback (M : Mat2 ℤ) (u v : Fin 2 → ℤ) :
    areaForm2 (mat2ApplyVec M u) (mat2ApplyVec M v) = mat2Det M * areaForm2 u v := by
  dsimp [areaForm2, mat2ApplyVec, mat2Det]
  ring

@[instance_reducible]
private local instance mat2UnitBilinearAction :
    DistribMulAction (Mat2 ℤ)ˣ ((Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ) →ₗ[ℤ] ℤ) where
  smul M B :=
    LinearMap.mk₂ ℤ (fun u v => B (mat2ApplyVec M⁻¹.val u) (mat2ApplyVec M⁻¹.val v))
      (fun u₁ u₂ v => by
        have hadd : mat2ApplyVec M⁻¹.val (u₁ + u₂) =
            mat2ApplyVec M⁻¹.val u₁ + mat2ApplyVec M⁻¹.val u₂ := by
          funext i; match i with
          | 0 => dsimp [mat2ApplyVec]; ring
          | 1 => dsimp [mat2ApplyVec]; ring
        rw [hadd, B.map_add, LinearMap.add_apply])
      (fun c u v => by
        have hsm : mat2ApplyVec M⁻¹.val (c • u) = c • mat2ApplyVec M⁻¹.val u := by
          funext i; match i with
          | 0 => dsimp [mat2ApplyVec]; change M⁻¹.val.a00 * (c * u 0) + M⁻¹.val.a01 * (c * u 1) =
              c * (M⁻¹.val.a00 * u 0 + M⁻¹.val.a01 * u 1); ring
          | 1 => dsimp [mat2ApplyVec]; change M⁻¹.val.a10 * (c * u 0) + M⁻¹.val.a11 * (c * u 1) =
              c * (M⁻¹.val.a10 * u 0 + M⁻¹.val.a11 * u 1); ring
        rw [hsm, B.map_smul, LinearMap.smul_apply])
      (fun u v₁ v₂ => by
        have hadd : mat2ApplyVec M⁻¹.val (v₁ + v₂) =
            mat2ApplyVec M⁻¹.val v₁ + mat2ApplyVec M⁻¹.val v₂ := by
          funext i; match i with
          | 0 => dsimp [mat2ApplyVec]; ring
          | 1 => dsimp [mat2ApplyVec]; ring
        rw [hadd, (B _).map_add])
      (fun c u v => by
        have hsm : mat2ApplyVec M⁻¹.val (c • v) = c • mat2ApplyVec M⁻¹.val v := by
          funext i; match i with
          | 0 => dsimp [mat2ApplyVec]; change M⁻¹.val.a00 * (c * v 0) + M⁻¹.val.a01 * (c * v 1) =
              c * (M⁻¹.val.a00 * v 0 + M⁻¹.val.a01 * v 1); ring
          | 1 => dsimp [mat2ApplyVec]; change M⁻¹.val.a10 * (c * v 0) + M⁻¹.val.a11 * (c * v 1) =
              c * (M⁻¹.val.a10 * v 0 + M⁻¹.val.a11 * v 1); ring
        rw [hsm, (B _).map_smul])
  one_smul B := by
    apply LinearMap.ext; intro u; apply LinearMap.ext; intro v
    change B (mat2ApplyVec ((1⁻¹ : (Mat2 ℤ)ˣ).val) u)
      (mat2ApplyVec ((1⁻¹ : (Mat2 ℤ)ˣ).val) v) = B u v
    rw [inv_one, Units.val_one, mat2ApplyVec_one, mat2ApplyVec_one]
  mul_smul M N B := by
    apply LinearMap.ext; intro u; apply LinearMap.ext; intro v
    change B (mat2ApplyVec ((M * N)⁻¹.val) u) (mat2ApplyVec ((M * N)⁻¹.val) v) =
      B (mat2ApplyVec N⁻¹.val (mat2ApplyVec M⁻¹.val u))
        (mat2ApplyVec N⁻¹.val (mat2ApplyVec M⁻¹.val v))
    rw [mul_inv_rev, Units.val_mul, mat2ApplyVec_mul, mat2ApplyVec_mul]
  smul_zero M := by
    apply LinearMap.ext; intro u; apply LinearMap.ext; intro v
    rfl
  smul_add M B₁ B₂ := by
    apply LinearMap.ext; intro u; apply LinearMap.ext; intro v
    rfl

private local instance mat2UnitBilinearSMulComm :
    SMulCommClass (Mat2 ℤ)ˣ ℤ ((Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ) →ₗ[ℤ] ℤ) where
  smul_comm M c B := by
    apply LinearMap.ext; intro u; apply LinearMap.ext; intro v
    rfl

theorem mat2Unit_smul_areaForm2 (M : (Mat2 ℤ)ˣ) :
    M • areaForm2 = mat2Det M⁻¹.val • areaForm2 := by
  apply LinearMap.ext; intro u; apply LinearMap.ext; intro v
  change areaForm2 (mat2ApplyVec M⁻¹.val u) (mat2ApplyVec M⁻¹.val v) =
    mat2Det M⁻¹.val * areaForm2 u v
  exact areaForm2_pullback M⁻¹.val u v

theorem mat2ShearW_mem_scaleNormalizer :
    (mat2ShearW, (1 : ℤˣ)) ∈ scaleNormalizer (Mat2 ℤ)ˣ ℤ areaForm2 := by
  rw [mem_scaleNormalizer_iff, mat2Unit_smul_areaForm2]
  have hdet : mat2Det mat2ShearW⁻¹.val = 1 := by decide
  rw [hdet, Units.val_one]

theorem mat2ShearW_mem_unitStabilizer :
    ⟨(mat2ShearW, (1 : ℤˣ)), mat2ShearW_mem_scaleNormalizer⟩ ∈
      unitStabilizer (Mat2 ℤ)ˣ ℤ areaForm2 :=
  rfl

theorem mat2FlipU_mem_scaleNormalizer :
    (mat2FlipU, (-1 : ℤˣ)) ∈ scaleNormalizer (Mat2 ℤ)ˣ ℤ areaForm2 := by
  rw [mem_scaleNormalizer_iff, mat2Unit_smul_areaForm2]
  have hdet : mat2Det mat2FlipU⁻¹.val = -1 := by decide
  rw [hdet]
  rfl

theorem mat2FlipU_scaleChar_ne_one :
    scaleChar (Mat2 ℤ)ˣ ℤ areaForm2 ⟨(mat2FlipU, (-1 : ℤˣ)), mat2FlipU_mem_scaleNormalizer⟩ ≠ 1 := by
  intro h
  have hz := congrArg (fun c : ℤˣ => (c : ℤ)) h
  change (-1 : ℤ) = 1 at hz
  omega

theorem mat2FlipU_not_mem_unitStabilizer :
    ⟨(mat2FlipU, (-1 : ℤˣ)), mat2FlipU_mem_scaleNormalizer⟩ ∉
      unitStabilizer (Mat2 ℤ)ˣ ℤ areaForm2 :=
  mat2FlipU_scaleChar_ne_one

theorem mat2FlipU_sq_mem_unitStabilizer :
    (⟨(mat2FlipU, (-1 : ℤˣ)), mat2FlipU_mem_scaleNormalizer⟩ *
      ⟨(mat2FlipU, (-1 : ℤˣ)), mat2FlipU_mem_scaleNormalizer⟩) ∈
      unitStabilizer (Mat2 ℤ)ˣ ℤ areaForm2 := by
  change ((-1 : ℤˣ) * (-1 : ℤˣ)) = 1
  decide

theorem mat2ScaleNormalizer_noncomm :
    (⟨(mat2FlipU, (-1 : ℤˣ)), mat2FlipU_mem_scaleNormalizer⟩ :
        scaleNormalizer (Mat2 ℤ)ˣ ℤ areaForm2) *
      ⟨(mat2ShearW, (1 : ℤˣ)), mat2ShearW_mem_scaleNormalizer⟩ ≠
    ⟨(mat2ShearW, (1 : ℤˣ)), mat2ShearW_mem_scaleNormalizer⟩ *
      ⟨(mat2FlipU, (-1 : ℤˣ)), mat2FlipU_mem_scaleNormalizer⟩ := by
  intro h
  have hg := congrArg (fun p : scaleNormalizer (Mat2 ℤ)ˣ ℤ areaForm2 => p.1.1) h
  exact mat2FlipU_mul_mat2ShearW_ne hg

end Mat2GL2SymplectizationWitness

section ParabolicOpWitness

open InfoGeometry.Erlangen
open InfoGeometry.OperatorAlgebra
open InfoGeometry.OperatorAlgebra.PeirceSpine
open InfoGeometry.OperatorAlgebra.PeirceSpine.SouriauMetriplecticParabolicPoset
open SkewLaurentCrossedProduct

/-- Traceless Weyl generator `K = diag(1, 0, -1)` in `ParabolicOp ℤ`. -/
def parabolicK : ParabolicOp ℤ := ⟨1, 0, 0, 0, 0, 0, 0, 0, -1⟩

theorem parabolicK_innerDerivationEnd_mem_killing :
    innerDerivationEnd ℤ parabolicK ∈
      ncOperatorialKillingLieSubalgebra (parabolicTraceLinearMap ℤ)
        (trMetricOfState (parabolicTraceLinearMap ℤ)) :=
  parabolic_innerDerivationEnd_mem_ncOperatorialKilling parabolicK

theorem parabolicK_innerDerivationEnd_apply_ne_zero :
    ((innerDerivationEnd ℤ parabolicK).val : Module.End ℤ (ParabolicOp ℤ))
      ErlangenRosettaIntertwining.parabolicOpE01 ≠ 0 := by
  intro h
  have h01 := congrArg ParabolicOp.a01 h
  change (1 : ℤ) = 0 at h01
  omega

/-- Unitary `90°` block rotation in `(ParabolicOp ℤ)ˣ`. -/
def parabolicRotU : (ParabolicOp ℤ)ˣ where
  val := ⟨0, -1, 0, 1, 0, 0, 0, 0, 1⟩
  inv := ⟨0, 1, 0, -1, 0, 0, 0, 0, 1⟩
  val_inv := by ext <;> decide
  inv_val := by ext <;> decide

theorem parabolicRotU_unitary_left :
    (parabolicRotU : ParabolicOp ℤ) * star (parabolicRotU : ParabolicOp ℤ) = 1 := by
  ext <;> decide

theorem parabolicRotU_unitary_right :
    star (parabolicRotU : ParabolicOp ℤ) * (parabolicRotU : ParabolicOp ℤ) = 1 := by
  ext <;> decide

/-- Discrete modular flow on `ParabolicOp ℤ` generated by `parabolicRotU`. -/
def parabolicModularFlow : AlgebraicModularFlow ℤ (ParabolicOp ℤ) :=
  unitaryInnerFlow parabolicRotU parabolicRotU_unitary_left parabolicRotU_unitary_right

/-- T16 noncommutativity witness in `SkewLaurentCrossedProduct (ParabolicOp ℤ) parabolicModularFlow`. -/
theorem parabolicCrossed_noncomm :
    embedUnitary parabolicModularFlow 1 *
        embedAlg parabolicModularFlow ErlangenRosettaIntertwining.parabolicOpE01 ≠
      embedAlg parabolicModularFlow ErlangenRosettaIntertwining.parabolicOpE01 *
        embedUnitary parabolicModularFlow 1 := by
  intro h
  rw [covariance] at h
  have h1 := congrArg (fun x => coeff x 1) h
  rw [show (embedAlg parabolicModularFlow
        (parabolicModularFlow 1 ErlangenRosettaIntertwining.parabolicOpE01) *
        embedUnitary parabolicModularFlow 1) =
      single parabolicModularFlow 1
        (parabolicModularFlow 1 ErlangenRosettaIntertwining.parabolicOpE01) from by
        change single parabolicModularFlow 0 _ * single parabolicModularFlow 1 1 = _
        rw [single_mul_single, zero_add, map_one, mul_one],
    show (embedAlg parabolicModularFlow ErlangenRosettaIntertwining.parabolicOpE01 *
        embedUnitary parabolicModularFlow 1) =
      single parabolicModularFlow 1 ErlangenRosettaIntertwining.parabolicOpE01 from by
        change single parabolicModularFlow 0 _ * single parabolicModularFlow 1 1 = _
        rw [single_mul_single, zero_add, map_one, mul_one],
    coeff_single_self, coeff_single_self] at h1
  have h01 := congrArg ParabolicOp.a01 h1
  change (0 : ℤ) = 1 at h01
  omega

end ParabolicOpWitness

end ConcreteNoncommutingWitnesses

end InfoGeometry.Modular.ConstructiveSymplectizationCrossedProduct
