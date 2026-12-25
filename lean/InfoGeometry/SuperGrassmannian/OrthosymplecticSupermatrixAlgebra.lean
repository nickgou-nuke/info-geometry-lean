/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic
import InfoGeometry.SuperGrassmannian.SuperMetriplecticGrassmannian

set_option autoImplicit false

/-!
# Orthosymplectic $\mathrm{OSp}(2N|2B)$ Supermatrix Algebra & Berezinian Split

This module formalizes the genuine $\mathbb{Z}_2$-graded supermatrix algebra on top of
`InfoGeometry.SuperGrassmannian.SuperMetriplecticGrassmannian` and connects the classical
orthogonal HFB Grassmannian $\mathrm{O}(2N)/\mathrm{U}(N)$ (used by the numerical nuclear solver)
to its $\mathbb{Z}_2$-graded orthosymplectic extension:

1. **Supercommutative Ring Interface & Concrete Exterior Witness (`Grassmann2`)**:
   - `SuperCommRing S`: $\mathbb{Z}_2$-graded ring with even centrality (`even_comm`) and odd
     anticommutativity (`odd_anticomm`).
   - `Grassmann2`: concrete 4-dimensional real exterior algebra $\Lambda(\mathbb{R}^2)$ with
     non-vanishing anticommuting generators `grassmann2Theta1`, `grassmann2Theta2`, canonical
     body homomorphism `grassmann2Body : Grassmann2 →+* ℝ`, and nilpotent soul
     `grassmann2_soul_cube_eq_zero`.

2. **$\mathbb{Z}_2$-Graded Supermatrices, Superbracket, and Graded Jacobi Identity**:
   - `SuperMat α β S := Matrix (α ⊕ β) (α ⊕ β) S` with homogeneous predicates
     `IsEvenSuperMat` and `IsOddSuperMat`, multiplication closure, `superbracket`, and
     the full 8-case derivation Jacobi identity `superbracket_jacobi`.

3. **Supertrace and Cyclic Invariance**:
   - `supertrace X := ∑ i, X (inl i) (inl i) - ∑ j, X (inr j) (inr j)`.
   - Cyclic sign laws `supertrace_mul_even_even`, `supertrace_mul_even_odd`,
     `supertrace_mul_odd_odd`, yielding `supertrace ([X, Y]_s) = 0` in every parity sector.

4. **Orthosymplectic Lie Superalgebra $\mathfrak{osp}(2N|2B)$ & Classical HFB Embedding**:
   - Parity-graded `supertranspose p X` obeying the 4 product transposition laws
     (`supertranspose_mul_even_even`, `_even_odd`, `_odd_even`, `_odd_odd`).
   - `ospMetric N B S = fromBlocks 1 0 0 (sympJ B S)` and `IsOSpLie p X`:
     closed under `superbracket` across even–even, even–odd, and odd–odd sectors.
   - `embedNambu_isOSpLie_iff`: embedding `A : NambuMat N` into the fermionic/bosonic body
     block satisfies `IsOSpLie false` iff `Aᵀ + A = 0` ($\mathfrak{so}(2N)$).

5. **Berezinian Body / Odd Split (`ber2x2`)**:
   - `ber2x2_body_odd_split`: `(a - b * dinv * c) * dinv = (a * dinv) * (1 - oddCorr ainv b dinv c)`.
   - `oddCorr_sq_eq_zero` and unit factorization `(1 - oddCorr) * (1 + oddCorr) = 1`.
   - `grassmann2Body_ber2x2`: body projection equals `a.c0 * dinv.c0`.
-/

namespace InfoGeometry.SuperGrassmannian

open Matrix

-- ============================================================================
-- Section 1: Supercommutative Ring Interface & Concrete Exterior Witness
-- ============================================================================

/-- A $\mathbb{Z}_2$-graded supercommutative ring with even centrality and odd
anticommutativity. -/
class SuperCommRing (S : Type*) extends Ring S where
  IsEven : S → Prop
  IsOdd : S → Prop
  even_zero : IsEven 0
  even_one : IsEven 1
  even_add : ∀ {a b : S}, IsEven a → IsEven b → IsEven (a + b)
  even_neg : ∀ {a : S}, IsEven a → IsEven (-a)
  even_mul_even : ∀ {a b : S}, IsEven a → IsEven b → IsEven (a * b)
  odd_zero : IsOdd 0
  odd_add : ∀ {a b : S}, IsOdd a → IsOdd b → IsOdd (a + b)
  odd_neg : ∀ {a : S}, IsOdd a → IsOdd (-a)
  even_mul_odd : ∀ {a b : S}, IsEven a → IsOdd b → IsOdd (a * b)
  odd_mul_even : ∀ {a b : S}, IsOdd a → IsEven b → IsOdd (a * b)
  odd_mul_odd : ∀ {a b : S}, IsOdd a → IsOdd b → IsEven (a * b)
  even_comm : ∀ {a b : S}, IsEven a → a * b = b * a
  odd_anticomm : ∀ {a b : S}, IsOdd a → IsOdd b → a * b = -(b * a)

export SuperCommRing (IsEven IsOdd)

section SuperCommBasics

variable {S : Type*} [SuperCommRing S]

theorem even_comm_right {a b : S} (hb : IsEven b) : a * b = b * a :=
  (SuperCommRing.even_comm hb).symm

theorem even_sub {a b : S} (ha : IsEven a) (hb : IsEven b) : IsEven (a - b) := by
  rw [sub_eq_add_neg]
  exact SuperCommRing.even_add ha (SuperCommRing.even_neg hb)

theorem odd_sub {a b : S} (ha : IsOdd a) (hb : IsOdd b) : IsOdd (a - b) := by
  rw [sub_eq_add_neg]
  exact SuperCommRing.odd_add ha (SuperCommRing.odd_neg hb)

theorem even_sum {ι : Type*} (s : Finset ι) (f : ι → S) :
    (∀ i ∈ s, IsEven (f i)) → IsEven (∑ i ∈ s, f i) := by
  classical
  refine Finset.induction_on s (fun _ => SuperCommRing.even_zero) ?_
  intro a s ha ih hmem
  rw [Finset.sum_insert ha]
  refine SuperCommRing.even_add (hmem a (Finset.mem_insert_self a s)) ?_
  exact ih fun i hi => hmem i (Finset.mem_insert_of_mem hi)

theorem odd_sum {ι : Type*} (s : Finset ι) (f : ι → S) :
    (∀ i ∈ s, IsOdd (f i)) → IsOdd (∑ i ∈ s, f i) := by
  classical
  refine Finset.induction_on s (fun _ => SuperCommRing.odd_zero) ?_
  intro a s ha ih hmem
  rw [Finset.sum_insert ha]
  refine SuperCommRing.odd_add (hmem a (Finset.mem_insert_self a s)) ?_
  exact ih fun i hi => hmem i (Finset.mem_insert_of_mem hi)

end SuperCommBasics

/-- Purely even `SuperCommRing` instance on `ℝ`. -/
instance : SuperCommRing ℝ where
  IsEven _ := True
  IsOdd x := x = 0
  even_zero := trivial
  even_one := trivial
  even_add _ _ := trivial
  even_neg _ := trivial
  even_mul_even _ _ := trivial
  odd_zero := rfl
  odd_add ha hb := by simp [ha, hb]
  odd_neg ha := by simp [ha]
  even_mul_odd _ hb := by simp [hb]
  odd_mul_even ha _ := by simp [ha]
  odd_mul_odd _ _ := trivial
  even_comm _ := mul_comm _ _
  odd_anticomm ha hb := by simp [ha, hb]

/-- Concrete 4-dimensional real exterior algebra $\Lambda(\mathbb{R}^2)$ with basis
`1, θ₁, θ₂, θ₁∧θ₂`. -/
@[ext]
structure Grassmann2 where
  c0 : ℝ
  c1 : ℝ
  c2 : ℝ
  c12 : ℝ

namespace Grassmann2

def zero : Grassmann2 := ⟨0, 0, 0, 0⟩
def one : Grassmann2 := ⟨1, 0, 0, 0⟩
def add (a b : Grassmann2) : Grassmann2 := ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c12 + b.c12⟩
def neg (a : Grassmann2) : Grassmann2 := ⟨-a.c0, -a.c1, -a.c2, -a.c12⟩
def sub (a b : Grassmann2) : Grassmann2 := ⟨a.c0 - b.c0, a.c1 - b.c1, a.c2 - b.c2, a.c12 - b.c12⟩
def mul (a b : Grassmann2) : Grassmann2 :=
  ⟨a.c0 * b.c0,
   a.c0 * b.c1 + a.c1 * b.c0,
   a.c0 * b.c2 + a.c2 * b.c0,
   a.c0 * b.c12 + a.c12 * b.c0 + a.c1 * b.c2 - a.c2 * b.c1⟩

instance : Zero Grassmann2 := ⟨zero⟩
instance : One Grassmann2 := ⟨one⟩
instance : Add Grassmann2 := ⟨add⟩
instance : Neg Grassmann2 := ⟨neg⟩
instance : Sub Grassmann2 := ⟨sub⟩
instance : Mul Grassmann2 := ⟨mul⟩

@[simp] lemma zero_c0 : (0 : Grassmann2).c0 = 0 := rfl
@[simp] lemma zero_c1 : (0 : Grassmann2).c1 = 0 := rfl
@[simp] lemma zero_c2 : (0 : Grassmann2).c2 = 0 := rfl
@[simp] lemma zero_c12 : (0 : Grassmann2).c12 = 0 := rfl
@[simp] lemma one_c0 : (1 : Grassmann2).c0 = 1 := rfl
@[simp] lemma one_c1 : (1 : Grassmann2).c1 = 0 := rfl
@[simp] lemma one_c2 : (1 : Grassmann2).c2 = 0 := rfl
@[simp] lemma one_c12 : (1 : Grassmann2).c12 = 0 := rfl
@[simp] lemma add_c0 (a b : Grassmann2) : (a + b).c0 = a.c0 + b.c0 := rfl
@[simp] lemma add_c1 (a b : Grassmann2) : (a + b).c1 = a.c1 + b.c1 := rfl
@[simp] lemma add_c2 (a b : Grassmann2) : (a + b).c2 = a.c2 + b.c2 := rfl
@[simp] lemma add_c12 (a b : Grassmann2) : (a + b).c12 = a.c12 + b.c12 := rfl
@[simp] lemma neg_c0 (a : Grassmann2) : (-a).c0 = -a.c0 := rfl
@[simp] lemma neg_c1 (a : Grassmann2) : (-a).c1 = -a.c1 := rfl
@[simp] lemma neg_c2 (a : Grassmann2) : (-a).c2 = -a.c2 := rfl
@[simp] lemma neg_c12 (a : Grassmann2) : (-a).c12 = -a.c12 := rfl
@[simp] lemma sub_c0 (a b : Grassmann2) : (a - b).c0 = a.c0 - b.c0 := rfl
@[simp] lemma sub_c1 (a b : Grassmann2) : (a - b).c1 = a.c1 - b.c1 := rfl
@[simp] lemma sub_c2 (a b : Grassmann2) : (a - b).c2 = a.c2 - b.c2 := rfl
@[simp] lemma sub_c12 (a b : Grassmann2) : (a - b).c12 = a.c12 - b.c12 := rfl
@[simp] lemma mul_c0 (a b : Grassmann2) : (a * b).c0 = a.c0 * b.c0 := rfl
@[simp] lemma mul_c1 (a b : Grassmann2) : (a * b).c1 = a.c0 * b.c1 + a.c1 * b.c0 := rfl
@[simp] lemma mul_c2 (a b : Grassmann2) : (a * b).c2 = a.c0 * b.c2 + a.c2 * b.c0 := rfl
@[simp] lemma mul_c12 (a b : Grassmann2) :
    (a * b).c12 = a.c0 * b.c12 + a.c12 * b.c0 + a.c1 * b.c2 - a.c2 * b.c1 := rfl

instance : Ring Grassmann2 where
  add_assoc := by intros; ext <;> simp <;> ring
  zero_add := by intros; ext <;> simp
  add_zero := by intros; ext <;> simp
  neg_add_cancel := by intros; ext <;> simp
  add_comm := by intros; ext <;> simp <;> ring
  sub_eq_add_neg := by intros; ext <;> simp <;> ring
  mul_assoc := by intros; ext <;> simp <;> ring
  zero_mul := by intros; ext <;> simp
  mul_zero := by intros; ext <;> simp
  one_mul := by intros; ext <;> simp
  mul_one := by intros; ext <;> simp
  left_distrib := by intros; ext <;> simp <;> ring
  right_distrib := by intros; ext <;> simp <;> ring
  nsmul := nsmulRec
  zsmul := zsmulRec
  npow := npowRec

end Grassmann2

instance : SuperCommRing Grassmann2 where
  IsEven x := x.c1 = 0 ∧ x.c2 = 0
  IsOdd x := x.c0 = 0 ∧ x.c12 = 0
  even_zero := ⟨rfl, rfl⟩
  even_one := ⟨rfl, rfl⟩
  even_add ha hb := ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
  even_neg ha := ⟨by simp [ha.1], by simp [ha.2]⟩
  even_mul_even ha hb := ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
  odd_zero := ⟨rfl, rfl⟩
  odd_add ha hb := ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
  odd_neg ha := ⟨by simp [ha.1], by simp [ha.2]⟩
  even_mul_odd ha hb := ⟨by simp [hb.1], by simp [ha.1, ha.2, hb.1, hb.2]⟩
  odd_mul_even ha hb := ⟨by simp [ha.1], by simp [ha.1, ha.2, hb.1, hb.2]⟩
  odd_mul_odd ha hb := ⟨by simp [ha.1, hb.1], by simp [ha.1, hb.1]⟩
  even_comm ha := by
    ext <;> simp [ha.1, ha.2] <;> ring
  odd_anticomm ha hb := by
    ext <;> simp [ha.1, ha.2, hb.1, hb.2] <;> ring

/-- First odd Grassmann generator `θ₁`. -/
def grassmann2Theta1 : Grassmann2 := ⟨0, 1, 0, 0⟩

/-- Second odd Grassmann generator `θ₂`. -/
def grassmann2Theta2 : Grassmann2 := ⟨0, 0, 1, 0⟩

theorem grassmann2Theta1_isOdd : IsOdd grassmann2Theta1 := ⟨rfl, rfl⟩

theorem grassmann2Theta2_isOdd : IsOdd grassmann2Theta2 := ⟨rfl, rfl⟩

/-- Non-vanishing odd exterior wedge witness `θ₁ * θ₂ ≠ 0`. -/
theorem grassmann2_theta1_theta2_ne_zero :
    grassmann2Theta1 * grassmann2Theta2 ≠ 0 := by
  intro h
  have h12 : (grassmann2Theta1 * grassmann2Theta2).c12 = (0 : Grassmann2).c12 :=
    congrArg Grassmann2.c12 h
  simp [grassmann2Theta1, grassmann2Theta2] at h12

/-- Exact odd generator anticommutation `θ₁ * θ₂ = -(θ₂ * θ₁)`. -/
theorem grassmann2_theta1_theta2_anticomm :
    grassmann2Theta1 * grassmann2Theta2 = -(grassmann2Theta2 * grassmann2Theta1) :=
  SuperCommRing.odd_anticomm grassmann2Theta1_isOdd grassmann2Theta2_isOdd

/-- Canonical body projection ring homomorphism `Λ(ℝ²) →+* ℝ`. -/
def grassmann2Body : Grassmann2 →+* ℝ where
  toFun x := x.c0
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] lemma grassmann2Body_apply (x : Grassmann2) : grassmann2Body x = x.c0 := rfl

/-- Every soul element `(x - body(x))` in `Grassmann2` is nilpotent of index `≤ 3`. -/
theorem grassmann2_soul_cube_eq_zero (x : Grassmann2) :
    (x - ⟨x.c0, 0, 0, 0⟩) ^ 3 = 0 := by
  rw [pow_three]
  ext <;> simp <;> ring

theorem grassmann2_odd_sq_eq_zero {x : Grassmann2} (hx : IsOdd x) : x * x = 0 := by
  ext <;> simp [hx.1, hx.2] <;> ring

-- ============================================================================
-- Section 2: Z₂-Graded Supermatrices, Superbracket & Graded Jacobi Identity
-- ============================================================================

section GradedSupermatrices

variable {α β S : Type*} [Fintype α] [Fintype β] [SuperCommRing S]

/-- Block `(α ⊕ β) × (α ⊕ β)` supermatrix over a `SuperCommRing S`. -/
abbrev SuperMat (α β S : Type*) := Matrix (α ⊕ β) (α ⊕ β) S

/-- Parity-`0` (even) supermatrix: diagonal blocks are even, off-diagonal blocks are odd. -/
def IsEvenSuperMat (X : SuperMat α β S) : Prop :=
  (∀ i j, IsEven (X (Sum.inl i) (Sum.inl j))) ∧
  (∀ i j, IsOdd (X (Sum.inl i) (Sum.inr j))) ∧
  (∀ i j, IsOdd (X (Sum.inr i) (Sum.inl j))) ∧
  (∀ i j, IsEven (X (Sum.inr i) (Sum.inr j)))

/-- Parity-`1` (odd) supermatrix: diagonal blocks are odd, off-diagonal blocks are even. -/
def IsOddSuperMat (X : SuperMat α β S) : Prop :=
  (∀ i j, IsOdd (X (Sum.inl i) (Sum.inl j))) ∧
  (∀ i j, IsEven (X (Sum.inl i) (Sum.inr j))) ∧
  (∀ i j, IsEven (X (Sum.inr i) (Sum.inl j))) ∧
  (∀ i j, IsOdd (X (Sum.inr i) (Sum.inr j)))

theorem isEvenSuperMat_zero : IsEvenSuperMat (0 : SuperMat α β S) :=
  ⟨fun _ _ => SuperCommRing.even_zero, fun _ _ => SuperCommRing.odd_zero,
   fun _ _ => SuperCommRing.odd_zero, fun _ _ => SuperCommRing.even_zero⟩

theorem isEvenSuperMat_one [DecidableEq α] [DecidableEq β] : IsEvenSuperMat (1 : SuperMat α β S) := by
  refine ⟨fun i j => ?_, fun _ _ => ?_, fun _ _ => ?_, fun i j => ?_⟩
  · by_cases h : i = j <;> simp [Matrix.one_apply, h, SuperCommRing.even_one, SuperCommRing.even_zero]
  · simp [Matrix.one_apply, SuperCommRing.odd_zero]
  · simp [Matrix.one_apply, SuperCommRing.odd_zero]
  · by_cases h : i = j <;> simp [Matrix.one_apply, h, SuperCommRing.even_one, SuperCommRing.even_zero]

theorem isOddSuperMat_zero : IsOddSuperMat (0 : SuperMat α β S) :=
  ⟨fun _ _ => SuperCommRing.odd_zero, fun _ _ => SuperCommRing.even_zero,
   fun _ _ => SuperCommRing.even_zero, fun _ _ => SuperCommRing.odd_zero⟩

theorem IsEvenSuperMat.add {X Y : SuperMat α β S}
    (hX : IsEvenSuperMat X) (hY : IsEvenSuperMat Y) : IsEvenSuperMat (X + Y) :=
  ⟨fun i j => SuperCommRing.even_add (hX.1 i j) (hY.1 i j),
   fun i j => SuperCommRing.odd_add (hX.2.1 i j) (hY.2.1 i j),
   fun i j => SuperCommRing.odd_add (hX.2.2.1 i j) (hY.2.2.1 i j),
   fun i j => SuperCommRing.even_add (hX.2.2.2 i j) (hY.2.2.2 i j)⟩

theorem IsEvenSuperMat.neg {X : SuperMat α β S} (hX : IsEvenSuperMat X) :
    IsEvenSuperMat (-X) :=
  ⟨fun i j => SuperCommRing.even_neg (hX.1 i j),
   fun i j => SuperCommRing.odd_neg (hX.2.1 i j),
   fun i j => SuperCommRing.odd_neg (hX.2.2.1 i j),
   fun i j => SuperCommRing.even_neg (hX.2.2.2 i j)⟩

theorem IsEvenSuperMat.sub {X Y : SuperMat α β S}
    (hX : IsEvenSuperMat X) (hY : IsEvenSuperMat Y) : IsEvenSuperMat (X - Y) := by
  rw [sub_eq_add_neg]
  exact hX.add hY.neg

theorem IsOddSuperMat.add {X Y : SuperMat α β S}
    (hX : IsOddSuperMat X) (hY : IsOddSuperMat Y) : IsOddSuperMat (X + Y) :=
  ⟨fun i j => SuperCommRing.odd_add (hX.1 i j) (hY.1 i j),
   fun i j => SuperCommRing.even_add (hX.2.1 i j) (hY.2.1 i j),
   fun i j => SuperCommRing.even_add (hX.2.2.1 i j) (hY.2.2.1 i j),
   fun i j => SuperCommRing.odd_add (hX.2.2.2 i j) (hY.2.2.2 i j)⟩

theorem IsOddSuperMat.neg {X : SuperMat α β S} (hX : IsOddSuperMat X) :
    IsOddSuperMat (-X) :=
  ⟨fun i j => SuperCommRing.odd_neg (hX.1 i j),
   fun i j => SuperCommRing.even_neg (hX.2.1 i j),
   fun i j => SuperCommRing.even_neg (hX.2.2.1 i j),
   fun i j => SuperCommRing.odd_neg (hX.2.2.2 i j)⟩

theorem IsOddSuperMat.sub {X Y : SuperMat α β S}
    (hX : IsOddSuperMat X) (hY : IsOddSuperMat Y) : IsOddSuperMat (X - Y) := by
  rw [sub_eq_add_neg]
  exact hX.add hY.neg

theorem IsEvenSuperMat.mul {X Y : SuperMat α β S}
    (hX : IsEvenSuperMat X) (hY : IsEvenSuperMat Y) : IsEvenSuperMat (X * Y) := by
  refine ⟨fun i j => ?_, fun i j => ?_, fun i j => ?_, fun i j => ?_⟩
  · simp only [Matrix.mul_apply, Fintype.sum_sum_type]
    refine SuperCommRing.even_add
      (even_sum Finset.univ _ fun k _ => SuperCommRing.even_mul_even (hX.1 i k) (hY.1 k j))
      (even_sum Finset.univ _ fun k _ => SuperCommRing.odd_mul_odd (hX.2.1 i k) (hY.2.2.1 k j))
  · simp only [Matrix.mul_apply, Fintype.sum_sum_type]
    refine SuperCommRing.odd_add
      (odd_sum Finset.univ _ fun k _ => SuperCommRing.even_mul_odd (hX.1 i k) (hY.2.1 k j))
      (odd_sum Finset.univ _ fun k _ => SuperCommRing.odd_mul_even (hX.2.1 i k) (hY.2.2.2 k j))
  · simp only [Matrix.mul_apply, Fintype.sum_sum_type]
    refine SuperCommRing.odd_add
      (odd_sum Finset.univ _ fun k _ => SuperCommRing.odd_mul_even (hX.2.2.1 i k) (hY.1 k j))
      (odd_sum Finset.univ _ fun k _ => SuperCommRing.even_mul_odd (hX.2.2.2 i k) (hY.2.2.1 k j))
  · simp only [Matrix.mul_apply, Fintype.sum_sum_type]
    refine SuperCommRing.even_add
      (even_sum Finset.univ _ fun k _ => SuperCommRing.odd_mul_odd (hX.2.2.1 i k) (hY.2.1 k j))
      (even_sum Finset.univ _ fun k _ => SuperCommRing.even_mul_even (hX.2.2.2 i k) (hY.2.2.2 k j))

theorem IsEvenSuperMat.mul_odd {X Y : SuperMat α β S}
    (hX : IsEvenSuperMat X) (hY : IsOddSuperMat Y) : IsOddSuperMat (X * Y) := by
  refine ⟨fun i j => ?_, fun i j => ?_, fun i j => ?_, fun i j => ?_⟩
  · simp only [Matrix.mul_apply, Fintype.sum_sum_type]
    refine SuperCommRing.odd_add
      (odd_sum Finset.univ _ fun k _ => SuperCommRing.even_mul_odd (hX.1 i k) (hY.1 k j))
      (odd_sum Finset.univ _ fun k _ => SuperCommRing.odd_mul_even (hX.2.1 i k) (hY.2.2.1 k j))
  · simp only [Matrix.mul_apply, Fintype.sum_sum_type]
    refine SuperCommRing.even_add
      (even_sum Finset.univ _ fun k _ => SuperCommRing.even_mul_even (hX.1 i k) (hY.2.1 k j))
      (even_sum Finset.univ _ fun k _ => SuperCommRing.odd_mul_odd (hX.2.1 i k) (hY.2.2.2 k j))
  · simp only [Matrix.mul_apply, Fintype.sum_sum_type]
    refine SuperCommRing.even_add
      (even_sum Finset.univ _ fun k _ => SuperCommRing.odd_mul_odd (hX.2.2.1 i k) (hY.1 k j))
      (even_sum Finset.univ _ fun k _ => SuperCommRing.even_mul_even (hX.2.2.2 i k) (hY.2.2.1 k j))
  · simp only [Matrix.mul_apply, Fintype.sum_sum_type]
    refine SuperCommRing.odd_add
      (odd_sum Finset.univ _ fun k _ => SuperCommRing.odd_mul_even (hX.2.2.1 i k) (hY.2.1 k j))
      (odd_sum Finset.univ _ fun k _ => SuperCommRing.even_mul_odd (hX.2.2.2 i k) (hY.2.2.2 k j))

theorem IsOddSuperMat.mul_even {X Y : SuperMat α β S}
    (hX : IsOddSuperMat X) (hY : IsEvenSuperMat Y) : IsOddSuperMat (X * Y) := by
  refine ⟨fun i j => ?_, fun i j => ?_, fun i j => ?_, fun i j => ?_⟩
  · simp only [Matrix.mul_apply, Fintype.sum_sum_type]
    refine SuperCommRing.odd_add
      (odd_sum Finset.univ _ fun k _ => SuperCommRing.odd_mul_even (hX.1 i k) (hY.1 k j))
      (odd_sum Finset.univ _ fun k _ => SuperCommRing.even_mul_odd (hX.2.1 i k) (hY.2.2.1 k j))
  · simp only [Matrix.mul_apply, Fintype.sum_sum_type]
    refine SuperCommRing.even_add
      (even_sum Finset.univ _ fun k _ => SuperCommRing.odd_mul_odd (hX.1 i k) (hY.2.1 k j))
      (even_sum Finset.univ _ fun k _ => SuperCommRing.even_mul_even (hX.2.1 i k) (hY.2.2.2 k j))
  · simp only [Matrix.mul_apply, Fintype.sum_sum_type]
    refine SuperCommRing.even_add
      (even_sum Finset.univ _ fun k _ => SuperCommRing.even_mul_even (hX.2.2.1 i k) (hY.1 k j))
      (even_sum Finset.univ _ fun k _ => SuperCommRing.odd_mul_odd (hX.2.2.2 i k) (hY.2.2.1 k j))
  · simp only [Matrix.mul_apply, Fintype.sum_sum_type]
    refine SuperCommRing.odd_add
      (odd_sum Finset.univ _ fun k _ => SuperCommRing.even_mul_odd (hX.2.2.1 i k) (hY.2.1 k j))
      (odd_sum Finset.univ _ fun k _ => SuperCommRing.odd_mul_even (hX.2.2.2 i k) (hY.2.2.2 k j))

theorem IsOddSuperMat.mul_odd {X Y : SuperMat α β S}
    (hX : IsOddSuperMat X) (hY : IsOddSuperMat Y) : IsEvenSuperMat (X * Y) := by
  refine ⟨fun i j => ?_, fun i j => ?_, fun i j => ?_, fun i j => ?_⟩
  · simp only [Matrix.mul_apply, Fintype.sum_sum_type]
    refine SuperCommRing.even_add
      (even_sum Finset.univ _ fun k _ => SuperCommRing.odd_mul_odd (hX.1 i k) (hY.1 k j))
      (even_sum Finset.univ _ fun k _ => SuperCommRing.even_mul_even (hX.2.1 i k) (hY.2.2.1 k j))
  · simp only [Matrix.mul_apply, Fintype.sum_sum_type]
    refine SuperCommRing.odd_add
      (odd_sum Finset.univ _ fun k _ => SuperCommRing.odd_mul_even (hX.1 i k) (hY.2.1 k j))
      (odd_sum Finset.univ _ fun k _ => SuperCommRing.even_mul_odd (hX.2.1 i k) (hY.2.2.2 k j))
  · simp only [Matrix.mul_apply, Fintype.sum_sum_type]
    refine SuperCommRing.odd_add
      (odd_sum Finset.univ _ fun k _ => SuperCommRing.even_mul_odd (hX.2.2.1 i k) (hY.1 k j))
      (odd_sum Finset.univ _ fun k _ => SuperCommRing.odd_mul_even (hX.2.2.2 i k) (hY.2.2.1 k j))
  · simp only [Matrix.mul_apply, Fintype.sum_sum_type]
    refine SuperCommRing.even_add
      (even_sum Finset.univ _ fun k _ => SuperCommRing.even_mul_even (hX.2.2.1 i k) (hY.2.1 k j))
      (even_sum Finset.univ _ fun k _ => SuperCommRing.odd_mul_odd (hX.2.2.2 i k) (hY.2.2.2 k j))

/-- Parity-graded superbracket `[X, Y]_s = X Y - (-1)^{pq} Y X`. -/
def superbracket (p q : Bool) (X Y : SuperMat α β S) : SuperMat α β S :=
  if p && q then X * Y + Y * X else X * Y - Y * X

theorem superbracket_even_even (X Y : SuperMat α β S) :
    superbracket false false X Y = X * Y - Y * X := rfl

theorem superbracket_even_odd (X Y : SuperMat α β S) :
    superbracket false true X Y = X * Y - Y * X := rfl

theorem superbracket_odd_odd (X Y : SuperMat α β S) :
    superbracket true true X Y = X * Y + Y * X := rfl

theorem superbracket_antisymm (p q : Bool) (X Y : SuperMat α β S) :
    superbracket p q X Y =
      if p && q then superbracket q p Y X else -superbracket q p Y X := by
  cases p <;> cases q <;> simp [superbracket, add_comm]

/-- Full $\mathbb{Z}_2$-graded Jacobi identity in derivation form across all 8 parity sectors. -/
theorem superbracket_jacobi (p q r : Bool) (X Y Z : SuperMat α β S) :
    superbracket p (Bool.xor q r) X (superbracket q r Y Z) =
      superbracket (Bool.xor p q) r (superbracket p q X Y) Z +
        (if p && q then -superbracket q (Bool.xor p r) Y (superbracket p r X Z)
         else superbracket q (Bool.xor p r) Y (superbracket p r X Z)) := by
  cases p <;> cases q <;> cases r <;> simp [superbracket] <;> noncomm_ring

end GradedSupermatrices

-- ============================================================================
-- Section 3: Supertrace and Cyclic Invariance
-- ============================================================================

section Supertrace

variable {α β S : Type*} [Fintype α] [Fintype β] [SuperCommRing S]

/-- Parity-dependent supertrace `str_p(X) := Tr(X₀₀) - (-1)^p Tr(X₁₁)` on block
`(α ⊕ β) × (α ⊕ β)` supermatrices (`p = false` for standard even supertrace,
`p = true` for odd matrices over a Grassmann ring `S`). -/
def gradedSupertrace (p : Bool) (X : SuperMat α β S) : S :=
  if p then
    (∑ i : α, X (Sum.inl i) (Sum.inl i)) + (∑ j : β, X (Sum.inr j) (Sum.inr j))
  else
    (∑ i : α, X (Sum.inl i) (Sum.inl i)) - (∑ j : β, X (Sum.inr j) (Sum.inr j))

/-- Standard supertrace `str(X) := Tr(X₀₀) - Tr(X₁₁)` (`gradedSupertrace false X`). -/
def supertrace (X : SuperMat α β S) : S :=
  gradedSupertrace false X

theorem gradedSupertrace_add (p : Bool) (X Y : SuperMat α β S) :
    gradedSupertrace p (X + Y) = gradedSupertrace p X + gradedSupertrace p Y := by
  cases p <;> unfold gradedSupertrace <;> simp only [↓reduceIte, Bool.false_eq_true,
    Matrix.add_apply, Finset.sum_add_distrib] <;> abel

theorem gradedSupertrace_sub (p : Bool) (X Y : SuperMat α β S) :
    gradedSupertrace p (X - Y) = gradedSupertrace p X - gradedSupertrace p Y := by
  cases p <;> unfold gradedSupertrace <;> simp only [↓reduceIte, Bool.false_eq_true,
    Matrix.sub_apply, Finset.sum_sub_distrib] <;> abel

theorem supertrace_add (X Y : SuperMat α β S) :
    supertrace (X + Y) = supertrace X + supertrace Y :=
  gradedSupertrace_add false X Y

theorem supertrace_neg (X : SuperMat α β S) :
    supertrace (-X) = -supertrace X := by
  unfold supertrace gradedSupertrace
  simp only [Bool.false_eq_true, ↓reduceIte, Matrix.neg_apply, Finset.sum_neg_distrib]
  abel

theorem supertrace_sub (X Y : SuperMat α β S) :
    supertrace (X - Y) = supertrace X - supertrace Y :=
  gradedSupertrace_sub false X Y

private theorem supertrace_mul_expand (X Y : SuperMat α β S) :
    supertrace (X * Y) =
      ((∑ i : α, ∑ k : α, X (Sum.inl i) (Sum.inl k) * Y (Sum.inl k) (Sum.inl i)) +
       (∑ i : α, ∑ j : β, X (Sum.inl i) (Sum.inr j) * Y (Sum.inr j) (Sum.inl i))) -
      ((∑ j : β, ∑ i : α, X (Sum.inr j) (Sum.inl i) * Y (Sum.inl i) (Sum.inr j)) +
       (∑ j : β, ∑ k : β, X (Sum.inr j) (Sum.inr k) * Y (Sum.inr k) (Sum.inr j))) := by
  unfold supertrace gradedSupertrace
  simp only [Bool.false_eq_true, ↓reduceIte, Matrix.mul_apply, Fintype.sum_sum_type,
    Finset.sum_add_distrib]

private theorem gradedSupertrace_true_mul_expand (X Y : SuperMat α β S) :
    gradedSupertrace true (X * Y) =
      ((∑ i : α, ∑ k : α, X (Sum.inl i) (Sum.inl k) * Y (Sum.inl k) (Sum.inl i)) +
       (∑ i : α, ∑ j : β, X (Sum.inl i) (Sum.inr j) * Y (Sum.inr j) (Sum.inl i))) +
      ((∑ j : β, ∑ i : α, X (Sum.inr j) (Sum.inl i) * Y (Sum.inl i) (Sum.inr j)) +
       (∑ j : β, ∑ k : β, X (Sum.inr j) (Sum.inr k) * Y (Sum.inr k) (Sum.inr j))) := by
  unfold gradedSupertrace
  simp only [↓reduceIte, Matrix.mul_apply, Fintype.sum_sum_type, Finset.sum_add_distrib]

/-- Cyclic invariance for two even supermatrices: `str(X Y) = str(Y X)`. -/
theorem supertrace_mul_even_even {X Y : SuperMat α β S}
    (hX : IsEvenSuperMat X) (hY : IsEvenSuperMat Y) :
    supertrace (X * Y) = supertrace (Y * X) := by
  rw [supertrace_mul_expand X Y, supertrace_mul_expand Y X]
  have h1 : (∑ i : α, ∑ k : α, X (Sum.inl i) (Sum.inl k) * Y (Sum.inl k) (Sum.inl i)) =
      (∑ k : α, ∑ i : α, Y (Sum.inl k) (Sum.inl i) * X (Sum.inl i) (Sum.inl k)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
    exact SuperCommRing.even_comm (hX.1 i k)
  have h2 : (∑ i : α, ∑ j : β, X (Sum.inl i) (Sum.inr j) * Y (Sum.inr j) (Sum.inl i)) =
      -(∑ j : β, ∑ i : α, Y (Sum.inr j) (Sum.inl i) * X (Sum.inl i) (Sum.inr j)) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact SuperCommRing.odd_anticomm (hX.2.1 i j) (hY.2.2.1 j i)
  have h3 : (∑ j : β, ∑ i : α, X (Sum.inr j) (Sum.inl i) * Y (Sum.inl i) (Sum.inr j)) =
      -(∑ i : α, ∑ j : β, Y (Sum.inl i) (Sum.inr j) * X (Sum.inr j) (Sum.inl i)) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact SuperCommRing.odd_anticomm (hX.2.2.1 j i) (hY.2.1 i j)
  have h4 : (∑ j : β, ∑ k : β, X (Sum.inr j) (Sum.inr k) * Y (Sum.inr k) (Sum.inr j)) =
      (∑ k : β, ∑ j : β, Y (Sum.inr k) (Sum.inr j) * X (Sum.inr j) (Sum.inr k)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
    exact SuperCommRing.even_comm (hX.2.2.2 j k)
  rw [h1, h2, h3, h4]
  abel

/-- Cyclic invariance for even times odd supermatrices under the odd supertrace
`gradedSupertrace true`: `str₁(X Y) = str₁(Y X)`. -/
theorem gradedSupertrace_mul_even_odd {X Y : SuperMat α β S}
    (hX : IsEvenSuperMat X) (hY : IsOddSuperMat Y) :
    gradedSupertrace true (X * Y) = gradedSupertrace true (Y * X) := by
  rw [gradedSupertrace_true_mul_expand X Y, gradedSupertrace_true_mul_expand Y X]
  have h1 : (∑ i : α, ∑ k : α, X (Sum.inl i) (Sum.inl k) * Y (Sum.inl k) (Sum.inl i)) =
      (∑ k : α, ∑ i : α, Y (Sum.inl k) (Sum.inl i) * X (Sum.inl i) (Sum.inl k)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
    exact SuperCommRing.even_comm (hX.1 i k)
  have h2 : (∑ i : α, ∑ j : β, X (Sum.inl i) (Sum.inr j) * Y (Sum.inr j) (Sum.inl i)) =
      (∑ j : β, ∑ i : α, Y (Sum.inr j) (Sum.inl i) * X (Sum.inl i) (Sum.inr j)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    exact even_comm_right (hY.2.2.1 j i)
  have h3 : (∑ j : β, ∑ i : α, X (Sum.inr j) (Sum.inl i) * Y (Sum.inl i) (Sum.inr j)) =
      (∑ i : α, ∑ j : β, Y (Sum.inl i) (Sum.inr j) * X (Sum.inr j) (Sum.inl i)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    exact even_comm_right (hY.2.1 i j)
  have h4 : (∑ j : β, ∑ k : β, X (Sum.inr j) (Sum.inr k) * Y (Sum.inr k) (Sum.inr j)) =
      (∑ k : β, ∑ j : β, Y (Sum.inr k) (Sum.inr j) * X (Sum.inr j) (Sum.inr k)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
    exact SuperCommRing.even_comm (hX.2.2.2 j k)
  rw [h1, h2, h3, h4]
  abel

/-- Graded cyclic sign law for two odd supermatrices: `str(X Y) = -str(Y X)`. -/
theorem supertrace_mul_odd_odd {X Y : SuperMat α β S}
    (hX : IsOddSuperMat X) (hY : IsOddSuperMat Y) :
    supertrace (X * Y) = -supertrace (Y * X) := by
  rw [supertrace_mul_expand X Y, supertrace_mul_expand Y X]
  have h1 : (∑ i : α, ∑ k : α, X (Sum.inl i) (Sum.inl k) * Y (Sum.inl k) (Sum.inl i)) =
      -(∑ k : α, ∑ i : α, Y (Sum.inl k) (Sum.inl i) * X (Sum.inl i) (Sum.inl k)) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact SuperCommRing.odd_anticomm (hX.1 i k) (hY.1 k i)
  have h2 : (∑ i : α, ∑ j : β, X (Sum.inl i) (Sum.inr j) * Y (Sum.inr j) (Sum.inl i)) =
      (∑ j : β, ∑ i : α, Y (Sum.inr j) (Sum.inl i) * X (Sum.inl i) (Sum.inr j)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    exact SuperCommRing.even_comm (hX.2.1 i j)
  have h3 : (∑ j : β, ∑ i : α, X (Sum.inr j) (Sum.inl i) * Y (Sum.inl i) (Sum.inr j)) =
      (∑ i : α, ∑ j : β, Y (Sum.inl i) (Sum.inr j) * X (Sum.inr j) (Sum.inl i)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    exact SuperCommRing.even_comm (hX.2.2.1 j i)
  have h4 : (∑ j : β, ∑ k : β, X (Sum.inr j) (Sum.inr k) * Y (Sum.inr k) (Sum.inr j)) =
      -(∑ k : β, ∑ j : β, Y (Sum.inr k) (Sum.inr j) * X (Sum.inr j) (Sum.inr k)) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact SuperCommRing.odd_anticomm (hX.2.2.2 j k) (hY.2.2.2 k j)
  rw [h1, h2, h3, h4]
  abel

theorem supertrace_superbracket_even_even {X Y : SuperMat α β S}
    (hX : IsEvenSuperMat X) (hY : IsEvenSuperMat Y) :
    supertrace (superbracket false false X Y) = 0 := by
  rw [superbracket_even_even, supertrace_sub, supertrace_mul_even_even hX hY, sub_self]

theorem gradedSupertrace_superbracket_even_odd {X Y : SuperMat α β S}
    (hX : IsEvenSuperMat X) (hY : IsOddSuperMat Y) :
    gradedSupertrace true (superbracket false true X Y) = 0 := by
  rw [superbracket_even_odd, gradedSupertrace_sub, gradedSupertrace_mul_even_odd hX hY, sub_self]

theorem supertrace_superbracket_odd_odd {X Y : SuperMat α β S}
    (hX : IsOddSuperMat X) (hY : IsOddSuperMat Y) :
    supertrace (superbracket true true X Y) = 0 := by
  rw [superbracket_odd_odd, supertrace_add, supertrace_mul_odd_odd hX hY, neg_add_cancel]

end Supertrace

-- ============================================================================
-- Section 4: Orthosymplectic Lie Superalgebra osp(2N|2B) & HFB Embedding
-- ============================================================================

section Orthosymplectic

/-- Parity-graded supertranspose `X^{st,p}` (`p = false` even, `p = true` odd). -/
def supertranspose {α β S : Type*} [Ring S] (p : Bool) (X : SuperMat α β S) :
    SuperMat α β S :=
  Matrix.of fun r c => match r, c with
    | Sum.inl i, Sum.inl j => X (Sum.inl j) (Sum.inl i)
    | Sum.inl i, Sum.inr j => if p then -(X (Sum.inr j) (Sum.inl i)) else X (Sum.inr j) (Sum.inl i)
    | Sum.inr i, Sum.inl j => if p then X (Sum.inl j) (Sum.inr i) else -(X (Sum.inl j) (Sum.inr i))
    | Sum.inr i, Sum.inr j => X (Sum.inr j) (Sum.inr i)

@[simp] theorem supertranspose_add {α β S : Type*} [Ring S] (p : Bool) (X Y : SuperMat α β S) :
    supertranspose p (X + Y) = supertranspose p X + supertranspose p Y := by
  ext r c
  rcases r with i | i <;> rcases c with j | j <;> simp [supertranspose] <;> cases p <;> simp <;> abel

@[simp] theorem supertranspose_neg {α β S : Type*} [Ring S] (p : Bool) (X : SuperMat α β S) :
    supertranspose p (-X) = -supertranspose p X := by
  ext r c
  rcases r with i | i <;> rcases c with j | j <;> simp [supertranspose] <;> cases p <;> simp

@[simp] theorem supertranspose_sub {α β S : Type*} [Ring S] (p : Bool) (X Y : SuperMat α β S) :
    supertranspose p (X - Y) = supertranspose p X - supertranspose p Y := by
  ext r c
  rcases r with i | i <;> rcases c with j | j <;> simp [supertranspose] <;> cases p <;> simp <;> abel

section SupertransposeMul

variable {α β S : Type*} [Fintype α] [Fintype β] [SuperCommRing S]

theorem supertranspose_mul_even_even {X Y : SuperMat α β S}
    (hX : IsEvenSuperMat X) (hY : IsEvenSuperMat Y) :
    supertranspose false (X * Y) = supertranspose false Y * supertranspose false X := by
  ext r c
  rcases r with i | i <;> rcases c with j | j <;>
    simp only [supertranspose, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_sum_type,
      Bool.false_eq_true, ↓reduceIte]
  · refine congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun k _ => SuperCommRing.even_comm (hX.1 j k))
      (Finset.sum_congr rfl fun k _ => ?_)
    rw [SuperCommRing.odd_anticomm (hX.2.1 j k) (hY.2.2.1 k i), ← mul_neg]
  · refine congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun k _ => even_comm_right (hY.1 k i))
      (Finset.sum_congr rfl fun k _ => SuperCommRing.even_comm (hX.2.2.2 j k))
  · rw [neg_add, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
    refine congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun k _ => ?_)
      (Finset.sum_congr rfl fun k _ => ?_)
    · rw [SuperCommRing.even_comm (hX.1 j k), neg_mul]
    · rw [even_comm_right (hY.2.2.2 k i), mul_neg]
  · refine congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun k _ => ?_)
      (Finset.sum_congr rfl fun k _ => SuperCommRing.even_comm (hX.2.2.2 j k))
    rw [SuperCommRing.odd_anticomm (hX.2.2.1 j k) (hY.2.1 k i), neg_mul]

theorem supertranspose_mul_even_odd {X Y : SuperMat α β S}
    (hX : IsEvenSuperMat X) (hY : IsOddSuperMat Y) :
    supertranspose true (X * Y) = supertranspose true Y * supertranspose false X := by
  ext r c
  rcases r with i | i <;> rcases c with j | j <;>
    simp only [supertranspose, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_sum_type,
      Bool.false_eq_true, ↓reduceIte]
  · refine congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun k _ => SuperCommRing.even_comm (hX.1 j k))
      (Finset.sum_congr rfl fun k _ => ?_)
    rw [even_comm_right (hY.2.2.1 k i), neg_mul, mul_neg, neg_neg]
  · rw [neg_add, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
    refine congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun k _ => ?_)
      (Finset.sum_congr rfl fun k _ => ?_)
    · rw [SuperCommRing.odd_anticomm (hX.2.2.1 j k) (hY.1 k i), neg_neg]
    · rw [SuperCommRing.even_comm (hX.2.2.2 j k), neg_mul]
  · refine congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun k _ => SuperCommRing.even_comm (hX.1 j k))
      (Finset.sum_congr rfl fun k _ => ?_)
    rw [SuperCommRing.odd_anticomm (hX.2.1 j k) (hY.2.2.2 k i), mul_neg]
  · refine congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun k _ => even_comm_right (hY.2.1 k i))
      (Finset.sum_congr rfl fun k _ => SuperCommRing.even_comm (hX.2.2.2 j k))

theorem supertranspose_mul_odd_even {X Y : SuperMat α β S}
    (hX : IsOddSuperMat X) (hY : IsEvenSuperMat Y) :
    supertranspose true (X * Y) = supertranspose false Y * supertranspose true X := by
  ext r c
  rcases r with i | i <;> rcases c with j | j <;>
    simp only [supertranspose, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_sum_type,
      Bool.false_eq_true, ↓reduceIte]
  · refine congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun k _ => even_comm_right (hY.1 k i))
      (Finset.sum_congr rfl fun k _ => SuperCommRing.even_comm (hX.2.1 j k))
  · rw [neg_add, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
    refine congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun k _ => ?_)
      (Finset.sum_congr rfl fun k _ => ?_)
    · rw [even_comm_right (hY.1 k i), mul_neg]
    · rw [SuperCommRing.odd_anticomm (hX.2.2.2 j k) (hY.2.2.1 k i), neg_neg]
  · refine congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun k _ => ?_)
      (Finset.sum_congr rfl fun k _ => SuperCommRing.even_comm (hX.2.1 j k))
    rw [SuperCommRing.odd_anticomm (hX.1 j k) (hY.2.1 k i), neg_mul]
  · refine congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun k _ => ?_)
      (Finset.sum_congr rfl fun k _ => even_comm_right (hY.2.2.2 k i))
    rw [SuperCommRing.even_comm (hX.2.2.1 j k), neg_mul, mul_neg, neg_neg]

theorem supertranspose_mul_odd_odd {X Y : SuperMat α β S}
    (hX : IsOddSuperMat X) (hY : IsOddSuperMat Y) :
    supertranspose false (X * Y) = -(supertranspose true Y * supertranspose true X) := by
  ext r c
  rcases r with i | i <;> rcases c with j | j <;>
    simp only [supertranspose, Matrix.of_apply, Matrix.neg_apply, Matrix.mul_apply,
      Fintype.sum_sum_type, Bool.false_eq_true, ↓reduceIte]
  · rw [neg_add, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
    refine congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun k _ => SuperCommRing.odd_anticomm (hX.1 j k) (hY.1 k i))
      (Finset.sum_congr rfl fun k _ => ?_)
    rw [SuperCommRing.even_comm (hX.2.1 j k), neg_mul, neg_neg]
  · rw [neg_add, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
    refine congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun k _ => ?_)
      (Finset.sum_congr rfl fun k _ => ?_)
    · rw [SuperCommRing.even_comm (hX.2.2.1 j k), mul_neg, neg_neg]
    · rw [even_comm_right (hY.2.2.1 k i), neg_mul, neg_neg]
  · refine congrArg Neg.neg (congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun k _ => even_comm_right (hY.2.1 k i))
      (Finset.sum_congr rfl fun k _ => SuperCommRing.even_comm (hX.2.1 j k)))
  · rw [neg_add, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
    refine congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun k _ => ?_)
      (Finset.sum_congr rfl fun k _ => SuperCommRing.odd_anticomm (hX.2.2.2 j k) (hY.2.2.2 k i))
    rw [even_comm_right (hY.2.1 k i), mul_neg, neg_neg]

end SupertransposeMul

/-- Canonical `2B × 2B` standard symplectic form `J_B = [[0, I], [-I, 0]]`. -/
def sympJ (B : ℕ) (S : Type*) [Ring S] : Matrix (Fin B ⊕ Fin B) (Fin B ⊕ Fin B) S :=
  Matrix.fromBlocks 0 1 (-1) 0

/-- Canonical orthosymplectic bilinear metric `G_{N,B} = diag(I_{2N}, J_B)`. -/
def ospMetric (N B : ℕ) (S : Type*) [Ring S] :
    SuperMat (Fin N ⊕ Fin N) (Fin B ⊕ Fin B) S :=
  Matrix.fromBlocks 1 0 0 (sympJ B S)

/-- Membership condition for the orthosymplectic Lie superalgebra $\mathfrak{osp}(2N|2B)$:
`X^{st,p} * G + G * X = 0`. -/
def IsOSpLie {N B : ℕ} {S : Type*} [Ring S] (p : Bool)
    (X : SuperMat (Fin N ⊕ Fin N) (Fin B ⊕ Fin B) S) : Prop :=
  supertranspose p X * ospMetric N B S + ospMetric N B S * X = 0

section OSpClosure

variable {N B : ℕ} {S : Type*} [SuperCommRing S]

theorem isOSpLie_superbracket_even_even {X Y : SuperMat (Fin N ⊕ Fin N) (Fin B ⊕ Fin B) S}
    (hXe : IsEvenSuperMat X) (hYe : IsEvenSuperMat Y)
    (hX : IsOSpLie false X) (hY : IsOSpLie false Y) :
    IsOSpLie false (superbracket false false X Y) := by
  unfold IsOSpLie at hX hY ⊢
  set G := ospMetric N B S
  have hXG : supertranspose false X * G = -G * X := by
    have h := eq_neg_of_add_eq_zero_left hX
    simpa [neg_mul] using h
  have hYG : supertranspose false Y * G = -G * Y := by
    have h := eq_neg_of_add_eq_zero_left hY
    simpa [neg_mul] using h
  rw [superbracket_even_even, supertranspose_sub,
    supertranspose_mul_even_even hXe hYe, supertranspose_mul_even_even hYe hXe]
  calc
    (supertranspose false Y * supertranspose false X -
        supertranspose false X * supertranspose false Y) * G + G * (X * Y - Y * X)
      = supertranspose false Y * (supertranspose false X * G) -
          supertranspose false X * (supertranspose false Y * G) + G * X * Y - G * Y * X := by
          noncomm_ring
    _ = supertranspose false Y * (-G * X) -
          supertranspose false X * (-G * Y) + G * X * Y - G * Y * X := by
          rw [hXG, hYG]
    _ = -(supertranspose false Y * G) * X + (supertranspose false X * G) * Y +
          G * X * Y - G * Y * X := by
          noncomm_ring
    _ = -(-G * Y) * X + (-G * X) * Y + G * X * Y - G * Y * X := by
          rw [hYG, hXG]
    _ = 0 := by noncomm_ring

theorem isOSpLie_superbracket_even_odd {X Y : SuperMat (Fin N ⊕ Fin N) (Fin B ⊕ Fin B) S}
    (hXe : IsEvenSuperMat X) (hYo : IsOddSuperMat Y)
    (hX : IsOSpLie false X) (hY : IsOSpLie true Y) :
    IsOSpLie true (superbracket false true X Y) := by
  unfold IsOSpLie at hX hY ⊢
  set G := ospMetric N B S
  have hXG : supertranspose false X * G = -G * X := by
    have h := eq_neg_of_add_eq_zero_left hX
    simpa [neg_mul] using h
  have hYG : supertranspose true Y * G = -G * Y := by
    have h := eq_neg_of_add_eq_zero_left hY
    simpa [neg_mul] using h
  rw [superbracket_even_odd, supertranspose_sub,
    supertranspose_mul_even_odd hXe hYo, supertranspose_mul_odd_even hYo hXe]
  calc
    (supertranspose true Y * supertranspose false X -
        supertranspose false X * supertranspose true Y) * G + G * (X * Y - Y * X)
      = supertranspose true Y * (supertranspose false X * G) -
          supertranspose false X * (supertranspose true Y * G) + G * X * Y - G * Y * X := by
          noncomm_ring
    _ = supertranspose true Y * (-G * X) -
          supertranspose false X * (-G * Y) + G * X * Y - G * Y * X := by
          rw [hXG, hYG]
    _ = -(supertranspose true Y * G) * X + (supertranspose false X * G) * Y +
          G * X * Y - G * Y * X := by
          noncomm_ring
    _ = -(-G * Y) * X + (-G * X) * Y + G * X * Y - G * Y * X := by
          rw [hYG, hXG]
    _ = 0 := by noncomm_ring

theorem isOSpLie_superbracket_odd_odd {X Y : SuperMat (Fin N ⊕ Fin N) (Fin B ⊕ Fin B) S}
    (hXo : IsOddSuperMat X) (hYo : IsOddSuperMat Y)
    (hX : IsOSpLie true X) (hY : IsOSpLie true Y) :
    IsOSpLie false (superbracket true true X Y) := by
  unfold IsOSpLie at hX hY ⊢
  set G := ospMetric N B S
  have hXG : supertranspose true X * G = -G * X := by
    have h := eq_neg_of_add_eq_zero_left hX
    simpa [neg_mul] using h
  have hYG : supertranspose true Y * G = -G * Y := by
    have h := eq_neg_of_add_eq_zero_left hY
    simpa [neg_mul] using h
  rw [superbracket_odd_odd, supertranspose_add,
    supertranspose_mul_odd_odd hXo hYo, supertranspose_mul_odd_odd hYo hXo]
  calc
    (-(supertranspose true Y * supertranspose true X) +
        -(supertranspose true X * supertranspose true Y)) * G + G * (X * Y + Y * X)
      = -(supertranspose true Y * (supertranspose true X * G)) -
          supertranspose true X * (supertranspose true Y * G) + G * X * Y + G * Y * X := by
          noncomm_ring
    _ = -(supertranspose true Y * (-G * X)) -
          supertranspose true X * (-G * Y) + G * X * Y + G * Y * X := by
          rw [hXG, hYG]
    _ = (supertranspose true Y * G) * X + (supertranspose true X * G) * Y +
          G * X * Y + G * Y * X := by
          noncomm_ring
    _ = (-G * Y) * X + (-G * X) * Y + G * X * Y + G * Y * X := by
          rw [hYG, hXG]
    _ = 0 := by noncomm_ring

end OSpClosure

/-- Classical HFB Nambu matrix embedding into the fermionic block of `osp(2N|2B)`. -/
def embedNambuOSp {N B : ℕ} (A : NambuMat N) :
    SuperMat (Fin N ⊕ Fin N) (Fin B ⊕ Fin B) ℝ :=
  Matrix.fromBlocks A 0 0 0

/-- **Classical HFB Embedding Theorem**: A real Nambu generator `A : NambuMat N` embedded in
`osp(2N|2B)` lies in the even Lie algebra `IsOSpLie false` if and only if `Aᵀ + A = 0`
(the exact Lie algebra $\mathfrak{so}(2N)$ of the classical HFB Grassmannian $\mathrm{O}(2N)/\mathrm{U}(N)$). -/
theorem embedNambu_isOSpLie_iff {N B : ℕ} (A : NambuMat N) :
    IsOSpLie false (embedNambuOSp (B := B) A) ↔ Aᵀ + A = 0 := by
  unfold IsOSpLie embedNambuOSp ospMetric
  have hst : supertranspose false (Matrix.fromBlocks A (0 : Matrix (Fin N ⊕ Fin N) (Fin B ⊕ Fin B) ℝ) 0 0) =
      Matrix.fromBlocks Aᵀ 0 0 0 := by
    ext r c
    rcases r with i | i <;> rcases c with j | j <;> simp [supertranspose]
  rw [hst, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add]
  simp only [Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero]
  constructor
  · intro h
    ext i j
    have hij := congrFun (congrFun h (Sum.inl i)) (Sum.inl j)
    simpa using hij
  · intro h
    rw [h]
    ext r c
    rcases r with i | i <;> rcases c with j | j <;> simp

end Orthosymplectic

-- ============================================================================
-- Section 5: Berezinian Body / Odd Split
-- ============================================================================

section BerezinianSplit

variable {S : Type*} [SuperCommRing S]

/-- `2×2` Berezinian formula `(a - b * d⁻¹ * c) * d⁻¹` via Schur complement. -/
def ber2x2 (a b c dinv : S) : S :=
  (a - b * dinv * c) * dinv

/-- Nilpotent odd Berezinian correction `a⁻¹ * b * d⁻¹ * c`. -/
def oddCorr (ainv b dinv c : S) : S :=
  ainv * b * dinv * c

/-- **Berezinian Body / Odd Split**:
`Ber([[a, b], [c, d]]) = (a * d⁻¹) * (1 - a⁻¹ * b * d⁻¹ * c)` using only even centrality
and Schur complement inversion. -/
theorem ber2x2_body_odd_split {a b c dinv ainv : S}
    (ha : IsEven a) (hdinv : IsEven dinv)
    (haa : a * ainv = 1) :
    ber2x2 a b c dinv = (a * dinv) * (1 - oddCorr ainv b dinv c) := by
  unfold ber2x2 oddCorr
  have hcomm1 : (b * dinv * c) * dinv = dinv * (b * dinv * c) :=
    even_comm_right hdinv
  have hcomm2 : a * dinv * (ainv * b * dinv * c) = dinv * (a * ainv * b * dinv * c) := by
    calc
      a * dinv * (ainv * b * dinv * c)
        = (dinv * a) * (ainv * b * dinv * c) := by rw [SuperCommRing.even_comm ha]
      _ = dinv * (a * ainv * b * dinv * c) := by noncomm_ring
  calc
    (a - b * dinv * c) * dinv
      = a * dinv - (b * dinv * c) * dinv := by rw [sub_mul]
    _ = a * dinv - dinv * (b * dinv * c) := by rw [hcomm1]
    _ = a * dinv - dinv * ((1 : S) * b * dinv * c) := by simp
    _ = a * dinv - dinv * (a * ainv * b * dinv * c) := by rw [haa]
    _ = a * dinv - a * dinv * (ainv * b * dinv * c) := by rw [← hcomm2]
    _ = (a * dinv) * (1 - ainv * b * dinv * c) := by rw [mul_sub, mul_one]

/-- Nilpotent even Berezinian correction `oddCorr = a⁻¹ * b * d⁻¹ * c` is square-zero
(`oddCorr² = 0`) whenever odd squares vanish. -/
theorem oddCorr_sq_eq_zero {ainv b dinv c : S}
    (hainv : IsEven ainv) (hdinv : IsEven dinv)
    (hb : IsOdd b) (hc : IsOdd c)
    (hodd_sq : ∀ x : S, IsOdd x → x * x = 0) :
    oddCorr ainv b dinv c * oddCorr ainv b dinv c = 0 := by
  unfold oddCorr
  have hbb : b * b = 0 := hodd_sq b hb
  have hcb : c * b = -(b * c) := SuperCommRing.odd_anticomm hc hb
  have hbd : dinv * b = b * dinv := SuperCommRing.even_comm hdinv
  have hca : c * ainv = ainv * c := even_comm_right hainv
  calc
    (ainv * b * dinv * c) * (ainv * b * dinv * c)
      = ainv * (b * dinv) * (c * ainv) * b * dinv * c := by noncomm_ring
    _ = ainv * (dinv * b) * (ainv * c) * b * dinv * c := by rw [hbd, hca]
    _ = ainv * dinv * (b * ainv) * (c * b) * dinv * c := by noncomm_ring
    _ = ainv * dinv * (ainv * b) * (-(b * c)) * dinv * c := by
        rw [even_comm_right hainv, hcb]
    _ = -(ainv * dinv * ainv * (b * b) * c * dinv * c) := by noncomm_ring
    _ = -(ainv * dinv * ainv * 0 * c * dinv * c) := by rw [hbb]
    _ = 0 := by noncomm_ring

/-- Exact unit factorization `(1 - oddCorr) * (1 + oddCorr) = 1` of the odd Berezinian
factor. -/
theorem ber2x2_odd_factor_unit {ainv b dinv c : S}
    (hainv : IsEven ainv) (hdinv : IsEven dinv)
    (hb : IsOdd b) (hc : IsOdd c)
    (hodd_sq : ∀ x : S, IsOdd x → x * x = 0) :
    (1 - oddCorr ainv b dinv c) * (1 + oddCorr ainv b dinv c) = 1 := by
  have hsq := oddCorr_sq_eq_zero hainv hdinv hb hc hodd_sq
  calc
    (1 - oddCorr ainv b dinv c) * (1 + oddCorr ainv b dinv c)
      = 1 - oddCorr ainv b dinv c * oddCorr ainv b dinv c := by noncomm_ring
    _ = 1 - 0 := by rw [hsq]
    _ = 1 := sub_zero 1

/-- Over `Grassmann2`, the body projection of `ber2x2` equals the scalar ratio `a.c0 * dinv.c0`. -/
theorem grassmann2Body_ber2x2 {a b c dinv : Grassmann2}
    (hb : IsOdd b) (hc : IsOdd c) :
    grassmann2Body (ber2x2 a b c dinv) = a.c0 * dinv.c0 := by
  simp [ber2x2, hb.1, hc.1]

end BerezinianSplit

end InfoGeometry.SuperGrassmannian
