/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Star.Basic
public import Mathlib.Algebra.Star.BigOperators
public import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing

@[expose] public section

/-!
# Recursive Peirce Slicing, Multi-Graded Tensor Tower & Martingale of Peirce Pinchings

Purely noncommutative, representation-free formalization over arbitrary associative rings
`[Ring A]` and `*`-rings `[Ring A] [StarRing A]` unifying:

1. **Finite Orthogonal Peirce Partitions (`PeircePartition`)**:
   A finite family of projections `P.proj : ι → A` satisfying `P.proj i * P.proj i = P.proj i`,
   `i ≠ j → P.proj i * P.proj j = 0`, and `∑ i, P.proj i = 1`.
2. **Recursive Product Refinement (`PeircePartition.refine`)**:
   Given commuting partitions `P` (`ι`) and `Q` (`κ`), `P.refine Q` forms a refined orthogonal
   Peirce partition on `ι × κ` whose marginals recover `P` and `Q`.
3. **Bratteli / Tower Martingale of Peirce Pinchings (`PeircePartition.pinch`)**:
   `P.pinch X := ∑ i, P.proj i * X * P.proj i` is a unital idempotent conditional expectation
   whose fixed-point subalgebra equals the commutant of `{P.proj i}`. Whenever `Q` refines `P`
   (`Refines P Q`), the conditional-expectation martingale laws hold unconditionally:
   `Q.pinch (P.pinch X) = Q.pinch X` and `P.pinch (Q.pinch X) = Q.pinch X`.
4. **Multi-Graded Tensor Blocks & 3-Part Peirce → 5-Grading (`Fin 3`)**:
   `P.peirceBlock i j X := P.proj i * X * P.proj j` gives the graded tensor algebra rules, and
   for `ι = Fin 3`, `grade5 P k X` realizes the Kantor–Koecher–Tits 5-grading
   `𝔤₋₂ ⊕ 𝔤₋₁ ⊕ 𝔤₀ ⊕ 𝔤₊₁ ⊕ 𝔤₊₂` with `grade5 P 0 X = P.pinch X`.
5. **Krein-Self-Adjoint Pinching & Cyclic Trace Conditional Expectation**:
   Under an indefinite Krein symmetry `η * η = 1`, `star η = η`, Krein-self-adjoint partitions
   commute with `kreinAdj η`, while any cyclic additive functional `τ` satisfies
   `τ (P.pinch X) = τ X` and `τ (P.pinch X * Y) = τ (X * P.pinch Y)`.
6. **Central Idempotent CRT Specialization**:
   When every `P.proj i` is central (abstracting Chinese Remainder Theorem ring splittings
   `ℤ / M ℤ ≅ ∏_r e_r (ℤ / M ℤ)`), `P.pinch X = X` and multiplication splits independently
   across every modular slice.
-/

namespace InfoGeometry.OperatorAlgebra.RecursivePeirceTower

section GeneralRing

variable {A : Type*} [Ring A]

/-- A finite complete orthogonal Peirce partition of unity in a noncommutative ring `A`. -/
structure PeircePartition (A : Type*) [Ring A] (ι : Type*) [Fintype ι] [DecidableEq ι] where
  proj : ι → A
  idem : ∀ i, proj i * proj i = proj i
  orthog : ∀ {i j}, i ≠ j → proj i * proj j = 0
  complete : ∑ i : ι, proj i = 1

namespace PeircePartition

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

lemma mul_eq_ite (P : PeircePartition A ι) (i j : ι) :
    P.proj i * P.proj j = if i = j then P.proj i else 0 := by
  by_cases h : i = j
  · subst h
    simp [P.idem]
  · simp [h, P.orthog h]

/-- Recursive slicing of `P` by a commuting Peirce partition `Q` yields a partition on `ι × κ`. -/
def refine (P : PeircePartition A ι) (Q : PeircePartition A κ)
    (hcomm : ∀ i j, P.proj i * Q.proj j = Q.proj j * P.proj i) :
    PeircePartition A (ι × κ) where
  proj p := P.proj p.1 * Q.proj p.2
  idem p := by
    calc
      (P.proj p.1 * Q.proj p.2) * (P.proj p.1 * Q.proj p.2)
          = P.proj p.1 * (Q.proj p.2 * P.proj p.1) * Q.proj p.2 := by noncomm_ring
      _ = (P.proj p.1 * P.proj p.1) * (Q.proj p.2 * Q.proj p.2) := by
          rw [← hcomm p.1 p.2]
          noncomm_ring
      _ = P.proj p.1 * Q.proj p.2 := by rw [P.idem, Q.idem]
  orthog {p q} hpq := by
    have h1 : (P.proj p.1 * Q.proj p.2) * (P.proj q.1 * Q.proj q.2) =
        (P.proj p.1 * P.proj q.1) * (Q.proj p.2 * Q.proj q.2) := by
      calc
        (P.proj p.1 * Q.proj p.2) * (P.proj q.1 * Q.proj q.2)
            = P.proj p.1 * (Q.proj p.2 * P.proj q.1) * Q.proj q.2 := by noncomm_ring
        _ = (P.proj p.1 * P.proj q.1) * (Q.proj p.2 * Q.proj q.2) := by
            rw [← hcomm q.1 p.2]
            noncomm_ring
    rw [h1]
    by_cases hfst : p.1 = q.1
    · have hsnd : p.2 ≠ q.2 := fun hs => hpq (Prod.ext hfst hs)
      rw [Q.orthog hsnd, mul_zero]
    · rw [P.orthog hfst, zero_mul]
  complete := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, Q.complete, mul_one, P.complete]

@[simp]
lemma refine_sum_right (P : PeircePartition A ι) (Q : PeircePartition A κ)
    (hcomm : ∀ i j, P.proj i * Q.proj j = Q.proj j * P.proj i) (i : ι) :
    ∑ j : κ, (P.refine Q hcomm).proj (i, j) = P.proj i := by
  simp [refine, ← Finset.mul_sum, Q.complete]

@[simp]
lemma refine_sum_left (P : PeircePartition A ι) (Q : PeircePartition A κ)
    (hcomm : ∀ i j, P.proj i * Q.proj j = Q.proj j * P.proj i) (j : κ) :
    ∑ i : ι, (P.refine Q hcomm).proj (i, j) = Q.proj j := by
  simp [refine, ← Finset.sum_mul, P.complete]

/-- Peirce pinching / conditional expectation: erases all off-diagonal coherences between slices. -/
def pinch (P : PeircePartition A ι) (X : A) : A :=
  ∑ i : ι, P.proj i * X * P.proj i

@[simp]
lemma pinch_one (P : PeircePartition A ι) : P.pinch 1 = 1 := by
  unfold pinch
  simp_rw [mul_one, P.idem]
  exact P.complete

lemma pinch_add (P : PeircePartition A ι) (X Y : A) :
    P.pinch (X + Y) = P.pinch X + P.pinch Y := by
  unfold pinch
  simp only [mul_add, add_mul, Finset.sum_add_distrib]

@[simp]
lemma pinch_zero (P : PeircePartition A ι) : P.pinch 0 = 0 := by
  simp [pinch]

lemma proj_mul_pinch (P : PeircePartition A ι) (i : ι) (X : A) :
    P.proj i * P.pinch X = P.proj i * X * P.proj i := by
  unfold pinch
  rw [Finset.mul_sum]
  rw [Finset.sum_eq_single i]
  · rw [← mul_assoc, ← mul_assoc, P.idem]
  · intro j _ hj
    rw [← mul_assoc, ← mul_assoc, P.orthog hj.symm, zero_mul, zero_mul]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

lemma pinch_mul_proj (P : PeircePartition A ι) (i : ι) (X : A) :
    P.pinch X * P.proj i = P.proj i * X * P.proj i := by
  unfold pinch
  rw [Finset.sum_mul]
  rw [Finset.sum_eq_single i]
  · rw [mul_assoc, mul_assoc, P.idem, ← mul_assoc]
  · intro j _ hj
    rw [mul_assoc, P.orthog hj, mul_zero]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

lemma proj_comm_pinch (P : PeircePartition A ι) (i : ι) (X : A) :
    P.proj i * P.pinch X = P.pinch X * P.proj i := by
  rw [P.proj_mul_pinch, P.pinch_mul_proj]

@[simp]
theorem pinch_idem (P : PeircePartition A ι) (X : A) :
    P.pinch (P.pinch X) = P.pinch X := by
  change ∑ i : ι, P.proj i * P.pinch X * P.proj i = ∑ i : ι, P.proj i * X * P.proj i
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [P.proj_mul_pinch, mul_assoc, P.idem]

theorem pinch_eq_self_iff_comm (P : PeircePartition A ι) (X : A) :
    P.pinch X = X ↔ ∀ i, P.proj i * X = X * P.proj i := by
  constructor
  · intro h i
    rw [← h]
    exact P.proj_comm_pinch i X
  · intro h
    unfold pinch
    have hsum : (∑ i : ι, P.proj i * X * P.proj i) = ∑ i : ι, P.proj i * X := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_assoc, ← h i, ← mul_assoc, P.idem]
    rw [hsum, ← Finset.sum_mul, P.complete, one_mul]

/-- Refinement relation along a tower: every fine projector `Q.proj j` sits inside a coarse
projector `P.proj (parent j)`. -/
structure Refines (P : PeircePartition A ι) (Q : PeircePartition A κ) where
  parent : κ → ι
  absorb_left : ∀ j, P.proj (parent j) * Q.proj j = Q.proj j
  absorb_right : ∀ j, Q.proj j * P.proj (parent j) = Q.proj j

lemma refines_proj_orthog {P : PeircePartition A ι} {Q : PeircePartition A κ}
    (hR : Refines P Q) {i : ι} {j : κ} (hne : hR.parent j ≠ i) :
    P.proj i * Q.proj j = 0 ∧ Q.proj j * P.proj i = 0 := by
  constructor
  · calc
      P.proj i * Q.proj j = P.proj i * (P.proj (hR.parent j) * Q.proj j) := by
          rw [hR.absorb_left]
      _ = (P.proj i * P.proj (hR.parent j)) * Q.proj j := by rw [← mul_assoc]
      _ = 0 := by rw [P.orthog hne.symm, zero_mul]
  · calc
      Q.proj j * P.proj i = (Q.proj j * P.proj (hR.parent j)) * P.proj i := by
          rw [hR.absorb_right]
      _ = Q.proj j * (P.proj (hR.parent j) * P.proj i) := by rw [mul_assoc]
      _ = 0 := by rw [P.orthog hne, mul_zero]

/-- Product refinement `P.refine Q` refines `P` along the first factor. -/
def refines_refine_left (P : PeircePartition A ι) (Q : PeircePartition A κ)
    (hcomm : ∀ i j, P.proj i * Q.proj j = Q.proj j * P.proj i) :
    Refines P (P.refine Q hcomm) where
  parent p := p.1
  absorb_left p := by
    simp [refine, ← mul_assoc, P.idem]
  absorb_right p := by
    dsimp [refine]
    rw [mul_assoc, ← hcomm p.1 p.2, ← mul_assoc, P.idem]

/-- Product refinement `P.refine Q` refines `Q` along the second factor. -/
def refines_refine_right (P : PeircePartition A ι) (Q : PeircePartition A κ)
    (hcomm : ∀ i j, P.proj i * Q.proj j = Q.proj j * P.proj i) :
    Refines Q (P.refine Q hcomm) where
  parent p := p.2
  absorb_left p := by
    dsimp [refine]
    rw [hcomm p.1 p.2, ← mul_assoc, Q.idem]
  absorb_right p := by
    simp [refine, mul_assoc, Q.idem]

/-- **Tower Martingale Law (Fine-after-Coarse):** Fine pinching after coarse pinching equals
fine pinching alone. -/
theorem pinch_comp_of_refines_left {P : PeircePartition A ι} {Q : PeircePartition A κ}
    (hR : Refines P Q) (X : A) :
    Q.pinch (P.pinch X) = Q.pinch X := by
  unfold pinch
  refine Finset.sum_congr rfl fun j _ => ?_
  calc
    Q.proj j * (∑ i : ι, P.proj i * X * P.proj i) * Q.proj j
        = ∑ i : ι, (Q.proj j * P.proj i) * X * (P.proj i * Q.proj j) := by
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => by noncomm_ring
    _ = (Q.proj j * P.proj (hR.parent j)) * X * (P.proj (hR.parent j) * Q.proj j) := by
            rw [Finset.sum_eq_single (hR.parent j)]
            · intro i _ hi
              have hzero := refines_proj_orthog hR hi.symm
              rw [hzero.2, zero_mul, zero_mul]
            · intro hmem
              exact False.elim (hmem (Finset.mem_univ (hR.parent j)))
    _ = Q.proj j * X * Q.proj j := by rw [hR.absorb_right, hR.absorb_left]

/-- **Tower Martingale Law (Coarse-after-Fine):** Coarse pinching after fine pinching equals
fine pinching alone. -/
theorem pinch_comp_of_refines_right {P : PeircePartition A ι} {Q : PeircePartition A κ}
    (hR : Refines P Q) (X : A) :
    P.pinch (Q.pinch X) = Q.pinch X := by
  unfold pinch
  have hterm : ∀ j : κ,
      P.proj (hR.parent j) * (Q.proj j * X * Q.proj j) * P.proj (hR.parent j) =
        Q.proj j * X * Q.proj j := fun j => by
    calc
      P.proj (hR.parent j) * (Q.proj j * X * Q.proj j) * P.proj (hR.parent j)
          = (P.proj (hR.parent j) * Q.proj j) * X * (Q.proj j * P.proj (hR.parent j)) := by
              noncomm_ring
      _ = Q.proj j * X * Q.proj j := by rw [hR.absorb_left, hR.absorb_right]
  calc
    ∑ i : ι, P.proj i * (∑ j : κ, Q.proj j * X * Q.proj j) * P.proj i
        = ∑ i : ι, ∑ j : κ, (P.proj i * Q.proj j) * X * (Q.proj j * P.proj i) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => by noncomm_ring
    _ = ∑ j : κ, ∑ i : ι, (P.proj i * Q.proj j) * X * (Q.proj j * P.proj i) := Finset.sum_comm
    _ = ∑ j : κ, Q.proj j * X * Q.proj j := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_eq_single (hR.parent j)]
            · rw [hR.absorb_left, hR.absorb_right]
            · intro i _ hi
              have hzero := refines_proj_orthog hR hi.symm
              rw [hzero.1, zero_mul, zero_mul]
            · intro hmem
              exact False.elim (hmem (Finset.mem_univ (hR.parent j)))

/-- Multi-graded Peirce tensor component `P_i X P_j`. -/
def peirceBlock (P : PeircePartition A ι) (i j : ι) (X : A) : A :=
  P.proj i * X * P.proj j

@[simp]
lemma sum_peirceBlock_eq_self (P : PeircePartition A ι) (X : A) :
    ∑ i : ι, ∑ j : ι, P.peirceBlock i j X = X := by
  unfold peirceBlock
  simp_rw [← Finset.mul_sum, P.complete, mul_one, ← Finset.sum_mul, P.complete, one_mul]

theorem peirceBlock_mul (P : PeircePartition A ι) (i j k l : ι) (X Y : A) :
    P.peirceBlock i j X * P.peirceBlock k l Y =
      if j = k then P.proj i * X * P.proj j * Y * P.proj l else 0 := by
  unfold peirceBlock
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte]
    calc
      (P.proj i * X * P.proj j) * (P.proj j * Y * P.proj l)
          = P.proj i * X * (P.proj j * P.proj j) * Y * P.proj l := by noncomm_ring
      _ = P.proj i * X * P.proj j * Y * P.proj l := by rw [P.idem]
  · simp only [hjk, ↓reduceIte]
    calc
      (P.proj i * X * P.proj j) * (P.proj k * Y * P.proj l)
          = P.proj i * X * (P.proj j * P.proj k) * Y * P.proj l := by noncomm_ring
      _ = 0 := by rw [P.orthog hjk, mul_zero, zero_mul, zero_mul]

/-- 5-graded decomposition induced by any 3-part Peirce partition (`Fin 3`, e.g.
`(core, valence, intruder)` or `(hole, boson, particle)`):
`𝔤_k = ⊕_{i - j = k} P_i A P_j` for `k ∈ {-2, -1, 0, 1, 2}`. -/
def grade5 (P : PeircePartition A (Fin 3)) (k : ℤ) (X : A) : A :=
  ∑ i : Fin 3, ∑ j : Fin 3, if (i : ℤ) - (j : ℤ) = k then P.peirceBlock i j X else 0

theorem grade5_zero_eq_pinch (P : PeircePartition A (Fin 3)) (X : A) :
    P.grade5 0 X = P.pinch X := by
  unfold grade5 pinch peirceBlock
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    have hne : (i : ℤ) - (j : ℤ) ≠ 0 := sub_ne_zero.mpr (by
      intro hcast
      exact hji.symm (Fin.ext (by omega)))
    simp [hne]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

theorem sum_grade5_eq_self (P : PeircePartition A (Fin 3)) (X : A) :
    P.grade5 (-2) X + P.grade5 (-1) X + P.grade5 0 X + P.grade5 1 X + P.grade5 2 X = X := by
  unfold grade5
  have h012 : ∀ i j : Fin 3,
      (if (i : ℤ) - (j : ℤ) = -2 then P.peirceBlock i j X else 0) +
      (if (i : ℤ) - (j : ℤ) = -1 then P.peirceBlock i j X else 0) +
      (if (i : ℤ) - (j : ℤ) = 0 then P.peirceBlock i j X else 0) +
      (if (i : ℤ) - (j : ℤ) = 1 then P.peirceBlock i j X else 0) +
      (if (i : ℤ) - (j : ℤ) = 2 then P.peirceBlock i j X else 0) =
        P.peirceBlock i j X := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp
  calc
    P.grade5 (-2) X + P.grade5 (-1) X + P.grade5 0 X + P.grade5 1 X + P.grade5 2 X
        = ∑ i : Fin 3, ∑ j : Fin 3,
            ((if (i : ℤ) - (j : ℤ) = -2 then P.peirceBlock i j X else 0) +
             (if (i : ℤ) - (j : ℤ) = -1 then P.peirceBlock i j X else 0) +
             (if (i : ℤ) - (j : ℤ) = 0 then P.peirceBlock i j X else 0) +
             (if (i : ℤ) - (j : ℤ) = 1 then P.peirceBlock i j X else 0) +
             (if (i : ℤ) - (j : ℤ) = 2 then P.peirceBlock i j X else 0)) := by
            simp only [grade5, Finset.sum_add_distrib]
    _ = ∑ i : Fin 3, ∑ j : Fin 3, P.peirceBlock i j X := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h012 i j
    _ = X := P.sum_peirceBlock_eq_self X

/-- **5-Grading Multiplication Law**: multiplying a block of grade `k₁` by a block of grade `k₂`
either vanishes identically (in particular whenever `k₁ + k₂ ∉ {-2,-1,0,1,2}`) or lands in
Peirce block `(i, l)` of grade `k₁ + k₂`. -/
theorem peirceBlock_grade5_mul (P : PeircePartition A (Fin 3))
    (i j k l : Fin 3) (X Y : A) :
    P.peirceBlock i j X * P.peirceBlock k l Y = 0 ∨
      (j = k ∧ (i : ℤ) - (l : ℤ) = ((i : ℤ) - (j : ℤ)) + ((k : ℤ) - (l : ℤ))) := by
  by_cases hjk : j = k
  · right
    refine ⟨hjk, ?_⟩
    subst hjk
    abel
  · left
    simp [P.peirceBlock_mul, hjk]

/-- **Cyclic Trace Conditional-Expectation Identity**: pinching preserves any cyclic trace. -/
theorem trace_pinch {M : Type*} [AddCommMonoid M] (P : PeircePartition A ι)
    (τ : A →+ M) (hcyc : ∀ a b : A, τ (a * b) = τ (b * a)) (X : A) :
    τ (P.pinch X) = τ X := by
  unfold pinch
  rw [map_sum]
  have hterm : ∀ i : ι, τ (P.proj i * X * P.proj i) = τ (P.proj i * X) := fun i => by
    calc
      τ (P.proj i * X * P.proj i) = τ (P.proj i * (P.proj i * X)) := hcyc _ _
      _ = τ ((P.proj i * P.proj i) * X) := by rw [← mul_assoc]
      _ = τ (P.proj i * X) := by rw [P.idem]
  simp_rw [hterm, ← map_sum, ← Finset.sum_mul, P.complete, one_mul]

/-- **Self-Adjointness of Pinching under Cyclic Traces**: `τ (P.pinch X * Y) = τ (X * P.pinch Y)`. -/
theorem trace_pinch_mul {M : Type*} [AddCommMonoid M] (P : PeircePartition A ι)
    (τ : A →+ M) (hcyc : ∀ a b : A, τ (a * b) = τ (b * a)) (X Y : A) :
    τ (P.pinch X * Y) = τ (X * P.pinch Y) := by
  unfold pinch
  rw [Finset.sum_mul, Finset.mul_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  calc
    τ ((P.proj i * X * P.proj i) * Y)
        = τ (P.proj i * (X * (P.proj i * Y))) := by
            congr 1
            noncomm_ring
    _ = τ ((X * (P.proj i * Y)) * P.proj i) := hcyc _ _
    _ = τ (X * (P.proj i * Y * P.proj i)) := by
            congr 1
            noncomm_ring

/-- **Central Idempotent CRT Specialization**: if every `P.proj i` commutes with all elements
(abstracting Chinese Remainder orthogonal idempotents `e_r ∈ ℤ / M ℤ`), pinching is the
identity and ring multiplication splits independently across every slice. -/
theorem pinch_eq_self_of_central (P : PeircePartition A ι)
    (hcent : ∀ i (a : A), P.proj i * a = a * P.proj i) (X : A) :
    P.pinch X = X :=
  (P.pinch_eq_self_iff_comm X).mpr fun i => hcent i X

theorem central_proj_mul (P : PeircePartition A ι)
    (hcent : ∀ i (a : A), P.proj i * a = a * P.proj i) (i : ι) (X Y : A) :
    P.proj i * (X * Y) = (P.proj i * X) * (P.proj i * Y) := by
  calc
    P.proj i * (X * Y) = (P.proj i * P.proj i) * (X * Y) := by rw [P.idem]
    _ = P.proj i * (P.proj i * X) * Y := by noncomm_ring
    _ = P.proj i * (X * P.proj i) * Y := by rw [hcent i X]
    _ = (P.proj i * X) * (P.proj i * Y) := by noncomm_ring

end PeircePartition

end GeneralRing

section KreinRing

variable {A : Type*} [Ring A] [StarRing A]

/-- Krein adjoint `X^# = η * star X * η` induced by a self-adjoint fundamental symmetry `η² = 1`. -/
def kreinAdj (η X : A) : A := η * star X * η

lemma kreinAdj_involutive {η : A} (hη_sq : η * η = 1) (hη_sa : star η = η) (X : A) :
    kreinAdj η (kreinAdj η X) = X := by
  unfold kreinAdj
  simp only [star_mul, star_star, hη_sa]
  calc
    η * (η * (X * η)) * η = (η * η) * X * (η * η) := by noncomm_ring
    _ = X := by rw [hη_sq, one_mul, mul_one]

lemma kreinAdj_mul {η : A} (hη_sq : η * η = 1) (X Y : A) :
    kreinAdj η (X * Y) = kreinAdj η Y * kreinAdj η X := by
  unfold kreinAdj
  simp only [star_mul]
  calc
    η * (star Y * star X) * η = (η * star Y) * (η * η) * (star X * η) := by
        rw [hη_sq, mul_one]
        noncomm_ring
    _ = (η * star Y * η) * (η * star X * η) := by noncomm_ring

/-- **Krein-Compatible Pinching**: Whenever every Peirce slice projector is Krein-self-adjoint
(`kreinAdj η (P.proj i) = P.proj i`), Peirce pinching commutes with the Krein adjoint. -/
theorem kreinAdj_pinch {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : PeircePartition A ι) (η : A) (hη_sq : η * η = 1)
    (hP_sa : ∀ i, kreinAdj η (P.proj i) = P.proj i) (X : A) :
    kreinAdj η (P.pinch X) = P.pinch (kreinAdj η X) := by
  unfold PeircePartition.pinch kreinAdj
  simp only [star_sum, Finset.mul_sum, Finset.sum_mul, star_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := hP_sa i
  unfold kreinAdj at hi
  calc
    η * (star (P.proj i) * (star X * star (P.proj i))) * η
        = (η * star (P.proj i) * η) * (η * star X * η) * (η * star (P.proj i) * η) := by
            calc
              η * (star (P.proj i) * (star X * star (P.proj i))) * η
                  = η * star (P.proj i) * (η * η) * star X * (η * η) * star (P.proj i) * η := by
                      rw [hη_sq]
                      noncomm_ring
              _ = (η * star (P.proj i) * η) * (η * star X * η) * (η * star (P.proj i) * η) := by
                      noncomm_ring
    _ = P.proj i * (η * star X * η) * P.proj i := by rw [hi]

end KreinRing

end InfoGeometry.OperatorAlgebra.RecursivePeirceTower
