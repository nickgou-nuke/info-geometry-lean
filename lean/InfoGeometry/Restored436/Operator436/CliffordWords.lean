/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
module

public import InfoGeometry.Restored436.Digit436.WordClifford
public import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.Ring.Commute

@[expose] public section

/-!
# Reverse products and the Clifford word sign

The general ring calculation follows the proof pattern of the existing
InfoGeometry.Algebra.CliffordBladeSquare owner. It is stated first for
unit-square generators in an arbitrary associative ring, then specialized
to the native Clifford algebra and its reversion map.

Adjacent repetition and repetition of an entire block are separate list
operations. Their projected values are related explicitly below.
-/

set_option autoImplicit false
noncomputable section

namespace InfoGeometry.Arithmetic.CliffordWords

section Ring

variable {A : Type*} [Ring A]

/-- Moving a generator across the list contributes one sign per position. -/
theorem prod_mul_generator (a : A) (l : List A)
    (h : ∀ b ∈ l, b * a = -(a * b)) :
    l.prod * a = (-1 : A) ^ l.length * (a * l.prod) := by
  induction l with
  | nil => simp
  | cons b l ih =>
    have hb := h b (List.mem_cons_self ..)
    have ht : ∀ c ∈ l, c * a = -(a * c) :=
      fun c hc => h c (List.mem_cons_of_mem _ hc)
    have hc : b * (-1 : A) ^ l.length = (-1 : A) ^ l.length * b :=
      ((Commute.neg_one_right b).pow_right l.length).eq
    calc
      (b :: l).prod * a = b * (l.prod * a) := by simp only [List.prod_cons, mul_assoc]
      _ = b * ((-1 : A) ^ l.length * (a * l.prod)) := by rw [ih ht]
      _ = (-1 : A) ^ l.length * ((b * a) * l.prod) := by
        rw [← mul_assoc, hc]
        simp only [mul_assoc]
      _ = (-1 : A) ^ (b :: l).length * (a * (b :: l).prod) := by
        rw [hb]
        simp only [List.prod_cons, List.length_cons, pow_succ, neg_mul,
          mul_neg, one_mul, mul_assoc]

/-- The reverse word is a two-sided inverse when all generator squares are one. -/
theorem prod_mul_reverse (l : List A) (h : ∀ a ∈ l, a * a = 1) :
    l.prod * l.reverse.prod = 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ht : ∀ b ∈ l, b * b = 1 := fun b hb => h b (List.mem_cons_of_mem _ hb)
    calc
      (a :: l).prod * (a :: l).reverse.prod = a * (l.prod * l.reverse.prod) * a := by
        simp only [List.prod_cons, List.reverse_cons, List.prod_append,
          List.prod_nil, mul_one, mul_assoc]
      _ = a * a := by rw [ih ht]; simp
      _ = 1 := h a (List.mem_cons_self ..)

/-- The inverse is supplied by the reverse word, with both inverse laws proved. -/
def unitOfList (l : List A) (h : ∀ a ∈ l, a * a = 1) : Aˣ where
  val := l.prod
  inv := l.reverse.prod
  val_inv := prod_mul_reverse l h
  inv_val := by
    have ht : ∀ a ∈ l.reverse, a * a = 1 := by simpa using h
    simpa only [List.reverse_reverse] using prod_mul_reverse l.reverse ht

/-- Pairwise anticommutation determines the exact sign of a squared word. -/
theorem prod_square (l : List A) (hunit : ∀ a ∈ l, a * a = 1)
    (hanti : l.Pairwise (fun a b => a * b = -(b * a))) :
    l.prod ^ 2 = (-1 : A) ^ l.length.choose 2 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have hu : a * a = 1 := hunit a (List.mem_cons_self ..)
    have hut : ∀ b ∈ l, b * b = 1 := fun b hb => hunit b (List.mem_cons_of_mem _ hb)
    have hat := (List.pairwise_cons.mp hanti).2
    have hmove : ∀ b ∈ l, b * a = -(a * b) := by
      intro b hb
      have he := (List.pairwise_cons.mp hanti).1 b hb
      simpa only [neg_neg] using (congrArg Neg.neg he).symm
    have hc : a * (-1 : A) ^ l.length = (-1 : A) ^ l.length * a :=
      ((Commute.neg_one_right a).pow_right l.length).eq
    calc
      (a :: l).prod ^ 2 = a * (l.prod * a) * l.prod := by
        simp only [List.prod_cons, pow_two, mul_assoc]
      _ = a * ((-1 : A) ^ l.length * (a * l.prod)) * l.prod := by
        rw [prod_mul_generator a l hmove]
      _ = (-1 : A) ^ l.length * (a * a) * (l.prod * l.prod) := by
        rw [← mul_assoc a ((-1 : A) ^ l.length), hc]
        simp only [mul_assoc]
      _ = (-1 : A) ^ l.length * (-1 : A) ^ l.length.choose 2 := by
        rw [hu, mul_one, ← pow_two, ih hut hat]
      _ = (-1 : A) ^ (a :: l).length.choose 2 := by
        rw [← pow_add]
        simp only [List.length_cons, Nat.choose_succ_succ, Nat.choose_one_right]

/-- Reversal and square use the same triangular sign. -/
theorem prod_eq_sign_mul_reverse (l : List A) (hunit : ∀ a ∈ l, a * a = 1)
    (hanti : l.Pairwise (fun a b => a * b = -(b * a))) :
    l.prod = (-1 : A) ^ (l.length * (l.length - 1) / 2) * l.reverse.prod := by
  calc
    l.prod = l.prod * (l.prod * l.reverse.prod) := by rw [prod_mul_reverse l hunit, mul_one]
    _ = l.prod ^ 2 * l.reverse.prod := by rw [pow_two, mul_assoc]
    _ = _ := by rw [prod_square l hunit hanti, Nat.choose_two_right]

end Ring

section Clifford

variable {R M I : Type*} [CommRing R] [AddCommGroup M] [Module R M]
variable (Q : QuadraticForm R M) (v : I → M)

def word (l : List I) : CliffordAlgebra Q := (l.map fun i => CliffordAlgebra.ι Q (v i)).prod

/-- Native grade reversion coincides with reversal of the vector word. -/
theorem reversion (l : List I) :
    CliffordAlgebra.reverse (word Q v l) = word Q v l.reverse := by
  simpa [word, List.map_map, Function.comp_def, List.map_reverse] using
    CliffordAlgebra.reverse_prod_map_ι (Q := Q) (l.map v)

theorem word_mul_reversion (l : List I) (hv : ∀ i ∈ l, Q (v i) = 1) :
    word Q v l * CliffordAlgebra.reverse (word Q v l) = 1 := by
  rw [reversion]
  unfold word
  rw [List.map_reverse]
  apply prod_mul_reverse
  intro a ha
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
  rw [CliffordAlgebra.ι_sq_scalar, hv i hi, map_one]

/-- Orthogonality on distinct indices gives the exact blade-square sign. -/
theorem word_square (l : List I) (hl : l.Nodup) (hv : ∀ i ∈ l, Q (v i) = 1)
    (ho : Pairwise fun i j => Q.IsOrtho (v i) (v j)) :
    word Q v l ^ 2 = algebraMap R (CliffordAlgebra Q)
      ((-1 : R) ^ (l.length * (l.length - 1) / 2)) := by
  have hu : ∀ a ∈ l.map (fun i => CliffordAlgebra.ι Q (v i)), a * a = 1 := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    rw [CliffordAlgebra.ι_sq_scalar, hv i hi, map_one]
  have ha : (l.map fun i => CliffordAlgebra.ι Q (v i)).Pairwise
      (fun a b => a * b = -(b * a)) := by
    apply List.pairwise_map.mpr
    apply (List.nodup_iff_pairwise_ne.mp hl).imp
    intro i j hij
    exact eq_neg_of_add_eq_zero_left (CliffordAlgebra.ι_mul_ι_add_swap_of_isOrtho (ho hij))
  simpa [word, Nat.choose_two_right] using
    prod_square (l.map fun i => CliffordAlgebra.ι Q (v i)) hu ha

open InfoGeometry.Algebra.WordClifford

/-- Repeating the entire tensor word squares its Clifford image. -/
theorem project_append_self (l : List I) :
    project Q (tensorWord R v (l ++ l)) = word Q v l ^ 2 := by
  rw [project_tensorWord]
  simp only [List.map_append, List.prod_append, word, pow_two]

/-- Adjacent repetitions collapse to one. Repeated distinct blocks retain their sign. -/
theorem adjacent_and_block (l : List I) (hl : l.Nodup) (hv : ∀ i, Q (v i) = 1)
    (ho : Pairwise fun i j => Q.IsOrtho (v i) (v j)) :
    project Q (tensorWord R v (doubled l)) = 1 ∧
    project Q (tensorWord R v (l ++ l)) = algebraMap R (CliffordAlgebra Q)
      ((-1 : R) ^ (l.length * (l.length - 1) / 2)) := by
  refine ⟨project_doubled Q v hv l, ?_⟩
  rw [project_append_self]
  exact word_square Q v l hl (fun i _ => hv i) ho

end Clifford

end InfoGeometry.Arithmetic.CliffordWords
