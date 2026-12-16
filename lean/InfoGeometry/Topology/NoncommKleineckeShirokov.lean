/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Contributors
-/
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import InfoGeometry.Topology.NoncommBanachIdealTopology

/-!
# The Kleinecke–Shirokov and Wielandt–Wintner Theorems in Noncommutative Banach Algebras

This file develops the genuine noncommutative derivation calculus, Kleinecke's factorial identity,
the Kleinecke–Shirokov quasinilpotency theorem, and the Wielandt–Wintner theorem over arbitrary
noncommutative rings `[Ring A]` and normed rings `[NormedRing A]`:

1. **Noncommutative ring derivations** (`RingDerivation A`) and inner derivations
   `innerDeriv a x = a * x - x * a`.
2. **Noncommutative Leibniz rule** (`iter_mul_leibniz`):
   `D^[n] (x * y) = ∑ j ∈ Finset.range (n + 1), (n.choose j) • (D^[j] x * D^[n - j] y)`.
3. **Kleinecke's factorial identity** (`iter_pow_eq_zero_of_lt`, `iter_pow_eq_factorial_mul`):
   if `D (D b) = 0`, then `D^[n] (b ^ n) = n.factorial • (D b) ^ n` for all `n : ℕ`.
4. **Kleinecke–Shirokov factorial norm bound & quasinilpotency**:
   - if `∀ x, ‖D x‖ ≤ M * ‖x‖` and `D (D b) = 0`, then
     `‖(D b) ^ n‖ ≤ (M * ‖b‖) ^ n / n.factorial` (`norm_deriv_pow_le`),
   - commutator specialization `norm_commutator_pow_le` for `Commute a (a * b - b * a)`,
   - `tendsto_norm_deriv_pow_zero` and `isUnit_one_sub_smul_of_kleineckeShirokov`.
5. **Wielandt–Wintner theorem** (`not_exists_commutator_eq_one_normedRing`):
   in any nontrivial noncommutative normed ring `[NormedRing A]`, there exist no elements `a, b`
   satisfying the canonical commutation relation `a * b - b * a = 1`.
-/

namespace InfoGeometry.Topology.NoncommKleineckeShirokov

section Derivations

/-- An additive derivation `D : A → A` on an arbitrary noncommutative ring `[Ring A]`. -/
structure RingDerivation (A : Type*) [Ring A] where
  toFun : A → A
  map_add' : ∀ x y : A, toFun (x + y) = toFun x + toFun y
  map_mul' : ∀ x y : A, toFun (x * y) = toFun x * y + x * toFun y

instance {A : Type*} [Ring A] : CoeFun (RingDerivation A) (fun _ => A → A) :=
  ⟨RingDerivation.toFun⟩

namespace RingDerivation

variable {A : Type*} [Ring A]

@[simp]
lemma map_add (D : RingDerivation A) (x y : A) : D (x + y) = D x + D y :=
  D.map_add' x y

@[simp]
lemma map_mul (D : RingDerivation A) (x y : A) : D (x * y) = D x * y + x * D y :=
  D.map_mul' x y

@[simp]
lemma map_zero (D : RingDerivation A) : D 0 = 0 := by
  have h : D (0 + 0) = D 0 + D 0 := D.map_add 0 0
  rw [zero_add] at h
  exact left_eq_add.mp h

@[simp]
lemma map_neg (D : RingDerivation A) (x : A) : D (-x) = -D x := by
  have h : D (x + -x) = D x + D (-x) := D.map_add x (-x)
  rw [add_neg_cancel, D.map_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

@[simp]
lemma map_sub (D : RingDerivation A) (x y : A) : D (x - y) = D x - D y := by
  rw [sub_eq_add_neg, D.map_add, D.map_neg, ← sub_eq_add_neg]

@[simp]
lemma map_one (D : RingDerivation A) : D 1 = 0 := by
  have h : D (1 * 1) = D 1 * 1 + 1 * D 1 := D.map_mul 1 1
  rw [one_mul, mul_one, one_mul] at h
  exact left_eq_add.mp h

lemma map_nsmul (D : RingDerivation A) (k : ℕ) (x : A) : D (k • x) = k • D x := by
  induction k with
  | zero => simp
  | succ k ih => rw [succ_nsmul, D.map_add, ih, succ_nsmul]

lemma map_sum {ι : Type*} (D : RingDerivation A) (s : Finset ι) (f : ι → A) :
    D (∑ i ∈ s, f i) = ∑ i ∈ s, D (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [ha, ih]

lemma iter_map_zero (D : RingDerivation A) (n : ℕ) : (D^[n]) 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Function.iterate_succ_apply', ih]

lemma iter_map_nsmul (D : RingDerivation A) (n k : ℕ) (x : A) :
    (D^[n]) (k • x) = k • (D^[n]) x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, D.map_nsmul]

lemma map_pow_of_deriv_eq_zero (D : RingDerivation A) {c : A} (hc : D c = 0) (n : ℕ) :
    D (c ^ n) = 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, D.map_mul, ih, hc, mul_zero, zero_mul, add_zero]

end RingDerivation

variable {A : Type*} [Ring A]

/-- The inner derivation `ad_a(x) = a * x - x * a` on any noncommutative ring `A`. -/
def innerDeriv (a : A) : RingDerivation A where
  toFun x := a * x - x * a
  map_add' x y := by noncomm_ring
  map_mul' x y := by noncomm_ring

@[simp]
lemma innerDeriv_apply (a x : A) : innerDeriv a x = a * x - x * a :=
  rfl

lemma innerDeriv_twice_eq_zero_of_commute {a b : A}
    (hcomm : Commute a (a * b - b * a)) :
    innerDeriv a (innerDeriv a b) = 0 := by
  simp only [innerDeriv_apply]
  rw [sub_eq_zero]
  exact hcomm.eq

end Derivations

section LeibnizAndKleinecke

variable {A : Type*} [Ring A] (D : RingDerivation A)

/-- **Noncommutative Leibniz rule** for arbitrary ring derivations `D` on `[Ring A]`:
`D^[n] (x * y) = ∑ j ∈ Finset.range (n + 1), (n.choose j) • (D^[j] x * D^[n - j] y)`. -/
theorem iter_mul_leibniz (n : ℕ) (x y : A) :
    (D^[n]) (x * y) =
      ∑ j ∈ Finset.range (n + 1), (n.choose j) • ((D^[j]) x * (D^[n - j]) y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, D.map_sum]
    have hstep : ∀ j ∈ Finset.range (n + 1),
        D ((n.choose j) • ((D^[j]) x * (D^[n - j]) y)) =
          (n.choose j) • ((D^[j + 1]) x * (D^[n - j]) y) +
            (n.choose j) • ((D^[j]) x * (D^[n - j + 1]) y) := by
      intro j _
      rw [D.map_nsmul, D.map_mul, nsmul_add, ← Function.iterate_succ_apply' D j x,
        ← Function.iterate_succ_apply' D (n - j) y]
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
    have hleft :
        ∑ j ∈ Finset.range (n + 1), (n.choose j) • ((D^[j + 1]) x * (D^[n - j]) y) =
          ∑ k ∈ Finset.range (n + 2),
            (if k = 0 then (0 : A) else (n.choose (k - 1)) • ((D^[k]) x * (D^[n + 1 - k]) y)) := by
      symm
      rw [Finset.sum_range_succ']
      simp only [↓reduceIte, add_zero]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j < n + 1 := Finset.mem_range.mp hj
      have hsub : n + 1 - (j + 1) = n - j := by omega
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel, hsub]
    have hright :
        ∑ j ∈ Finset.range (n + 1), (n.choose j) • ((D^[j]) x * (D^[n - j + 1]) y) =
          ∑ k ∈ Finset.range (n + 2),
            (if k = n + 1 then (0 : A) else (n.choose k) • ((D^[k]) x * (D^[n + 1 - k]) y)) := by
      symm
      rw [Finset.sum_range_succ]
      simp only [↓reduceIte, add_zero]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j < n + 1 := Finset.mem_range.mp hj
      have hne : j ≠ n + 1 := Nat.ne_of_lt hj'
      have hsub : n + 1 - j = n - j + 1 := by omega
      rw [ite_eq_right_iff.mpr (fun h => absurd h hne), hsub]
    rw [hleft, hright, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k < n + 2 := Finset.mem_range.mp hk
    by_cases hk0 : k = 0
    · subst hk0
      simp [Nat.choose_zero_right]
    · by_cases hkn : k = n + 1
      · subst hkn
        simp [Nat.choose_self]
      · obtain ⟨j, hj_eq⟩ := Nat.exists_eq_succ_of_ne_zero hk0
        subst hj_eq
        rw [ite_eq_right_iff.mpr (fun h => absurd h hk0),
          ite_eq_right_iff.mpr (fun h => absurd h hkn),
          Nat.succ_sub_one, ← add_nsmul, ← Nat.choose_succ_succ n j]

lemma RingDerivation.iter_ge_two_eq_zero {b : A} (hDD : D (D b) = 0) :
    ∀ k : ℕ, 2 ≤ k → (D^[k]) b = 0 := by
  intro k hk
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  have h2 : (D^[2]) b = 0 := hDD
  rw [Function.iterate_add_apply, h2, D.iter_map_zero]

lemma RingDerivation.iter_pow_eq_zero_of_lt {b : A} (hDD : D (D b) = 0) :
    ∀ n k : ℕ, n < k → (D^[k]) (b ^ n) = 0 := by
  intro n
  induction n with
  | zero =>
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
    simp [Function.iterate_succ_apply, D.iter_map_zero]
  | succ n ih =>
    intro k hk
    rw [pow_succ', iter_mul_leibniz D k b (b ^ n)]
    refine Finset.sum_eq_zero fun j _ => ?_
    rcases lt_trichotomy j 1 with hj0 | rfl | hj2
    · have : j = 0 := by omega
      subst this
      have hk_gt : n < k := by omega
      simp [ih k hk_gt]
    · have hk1_gt : n < k - 1 := by omega
      simp [ih (k - 1) hk1_gt]
    · have hj2' : 2 ≤ j := by omega
      simp [RingDerivation.iter_ge_two_eq_zero D hDD j hj2']

/-- **Kleinecke's algebraic identity**: if `D (D b) = 0` in any noncommutative ring `A`, then
for all `n : ℕ`, `D^[n] (b ^ n) = n.factorial • (D b) ^ n`. -/
theorem iter_pow_eq_factorial_mul {b : A} (hDD : D (D b) = 0) (n : ℕ) :
    (D^[n]) (b ^ n) = n.factorial • (D b) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', iter_mul_leibniz D (n + 1) b (b ^ n),
      Finset.sum_eq_single_of_mem 1 (Finset.mem_range.mpr (by omega))]
    · simp only [Nat.choose_one_right, Function.iterate_one, Nat.add_sub_cancel, ih]
      rw [mul_smul_comm, smul_smul, ← Nat.factorial_succ, ← pow_succ']
    · intro j _ hne
      rcases Nat.lt_or_gt_of_ne hne with hj0 | hj2
      · have : j = 0 := by omega
        subst this
        simp [RingDerivation.iter_pow_eq_zero_of_lt D hDD n (n + 1) (Nat.lt_succ_self n)]
      · have hj2' : 2 ≤ j := by omega
        simp [RingDerivation.iter_ge_two_eq_zero D hDD j hj2']

end LeibnizAndKleinecke

section KleineckeShirokovNormed

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

omit [NormedAlgebra ℝ A] in
/-- Norm bound for iterates of a bounded derivation: if `∀ x, ‖D x‖ ≤ M * ‖x‖` with `0 ≤ M`,
then `‖D^[n] x‖ ≤ M ^ n * ‖x‖`. -/
theorem norm_iter_le (D : RingDerivation A) {M : ℝ} (hM : 0 ≤ M)
    (hbd : ∀ x : A, ‖D x‖ ≤ M * ‖x‖) (n : ℕ) (x : A) :
    ‖(D^[n]) x‖ ≤ M ^ n * ‖x‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    exact (hbd ((D^[n]) x)).trans (mul_le_mul_of_nonneg_left ih hM)

/-- **Kleinecke–Shirokov factorial norm bound**: if `D` is `M`-bounded on `[NormedRing A]
[NormedAlgebra ℝ A]` and `D (D b) = 0`, then for all `n ≥ 1`,
`‖(D b) ^ n‖ ≤ M ^ n * ‖b ^ n‖ / n.factorial ≤ (M * ‖b‖) ^ n / n.factorial`. -/
theorem norm_deriv_pow_le (D : RingDerivation A) {M : ℝ} (hM : 0 ≤ M)
    (hbd : ∀ x : A, ‖D x‖ ≤ M * ‖x‖) {b : A} (hDD : D (D b) = 0)
    {n : ℕ} (hn : 1 ≤ n) :
    ‖(D b) ^ n‖ ≤ (M * ‖b‖) ^ n / (n.factorial : ℝ) := by
  have hid := iter_pow_eq_factorial_mul D hDD n
  have hnorm_fac : (n.factorial : ℝ) * ‖(D b) ^ n‖ = ‖n.factorial • (D b) ^ n‖ := by
    rw [← Nat.cast_smul_eq_nsmul ℝ n.factorial ((D b) ^ n), norm_smul, Real.norm_natCast]
  have h1 : (n.factorial : ℝ) * ‖(D b) ^ n‖ ≤ M ^ n * ‖b ^ n‖ := by
    rw [hnorm_fac, ← hid]
    exact norm_iter_le D hM hbd n (b ^ n)
  have hb_pow : ‖b ^ n‖ ≤ ‖b‖ ^ n := norm_pow_le' b hn
  have h2 : M ^ n * ‖b ^ n‖ ≤ (M * ‖b‖) ^ n := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left hb_pow (pow_nonneg hM n)
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  exact (le_div_iff₀' hfac_pos).mpr (h1.trans h2)

omit [NormedAlgebra ℝ A] in
/-- Norm bound of inner derivation `ad_a`: `‖innerDeriv a x‖ ≤ (2 * ‖a‖) * ‖x‖`. -/
lemma norm_innerDeriv_le (a x : A) :
    ‖innerDeriv a x‖ ≤ (2 * ‖a‖) * ‖x‖ := by
  calc ‖a * x - x * a‖ ≤ ‖a * x‖ + ‖x * a‖ := norm_sub_le _ _
    _ ≤ ‖a‖ * ‖x‖ + ‖x‖ * ‖a‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = (2 * ‖a‖) * ‖x‖ := by ring

/-- **Kleinecke–Shirokov commutator bound**: if `Commute a (a * b - b * a)`, then for all `n ≥ 1`,
`‖(a * b - b * a) ^ n‖ ≤ (2 * ‖a‖ * ‖b‖) ^ n / n.factorial`. -/
theorem norm_commutator_pow_le {a b : A} (hcomm : Commute a (a * b - b * a))
    {n : ℕ} (hn : 1 ≤ n) :
    ‖(a * b - b * a) ^ n‖ ≤ (2 * ‖a‖ * ‖b‖) ^ n / (n.factorial : ℝ) := by
  have h := norm_deriv_pow_le (innerDeriv a) (by positivity) (norm_innerDeriv_le a)
    (innerDeriv_twice_eq_zero_of_commute hcomm) hn
  simpa only [innerDeriv_apply] using h

/-- In any nontrivial real normed algebra `[NormedRing A] [NormedAlgebra ℝ A]`, there exist no
`a, b : A` satisfying the canonical commutation relation `a * b - b * a = 1`
(**Wielandt–Wintner theorem**). -/
theorem not_exists_commutator_eq_one_normedRing [Nontrivial A] :
    ¬ ∃ a b : A, a * b - b * a = 1 := by
  rintro ⟨a, b, hab⟩
  have hcomm : Commute a (a * b - b * a) := by rw [hab]; exact Commute.one_right a
  have h1_pos : (0 : ℝ) < ‖(1 : A)‖ := norm_pos_iff.mpr one_ne_zero
  have htend : Filter.Tendsto (fun n : ℕ => (2 * ‖a‖ * ‖b‖) ^ n / (n.factorial : ℝ))
      Filter.atTop (nhds 0) :=
    FloorSemiring.tendsto_pow_div_factorial_atTop (2 * ‖a‖ * ‖b‖)
  obtain ⟨N, hN⟩ := (htend.eventually (gt_mem_nhds h1_pos)).exists_forall_of_atTop
  have hle := norm_commutator_pow_le hcomm (n := N + 1) (by omega)
  rw [hab, one_pow] at hle
  have hlt := hN (N + 1) (by omega)
  linarith

section Quasinilpotency

/-- Every commutator/derivation value satisfying `D (D b) = 0` is quasinilpotent:
`‖(t • D b) ^ n‖ → 0` (so `‖(t • D b) ^ n‖ < 1` eventually). -/
theorem tendsto_norm_smul_deriv_pow_zero (D : RingDerivation A) {M : ℝ} (hM : 0 ≤ M)
    (hbd : ∀ x : A, ‖D x‖ ≤ M * ‖x‖) {b : A} (hDD : D (D b) = 0) (t : ℝ) :
    Filter.Tendsto (fun n : ℕ => ‖(t • D b) ^ n‖) Filter.atTop (nhds 0) := by
  have htend : Filter.Tendsto (fun n : ℕ => (|t| * (M * ‖b‖)) ^ n / (n.factorial : ℝ))
      Filter.atTop (nhds 0) :=
    FloorSemiring.tendsto_pow_div_factorial_atTop (|t| * (M * ‖b‖))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend
    (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  rw [smul_pow, norm_smul, Real.norm_eq_abs, abs_pow, mul_pow]
  have h := norm_deriv_pow_le D hM hbd hDD hn
  exact (mul_le_mul_of_nonneg_left h (pow_nonneg (abs_nonneg t) n)).trans_eq
    (mul_div_assoc _ _ _).symm

theorem exists_norm_smul_deriv_pow_lt_one (D : RingDerivation A) {M : ℝ} (hM : 0 ≤ M)
    (hbd : ∀ x : A, ‖D x‖ ≤ M * ‖x‖) {b : A} (hDD : D (D b) = 0) (t : ℝ) :
    ∃ n : ℕ, 1 ≤ n ∧ ‖(t • D b) ^ n‖ < 1 := by
  have htend := tendsto_norm_smul_deriv_pow_zero D hM hbd hDD t
  obtain ⟨N, hN⟩ := (htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))).exists_forall_of_atTop
  exact ⟨N + 1, by omega, hN (N + 1) (by omega)⟩

/-- Whenever `D (D b) = 0` for a bounded derivation on `[NormedRing A] [NormedAlgebra ℝ A]
[HasSummableGeomSeries A]`, `1 - t • D b` is a unit for every real scalar `t : ℝ`. -/
theorem isUnit_one_sub_smul_of_kleineckeShirokov [HasSummableGeomSeries A]
    (D : RingDerivation A) {M : ℝ} (hM : 0 ≤ M)
    (hbd : ∀ x : A, ‖D x‖ ≤ M * ‖x‖) {b : A} (hDD : D (D b) = 0) (t : ℝ) :
    IsUnit (1 - t • D b) := by
  obtain ⟨n, _, hn⟩ := exists_norm_smul_deriv_pow_lt_one D hM hbd hDD t
  exact InfoGeometry.Topology.NoncommBanachIdeal.isUnit_one_sub_of_norm_pow_lt_one hn

end Quasinilpotency

end KleineckeShirokovNormed

end InfoGeometry.Topology.NoncommKleineckeShirokov
