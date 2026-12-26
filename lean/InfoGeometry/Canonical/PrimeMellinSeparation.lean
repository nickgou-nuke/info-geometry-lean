/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Prime Mellin Separation

Prime collision uniqueness and positive-power Vandermonde spectral separation.
-/

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Canonical.PrimeMellinSeparation
open scoped BigOperators

/-- Half-density Mellin node. Complex numbers encode the two real spectral
coordinates, not a complexification assumption on the physical operator. -/
def node (p : ℕ) (z : ℂ) : ℂ :=
  Complex.exp ((Real.log (p : ℝ) : ℂ) * (z - 1/2))

theorem log_prime_pos {p : ℕ} (hp : p.Prime) : 0 < Real.log (p : ℝ) :=
  Real.log_pos (by exact_mod_cast hp.one_lt)

theorem node_ne_zero (p : ℕ) (z : ℂ) : node p z ≠ 0 :=
  Complex.exp_ne_zero _

theorem node_pow (p m : ℕ) (z : ℂ) :
    node p z ^ m =
      Complex.exp ((m : ℂ) * (Real.log (p : ℝ) : ℂ) * (z - 1/2)) := by
  unfold node
  rw [← Complex.exp_nat_mul, mul_assoc]

/-- Orient the imaginary difference so that the exponential period is a
natural number. Distinct labels force a strictly positive period. -/
theorem collision_period {p : ℕ} (hp : p.Prime) {z w : ℂ}
    (hzw : z ≠ w) (hle : w.im ≤ z.im) (h : node p z = node p w) :
    ∃ k : ℕ, k ≠ 0 ∧ Real.log (p : ℝ) * (z.im - w.im) =
      (k : ℝ) * (2 * Real.pi) := by
  let a : ℂ := (Real.log (p : ℝ) : ℂ) * (z-w)
  have he : Complex.exp a = 1 := by
    have hh := Complex.exp_eq_exp_iff_exp_sub_eq_one.mp h
    have ha : a = (Real.log (p : ℝ) : ℂ) * (z-1/2) -
        (Real.log (p : ℝ) : ℂ) * (w-1/2) := by dsimp [a]; ring
    rw [ha]
    exact hh
  have haim : a.im = Real.log (p : ℝ) * (z.im-w.im) := by
    dsimp [a]
    rw [Complex.mul_im, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  have hnon : 0 ≤ a.im := by
    rw [haim]
    exact mul_nonneg (log_prime_pos hp).le (sub_nonneg.mpr hle)
  obtain ⟨k,hk⟩ := (Complex.exp_eq_one_iff_of_im_nonneg hnon).mp he
  refine ⟨k, ?_, ?_⟩
  · intro h0
    have hz : a = 0 := by simpa [h0] using hk
    have hlog : (Real.log (p : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (log_prime_pos hp).ne'
    change (Real.log (p : ℝ) : ℂ) * (z-w) = 0 at hz
    exact hzw (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hlog))
  · have hi := congrArg Complex.im hk
    rw [haim] at hi
    simpa [Complex.mul_im, Complex.mul_re] using hi

/-- Positive integral powers of distinct primes cannot coincide. -/
theorem prime_eq_of_log_relation {p q k l : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hl : l ≠ 0)
    (h : (l : ℝ) * Real.log (p : ℝ) = (k : ℝ) * Real.log (q : ℝ)) :
    p = q := by
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hq0 : 0 < (q : ℝ) := by exact_mod_cast hq.pos
  have he : (p : ℝ)^l = (q : ℝ)^k := by
    apply Real.strictMonoOn_log.injOn
    · exact pow_pos hp0 _
    · exact pow_pos hq0 _
    · simpa only [Real.log_pow] using h
  have hn : p^l = q^k := by exact_mod_cast he
  have hd : p ∣ p^l := by
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl
    exact ⟨p^r, by rw [pow_succ, mul_comm]⟩
  rw [hn] at hd
  exact Nat.prime_eq_prime_of_dvd_pow hp hq hd

private theorem collision_unique_oriented {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    {z w : ℂ} (hzw : z ≠ w) (hle : w.im ≤ z.im)
    (h1 : node p z = node p w) (h2 : node q z = node q w) : p = q := by
  obtain ⟨k,hk,ha⟩ := collision_period hp hzw hle h1
  obtain ⟨l,hl,hb⟩ := collision_period hq hzw hle h2
  have hc : ((l : ℝ)*Real.log (p : ℝ) -
      (k : ℝ)*Real.log (q : ℝ)) * (2*Real.pi) = 0 := by
    nlinarith only [congrArg (fun x : ℝ => x * Real.log (q : ℝ)) ha,
      congrArg (fun x : ℝ => x * Real.log (p : ℝ)) hb]
  have hpi : (2*Real.pi : ℝ) ≠ 0 := by positivity
  exact prime_eq_of_log_relation hp hq hl
    (sub_eq_zero.mp ((mul_eq_zero.mp hc).resolve_right hpi))

/-- Each pair of distinct Mellin labels has at most one bad prime. -/
theorem collision_unique {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    {z w : ℂ} (hzw : z ≠ w)
    (h1 : node p z = node p w) (h2 : node q z = node q w) : p = q := by
  rcases le_total w.im z.im with h | h
  · exact collision_unique_oriented hp hq hzw h h1 h2
  · exact collision_unique_oriented hp hq hzw.symm h h1.symm h2.symm

/-- Uniform avoidance for a finite packet: primes can be chosen arbitrarily
large. This is stronger than merely no common alias at two primes. -/
theorem exists_separating_prime {I : Type*} [Fintype I] (z : I → ℂ)
    (hz : Function.Injective z) (L : ℕ) :
    ∃ p : ℕ, L ≤ p ∧ p.Prime ∧ Function.Injective (fun i => node p (z i)) := by
  classical
  let Bad (ij : I × I) (p : ℕ) : Prop :=
    p.Prime ∧ ij.1 ≠ ij.2 ∧ node p (z ij.1) = node p (z ij.2)
  let bad (ij : I × I) : ℕ :=
    if h : ∃ p, Bad ij p then Classical.choose h else 0
  obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes
    (L + (∑ ij, bad ij) + 1)
  refine ⟨p, by omega, hprime, ?_⟩
  intro i j hij
  by_contra hne
  have hex : ∃ q, Bad (i,j) q := ⟨p,hprime,hne,hij⟩
  have hq := Classical.choose_spec hex
  have he : bad (i,j) = p := by
    dsimp [bad]
    simp only [hex, dite_true]
    exact collision_unique hq.1 hprime (fun h => hne (hz h)) hq.2.2 hij
  have hb : bad (i,j) ≤ ∑ ij, bad ij :=
    Finset.single_le_sum (fun ij _ => Nat.zero_le (bad ij)) (Finset.mem_univ _)
  omega

/-- Positive powers 1,...,n suffice, by absorbing the nonzero node into the
coefficient and applying mathlib's Vandermonde nullspace lemma. -/
theorem positive_power_separation {n : ℕ} (a : Fin n → ℂ)
    (ha : Function.Injective a) (hn : ∀ i, a i ≠ 0) (v : Fin n → ℂ)
    (hv : ∀ m : Fin n, ∑ i, v i * a i ^ ((m : ℕ)+1) = 0) : v = 0 := by
  have h : (fun i => v i * a i) = 0 :=
    Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero ha (by
      intro m
      calc
        (∑ i, (v i * a i) * a i ^ (m : ℕ)) =
            ∑ i, v i * a i ^ ((m : ℕ)+1) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [pow_succ]
          ring
        _ = 0 := hv m)
  funext i
  exact (mul_eq_zero.mp (congrFun h i)).resolve_right (hn i)

theorem finite_prime_power_separation {n : ℕ} (z : Fin n → ℂ)
    (hz : Function.Injective z) :
    ∃ p : ℕ, p.Prime ∧ ∀ v : Fin n → ℂ,
      (∀ m : Fin n, ∑ i, v i * node p (z i)^((m : ℕ)+1) = 0) → v = 0 := by
  obtain ⟨p,_,hp,hi⟩ := exists_separating_prime z hz 0
  exact ⟨p,hp,fun v hv => positive_power_separation _ hi (fun i => node_ne_zero p (z i)) v hv⟩

end InfoGeometry.Canonical.PrimeMellinSeparation
