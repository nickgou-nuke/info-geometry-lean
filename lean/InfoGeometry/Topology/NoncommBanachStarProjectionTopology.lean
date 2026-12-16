/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Contributors
-/
import Mathlib.RingTheory.Binomial
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Algebra.Star.Unitary
import Mathlib.Basic.Real.Star
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.UnitInterval
import Mathlib.Tactic.NoncommRing
import InfoGeometry.Algebraic.NoncommMoritaPeirceEquivalence
import InfoGeometry.Topology.NoncommBanachIdempotentTopology

/-!
# Sz.-Nagy–Kato Unitary Equivalence and Topological Rigidity of Projections in Banach *-Algebras

This file develops the noncommutative unitary perturbation theory and homotopy invariance of
self-adjoint projections (`p * p = p ∧ star p = p`) over arbitrary noncommutative rings and
real Banach *-algebras `[NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [StarRing A]
[ContinuousStar A] [StarModule ℝ A]`, with no commutativity or finite-dimensional matrix
assumptions:

1. **Algebraic Star–Kato Identities** (`[Ring A] [StarRing A]`):
   - `star_katoIntertwiner`, `star_katoIntertwiner_mul_self`, `katoIntertwiner_mul_star_self`
     (`katoIntertwiner p q * star (katoIntertwiner p q) = 1 - (p - q) * (p - q)`),
   - commutation with `(p - q) * (p - q)` (`commute_sub_sq_left`, `commute_sub_sq_right`,
     `commute_sub_sq_katoIntertwiner`),
   - unitary equivalence `UnitaryEquivProj` and its embedding into Murray–von Neumann equivalence
     `starEquivProj_of_unitaryEquivProj`.
2. **Noncommutative Binomial Inverse Square Root Series** `(1 - x)^(-1/2)` for `‖x‖ < 1`:
   - `invSqrtCoeff n := (-1 : ℝ) ^ n * Ring.choose (-1 / 2 : ℝ) n`, `abs_invSqrtCoeff_le_one`,
   - Cauchy-product identity `sum_antidiagonal_invSqrtCoeff` via Chu–Vandermonde `Ring.add_choose_eq`,
   - `invSqrtOneSub_mul_self_eq_geom`, `invSqrtOneSub_sq_mul_one_sub`,
     `one_sub_mul_invSqrtOneSub_sq`, `commute_invSqrtOneSub`, and `star_invSqrtOneSub`.
3. **Sz.-Nagy–Kato Unitary Intertwiner & Topological Rigidity** on
   `Proj A := {p : A // p * p = p ∧ star p = p}`:
   - whenever `‖p - q‖ < 1`, `szNagyKatoUnitary p q := invSqrtOneSub ((p - q) * (p - q)) * katoIntertwiner p q`
     lies in `unitary A` and conjugates `q` to `p` (`szNagyKatoUnitary_mem_unitary`,
     `szNagyKatoUnitary_conj`),
   - `UnitaryEquivProj` and `StarEquivProj` classes in `Proj A` are clopen (`IsClopen`),
   - connected families `C(X, Proj A)` and path homotopies `C(unitInterval, Proj A)` preserve
     unitary equivalence and Murray–von Neumann projection equivalence.
-/

namespace InfoGeometry.Topology.NoncommBanachStarProjection

open InfoGeometry.Algebraic.NoncommMoritaPeirce
open InfoGeometry.Topology.NoncommBanachIdempotent

section StarKatoAlgebra

variable {A : Type*} [Ring A] [StarRing A]

lemma star_katoIntertwiner {p q : A} (hp_star : star p = p) (hq_star : star q = q) :
    star (katoIntertwiner p q) = katoIntertwiner q p := by
  unfold katoIntertwiner
  simp only [star_add, star_mul, star_sub, star_one, hp_star, hq_star]

lemma star_katoIntertwiner_mul_self {p q : A} (hp : p * p = p) (hq : q * q = q)
    (hp_star : star p = p) (hq_star : star q = q) :
    star (katoIntertwiner p q) * katoIntertwiner p q = 1 - (p - q) * (p - q) := by
  rw [star_katoIntertwiner hp_star hq_star]
  unfold katoIntertwiner
  have hp1 : p * (1 - p) = 0 := by
    calc p * (1 - p) = p - p * p := by noncomm_ring
      _ = 0 := by rw [hp, sub_self]
  have h1p : (1 - p) * p = 0 := by
    calc (1 - p) * p = p - p * p := by noncomm_ring
      _ = 0 := by rw [hp, sub_self]
  have h1p_sq : (1 - p) * (1 - p) = 1 - p := by
    calc (1 - p) * (1 - p) = 1 - p - (p - p * p) := by noncomm_ring
      _ = 1 - p := by rw [hp, sub_self, sub_zero]
  have hprod : (q * p + (1 - q) * (1 - p)) * (p * q + (1 - p) * (1 - q)) =
      q * (p * p) * q + q * (p * (1 - p)) * (1 - q) +
        (1 - q) * ((1 - p) * p) * q + (1 - q) * ((1 - p) * (1 - p)) * (1 - q) := by
    noncomm_ring
  rw [hprod, hp, hp1, h1p, h1p_sq]
  calc q * p * q + q * 0 * (1 - q) + (1 - q) * 0 * q + (1 - q) * (1 - p) * (1 - q)
      = 1 - (p + q - p * q - q * p) + (q * q - q) := by noncomm_ring
    _ = 1 - (p + q - p * q - q * p) := by rw [hq, sub_self, add_zero]
    _ = 1 - (p * p + q * q - p * q - q * p) := by rw [hp, hq]
    _ = 1 - (p - q) * (p - q) := by noncomm_ring

lemma katoIntertwiner_mul_star_self {p q : A} (hp : p * p = p) (hq : q * q = q)
    (hp_star : star p = p) (hq_star : star q = q) :
    katoIntertwiner p q * star (katoIntertwiner p q) = 1 - (p - q) * (p - q) := by
  rw [star_katoIntertwiner hp_star hq_star]
  have hsym := star_katoIntertwiner_mul_self hq hp hq_star hp_star
  rw [star_katoIntertwiner hq_star hp_star] at hsym
  calc katoIntertwiner p q * katoIntertwiner q p
      = 1 - (q - p) * (q - p) := hsym
    _ = 1 - (p - q) * (p - q) := by noncomm_ring

omit [StarRing A] in
lemma commute_sub_sq_left {p q : A} (hp : p * p = p) (hq : q * q = q) :
    Commute p ((p - q) * (p - q)) := by
  rw [commute_iff_eq]
  calc p * ((p - q) * (p - q))
      = (p * p) * p - (p * p) * q - p * q * p + p * (q * q) := by noncomm_ring
    _ = p - p * q - p * q * p + p * q := by rw [hp, hp, hq]
    _ = p - p * q * p := by noncomm_ring
    _ = (p * p) * p - p * q * p - q * (p * p) + (q * q) * p := by rw [hp, hp, hq]; noncomm_ring
    _ = ((p - q) * (p - q)) * p := by noncomm_ring

omit [StarRing A] in
lemma commute_sub_sq_right {p q : A} (hp : p * p = p) (hq : q * q = q) :
    Commute q ((p - q) * (p - q)) := by
  have h := commute_sub_sq_left hq hp
  rw [commute_iff_eq] at h ⊢
  calc q * ((p - q) * (p - q))
      = q * ((q - p) * (q - p)) := by noncomm_ring
    _ = ((q - p) * (q - p)) * q := h
    _ = ((p - q) * (p - q)) * q := by noncomm_ring

omit [StarRing A] in
lemma commute_sub_sq_katoIntertwiner {p q : A} (hp : p * p = p) (hq : q * q = q) :
    Commute (katoIntertwiner p q) ((p - q) * (p - q)) := by
  unfold katoIntertwiner
  have hp_c := commute_sub_sq_left hp hq
  have hq_c := commute_sub_sq_right hp hq
  exact (hp_c.mul_left hq_c).add_left ((Commute.one_left _).sub_left hp_c |>.mul_left
    ((Commute.one_left _).sub_left hq_c))

/-- Unitary equivalence of self-adjoint projections over any noncommutative `StarRing A`. -/
def UnitaryEquivProj (p q : A) : Prop :=
  p * p = p ∧ star p = p ∧ q * q = q ∧ star q = q ∧
    ∃ u : A, u ∈ unitary A ∧ u * q * star u = p

theorem unitaryEquivProj_refl {p : A} (hp : p * p = p) (hp_star : star p = p) :
    UnitaryEquivProj p p :=
  ⟨hp, hp_star, hp, hp_star, 1, (unitary A).one_mem, by simp⟩

theorem unitaryEquivProj_symm {p q : A} (h : UnitaryEquivProj p q) :
    UnitaryEquivProj q p := by
  rcases h with ⟨hp, hp_star, hq, hq_star, u, hu, hconj⟩
  refine ⟨hq, hq_star, hp, hp_star, star u, Unitary.star_mem hu, ?_⟩
  have hu_mem : star u * u = 1 := Unitary.star_mul_self_of_mem hu
  calc star u * p * star (star u)
      = star u * (u * q * star u) * u := by rw [hconj, star_star]
    _ = (star u * u) * q * (star u * u) := by noncomm_ring
    _ = 1 * q * 1 := by rw [hu_mem]
    _ = q := by simp

theorem unitaryEquivProj_trans {p q r : A}
    (hpq : UnitaryEquivProj p q) (hqr : UnitaryEquivProj q r) :
    UnitaryEquivProj p r := by
  rcases hpq with ⟨hp, hp_star, _, _, u₁, hu₁, hconj₁⟩
  rcases hqr with ⟨_, _, hr, hr_star, u₂, hu₂, hconj₂⟩
  refine ⟨hp, hp_star, hr, hr_star, u₁ * u₂, (unitary A).mul_mem hu₁ hu₂, ?_⟩
  calc (u₁ * u₂) * r * star (u₁ * u₂)
      = u₁ * (u₂ * r * star u₂) * star u₁ := by simp [star_mul, mul_assoc]
    _ = u₁ * q * star u₁ := by rw [hconj₂]
    _ = p := hconj₁

/-- Every pair of unitarily equivalent projections is Murray–von Neumann star-equivalent
(`StarEquivProj p q`). -/
theorem starEquivProj_of_unitaryEquivProj {p q : A} (h : UnitaryEquivProj p q) :
    StarEquivProj p q := by
  rcases h with ⟨hp, hp_star, hq, hq_star, u, hu, hconj⟩
  have hu_mem : star u * u = 1 := Unitary.star_mul_self_of_mem hu
  refine starEquivProj_of_partialIsometry hp hq hp_star hq_star (u := u * q) ?_ ?_
  · calc (u * q) * star (u * q)
        = u * (q * q) * star u := by simp [star_mul, hq_star, mul_assoc]
      _ = u * q * star u := by rw [hq]
      _ = p := hconj
  · calc star (u * q) * (u * q)
        = q * (star u * u) * q := by simp [star_mul, hq_star, mul_assoc]
      _ = q * 1 * q := by rw [hu_mem]
      _ = q := by rw [mul_one, hq]

end StarKatoAlgebra

section InvSqrtSeries

/-- Real Taylor coefficients `(-1)^n * choose (-1/2) n = (2n)! / (4^n * (n!)^2)` of `(1 - x)^(-1/2)`. -/
noncomputable def invSqrtCoeff (n : ℕ) : ℝ :=
  (-1 : ℝ) ^ n * Ring.choose (-1 / 2 : ℝ) n

@[simp]
lemma invSqrtCoeff_zero : invSqrtCoeff 0 = 1 := by
  simp [invSqrtCoeff]

lemma invSqrtCoeff_succ (n : ℕ) :
    ((n : ℝ) + 1) * invSqrtCoeff (n + 1) = ((n : ℝ) + 1 / 2) * invSqrtCoeff n := by
  have h1 := Ring.descPochhammer_eq_factorial_smul_choose (-1 / 2 : ℝ) (n + 1)
  have h0 := Ring.descPochhammer_eq_factorial_smul_choose (-1 / 2 : ℝ) n
  have hsmev : (descPochhammer ℤ (n + 1)).smeval (-1 / 2 : ℝ) =
      (descPochhammer ℤ n).smeval (-1 / 2 : ℝ) * (-1 / 2 - (n : ℝ)) := by
    rw [descPochhammer_succ_right, Polynomial.smeval_mul]
    simp only [Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast,
      pow_one, pow_zero]
    ring
  rw [h1, h0, nsmul_eq_mul, nsmul_eq_mul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one] at hsmev
  have hfac : ((n.factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hchoose : ((n : ℝ) + 1) * Ring.choose (-1 / 2 : ℝ) (n + 1) =
      (-1 / 2 - (n : ℝ)) * Ring.choose (-1 / 2 : ℝ) n := by
    apply mul_left_cancel₀ hfac
    nlinarith [hsmev]
  unfold invSqrtCoeff
  calc ((n : ℝ) + 1) * ((-1 : ℝ) ^ (n + 1) * Ring.choose (-1 / 2 : ℝ) (n + 1))
      = (-1 : ℝ) ^ (n + 1) * (((n : ℝ) + 1) * Ring.choose (-1 / 2 : ℝ) (n + 1)) := by ring
    _ = (-1 : ℝ) ^ (n + 1) * ((-1 / 2 - (n : ℝ)) * Ring.choose (-1 / 2 : ℝ) n) := by rw [hchoose]
    _ = ((n : ℝ) + 1 / 2) * ((-1 : ℝ) ^ n * Ring.choose (-1 / 2 : ℝ) n) := by
          rw [pow_succ]; ring

lemma invSqrtCoeff_pos (n : ℕ) : 0 < invSqrtCoeff n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := invSqrtCoeff_succ n
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hnum : (0 : ℝ) < ((n : ℝ) + 1 / 2) * invSqrtCoeff n := by positivity
    nlinarith

lemma invSqrtCoeff_le_one (n : ℕ) : invSqrtCoeff n ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := invSqrtCoeff_succ n
    have hpos : 0 < invSqrtCoeff n := invSqrtCoeff_pos n
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hle : ((n : ℝ) + 1 / 2) * invSqrtCoeff n ≤ ((n : ℝ) + 1) * 1 := by
      have h1 : (n : ℝ) + 1 / 2 ≤ (n : ℝ) + 1 := by linarith
      nlinarith
    nlinarith

lemma abs_invSqrtCoeff_le_one (n : ℕ) : |invSqrtCoeff n| ≤ 1 := by
  rw [abs_of_pos (invSqrtCoeff_pos n)]
  exact invSqrtCoeff_le_one n

/-- Chu–Vandermonde / Cauchy-product identity `∑_{k+l=n} c_k c_l = 1` for `(1 - x)^(-1/2)`. -/
theorem sum_antidiagonal_invSqrtCoeff (n : ℕ) :
    ∑ kl ∈ Finset.antidiagonal n, invSqrtCoeff kl.1 * invSqrtCoeff kl.2 = 1 := by
  have hterm : ∀ kl ∈ Finset.antidiagonal n,
      invSqrtCoeff kl.1 * invSqrtCoeff kl.2 =
        (-1 : ℝ) ^ n * (Ring.choose (-1 / 2 : ℝ) kl.1 * Ring.choose (-1 / 2 : ℝ) kl.2) := by
    intro kl hkl
    have hadd : kl.1 + kl.2 = n := Finset.mem_antidiagonal.mp hkl
    unfold invSqrtCoeff
    calc ((-1 : ℝ) ^ kl.1 * Ring.choose (-1 / 2 : ℝ) kl.1) *
          ((-1 : ℝ) ^ kl.2 * Ring.choose (-1 / 2 : ℝ) kl.2)
        = ((-1 : ℝ) ^ kl.1 * (-1 : ℝ) ^ kl.2) *
            (Ring.choose (-1 / 2 : ℝ) kl.1 * Ring.choose (-1 / 2 : ℝ) kl.2) := by ring
      _ = (-1 : ℝ) ^ (kl.1 + kl.2) *
            (Ring.choose (-1 / 2 : ℝ) kl.1 * Ring.choose (-1 / 2 : ℝ) kl.2) := by rw [pow_add]
      _ = (-1 : ℝ) ^ n * (Ring.choose (-1 / 2 : ℝ) kl.1 * Ring.choose (-1 / 2 : ℝ) kl.2) := by
            rw [hadd]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  rw [← Ring.add_choose_eq n (Commute.all (-1 / 2 : ℝ) (-1 / 2))]
  have hhalf : (-1 / 2 : ℝ) + (-1 / 2 : ℝ) = -(1 : ℝ) := by norm_num
  rw [hhalf, Ring.choose_neg]
  have harg : (1 : ℝ) + (n : ℝ) - 1 = ((n : ℕ) : ℝ) := by ring
  rw [harg, Ring.choose_natCast, Nat.choose_self, Nat.cast_one,
    Units.smul_def, zsmul_one, Int.cast_negOnePow_natCast, ← mul_pow]
  norm_num

section BanachSeries

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

/-- Noncommutative power series `(1 - x)^(-1/2) = ∑' n, invSqrtCoeff n • x ^ n`. -/
noncomputable def invSqrtOneSub (x : A) : A :=
  ∑' n : ℕ, invSqrtCoeff n • x ^ n

theorem summable_norm_invSqrtCoeff_smul {x : A} (hx : ‖x‖ < 1) :
    Summable fun n : ℕ => ‖invSqrtCoeff n • x ^ n‖ := by
  rw [← summable_nat_add_iff 1]
  have hgeom : Summable fun n : ℕ => ‖x‖ ^ (n + 1) :=
    (summable_geometric_of_lt_one (norm_nonneg x) hx).comp_injective (fun _ _ h => Nat.succ.inj h)
  refine hgeom.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
  calc ‖invSqrtCoeff (n + 1) • x ^ (n + 1)‖
      = ‖invSqrtCoeff (n + 1)‖ * ‖x ^ (n + 1)‖ := norm_smul _ _
    _ = |invSqrtCoeff (n + 1)| * ‖x ^ (n + 1)‖ := by rw [Real.norm_eq_abs]
    _ ≤ 1 * ‖x ^ (n + 1)‖ := by gcongr; exact abs_invSqrtCoeff_le_one (n + 1)
    _ = ‖x ^ (n + 1)‖ := one_mul _
    _ ≤ ‖x‖ ^ (n + 1) := norm_pow_le' x (Nat.succ_pos n)

theorem summable_invSqrtCoeff_smul [CompleteSpace A] {x : A} (hx : ‖x‖ < 1) :
    Summable fun n : ℕ => invSqrtCoeff n • x ^ n :=
  (summable_norm_invSqrtCoeff_smul hx).of_norm

theorem invSqrtOneSub_mul_self_eq_geom [CompleteSpace A] {x : A} (hx : ‖x‖ < 1) :
    invSqrtOneSub x * invSqrtOneSub x = ∑' n : ℕ, x ^ n := by
  unfold invSqrtOneSub
  have hnorm := summable_norm_invSqrtCoeff_smul hx
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hnorm hnorm]
  refine tsum_congr fun n => ?_
  have hterm : ∀ kl ∈ Finset.antidiagonal n,
      (invSqrtCoeff kl.1 • x ^ kl.1) * (invSqrtCoeff kl.2 • x ^ kl.2) =
        (invSqrtCoeff kl.1 * invSqrtCoeff kl.2) • x ^ n := by
    intro kl hkl
    have hadd : kl.1 + kl.2 = n := Finset.mem_antidiagonal.mp hkl
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, ← pow_add, hadd]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_smul, sum_antidiagonal_invSqrtCoeff, one_smul]

theorem invSqrtOneSub_sq_mul_one_sub [CompleteSpace A] {x : A} (hx : ‖x‖ < 1) :
    (invSqrtOneSub x * invSqrtOneSub x) * (1 - x) = 1 := by
  rw [invSqrtOneSub_mul_self_eq_geom hx, geom_series_mul_neg x hx]

theorem one_sub_mul_invSqrtOneSub_sq [CompleteSpace A] {x : A} (hx : ‖x‖ < 1) :
    (1 - x) * (invSqrtOneSub x * invSqrtOneSub x) = 1 := by
  rw [invSqrtOneSub_mul_self_eq_geom hx, mul_neg_geom_series x hx]

theorem commute_invSqrtOneSub [CompleteSpace A] {a x : A} (hx : ‖x‖ < 1) (hax : Commute a x) :
    Commute a (invSqrtOneSub x) := by
  rw [commute_iff_eq]
  unfold invSqrtOneSub
  have hs := summable_invSqrtCoeff_smul hx
  rw [← hs.tsum_mul_left a, ← hs.tsum_mul_right a]
  refine tsum_congr fun n => ?_
  rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, (hax.pow_right n).eq]

theorem star_invSqrtOneSub [StarRing A] [ContinuousStar A] [StarModule ℝ A]
    {x : A} (hx_star : star x = x) :
    star (invSqrtOneSub x) = invSqrtOneSub x := by
  unfold invSqrtOneSub
  rw [tsum_star]
  refine tsum_congr fun n => ?_
  rw [star_smul, star_trivial, star_pow, hx_star]

end BanachSeries

end InvSqrtSeries

section SzNagyKatoUnitary

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  [StarRing A] [ContinuousStar A] [StarModule ℝ A]

/-- Sz.-Nagy–Kato unitary intertwiner `(1 - (p - q)^2)^(-1/2) * (p q + (1 - p)(1 - q))`
in any real Banach *-algebra. -/
noncomputable def szNagyKatoUnitary (p q : A) : A :=
  invSqrtOneSub ((p - q) * (p - q)) * katoIntertwiner p q

omit [NormedAlgebra ℝ A] [CompleteSpace A] [StarRing A] [ContinuousStar A] [StarModule ℝ A] in
private lemma norm_sub_sq_lt_one {p q : A} (hnorm : ‖p - q‖ < 1) :
    ‖(p - q) * (p - q)‖ < 1 := by
  calc ‖(p - q) * (p - q)‖
      ≤ ‖p - q‖ * ‖p - q‖ := norm_mul_le _ _
    _ ≤ ‖p - q‖ := mul_le_of_le_one_left (norm_nonneg _) (le_of_lt hnorm)
    _ < 1 := hnorm

/-- Whenever `‖p - q‖ < 1`, `szNagyKatoUnitary p q` belongs to `unitary A`. -/
theorem szNagyKatoUnitary_mem_unitary {p q : A} (hp : p * p = p) (hq : q * q = q)
    (hp_star : star p = p) (hq_star : star q = q) (hnorm : ‖p - q‖ < 1) :
    szNagyKatoUnitary p q ∈ unitary A := by
  let x : A := (p - q) * (p - q)
  have hsz : szNagyKatoUnitary p q = invSqrtOneSub x * katoIntertwiner p q := rfl
  have hx : ‖x‖ < 1 := norm_sub_sq_lt_one hnorm
  have hx_star : star x = x := by
    simp only [x, star_mul, star_sub, hp_star, hq_star]
  have hs_star : star (invSqrtOneSub x) = invSqrtOneSub x := star_invSqrtOneSub hx_star
  have hk_comm : katoIntertwiner p q * invSqrtOneSub x = invSqrtOneSub x * katoIntertwiner p q :=
    (commute_invSqrtOneSub hx (commute_sub_sq_katoIntertwiner hp hq)).eq
  have h1x_comm : (1 - x) * invSqrtOneSub x = invSqrtOneSub x * (1 - x) :=
    (commute_invSqrtOneSub hx ((Commute.one_left x).sub_left (Commute.refl x))).eq
  rw [Unitary.mem_iff]
  refine ⟨?_, ?_⟩
  · have hleft : star (szNagyKatoUnitary p q) * szNagyKatoUnitary p q =
        star (katoIntertwiner p q) * (invSqrtOneSub x * (invSqrtOneSub x * katoIntertwiner p q)) := by
      rw [hsz, star_mul, hs_star]
      simp only [mul_assoc]
    rw [hleft]
    calc star (katoIntertwiner p q) * (invSqrtOneSub x * (invSqrtOneSub x * katoIntertwiner p q))
        = star (katoIntertwiner p q) * (invSqrtOneSub x * (katoIntertwiner p q * invSqrtOneSub x)) := by
            rw [hk_comm]
      _ = star (katoIntertwiner p q) * ((katoIntertwiner p q * invSqrtOneSub x) * invSqrtOneSub x) := by
            rw [← mul_assoc (invSqrtOneSub x) (katoIntertwiner p q), ← hk_comm]
      _ = (star (katoIntertwiner p q) * katoIntertwiner p q) *
            (invSqrtOneSub x * invSqrtOneSub x) := by simp only [mul_assoc]
      _ = (1 - x) * (invSqrtOneSub x * invSqrtOneSub x) := by
            rw [star_katoIntertwiner_mul_self hp hq hp_star hq_star]
      _ = 1 := one_sub_mul_invSqrtOneSub_sq hx
  · have hright : szNagyKatoUnitary p q * star (szNagyKatoUnitary p q) =
        invSqrtOneSub x * ((katoIntertwiner p q * star (katoIntertwiner p q)) * invSqrtOneSub x) := by
      rw [hsz, star_mul, hs_star]
      simp only [mul_assoc]
    rw [hright, katoIntertwiner_mul_star_self hp hq hp_star hq_star]
    calc invSqrtOneSub x * ((1 - x) * invSqrtOneSub x)
        = (invSqrtOneSub x * (1 - x)) * invSqrtOneSub x := by rw [mul_assoc]
      _ = ((1 - x) * invSqrtOneSub x) * invSqrtOneSub x := by rw [h1x_comm]
      _ = (1 - x) * (invSqrtOneSub x * invSqrtOneSub x) := by rw [mul_assoc]
      _ = 1 := one_sub_mul_invSqrtOneSub_sq hx

/-- Whenever `‖p - q‖ < 1`, `szNagyKatoUnitary p q` conjugates `q` directly onto `p`. -/
theorem szNagyKatoUnitary_conj {p q : A} (hp : p * p = p) (hq : q * q = q)
    (hp_star : star p = p) (hq_star : star q = q) (hnorm : ‖p - q‖ < 1) :
    szNagyKatoUnitary p q * q * star (szNagyKatoUnitary p q) = p := by
  let x : A := (p - q) * (p - q)
  have hsz : szNagyKatoUnitary p q = invSqrtOneSub x * katoIntertwiner p q := rfl
  have hx : ‖x‖ < 1 := norm_sub_sq_lt_one hnorm
  have hx_star : star x = x := by
    simp only [x, star_mul, star_sub, hp_star, hq_star]
  have hs_star : star (invSqrtOneSub x) = invSqrtOneSub x := star_invSqrtOneSub hx_star
  have hp_comm : p * invSqrtOneSub x = invSqrtOneSub x * p :=
    (commute_invSqrtOneSub hx (commute_sub_sq_left hp hq)).eq
  have h1x_comm : (1 - x) * invSqrtOneSub x = invSqrtOneSub x * (1 - x) :=
    (commute_invSqrtOneSub hx ((Commute.one_left x).sub_left (Commute.refl x))).eq
  have hstart : szNagyKatoUnitary p q * q * star (szNagyKatoUnitary p q) =
      invSqrtOneSub x * ((katoIntertwiner p q * q) * (star (katoIntertwiner p q) * invSqrtOneSub x)) := by
    rw [hsz, star_mul, hs_star]
    simp only [mul_assoc]
  rw [hstart, ← mul_katoIntertwiner hp hq]
  calc invSqrtOneSub x * ((p * katoIntertwiner p q) * (star (katoIntertwiner p q) * invSqrtOneSub x))
      = (invSqrtOneSub x * p) * ((katoIntertwiner p q * star (katoIntertwiner p q)) * invSqrtOneSub x) := by
          simp only [mul_assoc]
    _ = (p * invSqrtOneSub x) * ((1 - x) * invSqrtOneSub x) := by
          rw [hp_comm, katoIntertwiner_mul_star_self hp hq hp_star hq_star]
    _ = p * ((invSqrtOneSub x * (1 - x)) * invSqrtOneSub x) := by simp only [mul_assoc]
    _ = p * (((1 - x) * invSqrtOneSub x) * invSqrtOneSub x) := by rw [h1x_comm]
    _ = p * ((1 - x) * (invSqrtOneSub x * invSqrtOneSub x)) := by simp only [mul_assoc]
    _ = p * 1 := by rw [one_sub_mul_invSqrtOneSub_sq hx]
    _ = p := mul_one p

/-- **Sz.-Nagy–Kato norm-1 unitary equivalence theorem**: any two projections within norm
distance `< 1` are unitarily equivalent. -/
theorem unitaryEquivProj_of_norm_sub_lt_one {p q : A} (hp : p * p = p) (hq : q * q = q)
    (hp_star : star p = p) (hq_star : star q = q) (hnorm : ‖p - q‖ < 1) :
    UnitaryEquivProj p q :=
  ⟨hp, hp_star, hq, hq_star, szNagyKatoUnitary p q,
    szNagyKatoUnitary_mem_unitary hp hq hp_star hq_star hnorm,
    szNagyKatoUnitary_conj hp hq hp_star hq_star hnorm⟩

/-- Any two projections within norm distance `< 1` are Murray–von Neumann star-equivalent. -/
theorem starEquivProj_of_norm_sub_lt_one {p q : A} (hp : p * p = p) (hq : q * q = q)
    (hp_star : star p = p) (hq_star : star q = q) (hnorm : ‖p - q‖ < 1) :
    StarEquivProj p q :=
  starEquivProj_of_unitaryEquivProj
    (unitaryEquivProj_of_norm_sub_lt_one hp hq hp_star hq_star hnorm)

end SzNagyKatoUnitary

section ProjectionSpaceTopology

variable (A : Type*) [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  [StarRing A] [ContinuousStar A] [StarModule ℝ A]

/-- The subspace `Proj A := {p : A // p * p = p ∧ star p = p}` of self-adjoint projections. -/
abbrev Proj := {p : A // p * p = p ∧ star p = p}

variable {A}

theorem isOpen_unitaryEquivClass (p₀ : Proj A) :
    IsOpen {q : Proj A | UnitaryEquivProj p₀.1 q.1} := by
  rw [Metric.isOpen_iff]
  intro q₀ hq₀
  refine ⟨1, one_pos, fun q hq => ?_⟩
  rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm] at hq
  have hu : UnitaryEquivProj q.1 q₀.1 :=
    unitaryEquivProj_of_norm_sub_lt_one q.2.1 q₀.2.1 q.2.2 q₀.2.2 hq
  exact unitaryEquivProj_trans hq₀ (unitaryEquivProj_symm hu)

theorem isClopen_unitaryEquivClass (p₀ : Proj A) :
    IsClopen {q : Proj A | UnitaryEquivProj p₀.1 q.1} := by
  refine ⟨?_, isOpen_unitaryEquivClass p₀⟩
  rw [← isOpen_compl_iff]
  have hcompl : ({q : Proj A | UnitaryEquivProj p₀.1 q.1})ᶜ =
      ⋃ (r : Proj A) (_ : ¬ UnitaryEquivProj p₀.1 r.1),
        {q : Proj A | UnitaryEquivProj r.1 q.1} := by
    ext q
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    constructor
    · intro hne
      exact ⟨q, hne, unitaryEquivProj_refl q.2.1 q.2.2⟩
    · rintro ⟨r, hr, hrq⟩ hp
      exact hr (unitaryEquivProj_trans hp (unitaryEquivProj_symm hrq))
  rw [hcompl]
  exact isOpen_iUnion fun r => isOpen_iUnion fun _ => isOpen_unitaryEquivClass r

theorem isOpen_starEquivClass (p₀ : Proj A) :
    IsOpen {q : Proj A | StarEquivProj p₀.1 q.1} := by
  rw [Metric.isOpen_iff]
  intro q₀ hq₀
  refine ⟨1, one_pos, fun q hq => ?_⟩
  rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm] at hq
  have hs : StarEquivProj q.1 q₀.1 :=
    starEquivProj_of_norm_sub_lt_one q.2.1 q₀.2.1 q.2.2 q₀.2.2 hq
  exact starEquivProj_trans hq₀ (starEquivProj_symm hs)

theorem isClopen_starEquivClass (p₀ : Proj A) :
    IsClopen {q : Proj A | StarEquivProj p₀.1 q.1} := by
  refine ⟨?_, isOpen_starEquivClass p₀⟩
  rw [← isOpen_compl_iff]
  have hcompl : ({q : Proj A | StarEquivProj p₀.1 q.1})ᶜ =
      ⋃ (r : Proj A) (_ : ¬ StarEquivProj p₀.1 r.1),
        {q : Proj A | StarEquivProj r.1 q.1} := by
    ext q
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    constructor
    · intro hne
      exact ⟨q, hne, starEquivProj_refl q.2.1 q.2.2⟩
    · rintro ⟨r, hr, hrq⟩ hp
      exact hr (starEquivProj_trans hp (starEquivProj_symm hrq))
  rw [hcompl]
  exact isOpen_iUnion fun r => isOpen_iUnion fun _ => isOpen_starEquivClass r

/-- **Connected invariance of unitary equivalence**: any continuous family `γ : C(X, Proj A)`
from a preconnected space keeps all projections unitarily equivalent in `unitary A`. -/
theorem connected_unitaryEquivProj {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    (γ : C(X, Proj A)) (x₀ x₁ : X) : UnitaryEquivProj (γ x₀).1 (γ x₁).1 := by
  let S : Set X := γ ⁻¹' {q : Proj A | UnitaryEquivProj (γ x₀).1 q.1}
  have hclopen : IsClopen S := (isClopen_unitaryEquivClass (γ x₀)).preimage γ.continuous
  rcases isClopen_iff.mp hclopen with hemp | huniv
  · have hx₀ : x₀ ∈ S := unitaryEquivProj_refl (γ x₀).2.1 (γ x₀).2.2
    rw [hemp] at hx₀
    exact False.elim hx₀
  · have hx₁ : x₁ ∈ S := huniv.symm ▸ Set.mem_univ x₁
    exact hx₁

/-- **Connected invariance of Murray–von Neumann star-equivalence** for continuous families
of projections over any preconnected base. -/
theorem connected_starEquivProj {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    (γ : C(X, Proj A)) (x₀ x₁ : X) : StarEquivProj (γ x₀).1 (γ x₁).1 := by
  let S : Set X := γ ⁻¹' {q : Proj A | StarEquivProj (γ x₀).1 q.1}
  have hclopen : IsClopen S := (isClopen_starEquivClass (γ x₀)).preimage γ.continuous
  rcases isClopen_iff.mp hclopen with hemp | huniv
  · have hx₀ : x₀ ∈ S := starEquivProj_refl (γ x₀).2.1 (γ x₀).2.2
    rw [hemp] at hx₀
    exact False.elim hx₀
  · have hx₁ : x₁ ∈ S := huniv.symm ▸ Set.mem_univ x₁
    exact hx₁

/-- **Path-homotopy invariance of unitary equivalence (`unitInterval`)**. -/
theorem homotopy_unitaryEquivProj (γ : C(unitInterval, Proj A)) :
    UnitaryEquivProj (γ 0).1 (γ 1).1 :=
  connected_unitaryEquivProj γ 0 1

/-- **Path-homotopy invariance of Murray–von Neumann star-equivalence (`unitInterval`)**. -/
theorem homotopy_starEquivProj (γ : C(unitInterval, Proj A)) :
    StarEquivProj (γ 0).1 (γ 1).1 :=
  connected_starEquivProj γ 0 1

end ProjectionSpaceTopology

end InfoGeometry.Topology.NoncommBanachStarProjection
