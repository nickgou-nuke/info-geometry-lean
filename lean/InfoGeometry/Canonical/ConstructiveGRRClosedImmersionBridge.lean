/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import GRR.ToddSeries
import GRR.GradedExp
import GRR.GradedHom
import InfoGeometry.Canonical.ProjectiveSpaceGrothendieckRing
import InfoGeometry.Canonical.GrassmannianGrothendieckRing
import InfoGeometry.Canonical.GrothendieckRiemannRochChernBridge
import InfoGeometry.Sandbox.GrothendieckRiemannRoch

/-!
# Constructive Grothendieck–Riemann–Roch & Closed Immersion Bridge

Constructive bridges connecting `GRR.ToddSeries`, `GRR.GradedExp`, and `GRR.GradedHom` with
`InfoGeometry.Topology.GrothendieckRiemannRoch`, `ProjectiveSpaceGrothendieckRing`,
`GrassmannianGrothendieckRing`, and `GrothendieckRiemannRochChernBridge`:

* **Part (a)**: A `GRR.GradedComplete (ℚ⟦X⟧)` inhabitant, the rank-`r` split Koszul / closed
  immersion identity `ch(λ_{-1} N^∨) = c_r(N) · td(N)^{-1}` in arbitrary graded-complete rings,
  and the truncated Chow/K-ring closed immersion and GRR theorems for regular linear embeddings
  `ℙ^m ↪ ℙ^n`.
* **Part (b)**: Constructive instantiation of `InfoGeometry.Topology.GrothendieckRiemannRoch` on
  `ℙⁿ → pt`, Hirzebruch–Riemann–Roch and Serre vanishing corollaries for `𝒪(d)` and `𝒪(-j)`,
  and identification of `m2_positroid_todd_class` with the degree-3 truncation of `td(ℙ³)`.
* **Part (c)**: Noncommutative-safe truncated power series evaluation `noncommExpEval` over
  arbitrary `[Ring R] [Algebra ℚ R]`, linking `ProjectiveSpaceGrothendieckRing` and
  `GrassmannianGrothendieckRing` with a concrete `Matrix (Fin 2) (Fin 2) ℝ` nilpotent realization
  and scalar projection to `GrothendieckRiemannRochChernBridge.chernCharacter`.
-/

set_option autoImplicit false

namespace InfoGeometry.Canonical.ConstructiveGRRClosedImmersionBridge

open scoped BigOperators PowerSeries

/-! ### Part (a.1): `GRR.GradedComplete` on `ℚ⟦X⟧` and General Rank-`r` Koszul Formula -/

/-- The formal power series ring `ℚ⟦X⟧` is constructively `GRR.GradedComplete`. -/
noncomputable def powerSeriesGradedComplete : GRR.GradedComplete (ℚ⟦X⟧) where
  M _ := ℚ
  comp n := PowerSeries.coeff n
  ofComps f := PowerSeries.mk f
  comp_ofComps f n := PowerSeries.coeff_mk n f
  ext _ _ h := PowerSeries.ext h
  smul_mul := smul_mul_assoc
  mul_smul := mul_smul_comm
  mul_congr n a a' b b' ha hb := by
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp_eq : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    rw [ha p.1 (by omega), hb p.2 (by omega)]
  mul_hom i j a b ha hb p hp := by
    rw [PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun q hq => ?_
    have hsum : q.1 + q.2 = p := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
    by_cases h1 : q.1 = i
    · have h2 : q.2 ≠ j := by omega
      rw [hb q.2 h2, mul_zero]
    · rw [ha q.1 h1, zero_mul]
  comp_one p hp := by
    rw [PowerSeries.coeff_one]
    split_ifs with h0
    · exact absurd h0 hp
    · rfl

/-- The multiplicative inverse of `GRR.toddSeries` in `ℚ⟦X⟧`. -/
noncomputable def toddSeriesInv : ℚ⟦X⟧ :=
  PowerSeries.invOfUnit GRR.toddSeries 1

theorem toddSeries_mul_toddSeriesInv : GRR.toddSeries * toddSeriesInv = 1 :=
  PowerSeries.mul_invOfUnit GRR.toddSeries 1 GRR.constantCoeff_toddSeries

theorem toddSeriesInv_mul_toddSeries : toddSeriesInv * GRR.toddSeries = 1 :=
  PowerSeries.invOfUnit_mul GRR.toddSeries 1 GRR.constantCoeff_toddSeries

theorem one_sub_expNeg_factorization :
    1 - GRR.expNeg = PowerSeries.X * toddSeriesInv := by
  calc
    1 - GRR.expNeg
        = (GRR.toddSeries * toddSeriesInv) * (1 - GRR.expNeg) := by
          rw [toddSeries_mul_toddSeriesInv, one_mul]
    _ = (GRR.toddSeries * (1 - GRR.expNeg)) * toddSeriesInv := by ring
    _ = PowerSeries.X * toddSeriesInv := by rw [GRR.toddSeries_mul_one_sub_expNeg]

section GeneralGradedComplete

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Chern character of the alternating exterior dual `λ_{-1} N^∨ = ∏ᵢ (1 - e^{-xᵢ})`
for a split rank-`r` bundle with Chern roots `x : Fin r → R`. -/
noncomputable def gradedLambdaNegDual
    (G : GRR.GradedComplete R) {r : ℕ} (x : Fin r → R) : R :=
  ∏ i : Fin r, (1 - G.ev (x i) GRR.expNeg)

/-- Top Chern class `c_r(N) = ∏ᵢ xᵢ` of a split rank-`r` bundle. -/
def gradedTopChern {r : ℕ} (x : Fin r → R) : R :=
  ∏ i : Fin r, x i

/-- Split Todd class `td(N) = ∏ᵢ td(xᵢ)`. -/
noncomputable def gradedSplitTodd
    (G : GRR.GradedComplete R) {r : ℕ} (x : Fin r → R) : R :=
  ∏ i : Fin r, G.ev (x i) GRR.toddSeries

/-- Inverse split Todd class `td(-N) = td(N)^{-1}`. -/
noncomputable def gradedSplitToddInv
    (G : GRR.GradedComplete R) {r : ℕ} (x : Fin r → R) : R :=
  G.toddOf (- ∑ i : Fin r, G.ev (x i) (PowerSeries.exp ℚ))

theorem gradedSplitTodd_toddOf
    (G : GRR.GradedComplete R) {r : ℕ} (x : Fin r → R) (hx : ∀ i, G.IsHom 1 (x i)) :
    gradedSplitTodd G x = G.toddOf (∑ i : Fin r, G.ev (x i) (PowerSeries.exp ℚ)) := by
  have hprod : ∀ s : Finset (Fin r),
      (∏ i ∈ s, G.ev (x i) GRR.toddSeries) =
        G.toddOf (∑ i ∈ s, G.ev (x i) (PowerSeries.exp ℚ)) := by
    intro s
    induction s using Finset.cons_induction with
    | empty =>
      rw [Finset.prod_empty, Finset.sum_empty, G.toddOf_zero]
    | cons a s ha ih =>
      rw [Finset.prod_cons, Finset.sum_cons, ih, ← G.toddOf_ev_exp (hx a)]
      rw [G.toddOf_add (Commute.all _ _)]
  exact hprod Finset.univ

theorem gradedSplitTodd_mul_inv
    (G : GRR.GradedComplete R) {r : ℕ} (x : Fin r → R) (hx : ∀ i, G.IsHom 1 (x i)) :
    gradedSplitTodd G x * gradedSplitToddInv G x = 1 := by
  rw [gradedSplitTodd_toddOf G x hx, gradedSplitToddInv]
  exact G.toddOf_mul_toddOf_neg _

theorem graded_koszul_mul_todd
    (G : GRR.GradedComplete R) {r : ℕ} (x : Fin r → R) (hx : ∀ i, G.IsHom 1 (x i)) :
    gradedLambdaNegDual G x * gradedSplitTodd G x = gradedTopChern x := by
  rw [gradedLambdaNegDual, gradedSplitTodd, gradedTopChern, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [mul_comm, G.ev_toddSeries_mul_one_sub_ev_expNeg (hx i 0 zero_ne_one)]

/-- **Rank-`r` Koszul / Closed Immersion Formula in any `GRR.GradedComplete` ring**:
`ch(λ_{-1} N^∨) = c_r(N) · td(N)^{-1}`. -/
theorem graded_koszul_closed_immersion
    (G : GRR.GradedComplete R) {r : ℕ} (x : Fin r → R) (hx : ∀ i, G.IsHom 1 (x i)) :
    gradedLambdaNegDual G x = gradedTopChern x * gradedSplitToddInv G x := by
  calc
    gradedLambdaNegDual G x
        = gradedLambdaNegDual G x * (gradedSplitTodd G x * gradedSplitToddInv G x) := by
          rw [gradedSplitTodd_mul_inv G x hx, mul_one]
    _ = (gradedLambdaNegDual G x * gradedSplitTodd G x) * gradedSplitToddInv G x := by
          rw [mul_assoc]
    _ = gradedTopChern x * gradedSplitToddInv G x := by
          rw [graded_koszul_mul_todd G x hx]

/-- Explicit exterior-power expansion `λ_{-1} N^∨ = ∑_{S ⊆ {1..r}} (-1)^|S| ∏_{i ∈ S} e^{-xᵢ}`. -/
theorem graded_lambdaNegDual_expanded
    (G : GRR.GradedComplete R) {r : ℕ} (x : Fin r → R) :
    gradedLambdaNegDual G x =
      ∑ s : Finset (Fin r), (-1 : R) ^ s.card * ∏ i ∈ s, G.ev (x i) GRR.expNeg := by
  rw [gradedLambdaNegDual, Finset.prod_sub (fun _ => (1 : R)) (fun i => G.ev (x i) GRR.expNeg)
    Finset.univ, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.prod_const_one, mul_one]

/-- Functoriality under `GRR.GradedComplete.IsGradedHom`: graded pullbacks preserve the
rank-`r` Koszul / closed immersion identity. -/
theorem graded_hom_preserves_koszul
    {R' : Type*} [CommRing R'] [Algebra ℚ R']
    (G : GRR.GradedComplete R) (G' : GRR.GradedComplete R')
    {φ : R →+* R'} (hφ : G.IsGradedHom G' φ)
    {r : ℕ} (x : Fin r → R) (hx : ∀ i, G.IsHom 1 (x i)) :
    φ (gradedLambdaNegDual G x) =
      gradedTopChern (fun i => φ (x i)) * gradedSplitToddInv G' (fun i => φ (x i)) := by
  rw [graded_koszul_closed_immersion G x hx, map_mul]
  have htop : φ (gradedTopChern x) = gradedTopChern (fun i => φ (x i)) := by
    rw [gradedTopChern, gradedTopChern, map_prod]
  have htd : φ (gradedSplitToddInv G x) = gradedSplitToddInv G' (fun i => φ (x i)) := by
    rw [gradedSplitToddInv, gradedSplitToddInv, hφ.map_toddOf, map_neg, map_sum]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    exact hφ.map_ev (x i) (PowerSeries.exp ℚ)
  rw [htop, htd]

end GeneralGradedComplete

/-! ### Part (a.2): Truncated Chow Rings `k[h]/(h^{n+1})` and Regular Linear Embeddings `ℙ^m ↪ ℙ^n` -/

/-- The truncated Chow ring `A^*(ℙⁿ; k) = k[X] / (X^{n+1})`. -/
abbrev TruncChow (n : ℕ) (k : Type*) [CommRing k] :=
  Polynomial k ⧸ Ideal.span {(Polynomial.X : Polynomial k) ^ (n + 1)}

/-- Hyperplane class `h = [X]` in `TruncChow n k`. -/
noncomputable def chowH (n : ℕ) (k : Type*) [CommRing k] : TruncChow n k :=
  Ideal.Quotient.mk _ Polynomial.X

theorem chowH_pow_succ (n : ℕ) (k : Type*) [CommRing k] :
    (chowH n k) ^ (n + 1) = 0 := by
  rw [chowH, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span rfl

/-- Degree-`d` coefficient extractor on `TruncChow n k` for `d ≤ n`. -/
noncomputable def truncCoeff (n d : ℕ) (hd : d ≤ n) (k : Type*) [CommRing k] :
    TruncChow n k →ₗ[k] k where
  toFun x := Quotient.liftOn' x (fun P => P.coeff d) (fun a b hab => by
    rw [Submodule.quotientRel_def, Ideal.mem_span_singleton] at hab
    rcases hab with ⟨A, hA⟩
    have hdvd : (Polynomial.X : Polynomial k) ^ (n + 1) ∣ (a - b) := ⟨A, hA⟩
    have h0 := Polynomial.X_pow_dvd_iff.mp hdvd d (Nat.lt_succ_of_le hd)
    rw [Polynomial.coeff_sub, sub_eq_zero] at h0
    exact h0)
  map_add' x y := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact Polynomial.coeff_add a b d
  map_smul' c x := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Polynomial.coeff_smul c a d

theorem truncCoeff_mk {n d : ℕ} (hd : d ≤ n) (k : Type*) [CommRing k] (P : Polynomial k) :
    truncCoeff n d hd k (Ideal.Quotient.mk _ P) = P.coeff d := by
  dsimp [truncCoeff]
  rfl

/-- Top-degree integral / cap map `∫_{ℙⁿ} = [h^n] : TruncChow n k →ₗ[k] k`. -/
noncomputable def chowCap (n : ℕ) (k : Type*) [CommRing k] : TruncChow n k →ₗ[k] k :=
  truncCoeff n n le_rfl k

/-- Truncated evaluation of rational formal power series `ℚ⟦X⟧ →+* TruncChow n ℚ`. -/
noncomputable def truncEval (n : ℕ) : ℚ⟦X⟧ →+* TruncChow n ℚ where
  toFun F := Ideal.Quotient.mk _ (PowerSeries.trunc (n + 1) F)
  map_one' := by rw [PowerSeries.trunc_one, map_one]
  map_mul' F G := by
    rw [← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton]
    refine Polynomial.X_pow_dvd_iff.mpr fun d hd => ?_
    rw [Polynomial.coeff_sub, Polynomial.coeff_mul,
      ← Polynomial.coeff_coe d (φ := PowerSeries.trunc (n + 1) (F * G)),
      PowerSeries.coeff_coe_trunc_of_lt hd,
      PowerSeries.coeff_mul_eq_coeff_trunc_mul_trunc F G hd, PowerSeries.coeff_mul]
    simp only [Polynomial.coeff_coe, sub_self]
  map_zero' := by rw [map_zero, map_zero]
  map_add' F G := by rw [map_add, map_add]

/-- Real-valued truncated evaluation `ℚ⟦X⟧ →+* TruncChow n ℝ`. -/
noncomputable def truncEvalReal (n : ℕ) : ℚ⟦X⟧ →+* TruncChow n ℝ where
  toFun F := Ideal.Quotient.mk _ ((PowerSeries.trunc (n + 1) F).map (Rat.castHom ℝ))
  map_one' := by rw [PowerSeries.trunc_one, Polynomial.map_one, map_one]
  map_mul' F G := by
    rw [← map_mul, ← Polynomial.map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton]
    refine Polynomial.X_pow_dvd_iff.mpr fun d hd => ?_
    rw [Polynomial.coeff_sub, Polynomial.coeff_map, Polynomial.coeff_map, Polynomial.coeff_mul]
    have h1 :
        ((PowerSeries.trunc (n + 1) (F * G)).coeff d : ℝ) =
          ((PowerSeries.coeff d (F * G) : ℚ) : ℝ) := by
      rw [← Polynomial.coeff_coe d (φ := PowerSeries.trunc (n + 1) (F * G)),
        PowerSeries.coeff_coe_trunc_of_lt hd]
    have hmul :
        PowerSeries.coeff d (F * G) =
          PowerSeries.coeff d
            ((PowerSeries.trunc (n + 1) F : ℚ⟦X⟧) * (PowerSeries.trunc (n + 1) G : ℚ⟦X⟧)) :=
      PowerSeries.coeff_mul_eq_coeff_trunc_mul_trunc F G hd
    simp only [Rat.coe_castHom, h1, hmul, PowerSeries.coeff_mul, Rat.cast_sum, Rat.cast_mul,
      Polynomial.coeff_coe, sub_self]
  map_zero' := by rw [map_zero, Polynomial.map_zero, map_zero]
  map_add' F G := by rw [map_add, Polynomial.map_add, map_add]

theorem truncEval_X (n : ℕ) : truncEval n PowerSeries.X = chowH n ℚ := by
  cases n with
  | zero =>
    change Ideal.Quotient.mk _ (PowerSeries.trunc 1 PowerSeries.X) = chowH 0 ℚ
    rw [PowerSeries.trunc_one_X, chowH, Ideal.Quotient.eq, Ideal.mem_span_singleton, zero_sub,
      dvd_neg, pow_one]
  | succ n =>
    change Ideal.Quotient.mk _ (PowerSeries.trunc (n + 2) PowerSeries.X) = chowH (n + 1) ℚ
    rw [PowerSeries.trunc_X, chowH]

theorem truncEvalReal_X (n : ℕ) : truncEvalReal n PowerSeries.X = chowH n ℝ := by
  cases n with
  | zero =>
    change Ideal.Quotient.mk _ ((PowerSeries.trunc 1 PowerSeries.X).map (Rat.castHom ℝ)) =
      chowH 0 ℝ
    rw [PowerSeries.trunc_one_X, Polynomial.map_zero, chowH, Ideal.Quotient.eq,
      Ideal.mem_span_singleton, zero_sub, dvd_neg, pow_one]
  | succ n =>
    change Ideal.Quotient.mk _ ((PowerSeries.trunc (n + 2) PowerSeries.X).map (Rat.castHom ℝ)) =
      chowH (n + 1) ℝ
    rw [PowerSeries.trunc_X, Polynomial.map_X, chowH]

theorem truncCoeff_truncEval {n d : ℕ} (hd : d ≤ n) (F : ℚ⟦X⟧) :
    truncCoeff n d hd ℚ (truncEval n F) = PowerSeries.coeff d F := by
  rw [truncEval, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, truncCoeff_mk,
    PowerSeries.coeff_trunc]
  split_ifs with hlt
  · rfl
  · exact absurd (Nat.lt_succ_of_le hd) hlt

theorem truncCoeff_truncEvalReal {n d : ℕ} (hd : d ≤ n) (F : ℚ⟦X⟧) :
    truncCoeff n d hd ℝ (truncEvalReal n F) = ((PowerSeries.coeff d F : ℚ) : ℝ) := by
  rw [truncEvalReal, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, truncCoeff_mk,
    Polynomial.coeff_map, PowerSeries.coeff_trunc]
  split_ifs with hlt
  · rfl
  · exact absurd (Nat.lt_succ_of_le hd) hlt

theorem truncEval_rankOne_koszul (n : ℕ) :
    truncEval n GRR.toddSeries * (1 - truncEval n GRR.expNeg) = chowH n ℚ := by
  rw [← map_one (truncEval n), ← map_sub, ← map_mul, GRR.toddSeries_mul_one_sub_expNeg,
    truncEval_X]

/-- Grothendieck K-ring `K₀(ℙⁿ) = ℤ[T] / ((1 - T)^{n+1})`. -/
abbrev ProjK0 (n : ℕ) :=
  Polynomial ℤ ⧸ Ideal.span {(1 - Polynomial.X : Polynomial ℤ) ^ (n + 1)}

/-- Line bundle generator `T = [𝒪(-1)]` in `K₀(ℙⁿ)`. -/
noncomputable def projT (n : ℕ) : ProjK0 n :=
  Ideal.Quotient.mk _ Polynomial.X

theorem projT_rel (n : ℕ) : (1 - projT n) ^ (n + 1) = 0 := by
  rw [projT, ← map_one (Ideal.Quotient.mk _), ← map_sub, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span rfl

/-- Explicit inverse `[𝒪(1)] = ∑_{k=0}^n (1 - T)^k` in `K₀(ℙⁿ)`. -/
noncomputable def projTInv (n : ℕ) : ProjK0 n :=
  Finset.sum (Finset.range (n + 1)) (fun k => (1 - projT n) ^ k)

theorem projT_mul_projTInv (n : ℕ) : projT n * projTInv n = 1 := by
  rw [projTInv, ProjectiveSpaceGrothendieckRing.projective_space_inverse_identity, projT_rel,
    sub_zero]

theorem projTInv_mul_projT (n : ℕ) : projTInv n * projT n = 1 := by
  rw [mul_comm, projT_mul_projTInv]

private theorem poly_int_comp_one_sub_X_rel (n : ℕ) :
    (Polynomial.eval₂RingHom (algebraMap ℚ (TruncChow n ℚ)) (truncEval n GRR.expNeg)).comp
      (Polynomial.mapRingHom (Int.castRingHom ℚ)) ((1 - Polynomial.X : Polynomial ℤ) ^ (n + 1)) =
      0 := by
  rw [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_pow, Polynomial.map_sub,
    Polynomial.map_one, Polynomial.map_X, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_pow,
    Polynomial.eval₂_sub, Polynomial.eval₂_one, Polynomial.eval₂_X, ← map_one (truncEval n),
    ← map_sub, ← map_pow, one_sub_expNeg_factorization, mul_pow, map_mul, map_pow, truncEval_X,
    chowH_pow_succ, zero_mul]

/-- Rational Chern character `ch : K₀(ℙⁿ) →+* TruncChow n ℚ` sending `T ↦ e^{-h}`. -/
noncomputable def projCh (n : ℕ) : ProjK0 n →+* TruncChow n ℚ :=
  Ideal.Quotient.lift (Ideal.span {(1 - Polynomial.X : Polynomial ℤ) ^ (n + 1)})
    ((Polynomial.eval₂RingHom (algebraMap ℚ (TruncChow n ℚ)) (truncEval n GRR.expNeg)).comp
      (Polynomial.mapRingHom (Int.castRingHom ℚ)))
    (fun P hP => by
      rw [Ideal.mem_span_singleton] at hP
      rcases hP with ⟨A, rfl⟩
      rw [map_mul, poly_int_comp_one_sub_X_rel, zero_mul])

theorem projCh_projT (n : ℕ) : projCh n (projT n) = truncEval n GRR.expNeg := by
  rw [projT, projCh, Ideal.Quotient.lift_mk, RingHom.comp_apply, Polynomial.coe_mapRingHom,
    Polynomial.map_X, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]

theorem projCh_one_sub_projT (n : ℕ) :
    projCh n (1 - projT n) = 1 - truncEval n GRR.expNeg := by
  rw [map_sub, map_one, projCh_projT]

/-- Chow pullback `i^* : A^*(ℙⁿ) →+* A^*(ℙ^m)` for a linear embedding `ℙ^m ↪ ℙⁿ` (`m ≤ n`). -/
noncomputable def chowPullback {m n : ℕ} (hm : m ≤ n) : TruncChow n ℚ →+* TruncChow m ℚ :=
  Ideal.Quotient.lift (Ideal.span {(Polynomial.X : Polynomial ℚ) ^ (n + 1)})
    (Ideal.Quotient.mk _)
    (fun P hP => by
      rw [Ideal.mem_span_singleton] at hP
      rcases hP with ⟨A, rfl⟩
      have hexp : n + 1 = (m + 1) + (n - m) := by omega
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      refine ⟨Polynomial.X ^ (n - m) * A, ?_⟩
      rw [← mul_assoc, ← pow_add, hexp])

/-- Chow pushforward `i_* : A^*(ℙ^m) →ₗ[ℚ] A^{*+(n-m)}(ℙⁿ)` multiplying by `h^{n-m}`. -/
noncomputable def chowPushforward {m n : ℕ} (hm : m ≤ n) : TruncChow m ℚ →ₗ[ℚ] TruncChow n ℚ where
  toFun x := Quotient.liftOn' x
    (fun P => Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial ℚ) ^ (n + 1)})
      (P * Polynomial.X ^ (n - m)))
    (fun a b hab => by
      rw [Submodule.quotientRel_def, Ideal.mem_span_singleton] at hab
      rcases hab with ⟨A, hA⟩
      have hexp : m + 1 + (n - m) = n + 1 := by omega
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, ← sub_mul, hA, mul_right_comm, ← pow_add,
        hexp]
      exact ⟨A, rfl⟩)
  map_add' x y := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    change Ideal.Quotient.mk _ ((a + b) * Polynomial.X ^ (n - m)) =
      Ideal.Quotient.mk _ (a * Polynomial.X ^ (n - m)) +
      Ideal.Quotient.mk _ (b * Polynomial.X ^ (n - m))
    rw [add_mul, map_add]
  map_smul' c x := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk _ ((c • a) * Polynomial.X ^ (n - m)) =
      c • Ideal.Quotient.mk _ (a * Polynomial.X ^ (n - m))
    rw [smul_mul_assoc]
    rfl

/-- K-theory pushforward `i_! : K₀(ℙ^m) →+ K₀(ℙⁿ)` multiplying by the Koszul class `(1 - T)^{n-m}`. -/
noncomputable def k0Pushforward {m n : ℕ} (hm : m ≤ n) : ProjK0 m →+ ProjK0 n where
  toFun x := Quotient.liftOn' x
    (fun P => Ideal.Quotient.mk (Ideal.span {(1 - Polynomial.X : Polynomial ℤ) ^ (n + 1)})
      (P * (1 - Polynomial.X) ^ (n - m)))
    (fun a b hab => by
      rw [Submodule.quotientRel_def, Ideal.mem_span_singleton] at hab
      rcases hab with ⟨A, hA⟩
      have hexp : m + 1 + (n - m) = n + 1 := by omega
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, ← sub_mul, hA, mul_right_comm, ← pow_add,
        hexp]
      exact ⟨A, rfl⟩)
  map_zero' := by
    change Ideal.Quotient.mk _ (0 * (1 - Polynomial.X : Polynomial ℤ) ^ (n - m)) = 0
    rw [zero_mul, map_zero]
  map_add' x y := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    change Ideal.Quotient.mk _ ((a + b) * (1 - Polynomial.X : Polynomial ℤ) ^ (n - m)) =
      Ideal.Quotient.mk _ (a * (1 - Polynomial.X : Polynomial ℤ) ^ (n - m)) +
      Ideal.Quotient.mk _ (b * (1 - Polynomial.X : Polynomial ℤ) ^ (n - m))
    rw [add_mul, map_add]

/-- Todd class of the normal bundle `N_{ℙ^m/ℙⁿ} = 𝒪_{ℙ^m}(1)^{⊕ (n-m)}`. -/
noncomputable def tdNormal (m n : ℕ) : TruncChow m ℚ :=
  (truncEval m GRR.toddSeries) ^ (n - m)

/-- Inverse Todd class of the normal bundle `N_{ℙ^m/ℙⁿ}`. -/
noncomputable def tdNormalInv (m n : ℕ) : TruncChow m ℚ :=
  (truncEval m toddSeriesInv) ^ (n - m)

theorem tdNormal_mul_inv (m n : ℕ) : tdNormal m n * tdNormalInv m n = 1 := by
  rw [tdNormal, tdNormalInv, ← mul_pow, ← map_mul, toddSeries_mul_toddSeriesInv, map_one, one_pow]

theorem chowPullback_truncEval {m n : ℕ} (hm : m ≤ n) (F : ℚ⟦X⟧) :
    chowPullback hm (truncEval n F) = truncEval m F := by
  change chowPullback hm (Ideal.Quotient.mk _ (PowerSeries.trunc (n + 1) F)) =
    Ideal.Quotient.mk _ (PowerSeries.trunc (m + 1) F)
  rw [chowPullback, Ideal.Quotient.lift_mk, Ideal.Quotient.eq, Ideal.mem_span_singleton]
  refine Polynomial.X_pow_dvd_iff.mpr fun d hd => ?_
  rw [Polynomial.coeff_sub, ← Polynomial.coeff_coe d (φ := PowerSeries.trunc (n + 1) F),
    ← Polynomial.coeff_coe d (φ := PowerSeries.trunc (m + 1) F),
    PowerSeries.coeff_coe_trunc_of_lt (lt_of_lt_of_le hd (Nat.succ_le_succ hm)),
    PowerSeries.coeff_coe_trunc_of_lt hd, sub_self]

/-- Projection formula `i_*(i^*(y) · x) = y · i_*(x)` for linear embeddings `ℙ^m ↪ ℙⁿ`. -/
theorem chowPushforward_projection {m n : ℕ} (hm : m ≤ n)
    (y : TruncChow n ℚ) (x : TruncChow m ℚ) :
    chowPushforward hm (chowPullback hm y * x) = y * chowPushforward hm x := by
  obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective x
  change chowPushforward hm (Ideal.Quotient.mk _ Q * Ideal.Quotient.mk _ P) =
    Ideal.Quotient.mk _ Q * chowPushforward hm (Ideal.Quotient.mk _ P)
  rw [← map_mul]
  change Ideal.Quotient.mk _ ((Q * P) * Polynomial.X ^ (n - m)) =
    Ideal.Quotient.mk _ Q * Ideal.Quotient.mk _ (P * Polynomial.X ^ (n - m))
  rw [← map_mul, mul_assoc]

/-- Cap / degree compatibility `∫_{ℙⁿ} i_*(α) = ∫_{ℙ^m} α` for linear embeddings `ℙ^m ↪ ℙⁿ`. -/
theorem chowCap_pushforward {m n : ℕ} (hm : m ≤ n) (α : TruncChow m ℚ) :
    chowCap n ℚ (chowPushforward hm α) = chowCap m ℚ α := by
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective α
  change chowCap n ℚ (Ideal.Quotient.mk _ (P * Polynomial.X ^ (n - m))) =
    chowCap m ℚ (Ideal.Quotient.mk _ P)
  rw [chowCap, chowCap, truncCoeff_mk, truncCoeff_mk, Polynomial.coeff_mul_X_pow']
  split_ifs with hle
  · rw [Nat.sub_sub_self hm]
  · exact absurd (Nat.sub_le n m) hle

private theorem projCh_mul_one_sub_X_pow {m n : ℕ} (hm : m ≤ n) (P : Polynomial ℤ) :
    projCh n (Ideal.Quotient.mk _ (P * (1 - Polynomial.X : Polynomial ℤ) ^ (n - m))) =
      chowPushforward hm
        (projCh m (Ideal.Quotient.mk _ P) * tdNormalInv m n) := by
  have hL :
      projCh n (Ideal.Quotient.mk _ (P * (1 - Polynomial.X : Polynomial ℤ) ^ (n - m))) =
        ((P.map (Int.castRingHom ℚ)).eval₂ (algebraMap ℚ (TruncChow n ℚ))
            (truncEval n GRR.expNeg)) *
          (chowH n ℚ) ^ (n - m) * (truncEval n toddSeriesInv) ^ (n - m) := by
    rw [projCh, Ideal.Quotient.lift_mk, RingHom.comp_apply, Polynomial.coe_mapRingHom,
      Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_one,
      Polynomial.map_X, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
      Polynomial.eval₂_sub, Polynomial.eval₂_one, Polynomial.eval₂_X,
      ← map_one (truncEval n), ← map_sub, ← map_pow, one_sub_expNeg_factorization, mul_pow,
      map_mul, map_pow, map_pow, truncEval_X, mul_assoc]
  have hR_arg :
      projCh m (Ideal.Quotient.mk _ P) * tdNormalInv m n =
        chowPullback hm
            ((P.map (Int.castRingHom ℚ)).eval₂ (algebraMap ℚ (TruncChow n ℚ))
              (truncEval n GRR.expNeg) * (truncEval n toddSeriesInv) ^ (n - m)) *
          (1 : TruncChow m ℚ) := by
    rw [projCh, Ideal.Quotient.lift_mk, RingHom.comp_apply, Polynomial.coe_mapRingHom,
      Polynomial.coe_eval₂RingHom, tdNormalInv, mul_one, map_mul (chowPullback hm),
      map_pow (chowPullback hm), Polynomial.hom_eval₂, chowPullback_truncEval hm,
      chowPullback_truncEval hm]
    have halg : (chowPullback hm).comp (algebraMap ℚ (TruncChow n ℚ)) =
        algebraMap ℚ (TruncChow m ℚ) :=
      RingHom.ext fun _ => rfl
    rw [halg]
  rw [hR_arg, chowPushforward_projection hm]
  have hone : chowPushforward hm (1 : TruncChow m ℚ) = (chowH n ℚ) ^ (n - m) := by
    change Ideal.Quotient.mk _ (1 * Polynomial.X ^ (n - m)) = (chowH n ℚ) ^ (n - m)
    rw [one_mul, chowH, map_pow]
  rw [hone, hL]
  ring

/-- **Closed Immersion Formula for linear embeddings `ℙ^m ↪ ℙⁿ`**:
`ch_n(i_! α) = i_*(ch_m(α) · td(N)^{-1})`. -/
theorem closed_immersion_proj_linear {m n : ℕ} (hm : m ≤ n) (α : ProjK0 m) :
    projCh n (k0Pushforward hm α) =
      chowPushforward hm (projCh m α * tdNormalInv m n) := by
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective α
  change projCh n (Ideal.Quotient.mk _ (P * (1 - Polynomial.X : Polynomial ℤ) ^ (n - m))) =
    chowPushforward hm (projCh m (Ideal.Quotient.mk _ P) * tdNormalInv m n)
  exact projCh_mul_one_sub_X_pow hm P

/-- **Cap form of Closed Immersion Formula for `ℙ^m ↪ ℙⁿ`**:
`∫_{ℙⁿ} ch_n(i_! α) = ∫_{ℙ^m} ch_m(α) · td(N)^{-1}`. -/
theorem closed_immersion_cap_proj_linear {m n : ℕ} (hm : m ≤ n) (α : ProjK0 m) :
    chowCap n ℚ (projCh n (k0Pushforward hm α)) =
      chowCap m ℚ (projCh m α * tdNormalInv m n) := by
  rw [closed_immersion_proj_linear hm α, chowCap_pushforward hm]

/-- **Grothendieck–Riemann–Roch for linear embeddings `ℙ^m ↪ ℙⁿ`**:
`ch_n(i_! α) · td(ℙⁿ) = i_*(ch_m(α) · td(ℙ^m))`. -/
theorem grr_proj_linear {m n : ℕ} (hm : m ≤ n) (α : ProjK0 m) :
    projCh n (k0Pushforward hm α) * (truncEval n GRR.toddSeries) ^ (n + 1) =
      chowPushforward hm (projCh m α * (truncEval m GRR.toddSeries) ^ (m + 1)) := by
  have hexp : n + 1 = (m + 1) + (n - m) := by omega
  have hpow : (truncEval m GRR.toddSeries) ^ (n + 1) =
      (truncEval m GRR.toddSeries) ^ (m + 1) * (truncEval m GRR.toddSeries) ^ (n - m) := by
    rw [← pow_add, ← hexp]
  have htd : (truncEval m GRR.toddSeries) ^ (n + 1) * tdNormalInv m n =
      (truncEval m GRR.toddSeries) ^ (m + 1) := by
    rw [hpow, mul_assoc, ← tdNormal, tdNormal_mul_inv, mul_one]
  rw [closed_immersion_proj_linear hm α, mul_comm _ ((truncEval n GRR.toddSeries) ^ (n + 1)),
    ← chowPushforward_projection hm, map_pow, chowPullback_truncEval hm]
  congr 1
  calc
    (truncEval m GRR.toddSeries) ^ (n + 1) * (projCh m α * tdNormalInv m n)
        = projCh m α * ((truncEval m GRR.toddSeries) ^ (n + 1) * tdNormalInv m n) := by ring
    _ = projCh m α * (truncEval m GRR.toddSeries) ^ (m + 1) := by rw [htd]

/-! ### Part (b): Constructive `GrothendieckRiemannRoch` on `ℙⁿ` and `m2_positroid_todd_class` -/

/-- `K₀(ℙⁿ)` as an `InfoGeometry.Topology.K0Group`. -/
@[reducible] noncomputable def pnK0 (n : ℕ) : InfoGeometry.Topology.K0Group (Fin (n + 1)) :=
  ⟨ProjK0 n⟩

/-- `K₀(pt)` as an `InfoGeometry.Topology.K0Group`. -/
@[reducible] def ptK0 : InfoGeometry.Topology.K0Group PUnit.{1} :=
  ⟨ℤ⟩

/-- `H*(ℙⁿ; ℝ)` as an `InfoGeometry.Topology.CohomologyRing`. -/
@[reducible] noncomputable def pnCohomology (n : ℕ) :
    InfoGeometry.Topology.CohomologyRing (Fin (n + 1)) :=
  ⟨TruncChow n ℝ⟩

/-- `H*(pt; ℝ)` as an `InfoGeometry.Topology.CohomologyRing`. -/
@[reducible] def ptCohomology : InfoGeometry.Topology.CohomologyRing PUnit.{1} :=
  ⟨ℝ⟩

/-- Polynomial Euler characteristic `χ(ℙⁿ, P) = ∑_{k=0}^n coeff k (P(1 - X))` on `ℤ[X]`. -/
noncomputable def eulerPoly (n : ℕ) : Polynomial ℤ →+ ℤ where
  toFun P := ∑ k ∈ Finset.range (n + 1), (P.comp (1 - Polynomial.X)).coeff k
  map_zero' := by simp only [Polynomial.zero_comp, Polynomial.coeff_zero, Finset.sum_const_zero]
  map_add' P Q := by
    simp only [Polynomial.add_comp, Polynomial.coeff_add, Finset.sum_add_distrib]

theorem eulerPoly_kills_ideal (n : ℕ) {P : Polynomial ℤ}
    (hP : P ∈ Ideal.span {(1 - Polynomial.X : Polynomial ℤ) ^ (n + 1)}) :
    eulerPoly n P = 0 := by
  rw [Ideal.mem_span_singleton] at hP
  rcases hP with ⟨A, rfl⟩
  rw [eulerPoly, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  refine Finset.sum_eq_zero fun k hk => ?_
  have hk' : k < n + 1 := Finset.mem_range.mp hk
  have hcomp :
      ((1 - Polynomial.X : Polynomial ℤ) ^ (n + 1) * A).comp (1 - Polynomial.X) =
        Polynomial.X ^ (n + 1) * A.comp (1 - Polynomial.X) := by
    rw [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.one_comp,
      Polynomial.X_comp, sub_sub_cancel]
  rw [hcomp, Polynomial.coeff_X_pow_mul']
  split_ifs with hle
  · omega
  · rfl

/-- K-theory pushforward `π_! : K₀(ℙⁿ) → K₀(pt)` given by `χ(ℙⁿ, -)`. -/
noncomputable def pnK0Pushforward (n : ℕ) :
    InfoGeometry.Topology.K0Pushforward (Fin (n + 1)) PUnit.{1} (pnK0 n) ptK0 where
  f_shriek :=
    { toFun := fun x => Quotient.liftOn' x (fun P => eulerPoly n P) (fun a b hab => by
        rw [Submodule.quotientRel_def] at hab
        have h0 := eulerPoly_kills_ideal n hab
        rw [map_sub, sub_eq_zero] at h0
        exact h0)
      map_zero' := by
        change eulerPoly n 0 = 0
        exact map_zero (eulerPoly n)
      map_add' := fun x y => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
        change eulerPoly n (a + b) = eulerPoly n a + eulerPoly n b
        exact map_add (eulerPoly n) a b }

theorem pnK0Pushforward_one_sub_T_pow (n k : ℕ) (hk : k ≤ n) :
    (pnK0Pushforward n).f_shriek ((1 - projT n) ^ k) = 1 := by
  have hmk :
      (1 - projT n) ^ k =
        Ideal.Quotient.mk (Ideal.span {(1 - Polynomial.X : Polynomial ℤ) ^ (n + 1)})
          ((1 - Polynomial.X : Polynomial ℤ) ^ k) := by
    rw [projT, ← map_one (Ideal.Quotient.mk _), ← map_sub, ← map_pow]
  rw [hmk, pnK0Pushforward]
  change eulerPoly n ((1 - Polynomial.X : Polynomial ℤ) ^ k) = 1
  rw [eulerPoly, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Polynomial.pow_comp, Polynomial.sub_comp,
    Polynomial.one_comp, Polynomial.X_comp, sub_sub_cancel]
  rw [Finset.sum_eq_single k]
  · rw [Polynomial.coeff_X_pow_self]
  · intro j _ hj
    rw [Polynomial.coeff_X_pow]
    split_ifs with heq
    · exact absurd heq hj
    · rfl
  · intro hk_mem
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hk_mem

/-- Cohomology pushforward `π_* = ∫_{ℙⁿ} : H*(ℙⁿ; ℝ) → H*(pt; ℝ)`. -/
noncomputable def pnCohomologyPushforward (n : ℕ) :
    InfoGeometry.Topology.CohomologyPushforward (Fin (n + 1)) PUnit.{1}
      (pnCohomology n) ptCohomology where
  f_star := (chowCap n ℝ).toAddMonoidHom

private theorem poly_real_comp_one_sub_X_rel (n : ℕ) :
    (Polynomial.eval₂RingHom (algebraMap ℝ (TruncChow n ℝ)) (truncEvalReal n GRR.expNeg)).comp
      (Polynomial.mapRingHom (Int.castRingHom ℝ)) ((1 - Polynomial.X : Polynomial ℤ) ^ (n + 1)) =
      0 := by
  rw [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_pow, Polynomial.map_sub,
    Polynomial.map_one, Polynomial.map_X, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_pow,
    Polynomial.eval₂_sub, Polynomial.eval₂_one, Polynomial.eval₂_X, ← map_one (truncEvalReal n),
    ← map_sub, ← map_pow, one_sub_expNeg_factorization, mul_pow, map_mul, map_pow,
    truncEvalReal_X, chowH_pow_succ, zero_mul]

/-- Real-valued Chern character `ch : K₀(ℙⁿ) →+* H*(ℙⁿ; ℝ)`. -/
noncomputable def projChReal (n : ℕ) : ProjK0 n →+* TruncChow n ℝ :=
  Ideal.Quotient.lift (Ideal.span {(1 - Polynomial.X : Polynomial ℤ) ^ (n + 1)})
    ((Polynomial.eval₂RingHom (algebraMap ℝ (TruncChow n ℝ)) (truncEvalReal n GRR.expNeg)).comp
      (Polynomial.mapRingHom (Int.castRingHom ℝ)))
    (fun P hP => by
      rw [Ideal.mem_span_singleton] at hP
      rcases hP with ⟨A, rfl⟩
      rw [map_mul, poly_real_comp_one_sub_X_rel, zero_mul])

theorem projChReal_projT (n : ℕ) : projChReal n (projT n) = truncEvalReal n GRR.expNeg := by
  rw [projT, projChReal, Ideal.Quotient.lift_mk, RingHom.comp_apply, Polynomial.coe_mapRingHom,
    Polynomial.map_X, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]

theorem projChReal_projTInv (n : ℕ) :
    projChReal n (projTInv n) = truncEvalReal n (PowerSeries.exp ℚ) := by
  have h1 : projChReal n (projT n) * projChReal n (projTInv n) = 1 := by
    rw [← map_mul, projT_mul_projTInv, map_one]
  have h2 : truncEvalReal n GRR.expNeg * truncEvalReal n (PowerSeries.exp ℚ) = 1 := by
    rw [← map_mul, GRR.expNeg_mul_exp, map_one]
  calc
    projChReal n (projTInv n)
        = (truncEvalReal n (PowerSeries.exp ℚ) * truncEvalReal n GRR.expNeg) *
            projChReal n (projTInv n) := by
          rw [mul_comm (truncEvalReal n (PowerSeries.exp ℚ)), h2, one_mul]
    _ = truncEvalReal n (PowerSeries.exp ℚ) *
          (projChReal n (projT n) * projChReal n (projTInv n)) := by
          rw [projChReal_projT, mul_assoc]
    _ = truncEvalReal n (PowerSeries.exp ℚ) := by rw [h1, mul_one]

/-- Chern character on `ℙⁿ` wrapped for `InfoGeometry.Topology`. -/
noncomputable def pnChernCharacter (n : ℕ) :
    InfoGeometry.Topology.ChernCharacter (Fin (n + 1)) (pnK0 n) (pnCohomology n) where
  ch := (projChReal n).toAddMonoidHom

/-- Chern character on the point `pt`. -/
def ptChernCharacter : InfoGeometry.Topology.ChernCharacter PUnit.{1} ptK0 ptCohomology where
  ch := (Int.castRingHom ℝ).toAddMonoidHom

/-- Todd class `td(T_{ℙⁿ}) = (h / (1 - e^{-h}))^{n+1}` on `ℙⁿ`. -/
noncomputable def pnToddClass (n : ℕ) :
    InfoGeometry.Topology.ToddClass (Fin (n + 1)) (pnCohomology n) where
  td := (truncEvalReal n GRR.toddSeries) ^ (n + 1)

/-- Todd class `td(pt) = 1` on the point. -/
def ptToddClass : InfoGeometry.Topology.ToddClass PUnit.{1} ptCohomology where
  td := 1

theorem grr_pn_generator (n k : ℕ) :
    ptChernCharacter.ch ((pnK0Pushforward n).f_shriek ((1 - projT n) ^ k)) * ptToddClass.td =
      (pnCohomologyPushforward n).f_star
        ((pnChernCharacter n).ch ((1 - projT n) ^ k) * (pnToddClass n).td) := by
  by_cases hk : k ≤ n
  · have hL :
        ptChernCharacter.ch ((pnK0Pushforward n).f_shriek ((1 - projT n) ^ k)) * ptToddClass.td =
          1 := by
      rw [pnK0Pushforward_one_sub_T_pow n k hk, ptChernCharacter, ptToddClass]
      simp only [RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe, eq_intCast, Int.cast_one,
        mul_one]
    have hexp : n + 1 = k + (n - k + 1) := by omega
    have hpow :
        (truncEvalReal n GRR.toddSeries) ^ (n + 1) =
          (truncEvalReal n GRR.toddSeries) ^ k *
            (truncEvalReal n GRR.toddSeries) ^ (n - k + 1) := by
      rw [← pow_add, ← hexp]
    have hch :
        (pnChernCharacter n).ch ((1 - projT n) ^ k) * (pnToddClass n).td =
          truncEvalReal n (PowerSeries.X ^ k * GRR.toddSeries ^ (n - k + 1)) := by
      rw [pnChernCharacter, pnToddClass]
      change projChReal n ((1 - projT n) ^ k) * (truncEvalReal n GRR.toddSeries) ^ (n + 1) = _
      rw [map_pow, map_sub, map_one, projChReal_projT, hpow, ← mul_assoc, ← mul_pow,
        ← map_one (truncEvalReal n), ← map_sub, ← map_mul, mul_comm (1 - GRR.expNeg),
        GRR.toddSeries_mul_one_sub_expNeg, ← map_pow, ← map_pow, ← map_mul]
    rw [hL, hch, pnCohomologyPushforward]
    change (1 : ℝ) = chowCap n ℝ (truncEvalReal n (PowerSeries.X ^ k * GRR.toddSeries ^ (n - k + 1)))
    rw [chowCap, truncCoeff_truncEvalReal le_rfl, PowerSeries.coeff_X_pow_mul']
    split_ifs
    have h0 : PowerSeries.coeff (n - k) (GRR.toddSeries ^ (n - k + 1)) = 1 := by
      simpa using GRR.coeff_exp_pow_mul_toddSeries_pow (n - k) 0
    rw [h0, Rat.cast_one]
  · have hpow : (1 - projT n) ^ k = 0 := by
      have hk'' : k = (n + 1) + (k - (n + 1)) := by omega
      rw [hk'', pow_add, projT_rel, zero_mul]
    rw [hpow, map_zero, map_zero, zero_mul, map_zero, zero_mul, map_zero]

/-- **Constructive `InfoGeometry.Topology.GrothendieckRiemannRoch` on `ℙⁿ → pt`**, discharging
`grr_identity` for all `x : K₀(ℙⁿ)`. -/
theorem pnGrothendieckRiemannRoch (n : ℕ) :
    InfoGeometry.Topology.GrothendieckRiemannRoch
      (pnK0 n) ptK0 (pnCohomology n) ptCohomology
      (pnK0Pushforward n) (pnCohomologyPushforward n)
      (pnChernCharacter n) ptChernCharacter
      (pnToddClass n) ptToddClass := by
  constructor
  intro x
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hP : P = (P.comp (1 - Polynomial.X)).comp (1 - Polynomial.X) := by
    rw [Polynomial.comp_assoc, Polynomial.sub_comp, Polynomial.one_comp, Polynomial.X_comp,
      sub_sub_cancel, Polynomial.comp_X]
  have hsum :
      P = ∑ k ∈ Finset.range ((P.comp (1 - Polynomial.X)).natDegree + 1),
        Polynomial.C ((P.comp (1 - Polynomial.X)).coeff k) * (1 - Polynomial.X) ^ k := by
    conv_lhs => rw [hP]
    nth_rw 1 [Polynomial.as_sum_range_C_mul_X_pow (P.comp (1 - Polynomial.X))]
    rw [Polynomial.sum_comp]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
  have hmk :
      Ideal.Quotient.mk (Ideal.span {(1 - Polynomial.X : Polynomial ℤ) ^ (n + 1)}) P =
        ∑ k ∈ Finset.range ((P.comp (1 - Polynomial.X)).natDegree + 1),
          ((P.comp (1 - Polynomial.X)).coeff k) • ((1 - projT n) ^ k) := by
    conv_lhs => rw [hsum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hc :
        Polynomial.C ((P.comp (1 - Polynomial.X)).coeff k) =
          ((P.comp (1 - Polynomial.X)).coeff k) • (1 : Polynomial ℤ) := by
      rw [Polynomial.smul_eq_C_mul, mul_one]
    rw [map_mul, map_pow, map_sub, map_one, ← projT, hc, map_zsmul, map_one, smul_mul_assoc,
      one_mul]
  rw [hmk]
  simp only [map_sum, map_zsmul, Finset.sum_mul, smul_mul_assoc]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [grr_pn_generator n k]

/-- **Hirzebruch–Riemann–Roch for `𝒪(d)` on `ℙⁿ`**:
`∫_{ℙⁿ} ch(𝒪(d)) · td(ℙⁿ) = C(n + d, n)` and `χ(ℙⁿ, 𝒪(d)) = C(n + d, n)`. -/
theorem pn_twist_hrr (n d : ℕ) :
    (pnCohomologyPushforward n).f_star
        ((pnChernCharacter n).ch ((projTInv n) ^ d) * (pnToddClass n).td) =
      ((n + d).choose n : ℝ) ∧
    (pnK0Pushforward n).f_shriek ((projTInv n) ^ d) = ((n + d).choose n : ℤ) := by
  have hcohom :
      (pnCohomologyPushforward n).f_star
          ((pnChernCharacter n).ch ((projTInv n) ^ d) * (pnToddClass n).td) =
        ((n + d).choose n : ℝ) := by
    rw [pnChernCharacter, pnToddClass]
    change chowCap n ℝ (projChReal n ((projTInv n) ^ d) * (truncEvalReal n GRR.toddSeries) ^ (n + 1)) = _
    rw [map_pow, projChReal_projTInv, ← map_pow, ← map_pow, ← map_mul, chowCap,
      truncCoeff_truncEvalReal le_rfl, GRR.coeff_exp_pow_mul_toddSeries_pow n d, Rat.cast_natCast]
  have hgrr := (pnGrothendieckRiemannRoch n).grr_identity ((projTInv n) ^ d)
  rw [hcohom, ptChernCharacter, ptToddClass] at hgrr
  simp only [RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe, eq_intCast, mul_one] at hgrr
  have heuler : (pnK0Pushforward n).f_shriek ((projTInv n) ^ d) = ((n + d).choose n : ℤ) := by
    exact_mod_cast hgrr
  exact ⟨hcohom, heuler⟩

/-- **Serre vanishing for negative twists `𝒪(-j)` (`1 ≤ j ≤ n`) on `ℙⁿ`**:
`χ(ℙⁿ, 𝒪(-j)) = 0` and `∫_{ℙⁿ} ch(𝒪(-j)) · td(ℙⁿ) = 0`. -/
theorem pn_neg_twist_vanishing {n j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) :
    (pnK0Pushforward n).f_shriek ((projT n) ^ j) = 0 ∧
    (pnCohomologyPushforward n).f_star
        ((pnChernCharacter n).ch ((projT n) ^ j) * (pnToddClass n).td) = 0 := by
  have hcohom :
      (pnCohomologyPushforward n).f_star
          ((pnChernCharacter n).ch ((projT n) ^ j) * (pnToddClass n).td) = 0 := by
    rw [pnChernCharacter, pnToddClass]
    change chowCap n ℝ (projChReal n ((projT n) ^ j) * (truncEvalReal n GRR.toddSeries) ^ (n + 1)) = 0
    rw [map_pow, projChReal_projT, ← map_pow, ← map_pow, ← map_mul, chowCap,
      truncCoeff_truncEvalReal le_rfl, GRR.coeff_expNeg_pow_mul_toddSeries_pow hj hjn, Rat.cast_zero]
  have hgrr := (pnGrothendieckRiemannRoch n).grr_identity ((projT n) ^ j)
  rw [hcohom, ptChernCharacter, ptToddClass] at hgrr
  simp only [RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe, eq_intCast, mul_one] at hgrr
  have heuler : (pnK0Pushforward n).f_shriek ((projT n) ^ j) = 0 := by
    exact_mod_cast hgrr
  exact ⟨heuler, hcohom⟩

private theorem coeff_toddSeries_zero : PowerSeries.coeff 0 GRR.toddSeries = 1 := by
  rw [GRR.toddSeries, bernoulli'PowerSeries, PowerSeries.coeff_mk, Algebra.algebraMap_self,
    RingHom.id_apply, bernoulli'_zero, Nat.factorial_zero, Nat.cast_one, div_one]

private theorem coeff_toddSeries_one : PowerSeries.coeff 1 GRR.toddSeries = 1 / 2 := by
  rw [GRR.toddSeries, bernoulli'PowerSeries, PowerSeries.coeff_mk, Algebra.algebraMap_self,
    RingHom.id_apply, bernoulli'_one, Nat.factorial_one, Nat.cast_one, div_one]

private theorem coeff_toddSeries_two : PowerSeries.coeff 2 GRR.toddSeries = 1 / 12 := by
  rw [GRR.toddSeries, bernoulli'PowerSeries, PowerSeries.coeff_mk, Algebra.algebraMap_self,
    RingHom.id_apply, bernoulli'_two]
  norm_num [Nat.factorial]

private theorem coeff_toddSeries_three : PowerSeries.coeff 3 GRR.toddSeries = 0 := by
  rw [GRR.toddSeries, bernoulli'PowerSeries, PowerSeries.coeff_mk, Algebra.algebraMap_self,
    RingHom.id_apply, bernoulli'_three, zero_div]

/-- Exact coefficients of `GRR.toddSeries ^ 4` in degrees `≤ 3`. -/
theorem coeff_toddSeries_four_le_three :
    PowerSeries.coeff 0 (GRR.toddSeries ^ 4) = 1 ∧
    PowerSeries.coeff 1 (GRR.toddSeries ^ 4) = 2 ∧
    PowerSeries.coeff 2 (GRR.toddSeries ^ 4) = 11 / 6 ∧
    PowerSeries.coeff 3 (GRR.toddSeries ^ 4) = 1 := by
  let Q : Polynomial ℚ :=
    1 + Polynomial.C (1 / 2 : ℚ) * Polynomial.X + Polynomial.C (1 / 12 : ℚ) * Polynomial.X ^ 2
  have htrunc : PowerSeries.trunc 4 GRR.toddSeries = Q := by
    ext d
    rw [PowerSeries.coeff_trunc]
    rcases lt_or_ge d 4 with hd | hd
    · split_ifs with hlt
      · interval_cases d
        · simp [Q, Polynomial.coeff_one, coeff_toddSeries_zero]
        · simp [Q, Polynomial.coeff_one, coeff_toddSeries_one]
        · simp [Q, Polynomial.coeff_one, coeff_toddSeries_two]
        · simp [Q, Polynomial.coeff_one, coeff_toddSeries_three]
      · exact absurd hd hlt
    · split_ifs with hlt
      · omega
      · simp only [Q, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul,
          Polynomial.coeff_X, Polynomial.coeff_X_pow]
        split_ifs <;> first | omega | ring
  have hpow : ∀ d < 4, PowerSeries.coeff d (GRR.toddSeries ^ 4) = (Q ^ 4).coeff d := by
    intro d hd
    rw [← PowerSeries.coeff_coe_trunc_of_lt hd, ← PowerSeries.trunc_trunc_pow, htrunc,
      ← Polynomial.coe_pow, PowerSeries.coeff_coe_trunc_of_lt hd, Polynomial.coeff_coe]
  have hQ_coeff : ∀ k : ℕ, Q.coeff k =
      if k = 0 then (1 : ℚ) else if k = 1 then 1 / 2 else if k = 2 then 1 / 12 else 0 := by
    intro k
    simp only [Q, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_X_pow]
    rcases eq_or_ne k 0 with rfl | h0
    · norm_num
    · rcases eq_or_ne k 1 with rfl | h1
      · norm_num
      · rcases eq_or_ne k 2 with rfl | h2
        · norm_num
        · simp [h0, h1, h1.symm, h2]
  have hQ2_coeff : ∀ d : ℕ, (Q ^ 2).coeff d =
      ∑ k ∈ Finset.range (d + 1), Q.coeff k * Q.coeff (d - k) := by
    intro d
    rw [pow_two, Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => Q.coeff a * Q.coeff b)]
  have hQ4_coeff : ∀ d : ℕ, (Q ^ 4).coeff d =
      ∑ k ∈ Finset.range (d + 1), (Q ^ 2).coeff k * (Q ^ 2).coeff (d - k) := by
    intro d
    rw [show Q ^ 4 = Q ^ 2 * Q ^ 2 by ring, Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => (Q ^ 2).coeff a * (Q ^ 2).coeff b)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hpow 0 (by omega), hQ4_coeff 0]
    norm_num [hQ2_coeff, hQ_coeff]
  · rw [hpow 1 (by omega), hQ4_coeff 1]
    norm_num [hQ2_coeff, hQ_coeff, Finset.sum_range_succ]
  · rw [hpow 2 (by omega), hQ4_coeff 2]
    norm_num [hQ2_coeff, hQ_coeff, Finset.sum_range_succ]
  · rw [hpow 3 (by omega), hQ4_coeff 3]
    norm_num [hQ2_coeff, hQ_coeff, Finset.sum_range_succ]

/-- **Identification of `m2_positroid_todd_class` with `td(ℙ³)`**:
in `H*(ℙ³; ℝ) = ℝ[h]/(h⁴)`, `(pnToddClass 3).td = h³ + (11/6)h² + 2h + 1`. -/
theorem p3_todd_matches_m2_positroid_todd_class :
    (pnToddClass 3).td =
      InfoGeometry.Topology.m2_positroid_todd_class (pnCohomology 3) (chowH 3 ℝ) := by
  rw [pnToddClass, InfoGeometry.Topology.m2_positroid_todd_class, ← map_pow, truncEvalReal,
    chowH, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  change Ideal.Quotient.mk _ ((PowerSeries.trunc 4 (GRR.toddSeries ^ 4)).map (Rat.castHom ℝ)) =
    Ideal.Quotient.mk _ Polynomial.X ^ 3 +
      (11 / 6 : ℝ) • Ideal.Quotient.mk _ Polynomial.X ^ 2 +
      (2 : ℝ) • Ideal.Quotient.mk _ Polynomial.X + 1
  have hsmul : ∀ (c : ℝ) (P : Polynomial ℝ),
      c • Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial ℝ) ^ 4}) P =
        Ideal.Quotient.mk _ (Polynomial.C c * P) := by
    intro c P
    rw [← Polynomial.smul_eq_C_mul]
    rfl
  rw [← map_pow, ← map_pow, hsmul, hsmul, ← map_one (Ideal.Quotient.mk _), ← map_add, ← map_add,
    ← map_add, Ideal.Quotient.eq, Ideal.mem_span_singleton]
  refine Polynomial.X_pow_dvd_iff.mpr fun d hd => ?_
  rw [Polynomial.coeff_sub, Polynomial.coeff_map, PowerSeries.coeff_trunc]
  split_ifs with hlt
  · have hcoeffs := coeff_toddSeries_four_le_three
    interval_cases d
    · simp [Polynomial.coeff_one, Polynomial.coeff_X_pow, hcoeffs.1]
    · simp [Polynomial.coeff_one, Polynomial.coeff_X_pow, hcoeffs.2.1]
    · simp [Polynomial.coeff_one, Polynomial.coeff_X_pow, hcoeffs.2.2.1]
    · simp [Polynomial.coeff_one, Polynomial.coeff_X_pow, hcoeffs.2.2.2]
  · exact absurd hd hlt

/-! ### Part (c): Noncommutative-Safe K-Ring / Chow-Ring Bridge (`[Ring R]`) -/

/-- Noncommutative-safe truncated power series evaluation `ℚ⟦X⟧ →+* R` at any nilpotent
element `h : R` (`h ^ (n + 1) = 0`) over an arbitrary noncommutative ring `[Ring R] [Algebra ℚ R]`. -/
noncomputable def noncommExpEval {R : Type*} [Ring R] [Algebra ℚ R]
    {n : ℕ} (h : R) (hn : h ^ (n + 1) = 0) : ℚ⟦X⟧ →+* R where
  toFun F := ∑ k ∈ Finset.range (n + 1), (PowerSeries.coeff k F) • h ^ k
  map_one' := by
    rw [Finset.sum_eq_single 0]
    · rw [PowerSeries.coeff_one]
      split_ifs
      · rw [one_smul, pow_zero]
      · contradiction
    · intro k _ hk
      rw [PowerSeries.coeff_one]
      split_ifs with heq
      · exact absurd heq hk
      · rw [zero_smul]
    · intro h0
      exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h0
  map_mul' F G := by
    have hvan : ∀ a b : ℕ, n + 1 ≤ a + b →
        ((PowerSeries.coeff a F) • h ^ a) * ((PowerSeries.coeff b G) • h ^ b) = 0 := by
      intro a b hab
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_add]
      have hpow0 : h ^ (a + b) = 0 := by
        have hexp : a + b = (a + b - (n + 1)) + (n + 1) := by omega
        rw [hexp, pow_add, hn, mul_zero]
      rw [hpow0, smul_zero]
    rw [Finset.sum_mul_sum]
    have hdiag :
        (∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1),
            ((PowerSeries.coeff a F) • h ^ a) * ((PowerSeries.coeff b G) • h ^ b)) =
          ∑ k ∈ Finset.range (n + 1), ∑ a ∈ Finset.range (k + 1),
            ((PowerSeries.coeff a F) • h ^ a) * ((PowerSeries.coeff (k - a) G) • h ^ (k - a)) := by
      rw [Finset.sum_range_diag_flip (n + 1)
        (fun a b => ((PowerSeries.coeff a F) • h ^ a) * ((PowerSeries.coeff b G) • h ^ b))]
      refine Finset.sum_congr rfl fun a ha => ?_
      have ha' : a < n + 1 := Finset.mem_range.mp ha
      symm
      refine Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) fun b _ hb => ?_
      exact hvan a b (by simp only [Finset.mem_range, not_lt] at hb; omega)
    rw [hdiag]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => PowerSeries.coeff a F * PowerSeries.coeff b G), Finset.sum_smul]
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha' : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_add, Nat.add_sub_cancel' ha']
  map_zero' := by
    simp only [map_zero, zero_smul, Finset.sum_const_zero]
  map_add' F G := by
    simp only [map_add, add_smul, Finset.sum_add_distrib]

theorem noncommExpEval_X {R : Type*} [Ring R] [Algebra ℚ R]
    {n : ℕ} (h : R) (hn : h ^ (n + 1) = 0) :
    noncommExpEval h hn PowerSeries.X = h := by
  cases n with
  | zero =>
    rw [noncommExpEval, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Finset.sum_range_one,
      PowerSeries.coeff_X]
    simp only [zero_ne_one, ↓reduceIte, zero_smul]
    rw [pow_one] at hn
    exact hn.symm
  | succ n =>
    rw [noncommExpEval, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Finset.sum_eq_single 1]
    · rw [PowerSeries.coeff_X]
      simp only [↓reduceIte, one_smul, pow_one]
    · intro k _ hk
      rw [PowerSeries.coeff_X]
      split_ifs with heq
      · exact absurd heq hk
      · rw [zero_smul]
    · intro h1
      exact absurd (Finset.mem_range.mpr (by omega)) h1

/-- **Noncommutative Rank-1 Koszul & `ProjectiveSpaceGrothendieckRing` Bridge**:
for any nilpotent `h` (`h ^ (n + 1) = 0`) in an arbitrary noncommutative `[Ring R] [Algebra ℚ R]`,
`T = noncommExpEval h hn expNeg` satisfies `(1 - T)^(n+1) = 0`, `IsUnit T`, `IsNilpotent (1 - T)`,
and `td(h) * (1 - T) = h`. -/
theorem noncomm_rankOne_koszul_of_nilpotent {R : Type*} [Ring R] [Algebra ℚ R]
    {n : ℕ} (h : R) (hn : h ^ (n + 1) = 0) :
    let T := noncommExpEval h hn GRR.expNeg
    (1 - T) ^ (n + 1) = 0 ∧
    IsUnit T ∧
    IsNilpotent (1 - T) ∧
    noncommExpEval h hn GRR.toddSeries * (1 - T) = h := by
  intro T
  have hrel : (1 - T) ^ (n + 1) = 0 := by
    have hT : 1 - T = noncommExpEval h hn (1 - GRR.expNeg) := by
      rw [map_sub, map_one]
    rw [hT, ← map_pow, one_sub_expNeg_factorization]
    have hcomm : Commute (PowerSeries.X : ℚ⟦X⟧) toddSeriesInv := Commute.all _ _
    rw [hcomm.mul_pow, map_mul, map_pow, noncommExpEval_X, hn, zero_mul]
  have hunit : IsUnit T :=
    ProjectiveSpaceGrothendieckRing.projective_space_unit T n hrel
  have hnilp : IsNilpotent (1 - T) :=
    ProjectiveSpaceGrothendieckRing.projective_space_nilpotent T n hrel
  have hkoszul : noncommExpEval h hn GRR.toddSeries * (1 - T) = h := by
    rw [show 1 - T = noncommExpEval h hn (1 - GRR.expNeg) from by rw [map_sub, map_one],
      ← map_mul, GRR.toddSeries_mul_one_sub_expNeg, noncommExpEval_X]
  exact ⟨hrel, hunit, hnilp, hkoszul⟩

/-- **Noncommutative `Gr(2,4)` Elimination Bridge**: lifts `GrassmannianGrothendieckRing`
elimination over arbitrary noncommutative `[Ring R]` and preserves relations under any `RingHom`. -/
theorem noncomm_gr24_elimination {R S : Type*} [Ring R] [Ring S]
    (φ : R →+* S) (e₁ e₂ f₁ f₂ : R)
    (h1 : e₁ + f₁ = 4)
    (h2 : e₂ + e₁ * f₁ + f₂ = 6)
    (h3 : e₂ * f₁ + e₁ * f₂ = 4)
    (h4 : e₂ * f₂ = 1) :
    (e₂ * (4 - e₁) + e₁ * (6 - e₂ - 4 * e₁ + e₁ ^ 2) = 4) ∧
    (e₂ * (6 - e₂ - 4 * e₁ + e₁ ^ 2) = 1) ∧
    (φ e₂ * (4 - φ e₁) + φ e₁ * (6 - φ e₂ - 4 * φ e₁ + (φ e₁) ^ 2) = 4) := by
  have r3 := GrassmannianGrothendieckRing.rel3_elim e₁ e₂ f₁ f₂ h1 h2 h3
  have r4 := GrassmannianGrothendieckRing.rel4_elim e₁ e₂ f₁ f₂ h1 h2 h4
  have h1' : φ e₁ + φ f₁ = 4 := by
    rw [← map_add, h1, map_ofNat]
  have h2' : φ e₂ + φ e₁ * φ f₁ + φ f₂ = 6 := by
    rw [← map_mul, ← map_add, ← map_add, h2, map_ofNat]
  have h3' : φ e₂ * φ f₁ + φ e₁ * φ f₂ = 4 := by
    rw [← map_mul, ← map_mul, ← map_add, h3, map_ofNat]
  exact ⟨r3, r4, GrassmannianGrothendieckRing.rel3_elim (φ e₁) (φ e₂) (φ f₁) (φ f₂) h1' h2' h3'⟩

/-- Concrete nilpotent `2 × 2` Jordan block over `ℝ`. -/
def nilpotentShift2 : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 1; 0, 0]

theorem nilpotentShift2_sq : nilpotentShift2 ^ 2 = 0 := by
  ext i j
  rw [pow_two, Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;> simp [nilpotentShift2]

/-- Concrete noncommutative matrix realization of the rank-1 Koszul identity and unit `e^{-N}`
at `nilpotentShift2 : Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem matrix2_koszul_trace_realization :
    let T := noncommExpEval nilpotentShift2 nilpotentShift2_sq GRR.expNeg
    IsUnit T ∧
    Matrix.trace (noncommExpEval nilpotentShift2 nilpotentShift2_sq GRR.toddSeries * (1 - T)) = 0 := by
  have h := noncomm_rankOne_koszul_of_nilpotent nilpotentShift2 nilpotentShift2_sq
  refine ⟨h.2.1, ?_⟩
  rw [h.2.2.2, Matrix.trace]
  simp [nilpotentShift2]

/-- Scalar `ℝ` specialization via any character `χ : R →+* ℝ` killing `h`, connecting
`noncommExpEval` to `GrothendieckRiemannRochChernBridge.chernCharacter`. -/
theorem noncommExpEval_scalar_chern_bridge {R : Type*} [Ring R] [Algebra ℚ R]
    {n : ℕ} (h : R) (hn : h ^ (n + 1) = 0)
    (χ : R →+* ℝ) (hχ : χ h = 0) (F G : ℚ⟦X⟧) :
    GrothendieckRiemannRochChernBridge.chernCharacter (χ (noncommExpEval h hn F)) =
      ((PowerSeries.coeff 0 F : ℚ) : ℝ) ∧
    GrothendieckRiemannRochChernBridge.chernCharacter (χ (noncommExpEval h hn (F * G))) =
      GrothendieckRiemannRochChernBridge.chernCharacter (χ (noncommExpEval h hn F)) *
        GrothendieckRiemannRochChernBridge.chernCharacter (χ (noncommExpEval h hn G)) := by
  have hrank : χ (noncommExpEval h hn F) = ((PowerSeries.coeff 0 F : ℚ) : ℝ) := by
    change χ (∑ k ∈ Finset.range (n + 1), (PowerSeries.coeff k F) • h ^ k) = _
    rw [map_sum, Finset.sum_eq_single 0]
    · rw [pow_zero, Algebra.smul_def, map_mul, map_one, mul_one, ← RingHom.comp_apply,
        Subsingleton.elim (χ.comp (algebraMap ℚ R)) (Rat.castHom ℝ)]
      rfl
    · intro k _ hk
      have hpow : χ (h ^ k) = 0 := by
        rw [map_pow, hχ, zero_pow hk]
      rw [Algebra.smul_def, map_mul, hpow, mul_zero]
    · intro h0
      exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h0
  refine ⟨hrank, ?_⟩
  rw [map_mul, map_mul, GrothendieckRiemannRochChernBridge.chern_character_mul]
