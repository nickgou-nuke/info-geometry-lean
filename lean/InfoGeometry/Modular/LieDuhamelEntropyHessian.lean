/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Modular.RelativeModularDrazinTodd
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

open scoped BigOperators Matrix Topology
open Filter

namespace InfoGeometry.Modular

noncomputable section

/-! ## 0. Scalar Helpers & Non-Commutativity Witness -/

private lemma scalar_exp_mul_exprel_neg (p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    q * exprel (Real.log p - Real.log q) = p * exprel (Real.log q - Real.log p) := by
  have hneg : Real.log q - Real.log p = -(Real.log p - Real.log q) := by ring
  rw [hneg, exprel_neg, Real.exp_neg, Real.exp_sub, Real.exp_log hp, Real.exp_log hq]
  have hp_ne : p ≠ 0 := ne_of_gt hp
  have hq_ne : q ≠ 0 := ne_of_gt hq
  field_simp

private lemma scalar_duhamel_integrand (p q t : ℝ) (hp : 0 < p) (hq : 0 < q) :
    q * Real.exp (t * (Real.log p - Real.log q)) = p ^ t * q ^ (1 - t) := by
  rw [Real.rpow_def_of_pos hp t, Real.rpow_def_of_pos hq (1 - t)]
  have hq_exp : q = Real.exp (Real.log q) := (Real.exp_log hq).symm
  conv_lhs => rw [hq_exp]
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  rw [Real.log_exp]
  ring

private lemma scalar_kubo_inv_right_eq_left (p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    dexpInv (Real.log p - Real.log q) / q = todd (Real.log p - Real.log q) / p := by
  unfold todd
  rw [Real.exp_sub, Real.exp_log hp, Real.exp_log hq]
  have hp_ne : p ≠ 0 := ne_of_gt hp
  have hq_ne : q ≠ 0 := ne_of_gt hq
  field_simp

private lemma scalar_kubo_mul_inv_cancel (p q x : ℝ) (hq : 0 < q) :
    (dexpInv (Real.log p - Real.log q) / q) * (q * exprel (Real.log p - Real.log q) * x) = x := by
  have hq_ne : q ≠ 0 := ne_of_gt hq
  calc
    (dexpInv (Real.log p - Real.log q) / q) * (q * exprel (Real.log p - Real.log q) * x)
        = (q / q) * (dexpInv (Real.log p - Real.log q) * exprel (Real.log p - Real.log q)) * x := by
            ring
    _ = x := by rw [div_self hq_ne, dexpInv_mul_exprel, one_mul, one_mul]

private lemma scalar_bkm_inv_symm (p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    dexpInv (Real.log p - Real.log q) / q = dexpInv (Real.log q - Real.log p) / p := by
  rw [scalar_kubo_inv_right_eq_left p q hp hq, todd_eq_dexpInv_neg]
  have hneg : -(Real.log p - Real.log q) = Real.log q - Real.log p := by ring
  rw [hneg]

private lemma scalar_diag_bkm_eq_fisher (p v : ℝ) :
    v * (dexpInv (Real.log p - Real.log p) / p * v) = v ^ 2 / p := by
  rw [sub_self, dexpInv_zero]
  ring

private lemma scalar_bkm_entry_comm (w x y : ℝ) : x * (w * y) = y * (w * x) := by
  ring

private lemma scalar_sub_mul_comm (a b x : ℝ) : a * x - x * b = (a - b) * x := by
  ring

private lemma scalar_sq_mul_pos {a b : ℝ} (ha : 0 < a) (hb : b ≠ 0) :
    0 < b * (a * b) := by
  have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero hb
  have heq : b * (a * b) = a * b ^ 2 := by ring
  rw [heq]
  exact mul_pos ha hb2

private lemma scalar_kl_term_second_deriv (p v : ℝ) (hp : 0 < p) :
    HasDerivAt (fun t : ℝ => v * (Real.log (p + t * v) - Real.log p)) (v ^ 2 / p) 0 := by
  have hlin : HasDerivAt (fun t : ℝ => p + t * v) v 0 := by
    have h1 : HasDerivAt (fun t : ℝ => t * v) (1 * v) 0 := (hasDerivAt_id 0).mul_const v
    exact ((hasDerivAt_const (0 : ℝ) p).fun_add h1).congr_deriv (by ring)
  have hp0 : p + 0 * v ≠ 0 := by simp [ne_of_gt hp]
  have hlog : HasDerivAt (fun t : ℝ => Real.log (p + t * v)) (v / p) 0 := by
    have h := hlin.log hp0
    exact h.congr_deriv (by simp [div_eq_mul_inv])
  exact ((hlog.sub_const (Real.log p)).const_mul v).congr_deriv (by ring)

private lemma scalar_kl_term_first_deriv {p v t : ℝ} (ht : 0 < p + t * v) :
    HasDerivAt (fun s : ℝ => (p + s * v) * (Real.log (p + s * v) - Real.log p) - s * v)
      (v * (Real.log (p + t * v) - Real.log p)) t := by
  have hlin : HasDerivAt (fun s : ℝ => p + s * v) v t := by
    have h1 : HasDerivAt (fun s : ℝ => s * v) (1 * v) t := (hasDerivAt_id t).mul_const v
    exact ((hasDerivAt_const t p).fun_add h1).congr_deriv (by ring)
  have hlog : HasDerivAt (fun s : ℝ => Real.log (p + s * v) - Real.log p) (v / (p + t * v)) t :=
    (hlin.log (ne_of_gt ht)).sub_const (Real.log p)
  have hprod :
      HasDerivAt (fun s : ℝ => (p + s * v) * (Real.log (p + s * v) - Real.log p))
        (v * (Real.log (p + t * v) - Real.log p) + v) t := by
    refine (hlin.mul hlog).congr_deriv ?_
    have hne : p + t * v ≠ 0 := ne_of_gt ht
    have hne' : p + v * t ≠ 0 := by rwa [mul_comm]
    field_simp
  have hsub := hprod.fun_sub ((hasDerivAt_id t).mul_const v)
  exact hsub.congr_deriv (by ring)

private lemma scalar_exp_weighted_deriv (p a t : ℝ) :
    HasDerivAt (fun s : ℝ => p * Real.exp (s * a)) (p * a * Real.exp (t * a)) t := by
  have h1 : HasDerivAt (fun s : ℝ => s * a) (1 * a) t := (hasDerivAt_id t).mul_const a
  have h2 : HasDerivAt (fun s : ℝ => Real.exp (s * a)) (Real.exp (t * a) * (1 * a)) t := by
    simpa [Function.comp_def] using (Real.hasDerivAt_exp (t * a)).comp t h1
  exact (h2.const_mul p).congr_deriv (by ring)

/-- Concrete 2×2 real matrix witness confirming non-commutativity of the carrier. -/
def lieDuhamelWitnessA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0

/-- Second concrete 2×2 real matrix witness. -/
def lieDuhamelWitnessB : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => if i = 1 ∧ j = 0 then 1 else 0

theorem lieDuhamel_mat2_noncomm_witness :
    lieDuhamelWitnessA * lieDuhamelWitnessB ≠ lieDuhamelWitnessB * lieDuhamelWitnessA := by
  intro h
  have h00 := congr_fun (congr_fun h 0) 0
  simp [lieDuhamelWitnessA, lieDuhamelWitnessB, Matrix.mul_apply] at h00

/-! ## 1. Matrix Lie Adjoint, Maurer–Cartan Trivializations, & Duhamel Integral -/

/-- Matrix Lie adjoint action `ad_H(X) = H X - X H`. -/
def lieAd {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H X : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  H * X - X * H

theorem lieAd_diagonal_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : ι → ℝ) (X : Matrix ι ι ℝ) (i j : ι) :
    lieAd (Matrix.diagonal h) X i j = (h i - h j) * X i j := by
  simp only [lieAd, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  exact scalar_sub_mul_comm (h i) (h j) (X i j)

/-- Relative Kubo–Mori superoperator `K_{p|q}(X)_{ij} = q_j * exprel(log p_i - log q_j) * X_{ij}`. -/
def relKuboAction {ι : Type*} (p q : ι → ℝ) (X : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => q j * exprel (Real.log (p i) - Real.log (q j)) * X i j

/-- Left-trivialized (Todd-paired) Kubo–Mori action `p_i * exprel(log q_j - log p_i) * X_{ij}`. -/
def relKuboLeftAction {ι : Type*} (p q : ι → ℝ) (X : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => p i * exprel (Real.log (q j) - Real.log (p i)) * X i j

/-- Right/left Maurer–Cartan trivialization equivalence for `relKuboAction`. -/
theorem relKuboAction_eq_leftAction {ι : Type*} {p q : ι → ℝ}
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) (X : Matrix ι ι ℝ) :
    relKuboAction p q X = relKuboLeftAction p q X := by
  ext i j
  simp only [relKuboAction, relKuboLeftAction, Matrix.of_apply]
  rw [scalar_exp_mul_exprel_neg (p i) (q j) (hp i) (hq j)]

/-- Duhamel state-interpolation integral formula:
    `K_{p|q}(X)_{ij} = ∫₀¹ p_i^t q_j^{1-t} X_{ij} dt`. -/
theorem relKuboAction_duhamel_integral {ι : Type*} {p q : ι → ℝ}
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) (X : Matrix ι ι ℝ) (i j : ι) :
    relKuboAction p q X i j =
      ∫ t in (0 : ℝ)..1, (p i) ^ t * (q j) ^ (1 - t) * X i j := by
  simp only [relKuboAction, Matrix.of_apply]
  rw [exprel_eq_integral, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_mul_const]
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [scalar_duhamel_integrand (p i) (q j) t (hp i) (hq j)]

/-- Right-Bernoulli inverse Kubo–Mori superoperator `K_{p|q}⁻¹(X)_{ij} = (dexpInv(g_{ij}) / q_j) X_{ij}`. -/
def relKuboInvAction {ι : Type*} (p q : ι → ℝ) (X : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => (dexpInv (Real.log (p i) - Real.log (q j)) / q j) * X i j

/-- Left-Todd inverse Kubo–Mori superoperator `(todd(g_{ij}) / p_i) X_{ij}`. -/
def relKuboInvToddAction {ι : Type*} (p q : ι → ℝ) (X : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => (todd (Real.log (p i) - Real.log (q j)) / p i) * X i j

theorem relKuboInvAction_eq_toddAction {ι : Type*} {p q : ι → ℝ}
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) (X : Matrix ι ι ℝ) :
    relKuboInvAction p q X = relKuboInvToddAction p q X := by
  ext i j
  simp only [relKuboInvAction, relKuboInvToddAction, Matrix.of_apply]
  rw [scalar_kubo_inv_right_eq_left (p i) (q j) (hp i) (hq j)]

theorem relKuboInvAction_comp_action {ι : Type*} {p q : ι → ℝ}
    (hq : ∀ i, 0 < q i) (X : Matrix ι ι ℝ) :
    relKuboInvAction p q (relKuboAction p q X) = X := by
  ext i j
  simp only [relKuboInvAction, relKuboAction, Matrix.of_apply]
  exact scalar_kubo_mul_inv_cancel (p i) (q j) (X i j) (hq j)

/-- Maurer–Cartan intertwining identity: for `G = log p`, `K_{p|p}(ad_G X) = [diag p, X]`. -/
theorem maurerCartan_commutator_intertwine {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ι → ℝ} (hp : ∀ i, 0 < p i) (X : Matrix ι ι ℝ) :
    relKuboAction p p (lieAd (Matrix.diagonal fun i => Real.log (p i)) X) =
      lieAd (Matrix.diagonal p) X := by
  ext i j
  simp only [relKuboAction, Matrix.of_apply]
  rw [lieAd_diagonal_apply, lieAd_diagonal_apply]
  have hmul :
      p j * exprel (Real.log (p i) - Real.log (p j)) *
          ((Real.log (p i) - Real.log (p j)) * X i j) =
        p j * ((Real.log (p i) - Real.log (p j)) *
          exprel (Real.log (p i) - Real.log (p j))) * X i j := by ring
  rw [hmul, exprel_mul, Real.exp_sub, Real.exp_log (hp i), Real.exp_log (hp j)]
  have hj : p j ≠ 0 := ne_of_gt (hp j)
  field_simp

/-! ## 2. BKM Relative Entropy Hessian Inner Product & Fisher–Rao Reduction -/

/-- Bogoliubov–Kubo–Mori (BKM) relative entropy Hessian bilinear pairing
    `⟨X, Y⟩_p = ∑_{i,j} X_{ij} (K_{p|p}⁻¹(Y))_{ij}` on real symmetric/general matrices. -/
def bkmInner {ι : Type*} [Fintype ι] (p : ι → ℝ) (X Y : Matrix ι ι ℝ) : ℝ :=
  ∑ i : ι, ∑ j : ι, X i j * relKuboInvAction p p Y i j

theorem bkmInner_symm {ι : Type*} [Fintype ι] (p : ι → ℝ)
    (X Y : Matrix ι ι ℝ) :
    bkmInner p X Y = bkmInner p Y X := by
  unfold bkmInner
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [relKuboInvAction, Matrix.of_apply]
  exact scalar_bkm_entry_comm _ (X i j) (Y i j)

theorem bkmInner_nonneg {ι : Type*} [Fintype ι] {p : ι → ℝ} (hp : ∀ i, 0 < p i)
    (X : Matrix ι ι ℝ) :
    0 ≤ bkmInner p X X := by
  unfold bkmInner
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  simp only [relKuboInvAction, Matrix.of_apply]
  have hw : 0 ≤ dexpInv (Real.log (p i) - Real.log (p j)) / p j :=
    le_of_lt (div_pos (dexpInv_pos _) (hp j))
  by_cases hx : X i j = 0
  · simp [hx]
  · exact le_of_lt (scalar_sq_mul_pos (div_pos (dexpInv_pos _) (hp j)) hx)

/-- Strict positive-definiteness of the BKM relative entropy Hessian inner product. -/
theorem bkmInner_pos_of_ne_zero {ι : Type*} [Fintype ι] {p : ι → ℝ} (hp : ∀ i, 0 < p i)
    {X : Matrix ι ι ℝ} (hX : X ≠ 0) :
    0 < bkmInner p X X := by
  have hex : ∃ i j : ι, X i j ≠ 0 := by
    by_contra h
    push Not at h
    exact hX (Matrix.ext h)
  obtain ⟨i₀, j₀, hne⟩ := hex
  unfold bkmInner
  have hterm_pos : 0 < X i₀ j₀ * relKuboInvAction p p X i₀ j₀ := by
    simp only [relKuboInvAction, Matrix.of_apply]
    exact scalar_sq_mul_pos (div_pos (dexpInv_pos _) (hp j₀)) hne
  have hterm_nn : ∀ i j : ι, 0 ≤ X i j * relKuboInvAction p p X i j := by
    intro i j
    simp only [relKuboInvAction, Matrix.of_apply]
    by_cases hx : X i j = 0
    · simp [hx]
    · exact le_of_lt (scalar_sq_mul_pos (div_pos (dexpInv_pos _) (hp j)) hx)
  exact lt_of_lt_of_le hterm_pos <|
    le_trans
      (Finset.single_le_sum (fun j _ => hterm_nn i₀ j) (Finset.mem_univ j₀))
      (Finset.single_le_sum
        (fun i _ => Finset.sum_nonneg fun j _ => hterm_nn i j)
        (Finset.mem_univ i₀))

/-- Classical Fisher–Rao reduction: on diagonal tangent matrices, BKM equals `∑_i v_i² / p_i`. -/
theorem bkmInner_diagonal_eq_fisher {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) (v : ι → ℝ) :
    bkmInner p (Matrix.diagonal v) (Matrix.diagonal v) =
      ∑ i : ι, (v i) ^ 2 / p i := by
  unfold bkmInner
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp only [Matrix.diagonal_apply_eq, relKuboInvAction, Matrix.of_apply]
    exact scalar_diag_bkm_eq_fisher (p i) (v i)
  · intro j _ hji
    simp [Matrix.diagonal_apply_ne _ hji.symm]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ i))

/-! ## 3. Exact Second Derivative of the Kullback–Leibler Divergence Ray -/

/-- Unnormalized Kullback–Leibler (Bregman) divergence `D(q ‖ p) = ∑_i (q_i (log q_i - log p_i) - q_i + p_i)`. -/
def klDivergence {ι : Type*} [Fintype ι] (q p : ι → ℝ) : ℝ :=
  ∑ i : ι, (q i * (Real.log (q i) - Real.log (p i)) - q i + p i)

/-- KL divergence evaluated along the linear perturbation ray `t ↦ p + t v`. -/
def klRay {ι : Type*} [Fintype ι] (p v : ι → ℝ) (t : ℝ) : ℝ :=
  klDivergence (fun i => p i + t * v i) p

/-- Open-neighborhood positivity of `p + t v` around `t = 0`. -/
theorem klRay_eventually_pos {ι : Type*} [Fintype ι] {p : ι → ℝ}
    (hp : ∀ i, 0 < p i) (v : ι → ℝ) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i : ι, 0 < p i + t * v i := by
  refine Filter.eventually_all.mpr fun i => ?_
  have hcont : Continuous fun t : ℝ => p i + t * v i :=
    continuous_const.add (continuous_id.mul continuous_const)
  have h0 : 0 < p i + (0 : ℝ) * v i := by simp [hp i]
  exact hcont.continuousAt.eventually (isOpen_Ioi.mem_nhds h0)

/-- Exact first derivative of `klRay` at any strictly positive point `p + t v > 0`. -/
theorem klRay_hasDerivAt {ι : Type*} [Fintype ι] (p v : ι → ℝ) {t : ℝ}
    (ht : ∀ i : ι, 0 < p i + t * v i) :
    HasDerivAt (klRay p v)
      (∑ i : ι, v i * (Real.log (p i + t * v i) - Real.log (p i))) t := by
  have hfun : klRay p v =
      fun s : ℝ => ∑ i : ι,
        ((p i + s * v i) * (Real.log (p i + s * v i) - Real.log (p i)) - s * v i) := by
    ext s
    unfold klRay klDivergence
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hfun]
  exact HasDerivAt.fun_sum fun i _ => scalar_kl_term_first_deriv (ht i)

/-- Exact second derivative of the KL divergence ray at `t = 0` matches the BKM / Fisher–Rao metric. -/
theorem klRay_second_deriv_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ι → ℝ} (hp : ∀ i, 0 < p i) (v : ι → ℝ) :
    HasDerivAt (deriv (klRay p v))
      (bkmInner p (Matrix.diagonal v) (Matrix.diagonal v)) 0 := by
  rw [bkmInner_diagonal_eq_fisher p v]
  have heq :
      deriv (klRay p v) =ᶠ[𝓝 (0 : ℝ)]
        fun t : ℝ => ∑ i : ι, v i * (Real.log (p i + t * v i) - Real.log (p i)) := by
    filter_upwards [klRay_eventually_pos hp v] with t ht
    exact (klRay_hasDerivAt p v ht).deriv
  have hd :
      HasDerivAt (fun t : ℝ => ∑ i : ι, v i * (Real.log (p i + t * v i) - Real.log (p i)))
        (∑ i : ι, (v i) ^ 2 / p i) 0 :=
    HasDerivAt.fun_sum fun i _ => scalar_kl_term_second_deriv (p i) (v i) (hp i)
  exact hd.congr_of_eventuallyEq heq

/-! ## 4. Massieu Log-Partition Potential & Legendre Reciprocity -/

/-- Massieu log-partition potential `ψ(t) = log (∑_i p_i e^{t a_i})` along observable `a`. -/
def massieuPotential {ι : Type*} [Fintype ι] (p a : ι → ℝ) (t : ℝ) : ℝ :=
  Real.log (∑ i : ι, p i * Real.exp (t * a i))

/-- First derivative of `massieuPotential` equals the tilted expectation `E_{p_t}[a]`. -/
theorem massieu_hasDerivAt {ι : Type*} [Fintype ι] {p : ι → ℝ}
    (hp : ∀ i, 0 < p i) (hsum : ∑ i : ι, p i = 1) (a : ι → ℝ) (t : ℝ) :
    HasDerivAt (massieuPotential p a)
      ((∑ i : ι, p i * a i * Real.exp (t * a i)) /
        (∑ i : ι, p i * Real.exp (t * a i))) t := by
  have hZpos : 0 < ∑ i : ι, p i * Real.exp (t * a i) := by
    have hnonempty : ∃ i : ι, True := by
      by_contra h
      push Not at h
      have hz : ∑ i : ι, p i = 0 := Finset.sum_eq_zero fun i _ => False.elim (h i)
      linarith
    obtain ⟨i₀, _⟩ := hnonempty
    exact lt_of_lt_of_le (mul_pos (hp i₀) (Real.exp_pos _))
      (Finset.single_le_sum (fun i _ => le_of_lt (mul_pos (hp i) (Real.exp_pos _)))
        (Finset.mem_univ i₀))
  have hZ :
      HasDerivAt (fun s : ℝ => ∑ i : ι, p i * Real.exp (s * a i))
        (∑ i : ι, p i * a i * Real.exp (t * a i)) t :=
    HasDerivAt.fun_sum fun i _ => scalar_exp_weighted_deriv (p i) (a i) t
  exact hZ.log (ne_of_gt hZpos)

/-- First derivative of `massieuPotential` at `t = 0` is the mean `∑_i p_i a_i`. -/
theorem massieu_first_deriv_zero {ι : Type*} [Fintype ι] {p : ι → ℝ}
    (hp : ∀ i, 0 < p i) (hsum : ∑ i : ι, p i = 1) (a : ι → ℝ) :
    HasDerivAt (massieuPotential p a) (∑ i : ι, p i * a i) 0 := by
  have h := massieu_hasDerivAt hp hsum a 0
  exact h.congr_deriv (by simp [hsum])

/-- Second derivative of `massieuPotential` at `t = 0` is the variance `Var_p(a)`. -/
theorem massieu_second_deriv_zero {ι : Type*} [Fintype ι] {p : ι → ℝ}
    (hp : ∀ i, 0 < p i) (hsum : ∑ i : ι, p i = 1) (a : ι → ℝ) :
    HasDerivAt (deriv (massieuPotential p a))
      ((∑ i : ι, p i * (a i) ^ 2) - (∑ i : ι, p i * a i) ^ 2) 0 := by
  have hfun : deriv (massieuPotential p a) =
      fun t : ℝ => (∑ i : ι, p i * a i * Real.exp (t * a i)) /
        (∑ i : ι, p i * Real.exp (t * a i)) := by
    ext t
    exact (massieu_hasDerivAt hp hsum a t).deriv
  rw [hfun]
  have hnum :
      HasDerivAt (fun t : ℝ => ∑ i : ι, p i * a i * Real.exp (t * a i))
        (∑ i : ι, p i * (a i) ^ 2) 0 := by
    have h := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) =>
      scalar_exp_weighted_deriv (p i * a i) (a i) 0
    refine h.congr_deriv ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    simp; ring
  have hden :
      HasDerivAt (fun t : ℝ => ∑ i : ι, p i * Real.exp (t * a i))
        (∑ i : ι, p i * a i) 0 := by
    have h := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) =>
      scalar_exp_weighted_deriv (p i) (a i) 0
    exact h.congr_deriv (by simp)
  have hden0 : (∑ i : ι, p i * Real.exp ((0 : ℝ) * a i)) ≠ 0 := by
    simp [hsum]
  exact (hnum.div hden hden0).congr_deriv (by simp [hsum]; ring)

/-- Exact Legendre reciprocity: for a centered observable `a` (`∑ p_i a_i = 0`),
    the primal Fisher–Rao / BKM curvature on the conjugate tangent `v_i = p_i a_i`
    equals the dual Massieu log-partition variance `ψ''(0)`. -/
theorem legendre_fisher_massieu_reciprocity {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ι → ℝ} (hp : ∀ i, 0 < p i) (hsum : ∑ i : ι, p i = 1)
    {a : ι → ℝ} (hmean : ∑ i : ι, p i * a i = 0) :
    let v : ι → ℝ := fun i => p i * a i
    bkmInner p (Matrix.diagonal v) (Matrix.diagonal v) =
      deriv (deriv (massieuPotential p a)) 0 := by
  dsimp only
  rw [bkmInner_diagonal_eq_fisher p (fun i => p i * a i),
      (massieu_second_deriv_zero hp hsum a).deriv, hmean]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hpi : p i ≠ 0 := ne_of_gt (hp i)
  field_simp

end

end InfoGeometry.Modular
