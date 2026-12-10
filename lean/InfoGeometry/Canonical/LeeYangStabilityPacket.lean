/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Interval.Set.Infinite
import InfoGeometry.Canonical.AsanoRuelleEndpoint
import InfoGeometry.Canonical.PrimeHurwitzLimit
import InfoGeometry.Algebra.FiniteSpinAlgebra
import InfoGeometry.Canonical.PrimePartitionPolynomials
import InfoGeometry.Canonical.PrimeLeeYangFerromagnet

/-!
# InfoGeometry.Canonical.LeeYangStabilityPacket

Source-owned proposition packet and full constructive Asano--Ruelle proof for the
multivariate Lee--Yang stability theorem on `multiPartition`:

* multivariate zero-freeness inside the open unit polydisc;
* multivariate zero-freeness outside the closed unit polydisc;
* finite ferromagnetic Hopfield factorization on `FinitePrimeChainData`.
-/

noncomputable section

open scoped BigOperators

namespace InfoGeometry.Canonical.LeeYangStabilityPacket

open InfoGeometry.Canonical.PrimeHurwitzLimit
open InfoGeometry.Canonical.PrimePartitionPolynomials
open InfoGeometry.Canonical.PrimeLeeYangFerromagnet
open InfoGeometry.Canonical.AsanoRuelleEndpoint

section MultivariateAsanoRuelle

/-- Extend `k : α → γ` by placing `b : γ` at `none : Option α`. -/
private def optExtend {α γ : Type*} (b : γ) (k : α → γ) : Option α → γ
  | none => b
  | some a => k a

@[simp] private lemma optExtend_none {α γ : Type*} (b : γ) (k : α → γ) :
    optExtend b k none = b := rfl

@[simp] private lemma optExtend_some {α γ : Type*} (b : γ) (k : α → γ) (a : α) :
    optExtend b k (some a) = k a := rfl

/-- Multiaffine polynomial evaluated at complex fugacities `z : α → ℂ`. -/
def evalMultiaffine {α : Type*} [Fintype α] [DecidableEq α]
    (c : (α → Bool) → ℂ) (z : α → ℂ) : ℂ :=
  ∑ k : α → Bool, c k * ∏ i : α, if k i then z i else 1

/-- Unit-exterior zero-freeness together with nonvanishing top (all-`true`) coefficient. -/
def IsMultiaffineExteriorZeroFree {α : Type*} [Fintype α] [DecidableEq α]
    (c : (α → Bool) → ℂ) : Prop :=
  c (fun _ => true) ≠ 0 ∧
    ∀ z : α → ℂ, (∀ i : α, 1 < ‖z i‖) → evalMultiaffine c z ≠ 0

private lemma evalMultiaffine_equiv {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (c : (β → Bool) → ℂ) (z : α → ℂ) :
    evalMultiaffine (fun k : α → Bool => c (k ∘ e.symm)) z =
      evalMultiaffine c (z ∘ e.symm) := by
  unfold evalMultiaffine
  refine Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl Bool)) _ _ ?_
  intro k
  simp only [Equiv.arrowCongr, Equiv.coe_fn_mk, Equiv.refl_apply, Function.comp_apply]
  congr 1
  exact Fintype.prod_equiv e (fun a => if k a then z a else 1)
    (fun b => if k (e.symm b) then z (e.symm b) else 1) (fun a => by simp)

theorem isMultiaffineExteriorZeroFree_equiv {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) {c : (β → Bool) → ℂ}
    (hc : IsMultiaffineExteriorZeroFree c) :
    IsMultiaffineExteriorZeroFree (fun k : α → Bool => c (k ∘ e.symm)) := by
  refine ⟨?_, ?_⟩
  · simpa [Function.comp_def] using hc.1
  · intro z hz
    rw [evalMultiaffine_equiv]
    exact hc.2 (z ∘ e.symm) (fun b => hz (e.symm b))

theorem isMultiaffineExteriorZeroFree_smul {α : Type*} [Fintype α] [DecidableEq α]
    {a : ℂ} (ha : a ≠ 0) {c : (α → Bool) → ℂ}
    (hc : IsMultiaffineExteriorZeroFree c) :
    IsMultiaffineExteriorZeroFree (fun k => a * c k) := by
  refine ⟨mul_ne_zero ha hc.1, ?_⟩
  intro z hz
  have hev : evalMultiaffine (fun k => a * c k) z = a * evalMultiaffine c z := by
    simp only [evalMultiaffine, mul_assoc, ← Finset.mul_sum]
  rw [hev]
  exact mul_ne_zero ha (hc.2 z hz)

private def optionBoolFunEquiv {α : Type*} : (Bool × (α → Bool)) ≃ (Option α → Bool) where
  toFun p := optExtend p.1 p.2
  invFun k := (k none, fun a => k (some a))
  left_inv p := by rcases p with ⟨b, r⟩; rfl
  right_inv k := by ext x; cases x <;> rfl

private lemma evalMultiaffine_option {α : Type*} [Fintype α] [DecidableEq α]
    (c : (Option α → Bool) → ℂ) (u : ℂ) (x : α → ℂ) :
    evalMultiaffine c (optExtend u x) =
      evalMultiaffine (fun k => c (optExtend false k)) x +
        evalMultiaffine (fun k => c (optExtend true k)) x * u := by
  unfold evalMultiaffine
  have hsum := Fintype.sum_equiv optionBoolFunEquiv
    (fun p : Bool × (α → Bool) =>
      c (optExtend p.1 p.2) *
        ∏ o : Option α, if optExtend p.1 p.2 o then optExtend u x o else 1)
    (fun k : Option α → Bool =>
      c k * ∏ o : Option α, if k o then optExtend u x o else 1)
    (fun _ => rfl)
  rw [← hsum, Fintype.sum_prod_type, Fintype.sum_bool]
  have hterm : ∀ (b : Bool) (r : α → Bool),
      (∏ o : Option α, if optExtend b r o then optExtend u x o else 1) =
        (if b then u else 1) * ∏ a : α, if r a then x a else 1 := fun b r => by
    rw [Fintype.prod_option]; rfl
  simp_rw [hterm]
  simp only [↓reduceIte, Bool.false_eq_true, one_mul]
  simp_rw [show ∀ (a b : ℂ), a * (u * b) = (a * b) * u from fun a b => by ring]
  rw [← Finset.sum_mul]
  ring

private def finConsBoolEquiv (M : ℕ) : (Bool × (Fin M → Bool)) ≃ (Fin (M + 1) → Bool) where
  toFun p := Fin.cons p.1 p.2
  invFun k := (k 0, fun j => k j.succ)
  left_inv p := by
    rcases p with ⟨b, r⟩
    apply Prod.ext
    · rfl
    · funext i
      simp
  right_inv k := by
    ext i
    refine Fin.cases ?_ ?_ i <;> simp

private lemma evalMultiaffine_fin_succ {M : ℕ}
    (c : (Fin (M + 1) → Bool) → ℂ) (u : ℂ) (x : Fin M → ℂ) :
    evalMultiaffine c (Fin.cons u x) =
      evalMultiaffine (fun k => c (Fin.cons false k)) x +
        evalMultiaffine (fun k => c (Fin.cons true k)) x * u := by
  unfold evalMultiaffine
  have hsum := Fintype.sum_equiv (finConsBoolEquiv M)
    (fun p : Bool × (Fin M → Bool) =>
      c (Fin.cons p.1 p.2) *
        ∏ i : Fin (M + 1), if (Fin.cons p.1 p.2 : Fin (M + 1) → Bool) i = true then
          (Fin.cons u x : Fin (M + 1) → ℂ) i else 1)
    (fun k : Fin (M + 1) → Bool =>
      c k * ∏ i : Fin (M + 1), if k i = true then (Fin.cons u x : Fin (M + 1) → ℂ) i else 1)
    (fun _ => rfl)
  rw [← hsum, Fintype.sum_prod_type, Fintype.sum_bool]
  have hterm : ∀ (b : Bool) (r : Fin M → Bool),
      (∏ i : Fin (M + 1), if (Fin.cons b r : Fin (M + 1) → Bool) i = true then
        (Fin.cons u x : Fin (M + 1) → ℂ) i else 1) =
        (if b then u else 1) * ∏ j : Fin M, if r j then x j else 1 := fun b r => by
    rw [Fin.prod_univ_succ]; rfl
  simp_rw [hterm]
  simp only [↓reduceIte, Bool.false_eq_true, one_mul]
  simp_rw [show ∀ (a b : ℂ), a * (u * b) = (a * b) * u from fun a b => by ring]
  rw [← Finset.sum_mul]
  ring

private lemma evalMultiaffine_ones_fin :
    ∀ (M : ℕ) (z : Fin M → ℂ),
      evalMultiaffine (fun _ : Fin M → Bool => (1 : ℂ)) z = ∏ i : Fin M, (1 + z i)
  | 0, _ => by simp [evalMultiaffine]
  | M + 1, z => by
      have hz : z = Fin.cons (z 0) (fun j => z j.succ) := by
        ext i; refine Fin.cases ?_ ?_ i <;> simp
      conv_lhs => rw [hz, evalMultiaffine_fin_succ]
      rw [evalMultiaffine_ones_fin M]
      rw [Fin.prod_univ_succ (fun i => 1 + z i)]
      ring

private lemma evalMultiaffine_ones {α : Type*} [Fintype α] [DecidableEq α] (z : α → ℂ) :
    evalMultiaffine (fun _ : α → Bool => (1 : ℂ)) z = ∏ i : α, (1 + z i) := by
  let e := Fintype.equivFin α
  have h1 : evalMultiaffine (fun _ : α → Bool => (1 : ℂ)) z =
      evalMultiaffine (fun _ : Fin (Fintype.card α) → Bool => (1 : ℂ)) (z ∘ e.symm) := by
    simpa using (evalMultiaffine_equiv e (fun _ : Fin (Fintype.card α) → Bool => (1 : ℂ)) z)
  rw [h1, evalMultiaffine_ones_fin]
  exact Fintype.prod_equiv e.symm _ _ (fun _ => rfl)

theorem isMultiaffineExteriorZeroFree_ones (α : Type*) [Fintype α] [DecidableEq α] :
    IsMultiaffineExteriorZeroFree (fun _ : α → Bool => (1 : ℂ)) := by
  refine ⟨one_ne_zero, ?_⟩
  intro z hz
  rw [evalMultiaffine_ones, Finset.prod_ne_zero_iff]
  intro i _ h0
  have hnorm : ‖z i‖ = 1 := by
    have : z i = -1 := eq_neg_of_add_eq_zero_right h0
    rw [this, norm_neg, norm_one]
  linarith [hz i]

private def sumBoolFunEquiv {α β : Type*} :
    ((α → Bool) × (β → Bool)) ≃ (α ⊕ β → Bool) where
  toFun p := Sum.elim p.1 p.2
  invFun k := (fun a => k (Sum.inl a), fun b => k (Sum.inr b))
  left_inv p := by rcases p with ⟨p₁, p₂⟩; rfl
  right_inv k := by ext x; cases x <;> rfl

theorem isMultiaffineExteriorZeroFree_prod {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {c₁ : (α → Bool) → ℂ} {c₂ : (β → Bool) → ℂ}
    (hc₁ : IsMultiaffineExteriorZeroFree c₁) (hc₂ : IsMultiaffineExteriorZeroFree c₂) :
    IsMultiaffineExteriorZeroFree (fun k : α ⊕ β → Bool =>
      c₁ (fun a => k (Sum.inl a)) * c₂ (fun b => k (Sum.inr b))) := by
  refine ⟨mul_ne_zero hc₁.1 hc₂.1, ?_⟩
  intro z hz
  have hev : evalMultiaffine
      (fun k : α ⊕ β → Bool => c₁ (fun a => k (Sum.inl a)) * c₂ (fun b => k (Sum.inr b))) z =
      evalMultiaffine c₁ (fun a => z (Sum.inl a)) *
        evalMultiaffine c₂ (fun b => z (Sum.inr b)) := by
    unfold evalMultiaffine
    have hsum := Fintype.sum_equiv sumBoolFunEquiv
      (fun p : (α → Bool) × (β → Bool) =>
        (c₁ p.1 * c₂ p.2) * ∏ x : α ⊕ β, if Sum.elim p.1 p.2 x then z x else 1)
      (fun k : α ⊕ β → Bool =>
        (c₁ (fun a => k (Sum.inl a)) * c₂ (fun b => k (Sum.inr b))) *
          ∏ x : α ⊕ β, if k x then z x else 1)
      (fun _ => rfl)
    rw [← hsum, Fintype.sum_prod_type]
    simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr]
    calc ∑ a : α → Bool, ∑ b : β → Bool,
          (c₁ a * c₂ b) *
            ((∏ i : α, if a i then z (Sum.inl i) else 1) *
             (∏ j : β, if b j then z (Sum.inr j) else 1))
        = ∑ a : α → Bool, ∑ b : β → Bool,
            (c₁ a * ∏ i : α, if a i then z (Sum.inl i) else 1) *
              (c₂ b * ∏ j : β, if b j then z (Sum.inr j) else 1) := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_; ring
      _ = (∑ a : α → Bool, c₁ a * ∏ i : α, if a i then z (Sum.inl i) else 1) *
            (∑ b : β → Bool, c₂ b * ∏ j : β, if b j then z (Sum.inr j) else 1) := by
            rw [← Finset.sum_mul_sum]
  rw [hev]
  exact mul_ne_zero (hc₁.2 _ fun a => hz (Sum.inl a)) (hc₂.2 _ fun b => hz (Sum.inr b))

/-- Two-spin ferromagnetic edge coefficient function on `Bool` variables (`false` vs `true`). -/
def edgeCoeff (a b : ℝ) (k : Bool → Bool) : ℂ :=
  if k false = k true then (a : ℂ) else (b : ℂ)

theorem isMultiaffineExteriorZeroFree_edge {a b : ℝ} (hb : 0 < b) (hba : b ≤ a) :
    IsMultiaffineExteriorZeroFree (edgeCoeff a b) := by
  have ha : 0 < a := lt_of_lt_of_le hb hba
  refine ⟨by simp [edgeCoeff, ha.ne'], ?_⟩
  intro z hz
  have hev : evalMultiaffine (edgeCoeff a b) z =
      ((a : ℂ) + (b : ℂ) * z false) + ((b : ℂ) + (a : ℂ) * z false) * z true := by
    unfold evalMultiaffine
    let e : (Bool × Bool) ≃ (Bool → Bool) :=
      { toFun := fun p x => if x then p.2 else p.1
        invFun := fun k => (k false, k true)
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun k => by ext x; cases x <;> rfl }
    have hsum' := Fintype.sum_equiv e
      (fun p : Bool × Bool =>
        edgeCoeff a b (fun x => if x then p.2 else p.1) *
          ∏ i : Bool, if (if i then p.2 else p.1) then z i else 1)
      (fun k : Bool → Bool =>
        edgeCoeff a b k * ∏ i : Bool, if k i then z i else 1)
      (fun _ => rfl)
    rw [← hsum', Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool]
    simp only [Fintype.sum_bool, Fintype.prod_bool, Bool.false_eq_true, Bool.true_eq_false,
      ↓reduceIte, mul_one, edgeCoeff]
    ring
  rw [hev]
  set u := z false
  set v := z true
  have hu : 1 < ‖u‖ := hz false
  have hv : 1 < ‖v‖ := hz true
  have hden_ne : (b : ℂ) + (a : ℂ) * u ≠ 0 := by
    intro h0
    have hu_eq : u = -((b / a : ℝ) : ℂ) := by
      have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
      have hmul : (a : ℂ) * u = -(b : ℂ) := eq_neg_of_add_eq_zero_right h0
      push_cast
      field_simp [haC]
      linear_combination hmul
    have hu_norm : ‖u‖ ≤ 1 := by
      rw [hu_eq, norm_neg, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hb.le ha.le)]
      exact (div_le_one ha).mpr hba
    linarith
  intro hzero
  have hv_eq : ((b : ℂ) + (a : ℂ) * u) * v = -((a : ℂ) + (b : ℂ) * u) :=
    eq_neg_of_add_eq_zero_right hzero
  have hnsq_eq :
      Complex.normSq ((b : ℂ) + (a : ℂ) * u) * Complex.normSq v =
        Complex.normSq ((a : ℂ) + (b : ℂ) * u) := by
    calc Complex.normSq ((b : ℂ) + (a : ℂ) * u) * Complex.normSq v
        = Complex.normSq (((b : ℂ) + (a : ℂ) * u) * v) := (Complex.normSq_mul _ _).symm
      _ = Complex.normSq (-((a : ℂ) + (b : ℂ) * u)) := by rw [hv_eq]
      _ = Complex.normSq ((a : ℂ) + (b : ℂ) * u) := Complex.normSq_neg _
  have hdiff :
      Complex.normSq ((b : ℂ) + (a : ℂ) * u) - Complex.normSq ((a : ℂ) + (b : ℂ) * u) =
        (a ^ 2 - b ^ 2) * (Complex.normSq u - 1) := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_re, Complex.mul_im, zero_mul, sub_zero, add_zero]
    ring
  have ha2_ge : 0 ≤ a ^ 2 - b ^ 2 := sub_nonneg.mpr (sq_le_sq' (by linarith) hba)
  have hu2_pos : 0 < Complex.normSq u - 1 := sub_pos.mpr (Complex.one_lt_normSq_iff.mpr hu)
  have hv2_gt : 1 < Complex.normSq v := Complex.one_lt_normSq_iff.mpr hv
  have hden_pos : 0 < Complex.normSq ((b : ℂ) + (a : ℂ) * u) :=
    Complex.normSq_pos.mpr hden_ne
  have hle : Complex.normSq ((a : ℂ) + (b : ℂ) * u) ≤
      Complex.normSq ((b : ℂ) + (a : ℂ) * u) := by
    have hnonneg : 0 ≤ (a ^ 2 - b ^ 2) * (Complex.normSq u - 1) :=
      mul_nonneg ha2_ge hu2_pos.le
    linarith
  have hlt : Complex.normSq ((b : ℂ) + (a : ℂ) * u) <
      Complex.normSq ((b : ℂ) + (a : ℂ) * u) * Complex.normSq v := by
    nlinarith
  linarith

private lemma exists_evalMultiaffine_ne_zero_fin :
    ∀ (M : ℕ) (c : (Fin M → Bool) → ℂ),
      (∃ k, c k ≠ 0) → ∃ w : Fin M → ℂ, evalMultiaffine c w ≠ 0
  | 0, c, ⟨k, hk⟩ => ⟨Fin.elim0, by
      unfold evalMultiaffine
      rw [Fintype.sum_unique, Fin.prod_univ_zero, mul_one]
      convert hk⟩
  | M + 1, c, ⟨k, hk⟩ => by
      by_contra hnone
      push Not at hnone
      have h0 : ∀ w' : Fin M → ℂ, evalMultiaffine (fun r => c (Fin.cons false r)) w' = 0 := by
        intro w'
        have hz := hnone (Fin.cons 0 w')
        rw [evalMultiaffine_fin_succ] at hz
        simpa using hz
      have h1 : ∀ w' : Fin M → ℂ, evalMultiaffine (fun r => c (Fin.cons true r)) w' = 0 := by
        intro w'
        have hz := hnone (Fin.cons 1 w')
        rw [evalMultiaffine_fin_succ, h0 w', zero_add, mul_one] at hz
        exact hz
      have hc0 : ∀ r : Fin M → Bool, c (Fin.cons false r) = 0 := by
        intro r
        by_contra hne
        obtain ⟨w', hw'⟩ := exists_evalMultiaffine_ne_zero_fin M (fun r => c (Fin.cons false r)) ⟨r, hne⟩
        exact hw' (h0 w')
      have hc1 : ∀ r : Fin M → Bool, c (Fin.cons true r) = 0 := by
        intro r
        by_contra hne
        obtain ⟨w', hw'⟩ := exists_evalMultiaffine_ne_zero_fin M (fun r => c (Fin.cons true r)) ⟨r, hne⟩
        exact hw' (h1 w')
      have hk_eq : k = Fin.cons (k 0) (fun j => k j.succ) := by
        ext i; refine Fin.cases ?_ ?_ i <;> simp
      rw [hk_eq] at hk
      cases hkb : k 0
      · simp [hkb] at hk; exact hk (hc0 _)
      · simp [hkb] at hk; exact hk (hc1 _)

private lemma exists_evalMultiaffine_ne_zero {α : Type*} [Fintype α] [DecidableEq α]
    (c : (α → Bool) → ℂ) (hk : ∃ k, c k ≠ 0) :
    ∃ w : α → ℂ, evalMultiaffine c w ≠ 0 := by
  let e := Fintype.equivFin α
  let c' : (Fin (Fintype.card α) → Bool) → ℂ := fun k => c (k ∘ e)
  obtain ⟨k₀, hk₀⟩ := hk
  have hc'k : c' (k₀ ∘ e.symm) ≠ 0 := by simpa [c', Function.comp_def] using hk₀
  obtain ⟨w', hw'⟩ := exists_evalMultiaffine_ne_zero_fin _ c' ⟨_, hc'k⟩
  refine ⟨fun a => w' (e a), ?_⟩
  have heq : evalMultiaffine c (fun a => w' (e a)) = evalMultiaffine c' w' := by
    have h := (evalMultiaffine_equiv e.symm c w').symm
    simpa [c', Function.comp_def] using h
  rw [heq]
  exact hw'

private def multiaffineLinePoly {α : Type*} [Fintype α] [DecidableEq α]
    (c : (α → Bool) → ℂ) (x w : α → ℂ) : Polynomial ℂ :=
  ∑ k : α → Bool,
    Polynomial.C (c k) *
      ∏ i : α,
        if k i then (Polynomial.C (x i) + Polynomial.C (w i - x i) * Polynomial.X) else 1

private lemma multiaffineLinePoly_eval {α : Type*} [Fintype α] [DecidableEq α]
    (c : (α → Bool) → ℂ) (x w : α → ℂ) (t : ℂ) :
    (multiaffineLinePoly c x w).eval t =
      evalMultiaffine c (fun i => x i + t * (w i - x i)) := by
  unfold multiaffineLinePoly evalMultiaffine
  rw [Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hki : k i
  · simp [hki, mul_comm t]
  · simp [hki]

private lemma continuousAt_evalMultiaffine_line {α : Type*} [Fintype α] [DecidableEq α]
    (c : (α → Bool) → ℂ) (x w : α → ℂ) (t₀ : ℝ) :
    ContinuousAt (fun t : ℝ => evalMultiaffine c (fun i => x i + (t : ℂ) * (w i - x i))) t₀ := by
  have hcont : Continuous (fun t : ℝ => evalMultiaffine c (fun i => x i + (t : ℂ) * (w i - x i))) := by
    unfold evalMultiaffine
    refine continuous_finsetSum _ fun k _ => ?_
    refine Continuous.mul continuous_const ?_
    refine continuous_finsetProd _ fun i _ => ?_
    by_cases hki : k i
    · simp only [hki]
      exact continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    · simp only [hki]
      exact continuous_const
  exact hcont.continuousAt

/-- **Leading-Term Lemma**: Fixing the `none` variable to its `true` coefficient preserves
unit-exterior zero-freeness on `Option α`. -/
theorem isMultiaffineExteriorZeroFree_top_option {α : Type*} [Fintype α] [DecidableEq α]
    (c : (Option α → Bool) → ℂ)
    (hc : IsMultiaffineExteriorZeroFree c) :
    IsMultiaffineExteriorZeroFree (fun k : α → Bool => c (optExtend true k)) := by
  let cTop : (α → Bool) → ℂ := fun k => c (optExtend true k)
  let cBot : (α → Bool) → ℂ := fun k => c (optExtend false k)
  have htop_true : cTop (fun _ => true) ≠ 0 := by
    have hfun : optExtend true (fun _ : α => true) = (fun _ : Option α => true) := by
      ext o; cases o <;> rfl
    simpa [cTop, hfun] using hc.1
  refine ⟨htop_true, ?_⟩
  intro x hx
  by_contra hTop_zero
  have hA_ne : evalMultiaffine cBot x ≠ 0 := by
    have hval := evalMultiaffine_option c (2 : ℂ) x
    have h2 : (1 : ℝ) < ‖(2 : ℂ)‖ := by norm_num
    have hne := hc.2 (optExtend 2 x) (fun o => by cases o with | none => exact h2 | some a => exact hx a)
    rw [hval, hTop_zero, zero_mul, add_zero] at hne
    exact hne
  obtain ⟨w, hw⟩ := exists_evalMultiaffine_ne_zero cTop ⟨fun _ => true, htop_true⟩
  let φ : ℝ → ℂ := fun t => evalMultiaffine cTop (fun i => x i + (t : ℂ) * (w i - x i))
  let ψ : ℝ → ℂ := fun t => evalMultiaffine cBot (fun i => x i + (t : ℂ) * (w i - x i))
  have hφ0 : φ 0 = 0 := by simpa [φ] using hTop_zero
  have hψ0 : ψ 0 ≠ 0 := by simpa [ψ] using hA_ne
  have h_gap_norm : ‖φ 0‖ < ‖ψ 0‖ := by rw [hφ0, norm_zero]; exact norm_pos_iff.mpr hψ0
  have hcont_lt : ContinuousAt (fun t : ℝ => ‖ψ t‖ - ‖φ t‖) 0 :=
    (continuousAt_evalMultiaffine_line cBot x w 0).norm.sub
      (continuousAt_evalMultiaffine_line cTop x w 0).norm
  have hev_lt : ∀ᶠ t : ℝ in nhds 0, ‖φ t‖ < ‖ψ t‖ := by
    have hpos : 0 < ‖ψ 0‖ - ‖φ 0‖ := sub_pos.mpr h_gap_norm
    filter_upwards [hcont_lt.eventually (lt_mem_nhds hpos)] with t ht
    exact sub_pos.mp ht
  have hev_ext : ∀ i : α, ∀ᶠ t : ℝ in nhds 0, 1 < ‖x i + (t : ℂ) * (w i - x i)‖ := by
    intro i
    have hcont_i : ContinuousAt (fun t : ℝ => ‖x i + (t : ℂ) * (w i - x i)‖) 0 :=
      (continuousAt_const.add ((Complex.continuous_ofReal.continuousAt).mul continuousAt_const)).norm
    have h1 : 1 < ‖x i + ((0 : ℝ) : ℂ) * (w i - x i)‖ := by simpa using hx i
    exact hcont_i.eventually (lt_mem_nhds h1)
  have hev_all : ∀ᶠ t : ℝ in nhds 0,
      ‖φ t‖ < ‖ψ t‖ ∧ ∀ i : α, 1 < ‖x i + (t : ℂ) * (w i - x i)‖ :=
    hev_lt.and (Filter.eventually_all.mpr hev_ext)
  rw [Metric.eventually_nhds_iff] at hev_all
  obtain ⟨ε, hε, hball⟩ := hev_all
  let P : Polynomial ℂ := multiaffineLinePoly cTop x w
  have hP_ne : P ≠ 0 := by
    intro h0
    have h1 := congrArg (fun p : Polynomial ℂ => p.eval (1 : ℂ)) h0
    rw [Polynomial.eval_zero, multiaffineLinePoly_eval] at h1
    apply hw
    simpa using h1
  have hroots_fin : ({t : ℝ | P.IsRoot (t : ℂ)}).Finite :=
    (Polynomial.finite_setOfPred_isRoot hP_ne).preimage Complex.ofReal_injective.injOn
  obtain ⟨t, ht_Ioo, ht_nroot⟩ := (Set.Ioo_infinite hε).exists_notMem_finite hroots_fin
  have ht_ball : dist t 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_Ioo.1]
    exact ht_Ioo.2
  obtain ⟨hφ_lt_ψ, hx_t⟩ := hball ht_ball
  have hφt_ne : φ t ≠ 0 := by
    intro h0
    apply ht_nroot
    show P.IsRoot (t : ℂ)
    rw [Polynomial.IsRoot, multiaffineLinePoly_eval]
    exact h0
  let u : ℂ := -(ψ t) / (φ t)
  have hu_gt : 1 < ‖u‖ := by
    dsimp [u]
    rw [norm_div, norm_neg, one_lt_div (norm_pos_iff.mpr hφt_ne)]
    exact hφ_lt_ψ
  have heval_zero : evalMultiaffine c (optExtend u (fun i => x i + (t : ℂ) * (w i - x i))) = 0 := by
    rw [evalMultiaffine_option]
    change ψ t + φ t * (-(ψ t) / (φ t)) = 0
    field_simp [hφt_ne]
    ring
  have hz_ext : ∀ o : Option α,
      1 < ‖optExtend u (fun i => x i + (t : ℂ) * (w i - x i)) o‖ := by
    intro o
    cases o with
    | none => exact hu_gt
    | some i => exact hx_t i
  exact hc.2 _ hz_ext heval_zero

theorem isMultiaffineExteriorZeroFree_top_of_equiv {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : Option α ≃ β) (c : (β → Bool) → ℂ)
    (hc : IsMultiaffineExteriorZeroFree c) :
    IsMultiaffineExteriorZeroFree (fun k : α → Bool =>
      c (fun b => optExtend true k (e.symm b))) := by
  have hc' : IsMultiaffineExteriorZeroFree (fun k : Option α → Bool => c (k ∘ e.symm)) :=
    isMultiaffineExteriorZeroFree_equiv e hc
  exact isMultiaffineExteriorZeroFree_top_option _ hc'

/-- Asano contraction of the two leading `Option` slots `(none, some none)` into one `Option` slot `none`. -/
def contractOptionCoeff {α : Type*} (c : (Option (Option α) → Bool) → ℂ)
    (k : Option α → Bool) : ℂ :=
  c (optExtend (k none) (optExtend (k none) (fun a => k (some a))))

theorem isMultiaffineExteriorZeroFree_contractOption {α : Type*} [Fintype α] [DecidableEq α]
    (c : (Option (Option α) → Bool) → ℂ)
    (hc : IsMultiaffineExteriorZeroFree c) :
    IsMultiaffineExteriorZeroFree (contractOptionCoeff c) := by
  have hcTop1 : IsMultiaffineExteriorZeroFree (fun k' : Option α → Bool => c (optExtend true k')) :=
    isMultiaffineExteriorZeroFree_top_option c hc
  have hcTT : IsMultiaffineExteriorZeroFree
      (fun k : α → Bool => c (optExtend true (optExtend true k))) :=
    isMultiaffineExteriorZeroFree_top_option _ hcTop1
  refine ⟨?_, ?_⟩
  · have hfun : optExtend true (optExtend true (fun _ : α => true)) =
        (fun _ : Option (Option α) => true) := by
      ext o
      rcases o with _ | (_ | _) <;> rfl
    simpa [contractOptionCoeff, hfun] using hc.1
  · intro w hw
    let x : α → ℂ := fun a => w (some a)
    have hx : ∀ a : α, 1 < ‖x a‖ := fun a => hw (some a)
    let cFF : (α → Bool) → ℂ := fun k => c (optExtend false (optExtend false k))
    let cTF : (α → Bool) → ℂ := fun k => c (optExtend true  (optExtend false k))
    let cFT : (α → Bool) → ℂ := fun k => c (optExtend false (optExtend true  k))
    let cTT : (α → Bool) → ℂ := fun k => c (optExtend true  (optExtend true  k))
    have hD_ne : evalMultiaffine cTT x ≠ 0 := hcTT.2 x hx
    have hzero : ∀ u v : ℂ, (1 : ℝ) < ‖u‖ → (1 : ℝ) < ‖v‖ →
        evalMultiaffine cFF x + evalMultiaffine cTF x * u +
          evalMultiaffine cFT x * v + evalMultiaffine cTT x * u * v ≠ 0 := by
      intro u v hu hv
      have hne := hc.2 (optExtend u (optExtend v x)) (fun o => by
        rcases o with _ | (_ | a)
        · exact hu
        · exact hv
        · exact hx a)
      have heq : evalMultiaffine cFF x + evalMultiaffine cTF x * u +
            evalMultiaffine cFT x * v + evalMultiaffine cTT x * u * v =
          evalMultiaffine (fun k => c (optExtend false k)) (optExtend v x) +
            evalMultiaffine (fun k => c (optExtend true k)) (optExtend v x) * u := by
        rw [evalMultiaffine_option, evalMultiaffine_option]
        simp only [cFF, cTF, cFT, cTT]
        ring
      rw [evalMultiaffine_option] at hne
      rw [heq]
      exact hne
    have hcontract_eq :
        evalMultiaffine (contractOptionCoeff c) w =
          evalMultiaffine cFF x + evalMultiaffine cTT x * w none := by
      have hw_eq : w = optExtend (w none) x := by
        ext o; cases o <;> rfl
      rw [hw_eq, evalMultiaffine_option]
      rfl
    rw [hcontract_eq]
    exact asano_ruelle_exterior_nonzero (one_pos) (one_pos) hD_ne hzero (w none)
      (by simpa using hw none)

private def pairSplitEquiv {β : Type*} [DecidableEq β] (a b : β) (hab : a ≠ b) :
    Option (Option {x : β // x ≠ a ∧ x ≠ b}) ≃ β where
  toFun
    | none => a
    | some none => b
    | some (some x) => x.1
  invFun x :=
    if h1 : x = a then none
    else if h2 : x = b then some none
    else some (some ⟨x, h1, h2⟩)
  left_inv
    | none => by simp
    | some none => by simp [hab.symm]
    | some (some ⟨x, hx1, hx2⟩) => by simp [hx1, hx2]
  right_inv x := by
    by_cases h1 : x = a
    · simp [h1]
    · by_cases h2 : x = b
      · subst h2; simp [hab.symm]
      · simp [h1, h2]

private def pairMergedEquiv {β : Type*} [DecidableEq β] (a b : β) (hab : a ≠ b) :
    Option {x : β // x ≠ a ∧ x ≠ b} ≃ {x : β // x ≠ b} where
  toFun
    | none => ⟨a, hab⟩
    | some x => ⟨x.1, x.2.2⟩
  invFun x :=
    if h1 : x.1 = a then none else some ⟨x.1, h1, x.2⟩
  left_inv
    | none => by simp
    | some ⟨x, hx1, hx2⟩ => by simp [hx1]
  right_inv x := by
    by_cases h1 : x.1 = a
    · ext; simp [h1]
    · simp [h1]

/-- General Asano contraction merging distinct variables `a ≠ b` in `β` into `⟨a, hab⟩ : {x : β // x ≠ b}`. -/
theorem isMultiaffineExteriorZeroFree_contractPair {β : Type*} [Fintype β] [DecidableEq β]
    (a b : β) (hab : a ≠ b) (c : (β → Bool) → ℂ)
    (hc : IsMultiaffineExteriorZeroFree c) :
    IsMultiaffineExteriorZeroFree
      (fun k : {x : β // x ≠ b} → Bool =>
        c (fun x : β => if hx : x = b then k ⟨a, hab⟩ else k ⟨x, hx⟩)) := by
  let e1 := pairSplitEquiv a b hab
  let e2 := pairMergedEquiv a b hab
  have hc1 : IsMultiaffineExteriorZeroFree (fun k : Option (Option _) → Bool => c (k ∘ e1.symm)) :=
    isMultiaffineExteriorZeroFree_equiv e1 hc
  have hc2 := isMultiaffineExteriorZeroFree_contractOption _ hc1
  have hc3 := isMultiaffineExteriorZeroFree_equiv e2.symm hc2
  have hfun :
      (fun k : {x : β // x ≠ b} → Bool =>
        contractOptionCoeff (fun k' => c (k' ∘ e1.symm)) (k ∘ e2)) =
      (fun k : {x : β // x ≠ b} → Bool =>
        c (fun x : β => if hx : x = b then k ⟨a, hab⟩ else k ⟨x, hx⟩)) := by
    funext k
    simp only [contractOptionCoeff]
    congr 1
    funext x
    by_cases h1 : x = a
    · subst h1
      simp [e1, e2, pairSplitEquiv, pairMergedEquiv, hab]
    · by_cases h2 : x = b
      · subst h2
        simp [e1, e2, pairSplitEquiv, pairMergedEquiv, h1]
      · simp [e1, e2, pairSplitEquiv, pairMergedEquiv, h1, h2]
  exact hfun ▸ hc3

private def sumUnitEquivBoolDropFalse (α : Type*) :
    {x : α ⊕ Bool // x ≠ Sum.inr false} ≃ α ⊕ Unit where
  toFun x := match hx : x.1 with
    | Sum.inl a => Sum.inl a
    | Sum.inr true => Sum.inr ()
    | Sum.inr false => False.elim (x.2 hx)
  invFun
    | Sum.inl a => ⟨Sum.inl a, by simp⟩
    | Sum.inr () => ⟨Sum.inr true, by simp⟩
  left_inv x := by
    rcases x with ⟨a | (_ | _), hx⟩
    · rfl
    · exact False.elim (hx rfl)
    · rfl
  right_inv y := by
    rcases y with a | ⟨⟩ <;> rfl

private def alphaEquivDropUnit (α : Type*) :
    {x : α ⊕ Unit // x ≠ Sum.inr ()} ≃ α where
  toFun x := match hx : x.1 with
    | Sum.inl a => a
    | Sum.inr () => False.elim (x.2 hx)
  invFun a := ⟨Sum.inl a, by simp⟩
  left_inv x := by
    rcases x with ⟨a | ⟨⟩, hx⟩
    · rfl
    · exact False.elim (hx rfl)
  right_inv a := rfl

/-- Multiplying a multiaffine exterior-zero-free polynomial by a ferromagnetic bond factor
`a` (if `k i = k j`) vs `b` (if `k i ≠ k j`) preserves unit-exterior zero-freeness. -/
theorem isMultiaffineExteriorZeroFree_bondMul {α : Type*} [Fintype α] [DecidableEq α]
    (i j : α) {a b : ℝ} (hb : 0 < b) (hba : b ≤ a)
    {c : (α → Bool) → ℂ} (hc : IsMultiaffineExteriorZeroFree c) :
    IsMultiaffineExteriorZeroFree
      (fun k : α → Bool => c k * (if k i = k j then (a : ℂ) else (b : ℂ))) := by
  have hQ : IsMultiaffineExteriorZeroFree (fun k : α ⊕ Bool → Bool =>
      c (fun x => k (Sum.inl x)) * edgeCoeff a b (fun u => k (Sum.inr u))) :=
    isMultiaffineExteriorZeroFree_prod hc (isMultiaffineExteriorZeroFree_edge hb hba)
  have h1 := isMultiaffineExteriorZeroFree_contractPair
    (Sum.inl i) (Sum.inr false) (by simp) _ hQ
  have h1' := isMultiaffineExteriorZeroFree_equiv (sumUnitEquivBoolDropFalse α).symm h1
  have h2 := isMultiaffineExteriorZeroFree_contractPair
    (Sum.inl j) (Sum.inr ()) (by simp) _ h1'
  have h2' := isMultiaffineExteriorZeroFree_equiv (alphaEquivDropUnit α).symm h2
  convert h2' using 1
  funext k
  simp [edgeCoeff, sumUnitEquivBoolDropFalse, alphaEquivDropUnit]

/-- Ferromagnetic edge-weight product over any subset `s` of off-diagonal pairs `(i, j)`. -/
def ferroBondWeight {α : Type*} [DecidableEq α]
    (s : Finset (α × α)) (J : α × α → ℝ) (k : α → Bool) : ℂ :=
  ∏ p ∈ s, ((Real.exp (J p * (if k p.1 = k p.2 then (1 : ℝ) else -1)) : ℝ) : ℂ)

theorem isMultiaffineExteriorZeroFree_ferroSet {α : Type*} [Fintype α] [DecidableEq α]
    (s : Finset (α × α)) (hs : ∀ p ∈ s, p.1 ≠ p.2)
    (J : α × α → ℝ) (hJ : ∀ p ∈ s, 0 ≤ J p) :
    IsMultiaffineExteriorZeroFree (ferroBondWeight s J) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      have hfun : ferroBondWeight (∅ : Finset (α × α)) J = fun _ => (1 : ℂ) := by
        funext k; simp [ferroBondWeight]
      rw [hfun]
      exact isMultiaffineExteriorZeroFree_ones α
  | @insert p s hps ih =>
      have hs' : ∀ q ∈ s, q.1 ≠ q.2 := fun q hq => hs q (Finset.mem_insert_of_mem hq)
      have hJ_p : 0 ≤ J p := hJ p (Finset.mem_insert_self p s)
      have hJ' : ∀ q ∈ s, 0 ≤ J q := fun q hq => hJ q (Finset.mem_insert_of_mem hq)
      have ih_s := ih hs' hJ'
      have hbm := isMultiaffineExteriorZeroFree_bondMul p.1 p.2
        (Real.exp_pos (-J p)) (Real.exp_le_exp.mpr (by linarith)) ih_s
      convert hbm using 1
      funext k
      rw [ferroBondWeight, Finset.prod_insert hps, ← ferroBondWeight, mul_comm]
      congr 1
      by_cases hkeq : k p.1 = k p.2 <;> simp [hkeq]

/-! ## Hopfield quadratic factorization and Lee--Yang polydisc proof -/

private lemma centeredBit_mul (a b : Bool) :
    centeredBit a * centeredBit b = if a = b then (1 / 4 : ℝ) else -(1 / 4 : ℝ) := by
  cases a <;> cases b <;> simp [centeredBit] <;> norm_num

private lemma symm_sum_split {N : ℕ} (f : Fin N → Fin N → ℝ)
    (hf : ∀ i j, f i j = f j i) :
    (∑ i : Fin N, ∑ j : Fin N, f i j) =
      (∑ i : Fin N, f i i) +
        ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N => p.1 < p.2), 2 * f p.1 p.2 := by
  rw [← Fintype.sum_prod_type']
  have hsplit : ∀ p : Fin N × Fin N,
      f p.1 p.2 =
        (if p.1 = p.2 then f p.1 p.2 else 0) +
        (if p.1 < p.2 then f p.1 p.2 else 0) +
        (if p.2 < p.1 then f p.1 p.2 else 0) := by
    intro ⟨i, j⟩
    rcases lt_trichotomy i j with hij | rfl | hij
    · simp [hij, hij.ne, hij.not_gt]
    · simp
    · simp [hij, hij.ne.symm, hij.not_gt]
  rw [show (∑ p : Fin N × Fin N, f p.1 p.2) =
      ∑ p : Fin N × Fin N,
        ((if p.1 = p.2 then f p.1 p.2 else 0) +
         (if p.1 < p.2 then f p.1 p.2 else 0) +
         (if p.2 < p.1 then f p.1 p.2 else 0)) from Finset.sum_congr rfl fun p _ => hsplit p]
  simp only [Finset.sum_add_distrib]
  have hdiag : (∑ p : Fin N × Fin N, if p.1 = p.2 then f p.1 p.2 else 0) = ∑ i : Fin N, f i i := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  have hgt_eq :
      (∑ p : Fin N × Fin N, if p.2 < p.1 then f p.1 p.2 else 0) =
        ∑ p : Fin N × Fin N, if p.1 < p.2 then f p.1 p.2 else 0 := by
    refine Fintype.sum_equiv (Equiv.prodComm (Fin N) (Fin N))
      (fun p : Fin N × Fin N => if p.2 < p.1 then f p.1 p.2 else 0)
      (fun p : Fin N × Fin N => if p.1 < p.2 then f p.1 p.2 else 0) ?_
    rintro ⟨i, j⟩
    dsimp [Equiv.prodComm]
    rw [hf i j]
    rfl
  rw [hdiag, hgt_eq, add_assoc, ← two_mul, Finset.mul_sum]
  rw [Finset.sum_filter]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs <;> ring

theorem hopfieldInteractionWeight_factorization {N : ℕ}
    (D : FinitePrimeChainData N) (lam : ℝ) (k : SpinConfig N) :
    ((hopfieldInteractionWeight D lam k : ℝ) : ℂ) =
      ((Real.exp ((lam / 4) * ∑ i : Fin N, D.ell i ^ 2) : ℝ) : ℂ) *
        ferroBondWeight
          (Finset.univ.filter (fun p : Fin N × Fin N => p.1 < p.2))
          (fun p => (lam / 2) * D.ell p.1 * D.ell p.2) k := by
  let S_lt := Finset.univ.filter (fun p : Fin N × Fin N => p.1 < p.2)
  let f : Fin N → Fin N → ℝ := fun i j =>
    D.ell i * D.ell j * (if k i = k j then (1 / 4 : ℝ) else -(1 / 4 : ℝ))
  have hf_symm : ∀ i j, f i j = f j i := by
    intro i j
    simp only [f, eq_comm]
    ring
  have hmag : centeredLogMagnetization D k ^ 2 =
      ((1 / 4 : ℝ) * ∑ i : Fin N, D.ell i ^ 2) +
        ∑ p ∈ S_lt, ((1 / 2 : ℝ) * D.ell p.1 * D.ell p.2) *
          (if k p.1 = k p.2 then (1 : ℝ) else -1) := by
    rw [centeredLogMagnetization, sq, Finset.sum_mul_sum]
    have hrew : (∑ i : Fin N, ∑ j : Fin N, (D.ell i * centeredBit (k i)) * (D.ell j * centeredBit (k j))) =
        ∑ i : Fin N, ∑ j : Fin N, f i j := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      dsimp [f]
      rw [← centeredBit_mul]
      ring
    rw [hrew, symm_sum_split f hf_symm]
    congr 1
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [f]
      ring
    · refine Finset.sum_congr rfl fun p _ => ?_
      dsimp [f]
      split_ifs <;> ring
  have hexp_real : hopfieldInteractionWeight D lam k =
      Real.exp ((lam / 4) * ∑ i : Fin N, D.ell i ^ 2) *
        ∏ p ∈ S_lt, Real.exp (((lam / 2) * D.ell p.1 * D.ell p.2) *
          (if k p.1 = k p.2 then (1 : ℝ) else -1)) := by
    rw [hopfieldInteractionWeight, hmag, mul_add, Real.exp_add]
    congr 1
    · congr 1
      ring
    · rw [Finset.mul_sum, Real.exp_sum]
      refine Finset.prod_congr rfl fun p _ => ?_
      congr 1
      ring
  rw [hexp_real]
  simp [ferroBondWeight, S_lt, Complex.ofReal_mul, Complex.ofReal_prod]

theorem isMultiaffineExteriorZeroFree_multiPartition {N : ℕ}
    (D : FinitePrimeChainData N) {lam : ℝ} (hLam : 0 < lam) :
    IsMultiaffineExteriorZeroFree (fun k : SpinConfig N => ((hopfieldInteractionWeight D lam k : ℝ) : ℂ)) := by
  let S_lt := Finset.univ.filter (fun p : Fin N × Fin N => p.1 < p.2)
  have hS : ∀ p ∈ S_lt, p.1 ≠ p.2 := fun p hp => (Finset.mem_filter.mp hp).2.ne
  have hJ : ∀ p ∈ S_lt, 0 ≤ (lam / 2) * D.ell p.1 * D.ell p.2 := by
    intro p _
    exact mul_nonneg (mul_nonneg (by linarith) (D.ell_pos p.1).le) (D.ell_pos p.2).le
  have hferro := isMultiaffineExteriorZeroFree_ferroSet S_lt hS _ hJ
  have hpref_ne : ((Real.exp ((lam / 4) * ∑ i : Fin N, D.ell i ^ 2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have hsmul := isMultiaffineExteriorZeroFree_smul hpref_ne hferro
  convert hsmul using 1
  funext k
  exact hopfieldInteractionWeight_factorization D lam k

private lemma normSq_lt_one_iff {z : ℂ} : Complex.normSq z < 1 ↔ ‖z‖ < 1 := by
  rw [← not_le, Complex.one_le_normSq_iff, not_le]

private lemma evalMultiaffine_flip_ne_zero_of_lt_one_aux :
    ∀ (n : ℕ) {α : Type} [Fintype α] [DecidableEq α]
      (c : (α → Bool) → ℂ),
      IsMultiaffineExteriorZeroFree c →
      ∀ (y : α → ℂ),
        (Finset.univ.filter (fun i => y i = 0)).card = n →
        (∀ i : α, ‖y i‖ < 1) →
        evalMultiaffine (fun k => c (fun i => !k i)) y ≠ 0
  | 0, α, _, _, c, hc, y, hcard, hy_norm => by
      have hnz : ∀ i : α, y i ≠ 0 := by
        intro i hi
        have hmem : i ∈ Finset.univ.filter (fun j => y j = 0) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
        have hpos : 0 < (Finset.univ.filter (fun j => y j = 0)).card := Finset.card_pos.mpr ⟨i, hmem⟩
        omega
      let z : α → ℂ := fun i => (y i)⁻¹
      have hz_ext : ∀ i : α, 1 < ‖z i‖ := by
        intro i
        rw [norm_inv]
        exact (one_lt_inv₀ (norm_pos_iff.mpr (hnz i))).mpr (hy_norm i)
      have hprod_ne : (∏ i : α, y i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hnz i
      have hflip_eq :
          evalMultiaffine (fun k => c (fun i => !k i)) y =
            (∏ i : α, y i) * evalMultiaffine c z := by
        unfold evalMultiaffine
        let flipEquiv : (α → Bool) ≃ (α → Bool) :=
          { toFun := fun k i => !k i
            invFun := fun k i => !k i
            left_inv := fun k => by ext i; simp
            right_inv := fun k => by ext i; simp }
        have hsum := Fintype.sum_equiv flipEquiv
          (fun k : α → Bool =>
            c (fun i => !k i) * ∏ i : α, if k i then y i else 1)
          (fun k' : α → Bool =>
            c k' * ∏ i : α, if !k' i then y i else 1)
          (fun k => by
            dsimp [flipEquiv]
            congr 1
            refine Finset.prod_congr rfl fun i _ => ?_
            simp [Bool.not_not])
        rw [hsum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k' _ => ?_
        have hterm : (∏ i : α, y i) * (∏ i : α, if k' i then z i else 1) =
            ∏ i : α, if !k' i then y i else 1 := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          cases hki : k' i
          · simp
          · simp [z, hnz i]
        calc c k' * ∏ i : α, (if !k' i then y i else 1)
            = c k' * ((∏ i : α, y i) * ∏ i : α, if k' i then z i else 1) := by rw [hterm]
          _ = (∏ i : α, y i) * (c k' * ∏ i : α, if k' i then z i else 1) := by ring
      rw [hflip_eq]
      exact mul_ne_zero hprod_ne (hc.2 z hz_ext)
  | n + 1, α, _, _, c, hc, y, hcard, hy_norm => by
      have hpos : 0 < (Finset.univ.filter (fun i => y i = 0)).card := by omega
      obtain ⟨i₀, hi₀_mem⟩ := Finset.card_pos.mp hpos
      have hi₀ : y i₀ = 0 := (Finset.mem_filter.mp hi₀_mem).2
      let e := Equiv.optionSubtypeNe i₀
      let cOpt : (Option {i : α // i ≠ i₀} → Bool) → ℂ := fun k => c (k ∘ e.symm)
      have hcOpt : IsMultiaffineExteriorZeroFree cOpt := isMultiaffineExteriorZeroFree_equiv e hc
      have hcTop : IsMultiaffineExteriorZeroFree (fun k => cOpt (optExtend true k)) :=
        isMultiaffineExteriorZeroFree_top_option cOpt hcOpt
      let y' : {i : α // i ≠ i₀} → ℂ := fun j => y j.1
      have hcard' : (Finset.univ.filter (fun j : {i : α // i ≠ i₀} => y' j = 0)).card = n := by
        let f : {i : α // i ≠ i₀} ↪ α := Function.Embedding.subtype _
        have himg : (Finset.univ.filter (fun j : {i : α // i ≠ i₀} => y' j = 0)).map f =
            (Finset.univ.filter (fun i => y i = 0)).erase i₀ := by
          ext x
          simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_erase, f, Function.Embedding.coe_subtype, y']
          constructor
          · rintro ⟨⟨x, hx⟩, hxy, rfl⟩
            exact ⟨hx, hxy⟩
          · rintro ⟨hx, hxy⟩
            exact ⟨⟨x, hx⟩, hxy, rfl⟩
        have hlen := congrArg Finset.card himg
        rw [Finset.card_map, Finset.card_erase_of_mem hi₀_mem, hcard] at hlen
        omega
      have hev_eq :
          evalMultiaffine (fun k => c (fun i => !k i)) y =
            evalMultiaffine (fun k => cOpt (optExtend true (fun j => !k j))) y' := by
        have hy_opt : y ∘ e = optExtend 0 y' := by
          ext o
          cases o with
          | none => simp [e, hi₀]
          | some j => simp [e, y']
        have h1 : evalMultiaffine (fun k => c (fun i => !k i)) y =
            evalMultiaffine (fun k : Option {i : α // i ≠ i₀} → Bool =>
              cOpt (fun o => !k o)) (optExtend 0 y') := by
          have he := evalMultiaffine_equiv e (fun k => c (fun i => !k i)) (y ∘ e)
          have hcomp : (y ∘ e) ∘ e.symm = y := by ext x; simp
          rw [hcomp] at he
          rw [← he, hy_opt]
          rfl
        rw [h1, evalMultiaffine_option]
        simp only [mul_zero, add_zero]
        have htop_eq : (fun k : {i : α // i ≠ i₀} → Bool =>
            cOpt (fun o => !optExtend false k o)) =
            (fun k : {i : α // i ≠ i₀} → Bool =>
              cOpt (optExtend true (fun j => !k j))) := by
          funext k
          congr 1
          funext o
          cases o <;> rfl
        rw [htop_eq]
      rw [hev_eq]
      exact evalMultiaffine_flip_ne_zero_of_lt_one_aux n _ hcTop y' hcard' (fun j => hy_norm j.1)

private lemma hopfieldInteractionWeight_flip {N : ℕ}
    (D : FinitePrimeChainData N) (lam : ℝ) (k : SpinConfig N) :
    hopfieldInteractionWeight D lam (fun i => !k i) = hopfieldInteractionWeight D lam k := by
  have hmag : centeredLogMagnetization D (fun i => !k i) = -centeredLogMagnetization D k := by
    rw [centeredLogMagnetization, centeredLogMagnetization, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases hki : k i <;> simp [centeredBit]
  simp [hopfieldInteractionWeight, hmag]

end MultivariateAsanoRuelle

variable {N : ℕ}

/-- Unconditional exterior Lee--Yang zero-freeness of `multiPartition` for `0 < lam`. -/
theorem multiPartition_exterior_ne_zero
    (D : FinitePrimeChainData N) {lam : ℝ} (hLam : 0 < lam)
    (y : Fin N → ℂ) (hy : ∀ i : Fin N, PrimeHurwitzLimit.OutsideUnitDisk (y i)) :
    multiPartition D lam y ≠ 0 := by
  have hc := isMultiaffineExteriorZeroFree_multiPartition D hLam
  have hne := hc.2 y (fun i => Complex.one_lt_normSq_iff.mp (hy i))
  simpa [multiPartition, evalMultiaffine] using hne

/-- Unconditional interior Lee--Yang zero-freeness of `multiPartition` for `0 < lam`. -/
theorem multiPartition_interior_ne_zero
    (D : FinitePrimeChainData N) {lam : ℝ} (hLam : 0 < lam)
    (y : Fin N → ℂ) (hy : ∀ i : Fin N, PrimeHurwitzLimit.InUnitDisk (y i)) :
    multiPartition D lam y ≠ 0 := by
  let c : (Fin N → Bool) → ℂ := fun k => ((hopfieldInteractionWeight D lam k : ℝ) : ℂ)
  have hc := isMultiaffineExteriorZeroFree_multiPartition D hLam
  have hflip : ∀ k, c (fun i => !k i) = c k := by
    intro k
    simp [c, hopfieldInteractionWeight_flip]
  have hne := evalMultiaffine_flip_ne_zero_of_lt_one_aux _ c hc y rfl
    (fun i => normSq_lt_one_iff.mp (hy i))
  have heq : evalMultiaffine (fun k => c (fun i => !k i)) y = multiPartition D lam y := by
    unfold multiPartition evalMultiaffine
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp
    rw [hflip k]
  rw [heq] at hne
  exact hne

/-- Unconditional witness discharging `PrimePartitionPolynomials.LeeYangPolydiscWitness`. -/
theorem leeYangPolydiscWitness_proved : LeeYangPolydiscWitness :=
  ⟨fun D _ hLam y hy => multiPartition_interior_ne_zero D hLam y hy,
   fun D _ hLam y hy => multiPartition_exterior_ne_zero D hLam y hy⟩

/--
Exact Lean-native statement of the multivariate Lee--Yang socket,
now proved unconditionally by `leeYangPolydiscSourceClaim_proved`.
-/
def LeeYangPolydiscSourceClaim (N : ℕ) : Prop :=
  ∀ (D : FinitePrimeChainData N) (lam : ℝ),
    0 < lam →
      (∀ y : Fin N → ℂ,
        (∀ i : Fin N, PrimeHurwitzLimit.InUnitDisk (y i)) →
          multiPartition D lam y ≠ 0) ∧
      (∀ y : Fin N → ℂ,
        (∀ i : Fin N, PrimeHurwitzLimit.OutsideUnitDisk (y i)) →
          multiPartition D lam y ≠ 0)

/--
The high-temperature Lee--Yang classification statement,
proved unconditionally by `highTemperatureLeeYangSourceClaim_proved`.
-/
def HighTemperatureLeeYangSourceClaim (N : ℕ) : Prop :=
  ∀ (D : FinitePrimeChainData N) (lam : ℝ), 0 < lam →
    (∀ y : Fin N → ℂ,
      (∀ i : Fin N, PrimeHurwitzLimit.InUnitDisk (y i)) →
        multiPartition D lam y ≠ 0) ∧
    (∀ y : Fin N → ℂ,
      (∀ i : Fin N, PrimeHurwitzLimit.OutsideUnitDisk (y i)) →
        multiPartition D lam y ≠ 0)

/-- Unconditional proof of `LeeYangPolydiscSourceClaim N`. -/
theorem leeYangPolydiscSourceClaim_proved (N : ℕ) :
    LeeYangPolydiscSourceClaim N := by
  intro D lam hLam
  exact ⟨multiPartition_interior_ne_zero D hLam, multiPartition_exterior_ne_zero D hLam⟩

/-- Unconditional proof of `HighTemperatureLeeYangSourceClaim N`. -/
theorem highTemperatureLeeYangSourceClaim_proved (N : ℕ) :
    HighTemperatureLeeYangSourceClaim N :=
  leeYangPolydiscSourceClaim_proved N

/--
The exact finite Lee--Yang source claim is discharged by the packet witness.

This theorem bridges from a `LeeYangPolydiscWitness` payload to
`HighTemperatureLeeYangSourceClaim N`; both are also proved unconditionally by
`leeYangPolydiscWitness_proved` and `highTemperatureLeeYangSourceClaim_proved`.
-/
@[bridge_target_tag]
theorem highTemperatureLeeYangSourceClaim
    {N : ℕ}
    (LY : LeeYangPolydiscWitness) :
    HighTemperatureLeeYangSourceClaim N := by
  intro D lam hLam
  exact ⟨LY.1 D lam hLam, LY.2 D lam hLam⟩

/--
The source claim and the standard Lee--Yang witness carry the same finite
zero-freeness content.
-/
@[bridge_target_tag]
theorem leeYangPolydiscWitness_iff_sourceClaim :
    (∀ N : ℕ, HighTemperatureLeeYangSourceClaim N) ↔ LeeYangPolydiscWitness := by
  constructor
  · intro H
    exact ⟨
      (by
        intro N D lam hLam y hy
        exact (H N D lam hLam).1 y hy),
      (by
        intro N D lam hLam y hy
        exact (H N D lam hLam).2 y hy)⟩
  · intro H N D lam hLam
    exact ⟨H.1 D lam hLam, H.2 D lam hLam⟩

/-- **Uniform Prime-Gas Lee--Yang Circle Theorem**:
for `0 < lam`, every uniform zero of `multiPartition D lam (fun _ => z)` lies strictly
on the Lee--Yang unit circle (`Complex.normSq z = 1`). -/
theorem multiPartition_uniform_zero_onLeeYangCircle
    (D : FinitePrimeChainData N) {lam : ℝ} (hLam : 0 < lam)
    (z : ℂ) (hz : multiPartition D lam (fun _ => z) = 0) :
    InfoGeometry.Canonical.CayleyCriticalLineCircleBridge.OnLeeYangCircle z :=
  InfoGeometry.Canonical.CayleyCriticalLineCircleBridge.cayley_circle_localization_of_unitDisk_zeroFree
    (fun w => multiPartition D lam (fun _ => w))
    (fun w hw => multiPartition_interior_ne_zero D hLam (fun _ => w) (fun _ => hw))
    (fun w hw => multiPartition_exterior_ne_zero D hLam (fun _ => w) (fun _ => hw))
    hz

/-- **Uniform Prime-Gas Critical-Line Pullback Theorem**:
for `0 < lam`, every uniform zero of `multiPartition D lam (fun _ => z)` away from `z = -1`
pulls back under `cayleyToTemperature` to `OnCriticalLine`. -/
theorem multiPartition_uniform_zero_cayleyToTemperature_onCriticalLine
    (D : FinitePrimeChainData N) {lam : ℝ} (hLam : 0 < lam)
    (z : ℂ) (hz : multiPartition D lam (fun _ => z) = 0) (hne : 1 + z ≠ 0) :
    InfoGeometry.Canonical.CayleyCriticalLineCircleBridge.OnCriticalLine
      (InfoGeometry.Canonical.CayleyCriticalLineCircleBridge.cayleyToTemperature z) :=
  InfoGeometry.Canonical.CayleyCriticalLineCircleBridge.cayley_criticalLine_of_unitDisk_zeroFree
    (fun w => multiPartition D lam (fun _ => w))
    (fun w hw => multiPartition_interior_ne_zero D hLam (fun _ => w) (fun _ => hw))
    (fun w hw => multiPartition_exterior_ne_zero D hLam (fun _ => w) (fun _ => hw))
    hz hne

end InfoGeometry.Canonical.LeeYangStabilityPacket