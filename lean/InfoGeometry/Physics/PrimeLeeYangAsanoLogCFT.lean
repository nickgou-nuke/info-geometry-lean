/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

noncomputable section

namespace PrimeLeeYangAsanoLogCFT

section PrimeIsingNormalization

def spinVal (b : Bool) : ℝ :=
  if b then -1 else 1

@[simp]
theorem spinVal_sq (b : Bool) : spinVal b ^ 2 = 1 := by
  cases b <;> simp [spinVal]

@[simp]
theorem spinVal_not (b : Bool) : spinVal (!b) = -spinVal b := by
  cases b <;> simp [spinVal]

def hopfieldDiagHam {N : ℕ} (J : ℝ) (w : Fin N → ℝ) (σ : Fin N → Bool) : ℝ :=
  -(J / 2) * (∑ i : Fin N, w i * spinVal (σ i)) ^ 2

def hopfieldOffDiagHam {N : ℕ} (J : ℝ) (w : Fin N → ℝ) (σ : Fin N → Bool) : ℝ :=
  -(J / 2) * ∑ i : Fin N, ∑ j : Fin N,
    if i = j then 0 else w i * w j * spinVal (σ i) * spinVal (σ j)

theorem hopfield_diag_offDiag_identity {N : ℕ} (J : ℝ) (w : Fin N → ℝ) (σ : Fin N → Bool) :
    hopfieldDiagHam J w σ =
      hopfieldOffDiagHam J w σ - (J / 2) * ∑ i : Fin N, w i ^ 2 := by
  have hsq : (∑ i : Fin N, w i * spinVal (σ i)) ^ 2 =
      (∑ i : Fin N, w i ^ 2) +
        ∑ i : Fin N, ∑ j : Fin N,
          if i = j then 0 else w i * w j * spinVal (σ i) * spinVal (σ j) := by
    rw [sq, Fintype.sum_mul_sum]
    have hsplit : ∀ i : Fin N,
        (∑ j : Fin N, (w i * spinVal (σ i)) * (w j * spinVal (σ j))) =
          w i ^ 2 +
            ∑ j : Fin N, if i = j then 0 else w i * w j * spinVal (σ i) * spinVal (σ j) := by
      intro i
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hdiag : (w i * spinVal (σ i)) * (w i * spinVal (σ i)) = w i ^ 2 := by
        calc (w i * spinVal (σ i)) * (w i * spinVal (σ i))
            = w i ^ 2 * spinVal (σ i) ^ 2 := by ring
          _ = w i ^ 2 := by rw [spinVal_sq, mul_one]
      have hoff : (∑ j ∈ Finset.univ.erase i, (w i * spinVal (σ i)) * (w j * spinVal (σ j))) =
          ∑ j : Fin N, if i = j then 0 else w i * w j * spinVal (σ i) * spinVal (σ j) := by
        symm
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        simp only [↓reduceIte, zero_add]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
        simp [hij]
        ring
      rw [hdiag, hoff]
    simp_rw [hsplit, Finset.sum_add_distrib]
  unfold hopfieldDiagHam hopfieldOffDiagHam
  rw [hsq]
  ring

def partitionFnDiag {N : ℕ} (J : ℝ) (w : Fin N → ℝ) (z : Fin N → ℂ) : ℂ :=
  ∑ σ : Fin N → Bool,
    ((Real.exp (-hopfieldDiagHam J w σ) : ℝ) : ℂ) *
      ∏ i : Fin N, if σ i then z i else 1

def partitionFnOffDiag {N : ℕ} (J : ℝ) (w : Fin N → ℝ) (z : Fin N → ℂ) : ℂ :=
  ∑ σ : Fin N → Bool,
    ((Real.exp (-hopfieldOffDiagHam J w σ) : ℝ) : ℂ) *
      ∏ i : Fin N, if σ i then z i else 1

theorem partitionFn_diag_offDiag_normalization {N : ℕ} (J : ℝ) (w : Fin N → ℝ) (z : Fin N → ℂ) :
    partitionFnDiag J w z =
      ((Real.exp ((J / 2) * ∑ i : Fin N, w i ^ 2) : ℝ) : ℂ) * partitionFnOffDiag J w z := by
  unfold partitionFnDiag partitionFnOffDiag
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [hopfield_diag_offDiag_identity J w σ]
  have hexp : Real.exp (-(hopfieldOffDiagHam J w σ - (J / 2) * ∑ i : Fin N, w i ^ 2)) =
      Real.exp ((J / 2) * ∑ i : Fin N, w i ^ 2) * Real.exp (-hopfieldOffDiagHam J w σ) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp, Complex.ofReal_mul, mul_assoc]

theorem hopfieldOffDiag_pairs_eq {N : ℕ} (J : ℝ) (w : Fin N → ℝ) (σ : Fin N → Bool) :
    -hopfieldOffDiagHam J w σ =
      ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, J * w i * w j * (spinVal (σ i) * spinVal (σ j)) := by
  unfold hopfieldOffDiagHam
  have hsymm :
      (∑ i : Fin N, ∑ j : Fin N,
          if i = j then 0 else w i * w j * spinVal (σ i) * spinVal (σ j)) =
        2 * ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, w i * w j * (spinVal (σ i) * spinVal (σ j)) := by
    have hsplit : ∀ i : Fin N,
        (∑ j : Fin N, if i = j then 0 else w i * w j * spinVal (σ i) * spinVal (σ j)) =
          (∑ j ∈ Finset.Iio i, w i * w j * (spinVal (σ i) * spinVal (σ j))) +
            (∑ j ∈ Finset.Ioi i, w i * w j * (spinVal (σ i) * spinVal (σ j))) := by
      intro i
      have hunion : Finset.Iio i ∪ Finset.Ioi i = Finset.univ.erase i := by
        ext j
        simp only [Finset.mem_union, Finset.mem_Iio, Finset.mem_Ioi, Finset.mem_erase,
          Finset.mem_univ, and_true]
        constructor
        · rintro (h | h); exact ne_of_lt h; exact ne_of_gt h
        · intro h; exact lt_or_gt_of_ne h
      have hdisj : Disjoint (Finset.Iio i) (Finset.Ioi i) := by
        rw [Finset.disjoint_left]
        intro j h1 h2
        simp only [Finset.mem_Iio] at h1
        simp only [Finset.mem_Ioi] at h2
        exact lt_asymm h1 h2
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp only [↓reduceIte, zero_add, ← hunion, Finset.sum_union hdisj]
      congr 1
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hij : i ≠ j := ne_of_gt (Finset.mem_Iio.mp hj)
        simp [hij]; ring
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hij : i ≠ j := ne_of_lt (Finset.mem_Ioi.mp hj)
        simp [hij]; ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hflip :
        (∑ i : Fin N, ∑ j ∈ Finset.Iio i, w i * w j * (spinVal (σ i) * spinVal (σ j))) =
          ∑ j : Fin N, ∑ i ∈ Finset.Ioi j, w j * w i * (spinVal (σ j) * spinVal (σ i)) := by
      calc (∑ i : Fin N, ∑ j ∈ Finset.Iio i, w i * w j * (spinVal (σ i) * spinVal (σ j)))
          = ∑ i : Fin N, ∑ j : Fin N, if j < i then w i * w j * (spinVal (σ i) * spinVal (σ j)) else 0 := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [show Finset.Iio i = Finset.univ.filter (fun j => j < i) by ext j; simp [Finset.mem_Iio],
                Finset.sum_filter]
        _ = ∑ j : Fin N, ∑ i : Fin N, if j < i then w i * w j * (spinVal (σ i) * spinVal (σ j)) else 0 :=
              Finset.sum_comm
        _ = ∑ j : Fin N, ∑ i ∈ Finset.Ioi j, w j * w i * (spinVal (σ j) * spinVal (σ i)) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [show (Finset.Ioi j : Finset (Fin N)) = Finset.univ.filter (fun i => j < i) by ext i; simp [Finset.mem_Ioi],
                Finset.sum_filter]
              exact Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
    rw [hflip, two_mul]
  rw [show -(-(J / 2) * ∑ i : Fin N, ∑ j : Fin N, if i = j then 0 else w i * w j * spinVal (σ i) * spinVal (σ j)) =
      (J / 2) * ∑ i : Fin N, ∑ j : Fin N, if i = j then 0 else w i * w j * spinVal (σ i) * spinVal (σ j) by ring,
    hsymm, ← mul_assoc, show (J / 2) * 2 = J by ring, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

end PrimeIsingNormalization

section AsanoContractionAndMultivariateLeeYang

def evalMA {ι : Type*} [Fintype ι] [DecidableEq ι] (c : (ι → Bool) → ℂ) (z : ι → ℂ) : ℂ :=
  ∑ σ : ι → Bool, c σ * ∏ i : ι, if σ i then z i else 1

def IsExteriorLeeYang {ι : Type*} [Fintype ι] [DecidableEq ι] (c : (ι → Bool) → ℂ) : Prop :=
  c (fun _ => true) ≠ 0 ∧ ∀ z : ι → ℂ, (∀ i : ι, 1 < ‖z i‖) → evalMA c z ≠ 0

private theorem continuous_evalMA {ι : Type*} [Fintype ι] [DecidableEq ι] (c : (ι → Bool) → ℂ) :
    Continuous (evalMA c) := by
  unfold evalMA
  have hsum : ∀ s : Finset (ι → Bool), Continuous fun z : ι → ℂ =>
      ∑ σ ∈ s, c σ * ∏ i : ι, if σ i then z i else 1 := by
    intro s
    induction s using Finset.induction with
    | empty => simpa using continuous_const
    | @insert σ s hσ ih =>
        simp_rw [Finset.sum_insert hσ]
        refine Continuous.add (continuous_const.mul ?_) ih
        have hprod : ∀ t : Finset ι, Continuous fun z : ι → ℂ =>
            ∏ i ∈ t, if σ i then z i else 1 := by
          intro t
          induction t using Finset.induction with
          | empty => simpa using continuous_const
          | @insert i t hi iht =>
              simp_rw [Finset.prod_insert hi]
              refine Continuous.mul ?_ iht
              cases σ i <;> simp [continuous_const, continuous_apply i]
        exact hprod Finset.univ
  exact hsum Finset.univ

private theorem evalMA_equiv {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
    (e : ι₁ ≃ ι₂) (c : (ι₂ → Bool) → ℂ) (z : ι₂ → ℂ) :
    evalMA c z = evalMA (fun σ => c (σ ∘ e.symm)) (z ∘ e) := by
  unfold evalMA
  let eFun : (ι₁ → Bool) ≃ (ι₂ → Bool) :=
    { toFun := fun σ => σ ∘ e.symm
      invFun := fun τ => τ ∘ e
      left_inv := fun σ => by ext x; simp
      right_inv := fun τ => by ext y; simp }
  symm
  refine Fintype.sum_equiv eFun _ _ fun σ => ?_
  congr 1
  refine Fintype.prod_equiv e _ _ fun x => by simp [eFun]

private theorem evalMA_ne_zero_in_ball_fin :
    ∀ {m : ℕ} (c : (Fin m → Bool) → ℂ), c ≠ 0 →
      ∀ (w₀ : Fin m → ℂ) {δ : ℝ}, 0 < δ →
        ∃ w : Fin m → ℂ, (∀ i, ‖w i - w₀ i‖ < δ) ∧ evalMA c w ≠ 0
  | 0, c, hc, w₀, δ, hδ => by
      refine ⟨w₀, fun i => Fin.elim0 i, ?_⟩
      have hc0 : c (fun i => Fin.elim0 i) ≠ 0 := by
        intro h0
        apply hc
        ext σ
        simpa [Subsingleton.elim σ (fun i => Fin.elim0 i)] using h0
      rw [evalMA, Fintype.sum_unique]
      have huniq : (default : Fin 0 → Bool) = fun i => Fin.elim0 i :=
        Subsingleton.elim _ _
      simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, huniq]
      exact hc0
  | m + 1, c, hc, w₀, δ, hδ => by
      let c₀ : (Fin m → Bool) → ℂ := fun τ => c (Fin.cons false τ)
      let c₁ : (Fin m → Bool) → ℂ := fun τ => c (Fin.cons true τ)
      have hsplit : ∀ (t : ℂ) (w : Fin m → ℂ),
          evalMA c (Fin.cons t w) = evalMA c₀ w + t * evalMA c₁ w := by
        intro t w
        let eCons : Bool × (Fin m → Bool) ≃ (Fin (m + 1) → Bool) :=
          { toFun := fun p => Fin.cons p.1 p.2
            invFun := fun σ => (σ 0, fun i => σ i.succ)
            left_inv := fun ⟨b, τ⟩ => by apply Prod.ext <;> [simp; (ext i; simp)]
            right_inv := fun σ => by ext i; cases i using Fin.cases <;> simp }
        unfold evalMA
        rw [← Fintype.sum_equiv eCons _ _ (fun _ => rfl), Fintype.sum_prod_type,
          Fintype.sum_bool, add_comm, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun τ _ => ?_
          rw [Fin.prod_univ_succ]
          simp [c₀, eCons]
        · refine Finset.sum_congr rfl fun τ _ => ?_
          rw [Fin.prod_univ_succ]
          simp [c₁, eCons]
          ring
      have hne : c₀ ≠ 0 ∨ c₁ ≠ 0 := by
        by_contra hboth
        push Not at hboth
        apply hc
        ext σ
        have hcons : σ = Fin.cons (σ 0) (fun i => σ i.succ) := by
          ext i; cases i using Fin.cases <;> simp
        rw [hcons]
        cases h0 : σ 0
        · exact congrFun hboth.1 _
        · exact congrFun hboth.2 _
      have hw_ex : ∃ w : Fin m → ℂ, (∀ i, ‖w i - w₀ i.succ‖ < δ) ∧
          (evalMA c₀ w ≠ 0 ∨ evalMA c₁ w ≠ 0) := by
        rcases hne with h0 | h1
        · obtain ⟨w, hw1, hw2⟩ := evalMA_ne_zero_in_ball_fin c₀ h0 (fun i => w₀ i.succ) hδ
          exact ⟨w, hw1, Or.inl hw2⟩
        · obtain ⟨w, hw1, hw2⟩ := evalMA_ne_zero_in_ball_fin c₁ h1 (fun i => w₀ i.succ) hδ
          exact ⟨w, hw1, Or.inr hw2⟩
      obtain ⟨w, hw_ball, hcoeff⟩ := hw_ex
      let t₁ : ℂ := w₀ 0
      let t₂ : ℂ := w₀ 0 + ((δ / 2 : ℝ) : ℂ)
      have ht₁ : ‖t₁ - w₀ 0‖ < δ := by simpa [t₁] using hδ
      have ht₂ : ‖t₂ - w₀ 0‖ < δ := by
        simp only [t₂, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (half_pos hδ)]
        linarith
      by_cases hval1 : evalMA c (Fin.cons t₁ w) = 0
      · have hval2 : evalMA c (Fin.cons t₂ w) ≠ 0 := by
          intro hval2
          rw [hsplit] at hval1 hval2
          have hsub : ((δ / 2 : ℝ) : ℂ) * evalMA c₁ w = 0 := by
            have := congrArg₂ (· - ·) hval2 hval1
            dsimp [t₁, t₂] at this
            linear_combination this
          have hδC : ((δ / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (half_pos hδ).ne'
          have hc₁0 : evalMA c₁ w = 0 := (mul_eq_zero.mp hsub).resolve_left hδC
          have hc₀0 : evalMA c₀ w = 0 := by
            rw [hc₁0, mul_zero, add_zero] at hval1
            exact hval1
          exact hcoeff.elim (fun h => h hc₀0) (fun h => h hc₁0)
        refine ⟨Fin.cons t₂ w, fun i => ?_, hval2⟩
        cases i using Fin.cases with
        | zero => exact ht₂
        | succ i => exact hw_ball i
      · refine ⟨Fin.cons t₁ w, fun i => ?_, hval1⟩
        cases i using Fin.cases with
        | zero => exact ht₁
        | succ i => exact hw_ball i

private theorem evalMA_ne_zero_in_ball {ι : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq ι]
    (c : (ι → Bool) → ℂ) (hc : c ≠ 0) (w₀ : ι → ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ w : ι → ℂ, (∀ i, ‖w i - w₀ i‖ < δ) ∧ evalMA c w ≠ 0 := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let cFin : (Fin (Fintype.card ι) → Bool) → ℂ := fun σ => c (σ ∘ e.symm)
  have hcFin : cFin ≠ 0 := by
    intro h0
    apply hc
    ext σ
    have h := congrFun h0 (σ ∘ e)
    dsimp [cFin] at h
    simpa [Function.comp_assoc] using h
  obtain ⟨w, hw1, hw2⟩ := evalMA_ne_zero_in_ball_fin cFin hcFin (w₀ ∘ e) hδ
  refine ⟨w ∘ e.symm, fun i => ?_, ?_⟩
  · simpa using hw1 (e.symm i)
  · rw [evalMA_equiv e c (w ∘ e.symm)]
    simpa [cFin, Function.comp_assoc] using hw2

private theorem linear_coeff_ne_zero_of_exterior_zeroFree
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p q : (ι → Bool) → ℂ) (hq : q ≠ 0)
    (hzero : ∀ w : ι → ℂ, (∀ i, 1 < ‖w i‖) → ∀ t : ℂ, 1 < ‖t‖ →
      evalMA p w + t * evalMA q w ≠ 0) :
    ∀ w₀ : ι → ℂ, (∀ i, 1 < ‖w₀ i‖) → evalMA q w₀ ≠ 0 := by
  intro w₀ hw₀ hqw₀
  have hpw₀ : evalMA p w₀ ≠ 0 := by
    intro hp0
    have h2 : (1 : ℝ) < ‖(2 : ℂ)‖ := by norm_num
    have h := hzero w₀ hw₀ 2 h2
    rw [hp0, hqw₀, mul_zero, add_zero] at h
    exact h rfl
  have hp_pos : 0 < ‖evalMA p w₀‖ := norm_pos_iff.mpr hpw₀
  let ε : ℝ := ‖evalMA p w₀‖ / 2
  have hε : 0 < ε := half_pos hp_pos
  have hp_cont : ContinuousAt (evalMA p) w₀ := (continuous_evalMA p).continuousAt
  have hq_cont : ContinuousAt (evalMA q) w₀ := (continuous_evalMA q).continuousAt
  obtain ⟨δp, hδp, hball_p⟩ := Metric.continuousAt_iff.mp hp_cont ε hε
  obtain ⟨δq, hδq, hball_q⟩ := Metric.continuousAt_iff.mp hq_cont ε hε
  classical
  let δext : ℝ := if h : Nonempty ι then
    Finset.univ.inf' Finset.univ_nonempty (fun i => ‖w₀ i‖ - 1) else 1
  have hδext : 0 < δext := by
    dsimp [δext]
    split_ifs with hne
    · rw [Finset.lt_inf'_iff]
      intro i _
      linarith [hw₀ i]
    · norm_num
  let δ : ℝ := min (min δp δq) δext
  have hδ : 0 < δ := lt_min (lt_min hδp hδq) hδext
  obtain ⟨w, hw_ball, hqw_ne⟩ := evalMA_ne_zero_in_ball q hq w₀ hδ
  have hw_dist : dist w w₀ < min δp δq := by
    rw [dist_pi_lt_iff (lt_min hδp hδq)]
    intro i
    rw [Complex.dist_eq]
    exact lt_of_lt_of_le (hw_ball i) (min_le_left _ _)
  have hw_ext : ∀ i : ι, 1 < ‖w i‖ := by
    intro i
    have hne : Nonempty ι := ⟨i⟩
    have hle : δext ≤ ‖w₀ i‖ - 1 := by
      dsimp [δext]
      rw [dif_pos hne]
      exact Finset.inf'_le (fun j => ‖w₀ j‖ - 1) (Finset.mem_univ i)
    have hi : ‖w i - w₀ i‖ < ‖w₀ i‖ - 1 :=
      lt_of_lt_of_le (hw_ball i) ((min_le_right _ _).trans hle)
    have htri : ‖w₀ i‖ - ‖w i‖ ≤ ‖w i - w₀ i‖ := by
      rw [norm_sub_rev (w i) (w₀ i)]
      exact norm_sub_norm_le (w₀ i) (w i)
    linarith
  have hp_lo : ε < ‖evalMA p w‖ := by
    have hp_d : dist (evalMA p w) (evalMA p w₀) < ε :=
      hball_p (lt_of_lt_of_le hw_dist (min_le_left _ _))
    rw [Complex.dist_eq] at hp_d
    have htri : ‖evalMA p w₀‖ - ‖evalMA p w‖ ≤ ‖evalMA p w - evalMA p w₀‖ := by
      rw [norm_sub_rev (evalMA p w) (evalMA p w₀)]
      exact norm_sub_norm_le (evalMA p w₀) (evalMA p w)
    dsimp [ε] at hp_d ⊢
    linarith
  have hq_hi : ‖evalMA q w‖ < ε := by
    have hq_d : dist (evalMA q w) (evalMA q w₀) < ε :=
      hball_q (lt_of_lt_of_le hw_dist (min_le_right _ _))
    rw [hqw₀, dist_zero_right] at hq_d
    exact hq_d
  let t : ℂ := -(evalMA p w / evalMA q w)
  have ht_gt : 1 < ‖t‖ := by
    dsimp [t]
    rw [norm_neg, norm_div, one_lt_div (norm_pos_iff.mpr hqw_ne)]
    exact lt_trans hq_hi hp_lo
  have hsum0 : evalMA p w + t * evalMA q w = 0 := by
    dsimp [t]
    rw [neg_mul, div_mul_cancel₀ _ hqw_ne, add_neg_cancel]
  exact hzero w hw_ext t ht_gt hsum0

def sliceTrue {ι : Type*} [DecidableEq ι] (c : (ι → Bool) → ℂ) (u : ι) :
    ({x : ι // x ≠ u} → Bool) → ℂ :=
  fun σ => c (fun x => if h : x = u then true else σ ⟨x, h⟩)

theorem sliceTrue_preserves_exteriorLeeYang {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : (ι → Bool) → ℂ) (hc : IsExteriorLeeYang c) (u : ι) :
    IsExteriorLeeYang (sliceTrue c u) := by
  let ι₁ := {x : ι // x ≠ u}
  let cU_false : (ι₁ → Bool) → ℂ := fun σ₁ => c (fun x => if h : x = u then false else σ₁ ⟨x, h⟩)
  let cU_true : (ι₁ → Bool) → ℂ := sliceTrue c u
  have hcT : cU_true (fun _ => true) ≠ 0 := by
    have heq : cU_true (fun _ => true) = c (fun _ => true) := by
      dsimp [cU_true, sliceTrue]; congr 1; ext x; by_cases hx : x = u <;> simp [hx]
    rw [heq]; exact hc.1
  have hcU_true_ne : cU_true ≠ 0 := fun h0 => hcT (congrFun h0 (fun _ => true))
  let eVar₁ : ι ≃ Unit ⊕ ι₁ :=
    { toFun := fun x => if h : x = u then Sum.inl () else Sum.inr ⟨x, h⟩
      invFun := fun s => match s with | Sum.inl () => u | Sum.inr x => x.1
      left_inv := fun x => by by_cases h : x = u <;> simp [h]
      right_inv := fun s => by
        rcases s with ⟨⟩ | ⟨x, hx⟩
        · simp
        · simp [hx] }
  let eBool₁ : (ι → Bool) ≃ Bool × (ι₁ → Bool) :=
    { toFun := fun σ => (σ u, fun x => σ x.1)
      invFun := fun p x => if h : x = u then p.1 else p.2 ⟨x, h⟩
      left_inv := fun σ => by ext x; by_cases h : x = u <;> simp [h]
      right_inv := fun ⟨b, τ⟩ => by apply Prod.ext <;> [simp; (ext x; simp [x.2])] }
  refine ⟨hcT, linear_coeff_ne_zero_of_exterior_zeroFree cU_false cU_true hcU_true_ne ?_⟩
  intro w₁ hw₁ t ht
  let z₁ : ι → ℂ := fun x => if h : x = u then t else w₁ ⟨x, h⟩
  have hz₁_ext : ∀ x : ι, 1 < ‖z₁ x‖ := fun x => by
    by_cases hx : x = u
    · simp [z₁, hx, ht]
    · simp [z₁, hx, hw₁ ⟨x, hx⟩]
  have hsplit₁ : evalMA c z₁ = evalMA cU_false w₁ + t * evalMA cU_true w₁ := by
    unfold evalMA
    rw [← Fintype.sum_equiv eBool₁.symm _ _ (fun _ => rfl), Fintype.sum_prod_type,
      Fintype.sum_bool]
    have hpr : ∀ (b : Bool) (σ₁ : ι₁ → Bool),
        (∏ i : ι, if eBool₁.symm (b, σ₁) i then z₁ i else 1) =
          (if b then t else 1) * ∏ x : ι₁, if σ₁ x then w₁ x else 1 := by
      intro b σ₁
      rw [← Fintype.prod_equiv eVar₁.symm _ _ (fun _ => rfl), Fintype.prod_sum_type,
        Fintype.prod_unique]
      congr 1
      · simp [eVar₁, eBool₁, z₁]
      · refine Finset.prod_congr rfl fun x _ => by simp [eVar₁, eBool₁, z₁, x.2]
    simp_rw [hpr]
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
    rw [add_comm]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ₁ _ => ?_
    have hc_eq : c (eBool₁.symm (true, σ₁)) = cU_true σ₁ := rfl
    rw [hc_eq]; ring
  rw [← hsplit₁]
  exact hc.2 z₁ hz₁_ext

def sliceTrueFinset {ι : Type*} [DecidableEq ι] (S : Finset ι) (c : (ι → Bool) → ℂ) :
    ({x : ι // x ∉ S} → Bool) → ℂ :=
  fun σ => c (fun x => if h : x ∈ S then true else σ ⟨x, h⟩)

theorem sliceTrueFinset_exteriorLeeYang {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (c : (ι → Bool) → ℂ) (hc : IsExteriorLeeYang c) :
    IsExteriorLeeYang (sliceTrueFinset S c) := by
  induction S using Finset.induction with
  | empty =>
      let e : {x : ι // x ∉ (∅ : Finset ι)} ≃ ι :=
        { toFun := Subtype.val
          invFun := fun x => ⟨x, Finset.notMem_empty x⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun _ => rfl }
      refine ⟨by simpa [sliceTrueFinset] using hc.1, fun z hz => ?_⟩
      rw [evalMA_equiv e.symm (sliceTrueFinset ∅ c) z]
      have heq : (fun σ => sliceTrueFinset ∅ c (σ ∘ e.symm.symm)) = c := by
        ext σ; simp [sliceTrueFinset, e]
      rw [heq]
      exact hc.2 (z ∘ e.symm) (fun i => hz (e.symm i))
  | @insert u S hu ih =>
      let ιS := {x : ι // x ∉ S}
      let ιuS := {x : ι // x ∉ insert u S}
      let uS : ιS := ⟨u, hu⟩
      have hslice := sliceTrue_preserves_exteriorLeeYang (sliceTrueFinset S c) ih uS
      let e : ιuS ≃ {y : ιS // y ≠ uS} :=
        { toFun := fun x => ⟨⟨x.1, fun hs => x.2 (Finset.mem_insert_of_mem hs)⟩,
            fun h => x.2 (by rw [congrArg Subtype.val h]; exact Finset.mem_insert_self u S)⟩
          invFun := fun y => ⟨y.1.1, fun h => by
            rcases Finset.mem_insert.mp h with h1 | h2
            · exact y.2 (Subtype.ext h1)
            · exact y.1.2 h2⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
      refine ⟨?_, fun z hz => ?_⟩
      · have heqT : sliceTrueFinset (insert u S) c (fun _ => true) =
            sliceTrue (sliceTrueFinset S c) uS (fun _ => true) := by
          dsimp [sliceTrueFinset, sliceTrue]
          congr 1; ext x
          by_cases hx : x ∈ insert u S
          · rcases Finset.mem_insert.mp hx with rfl | hS
            · simp [uS, hu]
            · have hxu : x ≠ u := fun h => hu (h ▸ hS)
              simp [hS, hxu, uS]
          · have hxu : x ≠ u := fun h => hx (h ▸ Finset.mem_insert_self u S)
            have hxS : x ∉ S := fun h => hx (Finset.mem_insert_of_mem h)
            simp [hx, hxS, hxu, uS]
        rw [heqT]; exact hslice.1
      · rw [evalMA_equiv e.symm (sliceTrueFinset (insert u S) c) z]
        have heq : (fun σ => sliceTrueFinset (insert u S) c (σ ∘ e.symm.symm)) =
            sliceTrue (sliceTrueFinset S c) uS := by
          ext σ
          dsimp [sliceTrueFinset, sliceTrue]
          congr 1; ext x
          by_cases hxS : x ∈ S
          · have hxu : x ≠ u := fun h => hu (h ▸ hxS)
            simp [hxS, Finset.mem_insert_of_mem hxS, uS, hxu]
          · by_cases hxu : x = u
            · subst hxu; simp [uS]
            · simp [hxS, hxu, e, show (⟨x, hxS⟩ : ιS) ≠ uS from fun h => hxu (congrArg Subtype.val h)]
        rw [heq]
        exact hslice.2 (z ∘ e.symm) (fun y => hz (e.symm y))

def contractPair {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : (ι → Bool) → ℂ) (u v : ι) (huv : u ≠ v) :
    ({x : ι // x ≠ v} → Bool) → ℂ :=
  fun σ' => c (fun x => if h : x = v then σ' ⟨u, huv⟩ else σ' ⟨x, h⟩)

theorem asano_contractPair_preserves_exteriorLeeYang
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : (ι → Bool) → ℂ) (hc : IsExteriorLeeYang c) (u v : ι) (huv : u ≠ v) :
    IsExteriorLeeYang (contractPair c u v huv) := by
  let ι' := {x : ι // x ≠ v}
  let ι₀ := {x : ι // x ≠ u ∧ x ≠ v}
  have hcT : contractPair c u v huv (fun _ => true) ≠ 0 := by
    simpa [contractPair] using hc.1
  refine ⟨hcT, fun z' hz' => ?_⟩
  let u' : ι' := ⟨u, huv⟩
  let z : ℂ := z' u'
  let w : ι₀ → ℂ := fun x => z' ⟨x.1, x.2.2⟩
  have hz_ext : 1 < ‖z‖ := hz' u'
  have hw_ext : ∀ x : ι₀, 1 < ‖w x‖ := fun x => hz' ⟨x.1, x.2.2⟩
  let putUV : ℂ → ℂ → (ι₀ → ℂ) → (ι → ℂ) := fun a b w0 x =>
    if h1 : x = u then a else if h2 : x = v then b else w0 ⟨x, h1, h2⟩
  let putZ : ℂ → (ι₀ → ℂ) → (ι' → ℂ) := fun a w0 x =>
    if h1 : x.1 = u then a else w0 ⟨x.1, h1, x.2⟩
  let eVar : ι ≃ Unit ⊕ Unit ⊕ ι₀ :=
    { toFun := fun x =>
        if h1 : x = u then Sum.inl ()
        else if h2 : x = v then Sum.inr (Sum.inl ())
        else Sum.inr (Sum.inr ⟨x, h1, h2⟩)
      invFun := fun s => match s with
        | Sum.inl () => u
        | Sum.inr (Sum.inl ()) => v
        | Sum.inr (Sum.inr x) => x.1
      left_inv := fun x => by
        by_cases h1 : x = u
        · simp [h1]
        · by_cases h2 : x = v
          · simp [h2, huv.symm]
          · simp [h1, h2]
      right_inv := fun s => by
        rcases s with ⟨⟩ | (⟨⟩ | ⟨x, hx1, hx2⟩)
        · simp
        · simp [huv.symm]
        · dsimp; rw [dif_neg hx1, dif_neg hx2] }
  let eVar' : ι' ≃ Unit ⊕ ι₀ :=
    { toFun := fun x => if h1 : x.1 = u then Sum.inl () else Sum.inr ⟨x.1, h1, x.2⟩
      invFun := fun s => match s with | Sum.inl () => u' | Sum.inr x => ⟨x.1, x.2.2⟩
      left_inv := fun x => by
        by_cases h1 : x.1 = u
        · dsimp; rw [dif_pos h1]; exact Subtype.ext h1.symm
        · dsimp; rw [dif_neg h1]
      right_inv := fun s => by
        rcases s with ⟨⟩ | ⟨x, hx1, _⟩
        · simp [u']
        · dsimp; rw [dif_neg hx1] }
  let eBool : (ι → Bool) ≃ Bool × Bool × (ι₀ → Bool) :=
    { toFun := fun σ => (σ u, σ v, fun x => σ x.1)
      invFun := fun p x =>
        if h1 : x = u then p.1 else if h2 : x = v then p.2.1 else p.2.2 ⟨x, h1, h2⟩
      left_inv := fun σ => by
        ext x; by_cases h1 : x = u
        · subst h1; simp
        · by_cases h2 : x = v
          · subst h2; simp [h1]
          · simp [h1, h2]
      right_inv := fun ⟨b₀, b₁, τ⟩ => by
        refine Prod.ext (by simp) (Prod.ext (by simp [huv.symm]) ?_)
        ext x; dsimp; rw [dif_neg x.2.1, dif_neg x.2.2] }
  let eBool' : (ι' → Bool) ≃ Bool × (ι₀ → Bool) :=
    { toFun := fun σ' => (σ' u', fun x => σ' ⟨x.1, x.2.2⟩)
      invFun := fun p x => if h1 : x.1 = u then p.1 else p.2 ⟨x.1, h1, x.2⟩
      left_inv := fun σ' => by
        ext x; by_cases h1 : x.1 = u
        · dsimp; rw [dif_pos h1]; exact congrArg σ' (Subtype.ext h1.symm)
        · dsimp; rw [dif_neg h1]
      right_inv := fun ⟨b, τ⟩ => by
        refine Prod.ext (by simp [u']) ?_
        ext x; dsimp; rw [dif_neg x.2.1] }
  let cA : (ι₀ → Bool) → ℂ := fun τ => c (eBool.symm (false, false, τ))
  let cB : (ι₀ → Bool) → ℂ := fun τ => c (eBool.symm (true, false, τ))
  let cC : (ι₀ → Bool) → ℂ := fun τ => c (eBool.symm (false, true, τ))
  let cD : (ι₀ → Bool) → ℂ := fun τ => c (eBool.symm (true, true, τ))
  have hF_exp : ∀ (a b : ℂ) (w0 : ι₀ → ℂ),
      evalMA c (putUV a b w0) =
        evalMA cA w0 + a * evalMA cB w0 + b * evalMA cC w0 + (a * b) * evalMA cD w0 := by
    intro a b w0
    unfold evalMA
    rw [← Fintype.sum_equiv eBool.symm _ _ (fun _ => rfl), Fintype.sum_prod_type,
      Fintype.sum_bool]
    have hprod_split : ∀ (b₀ b₁ : Bool) (τ : ι₀ → Bool),
        (∏ i : ι, if eBool.symm (b₀, b₁, τ) i then putUV a b w0 i else 1) =
          (if b₀ then a else 1) * (if b₁ then b else 1) *
            ∏ x : ι₀, if τ x then w0 x else 1 := by
      intro b₀ b₁ τ
      rw [← Fintype.prod_equiv eVar.symm _ _ (fun _ => rfl), Fintype.prod_sum_type,
        Fintype.prod_sum_type, Fintype.prod_unique, Fintype.prod_unique]
      have h1 : (if eBool.symm (b₀, b₁, τ) (eVar.symm (Sum.inl ())) then putUV a b w0 (eVar.symm (Sum.inl ())) else 1) =
          if b₀ then a else 1 := by simp [eVar, eBool, putUV]
      have h2 : (if eBool.symm (b₀, b₁, τ) (eVar.symm (Sum.inr (Sum.inl ()))) then putUV a b w0 (eVar.symm (Sum.inr (Sum.inl ()))) else 1) =
          if b₁ then b else 1 := by simp [eVar, eBool, putUV, huv.symm]
      have h3 : (∏ x : ι₀, if eBool.symm (b₀, b₁, τ) (eVar.symm (Sum.inr (Sum.inr x))) then putUV a b w0 (eVar.symm (Sum.inr (Sum.inr x))) else 1) =
          ∏ x : ι₀, if τ x then w0 x else 1 := by
        refine Finset.prod_congr rfl fun x _ => ?_
        have hxu : x.1 ≠ u := x.2.1
        have hxv : x.1 ≠ v := x.2.2
        simp [eVar, eBool, putUV, hxu, hxv]
      have h1' : (default : Unit) = () := rfl
      rw [h1', h1, h2, h3, mul_assoc]
    simp_rw [Fintype.sum_prod_type, Fintype.sum_bool, hprod_split]
    simp only [Bool.false_eq_true, ↓reduceIte, mul_one, one_mul, cA, cB, cC, cD]
    have hmulA : ∀ (s : ℂ) (f : (ι₀ → Bool) → ℂ),
        ∑ τ : ι₀ → Bool, f τ * (s * ∏ x : ι₀, if τ x then w0 x else 1) =
          s * ∑ τ : ι₀ → Bool, f τ * ∏ x : ι₀, if τ x then w0 x else 1 := fun s f => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun τ _ => by ring
    have hD_fact : ∀ f : (ι₀ → Bool) → ℂ,
        ∑ τ : ι₀ → Bool, f τ * (a * (b * ∏ x : ι₀, if τ x then w0 x else 1)) =
          (a * b) * ∑ τ : ι₀ → Bool, f τ * ∏ x : ι₀, if τ x then w0 x else 1 := fun f => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun τ _ => by ring
    rw [hmulA (a * b), hmulA a, hmulA b]
    ring
  have hz'_eq : z' = putZ z w := by
    ext x
    by_cases h1 : x.1 = u
    · have hxu : x = u' := Subtype.ext h1
      subst hxu; dsimp [putZ, z]; rw [dite_eq_left rfl]
    · dsimp [putZ, w]; rw [dite_eq_right h1]
  have hC_exp : evalMA (contractPair c u v huv) z' = evalMA cA w + z * evalMA cD w := by
    rw [hz'_eq]
    unfold evalMA
    rw [← Fintype.sum_equiv eBool'.symm _ _ (fun _ => rfl), Fintype.sum_prod_type,
      Fintype.sum_bool]
    have hcoeff0 : ∀ τ : ι₀ → Bool,
        contractPair c u v huv (eBool'.symm (false, τ)) = cA τ := by
      intro τ
      dsimp [contractPair, cA]
      congr 1
      ext x
      by_cases hx1 : x = u
      · subst hx1; simp [eBool', eBool, u', huv]
      · by_cases hx2 : x = v
        · subst hx2; simp [eBool', eBool, u']
        · simp [eBool', eBool, hx1, hx2]
    have hcoeff1 : ∀ τ : ι₀ → Bool,
        contractPair c u v huv (eBool'.symm (true, τ)) = cD τ := by
      intro τ
      dsimp [contractPair, cD]
      congr 1
      ext x
      by_cases hx1 : x = u
      · subst hx1; simp [eBool', eBool, u', huv]
      · by_cases hx2 : x = v
        · subst hx2; simp [eBool', eBool, u']
        · simp [eBool', eBool, hx1, hx2]
    have hprod' : ∀ (b₀ : Bool) (τ : ι₀ → Bool),
        (∏ i : ι', if eBool'.symm (b₀, τ) i then putZ z w i else 1) =
          (if b₀ then z else 1) * ∏ x : ι₀, if τ x then w x else 1 := by
      intro b₀ τ
      rw [← Fintype.prod_equiv eVar'.symm _ _ (fun _ => rfl), Fintype.prod_sum_type,
        Fintype.prod_unique]
      have h1 : (if eBool'.symm (b₀, τ) (eVar'.symm (Sum.inl ())) then putZ z w (eVar'.symm (Sum.inl ())) else 1) =
          if b₀ then z else 1 := by simp [eVar', eBool', putZ, u']
      have h2 : (∏ x : ι₀, if eBool'.symm (b₀, τ) (eVar'.symm (Sum.inr x)) then putZ z w (eVar'.symm (Sum.inr x)) else 1) =
          ∏ x : ι₀, if τ x then w x else 1 := by
        refine Finset.prod_congr rfl fun x _ => ?_
        have hxu : x.1 ≠ u := x.2.1
        simp [eVar', eBool', putZ, hxu]
      rw [h1, h2]
    have hterm0 : ∀ τ : ι₀ → Bool,
        contractPair c u v huv (eBool'.symm (false, τ)) *
          (∏ i : ι', if eBool'.symm (false, τ) i then putZ z w i else 1) =
          cA τ * ∏ x : ι₀, if τ x then w x else 1 := fun τ => by
      rw [hcoeff0, hprod' false τ]; simp
    have hterm1 : ∀ τ : ι₀ → Bool,
        contractPair c u v huv (eBool'.symm (true, τ)) *
          (∏ i : ι', if eBool'.symm (true, τ) i then putZ z w i else 1) =
          z * (cD τ * ∏ x : ι₀, if τ x then w x else 1) := fun τ => by
      rw [hcoeff1, hprod' true τ]; simp; ring
    rw [show (∑ τ : ι₀ → Bool, contractPair c u v huv (eBool'.symm (true, τ)) *
          (∏ i : ι', if eBool'.symm (true, τ) i then putZ z w i else 1)) +
        (∑ τ : ι₀ → Bool, contractPair c u v huv (eBool'.symm (false, τ)) *
          (∏ i : ι', if eBool'.symm (false, τ) i then putZ z w i else 1)) =
        (∑ τ : ι₀ → Bool, z * (cD τ * ∏ x : ι₀, if τ x then w x else 1)) +
        (∑ τ : ι₀ → Bool, cA τ * ∏ x : ι₀, if τ x then w x else 1) from
      congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun τ _ => hterm1 τ)
        (Finset.sum_congr rfl fun τ _ => hterm0 τ)]
    rw [← Finset.mul_sum, add_comm]
  rw [hC_exp]
  have hS_ly := sliceTrueFinset_exteriorLeeYang ({u, v} : Finset ι) c hc
  let e0 : ι₀ ≃ {x : ι // x ∉ ({u, v} : Finset ι)} :=
    { toFun := fun x => ⟨x.1, fun h => by
        rcases Finset.mem_insert.mp h with h1 | h2
        · exact x.2.1 h1
        · exact x.2.2 (Finset.mem_singleton.mp h2)⟩
      invFun := fun y => ⟨y.1,
        fun h => y.2 (by rw [h]; exact Finset.mem_insert_self u {v}),
        fun h => y.2 (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr h))⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  have hD_ne : evalMA cD w ≠ 0 := by
    have heq : evalMA cD w = evalMA (sliceTrueFinset {u, v} c) (w ∘ e0.symm) := by
      rw [evalMA_equiv e0 _ (w ∘ e0.symm)]
      congr 1
      · ext τ
        dsimp [cD, sliceTrueFinset]
        congr 1
        ext x
        by_cases hx1 : x = u
        · subst hx1; simp [eBool]
        · by_cases hx2 : x = v
          · subst hx2; simp [eBool]
          · simp [eBool, hx1, hx2, e0]
    rw [heq]
    exact hS_ly.2 (w ∘ e0.symm) (fun y => hw_ext (e0.symm y))
  intro hAD
  let A := evalMA cA w
  let B := evalMA cB w
  let C := evalMA cC w
  let D := evalMA cD w
  have hD0 : D ≠ 0 := hD_ne
  let P : Polynomial ℂ :=
    Polynomial.C D * Polynomial.X ^ 2 + Polynomial.C (B + C) * Polynomial.X + Polynomial.C A
  have hP_deg_pos : 0 < P.natDegree := by
    have hcoeff2 : P.coeff 2 = D := by simp [P, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    have hne : P.coeff 2 ≠ 0 := by rwa [hcoeff2]
    exact lt_of_lt_of_le (by decide : 0 < 2) (Polynomial.le_natDegree_of_ne_zero hne)
  have hP_deg_ne : P.degree ≠ 0 :=
    ne_of_gt (Polynomial.natDegree_pos_iff_degree_pos.mp hP_deg_pos)
  obtain ⟨r₁, hr₁⟩ := IsAlgClosed.exists_root P hP_deg_ne
  have hr₁_eq : D * r₁ ^ 2 + (B + C) * r₁ + A = 0 := by
    simpa [P, Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X] using hr₁
  let r₂ : ℂ := -(B + C) / D - r₁
  have hr₂_eq : D * r₂ ^ 2 + (B + C) * r₂ + A = 0 := by
    dsimp [r₂]
    field_simp [hD0]
    linear_combination D * hr₁_eq
  have hprod : r₁ * r₂ = -z := by
    dsimp [r₂]
    have hAD' : A + D * z = 0 := by dsimp [A, D]; linear_combination hAD
    field_simp [hD0]
    linear_combination -hr₁_eq + hAD'
  have hnorm_prod : ‖r₁‖ * ‖r₂‖ = ‖z‖ := by rw [← norm_mul, hprod, norm_neg]
  have hbig : 1 < ‖r₁‖ ∨ 1 < ‖r₂‖ := by
    by_contra hle
    push Not at hle
    have hmul : ‖r₁‖ * ‖r₂‖ ≤ 1 := by nlinarith [norm_nonneg r₁, norm_nonneg r₂]
    linarith [hz_ext, hnorm_prod]
  have hroot_zero : ∀ t : ℂ, 1 < ‖t‖ → evalMA c (putUV t t w) = 0 → False := by
    intro t ht hev
    let zt := putUV t t w
    have hzt_ext : ∀ x : ι, 1 < ‖zt x‖ := fun x => by
      dsimp [zt, putUV]
      by_cases h1 : x = u
      · simp [h1, ht]
      · by_cases h2 : x = v
        · simp [h2, ht]
        · simp [h1, h2, hw_ext ⟨x, h1, h2⟩]
    exact hc.2 zt hzt_ext hev
  rcases hbig with hr₁_big | hr₂_big
  · apply hroot_zero r₁ hr₁_big
    rw [hF_exp r₁ r₁ w]
    linear_combination hr₁_eq
  · apply hroot_zero r₂ hr₂_big
    rw [hF_exp r₂ r₂ w]
    linear_combination hr₂_eq

theorem prod_preserves_exteriorLeeYang {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
    (c₁ : (ι₁ → Bool) → ℂ) (c₂ : (ι₂ → Bool) → ℂ)
    (h₁ : IsExteriorLeeYang c₁) (h₂ : IsExteriorLeeYang c₂) :
    IsExteriorLeeYang (fun σ : ι₁ ⊕ ι₂ → Bool => c₁ (σ ∘ Sum.inl) * c₂ (σ ∘ Sum.inr)) := by
  refine ⟨mul_ne_zero h₁.1 h₂.1, fun z hz => ?_⟩
  let eSum : (ι₁ ⊕ ι₂ → Bool) ≃ (ι₁ → Bool) × (ι₂ → Bool) :=
    Equiv.sumArrowEquivProdArrow ι₁ ι₂ Bool
  have heval : evalMA (fun σ : ι₁ ⊕ ι₂ → Bool => c₁ (σ ∘ Sum.inl) * c₂ (σ ∘ Sum.inr)) z =
      evalMA c₁ (z ∘ Sum.inl) * evalMA c₂ (z ∘ Sum.inr) := by
    unfold evalMA
    rw [← Fintype.sum_equiv eSum.symm _ _ (fun _ => rfl), Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ₂ _ => ?_
    rw [Fintype.prod_sum_type]
    have hprod_eq : (∏ i : ι₁ ⊕ ι₂, if eSum.symm (σ₁, σ₂) i then z i else 1) =
        (∏ i : ι₁, if σ₁ i then z (Sum.inl i) else 1) *
          (∏ j : ι₂, if σ₂ j then z (Sum.inr j) else 1) := by
      rw [Fintype.prod_sum_type]; rfl
    change c₁ σ₁ * c₂ σ₂ * ((∏ i : ι₁, if σ₁ i then z (Sum.inl i) else 1) *
        (∏ j : ι₂, if σ₂ j then z (Sum.inr j) else 1)) =
      (c₁ σ₁ * ∏ i : ι₁, if σ₁ i then z (Sum.inl i) else 1) *
        (c₂ σ₂ * ∏ j : ι₂, if σ₂ j then z (Sum.inr j) else 1)
    ring
  rw [heval]
  exact mul_ne_zero (h₁.2 _ fun i => hz (Sum.inl i)) (h₂.2 _ fun j => hz (Sum.inr j))

def bondCoeff (K : ℝ) : (Fin 2 → Bool) → ℂ :=
  fun σ => ((Real.exp (if σ 0 = σ 1 then K else -K) : ℝ) : ℂ)

private theorem normSq_eq_norm_sq (z : ℂ) : ‖z‖ ^ 2 = Complex.normSq z := by
  have h1 : ‖z * star z‖ = Complex.normSq z := by
    rw [RCLike.star_def, Complex.mul_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Complex.normSq_nonneg z)]
  rw [norm_mul, norm_star, ← sq] at h1
  exact h1

theorem bondCoeff_exteriorLeeYang {K : ℝ} (hK : 0 ≤ K) :
    IsExteriorLeeYang (bondCoeff K) := by
  refine ⟨by simp [bondCoeff, Real.exp_ne_zero], fun z hz => ?_⟩
  have heval : evalMA (bondCoeff K) z =
      (((Real.exp K : ℝ) : ℂ) * z 0 + ((Real.exp (-K) : ℝ) : ℂ)) * z 1 +
        (((Real.exp (-K) : ℝ) : ℂ) * z 0 + ((Real.exp K : ℝ) : ℂ)) := by
    unfold evalMA bondCoeff
    let e2 : Bool × Bool ≃ (Fin 2 → Bool) :=
      { toFun := fun p i => if i = 0 then p.1 else p.2
        invFun := fun σ => (σ 0, σ 1)
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun σ => by ext i; fin_cases i <;> rfl }
    rw [← Fintype.sum_equiv e2 _ _ (fun _ => rfl), Fintype.sum_prod_type]
    simp only [Fin.prod_univ_two, Fintype.sum_bool, e2, Equiv.coe_fn_mk,
      Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, Fin.isValue, one_ne_zero,
      mul_one, one_mul]
    ring
  rw [heval]
  intro hzero
  have hz1 : 1 < ‖z 0‖ ^ 2 := by have h := hz 0; nlinarith [norm_nonneg (z 0)]
  have hdiff : ‖((Real.exp K : ℝ) : ℂ) * z 0 + ((Real.exp (-K) : ℝ) : ℂ)‖ ^ 2 -
      ‖((Real.exp (-K) : ℝ) : ℂ) * z 0 + ((Real.exp K : ℝ) : ℂ)‖ ^ 2 =
      (Real.exp (2 * K) - Real.exp (-2 * K)) * (‖z 0‖ ^ 2 - 1) := by
    rw [normSq_eq_norm_sq, normSq_eq_norm_sq, normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    have h2K : Real.exp K ^ 2 = Real.exp (2 * K) := by rw [sq, ← Real.exp_add, two_mul]
    have hm2K : Real.exp (-K) ^ 2 = Real.exp (-2 * K) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [← h2K, ← hm2K]
    ring
  rcases eq_or_lt_of_le hK with rfl | hKpos
  · simp only [neg_zero, Real.exp_zero, Complex.ofReal_one, one_mul] at hzero
    have hfac : (z 0 + 1) * (z 1 + 1) = 0 := by linear_combination hzero
    rcases mul_eq_zero.mp hfac with hz0 | hz1'
    · have : ‖z 0‖ = 1 := by rw [eq_neg_of_add_eq_zero_left hz0, norm_neg, norm_one]
      linarith [hz 0]
    · have : ‖z 1‖ = 1 := by rw [eq_neg_of_add_eq_zero_left hz1', norm_neg, norm_one]
      linarith [hz 1]
  · have hexp_gt : Real.exp (-2 * K) < Real.exp (2 * K) := Real.exp_lt_exp.mpr (by linarith)
    have hpos_diff : 0 < (Real.exp (2 * K) - Real.exp (-2 * K)) * (‖z 0‖ ^ 2 - 1) :=
      mul_pos (sub_pos.mpr hexp_gt) (sub_pos.mpr hz1)
    have hnorm_gt : ‖((Real.exp (-K) : ℝ) : ℂ) * z 0 + ((Real.exp K : ℝ) : ℂ)‖ <
        ‖((Real.exp K : ℝ) : ℂ) * z 0 + ((Real.exp (-K) : ℝ) : ℂ)‖ := by
      have hsq_lt : ‖((Real.exp (-K) : ℝ) : ℂ) * z 0 + ((Real.exp K : ℝ) : ℂ)‖ ^ 2 <
          ‖((Real.exp K : ℝ) : ℂ) * z 0 + ((Real.exp (-K) : ℝ) : ℂ)‖ ^ 2 := by linarith
      nlinarith [norm_nonneg (((Real.exp (-K) : ℝ) : ℂ) * z 0 + ((Real.exp K : ℝ) : ℂ)),
        norm_nonneg (((Real.exp K : ℝ) : ℂ) * z 0 + ((Real.exp (-K) : ℝ) : ℂ))]
    have hden_ne : ((Real.exp K : ℝ) : ℂ) * z 0 + ((Real.exp (-K) : ℝ) : ℂ) ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hnorm_gt; exact not_lt_of_ge (norm_nonneg _) hnorm_gt
    have hz1_eq : z 1 =
        -(((Real.exp (-K) : ℝ) : ℂ) * z 0 + ((Real.exp K : ℝ) : ℂ)) /
          (((Real.exp K : ℝ) : ℂ) * z 0 + ((Real.exp (-K) : ℝ) : ℂ)) :=
      eq_div_of_mul_eq hden_ne (by rw [mul_comm]; exact eq_neg_of_add_eq_zero_left hzero)
    have hz1_lt : ‖z 1‖ < 1 := by
      rw [hz1_eq, norm_div, norm_neg, div_lt_one (norm_pos_iff.mpr hden_ne)]
      exact hnorm_gt
    linarith [hz 1]

def addBond {N : ℕ} (a b : Fin N) (K : ℝ) (c : (Fin N → Bool) → ℂ) : (Fin N → Bool) → ℂ :=
  fun σ => c σ * ((Real.exp (if σ a = σ b then K else -K) : ℝ) : ℂ)

theorem addBond_preserves_exteriorLeeYang {N : ℕ} (a b : Fin N)
    {K : ℝ} (hK : 0 ≤ K) {c : (Fin N → Bool) → ℂ} (hc : IsExteriorLeeYang c) :
    IsExteriorLeeYang (addBond a b K c) := by
  let cProd : (Fin N ⊕ Fin 2 → Bool) → ℂ :=
    fun σ => c (σ ∘ Sum.inl) * bondCoeff K (σ ∘ Sum.inr)
  have hProd : IsExteriorLeeYang cProd :=
    prod_preserves_exteriorLeeYang c (bondCoeff K) hc (bondCoeff_exteriorLeeYang hK)
  have h1 : IsExteriorLeeYang (contractPair cProd (Sum.inl a) (Sum.inr 0) (by simp)) :=
    asano_contractPair_preserves_exteriorLeeYang cProd hProd (Sum.inl a) (Sum.inr 0) (by simp)
  let ι₁ := {x : Fin N ⊕ Fin 2 // x ≠ Sum.inr 0}
  let b₁ : ι₁ := ⟨Sum.inl b, by simp⟩
  let r₁ : ι₁ := ⟨Sum.inr 1, by simp⟩
  have hbr : b₁ ≠ r₁ := fun h => by
    have := congrArg Subtype.val h
    simp [b₁, r₁] at this
  have h2 : IsExteriorLeeYang (contractPair
      (contractPair cProd (Sum.inl a) (Sum.inr 0) (by simp)) b₁ r₁ hbr) :=
    asano_contractPair_preserves_exteriorLeeYang _ h1 b₁ r₁ hbr
  let ι₂ := {x : ι₁ // x ≠ r₁}
  let eFinal : Fin N ≃ ι₂ :=
    { toFun := fun i => ⟨⟨Sum.inl i, by simp⟩, fun h => by
        have := congrArg Subtype.val h; simp [r₁] at this⟩
      invFun := fun x => match hx : x.1.1 with
        | Sum.inl i => i
        | Sum.inr 0 => absurd hx x.1.2
        | Sum.inr 1 => absurd (Subtype.ext hx) x.2
      left_inv := fun _ => rfl
      right_inv := fun ⟨⟨x, hx1⟩, hx2⟩ => by
        rcases x with i | j
        · rfl
        · fin_cases j
          · exact absurd rfl hx1
          · exact absurd (Subtype.ext rfl) hx2 }
  have hc_match : ∀ σ : Fin N → Bool,
      addBond a b K c σ =
        contractPair (contractPair cProd (Sum.inl a) (Sum.inr 0) (by simp)) b₁ r₁ hbr
          (σ ∘ eFinal.symm) := by
    intro σ
    dsimp [addBond, contractPair, cProd, bondCoeff]
    congr 2
  refine ⟨?_, fun z hz => ?_⟩
  · rw [hc_match]; exact h2.1
  · have hcomp : evalMA (addBond a b K c) z =
        evalMA (contractPair (contractPair cProd (Sum.inl a) (Sum.inr 0) (by simp)) b₁ r₁ hbr)
          (z ∘ eFinal.symm) := by
      rw [evalMA_equiv eFinal.symm _ _]
      congr 1
    rw [hcomp]
    exact h2.2 _ (fun x => hz (eFinal.symm x))

def gibbsPairWeight {N : ℕ} (s : Finset (Fin N × Fin N)) (K : Fin N → Fin N → ℝ)
    (σ : Fin N → Bool) : ℂ :=
  ∏ p ∈ s, ((Real.exp (if σ p.1 = σ p.2 then K p.1 p.2 else -K p.1 p.2) : ℝ) : ℂ)

theorem base_free_exteriorLeeYang (N : ℕ) :
    IsExteriorLeeYang (fun _ : Fin N → Bool => (1 : ℂ)) := by
  refine ⟨one_ne_zero, fun z hz => ?_⟩
  have heval : evalMA (fun _ : Fin N → Bool => (1 : ℂ)) z = ∏ i : Fin N, (1 + z i) := by
    unfold evalMA
    simp only [one_mul]
    have hprod : (∏ i : Fin N, (1 + z i)) =
        ∏ i : Fin N, ∑ b : Bool, (if b then z i else 1) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Fintype.sum_bool]; simp [add_comm]
    rw [hprod, Fintype.prod_sum]
  rw [heval, Finset.prod_ne_zero_iff]
  intro i _ h0
  have hnorm : ‖z i‖ = 1 := by rw [eq_neg_of_add_eq_zero_right h0, norm_neg, norm_one]
  linarith [hz i]

theorem multivariate_leeYang_exterior_finset {N : ℕ}
    (s : Finset (Fin N × Fin N)) (K : Fin N → Fin N → ℝ)
    (hne : ∀ p ∈ s, p.1 ≠ p.2) (hK : ∀ p ∈ s, 0 ≤ K p.1 p.2) :
    IsExteriorLeeYang (gibbsPairWeight s K) := by
  classical
  induction s using Finset.induction with
  | empty =>
      have h : gibbsPairWeight ∅ K = fun _ : Fin N → Bool => (1 : ℂ) := by
        ext σ; simp [gibbsPairWeight]
      rw [h]; exact base_free_exteriorLeeYang N
  | @insert p s hps ih =>
      have hp_K : 0 ≤ K p.1 p.2 := hK p (Finset.mem_insert_self p s)
      have _ := hne p (Finset.mem_insert_self p s)
      have ih' := ih (fun q hq => hne q (Finset.mem_insert_of_mem hq))
        (fun q hq => hK q (Finset.mem_insert_of_mem hq))
      have heq : gibbsPairWeight (insert p s) K =
          addBond p.1 p.2 (K p.1 p.2) (gibbsPairWeight s K) := by
        ext σ; simp [gibbsPairWeight, addBond, Finset.prod_insert hps, mul_comm]
      rw [heq]
      exact addBond_preserves_exteriorLeeYang p.1 p.2 hp_K ih'

theorem interior_leeYang_of_exterior_and_spinFlip {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : (ι → Bool) → ℂ) (hc : IsExteriorLeeYang c)
    (hflip : ∀ σ : ι → Bool, c (fun i => !(σ i)) = c σ) :
    ∀ z : ι → ℂ, (∀ i, ‖z i‖ < 1) → evalMA c z ≠ 0 := by
  intro z hz
  let S : Finset ι := Finset.univ.filter (fun i => z i = 0)
  let M := {i : ι // i ∉ S}
  have hS_ly : IsExteriorLeeYang (sliceTrueFinset S c) := sliceTrueFinset_exteriorLeeYang S c hc
  have hM_ne : ∀ j : M, z j.1 ≠ 0 := fun j => by
    have := j.2
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact this
  let eSum : (ι → Bool) ≃ (S → Bool) × (M → Bool) :=
    { toFun := fun σ => (fun x => σ x.1, fun y => σ y.1)
      invFun := fun p i => if h : i ∈ S then p.1 ⟨i, h⟩ else p.2 ⟨i, h⟩
      left_inv := fun σ => by ext i; by_cases h : i ∈ S <;> simp [h]
      right_inv := fun ⟨p₁, p₂⟩ => by ext x <;> simp [x.2] }
  have heval : evalMA c z =
      (∏ j : M, z j.1) * evalMA (sliceTrueFinset S c) (fun j : M => (z j.1)⁻¹) := by
    unfold evalMA
    rw [← Fintype.sum_equiv eSum.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
    have hkill : ∀ σS : S → Bool, ∀ σM : M → Bool,
        (σS ≠ fun _ => false) →
        (∏ i : ι, if eSum.symm (σS, σM) i then z i else 1) = 0 := by
      intro σS σM hne
      have hex : ∃ x : S, σS x = true := by
        by_contra hall
        push Not at hall
        apply hne
        ext x
        exact Bool.eq_false_iff.mpr (hall x)
      obtain ⟨x, hx⟩ := hex
      have hx0 : z x.1 = 0 := (Finset.mem_filter.mp x.2).2
      refine Finset.prod_eq_zero (Finset.mem_univ x.1) ?_
      simp [eSum, x.2, hx, hx0]
    have hcollapse : (∑ σS : S → Bool, ∑ σM : M → Bool,
        c (eSum.symm (σS, σM)) * ∏ i : ι, if eSum.symm (σS, σM) i then z i else 1) =
        ∑ σM : M → Bool,
          c (eSum.symm (fun _ => false, σM)) *
            ∏ j : M, if σM j then z j.1 else 1 := by
      rw [Finset.sum_eq_single (fun _ => false)]
      · refine Finset.sum_congr rfl fun σM _ => ?_
        congr 1
        let eI : ι ≃ S ⊕ M :=
          { toFun := fun i => if h : i ∈ S then Sum.inl ⟨i, h⟩ else Sum.inr ⟨i, h⟩
            invFun := fun s => match s with | Sum.inl x => x.1 | Sum.inr y => y.1
            left_inv := fun i => by by_cases h : i ∈ S <;> simp [h]
            right_inv := fun s => by
              rcases s with ⟨x, hx⟩ | ⟨y, hy⟩
              · dsimp; rw [dite_eq_left hx]
              · dsimp; rw [dite_eq_right hy] }
        rw [← Fintype.prod_equiv eI.symm _ _ (fun _ => rfl), Fintype.prod_sum_type]
        have hS1 : (∏ a₁ : S, if eSum.symm (fun _ => false, σM) (eI.symm (Sum.inl a₁)) then
            z (eI.symm (Sum.inl a₁)) else 1) = 1 := by
          refine Finset.prod_eq_one fun x _ => ?_
          have hx : x.1 ∈ S := x.2
          simp [eI, eSum, hx]
        rw [hS1, one_mul]
        refine Finset.prod_congr rfl fun j _ => ?_
        have hj : j.1 ∉ S := j.2
        simp [eI, eSum, hj]
      · intro σS _ hne
        exact Finset.sum_eq_zero fun σM _ => by rw [hkill σS σM hne, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hcollapse]
    let flipM : (M → Bool) ≃ (M → Bool) :=
      { toFun := fun σ j => !(σ j)
        invFun := fun σ j => !(σ j)
        left_inv := fun σ => by ext j; simp
        right_inv := fun σ => by ext j; simp }
    rw [← Fintype.sum_equiv flipM _ _ (fun _ => rfl), Finset.mul_sum]
    refine Finset.sum_congr rfl fun σM _ => ?_
    have hc_eq : c (eSum.symm (fun _ => false, flipM σM)) = sliceTrueFinset S c σM := by
      rw [← hflip]
      dsimp [sliceTrueFinset]
      congr 1
      ext i
      by_cases hi : i ∈ S
      · simp [eSum, hi]
      · simp [eSum, hi, flipM]
    have hprod_eq : (∏ j : M, z j.1) * (∏ j : M, if σM j then (z j.1)⁻¹ else 1) =
        ∏ j : M, if flipM σM j then z j.1 else 1 := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      cases hσ : σM j
      · simp [flipM, hσ]
      · simp [flipM, hσ, mul_inv_cancel₀ (hM_ne j)]
    rw [hc_eq, ← hprod_eq, mul_left_comm]
  rw [heval]
  have hprod_ne : (∏ j : M, z j.1) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => hM_ne j
  have hext : ∀ j : M, 1 < ‖(z j.1)⁻¹‖ := fun j => by
    rw [norm_inv]
    exact (one_lt_inv₀ (norm_pos_iff.mpr (hM_ne j))).mpr (hz j.1)
  exact mul_ne_zero hprod_ne (hS_ly.2 _ hext)

theorem multivariate_leeYang_hopfield_both_sides {N : ℕ} {J : ℝ} (hJ : 0 ≤ J)
    {w : Fin N → ℝ} (hw : ∀ i, 0 ≤ w i) :
    (∀ z : Fin N → ℂ, (∀ i, 1 < ‖z i‖) → partitionFnDiag J w z ≠ 0) ∧
      (∀ z : Fin N → ℂ, (∀ i, ‖z i‖ < 1) → partitionFnDiag J w z ≠ 0) := by
  have hboth : ∀ z : Fin N → ℂ,
      partitionFnOffDiag J w z =
        evalMA (gibbsPairWeight (Finset.univ.filter (fun p : Fin N × Fin N => p.1 < p.2))
          (fun i j => J * w i * w j)) z := by
    intro z
    let s := Finset.univ.filter (fun p : Fin N × Fin N => p.1 < p.2)
    let K : Fin N → Fin N → ℝ := fun i j => J * w i * w j
    unfold partitionFnOffDiag evalMA gibbsPairWeight
    refine Finset.sum_congr rfl fun σ _ => ?_
    congr 1
    rw [hopfieldOffDiag_pairs_eq]
    have hprod : (∑ i : Fin N, ∑ j ∈ Finset.Ioi i, J * w i * w j * (spinVal (σ i) * spinVal (σ j))) =
        ∑ p ∈ s, (if σ p.1 = σ p.2 then K p.1 p.2 else -K p.1 p.2) := by
      let emb : ((_ : Fin N) × Fin N) ↪ Fin N × Fin N :=
        ⟨fun p => (p.1, p.2), fun p q h => by cases p; cases q; simp at h; rcases h with ⟨rfl, rfl⟩; rfl⟩
      have hs : s = (Finset.univ.sigma (fun i : Fin N => Finset.Ioi i)).map emb := by
        ext ⟨i, j⟩
        simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Finset.mem_sigma, Finset.mem_Ioi, emb, Function.Embedding.coeFn_mk]
        constructor
        · intro h; exact ⟨⟨i, j⟩, h, rfl⟩
        · rintro ⟨⟨a, b⟩, hab, h⟩; cases h; exact hab
      rw [hs, Finset.sum_map, Finset.sum_sigma]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      dsimp [K, emb]
      cases hσi : σ i <;> cases hσj : σ j <;> simp [spinVal, mul_assoc] <;> exact Or.inl rfl
    rw [hprod, Real.exp_sum, Complex.ofReal_prod]
  let s : Finset (Fin N × Fin N) := Finset.univ.filter (fun p => p.1 < p.2)
  let K : Fin N → Fin N → ℝ := fun i j => J * w i * w j
  have hly := multivariate_leeYang_exterior_finset s K
    (fun p hp => (Finset.mem_filter.mp hp).2.ne)
    (fun p hp => mul_nonneg (mul_nonneg hJ (hw p.1)) (hw p.2))
  have hflip : ∀ σ : Fin N → Bool,
      gibbsPairWeight s K (fun i => !(σ i)) = gibbsPairWeight s K σ := fun σ => by
    unfold gibbsPairWeight
    refine Finset.prod_congr rfl fun p _ => ?_
    cases h1 : σ p.1 <;> cases h2 : σ p.2 <;> simp [h1, h2]
  have hexp : ((Real.exp ((J / 2) * ∑ i : Fin N, w i ^ 2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · rw [partitionFn_diag_offDiag_normalization, hboth z]
    exact mul_ne_zero hexp (hly.2 z hz)
  · rw [partitionFn_diag_offDiag_normalization, hboth z]
    exact mul_ne_zero hexp (interior_leeYang_of_exterior_and_spinFlip _ hly hflip z hz)

end AsanoContractionAndMultivariateLeeYang

section CoherenceCayleyAndCriticalLine

def partitionPolyDiag {N : ℕ} (J : ℝ) (w : Fin N → ℝ) (z : ℂ) : ℂ :=
  partitionFnDiag J w (fun _ => z)

theorem univariate_leeYang_unit_circle {N : ℕ} {J : ℝ} (hJ : 0 ≤ J)
    {w : Fin N → ℝ} (hw : ∀ i, 0 ≤ w i) {z : ℂ}
    (hroot : partitionPolyDiag J w z = 0) :
    ‖z‖ = 1 := by
  have hboth := multivariate_leeYang_hopfield_both_sides hJ hw
  rcases lt_trichotomy ‖z‖ 1 with hlt | heq | hgt
  · exact absurd hroot (hboth.2 (fun _ => z) (fun _ => hlt))
  · exact heq
  · exact absurd hroot (hboth.1 (fun _ => z) (fun _ => hgt))

def cayleyToLine (z : ℂ) : ℂ :=
  (1 / 2 : ℂ) + (z - 1) / (z + 1)

theorem cayleyToLine_re (z : ℂ) :
    (cayleyToLine z).re = 1 / 2 + (Complex.normSq z - 1) / Complex.normSq (z + 1) := by
  unfold cayleyToLine
  have hhalf : ((1 / 2 : ℂ)).re = 1 / 2 := by norm_num
  rw [Complex.add_re, hhalf, Complex.div_re, Complex.normSq_apply z, Complex.normSq_apply (z + 1)]
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.one_re, Complex.one_im, sub_zero, add_zero]
  ring

theorem cayleyToLine_circle_iff_criticalLine {z : ℂ} (hz : z + 1 ≠ 0) :
    ‖z‖ = 1 ↔ (cayleyToLine z).re = 1 / 2 := by
  rw [cayleyToLine_re]
  have hpos : 0 < Complex.normSq (z + 1) := Complex.normSq_pos.mpr hz
  have hns : ‖z‖ = 1 ↔ Complex.normSq z = 1 := by
    rw [← normSq_eq_norm_sq]
    constructor
    · intro h; rw [h, one_pow]
    · intro h; nlinarith [norm_nonneg z]
  rw [hns]
  constructor
  · intro h1
    rw [h1, sub_self, zero_div, add_zero]
  · intro hre
    have hdiv : (Complex.normSq z - 1) / Complex.normSq (z + 1) = 0 := by linarith
    have hsub : Complex.normSq z - 1 = 0 := (div_eq_zero_iff.mp hdiv).resolve_right hpos.ne'
    linarith

def shiftedPrimeFugacity (p : ℝ) (s : ℂ) : ℂ :=
  Complex.exp (-(s - (1 / 2 : ℂ)) * (Real.log p : ℂ))

theorem shiftedPrimeFugacity_norm_eq_one_iff {p : ℝ} (hp : 1 < p) (s : ℂ) :
    ‖shiftedPrimeFugacity p s‖ = 1 ↔ s.re = 1 / 2 := by
  unfold shiftedPrimeFugacity
  rw [Complex.norm_exp]
  have hre : (-(s - (1 / 2 : ℂ)) * (Real.log p : ℂ)).re = -(s.re - 1 / 2) * Real.log p := by
    simp
  rw [hre, Real.exp_eq_one_iff, neg_mul, neg_eq_zero, mul_eq_zero]
  have hlog : Real.log p ≠ 0 := (Real.log_pos hp).ne'
  simp [hlog, sub_eq_zero]

structure RHFromLeeYangConvergence where
  xi : ℂ → ℂ
  limitFn : ℂ → ℂ
  xi_zero_iff : ∀ s : ℂ, xi s = 0 ↔ limitFn s = 0
  hurwitz_nonvanishing : ∀ s : ℂ, s.re ≠ 1 / 2 → limitFn s ≠ 0

def criticalPointRHModel : RHFromLeeYangConvergence where
  xi := fun s => s - (1 / 2 : ℂ)
  limitFn := fun s => s - (1 / 2 : ℂ)
  xi_zero_iff := fun _ => Iff.rfl
  hurwitz_nonvanishing := fun s hs h0 => by
    have hse : s = (1 / 2 : ℂ) := sub_eq_zero.mp h0
    apply hs
    rw [hse]
    simp

theorem conditional_rh_from_leeYang (H : RHFromLeeYangConvergence) :
    ∀ s : ℂ, H.xi s = 0 → s.re = 1 / 2 := by
  intro s hs
  by_contra hne
  exact H.hurwitz_nonvanishing s hne ((H.xi_zero_iff s).mp hs)

/-- Structural non-degeneracy inhabitant of `RHFromLeeYangConvergence`
    (trivial shifted-identity witness, not a claim about the Riemann zeta function). -/
def sampleRHConvergenceWitness : RHFromLeeYangConvergence where
  xi s := s - (1 / 2 : ℂ)
  limitFn s := s - (1 / 2 : ℂ)
  xi_zero_iff _ := Iff.rfl
  hurwitz_nonvanishing s hne h0 := by
    have hs : s = (1 / 2 : ℂ) := sub_eq_zero.mp h0
    apply hne
    rw [hs]
    norm_num

end CoherenceCayleyAndCriticalLine

section FiniteThermodynamicsAndCramerLDP

def finiteZ {N : ℕ} (J : ℝ) (w : Fin N → ℝ) (M : (Fin N → Bool) → ℝ) (θ : ℝ) : ℝ :=
  ∑ σ : Fin N → Bool, Real.exp (-hopfieldDiagHam J w σ + θ * M σ)

theorem finiteZ_pos {N : ℕ} (J : ℝ) (w : Fin N → ℝ) (M : (Fin N → Bool) → ℝ) (θ : ℝ) :
    0 < finiteZ J w M θ := by
  unfold finiteZ
  refine Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨fun _ => false, Finset.mem_univ _⟩

def finiteLogMGF {N : ℕ} (J : ℝ) (w : Fin N → ℝ) (M : (Fin N → Bool) → ℝ) (θ : ℝ) : ℝ :=
  Real.log (finiteZ J w M θ) - Real.log (finiteZ J w M 0)

def tiltedMean {N : ℕ} (J : ℝ) (w : Fin N → ℝ) (M : (Fin N → Bool) → ℝ) (θ : ℝ) : ℝ :=
  (∑ σ : Fin N → Bool, M σ * Real.exp (-hopfieldDiagHam J w σ + θ * M σ)) / finiteZ J w M θ

def tiltedSecondMoment {N : ℕ} (J : ℝ) (w : Fin N → ℝ) (M : (Fin N → Bool) → ℝ) (θ : ℝ) : ℝ :=
  (∑ σ : Fin N → Bool, M σ ^ 2 * Real.exp (-hopfieldDiagHam J w σ + θ * M σ)) / finiteZ J w M θ

theorem finiteLogMGF_hasDerivAt {N : ℕ} (J : ℝ) (w : Fin N → ℝ) (M : (Fin N → Bool) → ℝ) (θ : ℝ) :
    HasDerivAt (finiteLogMGF J w M) (tiltedMean J w M θ) θ := by
  have hZ : HasDerivAt (finiteZ J w M)
      (∑ σ : Fin N → Bool, M σ * Real.exp (-hopfieldDiagHam J w σ + θ * M σ)) θ := by
    unfold finiteZ
    have hterm : ∀ σ : Fin N → Bool,
        HasDerivAt (fun t => Real.exp (-hopfieldDiagHam J w σ + t * M σ))
          (M σ * Real.exp (-hopfieldDiagHam J w σ + θ * M σ)) θ := by
      intro σ
      have hlin : HasDerivAt (fun t => -hopfieldDiagHam J w σ + t * M σ) (M σ) θ := by
        simpa using (hasDerivAt_id θ |>.mul_const (M σ)).const_add (-hopfieldDiagHam J w σ)
      simpa [mul_comm] using hlin.exp
    simpa using HasDerivAt.fun_sum fun σ _ => hterm σ
  have hlog := hZ.log (finiteZ_pos J w M θ).ne'
  have hsub := hlog.sub_const (Real.log (finiteZ J w M 0))
  change HasDerivAt (fun t => Real.log (finiteZ J w M t) - Real.log (finiteZ J w M 0))
    ((∑ σ : Fin N → Bool, M σ * Real.exp (-hopfieldDiagHam J w σ + θ * M σ)) / finiteZ J w M θ) θ
  simpa [div_eq_mul_inv, mul_comm] using hsub

theorem tiltedVar_nonneg {N : ℕ} (J : ℝ) (w : Fin N → ℝ) (M : (Fin N → Bool) → ℝ) (θ : ℝ) :
    0 ≤ tiltedSecondMoment J w M θ - (tiltedMean J w M θ) ^ 2 := by
  let Z := finiteZ J w M θ
  have hZ : 0 < Z := finiteZ_pos J w M θ
  let μ := tiltedMean J w M θ
  have hvar : (∑ σ : Fin N → Bool, (M σ - μ) ^ 2 * Real.exp (-hopfieldDiagHam J w σ + θ * M σ)) / Z =
      tiltedSecondMoment J w M θ - μ ^ 2 := by
    have hexp : ∀ σ : Fin N → Bool,
        (M σ - μ) ^ 2 * Real.exp (-hopfieldDiagHam J w σ + θ * M σ) =
          M σ ^ 2 * Real.exp (-hopfieldDiagHam J w σ + θ * M σ) -
            2 * μ * (M σ * Real.exp (-hopfieldDiagHam J w σ + θ * M σ)) +
            μ ^ 2 * Real.exp (-hopfieldDiagHam J w σ + θ * M σ) := fun σ => by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hZeq : (∑ σ : Fin N → Bool, Real.exp (-hopfieldDiagHam J w σ + θ * M σ)) = Z := rfl
    have hMeq : (∑ σ : Fin N → Bool, M σ * Real.exp (-hopfieldDiagHam J w σ + θ * M σ)) = μ * Z := by
      dsimp [μ, tiltedMean, Z]
      rw [div_mul_cancel₀ _ hZ.ne']
    rw [hZeq, hMeq]
    unfold tiltedSecondMoment
    have hZ0 : Z ≠ 0 := hZ.ne'
    change (∑ σ, M σ ^ 2 * Real.exp (-hopfieldDiagHam J w σ + θ * M σ) - 2 * μ * (μ * Z) + μ ^ 2 * Z) / Z =
      (∑ σ, M σ ^ 2 * Real.exp (-hopfieldDiagHam J w σ + θ * M σ)) / Z - μ ^ 2
    field_simp [hZ0]
    have hcomm : (∑ x, M x ^ 2 * Real.exp (-hopfieldDiagHam J w x + M x * θ)) =
        ∑ x, M x ^ 2 * Real.exp (-hopfieldDiagHam J w x + θ * M x) :=
      Finset.sum_congr rfl fun x _ => by rw [mul_comm (M x) θ]
    rw [hcomm]; ring
  rw [← hvar]
  exact div_nonneg (Finset.sum_nonneg fun σ _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) hZ.le

def finiteGridCramerRate {N : ℕ} (G : Finset ℝ) (hG : G.Nonempty) (J : ℝ) (w : Fin N → ℝ)
    (M : (Fin N → Bool) → ℝ) (x : ℝ) : ℝ :=
  G.sup' hG fun θ => θ * x - finiteLogMGF J w M θ

def gibbsProb {N : ℕ} (J : ℝ) (w : Fin N → ℝ) (M : (Fin N → Bool) → ℝ) (σ : Fin N → Bool) : ℝ :=
  Real.exp (-hopfieldDiagHam J w σ) / finiteZ J w M 0

theorem gibbsProb_nonneg {N : ℕ} (J : ℝ) (w : Fin N → ℝ) (M : (Fin N → Bool) → ℝ)
    (σ : Fin N → Bool) :
    0 ≤ gibbsProb J w M σ :=
  div_nonneg (Real.exp_pos _).le (finiteZ_pos J w M 0).le

theorem sum_gibbsProb_eq_one {N : ℕ} (J : ℝ) (w : Fin N → ℝ) (M : (Fin N → Bool) → ℝ) :
    ∑ σ : Fin N → Bool, gibbsProb J w M σ = 1 := by
  unfold gibbsProb
  rw [← Finset.sum_div]
  have hZ : (∑ σ : Fin N → Bool, Real.exp (-hopfieldDiagHam J w σ)) = finiteZ J w M 0 := by
    unfold finiteZ
    simp
  rw [hZ, div_self (finiteZ_pos J w M 0).ne']

theorem gibbs_tail_le_exp_neg_legendre {N : ℕ} (J : ℝ) (w : Fin N → ℝ)
    (M : (Fin N → Bool) → ℝ) (x θ : ℝ) (hθ : 0 ≤ θ) :
    ∑ σ ∈ Finset.univ.filter (fun σ => x ≤ M σ), gibbsProb J w M σ ≤
      Real.exp (-(θ * x - finiteLogMGF J w M θ)) := by
  have hZ0 : 0 < finiteZ J w M 0 := finiteZ_pos J w M 0
  have hZθ : 0 < finiteZ J w M θ := finiteZ_pos J w M θ
  have hmarkov :
      Real.exp (θ * x) * ∑ σ ∈ Finset.univ.filter (fun σ => x ≤ M σ),
          Real.exp (-hopfieldDiagHam J w σ) ≤ finiteZ J w M θ := by
    rw [Finset.mul_sum]
    calc ∑ σ ∈ Finset.univ.filter (fun σ => x ≤ M σ),
            Real.exp (θ * x) * Real.exp (-hopfieldDiagHam J w σ)
        ≤ ∑ σ ∈ Finset.univ.filter (fun σ => x ≤ M σ),
            Real.exp (-hopfieldDiagHam J w σ + θ * M σ) := by
          refine Finset.sum_le_sum fun σ hσ => ?_
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          have hxM : x ≤ M σ := (Finset.mem_filter.mp hσ).2
          have hmul : θ * x ≤ θ * M σ := mul_le_mul_of_nonneg_left hxM hθ
          linarith
      _ ≤ ∑ σ : Fin N → Bool, Real.exp (-hopfieldDiagHam J w σ + θ * M σ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => (Real.exp_pos _).le)
  have hsum_eq :
      ∑ σ ∈ Finset.univ.filter (fun σ => x ≤ M σ), gibbsProb J w M σ =
        (∑ σ ∈ Finset.univ.filter (fun σ => x ≤ M σ), Real.exp (-hopfieldDiagHam J w σ)) /
          finiteZ J w M 0 := by
    unfold gibbsProb
    rw [Finset.sum_div]
  rw [hsum_eq]
  have hstep :
      (∑ σ ∈ Finset.univ.filter (fun σ => x ≤ M σ), Real.exp (-hopfieldDiagHam J w σ)) ≤
        finiteZ J w M θ * Real.exp (-(θ * x)) := by
    calc (∑ σ ∈ Finset.univ.filter (fun σ => x ≤ M σ), Real.exp (-hopfieldDiagHam J w σ))
        = (Real.exp (θ * x) * ∑ σ ∈ Finset.univ.filter (fun σ => x ≤ M σ),
              Real.exp (-hopfieldDiagHam J w σ)) * Real.exp (-(θ * x)) := by
          rw [mul_comm (Real.exp (θ * x)), mul_assoc, ← Real.exp_add, add_neg_cancel,
            Real.exp_zero, mul_one]
      _ ≤ finiteZ J w M θ * Real.exp (-(θ * x)) :=
          mul_le_mul_of_nonneg_right hmarkov (Real.exp_pos _).le
  calc (∑ σ ∈ Finset.univ.filter (fun σ => x ≤ M σ), Real.exp (-hopfieldDiagHam J w σ)) /
          finiteZ J w M 0
      ≤ (finiteZ J w M θ * Real.exp (-(θ * x))) / finiteZ J w M 0 :=
        div_le_div_of_nonneg_right hstep hZ0.le
    _ = (finiteZ J w M θ / finiteZ J w M 0) * Real.exp (-(θ * x)) := by ring
    _ = Real.exp (Real.log (finiteZ J w M θ) - Real.log (finiteZ J w M 0)) *
          Real.exp (-(θ * x)) := by
        rw [Real.exp_sub, Real.exp_log hZθ, Real.exp_log hZ0]
    _ = Real.exp (-(θ * x - finiteLogMGF J w M θ)) := by
        rw [finiteLogMGF, ← Real.exp_add]; congr 1; ring

theorem gibbs_tail_le_exp_neg_cramerRate {N : ℕ} (G : Finset ℝ) (hG : G.Nonempty)
    (hG_nn : ∀ θ ∈ G, 0 ≤ θ) (J : ℝ) (w : Fin N → ℝ) (M : (Fin N → Bool) → ℝ) (x : ℝ) :
    ∑ σ ∈ Finset.univ.filter (fun σ => x ≤ M σ), gibbsProb J w M σ ≤
      Real.exp (-finiteGridCramerRate G hG J w M x) := by
  obtain ⟨θ₀, hθ₀, hmax⟩ :=
    Finset.exists_mem_eq_sup' hG (fun θ => θ * x - finiteLogMGF J w M θ)
  rw [finiteGridCramerRate, hmax]
  exact gibbs_tail_le_exp_neg_legendre J w M x θ₀ (hG_nn θ₀ hθ₀)

end FiniteThermodynamicsAndCramerLDP

section LogCFTJordanCellAndKMSFlow

def plyMatE01 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
def plyMatE10 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]

theorem plyMat2_noncomm : plyMatE01 * plyMatE10 ≠ plyMatE10 * plyMatE01 := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp [plyMatE01, plyMatE10, Matrix.mul_apply, Fin.sum_univ_two] at h00

def logJordanNilpotent : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]

@[simp]
theorem logJordanNilpotent_sq : logJordanNilpotent * logJordanNilpotent = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [logJordanNilpotent, Matrix.mul_apply, Fin.sum_univ_two]

def unipotentFlow (t : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  1 + t • logJordanNilpotent

theorem unipotentFlow_zero : unipotentFlow 0 = 1 := by
  simp [unipotentFlow]

theorem unipotentFlow_add (s t : ℂ) :
    unipotentFlow (s + t) = unipotentFlow s * unipotentFlow t := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [unipotentFlow, logJordanNilpotent, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

def jordanFlow (Δ t : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Complex.exp (t * Δ) • unipotentFlow t

theorem jordanFlow_add (Δ s t : ℂ) :
    jordanFlow Δ (s + t) = jordanFlow Δ s * jordanFlow Δ t := by
  unfold jordanFlow
  rw [add_mul, Complex.exp_add, unipotentFlow_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

section JordanFlowExp

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

theorem jordanFlow_eq_exp (Δ t : ℂ) :
    jordanFlow Δ t = NormedSpace.exp (t • (Δ • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      logJordanNilpotent)) := by
  have hcomm : Commute ((t * Δ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) (t • logJordanNilpotent) := by
    unfold Commute SemiconjBy
    rw [Matrix.smul_mul, one_mul, Matrix.mul_smul, mul_one, smul_comm]
  have hsplit :
      t • (Δ • (1 : Matrix (Fin 2) (Fin 2) ℂ) + logJordanNilpotent) =
        (t * Δ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + t • logJordanNilpotent := by
    rw [smul_add, smul_smul]
  rw [hsplit]
  have hexp_add :
      NormedSpace.exp ((t * Δ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + t • logJordanNilpotent) =
        NormedSpace.exp ((t * Δ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
          NormedSpace.exp (t • logJordanNilpotent) :=
    Matrix.exp_add_of_commute _ _ hcomm
  rw [hexp_add]
  have hexp_scalar :
      NormedSpace.exp ((t * Δ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
        Complex.exp (t * Δ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    have hdiag : (t * Δ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
        Matrix.diagonal (fun _ => t * Δ) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hdiag, Matrix.exp_diagonal]
    ext i j; by_cases hij : i = j <;> simp [hij, Pi.exp_def, Complex.exp_eq_exp_ℂ]
  have hexp_nilp :
      NormedSpace.exp (t • logJordanNilpotent) = unipotentFlow t := by
    have hsq : (t • logJordanNilpotent) ^ 2 = 0 := by
      rw [sq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, logJordanNilpotent_sq, smul_zero]
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
    dsimp only
    have hterm : ∀ n : ℕ, 2 ≤ n → ((Nat.factorial n : ℂ)⁻¹ • (t • logJordanNilpotent) ^ n) = 0 := by
      intro n hn
      have hpow : (t • logJordanNilpotent) ^ n = 0 := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
        rw [pow_add, hsq, zero_mul]
      rw [hpow, smul_zero]
    rw [tsum_eq_sum (s := Finset.range 2)]
    · simp [Finset.sum_range_succ, unipotentFlow]
    · intro n hn
      simp only [Finset.mem_range, not_lt] at hn
      exact hterm n hn
  rw [hexp_scalar, hexp_nilp, Matrix.smul_mul, one_mul, jordanFlow]

end JordanFlowExp

structure KMSFlowDatum where
  U : ℝ → Matrix (Fin 2) (Fin 2) ℂ
  ρ : Matrix (Fin 2) (Fin 2) ℂ
  hU_zero : U 0 = 1
  hU_add : ∀ s t : ℝ, U (s + t) = U s * U t
  hρ_comm : ∀ t : ℝ, ρ * U t = U t * ρ

def sampleKMSFlowDatum : KMSFlowDatum where
  U t := unipotentFlow (t : ℂ)
  ρ := (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  hU_zero := by simp [unipotentFlow_zero]
  hU_add s t := by push_cast; exact unipotentFlow_add (s : ℂ) (t : ℂ)
  hρ_comm t := by simp

def KMSFlowDatum.flow (d : KMSFlowDatum) (t : ℝ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  d.U t * A * d.U (-t)

def KMSFlowDatum.readout (d : KMSFlowDatum) (A : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  (d.ρ * A).trace

theorem KMSFlowDatum.readout_flow_invariant (d : KMSFlowDatum) (t : ℝ)
    (A : Matrix (Fin 2) (Fin 2) ℂ) :
    d.readout (d.flow t A) = d.readout A := by
  unfold KMSFlowDatum.readout KMSFlowDatum.flow
  rw [show d.ρ * (d.U t * A * d.U (-t)) = (d.ρ * d.U t) * (A * d.U (-t)) by
        simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm,
      show A * d.U (-t) * (d.ρ * d.U t) = A * (d.U (-t) * (d.U t * d.ρ)) by
        rw [d.hρ_comm t]; simp only [Matrix.mul_assoc],
      show d.U (-t) * (d.U t * d.ρ) = (d.U (-t) * d.U t) * d.ρ by
        simp only [Matrix.mul_assoc],
      ← d.hU_add (-t) t, neg_add_cancel, d.hU_zero, one_mul,
      Matrix.trace_mul_comm]

theorem KMSFlowDatum.twoPoint_stationarity (d : KMSFlowDatum) (s t : ℝ)
    (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    d.readout (d.flow (s + t) A * d.flow t B) = d.readout (d.flow s A * B) := by
  have hflow_mul : d.flow (s + t) A * d.flow t B = d.flow t (d.flow s A * B) := by
    unfold KMSFlowDatum.flow
    rw [show d.U (s + t) = d.U t * d.U s by rw [add_comm, d.hU_add],
        show d.U (-(s + t)) = d.U (-s) * d.U (-t) by
          rw [show -(s + t) = (-s) + (-t) by ring, d.hU_add]]
    simp only [Matrix.mul_assoc]
    have hmid : d.U (-t) * (d.U t * (B * d.U (-t))) = B * d.U (-t) := by
      rw [← Matrix.mul_assoc (d.U (-t)) (d.U t), ← d.hU_add (-t) t, neg_add_cancel,
        d.hU_zero, one_mul]
    rw [hmid]
  rw [hflow_mul, d.readout_flow_invariant]

end LogCFTJordanCellAndKMSFlow

end PrimeLeeYangAsanoLogCFT
