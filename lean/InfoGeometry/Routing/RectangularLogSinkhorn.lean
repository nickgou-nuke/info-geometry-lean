/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Physics.SinkhornPositiveConvergence
import Mathlib.Analysis.Convex.DoublyStochasticMatrix
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Rectangular, trace-weighted log-domain Sinkhorn

Scores are similarities. The Gibbs kernel is exp(S / ε). The two updates
use the same normalizer with opposite orientations of the score array.
Only the most recently imposed marginal is guaranteed after a half step.
-/
noncomputable section
open Filter
open scoped Topology
namespace InfoGeometry.Routing.RectangularLogSinkhorn
open InfoGeometry.Physics.AmariSinkhornAlternatingProjections

variable {I J D : Type*} [Fintype I] [Fintype J]

def transportPolytope (a : I → ℝ) (b : J → ℝ) : Set (TransportPlan I J) :=
  {P | (∀ i j, 0 ≤ P i j) ∧ (∀ i, rowMass P i = a i) ∧ ∀ j, colMass P j = b j}

theorem mass_eq {a : I → ℝ} {b : J → ℝ} {P : TransportPlan I J}
    (h : P ∈ transportPolytope a b) : ∑ i, a i = ∑ j, b j := by
  simp_rw [← h.2.1, ← h.2.2, rowMass, colMass]
  exact Finset.sum_comm

theorem unit_marginals_force_square {P : TransportPlan I J}
    (h : P ∈ transportPolytope (fun _ => 1) (fun _ => 1)) :
    Fintype.card I = Fintype.card J := by
  simpa using mass_eq h

theorem unit_iff_doublyStochastic [DecidableEq I] (P : Matrix I I ℝ) :
    (fun i j => P i j) ∈ transportPolytope (fun _ => 1) (fun _ => 1) ↔
      P ∈ doublyStochastic ℝ I :=
  (mem_doublyStochastic_iff_sum (M := P)).symm

theorem convex_transportPolytope (a : I → ℝ) (b : J → ℝ) :
    Convex ℝ (transportPolytope a b) := by
  intro P hP Q hQ u v hu hv huv
  refine ⟨fun i j => add_nonneg (mul_nonneg hu (hP.1 i j)) (mul_nonneg hv (hQ.1 i j)), ?_, ?_⟩
  · intro i
    change ∑ j, (u * P i j + v * Q i j) = a i
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      show ∑ j, P i j = a i from hP.2.1 i, show ∑ j, Q i j = a i from hQ.2.1 i,
      ← add_mul, huv, one_mul]
  · intro j
    change ∑ i, (u * P i j + v * Q i j) = b j
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      show ∑ i, P i j = b j from hP.2.2 j, show ∑ i, Q i j = b j from hQ.2.2 j,
      ← add_mul, huv, one_mul]

theorem compact_transportPolytope (a : I → ℝ) (b : J → ℝ) :
    IsCompact (transportPolytope a b) := by
  let upper : TransportPlan I J := fun i _ => a i
  have hc : IsClosed (transportPolytope a b) := by
    unfold transportPolytope
    simp only [Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_le continuous_const ((continuous_apply j).comp (continuous_apply i))).inter
        (IsClosed.inter
          (isClosed_iInter fun i => isClosed_eq (continuous_rowMass (J := J) i)
            (continuous_const : Continuous fun _ : TransportPlan I J => a i))
          (isClosed_iInter fun j => isClosed_eq (continuous_colMass (I := I) j)
            (continuous_const : Continuous fun _ : TransportPlan I J => b j)))
  refine (isCompact_Icc (a := (0 : TransportPlan I J)) (b := upper)).of_isClosed_subset hc ?_
  intro P hP
  refine ⟨hP.1, fun i j => ?_⟩
  change P i j ≤ a i
  rw [← hP.2.1 i]
  exact Finset.single_le_sum (f := P i) (fun k _ => hP.1 i k) (Finset.mem_univ j)

/-- Conditional weights are a stochastic kernel, with output law b under input law a. -/
theorem conditional_laws {a : I → ℝ} {b : J → ℝ} {P : TransportPlan I J}
    (h : P ∈ transportPolytope a b) (ha : ∀ i, 0 < a i) :
    (∀ i, ∑ j, P i j / a i = 1) ∧ (∀ j, ∑ i, a i * (P i j / a i) = b j) := by
  constructor
  · intro i
    rw [← Finset.sum_div, show ∑ j, P i j = a i from h.2.1 i, div_self (ha i).ne']
  · intro j
    rw [← h.2.2 j, colMass]
    exact Finset.sum_congr rfl fun i _ => mul_div_cancel₀ (P i j) (ha i).ne'

def gibbs (ε : ℝ) (S : TransportPlan I J) : TransportPlan I J :=
  fun i j => Real.exp (S i j / ε)

def logStep (ε : ℝ) (S : TransportPlan I J) (a : I → ℝ) (g : J → ℝ) : I → ℝ :=
  fun i => ε * Real.log (a i) - ε * Real.log (∑ j, Real.exp ((S i j + g j) / ε))

def plan (ε : ℝ) (S : TransportPlan I J) (f : I → ℝ) (g : J → ℝ) : TransportPlan I J :=
  fun i j => Real.exp ((S i j + f i + g j) / ε)

def potentials (ε : ℝ) (S : TransportPlan I J) (a : I → ℝ) (b : J → ℝ) :
    ℕ → (I → ℝ) × (J → ℝ)
  | 0 => (0, 0)
  | n + 1 =>
    let f := logStep ε S a (potentials ε S a b n).2
    (f, logStep ε (fun j i => S i j) b f)

def iteratePlan (ε : ℝ) (S : TransportPlan I J) (a : I → ℝ) (b : J → ℝ) (n : ℕ) :=
  plan ε S (potentials ε S a b n).1 (potentials ε S a b n).2

variable {ε : ℝ} {a : I → ℝ} {b : J → ℝ}

theorem exp_logStep [Nonempty J] (he : 0 < ε) (S : TransportPlan I J)
    (ha : ∀ i, 0 < a i) (g : J → ℝ) (i : I) :
    Real.exp (logStep ε S a g i / ε) =
      a i / ∑ j, gibbs ε S i j * Real.exp (g j / ε) := by
  have hz : 0 < ∑ j, Real.exp ((S i j + g j) / ε) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  rw [logStep, ← mul_sub, mul_div_cancel_left₀ _ he.ne', Real.exp_sub,
    Real.exp_log (ha i), Real.exp_log hz]
  simp only [add_div, Real.exp_add, gibbs]

theorem row_logStep [Nonempty J] (he : 0 < ε) (S : TransportPlan I J)
    (ha : ∀ i, 0 < a i) (f : I → ℝ) (g : J → ℝ) :
    plan ε S (logStep ε S a g) g = sinkhornRowUpdate (plan ε S f g) a := by
  funext i j
  have hz : 0 < ∑ k, gibbs ε S i k * Real.exp (g k / ε) :=
    Finset.sum_pos (fun _ _ => mul_pos (Real.exp_pos _) (Real.exp_pos _)) Finset.univ_nonempty
  have hf (u : I → ℝ) (k : J) : plan ε S u g i k =
      Real.exp (u i / ε) * (gibbs ε S i k * Real.exp (g k / ε)) := by
    simp only [plan, gibbs, add_div, Real.exp_add]
    ring
  unfold sinkhornRowUpdate
  simp_rw [hf, exp_logStep he S ha, ← Finset.mul_sum]
  field_simp [hz.ne', (Real.exp_pos (f i / ε)).ne']

theorem col_logStep [Nonempty I] (he : 0 < ε) (S : TransportPlan I J)
    (hb : ∀ j, 0 < b j) (f : I → ℝ) (g : J → ℝ) :
    plan ε S f (logStep ε (fun j i => S i j) b f) = sinkhornColUpdate (plan ε S f g) b := by
  funext i j
  have h := congrFun (congrFun (row_logStep he (fun j i => S i j) hb g f) j) i
  simpa only [plan, sinkhornRowUpdate, sinkhornColUpdate, add_right_comm] using h

variable [Nonempty I] [Nonempty J]

theorem iteratePlan_eq (he : 0 < ε) (S : TransportPlan I J)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (n : ℕ) :
    iteratePlan ε S a b n = sinkhornIterates (gibbs ε S) a b n := by
  induction n with
  | zero => funext i j; simp [iteratePlan, potentials, plan, gibbs]
  | succ n ih =>
    rw [sinkhornIterates_succ, ← ih, iteratePlan, potentials]
    exact (col_logStep he S hb _ (potentials ε S a b n).2).trans
      (congrArg (fun P => sinkhornColUpdate P b)
        (row_logStep he S ha (potentials ε S a b n).1 (potentials ε S a b n).2))

theorem converges_to_KL_projection (he : 0 < ε) (S : TransportPlan I J)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hm : ∑ i, a i = ∑ j, b j) :
    ∃ Q ∈ transportPolytope a b, (∀ i j, 0 < Q i j) ∧
      Tendsto (iteratePlan ε S a b) atTop (𝓝 Q) ∧
      ∀ P ∈ transportPolytope a b,
        matrixKL P (gibbs ε S) = matrixKL P Q + matrixKL Q (gibbs ε S) ∧
        matrixKL Q (gibbs ε S) ≤ matrixKL P (gibbs ε S) ∧
        (matrixKL P (gibbs ε S) = matrixKL Q (gibbs ε S) ↔ P = Q) := by
  obtain ⟨Q, hQ, hr, hc, ht, hmin⟩ := exists_unique_sinkhorn_KL_projection
    (gibbs ε S) a b (fun _ _ => Real.exp_pos _) ha hb hm
  refine ⟨Q, ⟨fun i j => (hQ i j).le, hr, hc⟩, hQ, ?_,
    fun P hP => hmin P hP.1 hP.2.1 hP.2.2⟩
  rw [show iteratePlan ε S a b = sinkhornIterates (gibbs ε S) a b from
    funext (iteratePlan_eq he S ha hb)]
  exact ht

def traceLaw [Fintype D] (ρ : I → Matrix D D ℝ) (i : I) : ℝ :=
  (ρ i).trace / ∑ k, (ρ k).trace

theorem traceLaw_spec [Fintype D] (ρ : I → Matrix D D ℝ)
    (h : ∀ i, 0 < (ρ i).trace) :
    (∀ i, 0 < traceLaw ρ i) ∧ ∑ i, traceLaw ρ i = 1 := by
  have hz := Finset.sum_pos (fun i _ => h i) Finset.univ_nonempty
  refine ⟨fun i => div_pos (h i) hz, ?_⟩
  unfold traceLaw
  rw [← Finset.sum_div, div_self hz.ne']

end InfoGeometry.Routing.RectangularLogSinkhorn
