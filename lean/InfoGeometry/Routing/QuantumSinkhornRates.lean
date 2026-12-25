/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Routing.RectangularLogSinkhorn
import InfoGeometry.Routing.SinkhornContraction
import InfoGeometry.Quantum.KrausSinkhorn

/-!
# From Kraus marginals to quantitative log-domain Sinkhorn convergence

The geometric estimate concerns the right potential modulo additive
constants. The fixed point comes from positive rectangular scaling
existence, so this estimate does not require an extra fixed-point hypothesis.
-/
noncomputable section
open Filter
open scoped Topology
namespace InfoGeometry.Routing.RectangularLogSinkhorn
open InfoGeometry.Physics.AmariSinkhornAlternatingProjections
open InfoGeometry.Quantum.KrausSinkhorn
open InfoGeometry.Routing.SinkhornContraction

variable {I J : Type*} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
variable {ε : ℝ} {a : I → ℝ} {b : J → ℝ}

/-- Exponentiating a potential gives the positive scaling vector. -/
def factors (ε : ℝ) (f : I → ℝ) (i : I) : ℝ := Real.exp (f i / ε)

/-- The two ordered Kraus congruences implement precisely the two log steps.
Each equality refers to the corresponding intermediate family. -/
theorem kraus_log_sweep [DecidableEq I] [DecidableEq J]
    (he : 0 < ε) (S : TransportPlan I J) (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j)
    (g : J → ℝ) :
    let A := transition (Matrix.of (gibbs ε S))
    let f := logStep ε S a g
    let g' := logStep ε (fun j i => S i j) b f
    push (reweight A (root (factors ε f)) (root (factors ε g))) 1 = Matrix.diagonal a ∧
    pull (reweight A (root (factors ε f)) (root (factors ε g'))) 1 = Matrix.diagonal b := by
  let K : Matrix I J ℝ := Matrix.of (gibbs ε S)
  let f := logStep ε S a g
  let g' := logStep ε (fun j i => S i j) b f
  have hK : ∀ i j, 0 < gibbs ε S i j := fun _ _ => Real.exp_pos _
  have hK' : ∀ i j, 0 ≤ K i j := fun i j => (hK i j).le
  have hf_pos : ∀ i, 0 < factors ε f i := fun _ => Real.exp_pos _
  have hg_pos : ∀ j, 0 < factors ε g j := fun _ => Real.exp_pos _
  have hg'_pos : ∀ j, 0 < factors ε g' j := fun _ => Real.exp_pos _
  have hrow_ne : ∀ i, (∑ j, K i j * factors ε g j) ≠ 0 := by
    intro i
    simpa only [K, Matrix.of_apply, mass] using (mass_pos hK hg_pos i).ne'
  have hcol_ne : ∀ j, (∑ i, K i j * factors ε f i) ≠ 0 := by
    intro j
    simpa only [K, Matrix.of_apply, mass] using (mass_pos (fun j i => hK i j) hf_pos j).ne'
  have hrow_eq : ∀ i, factors ε f i = a i / ∑ j, K i j * factors ε g j := by
    intro i
    simpa only [K, f, Matrix.of_apply, factors] using exp_logStep he S ha g i
  have hcol_eq : ∀ j, factors ε g' j = b j / ∑ i, K i j * factors ε f i := by
    intro j
    simpa only [K, f, g', Matrix.of_apply, factors, gibbs] using
      exp_logStep he (fun j i => S i j) hb f j
  exact ⟨(row_update_iff K (factors ε f) (factors ε g) a hK' (fun i => (hf_pos i).le)
      (fun j => (hg_pos j).le) hrow_ne).mpr hrow_eq,
    (col_update_iff K (factors ε f) (factors ε g') b hK' (fun i => (hf_pos i).le)
      (fun j => (hg'_pos j).le) hcol_ne).mpr hcol_eq⟩

theorem right_factors_eq_sweeps (he : 0 < ε) (S : TransportPlan I J)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (n : ℕ) :
    factors ε (potentials ε S a b n).2 = (sweep (gibbs ε S) a b)^[n] 1 := by
  induction n with
  | zero => funext j; simp [potentials, factors]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih, potentials]
    let g := (potentials ε S a b n).2
    have hf : factors ε (logStep ε S a g) = step (gibbs ε S) a (factors ε g) :=
      funext (exp_logStep he S ha g)
    unfold sweep
    rw [← hf]
    exact funext (exp_logStep he (fun j i => S i j) hb (logStep ε S a g))

/-- A data-dependent global linear rate for the actual right log potentials
in Hilbert distance, with full-log normalization. -/
theorem right_geometric (he : 0 < ε) (S : TransportPlan I J)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hm : ∑ i, a i = ∑ j, b j) :
    let K := gibbs ε S
    0 < rate K ∧ rate K < 1 ∧
      ∃ v : J → ℝ, (∀ j, 0 < v j) ∧ sweep K a b v = v ∧
        ∀ n : ℕ, hilbertDist (factors ε (potentials ε S a b n).2) v ≤
          rate K ^ n * hilbertDist 1 v := by
  let K := gibbs ε S
  have hK : ∀ i j, 0 < K i j := fun _ _ => Real.exp_pos _
  obtain ⟨u, v, hu, hv, hr, hc, _⟩ := exists_sinkhorn_limit K a b hK ha hb hm
  have hu' : step K a v = u := by
    funext i
    apply (div_eq_iff (mass_pos hK hv i).ne').mpr
    rw [← hr i, mass, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
  have hfix : sweep K a b v = v := by
    unfold sweep
    rw [hu']
    funext j
    apply (div_eq_iff (mass_pos (fun j i => hK i j) hu j).ne').mpr
    rw [← hc j, mass, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  refine ⟨rate_pos hK, rate_lt_one hK, v, hv, hfix, fun n => ?_⟩
  rw [right_factors_eq_sweeps he S ha hb]
  have h := sweep_geometric hK ha hb (x := 1) (fun _ => zero_lt_one) hv n
  rwa [Function.iterate_fixed hfix n] at h

end InfoGeometry.Routing.RectangularLogSinkhorn
