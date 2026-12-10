/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Physics.ElementaryKraus
import InfoGeometry.Physics.TransportPolytope

/-!
# Log-domain Sinkhorn with trace marginals

The dual variables are dimensionless. For scores S and temperature ε > 0
use s = S / ε. The energy potentials in the dual problem are ε f and ε g.
Each sweep updates f first, then uses the new f when updating g.
-/

noncomputable section
open scoped BigOperators Topology
open Filter
namespace InfoGeometry.Physics.AmariSinkhornAlternatingProjections

variable {I J : Type*} [Fintype I] [Fintype J]

/-- One dimensionless potential with a prescribed, possibly nonunit, mass. -/
def logGain (m : ℝ) (x : J → ℝ) : ℝ :=
  Real.log m - Real.log (∑ j, Real.exp (x j))

theorem exp_logGain [Nonempty J] (m : ℝ) (hm : 0 < m) (x : J → ℝ) :
    Real.exp (logGain m x) = m / ∑ j, Real.exp (x j) := by
  have hz : 0 < ∑ j, Real.exp (x j) :=
    Finset.sum_pos (fun j _ => Real.exp_pos _) Finset.univ_nonempty
  rw [logGain, Real.exp_sub, Real.exp_log hm, Real.exp_log hz]

/-- Updating the potential absorbs the entire old scale on the same axis. -/
theorem logGain_replaces_scale [Nonempty J] (m : ℝ) (hm : 0 < m) (x : J → ℝ)
    (old : ℝ) (j : J) :
    Real.exp (x j + logGain m x) =
      (m / ∑ k, Real.exp (x k + old)) * Real.exp (x j + old) := by
  have hz : 0 < ∑ k, Real.exp (x k) :=
    Finset.sum_pos (fun k _ => Real.exp_pos _) Finset.univ_nonempty
  rw [Real.exp_add, exp_logGain m hm]
  simp only [Real.exp_add, ← Finset.sum_mul]
  field_simp [hz.ne', (Real.exp_pos old).ne']

def logPlan (s : TransportPlan I J) (f : I → ℝ) (g : J → ℝ) : TransportPlan I J :=
  fun i j => Real.exp (s i j + f i + g j)

def rowLogGain (s : TransportPlan I J) (a : I → ℝ) (g : J → ℝ) (i : I) : ℝ :=
  logGain (a i) (fun j => s i j + g j)

def colLogGain (s : TransportPlan I J) (b : J → ℝ) (f : I → ℝ) (j : J) : ℝ :=
  logGain (b j) (fun i => s i j + f i)

omit [Fintype I] in
theorem rowLogGain_eq_update [Nonempty J] (s : TransportPlan I J)
    (a f : I → ℝ) (g : J → ℝ) (ha : ∀ i, 0 < a i) :
    logPlan s (rowLogGain s a g) g = sinkhornRowUpdate (logPlan s f g) a := by
  funext i j
  have hold (k : J) : s i k + f i + g k = s i k + g k + f i := add_right_comm _ _ _
  simp only [logPlan, rowLogGain, sinkhornRowUpdate, hold,
    add_right_comm (s i j) (logGain (a i) (fun k => s i k + g k)) (g j)]
  exact logGain_replaces_scale (a i) (ha i) (fun k => s i k + g k) (f i) j

omit [Fintype J] in
theorem colLogGain_eq_update [Nonempty I] (s : TransportPlan I J)
    (b : J → ℝ) (f : I → ℝ) (g : J → ℝ) (hb : ∀ j, 0 < b j) :
    logPlan s f (colLogGain s b f) = sinkhornColUpdate (logPlan s f g) b := by
  funext i j
  exact logGain_replaces_scale (b j) (hb j) (fun k => s k j + f k) (g j) i

/-- Both potentials start at zero. Each successor represents one full sweep. -/
def logPotentials (s : TransportPlan I J) (a : I → ℝ) (b : J → ℝ) :
    ℕ → (I → ℝ) × (J → ℝ)
  | 0 => (0, 0)
  | n + 1 =>
    let f := rowLogGain s a (logPotentials s a b n).2
    (f, colLogGain s b f)

def logIterate (s : TransportPlan I J) (a : I → ℝ) (b : J → ℝ) (n : ℕ) :
    TransportPlan I J :=
  logPlan s (logPotentials s a b n).1 (logPotentials s a b n).2

theorem logIterate_eq_sinkhornIterates [Nonempty I] [Nonempty J]
    (s : TransportPlan I J) (a : I → ℝ) (b : J → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (n : ℕ) :
    logIterate s a b n = sinkhornIterates (fun i j => Real.exp (s i j)) a b n := by
  induction n with
  | zero =>
    funext i j
    simp [logIterate, logPotentials, logPlan]
  | succ n ih =>
    rw [sinkhornIterates_succ, ← ih]
    let f := (logPotentials s a b n).1
    let g := (logPotentials s a b n).2
    change logPlan s (rowLogGain s a g) (colLogGain s b (rowLogGain s a g)) =
      sinkhornColUpdate (sinkhornRowUpdate (logPlan s f g) a) b
    rw [colLogGain_eq_update s b _ g hb, rowLogGain_eq_update s a f g ha]

/-- Convergence of the actual log iterates, together with a variational
certificate against every feasible competitor, including boundary points. -/
theorem log_projection [Nonempty I] [Nonempty J]
    (s : TransportPlan I J) (a : I → ℝ) (b : J → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hm : ∑ i, a i = ∑ j, b j) :
    ∃ Q ∈ transportPolytope a b,
      Tendsto (logIterate s a b) atTop (𝓝 Q) ∧
      IsMinOn (fun P => matrixKL P (fun i j => Real.exp (s i j))) (transportPolytope a b) Q ∧
      ∀ P ∈ transportPolytope a b,
        matrixKL P (fun i j => Real.exp (s i j)) =
          matrixKL P Q + matrixKL Q (fun i j => Real.exp (s i j)) ∧
        (matrixKL P (fun i j => Real.exp (s i j)) =
          matrixKL Q (fun i j => Real.exp (s i j)) ↔ P = Q) := by
  obtain ⟨Q, hQ, hr, hc, ht, hproj⟩ := exists_unique_sinkhorn_KL_projection
    (fun i j => Real.exp (s i j)) a b (fun _ _ => Real.exp_pos _) ha hb hm
  refine ⟨Q, ⟨fun i j => (hQ i j).le, hr, hc⟩, ?_, ?_, ?_⟩
  · rw [funext (logIterate_eq_sinkhornIterates s a b ha hb)]
    exact ht
  · exact isMinOn_iff.mpr fun P hp => (hproj P hp.1 hp.2.1 hp.2.2).2.1
  · intro P hp
    have h := hproj P hp.1 hp.2.1 hp.2.2
    exact ⟨h.1, h.2.2⟩

/-- No common token count or unnormalized trace total is required. -/
theorem trace_weighted_unique_min [Nonempty I] [Nonempty J] {D : Type*} [Fintype D]
    (q : I → Matrix D D ℝ) (k : J → Matrix D D ℝ)
    (hq : ∀ i, 0 < Matrix.trace (q i)) (hk : ∀ j, 0 < Matrix.trace (k j))
    (s : TransportPlan I J) :
    ∃! Q, Q ∈ transportPolytope (traceMarginal q) (traceMarginal k) ∧
      IsMinOn (fun P => matrixKL P (fun i j => Real.exp (s i j)))
        (transportPolytope (traceMarginal q) (traceMarginal k)) Q := by
  obtain ⟨Q, hQ, _, hmin, hproj⟩ := log_projection s _ _
    (traceMarginal_pos q hq) (traceMarginal_pos k hk)
    ((sum_traceMarginal q hq).trans (sum_traceMarginal k hk).symm)
  refine ⟨Q, ⟨hQ, hmin⟩, ?_⟩
  rintro P ⟨hp, hpm⟩
  exact (hproj P hp).2.mp (le_antisymm (isMinOn_iff.mp hpm Q hQ)
    (isMinOn_iff.mp hmin P hp))

/-- Additive row and column offsets preserve every difference of feasible
KL objectives. This justifies removing trace offsets and centering the log
kernel. The preconditioned finite iterates can still differ. -/
theorem feasible_score_shift (s P Q : TransportPlan I J) (f : I → ℝ) (g : J → ℝ)
    {a : I → ℝ} {b : J → ℝ} (hp : P ∈ transportPolytope a b) (hq : Q ∈ transportPolytope a b) :
    matrixKL P (logPlan s f g) - matrixKL Q (logPlan s f g) =
      matrixKL P (fun i j => Real.exp (s i j)) - matrixKL Q (fun i j => Real.exp (s i j)) := by
  let A := logPlan s f g
  let B : TransportPlan I J := fun i j => Real.exp (s i j)
  have hA : ∀ i j, 0 < A i j := fun _ _ => Real.exp_pos _
  have hB : ∀ i j, 0 < B i j := fun _ _ => Real.exp_pos _
  have hr : ∀ i j, Real.log (A i j / B i j) = f i + g j := by
    intro i j
    rw [Real.log_div (hA i j).ne' (hB i j).ne']
    simp only [A, B, logPlan, Real.log_exp]
    ring
  have cross :
      (∑ i, ∑ j, (P i j - A i j) * Real.log (A i j / B i j)) -
      (∑ i, ∑ j, (Q i j - A i j) * Real.log (A i j / B i j)) = 0 := by
    simp only [hr, ← Finset.sum_sub_distrib, ← sub_mul, sub_sub_sub_cancel_right]
    exact marginal_potential_pairing_zero P Q f g
      (fun i => (hp.2.1 i).trans (hq.2.1 i).symm)
      (fun j => (hp.2.2 j).trans (hq.2.2 j).symm)
  change matrixKL P A - matrixKL Q A = matrixKL P B - matrixKL Q B
  rw [matrixKL_three_point P A B hA hB, matrixKL_three_point Q A B hA hB,
    sub_eq_zero.mp cross]
  ring

/-- For an elementary transition map, the same positive factors solve both
operator marginal equations and give the limit of the log iterates. -/
theorem log_limit_operator_scaling [Nonempty I] [Nonempty J] [DecidableEq I] [DecidableEq J]
    (s : TransportPlan I J) (a : I → ℝ) (b : J → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hm : ∑ i, a i = ∑ j, b j) :
    let K : TransportPlan I J := fun i j => Real.exp (s i j)
    ∃ u : I → ℝ, ∃ v : J → ℝ, (∀ i, 0 < u i) ∧ (∀ j, 0 < v j) ∧
      Matrix.diagonal u * ElementaryKraus.forward K (Matrix.diagonal v) = Matrix.diagonal a ∧
      ElementaryKraus.adjoint K (Matrix.diagonal u) * Matrix.diagonal v = Matrix.diagonal b ∧
      Tendsto (logIterate s a b) atTop (𝓝 (fun i j => u i * K i j * v j)) := by
  intro K
  have hK : ∀ i j, 0 < K i j := fun _ _ => Real.exp_pos _
  obtain ⟨u, v, hu, hv, hr, hc, ht⟩ := exists_sinkhorn_limit K a b hK ha hb hm
  obtain ⟨hrow, hcol⟩ := (ElementaryKraus.scaling_iff K (fun i j => (hK i j).le)
    u a v b).mpr ⟨hr, hc⟩
  refine ⟨u, v, hu, hv, hrow, hcol, ?_⟩
  rw [funext (logIterate_eq_sinkhornIterates s a b ha hb)]
  exact ht

end InfoGeometry.Physics.AmariSinkhornAlternatingProjections
