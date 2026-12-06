/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

namespace Omega.Zeta

set_option autoImplicit false

/-- The finite-dimensional pole-counting envelope used by a phase-comb model.
This is only the arithmetic envelope `d (1 + k)`; it makes no assertion about
zeros or poles of an analytic function. -/
def poleCountEnvelope (d k : ℕ) : ℕ := d * (1 + k)

/-- If the indices classified as critical are a subset of all indices, their
cardinality is bounded by the total count.  The sets are explicit data: this
lemma does not assume or identify an analytic critical-line spectrum. -/
theorem critical_index_count_le_total {critical total : Finset ℕ}
    (hsub : critical ⊆ total) : critical.card ≤ total.card :=
  Finset.card_le_card hsub

/-- The pole-counting envelope is monotone in the height parameter. -/
theorem pole_count_monotone (d k₁ k₂ : ℕ) (h : k₁ ≤ k₂) :
    poleCountEnvelope d k₁ ≤ poleCountEnvelope d k₂ := by
  unfold poleCountEnvelope
  exact Nat.mul_le_mul_left d (Nat.add_le_add_left h 1)

/-- For positive dimension and positive period, the envelope at one period is
positive. -/
theorem period_positive (n d : ℕ) (hd : 0 < d) (hn : 0 < n) :
    0 < d * n := Nat.mul_pos hd hn

/-- The base count at height zero is exactly the dimension. -/
theorem pole_count_at_zero (d : ℕ) : poleCountEnvelope d 0 = d := by
  simp [poleCountEnvelope]

/-- A useful consequence: every finite critical-index subset of a total set
whose cardinality is bounded by the envelope inherits that envelope bound. -/
theorem critical_count_le_pole_envelope {critical total : Finset ℕ}
    (hsub : critical ⊆ total) (d k : ℕ) (htotal : total.card ≤ poleCountEnvelope d k) :
    critical.card ≤ poleCountEnvelope d k :=
  (critical_index_count_le_total hsub).trans htotal

end Omega.Zeta
