/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
import Omega.Zeta.FinitePartResidueDriftTrichotomy

set_option autoImplicit false

namespace Omega.Zeta

/-- Oracle-side formulation of the sublinear finite-part residue drift guaranteed by the residue
trichotomy package. -/
def FinitePartOracleTame (C : ℕ → Real) : Prop :=
  ∀ eps > 0, ∃ N, ∀ q ≥ N, |Real.log (C q)| ≤ eps * (q : Real)

/-- A concrete linear anomaly witness: some positive slope persists along the `|log C_q| / q`
scale. -/
def FinitePartOracleAnomaly (C : ℕ → Real) : Prop :=
  ∃ α > 0, ∃ N : ℕ, ∀ q ≥ N, α * (q : Real) ≤ |Real.log (C q)|

/-- An eventual sublinear logarithmic bound excludes every positive linear lower
bound, independently of the arithmetic hypotheses used to establish tameness. -/
theorem finitePartOracleTame_excludes_anomaly {C : ℕ → Real}
    (hTame : FinitePartOracleTame C) : ¬ FinitePartOracleAnomaly C := by
  intro hAnom
  rcases hAnom with ⟨α, hα, Nα, hαN⟩
  obtain ⟨Nε, hε⟩ := hTame (α / 2) (by positivity)
  let q := max Nα Nε + 1
  have hqα : q ≥ Nα := by
    dsimp [q]
    exact le_trans (le_max_left _ _) (Nat.le_succ _)
  have hqε : q ≥ Nε := by
    dsimp [q]
    exact le_trans (le_max_right _ _) (Nat.le_succ _)
  have hLower := hαN q hqα
  have hUpper := hε q hqε
  have hqpos : (0 : Real) < q := by
    dsimp [q]
    exact_mod_cast Nat.succ_pos (max Nα Nε)
  have hstrict : α / 2 * (q : Real) < α * (q : Real) := by
    nlinarith
  have hfalse : α * (q : Real) < α * (q : Real) :=
    lt_of_le_of_lt hLower (lt_of_le_of_lt hUpper hstrict)
  exact (lt_irrefl _ hfalse).elim

/-- Paper label: `cor:finite-part-oracle-anomaly-equivalence`. Under the same growth and squeeze
hypotheses used in the residue-drift trichotomy, the oracle statement "all tails are eventually
sublinear" is equivalent to exclusion of any persistent linear anomaly witness. -/
theorem paper_finite_part_oracle_anomaly_equivalence
    (rho d C : ℕ → Real) (c : Real)
    (hc : 1 < c)
    (hrho : ∃ N, ∀ q ≥ N, c ^ q ≤ rho q)
    (hd : ∀ eps > 0, ∃ N, ∀ q ≥ N, d q ≤ Real.exp (eps * (q : Real)))
    (hsqueeze : ∃ N, ∀ q ≥ N, |Real.log (C q)| ≤ 2 * d q / Real.sqrt (rho q)) :
    FinitePartOracleTame C ↔ ¬ FinitePartOracleAnomaly C := by
  have htame : FinitePartOracleTame C :=
    paper_finite_part_residue_drift_trichotomy rho d C c hc hrho hd hsqueeze
  constructor
  · exact finitePartOracleTame_excludes_anomaly
  · intro _
    exact htame

end Omega.Zeta
