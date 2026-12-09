/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Algebra.LinearRecurrence
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic

namespace Omega.Zeta

open BigOperators Matrix Polynomial

/-- thm:zeta-syntax-trace-linear-recurrence -/
theorem paper_zeta_syntax_trace_linear_recurrence {d : Nat} (hd : 0 < d)
    (A : Matrix (Fin d) (Fin d) ℂ) :
    ∃ c : Fin d → ℂ, ∀ n : Nat,
      (A ^ (n + d)).trace + ∑ i : Fin d, c i * (A ^ (n + i.val)).trace = 0 := by
  classical
  let _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  refine ⟨fun i => A.charpoly.coeff i.val, ?_⟩
  intro n
  have hdeg : A.charpoly.natDegree = d := by
    simp
  have hpoly :
      A.charpoly =
        X ^ d + ∑ i ∈ Finset.range d, C (A.charpoly.coeff i) * X ^ i := by
    simpa [hdeg] using A.charpoly_monic.as_sum
  have hCH : aeval A A.charpoly = 0 := Matrix.aeval_self_charpoly A
  rw [hpoly] at hCH
  simp only [map_add, map_sum, map_mul, map_pow, aeval_X, aeval_C] at hCH
  have hmul := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => A ^ n * M) hCH
  simp [mul_add, Finset.mul_sum, Algebra.algebraMap_eq_smul_one, ← pow_add] at hmul
  have htrace := congrArg Matrix.trace hmul
  rw [← Fin.sum_univ_eq_sum_range] at htrace
  simpa using htrace

/-- The Cayley–Hamilton trace recurrence is an actual solution of Mathlib's
native `LinearRecurrence` API.  Its coefficients are the negatives of the
characteristic-polynomial coefficients because the recurrence above is written
as a sum equal to zero. -/
theorem paper_zeta_syntax_trace_isLinearRecurrence {d : Nat} (hd : 0 < d)
    (A : Matrix (Fin d) (Fin d) ℂ) :
    ∃ E : LinearRecurrence ℂ, E.IsSolution (fun n : Nat => (A ^ n).trace) := by
  obtain ⟨c, hc⟩ := paper_zeta_syntax_trace_linear_recurrence hd A
  refine ⟨⟨d, fun i => -c i⟩, ?_⟩
  intro n
  change (A ^ (n + d)).trace =
    ∑ i : Fin d, (-c i) * (A ^ (n + i.val)).trace
  have h := eq_neg_of_add_eq_zero_left (hc n)
  rw [h]
  calc
    -(∑ i : Fin d, c i * (A ^ (n + i.val)).trace) =
        ∑ i : Fin d, -(c i * (A ^ (n + i.val)).trace) := by
          rw [Finset.sum_neg_distrib]
    _ = ∑ i : Fin d, (-c i) * (A ^ (n + i.val)).trace := by
          congr 1
          ext i
          ring

end Omega.Zeta
