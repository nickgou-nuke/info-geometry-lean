/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Omega.GU.TerminalFoldbin6TwoPointFiberDirectionSpectrum

namespace Omega.GU

/-- The concrete window-6 two-point fibers have exactly three distinct XOR directions.

This is stated directly from the fiber computation, rather than from an unrelated abstract
family of vectors. -/
theorem terminalFoldbin6_twoPointFiberDirectionSpectrum_cardinality :
    terminalFoldbin6TwoPointFiberDirectionSpectrum = ({34, 38, 62} : Finset Nat) ∧
      terminalFoldbin6TwoPointFiberDirectionSpectrum.card = 3 := by
  obtain ⟨_, hSpectrum, _, _, _, _⟩ := paper_terminal_foldbin6_two_point_fiber_direction_spectrum
  refine ⟨hSpectrum, ?_⟩
  rw [hSpectrum]
  decide

/-- The two-point fiber directions at window 6 are not all equal. -/
theorem terminalFoldbin6_twoPointFiberDirectionSpectrum_not_singleton :
    ¬ ∃ δ : Nat, ∀ d ∈ terminalFoldbin6TwoPointFiberDirectionSpectrum, d = δ := by
  rintro ⟨δ, hall⟩
  obtain ⟨hSpectrum, _⟩ := terminalFoldbin6_twoPointFiberDirectionSpectrum_cardinality
  have h34 : 34 ∈ terminalFoldbin6TwoPointFiberDirectionSpectrum := by
    rw [hSpectrum]
    simp
  have h38 : 38 ∈ terminalFoldbin6TwoPointFiberDirectionSpectrum := by
    rw [hSpectrum]
    simp
  have hEq : (34 : Nat) = 38 := (hall 34 h34).trans (hall 38 h38).symm
  norm_num at hEq

end Omega.GU
