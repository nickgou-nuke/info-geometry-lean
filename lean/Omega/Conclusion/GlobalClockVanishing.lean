/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

namespace Omega.Conclusion

/-- Finite local clock data. The obstruction below is computed from the clock
values themselves; no cohomology class or vanishing law is supplied as input. -/
structure FiniteLocalClockData where
  coverSize : Nat
  localClock : Fin coverSize → ℤ

/-- Concrete constructive inhabitant of `FiniteLocalClockData` on a 1-element cover. -/
def concreteFiniteLocalClockData : FiniteLocalClockData where
  coverSize := 1
  localClock := fun _ => 0

namespace FiniteLocalClockData

/-- The number of ordered pairs of cover elements carrying different clock
values. This finite disagreement count is the obstruction owned by this
module; it is not asserted to be a Čech cohomology class. -/
def clockDisagreement (D : FiniteLocalClockData) : ℕ :=
  ((Finset.univ : Finset (Fin D.coverSize)).product Finset.univ).filter
    (fun ij => D.localClock ij.1 ≠ D.localClock ij.2) |>.card

/-- Vanishing of the disagreement count is equivalent to pairwise agreement
of the local clocks. -/
theorem clockDisagreement_eq_zero_iff_pairwise
    (D : FiniteLocalClockData) :
    D.clockDisagreement = 0 ↔ ∀ i j : Fin D.coverSize,
      D.localClock i = D.localClock j := by
  constructor
  · intro h i j
    by_contra hne
    have hmem : (i, j) ∈
        ((Finset.univ : Finset (Fin D.coverSize)).product Finset.univ).filter
          (fun ij => D.localClock ij.1 ≠ D.localClock ij.2) := by
      simp [hne]
    have hcard : 0 < D.clockDisagreement :=
      Finset.card_pos.mpr ⟨(i, j), hmem⟩
    have hcard' : D.clockDisagreement ≠ 0 := Nat.ne_of_gt hcard
    exact hcard' h
  · intro h
    apply Finset.card_eq_zero.mpr
    ext ij
    simp [h ij.1 ij.2]

/-- A finite family of local clocks has a common value exactly when every pair
of local clocks agrees. The empty cover is handled by choosing time zero. -/
theorem exists_common_clock_iff_pairwise
    (D : FiniteLocalClockData) :
    (∃ t : ℤ, ∀ i : Fin D.coverSize, D.localClock i = t) ↔
      ∀ i j : Fin D.coverSize,
      D.localClock i = D.localClock j := by
  cases D with
  | mk n f =>
    change (∃ t : ℤ, ∀ i : Fin n, f i = t) ↔
      ∀ i j : Fin n, f i = f j
    constructor
    · rintro ⟨t, ht⟩ i j
      rw [ht i, ht j]
    · intro h
      by_cases hn : n = 0
      · subst n
        exact ⟨0, fun i => Fin.elim0 i⟩
      · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
        let i₀ : Fin n := ⟨0, hnpos⟩
        exact ⟨f i₀, fun i => h i i₀⟩

/-- The finite disagreement obstruction vanishes exactly for a family with a
global clock. -/
theorem clockDisagreement_eq_zero_iff_exists_common_clock
    (D : FiniteLocalClockData) :
    D.clockDisagreement = 0 ↔
      ∃ t : ℤ, ∀ i : Fin D.coverSize, D.localClock i = t := by
  rw [D.clockDisagreement_eq_zero_iff_pairwise,
    D.exists_common_clock_iff_pairwise]

/-- A positive finite disagreement count rules out a common clock. This is a
finite combinatorial conclusion, not a Čech-cohomology theorem. -/
theorem no_global_clock_of_positive_clock_disagreement
    (D : FiniteLocalClockData) (h : 0 < D.clockDisagreement) :
    ¬ ∃ t : ℤ, ∀ i : Fin D.coverSize, D.localClock i = t := by
  intro hclock
  exact (Nat.ne_of_gt h) ((D.clockDisagreement_eq_zero_iff_exists_common_clock).2 hclock)

end FiniteLocalClockData

end Omega.Conclusion
