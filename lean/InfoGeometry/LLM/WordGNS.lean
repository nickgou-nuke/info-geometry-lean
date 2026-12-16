/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.LLM.FiniteParse
import InfoGeometry.QuantumContext.CorpusGNS

/-!
# Word and parse events in the real matrix GNS representation

Reconstructed on 2026-12-15 from the preserved cyclic representation.
Events are finite sets of corpus or parse labels. Their projectors act in
the existing representation of the full real matrix algebra. Intersecting
events corresponds to multiplying projectors, and their GNS inner product
is the original weight of the intersection. No choice of tensor factors or
linguistic entanglement label is inferred from this construction.
-/

noncomputable section

namespace InfoGeometry.LLM.WordGNS

open Matrix FiniteParse
open InfoGeometry.QuantumContext

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- Diagonal projection selecting one event of corpus or derivation labels. -/
def eventProjector (s : Finset D) : Matrix D D ℝ :=
  Matrix.diagonal fun d => if d ∈ s then 1 else 0

omit [Fintype D] in
@[simp] theorem eventProjector_transpose (s : Finset D) :
    (eventProjector s).transpose = eventProjector s :=
  Matrix.diagonal_transpose _

@[simp] theorem eventProjector_univ :
    eventProjector (Finset.univ : Finset D) = (1 : Matrix D D ℝ) := by
  ext i j
  simp [eventProjector, Matrix.diagonal_apply, Matrix.one_apply]

/-- The product is the projector of the intersection, including null events. -/
theorem eventProjector_mul (s t : Finset D) :
    eventProjector s * eventProjector t = eventProjector (s ∩ t) := by
  unfold eventProjector
  rw [Matrix.diagonal_mul_diagonal]
  apply congrArg Matrix.diagonal
  funext d
  by_cases hs : d ∈ s <;> by_cases ht : d ∈ t <;> simp [hs, ht]

theorem eventProjector_sq (s : Finset D) :
    eventProjector s * eventProjector s = eventProjector s := by
  simpa only [Finset.inter_self] using eventProjector_mul s s

theorem eventProjector_add_compl (s : Finset D) :
    eventProjector s + eventProjector sᶜ = (1 : Matrix D D ℝ) := by
  ext i j
  by_cases hij : i = j
  · subst j
    by_cases hi : i ∈ s <;> simp [eventProjector, hi]
  · simp [eventProjector, hij]

variable (w : D → ℝ)

/-- The event's vector in the actual null-quotient Hilbert realization. -/
def eventKet (s : Finset D) : CorpusGNS.Space w :=
  CorpusGNS.ket w (eventProjector s)

/-- The overlap of two event vectors measures their shared mass. -/
theorem event_inner (hw : ∀ d, 0 ≤ w d) (s t : Finset D) :
    inner ℝ (eventKet w s) (eventKet w t) = eventMass w (s ∩ t) := by
  rw [eventKet, eventKet, CorpusGNS.ket_inner w hw,
    MatrixGNS.gnsInner_eq_trace, eventProjector_transpose,
    eventProjector_mul, MatrixGNS.diagonal_trace_mul]
  unfold eventMass
  apply Finset.sum_congr rfl
  intro d _
  rw [eventProjector, Matrix.diagonal_apply_eq]
  by_cases hd : d ∈ s ∩ t <;> simp [hd]

theorem eventKet_norm_sq (hw : ∀ d, 0 ≤ w d) (s : Finset D) :
    ‖eventKet w s‖ ^ 2 = eventMass w s := by
  simpa only [real_inner_self_eq_norm_sq, Finset.inter_self] using event_inner w hw s s

/-- The cyclic vacuum expectation is the same unnormalized mass. -/
theorem event_expectation (hw : ∀ d, 0 ≤ w d) (s : Finset D) :
    inner ℝ (CorpusGNS.vacuum w)
      (CorpusGNS.left w hw (eventProjector s) (CorpusGNS.vacuum w)) =
      eventMass w s := by
  rw [CorpusGNS.expectation]
  unfold eventMass
  apply Finset.sum_congr rfl
  intro d _
  rw [eventProjector, Matrix.diagonal_apply_eq]
  by_cases hd : d ∈ s <;> simp [hd]

/-- Arbitrary matrix observables still act by left multiplication, without
an assumption that they commute with the event projector. -/
theorem left_eventKet (hw : ∀ d, 0 ≤ w d) (A : Matrix D D ℝ) (s : Finset D) :
    CorpusGNS.left w hw A (eventKet w s) =
      CorpusGNS.ket w (A * eventProjector s) :=
  CorpusGNS.left_ket w hw A (eventProjector s)

theorem eventKet_add_compl (s : Finset D) :
    eventKet w s + eventKet w sᶜ = CorpusGNS.vacuum w := by
  rw [eventKet, eventKet, ← map_add, eventProjector_add_compl]
  rfl

theorem event_inner_of_disjoint (hw : ∀ d, 0 ≤ w d)
    {s t : Finset D} (h : Disjoint s t) :
    inner ℝ (eventKet w s) (eventKet w t) = 0 := by
  rw [event_inner w hw, Finset.disjoint_iff_inter_eq_empty.mp h, eventMass_empty]

theorem eventKet_eq_zero_iff_mass_eq_zero (hw : ∀ d, 0 ≤ w d) (s : Finset D) :
    eventKet w s = 0 ↔ eventMass w s = 0 := by
  rw [← eventKet_norm_sq w hw s, ← real_inner_self_eq_norm_sq, inner_self_eq_zero]

/-- Zero-weight alternatives vanish in the quotient, not by deleting them
from the grammar's index type. -/
theorem eventKet_eq_zero_iff (hw : ∀ d, 0 ≤ w d) (s : Finset D) :
    eventKet w s = 0 ↔ ∀ d ∈ s, w d = 0 := by
  rw [eventKet_eq_zero_iff_mass_eq_zero w hw s, eventMass_eq_zero_iff w hw s]

theorem eventKet_norm_sq_le_vacuum (hw : ∀ d, 0 ≤ w d) (s : Finset D) :
    ‖eventKet w s‖ ^ 2 ≤ ‖CorpusGNS.vacuum w‖ ^ 2 := by
  rw [eventKet_norm_sq w hw, CorpusGNS.vacuum_mass w hw]
  exact eventMass_le_total w hw s

end InfoGeometry.LLM.WordGNS
