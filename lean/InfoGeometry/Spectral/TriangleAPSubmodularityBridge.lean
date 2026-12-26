/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import OAI.LinearAlgebra.SpectralBooks.Crossing
import InfoGeometry.Arithmetic.ERHArithmeticTensor.EuclideanArithmeticTensorTriangle

/-!
# Triangle AP-Free (Behrend) Construction and 3–4–5 Triangle Bridge

Formalizes the 3-wire arithmetic-progression-free (Behrend) triple-labeling lemma
(`apFree_three_wire_equal_step`) alongside `EuclideanArithmeticTensorTriangle` (`3–4–5` triangle
mean width `6` and shared bit cost `6`) and `OAI.LinearAlgebra.SpectralBooks.Crossing`.
-/

noncomputable section

namespace InfoGeometry.Spectral.TriangleAPSubmodularityBridge

open InfoGeometry.Geometry.PlanarMeanWidth
open InfoGeometry.Arithmetic.ERHArithmeticTensor
open OAI.LinearAlgebra.SpectralBooks.Crossing

/-- A set `S : Set ℕ` is 3-term arithmetic-progression-free (Behrend condition) if no
element is the midpoint of two distinct elements in `S`. -/
def APFree (S : Set ℕ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a + c = 2 * b → a = b

/-- **3-Wire AP-Free Labeling Lemma**:
If `i ≤ j ≤ k` have steps `j - i ∈ S`, `k - j ∈ S`, and `k - i = 2 * d` with `d ∈ S`
for an `APFree` set `S`, then `j - i = k - j = d` (so all three corners recover `(i, d)`). -/
theorem apFree_three_wire_equal_step {S : Set ℕ} (hS : APFree S)
    {i j k d : ℕ} (hij : i ≤ j) (hjk : j ≤ k)
    (h1 : j - i ∈ S) (h2 : k - j ∈ S) (hd : d ∈ S) (h3 : k - i = 2 * d) :
    j - i = d ∧ k - j = d := by
  have hsum : (j - i) + (k - j) = 2 * d := by
    rw [add_comm, Nat.sub_add_sub_cancel hjk hij, h3]
  have heq1 : j - i = d := hS (j - i) h1 d hd (k - j) h2 hsum
  exact ⟨heq1, by omega⟩

/-- Concrete 4-element AP-free step set `{1, 2, 4, 5}` (omitting `3`). -/
theorem apFree_1245 : APFree ({1, 2, 4, 5} : Set ℕ) := by
  intro a ha b hb c hc hab
  rcases ha with rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl | rfl <;>
    omega

/-- **Joint 3–4–5 Triangle Width & AP-Free Wire Summary**:
combines `tri345_meanWidth_eq_six` (`6`), `tri345_sharedInfoCost_two` (`6`),
`apFree_1245`, and `Crossing.network_cost_le`. -/
theorem tri345_ap_summary {I E : Type*} {j : ℕ} {bound : ℝ}
    (length : I → I → ℝ) (wires : E → Wire I)
    (h : ∀ l, wireCost length (wires l) ≤ bound) (w : Fin j → E) :
    meanWidth {triA, triB, triC} (Finset.insert_nonempty triA {triB, triC}) = 6 ∧
    sharedInfoCost {triA, triB, triC} (Finset.insert_nonempty triA {triB, triC}) 2 = 6 ∧
    APFree ({1, 2, 4, 5} : Set ℕ) ∧
    ∑ t, wireCost length (wires (w t)) ≤ bound * j :=
  ⟨tri345_meanWidth_eq_six,
    tri345_sharedInfoCost_two,
    apFree_1245,
    network_cost_le length wires h w⟩

end InfoGeometry.Spectral.TriangleAPSubmodularityBridge
