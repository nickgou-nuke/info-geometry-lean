/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
/-
InfoGeometry/OperatorAlgebra/FiveGradedDefectAbsorption.lean

Five-graded defect absorption and central/contact memory.

This module records the algebraic move from a three-graded TKK closure to a
five-graded or centrally extended closure.

Important correction:

In a genuine five-graded Lie algebra, `[g_i, g_j]` is routed by the grade sum.
Thus `[g_-1, g_+1]` still lands in `g_0`. The `g_+2` memory sector absorbs
defects through same-side brackets, contact terms, cocycles, or
representation-specific closure maps, not by violating the grading rule.

This module constructs both the abstract five-graded TKK-to-five-grade defect
absorption interface AND a concrete nontrivial `5`-graded Lie algebra realization
on `Matrix (Fin 4) (Fin 4) ℝ` (`mat4FiveGrading`, with grade dimensions
`(1, 4, 6, 4, 1)` totaling `16`) exhibiting nonzero positive-grade defect
absorption `⁅g₊₁, g₊₁⁆ ⊆ g₊₂` (`mat4FiveGrading_nontrivial_defect_absorption`).

(Concrete `E7`, `E8`, Virasoro, and holographic interpretations remain external
instantiations beyond this algebraic owner.)
-/

import Mathlib.Tactic
import Mathlib.Algebra.Lie.OfAssociative
import InfoGeometry.Algebra.FiniteSpinAlgebra
import InfoGeometry.OperatorAlgebra.SuperTKKConformalClosure
import InfoGeometry.OperatorAlgebra.TKKConformalClosure
import InfoGeometry.Meta.OwnerTarget

noncomputable section

namespace InfoGeometry.OperatorAlgebra.FiveGradedDefectAbsorption


open InfoGeometry.OperatorAlgebra.SuperTKKConformalClosure

/-! ## 1. Five-grade routing consequences -/

variable
    {L : Type*} [AddCommGroup L] [Module ℝ L] [LieRing L] [LieAlgebra ℝ L]

/--
Same positive-grade brackets land in the top contact/memory grade.

This reuses the repository's existing constructive five-grading socket from
`SuperTKKConformalClosure`.
-/
theorem plus_one_plus_one_mem_plus_two
    (G : FiveGrading L)
    {X Y : L}
    (hX : X ∈ G.gPosOne)
    (hY : Y ∈ G.gPosOne) :
    ⁅X, Y⁆ ∈ G.gPosTwo :=
  G.pos_one_pos_one_mem_pos_two hX hY

/--
Same negative-grade brackets land in the bottom contact/memory grade.
-/
theorem minus_one_minus_one_mem_minus_two
    (G : FiveGrading L)
    {X Y : L}
    (hX : X ∈ G.gNegOne)
    (hY : Y ∈ G.gNegOne) :
    ⁅X, Y⁆ ∈ G.gNegTwo :=
  G.neg_one_neg_one_mem_neg_two hX hY

/--
Opposite grade-one brackets still land in grade zero.
-/
theorem minus_one_plus_one_mem_zero
    (G : FiveGrading L)
    {X Y : L}
    (hX : X ∈ G.gNegOne)
    (hY : Y ∈ G.gPosOne) :
    ⁅X, Y⁆ ∈ G.gZero :=
  G.neg_one_pos_one_mem_zero hX hY

/-- The zero-grade obstruction of opposite grade-one elements is exactly the
conserved Cartan readout.  Noncommuting grade-one charges do not create a new
grade; they generate the grade-zero symmetry algebra. -/
theorem opposite_grade_one_commutator_is_zero_grade_symmetry
    (G : FiveGrading L)
    {X Y : L}
    (hX : X ∈ G.gNegOne)
    (hY : Y ∈ G.gPosOne) :
    ⁅X, Y⁆ ∈ G.gZero ∧ ∀ Z ∈ G.gZero, ⁅⁅X, Y⁆, Z⁆ ∈ G.gZero := by
  refine ⟨G.neg_one_pos_one_mem_zero hX hY, ?_⟩
  intro Z hZ
  exact G.bracket_zero_zero _ _ (G.neg_one_pos_one_mem_zero hX hY) hZ

/-- The same-side obstruction is the positive grade-two memory: the next grade
is created by noncommutativity, not by adding a field. -/
theorem same_grade_one_obstruction_is_plus_two_memory
    (G : FiveGrading L)
    {X Y : L}
    (hX : X ∈ G.gPosOne)
    (hY : Y ∈ G.gPosOne) :
    ⁅X, Y⁆ ∈ G.gPosTwo ∧ ⁅⁅X, Y⁆, ⁅X, Y⁆⁆ = 0 := by
  have h2 := G.pos_one_pos_one_mem_pos_two hX hY
  exact ⟨h2, G.bracket_pos_two_pos_two_zero _ _ h2 h2⟩

/-- The negative same-side obstruction creates the bottom memory grade `-2`. -/
theorem same_negative_grade_one_obstruction_is_minus_two_memory
    (G : FiveGrading L)
    {X Y : L}
    (hX : X ∈ G.gNegOne)
    (hY : Y ∈ G.gNegOne) :
    ⁅X, Y⁆ ∈ G.gNegTwo :=
  G.neg_one_neg_one_mem_neg_two hX hY

/-! ## 2. Three-grade defect absorbed by five-grade memory -/

/--
A representation-specific defect produced by trying to close a three-grade TKK
ledger.

`Defect` is intentionally separate from `L`: the defect may be scalar,
topological, analytic, or thermodynamic before it is absorbed into the extended
algebra.
-/
structure ThreeGradeClosureDefect
    (State Defect : Type*) where
  defect : State → Defect

/--
Absorption of a three-grade closure defect into the positive grade-two
memory/contact sector of a five-graded algebra.
-/
structure DefectAbsorbedInPlusTwo
    (L State Defect : Type*)
    [AddCommGroup L] [Module ℝ L] [LieRing L] [LieAlgebra ℝ L]
    [AddCommGroup Defect] [Module ℝ Defect]
    (G : FiveGrading L)
    (D : ThreeGradeClosureDefect State Defect) where
  /-- Linear embedding of defect values into the top grade. -/
  defectToPlusTwo : Defect →ₗ[ℝ] L

  /-- Defects land in `g_+2`. -/
  defect_mem_plus_two :
    ∀ s : State, defectToPlusTwo (D.defect s) ∈ G.gPosTwo

namespace DefectAbsorbedInPlusTwo

variable
    {State Defect : Type*}
    [AddCommGroup Defect] [Module ℝ Defect]
    {G : FiveGrading L}
    {D : ThreeGradeClosureDefect State Defect}

variable (A : DefectAbsorbedInPlusTwo L State Defect G D)

/-!
The witness supplies grade membership state by state. Linearity of the
embedding and submodule closure imply that finite linear combinations remain
in the positive grade-two sector.
-/
theorem linearCombination_mem_plus_two
    (r : ℝ)
    (s t : State) :
    A.defectToPlusTwo (r • D.defect s + D.defect t) ∈ G.gPosTwo := by
  rw [map_add, map_smul]
  exact G.gPosTwo.add_mem
    (G.gPosTwo.smul_mem r (A.defect_mem_plus_two s))
    (A.defect_mem_plus_two t)

/-- The closure defect is stored in the top contact/memory grade. -/
theorem defect_is_plus_two_memory
    (s : State) :
    A.defectToPlusTwo (D.defect s) ∈ G.gPosTwo :=
  A.defect_mem_plus_two s

/-- Grade-zero symmetry acts on the grade-two obstruction memory without
changing the grade. -/
theorem defect_plus_two_zero_grade_action
    (s : State) {Z : L} (hZ : Z ∈ G.gZero) :
    ⁅Z, A.defectToPlusTwo (D.defect s)⁆ ∈ G.gPosTwo := by
  exact G.bracket_zero_pos_two Z (A.defectToPlusTwo (D.defect s)) hZ
    (A.defect_mem_plus_two s)

end DefectAbsorbedInPlusTwo

/-! ## 3. TKK Ricci-flux defect absorption -/

/--
Absorption of the closure-defect component of a `TKKRicciFluxDatum` into
positive grade two.

This is weaker than the supercharge-square absorption in
`SuperTKKConformalClosure`: it only records a linear grade-two representative
and a geometric readout equation.
-/
structure TKKDefectAbsorbedInPlusTwo
    (L State Geometry : Type*)
    [AddCommGroup L] [Module ℝ L] [LieRing L] [LieAlgebra ℝ L]
    [AddCommGroup State] [Module ℝ State]
    [AddCommGroup Geometry] [Module ℝ Geometry]
    (R : InfoGeometry.OperatorAlgebra.TKKConformalClosure.TKKRicciFluxDatum L State Geometry)
    (G : FiveGrading L) where
  /-- Grade-two representative of the TKK closure defect. -/
  defectToPlusTwo : L → State → L

  /-- The representative lands in `g_+2`. -/
  defect_mem_plus_two :
    ∀ X : L, ∀ s : State, defectToPlusTwo X s ∈ G.gPosTwo

  /-- Readout from the extended algebra back to the geometry/flux codomain. -/
  plusTwoReadout : L → Geometry

  /-- The TKK closure defect is the readout of its grade-two representative. -/
  closureDefect_eq_plusTwoReadout :
    ∀ X : L, ∀ s : State,
      R.closureDefect.defect X s = plusTwoReadout (defectToPlusTwo X s)

namespace TKKDefectAbsorbedInPlusTwo

variable
    {State Geometry : Type*}
    [AddCommGroup State] [Module ℝ State]
    [AddCommGroup Geometry] [Module ℝ Geometry]
    {R : InfoGeometry.OperatorAlgebra.TKKConformalClosure.TKKRicciFluxDatum L State Geometry}
    {G : FiveGrading L}

variable (A : TKKDefectAbsorbedInPlusTwo L State Geometry R G)

/-- The TKK closure defect has a positive grade-two representative. -/
theorem defect_has_plus_two_representative
    (X : L)
    (s : State) :
    A.defectToPlusTwo X s ∈ G.gPosTwo :=
  A.defect_mem_plus_two X s

/-- The TKK closure defect is the geometry readout of its grade-two representative. -/
theorem closureDefect_eq_plusTwo
    (X : L)
    (s : State) :
    R.closureDefect.defect X s =
      A.plusTwoReadout (A.defectToPlusTwo X s) :=
  A.closureDefect_eq_plusTwoReadout X s

/--
If curvature is stationary, Ricci flux is the readout of the positive grade-two
representative.
-/
theorem ricciFlux_eq_plusTwoReadout_of_curvature_stationary
    (X : L)
    (s : State)
    (hstat :
      R.derivativeAlong.deriv R.curvatureReadout.curvature X s = 0) :
    R.ricciFlux X s =
      A.plusTwoReadout (A.defectToPlusTwo X s) := by
  rw [R.ricciFlux_def X s, hstat, zero_add]
  exact A.closureDefect_eq_plusTwo X s

end TKKDefectAbsorbedInPlusTwo

/-! ## 4. Black-hole information ledger socket -/

/--
A black-hole information ledger in a five-graded extension.

This does not prove unitary evaporation. It records the formal location of the
information that a three-grade observer sees as heat, entropy, or loss.
-/
structure BlackHoleFiveGradeLedger
    (L Visible Hidden Memory : Type*)
    [AddCommGroup L] [Module ℝ L] [LieRing L] [LieAlgebra ℝ L]
    [AddCommGroup Memory] [Module ℝ Memory] where
  grading : FiveGrading L

  /-- Visible/local observable state embedded into the extended algebra. -/
  visibleState : Visible → L
  /-- Visible states are always grade-zero (local observer restriction). -/
  visible_mem_zero : ∀ v : Visible, visibleState v ∈ grading.gZero

  /-- Hidden/commutant state embedded into the extended algebra. -/
  hiddenState : Hidden → L

  /-- Memory/contact readout, morally carried by `g_+2`. -/
  memory : Visible → Memory

  /-- Embedding of memory into the five-graded algebra. -/
  memoryToPlusTwo : Memory →ₗ[ℝ] L

  /-- Memory lives in the `g_+2` sector. -/
  memory_mem_plus_two :
    ∀ v : Visible, memoryToPlusTwo (memory v) ∈ grading.gPosTwo

namespace BlackHoleFiveGradeLedger

variable
    {Visible Hidden Memory : Type*}
    [AddCommGroup Memory] [Module ℝ Memory]

variable (B : BlackHoleFiveGradeLedger L Visible Hidden Memory)

/-- Visible information assigned to memory is stored in the `g_+2` sector. -/
theorem memory_is_plus_two
    (v : Visible) :
    B.memoryToPlusTwo (B.memory v) ∈ B.grading.gPosTwo :=
  B.memory_mem_plus_two v

/-- Local observers do not see the full five-grade state. -/
theorem local_reduction
    (v : Visible) :
    B.visibleState v ∈ B.grading.gZero :=
  B.visible_mem_zero v

/-- The hidden/memory data are part of the enlarged algebraic state. -/
theorem full_ledger
    (v : Visible) :
    B.memoryToPlusTwo (B.memory v) ∈ B.grading.gPosTwo :=
  B.memory_mem_plus_two v

end BlackHoleFiveGradeLedger

/-! ## 5. Conserved information ledger -/

/--
A finite information ledger with a visible component and a grade-two reservoir.

This is the algebraic accounting shape of the black-hole sketch:

* a local/exterior observer reads `visible`;
* the five-grade ledger also carries `gradeTwo`;
* the full readout `total = visible + gradeTwo` is conserved.
-/
structure GradeTwoInformationLedger
    (State Info : Type*) [AddCommGroup Info] where
  total : State → Info
  visible : State → Info
  gradeTwo : State → Info

  /-- Total information decomposes into visible plus grade-two reservoir. -/
  total_eq_visible_plus_gradeTwo :
    ∀ s : State, total s = visible s + gradeTwo s

  /-- Evolution/flow of states. -/
  evolution : ℝ → State → State

  /-- The extended total information is conserved. -/
  total_conserved :
    ∀ t : ℝ, ∀ s : State, total (evolution t s) = total s

namespace GradeTwoInformationLedger

variable {State Info : Type*} [AddCommGroup Info]
variable (A : GradeTwoInformationLedger State Info)

/-- Local visible loss between a state and its evolution. -/
def visibleLoss
    (t : ℝ)
    (s : State) : Info :=
  A.visible s - A.visible (A.evolution t s)

/-- Grade-two gain between a state and its evolution. -/
def gradeTwoGain
    (t : ℝ)
    (s : State) : Info :=
  A.gradeTwo (A.evolution t s) - A.gradeTwo s

/--
Conservation theorem:

visible information lost by the three-graded/exterior observer is exactly
gained by the grade-two reservoir.
-/
theorem visibleLoss_eq_gradeTwoGain
    (t : ℝ)
    (s : State) :
    A.visibleLoss t s = A.gradeTwoGain t s := by
  dsimp [visibleLoss, gradeTwoGain]
  have h0 := A.total_eq_visible_plus_gradeTwo s
  have h1 := A.total_eq_visible_plus_gradeTwo (A.evolution t s)
  have hc := A.total_conserved t s
  have h :
      A.visible (A.evolution t s) +
          A.gradeTwo (A.evolution t s) =
        A.visible s + A.gradeTwo s := by
    rw [← h1, hc, h0]
  rw [sub_eq_sub_iff_add_eq_add]
  rw [add_comm (A.gradeTwo (A.evolution t s)) (A.visible (A.evolution t s))]
  exact h.symm

/-- The finite iterate of the supplied evolution map. -/
def stateAt
    (step : ℝ)
    (s : State) : ℕ → State
  | 0 => s
  | n + 1 => A.evolution step (stateAt step s n)

/-- Total information is conserved along every finite iterate. -/
theorem total_stateAt
    (step : ℝ)
    (s : State)
    (n : ℕ) :
    A.total (A.stateAt step s n) = A.total s := by
  induction n with
  | zero => rfl
  | succ n ih =>
      dsimp [stateAt]
      rw [A.total_conserved step (A.stateAt step s n), ih]

/--
Recursive compensation theorem: after any finite number of evolution steps,
visible loss equals grade-two reservoir gain.
-/
theorem recursive_visibleLoss_eq_gradeTwoGain
    (step : ℝ)
    (s : State)
    (n : ℕ) :
    A.visible s - A.visible (A.stateAt step s n) =
      A.gradeTwo (A.stateAt step s n) - A.gradeTwo s := by
  have h0 := A.total_eq_visible_plus_gradeTwo s
  have h1 := A.total_eq_visible_plus_gradeTwo (A.stateAt step s n)
  have hc := A.total_stateAt step s n
  have h :
      A.visible (A.stateAt step s n) + A.gradeTwo (A.stateAt step s n) =
        A.visible s + A.gradeTwo s := by
    rw [← h1, hc, h0]
  rw [sub_eq_sub_iff_add_eq_add]
  rw [add_comm (A.gradeTwo (A.stateAt step s n)) (A.visible (A.stateAt step s n))]
  exact h.symm

end GradeTwoInformationLedger

/-! ## 6. BPS/central-charge bound socket -/

/--
A BPS/central-charge bound.

This is the formal statement that a mass/energy readout is bounded below by a
central or grade-two charge readout.

The structure is intentionally scalar and witness-gated. A concrete
supergravity, Virasoro, or horizon model supplies the charge norm and the proof
of the inequality.
-/
structure BPSBoundDatum
    (State : Type*) where
  /-- Mass/energy readout. -/
  mass : State → ℝ

  /-- Central-charge or grade-two charge norm. -/
  centralNorm : State → ℝ

  /-- Positivity of the central/grade-two charge norm. -/
  centralNorm_nonneg :
    ∀ s : State, 0 ≤ centralNorm s

  /-- BPS inequality `|Z| ≤ M`, encoded by the supplied charge norm. -/
  bps_bound :
    ∀ s : State, centralNorm s ≤ mass s

/-- A state saturates the BPS bound. -/
def IsBPS
    {State : Type*}
    (B : BPSBoundDatum State)
    (s : State) : Prop :=
  B.mass s = B.centralNorm s

namespace BPSBoundDatum

variable {State : Type*}
variable (B : BPSBoundDatum State)

/-- The central/grade-two charge norm is nonnegative. -/
theorem centralNorm_nonnegative
    (s : State) :
    0 ≤ B.centralNorm s :=
  B.centralNorm_nonneg s

/-- The mass is bounded below by the central/grade-two charge norm. -/
theorem centralNorm_le_mass
    (s : State) :
    B.centralNorm s ≤ B.mass s :=
  B.bps_bound s

/-- A BPS state has nonnegative mass. -/
theorem mass_nonneg_of_BPS
    {s : State}
    (h : IsBPS B s) :
    0 ≤ B.mass s := by
  rw [h]
  exact B.centralNorm_nonnegative s

end BPSBoundDatum

/-! ## 7. BPS comparison consequence -/

/--
If two BPS data saturate their bounds at the same state, ordering their central
norm readouts orders their mass readouts at that state.
-/
theorem mass_le_of_saturated_and_centralNorm_le
    {State : Type*}
    (B₁ B₂ : BPSBoundDatum State)
    (s : State)
    (h₁ : IsBPS B₁ s)
    (h₂ : IsBPS B₂ s)
    (hNorm : B₁.centralNorm s ≤ B₂.centralNorm s) :
    B₁.mass s ≤ B₂.mass s := by
  rw [h₁, h₂]
  exact hNorm

theorem fiveGradeDefectAbsorption_mem_plusTwo :
  ∀ (L State Defect : Type*)
    [AddCommGroup L] [Module ℝ L] [LieRing L] [LieAlgebra ℝ L]
    [AddCommGroup Defect] [Module ℝ Defect],
  ∀ G : FiveGrading L,
  ∀ D : ThreeGradeClosureDefect State Defect,
  ∀ A : DefectAbsorbedInPlusTwo L State Defect G D,
  ∀ s : State,
    A.defectToPlusTwo (D.defect s) ∈ G.gPosTwo := by
  intro L State Defect _ _ _ _ _ _ G D A s
  exact A.defect_is_plus_two_memory s

theorem bpsBound_properties
    {State : Type*} (B : BPSBoundDatum State) :
    (∀ s : State, 0 ≤ B.centralNorm s) ∧
      (∀ s : State, B.centralNorm s ≤ B.mass s) := by
  exact ⟨B.centralNorm_nonnegative, B.centralNorm_le_mass⟩

/-! ## 8. Concrete `M₄(ℝ)` five-graded Lie algebra realization -/

section ConcreteMat4FiveGrading

attribute [local instance 100] LieRing.ofAssociativeRing

private def mat4Height : Fin 4 → ℤ
  | 0 => 1
  | 1 => 0
  | 2 => 0
  | 3 => -1

private lemma mat4Height_diff_mem (i j : Fin 4) :
    mat4Height i - mat4Height j = -2 ∨
      mat4Height i - mat4Height j = -1 ∨
      mat4Height i - mat4Height j = 0 ∨
      mat4Height i - mat4Height j = 1 ∨
      mat4Height i - mat4Height j = 2 := by
  fin_cases i <;> fin_cases j <;> decide

/-- Grade-`k` submodule of `M₄(ℝ)` under `mat4Height i - mat4Height j = k`. -/
def mat4GradeSubmodule (k : ℤ) : Submodule ℝ (Matrix (Fin 4) (Fin 4) ℝ) where
  carrier := {M | ∀ i j : Fin 4, mat4Height i - mat4Height j ≠ k → M i j = 0}
  zero_mem' := fun _ _ _ => rfl
  add_mem' hX hY i j hij := by simp [hX i j hij, hY i j hij]
  smul_mem' c _ hX i j hij := by simp [hX i j hij]

/-- Orthogonal grade-`k` projection of `M : M₄(ℝ)`. -/
def mat4GradeProj (k : ℤ) (M : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => if mat4Height i - mat4Height j = k then M i j else 0

lemma mat4GradeProj_mem (k : ℤ) (M : Matrix (Fin 4) (Fin 4) ℝ) :
    mat4GradeProj k M ∈ mat4GradeSubmodule k := by
  intro i j hij
  simp [mat4GradeProj, hij]

/-- Lie bracket respects grade addition `[g_a, g_b] ⊆ g_{a + b}` in `M₄(ℝ)`. -/
theorem mat4GradeSubmodule_bracket {a b : ℤ}
    {X Y : Matrix (Fin 4) (Fin 4) ℝ}
    (hX : X ∈ mat4GradeSubmodule a) (hY : Y ∈ mat4GradeSubmodule b) :
    ⁅X, Y⁆ ∈ mat4GradeSubmodule (a + b) := by
  intro i j hij
  have hmul : ∀ (A B : Matrix (Fin 4) (Fin 4) ℝ),
      (∀ i l, mat4Height i - mat4Height l ≠ a → A i l = 0) →
      (∀ l j, mat4Height l - mat4Height j ≠ b → B l j = 0) →
      (A * B) i j = 0 := by
    intro A B hA hB
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases ha : mat4Height i - mat4Height l = a
    · have hb : mat4Height l - mat4Height j ≠ b := fun hb' => hij (by omega)
      simp [hB l j hb]
    · simp [hA i l ha]
  have hXY : (X * Y) i j = 0 := hmul X Y hX hY
  have hYX : (Y * X) i j = 0 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hb : mat4Height i - mat4Height l = b
    · have ha : mat4Height l - mat4Height j ≠ a := fun ha' => hij (by omega)
      simp [hX l j ha]
    · simp [hY i l hb]
  change (X * Y - Y * X) i j = 0
  simp [hXY, hYX]

private def mat4GradeEquiv :
    Matrix (Fin 4) (Fin 4) ℝ ≃ₗ[ℝ]
      ((((mat4GradeSubmodule (-2) × mat4GradeSubmodule (-1)) × mat4GradeSubmodule 0) ×
        mat4GradeSubmodule 1) × mat4GradeSubmodule 2) where
  toFun M :=
    ((((⟨mat4GradeProj (-2) M, mat4GradeProj_mem _ M⟩,
        ⟨mat4GradeProj (-1) M, mat4GradeProj_mem _ M⟩),
        ⟨mat4GradeProj 0 M, mat4GradeProj_mem _ M⟩),
        ⟨mat4GradeProj 1 M, mat4GradeProj_mem _ M⟩),
        ⟨mat4GradeProj 2 M, mat4GradeProj_mem _ M⟩)
  invFun v :=
    (((((v.1.1.1.1 : Matrix (Fin 4) (Fin 4) ℝ) + (v.1.1.1.2 : Matrix (Fin 4) (Fin 4) ℝ)) +
        (v.1.1.2 : Matrix (Fin 4) (Fin 4) ℝ)) + (v.1.2 : Matrix (Fin 4) (Fin 4) ℝ)) +
        (v.2 : Matrix (Fin 4) (Fin 4) ℝ))
  map_add' M N := by
    ext <;> simp [mat4GradeProj] <;> split_ifs <;> ring
  map_smul' c M := by
    ext <;> simp [mat4GradeProj] <;> split_ifs <;> ring
  left_inv M := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mat4GradeProj, mat4Height]
  right_inv v := by
    rcases v with ⟨⟨⟨⟨x2n, x1n⟩, x0⟩, x1p⟩, x2p⟩
    ext i j <;> simp only [mat4GradeProj, Matrix.of_apply, Matrix.add_apply] <;>
      · have hmem2n := x2n.2 i j
        have hmem1n := x1n.2 i j
        have hmem0 := x0.2 i j
        have hmem1p := x1p.2 i j
        have hmem2p := x2p.2 i j
        rcases mat4Height_diff_mem i j with h | h | h | h | h <;>
          simp [h, hmem2n, hmem1n, hmem0, hmem1p, hmem2p]

/-- Concrete nontrivial five-grading on `gl₄(ℝ) = M₄(ℝ)`. -/
def mat4FiveGrading : FiveGrading (Matrix (Fin 4) (Fin 4) ℝ) where
  gNegTwo := mat4GradeSubmodule (-2)
  gNegOne := mat4GradeSubmodule (-1)
  gZero := mat4GradeSubmodule 0
  gPosOne := mat4GradeSubmodule 1
  gPosTwo := mat4GradeSubmodule 2
  decomposition := mat4GradeEquiv
  decomposition_symm_apply _ := rfl
  bracket_neg_one_pos_one _ _ hX hY := by
    simpa using mat4GradeSubmodule_bracket hX hY
  bracket_zero_zero _ _ hX hY := by
    simpa using mat4GradeSubmodule_bracket hX hY
  bracket_pos_one_pos_one _ _ hX hY := by
    simpa using mat4GradeSubmodule_bracket hX hY
  bracket_neg_one_neg_one _ _ hX hY := by
    simpa using mat4GradeSubmodule_bracket hX hY
  bracket_zero_pos_two _ _ hX hY := by
    simpa using mat4GradeSubmodule_bracket hX hY
  bracket_zero_neg_two _ _ hX hY := by
    simpa using mat4GradeSubmodule_bracket hX hY
  bracket_pos_two_pos_two_zero X Y hX hY := by
    have h4 : ⁅X, Y⁆ ∈ mat4GradeSubmodule 4 := by
      simpa using mat4GradeSubmodule_bracket hX hY
    ext i j
    apply h4 i j
    rcases mat4Height_diff_mem i j with h | h | h | h | h <;> omega

/-- Nontriviality witness: `⁅E₀₁, E₁₃⁆ = E₀₃ ≠ 0` lands genuinely in `g₊₂`. -/
theorem mat4FiveGrading_nontrivial_defect_absorption :
    ∃ X Y : Matrix (Fin 4) (Fin 4) ℝ,
      X ∈ mat4FiveGrading.gPosOne ∧
      Y ∈ mat4FiveGrading.gPosOne ∧
      ⁅X, Y⁆ ∈ mat4FiveGrading.gPosTwo ∧
      ⁅X, Y⁆ ≠ 0 := by
  let X : Matrix (Fin 4) (Fin 4) ℝ := Matrix.single 0 1 1
  let Y : Matrix (Fin 4) (Fin 4) ℝ := Matrix.single 1 3 1
  have hX : X ∈ mat4FiveGrading.gPosOne := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [X, Matrix.single, mat4Height] at hij ⊢
  have hY : Y ∈ mat4FiveGrading.gPosOne := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [Y, Matrix.single, mat4Height] at hij ⊢
  have hXY : ⁅X, Y⁆ ∈ mat4FiveGrading.gPosTwo :=
    mat4FiveGrading.pos_one_pos_one_mem_pos_two hX hY
  have hne : ⁅X, Y⁆ ≠ 0 := by
    intro h0
    have h03 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 0 3) h0
    change (X * Y - Y * X) 0 3 = 0 at h03
    simp [X, Y, Matrix.mul_apply, Matrix.single] at h03
  exact ⟨X, Y, hX, hY, hXY, hne⟩

/-- Non-commutativity witness in `M₄(ℝ)` directly from `mat4FiveGrading_nontrivial_defect_absorption`. -/
theorem mat4_noncommute :
    ∃ A B : Matrix (Fin 4) (Fin 4) ℝ, A * B ≠ B * A := by
  obtain ⟨X, Y, _, _, _, hne⟩ := mat4FiveGrading_nontrivial_defect_absorption
  exact ⟨X, Y, sub_ne_zero.mp hne⟩

end ConcreteMat4FiveGrading

end InfoGeometry.OperatorAlgebra.FiveGradedDefectAbsorption
