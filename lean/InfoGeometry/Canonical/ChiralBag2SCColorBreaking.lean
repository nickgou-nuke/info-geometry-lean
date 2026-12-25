/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Tactic
import Mathlib.Algebra.Lie.Subalgebra
import InfoGeometry.Algebra.SpecialUnitary
import InfoGeometry.Algebra.GellMannBasis
import InfoGeometry.Algebra.StructureConstants
import InfoGeometry.Algebra.GellMannTraceOrthogonality
import InfoGeometry.Algebra.GellMannBridge
import InfoGeometry.Physics.GellMannSU3
import InfoGeometry.Canonical.QutritGellMannCasimir
import InfoGeometry.Physics.QCDColorCARAnyonBridge
import InfoGeometry.Superalgebra.GurseyGunaydin1973_1974OctonionQuarks

/-!
# 2SC Color-Superconducting Symmetry Breaking (`su(3)_c → su(2)_c`)

Formalizes the algebraic symmetry-breaking structure of a two-flavor
color-superconducting (2SC) diquark condensate along color direction 3
on the repository's anti-Hermitian Gell-Mann basis `gellMann1..gellMann8`:

1. **Diquark Condensate & Fundamental Equivalence**:
   Under the infinitesimal `su(3)` action `diquarkAction T Δ = T * Δ + Δ * Tᵀ`
   on the antisymmetric color-3 diquark matrix `diquarkEps3` (corresponding to
   `ε_{3ij}`), an element `T : su (Fin 3)` annihilates `diquarkEps3` if and
   only if `T.val.mulVec color3Vec = 0`.
2. **Exact `3 + 5 = 8` Split**:
   The unbroken stabilizer `su2ColorStabilizer : LieSubalgebra ℝ (su (Fin 3))`
   is spanned by `{gellMann1, gellMann2, gellMann3}` (`finrank = 3`), while the
   five generators `gellMann4..gellMann8` act non-trivially on `diquarkEps3` and
   carry diagonal real gluon mass-squared Gramian weights `(1, 1, 1, 1, 4/3)`,
   summing to the `16/3` quadratic Casimir weight.
3. **Unbroken Non-Abelian Gluon Self-Interaction**:
   Inside `su2ColorStabilizer`, `⁅gellMann1, gellMann2⁆ = (2 : ℝ) • gellMann3 ≠ 0`
   and `StructureConstants.f 0 1 2 = 2 ≠ 0`, bridged to `gl1 * gl2 - gl2 * gl1`.
4. **Octonionic Color-3 Pairing Anchor**:
   Connects `diquarkEps3` to the Gürsey–Günaydin split-octonion pairing
   `COct.u1 * COct.u2 = COct.u3Star` and `COct.baryon_singlet_projection`.

## Epistemic Boundary

These theorems establish exact finite-dimensional Lie-algebraic and
representation-theoretic identities on `su (Fin 3)` and `Matrix (Fin 3) (Fin 3) ℂ`.
They do not derive the 2SC gap from a full non-perturbative 4D QCD path integral.
-/

noncomputable section

namespace InfoGeometry.Canonical.ChiralBag2SCColorBreaking

open Matrix
open Complex
open InfoGeometry.Algebra
open InfoGeometry.Algebra.GellMann
open InfoGeometry.Algebra.StructureConstants
open InfoGeometry.Algebra.GellMannTraceOrthogonality
open InfoGeometry.Algebra.Bridge
open InfoGeometry.Physics.GellMannSU3
open InfoGeometry.Canonical.QutritGellMannCasimir
open InfoGeometry.Physics.QCDColorCARAnyonBridge
open InfoGeometry.Superalgebra.GurseyGunaydin1973_1974

open scoped COct

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Color-3 fundamental reference vector `e₃ = (0, 0, 1)ᵀ` in `ℂ³`. -/
def color3Vec : Fin 3 → ℂ := ![0, 0, 1]

/-- Antisymmetric color-3 diquark condensate matrix `(ε₃)_{ij} = ε_{3ij}`. -/
def diquarkEps3 : Matrix (Fin 3) (Fin 3) ℂ := !![0, 1, 0; -1, 0, 0; 0, 0, 0]

/-- Infinitesimal `su(3)` action `T ↦ T Δ + Δ Tᵀ` on antisymmetric
diquark matrices `Δ` in the `3 ⊗_a 3` representation. -/
def diquarkAction (T Δ : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  T * Δ + Δ * Tᵀ

/-- Matrix realization of the first anti-Hermitian Gell-Mann generator. -/
def gellMann1Mat : Matrix (Fin 3) (Fin 3) ℂ := (gellMann1 : su (Fin 3)).val

/-- Matrix realization of the second anti-Hermitian Gell-Mann generator. -/
def gellMann2Mat : Matrix (Fin 3) (Fin 3) ℂ := (gellMann2 : su (Fin 3)).val

/-- Explicit non-commutativity witness on `Matrix (Fin 3) (Fin 3) ℂ`
using `gellMann1Mat` and `gellMann2Mat`. -/
theorem gell_mann1_gell_mann2_noncomm :
    gellMann1Mat * gellMann2Mat ≠ gellMann2Mat * gellMann1Mat := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp [gellMann1Mat, gellMann2Mat, gellMann1, gellMann2, Matrix.mul_apply,
    Fin.sum_univ_three] at h00
  have hI : Complex.I = -Complex.I := h00
  have h2I : (2 : ℂ) * Complex.I = 0 := by
    calc
      (2 : ℂ) * Complex.I = Complex.I + Complex.I := by ring
      _ = Complex.I + -Complex.I := by nth_rw 2 [hI]
      _ = 0 := by ring
  have hne : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  exact hne h2I

/-- Trap T16 non-commutativity witness for `Matrix (Fin 3) (Fin 3) ℂ`. -/
theorem su3_matrix_noncomm_witness :
    ∃ A B : Matrix (Fin 3) (Fin 3) ℂ, A * B ≠ B * A :=
  ⟨gellMann1Mat, gellMann2Mat, gell_mann1_gell_mann2_noncomm⟩

/-- Unbroken `su(2)_c` stabilizer Lie subalgebra fixing `color3Vec`. -/
def su2ColorStabilizer : LieSubalgebra ℝ (su (Fin 3)) where
  carrier := { T : su (Fin 3) | T.val.mulVec color3Vec = 0 }
  zero_mem' := by
    simp
  add_mem' := by
    intro A B hA hB
    change (A.val + B.val).mulVec color3Vec = 0
    rw [Matrix.add_mulVec, hA, hB, add_zero]
  smul_mem' := by
    intro c A hA
    change (c • A.val).mulVec color3Vec = 0
    rw [Matrix.smul_mulVec, hA, smul_zero]
  lie_mem' := by
    intro A B hA hB
    change (A.val * B.val - B.val * A.val).mulVec color3Vec = 0
    rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      hB, hA, Matrix.mulVec_zero, Matrix.mulVec_zero, sub_self]

/-- Real symmetric gluon mass-squared Gramian entry induced by the color-3
symmetry-breaking vector `color3Vec`. -/
def gluonMassSqEntry (a b : Fin 8) : ℝ :=
  (star ((gellMann a).val.mulVec color3Vec) ⬝ᵥ (gellMann b).val.mulVec color3Vec).re

/-- Indices `{0, 1, 2}` corresponding to the unbroken `su(2)_c` generators
`gellMann1`, `gellMann2`, `gellMann3`. -/
def unbrokenIndices : Finset (Fin 8) := {0, 1, 2}

/-- Indices `{3, 4, 5, 6, 7}` corresponding to the five broken generators
`gellMann4..gellMann8`. -/
def brokenIndices : Finset (Fin 8) := {3, 4, 5, 6, 7}

private lemma diquark_action_eps3_entries (T : Matrix (Fin 3) (Fin 3) ℂ) :
    diquarkAction T diquarkEps3 =
      !![0, T 0 0 + T 1 1, T 2 1;
        -(T 0 0 + T 1 1), 0, -T 2 0;
        -T 2 1, T 2 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diquarkAction, diquarkEps3, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.vecMul, dotProduct]

/-- For any `T ∈ su (Fin 3)`, the diquark condensate action `T ε₃ + ε₃ Tᵀ`
vanishes if and only if `T` annihilates `color3Vec`. -/
theorem diquark_action_eps3_eq_zero_iff_mul_vec_color3_vec (T : su (Fin 3)) :
    diquarkAction T.val diquarkEps3 = 0 ↔ T.val.mulVec color3Vec = 0 := by
  have hdag : T.valᴴ = -T.val := T.property.1
  have htr : T.val.trace = 0 := T.property.2
  have h20 : T.val 2 0 = -star (T.val 0 2) := by
    have h := congrFun (congrFun hdag 2) 0
    simp only [Matrix.conjTranspose_apply, Matrix.neg_apply] at h
    calc
      T.val 2 0 = -(-T.val 2 0) := by ring
      _ = -star (T.val 0 2) := by rw [← h]
  have h21 : T.val 2 1 = -star (T.val 1 2) := by
    have h := congrFun (congrFun hdag 2) 1
    simp only [Matrix.conjTranspose_apply, Matrix.neg_apply] at h
    calc
      T.val 2 1 = -(-T.val 2 1) := by ring
      _ = -star (T.val 1 2) := by rw [← h]
  have h01_trace : T.val 0 0 + T.val 1 1 = -T.val 2 2 := by
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_three] at htr
    linear_combination htr
  constructor
  · intro hact
    rw [diquark_action_eps3_entries] at hact
    have h01 : T.val 0 0 + T.val 1 1 = 0 := by
      simpa using congrFun (congrFun hact 0) 1
    have h02 : T.val 2 1 = 0 := by
      simpa using congrFun (congrFun hact 0) 2
    have h21' : T.val 2 0 = 0 := by
      simpa using congrFun (congrFun hact 2) 1
    have hz02 : T.val 0 2 = 0 := by
      rw [h20, neg_eq_zero, star_eq_zero] at h21'
      exact h21'
    have hz12 : T.val 1 2 = 0 := by
      rw [h21, neg_eq_zero, star_eq_zero] at h02
      exact h02
    have hz22 : T.val 2 2 = 0 := by
      rw [h01] at h01_trace
      exact neg_eq_zero.mp h01_trace.symm
    ext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, color3Vec, Fin.sum_univ_three, hz02, hz12, hz22]
  · intro hvec
    have hz02 : T.val 0 2 = 0 := by
      simpa [Matrix.mulVec, dotProduct, color3Vec, Fin.sum_univ_three] using congrFun hvec 0
    have hz12 : T.val 1 2 = 0 := by
      simpa [Matrix.mulVec, dotProduct, color3Vec, Fin.sum_univ_three] using congrFun hvec 1
    have hz22 : T.val 2 2 = 0 := by
      simpa [Matrix.mulVec, dotProduct, color3Vec, Fin.sum_univ_three] using congrFun hvec 2
    have hz20 : T.val 2 0 = 0 := by simp [h20, hz02]
    have hz21 : T.val 2 1 = 0 := by simp [h21, hz12]
    have hz01 : T.val 0 0 + T.val 1 1 = 0 := by simp [h01_trace, hz22]
    rw [diquark_action_eps3_entries]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hz01, hz20, hz21]

private lemma gell_mann_mul_vec_color3_eq_zero_iff (a : Fin 8) :
    (gellMann a).val.mulVec color3Vec = 0 ↔ a ∈ unbrokenIndices := by
  fin_cases a <;> dsimp
  · constructor
    · intro _; simp [unbrokenIndices]
    · intro _
      ext i; fin_cases i <;>
        simp [gellMann, gellMannArray, gellMann1, color3Vec, Matrix.mulVec, dotProduct,
          Fin.sum_univ_three]
  · constructor
    · intro _; simp [unbrokenIndices]
    · intro _
      ext i; fin_cases i <;>
        simp [gellMann, gellMannArray, gellMann2, color3Vec, Matrix.mulVec, dotProduct,
          Fin.sum_univ_three]
  · constructor
    · intro _; simp [unbrokenIndices]
    · intro _
      ext i; fin_cases i <;>
        simp [gellMann, gellMannArray, gellMann3, color3Vec, Matrix.mulVec, dotProduct,
          Fin.sum_univ_three]
  · constructor
    · intro h
      have h0 := congrFun h 0
      simp [gellMann, gellMannArray, gellMann4, color3Vec,
        Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0
    · intro h; simp [unbrokenIndices] at h
  · constructor
    · intro h
      have h0 := congrFun h 0
      simp [gellMann, gellMannArray, gellMann5, color3Vec,
        Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0
    · intro h; simp [unbrokenIndices] at h
  · constructor
    · intro h
      have h1 := congrFun h 1
      simp [gellMann, gellMannArray, gellMann6, color3Vec,
        Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h1
    · intro h; simp [unbrokenIndices] at h
  · constructor
    · intro h
      have h1 := congrFun h 1
      simp [gellMann, gellMannArray, gellMann7, color3Vec,
        Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h1
    · intro h; simp [unbrokenIndices] at h
  · constructor
    · intro h
      have h2 := congrFun h 2
      simp [gellMann, gellMannArray, gellMann8, color3Vec,
        Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h2
    · intro h; simp [unbrokenIndices] at h

/-- A Gell-Mann generator annihilates the 2SC diquark condensate `diquarkEps3`
(equivalently lies in `su2ColorStabilizer`) if and only if its index lies in
`unbrokenIndices = {0, 1, 2}`. -/
theorem gell_mann_annihilates_diquark_iff (a : Fin 8) :
    (diquarkAction (gellMann a).val diquarkEps3 = 0 ↔ a ∈ unbrokenIndices) ∧
    (gellMann a ∈ su2ColorStabilizer ↔ a ∈ unbrokenIndices) := by
  have h1 := diquark_action_eps3_eq_zero_iff_mul_vec_color3_vec (gellMann a)
  have h2 := gell_mann_mul_vec_color3_eq_zero_iff a
  refine ⟨h1.trans h2, ?_⟩
  change (gellMann a).val.mulVec color3Vec = 0 ↔ a ∈ unbrokenIndices
  exact h2

/-- A Gell-Mann generator breaks the 2SC diquark condensate `diquarkEps3`
if and only if its index lies in `brokenIndices = {3, 4, 5, 6, 7}`. -/
theorem gell_mann_breaks_diquark_iff (a : Fin 8) :
    diquarkAction (gellMann a).val diquarkEps3 ≠ 0 ↔ a ∈ brokenIndices := by
  rw [ne_eq, (gell_mann_annihilates_diquark_iff a).1]
  fin_cases a <;> simp [unbrokenIndices, brokenIndices]

private lemma gell_mann_123_mem_stabilizer :
    gellMann1 ∈ su2ColorStabilizer ∧
    gellMann2 ∈ su2ColorStabilizer ∧
    gellMann3 ∈ su2ColorStabilizer := by
  refine ⟨?_, ?_, ?_⟩
  · exact (gell_mann_annihilates_diquark_iff 0).2.mpr (by decide)
  · exact (gell_mann_annihilates_diquark_iff 1).2.mpr (by decide)
  · exact (gell_mann_annihilates_diquark_iff 2).2.mpr (by decide)

/-- The three unbroken Gell-Mann generators are ℝ-linearly independent. -/
theorem su2_generators_linear_independent :
    LinearIndependent ℝ ![gellMann1, gellMann2, gellMann3] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hmat : (∑ k : Fin 3, c k • (![gellMann1, gellMann2, gellMann3] k : su (Fin 3))).val = 0 := by
    rw [hc]
    rfl
  have h01 := congrFun (congrFun hmat 0) 1
  have h00 := congrFun (congrFun hmat 0) 0
  simp [Fin.sum_univ_three, gellMann1, gellMann2, gellMann3] at h01 h00
  have hc0 : c 0 = 0 := by
    have him := congrArg Complex.im h01
    simpa using him
  have hc1 : c 1 = 0 := by
    have hre := congrArg Complex.re h01
    simp at hre
    exact hre
  have hc2 : c 2 = 0 := h00
  fin_cases i <;> assumption

/-- The unbroken stabilizer `su2ColorStabilizer` equals the ℝ-linear span of
`{gellMann1, gellMann2, gellMann3}`, has linearly independent generators, and
has real dimension `3`. -/
theorem su2_color_stabilizer_eq_span :
    su2ColorStabilizer.toSubmodule = Submodule.span ℝ {gellMann1, gellMann2, gellMann3} ∧
    LinearIndependent ℝ ![gellMann1, gellMann2, gellMann3] ∧
    Module.finrank ℝ su2ColorStabilizer = 3 := by
  have hsub : su2ColorStabilizer.toSubmodule =
      Submodule.span ℝ {gellMann1, gellMann2, gellMann3} := by
    apply le_antisymm
    · intro T hT
      change T.val.mulVec color3Vec = 0 at hT
      have hdag : T.valᴴ = -T.val := T.property.1
      have htr : T.val.trace = 0 := T.property.2
      have hz02 : T.val 0 2 = 0 := by
        simpa [Matrix.mulVec, dotProduct, color3Vec, Fin.sum_univ_three] using congrFun hT 0
      have hz12 : T.val 1 2 = 0 := by
        simpa [Matrix.mulVec, dotProduct, color3Vec, Fin.sum_univ_three] using congrFun hT 1
      have hz22 : T.val 2 2 = 0 := by
        simpa [Matrix.mulVec, dotProduct, color3Vec, Fin.sum_univ_three] using congrFun hT 2
      have hz20 : T.val 2 0 = 0 := by
        have h := congrFun (congrFun hdag 2) 0
        simp [Matrix.conjTranspose_apply, hz02] at h
        exact h
      have hz21 : T.val 2 1 = 0 := by
        have h := congrFun (congrFun hdag 2) 1
        simp [Matrix.conjTranspose_apply, hz12] at h
        exact h
      have h11 : T.val 1 1 = -T.val 0 0 := by
        simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_three, hz22, add_zero] at htr
        exact eq_neg_of_add_eq_zero_right htr
      have h00re : (T.val 0 0).re = 0 := by
        have h := congrFun (congrFun hdag 0) 0
        have hre := congrArg Complex.re h
        simp [Matrix.conjTranspose_apply] at hre
        linarith
      have h00_eq : T.val 0 0 = ((T.val 0 0).im : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [h00re]
      have h10_eq : T.val 1 0 = -star (T.val 0 1) := by
        have h := congrFun (congrFun hdag 1) 0
        simp only [Matrix.conjTranspose_apply, Matrix.neg_apply] at h
        calc
          T.val 1 0 = -(-T.val 1 0) := by ring
          _ = -star (T.val 0 1) := by rw [← h]
      let c1 : ℝ := (T.val 0 1).im
      let c2 : ℝ := -(T.val 0 1).re
      let c3 : ℝ := (T.val 0 0).im
      have hT_eq : T = c1 • gellMann1 + c2 • gellMann2 + c3 • gellMann3 := by
        apply Subtype.ext
        rw [show (c1 • gellMann1 + c2 • gellMann2 + c3 • gellMann3).val =
            c1 • gellMann1.val + c2 • gellMann2.val + c3 • gellMann3.val from rfl]
        ext i j
        simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
        fin_cases i <;> fin_cases j <;> dsimp
        · rw [h00_eq]
          simp [c3, gellMann1, gellMann2, gellMann3]
        · apply Complex.ext <;> simp [c1, c2, c3, gellMann1, gellMann2, gellMann3]
        · simp [gellMann1, gellMann2, gellMann3, hz02]
        · rw [h10_eq]
          apply Complex.ext <;> simp [c1, c2, c3, gellMann1, gellMann2, gellMann3]
        · rw [h11, h00_eq]
          simp [c3, gellMann1, gellMann2, gellMann3]
        · simp [gellMann1, gellMann2, gellMann3, hz12]
        · simp [gellMann1, gellMann2, gellMann3, hz20]
        · simp [gellMann1, gellMann2, gellMann3, hz21]
        · simp [gellMann1, gellMann2, gellMann3, hz22]
      rw [hT_eq]
      have hg1 : gellMann1 ∈ Submodule.span ℝ
          ({gellMann1, gellMann2, gellMann3} : Set (su (Fin 3))) :=
        Submodule.subset_span (by simp)
      have hg2 : gellMann2 ∈ Submodule.span ℝ
          ({gellMann1, gellMann2, gellMann3} : Set (su (Fin 3))) :=
        Submodule.subset_span (by simp)
      have hg3 : gellMann3 ∈ Submodule.span ℝ
          ({gellMann1, gellMann2, gellMann3} : Set (su (Fin 3))) :=
        Submodule.subset_span (by simp)
      exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ hg1)
        (Submodule.smul_mem _ _ hg2)) (Submodule.smul_mem _ _ hg3)
    · rw [Submodule.span_le]
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact gell_mann_123_mem_stabilizer.1
      · exact gell_mann_123_mem_stabilizer.2.1
      · exact gell_mann_123_mem_stabilizer.2.2
  refine ⟨hsub, su2_generators_linear_independent, ?_⟩
  have hspan_range : Submodule.span ℝ (Set.range ![gellMann1, gellMann2, gellMann3]) =
      su2ColorStabilizer.toSubmodule := by
    rw [hsub]
    congr 1
    ext x
    simp only [Set.mem_range, Fin.exists_fin_succ, Matrix.cons_val_zero,
      Matrix.cons_val_succ, IsEmpty.exists_iff, or_false, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    tauto
  have hfin : Module.finrank ℝ su2ColorStabilizer.toSubmodule = 3 := by
    rw [← hspan_range, finrank_span_eq_card su2_generators_linear_independent, Fintype.card_fin]
  exact hfin

/-- Exact `3 + 5 = 8` partition of the eight Gell-Mann gluon generators into
unbroken (`{0, 1, 2}`) and broken (`{3, 4, 5, 6, 7}`) sectors. -/
theorem two_sc_three_plus_five_split :
    unbrokenIndices.card = 3 ∧
    brokenIndices.card = 5 ∧
    unbrokenIndices.card + brokenIndices.card = Fintype.card (Fin 8) ∧
    Disjoint unbrokenIndices brokenIndices ∧
    unbrokenIndices ∪ brokenIndices = Finset.univ := by
  decide

/-- Exact diagonal real gluon mass-squared Gramian spectrum in the 2SC phase:
vanishing on `{0, 1, 2}`, `1` on `{3, 4, 5, 6}`, `4 / 3` on `7`, and zero
off-diagonal mixings. -/
theorem gluon_mass_sq_entry_diag_spectrum (a b : Fin 8) :
    gluonMassSqEntry a a =
        (if a ∈ unbrokenIndices then 0 else if a = 7 then (4 / 3 : ℝ) else 1) ∧
      (a ≠ b → gluonMassSqEntry a b = 0) := by
  have hsqrt_sq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  constructor
  · fin_cases a <;>
      simp [gluonMassSqEntry, gellMann, gellMannArray, gellMann1, gellMann2, gellMann3,
        gellMann4, gellMann5, gellMann6, gellMann7, gellMann8, color3Vec, unbrokenIndices,
        Matrix.mulVec, dotProduct, Fin.sum_univ_three, Complex.conj_I]
    have hpos : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    field_simp [hpos]
    rw [show Real.sqrt 3 ^ 2 = 3 by rw [sq]; exact hsqrt_sq]
    norm_num
  · intro hab
    fin_cases a <;> fin_cases b <;>
      (try exact absurd rfl hab) <;>
      simp [gluonMassSqEntry, gellMann, gellMannArray, gellMann1, gellMann2, gellMann3,
        gellMann4, gellMann5, gellMann6, gellMann7, gellMann8, color3Vec,
        Matrix.mulVec, dotProduct, Fin.sum_univ_three, Complex.conj_I]

/-- Sum of the eight diagonal 2SC gluon mass-squared Gramian weights equals `16 / 3`,
matching the `(2, 2)` diagonal entry of `standard_gellMann_quadratic_casimir`. -/
theorem gluon_mass_sq_trace_eq_casimir :
    (∑ a : Fin 8, gluonMassSqEntry a a) = (16 / 3 : ℝ) ∧
    (∑ r : Fin 8, standardGellMannTracelessFamily r * standardGellMannTracelessFamily r) 2 2 =
      (16 / 3 : ℂ) := by
  constructor
  · have hdiag : ∀ a : Fin 8, gluonMassSqEntry a a =
        if a ∈ unbrokenIndices then 0 else if a = 7 then (4 / 3 : ℝ) else 1 :=
      fun a => (gluon_mass_sq_entry_diag_spectrum a a).1
    simp_rw [hdiag, Fin.sum_univ_eight, unbrokenIndices]
    norm_num
  · rw [standard_gellMann_quadratic_casimir]
    simp

/-- Trace orthogonality sum of squares on the unbroken vs. broken gluon sectors. -/
theorem unbroken_broken_trace_sum :
    (∑ a ∈ unbrokenIndices, Matrix.trace ((gellMann a).val * (gellMann a).val)) = (-6 : ℂ) ∧
    (∑ a ∈ brokenIndices, Matrix.trace ((gellMann a).val * (gellMann a).val)) = (-10 : ℂ) := by
  simp_rw [gellmann_trace_orthogonality]
  constructor
  · simp [unbrokenIndices]
    norm_num
  · simp [brokenIndices]
    norm_num

/-- Non-Abelian gluon self-interaction inside the unbroken `su(2)_c` sector:
explicit commutator `[g₁, g₂] = 2 g₃ ≠ 0`, `f 0 1 2 = 2 ≠ 0`, cyclic `su(2)`
brackets, and bridge to `QCDColorCARAnyonBridge.gellMann_su3_packet`. -/
theorem su2_unbroken_commutator_witness :
    ⁅gellMann1, gellMann2⁆ = (2 : ℝ) • gellMann3 ∧
    ⁅gellMann1, gellMann2⁆ ≠ 0 ∧
    StructureConstants.f 0 1 2 = 2 ∧
    StructureConstants.f 0 1 2 ≠ 0 ∧
    ⁅gellMann2, gellMann3⁆ = (2 : ℝ) • gellMann1 ∧
    ⁅gellMann3, gellMann1⁆ = (2 : ℝ) • gellMann2 ∧
    gl1 * gl2 - gl2 * gl1 = (2 * Complex.I) • gl3 := by
  have hc12 : ⁅gellMann1, gellMann2⁆ = (2 : ℝ) • gellMann3 := by
    have h := commutator_formula 0 1
    have h0 : gellMann 0 = gellMann1 := rfl
    have h1 : gellMann 1 = gellMann2 := rfl
    rw [h0, h1, Fin.sum_univ_eight] at h
    simpa [StructureConstants.f, gellMann, gellMannArray] using h
  have hc23 : ⁅gellMann2, gellMann3⁆ = (2 : ℝ) • gellMann1 := by
    have h := commutator_formula 1 2
    have h1 : gellMann 1 = gellMann2 := rfl
    have h2 : gellMann 2 = gellMann3 := rfl
    rw [h1, h2, Fin.sum_univ_eight] at h
    simpa [StructureConstants.f, gellMann, gellMannArray] using h
  have hc31 : ⁅gellMann3, gellMann1⁆ = (2 : ℝ) • gellMann2 := by
    have h := commutator_formula 2 0
    have h2 : gellMann 2 = gellMann3 := rfl
    have h0 : gellMann 0 = gellMann1 := rfl
    rw [h2, h0, Fin.sum_univ_eight] at h
    simpa [StructureConstants.f, gellMann, gellMannArray] using h
  have hne : ⁅gellMann1, gellMann2⁆ ≠ 0 := by
    intro hz
    rw [hc12] at hz
    have h00 := congrFun (congrFun (congrArg Subtype.val hz) 0) 0
    simp [gellMann3] at h00
  have hf : StructureConstants.f 0 1 2 = 2 := by simp [StructureConstants.f]
  refine ⟨hc12, hne, hf, by rw [hf]; norm_num, hc23, hc31, gellMann_su3_packet.1⟩

/-- Anchor connecting the 2SC antisymmetric color-3 diquark matrix `diquarkEps3`
to the Gürsey–Günaydin split-octonionic quark pairing `COct.u1 * COct.u2 = COct.u3Star`
and longitudinal baryon singlet contraction `COct.baryon_singlet_projection`. -/
theorem octonion_color3_diquark_anchor (a b : Fin 3 → ℂ) :
    COct.u1 * COct.u2 = COct.u3Star ∧
    COct.u1 * COct.u1 = 0 ∧
    COct.u2 * COct.u2 = 0 ∧
    -(COct.u0Star * (((a 0 • COct.u1 + a 1 • COct.u2) *
        (b 0 • COct.u1 + b 1 • COct.u2)) * COct.u3)) =
      (a ⬝ᵥ diquarkEps3.mulVec b) • COct.u0Star := by
  refine ⟨COct.split_cross_products.1, COct.split_cross_products.2.2.2.1,
    COct.split_cross_products.2.2.2.2.1, ?_⟩
  have hb := COct.baryon_singlet_projection (a 0) (a 1) 0 (b 0) (b 1) 0 0 0 1
  simp only [zero_smul, zero_add, add_zero, one_smul] at hb
  have hcoeff :
      a 0 * (b 1 * 1 - 0 * 0) + a 1 * (0 * 0 - b 0 * 1) + 0 * (b 0 * 0 - b 1 * 0) =
        a ⬝ᵥ diquarkEps3.mulVec b := by
    simp [diquarkEps3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  rw [hcoeff] at hb
  exact hb

end InfoGeometry.Canonical.ChiralBag2SCColorBreaking

end noncomputable section
