/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib
import SelfReference.AgentMathCausalPoset
import SelfReference.AgentMemoryTopology
import SelfReference.AgentMemoryRipsRealization
import InfoGeometry.Topology.KleinBottleCanonicalCarrier
import DAG.DiracLaplacian
import DAG.GraphHodge
import DAG.TwoComplex
import InfoGeometry.OperatorAlgebra.PeirceSpine.Basic
import InfoGeometry.OperatorAlgebra.PeirceDefectBridge

/-!
# Agent Topology & DAG Dirac–Peirce Spine Bridge (Bridges I & K)

Upstream synthesis connecting the verified `SelfReference` agent mathematics
series, the canonical compact Möbius-glued Klein-bottle carrier, and the finite
`DAG.DiracLaplacian` block-diagonal Hodge calculus into `PeirceSpine` /
`PeirceDefectBridge` without introducing new carrier types or cyclic imports:

1. **Bridge I (Agent Causal Poset & Rips Persistence ↔ Klein Bottle Canonical Carrier):**
   - `agentCausal_monotone_into_preorder`: generic order-preserving lift from the
     80-node `SelfReference.AgentMathCausalPoset.CausallyPrecedes` DAG into any
     preorder via `Monotone (f : ℕ → α)`.
   - `agentCausalToSpineRank` & `agentCausalToSpineRank_monotone`: canonical monotone
     projection `Fin 82 → Fin 12` aligned with `MasterSpineNode.rank` (`8` and `10`).
   - `rips_nerve_geometric_and_interleaving_stability`: pairs the natural homology
     isomorphism `|nerve| ≅ memoryRipsGeometricFiltration` with the `4ε`
     `PersistenceInterleaving` stability witness for `ε`-close point clouds.
   - `kleinBottle_canonical_bijective_compact_bridge`: packages compactness of
     `MobiusGluedObj` with continuity and bijectivity of `mobiusGluedToCanonical.hom`
     onto `TopCat.of CanonicalKleinBottle`.
2. **Bridge K (`DAG.DiracLaplacian` & `DAG.GraphHodge` ↔ `PeirceSpine` `oddGrade` / `genV`):**
   - `dagDirac_hodge_block_diagonal_certificates`: bundles the `D² = Δ₀ ⊕ Δ₁^down`
     block-diagonal and trace certificates across `chainComplex`, `triangleComplex`,
     and `digonComplex` (`canonicalDigonComplex`).
   - `graphDirac_peirce_oddGrade_bridge`: proves for any idempotent `P` and
     Peirce-odd operator `D` (`P * D * P = 0`, `(1 - P) * D * (1 - P) = 0`) that
     `PeirceSpine.oddGrade P D = D`, `D * D = PeirceSpine.genV P D D`,
     `PeirceSpine.oddGrade P (D * D) = 0`, and `P * (D * D) * P = conePlus P D * coneMinus P D`,
     followed by concrete `DAG.DiracLaplacian` instantiations on `digonComplex`
     and `chainComplex` matching `laplacian0` without `native_decide`.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Canonical.AgentTopologySpineBridge

/-! ## Bridge I: Agent Causal Poset & Rips Persistence ↔ Klein Bottle Carrier -/

section BridgeI_AgentTopology

open scoped NNReal
open CategoryTheory
open SelfReference.AgentMathCausalPoset
open SelfReference.AgentMemoryTopology.PointCloud
open InfoGeometry.Topology.KleinBottleCanonicalCarrier

universe u v

/-- Any monotone map out of `ℕ` into a preorder `α` preserves the transitive
causal order `CausallyPrecedes` on the 80-node `AgentMathCausalPoset`. -/
theorem agentCausal_monotone_into_preorder {α : Type*} [Preorder α]
    (f : ℕ → α) (hf : Monotone f) {u v : Fin 82}
    (h : CausallyPrecedes u v) :
    f u.val ≤ f v.val :=
  hf (rank_monotone_of_causal h)

/-- Canonical monotone projection of the 80-node `AgentMathCausalPoset` into
the 12-rank `MasterSpineNode` index space (`8` for the agent/Markov execution
lane and `10` for cross-pillar bridge completions). -/
def agentCausalToSpineRank (x : Fin 82) : Fin 12 :=
  if x.val < 72 then ⟨8, by decide⟩ else ⟨10, by decide⟩

/-- The canonical rank projection `agentCausalToSpineRank` is monotone with
respect to `CausallyPrecedes` across all 80 nodes and 142 `dependsOn` edges. -/
theorem agentCausalToSpineRank_monotone {u v : Fin 82}
    (h : CausallyPrecedes u v) :
    agentCausalToSpineRank u ≤ agentCausalToSpineRank v := by
  have huv : u.val ≤ v.val := rank_monotone_of_causal h
  unfold agentCausalToSpineRank
  split_ifs with hu hv
  · exact le_rfl
  · exact Fin.mk_le_mk.mpr (by omega)
  · omega
  · exact le_rfl

/-- Combined Rips geometric-realization homology isomorphism and `4ε` persistence
interleaving stability for `ε`-close point-cloud encodings. -/
theorem rips_nerve_geometric_and_interleaving_stability
    {V : Type u} {X : Type v} [DecidableEq V] [PseudoMetricSpace X]
    (vertices : Finset V) (encode other : V → X) (ε : ℝ≥0)
    (hclose : ∀ x ∈ vertices, dist (encode x) (other x) ≤ (ε : ℝ))
    (k : ℕ) :
    Nonempty
      (memoryRipsFaceNerveFiltration vertices encode ⋙
          SSet.toTop ⋙
          (AlgebraicTopology.singularHomologyFunctor.{u, u, u + 1}
            AddCommGrpCat.{u} k).obj (AddCommGrpCat.of (ULift.{u} ℤ)) ≅
        memoryRipsGeometricFiltration vertices encode ⋙
          (AlgebraicTopology.singularHomologyFunctor.{u, u, u + 1}
            AddCommGrpCat.{u} k).obj (AddCommGrpCat.of (ULift.{u} ℤ))) ∧
    Nonempty
      (memoryRipsFaceNerveFiltration vertices other ⋙
          SSet.toTop ⋙
          (AlgebraicTopology.singularHomologyFunctor.{u, u, u + 1}
            AddCommGrpCat.{u} k).obj (AddCommGrpCat.of (ULift.{u} ℤ)) ≅
        memoryRipsGeometricFiltration vertices other ⋙
          (AlgebraicTopology.singularHomologyFunctor.{u, u, u + 1}
            AddCommGrpCat.{u} k).obj (AddCommGrpCat.of (ULift.{u} ℤ))) ∧
    ∃ il : PersistenceInterleaving
        (memoryRipsFaceNerveHomology vertices encode k)
        (memoryRipsFaceNerveHomology vertices other k) ε,
      ∀ r : ℝ≥0,
        il.1.1.app r ≫ il.1.2.app (r + 2 * ε) =
          (memoryRipsFaceNerveHomology vertices encode k).map
            (homOfLE (show r ≤ (r + 2 * ε) + 2 * ε from by
              exact (le_add_of_nonneg_right (show 0 ≤ 2 * ε by positivity)).trans
                (le_add_of_nonneg_right (show 0 ≤ 2 * ε by positivity)))) :=
  ⟨⟨memoryRipsFaceNerveToTopHomology_natIso_geometric vertices encode k⟩,
   ⟨memoryRipsFaceNerveToTopHomology_natIso_geometric vertices other k⟩,
   ⟨memoryRipsFaceNerveHomology_perturbationInterleaving vertices encode other ε hclose k,
    fun r =>
      (memoryRipsFaceNerveHomology_perturbationInterleaving
        vertices encode other ε hclose k).2.1 r⟩⟩

/-- Canonical Klein-bottle quotient bridge: the Möbius-glued pushout carrier is
compact and maps continuously and bijectively onto `TopCat.of CanonicalKleinBottle`. -/
theorem kleinBottle_canonical_bijective_compact_bridge :
    CompactSpace MobiusGluedObj ∧
    Continuous mobiusGluedToCanonical.hom ∧
    Function.Bijective mobiusGluedToCanonical.hom :=
  ⟨mobiusGlued_compactSpace,
   mobiusGluedToCanonical.hom.continuous,
   ⟨mobiusGluedToCanonical_injective, mobiusGluedToCanonical_surjective⟩⟩

end BridgeI_AgentTopology

/-! ## Bridge K: `DAG.DiracLaplacian` & `DAG.GraphHodge` ↔ Peirce `oddGrade` / `genV` -/

section BridgeK_DiracPeirce

open InfoGeometry.OperatorAlgebra.PeirceSpine
open InfoGeometry.OperatorAlgebra.PeirceDefectBridge

/-- Combined block-diagonal Hodge certificates `D² = Δ₀ ⊕ Δ₁^down` and trace
identity across the three canonical `DAG.DiracLaplacian` two-complexes. -/
theorem dagDirac_hodge_block_diagonal_certificates :
    (DAG.DiracLaplacian.matMul (DAG.DiracLaplacian.graphDirac DAG.DiracLaplacian.chainComplex)
        (DAG.DiracLaplacian.graphDirac DAG.DiracLaplacian.chainComplex) =
      #[#[(1 : Rat), -1, 0, 0, 0],
        #[-1, 2, -1, 0, 0],
        #[0, -1, 1, 0, 0],
        #[0, 0, 0, 2, -1],
        #[0, 0, 0, -1, 2]]) ∧
    (DAG.DiracLaplacian.matMul (DAG.DiracLaplacian.graphDirac DAG.DiracLaplacian.triangleComplex)
        (DAG.DiracLaplacian.graphDirac DAG.DiracLaplacian.triangleComplex) =
      #[#[(2 : Rat), -1, -1, 0, 0, 0],
        #[-1, 2, -1, 0, 0, 0],
        #[-1, -1, 2, 0, 0, 0],
        #[0, 0, 0, 2, 1, -1],
        #[0, 0, 0, 1, 2, 1],
        #[0, 0, 0, -1, 1, 2]]) ∧
    (DAG.DiracLaplacian.matMul (DAG.DiracLaplacian.graphDirac DAG.DiracLaplacian.canonicalDigonComplex)
        (DAG.DiracLaplacian.graphDirac DAG.DiracLaplacian.canonicalDigonComplex) =
      #[#[(2 : Rat), -2, 0, 0],
        #[-2, 2, 0, 0],
        #[0, 0, 2, -2],
        #[0, 0, -2, 2]]) ∧
    DAG.DiracLaplacian.diracSquareCheck DAG.DiracLaplacian.chainComplex = true ∧
    DAG.DiracLaplacian.diracSquareCheck DAG.DiracLaplacian.triangleComplex = true ∧
    DAG.DiracLaplacian.diracSquareCheck DAG.DiracLaplacian.digonComplex = true ∧
    (DAG.DiracLaplacian.matTrace
        (DAG.DiracLaplacian.matMul (DAG.DiracLaplacian.graphDirac DAG.DiracLaplacian.chainComplex)
          (DAG.DiracLaplacian.graphDirac DAG.DiracLaplacian.chainComplex)) =
      DAG.DiracLaplacian.matTrace (DAG.DiracLaplacian.laplacian0 DAG.DiracLaplacian.chainComplex) +
        DAG.DiracLaplacian.matTrace
          (DAG.DiracLaplacian.matMul (DAG.boundary1 DAG.DiracLaplacian.chainComplex)
            (DAG.DiracLaplacian.matTranspose (DAG.boundary1 DAG.DiracLaplacian.chainComplex)))) :=
  ⟨DAG.DiracLaplacian.dirac_squared_block_diagonal_chain,
   DAG.DiracLaplacian.dirac_squared_block_diagonal_triangle,
   DAG.DiracLaplacian.dirac_squared_block_diagonal_digon,
   DAG.DiracLaplacian.dirac_square_check_chain,
   DAG.DiracLaplacian.dirac_square_check_triangle,
   DAG.DiracLaplacian.digonBlockCertificate.square_check,
   DAG.DiracLaplacian.trace_D_sq_equals_trace_laplacians_chain⟩

/-- Generic Peirce odd-grade bridge for block-off-diagonal Dirac operators:
if `P` is idempotent (`P * P = P`) and `D` has vanishing diagonal Peirce corners
(`P * D * P = 0` and `(1 - P) * D * (1 - P) = 0`), then `D` is purely Peirce-odd
(`oddGrade P D = D`), `D²` equals the Peirce boundary mass `genV P D D`, `D²` has
zero odd-grade part (`oddGrade P (D * D) = 0`), and its upper-left / lower-right
compressions recover `conePlus P D * coneMinus P D` and `coneMinus P D * conePlus P D`. -/
theorem graphDirac_peirce_oddGrade_bridge {d : ℕ}
    (P D : Matrix (Fin d) (Fin d) ℚ)
    (hP : P * P = P)
    (hPDP : P * D * P = 0)
    (hQDQ : (1 - P) * D * (1 - P) = 0) :
    oddGrade P D = D ∧
    D * D = genV P D D ∧
    oddGrade P (D * D) = 0 ∧
    evenGrade P (D * D) = D * D ∧
    P * (D * D) * P = conePlus P D * coneMinus P D ∧
    (1 - P) * (D * D) * (1 - P) = coneMinus P D * conePlus P D := by
  have hEvenD : evenGrade P D = 0 := by
    unfold evenGrade
    rw [hPDP, hQDQ, add_zero]
  have hOddD : oddGrade P D = D := by
    have hsum := (grade_projection_laws hP D).2.2.2.2
    rw [hEvenD, zero_add] at hsum
    exact hsum
  have hDsq_genV : D * D = genV P D D := by
    calc
      D * D = oddGrade P D * oddGrade P D := by rw [hOddD]
      _ = genV P D D := oddGrade_square_eq_genV P D hP
  have hOddDsq : oddGrade P (D * D) = 0 := by
    rw [oddGrade_mul hP D D, hEvenD, zero_mul, mul_zero, add_zero]
  have hEvenDsq : evenGrade P (D * D) = D * D := by
    have hsum := (grade_projection_laws hP (D * D)).2.2.2.2
    rw [hOddDsq, add_zero] at hsum
    exact hsum
  have hUpper : P * (D * D) * P = conePlus P D * coneMinus P D := by
    change peirce11 P (D * D) = conePlus P D * coneMinus P D
    rw [hDsq_genV, peirce11_genV_eq_qgtPlus P D D hP]
    rfl
  have hLower : (1 - P) * (D * D) * (1 - P) = coneMinus P D * conePlus P D := by
    change peirce00 P (D * D) = coneMinus P D * conePlus P D
    rw [hDsq_genV, peirce00_genV_eq_qgtMinus P D D hP]
    rfl
  exact ⟨hOddD, hDsq_genV, hOddDsq, hEvenDsq, hUpper, hLower⟩

/-- Convert a square `n × n` `Array (Array ℚ)` to a `Matrix (Fin n) (Fin n) ℚ`. -/
def arrayToMatrix (n : ℕ) (m : Array (Array ℚ)) : Matrix (Fin n) (Fin n) ℚ :=
  fun i j => (m[i.val]!)[j.val]!

/-- Diagonal block projector `P` onto the first `n0` coordinates of `Fin dim`. -/
def blockProj (n0 dim : ℕ) : Matrix (Fin dim) (Fin dim) ℚ :=
  fun i j => if i = j ∧ i.val < n0 then 1 else 0

theorem blockProj_idempotent (n0 dim : ℕ) :
    blockProj n0 dim * blockProj n0 dim = blockProj n0 dim := by
  ext i j
  simp only [Matrix.mul_apply, blockProj]
  by_cases hij : i = j
  · subst j
    by_cases hi : i.val < n0
    · rw [Finset.sum_eq_single i]
      · simp [hi]
      · intro k _ hki
        have hik : i ≠ k := hki.symm
        simp [hik]
      · intro hnot
        exact (hnot (Finset.mem_univ i)).elim
    · simp [hi]
  · rw [Finset.sum_eq_zero]
    · simp [hij]
    · intro k _
      by_cases hik : i = k
      · subst k
        simp [hij]
      · simp [hik]

theorem blockProj_mul_apply {n0 dim : ℕ}
    (X : Matrix (Fin dim) (Fin dim) ℚ) (i j : Fin dim) :
    (blockProj n0 dim * X) i j = if i.val < n0 then X i j else 0 := by
  simp only [Matrix.mul_apply, blockProj]
  by_cases hi : i.val < n0
  · simp only [hi, ↓reduceIte]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki
      have hik : i ≠ k := hki.symm
      simp [hik]
    · intro hnot
      exact (hnot (Finset.mem_univ i)).elim
  · simp only [hi, ↓reduceIte]
    rw [Finset.sum_eq_zero]
    intro k _
    have hil : ¬(i = k ∧ i.val < n0) := fun ⟨_, hilt⟩ => hi hilt
    simp

theorem mul_blockProj_apply {n0 dim : ℕ}
    (X : Matrix (Fin dim) (Fin dim) ℚ) (i j : Fin dim) :
    (X * blockProj n0 dim) i j = if j.val < n0 then X i j else 0 := by
  simp only [Matrix.mul_apply, blockProj]
  by_cases hj : j.val < n0
  · simp only [hj, ↓reduceIte]
    rw [Finset.sum_eq_single j]
    · simp [hj]
    · intro k _ hkj
      simp [hkj]
    · intro hnot
      exact (hnot (Finset.mem_univ j)).elim
  · simp only [hj, ↓reduceIte]
    rw [Finset.sum_eq_zero]
    intro k _
    have hjk : ¬(k = j ∧ k.val < n0) := fun ⟨hkj, hklt⟩ => hj (hkj ▸ hklt)
    simp [hjk]

theorem one_sub_blockProj_mul_apply {n0 dim : ℕ}
    (X : Matrix (Fin dim) (Fin dim) ℚ) (i j : Fin dim) :
    ((1 - blockProj n0 dim) * X) i j = if n0 ≤ i.val then X i j else 0 := by
  rw [sub_mul, one_mul, Matrix.sub_apply, blockProj_mul_apply]
  by_cases hi : i.val < n0
  · have hnot : ¬ n0 ≤ i.val := Nat.not_le_of_lt hi
    simp [hi, hnot]
  · have hle : n0 ≤ i.val := Nat.le_of_not_lt hi
    simp [hi, hle]

theorem mul_one_sub_blockProj_apply {n0 dim : ℕ}
    (X : Matrix (Fin dim) (Fin dim) ℚ) (i j : Fin dim) :
    (X * (1 - blockProj n0 dim)) i j = if n0 ≤ j.val then X i j else 0 := by
  rw [mul_sub, mul_one, Matrix.sub_apply, mul_blockProj_apply]
  by_cases hj : j.val < n0
  · have hnot : ¬ n0 ≤ j.val := Nat.not_le_of_lt hj
    simp [hj, hnot]
  · have hle : n0 ≤ j.val := Nat.le_of_not_lt hj
    simp [hj, hle]

private theorem blockProj_diagBlocks_zero {n0 dim : ℕ}
    (D : Matrix (Fin dim) (Fin dim) ℚ)
    (h00 : ∀ i j : Fin dim, i.val < n0 → j.val < n0 → D i j = 0)
    (h11 : ∀ i j : Fin dim, n0 ≤ i.val → n0 ≤ j.val → D i j = 0) :
    blockProj n0 dim * D * blockProj n0 dim = 0 ∧
    (1 - blockProj n0 dim) * D * (1 - blockProj n0 dim) = 0 := by
  constructor
  · ext i j
    rw [mul_blockProj_apply, blockProj_mul_apply, Matrix.zero_apply]
    split_ifs with hj hi
    · exact h00 i j hi hj
    · rfl
    · rfl
  · ext i j
    rw [mul_one_sub_blockProj_apply, one_sub_blockProj_mul_apply, Matrix.zero_apply]
    split_ifs with hj hi
    · exact h11 i j hi hj
    · rfl
    · rfl

/-- Concrete Bridge K instantiation on `DAG.DiracLaplacian.chainComplex`:
`graphDirac chainComplex` (as a `5 × 5` matrix over `ℚ`) is purely Peirce-odd
relative to `blockProj 3 5`, satisfies `D² = genV P D D`, `oddGrade P (D * D) = 0`,
and its upper-left Peirce block `P * (D * D) * P` matches `laplacian0 chainComplex`. -/
theorem chainComplex_graphDirac_peirce_bridge :
    let P := blockProj 3 5
    let D := arrayToMatrix 5 (DAG.DiracLaplacian.graphDirac DAG.DiracLaplacian.chainComplex)
    oddGrade P D = D ∧
    D * D = genV P D D ∧
    oddGrade P (D * D) = 0 ∧
    (∀ i j : Fin 3,
      (P * (D * D) * P) ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ =
        arrayToMatrix 3 (DAG.DiracLaplacian.laplacian0 DAG.DiracLaplacian.chainComplex) i j) := by
  intro P D
  have hdiag :
      P * D * P = 0 ∧ (1 - P) * D * (1 - P) = 0 := by
    apply blockProj_diagBlocks_zero D
    · intro i j hi hj
      fin_cases i <;> fin_cases j <;> simp at hi hj <;> rfl
    · intro i j hi hj
      fin_cases i <;> fin_cases j <;> simp at hi hj <;> rfl
  obtain ⟨hOdd, hGenV, hOddSq, _, _, _⟩ :=
    graphDirac_peirce_oddGrade_bridge P D (blockProj_idempotent 3 5) hdiag.1 hdiag.2
  refine ⟨hOdd, hGenV, hOddSq, ?_⟩
  intro i j
  dsimp only [P]
  rw [mul_blockProj_apply, blockProj_mul_apply]
  simp only [j.isLt, i.isLt, ↓reduceIte]
  rw [show arrayToMatrix 3 (DAG.DiracLaplacian.laplacian0 DAG.DiracLaplacian.chainComplex) i j =
      arrayToMatrix 3 #[#[(1 : Rat), -1, 0], #[-1, 2, -1], #[0, -1, 1]] i j by
    rw [DAG.DiracLaplacian.laplacian0_chain_eq]]
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_five, Fin.val_zero, Fin.val_one,
      Fin.val_two, D, arrayToMatrix] <;>
    norm_num [DAG.DiracLaplacian.graphDirac, DAG.DiracLaplacian.intGraphDirac,
      DAG.DiracLaplacian.intBoundary1, DAG.DiracLaplacian.chainComplex]

/-- Concrete Bridge K instantiation on `DAG.DiracLaplacian.triangleComplex`:
`graphDirac triangleComplex` (as a `6 × 6` matrix over `ℚ`) is purely Peirce-odd
relative to `blockProj 3 6`, satisfies `D² = genV P D D`, `oddGrade P (D * D) = 0`,
and its upper-left Peirce block `P * (D * D) * P` matches `laplacian0 triangleComplex`. -/
theorem triangleComplex_graphDirac_peirce_bridge :
    let P := blockProj 3 6
    let D := arrayToMatrix 6 (DAG.DiracLaplacian.graphDirac DAG.DiracLaplacian.triangleComplex)
    oddGrade P D = D ∧
    D * D = genV P D D ∧
    oddGrade P (D * D) = 0 ∧
    (∀ i j : Fin 3,
      (P * (D * D) * P) ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ =
        arrayToMatrix 3 (DAG.DiracLaplacian.laplacian0 DAG.DiracLaplacian.triangleComplex) i j) := by
  intro P D
  have hdiag :
      P * D * P = 0 ∧ (1 - P) * D * (1 - P) = 0 := by
    apply blockProj_diagBlocks_zero D
    · intro i j hi hj
      fin_cases i <;> fin_cases j <;> simp at hi hj <;> rfl
    · intro i j hi hj
      fin_cases i <;> fin_cases j <;> simp at hi hj <;> rfl
  obtain ⟨hOdd, hGenV, hOddSq, _, _, _⟩ :=
    graphDirac_peirce_oddGrade_bridge P D (blockProj_idempotent 3 6) hdiag.1 hdiag.2
  refine ⟨hOdd, hGenV, hOddSq, ?_⟩
  intro i j
  dsimp only [P]
  rw [mul_blockProj_apply, blockProj_mul_apply]
  simp only [j.isLt, i.isLt, ↓reduceIte]
  have hlap : DAG.DiracLaplacian.laplacian0 DAG.DiracLaplacian.triangleComplex =
      #[#[(2 : Rat), -1, -1], #[-1, 2, -1], #[-1, -1, 2]] := rfl
  rw [show arrayToMatrix 3 (DAG.DiracLaplacian.laplacian0 DAG.DiracLaplacian.triangleComplex) i j =
      arrayToMatrix 3 #[#[(2 : Rat), -1, -1], #[-1, 2, -1], #[-1, -1, 2]] i j by rw [hlap]]
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_six, Fin.val_zero, Fin.val_one,
      Fin.val_two, D, arrayToMatrix] <;>
    norm_num [DAG.DiracLaplacian.graphDirac, DAG.DiracLaplacian.intGraphDirac,
      DAG.DiracLaplacian.intBoundary1, DAG.DiracLaplacian.triangleComplex]

/-- Concrete Bridge K instantiation on `DAG.DiracLaplacian.digonComplex`:
`graphDirac digonComplex` (as a `4 × 4` matrix over `ℚ`) is purely Peirce-odd
relative to `blockProj 2 4`, satisfies `D² = genV P D D`, `oddGrade P (D * D) = 0`,
and its upper-left Peirce block `P * (D * D) * P` matches `laplacian0 digonComplex`. -/
theorem digonComplex_graphDirac_peirce_bridge :
    let P := blockProj 2 4
    let D := arrayToMatrix 4 (DAG.DiracLaplacian.graphDirac DAG.DiracLaplacian.digonComplex)
    oddGrade P D = D ∧
    D * D = genV P D D ∧
    oddGrade P (D * D) = 0 ∧
    (∀ i j : Fin 2,
      (P * (D * D) * P) ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ =
        arrayToMatrix 2 (DAG.DiracLaplacian.laplacian0 DAG.DiracLaplacian.digonComplex) i j) := by
  intro P D
  have hdiag :
      P * D * P = 0 ∧ (1 - P) * D * (1 - P) = 0 := by
    apply blockProj_diagBlocks_zero D
    · intro i j hi hj
      fin_cases i <;> fin_cases j <;> simp at hi hj <;> rfl
    · intro i j hi hj
      fin_cases i <;> fin_cases j <;> simp at hi hj <;> rfl
  obtain ⟨hOdd, hGenV, hOddSq, _, _, _⟩ :=
    graphDirac_peirce_oddGrade_bridge P D (blockProj_idempotent 2 4) hdiag.1 hdiag.2
  refine ⟨hOdd, hGenV, hOddSq, ?_⟩
  intro i j
  dsimp only [P]
  rw [mul_blockProj_apply, blockProj_mul_apply]
  simp only [j.isLt, i.isLt, ↓reduceIte]
  have hlap : DAG.DiracLaplacian.laplacian0 DAG.DiracLaplacian.digonComplex =
      #[#[(2 : Rat), -2], #[-2, 2]] := rfl
  rw [show arrayToMatrix 2 (DAG.DiracLaplacian.laplacian0 DAG.DiracLaplacian.digonComplex) i j =
      arrayToMatrix 2 #[#[(2 : Rat), -2], #[-2, 2]] i j by rw [hlap]]
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_four, Fin.val_zero, Fin.val_one,
      D, arrayToMatrix] <;>
    norm_num [DAG.DiracLaplacian.graphDirac, DAG.DiracLaplacian.intGraphDirac,
      DAG.DiracLaplacian.intBoundary1, DAG.DiracLaplacian.digonComplex]

end BridgeK_DiracPeirce

end InfoGeometry.Canonical.AgentTopologySpineBridge

end noncomputable section
