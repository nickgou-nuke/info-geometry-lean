/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import DAG.ConnesHodgeBridge

set_option autoImplicit false

/-!
# The two finite Hodge bridge constructors disagree without the chain law

`CocycleBridge.fromTwoComplex` records the rank-difference Betti value after
conversion to `Nat`, whereas `ConnesHodgeBridge.fromTwoComplex` uses the
nullity of the Hodge Laplacian. Without `∂₂ ∂₁ = 0`, these need not agree.
-/

namespace DAG.ConnesHodgeBridgeCounterexample

open DAG

/-- Two parallel edges with identical orientation and a declared digon. The
digon boundary is parallel to the image of the vertex boundary, so the two
Gram terms in Δ₁ have overlapping ranges. -/
def overlappingBoundaryComplex : TwoComplex Nat where
  base := canonicalChainComplex.base
  edges := #[(0, 1), (0, 1)]
  faces := #[]
  digons := #[(0, 1)]

private theorem hb1_overlapping :
    boundary1 overlappingBoundaryComplex = #[#[(-1 : Rat), 1, 0], #[-1, 1, 0]] := by
  have hn : canonicalChainComplex.base.toGraph.nodes.size = 3 := by decide
  apply Array.ext
  · simp [boundary1, overlappingBoundaryComplex]
  · intro i hi1 hi2
    simp only [boundary1, Array.size_ofFn, overlappingBoundaryComplex] at hi1
    apply Array.ext
    · simp only [boundary1, Array.getElem_ofFn, Array.size_ofFn, overlappingBoundaryComplex]
      rw [hn]
      rcases i with _ | _ | i <;> [rfl; rfl; simp at hi1]
    · intro j hj1 hj2
      simp only [boundary1, Array.getElem_ofFn, Array.size_ofFn, overlappingBoundaryComplex] at hj1 ⊢
      rw [hn] at hj1
      rcases i with _ | _ | i
      · rcases j with _ | _ | _ | j <;>
          [ (dsimp [incidenceBoundaryCoeff]; norm_num);
            (dsimp [incidenceBoundaryCoeff]; norm_num);
            (dsimp [incidenceBoundaryCoeff]; norm_num);
            omega ]
      · rcases j with _ | _ | _ | j <;>
          [ (dsimp [incidenceBoundaryCoeff]; norm_num);
            (dsimp [incidenceBoundaryCoeff]; norm_num);
            (dsimp [incidenceBoundaryCoeff]; norm_num);
            omega ]
      · simp at hi1

private theorem hb2_overlapping :
    boundary2 overlappingBoundaryComplex = #[#[(1 : Rat), 1]] := by
  apply Array.ext
  · simp [boundary2, overlappingBoundaryComplex]
  · intro i hi1 hi2
    simp only [boundary2, Array.size_ofFn, overlappingBoundaryComplex] at hi1
    apply Array.ext
    · simp only [boundary2, Array.getElem_ofFn, Array.size_ofFn, overlappingBoundaryComplex]
      rcases i with _ | i <;> [rfl; simp at hi1]
    · intro j hj1 hj2
      simp only [boundary2, Array.getElem_ofFn, Array.size_ofFn, overlappingBoundaryComplex] at hj1 ⊢
      rcases i with _ | i
      · rcases j with _ | _ | j <;>
          [ (dsimp [faceBoundaryCoeff, digonBoundaryCoeff]; norm_num);
            (dsimp [faceBoundaryCoeff, digonBoundaryCoeff]; norm_num);
            simp at hj1 ]
      · simp at hi1

theorem overlapping_boundary_complex_is_not_chain :
    boundarySquaredZero overlappingBoundaryComplex = false := by
  dsimp [boundarySquaredZero]
  rw [hb1_overlapping, hb2_overlapping]
  have hne : ((matMul #[#[(1 : Rat), 1]] #[#[(-1 : Rat), 1, 0], #[-1, 1, 0]]).all
      fun row => row.all fun x => x == 0) ≠ true := by
    intro hall
    rw [Array.all_eq_true] at hall
    have hrow := hall 0 (by simp [matMul])
    rw [Array.all_eq_true] at hrow
    have h00 := hrow 0 (by simp [matMul])
    have hval : ((matMul #[#[(1 : Rat), 1]] #[#[(-1 : Rat), 1, 0], #[-1, 1, 0]])[0])[0] = (-2 : Rat) := by
      have hr : List.range 2 = [0, 1] := rfl
      simp [matMul, hr]
      norm_num
    simp [hval] at h00
  cases h : (matMul #[#[(1 : Rat), 1]] #[#[(-1 : Rat), 1, 0], #[-1, 1, 0]]).all
      fun row => row.all fun x => x == 0
  · rfl
  · exact absurd h hne

/-- The raw rank difference is zero after its `Int.toNat` conversion. -/
theorem packaged_rank_difference_is_zero :
    (DAG.CocycleBridge.fromTwoComplex overlappingBoundaryComplex).betti1 = 0 := by
  dsimp [DAG.CocycleBridge.fromTwoComplex, DAG.CocycleBridge.HodgeCocycleData.betti1, DAG.betti1]
  rw [hb1_overlapping, hb2_overlapping]
  have hr1 : gaussianRank #[#[(-1 : Rat), 1, 0], #[-1, 1, 0]] = 1 := by
    simp [gaussianRank, Std.Legacy.Range.forIn_eq_forIn_range', List.range'_succ,
      List.range'_zero, List.forIn_cons, List.forIn_nil]
  have hr2 : gaussianRank #[#[(1 : Rat), 1]] = 1 := by
    simp [gaussianRank, Std.Legacy.Range.forIn_eq_forIn_range', List.range'_succ,
      List.range'_zero, List.forIn_cons, List.forIn_nil]
  rw [hr1, hr2]
  decide

private theorem hlap1_overlapping :
    laplacian1 overlappingBoundaryComplex = #[#[(3 : Rat), 3], #[3, 3]] := by
  have hn : canonicalChainComplex.base.toGraph.nodes.size = 3 := by decide
  dsimp [laplacian1, laplacian1Matrix]
  apply Array.ext
  · simp [overlappingBoundaryComplex]
  · intro i hi1 hi2
    simp only [Array.size_ofFn, overlappingBoundaryComplex] at hi1
    apply Array.ext
    · simp only [Array.getElem_ofFn, Array.size_ofFn, overlappingBoundaryComplex]
      rcases i with _ | _ | i <;> [rfl; rfl; simp at hi1]
    · intro j hj1 hj2
      simp only [Array.getElem_ofFn, Array.size_ofFn] at hj1 ⊢
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      have h1 : ∀ r s : Fin overlappingBoundaryComplex.edges.size,
          (∑ k : Fin overlappingBoundaryComplex.base.toGraph.nodes.size,
            boundary1Matrix overlappingBoundaryComplex r k *
              boundary1Matrix overlappingBoundaryComplex s k) = 2 := by
        intro r s
        have hsum :
            (∑ k : Fin overlappingBoundaryComplex.base.toGraph.nodes.size,
              boundary1Matrix overlappingBoundaryComplex r k *
                boundary1Matrix overlappingBoundaryComplex s k) =
            ∑ k : Fin 3,
              boundary1Matrix overlappingBoundaryComplex r ((finCongr hn).symm k) *
                boundary1Matrix overlappingBoundaryComplex s ((finCongr hn).symm k) :=
          Fintype.sum_equiv (finCongr hn) _ _ (fun _ => by simp)
        rw [hsum]
        rcases r with ⟨r, hr⟩; rcases s with ⟨s, hs⟩
        have hr2 : r < 2 := hr
        have hs2 : s < 2 := hs
        rcases r with _ | _ | r <;> rcases s with _ | _ | s <;>
          first
          | omega
          | (simp only [Fin.sum_univ_three, finCongr_symm_apply, Fin.val_cast,
               boundary1Matrix, overlappingBoundaryComplex, incidenceBoundaryCoeff]
             norm_num)
      have h2 : ∀ r s : Fin overlappingBoundaryComplex.edges.size,
          (∑ m : Fin (overlappingBoundaryComplex.faces.size + overlappingBoundaryComplex.digons.size),
            boundary2Matrix overlappingBoundaryComplex m r *
              boundary2Matrix overlappingBoundaryComplex m s) = 1 := by
        intro r s
        have hlen : overlappingBoundaryComplex.faces.size + overlappingBoundaryComplex.digons.size = 1 := rfl
        have hsum :
            (∑ m : Fin (overlappingBoundaryComplex.faces.size + overlappingBoundaryComplex.digons.size),
              boundary2Matrix overlappingBoundaryComplex m r *
                boundary2Matrix overlappingBoundaryComplex m s) =
            ∑ m : Fin 1,
              boundary2Matrix overlappingBoundaryComplex ((finCongr hlen).symm m) r *
                boundary2Matrix overlappingBoundaryComplex ((finCongr hlen).symm m) s :=
          Fintype.sum_equiv (finCongr hlen) _ _ (fun _ => by simp)
        rw [hsum]
        rcases r with ⟨r, hr⟩; rcases s with ⟨s, hs⟩
        have hr2 : r < 2 := hr
        have hs2 : s < 2 := hs
        rcases r with _ | _ | r <;> rcases s with _ | _ | s <;>
          first
          | omega
          | (simp only [Fin.sum_univ_one,
               boundary2Matrix, overlappingBoundaryComplex, faceBoundaryCoeff, digonBoundaryCoeff]
             norm_num)
      rw [h1, h2]
      have hi1' : i < 2 := hi1
      have hj2' : j < 2 := by simpa [overlappingBoundaryComplex] using hj1
      rcases i with _ | _ | i
      · rcases j with _ | _ | j <;> [norm_num; norm_num; omega]
      · rcases j with _ | _ | j <;> [norm_num; norm_num; omega]
      · omega

/-- The Laplacian nullity is one: the two rank-one Gram terms have the same
image, so their sum has rank one on a two-dimensional edge space. -/
theorem direct_hodge_nullity_is_one :
    betti1Hodge overlappingBoundaryComplex = 1 := by
  dsimp [betti1Hodge]
  rw [hlap1_overlapping]
  have hr : gaussianRank #[#[(3 : Rat), 3], #[3, 3]] = 1 := by
    simp [gaussianRank, Std.Legacy.Range.forIn_eq_forIn_range', List.range'_succ,
      List.range'_zero, List.forIn_cons, List.forIn_nil]
  rw [hr]
  decide

/-- Consequently, the Hodge-nullity bridge (`ConnesHodgeBridge.fromTwoComplex`)
and the rank-difference readout (`CocycleBridge.fromTwoComplex.betti1`)
disagree without `∂₂ ∂₁ = 0`. -/
theorem connes_bridge_routes_disagree :
    (DAG.ConnesHodgeBridge.fromTwoComplex overlappingBoundaryComplex).harmonicDim = 1 ∧
    (DAG.CocycleBridge.fromTwoComplex overlappingBoundaryComplex).betti1 = 0 := by
  exact ⟨direct_hodge_nullity_is_one, packaged_rank_difference_is_zero⟩

end DAG.ConnesHodgeBridgeCounterexample
