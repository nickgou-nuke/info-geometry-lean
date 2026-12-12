/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Nuclear.PairContactOperator
import InfoGeometry.Nuclear.PairContactLeechGeometry
import InfoGeometry.Nuclear.PairContactFeshbachBridge

set_option autoImplicit false

/-!
# Audit & Concrete Witnesses for Nuclear Pairing, Leech Contact Geometry, and Feshbach/Peirce Bridge

Independent black-box verification module covering:
1. Concrete non-vacuous witness theorems for:
   - `H - E₀ I = -G Q` and the `{ -22G, -10G, 0 }` (`1 + 11 + 54 = 66`) spectrum on `PairConfig 12 2`;
   - Exact Leech contact distance `‖v_S - v_T‖² = 4` and Golay weight-3 error recovery for `H_{ST}`;
   - `⁶⁴Ge` `J(11, 2) □ J(11, 2)` (`3025 < 4096`, `54450` edges, `4573800` pairs) Leech adjacency;
   - Concrete occupied (`k = 0`) and empty (`k = 2`) instances of the `792`-pair `H + δ N_k`
     compression-defect diagnostics and refined `4D` / `5D` invariant closure.
2. `#print axioms` audit across every headline theorem of:
   - `InfoGeometry.Nuclear.PairContactOperator`
   - `InfoGeometry.Nuclear.PairContactLeechGeometry`
   - `InfoGeometry.Nuclear.PairContactFeshbachBridge`
   - `InfoGeometry.Nuclear.PairContactAudit`
-/

namespace InfoGeometry.Nuclear.PairContactAudit

open scoped BigOperators Matrix
open InfoGeometry.Combinatorics.ExtendedBinaryGolay
open InfoGeometry.Combinatorics.LeechLattice
open InfoGeometry.Nuclear.PairContactOperator
open InfoGeometry.Nuclear.PairContactLeechGeometry
open InfoGeometry.Nuclear.PairContactFeshbachBridge

/-! ## 1. Concrete Witness Theorems -/

/-- Witness 1: On the 12-slot, 2-pair model (`66` configurations) with `G = 1`,
`E₀ = -22`, `H + 22 I = -Q`, the uniform state has energy `-22`, and the
`1 + 11 + 54 = 66` eigenspaces at `{-22, -10, 0}` span the full space. -/
theorem witness_twelveSlot_sep_and_spectrum :
    Fintype.card (PairConfig 12 2) = 66 ∧
      groundEnergy 12 2 1 = -22 ∧
      pairingHamiltonian 12 2 1 - (-22 : ℝ) • 1 = -(1 : ℝ) • sepGenerator 12 2 ∧
      (pairingHamiltonian 12 2 1).mulVec (fun _ => 1) = (-22 : ℝ) • (fun _ => 1) ∧
      (let H := (pairingHamiltonian 12 2 1).mulVecLin
       Module.finrank ℝ (Module.End.eigenspace H (-22)) = 1 ∧
       Module.finrank ℝ (Module.End.eigenspace H (-10)) = 11 ∧
       Module.finrank ℝ (Module.End.eigenspace H 0) = 54 ∧
       Module.End.eigenspace H (-22) ⊔ Module.End.eigenspace H (-10) ⊔
         Module.End.eigenspace H 0 = ⊤) := by
  have hsub := pairingHamiltonian_sub_ground_eq_neg_smul_sep 12 2 1
  rw [groundEnergy_12_2] at hsub
  have hconst := pairingHamiltonian_mulVec_const 12 2 1
  rw [groundEnergy_12_2] at hconst
  have hspec := spectral_decomposition_12_2 (G := 1) one_ne_zero
  refine ⟨card_pairConfig_12_2, by simpa using groundEnergy_12_2 1, ?_, ?_, ?_⟩
  · simpa using hsub
  · simpa using hconst
  · dsimp only
    rcases hspec with ⟨h0, h1, h2, hsup, _⟩
    rw [show (-22 * (1 : ℝ)) = -22 by norm_num] at h0 hsup
    rw [show (-10 * (1 : ℝ)) = -10 by norm_num] at h1 hsup
    exact ⟨h0, h1, h2, by simpa using hsup⟩

/-- Witness 2: Concrete adjacent 2-pair configurations `S = {0, 1}` and `T = {1, 2}`
in `PairConfig 12 2` lie in `LeechLattice.numerator`, satisfy `‖v_S - v_T‖² = 4`,
`H_{ST} = -(1/2) ⟨v_S, v_T⟩ = -1`, and recover `-1` after `3` bit flips on each codeword. -/
theorem witness_leech_contact_and_golay_recovery :
    let S : PairConfig 12 2 := pairOf (by decide : (0 : Fin 12) ≠ 1)
    let T : PairConfig 12 2 := pairOf (by decide : (1 : Fin 12) ≠ 2)
    let e₁ : Word24 := fun i => if i.val < 3 then 1 else 0
    let e₂ : Word24 := fun i => if 21 ≤ i.val then 1 else 0
    occInt (embed24 (by decide : 12 ≤ 24) S.1) ∈ numerator ∧
      occInt (embed24 (by decide : 12 ≤ 24) T.1) ∈ numerator ∧
      (∑ i : Fin 24,
        (occVec (embed24 (by decide : 12 ≤ 24) S.1) i -
          occVec (embed24 (by decide : 12 ≤ 24) T.1) i) ^ 2) = 4 ∧
      pairingHamiltonian 12 2 1 S T = -1 ∧
      -(1 / 2 : ℝ) * (∑ i : Fin 24,
        occVec (embed24 (by decide : 12 ≤ 24) S.1) i *
          occVec (embed24 (by decide : 12 ≤ 24) T.1) i) = -1 ∧
      recoveredPairingEntry 1
        (encode (PairConfig12_2_toMessage S) + e₁)
        (encode (PairConfig12_2_toMessage T) + e₂) = some (-1) := by
  intro S T e₁ e₂
  have hS_even : Even (embed24 (by decide : 12 ≤ 24) S.1).card := by
    have hcard : (embed24 (by decide : 12 ≤ 24) S.1).card = 2 := by
      rw [embed24, Finset.card_map, S.card_eq]
    rw [hcard]
    exact ⟨1, rfl⟩
  have hT_even : Even (embed24 (by decide : 12 ≤ 24) T.1).card := by
    have hcard : (embed24 (by decide : 12 ≤ 24) T.1).card = 2 := by
      rw [embed24, Finset.card_map, T.card_eq]
    rw [hcard]
    exact ⟨1, rfl⟩
  have hcard_eq : (embed24 (by decide : 12 ≤ 24) S.1).card =
      (embed24 (by decide : 12 ≤ 24) T.1).card := by
    rw [embed24, embed24, Finset.card_map, Finset.card_map, S.card_eq, T.card_eq]
  have hsdiff1 : (embed24 (by decide : 12 ≤ 24) S.1 \
      embed24 (by decide : 12 ≤ 24) T.1).card = 1 := by
    decide
  have hsdiff2 : (embed24 (by decide : 12 ≤ 24) T.1 \
      embed24 (by decide : 12 ≤ 24) S.1).card = 1 := by
    decide
  have hdist : (∑ i : Fin 24,
      (occVec (embed24 (by decide : 12 ≤ 24) S.1) i -
        occVec (embed24 (by decide : 12 ≤ 24) T.1) i) ^ 2) = 4 :=
    (occ_distSq_four_iff_transfer _ _ hcard_eq).mpr ⟨hsdiff1, hsdiff2⟩
  have hinter : (S.1 ∩ T.1).card = 1 := by decide
  have hH_val : pairingHamiltonian 12 2 1 S T = -1 := by
    have hgram := pairingHamiltonian_eq_neg_half_occ_inner (by decide : 12 ≤ 24) 1 S T
    rw [occ_inner_inter, embed24_inter_card, hinter] at hgram
    linarith
  have hgram_val : -(1 / 2 : ℝ) * (∑ i : Fin 24,
      occVec (embed24 (by decide : 12 ≤ 24) S.1) i *
        occVec (embed24 (by decide : 12 ≤ 24) T.1) i) = -1 := by
    rw [← pairingHamiltonian_eq_neg_half_occ_inner (by decide : 12 ≤ 24) 1 S T, hH_val]
  have he1 : hammingWeight e₁ ≤ 3 := by decide
  have he2 : hammingWeight e₂ ≤ 3 := by decide
  have hrec := recoveredPairingEntry_correct 1 S T e₁ e₂ he1 he2
  rw [hH_val] at hrec
  exact ⟨(occInt_mem_numerator_iff_even _).mpr hS_even,
    (occInt_mem_numerator_iff_even _).mpr hT_even,
    hdist, hH_val, hgram_val, hrec⟩

/-- Witness 3: Concrete `⁶⁴Ge` pair adjacency in `J(11, 2) □ J(11, 2)` via `‖v - w‖² = 4`
alongside `3025 < 4096`, `54450` edges, `4573800` pairs, and ground energy `-40`. -/
theorem witness_ge64_leech_contact :
    let Sp : PairConfig 11 2 := pairOf (by decide : (0 : Fin 11) ≠ 1)
    let Tp : PairConfig 11 2 := pairOf (by decide : (1 : Fin 11) ≠ 2)
    let Sn : PairConfig 11 2 := pairOf (by decide : (0 : Fin 11) ≠ 1)
    ge64OrbitalDoublets = 11 ∧
      Fintype.card (PairConfig 11 2 × PairConfig 11 2) = 3025 ∧
      3025 < Fintype.card Message ∧
      Nat.choose 3025 2 = 4573800 ∧
      3025 * 36 / 2 = 54450 ∧
      ge64Adj (Sp, Sn) (Tp, Sn) = 1 ∧
      (∑ i : Fin 24,
        (occVec (ge64OccSet Sp Sn) i - occVec (ge64OccSet Tp Sn) i) ^ 2) = 4 ∧
      (ge64Hamiltonian 1 1).mulVec (fun _ => 1) = (-40 : ℝ) • (fun _ => 1) := by
  intro Sp Tp Sn
  have hadj : ge64Adj (Sp, Sn) (Tp, Sn) = 1 := by
    unfold ge64Adj pairAdjacency
    have hpne : Sp ≠ Tp := by decide
    have hps1 : (Sp.1 \ Tp.1).card = 1 := by decide
    have hps2 : (Tp.1 \ Sp.1).card = 1 := by decide
    simp [hpne, hps1, hps2]
  have hdist := (ge64_leech_adj_iff Sp Sn Tp Sn).mpr hadj
  have hg : (ge64Hamiltonian 1 1).mulVec (fun _ => 1) = (-40 : ℝ) • (fun _ => 1) := by
    simpa [show (-20 * (1 + 1) : ℝ) = -40 by norm_num] using ge64_ground_energy 1 1
  refine ⟨ge64OrbitalDoublets_eq, ge64_capacity.1, ge64_capacity.2,
    ge64_exhaustive_pair_count, ge64_edge_count, hadj, hdist, hg⟩

/-- Witness 4: Concrete occupied (`S₀ = {0, 1}, k = 0`) and empty (`S₀ = {0, 1}, k = 2`)
instances of `H + δ N_k` symmetry breaking, checking exact compression-defect diagonals
and rank-4 / rank-5 invariant closure. -/
theorem witness_symmetry_breaking_occupied_and_empty :
    let S₀ : PairConfig 12 2 := pairOf (by decide : (0 : Fin 12) ≠ 1)
    let e := collectiveBasis3 S₀
    let D_occ := compressionDefect (collectiveProj3 S₀) (perturbedPairHam 1 2 0)
    let D_emp := compressionDefect (collectiveProj3 S₀) (perturbedPairHam 1 5 2)
    dotProduct (e 0) (D_occ.mulVec (e 0)) = 0 ∧
      dotProduct (e 1) (D_occ.mulVec (e 1)) = 1 ∧
      dotProduct (e 2) (D_occ.mulVec (e 2)) = 0 ∧
      Matrix.trace (refinedProj4 S₀ 0) = 4 ∧
      compressionDefect (refinedProj4 S₀ 0) (perturbedPairHam 1 2 0) = 0 ∧
      dotProduct (e 0) (D_emp.mulVec (e 0)) = 0 ∧
      dotProduct (e 1) (D_emp.mulVec (e 1)) = 9 / 4 ∧
      dotProduct (e 2) (D_emp.mulVec (e 2)) = 4 ∧
      Matrix.trace (refinedProj5 S₀ 2) = 5 ∧
      compressionDefect (refinedProj5 S₀ 2) (perturbedPairHam 1 5 2) = 0 := by
  intro S₀ e D_occ D_emp
  have h0in : (0 : Fin 12) ∈ S₀.1 := by decide
  have h2not : (2 : Fin 12) ∉ S₀.1 := by decide
  obtain ⟨ho0, ho1, ho2⟩ := perturbed_compressionDefect_diag_occupied S₀ h0in 1 2
  obtain ⟨_, _, ho_tr, _, ho_def⟩ := refinedProj4_comm_perturbed_occupied S₀ h0in 1 2
  obtain ⟨he0, he1, he2⟩ := perturbed_compressionDefect_diag_empty S₀ h2not 1 5
  obtain ⟨_, _, he_tr, _, he_def⟩ := refinedProj5_comm_perturbed_empty S₀ h2not 1 5
  refine ⟨ho0, ?_, ho2, ho_tr, ho_def, he0, ?_, ?_, he_tr, he_def⟩
  · norm_num at ho1; exact ho1
  · norm_num at he1; exact he1
  · norm_num at he2; exact he2

end InfoGeometry.Nuclear.PairContactAudit

/-! ## 2. Exhaustive `#print axioms` Audit Across All Headline Declarations -/

-- File 1: InfoGeometry.Nuclear.PairContactOperator
#print axioms InfoGeometry.Nuclear.PairContactOperator.totalNumber_eq_sum
#print axioms InfoGeometry.Nuclear.PairContactOperator.totalNumber_eq_totalNumberOp
#print axioms InfoGeometry.Nuclear.PairContactOperator.quartic_contraction
#print axioms InfoGeometry.Nuclear.PairContactOperator.pairDag_comm
#print axioms InfoGeometry.Nuclear.PairContactOperator.pairAnn_comm
#print axioms InfoGeometry.Nuclear.PairContactOperator.pairDag_pairAnn_comm_of_ne
#print axioms InfoGeometry.Nuclear.PairContactOperator.totalNumber_comm_pairTransfer
#print axioms InfoGeometry.Nuclear.PairContactOperator.card_pairConfig
#print axioms InfoGeometry.Nuclear.PairContactOperator.card_pairConfig_12_2
#print axioms InfoGeometry.Nuclear.PairContactOperator.pairAdjacency_symm
#print axioms InfoGeometry.Nuclear.PairContactOperator.pairAdjacency_nonneg
#print axioms InfoGeometry.Nuclear.PairContactOperator.pairAdjacency_eq_one_iff_inter
#print axioms InfoGeometry.Nuclear.PairContactOperator.pairAdjacency_rowSum
#print axioms InfoGeometry.Nuclear.PairContactOperator.pairingHamiltonian_symm
#print axioms InfoGeometry.Nuclear.PairContactOperator.groundEnergy_12_2
#print axioms InfoGeometry.Nuclear.PairContactOperator.pairingHamiltonian_sub_ground_eq_neg_smul_sep
#print axioms InfoGeometry.Nuclear.PairContactOperator.sepGenerator_mulVec_const
#print axioms InfoGeometry.Nuclear.PairContactOperator.pairingHamiltonian_mulVec_const
#print axioms InfoGeometry.Nuclear.PairContactOperator.pairingHamiltonian_rayleigh_lower_bound
#print axioms InfoGeometry.Nuclear.PairContactOperator.rotMat_zero
#print axioms InfoGeometry.Nuclear.PairContactOperator.rotMat_add
#print axioms InfoGeometry.Nuclear.PairContactOperator.rotMat_orth
#print axioms InfoGeometry.Nuclear.PairContactOperator.rotMat_two_pi
#print axioms InfoGeometry.Nuclear.PairContactOperator.rotMat_nat_mul_two_pi
#print axioms InfoGeometry.Nuclear.PairContactOperator.omega12_even_eigenvalues
#print axioms InfoGeometry.Nuclear.PairContactOperator.incidence_transpose_mul_incidence
#print axioms InfoGeometry.Nuclear.PairContactOperator.pairingHamiltonian_twoPair_eq_neg_gram
#print axioms InfoGeometry.Nuclear.PairContactOperator.incidence_mul_incidence_transpose
#print axioms InfoGeometry.Nuclear.PairContactOperator.fourCycleState_norm_sq
#print axioms InfoGeometry.Nuclear.PairContactOperator.fourCycle_in_ker_incidence_and_ham
#print axioms InfoGeometry.Nuclear.PairContactOperator.ker_pairingHamiltonian_eq_ker_incidence
#print axioms InfoGeometry.Nuclear.PairContactOperator.finrank_ker_pairingHamiltonian_12_2
#print axioms InfoGeometry.Nuclear.PairContactOperator.finrank_contrastSpace12
#print axioms InfoGeometry.Nuclear.PairContactOperator.singleSlot_contrast_eigenvalue_12_2
#print axioms InfoGeometry.Nuclear.PairContactOperator.finrank_contrastLiftSubspace12
#print axioms InfoGeometry.Nuclear.PairContactOperator.spectral_decomposition_12_2
#print axioms InfoGeometry.Nuclear.PairContactOperator.slotPhaseOp_sq
#print axioms InfoGeometry.Nuclear.PairContactOperator.finrank_ker_pairingHamiltonian_inter_slotPhase_12_2
#print axioms InfoGeometry.Nuclear.PairContactOperator.fourCycle_phase_sensitivity_12_2
#print axioms InfoGeometry.Nuclear.PairContactOperator.matrix11_noncomm_witness
#print axioms InfoGeometry.Nuclear.PairContactOperator.slotPhaseOp_noncomm_pairingHamiltonian

-- File 2: InfoGeometry.Nuclear.PairContactLeechGeometry
#print axioms InfoGeometry.Nuclear.PairContactLeechGeometry.occInt_mem_numerator_iff_even
#print axioms InfoGeometry.Nuclear.PairContactLeechGeometry.occVec_apply
#print axioms InfoGeometry.Nuclear.PairContactLeechGeometry.occ_distSq_symmDiff
#print axioms InfoGeometry.Nuclear.PairContactLeechGeometry.occ_distSq_four_iff_transfer
#print axioms InfoGeometry.Nuclear.PairContactLeechGeometry.occ_inner_inter
#print axioms InfoGeometry.Nuclear.PairContactLeechGeometry.embed24_inter_card
#print axioms InfoGeometry.Nuclear.PairContactLeechGeometry.pairingHamiltonian_eq_neg_half_occ_inner
#print axioms InfoGeometry.Nuclear.PairContactLeechGeometry.recoveredPairingEntry_correct
#print axioms InfoGeometry.Nuclear.PairContactLeechGeometry.ge64OrbitalDoublets_eq
#print axioms InfoGeometry.Nuclear.PairContactLeechGeometry.two_mul_ge64OrbitalDoublets_eq
#print axioms InfoGeometry.Nuclear.PairContactLeechGeometry.ge64_capacity
#print axioms InfoGeometry.Nuclear.PairContactLeechGeometry.ge64_exhaustive_pair_count
#print axioms InfoGeometry.Nuclear.PairContactLeechGeometry.ge64_edge_count
#print axioms InfoGeometry.Nuclear.PairContactLeechGeometry.twelveSlot_edge_count
#print axioms InfoGeometry.Nuclear.PairContactLeechGeometry.ge64Hamiltonian_eq
#print axioms InfoGeometry.Nuclear.PairContactLeechGeometry.ge64_ground_energy
#print axioms InfoGeometry.Nuclear.PairContactLeechGeometry.ge64OccSet_card
#print axioms InfoGeometry.Nuclear.PairContactLeechGeometry.ge64OccInt_mem_numerator
#print axioms InfoGeometry.Nuclear.PairContactLeechGeometry.ge64_leech_adj_iff

-- File 3: InfoGeometry.Nuclear.PairContactFeshbachBridge
#print axioms InfoGeometry.Nuclear.PairContactFeshbachBridge.compressionDefect_eq_peirce_gram
#print axioms InfoGeometry.Nuclear.PairContactFeshbachBridge.compressionDefect_quad_nonneg
#print axioms InfoGeometry.Nuclear.PairContactFeshbachBridge.compressionDefect_eq_zero_iff_commute
#print axioms InfoGeometry.Nuclear.PairContactFeshbachBridge.compressionDefect_eq_feshbach_firstMoment
#print axioms InfoGeometry.Nuclear.PairContactFeshbachBridge.effectiveHamiltonian_unit_complement
#print axioms InfoGeometry.Nuclear.PairContactFeshbachBridge.slotNumberOp_symm
#print axioms InfoGeometry.Nuclear.PairContactFeshbachBridge.slotNumberOp_sq
#print axioms InfoGeometry.Nuclear.PairContactFeshbachBridge.perturbedPairHam_symm
#print axioms InfoGeometry.Nuclear.PairContactFeshbachBridge.collectiveBasis3_orthonormal
#print axioms InfoGeometry.Nuclear.PairContactFeshbachBridge.collectiveProj3_idem
#print axioms InfoGeometry.Nuclear.PairContactFeshbachBridge.collectiveProj3_symm
#print axioms InfoGeometry.Nuclear.PairContactFeshbachBridge.collectiveProj3_trace
#print axioms InfoGeometry.Nuclear.PairContactFeshbachBridge.collectiveProj3_comm_pairingHamiltonian
#print axioms InfoGeometry.Nuclear.PairContactFeshbachBridge.perturbed_compressionDefect_diag_occupied
#print axioms InfoGeometry.Nuclear.PairContactFeshbachBridge.perturbed_compressionDefect_diag_empty
#print axioms InfoGeometry.Nuclear.PairContactFeshbachBridge.refinedProj4_comm_perturbed_occupied
#print axioms InfoGeometry.Nuclear.PairContactFeshbachBridge.refinedProj5_comm_perturbed_empty
#print axioms InfoGeometry.Nuclear.PairContactFeshbachBridge.slotNumberOp_noncomm_pairingHamiltonian_zero_one
#print axioms InfoGeometry.Nuclear.PairContactFeshbachBridge.slotNumberOp_not_commute_pairingHamiltonian
#print axioms InfoGeometry.Nuclear.PairContactFeshbachBridge.knillLaflamme_implies_bkk_on_code
#print axioms InfoGeometry.Nuclear.PairContactFeshbachBridge.bkk_comm_iff_defect_cancel

-- File 4: InfoGeometry.Nuclear.PairContactAudit (Witnesses)
#print axioms InfoGeometry.Nuclear.PairContactAudit.witness_twelveSlot_sep_and_spectrum
#print axioms InfoGeometry.Nuclear.PairContactAudit.witness_leech_contact_and_golay_recovery
#print axioms InfoGeometry.Nuclear.PairContactAudit.witness_ge64_leech_contact
#print axioms InfoGeometry.Nuclear.PairContactAudit.witness_symmetry_breaking_occupied_and_empty
