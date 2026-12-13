/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import InfoGeometry.Canonical.Orthogonal55FourComponents
import InfoGeometry.Clifford.Cl55TensorPinRealization
import InfoGeometry.Orthogonal.O55CartanCharPoly
import InfoGeometry.Physics.Cl55SpinorCartanFock
import InfoGeometry.Clifford.Cl55SpinGroupChiralSectorBridge
import InfoGeometry.Clifford.Cl55ChiralSectorFinrankLedger
import InfoGeometry.Clifford.Cl55SpinBivectorChiralityBridge
import InfoGeometry.Clifford.Cl55RealSplitPinVolumeAnticommutation

/-!
# `32 × 32` Spinor Cartan Subalgebra, Chiral Split `16_+ ⊕ 16_-`, and `𝒜_5 ≅ ℝ^{32}`

This module implements R2.4, R2.5, and R2.6 in `MatStage 5`, `SpinorMatrix 5`, and `Cl55`:

1. **R2.4 (`H32` & `10 × 10 ↔ 32 × 32` Intertwining)**:
   - `H32 (k : Fin 5) := (1 / 2 : ℝ) • (F_gen k * E_gen k) = -(1 / 2 : ℝ) • (E_gen k * F_gen k)`
     and exact sign relation `H32 k = -Cl55SpinorCartanFock.H k`.
   - `γ_mat : (SplitIndex → ℝ) →ₗ[ℝ] MatStage 5` and intertwining
     `⁅H32 k, γ_mat v⁆ = γ_mat (H10 k *ᵥ v)`, plus `SpinorMatrix 5` counterparts
     `H32Spinor`, `γ_spinor`, and `H32Spinor_gamma_commutator`.

2. **R2.5 (Simultaneous Spinor Eigenbasis, Characteristic Polynomial, Unconditional `16_+ ⊕ 16_-`)**:
   - `idxToBits : (n : ℕ) → Idx n ≃ (Fin n → Bool)` and exact diagonalization
     `(2 : ℝ) • H32 k = Matrix.diagonal (fun a => if idxToBits 5 a k then 1 else -1)`.
   - Simultaneous 32-element eigenbasis `spinorBasis : Module.Basis (Fin 5 → Bool) ℝ (Idx 5 → ℝ)`
     and `((2 : ℝ) • H32 k).charpoly = (X - 1) ^ 16 * (X + 1) ^ 16`.
   - Unconditional `16_+ ⊕ 16_-` chiral split on `SpinorSpace 5`
     (`chiralPlusSector ≃ₗ[ℝ] chiralMinusSector` via `cl55SpinorAlgEquiv (ι55 (e_pos 0))`,
     giving `Module.finrank ℝ = 16` for both sectors) and on `Idx 5 → ℝ`, plus the chirality
     sign bridge `spinorMatrixToMatStage chirality55 = chiralVolume10D = -gammaChiral`.

3. **R2.6 (Anticommutator Divergence & Maximal Commutative Subalgebra `𝒜_5 ≅ ℝ^{32}`)**:
   - `H10_vs_H32_anticomm_divergence`: `{H_i^{(10)}, H_j^{(10)}} = 0` (`i ≠ j`) vs
     non-vanishing grade-4 `{H_i^{(32)}, H_j^{(32)}} = (1 / 2 : ℝ) • (F_i E_i F_j E_j) ≠ 0`
     (both in `MatStage 5` and `Cl55` via `h32Cl55`).
   - 32 orthogonal minimal idempotents `A5Idempotent s`, `Module.finrank ℝ A5Subalgebra = 32`,
     maximal commutativity, and explicit algebra equivalences
     `A5AlgEquiv : A5Subalgebra ≃ₐ[ℝ] (Fin 32 → ℝ)` and
     `A5Cl55AlgEquiv : A5Cl55Subalgebra ≃ₐ[ℝ] (Fin 32 → ℝ)`.
-/

noncomputable section
set_option autoImplicit false

namespace InfoGeometry.Clifford.Cl55SpinorCartanAlgebra

open scoped BigOperators Matrix Kronecker
open Polynomial
open InfoGeometry.Clifford.Clifford55
open InfoGeometry.Clifford.Cl11TensorTower
open InfoGeometry.Clifford.TowerMatrix
open InfoGeometry.Clifford.Cl55WittCalibratedGamma
open InfoGeometry.Clifford.Cl55WittCalibratedRepresentation
open InfoGeometry.Clifford.Cl55TensorPinRealization
open InfoGeometry.Canonical.Orthogonal55FourComponents
open InfoGeometry.Clifford.O55SymmetricBlockGrading
open InfoGeometry.Orthogonal.O55CartanCharPoly
  (H10 eVec fVec wPlus wMinus H10_mulVec_eVec_self H10_mulVec_fVec_self
   H10_mulVec_eVec_ne H10_mulVec_fVec_ne H10_anticomm_offdiag)
open InfoGeometry.Clifford.SpinorRep
open InfoGeometry.Clifford.Cl55SpinorChirality
open InfoGeometry.Clifford.Cl55SpinBivectorChiralityBridge
open InfoGeometry.Clifford.Cl55SpinGroupChiralSectorBridge

attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-! ## 1. R2.4: `32 × 32` Cartan Generators `H32` and `10 × 10 ↔ 32 × 32` Intertwining -/

/-- The `32 × 32` spinor Cartan boost generator `H_k^{(32)} = (1 / 2) • (F_k * E_k)`. -/
def H32 (k : Fin 5) : MatStage 5 :=
  (1 / 2 : ℝ) • (F_gen k * E_gen k)

theorem H32_eq_neg_half_E_mul_F (k : Fin 5) :
    H32 k = -(1 / 2 : ℝ) • (E_gen k * F_gen k) := by
  have h := E_gen_F_gen_anticomm k k
  have hswap : F_gen k * E_gen k = -(E_gen k * F_gen k) := eq_neg_of_add_eq_zero_right h
  rw [H32, hswap, smul_neg, neg_smul]

theorem H32_eq_neg_fockH (k : Fin 5) :
    H32 k = -InfoGeometry.Physics.Cl55SpinorCartanFock.H k := by
  have hprod : F_gen k * E_gen k = -((2 : ℝ) • InfoGeometry.Physics.Cl55SpinorCartanFock.H k) := by
    rw [E_gen_eq_gammaPlus, F_gen_eq_neg_gammaMinus, neg_mul,
      (InfoGeometry.Physics.Cl55SpinorCartanFock.gammaMinus_mul_gammaPlus_eq_two_H k).1]
  rw [H32, hprod, smul_neg, smul_smul]
  norm_num

theorem two_smul_H32_eq (k : Fin 5) :
    (2 : ℝ) • H32 k = F_gen k * E_gen k := by
  rw [H32, smul_smul]
  norm_num

theorem two_smul_H32_eq_neg_fock (k : Fin 5) :
    (2 : ℝ) • H32 k = -((2 : ℝ) • InfoGeometry.Physics.Cl55SpinorCartanFock.H k) := by
  rw [H32_eq_neg_fockH, smul_neg]

/-- Non-commutativity witnesses on `Matrix (Fin 2) (Fin 2) ℝ` and `MatStage 5` (Trap T16). -/
theorem matrix2_noncomm :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A := by
  refine ⟨hestenesPhaseBase, gamma_0_base, ?_⟩
  intro h
  have h00 := congrFun (congrFun h 0) 0
  norm_num [hestenesPhaseBase, gamma_0_base, InfoGeometry.Clifford.Cl11Matrix.J1,
    Matrix.mul_apply, Fin.sum_univ_two] at h00

theorem E_gen_F_gen_noncomm : E_gen 0 * F_gen 0 ≠ F_gen 0 * E_gen 0 := by
  intro h
  have hanti := E_gen_F_gen_anticomm 0 0
  rw [← h, ← two_smul ℝ] at hanti
  have hzero : E_gen 0 * F_gen 0 = 0 := by
    have h1 := congrArg (fun M : MatStage 5 => (1 / 2 : ℝ) • M) hanti
    simp only [smul_smul, smul_zero] at h1
    norm_num at h1
    exact h1
  have hsq : (E_gen 0 * F_gen 0) * (F_gen 0 * E_gen 0) = -1 := by
    calc
      (E_gen 0 * F_gen 0) * (F_gen 0 * E_gen 0) =
          E_gen 0 * (F_gen 0 * F_gen 0) * E_gen 0 := by noncomm_ring
      _ = E_gen 0 * (-1) * E_gen 0 := by rw [F_gen_sq]
      _ = -(E_gen 0 * E_gen 0) := by noncomm_ring
      _ = -1 := by rw [E_gen_sq]
  rw [hzero, zero_mul] at hsq
  have h01 : (0 : ℝ) = -1 := congrArg (fun M : MatStage 5 => M default default) hsq
  norm_num at h01

theorem H32_E_gen_noncomm : H32 0 * E_gen 0 ≠ E_gen 0 * H32 0 := by
  intro h
  have hanti : E_gen 0 * F_gen 0 = -(F_gen 0 * E_gen 0) := eq_neg_of_add_eq_zero_left (E_gen_F_gen_anticomm 0 0)
  have hcomm2 : ((2 : ℝ) • H32 0) * E_gen 0 = E_gen 0 * ((2 : ℝ) • H32 0) := by
    rw [smul_mul_assoc, mul_smul_comm, h]
  rw [two_smul_H32_eq] at hcomm2
  have hfe : F_gen 0 * E_gen 0 * E_gen 0 = F_gen 0 := by
    rw [mul_assoc, E_gen_sq, mul_one]
  have hef : E_gen 0 * (F_gen 0 * E_gen 0) = -F_gen 0 := by
    rw [← mul_assoc, hanti, neg_mul, mul_assoc, E_gen_sq, mul_one]
  rw [hfe, hef] at hcomm2
  have hF0 : F_gen 0 = 0 := by
    have h2 : F_gen 0 + F_gen 0 = 0 := eq_neg_iff_add_eq_zero.mp hcomm2
    rw [← two_smul ℝ] at h2
    have h1 := congrArg (fun M : MatStage 5 => (1 / 2 : ℝ) • M) h2
    simp only [smul_smul, smul_zero] at h1
    norm_num at h1
    exact h1
  have hsq := F_gen_sq 0
  rw [hF0, zero_mul] at hsq
  have h0neg : (0 : ℝ) = -1 := congrArg (fun M : MatStage 5 => M default default) hsq
  norm_num at h0neg

/-- Clifford gamma map on `(SplitIndex → ℝ)` into `MatStage 5`. -/
def γ_mat : (SplitIndex → ℝ) →ₗ[ℝ] MatStage 5 :=
  wittGamma.comp v55EquivSplitVec.symm.toLinearMap

theorem γ_mat_eVec (j : Fin 5) : γ_mat (eVec j) = E_gen j := by
  have hv : v55EquivSplitVec.symm (eVec j) = e_pos j := by
    ext i <;> simp [v55EquivSplitVec, eVec, e_pos, Pi.single_apply]
  change wittGamma (v55EquivSplitVec.symm (eVec j)) = wittGamma (e_pos j)
  rw [hv]

theorem γ_mat_fVec (j : Fin 5) : γ_mat (fVec j) = F_gen j := by
  have hv : v55EquivSplitVec.symm (fVec j) = f_neg j := by
    ext i <;> simp [v55EquivSplitVec, fVec, f_neg, Pi.single_apply]
  change wittGamma (v55EquivSplitVec.symm (fVec j)) = wittGamma (f_neg j)
  rw [hv]

theorem γ_mat_wPlus (j : Fin 5) : γ_mat (wPlus j) = E_gen j + F_gen j := by
  rw [wPlus, map_add, γ_mat_eVec, γ_mat_fVec]

theorem γ_mat_wMinus (j : Fin 5) : γ_mat (wMinus j) = E_gen j - F_gen j := by
  rw [wMinus, map_sub, γ_mat_eVec, γ_mat_fVec]

private lemma H32_lie_E_gen_self (k : Fin 5) : ⁅H32 k, E_gen k⁆ = F_gen k := by
  have hswap : E_gen k * F_gen k = -(F_gen k * E_gen k) :=
    eq_neg_of_add_eq_zero_left (E_gen_F_gen_anticomm k k)
  rw [Ring.lie_def, H32, smul_mul_assoc, mul_smul_comm, ← smul_sub]
  have hcore : F_gen k * E_gen k * E_gen k - E_gen k * (F_gen k * E_gen k) = (2 : ℝ) • F_gen k := by
    calc
      F_gen k * E_gen k * E_gen k - E_gen k * (F_gen k * E_gen k)
          = F_gen k * (E_gen k * E_gen k) - (E_gen k * F_gen k) * E_gen k := by noncomm_ring
      _ = F_gen k * 1 - (-(F_gen k * E_gen k)) * E_gen k := by rw [E_gen_sq, hswap]
      _ = F_gen k + F_gen k * (E_gen k * E_gen k) := by noncomm_ring
      _ = F_gen k + F_gen k := by rw [E_gen_sq, mul_one]
      _ = (2 : ℝ) • F_gen k := by rw [two_smul]
  rw [hcore, smul_smul]
  norm_num

private lemma H32_lie_F_gen_self (k : Fin 5) : ⁅H32 k, F_gen k⁆ = E_gen k := by
  have hswap : E_gen k * F_gen k = -(F_gen k * E_gen k) :=
    eq_neg_of_add_eq_zero_left (E_gen_F_gen_anticomm k k)
  rw [Ring.lie_def, H32, smul_mul_assoc, mul_smul_comm, ← smul_sub]
  have hcore : F_gen k * E_gen k * F_gen k - F_gen k * (F_gen k * E_gen k) = (2 : ℝ) • E_gen k := by
    calc
      F_gen k * E_gen k * F_gen k - F_gen k * (F_gen k * E_gen k)
          = F_gen k * (E_gen k * F_gen k) - (F_gen k * F_gen k) * E_gen k := by noncomm_ring
      _ = F_gen k * (-(F_gen k * E_gen k)) - (-1) * E_gen k := by rw [hswap, F_gen_sq]
      _ = -((F_gen k * F_gen k) * E_gen k) + E_gen k := by noncomm_ring
      _ = -((-1) * E_gen k) + E_gen k := by rw [F_gen_sq]
      _ = E_gen k + E_gen k := by noncomm_ring
      _ = (2 : ℝ) • E_gen k := by rw [two_smul]
  rw [hcore, smul_smul]
  norm_num

private lemma H32_lie_E_gen_ne {k j : Fin 5} (hjk : j ≠ k) : ⁅H32 k, E_gen j⁆ = 0 := by
  have h1 : E_gen j * F_gen k = -(F_gen k * E_gen j) :=
    eq_neg_of_add_eq_zero_left (E_gen_F_gen_anticomm j k)
  have h2 : E_gen j * E_gen k = -(E_gen k * E_gen j) :=
    eq_neg_of_add_eq_zero_left (E_gen_anticomm hjk)
  have hcomm : E_gen j * (F_gen k * E_gen k) = (F_gen k * E_gen k) * E_gen j :=
    ring_commute_mul_of_anticommute (E_gen j) (F_gen k) (E_gen k) h1 h2
  rw [Ring.lie_def, H32, smul_mul_assoc, mul_smul_comm, ← hcomm, sub_self]

private lemma H32_lie_F_gen_ne {k j : Fin 5} (hjk : j ≠ k) : ⁅H32 k, F_gen j⁆ = 0 := by
  have h1 : F_gen j * F_gen k = -(F_gen k * F_gen j) :=
    eq_neg_of_add_eq_zero_left (F_gen_anticomm hjk)
  have h2 : F_gen j * E_gen k = -(E_gen k * F_gen j) :=
    eq_neg_of_add_eq_zero_right (E_gen_F_gen_anticomm k j)
  have hcomm : F_gen j * (F_gen k * E_gen k) = (F_gen k * E_gen k) * F_gen j :=
    ring_commute_mul_of_anticommute (F_gen j) (F_gen k) (E_gen k) h1 h2
  rw [Ring.lie_def, H32, smul_mul_assoc, mul_smul_comm, ← hcomm, sub_self]

private lemma splitVec_eq_sum_eVec_fVec (v : SplitIndex → ℝ) :
    v = ∑ j : Fin 5, (v (Sum.inl j) • eVec j + v (Sum.inr j) • fVec j) := by
  ext s
  rcases s with i | i
  · simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      eVec, fVec, Sum.elim_inl, Pi.zero_apply, mul_zero, add_zero, Pi.single_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [hj.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      eVec, fVec, Sum.elim_inr, Pi.zero_apply, mul_zero, zero_add, Pi.single_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [hj.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Exact intertwining of the `32 × 32` Cartan generators `H32 k` with the `10 × 10`
Cartan generators `H10 k` through the Clifford map `γ_mat`. -/
theorem H32_gamma_commutator (k : Fin 5) (v : SplitIndex → ℝ) :
    ⁅H32 k, γ_mat v⁆ = γ_mat (H10 k *ᵥ v) := by
  have he : ∀ j : Fin 5, ⁅H32 k, γ_mat (eVec j)⁆ = γ_mat (H10 k *ᵥ eVec j) := by
    intro j
    rw [γ_mat_eVec]
    by_cases hjk : j = k
    · subst hjk
      rw [H10_mulVec_eVec_self, γ_mat_fVec, H32_lie_E_gen_self]
    · rw [H10_mulVec_eVec_ne hjk, map_zero, H32_lie_E_gen_ne hjk]
  have hf : ∀ j : Fin 5, ⁅H32 k, γ_mat (fVec j)⁆ = γ_mat (H10 k *ᵥ fVec j) := by
    intro j
    rw [γ_mat_fVec]
    by_cases hjk : j = k
    · subst hjk
      rw [H10_mulVec_fVec_self, γ_mat_eVec, H32_lie_F_gen_self]
    · rw [H10_mulVec_fVec_ne hjk, map_zero, H32_lie_F_gen_ne hjk]
  conv_lhs => rw [splitVec_eq_sum_eVec_fVec v]
  conv_rhs => rw [splitVec_eq_sum_eVec_fVec v]
  simp only [map_sum, map_add, map_smul, Matrix.mulVec_sum, Matrix.mulVec_add,
    Matrix.mulVec_smul, lie_sum, lie_add, lie_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [he j, hf j]

theorem H32_gamma_commutator_raw (k : Fin 5) (v : SplitIndex → ℝ) :
    H32 k * γ_mat v - γ_mat v * H32 k = γ_mat (H10 k *ᵥ v) :=
  H32_gamma_commutator k v

/-- `SpinorMatrix 5` counterpart of `H32`. -/
def H32Spinor (k : Fin 5) : SpinorMatrix 5 :=
  spinorMatrixToMatStage.symm (H32 k)

/-- `SpinorMatrix 5` counterpart of `γ_mat`. -/
def γ_spinor : (SplitIndex → ℝ) →ₗ[ℝ] SpinorMatrix 5 :=
  (cl55SpinorRepresentation.toLinearMap.comp ι55).comp v55EquivSplitVec.symm.toLinearMap

theorem spinorMatrixToMatStage_symm_γ_mat (v : SplitIndex → ℝ) :
    spinorMatrixToMatStage.symm (γ_mat v) = γ_spinor v := by
  have h1 : γ_mat v = spinorMatrixToMatStage (γ_spinor v) := by
    change wittGamma (v55EquivSplitVec.symm v) =
      spinorMatrixToMatStage (cl55SpinorRepresentation (ι55 (v55EquivSplitVec.symm v)))
    rw [spinorMatrixToMatStage_apply_spinorRep, cl55WittRepresentation_ι]
  rw [h1, spinorMatrixToMatStage.symm_apply_apply]

theorem H32Spinor_gamma_commutator (k : Fin 5) (v : SplitIndex → ℝ) :
    H32Spinor k * γ_spinor v - γ_spinor v * H32Spinor k = γ_spinor (H10 k *ᵥ v) := by
  rw [H32Spinor, ← spinorMatrixToMatStage_symm_γ_mat, ← spinorMatrixToMatStage_symm_γ_mat,
    ← map_mul, ← map_mul, ← map_sub, H32_gamma_commutator_raw]

/-! ## 2. R2.5: Simultaneous Spinor Eigenbasis, Characteristic Polynomial, and Unconditional `16_+ ⊕ 16_-` Split -/

/-- Coordinate-to-bit equivalence `Idx n ≃ (Fin n → Bool)`. -/
def idxToBits : (n : ℕ) → Idx n ≃ (Fin n → Bool)
  | 0 =>
    { toFun := fun _ => Fin.elim0
      invFun := fun _ => (0 : Fin 1)
      left_inv := fun x => Subsingleton.elim _ _
      right_inv := fun f => funext fun i => Fin.elim0 i }
  | n + 1 =>
    { toFun := fun p => Fin.snoc (idxToBits n p.1) (decide (p.2 = 1))
      invFun := fun f => ((idxToBits n).symm (Fin.init f), if f (Fin.last n) then 1 else 0)
      left_inv := fun p => by
        rcases p with ⟨a, b⟩
        change ((idxToBits n).symm (Fin.init (Fin.snoc (α := fun _ => Bool) (idxToBits n a) (decide (b = 1)))),
          if Fin.snoc (α := fun _ => Bool) (idxToBits n a) (decide (b = 1)) (Fin.last n) then 1 else 0) = (a, b)
        rw [Fin.init_snoc, Fin.snoc_last, (idxToBits n).symm_apply_apply a]
        fin_cases b <;> rfl
      right_inv := fun f => by
        have hinit : idxToBits n ((idxToBits n).symm (Fin.init f)) = Fin.init f :=
          (idxToBits n).apply_symm_apply (Fin.init f)
        have hlast : decide ((if f (Fin.last n) then (1 : Fin 2) else 0) = 1) = f (Fin.last n) := by
          cases f (Fin.last n) <;> simp
        change Fin.snoc (idxToBits n ((idxToBits n).symm (Fin.init f)))
          (decide ((if f (Fin.last n) then (1 : Fin 2) else 0) = 1)) = f
        rw [hinit, hlast, Fin.snoc_init_self] }

private def siteDiag (M : Matrix (Fin 2) (Fin 2) ℝ) : (n : ℕ) → Fin n → MatStage n
  | 0, k => Fin.elim0 k
  | n + 1, k =>
      if h : (k : ℕ) < n then
        siteDiag M n ⟨k, h⟩ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)
      else
        (1 : MatStage n) ⊗ₖ M

private lemma hestenesPhaseBase_mul_gamma_0_base :
    hestenesPhaseBase * gamma_0_base = gamma_chiral_base := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hestenesPhaseBase, gamma_0_base, gamma_chiral_base, gamma_1_base,
      InfoGeometry.Clifford.Cl11Matrix.J1, InfoGeometry.Clifford.Cl11Matrix.Eminus,
      Matrix.mul_apply, Fin.sum_univ_two]

private lemma jwStringWithBase_mul_jwStringWithBase (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    ∀ (n : ℕ) (k : Fin n),
      jwStringWithBase A n k * jwStringWithBase B n k = siteDiag (A * B) n k
  | 0, k => Fin.elim0 k
  | n + 1, k => by
    by_cases h : (k : ℕ) < n
    · have hA : jwStringWithBase A (n + 1) k =
          jwStringWithBase A n ⟨k, h⟩ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        dsimp [jwStringWithBase]; simp [h]; rfl
      have hB : jwStringWithBase B (n + 1) k =
          jwStringWithBase B n ⟨k, h⟩ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        dsimp [jwStringWithBase]; simp [h]; rfl
      have hS : siteDiag (A * B) (n + 1) k =
          siteDiag (A * B) n ⟨k, h⟩ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        dsimp [siteDiag]; simp [h]; rfl
      rw [hA, hB, hS]
      have hmul := (Matrix.mul_kronecker_mul
        (jwStringWithBase A n ⟨k, h⟩) (jwStringWithBase B n ⟨k, h⟩)
        (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)).symm
      exact hmul.trans (by
        rw [Matrix.mul_one, jwStringWithBase_mul_jwStringWithBase A B n ⟨k, h⟩])
    · have hA : jwStringWithBase A (n + 1) k = globalChirality n ⊗ₖ A := by
        dsimp [jwStringWithBase]; simp [h]; rfl
      have hB : jwStringWithBase B (n + 1) k = globalChirality n ⊗ₖ B := by
        dsimp [jwStringWithBase]; simp [h]; rfl
      have hS : siteDiag (A * B) (n + 1) k = (1 : MatStage n) ⊗ₖ (A * B) := by
        dsimp [siteDiag]; simp [h]; rfl
      rw [hA, hB, hS]
      have hmul := (Matrix.mul_kronecker_mul
        (globalChirality n) (globalChirality n) A B).symm
      exact hmul.trans (by rw [InfoGeometry.Clifford.JordanWignerCAR.globalChirality_sq n])

private lemma gamma_chiral_base_eq_diagonal :
    gamma_chiral_base =
      Matrix.diagonal (fun b : Fin 2 => if decide (b = 1) then (1 : ℝ) else (-1 : ℝ)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gamma_chiral_base, gamma_0_base, gamma_1_base,
      InfoGeometry.Clifford.Cl11Matrix.J1, InfoGeometry.Clifford.Cl11Matrix.Eminus,
      Matrix.mul_apply, Fin.sum_univ_two]

private lemma kronecker_diagonal {m n : Type*} [DecidableEq m] [DecidableEq n]
    (d₁ : m → ℝ) (d₂ : n → ℝ) :
    Matrix.diagonal d₁ ⊗ₖ Matrix.diagonal d₂ =
      Matrix.diagonal (fun p : m × n => d₁ p.1 * d₂ p.2) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  by_cases hi : i₁ = j₁ <;> by_cases hj : i₂ = j₂ <;>
    simp [Matrix.kroneckerMap_apply, hi, hj]

private lemma siteDiag_gamma_chiral_base_eq_diagonal :
    ∀ (n : ℕ) (k : Fin n),
      siteDiag gamma_chiral_base n k =
        Matrix.diagonal (fun a : Idx n => if idxToBits n a k then (1 : ℝ) else (-1 : ℝ))
  | 0, k => Fin.elim0 k
  | n + 1, k => by
    by_cases h : (k : ℕ) < n
    · have hS : siteDiag gamma_chiral_base (n + 1) k =
          siteDiag gamma_chiral_base n ⟨k, h⟩ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        dsimp [siteDiag]; simp [h]; rfl
      have hrec :
          siteDiag gamma_chiral_base n ⟨k, h⟩ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ) =
            Matrix.diagonal (fun p : Idx n × Fin 2 =>
              (if idxToBits n p.1 ⟨k, h⟩ then (1 : ℝ) else (-1 : ℝ)) * 1) := by
        rw [siteDiag_gamma_chiral_base_eq_diagonal n ⟨k, h⟩, ← Matrix.diagonal_one,
          kronecker_diagonal]
      rw [hS]
      refine hrec.trans ?_
      change Matrix.diagonal (fun p : Idx n × Fin 2 =>
        (if idxToBits n p.1 ⟨k, h⟩ then (1 : ℝ) else (-1 : ℝ)) * 1) =
        Matrix.diagonal (fun a : Idx n × Fin 2 =>
          if idxToBits (n + 1) a k then (1 : ℝ) else (-1 : ℝ))
      congr 1
      ext ⟨a, b⟩
      have hk : k = Fin.castSucc ⟨k, h⟩ := by ext; rfl
      have hbit : idxToBits (n + 1) (a, b) k = idxToBits n a ⟨k, h⟩ := by
        change Fin.snoc (α := fun _ => Bool) (idxToBits n a) (decide (b = 1)) k =
          idxToBits n a ⟨k, h⟩
        conv_lhs => rw [hk, Fin.snoc_castSucc]
      simp [hbit]
    · have hk : k = Fin.last n := by
        ext
        have hle : (k : ℕ) ≤ n := Nat.lt_succ_iff.mp k.isLt
        simp only [Fin.val_last]
        omega
      have hS : siteDiag gamma_chiral_base (n + 1) k =
          (1 : MatStage n) ⊗ₖ gamma_chiral_base := by
        dsimp [siteDiag]; simp [h]; rfl
      have hrec :
          (1 : MatStage n) ⊗ₖ gamma_chiral_base =
            Matrix.diagonal (fun p : Idx n × Fin 2 =>
              (1 : ℝ) * (if decide (p.2 = 1) then (1 : ℝ) else (-1 : ℝ))) := by
        rw [gamma_chiral_base_eq_diagonal, ← Matrix.diagonal_one, kronecker_diagonal]
      rw [hS]
      refine hrec.trans ?_
      change Matrix.diagonal (fun p : Idx n × Fin 2 =>
        (1 : ℝ) * (if decide (p.2 = 1) then (1 : ℝ) else (-1 : ℝ))) =
        Matrix.diagonal (fun a : Idx n × Fin 2 =>
          if idxToBits (n + 1) a k then (1 : ℝ) else (-1 : ℝ))
      congr 1
      ext ⟨a, b⟩
      have hbit : idxToBits (n + 1) (a, b) k = decide (b = 1) := by
        change Fin.snoc (α := fun _ => Bool) (idxToBits n a) (decide (b = 1)) k = decide (b = 1)
        rw [hk, Fin.snoc_last]
      simp [hbit]

/-- `(2 : ℝ) • H32 k` is strictly diagonal in the computational tensor basis `Idx 5`. -/
theorem two_smul_H32_eq_diagonal (k : Fin 5) :
    (2 : ℝ) • H32 k =
      Matrix.diagonal (fun a : Idx 5 => if idxToBits 5 a k then (1 : ℝ) else (-1 : ℝ)) := by
  rw [two_smul_H32_eq, F_gen_eq_jwString, E_gen_eq_jwString,
    jwStringWithBase_mul_jwStringWithBase, hestenesPhaseBase_mul_gamma_0_base]
  exact siteDiag_gamma_chiral_base_eq_diagonal 5 k

theorem H32_eq_diagonal (k : Fin 5) :
    H32 k =
      Matrix.diagonal (fun a : Idx 5 => if idxToBits 5 a k then (1 / 2 : ℝ) else (-1 / 2 : ℝ)) := by
  have h : H32 k = (1 / 2 : ℝ) • ((2 : ℝ) • H32 k) := by
    rw [smul_smul]; norm_num
  rw [h, two_smul_H32_eq_diagonal]
  ext a b
  by_cases hab : a = b
  · subst hab; cases idxToBits 5 a k <;> simp <;> norm_num
  · simp [hab]

/-- Simultaneous 32-element spinor eigenbasis on `Idx 5 → ℝ` indexed by `Fin 5 → Bool`. -/
def spinorBasis : Module.Basis (Fin 5 → Bool) ℝ (Idx 5 → ℝ) :=
  (Pi.basisFun ℝ (Idx 5)).reindex (idxToBits 5)

theorem spinorBasis_apply (s : Fin 5 → Bool) :
    spinorBasis s = Pi.single ((idxToBits 5).symm s) (1 : ℝ) := by
  simp [spinorBasis, Pi.basisFun_apply]

theorem spinorBasis_ne_zero (s : Fin 5 → Bool) : spinorBasis s ≠ 0 := by
  intro h
  have hval := congrFun h ((idxToBits 5).symm s)
  rw [spinorBasis_apply, Pi.single_eq_same, Pi.zero_apply] at hval
  norm_num at hval

theorem H32_mulVec_spinorBasis (k : Fin 5) (s : Fin 5 → Bool) :
    H32 k *ᵥ spinorBasis s =
      (if s k then (1 / 2 : ℝ) else (-1 / 2 : ℝ)) • spinorBasis s := by
  rw [spinorBasis_apply, H32_eq_diagonal, Matrix.diagonal_mulVec_single]
  have hbit : idxToBits 5 ((idxToBits 5).symm s) k = s k := by
    rw [(idxToBits 5).apply_symm_apply s]
  rw [hbit]
  ext a
  by_cases ha : a = (idxToBits 5).symm s <;> simp [ha]

theorem fockH_mulVec_spinorBasis (k : Fin 5) (s : Fin 5 → Bool) :
    InfoGeometry.Physics.Cl55SpinorCartanFock.H k *ᵥ spinorBasis s =
      (if s k then (-1 / 2 : ℝ) else (1 / 2 : ℝ)) • spinorBasis s := by
  have hH : InfoGeometry.Physics.Cl55SpinorCartanFock.H k = -H32 k := by
    rw [H32_eq_neg_fockH, neg_neg]
  rw [hH, Matrix.neg_mulVec, H32_mulVec_spinorBasis]
  cases s k <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> norm_num

private lemma card_boolFun_at (k : Fin 5) (b : Bool) :
    (Finset.univ.filter (fun s : Fin 5 → Bool => s k = b)).card = 16 := by
  fin_cases k <;> cases b <;> decide

/-- Characteristic polynomial of `(2 : ℝ) • H32 k`: `(X - 1)^16 * (X + 1)^16`. -/
theorem two_smul_H32_charpoly (k : Fin 5) :
    ((2 : ℝ) • H32 k).charpoly = (X - 1) ^ 16 * (X + 1) ^ 16 := by
  rw [two_smul_H32_eq_diagonal k, Matrix.charpoly_diagonal]
  have hreindex :
      (∏ a : Idx 5, (X - C (if idxToBits 5 a k then (1 : ℝ) else (-1 : ℝ)))) =
        ∏ s : Fin 5 → Bool, (X - C (if s k then (1 : ℝ) else (-1 : ℝ))) := by
    refine Fintype.prod_equiv (idxToBits 5) _ _ fun a => ?_
    rfl
  rw [hreindex, ← Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin 5 → Bool))
    (fun s => s k = true)]
  have hpos :
      (∏ s ∈ Finset.univ.filter (fun s : Fin 5 → Bool => s k = true),
        (X - C (if s k then (1 : ℝ) else (-1 : ℝ)))) = (X - 1) ^ 16 := by
    have hcongr :
        (∏ s ∈ Finset.univ.filter (fun s : Fin 5 → Bool => s k = true),
          (X - C (if s k then (1 : ℝ) else (-1 : ℝ)))) =
          ∏ _s ∈ Finset.univ.filter (fun s : Fin 5 → Bool => s k = true), (X - 1) := by
      refine Finset.prod_congr rfl fun s hs => ?_
      have hsk : s k = true := (Finset.mem_filter.mp hs).2
      simp [hsk]
    rw [hcongr, Finset.prod_const, card_boolFun_at k true]
  have hneg :
      (∏ s ∈ Finset.univ.filter (fun s : Fin 5 → Bool => ¬s k = true),
        (X - C (if s k then (1 : ℝ) else (-1 : ℝ)))) = (X + 1) ^ 16 := by
    have hfilt :
        Finset.univ.filter (fun s : Fin 5 → Bool => ¬s k = true) =
          Finset.univ.filter (fun s : Fin 5 → Bool => s k = false) := by
      ext s
      simp [Bool.not_eq_true]
    have hcongr :
        (∏ s ∈ Finset.univ.filter (fun s : Fin 5 → Bool => ¬s k = true),
          (X - C (if s k then (1 : ℝ) else (-1 : ℝ)))) =
          ∏ _s ∈ Finset.univ.filter (fun s : Fin 5 → Bool => s k = false), (X + 1) := by
      rw [hfilt]
      refine Finset.prod_congr rfl fun s hs => ?_
      have hsk : s k = false := (Finset.mem_filter.mp hs).2
      simp [hsk, sub_neg_eq_add]
    rw [hcongr, Finset.prod_const, card_boolFun_at k false]
  rw [hpos, hneg]

theorem H32_charpoly (k : Fin 5) :
    (H32 k).charpoly = (X - C (1 / 2 : ℝ)) ^ 16 * (X + C (1 / 2 : ℝ)) ^ 16 := by
  rw [H32_eq_diagonal k, Matrix.charpoly_diagonal]
  have hreindex :
      (∏ a : Idx 5, (X - C (if idxToBits 5 a k then (1 / 2 : ℝ) else (-1 / 2 : ℝ)))) =
        ∏ s : Fin 5 → Bool, (X - C (if s k then (1 / 2 : ℝ) else (-1 / 2 : ℝ))) := by
    refine Fintype.prod_equiv (idxToBits 5) _ _ fun a => ?_
    rfl
  rw [hreindex, ← Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin 5 → Bool))
    (fun s => s k = true)]
  have hpos :
      (∏ s ∈ Finset.univ.filter (fun s : Fin 5 → Bool => s k = true),
        (X - C (if s k then (1 / 2 : ℝ) else (-1 / 2 : ℝ)))) = (X - C (1 / 2 : ℝ)) ^ 16 := by
    have hcongr :
        (∏ s ∈ Finset.univ.filter (fun s : Fin 5 → Bool => s k = true),
          (X - C (if s k then (1 / 2 : ℝ) else (-1 / 2 : ℝ)))) =
          ∏ _s ∈ Finset.univ.filter (fun s : Fin 5 → Bool => s k = true),
            (X - C (1 / 2 : ℝ)) := by
      refine Finset.prod_congr rfl fun s hs => ?_
      have hsk : s k = true := (Finset.mem_filter.mp hs).2
      simp [hsk]
    rw [hcongr, Finset.prod_const, card_boolFun_at k true]
  have hneg :
      (∏ s ∈ Finset.univ.filter (fun s : Fin 5 → Bool => ¬s k = true),
        (X - C (if s k then (1 / 2 : ℝ) else (-1 / 2 : ℝ)))) = (X + C (1 / 2 : ℝ)) ^ 16 := by
    have hfilt :
        Finset.univ.filter (fun s : Fin 5 → Bool => ¬s k = true) =
          Finset.univ.filter (fun s : Fin 5 → Bool => s k = false) := by
      ext s
      simp [Bool.not_eq_true]
    have hcongr :
        (∏ s ∈ Finset.univ.filter (fun s : Fin 5 → Bool => ¬s k = true),
          (X - C (if s k then (1 / 2 : ℝ) else (-1 / 2 : ℝ)))) =
          ∏ _s ∈ Finset.univ.filter (fun s : Fin 5 → Bool => s k = false),
            (X + C (1 / 2 : ℝ)) := by
      rw [hfilt]
      refine Finset.prod_congr rfl fun s hs => ?_
      have hsk : s k = false := (Finset.mem_filter.mp hs).2
      simp [hsk]
      norm_num
    rw [hcongr, Finset.prod_const, card_boolFun_at k false]
  rw [hpos, hneg]

/-! ### Unconditional `16_+ ⊕ 16_-` Chiral Split on `SpinorSpace 5` and `Idx 5 → ℝ` -/

/-- Spinor matrix realization of `e_pos 0` used to exchange `chiralPlusSector` and `chiralMinusSector`. -/
def gammaE0Spinor : SpinorMatrix 5 :=
  cl55SpinorAlgEquiv (ι55 (e_pos 0))

theorem gammaE0Spinor_sq : gammaE0Spinor * gammaE0Spinor = 1 := by
  rw [gammaE0Spinor, ← map_mul, e_pos_mul_self 0, map_one]

theorem gammaE0Spinor_anticomm_chirality55 :
    gammaE0Spinor * chirality55 = -(chirality55 * gammaE0Spinor) := by
  rw [gammaE0Spinor, ← spinorWittVolume_eq_chirality55, spinorWittVolume, ← map_mul,
    cl55WittVolume_anticommutes (e_pos 0), map_neg, map_mul]

theorem chiralMinusProjector_mul_gammaE0Spinor :
    chiralMinusProjector * gammaE0Spinor = gammaE0Spinor * chiralPlusProjector := by
  dsimp [chiralMinusProjector, chiralPlusProjector]
  rw [smul_mul_assoc, mul_smul_comm]
  apply congrArg ((1 / 2 : ℝ) • ·)
  have h := gammaE0Spinor_anticomm_chirality55
  have h' : chirality55 * gammaE0Spinor = -(gammaE0Spinor * chirality55) := by
    calc
      chirality55 * gammaE0Spinor = -(-(chirality55 * gammaE0Spinor)) := by abel
      _ = -(gammaE0Spinor * chirality55) := by rw [h]
  calc
    (1 - chirality55) * gammaE0Spinor = gammaE0Spinor - chirality55 * gammaE0Spinor := by noncomm_ring
    _ = gammaE0Spinor - -(gammaE0Spinor * chirality55) := by rw [h']
    _ = gammaE0Spinor * (1 + chirality55) := by noncomm_ring

theorem chiralPlusProjector_mul_gammaE0Spinor :
    chiralPlusProjector * gammaE0Spinor = gammaE0Spinor * chiralMinusProjector := by
  dsimp [chiralPlusProjector, chiralMinusProjector]
  rw [smul_mul_assoc, mul_smul_comm]
  apply congrArg ((1 / 2 : ℝ) • ·)
  have h := gammaE0Spinor_anticomm_chirality55
  have h' : chirality55 * gammaE0Spinor = -(gammaE0Spinor * chirality55) := by
    calc
      chirality55 * gammaE0Spinor = -(-(chirality55 * gammaE0Spinor)) := by abel
      _ = -(gammaE0Spinor * chirality55) := by rw [h]
  calc
    (1 + chirality55) * gammaE0Spinor = gammaE0Spinor + chirality55 * gammaE0Spinor := by noncomm_ring
    _ = gammaE0Spinor + -(gammaE0Spinor * chirality55) := by rw [h']
    _ = gammaE0Spinor * (1 - chirality55) := by noncomm_ring

theorem gammaE0Spinor_maps_plus_to_minus {v : SpinorSpace 5} (hv : v ∈ chiralPlusSector) :
    gammaE0Spinor *ᵥ v ∈ chiralMinusSector := by
  change chiralMinusProjector *ᵥ (gammaE0Spinor *ᵥ v) = gammaE0Spinor *ᵥ v
  rw [Matrix.mulVec_mulVec, chiralMinusProjector_mul_gammaE0Spinor, ← Matrix.mulVec_mulVec,
    (mem_chiralPlusSector v).mp hv]

theorem gammaE0Spinor_maps_minus_to_plus {v : SpinorSpace 5} (hv : v ∈ chiralMinusSector) :
    gammaE0Spinor *ᵥ v ∈ chiralPlusSector := by
  change chiralPlusProjector *ᵥ (gammaE0Spinor *ᵥ v) = gammaE0Spinor *ᵥ v
  rw [Matrix.mulVec_mulVec, chiralPlusProjector_mul_gammaE0Spinor, ← Matrix.mulVec_mulVec,
    (mem_chiralMinusSector v).mp hv]

/-- Unconditional chiral exchange equivalence `chiralPlusSector ≃ₗ[ℝ] chiralMinusSector`. -/
def chiralSectorExchange : chiralPlusSector ≃ₗ[ℝ] chiralMinusSector where
  toFun v := ⟨gammaE0Spinor *ᵥ v.1, gammaE0Spinor_maps_plus_to_minus v.2⟩
  invFun w := ⟨gammaE0Spinor *ᵥ w.1, gammaE0Spinor_maps_minus_to_plus w.2⟩
  left_inv v := by
    apply Subtype.ext
    change gammaE0Spinor *ᵥ (gammaE0Spinor *ᵥ v.1) = v.1
    rw [Matrix.mulVec_mulVec, gammaE0Spinor_sq, Matrix.one_mulVec]
  right_inv w := by
    apply Subtype.ext
    change gammaE0Spinor *ᵥ (gammaE0Spinor *ᵥ w.1) = w.1
    rw [Matrix.mulVec_mulVec, gammaE0Spinor_sq, Matrix.one_mulVec]
  map_add' x y := by
    apply Subtype.ext
    exact Matrix.mulVec_add gammaE0Spinor x.1 y.1
  map_smul' r x := by
    apply Subtype.ext
    exact Matrix.mulVec_smul gammaE0Spinor r x.1

/-- Unconditional `16`-dimensional positive chiral spinor sector on `SpinorSpace 5`. -/
theorem chiralPlusSector_finrank_eq_sixteen :
    Module.finrank ℝ chiralPlusSector = 16 :=
  (chiralSectors_finrank_eq_sixteen_of_exchange chiralSectorExchange).1

/-- Unconditional `16`-dimensional negative chiral spinor sector on `SpinorSpace 5`. -/
theorem chiralMinusSector_finrank_eq_sixteen :
    Module.finrank ℝ chiralMinusSector = 16 :=
  (chiralSectors_finrank_eq_sixteen_of_exchange chiralSectorExchange).2

/-! ### Exact Chirality Sign Bridge (`chirality55` ↔ `chiralVolume10D` = `-gammaChiral`) and `Idx 5 → ℝ` Chiral Split -/

private lemma globalChirality_eq_diagonal :
    ∀ (n : ℕ),
      globalChirality n =
        Matrix.diagonal (fun a : Idx n => ∏ k : Fin n, if idxToBits n a k then (1 : ℝ) else (-1 : ℝ))
  | 0 => by
    ext i j
    have hij : i = j := Subsingleton.elim i j
    subst hij
    simp [globalChirality, kronPow]
  | n + 1 => by
    have hbase : globalChirality (n + 1) = globalChirality n ⊗ₖ gamma_chiral_base := rfl
    have hrec :
        globalChirality n ⊗ₖ gamma_chiral_base =
          Matrix.diagonal (fun p : Idx n × Fin 2 =>
            (∏ k : Fin n, if idxToBits n p.1 k then (1 : ℝ) else (-1 : ℝ)) *
              (if decide (p.2 = 1) then (1 : ℝ) else (-1 : ℝ))) := by
      rw [globalChirality_eq_diagonal n, gamma_chiral_base_eq_diagonal, kronecker_diagonal]
    rw [hbase]
    refine hrec.trans ?_
    change Matrix.diagonal (fun p : Idx n × Fin 2 =>
      (∏ k : Fin n, if idxToBits n p.1 k then (1 : ℝ) else (-1 : ℝ)) *
        (if decide (p.2 = 1) then (1 : ℝ) else (-1 : ℝ))) =
      Matrix.diagonal (fun a : Idx n × Fin 2 =>
        ∏ k : Fin (n + 1), if idxToBits (n + 1) a k then (1 : ℝ) else (-1 : ℝ))
    congr 1
    ext ⟨a, b⟩
    have hprod :
        (∏ k : Fin (n + 1), if idxToBits (n + 1) (a, b) k then (1 : ℝ) else (-1 : ℝ)) =
          (∏ k : Fin n, if idxToBits n a k then (1 : ℝ) else (-1 : ℝ)) *
            (if decide (b = 1) then (1 : ℝ) else (-1 : ℝ)) := by
      rw [Fin.prod_univ_castSucc]
      congr 1
      · refine Finset.prod_congr rfl fun k _ => ?_
        have hbit : idxToBits (n + 1) (a, b) k.castSucc = idxToBits n a k := by
          change Fin.snoc (α := fun _ => Bool) (idxToBits n a) (decide (b = 1)) k.castSucc =
            idxToBits n a k
          rw [Fin.snoc_castSucc]
        simp [hbit]
      · have hbit : idxToBits (n + 1) (a, b) (Fin.last n) = decide (b = 1) := by
          change Fin.snoc (α := fun _ => Bool) (idxToBits n a) (decide (b = 1)) (Fin.last n) =
            decide (b = 1)
          rw [Fin.snoc_last]
        simp [hbit]
    exact hprod.symm

theorem gammaChiral_eq_diagonal :
    InfoGeometry.Physics.Cl55SpinorCartanFock.gammaChiral =
      Matrix.diagonal (fun a : Idx 5 => ∏ k : Fin 5, if idxToBits 5 a k then (1 : ℝ) else (-1 : ℝ)) :=
  globalChirality_eq_diagonal 5

theorem gammaChiral_eq_prod_two_smul_H32 :
    InfoGeometry.Physics.Cl55SpinorCartanFock.gammaChiral =
      ((2 : ℝ) • H32 0) * ((2 : ℝ) • H32 1) * ((2 : ℝ) • H32 2) *
        ((2 : ℝ) • H32 3) * ((2 : ℝ) • H32 4) := by
  rw [gammaChiral_eq_diagonal, two_smul_H32_eq_diagonal 0, two_smul_H32_eq_diagonal 1,
    two_smul_H32_eq_diagonal 2, two_smul_H32_eq_diagonal 3, two_smul_H32_eq_diagonal 4]
  simp only [Matrix.diagonal_mul_diagonal]
  congr 1
  ext a
  rw [Fin.prod_univ_five]

theorem chiralVolume10D_eq_neg_gammaChiral :
    InfoGeometry.Physics.Cl55SpinorCartanFock.chiralVolume10D =
      -InfoGeometry.Physics.Cl55SpinorCartanFock.gammaChiral := by
  rw [InfoGeometry.Physics.Cl55SpinorCartanFock.chiralVolume10D,
    gammaChiral_eq_prod_two_smul_H32]
  have h0 : (2 : ℝ) • InfoGeometry.Physics.Cl55SpinorCartanFock.H 0 = -((2 : ℝ) • H32 0) := by
    rw [two_smul_H32_eq_neg_fock, neg_neg]
  have h1 : (2 : ℝ) • InfoGeometry.Physics.Cl55SpinorCartanFock.H 1 = -((2 : ℝ) • H32 1) := by
    rw [two_smul_H32_eq_neg_fock, neg_neg]
  have h2 : (2 : ℝ) • InfoGeometry.Physics.Cl55SpinorCartanFock.H 2 = -((2 : ℝ) • H32 2) := by
    rw [two_smul_H32_eq_neg_fock, neg_neg]
  have h3 : (2 : ℝ) • InfoGeometry.Physics.Cl55SpinorCartanFock.H 3 = -((2 : ℝ) • H32 3) := by
    rw [two_smul_H32_eq_neg_fock, neg_neg]
  have h4 : (2 : ℝ) • InfoGeometry.Physics.Cl55SpinorCartanFock.H 4 = -((2 : ℝ) • H32 4) := by
    rw [two_smul_H32_eq_neg_fock, neg_neg]
  rw [h0, h1, h2, h3, h4]
  simp only [neg_mul, mul_neg, neg_neg]

private lemma E_gen_mul_F_gen_eq_two_smul_fockH (k : Fin 5) :
    E_gen k * F_gen k = (2 : ℝ) • InfoGeometry.Physics.Cl55SpinorCartanFock.H k := by
  rw [E_gen_eq_gammaPlus, F_gen_eq_neg_gammaMinus, mul_neg,
    (InfoGeometry.Physics.Cl55SpinorCartanFock.gammaMinus_mul_gammaPlus_eq_two_H k).2, neg_neg]

private lemma E_gen_swap_F_gen (i j : Fin 5) : E_gen i * F_gen j = -(F_gen j * E_gen i) :=
  eq_neg_of_add_eq_zero_left (E_gen_F_gen_anticomm i j)

private lemma E_gen_swap_E_gen {i j : Fin 5} (hij : i ≠ j) : E_gen i * E_gen j = -(E_gen j * E_gen i) :=
  eq_neg_of_add_eq_zero_left (E_gen_anticomm hij)

private lemma F_gen_swap_F_gen {i j : Fin 5} (hij : i ≠ j) : F_gen i * F_gen j = -(F_gen j * F_gen i) :=
  eq_neg_of_add_eq_zero_left (F_gen_anticomm hij)

theorem cl55PlusToMat32_cl55WittVolume :
    cl55PlusToMat32 cl55WittVolume =
      InfoGeometry.Physics.Cl55SpinorCartanFock.chiralVolume10D := by
  have hprod :
      cl55PlusToMat32 cl55WittVolume =
        (E_gen 0 * E_gen 1 * E_gen 2 * E_gen 3 * E_gen 4) *
          (F_gen 0 * F_gen 1 * F_gen 2 * F_gen 3 * F_gen 4) := by
    dsimp [cl55WittVolume, InfoGeometry.Clifford.KoszulFoundation.cliffordVolumeElement,
      cl55WittVolumeList]
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ,
      List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ,
      List.ofFn_zero]
    simp only [cl55WittBasisFin, Matrix.cons_val_zero, Matrix.cons_val_succ,
      wittBasis_left, wittBasis_right, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, map_mul, map_one, cl55PlusToMat32_e_pos, cl55PlusToMat32_f_neg]
    noncomm_ring
  rw [hprod]
  -- Move F₀ past E₄, E₃, E₂, E₁ (4 swaps = +1)
  have s0 :
      E_gen 1 * E_gen 2 * E_gen 3 * E_gen 4 * F_gen 0 =
        F_gen 0 * E_gen 1 * E_gen 2 * E_gen 3 * E_gen 4 := by
    calc
      E_gen 1 * E_gen 2 * E_gen 3 * E_gen 4 * F_gen 0
          = E_gen 1 * E_gen 2 * E_gen 3 * (E_gen 4 * F_gen 0) := by noncomm_ring
      _ = -(E_gen 1 * E_gen 2 * (E_gen 3 * F_gen 0) * E_gen 4) := by
        rw [E_gen_swap_F_gen 4 0]; noncomm_ring
      _ = E_gen 1 * (E_gen 2 * F_gen 0) * E_gen 3 * E_gen 4 := by
        rw [E_gen_swap_F_gen 3 0]; noncomm_ring
      _ = -(E_gen 1 * F_gen 0) * E_gen 2 * E_gen 3 * E_gen 4 := by
        rw [E_gen_swap_F_gen 2 0]; noncomm_ring
      _ = F_gen 0 * E_gen 1 * E_gen 2 * E_gen 3 * E_gen 4 := by
        rw [E_gen_swap_F_gen 1 0]; noncomm_ring
  -- Move F₁ past E₄, E₃, E₂ (3 swaps = -1)
  have s1 :
      E_gen 2 * E_gen 3 * E_gen 4 * F_gen 1 =
        -(F_gen 1 * E_gen 2 * E_gen 3 * E_gen 4) := by
    calc
      E_gen 2 * E_gen 3 * E_gen 4 * F_gen 1
          = E_gen 2 * E_gen 3 * (E_gen 4 * F_gen 1) := by noncomm_ring
      _ = -(E_gen 2 * (E_gen 3 * F_gen 1) * E_gen 4) := by
        rw [E_gen_swap_F_gen 4 1]; noncomm_ring
      _ = (E_gen 2 * F_gen 1) * E_gen 3 * E_gen 4 := by
        rw [E_gen_swap_F_gen 3 1]; noncomm_ring
      _ = -(F_gen 1 * E_gen 2 * E_gen 3 * E_gen 4) := by
        rw [E_gen_swap_F_gen 2 1]; noncomm_ring
  -- Move F₂ past E₄, E₃ (2 swaps = +1)
  have s2 :
      E_gen 3 * E_gen 4 * F_gen 2 = F_gen 2 * E_gen 3 * E_gen 4 := by
    calc
      E_gen 3 * E_gen 4 * F_gen 2
          = E_gen 3 * (E_gen 4 * F_gen 2) := by noncomm_ring
      _ = -(E_gen 3 * F_gen 2) * E_gen 4 := by
        rw [E_gen_swap_F_gen 4 2]; noncomm_ring
      _ = F_gen 2 * E_gen 3 * E_gen 4 := by
        rw [E_gen_swap_F_gen 3 2]; noncomm_ring
  -- Move F₃ past E₄ (1 swap = -1)
  have s3 : E_gen 4 * F_gen 3 = -(F_gen 3 * E_gen 4) := E_gen_swap_F_gen 4 3
  have hreorder :
      (E_gen 0 * E_gen 1 * E_gen 2 * E_gen 3 * E_gen 4) *
          (F_gen 0 * F_gen 1 * F_gen 2 * F_gen 3 * F_gen 4) =
        (E_gen 0 * F_gen 0) * (E_gen 1 * F_gen 1) * (E_gen 2 * F_gen 2) *
          (E_gen 3 * F_gen 3) * (E_gen 4 * F_gen 4) := by
    calc
      (E_gen 0 * E_gen 1 * E_gen 2 * E_gen 3 * E_gen 4) *
          (F_gen 0 * F_gen 1 * F_gen 2 * F_gen 3 * F_gen 4)
          = E_gen 0 * (E_gen 1 * E_gen 2 * E_gen 3 * E_gen 4 * F_gen 0) *
              (F_gen 1 * F_gen 2 * F_gen 3 * F_gen 4) := by noncomm_ring
      _ = (E_gen 0 * F_gen 0) *
            (E_gen 1 * (E_gen 2 * E_gen 3 * E_gen 4 * F_gen 1)) *
            (F_gen 2 * F_gen 3 * F_gen 4) := by rw [s0]; noncomm_ring
      _ = -((E_gen 0 * F_gen 0) * (E_gen 1 * F_gen 1) *
            (E_gen 2 * (E_gen 3 * E_gen 4 * F_gen 2)) *
            (F_gen 3 * F_gen 4)) := by rw [s1]; noncomm_ring
      _ = -((E_gen 0 * F_gen 0) * (E_gen 1 * F_gen 1) * (E_gen 2 * F_gen 2) *
            (E_gen 3 * (E_gen 4 * F_gen 3)) * F_gen 4) := by rw [s2]; noncomm_ring
      _ = (E_gen 0 * F_gen 0) * (E_gen 1 * F_gen 1) * (E_gen 2 * F_gen 2) *
            (E_gen 3 * F_gen 3) * (E_gen 4 * F_gen 4) := by rw [s3]; noncomm_ring
  rw [hreorder, E_gen_mul_F_gen_eq_two_smul_fockH 0, E_gen_mul_F_gen_eq_two_smul_fockH 1,
    E_gen_mul_F_gen_eq_two_smul_fockH 2, E_gen_mul_F_gen_eq_two_smul_fockH 3,
    E_gen_mul_F_gen_eq_two_smul_fockH 4]
  rfl

theorem spinorMatrixToMatStage_chirality55_eq_chiralVolume10D :
    spinorMatrixToMatStage chirality55 =
      InfoGeometry.Physics.Cl55SpinorCartanFock.chiralVolume10D := by
  rw [← spinorWittVolume_eq_chirality55, spinorWittVolume]
  change spinorMatrixToMatStage (cl55SpinorAlgEquiv.toAlgHom cl55WittVolume) = _
  rw [cl55SpinorAlgEquiv_toAlgHom_eq_representation, spinorMatrixToMatStage_apply_spinorRep]
  exact cl55PlusToMat32_cl55WittVolume

theorem spinorMatrixToMatStage_chirality55_eq_neg_gammaChiral :
    spinorMatrixToMatStage chirality55 =
      -InfoGeometry.Physics.Cl55SpinorCartanFock.gammaChiral := by
  rw [spinorMatrixToMatStage_chirality55_eq_chiralVolume10D, chiralVolume10D_eq_neg_gammaChiral]

theorem spinorMatrixToMatStage_chiralPlusProjector :
    spinorMatrixToMatStage chiralPlusProjector =
      InfoGeometry.Physics.Cl55SpinorCartanFock.PMinus := by
  dsimp [chiralPlusProjector, InfoGeometry.Physics.Cl55SpinorCartanFock.PMinus]
  rw [map_smul, map_add, map_one, spinorMatrixToMatStage_chirality55_eq_neg_gammaChiral,
    sub_eq_add_neg]

theorem spinorMatrixToMatStage_chiralMinusProjector :
    spinorMatrixToMatStage chiralMinusProjector =
      InfoGeometry.Physics.Cl55SpinorCartanFock.PPlus := by
  dsimp [chiralMinusProjector, InfoGeometry.Physics.Cl55SpinorCartanFock.PPlus]
  rw [map_smul, map_sub, map_one, spinorMatrixToMatStage_chirality55_eq_neg_gammaChiral,
    sub_neg_eq_add]

/-- Chiral sign eigenvalue of `gammaChiral` on `spinorBasis s`. -/
def chiralSign (s : Fin 5 → Bool) : ℝ :=
  ∏ k : Fin 5, if s k then (1 : ℝ) else (-1 : ℝ)

theorem gammaChiral_mulVec_spinorBasis (s : Fin 5 → Bool) :
    InfoGeometry.Physics.Cl55SpinorCartanFock.gammaChiral *ᵥ spinorBasis s =
      chiralSign s • spinorBasis s := by
  rw [spinorBasis_apply, gammaChiral_eq_diagonal, Matrix.diagonal_mulVec_single]
  have hbit :
      (∏ k : Fin 5, if idxToBits 5 ((idxToBits 5).symm s) k then (1 : ℝ) else (-1 : ℝ)) =
        chiralSign s := by
    dsimp [chiralSign]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [(idxToBits 5).apply_symm_apply s]
  rw [hbit]
  ext a
  by_cases ha : a = (idxToBits 5).symm s <;> simp [ha]

/-- Positive chiral sector on `Idx 5 → ℝ` (`PPlus *ᵥ v = v`). -/
def matChiralPlusSector : Submodule ℝ (Idx 5 → ℝ) where
  carrier := {v | InfoGeometry.Physics.Cl55SpinorCartanFock.PPlus *ᵥ v = v}
  zero_mem' := by simp
  add_mem' := fun {u v} hu hv => by
    change InfoGeometry.Physics.Cl55SpinorCartanFock.PPlus *ᵥ (u + v) = u + v
    rw [Matrix.mulVec_add, hu, hv]
  smul_mem' := fun r {v} hv => by
    change InfoGeometry.Physics.Cl55SpinorCartanFock.PPlus *ᵥ (r • v) = r • v
    rw [Matrix.mulVec_smul, hv]

/-- Negative chiral sector on `Idx 5 → ℝ` (`PMinus *ᵥ v = v`). -/
def matChiralMinusSector : Submodule ℝ (Idx 5 → ℝ) where
  carrier := {v | InfoGeometry.Physics.Cl55SpinorCartanFock.PMinus *ᵥ v = v}
  zero_mem' := by simp
  add_mem' := fun {u v} hu hv => by
    change InfoGeometry.Physics.Cl55SpinorCartanFock.PMinus *ᵥ (u + v) = u + v
    rw [Matrix.mulVec_add, hu, hv]
  smul_mem' := fun r {v} hv => by
    change InfoGeometry.Physics.Cl55SpinorCartanFock.PMinus *ᵥ (r • v) = r • v
    rw [Matrix.mulVec_smul, hv]

theorem matChiralSectors_isCompl : IsCompl matChiralPlusSector matChiralMinusSector := by
  have hdisj : Disjoint matChiralPlusSector matChiralMinusSector := by
    rw [Submodule.disjoint_def]
    intro v hvP hvM
    have h1 : InfoGeometry.Physics.Cl55SpinorCartanFock.PPlus *ᵥ
        (InfoGeometry.Physics.Cl55SpinorCartanFock.PMinus *ᵥ v) = v := by
      have hm : InfoGeometry.Physics.Cl55SpinorCartanFock.PMinus *ᵥ v = v := hvM
      rw [hm]
      exact hvP
    rw [Matrix.mulVec_mulVec, InfoGeometry.Physics.Cl55SpinorCartanFock.PPlus_mul_PMinus,
      Matrix.zero_mulVec] at h1
    exact h1.symm
  have hcodisj : Codisjoint matChiralPlusSector matChiralMinusSector := by
    rw [codisjoint_iff, Submodule.eq_top_iff']
    intro v
    rw [Submodule.mem_sup]
    refine ⟨InfoGeometry.Physics.Cl55SpinorCartanFock.PPlus *ᵥ v, ?_,
      InfoGeometry.Physics.Cl55SpinorCartanFock.PMinus *ᵥ v, ?_, ?_⟩
    · change InfoGeometry.Physics.Cl55SpinorCartanFock.PPlus *ᵥ
          (InfoGeometry.Physics.Cl55SpinorCartanFock.PPlus *ᵥ v) = _
      rw [Matrix.mulVec_mulVec, InfoGeometry.Physics.Cl55SpinorCartanFock.PPlus_sq]
    · change InfoGeometry.Physics.Cl55SpinorCartanFock.PMinus *ᵥ
          (InfoGeometry.Physics.Cl55SpinorCartanFock.PMinus *ᵥ v) = _
      rw [Matrix.mulVec_mulVec, InfoGeometry.Physics.Cl55SpinorCartanFock.PMinus_sq]
    · rw [← Matrix.add_mulVec, InfoGeometry.Physics.Cl55SpinorCartanFock.P_sum, Matrix.one_mulVec]
  exact ⟨hdisj, hcodisj⟩

private lemma gammaChiral_anticomm_E_gen (k : Fin 5) :
    InfoGeometry.Physics.Cl55SpinorCartanFock.gammaChiral * E_gen k =
      -(E_gen k * InfoGeometry.Physics.Cl55SpinorCartanFock.gammaChiral) := by
  rw [E_gen_eq_creation_add_annihilation]
  change InfoGeometry.Physics.Cl55SpinorCartanFock.gammaChiral *
      (InfoGeometry.Physics.Cl55SpinorCartanFock.e k +
        InfoGeometry.Physics.Cl55SpinorCartanFock.f k) =
    -((InfoGeometry.Physics.Cl55SpinorCartanFock.e k +
        InfoGeometry.Physics.Cl55SpinorCartanFock.f k) *
      InfoGeometry.Physics.Cl55SpinorCartanFock.gammaChiral)
  rw [mul_add, add_mul,
    InfoGeometry.Physics.Cl55SpinorCartanFock.gammaChiral_e_anticomm k,
    InfoGeometry.Physics.Cl55SpinorCartanFock.gammaChiral_f_anticomm k]
  abel

private lemma PMinus_mul_E_gen0 :
    InfoGeometry.Physics.Cl55SpinorCartanFock.PMinus * E_gen 0 =
      E_gen 0 * InfoGeometry.Physics.Cl55SpinorCartanFock.PPlus := by
  dsimp [InfoGeometry.Physics.Cl55SpinorCartanFock.PMinus,
    InfoGeometry.Physics.Cl55SpinorCartanFock.PPlus]
  rw [smul_mul_assoc, mul_smul_comm]
  apply congrArg ((1 / 2 : ℝ) • ·)
  rw [sub_mul, mul_add, one_mul, mul_one, gammaChiral_anticomm_E_gen 0]
  noncomm_ring

private lemma PPlus_mul_E_gen0 :
    InfoGeometry.Physics.Cl55SpinorCartanFock.PPlus * E_gen 0 =
      E_gen 0 * InfoGeometry.Physics.Cl55SpinorCartanFock.PMinus := by
  dsimp [InfoGeometry.Physics.Cl55SpinorCartanFock.PPlus,
    InfoGeometry.Physics.Cl55SpinorCartanFock.PMinus]
  rw [smul_mul_assoc, mul_smul_comm]
  apply congrArg ((1 / 2 : ℝ) • ·)
  rw [add_mul, mul_sub, one_mul, mul_one, gammaChiral_anticomm_E_gen 0]
  noncomm_ring

/-- Chiral exchange equivalence `matChiralPlusSector ≃ₗ[ℝ] matChiralMinusSector` on `Idx 5 → ℝ`. -/
def matChiralSectorExchange : matChiralPlusSector ≃ₗ[ℝ] matChiralMinusSector where
  toFun v := ⟨E_gen 0 *ᵥ v.1, by
    change InfoGeometry.Physics.Cl55SpinorCartanFock.PMinus *ᵥ (E_gen 0 *ᵥ v.1) = E_gen 0 *ᵥ v.1
    rw [Matrix.mulVec_mulVec, PMinus_mul_E_gen0, ← Matrix.mulVec_mulVec]
    have hv : InfoGeometry.Physics.Cl55SpinorCartanFock.PPlus *ᵥ v.1 = v.1 := v.2
    rw [hv]⟩
  invFun w := ⟨E_gen 0 *ᵥ w.1, by
    change InfoGeometry.Physics.Cl55SpinorCartanFock.PPlus *ᵥ (E_gen 0 *ᵥ w.1) = E_gen 0 *ᵥ w.1
    rw [Matrix.mulVec_mulVec, PPlus_mul_E_gen0, ← Matrix.mulVec_mulVec]
    have hw : InfoGeometry.Physics.Cl55SpinorCartanFock.PMinus *ᵥ w.1 = w.1 := w.2
    rw [hw]⟩
  left_inv v := by
    apply Subtype.ext
    change E_gen 0 *ᵥ (E_gen 0 *ᵥ v.1) = v.1
    rw [Matrix.mulVec_mulVec, E_gen_sq 0, Matrix.one_mulVec]
  right_inv w := by
    apply Subtype.ext
    change E_gen 0 *ᵥ (E_gen 0 *ᵥ w.1) = w.1
    rw [Matrix.mulVec_mulVec, E_gen_sq 0, Matrix.one_mulVec]
  map_add' x y := by
    apply Subtype.ext
    exact Matrix.mulVec_add (E_gen 0) x.1 y.1
  map_smul' r x := by
    apply Subtype.ext
    exact Matrix.mulVec_smul (E_gen 0) r x.1

theorem matChiralPlusSector_finrank_eq_sixteen :
    Module.finrank ℝ matChiralPlusSector = 16 := by
  have hsum := Submodule.finrank_add_eq_of_isCompl matChiralSectors_isCompl
  have heq : Module.finrank ℝ matChiralPlusSector = Module.finrank ℝ matChiralMinusSector :=
    matChiralSectorExchange.finrank_eq
  have htop : Module.finrank ℝ (Idx 5 → ℝ) = 32 := by
    rw [Module.finrank_fintype_fun_eq_card, idx_card_pow_two 5]
    norm_num
  omega

theorem matChiralMinusSector_finrank_eq_sixteen :
    Module.finrank ℝ matChiralMinusSector = 16 := by
  rw [← matChiralSectorExchange.finrank_eq]
  exact matChiralPlusSector_finrank_eq_sixteen

/-! ## 3. R2.6: Anticommutator Divergence and Maximal Commutative Subalgebra `𝒜_5 ≅ ℝ^{32}` -/

theorem H32_comm (i j : Fin 5) : H32 i * H32 j = H32 j * H32 i := by
  have h2 : ((2 : ℝ) • H32 i) * ((2 : ℝ) • H32 j) = ((2 : ℝ) • H32 j) * ((2 : ℝ) • H32 i) := by
    rw [two_smul_H32_eq_diagonal i, two_smul_H32_eq_diagonal j,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    ext a
    exact mul_comm _ _
  have h4 : (4 : ℝ) • (H32 i * H32 j) = (4 : ℝ) • (H32 j * H32 i) := by
    have h4' : (2 : ℝ) • ((2 : ℝ) • (H32 i * H32 j)) = (2 : ℝ) • ((2 : ℝ) • (H32 j * H32 i)) := by
      simpa only [smul_mul_assoc, mul_smul_comm] using h2
    simpa [smul_smul] using h4'
  have h := congrArg (fun M : MatStage 5 => (1 / 4 : ℝ) • M) h4
  simp only [smul_smul] at h
  norm_num at h
  exact h

theorem H32_lie_comm (i j : Fin 5) : ⁅H32 i, H32 j⁆ = 0 := by
  rw [Ring.lie_def, H32_comm i j, sub_self]

theorem two_smul_H32_sq (k : Fin 5) : ((2 : ℝ) • H32 k) * ((2 : ℝ) • H32 k) = 1 := by
  rw [two_smul_H32_eq_diagonal k, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  ext a
  cases idxToBits 5 a k <;> norm_num

theorem H32_sq (k : Fin 5) : H32 k * H32 k = (1 / 4 : ℝ) • (1 : MatStage 5) := by
  have h := congrArg (fun M : MatStage 5 => (1 / 4 : ℝ) • M) (two_smul_H32_sq k)
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul] at h
  norm_num at h
  exact h

theorem H32_anticomm_diag (k : Fin 5) :
    H32 k * H32 k + H32 k * H32 k = (1 / 2 : ℝ) • (1 : MatStage 5) := by
  rw [H32_sq k, ← two_smul ℝ, smul_smul]
  norm_num

theorem H32_anticomm_eq (i j : Fin 5) :
    H32 i * H32 j + H32 j * H32 i = (1 / 2 : ℝ) • (F_gen i * E_gen i * F_gen j * E_gen j) := by
  rw [← H32_comm i j, ← two_smul ℝ]
  simp only [H32, smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
  norm_num

theorem H32_anticomm_ne_zero (i j : Fin 5) :
    H32 i * H32 j + H32 j * H32 i ≠ 0 := by
  intro hzero
  have hmul : (H32 i * H32 j + H32 j * H32 i) *ᵥ spinorBasis (fun _ => true) =
      (1 / 2 : ℝ) • spinorBasis (fun _ => true) := by
    rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      H32_mulVec_spinorBasis, H32_mulVec_spinorBasis, Matrix.mulVec_smul,
      H32_mulVec_spinorBasis, Matrix.mulVec_smul, H32_mulVec_spinorBasis]
    simp only [↓reduceIte, smul_smul, ← add_smul]
    norm_num
  rw [hzero, Matrix.zero_mulVec] at hmul
  have hv0 : spinorBasis (fun _ => true) = 0 := by
    have h2 := congrArg (fun u : Idx 5 → ℝ => (2 : ℝ) • u) hmul
    simp only [smul_zero, smul_smul] at h2
    norm_num at h2
    exact h2.symm
  exact spinorBasis_ne_zero (fun _ => true) hv0

/-- Exact `10 × 10` vs `32 × 32` off-diagonal anticommutator divergence:
`{H_i^{(10)}, H_j^{(10)}} = 0` whereas `{H_i^{(32)}, H_j^{(32)}} ≠ 0` (`i ≠ j`). -/
theorem H10_vs_H32_anticomm_divergence {i j : Fin 5} (hij : i ≠ j) :
    H10 i * H10 j + H10 j * H10 i = 0 ∧ H32 i * H32 j + H32 j * H32 i ≠ 0 :=
  ⟨H10_anticomm_offdiag hij, H32_anticomm_ne_zero i j⟩

/-- `Cl55` preimage of `H32 k`. -/
def h32Cl55 (k : Fin 5) : Cl55 :=
  (1 / 2 : ℝ) • (ι55 (f_neg k) * ι55 (e_pos k))

@[simp] theorem cl55PlusToMat32_h32Cl55 (k : Fin 5) :
    cl55PlusToMat32 (h32Cl55 k) = H32 k := by
  simp only [h32Cl55, H32, map_smul, map_mul, cl55PlusToMat32_f_neg, cl55PlusToMat32_e_pos]

theorem h32Cl55_anticomm_eq (i j : Fin 5) :
    h32Cl55 i * h32Cl55 j + h32Cl55 j * h32Cl55 i =
      (1 / 2 : ℝ) • (ι55 (f_neg i) * ι55 (e_pos i) * ι55 (f_neg j) * ι55 (e_pos j)) := by
  apply cl55PlusToMat32.injective
  simp only [map_add, map_mul, map_smul, cl55PlusToMat32_h32Cl55,
    cl55PlusToMat32_f_neg, cl55PlusToMat32_e_pos]
  exact H32_anticomm_eq i j

theorem h32Cl55_anticomm_ne_zero (i j : Fin 5) :
    h32Cl55 i * h32Cl55 j + h32Cl55 j * h32Cl55 i ≠ 0 := by
  intro h
  have hmat := congrArg cl55PlusToMat32 h
  simp only [map_add, map_mul, map_zero, cl55PlusToMat32_h32Cl55] at hmat
  exact H32_anticomm_ne_zero i j hmat

/-! ### `𝒜_5 = Algebra.adjoin ℝ (Set.range H32) ≅ ℝ^{32}` -/

/-- The `32`-dimensional maximal commutative Cartan subalgebra `𝒜_5 ≤ MatStage 5`. -/
def A5Subalgebra : Subalgebra ℝ (MatStage 5) :=
  Algebra.adjoin ℝ (Set.range H32)

/-- The `Cl55` preimage of `𝒜_5`. -/
def A5Cl55Subalgebra : Subalgebra ℝ Cl55 :=
  Algebra.adjoin ℝ (Set.range h32Cl55)

/-- Single-mode spectral projector `(1 / 2) • I ± H32 k`. -/
def cartanModeProj (k : Fin 5) (b : Bool) : MatStage 5 :=
  (1 / 2 : ℝ) • (1 : MatStage 5) + (if b then (1 : ℝ) else (-1 : ℝ)) • H32 k

/-- The 32 orthogonal minimal idempotents of `𝒜_5`. -/
def A5Idempotent (s : Fin 5 → Bool) : MatStage 5 :=
  cartanModeProj 0 (s 0) * cartanModeProj 1 (s 1) * cartanModeProj 2 (s 2) *
    cartanModeProj 3 (s 3) * cartanModeProj 4 (s 4)

theorem cartanModeProj_eq_diagonal (k : Fin 5) (b : Bool) :
    cartanModeProj k b =
      Matrix.diagonal (fun a : Idx 5 => if idxToBits 5 a k = b then (1 : ℝ) else 0) := by
  rw [cartanModeProj, H32_eq_diagonal]
  ext a b'
  by_cases hab : a = b'
  · subst hab
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq,
      Matrix.diagonal_apply_eq]
    cases idxToBits 5 a k <;> cases b <;> simp <;> norm_num
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_ne hab,
      Matrix.diagonal_apply_ne _ hab, mul_zero, add_zero]

theorem A5Idempotent_eq_diagonal (s : Fin 5 → Bool) :
    A5Idempotent s =
      Matrix.diagonal (fun a : Idx 5 => if idxToBits 5 a = s then (1 : ℝ) else 0) := by
  rw [A5Idempotent, cartanModeProj_eq_diagonal 0 (s 0), cartanModeProj_eq_diagonal 1 (s 1),
    cartanModeProj_eq_diagonal 2 (s 2), cartanModeProj_eq_diagonal 3 (s 3),
    cartanModeProj_eq_diagonal 4 (s 4)]
  simp only [Matrix.diagonal_mul_diagonal]
  congr 1
  ext a
  by_cases h0 : idxToBits 5 a 0 = s 0 <;>
  by_cases h1 : idxToBits 5 a 1 = s 1 <;>
  by_cases h2 : idxToBits 5 a 2 = s 2 <;>
  by_cases h3 : idxToBits 5 a 3 = s 3 <;>
  by_cases h4 : idxToBits 5 a 4 = s 4
  · have heq : idxToBits 5 a = s := by
      ext k
      fin_cases k <;> assumption
    simp [h0, h1, h2, h3, h4, heq]
  all_goals
    have hne : idxToBits 5 a ≠ s := by
      intro heq
      have hk := congrFun heq
      first
        | exact h0 (hk (0 : Fin 5))
        | exact h1 (hk (1 : Fin 5))
        | exact h2 (hk (2 : Fin 5))
        | exact h3 (hk (3 : Fin 5))
        | exact h4 (hk (4 : Fin 5))
    simp [h0, h1, h2, h3, h4, hne]

theorem cartanModeProj_mem (k : Fin 5) (b : Bool) : cartanModeProj k b ∈ A5Subalgebra := by
  rw [cartanModeProj]
  have hH : H32 k ∈ A5Subalgebra := Algebra.subset_adjoin ⟨k, rfl⟩
  exact add_mem (Subalgebra.smul_mem A5Subalgebra (one_mem A5Subalgebra) _)
    (Subalgebra.smul_mem A5Subalgebra hH _)

theorem A5Idempotent_mem (s : Fin 5 → Bool) : A5Idempotent s ∈ A5Subalgebra := by
  rw [A5Idempotent]
  exact mul_mem (mul_mem (mul_mem (mul_mem (cartanModeProj_mem 0 (s 0))
    (cartanModeProj_mem 1 (s 1))) (cartanModeProj_mem 2 (s 2)))
    (cartanModeProj_mem 3 (s 3))) (cartanModeProj_mem 4 (s 4))

theorem A5Idempotent_mul (s t : Fin 5 → Bool) :
    A5Idempotent s * A5Idempotent t = if s = t then A5Idempotent s else 0 := by
  by_cases hst : s = t
  · subst hst
    simp only [↓reduceIte, A5Idempotent_eq_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    ext a
    by_cases ha : idxToBits 5 a = s <;> simp [ha]
  · have hrhs : (if s = t then A5Idempotent s else 0) = 0 := by simp [hst]
    rw [hrhs, A5Idempotent_eq_diagonal s, A5Idempotent_eq_diagonal t, Matrix.diagonal_mul_diagonal]
    ext a b
    by_cases hab : a = b
    · subst hab
      by_cases has : idxToBits 5 a = s
      · simp [has, hst]
      · simp [has]
    · simp [hab]

theorem A5Idempotent_ne_zero (s : Fin 5 → Bool) : A5Idempotent s ≠ 0 := by
  intro h
  have hdiag := congrArg (fun M : MatStage 5 => M ((idxToBits 5).symm s) ((idxToBits 5).symm s)) h
  rw [A5Idempotent_eq_diagonal, Matrix.diagonal_apply_eq, (idxToBits 5).apply_symm_apply,
    Matrix.zero_apply] at hdiag
  simp at hdiag

theorem A5Idempotent_sum_one : ∑ s : Fin 5 → Bool, A5Idempotent s = 1 := by
  ext a b
  simp only [Matrix.sum_apply, A5Idempotent_eq_diagonal]
  by_cases hab : a = b
  · subst hab
    rw [Matrix.one_apply_eq, Finset.sum_eq_single (idxToBits 5 a)]
    · simp
    · intro s _ hs
      simp [Ne.symm hs]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · rw [Matrix.one_apply_ne hab]
    exact Finset.sum_eq_zero fun s _ => Matrix.diagonal_apply_ne _ hab

theorem H32_eq_sum_A5Idempotent (k : Fin 5) :
    H32 k = ∑ s : Fin 5 → Bool, (if s k then (1 / 2 : ℝ) else (-1 / 2 : ℝ)) • A5Idempotent s := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, A5Idempotent_eq_diagonal,
    H32_eq_diagonal]
  by_cases hab : a = b
  · subst hab
    rw [Matrix.diagonal_apply_eq, Finset.sum_eq_single (idxToBits 5 a)]
    · simp
    · intro s _ hs
      simp [Ne.symm hs]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · rw [Matrix.diagonal_apply_ne _ hab]
    symm
    exact Finset.sum_eq_zero fun s _ => by simp [Matrix.diagonal_apply_ne _ hab]

theorem A5Idempotent_linearIndependent :
    LinearIndependent ℝ (fun s : Fin 5 → Bool => (⟨A5Idempotent s, A5Idempotent_mem s⟩ : A5Subalgebra)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc s
  have hval := congrArg (fun x : A5Subalgebra => (x : MatStage 5) ((idxToBits 5).symm s) ((idxToBits 5).symm s)) hc
  simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, ZeroMemClass.coe_zero, Matrix.zero_apply,
    A5Idempotent_eq_diagonal, Matrix.diagonal_apply_eq, (idxToBits 5).apply_symm_apply] at hval
  rw [Finset.sum_eq_single s] at hval
  · simpa using hval
  · intro t _ ht
    simp [Ne.symm ht]
  · intro hmem
    exact absurd (Finset.mem_univ s) hmem

theorem A5Subalgebra_eq_span_idempotents :
    A5Subalgebra.toSubmodule = Submodule.span ℝ (Set.range A5Idempotent) := by
  apply le_antisymm
  · intro M hM
    rw [A5Subalgebra] at hM
    induction hM using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ⟨k, rfl⟩
      rw [H32_eq_sum_A5Idempotent k]
      exact Submodule.sum_mem _ fun s _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
    | algebraMap r =>
      rw [Algebra.algebraMap_eq_smul_one, ← A5Idempotent_sum_one, Finset.smul_sum]
      exact Submodule.sum_mem _ fun s _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy =>
      refine Submodule.span_induction (p := fun u _ => u * y ∈ Submodule.span ℝ (Set.range A5Idempotent))
        ?_ ?_ ?_ ?_ hx
      · rintro u ⟨s, rfl⟩
        refine Submodule.span_induction (p := fun v _ => A5Idempotent s * v ∈ Submodule.span ℝ (Set.range A5Idempotent))
          ?_ ?_ ?_ ?_ hy
        · rintro v ⟨t, rfl⟩
          rw [A5Idempotent_mul]
          split_ifs
          · exact Submodule.subset_span ⟨s, rfl⟩
          · exact zero_mem _
        · rw [mul_zero]; exact zero_mem _
        · intro u₁ u₂ _ _ hu₁ hu₂; rw [mul_add]; exact add_mem hu₁ hu₂
        · intro r u₁ _ hu₁; rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hu₁
      · rw [zero_mul]; exact zero_mem _
      · intro u₁ u₂ _ _ hu₁ hu₂; rw [add_mul]; exact add_mem hu₁ hu₂
      · intro r u₁ _ hu₁; rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hu₁
  · rw [Submodule.span_le]
    rintro M ⟨s, rfl⟩
    exact A5Idempotent_mem s

theorem A5Subalgebra_mem_iff_diagonal (M : MatStage 5) :
    M ∈ A5Subalgebra ↔ ∃ d : Idx 5 → ℝ, M = Matrix.diagonal d := by
  constructor
  · intro hM
    have hspan : M ∈ Submodule.span ℝ (Set.range A5Idempotent) := by
      rw [← A5Subalgebra_eq_span_idempotents]
      exact hM
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hspan
    · rintro N ⟨s, rfl⟩
      exact ⟨_, A5Idempotent_eq_diagonal s⟩
    · exact ⟨0, Matrix.diagonal_zero.symm⟩
    · rintro N₁ N₂ _ _ ⟨d₁, rfl⟩ ⟨d₂, rfl⟩
      refine ⟨d₁ + d₂, ?_⟩
      ext a b
      by_cases hab : a = b <;> simp [hab]
    · rintro r N _ ⟨d, rfl⟩
      refine ⟨r • d, ?_⟩
      ext a b
      by_cases hab : a = b <;> simp [hab]
  · rintro ⟨d, rfl⟩
    have hdiag : Matrix.diagonal d = ∑ s : Fin 5 → Bool, d ((idxToBits 5).symm s) • A5Idempotent s := by
      ext a b
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, A5Idempotent_eq_diagonal]
      by_cases hab : a = b
      · subst hab
        rw [Matrix.diagonal_apply_eq, Finset.sum_eq_single (idxToBits 5 a)]
        · simp [(idxToBits 5).symm_apply_apply]
        · intro s _ hs
          simp [Ne.symm hs]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      · rw [Matrix.diagonal_apply_ne _ hab]
        symm
        exact Finset.sum_eq_zero fun s _ => by simp [Matrix.diagonal_apply_ne _ hab]
    rw [hdiag]
    exact Subalgebra.sum_mem A5Subalgebra fun s _ =>
      Subalgebra.smul_mem A5Subalgebra (A5Idempotent_mem s) _

theorem A5Subalgebra_comm (x y : A5Subalgebra) : x * y = y * x := by
  obtain ⟨dx, hdx⟩ := (A5Subalgebra_mem_iff_diagonal x.1).mp x.2
  obtain ⟨dy, hdy⟩ := (A5Subalgebra_mem_iff_diagonal y.1).mp y.2
  apply Subtype.ext
  change x.1 * y.1 = y.1 * x.1
  rw [hdx, hdy, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  ext a
  exact mul_comm _ _

theorem A5Subalgebra_maximal_commutative (M : MatStage 5)
    (hcomm : ∀ X ∈ A5Subalgebra, M * X = X * M) : M ∈ A5Subalgebra := by
  have hoff : ∀ a b : Idx 5, b ≠ a → M b a = 0 := by
    intro a b hba
    let X : MatStage 5 := A5Idempotent (idxToBits 5 a)
    have hMX := hcomm X (A5Idempotent_mem (idxToBits 5 a))
    have hent := congrArg (fun N : MatStage 5 => N b a) hMX
    have hL : (M * X) b a = M b a := by
      change (M * A5Idempotent (idxToBits 5 a)) b a = M b a
      rw [A5Idempotent_eq_diagonal, Matrix.mul_diagonal]
      simp
    have hR : (X * M) b a = 0 := by
      change (A5Idempotent (idxToBits 5 a) * M) b a = 0
      rw [A5Idempotent_eq_diagonal, Matrix.diagonal_mul]
      have hneq : idxToBits 5 b ≠ idxToBits 5 a := fun h => hba ((idxToBits 5).injective h)
      simp [hneq]
    rw [hL, hR] at hent
    exact hent
  refine (A5Subalgebra_mem_iff_diagonal M).mpr ⟨fun a => M a a, ?_⟩
  ext b a
  by_cases hba : b = a
  · subst hba; simp
  · rw [Matrix.diagonal_apply_ne _ hba, hoff a b hba]

/-- Explicit 32-element idempotent basis of `A5Subalgebra`. -/
def A5Basis : Module.Basis (Fin 5 → Bool) ℝ A5Subalgebra :=
  Module.Basis.mk A5Idempotent_linearIndependent (by
    intro ⟨M, hM⟩ _
    have hspan : M ∈ Submodule.span ℝ (Set.range A5Idempotent) := by
      rw [← A5Subalgebra_eq_span_idempotents]
      exact hM
    refine Submodule.span_induction (p := fun N hN =>
        (⟨N, by rw [← A5Subalgebra_eq_span_idempotents] at hN; exact hN⟩ : A5Subalgebra) ∈
          Submodule.span ℝ (Set.range fun s : Fin 5 → Bool =>
            (⟨A5Idempotent s, A5Idempotent_mem s⟩ : A5Subalgebra))) ?_ ?_ ?_ ?_ hspan
    · rintro N ⟨s, rfl⟩
      exact Submodule.subset_span ⟨s, rfl⟩
    · exact zero_mem _
    · intro N₁ N₂ _ _ h₁ h₂
      exact add_mem h₁ h₂
    · intro r N _ hN
      exact Submodule.smul_mem _ r hN)

theorem finrank_A5Subalgebra : Module.finrank ℝ A5Subalgebra = 32 := by
  rw [Module.finrank_eq_card_basis A5Basis, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  norm_num

private def e32 : (Fin 5 → Bool) ≃ Fin 32 :=
  Fintype.equivFinOfCardEq (by simp)

private def idx32ToIdx5 : Fin 32 ≃ Idx 5 :=
  e32.symm.trans (idxToBits 5).symm

private def A5ToFun : A5Subalgebra →ₐ[ℝ] (Fin 32 → ℝ) where
  toFun x i := x.1 (idx32ToIdx5 i) (idx32ToIdx5 i)
  map_one' := by
    ext i
    simp
  map_mul' x y := by
    ext i
    obtain ⟨dx, hdx⟩ := (A5Subalgebra_mem_iff_diagonal x.1).mp x.2
    obtain ⟨dy, hdy⟩ := (A5Subalgebra_mem_iff_diagonal y.1).mp y.2
    change (x.1 * y.1) (idx32ToIdx5 i) (idx32ToIdx5 i) =
      x.1 (idx32ToIdx5 i) (idx32ToIdx5 i) * y.1 (idx32ToIdx5 i) (idx32ToIdx5 i)
    rw [hdx, hdy, Matrix.diagonal_mul_diagonal]
    simp
  map_zero' := by
    ext i
    simp
  map_add' x y := by
    ext i
    simp
  commutes' r := by
    ext i
    simp [Algebra.algebraMap_eq_smul_one]

private def A5InvFun : (Fin 32 → ℝ) →ₐ[ℝ] A5Subalgebra where
  toFun v :=
    ⟨Matrix.diagonal (fun a => v (idx32ToIdx5.symm a)),
      (A5Subalgebra_mem_iff_diagonal _).mpr ⟨_, rfl⟩⟩
  map_one' := by
    apply Subtype.ext
    change Matrix.diagonal (fun _ : Idx 5 => (1 : ℝ)) = 1
    exact Matrix.diagonal_one
  map_mul' u v := by
    apply Subtype.ext
    change Matrix.diagonal (fun a => (u * v) (idx32ToIdx5.symm a)) =
      Matrix.diagonal (fun a => u (idx32ToIdx5.symm a)) *
        Matrix.diagonal (fun a => v (idx32ToIdx5.symm a))
    rw [Matrix.diagonal_mul_diagonal]
    rfl
  map_zero' := by
    apply Subtype.ext
    change Matrix.diagonal (fun _ : Idx 5 => (0 : ℝ)) = 0
    exact Matrix.diagonal_zero
  map_add' u v := by
    apply Subtype.ext
    change Matrix.diagonal (fun a => (u + v) (idx32ToIdx5.symm a)) =
      Matrix.diagonal (fun a => u (idx32ToIdx5.symm a)) +
        Matrix.diagonal (fun a => v (idx32ToIdx5.symm a))
    rw [Matrix.diagonal_add]
    rfl
  commutes' r := by
    apply Subtype.ext
    change Matrix.diagonal (fun _ : Idx 5 => r) = algebraMap ℝ (MatStage 5) r
    rw [Algebra.algebraMap_eq_smul_one]
    ext a b
    by_cases hab : a = b <;> simp [hab]

/-- Explicit algebra isomorphism `𝒜_5 ≃ₐ[ℝ] (Fin 32 → ℝ)`. -/
def A5AlgEquiv : A5Subalgebra ≃ₐ[ℝ] (Fin 32 → ℝ) :=
  AlgEquiv.ofAlgHom A5ToFun A5InvFun
    (by
      ext v i
      simp [A5ToFun, A5InvFun])
    (by
      ext x a b
      obtain ⟨dx, hdx⟩ := (A5Subalgebra_mem_iff_diagonal x.1).mp x.2
      change (Matrix.diagonal (fun c => x.1 (idx32ToIdx5 (idx32ToIdx5.symm c))
        (idx32ToIdx5 (idx32ToIdx5.symm c)))) a b = x.1 a b
      rw [hdx]
      by_cases hab : a = b
      · subst hab; simp
      · simp [Matrix.diagonal_apply_ne _ hab])

theorem A5Cl55Subalgebra_map_eq :
    Subalgebra.map cl55PlusToMat32.toAlgHom A5Cl55Subalgebra = A5Subalgebra := by
  rw [A5Cl55Subalgebra, AlgHom.map_adjoin, ← Set.range_comp]
  have hrange : Set.range (cl55PlusToMat32.toAlgHom ∘ h32Cl55) = Set.range H32 := by
    ext M
    simp [cl55PlusToMat32_h32Cl55]
  rw [hrange]
  rfl

private def A5Cl55ToA5 : A5Cl55Subalgebra →ₐ[ℝ] A5Subalgebra where
  toFun x := ⟨cl55PlusToMat32 x.1, by
    rw [← A5Cl55Subalgebra_map_eq]
    exact ⟨x.1, x.2, rfl⟩⟩
  map_one' := by apply Subtype.ext; simp
  map_mul' x y := by apply Subtype.ext; simp
  map_zero' := by apply Subtype.ext; simp
  map_add' x y := by apply Subtype.ext; simp
  commutes' r := by apply Subtype.ext; simp

private def A5ToA5Cl55 : A5Subalgebra →ₐ[ℝ] A5Cl55Subalgebra where
  toFun x := ⟨cl55PlusToMat32.symm x.1, by
    have hx : x.1 ∈ Subalgebra.map cl55PlusToMat32.toAlgHom A5Cl55Subalgebra := by
      rw [A5Cl55Subalgebra_map_eq]
      exact x.2
    rcases hx with ⟨y, hy, hyx⟩
    have hEq : cl55PlusToMat32.symm x.1 = y := by
      rw [← hyx]
      exact cl55PlusToMat32.symm_apply_apply y
    rw [hEq]
    exact hy⟩
  map_one' := by apply Subtype.ext; simp
  map_mul' x y := by apply Subtype.ext; simp
  map_zero' := by apply Subtype.ext; simp
  map_add' x y := by apply Subtype.ext; simp
  commutes' r := by apply Subtype.ext; simp

/-- Algebra equivalence `A5Cl55Subalgebra ≃ₐ[ℝ] A5Subalgebra` inside `Cl55`. -/
def A5Cl55EquivA5 : A5Cl55Subalgebra ≃ₐ[ℝ] A5Subalgebra :=
  AlgEquiv.ofAlgHom A5Cl55ToA5 A5ToA5Cl55
    (by ext x a b; simp [A5Cl55ToA5, A5ToA5Cl55])
    (by
      apply AlgHom.ext
      intro x
      apply Subtype.ext
      simp [A5Cl55ToA5, A5ToA5Cl55])

/-- Explicit algebra isomorphism `A5Cl55Subalgebra ≃ₐ[ℝ] (Fin 32 → ℝ)`. -/
def A5Cl55AlgEquiv : A5Cl55Subalgebra ≃ₐ[ℝ] (Fin 32 → ℝ) :=
  A5Cl55EquivA5.trans A5AlgEquiv

theorem finrank_A5Cl55Subalgebra : Module.finrank ℝ A5Cl55Subalgebra = 32 := by
  rw [A5Cl55EquivA5.toLinearEquiv.finrank_eq, finrank_A5Subalgebra]

theorem A5Cl55Subalgebra_maximal_commutative (x : Cl55)
    (hcomm : ∀ y ∈ A5Cl55Subalgebra, x * y = y * x) : x ∈ A5Cl55Subalgebra := by
  have hmat : cl55PlusToMat32 x ∈ A5Subalgebra := by
    apply A5Subalgebra_maximal_commutative
    intro X hX
    rw [← A5Cl55Subalgebra_map_eq] at hX
    rcases hX with ⟨y, hy, rfl⟩
    change cl55PlusToMat32 x * cl55PlusToMat32 y = cl55PlusToMat32 y * cl55PlusToMat32 x
    rw [← map_mul, ← map_mul, hcomm y hy]
  rw [← A5Cl55Subalgebra_map_eq] at hmat
  rcases hmat with ⟨y, hy, hyx⟩
  have hxy : x = y := cl55PlusToMat32.injective hyx.symm
  rw [hxy]
  exact hy

end InfoGeometry.Clifford.Cl55SpinorCartanAlgebra

end noncomputable section
