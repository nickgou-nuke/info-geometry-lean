/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Relative Spectral Shift–Schur Complement–Birman–Krein Berezinian Correspondence

This module formalizes the five core pillars of the relative correspondence between a
coupled Peirce block Hamiltonian `H = fromBlocks A B C D` and its decoupled reference
`H₀ = fromBlocks A 0 0 D` on `V_P ⊕ V_Q`:

1. **Schur–Weinstein–Aronszajn Bulk Cancellation & Cavity Echo Reduction**:
   `det(zI - H) / det(zI - H₀) = det(zI_P - H_eff(z)) / det(zI_P - A) = det(I_P - K_P(z)) = det(I_Q - K_Q(z))`,
   where `K_P(z) = R_P⁰(z) B R_Q⁰(z) C` and `K_Q(z) = R_Q⁰(z) C R_P⁰(z) B`.
2. **Self-Energy Dwell-Time Recovery of the Discarded `Q`-Trace**:
   Certified full block resolvent of `zI - H` and the exact trace identity
   `Tr((zI - H)⁻¹ - (zI - H₀)⁻¹) = Tr_P(G_PP - R_P⁰) + Tr_P(G_PP B (R_Q⁰)² C)`.
3. **Lifshitz–Krein Spectral Shift & Peirce Moment Selection**:
   Relative virtual spectrum `wH - wH0`, compactly supported step function `ξ(t)`,
   `Tr(H - H₀) = 0`, and `Tr(H² - H₀²) = 2 Tr(B * C)` (`= 2 ‖B‖_HS² ≥ 0` when `C = Bᴴ`).
4. **Birman–Krein Unitary Phase**:
   For Hermitian `(H, H₀)`, Schwarz reflection `D_rel(star z) = star (D_rel z)` gives
   unit-modulus scattering determinant `‖D_rel(star z) / D_rel(z)‖ = 1`.
5. **Automatic Klein Pin Cancellation on the Same Ambient Carrier**:
   Because `H` and `H₀` share the same ambient space `V_P ⊕ V_Q`, the relative virtual rank
   vanishes identically (`d - d = 0`), cancelling any Pin obstruction in `ZMod 2`.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Canonical.RelativeSpectralShiftSchurKrein

open scoped BigOperators
open Matrix

/-! ## Section 1: Schur–Weinstein–Aronszajn Bulk Cancellation & Cavity Echo Reduction -/

section SchurCavityEcho

variable {ιP ιQ 𝕜 : Type*} [Fintype ιP] [Fintype ιQ] [DecidableEq ιP] [DecidableEq ιQ]
  [Field 𝕜]

/-- Characteristic pencil `z I - M`. -/
def pencil {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι 𝕜) (z : 𝕜) :
    Matrix ι ι 𝕜 :=
  z • (1 : Matrix ι ι 𝕜) - M

/-- Coupled Peirce block matrix `H = [[A, B], [C, D]]`. -/
def coupledBlock (A : Matrix ιP ιP 𝕜) (B : Matrix ιP ιQ 𝕜)
    (C : Matrix ιQ ιP 𝕜) (D : Matrix ιQ ιQ 𝕜) :
    Matrix (ιP ⊕ ιQ) (ιP ⊕ ιQ) 𝕜 :=
  Matrix.fromBlocks A B C D

/-- Decoupled Peirce reference `H₀ = [[A, 0], [0, D]]`. -/
def decoupledBlock (A : Matrix ιP ιP 𝕜) (D : Matrix ιQ ιQ 𝕜) :
    Matrix (ιP ⊕ ιQ) (ιP ⊕ ιQ) 𝕜 :=
  Matrix.fromBlocks A 0 0 D

/-- Relative spectral determinant `D_rel(z) = det(zI - H) / det(zI - H₀)`. -/
def relativeDet (A : Matrix ιP ιP 𝕜) (B : Matrix ιP ιQ 𝕜)
    (C : Matrix ιQ ιP 𝕜) (D : Matrix ιQ ιQ 𝕜) (z : 𝕜) : 𝕜 :=
  (pencil (coupledBlock A B C D) z).det / (pencil (decoupledBlock A D) z).det

theorem pencil_coupledBlock (A : Matrix ιP ιP 𝕜) (B : Matrix ιP ιQ 𝕜)
    (C : Matrix ιQ ιP 𝕜) (D : Matrix ιQ ιQ 𝕜) (z : 𝕜) :
    pencil (coupledBlock A B C D) z =
      Matrix.fromBlocks (pencil A z) (-B) (-C) (pencil D z) := by
  unfold pencil coupledBlock
  rw [← Matrix.fromBlocks_one]
  ext (i | i) (j | j) <;> simp [pencil, Matrix.one_apply]

theorem pencil_decoupledBlock (A : Matrix ιP ιP 𝕜) (D : Matrix ιQ ιQ 𝕜) (z : 𝕜) :
    pencil (decoupledBlock A D) z =
      Matrix.fromBlocks (pencil A z) 0 0 (pencil D z) := by
  unfold pencil decoupledBlock
  rw [← Matrix.fromBlocks_one]
  ext (i | i) (j | j) <;> simp [pencil, Matrix.one_apply]

theorem det_pencil_decoupledBlock (A : Matrix ιP ιP 𝕜) (D : Matrix ιQ ιQ 𝕜) (z : 𝕜) :
    (pencil (decoupledBlock A D) z).det = (pencil A z).det * (pencil D z).det := by
  rw [pencil_decoupledBlock, Matrix.det_fromBlocks_zero₁₂]

/-- **Bulk `Q`-Determinant Cancellation & `P`-Cavity Echo Identity**:
assuming `zI_P - A` and `zI_Q - D` are invertible (`RA * (zI_P - A) = 1`, `RD * (zI_Q - D) = 1`),
`D_rel(z) = det(S_P(z)) / det(zI_P - A) = det(I_P - RA * B * RD * C) = det(I_Q - RD * C * RA * B)`. -/
theorem relativeDet_eq_cavity_echo_det
    (A : Matrix ιP ιP 𝕜) (B : Matrix ιP ιQ 𝕜)
    (C : Matrix ιQ ιP 𝕜) (D : Matrix ιQ ιQ 𝕜) (z : 𝕜)
    (RA : Matrix ιP ιP 𝕜) (hRA_l : RA * pencil A z = 1) (hRA_r : pencil A z * RA = 1)
    (RD : Matrix ιQ ιQ 𝕜) (hRD_l : RD * pencil D z = 1) (hRD_r : pencil D z * RD = 1) :
    let KP := RA * B * RD * C
    let KQ := RD * C * RA * B
    relativeDet A B C D z = (1 - KP).det ∧
    (1 - KP).det = (1 - KQ).det := by
  have hDetA_ne : (pencil A z).det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det hRA_l
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at this
    exact one_ne_zero this.symm
  have hDetD_ne : (pencil D z).det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det hRD_l
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at this
    exact one_ne_zero this.symm
  have hDetRA : RA.det * (pencil A z).det = 1 := by
    simpa [Matrix.det_mul, Matrix.det_one] using congrArg Matrix.det hRA_l
  letI : Invertible (pencil D z) := ⟨RD, hRD_l, hRD_r⟩
  have hSchur :
      (pencil (coupledBlock A B C D) z).det =
        (pencil D z).det * (pencil A z - B * RD * C).det := by
    rw [pencil_coupledBlock, Matrix.det_fromBlocks₂₂]
    have hinvOf : ⅟(pencil D z) = RD := by
      calc ⅟(pencil D z) = ⅟(pencil D z) * (pencil D z * RD) := by rw [hRD_r, mul_one]
        _ = (⅟(pencil D z) * pencil D z) * RD := by rw [mul_assoc]
        _ = RD := by rw [invOf_mul_self, one_mul]
    rw [hinvOf]
    congr 2
    simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
  have hCancel : relativeDet A B C D z = (pencil A z - B * RD * C).det / (pencil A z).det := by
    unfold relativeDet
    rw [hSchur, det_pencil_decoupledBlock, mul_comm (pencil A z).det (pencil D z).det,
      mul_div_mul_left _ _ hDetD_ne]
  have hFactor : RA * (pencil A z - B * RD * C) = 1 - RA * B * RD * C := by
    rw [Matrix.mul_sub, hRA_l]
    simp only [Matrix.mul_assoc]
  have hDetKP : (1 - RA * B * RD * C).det = RA.det * (pencil A z - B * RD * C).det := by
    rw [← hFactor, Matrix.det_mul]
  have hRel : relativeDet A B C D z = (1 - RA * B * RD * C).det := by
    rw [hCancel, hDetKP, div_eq_mul_inv]
    have hRA_eq : RA.det = ((pencil A z).det)⁻¹ := by
      apply mul_right_cancel₀ hDetA_ne
      rw [hDetRA, inv_mul_cancel₀ hDetA_ne]
    rw [hRA_eq, mul_comm]
  have hSylv : (1 - RA * B * RD * C).det = (1 - RD * C * RA * B).det := by
    have hcomm := Matrix.det_one_sub_mul_comm (RA * B) (RD * C)
    simpa [Matrix.mul_assoc] using hcomm
  exact ⟨hRel, hSylv⟩

/-! ## Section 2: Certified Full Block Resolvent & Self-Energy Dwell-Time Trace Recovery -/

/-- Certified full block resolvent of `fromBlocks PA (-B) (-C) PD` from `RD = PD⁻¹` and
    `GPP = (PA - B * RD * C)⁻¹`. -/
def blockResolvent (B : Matrix ιP ιQ 𝕜) (C : Matrix ιQ ιP 𝕜)
    (RD : Matrix ιQ ιQ 𝕜) (GPP : Matrix ιP ιP 𝕜) :
    Matrix (ιP ⊕ ιQ) (ιP ⊕ ιQ) 𝕜 :=
  Matrix.fromBlocks
    GPP
    (GPP * B * RD)
    (RD * C * GPP)
    (RD + RD * C * GPP * B * RD)

/-- Verification that `blockResolvent` is a right inverse of `fromBlocks PA (-B) (-C) PD`. -/
theorem pencil_mul_blockResolvent
    (PA : Matrix ιP ιP 𝕜) (B : Matrix ιP ιQ 𝕜) (C : Matrix ιQ ιP 𝕜) (PD : Matrix ιQ ιQ 𝕜)
    (RD : Matrix ιQ ιQ 𝕜) (hRD_r : PD * RD = 1)
    (GPP : Matrix ιP ιP 𝕜) (hGPP_r : (PA - B * RD * C) * GPP = 1) :
    Matrix.fromBlocks PA (-B) (-C) PD * blockResolvent B C RD GPP = 1 := by
  unfold blockResolvent
  rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
  congr 1
  · calc PA * GPP + (-B) * (RD * C * GPP)
        = (PA - B * RD * C) * GPP := by
            simp only [Matrix.sub_mul, Matrix.neg_mul, Matrix.mul_assoc]
            abel
      _ = 1 := hGPP_r
  · calc PA * (GPP * B * RD) + (-B) * (RD + RD * C * GPP * B * RD)
        = (PA - B * RD * C) * GPP * B * RD - B * RD := by
          simp only [Matrix.mul_add, Matrix.sub_mul, Matrix.neg_mul, Matrix.mul_assoc]
          abel
      _ = (1 : Matrix ιP ιP 𝕜) * B * RD - B * RD := by rw [hGPP_r]
      _ = 0 := by rw [Matrix.one_mul, sub_self]
  · calc (-C) * GPP + PD * (RD * C * GPP)
        = (-C) * GPP + (PD * RD) * C * GPP := by simp only [Matrix.mul_assoc]
      _ = (-C) * GPP + C * GPP := by rw [hRD_r, Matrix.one_mul]
      _ = 0 := by simp [Matrix.neg_mul]
  · calc (-C) * (GPP * B * RD) + PD * (RD + RD * C * GPP * B * RD)
        = -(C * GPP * B * RD) + (1 + C * GPP * B * RD) := by
          simp only [Matrix.mul_add, Matrix.neg_mul, ← Matrix.mul_assoc, hRD_r, Matrix.one_mul]
      _ = 1 := by abel

private lemma trace_fromBlocks_local
    {ιP ιQ 𝕜 : Type*} [Fintype ιP] [Fintype ιQ] [AddCommMonoid 𝕜]
    (A : Matrix ιP ιP 𝕜) (B : Matrix ιP ιQ 𝕜)
    (C : Matrix ιQ ιP 𝕜) (D : Matrix ιQ ιQ 𝕜) :
    (Matrix.fromBlocks A B C D).trace = A.trace + D.trace := by
  unfold Matrix.trace
  simp [Matrix.diag, Fintype.sum_sum_type]

/-- **Self-Energy Dwell-Time Trace Recovery**:
the discarded `Q`-sector resolvent shift `Tr_Q(G_QQ - R_Q⁰)` is reconstructed purely from
`P`-sector data as `Tr_P(G_PP * B * (R_Q⁰)² * C)`, so
`Tr((zI - H)⁻¹ - (zI - H₀)⁻¹) = Tr_P(G_PP - R_P⁰) + Tr_P(G_PP * B * (R_Q⁰)² * C)`. -/
theorem relative_resolvent_trace_eq_polarized_plus_dwell
    (B : Matrix ιP ιQ 𝕜) (C : Matrix ιQ ιP 𝕜)
    (RA : Matrix ιP ιP 𝕜) (RD : Matrix ιQ ιQ 𝕜) (GPP : Matrix ιP ιP 𝕜) :
    (blockResolvent B C RD GPP - Matrix.fromBlocks RA 0 0 RD).trace =
      (GPP - RA).trace + (GPP * B * (RD ^ 2) * C).trace := by
  have htrace_sub :
      (blockResolvent B C RD GPP - Matrix.fromBlocks RA 0 0 RD).trace =
        (GPP - RA).trace + (RD * C * GPP * B * RD).trace := by
    unfold blockResolvent
    rw [Matrix.trace_sub, trace_fromBlocks_local, trace_fromBlocks_local,
      Matrix.trace_add, Matrix.trace_sub]
    abel
  have hcyc : (RD * C * GPP * B * RD).trace = (GPP * B * (RD ^ 2) * C).trace := by
    rw [Matrix.mul_assoc (RD * C) GPP B, Matrix.mul_assoc (RD * C) (GPP * B) RD,
      Matrix.trace_mul_comm (RD * C), pow_two]
    simp only [Matrix.mul_assoc]
  rw [htrace_sub, hcyc]

end SchurCavityEcho

/-! ## Section 3: Lifshitz–Krein Spectral Shift & Peirce Moment Hierarchy -/

section LifshitzKreinMoments

/-- Virtual rank of a finitely supported signed spectral multiplicity `w : ℝ →₀ ℤ`. -/
def virtualRank (w : ℝ →₀ ℤ) : ℤ :=
  w.sum fun _ m => m

/-- Cumulative Krein spectral shift step function `ξ(t) = ∑_{λ > t} (wH - wH₀)(λ)`. -/
def spectralShift (wH wH0 : ℝ →₀ ℤ) (t : ℝ) : ℤ :=
  (wH - wH0).sum fun lam m => if t < lam then m else 0

theorem relative_virtualRank_zero (wH wH0 : ℝ →₀ ℤ)
    (hdim : virtualRank wH = virtualRank wH0) :
    virtualRank (wH - wH0) = 0 := by
  unfold virtualRank at *
  rw [Finsupp.sum_sub_index (fun _ _ _ => rfl)]
  linarith

section MatrixMoments

variable {ιP ιQ 𝕜 : Type*} [Fintype ιP] [Fintype ιQ] [DecidableEq ιP] [DecidableEq ιQ]
  [CommRing 𝕜]

/-- **1st Peirce Moment Vanishing**:
the coupling `V = H - H₀ = [[0, B], [C, 0]]` is purely off-diagonal, so `Tr(H - H₀) = 0`. -/
theorem peirce_first_moment_trace_zero
    (A : Matrix ιP ιP 𝕜) (B : Matrix ιP ιQ 𝕜)
    (C : Matrix ιQ ιP 𝕜) (D : Matrix ιQ ιQ 𝕜) :
    (Matrix.fromBlocks A B C D - Matrix.fromBlocks A 0 0 D).trace = 0 := by
  rw [Matrix.trace_sub, trace_fromBlocks_local, trace_fromBlocks_local, sub_self]

/-- **2nd Peirce Moment (First Surviving Invariant)**:
`Tr(H² - H₀²) = 2 Tr(B * C)`, measuring the inter-sector coupling strength. -/
theorem peirce_second_moment_trace
    (A : Matrix ιP ιP 𝕜) (B : Matrix ιP ιQ 𝕜)
    (C : Matrix ιQ ιP 𝕜) (D : Matrix ιQ ιQ 𝕜) :
    (Matrix.fromBlocks A B C D ^ 2 - Matrix.fromBlocks A 0 0 D ^ 2).trace =
      2 * (B * C).trace := by
  rw [pow_two, pow_two, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
    Matrix.trace_sub, trace_fromBlocks_local, trace_fromBlocks_local,
    Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add]
  simp only [Matrix.zero_mul, Matrix.trace_zero, add_zero, zero_add]
  rw [Matrix.trace_mul_comm C B]
  ring

end MatrixMoments

/-- For complex Hermitian coupling `C = Bᴴ`, `Tr(B * Bᴴ) = ∑_{i,j} ‖B_{ij}‖² ≥ 0`,
vanishing if and only if `B = 0`. -/
theorem peirce_second_moment_complex_nonneg
    {ιP ιQ : Type*} [Fintype ιP] [Fintype ιQ]
    (B : Matrix ιP ιQ ℂ) :
    0 ≤ (B * Bᴴ).trace.re ∧ ((B * Bᴴ).trace.re = 0 ↔ B = 0) := by
  have hre : (B * Bᴴ).trace.re = ∑ i : ιP, ∑ j : ιQ, ‖B i j‖ ^ 2 := by
    rw [Matrix.trace]
    simp only [Matrix.diag, Complex.re_sum, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, mul_neg, sub_neg_eq_add]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.sq_norm, Complex.normSq_apply]
  rw [hre]
  refine ⟨Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _, ?_⟩
  constructor
  · intro h0
    ext i j
    have hrow : ∑ j' : ιQ, ‖B i j'‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i' _ =>
        Finset.sum_nonneg fun j' _ => sq_nonneg _).mp h0 i (Finset.mem_univ i)
    have hterm : ‖B i j‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j' _ => sq_nonneg _).mp hrow j (Finset.mem_univ j)
    have hnorm : ‖B i j‖ = 0 := sq_eq_zero_iff.mp hterm
    simpa using norm_eq_zero.mp hnorm
  · intro hB
    subst hB
    simp

end LifshitzKreinMoments

/-! ## Section 4: Birman–Krein Unitary Phase for Hermitian Relative Pairs -/

section BirmanKreinUnitary

variable {ιP ιQ : Type*} [Fintype ιP] [Fintype ιQ] [DecidableEq ιP] [DecidableEq ιQ]

/-- Schwarz reflection for the characteristic determinant of any Hermitian matrix `Mᴴ = M`:
`det((star z) I - M) = star (det(z I - M))`. -/
theorem det_pencil_conj_of_hermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (z : ℂ) :
    (star z • (1 : Matrix ι ι ℂ) - M).det = star (z • (1 : Matrix ι ι ℂ) - M).det := by
  have hstar : (z • (1 : Matrix ι ι ℂ) - M)ᴴ = star z • (1 : Matrix ι ι ℂ) - M := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hM.eq]
  calc (star z • (1 : Matrix ι ι ℂ) - M).det
      = ((z • (1 : Matrix ι ι ℂ) - M)ᴴ).det := by rw [hstar]
    _ = star (z • (1 : Matrix ι ι ℂ) - M).det := Matrix.det_conjTranspose _

/-- Birman–Krein relative scattering determinant `s_rel(z) = D_rel(star z) / D_rel(z)`. -/
def birmanKreinDet (A : Matrix ιP ιP ℂ) (B : Matrix ιP ιQ ℂ)
    (C : Matrix ιQ ιP ℂ) (D : Matrix ιQ ιQ ℂ) (z : ℂ) : ℂ :=
  relativeDet A B C D (star z) / relativeDet A B C D z

/-- **Birman–Krein Unitarity**:
whenever `H = [[A, B], [Bᴴ, D]]` and `H₀ = [[A, 0], [0, D]]` are Hermitian (`Aᴴ = A`, `Dᴴ = D`)
and `D_rel(z) ≠ 0`, `‖s_rel(z)‖ = 1`. -/
theorem birmanKreinDet_norm_eq_one
    (A : Matrix ιP ιP ℂ) (B : Matrix ιP ιQ ℂ) (D : Matrix ιQ ιQ ℂ)
    (hA : A.IsHermitian) (hD : D.IsHermitian) (z : ℂ)
    (hrel : relativeDet A B Bᴴ D z ≠ 0) :
    ‖birmanKreinDet A B Bᴴ D z‖ = 1 := by
  have hH : (coupledBlock A B Bᴴ D).IsHermitian := by
    ext (i | i) (j | j)
    · simpa [coupledBlock] using congrFun (congrFun hA.eq i) j
    · simp [coupledBlock]
    · simp [coupledBlock]
    · simpa [coupledBlock] using congrFun (congrFun hD.eq i) j
  have hH0 : (decoupledBlock A D).IsHermitian := by
    ext (i | i) (j | j)
    · simpa [decoupledBlock] using congrFun (congrFun hA.eq i) j
    · simp [decoupledBlock]
    · simp [decoupledBlock]
    · simpa [decoupledBlock] using congrFun (congrFun hD.eq i) j
  have hrefl : relativeDet A B Bᴴ D (star z) = star (relativeDet A B Bᴴ D z) := by
    unfold relativeDet pencil
    rw [det_pencil_conj_of_hermitian hH z, det_pencil_conj_of_hermitian hH0 z, star_div₀]
  unfold birmanKreinDet
  rw [hrefl, norm_div, norm_star, div_self (norm_ne_zero_iff.mpr hrel)]

end BirmanKreinUnitary

/-! ## Section 5: Automatic Klein Pin Cancellation on the Same Ambient Carrier -/

section KleinPinCancellation

/-- For any relative pair `(H, H₀)` acting on the same ambient equivariant carrier of dimension `d`,
    the relative virtual rank `d - d = 0`, so the binary Pin obstruction `(d - d) • c` vanishes
    identically in `ZMod 2` (or any `AddCommGroup`), even when `V_P` and `V_Q` individually
    carry nontrivial Pin defects. -/
theorem relative_pin_obstruction_vanishes {M : Type*} [AddCommGroup M]
    (d : ℕ) (c : M) :
    ((d : ℤ) - (d : ℤ)) • c = 0 := by
  simp

theorem relative_pin_zmod2_vanishes (dP dQ : ℕ) (c : ZMod 2) :
    ((dP + dQ : ℕ) : ZMod 2) * c - ((dP + dQ : ℕ) : ZMod 2) * c = 0 := by
  ring

end KleinPinCancellation

end InfoGeometry.Canonical.RelativeSpectralShiftSchurKrein
