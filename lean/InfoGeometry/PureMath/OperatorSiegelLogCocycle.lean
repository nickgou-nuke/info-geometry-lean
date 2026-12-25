/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import InfoGeometry.Algebraic.OperatorModularForms
import InfoGeometry.OperatorAlgebra.OperatorSiegelHomogeneousSpace
import InfoGeometry.PureMath.ErlangenLogPotentialOrder01
import InfoGeometry.Analysis.ComplexMatrixLogDetCalculus

/-!
# Operator Siegel Upper Half-Space and Log-Potential Cocycle

Pure-mathematics formalization of the operator Siegel upper half-space
`OperatorSiegelDomain A`, the operator Cayley transform onto the operator
Cayley ball, the operator log-potential `-CFC.log (opIm Z)`, the finite-dimensional
trace-log and additive log-determinant cocycle on `Matrix (Fin n) (Fin n) ℂ`,
and the noncommutative bimodule modular transformation law:

1. **Unital `C*`-algebra `ℋ(A)` & Cayley ball**:
   - Reuses `InfoGeometry.Algebraic.OperatorModularForms` (`Sp2`, `opIm`,
     `im_mobius_eq`, `cayley_one_sub_star_mul_eq`, `bimodule_covariance_mul`)
     and `InfoGeometry.OperatorAlgebra.OperatorSiegelHomogeneousSpace`
     (`IsStrictPosIm`, `OperatorSiegelDomain`, `isStrictPosIm_mobius`).
   - Proves `siegel_im_mobius_congruence`, `siegel_pos_im_preserved`,
     `is_strict_pos_im_is_unit`, `is_strict_pos_im_add_i_is_unit`, `opCayley`,
     `op_cayley_ball_pos`, `op_cayley_s_inversion_flip`, and
     `siegelOpLogPotential Z := -CFC.log (opIm Z)`.
2. **Complex matrix `Matrix (Fin n) (Fin n) ℂ` cocycle**:
   - Reuses `ComplexMatrixLogDetCalculus.negLogDet` and `hasFDerivAt_negLogDet`.
   - Proves `trace_neg_cfc_log_eq_neg_log_det`, `siegel_log_det_cocycle`,
     its branch-free `Complex.exp` formulation, and `has_fderiv_at_siegel_log_det`.
3. **Bimodule modular forms & non-commutativity witnesses**:
   - Defines `IsBimoduleModularForm` using the true adjoint `star (Sp2.j g Z)`.
   - Proves the verbatim `(1, 1)` group-action cocycle law in full
     noncommutativity (`bimodule_modular_form_one_one_cocycle`), the general
     multiplicative-representation formulation `IsBimoduleRepModularForm`
     (`bimodule_rep_modular_form_mul`), and the commuting-slice raw-power
     cocycle corollary for `k₁, k₂ ≥ 2` (`bimodule_modular_form_comm_cocycle`).
   - Constructs the concrete `(1, 1)` noncommutative example `Z ↦ (opIm Z)⁻¹`
     on `Matrix (Fin 2) (Fin 2) ℂ` and supplies explicit Trap T16
     non-commutativity witnesses in `OperatorSiegelDomain (Matrix (Fin 2) (Fin 2) ℂ)`.
-/

set_option autoImplicit false

noncomputable section

open scoped BigOperators CStarAlgebra MatrixOrder Matrix.Norms.L2Operator Matrix ComplexOrder
open InfoGeometry.Jordan
open InfoGeometry.PureMath.SymmetricConeCayleyLegendre
open InfoGeometry.PureMath.ErlangenLogPotentialOrder01
open InfoGeometry.Algebraic.OperatorModularForms
open InfoGeometry.OperatorAlgebra.OperatorSiegelHomogeneousSpace
open InfoGeometry.Analysis.ComplexMatrixLogDetCalculus

namespace InfoGeometry.PureMath.OperatorSiegelLogCocycle

section OperatorSiegelCStar

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

omit [PartialOrder A] [StarOrderedRing A] in
/-- Functional `Sp₂(A)` congruence of `opIm` under `sp2MobiusFun` and `Sp2.mobius`
on the invertible-denominator Siegel locus, including self-adjointness. -/
theorem siegel_im_mobius_congruence (g : Sp2 A) {Z : A}
    (hUnit : IsUnit (Sp2.j g Z)) :
    opIm (sp2MobiusFun g Z) =
        star (Ring.inverse (Sp2.j g Z)) * opIm Z * Ring.inverse (Sp2.j g Z) ∧
      IsSelfAdjoint (opIm (sp2MobiusFun g Z)) := by
  let u : Aˣ := hUnit.unit
  have hu : Sp2.j g Z = u := rfl
  rw [sp2MobiusFun_eq_mobius g Z u hu, hu, Ring.inverse_unit]
  exact ⟨im_mobius_eq g Z u hu, isSelfAdjoint_opIm (Sp2.mobius g Z u)⟩

/-- Quantitative positivity preservation of `OperatorSiegelDomain A` under `Sp₂(A)`
with explicit operator lower bound `ε / ‖(u : A)‖²` when `A` is nontrivial. -/
theorem siegel_pos_im_preserved [Nontrivial A] (g : Sp2 A) (Z : A) (u : Aˣ)
    (hu : Sp2.j g Z = u) {ε : ℝ} (hε : 0 < ε)
    (hPos : algebraMap ℝ A ε ≤ opIm Z) :
    IsStrictPosIm (Sp2.mobius g Z u) ∧
      algebraMap ℝ A (ε / ‖(u : A)‖ ^ 2) ≤ opIm (Sp2.mobius g Z u) := by
  have huNe : (u : A) ≠ 0 := Units.ne_zero u
  have hNormPos : 0 < ‖(u : A)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr huNe)
  have hStarMul : star (u : A) * (u : A) ≤ algebraMap ℝ A (‖(u : A)‖ ^ 2) := by
    simpa [sq] using CStarAlgebra.star_mul_le_algebraMap_norm_sq (u : A)
  have hConj1 := star_left_conjugate_le_conjugate hStarMul (↑u⁻¹ : A)
  have hL1 : star (↑u⁻¹ : A) * (star (u : A) * (u : A)) * (↑u⁻¹ : A) = 1 := by
    calc
      star (↑u⁻¹ : A) * (star (u : A) * (u : A)) * (↑u⁻¹ : A)
          = (star (↑u⁻¹ : A) * star (u : A)) * ((u : A) * (↑u⁻¹ : A)) := by noncomm_ring
      _ = 1 := by rw [← star_mul, Units.mul_inv, star_one, mul_one]
  have hR1 :
      star (↑u⁻¹ : A) * algebraMap ℝ A (‖(u : A)‖ ^ 2) * (↑u⁻¹ : A) =
        (‖(u : A)‖ ^ 2) • (star (↑u⁻¹ : A) * (↑u⁻¹ : A)) := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one]
  rw [hL1, hR1] at hConj1
  have hInvSq :
      algebraMap ℝ A ((‖(u : A)‖ ^ 2)⁻¹) ≤ star (↑u⁻¹ : A) * (↑u⁻¹ : A) := by
    have hSmul := smul_le_smul_of_nonneg_left hConj1 (inv_pos.mpr hNormPos).le
    rw [smul_smul, inv_mul_cancel₀ hNormPos.ne', one_smul, Algebra.smul_def, mul_one] at hSmul
    exact hSmul
  have hConjZ := star_left_conjugate_le_conjugate hPos (↑u⁻¹ : A)
  have hEpsL :
      star (↑u⁻¹ : A) * algebraMap ℝ A ε * (↑u⁻¹ : A) =
        ε • (star (↑u⁻¹ : A) * (↑u⁻¹ : A)) := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one]
  rw [hEpsL, ← im_mobius_eq g Z u hu] at hConjZ
  have hBound : algebraMap ℝ A (ε / ‖(u : A)‖ ^ 2) ≤ opIm (Sp2.mobius g Z u) := by
    calc
      algebraMap ℝ A (ε / ‖(u : A)‖ ^ 2)
          = ε • algebraMap ℝ A ((‖(u : A)‖ ^ 2)⁻¹) := by
            rw [div_eq_mul_inv, map_mul, ← Algebra.smul_def]
      _ ≤ ε • (star (↑u⁻¹ : A) * (↑u⁻¹ : A)) :=
            smul_le_smul_of_nonneg_left hInvSq hε.le
      _ ≤ opIm (Sp2.mobius g Z u) := hConjZ
  exact ⟨⟨ε / ‖(u : A)‖ ^ 2, div_pos hε hNormPos, hBound⟩, hBound⟩

/-- Bundled Möbius action on `OperatorSiegelDomain A`. -/
def siegelDomainMobius (g : Sp2 A) (Z : OperatorSiegelDomain A) (u : Aˣ)
    (hu : Sp2.j g Z.1 = u) : OperatorSiegelDomain A :=
  ⟨Sp2.mobius g Z.1 u, isStrictPosIm_mobius g Z.1 u hu Z.2⟩

omit [PartialOrder A] [StarOrderedRing A] in
private lemma opIm_mul_two_I (T : A) :
    (2 * Complex.I : ℂ) • opIm T = T - star T := by
  unfold opIm opKernel
  rw [smul_smul, show (2 * Complex.I : ℂ) * -(Complex.I / 2 : ℂ) = 1 by
    calc
      (2 * Complex.I : ℂ) * -(Complex.I / 2 : ℂ) = -(Complex.I * Complex.I) := by ring
      _ = 1 := by simp]
  exact one_smul ℂ (T - star T)

omit [PartialOrder A] [StarOrderedRing A] in
private lemma star_mul_self_eq_shifted_add_opIm (T : A) (c : ℝ) :
    star T * T =
      star (T - (c * Complex.I : ℂ) • (1 : A)) * (T - (c * Complex.I : ℂ) • (1 : A)) +
        (2 * c) • opIm T - (c ^ 2) • (1 : A) := by
  let z : ℂ := (c : ℂ) * Complex.I
  have hStarShift : star (T - z • (1 : A)) = star T + z • (1 : A) := by
    rw [star_sub, star_smul, star_one, Complex.star_def]
    simp only [z, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_smul,
      sub_neg_eq_add]
  have hImag : z • (T - star T) = -((2 * c : ℝ) • opIm T) := by
    rw [← opIm_mul_two_I T, smul_smul,
      show z * (2 * Complex.I) = ((-(2 * c) : ℝ) : ℂ) by
        dsimp [z]
        push_cast
        calc
          (c : ℂ) * Complex.I * (2 * Complex.I) =
              2 * (c : ℂ) * (Complex.I * Complex.I) := by ring
          _ = -(2 * (c : ℂ)) := by simp,
      Complex.coe_smul, neg_smul]
  have hSq : z * z = ((-(c ^ 2) : ℝ) : ℂ) := by
    dsimp [z]
    push_cast
    calc
      ((c : ℂ) * Complex.I) * ((c : ℂ) * Complex.I) =
          (c : ℂ) ^ 2 * (Complex.I * Complex.I) := by ring
      _ = -((c : ℂ) ^ 2) := by simp
  have hExpand :
      star (T - z • (1 : A)) * (T - z • (1 : A)) =
        star T * T + z • (T - star T) - (z * z) • (1 : A) := by
    rw [hStarShift, add_mul, mul_sub, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      Algebra.smul_mul_assoc, one_mul, mul_one, one_mul, smul_smul, smul_sub]
    abel
  rw [hImag, hSq, Complex.coe_smul, neg_smul] at hExpand
  have hExpand' :
      star (T - (c * Complex.I : ℂ) • (1 : A)) * (T - (c * Complex.I : ℂ) • (1 : A)) =
        star T * T - (2 * c) • opIm T + (c ^ 2) • (1 : A) := by
    simpa [z, sub_eq_add_neg] using hExpand
  rw [hExpand']
  abel

omit [PartialOrder A] [StarOrderedRing A] in
private lemma mul_star_self_eq_shifted_add_opIm (T : A) (c : ℝ) :
    T * star T =
      (T - (c * Complex.I : ℂ) • (1 : A)) * star (T - (c * Complex.I : ℂ) • (1 : A)) +
        (2 * c) • opIm T - (c ^ 2) • (1 : A) := by
  let z : ℂ := (c : ℂ) * Complex.I
  have hStarShift : star (T - z • (1 : A)) = star T + z • (1 : A) := by
    rw [star_sub, star_smul, star_one, Complex.star_def]
    simp only [z, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_smul,
      sub_neg_eq_add]
  have hImag : z • (T - star T) = -((2 * c : ℝ) • opIm T) := by
    rw [← opIm_mul_two_I T, smul_smul,
      show z * (2 * Complex.I) = ((-(2 * c) : ℝ) : ℂ) by
        dsimp [z]
        push_cast
        calc
          (c : ℂ) * Complex.I * (2 * Complex.I) =
              2 * (c : ℂ) * (Complex.I * Complex.I) := by ring
          _ = -(2 * (c : ℂ)) := by simp,
      Complex.coe_smul, neg_smul]
  have hSq : z * z = ((-(c ^ 2) : ℝ) : ℂ) := by
    dsimp [z]
    push_cast
    calc
      ((c : ℂ) * Complex.I) * ((c : ℂ) * Complex.I) =
          (c : ℂ) ^ 2 * (Complex.I * Complex.I) := by ring
      _ = -((c : ℂ) ^ 2) := by simp
  have hExpand :
      (T - z • (1 : A)) * star (T - z • (1 : A)) =
        T * star T + z • (T - star T) - (z * z) • (1 : A) := by
    rw [hStarShift, sub_mul, mul_add, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      Algebra.smul_mul_assoc, one_mul, mul_one, one_mul, smul_smul, smul_sub]
    abel
  rw [hImag, hSq, Complex.coe_smul, neg_smul] at hExpand
  have hExpand' :
      (T - (c * Complex.I : ℂ) • (1 : A)) * star (T - (c * Complex.I : ℂ) • (1 : A)) =
        T * star T - (2 * c) • opIm T + (c ^ 2) • (1 : A) := by
    simpa [z, sub_eq_add_neg] using hExpand
  rw [hExpand']
  abel

/-- Every element in the operator Siegel domain `IsStrictPosIm T` is invertible
in any unital `[CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]`. -/
theorem is_strict_pos_im_is_unit (T : A) (hT : IsStrictPosIm T) : IsUnit T := by
  by_cases hTriv : Subsingleton A
  · refine ⟨⟨T, T, Subsingleton.elim _ _, Subsingleton.elim _ _⟩, rfl⟩
  · have : Nontrivial A := not_subsingleton_iff_nontrivial.mp hTriv
    obtain ⟨ε, hε, hPos⟩ := hT
    have hLower : algebraMap ℝ A (ε ^ 2) ≤ (2 * ε) • opIm T - (ε ^ 2) • (1 : A) := by
      have h2ε : 0 ≤ 2 * ε := by positivity
      have hScaled : (2 * ε) • algebraMap ℝ A ε ≤ (2 * ε) • opIm T :=
        smul_le_smul_of_nonneg_left hPos h2ε
      rw [Algebra.algebraMap_eq_smul_one, smul_smul] at hScaled
      rw [Algebra.algebraMap_eq_smul_one]
      have hDiff : (ε ^ 2) • (1 : A) = (2 * ε * ε) • (1 : A) - (ε ^ 2) • (1 : A) := by
        rw [← sub_smul]
        congr 1
        ring
      conv_lhs => rw [hDiff]
      exact sub_le_sub_right hScaled ((ε ^ 2) • (1 : A))
    have hStarMulGe : algebraMap ℝ A (ε ^ 2) ≤ star T * T := by
      rw [star_mul_self_eq_shifted_add_opIm T ε]
      have h0 : (0 : A) ≤
          star (T - (ε * Complex.I : ℂ) • (1 : A)) * (T - (ε * Complex.I : ℂ) • (1 : A)) :=
        star_mul_self_nonneg _
      exact hLower.trans (by
        rw [add_sub_assoc]
        exact le_add_of_nonneg_left h0)
    have hMulStarGe : algebraMap ℝ A (ε ^ 2) ≤ T * star T := by
      rw [mul_star_self_eq_shifted_add_opIm T ε]
      have h0 : (0 : A) ≤
          (T - (ε * Complex.I : ℂ) • (1 : A)) * star (T - (ε * Complex.I : ℂ) • (1 : A)) :=
        mul_star_self_nonneg _
      exact hLower.trans (by
        rw [add_sub_assoc]
        exact le_add_of_nonneg_left h0)
    have hEpsSqPos : IsStrictlyPositive (algebraMap ℝ A (ε ^ 2)) :=
      isStrictlyPositive_algebraMap (sq_pos_of_pos hε)
    have hUnitL : IsUnit (star T * T) := (hEpsSqPos.of_le hStarMulGe).isUnit
    have hUnitR : IsUnit (T * star T) := (hEpsSqPos.of_le hMulStarGe).isUnit
    rcases hUnitL with ⟨uL, huL⟩
    rcases hUnitR with ⟨uR, huR⟩
    let L : A := (↑uL⁻¹ : A) * star T
    let R : A := star T * (↑uR⁻¹ : A)
    have hLT : L * T = 1 := by
      calc
        ((↑uL⁻¹ : A) * star T) * T = (↑uL⁻¹ : A) * (star T * T) := by rw [mul_assoc]
        _ = (↑uL⁻¹ : A) * (uL : A) := by rw [huL]
        _ = 1 := Units.inv_mul uL
    have hTR : T * R = 1 := by
      calc
        T * (star T * (↑uR⁻¹ : A)) = (T * star T) * (↑uR⁻¹ : A) := by rw [← mul_assoc]
        _ = (uR : A) * (↑uR⁻¹ : A) := by rw [huR]
        _ = 1 := Units.mul_inv uR
    have hLR : L = R := by
      calc
        L = L * (T * R) := by rw [hTR, mul_one]
        _ = (L * T) * R := by rw [← mul_assoc]
        _ = R := by rw [hLT, one_mul]
    rw [← hLR] at hTR
    exact ⟨⟨T, L, hTR, hLT⟩, rfl⟩

omit [PartialOrder A] [StarOrderedRing A] in
lemma op_im_add_i_one (Z : A) :
    opIm (Z + Complex.I • (1 : A)) = opIm Z + (1 : A) := by
  unfold opIm opKernel
  rw [star_add, star_smul, star_one, Complex.star_def, Complex.conj_I]
  have hSub :
      Z + Complex.I • (1 : A) - (star Z + (-Complex.I) • (1 : A)) =
        (Z - star Z) + (2 * Complex.I) • (1 : A) := by
    rw [two_mul, add_smul, neg_smul]
    abel
  rw [hSub, smul_add, smul_smul,
    show -(Complex.I / 2 : ℂ) * (2 * Complex.I) = 1 by
      calc
        -(Complex.I / 2 : ℂ) * (2 * Complex.I) = -(Complex.I * Complex.I) := by ring
        _ = 1 := by simp,
    one_smul]

/-- For every `Z` with `IsStrictPosIm Z`, `Z + i • 1` lies in `IsStrictPosIm` and is a unit. -/
theorem is_strict_pos_im_add_i_is_unit (Z : A) (hZ : IsStrictPosIm Z) :
    IsUnit (Z + Complex.I • (1 : A)) := by
  obtain ⟨ε, hε, hPos⟩ := hZ
  refine is_strict_pos_im_is_unit (Z + Complex.I • (1 : A)) ⟨ε + 1, by linarith, ?_⟩
  rw [map_add, map_one, op_im_add_i_one]
  gcongr

/-- Operator Cayley transform `W = (Z - i I)(Z + i I)⁻¹` on any `[Ring A] [Algebra ℂ A]`. -/
def opCayley {B : Type*} [Ring B] [Algebra ℂ B] (Z : B) : B :=
  (Z - Complex.I • (1 : B)) * Ring.inverse (Z + Complex.I • (1 : B))

/-- **Operator Cayley Ball Theorem:** If `IsStrictPosIm Z`, then `W = opCayley Z` satisfies
`∃ δ > 0, algebraMap ℝ A δ ≤ 1 - star W * W`. -/
theorem op_cayley_ball_pos (Z : A) (hZ : IsStrictPosIm Z) :
    ∃ δ : ℝ, 0 < δ ∧ algebraMap ℝ A δ ≤ 1 - star (opCayley Z) * opCayley Z := by
  by_cases hTriv : Subsingleton A
  · refine ⟨1, zero_lt_one, ?_⟩
    rw [Subsingleton.elim (algebraMap ℝ A 1) (1 - star (opCayley Z) * opCayley Z)]
  · have : Nontrivial A := not_subsingleton_iff_nontrivial.mp hTriv
    have hUnit : IsUnit (Z + Complex.I • (1 : A)) := is_strict_pos_im_add_i_is_unit Z hZ
    rcases hUnit with ⟨u, hu⟩
    let v : A := (↑u⁻¹ : A)
    have hv : (Z + Complex.I • (1 : A)) * v = 1 := by
      dsimp [v]
      rw [← hu, Units.mul_inv]
    have hCayley : opCayley Z = (Z - Complex.I • (1 : A)) * v := by
      unfold opCayley
      rw [← hu, Ring.inverse_unit]
    have hEq := cayley_one_sub_star_mul_eq Z v hv
    dsimp only at hEq
    rw [← hCayley] at hEq
    obtain ⟨ε, hε, hPos⟩ := hZ
    have huNe : (u : A) ≠ 0 := Units.ne_zero u
    have hNormPos : 0 < ‖(u : A)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr huNe)
    have hStarMul : star (u : A) * (u : A) ≤ algebraMap ℝ A (‖(u : A)‖ ^ 2) := by
      simpa [sq] using CStarAlgebra.star_mul_le_algebraMap_norm_sq (u : A)
    have hConj1 := star_left_conjugate_le_conjugate hStarMul v
    have hL1 : star v * (star (u : A) * (u : A)) * v = 1 := by
      dsimp [v]
      calc
        star (↑u⁻¹ : A) * (star (u : A) * (u : A)) * (↑u⁻¹ : A)
            = (star (↑u⁻¹ : A) * star (u : A)) * ((u : A) * (↑u⁻¹ : A)) := by noncomm_ring
        _ = 1 := by rw [← star_mul, Units.mul_inv, star_one, mul_one]
    have hR1 :
        star v * algebraMap ℝ A (‖(u : A)‖ ^ 2) * v =
          (‖(u : A)‖ ^ 2) • (star v * v) := by
      rw [Algebra.algebraMap_eq_smul_one, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one]
    rw [hL1, hR1] at hConj1
    have hInvSq :
        algebraMap ℝ A ((‖(u : A)‖ ^ 2)⁻¹) ≤ star v * v := by
      have hSmul := smul_le_smul_of_nonneg_left hConj1 (inv_pos.mpr hNormPos).le
      rw [smul_smul, inv_mul_cancel₀ hNormPos.ne', one_smul, Algebra.smul_def, mul_one] at hSmul
      exact hSmul
    have hConjZ := star_left_conjugate_le_conjugate hPos v
    have hEpsL :
        star v * algebraMap ℝ A ε * v = ε • (star v * v) := by
      rw [Algebra.algebraMap_eq_smul_one, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one]
    rw [hEpsL] at hConjZ
    have hFourReal : (4 : ℂ) • (star v * opIm Z * v) = (4 : ℝ) • (star v * opIm Z * v) := by
      norm_cast
    refine ⟨4 * ε / ‖(u : A)‖ ^ 2, by positivity, ?_⟩
    rw [hEq, hFourReal]
    calc
      algebraMap ℝ A (4 * ε / ‖(u : A)‖ ^ 2)
          = (4 : ℝ) • (ε • algebraMap ℝ A ((‖(u : A)‖ ^ 2)⁻¹)) := by
            rw [mul_div_assoc, map_mul, ← Algebra.smul_def, div_eq_mul_inv, map_mul,
              ← Algebra.smul_def]
      _ ≤ (4 : ℝ) • (ε • (star v * v)) :=
            smul_le_smul_of_nonneg_left (smul_le_smul_of_nonneg_left hInvSq hε.le) (by norm_num)
      _ ≤ (4 : ℝ) • (star v * opIm Z * v) :=
            smul_le_smul_of_nonneg_left hConjZ (by norm_num)

/-- **Operator Cayley `S`-Inversion Flip:** Over any `[Ring B] [Algebra ℂ B]`,
`opCayley (-Z⁻¹) = -opCayley Z` whenever `Z` and `Z + i • 1` are units. -/
theorem op_cayley_s_inversion_flip {B : Type*} [Ring B] [Algebra ℂ B] (Z : B)
    (hZ : IsUnit Z) (hZp : IsUnit (Z + Complex.I • (1 : B))) :
    opCayley (-Ring.inverse Z) = -opCayley Z := by
  rcases hZ with ⟨u, rfl⟩
  rcases hZp with ⟨v, hv⟩
  let i1 : B := Complex.I • (1 : B)
  have hi1_sq : i1 * i1 = -1 := by
    dsimp [i1]
    rw [Algebra.smul_mul_assoc, one_mul, smul_smul, Complex.I_mul_I, neg_one_smul]
  have hi1_comm : ∀ x : B, x * i1 = i1 * x := fun x => by
    dsimp [i1]
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one, one_mul]
  let w : B := (-↑u⁻¹ : B) + i1
  let wInv : B := (u : B) * (↑v⁻¹ : B) * (-i1)
  have hW_eq : w = i1 * (v : B) * (↑u⁻¹ : B) := by
    dsimp [w]
    rw [hv, mul_add, add_mul,
      show i1 * (u : B) * (↑u⁻¹ : B) = i1 * ((u : B) * (↑u⁻¹ : B)) by rw [mul_assoc],
      Units.mul_inv, mul_one,
      show i1 * (Complex.I • (1 : B)) * (↑u⁻¹ : B) = (i1 * i1) * (↑u⁻¹ : B) by
        change (i1 * i1) * (↑u⁻¹ : B) = (i1 * i1) * (↑u⁻¹ : B)
        rfl,
      hi1_sq, neg_one_mul]
    abel
  have hwL : wInv * w = 1 := by
    rw [hW_eq]
    dsimp [wInv]
    calc
      (u : B) * (↑v⁻¹ : B) * (-i1) * (i1 * (v : B) * (↑u⁻¹ : B))
          = (u : B) * (↑v⁻¹ : B) * (-(i1 * i1)) * (v : B) * (↑u⁻¹ : B) := by noncomm_ring
      _ = (u : B) * ((↑v⁻¹ : B) * (v : B)) * (↑u⁻¹ : B) := by
            rw [hi1_sq, neg_neg, mul_one]
            simp only [mul_assoc]
      _ = (u : B) * (↑u⁻¹ : B) := by rw [Units.inv_mul, mul_one]
      _ = 1 := Units.mul_inv u
  have hwR : w * wInv = 1 := by
    rw [hW_eq]
    dsimp [wInv]
    calc
      i1 * (v : B) * (↑u⁻¹ : B) * ((u : B) * (↑v⁻¹ : B) * (-i1))
          = i1 * ((v : B) * ((↑u⁻¹ : B) * (u : B)) * (↑v⁻¹ : B)) * (-i1) := by
            simp only [mul_assoc]
      _ = i1 * ((v : B) * (↑v⁻¹ : B)) * (-i1) := by rw [Units.inv_mul, mul_one]
      _ = -(i1 * i1) := by rw [Units.mul_inv, mul_one]; noncomm_ring
      _ = 1 := by rw [hi1_sq, neg_neg]
  let wUnit : Bˣ := ⟨w, wInv, hwR, hwL⟩
  have hwRingInv : Ring.inverse w = wInv := by
    change Ring.inverse (wUnit : B) = (↑wUnit⁻¹ : B)
    exact Ring.inverse_unit wUnit
  have hNum : (-↑u⁻¹ : B) - i1 = ((u : B) - i1) * (-i1) * (↑u⁻¹ : B) := by
    symm
    calc
      ((u : B) - i1) * (-i1) * (↑u⁻¹ : B)
          = (u : B) * ((-i1) * (↑u⁻¹ : B)) - (-i1 * i1) * (↑u⁻¹ : B) := by noncomm_ring
      _ = (-i1) * ((u : B) * (↑u⁻¹ : B)) - (↑u⁻¹ : B) := by
            rw [neg_mul, ← hi1_comm (↑u⁻¹ : B), mul_neg, ← mul_assoc (u : B) (↑u⁻¹ : B) i1,
              Units.mul_inv, one_mul, neg_mul, hi1_sq, neg_neg, one_mul, mul_one]
      _ = (-↑u⁻¹ : B) - i1 := by rw [Units.mul_inv, mul_one]; abel
  unfold opCayley
  rw [Ring.inverse_unit, show (-↑u⁻¹ + Complex.I • (1 : B)) = w from rfl, hwRingInv,
    show (-↑u⁻¹ - Complex.I • (1 : B)) = (-↑u⁻¹ : B) - i1 from rfl, hNum,
    ← hv, Ring.inverse_unit]
  dsimp [wInv]
  calc
    (((u : B) - i1) * (-i1) * (↑u⁻¹ : B)) * ((u : B) * (↑v⁻¹ : B) * (-i1))
        = ((u : B) - i1) * (-i1) * ((↑u⁻¹ : B) * (u : B)) * (↑v⁻¹ : B) * (-i1) := by
          simp only [mul_assoc]
    _ = ((u : B) - i1) * ((-i1) * (↑v⁻¹ : B) * (-i1)) := by
          rw [Units.inv_mul, mul_one]; simp only [mul_assoc]
    _ = -(((u : B) - Complex.I • (1 : B)) * (↑v⁻¹ : B)) := by
          rw [neg_mul, mul_neg, neg_mul, neg_neg, ← hi1_comm (↑v⁻¹ : B), mul_assoc (↑v⁻¹ : B) i1 i1,
            hi1_sq]
          dsimp [i1]
          noncomm_ring

/-- Operator log-potential on the Siegel upper half-space: `Φ̂(Z) = -CFC.log (opIm Z)`. -/
def siegelOpLogPotential {B : Type*} [CStarAlgebra B] (Z : B) : B :=
  -CFC.log (opIm Z)

/-- Rescaling law for the operator Siegel log-potential under positive real dilation `c > 0`. -/
theorem siegel_op_log_potential_rescale [Nontrivial A] (Z : A) (hZ : IsStrictPosIm Z)
    {c : ℝ} (hc : 0 < c) :
    siegelOpLogPotential ((c : ℂ) • Z) =
      siegelOpLogPotential Z - Real.log c • (1 : A) := by
  obtain ⟨ε, hε, hPos⟩ := hZ
  have hStrict : IsStrictlyPositive (opIm Z) :=
    (isStrictlyPositive_algebraMap hε).of_le hPos
  have hOpImSmul : opIm ((c : ℂ) • Z) = c • opIm Z := by
    unfold opIm opKernel
    rw [star_smul, Complex.star_def, Complex.conj_ofReal, ← smul_sub,
      smul_comm (-(Complex.I / 2 : ℂ)) (c : ℂ) (Z - star Z), ← Complex.coe_smul]
  unfold siegelOpLogPotential
  rw [hOpImSmul, CFC.log_smul' (opIm Z) hc hStrict, neg_add, Algebra.algebraMap_eq_smul_one,
    sub_eq_add_neg, add_comm]

end OperatorSiegelCStar

section ComplexMatrixCocycle

variable {n : Type*} [Fintype n] [DecidableEq n]

local notation "Mat" => Matrix n n ℂ

/-- A positive-definite complex matrix has strictly positive real determinant. -/
theorem pos_def_det_re_pos_im_zero (B : Mat) (hB : B.PosDef) :
    0 < B.det.re ∧ B.det.im = 0 := by
  have hStrict : IsStrictlyPositive B := Matrix.isStrictlyPositive_iff_posDef.mpr hB
  have hSA : IsSelfAdjoint (CFC.log B) := IsSelfAdjoint.cfc
  have hTraceIm : (Matrix.trace (CFC.log B)).im = 0 := by
    rw [Matrix.trace, Complex.im_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hii : star ((CFC.log B) i i) = (CFC.log B) i i := by
      simpa [Matrix.star_apply] using congrFun (congrFun hSA.star_eq i) i
    rw [Complex.star_def, Complex.conj_eq_iff_im] at hii
    exact hii
  have hTraceEq : Matrix.trace (CFC.log B) = ((Matrix.trace (CFC.log B)).re : ℂ) :=
    Complex.ext rfl hTraceIm
  have hExp : NormedSpace.exp (CFC.log B) = B := CFC.exp_log B hStrict
  have hDet : B.det = (Real.exp (Matrix.trace (CFC.log B)).re : ℂ) := by
    calc
      B.det = (NormedSpace.exp (CFC.log B)).det := congrArg Matrix.det hExp.symm
      _ = NormedSpace.exp (Matrix.trace (CFC.log B)) :=
            Matrix.det_exp_eq_exp_trace (CFC.log B)
      _ = Complex.exp (Matrix.trace (CFC.log B)) :=
            (congrFun Complex.exp_eq_exp_ℂ _).symm
      _ = Complex.exp ((Matrix.trace (CFC.log B)).re : ℂ) := by rw [← hTraceEq]
      _ = (Real.exp (Matrix.trace (CFC.log B)).re : ℂ) := (Complex.ofReal_exp _).symm
  rw [hDet, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨Real.exp_pos _, rfl⟩

/-- Exact matrix trace-log bridge: `Tr(-CFC.log B) = negLogDet B` for `B.PosDef`. -/
theorem trace_neg_cfc_log_eq_neg_log_det (B : Mat) (hB : B.PosDef) :
    Matrix.trace (-CFC.log B) = negLogDet B := by
  have hStrict : IsStrictlyPositive B := Matrix.isStrictlyPositive_iff_posDef.mpr hB
  have hSA : IsSelfAdjoint (CFC.log B) := IsSelfAdjoint.cfc
  have hTraceIm : (Matrix.trace (CFC.log B)).im = 0 := by
    rw [Matrix.trace, Complex.im_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hii : star ((CFC.log B) i i) = (CFC.log B) i i := by
      simpa [Matrix.star_apply] using congrFun (congrFun hSA.star_eq i) i
    rw [Complex.star_def, Complex.conj_eq_iff_im] at hii
    exact hii
  have hExp : NormedSpace.exp (CFC.log B) = B := CFC.exp_log B hStrict
  have hDet : B.det = NormedSpace.exp (Matrix.trace (CFC.log B)) := by
    calc
      B.det = (NormedSpace.exp (CFC.log B)).det := congrArg Matrix.det hExp.symm
      _ = NormedSpace.exp (Matrix.trace (CFC.log B)) :=
            Matrix.det_exp_eq_exp_trace (CFC.log B)
  have hRe : (Matrix.trace (CFC.log B)).re = Real.log ‖B.det‖ := by
    calc
      (Matrix.trace (CFC.log B)).re
          = Real.log (Real.exp (Matrix.trace (CFC.log B)).re) := (Real.log_exp _).symm
      _ = Real.log ‖Complex.exp (Matrix.trace (CFC.log B))‖ := by rw [Complex.norm_exp]
      _ = Real.log ‖NormedSpace.exp (Matrix.trace (CFC.log B))‖ := by
            rw [Complex.exp_eq_exp_ℂ]
      _ = Real.log ‖B.det‖ := by rw [← hDet]
  apply Complex.ext
  · rw [Matrix.trace_neg, Complex.neg_re, hRe, Complex.ofReal_re]
    rfl
  · rw [Matrix.trace_neg, Complex.neg_im, hTraceIm, neg_zero, Complex.ofReal_im]

/-- Additive real log-modulus determinant `ln |det U|` for complex matrices. -/
def complexDetLogAbs (U : Mat) : ℝ :=
  (Complex.log U.det).re

lemma complex_det_log_abs_eq_log_norm (U : Mat) :
    complexDetLogAbs U = Real.log ‖U.det‖ :=
  Complex.log_re U.det

/-- **Additive Log-Determinant Cocycle on `ℋ(Mat)`:**
`Ψ(Im(g · Z)) = Ψ(Im Z) + ln |det j(g, Z)| + ln |det j(g, Z)*|`. -/
theorem siegel_log_det_cocycle (g : Sp2 Mat) (Z : Mat) (u : Matˣ)
    (hu : Sp2.j g Z = u) (hZ : (opIm Z).PosDef) :
    negLogDet (opIm (Sp2.mobius g Z u)) =
      negLogDet (opIm Z) + complexDetLogAbs (Sp2.j g Z) +
        complexDetLogAbs (star (Sp2.j g Z)) := by
  have hIm : opIm (Sp2.mobius g Z u) = star (↑u⁻¹ : Mat) * opIm Z * (↑u⁻¹ : Mat) :=
    im_mobius_eq g Z u hu
  have hC : IsUnit (star (↑u⁻¹ : Mat)) := by
    refine ⟨⟨star (↑u⁻¹ : Mat), star (u : Mat), ?_, ?_⟩, rfl⟩
    · rw [← star_mul, Units.mul_inv, star_one]
    · rw [← star_mul, Units.inv_mul, star_one]
  have hCongr := negLogDet_congr (opIm Z) (star (↑u⁻¹ : Mat)) hZ.isUnit hC
  have hConjC : (star (↑u⁻¹ : Mat))ᴴ = (↑u⁻¹ : Mat) := Matrix.conjTranspose_conjTranspose _
  rw [hConjC, ← hIm] at hCongr
  have hDetInv : ‖(↑u⁻¹ : Mat).det‖ = ‖(u : Mat).det‖⁻¹ := by
    have hMul : (u : Mat).det * (↑u⁻¹ : Mat).det = 1 := by
      rw [← Matrix.det_mul, Units.mul_inv, Matrix.det_one]
    have hNormMul : ‖(u : Mat).det‖ * ‖(↑u⁻¹ : Mat).det‖ = 1 := by
      rw [← Complex.norm_mul, hMul, norm_one]
    exact eq_inv_of_mul_eq_one_right hNormMul
  have hDetStarInv : ‖(star (↑u⁻¹ : Mat)).det‖ = ‖(Sp2.j g Z).det‖⁻¹ := by
    have hDetStar : (star (↑u⁻¹ : Mat)).det = star (↑u⁻¹ : Mat).det := by
      change (↑u⁻¹ : Mat)ᴴ.det = star (↑u⁻¹ : Mat).det
      exact Matrix.det_conjTranspose _
    rw [hDetStar, RCLike.star_def, Complex.norm_conj, hDetInv, hu]
  have hDetStarJ : ‖(star (Sp2.j g Z)).det‖ = ‖(Sp2.j g Z).det‖ := by
    have hDetStar : (star (Sp2.j g Z)).det = star (Sp2.j g Z).det := by
      change (Sp2.j g Z)ᴴ.det = star (Sp2.j g Z).det
      exact Matrix.det_conjTranspose _
    rw [hDetStar, RCLike.star_def, Complex.norm_conj]
  rw [hCongr, hDetStarInv, Real.log_inv, complex_det_log_abs_eq_log_norm,
    complex_det_log_abs_eq_log_norm, hDetStarJ]
  ring

/-- Branch-cut-free `Complex.exp` trace-log cocycle identity on `ℋ(Mat)`. -/
theorem siegel_log_det_cocycle_exp (g : Sp2 Mat) (Z : Mat) (u : Matˣ)
    (hu : Sp2.j g Z = u) (hZ : (opIm Z).PosDef) :
    Complex.exp (Matrix.trace (-CFC.log (opIm (Sp2.mobius g Z u)))) =
      Complex.exp (Matrix.trace (-CFC.log (opIm Z))) *
        (Sp2.j g Z).det * (star (Sp2.j g Z)).det := by
  have hIm : opIm (Sp2.mobius g Z u) = star (↑u⁻¹ : Mat) * opIm Z * (↑u⁻¹ : Mat) :=
    im_mobius_eq g Z u hu
  have hMobPos : (opIm (Sp2.mobius g Z u)).PosDef := by
    rw [hIm]
    change ((↑u⁻¹ : Mat)ᴴ * opIm Z * (↑u⁻¹ : Mat)).PosDef
    exact hZ.conjTranspose_mul_mul_same
      (Matrix.mulVec_injective_of_isUnit (Units.isUnit u⁻¹))
  have hExpPos : ∀ B : Mat, B.PosDef →
      Complex.exp (Matrix.trace (-CFC.log B)) = B.det⁻¹ := by
    intro B hB
    have hStrict : IsStrictlyPositive B := Matrix.isStrictlyPositive_iff_posDef.mpr hB
    have hExp : NormedSpace.exp (CFC.log B) = B := CFC.exp_log B hStrict
    have hDet : B.det = Complex.exp (Matrix.trace (CFC.log B)) := by
      calc
        B.det = (NormedSpace.exp (CFC.log B)).det := congrArg Matrix.det hExp.symm
        _ = NormedSpace.exp (Matrix.trace (CFC.log B)) := Matrix.det_exp_eq_exp_trace _
        _ = Complex.exp (Matrix.trace (CFC.log B)) :=
              (congrFun Complex.exp_eq_exp_ℂ _).symm
    rw [Matrix.trace_neg, Complex.exp_neg, hDet]
  rw [hExpPos _ hMobPos, hExpPos _ hZ, hIm, Matrix.det_mul, Matrix.det_mul]
  have hMulJ : (Sp2.j g Z).det * (↑u⁻¹ : Mat).det = 1 := by
    rw [hu, ← Matrix.det_mul, Units.mul_inv, Matrix.det_one]
  have hMulStarJ : (star (Sp2.j g Z)).det * (star (↑u⁻¹ : Mat)).det = 1 := by
    rw [hu, ← Matrix.det_mul, ← star_mul, Units.inv_mul, star_one, Matrix.det_one]
  have hInvJ : (↑u⁻¹ : Mat).det = (Sp2.j g Z).det⁻¹ := eq_inv_of_mul_eq_one_right hMulJ
  have hInvStarJ : (star (↑u⁻¹ : Mat)).det = (star (Sp2.j g Z)).det⁻¹ :=
    eq_inv_of_mul_eq_one_right hMulStarJ
  rw [hInvJ, hInvStarJ, mul_inv, mul_inv, inv_inv, inv_inv]
  ring

/-- Continuous `ℝ`-linear map `opImCLM : Mat →L[ℝ] Mat`. -/
def opImCLM : Mat →L[ℝ] Mat where
  toLinearMap :=
    { toFun := opIm
      map_add' := fun X Y => by
        unfold opIm opKernel
        rw [star_add, show (X + Y) - (star X + star Y) = (X - star X) + (Y - star Y) by abel,
          smul_add]
      map_smul' := fun r X => by
        unfold opIm opKernel
        rw [RingHom.id_apply, star_smul, star_trivial, ← smul_sub, smul_comm] }
  cont := continuous_opIm

/-- Fréchet derivative of `Z ↦ negLogDet (opIm Z)` on `Mat`, reusing
`ComplexMatrixLogDetCalculus.hasFDerivAt_negLogDet`. -/
theorem has_fderiv_at_siegel_log_det (Z : Mat) (hZ : (opIm Z).PosDef) :
    HasFDerivAt (fun W : Mat => negLogDet (opIm W))
      ((logDetDifferential (opIm Z)).comp opImCLM) Z :=
  (hasFDerivAt_negLogDet (opIm Z) hZ.isUnit).comp Z opImCLM.hasFDerivAt

end ComplexMatrixCocycle

section RealSPDSiegelBridge

variable {n : ℕ}

local notation "CMat" => Matrix (Fin n) (Fin n) ℂ

private lemma ofRealMat_eq_mapMatrix (A : Matrix (Fin n) (Fin n) ℝ) :
    ofRealMat A = Complex.ofRealHom.mapMatrix A := rfl

private lemma ofRealMat_mul (A B : Matrix (Fin n) (Fin n) ℝ) :
    ofRealMat (A * B) = ofRealMat A * ofRealMat B := by
  rw [ofRealMat_eq_mapMatrix, RingHom.mapMatrix_apply, Matrix.map_mul]
  rfl

private lemma ofRealMat_one :
    ofRealMat (1 : Matrix (Fin n) (Fin n) ℝ) = (1 : CMat) := by
  ext i j
  by_cases hij : i = j <;> simp [ofRealMat, Matrix.one_apply, hij]

private lemma star_ofRealMat (A : Matrix (Fin n) (Fin n) ℝ) :
    star (ofRealMat A) = ofRealMat Aᵀ := by
  ext i j
  simp [ofRealMat, Matrix.star_apply, Complex.conj_ofReal]

lemma op_im_i_smul_of_real_mat (X : SPD n) :
    opIm ((Complex.I : ℂ) • ofRealMat X.mat) = ofRealMat X.mat := by
  have hSA : star (ofRealMat X.mat) = ofRealMat X.mat := by
    rw [star_ofRealMat, X.transpose_eq_self]
  unfold opIm opKernel
  rw [star_smul, Complex.star_def, Complex.conj_I, hSA, neg_smul Complex.I (ofRealMat X.mat),
    sub_neg_eq_add, ← two_smul ℂ (Complex.I • ofRealMat X.mat), smul_smul, smul_smul]
  have hCoeff : -(Complex.I / 2 : ℂ) * 2 * Complex.I = 1 := by
    calc
      -(Complex.I / 2 : ℂ) * 2 * Complex.I = -(Complex.I * Complex.I) := by ring
      _ = 1 := by simp
  rw [hCoeff, one_smul]

/-- Bridge to `ErlangenLogPotentialOrder01.hatPhi` and `negLogDetReal`: on the purely
imaginary slice `i • X` (`X : SPD n`), the trace of the Siegel operator log-potential
equals `Tr(hatPhi X) = negLogDetReal X`. -/
theorem trace_siegel_op_log_potential_of_real_mat (X : SPD n) :
    Matrix.trace (siegelOpLogPotential ((Complex.I : ℂ) • ofRealMat X.mat)) =
      ((Matrix.trace (hatPhi X) : ℝ) : ℂ) ∧
      negLogDet (opIm ((Complex.I : ℂ) • ofRealMat X.mat)) = negLogDetReal X := by
  have hPos : (opIm ((Complex.I : ℂ) • ofRealMat X.mat)).PosDef := by
    rw [op_im_i_smul_of_real_mat]
    exact of_real_mat_pos_def X
  have hDet : (ofRealMat X.mat).det = (X.mat.det : ℂ) := by
    rw [ofRealMat_eq_mapMatrix, ← RingHom.map_det Complex.ofRealHom X.mat]
    rfl
  have hNegLog : negLogDet (opIm ((Complex.I : ℂ) • ofRealMat X.mat)) = negLogDetReal X := by
    unfold negLogDet negLogDetReal
    rw [op_im_i_smul_of_real_mat, hDet, Complex.norm_real, Real.norm_of_nonneg X.det_pos.le]
  refine ⟨?_, hNegLog⟩
  unfold siegelOpLogPotential
  rw [trace_neg_cfc_log_eq_neg_log_det _ hPos, hNegLog, trace_hat_phi_eq_neg_log_det X]

/-- Embedding of `GL (Fin n) ℝ` into `Sp2 (Matrix (Fin n) (Fin n) ℂ)` via
`diag(g, (g⁻¹)ᵀ)`, acting on `i • X` by `GL (Fin n) ℝ` congruence `g • X`. -/
def glToSp2 (g : GL (Fin n) ℝ) : Sp2 CMat where
  a := ofRealMat g.val
  b := 0
  c := 0
  d := ofRealMat (g.invᵀ)
  h_ac := by simp
  h_bd := by simp
  h_ad_cb := by
    rw [star_ofRealMat, star_zero, zero_mul, sub_zero, ← ofRealMat_mul, ← Matrix.transpose_mul,
      g.inv_val, Matrix.transpose_one, ofRealMat_one]
  h_ab := by simp
  h_cd := by simp
  h_ad_bc := by
    rw [star_ofRealMat, star_zero, mul_zero, sub_zero, Matrix.transpose_transpose,
      ← ofRealMat_mul, g.val_inv, ofRealMat_one]

/-- On the real `SPD n` slice `i • X` with `g : GL (Fin n) ℝ`, the Siegel additive
cocycle reproduces `ErlangenLogPotentialOrder01.detCocycle`. -/
theorem siegel_cocycle_eq_det_cocycle (g : GL (Fin n) ℝ) (X : SPD n) :
    let Z : CMat := (Complex.I : ℂ) • ofRealMat X.mat
    let u : CMatˣ :=
      ⟨ofRealMat g.invᵀ, ofRealMat g.valᵀ,
        by rw [← ofRealMat_mul, ← Matrix.transpose_mul, g.val_inv, Matrix.transpose_one,
          ofRealMat_one],
        by rw [← ofRealMat_mul, ← Matrix.transpose_mul, g.inv_val, Matrix.transpose_one,
          ofRealMat_one]⟩
    complexDetLogAbs (Sp2.j (glToSp2 g) Z) +
        complexDetLogAbs (star (Sp2.j (glToSp2 g) Z)) =
      Multiplicative.toAdd (detCocycle n g) ∧
      negLogDet (opIm (Sp2.mobius (glToSp2 g) Z u)) = negLogDetReal (g • X) := by
  intro Z u
  have hj : Sp2.j (glToSp2 g) Z = ofRealMat g.invᵀ := by
    simp [Sp2.j, glToSp2]
  have hDetJ : (Sp2.j (glToSp2 g) Z).det = (g.val.det⁻¹ : ℂ) := by
    rw [hj, ofRealMat_eq_mapMatrix, ← RingHom.map_det Complex.ofRealHom g.invᵀ,
      Matrix.det_transpose]
    change ((g.inv.det : ℝ) : ℂ) = (g.val.det⁻¹ : ℂ)
    have hMul : g.val.det * g.inv.det = 1 := by
      rw [← Matrix.det_mul, g.val_inv, Matrix.det_one]
    rw [eq_inv_of_mul_eq_one_right hMul, Complex.ofReal_inv]
  have hDetStarJ : ‖(star (Sp2.j (glToSp2 g) Z)).det‖ = ‖(Sp2.j (glToSp2 g) Z).det‖ := by
    have hDetStar : (star (Sp2.j (glToSp2 g) Z)).det = star (Sp2.j (glToSp2 g) Z).det := by
      change (Sp2.j (glToSp2 g) Z)ᴴ.det = star (Sp2.j (glToSp2 g) Z).det
      exact Matrix.det_conjTranspose _
    rw [hDetStar, RCLike.star_def, Complex.norm_conj]
  have hCocycle :
      complexDetLogAbs (Sp2.j (glToSp2 g) Z) +
          complexDetLogAbs (star (Sp2.j (glToSp2 g) Z)) =
        Multiplicative.toAdd (detCocycle n g) := by
    rw [complex_det_log_abs_eq_log_norm, complex_det_log_abs_eq_log_norm, hDetStarJ, hDetJ,
      norm_inv, Complex.norm_real, Real.norm_eq_abs, Real.log_inv, det_cocycle_apply,
      ← neg_add, ← two_mul, neg_mul]
  have hPos : (opIm Z).PosDef := by
    dsimp [Z]
    rw [op_im_i_smul_of_real_mat]
    exact of_real_mat_pos_def X
  have hu : Sp2.j (glToSp2 g) Z = u := by
    rw [hj]
  refine ⟨hCocycle, ?_⟩
  rw [siegel_log_det_cocycle (glToSp2 g) Z u hu hPos, add_assoc, hCocycle,
    (trace_siegel_op_log_potential_of_real_mat X).2, neg_log_det_real_congr_cocycle]

end RealSPDSiegelBridge

section BimoduleModularForms

lemma star_sp2_j_eq {A : Type*} [Ring A] [StarRing A] (g : Sp2 A) (Z : A) :
    star (Sp2.j g Z) = star Z * star g.c + star g.d := by
  unfold Sp2.j
  rw [star_add, star_mul]

/-- Operator-valued bimodule modular form of raw weight `(k₁, k₂)` over `[Ring A] [StarRing A]`,
using the true adjoint factor `star (Sp2.j g Z) = star Z * star g.c + star g.d`.
Note: in full noncommutativity, only `(1, 1)` (or representations `ρ₁, ρ₂ : Aˣ →* B` below)
collapses `(u₁ * u₂) ^ k = u₁ ^ k * u₂ ^ k` without commuting `u₁, u₂`. -/
def IsBimoduleModularForm {A : Type*} [Ring A] [StarRing A]
    (k₁ k₂ : ℕ) (F : A → A) : Prop :=
  ∀ (g : Sp2 A) (Z : A) (u : Aˣ), Sp2.j g Z = u →
    F (Sp2.mobius g Z u) =
      (Sp2.j g Z) ^ k₁ * F Z * (star Z * star g.c + star g.d) ^ k₂

/-- Composition covariance law for `IsBimoduleModularForm`, reusing
`OperatorModularForms.Sp2.bimodule_covariance_mul`. -/
theorem bimodule_modular_form_mul {A : Type*} [Ring A] [StarRing A]
    {k₁ k₂ : ℕ} {F : A → A} (hF : IsBimoduleModularForm k₁ k₂ F)
    (g₁ g₂ : Sp2 A) (Z : A) (u₂ u₁ : Aˣ)
    (hu₂ : Sp2.j g₂ Z = u₂) (hu₁ : Sp2.j g₁ (Sp2.mobius g₂ Z u₂) = u₁) :
    F (Sp2.mobius (g₁ * g₂) Z (u₁ * u₂)) =
      (Sp2.j g₁ (Sp2.mobius g₂ Z u₂)) ^ k₁ * (Sp2.j g₂ Z) ^ k₁ * F Z *
        (star Z * star g₂.c + star g₂.d) ^ k₂ *
        (star (Sp2.mobius g₂ Z u₂) * star g₁.c + star g₁.d) ^ k₂ := by
  have h1 : F (Sp2.mobius g₁ (Sp2.mobius g₂ Z u₂) u₁) =
      (u₁ : A) ^ k₁ * F (Sp2.mobius g₂ Z u₂) * star (u₁ : A) ^ k₂ := by
    rw [hF g₁ (Sp2.mobius g₂ Z u₂) u₁ hu₁, hu₁, ← star_sp2_j_eq, hu₁]
  have h2 : F (Sp2.mobius g₂ Z u₂) = (u₂ : A) ^ k₁ * F Z * star (u₂ : A) ^ k₂ := by
    rw [hF g₂ Z u₂ hu₂, hu₂, ← star_sp2_j_eq, hu₂]
  have hCov := (Sp2.bimodule_covariance_mul F k₁ k₂ g₁ g₂ Z u₂ u₁ hu₂ hu₁ h2 h1).1
  rw [hCov, ← hu₁, ← hu₂, ← star_sp2_j_eq g₂ Z, ← star_sp2_j_eq g₁ (Sp2.mobius g₂ Z u₂)]

/-- Verbatim `(1, 1)` group-action cocycle law in full noncommutativity:
because `k₁ = k₂ = 1` and `star` reverses multiplication,
`F((g₁ * g₂) · Z) = j(g₁ * g₂, Z) * F Z * star (j(g₁ * g₂, Z))` holds without
any commutation hypothesis on `j(g₁, g₂ · Z)` and `j(g₂, Z)`. -/
theorem bimodule_modular_form_one_one_cocycle {A : Type*} [Ring A] [StarRing A]
    {F : A → A} (hF : IsBimoduleModularForm 1 1 F)
    (g₁ g₂ : Sp2 A) (Z : A) (u₂ u₁ : Aˣ)
    (hu₂ : Sp2.j g₂ Z = u₂) (hu₁ : Sp2.j g₁ (Sp2.mobius g₂ Z u₂) = u₁) :
    F (Sp2.mobius (g₁ * g₂) Z (u₁ * u₂)) =
      Sp2.j (g₁ * g₂) Z * F Z * star (Sp2.j (g₁ * g₂) Z) := by
  have hMul := bimodule_modular_form_mul hF g₁ g₂ Z u₂ u₁ hu₂ hu₁
  have hCocycle := Sp2.automorphyCocycle_mul g₁ g₂ Z u₂ u₁ hu₂ hu₁
  rw [pow_one, pow_one, pow_one, pow_one, ← star_sp2_j_eq g₂ Z,
    ← star_sp2_j_eq g₁ (Sp2.mobius g₂ Z u₂), hu₁, hu₂] at hMul
  rw [hCocycle, Units.val_mul, star_mul]
  simpa [mul_assoc] using hMul

/-- Commuting-slice raw-power cocycle corollary for `k₁, k₂ ≥ 2`: when the two
automorphy factors commute, `bimodule_modular_form_mul` collapses to
`(j(g₁ * g₂, Z))^k₁ * F Z * (star (j(g₁ * g₂, Z)))^k₂`. -/
theorem bimodule_modular_form_comm_cocycle {A : Type*} [Ring A] [StarRing A]
    {k₁ k₂ : ℕ} {F : A → A} (hF : IsBimoduleModularForm k₁ k₂ F)
    (g₁ g₂ : Sp2 A) (Z : A) (u₂ u₁ : Aˣ)
    (hu₂ : Sp2.j g₂ Z = u₂) (hu₁ : Sp2.j g₁ (Sp2.mobius g₂ Z u₂) = u₁)
    (hComm : Commute (u₁ : A) (u₂ : A)) :
    F (Sp2.mobius (g₁ * g₂) Z (u₁ * u₂)) =
      (Sp2.j (g₁ * g₂) Z) ^ k₁ * F Z * (star (Sp2.j (g₁ * g₂) Z)) ^ k₂ := by
  have hMul := bimodule_modular_form_mul hF g₁ g₂ Z u₂ u₁ hu₂ hu₁
  have hCocycle := Sp2.automorphyCocycle_mul g₁ g₂ Z u₂ u₁ hu₂ hu₁
  have hCommStar : Commute (star (u₂ : A)) (star (u₁ : A)) := by
    change star (u₂ : A) * star (u₁ : A) = star (u₁ : A) * star (u₂ : A)
    rw [← star_mul, ← star_mul, hComm.eq]
  rw [← star_sp2_j_eq g₂ Z, ← star_sp2_j_eq g₁ (Sp2.mobius g₂ Z u₂), hu₁, hu₂] at hMul
  rw [hCocycle, Units.val_mul, star_mul, hComm.mul_pow, hCommStar.mul_pow]
  simpa [mul_assoc] using hMul

/-- General noncommutative `(ρ₁, ρ₂)`-representation bimodule modular form
where `ρ₁, ρ₂ : Aˣ →* B` are multiplicative group homomorphisms into a `*`-ring `B`
(`F(g · Z) = ρ₁(u) * F(Z) * star (ρ₂(u))`). -/
def IsBimoduleRepModularForm {A B : Type*} [Ring A] [StarRing A] [Ring B] [StarRing B]
    (ρ₁ ρ₂ : Aˣ →* B) (F : A → B) : Prop :=
  ∀ (g : Sp2 A) (Z : A) (u : Aˣ), Sp2.j g Z = u →
    F (Sp2.mobius g Z u) = ρ₁ u * F Z * star (ρ₂ u)

/-- Exact noncommutative group-action cocycle law for any multiplicative
representations `ρ₁, ρ₂ : Aˣ →* B` without commuting hypotheses. -/
theorem bimodule_rep_modular_form_mul {A B : Type*} [Ring A] [StarRing A] [Ring B] [StarRing B]
    {ρ₁ ρ₂ : Aˣ →* B} {F : A → B} (hF : IsBimoduleRepModularForm ρ₁ ρ₂ F)
    (g₁ g₂ : Sp2 A) (Z : A) (u₂ u₁ : Aˣ)
    (hu₂ : Sp2.j g₂ Z = u₂) (hu₁ : Sp2.j g₁ (Sp2.mobius g₂ Z u₂) = u₁) :
    F (Sp2.mobius (g₁ * g₂) Z (u₁ * u₂)) =
      ρ₁ (u₁ * u₂) * F Z * star (ρ₂ (u₁ * u₂)) := by
  rw [← Sp2.mobius_mul g₁ g₂ Z u₂ u₁ hu₂]
  rw [hF g₁ (Sp2.mobius g₂ Z u₂) u₁ hu₁, hF g₂ Z u₂ hu₂]
  rw [map_mul ρ₁ u₁ u₂, map_mul ρ₂ u₁ u₂, star_mul]
  noncomm_ring

/-- Scalar determinant power character `u ↦ (det u)^k • 1` on `Matrix n n ℂ`
as a multiplicative `MonoidHom`, giving a noncommutative `(k₁, k₂)` representation. -/
def detPowerRepHom (n : Type*) [Fintype n] [DecidableEq n] (k : ℕ) :
    (Matrix n n ℂ)ˣ →* Matrix n n ℂ where
  toFun u := ((u : Matrix n n ℂ).det ^ k) • (1 : Matrix n n ℂ)
  map_one' := by simp
  map_mul' u v := by
    rw [Units.val_mul, Matrix.det_mul, mul_pow, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm, mul_one, smul_smul]

/-- Every `(1, 1)` raw bimodule modular form is a `(Units.coeHom A, Units.coeHom A)`
representation bimodule modular form. -/
theorem is_bimodule_rep_modular_form_of_one_one {A : Type*} [Ring A] [StarRing A]
    {F : A → A} (hF : IsBimoduleModularForm 1 1 F) :
    IsBimoduleRepModularForm (Units.coeHom A) (Units.coeHom A) F := by
  intro g Z u hu
  have h := hF g Z u hu
  rw [pow_one, pow_one, ← star_sp2_j_eq, hu] at h
  exact h

/-- Product of a purely left `(k₁, 0)` form and a purely right `(0, k₂)` form is a `(k₁, k₂)`
bimodule modular form. -/
theorem bimodule_modular_form_left_right_mul {A : Type*} [Ring A] [StarRing A]
    {k₁ k₂ : ℕ} {F G : A → A}
    (hF : IsBimoduleModularForm k₁ 0 F) (hG : IsBimoduleModularForm 0 k₂ G) :
    IsBimoduleModularForm k₁ k₂ (fun Z => F Z * G Z) := by
  intro g Z u hu
  dsimp only
  rw [hF g Z u hu, hG g Z u hu]
  simp only [pow_zero, mul_one, one_mul, mul_assoc]

/-- Concrete `(1, 1)` noncommutative bimodule modular form `Z ↦ (opIm Z)⁻¹` on
`Matrix n n ℂ`. -/
theorem op_im_inv_is_bimodule_modular_form {n : Type*} [Fintype n] [DecidableEq n] :
    IsBimoduleModularForm 1 1 (fun Z : Matrix n n ℂ => (opIm Z)⁻¹) := by
  intro g Z u hu
  dsimp only
  have hIm : opIm (Sp2.mobius g Z u) =
      star (↑u⁻¹ : Matrix n n ℂ) * opIm Z * (↑u⁻¹ : Matrix n n ℂ) :=
    im_mobius_eq g Z u hu
  rw [pow_one, pow_one, ← star_sp2_j_eq, hu, hIm]
  by_cases hUnit : IsUnit (opIm Z)
  · rcases hUnit with ⟨v, hv⟩
    let w : Matrix n n ℂ := (u : Matrix n n ℂ) * (↑v⁻¹ : Matrix n n ℂ) * star (u : Matrix n n ℂ)
    let w0 : Matrix n n ℂ :=
      star (↑u⁻¹ : Matrix n n ℂ) * (v : Matrix n n ℂ) * (↑u⁻¹ : Matrix n n ℂ)
    have hwL : w * w0 = 1 := by
      dsimp [w, w0]
      calc
        ((u : Matrix n n ℂ) * (↑v⁻¹ : Matrix n n ℂ) * star (u : Matrix n n ℂ)) *
            (star (↑u⁻¹ : Matrix n n ℂ) * (v : Matrix n n ℂ) * (↑u⁻¹ : Matrix n n ℂ))
            = (u : Matrix n n ℂ) * (↑v⁻¹ : Matrix n n ℂ) *
                (star (u : Matrix n n ℂ) * star (↑u⁻¹ : Matrix n n ℂ)) *
                (v : Matrix n n ℂ) * (↑u⁻¹ : Matrix n n ℂ) := by noncomm_ring
        _ = (u : Matrix n n ℂ) * ((↑v⁻¹ : Matrix n n ℂ) * (v : Matrix n n ℂ)) *
              (↑u⁻¹ : Matrix n n ℂ) := by
              rw [← star_mul, Units.inv_mul, star_one, mul_one]
              simp only [mul_assoc]
        _ = (u : Matrix n n ℂ) * (↑u⁻¹ : Matrix n n ℂ) := by rw [Units.inv_mul, mul_one]
        _ = 1 := Units.mul_inv u
    have hwR : w0 * w = 1 := by
      dsimp [w, w0]
      calc
        (star (↑u⁻¹ : Matrix n n ℂ) * (v : Matrix n n ℂ) * (↑u⁻¹ : Matrix n n ℂ)) *
            ((u : Matrix n n ℂ) * (↑v⁻¹ : Matrix n n ℂ) * star (u : Matrix n n ℂ))
            = star (↑u⁻¹ : Matrix n n ℂ) * (v : Matrix n n ℂ) *
                ((↑u⁻¹ : Matrix n n ℂ) * (u : Matrix n n ℂ)) *
                (↑v⁻¹ : Matrix n n ℂ) * star (u : Matrix n n ℂ) := by noncomm_ring
        _ = star (↑u⁻¹ : Matrix n n ℂ) * ((v : Matrix n n ℂ) * (↑v⁻¹ : Matrix n n ℂ)) *
              star (u : Matrix n n ℂ) := by
              rw [Units.inv_mul, mul_one]
              simp only [mul_assoc]
        _ = star (↑u⁻¹ : Matrix n n ℂ) * star (u : Matrix n n ℂ) := by
              rw [Units.mul_inv, mul_one]
        _ = 1 := by rw [← star_mul, Units.mul_inv, star_one]
    let wUnit : (Matrix n n ℂ)ˣ := ⟨w0, w, hwR, hwL⟩
    have hLHS : (star (↑u⁻¹ : Matrix n n ℂ) * opIm Z * (↑u⁻¹ : Matrix n n ℂ))⁻¹ = w := by
      rw [← hv]
      change (wUnit : Matrix n n ℂ)⁻¹ = (↑wUnit⁻¹ : Matrix n n ℂ)
      rw [Matrix.nonsing_inv_eq_ringInverse, Ring.inverse_unit]
    have hRHS : (opIm Z)⁻¹ = (↑v⁻¹ : Matrix n n ℂ) := by
      rw [← hv, Matrix.nonsing_inv_eq_ringInverse, Ring.inverse_unit]
    rw [hLHS, hRHS]
  · have hNotUnit : ¬ IsUnit (star (↑u⁻¹ : Matrix n n ℂ) * opIm Z * (↑u⁻¹ : Matrix n n ℂ)) := by
      intro hW
      rcases hW with ⟨w, hw⟩
      have hInv : opIm Z = star (u : Matrix n n ℂ) * (w : Matrix n n ℂ) * (u : Matrix n n ℂ) := by
        rw [hw]
        calc
          opIm Z = 1 * opIm Z * 1 := by rw [one_mul, mul_one]
          _ = (star (u : Matrix n n ℂ) * star (↑u⁻¹ : Matrix n n ℂ)) * opIm Z *
                ((↑u⁻¹ : Matrix n n ℂ) * (u : Matrix n n ℂ)) := by
                simp only [← star_mul, Units.inv_mul, star_one]
          _ = star (u : Matrix n n ℂ) *
                (star (↑u⁻¹ : Matrix n n ℂ) * opIm Z * (↑u⁻¹ : Matrix n n ℂ)) *
                (u : Matrix n n ℂ) := by noncomm_ring
      have hStarU : IsUnit (star (u : Matrix n n ℂ)) := by
        refine ⟨⟨star (u : Matrix n n ℂ), star (↑u⁻¹ : Matrix n n ℂ), ?_, ?_⟩, rfl⟩
        · rw [← star_mul, Units.inv_mul, star_one]
        · rw [← star_mul, Units.mul_inv, star_one]
      exact hUnit (hInv ▸ (hStarU.mul w.isUnit).mul u.isUnit)
    rw [Matrix.nonsing_inv_eq_ringInverse, Matrix.nonsing_inv_eq_ringInverse,
      Ring.inverse_non_unit _ hNotUnit, Ring.inverse_non_unit _ hUnit, mul_zero, zero_mul]

/-- Explicit `2 × 2` specialization of `op_im_inv_is_bimodule_modular_form`. -/
theorem op_im_inv_mat2_is_bimodule_modular_form :
    IsBimoduleModularForm 1 1 (fun Z : Matrix (Fin 2) (Fin 2) ℂ => (opIm Z)⁻¹) :=
  op_im_inv_is_bimodule_modular_form

end BimoduleModularForms

section NoncommutativityWitnesses

local notation "Mat2" => Matrix (Fin 2) (Fin 2) ℂ

private def witnessZ1 : Mat2 :=
  !![Complex.I, 0; 0, 2 * Complex.I]

private def witnessZ2 : Mat2 :=
  !![2 * Complex.I, Complex.I; Complex.I, 2 * Complex.I]

private lemma witnessZ1_strict_pos_im : IsStrictPosIm witnessZ1 := by
  refine ⟨1, zero_lt_one, ?_⟩
  let R : Mat2 := !![0, 0; 0, 1]
  have hDiff : opIm witnessZ1 - algebraMap ℝ Mat2 1 = star R * R := by
    unfold opIm opKernel witnessZ1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [R, Matrix.star_apply, Matrix.mul_apply, Fin.sum_univ_two,
        Algebra.algebraMap_eq_smul_one] <;> norm_num [Complex.ext_iff]
  exact sub_nonneg.mp (hDiff ▸ star_mul_self_nonneg R)

private lemma witnessZ2_strict_pos_im : IsStrictPosIm witnessZ2 := by
  refine ⟨1, zero_lt_one, ?_⟩
  let R : Mat2 := !![1, 1; 0, 0]
  have hDiff : opIm witnessZ2 - algebraMap ℝ Mat2 1 = star R * R := by
    unfold opIm opKernel witnessZ2
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [R, Matrix.star_apply, Matrix.mul_apply, Fin.sum_univ_two,
        Algebra.algebraMap_eq_smul_one] <;> norm_num [Complex.ext_iff]
  exact sub_nonneg.mp (hDiff ▸ star_mul_self_nonneg R)

/-- Explicit Trap T16 non-commutativity witnesses inside
`OperatorSiegelDomain (Matrix (Fin 2) (Fin 2) ℂ)`: two strict Siegel-domain
elements whose products and imaginary-part products both fail to commute. -/
theorem operator_siegel_domain_mat2_noncomm_witness :
    ∃ Z₁ Z₂ : OperatorSiegelDomain Mat2,
      Z₁.1 * Z₂.1 ≠ Z₂.1 * Z₁.1 ∧ opIm Z₁.1 * opIm Z₂.1 ≠ opIm Z₂.1 * opIm Z₁.1 := by
  refine ⟨⟨witnessZ1, witnessZ1_strict_pos_im⟩, ⟨witnessZ2, witnessZ2_strict_pos_im⟩, ?_, ?_⟩
  · intro hEq
    have h01 := congrArg (fun M : Mat2 => M 0 1) hEq
    simp [witnessZ1, witnessZ2, Matrix.mul_apply, Fin.sum_univ_two] at h01
    have hRe := congrArg Complex.re h01
    norm_num at hRe
  · intro hEq
    have h01 := congrArg (fun M : Mat2 => M 0 1) hEq
    unfold opIm opKernel witnessZ1 witnessZ2 at h01
    simp [Matrix.star_apply, Matrix.mul_apply, Fin.sum_univ_two] at h01
    norm_num [Complex.ext_iff] at h01

end NoncommutativityWitnesses

end InfoGeometry.PureMath.OperatorSiegelLogCocycle
