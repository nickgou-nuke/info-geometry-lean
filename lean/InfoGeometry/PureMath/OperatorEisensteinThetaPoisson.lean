/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Summable
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import InfoGeometry.PureMath.OperatorSiegelLogCocycle
import InfoGeometry.PureMath.OperatorQuasiModularDerivations
import InfoGeometry.PureMath.InvolutiveDescentUnimodularLattice
import InfoGeometry.Modular.SiegelModularFormsBridge

/-!
# Operator Eisenstein Series, Fréchet Hochschild Cocycles, Narain Theta, and Poisson Summation

Pure-mathematics formalization of analytic lattice sums on associative `C*`-algebras
and matrix spaces:

1. **Convergent Operator Eisenstein Series `E_{2k}(D)`**:
   Quantitative norm bound `‖(m • D + n • 1)⁻¹‖ ≤ C / max |m| |n|` from `IsStrictPosIm D`,
   summability for `k ≥ 2`, and `SL(2, ℤ)` modularity via `SpecialLinearGroup.SL2Z_generators`,
   specialized to `Matrix (Fin d) (Fin d) ℂ` and `H →L[ℂ] H`.
2. **Fréchet Derivatives & Hochschild 1-Cocycle Bridge**:
   `HasFDerivAt (opEisenstein k) (opEisensteinFDeriv k D) D` via `hasFDerivAt_ringInverse` and
   `hasFDerivAt_tsum_of_isPreconnected`, commuting simplification, and exact bridge to
   `hochschildD1`, `twistedHochschildD1`, and `bimoduleHochschildCocycle`.
3. **Operator Narain–Siegel Theta Series `Θ_{Γ^{d,d}}(Z; D)`**:
   Unconditional convergence for `(opIm Z).PosDef`, `SplitOrthogonalZ d` equivariance,
   even-shift translation invariance (`Z ↦ Z + 2 • 1` and `Z ↦ Z + standardHyperbolicGram d`),
   and operator-valued kernel lift.
4. **Operator Poisson Summation & Gaussian `S`-Inversion**:
   Multivariate matrix Poisson summation from `Real.tsum_eq_tsum_fourier` and
   `SchwartzMap.tsum_eq_tsum_fourier`, and Gaussian `S`-inversion on symmetric `Zᵀ = Z`.
5. **Trap T16 Non-Commutativity Witnesses** on `Matrix (Fin 2) (Fin 2) ℂ`.
-/

set_option autoImplicit false

noncomputable section

open scoped BigOperators CStarAlgebra Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder
open scoped FourierTransform SchwartzMap
open InfoGeometry.Algebraic.OperatorModularForms
open InfoGeometry.OperatorAlgebra.OperatorSiegelHomogeneousSpace
open InfoGeometry.PureMath.OperatorSiegelLogCocycle
open InfoGeometry.PureMath.OperatorQuasiModularDerivations
open InfoGeometry.PureMath.InvolutiveDescentUnimodularLattice
open InfoGeometry.Modular.SiegelModularFormsBridge
open InfoGeometry.Noncommutative.HochschildBarAndCyclicAlgebra

namespace InfoGeometry.PureMath.OperatorEisensteinThetaPoisson

section OperatorEisenstein

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Linear lattice combination `(m : ℂ) • D + (n : ℂ) • 1` in `A`. -/
def opEisLinear (D : A) (m n : ℤ) : A :=
  (m : ℂ) • D + (n : ℂ) • (1 : A)

/-- Uniform constant bounding `‖(m • D + n • 1)⁻¹‖ * max |m| |n|` when
`algebraMap ℝ A ε ≤ opIm D` and `‖D‖ ≤ M`. -/
def opEisBoundConst (ε M : ℝ) : ℝ :=
  max 2 (2 * (M + 1) / ε)

lemma op_eis_bound_const_pos {ε M : ℝ} : 0 < opEisBoundConst ε M :=
  lt_of_lt_of_le (by norm_num) (le_max_left _ _)

private lemma star_mul_self_lower_of_isStrictPosIm (T : A) {ε : ℝ} (hε : 0 < ε)
    (hPos : algebraMap ℝ A ε ≤ opIm T) :
    algebraMap ℝ A (ε ^ 2) ≤ T * star T := by
  by_cases hTriv : Subsingleton A
  · rw [Subsingleton.elim (algebraMap ℝ A (ε ^ 2)) (T * star T)]
  · have : Nontrivial A := not_subsingleton_iff_nontrivial.mp hTriv
    have hLower : algebraMap ℝ A (ε ^ 2) ≤ (2 * ε) • opIm T - (ε ^ 2) • (1 : A) := by
      have hScaled : (2 * ε) • algebraMap ℝ A ε ≤ (2 * ε) • opIm T :=
        smul_le_smul_of_nonneg_left hPos (mul_nonneg zero_le_two hε.le)
      rw [Algebra.algebraMap_eq_smul_one, smul_smul] at hScaled
      rw [Algebra.algebraMap_eq_smul_one]
      have hDiff : (ε ^ 2) • (1 : A) = (2 * ε * ε) • (1 : A) - (ε ^ 2) • (1 : A) := by
        rw [← sub_smul]
        congr 1
        ring
      conv_lhs => rw [hDiff]
      exact sub_le_sub_right hScaled ((ε ^ 2) • (1 : A))
    have hShift :
        T * star T =
          (T - (ε * Complex.I : ℂ) • (1 : A)) * star (T - (ε * Complex.I : ℂ) • (1 : A)) +
            (2 * ε) • opIm T - (ε ^ 2) • (1 : A) := by
      let z : ℂ := (ε : ℂ) * Complex.I
      have hStarShift : star (T - z • (1 : A)) = star T + z • (1 : A) := by
        rw [star_sub, star_smul, star_one, Complex.star_def]
        simp only [z, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_smul,
          sub_neg_eq_add]
      have hTwoI : (2 * Complex.I : ℂ) • opIm T = T - star T := by
        unfold opIm opKernel
        rw [smul_smul, show (2 * Complex.I : ℂ) * -(Complex.I / 2 : ℂ) = 1 by
          calc
            (2 * Complex.I : ℂ) * -(Complex.I / 2 : ℂ) = -(Complex.I * Complex.I) := by ring
            _ = 1 := by simp]
        exact one_smul ℂ (T - star T)
      have hImag : z • (T - star T) = -((2 * ε : ℝ) • opIm T) := by
        rw [← hTwoI, smul_smul,
          show z * (2 * Complex.I) = ((-(2 * ε) : ℝ) : ℂ) by
            dsimp [z]
            push_cast
            calc
              (ε : ℂ) * Complex.I * (2 * Complex.I) =
                  2 * (ε : ℂ) * (Complex.I * Complex.I) := by ring
              _ = -(2 * (ε : ℂ)) := by simp,
          Complex.coe_smul, neg_smul]
      have hSq : z * z = ((-(ε ^ 2) : ℝ) : ℂ) := by
        dsimp [z]
        push_cast
        calc
          ((ε : ℂ) * Complex.I) * ((ε : ℂ) * Complex.I) =
              (ε : ℂ) ^ 2 * (Complex.I * Complex.I) := by ring
          _ = -((ε : ℂ) ^ 2) := by simp
      have hExpand :
          (T - z • (1 : A)) * star (T - z • (1 : A)) =
            T * star T + z • (T - star T) - (z * z) • (1 : A) := by
        rw [hStarShift, sub_mul, mul_add, mul_add, Algebra.smul_mul_assoc,
          Algebra.mul_smul_comm, Algebra.smul_mul_assoc, one_mul, mul_one, one_mul,
          smul_smul, smul_sub]
        abel
      rw [hImag, hSq, Complex.coe_smul, neg_smul] at hExpand
      have hExpand' :
          (T - (ε * Complex.I : ℂ) • (1 : A)) * star (T - (ε * Complex.I : ℂ) • (1 : A)) =
            T * star T - (2 * ε) • opIm T + (ε ^ 2) • (1 : A) := by
        simpa [z, sub_eq_add_neg] using hExpand
      rw [hExpand']
      abel
    rw [hShift]
    have h0 : (0 : A) ≤
        (T - (ε * Complex.I : ℂ) • (1 : A)) * star (T - (ε * Complex.I : ℂ) • (1 : A)) :=
      mul_star_self_nonneg _
    exact hLower.trans (by rw [add_sub_assoc]; exact le_add_of_nonneg_left h0)

/-- Quantitative inverse norm bound for any `T` with `algebraMap ℝ A ε ≤ opIm T` (`ε > 0`). -/
theorem inv_norm_le_of_op_im_ge (T : A) {ε : ℝ} (hε : 0 < ε)
    (hPos : algebraMap ℝ A ε ≤ opIm T) :
    IsUnit T ∧ ‖Ring.inverse T‖ ≤ 1 / ε := by
  have hUnit : IsUnit T := is_strict_pos_im_is_unit T ⟨ε, hε, hPos⟩
  refine ⟨hUnit, ?_⟩
  by_cases hTriv : Subsingleton A
  · rw [Subsingleton.elim (Ring.inverse T) 0, norm_zero]
    positivity
  · have : Nontrivial A := not_subsingleton_iff_nontrivial.mp hTriv
    rcases hUnit with ⟨u, rfl⟩
    rw [Ring.inverse_unit]
    have hGe := star_mul_self_lower_of_isStrictPosIm (u : A) hε hPos
    let a : Aˣ :=
      { val := algebraMap ℝ A (ε ^ 2)
        inv := algebraMap ℝ A ((ε ^ 2)⁻¹)
        val_inv := by rw [← map_mul, mul_inv_cancel₀ (sq_pos_of_pos hε).ne', map_one]
        inv_val := by rw [← map_mul, inv_mul_cancel₀ (sq_pos_of_pos hε).ne', map_one] }
    let b : Aˣ := u * star u
    have ha0 : (0 : A) ≤ (a : A) := by
      change (0 : A) ≤ algebraMap ℝ A (ε ^ 2)
      rw [Algebra.algebraMap_eq_smul_one]
      exact smul_nonneg (sq_nonneg ε) (zero_le_one : (0 : A) ≤ 1)
    have hInvLe : (↑b⁻¹ : A) ≤ (↑a⁻¹ : A) := CStarAlgebra.inv_le_inv ha0 hGe
    have hbInv : (↑b⁻¹ : A) = star (↑u⁻¹ : A) * (↑u⁻¹ : A) := by
      have hStarInv : (↑((star u)⁻¹ : Aˣ) : A) = star (↑u⁻¹ : A) := by
        have hMul : (star u : Aˣ) *
            ⟨star (↑u⁻¹ : A), star (u : A),
              by rw [← star_mul]; simp,
              by rw [← star_mul]; simp⟩ = 1 := by
          ext
          rw [Units.val_mul, Units.coe_star, ← star_mul]
          simp
        exact congrArg Units.val (inv_eq_of_mul_eq_one_right hMul)
      change ((u * star u)⁻¹ : Aˣ).val = star (↑u⁻¹ : A) * (↑u⁻¹ : A)
      rw [mul_inv_rev, Units.val_mul, hStarInv]
    have haInv : (↑a⁻¹ : A) = algebraMap ℝ A ((ε ^ 2)⁻¹) := rfl
    have hNonneg : (0 : A) ≤ (↑b⁻¹ : A) := by
      rw [hbInv]
      exact star_mul_self_nonneg _
    have hNormSq : ‖(↑u⁻¹ : A)‖ ^ 2 ≤ (ε ^ 2)⁻¹ := by
      rw [sq, ← CStarRing.norm_star_mul_self, ← hbInv]
      calc
        ‖(↑b⁻¹ : A)‖ ≤ ‖(↑a⁻¹ : A)‖ := CStarAlgebra.norm_le_norm_of_le_of_nonneg hInvLe hNonneg
        _ = ‖((ε ^ 2)⁻¹ : ℝ) • (1 : A)‖ := by
              rw [haInv, Algebra.algebraMap_eq_smul_one]
        _ = (ε ^ 2)⁻¹ := by
              rw [norm_smul, norm_one, mul_one, Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg ε))]
    have hNormSq' : ‖(↑u⁻¹ : A)‖ ^ 2 ≤ (1 / ε) ^ 2 := by
      simpa [one_div, inv_pow] using hNormSq
    nlinarith [norm_nonneg (↑u⁻¹ : A), div_pos one_pos hε]

omit [PartialOrder A] [StarOrderedRing A] in
private lemma opIm_real_smul_add_real_one (D : A) (c d : ℝ) :
    opIm ((c : ℂ) • D + (d : ℂ) • (1 : A)) = c • opIm D := by
  unfold opIm opKernel
  rw [star_add, star_smul, star_smul, star_one, Complex.star_def,
    Complex.conj_ofReal, Complex.conj_ofReal]
  have hsub :
      ((c : ℂ) • D + (d : ℂ) • (1 : A)) - ((c : ℂ) • star D + (d : ℂ) • (1 : A)) =
        (c : ℂ) • (D - star D) := by
    rw [smul_sub]
    abel
  rw [hsub, smul_comm (-(Complex.I / 2 : ℂ)) (c : ℂ) (D - star D), ← Complex.coe_smul]

/-- Quantitative invertibility and norm bound for `(m • D + n • 1)⁻¹`:
if `algebraMap ℝ A ε ≤ opIm D` (`0 < ε`) and `‖D‖ ≤ M`, then for all nonzero `p : Fin 2 → ℤ`,
`opEisLinear D (p 0) (p 1)` is a unit and
`‖Ring.inverse (opEisLinear D (p 0) (p 1))‖ ≤ opEisBoundConst ε M / ‖p‖`. -/
theorem op_eis_linear_is_unit_and_norm_bound (D : A) {ε M : ℝ} (hε : 0 < ε) (hM : ‖D‖ ≤ M)
    (hPos : algebraMap ℝ A ε ≤ opIm D) {p : Fin 2 → ℤ} (hp : p ≠ 0) :
    IsUnit (opEisLinear D (p 0) (p 1)) ∧
      ‖Ring.inverse (opEisLinear D (p 0) (p 1))‖ ≤ opEisBoundConst ε M / ‖p‖ := by
  have hpNormPos : 0 < ‖p‖ := norm_pos_iff.mpr hp
  have hpNormNe : ‖p‖ ≠ 0 := hpNormPos.ne'
  have hM0 : 0 ≤ M := (norm_nonneg D).trans hM
  let c : ℝ := (p 0 : ℝ) / ‖p‖
  let d : ℝ := (p 1 : ℝ) / ‖p‖
  let S : A := (c : ℂ) • D + (d : ℂ) • (1 : A)
  have hScaled : opEisLinear D (p 0) (p 1) = (‖p‖ : ℂ) • S := by
    unfold opEisLinear
    dsimp [S]
    rw [smul_add, smul_smul, smul_smul]
    have h0 : (‖p‖ * c : ℝ) = (p 0 : ℝ) := mul_div_cancel₀ _ hpNormNe
    have h1 : (‖p‖ * d : ℝ) = (p 1 : ℝ) := mul_div_cancel₀ _ hpNormNe
    rw [h0, h1, ← Complex.coe_smul (p 0 : ℝ) D, ← Complex.coe_smul (p 1 : ℝ) (1 : A),
      Complex.ofReal_intCast, Complex.ofReal_intCast]
  have hcd_cases : c ^ 2 = 1 ∨ d ^ 2 = 1 := by
    have hmax := EisensteinSeries.div_max_sq_ge_one p hp
    have hle1 : ∀ k : ℤ, (k : ℝ) ^ 2 ≤ ‖p‖ ^ 2 → ((k : ℝ) / ‖p‖) ^ 2 ≤ 1 := by
      intro k hk
      rw [div_pow, div_le_one (sq_pos_of_pos hpNormPos)]
      exact hk
    have hpEta : ![p 0, p 1] = p := List.ofFn_inj.mp rfl
    have hk0 : |(p 0 : ℝ)| ≤ ‖p‖ := by
      simpa [hpEta] using EisensteinSeries.abs_le_left_of_norm (p 1) (p 0)
    have hk1 : |(p 1 : ℝ)| ≤ ‖p‖ := by
      simpa [hpEta] using EisensteinSeries.abs_le_right_of_norm (p 1) (p 0)
    have hsq0 : ((p 0 : ℝ) / ‖p‖) ^ 2 ≤ 1 :=
      hle1 (p 0) (by rw [← sq_abs (p 0 : ℝ)]; exact pow_le_pow_left₀ (abs_nonneg _) hk0 2)
    have hsq1 : ((p 1 : ℝ) / ‖p‖) ^ 2 ≤ 1 :=
      hle1 (p 1) (by rw [← sq_abs (p 1 : ℝ)]; exact pow_le_pow_left₀ (abs_nonneg _) hk1 2)
    rcases hmax with h0 | h1
    · exact Or.inl (le_antisymm hsq0 h0)
    · exact Or.inr (le_antisymm hsq1 h1)
  let c0 : ℝ := 1 / (2 * (M + 1))
  have hc0Pos : 0 < c0 := by positivity
  have hc0LeHalf : c0 ≤ 1 / 2 := by
    dsimp [c0]
    rw [one_div, one_div, inv_le_inv₀ (by positivity) (by norm_num)]
    linarith
  have hS_bound : IsUnit S ∧ ‖Ring.inverse S‖ ≤ opEisBoundConst ε M := by
    by_cases hcLarge : c0 ≤ |c|
    · let σ : ℝ := if 0 ≤ c then 1 else -1
      have hσSq : σ ^ 2 = 1 := by by_cases h : 0 ≤ c <;> simp [σ, h]
      have hσMul : σ * c = |c| := by
        by_cases h : 0 ≤ c
        · simp [σ, h, abs_of_nonneg h]
        · simp [σ, h, abs_of_neg (lt_of_not_ge h)]
      let T : A := (σ : ℂ) • S
      have hTOpIm : opIm T = |c| • opIm D := by
        have hSIm : opIm S = c • opIm D := opIm_real_smul_add_real_one D c d
        by_cases h : 0 ≤ c
        · have hT1 : T = S := by simp [T, σ, h]
          rw [hT1, hSIm, abs_of_nonneg h]
        · have hT1 : T = -S := by simp [T, σ, h]
          have hNegIm : opIm (-S) = -opIm S := by
            unfold opIm opKernel
            rw [star_neg, neg_sub_neg, ← neg_sub, smul_neg]
          rw [hT1, hNegIm, hSIm, abs_of_neg (lt_of_not_ge h), neg_smul]
      have hc0ε : 0 < c0 * ε := mul_pos hc0Pos hε
      have hTPos : algebraMap ℝ A (c0 * ε) ≤ opIm T := by
        rw [hTOpIm]
        calc
          algebraMap ℝ A (c0 * ε) = c0 • algebraMap ℝ A ε := by
            rw [map_mul, ← Algebra.smul_def]
          _ ≤ |c| • algebraMap ℝ A ε := by
            by_cases hTriv : Subsingleton A
            · rw [Subsingleton.elim (c0 • algebraMap ℝ A ε) (|c| • algebraMap ℝ A ε)]
            · have : Nontrivial A := not_subsingleton_iff_nontrivial.mp hTriv
              exact smul_le_smul_of_nonneg_right hcLarge
                (by rw [Algebra.algebraMap_eq_smul_one]
                    exact smul_nonneg hε.le (zero_le_one : (0 : A) ≤ 1))
          _ ≤ |c| • opIm D := smul_le_smul_of_nonneg_left hPos (abs_nonneg c)
      obtain ⟨hTUnit, hTNorm⟩ := inv_norm_le_of_op_im_ge T hc0ε hTPos
      have hS_eq : S = (σ : ℂ) • T := by
        by_cases h : 0 ≤ c <;> simp [T, σ, h]
      rcases hTUnit with ⟨uT, huT⟩
      have hσC : (σ : ℂ) * (σ : ℂ) = 1 := by
        by_cases h : 0 ≤ c <;> simp [σ, h]
      let uS : Aˣ :=
        { val := (σ : ℂ) • (uT : A)
          inv := (σ : ℂ) • (↑uT⁻¹ : A)
          val_inv := by
            rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, hσC, one_smul,
              Units.mul_inv]
          inv_val := by
            rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, hσC, one_smul,
              Units.inv_mul] }
      have huS : S = (uS : A) := by
        rw [hS_eq, ← huT]
      have hSUnit : IsUnit S := ⟨uS, huS.symm⟩
      have hSInv : Ring.inverse S = (σ : ℂ) • Ring.inverse T := by
        rw [huS, Ring.inverse_unit, ← huT, Ring.inverse_unit]
        rfl
      have hNormS : ‖Ring.inverse S‖ ≤ opEisBoundConst ε M := by
        rw [hSInv, norm_smul, Complex.norm_real, Real.norm_eq_abs]
        have hAbsσ : |σ| = 1 := by by_cases h : 0 ≤ c <;> simp [σ, h]
        rw [hAbsσ, one_mul]
        calc
          ‖Ring.inverse T‖ ≤ 1 / (c0 * ε) := hTNorm
          _ = 2 * (M + 1) / ε := by
                dsimp [c0]
                field_simp [hε.ne']
          _ ≤ opEisBoundConst ε M := le_max_right _ _
      exact ⟨hSUnit, hNormS⟩
    · have hcLt : |c| < c0 := lt_of_not_ge hcLarge
      have hcSqLt : c ^ 2 < 1 := by
        have h1 : |c| < 1 := hcLt.trans_le (hc0LeHalf.trans (by norm_num))
        nlinarith [sq_abs c, abs_nonneg c]
      have hdSq : d ^ 2 = 1 := by
        rcases hcd_cases with h | h
        · linarith
        · exact h
      have hdAbs : |d| = 1 := by
        rcases sq_eq_one_iff.mp hdSq with h | h <;> simp [h]
      let t : A := -(((d * c : ℝ) : ℂ) • D)
      have htNorm : ‖t‖ < 1 / 2 := by
        dsimp [t]
        rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_mul, hdAbs, one_mul]
        by_cases hMzero : M = 0
        · have hD0 : ‖D‖ = 0 := le_antisymm (hM.trans_eq hMzero) (norm_nonneg D)
          rw [hD0, mul_zero]
          norm_num
        · calc
            |c| * ‖D‖ ≤ |c| * M := mul_le_mul_of_nonneg_left hM (abs_nonneg c)
            _ < c0 * M := mul_lt_mul_of_pos_right hcLt (lt_of_le_of_ne hM0 (Ne.symm hMzero))
            _ ≤ c0 * (M + 1) := mul_le_mul_of_nonneg_left (by linarith) hc0Pos.le
            _ = 1 / 2 := by dsimp [c0]; field_simp
      have htLt1 : ‖t‖ < 1 := htNorm.trans (by norm_num)
      have hS_eq : S = (d : ℂ) • (1 - t) := by
        have hdt : d • t = -(c • D) := by
          dsimp [t]
          rw [smul_neg, smul_smul, ← mul_assoc,
            show d * d = 1 by simpa [sq] using hdSq, one_mul]
        calc
          S = c • D + d • 1 := by simp [S, Complex.coe_smul]
          _ = d • 1 - d • t := by rw [hdt, sub_neg_eq_add, add_comm]
          _ = d • (1 - t) := (smul_sub d 1 t).symm
          _ = (d : ℂ) • (1 - t) := (Complex.coe_smul d (1 - t)).symm
      let u1 := Units.oneSub t htLt1
      let uS : Aˣ :=
        { val := (d : ℂ) • (u1 : A)
          inv := (d : ℂ) • (↑u1⁻¹ : A)
          val_inv := by
            rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
              ← Complex.ofReal_mul, ← sq, hdSq, Complex.ofReal_one, one_smul, Units.mul_inv]
          inv_val := by
            rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
              ← Complex.ofReal_mul, ← sq, hdSq, Complex.ofReal_one, one_smul, Units.inv_mul] }
      have hS_val : S = (uS : A) := by
        rw [hS_eq]
        rfl
      have hSUnit : IsUnit S := ⟨uS, hS_val.symm⟩
      have hNormS : ‖Ring.inverse S‖ ≤ opEisBoundConst ε M := by
        have hInvEq : Ring.inverse S = (d : ℂ) • Ring.inverse (1 - t) := by
          have hu1 : (1 - t) = (u1 : A) := rfl
          rw [hS_val, Ring.inverse_unit, hu1, Ring.inverse_unit]
          rfl
        rw [hInvEq, norm_smul, Complex.norm_real, Real.norm_eq_abs, hdAbs, one_mul,
          NormedRing.inverse_one_sub t htLt1]
        have hGeom : ‖(↑(Units.oneSub t htLt1)⁻¹ : A)‖ ≤ (1 - ‖t‖)⁻¹ := by
          change ‖∑' n : ℕ, t ^ n‖ ≤ (1 - ‖t‖)⁻¹
          have h0 := tsum_geometric_le_of_norm_lt_one t htLt1
          have h1 : ‖(1 : A)‖ ≤ 1 := by
            by_cases hTriv : Subsingleton A
            · rw [Subsingleton.elim (1 : A) 0, norm_zero]; norm_num
            · have : Nontrivial A := not_subsingleton_iff_nontrivial.mp hTriv
              rw [norm_one]
          linarith
        have hLe2 : (1 - ‖t‖)⁻¹ ≤ 2 := inv_le_of_inv_le₀ (by norm_num) (by linarith)
        exact hGeom.trans (hLe2.trans (le_max_left _ _))
      exact ⟨hSUnit, hNormS⟩
  rcases hS_bound with ⟨⟨uS, huS⟩, hNormS⟩
  have hpCUnit : IsUnit (‖p‖ : ℂ) := Ne.isUnit (by exact_mod_cast hpNormNe)
  let uP : Aˣ :=
    { val := (‖p‖ : ℂ) • (uS : A)
      inv := ((‖p‖⁻¹ : ℝ) : ℂ) • (↑uS⁻¹ : A)
      val_inv := by
        rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, ← Complex.ofReal_mul,
          mul_inv_cancel₀ hpNormNe, Complex.ofReal_one, one_smul, Units.mul_inv]
      inv_val := by
        rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, ← Complex.ofReal_mul,
          inv_mul_cancel₀ hpNormNe, Complex.ofReal_one, one_smul, Units.inv_mul] }
  have huP : opEisLinear D (p 0) (p 1) = (uP : A) := by
    rw [hScaled, ← huS]
  refine ⟨⟨uP, huP.symm⟩, ?_⟩
  rw [huP, Ring.inverse_unit]
  change ‖((‖p‖⁻¹ : ℝ) : ℂ) • (↑uS⁻¹ : A)‖ ≤ opEisBoundConst ε M / ‖p‖
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg p)),
    div_eq_mul_inv, mul_comm (opEisBoundConst ε M) (‖p‖⁻¹)]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (norm_nonneg p))
  rwa [← Ring.inverse_unit uS, huS]

/-- Summand `(m • D + n • 1) ^ (-2k)` of the operator Eisenstein series. -/
def opEisensteinTerm (k : ℕ) (D : A) (p : {p : Fin 2 → ℤ // p ≠ 0}) : A :=
  (Ring.inverse (opEisLinear D (p.1 0) (p.1 1))) ^ (2 * k)

/-- Convergent operator Eisenstein series `E_{2k}(D) = ∑' (m,n) ≠ (0,0), (m • D + n • 1)^(-2k)`. -/
def opEisenstein (k : ℕ) (D : A) : A :=
  ∑' p : {p : Fin 2 → ℤ // p ≠ 0}, opEisensteinTerm k D p

/-- Uniform norm summability of `opEisensteinTerm k D` on any ball where `opIm D ≥ ε • 1`
and `‖D‖ ≤ M`, for all `k ≥ 2`. -/
theorem summable_norm_op_eisenstein_of_bound (k : ℕ) (hk : 2 ≤ k) (D : A) {ε M : ℝ}
    (hε : 0 < ε) (hM : ‖D‖ ≤ M) (hPos : algebraMap ℝ A ε ≤ opIm D) :
    Summable fun p : {p : Fin 2 → ℤ // p ≠ 0} => ‖opEisensteinTerm k D p‖ := by
  have hk2 : (2 : ℝ) < (2 * k : ℕ) := by exact_mod_cast (by have := hk; omega : 2 < 2 * k)
  have hBase : Summable fun q : Fin 2 → ℤ => ‖q‖ ^ (-((2 * k : ℕ) : ℝ)) :=
    EisensteinSeries.summable_one_div_norm_rpow hk2
  have hSub : Summable fun p : {p : Fin 2 → ℤ // p ≠ 0} =>
      (opEisBoundConst ε M) ^ (2 * k) * ‖p.1‖ ^ (-((2 * k : ℕ) : ℝ)) :=
    (hBase.subtype _).mul_left _
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_) hSub
  have hBound := (op_eis_linear_is_unit_and_norm_bound D hε hM hPos p.2).2
  have hPowLe : ‖opEisensteinTerm k D p‖ ≤
      ‖Ring.inverse (opEisLinear D (p.1 0) (p.1 1))‖ ^ (2 * k) := by
    unfold opEisensteinTerm
    exact norm_pow_le' _ (by omega)
  have hpPos : 0 < ‖p.1‖ := norm_pos_iff.mpr p.2
  have hPowBound :
      ‖Ring.inverse (opEisLinear D (p.1 0) (p.1 1))‖ ^ (2 * k) ≤
        (opEisBoundConst ε M / ‖p.1‖) ^ (2 * k) :=
    pow_le_pow_left₀ (norm_nonneg _) hBound _
  have hEq :
      (opEisBoundConst ε M / ‖p.1‖) ^ (2 * k) =
        (opEisBoundConst ε M) ^ (2 * k) * ‖p.1‖ ^ (-((2 * k : ℕ) : ℝ)) := by
    rw [div_pow, div_eq_mul_inv, Real.rpow_neg hpPos.le, Real.rpow_natCast]
  exact hPowLe.trans (hPowBound.trans_eq hEq)

/-- Unconditional convergence of `opEisenstein k D` for `k ≥ 2` on `OperatorSiegelDomain A`. -/
theorem summable_op_eisenstein (k : ℕ) (hk : 2 ≤ k) (D : A) (hD : IsStrictPosIm D) :
    Summable (opEisensteinTerm k D) := by
  obtain ⟨ε, hε, hPos⟩ := hD
  exact Summable.of_norm (summable_norm_op_eisenstein_of_bound k hk D hε le_rfl hPos)

section SL2ZAction

/-- Canonical group homomorphism `SL(2, ℤ) →* Sp2 A` via central integer multiples of `1`. -/
def sl2zToSp2 (A : Type*) [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] :
    Matrix.SpecialLinearGroup (Fin 2) ℤ →* Sp2 A where
  toFun γ :=
    { a := (γ 0 0 : ℂ) • (1 : A)
      b := (γ 0 1 : ℂ) • (1 : A)
      c := (γ 1 0 : ℂ) • (1 : A)
      d := (γ 1 1 : ℂ) • (1 : A)
      h_ac := by
        simp [smul_smul, mul_comm]
      h_bd := by
        simp [smul_smul, mul_comm]
      h_ad_cb := by
        have hdet : γ 0 0 * γ 1 1 - γ 1 0 * γ 0 1 = 1 := by
          have hd : (γ : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := γ.prop
          rw [Matrix.det_fin_two] at hd
          linarith
        have hstar : ∀ z : ℤ, star ((z : ℂ) • (1 : A)) = (z : ℂ) • (1 : A) := fun z => by
          rw [star_smul, star_one, Complex.star_def, map_intCast]
        rw [hstar, hstar, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, one_mul,
          Algebra.smul_mul_assoc, Algebra.mul_smul_comm, one_mul, smul_smul, smul_smul, ← sub_smul]
        have hC : (γ 0 0 : ℂ) * (γ 1 1 : ℂ) - (γ 1 0 : ℂ) * (γ 0 1 : ℂ) = 1 := by
          exact_mod_cast hdet
        rw [hC, one_smul]
      h_ab := by
        simp [smul_smul, mul_comm]
      h_cd := by
        simp [smul_smul, mul_comm]
      h_ad_bc := by
        have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
          have hd : (γ : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := γ.prop
          rw [Matrix.det_fin_two] at hd
          exact hd
        have hstar : ∀ z : ℤ, star ((z : ℂ) • (1 : A)) = (z : ℂ) • (1 : A) := fun z => by
          rw [star_smul, star_one, Complex.star_def, map_intCast]
        rw [hstar, hstar, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, one_mul,
          Algebra.smul_mul_assoc, Algebra.mul_smul_comm, one_mul, smul_smul, smul_smul, ← sub_smul]
        have hC : (γ 0 0 : ℂ) * (γ 1 1 : ℂ) - (γ 0 1 : ℂ) * (γ 1 0 : ℂ) = 1 := by
          exact_mod_cast hdet
        rw [hC, one_smul] }
  map_one' := by
    ext
    · change ((1 : Matrix.SpecialLinearGroup (Fin 2) ℤ) 0 0 : ℂ) • (1 : A) = 1; simp
    · change ((1 : Matrix.SpecialLinearGroup (Fin 2) ℤ) 0 1 : ℂ) • (1 : A) = 0; simp
    · change ((1 : Matrix.SpecialLinearGroup (Fin 2) ℤ) 1 0 : ℂ) • (1 : A) = 0; simp
    · change ((1 : Matrix.SpecialLinearGroup (Fin 2) ℤ) 1 1 : ℂ) • (1 : A) = 1; simp
  map_mul' γ₁ γ₂ := by
    have hmul : ∀ i j : Fin 2,
        ((γ₁ * γ₂ : Matrix.SpecialLinearGroup (Fin 2) ℤ) i j : ℂ) • (1 : A) =
          ((γ₁ i 0 : ℂ) • (1 : A)) * ((γ₂ 0 j : ℂ) • (1 : A)) +
            ((γ₁ i 1 : ℂ) • (1 : A)) * ((γ₂ 1 j : ℂ) • (1 : A)) := fun i j => by
      have hEntry : (γ₁ * γ₂ : Matrix.SpecialLinearGroup (Fin 2) ℤ) i j =
          γ₁ i 0 * γ₂ 0 j + γ₁ i 1 * γ₂ 1 j := by
        change ((γ₁ : Matrix (Fin 2) (Fin 2) ℤ) * (γ₂ : Matrix (Fin 2) (Fin 2) ℤ)) i j = _
        rw [Matrix.mul_apply, Fin.sum_univ_two]
      rw [hEntry, Int.cast_add, add_smul, Int.cast_mul, Int.cast_mul]
      simp [Algebra.mul_smul_comm, smul_smul, mul_comm]
    ext
    · exact hmul 0 0
    · exact hmul 0 1
    · exact hmul 1 0
    · exact hmul 1 1

/-- Automorphy factor `j(γ, D) = (γ 1 0 : ℂ) • D + (γ 1 1 : ℂ) • 1` for `γ : SL(2, ℤ)`. -/
def sl2zDenom (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (D : A) : A :=
  Sp2.j (sl2zToSp2 A γ) D

/-- Fractional linear action `γ · D` of `SL(2, ℤ)` on `A`. -/
def sl2zMobius (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (D : A) : A :=
  sp2MobiusFun (sl2zToSp2 A γ) D

omit [PartialOrder A] [StarOrderedRing A] in
lemma sl2z_denom_eq (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (D : A) :
    sl2zDenom γ D = opEisLinear D (γ 1 0) (γ 1 1) := by
  unfold sl2zDenom Sp2.j sl2zToSp2 opEisLinear
  simp [Algebra.smul_mul_assoc, one_mul]

omit [PartialOrder A] [StarOrderedRing A] in
lemma sl2z_mobius_eq (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (D : A) :
    sl2zMobius γ D =
      ((γ 0 0 : ℂ) • D + (γ 0 1 : ℂ) • (1 : A)) * Ring.inverse (sl2zDenom γ D) := by
  unfold sl2zMobius sp2MobiusFun sl2zDenom Sp2.j sl2zToSp2
  simp [Algebra.smul_mul_assoc, one_mul]

lemma is_unit_sl2z_denom (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (D : A)
    (hD : IsStrictPosIm D) :
    IsUnit (sl2zDenom γ D) := by
  have hRowNe : ![γ 1 0, γ 1 1] ≠ 0 := by
    intro h0
    have h10 : γ 1 0 = 0 := congrFun h0 0
    have h11 : γ 1 1 = 0 := congrFun h0 1
    have hdet := γ.prop
    rw [Matrix.det_fin_two, h10, h11] at hdet
    simp at hdet
  obtain ⟨ε, hε, hPos⟩ := hD
  rw [sl2z_denom_eq]
  exact (op_eis_linear_is_unit_and_norm_bound D hε le_rfl hPos hRowNe).1

lemma is_strict_pos_im_sl2z_mobius (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (D : A)
    (hD : IsStrictPosIm D) :
    IsStrictPosIm (sl2zMobius γ D) :=
  sp2MobiusFun_mem_operatorSiegelDomain (sl2zToSp2 A γ) ⟨hD, is_unit_sl2z_denom γ D hD⟩

omit [PartialOrder A] [StarOrderedRing A] in
lemma sl2z_mobius_s (D : A) :
    sl2zMobius ModularGroup.S D = -Ring.inverse D := by
  rw [sl2z_mobius_eq, sl2z_denom_eq]
  have h00 : ModularGroup.S 0 0 = 0 := rfl
  have h01 : ModularGroup.S 0 1 = -1 := rfl
  have h10 : ModularGroup.S 1 0 = 1 := rfl
  have h11 : ModularGroup.S 1 1 = 0 := rfl
  simp [opEisLinear, h00, h01, h10, h11]

omit [PartialOrder A] [StarOrderedRing A] in
lemma sl2z_denom_s (D : A) : sl2zDenom ModularGroup.S D = D := by
  rw [sl2z_denom_eq]
  have h10 : ModularGroup.S 1 0 = 1 := rfl
  have h11 : ModularGroup.S 1 1 = 0 := rfl
  simp [opEisLinear, h10, h11]

omit [PartialOrder A] [StarOrderedRing A] in
lemma sl2z_mobius_t (D : A) :
    sl2zMobius ModularGroup.T D = D + 1 := by
  rw [sl2z_mobius_eq, sl2z_denom_eq]
  have h00 : ModularGroup.T 0 0 = 1 := rfl
  have h01 : ModularGroup.T 0 1 = 1 := rfl
  have h10 : ModularGroup.T 1 0 = 0 := rfl
  have h11 : ModularGroup.T 1 1 = 1 := rfl
  simp [opEisLinear, h00, h01, h10, h11]

omit [PartialOrder A] [StarOrderedRing A] in
lemma sl2z_denom_t (D : A) : sl2zDenom ModularGroup.T D = 1 := by
  rw [sl2z_denom_eq]
  have h10 : ModularGroup.T 1 0 = 0 := rfl
  have h11 : ModularGroup.T 1 1 = 1 := rfl
  simp [opEisLinear, h10, h11]

omit [PartialOrder A] [StarOrderedRing A] in
lemma sl2z_mobius_one (D : A) : sl2zMobius (1 : Matrix.SpecialLinearGroup (Fin 2) ℤ) D = D := by
  rw [sl2z_mobius_eq, sl2z_denom_eq]
  simp [opEisLinear]

omit [PartialOrder A] [StarOrderedRing A] in
lemma sl2z_denom_one (D : A) : sl2zDenom (1 : Matrix.SpecialLinearGroup (Fin 2) ℤ) D = 1 := by
  rw [sl2z_denom_eq]
  simp [opEisLinear]

lemma sl2z_mobius_mul (γ₁ γ₂ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (D : A)
    (hD : IsStrictPosIm D) :
    sl2zMobius (γ₁ * γ₂) D = sl2zMobius γ₁ (sl2zMobius γ₂ D) := by
  have hu₂ := is_unit_sl2z_denom γ₂ D hD
  have hu₁ := is_unit_sl2z_denom γ₁ (sl2zMobius γ₂ D) (is_strict_pos_im_sl2z_mobius γ₂ D hD)
  have hj₂ : Sp2.j (sl2zToSp2 A γ₂) D = hu₂.unit := rfl
  have hj₁ : Sp2.j (sl2zToSp2 A γ₁) (Sp2.mobius (sl2zToSp2 A γ₂) D hu₂.unit) = hu₁.unit := by
    rw [← sp2MobiusFun_eq_mobius (sl2zToSp2 A γ₂) D hu₂.unit hj₂]
    rfl
  unfold sl2zMobius
  rw [map_mul]
  rw [sp2MobiusFun_eq_mobius (sl2zToSp2 A γ₂) D hu₂.unit hj₂]
  rw [sp2MobiusFun_eq_mobius (sl2zToSp2 A γ₁) _ hu₁.unit hj₁]
  rw [Sp2.mobius_mul (sl2zToSp2 A γ₁) (sl2zToSp2 A γ₂) D hu₂.unit hu₁.unit hj₂]
  rw [sp2MobiusFun_eq_mobius (sl2zToSp2 A γ₁ * sl2zToSp2 A γ₂) D (hu₁.unit * hu₂.unit)
    (Sp2.automorphyCocycle_mul (sl2zToSp2 A γ₁) (sl2zToSp2 A γ₂) D hu₂.unit hu₁.unit hj₂ hj₁)]

lemma sl2z_denom_mul (γ₁ γ₂ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (D : A)
    (hD : IsStrictPosIm D) :
    sl2zDenom (γ₁ * γ₂) D = sl2zDenom γ₁ (sl2zMobius γ₂ D) * sl2zDenom γ₂ D := by
  have hu₂ := is_unit_sl2z_denom γ₂ D hD
  have hu₁ := is_unit_sl2z_denom γ₁ (sl2zMobius γ₂ D) (is_strict_pos_im_sl2z_mobius γ₂ D hD)
  have hj₂ : Sp2.j (sl2zToSp2 A γ₂) D = hu₂.unit := rfl
  have hj₁ : Sp2.j (sl2zToSp2 A γ₁) (Sp2.mobius (sl2zToSp2 A γ₂) D hu₂.unit) = hu₁.unit := by
    rw [← sp2MobiusFun_eq_mobius (sl2zToSp2 A γ₂) D hu₂.unit hj₂]
    rfl
  unfold sl2zDenom
  rw [map_mul]
  have hcoc := Sp2.automorphyCocycle_mul (sl2zToSp2 A γ₁) (sl2zToSp2 A γ₂) D
    hu₂.unit hu₁.unit hj₂ hj₁
  rw [hcoc, Units.val_mul, ← hj₁, ← hj₂,
    ← sp2MobiusFun_eq_mobius (sl2zToSp2 A γ₂) D hu₂.unit hj₂]
  rfl

omit [PartialOrder A] [StarOrderedRing A] in
private lemma commute_ring_inverse_right {X Y : A} (hXY : Commute X Y) :
    Commute X (Ring.inverse Y) := by
  by_cases hU : IsUnit Y
  · rcases hU with ⟨u, rfl⟩
    rw [Ring.inverse_unit]
    exact hXY.units_inv_right
  · rw [Ring.inverse_non_unit _ hU]
    exact Commute.zero_right X

omit [PartialOrder A] [StarOrderedRing A] in
lemma commute_of_commute_center {X D : A} (hXD : Commute X D) (a b : ℤ) :
    Commute X ((a : ℂ) • D + (b : ℂ) • (1 : A)) := by
  have h1 : Commute X ((a : ℂ) • D) := hXD.smul_right (a : ℂ)
  have h2 : Commute X ((b : ℂ) • (1 : A)) := (Commute.one_right X).smul_right (b : ℂ)
  exact h1.add_right h2

omit [PartialOrder A] [StarOrderedRing A] in
lemma commute_sl2z_mobius {X D : A} (hXD : Commute X D)
    (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    Commute X (sl2zMobius γ D) := by
  rw [sl2z_mobius_eq, sl2z_denom_eq]
  have hnum := commute_of_commute_center hXD (γ 0 0) (γ 0 1)
  have hden := commute_of_commute_center hXD (γ 1 0) (γ 1 1)
  exact hnum.mul_right (commute_ring_inverse_right hden)

omit [PartialOrder A] [StarOrderedRing A] in
lemma commute_sl2z_denom {X D : A} (hXD : Commute X D)
    (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    Commute X (sl2zDenom γ D) := by
  rw [sl2z_denom_eq]
  exact commute_of_commute_center hXD (γ 1 0) (γ 1 1)

omit [PartialOrder A] [StarOrderedRing A] in
private lemma opEisLinear_S_identity (D : A) (hD : IsUnit D) (m n : ℤ) :
    Ring.inverse (opEisLinear (-Ring.inverse D) m n) =
      D * Ring.inverse (opEisLinear D n (-m)) := by
  rcases hD with ⟨u, rfl⟩
  rw [Ring.inverse_unit]
  have hEq : opEisLinear (-(↑u⁻¹ : A)) m n = opEisLinear (u : A) n (-m) * (↑u⁻¹ : A) := by
    unfold opEisLinear
    rw [add_mul, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, one_mul, Units.mul_inv,
      smul_neg, Int.cast_neg, neg_smul]
    abel
  have hComm : Commute (u : A) (opEisLinear (u : A) n (-m)) :=
    commute_of_commute_center (Commute.refl (u : A)) n (-m)
  rw [hEq]
  by_cases hU : IsUnit (opEisLinear (u : A) n (-m))
  · rcases hU with ⟨v, hv⟩
    rw [← hv]
    let w : Aˣ := v * u⁻¹
    have hw : (v : A) * (↑u⁻¹ : A) = (w : A) := rfl
    rw [hw, Ring.inverse_unit, Ring.inverse_unit]
    change (↑w⁻¹ : A) = (u : A) * (↑v⁻¹ : A)
    dsimp [w]
    rw [mul_inv_rev, inv_inv, Units.val_mul]
  · have hNotUnit : ¬ IsUnit (opEisLinear (u : A) n (-m) * (↑u⁻¹ : A)) := by
      intro hprod
      apply hU
      have hprod' : IsUnit ((opEisLinear (u : A) n (-m) * (↑u⁻¹ : A)) * (u : A)) :=
        hprod.mul u.isUnit
      simpa [mul_assoc, Units.inv_mul] using hprod'
    rw [Ring.inverse_non_unit _ hU, Ring.inverse_non_unit _ hNotUnit, mul_zero]

/-- `S`-inversion modularity `E_{2k}(-D⁻¹) = D^{2k} * E_{2k}(D)` for `k ≥ 2`. -/
theorem op_eisenstein_s (k : ℕ) (hk : 2 ≤ k) (D : A) (hD : IsStrictPosIm D) :
    opEisenstein k (-Ring.inverse D) = D ^ (2 * k) * opEisenstein k D := by
  have hSpos : IsStrictPosIm (-Ring.inverse D) := by
    rw [← sl2z_mobius_s D]
    exact is_strict_pos_im_sl2z_mobius ModularGroup.S D hD
  have hDUnit : IsUnit D := is_strict_pos_im_is_unit D hD
  have hSumD : Summable (opEisensteinTerm k D) := summable_op_eisenstein k hk D hD
  have hSumS : Summable (opEisensteinTerm k (-Ring.inverse D)) :=
    summable_op_eisenstein k hk (-Ring.inverse D) hSpos
  let e : {p : Fin 2 → ℤ // p ≠ 0} ≃ {p : Fin 2 → ℤ // p ≠ 0} :=
    { toFun := fun p => ⟨![p.1 1, -p.1 0], fun h => p.2 (by
        ext i
        fin_cases i
        · exact neg_eq_zero.mp (congrFun h 1)
        · exact congrFun h 0)⟩
      invFun := fun q => ⟨![-q.1 1, q.1 0], fun h => q.2 (by
        ext i
        fin_cases i
        · exact congrFun h 1
        · exact neg_eq_zero.mp (congrFun h 0))⟩
      left_inv := fun p => Subtype.ext (by ext i; fin_cases i <;> simp)
      right_inv := fun q => Subtype.ext (by ext i; fin_cases i <;> simp) }
  have hterm : ∀ p : {p : Fin 2 → ℤ // p ≠ 0},
      opEisensteinTerm k (-Ring.inverse D) p = D ^ (2 * k) * opEisensteinTerm k D (e p) := by
    intro p
    unfold opEisensteinTerm
    have he0 : (e p).1 0 = p.1 1 := rfl
    have he1 : (e p).1 1 = -p.1 0 := rfl
    rw [he0, he1, opEisLinear_S_identity D hDUnit (p.1 0) (p.1 1)]
    have hComm : Commute D (Ring.inverse (opEisLinear D (p.1 1) (-p.1 0))) :=
      commute_ring_inverse_right (commute_of_commute_center (Commute.refl D) (p.1 1) (-p.1 0))
    exact hComm.mul_pow (2 * k)
  calc
    opEisenstein k (-Ring.inverse D)
        = ∑' p, opEisensteinTerm k (-Ring.inverse D) p := rfl
    _ = ∑' p, D ^ (2 * k) * opEisensteinTerm k D (e p) := tsum_congr hterm
    _ = ∑' q, D ^ (2 * k) * opEisensteinTerm k D q :=
          e.tsum_eq (fun q => D ^ (2 * k) * opEisensteinTerm k D q)
    _ = D ^ (2 * k) * opEisenstein k D :=
          ((ContinuousLinearMap.mul ℂ A (D ^ (2 * k))).map_tsum hSumD).symm

omit [PartialOrder A] [StarOrderedRing A] in
/-- `T`-translation invariance `E_{2k}(D + 1) = E_{2k}(D)` for `k ≥ 2`. -/
theorem op_eisenstein_t (k : ℕ) (D : A) :
    opEisenstein k (D + 1) = opEisenstein k D := by
  let e : {p : Fin 2 → ℤ // p ≠ 0} ≃ {p : Fin 2 → ℤ // p ≠ 0} :=
    { toFun := fun p => ⟨![p.1 0, p.1 0 + p.1 1], fun h => p.2 (by
        have h0 : p.1 0 = 0 := congrFun h 0
        have h1 : p.1 0 + p.1 1 = 0 := congrFun h 1
        simp only [h0, zero_add] at h1
        ext i
        fin_cases i
        · exact h0
        · exact h1)⟩
      invFun := fun q => ⟨![q.1 0, q.1 1 - q.1 0], fun h => q.2 (by
        have h0 : q.1 0 = 0 := congrFun h 0
        have h1 : q.1 1 - q.1 0 = 0 := congrFun h 1
        simp only [h0, sub_zero] at h1
        ext i
        fin_cases i
        · exact h0
        · exact h1)⟩
      left_inv := fun p => Subtype.ext (by ext i; fin_cases i <;> simp)
      right_inv := fun q => Subtype.ext (by ext i; fin_cases i <;> simp) }
  have hterm : ∀ p : {p : Fin 2 → ℤ // p ≠ 0},
      opEisensteinTerm k (D + 1) p = opEisensteinTerm k D (e p) := by
    intro p
    unfold opEisensteinTerm opEisLinear
    have he0 : (e p).1 0 = p.1 0 := rfl
    have he1 : (e p).1 1 = p.1 0 + p.1 1 := rfl
    rw [he0, he1]
    congr 2
    rw [smul_add, Int.cast_add, add_smul]
    abel
  unfold opEisenstein
  rw [tsum_congr hterm]
  exact e.tsum_eq (opEisensteinTerm k D)

/-- General `SL(2, ℤ)` modularity `E_{2k}(γ · D) = (γ 1 0 • D + γ 1 1 • 1)^{2k} * E_{2k}(D)`
for all `k ≥ 2` and `D` with `IsStrictPosIm D`, proved via `SpecialLinearGroup.SL2Z_generators`. -/
theorem op_eisenstein_sl2z (k : ℕ) (hk : 2 ≤ k)
    (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (D : A) (hD : IsStrictPosIm D) :
    opEisenstein k (sl2zMobius γ D) = (sl2zDenom γ D) ^ (2 * k) * opEisenstein k D := by
  have hmem : γ ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T} := by
    simp [SpecialLinearGroup.SL2Z_generators]
  revert D hD
  induction hmem using Subgroup.closure_induction with
  | mem g hg =>
    intro D hD
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl
    · rw [sl2z_mobius_s, sl2z_denom_s]
      exact op_eisenstein_s k hk D hD
    · rw [sl2z_mobius_t, sl2z_denom_t, one_pow, one_mul]
      exact op_eisenstein_t k D
  | one =>
    intro D _
    rw [sl2z_mobius_one, sl2z_denom_one, one_pow, one_mul]
  | mul g₁ g₂ _ _ ih₁ ih₂ =>
    intro D hD
    have hD2 : IsStrictPosIm (sl2zMobius g₂ D) := is_strict_pos_im_sl2z_mobius g₂ D hD
    rw [sl2z_mobius_mul g₁ g₂ D hD, ih₁ (sl2zMobius g₂ D) hD2, ih₂ D hD, ← mul_assoc]
    congr 1
    have hComm : Commute (sl2zDenom g₁ (sl2zMobius g₂ D)) (sl2zDenom g₂ D) := by
      have h1 : Commute D (sl2zMobius g₂ D) := commute_sl2z_mobius (Commute.refl D) g₂
      have h2 : Commute D (sl2zDenom g₁ (sl2zMobius g₂ D)) :=
        commute_sl2z_denom h1 g₁
      exact commute_sl2z_denom h2.symm g₂
    rw [← hComm.mul_pow, ← sl2z_denom_mul g₁ g₂ D hD]
  | inv g _ ih =>
    intro D hD
    have hDinv : IsStrictPosIm (sl2zMobius g⁻¹ D) := is_strict_pos_im_sl2z_mobius g⁻¹ D hD
    have hStep := ih (sl2zMobius g⁻¹ D) hDinv
    rw [← sl2z_mobius_mul g g⁻¹ D hD, mul_inv_cancel, sl2z_mobius_one] at hStep
    have hCoc : sl2zDenom g (sl2zMobius g⁻¹ D) * sl2zDenom g⁻¹ D = 1 := by
      rw [← sl2z_denom_mul g g⁻¹ D hD, mul_inv_cancel, sl2z_denom_one]
    have hInvPow :
        (sl2zDenom g⁻¹ D) ^ (2 * k) * (sl2zDenom g (sl2zMobius g⁻¹ D)) ^ (2 * k) = 1 := by
      have hComm : Commute (sl2zDenom g⁻¹ D) (sl2zDenom g (sl2zMobius g⁻¹ D)) := by
        have h1 : Commute D (sl2zMobius g⁻¹ D) := commute_sl2z_mobius (Commute.refl D) g⁻¹
        have h2 : Commute (sl2zDenom g⁻¹ D) D := (commute_sl2z_denom (Commute.refl D) g⁻¹).symm
        have h3 : Commute (sl2zDenom g⁻¹ D) (sl2zMobius g⁻¹ D) :=
          commute_sl2z_mobius h2 g⁻¹
        exact commute_sl2z_denom h3 g
      rw [← hComm.mul_pow, hComm.eq, hCoc, one_pow]
    calc
      opEisenstein k (sl2zMobius g⁻¹ D)
          = 1 * opEisenstein k (sl2zMobius g⁻¹ D) := (one_mul _).symm
      _ = ((sl2zDenom g⁻¹ D) ^ (2 * k) * (sl2zDenom g (sl2zMobius g⁻¹ D)) ^ (2 * k)) *
            opEisenstein k (sl2zMobius g⁻¹ D) := by rw [hInvPow]
      _ = (sl2zDenom g⁻¹ D) ^ (2 * k) *
            ((sl2zDenom g (sl2zMobius g⁻¹ D)) ^ (2 * k) *
              opEisenstein k (sl2zMobius g⁻¹ D)) := mul_assoc _ _ _
      _ = (sl2zDenom g⁻¹ D) ^ (2 * k) * opEisenstein k D := by rw [← hStep]

section Specializations

/-- Bridge on `Matrix (Fin d) (Fin d) ℂ`: `(opIm D).PosDef` implies `IsStrictPosIm D`. -/
theorem matrix_pos_def_is_strict_pos_im {d : ℕ} (D : Matrix (Fin d) (Fin d) ℂ)
    (hD : (opIm D).PosDef) : IsStrictPosIm D := by
  by_cases hd : d = 0
  · subst hd
    refine ⟨1, one_pos, ?_⟩
    rw [Subsingleton.elim (algebraMap ℝ (Matrix (Fin 0) (Fin 0) ℂ) 1) (opIm D)]
  · have hNonempty : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd⟩⟩
    have hHerm : (opIm D).IsHermitian := hD.isHermitian
    let c : ℝ := Finset.univ.inf' Finset.univ_nonempty hHerm.eigenvalues
    have hc : 0 < c := by
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty hHerm.eigenvalues
      dsimp [c]
      rw [hi₀]
      exact hD.eigenvalues_pos i₀
    refine ⟨c, hc, ?_⟩
    let U : Matrix (Fin d) (Fin d) ℂ := (hHerm.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
    have hUU : U * star U = 1 := Unitary.coe_mul_star_self hHerm.eigenvectorUnitary
    have hspec : opIm D = U * Matrix.diagonal (Complex.ofReal ∘ hHerm.eigenvalues) * star U := by
      simpa [Unitary.conjStarAlgAut_apply, U] using hHerm.spectral_theorem
    have hCspec : algebraMap ℝ (Matrix (Fin d) (Fin d) ℂ) c =
        U * Matrix.diagonal (fun _ => (c : ℂ)) * star U := by
      have hdiag :
          Matrix.diagonal (fun _ : Fin d => (c : ℂ)) =
            (c : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
        ext i j
        by_cases hij : i = j <;> simp [hij]
      rw [hdiag, Algebra.mul_smul_comm, Matrix.mul_one, Algebra.smul_mul_assoc, hUU,
        Algebra.algebraMap_eq_smul_one, Complex.coe_smul]
    have hDiff : opIm D - algebraMap ℝ (Matrix (Fin d) (Fin d) ℂ) c =
        U * Matrix.diagonal (fun i => ((hHerm.eigenvalues i - c : ℝ) : ℂ)) * star U := by
      conv_lhs => rw [hspec, hCspec]
      have hdiagSub :
          Matrix.diagonal (Complex.ofReal ∘ hHerm.eigenvalues) -
              Matrix.diagonal (fun _ => (c : ℂ)) =
            Matrix.diagonal (fun i => ((hHerm.eigenvalues i - c : ℝ) : ℂ)) := by
        ext i j
        by_cases hij : i = j <;> simp [hij]
      rw [← hdiagSub, Matrix.mul_sub, Matrix.sub_mul]
    have hDiagPSD :
        (Matrix.diagonal (fun i : Fin d => ((hHerm.eigenvalues i - c : ℝ) : ℂ))).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro i
      have hci : c ≤ hHerm.eigenvalues i := Finset.inf'_le _ (Finset.mem_univ i)
      exact_mod_cast sub_nonneg.mpr hci
    have hPSD : (opIm D - algebraMap ℝ (Matrix (Fin d) (Fin d) ℂ) c).PosSemidef := by
      rw [hDiff]
      exact Matrix.PosSemidef.mul_mul_conjTranspose_same hDiagPSD U
    exact sub_nonneg.mp (Matrix.nonneg_iff_posSemidef.mpr hPSD)

/-- Specialization of `opEisenstein` convergence and `SL(2, ℤ)` modularity to
`Matrix (Fin d) (Fin d) ℂ` under `(opIm D).PosDef`. -/
theorem matrix_op_eisenstein_sl2z {d : ℕ} (k : ℕ) (hk : 2 ≤ k)
    (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (D : Matrix (Fin d) (Fin d) ℂ)
    (hD : (opIm D).PosDef) :
    Summable (opEisensteinTerm k D) ∧
      opEisenstein k (sl2zMobius γ D) = (sl2zDenom γ D) ^ (2 * k) * opEisenstein k D :=
  ⟨summable_op_eisenstein k hk D (matrix_pos_def_is_strict_pos_im D hD),
    op_eisenstein_sl2z k hk γ D (matrix_pos_def_is_strict_pos_im D hD)⟩

/-- Specialization of `opEisenstein` convergence and `SL(2, ℤ)` modularity to
bounded Hilbert-space operators `H →L[ℂ] H`. -/
theorem clm_op_eisenstein_sl2z {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (k : ℕ) (hk : 2 ≤ k)
    (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (D : H →L[ℂ] H)
    (hD : IsStrictPosIm D) :
    Summable (opEisensteinTerm k D) ∧
      opEisenstein k (sl2zMobius γ D) = (sl2zDenom γ D) ^ (2 * k) * opEisenstein k D :=
  ⟨summable_op_eisenstein k hk D hD, op_eisenstein_sl2z k hk γ D hD⟩

end Specializations

end SL2ZAction

end OperatorEisenstein

section FrechetAndHochschild

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Fréchet derivative of `x ↦ x ^ n` in a noncommutative normed `ℂ`-algebra:
`V ↦ ∑ j ∈ Finset.range n, x ^ j * V * x ^ (n - 1 - j)`. -/
def opPowFDeriv (n : ℕ) (x : A) : A →L[ℂ] A :=
  ∑ j ∈ Finset.range n, ContinuousLinearMap.mulLeftRight ℂ A (x ^ j) (x ^ (n - 1 - j))

omit [PartialOrder A] [StarOrderedRing A] in
lemma op_pow_fderiv_apply (n : ℕ) (x V : A) :
    opPowFDeriv n x V = ∑ j ∈ Finset.range n, x ^ j * V * x ^ (n - 1 - j) := by
  unfold opPowFDeriv
  simp [ContinuousLinearMap.mulLeftRight_apply]

omit [PartialOrder A] [StarOrderedRing A] in
/-- Fréchet differentiability of `x ↦ x ^ n` in a noncommutative normed `ℂ`-algebra. -/
theorem has_fderiv_at_op_pow (n : ℕ) (x : A) :
    HasFDerivAt (fun y : A => y ^ n) (opPowFDeriv n x) x := by
  induction n with
  | zero =>
    simpa [opPowFDeriv] using hasFDerivAt_const (1 : A) x
  | succ n ih =>
    have hmul := ih.mul' (hasFDerivAt_id (𝕜 := ℂ) x)
    have heq : (fun y : A => y ^ (n + 1)) = (fun y : A => y ^ n * y) := by
      funext y
      exact pow_succ y n
    rw [heq]
    refine hmul.congr_fderiv ?_
    ext V
    simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, id_eq,
      MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
    rw [op_pow_fderiv_apply, op_pow_fderiv_apply, Finset.sum_range_succ]
    simp only [Nat.succ_sub_one, tsub_self, pow_zero, mul_one]
    rw [add_comm (x ^ n * V), Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_lt : j < n := Finset.mem_range.mp hj
    rw [mul_assoc, ← pow_succ, show n - 1 - j + 1 = n - j by omega]

/-- Term-wise Fréchet derivative of `opEisensteinTerm k · p` at `D`:
`V ↦ - ∑ j ∈ Finset.range (2 * k), U ^ (j + 1) * ((p.1 0 : ℂ) • V) * U ^ (2 * k - j)`. -/
def opEisensteinFDerivTerm (k : ℕ) (D : A) (p : {p : Fin 2 → ℤ // p ≠ 0}) : A →L[ℂ] A :=
  let U := Ring.inverse (opEisLinear D (p.1 0) (p.1 1));
  -(∑ j ∈ Finset.range (2 * k),
      (ContinuousLinearMap.mulLeftRight ℂ A (U ^ (j + 1)) (U ^ (2 * k - j))).comp
        ((p.1 0 : ℂ) • ContinuousLinearMap.id ℂ A))

omit [PartialOrder A] [StarOrderedRing A] in
lemma op_eisenstein_fderiv_term_apply (k : ℕ) (D V : A) (p : {p : Fin 2 → ℤ // p ≠ 0}) :
    opEisensteinFDerivTerm k D p V =
      -∑ j ∈ Finset.range (2 * k),
        Ring.inverse (opEisLinear D (p.1 0) (p.1 1)) ^ (j + 1) *
          ((p.1 0 : ℂ) • V) *
          Ring.inverse (opEisLinear D (p.1 0) (p.1 1)) ^ (2 * k - j) := by
  unfold opEisensteinFDerivTerm
  simp

/-- Total Fréchet derivative of `opEisenstein k` at `D`:
`V ↦ ∑' p ≠ 0, - ∑ j ∈ Finset.range (2 * k), U^(j+1) * (p.1 0 • V) * U^(2 * k - j)`. -/
def opEisensteinFDeriv (k : ℕ) (D : A) : A →L[ℂ] A :=
  ∑' p : {p : Fin 2 → ℤ // p ≠ 0}, opEisensteinFDerivTerm k D p

omit [PartialOrder A] [StarOrderedRing A] in
/-- Term-wise Fréchet differentiability of `opEisensteinTerm k · p` at any `D` where
`opEisLinear D (p.1 0) (p.1 1)` is a unit. -/
theorem has_fderiv_at_op_eisenstein_term (k : ℕ) (D : A) (p : {p : Fin 2 → ℤ // p ≠ 0})
    (hUnit : IsUnit (opEisLinear D (p.1 0) (p.1 1))) :
    HasFDerivAt (fun W => opEisensteinTerm k W p) (opEisensteinFDerivTerm k D p) D := by
  rcases hUnit with ⟨u, hu⟩
  let m : ℂ := (p.1 0 : ℂ)
  let n : ℂ := (p.1 1 : ℂ)
  have hLin : HasFDerivAt (fun W : A => opEisLinear W (p.1 0) (p.1 1))
      (m • ContinuousLinearMap.id ℂ A) D := by
    have h1 := ((hasFDerivAt_id (𝕜 := ℂ) D).const_smul m).add_const (n • (1 : A))
    simpa [opEisLinear, m, n] using h1
  have hInv : HasFDerivAt Ring.inverse
      (-ContinuousLinearMap.mulLeftRight ℂ A (↑u⁻¹ : A) (↑u⁻¹ : A)) (u : A) :=
    hasFDerivAt_ringInverse u
  have hInvComp : HasFDerivAt (fun W : A => Ring.inverse (opEisLinear W (p.1 0) (p.1 1)))
      ((-ContinuousLinearMap.mulLeftRight ℂ A (↑u⁻¹ : A) (↑u⁻¹ : A)).comp
        (m • ContinuousLinearMap.id ℂ A)) D := by
    rw [hu] at hInv
    exact hInv.comp D hLin
  have hPow : HasFDerivAt (fun y : A => y ^ (2 * k))
      (opPowFDeriv (2 * k) (Ring.inverse (opEisLinear D (p.1 0) (p.1 1))))
      (Ring.inverse (opEisLinear D (p.1 0) (p.1 1))) :=
    has_fderiv_at_op_pow (2 * k) _
  have hComp := hPow.comp D hInvComp
  refine hComp.congr_fderiv ?_
  ext V
  have hU : Ring.inverse (opEisLinear D (p.1 0) (p.1 1)) = (↑u⁻¹ : A) := by
    rw [← hu, Ring.inverse_unit]
  rw [op_eisenstein_fderiv_term_apply]
  simp only [ContinuousLinearMap.comp_apply, neg_apply, smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.mulLeftRight_apply, op_pow_fderiv_apply, hU]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj_lt : j < 2 * k := Finset.mem_range.mp hj
  have hLeft : (↑u⁻¹ : A) ^ j * (↑u⁻¹ : A) = (↑u⁻¹ : A) ^ (j + 1) := (pow_succ _ _).symm
  have hRight : (↑u⁻¹ : A) * (↑u⁻¹ : A) ^ (2 * k - 1 - j) = (↑u⁻¹ : A) ^ (2 * k - j) := by
    rw [← pow_succ']
    congr 1
    omega
  calc
    (↑u⁻¹ : A) ^ j * -((↑u⁻¹ : A) * (m • V) * (↑u⁻¹ : A)) * (↑u⁻¹ : A) ^ (2 * k - 1 - j)
        = -(((↑u⁻¹ : A) ^ j * (↑u⁻¹ : A)) * (m • V) *
            ((↑u⁻¹ : A) * (↑u⁻¹ : A) ^ (2 * k - 1 - j))) := by
          noncomm_ring
    _ = -((↑u⁻¹ : A) ^ (j + 1) * ((p.1 0 : ℂ) • V) * (↑u⁻¹ : A) ^ (2 * k - j)) := by
          rw [hLeft, hRight]

omit [PartialOrder A] [StarOrderedRing A] in
private lemma norm_opEisensteinFDerivTerm_le (k : ℕ) (D : A)
    (p : {p : Fin 2 → ℤ // p ≠ 0}) :
    ‖opEisensteinFDerivTerm k D p‖ ≤
      (2 * k : ℝ) * |(p.1 0 : ℝ)| *
        ‖Ring.inverse (opEisLinear D (p.1 0) (p.1 1))‖ ^ (2 * k + 1) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun V => ?_
  rw [op_eisenstein_fderiv_term_apply, norm_neg]
  let U := Ring.inverse (opEisLinear D (p.1 0) (p.1 1))
  have hTerm : ∀ j ∈ Finset.range (2 * k),
      ‖U ^ (j + 1) * ((p.1 0 : ℂ) • V) * U ^ (2 * k - j)‖ ≤
        |(p.1 0 : ℝ)| * ‖U‖ ^ (2 * k + 1) * ‖V‖ := fun j hj => by
    have hj_lt : j < 2 * k := Finset.mem_range.mp hj
    have hp0Norm : ‖(p.1 0 : ℂ) • V‖ = |(p.1 0 : ℝ)| * ‖V‖ := by
      rw [norm_smul, Complex.norm_intCast]
    calc
      ‖U ^ (j + 1) * ((p.1 0 : ℂ) • V) * U ^ (2 * k - j)‖
          ≤ ‖U ^ (j + 1) * ((p.1 0 : ℂ) • V)‖ * ‖U ^ (2 * k - j)‖ := norm_mul_le _ _
      _ ≤ (‖U ^ (j + 1)‖ * ‖(p.1 0 : ℂ) • V‖) * ‖U ^ (2 * k - j)‖ := by
            gcongr
            exact norm_mul_le _ _
      _ ≤ (‖U‖ ^ (j + 1) * (|(p.1 0 : ℝ)| * ‖V‖)) * ‖U‖ ^ (2 * k - j) := by
            rw [hp0Norm]
            gcongr <;> exact norm_pow_le' _ (by omega)
      _ = |(p.1 0 : ℝ)| * (‖U‖ ^ (j + 1) * ‖U‖ ^ (2 * k - j)) * ‖V‖ := by ring
      _ = |(p.1 0 : ℝ)| * ‖U‖ ^ (2 * k + 1) * ‖V‖ := by
            rw [← pow_add, show j + 1 + (2 * k - j) = 2 * k + 1 by omega]
  calc
    ‖∑ j ∈ Finset.range (2 * k), U ^ (j + 1) * ((p.1 0 : ℂ) • V) * U ^ (2 * k - j)‖
        ≤ ∑ j ∈ Finset.range (2 * k), ‖U ^ (j + 1) * ((p.1 0 : ℂ) • V) * U ^ (2 * k - j)‖ :=
          norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range (2 * k), |(p.1 0 : ℝ)| * ‖U‖ ^ (2 * k + 1) * ‖V‖ :=
          Finset.sum_le_sum hTerm
    _ = (2 * k : ℝ) * |(p.1 0 : ℝ)| * ‖U‖ ^ (2 * k + 1) * ‖V‖ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast
          ring

/-- Norm summability of `opEisensteinFDerivTerm k D` for `k ≥ 2` and `IsStrictPosIm D`. -/
theorem summable_op_eisenstein_fderiv (k : ℕ) (hk : 2 ≤ k) (D : A) (hD : IsStrictPosIm D) :
    Summable (opEisensteinFDerivTerm k D) := by
  obtain ⟨ε, hε, hPos⟩ := hD
  let C : ℝ := opEisBoundConst ε ‖D‖
  have hC0 : 0 ≤ C := op_eis_bound_const_pos.le
  have hk2 : (2 : ℝ) < (2 * k : ℕ) := by exact_mod_cast (by have := hk; omega : 2 < 2 * k)
  have hBase : Summable fun q : Fin 2 → ℤ => ‖q‖ ^ (-((2 * k : ℕ) : ℝ)) :=
    EisensteinSeries.summable_one_div_norm_rpow hk2
  have hMaj : Summable fun p : {p : Fin 2 → ℤ // p ≠ 0} =>
      ((2 * k : ℝ) * C ^ (2 * k + 1)) * ‖p.1‖ ^ (-((2 * k : ℕ) : ℝ)) :=
    (hBase.subtype _).mul_left _
  refine Summable.of_norm_bounded hMaj fun p => ?_
  have hBound := (op_eis_linear_is_unit_and_norm_bound D hε le_rfl hPos p.2).2
  have hpPos : 0 < ‖p.1‖ := norm_pos_iff.mpr p.2
  have hpEta : ![p.1 0, p.1 1] = p.1 := List.ofFn_inj.mp rfl
  have hp0Le : |(p.1 0 : ℝ)| ≤ ‖p.1‖ := by
    simpa [hpEta] using EisensteinSeries.abs_le_left_of_norm (p.1 1) (p.1 0)
  have hTermLe := norm_opEisensteinFDerivTerm_le k D p
  have hPowLe :
      ‖Ring.inverse (opEisLinear D (p.1 0) (p.1 1))‖ ^ (2 * k + 1) ≤
        (C / ‖p.1‖) ^ (2 * k + 1) :=
    pow_le_pow_left₀ (norm_nonneg _) hBound _
  have hAlg :
      (2 * k : ℝ) * ‖p.1‖ * (C / ‖p.1‖) ^ (2 * k + 1) =
        ((2 * k : ℝ) * C ^ (2 * k + 1)) * ‖p.1‖ ^ (-((2 * k : ℕ) : ℝ)) := by
    rw [div_pow, Real.rpow_neg hpPos.le, Real.rpow_natCast, pow_succ']
    field_simp [hpPos.ne']
    ring
  calc
    ‖opEisensteinFDerivTerm k D p‖
        ≤ (2 * k : ℝ) * |(p.1 0 : ℝ)| *
            ‖Ring.inverse (opEisLinear D (p.1 0) (p.1 1))‖ ^ (2 * k + 1) := hTermLe
    _ ≤ (2 * k : ℝ) * ‖p.1‖ * (C / ‖p.1‖) ^ (2 * k + 1) := by
          gcongr
    _ = ((2 * k : ℝ) * C ^ (2 * k + 1)) * ‖p.1‖ ^ (-((2 * k : ℕ) : ℝ)) := hAlg

private lemma ball_strict_pos_im (D₀ D : A) {ε₀ : ℝ}
    (hPos₀ : algebraMap ℝ A ε₀ ≤ opIm D₀) (hD : D ∈ Metric.ball D₀ (ε₀ / 2)) :
    algebraMap ℝ A (ε₀ / 2) ≤ opIm D ∧ ‖D‖ ≤ ‖D₀‖ + ε₀ / 2 := by
  have hDist : ‖D₀ - D‖ < ε₀ / 2 := by
    simpa [Metric.mem_ball, dist_comm, dist_eq_norm] using hD
  have hNormIm : ‖opIm (D₀ - D)‖ < ε₀ / 2 :=
    (norm_opIm_le (D₀ - D)).trans_lt hDist
  have hSA : IsSelfAdjoint (opIm (D₀ - D)) := isSelfAdjoint_opIm (D₀ - D)
  have hLeNorm : opIm (D₀ - D) ≤ algebraMap ℝ A ‖opIm (D₀ - D)‖ :=
    hSA.le_algebraMap_norm_self
  have hLeEps : opIm (D₀ - D) ≤ algebraMap ℝ A (ε₀ / 2) := by
    refine hLeNorm.trans ?_
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    have hNonneg : (0 : ℝ) ≤ ε₀ / 2 - ‖opIm (D₀ - D)‖ := sub_nonneg.mpr hNormIm.le
    have hDiff : (0 : A) ≤ (ε₀ / 2 - ‖opIm (D₀ - D)‖) • (1 : A) :=
      smul_nonneg hNonneg (zero_le_one : (0 : A) ≤ 1)
    rwa [sub_smul, sub_nonneg] at hDiff
  have hEq : opIm D = opIm D₀ - opIm (D₀ - D) := by
    rw [opIm_sub]
    abel
  have hSum : algebraMap ℝ A (ε₀ / 2) + opIm (D₀ - D) ≤ opIm D₀ := by
    calc
      algebraMap ℝ A (ε₀ / 2) + opIm (D₀ - D)
          ≤ algebraMap ℝ A (ε₀ / 2) + algebraMap ℝ A (ε₀ / 2) :=
            add_le_add_right hLeEps _
      _ = algebraMap ℝ A ε₀ := by rw [← map_add, add_halves]
      _ ≤ opIm D₀ := hPos₀
  have hNormD : ‖D‖ ≤ ‖D₀‖ + ε₀ / 2 := by
    have hNormDiff : ‖D - D₀‖ ≤ ε₀ / 2 := by
      simpa [dist_eq_norm] using (Metric.mem_ball.mp hD).le
    calc
      ‖D‖ = ‖D₀ + (D - D₀)‖ := by rw [add_sub_cancel]
      _ ≤ ‖D₀‖ + ‖D - D₀‖ := norm_add_le _ _
      _ ≤ ‖D₀‖ + ε₀ / 2 := by gcongr
  exact ⟨by rw [hEq]; exact le_sub_iff_add_le.mpr hSum, hNormD⟩

/-- **Fréchet Differentiability of `opEisenstein` (`E_{2k}`) on `OperatorSiegelDomain A`:**
proved via `hasFDerivAt_ringInverse` and `hasFDerivAt_tsum_of_isPreconnected` for all `k ≥ 2`. -/
theorem has_fderiv_at_op_eisenstein (k : ℕ) (hk : 2 ≤ k) (D₀ : A) (hD₀ : IsStrictPosIm D₀) :
    HasFDerivAt (opEisenstein k) (opEisensteinFDeriv k D₀) D₀ := by
  obtain ⟨ε₀, hε₀, hPos₀⟩ := hD₀
  have hsOpen : IsOpen (Metric.ball D₀ (ε₀ / 2)) := Metric.isOpen_ball
  have hsPre : IsPreconnected (Metric.ball D₀ (ε₀ / 2)) :=
    (convex_ball D₀ (ε₀ / 2)).isPreconnected
  have hD₀Mem : D₀ ∈ Metric.ball D₀ (ε₀ / 2) := Metric.mem_ball_self (half_pos hε₀)
  have hk2 : (2 : ℝ) < (2 * k : ℕ) := by exact_mod_cast (by omega : 2 < 2 * k)
  have huSum : Summable (fun p : {p : Fin 2 → ℤ // p ≠ 0} =>
      ((2 * k : ℝ) * (opEisBoundConst (ε₀ / 2) (‖D₀‖ + ε₀ / 2)) ^ (2 * k + 1)) *
        ‖p.1‖ ^ (-((2 * k : ℕ) : ℝ))) :=
    ((EisensteinSeries.summable_one_div_norm_rpow hk2).subtype _).mul_left _
  have hfDeriv : ∀ p : {p : Fin 2 → ℤ // p ≠ 0}, ∀ D ∈ Metric.ball D₀ (ε₀ / 2),
      HasFDerivAt (fun W => opEisensteinTerm k W p) (opEisensteinFDerivTerm k D p) D := by
    intro p D hD
    obtain ⟨hPosD, hNormD⟩ := ball_strict_pos_im D₀ D hPos₀ hD
    have hUnit := (op_eis_linear_is_unit_and_norm_bound D (half_pos hε₀) hNormD hPosD p.2).1
    exact has_fderiv_at_op_eisenstein_term k D p hUnit
  have hfBound : ∀ p : {p : Fin 2 → ℤ // p ≠ 0}, ∀ D ∈ Metric.ball D₀ (ε₀ / 2),
      ‖opEisensteinFDerivTerm k D p‖ ≤
        ((2 * k : ℝ) * (opEisBoundConst (ε₀ / 2) (‖D₀‖ + ε₀ / 2)) ^ (2 * k + 1)) *
          ‖p.1‖ ^ (-((2 * k : ℕ) : ℝ)) := by
    intro p D hD
    obtain ⟨hPosD, hNormD⟩ := ball_strict_pos_im D₀ D hPos₀ hD
    have hBound := (op_eis_linear_is_unit_and_norm_bound D (half_pos hε₀) hNormD hPosD p.2).2
    have hpPos : 0 < ‖p.1‖ := norm_pos_iff.mpr p.2
    have hpEta : ![p.1 0, p.1 1] = p.1 := List.ofFn_inj.mp rfl
    have hp0Le : |(p.1 0 : ℝ)| ≤ ‖p.1‖ := by
      simpa [hpEta] using EisensteinSeries.abs_le_left_of_norm (p.1 1) (p.1 0)
    have hC0pos : 0 ≤ opEisBoundConst (ε₀ / 2) (‖D₀‖ + ε₀ / 2) := op_eis_bound_const_pos.le
    have hPowEq :
        ‖p.1‖ * (opEisBoundConst (ε₀ / 2) (‖D₀‖ + ε₀ / 2) / ‖p.1‖) ^ (2 * k + 1) =
          (opEisBoundConst (ε₀ / 2) (‖D₀‖ + ε₀ / 2)) ^ (2 * k + 1) *
            ‖p.1‖ ^ (-((2 * k : ℕ) : ℝ)) := by
      rw [div_pow, Real.rpow_neg hpPos.le, Real.rpow_natCast, pow_succ ‖p.1‖ (2 * k),
        ← mul_div_assoc, mul_comm ‖p.1‖ _, mul_div_mul_right _ _ hpPos.ne', div_eq_mul_inv]
    calc
      ‖opEisensteinFDerivTerm k D p‖
          ≤ (2 * k : ℝ) * |(p.1 0 : ℝ)| *
              ‖Ring.inverse (opEisLinear D (p.1 0) (p.1 1))‖ ^ (2 * k + 1) :=
            norm_opEisensteinFDerivTerm_le k D p
      _ ≤ (2 * k : ℝ) * ‖p.1‖ *
            (opEisBoundConst (ε₀ / 2) (‖D₀‖ + ε₀ / 2) / ‖p.1‖) ^ (2 * k + 1) := by
            gcongr
      _ = ((2 * k : ℝ) * (opEisBoundConst (ε₀ / 2) (‖D₀‖ + ε₀ / 2)) ^ (2 * k + 1)) *
            ‖p.1‖ ^ (-((2 * k : ℕ) : ℝ)) := by
            rw [mul_assoc, hPowEq, ← mul_assoc]
  have hf0 : Summable fun p => opEisensteinTerm k D₀ p :=
    summable_op_eisenstein k hk D₀ ⟨ε₀, hε₀, hPos₀⟩
  unfold opEisenstein opEisensteinFDeriv
  exact hasFDerivAt_tsum_of_isPreconnected (α := {p : Fin 2 → ℤ // p ≠ 0})
    (𝕜 := ℂ) (E := A) (F := A)
    (f := fun p W => opEisensteinTerm k W p)
    (f' := fun p D => opEisensteinFDerivTerm k D p)
    huSum hsOpen hsPre hfDeriv hfBound hD₀Mem hf0 hD₀Mem

/-- Commuting simplification of the Fréchet derivative of `opEisenstein`: when `V` commutes
with `D`, `U^(j+1) * (m • V) * U^(2k - j)` collapses to `m • V * U^(2k + 1)`. -/
theorem op_eisenstein_fderiv_comm (k : ℕ) (hk : 2 ≤ k) (D V : A)
    (hD : IsStrictPosIm D) (hVD : Commute V D) :
    opEisensteinFDeriv k D V =
      ∑' p : {p : Fin 2 → ℤ // p ≠ 0},
        -((2 * k : ℂ) • ((p.1 0 : ℂ) •
          (V * Ring.inverse (opEisLinear D (p.1 0) (p.1 1)) ^ (2 * k + 1)))) := by
  have hSum : Summable (opEisensteinFDerivTerm k D) :=
    summable_op_eisenstein_fderiv k hk D hD
  unfold opEisensteinFDeriv
  rw [show (∑' p : {p : Fin 2 → ℤ // p ≠ 0}, opEisensteinFDerivTerm k D p) V =
      ∑' p : {p : Fin 2 → ℤ // p ≠ 0}, opEisensteinFDerivTerm k D p V from
    (ContinuousLinearMap.apply ℂ A V).map_tsum hSum]
  refine tsum_congr fun p => ?_
  rw [op_eisenstein_fderiv_term_apply]
  let U := Ring.inverse (opEisLinear D (p.1 0) (p.1 1))
  have hVU : Commute V U :=
    commute_ring_inverse_right (commute_of_commute_center hVD (p.1 0) (p.1 1))
  have hTerm : ∀ j ∈ Finset.range (2 * k),
      U ^ (j + 1) * ((p.1 0 : ℂ) • V) * U ^ (2 * k - j) =
        (p.1 0 : ℂ) • (V * U ^ (2 * k + 1)) := fun j hj => by
    have hj_lt : j < 2 * k := Finset.mem_range.mp hj
    have hVUp : Commute V (U ^ (j + 1)) := hVU.pow_right (j + 1)
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, hVUp.eq.symm, mul_assoc, ← pow_add,
      show j + 1 + (2 * k - j) = 2 * k + 1 by omega]
  rw [Finset.sum_congr rfl hTerm, Finset.sum_const, Finset.card_range,
    ← Nat.cast_smul_eq_nsmul ℂ (2 * k)]
  dsimp [U]
  simp

omit [PartialOrder A] [StarOrderedRing A] in
/-- Telescoping commutator identity for each lattice mode `p`: evaluating the Fréchet
derivative along `[H, D]` produces the commutator `[H, U^(2k)]`. -/
private lemma op_eisenstein_fderiv_term_commutator (k : ℕ) (D H : A)
    (p : {p : Fin 2 → ℤ // p ≠ 0}) (hUnit : IsUnit (opEisLinear D (p.1 0) (p.1 1))) :
    opEisensteinFDerivTerm k D p (H * D - D * H) =
      H * opEisensteinTerm k D p - opEisensteinTerm k D p * H := by
  rcases hUnit with ⟨u, hu⟩
  let U : A := Ring.inverse (opEisLinear D (p.1 0) (p.1 1))
  have hUL : U * opEisLinear D (p.1 0) (p.1 1) = 1 := by
    dsimp [U]
    rw [← hu, Ring.inverse_unit, Units.inv_mul]
  have hUR : opEisLinear D (p.1 0) (p.1 1) * U = 1 := by
    dsimp [U]
    rw [← hu, Ring.inverse_unit, Units.mul_inv]
  have hHL : (p.1 0 : ℂ) • (H * D - D * H) =
      H * opEisLinear D (p.1 0) (p.1 1) - opEisLinear D (p.1 0) (p.1 1) * H := by
    unfold opEisLinear
    rw [mul_add, add_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one, one_mul]
    simp only [smul_sub]
    abel
  have hStep : ∀ j ∈ Finset.range (2 * k),
      -(U ^ (j + 1) * ((p.1 0 : ℂ) • (H * D - D * H)) * U ^ (2 * k - j)) =
        U ^ j * H * U ^ (2 * k - j) - U ^ (j + 1) * H * U ^ (2 * k - (j + 1)) := fun j hj => by
    have hj_lt : j < 2 * k := Finset.mem_range.mp hj
    have hMid :
        U * ((p.1 0 : ℂ) • (H * D - D * H)) * U = U * H - H * U := by
      rw [hHL]
      calc
        U * (H * opEisLinear D (p.1 0) (p.1 1) - opEisLinear D (p.1 0) (p.1 1) * H) * U
            = (U * H) * (opEisLinear D (p.1 0) (p.1 1) * U) -
                (U * opEisLinear D (p.1 0) (p.1 1)) * (H * U) := by noncomm_ring
        _ = U * H - H * U := by rw [hUR, hUL, mul_one, one_mul]
    have hU1 : U ^ (j + 1) = U ^ j * U := pow_succ U j
    have hU2 : U ^ (2 * k - j) = U * U ^ (2 * k - (j + 1)) := by
      rw [← pow_succ']
      congr 1
      omega
    calc
      -(U ^ (j + 1) * ((p.1 0 : ℂ) • (H * D - D * H)) * U ^ (2 * k - j))
          = -(U ^ j * (U * ((p.1 0 : ℂ) • (H * D - D * H)) * U) *
              U ^ (2 * k - (j + 1))) := by
            rw [hU1, hU2]
            noncomm_ring
      _ = -(U ^ j * (U * H - H * U) * U ^ (2 * k - (j + 1))) := by rw [hMid]
      _ = (U ^ j * H) * (U * U ^ (2 * k - (j + 1))) -
            (U ^ j * U) * H * U ^ (2 * k - (j + 1)) := by noncomm_ring
      _ = U ^ j * H * U ^ (2 * k - j) - U ^ (j + 1) * H * U ^ (2 * k - (j + 1)) := by
            rw [← hU2, ← hU1]
  rw [op_eisenstein_fderiv_term_apply, ← Finset.sum_neg_distrib]
  change (∑ j ∈ Finset.range (2 * k),
      -(U ^ (j + 1) * ((p.1 0 : ℂ) • (H * D - D * H)) * U ^ (2 * k - j))) =
    H * U ^ (2 * k) - U ^ (2 * k) * H
  rw [Finset.sum_congr rfl hStep, Finset.sum_range_sub' (fun j => U ^ j * H * U ^ (2 * k - j))]
  simp

/-- **Hochschild 1-Cocycle Bridge (`op_eisenstein_fderiv_hochschild`):**
1. Each `(p, j)`-mode of `opEisensteinFDeriv k D` evaluated along an inner derivation
   `X ↦ [H, X]` is an exact twisted Hochschild 1-cocycle (`twistedHochschildD1 = 0`),
   matching `-bimoduleHochschildCocycle` at resolvent weights via
   `weighted_inner_is_twisted_hochschild_cocycle` and
   `bimodule_hochschild_cocycle_is_twisted_cocycle`.
2. Globally, evaluating `opEisensteinFDeriv k D` along `[H, D]` equals `[H, opEisenstein k D]`,
   so `X ↦ opEisensteinFDeriv k D (X * D - D * X)` is an exact untwisted Hochschild 1-cocycle
   (`hochschildD1 ... = 0`). -/
theorem op_eisenstein_fderiv_hochschild (k : ℕ) (hk : 2 ≤ k) (D H : A)
    (hD : IsStrictPosIm D) :
    (∀ (p : {p : Fin 2 → ℤ // p ≠ 0}) (u : Aˣ),
        opEisLinear D (p.1 0) (p.1 1) = u → ∀ (j : ℕ) (x y : A),
        twistedHochschildD1 (u⁻¹ ^ (j + 1)) (u⁻¹ ^ (2 * k - j))
          (fun X =>
            Ring.inverse (opEisLinear D (p.1 0) (p.1 1)) ^ (j + 1) *
              (H * X - X * H) *
              Ring.inverse (opEisLinear D (p.1 0) (p.1 1)) ^ (2 * k - j))
          x y = 0) ∧
      (∀ (p : {p : Fin 2 → ℤ // p ≠ 0}) (u : Aˣ),
        opEisLinear D (p.1 0) (p.1 1) = u → ∀ (x y : A),
        twistedHochschildD1 u⁻¹ u⁻¹
          (fun X =>
            bimoduleHochschildCocycle (Ring.inverse (opEisLinear D (p.1 0) (p.1 1))) 1 H X)
          x y = 0) ∧
      (opEisensteinFDeriv k D (H * D - D * H) =
        H * opEisenstein k D - opEisenstein k D * H) ∧
      (∀ x y : A,
        hochschildD1 (fun X => opEisensteinFDeriv k D (X * D - D * X)) x y = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p u hu j x y
    have hEq :
        (fun X =>
          Ring.inverse (opEisLinear D (p.1 0) (p.1 1)) ^ (j + 1) *
            (H * X - X * H) *
            Ring.inverse (opEisLinear D (p.1 0) (p.1 1)) ^ (2 * k - j)) =
          (fun X => (↑(u⁻¹ ^ (j + 1)) : A) * (H * X - X * H) * (↑(u⁻¹ ^ (2 * k - j)) : A)) := by
      funext X
      rw [hu, Ring.inverse_unit, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
    rw [hEq]
    exact weighted_inner_is_twisted_hochschild_cocycle (u⁻¹ ^ (j + 1)) (u⁻¹ ^ (2 * k - j)) H x y
  · intro p u hu x y
    rw [hu, Ring.inverse_unit]
    exact bimodule_hochschild_cocycle_is_twisted_cocycle (↑u⁻¹ : A) 1 H u⁻¹ u⁻¹
      (by simp) rfl x y
  · obtain ⟨ε, hε, hPos⟩ := hD
    have hSumF := summable_op_eisenstein_fderiv k hk D ⟨ε, hε, hPos⟩
    have hSumE := summable_op_eisenstein k hk D ⟨ε, hε, hPos⟩
    have hUnit : ∀ p : {p : Fin 2 → ℤ // p ≠ 0}, IsUnit (opEisLinear D (p.1 0) (p.1 1)) :=
      fun p => (op_eis_linear_is_unit_and_norm_bound D hε le_rfl hPos p.2).1
    have hTerm : ∀ p : {p : Fin 2 → ℤ // p ≠ 0},
        opEisensteinFDerivTerm k D p (H * D - D * H) =
          H * opEisensteinTerm k D p - opEisensteinTerm k D p * H :=
      fun p => op_eisenstein_fderiv_term_commutator k D H p (hUnit p)
    have hLeft := ((ContinuousLinearMap.mul ℂ A H).map_tsum hSumE).symm
    have hRight := (((ContinuousLinearMap.mul ℂ A).flip H).map_tsum hSumE).symm
    have hL : (∑' p, H * opEisensteinTerm k D p) = H * opEisenstein k D := hLeft
    have hR : (∑' p, opEisensteinTerm k D p * H) = opEisenstein k D * H := hRight
    have hSumL : Summable fun p => H * opEisensteinTerm k D p := hSumE.mul_left H
    have hSumR : Summable fun p => opEisensteinTerm k D p * H := hSumE.mul_right H
    unfold opEisensteinFDeriv
    rw [show (∑' p : {p : Fin 2 → ℤ // p ≠ 0}, opEisensteinFDerivTerm k D p) (H * D - D * H) =
        ∑' p : {p : Fin 2 → ℤ // p ≠ 0}, opEisensteinFDerivTerm k D p (H * D - D * H) from
      (ContinuousLinearMap.apply ℂ A (H * D - D * H)).map_tsum hSumF]
    rw [tsum_congr hTerm, Summable.tsum_sub hSumL hSumR, hL, hR]
  · intro x y
    obtain ⟨ε, hε, hPos⟩ := hD
    have hSumF := summable_op_eisenstein_fderiv k hk D ⟨ε, hε, hPos⟩
    have hSumE := summable_op_eisenstein k hk D ⟨ε, hε, hPos⟩
    have hUnit : ∀ p : {p : Fin 2 → ℤ // p ≠ 0}, IsUnit (opEisLinear D (p.1 0) (p.1 1)) :=
      fun p => (op_eis_linear_is_unit_and_norm_bound D hε le_rfl hPos p.2).1
    have hComm : ∀ X : A,
        opEisensteinFDeriv k D (X * D - D * X) = X * opEisenstein k D - opEisenstein k D * X := by
      intro X
      have hTerm : ∀ p : {p : Fin 2 → ℤ // p ≠ 0},
          opEisensteinFDerivTerm k D p (X * D - D * X) =
            X * opEisensteinTerm k D p - opEisensteinTerm k D p * X :=
        fun p => op_eisenstein_fderiv_term_commutator k D X p (hUnit p)
      have hL : (∑' p, X * opEisensteinTerm k D p) = X * opEisenstein k D :=
        ((ContinuousLinearMap.mul ℂ A X).map_tsum hSumE).symm
      have hR : (∑' p, opEisensteinTerm k D p * X) = opEisenstein k D * X :=
        (((ContinuousLinearMap.mul ℂ A).flip X).map_tsum hSumE).symm
      unfold opEisensteinFDeriv
      rw [show (∑' p : {p : Fin 2 → ℤ // p ≠ 0}, opEisensteinFDerivTerm k D p) (X * D - D * X) =
          ∑' p : {p : Fin 2 → ℤ // p ≠ 0}, opEisensteinFDerivTerm k D p (X * D - D * X) from
        (ContinuousLinearMap.apply ℂ A (X * D - D * X)).map_tsum hSumF]
      rw [tsum_congr hTerm, Summable.tsum_sub (hSumE.mul_left X) (hSumE.mul_right X), hL, hR]
    unfold hochschildD1
    dsimp only
    rw [hComm y, hComm (x * y), hComm x]
    noncomm_ring

end FrechetAndHochschild

section NarainSiegelTheta

open Matrix InfoGeometry.GrandUnification InfoGeometry.Algebraic.GeneralizedNarainLattice

/-- Complex Hermitian spectral quadratic lower bound: if `B : Matrix (Fin n) (Fin n) ℂ` is
positive definite, then `∃ c > 0, ∀ v : Fin n → ℂ, c * ∑ i, ‖v i‖ ^ 2 ≤ (star v ⬝ᵥ B *ᵥ v).re`. -/
theorem hermitian_pos_def_quad_lower_bound {n : ℕ} {B : Matrix (Fin n) (Fin n) ℂ}
    (hB : B.PosDef) :
    ∃ c : ℝ, 0 < c ∧
      ∀ v : Fin n → ℂ, c * ∑ i : Fin n, ‖v i‖ ^ 2 ≤ (star v ⬝ᵥ (B *ᵥ v)).re := by
  by_cases hn : n = 0
  · subst hn
    exact ⟨1, one_pos, fun _ => by simp⟩
  · have hNonempty : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    have hHerm : B.IsHermitian := hB.isHermitian
    let c : ℝ := Finset.univ.inf' Finset.univ_nonempty hHerm.eigenvalues
    have hc : 0 < c := by
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty hHerm.eigenvalues
      dsimp [c]
      rw [hi₀]
      exact hB.eigenvalues_pos i₀
    refine ⟨c, hc, fun v => ?_⟩
    let U : Matrix (Fin n) (Fin n) ℂ := (hHerm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
    let w : Fin n → ℂ := (star U) *ᵥ v
    have hUUs : U * star U = 1 := Unitary.coe_mul_star_self hHerm.eigenvectorUnitary
    have hspec : B = U * Matrix.diagonal (Complex.ofReal ∘ hHerm.eigenvalues) * star U := by
      simpa [Unitary.conjStarAlgAut_apply, U] using hHerm.spectral_theorem
    have hstarU : star U = Uᴴ := rfl
    have hdotB :
        star v ⬝ᵥ (B *ᵥ v) =
          ∑ i : Fin n, (hHerm.eigenvalues i : ℂ) * (star (w i) * w i) := by
      conv_lhs => rw [hspec]
      calc
        star v ⬝ᵥ ((U * Matrix.diagonal (Complex.ofReal ∘ hHerm.eigenvalues) * star U) *ᵥ v)
            = star v ⬝ᵥ (U *ᵥ ((Matrix.diagonal (Complex.ofReal ∘ hHerm.eigenvalues)) *ᵥ w)) := by
              simp [w, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = ((star v) ᵥ* U) ⬝ᵥ ((Matrix.diagonal (Complex.ofReal ∘ hHerm.eigenvalues)) *ᵥ w) :=
              Matrix.dotProduct_mulVec _ _ _
        _ = star w ⬝ᵥ ((Matrix.diagonal (Complex.ofReal ∘ hHerm.eigenvalues)) *ᵥ w) := by
              have hleft : (star v) ᵥ* U = star w := by
                ext i
                simp only [Matrix.vecMul, dotProduct, Pi.star_apply, w, Matrix.mulVec,
                  Matrix.star_apply, RCLike.star_def, map_sum, map_mul, Complex.conj_conj]
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [mul_comm]
              rw [hleft]
        _ = ∑ i : Fin n, (hHerm.eigenvalues i : ℂ) * (star (w i) * w i) := by
              simp [dotProduct, Matrix.mulVec_diagonal]
              refine Finset.sum_congr rfl fun i _ => ?_
              ring
    have hdotB_re : (star v ⬝ᵥ (B *ᵥ v)).re = ∑ i : Fin n, hHerm.eigenvalues i * ‖w i‖ ^ 2 := by
      rw [hdotB, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hww : star (w i) * w i = ((‖w i‖ ^ 2 : ℝ) : ℂ) := by
        rw [RCLike.star_def, Complex.conj_mul']
        push_cast
        rfl
      rw [hww, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hdot1 : ∑ i : Fin n, ‖v i‖ ^ 2 = ∑ i : Fin n, ‖w i‖ ^ 2 := by
      have hv_re : (star v ⬝ᵥ v).re = ∑ i : Fin n, ‖v i‖ ^ 2 := by
        rw [dotProduct, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hvv : star (v i) * v i = ((‖v i‖ ^ 2 : ℝ) : ℂ) := by
          rw [RCLike.star_def, Complex.conj_mul']
          push_cast
          rfl
        dsimp only [Pi.star_apply]
        rw [hvv, Complex.ofReal_re]
      have hw_re : (star w ⬝ᵥ w).re = ∑ i : Fin n, ‖w i‖ ^ 2 := by
        rw [dotProduct, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hww : star (w i) * w i = ((‖w i‖ ^ 2 : ℝ) : ℂ) := by
          rw [RCLike.star_def, Complex.conj_mul']
          push_cast
          rfl
        dsimp only [Pi.star_apply]
        rw [hww, Complex.ofReal_re]
      have hvw : star v ⬝ᵥ v = star w ⬝ᵥ w := by
        have h1 : star v ⬝ᵥ v = star v ⬝ᵥ ((U * star U) *ᵥ v) := by
          rw [hUUs, Matrix.one_mulVec]
        rw [h1, ← Matrix.mulVec_mulVec]
        have hleft : (star v) ᵥ* U = star w := by
          ext i
          simp only [Matrix.vecMul, dotProduct, Pi.star_apply, w, Matrix.mulVec,
            Matrix.star_apply, RCLike.star_def, map_sum, map_mul, Complex.conj_conj]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [mul_comm]
        rw [Matrix.dotProduct_mulVec, hleft]
      rw [← hv_re, hvw, hw_re]
    rw [hdotB_re, hdot1, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hci : c ≤ hHerm.eigenvalues i := Finset.inf'_le _ (Finset.mem_univ i)
    exact mul_le_mul_of_nonneg_right hci (sq_nonneg _)

/-- For any complex matrix `Z` (not necessarily symmetric) and any real vector `v`,
the imaginary part of the quadratic form `vᵀ Z v` equals the real part of `vᵀ (opIm Z) v`. -/
lemma im_quad_form_eq_re_op_im {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℝ) :
    let vc : Fin n → ℂ := fun i => (v i : ℂ)
    (vc ⬝ᵥ (Z *ᵥ vc)).im = (vc ⬝ᵥ (opIm Z *ᵥ vc)).re := by
  intro vc
  have hstar_vc : star vc = vc := by
    ext i
    simp [vc]
  have hstar_quad : vc ⬝ᵥ ((star Z) *ᵥ vc) = star (vc ⬝ᵥ (Z *ᵥ vc)) := by
    calc
      vc ⬝ᵥ ((star Z) *ᵥ vc)
          = ∑ i : Fin n, vc i * ∑ j : Fin n, star (Z j i) * vc j := by
            simp [dotProduct, Matrix.mulVec, Matrix.star_apply]
      _ = ∑ i : Fin n, ∑ j : Fin n, star (vc j * Z j i * vc i) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            have hvc : ∀ r : Fin n, star (vc r) = vc r := fun r => by simp [vc]
            rw [star_mul, star_mul, hvc i, hvc j]
      _ = star (∑ j : Fin n, ∑ i : Fin n, vc j * Z j i * vc i) := by
            rw [Finset.sum_comm]
            simp only [star_sum]
      _ = star (vc ⬝ᵥ (Z *ᵥ vc)) := by
            simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, star_sum, star_mul, mul_assoc]
  have hOpImQuad :
      vc ⬝ᵥ (opIm Z *ᵥ vc) =
        (-(Complex.I / 2 : ℂ)) * (vc ⬝ᵥ (Z *ᵥ vc) - star (vc ⬝ᵥ (Z *ᵥ vc))) := by
    unfold opIm opKernel
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.sub_mulVec, dotProduct_sub,
      hstar_quad]
  rw [hOpImQuad, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.star_def,
    Complex.conj_re, Complex.conj_im]
  norm_num
  ring

private lemma summable_fin_pi_prod {f : ℤ → ℝ} (hf : ∀ k, 0 ≤ f k) (hsum : Summable f) :
    ∀ n : ℕ, Summable fun v : Fin n → ℤ => ∏ i : Fin n, f (v i) := by
  intro n
  induction n with
  | zero => exact summable_of_hasFiniteSupport (Set.toFinite _)
  | succ n ih =>
    let e : (ℤ × (Fin n → ℤ)) ≃ (Fin (n + 1) → ℤ) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun v => (v 0, fun i => v i.succ)
        left_inv := fun p => by ext <;> simp
        right_inv := fun v => by ext i; refine Fin.cases rfl (fun _ => rfl) i }
    have hprod_eq :
        (fun p : ℤ × (Fin n → ℤ) => ∏ i : Fin (n + 1), f (e p i)) =
          fun p : ℤ × (Fin n → ℤ) => f p.1 * ∏ i : Fin n, f (p.2 i) := by
      funext p
      simp [e, Fin.prod_univ_succ]
    have hnonneg : ∀ v : Fin n → ℤ, 0 ≤ ∏ i : Fin n, f (v i) :=
      fun _ => Finset.prod_nonneg fun _ _ => hf _
    have hs : Summable fun p : ℤ × (Fin n → ℤ) => ∏ i : Fin (n + 1), f (e p i) := by
      rw [hprod_eq]
      exact (summable_prod_of_nonneg fun p : ℤ × (Fin n → ℤ) =>
        mul_nonneg (hf p.1) (hnonneg p.2)).2
        ⟨fun k => ih.mul_left (f k),
         by simpa only [ih.tsum_mul_left] using
           hsum.mul_right (∑' v : Fin n → ℤ, ∏ i : Fin n, f (v i))⟩
    exact e.summable_iff.mp hs

private lemma summable_exp_neg_sq (c : ℝ) (hc : 0 < c) :
    Summable fun k : ℤ => Real.exp (-c * (k : ℝ) ^ 2) := by
  let y : ℝ := Real.exp (-c)
  have hy0 : 0 ≤ y := (Real.exp_pos _).le
  have hy1 : y < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc)
  have hmaj : Summable fun k : ℤ => y ^ k.natAbs := by
    rw [summable_int_iff_summable_nat_and_neg]
    exact ⟨by simpa using summable_geometric_of_lt_one hy0 hy1,
      by simpa using summable_geometric_of_lt_one hy0 hy1⟩
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun k => ?_) hmaj
  have hk_le : (k.natAbs : ℝ) ≤ (k : ℝ) ^ 2 := by
    have h1 : (k.natAbs : ℤ) ≤ k ^ 2 := by
      rw [← Int.natAbs_sq]
      exact_mod_cast (by rw [pow_two]; exact Nat.le_mul_self k.natAbs)
    simpa using (Int.cast_le (R := ℝ)).mpr h1
  have hy_eq : y ^ k.natAbs = Real.exp (-c * (k.natAbs : ℝ)) := by
    simp only [y, ← Real.exp_nat_mul]
    congr 1
    ring
  rw [hy_eq, Real.exp_le_exp]
  nlinarith

/-- General `n`-dimensional matrix theta term `exp(π i (vᵀ Z v + 2 vᵀ D))`. -/
def opMatrixThetaTerm (n : ℕ) (Z : Matrix (Fin n) (Fin n) ℂ) (D : Fin n → ℂ)
    (v : Fin n → ℤ) : ℂ :=
  Complex.exp
    (Real.pi * Complex.I *
      ((fun i => (v i : ℂ)) ⬝ᵥ (Z *ᵥ fun i => (v i : ℂ)) + 2 * ((fun i => (v i : ℂ)) ⬝ᵥ D)))

/-- General `n`-dimensional shifted matrix theta series `Θ(Z; D)`. -/
def opMatrixTheta (n : ℕ) (Z : Matrix (Fin n) (Fin n) ℂ) (D : Fin n → ℂ) : ℂ :=
  ∑' v : Fin n → ℤ, opMatrixThetaTerm n Z D v

/-- Narain–Siegel theta series `Θ_{Γ^{d,d}}(Z; D)` on `Fin (d * 2)` matching
`SplitOrthogonalZ d` and `standardHyperbolicGram d`. -/
def opNarainTheta (d : ℕ) (Z : Matrix (Fin (d * 2)) (Fin (d * 2)) ℂ)
    (D : Fin (d * 2) → ℂ) : ℂ :=
  opMatrixTheta (d * 2) Z D

/-- `Fin (2 * d)`-indexed alias via `finCongr (Nat.mul_comm 2 d)`. -/
def opNarainThetaTwoD (d : ℕ) (Z : Matrix (Fin (2 * d)) (Fin (2 * d)) ℂ)
    (D : Fin (2 * d) → ℂ) : ℂ :=
  opMatrixTheta (2 * d) Z D

theorem op_narain_theta_two_d_eq (d : ℕ) (Z : Matrix (Fin (2 * d)) (Fin (2 * d)) ℂ)
    (D : Fin (2 * d) → ℂ) :
    opNarainThetaTwoD d Z D =
      opNarainTheta d (Z.reindex (finCongr (Nat.mul_comm 2 d)) (finCongr (Nat.mul_comm 2 d)))
        (D ∘ (finCongr (Nat.mul_comm 2 d)).symm) := by
  let e : (Fin (2 * d) → ℤ) ≃ (Fin (d * 2) → ℤ) :=
    Equiv.piCongrLeft' (fun _ => ℤ) (finCongr (Nat.mul_comm 2 d))
  have hterm : ∀ v : Fin (2 * d) → ℤ,
      opMatrixThetaTerm (2 * d) Z D v =
        opMatrixThetaTerm (d * 2)
          (Z.reindex (finCongr (Nat.mul_comm 2 d)) (finCongr (Nat.mul_comm 2 d)))
          (D ∘ (finCongr (Nat.mul_comm 2 d)).symm) (e v) := by
    intro v
    unfold opMatrixThetaTerm
    congr 2
    have hq :
        (fun i => (v i : ℂ)) ⬝ᵥ (Z *ᵥ fun i => (v i : ℂ)) =
          (fun i => (e v i : ℂ)) ⬝ᵥ
            (Z.reindex (finCongr (Nat.mul_comm 2 d)) (finCongr (Nat.mul_comm 2 d)) *ᵥ
              fun i => (e v i : ℂ)) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.reindex_apply, Matrix.submatrix_apply, e]
      rw [← (finCongr (Nat.mul_comm 2 d)).sum_comp]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← (finCongr (Nat.mul_comm 2 d)).sum_comp]
      simp [Equiv.piCongrLeft'_apply]
    have hd :
        (fun i => (v i : ℂ)) ⬝ᵥ D =
          (fun i => (e v i : ℂ)) ⬝ᵥ (D ∘ (finCongr (Nat.mul_comm 2 d)).symm) := by
      simp only [dotProduct, Function.comp_apply, e]
      rw [← (finCongr (Nat.mul_comm 2 d)).sum_comp]
      simp [Equiv.piCongrLeft'_apply]
    rw [hq, hd]
  unfold opNarainThetaTwoD opNarainTheta opMatrixTheta
  rw [tsum_congr hterm]
  exact e.tsum_eq
    (opMatrixThetaTerm (d * 2)
      (Z.reindex (finCongr (Nat.mul_comm 2 d)) (finCongr (Nat.mul_comm 2 d)))
      (D ∘ (finCongr (Nat.mul_comm 2 d)).symm))

/-- Bridge to `SiegelModularFormsBridge.siegelTheta` at `D = 0`. -/
theorem op_narain_theta_eq_siegel_theta (d : ℕ) (τ : SiegelUpperHalfSpace (d * 2)) :
    opNarainTheta d τ.val 0 = siegelTheta (d * 2) τ := by
  unfold opNarainTheta opMatrixTheta opMatrixThetaTerm siegelTheta siegelThetaTerm
  refine tsum_congr fun v => ?_
  have hquad :
      ((fun i => (v i : ℂ)) ⬝ᵥ (τ.val *ᵥ fun i => (v i : ℂ)) +
          2 * ((fun i => (v i : ℂ)) ⬝ᵥ (0 : Fin (d * 2) → ℂ))) =
        ∑ i : Fin (d * 2), ∑ j : Fin (d * 2), (v i : ℂ) * τ.val i j * (v j : ℂ) := by
    simp only [dotProduct, Matrix.mulVec, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
      add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hquad]

/-- Unconditional norm summability of `opMatrixThetaTerm n Z D` when `(opIm Z).PosDef`. -/
theorem summable_norm_op_matrix_theta (n : ℕ) (Z : Matrix (Fin n) (Fin n) ℂ)
    (D : Fin n → ℂ) (hZ : (opIm Z).PosDef) :
    Summable fun v : Fin n → ℤ => ‖opMatrixThetaTerm n Z D v‖ := by
  obtain ⟨c, hc, hbound⟩ := hermitian_pos_def_quad_lower_bound hZ
  have hsum1 : Summable fun k : ℤ => Real.exp (-(Real.pi * c / 2) * (k : ℝ) ^ 2) :=
    summable_exp_neg_sq (Real.pi * c / 2) (by positivity)
  let C_D : ℝ := Real.exp (∑ i : Fin n, (2 * Real.pi / c) * (D i).im ^ 2)
  have hmaj : Summable fun v : Fin n → ℤ =>
      C_D * ∏ i : Fin n, Real.exp (-(Real.pi * c / 2) * (v i : ℝ) ^ 2) :=
    (summable_fin_pi_prod (fun _ => (Real.exp_pos _).le) hsum1 n).mul_left C_D
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun v => ?_) hmaj
  let vc : Fin n → ℂ := fun i => (v i : ℂ)
  have hQuadLower :
      c * ∑ i : Fin n, (v i : ℝ) ^ 2 ≤ (vc ⬝ᵥ (Z *ᵥ vc)).im := by
    have h1 := hbound vc
    have h2 : ∑ i : Fin n, ‖vc i‖ ^ 2 = ∑ i : Fin n, (v i : ℝ) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [vc]
    have hstar : star vc = vc := by ext i; simp [vc]
    rw [h2, hstar] at h1
    simpa [vc] using h1.trans_eq (im_quad_form_eq_re_op_im Z (fun i => (v i : ℝ))).symm
  have hDIm : (vc ⬝ᵥ D).im = ∑ i : Fin n, (v i : ℝ) * (D i).im := by
    rw [dotProduct, Complex.im_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [vc, Complex.mul_im]
  have hRe :
      (Real.pi * Complex.I * (vc ⬝ᵥ (Z *ᵥ vc) + 2 * (vc ⬝ᵥ D))).re =
        -Real.pi * (vc ⬝ᵥ (Z *ᵥ vc)).im - 2 * Real.pi * ∑ i : Fin n, (v i : ℝ) * (D i).im := by
    rw [Complex.mul_re]
    have hre0 : (Real.pi * Complex.I : ℂ).re = 0 := by simp
    have him0 : (Real.pi * Complex.I : ℂ).im = Real.pi := by simp
    rw [hre0, him0, zero_mul, zero_sub, Complex.add_im, Complex.mul_im]
    simp only [Complex.re_ofNat, Complex.im_ofNat, zero_mul, add_zero, hDIm]
    ring
  have hYoung :
      -2 * Real.pi * ∑ i : Fin n, (v i : ℝ) * (D i).im ≤
        ∑ i : Fin n, ((Real.pi * c / 2) * (v i : ℝ) ^ 2 + (2 * Real.pi / c) * (D i).im ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hSq : 0 ≤ (Real.pi / (2 * c)) * (c * (v i : ℝ) + 2 * (D i).im) ^ 2 := by positivity
    have hExpand :
        (Real.pi / (2 * c)) * (c * (v i : ℝ) + 2 * (D i).im) ^ 2 =
          ((Real.pi * c / 2) * (v i : ℝ) ^ 2 + (2 * Real.pi / c) * (D i).im ^ 2) -
            (-2 * Real.pi * ((v i : ℝ) * (D i).im)) := by
      field_simp [hc.ne']
      ring
    linarith
  have hExponent :
      (Real.pi * Complex.I * (vc ⬝ᵥ (Z *ᵥ vc) + 2 * (vc ⬝ᵥ D))).re ≤
        (∑ i : Fin n, (2 * Real.pi / c) * (D i).im ^ 2) +
          ∑ i : Fin n, -(Real.pi * c / 2) * (v i : ℝ) ^ 2 := by
    rw [hRe]
    have hQ : -Real.pi * (vc ⬝ᵥ (Z *ᵥ vc)).im ≤ -Real.pi * c * ∑ i : Fin n, (v i : ℝ) ^ 2 := by
      nlinarith [Real.pi_pos, hQuadLower]
    have hSplit :
        ∑ i : Fin n, ((Real.pi * c / 2) * (v i : ℝ) ^ 2 + (2 * Real.pi / c) * (D i).im ^ 2) =
          (∑ i : Fin n, (Real.pi * c / 2) * (v i : ℝ) ^ 2) +
            (∑ i : Fin n, (2 * Real.pi / c) * (D i).im ^ 2) := Finset.sum_add_distrib
    have hHalf :
        -Real.pi * c * ∑ i : Fin n, (v i : ℝ) ^ 2 +
            ∑ i : Fin n, (Real.pi * c / 2) * (v i : ℝ) ^ 2 =
          ∑ i : Fin n, -(Real.pi * c / 2) * (v i : ℝ) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    linarith
  rw [opMatrixThetaTerm, Complex.norm_exp]
  refine (Real.exp_le_exp.mpr hExponent).trans_eq ?_
  rw [Real.exp_add, Real.exp_sum (s := Finset.univ)
    (f := fun i => -(Real.pi * c / 2) * (v i : ℝ) ^ 2)]

/-- Unconditional convergence of `opMatrixTheta n Z D` when `(opIm Z).PosDef`. -/
theorem summable_op_matrix_theta (n : ℕ) (Z : Matrix (Fin n) (Fin n) ℂ)
    (D : Fin n → ℂ) (hZ : (opIm Z).PosDef) :
    Summable (opMatrixThetaTerm n Z D) :=
  Summable.of_norm (summable_norm_op_matrix_theta n Z D hZ)

/-- Unconditional convergence of `opNarainTheta d Z D` when `(opIm Z).PosDef`. -/
theorem summable_op_narain_theta (d : ℕ) (Z : Matrix (Fin (d * 2)) (Fin (d * 2)) ℂ)
    (D : Fin (d * 2) → ℂ) (hZ : (opIm Z).PosDef) :
    Summable (opMatrixThetaTerm (d * 2) Z D) :=
  summable_op_matrix_theta (d * 2) Z D hZ

/-- Operator-valued Narain–Siegel theta kernel valued in any `[CStarAlgebra A]`,
for `Z : Matrix (Fin (d * 2)) (Fin (d * 2)) ℂ` and `D : Fin (d * 2) → A`. -/
def opNarainThetaOpTerm {A : Type*} [CStarAlgebra A] (d : ℕ)
    (Z : Matrix (Fin (d * 2)) (Fin (d * 2)) ℂ) (D : Fin (d * 2) → A)
    (v : Fin (d * 2) → ℤ) : A :=
  NormedSpace.exp
    ((Real.pi * Complex.I * ((fun i => (v i : ℂ)) ⬝ᵥ (Z *ᵥ fun i => (v i : ℂ)))) • (1 : A) +
      (2 * Real.pi * Complex.I) • ∑ i : Fin (d * 2), (v i : ℂ) • D i)

/-- Operator-valued Narain–Siegel theta series `Θ_{Γ^{d,d}}(Z; D)` in `[CStarAlgebra A]`. -/
def opNarainThetaOp {A : Type*} [CStarAlgebra A] (d : ℕ)
    (Z : Matrix (Fin (d * 2)) (Fin (d * 2)) ℂ) (D : Fin (d * 2) → A) : A :=
  ∑' v : Fin (d * 2) → ℤ, opNarainThetaOpTerm d Z D v

private lemma norm_exp_le_real_exp_norm {A : Type*} [CStarAlgebra A] (x : A) :
    ‖NormedSpace.exp x‖ ≤ Real.exp ‖x‖ := by
  by_cases h1 : (1 : A) = 0
  · have hTriv : Subsingleton A :=
      ⟨fun a b => by rw [← one_mul a, h1, zero_mul, ← one_mul b, h1, zero_mul]⟩
    rw [Subsingleton.elim (NormedSpace.exp x) 0, norm_zero]
    exact (Real.exp_pos _).le
  · have hNormOne : ‖(1 : A)‖ = 1 := by
      have hsq : ‖(1 : A)‖ = ‖(1 : A)‖ * ‖(1 : A)‖ := by
        simpa using (CStarRing.norm_star_mul_self (x := (1 : A)))
      have hpos : 0 < ‖(1 : A)‖ := norm_pos_iff.mpr h1
      nlinarith
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ), Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
    have hSumR : Summable fun n : ℕ => ((Nat.factorial n : ℝ)⁻¹) • ‖x‖ ^ n :=
      NormedSpace.expSeries_summable' ‖x‖
    have hSumC : Summable fun n : ℕ => ‖((Nat.factorial n : ℂ)⁻¹) • x ^ n‖ :=
      NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) x
    calc
      ‖∑' n : ℕ, ((Nat.factorial n : ℂ)⁻¹) • x ^ n‖
          ≤ ∑' n : ℕ, ‖((Nat.factorial n : ℂ)⁻¹) • x ^ n‖ := norm_tsum_le_tsum_norm hSumC
      _ ≤ ∑' n : ℕ, ((Nat.factorial n : ℝ)⁻¹) • ‖x‖ ^ n := by
            refine hSumC.tsum_le_tsum (fun n => ?_) hSumR
            rw [norm_smul, smul_eq_mul, norm_inv, Complex.norm_natCast]
            refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
            cases n with
            | zero => simp [hNormOne]
            | succ m => exact norm_pow_le' x (Nat.succ_pos m)

/-- Unconditional convergence of `opNarainThetaOp d Z D` in `[CStarAlgebra A]`
when `(opIm Z).PosDef`. -/
theorem summable_op_narain_theta_op {A : Type*} [CStarAlgebra A] (d : ℕ)
    (Z : Matrix (Fin (d * 2)) (Fin (d * 2)) ℂ) (D : Fin (d * 2) → A)
    (hZ : (opIm Z).PosDef) :
    Summable (opNarainThetaOpTerm d Z D) := by
  obtain ⟨c, hc, hbound⟩ := hermitian_pos_def_quad_lower_bound hZ
  have hsum1 : Summable fun k : ℤ => Real.exp (-(Real.pi * c / 2) * (k : ℝ) ^ 2) :=
    summable_exp_neg_sq (Real.pi * c / 2) (by positivity)
  let C_D : ℝ := Real.exp (∑ i : Fin (d * 2), (2 * Real.pi / c) * ‖D i‖ ^ 2)
  have hmaj : Summable fun v : Fin (d * 2) → ℤ =>
      C_D * ∏ i : Fin (d * 2), Real.exp (-(Real.pi * c / 2) * (v i : ℝ) ^ 2) :=
    (summable_fin_pi_prod (fun _ => (Real.exp_pos _).le) hsum1 (d * 2)).mul_left C_D
  refine Summable.of_norm_bounded hmaj fun v => ?_
  let vc : Fin (d * 2) → ℂ := fun i => (v i : ℂ)
  let q : ℂ := Real.pi * Complex.I * (vc ⬝ᵥ (Z *ᵥ vc))
  let B : A := (2 * Real.pi * Complex.I) • ∑ i : Fin (d * 2), (v i : ℂ) • D i
  have hComm : Commute (q • (1 : A)) B := by
    rw [Algebra.smul_def, mul_one]
    exact Algebra.commutes q B
  have hExpSplit :
      NormedSpace.exp (q • (1 : A) + B) = Complex.exp q • NormedSpace.exp B := by
    rw [NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℂ) hComm
      ((NormedSpace.expSeries_radius_eq_top ℂ A).symm ▸ edist_lt_top _ _)
      ((NormedSpace.expSeries_radius_eq_top ℂ A).symm ▸ edist_lt_top _ _)]
    have hExpScalar : NormedSpace.exp (q • (1 : A)) = Complex.exp q • (1 : A) := by
      rw [← Algebra.algebraMap_eq_smul_one,
        ← NormedSpace.algebraMap_exp_comm (𝕂 := ℂ) (𝔸 := A) q,
        Complex.exp_eq_exp_ℂ, Algebra.algebraMap_eq_smul_one]
    rw [hExpScalar, Algebra.smul_mul_assoc, one_mul]
  have hNormB : ‖B‖ ≤ 2 * Real.pi * ∑ i : Fin (d * 2), |(v i : ℝ)| * ‖D i‖ := by
    dsimp [B]
    rw [norm_smul, Complex.norm_mul, Complex.norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Complex.norm_I, mul_one, Real.norm_of_nonneg Real.pi_pos.le]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc
      ‖∑ i : Fin (d * 2), (v i : ℂ) • D i‖
          ≤ ∑ i : Fin (d * 2), ‖(v i : ℂ) • D i‖ := norm_sum_le _ _
      _ = ∑ i : Fin (d * 2), |(v i : ℝ)| * ‖D i‖ := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [norm_smul, Complex.norm_intCast]
  have hQuadLower :
      c * ∑ i : Fin (d * 2), (v i : ℝ) ^ 2 ≤ (vc ⬝ᵥ (Z *ᵥ vc)).im := by
    have h1 := hbound vc
    have h2 : ∑ i : Fin (d * 2), ‖vc i‖ ^ 2 = ∑ i : Fin (d * 2), (v i : ℝ) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => by simp [vc]
    have hstar : star vc = vc := by ext i; simp [vc]
    rw [h2, hstar] at h1
    simpa [vc] using h1.trans_eq (im_quad_form_eq_re_op_im Z (fun i => (v i : ℝ))).symm
  have hqRe : q.re = -Real.pi * (vc ⬝ᵥ (Z *ᵥ vc)).im := by
    dsimp [q]
    rw [Complex.mul_re]
    simp
  have hYoung :
      2 * Real.pi * ∑ i : Fin (d * 2), |(v i : ℝ)| * ‖D i‖ ≤
        ∑ i : Fin (d * 2), ((Real.pi * c / 2) * (v i : ℝ) ^ 2 + (2 * Real.pi / c) * ‖D i‖ ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hSq : 0 ≤ (Real.pi / (2 * c)) * (c * |(v i : ℝ)| - 2 * ‖D i‖) ^ 2 := by positivity
    have hExpand :
        (Real.pi / (2 * c)) * (c * |(v i : ℝ)| - 2 * ‖D i‖) ^ 2 =
          ((Real.pi * c / 2) * (v i : ℝ) ^ 2 + (2 * Real.pi / c) * ‖D i‖ ^ 2) -
            (2 * Real.pi * (|(v i : ℝ)| * ‖D i‖)) := by
      rw [← sq_abs (v i : ℝ)]
      field_simp [hc.ne']
      ring
    linarith
  have hNormTerm : ‖opNarainThetaOpTerm d Z D v‖ ≤ Real.exp (q.re + ‖B‖) := by
    unfold opNarainThetaOpTerm
    change ‖NormedSpace.exp (q • (1 : A) + B)‖ ≤ Real.exp (q.re + ‖B‖)
    rw [hExpSplit, norm_smul, Complex.norm_exp, Real.exp_add]
    exact mul_le_mul_of_nonneg_left (norm_exp_le_real_exp_norm B) (Real.exp_pos _).le
  have hExpBound :
      q.re + ‖B‖ ≤
        (∑ i : Fin (d * 2), (2 * Real.pi / c) * ‖D i‖ ^ 2) +
          ∑ i : Fin (d * 2), -(Real.pi * c / 2) * (v i : ℝ) ^ 2 := by
    have hQ : -Real.pi * (vc ⬝ᵥ (Z *ᵥ vc)).im ≤
        -Real.pi * c * ∑ i : Fin (d * 2), (v i : ℝ) ^ 2 := by
      nlinarith [Real.pi_pos, hQuadLower]
    have hSplit :
        ∑ i : Fin (d * 2), ((Real.pi * c / 2) * (v i : ℝ) ^ 2 + (2 * Real.pi / c) * ‖D i‖ ^ 2) =
          (∑ i : Fin (d * 2), (Real.pi * c / 2) * (v i : ℝ) ^ 2) +
            (∑ i : Fin (d * 2), (2 * Real.pi / c) * ‖D i‖ ^ 2) := Finset.sum_add_distrib
    have hHalf :
        -Real.pi * c * ∑ i : Fin (d * 2), (v i : ℝ) ^ 2 +
            ∑ i : Fin (d * 2), (Real.pi * c / 2) * (v i : ℝ) ^ 2 =
          ∑ i : Fin (d * 2), -(Real.pi * c / 2) * (v i : ℝ) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    linarith [hqRe, hNormB, hYoung, hQ, hSplit, hHalf]
  refine hNormTerm.trans ((Real.exp_le_exp.mpr hExpBound).trans_eq ?_)
  rw [Real.exp_add, Real.exp_sum (s := Finset.univ)
    (f := fun i => -(Real.pi * c / 2) * (v i : ℝ) ^ 2)]

private lemma narain_op_term_arg (q l : ℂ) :
    Real.pi * Complex.I * q + 2 * Real.pi * Complex.I * l =
      Real.pi * Complex.I * (q + 2 * l) := by ring

private lemma narain_even_shift_exp_arg (q l : ℂ) (m : ℤ) :
    Real.pi * Complex.I * (q + ((2 * m : ℤ) : ℂ) + 2 * l) =
      Real.pi * Complex.I * (q + 2 * l) + (m : ℂ) * (2 * Real.pi * Complex.I) := by
  push_cast
  ring

/-- On scalar shifts `D i = (dc i) • 1`, `opNarainThetaOp` reduces to `opNarainTheta`. -/
theorem op_narain_theta_op_scalar {A : Type*} [CStarAlgebra A] (d : ℕ)
    (Z : Matrix (Fin (d * 2)) (Fin (d * 2)) ℂ) (dc : Fin (d * 2) → ℂ)
    (hZ : (opIm Z).PosDef) :
    opNarainThetaOp d Z (fun i => (dc i) • (1 : A)) = (opNarainTheta d Z dc) • (1 : A) := by
  have hSum := summable_op_narain_theta d Z dc hZ
  have hTerm : ∀ v : Fin (d * 2) → ℤ,
      opNarainThetaOpTerm d Z (fun i => (dc i) • (1 : A)) v =
        (opMatrixThetaTerm (d * 2) Z dc v) • (1 : A) := by
    intro v
    unfold opNarainThetaOpTerm opMatrixThetaTerm
    have hSum1 :
        (∑ i : Fin (d * 2), (v i : ℂ) • ((dc i) • (1 : A))) =
          (∑ i : Fin (d * 2), (v i : ℂ) * dc i) • (1 : A) := by
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul]
    rw [hSum1, smul_smul, ← add_smul, ← Algebra.algebraMap_eq_smul_one,
      ← NormedSpace.algebraMap_exp_comm (𝕂 := ℂ) (𝔸 := A),
      Complex.exp_eq_exp_ℂ, Algebra.algebraMap_eq_smul_one]
    congr 1
    congr 1
    exact narain_op_term_arg _ _
  unfold opNarainThetaOp opNarainTheta opMatrixTheta
  rw [tsum_congr hTerm]
  exact ((ContinuousLinearMap.toSpanSingleton ℂ (1 : A)).map_tsum hSum).symm

/-- **`O(d, d; ℤ)` Equivariance of Operator Narain–Siegel Theta Series:**
for every `g : SplitOrthogonalZ d`,
`Θ(Z; D) = Θ(gᵀ Z g; gᵀ D)`. -/
theorem op_narain_theta_split_orthogonal_equivariant (d : ℕ) (g : SplitOrthogonalZ d)
    (Z : Matrix (Fin (d * 2)) (Fin (d * 2)) ℂ) (D : Fin (d * 2) → ℂ) :
    let gC : Matrix (Fin (d * 2)) (Fin (d * 2)) ℂ := g.1.map (Int.cast : ℤ → ℂ)
    opNarainTheta d Z D = opNarainTheta d (gCᵀ * Z * gC) (gCᵀ *ᵥ D) := by
  intro gC
  let e : (Fin (d * 2) → ℤ) ≃ (Fin (d * 2) → ℤ) :=
    { toFun := fun v => g.1 *ᵥ v
      invFun := fun w => (g⁻¹).1 *ᵥ w
      left_inv := fun v => by
        dsimp only
        rw [Matrix.mulVec_mulVec, ← SplitOrthogonalZ.mul_val, inv_mul_cancel,
          SplitOrthogonalZ.one_val, Matrix.one_mulVec]
      right_inv := fun w => by
        dsimp only
        rw [Matrix.mulVec_mulVec, ← SplitOrthogonalZ.mul_val, mul_inv_cancel,
          SplitOrthogonalZ.one_val, Matrix.one_mulVec] }
  have hterm : ∀ v : Fin (d * 2) → ℤ,
      opMatrixThetaTerm (d * 2) (gCᵀ * Z * gC) (gCᵀ *ᵥ D) v =
        opMatrixThetaTerm (d * 2) Z D (e v) := by
    intro v
    unfold opMatrixThetaTerm
    congr 2
    have hvec : ∀ i : Fin (d * 2),
        (gC *ᵥ fun j => (v j : ℂ)) i = (e v i : ℂ) := fun i => by
      simp [gC, e, Matrix.mulVec, dotProduct]
    have hq :
        (fun i => (v i : ℂ)) ⬝ᵥ ((gCᵀ * Z * gC) *ᵥ fun i => (v i : ℂ)) =
          (fun i => (e v i : ℂ)) ⬝ᵥ (Z *ᵥ fun i => (e v i : ℂ)) := by
      calc
        (fun i => (v i : ℂ)) ⬝ᵥ ((gCᵀ * Z * gC) *ᵥ fun i => (v i : ℂ))
            = (fun i => (v i : ℂ)) ⬝ᵥ (gCᵀ *ᵥ (Z *ᵥ (gC *ᵥ fun i => (v i : ℂ)))) := by
              simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = ((fun i => (v i : ℂ)) ᵥ* gCᵀ) ⬝ᵥ (Z *ᵥ (gC *ᵥ fun i => (v i : ℂ))) :=
              Matrix.dotProduct_mulVec _ _ _
        _ = (gC *ᵥ fun i => (v i : ℂ)) ⬝ᵥ (Z *ᵥ (gC *ᵥ fun i => (v i : ℂ))) := by
              rw [Matrix.vecMul_transpose]
        _ = (fun i => (e v i : ℂ)) ⬝ᵥ (Z *ᵥ fun i => (e v i : ℂ)) := by
              simp_rw [funext hvec]
    have hd :
        (fun i => (v i : ℂ)) ⬝ᵥ (gCᵀ *ᵥ D) = (fun i => (e v i : ℂ)) ⬝ᵥ D := by
      calc
        (fun i => (v i : ℂ)) ⬝ᵥ (gCᵀ *ᵥ D)
            = ((fun i => (v i : ℂ)) ᵥ* gCᵀ) ⬝ᵥ D := Matrix.dotProduct_mulVec _ _ _
        _ = (gC *ᵥ fun i => (v i : ℂ)) ⬝ᵥ D := by rw [Matrix.vecMul_transpose]
        _ = (fun i => (e v i : ℂ)) ⬝ᵥ D := by simp_rw [funext hvec]
    rw [hq, hd]
  unfold opNarainTheta opMatrixTheta
  symm
  rw [tsum_congr hterm]
  exact e.tsum_eq (opMatrixThetaTerm (d * 2) Z D)

/-- Even-diagonal translation invariance `Θ(Z + 2 • 1; D) = Θ(Z; D)`. -/
theorem op_narain_theta_shift_two_one (d : ℕ)
    (Z : Matrix (Fin (d * 2)) (Fin (d * 2)) ℂ) (D : Fin (d * 2) → ℂ) :
    opNarainTheta d (Z + (2 : ℂ) • (1 : Matrix (Fin (d * 2)) (Fin (d * 2)) ℂ)) D =
      opNarainTheta d Z D := by
  have hterm : ∀ v : Fin (d * 2) → ℤ,
      opMatrixThetaTerm (d * 2)
          (Z + (2 : ℂ) • (1 : Matrix (Fin (d * 2)) (Fin (d * 2)) ℂ)) D v =
        opMatrixThetaTerm (d * 2) Z D v := by
    intro v
    unfold opMatrixThetaTerm
    have hsplit :
        Real.pi * Complex.I *
            ((fun i => (v i : ℂ)) ⬝ᵥ
                ((Z + (2 : ℂ) • (1 : Matrix (Fin (d * 2)) (Fin (d * 2)) ℂ)) *ᵥ
                  fun i => (v i : ℂ)) +
              2 * ((fun i => (v i : ℂ)) ⬝ᵥ D)) =
          Real.pi * Complex.I *
              ((fun i => (v i : ℂ)) ⬝ᵥ (Z *ᵥ fun i => (v i : ℂ)) +
                2 * ((fun i => (v i : ℂ)) ⬝ᵥ D)) +
            ((∑ i : Fin (d * 2), v i * v i : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
        dotProduct_smul, smul_eq_mul]
      have hsq :
          (fun i => (v i : ℂ)) ⬝ᵥ (fun i => (v i : ℂ)) =
            ((∑ i : Fin (d * 2), v i * v i : ℤ) : ℂ) := by
        simp [dotProduct]
      rw [hsq]
      rw [show (2 : ℂ) * ((∑ i : Fin (d * 2), v i * v i : ℤ) : ℂ) =
          ((2 * ∑ i : Fin (d * 2), v i * v i : ℤ) : ℂ) from by push_cast; rfl]
      exact narain_even_shift_exp_arg _ _ (∑ i : Fin (d * 2), v i * v i)
    rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  unfold opNarainTheta opMatrixTheta
  exact tsum_congr hterm

/-- Even hyperbolic-Gram translation invariance
`Θ(Z + standardHyperbolicGram d; D) = Θ(Z; D)`, proved directly from
`split_orthogonal_z_preserves_even_quad_form`. -/
theorem op_narain_theta_shift_hyperbolic_gram (d : ℕ)
    (Z : Matrix (Fin (d * 2)) (Fin (d * 2)) ℂ) (D : Fin (d * 2) → ℂ) :
    opNarainTheta d (Z + (standardHyperbolicGram d).map (Int.cast : ℤ → ℂ)) D =
      opNarainTheta d Z D := by
  have hterm : ∀ v : Fin (d * 2) → ℤ,
      opMatrixThetaTerm (d * 2)
          (Z + (standardHyperbolicGram d).map (Int.cast : ℤ → ℂ)) D v =
        opMatrixThetaTerm (d * 2) Z D v := by
    intro v
    unfold opMatrixThetaTerm
    have heven : (2 : ℤ) ∣ dotProduct v (standardHyperbolicGram d *ᵥ v) := by
      simpa using split_orthogonal_z_preserves_even_quad_form d 1 v
    rcases heven with ⟨m, hm⟩
    have hQuadJ :
        (fun i => (v i : ℂ)) ⬝ᵥ
            (((standardHyperbolicGram d).map (Int.cast : ℤ → ℂ)) *ᵥ fun i => (v i : ℂ)) =
          ((2 * m : ℤ) : ℂ) := by
      rw [← hm]
      simp [dotProduct, Matrix.mulVec]
    have hsplit :
        Real.pi * Complex.I *
            ((fun i => (v i : ℂ)) ⬝ᵥ
                ((Z + (standardHyperbolicGram d).map (Int.cast : ℤ → ℂ)) *ᵥ
                  fun i => (v i : ℂ)) +
              2 * ((fun i => (v i : ℂ)) ⬝ᵥ D)) =
          Real.pi * Complex.I *
              ((fun i => (v i : ℂ)) ⬝ᵥ (Z *ᵥ fun i => (v i : ℂ)) +
                2 * ((fun i => (v i : ℂ)) ⬝ᵥ D)) +
            (m : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [Matrix.add_mulVec, dotProduct_add, hQuadJ]
      exact narain_even_shift_exp_arg _ _ m
    rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  unfold opNarainTheta opMatrixTheta
  exact tsum_congr hterm

/-- Explicit `Γ^{5,5}` specialization via `split_orthogonal_z_preserves_even_quad_form 5 1`. -/
theorem op_narain_theta_shift_narain55
    (Z : Matrix (Fin (5 * 2)) (Fin (5 * 2)) ℂ) (D : Fin (5 * 2) → ℂ) :
    opNarainTheta 5 (Z + (standardHyperbolicGram 5).map (Int.cast : ℤ → ℂ)) D =
      opNarainTheta 5 Z D :=
  op_narain_theta_shift_hyperbolic_gram 5 Z D

end NarainSiegelTheta

section OperatorPoissonSummation

open MeasureTheory

/-- Multivariate Fourier transform on `Fin n → ℝ`. -/
def finFourier (n : ℕ) (f : (Fin n → ℝ) → ℂ) (ξ : Fin n → ℝ) : ℂ :=
  ∫ x : Fin n → ℝ, Complex.exp (-2 * Real.pi * Complex.I * (x ⬝ᵥ ξ)) * f x

/-- Entrywise multivariate Fourier transform for matrix-valued maps `(Fin n → ℝ) → M_r(ℂ)`. -/
def matrixFinFourier (n r : ℕ) (F : (Fin n → ℝ) → Matrix (Fin r) (Fin r) ℂ)
    (ξ : Fin n → ℝ) : Matrix (Fin r) (Fin r) ℂ :=
  Matrix.of fun a b => finFourier n (fun x => F x a b) ξ

private def matrixFunCLE (r : ℕ) : (Fin r → Fin r → ℂ) ≃L[ℂ] Matrix (Fin r) (Fin r) ℂ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun f => Matrix.of f
      invFun := fun M => fun a b => M a b
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private def matrixEntryCLM (r : ℕ) (a b : Fin r) : Matrix (Fin r) (Fin r) ℂ →L[ℂ] ℂ :=
  { toFun := fun M => M a b
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    cont :=
      (continuous_apply (A := fun _ : Fin r => ℂ) b).comp
        ((continuous_apply (A := fun _ : Fin r => Fin r → ℂ) a).comp
          (matrixFunCLE r).symm.continuous) }

private lemma summable_matrix_iff {ι : Type*} {r : ℕ} (M : ι → Matrix (Fin r) (Fin r) ℂ) :
    Summable M ↔ ∀ a b : Fin r, Summable fun k => M k a b :=
  ⟨fun h a b => (matrixEntryCLM r a b).summable h,
   fun h => (matrixFunCLE r).toContinuousLinearMap.summable
     (Pi.summable.mpr fun a => Pi.summable.mpr (h a))⟩

private lemma tsum_matrix_apply {ι : Type*} {r : ℕ} (M : ι → Matrix (Fin r) (Fin r) ℂ)
    (hM : Summable M) (a b : Fin r) :
    (∑' k, M k) a b = ∑' k, M k a b :=
  (matrixEntryCLM r a b).map_tsum hM

/-- One-dimensional Schwartz Poisson summation via `SchwartzMap.tsum_eq_tsum_fourier`. -/
theorem op_poisson_summation_schwartz_1d (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    (∑' k : ℤ, f (x + k)) =
      ∑' k : ℤ, 𝓕 f (k : ℝ) * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * x) := by
  have h := SchwartzMap.tsum_eq_tsum_fourier f x
  refine h.trans (tsum_congr fun k => ?_)
  rw [fourier_coe_apply]
  refine congrArg (𝓕 f (k : ℝ) * ·) (congrArg Complex.exp ?_)
  simp only [Complex.ofReal_one, div_one]

private lemma norm_cexp_two_pi_i_mul_real (r : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (r : ℂ))‖ = 1 := by
  have harg : 2 * Real.pi * Complex.I * (r : ℂ) = ((2 * Real.pi * r : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

private lemma inv_one_add_sq_shift_le (t : ℝ) (k : ℤ) :
    (1 + (t + k) ^ 2)⁻¹ ≤ 2 * (1 + t ^ 2) * (1 + (k : ℝ) ^ 2)⁻¹ := by
  have hpos1 : 0 < 1 + (t + k) ^ 2 := by positivity
  have hpos2 : 0 < 1 + (k : ℝ) ^ 2 := by positivity
  have hmul : 1 + (k : ℝ) ^ 2 ≤ 2 * (1 + t ^ 2) * (1 + (t + k) ^ 2) := by
    nlinarith [sq_nonneg (2 * t + k), mul_nonneg (sq_nonneg t) (sq_nonneg (t + k))]
  have hdiv : ((1 + (k : ℝ) ^ 2) / (2 * (1 + t ^ 2)))⁻¹ =
      2 * (1 + t ^ 2) * (1 + (k : ℝ) ^ 2)⁻¹ := by
    field_simp
  rw [← hdiv]
  exact (inv_le_inv₀ hpos1 (by positivity)).mpr
    ((div_le_iff₀ (by positivity)).mpr (hmul.trans_eq (mul_comm _ _)))

private lemma summable_inv_one_add_int_sq :
    Summable fun k : ℤ => (1 + (k : ℝ) ^ 2)⁻¹ := by
  have hzero : Summable fun k : ℤ => if k = 0 then (1 : ℝ) else 0 :=
    summable_of_hasFiniteSupport (Set.Finite.subset (Set.finite_singleton 0) (fun k hk => by
      simp only [Function.mem_support, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not]
        at hk
      exact hk))
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_)
    ((Real.summable_abs_int_rpow one_lt_two).add hzero)
  by_cases hk : k = 0
  · subst hk
    simp
  · have h1 : |(k : ℝ)| ^ (2 : ℝ) ≤ 1 + (k : ℝ) ^ 2 := by
      rw [Real.rpow_two, sq_abs]
      linarith
    have hpos : 0 < |(k : ℝ)| ^ (2 : ℝ) := by
      rw [Real.rpow_two, sq_abs]
      exact sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hk)
    have h2 : (1 + (k : ℝ) ^ 2)⁻¹ ≤ (|(k : ℝ)| ^ (2 : ℝ))⁻¹ :=
      (inv_le_inv₀ (by positivity) hpos).mpr h1
    have h3 : (|(k : ℝ)| ^ (2 : ℝ))⁻¹ = |(k : ℝ)| ^ (-2 : ℝ) :=
      (Real.rpow_neg (abs_nonneg _) 2).symm
    have h4 : (if k = 0 then (1 : ℝ) else 0) = 0 := by simp [hk]
    linarith [h2, h3]

private lemma schwartz_add_int_norm_summable (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    Summable fun k : ℤ => ‖f (x + k)‖ := by
  rcases f.decay 0 0 with ⟨C0, hC0pos, hC0⟩
  rcases f.decay 2 0 with ⟨C2, hC2pos, hC2⟩
  have hBound : ∀ y : ℝ, ‖f y‖ ≤ (C0 + C2) * (1 + y ^ 2)⁻¹ := by
    intro y
    have h0 : ‖f y‖ ≤ C0 := by simpa [norm_iteratedFDeriv_zero] using hC0 y
    have h2 : y ^ 2 * ‖f y‖ ≤ C2 := by
      simpa [norm_iteratedFDeriv_zero, sq_abs] using hC2 y
    have hmul : ‖f y‖ * (1 + y ^ 2) ≤ C0 + C2 := by linarith
    exact (le_mul_inv_iff₀ (by positivity : 0 < 1 + y ^ 2)).mpr hmul
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
    ((summable_inv_one_add_int_sq.mul_left (2 * (1 + x ^ 2))).mul_left (C0 + C2))
  exact (hBound (x + k)).trans (mul_le_mul_of_nonneg_left (inv_one_add_sq_shift_le x k)
    (by positivity))

/-- Matrix-valued 1D Schwartz Poisson summation via `SchwartzMap.tsum_eq_tsum_fourier`. -/
theorem op_poisson_summation_schwartz_matrix (r : ℕ) (F : Fin r → Fin r → 𝓢(ℝ, ℂ)) (x : ℝ) :
    (∑' k : ℤ, Matrix.of fun a b => (F a b) (x + k)) =
      ∑' k : ℤ,
        (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * x)) •
          Matrix.of fun a b => 𝓕 (F a b) (k : ℝ) := by
  have hsL : Summable fun k : ℤ => Matrix.of fun a b => (F a b) (x + k) := by
    rw [summable_matrix_iff]
    intro a b
    exact (schwartz_add_int_norm_summable (F a b) x).of_norm
  have hsR : Summable fun k : ℤ =>
      (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * x)) •
        Matrix.of fun a b => 𝓕 (F a b) (k : ℝ) := by
    rw [summable_matrix_iff]
    intro a b
    have hs0 := schwartz_add_int_norm_summable (𝓕 (F a b)) 0
    refine Summable.of_norm_bounded hs0 fun k => ?_
    have hunit : ‖Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * x)‖ = 1 := by
      simpa [mul_assoc, mul_comm, mul_left_comm] using
        norm_cexp_two_pi_i_mul_real ((k : ℝ) * x)
    simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, norm_mul, hunit, one_mul, zero_add,
      le_refl]
  ext a b
  rw [tsum_matrix_apply _ hsL a b, tsum_matrix_apply _ hsR a b]
  have hL : (∑' k : ℤ, (Matrix.of fun a' b' => (F a' b') (x + k)) a b) =
      ∑' k : ℤ, (F a b) (x + k) := tsum_congr fun k => rfl
  have hR : (∑' k : ℤ, ((Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * x)) •
      Matrix.of fun a' b' => 𝓕 (F a' b') (k : ℝ)) a b) =
      ∑' k : ℤ, 𝓕 (F a b) (k : ℝ) * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * x) := by
    refine tsum_congr fun k => ?_
    simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_comm]
  rw [hL, hR]
  exact op_poisson_summation_schwartz_1d (F a b) x

/-- One-dimensional general Poisson summation via `Real.tsum_eq_tsum_fourier`. -/
theorem op_poisson_summation_1d (f : C(ℝ, ℂ))
    (h_norm :
      ∀ K : TopologicalSpace.Compacts ℝ,
        Summable fun k : ℤ => ‖(f.comp <| ContinuousMap.addRight k).restrict K‖)
    (h_sum : Summable fun k : ℤ => 𝓕 (f : ℝ → ℂ) k) (x : ℝ) :
    ∑' k : ℤ, f (x + k) =
      ∑' k : ℤ, 𝓕 (f : ℝ → ℂ) (k : ℝ) * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * x) := by
  have h := Real.tsum_eq_tsum_fourier h_norm h_sum x
  refine h.trans (tsum_congr fun k => ?_)
  rw [fourier_coe_apply]
  refine congrArg (𝓕 (f : ℝ → ℂ) (k : ℝ) * ·) (congrArg Complex.exp ?_)
  simp only [Complex.ofReal_one, div_one]

private lemma integrable_fin_prod_inv_sq (n : ℕ) :
    Integrable (fun x : Fin n → ℝ => ∏ i : Fin n, (1 + (x i) ^ 2)⁻¹) :=
  Integrable.fin_nat_prod (f := fun (_ : Fin n) (t : ℝ) => (1 + t ^ 2)⁻¹)
    fun _ => integrable_inv_one_add_sq

private lemma summable_fin_prod_inv_sq (n : ℕ) :
    Summable fun v : Fin n → ℤ => ∏ i : Fin n, (1 + (v i : ℝ) ^ 2)⁻¹ :=
  summable_fin_pi_prod (fun _ => by positivity) summable_inv_one_add_int_sq n

private lemma fin_n_plus_one_integral_eq {n : ℕ} {f : (Fin (n + 1) → ℝ) → ℂ} :
    (∫ x : Fin (n + 1) → ℝ, f x) =
      ∫ p : ℝ × (Fin n → ℝ), f (Fin.cons p.1 p.2) := by
  have hmp :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => (volume : Measure ℝ)) 0).symm
  change (∫ x : Fin (n + 1) → ℝ, f x ∂(Measure.pi fun _ => volume)) = _
  rw [← hmp.integral_comp']
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]

private lemma fin_prod_le_prod : ∀ {n : ℕ} {f g : Fin n → ℝ},
    (∀ i, 0 ≤ f i) → (∀ i, f i ≤ g i) → (∏ i, f i) ≤ ∏ i, g i
  | 0, _, _, _, _ => by simp
  | _ + 1, _, _, hf, hfg => by
    simp only [Fin.prod_univ_succ]
    exact mul_le_mul (hfg 0) (fin_prod_le_prod (fun i => hf i.succ) (fun i => hfg i.succ))
      (Finset.prod_nonneg fun _ _ => hf _) (le_trans (hf 0) (hfg 0))

private lemma fin_prod_le_one {n : ℕ} {f : Fin n → ℝ}
    (hf0 : ∀ i, 0 ≤ f i) (hf1 : ∀ i, f i ≤ 1) : (∏ i, f i) ≤ 1 :=
  (fin_prod_le_prod hf0 hf1).trans_eq Finset.prod_const_one

private lemma poisson_slice_cont {n : ℕ} {f : (Fin (n + 1) → ℝ) → ℂ} (hc : Continuous f)
    {C : ℝ} (hC : ∀ x : Fin (n + 1) → ℝ, ‖f x‖ ≤ C * ∏ i : Fin (n + 1), (1 + (x i) ^ 2)⁻¹)
    (k : ℤ) :
    Continuous (fun y : Fin n → ℝ =>
      ∫ t : ℝ, Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * t) * f (Fin.cons t y)) := by
  refine continuous_of_dominated (fun y => (Continuous.mul
    (Complex.continuous_exp.comp (by fun_prop))
    (hc.comp (continuous_pi fun i =>
      Fin.cases continuous_id (fun _ => continuous_const) i))).aestronglyMeasurable)
    (fun y => ae_of_all _ fun t => ?_)
    (integrable_inv_one_add_sq.const_mul C)
    (ae_of_all _ fun t => Continuous.mul continuous_const
      (hc.comp (continuous_pi fun i =>
        Fin.cases continuous_const (fun j => continuous_apply j) i)))
  have hnorm1 : ‖Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * t)‖ = 1 := by
    simpa [mul_assoc, mul_comm, mul_left_comm] using norm_cexp_two_pi_i_mul_real (-(k : ℝ) * t)
  rw [norm_mul, hnorm1, one_mul]
  have h1 := hC (Fin.cons t y)
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ] at h1
  have hprod : ∏ i : Fin n, (1 + (y i) ^ 2)⁻¹ ≤ 1 :=
    fin_prod_le_one (fun _ => by positivity)
      (fun i => inv_le_one_of_one_le₀ (by linarith [sq_nonneg (y i)]))
  have hC0 : 0 ≤ C := by
    have h0 := hC 0
    have hpos : 0 < ∏ i : Fin (n + 1), (1 + ((0 : Fin (n + 1) → ℝ) i) ^ 2)⁻¹ := by simp
    nlinarith [norm_nonneg (f 0)]
  calc
    ‖f (Fin.cons t y)‖
        ≤ C * ((1 + t ^ 2)⁻¹ * ∏ i : Fin n, (1 + (y i) ^ 2)⁻¹) := h1
    _ = C * (1 + t ^ 2)⁻¹ * ∏ i : Fin n, (1 + (y i) ^ 2)⁻¹ := by ring
    _ ≤ C * (1 + t ^ 2)⁻¹ * 1 := mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = C * (1 + t ^ 2)⁻¹ := mul_one _

private lemma poisson_slice_bound {n : ℕ} {f : (Fin (n + 1) → ℝ) → ℂ} (hc : Continuous f)
    {C : ℝ} (hC : ∀ x : Fin (n + 1) → ℝ, ‖f x‖ ≤ C * ∏ i : Fin (n + 1), (1 + (x i) ^ 2)⁻¹)
    (k : ℤ) (y : Fin n → ℝ) :
    ‖∫ t : ℝ, Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * t) * f (Fin.cons t y)‖ ≤
      (C * ∫ t : ℝ, (1 + t ^ 2)⁻¹) * ∏ i : Fin n, (1 + (y i) ^ 2)⁻¹ := by
  have hC0 : 0 ≤ C := by
    have h0 := hC 0
    have hpos : 0 < ∏ i : Fin (n + 1), (1 + ((0 : Fin (n + 1) → ℝ) i) ^ 2)⁻¹ := by simp
    nlinarith [norm_nonneg (f 0)]
  have hIntDom : Integrable (fun t : ℝ =>
      ‖Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * t) * f (Fin.cons t y)‖) := by
    refine Integrable.mono' (integrable_inv_one_add_sq.const_mul C) ?_ (ae_of_all _ fun t => ?_)
    · exact ((Continuous.mul (Complex.continuous_exp.comp (by fun_prop))
        (hc.comp (continuous_pi fun i =>
          Fin.cases continuous_id (fun _ => continuous_const) i)))).norm.aestronglyMeasurable
    · rw [norm_norm]
      have hnorm1 : ‖Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * t)‖ = 1 := by
        simpa [mul_assoc, mul_comm, mul_left_comm] using norm_cexp_two_pi_i_mul_real (-(k : ℝ) * t)
      rw [norm_mul, hnorm1, one_mul]
      have h1 := hC (Fin.cons t y)
      simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ] at h1
      have hprod : ∏ i : Fin n, (1 + (y i) ^ 2)⁻¹ ≤ 1 :=
        fin_prod_le_one (fun _ => by positivity)
          (fun i => inv_le_one_of_one_le₀ (by linarith [sq_nonneg (y i)]))
      calc
        ‖f (Fin.cons t y)‖
            ≤ C * ((1 + t ^ 2)⁻¹ * ∏ i : Fin n, (1 + (y i) ^ 2)⁻¹) := h1
        _ = C * (1 + t ^ 2)⁻¹ * ∏ i : Fin n, (1 + (y i) ^ 2)⁻¹ := by ring
        _ ≤ C * (1 + t ^ 2)⁻¹ * 1 := mul_le_mul_of_nonneg_left hprod (by positivity)
        _ = C * (1 + t ^ 2)⁻¹ := mul_one _
  calc
    ‖∫ t : ℝ, Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * t) * f (Fin.cons t y)‖
        ≤ ∫ t : ℝ, ‖Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * t) *
            f (Fin.cons t y)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t : ℝ, (C * ∏ i : Fin n, (1 + (y i) ^ 2)⁻¹) * (1 + t ^ 2)⁻¹ := by
          refine integral_mono hIntDom (integrable_inv_one_add_sq.const_mul _) fun t => ?_
          have hnorm1 : ‖Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * t)‖ = 1 := by
            simpa [mul_assoc, mul_comm, mul_left_comm] using
              norm_cexp_two_pi_i_mul_real (-(k : ℝ) * t)
          rw [norm_mul, hnorm1, one_mul]
          have h1 := hC (Fin.cons t y)
          simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ] at h1
          exact h1.trans_eq (by ring)
    _ = (C * ∏ i : Fin n, (1 + (y i) ^ 2)⁻¹) * ∫ t : ℝ, (1 + t ^ 2)⁻¹ :=
          integral_const_mul _ _
    _ = (C * ∫ t : ℝ, (1 + t ^ 2)⁻¹) * ∏ i : Fin n, (1 + (y i) ^ 2)⁻¹ := by ring

private lemma poisson_fourier_slice {n : ℕ} {f : (Fin (n + 1) → ℝ) → ℂ} (hc : Continuous f)
    {C : ℝ} (hC : ∀ x : Fin (n + 1) → ℝ, ‖f x‖ ≤ C * ∏ i : Fin (n + 1), (1 + (x i) ^ 2)⁻¹)
    (k : ℤ) (ξ' : Fin n → ℤ) :
    finFourier n (fun y : Fin n → ℝ =>
        ∫ t : ℝ, Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * t) * f (Fin.cons t y))
        (fun i => (ξ' i : ℝ)) =
      finFourier (n + 1) f (fun i => ((Fin.cons k ξ' : Fin (n + 1) → ℤ) i : ℝ)) := by
  unfold finFourier
  have hInt : Integrable fun p : Fin (n + 1) → ℝ =>
      Complex.exp (-2 * Real.pi * Complex.I *
        ((p ⬝ᵥ fun i => ((Fin.cons k ξ' : Fin (n + 1) → ℤ) i : ℝ) : ℝ) : ℂ)) * f p := by
    refine Integrable.mono' ((integrable_fin_prod_inv_sq (n + 1)).const_mul C) ?_
      (ae_of_all _ fun p => ?_)
    · exact ((Continuous.mul (Complex.continuous_exp.comp (by fun_prop)) hc)).aestronglyMeasurable
    · have hnorm1 : ‖Complex.exp (-2 * Real.pi * Complex.I *
          ((p ⬝ᵥ fun i => ((Fin.cons k ξ' : Fin (n + 1) → ℤ) i : ℝ) : ℝ) : ℂ))‖ = 1 := by
        simpa [mul_assoc, mul_comm, mul_left_comm] using
          norm_cexp_two_pi_i_mul_real (-(p ⬝ᵥ fun i => ((Fin.cons k ξ' : Fin (n + 1) → ℤ) i : ℝ)))
      rw [norm_mul, hnorm1, one_mul]
      exact hC p
  have hConsInt := fin_n_plus_one_integral_eq (n := n)
    (f := fun p : Fin (n + 1) → ℝ =>
      Complex.exp (-2 * Real.pi * Complex.I *
        ((p ⬝ᵥ fun i => ((Fin.cons k ξ' : Fin (n + 1) → ℤ) i : ℝ) : ℝ) : ℂ)) * f p)
  have hEq :
      (fun p : ℝ × (Fin n → ℝ) =>
        Complex.exp (-2 * Real.pi * Complex.I *
            (((Fin.cons p.1 p.2) ⬝ᵥ
              fun i => ((Fin.cons k ξ' : Fin (n + 1) → ℤ) i : ℝ) : ℝ) : ℂ)) *
          f (Fin.cons p.1 p.2)) =
        fun p : ℝ × (Fin n → ℝ) =>
          Complex.exp (-2 * Real.pi * Complex.I * ((p.2 ⬝ᵥ fun i => (ξ' i : ℝ) : ℝ) : ℂ)) *
            (Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * p.1) *
              f (Fin.cons p.1 p.2)) := by
    funext p
    have hdot :
        ((Fin.cons p.1 p.2) ⬝ᵥ fun i => ((Fin.cons k ξ' : Fin (n + 1) → ℤ) i : ℝ)) =
          p.1 * (k : ℝ) + (p.2 ⬝ᵥ fun i => (ξ' i : ℝ)) := by
      simp [dotProduct, Fin.sum_univ_succ]
    have hexp :
        Complex.exp (-2 * Real.pi * Complex.I *
            (((Fin.cons p.1 p.2) ⬝ᵥ
              fun i => ((Fin.cons k ξ' : Fin (n + 1) → ℤ) i : ℝ) : ℝ) : ℂ)) =
          Complex.exp (-2 * Real.pi * Complex.I * ((p.2 ⬝ᵥ fun i => (ξ' i : ℝ) : ℝ) : ℂ)) *
            Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * p.1) := by
      rw [hdot, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hexp, mul_assoc]
  have hIntP : Integrable (fun p : ℝ × (Fin n → ℝ) =>
      Complex.exp (-2 * Real.pi * Complex.I * ((p.2 ⬝ᵥ fun i => (ξ' i : ℝ) : ℝ) : ℂ)) *
        (Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * p.1) * f (Fin.cons p.1 p.2)))
      ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) := by
    have hmp :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => (volume : Measure ℝ)) 0).symm
    have hInt1 := (hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hInt
    refine hInt1.congr (ae_of_all _ fun p => ?_)
    dsimp only [Function.comp_apply]
    rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply, Fin.insertNth_zero]
    exact congrFun hEq p
  have hProd :
      (∫ p : ℝ × (Fin n → ℝ),
          Complex.exp (-2 * Real.pi * Complex.I *
              (((Fin.cons p.1 p.2) ⬝ᵥ
                fun i => ((Fin.cons k ξ' : Fin (n + 1) → ℤ) i : ℝ) : ℝ) : ℂ)) *
            f (Fin.cons p.1 p.2)) =
        ∫ y : Fin n → ℝ,
          Complex.exp (-2 * Real.pi * Complex.I * ((y ⬝ᵥ fun i => (ξ' i : ℝ) : ℝ) : ℂ)) *
            (∫ t : ℝ,
              Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * t) * f (Fin.cons t y)) := by
    rw [hEq, Measure.volume_eq_prod, integral_prod_symm _ hIntP]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    exact integral_const_mul
      (Complex.exp (-2 * Real.pi * Complex.I * ((y ⬝ᵥ fun i => (ξ' i : ℝ) : ℝ) : ℂ))) _
  rw [hProd] at hConsInt
  exact hConsInt.symm

private lemma op_poisson_summation_fin :
    ∀ (n : ℕ) (f : (Fin n → ℝ) → ℂ),
      Continuous f →
      (∃ C : ℝ, ∀ x : Fin n → ℝ, ‖f x‖ ≤ C * ∏ i : Fin n, (1 + (x i) ^ 2)⁻¹) →
      (Summable fun ξ : Fin n → ℤ => ‖finFourier n f (fun i => (ξ i : ℝ))‖) →
      ∀ x : Fin n → ℝ,
        (∑' v : Fin n → ℤ, f (x + fun i => (v i : ℝ))) =
          ∑' ξ : Fin n → ℤ,
            finFourier n f (fun i => (ξ i : ℝ)) *
              Complex.exp (2 * Real.pi * Complex.I * ((x ⬝ᵥ fun i => (ξ i : ℝ) : ℝ) : ℂ))
  | 0, f, _, _, _, x => by
    have : Unique (Fin 0 → ℤ) := Pi.uniqueOfIsEmpty _
    have hL : (∑' v : Fin 0 → ℤ, f (x + fun i => (v i : ℝ))) = f x := by
      rw [tsum_fintype, Fintype.sum_unique]
      congr 1
      ext i
      exact Fin.elim0 i
    have hFou : finFourier 0 f (fun i => ((default : Fin 0 → ℤ) i : ℝ)) = f x := by
      unfold finFourier
      have hsub : ∀ y : Fin 0 → ℝ, y = x := fun y => Subsingleton.elim y x
      have hdot : ∀ y : Fin 0 → ℝ,
          Complex.exp (-2 * Real.pi * Complex.I *
              (y ⬝ᵥ fun i => ((default : Fin 0 → ℤ) i : ℝ))) * f y = f x := by
        intro y
        rw [hsub y]
        have hd0 : (x ⬝ᵥ fun i => ((default : Fin 0 → ℤ) i : ℝ)) = 0 := by simp [dotProduct]
        rw [hd0]
        simp
      simp_rw [hdot]
      rw [integral_const]
      have hvol : (volume : Measure (Fin 0 → ℝ)).real Set.univ = 1 := by
        rw [Measure.real_def]
        change ((Measure.pi fun _ : Fin 0 => (volume : Measure ℝ)) Set.univ).toReal = 1
        simp
      rw [hvol, one_smul]
    have hR :
        (∑' ξ : Fin 0 → ℤ,
            finFourier 0 f (fun i => (ξ i : ℝ)) *
              Complex.exp (2 * Real.pi * Complex.I * ((x ⬝ᵥ fun i => (ξ i : ℝ) : ℝ) : ℂ))) =
          f x := by
      rw [tsum_fintype, Fintype.sum_unique]
      simp only [dotProduct, Finset.univ_eq_empty, Finset.sum_empty, Complex.ofReal_zero,
        mul_zero, Complex.exp_zero, mul_one]
      exact (congrArg (finFourier 0 f) (funext fun i => Fin.elim0 i)).trans hFou
    rw [hL, hR]
  | n + 1, f, hc, hbound, hF, x => by
    rcases hbound with ⟨C, hC⟩
    have hC0 : 0 ≤ C := by
      have h0 := hC 0
      have h1 : 0 < ∏ i : Fin (n + 1), (1 + ((0 : Fin (n + 1) → ℝ) i) ^ 2)⁻¹ := by
        simp
      nlinarith [norm_nonneg (f 0)]
    let x' : Fin n → ℝ := fun i => x i.succ
    let eZ : (ℤ × (Fin n → ℤ)) ≃ (Fin (n + 1) → ℤ) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun v => (v 0, fun i => v i.succ)
        left_inv := fun p => by ext <;> simp
        right_inv := fun v => by ext i; refine Fin.cases rfl (fun _ => rfl) i }
    have hConsBound : ∀ (t : ℝ) (y : Fin n → ℝ),
        ‖f (Fin.cons t y)‖ ≤ C * (1 + t ^ 2)⁻¹ * ∏ i : Fin n, (1 + (y i) ^ 2)⁻¹ := by
      intro t y
      have h := hC (Fin.cons t y)
      simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ] at h
      exact h.trans_eq (by ring)
    let M : (Fin n → ℤ) → ℝ := fun m => C * ∏ i : Fin n, (1 + (x' i + m i) ^ 2)⁻¹
    have hM_sum : Summable M := by
      have hshift : ∀ m : Fin n → ℤ,
          ∏ i : Fin n, (1 + (x' i + m i) ^ 2)⁻¹ ≤
            (∏ i : Fin n, 2 * (1 + (x' i) ^ 2)) * ∏ i : Fin n, (1 + (m i : ℝ) ^ 2)⁻¹ := by
        intro m
        rw [← Finset.prod_mul_distrib]
        exact fin_prod_le_prod (fun _ => by positivity)
          fun i => inv_one_add_sq_shift_le (x' i) (m i)
      exact Summable.of_nonneg_of_le (fun _ => by positivity)
        (fun m => mul_le_mul_of_nonneg_left (hshift m) hC0)
        (((summable_fin_prod_inv_sq n).mul_left _).mul_left C)
    let g : ℝ → ℂ := fun t => ∑' m : Fin n → ℤ, f (Fin.cons t (x' + fun i => (m i : ℝ)))
    have hg_cont : Continuous g := by
      refine continuous_tsum (fun m => hc.comp (continuous_pi fun i =>
          Fin.cases continuous_id (fun _ => continuous_const) i)) hM_sum (fun m t => ?_)
      have h1 := hConsBound t (x' + fun i => (m i : ℝ))
      have ht : (1 + t ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [sq_nonneg t])
      have h2 : C * (1 + t ^ 2)⁻¹ ≤ C := mul_le_of_le_one_right hC0 ht
      calc
        ‖f (Fin.cons t (x' + fun i => (m i : ℝ)))‖
            ≤ C * (1 + t ^ 2)⁻¹ * ∏ i : Fin n, (1 + (x' i + m i) ^ 2)⁻¹ := h1
        _ ≤ C * ∏ i : Fin n, (1 + (x' i + m i) ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_right h2 (Finset.prod_nonneg fun _ _ => by positivity)
    have hg_norm :
        ∀ K : TopologicalSpace.Compacts ℝ,
          Summable fun k : ℤ =>
            ‖((⟨g, hg_cont⟩ : C(ℝ, ℂ)).comp (ContinuousMap.addRight k)).restrict K‖ := by
      intro K
      obtain ⟨R, hR⟩ := K.isCompact.isBounded.subset_closedBall (0 : ℝ)
      let S : ℝ := ∑' m : Fin n → ℤ, M m
      have hS0 : 0 ≤ S := tsum_nonneg fun _ => by positivity
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
        ((summable_inv_one_add_int_sq.mul_left (2 * (1 + R ^ 2))).mul_left S)
      rw [ContinuousMap.norm_le _ (by positivity)]
      intro ⟨t, ht⟩
      have htR : |t| ≤ R := by simpa [Real.closedBall_eq_Icc, abs_le] using hR ht
      have htsq : t ^ 2 ≤ R ^ 2 := by
        rw [← sq_abs t]
        exact sq_le_sq' (by linarith [abs_nonneg t]) htR
      have hs_m : Summable fun m : Fin n → ℤ =>
          ‖f (Fin.cons (t + k) (x' + fun i => (m i : ℝ)))‖ := by
        refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) hM_sum
        calc
          ‖f (Fin.cons (t + k) (x' + fun i => (m i : ℝ)))‖
              ≤ C * (1 + (t + k) ^ 2)⁻¹ * ∏ i : Fin n, (1 + (x' i + m i) ^ 2)⁻¹ :=
                hConsBound (t + k) _
          _ ≤ C * 1 * ∏ i : Fin n, (1 + (x' i + m i) ^ 2)⁻¹ := by
                refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ => by positivity)
                exact mul_le_mul_of_nonneg_left
                  (inv_le_one_of_one_le₀ (by linarith [sq_nonneg (t + k)])) hC0
          _ = M m := by simp [M]
      have hterm :
          ∑' m : Fin n → ℤ, ‖f (Fin.cons (t + k) (x' + fun i => (m i : ℝ)))‖ ≤
            S * (2 * (1 + R ^ 2) * (1 + (k : ℝ) ^ 2)⁻¹) := by
        calc
          ∑' m : Fin n → ℤ, ‖f (Fin.cons (t + k) (x' + fun i => (m i : ℝ)))‖
              ≤ ∑' m : Fin n → ℤ, M m * (2 * (1 + R ^ 2) * (1 + (k : ℝ) ^ 2)⁻¹) := by
                refine hs_m.tsum_le_tsum (fun m => ?_) (hM_sum.mul_right _)
                have hinv : (1 + (t + k) ^ 2)⁻¹ ≤ 2 * (1 + R ^ 2) * (1 + (k : ℝ) ^ 2)⁻¹ :=
                  (inv_one_add_sq_shift_le t k).trans
                    (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
                calc
                  ‖f (Fin.cons (t + k) (x' + fun i => (m i : ℝ)))‖
                      ≤ (C * ∏ i : Fin n, (1 + (x' i + m i) ^ 2)⁻¹) * (1 + (t + k) ^ 2)⁻¹ :=
                        (hConsBound (t + k) (x' + fun i => (m i : ℝ))).trans_eq
                          (by simp only [Pi.add_apply]; ring)
                  _ ≤ M m * (2 * (1 + R ^ 2) * (1 + (k : ℝ) ^ 2)⁻¹) :=
                        mul_le_mul_of_nonneg_left hinv (by positivity)
          _ = S * (2 * (1 + R ^ 2) * (1 + (k : ℝ) ^ 2)⁻¹) := tsum_mul_right
      simpa only [ContinuousMap.restrict_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
        ContinuousMap.coe_addRight, mul_assoc] using (norm_tsum_le_tsum_norm hs_m).trans hterm
    let hkFun : ℤ → (Fin n → ℝ) → ℂ :=
      fun k y => ∫ t : ℝ, Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * t) * f (Fin.cons t y)
    have hFourierG : ∀ k : ℤ,
        𝓕 g (k : ℝ) = ∑' m : Fin n → ℤ, hkFun k (x' + fun i => (m i : ℝ)) := by
      intro k
      rw [Real.fourier_real_eq_integral_exp_smul]
      have hFun :
          (fun t : ℝ => Complex.exp (((-2 * Real.pi * t * k : ℝ) : ℂ) * Complex.I) • g t) =
            fun t : ℝ => ∑' m : Fin n → ℤ,
              Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * t) *
                f (Fin.cons t (x' + fun i => (m i : ℝ))) := by
        funext t
        simp only [g, smul_eq_mul, ← tsum_mul_left]
        refine tsum_congr fun m => ?_
        congr 2
        push_cast
        ring
      rw [hFun]
      have hIntM : ∀ m : Fin n → ℤ, Integrable fun t : ℝ =>
          Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * t) *
            f (Fin.cons t (x' + fun i => (m i : ℝ))) := by
        intro m
        refine Integrable.mono' (integrable_inv_one_add_sq.const_mul (M m)) ?_
          (ae_of_all _ fun t => ?_)
        · exact ((Continuous.mul (Complex.continuous_exp.comp (by fun_prop))
            (hc.comp (continuous_pi fun i =>
              Fin.cases continuous_id (fun _ => continuous_const) i)))).aestronglyMeasurable
        · have h1 := hConsBound t (x' + fun i => (m i : ℝ))
          have hnorm1 : ‖Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * t)‖ = 1 := by
            simpa [mul_assoc, mul_comm, mul_left_comm] using
              norm_cexp_two_pi_i_mul_real (-(k : ℝ) * t)
          rw [norm_mul, hnorm1, one_mul]
          exact h1.trans_eq (show
            C * (1 + t ^ 2)⁻¹ * ∏ i : Fin n, (1 + (x' i + (m i : ℝ)) ^ 2)⁻¹ = M m * (1 + t ^ 2)⁻¹
            by dsimp [M]; ring)
      have hSumNorm : Summable fun m : Fin n → ℤ =>
          ∫ t : ℝ, ‖Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * t) *
            f (Fin.cons t (x' + fun i => (m i : ℝ)))‖ := by
        refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
          (fun m => ?_) (hM_sum.mul_right (∫ t : ℝ, (1 + t ^ 2)⁻¹))
        calc
          ∫ t : ℝ, ‖Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * t) *
              f (Fin.cons t (x' + fun i => (m i : ℝ)))‖
              ≤ ∫ t : ℝ, M m * (1 + t ^ 2)⁻¹ := by
                refine integral_mono ((hIntM m).norm) (integrable_inv_one_add_sq.const_mul (M m))
                  fun t => ?_
                have h1 := hConsBound t (x' + fun i => (m i : ℝ))
                have hnorm1 : ‖Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * t)‖ = 1 := by
                  simpa [mul_assoc, mul_comm, mul_left_comm] using
                    norm_cexp_two_pi_i_mul_real (-(k : ℝ) * t)
                rw [norm_mul, hnorm1, one_mul]
                exact h1.trans_eq (show
                  C * (1 + t ^ 2)⁻¹ * ∏ i : Fin n, (1 + (x' i + (m i : ℝ)) ^ 2)⁻¹ =
                    M m * (1 + t ^ 2)⁻¹ by dsimp [M]; ring)
          _ = M m * ∫ t : ℝ, (1 + t ^ 2)⁻¹ := integral_const_mul _ _
      exact (integral_tsum_of_summable_integral_norm hIntM hSumNorm).symm
    have hIH : ∀ k : ℤ,
        (∑' m : Fin n → ℤ, hkFun k (x' + fun i => (m i : ℝ))) =
          ∑' ξ' : Fin n → ℤ,
            finFourier (n + 1) f (fun i => (eZ (k, ξ') i : ℝ)) *
              Complex.exp (2 * Real.pi * Complex.I *
                ((x' ⬝ᵥ fun i => (ξ' i : ℝ) : ℝ) : ℂ)) := by
      intro k
      have hkSum : Summable fun ξ' : Fin n → ℤ =>
          ‖finFourier n (hkFun k) (fun i => (ξ' i : ℝ))‖ := by
        have hinj : Function.Injective (fun ξ' : Fin n → ℤ => eZ (k, ξ')) :=
          fun a b hab => (Prod.ext_iff.mp (eZ.injective hab)).2
        have hcomp : Summable fun ξ' : Fin n → ℤ =>
            ‖finFourier (n + 1) f (fun i => (eZ (k, ξ') i : ℝ))‖ :=
          hF.comp_injective hinj
        refine hcomp.congr fun ξ' => ?_
        rw [poisson_fourier_slice hc hC k ξ']
        rfl
      refine (op_poisson_summation_fin n (hkFun k) (poisson_slice_cont hc hC k)
        ⟨C * ∫ t : ℝ, (1 + t ^ 2)⁻¹, poisson_slice_bound hc hC k⟩ hkSum x').trans ?_
      refine tsum_congr fun ξ' => ?_
      rw [poisson_fourier_slice hc hC k ξ']
      rfl
    have hF'_norm : Summable fun p : ℤ × (Fin n → ℤ) =>
        ‖finFourier (n + 1) f (fun i => (eZ p i : ℝ))‖ :=
      (eZ.summable_iff (f := fun ξ : Fin (n + 1) → ℤ =>
        ‖finFourier (n + 1) f (fun i => (ξ i : ℝ))‖)).mpr hF
    have hNormOuter : Summable fun k : ℤ => ∑' ξ' : Fin n → ℤ,
        ‖finFourier (n + 1) f (fun i => (eZ (k, ξ') i : ℝ))‖ :=
      ((summable_prod_of_nonneg (fun _ => norm_nonneg _)).mp hF'_norm).2
    have hg_sumF : Summable fun k : ℤ => 𝓕 (g : ℝ → ℂ) (k : ℝ) := by
      refine Summable.of_norm_bounded hNormOuter fun k => ?_
      rw [hFourierG k, hIH k]
      have hSliceNorm : Summable fun ξ' : Fin n → ℤ =>
          ‖finFourier (n + 1) f (fun i => (eZ (k, ξ') i : ℝ)) *
            Complex.exp (2 * Real.pi * Complex.I *
              ((x' ⬝ᵥ fun i => (ξ' i : ℝ) : ℝ) : ℂ))‖ := by
        have h1 := ((summable_prod_of_nonneg (fun _ => norm_nonneg _)).mp hF'_norm).1 k
        refine h1.congr fun ξ' => ?_
        have hnorm1 : ‖Complex.exp
            (2 * Real.pi * Complex.I * ((x' ⬝ᵥ fun i => (ξ' i : ℝ) : ℝ) : ℂ))‖ = 1 :=
          norm_cexp_two_pi_i_mul_real (x' ⬝ᵥ fun i => (ξ' i : ℝ))
        rw [norm_mul, hnorm1, mul_one]
      refine (norm_tsum_le_tsum_norm hSliceNorm).trans_eq (tsum_congr fun ξ' => ?_)
      have hnorm1 : ‖Complex.exp
          (2 * Real.pi * Complex.I * ((x' ⬝ᵥ fun i => (ξ' i : ℝ) : ℝ) : ℂ))‖ = 1 :=
        norm_cexp_two_pi_i_mul_real (x' ⬝ᵥ fun i => (ξ' i : ℝ))
      rw [norm_mul, hnorm1, mul_one]
    have hg_poisson := op_poisson_summation_1d ⟨g, hg_cont⟩ hg_norm hg_sumF (x 0)
    dsimp only [ContinuousMap.coe_mk] at hg_poisson
    have hL_sum : Summable fun p : ℤ × (Fin n → ℤ) =>
        f (x + fun i => (eZ p i : ℝ)) := by
      have hv : Summable fun v : Fin (n + 1) → ℤ => f (x + fun i => (v i : ℝ)) := by
        have hC' : Summable fun v : Fin (n + 1) → ℤ =>
            C * ∏ i : Fin (n + 1), (1 + (x i + v i) ^ 2)⁻¹ := by
          have h0 : ∀ v : Fin (n + 1) → ℤ,
              C * ∏ i : Fin (n + 1), (1 + (x i + v i) ^ 2)⁻¹ ≤
                (C * ∏ i : Fin (n + 1), (2 * (1 + (x i) ^ 2))) *
                  ∏ i : Fin (n + 1), (1 + (v i : ℝ) ^ 2)⁻¹ := by
            intro v
            have hP : ∏ i : Fin (n + 1), (1 + (x i + v i) ^ 2)⁻¹ ≤
                (∏ i : Fin (n + 1), 2 * (1 + (x i) ^ 2)) *
                  ∏ i : Fin (n + 1), (1 + (v i : ℝ) ^ 2)⁻¹ := by
              rw [← Finset.prod_mul_distrib]
              exact fin_prod_le_prod (fun _ => by positivity)
                fun i => inv_one_add_sq_shift_le (x i) (v i)
            exact (mul_le_mul_of_nonneg_left hP hC0).trans_eq (by ring)
          exact Summable.of_nonneg_of_le (fun _ => by positivity) h0
            ((summable_fin_prod_inv_sq (n + 1)).mul_left _)
        refine Summable.of_norm_bounded hC' fun v => ?_
        simpa using hC (x + fun i => (v i : ℝ))
      exact (eZ.summable_iff (f := fun v : Fin (n + 1) → ℤ => f (x + fun i => (v i : ℝ)))).mpr hv
    have hL_eq :
        (∑' v : Fin (n + 1) → ℤ, f (x + fun i => (v i : ℝ))) =
          ∑' k : ℤ, g (x 0 + k) := by
      rw [← eZ.tsum_eq (fun v => f (x + fun i => (v i : ℝ))), hL_sum.tsum_prod]
      refine tsum_congr fun k => tsum_congr fun m => ?_
      congr 1
      ext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [eZ]
      · simp [eZ, x']
    have hR_sum : Summable fun p : ℤ × (Fin n → ℤ) =>
        finFourier (n + 1) f (fun i => (eZ p i : ℝ)) *
          Complex.exp (2 * Real.pi * Complex.I * ((x ⬝ᵥ fun i => (eZ p i : ℝ) : ℝ) : ℂ)) := by
      have hF' : Summable fun p : ℤ × (Fin n → ℤ) =>
          ‖finFourier (n + 1) f (fun i => (eZ p i : ℝ))‖ :=
        (eZ.summable_iff (f := fun ξ : Fin (n + 1) → ℤ =>
          ‖finFourier (n + 1) f (fun i => (ξ i : ℝ))‖)).mpr hF
      refine Summable.of_norm_bounded hF' fun p => ?_
      have hnorm1 : ‖Complex.exp
          (2 * Real.pi * Complex.I * ((x ⬝ᵥ fun i => (eZ p i : ℝ) : ℝ) : ℂ))‖ = 1 :=
        norm_cexp_two_pi_i_mul_real (x ⬝ᵥ fun i => (eZ p i : ℝ))
      rw [norm_mul, hnorm1, mul_one]
    have hR_eq :
        (∑' k : ℤ, 𝓕 (g : ℝ → ℂ) (k : ℝ) *
            Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x 0))) =
          ∑' ξ : Fin (n + 1) → ℤ,
            finFourier (n + 1) f (fun i => (ξ i : ℝ)) *
              Complex.exp (2 * Real.pi * Complex.I * ((x ⬝ᵥ fun i => (ξ i : ℝ) : ℝ) : ℂ)) := by
      rw [← eZ.tsum_eq (fun ξ => finFourier (n + 1) f (fun i => (ξ i : ℝ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((x ⬝ᵥ fun i => (ξ i : ℝ) : ℝ) : ℂ))),
        hR_sum.tsum_prod]
      refine tsum_congr fun k => ?_
      rw [hFourierG k, hIH k, ← tsum_mul_right]
      refine tsum_congr fun ξ' => ?_
      have hdot : (x ⬝ᵥ fun i => (eZ (k, ξ') i : ℝ)) =
          x 0 * (k : ℝ) + (x' ⬝ᵥ fun i => (ξ' i : ℝ)) := by
        simp [eZ, x', dotProduct, Fin.sum_univ_succ]
      rw [hdot, mul_assoc]
      congr 1
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hL_eq, hg_poisson, hR_eq]

/-- Multivariate matrix-valued Poisson summation formula deduced from `Real.tsum_eq_tsum_fourier`
by induction on dimension `n` and entrywise Bochner-Fourier representation. -/
theorem op_poisson_summation_matrix (n r : ℕ) (F : (Fin n → ℝ) → Matrix (Fin r) (Fin r) ℂ)
    (hc : Continuous F)
    (hbound : ∀ a b : Fin r, ∃ C : ℝ,
      ∀ x : Fin n → ℝ, ‖F x a b‖ ≤ C * ∏ i : Fin n, (1 + (x i) ^ 2)⁻¹)
    (hF : ∀ a b : Fin r,
      Summable fun ξ : Fin n → ℤ => ‖finFourier n (fun x => F x a b) (fun i => (ξ i : ℝ))‖)
    (x : Fin n → ℝ) :
    (∑' v : Fin n → ℤ, F (x + fun i => (v i : ℝ))) =
      ∑' ξ : Fin n → ℤ,
        Complex.exp (2 * Real.pi * Complex.I * ((x ⬝ᵥ fun i => (ξ i : ℝ) : ℝ) : ℂ)) •
          matrixFinFourier n r F (fun i => (ξ i : ℝ)) := by
  have hsL : Summable fun v : Fin n → ℤ => F (x + fun i => (v i : ℝ)) := by
    rw [summable_matrix_iff]
    intro a b
    obtain ⟨C, hC⟩ := hbound a b
    have hC' : Summable fun v : Fin n → ℤ =>
        C * ∏ i : Fin n, (1 + (x i + v i) ^ 2)⁻¹ := by
      have hC0 : 0 ≤ C := by
        have h0 := hC 0
        have h1 : 0 < ∏ i : Fin n, (1 + ((0 : Fin n → ℝ) i) ^ 2)⁻¹ := by simp
        nlinarith [norm_nonneg (F 0 a b)]
      have hshift : ∀ v : Fin n → ℤ,
          ∏ i : Fin n, (1 + (x i + v i) ^ 2)⁻¹ ≤
            (∏ i : Fin n, 2 * (1 + (x i) ^ 2)) * ∏ i : Fin n, (1 + (v i : ℝ) ^ 2)⁻¹ := by
        intro v
        rw [← Finset.prod_mul_distrib]
        exact fin_prod_le_prod (fun _ => by positivity) fun i => inv_one_add_sq_shift_le (x i) (v i)
      exact Summable.of_nonneg_of_le (fun _ => by positivity)
        (fun v => mul_le_mul_of_nonneg_left (hshift v) hC0)
        (((summable_fin_prod_inv_sq n).mul_left _).mul_left C)
    refine Summable.of_norm_bounded hC' fun v => ?_
    simpa using hC (x + fun i => (v i : ℝ))
  have hsR : Summable fun ξ : Fin n → ℤ =>
      Complex.exp (2 * Real.pi * Complex.I * ((x ⬝ᵥ fun i => (ξ i : ℝ) : ℝ) : ℂ)) •
        matrixFinFourier n r F (fun i => (ξ i : ℝ)) := by
    rw [summable_matrix_iff]
    intro a b
    refine Summable.of_norm_bounded (hF a b) fun ξ => ?_
    have hnorm1 : ‖Complex.exp
        (2 * Real.pi * Complex.I * ((x ⬝ᵥ fun i => (ξ i : ℝ) : ℝ) : ℂ))‖ = 1 :=
      norm_cexp_two_pi_i_mul_real (x ⬝ᵥ fun i => (ξ i : ℝ))
    simp only [Matrix.smul_apply, smul_eq_mul, matrixFinFourier, Matrix.of_apply, norm_mul,
      hnorm1, one_mul, le_refl]
  ext a b
  rw [tsum_matrix_apply _ hsL a b, tsum_matrix_apply _ hsR a b]
  have hR :
      (∑' ξ : Fin n → ℤ,
          (Complex.exp (2 * Real.pi * Complex.I * ((x ⬝ᵥ fun i => (ξ i : ℝ) : ℝ) : ℂ)) •
            matrixFinFourier n r F (fun i => (ξ i : ℝ))) a b) =
        ∑' ξ : Fin n → ℤ,
          finFourier n (fun y => F y a b) (fun i => (ξ i : ℝ)) *
            Complex.exp (2 * Real.pi * Complex.I * ((x ⬝ᵥ fun i => (ξ i : ℝ) : ℝ) : ℂ)) := by
    refine tsum_congr fun ξ => ?_
    simp [matrixFinFourier, mul_comm]
  rw [hR]
  exact op_poisson_summation_fin n (fun y => F y a b) ((matrixEntryCLM r a b).continuous.comp hc)
    (hbound a b) (hF a b) x

private lemma symm_opIm_eq_ofReal_im {n : ℕ} {Z : Matrix (Fin n) (Fin n) ℂ} (hSym : Zᵀ = Z) :
    opIm Z = (Z.map Complex.im).map Complex.ofReal := by
  ext i j
  have hji : Z j i = Z i j := by
    have h := congr_fun (congr_fun hSym j) i
    simpa using h.symm
  unfold opIm opKernel
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.star_apply, Matrix.map_apply,
    RCLike.star_def, smul_eq_mul, hji]
  apply Complex.ext
  · simp [Complex.mul_re]
    ring
  · simp [Complex.mul_im]

private lemma symm_posDef_im_real {n : ℕ} {Z : Matrix (Fin n) (Fin n) ℂ}
    (hSym : Zᵀ = Z) (hZ : (opIm Z).PosDef) :
    (Z.map Complex.im).PosDef := by
  have hYsym : (Z.map Complex.im).IsHermitian := by
    ext i j
    have h := congr_fun (congr_fun hSym i) j
    simp only [Matrix.conjTranspose_apply, Matrix.map_apply, star_trivial] at h ⊢
    exact congrArg Complex.im h
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hYsym, fun v hv => ?_⟩
  let vc : Fin n → ℂ := fun i => (v i : ℂ)
  have hvc : vc ≠ 0 := by
    intro h0
    apply hv
    ext i
    exact Complex.ofReal_inj.mp (congr_fun h0 i)
  have hpos := hZ.re_dotProduct_pos hvc
  have hEq : star vc ⬝ᵥ (opIm Z *ᵥ vc) = ((v ⬝ᵥ ((Z.map Complex.im) *ᵥ v) : ℝ) : ℂ) := by
    rw [symm_opIm_eq_ofReal_im hSym]
    have hstar : star vc = vc := by ext i; simp [vc]
    rw [hstar]
    simp [dotProduct, Matrix.mulVec, vc, Complex.ofReal_sum, Complex.ofReal_mul]
  rw [hEq] at hpos
  simpa using hpos

private lemma neg_I_smul_eq {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℂ) :
    -Complex.I • Z =
      (Z.map Complex.im).map Complex.ofReal -
        Complex.I • (Z.map Complex.re).map Complex.ofReal := by
  ext i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.map_apply, smul_eq_mul, neg_mul]
  apply Complex.ext <;> simp

private structure SymmPosDefDiag (n : ℕ) (Z : Matrix (Fin n) (Fin n) ℂ) where
  P : Matrix (Fin n) (Fin n) ℝ
  μ : Fin n → ℝ
  hPdet : P.det ≠ 0
  hP_Y : Pᵀ * Z.map Complex.im * P = 1
  hP_X : Pᵀ * Z.map Complex.re * P = Matrix.diagonal μ
  hdiag : (P.map Complex.ofReal)ᵀ * (-Complex.I • Z) * (P.map Complex.ofReal) =
    Matrix.diagonal (fun j => (1 : ℂ) - Complex.I * (μ j : ℂ))

private def symmPosDefDiag_witness_empty :
    SymmPosDefDiag 0 (1 : Matrix (Fin 0) (Fin 0) ℂ) :=
  ⟨1, Fin.elim0, by simp, by ext i; exact Fin.elim0 i, by ext i; exact Fin.elim0 i,
    by ext i; exact Fin.elim0 i⟩

private noncomputable def posDefInvSqrt {n : ℕ} {Y : Matrix (Fin n) (Fin n) ℝ}
    (hY : Y.PosDef) : Matrix (Fin n) (Fin n) ℝ :=
  let hYherm := hY.isHermitian
  let U : Matrix (Fin n) (Fin n) ℝ := (hYherm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  U * Matrix.diagonal (fun i => (Real.sqrt (hYherm.eigenvalues i))⁻¹) * Uᵀ

private lemma posDefInvSqrt_transpose {n : ℕ} {Y : Matrix (Fin n) (Fin n) ℝ} (hY : Y.PosDef) :
    (posDefInvSqrt hY)ᵀ = posDefInvSqrt hY := by
  dsimp only [posDefInvSqrt]
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose,
    Matrix.transpose_transpose, ← Matrix.mul_assoc]

private lemma posDefInvSqrt_mul_self {n : ℕ} {Y : Matrix (Fin n) (Fin n) ℝ} (hY : Y.PosDef) :
    posDefInvSqrt hY * Y * posDefInvSqrt hY = 1 := by
  dsimp only [posDefInvSqrt]
  set hYherm := hY.isHermitian
  set U : Matrix (Fin n) (Fin n) ℝ := (hYherm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hUT : star U = Uᵀ := rfl
  have hU_mul : Uᵀ * U = 1 := by
    rw [← hUT]
    exact Unitary.coe_star_mul_self hYherm.eigenvectorUnitary
  have hUU_mul : U * Uᵀ = 1 := by
    rw [← hUT]
    exact Unitary.coe_mul_star_self hYherm.eigenvectorUnitary
  have hYspec : Y = U * Matrix.diagonal hYherm.eigenvalues * Uᵀ := by
    simpa [Unitary.conjStarAlgAut_apply, U, hUT] using hYherm.spectral_theorem
  have hDiag : Matrix.diagonal (fun i => (Real.sqrt (hYherm.eigenvalues i))⁻¹) *
      Matrix.diagonal hYherm.eigenvalues *
      Matrix.diagonal (fun i => (Real.sqrt (hYherm.eigenvalues i))⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    ext i
    have hi : 0 < hYherm.eigenvalues i := hY.eigenvalues_pos i
    have hsq : Real.sqrt (hYherm.eigenvalues i) * Real.sqrt (hYherm.eigenvalues i) =
        hYherm.eigenvalues i := Real.mul_self_sqrt hi.le
    have hne : Real.sqrt (hYherm.eigenvalues i) ≠ 0 := (Real.sqrt_pos.mpr hi).ne'
    field_simp [hne]
    linarith
  have hStep :
      U * Matrix.diagonal (fun i => (Real.sqrt (hYherm.eigenvalues i))⁻¹) * Uᵀ * Y *
          (U * Matrix.diagonal (fun i => (Real.sqrt (hYherm.eigenvalues i))⁻¹) * Uᵀ) =
        U * Matrix.diagonal (fun i => (Real.sqrt (hYherm.eigenvalues i))⁻¹) * Uᵀ *
          (U * Matrix.diagonal hYherm.eigenvalues * Uᵀ) *
          (U * Matrix.diagonal (fun i => (Real.sqrt (hYherm.eigenvalues i))⁻¹) * Uᵀ) :=
    congrArg (fun M : Matrix (Fin n) (Fin n) ℝ =>
      (U * Matrix.diagonal (fun i => (Real.sqrt (hYherm.eigenvalues i))⁻¹) * Uᵀ) * M *
        (U * Matrix.diagonal (fun i => (Real.sqrt (hYherm.eigenvalues i))⁻¹) * Uᵀ)) hYspec
  calc
    U * Matrix.diagonal (fun i => (Real.sqrt (hYherm.eigenvalues i))⁻¹) * Uᵀ * Y *
        (U * Matrix.diagonal (fun i => (Real.sqrt (hYherm.eigenvalues i))⁻¹) * Uᵀ)
        = U * Matrix.diagonal (fun i => (Real.sqrt (hYherm.eigenvalues i))⁻¹) *
            (Uᵀ * U) * Matrix.diagonal hYherm.eigenvalues * (Uᵀ * U) *
            Matrix.diagonal (fun i => (Real.sqrt (hYherm.eigenvalues i))⁻¹) * Uᵀ := by
          rw [hStep]
          simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal (fun i => (Real.sqrt (hYherm.eigenvalues i))⁻¹) *
            Matrix.diagonal hYherm.eigenvalues *
            Matrix.diagonal (fun i => (Real.sqrt (hYherm.eigenvalues i))⁻¹)) * Uᵀ := by
          rw [hU_mul]
          simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = U * 1 * Uᵀ := by rw [hDiag]
    _ = 1 := by rw [Matrix.mul_one, hUU_mul]

private lemma symmPosDefDiag_nonempty {n : ℕ} {Z : Matrix (Fin n) (Fin n) ℂ}
    (hSym : Zᵀ = Z) (hZ : (opIm Z).PosDef) : Nonempty (SymmPosDefDiag n Z) := by
  set Y : Matrix (Fin n) (Fin n) ℝ := Z.map Complex.im
  set X : Matrix (Fin n) (Fin n) ℝ := Z.map Complex.re
  have hY : Y.PosDef := symm_posDef_im_real hSym hZ
  set invSqrtY : Matrix (Fin n) (Fin n) ℝ := posDefInvSqrt hY
  have hInvSqrtYT : invSqrtYᵀ = invSqrtY := posDefInvSqrt_transpose hY
  have hInvSqrtY_Y : invSqrtY * Y * invSqrtY = 1 := posDefInvSqrt_mul_self hY
  set M : Matrix (Fin n) (Fin n) ℝ := invSqrtY * X * invSqrtY
  have hXsym : Xᵀ = X := by
    ext i j
    have h := congr_fun (congr_fun hSym i) j
    simpa [X] using congrArg Complex.re h
  have hMherm : M.IsHermitian := by
    show Mᴴ = M
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    simp only [M, Matrix.transpose_mul, hInvSqrtYT, hXsym, Matrix.mul_assoc]
  set Q : Matrix (Fin n) (Fin n) ℝ := (hMherm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hQT : star Q = Qᵀ := rfl
  have hQ_mul : Qᵀ * Q = 1 := by
    rw [← hQT]
    exact Unitary.coe_star_mul_self hMherm.eigenvectorUnitary
  have hMspec : M = Q * Matrix.diagonal hMherm.eigenvalues * Qᵀ := by
    simpa [Unitary.conjStarAlgAut_apply, Q, hQT] using hMherm.spectral_theorem
  set P : Matrix (Fin n) (Fin n) ℝ := invSqrtY * Q
  have hPY : Pᵀ * Y * P = 1 := by
    calc
      Pᵀ * Y * P = Qᵀ * (invSqrtY * Y * invSqrtY) * Q := by
        simp only [P, Matrix.transpose_mul, hInvSqrtYT, Matrix.mul_assoc]
      _ = Qᵀ * 1 * Q := by rw [hInvSqrtY_Y]
      _ = 1 := by rw [Matrix.mul_one, hQ_mul]
  have hPX : Pᵀ * X * P = Matrix.diagonal hMherm.eigenvalues := by
    calc
      Pᵀ * X * P = Qᵀ * M * Q := by
        simp only [P, M, Matrix.transpose_mul, hInvSqrtYT, Matrix.mul_assoc]
      _ = (Qᵀ * Q) * Matrix.diagonal hMherm.eigenvalues * (Qᵀ * Q) := by
        conv_lhs => rw [hMspec]
        simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal hMherm.eigenvalues := by
        rw [hQ_mul, Matrix.one_mul, Matrix.mul_one]
  have hPdet : P.det ≠ 0 := by
    intro h0
    have h1 : (Pᵀ * Y * P).det = (1 : Matrix (Fin n) (Fin n) ℝ).det := congrArg Matrix.det hPY
    rw [Matrix.det_mul, Matrix.det_mul, h0, mul_zero, Matrix.det_one] at h1
    exact zero_ne_one h1
  have hdiag : (P.map Complex.ofReal)ᵀ * (-Complex.I • Z) * (P.map Complex.ofReal) =
      Matrix.diagonal (fun j => (1 : ℂ) - Complex.I * (hMherm.eigenvalues j : ℂ)) := by
    set PC : Matrix (Fin n) (Fin n) ℂ := P.map Complex.ofReal
    have hPCT : PCᵀ = Pᵀ.map Complex.ofReal := by
      ext i j; simp [PC]
    have hPC_Y : PCᵀ * Y.map Complex.ofReal * PC = 1 := by
      rw [hPCT]
      change (Pᵀ.map Complex.ofRealHom) * (Y.map Complex.ofRealHom) *
          (P.map Complex.ofRealHom) = 1
      rw [← Matrix.map_mul, ← Matrix.map_mul, hPY,
        Matrix.map_one Complex.ofRealHom (map_zero _) (map_one _)]
    have hPC_X : PCᵀ * X.map Complex.ofReal * PC =
        Matrix.diagonal (fun j => (hMherm.eigenvalues j : ℂ)) := by
      rw [hPCT]
      change (Pᵀ.map Complex.ofRealHom) * (X.map Complex.ofRealHom) *
          (P.map Complex.ofRealHom) = Matrix.diagonal (fun j => (hMherm.eigenvalues j : ℂ))
      rw [← Matrix.map_mul, ← Matrix.map_mul, hPX]
      ext i j
      by_cases hij : i = j <;> simp [Matrix.diagonal, hij]
    rw [neg_I_smul_eq Z, Matrix.mul_sub, Matrix.sub_mul, mul_smul_comm, smul_mul_assoc]
    change PCᵀ * Y.map Complex.ofReal * PC -
        Complex.I • (PCᵀ * X.map Complex.ofReal * PC) = _
    rw [hPC_Y, hPC_X]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [Matrix.diagonal]
    · simp [Matrix.diagonal, hij]
  exact ⟨⟨P, hMherm.eigenvalues, hPdet, hPY, hPX, hdiag⟩⟩

private noncomputable def symmPosDefDiag {n : ℕ} {Z : Matrix (Fin n) (Fin n) ℂ}
    (hSym : Zᵀ = Z) (hZ : (opIm Z).PosDef) : SymmPosDefDiag n Z :=
  Classical.choice (symmPosDefDiag_nonempty hSym hZ)

open Classical in
/-- Canonical continuous branch of `det(-i Z)^{1/2}` defined via simultaneous real congruence
diagonalization `Pᵀ (-i Z) P = diag(1 - i μ_j)` on symmetric `Zᵀ = Z` with `(opIm Z).PosDef`. -/
noncomputable def sqrtDetNegIZ (n : ℕ) (Z : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  if h : Zᵀ = Z ∧ (opIm Z).PosDef then
    let d := symmPosDefDiag h.1 h.2
    (∏ j : Fin n, ((1 : ℂ) - Complex.I * (d.μ j : ℂ)) ^ (1 / 2 : ℂ)) / ((|d.P.det| : ℝ) : ℂ)
  else 0

theorem sqrt_det_neg_i_z_sq (n : ℕ) (Z : Matrix (Fin n) (Fin n) ℂ)
    (hSym : Zᵀ = Z) (hZ : (opIm Z).PosDef) :
    (sqrtDetNegIZ n Z) ^ 2 = (-Complex.I • Z).det := by
  rw [sqrtDetNegIZ, dite_eq_left ⟨hSym, hZ⟩]
  dsimp only
  let d := symmPosDefDiag hSym hZ
  have hdetDiag :
      (d.P.det : ℂ) ^ 2 * (-Complex.I • Z).det =
        ∏ j : Fin n, ((1 : ℂ) - Complex.I * (d.μ j : ℂ)) := by
    have h1 := congrArg Matrix.det d.hdiag
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at h1
    change (d.P.map Complex.ofRealHom).det * (-Complex.I • Z).det *
        (d.P.map Complex.ofRealHom).det =
      (Matrix.diagonal fun j => (1 : ℂ) - Complex.I * (d.μ j : ℂ)).det at h1
    rw [← RingHom.mapMatrix_apply Complex.ofRealHom, ← RingHom.map_det,
      Matrix.det_diagonal] at h1
    simpa [pow_two, mul_assoc, mul_comm, mul_left_comm] using h1
  have hP0 : (d.P.det : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr d.hPdet
  have hAbsSq : ((|d.P.det| : ℝ) : ℂ) ^ 2 = (d.P.det : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, sq_abs, Complex.ofReal_pow]
  have hProdSq :
      (∏ j : Fin n, ((1 : ℂ) - Complex.I * (d.μ j : ℂ)) ^ (1 / 2 : ℂ)) ^ 2 =
        ∏ j : Fin n, ((1 : ℂ) - Complex.I * (d.μ j : ℂ)) := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hne : (1 : ℂ) - Complex.I * (d.μ j : ℂ) ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp at hre
    rw [pow_two, ← Complex.cpow_add _ _ hne]
    norm_num
  rw [div_pow, hProdSq, hAbsSq]
  have hAbsNe : ((|d.P.det| : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr d.hPdet)
  rw [div_eq_iff (pow_ne_zero 2 hP0)]
  exact hdetDiag.symm.trans (by ring)

theorem sqrt_det_neg_i_z_ne_zero (n : ℕ) (Z : Matrix (Fin n) (Fin n) ℂ)
    (hSym : Zᵀ = Z) (hZ : (opIm Z).PosDef) :
    sqrtDetNegIZ n Z ≠ 0 := by
  rw [sqrtDetNegIZ, dite_eq_left ⟨hSym, hZ⟩]
  dsimp only
  let d := symmPosDefDiag hSym hZ
  refine div_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ => ?_)
    (Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr d.hPdet))
  have hne : (1 : ℂ) - Complex.I * (d.μ j : ℂ) ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp at hre
  intro h0
  exact hne ((Complex.cpow_eq_zero_iff _ _).mp h0).1

private lemma symm_neg_inv_of_symm_posDef {n : ℕ} {Z : Matrix (Fin n) (Fin n) ℂ}
    (hSym : Zᵀ = Z) (hZ : (opIm Z).PosDef) :
    (-Z⁻¹)ᵀ = -Z⁻¹ ∧ IsUnit Z.det := by
  have hS : IsStrictPosIm Z := matrix_pos_def_is_strict_pos_im Z hZ
  have hUnit : IsUnit Z := is_strict_pos_im_is_unit Z hS
  have hUnitDet : IsUnit Z.det := (Matrix.isUnit_iff_isUnit_det Z).mp hUnit
  refine ⟨?_, hUnitDet⟩
  rw [Matrix.transpose_neg, Matrix.transpose_nonsing_inv, hSym]

private lemma neg_I_Z_inv_eq {n : ℕ} {Z : Matrix (Fin n) (Fin n) ℂ}
    (hSym : Zᵀ = Z) (hZ : (opIm Z).PosDef) :
    let d := symmPosDefDiag hSym hZ
    let PC := d.P.map Complex.ofReal
    let Dinv := Matrix.diagonal (fun j => ((1 : ℂ) - Complex.I * (d.μ j : ℂ))⁻¹)
    (-Complex.I • Z)⁻¹ = PC * Dinv * PCᵀ ∧ (-Complex.I • Z)⁻¹ = Complex.I • Z⁻¹ := by
  intro d PC Dinv
  have hUnitDet : IsUnit Z.det := (symm_neg_inv_of_symm_posDef hSym hZ).2
  have hPCdet : IsUnit PC.det := by
    change IsUnit (d.P.map Complex.ofRealHom).det
    rw [← RingHom.mapMatrix_apply Complex.ofRealHom, ← RingHom.map_det]
    exact Ne.isUnit (Complex.ofReal_ne_zero.mpr d.hPdet)
  have hPCTdet : IsUnit (PCᵀ).det := by
    rw [Matrix.det_transpose]
    exact hPCdet
  have hPCmul : PC⁻¹ * PC = 1 := Matrix.nonsing_inv_mul PC hPCdet
  have hmulPC : PC * PC⁻¹ = 1 := Matrix.mul_nonsing_inv PC hPCdet
  have hPCTmul : (PCᵀ)⁻¹ * PCᵀ = 1 := Matrix.nonsing_inv_mul PCᵀ hPCTdet
  have hDinv : Matrix.diagonal (fun j => (1 : ℂ) - Complex.I * (d.μ j : ℂ)) * Dinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    ext j
    have hne : (1 : ℂ) - Complex.I * (d.μ j : ℂ) ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp at hre
    exact mul_inv_cancel₀ hne
  have hRight : (-Complex.I • Z) * (PC * Dinv * PCᵀ) = 1 := by
    have h1 := d.hdiag
    have h2 : (-Complex.I • Z) =
        (PCᵀ)⁻¹ * Matrix.diagonal (fun j => (1 : ℂ) - Complex.I * (d.μ j : ℂ)) * PC⁻¹ := by
      calc
        (-Complex.I • Z)
            = ((PCᵀ)⁻¹ * PCᵀ) * (-Complex.I • Z) * (PC * PC⁻¹) := by
              rw [hPCTmul, hmulPC, Matrix.one_mul, Matrix.mul_one]
        _ = (PCᵀ)⁻¹ * (PCᵀ * (-Complex.I • Z) * PC) * PC⁻¹ := by
              simp only [Matrix.mul_assoc]
        _ = (PCᵀ)⁻¹ * Matrix.diagonal (fun j => (1 : ℂ) - Complex.I * (d.μ j : ℂ)) * PC⁻¹ := by
              rw [h1]
    calc
      (-Complex.I • Z) * (PC * Dinv * PCᵀ)
          = (PCᵀ)⁻¹ * Matrix.diagonal (fun j => (1 : ℂ) - Complex.I * (d.μ j : ℂ)) *
              (PC⁻¹ * PC) * Dinv * PCᵀ := by
            rw [h2]
            simp only [Matrix.mul_assoc]
      _ = (PCᵀ)⁻¹ * (Matrix.diagonal (fun j => (1 : ℂ) - Complex.I * (d.μ j : ℂ)) * Dinv) *
            PCᵀ := by
          rw [hPCmul, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = (PCᵀ)⁻¹ * PCᵀ := by rw [hDinv, Matrix.mul_one]
      _ = 1 := hPCTmul
  have hInv1 : (-Complex.I • Z)⁻¹ = PC * Dinv * PCᵀ := Matrix.inv_eq_right_inv hRight
  have hRight2 : (-Complex.I • Z) * (Complex.I • Z⁻¹) = 1 := by
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, Matrix.mul_nonsing_inv Z hUnitDet]
    have hII : (-Complex.I) * Complex.I = (1 : ℂ) := by
      rw [neg_mul, Complex.I_mul_I, neg_neg]
    rw [hII, one_smul]
  exact ⟨hInv1, Matrix.inv_eq_right_inv hRight2⟩

private lemma real_symm_posDef_map_ofReal {n : ℕ} {Y : Matrix (Fin n) (Fin n) ℝ}
    (hYsym : Yᵀ = Y) (hY : Y.PosDef) :
    (Y.map Complex.ofReal).PosDef := by
  have hHerm : (Y.map Complex.ofReal).IsHermitian := by
    ext i j
    have h := congr_fun (congr_fun hYsym i) j
    simp only [Matrix.conjTranspose_apply, Matrix.map_apply, RCLike.star_def, Complex.conj_ofReal]
    exact congrArg Complex.ofReal h
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hHerm, fun u hu => ?_⟩
  let uRe : Fin n → ℝ := fun i => (u i).re
  let uIm : Fin n → ℝ := fun i => (u i).im
  have hOr : uRe ≠ 0 ∨ uIm ≠ 0 := by
    by_contra hBoth
    push Not at hBoth
    apply hu
    ext i
    apply Complex.ext
    · exact congr_fun hBoth.1 i
    · exact congr_fun hBoth.2 i
  have hQuadRe :
      (star u ⬝ᵥ (Y.map Complex.ofReal *ᵥ u)).re =
        uRe ⬝ᵥ (Y *ᵥ uRe) + uIm ⬝ᵥ (Y *ᵥ uIm) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Pi.star_apply, RCLike.star_def,
      Finset.mul_sum]
    rw [Complex.re_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.re_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [uRe, uIm, Complex.mul_re]
  have hQuadIm : (star u ⬝ᵥ (Y.map Complex.ofReal *ᵥ u)).im = 0 := by
    have h1 : (star u ⬝ᵥ (Y.map Complex.ofReal *ᵥ u)).im =
        ∑ i : Fin n, ∑ j : Fin n, Y i j * (uRe i * uIm j - uIm i * uRe j) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Pi.star_apply, RCLike.star_def,
        Finset.mul_sum, Complex.im_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp [uRe, uIm, Complex.mul_im]
      ring
    have hNeg :
        (∑ i : Fin n, ∑ j : Fin n, Y i j * (uRe i * uIm j - uIm i * uRe j)) =
          -(∑ i : Fin n, ∑ j : Fin n, Y i j * (uRe i * uIm j - uIm i * uRe j)) := by
      calc
        ∑ i : Fin n, ∑ j : Fin n, Y i j * (uRe i * uIm j - uIm i * uRe j)
            = ∑ j : Fin n, ∑ i : Fin n, Y i j * (uRe i * uIm j - uIm i * uRe j) :=
              Finset.sum_comm
        _ = ∑ j : Fin n, ∑ i : Fin n, -(Y j i * (uRe j * uIm i - uIm j * uRe i)) := by
              refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
              have hji : Y i j = Y j i := congr_fun (congr_fun hYsym j) i
              rw [hji]
              ring
        _ = -(∑ i : Fin n, ∑ j : Fin n, Y i j * (uRe i * uIm j - uIm i * uRe j)) := by
              simp only [Finset.sum_neg_distrib]
    rw [h1]
    linarith
  have hYf := (Matrix.posDef_iff_dotProduct_mulVec.mp hY).2
  have hPosRe : 0 < (star u ⬝ᵥ (Y.map Complex.ofReal *ᵥ u)).re := by
    rw [hQuadRe]
    rcases hOr with hRe | hIm
    · have h1 : 0 < uRe ⬝ᵥ (Y *ᵥ uRe) := by simpa using hYf hRe
      have h2 : 0 ≤ uIm ⬝ᵥ (Y *ᵥ uIm) := by
        by_cases h0 : uIm = 0
        · simp [h0]
        · simpa using (hYf h0).le
      linarith
    · have h1 : 0 ≤ uRe ⬝ᵥ (Y *ᵥ uRe) := by
        by_cases h0 : uRe = 0
        · simp [h0]
        · simpa using (hYf h0).le
      have h2 : 0 < uIm ⬝ᵥ (Y *ᵥ uIm) := by simpa using hYf hIm
      linarith
  exact Complex.lt_def.mpr ⟨hPosRe, hQuadIm.symm⟩

theorem symm_pos_def_neg_inv {n : ℕ} {Z : Matrix (Fin n) (Fin n) ℂ}
    (hSym : Zᵀ = Z) (hZ : (opIm Z).PosDef) :
    (-Z⁻¹)ᵀ = -Z⁻¹ ∧ (opIm (-Z⁻¹)).PosDef := by
  refine ⟨(symm_neg_inv_of_symm_posDef hSym hZ).1, ?_⟩
  have hNegSym : (-Z⁻¹)ᵀ = -Z⁻¹ := (symm_neg_inv_of_symm_posDef hSym hZ).1
  rw [symm_opIm_eq_ofReal_im hNegSym]
  let Y' : Matrix (Fin n) (Fin n) ℝ := (-Z⁻¹).map Complex.im
  have hY'sym : Y'ᵀ = Y' := by
    ext i j
    have h := congr_fun (congr_fun hNegSym i) j
    simpa [Y'] using congrArg Complex.im h
  have hY'pos : Y'.PosDef := by
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr
      ⟨by show Y'ᴴ = Y'; rw [Matrix.conjTranspose_eq_transpose_of_trivial]; exact hY'sym,
      fun v hv => ?_⟩
    let d := symmPosDefDiag hSym hZ
    have hInv := neg_I_Z_inv_eq hSym hZ
    let vc : Fin n → ℂ := fun i => (v i : ℂ)
    let w : Fin n → ℝ := d.Pᵀ *ᵥ v
    have hw : w ≠ 0 := by
      intro h0
      apply hv
      have hdetT : IsUnit (d.Pᵀ).det := by
        rw [Matrix.det_transpose]
        exact isUnit_iff_ne_zero.mpr d.hPdet
      have h1 : (d.Pᵀ)⁻¹ *ᵥ w = 0 := by rw [h0, Matrix.mulVec_zero]
      dsimp only [w] at h1
      rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdetT, Matrix.one_mulVec] at h1
    have hY're : v ⬝ᵥ (Y' *ᵥ v) = (vc ⬝ᵥ ((-Complex.I • Z)⁻¹ *ᵥ vc)).re := by
      have him : (vc ⬝ᵥ ((-Z⁻¹) *ᵥ vc)).im = v ⬝ᵥ (Y' *ᵥ v) := by
        have h1 := im_quad_form_eq_re_op_im (-Z⁻¹) v
        dsimp only at h1
        rw [symm_opIm_eq_ofReal_im hNegSym] at h1
        have h2 : (vc ⬝ᵥ (Y'.map Complex.ofReal *ᵥ vc)).re = v ⬝ᵥ (Y' *ᵥ v) := by
          simp [dotProduct, Matrix.mulVec, vc]
        rw [h1, h2]
      have hNegIZ : Complex.I • Z⁻¹ = -Complex.I • (-Z⁻¹) := by
        ext i j
        simp [smul_eq_mul]
      have hquad :
          vc ⬝ᵥ ((-Complex.I • Z)⁻¹ *ᵥ vc) = -Complex.I * (vc ⬝ᵥ ((-Z⁻¹) *ᵥ vc)) := by
        rw [hInv.2, hNegIZ, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      rw [← him, hquad, Complex.mul_re]
      simp
    have hQuadDiag :
        (vc ⬝ᵥ ((-Complex.I • Z)⁻¹ *ᵥ vc)).re =
          ∑ j : Fin n, (w j) ^ 2 / (1 + (d.μ j) ^ 2) := by
      rw [hInv.1]
      let PC := d.P.map Complex.ofReal
      let Dinv := Matrix.diagonal (fun j => ((1 : ℂ) - Complex.I * (d.μ j : ℂ))⁻¹)
      have hleft : vc ᵥ* PC = fun j => (w j : ℂ) := by
        ext j
        simp [Matrix.vecMul, dotProduct, w, Matrix.mulVec, PC, vc, mul_comm,
          Complex.ofReal_sum, Complex.ofReal_mul]
      have hright : PCᵀ *ᵥ vc = fun j => (w j : ℂ) := by
        ext j
        simp [Matrix.mulVec, dotProduct, w, PC, vc, Complex.ofReal_sum, Complex.ofReal_mul]
      calc
        (vc ⬝ᵥ ((PC * Dinv * PCᵀ) *ᵥ vc)).re
            = ((vc ᵥ* PC) ⬝ᵥ (Dinv *ᵥ (PCᵀ *ᵥ vc))).re := by
              rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
                Matrix.dotProduct_mulVec]
        _ = (∑ j : Fin n, ((w j : ℂ) *
              ((w j : ℂ) * ((1 : ℂ) - Complex.I * (d.μ j : ℂ))⁻¹))).re := by
              rw [hleft, hright]
              simp only [dotProduct, Matrix.mulVec_diagonal, Dinv]
              refine congrArg Complex.re (Finset.sum_congr rfl fun j _ => ?_)
              ring
        _ = ∑ j : Fin n, (w j) ^ 2 / (1 + (d.μ j) ^ 2) := by
              rw [Complex.re_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              have hsq : ((w j : ℂ) * ((w j : ℂ) * ((1 : ℂ) - Complex.I * (d.μ j : ℂ))⁻¹)) =
                  ((w j ^ 2 : ℝ) : ℂ) * ((1 : ℂ) - Complex.I * (d.μ j : ℂ))⁻¹ := by
                push_cast
                ring
              rw [hsq, Complex.re_ofReal_mul, Complex.inv_re]
              have hre : ((1 : ℂ) - Complex.I * (d.μ j : ℂ)).re = 1 := by simp
              have him : ((1 : ℂ) - Complex.I * (d.μ j : ℂ)).im = -d.μ j := by simp
              have hns : Complex.normSq ((1 : ℂ) - Complex.I * (d.μ j : ℂ)) = 1 + (d.μ j) ^ 2 := by
                rw [Complex.normSq_apply, hre, him]
                ring
              rw [hre, hns]
              ring
    simp only [star_trivial]
    rw [hY're, hQuadDiag]
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hw
    have hjpos : 0 < (w j₀) ^ 2 / (1 + (d.μ j₀) ^ 2) :=
      div_pos (sq_pos_of_ne_zero hj₀) (by positivity)
    exact Finset.sum_pos' (fun j _ => by positivity) ⟨j₀, Finset.mem_univ j₀, hjpos⟩
  exact real_symm_posDef_map_ofReal hY'sym hY'pos

theorem sqrt_det_neg_i_z_of_pure_imag {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℝ)
    (hY : Y.PosDef) :
    let Z := Complex.I • Y.map Complex.ofReal
    sqrtDetNegIZ n Z = ((-Complex.I • Z).det) ^ (1 / 2 : ℂ) := by
  intro Z
  have hYsym : Yᵀ = Y := by
    ext i j
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (congr_fun (congr_fun hY.isHermitian.eq j) i).symm
  have hSym : Zᵀ = Z := by
    ext i j
    have h := (congr_fun (congr_fun hYsym i) j).symm
    simp [Z, h]
  have hZ : (opIm Z).PosDef := by
    have hIm : Z.map Complex.im = Y := by
      ext i j; simp [Z]
    have hOp : opIm Z = Y.map Complex.ofReal := by
      rw [symm_opIm_eq_ofReal_im hSym, hIm]
    rw [hOp]
    exact real_symm_posDef_map_ofReal hYsym hY
  rw [sqrtDetNegIZ, dite_eq_left ⟨hSym, hZ⟩]
  dsimp only
  let d := symmPosDefDiag hSym hZ
  have hX0 : Z.map Complex.re = 0 := by
    ext i j; simp [Z]
  have hμ0 : ∀ j : Fin n, d.μ j = 0 := by
    have hdiag0 : Matrix.diagonal d.μ = 0 := by
      rw [← d.hP_X, hX0, Matrix.mul_zero, Matrix.zero_mul]
    intro j
    simpa using congr_fun (congr_fun hdiag0 j) j
  have hProd1 : (∏ j : Fin n, ((1 : ℂ) - Complex.I * (d.μ j : ℂ)) ^ (1 / 2 : ℂ)) = 1 := by
    refine Finset.prod_eq_one fun j _ => ?_
    simp [hμ0 j]
  have hNegIZ_eq : -Complex.I • Z = Y.map Complex.ofReal := by
    ext i j
    simp [Z, ← mul_assoc, Complex.I_mul_I]
  have hImEq : Z.map Complex.im = Y := by
    ext i j; simp [Z]
  have hPdetY : d.P.det ^ 2 * Y.det = 1 := by
    have h := congrArg Matrix.det d.hP_Y
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hImEq, Matrix.det_one] at h
    calc
      d.P.det ^ 2 * Y.det = d.P.det * Y.det * d.P.det := by ring
      _ = 1 := h
  have hYdetPos : 0 < Y.det := hY.det_pos
  have hAbsDet : |d.P.det| = (Real.sqrt Y.det)⁻¹ := by
    have hsq : |d.P.det| ^ 2 = ((Real.sqrt Y.det)⁻¹) ^ 2 := by
      rw [sq_abs, inv_pow, Real.sq_sqrt hYdetPos.le]
      field_simp [hYdetPos.ne']
      linarith [hPdetY]
    have hpos1 : 0 ≤ |d.P.det| := abs_nonneg _
    have hpos2 : 0 ≤ (Real.sqrt Y.det)⁻¹ := by positivity
    nlinarith [sq_nonneg (|d.P.det| - (Real.sqrt Y.det)⁻¹)]
  rw [hProd1, hAbsDet, hNegIZ_eq]
  have hDetMap : (Y.map Complex.ofReal).det = (Y.det : ℂ) := by
    change (Y.map Complex.ofRealHom).det = (Complex.ofRealHom Y.det)
    rw [← RingHom.mapMatrix_apply Complex.ofRealHom, ← RingHom.map_det]
  rw [hDetMap, one_div, Complex.ofReal_inv, inv_inv, Real.sqrt_eq_rpow,
    Complex.ofReal_cpow hYdetPos.le]
  norm_num

theorem sqrt_det_neg_i_z_one (Z : Matrix (Fin 1) (Fin 1) ℂ)
    (hSym : Zᵀ = Z) (hZ : (opIm Z).PosDef) :
    sqrtDetNegIZ 1 Z = ((-Complex.I • Z).det) ^ (1 / 2 : ℂ) := by
  rw [sqrtDetNegIZ, dite_eq_left ⟨hSym, hZ⟩]
  dsimp only
  let d := symmPosDefDiag hSym hZ
  have hdetDiag :
      (d.P.det : ℂ) ^ 2 * (-Complex.I • Z).det = (1 : ℂ) - Complex.I * (d.μ 0 : ℂ) := by
    have h1 := congrArg Matrix.det d.hdiag
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at h1
    change (d.P.map Complex.ofRealHom).det * (-Complex.I • Z).det *
        (d.P.map Complex.ofRealHom).det =
      (Matrix.diagonal fun j => (1 : ℂ) - Complex.I * (d.μ j : ℂ)).det at h1
    rw [← RingHom.mapMatrix_apply Complex.ofRealHom, ← RingHom.map_det,
      Matrix.det_diagonal] at h1
    simpa [pow_two, mul_assoc, mul_comm, mul_left_comm] using h1
  have hP0 : 0 < |d.P.det| := abs_pos.mpr d.hPdet
  have hDetZ : (-Complex.I • Z).det =
      ((1 : ℂ) - Complex.I * (d.μ 0 : ℂ)) * ((|d.P.det| ^ 2 : ℝ) : ℂ)⁻¹ := by
    have hAbsSq : ((|d.P.det| ^ 2 : ℝ) : ℂ) = (d.P.det : ℂ) ^ 2 := by
      rw [sq_abs, Complex.ofReal_pow]
    have hPne : ((|d.P.det| ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (pow_pos hP0 2).ne'
    rw [eq_mul_inv_iff_mul_eq₀ hPne, mul_comm, hAbsSq]
    exact hdetDiag
  have hmul :
      ((|d.P.det| ^ 2 : ℝ) : ℂ)⁻¹ = (((|d.P.det| ^ 2)⁻¹ : ℝ) : ℂ) := by simp
  have hPosR : 0 < (|d.P.det| ^ 2)⁻¹ := by positivity
  have hSplit :
      (((1 : ℂ) - Complex.I * (d.μ 0 : ℂ)) * (((|d.P.det| ^ 2)⁻¹ : ℝ) : ℂ)) ^ (1 / 2 : ℂ) =
        ((1 : ℂ) - Complex.I * (d.μ 0 : ℂ)) ^ (1 / 2 : ℂ) *
          ((((|d.P.det| ^ 2)⁻¹ : ℝ) : ℂ)) ^ (1 / 2 : ℂ) := by
    have hre : 0 < ((1 : ℂ) - Complex.I * (d.μ 0 : ℂ)).re := by simp
    have habs : |((1 : ℂ) - Complex.I * (d.μ 0 : ℂ)).arg| < Real.pi / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
    have hArg0 : ((((|d.P.det| ^ 2)⁻¹ : ℝ) : ℂ)).arg = 0 :=
      Complex.arg_ofReal_of_nonneg hPosR.le
    exact Complex.mul_cpow (by
      rw [hArg0, add_zero]
      constructor <;> linarith [(abs_lt.mp habs).1, (abs_lt.mp habs).2, Real.pi_pos]) (1 / 2 : ℂ)
  have hPowAbs :
      ((((|d.P.det| ^ 2)⁻¹ : ℝ) : ℂ)) ^ (1 / 2 : ℂ) = ((|d.P.det| : ℝ) : ℂ)⁻¹ := by
    rw [show (1 / 2 : ℂ) = ((2⁻¹ : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow hPosR.le,
      ← Complex.ofReal_inv]
    congr 1
    rw [show (2⁻¹ : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, Real.sqrt_inv,
      Real.sqrt_sq hP0.le]
  rw [Fin.prod_univ_one, div_eq_mul_inv, hDetZ, hmul, hSplit, hPowAbs]

/-- Explicit Gaussian Fourier transform in `n` real variables for symmetric `Zᵀ = Z`
with `(opIm Z).PosDef`. -/
theorem fin_fourier_gaussian_matrix (n : ℕ) (Z : Matrix (Fin n) (Fin n) ℂ) (D : Fin n → ℂ)
    (hSym : Zᵀ = Z) (hZ : (opIm Z).PosDef) (ξ : Fin n → ℝ) :
    finFourier n
        (fun x : Fin n → ℝ =>
          Complex.exp (Real.pi * Complex.I *
            ((fun i => (x i : ℂ)) ⬝ᵥ (Z *ᵥ fun i => (x i : ℂ)) +
              2 * ((fun i => (x i : ℂ)) ⬝ᵥ D)))) ξ =
      (sqrtDetNegIZ n Z)⁻¹ *
        Complex.exp (Real.pi * Complex.I *
          (((fun i => (ξ i : ℂ)) - D) ⬝ᵥ ((-Z⁻¹) *ᵥ ((fun i => (ξ i : ℂ)) - D)))) := by
  let d := symmPosDefDiag hSym hZ
  let PC : Matrix (Fin n) (Fin n) ℂ := d.P.map Complex.ofReal
  let f : (Fin n → ℝ) → ℂ := fun x =>
    Complex.exp (-2 * Real.pi * Complex.I * (x ⬝ᵥ ξ) +
      Real.pi * Complex.I *
        ((fun i => (x i : ℂ)) ⬝ᵥ (Z *ᵥ fun i => (x i : ℂ)) +
          2 * ((fun i => (x i : ℂ)) ⬝ᵥ D)))
  have hFourierEq :
      finFourier n
          (fun x : Fin n → ℝ =>
            Complex.exp (Real.pi * Complex.I *
              ((fun i => (x i : ℂ)) ⬝ᵥ (Z *ᵥ fun i => (x i : ℂ)) +
                2 * ((fun i => (x i : ℂ)) ⬝ᵥ D)))) ξ =
        ∫ x : Fin n → ℝ, f x := by
    unfold finFourier
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only [f]
    rw [← Complex.exp_add]
  have hLinMap :
      Measure.map (Matrix.mulVecLin d.P) (volume : Measure (Fin n → ℝ)) =
        ENNReal.ofReal |(d.P.det)⁻¹| • (volume : Measure (Fin n → ℝ)) := by
    have hdet : LinearMap.det (Matrix.mulVecLin d.P) ≠ 0 := by
      rw [← Matrix.toLin'_apply', LinearMap.det_toLin']
      exact d.hPdet
    have h := Measure.map_linearMap_addHaar_pi_eq_smul_addHaar hdet (volume : Measure (Fin n → ℝ))
    rwa [← Matrix.toLin'_apply', LinearMap.det_toLin'] at h
  have hfCont : Continuous f := Complex.continuous_exp.comp (by fun_prop)
  have hMapInt :
      ∫ x : Fin n → ℝ, f x ∂(Measure.map (Matrix.mulVecLin d.P) volume) =
        ∫ u : Fin n → ℝ, f (d.P *ᵥ u) :=
    integral_map (Matrix.mulVecLin d.P).continuous_of_finiteDimensional.aemeasurable
      hfCont.aestronglyMeasurable
  rw [hLinMap, integral_smul_measure] at hMapInt
  have hAbsPos : 0 < |d.P.det| := abs_pos.mpr d.hPdet
  have hSmulEq :
      (ENNReal.ofReal |(d.P.det)⁻¹|).toReal • (∫ x : Fin n → ℝ, f x) =
        |(d.P.det)⁻¹| • (∫ x : Fin n → ℝ, f x) := by
    rw [ENNReal.toReal_ofReal (abs_nonneg _)]
  have hIntTransform :
      ∫ x : Fin n → ℝ, f x = ((|d.P.det| : ℝ) : ℂ) * ∫ u : Fin n → ℝ, f (d.P *ᵥ u) := by
    have h1 : |(d.P.det)⁻¹| • (∫ x : Fin n → ℝ, f x) = ∫ u : Fin n → ℝ, f (d.P *ᵥ u) := by
      simpa [hSmulEq] using hMapInt
    have h2 :
        ((|(d.P.det)⁻¹| : ℝ) : ℂ) * (∫ x : Fin n → ℝ, f x) = ∫ u : Fin n → ℝ, f (d.P *ᵥ u) := by
      simpa [Complex.real_smul] using h1
    have hInv : ((|(d.P.det)⁻¹| : ℝ) : ℂ) = ((|d.P.det| : ℝ) : ℂ)⁻¹ := by
      rw [abs_inv, Complex.ofReal_inv]
    rw [hInv] at h2
    have hne : ((|d.P.det| : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hAbsPos.ne'
    calc
      ∫ x : Fin n → ℝ, f x
          = ((|d.P.det| : ℝ) : ℂ) * ((((|d.P.det| : ℝ) : ℂ)⁻¹) * ∫ x : Fin n → ℝ, f x) := by
            field_simp [hne]
      _ = ((|d.P.det| : ℝ) : ℂ) * ∫ u : Fin n → ℝ, f (d.P *ᵥ u) := by rw [h2]
  let w : Fin n → ℂ := PCᵀ *ᵥ (D - fun i => (ξ i : ℂ))
  let b : Fin n → ℂ := fun j => Real.pi * ((1 : ℂ) - Complex.I * (d.μ j : ℂ))
  let c : Fin n → ℂ := fun j => 2 * Real.pi * Complex.I * w j
  have hbRe : ∀ j : Fin n, 0 < (b j).re := by
    intro j
    have h1 : (b j).re = Real.pi := by simp [b]
    rw [h1]
    exact Real.pi_pos
  have hfPu : ∀ u : Fin n → ℝ,
      f (d.P *ᵥ u) = Complex.exp (-∑ j : Fin n, b j * (u j : ℂ) ^ 2 + ∑ j : Fin n, c j * u j) := by
    intro u
    dsimp [f]
    congr 1
    let uc : Fin n → ℂ := fun j => (u j : ℂ)
    have hPCu : (fun i => ((d.P *ᵥ u) i : ℂ)) = PC *ᵥ uc := by
      ext i
      simp [Matrix.mulVec, dotProduct, PC, uc, Complex.ofReal_sum, Complex.ofReal_mul]
    rw [hPCu]
    have hQuad :
        Real.pi * Complex.I * ((PC *ᵥ uc) ⬝ᵥ (Z *ᵥ (PC *ᵥ uc))) =
          -∑ j : Fin n, b j * (u j : ℂ) ^ 2 := by
      have hQuad1 :
          (PC *ᵥ uc) ⬝ᵥ ((-Complex.I • Z) *ᵥ (PC *ᵥ uc)) =
            ∑ j : Fin n, ((1 : ℂ) - Complex.I * (d.μ j : ℂ)) * (u j : ℂ) ^ 2 := by
        calc
          (PC *ᵥ uc) ⬝ᵥ ((-Complex.I • Z) *ᵥ (PC *ᵥ uc))
              = (PC *ᵥ uc) ⬝ᵥ (((-Complex.I • Z) * PC) *ᵥ uc) := by rw [Matrix.mulVec_mulVec]
          _ = ((PC *ᵥ uc) ᵥ* ((-Complex.I • Z) * PC)) ⬝ᵥ uc := Matrix.dotProduct_mulVec _ _ _
          _ = (uc ᵥ* (PCᵀ * ((-Complex.I • Z) * PC))) ⬝ᵥ uc := by
                rw [← Matrix.vecMul_transpose, Matrix.vecMul_vecMul]
          _ = uc ⬝ᵥ ((PCᵀ * (-Complex.I • Z) * PC) *ᵥ uc) := by
                rw [← Matrix.dotProduct_mulVec, Matrix.mul_assoc]
          _ = uc ⬝ᵥ (Matrix.diagonal (fun j => (1 : ℂ) - Complex.I * (d.μ j : ℂ)) *ᵥ uc) := by
                rw [d.hdiag]
          _ = ∑ j : Fin n, ((1 : ℂ) - Complex.I * (d.μ j : ℂ)) * (u j : ℂ) ^ 2 := by
                simp only [dotProduct, Matrix.mulVec_diagonal, uc]
                refine Finset.sum_congr rfl fun j _ => by ring
      have hII : (Real.pi * Complex.I) * ((PC *ᵥ uc) ⬝ᵥ (Z *ᵥ (PC *ᵥ uc))) =
          -Real.pi * ((PC *ᵥ uc) ⬝ᵥ ((-Complex.I • Z) *ᵥ (PC *ᵥ uc))) := by
        rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
        ring
      rw [hII, hQuad1, Finset.mul_sum]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [b]
      ring
    have hLin :
        -2 * Real.pi * Complex.I * ((d.P *ᵥ u) ⬝ᵥ ξ) +
            Real.pi * Complex.I * (2 * ((PC *ᵥ uc) ⬝ᵥ D)) =
          ∑ j : Fin n, c j * u j := by
      have hDot1 : (((d.P *ᵥ u) ⬝ᵥ ξ : ℝ) : ℂ) = (PC *ᵥ uc) ⬝ᵥ fun i => (ξ i : ℂ) := by
        rw [← hPCu]
        simp [dotProduct, Complex.ofReal_sum, Complex.ofReal_mul]
      have hDotSub :
          ((PC *ᵥ uc) ⬝ᵥ D - (PC *ᵥ uc) ⬝ᵥ fun i => (ξ i : ℂ)) = uc ⬝ᵥ w := by
        rw [← dotProduct_sub]
        change (PC *ᵥ uc) ⬝ᵥ (D - fun i => (ξ i : ℂ)) = uc ⬝ᵥ (PCᵀ *ᵥ (D - fun i => (ξ i : ℂ)))
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      calc
        -2 * Real.pi * Complex.I * ((d.P *ᵥ u) ⬝ᵥ ξ) +
            Real.pi * Complex.I * (2 * ((PC *ᵥ uc) ⬝ᵥ D))
            = 2 * Real.pi * Complex.I * ((PC *ᵥ uc) ⬝ᵥ D - (PC *ᵥ uc) ⬝ᵥ fun i => (ξ i : ℂ)) := by
              rw [← hDot1]
              ring
        _ = 2 * Real.pi * Complex.I * (uc ⬝ᵥ w) := by rw [hDotSub]
        _ = ∑ j : Fin n, c j * u j := by
              rw [dotProduct, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              simp [c, uc]
              ring
    calc
      -2 * Real.pi * Complex.I * ((d.P *ᵥ u) ⬝ᵥ ξ) +
          Real.pi * Complex.I * ((PC *ᵥ uc) ⬝ᵥ (Z *ᵥ (PC *ᵥ uc)) + 2 * ((PC *ᵥ uc) ⬝ᵥ D))
          = Real.pi * Complex.I * ((PC *ᵥ uc) ⬝ᵥ (Z *ᵥ (PC *ᵥ uc))) +
              (-2 * Real.pi * Complex.I * ((d.P *ᵥ u) ⬝ᵥ ξ) +
                Real.pi * Complex.I * (2 * ((PC *ᵥ uc) ⬝ᵥ D))) := by ring
      _ = -∑ j : Fin n, b j * (u j : ℂ) ^ 2 + ∑ j : Fin n, c j * u j := by
          rw [hQuad, hLin]
  have hGauss := GaussianFourier.integral_cexp_neg_sum_mul_add hbRe c
  have hIntU :
      ∫ u : Fin n → ℝ, f (d.P *ᵥ u) =
        ∏ j : Fin n, (Real.pi / b j) ^ (1 / 2 : ℂ) * Complex.exp (c j ^ 2 / (4 * b j)) := by
    rw [← hGauss]
    refine integral_congr_ae (ae_of_all _ fun u => hfPu u)
  rw [hFourierEq, hIntTransform, hIntU, Finset.prod_mul_distrib, ← Complex.exp_sum]
  have hPref :
      ((|d.P.det| : ℝ) : ℂ) * ∏ j : Fin n, (Real.pi / b j) ^ (1 / 2 : ℂ) =
        (sqrtDetNegIZ n Z)⁻¹ := by
    have hProdInv :
        (∏ j : Fin n, (Real.pi / b j) ^ (1 / 2 : ℂ)) =
          (∏ j : Fin n, ((1 : ℂ) - Complex.I * (d.μ j : ℂ)) ^ (1 / 2 : ℂ))⁻¹ := by
      rw [← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      have hDiv : (Real.pi : ℂ) / b j = ((1 : ℂ) - Complex.I * (d.μ j : ℂ))⁻¹ := by
        have hPi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
        simp only [b]
        field_simp [hPi]
      have hArg : ((1 : ℂ) - Complex.I * (d.μ j : ℂ)).arg ≠ Real.pi := by
        have hre : 0 < ((1 : ℂ) - Complex.I * (d.μ j : ℂ)).re := by simp
        have habs : |((1 : ℂ) - Complex.I * (d.μ j : ℂ)).arg| < Real.pi / 2 :=
          Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
        linarith [(abs_lt.mp habs).2, Real.pi_pos]
      rw [hDiv, Complex.inv_cpow _ _ hArg]
    rw [hProdInv, sqrtDetNegIZ, dite_eq_left ⟨hSym, hZ⟩, inv_div]
    dsimp only [d]
    exact (div_eq_mul_inv _ _).symm
  have hExpArg :
      (∑ j : Fin n, c j ^ 2 / (4 * b j)) =
        Real.pi * Complex.I *
          (((fun i => (ξ i : ℂ)) - D) ⬝ᵥ ((-Z⁻¹) *ᵥ ((fun i => (ξ i : ℂ)) - D))) := by
    have hInv := neg_I_Z_inv_eq hSym hZ
    have hQuadInv :
        (D - fun i => (ξ i : ℂ)) ⬝ᵥ ((-Complex.I • Z)⁻¹ *ᵥ (D - fun i => (ξ i : ℂ))) =
          ∑ j : Fin n, w j ^ 2 * ((1 : ℂ) - Complex.I * (d.μ j : ℂ))⁻¹ := by
      rw [hInv.1]
      calc
        (D - fun i => (ξ i : ℂ)) ⬝ᵥ
            ((PC * Matrix.diagonal (fun j => ((1 : ℂ) - Complex.I * (d.μ j : ℂ))⁻¹) * PCᵀ) *ᵥ
              (D - fun i => (ξ i : ℂ)))
            = ((D - fun i => (ξ i : ℂ)) ᵥ* PC) ⬝ᵥ
                (Matrix.diagonal (fun j => ((1 : ℂ) - Complex.I * (d.μ j : ℂ))⁻¹) *ᵥ w) := by
              rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
                Matrix.dotProduct_mulVec]
        _ = w ⬝ᵥ (Matrix.diagonal (fun j => ((1 : ℂ) - Complex.I * (d.μ j : ℂ))⁻¹) *ᵥ w) := by
              rw [← Matrix.transpose_transpose PC, Matrix.vecMul_transpose]
        _ = ∑ j : Fin n, w j ^ 2 * ((1 : ℂ) - Complex.I * (d.μ j : ℂ))⁻¹ := by
              simp only [dotProduct, Matrix.mulVec_diagonal]
              refine Finset.sum_congr rfl fun j _ => by ring
    have hNegSub :
        ((fun i => (ξ i : ℂ)) - D) ⬝ᵥ ((-Z⁻¹) *ᵥ ((fun i => (ξ i : ℂ)) - D)) =
          (D - fun i => (ξ i : ℂ)) ⬝ᵥ ((-Z⁻¹) *ᵥ (D - fun i => (ξ i : ℂ))) := by
      have h1 : (fun i => (ξ i : ℂ)) - D = -(D - fun i => (ξ i : ℂ)) := by ring
      rw [h1, Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]
    have hTerm :
        ∑ j : Fin n, c j ^ 2 / (4 * b j) =
          -Real.pi * ∑ j : Fin n, w j ^ 2 * ((1 : ℂ) - Complex.I * (d.μ j : ℂ))⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hne : (1 : ℂ) - Complex.I * (d.μ j : ℂ) ≠ 0 := by
        intro h0
        have hre := congrArg Complex.re h0
        simp at hre
      have hPi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
      simp only [c, b]
      field_simp [hne, hPi]
      rw [Complex.I_sq]
      ring
    rw [hTerm, ← hQuadInv, hNegSub, hInv.2]
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.neg_mulVec, dotProduct_neg]
    ring
  rw [hExpArg, ← mul_assoc, hPref]

private lemma gaussian_matrix_entry_decay {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℂ) (D : Fin n → ℂ)
    (hZ : (opIm Z).PosDef) :
    ∃ C : ℝ, ∀ x : Fin n → ℝ,
      ‖Complex.exp (Real.pi * Complex.I *
        ((fun i => (x i : ℂ)) ⬝ᵥ (Z *ᵥ fun i => (x i : ℂ)) +
          2 * ((fun i => (x i : ℂ)) ⬝ᵥ D)))‖ ≤ C * ∏ i : Fin n, (1 + (x i) ^ 2)⁻¹ := by
  obtain ⟨c, hc, hbound⟩ := hermitian_pos_def_quad_lower_bound hZ
  let K : ℝ := max 1 (2 / (Real.pi * c))
  have hK : 0 ≤ K := le_trans zero_le_one (le_max_left _ _)
  let C_D : ℝ := Real.exp (∑ i : Fin n, (2 * Real.pi / c) * (D i).im ^ 2)
  refine ⟨C_D * K ^ n, fun x => ?_⟩
  let xc : Fin n → ℂ := fun i => (x i : ℂ)
  have hQuadLower : c * ∑ i : Fin n, (x i) ^ 2 ≤ (xc ⬝ᵥ (Z *ᵥ xc)).im := by
    have h1 := hbound xc
    have h2 : ∑ i : Fin n, ‖xc i‖ ^ 2 = ∑ i : Fin n, (x i) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => by simp [xc]
    have hstar : star xc = xc := by ext i; simp [xc]
    rw [h2, hstar] at h1
    simpa [xc] using h1.trans_eq (im_quad_form_eq_re_op_im Z x).symm
  have hDIm : (xc ⬝ᵥ D).im = ∑ i : Fin n, x i * (D i).im := by
    rw [dotProduct, Complex.im_sum]
    refine Finset.sum_congr rfl fun i _ => by simp [xc, Complex.mul_im]
  have hRe :
      (Real.pi * Complex.I * (xc ⬝ᵥ (Z *ᵥ xc) + 2 * (xc ⬝ᵥ D))).re =
        -Real.pi * (xc ⬝ᵥ (Z *ᵥ xc)).im - 2 * Real.pi * ∑ i : Fin n, x i * (D i).im := by
    rw [Complex.mul_re]
    have hre0 : (Real.pi * Complex.I : ℂ).re = 0 := by simp
    have him0 : (Real.pi * Complex.I : ℂ).im = Real.pi := by simp
    rw [hre0, him0, zero_mul, zero_sub, Complex.add_im, Complex.mul_im]
    simp only [Complex.re_ofNat, Complex.im_ofNat, zero_mul, add_zero, hDIm]
    ring
  have hYoung :
      -2 * Real.pi * ∑ i : Fin n, x i * (D i).im ≤
        ∑ i : Fin n, ((Real.pi * c / 2) * (x i) ^ 2 + (2 * Real.pi / c) * (D i).im ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hSq : 0 ≤ (Real.pi / (2 * c)) * (c * x i + 2 * (D i).im) ^ 2 := by positivity
    have hExpand :
        (Real.pi / (2 * c)) * (c * x i + 2 * (D i).im) ^ 2 =
          ((Real.pi * c / 2) * (x i) ^ 2 + (2 * Real.pi / c) * (D i).im ^ 2) -
            (-2 * Real.pi * (x i * (D i).im)) := by
      field_simp [hc.ne']
      ring
    linarith
  have hExpLe :
      (Real.pi * Complex.I * (xc ⬝ᵥ (Z *ᵥ xc) + 2 * (xc ⬝ᵥ D))).re ≤
        (∑ i : Fin n, (2 * Real.pi / c) * (D i).im ^ 2) +
          ∑ i : Fin n, -(Real.pi * c / 2) * (x i) ^ 2 := by
    rw [hRe]
    have hQ : -Real.pi * (xc ⬝ᵥ (Z *ᵥ xc)).im ≤ -Real.pi * c * ∑ i : Fin n, (x i) ^ 2 := by
      nlinarith [Real.pi_pos, hQuadLower]
    have hSplit :
        ∑ i : Fin n, ((Real.pi * c / 2) * (x i) ^ 2 + (2 * Real.pi / c) * (D i).im ^ 2) =
          (∑ i : Fin n, (Real.pi * c / 2) * (x i) ^ 2) +
            (∑ i : Fin n, (2 * Real.pi / c) * (D i).im ^ 2) := Finset.sum_add_distrib
    have hHalf :
        -Real.pi * c * ∑ i : Fin n, (x i) ^ 2 +
            ∑ i : Fin n, (Real.pi * c / 2) * (x i) ^ 2 =
          ∑ i : Fin n, -(Real.pi * c / 2) * (x i) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    linarith
  have hOneFactor : ∀ u : ℝ,
      Real.exp (-(Real.pi * c / 2) * u ^ 2) ≤ K * (1 + u ^ 2)⁻¹ := by
    intro u
    have ha : 0 < Real.pi * c / 2 := by positivity
    have h1 : 1 + (Real.pi * c / 2) * u ^ 2 ≤ Real.exp ((Real.pi * c / 2) * u ^ 2) :=
      (Real.add_one_le_exp _).trans' (by linarith)
    have h2 : Real.exp (-(Real.pi * c / 2) * u ^ 2) ≤ (1 + (Real.pi * c / 2) * u ^ 2)⁻¹ := by
      rw [neg_mul, Real.exp_neg]
      exact (inv_le_inv₀ (Real.exp_pos _) (by positivity)).mpr h1
    have h3 : 1 + u ^ 2 ≤ K * (1 + (Real.pi * c / 2) * u ^ 2) := by
      have hK1 : 1 ≤ K := le_max_left _ _
      have hK2 : 2 / (Real.pi * c) ≤ K := le_max_right _ _
      have hKmul : 1 ≤ K * (Real.pi * c / 2) := by
        calc
          1 = (2 / (Real.pi * c)) * (Real.pi * c / 2) := by field_simp [Real.pi_pos.ne', hc.ne']
          _ ≤ K * (Real.pi * c / 2) := mul_le_mul_of_nonneg_right hK2 ha.le
      nlinarith [sq_nonneg u]
    have h4 : (1 + (Real.pi * c / 2) * u ^ 2)⁻¹ ≤ K * (1 + u ^ 2)⁻¹ := by
      rw [le_mul_inv_iff₀ (by positivity)]
      calc
        (1 + (Real.pi * c / 2) * u ^ 2)⁻¹ * (1 + u ^ 2)
            ≤ (1 + (Real.pi * c / 2) * u ^ 2)⁻¹ * (K * (1 + (Real.pi * c / 2) * u ^ 2)) :=
              mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = K := by field_simp [(by positivity : 0 < 1 + (Real.pi * c / 2) * u ^ 2).ne']
    exact h2.trans h4
  rw [Complex.norm_exp]
  refine (Real.exp_le_exp.mpr hExpLe).trans ?_
  rw [Real.exp_add, Real.exp_sum (s := Finset.univ) (f := fun i => -(Real.pi * c / 2) * (x i) ^ 2)]
  calc
    C_D * ∏ i : Fin n, Real.exp (-(Real.pi * c / 2) * (x i) ^ 2)
        ≤ C_D * ∏ i : Fin n, K * (1 + (x i) ^ 2)⁻¹ := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          exact fin_prod_le_prod (fun _ => (Real.exp_pos _).le) fun i => hOneFactor (x i)
    _ = C_D * K ^ n * ∏ i : Fin n, (1 + (x i) ^ 2)⁻¹ := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          ring

/-- Shifted Gaussian `S`-inversion formula for `opMatrixTheta n Z D`:
`Θ(-Z⁻¹; Z⁻¹ D) = det(-i Z)^{1/2} exp(π i Dᵀ Z⁻¹ D) Θ(Z; D)`
for symmetric `Zᵀ = Z` with `(opIm Z).PosDef`. -/
theorem op_matrix_theta_s_inversion_shifted (n : ℕ) (Z : Matrix (Fin n) (Fin n) ℂ) (D : Fin n → ℂ)
    (hSym : Zᵀ = Z) (hZ : (opIm Z).PosDef) :
    opMatrixTheta n (-Z⁻¹) (Z⁻¹ *ᵥ D) =
      sqrtDetNegIZ n Z * Complex.exp (Real.pi * Complex.I * (D ⬝ᵥ (Z⁻¹ *ᵥ D))) *
        opMatrixTheta n Z D := by
  let f : (Fin n → ℝ) → ℂ := fun x =>
    Complex.exp (Real.pi * Complex.I *
      ((fun i => (x i : ℂ)) ⬝ᵥ (Z *ᵥ fun i => (x i : ℂ)) +
        2 * ((fun i => (x i : ℂ)) ⬝ᵥ D)))
  have hc : Continuous f := Complex.continuous_exp.comp (by fun_prop)
  have hbound := gaussian_matrix_entry_decay Z D hZ
  have hNeg := symm_pos_def_neg_inv hSym hZ
  have hF : Summable fun ξ : Fin n → ℤ => ‖finFourier n f (fun i => (ξ i : ℝ))‖ := by
    have hSumOp := summable_norm_op_matrix_theta n (-Z⁻¹) (Z⁻¹ *ᵥ D) hNeg.2
    let Cpref : ℝ := ‖(sqrtDetNegIZ n Z)⁻¹ *
      (Complex.exp (Real.pi * Complex.I * (D ⬝ᵥ (Z⁻¹ *ᵥ D))))⁻¹‖
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun ξ => ?_) (hSumOp.mul_left Cpref)
    have hco : (fun i : Fin n => ((ξ i : ℝ) : ℂ)) = fun i => (ξ i : ℂ) := by ext i; simp
    rw [fin_fourier_gaussian_matrix n Z D hSym hZ (fun i => (ξ i : ℝ)), hco]
    have hExpQuad :
        ((fun i => (ξ i : ℂ)) - D) ⬝ᵥ ((-Z⁻¹) *ᵥ ((fun i => (ξ i : ℂ)) - D)) =
          ((fun i => (ξ i : ℂ)) ⬝ᵥ ((-Z⁻¹) *ᵥ fun i => (ξ i : ℂ)) +
              2 * ((fun i => (ξ i : ℂ)) ⬝ᵥ (Z⁻¹ *ᵥ D))) -
            (D ⬝ᵥ (Z⁻¹ *ᵥ D)) := by
      have hSymInv : (-Z⁻¹)ᵀ = -Z⁻¹ := hNeg.1
      have hSwap :
          D ⬝ᵥ ((-Z⁻¹) *ᵥ fun i => (ξ i : ℂ)) =
            (fun i => (ξ i : ℂ)) ⬝ᵥ ((-Z⁻¹) *ᵥ D) := by
        rw [Matrix.dotProduct_mulVec]
        nth_rw 1 [← hSymInv]
        rw [Matrix.vecMul_transpose, dotProduct_comm]
      rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hSwap]
      simp only [Matrix.neg_mulVec, dotProduct_neg]
      ring
    rw [hExpQuad, mul_sub, Complex.exp_sub]
    have hTermEq :
        (sqrtDetNegIZ n Z)⁻¹ *
            (Complex.exp (Real.pi * Complex.I *
                ((fun i => (ξ i : ℂ)) ⬝ᵥ ((-Z⁻¹) *ᵥ fun i => (ξ i : ℂ)) +
                  2 * ((fun i => (ξ i : ℂ)) ⬝ᵥ (Z⁻¹ *ᵥ D)))) /
              Complex.exp (Real.pi * Complex.I * (D ⬝ᵥ (Z⁻¹ *ᵥ D)))) =
          ((sqrtDetNegIZ n Z)⁻¹ *
              (Complex.exp (Real.pi * Complex.I * (D ⬝ᵥ (Z⁻¹ *ᵥ D))))⁻¹) *
            opMatrixThetaTerm n (-Z⁻¹) (Z⁻¹ *ᵥ D) ξ := by
      unfold opMatrixThetaTerm
      rw [div_eq_mul_inv]
      ring
    rw [hTermEq, norm_mul]
  have hPoiss := op_poisson_summation_fin n f hc hbound hF 0
  have hLHS : (∑' v : Fin n → ℤ, f (0 + fun i => (v i : ℝ))) = opMatrixTheta n Z D := by
    unfold opMatrixTheta opMatrixThetaTerm
    refine tsum_congr fun v => by simp [f]
  have hRHS :
      (∑' ξ : Fin n → ℤ,
          finFourier n f (fun i => (ξ i : ℝ)) *
            Complex.exp (2 * Real.pi * Complex.I * ((0 : Fin n → ℝ) ⬝ᵥ fun i => (ξ i : ℝ)))) =
        (sqrtDetNegIZ n Z)⁻¹ * (Complex.exp (Real.pi * Complex.I * (D ⬝ᵥ (Z⁻¹ *ᵥ D))))⁻¹ *
          opMatrixTheta n (-Z⁻¹) (Z⁻¹ *ᵥ D) := by
    have hdot0 : ∀ ξ : Fin n → ℤ,
        Complex.exp (2 * Real.pi * Complex.I * ((0 : Fin n → ℝ) ⬝ᵥ fun i => (ξ i : ℝ))) = 1 := by
      intro ξ; simp
    simp_rw [hdot0, mul_one]
    unfold opMatrixTheta
    rw [← tsum_mul_left]
    refine tsum_congr fun ξ => ?_
    have hco : (fun i : Fin n => ((ξ i : ℝ) : ℂ)) = fun i => (ξ i : ℂ) := by ext i; simp
    rw [fin_fourier_gaussian_matrix n Z D hSym hZ (fun i => (ξ i : ℝ)), hco]
    have hSymInv : (-Z⁻¹)ᵀ = -Z⁻¹ := hNeg.1
    have hSwap :
        D ⬝ᵥ ((-Z⁻¹) *ᵥ fun i => (ξ i : ℂ)) =
          (fun i => (ξ i : ℂ)) ⬝ᵥ ((-Z⁻¹) *ᵥ D) := by
      rw [Matrix.dotProduct_mulVec]
      nth_rw 1 [← hSymInv]
      rw [Matrix.vecMul_transpose, dotProduct_comm]
    have hExpQuad :
        ((fun i => (ξ i : ℂ)) - D) ⬝ᵥ ((-Z⁻¹) *ᵥ ((fun i => (ξ i : ℂ)) - D)) =
          ((fun i => (ξ i : ℂ)) ⬝ᵥ ((-Z⁻¹) *ᵥ fun i => (ξ i : ℂ)) +
              2 * ((fun i => (ξ i : ℂ)) ⬝ᵥ (Z⁻¹ *ᵥ D))) -
            (D ⬝ᵥ (Z⁻¹ *ᵥ D)) := by
      rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hSwap]
      simp only [Matrix.neg_mulVec, dotProduct_neg]
      ring
    rw [hExpQuad, mul_sub, Complex.exp_sub, div_eq_mul_inv]
    unfold opMatrixThetaTerm
    ring
  rw [hLHS, hRHS] at hPoiss
  have hS0 : sqrtDetNegIZ n Z ≠ 0 := sqrt_det_neg_i_z_ne_zero n Z hSym hZ
  have hE0 : Complex.exp (Real.pi * Complex.I * (D ⬝ᵥ (Z⁻¹ *ᵥ D))) ≠ 0 := Complex.exp_ne_zero _
  calc
    opMatrixTheta n (-Z⁻¹) (Z⁻¹ *ᵥ D)
        = (sqrtDetNegIZ n Z * Complex.exp (Real.pi * Complex.I * (D ⬝ᵥ (Z⁻¹ *ᵥ D)))) *
            ((sqrtDetNegIZ n Z)⁻¹ * (Complex.exp (Real.pi * Complex.I * (D ⬝ᵥ (Z⁻¹ *ᵥ D))))⁻¹ *
              opMatrixTheta n (-Z⁻¹) (Z⁻¹ *ᵥ D)) := by
          field_simp [hS0, hE0]
    _ = sqrtDetNegIZ n Z * Complex.exp (Real.pi * Complex.I * (D ⬝ᵥ (Z⁻¹ *ᵥ D))) *
          opMatrixTheta n Z D := by rw [← hPoiss]

/-- Unshifted Gaussian `S`-inversion `Θ(-Z⁻¹; 0) = sqrtDetNegIZ n Z * Θ(Z; 0)`
for symmetric `Zᵀ = Z` with `(opIm Z).PosDef`. -/
theorem op_matrix_theta_s_inversion (n : ℕ) (Z : Matrix (Fin n) (Fin n) ℂ)
    (hSym : Zᵀ = Z) (hZ : (opIm Z).PosDef) :
    opMatrixTheta n (-Z⁻¹) 0 = sqrtDetNegIZ n Z * opMatrixTheta n Z 0 := by
  have h := op_matrix_theta_s_inversion_shifted n Z 0 hSym hZ
  simpa using h

/-- Branch-free squared `S`-inversion identity:
`Θ(-Z⁻¹; 0)^2 = det(-i Z) * Θ(Z; 0)^2`. -/
theorem op_matrix_theta_s_inversion_sq (n : ℕ) (Z : Matrix (Fin n) (Fin n) ℂ)
    (hSym : Zᵀ = Z) (hZ : (opIm Z).PosDef) :
    (opMatrixTheta n (-Z⁻¹) 0) ^ 2 = (-Complex.I • Z).det * (opMatrixTheta n Z 0) ^ 2 := by
  rw [op_matrix_theta_s_inversion n Z hSym hZ, mul_pow, sqrt_det_neg_i_z_sq n Z hSym hZ]

/-- Principal-branch `det(-i Z)^{1/2}` `S`-inversion for purely imaginary `Z = i Y` (`Y.PosDef`). -/
theorem op_matrix_theta_s_inversion_pure_imag (n : ℕ) (Y : Matrix (Fin n) (Fin n) ℝ)
    (hY : Y.PosDef) :
    let Z := Complex.I • Y.map Complex.ofReal
    opMatrixTheta n (-Z⁻¹) 0 = ((-Complex.I • Z).det) ^ (1 / 2 : ℂ) * opMatrixTheta n Z 0 := by
  intro Z
  have hYsym : Yᵀ = Y := by
    ext i j
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (congr_fun (congr_fun hY.isHermitian.eq j) i).symm
  have hSym : Zᵀ = Z := by
    ext i j
    have h := (congr_fun (congr_fun hYsym i) j).symm
    simp [Z, h]
  have hZ : (opIm Z).PosDef := by
    have hOp : opIm Z = Y.map Complex.ofReal := by
      rw [symm_opIm_eq_ofReal_im hSym]
      congr 1
      ext i j
      simp [Z]
    rw [hOp]
    exact real_symm_posDef_map_ofReal hYsym hY
  rw [op_matrix_theta_s_inversion n Z hSym hZ, sqrt_det_neg_i_z_of_pure_imag Y hY]

/-- Principal-branch `n = 1` scalar `S`-inversion formula `Θ(-Z⁻¹; 0) = (-i Z)^{1/2} Θ(Z; 0)`. -/
theorem op_matrix_theta_s_inversion_one (Z : Matrix (Fin 1) (Fin 1) ℂ)
    (hSym : Zᵀ = Z) (hZ : (opIm Z).PosDef) :
    opMatrixTheta 1 (-Z⁻¹) 0 = ((-Complex.I • Z).det) ^ (1 / 2 : ℂ) * opMatrixTheta 1 Z 0 := by
  rw [op_matrix_theta_s_inversion 1 Z hSym hZ, sqrt_det_neg_i_z_one Z hSym hZ]

/-- Narain–Siegel `S`-inversion for `opNarainTheta d Z 0` on symmetric `Zᵀ = Z`
with `(opIm Z).PosDef`. -/
theorem op_narain_theta_s_inversion (d : ℕ) (Z : Matrix (Fin (d * 2)) (Fin (d * 2)) ℂ)
    (hSym : Zᵀ = Z) (hZ : (opIm Z).PosDef) :
    opNarainTheta d (-Z⁻¹) 0 = sqrtDetNegIZ (d * 2) Z * opNarainTheta d Z 0 :=
  op_matrix_theta_s_inversion (d * 2) Z hSym hZ

/-- Shifted Narain–Siegel `S`-inversion for `opNarainTheta d Z D`. -/
theorem op_narain_theta_s_inversion_shifted (d : ℕ) (Z : Matrix (Fin (d * 2)) (Fin (d * 2)) ℂ)
    (D : Fin (d * 2) → ℂ) (hSym : Zᵀ = Z) (hZ : (opIm Z).PosDef) :
    opNarainTheta d (-Z⁻¹) (Z⁻¹ *ᵥ D) =
      sqrtDetNegIZ (d * 2) Z * Complex.exp (Real.pi * Complex.I * (D ⬝ᵥ (Z⁻¹ *ᵥ D))) *
        opNarainTheta d Z D :=
  op_matrix_theta_s_inversion_shifted (d * 2) Z D hSym hZ

end OperatorPoissonSummation

section TrapT16NonCommutativity

/-- Explicit diagonal witness `D₁ = diag(i, 2i)` in
`OperatorSiegelDomain (Matrix (Fin 2) (Fin 2) ℂ)`. -/
def trapT16Mat1 : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I, 0; 0, 2 * Complex.I]

/-- Explicit symmetric-real-off-diagonal witness `D₂ = !![2i, 1; 1, 2i]`
in `OperatorSiegelDomain (Matrix (Fin 2) (Fin 2) ℂ)` not commuting with `trapT16Mat1`. -/
def trapT16Mat2 : Matrix (Fin 2) (Fin 2) ℂ := !![2 * Complex.I, 1; 1, 2 * Complex.I]

theorem trap_t16_mat1_is_strict_pos_im : IsStrictPosIm trapT16Mat1 := by
  have hIm : opIm trapT16Mat1 = Matrix.diagonal ![1, 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      apply Complex.ext <;>
      simp [opIm, opKernel, trapT16Mat1, Matrix.diagonal, Complex.mul_re, Complex.mul_im]
      <;> norm_num
  refine matrix_pos_def_is_strict_pos_im trapT16Mat1 ?_
  rw [hIm]
  exact Matrix.PosDef.diagonal fun i => by fin_cases i <;> norm_num

theorem trap_t16_mat2_is_strict_pos_im : IsStrictPosIm trapT16Mat2 := by
  have hIm : opIm trapT16Mat2 = Matrix.diagonal ![2, 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      apply Complex.ext <;>
      simp [opIm, opKernel, trapT16Mat2, Matrix.diagonal, Complex.mul_re, Complex.mul_im]
      <;> norm_num
  refine matrix_pos_def_is_strict_pos_im trapT16Mat2 ?_
  rw [hIm]
  exact Matrix.PosDef.diagonal fun i => by fin_cases i <;> norm_num

noncomputable def trapT16Dom1 : OperatorSiegelDomain (Matrix (Fin 2) (Fin 2) ℂ) :=
  ⟨trapT16Mat1, trap_t16_mat1_is_strict_pos_im⟩

noncomputable def trapT16Dom2 : OperatorSiegelDomain (Matrix (Fin 2) (Fin 2) ℂ) :=
  ⟨trapT16Mat2, trap_t16_mat2_is_strict_pos_im⟩

theorem trap_t16_mats_noncommute : trapT16Mat1 * trapT16Mat2 ≠ trapT16Mat2 * trapT16Mat1 := by
  intro h
  have h01 := congr_fun (congr_fun h 0) 1
  simp only [trapT16Mat1, trapT16Mat2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one, mul_zero,
    zero_mul, add_zero, zero_add] at h01
  have him := congrArg Complex.im h01
  simp only [Complex.I_im, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
    add_zero] at him
  norm_num at him

/-- Trap T16 witness: the noncommutative differential `opPowFDeriv 2 trapT16Mat1⁻¹ trapT16Mat2`
differs from the commutative formula `-(4 : ℂ) • (trapT16Mat1⁻¹ ^ 5 * trapT16Mat2)`. -/
theorem trap_t16_pow_fderiv_noncomm :
    opPowFDeriv 2 trapT16Mat1⁻¹ trapT16Mat2 ≠
      -((2 * 2 : ℕ) : ℂ) • (trapT16Mat1⁻¹ ^ (2 * 2 + 1) * trapT16Mat2) := by
  have hInv : trapT16Mat1⁻¹ = !![-Complex.I, 0; 0, -(2 : ℂ)⁻¹ * Complex.I] := by
    have h2 : -(2 * Complex.I * (2⁻¹ * Complex.I)) = (1 : ℂ) := by
      ring_nf
      simp [Complex.I_sq]
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [trapT16Mat1, Matrix.mul_apply, Fin.sum_univ_two, h2]
  intro h
  have h01 := congr_fun (congr_fun h 0) 1
  rw [hInv] at h01
  unfold opPowFDeriv at h01
  have him := congrArg Complex.im h01
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, pow_one, Matrix.smul_apply, smul_eq_mul, Nat.cast_mul, Nat.cast_ofNat] at him
  simp only [pow_succ, Matrix.mul_apply, Fin.sum_univ_two, trapT16Mat2, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Complex.add_im, Complex.neg_im, Complex.mul_im, Complex.mul_re,
    Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat,
    Complex.inv_im, Complex.normSq_ofNat] at him
  norm_num at him

/-- Trap T16 directional order sensitivity: `opPowFDeriv 2 trapT16Mat1⁻¹` distinguishes
the noncommuting product orders `trapT16Mat1 * trapT16Mat2` and `trapT16Mat2 * trapT16Mat1`. -/
theorem trap_t16_directional_order_sensitive :
    opPowFDeriv 2 trapT16Mat1⁻¹ (trapT16Mat1 * trapT16Mat2) ≠
      opPowFDeriv 2 trapT16Mat1⁻¹ (trapT16Mat2 * trapT16Mat1) := by
  have hInv : trapT16Mat1⁻¹ = !![-Complex.I, 0; 0, -(2 : ℂ)⁻¹ * Complex.I] := by
    have h2 : -(2 * Complex.I * (2⁻¹ * Complex.I)) = (1 : ℂ) := by
      ring_nf
      simp [Complex.I_sq]
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [trapT16Mat1, Matrix.mul_apply, Fin.sum_univ_two, h2]
  intro h
  have h01 := congr_fun (congr_fun h 0) 1
  rw [hInv] at h01
  unfold opPowFDeriv at h01
  have hre := congrArg Complex.re h01
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, pow_one] at hre
  simp only [pow_succ, trapT16Mat1, trapT16Mat2] at hre
  norm_num at hre

end TrapT16NonCommutativity

end InfoGeometry.PureMath.OperatorEisensteinThetaPoisson
