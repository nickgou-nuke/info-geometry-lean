/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic
import InfoGeometry.Algebra.GrassmannianCartanTower
import InfoGeometry.Algebra.IdempotentProjector
import InfoGeometry.Algebra.ShearMonodromy
import InfoGeometry.Algebra.SteinbergMoebiusProjectiveLine
import InfoGeometry.Analysis.BanachProductLimit
import InfoGeometry.Analysis.OperatorRootLimits
import InfoGeometry.Arithmetic.PrimeParityLogit
import InfoGeometry.Canonical.LogitKZTransport
import InfoGeometry.Clifford.RealDiracMassExtensions
import InfoGeometry.OperatorAlgebra.OperatorMobiusAction
import InfoGeometry.OperatorAlgebra.OperatorRiccatiLogarithmicDerivative
import InfoGeometry.OperatorAlgebra.OperatorRiccatiRowChart
import InfoGeometry.Physics.HestenesKreinOperatorCalculus
import InfoGeometry.Twistor.PluckerGraphChartEquiv
import InfoGeometry.Twistor.PluckerInfinityChart

set_option autoImplicit false

/-!
# Operator Projective Lines, Möbius Conformal Geometry, Plücker Projections, and Riccati Flows

Formalizes the noncommutative projective-line and Riccati geometry over an arbitrary
associative unital ring `A` and complete real normed algebra `B`, connecting the
repository's Möbius, Riccati, Steinberg, Plücker, Peirce, Hestenes–Krein, and
logistic/KZ transport owners:

1. **Handed Operator Rays (`[kernel_verified]`, `[countermodel_found]`):**
   Right-handed `rightRay X Y = X * Ring.inverse Y` and left-handed
   `leftRay X Y = Ring.inverse Y * X`, right/left unit invariance, and an explicit
   `Mat2R` countermodel `handed_rays_distinct_mat2` showing `rightRay X Y ≠ leftRay X Y`.
2. **Operator Möbius Action & Cayley Transform (`[kernel_verified]`):**
   `opMobius M Z = (M 0 0 * Z + M 0 1) * Ring.inverse (M 1 0 * Z + M 1 1)`,
   compatibility with `operatorMobiusAction`, composition law `opMobius_mul`,
   and two-sided inverse laws for `cayleyTransform` / `invCayleyTransform`.
3. **Lie Exponential Flow & Noncommutative Bimodal Riccati (`[kernel_verified]`):**
   `lieFlow2 H t = NormedSpace.exp (t • H)` projects on its right-ray chart to the
   noncommutative bimodal Riccati equation
   `Ż = H 0 1 + H 0 0 * Z - Z * H 1 1 - Z * H 1 0 * Z`
   (`exp_flow_projects_to_bimodal_riccati`), specializing to logistic `p' = p - p^2`
   and hyperbolic `u' = 1 - u^2`.
4. **Smooth Graph-Projector Conjugation Unifying Plücker & Fierz (`[kernel_verified]`):**
   `graphProj Z = !![0, Z; 0, 1]`, Hermitian Fierz projector `hermGraphProj Z`,
   global smooth conjugation `conjugatedGraphProj H Z₀ t = U(t) P(0) U(-t)` remaining
   idempotent for all `t : ℝ` (`smooth_conjugated_graphProj_idem`), and
   `graphProj_plucker_link` tying `graphProj` to `PluckerGraphChartEquiv.normalizedGraphEquiv`
   and `PureNonCommutativeOperatorSpine.projChartPlus_idem`.
5. **Inner-Gauge Covariance of Zelikin/Hua Cross-Ratio (`[kernel_verified]`):**
   `opCrossRatio Z₁ Z₂ Z₃ Z₄ = (Z₁ - Z₃) * (Z₂ - Z₃)⁻¹ * (Z₂ - Z₄) * (Z₁ - Z₄)⁻¹`,
   gauge covariance `opCrossRatio_mobius_gauge_covariant` with
   `W(Z₁) = M 0 0 - (M · Z₁) * M 1 0`, and `trace_opCrossRatio_mobius_invariant`.
6. **One-Sided Invertibility Asymmetry (`[kernel_verified]`, `[countermodel_found]`):**
   Shift endomorphisms on `ℕ → ℝ` satisfy `backwardShift * unilateralShift = 1`
   while `unilateralShift * backwardShift ≠ 1` and `unilateralShift` has no right inverse.
-/

noncomputable section

namespace InfoGeometry.Projective.OperatorProjectiveLineRiccati

open Matrix
open InfoGeometry.OperatorAlgebra
open InfoGeometry.OperatorAlgebra.OperatorRiccatiRowChart
open InfoGeometry.OperatorAlgebra.OperatorRiccatiLogarithmicDerivative
open InfoGeometry.Clifford.RealDiracMassExtensions
open InfoGeometry.Physics.HestenesKreinOperatorCalculus
open InfoGeometry.Arithmetic.PrimeParityLogit
open InfoGeometry.Canonical.LogitKZTransport
open InfoGeometry.Twistor.PluckerInfinityChart
open InfoGeometry.Twistor.PluckerGraphChartEquiv
open InfoGeometry.Projective.KleinQuadricPlucker
open InfoGeometry.Projective.KleinQuadricPlucker.Plucker6

private lemma isUnit_ringInverse {A : Type*} [Ring A] {x : A} (hx : IsUnit x) :
    IsUnit (Ring.inverse x) := by
  obtain ⟨u, rfl⟩ := hx
  rw [Ring.inverse_unit]
  exact Units.isUnit u⁻¹

/-! ### 1. Handed Operator Rays `X Y⁻¹` vs. `Y⁻¹ X` -/

section HandedRays

variable {A : Type*} [Ring A]

/-- Right-handed affine operator ray `X * Y⁻¹` (`[kernel_verified]`). -/
def rightRay (X Y : A) : A :=
  X * Ring.inverse Y

/-- Left-handed affine operator ray `Y⁻¹ * X` (`[kernel_verified]`). -/
def leftRay (X Y : A) : A :=
  Ring.inverse Y * X

/-- Right-handed rays are invariant under right multiplication by units
(`rightRay (X * U) (Y * U) = rightRay X Y`) (`[kernel_verified]`). -/
theorem rightRay_mul_right_unit (X Y U : A) (hY : IsUnit Y) (hU : IsUnit U) :
    rightRay (X * U) (Y * U) = rightRay X Y := by
  dsimp [rightRay]
  rw [Ring.inverse_mul (Or.inl hY)]
  calc
    X * U * (Ring.inverse U * Ring.inverse Y)
        = X * (U * Ring.inverse U) * Ring.inverse Y := by noncomm_ring
    _ = X * 1 * Ring.inverse Y := by rw [Ring.mul_inverse_cancel _ hU]
    _ = X * Ring.inverse Y := by rw [mul_one]

/-- Left-handed rays are invariant under left multiplication by units
(`leftRay (U * X) (U * Y) = leftRay X Y`) (`[kernel_verified]`). -/
theorem leftRay_mul_left_unit (X Y U : A) (hY : IsUnit Y) (hU : IsUnit U) :
    leftRay (U * X) (U * Y) = leftRay X Y := by
  dsimp [leftRay]
  rw [Ring.inverse_mul (Or.inr hY)]
  calc
    Ring.inverse Y * Ring.inverse U * (U * X)
        = Ring.inverse Y * (Ring.inverse U * U) * X := by noncomm_ring
    _ = Ring.inverse Y * 1 * X := by rw [Ring.inverse_mul_cancel _ hU]
    _ = Ring.inverse Y * X := by rw [mul_one]

/-- Explicit `Mat2R` countermodel separating right-handed and left-handed operator rays
(`[countermodel_found]`). -/
theorem handed_rays_distinct_mat2 :
    ∃ X Y : Mat2R, IsUnit Y ∧ rightRay X Y ≠ leftRay X Y := by
  let X : Mat2R := sigmaZ
  let Y : Mat2R := !![1, 1; 0, 1]
  let Yinv : Mat2R := !![1, -1; 0, 1]
  have hYY : Y * Yinv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Y, Yinv, Matrix.mul_apply, Fin.sum_univ_two]
  have hYinvY : Yinv * Y = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Y, Yinv, Matrix.mul_apply, Fin.sum_univ_two]
  have hYu : IsUnit Y := ⟨⟨Y, Yinv, hYY, hYinvY⟩, rfl⟩
  refine ⟨X, Y, hYu, ?_⟩
  have hinv : Ring.inverse Y = Yinv := by
    let u : Mat2Rˣ := ⟨Y, Yinv, hYY, hYinvY⟩
    change Ring.inverse (u : Mat2R) = Yinv
    rw [Ring.inverse_unit]
    rfl
  intro heq
  have h01 := congrArg (fun M : Mat2R => M 0 1) heq
  simp only [rightRay, leftRay, hinv] at h01
  norm_num [X, Yinv, sigmaZ, Matrix.mul_apply, Fin.sum_univ_two] at h01

end HandedRays

/-! ### 2. Operator Möbius Action & Cayley Transform -/

section OperatorMobiusAndCayley

variable {A : Type*} [Ring A]

/-- Right-ray operator Möbius fractional-linear transformation
`M · Z = (M 0 0 * Z + M 0 1) * (M 1 0 * Z + M 1 1)⁻¹` (`[kernel_verified]`). -/
def opMobius (M : Matrix (Fin 2) (Fin 2) A) (Z : A) : A :=
  (M 0 0 * Z + M 0 1) * Ring.inverse (M 1 0 * Z + M 1 1)

/-- Compatibility between homogeneous `OperatorMobiusAction.operatorMobiusAction`
and affine `opMobius` (`[kernel_verified]`). -/
theorem opMobius_eq_rightRay_of_action
    (M : Matrix (Fin 2) (Fin 2) A) (Z X' Y' : A)
    (hact : operatorMobiusAction M ![Z, 1] = ![X', Y']) :
    rightRay X' Y' = opMobius M Z := by
  have h0 : X' = M 0 0 * Z + M 0 1 := by
    have := congrArg (fun v : OperatorPair A => v 0) hact
    simpa [operatorMobiusAction_apply, Fin.sum_univ_two] using this.symm
  have h1 : Y' = M 1 0 * Z + M 1 1 := by
    have := congrArg (fun v : OperatorPair A => v 1) hact
    simpa [operatorMobiusAction_apply, Fin.sum_univ_two] using this.symm
  simp only [rightRay, opMobius, h0, h1]

/-- Multiplicative composition law for `opMobius` under explicit invertibility of the
two denominators (`[kernel_verified]`). -/
theorem opMobius_mul (M₁ M₂ : Matrix (Fin 2) (Fin 2) A) (Z : A)
    (h₂ : IsUnit (M₂ 1 0 * Z + M₂ 1 1))
    (h₁ : IsUnit (M₁ 1 0 * opMobius M₂ Z + M₁ 1 1)) :
    opMobius M₁ (opMobius M₂ Z) = opMobius (M₁ * M₂) Z := by
  let X₂ : A := M₂ 0 0 * Z + M₂ 0 1
  let Y₂ : A := M₂ 1 0 * Z + M₂ 1 1
  let X₁₂ : A := M₁ 0 0 * X₂ + M₁ 0 1 * Y₂
  let Y₁₂ : A := M₁ 1 0 * X₂ + M₁ 1 1 * Y₂
  have hM₂ : opMobius M₂ Z = X₂ * Ring.inverse Y₂ := rfl
  have hY₂_cancel : Y₂ * Ring.inverse Y₂ = 1 := Ring.mul_inverse_cancel _ h₂
  have hnum1 : M₁ 0 0 * opMobius M₂ Z + M₁ 0 1 = X₁₂ * Ring.inverse Y₂ := by
    rw [hM₂]
    dsimp [X₁₂]
    calc
      M₁ 0 0 * (X₂ * Ring.inverse Y₂) + M₁ 0 1
          = M₁ 0 0 * X₂ * Ring.inverse Y₂ + M₁ 0 1 * (Y₂ * Ring.inverse Y₂) := by
              rw [hY₂_cancel, mul_one, mul_assoc]
      _ = (M₁ 0 0 * X₂ + M₁ 0 1 * Y₂) * Ring.inverse Y₂ := by noncomm_ring
  have hden1 : M₁ 1 0 * opMobius M₂ Z + M₁ 1 1 = Y₁₂ * Ring.inverse Y₂ := by
    rw [hM₂]
    dsimp [Y₁₂]
    calc
      M₁ 1 0 * (X₂ * Ring.inverse Y₂) + M₁ 1 1
          = M₁ 1 0 * X₂ * Ring.inverse Y₂ + M₁ 1 1 * (Y₂ * Ring.inverse Y₂) := by
              rw [hY₂_cancel, mul_one, mul_assoc]
      _ = (M₁ 1 0 * X₂ + M₁ 1 1 * Y₂) * Ring.inverse Y₂ := by noncomm_ring
  have hnum_prod : (M₁ * M₂) 0 0 * Z + (M₁ * M₂) 0 1 = X₁₂ := by
    dsimp [X₁₂, X₂, Y₂]
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    noncomm_ring
  have hden_prod : (M₁ * M₂) 1 0 * Z + (M₁ * M₂) 1 1 = Y₁₂ := by
    dsimp [Y₁₂, X₂, Y₂]
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    noncomm_ring
  have hU_inv : IsUnit (Ring.inverse Y₂) := isUnit_ringInverse h₂
  have hY₁₂ : IsUnit Y₁₂ := by
    have hmul_eq : Y₁₂ = (Y₁₂ * Ring.inverse Y₂) * Y₂ := by
      calc
        Y₁₂ = Y₁₂ * 1 := (mul_one Y₁₂).symm
        _ = Y₁₂ * (Ring.inverse Y₂ * Y₂) := by rw [Ring.inverse_mul_cancel _ h₂]
        _ = (Y₁₂ * Ring.inverse Y₂) * Y₂ := (mul_assoc _ _ _).symm
    rw [hmul_eq]
    have h₁' : IsUnit (Y₁₂ * Ring.inverse Y₂) := by rwa [← hden1]
    exact h₁'.mul h₂
  change rightRay (M₁ 0 0 * opMobius M₂ Z + M₁ 0 1) (M₁ 1 0 * opMobius M₂ Z + M₁ 1 1) =
    opMobius (M₁ * M₂) Z
  rw [hnum1, hden1, rightRay_mul_right_unit X₁₂ Y₁₂ (Ring.inverse Y₂) hY₁₂ hU_inv]
  simp only [opMobius, rightRay, hnum_prod, hden_prod]

/-- Noncommutative Cayley transform `(Δ - 1) * (Δ + 1)⁻¹` (`[kernel_verified]`). -/
def cayleyTransform (Δ : A) : A :=
  (Δ - 1) * Ring.inverse (Δ + 1)

/-- Inverse Cayley transform `(1 + W) * (1 - W)⁻¹` (`[kernel_verified]`). -/
def invCayleyTransform (W : A) : A :=
  (1 + W) * Ring.inverse (1 - W)

/-- `cayleyTransform` as the operator Möbius matrix `!![1, -1; 1, 1]` (`[kernel_verified]`). -/
theorem cayleyTransform_eq_opMobius (Δ : A) :
    cayleyTransform Δ = opMobius !![(1 : A), -1; 1, 1] Δ := by
  simp [cayleyTransform, opMobius, sub_eq_add_neg]

/-- `invCayleyTransform` as the operator Möbius matrix `!![1, 1; -1, 1]` (`[kernel_verified]`). -/
theorem invCayleyTransform_eq_opMobius (W : A) :
    invCayleyTransform W = opMobius !![(1 : A), 1; -1, 1] W := by
  simp [invCayleyTransform, opMobius, sub_eq_add_neg, add_comm]

private lemma two_mul_comm (x : A) : (2 : A) * x = x * (2 : A) := by
  rw [show (2 : A) = 1 + 1 by norm_num, add_mul, mul_add, one_mul, mul_one]

/-- Left/right Cayley inversion `cayleyTransform (invCayleyTransform W) = W`
(`[kernel_verified]`). -/
theorem cayley_invCayley (W : A) (h1W : IsUnit (1 - W)) (h2 : IsUnit (2 : A)) :
    cayleyTransform (invCayleyTransform W) = W := by
  let R : A := Ring.inverse (1 - W)
  have hR : (1 - W) * R = 1 := Ring.mul_inverse_cancel _ h1W
  have hRU : IsUnit R := isUnit_ringInverse h1W
  have h2RU : IsUnit ((2 : A) * R) := h2.mul hRU
  have hadd : invCayleyTransform W + 1 = (2 : A) * R := by
    dsimp [invCayleyTransform]
    change (1 + W) * R + 1 = (2 : A) * R
    calc
      (1 + W) * R + 1 = (1 + W) * R + (1 - W) * R := by rw [hR]
      _ = ((1 + W) + (1 - W)) * R := by noncomm_ring
      _ = (2 : A) * R := by
          have hsum : (1 + W) + (1 - W) = (2 : A) := by
            calc
              (1 + W) + (1 - W) = 1 + 1 := by abel
              _ = (2 : A) := by norm_num
          rw [hsum]
  have hsub : invCayleyTransform W - 1 = W * ((2 : A) * R) := by
    dsimp [invCayleyTransform]
    change (1 + W) * R - 1 = W * ((2 : A) * R)
    calc
      (1 + W) * R - 1 = (1 + W) * R - (1 - W) * R := by rw [hR]
      _ = ((1 + W) - (1 - W)) * R := by noncomm_ring
      _ = ((2 : A) * W) * R := by
          have hdiff : (1 + W) - (1 - W) = (2 : A) * W := by
            calc
              (1 + W) - (1 - W) = W + W := by abel
              _ = (2 : A) * W := by rw [two_mul]
          rw [hdiff]
      _ = W * ((2 : A) * R) := by rw [two_mul_comm, mul_assoc]
  calc
    cayleyTransform (invCayleyTransform W)
        = rightRay (W * ((2 : A) * R)) (1 * ((2 : A) * R)) := by
            simp only [cayleyTransform, rightRay, hsub, hadd, one_mul]
    _ = rightRay W 1 := rightRay_mul_right_unit W 1 ((2 : A) * R) isUnit_one h2RU
    _ = W := by simp [rightRay]

/-- Inverse Cayley relation `invCayleyTransform (cayleyTransform Δ) = Δ`
(`[kernel_verified]`). -/
theorem invCayley_cayley (Δ : A) (hΔ : IsUnit (Δ + 1)) (h2 : IsUnit (2 : A)) :
    invCayleyTransform (cayleyTransform Δ) = Δ := by
  let R : A := Ring.inverse (Δ + 1)
  have hR : (Δ + 1) * R = 1 := Ring.mul_inverse_cancel _ hΔ
  have hRU : IsUnit R := isUnit_ringInverse hΔ
  have h2RU : IsUnit ((2 : A) * R) := h2.mul hRU
  have hsub : 1 - cayleyTransform Δ = (2 : A) * R := by
    dsimp [cayleyTransform]
    change 1 - (Δ - 1) * R = (2 : A) * R
    calc
      1 - (Δ - 1) * R = (Δ + 1) * R - (Δ - 1) * R := by rw [hR]
      _ = ((Δ + 1) - (Δ - 1)) * R := by noncomm_ring
      _ = (2 : A) * R := by
          have hdiff : (Δ + 1) - (Δ - 1) = (2 : A) := by
            calc
              (Δ + 1) - (Δ - 1) = 1 + 1 := by abel
              _ = (2 : A) := by norm_num
          rw [hdiff]
  have hadd : 1 + cayleyTransform Δ = Δ * ((2 : A) * R) := by
    dsimp [cayleyTransform]
    change 1 + (Δ - 1) * R = Δ * ((2 : A) * R)
    calc
      1 + (Δ - 1) * R = (Δ + 1) * R + (Δ - 1) * R := by rw [hR]
      _ = ((Δ + 1) + (Δ - 1)) * R := by noncomm_ring
      _ = ((2 : A) * Δ) * R := by
          have hsum : (Δ + 1) + (Δ - 1) = (2 : A) * Δ := by
            calc
              (Δ + 1) + (Δ - 1) = Δ + Δ := by abel
              _ = (2 : A) * Δ := by rw [two_mul]
          rw [hsum]
      _ = Δ * ((2 : A) * R) := by rw [two_mul_comm, mul_assoc]
  calc
    invCayleyTransform (cayleyTransform Δ)
        = rightRay (Δ * ((2 : A) * R)) (1 * ((2 : A) * R)) := by
            simp only [invCayleyTransform, rightRay, hadd, hsub, one_mul]
    _ = rightRay Δ 1 := rightRay_mul_right_unit Δ 1 ((2 : A) * R) isUnit_one h2RU
    _ = Δ := by simp [rightRay]

end OperatorMobiusAndCayley

/-! ### 3. Linear Lie Exponential Flow Projecting to Noncommutative Bimodal Riccati -/

section LieFlowRiccati

open scoped Matrix.Norms.Operator

section GeneralBanach

set_option backward.isDefEq.respectTransparency false

variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]

local instance : NormedAlgebra ℚ B :=
  NormedAlgebra.restrictScalars ℚ ℝ B

local instance : NormedAlgebra ℚ (Matrix (Fin 2) (Fin 2) B) :=
  NormedAlgebra.restrictScalars ℚ ℝ (Matrix (Fin 2) (Fin 2) B)

/-- Linear Lie exponential flow `U(t) = exp(t • H)` in `M₂(B)` (`[kernel_verified]`). -/
def lieFlow2 (H : Matrix (Fin 2) (Fin 2) B) (t : ℝ) : Matrix (Fin 2) (Fin 2) B :=
  NormedSpace.exp (t • H)

/-- Group law `lieFlow2 H (s + t) = lieFlow2 H s * lieFlow2 H t` (`[kernel_verified]`). -/
theorem lieFlow2_add (H : Matrix (Fin 2) (Fin 2) B) (s t : ℝ) :
    lieFlow2 H (s + t) = lieFlow2 H s * lieFlow2 H t := by
  dsimp [lieFlow2]
  have hcomm : Commute (s • H) (t • H) := ((Commute.refl H).smul_left s).smul_right t
  rw [add_smul, NormedSpace.exp_add_of_commute hcomm]

omit [CompleteSpace B] in
@[simp]
theorem lieFlow2_zero (H : Matrix (Fin 2) (Fin 2) B) :
    lieFlow2 H 0 = 1 := by
  simp [lieFlow2]

theorem lieFlow2_mul_neg (H : Matrix (Fin 2) (Fin 2) B) (t : ℝ) :
    lieFlow2 H t * lieFlow2 H (-t) = 1 := by
  rw [← lieFlow2_add, add_neg_cancel, lieFlow2_zero]

theorem lieFlow2_neg_mul (H : Matrix (Fin 2) (Fin 2) B) (t : ℝ) :
    lieFlow2 H (-t) * lieFlow2 H t = 1 := by
  rw [← lieFlow2_add, neg_add_cancel, lieFlow2_zero]

/-- Derivative of `lieFlow2 H`: `d/dt exp(t • H) = H * exp(t • H)` (`[kernel_verified]`). -/
theorem hasDerivAt_lieFlow2 (H : Matrix (Fin 2) (Fin 2) B) (t : ℝ) :
    HasDerivAt (lieFlow2 H) (H * lieFlow2 H t) t := by
  exact (hasStrictDerivAt_exp_smul_const' H t).hasDerivAt

private theorem hasDerivAt_lieFlow2_entry
    (H : Matrix (Fin 2) (Fin 2) B) (t : ℝ) (i j : Fin 2) :
    HasDerivAt (fun s => lieFlow2 H s i j) ((H * lieFlow2 H t) i j) t :=
  (hasDerivAt_pi.mp ((hasDerivAt_pi.mp (hasDerivAt_lieFlow2 H t)) i)) j

/-- Projection of the linear Lie flow `U(t) = exp(t • H)` acting on `![Z₀, 1]`
satisfies the noncommutative bimodal Riccati differential equation
`Ż = H 0 1 + H 0 0 * Z - Z * H 1 1 - Z * H 1 0 * Z` at every time `t` where
the denominator coordinate `Y(t)` is a unit (`[kernel_verified]`). -/
theorem exp_flow_projects_to_bimodal_riccati
    (H : Matrix (Fin 2) (Fin 2) B) (Z₀ : B) (t : ℝ)
    (hYu : IsUnit ((lieFlow2 H t *ᵥ ![Z₀, 1]) 1)) :
    let X : ℝ → B := fun s => (lieFlow2 H s *ᵥ ![Z₀, 1]) 0
    let Y : ℝ → B := fun s => (lieFlow2 H s *ᵥ ![Z₀, 1]) 1
    let Z : ℝ → B := fun s => X s * Ring.inverse (Y s)
    HasDerivAt Z (H 0 1 + H 0 0 * Z t - Z t * H 1 1 - Z t * H 1 0 * Z t) t := by
  intro X Y Z
  have hX_eq : ∀ s, X s = lieFlow2 H s 0 0 * Z₀ + lieFlow2 H s 0 1 := by
    intro s
    simp [X, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hY_eq : ∀ s, Y s = lieFlow2 H s 1 0 * Z₀ + lieFlow2 H s 1 1 := by
    intro s
    simp [Y, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hX_deriv_raw :
      HasDerivAt X ((H * lieFlow2 H t) 0 0 * Z₀ + (H * lieFlow2 H t) 0 1) t := by
    have h00 := (hasDerivAt_lieFlow2_entry H t 0 0).mul_const Z₀
    have h01 := hasDerivAt_lieFlow2_entry H t 0 1
    exact (h00.add h01).congr_of_eventuallyEq (Filter.Eventually.of_forall hX_eq)
  have hY_deriv_raw :
      HasDerivAt Y ((H * lieFlow2 H t) 1 0 * Z₀ + (H * lieFlow2 H t) 1 1) t := by
    have h10 := (hasDerivAt_lieFlow2_entry H t 1 0).mul_const Z₀
    have h11 := hasDerivAt_lieFlow2_entry H t 1 1
    exact (h10.add h11).congr_of_eventuallyEq (Filter.Eventually.of_forall hY_eq)
  have hX_deriv : HasDerivAt X (H 0 0 * X t + H 0 1 * Y t) t := by
    refine hX_deriv_raw.congr_deriv ?_
    rw [hX_eq t, hY_eq t]
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    noncomm_ring
  have hY_deriv : HasDerivAt Y (H 1 0 * X t + H 1 1 * Y t) t := by
    refine hY_deriv_raw.congr_deriv ?_
    rw [hX_eq t, hY_eq t]
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    noncomm_ring
  have hInv_deriv := hasDerivAt_ringInverse_curve hY_deriv hYu
  have hZ_deriv : HasDerivAt Z
      ((H 0 0 * X t + H 0 1 * Y t) * Ring.inverse (Y t) +
        X t * -(Ring.inverse (Y t) * (H 1 0 * X t + H 1 1 * Y t) * Ring.inverse (Y t))) t :=
    hX_deriv.mul hInv_deriv
  refine hZ_deriv.congr_deriv ?_
  have hY_cancel : Y t * Ring.inverse (Y t) = 1 := Ring.mul_inverse_cancel _ hYu
  have hZ_def : Z t = X t * Ring.inverse (Y t) := rfl
  calc
    (H 0 0 * X t + H 0 1 * Y t) * Ring.inverse (Y t) +
        X t * -(Ring.inverse (Y t) * (H 1 0 * X t + H 1 1 * Y t) * Ring.inverse (Y t))
        = H 0 0 * (X t * Ring.inverse (Y t)) + H 0 1 * (Y t * Ring.inverse (Y t)) -
            (X t * Ring.inverse (Y t)) * H 1 0 * (X t * Ring.inverse (Y t)) -
            (X t * Ring.inverse (Y t)) * H 1 1 * (Y t * Ring.inverse (Y t)) := by
              noncomm_ring
    _ = H 0 0 * Z t + H 0 1 * 1 - Z t * H 1 0 * Z t - Z t * H 1 1 * 1 := by
          rw [← hZ_def, hY_cancel]
    _ = H 0 1 + H 0 0 * Z t - Z t * H 1 1 - Z t * H 1 0 * Z t := by
          noncomm_ring

end GeneralBanach

section RealSpecializations

/-- Logistic Riccati specialization (`H = !![1, 0; 1, 0]`): whenever `Y(t)` is nonzero,
the projected chart satisfies `Ż = Z - Z^2`. Furthermore, at `Z₀ = 1 / 2`, `Y(t) > 0`
for all `t : ℝ` and `Z(t) = logistic t`, matching `LogitKZTransport.hasDerivAt_logistic`
(`[kernel_verified]`). -/
theorem riccati_logistic_specialization (Z₀ : ℝ) (t : ℝ)
    (hYu : IsUnit ((lieFlow2 !![(1 : ℝ), 0; 1, 0] t *ᵥ ![Z₀, 1]) 1)) :
    let H : Mat2R := !![1, 0; 1, 0]
    let Z : ℝ → ℝ := fun s =>
      (lieFlow2 H s *ᵥ ![Z₀, 1]) 0 * Ring.inverse ((lieFlow2 H s *ᵥ ![Z₀, 1]) 1)
    HasDerivAt Z (Z t - Z t ^ 2) t := by
  intro H Z
  have h := exp_flow_projects_to_bimodal_riccati H Z₀ t hYu
  refine h.congr_deriv ?_
  dsimp [H]
  ring

private lemma logisticGen_sq :
    (!![(1 : ℝ), 0; 1, 0]) ^ 2 = !![(1 : ℝ), 0; 1, 0] := by
  rw [sq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two]

private lemma logisticGen_pow_succ (n : ℕ) :
    (!![(1 : ℝ), 0; 1, 0]) ^ (n + 1) = !![(1 : ℝ), 0; 1, 0] := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, ← sq, logisticGen_sq]

/-- Explicit closed form for `lieFlow2 !![1, 0; 1, 0] t` (`[kernel_verified]`). -/
theorem lieFlow2_logisticGen (t : ℝ) :
    lieFlow2 !![(1 : ℝ), 0; 1, 0] t =
      !![Real.exp t, 0; Real.exp t - 1, 1] := by
  let H : Mat2R := !![(1 : ℝ), 0; 1, 0]
  have hsum :
      HasSum (fun n : ℕ => ((Nat.factorial n : ℝ)⁻¹ • (t • H) ^ n))
        ((1 : Mat2R) + (Real.exp t - 1) • H) := by
    have hexp : HasSum (fun n : ℕ => (Nat.factorial n : ℝ)⁻¹ * t ^ n) (Real.exp t) := by
      have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (𝔸 := ℝ) t
      rw [← Real.exp_eq_exp_ℝ] at h
      simpa [smul_eq_mul] using h
    have hexp_tail :
        HasSum (fun n : ℕ => (Nat.factorial (n + 1) : ℝ)⁻¹ * t ^ (n + 1)) (Real.exp t - 1) := by
      have h := (hasSum_nat_add_iff' 1).mpr hexp
      simpa using h
    have hH_tail :
        HasSum (fun n : ℕ => ((Nat.factorial (n + 1) : ℝ)⁻¹ * t ^ (n + 1)) • H)
          ((Real.exp t - 1) • H) :=
      hexp_tail.smul_const H
    have hshift :
        HasSum (fun n : ℕ => ((Nat.factorial n : ℝ)⁻¹ • (t • H) ^ n))
          ((1 : Mat2R) + (Real.exp t - 1) • H) := by
      rw [← hasSum_nat_add_iff' 1]
      simp only [Finset.sum_range_one, Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero,
        one_smul, add_sub_cancel_left]
      refine hH_tail.congr_fun fun n => ?_
      rw [smul_pow, logisticGen_pow_succ n, smul_smul]
    exact hshift
  have hexp_eq : NormedSpace.exp (t • H) = (1 : Mat2R) + (Real.exp t - 1) • H := by
    rw [NormedSpace.exp_eq_tsum ℝ]
    exact hsum.tsum_eq
  change NormedSpace.exp (t • H) = _
  rw [hexp_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [H]

/-- Starting at `Z₀ = 1 / 2`, the projected Lie flow `lieFlow2 !![1, 0; 1, 0] t`
reproduces `PrimeParityLogit.logistic t` globally for all `t : ℝ` and agrees with
`LogitKZTransport.hasDerivAt_logistic` (`[kernel_verified]`). -/
theorem riccati_logistic_global (t : ℝ) :
    let H : Mat2R := !![1, 0; 1, 0]
    let Z : ℝ → ℝ := fun s =>
      (lieFlow2 H s *ᵥ ![1 / 2, 1]) 0 * Ring.inverse ((lieFlow2 H s *ᵥ ![1 / 2, 1]) 1)
    Z t = logistic t ∧ HasDerivAt Z (Z t * (1 - Z t)) t := by
  intro H Z
  have hY : ∀ s, (lieFlow2 H s *ᵥ ![1 / 2, 1]) 1 = (Real.exp s + 1) / 2 := by
    intro s
    rw [lieFlow2_logisticGen]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  have hX : ∀ s, (lieFlow2 H s *ᵥ ![1 / 2, 1]) 0 = Real.exp s / 2 := by
    intro s
    rw [lieFlow2_logisticGen]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  have hY_pos : ∀ s, 0 < (lieFlow2 H s *ᵥ ![1 / 2, 1]) 1 := by
    intro s
    rw [hY s]
    linarith [Real.exp_pos s]
  have hZ_eq : ∀ s, Z s = logistic s := by
    intro s
    dsimp [Z]
    rw [hX s, hY s, Ring.inverse_eq_inv', logistic]
    have hden : Real.exp s + 1 ≠ 0 := by linarith [Real.exp_pos s]
    field_simp [hden]
    ring
  refine ⟨hZ_eq t, ?_⟩
  have hkz := (hasDerivAt_logistic t).congr_of_eventuallyEq
    (Filter.Eventually.of_forall hZ_eq)
  simpa [hZ_eq t] using hkz

set_option backward.isDefEq.respectTransparency false in
/-- Euler product limit (`BanachProductLimit.tendsto_euler_exp`) and infinitesimal root
generator recovery (`OperatorRootLimits.tendsto_nat_mul_exp_div_sub_one`) for `lieFlow2`
(`[kernel_verified]`). -/
theorem lieFlow2_euler_and_root_limit
    {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [NormOneClass B] [CompleteSpace B]
    (H : Matrix (Fin 2) (Fin 2) B) (t : ℝ) :
    Filter.Tendsto (fun n : ℕ => (1 + (n : ℝ)⁻¹ • (t • H)) ^ n)
      Filter.atTop (nhds (lieFlow2 H t)) ∧
    Filter.Tendsto (fun n : ℕ => (n : ℝ) • (lieFlow2 H (n : ℝ)⁻¹ - 1))
      Filter.atTop (nhds H) := by
  let _ : NormedAlgebra ℚ (Matrix (Fin 2) (Fin 2) B) :=
    NormedAlgebra.restrictScalars ℚ ℝ (Matrix (Fin 2) (Fin 2) B)
  have : NormOneClass (Matrix (Fin 2) (Fin 2) B) :=
    { norm_one := by
        rw [Matrix.linfty_opNorm_def]
        have h : (Finset.univ : Finset (Fin 2)).sup
            (fun i : Fin 2 => ∑ j : Fin 2, ‖(1 : Matrix (Fin 2) (Fin 2) B) i j‖₊) = 1 := by
          apply le_antisymm
          · refine Finset.sup_le fun i _ => ?_
            fin_cases i <;> simp [Fin.sum_univ_two, Matrix.one_apply, nnNorm_one]
          · calc
              (1 : NNReal) = ∑ j : Fin 2, ‖(1 : Matrix (Fin 2) (Fin 2) B) 0 j‖₊ := by
                simp [Fin.sum_univ_two, Matrix.one_apply, nnNorm_one]
              _ ≤ (Finset.univ : Finset (Fin 2)).sup
                    (fun i : Fin 2 => ∑ j : Fin 2, ‖(1 : Matrix (Fin 2) (Fin 2) B) i j‖₊) :=
                  Finset.le_sup (f := fun i : Fin 2 =>
                    ∑ j : Fin 2, ‖(1 : Matrix (Fin 2) (Fin 2) B) i j‖₊)
                    (Finset.mem_univ (0 : Fin 2))
        simpa using congrArg ((↑) : NNReal → ℝ) h }
  refine ⟨?_, ?_⟩
  · exact InfoGeometry.Analysis.BanachProductLimit.tendsto_euler_exp (t • H)
  · exact InfoGeometry.Analysis.OperatorRootLimits.tendsto_nat_mul_exp_div_sub_one H

/-- Fixed-point theorem for `ShearMonodromy.shearM` under `opMobius`:
`-ShearMonodromy.lambdaPlus` is an exact fixed point of `opMobius (shearM.map Int.cast)`
(`[kernel_verified]`). -/
theorem opMobius_shearM_fixedPoint :
    opMobius (InfoGeometry.Algebra.ShearMonodromy.shearM.map (Int.cast : ℤ → ℝ))
        (-InfoGeometry.Algebra.ShearMonodromy.lambdaPlus) =
      -InfoGeometry.Algebra.ShearMonodromy.lambdaPlus := by
  have hsum := InfoGeometry.Algebra.ShearMonodromy.lambdaPlus_add_lambdaMinus
  have hsq := InfoGeometry.Algebra.ShearMonodromy.lambdaPlus_sq
  have hpos := InfoGeometry.Algebra.ShearMonodromy.lambdaPlus_pos
  have hden : (-InfoGeometry.Algebra.ShearMonodromy.lambdaPlus + 3) ≠ 0 := by
    linarith [show (0 : ℝ) < InfoGeometry.Algebra.ShearMonodromy.lambdaMinus by
      rw [InfoGeometry.Algebra.ShearMonodromy.lambdaMinus_eq_inv_lambdaPlus]
      exact inv_pos.mpr hpos]
  simp only [opMobius, Matrix.map_apply, InfoGeometry.Algebra.ShearMonodromy.shearM,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_zero, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, zero_mul, zero_add, one_mul, Ring.inverse_eq_inv']
  field_simp [hden]
  linarith [hsq]

/-- Opposite-ring duality between `OperatorRiccatiRowChart.rowRiccatiVelocity` and the
bimodal column Riccati generator (`[kernel_verified]`). -/
theorem rowRiccati_opposite_eq_bimodal {A : Type*} [Ring A] (a b c d T : A) :
    MulOpposite.op (rowRiccatiVelocity a b c d T) =
      MulOpposite.op b + MulOpposite.op d * MulOpposite.op T -
        MulOpposite.op T * MulOpposite.op a -
        MulOpposite.op T * MulOpposite.op c * MulOpposite.op T := by
  dsimp [rowRiccatiVelocity]
  simp [sub_eq_add_neg, add_assoc, mul_assoc]

/-- Hyperbolic Riccati specialization (`H = sigmaX = !![0, 1; 1, 0]`): whenever `Y(t)` is
nonzero, the projected chart satisfies `Ż = 1 - Z^2` (`[kernel_verified]`). -/
theorem riccati_hyperbolic_specialization (Z₀ : ℝ) (t : ℝ)
    (hYu : IsUnit ((lieFlow2 sigmaX t *ᵥ ![Z₀, 1]) 1)) :
    let Z : ℝ → ℝ := fun s =>
      (lieFlow2 sigmaX s *ᵥ ![Z₀, 1]) 0 * Ring.inverse ((lieFlow2 sigmaX s *ᵥ ![Z₀, 1]) 1)
    HasDerivAt Z (1 - Z t ^ 2) t := by
  intro Z
  have h := exp_flow_projects_to_bimodal_riccati sigmaX Z₀ t hYu
  refine h.congr_deriv ?_
  dsimp [Z]
  simp only [sigmaX, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

set_option backward.isDefEq.respectTransparency false in
/-- Starting at `Z₀ = 0`, the projected `sigmaX` flow produces `Real.tanh t` globally
and recovers `d/dt tanh(t) = 1 - tanh(t)^2` (`[kernel_verified]`). -/
theorem riccati_hyperbolic_tanh_global (t : ℝ) :
    let Z : ℝ → ℝ := fun s =>
      (lieFlow2 sigmaX s *ᵥ ![0, 1]) 0 * Ring.inverse ((lieFlow2 sigmaX s *ᵥ ![0, 1]) 1)
    Z t = Real.tanh t ∧ HasDerivAt Z (1 - Z t ^ 2) t := by
  intro Z
  have hflow : ∀ s, lieFlow2 sigmaX s =
      !![Real.cosh s, Real.sinh s; Real.sinh s, Real.cosh s] := by
    intro s
    have hsq : sigmaX ^ 2 = (1 : Mat2R) := by
      rw [sq]
      exact pauli_real_relations.2.2.2.2.1
    change NormedSpace.exp (s • sigmaX) = _
    rw [exp_of_sq_eq_one sigmaX hsq s]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sigmaX]
  have hX : ∀ s, (lieFlow2 sigmaX s *ᵥ ![0, 1]) 0 = Real.sinh s := by
    intro s
    rw [hflow s]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hY : ∀ s, (lieFlow2 sigmaX s *ᵥ ![0, 1]) 1 = Real.cosh s := by
    intro s
    rw [hflow s]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hY_pos : ∀ s, 0 < (lieFlow2 sigmaX s *ᵥ ![0, 1]) 1 := by
    intro s
    rw [hY s]
    exact Real.cosh_pos s
  have hZ_eq : ∀ s, Z s = Real.tanh s := by
    intro s
    dsimp [Z]
    rw [hX s, hY s, Ring.inverse_eq_inv', ← div_eq_mul_inv, Real.tanh_eq_sinh_div_cosh]
  refine ⟨hZ_eq t, ?_⟩
  exact riccati_hyperbolic_specialization 0 t (Ne.isUnit (hY_pos t).ne')

end RealSpecializations

end LieFlowRiccati

/-! ### 4. Smooth Conjugation on Graph Projectors Unifying Plücker & Fierz -/

section GraphProjectors

section RingGraphProj

variable {A : Type*} [Ring A]

/-- Noncommutative graph projector `P(Z) = !![0, Z; 0, 1]` onto the ray `![Z, 1]`
(`[kernel_verified]`). -/
def graphProj (Z : A) : Matrix (Fin 2) (Fin 2) A :=
  !![0, Z; 0, 1]

/-- `graphProj Z` is idempotent (`P(Z)^2 = P(Z)`) (`[kernel_verified]`). -/
theorem graphProj_idem (Z : A) :
    graphProj Z * graphProj Z = graphProj Z := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [graphProj, Matrix.mul_apply, Fin.sum_univ_two]

/-- `graphProj Z` is an `IdempotentProjector.IsIdempotent` witness (`[kernel_verified]`). -/
theorem graphProj_isIdempotent (Z : A) :
    IsIdempotent (graphProj Z) :=
  graphProj_idem Z

/-- `graphProj Z` fixes the projective ray vector `![Z, 1]` (`[kernel_verified]`). -/
theorem graphProj_stabilizes_ray (Z : A) :
    graphProj Z *ᵥ ![Z, 1] = ![Z, 1] := by
  ext i
  fin_cases i <;> simp [graphProj, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Hermitian Fierz-type orthogonal projector onto `![Z, 1]` over `[StarRing A]`
(`(1 + Z* Z)⁻¹` normalization) (`[kernel_verified]`). -/
def hermGraphProj [StarRing A] (Z : A) : Matrix (Fin 2) (Fin 2) A :=
  let D := Ring.inverse (1 + star Z * Z)
  !![Z * D * star Z, Z * D; D * star Z, D]

/-- `hermGraphProj Z` is idempotent whenever `1 + star Z * Z` is a unit
(`[kernel_verified]`). -/
theorem hermGraphProj_idem [StarRing A] (Z : A) (hU : IsUnit (1 + star Z * Z)) :
    hermGraphProj Z * hermGraphProj Z = hermGraphProj Z := by
  set D : A := Ring.inverse (1 + star Z * Z)
  have h1 : (1 + star Z * Z) * D = 1 := Ring.mul_inverse_cancel _ hU
  have h2 : D * (1 + star Z * Z) = 1 := Ring.inverse_mul_cancel _ hU
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [hermGraphProj, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  · calc
      Z * D * star Z * (Z * D * star Z) + Z * D * (D * star Z)
          = Z * D * ((1 + star Z * Z) * D) * star Z := by noncomm_ring
      _ = Z * D * 1 * star Z := by rw [h1]
      _ = Z * D * star Z := by noncomm_ring
  · calc
      Z * D * star Z * (Z * D) + Z * D * D
          = Z * D * ((1 + star Z * Z) * D) := by noncomm_ring
      _ = Z * D * 1 := by rw [h1]
      _ = Z * D := by noncomm_ring
  · calc
      D * star Z * (Z * D * star Z) + D * (D * star Z)
          = (D * (1 + star Z * Z)) * (D * star Z) := by noncomm_ring
      _ = 1 * (D * star Z) := by rw [h2]
      _ = D * star Z := by noncomm_ring
  · calc
      D * star Z * (Z * D) + D * D
          = (D * (1 + star Z * Z)) * D := by noncomm_ring
      _ = 1 * D := by rw [h2]
      _ = D := by noncomm_ring

/-- `hermGraphProj Z` is Hermitian (`Pᴴ = P`) whenever `1 + star Z * Z` is a unit
(`[kernel_verified]`). -/
theorem hermGraphProj_hermitian [StarRing A] (Z : A) (hU : IsUnit (1 + star Z * Z)) :
    (hermGraphProj Z)ᴴ = hermGraphProj Z := by
  have hself : star (1 + star Z * Z) = 1 + star Z * Z := by
    simp [star_add, star_mul]
  have hD_star : star (Ring.inverse (1 + star Z * Z)) = Ring.inverse (1 + star Z * Z) := by
    have h1 : (1 + star Z * Z) * Ring.inverse (1 + star Z * Z) = 1 :=
      Ring.mul_inverse_cancel _ hU
    have hs : star (Ring.inverse (1 + star Z * Z)) * (1 + star Z * Z) = 1 := by
      have := congrArg star h1
      simpa [star_mul, hself] using this
    calc
      star (Ring.inverse (1 + star Z * Z))
          = star (Ring.inverse (1 + star Z * Z)) *
              ((1 + star Z * Z) * Ring.inverse (1 + star Z * Z)) := by rw [h1, mul_one]
      _ = (star (Ring.inverse (1 + star Z * Z)) * (1 + star Z * Z)) *
              Ring.inverse (1 + star Z * Z) := (mul_assoc _ _ _).symm
      _ = 1 * Ring.inverse (1 + star Z * Z) := by rw [hs]
      _ = Ring.inverse (1 + star Z * Z) := one_mul _
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hermGraphProj, Matrix.conjTranspose_apply, star_mul, hD_star, mul_assoc]

/-- `hermGraphProj Z` stabilizes the projective ray `![Z, 1]` (`[kernel_verified]`). -/
theorem hermGraphProj_stabilizes_ray [StarRing A] (Z : A) (hU : IsUnit (1 + star Z * Z)) :
    hermGraphProj Z *ᵥ ![Z, 1] = ![Z, 1] := by
  set D : A := Ring.inverse (1 + star Z * Z)
  have h2 : D * (1 + star Z * Z) = 1 := Ring.inverse_mul_cancel _ hU
  ext i
  fin_cases i
  · simp only [hermGraphProj, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
    calc
      Z * D * star Z * Z + Z * D
          = Z * (D * (1 + star Z * Z)) := by noncomm_ring
      _ = Z * 1 := by rw [h2]
      _ = Z := mul_one Z
  · simp only [hermGraphProj, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
    calc
      D * star Z * Z + D
          = D * (1 + star Z * Z) := by noncomm_ring
      _ = 1 := h2

/-- Link between `graphProj`, `SteinbergMoebiusProjectiveLine.projChartPlus`,
`IdempotentProjector.compIdempotent`, and `GrassmannianCartanTower.ringBladeTwo`:
`1 - graphProj Z = projChartPlus !![1, 0; 0, 0] !![0, Z; 0, 0]` (`[kernel_verified]`). -/
theorem graphProj_steinberg_peirce_link (Z : A) :
    compIdempotent (graphProj Z) =
      PureNonCommutativeOperatorSpine.projChartPlus !![(1 : A), 0; 0, 0] !![0, Z; 0, 0] ∧
    InfoGeometry.GrassmannianTower.ringBladeTwo
        (graphProj Z - graphProj 0) (graphProj Z - graphProj 0) = 0 := by
  constructor
  · dsimp [compIdempotent, graphProj, PureNonCommutativeOperatorSpine.projChartPlus,
      PureNonCommutativeOperatorSpine.conePlus]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_two, Matrix.vecMul, dotProduct]
  · dsimp [InfoGeometry.GrassmannianTower.ringBladeTwo]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [graphProj, Matrix.mul_apply, Fin.sum_univ_two]

end RingGraphProj

section PluckerLink

variable {R : Type*} [Field R]

/-- Unifying link between `graphProj Z` (for `Z : Matrix (Fin 2) (Fin 2) R`),
`PluckerGraphChartEquiv.normalizedGraphEquiv Z` (`kleinQ = 0`, `p23 = 1`), and
`SteinbergMoebiusProjectiveLine.projChartPlus_idem` (`[kernel_verified]`). -/
theorem graphProj_plucker_link (Z : Matrix (Fin 2) (Fin 2) R) :
    graphProj Z * graphProj Z = graphProj Z ∧
    kleinQ (normalizedGraphEquiv Z).1 = 0 ∧
    (normalizedGraphEquiv Z).1.p23 = 1 ∧
    (normalizedGraphEquiv.symm (normalizedGraphEquiv Z)) = (graphProj Z) 0 1 ∧
    PureNonCommutativeOperatorSpine.projChartPlus !![(1 : Matrix (Fin 2) (Fin 2) R), 0; 0, 0]
        !![0, Z; 0, 0] *
      PureNonCommutativeOperatorSpine.projChartPlus !![(1 : Matrix (Fin 2) (Fin 2) R), 0; 0, 0]
        !![0, Z; 0, 0] =
      PureNonCommutativeOperatorSpine.projChartPlus !![(1 : Matrix (Fin 2) (Fin 2) R), 0; 0, 0]
        !![0, Z; 0, 0] := by
  have hP0 : (!![(1 : Matrix (Fin 2) (Fin 2) R), 0; 0, 0]) *
      !![(1 : Matrix (Fin 2) (Fin 2) R), 0; 0, 0] =
      !![(1 : Matrix (Fin 2) (Fin 2) R), 0; 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  refine ⟨graphProj_idem Z, (normalizedGraphEquiv Z).2.1, (normalizedGraphEquiv Z).2.2, ?_, ?_⟩
  · simp [graphProj]
  · exact PureNonCommutativeOperatorSpine.projChartPlus_idem hP0 !![0, Z; 0, 0]

end PluckerLink

section SmoothConjugation

open scoped Matrix.Norms.Operator

set_option backward.isDefEq.respectTransparency false

variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]

/-- Globally smooth conjugated graph projector `P(t) = exp(t H) P(Z₀) exp(-t H)`
(`[kernel_verified]`). -/
def conjugatedGraphProj (H : Matrix (Fin 2) (Fin 2) B) (Z₀ : B) (t : ℝ) :
    Matrix (Fin 2) (Fin 2) B :=
  lieFlow2 H t * graphProj Z₀ * lieFlow2 H (-t)

/-- `conjugatedGraphProj H Z₀ t` remains strictly idempotent for ALL `t : ℝ`,
including across denominator singularities (`[kernel_verified]`). -/
theorem smooth_conjugated_graphProj_idem (H : Matrix (Fin 2) (Fin 2) B) (Z₀ : B) (t : ℝ) :
    conjugatedGraphProj H Z₀ t * conjugatedGraphProj H Z₀ t =
      conjugatedGraphProj H Z₀ t := by
  dsimp [conjugatedGraphProj]
  calc
    (lieFlow2 H t * graphProj Z₀ * lieFlow2 H (-t)) *
        (lieFlow2 H t * graphProj Z₀ * lieFlow2 H (-t))
        = lieFlow2 H t * graphProj Z₀ * (lieFlow2 H (-t) * lieFlow2 H t) *
            graphProj Z₀ * lieFlow2 H (-t) := by simp only [mul_assoc]
    _ = lieFlow2 H t * graphProj Z₀ * 1 * graphProj Z₀ * lieFlow2 H (-t) := by
          rw [lieFlow2_neg_mul]
    _ = lieFlow2 H t * (graphProj Z₀ * graphProj Z₀) * lieFlow2 H (-t) := by
          simp only [mul_one, mul_assoc]
    _ = lieFlow2 H t * graphProj Z₀ * lieFlow2 H (-t) := by rw [graphProj_idem]

/-- `conjugatedGraphProj H Z₀ t` stabilizes the transported projective pair
`lieFlow2 H t *ᵥ ![Z₀, 1]` for all `t : ℝ` (`[kernel_verified]`). -/
theorem smooth_conjugated_graphProj_stabilizes
    (H : Matrix (Fin 2) (Fin 2) B) (Z₀ : B) (t : ℝ) :
    conjugatedGraphProj H Z₀ t *ᵥ (lieFlow2 H t *ᵥ ![Z₀, 1]) =
      lieFlow2 H t *ᵥ ![Z₀, 1] := by
  dsimp [conjugatedGraphProj]
  rw [Matrix.mulVec_mulVec, mul_assoc, lieFlow2_neg_mul, mul_one,
    ← Matrix.mulVec_mulVec, graphProj_stabilizes_ray]

/-- `conjugatedGraphProj H Z₀ t` satisfies the Heisenberg/Lax commutator ODE
`P'(t) = H * P(t) - P(t) * H` for all `t : ℝ` (`[kernel_verified]`). -/
theorem hasDerivAt_conjugatedGraphProj
    (H : Matrix (Fin 2) (Fin 2) B) (Z₀ : B) (t : ℝ) :
    HasDerivAt (conjugatedGraphProj H Z₀)
      (H * conjugatedGraphProj H Z₀ t - conjugatedGraphProj H Z₀ t * H) t := by
  let _ : NormedAlgebra ℚ (Matrix (Fin 2) (Fin 2) B) :=
    NormedAlgebra.restrictScalars ℚ ℝ (Matrix (Fin 2) (Fin 2) B)
  have hpos : HasDerivAt (lieFlow2 H) (H * lieFlow2 H t) t :=
    hasDerivAt_lieFlow2 H t
  have hneg_raw : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • (-H)))
      ((-H) * NormedSpace.exp (t • (-H))) t :=
    (hasStrictDerivAt_exp_smul_const' (-H) t).hasDerivAt
  have hneg_eq : (fun s : ℝ => lieFlow2 H (-s)) =
      (fun s : ℝ => NormedSpace.exp (s • (-H))) := by
    ext s
    simp [lieFlow2, neg_smul, smul_neg]
  have hcomm : (-H) * NormedSpace.exp (t • (-H)) =
      -(lieFlow2 H (-t) * H) := by
    have hc : Commute (-H) (t • (-H)) := (Commute.refl (-H)).smul_right t
    have hce : (-H) * NormedSpace.exp (t • (-H)) = NormedSpace.exp (t • (-H)) * (-H) :=
      hc.exp_right.eq
    rw [hce]
    have hexp : NormedSpace.exp (t • (-H)) = lieFlow2 H (-t) := by
      simp [lieFlow2, neg_smul, smul_neg]
    rw [hexp, mul_neg]
  have hneg : HasDerivAt (fun s : ℝ => lieFlow2 H (-s)) (-(lieFlow2 H (-t) * H)) t := by
    rw [hneg_eq, ← hcomm]
    exact hneg_raw
  have hleft : HasDerivAt (fun s => lieFlow2 H s * graphProj Z₀)
      ((H * lieFlow2 H t) * graphProj Z₀) t :=
    hpos.mul_const (graphProj Z₀)
  have hprod := hleft.mul hneg
  refine hprod.congr_deriv ?_
  dsimp [conjugatedGraphProj]
  noncomm_ring

end SmoothConjugation

end GraphProjectors

/-! ### 5. Inner-Gauge Covariance of Noncommutative Operator Cross-Ratio -/

section CrossRatioGaugeCovariance

variable {A : Type*} [Ring A]

/-- Zelikin/Hua noncommutative operator cross-ratio
`R(Z₁, Z₂, Z₃, Z₄) = (Z₁ - Z₃) * (Z₂ - Z₃)⁻¹ * (Z₂ - Z₄) * (Z₁ - Z₄)⁻¹`
(`[kernel_verified]`). -/
def opCrossRatio (Z₁ Z₂ Z₃ Z₄ : A) : A :=
  (Z₁ - Z₃) * Ring.inverse (Z₂ - Z₃) * (Z₂ - Z₄) * Ring.inverse (Z₁ - Z₄)

/-- Inner-gauge factor `W(Z') = M 0 0 - Z' * M 1 0` associated to a Möbius transform
`Z' = opMobius M Z` (`[kernel_verified]`). -/
def mobiusGaugeFactor (M : Matrix (Fin 2) (Fin 2) A) (Z' : A) : A :=
  M 0 0 - Z' * M 1 0

/-- Fundamental noncommutative difference law under `opMobius` (`[kernel_verified]`):
`M·Zᵢ - M·Zⱼ = W(Zᵢ) * (Zᵢ - Zⱼ) * (M 1 0 * Zⱼ + M 1 1)⁻¹`. -/
theorem opMobius_sub_eq (M : Matrix (Fin 2) (Fin 2) A) (Zᵢ Zⱼ : A)
    (hDᵢ : IsUnit (M 1 0 * Zᵢ + M 1 1))
    (hDⱼ : IsUnit (M 1 0 * Zⱼ + M 1 1)) :
    opMobius M Zᵢ - opMobius M Zⱼ =
      mobiusGaugeFactor M (opMobius M Zᵢ) * (Zᵢ - Zⱼ) * Ring.inverse (M 1 0 * Zⱼ + M 1 1) := by
  let Zᵢ' := opMobius M Zᵢ
  let Zⱼ' := opMobius M Zⱼ
  let Dᵢ := M 1 0 * Zᵢ + M 1 1
  let Dⱼ := M 1 0 * Zⱼ + M 1 1
  have hZi_mul : Zᵢ' * Dᵢ = M 0 0 * Zᵢ + M 0 1 := by
    dsimp [Zᵢ', opMobius, Dᵢ]
    rw [mul_assoc, Ring.inverse_mul_cancel _ hDᵢ, mul_one]
  have hZj_mul : Zⱼ' * Dⱼ = M 0 0 * Zⱼ + M 0 1 := by
    dsimp [Zⱼ', opMobius, Dⱼ]
    rw [mul_assoc, Ring.inverse_mul_cancel _ hDⱼ, mul_one]
  have hdiff_mul : (Zᵢ' - Zⱼ') * Dⱼ = mobiusGaugeFactor M Zᵢ' * (Zᵢ - Zⱼ) := by
    have hD_diff : Dⱼ - Dᵢ = M 1 0 * (Zⱼ - Zᵢ) := by
      dsimp [Dᵢ, Dⱼ]
      noncomm_ring
    have hnum_diff : Zᵢ' * Dᵢ - Zⱼ' * Dⱼ = M 0 0 * (Zᵢ - Zⱼ) := by
      rw [hZi_mul, hZj_mul]
      noncomm_ring
    calc
      (Zᵢ' - Zⱼ') * Dⱼ
          = (Zᵢ' * Dⱼ - Zᵢ' * Dᵢ) + (Zᵢ' * Dᵢ - Zⱼ' * Dⱼ) := by noncomm_ring
      _ = Zᵢ' * (Dⱼ - Dᵢ) + (Zᵢ' * Dᵢ - Zⱼ' * Dⱼ) := by noncomm_ring
      _ = Zᵢ' * (M 1 0 * (Zⱼ - Zᵢ)) + M 0 0 * (Zᵢ - Zⱼ) := by rw [hD_diff, hnum_diff]
      _ = (M 0 0 - Zᵢ' * M 1 0) * (Zᵢ - Zⱼ) := by noncomm_ring
      _ = mobiusGaugeFactor M Zᵢ' * (Zᵢ - Zⱼ) := rfl
  calc
    opMobius M Zᵢ - opMobius M Zⱼ
        = (Zᵢ' - Zⱼ') * (Dⱼ * Ring.inverse Dⱼ) := by
            rw [Ring.mul_inverse_cancel _ hDⱼ, mul_one]
    _ = ((Zᵢ' - Zⱼ') * Dⱼ) * Ring.inverse Dⱼ := (mul_assoc _ _ _).symm
    _ = mobiusGaugeFactor M Zᵢ' * (Zᵢ - Zⱼ) * Ring.inverse Dⱼ := by rw [hdiff_mul]

private lemma ring_inverse_triple {x y z : A}
    (hx : IsUnit x) (hy : IsUnit y) (_hz : IsUnit z) :
    Ring.inverse (x * y * z) = Ring.inverse z * Ring.inverse y * Ring.inverse x := by
  rw [Ring.inverse_mul (Or.inl (hx.mul hy)), Ring.inverse_mul (Or.inl hx), mul_assoc]

/-- Inner-gauge covariance of the noncommutative operator cross-ratio (`[kernel_verified]`):
`opCrossRatio (M·Z₁) (M·Z₂) (M·Z₃) (M·Z₄) = W(Z₁) * opCrossRatio Z₁ Z₂ Z₃ Z₄ * W(Z₁)⁻¹`. -/
theorem opCrossRatio_mobius_gauge_covariant
    (M : Matrix (Fin 2) (Fin 2) A) (Z₁ Z₂ Z₃ Z₄ : A)
    (h23 : IsUnit (Z₂ - Z₃)) (h14 : IsUnit (Z₁ - Z₄))
    (hD₁ : IsUnit (M 1 0 * Z₁ + M 1 1)) (hD₂ : IsUnit (M 1 0 * Z₂ + M 1 1))
    (hD₃ : IsUnit (M 1 0 * Z₃ + M 1 1)) (hD₄ : IsUnit (M 1 0 * Z₄ + M 1 1))
    (hW₁ : IsUnit (mobiusGaugeFactor M (opMobius M Z₁)))
    (hW₂ : IsUnit (mobiusGaugeFactor M (opMobius M Z₂))) :
    opCrossRatio (opMobius M Z₁) (opMobius M Z₂) (opMobius M Z₃) (opMobius M Z₄) =
      mobiusGaugeFactor M (opMobius M Z₁) * opCrossRatio Z₁ Z₂ Z₃ Z₄ *
        Ring.inverse (mobiusGaugeFactor M (opMobius M Z₁)) := by
  let Z₁' := opMobius M Z₁
  let Z₂' := opMobius M Z₂
  let Z₃' := opMobius M Z₃
  let Z₄' := opMobius M Z₄
  let W₁ := mobiusGaugeFactor M Z₁'
  let W₂ := mobiusGaugeFactor M Z₂'
  let D₃ := M 1 0 * Z₃ + M 1 1
  let D₄ := M 1 0 * Z₄ + M 1 1
  have h13' : Z₁' - Z₃' = W₁ * (Z₁ - Z₃) * Ring.inverse D₃ :=
    opMobius_sub_eq M Z₁ Z₃ hD₁ hD₃
  have h23' : Z₂' - Z₃' = W₂ * (Z₂ - Z₃) * Ring.inverse D₃ :=
    opMobius_sub_eq M Z₂ Z₃ hD₂ hD₃
  have h24' : Z₂' - Z₄' = W₂ * (Z₂ - Z₄) * Ring.inverse D₄ :=
    opMobius_sub_eq M Z₂ Z₄ hD₂ hD₄
  have h14' : Z₁' - Z₄' = W₁ * (Z₁ - Z₄) * Ring.inverse D₄ :=
    opMobius_sub_eq M Z₁ Z₄ hD₁ hD₄
  have hinv23' : Ring.inverse (Z₂' - Z₃') =
      D₃ * Ring.inverse (Z₂ - Z₃) * Ring.inverse W₂ := by
    rw [h23', ring_inverse_triple hW₂ h23 (isUnit_ringInverse hD₃)]
    have hDD : Ring.inverse (Ring.inverse D₃) = D₃ := by
      obtain ⟨u, hu⟩ := hD₃
      change (u : A) = D₃ at hu
      rw [← hu, Ring.inverse_unit, Ring.inverse_unit]
      rfl
    rw [hDD]
  have hinv14' : Ring.inverse (Z₁' - Z₄') =
      D₄ * Ring.inverse (Z₁ - Z₄) * Ring.inverse W₁ := by
    rw [h14', ring_inverse_triple hW₁ h14 (isUnit_ringInverse hD₄)]
    have hDD : Ring.inverse (Ring.inverse D₄) = D₄ := by
      obtain ⟨u, hu⟩ := hD₄
      change (u : A) = D₄ at hu
      rw [← hu, Ring.inverse_unit, Ring.inverse_unit]
      rfl
    rw [hDD]
  have hD₃c : Ring.inverse D₃ * D₃ = 1 := Ring.inverse_mul_cancel _ hD₃
  have hD₄c : Ring.inverse D₄ * D₄ = 1 := Ring.inverse_mul_cancel _ hD₄
  have hW₂c : Ring.inverse W₂ * W₂ = 1 := Ring.inverse_mul_cancel _ hW₂
  dsimp [opCrossRatio]
  change (Z₁' - Z₃') * Ring.inverse (Z₂' - Z₃') * (Z₂' - Z₄') * Ring.inverse (Z₁' - Z₄') =
    W₁ * ((Z₁ - Z₃) * Ring.inverse (Z₂ - Z₃) * (Z₂ - Z₄) * Ring.inverse (Z₁ - Z₄)) *
      Ring.inverse W₁
  rw [h13', hinv23', h24', hinv14']
  calc
    W₁ * (Z₁ - Z₃) * Ring.inverse D₃ * (D₃ * Ring.inverse (Z₂ - Z₃) * Ring.inverse W₂) *
        (W₂ * (Z₂ - Z₄) * Ring.inverse D₄) * (D₄ * Ring.inverse (Z₁ - Z₄) * Ring.inverse W₁)
        = W₁ * (Z₁ - Z₃) * (Ring.inverse D₃ * D₃) * Ring.inverse (Z₂ - Z₃) *
            (Ring.inverse W₂ * W₂) * (Z₂ - Z₄) * (Ring.inverse D₄ * D₄) *
            Ring.inverse (Z₁ - Z₄) * Ring.inverse W₁ := by noncomm_ring
    _ = W₁ * (Z₁ - Z₃) * 1 * Ring.inverse (Z₂ - Z₃) * 1 * (Z₂ - Z₄) * 1 *
            Ring.inverse (Z₁ - Z₄) * Ring.inverse W₁ := by rw [hD₃c, hW₂c, hD₄c]
    _ = W₁ * ((Z₁ - Z₃) * Ring.inverse (Z₂ - Z₃) * (Z₂ - Z₄) * Ring.inverse (Z₁ - Z₄)) *
            Ring.inverse W₁ := by noncomm_ring

/-- Trace of the matrix operator cross-ratio is strictly Möbius-invariant
(`[kernel_verified]`). -/
theorem trace_opCrossRatio_mobius_invariant
    {n : ℕ} {K : Type*} [CommRing K]
    (M : Matrix (Fin 2) (Fin 2) (Matrix (Fin n) (Fin n) K))
    (Z₁ Z₂ Z₃ Z₄ : Matrix (Fin n) (Fin n) K)
    (h23 : IsUnit (Z₂ - Z₃)) (h14 : IsUnit (Z₁ - Z₄))
    (hD₁ : IsUnit (M 1 0 * Z₁ + M 1 1)) (hD₂ : IsUnit (M 1 0 * Z₂ + M 1 1))
    (hD₃ : IsUnit (M 1 0 * Z₃ + M 1 1)) (hD₄ : IsUnit (M 1 0 * Z₄ + M 1 1))
    (hW₁ : IsUnit (mobiusGaugeFactor M (opMobius M Z₁)))
    (hW₂ : IsUnit (mobiusGaugeFactor M (opMobius M Z₂))) :
    Matrix.trace
        (opCrossRatio (opMobius M Z₁) (opMobius M Z₂) (opMobius M Z₃) (opMobius M Z₄)) =
      Matrix.trace (opCrossRatio Z₁ Z₂ Z₃ Z₄) := by
  rw [opCrossRatio_mobius_gauge_covariant M Z₁ Z₂ Z₃ Z₄ h23 h14 hD₁ hD₂ hD₃ hD₄ hW₁ hW₂]
  rw [Matrix.trace_mul_comm, ← mul_assoc, Ring.inverse_mul_cancel _ hW₁, one_mul]

end CrossRatioGaugeCovariance

/-! ### 6. One-Sided Invertibility Asymmetry -/

section ShiftAsymmetry

/-- Sequence space `ℕ → ℝ` (`[kernel_verified]`). -/
abbrev SeqSpace := ℕ → ℝ

/-- Right (unilateral) shift `S` on `SeqSpace`: `(S f) 0 = 0`, `(S f) (n + 1) = f n`
(`[kernel_verified]`). -/
def unilateralShift : Module.End ℝ SeqSpace where
  toFun f n := match n with
    | 0 => 0
    | k + 1 => f k
  map_add' f g := by
    ext n
    cases n with
    | zero => simp
    | succ k => rfl
  map_smul' c f := by
    ext n
    cases n with
    | zero => simp
    | succ k => rfl

/-- Left (backward) shift `S*` on `SeqSpace`: `(S* f) n = f (n + 1)`
(`[kernel_verified]`). -/
def backwardShift : Module.End ℝ SeqSpace where
  toFun f n := f (n + 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `backwardShift` is an exact left inverse to `unilateralShift`: `S* S = 1`
(`[kernel_verified]`). -/
theorem backwardShift_mul_unilateralShift :
    backwardShift * unilateralShift = 1 := by
  ext f n
  rfl

/-- `S S* ≠ 1`: `unilateralShift * backwardShift` annihilates the zeroth coordinate
(`[countermodel_found]`). -/
theorem unilateralShift_mul_backwardShift_ne_one :
    unilateralShift * backwardShift ≠ 1 := by
  intro h
  have h0 := congrArg (fun T : Module.End ℝ SeqSpace => T (fun _ => (1 : ℝ)) 0) h
  change (0 : ℝ) = 1 at h0
  exact zero_ne_one h0

/-- `unilateralShift` has NO right inverse in `Module.End ℝ SeqSpace`
(`[kernel_verified]`, `[countermodel_found]`). -/
theorem unilateralShift_no_right_inverse :
    ∀ T : Module.End ℝ SeqSpace, unilateralShift * T ≠ 1 := by
  intro T h
  have h0 := congrArg (fun L : Module.End ℝ SeqSpace => L (fun _ => (1 : ℝ)) 0) h
  change (0 : ℝ) = 1 at h0
  exact zero_ne_one h0

/-- `backwardShift` has NO left inverse in `Module.End ℝ SeqSpace`
(`[kernel_verified]`, `[countermodel_found]`). -/
theorem backwardShift_no_left_inverse :
    ∀ T : Module.End ℝ SeqSpace, T * backwardShift ≠ 1 := by
  intro T h
  let e₀ : SeqSpace := fun n => if n = 0 then 1 else 0
  have hker : backwardShift e₀ = 0 := by
    ext n
    simp [backwardShift, e₀]
  have h0 := congrArg (fun L : Module.End ℝ SeqSpace => L e₀ 0) h
  have hlhs : (T * backwardShift) e₀ 0 = 0 := by
    change T (backwardShift e₀) 0 = 0
    rw [hker, map_zero]
    rfl
  have hrhs : (1 : Module.End ℝ SeqSpace) e₀ 0 = 1 := by
    simp [e₀]
  rw [hlhs, hrhs] at h0
  exact zero_ne_one h0

end ShiftAsymmetry

end InfoGeometry.Projective.OperatorProjectiveLineRiccati
