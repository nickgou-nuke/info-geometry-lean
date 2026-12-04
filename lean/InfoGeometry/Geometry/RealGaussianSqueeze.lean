/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Geometry.RealSiegelSpace
import InfoGeometry.Architecture.MatrixSymmetricConeFisherRao
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Finite real linear squeezing and Gaussian envelopes

For a symmetric idempotent `E`, the matrix `S = 1 + (s - 1) • E`
scales its image by `s` and fixes its kernel. Its inverse is constructed
as `1 + (s⁻¹ - 1) • E`; no inverse or positivity witness is supplied.
The existing covariance congruence action and real Siegel carrier are reused.

An envelope is the unnormalized real function `exp (-(xᵀ R x) / 2)`.
Here `R` is precision, not covariance; the real Siegel pair `(X,Y)` stores
phase `X` and positive precision `Y` in the convention with Planck constant
one. These finite linear pullback identities make no claim about physical
Lorentz boosts, Dirac evolution, nonlinear UCOM maps, or normalization.
-/

noncomputable section

namespace InfoGeometry.Geometry.Cartan.RealGaussianSqueeze

open Matrix
open InfoGeometry.Architecture.MatrixSymmetricCone

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Linear scaling along the image of an idempotent matrix. -/
def squeeze (E : Matrix n n ℝ) (s : ℝ) : Matrix n n ℝ :=
  1 + (s - 1) • E

omit [Fintype n] in
@[simp] theorem squeeze_one (E : Matrix n n ℝ) : squeeze E 1 = 1 := by
  simp [squeeze]

omit [Fintype n] in
theorem squeeze_isSymm {E : Matrix n n ℝ} (hE : E.IsSymm) (s : ℝ) :
    (squeeze E s).IsSymm :=
  Matrix.isSymm_one.add (hE.smul (s - 1))

/-- The scale parameters multiply; no diagonalization is used. -/
theorem squeeze_mul (E : Matrix n n ℝ) (hE : E * E = E) (s t : ℝ) :
    squeeze E s * squeeze E t = squeeze E (s * t) := by
  simp only [squeeze, add_mul, mul_add, one_mul, mul_one,
    smul_mul_assoc, mul_smul_comm, smul_add, smul_smul, hE]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem squeeze_mul_inverse (E : Matrix n n ℝ) (hE : E * E = E)
    {s : ℝ} (hs : s ≠ 0) : squeeze E s * squeeze E s⁻¹ = 1 := by
  rw [squeeze_mul E hE, mul_inv_cancel₀ hs, squeeze_one]

theorem squeeze_inverse_mul (E : Matrix n n ℝ) (hE : E * E = E)
    {s : ℝ} (hs : s ≠ 0) : squeeze E s⁻¹ * squeeze E s = 1 := by
  rw [squeeze_mul E hE, inv_mul_cancel₀ hs, squeeze_one]

/-- Identification with Mathlib's actual matrix inverse. -/
theorem squeeze_inv (E : Matrix n n ℝ) (hE : E * E = E)
    {s : ℝ} (hs : s ≠ 0) : (squeeze E s)⁻¹ = squeeze E s⁻¹ :=
  Matrix.inv_eq_left_inv (squeeze_inverse_mul E hE hs)

theorem squeeze_mulVec_injective (E : Matrix n n ℝ) (hE : E * E = E)
    {s : ℝ} (hs : s ≠ 0) : Function.Injective (squeeze E s).mulVec := by
  intro x y hxy
  have h := congrArg (fun z => squeeze E s⁻¹ *ᵥ z) hxy
  simpa only [Matrix.mulVec_mulVec, squeeze_inverse_mul E hE hs,
    Matrix.one_mulVec] using h

/-- Exact covariance of the linear image of identity covariance. -/
theorem squeeze_covariance (E : Matrix n n ℝ) (hS : E.IsSymm)
    (hE : E * E = E) (s : ℝ) :
    squeeze E s * (squeeze E s)ᵀ = 1 + (s ^ 2 - 1) • E := by
  rw [(squeeze_isSymm hS s).eq, squeeze_mul E hE]
  simp only [squeeze, pow_two]

theorem squeeze_congruence_posDef (E : Matrix n n ℝ) (hS : E.IsSymm)
    (hE : E * E = E) {s : ℝ} (hs : s ≠ 0)
    {R : Matrix n n ℝ} (hR : R.PosDef) :
    (congruenceAction (squeeze E s) R).PosDef := by
  have h := hR.conjTranspose_mul_mul_same
    (B := squeeze E s) (squeeze_mulVec_injective E hE hs)
  simpa only [congruenceAction, Matrix.conjTranspose_eq_transpose_of_trivial,
    (squeeze_isSymm hS s).eq] using h

theorem squeeze_covariance_posDef (E : Matrix n n ℝ) (hS : E.IsSymm)
    (hE : E * E = E) {s : ℝ} (hs : s ≠ 0) :
    (squeeze E s * (squeeze E s)ᵀ).PosDef := by
  simpa only [congruenceAction, mul_one] using
    squeeze_congruence_posDef E hS hE hs
      (Matrix.PosDef.one : (1 : Matrix n n ℝ).PosDef)

/-- The inverse covariance is the Gram matrix of the constructed inverse. -/
theorem squeeze_covariance_inv (E : Matrix n n ℝ) (hS : E.IsSymm)
    (hE : E * E = E) {s : ℝ} (hs : s ≠ 0) :
    (squeeze E s * (squeeze E s)ᵀ)⁻¹ =
      squeeze E s⁻¹ * (squeeze E s⁻¹)ᵀ := by
  rw [(squeeze_isSymm hS s).eq, (squeeze_isSymm hS s⁻¹).eq,
    squeeze_mul E hE, squeeze_inv E hE (mul_ne_zero hs hs), squeeze_mul E hE]
  simp only [_root_.mul_inv_rev]

/-- An unnormalized envelope, with a matrix precision parameter. -/
def envelope (R : Matrix n n ℝ) (x : n → ℝ) : ℝ :=
  Real.exp (-(x ⬝ᵥ R *ᵥ x) / 2)

omit [DecidableEq n] in
/-- The covariance congruence expression acts on precision by transpose pullback. -/
theorem envelope_congruence (A R : Matrix n n ℝ) (x : n → ℝ) :
    envelope (congruenceAction A R) x = envelope R (Aᵀ *ᵥ x) := by
  have hq : (Aᵀ *ᵥ x) ⬝ᵥ R *ᵥ (Aᵀ *ᵥ x) =
      x ⬝ᵥ (A * R * Aᵀ) *ᵥ x := by
    rw [Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
    simp only [Matrix.vecMul_vecMul, Matrix.dotProduct_mulVec]
  simp only [envelope, congruenceAction, hq]

/-- Active coordinate squeezing uses the inverse map on precision. -/
theorem squeeze_envelope_pullback (E : Matrix n n ℝ) (hS : E.IsSymm)
    (hE : E * E = E) {s : ℝ} (hs : s ≠ 0) (R : Matrix n n ℝ) (x : n → ℝ) :
    envelope (congruenceAction (squeeze E s⁻¹) R) (squeeze E s *ᵥ x) =
      envelope R x := by
  rw [envelope_congruence, (squeeze_isSymm hS s⁻¹).eq,
    Matrix.mulVec_mulVec, squeeze_inverse_mul E hE hs, Matrix.one_mulVec]

/-- The positive scale used in the equal-time linear contraction ansatz. -/
def betaScale (β : ℝ) : ℝ := Real.sqrt (1 - β ^ 2)

theorem betaScale_pos {β : ℝ} (hβ : |β| < 1) : 0 < betaScale β :=
  Real.sqrt_pos.2 (sub_pos.mpr ((sq_lt_one_iff_abs_lt_one β).2 hβ))

theorem betaScale_sq {β : ℝ} (hβ : |β| < 1) : betaScale β ^ 2 = 1 - β ^ 2 :=
  Real.sq_sqrt (le_of_lt (sub_pos.mpr ((sq_lt_one_iff_abs_lt_one β).2 hβ)))

/-- The exact covariance correction is `-β² E`, with no extra gamma factor. -/
theorem beta_covariance (E : Matrix n n ℝ) (hS : E.IsSymm)
    (hE : E * E = E) {β : ℝ} (hβ : |β| < 1) :
    squeeze E (betaScale β) * (squeeze E (betaScale β))ᵀ = 1 - β ^ 2 • E := by
  rw [squeeze_covariance E hS hE, betaScale_sq hβ]
  have hc : (1 - β ^ 2) - 1 = -(β ^ 2) := by ring
  rw [hc, neg_smul, sub_eq_add_neg]

/-- The corrected covariance has this explicit native matrix inverse. -/
theorem beta_precision (E : Matrix n n ℝ) (hE : E * E = E)
    {β : ℝ} (hβ : |β| < 1) :
    (1 - β ^ 2 • E)⁻¹ = 1 + ((1 - β ^ 2)⁻¹ - 1) • E := by
  have hc : (1 : Matrix n n ℝ) - β ^ 2 • E = squeeze E (1 - β ^ 2) := by
    ext i j
    simp only [squeeze, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hp : 0 < 1 - β ^ 2 := sub_pos.mpr ((sq_lt_one_iff_abs_lt_one β).2 hβ)
  rw [hc, squeeze_inv E hE (ne_of_gt hp)]
  rfl

theorem beta_precision_posDef (E : Matrix n n ℝ) (hS : E.IsSymm)
    (hE : E * E = E) {β : ℝ} (hβ : |β| < 1) :
    ((1 : Matrix n n ℝ) - β ^ 2 • E)⁻¹.PosDef := by
  rw [← beta_covariance E hS hE hβ]
  exact (squeeze_covariance_posDef E hS hE (ne_of_gt (betaScale_pos hβ))).inv

/-- Congruence by the constructed inverse transforms both real Siegel components. -/
def squeezeSiegel {d : ℕ} (E : MatrixN d) (hS : E.IsSymm) (hE : E * E = E)
    {s : ℝ} (hs : 0 < s) (Z : RealSiegelSpace d) : RealSiegelSpace d where
  X := congruenceAction (squeeze E s⁻¹) Z.X
  Y := congruenceAction (squeeze E s⁻¹) Z.Y
  X_symm := congruenceAction_transpose _ _ Z.X_symm.eq
  Y_symm := congruenceAction_transpose _ _ Z.Y_symm.eq
  Y_posDef := squeeze_congruence_posDef E hS hE (inv_ne_zero (ne_of_gt hs)) Z.Y_posDef

theorem squeezeSiegel_envelope {d : ℕ} (E : MatrixN d) (hS : E.IsSymm)
    (hE : E * E = E) {s : ℝ} (hs : 0 < s) (Z : RealSiegelSpace d) (x : Fin d → ℝ) :
    envelope (squeezeSiegel E hS hE hs Z).Y (squeeze E s *ᵥ x) = envelope Z.Y x :=
  squeeze_envelope_pullback E hS hE (ne_of_gt hs) Z.Y x

end InfoGeometry.Geometry.Cartan.RealGaussianSqueeze
