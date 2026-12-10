/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.QuadraticForm.Signature
set_option autoImplicit false

/-!
# Regular congruence of matrix leading coefficients

For full finite real matrix functions, this file transports the actual punctured
limit `t ^ r • S t → R` through the ordered congruence `U t`ᵀ * `S t` * `U t`.
The limiting matrix of `U` need only be invertible; no pointwise inverse of `U`
is used. Invertibility preserves nonvanishing, rank, and the positive and negative
indices of the native real quadratic form of the leading coefficient.

For `r = 1`, the scaled limit is the usual residue-scale limit. For `r > 1`,
it describes the coefficient at the specified scale, not the general coefficient
of degree `-1` in a Laurent expansion. A nonzero coefficient at a positive scale
is needed to interpret it as a leading singular term. The theorems also allow
zero coefficients and `r = 0`; they do not prove an exact pole order, a
meromorphic expansion, or a physical interpretation. The limit and rank
results do not require symmetry. The signature results concern the native real
quadratic form; interpreting them as eigenvalue signs additionally requires a
symmetric residue matrix.

The quadratic-form comparison constructs an isometry using the actual matrix
action on vectors. It does not assume equivalence as an input.
-/

noncomputable section

namespace InfoGeometry.Analysis.RegularResidueCongruence

open Filter Matrix
open scoped Topology

variable {n : Type*} [Fintype n]

/-- A regular source change transports every finite matrix scaled limit. The
three matrix factors retain their order, including away from the limit. -/
theorem tendsto_pow_smul_congruence
    {S U : ℝ → Matrix n n ℝ} {R U₀ : Matrix n n ℝ} {r : ℕ}
    (hS : Tendsto (fun t => t ^ r • S t) (𝓝[≠] (0 : ℝ)) (𝓝 R))
    (hU : Tendsto U (𝓝[≠] (0 : ℝ)) (𝓝 U₀)) :
    Tendsto (fun t => t ^ r • ((U t)ᵀ * S t * U t))
      (𝓝[≠] (0 : ℝ)) (𝓝 (U₀ᵀ * R * U₀)) := by
  have hUt : Tendsto (fun t => (U t)ᵀ)
      (𝓝[≠] (0 : ℝ)) (𝓝 U₀ᵀ) :=
    (continuous_id.matrix_transpose.tendsto U₀).comp hU
  simpa only [Matrix.mul_smul, Matrix.smul_mul] using (hUt.mul hS).mul hU

/-- At the simple-pole scale, the same actual limit transports the residue
coefficient. This does not claim existence of a Laurent expansion. -/
theorem tendsto_smul_congruence
    {S U : ℝ → Matrix n n ℝ} {R U₀ : Matrix n n ℝ}
    (hS : Tendsto (fun t => t • S t) (𝓝[≠] (0 : ℝ)) (𝓝 R))
    (hU : Tendsto U (𝓝[≠] (0 : ℝ)) (𝓝 U₀)) :
    Tendsto (fun t => t • ((U t)ᵀ * S t * U t))
      (𝓝[≠] (0 : ℝ)) (𝓝 (U₀ᵀ * R * U₀)) := by
  simpa only [pow_one] using
    tendsto_pow_smul_congruence (r := 1) (by simpa only [pow_one] using hS) hU

variable [DecidableEq n]

/-- An invertible limiting source change cannot create or erase a nonzero
leading coefficient. -/
theorem congruence_ne_zero_iff (R : Matrix n n ℝ) (u : (Matrix n n ℝ)ˣ) :
    (u : Matrix n n ℝ)ᵀ * R * (u : Matrix n n ℝ) ≠ 0 ↔ R ≠ 0 := by
  have hu : IsUnit (u : Matrix n n ℝ) := u.isUnit
  have hut : IsUnit (u : Matrix n n ℝ)ᵀ :=
    (Matrix.isUnit_transpose (u : Matrix n n ℝ)).mpr hu
  constructor
  · intro h hR
    apply h
    simp only [hR, mul_zero, zero_mul]
  · intro hR h
    have hleft : (u : Matrix n n ℝ)ᵀ * R = 0 :=
      hu.mul_right_cancel (by simpa only [zero_mul] using h)
    exact hR (hut.mul_left_cancel (by simpa only [mul_zero] using hleft))

/-- Full matrix rank is preserved by an invertible source congruence. -/
theorem rank_congruence (R : Matrix n n ℝ) (u : (Matrix n n ℝ)ˣ) :
    ((u : Matrix n n ℝ)ᵀ * R * (u : Matrix n n ℝ)).rank = R.rank := by
  have hdet : IsUnit (u : Matrix n n ℝ).det :=
    (Matrix.isUnit_iff_isUnit_det (u : Matrix n n ℝ)).mp u.isUnit
  have hdetT : IsUnit ((u : Matrix n n ℝ)ᵀ).det := by
    simpa only [Matrix.det_transpose] using hdet
  rw [Matrix.rank_mul_eq_left_of_isUnit_det (u : Matrix n n ℝ)
      ((u : Matrix n n ℝ)ᵀ * R) hdet,
    Matrix.rank_mul_eq_right_of_isUnit_det (u : Matrix n n ℝ)ᵀ R hdetT]

/-- The native quadratic form of a matrix congruence is the pullback by the
actual matrix action on vectors. No symmetry or invertibility is needed. -/
theorem quadratic_congruence (R U : Matrix n n ℝ) :
    (Uᵀ * R * U).toQuadraticForm' = R.toQuadraticForm'.comp U.toLin' := by
  unfold Matrix.toQuadraticForm'
  rw [← Matrix.toLinearMap₂'_comp]
  rfl

/-- The invertible matrix action constructs an isometry of the native real
quadratic forms of the congruent matrices. -/
def congruenceIsometry (R : Matrix n n ℝ) (u : (Matrix n n ℝ)ˣ) :
    QuadraticMap.IsometryEquiv
      ((u : Matrix n n ℝ)ᵀ * R * (u : Matrix n n ℝ)).toQuadraticForm'
      R.toQuadraticForm' where
  toLinearEquiv := Matrix.toLin'OfInv (Units.inv_mul u) (Units.mul_inv u)
  map_app' x := by
    change R.toQuadraticForm' ((u : Matrix n n ℝ).toLin' x) =
      ((u : Matrix n n ℝ)ᵀ * R * (u : Matrix n n ℝ)).toQuadraticForm' x
    rw [quadratic_congruence]
    rfl

/-- The positive and negative indices of the actual residue quadratic form
are unchanged by an invertible source change. -/
theorem signature_congruence (R : Matrix n n ℝ) (u : (Matrix n n ℝ)ˣ) :
    sigPos ((u : Matrix n n ℝ)ᵀ * R * (u : Matrix n n ℝ)).toQuadraticForm' =
        sigPos R.toQuadraticForm' ∧
      sigNeg ((u : Matrix n n ℝ)ᵀ * R * (u : Matrix n n ℝ)).toQuadraticForm' =
        sigNeg R.toQuadraticForm' := by
  have he : QuadraticMap.Equivalent
      ((u : Matrix n n ℝ)ᵀ * R * (u : Matrix n n ℝ)).toQuadraticForm'
      R.toQuadraticForm' := ⟨congruenceIsometry R u⟩
  exact ⟨he.sigPos_eq, he.sigNeg_eq⟩

/-- If both leading coefficients have independently been obtained as actual
punctured limits, the transformed coefficient is the matrix congruence. -/
theorem leadingCoefficient_eq_congruence
    {S U : ℝ → Matrix n n ℝ} {R R' U₀ : Matrix n n ℝ} {r : ℕ}
    (hS : Tendsto (fun t => t ^ r • S t) (𝓝[≠] (0 : ℝ)) (𝓝 R))
    (hU : Tendsto U (𝓝[≠] (0 : ℝ)) (𝓝 U₀))
    (hR' : Tendsto (fun t => t ^ r • ((U t)ᵀ * S t * U t))
      (𝓝[≠] (0 : ℝ)) (𝓝 R')) :
    R' = U₀ᵀ * R * U₀ :=
  tendsto_nhds_unique hR' (tendsto_pow_smul_congruence hS hU)

/-- Nonvanishing of independently computed leading coefficients agrees under
a regular source change with invertible limit. -/
theorem leadingCoefficient_ne_zero_iff
    {S U : ℝ → Matrix n n ℝ} {R R' : Matrix n n ℝ} {r : ℕ}
    (u : (Matrix n n ℝ)ˣ)
    (hS : Tendsto (fun t => t ^ r • S t) (𝓝[≠] (0 : ℝ)) (𝓝 R))
    (hU : Tendsto U (𝓝[≠] (0 : ℝ)) (𝓝 (u : Matrix n n ℝ)))
    (hR' : Tendsto (fun t => t ^ r • ((U t)ᵀ * S t * U t))
      (𝓝[≠] (0 : ℝ)) (𝓝 R')) :
    R' ≠ 0 ↔ R ≠ 0 := by
  rw [leadingCoefficient_eq_congruence hS hU hR']
  exact congruence_ne_zero_iff R u

end InfoGeometry.Analysis.RegularResidueCongruence
