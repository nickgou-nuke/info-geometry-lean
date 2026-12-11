/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic
import InfoGeometry.Clifford.DaviauRealDirac8x8
import InfoGeometry.Algebra.Clifford.HestenesBivectorSpinLift

set_option autoImplicit false

/-!
# Relativistic FMD `Cl⁺(1,3)` Lorentz Boost/Spin Rotors & Yvon–Takabayasi Chiral Angle

This module lifts the Fermionic Molecular Dynamics (`FMD`) spin carrier from compact
nonrelativistic `Cl⁺(3,0) ≅ ℍ` to the real spacetime even Clifford algebra `Cl⁺(1,3)`
realized natively inside `DaviauRealDirac8x8.Mat8R = Matrix (Fin 8) (Fin 8) ℝ`:

1. **Spatial Spin Bivectors (`spinBiv k`, `k : Fin 3`) & Lorentz Boost Bivectors
   (`boostBiv i = Γ_{i+1} Γ₀`):**
   * `boostBiv i ^ 2 = +1`, bridging directly to `HestenesBivectorSpinLift.IsKreinInvolution`
     (hyperbolic Krein involutions);
   * `spinBiv k ^ 2 = -1` and `gamma0123R ^ 2 = -1`, bridging to
     `HestenesBivectorSpinLift.IsChiralBivector`.
2. **Exact `so(1,3)` Lorentz Lie Algebra Closure & Commutation with Internal Phase/Isospin:**
   * Exact `[spinBiv, spinBiv]`, Thomas–Wigner boost non-commutativity
     `[boostBiv, boostBiv] = -2 • spinBiv`, and mixed `[spinBiv, boostBiv] = 2 • boostBiv`
     commutators proved via integer kernels `Mat8Z` and lifted by `castZ8`;
   * Exact commutation of all Lorentz and chiral generators with Daviau's internal
     quaternionic phase/isospin subalgebra `quatPR j`.
3. **Dirac–Hestenes Boost, Spin, and Yvon–Takabayasi Rotors (`L = B * R`, `exp(β I / 2)`):**
   * Exact exponential composition laws (`boostRotor_add`, `spinRotor_add`, `chiralRotor_add`);
   * Exact Krein orthogonality `Lᵀ Γ⁰ L = Γ⁰` for both boosts and spatial rotations;
   * Exact Yvon–Takabayasi chiral bilinear rotation `cos β • Γ⁰ + sin β • (Γ⁰ I)` and
     exact Lorentz boost vector transport `boostRotor i ζ * Γ⁰ * boostRotor i (-ζ)`.
-/

noncomputable section

namespace InfoGeometry.Canonical.RelativisticFMDCl13Rotors

open Matrix
open InfoGeometry.Algebra.FiniteSpin
open InfoGeometry.Clifford.DaviauRealDirac8x8
open InfoGeometry.Algebra.Clifford

/-! ## 1. Integer Kernels and Real `Cl⁺(1,3)` Generators -/

/-- Integer-kernel spatial spin bivector generator in `so(1,3)`:
`0 ↦ Γ₂Γ₃`, `1 ↦ Γ₃Γ₁`, `2 ↦ Γ₁Γ₂`. -/
def spinBivZ (k : Fin 3) : Mat8Z :=
  ![gamma2Z * gamma3Z, gamma3Z * gamma1Z, gamma1Z * gamma2Z] k

/-- Real `8 × 8` spatial spin bivector generator in `Cl⁺(1,3)`. -/
def spinBiv (k : Fin 3) : Mat8R := castZ8 (spinBivZ k)

/-- Integer-kernel Lorentz boost bivector generator `K_i = Γ_{i+1} Γ₀`. -/
def boostBivZ (i : Fin 3) : Mat8Z := gammaZ i.succ * gamma0Z

/-- Real `8 × 8` Lorentz boost bivector generator `K_i = Γ_{i+1} Γ₀` in `Cl⁺(1,3)`. -/
def boostBiv (i : Fin 3) : Mat8R := castZ8 (boostBivZ i)

private theorem spinBivZ_sq (k : Fin 3) : spinBivZ k * spinBivZ k = -(1 : Mat8Z) := by
  revert k; decide

private theorem boostBivZ_sq (i : Fin 3) : boostBivZ i * boostBivZ i = (1 : Mat8Z) := by
  revert i; decide

private theorem spinBivZ_transpose (k : Fin 3) : (spinBivZ k)ᵀ = -spinBivZ k := by
  revert k; decide

private theorem boostBivZ_transpose (i : Fin 3) : (boostBivZ i)ᵀ = boostBivZ i := by
  revert i; decide

private theorem spinBivZ_krein_skew (k : Fin 3) :
    (spinBivZ k)ᵀ * gamma0Z = -(gamma0Z * spinBivZ k) := by
  revert k; decide

private theorem boostBivZ_krein_skew (i : Fin 3) :
    (boostBivZ i)ᵀ * gamma0Z = -(gamma0Z * boostBivZ i) := by
  revert i; decide

private theorem gamma0123Z_transpose : gamma0123Zᵀ = -gamma0123Z := by decide

private theorem spinBivZ_comm_quatPZ (k j : Fin 3) :
    spinBivZ k * quatPZ j = quatPZ j * spinBivZ k := by
  revert k j; decide

private theorem boostBivZ_comm_quatPZ (i j : Fin 3) :
    boostBivZ i * quatPZ j = quatPZ j * boostBivZ i := by
  revert i j; decide

private theorem spinBivZ_comm_gamma0123Z (k : Fin 3) :
    spinBivZ k * gamma0123Z = gamma0123Z * spinBivZ k := by
  revert k; decide

private theorem boostBivZ_comm_gamma0123Z (i : Fin 3) :
    boostBivZ i * gamma0123Z = gamma0123Z * boostBivZ i := by
  revert i; decide

private theorem boostBivZ_mul_gamma0Z (i : Fin 3) :
    boostBivZ i * gamma0Z = gammaZ i.succ := by
  revert i; decide

/-! ## 2. Clifford Squares, Krein Bridges, and `so(1,3)` Lie Bracket Closure -/

theorem spinBiv_sq (k : Fin 3) : spinBiv k * spinBiv k = -(1 : Mat8R) := by
  dsimp [spinBiv]
  rw [← castZ8_mul, spinBivZ_sq k, castZ8_neg, castZ8_one]

theorem boostBiv_sq (i : Fin 3) : boostBiv i * boostBiv i = (1 : Mat8R) := by
  dsimp [boostBiv]
  rw [← castZ8_mul, boostBivZ_sq i, castZ8_one]

theorem spinBiv_isChiralBivector (k : Fin 3) :
    IsChiralBivector (Matrix.toLin' (spinBiv k)) := by
  change Matrix.toLin' (spinBiv k) ∘ₗ Matrix.toLin' (spinBiv k) = -LinearMap.id
  rw [← Matrix.toLin'_mul, spinBiv_sq k, map_neg, Matrix.toLin'_one]

theorem boostBiv_isKreinInvolution (i : Fin 3) :
    IsKreinInvolution (Matrix.toLin' (boostBiv i)) := by
  change Matrix.toLin' (boostBiv i) ∘ₗ Matrix.toLin' (boostBiv i) = LinearMap.id
  rw [← Matrix.toLin'_mul, boostBiv_sq i, Matrix.toLin'_one]

theorem gamma0123R_isChiralBivector :
    IsChiralBivector (Matrix.toLin' gamma0123R) := by
  change Matrix.toLin' gamma0123R ∘ₗ Matrix.toLin' gamma0123R = -LinearMap.id
  rw [← Matrix.toLin'_mul, gamma0123R_sq, map_neg, Matrix.toLin'_one]

theorem spinBiv_transpose (k : Fin 3) : (spinBiv k)ᵀ = -spinBiv k := by
  dsimp [spinBiv]
  rw [← castZ8_transpose, spinBivZ_transpose k, castZ8_neg]

theorem boostBiv_transpose (i : Fin 3) : (boostBiv i)ᵀ = boostBiv i := by
  dsimp [boostBiv]
  rw [← castZ8_transpose, boostBivZ_transpose i]

theorem gamma0123R_transpose : gamma0123Rᵀ = -gamma0123R := by
  dsimp [gamma0123R]
  rw [← castZ8_transpose, gamma0123Z_transpose, castZ8_neg]

theorem spinBiv_krein_skew (k : Fin 3) :
    (spinBiv k)ᵀ * gammaR 0 = -(gammaR 0 * spinBiv k) := by
  change (castZ8 (spinBivZ k))ᵀ * castZ8 gamma0Z = -(castZ8 gamma0Z * castZ8 (spinBivZ k))
  rw [← castZ8_transpose, ← castZ8_mul, spinBivZ_krein_skew k, castZ8_neg, castZ8_mul]

theorem boostBiv_krein_skew (i : Fin 3) :
    (boostBiv i)ᵀ * gammaR 0 = -(gammaR 0 * boostBiv i) := by
  change (castZ8 (boostBivZ i))ᵀ * castZ8 gamma0Z = -(castZ8 gamma0Z * castZ8 (boostBivZ i))
  rw [← castZ8_transpose, ← castZ8_mul, boostBivZ_krein_skew i, castZ8_neg, castZ8_mul]

theorem spinBiv_comm_quatPR (k j : Fin 3) :
    spinBiv k * quatPR j = quatPR j * spinBiv k := by
  dsimp [spinBiv, quatPR]
  rw [← castZ8_mul, ← castZ8_mul, spinBivZ_comm_quatPZ k j]

theorem boostBiv_comm_quatPR (i j : Fin 3) :
    boostBiv i * quatPR j = quatPR j * boostBiv i := by
  dsimp [boostBiv, quatPR]
  rw [← castZ8_mul, ← castZ8_mul, boostBivZ_comm_quatPZ i j]

theorem spinBiv_comm_gamma0123R (k : Fin 3) :
    spinBiv k * gamma0123R = gamma0123R * spinBiv k := by
  dsimp [spinBiv, gamma0123R]
  rw [← castZ8_mul, ← castZ8_mul, spinBivZ_comm_gamma0123Z k]

theorem boostBiv_comm_gamma0123R (i : Fin 3) :
    boostBiv i * gamma0123R = gamma0123R * boostBiv i := by
  dsimp [boostBiv, gamma0123R]
  rw [← castZ8_mul, ← castZ8_mul, boostBivZ_comm_gamma0123Z i]

private theorem spinBivZ_comm_01 :
    spinBivZ 0 * spinBivZ 1 - spinBivZ 1 * spinBivZ 0 = (2 : ℤ) • spinBivZ 2 := by decide

private theorem spinBivZ_comm_12 :
    spinBivZ 1 * spinBivZ 2 - spinBivZ 2 * spinBivZ 1 = (2 : ℤ) • spinBivZ 0 := by decide

private theorem spinBivZ_comm_20 :
    spinBivZ 2 * spinBivZ 0 - spinBivZ 0 * spinBivZ 2 = (2 : ℤ) • spinBivZ 1 := by decide

private theorem boostBivZ_comm_01 :
    boostBivZ 0 * boostBivZ 1 - boostBivZ 1 * boostBivZ 0 = (-2 : ℤ) • spinBivZ 2 := by decide

private theorem boostBivZ_comm_12 :
    boostBivZ 1 * boostBivZ 2 - boostBivZ 2 * boostBivZ 1 = (-2 : ℤ) • spinBivZ 0 := by decide

private theorem boostBivZ_comm_20 :
    boostBivZ 2 * boostBivZ 0 - boostBivZ 0 * boostBivZ 2 = (-2 : ℤ) • spinBivZ 1 := by decide

private theorem spinBivZ_comm_boostBivZ_01 :
    spinBivZ 0 * boostBivZ 1 - boostBivZ 1 * spinBivZ 0 = (2 : ℤ) • boostBivZ 2 := by decide

private theorem spinBivZ_comm_boostBivZ_12 :
    spinBivZ 1 * boostBivZ 2 - boostBivZ 2 * spinBivZ 1 = (2 : ℤ) • boostBivZ 0 := by decide

private theorem spinBivZ_comm_boostBivZ_20 :
    spinBivZ 2 * boostBivZ 0 - boostBivZ 0 * spinBivZ 2 = (2 : ℤ) • boostBivZ 1 := by decide

theorem spinBiv_comm_01 :
    spinBiv 0 * spinBiv 1 - spinBiv 1 * spinBiv 0 = (2 : ℝ) • spinBiv 2 := by
  dsimp [spinBiv]
  rw [← castZ8_mul, ← castZ8_mul, ← castZ8_sub, spinBivZ_comm_01, castZ8_zsmul]; norm_num

theorem spinBiv_comm_12 :
    spinBiv 1 * spinBiv 2 - spinBiv 2 * spinBiv 1 = (2 : ℝ) • spinBiv 0 := by
  dsimp [spinBiv]
  rw [← castZ8_mul, ← castZ8_mul, ← castZ8_sub, spinBivZ_comm_12, castZ8_zsmul]; norm_num

theorem spinBiv_comm_20 :
    spinBiv 2 * spinBiv 0 - spinBiv 0 * spinBiv 2 = (2 : ℝ) • spinBiv 1 := by
  dsimp [spinBiv]
  rw [← castZ8_mul, ← castZ8_mul, ← castZ8_sub, spinBivZ_comm_20, castZ8_zsmul]; norm_num

/-- Thomas–Wigner boost non-commutativity: `[K₀, K₁] = -2 • B₂`. -/
theorem boostBiv_comm_01 :
    boostBiv 0 * boostBiv 1 - boostBiv 1 * boostBiv 0 = (-2 : ℝ) • spinBiv 2 := by
  dsimp [boostBiv, spinBiv]
  rw [← castZ8_mul, ← castZ8_mul, ← castZ8_sub, boostBivZ_comm_01, castZ8_zsmul]; norm_num

theorem boostBiv_comm_12 :
    boostBiv 1 * boostBiv 2 - boostBiv 2 * boostBiv 1 = (-2 : ℝ) • spinBiv 0 := by
  dsimp [boostBiv, spinBiv]
  rw [← castZ8_mul, ← castZ8_mul, ← castZ8_sub, boostBivZ_comm_12, castZ8_zsmul]; norm_num

theorem boostBiv_comm_20 :
    boostBiv 2 * boostBiv 0 - boostBiv 0 * boostBiv 2 = (-2 : ℝ) • spinBiv 1 := by
  dsimp [boostBiv, spinBiv]
  rw [← castZ8_mul, ← castZ8_mul, ← castZ8_sub, boostBivZ_comm_20, castZ8_zsmul]; norm_num

theorem spinBiv_comm_boostBiv_01 :
    spinBiv 0 * boostBiv 1 - boostBiv 1 * spinBiv 0 = (2 : ℝ) • boostBiv 2 := by
  dsimp [spinBiv, boostBiv]
  rw [← castZ8_mul, ← castZ8_mul, ← castZ8_sub, spinBivZ_comm_boostBivZ_01, castZ8_zsmul]; norm_num

theorem spinBiv_comm_boostBiv_12 :
    spinBiv 1 * boostBiv 2 - boostBiv 2 * spinBiv 1 = (2 : ℝ) • boostBiv 0 := by
  dsimp [spinBiv, boostBiv]
  rw [← castZ8_mul, ← castZ8_mul, ← castZ8_sub, spinBivZ_comm_boostBivZ_12, castZ8_zsmul]; norm_num

theorem spinBiv_comm_boostBiv_20 :
    spinBiv 2 * boostBiv 0 - boostBiv 0 * spinBiv 2 = (2 : ℝ) • boostBiv 1 := by
  dsimp [spinBiv, boostBiv]
  rw [← castZ8_mul, ← castZ8_mul, ← castZ8_sub, spinBivZ_comm_boostBivZ_20, castZ8_zsmul]; norm_num

/-- Non-commutativity ground witness: orthogonal boosts do not commute. -/
theorem boostBiv_noncomm : boostBiv 0 * boostBiv 1 ≠ boostBiv 1 * boostBiv 0 := by
  intro h
  have hsub : boostBiv 0 * boostBiv 1 - boostBiv 1 * boostBiv 0 = 0 := sub_eq_zero.mpr h
  rw [boostBiv_comm_01] at hsub
  have hs := congrArg (fun M : Mat8R => M * spinBiv 2) hsub
  simp only [smul_mul_assoc, spinBiv_sq, Matrix.zero_mul, smul_neg] at hs
  have h00 := congrArg (fun M : Mat8R => M 0 0) hs
  norm_num at h00

/-! ## 3. Dirac–Hestenes Boost, Spin, and Yvon–Takabayasi Rotors -/

/-- Pure Lorentz boost rotor `exp(ζ K_i / 2) = cosh(ζ/2) I + sinh(ζ/2) K_i`. -/
def boostRotor (i : Fin 3) (ζ : ℝ) : Mat8R :=
  Real.cosh (ζ / 2) • (1 : Mat8R) + Real.sinh (ζ / 2) • boostBiv i

/-- Pure spatial spin rotor `exp(θ B_k / 2) = cos(θ/2) I + sin(θ/2) B_k`. -/
def spinRotor (k : Fin 3) (θ : ℝ) : Mat8R :=
  Real.cos (θ / 2) • (1 : Mat8R) + Real.sin (θ / 2) • spinBiv k

/-- Yvon–Takabayasi chiral phase rotor `exp(β I / 2) = cos(β/2) I + sin(β/2) Γ₀₁₂₃`. -/
def chiralRotor (β : ℝ) : Mat8R :=
  Real.cos (β / 2) • (1 : Mat8R) + Real.sin (β / 2) • gamma0123R

theorem boostRotor_zero (i : Fin 3) : boostRotor i 0 = 1 := by
  simp [boostRotor]

theorem spinRotor_zero (k : Fin 3) : spinRotor k 0 = 1 := by
  simp [spinRotor]

theorem chiralRotor_zero : chiralRotor 0 = 1 := by
  simp [chiralRotor]

theorem boostRotor_add (i : Fin 3) (ζ₁ ζ₂ : ℝ) :
    boostRotor i ζ₁ * boostRotor i ζ₂ = boostRotor i (ζ₁ + ζ₂) := by
  dsimp [boostRotor]
  have hB2 := boostBiv_sq i
  have h1 : (Real.cosh (ζ₁ / 2) • (1 : Mat8R) + Real.sinh (ζ₁ / 2) • boostBiv i) *
      (Real.cosh (ζ₂ / 2) • (1 : Mat8R) + Real.sinh (ζ₂ / 2) • boostBiv i) =
      (Real.cosh (ζ₁ / 2) * Real.cosh (ζ₂ / 2) + Real.sinh (ζ₁ / 2) * Real.sinh (ζ₂ / 2)) •
          (1 : Mat8R) +
        (Real.sinh (ζ₁ / 2) * Real.cosh (ζ₂ / 2) + Real.cosh (ζ₁ / 2) * Real.sinh (ζ₂ / 2)) •
          boostBiv i := by
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, Matrix.one_mul, Matrix.mul_one, hB2]
    ext a b
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [h1, add_div, ← Real.cosh_add, ← Real.sinh_add]

theorem spinRotor_add (k : Fin 3) (θ₁ θ₂ : ℝ) :
    spinRotor k θ₁ * spinRotor k θ₂ = spinRotor k (θ₁ + θ₂) := by
  dsimp [spinRotor]
  have hB2 := spinBiv_sq k
  have h1 : (Real.cos (θ₁ / 2) • (1 : Mat8R) + Real.sin (θ₁ / 2) • spinBiv k) *
      (Real.cos (θ₂ / 2) • (1 : Mat8R) + Real.sin (θ₂ / 2) • spinBiv k) =
      (Real.cos (θ₁ / 2) * Real.cos (θ₂ / 2) - Real.sin (θ₁ / 2) * Real.sin (θ₂ / 2)) •
          (1 : Mat8R) +
        (Real.sin (θ₁ / 2) * Real.cos (θ₂ / 2) + Real.cos (θ₁ / 2) * Real.sin (θ₂ / 2)) •
          spinBiv k := by
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, Matrix.one_mul, Matrix.mul_one, hB2]
    ext a b
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
    ring
  rw [h1, add_div, ← Real.cos_add, ← Real.sin_add]

theorem chiralRotor_add (β₁ β₂ : ℝ) :
    chiralRotor β₁ * chiralRotor β₂ = chiralRotor (β₁ + β₂) := by
  dsimp [chiralRotor]
  have h1 : (Real.cos (β₁ / 2) • (1 : Mat8R) + Real.sin (β₁ / 2) • gamma0123R) *
      (Real.cos (β₂ / 2) • (1 : Mat8R) + Real.sin (β₂ / 2) • gamma0123R) =
      (Real.cos (β₁ / 2) * Real.cos (β₂ / 2) - Real.sin (β₁ / 2) * Real.sin (β₂ / 2)) •
          (1 : Mat8R) +
        (Real.sin (β₁ / 2) * Real.cos (β₂ / 2) + Real.cos (β₁ / 2) * Real.sin (β₂ / 2)) •
          gamma0123R := by
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, Matrix.one_mul, Matrix.mul_one,
      gamma0123R_sq]
    ext a b
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
    ring
  rw [h1, add_div, ← Real.cos_add, ← Real.sin_add]

theorem boostRotor_mul_neg (i : Fin 3) (ζ : ℝ) :
    boostRotor i ζ * boostRotor i (-ζ) = 1 := by
  rw [boostRotor_add, add_neg_cancel, boostRotor_zero]

theorem spinRotor_mul_neg (k : Fin 3) (θ : ℝ) :
    spinRotor k θ * spinRotor k (-θ) = 1 := by
  rw [spinRotor_add, add_neg_cancel, spinRotor_zero]

theorem chiralRotor_mul_neg (β : ℝ) :
    chiralRotor β * chiralRotor (-β) = 1 := by
  rw [chiralRotor_add, add_neg_cancel, chiralRotor_zero]

/-- Lorentz boost rotor preserves the indefinite Krein form `Γ⁰`: `Bᵀ Γ⁰ B = Γ⁰`. -/
theorem boostRotor_krein_isometry (i : Fin 3) (ζ : ℝ) :
    (boostRotor i ζ)ᵀ * gammaR 0 * boostRotor i ζ = gammaR 0 := by
  have hskew : boostBiv i * gammaR 0 = -(gammaR 0 * boostBiv i) := by
    rw [← boostBiv_krein_skew i, boostBiv_transpose i]
  have hleft : boostRotor i ζ * gammaR 0 = gammaR 0 * boostRotor i (-ζ) := by
    dsimp [boostRotor]
    rw [neg_div, Real.cosh_neg, Real.sinh_neg, add_mul, mul_add,
      smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm,
      Matrix.one_mul, Matrix.mul_one, hskew, smul_neg, ← neg_smul]
  have hT : (boostRotor i ζ)ᵀ = boostRotor i ζ := by
    dsimp [boostRotor]
    rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul,
      Matrix.transpose_one, boostBiv_transpose i]
  rw [hT, hleft, Matrix.mul_assoc, boostRotor_add, neg_add_cancel, boostRotor_zero, Matrix.mul_one]

/-- Spatial spin rotor preserves the indefinite Krein form `Γ⁰`: `Rᵀ Γ⁰ R = Γ⁰`. -/
theorem spinRotor_krein_isometry (k : Fin 3) (θ : ℝ) :
    (spinRotor k θ)ᵀ * gammaR 0 * spinRotor k θ = gammaR 0 := by
  have hcomm : spinBiv k * gammaR 0 = gammaR 0 * spinBiv k := by
    have h := spinBiv_krein_skew k
    rw [spinBiv_transpose k, neg_mul] at h
    exact neg_inj.mp h
  have hT : (spinRotor k θ)ᵀ = spinRotor k (-θ) := by
    dsimp [spinRotor]
    rw [neg_div, Real.cos_neg, Real.sin_neg, Matrix.transpose_add,
      Matrix.transpose_smul, Matrix.transpose_smul, Matrix.transpose_one,
      spinBiv_transpose k, smul_neg, ← neg_smul]
  have hleft : spinRotor k (-θ) * gammaR 0 = gammaR 0 * spinRotor k (-θ) := by
    dsimp [spinRotor]
    rw [add_mul, mul_add, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm,
      Matrix.one_mul, Matrix.mul_one, hcomm]
  rw [hT, hleft, Matrix.mul_assoc, spinRotor_add, neg_add_cancel, spinRotor_zero, Matrix.mul_one]

/-- Yvon–Takabayasi chiral rotor rotates the Krein metric `Γ⁰` by angle `β` into
the pseudoscalar axis `Γ⁰ Γ₀₁₂₃`, separating scalar (`cos β`) from pseudoscalar
(`sin β`) condensates. -/
theorem chiralRotor_krein_bilinear (β : ℝ) :
    (chiralRotor β)ᵀ * gammaR 0 * chiralRotor β =
      Real.cos β • gammaR 0 + Real.sin β • (gammaR 0 * gamma0123R) := by
  have hanti : gamma0123R * gammaR 0 = -(gammaR 0 * gamma0123R) := by
    have h := gamma0123R_anticomm_gammaR 0
    exact eq_neg_of_add_eq_zero_left h
  have hT : (chiralRotor β)ᵀ = chiralRotor (-β) := by
    dsimp [chiralRotor]
    rw [neg_div, Real.cos_neg, Real.sin_neg, Matrix.transpose_add,
      Matrix.transpose_smul, Matrix.transpose_smul, Matrix.transpose_one,
      gamma0123R_transpose, smul_neg, ← neg_smul]
  have hleft : chiralRotor (-β) * gammaR 0 = gammaR 0 * chiralRotor β := by
    dsimp [chiralRotor]
    rw [neg_div, Real.cos_neg, Real.sin_neg, add_mul, mul_add,
      smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm,
      Matrix.one_mul, Matrix.mul_one, neg_smul, hanti, smul_neg, neg_neg]
  have hsq : chiralRotor β * chiralRotor β = Real.cos β • (1 : Mat8R) + Real.sin β • gamma0123R := by
    rw [chiralRotor_add]
    dsimp [chiralRotor]
    rw [show (β + β) / 2 = β by ring]
  rw [hT, hleft, Matrix.mul_assoc, hsq, mul_add, mul_smul_comm, mul_smul_comm, Matrix.mul_one]

/-- Pure Lorentz boost rotor transports the rest-frame timelike vector `Γ⁰`
into the boosted 4-velocity vector `cosh(ζ) Γ⁰ + sinh(ζ) Γ_{i+1}`. -/
theorem boostRotor_conj_gamma0 (i : Fin 3) (ζ : ℝ) :
    boostRotor i ζ * gammaR 0 * boostRotor i (-ζ) =
      Real.cosh ζ • gammaR 0 + Real.sinh ζ • gammaR i.succ := by
  have hskew : boostBiv i * gammaR 0 = -(gammaR 0 * boostBiv i) := by
    rw [← boostBiv_krein_skew i, boostBiv_transpose i]
  have hleft : boostRotor i ζ * gammaR 0 = gammaR 0 * boostRotor i (-ζ) := by
    dsimp [boostRotor]
    rw [neg_div, Real.cosh_neg, Real.sinh_neg, add_mul, mul_add,
      smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm,
      Matrix.one_mul, Matrix.mul_one, hskew, smul_neg, ← neg_smul]
  have hsq : boostRotor i (-ζ) * boostRotor i (-ζ) =
      Real.cosh ζ • (1 : Mat8R) - Real.sinh ζ • boostBiv i := by
    rw [boostRotor_add]
    dsimp [boostRotor]
    rw [show (-ζ + -ζ) / 2 = -ζ by ring, Real.cosh_neg, Real.sinh_neg, neg_smul, sub_eq_add_neg]
  have hgB : -(gammaR 0 * boostBiv i) = gammaR i.succ := by
    have hmul : boostBiv i * gammaR 0 = gammaR i.succ := by
      dsimp [boostBiv, gammaR]
      rw [← castZ8_mul, show gammaZ 0 = gamma0Z from rfl, boostBivZ_mul_gamma0Z i]
    rw [← hskew, hmul]
  rw [hleft, Matrix.mul_assoc, hsq, mul_sub, mul_smul_comm, mul_smul_comm,
    Matrix.mul_one, sub_eq_add_neg, ← smul_neg, hgB]

theorem boostRotor_comm_quatPR (i j : Fin 3) (ζ : ℝ) :
    boostRotor i ζ * quatPR j = quatPR j * boostRotor i ζ := by
  dsimp [boostRotor]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, Matrix.one_mul, Matrix.mul_one,
    boostBiv_comm_quatPR]

theorem spinRotor_comm_quatPR (k j : Fin 3) (θ : ℝ) :
    spinRotor k θ * quatPR j = quatPR j * spinRotor k θ := by
  dsimp [spinRotor]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, Matrix.one_mul, Matrix.mul_one,
    spinBiv_comm_quatPR]

theorem chiralRotor_comm_quatPR (j : Fin 3) (β : ℝ) :
    chiralRotor β * quatPR j = quatPR j * chiralRotor β := by
  dsimp [chiralRotor]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, Matrix.one_mul, Matrix.mul_one,
    gamma0123R_comm_quatPR]

end InfoGeometry.Canonical.RelativisticFMDCl13Rotors
