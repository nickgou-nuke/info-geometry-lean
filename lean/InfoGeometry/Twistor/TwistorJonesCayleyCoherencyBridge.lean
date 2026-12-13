/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.ChiralStokesPauliBasis
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-!
# Twistors vs. Circular-Polarized Jones Basis: Cayley Trade-Off and Coherency Bridge

Formalizes the finite-dimensional algebraic core distinguishing the 2-component Jones
polarization fiber (`ℂℙ¹` / `M₂(ℂ)`) from 4-component twistor incidence space (`ℂ²'²` / `ℂℙ³`):

1. **Jones `ℂℙ¹` fiber**:
   - Real Hadamard unitary `hadamardU = (1 / √2) • !![1, 1; 1, -1]` maps linear `sheetParity` (`σ_z`)
     to diagonal-linear `sheetFlip` (`σ_x`), NOT circular `sheetPhase` (`σ_y`).
   - Complex circular Cayley unitary `circularCayleyU = (1 / √2) • !![1, 1; I, -I]` diagonalizes
     circular helicity `sheetPhase` (`U_c† σ_y U_c = σ_z`) while scrambling linear birefringence
     `sheetParity` into off-diagonal `sheetFlip` (`U_c† σ_z U_c = σ_x`), forced by `σ_z σ_y = -σ_y σ_z`.
2. **Twistor `ℂ²'²` incidence vs. helicity-diagonal Cayley trade-off**:
   - `sigmaInc` (`[[0, I₂], [I₂, 0]]`) vs. `sigmaDiag` (`[[I₂, 0], [0, -I₂]]`) via
     `twistorCayleyU = (1 / √2) • [[I₂, I₂], [I₂, -I₂]]`.
   - `twistorCayleyU` diagonalizes `sigmaInc` into `sigmaDiag`, while simultaneously scrambling the
     block-diagonal `infinityTwistor` `I_{αβ}` (`[[0, 0], [0, ε]]`) into all four `2 × 2` blocks;
     meanwhile `sigmaInc` and `infinityTwistor` do not commute.
3. **Single-twistor null momentum vs. two-twistor `I_{αβ}` mass scale**:
   - Single-twistor momentum `P_{AA'} = π_{A'} π̄_A` is rank-≤1 null (`det P = 0`).
   - Single-twistor Hermitian pairing equals the incidence helicity form `Z† sigmaInc Z`, and
     matches `sigmaDiag` in the Cayley-rotated basis.
   - Two-twistor infinity-twistor pairing `I_{αβ} Z₁^α Z₂^β` scales with conformal weight `(1, 1)`
     and realizes a nonzero mass-scale witness.
4. **Projective degree-`(0,0)` para-Kähler 2-form vs. weight-`(1,1)` non-descent**:
   - Flat `dZ₁ · dW₂ - dZ₂ · dW₁` scales with weight `(1, 1)` under `(Z, W) ↦ (λZ, νW)` and fails
     to annihilate radial Euler vectors `(Z, 0)` and `(0, W)`.
   - Logarithmic para-Kähler 2-form `(dZ₁·dW₂ - dZ₂·dW₁)/(Z·W) - ((W·dZ₁)(Z·dW₂) - (W·dZ₂)(Z·dW₁))/(Z·W)²`
     is strictly scale-invariant of bidegree `(0, 0)` on `Z·W ≠ 0`, skew-symmetric, and horizontal
     (annihilates both radial Euler vectors).
5. **Basis-free coherency matrix, Fierz defect, and commutant-vs-CCR obstruction**:
   - `ρ = (1/2)(S₀ I + S·σ)` satisfies `4 det ρ = S₀² - ‖S‖²`, quadratic Cayley-Hamilton Fierz
     identity `ρ² - S₀ ρ = -(det ρ) I`, pure-state criterion `ρ² = S₀ ρ ↔ S₀² = ‖S‖²`, and
     Mueller-Jones congruence `det(M ρ M†) = det(M) star(det(M)) det(ρ)`.
   - Commuting Tomita-Takesaki modular duals (`[z, w] = 0`) cannot coincide with non-commuting
     Palatial CCR operators (`[z, w] = ℏ` with `ℏ ≠ 0`).

## Scope & Open Debt Boundary (`[bucket_3_open_debt]`)
- `[bucket_3_open_debt]`: Global twistor sheaf cohomology `H¹(ℙ𝕋⁺, 𝒪(-2s - 2))` vs. Liouville
  constancy `𝒪(ℂℙ³) = ℂ`, and curved-spacetime Penrose-Witten-LeBrun ambitwistor integrability
  (`α`- or `β`-plane Frobenius obstruction when both Weyl curvatures `Ψ_{ABCD}, Ψ̃_{A'B'C'D'} ≠ 0`)
  lie outside this finite-matrix algebraic module.
-/

noncomputable section

namespace InfoGeometry.Twistor.TwistorJonesCayleyCoherencyBridge

open InfoGeometry.Canonical.ChiralStokesPauliBasis
open Matrix

private lemma inv_sqrt2_real_sq : (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) := by
  rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private lemma inv_sqrt2_sq : ((1 / (Real.sqrt 2 : ℂ)) ^ 2) = (1 / 2 : ℂ) := by
  have h := congrArg (fun r : ℝ => (r : ℂ)) inv_sqrt2_real_sq
  push_cast at h
  exact h

private lemma inv_sqrt2_mul_self :
    (1 / (Real.sqrt 2 : ℂ)) * (1 / (Real.sqrt 2 : ℂ)) = (1 / 2 : ℂ) := by
  rw [← sq]
  exact inv_sqrt2_sq

private lemma star_inv_sqrt2 : star (1 / (Real.sqrt 2 : ℂ)) = (1 / (Real.sqrt 2 : ℂ)) := by
  have hreal : (1 / (Real.sqrt 2 : ℂ)) = (((1 / Real.sqrt 2 : ℝ) : ℂ)) := by push_cast; rfl
  rw [hreal, Complex.star_def, Complex.conj_ofReal]

/-! ## Section 1: Jones `ℂℙ¹` Fiber — Real Hadamard vs. Complex Circular Cayley -/

/-- Inverse `1 / √2` as a complex scalar. -/
def invSqrt2 : ℂ := 1 / (Real.sqrt 2 : ℂ)

private lemma invSqrt2_sq : invSqrt2 ^ 2 = (1 / 2 : ℂ) :=
  inv_sqrt2_sq

private lemma i_sq : Complex.I ^ 2 = (-1 : ℂ) := by
  rw [sq, Complex.I_mul_I]

private lemma star_invSqrt2 : star invSqrt2 = invSqrt2 :=
  star_inv_sqrt2

/-- Real Hadamard unitary `U = (1 / √2) [[1, 1], [1, -1]]` rotating horizontal/vertical
linear polarization to `±45°` diagonal polarization (`σ_z ↔ σ_x`). -/
def hadamardU : SheetMatrix :=
  !![invSqrt2, invSqrt2; invSqrt2, -invSqrt2]

/-- Complex circular Cayley unitary `U_c = (1 / √2) [[1, 1], [i, -i]]` rotating linear
polarization to the circular `{|R⟩, |L⟩}` eigenbasis (`U_c† σ_y U_c = σ_z`). -/
def circularCayleyU : SheetMatrix :=
  !![invSqrt2, invSqrt2; invSqrt2 * Complex.I, -(invSqrt2 * Complex.I)]

private lemma hadamardU_conjTranspose : hadamardU.conjTranspose = hadamardU := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hadamardU, Matrix.conjTranspose_apply, star_invSqrt2]

private lemma circularCayleyU_conjTranspose :
    circularCayleyU.conjTranspose =
      !![invSqrt2, -(invSqrt2 * Complex.I); invSqrt2, invSqrt2 * Complex.I] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [circularCayleyU, Matrix.conjTranspose_apply, star_invSqrt2]

private lemma mat2_mul_entries (A B : SheetMatrix) :
    A * B = !![A 0 0 * B 0 0 + A 0 1 * B 1 0, A 0 0 * B 0 1 + A 0 1 * B 1 1;
               A 1 0 * B 0 0 + A 1 1 * B 1 0, A 1 0 * B 0 1 + A 1 1 * B 1 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- `hadamardU` is unitary (`U† U = I`). -/
theorem hadamardU_unitary : hadamardU.conjTranspose * hadamardU = sheetIdentity := by
  rw [hadamardU_conjTranspose, mat2_mul_entries]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hadamardU, sheetIdentity] <;>
    (ring_nf; simp only [invSqrt2_sq]; norm_num)

/-- `circularCayleyU` is left-unitary (`U_c† U_c = I`). -/
theorem circularCayleyU_unitary_left :
    circularCayleyU.conjTranspose * circularCayleyU = sheetIdentity := by
  rw [circularCayleyU_conjTranspose, mat2_mul_entries]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [circularCayleyU, sheetIdentity] <;>
    (ring_nf; simp only [invSqrt2_sq, i_sq]; norm_num)

/-- `circularCayleyU` is right-unitary (`U_c U_c† = I`). -/
theorem circularCayleyU_unitary_right :
    circularCayleyU * circularCayleyU.conjTranspose = sheetIdentity := by
  rw [circularCayleyU_conjTranspose, mat2_mul_entries]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [circularCayleyU, sheetIdentity] <;>
    (ring_nf; simp only [invSqrt2_sq, i_sq]; norm_num)

/-- Linear birefringence `σ_z` (`sheetParity`) and circular helicity `σ_y` (`sheetPhase`)
strictly anticommute: `σ_z σ_y = - σ_y σ_z`. -/
theorem sheetParity_anticommute_sheetPhase :
    sheetParity * sheetPhase = -(sheetPhase * sheetParity) := by
  rw [mat2_mul_entries, mat2_mul_entries]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sheetParity, sheetPhase]

/-- Real Hadamard conjugation maps linear birefringence `σ_z` to `±45°` linear `σ_x`,
NOT circular `σ_y`. -/
theorem hadamard_conj_parity_eq_flip :
    hadamardU.conjTranspose * sheetParity * hadamardU = sheetFlip := by
  rw [hadamardU_conjTranspose, mat2_mul_entries, mat2_mul_entries]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hadamardU, sheetParity, sheetFlip] <;>
    (ring_nf; simp only [invSqrt2_sq]; norm_num)

/-- Real Hadamard conjugation preserves circular helicity up to sign inversion (`U† σ_y U = -σ_y`). -/
theorem hadamard_conj_phase_eq_neg_phase :
    hadamardU.conjTranspose * sheetPhase * hadamardU = -sheetPhase := by
  rw [hadamardU_conjTranspose, mat2_mul_entries, mat2_mul_entries]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hadamardU, sheetPhase] <;>
    (ring_nf; simp only [invSqrt2_sq]; ring)

/-- Complex circular Cayley conjugation diagonalizes circular helicity `σ_y` into `σ_z`. -/
theorem circularCayley_conj_phase_eq_parity :
    circularCayleyU.conjTranspose * sheetPhase * circularCayleyU = sheetParity := by
  rw [circularCayleyU_conjTranspose, mat2_mul_entries, mat2_mul_entries]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [circularCayleyU, sheetPhase, sheetParity]
  · ring_nf; simp only [invSqrt2_sq]; norm_num
  · ring_nf
  · ring_nf
  · ring_nf; simp only [invSqrt2_sq]; norm_num

/-- Under the circular Cayley rotation, linear birefringence `σ_z` becomes off-diagonal
(`σ_x`), forcing circular eigenmodes `{|R⟩, |L⟩}` to mix whenever linear birefringence acts. -/
theorem circularCayley_conj_parity_eq_flip :
    circularCayleyU.conjTranspose * sheetParity * circularCayleyU = sheetFlip := by
  rw [circularCayleyU_conjTranspose, mat2_mul_entries, mat2_mul_entries]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [circularCayleyU, sheetParity, sheetFlip] <;>
    (ring_nf; simp only [invSqrt2_sq, i_sq]; norm_num)

/-! ## Section 2: Twistor `ℂ²'²` Incidence vs. Helicity-Diagonal Cayley Trade-Off -/

/-- `4 × 4` complex matrix type for twistor `ℂ²'²` operators. -/
abbrev Mat4C := Matrix (Fin 4) (Fin 4) ℂ

private lemma mat4_mul_apply (A B : Mat4C) (i j : Fin 4) :
    (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j + A i 3 * B 3 j := by
  simp [Matrix.mul_apply, Fin.sum_univ_four]

/-- Off-diagonal twistor Hermitian signature `Σ_inc = [[0, I₂], [I₂, 0]]` in the spacetime
incidence basis `Z^α = (ω^A, π_{A'})`. -/
def sigmaInc : Mat4C :=
  !![0, 0, 1, 0;
     0, 0, 0, 1;
     1, 0, 0, 0;
     0, 1, 0, 0]

/-- Diagonalized twistor signature `Σ_diag = [[I₂, 0], [0, -I₂]]` separating `ℙ𝕋⁺` and `ℙ𝕋⁻`. -/
def sigmaDiag : Mat4C :=
  !![1, 0, 0, 0;
     0, 1, 0, 0;
     0, 0, -1, 0;
     0, 0, 0, -1]

/-- Twistor block-Cayley unitary `U_T = (1 / √2) [[I₂, I₂], [I₂, -I₂]]` rotating between
incidence coordinates and `Σ_diag` coordinates. -/
def twistorCayleyU : Mat4C :=
  !![invSqrt2, 0, invSqrt2, 0;
     0, invSqrt2, 0, invSqrt2;
     invSqrt2, 0, -invSqrt2, 0;
     0, invSqrt2, 0, -invSqrt2]

/-- Infinity twistor `I_{αβ} = [[0, 0], [0, ε]]` breaking conformal symmetry to Poincaré mass. -/
def infinityTwistor : Mat4C :=
  !![0, 0, 0, 0;
     0, 0, 0, 0;
     0, 0, 0, 1;
     0, 0, -1, 0]

private lemma twistorCayleyU_conjTranspose : twistorCayleyU.conjTranspose = twistorCayleyU := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [twistorCayleyU, Matrix.conjTranspose_apply, star_invSqrt2]

/-- `twistorCayleyU` is Hermitian-involutive (`U_T† U_T = I₄`). -/
theorem twistorCayleyU_unitary :
    twistorCayleyU.conjTranspose * twistorCayleyU = (1 : Mat4C) := by
  rw [twistorCayleyU_conjTranspose]
  ext i j
  rw [mat4_mul_apply]
  fin_cases i <;> fin_cases j <;>
    simp [twistorCayleyU] <;>
    (ring_nf; simp only [invSqrt2_sq]; norm_num)

/-- Cayley rotation diagonalizes the off-diagonal incidence signature into `Σ_diag`. -/
theorem twistorCayley_diagonalizes_sigmaInc :
    twistorCayleyU.conjTranspose * sigmaInc * twistorCayleyU = sigmaDiag := by
  rw [twistorCayleyU_conjTranspose]
  ext i j
  rw [mat4_mul_apply]
  simp only [mat4_mul_apply]
  fin_cases i <;> fin_cases j <;>
    simp [twistorCayleyU, sigmaInc, sigmaDiag] <;>
    (ring_nf; simp only [invSqrt2_sq]; norm_num)

/-- Converse trade-off: the same Cayley rotation sends `Σ_diag` back to off-diagonal `Σ_inc`. -/
theorem twistorCayley_scrambles_sigmaDiag :
    twistorCayleyU.conjTranspose * sigmaDiag * twistorCayleyU = sigmaInc := by
  rw [twistorCayleyU_conjTranspose]
  ext i j
  rw [mat4_mul_apply]
  simp only [mat4_mul_apply]
  fin_cases i <;> fin_cases j <;>
    simp [twistorCayleyU, sigmaDiag, sigmaInc] <;>
    (ring_nf; simp only [invSqrt2_sq]; norm_num)

/-- In the incidence basis, `infinityTwistor` is strictly supported in the lower-right `π`-block
(`ω`-row `0` is identically zero), whereas `twistorCayleyU` scrambles it into non-zero off-block
entries (such as `(0, 1) ↦ 1/2`). -/
theorem infinityTwistor_scrambled_by_cayley :
    infinityTwistor 0 1 = 0 ∧
      (twistorCayleyU.conjTranspose * infinityTwistor * twistorCayleyU) 0 1 = (1 / 2 : ℂ) := by
  constructor
  · simp [infinityTwistor]
  · rw [twistorCayleyU_conjTranspose, mat4_mul_apply]
    simp [mat4_mul_apply, twistorCayleyU, infinityTwistor]
    ring_nf
    simp only [invSqrt2_sq]

/-- In the incidence basis, `sigmaInc` and `infinityTwistor` do not commute. -/
theorem sigmaInc_not_commute_infinityTwistor :
    sigmaInc * infinityTwistor ≠ infinityTwistor * sigmaInc := by
  intro h
  have h03 := congrArg (fun M : Mat4C => M 0 3) h
  rw [mat4_mul_apply, mat4_mul_apply] at h03
  simp [sigmaInc, infinityTwistor] at h03

/-! ## Section 3: Single-Twistor Null Momentum vs. Two-Twistor `I_{αβ}` Mass Scale -/

/-- Two-component Weyl spinor `ℂ²`. -/
abbrev Vec2C := Fin 2 → ℂ

/-- Four-component twistor `ℂ⁴`. -/
abbrev Twistor4C := Fin 4 → ℂ

/-- Single-twistor null momentum matrix `P_{AA'} = π_{A'} π̄_A`. -/
def nullMomentum (π : Vec2C) : SheetMatrix :=
  Matrix.of fun i j => π i * star (π j)

/-- Every single-twistor momentum matrix is rank-≤1 null (`det P = 0`, massless `P_a P^a = 0`). -/
theorem det_nullMomentum_zero (π : Vec2C) : (nullMomentum π).det = 0 := by
  rw [Matrix.det_fin_two]
  simp [nullMomentum]
  ring

/-- Single-twistor conformal helicity pairing `Z^α Z̄_α = ω^A π̄_A + π_{A'} ω̄^{A'}`. -/
def twistorHelicity (ω π : Vec2C) : ℂ :=
  ω 0 * star (π 0) + ω 1 * star (π 1) + π 0 * star (ω 0) + π 1 * star (ω 1)

/-- Pack two Weyl spinors `(ω, π)` into a 4-twistor `Z = (ω⁰, ω¹, π₀, π₁)`. -/
def twistorVec (ω π : Vec2C) : Twistor4C :=
  ![ω 0, ω 1, π 0, π 1]

/-- The Hermitian pairing `Z† Σ_inc Z` equals the twistor helicity form `ω·π̄ + π·ω̄`. -/
theorem twistorHelicity_eq_incidence (ω π : Vec2C) :
    twistorHelicity ω π =
      ∑ i : Fin 4, star (twistorVec ω π i) * (sigmaInc *ᵥ twistorVec ω π) i := by
  simp [Fin.sum_univ_four, twistorHelicity, twistorVec, sigmaInc, Matrix.mulVec, dotProduct]
  ring

/-- Two-twistor Poincaré-breaking pairing `I_{αβ} Z₁^α Z₂^β = π₁₀ π₂₁ - π₁₁ π₂₀`. -/
def infTwistorPairing (Z₁ Z₂ : Twistor4C) : ℂ :=
  ∑ i : Fin 4, Z₁ i * (infinityTwistor *ᵥ Z₂) i

/-- Explicit coordinate formula for `infTwistorPairing`. -/
theorem infTwistorPairing_apply (Z₁ Z₂ : Twistor4C) :
    infTwistorPairing Z₁ Z₂ = Z₁ 2 * Z₂ 3 - Z₁ 3 * Z₂ 2 := by
  simp [infTwistorPairing, Fin.sum_univ_four, infinityTwistor, Matrix.mulVec, dotProduct]
  ring

/-- `infTwistorPairing` is non-invariant under conformal rescaling (`weight (1, 1)`), enabling
a genuine mass scale `m² = 2 |I_{αβ} Z₁^α Z₂^β|²`. -/
theorem infTwistorPairing_scale (lam mu : ℂ) (Z₁ Z₂ : Twistor4C) :
    infTwistorPairing (lam • Z₁) (mu • Z₂) = (lam * mu) * infTwistorPairing Z₁ Z₂ := by
  simp only [infTwistorPairing_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Non-zero mass witness: two twistors with linearly independent `π`-spinors realize
`I_{αβ} Z₁^α Z₂^β = 1 ≠ 0`. -/
theorem infTwistorPairing_nonzero_witness :
    ∃ Z₁ Z₂ : Twistor4C, infTwistorPairing Z₁ Z₂ = 1 ∧ infTwistorPairing Z₁ Z₂ ≠ 0 := by
  refine ⟨![0, 0, 1, 0], ![0, 0, 0, 1], ?_, ?_⟩
  · simp [infTwistorPairing_apply]
  · simp [infTwistorPairing_apply]

/-! ## Section 4: Projective Degree-`(0,0)` Para-Kähler 2-Form vs. Weight-`(1,1)` Non-Descent -/

/-- Canonical bilinear pairing `u · v = ∑ α, u^α v_α` between `T` and `T*`. -/
def twistorDot (u v : Twistor4C) : ℂ :=
  ∑ i : Fin 4, u i * v i

private lemma twistorDot_smul_left (lam : ℂ) (u v : Twistor4C) :
    twistorDot (lam • u) v = lam * twistorDot u v := by
  simp [twistorDot, Finset.mul_sum, mul_assoc]

private lemma twistorDot_smul_right (nu : ℂ) (u v : Twistor4C) :
    twistorDot u (nu • v) = nu * twistorDot u v := by
  simp only [twistorDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma twistorDot_comm (u v : Twistor4C) : twistorDot u v = twistorDot v u := by
  simp [twistorDot, mul_comm]

/-- Flat symplectic 2-form `Ω = dZ^α ∧ dW_α` on non-projective `𝕋 × 𝕋*` evaluated on tangent pairs. -/
def flatTwoForm (dZ₁ dW₁ dZ₂ dW₂ : Twistor4C) : ℂ :=
  twistorDot dZ₁ dW₂ - twistorDot dZ₂ dW₁

/-- Projective logarithmic para-Kähler 2-form
`ω_para = ∂_Z ∂_W log(Z·W) = (dZ∧dW)/(Z·W) - ((W·dZ)∧(Z·dW))/(Z·W)²`. -/
def paraKahlerTwoForm (Z W dZ₁ dW₁ dZ₂ dW₂ : Twistor4C) : ℂ :=
  (twistorDot dZ₁ dW₂ - twistorDot dZ₂ dW₁) / twistorDot Z W -
    (twistorDot W dZ₁ * twistorDot Z dW₂ - twistorDot W dZ₂ * twistorDot Z dW₁) /
      (twistorDot Z W) ^ 2

/-- Flat `dZ ∧ dW` transforms with conformal weight `(1, 1)` under `(Z, W) ↦ (λZ, νW)` and
therefore does NOT descend to projective space `ℙ𝕋 × ℙ𝕋*`. -/
theorem flatTwoForm_weight_one_one (lam nu : ℂ) (dZ₁ dW₁ dZ₂ dW₂ : Twistor4C) :
    flatTwoForm (lam • dZ₁) (nu • dW₁) (lam • dZ₂) (nu • dW₂) =
      (lam * nu) * flatTwoForm dZ₁ dW₁ dZ₂ dW₂ := by
  simp only [flatTwoForm, twistorDot_smul_left, twistorDot_smul_right]
  ring

/-- `flatTwoForm` fails horizontality along the radial Euler vector `(Z, 0)` whenever `Z · dW ≠ 0`. -/
theorem flatTwoForm_not_horizontal (Z dZ dW : Twistor4C) (h : twistorDot Z dW ≠ 0) :
    flatTwoForm Z 0 dZ dW ≠ 0 := by
  have hzero : twistorDot dZ (0 : Twistor4C) = 0 := by simp [twistorDot]
  rw [flatTwoForm, hzero, sub_zero]
  exact h

/-- On the complement `Z · W ≠ 0`, `paraKahlerTwoForm` is strictly scale-invariant of
projective bidegree `(0, 0)`. -/
theorem paraKahlerTwoForm_bidegree_zero_zero
    {Z W dZ₁ dW₁ dZ₂ dW₂ : Twistor4C} {lam nu : ℂ}
    (hZW : twistorDot Z W ≠ 0) (hlam : lam ≠ 0) (hnu : nu ≠ 0) :
    paraKahlerTwoForm (lam • Z) (nu • W) (lam • dZ₁) (nu • dW₁) (lam • dZ₂) (nu • dW₂) =
      paraKahlerTwoForm Z W dZ₁ dW₁ dZ₂ dW₂ := by
  simp only [paraKahlerTwoForm, twistorDot_smul_left, twistorDot_smul_right]
  have hprod : lam * nu ≠ 0 := mul_ne_zero hlam hnu
  field_simp [hZW, hlam, hnu, hprod]

/-- `paraKahlerTwoForm` is alternating (skew-symmetric) on tangent pairs. -/
theorem paraKahlerTwoForm_skew (Z W dZ₁ dW₁ dZ₂ dW₂ : Twistor4C) :
    paraKahlerTwoForm Z W dZ₂ dW₂ dZ₁ dW₁ = -paraKahlerTwoForm Z W dZ₁ dW₁ dZ₂ dW₂ := by
  simp only [paraKahlerTwoForm]
  ring

/-- `paraKahlerTwoForm` annihilates the first projective Euler vector `(Z, 0)`. -/
theorem paraKahlerTwoForm_euler_Z {Z W dZ₂ dW₂ : Twistor4C} (hZW : twistorDot Z W ≠ 0) :
    paraKahlerTwoForm Z W Z 0 dZ₂ dW₂ = 0 := by
  simp only [paraKahlerTwoForm, twistorDot_comm W Z]
  have hzero : twistorDot dZ₂ (0 : Twistor4C) = 0 := by simp [twistorDot]
  have hzero2 : twistorDot Z (0 : Twistor4C) = 0 := by simp [twistorDot]
  rw [hzero, hzero2]
  field_simp [hZW]
  ring

/-- `paraKahlerTwoForm` annihilates the second projective Euler vector `(0, W)`. -/
theorem paraKahlerTwoForm_euler_W {Z W dZ₂ dW₂ : Twistor4C} (hZW : twistorDot Z W ≠ 0) :
    paraKahlerTwoForm Z W 0 W dZ₂ dW₂ = 0 := by
  simp only [paraKahlerTwoForm, twistorDot_comm W dZ₂]
  have hzero1 : twistorDot (0 : Twistor4C) dW₂ = 0 := by simp [twistorDot]
  have hzero2 : twistorDot W (0 : Twistor4C) = 0 := by simp [twistorDot]
  rw [hzero1, hzero2]
  field_simp [hZW]
  ring

/-! ## Section 5: Coherency Matrix, Fierz Defect, and Commutant-vs-CCR Obstruction -/

/-- Stokes-Pauli coherency matrix `ρ = (1/2) (S₀ I + S₁ σ_x + S₂ σ_y + S₃ σ_z)`. -/
def coherency (s0 s1 s2 s3 : ℝ) : SheetMatrix :=
  ((1 / 2 : ℂ)) •
    ((s0 : ℂ) • sheetIdentity + (s1 : ℂ) • sheetFlip +
      (s2 : ℂ) • sheetPhase + (s3 : ℂ) • sheetParity)

/-- Fierz depolarization defect identity: `4 det(ρ) = S₀² - (S₁² + S₂² + S₃²)`. -/
theorem det_coherency (s0 s1 s2 s3 : ℝ) :
    4 * (coherency s0 s1 s2 s3).det = ((s0 ^ 2 - (s1 ^ 2 + s2 ^ 2 + s3 ^ 2) : ℝ) : ℂ) := by
  rw [Matrix.det_fin_two]
  simp only [coherency, sheetIdentity, sheetFlip, sheetPhase, sheetParity,
    Matrix.smul_apply, Matrix.add_apply, Matrix.of_apply, smul_eq_mul,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  ring_nf
  simp only [i_sq]
  ring

/-- Quadratic Cayley-Hamilton / Fierz identity: `ρ² - S₀ ρ = -(det ρ) I₂`. -/
theorem coherency_cayley_hamilton_fierz (s0 s1 s2 s3 : ℝ) :
    coherency s0 s1 s2 s3 * coherency s0 s1 s2 s3 - (s0 : ℂ) • coherency s0 s1 s2 s3 =
      -((coherency s0 s1 s2 s3).det) • sheetIdentity := by
  rw [mat2_mul_entries, Matrix.det_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [coherency, sheetIdentity, sheetFlip, sheetPhase, sheetParity] <;>
    ring_nf

/-- Pure-state Fierz equivalence: `ρ² = S₀ ρ ↔ S₀² = S₁² + S₂² + S₃²`. -/
theorem coherency_pure_fierz_iff (s0 s1 s2 s3 : ℝ) :
    coherency s0 s1 s2 s3 * coherency s0 s1 s2 s3 = (s0 : ℂ) • coherency s0 s1 s2 s3 ↔
      s0 ^ 2 = s1 ^ 2 + s2 ^ 2 + s3 ^ 2 := by
  have hch := coherency_cayley_hamilton_fierz s0 s1 s2 s3
  have hdet := det_coherency s0 s1 s2 s3
  constructor
  · intro hsq
    have hzero : -((coherency s0 s1 s2 s3).det) • sheetIdentity = 0 := by
      rw [← hch, hsq, sub_self]
    have h00 := congrArg (fun M : SheetMatrix => M 0 0) hzero
    simp only [Matrix.smul_apply, smul_eq_mul, sheetIdentity,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.zero_apply,
      mul_one, neg_eq_zero] at h00
    have h4 : (4 : ℂ) * (coherency s0 s1 s2 s3).det = 0 := by rw [h00, mul_zero]
    rw [hdet] at h4
    have hr : s0 ^ 2 - (s1 ^ 2 + s2 ^ 2 + s3 ^ 2) = 0 := Complex.ofReal_eq_zero.mp h4
    linarith
  · intro hnorm
    have h4 : (4 : ℂ) * (coherency s0 s1 s2 s3).det = 0 := by
      rw [hdet, hnorm, sub_self, Complex.ofReal_zero]
    have hdet0 : (coherency s0 s1 s2 s3).det = 0 := by
      exact mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) (by rw [h4, mul_zero])
    rw [hdet0, neg_zero, zero_smul, sub_eq_zero] at hch
    exact hch

/-- Basis-free Mueller-Jones determinant law: `det(M ρ M†) = det(M) · star(det M) · det(ρ)`. -/
theorem mueller_jones_det_scaling (M ρ : SheetMatrix) :
    (M * ρ * M.conjTranspose).det = M.det * star M.det * ρ.det := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose]
  ring

/-- Commutant-vs-CCR algebraic obstruction: commuting Tomita-Takesaki dual observables
(`[z, w] = 0`) cannot satisfy a non-zero Palatial CCR commutator (`[z, w] = ℏ ≠ 0`). -/
theorem commutant_vs_ccr_incompatible {R : Type*} [Ring R] {z w hbar : R}
    (hh : hbar ≠ 0) (hcomm : z * w = w * z) (hccr : z * w - w * z = hbar) : False := by
  rw [hcomm, sub_self] at hccr
  exact hh hccr.symm

end InfoGeometry.Twistor.TwistorJonesCayleyCoherencyBridge
