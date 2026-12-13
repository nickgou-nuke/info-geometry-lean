/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Tactic
import InfoGeometry.Canonical.RelativisticFMD5Graded
import InfoGeometry.Canonical.RealPauliPfaffianKernel

set_option autoImplicit false

/-!
# Real Pauli Pfaffian, Bicomplex Involution, and Dimension Arithmetic

This module locks down finite real lightcone–Pfaffian formulas and a finite block involution:

1. **`M₄(ℝ)` Realified Hermitian Spin-Tensor vs. Skew-Plücker Matrix `Ã(x) = Ω X_real(x)`:**
   * `X_real(x)` is symmetric (`X_realᵀ = X_real`) and does **not** square to `η(x,x) I₄` (Jordan
     carrier, not a Clifford `1`-vector: at null `x = (1, 0, 0, 1)`, `(X_real x * X_real x) 0 0 = 4`).
   * Left-multiplying uniformly by `Ω = diag(ε, ε)` produces the strictly skew-symmetric
     Plücker matrix `aTilde x = Ω * X_real x` (`aTildeᵀ = -aTilde`) whose Pfaffian recovers
     `η(x, x) = x⁺ x⁻ - (x¹)² - (x²)²`, whereas flipping the lower-left block (`aBroken`) breaks
     skew-symmetry.
   * Conditional congruence compatibility for a real matrix `G` commuting with `Ω`, plus
     concrete `z`-boost Pfaffian invariance. This file does not construct an
     `SL(2,ℂ) → GL(4,ℝ)` realification map.
2. **Finite `M₈(ℝ)` involution `η_twist = ε_tube ⊗ J_spin`:**
   * The chosen sign gives complementary idempotents and the exact block actions
     `X - ΩY` and `X + ΩY`. This file does not identify those blocks with twistor
     half-spaces, tube domains, or Robinson handedness.
3. **Coordinate-action distinctions and dimension arithmetic:**
   * Explicit parity, conjugation, and CPT coordinate-pair maps are defined;
     parity preserves the future timelike cone and the latter two switch future/past
     timelike cones. These are coordinate-level results, not full spinor or twistor actions.
     The theorem `8^A = 2^(A - 1) * (2 * 4^A)` is arithmetic only; no multiparticle
     carrier dimensions are constructed.
-/

noncomputable section

namespace InfoGeometry.Canonical.RealBicomplexTwistedTubeKrein

open Matrix
open InfoGeometry.Canonical.RelativisticFMD5Graded
open InfoGeometry.Canonical.RealPauliPfaffianKernel

/-! ## 1. `M₄(ℝ)` Realified Spin-Tensor, Non-Squaring Counterexample, & Skew-Plücker `aTilde` -/

@[reducible] def Mat4R := Matrix (Fin 4) (Fin 4) ℝ

/-- Matrix units witnessing that the concrete real matrix carrier is noncommutative. -/
private def unit01 : Mat4R := !![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]
private def unit10 : Mat4R := !![0, 0, 0, 0; 1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]

/-- Concrete noncommutativity witness in `Matrix (Fin 4) (Fin 4) ℝ`. -/
theorem mat4R_noncommutative_witness :
    ∃ A B : Matrix (Fin 4) (Fin 4) ℝ, A * B ≠ B * A := by
  refine ⟨unit01, unit10, ?_⟩
  intro h
  have h00 := congrArg (fun M : Mat4R => M 0 0) h
  norm_num [unit01, unit10, Matrix.mul_apply, Fin.sum_univ_four] at h00

/-- Carrier-matched noncommutativity witness for the outer `2 × 2` block matrices. -/
theorem mat8B_noncommutative_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) (Matrix (Fin 4) (Fin 4) ℝ),
      A * B ≠ B * A := by
  refine ⟨!![0, 1; 0, 0], !![0, 0; 1, 0], ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (Matrix (Fin 4) (Fin 4) ℝ) =>
    M 0 0) h
  norm_num [Matrix.mul_apply, Fin.sum_univ_two] at h00

/-- Existing phase complex structure from `RealPauliPfaffianKernel`, in its fixed coordinate order. -/
@[reducible] def omega4 : Mat4R :=
  InfoGeometry.Clifford.GullDoranPseudoscalarBridge.realPhaseAxis

theorem omega4_skew : omega4ᵀ = -omega4 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [omega4,
      InfoGeometry.Clifford.GullDoranPseudoscalarBridge.realPhaseAxis]

theorem omega4_sq : omega4 * omega4 = -(1 : Mat4R) := by
  exact InfoGeometry.Clifford.GullDoranPseudoscalarBridge.realPhaseAxis_sq

/-- The existing real Pauli matrix, reindexed by the repository's four-vector carrier. -/
def xReal4 (x : Fin 4 → ℝ) : Mat4R := pauli (x 0) (x 1) (x 2) (x 3)

theorem xReal4_symm (x : Fin 4 → ℝ) : (xReal4 x)ᵀ = xReal4 x := by
  exact pauli_transpose (x 0) (x 1) (x 2) (x 3)

theorem xReal4_comm_omega4 (x : Fin 4 → ℝ) :
    xReal4 x * omega4 = omega4 * xReal4 x := by
  exact pauli_commutes_phase (x 0) (x 1) (x 2) (x 3)

/-- `X_real(x)` is a realified Hermitian spin-tensor (Jordan carrier), not a Clifford `1`-vector:
for null `x = ![1, 0, 0, 1]`, `minkEta x x = 0`, yet `(X_real x * X_real x) 0 0 = 4 ≠ 0`. -/
theorem xReal4_null_sq_ne_zero :
    let x : Fin 4 → ℝ := ![1, 0, 0, 1]
    minkEta x x = 0 ∧ (xReal4 x * xReal4 x) 0 0 = 4 ∧
      xReal4 x * xReal4 x ≠ minkEta x x • (1 : Mat4R) := by
  intro x
  refine ⟨by norm_num [x, minkEta], ?_, ?_⟩
  · norm_num [x, xReal4, pauli_explicit, Matrix.mul_apply, Fin.sum_univ_four]
  · intro h
    have h00 := congrArg (fun M : Mat4R => M 0 0) h
    norm_num [x, xReal4, pauli_explicit, minkEta, Matrix.mul_apply,
      Fin.sum_univ_four] at h00

/-- Existing phase-twisted Pauli skew matrix in lightcone-vector coordinates. -/
def aTilde (x : Fin 4 → ℝ) : Mat4R := phasePauli (x 0) (x 1) (x 2) (x 3)

/-- The skew representative is obtained by left-multiplying the symmetric
realified Pauli spin-tensor by the shared real phase complex structure.
This fixes the multiplication side explicitly; it is not the mixed
lower-block multiplication that fails skew-symmetry. -/
theorem aTilde_eq_omega4_mul_xReal4 (x : Fin 4 → ℝ) :
    aTilde x = omega4 * xReal4 x := by
  simp [aTilde, omega4, xReal4, phasePauli]

/-- Existing signed Pfaffian evaluated on a real `4 × 4` matrix. -/
@[reducible] def pf4 (A : Mat4R) : ℝ := matrixPfaffian4 A

theorem aTilde_skew (x : Fin 4 → ℝ) : (aTilde x)ᵀ = -aTilde x := by
  exact phasePauli_transpose (x 0) (x 1) (x 2) (x 3)

theorem pf4_aTilde_eq_minkEta (x : Fin 4 → ℝ) :
    pf4 (aTilde x) = minkEta x x := by
  rw [pf4, aTilde, phasePauli_pfaffian]
  dsimp [intervalSq, minkEta]
  ring

/-- Counterexample showing why multiplying the lower-left block on the right by `εᵀ` (`R_⊥ εᵀ`)
fails skew-symmetry. -/
def aBroken (x : Fin 4 → ℝ) : Mat4R :=
  !![0, -(x 0 + x 3), x 2, -x 1;
     x 0 + x 3, 0, x 1, x 2;
     x 2, x 1, 0, -(x 0 - x 3);
     -x 1, x 2, x 0 - x 3, 0]

theorem aBroken_not_skew :
    (aBroken ![0, 0, 1, 0])ᵀ ≠ -aBroken ![0, 0, 1, 0] := by
  intro h
  have h02 := congrArg (fun M : Mat4R => M 0 2) h
  norm_num [aBroken] at h02

/-- Any realified `SL(2,ℂ)` congruence matrix `G` commuting with `Ω` intertwines congruence on
`X_real` with skew congruence `G * aTilde * Gᵀ`. -/
theorem sl2Real_congruence_intertwine (G : Mat4R) (hG : G * omega4 = omega4 * G)
    (x : Fin 4 → ℝ) :
    G * aTilde x * Gᵀ = omega4 * (G * xReal4 x * Gᵀ) := by
  rw [aTilde_eq_omega4_mul_xReal4]
  calc
    G * (omega4 * xReal4 x) * Gᵀ = (G * omega4) * (xReal4 x * Gᵀ) := by noncomm_ring
    _ = (omega4 * G) * (xReal4 x * Gᵀ) := by rw [hG]
    _ = omega4 * (G * xReal4 x * Gᵀ) := by noncomm_ring

/-- Concrete real `SL(2,ℂ)` `z`-boost congruence matrix `diag(e^{ζ/2}, e^{ζ/2}, e^{-ζ/2}, e^{-ζ/2})`. -/
def boostMat4 (ζ : ℝ) : Mat4R :=
  Matrix.diagonal ![Real.exp (ζ / 2), Real.exp (ζ / 2), Real.exp (-ζ / 2), Real.exp (-ζ / 2)]

theorem boostMat4_comm_omega4 (ζ : ℝ) :
    boostMat4 ζ * omega4 = omega4 * boostMat4 ζ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [boostMat4, omega4,
      InfoGeometry.Clifford.GullDoranPseudoscalarBridge.realPhaseAxis,
      Matrix.diagonal_apply, Matrix.mul_apply]

private lemma pfaffian4_diagonal_scale (d₀ d₁ d₂ d₃ a b c e f g : ℝ) :
    MajoranaPfaffian4.pfaffian4 (d₀ * a * d₁) (d₀ * b * d₂) (d₀ * c * d₃)
      (d₁ * e * d₂) (d₁ * f * d₃) (d₂ * g * d₃) =
    (d₀ * d₁ * d₂ * d₃) * MajoranaPfaffian4.pfaffian4 a b c e f g := by
  unfold MajoranaPfaffian4.pfaffian4
  ring

private theorem pf4_diagonal_congruence (d : Fin 4 → ℝ) (A : Mat4R)
    (hd : d 0 * d 1 * d 2 * d 3 = 1) :
    pf4 (Matrix.diagonal d * A * Matrix.diagonal d) = pf4 A := by
  have hentry (i j : Fin 4) :
      (Matrix.diagonal d * A * Matrix.diagonal d) i j = d i * A i j * d j := by
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.diagonal_apply, Matrix.mul_apply]
  simp only [pf4, matrixPfaffian4]
  rw [hentry 0 1, hentry 2 3, hentry 0 2, hentry 1 3, hentry 0 3, hentry 1 2]
  rw [pfaffian4_diagonal_scale]
  rw [hd, one_mul]

theorem pf4_boostMat4_congruence_invariant (ζ : ℝ) (x : Fin 4 → ℝ) :
    pf4 (boostMat4 ζ * aTilde x * (boostMat4 ζ)ᵀ) = minkEta x x := by
  have hT : (boostMat4 ζ)ᵀ = boostMat4 ζ := by
    dsimp [boostMat4]; rw [Matrix.diagonal_transpose]
  rw [hT]
  let d : Fin 4 → ℝ := ![Real.exp (ζ / 2), Real.exp (ζ / 2),
    Real.exp (-ζ / 2), Real.exp (-ζ / 2)]
  have hd : d 0 * d 1 * d 2 * d 3 = 1 := by
    dsimp [d]
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    rw [show ζ / 2 + ζ / 2 + -ζ / 2 + -ζ / 2 = 0 by ring, Real.exp_zero]
  have hD : Matrix.diagonal d = boostMat4 ζ := by simp [boostMat4, d]
  calc
    pf4 (boostMat4 ζ * aTilde x * boostMat4 ζ) =
        pf4 (Matrix.diagonal d * aTilde x * Matrix.diagonal d) := by rw [← hD]
    _ = pf4 (aTilde x) := pf4_diagonal_congruence d (aTilde x) hd
    _ = minkEta x x := pf4_aTilde_eq_minkEta x

/-! ## 2. `M₈(ℝ)` Sign-Exact Bicomplex Krein Involution `η_twist = +ε_tube ⊗ J_spin` -/

/-- `8 × 8` real bicomplex carrier represented as `2 × 2` blocks of `Mat4R`. -/
@[reducible] def Mat8B := Matrix (Fin 2) (Fin 2) (Matrix (Fin 4) (Fin 4) ℝ)

/-- Tube complex structure `ε_tube ⊗ I₄`. -/
def epsTube : Mat8B := !![0, -(1 : Mat4R); (1 : Mat4R), 0]

/-- Spin complex structure `I₂ ⊗ Ω`. -/
def jSpin8 : Mat8B := !![omega4, 0; 0, omega4]

/-- Sign-corrected involution `η_twist = +ε_tube ⊗ J_spin` on the finite block carrier. -/
def etaTwist : Mat8B := epsTube * jSpin8

theorem epsTube_sq : epsTube * epsTube = -(1 : Mat8B) := by
  refine Matrix.ext fun i j => ?_; fin_cases i <;> fin_cases j <;> simp [epsTube, Matrix.mul_apply]

theorem jSpin8_sq : jSpin8 * jSpin8 = -(1 : Mat8B) := by
  refine Matrix.ext fun i j => ?_; fin_cases i <;> fin_cases j <;> simp [jSpin8, omega4_sq, Matrix.mul_apply]

theorem epsTube_comm_jSpin8 : epsTube * jSpin8 = jSpin8 * epsTube := by
  refine Matrix.ext fun i j => ?_; fin_cases i <;> fin_cases j <;> simp [epsTube, jSpin8, Matrix.mul_apply]

theorem etaTwist_sq : etaTwist * etaTwist = (1 : Mat8B) := by
  dsimp [etaTwist]
  calc
    epsTube * jSpin8 * (epsTube * jSpin8)
        = epsTube * (jSpin8 * epsTube) * jSpin8 := by noncomm_ring
    _ = epsTube * (epsTube * jSpin8) * jSpin8 := by rw [← epsTube_comm_jSpin8]
    _ = (epsTube * epsTube) * (jSpin8 * jSpin8) := by noncomm_ring
    _ = (-(1 : Mat8B)) * (-(1 : Mat8B)) := by rw [epsTube_sq, jSpin8_sq]
    _ = 1 := by simp

/-- The `+1` and `-1` idempotents of the finite real involution `etaTwist`.
Their twistor and handedness interpretations require additional maps. -/
def piR : Mat8B := (2⁻¹ : ℝ) • ((1 : Mat8B) + etaTwist)
def piL : Mat8B := (2⁻¹ : ℝ) • ((1 : Mat8B) - etaTwist)

theorem piR_piL_algebra :
    piR * piR = piR ∧ piL * piL = piL ∧ piR * piL = 0 ∧ piL * piR = 0 ∧ piR + piL = 1 := by
  have h1 : ((1 : Mat8B) + etaTwist) * ((1 : Mat8B) + etaTwist) =
      (2 : ℝ) • ((1 : Mat8B) + etaTwist) := by
    calc
      ((1 : Mat8B) + etaTwist) * ((1 : Mat8B) + etaTwist)
          = (1 : Mat8B) + etaTwist + etaTwist + etaTwist * etaTwist := by noncomm_ring
      _ = (2 : ℝ) • ((1 : Mat8B) + etaTwist) := by
          rw [etaTwist_sq]; module
  have h2 : ((1 : Mat8B) - etaTwist) * ((1 : Mat8B) - etaTwist) =
      (2 : ℝ) • ((1 : Mat8B) - etaTwist) := by
    calc
      ((1 : Mat8B) - etaTwist) * ((1 : Mat8B) - etaTwist)
          = (1 : Mat8B) - etaTwist - etaTwist + etaTwist * etaTwist := by noncomm_ring
      _ = (2 : ℝ) • ((1 : Mat8B) - etaTwist) := by
          rw [etaTwist_sq]; module
  have h12 : ((1 : Mat8B) + etaTwist) * ((1 : Mat8B) - etaTwist) = 0 := by
    calc
      ((1 : Mat8B) + etaTwist) * ((1 : Mat8B) - etaTwist)
          = (1 : Mat8B) - etaTwist * etaTwist := by noncomm_ring
      _ = 0 := by rw [etaTwist_sq, sub_self]
  have h21 : ((1 : Mat8B) - etaTwist) * ((1 : Mat8B) + etaTwist) = 0 := by
    calc
      ((1 : Mat8B) - etaTwist) * ((1 : Mat8B) + etaTwist)
          = (1 : Mat8B) - etaTwist * etaTwist := by noncomm_ring
      _ = 0 := by rw [etaTwist_sq, sub_self]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp [piR]; rw [smul_mul_assoc, mul_smul_comm, h1, smul_smul, smul_smul]; norm_num
  · dsimp [piL]; rw [smul_mul_assoc, mul_smul_comm, h2, smul_smul, smul_smul]; norm_num
  · dsimp [piR, piL]; rw [smul_mul_assoc, mul_smul_comm, h12, smul_zero, smul_zero]
  · dsimp [piL, piR]; rw [smul_mul_assoc, mul_smul_comm, h21, smul_zero, smul_zero]
  · dsimp [piR, piL]
    calc
      (2⁻¹ : ℝ) • ((1 : Mat8B) + etaTwist) +
          (2⁻¹ : ℝ) • ((1 : Mat8B) - etaTwist) =
          (2⁻¹ : ℝ) • (((1 : Mat8B) + etaTwist) + ((1 : Mat8B) - etaTwist)) := by
            rw [← smul_add]
      _ = 1 := by module

/-- Sign-inversion law: `+η_twist = +1` locks `epsTube = -jSpin8` on `Π_R`, and
`+η_twist = -1` locks `epsTube = +jSpin8` on `Π_L`. -/
theorem epsTube_mul_piR : epsTube * piR = -(jSpin8 * piR) := by
  dsimp [piR, etaTwist]
  rw [mul_smul_comm, mul_smul_comm]
  rw [← smul_neg]
  congr 1
  calc
    epsTube * ((1 : Mat8B) + epsTube * jSpin8)
        = epsTube + (epsTube * epsTube) * jSpin8 := by
          rw [mul_add, Matrix.mul_one, Matrix.mul_assoc]
    _ = epsTube - jSpin8 := by rw [epsTube_sq, neg_mul, one_mul, sub_eq_add_neg]
    _ = -(jSpin8 + (jSpin8 * jSpin8) * epsTube) := by
          rw [jSpin8_sq, neg_mul, one_mul]; abel
    _ = -(jSpin8 * ((1 : Mat8B) + epsTube * jSpin8)) := by
          rw [mul_add, Matrix.mul_one]
          congr 1
          calc
            jSpin8 + jSpin8 * jSpin8 * epsTube =
                jSpin8 + jSpin8 * (jSpin8 * epsTube) := by noncomm_ring
            _ = jSpin8 + jSpin8 * (epsTube * jSpin8) := by
              rw [← epsTube_comm_jSpin8]

theorem epsTube_mul_piL : epsTube * piL = jSpin8 * piL := by
  dsimp [piL, etaTwist]
  rw [mul_smul_comm, mul_smul_comm]
  congr 1
  calc
    epsTube * ((1 : Mat8B) - epsTube * jSpin8)
        = epsTube - (epsTube * epsTube) * jSpin8 := by
          rw [mul_sub, Matrix.mul_one, Matrix.mul_assoc]
    _ = epsTube + jSpin8 := by rw [epsTube_sq, neg_mul, one_mul, sub_neg_eq_add]
    _ = jSpin8 - (jSpin8 * epsTube) * jSpin8 := by
          have hje : (jSpin8 * epsTube) * jSpin8 = -epsTube := by
            calc
              (jSpin8 * epsTube) * jSpin8 = (epsTube * jSpin8) * jSpin8 := by
                rw [epsTube_comm_jSpin8.symm]
              _ = epsTube * (jSpin8 * jSpin8) := by rw [← Matrix.mul_assoc]
              _ = -epsTube := by rw [jSpin8_sq]; simp
          rw [hje]
          simp [add_comm]
    _ = jSpin8 * ((1 : Mat8B) - epsTube * jSpin8) := by
          rw [mul_sub, Matrix.mul_one, ← Matrix.mul_assoc]

/-- Complexified real `M₈(ℝ)` tube matrix `I₂ ⊗ X_real(x) + ε_tube ⊗ X_real(y)`. -/
def zTube (x y : Fin 4 → ℝ) : Mat8B :=
  !![xReal4 x, -(xReal4 y); xReal4 y, xReal4 x]

private lemma zTube_decomp (x y : Fin 4 → ℝ) :
    zTube x y = !![xReal4 x, 0; 0, xReal4 x] + !![xReal4 y, 0; 0, xReal4 y] * epsTube := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [zTube, epsTube]

private lemma diag4_comm_jSpin8 (M : Mat4R) (hM : M * omega4 = omega4 * M) :
    (!![M, 0; 0, M] : Mat8B) * jSpin8 = jSpin8 * !![M, 0; 0, M] := by
  refine Matrix.ext fun i j => ?_; fin_cases i <;> fin_cases j <;> simp [jSpin8, Matrix.mul_apply, hM]

/-- Algebraically, right multiplication by `piR` and `piL` reduces `zTube` to
the respective `X - ΩY` and `X + ΩY` block expressions. This does not identify
these blocks with twistor half-spaces. -/
theorem zTube_mul_piR_piL (x y : Fin 4 → ℝ) :
    zTube x y * piR = !![xReal4 x - omega4 * xReal4 y, 0; 0, xReal4 x - omega4 * xReal4 y] * piR ∧
    zTube x y * piL = !![xReal4 x + omega4 * xReal4 y, 0; 0, xReal4 x + omega4 * xReal4 y] * piL := by
  have hc := diag4_comm_jSpin8 (xReal4 y) (xReal4_comm_omega4 y)
  have hYomega : (!![xReal4 y, 0; 0, xReal4 y] : Mat8B) * jSpin8 =
      !![omega4 * xReal4 y, 0; 0, omega4 * xReal4 y] := by
    rw [hc]
    ext i j; fin_cases i <;> fin_cases j <;> simp [jSpin8, Matrix.mul_apply]
  constructor
  · calc
      zTube x y * piR
          = (!![xReal4 x, 0; 0, xReal4 x] + !![xReal4 y, 0; 0, xReal4 y] * epsTube) * piR := by
            rw [zTube_decomp]
      _ = !![xReal4 x, 0; 0, xReal4 x] * piR +
            !![xReal4 y, 0; 0, xReal4 y] * (epsTube * piR) := by
          rw [add_mul, Matrix.mul_assoc]
      _ = !![xReal4 x, 0; 0, xReal4 x] * piR -
            (!![xReal4 y, 0; 0, xReal4 y] * jSpin8) * piR := by
          rw [epsTube_mul_piR, Matrix.mul_neg, Matrix.mul_assoc, ← sub_eq_add_neg]
      _ = (!![xReal4 x, 0; 0, xReal4 x] - !![omega4 * xReal4 y, 0; 0, omega4 * xReal4 y]) * piR := by
          rw [hYomega, ← sub_mul]
      _ = !![xReal4 x - omega4 * xReal4 y, 0; 0, xReal4 x - omega4 * xReal4 y] * piR := by
          congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp
  · calc
      zTube x y * piL
          = (!![xReal4 x, 0; 0, xReal4 x] + !![xReal4 y, 0; 0, xReal4 y] * epsTube) * piL := by
            rw [zTube_decomp]
      _ = !![xReal4 x, 0; 0, xReal4 x] * piL +
            !![xReal4 y, 0; 0, xReal4 y] * (epsTube * piL) := by
          rw [add_mul, Matrix.mul_assoc]
      _ = !![xReal4 x, 0; 0, xReal4 x] * piL +
            (!![xReal4 y, 0; 0, xReal4 y] * jSpin8) * piL := by
          rw [epsTube_mul_piL, Matrix.mul_assoc]
      _ = (!![xReal4 x, 0; 0, xReal4 x] + !![omega4 * xReal4 y, 0; 0, omega4 * xReal4 y]) * piL := by
          rw [hYomega, ← add_mul]
      _ = !![xReal4 x + omega4 * xReal4 y, 0; 0, xReal4 x + omega4 * xReal4 y] * piL := by
          congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Inverted-sign audit: replacing `etaTwist` by `-etaTwist` exchanges the two
algebraic eigenspace idempotents. No physical chirality map is asserted. -/
theorem inverted_etaTwist_exchanges_projectors :
    (2⁻¹ : ℝ) • ((1 : Mat8B) + (-etaTwist)) = piL := by
  simp [piL, sub_eq_add_neg]

/-! ## 3. Coordinate-action distinctions and dimension arithmetic -/

/-- Spatial parity reflection on `Fin 4 → ℝ`. -/
def parityVec (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![x 0, -x 1, -x 2, -x 3]

theorem minkEta_parityVec (x : Fin 4 → ℝ) :
    minkEta (parityVec x) (parityVec x) = minkEta x x := by
  dsimp [minkEta, parityVec]
  ring

/-- Open future timelike cone in lightcone coordinates: `x⁺ > 0` and positive Minkowski norm.
For the Hermitian Pauli matrix, these are exactly its leading principal minor and determinant. -/
def futureTimelikeVec (x : Fin 4 → ℝ) : Prop :=
  0 < x 0 + x 3 ∧ 0 < minkEta x x

/-- Open past timelike cone, using the sign of the first lightcone coordinate. -/
def pastTimelikeVec (x : Fin 4 → ℝ) : Prop :=
  x 0 + x 3 < 0 ∧ 0 < minkEta x x

/-- Spatial parity on a pair of real and imaginary four-vectors. -/
def parityPair (z : (Fin 4 → ℝ) × (Fin 4 → ℝ)) :=
  (parityVec z.1, parityVec z.2)

/-- Hermitian conjugation of the coordinate pair `X + iY`: it fixes `X` and negates `Y`. -/
def hermitianPair (z : (Fin 4 → ℝ) × (Fin 4 → ℝ)) :=
  (z.1, -z.2)

/-- The coordinate action called CPT here negates both real and imaginary vectors. -/
def cptPair (z : (Fin 4 → ℝ) × (Fin 4 → ℝ)) :=
  (-z.1, -z.2)

/-- Spatial parity preserves the future timelike cone of the imaginary coordinate. -/
theorem parityVec_preserves_futureTimelike (y : Fin 4 → ℝ)
    (hy : futureTimelikeVec y) : futureTimelikeVec (parityVec y) := by
  rcases hy with ⟨hyPlus, hyq⟩
  have hprod : 0 < (y 0 + y 3) * (y 0 - y 3) := by
    dsimp [minkEta] at hyq
    nlinarith [sq_nonneg (y 1), sq_nonneg (y 2)]
  have hyMinus : 0 < y 0 - y 3 := by
    rcases mul_pos_iff.mp hprod with ⟨_, hminus⟩ | ⟨hplus, _⟩
    · exact hminus
    · linarith
  exact ⟨by simpa [parityVec] using hyMinus,
    by rw [minkEta_parityVec]; exact hyq⟩

/-- Spatial parity on a pair preserves the future cone of its imaginary coordinate. -/
theorem parityPair_preserves_futureTimelike (x y : Fin 4 → ℝ)
    (hy : futureTimelikeVec y) :
    futureTimelikeVec (parityPair (x, y)).2 := by
  change futureTimelikeVec (parityVec y)
  exact parityVec_preserves_futureTimelike y hy

/-- Negating the imaginary coordinate swaps the future and past timelike cones. -/
theorem neg_futureTimelike_iff_pastTimelike (y : Fin 4 → ℝ) :
    futureTimelikeVec (-y) ↔ pastTimelikeVec y := by
  constructor
  · rintro ⟨h0, hq⟩
    refine ⟨?_, ?_⟩
    · dsimp [pastTimelikeVec] at h0 ⊢
      linarith
    · have hneg : minkEta (-y) (-y) = minkEta y y := by
        simp [minkEta]
      rw [hneg] at hq
      exact hq
  · rintro ⟨h0, hq⟩
    refine ⟨?_, ?_⟩
    · dsimp [futureTimelikeVec] at h0 ⊢
      linarith
    · have hneg : minkEta (-y) (-y) = minkEta y y := by
        simp [minkEta]
      rw [hneg]
      exact hq

/-- Hermitian coordinate conjugation fixes `X` and switches future/past timelike cones in `Y`. -/
theorem hermitianPair_switches_future_past (x y : Fin 4 → ℝ) :
    futureTimelikeVec (hermitianPair (x, y)).2 ↔ pastTimelikeVec y := by
  simpa [hermitianPair] using (neg_futureTimelike_iff_pastTimelike y)

/-- The coordinate CPT map also switches the timelike cone by negating `Y`, independently of its
simultaneous negation of the real coordinate `X`. -/
theorem cptPair_switches_future_past (x y : Fin 4 → ℝ) :
    futureTimelikeVec (cptPair (x, y)).2 ↔ pastTimelikeVec y := by
  simpa [cptPair] using (neg_futureTimelike_iff_pastTimelike y)

/-- The three coordinate-pair maps called parity, Hermitian conjugation, and CPT
in the intended model are pairwise distinct on this timelike input pair. This
is a coordinate witness, not a spinor CPT theorem or tube-preservation result. -/
theorem parity_herm_cpt_coordinate_actions_distinct :
    let x : Fin 4 → ℝ := ![1, 0, 0, 0]
    let y : Fin 4 → ℝ := ![1, 0, 0, 0]
    (parityVec x, parityVec y) ≠ (x, -y) ∧
    (x, -y) ≠ (-x, -y) ∧
    (parityVec x, parityVec y) ≠ (-x, -y) := by
  intro x y
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hy0 := congrArg (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) => p.2 0) h
    norm_num [y, parityVec] at hy0
  · intro h
    have hx0 := congrArg (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) => p.1 0) h
    norm_num [x] at hx0
  · intro h
    have hx0 := congrArg (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) => p.1 0) h
    norm_num [x, parityVec] at hx0

/-- Arithmetic identity for the proposed per-factor dimensions: `8^A` equals
`2^(A-1) * (2 * 4^A)` when `A ≥ 1`. A tensor-carrier dimension comparison
requires separate constructions of those carriers. -/
theorem multiparticle_dimension_arithmetic (A : ℕ) (hA : 1 ≤ A) :
    8 ^ A = 2 ^ (A - 1) * (2 * 4 ^ A) := by
  have hsum : (A - 1) + 1 = A := Nat.sub_add_cancel hA
  calc
    8 ^ A = (2 * 4) ^ A := by norm_num
    _ = 2 ^ A * 4 ^ A := Nat.mul_pow 2 4 A
    _ = 2 ^ ((A - 1) + 1) * 4 ^ A := by rw [hsum]
    _ = (2 ^ (A - 1) * 2) * 4 ^ A := by rw [pow_succ]
    _ = 2 ^ (A - 1) * (2 * 4 ^ A) := Nat.mul_assoc _ _ _

theorem multiparticle_dimension_arithmetic_Ge64 :
    8 ^ 64 = 2 ^ 63 * (2 * 4 ^ 64) :=
  multiparticle_dimension_arithmetic 64 (by decide)

end InfoGeometry.Canonical.RealBicomplexTwistedTubeKrein
