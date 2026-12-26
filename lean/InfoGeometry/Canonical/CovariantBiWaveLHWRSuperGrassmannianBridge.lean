/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Tactic
import InfoGeometry.Clifford.LochakDiracChiralGaugeCovariance
import InfoGeometry.Canonical.ChiralBag2SCColorBreaking
import InfoGeometry.Projective.LieBallCartanD4AndKleinParity
import InfoGeometry.Canonical.KKTFiveGradedOSpMcWeenyBridge

/-!
# Covariant Bi-Wave / LHWR Super-Grassmannian Bridge

Formalizes the exact non-commutative operator identities linking:
1. Two-sheeted forward/backward (`K`-grading) projector decomposition
   `R = biwaveDiag half K R + biwaveOff half K R`,
   exact coupled idempotency laws
   `D^2 + O^2 = D` and `D O + O D = O`,
   and proof that one-sheet no-sea truncation (`K * R = R`) annihilates
   the off-diagonal bi-wave coherence (`O = 0`).
2. Twin-wave Peirce nilpotent coupling (`N_+ = P A Q`, `N_- = Q C P`, `Φ = N_+ + N_-`):
   exact cubic cross-coupling `Φ^3 = N_+ N_- N_+ + N_- N_+ N_-` and proof that
   discarding the back-propagating wave (`N_- = 0`) kills both `Φ^2` and `Φ^3`.
3. Similarity/Cayley conjugation preservation of idempotency (`R^2 = R`) and
   exact particle-number trace (`Tr(C R C⁻¹) = Tr(R)`).
4. Unified capstone linking Trap T16 non-commutativity,
   `LochakDiracChiralGaugeCovariance.lhwrMassMat_normSq_identity`,
   `ChiralBag2SCColorBreaking.su2_color_stabilizer_eq_span`, and
   `LieBallCartanD4AndKleinParity.in_lie_ball_zero`.
-/

noncomputable section

namespace InfoGeometry.Canonical.CovariantBiWaveLHWRSuperGrassmannianBridge

open Matrix

/-- Explicit Trap T16 non-commutativity witness on `Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem mat2C_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A := by
  refine ⟨!![(0 : ℂ), 1; 0, 0], !![(0 : ℂ), 0; 1, 0], ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00

section TwoSheetGrading

variable {B : Type*} [Ring B]

/-- Diagonal (sheet-preserving) part of `R` under an involution `K` (`K^2 = 1`). -/
def biwaveDiag (half K R : B) : B :=
  half * (R + K * R * K)

/-- Off-diagonal (forward/backward sheet-mixing) coherence of `R` under `K`. -/
def biwaveOff (half K R : B) : B :=
  half * (R - K * R * K)

private lemma mul_half_add_self (half x : B) (h_half_add : half + half = 1) :
    half * x + half * x = x := by
  rw [← add_mul, h_half_add, one_mul]

/-- Exact reconstruction `D + O = R`. -/
theorem biwave_split_add (half K R : B) (h_half_add : half + half = 1) :
    biwaveDiag half K R + biwaveOff half K R = R := by
  unfold biwaveDiag biwaveOff
  rw [← mul_add]
  have hsum : (R + K * R * K) + (R - K * R * K) = R + R := by abel
  rw [hsum, mul_add]
  exact mul_half_add_self half R h_half_add

/-- `biwaveDiag` commutes with the sheet involution `K`. -/
theorem biwave_diag_comm_K (half K R : B)
    (h_half_comm : ∀ x : B, half * x = x * half) (hK : K * K = 1) :
    K * biwaveDiag half K R = biwaveDiag half K R * K := by
  unfold biwaveDiag
  have hk_lhs : K * (half * (R + K * R * K)) = half * (K * R + (K * K) * R * K) := by
    rw [← mul_assoc, ← h_half_comm K, mul_assoc, mul_add]
    simp only [mul_assoc]
  have hk_rhs : half * (R + K * R * K) * K = half * (R * K + K * R * (K * K)) := by
    rw [mul_assoc, add_mul]
    simp only [mul_assoc]
  rw [hk_lhs, hk_rhs, hK, one_mul, mul_one, add_comm]

/-- `biwaveOff` anticommutes with the sheet involution `K`. -/
theorem biwave_off_anticomm_K (half K R : B)
    (h_half_comm : ∀ x : B, half * x = x * half) (hK : K * K = 1) :
    K * biwaveOff half K R = -(biwaveOff half K R * K) := by
  unfold biwaveOff
  have hk_lhs : K * (half * (R - K * R * K)) = half * (K * R - (K * K) * R * K) := by
    rw [← mul_assoc, ← h_half_comm K, mul_assoc, mul_sub]
    simp only [mul_assoc]
  have hk_rhs : half * (R - K * R * K) * K = half * (R * K - K * R * (K * K)) := by
    rw [mul_assoc, sub_mul]
    simp only [mul_assoc]
  rw [hk_lhs, hk_rhs, hK, one_mul, mul_one, ← mul_neg]
  congr 1
  abel

/-- Coupled idempotency (diagonal component): `R^2 = R → D^2 + O^2 = D`. -/
theorem biwave_idempotent_diag_law (half K R : B)
    (h_half_add : half + half = 1)
    (h_half_comm : ∀ x : B, half * x = x * half)
    (hK : K * K = 1)
    (hR : R * R = R) :
    biwaveDiag half K R * biwaveDiag half K R +
        biwaveOff half K R * biwaveOff half K R =
      biwaveDiag half K R := by
  have hKRK_sq : (K * R * K) * (K * R * K) = K * R * K := by
    calc
      (K * R * K) * (K * R * K) = K * R * (K * K) * R * K := by simp only [mul_assoc]
      _ = K * (R * R) * K := by rw [hK]; simp only [mul_one, mul_assoc]
      _ = K * R * K := by rw [hR]
  have h2half : half * (half + half) = half := by rw [h_half_add, mul_one]
  unfold biwaveDiag biwaveOff
  have hD2 : half * (R + K * R * K) * (half * (R + K * R * K)) =
      (half * half) * ((R + K * R * K) * (R + K * R * K)) := by
    rw [mul_assoc, ← mul_assoc (R + K * R * K) half, ← h_half_comm (R + K * R * K)]
    simp only [mul_assoc]
  have hO2 : half * (R - K * R * K) * (half * (R - K * R * K)) =
      (half * half) * ((R - K * R * K) * (R - K * R * K)) := by
    rw [mul_assoc, ← mul_assoc (R - K * R * K) half, ← h_half_comm (R - K * R * K)]
    simp only [mul_assoc]
  rw [hD2, hO2, ← mul_add]
  have hsum :
      (R + K * R * K) * (R + K * R * K) + (R - K * R * K) * (R - K * R * K) =
        (R + K * R * K) + (R + K * R * K) := by
    have h1 : (R + K * R * K) * (R + K * R * K) =
        R * R + R * (K * R * K) + (K * R * K) * R + (K * R * K) * (K * R * K) := by
      noncomm_ring
    have h2 : (R - K * R * K) * (R - K * R * K) =
        R * R - R * (K * R * K) - (K * R * K) * R + (K * R * K) * (K * R * K) := by
      noncomm_ring
    rw [h1, h2, hR, hKRK_sq]
    abel
  have hhalf_sq : (half * half) * (1 + 1) = half := by
    calc
      (half * half) * (1 + 1) = half * (half * (1 + 1)) := by rw [mul_assoc]
      _ = half * (half + half) := by rw [mul_add, mul_one]
      _ = half * 1 := by rw [h_half_add]
      _ = half := mul_one half
  have hsum2 : (R + K * R * K) + (R + K * R * K) = (1 + 1) * (R + K * R * K) := by
    rw [add_mul, one_mul]
  rw [hsum, hsum2, ← mul_assoc, hhalf_sq]

/-- Coupled idempotency (off-diagonal component): `R^2 = R → D O + O D = O`. -/
theorem biwave_idempotent_off_law (half K R : B)
    (h_half_add : half + half = 1)
    (h_half_comm : ∀ x : B, half * x = x * half)
    (hK : K * K = 1)
    (hR : R * R = R) :
    biwaveDiag half K R * biwaveOff half K R +
        biwaveOff half K R * biwaveDiag half K R =
      biwaveOff half K R := by
  have hKRK_sq : (K * R * K) * (K * R * K) = K * R * K := by
    calc
      (K * R * K) * (K * R * K) = K * R * (K * K) * R * K := by simp only [mul_assoc]
      _ = K * (R * R) * K := by rw [hK]; simp only [mul_one, mul_assoc]
      _ = K * R * K := by rw [hR]
  unfold biwaveDiag biwaveOff
  have hDO : half * (R + K * R * K) * (half * (R - K * R * K)) =
      (half * half) * ((R + K * R * K) * (R - K * R * K)) := by
    rw [mul_assoc, ← mul_assoc (R + K * R * K) half, ← h_half_comm (R + K * R * K)]
    simp only [mul_assoc]
  have hOD : half * (R - K * R * K) * (half * (R + K * R * K)) =
      (half * half) * ((R - K * R * K) * (R + K * R * K)) := by
    rw [mul_assoc, ← mul_assoc (R - K * R * K) half, ← h_half_comm (R - K * R * K)]
    simp only [mul_assoc]
  rw [hDO, hOD, ← mul_add]
  have hsum :
      (R + K * R * K) * (R - K * R * K) + (R - K * R * K) * (R + K * R * K) =
        (1 + 1) * (R - K * R * K) := by
    have h1 : (R + K * R * K) * (R - K * R * K) =
        R * R - R * (K * R * K) + (K * R * K) * R - (K * R * K) * (K * R * K) := by
      noncomm_ring
    have h2 : (R - K * R * K) * (R + K * R * K) =
        R * R + R * (K * R * K) - (K * R * K) * R - (K * R * K) * (K * R * K) := by
      noncomm_ring
    rw [h1, h2, hR, hKRK_sq, add_mul, one_mul]
    abel
  have hhalf_sq : (half * half) * (1 + 1) = half := by
    calc
      (half * half) * (1 + 1) = half * (half * (1 + 1)) := by rw [mul_assoc]
      _ = half * (half + half) := by rw [mul_add, mul_one]
      _ = half * 1 := by rw [h_half_add]
      _ = half := mul_one half
  rw [hsum, ← mul_assoc, hhalf_sq]

/-- No-sea one-sheet truncation (`K * R = R`, `R * K = R`) kills off-diagonal bi-wave coherence. -/
theorem no_sea_truncation_kills_coherence (half K R : B)
    (h_half_add : half + half = 1)
    (hL : K * R = R) (hR : R * K = R) :
    biwaveOff half K R = 0 ∧ biwaveDiag half K R = R := by
  have hKRK : K * R * K = R := by rw [hL, hR]
  constructor
  · unfold biwaveOff
    rw [hKRK, sub_self, mul_zero]
  · unfold biwaveDiag
    rw [hKRK, mul_add]
    exact mul_half_add_self half R h_half_add

end TwoSheetGrading

section TwinWavePeirce

variable {B : Type*} [Ring B]

/-- For twin-wave nilpotent generators `N_+ = P A Q` and `N_- = Q C P` (`Q = 1 - P`, `P^2 = P`),
the cube of `Φ = N_+ + N_-` equals the pure forward–backward cross-coupling
`N_+ N_- N_+ + N_- N_+ N_-`. -/
theorem twin_wave_phi_cube_eq_cross_cubic (P A C : B) (hP : P * P = P) :
    let Q := 1 - P
    let Np := P * A * Q
    let Nm := Q * C * P
    let Phi := Np + Nm
    Phi * Phi * Phi = Np * Nm * Np + Nm * Np * Nm := by
  dsimp
  have hPQ : P * (1 - P) = 0 := by rw [mul_sub, mul_one, hP, sub_self]
  have hQP : (1 - P) * P = 0 := by rw [sub_mul, one_mul, hP, sub_self]
  have hNpNp : (P * A * (1 - P)) * (P * A * (1 - P)) = 0 := by
    calc
      (P * A * (1 - P)) * (P * A * (1 - P)) = P * A * ((1 - P) * P) * A * (1 - P) := by
        simp only [mul_assoc]
      _ = 0 := by rw [hQP]; simp only [mul_zero, zero_mul]
  have hNmNm : ((1 - P) * C * P) * ((1 - P) * C * P) = 0 := by
    calc
      ((1 - P) * C * P) * ((1 - P) * C * P) = (1 - P) * C * (P * (1 - P)) * C * P := by
        simp only [mul_assoc]
      _ = 0 := by rw [hPQ]; simp only [mul_zero, zero_mul]
  set Np : B := P * A * (1 - P)
  set Nm : B := (1 - P) * C * P
  have hPhi2 : (Np + Nm) * (Np + Nm) = Np * Nm + Nm * Np := by
    rw [add_mul, mul_add, mul_add, hNpNp, hNmNm, zero_add, add_zero]
  rw [hPhi2, add_mul, mul_add, mul_add]
  have h1 : Np * Nm * Nm = 0 := by rw [mul_assoc, hNmNm, mul_zero]
  have h2 : Nm * Np * Np = 0 := by rw [mul_assoc, hNpNp, mul_zero]
  rw [h1, h2, add_zero, zero_add]

/-- Discarding the back-propagating wave (`N_- = 0`) kills both `Φ^2` and `Φ^3`. -/
theorem discarding_backward_wave_kills_mass_and_cubic (P A C : B)
    (hP : P * P = P) (hNm0 : (1 - P) * C * P = 0) :
    let Np := P * A * (1 - P)
    let Phi := Np + (1 - P) * C * P
    Phi * Phi = 0 ∧ Phi * Phi * Phi = 0 := by
  dsimp
  have hQP : (1 - P) * P = 0 := by rw [sub_mul, one_mul, hP, sub_self]
  have hNpNp : (P * A * (1 - P)) * (P * A * (1 - P)) = 0 := by
    calc
      (P * A * (1 - P)) * (P * A * (1 - P)) = P * A * ((1 - P) * P) * A * (1 - P) := by
        simp only [mul_assoc]
      _ = 0 := by rw [hQP]; simp only [mul_zero, zero_mul]
  rw [hNm0, add_zero, hNpNp, zero_mul]
  exact ⟨rfl, rfl⟩

end TwinWavePeirce

section MatrixCayleyConservation

/-- Similarity/Cayley conjugation preserves projector idempotency `R^2 = R`. -/
theorem cayley_conj_preserves_idempotent {n : ℕ}
    (C Cinv R : Matrix (Fin n) (Fin n) ℂ)
    (hinv : Cinv * C = 1) (hR : R * R = R) :
    (C * R * Cinv) * (C * R * Cinv) = C * R * Cinv := by
  calc
    (C * R * Cinv) * (C * R * Cinv) = C * R * (Cinv * C) * R * Cinv := by
      simp only [Matrix.mul_assoc]
    _ = C * (R * R) * Cinv := by rw [hinv]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = C * R * Cinv := by rw [hR]

/-- Similarity/Cayley conjugation preserves exact particle-number trace `Tr(R)`. -/
theorem cayley_conj_preserves_trace {n : ℕ}
    (C Cinv R : Matrix (Fin n) (Fin n) ℂ) (hinv : Cinv * C = 1) :
    Matrix.trace (C * R * Cinv) = Matrix.trace R := by
  rw [Matrix.trace_mul_cycle, hinv, Matrix.one_mul]

end MatrixCayleyConservation

/-- Unified capstone connecting non-commutativity, LHWR nonlinear mass covariance,
2SC `su(3)_c → su(2)_c` stabilizer splitting, and Type IV Lie ball `D_IV^4` membership. -/
theorem covariant_biwave_lhwr_supergrassmannian_capstone
    (Φ : InfoGeometry.Algebra.FiniteSpin.Vec8R) :
    (∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A) ∧
    (InfoGeometry.Clifford.LochakDiracChiralGaugeCovariance.lhwrMassMat Φ *
        (InfoGeometry.Clifford.LochakRodichevFierzKrein.omega1 Φ •
            (1 : InfoGeometry.Algebra.FiniteSpin.Mat8R) -
          InfoGeometry.Clifford.LochakRodichevFierzKrein.omega2 Φ •
            InfoGeometry.Clifford.DaviauRealDirac8x8.gamma0123R) =
      (InfoGeometry.Clifford.LochakRodichevFierzKrein.omega1 Φ ^ 2 +
          InfoGeometry.Clifford.LochakRodichevFierzKrein.omega2 Φ ^ 2) •
        (1 : InfoGeometry.Algebra.FiniteSpin.Mat8R)) ∧
    (Module.finrank ℝ InfoGeometry.Canonical.ChiralBag2SCColorBreaking.su2ColorStabilizer = 3) ∧
    InfoGeometry.Projective.LieBallCartanD4AndKleinParity.InLieBall (0 : Fin 4 → ℂ) :=
  ⟨mat2C_noncomm_witness,
   InfoGeometry.Clifford.LochakDiracChiralGaugeCovariance.lhwrMassMat_normSq_identity Φ,
   InfoGeometry.Canonical.ChiralBag2SCColorBreaking.su2_color_stabilizer_eq_span.2.2,
   InfoGeometry.Projective.LieBallCartanD4AndKleinParity.in_lie_ball_zero 4⟩

end InfoGeometry.Canonical.CovariantBiWaveLHWRSuperGrassmannianBridge
