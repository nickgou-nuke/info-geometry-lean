/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import InfoGeometry.Clifford.DaviauRealDirac8x8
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

section MultiOrbitalChiralGauge

open scoped Kronecker

/-- Orbital tensor-product lift `I_{ι} ⊗ A` from the 8D Daviau–Lochak spinor fiber
onto the multi-orbital carrier `ℝ^{ι} ⊗ ℝ⁸`. -/
def liftOrbital (ι : Type*) [DecidableEq ι]
    (A : Matrix (Fin 8) (Fin 8) ℝ) : Matrix (ι × Fin 8) (ι × Fin 8) ℝ :=
  (1 : Matrix ι ι ℝ) ⊗ₖ A

theorem liftOrbital_one (ι : Type*) [DecidableEq ι] :
    liftOrbital ι (1 : Matrix (Fin 8) (Fin 8) ℝ) = 1 := by
  unfold liftOrbital
  exact Matrix.one_kronecker_one

theorem liftOrbital_mul (ι : Type*) [Fintype ι] [DecidableEq ι]
    (A B : Matrix (Fin 8) (Fin 8) ℝ) :
    liftOrbital ι A * liftOrbital ι B = liftOrbital ι (A * B) := by
  unfold liftOrbital
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]

/-- The lifted chiral gauge operator `I ⊗ U` is invertible whenever `U` is invertible
on the 8D spinor fiber. -/
theorem multiorbital_chiral_gauge_lift_inv
    (ι : Type*) [Fintype ι] [DecidableEq ι]
    (U Uinv : Matrix (Fin 8) (Fin 8) ℝ)
    (hR : U * Uinv = 1) (hL : Uinv * U = 1) :
    liftOrbital ι U * liftOrbital ι Uinv = 1 ∧
    liftOrbital ι Uinv * liftOrbital ι U = 1 := by
  rw [liftOrbital_mul, liftOrbital_mul, hR, hL, liftOrbital_one]
  exact ⟨rfl, rfl⟩

/-- **Multi-Orbital Tensor-Product Chiral Gauge Covariance:**
`(I ⊗ U) * (I ⊗ X) * (I ⊗ U⁻¹) = I ⊗ (U * X * U⁻¹)` across arbitrary orbital multiplicity `ι`. -/
theorem multiorbital_chiral_gauge_covariance
    (ι : Type*) [Fintype ι] [DecidableEq ι]
    (U X Uinv Y : Matrix (Fin 8) (Fin 8) ℝ)
    (hcov : U * X * Uinv = Y) :
    liftOrbital ι U * liftOrbital ι X * liftOrbital ι Uinv = liftOrbital ι Y := by
  rw [liftOrbital_mul, liftOrbital_mul, hcov]

/-- **Multi-Orbital Clifford Relation Preservation:**
Lifting `Γ^μ` via `I ⊗ Γ^μ` preserves every Clifford anticommutation relation
`{Γ^μ, Γ^ν} = c • I` on `ℝ^{ι} ⊗ ℝ⁸`. -/
theorem multiorbital_clifford_relations_preserved
    (ι : Type*) [Fintype ι] [DecidableEq ι]
    (A B : Matrix (Fin 8) (Fin 8) ℝ) (c : ℝ)
    (hcliff : A * B + B * A = c • (1 : Matrix (Fin 8) (Fin 8) ℝ)) :
    liftOrbital ι A * liftOrbital ι B + liftOrbital ι B * liftOrbital ι A =
      c • (1 : Matrix (ι × Fin 8) (ι × Fin 8) ℝ) := by
  rw [liftOrbital_mul, liftOrbital_mul]
  unfold liftOrbital
  rw [← Matrix.kronecker_add, hcliff, Matrix.kronecker_smul, Matrix.one_kronecker_one]

/-- **Multi-Orbital Krein Partial-Trace Bilinear Invariance:**
Any Krein-unitary fiber transformation (`U⁻¹ Γ⁰ U = Γ⁰`) leaves the orbital-resolved
partial-trace bilinears `Tr(Γ⁰ P_{ab})` strictly invariant. -/
theorem multiorbital_krein_partial_trace_invariant
    (Γ0 U Uinv P_ab : Matrix (Fin 8) (Fin 8) ℝ)
    (hK : Uinv * Γ0 * U = Γ0) :
    Matrix.trace (Γ0 * (U * P_ab * Uinv)) = Matrix.trace (Γ0 * P_ab) := by
  calc
    Matrix.trace (Γ0 * (U * P_ab * Uinv))
        = Matrix.trace ((Γ0 * U) * (P_ab * Uinv)) := by simp only [Matrix.mul_assoc]
    _ = Matrix.trace ((P_ab * Uinv) * (Γ0 * U)) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace (P_ab * (Uinv * Γ0 * U)) := by simp only [Matrix.mul_assoc]
    _ = Matrix.trace (P_ab * Γ0) := by rw [hK]
    _ = Matrix.trace (Γ0 * P_ab) := Matrix.trace_mul_comm _ _

/-- Explicit non-commutativity witness on `Matrix (Fin 8) (Fin 8) ℝ` from `DaviauRealDirac8x8`. -/
theorem mat8R_noncomm_witness :
    ∃ A B : Matrix (Fin 8) (Fin 8) ℝ, A * B ≠ B * A :=
  ⟨InfoGeometry.Clifford.DaviauRealDirac8x8.gammaR 0,
   InfoGeometry.Clifford.DaviauRealDirac8x8.gammaR 1,
   InfoGeometry.Clifford.DaviauRealDirac8x8.daviau_mat8_noncomm.1⟩

/-- Explicit non-commutativity witness on the lifted multi-orbital carrier `Matrix (Fin 2 × Fin 8)`. -/
theorem multiorbital_lift_noncomm_witness :
    ∃ X Y : Matrix (Fin 2 × Fin 8) (Fin 2 × Fin 8) ℝ, X * Y ≠ Y * X := by
  let A : Matrix (Fin 8) (Fin 8) ℝ := fun i j => if i = 0 ∧ j = 1 then 1 else 0
  let B : Matrix (Fin 8) (Fin 8) ℝ := fun i j => if i = 1 ∧ j = 0 then 1 else 0
  refine ⟨liftOrbital (Fin 2) A, liftOrbital (Fin 2) B, ?_⟩
  intro h
  rw [liftOrbital_mul, liftOrbital_mul] at h
  have h00 := congrArg (fun M : Matrix (Fin 2 × Fin 8) (Fin 2 × Fin 8) ℝ => M (0, 0) (0, 0)) h
  simp only [liftOrbital, Matrix.kroneckerMap_apply, Matrix.one_apply,
    ite_true, one_mul] at h00
  rw [Matrix.mul_apply, Matrix.mul_apply] at h00
  simp only [A, B, Fin.sum_univ_eight] at h00
  norm_num at h00

end MultiOrbitalChiralGauge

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
