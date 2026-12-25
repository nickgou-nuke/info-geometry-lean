/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.Drazin
import InfoGeometry.Singular.MoorePenrose
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum

/-!
# Drazin Exponential Intertwining and Moore–Penrose Non-Intertwining

Proves algebraic power commutation (`comm_pow_of_comm`), Banach-algebra and matrix exponential
intertwining with the Drazin core and complementary projectors `P_core = M * M_D` and
`Q_rad = 1 - P_core`, exact polynomial evolution `exp (t • M) * Q_rad = (1 + t • (M * Q_rad)) * Q_rad`
at index `2`, and a concrete `Matrix (Fin 2) (Fin 2) ℝ` failure witness for the Moore–Penrose
projector.
-/

set_option autoImplicit false

namespace InfoGeometry.PureMath.DrazinExponentialIntertwining

open InfoGeometry.Canonical.Drazin
open InfoGeometry.Singular.MoorePenrose

noncomputable section

section BanachAlgebra

/-- Any commuting ring element commutes with all natural powers of its partner. -/
theorem comm_pow_of_comm {A : Type*} [Ring A] (a p : A) (h : a * p = p * a) (n : ℕ) :
    a ^ n * p = p * a ^ n :=
  (Commute.pow_left h n).eq

/-- In a complete real normed algebra, any element commuting with `m` commutes with `exp (t • m)`. -/
theorem exp_smul_comm_of_comm {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (m p : A) (t : ℝ) (h : m * p = p * m) :
    NormedSpace.exp (t • m) * p = p * NormedSpace.exp (t • m) := by
  have hsmul : Commute (t • m) p := (show Commute m p from h).smul_left t
  exact hsmul.exp_left.eq

/-- Exponential intertwining with `P_core = M * M_D` from `M * M_D = M_D * M`. -/
theorem drazin_exp_intertwining_core_of_comm {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] (M M_D : A) (t : ℝ) (hcomm : M * M_D = M_D * M) :
    NormedSpace.exp (t • M) * (M * M_D) = (M * M_D) * NormedSpace.exp (t • M) := by
  have hMP : M * (M * M_D) = (M * M_D) * M := by
    calc
      M * (M * M_D) = M * (M_D * M) := by rw [hcomm]
      _ = (M * M_D) * M := by noncomm_ring
  exact exp_smul_comm_of_comm M (M * M_D) t hMP

/-- Exponential intertwining with `Q_rad = 1 - M * M_D` from `M * M_D = M_D * M`. -/
theorem drazin_exp_intertwining_rad_of_comm {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] (M M_D : A) (t : ℝ) (hcomm : M * M_D = M_D * M) :
    NormedSpace.exp (t • M) * (1 - M * M_D) = (1 - M * M_D) * NormedSpace.exp (t • M) := by
  have hP := drazin_exp_intertwining_core_of_comm M M_D t hcomm
  calc
    NormedSpace.exp (t • M) * (1 - M * M_D)
        = NormedSpace.exp (t • M) - NormedSpace.exp (t • M) * (M * M_D) := by noncomm_ring
    _ = NormedSpace.exp (t • M) - (M * M_D) * NormedSpace.exp (t • M) := by rw [hP]
    _ = (1 - M * M_D) * NormedSpace.exp (t • M) := by noncomm_ring

/-- Full exponential intertwining for `P_core` and `Q_rad` from `M * M_D = M_D * M`. -/
theorem drazin_exp_intertwining_of_comm {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] (M M_D : A) (t : ℝ) (hcomm : M * M_D = M_D * M) :
    NormedSpace.exp (t • M) * (M * M_D) = (M * M_D) * NormedSpace.exp (t • M) ∧
      NormedSpace.exp (t • M) * (1 - M * M_D) = (1 - M * M_D) * NormedSpace.exp (t • M) :=
  ⟨drazin_exp_intertwining_core_of_comm M M_D t hcomm,
    drazin_exp_intertwining_rad_of_comm M M_D t hcomm⟩

/-- Exponential intertwining with `IsDrazinInverse.projection M M_D`. -/
theorem drazin_exp_intertwining_core {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] {M M_D : A} {k : ℕ} (t : ℝ) (hD : IsDrazinInverse M M_D k) :
    NormedSpace.exp (t • M) * IsDrazinInverse.projection M M_D =
      IsDrazinInverse.projection M M_D * NormedSpace.exp (t • M) :=
  exp_smul_comm_of_comm M (IsDrazinInverse.projection M M_D) t
    (IsDrazinInverse.projection_comm_self hD).symm

/-- Exponential intertwining with `IsDrazinInverse.complementaryProjection M M_D`. -/
theorem drazin_exp_intertwining_rad {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] {M M_D : A} {k : ℕ} (t : ℝ) (hD : IsDrazinInverse M M_D k) :
    NormedSpace.exp (t • M) * IsDrazinInverse.complementaryProjection M M_D =
      IsDrazinInverse.complementaryProjection M M_D * NormedSpace.exp (t • M) :=
  exp_smul_comm_of_comm M (IsDrazinInverse.complementaryProjection M M_D) t
    (IsDrazinInverse.complementaryProjection_comm_self hD).symm

/-- Combined exponential intertwining for both Drazin projectors. -/
theorem drazin_exp_intertwining {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] {M M_D : A} {k : ℕ} (t : ℝ) (hD : IsDrazinInverse M M_D k) :
    NormedSpace.exp (t • M) * IsDrazinInverse.projection M M_D =
        IsDrazinInverse.projection M M_D * NormedSpace.exp (t • M) ∧
      NormedSpace.exp (t • M) * IsDrazinInverse.complementaryProjection M M_D =
        IsDrazinInverse.complementaryProjection M M_D * NormedSpace.exp (t • M) :=
  ⟨drazin_exp_intertwining_core t hD, drazin_exp_intertwining_rad t hD⟩

private theorem pow_eq_zero_of_sq_zero {A : Type*} [Ring A] {n : A} (hn : n ^ 2 = 0) :
    ∀ k : ℕ, 2 ≤ k → n ^ k = 0 := by
  intro k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [pow_add, hn, zero_mul]

/-- Exact linear polynomial form of `exp (t • n)` when `n ^ 2 = 0`. -/
theorem exp_smul_of_sq_zero {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (n : A) (t : ℝ) (hn : n ^ 2 = 0) :
    NormedSpace.exp (t • n) = 1 + t • n := by
  rw [NormedSpace.exp_eq_tsum (𝔸 := A) (𝕂 := ℝ)]
  dsimp only
  rw [tsum_eq_sum (s := Finset.range 2)]
  · simp [Finset.sum_range_succ, pow_zero, pow_one]
  · intro k hk
    have hk2 : 2 ≤ k := by
      simp only [Finset.mem_range, not_lt] at hk
      exact hk
    have hpow : (t • n) ^ k = 0 := by
      rw [smul_pow, pow_eq_zero_of_sq_zero hn k hk2, smul_zero]
    rw [hpow, smul_zero]

/-- Exact index-2 radical polynomial evolution from commuting projectors and `(M * Q_rad)^2 = 0`. -/
theorem drazin_index2_radical_poly_evolution_of_data {A : Type*} [NormedRing A]
    [NormedAlgebra ℝ A] [CompleteSpace A] (M M_D : A) (t : ℝ)
    (hcomm : M * M_D = M_D * M)
    (hQ_idem : (1 - M * M_D) * (1 - M * M_D) = 1 - M * M_D)
    (hnil : (M * (1 - M * M_D)) ^ 2 = 0) :
    NormedSpace.exp (t • M) * (1 - M * M_D) =
      (1 + t • (M * (1 - M * M_D))) * (1 - M * M_D) := by
  let Q : A := 1 - M * M_D
  have hMQ : M * Q = Q * M := by
    dsimp [Q]
    calc
      M * (1 - M * M_D) = M - M * (M * M_D) := by noncomm_ring
      _ = M - M * (M_D * M) := by rw [hcomm]
      _ = (1 - M * M_D) * M := by noncomm_ring
  have hQpow : ∀ k : ℕ, 1 ≤ k → Q ^ k = Q := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    induction m with
    | zero => simp
    | succ m ih =>
        rw [← Nat.add_assoc, pow_add, ih (Nat.le_add_right 1 m), pow_one]
        exact hQ_idem
  have hpow_rad : ∀ k : ℕ, 2 ≤ k → M ^ k * Q = 0 := by
    intro k hk
    have hcommQ : Commute M Q := hMQ
    have hmul : (M * Q) ^ k = M ^ k * Q ^ k := hcommQ.mul_pow k
    have hQ1 : Q ^ k = Q := hQpow k (by omega)
    rw [← hQ1, ← hmul]
    exact pow_eq_zero_of_sq_zero hnil k hk
  let mulQ : A →L[ℝ] A := (ContinuousLinearMap.mul ℝ A).flip Q
  have hsum : Summable fun k : ℕ => ((k.factorial : ℝ)⁻¹) • (t • M) ^ k :=
    NormedSpace.expSeries_summable' (t • M)
  change mulQ (NormedSpace.exp (t • M)) = (1 + t • (M * Q)) * Q
  rw [NormedSpace.exp_eq_tsum (𝔸 := A) (𝕂 := ℝ), mulQ.map_tsum hsum]
  rw [tsum_eq_sum (s := Finset.range 2)]
  · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul, Nat.factorial_one,
      pow_one]
    change (1 : A) * Q + (t • M) * Q = (1 + t • (M * Q)) * Q
    calc
      (1 : A) * Q + (t • M) * Q = Q + t • (M * Q) := by rw [one_mul, smul_mul_assoc]
      _ = Q + t • (M * (Q * Q)) := by rw [hQ_idem]
      _ = 1 * Q + t • ((M * Q) * Q) := by rw [one_mul, mul_assoc]
      _ = (1 + t • (M * Q)) * Q := by rw [add_mul, smul_mul_assoc]
  · intro k hk
    have hk2 : 2 ≤ k := by
      simp only [Finset.mem_range, not_lt] at hk
      exact hk
    change ((k.factorial : ℝ)⁻¹ • (t • M) ^ k) * Q = 0
    rw [smul_mul_assoc, smul_pow, smul_mul_assoc, hpow_rad k hk2, smul_zero, smul_zero]

/-- Additive normal form `exp (t • M) * Q_rad = Q_rad + t • (M * Q_rad)` at index 2. -/
theorem drazin_index2_radical_poly_evolution_of_data_add {A : Type*} [NormedRing A]
    [NormedAlgebra ℝ A] [CompleteSpace A] (M M_D : A) (t : ℝ)
    (hcomm : M * M_D = M_D * M)
    (hQ_idem : (1 - M * M_D) * (1 - M * M_D) = 1 - M * M_D)
    (hnil : (M * (1 - M * M_D)) ^ 2 = 0) :
    NormedSpace.exp (t • M) * (1 - M * M_D) =
      (1 - M * M_D) + t • (M * (1 - M * M_D)) := by
  rw [drazin_index2_radical_poly_evolution_of_data M M_D t hcomm hQ_idem hnil]
  rw [add_mul, one_mul, smul_mul_assoc, mul_assoc, hQ_idem]

/-- Exact index-2 radical polynomial evolution in `IsDrazinInverse` form. -/
theorem drazin_index2_radical_poly_evolution {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] {M M_D : A} {k : ℕ} (t : ℝ) (hD : IsDrazinInverse M M_D k)
    (hnil : (M * IsDrazinInverse.complementaryProjection M M_D) ^ 2 = 0) :
    NormedSpace.exp (t • M) * IsDrazinInverse.complementaryProjection M M_D =
      (1 + t • (M * IsDrazinInverse.complementaryProjection M M_D)) *
        IsDrazinInverse.complementaryProjection M M_D := by
  exact drazin_index2_radical_poly_evolution_of_data M M_D t hD.comm
    (IsDrazinInverse.complementaryProjection_is_idempotent hD) hnil

/-- Additive normal form of `drazin_index2_radical_poly_evolution`. -/
theorem drazin_index2_radical_poly_evolution_add {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] {M M_D : A} {k : ℕ} (t : ℝ) (hD : IsDrazinInverse M M_D k)
    (hnil : (M * IsDrazinInverse.complementaryProjection M M_D) ^ 2 = 0) :
    NormedSpace.exp (t • M) * IsDrazinInverse.complementaryProjection M M_D =
      IsDrazinInverse.complementaryProjection M M_D +
        t • (M * IsDrazinInverse.complementaryProjection M M_D) := by
  exact drazin_index2_radical_poly_evolution_of_data_add M M_D t hD.comm
    (IsDrazinInverse.complementaryProjection_is_idempotent hD) hnil

/-- Automatic `(M * Q_rad) ^ 2 = 0` and polynomial evolution from `IsDrazinInverse M M_D 2`. -/
theorem drazin_index2_radical_poly_evolution_of_index2 {A : Type*} [NormedRing A]
    [NormedAlgebra ℝ A] [CompleteSpace A] {M M_D : A} (t : ℝ)
    (hD : IsDrazinInverse M M_D 2) :
    NormedSpace.exp (t • M) * IsDrazinInverse.complementaryProjection M M_D =
      (1 + t • (M * IsDrazinInverse.complementaryProjection M M_D)) *
        IsDrazinInverse.complementaryProjection M M_D := by
  let Q : A := IsDrazinInverse.complementaryProjection M M_D
  have hcommQ : Commute M Q :=
    (IsDrazinInverse.complementaryProjection_comm_self hD).symm
  have hQ2 : Q * Q = Q := IsDrazinInverse.complementaryProjection_is_idempotent hD
  have hM2Q : M ^ 2 * Q = 0 := IsDrazinInverse.power_mul_complementaryProjection_eq_zero hD
  have hnil : (M * Q) ^ 2 = 0 := by
    rw [hcommQ.mul_pow 2, pow_two Q, hQ2, hM2Q]
  exact drazin_index2_radical_poly_evolution t hD hnil

end BanachAlgebra

section MatrixSpecialization

open scoped Matrix.Norms.Operator

/-- Matrix specialization of Drazin exponential intertwining from `M * M_D = M_D * M`. -/
theorem matrix_drazin_exp_intertwining {n : ℕ} (M M_D : Matrix (Fin n) (Fin n) ℝ) (t : ℝ)
    (hcomm : M * M_D = M_D * M) :
    NormedSpace.exp (t • M) * (M * M_D) = (M * M_D) * NormedSpace.exp (t • M) ∧
      NormedSpace.exp (t • M) * (1 - M * M_D) = (1 - M * M_D) * NormedSpace.exp (t • M) :=
  drazin_exp_intertwining_of_comm M M_D t hcomm

/-- Matrix specialization of Drazin exponential intertwining from `IsDrazinInverse`. -/
theorem matrix_drazin_exp_intertwining_of_drazin {n : ℕ} {M M_D : Matrix (Fin n) (Fin n) ℝ}
    {k : ℕ} (t : ℝ) (hD : IsDrazinInverse M M_D k) :
    NormedSpace.exp (t • M) * IsDrazinInverse.projection M M_D =
        IsDrazinInverse.projection M M_D * NormedSpace.exp (t • M) ∧
      NormedSpace.exp (t • M) * IsDrazinInverse.complementaryProjection M M_D =
        IsDrazinInverse.complementaryProjection M M_D * NormedSpace.exp (t • M) :=
  drazin_exp_intertwining t hD

/-- Matrix specialization of exact index-2 radical polynomial evolution. -/
theorem matrix_drazin_index2_radical_poly_evolution {n : ℕ} {M M_D : Matrix (Fin n) (Fin n) ℝ}
    (t : ℝ) (hD : IsDrazinInverse M M_D 2) :
    NormedSpace.exp (t • M) * IsDrazinInverse.complementaryProjection M M_D =
      (1 + t • (M * IsDrazinInverse.complementaryProjection M M_D)) *
        IsDrazinInverse.complementaryProjection M M_D :=
  drazin_index2_radical_poly_evolution_of_index2 t hD

end MatrixSpecialization

section MoorePenroseWitness

open Matrix

/-- Nilpotent index-2 `2 × 2` matrix `[[0, 1], [0, 0]]`. -/
def nilpotentWitnessM : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 1; 0, 0]

/-- Zero Drazin inverse of `nilpotentWitnessM`. -/
def nilpotentWitnessMD : Matrix (Fin 2) (Fin 2) ℝ := 0

/-- Moore–Penrose pseudoinverse `[[0, 0], [1, 0]]` of `nilpotentWitnessM`. -/
def nilpotentWitnessMMP : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 0; 1, 0]

/-- Moore–Penrose range projector `M * M^+ = [[1, 0], [0, 0]]`. -/
def nilpotentWitnessPMP : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, 0; 0, 0]

/-- Explicit Trap T16 non-commutativity witness on `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem mat2_real_noncomm :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A := by
  refine ⟨nilpotentWitnessM, nilpotentWitnessPMP, ?_⟩
  intro h
  have h01 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℝ => X 0 1) h
  simp [nilpotentWitnessM, nilpotentWitnessPMP, Matrix.mul_apply, Fin.sum_univ_two] at h01

/-- `nilpotentWitnessMD = 0` is an index-2 Drazin inverse of `nilpotentWitnessM`. -/
theorem nilpotent_witness_is_drazin :
    IsDrazinInverse nilpotentWitnessM nilpotentWitnessMD 2 := by
  refine IsDrazinInverse.mk ?_ ?_ ?_
  · simp [nilpotentWitnessMD]
  · simp [nilpotentWitnessMD]
  · dsimp [nilpotentWitnessMD]
    rw [mul_zero]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [nilpotentWitnessM, pow_two, Matrix.mul_apply, Fin.sum_univ_two]

/-- `nilpotentWitnessMMP` is the Moore–Penrose inverse of `nilpotentWitnessM` with
range projector `nilpotentWitnessPMP`. -/
theorem nilpotent_witness_is_moore_penrose :
    IsMoorePenroseInverse nilpotentWitnessM nilpotentWitnessMMP ∧
      nilpotentWitnessM * nilpotentWitnessMMP = nilpotentWitnessPMP := by
  have hMP : nilpotentWitnessM * nilpotentWitnessMMP = nilpotentWitnessPMP := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [nilpotentWitnessM, nilpotentWitnessMMP, nilpotentWitnessPMP,
        Matrix.mul_apply, Fin.sum_univ_two]
  have hPM : nilpotentWitnessMMP * nilpotentWitnessM = !![0, 0; 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [nilpotentWitnessM, nilpotentWitnessMMP, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨IsMoorePenroseInverse.mk ?_ ?_ ?_ ?_, hMP⟩
  · rw [hMP]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [nilpotentWitnessM, nilpotentWitnessPMP, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [hPM]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [nilpotentWitnessMMP, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [hMP]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [nilpotentWitnessPMP, Matrix.star_apply]
  · rw [hPM]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.star_apply]

/-- `nilpotentWitnessM` does not commute with its Moore–Penrose projector `nilpotentWitnessPMP`. -/
theorem nilpotent_witness_mp_noncomm :
    nilpotentWitnessM * nilpotentWitnessPMP ≠ nilpotentWitnessPMP * nilpotentWitnessM := by
  intro h
  have h01 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℝ => X 0 1) h
  simp [nilpotentWitnessM, nilpotentWitnessPMP, Matrix.mul_apply, Fin.sum_univ_two] at h01

/-- Square of `nilpotentWitnessM` is zero. -/
theorem nilpotent_witness_sq_zero : nilpotentWitnessM ^ 2 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [nilpotentWitnessM, pow_two, Matrix.mul_apply, Fin.sum_univ_two]

/-- Exact formula `exp (t • nilpotentWitnessM) = 1 + t • nilpotentWitnessM`. -/
theorem nilpotent_witness_exp_smul_eq (t : ℝ) :
    NormedSpace.exp (t • nilpotentWitnessM) = 1 + t • nilpotentWitnessM := by
  open scoped Matrix.Norms.Operator in
  exact exp_smul_of_sq_zero nilpotentWitnessM t nilpotent_witness_sq_zero

/-- Explicit matrix value `exp nilpotentWitnessM = !![1, 1; 0, 1]`. -/
theorem nilpotent_witness_exp_eq :
    NormedSpace.exp nilpotentWitnessM = !![1, 1; 0, 1] := by
  have h1 := nilpotent_witness_exp_smul_eq 1
  rw [one_smul] at h1
  rw [h1]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [nilpotentWitnessM]

/-- `exp nilpotentWitnessM` fails to commute with `nilpotentWitnessPMP`. -/
theorem nilpotent_witness_exp_mp_noncomm :
    NormedSpace.exp nilpotentWitnessM * nilpotentWitnessPMP ≠
      nilpotentWitnessPMP * NormedSpace.exp nilpotentWitnessM := by
  rw [nilpotent_witness_exp_eq]
  intro h
  have h01 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℝ => X 0 1) h
  simp [nilpotentWitnessPMP, Matrix.mul_apply, Fin.sum_univ_two] at h01

/-- For every nonzero `t`, `exp (t • nilpotentWitnessM)` fails to commute with `nilpotentWitnessPMP`. -/
theorem nilpotent_witness_exp_smul_mp_noncomm {t : ℝ} (ht : t ≠ 0) :
    NormedSpace.exp (t • nilpotentWitnessM) * nilpotentWitnessPMP ≠
      nilpotentWitnessPMP * NormedSpace.exp (t • nilpotentWitnessM) := by
  rw [nilpotent_witness_exp_smul_eq t]
  intro h
  have h01 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℝ => X 0 1) h
  simp [nilpotentWitnessM, nilpotentWitnessPMP, Matrix.mul_apply, Fin.sum_univ_two] at h01
  exact ht h01.symm

end MoorePenroseWitness

end

end InfoGeometry.PureMath.DrazinExponentialIntertwining
