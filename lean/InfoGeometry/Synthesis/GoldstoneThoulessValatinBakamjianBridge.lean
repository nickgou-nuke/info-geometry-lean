/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.Drazin
import InfoGeometry.Synthesis.CovariantSouriauBakamjianThomasBridge
import InfoGeometry.Synthesis.DrazinMoorePenroseCoreBridge
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Goldstone normal form, Thouless–Valatin pairing, BT Casimirs, and Krein reflections

This file proves exact finite-dimensional algebraic statements for:
1. A supplied index-two Goldstone block, its nilpotent `M Q_rad` radical coupling interface,
   and inverse Thouless–Valatin inertia extraction;
2. Covariant Bakamjian–Thomas Casimir identities, strict separation between internal `g_{±2}`
   pair operators and macroscopic Poincaré translations `P_μ`, and the `N ≥ 3` Bakamjian–Thomas
   cluster-separability boundary;
3. Non-null Householder reflections and Cayley rotors in a real bilinear form.
-/

noncomputable section

namespace InfoGeometry.Synthesis.GoldstoneThoulessValatinBakamjianBridge

open scoped Matrix
open InfoGeometry.Canonical.Drazin

section MatrixNoncommWitnesses

/-- Closed Trap T16 non-commutativity witness for `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem mat2_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A := by
  refine ⟨!![0, 1; 0, 0], !![0, 0; 1, 0], ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00

/-- Closed Trap T16 non-commutativity witness for `Matrix (Fin 3) (Fin 3) ℝ`. -/
theorem mat3_noncomm_witness :
    ∃ A B : Matrix (Fin 3) (Fin 3) ℝ, A * B ≠ B * A := by
  refine ⟨Matrix.single 0 1 1, Matrix.single 1 0 1, ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 0) h
  simp [Matrix.mul_apply, Matrix.single_apply] at h00

/-- Closed Trap T16 non-commutativity witness for `Matrix (Fin 5) (Fin 5) ℝ`. -/
theorem mat5_noncomm_witness :
    ∃ A B : Matrix (Fin 5) (Fin 5) ℝ, A * B ≠ B * A := by
  refine ⟨Matrix.single 0 1 1, Matrix.single 1 0 1, ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 5) (Fin 5) ℝ => M 0 0) h
  simp [Matrix.mul_apply, Matrix.single_apply] at h00

end MatrixNoncommWitnesses

/-! ## A. A supplied index-two Goldstone block and its Drazin radical -/

section GoldstoneNormalForm

/-- Canonical length-two nilpotent block with inverse inertia `κ` in the upper-right entry. -/
def tvGoldstoneBlock (κ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![0, κ; 0, 0]

/-- Canonical two-dimensional symplectic matrix, with the convention used in the pairing below. -/
def tvSymplectic2 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]

def tvGoldstoneP : Fin 2 → ℝ := ![1, 0]
def tvGoldstoneQ : Fin 2 → ℝ := ![0, 1]

theorem tvGoldstoneBlock_sq_zero (κ : ℝ) :
    tvGoldstoneBlock κ * tvGoldstoneBlock κ = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tvGoldstoneBlock, Matrix.mul_apply, Fin.sum_univ_two]

/-- The nilpotent block has Drazin inverse zero under the repository's index convention
`a^(k+1) D = a^k`, with `k = 2`. -/
theorem tvGoldstoneBlock_drazin_zero (κ : ℝ) :
    IsDrazinInverse (tvGoldstoneBlock κ) 0 2 := by
  apply IsDrazinInverse.mk
  · simp
  · simp
  · have h₂ := tvGoldstoneBlock_sq_zero κ
    calc
      tvGoldstoneBlock κ ^ (2 + 1) * 0 = 0 := by simp
      _ = tvGoldstoneBlock κ ^ 2 := by simpa [pow_two] using h₂.symm

theorem tvGoldstoneBlock_core_zero (κ : ℝ) :
    IsDrazinInverse.projection (tvGoldstoneBlock κ) 0 = 0 := by
  simp [IsDrazinInverse.projection]

theorem tvGoldstoneBlock_radical_projector_one (κ : ℝ) :
    IsDrazinInverse.complementaryProjection (tvGoldstoneBlock κ) 0 = 1 := by
  simp [IsDrazinInverse.complementaryProjection, IsDrazinInverse.projection]

/-- On this nilpotent normal form the Drazin radical operator `M Qrad` is exactly `M`. -/
theorem tvGoldstoneBlock_radical_eq (κ : ℝ) :
    IsDrazinInverse.fittingNilpotentPart (tvGoldstoneBlock κ) 0 = tvGoldstoneBlock κ := by
  simp [IsDrazinInverse.fittingNilpotentPart,
    IsDrazinInverse.complementaryProjection, IsDrazinInverse.projection]

/-- `κ ≠ 0` makes the displayed nilpotent block have exact nilpotency index two. -/
theorem tvGoldstoneBlock_exact_index_two {κ : ℝ} (hκ : κ ≠ 0) :
    tvGoldstoneBlock κ * tvGoldstoneBlock κ = 0 ∧ tvGoldstoneBlock κ ≠ 0 := by
  refine ⟨tvGoldstoneBlock_sq_zero κ, ?_⟩
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simpa [tvGoldstoneBlock] using hκ (by simpa [tvGoldstoneBlock] using h01)

theorem tvGoldstoneBlock_actions (κ : ℝ) :
    Matrix.mulVec (tvGoldstoneBlock κ) tvGoldstoneP = 0 ∧
    Matrix.mulVec (tvGoldstoneBlock κ) tvGoldstoneQ = κ • tvGoldstoneP := by
  constructor <;> ext i <;> fin_cases i <;>
    simp [tvGoldstoneBlock, tvGoldstoneP, tvGoldstoneQ, Matrix.mulVec]

/-- The exact radical flow is a one-parameter semigroup polynomial.  Its identification with
the matrix exponential is proved below for square-zero generators. -/
def nilpotentCollectiveFlow (N : Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ := 1 + t • N

/-- The analytic matrix exponential of a square-zero real matrix truncates exactly after
the linear term. -/
theorem matrix_exp_eq_one_add_smul_of_sq_zero
    {N : Matrix (Fin 2) (Fin 2) ℝ} (hN : N * N = 0) (t : ℝ) :
    NormedSpace.exp (t • N) = 1 + t • N := by
  have hsq : (t • N) ^ 2 = 0 := by
    rw [pow_two, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hN]
    simp
  have hpow : ∀ n : ℕ, n ∉ ({0, 1} : Finset ℕ) → (t • N) ^ n = 0 := by
    intro n hn
    have hn2 : 2 ≤ n := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hn2
    rw [hk, pow_add, hsq, zero_mul]
  rw [NormedSpace.exp_eq_tsum_rat]
  dsimp only
  rw [tsum_eq_sum (s := ({0, 1} : Finset ℕ)) (fun n hn => by
    rw [hpow n hn, smul_zero])]
  simp

/-- The displayed collective polynomial is exactly the analytic exponential on the supplied
square-zero radical. -/
theorem nilpotentCollectiveFlow_eq_exp
    {N : Matrix (Fin 2) (Fin 2) ℝ} (hN : N * N = 0) (t : ℝ) :
    nilpotentCollectiveFlow N t = NormedSpace.exp (t • N) := by
  rw [nilpotentCollectiveFlow, matrix_exp_eq_one_add_smul_of_sq_zero hN]

theorem tvGoldstoneBlock_exp (κ t : ℝ) :
    NormedSpace.exp (t • tvGoldstoneBlock κ) =
      1 + t • tvGoldstoneBlock κ :=
  matrix_exp_eq_one_add_smul_of_sq_zero (tvGoldstoneBlock_sq_zero κ) t

theorem nilpotentCollectiveFlow_zero (N : Matrix (Fin 2) (Fin 2) ℝ) :
    nilpotentCollectiveFlow N 0 = 1 := by
  simp [nilpotentCollectiveFlow]

theorem nilpotentCollectiveFlow_semigroup
    {N : Matrix (Fin 2) (Fin 2) ℝ} (hN : N * N = 0) (s t : ℝ) :
    nilpotentCollectiveFlow N s * nilpotentCollectiveFlow N t =
      nilpotentCollectiveFlow N (s + t) := by
  unfold nilpotentCollectiveFlow
  calc
    (1 + s • N) * (1 + t • N) =
        1 + s • N + t • N + (s * t) • (N * N) := by
          simp only [add_mul, mul_add, one_mul, mul_one,
            Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_add, smul_smul, mul_comm t s]
          abel
    _ = 1 + (s + t) • N := by
          rw [hN, smul_zero, add_zero, add_smul]
          abel

theorem tvGoldstoneBlock_flow_on_q (κ t : ℝ) :
    Matrix.mulVec (nilpotentCollectiveFlow (tvGoldstoneBlock κ) t) tvGoldstoneQ =
      tvGoldstoneQ + (t * κ) • tvGoldstoneP := by
  ext i
  fin_cases i <;>
    simp [nilpotentCollectiveFlow, tvGoldstoneBlock, tvGoldstoneP, tvGoldstoneQ,
      Matrix.mulVec, dotProduct]

/-- Pairing the radical displacement with the symplectic image of `q` reads off `κ`,
the inverse Thouless–Valatin inertia in this canonical convention. -/
theorem tvGoldstoneBlock_extract_inverse_inertia (κ : ℝ) :
    dotProduct (Matrix.mulVec (tvGoldstoneBlock κ) tvGoldstoneQ)
      (Matrix.mulVec tvSymplectic2 tvGoldstoneQ) = κ := by
  simp [tvGoldstoneBlock, tvSymplectic2, tvGoldstoneQ, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two]

end GoldstoneNormalForm

/-! ## B. Covariant Bakamjian–Thomas mass-shell and Pauli–Lubanski identities -/

section BakamjianThomas

def btMomentumSquared (P : Fin 3 → ℝ) : ℝ := ∑ i : Fin 3, (P i) ^ 2
def btSpinSquared (j : Fin 3 → ℝ) : ℝ := ∑ i : Fin 3, (j i) ^ 2
def btMomentumSpin (P j : Fin 3 → ℝ) : ℝ := ∑ i : Fin 3, P i * j i
def btEnergy (M : ℝ) (P : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (M ^ 2 + btMomentumSquared P)
def btPauliLubanskiTime (P j : Fin 3 → ℝ) : ℝ := btMomentumSpin P j
def btPauliLubanskiSpace (M : ℝ) (P j : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => M * j i + (btMomentumSpin P j / (btEnergy M P + M)) * P i

/-- For positive invariant mass, the BT formulas satisfy the exact mass shell, orthogonality,
and Pauli–Lubanski quadratic identity for arbitrary momentum and intrinsic spin vectors. -/
theorem bakamjianThomas_covariant_casimirs
    (M : ℝ) (hM : 0 < M) (P j : Fin 3 → ℝ) :
    btEnergy M P ^ 2 - btMomentumSquared P = M ^ 2 ∧
    btPauliLubanskiTime P j * btEnergy M P -
      (∑ i : Fin 3, btPauliLubanskiSpace M P j i * P i) = 0 ∧
    btPauliLubanskiTime P j ^ 2 -
      (∑ i : Fin 3, (btPauliLubanskiSpace M P j i) ^ 2) =
        -(M ^ 2 * btSpinSquared j) := by
  let Psq := btMomentumSquared P
  let jsq := btSpinSquared j
  let Pj := btMomentumSpin P j
  let E := btEnergy M P
  let W0 := btPauliLubanskiTime P j
  let W := btPauliLubanskiSpace M P j
  have hPsq_nn : 0 ≤ Psq := by
    dsimp [Psq, btMomentumSquared]
    exact Finset.sum_nonneg fun i _ => sq_nonneg (P i)
  have hE_sq : E ^ 2 = M ^ 2 + Psq := by
    dsimp [E, btEnergy, Psq]
    exact Real.sq_sqrt (by positivity)
  have hE_nn : 0 ≤ E := by dsimp [E, btEnergy]; exact Real.sqrt_nonneg _
  have hEM_pos : 0 < E + M := add_pos_of_nonneg_of_pos hE_nn hM
  have hEM_ne : E + M ≠ 0 := ne_of_gt hEM_pos
  have hPsq_eq : Psq = E ^ 2 - M ^ 2 := by linarith
  have hWP : ∑ i : Fin 3, W i * P i =
      M * Pj + (Pj / (E + M)) * Psq := by
    dsimp [W, btPauliLubanskiSpace, Pj, btMomentumSpin]
    calc
      ∑ i : Fin 3, (M * j i + (btMomentumSpin P j / (btEnergy M P + M)) * P i) * P i
          = ∑ i : Fin 3,
              (M * (P i * j i) + (btMomentumSpin P j / (btEnergy M P + M)) * (P i) ^ 2) := by
                apply Finset.sum_congr rfl
                intro i _
                ring
      _ = M * Pj + (Pj / (E + M)) * Psq := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
            simp [Pj, Psq, btMomentumSpin, btMomentumSquared, E, btEnergy]
  have hWsq : ∑ i : Fin 3, (W i) ^ 2 =
      M ^ 2 * jsq + 2 * M * (Pj / (E + M)) * Pj + (Pj / (E + M)) ^ 2 * Psq := by
    dsimp [W, btPauliLubanskiSpace]
    calc
      ∑ i : Fin 3, (M * j i + (btMomentumSpin P j / (btEnergy M P + M)) * P i) ^ 2
          = ∑ i : Fin 3,
              (M ^ 2 * (j i) ^ 2 +
                2 * M * (btMomentumSpin P j / (btEnergy M P + M)) * (P i * j i) +
                (btMomentumSpin P j / (btEnergy M P + M)) ^ 2 * (P i) ^ 2) := by
                  apply Finset.sum_congr rfl
                  intro i _
                  ring
      _ = M ^ 2 * jsq + 2 * M * (Pj / (E + M)) * Pj +
            (Pj / (E + M)) ^ 2 * Psq := by
              rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
                ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
              simp [jsq, Psq, Pj, btSpinSquared, btMomentumSquared, btMomentumSpin,
                E, btEnergy]
  refine ⟨by linarith, ?_, ?_⟩
  · rw [hWP, hPsq_eq]
    dsimp [W0, btPauliLubanskiTime, Pj]
    field_simp [hEM_ne]
    ring
  · rw [hWsq, hPsq_eq]
    dsimp [W0, btPauliLubanskiTime, jsq, Pj]
    field_simp [hEM_ne]
    ring

end BakamjianThomas

/-! ## C. Krein Cayley chart and non-null Householder reflections -/

section KreinHouseholderAtlas

variable {n : ℕ}

/-- Rational Cayley rotor on a finite real matrix carrier. -/
def kreinCayleyRotor (B : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 - B) * (1 + B)⁻¹

private theorem matrix_inv_mul_of_isUnit {U : Matrix (Fin n) (Fin n) ℝ} (hU : IsUnit U) :
    U⁻¹ * U = 1 :=
  Matrix.nonsing_inv_mul U ((Matrix.isUnit_iff_isUnit_det U).mp hU)

private theorem matrix_mul_inv_of_isUnit {U : Matrix (Fin n) (Fin n) ℝ} (hU : IsUnit U) :
    U * U⁻¹ = 1 :=
  Matrix.mul_nonsing_inv U ((Matrix.isUnit_iff_isUnit_det U).mp hU)

/-- A skew-adjoint infinitesimal generator for a (possibly indefinite) bilinear form has
an isometric Cayley rotor whenever its chart denominator is invertible. -/
theorem kreinCayleyRotor_preserves_form
    (η B : Matrix (Fin n) (Fin n) ℝ)
    (hB : B.transpose * η + η * B = 0)
    (hU : IsUnit (1 + B)) :
    (kreinCayleyRotor B).transpose * η * kreinCayleyRotor B = η := by
  let U : Matrix (Fin n) (Fin n) ℝ := 1 + B
  let V : Matrix (Fin n) (Fin n) ℝ := U⁻¹
  have hV_left : V * U = 1 := by
    dsimp [V, U]
    exact matrix_inv_mul_of_isUnit hU
  have hV_right : U * V = 1 := by
    dsimp [V, U]
    exact matrix_mul_inv_of_isUnit hU
  have hVtranspose_left : V.transpose * U.transpose = 1 := by
    have h := congrArg Matrix.transpose hV_right
    simpa only [Matrix.transpose_mul, Matrix.transpose_one] using h
  have hform : (1 - B).transpose * η * (1 - B) =
      (1 + B).transpose * η * (1 + B) := by
    rw [Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_one]
    calc
      (1 - B.transpose) * η * (1 - B)
          = η - (B.transpose * η + η * B) + B.transpose * η * B := by noncomm_ring
      _ = η + (B.transpose * η + η * B) + B.transpose * η * B := by
          rw [hB, sub_zero, add_zero]
      _ = (1 + B.transpose) * η * (1 + B) := by noncomm_ring
  change ((1 - B) * (1 + B)⁻¹).transpose * η *
      ((1 - B) * (1 + B)⁻¹) = η
  calc
    ((1 - B) * (1 + B)⁻¹).transpose * η * ((1 - B) * (1 + B)⁻¹)
        = V.transpose * ((1 - B).transpose * η * (1 - B)) * V := by
            dsimp [V, U]
            rw [Matrix.transpose_mul]
            noncomm_ring
    _ = V.transpose * ((1 + B).transpose * η * (1 + B)) * V := by rw [hform]
    _ = (V.transpose * (1 + B).transpose) * η * ((1 + B) * V) := by noncomm_ring
    _ = η := by rw [hVtranspose_left, hV_right]; noncomm_ring

/-- A Cayley rotor `(1-B)(1+B)⁻¹` has no nonzero `-1` eigenvector whenever its chart
denominator is invertible. -/
theorem kreinCayleyRotor_no_neg_one_eigenvector
    (B : Matrix (Fin n) (Fin n) ℝ) (hU : IsUnit (1 + B))
    (v : Matrix (Fin n) (Fin 1) ℝ)
    (hSv : kreinCayleyRotor B * v = -v) : v = 0 := by
  let U : Matrix (Fin n) (Fin n) ℝ := 1 + B
  let V : Matrix (Fin n) (Fin n) ℝ := U⁻¹
  have hVright : U * V = 1 := by
    dsimp [V, U]
    exact matrix_mul_inv_of_isUnit hU
  have hSadd : kreinCayleyRotor B + 1 = (2 : ℝ) • V := by
    change (1 - B) * V + 1 = (2 : ℝ) • V
    calc
      (1 - B) * V + 1 = (1 - B) * V + U * V := by rw [hVright]
      _ = ((1 - B) + (1 + B)) * V := by rw [← Matrix.add_mul]
      _ = ((2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) * V := by
        congr 1
        ext i j
        by_cases hij : i = j
        · simp [hij]; ring
        · simp [hij]
      _ = (2 : ℝ) • V := by rw [Matrix.smul_mul, Matrix.one_mul]
  have hsum : (kreinCayleyRotor B + 1) * v = 0 := by
    calc
      (kreinCayleyRotor B + 1) * v = kreinCayleyRotor B * v + (1 : Matrix (Fin n) (Fin n) ℝ) * v := by
        rw [Matrix.add_mul]
      _ = -v + v := by simp [hSv]
      _ = 0 := by abel
  have hVv : (2 : ℝ) • (V * v) = 0 := by
    calc
      (2 : ℝ) • (V * v) = ((2 : ℝ) • V) * v := by rw [← Matrix.smul_mul]
      _ = (kreinCayleyRotor B + 1) * v := by rw [hSadd]
      _ = 0 := hsum
  have hVvzero : V * v = 0 := by
    ext i j
    fin_cases j
    have hentry := congrArg (fun M : Matrix (Fin n) (Fin 1) ℝ => M i 0) hVv
    have hentry' : (2 : ℝ) * (V * v) i 0 = 0 := by simpa using hentry
    have hzero : (V * v) i 0 = 0 := (mul_eq_zero.mp hentry').resolve_left (by norm_num)
    simpa using hzero
  have hv : U * (V * v) = v := by
    calc
      U * (V * v) = (U * V) * v := by rw [Matrix.mul_assoc]
      _ = v := by rw [hVright]; simp
  calc
    v = U * (V * v) := hv.symm
    _ = 0 := by rw [hVvzero]; simp

/-- Krein-Householder reflection in the non-null line generated by `u`:
`R = I - (2/q) u (uᵀη)`. -/
def kreinHouseholder (η : Matrix (Fin n) (Fin n) ℝ)
    (u : Matrix (Fin n) (Fin 1) ℝ) (q : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  1 - (2 / q) • (u * (u.transpose * η))

/-- The Householder element is an involutive Krein isometry and sends its defining non-null
vector to its negative.  This exhibits the `-1` eigendirection omitted by a single Cayley chart. -/
theorem kreinHouseholder_properties
    (η : Matrix (Fin n) (Fin n) ℝ) (hη : η.transpose = η)
    (u : Matrix (Fin n) (Fin 1) ℝ) (q : ℝ) (hq : q ≠ 0)
    (hnorm : (u.transpose * η * u) 0 0 = q) :
    let R := kreinHouseholder η u q
    R * R = 1 ∧ R.transpose * η * R = η ∧ R * u = -u ∧ u ≠ 0 := by
  intro R
  let A : Matrix (Fin n) (Fin n) ℝ := u * (u.transpose * η)
  have huηu : u.transpose * η * u = q • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j
    fin_cases i
    fin_cases j
    simp [hnorm]
  have hA2 : A * A = q • A := by
    dsimp [A]
    calc
      (u * (u.transpose * η)) * (u * (u.transpose * η)) =
          u * ((u.transpose * η * u) * (u.transpose * η)) := by
            simp only [Matrix.mul_assoc]
      _ = u * ((q • (1 : Matrix (Fin 1) (Fin 1) ℝ)) * (u.transpose * η)) := by rw [huηu]
      _ = q • (u * (u.transpose * η)) := by
            rw [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul]
  have hRR : R * R = 1 := by
    change (1 - (2 / q) • A) * (1 - (2 / q) • A) = 1
    calc
      (1 - (2 / q) • A) * (1 - (2 / q) • A) =
          1 - (2 / q) • A - (2 / q) • A + ((2 / q) * (2 / q)) • (A * A) := by
            simp only [sub_mul, mul_sub, one_mul, mul_one,
              Matrix.smul_mul, Matrix.mul_smul, smul_smul]
            abel
      _ = 1 - (2 / q) • A - (2 / q) • A + ((2 / q) * (2 / q) * q) • A := by
            rw [hA2, smul_smul]
      _ = 1 := by
            have h4 : (2 / q) * (2 / q) * q = (2 / q) + (2 / q) := by
              field_simp [hq]
              ring
            rw [h4, add_smul]
            abel
  have hAtη : A.transpose * η = η * A := by
    dsimp [A]
    calc
      (u * (u.transpose * η)).transpose * η
          = (u.transpose * η).transpose * u.transpose * η := by
              rw [Matrix.transpose_mul]
      _ = (η.transpose * u.transpose.transpose) * u.transpose * η := by
            rw [Matrix.transpose_mul]
      _ = η * (u * (u.transpose * η)) := by
            rw [Matrix.transpose_transpose, hη]
            simp only [Matrix.mul_assoc]
  have hRtη : R.transpose * η = η * R := by
    change (1 - (2 / q) • A).transpose * η = η * (1 - (2 / q) • A)
    rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul,
      sub_mul, mul_sub, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, hAtη]
  have hiso : R.transpose * η * R = η := by
    calc
      R.transpose * η * R = η * R * R := by rw [hRtη]
      _ = η * (R * R) := by rw [Matrix.mul_assoc]
      _ = η := by rw [hRR, Matrix.mul_one]
  have hAu : A * u = q • u := by
    dsimp [A]
    calc
      (u * (u.transpose * η)) * u = u * (u.transpose * η * u) := by
        simp only [Matrix.mul_assoc]
      _ = u * (q • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by rw [huηu]
      _ = q • u := by rw [Matrix.mul_smul, Matrix.mul_one]
  have heig : R * u = -u := by
    change (1 - (2 / q) • A) * u = -u
    calc
      (1 - (2 / q) • A) * u = u - (2 / q) • (A * u) := by
        rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul]
      _ = u - (2 / q) • (q • u) := by rw [hAu]
      _ = u - (2 : ℝ) • u := by
        rw [smul_smul, show (2 / q) * q = 2 by field_simp [hq]]
      _ = -u := by
        rw [show (2 : ℝ) = 1 + 1 by ring, add_smul, one_smul]
        abel
  have hune : u ≠ 0 := by
    intro hu
    apply hq
    have hzero : (0 : ℝ) = q := by simpa [hu] using hnorm
    exact hzero.symm
  exact ⟨hRR, hiso, heig, hune⟩

/-- A non-null Householder reflection is outside every single Cayley chart: its defining
nonzero vector is a `-1` eigenvector, which Cayley rotors cannot have. -/
theorem kreinHouseholder_not_cayley
    (η : Matrix (Fin n) (Fin n) ℝ) (hη : η.transpose = η)
    (u : Matrix (Fin n) (Fin 1) ℝ) (q : ℝ) (hq : q ≠ 0)
    (hnorm : (u.transpose * η * u) 0 0 = q)
    (B : Matrix (Fin n) (Fin n) ℝ) (hU : IsUnit (1 + B)) :
    kreinHouseholder η u q ≠ kreinCayleyRotor B := by
  intro hEq
  have hprops := kreinHouseholder_properties η hη u q hq hnorm
  have heig : kreinHouseholder η u q * u = -u := hprops.2.2.1
  have hune : u ≠ 0 := hprops.2.2.2
  have hS : kreinCayleyRotor B * u = -u := by rw [← hEq]; exact heig
  exact hune (kreinCayleyRotor_no_neg_one_eigenvector B hU u hS)

/-- A non-null Householder reflection has determinant `-1`; the proof uses the
Weinstein–Aronszajn determinant identity for the rank-one update. -/
theorem kreinHouseholder_det
    (η : Matrix (Fin n) (Fin n) ℝ)
    (u : Matrix (Fin n) (Fin 1) ℝ) (q : ℝ) (hq : q ≠ 0)
    (hnorm : (u.transpose * η * u) 0 0 = q) :
    (kreinHouseholder η u q).det = -1 := by
  let V : Matrix (Fin 1) (Fin n) ℝ := u.transpose * η
  have huηu : V * u = q • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j
    fin_cases i
    fin_cases j
    simp [V, hnorm]
  have hscalar : (2 / q) * q = 2 := by
    field_simp [hq]
  have hsmall :
      (1 : Matrix (Fin 1) (Fin 1) ℝ) - ((2 / q) • V) * u =
        (-1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    calc
      (1 : Matrix (Fin 1) (Fin 1) ℝ) - ((2 / q) • V) * u =
          1 - (2 / q) • (V * u) := by rw [Matrix.smul_mul]
      _ = 1 - (2 / q) • (q • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by rw [huηu]
      _ = -1 := by
        rw [smul_smul, hscalar]
        ext i j
        fin_cases i
        fin_cases j
        norm_num
  change (1 - (2 / q) • (u * (u.transpose * η))).det = -1
  calc
    (1 - (2 / q) • (u * (u.transpose * η))).det =
        (1 - u * ((2 / q) • V)).det := by
          rw [Matrix.mul_smul]
    _ = (1 - ((2 / q) • V) * u).det := Matrix.det_one_sub_mul_comm _ _
    _ = (-1 : Matrix (Fin 1) (Fin 1) ℝ).det := by rw [hsmall]
    _ = -1 := by simp

/-- A reflection followed by any Krein isometry remains a Krein isometry. -/
theorem pin_chart_preserves_krein_form
    (η R S : Matrix (Fin n) (Fin n) ℝ)
    (hR : R.transpose * η * R = η) (hS : S.transpose * η * S = η) :
    (R * S).transpose * η * (R * S) = η := by
  calc
    (R * S).transpose * η * (R * S) =
        S.transpose * (R.transpose * η * R) * S := by
          rw [Matrix.transpose_mul]
          noncomm_ring
    _ = η := by rw [hR, hS]

end KreinHouseholderAtlas

/-! ## D. Nilpotent `M Q_rad` Thouless–Valatin coupling interface -/

section RadCouplingInterface

/-- Radical coupling operator `M Q_rad = M (1 - M M^D)` associated to a Drazin inverse pair. -/
def radCoupling {A : Type*} [Ring A] (M MD : A) : A :=
  M * IsDrazinInverse.complementaryProjection M MD

/-- At Drazin index 2, the radical coupling `M Q_rad` is strictly square-zero. -/
theorem radCoupling_sq_zero_of_index2 {A : Type*} [Ring A] {M MD : A}
    (hD : IsDrazinInverse M MD 2) :
    radCoupling M MD * radCoupling M MD = 0 := by
  have hQcomm : IsDrazinInverse.complementaryProjection M MD * M =
      M * IsDrazinInverse.complementaryProjection M MD :=
    IsDrazinInverse.complementaryProjection_comm_self hD
  have hQidem : IsDrazinInverse.complementaryProjection M MD *
      IsDrazinInverse.complementaryProjection M MD =
      IsDrazinInverse.complementaryProjection M MD :=
    IsDrazinInverse.complementaryProjection_is_idempotent hD
  have hM2Q : M ^ 2 * IsDrazinInverse.complementaryProjection M MD = 0 :=
    IsDrazinInverse.power_mul_complementaryProjection_eq_zero hD
  unfold radCoupling
  calc
    (M * IsDrazinInverse.complementaryProjection M MD) *
        (M * IsDrazinInverse.complementaryProjection M MD)
        = M * (IsDrazinInverse.complementaryProjection M MD * M) *
            IsDrazinInverse.complementaryProjection M MD := by noncomm_ring
    _ = (M * M) * (IsDrazinInverse.complementaryProjection M MD *
            IsDrazinInverse.complementaryProjection M MD) := by
          rw [hQcomm]; noncomm_ring
    _ = M ^ 2 * IsDrazinInverse.complementaryProjection M MD := by
          rw [hQidem, pow_two]
    _ = 0 := hM2Q

/-- On any ring over `ℝ`, the index-2 radical coupling generates a one-parameter additive flow. -/
theorem radCoupling_nilpotentFlow {A : Type*} [Ring A] [Algebra ℝ A] {M MD : A}
    (hD : IsDrazinInverse M MD 2) (s t : ℝ) :
    (1 + s • radCoupling M MD) * (1 + t • radCoupling M MD) =
      1 + (s + t) • radCoupling M MD := by
  have hsq := radCoupling_sq_zero_of_index2 hD
  calc
    (1 + s • radCoupling M MD) * (1 + t • radCoupling M MD)
        = 1 + s • radCoupling M MD + t • radCoupling M MD +
            (s * t) • (radCoupling M MD * radCoupling M MD) := by
              simp only [add_mul, mul_add, one_mul, mul_one,
                Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_add, smul_smul, mul_comm t s]
              abel
    _ = 1 + (s + t) • radCoupling M MD := by
          rw [hsq, smul_zero, add_zero, add_smul]
          abel

/-- On the canonical `2 × 2` Goldstone block, `nilpotentCollectiveFlow` of `radCoupling`
satisfies the semigroup law. -/
theorem tvGoldstoneBlock_radCoupling_semigroup (κ s t : ℝ) :
    nilpotentCollectiveFlow (radCoupling (tvGoldstoneBlock κ) 0) s *
        nilpotentCollectiveFlow (radCoupling (tvGoldstoneBlock κ) 0) t =
      nilpotentCollectiveFlow (radCoupling (tvGoldstoneBlock κ) 0) (s + t) :=
  nilpotentCollectiveFlow_semigroup
    (radCoupling_sq_zero_of_index2 (tvGoldstoneBlock_drazin_zero κ)) s t

/-- Block stability matrix combining a `1 × 1` core block `Mc` and a `2 × 2` Thouless–Valatin
Goldstone block `tvGoldstoneBlock κ`, reindexed to `Matrix (Fin 3) (Fin 3) ℝ`. -/
def blockTVStability (Mc : Matrix (Fin 1) (Fin 1) ℝ) (κ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks Mc 0 0 (tvGoldstoneBlock κ))

/-- Matching `3 × 3` Drazin inverse candidate with `c_inv` on the `1 × 1` core block. -/
def blockTVDrazin (c_inv : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks !![c_inv] 0 0 (0 : Matrix (Fin 2) (Fin 2) ℝ))

private lemma reindex_fromBlocks_eq (a : ℝ) (B : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks !![a] 0 0 B) =
      !![a, 0, 0; 0, B 0 0, B 0 1; 0, B 1 0, B 1 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private lemma fin1_mat_eq (Mc : Matrix (Fin 1) (Fin 1) ℝ) : Mc = !![Mc 0 0] := by
  ext i j
  fin_cases i
  fin_cases j
  rfl

/-- `blockTVStability` and `blockTVDrazin` form an exact index-2 Drazin pair whenever
`Mc 0 0 * c_inv = 1`. -/
theorem blockTVStability_isDrazinInverse {Mc : Matrix (Fin 1) (Fin 1) ℝ} {c_inv : ℝ}
    (hc : Mc 0 0 * c_inv = 1) (κ : ℝ) :
    IsDrazinInverse (blockTVStability Mc κ) (blockTVDrazin c_inv) 2 := by
  have hc' : c_inv * Mc 0 0 = 1 := by rw [mul_comm]; exact hc
  have hM : blockTVStability Mc κ = !![Mc 0 0, 0, 0; 0, 0, κ; 0, 0, 0] := by
    unfold blockTVStability
    rw [fin1_mat_eq Mc, reindex_fromBlocks_eq]
    simp [tvGoldstoneBlock]
  have hD : blockTVDrazin c_inv = !![c_inv, 0, 0; 0, 0, 0; 0, 0, 0] := by
    unfold blockTVDrazin
    rw [reindex_fromBlocks_eq]
    simp
  rw [hM, hD]
  apply IsDrazinInverse.mk
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, hc, hc']
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, hc']
  · rw [pow_succ, pow_two]
    have hc3 : Mc 0 0 * Mc 0 0 * Mc 0 0 * c_inv = Mc 0 0 * Mc 0 0 := by
      rw [mul_assoc (Mc 0 0 * Mc 0 0) (Mc 0 0) c_inv, hc, mul_one]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, hc3]

/-- On `blockTVStability`, `radCoupling` isolates the `2 × 2` Goldstone block `tvGoldstoneBlock κ`
on `im Q_rad`. -/
theorem blockTVStability_radCoupling {Mc : Matrix (Fin 1) (Fin 1) ℝ} {c_inv : ℝ}
    (hc : Mc 0 0 * c_inv = 1) (κ : ℝ) :
    radCoupling (blockTVStability Mc κ) (blockTVDrazin c_inv) =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 (tvGoldstoneBlock κ)) := by
  have hM : blockTVStability Mc κ = !![Mc 0 0, 0, 0; 0, 0, κ; 0, 0, 0] := by
    unfold blockTVStability
    rw [fin1_mat_eq Mc, reindex_fromBlocks_eq]
    simp [tvGoldstoneBlock]
  have hD : blockTVDrazin c_inv = !![c_inv, 0, 0; 0, 0, 0; 0, 0, 0] := by
    unfold blockTVDrazin
    rw [reindex_fromBlocks_eq]
    simp
  have hR : Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 (tvGoldstoneBlock κ)) =
      !![0, 0, 0; 0, 0, κ; 0, 0, 0] := by
    rw [show (0 : Matrix (Fin 1) (Fin 1) ℝ) = !![(0 : ℝ)] by ext i j; fin_cases i; fin_cases j; rfl]
    rw [reindex_fromBlocks_eq]
    simp [tvGoldstoneBlock]
  unfold radCoupling IsDrazinInverse.complementaryProjection IsDrazinInverse.projection
  rw [hM, hD, hR]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, hc]

/-- Applying `radCoupling` on the radical vector `q_rad = Q_rad *ᵥ ![0, 0, 1]` and pairing
against the radical symplectic matrix extracts the inverse Thouless–Valatin inertia `κ`. -/
theorem blockTVStability_extract_inertia_on_rad {Mc : Matrix (Fin 1) (Fin 1) ℝ} {c_inv : ℝ}
    (hc : Mc 0 0 * c_inv = 1) (κ : ℝ) :
    let M := blockTVStability Mc κ
    let MD := blockTVDrazin c_inv
    let Qrad := IsDrazinInverse.complementaryProjection M MD
    let q_rad : Fin 3 → ℝ := Qrad *ᵥ ![0, 0, 1]
    let ω_rad : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 tvSymplectic2)
    dotProduct ((radCoupling M MD) *ᵥ q_rad) (ω_rad *ᵥ q_rad) = κ := by
  intro M MD Qrad q_rad ω_rad
  have hM : blockTVStability Mc κ = !![Mc 0 0, 0, 0; 0, 0, κ; 0, 0, 0] := by
    unfold blockTVStability
    rw [fin1_mat_eq Mc, reindex_fromBlocks_eq]
    simp [tvGoldstoneBlock]
  have hD : blockTVDrazin c_inv = !![c_inv, 0, 0; 0, 0, 0; 0, 0, 0] := by
    unfold blockTVDrazin
    rw [reindex_fromBlocks_eq]
    simp
  have hrad : radCoupling M MD = !![0, 0, 0; 0, 0, κ; 0, 0, 0] := by
    dsimp [M, MD]
    rw [blockTVStability_radCoupling hc κ,
      show (0 : Matrix (Fin 1) (Fin 1) ℝ) = !![(0 : ℝ)] by ext i j; fin_cases i; fin_cases j; rfl,
      reindex_fromBlocks_eq]
    simp [tvGoldstoneBlock]
  have hω : ω_rad = !![0, 0, 0; 0, 0, 1; 0, -1, 0] := by
    change Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 tvSymplectic2) =
      !![0, 0, 0; 0, 0, 1; 0, -1, 0]
    rw [show (0 : Matrix (Fin 1) (Fin 1) ℝ) = !![(0 : ℝ)] by ext i j; fin_cases i; fin_cases j; rfl,
      reindex_fromBlocks_eq]
    simp [tvSymplectic2]
  have hq : q_rad = ![0, 0, 1] := by
    dsimp [q_rad, Qrad, M, MD, IsDrazinInverse.complementaryProjection, IsDrazinInverse.projection]
    rw [hM, hD]
    ext i
    fin_cases i <;>
      simp [Matrix.mulVec, hc]
  rw [hrad, hq, hω]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

end RadCouplingInterface

/-! ## E. Internal `g_{±2}` vs. macroscopic translations `P_μ` separation -/

section PairPoincareSeparationSection

/-- Operator-algebraic separation carrier between non-abelian internal `g_{±2}` pair operators
`(E_pair, F_pair, H_0)` and four linearly independent, mutually commuting macroscopic
Poincaré translations `P_μ`. -/
structure PairPoincareSeparation (A : Type*) [Ring A] [Algebra ℝ A] where
  E_pair : A
  F_pair : A
  H_0 : A
  P : Fin 4 → A
  comm_H_E : H_0 * E_pair - E_pair * H_0 = (2 : ℝ) • E_pair
  comm_H_F : H_0 * F_pair - F_pair * H_0 = -(2 : ℝ) • F_pair
  comm_E_F : E_pair * F_pair - F_pair * E_pair = H_0
  noncomm_EF : E_pair * F_pair ≠ F_pair * E_pair
  P_linIndep : LinearIndependent ℝ P
  comm_PP : ∀ μ ν : Fin 4, P μ * P ν = P ν * P μ
  comm_P_E : ∀ μ : Fin 4, P μ * E_pair = E_pair * P μ
  comm_P_F : ∀ μ : Fin 4, P μ * F_pair = F_pair * P μ

/-- Macroscopic translations commute with the internal Cartan operator `H_0 = [E_pair, F_pair]`. -/
theorem PairPoincareSeparation.comm_P_H0 {A : Type*} [Ring A] [Algebra ℝ A]
    (sep : PairPoincareSeparation A) (μ : Fin 4) :
    sep.P μ * sep.H_0 = sep.H_0 * sep.P μ := by
  rw [← sep.comm_E_F]
  calc
    sep.P μ * (sep.E_pair * sep.F_pair - sep.F_pair * sep.E_pair)
        = (sep.P μ * sep.E_pair) * sep.F_pair - (sep.P μ * sep.F_pair) * sep.E_pair := by
            noncomm_ring
    _ = (sep.E_pair * sep.P μ) * sep.F_pair - (sep.F_pair * sep.P μ) * sep.E_pair := by
          rw [sep.comm_P_E μ, sep.comm_P_F μ]
    _ = sep.E_pair * (sep.P μ * sep.F_pair) - sep.F_pair * (sep.P μ * sep.E_pair) := by
          noncomm_ring
    _ = sep.E_pair * (sep.F_pair * sep.P μ) - sep.F_pair * (sep.E_pair * sep.P μ) := by
          rw [sep.comm_P_F μ, sep.comm_P_E μ]
    _ = (sep.E_pair * sep.F_pair - sep.F_pair * sep.E_pair) * sep.P μ := by
          noncomm_ring

/-- Because `Algebra.adjoin ℝ (Set.range sep.P)` is commutative while `E_pair` and `F_pair` do
not commute, the internal `g_{±2}` pair operators cannot both lie in the macroscopic translation
subalgebra. -/
theorem PairPoincareSeparation.pair_not_both_in_translation_adjoin
    {A : Type*} [Ring A] [Algebra ℝ A] (sep : PairPoincareSeparation A) :
    ¬ (sep.E_pair ∈ Algebra.adjoin ℝ (Set.range sep.P) ∧
      sep.F_pair ∈ Algebra.adjoin ℝ (Set.range sep.P)) := by
  have hcomm_gen : ∀ μ : Fin 4, ∀ y ∈ Algebra.adjoin ℝ (Set.range sep.P),
      sep.P μ * y = y * sep.P μ := by
    intro μ y hy
    induction hy using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ⟨ν, rfl⟩
      exact sep.comm_PP μ ν
    | algebraMap r =>
      exact (Algebra.commutes r (sep.P μ)).symm
    | add x₁ x₂ _ _ hx₁ hx₂ =>
      calc
        sep.P μ * (x₁ + x₂) = sep.P μ * x₁ + sep.P μ * x₂ := by rw [mul_add]
        _ = x₁ * sep.P μ + x₂ * sep.P μ := by rw [hx₁, hx₂]
        _ = (x₁ + x₂) * sep.P μ := by rw [add_mul]
    | mul x₁ x₂ _ _ hx₁ hx₂ =>
      calc
        sep.P μ * (x₁ * x₂) = (sep.P μ * x₁) * x₂ := by noncomm_ring
        _ = (x₁ * sep.P μ) * x₂ := by rw [hx₁]
        _ = x₁ * (sep.P μ * x₂) := by noncomm_ring
        _ = x₁ * (x₂ * sep.P μ) := by rw [hx₂]
        _ = (x₁ * x₂) * sep.P μ := by noncomm_ring
  have hcomm_all : ∀ x ∈ Algebra.adjoin ℝ (Set.range sep.P),
      ∀ y ∈ Algebra.adjoin ℝ (Set.range sep.P), x * y = y * x := by
    intro x hx y hy
    induction hx using Algebra.adjoin_induction with
    | mem g hg =>
      rcases hg with ⟨μ, rfl⟩
      exact hcomm_gen μ y hy
    | algebraMap r =>
      exact Algebra.commutes r y
    | add x₁ x₂ _ _ hx₁ hx₂ =>
      calc
        (x₁ + x₂) * y = x₁ * y + x₂ * y := by rw [add_mul]
        _ = y * x₁ + y * x₂ := by rw [hx₁, hx₂]
        _ = y * (x₁ + x₂) := by rw [mul_add]
    | mul x₁ x₂ _ _ hx₁ hx₂ =>
      calc
        (x₁ * x₂) * y = x₁ * (x₂ * y) := by noncomm_ring
        _ = x₁ * (y * x₂) := by rw [hx₂]
        _ = (x₁ * y) * x₂ := by noncomm_ring
        _ = (y * x₁) * x₂ := by rw [hx₁]
        _ = y * (x₁ * x₂) := by noncomm_ring
  rintro ⟨hE, hF⟩
  exact sep.noncomm_EF (hcomm_all sep.E_pair hE sep.F_pair hF)

/-- Concrete non-vacuous inhabitant of `PairPoincareSeparation` on
`Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 5) (Fin 5) ℝ`. -/
def concretePairPoincareSeparation :
    PairPoincareSeparation (Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 5) (Fin 5) ℝ) where
  E_pair := (!![0, 1; 0, 0], 0)
  F_pair := (!![0, 0; 1, 0], 0)
  H_0 := (!![1, 0; 0, -1], 0)
  P μ := (0, Matrix.single 0 μ.succ 1)
  comm_H_E := by
    ext i j
    · fin_cases i <;> fin_cases j <;> simp
      norm_num
    · simp
  comm_H_F := by
    ext i j
    · fin_cases i <;> fin_cases j <;> simp
      norm_num
    · simp
  comm_E_F := by
    ext i j
    · fin_cases i <;> fin_cases j <;> simp
    · simp
  noncomm_EF := by
    intro h
    have h00 := congrArg
      (fun x : Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 5) (Fin 5) ℝ => x.1 0 0) h
    simp at h00
  P_linIndep := by
    rw [Fintype.linearIndependent_iff]
    intro c hc ν
    have h0 := congrArg
      (fun x : Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 5) (Fin 5) ℝ => x.2 0 ν.succ) hc
    simp only [Prod.snd_sum, Prod.snd_zero, Matrix.sum_apply] at h0
    have h0' : (∑ μ : Fin 4, c μ * if (0 : Fin 5) = 0 ∧ μ.succ = ν.succ then (1 : ℝ) else 0) =
        0 := by
      simpa [Matrix.single_apply] using h0
    have hsum : (∑ μ : Fin 4, c μ * if (0 : Fin 5) = 0 ∧ μ.succ = ν.succ then (1 : ℝ) else 0) =
        c ν := by
      rw [Finset.sum_eq_single ν]
      · simp
      · intro μ _ hμν
        have hsucc : μ.succ ≠ ν.succ := fun h => hμν (Fin.succ_inj.mp h)
        simp [hsucc]
      · intro hν
        exact absurd (Finset.mem_univ ν) hν
    rw [hsum] at h0'
    exact h0'
  comm_PP := by
    intro μ ν
    ext i j
    · simp
    · simp [Fin.succ_ne_zero]
  comm_P_E := by
    intro μ
    ext i j <;> simp
  comm_P_F := by
    intro μ
    ext i j <;> simp

end PairPoincareSeparationSection

/-! ## F. `N ≥ 3` Bakamjian–Thomas cluster-separability boundary -/

section BakamjianThomasClusterBoundary

/-- Two-cluster additive relativistic energy `E_A(P_A) + E_B(P_B)` for subsystem `A = (1, 2)`
of invariant mass `M_A` and spectator `B = (3)` of mass `m_B`. -/
def clusterAdditiveEnergy (M_A m_B : ℝ) (P_A P_B : Fin 3 → ℝ) : ℝ :=
  btEnergy M_A P_A + btEnergy m_B P_B

/-- Free two-cluster invariant mass squared `M_0^2 = (E_{A,0} + E_B)^2 - |P_A + P_B|^2`. -/
def btClusterM0Sq (m_A0 m_B : ℝ) (P_A P_B : Fin 3 → ℝ) : ℝ :=
  (btEnergy m_A0 P_A + btEnergy m_B P_B) ^ 2 - btMomentumSquared (P_A + P_B)

/-- Källén relative momentum squared `k^2(M_0; m_{A0}, m_B)` in the two-cluster CM frame. -/
def btClusterKallenKSq (m_A0 m_B : ℝ) (P_A P_B : Fin 3 → ℝ) : ℝ :=
  let s0 := btClusterM0Sq m_A0 m_B P_A P_B
  (s0 - (m_A0 + m_B) ^ 2) * (s0 - (m_A0 - m_B) ^ 2) / (4 * s0)

/-- Single-center Bakamjian–Thomas total energy for interacting subsystem `A` (`M_A`) plus
spectator `B` (`m_B`), fixing total momentum `P = P_A + P_B` and CM relative momentum `k`. -/
def btSingleCenterEnergy (m_A0 M_A m_B : ℝ) (P_A P_B : Fin 3 → ℝ) : ℝ :=
  let k_sq := btClusterKallenKSq m_A0 m_B P_A P_B
  Real.sqrt ((Real.sqrt (M_A ^ 2 + k_sq) + Real.sqrt (m_B ^ 2 + k_sq)) ^ 2 +
    btMomentumSquared (P_A + P_B))

private lemma btEnergy_one_unit_x : btEnergy 1 ![1, 0, 0] = Real.sqrt 2 := by
  unfold btEnergy btMomentumSquared
  simp [Fin.sum_univ_three]
  norm_num

private lemma btEnergy_two_unit_x : btEnergy 2 ![1, 0, 0] = Real.sqrt 5 := by
  unfold btEnergy btMomentumSquared
  simp [Fin.sum_univ_three]
  norm_num

private lemma btEnergy_one_zero : btEnergy 1 0 = 1 := by
  unfold btEnergy btMomentumSquared
  simp

private lemma btMomentumSquared_unit_x_add_zero :
    btMomentumSquared ((![1, 0, 0] : Fin 3 → ℝ) + 0) = 1 := by
  unfold btMomentumSquared
  simp [Fin.sum_univ_three]

private lemma kallenKSq_unit_x :
    btClusterKallenKSq 1 1 ![1, 0, 0] 0 = (Real.sqrt 2 - 1) / 2 := by
  have hs0 : btClusterM0Sq 1 1 ![1, 0, 0] 0 = 2 * (1 + Real.sqrt 2) := by
    unfold btClusterM0Sq
    rw [btEnergy_one_unit_x, btEnergy_one_zero, btMomentumSquared_unit_x_add_zero]
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith [hsq2]
  unfold btClusterKallenKSq
  rw [hs0]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h1p2_ne : (1 + Real.sqrt 2) ≠ 0 := by
    have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  field_simp [h1p2_ne]
  nlinarith [hsq2]

/-- When the `A`-subsystem interaction vanishes (`M_A = m_{A0} = 1`), the single-center BT energy
and the two-cluster additive energy agree identically. -/
theorem bt_cluster_agree_when_free :
    btClusterKallenKSq 1 1 ![1, 0, 0] 0 = (Real.sqrt 2 - 1) / 2 ∧
    btSingleCenterEnergy 1 1 1 ![1, 0, 0] 0 = clusterAdditiveEnergy 1 1 ![1, 0, 0] 0 := by
  refine ⟨kallenKSq_unit_x, ?_⟩
  have hadd : clusterAdditiveEnergy 1 1 ![1, 0, 0] 0 = Real.sqrt 2 + 1 := by
    unfold clusterAdditiveEnergy
    rw [btEnergy_one_unit_x, btEnergy_one_zero]
  have hk := kallenKSq_unit_x
  have h1k : 1 ^ 2 + (Real.sqrt 2 - 1) / 2 = (Real.sqrt 2 + 1) / 2 := by ring
  have h1k_nn : 0 ≤ (Real.sqrt 2 + 1) / 2 := by
    have h2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    linarith
  have hsq_inner : Real.sqrt ((Real.sqrt 2 + 1) / 2) ^ 2 = (Real.sqrt 2 + 1) / 2 :=
    Real.sq_sqrt h1k_nn
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hinside :
      (Real.sqrt (1 ^ 2 + btClusterKallenKSq 1 1 ![1, 0, 0] 0) +
        Real.sqrt (1 ^ 2 + btClusterKallenKSq 1 1 ![1, 0, 0] 0)) ^ 2 +
        btMomentumSquared ((![1, 0, 0] : Fin 3 → ℝ) + 0) =
      (Real.sqrt 2 + 1) ^ 2 := by
    rw [hk, h1k, btMomentumSquared_unit_x_add_zero]
    nlinarith [hsq_inner, hsq2]
  unfold btSingleCenterEnergy
  dsimp only
  rw [hinside, Real.sqrt_sq (by have h2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2; linarith), hadd]

/-- When an interaction shifts `M_A = 2 ≠ m_{A0} = 1`, the single-center BT energy violates
cluster separability against the two-cluster additive energy `clusterAdditiveEnergy 2 1`. -/
theorem bt_cluster_separability_obstruction_N3 :
    btSingleCenterEnergy 1 2 1 ![1, 0, 0] 0 ≠ clusterAdditiveEnergy 2 1 ![1, 0, 0] 0 := by
  have hk := kallenKSq_unit_x
  have hsqrt2_gt : (7 / 5 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hk_gt : (1 / 5 : ℝ) < btClusterKallenKSq 1 1 ![1, 0, 0] 0 := by
    rw [hk]
    linarith
  have ha_nn : 0 ≤ 2 ^ 2 + btClusterKallenKSq 1 1 ![1, 0, 0] 0 := by linarith
  have hb_nn : 0 ≤ 1 ^ 2 + btClusterKallenKSq 1 1 ![1, 0, 0] 0 := by linarith
  have hprod_sq : (126 / 25 : ℝ) <
      (2 ^ 2 + btClusterKallenKSq 1 1 ![1, 0, 0] 0) *
      (1 ^ 2 + btClusterKallenKSq 1 1 ![1, 0, 0] 0) := by
    nlinarith [hk_gt]
  have h11_lt : (11 / 5 : ℝ) <
      Real.sqrt (2 ^ 2 + btClusterKallenKSq 1 1 ![1, 0, 0] 0) *
      Real.sqrt (1 ^ 2 + btClusterKallenKSq 1 1 ![1, 0, 0] 0) := by
    rw [← Real.sqrt_mul ha_nn, Real.lt_sqrt (by norm_num)]
    linarith [hprod_sq]
  have hsq_a : Real.sqrt (2 ^ 2 + btClusterKallenKSq 1 1 ![1, 0, 0] 0) ^ 2 =
      2 ^ 2 + btClusterKallenKSq 1 1 ![1, 0, 0] 0 := Real.sq_sqrt ha_nn
  have hsq_b : Real.sqrt (1 ^ 2 + btClusterKallenKSq 1 1 ![1, 0, 0] 0) ^ 2 =
      1 ^ 2 + btClusterKallenKSq 1 1 ![1, 0, 0] 0 := Real.sq_sqrt hb_nn
  have hbt_sq : (54 / 5 : ℝ) < btSingleCenterEnergy 1 2 1 ![1, 0, 0] 0 ^ 2 := by
    unfold btSingleCenterEnergy
    dsimp only
    have hnonneg :
        0 ≤ (Real.sqrt (2 ^ 2 + btClusterKallenKSq 1 1 ![1, 0, 0] 0) +
          Real.sqrt (1 ^ 2 + btClusterKallenKSq 1 1 ![1, 0, 0] 0)) ^ 2 +
          btMomentumSquared ((![1, 0, 0] : Fin 3 → ℝ) + 0) := by
      rw [btMomentumSquared_unit_x_add_zero]
      linarith [sq_nonneg (Real.sqrt (2 ^ 2 + btClusterKallenKSq 1 1 ![1, 0, 0] 0) +
        Real.sqrt (1 ^ 2 + btClusterKallenKSq 1 1 ![1, 0, 0] 0))]
    rw [Real.sq_sqrt hnonneg, btMomentumSquared_unit_x_add_zero]
    calc
      (54 / 5 : ℝ) < (4 + btClusterKallenKSq 1 1 ![1, 0, 0] 0) +
          2 * (11 / 5) + (1 + btClusterKallenKSq 1 1 ![1, 0, 0] 0) + 1 := by linarith [hk_gt]
      _ < Real.sqrt (2 ^ 2 + btClusterKallenKSq 1 1 ![1, 0, 0] 0) ^ 2 +
            2 * (Real.sqrt (2 ^ 2 + btClusterKallenKSq 1 1 ![1, 0, 0] 0) *
              Real.sqrt (1 ^ 2 + btClusterKallenKSq 1 1 ![1, 0, 0] 0)) +
            Real.sqrt (1 ^ 2 + btClusterKallenKSq 1 1 ![1, 0, 0] 0) ^ 2 + 1 := by
          rw [hsq_a, hsq_b]
          norm_num
          linarith [h11_lt]
      _ = (Real.sqrt (2 ^ 2 + btClusterKallenKSq 1 1 ![1, 0, 0] 0) +
            Real.sqrt (1 ^ 2 + btClusterKallenKSq 1 1 ![1, 0, 0] 0)) ^ 2 + 1 := by ring
  have hsqrt5_lt : Real.sqrt 5 < (9 / 4 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hadd_val : clusterAdditiveEnergy 2 1 ![1, 0, 0] 0 = Real.sqrt 5 + 1 := by
    unfold clusterAdditiveEnergy
    rw [btEnergy_two_unit_x, btEnergy_one_zero]
  have hadd_sq : clusterAdditiveEnergy 2 1 ![1, 0, 0] 0 ^ 2 < (169 / 16 : ℝ) := by
    rw [hadd_val]
    have h5_nn : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
    nlinarith [hsqrt5_lt, h5_nn]
  intro heq
  have hsq_eq : btSingleCenterEnergy 1 2 1 ![1, 0, 0] 0 ^ 2 =
      clusterAdditiveEnergy 2 1 ![1, 0, 0] 0 ^ 2 := congrArg (· ^ 2) heq
  linarith

/-- Any `BakamjianThomasAlgebra` carries a momentum- and position-independent invariant mass
operator `M_inv` satisfying `P₀² - P² = M_inv²`, whereas the two-cluster additive invariant
mass squared `E_add² - |P_A + P_B|²` depends strictly on `(P_A, P_B)`. -/
theorem bt_boost_coupling_obstruction {A : Type*} [Ring A] [Algebra ℂ A]
    (bt : CovariantSouriauBakamjianThomasBridge.BakamjianThomasAlgebra A) :
    (bt.P0 ^ 2 - (bt.P 0 ^ 2 + bt.P 1 ^ 2 + bt.P 2 ^ 2) = bt.M_inv ^ 2 ∧
      (∀ i, bt.X i * bt.M_inv = bt.M_inv * bt.X i) ∧
      (∀ i, bt.P i * bt.M_inv = bt.M_inv * bt.P i)) ∧
    (clusterAdditiveEnergy 2 1 0 0 ^ 2 - btMomentumSquared (0 + 0) = 9 ∧
      clusterAdditiveEnergy 2 1 ![1, 0, 0] 0 ^ 2 -
        btMomentumSquared ((![1, 0, 0] : Fin 3 → ℝ) + 0) = 5 + 2 * Real.sqrt 5 ∧
      (9 : ℝ) ≠ 5 + 2 * Real.sqrt 5) := by
  have hcas := (CovariantSouriauBakamjianThomasBridge.BakamjianThomasAlgebra.bakamjianThomas_casimirs bt).1
  have hcas' : bt.P0 ^ 2 - (bt.P 0 ^ 2 + bt.P 1 ^ 2 + bt.P 2 ^ 2) = bt.M_inv ^ 2 := by
    simpa [pow_two] using hcas
  have hm0 : clusterAdditiveEnergy 2 1 0 0 ^ 2 - btMomentumSquared (0 + 0) = 9 := by
    unfold clusterAdditiveEnergy btEnergy btMomentumSquared
    simp
    norm_num
  have hm1 : clusterAdditiveEnergy 2 1 ![1, 0, 0] 0 ^ 2 -
      btMomentumSquared ((![1, 0, 0] : Fin 3 → ℝ) + 0) = 5 + 2 * Real.sqrt 5 := by
    unfold clusterAdditiveEnergy
    rw [btEnergy_two_unit_x, btEnergy_one_zero, btMomentumSquared_unit_x_add_zero]
    have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    nlinarith [hsq5]
  have hne : (9 : ℝ) ≠ 5 + 2 * Real.sqrt 5 := by
    intro h
    have hsqrt5 : Real.sqrt 5 = 2 := by linarith
    have hsq := congrArg (· ^ 2) hsqrt5
    rw [Real.sq_sqrt (by norm_num)] at hsq
    norm_num at hsq
  exact ⟨⟨hcas', bt.comm_XM, bt.comm_PM⟩, ⟨hm0, hm1, hne⟩⟩

end BakamjianThomasClusterBoundary

#print axioms mat2_noncomm_witness
#print axioms mat3_noncomm_witness
#print axioms mat5_noncomm_witness
#print axioms tvGoldstoneBlock_drazin_zero
#print axioms tvGoldstoneBlock_extract_inverse_inertia
#print axioms tvGoldstoneBlock_exp
#print axioms bakamjianThomas_covariant_casimirs
#print axioms kreinCayleyRotor_preserves_form
#print axioms kreinCayleyRotor_no_neg_one_eigenvector
#print axioms kreinHouseholder_properties
#print axioms kreinHouseholder_det
#print axioms kreinHouseholder_not_cayley
#print axioms radCoupling_sq_zero_of_index2
#print axioms radCoupling_nilpotentFlow
#print axioms tvGoldstoneBlock_radCoupling_semigroup
#print axioms blockTVStability_isDrazinInverse
#print axioms blockTVStability_radCoupling
#print axioms blockTVStability_extract_inertia_on_rad
#print axioms PairPoincareSeparation.comm_P_H0
#print axioms PairPoincareSeparation.pair_not_both_in_translation_adjoin
#print axioms bt_cluster_agree_when_free
#print axioms bt_cluster_separability_obstruction_N3
#print axioms bt_boost_coupling_obstruction

end InfoGeometry.Synthesis.GoldstoneThoulessValatinBakamjianBridge
