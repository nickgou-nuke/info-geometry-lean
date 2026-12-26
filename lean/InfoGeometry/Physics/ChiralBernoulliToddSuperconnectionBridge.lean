/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Physics.ChiralHodgeDiracDrazinBridge
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.NumberTheory.Bernoulli
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Chiral Bernoulli–Todd Superconnection Bridge

Companion module to `ChiralHodgeDiracDrazinBridge` establishing:
1. **Nonsemisimple Chiral Resolvent Pole Cancellation**:
   For any `T : ChiralHodgeDrazinTriple n 𝕜`, `Tr(Γ * N^m * Q) = 0` for every `m ≥ 1`, so the
   chiral radical resolvent supertrace collapses to the pure zero-mode pole `Tr(Γ * Q) / z = Tr(Γ) / z`.
2. **Chiral Parity Selection & Todd–Bernoulli Coincidence**:
   For chirally even variations `Γ A = A Γ`, `Γ B = B Γ`, all odd radical curvature moments
   `Tr(Γ * Ω_Q(A, B) * N^(2m+1) * Q)` vanish, forcing the truncated Todd and Bernoulli
   chiral curvature supertraces to coincide identically.
3. **Explicit `3 × 3` Nonsemisimple `k = 3` Witness**:
   Concrete `Fin 3` triple `(d₃, δ₃, Γ₃)` with `D_D = 0`, `k = 3`, `Δ₃ = E₃₁ ≠ 0`, `Tr(Γ₃) = 1`,
   `Tr(Γ₃ * E₁₃ * N * Q) = 0`, and `Tr(Γ₃ * E₁₃ * N² * Q) = 1 ≠ 0`.
4. **Supersymmetric Berezinian Scaling Law**:
   `det(z I₊ - B * C) * z^|n₋| = det(z I₋ - C * B) * z^|n₊|` for all `B, C` and `z ≠ 0`.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Physics.ChiralBernoulliToddSuperconnectionBridge

open scoped BigOperators
open Matrix InfoGeometry.Physics.ChiralHodgeDiracDrazinBridge

/-! ## Section 1: Nonsemisimple Chiral Resolvent Pole Cancellation -/

section PoleCancellation

variable {n : Type*} [Fintype n] [DecidableEq n] {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]
  (T : ChiralHodgeDrazinTriple n 𝕜)

lemma Γ_comm_N_pow (m : ℕ) : T.Γ * (T.N ^ m) = ((-1 : 𝕜) ^ m) • (T.N ^ m * T.Γ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hGN : T.Γ * T.N = -T.N * T.Γ := by
      unfold ChiralHodgeDrazinTriple.N
      calc T.Γ * (T.D * T.Q) = (T.Γ * T.D) * T.Q := by rw [Matrix.mul_assoc]
        _ = (-T.D * T.Γ) * T.Q := by rw [T.Γ_anti_D]
        _ = -T.D * (T.Γ * T.Q) := by rw [Matrix.mul_assoc]
        _ = -T.D * (T.Q * T.Γ) := by rw [T.Γ_comm_Q]
        _ = -(T.D * T.Q) * T.Γ := by noncomm_ring
    calc T.Γ * (T.N ^ (m + 1))
        = (T.Γ * T.N) * T.N ^ m := by rw [pow_succ', Matrix.mul_assoc]
      _ = (-T.N * T.Γ) * T.N ^ m := by rw [hGN]
      _ = -T.N * (T.Γ * T.N ^ m) := by rw [Matrix.mul_assoc]
      _ = -T.N * (((-1 : 𝕜) ^ m) • (T.N ^ m * T.Γ)) := by rw [ih]
      _ = ((-1 : 𝕜) ^ (m + 1)) • (T.N ^ (m + 1) * T.Γ) := by
          rw [Matrix.mul_smul, Matrix.neg_mul,
            ← neg_one_smul 𝕜 (T.N * (T.N ^ m * T.Γ)),
            smul_smul, ← pow_succ]
          congr 1
          rw [← Matrix.mul_assoc, ← pow_succ']

lemma D_comm_Q : T.D * T.Q = T.Q * T.D := by
  unfold ChiralHodgeDrazinTriple.Q ChiralHodgeDrazinTriple.D
  calc (T.d + T.δ) * (1 - (T.d + T.δ) * T.D_D)
      = (T.d + T.δ) - (T.d + T.δ) * ((T.d + T.δ) * T.D_D) := by noncomm_ring
    _ = (T.d + T.δ) - (T.d + T.δ) * (T.D_D * (T.d + T.δ)) := by rw [T.comm_D_D]
    _ = (1 - (T.d + T.δ) * T.D_D) * (T.d + T.δ) := by noncomm_ring

lemma N_comm_D : T.N * T.D = T.D * T.N := by
  unfold ChiralHodgeDrazinTriple.N
  calc (T.D * T.Q) * T.D = T.D * (T.Q * T.D) := by rw [Matrix.mul_assoc]
    _ = T.D * (T.D * T.Q) := by rw [D_comm_Q T]

/-- **Higher-Order Radical Pole Cancellation**:
for every `m ≥ 1` (both odd and even Jordan powers), `Tr(Γ * N^m * Q) = 0`. -/
theorem supertrace_radical_pos_pow_zero (m : ℕ) (hm : 1 ≤ m) :
    Matrix.trace (T.Γ * (T.N ^ m) * T.Q) = 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hQ_pow : T.N ^ (r + 1) * T.Q = T.N ^ (r + 1) := by
    unfold ChiralHodgeDrazinTriple.N
    rw [pow_succ, Matrix.mul_assoc, Matrix.mul_assoc, T.Q_idem]
  rw [Matrix.mul_assoc, hQ_pow]
  have hcomm : ∀ s : ℕ, T.N ^ s * T.D = T.D * T.N ^ s := by
    intro s
    induction s with
    | zero => simp
    | succ s ih =>
      calc T.N ^ (s + 1) * T.D = T.N ^ s * (T.N * T.D) := by rw [pow_succ, Matrix.mul_assoc]
        _ = T.N ^ s * (T.D * T.N) := by rw [N_comm_D T]
        _ = (T.N ^ s * T.D) * T.N := by rw [← Matrix.mul_assoc]
        _ = (T.D * T.N ^ s) * T.N := by rw [ih]
        _ = T.D * T.N ^ (s + 1) := by rw [Matrix.mul_assoc, ← pow_succ]
  have hN_fac : T.N ^ (r + 1) = T.D * (T.N ^ r * T.Q) := by
    calc T.N ^ (r + 1) = T.N ^ r * (T.D * T.Q) := by rw [pow_succ]; rfl
      _ = (T.N ^ r * T.D) * T.Q := by rw [← Matrix.mul_assoc]
      _ = T.D * (T.N ^ r * T.Q) := by rw [hcomm r, Matrix.mul_assoc]
  have hQ_comm : T.Q * T.D = T.D * T.Q := (D_comm_Q T).symm
  have hNQ_comm : (T.N ^ r * T.Q) * T.D = T.D * (T.N ^ r * T.Q) := by
    calc (T.N ^ r * T.Q) * T.D = T.N ^ r * (T.Q * T.D) := by rw [Matrix.mul_assoc]
      _ = T.N ^ r * (T.D * T.Q) := by rw [hQ_comm]
      _ = (T.N ^ r * T.D) * T.Q := by rw [← Matrix.mul_assoc]
      _ = T.D * (T.N ^ r * T.Q) := by rw [hcomm r, Matrix.mul_assoc]
  have hanti_tr :
      Matrix.trace (T.Γ * T.N ^ (r + 1)) = -Matrix.trace (T.Γ * T.N ^ (r + 1)) := by
    calc Matrix.trace (T.Γ * T.N ^ (r + 1))
        = Matrix.trace (T.Γ * (T.D * (T.N ^ r * T.Q))) := by rw [hN_fac]
      _ = Matrix.trace ((T.Γ * T.D) * (T.N ^ r * T.Q)) := by rw [Matrix.mul_assoc]
      _ = Matrix.trace ((-T.D * T.Γ) * (T.N ^ r * T.Q)) := by rw [T.Γ_anti_D]
      _ = -Matrix.trace (T.D * (T.Γ * (T.N ^ r * T.Q))) := by
          simp only [Matrix.neg_mul, Matrix.trace_neg, Matrix.mul_assoc]
      _ = -Matrix.trace ((T.Γ * (T.N ^ r * T.Q)) * T.D) := by
          rw [Matrix.trace_mul_comm T.D (T.Γ * (T.N ^ r * T.Q))]
      _ = -Matrix.trace (T.Γ * ((T.N ^ r * T.Q) * T.D)) := by rw [Matrix.mul_assoc]
      _ = -Matrix.trace (T.Γ * T.N ^ (r + 1)) := by rw [hNQ_comm, ← hN_fac]
  have h2 : (2 : 𝕜) * Matrix.trace (T.Γ * T.N ^ (r + 1)) = 0 := by
    rw [two_mul]; exact add_eq_zero_iff_eq_neg.mpr hanti_tr
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- **Chiral Radical Resolvent Collapse**:
for `k ≥ 1` and `z ≠ 0`, `Tr(Γ * ∑_{j < k} z⁻¹^(j+1) • (N^j * Q)) = Tr(Γ * Q) / z`. -/
theorem supertrace_radical_resolvent_eq_zeroMode_pole
    (hk : 0 < T.k) (z : 𝕜) :
    Matrix.trace (T.Γ * ∑ j ∈ Finset.range T.k, (z⁻¹ ^ (j + 1)) • (T.N ^ j * T.Q)) =
      Matrix.trace (T.Γ * T.Q) / z := by
  rw [Matrix.mul_sum, Matrix.trace_sum]
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [hm, Finset.sum_range_succ']
  simp only [pow_zero, one_mul, zero_add, pow_one, Matrix.mul_smul, Matrix.trace_smul,
    smul_eq_mul]
  have htail :
      (∑ j ∈ Finset.range m, z⁻¹ ^ (j + 1 + 1) * Matrix.trace (T.Γ * (T.N ^ (j + 1) * T.Q))) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← Matrix.mul_assoc, supertrace_radical_pos_pow_zero T (j + 1) (by omega), mul_zero]
  rw [htail, zero_add, div_eq_mul_inv, mul_comm]

end PoleCancellation

/-! ## Section 2: Chiral Parity Selection & Todd–Bernoulli Coincidence on Curvature Jets -/

section ParityAndTodd

variable {n : Type*} [Fintype n] [DecidableEq n] {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]
  (T : ChiralHodgeDrazinTriple n 𝕜)

/-- For chirally even transport directions (`Γ A = A Γ`, `Γ B = B Γ`), `Ω_Q(A, B)` commutes with `Γ`. -/
theorem Γ_comm_peirceCurvature
    {A B : Matrix n n 𝕜} (hA : T.Γ * A = A * T.Γ) (hB : T.Γ * B = B * T.Γ) :
    T.Γ * T.peirceCurvature A B = T.peirceCurvature A B * T.Γ := by
  unfold ChiralHodgeDrazinTriple.peirceCurvature
  have h1Q : T.Γ * (1 - T.Q) = (1 - T.Q) * T.Γ := by
    rw [mul_sub, sub_mul, mul_one, one_mul, T.Γ_comm_Q]
  calc T.Γ * (T.Q * B * (1 - T.Q) * A * T.Q - T.Q * A * (1 - T.Q) * B * T.Q)
      = (T.Γ * T.Q) * B * (1 - T.Q) * A * T.Q -
          (T.Γ * T.Q) * A * (1 - T.Q) * B * T.Q := by
          rw [mul_sub]; simp only [mul_assoc]
    _ = T.Q * (T.Γ * B) * (1 - T.Q) * A * T.Q -
          T.Q * (T.Γ * A) * (1 - T.Q) * B * T.Q := by
          rw [T.Γ_comm_Q]; simp only [mul_assoc]
    _ = T.Q * B * (T.Γ * (1 - T.Q)) * A * T.Q -
          T.Q * A * (T.Γ * (1 - T.Q)) * B * T.Q := by
          rw [hA, hB]; simp only [mul_assoc]
    _ = T.Q * B * (1 - T.Q) * (T.Γ * A) * T.Q -
          T.Q * A * (1 - T.Q) * (T.Γ * B) * T.Q := by
          rw [h1Q]; simp only [mul_assoc]
    _ = T.Q * B * (1 - T.Q) * A * (T.Γ * T.Q) -
          T.Q * A * (1 - T.Q) * B * (T.Γ * T.Q) := by
          rw [hA, hB]; simp only [mul_assoc]
    _ = (T.Q * B * (1 - T.Q) * A * T.Q - T.Q * A * (1 - T.Q) * B * T.Q) * T.Γ := by
          rw [T.Γ_comm_Q, sub_mul]; simp only [mul_assoc]

/-- **Odd-Jet Vanishing**: for chirally even `(A, B)`, every odd radical curvature moment
    `Tr(Γ * Ω_Q(A, B) * N^(2m+1) * Q)` vanishes identically. -/
theorem supertrace_peirceCurvature_odd_zero
    {A B : Matrix n n 𝕜} (hA : T.Γ * A = A * T.Γ) (hB : T.Γ * B = B * T.Γ) (m : ℕ) :
    Matrix.trace (T.Γ * T.peirceCurvature A B * (T.N ^ (2 * m + 1)) * T.Q) = 0 := by
  have hΩ := Γ_comm_peirceCurvature T hA hB
  have hN := Γ_comm_N_pow T (2 * m + 1)
  have hpow1 : ((-1 : 𝕜) ^ (2 * m + 1)) = -1 := by
    rw [pow_succ, pow_mul]; norm_num
  rw [hpow1, neg_one_smul] at hN
  let M : Matrix n n 𝕜 := T.Γ * T.peirceCurvature A B * (T.N ^ (2 * m + 1)) * T.Q
  have hconj : T.Γ * M * T.Γ = -M := by
    dsimp only [M]
    calc T.Γ * (T.Γ * T.peirceCurvature A B * T.N ^ (2 * m + 1) * T.Q) * T.Γ
        = (T.Γ * T.Γ) * T.peirceCurvature A B * T.N ^ (2 * m + 1) * (T.Q * T.Γ) := by
            simp only [mul_assoc]
      _ = T.peirceCurvature A B * (T.N ^ (2 * m + 1) * T.Γ) * T.Q := by
            rw [T.Γ_sq, Matrix.one_mul, ← T.Γ_comm_Q]
            simp only [mul_assoc]
      _ = T.peirceCurvature A B * (-(T.Γ * T.N ^ (2 * m + 1))) * T.Q := by
            have hneg : T.N ^ (2 * m + 1) * T.Γ = -(T.Γ * T.N ^ (2 * m + 1)) := by
              rw [hN, neg_neg]
            rw [hneg]
      _ = -((T.peirceCurvature A B * T.Γ) * T.N ^ (2 * m + 1) * T.Q) := by
            simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      _ = -(T.Γ * T.peirceCurvature A B * T.N ^ (2 * m + 1) * T.Q) := by
            rw [← hΩ]
  have hMGG : M * (T.Γ * T.Γ) = M := by rw [T.Γ_sq, Matrix.mul_one]
  have htr : Matrix.trace M = -Matrix.trace M := by
    calc Matrix.trace M
        = Matrix.trace (M * (T.Γ * T.Γ)) := congrArg Matrix.trace hMGG.symm
      _ = Matrix.trace ((M * T.Γ) * T.Γ) := by rw [← Matrix.mul_assoc]
      _ = Matrix.trace (T.Γ * (M * T.Γ)) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace (T.Γ * M * T.Γ) := by rw [← Matrix.mul_assoc]
      _ = -Matrix.trace M := by rw [hconj, Matrix.trace_neg]
  have h2 : (2 : 𝕜) * Matrix.trace M = 0 := by rw [two_mul]; exact add_eq_zero_iff_eq_neg.mpr htr
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- **Todd–Bernoulli Curvature Coincidence**:
for any coefficient sequences `c_Td, c_B : ℕ → 𝕜` that agree away from `j = 1`,
their chiral curvature supertrace jets coincide identically on chirally even `(A, B)`. -/
theorem todd_eq_bernoulli_chiral_curvature_jet
    {A B : Matrix n n 𝕜} (hA : T.Γ * A = A * T.Γ) (hB : T.Γ * B = B * T.Γ)
    (cTd cB : ℕ → 𝕜) (hagree : ∀ j : ℕ, j ≠ 1 → cTd j = cB j) :
    (∑ j ∈ Finset.range T.k,
        cTd j * Matrix.trace (T.Γ * T.peirceCurvature A B * (T.N ^ j) * T.Q)) =
      ∑ j ∈ Finset.range T.k,
        cB j * Matrix.trace (T.Γ * T.peirceCurvature A B * (T.N ^ j) * T.Q) := by
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j = 1
  · subst hj
    have hodd := supertrace_peirceCurvature_odd_zero T hA hB 0
    simp only [mul_zero, zero_add] at hodd
    rw [hodd, mul_zero, mul_zero]
  · rw [hagree j hj]

end ParityAndTodd

/-! ## Section 3: Explicit `3 × 3` Nonsemisimple `k = 3` Witness -/

section Witness3x3

private def d3 : Matrix (Fin 3) (Fin 3) ℚ :=
  !![0, 0, 0;
     1, 0, 0;
     0, 0, 0]

private def delta3 : Matrix (Fin 3) (Fin 3) ℚ :=
  !![0, 0, 0;
     0, 0, 0;
     0, 1, 0]

private def gamma3 : Matrix (Fin 3) (Fin 3) ℚ :=
  !![1, 0, 0;
     0, -1, 0;
     0, 0, 1]

private def omega3 : Matrix (Fin 3) (Fin 3) ℚ :=
  !![0, 0, 1;
     0, 0, 0;
     0, 0, 0]

/-- Concrete `3 × 3` chiral Hodge–Dirac triple of Drazin index `k = 3` (`Δ₃ = E₃₁ ≠ 0`). -/
def witnessTriple3 : ChiralHodgeDrazinTriple (Fin 3) ℚ where
  d := d3
  δ := delta3
  Γ := gamma3
  D_D := 0
  k := 3
  d_sq := by ext i j; fin_cases i <;> fin_cases j <;> simp [d3, Matrix.mul_apply, Fin.sum_univ_three]
  delta_sq := by ext i j; fin_cases i <;> fin_cases j <;> simp [delta3, Matrix.mul_apply, Fin.sum_univ_three]
  Γ_sq := by ext i j; fin_cases i <;> fin_cases j <;> simp [gamma3, Matrix.mul_apply, Fin.sum_univ_three]
  Γ_anti_d := by ext i j; fin_cases i <;> fin_cases j <;> simp [gamma3, d3, Matrix.mul_apply, Fin.sum_univ_three]
  Γ_anti_delta := by ext i j; fin_cases i <;> fin_cases j <;> simp [gamma3, delta3, Matrix.mul_apply, Fin.sum_univ_three]
  Γ_anti_D_D := by simp
  comm_D_D := by simp
  reflexive_D_D := by simp
  nilpotent_radical := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [d3, delta3, pow_three, Matrix.mul_apply, Fin.sum_univ_three]

/-- Non-vacuity certification for `witnessTriple3`:
`Tr(Γ₃) = 1`, `Δ₃ ≠ 0`, `Tr(Γ₃ Ω₃ N Q) = 0` (odd jet vanishes),
and `Tr(Γ₃ Ω₃ Δ₃ Q) = 1 ≠ 0` (even `j = 2` curvature jet survives). -/
theorem witnessTriple3_nonvacuous :
    Matrix.trace witnessTriple3.Γ = 1 ∧
    witnessTriple3.hodgeLaplacian ≠ 0 ∧
    Matrix.trace (witnessTriple3.Γ * omega3 * witnessTriple3.N * witnessTriple3.Q) = 0 ∧
    Matrix.trace (witnessTriple3.Γ * omega3 * witnessTriple3.hodgeLaplacian * witnessTriple3.Q) = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [witnessTriple3, gamma3, Matrix.trace, Fin.sum_univ_three]
  · intro h0
    have h20 := congr_fun (congr_fun h0 2) 0
    simp [ChiralHodgeDrazinTriple.hodgeLaplacian, ChiralHodgeDrazinTriple.D,
      witnessTriple3, d3, delta3, Matrix.mul_apply, Fin.sum_univ_three] at h20
  · simp [witnessTriple3, ChiralHodgeDrazinTriple.N, ChiralHodgeDrazinTriple.Q,
      ChiralHodgeDrazinTriple.D, gamma3, omega3, d3, delta3, Matrix.trace, Matrix.mul_apply,
      Fin.sum_univ_three]
  · simp [witnessTriple3, ChiralHodgeDrazinTriple.hodgeLaplacian, ChiralHodgeDrazinTriple.Q,
      ChiralHodgeDrazinTriple.D, gamma3, omega3, d3, delta3, Matrix.trace, Matrix.mul_apply,
      Fin.sum_univ_three]

end Witness3x3

/-! ## Section 3B: Explicit `5 × 5` Coupled Nonsemisimple Witness (`P ≠ 0`, `Q ≠ 0`, `1/12` Todd/Bernoulli Jet) -/

section Witness5x5

/-- Coupled `5 × 5` chiral Hodge–Dirac triple on `Fin 3 ⊕ Fin 2`, pairing the `k = 3`
    nonsemisimple radical `witnessTriple3` (`Q`) with an invertible chiral Dirac block (`P`). -/
def witnessTriple5 : ChiralHodgeDrazinTriple (Fin 3 ⊕ Fin 2) ℚ where
  d := Matrix.fromBlocks d3 0 0 !![0, 0; 1, 0]
  δ := Matrix.fromBlocks delta3 0 0 !![0, 1; 0, 0]
  Γ := Matrix.fromBlocks gamma3 0 0 !![1, 0; 0, -1]
  D_D := Matrix.fromBlocks 0 0 0 !![0, 1; 1, 0]
  k := 3
  d_sq := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [d3, Matrix.mul_apply, Fin.sum_univ_three]
  delta_sq := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [delta3, Matrix.mul_apply, Fin.sum_univ_three]
  Γ_sq := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [gamma3, Matrix.mul_apply, Fin.sum_univ_three]
  Γ_anti_d := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [gamma3, d3, Matrix.mul_apply, Fin.sum_univ_three]
  Γ_anti_delta := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [gamma3, delta3, Matrix.mul_apply, Fin.sum_univ_three]
  Γ_anti_D_D := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [gamma3, Matrix.mul_apply, Fin.sum_univ_three]
  comm_D_D := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [d3, delta3, Matrix.mul_apply, Fin.sum_univ_three]
  reflexive_D_D := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [d3, delta3, Matrix.mul_apply, Fin.sum_univ_three]
  nilpotent_radical := by
    have hN : (Matrix.fromBlocks (d3 + delta3) (0 : Matrix (Fin 3) (Fin 2) ℚ) 0
          (!![0, 0; 1, 0] + !![0, 1; 0, 0])) *
        (1 - Matrix.fromBlocks (d3 + delta3) 0 0 (!![0, 0; 1, 0] + !![0, 1; 0, 0]) *
          Matrix.fromBlocks 0 0 0 !![0, 1; 1, 0]) =
        Matrix.fromBlocks ((d3 + delta3) * (1 - (d3 + delta3) * 0)) 0 0 0 := by
      rw [← Matrix.fromBlocks_one, sub_eq_add_neg, Matrix.fromBlocks_multiply,
        Matrix.fromBlocks_neg, Matrix.fromBlocks_add, Matrix.fromBlocks_multiply]
      have h2 : (!![(0 : ℚ), 0; 1, 0] + !![0, 1; 0, 0]) *
          (1 + -((!![0, 0; 1, 0] + !![0, 1; 0, 0]) * !![0, 1; 1, 0])) = 0 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.one_apply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, neg_zero, h2, sub_zero]
    rw [Matrix.fromBlocks_add]
    simp only [add_zero]
    rw [hN, pow_three, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    have hK3 : ((d3 + delta3) * (1 - (d3 + delta3) * 0)) ^ 3 = 0 :=
      witnessTriple3.nilpotent_radical
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    have hK3' : ((d3 + delta3) * (1 - 0)) *
        (((d3 + delta3) * (1 - 0)) * ((d3 + delta3) * (1 - 0))) = 0 := by
      simpa [pow_three, Matrix.mul_assoc, Matrix.mul_zero] using hK3
    rw [hK3']
    exact Matrix.fromBlocks_zero

private def witness5A : Matrix (Fin 3 ⊕ Fin 2) (Fin 3 ⊕ Fin 2) ℚ :=
  Matrix.fromBlocks 0 !![-1, 0; 0, 0; 0, 0] 0 0

private def witness5B : Matrix (Fin 3 ⊕ Fin 2) (Fin 3 ⊕ Fin 2) ℚ :=
  Matrix.fromBlocks 0 0 !![0, 0, 1; 0, 0, 0] 0

/-- Non-zero `1/12 = B₂ / 2!` Todd and Bernoulli chiral curvature jet evaluation on `witnessTriple5`
    for chirally even connection perturbations `(witness5A, witness5B)`. -/
theorem witnessTriple5_todd_bernoulli_nonzero :
    witnessTriple5.Γ * witness5A = witness5A * witnessTriple5.Γ ∧
    witnessTriple5.Γ * witness5B = witness5B * witnessTriple5.Γ ∧
    (∑ j ∈ Finset.range witnessTriple5.k,
        (bernoulli' j / (j.factorial : ℚ)) *
          Matrix.trace (witnessTriple5.Γ * witnessTriple5.peirceCurvature witness5A witness5B *
            (witnessTriple5.N ^ j) * witnessTriple5.Q)) = (1 / 12 : ℚ) ∧
    (∑ j ∈ Finset.range witnessTriple5.k,
        (bernoulli j / (j.factorial : ℚ)) *
          Matrix.trace (witnessTriple5.Γ * witnessTriple5.peirceCurvature witness5A witness5B *
            (witnessTriple5.N ^ j) * witnessTriple5.Q)) = (1 / 12 : ℚ) := by
  have hA : witnessTriple5.Γ * witness5A = witness5A * witnessTriple5.Γ := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [witnessTriple5, witness5A, gamma3, Matrix.mul_apply, Fin.sum_univ_three]
  have hB : witnessTriple5.Γ * witness5B = witness5B * witnessTriple5.Γ := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [witnessTriple5, witness5B, gamma3, Matrix.mul_apply, Fin.sum_univ_three]
  have hcoinc :
      (∑ j ∈ Finset.range witnessTriple5.k,
          (bernoulli j / (j.factorial : ℚ)) *
            Matrix.trace (witnessTriple5.Γ * witnessTriple5.peirceCurvature witness5A witness5B *
              (witnessTriple5.N ^ j) * witnessTriple5.Q)) =
      (∑ j ∈ Finset.range witnessTriple5.k,
          (bernoulli' j / (j.factorial : ℚ)) *
            Matrix.trace (witnessTriple5.Γ * witnessTriple5.peirceCurvature witness5A witness5B *
              (witnessTriple5.N ^ j) * witnessTriple5.Q)) := by
    change (∑ j ∈ Finset.range 3, _) = ∑ j ∈ Finset.range 3, _
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have hodd1 :
        Matrix.trace (witnessTriple5.Γ * witnessTriple5.peirceCurvature witness5A witness5B *
          (witnessTriple5.N ^ 1) * witnessTriple5.Q) = 0 := by
      simpa using supertrace_peirceCurvature_odd_zero witnessTriple5 hA hB 0
    have h0 : bernoulli (0 : ℕ) = bernoulli' 0 := by norm_num [bernoulli_zero, bernoulli'_zero]
    have h2 : bernoulli (2 : ℕ) = bernoulli' 2 := by
      rw [bernoulli'_eq_bernoulli]; norm_num
    rw [hodd1, h0, h2]
    ring
  have heval :
      (∑ j ∈ Finset.range witnessTriple5.k,
          (bernoulli' j / (j.factorial : ℚ)) *
            Matrix.trace (witnessTriple5.Γ * witnessTriple5.peirceCurvature witness5A witness5B *
              (witnessTriple5.N ^ j) * witnessTriple5.Q)) = (1 / 12 : ℚ) := by
    change (∑ j ∈ Finset.range 3, _) = (1 / 12 : ℚ)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have htr0 :
        Matrix.trace (witnessTriple5.Γ * witnessTriple5.peirceCurvature witness5A witness5B *
          (witnessTriple5.N ^ 0) * witnessTriple5.Q) = 0 := by
      simp [witnessTriple5, witness5A, witness5B, ChiralHodgeDrazinTriple.peirceCurvature,
        ChiralHodgeDrazinTriple.Q, ChiralHodgeDrazinTriple.D, gamma3, d3, delta3,
        sub_eq_add_neg, Matrix.fromBlocks_add, Matrix.fromBlocks_multiply, Matrix.fromBlocks_neg,
        ← Matrix.fromBlocks_one, Matrix.trace, Fin.sum_univ_three]
    have htr1 :
        Matrix.trace (witnessTriple5.Γ * witnessTriple5.peirceCurvature witness5A witness5B *
          (witnessTriple5.N ^ 1) * witnessTriple5.Q) = 0 := by
      simpa using supertrace_peirceCurvature_odd_zero witnessTriple5 hA hB 0
    have htr2 :
        Matrix.trace (witnessTriple5.Γ * witnessTriple5.peirceCurvature witness5A witness5B *
          (witnessTriple5.N ^ 2) * witnessTriple5.Q) = 1 := by
      simp [witnessTriple5, witness5A, witness5B, ChiralHodgeDrazinTriple.peirceCurvature,
        ChiralHodgeDrazinTriple.N, ChiralHodgeDrazinTriple.Q, ChiralHodgeDrazinTriple.D,
        gamma3, d3, delta3, pow_two, sub_eq_add_neg, Matrix.fromBlocks_add,
        Matrix.fromBlocks_multiply, Matrix.fromBlocks_neg, ← Matrix.fromBlocks_one,
        Matrix.trace, Fin.sum_univ_three]
    rw [htr0, htr1, htr2, bernoulli'_two]
    norm_num [Nat.factorial]
  exact ⟨hA, hB, heval, hcoinc.trans heval⟩

end Witness5x5

/-! ## Section 4: Supersymmetric Berezinian Scaling Law & Block Schur Identity -/

section BerezinianScaling

/-- **Supersymmetric Berezinian Scaling Law**:
for any off-diagonal chiral blocks `B : Matrix nP nM 𝕜`, `C : Matrix nM nP 𝕜` and `z ≠ 0`,
`det(z I₊ - B * C) * z^|n₋| = det(z I₋ - C * B) * z^|n₊|`,
i.e. `Ber(z I - Δ) = z^(|n₊| - |n₋|)`. -/
theorem chiral_berezinian_scaling_law
    {nP nM : Type*} [Fintype nP] [DecidableEq nP] [Fintype nM] [DecidableEq nM]
    {𝕜 : Type*} [Field 𝕜]
    (B : Matrix nP nM 𝕜) (C : Matrix nM nP 𝕜) {z : 𝕜} (hz : z ≠ 0) :
    Matrix.det (z • (1 : Matrix nP nP 𝕜) - B * C) * z ^ Fintype.card nM =
      Matrix.det (z • (1 : Matrix nM nM 𝕜) - C * B) * z ^ Fintype.card nP := by
  have hSylv :
      Matrix.det ((1 : Matrix nP nP 𝕜) - (z⁻¹ • B) * C) =
        Matrix.det ((1 : Matrix nM nM 𝕜) - C * (z⁻¹ • B)) :=
    Matrix.det_one_sub_mul_comm (z⁻¹ • B) C
  have hP :
      z • (1 : Matrix nP nP 𝕜) - B * C =
        (z • (1 : Matrix nP nP 𝕜)) * ((1 : Matrix nP nP 𝕜) - (z⁻¹ • B) * C) := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul,
      Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hz, one_smul]
  have hM :
      z • (1 : Matrix nM nM 𝕜) - C * B =
        (z • (1 : Matrix nM nM 𝕜)) * ((1 : Matrix nM nM 𝕜) - C * (z⁻¹ • B)) := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hz, one_smul]
  rw [hP, hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_smul, Matrix.det_smul,
    Matrix.det_one, mul_one, hSylv]
  simp only [Matrix.det_one, mul_one]
  ring

/-- Block chiral Dirac operator `D = [[0, δ₊₋], [d₋₊, 0]]` on `nP ⊕ nM`. -/
def chiralBlockDirac {nP nM : Type*} {𝕜 : Type*} [CommRing 𝕜]
    (δ_pm : Matrix nP nM 𝕜) (d_mp : Matrix nM nP 𝕜) : Matrix (nP ⊕ nM) (nP ⊕ nM) 𝕜 :=
  Matrix.fromBlocks 0 δ_pm d_mp 0

/-- **Block Chiral Schur–Weinstein–Aronszajn Determinant Identity**:
    `det(zI - D) / z^{|nP| + |nM|} = det(I₊ - z⁻² δ₊₋ d₋₊) = det(I₋ - z⁻² d₋₊ δ₊₋)`. -/
theorem chiralBlock_relativeDet_schur
    {nP nM : Type*} [Fintype nP] [DecidableEq nP] [Fintype nM] [DecidableEq nM]
    {𝕜 : Type*} [Field 𝕜]
    (δ_pm : Matrix nP nM 𝕜) (d_mp : Matrix nM nP 𝕜) {z : 𝕜} (hz : z ≠ 0) :
    (z • (1 : Matrix (nP ⊕ nM) (nP ⊕ nM) 𝕜) - chiralBlockDirac δ_pm d_mp).det /
        z ^ (Fintype.card nP + Fintype.card nM) =
      (1 - (z ^ 2)⁻¹ • (δ_pm * d_mp)).det ∧
    (1 - (z ^ 2)⁻¹ • (δ_pm * d_mp)).det =
      (1 - (z ^ 2)⁻¹ • (d_mp * δ_pm)).det := by
  have hcomm :
      (1 - (z ^ 2)⁻¹ • (δ_pm * d_mp)).det = (1 - (z ^ 2)⁻¹ • (d_mp * δ_pm)).det := by
    have h1 : (z ^ 2)⁻¹ • (δ_pm * d_mp) = ((z ^ 2)⁻¹ • δ_pm) * d_mp := by
      rw [Matrix.smul_mul]
    have h2 : (z ^ 2)⁻¹ • (d_mp * δ_pm) = d_mp * ((z ^ 2)⁻¹ • δ_pm) := by
      rw [Matrix.mul_smul]
    rw [h1, h2, Matrix.det_one_sub_mul_comm]
  refine ⟨?_, hcomm⟩
  have hblk :
      z • (1 : Matrix (nP ⊕ nM) (nP ⊕ nM) 𝕜) - chiralBlockDirac δ_pm d_mp =
        Matrix.fromBlocks (z • (1 : Matrix nP nP 𝕜)) (-δ_pm) (-d_mp)
          (z • (1 : Matrix nM nM 𝕜)) := by
    unfold chiralBlockDirac
    ext (i | i) (j | j) <;> simp [Matrix.one_apply]
  have hunit : IsUnit (z • (1 : Matrix nM nM 𝕜)) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_smul, Matrix.det_one, mul_one]
    exact IsUnit.mk0 _ (pow_ne_zero _ hz)
  haveI : Invertible (z • (1 : Matrix nM nM 𝕜)) := hunit.invertible
  have hinv : ⅟(z • (1 : Matrix nM nM 𝕜)) = z⁻¹ • (1 : Matrix nM nM 𝕜) := by
    rw [invOf_eq_nonsing_inv]
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hz, one_smul, mul_one]
  rw [hblk, Matrix.det_fromBlocks₂₂, hinv, Matrix.det_smul, Matrix.det_one, mul_one]
  have hschur :
      z • (1 : Matrix nP nP 𝕜) - (-δ_pm) * (z⁻¹ • (1 : Matrix nM nM 𝕜)) * (-d_mp) =
        z • (1 - (z ^ 2)⁻¹ • (δ_pm * d_mp)) := by
    have hscal : z⁻¹ = z * (z ^ 2)⁻¹ := by field_simp [hz]
    simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.one_mul, Matrix.mul_one]
    ext i j
    simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
      mul_neg, neg_neg, mul_sub]
    rw [← mul_assoc z, ← hscal]
  rw [hschur, Matrix.det_smul, pow_add]
  have hzp : z ^ Fintype.card nP ≠ 0 := pow_ne_zero _ hz
  have hzm : z ^ Fintype.card nM ≠ 0 := pow_ne_zero _ hz
  field_simp [hzp, hzm]

end BerezinianScaling

end InfoGeometry.Physics.ChiralBernoulliToddSuperconnectionBridge
