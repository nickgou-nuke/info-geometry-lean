/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic

/-!
# Coupled Core Inverse-Square-Root Whitening & Core-Protected Cayley Evolution

Formalizes over arbitrary real algebras `[Ring R] [Algebra ℝ R]` with zero
wrappers or proof holes:
1. **Coupled Newton–Schulz Inverse-Square-Root Recurrence on `im(P)`:**
   `T = ½ (3 P - Z * Y)`, `Y' = Y * T`, `Z' = T * Z`.
   Proves by `Nat` induction:
   - `coupledWhiten_core_invariant`: `Y_m` and `Z_m` remain strictly inside
     `P * R * P` for all `m : ℕ`.
   - `coupledWhiten_annihilates_kernel`: `Y_m * Q = 0`, `Q * Y_m = 0`,
     `Z_m * Q = 0`, `Q * Z_m = 0` for `Q = 1 - P` and all `m : ℕ`.
   - `coupledWhiten_comm_preserved`: `[Y_0, Z_0] = 0 → [Y_m, Z_m] = 0` for all `m`.
   - `coupledWhiten_cubic_error`: exact error contraction identity
     `P - Z' * Y' = (1/4 : ℝ) • (E ^ 2 * (3 • P + E))` for `E = P - Z * Y`.
2. **Core-Protected Cayley Evolution:**
   If `[Ω, P] = 0`, then the rational Cayley rotor `C = (1 - τ • Ω) * P_inv`
   commutes with `P`, so `Q * (C * P) = 0` (zero leakage into `ker(A^k)`).
-/

namespace InfoGeometry.Algebra.CoupledCoreWhiteningAndSpinorEvolution

section CoupledWhitening

variable {R : Type*} [Ring R] [Algebra ℝ R]

/-- Coupled Newton–Schulz inverse-square-root step on core projector `P`. -/
noncomputable def whitenT (P Z Y : R) : R :=
  (1 / 2 : ℝ) • ((3 : ℝ) • P - Z * Y)

noncomputable def whitenStepY (P Y Z : R) : R :=
  Y * whitenT P Z Y

noncomputable def whitenStepZ (P Y Z : R) : R :=
  whitenT P Z Y * Z

structure WhitenState (R : Type*) where
  Y : R
  Z : R
  deriving Inhabited

noncomputable def whitenSeq (P : R) (Y₀ Z₀ : R) : ℕ → WhitenState R
  | 0 => ⟨Y₀, Z₀⟩
  | m + 1 =>
      let s := whitenSeq P Y₀ Z₀ m
      ⟨whitenStepY P s.Y s.Z, whitenStepZ P s.Y s.Z⟩

theorem coupledWhiten_core_invariant (P Y₀ Z₀ : R) (hP : P * P = P)
    (hPY : P * Y₀ = Y₀) (hYP : Y₀ * P = Y₀)
    (hPZ : P * Z₀ = Z₀) (hZP : Z₀ * P = Z₀) :
    ∀ m : ℕ,
      let s := whitenSeq P Y₀ Z₀ m
      P * s.Y = s.Y ∧ s.Y * P = s.Y ∧ P * s.Z = s.Z ∧ s.Z * P = s.Z := by
  intro m
  induction m with
  | zero => exact ⟨hPY, hYP, hPZ, hZP⟩
  | succ k ih =>
      rcases ih with ⟨ihPY, ihYP, ihPZ, ihZP⟩
      dsimp only [whitenSeq, whitenStepY, whitenStepZ]
      set Yk := (whitenSeq P Y₀ Z₀ k).Y
      set Zk := (whitenSeq P Y₀ Z₀ k).Z
      have hTP : whitenT P Zk Yk * P = whitenT P Zk Yk := by
        unfold whitenT
        rw [smul_mul_assoc, sub_mul, smul_mul_assoc, hP, mul_assoc, ihYP]
      have hPT : P * whitenT P Zk Yk = whitenT P Zk Yk := by
        unfold whitenT
        rw [mul_smul_comm, mul_sub, mul_smul_comm, hP, ← mul_assoc, ihPZ]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [← mul_assoc, ihPY]
      · rw [mul_assoc, hTP]
      · rw [← mul_assoc, hPT]
      · rw [mul_assoc, ihZP]

theorem coupledWhiten_annihilates_kernel (P Y₀ Z₀ : R) (hP : P * P = P)
    (hPY : P * Y₀ = Y₀) (hYP : Y₀ * P = Y₀)
    (hPZ : P * Z₀ = Z₀) (hZP : Z₀ * P = Z₀) :
    let Q := 1 - P
    ∀ m : ℕ,
      let s := whitenSeq P Y₀ Z₀ m
      s.Y * Q = 0 ∧ Q * s.Y = 0 ∧ s.Z * Q = 0 ∧ Q * s.Z = 0 := by
  intro Q m
  have hinv := coupledWhiten_core_invariant P Y₀ Z₀ hP hPY hYP hPZ hZP m
  rcases hinv with ⟨h1, h2, h3, h4⟩
  dsimp [Q]
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc (whitenSeq P Y₀ Z₀ m).Y * (1 - P) = (whitenSeq P Y₀ Z₀ m).Y - (whitenSeq P Y₀ Z₀ m).Y * P := by noncomm_ring
      _ = 0 := by rw [h2, sub_self]
  · calc (1 - P) * (whitenSeq P Y₀ Z₀ m).Y = (whitenSeq P Y₀ Z₀ m).Y - P * (whitenSeq P Y₀ Z₀ m).Y := by noncomm_ring
      _ = 0 := by rw [h1, sub_self]
  · calc (whitenSeq P Y₀ Z₀ m).Z * (1 - P) = (whitenSeq P Y₀ Z₀ m).Z - (whitenSeq P Y₀ Z₀ m).Z * P := by noncomm_ring
      _ = 0 := by rw [h4, sub_self]
  · calc (1 - P) * (whitenSeq P Y₀ Z₀ m).Z = (whitenSeq P Y₀ Z₀ m).Z - P * (whitenSeq P Y₀ Z₀ m).Z := by noncomm_ring
      _ = 0 := by rw [h3, sub_self]

theorem coupledWhiten_comm_preserved (P Y₀ Z₀ : R) (hP : P * P = P)
    (hPY : P * Y₀ = Y₀) (hYP : Y₀ * P = Y₀)
    (hPZ : P * Z₀ = Z₀) (hZP : Z₀ * P = Z₀)
    (hcomm : Y₀ * Z₀ = Z₀ * Y₀) :
    ∀ m : ℕ,
      let s := whitenSeq P Y₀ Z₀ m
      s.Y * s.Z = s.Z * s.Y := by
  intro m
  induction m with
  | zero => exact hcomm
  | succ k ih =>
      have hinv := coupledWhiten_core_invariant P Y₀ Z₀ hP hPY hYP hPZ hZP k
      rcases hinv with ⟨hPYk, hYPk, hPZk, hZPk⟩
      dsimp [whitenSeq, whitenStepY, whitenStepZ]
      set Yk := (whitenSeq P Y₀ Z₀ k).Y
      set Zk := (whitenSeq P Y₀ Z₀ k).Z
      set Tk := whitenT P Zk Yk
      have ih' : Yk * Zk = Zk * Yk := ih
      have hTY : Tk * Yk = Yk * Tk := by
        dsimp [Tk, whitenT]
        rw [smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
            hPYk, hYPk]
        have h1 : Zk * Yk * Yk = Yk * (Zk * Yk) := by
          calc Zk * Yk * Yk = (Yk * Zk) * Yk := by rw [ih']
            _ = Yk * (Zk * Yk) := mul_assoc _ _ _
        rw [h1]
      have hTZ : Tk * Zk = Zk * Tk := by
        dsimp [Tk, whitenT]
        rw [smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
            hPZk, hZPk, mul_assoc, ← ih', ← mul_assoc]
      calc
        (Yk * Tk) * (Tk * Zk) = Yk * (Tk * (Tk * Zk)) := by noncomm_ring
        _ = Yk * (Tk * (Zk * Tk)) := by rw [hTZ]
        _ = (Yk * Tk) * (Zk * Tk) := by noncomm_ring
        _ = (Tk * Yk) * (Zk * Tk) := by rw [hTY]
        _ = Tk * (Yk * Zk) * Tk := by noncomm_ring
        _ = Tk * (Zk * Yk) * Tk := by rw [ih']
        _ = (Tk * Zk) * (Yk * Tk) := by noncomm_ring

private lemma cubic_error_aux (P E : R)
    (hP : P * P = P) (hPE : P * E = E) (hEP : E * P = E) :
    P - (P + (1 / 2 : ℝ) • E) * (P - E) * (P + (1 / 2 : ℝ) • E) =
      (1 / 4 : ℝ) • (E ^ 2 * ((3 : ℝ) • P + E)) := by
  have h1 : (P + (1 / 2 : ℝ) • E) * (P - E) =
      P - (1 / 2 : ℝ) • E - (1 / 2 : ℝ) • (E * E) := by
    rw [add_mul, mul_sub, mul_sub, hP, hPE, smul_mul_assoc, hEP, smul_mul_assoc]
    have hE2 : (1 / 2 : ℝ) • E - E = -((1 / 2 : ℝ) • E) := by
      calc (1 / 2 : ℝ) • E - E = (1 / 2 : ℝ) • E - (1 : ℝ) • E := by rw [one_smul]
        _ = ((1 / 2 : ℝ) - 1) • E := (sub_smul _ _ _).symm
        _ = -((1 / 2 : ℝ) • E) := by norm_num
    calc
      P - E + ((1 / 2 : ℝ) • E - (1 / 2 : ℝ) • (E * E))
          = P + ((1 / 2 : ℝ) • E - E) - (1 / 2 : ℝ) • (E * E) := by abel
      _ = P - (1 / 2 : ℝ) • E - (1 / 2 : ℝ) • (E * E) := by rw [hE2]; abel
  have h2 : (P + (1 / 2 : ℝ) • E) * (P - E) * (P + (1 / 2 : ℝ) • E) =
      P - (3 / 4 : ℝ) • (E * E) - (1 / 4 : ℝ) • (E * E * E) := by
    rw [h1, sub_mul, sub_mul, mul_add, mul_add, mul_add, hP,
        mul_smul_comm, hPE, smul_mul_assoc, hEP, smul_mul_assoc, mul_smul_comm,
        smul_mul_assoc, mul_assoc E E P, hEP,
        smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul]
    have h34 : (1 / 2 : ℝ) • (E * E) + (1 / 2 * (1 / 2) : ℝ) • (E * E) = (3 / 4 : ℝ) • (E * E) := by
      rw [← add_smul]; norm_num
    have h14 : (1 / 2 * (1 / 2) : ℝ) • (E * E * E) = (1 / 4 : ℝ) • (E * E * E) := by norm_num
    rw [h14]
    calc
      P + (1 / 2 : ℝ) • E - ((1 / 2 : ℝ) • E + (1 / 2 * (1 / 2) : ℝ) • (E * E)) -
          ((1 / 2 : ℝ) • (E * E) + (1 / 4 : ℝ) • (E * E * E))
          = P - ((1 / 2 : ℝ) • (E * E) + (1 / 2 * (1 / 2) : ℝ) • (E * E)) - (1 / 4 : ℝ) • (E * E * E) +
            ((1 / 2 : ℝ) • E - (1 / 2 : ℝ) • E) := by abel
      _ = P - (3 / 4 : ℝ) • (E * E) - (1 / 4 : ℝ) • (E * E * E) := by
            rw [h34, sub_self, add_zero]
  have h_rhs : (1 / 4 : ℝ) • (E ^ 2 * ((3 : ℝ) • P + E)) =
      (3 / 4 : ℝ) • (E * E) + (1 / 4 : ℝ) • (E * E * E) := by
    rw [sq, mul_add, mul_smul_comm, mul_assoc, hEP, smul_add, smul_smul]
    have h34' : ((1 / 4 : ℝ) * 3) • (E * E) = (3 / 4 : ℝ) • (E * E) := by norm_num
    rw [h34']
  rw [h2, h_rhs]
  abel

/-- **Exact Cubic/Quadratic Error Contraction on `im(P)`:**
For `E = P - Z * Y` inside `P * R * P`, one coupled step
contracts the error via `P - Z' * Y' = (1/4 : ℝ) • (E^2 * (3 • P + E))`. -/
theorem coupledWhiten_cubic_error (P Y Z : R) (hP : P * P = P)
    (hYP : Y * P = Y) (hPZ : P * Z = Z) :
    let E := P - Z * Y
    let Y' := whitenStepY P Y Z
    let Z' := whitenStepZ P Y Z
    P - Z' * Y' = (1 / 4 : ℝ) • (E ^ 2 * ((3 : ℝ) • P + E)) := by
  intro E Y' Z'
  have hEP : E * P = E := by
    dsimp [E]; rw [sub_mul, hP, mul_assoc, hYP]
  have hPE : P * E = E := by
    dsimp [E]; rw [mul_sub, hP, ← mul_assoc, hPZ]
  have hZY : Z * Y = P - E := by
    dsimp [E]; abel
  have hT_eq : whitenT P Z Y = P + (1 / 2 : ℝ) • E := by
    unfold whitenT
    rw [hZY]
    have h1 : (3 : ℝ) • P - (P - E) = (2 : ℝ) • P + E := by
      have h3 : (3 : ℝ) • P = (2 : ℝ) • P + P := by
        calc (3 : ℝ) • P = ((2 : ℝ) + 1) • P := by norm_num
          _ = (2 : ℝ) • P + (1 : ℝ) • P := add_smul _ _ _
          _ = (2 : ℝ) • P + P := by rw [one_smul]
      rw [h3]; abel
    rw [h1, smul_add, smul_smul]
    norm_num
  have h_mid : Z' * Y' = whitenT P Z Y * (Z * Y) * whitenT P Z Y := by
    dsimp [Z', Y', whitenStepZ, whitenStepY]
    noncomm_ring
  rw [h_mid, hT_eq, hZY]
  exact cubic_error_aux P E hP hPE hEP

end CoupledWhitening

section CoreProtectedCayley

variable {R : Type*} [Ring R] [Algebra ℝ R]

/-- **Core-Protected Cayley Evolution:**
If generator `Ω` commutes with the Drazin core projector `P` (`P^2 = P`), then
`C = (1 - τ • Ω) * P_inv` commutes with `P`, and `Q * (C * P) = 0` for `Q = 1 - P`. -/
theorem core_projected_cayley_annihilates_kernel
    (P Ω P_inv : R) (τ : ℝ)
    (hP : P * P = P)
    (hcomm : Ω * P = P * Ω)
    (hL_inv : P_inv * (1 + τ • Ω) = 1)
    (hR_inv : (1 + τ • Ω) * P_inv = 1) :
    let C := (1 - τ • Ω) * P_inv
    let Q := 1 - P
    C * P = P * C ∧ Q * (C * P) = 0 := by
  intro C Q
  have hcomm_G : (τ • Ω) * P = P * (τ • Ω) := by
    rw [smul_mul_assoc, hcomm, mul_smul_comm]
  have hcomm_1G : (1 + τ • Ω) * P = P * (1 + τ • Ω) := by
    calc (1 + τ • Ω) * P = P + (τ • Ω) * P := by noncomm_ring
      _ = P + P * (τ • Ω) := by rw [hcomm_G]
      _ = P * (1 + τ • Ω) := by noncomm_ring
  have hcomm_Pinv : P_inv * P = P * P_inv := by
    calc
      P_inv * P = (P_inv * P) * ((1 + τ • Ω) * P_inv) := by rw [hR_inv, mul_one]
      _ = P_inv * (P * (1 + τ • Ω)) * P_inv := by noncomm_ring
      _ = P_inv * ((1 + τ • Ω) * P) * P_inv := by rw [hcomm_1G]
      _ = (P_inv * (1 + τ • Ω)) * P * P_inv := by noncomm_ring
      _ = P * P_inv := by rw [hL_inv, one_mul]
  have hcomm_C : C * P = P * C := by
    dsimp [C]
    calc
      ((1 - τ • Ω) * P_inv) * P = (1 - τ • Ω) * (P_inv * P) := by noncomm_ring
      _ = (1 - τ • Ω) * (P * P_inv) := by rw [hcomm_Pinv]
      _ = ((1 - τ • Ω) * P) * P_inv := by noncomm_ring
      _ = (P * (1 - τ • Ω)) * P_inv := by
            have h1m : (1 - τ • Ω) * P = P * (1 - τ • Ω) := by
              calc (1 - τ • Ω) * P = P - (τ • Ω) * P := by noncomm_ring
                _ = P - P * (τ • Ω) := by rw [hcomm_G]
                _ = P * (1 - τ • Ω) := by noncomm_ring
            rw [h1m]
      _ = P * ((1 - τ • Ω) * P_inv) := by noncomm_ring
  refine ⟨hcomm_C, ?_⟩
  dsimp [Q]
  rw [hcomm_C]
  calc
    (1 - P) * (P * C) = (P - P * P) * C := by noncomm_ring
    _ = 0 := by rw [hP, sub_self, zero_mul]

end CoreProtectedCayley

end InfoGeometry.Algebra.CoupledCoreWhiteningAndSpinorEvolution
