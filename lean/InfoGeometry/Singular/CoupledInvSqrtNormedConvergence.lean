/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.Normed.Algebra.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace InfoGeometry.Singular.CoupledInvSqrtNormedConvergence

/-!
# Quantitative Normed-Algebra Convergence of Coupled Newton–Schulz Whitening

Formalizes the rank-deficient coupled Newton–Schulz iteration on `Range(P)` used by
`ozaki2_hill_wheeler_whiten.jl` (`ozaki_psd_inv_sqrt`) for Hill–Wheeler overlap whitening:
- `T_n = (3 / 2 : ℝ) • P - (1 / 2 : ℝ) • (Z_n * Y_n)`
- `Y_{n+1} = Y_n * T_n`, `Z_{n+1} = T_n * Z_n`, initialized from `(Y_0, Z_0) = (N_s, P)`.

Main theorems:
1. `coupledIter_invariants`: preservation of `Range(P)` localization (`P Y = Y P = Y`,
   `P Z = Z P = Z`), commutativity (`Y Z = Z Y`), and the coupling invariant
   `Z_n * N_s = Y_n = N_s * Z_n`, hence `Z_n * N_s * Z_n = Z_n * Y_n`.
2. `coupledStep_error_eq` & `coupledIter_error_step`: exact cubic-quadratic error law
   `P - T u T = (3 / 4) • E^2 + (1 / 4) • E^3` for `E = P - u`.
3. `coupledIter_norm_error_le`, `coupledIter_whitening_norm_le`, and
   `coupledIter_whitening_tendsto`: whenever `‖P - N_s‖ < 1`,
   `‖P - Z_n * N_s * Z_n‖ ≤ ‖P - N_s‖ ^ (2 ^ n)` and `Z_n * N_s * Z_n → P`.
-/

section AlgebraicInvariants

variable {R : Type*} [Ring R] [Algebra ℝ R]

/-- Scalar-shifted coupled Newton–Schulz polynomial factor on `Range(P)`:
`T(P, Y, Z) = (3 / 2) P - (1 / 2) Z Y`. -/
noncomputable def coupledStepT (P Y Z : R) : R :=
  (3 / 2 : ℝ) • P - (1 / 2 : ℝ) • (Z * Y)

/-- One coupled Newton–Schulz step `(Y, Z) ↦ (Y * T, T * Z)`. -/
noncomputable def coupledStep (P : R) (YZ : R × R) : R × R :=
  let T := coupledStepT P YZ.1 YZ.2
  (YZ.1 * T, T * YZ.2)

/-- Coupled Newton–Schulz trajectory initialized at `(Y₀, Z₀) = (N_s, P)`. -/
noncomputable def coupledIter (P N_s : R) : ℕ → R × R
  | 0 => (N_s, P)
  | n + 1 => coupledStep P (coupledIter P N_s n)

private lemma coupledIter_full_invariants {P N_s : R}
    (hP : P * P = P) (hPL : P * N_s = N_s) (hPR : N_s * P = N_s) :
    ∀ n : ℕ,
      let Y := (coupledIter P N_s n).1
      let Z := (coupledIter P N_s n).2
      (P * Y = Y ∧ Y * P = Y) ∧
      (P * Z = Z ∧ Z * P = Z) ∧
      (Z * N_s = Y ∧ N_s * Z = Y) ∧
      (Y * Z = Z * Y ∧ Y * N_s = N_s * Y)
  | 0 => by
      dsimp [coupledIter]
      exact ⟨⟨hPL, hPR⟩, ⟨hP, hP⟩, ⟨hPL, hPR⟩, ⟨by rw [hPR, hPL], rfl⟩⟩
  | n + 1 => by
      have ih := coupledIter_full_invariants hP hPL hPR n
      rcases ih with ⟨⟨hPY, hYP⟩, ⟨hPZ, hZP⟩, ⟨hZN, hNZ⟩, ⟨hYZ, hYN⟩⟩
      let Y := (coupledIter P N_s n).1
      let Z := (coupledIter P N_s n).2
      let T := coupledStepT P Y Z
      have hZY_P_l : P * (Z * Y) = Z * Y := by rw [← mul_assoc, hPZ]
      have hZY_P_r : (Z * Y) * P = Z * Y := by rw [mul_assoc, hYP]
      have hZY_Y : (Z * Y) * Y = Y * (Z * Y) := by
        calc
          (Z * Y) * Y = Z * (Y * Y) := by rw [mul_assoc]
          _ = (Z * Y) * Y := by rw [← mul_assoc]
          _ = (Y * Z) * Y := by rw [hYZ]
          _ = Y * (Z * Y) := by rw [mul_assoc]
      have hZY_Z : (Z * Y) * Z = Z * (Z * Y) := by
        calc
          (Z * Y) * Z = Z * (Y * Z) := by rw [mul_assoc]
          _ = Z * (Z * Y) := by rw [hYZ]
      have hZY_N : (Z * Y) * N_s = N_s * (Z * Y) := by
        calc
          (Z * Y) * N_s = Z * (Y * N_s) := by rw [mul_assoc]
          _ = Z * (N_s * Y) := by rw [hYN]
          _ = (Z * N_s) * Y := by rw [← mul_assoc]
          _ = (N_s * Z) * Y := by rw [hZN, hNZ]
          _ = N_s * (Z * Y) := by rw [mul_assoc]
      have hPT : P * T = T := by
        dsimp [T, coupledStepT]
        rw [mul_sub, mul_smul_comm, mul_smul_comm, hP, hZY_P_l]
      have hTP : T * P = T := by
        dsimp [T, coupledStepT]
        rw [sub_mul, smul_mul_assoc, smul_mul_assoc, hP, hZY_P_r]
      have hTY : T * Y = Y * T := by
        dsimp [T, coupledStepT]
        rw [sub_mul, mul_sub, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm]
        rw [hPY, hYP, hZY_Y]
      have hTZ : T * Z = Z * T := by
        dsimp [T, coupledStepT]
        rw [sub_mul, mul_sub, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm]
        rw [hPZ, hZP, hZY_Z]
      have hTN : T * N_s = N_s * T := by
        dsimp [T, coupledStepT]
        rw [sub_mul, mul_sub, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm]
        rw [hPL, hPR, hZY_N]
      dsimp [coupledIter, coupledStep]
      change (P * (Y * T) = Y * T ∧ (Y * T) * P = Y * T) ∧
        (P * (T * Z) = T * Z ∧ (T * Z) * P = T * Z) ∧
        ((T * Z) * N_s = Y * T ∧ N_s * (T * Z) = Y * T) ∧
        ((Y * T) * (T * Z) = (T * Z) * (Y * T) ∧ (Y * T) * N_s = N_s * (Y * T))
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · rw [← mul_assoc, hPY]
      · rw [mul_assoc, hTP]
      · rw [← mul_assoc, hPT]
      · rw [mul_assoc, hZP]
      · rw [mul_assoc, hZN, hTY]
      · rw [← mul_assoc, ← hTN, mul_assoc, hNZ, hTY]
      · calc
          (Y * T) * (T * Z) = (T * Y) * (Z * T) := by rw [hTY, hTZ]
          _ = T * (Y * Z) * T := by noncomm_ring
          _ = T * (Z * Y) * T := by rw [hYZ]
          _ = (T * Z) * (Y * T) := by noncomm_ring
      · calc
          (Y * T) * N_s = Y * (T * N_s) := by rw [mul_assoc]
          _ = Y * (N_s * T) := by rw [hTN]
          _ = (Y * N_s) * T := by rw [← mul_assoc]
          _ = (N_s * Y) * T := by rw [hYN]
          _ = N_s * (Y * T) := by rw [mul_assoc]

/-- Range localization and `Z_n * N_s = Y_n` invariants along the coupled iteration. -/
theorem coupledIter_invariants {P N_s : R}
    (hP : P * P = P) (hPL : P * N_s = N_s) (hPR : N_s * P = N_s) (n : ℕ) :
    let Y := (coupledIter P N_s n).1
    let Z := (coupledIter P N_s n).2
    (P * Y = Y ∧ Y * P = Y) ∧
    (P * Z = Z ∧ Z * P = Z) ∧
    (Z * N_s = Y ∧ N_s * Z = Y) := by
  have h := coupledIter_full_invariants hP hPL hPR n
  exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- Along the coupled Newton–Schulz sequence, the whitening product
`Z_n * N_s * Z_n` equals the scalar-track product `Z_n * Y_n`. -/
theorem coupledIter_whitening_eq_prod {P N_s : R}
    (hP : P * P = P) (hPL : P * N_s = N_s) (hPR : N_s * P = N_s) (n : ℕ) :
    (coupledIter P N_s n).2 * N_s * (coupledIter P N_s n).2 =
      (coupledIter P N_s n).2 * (coupledIter P N_s n).1 := by
  have hinv := coupledIter_full_invariants hP hPL hPR n
  have hNZ : N_s * (coupledIter P N_s n).2 = (coupledIter P N_s n).1 := hinv.2.2.1.2
  rw [mul_assoc, hNZ]

/-- Exact error polynomial for one coupled step on `Range(P)`:
if `P * P = P`, `P * u = u`, `u * P = u`, `E = P - u`, and
`T = (3 / 2 : ℝ) • P - (1 / 2 : ℝ) • u`, then
`P - T * u * T = (3 / 4 : ℝ) • (E * E) + (1 / 4 : ℝ) • (E * E * E)`. -/
theorem coupledStep_error_eq {P u : R}
    (hP : P * P = P) (hPL : P * u = u) (hPR : u * P = u) :
    let E := P - u
    let T := (3 / 2 : ℝ) • P - (1 / 2 : ℝ) • u
    P - T * u * T = (3 / 4 : ℝ) • (E * E) + (1 / 4 : ℝ) • (E * E * E) := by
  intro E T
  have hPE : P * E = E := by dsimp [E]; rw [mul_sub, hP, hPL]
  have hEP : E * P = E := by dsimp [E]; rw [sub_mul, hP, hPR]
  have hEEP : (E * E) * P = E * E := by rw [mul_assoc, hEP]
  have hEEEP : (E * E * E) * P = E * E * E := by rw [mul_assoc, hEP]
  have hu : u = P - E := by dsimp [E]; abel
  have hT : T = P + (1 / 2 : ℝ) • E := by
    dsimp [T, E]
    have hsplit : (3 / 2 : ℝ) • P = (1 : ℝ) • P + (1 / 2 : ℝ) • P := by
      rw [← add_smul]; norm_num
    rw [hsplit, one_smul, smul_sub]
    abel
  have hTu : T * u = P - (1 / 2 : ℝ) • E - (1 / 2 : ℝ) • (E * E) := by
    have hhalf : E = (1 / 2 : ℝ) • E + (1 / 2 : ℝ) • E := by
      have h1 : (1 : ℝ) • E = ((1 / 2 : ℝ) + (1 / 2 : ℝ)) • E := by
        rw [one_smul]
        norm_num
      simpa [one_smul, add_smul] using h1
    calc
      T * u = (P + (1 / 2 : ℝ) • E) * (P - E) := by rw [hT, hu]
      _ = P * (P - E) + ((1 / 2 : ℝ) • E) * (P - E) := by rw [add_mul]
      _ = (P * P - P * E) + (1 / 2 : ℝ) • (E * P - E * E) := by
            rw [smul_mul_assoc]
            congr 1
            · exact mul_sub P P E
            · congr 1
              exact mul_sub E P E
      _ = (P - E) + (1 / 2 : ℝ) • (E - E * E) := by rw [hP, hPE, hEP]
      _ = (P - ((1 / 2 : ℝ) • E + (1 / 2 : ℝ) • E)) +
            ((1 / 2 : ℝ) • E - (1 / 2 : ℝ) • (E * E)) := by
            rw [smul_sub]
            conv_lhs => arg 1; arg 2; rw [hhalf]
      _ = P - (1 / 2 : ℝ) • E - (1 / 2 : ℝ) • (E * E) := by abel
  have hTuP : T * u * P = P - (1 / 2 : ℝ) • E - (1 / 2 : ℝ) • (E * E) := by
    rw [hTu, sub_mul, sub_mul, smul_mul_assoc, smul_mul_assoc, hP, hEP, hEEP]
  have hTuE : T * u * ((1 / 2 : ℝ) • E) =
      (1 / 2 : ℝ) • E - (1 / 4 : ℝ) • (E * E) - (1 / 4 : ℝ) • (E * E * E) := by
    rw [hTu, mul_smul_comm, sub_mul, sub_mul, smul_mul_assoc, smul_mul_assoc, hPE]
    rw [smul_sub, smul_sub, smul_smul, smul_smul]
    norm_num
  have hTuT : T * u * T = P - (3 / 4 : ℝ) • (E * E) - (1 / 4 : ℝ) • (E * E * E) := by
    calc
      T * u * T = T * u * (P + (1 / 2 : ℝ) • E) := by rw [hT]
      _ = T * u * P + T * u * ((1 / 2 : ℝ) • E) := by rw [mul_add]
      _ = (P - (1 / 2 : ℝ) • E - (1 / 2 : ℝ) • (E * E)) +
            ((1 / 2 : ℝ) • E - (1 / 4 : ℝ) • (E * E) - (1 / 4 : ℝ) • (E * E * E)) := by
            rw [hTuP, hTuE]
      _ = P - ((1 / 2 : ℝ) • (E * E) + (1 / 4 : ℝ) • (E * E)) -
            (1 / 4 : ℝ) • (E * E * E) := by abel
      _ = P - (3 / 4 : ℝ) • (E * E) - (1 / 4 : ℝ) • (E * E * E) := by
            rw [← add_smul]; norm_num
  rw [hTuT]
  abel

/-- One-step error recurrence for `E_n = P - Z_n * Y_n` along `coupledIter`:
`E_{n+1} = (3 / 4) • E_n^2 + (1 / 4) • E_n^3`. -/
theorem coupledIter_error_step {P N_s : R}
    (hP : P * P = P) (hPL : P * N_s = N_s) (hPR : N_s * P = N_s) (n : ℕ) :
    let Yn := (coupledIter P N_s n).1
    let Zn := (coupledIter P N_s n).2
    let En := P - Zn * Yn
    P - (coupledIter P N_s (n + 1)).2 * (coupledIter P N_s (n + 1)).1 =
      (3 / 4 : ℝ) • (En * En) + (1 / 4 : ℝ) • (En * En * En) := by
  have hinv := coupledIter_full_invariants hP hPL hPR n
  have hPL_ZY : P * ((coupledIter P N_s n).2 * (coupledIter P N_s n).1) =
      (coupledIter P N_s n).2 * (coupledIter P N_s n).1 := by
    rw [← mul_assoc, hinv.2.1.1]
  have hPR_ZY : ((coupledIter P N_s n).2 * (coupledIter P N_s n).1) * P =
      (coupledIter P N_s n).2 * (coupledIter P N_s n).1 := by
    rw [mul_assoc, hinv.1.2]
  have hprod :
      (coupledIter P N_s (n + 1)).2 * (coupledIter P N_s (n + 1)).1 =
        coupledStepT P (coupledIter P N_s n).1 (coupledIter P N_s n).2 *
          ((coupledIter P N_s n).2 * (coupledIter P N_s n).1) *
          coupledStepT P (coupledIter P N_s n).1 (coupledIter P N_s n).2 := by
    dsimp [coupledIter, coupledStep]
    noncomm_ring
  rw [hprod]
  exact coupledStep_error_eq hP hPL_ZY hPR_ZY

end AlgebraicInvariants

section NormedConvergence

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]

private lemma id_le_two_pow : ∀ n : ℕ, n ≤ 2 ^ n
  | 0 => by omega
  | n + 1 => by
      have ih := id_le_two_pow n
      have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      rw [pow_succ]
      omega

private lemma tendsto_two_pow_atTop :
    Filter.Tendsto (fun n : ℕ => 2 ^ n) Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun _ hn => le_trans hn (id_le_two_pow _)⟩

/-- Doubly exponential norm contraction for `P - Z_n * Y_n` whenever `‖P - N_s‖ < 1`:
`‖P - (coupledIter P N_s n).2 * (coupledIter P N_s n).1‖ ≤ ‖P - N_s‖ ^ (2 ^ n)`. -/
theorem coupledIter_norm_error_le {P N_s : R}
    (hP : P * P = P) (hPL : P * N_s = N_s) (hPR : N_s * P = N_s)
    (h_contr : ‖P - N_s‖ < 1) :
    ∀ n : ℕ, ‖P - (coupledIter P N_s n).2 * (coupledIter P N_s n).1‖ ≤ ‖P - N_s‖ ^ (2 ^ n)
  | 0 => by
      dsimp [coupledIter]
      rw [hPL]
      simp only [pow_one, le_refl]
  | n + 1 => by
      have ih := coupledIter_norm_error_le hP hPL hPR h_contr n
      let En := P - (coupledIter P N_s n).2 * (coupledIter P N_s n).1
      have hstep := coupledIter_error_step hP hPL hPR n
      have hEn_le1 : ‖En‖ ≤ 1 :=
        le_trans ih (pow_le_one₀ (norm_nonneg _) h_contr.le)
      have hEn_nonneg : 0 ≤ ‖En‖ := norm_nonneg _
      have hEE : ‖En * En‖ ≤ ‖En‖ ^ 2 := by
        simpa [pow_two] using norm_mul_le En En
      have hEEE : ‖En * En * En‖ ≤ ‖En‖ ^ 3 := by
        calc
          ‖En * En * En‖ ≤ ‖En * En‖ * ‖En‖ := norm_mul_le _ _
          _ ≤ ‖En‖ ^ 2 * ‖En‖ := mul_le_mul_of_nonneg_right hEE hEn_nonneg
          _ = ‖En‖ ^ 3 := by ring
      have hcub : ‖En‖ ^ 3 ≤ ‖En‖ ^ 2 := by
        nlinarith [sq_nonneg ‖En‖, hEn_nonneg, hEn_le1]
      have hnorm :
          ‖P - (coupledIter P N_s (n + 1)).2 * (coupledIter P N_s (n + 1)).1‖ ≤ ‖En‖ ^ 2 := by
        rw [hstep]
        calc
          ‖(3 / 4 : ℝ) • (En * En) + (1 / 4 : ℝ) • (En * En * En)‖
              ≤ ‖(3 / 4 : ℝ) • (En * En)‖ + ‖(1 / 4 : ℝ) • (En * En * En)‖ := norm_add_le _ _
          _ = (3 / 4 : ℝ) * ‖En * En‖ + (1 / 4 : ℝ) * ‖En * En * En‖ := by
                rw [norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num),
                  Real.norm_of_nonneg (by norm_num)]
          _ ≤ (3 / 4 : ℝ) * ‖En‖ ^ 2 + (1 / 4 : ℝ) * ‖En‖ ^ 3 := by linarith [hEE, hEEE]
          _ ≤ (3 / 4 : ℝ) * ‖En‖ ^ 2 + (1 / 4 : ℝ) * ‖En‖ ^ 2 := by linarith [hcub]
          _ = ‖En‖ ^ 2 := by ring
      calc
        ‖P - (coupledIter P N_s (n + 1)).2 * (coupledIter P N_s (n + 1)).1‖
            ≤ ‖En‖ ^ 2 := hnorm
        _ ≤ (‖P - N_s‖ ^ (2 ^ n)) ^ 2 := pow_le_pow_left₀ hEn_nonneg ih 2
        _ = ‖P - N_s‖ ^ (2 ^ n * 2) := by rw [← pow_mul]
        _ = ‖P - N_s‖ ^ (2 ^ (n + 1)) := by rw [pow_succ 2 n]

/-- Explicit norm bound on the Hill–Wheeler whitening error `P - Z_n * N_s * Z_n`:
`‖P - Z_n * N_s * Z_n‖ ≤ ‖P - N_s‖ ^ (2 ^ n)`. -/
theorem coupledIter_whitening_norm_le {P N_s : R}
    (hP : P * P = P) (hPL : P * N_s = N_s) (hPR : N_s * P = N_s)
    (h_contr : ‖P - N_s‖ < 1) (n : ℕ) :
    ‖P - (coupledIter P N_s n).2 * N_s * (coupledIter P N_s n).2‖ ≤ ‖P - N_s‖ ^ (2 ^ n) := by
  rw [coupledIter_whitening_eq_prod hP hPL hPR n]
  exact coupledIter_norm_error_le hP hPL hPR h_contr n

/-- **Convergence of Coupled Newton–Schulz Whitening:**
When `‖P - N_s‖ < 1`, the whitened iterates `Z_n * N_s * Z_n` converge to the
range projector `P` doubly exponentially in any normed `ℝ`-algebra. -/
theorem coupledIter_whitening_tendsto {P N_s : R}
    (hP : P * P = P) (hPL : P * N_s = N_s) (hPR : N_s * P = N_s)
    (h_contr : ‖P - N_s‖ < 1) :
    Filter.Tendsto (fun n => (coupledIter P N_s n).2 * N_s * (coupledIter P N_s n).2)
      Filter.atTop (nhds P) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hpow_lim :
      Filter.Tendsto (fun n : ℕ => ‖P - N_s‖ ^ (2 ^ n)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) h_contr).comp tendsto_two_pow_atTop
  refine squeeze_zero (fun _ => norm_nonneg _) ?_ hpow_lim
  intro n
  rw [norm_sub_rev]
  exact coupledIter_whitening_norm_le hP hPL hPR h_contr n

end NormedConvergence

end InfoGeometry.Singular.CoupledInvSqrtNormedConvergence
