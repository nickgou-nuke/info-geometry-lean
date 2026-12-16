/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.OperatorAlgebra.TwoIdempotentModularCutting
import InfoGeometry.Analysis.RieffelVanDaeleModularBridge
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum

/-!
# Longo Modular Cutting Projection and Rieffel–van Daele Bridge

Bridges Layer 1 (`TwoIdempotentModularCutting`) and Layer 5 (`RieffelVanDaeleModularBridge`):
1. For any closed real subspace `K` of a complex Hilbert space `H` (with `mulISubmodule K`
   complete), the orthogonal projections `P = K.starProjection` and
   `Q = (mulISubmodule K).starProjection` in `H →L[ℝ] H` satisfy all two-idempotent laws
   (`D P Q * B P Q = -(B P Q * D P Q)`, Pythagorean law `D^2 + B^2 = 1`, Kato intertwining).
2. Under `IsUnit (upsilon P Q)` (`1 ∉ σ(Δ)`), Longo's modular cutting projection
   `Π_L := P * ↑u⁻¹ * Q` is an oblique idempotent (`Π_L^2 = Π_L`, `Π_L * P = P`,
   `Π_L * (1 - Q) = 0`), satisfies Kato transport `(1 + [P, Q] * ↑u⁻¹) * W₂₁ = 1`, and
   reduces to `P * (1 + Δ) * ↑w⁻¹` whenever `B * (1 + Δ) = 1 - Δ`.
3. Modular impedance Cayley equivalence `B * (1 + Δ) = 1 - Δ ↔ (1 + B) * Δ = 1 - B`.
4. Explicit `2 × 2` real matrix spectral-gap witnesses (regular angle `π/4` with
   `Π_L = !![1, 1; 0, 0]` vs. singular orthogonal pair `π/2` with `Υ = 0`).
-/

namespace InfoGeometry.OperatorAlgebra.LongoModularCuttingBridge

open InfoGeometry.OperatorAlgebra.TwoIdempotentModularCutting
open InfoGeometry.Analysis.RieffelVanDaeleModular

section AbstractLongoAndImpedance

variable {A : Type*} [Ring A]

/-- Longo's oblique modular cutting projection `Π_L = P * u⁻¹ * Q` for a unit `u = Υ`. -/
def longoCuttingProj (P Q : A) (u : Aˣ) : A :=
  P * ↑u⁻¹ * Q

theorem longoCuttingProj_idem (P Q : A) (hP : P * P = P) (hQ : Q * Q = Q)
    {u : Aˣ} (hu : (u : A) = upsilon P Q) :
    longoCuttingProj P Q u * longoCuttingProj P Q u = longoCuttingProj P Q u := by
  dsimp only [longoCuttingProj]
  have hmulP := (longos_cutting_algebraic hu hP hQ).2.1
  calc
    (P * ↑u⁻¹ * Q) * (P * ↑u⁻¹ * Q)
        = ((P * ↑u⁻¹ * Q) * P) * ↑u⁻¹ * Q := by simp only [mul_assoc]
    _ = P * ↑u⁻¹ * Q := by rw [hmulP]

/-- Cayley equivalence between the modular impedance `B = P + Q - 1` and Tomita's
modular operator `Δ`. -/
theorem modularImpedance_cayley_iff (B Δ : A) :
    B * (1 + Δ) = 1 - Δ ↔ (1 + B) * Δ = 1 - B := by
  constructor
  · intro h
    calc
      (1 + B) * Δ = Δ + B * Δ := by noncomm_ring
      _ = 1 - B + (B * (1 + Δ) - (1 - Δ)) := by noncomm_ring
      _ = 1 - B := by rw [h, sub_self, add_zero]
  · intro h
    calc
      B * (1 + Δ) = B + B * Δ := by noncomm_ring
      _ = 1 - Δ + ((1 + B) * Δ - (1 - B)) := by noncomm_ring
      _ = 1 - Δ := by rw [h, sub_self, add_zero]

end AbstractLongoAndImpedance

section RieffelVanDaeleTwoIdempotent

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

noncomputable local instance complexBaseRealInner : InnerProductSpace ℝ H :=
  InnerProductSpace.complexToReal

/-- Real orthogonal projection onto the standard real subspace `K` in `H →L[ℝ] H`. -/
noncomputable abbrev rvdP (K : Submodule ℝ H) [CompleteSpace K] : H →L[ℝ] H :=
  K.starProjection

/-- Real orthogonal projection onto `i K` in `H →L[ℝ] H`. -/
noncomputable abbrev rvdQ (K : Submodule ℝ H) [CompleteSpace (mulISubmodule K)] : H →L[ℝ] H :=
  (mulISubmodule K).starProjection

omit [CompleteSpace H] in
theorem rvdP_idem (K : Submodule ℝ H) [CompleteSpace K] : rvdP K * rvdP K = rvdP K :=
  K.isIdempotentElem_starProjection.eq

omit [CompleteSpace H] in
theorem rvdQ_idem (K : Submodule ℝ H) [CompleteSpace (mulISubmodule K)] :
    rvdQ K * rvdQ K = rvdQ K :=
  (mulISubmodule K).isIdempotentElem_starProjection.eq

omit [CompleteSpace H] in
theorem rvd_DB_anticomm (K : Submodule ℝ H) [CompleteSpace K] [CompleteSpace (mulISubmodule K)] :
    D (rvdP K) (rvdQ K) * B (rvdP K) (rvdQ K) =
      -(B (rvdP K) (rvdQ K) * D (rvdP K) (rvdQ K)) := by
  rw [B_mul_D (rvdP K) (rvdQ K) (rvdP_idem K) (rvdQ_idem K), neg_neg]

omit [CompleteSpace H] in
theorem rvd_D_sq_add_B_sq (K : Submodule ℝ H) [CompleteSpace K] [CompleteSpace (mulISubmodule K)] :
    D (rvdP K) (rvdQ K) * D (rvdP K) (rvdQ K) + B (rvdP K) (rvdQ K) * B (rvdP K) (rvdQ K) = 1 :=
  D_sq_add_B_sq (rvdP K) (rvdQ K) (rvdP_idem K) (rvdQ_idem K)

omit [CompleteSpace H] in
theorem rvd_katoW_intertwine (K : Submodule ℝ H) [CompleteSpace K]
    [CompleteSpace (mulISubmodule K)] :
    katoW (rvdQ K) (rvdP K) * rvdP K = rvdQ K * katoW (rvdQ K) (rvdP K) :=
  katoW_intertwine (rvdP K) (rvdQ K) (rvdP_idem K) (rvdQ_idem K)

omit [CompleteSpace H] in
theorem rvd_longoCutting_laws (K : Submodule ℝ H) [CompleteSpace K]
    [CompleteSpace (mulISubmodule K)] {u : (H →L[ℝ] H)ˣ}
    (hu : (u : H →L[ℝ] H) = upsilon (rvdP K) (rvdQ K)) :
    longoCuttingProj (rvdP K) (rvdQ K) u * longoCuttingProj (rvdP K) (rvdQ K) u =
        longoCuttingProj (rvdP K) (rvdQ K) u ∧
      longoCuttingProj (rvdP K) (rvdQ K) u * rvdP K = rvdP K ∧
      longoCuttingProj (rvdP K) (rvdQ K) u * (1 - rvdQ K) = 0 ∧
      ((1 : H →L[ℝ] H) + (rvdP K * rvdQ K - rvdQ K * rvdP K) * ↑u⁻¹) *
        katoW (rvdQ K) (rvdP K) = 1 := by
  have h1 := longos_cutting_algebraic hu (rvdP_idem K) (rvdQ_idem K)
  refine ⟨longoCuttingProj_idem (rvdP K) (rvdQ K) (rvdP_idem K) (rvdQ_idem K) hu, h1.2.1,
    h1.2.2, katoW_unit_inv_right hu (rvdP_idem K) (rvdQ_idem K)⟩

omit [CompleteSpace H] in
theorem rvd_longoCutting_delta_form (K : Submodule ℝ H) [CompleteSpace K]
    [CompleteSpace (mulISubmodule K)] {u w : (H →L[ℝ] H)ˣ}
    (hu : (u : H →L[ℝ] H) = upsilon (rvdP K) (rvdQ K)) (Δ : H →L[ℝ] H)
    (hw : (w : H →L[ℝ] H) = 1 - Δ)
    (hBΔ : B (rvdP K) (rvdQ K) * (1 + Δ) = 1 - Δ) :
    longoCuttingProj (rvdP K) (rvdQ K) u = rvdP K * (1 + Δ) * ↑w⁻¹ :=
  longos_cutting_delta_form hu Δ hw hBΔ (rvdP_idem K) (rvdQ_idem K)

end RieffelVanDaeleTwoIdempotent

section ConcreteSpectralGapWitnesses

/-- Regular `2 × 2` projection `P = !![1, 0; 0, 0]`. -/
def P_reg : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]

/-- Rotated projection `Q = !![1/2, 1/2; 1/2, 1/2]` at angle `π/4` relative to `P_reg`. -/
noncomputable def Q_reg : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 1 / 2; 1 / 2, 1 / 2]

/-- Complementary-loss projection `Q_sing = !![0, 0; 0, 1]` at angle `π/2` relative to `P_reg`. -/
def Q_sing : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 0, 1]

theorem P_reg_idem : P_reg * P_reg = P_reg := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [P_reg, Matrix.mul_apply, Fin.sum_univ_two]

theorem Q_reg_idem : Q_reg * Q_reg = Q_reg := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Q_reg, Matrix.mul_apply, Fin.sum_univ_two]

theorem Q_sing_idem : Q_sing * Q_sing = Q_sing := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Q_sing, Matrix.mul_apply, Fin.sum_univ_two]

theorem upsilon_reg_eq :
    upsilon P_reg Q_reg = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [upsilon, B, P_reg, Q_reg, Matrix.mul_apply, Fin.sum_univ_two]

/-- Certified unit `u_reg = (1/2) • I` with inverse `2 • I` realizing regular Longo cutting. -/
noncomputable def u_reg : (Matrix (Fin 2) (Fin 2) ℝ)ˣ where
  val := (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  inv := (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num

theorem longoCutting_reg_eq :
    longoCuttingProj P_reg Q_reg u_reg = !![1, 1; 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [longoCuttingProj, u_reg, P_reg, Q_reg, Matrix.mul_apply, Fin.sum_univ_two]

theorem longoCutting_reg_idem :
    longoCuttingProj P_reg Q_reg u_reg * longoCuttingProj P_reg Q_reg u_reg =
      longoCuttingProj P_reg Q_reg u_reg :=
  longoCuttingProj_idem P_reg Q_reg P_reg_idem Q_reg_idem upsilon_reg_eq.symm

/-- Spectral-gap obstruction witness: at angle `π/2`, `upsilon P_reg Q_sing = 0` is non-invertible. -/
theorem upsilon_sing_not_isUnit : ¬ IsUnit (upsilon P_reg Q_sing) := by
  have h0 : upsilon P_reg Q_sing = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [upsilon, B, P_reg, Q_sing, Matrix.mul_apply, Fin.sum_univ_two]
  rw [h0]
  exact not_isUnit_zero

end ConcreteSpectralGapWitnesses

end InfoGeometry.OperatorAlgebra.LongoModularCuttingBridge
