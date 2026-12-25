/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Epistemology.JungianEpistemicCompiler

/-!
# Nilpotent-First Epistemic Engine: Unified Bridge to `JungianEpistemicCompiler`

This module connects the `OperatorAlgebra.PeirceSpine.NilpotentFirstEpistemicEngine` namespace
directly to the canonical, wrapper-free theorems owned by
`InfoGeometry.Epistemology.JungianEpistemicCompiler` (`Part VI: NilpotentFirstEpistemicEngine`)
and `InfoGeometry.OperatorAlgebra.PeirceSpine.Basic` (`comm`, `anticomm`), eliminating duplicate
definitions of `comm`, `anticomm`, and duplicate proof scripts.
-/

namespace InfoGeometry.OperatorAlgebra.PeirceSpine.NilpotentFirstEpistemicEngine

open InfoGeometry.OperatorAlgebra.PeirceSpine
open InfoGeometry.Epistemology.JungianEpistemicCompiler

variable {B : Type*} [Ring B]

/-- Emergent left chiral horizon projector `P = N₊ N₋`. -/
def emP (Np Nm : B) : B := Np * Nm

/-- Emergent right shadow horizon projector `Q = N₋ N₊`. -/
def emQ (Np Nm : B) : B := Nm * Np

/-- Lorentz `sl₂` grading generator `H = [N₊, N₋]`. -/
def emH (Np Nm : B) : B := comm Np Nm

/-- SUSY–Poincaré translation / emergent metric `V = {N₊, N₋}`. -/
def emV (Np Nm : B) : B := anticomm Np Nm

/-- Dirac split chiral block `Φ = N₊ + N₋`. -/
def emPhi (Np Nm : B) : B := Np + Nm

/-- Chiral current `J = N₊ − N₋`. -/
def emJ (Np Nm : B) : B := Np - Nm

/-- Grade `+2` uncertainty anomaly `Ω₊₂ = (N + A)²`. -/
def uncertaintyGrade2 (N A : B) : B := (N + A) * (N + A)

/-- **Stage A₁ (`stage_A1_emergent_idempotent_horizons`)**:
From pure square-zero nilpotents `(Np, Nm)` satisfying the von Neumann–Jordan triple regularity
`Np * Nm * Np = Np` and `Nm * Np * Nm = Nm`, the bilinear condensates `P = Np * Nm` and `Q = Nm * Np`
precipitate as mutually orthogonal idempotent projectors, absorbing `Np` and `Nm` chirally. -/
theorem stage_A1_emergent_idempotent_horizons (Np Nm : B)
    (hnp : Np * Np = 0) (hnm : Nm * Nm = 0)
    (hnpn : Np * Nm * Np = Np) (hnmn : Nm * Np * Nm = Nm) :
    let P := emP Np Nm
    let Q := emQ Np Nm
    P * P = P ∧
    Q * Q = Q ∧
    P * Q = 0 ∧
    Q * P = 0 ∧
    P * Np = Np ∧
    Np * Q = Np ∧
    Q * Nm = Nm ∧
    Nm * P = Nm ∧
    Np * P = 0 ∧
    Q * Np = 0 := by
  have hPP : (Np * Nm) * (Np * Nm) = Np * Nm := by
    rw [← mul_assoc (Np * Nm) Np Nm, hnpn]
  have hQQ : (Nm * Np) * (Nm * Np) = Nm * Np := by
    rw [← mul_assoc (Nm * Np) Nm Np, hnmn]
  have hPQ : (Np * Nm) * (Nm * Np) = 0 := by
    calc (Np * Nm) * (Nm * Np)
      _ = Np * (Nm * Nm) * Np := by simp only [mul_assoc]
      _ = 0                   := by rw [hnm, mul_zero, zero_mul]
  have hQP : (Nm * Np) * (Np * Nm) = 0 := by
    calc (Nm * Np) * (Np * Nm)
      _ = Nm * (Np * Np) * Nm := by simp only [mul_assoc]
      _ = 0                   := by rw [hnp, mul_zero, zero_mul]
  have hNpP : Np * (Np * Nm) = 0 := by
    rw [← mul_assoc, hnp, zero_mul]
  have hQNp : (Nm * Np) * Np = 0 := by
    rw [mul_assoc, hnp, mul_zero]
  dsimp [emP, emQ]
  exact ⟨hPP, hQQ, hPQ, hQP, hnpn, by rw [← mul_assoc, hnpn],
         hnmn, by rw [← mul_assoc, hnmn], hNpP, hQNp⟩

/-- **Stage A₂–A₃ (`stage_A2_A3_lorentz_sl2_and_susy_poincare_genesis`)**:
Lorentz `sl₂`, SUSY–Poincaré translation unit `V = {Np, Nm}`, and Para-Kähler Dirac split. -/
theorem stage_A2_A3_lorentz_sl2_and_susy_poincare_genesis (Np Nm : B)
    (hnp : Np * Np = 0) (hnm : Nm * Nm = 0)
    (hnpn : Np * Nm * Np = Np) (hnmn : Nm * Np * Nm = Nm) :
    let H := emH Np Nm
    let V := emV Np Nm
    comm H Np = Np + Np ∧
    comm H Nm = -(Nm + Nm) ∧
    V * V = V ∧
    H * H = V ∧
    comm V Np = 0 ∧
    comm V Nm = 0 ∧
    comm V H = 0 ∧
    (Np + Nm) * (Np + Nm) = V ∧
    (Np - Nm) * (Np - Nm) = -V ∧
    anticomm (Np + Nm) (Np - Nm) = 0 ∧
    (Np - Nm) * (Np + Nm) = H := by
  rcases stage_A1_emergent_idempotent_horizons Np Nm hnp hnm hnpn hnmn with
    ⟨hPP, hQQ, hPQ, hQP, hPNp, hNpQ, hQNm, hNmP, hNpP, hQNp⟩
  dsimp [emP, emQ] at hPP hQQ hPQ hQP hPNp hNpQ hQNm hNmP hNpP hQNp
  have hNmQ : Nm * (Nm * Np) = 0 := by rw [← mul_assoc, hnm, zero_mul]
  have hPNm : (Np * Nm) * Nm = 0 := by rw [mul_assoc, hnm, mul_zero]
  dsimp [emH, emV, InfoGeometry.OperatorAlgebra.PeirceSpine.comm,
    InfoGeometry.OperatorAlgebra.PeirceSpine.anticomm]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [sub_mul, mul_sub, hPNp, hQNp, hNpP, hNpQ]; abel
  · simp only [sub_mul, mul_sub, hPNm, hQNm, hNmP, hNmQ]; abel
  · simp only [add_mul, mul_add, hPP, hPQ, hQP, hQQ]; abel
  · simp only [sub_mul, mul_sub, hPP, hPQ, hQP, hQQ]; abel
  · simp only [add_mul, mul_add, hPNp, hQNp, hNpP, hNpQ]; abel
  · simp only [add_mul, mul_add, hPNm, hQNm, hNmP, hNmQ]; abel
  · simp only [add_mul, mul_add, sub_mul, mul_sub, hPP, hPQ, hQP, hQQ]; abel
  · simp only [add_mul, mul_add, hnp, hnm]; abel
  · simp only [sub_mul, mul_sub, hnp, hnm]; abel
  · simp only [add_mul, mul_add, sub_mul, mul_sub, hnp, hnm]; abel
  · simp only [mul_add, sub_mul, hnp, hnm]; abel

/-- **Stage A₅–A₆ (`stage_A5_A6_cartan_curvature_bianchi_and_5graded_kantor_closure`)**:
Élie Cartan curvature equation, non-abelian Bianchi identity, grade `+2` uncertainty anomaly,
and universal 5-graded Kantor closure identity. -/
theorem stage_A5_A6_cartan_curvature_bianchi_and_5graded_kantor_closure
    (Np Nm Ap Am Z : B) (hNp : Np * Np = 0) :
    let Dp := Np + Ap
    let Dm := Nm + Am
    let Ω_p2 := uncertaintyGrade2 Np Ap
    (Dp * Dm - Dm * Dp) - (Np * Nm - Nm * Np) =
      comm Np Am + comm Ap Nm + comm Ap Am ∧
    comm Dp (comm Dm Z) + comm Dm (comm Z Dp) + comm Z (comm Dp Dm) = 0 ∧
    Ω_p2 = anticomm Np Ap + Ap * Ap ∧
    comm (comm Dp Dm) Dp =
      (Dp * Dm * Dp + Dp * Dm * Dp) - anticomm Ω_p2 Dm := by
  dsimp [uncertaintyGrade2, InfoGeometry.OperatorAlgebra.PeirceSpine.comm,
    InfoGeometry.OperatorAlgebra.PeirceSpine.anticomm]
  refine ⟨by noncomm_ring, by noncomm_ring, ?_, by noncomm_ring⟩
  · simp only [add_mul, mul_add, hNp, zero_add]; abel

end InfoGeometry.OperatorAlgebra.PeirceSpine.NilpotentFirstEpistemicEngine
