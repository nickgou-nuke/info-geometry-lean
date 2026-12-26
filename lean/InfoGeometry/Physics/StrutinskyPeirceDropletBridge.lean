/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic
import InfoGeometry.Physics.ChiralBirefringentLaxMadelungBridge

/-!
# Strutinsky Peirce `(P, Q)` Bulk–Cavity Shell-Plus-Droplet Bridge

Formalizes:
1. `peirce_energy_decomposition`: `E_tot(ρ, H) = E_droplet(P, ρ, H) + E_shell(Q, ρ, H) + E_couple(P, Q, ρ, H)`.
2. `strutinsky_exact_decomposition_of_commuting_projector`: when `[P, ρ] = 0`, `E_couple = 0` and
   `E_tot = E_droplet + E_shell`.
3. `strutinsky_shell_plus_droplet_identity`: `E_tot(ρ, H) = E_tot(ρ_smooth, H) + E_shell(ρ, ρ_smooth, H)`.
4. `strutinsky_second_order_stationarity`: second-order variational expansion around `(ρ_smooth, H_smooth)`.
5. `strutinsky_shell_weyl_invariant_of_incompressible`: particle-conserving shell fluctuations
   (`dropletWeylDilation (ρ - ρ_smooth) = 0`) are invariant under central Weyl shifts `H ↦ H + c • 1`.
-/

set_option autoImplicit false

namespace InfoGeometry.Physics

open Matrix Finset BigOperators
open InfoGeometry.Physics.ChiralBirefringentLaxMadelungBridge

noncomputable section

section StrutinskyPeirceSplit

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Total microscopic RHB energy `E_tot(ρ, H) = Tr(ρ * H)`. -/
def totalEnergy (ρ H : Matrix n n ℝ) : ℝ :=
  Matrix.trace (ρ * H)

/-- Macroscopic liquid-drop bulk energy `E_droplet(P, ρ, H) = Tr(P * ρ * P * H)`. -/
def dropletEnergy (P ρ H : Matrix n n ℝ) : ℝ :=
  Matrix.trace (P * ρ * P * H)

/-- Fermi-surface shell and pairing cavity energy `E_shell(Q, ρ, H) = Tr(Q * ρ * Q * H)`. -/
def shellCavityEnergy (Q ρ H : Matrix n n ℝ) : ℝ :=
  Matrix.trace (Q * ρ * Q * H)

/-- Off-diagonal bulk-cavity polarization energy `Tr(P * ρ * Q * H + Q * ρ * P * H)`. -/
def peirceCouplingEnergy (P Q ρ H : Matrix n n ℝ) : ℝ :=
  Matrix.trace (P * ρ * Q * H + Q * ρ * P * H)

/-- **Theorem 1 (Exact Peirce Bulk–Cavity–Polarization Energy Decomposition):**
For any complementary projectors `P + Q = 1`:
`E_tot(ρ, H) = E_droplet(P, ρ, H) + E_shell(Q, ρ, H) + E_couple(P, Q, ρ, H)`. -/
theorem peirce_energy_decomposition
    (P Q ρ H : Matrix n n ℝ)
    (hPQ_add : P + Q = 1) :
    totalEnergy ρ H =
      dropletEnergy P ρ H + shellCavityEnergy Q ρ H + peirceCouplingEnergy P Q ρ H := by
  unfold totalEnergy dropletEnergy shellCavityEnergy peirceCouplingEnergy
  have hρ_split : ρ = P * ρ * P + Q * ρ * Q + (P * ρ * Q + Q * ρ * P) := by
    calc
      ρ = 1 * ρ * 1 := by rw [one_mul, mul_one]
      _ = (P + Q) * ρ * (P + Q) := by rw [hPQ_add]
      _ = (P * ρ + Q * ρ) * (P + Q) := by rw [add_mul]
      _ = P * ρ * P + Q * ρ * Q + (P * ρ * Q + Q * ρ * P) := by
        simp only [mul_add, add_mul, Matrix.mul_assoc]
        abel
  conv_lhs => rw [hρ_split]
  simp only [add_mul, Matrix.trace_add]

/-- **Theorem 2 (Exact Strutinsky Two-Term Decomposition When `[P, ρ] = 0`):**
When the macroscopic droplet projector `P` commutes with the density `ρ` (`P * ρ = ρ * P`)
and `P * Q = 0`, `Q * P = 0`, the off-diagonal polarization vanishes identically, yielding:
`E_tot = E_droplet + E_shell`. -/
theorem strutinsky_exact_decomposition_of_commuting_projector
    (P Q ρ H : Matrix n n ℝ)
    (hPQ_add : P + Q = 1) (hPQ_mul : P * Q = 0) (hQP_mul : Q * P = 0)
    (hcomm : P * ρ = ρ * P) :
    peirceCouplingEnergy P Q ρ H = 0 ∧
    totalEnergy ρ H = dropletEnergy P ρ H + shellCavityEnergy Q ρ H := by
  have hPρQ : P * ρ * Q = 0 := by
    calc
      P * ρ * Q = ρ * (P * Q) := by rw [hcomm, mul_assoc]
      _ = 0 := by rw [hPQ_mul, mul_zero]
  have hQρP : Q * ρ * P = 0 := by
    calc
      Q * ρ * P = Q * (ρ * P) := by rw [mul_assoc]
      _ = Q * (P * ρ) := by rw [hcomm]
      _ = (Q * P) * ρ := by rw [mul_assoc]
      _ = 0 := by rw [hQP_mul, zero_mul]
  have hcoup : peirceCouplingEnergy P Q ρ H = 0 := by
    unfold peirceCouplingEnergy
    simp [hPρQ, hQρP]
  refine ⟨hcoup, ?_⟩
  rw [peirce_energy_decomposition P Q ρ H hPQ_add, hcoup, add_zero]

end StrutinskyPeirceSplit

section StrutinskyEnergyTheorem

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Strutinsky Shell + Pairing Correction `E_shell(ρ, ρ̃, H) = Tr((ρ - ρ̃) * H)`:**
Oscillating quantum shell and pairing energy relative to a smoothed droplet density `ρ̃`. -/
def strutinskyShellCorrection (ρ ρ_smooth H : Matrix n n ℝ) : ℝ :=
  Matrix.trace ((ρ - ρ_smooth) * H)

omit [DecidableEq n] in
/-- **Theorem 3 (Additive Strutinsky Identity `E_tot(ρ, H) = E_tot(ρ̃, H) + E_shell`):**
Splits the total RHB energy into the smoothed liquid-drop energy plus the shell correction. -/
theorem strutinsky_shell_plus_droplet_identity (ρ ρ_smooth H : Matrix n n ℝ) :
    totalEnergy ρ H = totalEnergy ρ_smooth H + strutinskyShellCorrection ρ ρ_smooth H := by
  unfold totalEnergy strutinskyShellCorrection
  rw [sub_mul, Matrix.trace_sub, add_sub_cancel]

/-- **Theorem 4 (Second-Order Strutinsky Stationarity Theorem):**
Expanding `ρ = ρ̃ + δρ` and `H = H̃ + δH` around the self-consistent smoothed droplet
`(ρ̃, H̃)`, first-order self-consistency (`Tr(δρ * H̃) + Tr(ρ̃ * δH) = 0`) eliminates linear
density fluctuations, leaving only the second-order residual `Tr(δρ * δH)`. -/
theorem strutinsky_second_order_stationarity
    (ρ_smooth δρ H_smooth δH : Matrix n n ℝ)
    (hfirst_order : Matrix.trace (δρ * H_smooth) + Matrix.trace (ρ_smooth * δH) = 0) :
    totalEnergy (ρ_smooth + δρ) (H_smooth + δH) =
      totalEnergy ρ_smooth H_smooth + Matrix.trace (δρ * δH) := by
  unfold totalEnergy
  rw [add_mul, mul_add, mul_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add]
  linarith [hfirst_order]

/-- **Theorem 5 (Weyl Volume-Shift Invariance of Incompressible Shell Corrections):**
When the shell-fluctuation density `δρ = ρ - ρ̃` preserves particle number
(`dropletWeylDilation δρ = 0`, i.e., `Tr(δρ) = 0`), central Weyl energy shifts
`H ↦ H + c • 1` leave `strutinskyShellCorrection` strictly invariant. -/
theorem strutinsky_shell_weyl_invariant_of_incompressible [Nonempty n]
    (ρ ρ_smooth H : Matrix n n ℝ)
    (hincomp : dropletWeylDilation (ρ - ρ_smooth) = 0) (c : ℝ) :
    strutinskyShellCorrection ρ ρ_smooth (H + c • (1 : Matrix n n ℝ)) =
      strutinskyShellCorrection ρ ρ_smooth H := by
  have htr0 : Matrix.trace (ρ - ρ_smooth) = 0 :=
    (incompressible_droplet_characterization (ρ - ρ_smooth)).2.2.2.mp hincomp
  unfold strutinskyShellCorrection
  rw [mul_add, Matrix.mul_smul, mul_one, Matrix.trace_add, Matrix.trace_smul,
    htr0, smul_eq_mul, mul_zero, add_zero]

end StrutinskyEnergyTheorem

end

end InfoGeometry.Physics
