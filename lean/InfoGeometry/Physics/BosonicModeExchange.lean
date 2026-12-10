/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Physics.NuclearPhononRPAAlgebra
set_option autoImplicit false

/-!
# Number-conserving mode exchange in the existing RPA CCR algebra

This owner derives mode-transfer and detuning commutators from the repository's
`PhononRPA` relations.  The carrier remains an arbitrary associative ring with
the supplied CCR; no Hilbert-space representation or dynamics is inferred.
-/

namespace InfoGeometry.Physics.BosonicModeExchange

open InfoGeometry.Physics.NuclearPhononRPA

variable {ι : Type*} [DecidableEq ι]
variable {A : Type*} [Ring A]

/-- Ordered transfer from mode `j` into mode `i`. -/
def modeTransfer (rpa : PhononRPA ι A) (i j : ι) : A :=
  rpa.Qdag i * rpa.Q j

/-- The two-mode number operator. -/
def pairNumber (rpa : PhononRPA ι A) (i j : ι) : A :=
  rpa.numberOp i + rpa.numberOp j

private theorem comm_add_left (x y z : A) :
    InfoGeometry.Physics.NuclearPhononRPA.comm (x + y) z =
      InfoGeometry.Physics.NuclearPhononRPA.comm x z +
        InfoGeometry.Physics.NuclearPhononRPA.comm y z := by
  simp only [InfoGeometry.Physics.NuclearPhononRPA.comm]
  noncomm_ring

private theorem comm_add_right (x y z : A) :
    InfoGeometry.Physics.NuclearPhononRPA.comm x (y + z) =
      InfoGeometry.Physics.NuclearPhononRPA.comm x y +
        InfoGeometry.Physics.NuclearPhononRPA.comm x z := by
  simp only [InfoGeometry.Physics.NuclearPhononRPA.comm]
  noncomm_ring

private theorem comm_smul_left [Algebra ℝ A] (c : ℝ) (x y : A) :
    InfoGeometry.Physics.NuclearPhononRPA.comm (c • x) y =
      c • InfoGeometry.Physics.NuclearPhononRPA.comm x y := by
  simp only [InfoGeometry.Physics.NuclearPhononRPA.comm, smul_mul_assoc,
    mul_smul_comm, smul_sub]

private theorem comm_smul_right [Algebra ℝ A] (c : ℝ) (x y : A) :
    InfoGeometry.Physics.NuclearPhononRPA.comm x (c • y) =
      c • InfoGeometry.Physics.NuclearPhononRPA.comm x y := by
  simp only [InfoGeometry.Physics.NuclearPhononRPA.comm, mul_smul_comm,
    smul_mul_assoc, smul_sub]

private theorem numberOp_comm_transfer_left
    (rpa : PhononRPA ι A) (i j : ι) (hij : i ≠ j) :
    InfoGeometry.Physics.NuclearPhononRPA.comm (rpa.numberOp i) (modeTransfer rpa i j) = modeTransfer rpa i j := by
  have h₁ : rpa.numberOp i * rpa.Qdag i - rpa.Qdag i * rpa.numberOp i =
      rpa.Qdag i := by
    simpa [InfoGeometry.Physics.NuclearPhononRPA.comm] using rpa.comm_numberOp_Qdag_same i
  have h₂ : rpa.numberOp i * rpa.Q j - rpa.Q j * rpa.numberOp i = 0 := by
    simpa [InfoGeometry.Physics.NuclearPhononRPA.comm] using rpa.comm_numberOp_Q_distinct i j hij
  unfold modeTransfer InfoGeometry.Physics.NuclearPhononRPA.comm
  calc
    rpa.numberOp i * (rpa.Qdag i * rpa.Q j) -
        (rpa.Qdag i * rpa.Q j) * rpa.numberOp i =
      (rpa.numberOp i * rpa.Qdag i - rpa.Qdag i * rpa.numberOp i) * rpa.Q j +
        rpa.Qdag i * (rpa.numberOp i * rpa.Q j - rpa.Q j * rpa.numberOp i) := by
          noncomm_ring
    _ = rpa.Qdag i * rpa.Q j := by rw [h₁, h₂]; simp

private theorem numberOp_comm_transfer_right
    (rpa : PhononRPA ι A) (i j : ι) (hij : i ≠ j) :
    InfoGeometry.Physics.NuclearPhononRPA.comm (rpa.numberOp j) (modeTransfer rpa i j) = -modeTransfer rpa i j := by
  have h₁ : rpa.numberOp j * rpa.Qdag i - rpa.Qdag i * rpa.numberOp j = 0 := by
    simpa [InfoGeometry.Physics.NuclearPhononRPA.comm] using rpa.comm_numberOp_Qdag_distinct j i hij.symm
  have h₂ : rpa.numberOp j * rpa.Q j - rpa.Q j * rpa.numberOp j =
      -rpa.Q j := by
    simpa [InfoGeometry.Physics.NuclearPhononRPA.comm] using rpa.comm_numberOp_Q_same j
  unfold modeTransfer InfoGeometry.Physics.NuclearPhononRPA.comm
  calc
    rpa.numberOp j * (rpa.Qdag i * rpa.Q j) -
        (rpa.Qdag i * rpa.Q j) * rpa.numberOp j =
      (rpa.numberOp j * rpa.Qdag i - rpa.Qdag i * rpa.numberOp j) * rpa.Q j +
        rpa.Qdag i * (rpa.numberOp j * rpa.Q j - rpa.Q j * rpa.numberOp j) := by
          noncomm_ring
    _ = -(rpa.Qdag i * rpa.Q j) := by rw [h₁, h₂]; simp

/-- The destination number operator contributes weight `+1` to `Qdag i * Q j`. -/
theorem destination_mode_transfer_weight
    (rpa : PhononRPA ι A) (i j : ι) (hij : i ≠ j) :
    InfoGeometry.Physics.NuclearPhononRPA.comm (rpa.numberOp i) (modeTransfer rpa i j) = modeTransfer rpa i j :=
  numberOp_comm_transfer_left rpa i j hij

/-- The source number operator contributes weight `-1` to `Qdag i * Q j`. -/
theorem source_mode_transfer_weight
    (rpa : PhononRPA ι A) (i j : ι) (hij : i ≠ j) :
    InfoGeometry.Physics.NuclearPhononRPA.comm (rpa.numberOp j) (modeTransfer rpa i j) = -modeTransfer rpa i j :=
  numberOp_comm_transfer_right rpa i j hij

/-- Total occupation is conserved by the exchange of two distinct modes. -/
theorem pairNumber_comm_symmetricExchange
    (rpa : PhononRPA ι A) (i j : ι) (hij : i ≠ j) :
    InfoGeometry.Physics.NuclearPhononRPA.comm (pairNumber rpa i j)
      (modeTransfer rpa i j + modeTransfer rpa j i) = 0 := by
  have hji : j ≠ i := Ne.symm hij
  have h₁ := destination_mode_transfer_weight rpa i j hij
  have h₂ := source_mode_transfer_weight rpa i j hij
  have h₃ := destination_mode_transfer_weight rpa j i hji
  have h₄ := source_mode_transfer_weight rpa j i hji
  unfold pairNumber
  unfold modeTransfer at h₁ h₂ h₃ h₄ ⊢
  rw [comm_add_left, comm_add_right, comm_add_right, h₁, h₄, h₃, h₂]
  abel

variable [Algebra ℝ A]

/-- Free two-mode Hamiltonian with real mode frequencies. -/
def freePairHamiltonian (rpa : PhononRPA ι A) (i j : ι) (ωᵢ ωⱼ : ℝ) : A :=
  ωᵢ • rpa.numberOp i + ωⱼ • rpa.numberOp j

/-- Exchange Hamiltonian with real coupling strength. -/
def exchangeHamiltonian (rpa : PhononRPA ι A) (i j : ι) (g : ℝ) : A :=
  g • (modeTransfer rpa i j + modeTransfer rpa j i)

/-- The free Hamiltonian's commutator with one ordered transfer is its detuning
times that transfer. -/
theorem freePair_comm_transfer
    (rpa : PhononRPA ι A) (i j : ι) (hij : i ≠ j) (ωᵢ ωⱼ : ℝ) :
    InfoGeometry.Physics.NuclearPhononRPA.comm (freePairHamiltonian rpa i j ωᵢ ωⱼ) (modeTransfer rpa i j) =
      (ωᵢ - ωⱼ) • modeTransfer rpa i j := by
  have h₁ := destination_mode_transfer_weight rpa i j hij
  have h₂ := source_mode_transfer_weight rpa i j hij
  unfold freePairHamiltonian
  rw [comm_add_left, comm_smul_left, comm_smul_left, h₁, h₂, smul_neg]
  module

/-- Exact detuning law for a symmetric two-mode exchange generator. -/
theorem freePair_comm_exchangeHamiltonian
    (rpa : PhononRPA ι A) (i j : ι) (hij : i ≠ j) (ωᵢ ωⱼ g : ℝ) :
    InfoGeometry.Physics.NuclearPhononRPA.comm (freePairHamiltonian rpa i j ωᵢ ωⱼ)
      (exchangeHamiltonian rpa i j g) =
      (g * (ωᵢ - ωⱼ)) • (modeTransfer rpa i j - modeTransfer rpa j i) := by
  have h₁ := freePair_comm_transfer rpa i j hij ωᵢ ωⱼ
  have h₂ := freePair_comm_transfer rpa j i hij.symm ωⱼ ωᵢ
  have h₂' : InfoGeometry.Physics.NuclearPhononRPA.comm
      (freePairHamiltonian rpa i j ωᵢ ωⱼ) (modeTransfer rpa j i) =
      (ωⱼ - ωᵢ) • modeTransfer rpa j i := by
    simpa [freePairHamiltonian, add_comm] using h₂
  unfold exchangeHamiltonian
  rw [comm_smul_right, comm_add_right, h₁, h₂']
  module

/-- At resonance, the free Hamiltonian commutes with the symmetric exchange. -/
theorem resonant_exchange_commutes
    (rpa : PhononRPA ι A) (i j : ι) (hij : i ≠ j) (ω g : ℝ) :
    InfoGeometry.Physics.NuclearPhononRPA.comm (freePairHamiltonian rpa i j ω ω)
      (exchangeHamiltonian rpa i j g) = 0 := by
  rw [freePair_comm_exchangeHamiltonian rpa i j hij ω ω g]
  simp

/-- The total two-mode number commutes with every real multiple of the symmetric
exchange generator. -/
theorem pairNumber_comm_exchangeHamiltonian
    (rpa : PhononRPA ι A) (i j : ι) (hij : i ≠ j) (g : ℝ) :
    InfoGeometry.Physics.NuclearPhononRPA.comm (pairNumber rpa i j) (exchangeHamiltonian rpa i j g) = 0 := by
  have h := pairNumber_comm_symmetricExchange rpa i j hij
  unfold exchangeHamiltonian
  rw [comm_smul_right, h]
  simp

end InfoGeometry.Physics.BosonicModeExchange
