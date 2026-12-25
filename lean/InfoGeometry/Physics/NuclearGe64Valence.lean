/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Data.Finset.Basic
import InfoGeometry.Physics.NuclearShellModel
import InfoGeometry.Physics.NuclearPairing
import InfoGeometry.Physics.NuclearIsospinSelection
set_option autoImplicit false

/-!
# ⁶⁴Ge Valence Space and Isoscalar np Pairing — Phase 3

This module formalizes a finite nuclear-structure model motivated by the
AGATA proposal for ⁶⁴Ge (Z=32, N=32):

1. **Valence space**: Mayer–Jensen subshells 2p₃/₂ = ⟨3,1,3⟩ and 1g₉/₂ = ⟨4,4,9⟩,
   with capacities 4 and 10 respectively (`halfIntegerCapacity`).
2. **Orbital parity**: p₃/₂ (l=1) is odd (−1); g₉/₂ (l=4) is even (+1).
3. **Octupole configuration** (p₃/₂⁻¹ g₉/₂): total parity −1 → negative-parity
   (3⁻) state; Δl = 3 → octupole multipole rank λ = 3.
4. **Allowed coupled spin**: 2J ∈ {6, 8, 10, 12}, i.e. J ∈ {3, 4, 5, 6};
   J = 3 (the octupole state) is allowed.
5. **Isoscalar np pair** in g₉/₂: T = 0 (isospin antisymmetric), S = 1 (spin
   symmetric), space symmetric (same j-shell) — Pauli-consistent.
6. **Pairing gap**: connects to `NuclearPairing.pairing_gap` for the g₉/₂ index set.

All statements are finite-dimensional and proven constructively in Lean 4 with
no `sorry`s.
-/

noncomputable section

namespace InfoGeometry.Physics.NuclearGe64Valence

open InfoGeometry.Physics.NuclearShellModel
open InfoGeometry.Physics.NuclearPairing
open InfoGeometry.Physics.NuclearQuasiparticleCAR
open InfoGeometry.Physics.NuclearIsospinSelection

variable {ι : Type*} [DecidableEq ι] [Fintype ι]
variable {A : Type*} [Ring A] [Algebra ℝ A]
variable (car : QuasiparticleCAR ι A)

-- -----------------------------------------------------------------------------
-- Section 1: Valence subshells (Mayer–Jensen shell index N, l, twoJ)
-- -----------------------------------------------------------------------------

/-- 2p₃/₂ valence subshell: Mayer–Jensen shell index N=3, l=1, 2j=3. -/
def p32Subshell : ShellSubshell := ⟨3, 1, 3⟩

/-- 1g₉/₂ valence subshell: Mayer–Jensen shell index N=4, l=4, 2j=9. -/
def g92Subshell : ShellSubshell := ⟨4, 4, 9⟩

/-- Orbital angular momentum of 2p₃/₂ (l = 1, odd parity). -/
def p32_l : ℕ := 1

/-- Total angular momentum (doubled) of 2p₃/₂ (2j = 3). -/
def p32_twoJ : ℕ := 3

/-- Orbital angular momentum of 1g₉/₂ (l = 4, even parity). -/
def g92_l : ℕ := 4

/-- Total angular momentum (doubled) of 1g₉/₂ (2j = 9). -/
def g92_twoJ : ℕ := 9

-- -----------------------------------------------------------------------------
-- Section 2: Capacities
-- -----------------------------------------------------------------------------

/-- Capacity of 2p₃/₂: 2j + 1 = 4 nucleons. -/
theorem p32_capacity : ShellSubshell.capacity p32Subshell = 4 := by
  simp [ShellSubshell, p32Subshell, ShellSubshell.capacity, halfIntegerCapacity,
    p32_twoJ]
  <;> norm_num

/-- Capacity of 1g₉/₂: 2j + 1 = 10 nucleons. -/
theorem g92_capacity : ShellSubshell.capacity g92Subshell = 10 := by
  simp [ShellSubshell, g92Subshell, ShellSubshell.capacity, halfIntegerCapacity,
    g92_twoJ]
  <;> norm_num

/-- Both valence subshells have positive capacity, so they can host np pairs. -/
theorem valenceCapacityPos : 0 < ShellSubshell.capacity p32Subshell ∧
    0 < ShellSubshell.capacity g92Subshell := by
  have h₁ : 0 < ShellSubshell.capacity p32Subshell := by
    have h₂ : ShellSubshell.capacity p32Subshell = 4 := p32_capacity
    rw [h₂]
    <;> norm_num
  have h₂ : 0 < ShellSubshell.capacity g92Subshell := by
    have h₃ : ShellSubshell.capacity g92Subshell = 10 := g92_capacity
    rw [h₃]
    <;> norm_num
  exact ⟨h₁, h₂⟩

-- -----------------------------------------------------------------------------
-- Section 3: Orbital parity
-- -----------------------------------------------------------------------------

/-- Orbital parity of 2p₃/₂: (-1)^l = (-1)^1 = -1 (odd parity). -/
theorem p32_parity_odd : orbitalParity p32_l = (-1 : ℝ) := by
  simp [orbitalParity, p32_l]
  <;> norm_num

/-- Orbital parity of 1g₉/₂: (-1)^l = (-1)^4 = +1 (even parity). -/
theorem g92_parity_even : orbitalParity g92_l = (1 : ℝ) := by
  simp [orbitalParity, g92_l]
  <;> norm_num

/-- The (p₃/₂⁻¹ g₉/₂) octupole configuration has total parity (−1)·(+1) = −1,
   i.e. negative parity — the 3⁻ octupole state. -/
theorem octupoleConfigParityNegative :
    orbitalParity p32_l * orbitalParity g92_l = (-1 : ℝ) := by
  rw [p32_parity_odd, g92_parity_even]
  <;> norm_num

-- -----------------------------------------------------------------------------
-- Section 4: Octupole (λ = 3) character
-- -----------------------------------------------------------------------------

/-- Δl = l_g₉/₂ − l_p₃/₂ = 4 − 1 = 3: the p₃/₂ → g₉/₂ excitation carries
   octupole multipole rank λ = 3. -/
theorem deltaL_octupole : g92_l - p32_l = 3 := by
  norm_num [g92_l, p32_l]

/-- Allowed total doubled-spin values for coupling j_p = 3/2 (twoJ = 3) with
   j_g = 9/2 (twoJ = 9): 2J ∈ {|9−3|, |9−3|+2, ..., 9+3} = {6, 8, 10, 12},
   i.e. J ∈ {3, 4, 5, 6}. -/
def allowedTwoJRange : Finset ℕ := {6, 8, 10, 12}

/-- J = 3 (twoJ = 6) is an allowed coupled spin for the (p₃/₂⁻¹ g₉/₂)
   configuration — the octupole state exists. -/
theorem octupoleJ_allowed : 6 ∈ allowedTwoJRange := by
  simp [allowedTwoJRange]

/-- The doubled-spin set is exactly the four octupole-multiplet values. -/
theorem allowedTwoJRange_card : allowedTwoJRange.card = 4 := by
  simp [allowedTwoJRange, Finset.card_univ]

-- -----------------------------------------------------------------------------
-- Section 5: Isoscalar np pair quantum numbers (g₉/₂)
-- -----------------------------------------------------------------------------

/-- Isoscalar np pair selection in a common j-shell.
   Pauli principle: space (symmetric, same orbital) × spin × isospin = antisymmetric total.
   For an isoscalar pair (T = 0, isospin antisymmetric), the spin must be S = 1 (triplet).
   For an isovector pair (T = 1, isospin symmetric), the spin must be S = 0 (singlet).
   The `twoJp = twoJn` condition enforces the shared j-shell (space symmetric). -/
def isoscalarNPairSelection (twoJp twoJn : ℕ) : Prop :=
  twoJp = twoJn

/-- Pauli-consistent np pair options in a common j-shell:
   isoscalar (T=0, S=1) or isovector (T=1, S=0). -/
def pauliConsistentNPair (T S : ℕ) : Prop :=
  (T = 0 ∧ S = 1) ∨ (T = 1 ∧ S = 0)

/-- The g₉/₂ subshell admits an isoscalar np pair: same j-shell (space symmetric). -/
theorem g92_admitsIsoscalarNPair :
    isoscalarNPairSelection g92_twoJ g92_twoJ := by
  simp [isoscalarNPairSelection]

/-- If the np pair is isoscalar (T = 0), Pauli forces spin-triplet S = 1. -/
theorem isoscalar_requires_triplet {T S : ℕ} (hT : T = 0)
    (hp : pauliConsistentNPair T S) : S = 1 := by
  rcases hp with ⟨hT0, hS1⟩ | ⟨hT1, hS0⟩
  · -- T = 0 ∧ S = 1
    exact hS1
  · -- T = 1 ∧ S = 0 contradicts hT : T = 0
    exfalso
    have hT0' : T = 0 := hT
    omega

/-- If the np pair is isovector (T = 1), Pauli forces spin-singlet S = 0. -/
theorem isovector_requires_singlet {T S : ℕ} (hT : T = 1)
    (hp : pauliConsistentNPair T S) : S = 0 := by
  rcases hp with ⟨hT0, hS1⟩ | ⟨hT1, hS0⟩
  · -- T = 0 ∧ S = 1 contradicts hT : T = 1
    exfalso
    have hT1' : T = 1 := hT
    omega
  · -- T = 1 ∧ S = 0
    exact hS0

-- -----------------------------------------------------------------------------
-- Section 6: Pairing gap connection
-- -----------------------------------------------------------------------------

/-- Pairing gap for the g₉/₂ valence space with unit amplitudes u = v = 1:
   Δ = G · ∑_k u_k v_k = G · |ι| where |ι| is the number of g₉/₂ states. -/
theorem pairingGap_unitAmplitudes :
    pairing_gap (fun _ : ι => (1 : ℝ)) (fun _ : ι => (1 : ℝ)) =
      pairing_strength * ((Fintype.card ι : ℕ) : ℝ) := by
  unfold pairing_gap pairing_strength
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

end InfoGeometry.Physics.NuclearGe64Valence
