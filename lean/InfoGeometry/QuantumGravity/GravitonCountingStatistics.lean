/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic
import InfoGeometry.Physics.NuclearPhononRPAAlgebra
import InfoGeometry.Probability.CountingStatistics

set_option autoImplicit false

/-!
# Graviton Counting Statistics, Beam-Splitter Transduction, and $g^{(2)}(0)$ Classification

This module formalizes the quantum-acoustics counting statistics layer for
single-graviton detection:

1. **Operator-Level Beam-Splitter Transduction (`PhononRPA (Fin 2) A`)**:
   A weak graviton-to-phonon coupling of transmissivity `η ∈ (0, 1]` mixes the
   incoming graviton mode (`Q 0`, `Qdag 0`) with an ancilla vacuum phonon mode
   (`Q 1`, `Qdag 1`):
   $$b = \sqrt{\eta}\, a + \sqrt{1-\eta}\, c, \qquad
     b^\dagger = \sqrt{\eta}\, a^\dagger + \sqrt{1-\eta}\, c^\dagger.$$
   We prove the canonical commutation relations (`[b, b†] = 1`, `[b, b] = 0`,
   `[b†, b†] = 0`), the scaling laws `E(b† b) = η E(a† a)` and
   `E(b†² b²) = η² E(a†² a²)`, and invariance of the normalized second-order
   coherence `g^{(2)}(0)` for arbitrary `η ∈ (0, 1]` (including tiny `η` taking
   `10^30`–`10^38` gravitons down to `O(1)` phonons), bridged to
   `CountingStatistics.normalizedSecondFactorialMoment_attenuate` and
   `CountingStatistics.fockLoss_g2_invariant`.

2. **Operator- and Moment-Derived $g^{(2)}(0)$ State Classification (`opG2`)**:
   Using `opG2 E Q Qdag := E (Qdag * Qdag * (Q * Q)) / (E (Qdag * Q)) ^ 2`,
   we derive directly from the CCR and state conditions:
   - Coherent state: `g^{(2)}(0) = 1`.
   - Bogoliubov-squeezed vacuum (`c^2 - s^2 = 1`): `g^{(2)}(0) = 3 + 1 / s^2 > 3`.
   - KMS thermal state (`E (a† * X) = r * E (X * a†)`, `0 < r < 1`):
     `⟨n⟩ = r / (1 - r)`, `⟨a†² a²⟩ = 2 ⟨n⟩²`, hence `g^{(2)}(0) = 2 > 1`.
   - Fock (`1 - 1/n < 1`, `g^{(2)}(0) = 0` at `n = 1`) and classical (`≥ 1`)
     bounds via `CountingStatistics`.
   Each operator-derived classification is preserved under beam-splitter transduction.

3. **Semiclassical Caveat**:
   At weak graviton flux, classical continuous intensity absorption delivers
   sub-quantum energy `E_abs < ℏω`, so discrete detector clicks `ΔE = ℏω`
   rule out classical wave absorption and force event-by-event energy-conservation
   violation in any semiclassical click model.
-/

namespace InfoGeometry.QuantumGravity.GravitonCountingStatistics

noncomputable section

open InfoGeometry.Physics.NuclearPhononRPA
open InfoGeometry.Probability.CountingStatistics

section BeamSplitterTransduction

variable {A : Type*} [Ring A] [Algebra ℝ A]

/-- Transduced phonon annihilation operator `b = √η a + √(1 - η) c` on
`PhononRPA (Fin 2) A`, mixing signal mode `0` with ancilla vacuum mode `1`. -/
def transducedPhononQ (rpa : PhononRPA (Fin 2) A) (η : ℝ) : A :=
  Real.sqrt η • rpa.Q 0 + Real.sqrt (1 - η) • rpa.Q 1

/-- Transduced phonon creation operator `b† = √η a† + √(1 - η) c†` on
`PhononRPA (Fin 2) A`. -/
def transducedPhononQdag (rpa : PhononRPA (Fin 2) A) (η : ℝ) : A :=
  Real.sqrt η • rpa.Qdag 0 + Real.sqrt (1 - η) • rpa.Qdag 1

omit [Algebra ℝ A] in
private lemma comm_add_left (X Y Z : A) :
    InfoGeometry.Physics.NuclearPhononRPA.comm (X + Y) Z =
      InfoGeometry.Physics.NuclearPhononRPA.comm X Z +
        InfoGeometry.Physics.NuclearPhononRPA.comm Y Z := by
  dsimp [InfoGeometry.Physics.NuclearPhononRPA.comm]; noncomm_ring

omit [Algebra ℝ A] in
private lemma comm_add_right (X Y Z : A) :
    InfoGeometry.Physics.NuclearPhononRPA.comm X (Y + Z) =
      InfoGeometry.Physics.NuclearPhononRPA.comm X Y +
        InfoGeometry.Physics.NuclearPhononRPA.comm X Z := by
  dsimp [InfoGeometry.Physics.NuclearPhononRPA.comm]; noncomm_ring

private lemma comm_smul_left (r : ℝ) (X Y : A) :
    InfoGeometry.Physics.NuclearPhononRPA.comm (r • X) Y =
      r • InfoGeometry.Physics.NuclearPhononRPA.comm X Y := by
  dsimp [InfoGeometry.Physics.NuclearPhononRPA.comm]
  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_sub]

private lemma comm_smul_right (r : ℝ) (X Y : A) :
    InfoGeometry.Physics.NuclearPhononRPA.comm X (r • Y) =
      r • InfoGeometry.Physics.NuclearPhononRPA.comm X Y := by
  dsimp [InfoGeometry.Physics.NuclearPhononRPA.comm]
  rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_sub]

omit [Algebra ℝ A] in
private lemma rpa_Q_mul_Q (rpa : PhononRPA (Fin 2) A) (i j : Fin 2) :
    rpa.Q i * rpa.Q j = rpa.Q j * rpa.Q i := by
  have h := rpa.comm_Q_Q i j
  dsimp [InfoGeometry.Physics.NuclearPhononRPA.comm] at h
  exact sub_eq_zero.mp h

omit [Algebra ℝ A] in
private lemma rpa_Qdag_mul_Qdag (rpa : PhononRPA (Fin 2) A) (i j : Fin 2) :
    rpa.Qdag i * rpa.Qdag j = rpa.Qdag j * rpa.Qdag i := by
  have h := rpa.comm_Qdag_Qdag i j
  dsimp [InfoGeometry.Physics.NuclearPhononRPA.comm] at h
  exact sub_eq_zero.mp h

omit [Algebra ℝ A] in
private lemma rpa_Q_mul_Qdag_same (rpa : PhononRPA (Fin 2) A) (i : Fin 2) :
    rpa.Q i * rpa.Qdag i = 1 + rpa.Qdag i * rpa.Q i := by
  have h := rpa.comm_Q_Qdag i i
  simp only [↓reduceIte, InfoGeometry.Physics.NuclearPhononRPA.comm] at h
  exact sub_eq_iff_eq_add.mp h

/-- **Beam-splitter CCR preservation**: for `0 ≤ η ≤ 1`, the transduced
operators `(b, b†)` satisfy the canonical bosonic commutation relations
`[b, b†] = 1`, `[b, b] = 0`, and `[b†, b†] = 0`. -/
theorem transducedPhonon_CCR (rpa : PhononRPA (Fin 2) A) {η : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    InfoGeometry.Physics.NuclearPhononRPA.comm
        (transducedPhononQ rpa η) (transducedPhononQdag rpa η) = 1 ∧
      InfoGeometry.Physics.NuclearPhononRPA.comm
        (transducedPhononQ rpa η) (transducedPhononQ rpa η) = 0 ∧
      InfoGeometry.Physics.NuclearPhononRPA.comm
        (transducedPhononQdag rpa η) (transducedPhononQdag rpa η) = 0 := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hsqrt0 : Real.sqrt η * Real.sqrt η = η := Real.mul_self_sqrt hη0
  have hsqrt1 : Real.sqrt (1 - η) * Real.sqrt (1 - η) = 1 - η :=
    Real.mul_self_sqrt (sub_nonneg.mpr hη1)
  refine ⟨?_, ?_, ?_⟩
  · unfold transducedPhononQ transducedPhononQdag
    rw [comm_add_left, comm_add_right, comm_add_right]
    rw [comm_smul_left, comm_smul_right, comm_smul_left, comm_smul_right,
      comm_smul_left, comm_smul_right, comm_smul_left, comm_smul_right]
    rw [rpa.comm_Q_Qdag 0 0, rpa.comm_Q_Qdag 0 1, rpa.comm_Q_Qdag 1 0, rpa.comm_Q_Qdag 1 1]
    simp only [↓reduceIte, h01, h10, smul_zero, add_zero, zero_add]
    rw [smul_smul, smul_smul, hsqrt0, hsqrt1, ← add_smul]
    simp
  · unfold transducedPhononQ
    rw [comm_add_left, comm_add_right, comm_add_right]
    rw [comm_smul_left, comm_smul_right, comm_smul_left, comm_smul_right,
      comm_smul_left, comm_smul_right, comm_smul_left, comm_smul_right]
    rw [rpa.comm_Q_Q 0 0, rpa.comm_Q_Q 0 1, rpa.comm_Q_Q 1 0, rpa.comm_Q_Q 1 1]
    simp
  · unfold transducedPhononQdag
    rw [comm_add_left, comm_add_right, comm_add_right]
    rw [comm_smul_left, comm_smul_right, comm_smul_left, comm_smul_right,
      comm_smul_left, comm_smul_right, comm_smul_left, comm_smul_right]
    rw [rpa.comm_Qdag_Qdag 0 0, rpa.comm_Qdag_Qdag 0 1,
      rpa.comm_Qdag_Qdag 1 0, rpa.comm_Qdag_Qdag 1 1]
    simp

/-- Normalized operator second-order coherence `g^{(2)}(0)` of a mode `(Q, Qdag)`
with respect to a state functional `E : A →ₗ[ℝ] ℝ`. -/
def opG2 (E : A →ₗ[ℝ] ℝ) (Q Qdag : A) : ℝ :=
  E (Qdag * Qdag * (Q * Q)) / (E (Qdag * Q)) ^ 2

/-- **First-moment scaling under beam-splitter transduction**: when the ancilla
mode `1` is in vacuum (`E (Qdag 1 * X) = 0` and `E (X * Q 1) = 0`), the
mean phonon count equals `η` times the mean graviton count. -/
theorem transduced_first_moment (rpa : PhononRPA (Fin 2) A) (E : A →ₗ[ℝ] ℝ)
    {η : ℝ} (hη0 : 0 ≤ η)
    (hvac1_dag : ∀ X : A, E (rpa.Qdag 1 * X) = 0)
    (hvac1 : ∀ X : A, E (X * rpa.Q 1) = 0) :
    E (transducedPhononQdag rpa η * transducedPhononQ rpa η) =
      η * E (rpa.Qdag 0 * rpa.Q 0) := by
  let s0 : ℝ := Real.sqrt η
  let s1 : ℝ := Real.sqrt (1 - η)
  have hexpand :
      transducedPhononQdag rpa η * transducedPhononQ rpa η =
        (s0 * s0) • (rpa.Qdag 0 * rpa.Q 0) +
          (s0 * s1) • (rpa.Qdag 0 * rpa.Q 1) +
          (s1 * s0) • (rpa.Qdag 1 * rpa.Q 0) +
          (s1 * s1) • (rpa.Qdag 1 * rpa.Q 1) := by
    dsimp [transducedPhononQdag, transducedPhononQ, s0, s1]
    rw [add_mul, mul_add, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
    simp only [smul_smul]
    abel
  rw [hexpand]
  simp only [map_add, map_smul, smul_eq_mul]
  rw [hvac1 (rpa.Qdag 0), hvac1_dag (rpa.Q 0), hvac1_dag (rpa.Q 1)]
  simp only [mul_zero, add_zero]
  rw [Real.mul_self_sqrt hη0]

/-- **Second factorial moment scaling under beam-splitter transduction**:
`E (b† b† b b) = η² E (a† a† a a)` for any ancilla-vacuum state functional `E`. -/
theorem transduced_second_factorial_moment (rpa : PhononRPA (Fin 2) A) (E : A →ₗ[ℝ] ℝ)
    {η : ℝ} (hη0 : 0 ≤ η)
    (hvac1_dag : ∀ X : A, E (rpa.Qdag 1 * X) = 0)
    (hvac1 : ∀ X : A, E (X * rpa.Q 1) = 0) :
    E (transducedPhononQdag rpa η * transducedPhononQdag rpa η *
        (transducedPhononQ rpa η * transducedPhononQ rpa η)) =
      η ^ 2 * E (rpa.Qdag 0 * rpa.Qdag 0 * (rpa.Q 0 * rpa.Q 0)) := by
  let s0 : ℝ := Real.sqrt η
  let s1 : ℝ := Real.sqrt (1 - η)
  let b := transducedPhononQ rpa η
  let bdag := transducedPhononQdag rpa η
  let restL : A := (2 * s0 * s1) • rpa.Qdag 0 + (s1 * s1) • rpa.Qdag 1
  let restR : A := (2 * s0 * s1) • rpa.Q 0 + (s1 * s1) • rpa.Q 1
  have hL : bdag * bdag =
      (s0 * s0) • (rpa.Qdag 0 * rpa.Qdag 0) + rpa.Qdag 1 * restL := by
    have h01dag : rpa.Qdag 0 * rpa.Qdag 1 = rpa.Qdag 1 * rpa.Qdag 0 := rpa_Qdag_mul_Qdag rpa 0 1
    dsimp [bdag, transducedPhononQdag, restL, s0, s1]
    rw [add_mul, mul_add, mul_add, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      Algebra.mul_smul_comm, Algebra.mul_smul_comm, h01dag]
    simp only [smul_smul]
    rw [← add_assoc, add_assoc ((s0 * s0) • (rpa.Qdag 0 * rpa.Qdag 0)),
      ← add_smul, ← add_assoc]
    congr 1
    congr 1
    rw [show s0 * s1 + s1 * s0 = 2 * s0 * s1 by ring]
  have hR : b * b =
      (s0 * s0) • (rpa.Q 0 * rpa.Q 0) + restR * rpa.Q 1 := by
    have h10 : rpa.Q 1 * rpa.Q 0 = rpa.Q 0 * rpa.Q 1 := rpa_Q_mul_Q rpa 1 0
    dsimp [b, transducedPhononQ, restR, s0, s1]
    rw [add_mul, mul_add, mul_add, add_mul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, h10]
    simp only [smul_smul]
    rw [← add_assoc, add_assoc ((s0 * s0) • (rpa.Q 0 * rpa.Q 0)),
      ← add_smul, ← add_assoc]
    congr 1
    congr 1
    rw [show s0 * s1 + s1 * s0 = 2 * s0 * s1 by ring]
  have hprod : bdag * bdag * (b * b) =
      ((s0 * s0) * (s0 * s0)) • (rpa.Qdag 0 * rpa.Qdag 0 * (rpa.Q 0 * rpa.Q 0)) +
        ((s0 * s0) • (rpa.Qdag 0 * rpa.Qdag 0) * restR) * rpa.Q 1 +
        rpa.Qdag 1 * (restL * ((s0 * s0) • (rpa.Q 0 * rpa.Q 0)) + restL * (restR * rpa.Q 1)) := by
    rw [hL, hR, add_mul, mul_add, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      smul_smul]
    simp only [mul_assoc, add_assoc]
    rw [← mul_add]
  change E (bdag * bdag * (b * b)) = η ^ 2 * E (rpa.Qdag 0 * rpa.Qdag 0 * (rpa.Q 0 * rpa.Q 0))
  rw [hprod]
  simp only [map_add, map_smul, smul_eq_mul]
  rw [hvac1 ((s0 * s0) • (rpa.Qdag 0 * rpa.Qdag 0) * restR), hvac1_dag, add_zero, add_zero]
  have hs0 : s0 * s0 = η := Real.mul_self_sqrt hη0
  rw [hs0, ← pow_two η]

/-- **$g^{(2)}(0)$ invariance under beam-splitter transduction**: for every
nonzero transmissivity `η > 0` (including tiny `η` reducing `10^30`–`10^38`
incoming gravitons to `O(1)` phonons), the normalized second-order coherence
of the transduced phonon mode equals that of the incoming graviton mode. -/
theorem transduced_g2_invariance (rpa : PhononRPA (Fin 2) A) (E : A →ₗ[ℝ] ℝ)
    {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≠ 0)
    (hmean : E (rpa.Qdag 0 * rpa.Q 0) ≠ 0)
    (hvac1_dag : ∀ X : A, E (rpa.Qdag 1 * X) = 0)
    (hvac1 : ∀ X : A, E (X * rpa.Q 1) = 0) :
    opG2 E (transducedPhononQ rpa η) (transducedPhononQdag rpa η) =
      opG2 E (rpa.Q 0) (rpa.Qdag 0) := by
  unfold opG2
  rw [transduced_second_factorial_moment rpa E hη0 hvac1_dag hvac1,
    transduced_first_moment rpa E hη0 hvac1_dag hvac1]
  field_simp [hη, hmean]

/-- **Macroscopic graviton-to-`O(1)`-phonon bridge**: given an incoming flux of
`N_grav > 0` gravitons and target `N_phon` phonons (`0 < N_phon ≤ N_grav`),
transduction at `η = N_phon / N_grav` yields `N_phon` mean phonons while
preserving `g^{(2)}(0)` identically. -/
theorem transduced_macroscopic_flux_preserves_g2 (rpa : PhononRPA (Fin 2) A) (E : A →ₗ[ℝ] ℝ)
    {N_grav N_phon : ℝ} (hNg : 0 < N_grav) (hNp : 0 < N_phon) (hle : N_phon ≤ N_grav)
    (hmean : E (rpa.Qdag 0 * rpa.Q 0) = N_grav)
    (hvac1_dag : ∀ X : A, E (rpa.Qdag 1 * X) = 0)
    (hvac1 : ∀ X : A, E (X * rpa.Q 1) = 0) :
    let η := N_phon / N_grav
    η ≤ 1 ∧
      E (transducedPhononQdag rpa η * transducedPhononQ rpa η) = N_phon ∧
      opG2 E (transducedPhononQ rpa η) (transducedPhononQdag rpa η) =
        opG2 E (rpa.Q 0) (rpa.Qdag 0) := by
  intro η
  have hη_pos : 0 < η := div_pos hNp hNg
  have hη0 : 0 ≤ η := le_of_lt hη_pos
  have hη1 : η ≤ 1 := (div_le_one hNg).mpr hle
  have hη_ne : η ≠ 0 := ne_of_gt hη_pos
  have hmean_ne : E (rpa.Qdag 0 * rpa.Q 0) ≠ 0 := by rw [hmean]; exact ne_of_gt hNg
  refine ⟨hη1, ?_, transduced_g2_invariance rpa E hη0 hη_ne hmean_ne hvac1_dag hvac1⟩
  rw [transduced_first_moment rpa E hη0 hvac1_dag hvac1, hmean]
  dsimp [η]
  field_simp [ne_of_gt hNg]

/-- **Bridge to `CountingStatistics.normalizedSecondFactorialMoment_attenuate`**:
if a generating polynomial `G` matches the incoming mode's first and second
factorial moments, then `opG2` of the transduced phonon mode equals the
normalized second factorial moment of `attenuate G η`. -/
theorem transduced_matches_attenuate_g2 (rpa : PhononRPA (Fin 2) A) (E : A →ₗ[ℝ] ℝ)
    (G : Polynomial ℝ) {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≠ 0)
    (h1 : firstFactorialMoment G = E (rpa.Qdag 0 * rpa.Q 0))
    (h2 : secondFactorialMoment G = E (rpa.Qdag 0 * rpa.Qdag 0 * (rpa.Q 0 * rpa.Q 0)))
    (hmean : E (rpa.Qdag 0 * rpa.Q 0) ≠ 0)
    (hvac1_dag : ∀ X : A, E (rpa.Qdag 1 * X) = 0)
    (hvac1 : ∀ X : A, E (X * rpa.Q 1) = 0) :
    opG2 E (transducedPhononQ rpa η) (transducedPhononQdag rpa η) =
      secondFactorialMoment (attenuate G η) /
        (firstFactorialMoment (attenuate G η)) ^ 2 := by
  have hGmean : firstFactorialMoment G ≠ 0 := by rw [h1]; exact hmean
  rw [transduced_g2_invariance rpa E hη0 hη hmean hvac1_dag hvac1,
    normalizedSecondFactorialMoment_attenuate G η hη hGmean]
  unfold opG2
  rw [h1, h2]

/-- **Bridge to `CountingStatistics.fockLoss_g2_invariant` and `fock_g2_lt_one`**:
for an `n`-quantum Fock input (`1 ≤ n`), beam-splitter transduction matches
`fockLossGeneratingPolynomial n η`, giving sub-Poissonian `g^{(2)}(0) = 1 - 1/n < 1`
(and `g^{(2)}(0) = 0` at `n = 1`). -/
theorem transduced_fock_matches_fockLoss (rpa : PhononRPA (Fin 2) A) (E : A →ₗ[ℝ] ℝ)
    {n : ℕ} (hn : 1 ≤ n) {η : ℝ} (hη : 0 < η)
    (h1 : E (rpa.Qdag 0 * rpa.Q 0) = (n : ℝ))
    (h2 : E (rpa.Qdag 0 * rpa.Qdag 0 * (rpa.Q 0 * rpa.Q 0)) = (n : ℝ) * ((n : ℝ) - 1))
    (hvac1_dag : ∀ X : A, E (rpa.Qdag 1 * X) = 0)
    (hvac1 : ∀ X : A, E (X * rpa.Q 1) = 0) :
    opG2 E (transducedPhononQ rpa η) (transducedPhononQdag rpa η) =
      ((fockLossGeneratingPolynomial n η).derivative.derivative.eval 1) /
        ((fockLossGeneratingPolynomial n η).derivative.eval 1) ^ 2 ∧
      opG2 E (transducedPhononQ rpa η) (transducedPhononQdag rpa η) = 1 - 1 / (n : ℝ) ∧
      opG2 E (transducedPhononQ rpa η) (transducedPhononQdag rpa η) < 1 := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hmean : E (rpa.Qdag 0 * rpa.Q 0) ≠ 0 := by rw [h1]; exact ne_of_gt hnpos
  have hinv := transduced_g2_invariance rpa E (le_of_lt hη) (ne_of_gt hη) hmean hvac1_dag hvac1
  have hfock := fockLoss_g2_invariant hn hη
  have hlt := fock_g2_lt_one hn
  have hop : opG2 E (rpa.Q 0) (rpa.Qdag 0) = ((n : ℝ) * ((n : ℝ) - 1)) / (n : ℝ) ^ 2 := by
    unfold opG2
    rw [h1, h2]
  refine ⟨?_, ?_, ?_⟩
  · rw [hinv, hop, hfock]
  · rw [hinv, hop, hlt.1]
  · rw [hinv, hop]
    exact hlt.2

/-- Single-quanta Fock state (`n = 1`) has exact antibunching `g^{(2)}(0) = 0`
both before and after transduction. -/
theorem transduced_single_graviton_g2_eq_zero (rpa : PhononRPA (Fin 2) A) (E : A →ₗ[ℝ] ℝ)
    {η : ℝ} (hη : 0 < η)
    (h1 : E (rpa.Qdag 0 * rpa.Q 0) = 1)
    (h2 : E (rpa.Qdag 0 * rpa.Qdag 0 * (rpa.Q 0 * rpa.Q 0)) = 0)
    (hvac1_dag : ∀ X : A, E (rpa.Qdag 1 * X) = 0)
    (hvac1 : ∀ X : A, E (X * rpa.Q 1) = 0) :
    opG2 E (transducedPhononQ rpa η) (transducedPhononQdag rpa η) = 0 := by
  have h := transduced_fock_matches_fockLoss rpa E (n := 1) (le_refl 1) hη
    (by simpa using h1) (by simpa using h2) hvac1_dag hvac1
  rw [h.2.1]
  norm_num

end BeamSplitterTransduction

section StateClassification

variable {A : Type*} [Ring A] [Algebra ℝ A]

/-! ### 1. Coherent State Classification (`g^{(2)}(0) = 1`) -/

/-- **Coherent state first moment**: from `E 1 = 1` and eigenstate identities
`E (X * a) = α * E X` and `E (a† * X) = α * E X`, derive `E (a† * a) = α²`. -/
theorem coherent_first_moment (rpa : PhononRPA (Fin 2) A) (E : A →ₗ[ℝ] ℝ) (α : ℝ)
    (h1 : E 1 = 1)
    (hcohR : ∀ X : A, E (X * rpa.Q 0) = α * E X)
    (hcohL : ∀ X : A, E (rpa.Qdag 0 * X) = α * E X) :
    E (rpa.Qdag 0 * rpa.Q 0) = α ^ 2 := by
  have hdag : E (rpa.Qdag 0) = α := by
    calc E (rpa.Qdag 0) = E (rpa.Qdag 0 * 1) := by rw [mul_one]
      _ = α * E 1 := hcohL 1
      _ = α := by rw [h1, mul_one]
  rw [hcohR (rpa.Qdag 0), hdag]
  ring

/-- **Coherent state second factorial moment**: `E (a† a† a a) = α⁴`. -/
theorem coherent_second_factorial_moment (rpa : PhononRPA (Fin 2) A) (E : A →ₗ[ℝ] ℝ) (α : ℝ)
    (h1 : E 1 = 1)
    (hcohR : ∀ X : A, E (X * rpa.Q 0) = α * E X)
    (hcohL : ∀ X : A, E (rpa.Qdag 0 * X) = α * E X) :
    E (rpa.Qdag 0 * rpa.Qdag 0 * (rpa.Q 0 * rpa.Q 0)) = α ^ 4 := by
  have hdag : E (rpa.Qdag 0) = α := by
    calc E (rpa.Qdag 0) = E (rpa.Qdag 0 * 1) := by rw [mul_one]
      _ = α * E 1 := hcohL 1
      _ = α := by rw [h1, mul_one]
  rw [← mul_assoc, hcohR, hcohR, hcohL, hdag]
  ring

/-- **Coherent state $g^{(2)}(0) = 1$**: derived from the coherent eigenstate
conditions and preserved under beam-splitter transduction. -/
theorem coherent_g2_eq_one (rpa : PhononRPA (Fin 2) A) (E : A →ₗ[ℝ] ℝ) {α : ℝ}
    (hα : α ≠ 0) (h1 : E 1 = 1)
    (hcohR : ∀ X : A, E (X * rpa.Q 0) = α * E X)
    (hcohL : ∀ X : A, E (rpa.Qdag 0 * X) = α * E X) :
    opG2 E (rpa.Q 0) (rpa.Qdag 0) = 1 := by
  unfold opG2
  rw [coherent_second_factorial_moment rpa E α h1 hcohR hcohL,
    coherent_first_moment rpa E α h1 hcohR hcohL]
  field_simp [hα]

/-- **Transduced coherent state $g^{(2)}(0) = 1$**. -/
theorem transduced_coherent_g2_eq_one (rpa : PhononRPA (Fin 2) A) (E : A →ₗ[ℝ] ℝ)
    {α η : ℝ} (hα : α ≠ 0) (hη : 0 < η) (h1 : E 1 = 1)
    (hcohR : ∀ X : A, E (X * rpa.Q 0) = α * E X)
    (hcohL : ∀ X : A, E (rpa.Qdag 0 * X) = α * E X)
    (hvac1_dag : ∀ X : A, E (rpa.Qdag 1 * X) = 0)
    (hvac1 : ∀ X : A, E (X * rpa.Q 1) = 0) :
    opG2 E (transducedPhononQ rpa η) (transducedPhononQdag rpa η) = 1 := by
  have hmean : E (rpa.Qdag 0 * rpa.Q 0) ≠ 0 := by
    rw [coherent_first_moment rpa E α h1 hcohR hcohL]
    exact pow_ne_zero 2 hα
  rw [transduced_g2_invariance rpa E (le_of_lt hη) (ne_of_gt hη) hmean hvac1_dag hvac1]
  exact coherent_g2_eq_one rpa E hα h1 hcohR hcohL

/-! ### 2. Bogoliubov-Squeezed Vacuum Classification (`g^{(2)}(0) = 3 + 1/s² > 3`) -/

/-- Bogoliubov-squeezed annihilation operator `b_sq = c a + s a†` on mode `0`. -/
def squeezedQ (rpa : PhononRPA (Fin 2) A) (c s : ℝ) : A :=
  c • rpa.Q 0 + s • rpa.Qdag 0

/-- Bogoliubov-squeezed creation operator `b_sq† = c a† + s a` on mode `0`. -/
def squeezedQdag (rpa : PhononRPA (Fin 2) A) (c s : ℝ) : A :=
  c • rpa.Qdag 0 + s • rpa.Q 0

/-- **Bogoliubov CCR**: for `c² - s² = 1`, `[squeezedQ, squeezedQdag] = 1`. -/
theorem squeezed_CCR (rpa : PhononRPA (Fin 2) A) {c s : ℝ} (hc : c ^ 2 - s ^ 2 = 1) :
    InfoGeometry.Physics.NuclearPhononRPA.comm (squeezedQ rpa c s) (squeezedQdag rpa c s) = 1 := by
  have hQdag_Q : InfoGeometry.Physics.NuclearPhononRPA.comm (rpa.Qdag 0) (rpa.Q 0) = -1 := by
    have h := rpa.comm_Q_Qdag 0 0
    simp only [↓reduceIte, InfoGeometry.Physics.NuclearPhononRPA.comm] at h ⊢
    calc rpa.Qdag 0 * rpa.Q 0 - rpa.Q 0 * rpa.Qdag 0
        = -(rpa.Q 0 * rpa.Qdag 0 - rpa.Qdag 0 * rpa.Q 0) := by abel
      _ = -1 := by rw [h]
  unfold squeezedQ squeezedQdag
  rw [comm_add_left, comm_add_right, comm_add_right]
  rw [comm_smul_left, comm_smul_right, comm_smul_left, comm_smul_right,
    comm_smul_left, comm_smul_right, comm_smul_left, comm_smul_right]
  rw [rpa.comm_Q_Qdag 0 0, rpa.comm_Q_Q 0 0, rpa.comm_Qdag_Qdag 0 0, hQdag_Q]
  simp only [↓reduceIte, smul_zero, add_zero, zero_add]
  rw [smul_smul, smul_smul, smul_neg, ← sub_eq_add_neg, ← pow_two, ← pow_two, ← sub_smul, hc,
    one_smul]

/-- Replacing mode `0` of `PhononRPA (Fin 2) A` by the Bogoliubov-squeezed
mode `(squeezedQ, squeezedQdag)` preserves the full two-mode `PhononRPA` algebra. -/
def squeezedModeRPA (rpa : PhononRPA (Fin 2) A) (c s : ℝ) (hc : c ^ 2 - s ^ 2 = 1) :
    PhononRPA (Fin 2) A where
  Q i := if i = 0 then squeezedQ rpa c s else rpa.Q 1
  Qdag i := if i = 0 then squeezedQdag rpa c s else rpa.Qdag 1
  comm_Q_Q i j := by
    have h01_QdagQ : InfoGeometry.Physics.NuclearPhononRPA.comm (rpa.Qdag 0) (rpa.Q 1) = 0 := by
      have h := rpa.comm_Q_Qdag 1 0
      simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
        InfoGeometry.Physics.NuclearPhononRPA.comm] at h ⊢
      calc rpa.Qdag 0 * rpa.Q 1 - rpa.Q 1 * rpa.Qdag 0
          = -(rpa.Q 1 * rpa.Qdag 0 - rpa.Qdag 0 * rpa.Q 1) := by abel
        _ = 0 := by rw [h, neg_zero]
    fin_cases i <;> fin_cases j
    · change InfoGeometry.Physics.NuclearPhononRPA.comm
        (squeezedQ rpa c s) (squeezedQ rpa c s) = 0
      dsimp [InfoGeometry.Physics.NuclearPhononRPA.comm]; noncomm_ring
    · change InfoGeometry.Physics.NuclearPhononRPA.comm (squeezedQ rpa c s) (rpa.Q 1) = 0
      unfold squeezedQ
      rw [comm_add_left, comm_smul_left, comm_smul_left, rpa.comm_Q_Q 0 1, h01_QdagQ]
      simp
    · change InfoGeometry.Physics.NuclearPhononRPA.comm (rpa.Q 1) (squeezedQ rpa c s) = 0
      unfold squeezedQ
      rw [comm_add_right, comm_smul_right, comm_smul_right, rpa.comm_Q_Q 1 0, rpa.comm_Q_Qdag 1 0]
      simp [show (1 : Fin 2) ≠ 0 by decide]
    · change InfoGeometry.Physics.NuclearPhononRPA.comm (rpa.Q 1) (rpa.Q 1) = 0
      exact rpa.comm_Q_Q 1 1
  comm_Qdag_Qdag i j := by
    have h01_Q1dagQ0 : InfoGeometry.Physics.NuclearPhononRPA.comm (rpa.Q 0) (rpa.Qdag 1) = 0 := by
      rw [rpa.comm_Q_Qdag 0 1]
      simp [show (0 : Fin 2) ≠ 1 by decide]
    have h10_QdagQ : InfoGeometry.Physics.NuclearPhononRPA.comm (rpa.Qdag 1) (rpa.Q 0) = 0 := by
      have h := rpa.comm_Q_Qdag 0 1
      simp only [show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte,
        InfoGeometry.Physics.NuclearPhononRPA.comm] at h ⊢
      calc rpa.Qdag 1 * rpa.Q 0 - rpa.Q 0 * rpa.Qdag 1
          = -(rpa.Q 0 * rpa.Qdag 1 - rpa.Qdag 1 * rpa.Q 0) := by abel
        _ = 0 := by rw [h, neg_zero]
    fin_cases i <;> fin_cases j
    · change InfoGeometry.Physics.NuclearPhononRPA.comm
        (squeezedQdag rpa c s) (squeezedQdag rpa c s) = 0
      dsimp [InfoGeometry.Physics.NuclearPhononRPA.comm]; noncomm_ring
    · change InfoGeometry.Physics.NuclearPhononRPA.comm (squeezedQdag rpa c s) (rpa.Qdag 1) = 0
      unfold squeezedQdag
      rw [comm_add_left, comm_smul_left, comm_smul_left, rpa.comm_Qdag_Qdag 0 1, h01_Q1dagQ0]
      simp
    · change InfoGeometry.Physics.NuclearPhononRPA.comm (rpa.Qdag 1) (squeezedQdag rpa c s) = 0
      unfold squeezedQdag
      rw [comm_add_right, comm_smul_right, comm_smul_right, rpa.comm_Qdag_Qdag 1 0, h10_QdagQ]
      simp
    · change InfoGeometry.Physics.NuclearPhononRPA.comm (rpa.Qdag 1) (rpa.Qdag 1) = 0
      exact rpa.comm_Qdag_Qdag 1 1
  comm_Q_Qdag i j := by
    fin_cases i <;> fin_cases j
    · change InfoGeometry.Physics.NuclearPhononRPA.comm
        (squeezedQ rpa c s) (squeezedQdag rpa c s) = 1
      exact squeezed_CCR rpa hc
    · change InfoGeometry.Physics.NuclearPhononRPA.comm (squeezedQ rpa c s) (rpa.Qdag 1) = 0
      unfold squeezedQ
      rw [comm_add_left, comm_smul_left, comm_smul_left, rpa.comm_Q_Qdag 0 1, rpa.comm_Qdag_Qdag 0 1]
      simp [show (0 : Fin 2) ≠ 1 by decide]
    · change InfoGeometry.Physics.NuclearPhononRPA.comm (rpa.Q 1) (squeezedQdag rpa c s) = 0
      unfold squeezedQdag
      rw [comm_add_right, comm_smul_right, comm_smul_right, rpa.comm_Q_Qdag 1 0, rpa.comm_Q_Q 1 0]
      simp [show (1 : Fin 2) ≠ 0 by decide]
    · change InfoGeometry.Physics.NuclearPhononRPA.comm (rpa.Q 1) (rpa.Qdag 1) = 1
      simpa using rpa.comm_Q_Qdag 1 1

/-- **Squeezed-vacuum first moment**: on the mode-0 vacuum `E` (`E 1 = 1`,
`E (a† * X) = 0`, `E (X * a) = 0`), `E (sqQdag * sqQ) = s²`. -/
theorem squeezedVacuum_first_moment (rpa : PhononRPA (Fin 2) A) (E : A →ₗ[ℝ] ℝ)
    (c s : ℝ) (h1 : E 1 = 1)
    (hvac0_dag : ∀ X : A, E (rpa.Qdag 0 * X) = 0)
    (hvac0 : ∀ X : A, E (X * rpa.Q 0) = 0) :
    E (squeezedQdag rpa c s * squeezedQ rpa c s) = s ^ 2 := by
  have hQ_Qdag : rpa.Q 0 * rpa.Qdag 0 = 1 + rpa.Qdag 0 * rpa.Q 0 := rpa_Q_mul_Qdag_same rpa 0
  have hexp : squeezedQdag rpa c s * squeezedQ rpa c s =
      (c * c) • (rpa.Qdag 0 * rpa.Q 0) + (c * s) • (rpa.Qdag 0 * rpa.Qdag 0) +
        (s * c) • (rpa.Q 0 * rpa.Q 0) + (s * s) • (rpa.Q 0 * rpa.Qdag 0) := by
    dsimp [squeezedQdag, squeezedQ]
    rw [add_mul, mul_add, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
    simp only [smul_smul]
    abel
  rw [hexp, hQ_Qdag]
  simp only [map_add, map_smul, smul_eq_mul]
  rw [hvac0_dag (rpa.Q 0), hvac0_dag (rpa.Qdag 0), hvac0 (rpa.Q 0), h1]
  ring

private lemma vacuum_Q_Qdag_Q_Qdag (rpa : PhononRPA (Fin 2) A) (E : A →ₗ[ℝ] ℝ)
    (h1 : E 1 = 1) (hvac0_dag : ∀ X : A, E (rpa.Qdag 0 * X) = 0) :
    E (rpa.Q 0 * rpa.Qdag 0 * (rpa.Q 0 * rpa.Qdag 0)) = 1 := by
  have hQ_Qdag : rpa.Q 0 * rpa.Qdag 0 = 1 + rpa.Qdag 0 * rpa.Q 0 := rpa_Q_mul_Qdag_same rpa 0
  rw [hQ_Qdag, one_add_mul, map_add]
  have hE1 : E (1 + rpa.Qdag 0 * rpa.Q 0) = 1 := by
    rw [map_add, h1, hvac0_dag, add_zero]
  have hE2 : E (rpa.Qdag 0 * rpa.Q 0 * (1 + rpa.Qdag 0 * rpa.Q 0)) = 0 := by
    rw [mul_assoc, hvac0_dag]
  rw [hE1, hE2, add_zero]

private lemma vacuum_Q_Q_Qdag_Qdag (rpa : PhononRPA (Fin 2) A) (E : A →ₗ[ℝ] ℝ)
    (h1 : E 1 = 1) (hvac0_dag : ∀ X : A, E (rpa.Qdag 0 * X) = 0) :
    E (rpa.Q 0 * rpa.Q 0 * (rpa.Qdag 0 * rpa.Qdag 0)) = 2 := by
  have hQ_Qdag : rpa.Q 0 * rpa.Qdag 0 = 1 + rpa.Qdag 0 * rpa.Q 0 := rpa_Q_mul_Qdag_same rpa 0
  have h1' : rpa.Q 0 * rpa.Q 0 * (rpa.Qdag 0 * rpa.Qdag 0) =
      rpa.Q 0 * (rpa.Q 0 * rpa.Qdag 0) * rpa.Qdag 0 := by
    simp only [mul_assoc]
  rw [h1', hQ_Qdag, mul_one_add, add_mul, map_add]
  have hE1 : E (rpa.Q 0 * rpa.Qdag 0) = 1 := by
    rw [hQ_Qdag, map_add, h1, hvac0_dag, add_zero]
  have hE2 : E (rpa.Q 0 * (rpa.Qdag 0 * rpa.Q 0) * rpa.Qdag 0) = 1 := by
    have ha : rpa.Q 0 * (rpa.Qdag 0 * rpa.Q 0) * rpa.Qdag 0 =
        (rpa.Q 0 * rpa.Qdag 0) * (rpa.Q 0 * rpa.Qdag 0) := by
      simp only [mul_assoc]
    rw [ha, vacuum_Q_Qdag_Q_Qdag rpa E h1 hvac0_dag]
  rw [hE1, hE2]
  norm_num

/-- **Squeezed-vacuum second factorial moment**: from `c² - s² = 1` and the
bosonic CCR, `E (sqQdag * sqQdag * (sqQ * sqQ)) = 3 * (s²)² + s²`. -/
theorem squeezedVacuum_second_factorial_moment (rpa : PhononRPA (Fin 2) A) (E : A →ₗ[ℝ] ℝ)
    {c s : ℝ} (hc : c ^ 2 - s ^ 2 = 1) (h1 : E 1 = 1)
    (hvac0_dag : ∀ X : A, E (rpa.Qdag 0 * X) = 0)
    (hvac0 : ∀ X : A, E (X * rpa.Q 0) = 0) :
    E (squeezedQdag rpa c s * squeezedQdag rpa c s *
        (squeezedQ rpa c s * squeezedQ rpa c s)) =
      3 * (s ^ 2) ^ 2 + s ^ 2 := by
  let a := rpa.Q 0
  let adag := rpa.Qdag 0
  have hQ_Qdag : a * adag = 1 + adag * a := rpa_Q_mul_Qdag_same rpa 0
  let Lleft : A := c • (c • adag + s • a)
  let Rright : A := c • (c • a + s • adag)
  let L0 : A := (s * c) • (a * adag) + (s * s) • (a * a)
  let R0 : A := (s * c) • (a * adag) + (s * s) • (adag * adag)
  have hL : squeezedQdag rpa c s * squeezedQdag rpa c s = adag * Lleft + L0 := by
    dsimp [squeezedQdag, Lleft, L0, a, adag]
    rw [add_mul, Algebra.smul_mul_assoc, ← Algebra.mul_smul_comm]
    congr 1
    rw [mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, smul_smul]
  have hR : squeezedQ rpa c s * squeezedQ rpa c s = Rright * a + R0 := by
    dsimp [squeezedQ, Rright, R0, a, adag]
    rw [mul_add, Algebra.mul_smul_comm, ← Algebra.smul_mul_assoc]
    congr 1
    rw [add_mul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, smul_smul, mul_comm c s]
  have hsplit : squeezedQdag rpa c s * squeezedQdag rpa c s *
        (squeezedQ rpa c s * squeezedQ rpa c s) =
      adag * (Lleft * (squeezedQ rpa c s * squeezedQ rpa c s)) +
        (L0 * Rright) * a + L0 * R0 := by
    rw [hL, add_mul, mul_assoc adag Lleft]
    conv_lhs =>
      rhs
      rw [hR, mul_add, ← mul_assoc L0 Rright a]
    rw [← add_assoc]
  rw [hsplit, map_add, map_add, hvac0_dag, hvac0, zero_add, zero_add]
  have hL0R0 : L0 * R0 =
      ((s * c) * (s * c)) • (a * adag * (a * adag)) +
        ((s * c) * (s * s)) • (a * adag * (adag * adag)) +
        ((s * s) * (s * c)) • (a * a * (a * adag)) +
        ((s * s) * (s * s)) • (a * a * (adag * adag)) := by
    dsimp [L0, R0]
    rw [add_mul, mul_add, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
    simp only [smul_smul]
    abel
  have hE1 : E (a * adag * (adag * adag)) = 0 := by
    dsimp [a, adag]
    rw [hQ_Qdag, one_add_mul, map_add, mul_assoc, hvac0_dag, hvac0_dag, add_zero]
  have hE2 : E (a * a * (a * adag)) = 0 := by
    dsimp [a, adag]
    rw [hQ_Qdag, mul_one_add, map_add]
    have h2a : a * a * (adag * a) = (a * a * adag) * a := by simp only [mul_assoc]
    rw [hvac0 a, h2a, hvac0, add_zero]
  rw [hL0R0]
  simp only [map_add, map_smul, smul_eq_mul]
  rw [vacuum_Q_Qdag_Q_Qdag rpa E h1 hvac0_dag, hE1, hE2,
    vacuum_Q_Q_Qdag_Qdag rpa E h1 hvac0_dag]
  have hc2 : c ^ 2 = 1 + s ^ 2 := sub_eq_iff_eq_add.mp hc
  calc ((s * c) * (s * c)) * 1 + ((s * c) * (s * s)) * 0 + ((s * s) * (s * c)) * 0 +
        ((s * s) * (s * s)) * 2
      = s ^ 2 * (c ^ 2 + 2 * s ^ 2) := by ring
    _ = s ^ 2 * ((1 + s ^ 2) + 2 * s ^ 2) := by rw [hc2]
    _ = 3 * (s ^ 2) ^ 2 + s ^ 2 := by ring

/-- **Squeezed-vacuum $g^{(2)}(0) = 3 + 1/s² > 3$**: derived from the Bogoliubov
relation `c² - s² = 1` on the mode-0 vacuum `E`. -/
theorem squeezedVacuum_g2_eq (rpa : PhononRPA (Fin 2) A) (E : A →ₗ[ℝ] ℝ)
    {c s : ℝ} (hc : c ^ 2 - s ^ 2 = 1) (hs : s ≠ 0) (h1 : E 1 = 1)
    (hvac0_dag : ∀ X : A, E (rpa.Qdag 0 * X) = 0)
    (hvac0 : ∀ X : A, E (X * rpa.Q 0) = 0) :
    opG2 E (squeezedQ rpa c s) (squeezedQdag rpa c s) = 3 + 1 / (s ^ 2) ∧
      3 < opG2 E (squeezedQ rpa c s) (squeezedQdag rpa c s) := by
  unfold opG2
  rw [squeezedVacuum_second_factorial_moment rpa E hc h1 hvac0_dag hvac0,
    squeezedVacuum_first_moment rpa E c s h1 hvac0_dag hvac0]
  have hs2 : 0 < s ^ 2 := sq_pos_of_ne_zero hs
  have heq : (3 * (s ^ 2) ^ 2 + s ^ 2) / (s ^ 2) ^ 2 = 3 + 1 / (s ^ 2) := by
    field_simp [ne_of_gt hs2]
  refine ⟨heq, ?_⟩
  rw [heq]
  linarith [one_div_pos.mpr hs2]

/-- **Transduced squeezed-vacuum $g^{(2)}(0) = 3 + 1/s² > 3$**: super-Poissonian
bunching survives beam-splitter transduction for every `η > 0`. -/
theorem transduced_squeezedVacuum_g2_eq (rpa : PhononRPA (Fin 2) A) (E : A →ₗ[ℝ] ℝ)
    {c s η : ℝ} (hc : c ^ 2 - s ^ 2 = 1) (hs : s ≠ 0) (hη : 0 < η) (h1 : E 1 = 1)
    (hvac0_dag : ∀ X : A, E (rpa.Qdag 0 * X) = 0)
    (hvac0 : ∀ X : A, E (X * rpa.Q 0) = 0)
    (hvac1_dag : ∀ X : A, E (rpa.Qdag 1 * X) = 0)
    (hvac1 : ∀ X : A, E (X * rpa.Q 1) = 0) :
    let rpaSq := squeezedModeRPA rpa c s hc
    opG2 E (transducedPhononQ rpaSq η) (transducedPhononQdag rpaSq η) = 3 + 1 / (s ^ 2) ∧
      3 < opG2 E (transducedPhononQ rpaSq η) (transducedPhononQdag rpaSq η) := by
  intro rpaSq
  have hrpa0 : rpaSq.Q 0 = squeezedQ rpa c s := by simp [rpaSq, squeezedModeRPA]
  have hrpa0d : rpaSq.Qdag 0 = squeezedQdag rpa c s := by simp [rpaSq, squeezedModeRPA]
  have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs
  have hmean : E (rpaSq.Qdag 0 * rpaSq.Q 0) ≠ 0 := by
    rw [hrpa0, hrpa0d, squeezedVacuum_first_moment rpa E c s h1 hvac0_dag hvac0]
    exact hs2
  have hinv := transduced_g2_invariance rpaSq E (le_of_lt hη) (ne_of_gt hη) hmean hvac1_dag hvac1
  have hsq := squeezedVacuum_g2_eq rpa E hc hs h1 hvac0_dag hvac0
  rw [hrpa0, hrpa0d] at hinv
  rw [hinv]
  exact hsq

/-! ### 3. Bose–Einstein / KMS Thermal State Classification (`g^{(2)}(0) = 2`) -/

/-- **Thermal first moment from the KMS cyclic condition**:
for `E 1 = 1` and Boltzmann ratio `r ∈ (0, 1)` satisfying `E (a† * X) = r * E (X * a†)`,
derive the Bose–Einstein mean occupation `E (a† * a) = r / (1 - r)`. -/
theorem thermal_first_moment_of_kms (rpa : PhononRPA (Fin 2) A) (E : A →ₗ[ℝ] ℝ)
    {r : ℝ} (hr1 : r < 1) (h1 : E 1 = 1)
    (hkms : ∀ X : A, E (rpa.Qdag 0 * X) = r * E (X * rpa.Qdag 0)) :
    E (rpa.Qdag 0 * rpa.Q 0) = r / (1 - r) := by
  have hQ_Qdag : rpa.Q 0 * rpa.Qdag 0 = 1 + rpa.Qdag 0 * rpa.Q 0 := rpa_Q_mul_Qdag_same rpa 0
  have hcyc : E (rpa.Qdag 0 * rpa.Q 0) = r * (1 + E (rpa.Qdag 0 * rpa.Q 0)) := by
    calc E (rpa.Qdag 0 * rpa.Q 0)
        = r * E (rpa.Q 0 * rpa.Qdag 0) := hkms (rpa.Q 0)
      _ = r * E (1 + rpa.Qdag 0 * rpa.Q 0) := by rw [hQ_Qdag]
      _ = r * (1 + E (rpa.Qdag 0 * rpa.Q 0)) := by rw [map_add, h1]
  have hden : 1 - r ≠ 0 := sub_ne_zero.mpr (ne_of_gt hr1)
  rw [eq_div_iff hden]
  linarith [hcyc]

/-- **Thermal second factorial moment from the KMS cyclic condition**:
derive `E (a† a† a a) = 2 * (r / (1 - r))² = 2 * ⟨n⟩²`. -/
theorem thermal_second_factorial_moment_of_kms (rpa : PhononRPA (Fin 2) A) (E : A →ₗ[ℝ] ℝ)
    {r : ℝ} (hr1 : r < 1) (h1 : E 1 = 1)
    (hkms : ∀ X : A, E (rpa.Qdag 0 * X) = r * E (X * rpa.Qdag 0)) :
    E (rpa.Qdag 0 * rpa.Qdag 0 * (rpa.Q 0 * rpa.Q 0)) = 2 * (r / (1 - r)) ^ 2 := by
  have hmean := thermal_first_moment_of_kms rpa E hr1 h1 hkms
  have hQ_Qdag : rpa.Q 0 * rpa.Qdag 0 = 1 + rpa.Qdag 0 * rpa.Q 0 := rpa_Q_mul_Qdag_same rpa 0
  have hcomm : rpa.Q 0 * rpa.Q 0 * rpa.Qdag 0 =
      (2 : ℝ) • rpa.Q 0 + rpa.Qdag 0 * (rpa.Q 0 * rpa.Q 0) := by
    calc rpa.Q 0 * rpa.Q 0 * rpa.Qdag 0
        = rpa.Q 0 * (rpa.Q 0 * rpa.Qdag 0) := by simp only [mul_assoc]
      _ = rpa.Q 0 * (1 + rpa.Qdag 0 * rpa.Q 0) := by rw [hQ_Qdag]
      _ = rpa.Q 0 + (rpa.Q 0 * rpa.Qdag 0) * rpa.Q 0 := by
          rw [mul_add, mul_one, mul_assoc]
      _ = rpa.Q 0 + (1 + rpa.Qdag 0 * rpa.Q 0) * rpa.Q 0 := by rw [hQ_Qdag]
      _ = (2 : ℝ) • rpa.Q 0 + rpa.Qdag 0 * (rpa.Q 0 * rpa.Q 0) := by
          rw [add_mul, one_mul, two_smul, ← add_assoc, mul_assoc]
  have hcyc : E (rpa.Qdag 0 * rpa.Qdag 0 * (rpa.Q 0 * rpa.Q 0)) =
      r * (2 * E (rpa.Qdag 0 * rpa.Q 0) +
        E (rpa.Qdag 0 * rpa.Qdag 0 * (rpa.Q 0 * rpa.Q 0))) := by
    calc E (rpa.Qdag 0 * rpa.Qdag 0 * (rpa.Q 0 * rpa.Q 0))
        = E (rpa.Qdag 0 * (rpa.Qdag 0 * (rpa.Q 0 * rpa.Q 0))) := by simp only [mul_assoc]
      _ = r * E (rpa.Qdag 0 * (rpa.Q 0 * rpa.Q 0) * rpa.Qdag 0) := hkms _
      _ = r * E (rpa.Qdag 0 * (rpa.Q 0 * rpa.Q 0 * rpa.Qdag 0)) := by simp only [mul_assoc]
      _ = r * E (rpa.Qdag 0 * ((2 : ℝ) • rpa.Q 0 + rpa.Qdag 0 * (rpa.Q 0 * rpa.Q 0))) := by
          rw [hcomm]
      _ = r * E ((2 : ℝ) • (rpa.Qdag 0 * rpa.Q 0) +
            rpa.Qdag 0 * rpa.Qdag 0 * (rpa.Q 0 * rpa.Q 0)) := by
          rw [mul_add, Algebra.mul_smul_comm, ← mul_assoc (rpa.Qdag 0)]
      _ = r * (2 * E (rpa.Qdag 0 * rpa.Q 0) +
            E (rpa.Qdag 0 * rpa.Qdag 0 * (rpa.Q 0 * rpa.Q 0))) := by
          rw [map_add, map_smul, smul_eq_mul]
  have hden : 1 - r ≠ 0 := sub_ne_zero.mpr (ne_of_gt hr1)
  have hsol : (1 - r) * E (rpa.Qdag 0 * rpa.Qdag 0 * (rpa.Q 0 * rpa.Q 0)) =
      2 * r * (r / (1 - r)) := by
    rw [← hmean]
    linarith [hcyc]
  calc E (rpa.Qdag 0 * rpa.Qdag 0 * (rpa.Q 0 * rpa.Q 0))
      = ((1 - r) * E (rpa.Qdag 0 * rpa.Qdag 0 * (rpa.Q 0 * rpa.Q 0))) / (1 - r) := by
          field_simp [hden]
    _ = (2 * r * (r / (1 - r))) / (1 - r) := by rw [hsol]
    _ = 2 * (r / (1 - r)) ^ 2 := by field_simp [hden]

/-- **Thermal state $g^{(2)}(0) = 2 > 1$**: derived from the KMS thermal
factorial moments for `0 < r < 1`. -/
theorem thermal_g2_eq_two (rpa : PhononRPA (Fin 2) A) (E : A →ₗ[ℝ] ℝ)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (h1 : E 1 = 1)
    (hkms : ∀ X : A, E (rpa.Qdag 0 * X) = r * E (X * rpa.Qdag 0)) :
    opG2 E (rpa.Q 0) (rpa.Qdag 0) = 2 ∧ 1 < opG2 E (rpa.Q 0) (rpa.Qdag 0) := by
  have hmean := thermal_first_moment_of_kms rpa E hr1 h1 hkms
  have hfac := thermal_second_factorial_moment_of_kms rpa E hr1 h1 hkms
  have hpos : 0 < r / (1 - r) := div_pos hr0 (sub_pos.mpr hr1)
  have hne : r / (1 - r) ≠ 0 := ne_of_gt hpos
  have heq : opG2 E (rpa.Q 0) (rpa.Qdag 0) = 2 := by
    unfold opG2
    rw [hmean, hfac]
    field_simp [hne]
  exact ⟨heq, by linarith⟩

/-- **Transduced thermal state $g^{(2)}(0) = 2 > 1$**. -/
theorem transduced_thermal_g2_eq_two (rpa : PhononRPA (Fin 2) A) (E : A →ₗ[ℝ] ℝ)
    {r η : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hη : 0 < η) (h1 : E 1 = 1)
    (hkms : ∀ X : A, E (rpa.Qdag 0 * X) = r * E (X * rpa.Qdag 0))
    (hvac1_dag : ∀ X : A, E (rpa.Qdag 1 * X) = 0)
    (hvac1 : ∀ X : A, E (X * rpa.Q 1) = 0) :
    opG2 E (transducedPhononQ rpa η) (transducedPhononQdag rpa η) = 2 ∧
      1 < opG2 E (transducedPhononQ rpa η) (transducedPhononQdag rpa η) := by
  have hpos : 0 < r / (1 - r) := div_pos hr0 (sub_pos.mpr hr1)
  have hmean : E (rpa.Qdag 0 * rpa.Q 0) ≠ 0 := by
    rw [thermal_first_moment_of_kms rpa E hr1 h1 hkms]
    exact ne_of_gt hpos
  rw [transduced_g2_invariance rpa E (le_of_lt hη) (ne_of_gt hη) hmean hvac1_dag hvac1]
  exact thermal_g2_eq_two rpa E hr0 hr1 h1 hkms

/-! ### 4. Classical Ensemble Lower Bound Bridge -/

/-- **Classical ensemble bound**: any classical intensity ensemble `(p, I)`
has `1 ≤ g^{(2)}_{\mathrm{cl}}`, strictly separating Fock states (`< 1`) from
all classical wave mixtures (`≥ 1`). -/
theorem fock_strictly_below_classical_g2 {ι : Type*} [Fintype ι]
    (p I : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hp_sum : ∑ i, p i = 1)
    (hmean : 0 < ∑ i, p i * I i) {n : ℕ} (hn : 1 ≤ n) :
    ((n : ℝ) * ((n : ℝ) - 1)) / (n : ℝ) ^ 2 <
      (∑ i, p i * I i ^ 2) / (∑ i, p i * I i) ^ 2 := by
  have hfock := (fock_g2_lt_one hn).2
  have hcl := classical_g2_ge_one p I hp hp_sum hmean
  linarith

end StateClassification

section SemiclassicalCaveat

/-- **Classical weak-flux sub-quantum energy absorption**: if a classical
gravitational wave of intensity `I < ℏ ω / (σ Δt)` is absorbed continuously
over window `Δt` with cross-section `σ`, the absorbed energy `E_abs = σ I Δt`
is strictly less than one quantum `ℏ ω`. -/
theorem classical_weak_flux_subquantum
    {σ I Δt hbar ω : ℝ} (hσ : 0 < σ) (hΔt : 0 < Δt) (hI0 : 0 < I)
    (hI : I < hbar * ω / (σ * Δt)) :
    0 < σ * I * Δt ∧ σ * I * Δt < hbar * ω := by
  have hσΔt : 0 < σ * Δt := mul_pos hσ hΔt
  have hpos : 0 < σ * I * Δt := mul_pos (mul_pos hσ hI0) hΔt
  have hlt : σ * I * Δt < hbar * ω := by
    calc σ * I * Δt = I * (σ * Δt) := by ring
      _ < (hbar * ω / (σ * Δt)) * (σ * Δt) := mul_lt_mul_of_pos_right hI hσΔt
      _ = hbar * ω := by field_simp [ne_of_gt hσΔt]
  exact ⟨hpos, hlt⟩

/-- **Semiclassical click vs. energy-conservation no-go**: if a detector
registers a discrete phonon click `ΔE_det = ℏ ω` while the classical wave
transfers at most `E_field ≤ E_max < ℏ ω`, then event-by-event energy
conservation `ΔE_det = E_field` is strictly violated by at least `ℏ ω - E_max > 0`. -/
theorem semiclassical_click_violates_energy_conservation
    {ΔE_det E_field E_max hbar ω : ℝ}
    (hclick : ΔE_det = hbar * ω)
    (hbound : E_field ≤ E_max)
    (hsub : E_max < hbar * ω) :
    0 < hbar * ω - E_max ∧
      hbar * ω - E_max ≤ ΔE_det - E_field ∧
      ΔE_det ≠ E_field := by
  have hgap : 0 < hbar * ω - E_max := sub_pos.mpr hsub
  rw [hclick]
  have hle : hbar * ω - E_max ≤ hbar * ω - E_field := sub_le_sub_left hbound (hbar * ω)
  have hne : hbar * ω ≠ E_field := by linarith [hbound, hsub]
  exact ⟨hgap, hle, hne⟩

end SemiclassicalCaveat

end

end InfoGeometry.QuantumGravity.GravitonCountingStatistics
