/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

set_option autoImplicit false

/-!
# Finite spin-shell entropy and its discrete inverse temperature

For `N` binary units, the shell multiplicity at excitation count `E` is
`choose N E`. We use dimensionless Boltzmann entropy `log (choose N E)` and
the finite difference from `E` to `E+1` as the discrete inverse-temperature
sign. Above the central shell this difference is strictly negative. This is
the finite combinatorial statement; it does not identify a continuous
thermodynamic limit or a heat-transfer dynamics.
-/

namespace InfoGeometry.Thermodynamics.FiniteSpinBoltzmannEntropy

/-- Number of microstates in the excitation shell `E` of `N` binary units. -/
def spinShellMultiplicity (N E : ℕ) : ℝ := Nat.choose N E

/-- Dimensionless Boltzmann surface entropy of the `E`-excitation shell. -/
noncomputable def spinShellEntropy (N E : ℕ) : ℝ :=
  Real.log (spinShellMultiplicity N E)

/-- Boltzmann surface entropy with an explicit positive entropy scale `kB`.
The dimensionless shell entropy is used when the scale is irrelevant. -/
noncomputable def boltzmannSurfaceEntropy (kB : ℝ) (N E : ℕ) : ℝ :=
  kB * spinShellEntropy N E

/-- The shell multiplicity is positive for every physically allowed count. -/
theorem spinShellMultiplicity_pos {N E : ℕ} (hE : E ≤ N) :
    0 < spinShellMultiplicity N E := by
  change 0 < (Nat.choose N E : ℝ)
  exact_mod_cast Nat.choose_pos hE

/-- Above the central shell, the next shell has strictly fewer states.
The proof is the exact adjacent-binomial ratio identity. -/
theorem spinShellEntropy_succ_lt_of_above_half
    {N E : ℕ} (hE : E < N) (hhalf : N ≤ 2 * E) :
    spinShellEntropy N (E + 1) < spinShellEntropy N E := by
  have hcurNat : 0 < Nat.choose N E := Nat.choose_pos (Nat.le_of_lt hE)
  have hnextNat : 0 < Nat.choose N (E + 1) :=
    Nat.choose_pos (Nat.succ_le_iff.mpr hE)
  have hcur : 0 < spinShellMultiplicity N E := by
    change 0 < (Nat.choose N E : ℝ)
    exact_mod_cast hcurNat
  have hnext : 0 < spinShellMultiplicity N (E + 1) := by
    change 0 < (Nat.choose N (E + 1) : ℝ)
    exact_mod_cast hnextNat
  have hfactor : (N : ℝ) - E < (E : ℝ) + 1 := by
    have hNat : N - E < E + 1 :=
      Nat.sub_lt_left_of_lt_add (Nat.le_of_lt hE) (Nat.lt_succ_of_le (by simpa [two_mul] using hhalf))
    rw [← Nat.cast_sub (Nat.le_of_lt hE)]
    exact_mod_cast hNat
  have hratioNat :
      Nat.choose N (E + 1) * (E + 1) = Nat.choose N E * (N - E) :=
    Nat.choose_succ_right_eq N E
  have hratio :
      spinShellMultiplicity N (E + 1) * ((E : ℝ) + 1) =
        spinShellMultiplicity N E * ((N : ℝ) - E) := by
    change (Nat.choose N (E + 1) : ℝ) * ((E : ℝ) + 1) =
      (Nat.choose N E : ℝ) * ((N : ℝ) - E)
    rw [← Nat.cast_sub (Nat.le_of_lt hE)]
    exact_mod_cast hratioNat
  have hscaled :
      spinShellMultiplicity N E * ((N : ℝ) - E) <
        spinShellMultiplicity N E * ((E : ℝ) + 1) :=
    mul_lt_mul_of_pos_left hfactor (by
      change 0 < (Nat.choose N E : ℝ)
      exact_mod_cast hcurNat)
  have hfactorPos : 0 < (E : ℝ) + 1 := by positivity
  have hcount : spinShellMultiplicity N (E + 1) < spinShellMultiplicity N E := by
    calc
      spinShellMultiplicity N (E + 1) =
          (spinShellMultiplicity N (E + 1) * ((E : ℝ) + 1)) /
            ((E : ℝ) + 1) := by field_simp [ne_of_gt hfactorPos]
      _ < (spinShellMultiplicity N E * ((E : ℝ) + 1)) /
            ((E : ℝ) + 1) := by
              apply div_lt_div_of_pos_right _ hfactorPos
              rw [hratio]
              exact hscaled
      _ = spinShellMultiplicity N E := by field_simp [ne_of_gt hfactorPos]
  exact Real.log_lt_log hnext hcount

/-- Below the central region, the next binomial shell has strictly more
microstates. The proof reflects the index across `N/2` and applies the
above-half decrease theorem. -/
theorem spinShellEntropy_succ_gt_of_below_half
    {N E : ℕ} (hE : E < N) (hbelow : 2 * E + 1 < N) :
    spinShellEntropy N E < spinShellEntropy N (E + 1) := by
  let F : ℕ := N - (E + 1)
  have hF : E + 1 ≤ N := Nat.succ_le_iff.mpr hE
  have hFplus : F + 1 = N - E := by
    dsimp [F]
    omega
  have hF_lt : F < N := by
    dsimp [F]
    omega
  have hF_half : N ≤ 2 * F := by
    dsimp [F]
    have hbelow' : 2 * E + 1 < N := hbelow
    omega
  have hleft : spinShellEntropy N E = spinShellEntropy N (F + 1) := by
    unfold spinShellEntropy spinShellMultiplicity
    rw [hFplus, Nat.choose_symm (by omega : E ≤ N)]
  have hright : spinShellEntropy N F = spinShellEntropy N (E + 1) := by
    unfold spinShellEntropy spinShellMultiplicity
    dsimp [F]
    rw [Nat.choose_symm hF]
  have hdecrease := spinShellEntropy_succ_lt_of_above_half
    hF_lt hF_half
  calc
    spinShellEntropy N E = spinShellEntropy N (F + 1) := hleft
    _ < spinShellEntropy N F := hdecrease
    _ = spinShellEntropy N (E + 1) := hright

/-- With positive `kB`, the adjacent-shell inverse temperature is positive
strictly below the central region. -/
theorem boltzmannSurfaceEntropy_succ_gt_of_below_half
    (kB : ℝ) (hkB : 0 < kB) {N E : ℕ}
    (hE : E < N) (hbelow : 2 * E + 1 < N) :
    boltzmannSurfaceEntropy kB N E <
      boltzmannSurfaceEntropy kB N (E + 1) := by
  exact mul_lt_mul_of_pos_left
    (spinShellEntropy_succ_gt_of_below_half hE hbelow) hkB

theorem boltzmannSurfaceEntropy_succ_lt_of_above_half
    (kB : ℝ) (hkB : 0 < kB) {N E : ℕ}
    (hE : E < N) (hhalf : N ≤ 2 * E) :
    boltzmannSurfaceEntropy kB N (E + 1) <
      boltzmannSurfaceEntropy kB N E := by
  exact mul_lt_mul_of_pos_left
    (spinShellEntropy_succ_lt_of_above_half hE hhalf) hkB

/-- Finite discrete inverse temperature: the entropy increment between
adjacent excitation shells. The factor `kB` is included in this quantity. -/
noncomputable def spinDiscreteInverseTemperature
    (kB : ℝ) (N E : ℕ) : ℝ :=
  boltzmannSurfaceEntropy kB N (E + 1) - boltzmannSurfaceEntropy kB N E

/-- Exact adjacent-shell formula for the discrete Boltzmann inverse
temperature. For `E < N`, the binomial shell ratio is
`choose N (E+1) / choose N E = (N-E)/(E+1)`, so the entropy increment is
`kB` times the logarithm of this ratio. -/
theorem spinDiscreteInverseTemperature_eq_log_shell_ratio
    (kB : ℝ) {N E : ℕ} (hE : E < N) :
    spinDiscreteInverseTemperature kB N E =
      kB * Real.log (((N - E : ℕ) : ℝ) / ((E + 1 : ℕ) : ℝ)) := by
  have hcur : 0 < spinShellMultiplicity N E :=
    spinShellMultiplicity_pos (Nat.le_of_lt hE)
  have hnext : 0 < spinShellMultiplicity N (E + 1) :=
    spinShellMultiplicity_pos (Nat.succ_le_iff.mpr hE)
  have hden : 0 < ((E + 1 : ℕ) : ℝ) := by positivity
  have hratioNat :
      Nat.choose N (E + 1) * (E + 1) = Nat.choose N E * (N - E) :=
    Nat.choose_succ_right_eq N E
  have hratio :
      spinShellMultiplicity N (E + 1) * ((E + 1 : ℕ) : ℝ) =
        spinShellMultiplicity N E * ((N - E : ℕ) : ℝ) := by
    change (Nat.choose N (E + 1) : ℝ) * ((E + 1 : ℕ) : ℝ) =
      (Nat.choose N E : ℝ) * ((N - E : ℕ) : ℝ)
    exact_mod_cast hratioNat
  have hquotient :
      spinShellMultiplicity N (E + 1) / spinShellMultiplicity N E =
        ((N - E : ℕ) : ℝ) / ((E + 1 : ℕ) : ℝ) := by
    field_simp [hcur.ne', hden.ne']
    nlinarith [hratio]
  unfold spinDiscreteInverseTemperature boltzmannSurfaceEntropy spinShellEntropy
  calc
    kB * Real.log (spinShellMultiplicity N (E + 1)) -
        kB * Real.log (spinShellMultiplicity N E) =
        kB * Real.log
          (spinShellMultiplicity N (E + 1) / spinShellMultiplicity N E) := by
            rw [Real.log_div hnext.ne' hcur.ne']
            ring
    _ = kB * Real.log (((N - E : ℕ) : ℝ) / ((E + 1 : ℕ) : ℝ)) := by
      rw [hquotient]

/-- For odd system size, the two central binomial shells have equal
multiplicity, so the forward discrete inverse temperature on the edge between
them is exactly zero. -/
theorem spinDiscreteInverseTemperature_eq_zero_of_odd_midpoint
    (kB : ℝ) {N E : ℕ} (hmid : N = 2 * E + 1) :
    spinDiscreteInverseTemperature kB N E = 0 := by
  rw [spinDiscreteInverseTemperature_eq_log_shell_ratio kB (by rw [hmid]; omega)]
  have hcount : N - E = E + 1 := by rw [hmid]; omega
  rw [hcount]
  have hden : ((E + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [div_self hden, Real.log_one, mul_zero]

/-- Centered finite-difference inverse temperature at an interior shell. This
is distinct from `spinDiscreteInverseTemperature`, which is the forward edge
slope used in the one-excitation exchange law. -/
noncomputable def spinCenteredDiscreteInverseTemperature
    (kB : ℝ) (N E : ℕ) : ℝ :=
  (boltzmannSurfaceEntropy kB N (E + 1) -
    boltzmannSurfaceEntropy kB N (E - 1)) / 2

/-- At the exact midpoint of an even binary-spin spectrum, binomial symmetry
makes the centered finite-difference inverse temperature zero. -/
theorem spinCenteredDiscreteInverseTemperature_eq_zero_at_midpoint
    (kB : ℝ) {N E : ℕ} (hmid : N = 2 * E) (hE : 0 < E) :
    spinCenteredDiscreteInverseTemperature kB N E = 0 := by
  have hchoose : Nat.choose N (E + 1) = Nat.choose N (E - 1) := by
    rw [hmid]
    have hs := Nat.choose_symm (n := 2 * E) (k := E - 1)
      (by omega : E - 1 ≤ 2 * E)
    have hsub : 2 * E - (E - 1) = E + 1 := by
      have hpos := hE
      omega
    rw [hsub] at hs
    exact hs
  have hmult : spinShellMultiplicity N (E + 1) =
      spinShellMultiplicity N (E - 1) := by
    change (Nat.choose N (E + 1) : ℝ) = (Nat.choose N (E - 1) : ℝ)
    exact_mod_cast hchoose
  have hentropy : spinShellEntropy N (E + 1) =
      spinShellEntropy N (E - 1) := by
    unfold spinShellEntropy
    rw [hmult]
  unfold spinCenteredDiscreteInverseTemperature boltzmannSurfaceEntropy
  rw [hentropy]
  simp

/-- Below the entropy maximum, the finite discrete inverse temperature is
positive; above it, the neighboring theorem gives a negative value. -/
theorem spinDiscreteInverseTemperature_pos_of_below_half
    (kB : ℝ) (hkB : 0 < kB) {N E : ℕ}
    (hE : E < N) (hbelow : 2 * E + 1 < N) :
    0 < spinDiscreteInverseTemperature kB N E := by
  unfold spinDiscreteInverseTemperature
  exact sub_pos.mpr
    (boltzmannSurfaceEntropy_succ_gt_of_below_half kB hkB hE hbelow)

/-- Above the entropy maximum, the finite discrete inverse temperature is
strictly negative. -/
theorem spinDiscreteInverseTemperature_neg_of_above_half
    (kB : ℝ) (hkB : 0 < kB) {N E : ℕ}
    (hE : E < N) (habove : N ≤ 2 * E) :
    spinDiscreteInverseTemperature kB N E < 0 := by
  unfold spinDiscreteInverseTemperature
  exact sub_neg.mpr
    (boltzmannSurfaceEntropy_succ_lt_of_above_half kB hkB hE habove)

/-- Moving one excitation between finite spin systems conserves their total
excitation count. -/
theorem spinExchange_conserves_total_excitation
    (Esource Ereceiver : ℕ) (hsource : 0 < Esource) :
    (Esource - 1) + (Ereceiver + 1) = Esource + Ereceiver := by
  have h1 := Nat.sub_add_cancel hsource
  omega

/-- Moving one excitation from a source spin system to a receiver changes
the sum of Boltzmann surface entropies by the receiver's discrete inverse
temperature minus the source's discrete inverse temperature at its post-loss
shell. -/
theorem spinExchangeEntropy_eq_inverseTemperature_difference
    (kB : ℝ) (Nsource Nreceiver Esource Ereceiver : ℕ)
    (hsource : 0 < Esource) :
    (boltzmannSurfaceEntropy kB Nsource (Esource - 1) +
      boltzmannSurfaceEntropy kB Nreceiver (Ereceiver + 1)) -
        (boltzmannSurfaceEntropy kB Nsource Esource +
          boltzmannSurfaceEntropy kB Nreceiver Ereceiver) =
      spinDiscreteInverseTemperature kB Nreceiver Ereceiver -
        spinDiscreteInverseTemperature kB Nsource (Esource - 1) := by
  unfold spinDiscreteInverseTemperature
  rw [Nat.sub_add_cancel hsource]
  ring

/-- In the finite exchange model, transferring one excitation from a system
with lower adjacent-shell inverse temperature to one with higher value
strictly increases total Boltzmann entropy. -/
theorem spinExchangeEntropy_increases_of_beta_lt
    (kB : ℝ) (Nsource Nreceiver Esource Ereceiver : ℕ)
    (hsource : 0 < Esource)
    (hbeta : spinDiscreteInverseTemperature kB Nsource (Esource - 1) <
      spinDiscreteInverseTemperature kB Nreceiver Ereceiver) :
    (boltzmannSurfaceEntropy kB Nsource (Esource - 1) +
      boltzmannSurfaceEntropy kB Nreceiver (Ereceiver + 1)) >
        (boltzmannSurfaceEntropy kB Nsource Esource +
          boltzmannSurfaceEntropy kB Nreceiver Ereceiver) := by
  have hexchange := spinExchangeEntropy_eq_inverseTemperature_difference
    kB Nsource Nreceiver Esource Ereceiver hsource
  linarith [hexchange, hbeta]

/-- In the same finite exchange model, the entropy change vanishes exactly
when the two adjacent-shell inverse temperatures agree. -/
theorem spinExchangeEntropy_eq_zero_iff_beta_eq
    (kB : ℝ) (Nsource Nreceiver Esource Ereceiver : ℕ)
    (hsource : 0 < Esource) :
    ((boltzmannSurfaceEntropy kB Nsource (Esource - 1) +
      boltzmannSurfaceEntropy kB Nreceiver (Ereceiver + 1)) -
        (boltzmannSurfaceEntropy kB Nsource Esource +
          boltzmannSurfaceEntropy kB Nreceiver Ereceiver) = 0) ↔
      spinDiscreteInverseTemperature kB Nsource (Esource - 1) =
        spinDiscreteInverseTemperature kB Nreceiver Ereceiver := by
  rw [spinExchangeEntropy_eq_inverseTemperature_difference
    kB Nsource Nreceiver Esource Ereceiver hsource]
  rw [sub_eq_zero]
  exact eq_comm

/-- Cumulative number of microstates below or at excitation count `E`.
This finite prefix count is the volume-entropy convention for the binary
shell model. -/
def spinVolumeMultiplicity (N E : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (E + 1), Nat.choose N k

theorem spinVolumeMultiplicity_succ_eq (N E : ℕ) :
    spinVolumeMultiplicity N (E + 1) =
      spinVolumeMultiplicity N E + Nat.choose N (E + 1) := by
  simp [spinVolumeMultiplicity, Finset.sum_range_succ, Nat.add_assoc]

/-- The volume count is nonzero for every cutoff because the ground shell
contains one microstate. -/
theorem spinVolumeMultiplicity_pos (N E : ℕ) :
    0 < spinVolumeMultiplicity N E := by
  induction E with
  | zero => simp [spinVolumeMultiplicity]
  | succ E ih =>
      rw [spinVolumeMultiplicity_succ_eq]
      omega

/-- Dimensionless Gibbs volume entropy of the prefix of shells. -/
noncomputable def spinVolumeEntropy (N E : ℕ) : ℝ :=
  Real.log (spinVolumeMultiplicity N E : ℝ)

/-- Gibbs volume entropy with the same explicit entropy scale. -/
noncomputable def gibbsVolumeEntropy (kB : ℝ) (N E : ℕ) : ℝ :=
  kB * spinVolumeEntropy N E

/-- Before the top energy, the cumulative volume entropy strictly increases,
including after the surface entropy has begun to decrease. -/
theorem spinVolumeEntropy_succ_gt (N E : ℕ) (hE : E < N) :
    spinVolumeEntropy N E < spinVolumeEntropy N (E + 1) := by
  have hvolume : 0 < (spinVolumeMultiplicity N E : ℝ) := by
    exact_mod_cast spinVolumeMultiplicity_pos N E
  have htermNat : 0 < Nat.choose N (E + 1) :=
    Nat.choose_pos (Nat.succ_le_iff.mpr hE)
  have hincreaseNat :
      spinVolumeMultiplicity N E <
        spinVolumeMultiplicity N E + Nat.choose N (E + 1) :=
    by omega
  have hincrease :
      (spinVolumeMultiplicity N E : ℝ) <
        (spinVolumeMultiplicity N (E + 1) : ℝ) := by
    rw [spinVolumeMultiplicity_succ_eq]
    exact_mod_cast hincreaseNat
  exact Real.log_lt_log hvolume hincrease

theorem gibbsVolumeEntropy_succ_gt
    (kB : ℝ) (hkB : 0 < kB) (N E : ℕ) (hE : E < N) :
    gibbsVolumeEntropy kB N E < gibbsVolumeEntropy kB N (E + 1) := by
  exact mul_lt_mul_of_pos_left (spinVolumeEntropy_succ_gt N E hE) hkB

/-- Above the central shell, the finite binary-spin surface entropy decreases
while the cumulative volume entropy still increases. This packages the two
discrete conventions on the same carrier and edge; it makes no claim about a
continuous derivative or a thermodynamic limit. -/
theorem surface_entropy_decreases_while_volume_entropy_increases
    (kB : ℝ) (hkB : 0 < kB) {N E : ℕ}
    (hE : E < N) (habove : N ≤ 2 * E) :
    boltzmannSurfaceEntropy kB N (E + 1) < boltzmannSurfaceEntropy kB N E ∧
      gibbsVolumeEntropy kB N E < gibbsVolumeEntropy kB N (E + 1) := by
  exact ⟨boltzmannSurfaceEntropy_succ_lt_of_above_half kB hkB hE habove,
    gibbsVolumeEntropy_succ_gt kB hkB N E hE⟩

end InfoGeometry.Thermodynamics.FiniteSpinBoltzmannEntropy
