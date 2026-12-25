/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Ring.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Basic.Complex.Basic
import InfoGeometry.Physics.SplitAtomParticleHole
import InfoGeometry.Physics.TwoStrandJonesCasimir
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Neutron β⁻ Energetics and Distinct Nuclear Symmetries

This file proves finite algebraic statements about mass bookkeeping, occupation
projectors, exchange operators, and a two-component spinor time-reversal map. It
does not prove a universal dynamical cause of nuclear stability, compute a
nuclear binding energy, or identify any of these maps with physical CPT.

The exact mass statement is
`Qβ⁻ = (mₙ - mₚ - mₑ) - (B_parent - B_daughter)`. A negative `Qβ⁻`
precludes a final state whose electron, antineutrino, and recoil kinetic
energies are all nonnegative. Positive `Qβ⁻` is only an energy-availability
condition; it does not prove a nonzero decay rate. Pairing enters only through
an explicitly assumed contribution to the parent–daughter mass difference.
The deuteron calculation uses rounded benchmark inputs, not exact measured
constants.

`betaAllowed` is a conditional independent-particle occupation model. Its
projectors represent occupied source and target orbitals; its identities do
not assert that an HFB normal density is a projection or that every physical
β-transition has this operator form. The involution-sheet results are generic
algebra and acquire a proton/neutron interpretation only after a representation
map is supplied.

Related repo owners retain distinct carriers: `TwoStrandJonesCasimir` contains
finite spin/isospin channel projectors; `IsospinNambuFourBlockDoubling` contains
the `4N` Nambu Hamiltonian and its particle–hole antisymmetry;
`SplitAtomParticleHole` contains a separate antilinear two-component map; and
`RealKreinCPTEquivariance` is a distinct real-algebra CPT-labelled model. This
file proves no intertwiner identifying those structures. Its spinor chart
calculation is only an affine-chart identity, not all of `CP¹` or a full
Majorana constellation.

The generic para-Kähler/symmetric-pair and cyclic-trace Noether results are
owned by `Synthesis.ParaKahlerSuperGrassmannianNoether`; this file reuses that
mathematical separation rather than defining a second Cartan or Noether API.
-/

set_option autoImplicit false

namespace InfoGeometry.Physics.NeutronStabilizationPauliBridge

-- ============================================================================
-- Section 1: Beta-Decay Energetics & Stability Thresholds
-- ============================================================================

section BetaDecayEnergetics

/-- Free-neutron β⁻ decay Q-value `Q_free = m_n - m_p - m_e` (in common energy units). -/
def qFree (mn mp me : ℝ) : ℝ := mn - mp - me

/-- Nuclear rest energy in the mass-formula convention `M = Z m_p + N m_n - B`,
with `c = 1` and all quantities in one energy unit. -/
def nuclearRestEnergy (mp mn : ℝ) (B : ℕ → ℕ → ℝ) (Z N : ℕ) : ℝ :=
  (Z : ℝ) * mp + (N : ℝ) * mn - B Z N

/-- In-nucleus β⁻ decay Q-value for `(Z, N) → (Z+1, N-1)`. -/
def qBetaMinus (mn mp me bParent bDaughter : ℝ) : ℝ :=
  qFree mn mp me - (bParent - bDaughter)

/-- Compute the β⁻ Q-value from parent `(Z,N+1)` and daughter `(Z+1,N)`
nuclear rest energies. -/
def qBetaMinusFromMasses (mn mp me : ℝ) (B : ℕ → ℕ → ℝ) (Z N : ℕ) : ℝ :=
  nuclearRestEnergy mp mn B Z (N + 1) -
    nuclearRestEnergy mp mn B (Z + 1) N - me

/-- The nuclear rest-mass difference gives the binding-energy Q formula exactly. -/
theorem qBetaMinusFromMasses_eq (mn mp me : ℝ) (B : ℕ → ℕ → ℝ) (Z N : ℕ) :
    qBetaMinusFromMasses mn mp me B Z N =
      qBetaMinus mn mp me (B Z (N + 1)) (B (Z + 1) N) := by
  unfold qBetaMinusFromMasses nuclearRestEnergy qBetaMinus qFree
  push_cast
  ring

/-- The nonpositive-Q threshold is equivalent to a binding-energy difference
at least as large as the free-neutron Q-value. Strict energetic exclusion is
the strict version of this inequality. -/
theorem betaMinus_nonpositive_iff_binding_threshold (mn mp me bParent bDaughter : ℝ) :
    qBetaMinus mn mp me bParent bDaughter ≤ 0 ↔
      qFree mn mp me ≤ bParent - bDaughter := by
  unfold qBetaMinus
  constructor <;> intro h <;> linarith [h]

/-- Strict β⁻ stability iff the binding-energy cost strictly exceeds `Q_free`. -/
theorem betaMinus_strictly_stable_iff (mn mp me bParent bDaughter : ℝ) :
    qBetaMinus mn mp me bParent bDaughter < 0 ↔
      qFree mn mp me < bParent - bDaughter := by
  unfold qBetaMinus
  constructor <;> intro h <;> linarith [h]

/-- Energy-only final-state condition: `Q` equals the sum of the electron,
antineutrino, and recoil kinetic energies. It does not encode momentum
conservation or transition matrix elements. -/
def betaMinusEnergyBalance (Q electronK antineutrinoK recoilK : ℝ) : Prop :=
  0 ≤ electronK ∧ 0 ≤ antineutrinoK ∧ 0 ≤ recoilK ∧
    Q = electronK + antineutrinoK + recoilK

/-- A negative Q-value cannot balance nonnegative outgoing kinetic energies. -/
theorem negative_Q_excludes_energy_balance {Q : ℝ} (hQ : Q < 0)
    {electronK antineutrinoK recoilK : ℝ}
    (hBalance : betaMinusEnergyBalance Q electronK antineutrinoK recoilK) : False := by
  rcases hBalance with ⟨he, hν, hR, hQeq⟩
  linarith

/-- If a model assigns an additional `2Δ` to the parent–daughter binding
difference, the Q threshold gives a conditional stability conclusion. This
lemma does not assert that the correction is universally `2Δ`. -/
theorem betaMinus_negative_of_pairing_shift {mn mp me bParent bDaughter bBase delta : ℝ}
    (hBinding : bParent - bDaughter = bBase + 2 * delta)
    (hThreshold : qFree mn mp me < bBase + 2 * delta) :
    qBetaMinus mn mp me bParent bDaughter < 0 := by
  rw [betaMinus_strictly_stable_iff]
  rw [hBinding]
  exact hThreshold

/-- Rounded benchmark neutron mass in MeV. -/
def roundedNeutronMass : ℝ := 939.565

/-- Rounded benchmark proton mass in MeV. -/
def roundedProtonMass : ℝ := 938.272

/-- Rounded benchmark electron mass in MeV. -/
def roundedElectronMass : ℝ := 0.511

/-- A rounded deuteron binding-energy benchmark in MeV. -/
def roundedDeuteronBinding : ℝ := 2.224

/-- At the displayed rounded precision, the deuteron-to-two-proton β⁻ Q-value
is negative. This is arithmetic on benchmark literals, not an exact mass-table
or decay-rate result. -/
theorem rounded_deuteron_beta_threshold :
    qFree roundedNeutronMass roundedProtonMass roundedElectronMass = 0.782 ∧
    qBetaMinus roundedNeutronMass roundedProtonMass roundedElectronMass
      roundedDeuteronBinding 0 = -1.442 := by
  unfold roundedNeutronMass roundedProtonMass roundedElectronMass
    roundedDeuteronBinding qBetaMinus qFree
  constructor <;> norm_num

/-- Under the rounded benchmark, no assignment of nonnegative electron,
antineutrino, and recoil kinetic energies can satisfy energy balance for
deuteron β⁻ decay. This formalizes the kinematic mass threshold only. -/
theorem rounded_deuteron_beta_decay_energy_forbidden :
    ¬ ∃ electronK antineutrinoK recoilK : ℝ,
      0 ≤ electronK ∧ 0 ≤ antineutrinoK ∧ 0 ≤ recoilK ∧
        qBetaMinus roundedNeutronMass roundedProtonMass roundedElectronMass
          roundedDeuteronBinding 0 = electronK + antineutrinoK + recoilK := by
  rintro ⟨electronK, antineutrinoK, recoilK, he, hν, hR, hBalance⟩
  have hQ : qBetaMinus roundedNeutronMass roundedProtonMass roundedElectronMass
      roundedDeuteronBinding 0 < 0 := by
    rw [rounded_deuteron_beta_threshold.2]
    norm_num
  exact negative_Q_excludes_energy_balance hQ ⟨he, hν, hR, hBalance⟩

/-- With the same rounded inputs, the free-neutron Q-value is positive. -/
theorem rounded_free_neutron_q_positive :
    0 < qFree roundedNeutronMass roundedProtonMass roundedElectronMass := by
  rw [rounded_deuteron_beta_threshold.1]
  norm_num

/-- Parabolic-model symmetry-energy term `a_sym * (N - Z)² / (N + Z)`.
No claim is made that this term is generated by a single pairing channel. -/
noncomputable def symmetryEnergy (aSym Z N : ℝ) : ℝ :=
  aSym * (N - Z) ^ 2 / (N + Z)

/-- Symmetry energy is non-negative for `a_sym ≥ 0` and positive total mass number. -/
theorem symmetryEnergy_nonneg {aSym Z N : ℝ} (ha : 0 ≤ aSym) (hA : 0 < Z + N) :
    0 ≤ symmetryEnergy aSym Z N := by
  unfold symmetryEnergy
  exact div_nonneg (mul_nonneg ha (sq_nonneg (N - Z))) (by linarith [hA])

/-- For positive symmetry coefficient and positive total mass number, the
parabolic symmetry term vanishes exactly at `N = Z`. -/
theorem symmetryEnergy_eq_zero_iff {aSym Z N : ℝ} (ha : 0 < aSym)
    (hA : 0 < Z + N) : symmetryEnergy aSym Z N = 0 ↔ N = Z := by
  unfold symmetryEnergy
  constructor
  · intro h
    have hnum : aSym * (N - Z) ^ 2 = 0 := by
      have hm := congrArg (fun x : ℝ => x * (N + Z)) h
      have hden : 0 < N + Z := by linarith [hA]
      field_simp [ne_of_gt hden] at hm
      simpa using hm
    rcases mul_eq_zero.mp hnum with ha0 | hsq
    · exact False.elim ((ne_of_gt ha) ha0)
    · nlinarith
  · intro hNZ
    rw [hNZ]
    simp

/-- In this parabolic ansatz, the parent-minus-daughter symmetry term changes by
`4 a_sym (N-Z-1)/(N+Z)` for `(Z,N) → (Z+1,N-1)`. -/
theorem symmetryEnergy_betaMinus_diff (aSym Z N : ℝ) :
    symmetryEnergy aSym Z N - symmetryEnergy aSym (Z + 1) (N - 1) =
      aSym * (4 * (N - Z - 1)) / (Z + N) := by
  unfold symmetryEnergy
  have hden : (Z + 1) + (N - 1) = Z + N := by ring
  rw [show N + Z = Z + N by ring, show (N - 1) + (Z + 1) = Z + N by ring]
  ring

end BetaDecayEnergetics

-- ============================================================================
-- Section 2: Actual two-nucleon spin–isospin channel projectors
-- ============================================================================

open InfoGeometry.Physics.TwoStrandJonesCasimir

/-- The repository's actual `S=0,T=1` and `S=1,T=0` operator projectors lie
in the antisymmetric S-wave sector and have exchange eigenvalue `-1`. This is
the generalized Pauli selection rule on the four-spinor-factor carrier used by
`TwoStrandJonesCasimir`, not a claim about channel binding energies. -/
theorem sWave_pairing_channels_are_antisymmetric :
    (antisymSWaveProj.comp projS0T1 = projS0T1 ∧
      totalSpinIsospinExchange.comp projS0T1 = -projS0T1) ∧
    (antisymSWaveProj.comp projS1T0 = projS1T0 ∧
      totalSpinIsospinExchange.comp projS1T0 = -projS1T0) := by
  have h01 : antisymSWaveProj.comp projS0T1 = projS0T1 := by
    change (projS0T1 + projS1T0) * projS0T1 = projS0T1
    rw [add_mul]
    change projS0T1.comp projS0T1 + projS1T0.comp projS0T1 = projS0T1
    rw [projS0T1_projS1T0_orthogonal.2, projS0T1_idem, add_zero]
  have h10 : antisymSWaveProj.comp projS1T0 = projS1T0 := by
    change (projS0T1 + projS1T0) * projS1T0 = projS1T0
    rw [add_mul]
    change projS0T1.comp projS1T0 + projS1T0.comp projS1T0 = projS1T0
    rw [projS0T1_projS1T0_orthogonal.1, projS1T0_idem, zero_add]
  have hex : totalSpinIsospinExchange.comp antisymSWaveProj = -antisymSWaveProj :=
    totalSpinIsospinExchange_on_antisymSWave
  have hswap01 : totalSpinIsospinExchange.comp projS0T1 = -projS0T1 := by
    calc totalSpinIsospinExchange.comp projS0T1
        = totalSpinIsospinExchange.comp (antisymSWaveProj.comp projS0T1) := by rw [h01]
      _ = (totalSpinIsospinExchange.comp antisymSWaveProj).comp projS0T1 := by
            simp only [LinearMap.comp_assoc]
      _ = (-antisymSWaveProj).comp projS0T1 := by rw [hex]
      _ = -(antisymSWaveProj.comp projS0T1) := by simp
      _ = -projS0T1 := by rw [h01]
  have hswap10 : totalSpinIsospinExchange.comp projS1T0 = -projS1T0 := by
    calc totalSpinIsospinExchange.comp projS1T0
        = totalSpinIsospinExchange.comp (antisymSWaveProj.comp projS1T0) := by rw [h10]
      _ = (totalSpinIsospinExchange.comp antisymSWaveProj).comp projS1T0 := by
            simp only [LinearMap.comp_assoc]
      _ = (-antisymSWaveProj).comp projS1T0 := by rw [hex]
      _ = -(antisymSWaveProj.comp projS1T0) := by simp
      _ = -projS1T0 := by rw [h10]
  exact ⟨⟨h01, hswap01⟩, ⟨h10, hswap10⟩⟩

-- ============================================================================
-- Section 3: Pauli-Blocked Beta Transition Operator
-- ============================================================================

section PauliBlocking

variable {A : Type*} [Ring A]

/-- Project an operator to an occupied neutron source `Rn` and an unoccupied
proton target `1-Rp`. Its physical interpretation as a β⁻ transition requires
the chosen carrier and occupation projectors to be supplied by a model. -/
def betaAllowed (Rp Rn O : A) : A := (1 - Rp) * O * Rn

/-- If the projected transition already lies in the occupied target
(`Rp * O = O`), the vacancy factor annihilates it. -/
theorem pauli_blocked_zero_of_occupied {Rp Rn O : A} (hocc : Rp * O = O) :
    betaAllowed Rp Rn O = 0 := by
  unfold betaAllowed
  calc (1 - Rp) * O * Rn = (O - Rp * O) * Rn := by noncomm_ring
    _ = (O - O) * Rn := by rw [hocc]
    _ = 0 := by simp

/-- If the source neutron orbital is empty (`O * Rn = 0`), the transition vanishes. -/
theorem pauli_blocked_zero_of_empty {Rp Rn O : A} (hempty : O * Rn = 0) :
    betaAllowed Rp Rn O = 0 := by
  unfold betaAllowed
  rw [mul_assoc, hempty, mul_zero]

/-- Pauli boundary orthogonality: `Rp * betaAllowed Rp Rn O = 0` when `Rp² = Rp`,
    and `betaAllowed Rp Rn O * (1 - Rn) = 0` when `Rn² = Rn`. -/
theorem pauli_boundary_annihilates {Rp Rn O : A}
    (hRp : Rp * Rp = Rp) (hRn : Rn * Rn = Rn) :
    Rp * betaAllowed Rp Rn O = 0 ∧ betaAllowed Rp Rn O * (1 - Rn) = 0 := by
  unfold betaAllowed
  refine ⟨?_, ?_⟩
  · calc Rp * ((1 - Rp) * O * Rn) = (Rp - Rp * Rp) * O * Rn := by noncomm_ring
      _ = 0 := by rw [hRp, sub_self]; simp
  · calc ((1 - Rp) * O * Rn) * (1 - Rn) = (1 - Rp) * O * (Rn - Rn * Rn) := by noncomm_ring
      _ = 0 := by rw [hRn, sub_self]; simp

/-- The operator-space filter `O ↦ (1-Rp) O Rn` is idempotent for occupied-state
projectors. This does not assert orthogonality for a Hilbert-space inner product. -/
theorem betaAllowed_idempotent {Rp Rn O : A}
    (hRp : Rp * Rp = Rp) (hRn : Rn * Rn = Rn) :
    betaAllowed Rp Rn (betaAllowed Rp Rn O) = betaAllowed Rp Rn O := by
  unfold betaAllowed
  have h1 : (1 - Rp) * (1 - Rp) = 1 - Rp := by
    calc (1 - Rp) * (1 - Rp) = 1 - Rp - Rp + Rp * Rp := by noncomm_ring
      _ = 1 - Rp := by rw [hRp]; noncomm_ring
  calc (1 - Rp) * ((1 - Rp) * O * Rn) * Rn
      = ((1 - Rp) * (1 - Rp)) * O * (Rn * Rn) := by noncomm_ring
    _ = (1 - Rp) * O * Rn := by rw [h1, hRn]

end PauliBlocking

-- ============================================================================
-- Section 4: Generic involution sheets and transition operators
-- ============================================================================

section CartanBetaTransition

variable {A : Type*} [Ring A] [Algebra ℝ A]

/-- The `+1` and `-1` eigenspace projectors of an involution `J₀`.
These represent proton/neutron sectors only after an explicit identification. -/
noncomputable def sheetPlus (J0 : A) : A := (1 / 2 : ℝ) • (1 + J0)
noncomputable def sheetMinus (J0 : A) : A := (1 / 2 : ℝ) • (1 - J0)

/-- An operator commuting with `J₀` has no matrix block from the `-1` sheet to
the `+1` sheet. -/
theorem commutant_cannot_flip_sheet {J0 X : A}
    (hJ : J0 * J0 = 1) (hcomm : X * J0 = J0 * X) :
    sheetPlus J0 * X * sheetMinus J0 = 0 := by
  unfold sheetPlus sheetMinus
  rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc]
  have hz : (1 + J0) * X * (1 - J0) = 0 := by
    calc (1 + J0) * X * (1 - J0) = (X + J0 * X) * (1 - J0) := by noncomm_ring
      _ = (X + X * J0) * (1 - J0) := by rw [hcomm]
      _ = X * (1 - J0 * J0) := by noncomm_ring
      _ = 0 := by rw [hJ, sub_self, mul_zero]
  rw [hz, smul_zero, smul_zero]

/-- An operator anticommuting with `J₀` has only the indicated `-1` to `+1`
sheet block in this product. -/
theorem horizontal_sheet_flip_eq {J0 X : A}
    (hJ : J0 * J0 = 1) (hanti : X * J0 + J0 * X = 0) :
    sheetPlus J0 * X * sheetMinus J0 = sheetPlus J0 * X := by
  unfold sheetPlus sheetMinus
  rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc]
  have h1 : X * J0 = -(J0 * X) := eq_neg_of_add_eq_zero_left hanti
  have heq : (1 + J0) * X * (1 - J0) = (2 : ℝ) • ((1 + J0) * X) := by
    calc (1 + J0) * X * (1 - J0)
        = (1 + J0) * X - (1 + J0) * (X * J0) := by noncomm_ring
      _ = (1 + J0) * X - (1 + J0) * (-(J0 * X)) := by rw [h1]
      _ = (1 + J0) * X + ((1 + J0) * J0) * X := by noncomm_ring
      _ = (1 + J0) * X + (J0 + J0 * J0) * X := by noncomm_ring
      _ = (1 + J0) * X + (1 + J0) * X := by rw [hJ]; noncomm_ring
      _ = (2 : ℝ) • ((1 + J0) * X) := by
            rw [show (2 : ℝ) = 1 + 1 by ring, add_smul, one_smul]
  rw [heq, smul_smul, smul_smul, show (1 / 2 : ℝ) * (1 / 2) * 2 = 1 / 2 by ring]

/-- If the target `+1` sheet is taken to be fully occupied, a transition whose
image lies in that sheet is blocked. This is a conditional projector model. -/
theorem betaAllowed_full_sheet_blocked {J0 X : A} (hJ : J0 * J0 = 1) :
    betaAllowed (sheetPlus J0) (sheetMinus J0) (sheetPlus J0 * X * sheetMinus J0) = 0 := by
  have hRp_idem : sheetPlus J0 * sheetPlus J0 = sheetPlus J0 := by
    unfold sheetPlus
    rw [smul_mul_assoc, mul_smul_comm, smul_smul]
    have hsq : (1 + J0) * (1 + J0) = (2 : ℝ) • (1 + J0) := by
      calc (1 + J0) * (1 + J0) = 1 + 2 * J0 + J0 * J0 := by noncomm_ring
        _ = 1 + 2 * J0 + 1 := by rw [hJ]
        _ = (1 + J0) + (1 + J0) := by noncomm_ring
        _ = (2 : ℝ) • (1 + J0) := by rw [show (2 : ℝ) = 1 + 1 by ring, add_smul, one_smul]
    rw [hsq, smul_smul]
    norm_num
  refine pauli_blocked_zero_of_occupied ?_
  calc sheetPlus J0 * (sheetPlus J0 * X * sheetMinus J0)
      = (sheetPlus J0 * sheetPlus J0) * X * sheetMinus J0 := by noncomm_ring
    _ = sheetPlus J0 * X * sheetMinus J0 := by rw [hRp_idem]

end CartanBetaTransition

-- ============================================================================
-- Section 5: Spin-½ time reversal and its affine spinor chart
-- ============================================================================

section MajoranaAntipodal

/-- Anti-unitary spin-½ time-reversal operator `T(ψ₀, ψ₁) = (-ψ₁*, ψ₀*)`. -/
def timeRev2 (ψ : Fin 2 → ℂ) : Fin 2 → ℂ
  | 0 => -star (ψ 1)
  | 1 => star (ψ 0)

/-- Hermitian inner product on `ℂ²`. -/
def inner2 (u v : Fin 2 → ℂ) : ℂ :=
  star (u 0) * v 0 + star (u 1) * v 1

/-- The spin-½ time-reversal map squares to `-1`. -/
theorem timeRev2_sq_eq_neg (ψ : Fin 2 → ℂ) :
    timeRev2 (timeRev2 ψ) = -ψ := by
  ext i
  fin_cases i <;> simp [timeRev2]

/-- Time reversal is antilinear over `ℂ` (and hence linear over `ℝ`). -/
theorem timeRev2_complex_smul (z : ℂ) (ψ : Fin 2 → ℂ) :
    timeRev2 (z • ψ) = star z • timeRev2 ψ := by
  ext i
  fin_cases i <;> simp [timeRev2]

/-- The split-atom particle–hole map and this spin-½ time-reversal map are
different on this two-component carrier. This does not identify either map
with relativistic CPT. -/
theorem timeRev2_ne_splitAtomParticleHole :
    timeRev2 ≠ InfoGeometry.Physics.SplitAtomParticleHole.particleHole := by
  intro h
  have hfun := congrFun h ![(0 : ℂ), (1 : ℂ)]
  have h0 := congrArg (fun ψ : Fin 2 → ℂ => ψ 0) hfun
  norm_num [timeRev2, InfoGeometry.Physics.SplitAtomParticleHole.particleHole] at h0

/-- Time-reversed spin-½ vectors are orthogonal in the stated Hermitian pairing.
This is Kramers geometry; it does not by itself construct a bound pair. -/
theorem timeRev2_orthogonal (ψ : Fin 2 → ℂ) :
    inner2 ψ (timeRev2 ψ) = 0 := by
  unfold inner2 timeRev2
  simp [mul_comm]

/-- The affine coordinate `ψ₁/ψ₀` on the projective spinor chart `ψ₀ ≠ 0`. -/
noncomputable def spinorAffineCoordinate (ψ : Fin 2 → ℂ) : ℂ := ψ 1 / ψ 0

/-- Antipodal expression `z ↦ -1 / z̄` on the punctured affine chart. The
points at zero and infinity are not part of this definition. -/
noncomputable def majoranaAntipodalChart (z : ℂ) : ℂ := -1 / star z

/-- On `ℂ \ {0}`, the Majorana antipodal map is an involution. -/
theorem majoranaAntipodalChart_involutive {z : ℂ} (hz : z ≠ 0) :
    majoranaAntipodalChart (majoranaAntipodalChart z) = z := by
  unfold majoranaAntipodalChart
  have hst : star z ≠ 0 := star_ne_zero.mpr hz
  simp only [star_div₀, star_neg, star_one, star_star]
  field_simp [hst, hz]

/-- Spin-½ time reversal gives the antipodal expression in the affine chart
when both spinor coordinates are nonzero. This is a chart identity, not a
global topological theorem about `CP¹`. -/
theorem timeRev2_affineChart_antipodal {ψ : Fin 2 → ℂ}
    (h0 : ψ 0 ≠ 0) (h1 : ψ 1 ≠ 0) :
    spinorAffineCoordinate (timeRev2 ψ) =
      majoranaAntipodalChart (spinorAffineCoordinate ψ) := by
  simp only [spinorAffineCoordinate, majoranaAntipodalChart, timeRev2]
  rw [star_div₀]
  have h0s : star (ψ 0) ≠ 0 := star_ne_zero.mpr h0
  have h1s : star (ψ 1) ≠ 0 := star_ne_zero.mpr h1
  field_simp [h0s, h1s]

/-- Antipodal affine-chart points are orthogonal under the Fubini–Study
pairing expression `1 + z̄ w = 0`. -/
theorem majoranaAntipodalChart_orthogonal {z : ℂ} (hz : z ≠ 0) :
    1 + star z * majoranaAntipodalChart z = 0 := by
  unfold majoranaAntipodalChart
  have hst : star z ≠ 0 := star_ne_zero.mpr hz
  field_simp [hst]
  ring

end MajoranaAntipodal

#print axioms qBetaMinusFromMasses_eq
#print axioms betaMinus_nonpositive_iff_binding_threshold
#print axioms betaMinus_negative_of_pairing_shift
#print axioms negative_Q_excludes_energy_balance
#print axioms rounded_deuteron_beta_threshold
#print axioms rounded_deuteron_beta_decay_energy_forbidden
#print axioms rounded_free_neutron_q_positive
#print axioms symmetryEnergy_eq_zero_iff
#print axioms sWave_pairing_channels_are_antisymmetric
#print axioms betaAllowed_idempotent
#print axioms commutant_cannot_flip_sheet
#print axioms horizontal_sheet_flip_eq
#print axioms betaAllowed_full_sheet_blocked
#print axioms timeRev2_sq_eq_neg
#print axioms timeRev2_ne_splitAtomParticleHole
#print axioms majoranaAntipodalChart_involutive
#print axioms timeRev2_affineChart_antipodal

end InfoGeometry.Physics.NeutronStabilizationPauliBridge
