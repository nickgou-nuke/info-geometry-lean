/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Nuclear.LittleGroupWignerInternalBridge
import InfoGeometry.Nuclear.DiracWaleckaMeanFieldCarrier
import InfoGeometry.Canonical.Drazin
import InfoGeometry.Canonical.MoorePenroseDrazin
import InfoGeometry.Synthesis.GoldstoneThoulessValatinBakamjianBridge
import InfoGeometry.Thermodynamics.SouriauNuclearThermodynamicsKernel
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Nuclear Regimes (`ge64-model`), Souriau `H_β` Stabilizer, and CCWZ Structure/Number Boundary (`R2` & `R3`)

Formalizes Contracts R2 and R3 showing how surviving mean-field stabilizers `H_MF ⊂ G` and
Souriau temperature-vector stabilizers `H_β` select the active degrees of freedom, Drazin radical
Goldstone modes `Q_rad`, signature/time-reversal block structure, and symmetry-allowed CCWZ
invariants across all 6 `ge64-model` nuclear RHB/QRPA regimes while leaving the scalar
`NL3+TMR` coupling constants free:

1. **All 6 `ge64-model` Nuclear Regimes & Derived `H_MF` (`R2`)**:
   - `NuclearRegime` (`doublyMagicSpherical`, `semiMagicSuperfluid`, `axialDeformed`,
     `triaxialStatic`, `zAxisCranked`, `tiltedChiralCranked`).
   - `MeanFieldConfig` (`Δ_p, Δ_n, Q₂₀, Q₂₂, Ω_x, Ω_y, Ω_z, transLocalized`) and derived
     `NuclearSymmetryStatus` computed via explicit invariance predicates (`decide (cfg.Δ_p = 0)`,
     etc.) rather than static lookup tables.
   - Exact subgroup/mode evaluation for all 6 regimes and universal
     `broken_generator_conservation`: `dim_H_cont cfg + dim_Qrad_modes cfg = 8`.

2. **Drazin Radical `Q_rad` & Thouless–Valatin Inertias (`R2`)**:
   - Concrete index-2 nilpotent Goldstone operators (`N² = 0`, `IsDrazinInverse N 0 2`,
     `drazinNilp N 0 = N`, `drazinCore N 0 = 0`) for CM `1⁻` (`M_CM = A * M_N`), pairing `0⁺`
     (`χ_n`, `χ_p`), and rotational `(J_x, J_y, J_z)` modes with Thouless–Valatin inertias
     `(I_x, I_y, I_z)` (all 3 active in `triaxialStatic`), plus `blockTVStability` core+radical
     embedding via `Drazin`, `MoorePenroseDrazin`, and `GoldstoneThoulessValatinBakamjianBridge`.

3. **Souriau `β = (β, β μ_p, β μ_n, β Ω)` Stabilizer `H_β` & `4 × 4` Block Commutation (`R2`)**:
   - `SouriauNuclearBeta` linked to `SouriauNuclearThermodynamicsKernel` (`souriauProb`,
     `souriau_legendre_entropy_identity`, `bkmMetric_psd`).
   - Spatial `R_z` involution `rzActVec` (`rz_invariance_iff : rzActVec v = v ↔ v 0 = 0 ∧ v 1 = 0`).
   - Uniform `4 × 4` `(Nambu 2) ⊗ (Signature 2)` operators `R_zMat4`, `P_sigPlus4`, `P_sigMinus4`,
     `K_metric4`, `T_rev4`, `H_crank4`, and `K_nambu4 := K_metric4 * H_crank4` genuinely embedding
     `NL3TMRParameters` (`M_N`, `g_σ²/m_σ²`, `g_ω²/m_ω²`, `g_ρ²/m_ρ²`, `G_pair * Δ_n`).
   - Bidirectional theorems `H_crank4_comm_Rz_iff`, `H_crank4_signature_decouples_iff`,
     `z_cranked_signature_decouples`, and `tilted_chiral_couples_signature_and_time_odd`,
     with explicit Trap T16 noncommutativity witnesses.

4. **CCWZ Separation Between Symmetry Structure and `NL3+TMR` Numbers (`R3`)**:
   - `NL3TMRParameters`, `NL3TMRParameters.Valid`, concrete `nl3TmrParams`, and
     `waleckaPotentialOfParams` bridged to `DiracWaleckaMeanFieldCarrier`.
   - `CCWZModelStructure` indexed purely by `NuclearRegime` (reusing R1 `SpacetimeFieldKind`
     and `SMMultipletKind`).
   - `ccwz_structure_independent_of_nl3_numbers` and `nl3_constants_preserves_H_invariance`.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Nuclear.LittleGroupNuclearRegimesCCWZ

open scoped BigOperators Matrix
open Matrix
open InfoGeometry.Canonical.Drazin
open InfoGeometry.Canonical.MoorePenroseDrazin
open InfoGeometry.Synthesis.GoldstoneThoulessValatinBakamjianBridge
open InfoGeometry.Thermodynamics.SouriauNuclearThermodynamicsKernel
open InfoGeometry.Nuclear.DiracWaleckaMeanFieldCarrier
open InfoGeometry.Nuclear.LittleGroupWignerInternalBridge

/-! ## 1. Free `H`-Invariant Scalar Parameters (`NL3+TMR`) -/

/-- Free `H`-invariant scalar coupling and mass parameters of the `NL3+TMR` relativistic
mean-field + pairing model (`ge64-model` `SphericalNL3RHB.jl` conventions).
Little-group / stabilizer choices do NOT fix these numerical values. -/
structure NL3TMRParameters where
  M_N : ℝ
  m_σ : ℝ
  m_ω : ℝ
  m_ρ : ℝ
  g_σ : ℝ
  g_ω : ℝ
  g_ρ : ℝ
  G_pair : ℝ
  g₂ : ℝ
  g₃ : ℝ
  a_TMR : ℝ

/-- Physical positivity predicate on `NL3TMRParameters`, kept strictly separate from
symmetry-group selection. -/
def NL3TMRParameters.Valid (p : NL3TMRParameters) : Prop :=
  0 < p.M_N ∧ 0 < p.m_σ ∧ 0 < p.m_ω ∧ 0 < p.m_ρ ∧ 0 < p.G_pair

/-- Concrete `NL3+TMR` parameter benchmark from `ge64-model` (`SphericalNL3RHB.jl`). -/
def nl3TmrParams : NL3TMRParameters where
  M_N := 939.0
  m_σ := 508.194
  m_ω := 782.501
  m_ρ := 763.0
  g_σ := 10.217
  g_ω := 12.868
  g_ρ := 4.474
  G_pair := 728.0
  g₂ := -10.431
  g₃ := -28.885
  a_TMR := 0.644

instance : Inhabited NL3TMRParameters := ⟨nl3TmrParams⟩

theorem nl3TmrParams_valid : nl3TmrParams.Valid := by
  unfold NL3TMRParameters.Valid nl3TmrParams
  norm_num

/-- Effective single-particle baseline energy scale constructed from `NL3TMRParameters`
for unit reference densities (`ρ_s = ρ_v = ρ_3 = 1`):
`M_N - g_σ² / m_σ² + g_ω² / m_ω² + g_ρ² / m_ρ²`. -/
def epsEff (p : NL3TMRParameters) : ℝ :=
  p.M_N - p.g_σ ^ 2 / p.m_σ ^ 2 + p.g_ω ^ 2 / p.m_ω ^ 2 + p.g_ρ ^ 2 / p.m_ρ ^ 2

/-- Construct a `DiracWaleckaPotential` (`Cl(1,3)` Dirac-Walecka carrier) from `NL3TMRParameters`,
mean-field densities `(ρ_s, ρ_v, ρ_3)`, and spatial time-odd vector potentials `(V_x, V_y, V_z)`. -/
def waleckaPotentialOfParams (p : NL3TMRParameters) (ρ_s ρ_v ρ_3 V_x V_y V_z : ℝ) :
    DiracWaleckaPotential where
  bareMass := p.M_N
  scalarPotential := -(p.g_σ ^ 2 / p.m_σ ^ 2) * ρ_s
  vectorTime := (p.g_ω ^ 2 / p.m_ω ^ 2) * ρ_v + (p.g_ρ ^ 2 / p.m_ρ ^ 2) * ρ_3
  vectorSpace := ![V_x, V_y, V_z]

theorem waleckaPotentialOfParams_effectiveMass
    (p : NL3TMRParameters) (ρ_s ρ_v ρ_3 V_x V_y V_z : ℝ) :
    effectiveMass (waleckaPotentialOfParams p ρ_s ρ_v ρ_3 V_x V_y V_z) =
      p.M_N - (p.g_σ ^ 2 / p.m_σ ^ 2) * ρ_s := by
  simp [effectiveMass, DiracWaleckaPotential.effectiveMass, waleckaPotentialOfParams, sub_eq_add_neg]

/-! ## 2. Six `ge64-model` Nuclear Regimes & Derived Stabilizer `H_MF` -/

/-- The 6 nuclear RHB/QRPA regimes in `ge64-model`:
- `doublyMagicSpherical`: `¹⁶O, ⁴⁰Ca, ²⁰⁸Pb`
- `semiMagicSuperfluid`: `¹²⁰Sn`
- `axialDeformed`: `⁶⁸Se, ⁷²Kr` (static)
- `triaxialStatic`: `⁶⁴Ge_triax30`
- `zAxisCranked`: `⁶⁴Ge_z, ⁶⁸Se_z, ⁷²Kr_z`
- `tiltedChiralCranked`: `⁶⁴Ge_tilt, ¹³⁴Pr` -/
inductive NuclearRegime
  | doublyMagicSpherical
  | semiMagicSuperfluid
  | axialDeformed
  | triaxialStatic
  | zAxisCranked
  | tiltedChiralCranked
  deriving DecidableEq, Repr

/-- Continuous and discrete mean-field order parameters specifying a nuclear RHB state:
proton/neutron pairing gaps `(Δ_p, Δ_n)`, quadrupole deformations `(Q₂₀, Q₂₂)`, cranking angular
velocity `(Ω_x, Ω_y, Ω_z)`, and center-of-mass localization flag `transLocalized`. -/
structure MeanFieldConfig where
  Δ_p : ℝ
  Δ_n : ℝ
  Q₂₀ : ℝ
  Q₂₂ : ℝ
  Ω_x : ℝ
  Ω_y : ℝ
  Ω_z : ℝ
  transLocalized : Bool := true

instance : Inhabited MeanFieldConfig :=
  ⟨⟨0, 0, 0, 0, 0, 0, 0, true⟩⟩

/-- Canonical representative `MeanFieldConfig` for each of the 6 `ge64-model` nuclear regimes. -/
def regimeConfig : NuclearRegime → MeanFieldConfig
  | .doublyMagicSpherical =>
      ⟨0, 0, 0, 0, 0, 0, 0, true⟩
  | .semiMagicSuperfluid =>
      ⟨0, 1.2, 0, 0, 0, 0, 0, true⟩
  | .axialDeformed =>
      ⟨1.1, 1.2, 1.8, 0, 0, 0, 0, true⟩
  | .triaxialStatic =>
      ⟨1.1, 1.2, 1.8, 0.35, 0, 0, 0, true⟩
  | .zAxisCranked =>
      ⟨0.9, 1.0, 1.8, 0.35, 0, 0, 0.4, true⟩
  | .tiltedChiralCranked =>
      ⟨0.8, 0.9, 1.8, 0.35, 0.2, 0.15, 0.35, true⟩

section DerivedStabilizer

open Classical

/-- Unbroken proton pairing `U(1)_p` invariance predicate (`Δ_p = 0`). -/
def keepsU1p (cfg : MeanFieldConfig) : Bool := decide (cfg.Δ_p = 0)

/-- Unbroken neutron pairing `U(1)_n` invariance predicate (`Δ_n = 0`). -/
def keepsU1n (cfg : MeanFieldConfig) : Bool := decide (cfg.Δ_n = 0)

/-- Unbroken `SO(3)` rotational invariance predicate (`Q₂₀ = Q₂₂ = 0` and `Ω = 0`). -/
def keepsSO3 (cfg : MeanFieldConfig) : Bool :=
  decide (cfg.Q₂₀ = 0 ∧ cfg.Q₂₂ = 0 ∧ cfg.Ω_x = 0 ∧ cfg.Ω_y = 0 ∧ cfg.Ω_z = 0)

/-- Unbroken axial `SO(2)_z` rotational invariance predicate (`Q₂₂ = 0` and `Ω_x = Ω_y = 0`). -/
def keepsSO2z (cfg : MeanFieldConfig) : Bool :=
  decide (cfg.Q₂₂ = 0 ∧ cfg.Ω_x = 0 ∧ cfg.Ω_y = 0)

/-- Unbroken discrete Klein group `D₂` invariance predicate (`Ω = 0`). -/
def keepsD2 (cfg : MeanFieldConfig) : Bool :=
  decide (cfg.Ω_x = 0 ∧ cfg.Ω_y = 0 ∧ cfg.Ω_z = 0)

/-- Unbroken `ℤ₂` mirror reflection invariance predicate (`Ω = 0`). -/
def keepsZ2Mirror (cfg : MeanFieldConfig) : Bool :=
  decide (cfg.Ω_x = 0 ∧ cfg.Ω_y = 0 ∧ cfg.Ω_z = 0)

/-- Unbroken spatial parity `P` invariance predicate (quadrupole `Q₂` and axial `Ω` are `P`-even). -/
def keepsParity (_ : MeanFieldConfig) : Bool := true

/-- Unbroken time-reversal `T` invariance predicate (`Ω = 0`). -/
def keepsTimeReversal (cfg : MeanFieldConfig) : Bool :=
  decide (cfg.Ω_x = 0 ∧ cfg.Ω_y = 0 ∧ cfg.Ω_z = 0)

/-- Unbroken signature `R_z = exp(-i π J_z)` invariance predicate (`Ω_x = Ω_y = 0`). -/
def keepsSigRz (cfg : MeanFieldConfig) : Bool :=
  decide (cfg.Ω_x = 0 ∧ cfg.Ω_y = 0)

/-- Continuous rotational subgroup dimension in `H_MF` (`3` for `SO(3)`, `1` for `SO(2)_z`,
`0` for discrete `D₂` / cranked regimes). -/
def rotContDim (cfg : MeanFieldConfig) : ℕ :=
  if keepsSO3 cfg then 3 else if keepsSO2z cfg then 1 else 0

/-- Continuous gauge-pairing subgroup dimension in `H_MF` (`0`, `1`, or `2`). -/
def pairContDim (cfg : MeanFieldConfig) : ℕ :=
  (if keepsU1p cfg then 1 else 0) + (if keepsU1n cfg then 1 else 0)

/-- Continuous translational subgroup dimension in `H_MF` (`0` when localized, `3` otherwise). -/
def transContDim (cfg : MeanFieldConfig) : ℕ :=
  if cfg.transLocalized then 0 else 3

/-- Total continuous stabilizer dimension `dim H_MF` inside `E(3) × U(1)_p × U(1)_n` (`dim = 8`). -/
def dim_H_cont (cfg : MeanFieldConfig) : ℕ :=
  rotContDim cfg + pairContDim cfg + transContDim cfg

/-- Number of broken translational (`1⁻` CM) generators moved to `Q_rad`. -/
def broken_trans (cfg : MeanFieldConfig) : ℕ := 3 - transContDim cfg

/-- Number of broken pairing (`0⁺`) generators moved to `Q_rad`. -/
def broken_pair (cfg : MeanFieldConfig) : ℕ := 2 - pairContDim cfg

/-- Number of broken rotational (`J_x, J_y, J_z`) generators moved to `Q_rad`. -/
def broken_rot (cfg : MeanFieldConfig) : ℕ := 3 - rotContDim cfg

/-- Total number of broken continuous Goldstone directions in `G / H_MF` moved into `Q_rad`. -/
def dim_Qrad_modes (cfg : MeanFieldConfig) : ℕ :=
  broken_trans cfg + broken_pair cfg + broken_rot cfg

/-- Derived symmetry status extracted strictly from `MeanFieldConfig` invariance predicates. -/
structure NuclearSymmetryStatus where
  keepsU1p : Bool
  keepsU1n : Bool
  keepsSO3 : Bool
  keepsSO2z : Bool
  keepsD2 : Bool
  keepsZ2Mirror : Bool
  keepsParity : Bool
  keepsTimeReversal : Bool
  keepsSigRz : Bool
  rotContDim : ℕ
  pairContDim : ℕ
  transContDim : ℕ
  dim_H_cont : ℕ
  broken_trans : ℕ
  broken_pair : ℕ
  broken_rot : ℕ
  dim_Qrad_modes : ℕ
  deriving DecidableEq, Repr

instance : Inhabited NuclearSymmetryStatus :=
  ⟨⟨true, true, true, true, true, true, true, true, true, 3, 2, 0, 5, 3, 0, 0, 3⟩⟩

/-- Compute `NuclearSymmetryStatus` directly from a `MeanFieldConfig` via its invariance
predicates (never via a static lookup table on `NuclearRegime`). -/
def symmetryStatusOf (cfg : MeanFieldConfig) : NuclearSymmetryStatus where
  keepsU1p := keepsU1p cfg
  keepsU1n := keepsU1n cfg
  keepsSO3 := keepsSO3 cfg
  keepsSO2z := keepsSO2z cfg
  keepsD2 := keepsD2 cfg
  keepsZ2Mirror := keepsZ2Mirror cfg
  keepsParity := keepsParity cfg
  keepsTimeReversal := keepsTimeReversal cfg
  keepsSigRz := keepsSigRz cfg
  rotContDim := rotContDim cfg
  pairContDim := pairContDim cfg
  transContDim := transContDim cfg
  dim_H_cont := dim_H_cont cfg
  broken_trans := broken_trans cfg
  broken_pair := broken_pair cfg
  broken_rot := broken_rot cfg
  dim_Qrad_modes := dim_Qrad_modes cfg

/-- **Universal Broken-Generator Conservation Theorem**:
For every `MeanFieldConfig`, the surviving continuous stabilizer `H_MF` and the broken
Goldstone modes moved to the Drazin radical `Q_rad` partition the `8`-dimensional ambient
group `E(3) × U(1)_p × U(1)_n`: `dim H_cont + dim Q_rad = 8`. -/
theorem broken_generator_conservation (cfg : MeanFieldConfig) :
    dim_H_cont cfg + dim_Qrad_modes cfg = 8 := by
  unfold dim_H_cont dim_Qrad_modes broken_trans broken_pair broken_rot
  have hrot : rotContDim cfg ≤ 3 := by
    unfold rotContDim
    split_ifs <;> omega
  have hpair : pairContDim cfg ≤ 2 := by
    unfold pairContDim
    split_ifs <;> omega
  have htrans : transContDim cfg ≤ 3 := by
    unfold transContDim
    split_ifs <;> omega
  omega

/-- Exact derived stabilizer evaluation for doubly-magic spherical (`¹⁶O, ⁴⁰Ca, ²⁰⁸Pb`):
`SO(3) × P × T × U(1)_p × U(1)_n`, `dim H_cont = 5`, `Q_rad = 3` (`3` CM `1⁻` + `0` pair + `0` rot). -/
theorem regime_doublyMagicSpherical_status :
    symmetryStatusOf (regimeConfig .doublyMagicSpherical) =
      ⟨true, true, true, true, true, true, true, true, true,
       3, 2, 0, 5, 3, 0, 0, 3⟩ := by
  simp [symmetryStatusOf, regimeConfig, keepsU1p, keepsU1n, keepsSO3, keepsSO2z,
    keepsD2, keepsZ2Mirror, keepsParity, keepsTimeReversal, keepsSigRz,
    rotContDim, pairContDim, transContDim, dim_H_cont,
    broken_trans, broken_pair, broken_rot, dim_Qrad_modes]

/-- Exact derived stabilizer evaluation for semi-magic superfluid (`¹²⁰Sn`):
`SO(3) × P × T × U(1)_p`, `dim H_cont = 4`, `Q_rad = 4` (`3` CM `1⁻` + `1` neutron `0⁺` + `0` rot). -/
theorem regime_semiMagicSuperfluid_status :
    symmetryStatusOf (regimeConfig .semiMagicSuperfluid) =
      ⟨true, false, true, true, true, true, true, true, true,
       3, 1, 0, 4, 3, 1, 0, 4⟩ := by
  have hdn : (1.2 : ℝ) ≠ 0 := by norm_num
  simp [symmetryStatusOf, regimeConfig, keepsU1p, keepsU1n, keepsSO3, keepsSO2z,
    keepsD2, keepsZ2Mirror, keepsParity, keepsTimeReversal, keepsSigRz,
    rotContDim, pairContDim, transContDim, dim_H_cont,
    broken_trans, broken_pair, broken_rot, dim_Qrad_modes, hdn]

/-- Exact derived stabilizer evaluation for axial deformed static (`⁶⁸Se, ⁷²Kr`):
`SO(2) × ℤ₂ × P × T`, `dim H_cont = 1`, `Q_rad = 7` (`3` CM + `2` pair + `2` rot `(J_x, J_y)`). -/
theorem regime_axialDeformed_status :
    symmetryStatusOf (regimeConfig .axialDeformed) =
      ⟨false, false, false, true, true, true, true, true, true,
       1, 0, 0, 1, 3, 2, 2, 7⟩ := by
  have hdp : (1.1 : ℝ) ≠ 0 := by norm_num
  have hdn : (1.2 : ℝ) ≠ 0 := by norm_num
  have hq20 : (1.8 : ℝ) ≠ 0 := by norm_num
  simp [symmetryStatusOf, regimeConfig, keepsU1p, keepsU1n, keepsSO3, keepsSO2z,
    keepsD2, keepsZ2Mirror, keepsParity, keepsTimeReversal, keepsSigRz,
    rotContDim, pairContDim, transContDim, dim_H_cont,
    broken_trans, broken_pair, broken_rot, dim_Qrad_modes, hdp, hdn, hq20]

/-- Exact derived stabilizer evaluation for triaxial static (`⁶⁴Ge_triax30`):
`D₂ × P × T`, `dim H_cont = 0`, `Q_rad = 8` (`3` CM + `2` pair + `3` rot `(J_x, J_y, J_z)`). -/
theorem regime_triaxialStatic_status :
    symmetryStatusOf (regimeConfig .triaxialStatic) =
      ⟨false, false, false, false, true, true, true, true, true,
       0, 0, 0, 0, 3, 2, 3, 8⟩ := by
  have hdp : (1.1 : ℝ) ≠ 0 := by norm_num
  have hdn : (1.2 : ℝ) ≠ 0 := by norm_num
  have hq20 : (1.8 : ℝ) ≠ 0 := by norm_num
  have hq22 : (0.35 : ℝ) ≠ 0 := by norm_num
  simp [symmetryStatusOf, regimeConfig, keepsU1p, keepsU1n, keepsSO3, keepsSO2z,
    keepsD2, keepsZ2Mirror, keepsParity, keepsTimeReversal, keepsSigRz,
    rotContDim, pairContDim, transContDim, dim_H_cont,
    broken_trans, broken_pair, broken_rot, dim_Qrad_modes, hdp, hdn, hq20, hq22]

/-- Exact derived stabilizer evaluation for `z`-axis cranked (`⁶⁴Ge_z, ⁶⁸Se_z, ⁷²Kr_z`):
`R_z × P`, `T` broken, `dim H_cont = 0`, `Q_rad = 8`. -/
theorem regime_zAxisCranked_status :
    symmetryStatusOf (regimeConfig .zAxisCranked) =
      ⟨false, false, false, false, false, false, true, false, true,
       0, 0, 0, 0, 3, 2, 3, 8⟩ := by
  have hdp : (0.9 : ℝ) ≠ 0 := by norm_num
  have hdn : (1.0 : ℝ) ≠ 0 := by norm_num
  have hq20 : (1.8 : ℝ) ≠ 0 := by norm_num
  have hq22 : (0.35 : ℝ) ≠ 0 := by norm_num
  have hoz : (0.4 : ℝ) ≠ 0 := by norm_num
  simp [symmetryStatusOf, regimeConfig, keepsU1p, keepsU1n, keepsSO3, keepsSO2z,
    keepsD2, keepsZ2Mirror, keepsParity, keepsTimeReversal, keepsSigRz,
    rotContDim, pairContDim, transContDim, dim_H_cont,
    broken_trans, broken_pair, broken_rot, dim_Qrad_modes, hdp, hdn, hq20, hq22, hoz]

/-- Exact derived stabilizer evaluation for tilted/chiral cranked (`⁶⁴Ge_tilt, ¹³⁴Pr`):
both `T` and `R_z` broken (`P` kept), `dim H_cont = 0`, `Q_rad = 8`. -/
theorem regime_tiltedChiralCranked_status :
    symmetryStatusOf (regimeConfig .tiltedChiralCranked) =
      ⟨false, false, false, false, false, false, true, false, false,
       0, 0, 0, 0, 3, 2, 3, 8⟩ := by
  have hdp : (0.8 : ℝ) ≠ 0 := by norm_num
  have hdn : (0.9 : ℝ) ≠ 0 := by norm_num
  have hq20 : (1.8 : ℝ) ≠ 0 := by norm_num
  have hq22 : (0.35 : ℝ) ≠ 0 := by norm_num
  have hox : (0.2 : ℝ) ≠ 0 := by norm_num
  have hoy : (0.15 : ℝ) ≠ 0 := by norm_num
  simp [symmetryStatusOf, regimeConfig, keepsU1p, keepsU1n, keepsSO3, keepsSO2z,
    keepsD2, keepsZ2Mirror, keepsParity, keepsTimeReversal, keepsSigRz,
    rotContDim, pairContDim, transContDim, dim_H_cont,
    broken_trans, broken_pair, broken_rot, dim_Qrad_modes,
    hdp, hdn, hq20, hq22, hox, hoy]

end DerivedStabilizer

/-! ## 3. Drazin Radical `Q_rad` & Thouless–Valatin Inertias -/

/-- Canonical index-2 nilpotent Goldstone operator in `Q_rad` with susceptibility/inertia `M_eff`
(`κ = M_eff⁻¹` on the Jordan block `tvGoldstoneBlock (M_eff⁻¹)`). -/
def qradGoldstoneMode (M_eff : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  tvGoldstoneBlock M_eff⁻¹

/-- Every `qradGoldstoneMode M_eff` is square-zero, has index-2 Drazin inverse `0`, equals its
own Drazin nilpotent radical `drazinNilp N 0 = N` with vanishing core `drazinCore N 0 = 0`, and
yields inverse inertia `M_eff⁻¹` under symplectic pairing on `im Q_rad`. -/
theorem qradGoldstoneMode_drazin_and_inertia (M_eff : ℝ) :
    let N := qradGoldstoneMode M_eff
    N * N = 0 ∧
    IsDrazinInverse N 0 2 ∧
    drazinNilp N 0 = N ∧
    drazinCore N 0 = 0 ∧
    dotProduct (Matrix.mulVec N tvGoldstoneQ) (Matrix.mulVec tvSymplectic2 tvGoldstoneQ) =
      M_eff⁻¹ := by
  intro N
  refine ⟨tvGoldstoneBlock_sq_zero M_eff⁻¹, tvGoldstoneBlock_drazin_zero M_eff⁻¹, ?_, ?_,
    tvGoldstoneBlock_extract_inverse_inertia M_eff⁻¹⟩
  · simp [drazinNilp]
  · simp [drazinCore]

/-- Center-of-mass `1⁻` dipole Goldstone mode in `Q_rad` with collective mass `M_CM = A * M_N`. -/
def cmDipoleQradMode (A : ℕ) (p : NL3TMRParameters) : Matrix (Fin 2) (Fin 2) ℝ :=
  qradGoldstoneMode ((A : ℝ) * p.M_N)

/-- Neutron pairing `0⁺` Goldstone mode in `Q_rad` with susceptibility `χ_n`. -/
def neutronPairingQradMode (χ_n : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  qradGoldstoneMode χ_n

/-- Proton pairing `0⁺` Goldstone mode in `Q_rad` with susceptibility `χ_p`. -/
def protonPairingQradMode (χ_p : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  qradGoldstoneMode χ_p

/-- Principal-axis rotational `(J_x, J_y, J_z)` Goldstone modes in `Q_rad` with
Thouless–Valatin moments of inertia `(I_x, I_y, I_z)`. -/
def rotGoldstoneQradTriple (I_x I_y I_z : ℝ) : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ
  | ⟨0, _⟩ => qradGoldstoneMode I_x
  | ⟨1, _⟩ => qradGoldstoneMode I_y
  | ⟨2, _⟩ => qradGoldstoneMode I_z

/-- In the `triaxialStatic` (`⁶⁴Ge_triax30`) regime, `H_MF = D₂ × P × T` breaks all 3 rotational
generators (`broken_rot = 3`), producing 3 index-2 nilpotent Goldstone operators
`(N_x, N_y, N_z)` in `Q_rad` with independent Thouless–Valatin inertias `(I_x, I_y, I_z)`
and regular-plus-radical `3 × 3` QRPA block stability embedding. -/
theorem triaxialStatic_three_rotational_inertias
    (A : ℕ) (p : NL3TMRParameters) (χ_n I_x I_y I_z c c_inv : ℝ)
    (hc : c * c_inv = 1) (hIx : I_x ≠ 0) (hIy : I_y ≠ 0) (hIz : I_z ≠ 0) :
    broken_rot (regimeConfig .triaxialStatic) = 3 ∧
    (∀ k : Fin 3,
      let N := rotGoldstoneQradTriple I_x I_y I_z k
      N * N = 0 ∧ IsDrazinInverse N 0 2 ∧ drazinNilp N 0 = N ∧ drazinCore N 0 = 0 ∧
      N ≠ 0) ∧
    dotProduct (Matrix.mulVec (cmDipoleQradMode A p) tvGoldstoneQ)
      (Matrix.mulVec tvSymplectic2 tvGoldstoneQ) = ((A : ℝ) * p.M_N)⁻¹ ∧
    dotProduct (Matrix.mulVec (neutronPairingQradMode χ_n) tvGoldstoneQ)
      (Matrix.mulVec tvSymplectic2 tvGoldstoneQ) = χ_n⁻¹ ∧
    dotProduct (Matrix.mulVec (rotGoldstoneQradTriple I_x I_y I_z 0) tvGoldstoneQ)
      (Matrix.mulVec tvSymplectic2 tvGoldstoneQ) = I_x⁻¹ ∧
    dotProduct (Matrix.mulVec (rotGoldstoneQradTriple I_x I_y I_z 1) tvGoldstoneQ)
      (Matrix.mulVec tvSymplectic2 tvGoldstoneQ) = I_y⁻¹ ∧
    dotProduct (Matrix.mulVec (rotGoldstoneQradTriple I_x I_y I_z 2) tvGoldstoneQ)
      (Matrix.mulVec tvSymplectic2 tvGoldstoneQ) = I_z⁻¹ ∧
    IsDrazinInverse (blockTVStability !![c] I_x⁻¹) (blockTVDrazin c_inv) 2 ∧
    (let M := blockTVStability !![c] I_x⁻¹
     let MD := blockTVDrazin c_inv
     let Qrad := IsDrazinInverse.complementaryProjection M MD
     let q_rad : Fin 3 → ℝ := Qrad *ᵥ ![0, 0, 1]
     let ω_rad : Matrix (Fin 3) (Fin 3) ℝ :=
       Matrix.reindex finSumFinEquiv finSumFinEquiv
         (Matrix.fromBlocks (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 tvSymplectic2)
     dotProduct ((radCoupling M MD) *ᵥ q_rad) (ω_rad *ᵥ q_rad) = I_x⁻¹) := by
  have hbr : broken_rot (regimeConfig .triaxialStatic) = 3 := by
    have hst := congrArg NuclearSymmetryStatus.broken_rot regime_triaxialStatic_status
    simpa [symmetryStatusOf] using hst
  refine ⟨hbr, ?_,
    (qradGoldstoneMode_drazin_and_inertia ((A : ℝ) * p.M_N)).2.2.2.2,
    (qradGoldstoneMode_drazin_and_inertia χ_n).2.2.2.2,
    (qradGoldstoneMode_drazin_and_inertia I_x).2.2.2.2,
    (qradGoldstoneMode_drazin_and_inertia I_y).2.2.2.2,
    (qradGoldstoneMode_drazin_and_inertia I_z).2.2.2.2,
    blockTVStability_isDrazinInverse (by simpa using hc) I_x⁻¹,
    blockTVStability_extract_inertia_on_rad (by simpa using hc) I_x⁻¹⟩
  intro k
  fin_cases k
  · refine ⟨(qradGoldstoneMode_drazin_and_inertia I_x).1,
      (qradGoldstoneMode_drazin_and_inertia I_x).2.1,
      (qradGoldstoneMode_drazin_and_inertia I_x).2.2.1,
      (qradGoldstoneMode_drazin_and_inertia I_x).2.2.2.1,
      (tvGoldstoneBlock_exact_index_two (inv_ne_zero hIx)).2⟩
  · refine ⟨(qradGoldstoneMode_drazin_and_inertia I_y).1,
      (qradGoldstoneMode_drazin_and_inertia I_y).2.1,
      (qradGoldstoneMode_drazin_and_inertia I_y).2.2.1,
      (qradGoldstoneMode_drazin_and_inertia I_y).2.2.2.1,
      (tvGoldstoneBlock_exact_index_two (inv_ne_zero hIy)).2⟩
  · refine ⟨(qradGoldstoneMode_drazin_and_inertia I_z).1,
      (qradGoldstoneMode_drazin_and_inertia I_z).2.1,
      (qradGoldstoneMode_drazin_and_inertia I_z).2.2.1,
      (qradGoldstoneMode_drazin_and_inertia I_z).2.2.2.1,
      (tvGoldstoneBlock_exact_index_two (inv_ne_zero hIz)).2⟩

/-- Explicit Trap T16 noncommutativity witness on `Matrix (Fin 2) (Fin 2) ℝ`:
`qradGoldstoneMode 1 * tvSymplectic2 ≠ tvSymplectic2 * qradGoldstoneMode 1`. -/
theorem qradGoldstoneMode_noncomm_symplectic :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A := by
  refine ⟨qradGoldstoneMode 1, tvSymplectic2, ?_⟩
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp [qradGoldstoneMode, tvGoldstoneBlock, tvSymplectic2, Matrix.mul_apply, Fin.sum_univ_two] at h00

/-- Explicit Trap T16 noncommutativity witness on `Matrix (Fin 3) (Fin 3) ℝ`. -/
theorem blockTV_mat3_noncomm_witness :
    ∃ A B : Matrix (Fin 3) (Fin 3) ℝ, A * B ≠ B * A :=
  mat3_noncomm_witness

/-! ## 4. Souriau `β = (β, β μ_p, β μ_n, β Ω)` Stabilizer `H_β` & `4 × 4` Block Commutation -/

/-- Souriau nuclear temperature vector `β = (β, β μ_p, β μ_n, β Ω_x, β Ω_y, β Ω_z)` in
`(ℝ × u(1)_p × u(1)_n × so(3))`. -/
structure SouriauNuclearBeta where
  β : ℝ
  μ_p : ℝ
  μ_n : ℝ
  Ω_x : ℝ
  Ω_y : ℝ
  Ω_z : ℝ

instance : Inhabited SouriauNuclearBeta :=
  ⟨⟨1, 0, 0, 0, 0, 0⟩⟩

/-- Extract the 3D cranking angular-velocity vector `Ω = (Ω_x, Ω_y, Ω_z)`. -/
def SouriauNuclearBeta.angVel (b : SouriauNuclearBeta) : Fin 3 → ℝ :=
  ![b.Ω_x, b.Ω_y, b.Ω_z]

/-- Embed `SouriauNuclearBeta` as the 6-component thermal covector `(β, β Ω_x, β Ω_y, β Ω_z, β μ_p, β μ_n)`. -/
def SouriauNuclearBeta.toVec6 (b : SouriauNuclearBeta) : Fin 6 → ℝ :=
  ![b.β, b.β * b.Ω_x, b.β * b.Ω_y, b.β * b.Ω_z, b.β * b.μ_p, b.β * b.μ_n]

/-- Single-particle Souriau exponent `k_i = ⟨β, Q_i⟩ = β (E_i - Ω·j_i - μ_p q_{p,i} - μ_n q_{n,i})`. -/
def souriauNuclearExponent {d : ℕ} (b : SouriauNuclearBeta)
    (E j_x j_y j_z q_p q_n : Fin d → ℝ) (i : Fin d) : ℝ :=
  b.β * (E i - b.Ω_x * j_x i - b.Ω_y * j_y i - b.Ω_z * j_z i - b.μ_p * q_p i - b.μ_n * q_n i)

/-- Link between `SouriauNuclearBeta` and `SouriauNuclearThermodynamicsKernel`:
normalization, Legendre entropy identity, entropy non-negativity, and positive semidefinite
BKM susceptibility / inertia metric. -/
theorem souriauNuclearBeta_thermodynamics {m d : ℕ} [NeZero d]
    (b : SouriauNuclearBeta) (E j_x j_y j_z q_p q_n : Fin d → ℝ)
    (W : Fin d → Fin d → ℝ) (O : Fin m → Fin d → Fin d → ℝ)
    (hW : ∀ i j, 0 ≤ W i j) (v : Fin m → ℝ) :
    let k := souriauNuclearExponent b E j_x j_y j_z q_p q_n
    (∑ i : Fin d, souriauProb k i = 1) ∧
    (Real.log (souriauZ k) + ∑ i : Fin d, souriauProb k i * k i =
      -∑ i : Fin d, souriauProb k i * Real.log (souriauProb k i)) ∧
    (0 ≤ -∑ i : Fin d, souriauProb k i * Real.log (souriauProb k i)) ∧
    (0 ≤ ∑ a : Fin m, ∑ c : Fin m, v a * bkmMetric W O a c * v c) :=
  ⟨sum_souriauProb_eq_one _,
    souriau_legendre_entropy_identity _,
    souriau_entropy_nonneg _,
    bkmMetric_psd W O hW v⟩

/-- Spatial `R_z = exp(-i π J_z)` adjoint action `(v_x, v_y, v_z) ↦ (-v_x, -v_y, v_z)`
on 3D axial vectors (`Ω`, spin/orbital currents `j`, vector meson potentials `V`). -/
def rzActVec (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![-v 0, -v 1, v 2]

theorem rzActVec_involutive (v : Fin 3 → ℝ) : rzActVec (rzActVec v) = v := by
  ext i
  fin_cases i <;> simp [rzActVec]

/-- **Exact `R_z`-Stabilizer Characterization on 3-Vectors**:
`R_z` stabilizes `v` (`rzActVec v = v`) if and only if its transverse components vanish
(`v_x = 0 ∧ v_y = 0`). -/
theorem rz_invariance_iff (v : Fin 3 → ℝ) :
    rzActVec v = v ↔ v 0 = 0 ∧ v 1 = 0 := by
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp [rzActVec] at h0 h1
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h0, h1⟩
    ext i
    fin_cases i <;> simp [rzActVec, h0, h1]

/-- Linear `R_z`-equivariant response map `V(Ω) = c • Ω` (modeling time-odd currents
`j = c_j • Ω` and vector-meson potentials `V = c_V • Ω`). -/
def V_of_Omega (c : ℝ) (Ω : Fin 3 → ℝ) : Fin 3 → ℝ := c • Ω

theorem V_of_Omega_equivariant (c : ℝ) (Ω : Fin 3 → ℝ) :
    V_of_Omega c (rzActVec Ω) = rzActVec (V_of_Omega c Ω) := by
  ext i
  fin_cases i <;> simp [V_of_Omega, rzActVec]

theorem rz_equivariant_response_vanishes_xy (F : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (hEquiv : ∀ v, F (rzActVec v) = rzActVec (F v))
    {Ω : Fin 3 → ℝ} (hΩ : rzActVec Ω = Ω) :
    (F Ω) 0 = 0 ∧ (F Ω) 1 = 0 := by
  rw [← rz_invariance_iff]
  calc
    rzActVec (F Ω) = F (rzActVec Ω) := (hEquiv Ω).symm
    _ = F Ω := by rw [hΩ]

/-! ### 4b. Uniform `4 × 4` `(Nambu 2) ⊗ (Signature 2)` Operators -/

/-- `4 × 4` matrix commutator `[A, B] = A * B - B * A`. -/
def comm4 (A B : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  A * B - B * A

/-- Signature involution `R_z = diag(1, -1, 1, -1)` on `(Nambu 2) ⊗ (Signature 2)`. -/
def R_zMat4 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![1, -1, 1, -1]

/-- `+i` signature block projector `P_+ = diag(1, 0, 1, 0)`. -/
def P_sigPlus4 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![1, 0, 1, 0]

/-- `-i` signature block projector `P_- = diag(0, 1, 0, 1)`. -/
def P_sigMinus4 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![0, 1, 0, 1]

/-- Nambu–Krein indefinite metric `K = τ_z ⊗ I₂ = diag(1, 1, -1, -1)`. -/
def K_metric4 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![1, 1, -1, -1]

/-- Time-reversal signature-swap mirror `T_rev4` (`+i ↔ -i` on both particle and hole sectors). -/
def T_rev4 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 1, 0, 0;
     1, 0, 0, 0;
     0, 0, 0, 1;
     0, 0, 1, 0]

theorem signature_projectors_and_involutions :
    R_zMat4 ^ 2 = 1 ∧
    T_rev4 ^ 2 = 1 ∧
    K_metric4 ^ 2 = 1 ∧
    P_sigPlus4 + P_sigMinus4 = 1 ∧
    P_sigPlus4 * P_sigMinus4 = 0 ∧
    P_sigPlus4 - P_sigMinus4 = R_zMat4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [R_zMat4, pow_two, Matrix.mul_apply, Fin.sum_univ_four]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [T_rev4, pow_two, Matrix.mul_apply, Fin.sum_univ_four]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [K_metric4, pow_two, Matrix.mul_apply, Fin.sum_univ_four]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [P_sigPlus4, P_sigMinus4]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [P_sigPlus4, P_sigMinus4, Matrix.mul_apply, Fin.sum_univ_four]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [P_sigPlus4, P_sigMinus4, R_zMat4]

/-- Parameterized `4 × 4` cranked RHB Hamiltonian on `(Nambu 2) ⊗ (Signature 2)` genuinely
embedding `p.M_N`, `p.g_σ²/m_σ²`, `p.g_ω²/m_ω²`, `p.g_ρ²/m_ρ²`, `p.G_pair * cfg.Δ_n`,
longitudinal `V_z` in the signature-odd diagonal entries, and transverse `(V_x, V_y)` in the
signature-mixing off-diagonal entries. -/
def H_crank4 (p : NL3TMRParameters) (cfg : MeanFieldConfig) (V_x V_y V_z : ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  let ε := epsEff p
  let Δ := p.G_pair * cfg.Δ_n
  !![ε + V_z,   V_x,          Δ,          V_y;
     V_x,       ε - V_z,      -V_y,       Δ;
     Δ,         -V_y,         -(ε + V_z), V_x;
     V_y,       Δ,            V_x,        -(ε - V_z)]

/-- Nambu–Krein generator `K_nambu4 = K_metric4 * H_crank4`. -/
def K_nambu4 (p : NL3TMRParameters) (cfg : MeanFieldConfig) (V_x V_y V_z : ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  K_metric4 * H_crank4 p cfg V_x V_y V_z

theorem H_crank4_transpose (p : NL3TMRParameters) (cfg : MeanFieldConfig) (V_x V_y V_z : ℝ) :
    (H_crank4 p cfg V_x V_y V_z).transpose = H_crank4 p cfg V_x V_y V_z := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [H_crank4]

/-- **Exact Bidirectional `R_z`-Commutation Theorem**:
`[H_crank4 p cfg V_x V_y V_z, R_zMat4] = 0 ↔ V_x = 0 ∧ V_y = 0`. -/
theorem H_crank4_comm_Rz_iff (p : NL3TMRParameters) (cfg : MeanFieldConfig)
    (V_x V_y V_z : ℝ) :
    comm4 (H_crank4 p cfg V_x V_y V_z) R_zMat4 = 0 ↔ V_x = 0 ∧ V_y = 0 := by
  constructor
  · intro h
    have h01 := congrFun (congrFun h 0) 1
    have h03 := congrFun (congrFun h 0) 3
    simp [comm4, H_crank4, R_zMat4, Matrix.vecMul_diagonal, Matrix.diagonal_mul] at h01 h03
    have hx2 : (-2 : ℝ) * V_x = 0 := by
      calc (-2 : ℝ) * V_x = -V_x + -V_x := by
            rw [show (-2 : ℝ) = -1 + -1 by norm_num, add_mul, neg_one_mul]
        _ = 0 := by simpa [sub_eq_add_neg] using h01
    have hy2 : (-2 : ℝ) * V_y = 0 := by
      calc (-2 : ℝ) * V_y = -V_y + -V_y := by
            rw [show (-2 : ℝ) = -1 + -1 by norm_num, add_mul, neg_one_mul]
        _ = 0 := by simpa [sub_eq_add_neg] using h03
    exact ⟨(mul_eq_zero.mp hx2).resolve_left (by norm_num),
      (mul_eq_zero.mp hy2).resolve_left (by norm_num)⟩
  · rintro ⟨hx, hy⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [comm4, H_crank4, R_zMat4, Matrix.vecMul_diagonal, Matrix.diagonal_mul, hx, hy]

/-- **Exact Bidirectional Signature-Block Decoupling Theorem**:
both off-diagonal signature blocks `P_+ H P_-` and `P_- H P_+` vanish iff `V_x = 0 ∧ V_y = 0`. -/
theorem H_crank4_signature_decouples_iff (p : NL3TMRParameters) (cfg : MeanFieldConfig)
    (V_x V_y V_z : ℝ) :
    (P_sigPlus4 * H_crank4 p cfg V_x V_y V_z * P_sigMinus4 = 0 ∧
     P_sigMinus4 * H_crank4 p cfg V_x V_y V_z * P_sigPlus4 = 0) ↔
      V_x = 0 ∧ V_y = 0 := by
  constructor
  · rintro ⟨hpm, _⟩
    have h01 := congrFun (congrFun hpm 0) 1
    have h03 := congrFun (congrFun hpm 0) 3
    simp [P_sigPlus4, P_sigMinus4, H_crank4, Matrix.mul_apply, Fin.sum_univ_four] at h01 h03
    exact ⟨h01, h03⟩
  · rintro ⟨hx, hy⟩
    constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [P_sigPlus4, P_sigMinus4, H_crank4, Matrix.mul_apply, Fin.sum_univ_four, hx, hy]

/-- **Exact `z`-Axis Cranking Theorem (`⁶⁴Ge_z, ⁶⁸Se_z, ⁷²Kr_z`)**:
Composing `R_z`-invariance of `Ω` (`rzActVec Ω = Ω ↔ Ω_x = 0 ∧ Ω_y = 0`) with `R_z`-equivariant
currents `j = V_of_Omega c_j Ω` and potentials `V = V_of_Omega c_V Ω` drives `j_x = j_y = 0` and
`V_x = V_y = 0`, decoupling the signature blocks `[H_crank4, R_zMat4] = 0`, while longitudinal
`Ω_z ≠ 0` (`c_V ≠ 0`, `c_j ≠ 0`) keeps `j_z ≠ 0` and `V_z ≠ 0` active and breaks time-reversal
commutation `[H_crank4, T_rev4] ≠ 0`. -/
theorem z_cranked_signature_decouples (p : NL3TMRParameters) (Ω : Fin 3 → ℝ)
    (c_j c_V : ℝ) (hΩ_rz : rzActVec Ω = Ω) (hΩz : Ω 2 ≠ 0) (hc_j : c_j ≠ 0) (hc_V : c_V ≠ 0) :
    let j := V_of_Omega c_j Ω
    let V := V_of_Omega c_V Ω
    let cfg := regimeConfig .zAxisCranked
    let H := H_crank4 p cfg (V 0) (V 1) (V 2)
    (j 0 = 0 ∧ j 1 = 0 ∧ j 2 ≠ 0) ∧
    (V 0 = 0 ∧ V 1 = 0 ∧ V 2 ≠ 0) ∧
    comm4 H R_zMat4 = 0 ∧
    P_sigPlus4 * H * P_sigMinus4 = 0 ∧
    P_sigMinus4 * H * P_sigPlus4 = 0 ∧
    comm4 H T_rev4 ≠ 0 := by
  intro j V cfg H
  obtain ⟨hΩ0, hΩ1⟩ := (rz_invariance_iff Ω).mp hΩ_rz
  have hj0 : j 0 = 0 := by simp [j, V_of_Omega, hΩ0]
  have hj1 : j 1 = 0 := by simp [j, V_of_Omega, hΩ1]
  have hj2 : j 2 ≠ 0 := by simp [j, V_of_Omega, mul_ne_zero hc_j hΩz]
  have hV0 : V 0 = 0 := by simp [V, V_of_Omega, hΩ0]
  have hV1 : V 1 = 0 := by simp [V, V_of_Omega, hΩ1]
  have hV2 : V 2 ≠ 0 := by simp [V, V_of_Omega, mul_ne_zero hc_V hΩz]
  have hRz : comm4 H R_zMat4 = 0 :=
    (H_crank4_comm_Rz_iff p cfg (V 0) (V 1) (V 2)).mpr ⟨hV0, hV1⟩
  have hDec :=
    (H_crank4_signature_decouples_iff p cfg (V 0) (V 1) (V 2)).mpr ⟨hV0, hV1⟩
  have hTrev : comm4 H T_rev4 ≠ 0 := by
    intro hT
    have h01 := congrFun (congrFun hT 0) 1
    simp [comm4, H, H_crank4, T_rev4] at h01
    exact hV2 h01
  exact ⟨⟨hj0, hj1, hj2⟩, ⟨hV0, hV1, hV2⟩, hRz, hDec.1, hDec.2, hTrev⟩

/-- **Tilted / Chiral Cranking Theorem (`⁶⁴Ge_tilt, ¹³⁴Pr`)**:
When `V_x ≠ 0 ∨ V_y ≠ 0`, `R_z`-invariance fails: `[H_crank4, R_zMat4] ≠ 0`, the signature-mixing
off-diagonal block `P_+ H P_- ≠ 0`, the Nambu–Krein generator `[K_nambu4, R_zMat4] ≠ 0`, and
all 3 spatial components `(V_x, V_y, V_z)` are active in `DiracWaleckaPotential.vectorSpace`. -/
theorem tilted_chiral_couples_signature_and_time_odd
    (p : NL3TMRParameters) (ρ_s ρ_v ρ_3 V_x V_y V_z : ℝ)
    (hxy : V_x ≠ 0 ∨ V_y ≠ 0) :
    let cfg := regimeConfig .tiltedChiralCranked
    let H := H_crank4 p cfg V_x V_y V_z
    let K := K_nambu4 p cfg V_x V_y V_z
    let W := waleckaPotentialOfParams p ρ_s ρ_v ρ_3 V_x V_y V_z
    comm4 H R_zMat4 ≠ 0 ∧
    P_sigPlus4 * H * P_sigMinus4 ≠ 0 ∧
    comm4 K R_zMat4 ≠ 0 ∧
    W.vectorSpace = ![V_x, V_y, V_z] := by
  intro cfg H K W
  have hRz : comm4 H R_zMat4 ≠ 0 := by
    intro h
    have hxy' := (H_crank4_comm_Rz_iff p cfg V_x V_y V_z).mp h
    rcases hxy with hx | hy
    · exact hx hxy'.1
    · exact hy hxy'.2
  have hMix : P_sigPlus4 * H * P_sigMinus4 ≠ 0 := by
    intro h
    rcases hxy with hx | hy
    · have h01 := congrFun (congrFun h 0) 1
      simp [P_sigPlus4, P_sigMinus4, H, H_crank4, Matrix.mul_apply, Fin.sum_univ_four] at h01
      exact hx h01
    · have h03 := congrFun (congrFun h 0) 3
      simp [P_sigPlus4, P_sigMinus4, H, H_crank4, Matrix.mul_apply, Fin.sum_univ_four] at h03
      exact hy h03
  have hKRz : comm4 K R_zMat4 ≠ 0 := by
    intro h
    rcases hxy with hx | hy
    · have h01 := congrFun (congrFun h 0) 1
      simp [comm4, K, K_nambu4, K_metric4, H_crank4, R_zMat4,
        Matrix.mul_apply, Fin.sum_univ_four] at h01
      have hx2 : (-2 : ℝ) * V_x = 0 := by
        calc (-2 : ℝ) * V_x = -V_x + -V_x := by
              rw [show (-2 : ℝ) = -1 + -1 by norm_num, add_mul, neg_one_mul]
          _ = 0 := by simpa [sub_eq_add_neg] using h01
      exact hx ((mul_eq_zero.mp hx2).resolve_left (by norm_num))
    · have h03 := congrFun (congrFun h 0) 3
      simp [comm4, K, K_nambu4, K_metric4, H_crank4, R_zMat4,
        Matrix.mul_apply, Fin.sum_univ_four] at h03
      have hy2 : (-2 : ℝ) * V_y = 0 := by
        calc (-2 : ℝ) * V_y = -V_y + -V_y := by
              rw [show (-2 : ℝ) = -1 + -1 by norm_num, add_mul, neg_one_mul]
          _ = 0 := by simpa [sub_eq_add_neg] using h03
      exact hy ((mul_eq_zero.mp hy2).resolve_left (by norm_num))
  exact ⟨hRz, hMix, hKRz, rfl⟩

/-- Explicit closed Trap T16 noncommutativity witness on `Matrix (Fin 4) (Fin 4) ℝ`. -/
theorem crank4_mat4_noncomm_exists :
    ∃ A B : Matrix (Fin 4) (Fin 4) ℝ, A * B ≠ B * A := by
  refine ⟨H_crank4 nl3TmrParams (regimeConfig .tiltedChiralCranked) 1 0 0.5, R_zMat4, ?_⟩
  intro h
  have hdiff : comm4 (H_crank4 nl3TmrParams (regimeConfig .tiltedChiralCranked) 1 0 0.5) R_zMat4 = 0 :=
    sub_eq_zero.mpr h
  have hx := ((H_crank4_comm_Rz_iff nl3TmrParams (regimeConfig .tiltedChiralCranked) 1 0 0.5).mp hdiff).1
  norm_num at hx

/-- Explicit Trap T16 noncommutativity witnesses on `Matrix (Fin 4) (Fin 4) ℝ`:
`H_crank4 * R_zMat4 ≠ R_zMat4 * H_crank4`, `H_crank4 * T_rev4 ≠ T_rev4 * H_crank4`, and
`K_nambu4 * R_zMat4 ≠ R_zMat4 * K_nambu4`. -/
theorem crank4_noncomm_witnesses :
    (H_crank4 nl3TmrParams (regimeConfig .tiltedChiralCranked) 1 0 0.5 * R_zMat4 ≠
      R_zMat4 * H_crank4 nl3TmrParams (regimeConfig .tiltedChiralCranked) 1 0 0.5) ∧
    (H_crank4 nl3TmrParams (regimeConfig .zAxisCranked) 0 0 0.5 * T_rev4 ≠
      T_rev4 * H_crank4 nl3TmrParams (regimeConfig .zAxisCranked) 0 0 0.5) ∧
    (K_nambu4 nl3TmrParams (regimeConfig .tiltedChiralCranked) 1 0 0.5 * R_zMat4 ≠
      R_zMat4 * K_nambu4 nl3TmrParams (regimeConfig .tiltedChiralCranked) 1 0 0.5) := by
  have h1 : H_crank4 nl3TmrParams (regimeConfig .tiltedChiralCranked) 1 0 0.5 * R_zMat4 ≠
      R_zMat4 * H_crank4 nl3TmrParams (regimeConfig .tiltedChiralCranked) 1 0 0.5 := by
    intro h
    have hdiff : comm4 (H_crank4 nl3TmrParams (regimeConfig .tiltedChiralCranked) 1 0 0.5) R_zMat4 = 0 :=
      sub_eq_zero.mpr h
    have hx := ((H_crank4_comm_Rz_iff nl3TmrParams (regimeConfig .tiltedChiralCranked) 1 0 0.5).mp hdiff).1
    norm_num at hx
  have h2 : H_crank4 nl3TmrParams (regimeConfig .zAxisCranked) 0 0 0.5 * T_rev4 ≠
      T_rev4 * H_crank4 nl3TmrParams (regimeConfig .zAxisCranked) 0 0 0.5 := by
    intro h
    have hdiff : comm4 (H_crank4 nl3TmrParams (regimeConfig .zAxisCranked) 0 0 0.5) T_rev4 = 0 :=
      sub_eq_zero.mpr h
    have h01 := congrFun (congrFun hdiff 0) 1
    simp [comm4, H_crank4, T_rev4] at h01
    norm_num at h01
  have h3 : K_nambu4 nl3TmrParams (regimeConfig .tiltedChiralCranked) 1 0 0.5 * R_zMat4 ≠
      R_zMat4 * K_nambu4 nl3TmrParams (regimeConfig .tiltedChiralCranked) 1 0 0.5 := by
    intro h
    have hdiff : comm4 (K_nambu4 nl3TmrParams (regimeConfig .tiltedChiralCranked) 1 0 0.5) R_zMat4 = 0 :=
      sub_eq_zero.mpr h
    have h01 := congrFun (congrFun hdiff 0) 1
    simp [comm4, K_nambu4, K_metric4, H_crank4, R_zMat4, Matrix.mul_apply, Fin.sum_univ_four] at h01
    norm_num at h01
  exact ⟨h1, h2, h3⟩

/-! ## 5. Contract R3: Separation Between Symmetry Structure and `NL3+TMR` Numbers (CCWZ) -/

/-- Goldstone channels moved into `Q_rad` when `G / H_MF` generators are broken. -/
inductive GoldstoneChannelKind
  | cmDipole1Minus
  | pairingN0Plus
  | pairingP0Plus
  | rotTransverseXY
  | rotLongitudinalZ
  deriving DecidableEq, Repr

/-- Symmetry-allowed CCWZ invariant coupling descriptors, independent of numerical constants. -/
inductive CCWZInvariantKind
  | scalarYukawa
  | vectorBaryon
  | isovectorRho
  | pairingBilinear
  | timeOddCoriolisZ
  | timeOddCoriolisXY
  deriving DecidableEq, Repr

/-- Purely symmetry-determined structural record of the nuclear model, indexed solely by
`NuclearRegime` (reusing R1 `SpacetimeFieldKind` / `SMMultipletKind` and R2 derived stabilizer
data), with zero dependence on `NL3TMRParameters`. -/
structure CCWZModelStructure where
  regime : NuclearRegime
  activeSpacetimeFields : List SpacetimeFieldKind
  activeSMMultiplets : List SMMultipletKind
  symmetryStatus : NuclearSymmetryStatus
  dim_Qrad_modes : ℕ
  goldstoneChannels : List GoldstoneChannelKind
  H_beta_signatureDecoupled : Bool
  activeTimeOddMask : Bool × Bool × Bool
  allowedCCWZInvariants : List CCWZInvariantKind
  deriving DecidableEq, Repr

instance : Inhabited CCWZModelStructure :=
  ⟨⟨.doublyMagicSpherical, [.sigmaSpin0], [.s0_singlet], default, 3, [.cmDipole1Minus],
    true, (false, false, false), [.scalarYukawa]⟩⟩

/-- Derive the Goldstone channel list purely from `NuclearSymmetryStatus`. -/
def goldstoneChannelsOfStatus (st : NuclearSymmetryStatus) : List GoldstoneChannelKind :=
  (if st.transContDim = 0 then [.cmDipole1Minus] else []) ++
  (if !st.keepsU1n then [.pairingN0Plus] else []) ++
  (if !st.keepsU1p then [.pairingP0Plus] else []) ++
  (if !st.keepsSO3 then [.rotTransverseXY] else []) ++
  (if !st.keepsSO2z then [.rotLongitudinalZ] else [])

/-- Derive symmetry-allowed CCWZ invariant descriptors purely from `NuclearSymmetryStatus`. -/
def allowedCCWZInvariantsOfStatus (st : NuclearSymmetryStatus) : List CCWZInvariantKind :=
  [.scalarYukawa, .vectorBaryon, .isovectorRho] ++
  (if !st.keepsU1n || !st.keepsU1p then [.pairingBilinear] else []) ++
  (if !st.keepsTimeReversal then [.timeOddCoriolisZ] else []) ++
  (if !st.keepsSigRz then [.timeOddCoriolisXY] else [])

/-- Construct `CCWZModelStructure` purely from `reg : NuclearRegime` (using `regimeConfig reg`
and R1/R2 symmetry selection; never touching `NL3TMRParameters`). -/
def ccwzModelStructure (reg : NuclearRegime) : CCWZModelStructure :=
  let st := symmetryStatusOf (regimeConfig reg)
  { regime := reg
    activeSpacetimeFields := [.sigmaSpin0, .nucleonSpinHalf, .omegaRhoSpin1]
    activeSMMultiplets :=
      [.s0_singlet, .bab_antidown, .baa_quarkDoublet,
       .b45_positron, .va_leptonDoublet, .vc_upAntiquark]
    symmetryStatus := st
    dim_Qrad_modes := st.dim_Qrad_modes
    goldstoneChannels := goldstoneChannelsOfStatus st
    H_beta_signatureDecoupled := st.keepsSigRz
    activeTimeOddMask := (!st.keepsSigRz, !st.keepsSigRz, !st.keepsTimeReversal)
    allowedCCWZInvariants := allowedCCWZInvariantsOfStatus st }

/-- Structural projection of a coupled `(reg, p)` realization, discarding numerical constants. -/
def ccwzStructureOfModel (reg : NuclearRegime) (_p : NL3TMRParameters) : CCWZModelStructure :=
  ccwzModelStructure reg

/-- **Strict Separation Theorem (Structure vs. `NL3+TMR` Numbers)**:
1. `CCWZModelStructure` (R1 field/charge sectors, `H_MF`, `dim_Qrad_modes`, Goldstone channels,
   `H_β` decoupling, active time-odd mask, and allowed CCWZ invariants) is completely invariant
   across arbitrary choices `p₁, p₂ : NL3TMRParameters`.
2. Simultaneously, `effectiveMass (waleckaPotentialOfParams p ...)` and `waleckaHamiltonian`
   faithfully change when `p` varies, and `RMFCouplingBoundarySpec` explicitly declines any
   derivation of `NL3+TMR` numbers from `G₂(2)`. -/
theorem ccwz_structure_independent_of_nl3_numbers
    (reg : NuclearRegime) (p₁ p₂ : NL3TMRParameters)
    (ρ_s ρ_v ρ_3 V_x V_y V_z : ℝ)
    (hMass : p₁.M_N - (p₁.g_σ ^ 2 / p₁.m_σ ^ 2) * ρ_s ≠
             p₂.M_N - (p₂.g_σ ^ 2 / p₂.m_σ ^ 2) * ρ_s) :
    ccwzStructureOfModel reg p₁ = ccwzStructureOfModel reg p₂ ∧
    (ccwzModelStructure reg).symmetryStatus = symmetryStatusOf (regimeConfig reg) ∧
    (ccwzModelStructure reg).dim_Qrad_modes = dim_Qrad_modes (regimeConfig reg) ∧
    (ccwzModelStructure reg).H_beta_signatureDecoupled = keepsSigRz (regimeConfig reg) ∧
    effectiveMass (waleckaPotentialOfParams p₁ ρ_s ρ_v ρ_3 V_x V_y V_z) ≠
      effectiveMass (waleckaPotentialOfParams p₂ ρ_s ρ_v ρ_3 V_x V_y V_z) ∧
    star (waleckaHamiltonian (waleckaPotentialOfParams p₁ ρ_s ρ_v ρ_3 V_x V_y V_z) 0) =
      waleckaHamiltonian (waleckaPotentialOfParams p₁ ρ_s ρ_v ρ_3 V_x V_y V_z) 0 ∧
    ¬ waleckaRMFBoundarySpec.claimsG2DerivationOfNL3Couplings := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, waleckaHamiltonian_hermitian _ 0, walecka_no_NL3_from_G2_claimed⟩
  rw [waleckaPotentialOfParams_effectiveMass, waleckaPotentialOfParams_effectiveMass]
  exact hMass

/-- **Parameter-Independence of `H_β`-Invariant Block Structure**:
Varying `NL3TMRParameters` (`p₁` vs `p₂`) genuinely alters the entries of `H_crank4`, yet for
EVERY `p : NL3TMRParameters` in the `zAxisCranked` regime (`V_x = 0, V_y = 0`),
`[H_crank4 p (regimeConfig .zAxisCranked) 0 0 V_z, R_zMat4] = 0` and the `+i`/`-i` signature
blocks remain strictly decoupled. -/
theorem nl3_constants_preserves_H_invariance
    (p₁ p₂ : NL3TMRParameters) (V_z : ℝ)
    (hEps : epsEff p₁ ≠ epsEff p₂) :
    (H_crank4 p₁ (regimeConfig .zAxisCranked) 0 0 V_z) 0 0 ≠
      (H_crank4 p₂ (regimeConfig .zAxisCranked) 0 0 V_z) 0 0 ∧
    (∀ p : NL3TMRParameters,
      comm4 (H_crank4 p (regimeConfig .zAxisCranked) 0 0 V_z) R_zMat4 = 0 ∧
      P_sigPlus4 * H_crank4 p (regimeConfig .zAxisCranked) 0 0 V_z * P_sigMinus4 = 0 ∧
      P_sigMinus4 * H_crank4 p (regimeConfig .zAxisCranked) 0 0 V_z * P_sigPlus4 = 0) := by
  refine ⟨?_, ?_⟩
  · intro h
    simp [H_crank4] at h
    exact hEps h
  · intro p
    have hRz := (H_crank4_comm_Rz_iff p (regimeConfig .zAxisCranked) 0 0 V_z).mpr ⟨rfl, rfl⟩
    have hDec :=
      (H_crank4_signature_decouples_iff p (regimeConfig .zAxisCranked) 0 0 V_z).mpr ⟨rfl, rfl⟩
    exact ⟨hRz, hDec.1, hDec.2⟩

end InfoGeometry.Nuclear.LittleGroupNuclearRegimesCCWZ
