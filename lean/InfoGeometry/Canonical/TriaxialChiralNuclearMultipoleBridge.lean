/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import InfoGeometry.Nuclear.NuclearChiralPRMBridge
import InfoGeometry.Nuclear.Praseodymium134
set_option autoImplicit false

noncomputable section

open Matrix

namespace InfoGeometry.Canonical.TriaxialChiralNuclearMultipoleBridge

/-!
# Triaxial Chiral Nuclear Multipoles, 5-Graded Operators, and the S₃ Tripod Bridge

This module formalizes:
1. **Electric Quadrupole Tracelessness**:
   `E₁ + E₂ + E₃ = 0` in the Bohr–Mottelson collective model.
   At maximal triaxiality `γ = π / 6` (30°), `E₁ = 0` and `E₂ = -E₃ = -Q₀ √(3)/2`.
2. **The 5-Graded Operator Multiplet on the Triaxial Ellipsoid**:
   With orthogonal triad `P₁ + P₀ + P₂ = 1` (Long = 1, Intermediate = 0, Short = 2):
   - Diagonal quadrupole and rotor: `E_diag + A_rotor ∈ g₀`;
   - Magnetic transitions: `M₁₀ = P₁ M₁ P₀ ∈ g₊₁` and `M₀₂ = P₀ M₂ P₂ ∈ g₊₁`;
   - Commutator generates Grade +2 Plücker blade: `[M₁₀, M₀₂] = P₁ (M₁ P₀ M₂) P₂ ∈ g₊₂`;
   - Reverse contact vanishes: `M₀₂ * M₁₀ = 0`.
3. **Oriented Angular-Momentum Volume**:
   `χ = det [j₁, j₂, j₃]` is completely alternating (odd under transposition and
   invariant under cyclic permutations). Simultaneously negating all three
   arguments reverses this determinant, as under time reversal of angular
   momenta. It is not spatial parity: angular momenta are axial vectors, so
   spatial inversion leaves each angular momentum unchanged.
4. **Tripod S₃ Symmetry and the (2, 5, 8) Critical Throat**:
   `λ(2, 5, 8) = 1/2` and `κ(2, 5, 8) = 0`, collapsing the 6-element S₃ orbit
   to the 3-element critical triplet `{1/2, 2, -1}`.
-/

-- ============================================================================
-- 1. Electric Quadrupole Moments & Bohr–Mottelson Tracelessness
-- ============================================================================

/-- General electric quadrupole moments `(E₁, E₂, E₃)` parameterized by deformation `Q₀`
    and triaxial asymmetry angle `γ`:
    `E₁ = Q₀ cos(γ - 2π/3)`, `E₂ = Q₀ cos(γ - 4π/3)`, `E₃ = Q₀ cos(γ)`. -/
def bohrQuadrupole1 (Q₀ γ : ℝ) : ℝ := Q₀ * Real.cos (γ - 2 * Real.pi / 3)
def bohrQuadrupole2 (Q₀ γ : ℝ) : ℝ := Q₀ * Real.cos (γ - 4 * Real.pi / 3)
def bohrQuadrupole3 (Q₀ γ : ℝ) : ℝ := Q₀ * Real.cos γ

/-- **Theorem 1 (Bohr–Mottelson Quadrupole Tracelessness & Maximal Triaxiality Signature)**:
    1. At maximal triaxiality `γ = π / 6` (30°), the first quadrupole moment vanishes
       identically (`E₁ = 0`) while the other two are strictly opposite (`E₂ = -E₃`).
    2. Consequently, their sum vanishes identically: `E₁ + E₂ + E₃ = 0`. -/
theorem bohr_quadrupole_traceless_at_maximal_triaxiality (Q₀ : ℝ) :
    let γ := Real.pi / 6
    let E₁ := bohrQuadrupole1 Q₀ γ
    let E₂ := bohrQuadrupole2 Q₀ γ
    let E₃ := bohrQuadrupole3 Q₀ γ
    (E₁ = 0) ∧
    (E₂ = - (Q₀ * Real.cos (Real.pi / 6))) ∧
    (E₃ = Q₀ * Real.cos (Real.pi / 6)) ∧
    (E₁ + E₂ + E₃ = 0) := by
  dsimp
  have hE1 : bohrQuadrupole1 Q₀ (Real.pi / 6) = 0 := by
    unfold bohrQuadrupole1
    rw [show Real.pi / 6 - 2 * Real.pi / 3 = - (Real.pi / 2) by ring,
        Real.cos_neg, Real.cos_pi_div_two]
    ring
  have hE2 : bohrQuadrupole2 Q₀ (Real.pi / 6) = - (Q₀ * Real.cos (Real.pi / 6)) := by
    unfold bohrQuadrupole2
    rw [show Real.pi / 6 - 4 * Real.pi / 3 = - (Real.pi + Real.pi / 6) by ring,
        Real.cos_neg,
        show Real.pi + Real.pi / 6 = Real.pi / 6 + Real.pi by ring,
        Real.cos_add_pi]
    ring
  have hE3 : bohrQuadrupole3 Q₀ (Real.pi / 6) = Q₀ * Real.cos (Real.pi / 6) := by
    unfold bohrQuadrupole3; rfl
  refine ⟨hE1, hE2, hE3, ?_⟩
  rw [hE1, hE2, hE3]
  ring

-- ============================================================================
-- 2. The 5-Graded Operator Multiplet on the Triaxial Ellipsoid
-- ============================================================================

variable {B : Type*} [Ring B]

/-- An orthogonal three-idempotent decomposition `P₁ + P₀ + P₂ = 1` in `B`. -/
def OrthogonalTriad (P₁ P₀ P₂ : B) : Prop :=
  P₁ + P₀ + P₂ = 1 ∧
  P₁ * P₁ = P₁ ∧ P₀ * P₀ = P₀ ∧ P₂ * P₂ = P₂ ∧
  P₁ * P₀ = 0 ∧ P₀ * P₁ = 0 ∧
  P₁ * P₂ = 0 ∧ P₂ * P₁ = 0 ∧
  P₀ * P₂ = 0 ∧ P₂ * P₀ = 0

def lieComm (X Y : B) : B := X * Y - Y * X

/-- **Theorem 2 (Magnetic Tunneling Commutator Generates Grade +2 Plücker Blade)**:
    Let `P₁` (Long), `P₀` (Intermediate), `P₂` (Short) be an orthogonal triad.
    Let `M₁₀ = P₁ M₁ P₀` (Long ↔ Intermediate magnetic coupling) and
    `M₀₂ = P₀ M₂ P₂` (Intermediate ↔ Short magnetic coupling) be Grade +1 operators:
    1. Forward tunneling across the intermediate horizon produces the Plücker blade:
       `M₁₀ * M₀₂ = P₁ (M₁ P₀ M₂) P₂ ∈ g₊₂`.
    2. Reverse tunneling vanishes identically: `M₀₂ * M₁₀ = 0`.
    3. The Lie commutator is strictly the Grade +2 tunneling blade:
       `[M₁₀, M₀₂] = P₁ (M₁ P₀ M₂) P₂ ∈ g₊₂`.
    4. Recoil on the intermediate horizon:
       `(P₀ M₁' P₁) * (P₁ M₁ P₀) = P₀ (M₁' P₁ M₁) P₀ ∈ g₀` (recoil energy shift). -/
theorem triaxial_magnetic_tunneling_generates_plucker_blade
    {P₁ P₀ P₂ : B} (hT : OrthogonalTriad P₁ P₀ P₂) (M₁ M₂ M₁' : B) :
    (let M₁₀ := P₁ * M₁ * P₀
    let M₀₂ := P₀ * M₂ * P₂
    let M₀₁ := P₀ * M₁' * P₁
    (M₁₀ * M₀₂ = P₁ * (M₁ * P₀ * M₂) * P₂) ∧
    (M₀₂ * M₁₀ = 0) ∧
    (lieComm M₁₀ M₀₂ = P₁ * (M₁ * P₀ * M₂) * P₂) ∧
    (M₀₁ * M₁₀ = P₀ * (M₁' * P₁ * M₁) * P₀)) := by
  dsimp
  rcases hT with ⟨_, hp1_sq, hp0_sq, _, _, _, _, hp2_p1, _, _⟩
  have hFwd : (P₁ * M₁ * P₀) * (P₀ * M₂ * P₂) = P₁ * (M₁ * P₀ * M₂) * P₂ := by
    calc (P₁ * M₁ * P₀) * (P₀ * M₂ * P₂)
        = P₁ * M₁ * (P₀ * P₀) * M₂ * P₂ := by noncomm_ring
      _ = P₁ * M₁ * P₀ * M₂ * P₂ := by rw [hp0_sq]
      _ = P₁ * (M₁ * P₀ * M₂) * P₂ := by noncomm_ring
  have hRev : (P₀ * M₂ * P₂) * (P₁ * M₁ * P₀) = 0 := by
    calc (P₀ * M₂ * P₂) * (P₁ * M₁ * P₀)
        = P₀ * M₂ * (P₂ * P₁) * M₁ * P₀ := by noncomm_ring
      _ = P₀ * M₂ * 0 * M₁ * P₀ := by rw [hp2_p1]
      _ = 0 := by noncomm_ring
  have hComm : lieComm (P₁ * M₁ * P₀) (P₀ * M₂ * P₂) = P₁ * (M₁ * P₀ * M₂) * P₂ := by
    unfold lieComm
    rw [hFwd, hRev, sub_zero]
  have hRecoil : (P₀ * M₁' * P₁) * (P₁ * M₁ * P₀) = P₀ * (M₁' * P₁ * M₁) * P₀ := by
    calc (P₀ * M₁' * P₁) * (P₁ * M₁ * P₀)
        = P₀ * M₁' * (P₁ * P₁) * M₁ * P₀ := by noncomm_ring
      _ = P₀ * M₁' * P₁ * M₁ * P₀ := by rw [hp1_sq]
      _ = P₀ * (M₁' * P₁ * M₁) * P₀ := by noncomm_ring
  exact ⟨hFwd, hRev, hComm, hRecoil⟩

-- ============================================================================
-- 3. The Chiral Volume Operator (Scalar Triple Product & Parity)
-- ============================================================================

/-- The nuclear chiral volume operator `χ = det [j₁, j₂, j₃]` built from the
    three angular momentum vectors (proton, core, neutron). -/
def nuclearChiralVolume (j₁ j₂ j₃ : Fin 3 → ℝ) : ℝ :=
  (!![j₁ 0, j₁ 1, j₁ 2;
      j₂ 0, j₂ 1, j₂ 2;
      j₃ 0, j₃ 1, j₃ 2] : Matrix (Fin 3) (Fin 3) ℝ).det

/-- **Theorem 3 (Alternation of the Oriented Angular-Momentum Volume)**:
    1. **Transposition Flips Chirality**: Swapping Axis 1 and Axis 3 reverses chirality:
       `χ(j₃, j₂, j₁) = -χ(j₁, j₂, j₃)`.
    2. **Cyclic Permutation Preserves Chirality**:
       `χ(j₂, j₃, j₁) = χ(j₁, j₂, j₃)`.
    3. **Common Sign Reversal**:
       `χ(-j₁, -j₂, -j₃) = -χ(j₁, j₂, j₃)`.
    The third identity is a determinant statement for common sign reversal. For
    angular momenta this is the time-reversal transformation; it is not a
    spatial-parity law and does not by itself establish spontaneous symmetry
    breaking or the existence of partner bands. -/
theorem nuclear_chiral_volume_alternating (j₁ j₂ j₃ : Fin 3 → ℝ) :
    (nuclearChiralVolume j₃ j₂ j₁ = -nuclearChiralVolume j₁ j₂ j₃) ∧
    (nuclearChiralVolume j₂ j₃ j₁ = nuclearChiralVolume j₁ j₂ j₃) ∧
    (nuclearChiralVolume (-j₁) (-j₂) (-j₃) = -nuclearChiralVolume j₁ j₂ j₃) := by
  have hTransp : nuclearChiralVolume j₃ j₂ j₁ = -nuclearChiralVolume j₁ j₂ j₃ := by
    unfold nuclearChiralVolume
    simp [Matrix.det_fin_three]
    ring
  have hCyclic : nuclearChiralVolume j₂ j₃ j₁ = nuclearChiralVolume j₁ j₂ j₃ := by
    unfold nuclearChiralVolume
    simp [Matrix.det_fin_three]
    ring
  have hParity : nuclearChiralVolume (-j₁) (-j₂) (-j₃) = -nuclearChiralVolume j₁ j₂ j₃ := by
    unfold nuclearChiralVolume
    simp [Matrix.det_fin_three]
    ring
  exact ⟨hTransp, hCyclic, hParity⟩

/-- The determinant volume used in this module agrees with the particle-rotor
handedness carrier on its existing chiral-triad type. This lets the generic
alternation calculation reuse the particle-rotor owner's time-reversal
transformation without assigning it a spatial-parity interpretation. -/
theorem nuclear_chiral_volume_timeReversal_odd
    (T : InfoGeometry.Nuclear.ChiralPRM.ChiralAngularTriad) :
    nuclearChiralVolume T.coreR T.protonJ T.neutronJ =
      -nuclearChiralVolume
        T.invert.coreR T.invert.protonJ T.invert.neutronJ := by
  have h := T.invert_handedness
  change T.handedness = -T.invert.handedness
  linarith [h]

/-- When each angular momentum is formed as `r × p`, spatial inversion of the
underlying polar position and momentum vectors leaves the oriented chiral
volume invariant. This is the parity law for the axial-vector carrier; the
time-reversal-odd law is stated separately above. -/
theorem nuclear_chiral_volume_spatialParity_invariant
    (r₁ p₁ r₂ p₂ r₃ p₃ : Fin 3 → ℝ) :
    nuclearChiralVolume
        (InfoGeometry.Nuclear.Praseodymium134.cross_product (-r₁) (-p₁))
        (InfoGeometry.Nuclear.Praseodymium134.cross_product (-r₂) (-p₂))
        (InfoGeometry.Nuclear.Praseodymium134.cross_product (-r₃) (-p₃)) =
      nuclearChiralVolume
        (InfoGeometry.Nuclear.Praseodymium134.cross_product r₁ p₁)
        (InfoGeometry.Nuclear.Praseodymium134.cross_product r₂ p₂)
        (InfoGeometry.Nuclear.Praseodymium134.cross_product r₃ p₃) := by
  have hcp (r p : Fin 3 → ℝ) :
      InfoGeometry.Nuclear.Praseodymium134.cross_product (-r) (-p) =
        InfoGeometry.Nuclear.Praseodymium134.cross_product r p := by
    ext i
    match i with
    | ⟨0, _⟩ => simp [InfoGeometry.Nuclear.Praseodymium134.cross_product]
    | ⟨1, _⟩ => simp [InfoGeometry.Nuclear.Praseodymium134.cross_product]
    | ⟨2, _⟩ => simp [InfoGeometry.Nuclear.Praseodymium134.cross_product]
  rw [hcp, hcp, hcp]

-- ============================================================================
-- 4. Tripod S₃ Symmetry & The (2, 5, 8) Critical Throat
-- ============================================================================

def triaxialCrossRatio (I₁ I₂ I₃ : ℝ) : ℝ :=
  (I₂ - I₁) / (I₃ - I₁)

def raysAsymmetryParam (I₁ I₂ I₃ : ℝ) : ℝ :=
  (2 * I₂ - I₁ - I₃) / (I₃ - I₁)

/-- **Theorem 4 (The (2, 5, 8) Top and the S₃ Orbit Collapse)**:
    1. For `(I₁, I₂, I₃) = (2, 5, 8)`, `lam = 1/2` and `κ = 0` (maximal triaxiality).
    2. Under the 6 transformations of the S₃ Tripod group, the orbit of `lam = 1/2` collapses
       to exactly 3 symmetric values `{1/2, 2, -1}`:
       - `{lam, 1 - lam} = {1/2}` (multiplicity 2);
       - `{lam⁻¹, (1 - lam)⁻¹} = {2}` (multiplicity 2);
       - `{(lam - 1)/lam, lam/(lam - 1)} = {-1}` (multiplicity 2). -/
theorem triaxial_2_5_8_and_s3_orbit_collapse :
    let I₁ : ℝ := 2
    let I₂ : ℝ := 5
    let I₃ : ℝ := 8
    let lam := triaxialCrossRatio I₁ I₂ I₃
    let κ := raysAsymmetryParam I₁ I₂ I₃
    (lam = 1 / 2) ∧
    (κ = 0) ∧
    (1 - lam = 1 / 2) ∧
    (lam⁻¹ = 2) ∧
    ((1 - lam)⁻¹ = 2) ∧
    ((lam - 1) * lam⁻¹ = -1) ∧
    (lam / (lam - 1) = -1) := by
  dsimp
  have hlam : triaxialCrossRatio 2 5 8 = 1 / 2 := by
    unfold triaxialCrossRatio; norm_num
  have hκ : raysAsymmetryParam 2 5 8 = 0 := by
    unfold raysAsymmetryParam; norm_num
  rw [hlam, hκ]
  refine ⟨rfl, rfl, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

end InfoGeometry.Canonical.TriaxialChiralNuclearMultipoleBridge
