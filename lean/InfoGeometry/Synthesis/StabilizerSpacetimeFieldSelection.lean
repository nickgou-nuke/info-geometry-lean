/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import InfoGeometry.PureMath.WignerLittleGroupProjection
import InfoGeometry.PureMath.SplitG22WignerLittleGroups
import InfoGeometry.PureMath.GradedKillingRadicalPairing
import InfoGeometry.PureMath.G22OrbitsAndAssociativePlanes
import InfoGeometry.PureMath.G22CartanAndFiveGrading
import InfoGeometry.Canonical.OperatorPauliLubanskiMassiveWigner
import InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge

/-!
# Stabilizer Spacetime Field Selection: Wigner `SU(2)`, `E(2)`, and `g_{2(2)}` `p_1`

Formalizes how choosing the Wigner little group / spacetime stabilizer `K_p ⊂ SO^+(1,3)`
(and its split-octonion `g_{2(2)}` parabolic realization) selects the active spacetime
field representations:

1. **Massive Wigner Little Group `SU(2)` (`P² = m² > 0`)**:
   - Composes `WignerLittleGroupProjection` (`HarmonicDegree`, `wignerD0`, `wignerD1Half`,
     `wignerD1`, unitarity, Peter–Weyl Euler–Haar orthogonality, `contractionEquivSo3`,
     `so3Mat1..3`), `OperatorPauliLubanskiMassiveWigner` (spin-`1/2` Dirac nucleons `p, n`),
     and `ErlangenNuclearSpacetimeBridge.effectiveSpin_spec`.
   - Constructs explicit `1 × 1` spin-`0` (`σ` scalar meson) and `3 × 3` Hermitian spin-`1`
     (`ω, ρ` vector mesons) rest-frame Pauli–Lubanski operators, proving Hermiticity, exact
     `su(2)` closure `[W_i, W_j] = i m ∑_k ε_{ijk} W_k`, spatial sum `∑_i S_i² = 2 I_3`, and
     Minkowski rest-frame Casimir `W² = -(2 m²) I_3` (and `0` for spin-`0`).
2. **Massless Parabolic Little Group `E(2) = SO(2) ⋉ ℝ²` (`P² = 0`)**:
   - Composes `contractionZeroEquivSemiDirect`, `abelianPlaneIdeal`,
     `abelian_plane_ideal_comm_zero`, `contraction_bracket_tendsto_zero`,
     `semidirect_abelian_ideal_trace_zero`, `euc2_killing_eq`, and `OperatorPauliLubanskiLift`
     (`nullZMomentum`, `pauliLubanski_null_limit`, `pauliLubanski_nullZ_positive_helicity`,
     `pauliLubanski_nullZ_negative_helicity`).
   - Proves the **Massless Gauge-Redundancy Theorem**: the abelian translation ideal `ℝ²`
     has degenerate Killing trace and acts trivially (`0`) on physical helicity eigenspaces.
3. **`g_{2(2)}` Short-Root Parabolic `p_1` vs. 2-Step Contact `heis5`**:
   - Proves `(euc2Gen 1)² = (euc2Gen 2)² = euc2Gen 1 * euc2Gen 2 = euc2Gen 2 * euc2Gen 1 = 0`,
     annihilation of `e₁ - e₄`, exact rank `2` of `toMat7Q (euc2Gen 1)` and
     `toMat7Q (euc2Gen 2)` via explicit `2 × 2` minors and rank-2 outer-product
     factorizations, and clean separation between the 9D short-root parabolic
     `p_1 = gl_2 ⋉ n_5` (3-step `n_5`, 2D center `Z(n_5)`) and the 9D 2-step contact
     Heisenberg parabolic (`heis5`, `heisenberg_parabolic_e2_nogo`).
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Synthesis.StabilizerSpacetimeFieldSelection

open scoped BigOperators Matrix
open Matrix
open InfoGeometry.PureMath.WignerLittleGroupProjection
open InfoGeometry.PureMath.SplitG22WignerLittleGroups
open InfoGeometry.PureMath.GradedKillingRadicalPairing
open InfoGeometry.PureMath.G22OrbitsAndAssociativePlanes
open InfoGeometry.PureMath.G22CartanAndFiveGrading
open InfoGeometry.Exceptional.SplitOctonionG2FiveGrading
open InfoGeometry.Canonical.OperatorPauliLubanskiLift
open InfoGeometry.Canonical.OperatorPauliLubanskiMassiveWigner
open InfoGeometry.Canonical.OperatorZornSpinCasimirLift (spinRaise spinLower)
open InfoGeometry.Optics.CircularPolarizationSuperconnectionBridge
open InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge

/-! ## Section 1: Massive Wigner Little Group `SU(2)` (`P² = m² > 0`) -/

section MassiveWignerSU2

/-- Spin-`0` spatial generator packet `(0, 0, 0)` on `Fin 1 × Fin 1` (scalar `σ` meson). -/
def spin0Spatial (_i : Fin 3) : Matrix (Fin 1) (Fin 1) ℂ := 0

/-- Spin-`0` rest-frame Pauli–Lubanski spatial components `W_i = m S_i = 0`. -/
def massiveWSpin0 (m : ℂ) (i : Fin 3) : Matrix (Fin 1) (Fin 1) ℂ :=
  m • spin0Spatial i

/-- Spin-`0` rest-frame Pauli–Lubanski time component `W^0 = 0`. -/
def massiveWSpin0Time (_m : ℂ) : Matrix (Fin 1) (Fin 1) ℂ := 0

/-- Spin-`0` Minkowski rest-frame quadratic Casimir `W² = W_0² - ∑_i W_i²`. -/
def massiveWSpin0Sq (m : ℂ) : Matrix (Fin 1) (Fin 1) ℂ :=
  massiveWSpin0Time m * massiveWSpin0Time m -
    ∑ i : Fin 3, massiveWSpin0 m i * massiveWSpin0 m i

/-- Spin-`0` spatial generators are Hermitian. -/
theorem spin0_spatial_hermitian (i : Fin 3) :
    (spin0Spatial i)ᴴ = spin0Spatial i := by
  simp [spin0Spatial]

/-- Spin-`0` rest-frame `su(2)` commutation `[W_i, W_j] = i m ∑_k ε_{ijk} W_k`. -/
theorem massive_w_spin0_su2 (m : ℂ) (i j : Fin 3) :
    massiveWSpin0 m i * massiveWSpin0 m j - massiveWSpin0 m j * massiveWSpin0 m i =
      (Complex.I * m) • (∑ k : Fin 3, epsilon3 i j k • massiveWSpin0 m k) := by
  simp [massiveWSpin0, spin0Spatial]

/-- Spin-`0` spatial Casimir sum `∑_i S_i² = 0`. -/
theorem spin0_spatial_sum_sq :
    ∑ i : Fin 3, spin0Spatial i * spin0Spatial i = 0 := by
  simp [spin0Spatial]

/-- Spin-`0` Minkowski rest-frame Casimir `W² = 0 = -(0 * (0 + 1) * m²) • 1`. -/
theorem massive_w_spin0_sq (m : ℂ) :
    massiveWSpin0Sq m = (0 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  simp [massiveWSpin0Sq, massiveWSpin0Time, massiveWSpin0, spin0Spatial]

/-- Spin-`1` Hermitian `3 × 3` generators `S_k = i L_k` built from `so3Mat1, so3Mat2, so3Mat3`. -/
def spin1Spatial : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ
  | 0 => (Complex.I : ℂ) • (so3Mat1.1.map Complex.ofReal)
  | 1 => (Complex.I : ℂ) • (so3Mat2.1.map Complex.ofReal)
  | 2 => (Complex.I : ℂ) • (so3Mat3.1.map Complex.ofReal)

/-- Spin-`1` rest-frame Pauli–Lubanski spatial components `W_i = m S_i`. -/
def massiveWSpin1 (m : ℂ) (i : Fin 3) : Matrix (Fin 3) (Fin 3) ℂ :=
  m • spin1Spatial i

/-- Spin-`1` rest-frame Pauli–Lubanski time component `W^0 = 0`. -/
def massiveWSpin1Time (_m : ℂ) : Matrix (Fin 3) (Fin 3) ℂ := 0

/-- Spin-`1` Minkowski rest-frame quadratic Casimir `W² = W_0² - ∑_i W_i²`. -/
def massiveWSpin1Sq (m : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  massiveWSpin1Time m * massiveWSpin1Time m -
    ∑ i : Fin 3, massiveWSpin1 m i * massiveWSpin1 m i

/-- Every spin-`1` spatial generator is Hermitian: `(spin1Spatial i)ᴴ = spin1Spatial i`. -/
theorem spin1_spatial_hermitian (i : Fin 3) :
    (spin1Spatial i)ᴴ = spin1Spatial i := by
  fin_cases i <;>
    ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [spin1Spatial, so3Mat1, so3Mat2, so3Mat3, Matrix.conjTranspose_apply]

/-- Cyclic `su(2)` commutators for `spin1Spatial`: `[S_i, S_j] = i ∑_k ε_{ijk} S_k`. -/
theorem spin1_spatial_su2 (i j : Fin 3) :
    spin1Spatial i * spin1Spatial j - spin1Spatial j * spin1Spatial i =
      Complex.I • (∑ k : Fin 3, epsilon3 i j k • spin1Spatial k) := by
  fin_cases i <;> fin_cases j <;>
    ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [spin1Spatial, so3Mat1, so3Mat2, so3Mat3, epsilon3,
      Fin.sum_univ_three, Matrix.mul_apply]

/-- Full massive spin-`1` `su(2)` Pauli–Lubanski closure
`[W_i, W_j] = i m ∑_k ε_{ijk} W_k`. -/
theorem massive_w_spin1_su2 (m : ℂ) (i j : Fin 3) :
    massiveWSpin1 m i * massiveWSpin1 m j - massiveWSpin1 m j * massiveWSpin1 m i =
      (Complex.I * m) • (∑ k : Fin 3, epsilon3 i j k • massiveWSpin1 m k) := by
  have hcomm := spin1_spatial_su2 i j
  calc
    massiveWSpin1 m i * massiveWSpin1 m j - massiveWSpin1 m j * massiveWSpin1 m i
        = (m * m) • (spin1Spatial i * spin1Spatial j - spin1Spatial j * spin1Spatial i) := by
          simp only [massiveWSpin1, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_sub]
    _ = (m * m) • (Complex.I • (∑ k : Fin 3, epsilon3 i j k • spin1Spatial k)) := by
          rw [hcomm]
    _ = (Complex.I * m) • (∑ k : Fin 3, epsilon3 i j k • massiveWSpin1 m k) := by
          simp only [massiveWSpin1, Finset.smul_sum, smul_smul]
          refine Finset.sum_congr rfl fun k _ => ?_
          have hcoeff : m * m * (Complex.I * epsilon3 i j k) =
              Complex.I * m * (epsilon3 i j k * m) := by
            simp only [mul_assoc, mul_left_comm, mul_comm]
          rw [hcoeff]

/-- Spin-`1` spatial Casimir sum `∑_i (spin1Spatial i)² = +2 • 1`. -/
theorem spin1_spatial_sum_sq :
    ∑ i : Fin 3, spin1Spatial i * spin1Spatial i = (2 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [spin1Spatial, so3Mat1, so3Mat2, so3Mat3, Fin.sum_univ_three, Matrix.mul_apply] <;>
    ring_nf

/-- Spin-`1` Minkowski rest-frame Casimir `W² = W_0² - ∑_i W_i² = -(2 m²) • 1`. -/
theorem massive_w_spin1_sq (m : ℂ) :
    massiveWSpin1Sq m = (-(2 : ℂ) * m ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
  unfold massiveWSpin1Sq massiveWSpin1Time massiveWSpin1
  have hsum :
      ∑ i : Fin 3, (m • spin1Spatial i) * (m • spin1Spatial i) =
        (m ^ 2) • (∑ i : Fin 3, spin1Spatial i * spin1Spatial i) := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sq]
  rw [Matrix.zero_mul, zero_sub, hsum, spin1_spatial_sum_sq, smul_smul,
    ← neg_smul, mul_comm (m ^ 2) (2 : ℂ), ← neg_mul]

/-- Active massive spacetime field multiplets selected by `K_p = SU(2)`. -/
inductive MassiveMesonNucleonField where
  | sigmaScalar
  | diracNucleon
  | vectorMeson
  deriving DecidableEq, Repr

/-- Harmonic degree `(0, 1/2, 1)` assigned to each massive spacetime field. -/
def massiveFieldDegree : MassiveMesonNucleonField → HarmonicDegree
  | .sigmaScalar => .degZero
  | .diracNucleon => .degHalf
  | .vectorMeson => .degOne

/-- Representation dimension `2s + 1 ∈ {1, 2, 3}` of each massive spacetime field. -/
def massiveFieldDim (f : MassiveMesonNucleonField) : ℕ :=
  harmonicDegreeDim (massiveFieldDegree f)

/-- `SU(2)` Casimir eigenvalue `s(s + 1) ∈ {0, 3/4, 2}` for each massive field. -/
def massiveFieldCasimirCoeff : MassiveMesonNucleonField → ℝ
  | .sigmaScalar => 0
  | .diracNucleon => 3 / 4
  | .vectorMeson => 2

/-- Physical spin `s ∈ {0, 1/2, 1}` for each massive field. -/
def massiveFieldSpin : MassiveMesonNucleonField → ℝ
  | .sigmaScalar => 0
  | .diracNucleon => 1 / 2
  | .vectorMeson => 1

/-- Uniqueness of `effectiveSpin` across `{σ, p/n, ω/ρ}` via `effectiveSpin_spec`. -/
theorem massive_field_effective_spin_unique (f : MassiveMesonNucleonField) :
    effectiveSpin (massiveFieldCasimirCoeff f) = massiveFieldSpin f ∧
      (∀ s : ℝ, 0 ≤ s → s * (s + 1) = massiveFieldCasimirCoeff f →
        s = massiveFieldSpin f) := by
  cases f
  · have hspec := effectiveSpin_spec (lam := (0 : ℝ)) (by norm_num)
    have h0 : (0 : ℝ) = effectiveSpin 0 := hspec.2.2 0 (by norm_num) (by norm_num)
    refine ⟨h0.symm, fun s hs hse => ?_⟩
    simpa [massiveFieldSpin, ← h0] using hspec.2.2 s hs hse
  · have hspec := effectiveSpin_spec (lam := (3 / 4 : ℝ)) (by norm_num)
    have hh : (1 / 2 : ℝ) = effectiveSpin (3 / 4) := hspec.2.2 (1 / 2) (by norm_num) (by norm_num)
    refine ⟨hh.symm, fun s hs hse => ?_⟩
    simpa [massiveFieldSpin, ← hh] using hspec.2.2 s hs hse
  · have hspec := effectiveSpin_spec (lam := (2 : ℝ)) (by norm_num)
    have h1 : (1 : ℝ) = effectiveSpin 2 := hspec.2.2 1 (by norm_num) (by norm_num)
    refine ⟨h1.symm, fun s hs hse => ?_⟩
    simpa [massiveFieldSpin, ← h1] using hspec.2.2 s hs hse

/-- Unified massive Wigner `SU(2)` selection theorem composing harmonic unitarity,
Peter–Weyl orthogonality, `contractionEquivSo3`, spin-`0/1/2/1` Pauli–Lubanski algebras,
and `effectiveSpin` uniqueness. -/
theorem massive_wigner_little_group_unification (m α β γ : ℝ) (Δ : ℝ) (hΔ : Δ ≠ 0) :
    Nonempty (ParamBracketVec Δ ≃ₗ⁅ℝ⁆ LieAlgebra.Orthogonal.so (Fin 3) ℝ) ∧
      ((wignerD0 α β γ)ᴴ * wignerD0 α β γ = 1 ∧
        (wignerD1Half α β γ)ᴴ * wignerD1Half α β γ = 1 ∧
        (wignerD1 α β γ)ᴴ * wignerD1 α β γ = 1) ∧
      (∀ d₁ d₂ i₁ j₁ i₂ j₂,
        eulerHaarIntegral (fun a b c =>
          star (wignerDMatrix d₁ a b c i₁ j₁) * wignerDMatrix d₂ a b c i₂ j₂) =
          if d₁ = d₂ ∧ (i₁ : ℕ) = (i₂ : ℕ) ∧ (j₁ : ℕ) = (j₂ : ℕ) then
            (8 * (Real.pi : ℂ) ^ 2 / (harmonicDegreeDim d₁ : ℂ)) else 0) ∧
      (massiveWSpin0Sq (m : ℂ) = 0 ∧
        pauliLubanskiSq (massiveRestMomentum (m : ℂ)) = (-(3 / 4 : ℂ) * (m : ℂ) ^ 2) • 1 ∧
        massiveWSpin1Sq (m : ℂ) = (-(2 : ℂ) * (m : ℂ) ^ 2) • 1) ∧
      (∀ f : MassiveMesonNucleonField,
        effectiveSpin (massiveFieldCasimirCoeff f) = massiveFieldSpin f) := by
  refine ⟨⟨contractionEquivSo3 Δ hΔ⟩,
    ⟨wigner_d0_unitary α β γ, wigner_d1_half_unitary α β γ, wigner_d1_unitary α β γ⟩,
    peter_weyl_haar_orthogonality,
    ⟨?_, massive_pauliLubanski_sq (m : ℂ), massive_w_spin1_sq (m : ℂ)⟩,
    fun f => (massive_field_effective_spin_unique f).1⟩
  simpa using massive_w_spin0_sq (m : ℂ)

end MassiveWignerSU2

/-! ## Section 2: Massless Parabolic Little Group `E(2) = SO(2) ⋉ ℝ²` (`P² = 0`) -/

section MasslessWignerE2

/-- Longitudinal/transverse `E(2)` translation combination acting in the left-handed Weyl
representation on the future `+z` null ray `P = (E, 0, 0, E)`. -/
def nullZGaugeShiftL (E t₁ t₂ : ℂ) : InfoGeometry.Algebra.FiniteSpin.Mat2C :=
  t₁ • pauliLubanskiComponent (nullZMomentum E) 1 +
    t₂ • pauliLubanskiComponent (nullZMomentum E) 2

/-- Longitudinal/transverse `E(2)` translation combination acting in the right-handed Weyl
representation on the future `+z` null ray `P = (E, 0, 0, E)`. -/
def nullZGaugeShiftR (E t₁ t₂ : ℂ) : InfoGeometry.Algebra.FiniteSpin.Mat2C :=
  t₁ • rightPauliLubanskiComponent (nullZMomentum E) 1 +
    t₂ • rightPauliLubanskiComponent (nullZMomentum E) 2

/-- **Massless Gauge-Redundancy Theorem**:
1. The `Δ → 0` Wigner contraction yields `E(2) = ℝ² ⋊ so(2)` (`contractionZeroEquivSemiDirect`)
   with strictly abelian translation ideal `abelianPlaneIdeal`, vanishing semidirect Killing
   trace (`semidirect_abelian_ideal_trace_zero`), and `euc2_killing_eq = diag(-2, 0, 0)`.
2. For `P = nullZMomentum E`, `P² = 0` and `W² = 0`.
3. Every `E(2)` gauge translation `nullZGaugeShiftL/R E t₁ t₂` is square-zero and annihilates
   the physical helicity eigenspaces `circularPlus` / `circularMinus`, while `W^μ` acts as
   `±(1/2) P^μ` on `circularPlus` / `circularMinus`. -/
theorem massless_gauge_redundancy (E t₁ t₂ : ℂ) (x y : Fin 3 → ℝ)
    (a b : ParamBracketVec 0) (ha : a ∈ abelianPlaneIdeal) (hb : b ∈ abelianPlaneIdeal)
    (C L M N : Matrix (Fin 2) (Fin 2) ℝ) :
    Nonempty (ParamBracketVec 0 ≃ₗ⁅ℝ⁆
        AbelianPlane2 ⋊⁅rotActionOnPlane⁆ LieAlgebra.Orthogonal.so (Fin 2) ℝ) ∧
      ⁅a, b⁆ = 0 ∧
      Filter.Tendsto (fun Δ : ℝ => contractionBracket Δ x y)
        (nhds 0) (nhds (contractionBracket 0 x y)) ∧
      (Matrix.fromBlocks (0 : Matrix (Fin 2) (Fin 2) ℝ) (0 : Matrix (Fin 2) (Fin 2) ℝ) C
        (0 : Matrix (Fin 2) (Fin 2) ℝ) *
        Matrix.fromBlocks L (0 : Matrix (Fin 2) (Fin 2) ℝ) M N).trace = 0 ∧
      killingMat euc2Ad = Matrix.diagonal ![-2, 0, 0] ∧
      (massCasimir (nullZMomentum E) = 0 ∧ pauliLubanskiSq (nullZMomentum E) = 0) ∧
      (nullZGaugeShiftL E t₁ t₂ * circularPlus = 0 ∧
        nullZGaugeShiftR E t₁ t₂ * circularMinus = 0 ∧
        nullZGaugeShiftL E t₁ t₂ * nullZGaugeShiftL E t₁ t₂ = 0 ∧
        nullZGaugeShiftR E t₁ t₂ * nullZGaugeShiftR E t₁ t₂ = 0) ∧
      (∀ mu : Fin 4,
        pauliLubanskiComponent (nullZMomentum E) mu * circularPlus =
          ((2 : ℂ)⁻¹ * momentumComponent (nullZMomentum E) mu) • circularPlus ∧
        rightPauliLubanskiComponent (nullZMomentum E) mu * circularMinus =
          (-(2 : ℂ)⁻¹ * momentumComponent (nullZMomentum E) mu) • circularMinus) := by
  have hL1 : pauliLubanskiComponent (nullZMomentum E) 1 * circularPlus = 0 := by
    simpa [momentumComponent, nullZMomentum] using
      pauliLubanski_nullZ_positive_helicity E 1
  have hL2 : pauliLubanskiComponent (nullZMomentum E) 2 * circularPlus = 0 := by
    simpa [momentumComponent, nullZMomentum] using
      pauliLubanski_nullZ_positive_helicity E 2
  have hR1 : rightPauliLubanskiComponent (nullZMomentum E) 1 * circularMinus = 0 := by
    simpa [momentumComponent, nullZMomentum] using
      pauliLubanski_nullZ_negative_helicity E 1
  have hR2 : rightPauliLubanskiComponent (nullZMomentum E) 2 * circularMinus = 0 := by
    simpa [momentumComponent, nullZMomentum] using
      pauliLubanski_nullZ_negative_helicity E 2
  have hL_shift : nullZGaugeShiftL E t₁ t₂ * circularPlus = 0 := by
    simp [nullZGaugeShiftL, Matrix.add_mul, hL1, hL2]
  have hR_shift : nullZGaugeShiftR E t₁ t₂ * circularMinus = 0 := by
    simp [nullZGaugeShiftR, Matrix.add_mul, hR1, hR2]
  have hL_sq : nullZGaugeShiftL E t₁ t₂ * nullZGaugeShiftL E t₁ t₂ = 0 := by
    rcases nullZ_left_transverse_packet E with ⟨h1, h2⟩
    have hraise : spinRaise * spinRaise = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [spinRaise, sigmaPlus, InfoGeometry.Optics.ChiralLorentzOperatorLift.create,
          Matrix.mul_apply]
    have hshift : nullZGaugeShiftL E t₁ t₂ =
        (t₁ * E + t₂ * (-Complex.I * E)) • spinRaise := by
      simp [nullZGaugeShiftL, pauliLubanskiComponent, h1, h2, smul_smul, add_smul]
    rw [hshift, Matrix.smul_mul, Matrix.mul_smul, hraise, smul_zero, smul_zero]
  have hR_sq : nullZGaugeShiftR E t₁ t₂ * nullZGaugeShiftR E t₁ t₂ = 0 := by
    rcases nullZ_right_transverse_packet E with ⟨h1, h2⟩
    have hlower : spinLower * spinLower = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [spinLower, sigmaMinus, InfoGeometry.Optics.ChiralLorentzOperatorLift.annihilate,
          Matrix.mul_apply]
    have hshift : nullZGaugeShiftR E t₁ t₂ =
        (t₁ * E + t₂ * (Complex.I * E)) • spinLower := by
      simp [nullZGaugeShiftR, rightPauliLubanskiComponent, h1, h2, smul_smul, add_smul]
    rw [hshift, Matrix.smul_mul, Matrix.mul_smul, hlower, smul_zero, smul_zero]
  refine ⟨⟨contractionZeroEquivSemiDirect⟩,
    abelian_plane_ideal_comm_zero a b ha hb,
    contraction_bracket_tendsto_zero x y,
    semidirect_abelian_ideal_trace_zero C L M N,
    euc2_killing_eq,
    ⟨nullZMomentum_massCasimir E,
      pauliLubanski_null_limit (nullZMomentum E) (nullZMomentum_massCasimir E)⟩,
    ⟨hL_shift, hR_shift, hL_sq, hR_sq⟩,
    fun mu => ⟨pauliLubanski_nullZ_positive_helicity E mu,
      pauliLubanski_nullZ_negative_helicity E mu⟩⟩

end MasslessWignerE2

/-! ## Section 3: `g_{2(2)}` Parabolic `p_1` Rank-2 Square-Zero Translations vs. `heis5` -/

section G22ParabolicP1VsHeisenberg

private lemma mat7_eq_of_fin49 {R : Type*} {A B : Matrix (Fin 7) (Fin 7) R}
    (h : ∀ k : Fin 49,
      A ⟨k.val / 7, by omega⟩ ⟨k.val % 7, by omega⟩ =
      B ⟨k.val / 7, by omega⟩ ⟨k.val % 7, by omega⟩) : A = B := by
  ext r c
  have h1 := h ⟨r.val * 7 + c.val, by omega⟩
  have hr : (r.val * 7 + c.val) / 7 = r.val := by omega
  have hc : (r.val * 7 + c.val) % 7 = c.val := by omega
  simpa [Fin.ext_iff, hr, hc] using h1

/-- Exact `Mat7` nilpotency and mutual annihilation of the `E(2)` translations inside `g_{2(2)}`:
`(euc2Gen 1)² = 0`, `(euc2Gen 2)² = 0`, `euc2Gen 1 * euc2Gen 2 = 0`, `euc2Gen 2 * euc2Gen 1 = 0`. -/
theorem euc2_translations_mutual_product_zero :
    euc2Gen 1 * euc2Gen 1 = 0 ∧
      euc2Gen 2 * euc2Gen 2 = 0 ∧
      euc2Gen 1 * euc2Gen 2 = 0 ∧
      euc2Gen 2 * euc2Gen 1 = 0 := by
  refine ⟨euc2_translations_nilpotent_index_two.1,
    euc2_translations_nilpotent_index_two.2.1, ?_, ?_⟩
  · apply mat7_eq_of_fin49; decide
  · apply mat7_eq_of_fin49; decide

/-- Imaginary split-octonion vector `e₁ - e₄ = (1, 0, 0, -1, 0, 0, 0)` in `Fin 7 → ℤ`. -/
def e1SubE4 : Fin 7 → ℤ := ![1, 0, 0, -1, 0, 0, 0]

/-- Full split-octonion vector `e₁ - e₄` in `Fin 8 → ℤ`. -/
def e1SubE4Oct : Fin 8 → ℤ := fun i => octBasis 1 i - octBasis 4 i

/-- Full split-octonion vector `e₁ + e₄` in `Fin 8 → ℤ` (corresponding to `imNull0`). -/
def e1AddE4Oct : Fin 8 → ℤ := fun i => octBasis 1 i + octBasis 4 i

/-- Cayley–Dickson involution `(a, b) ↦ (a, -b)` flipping the split-quaternion imaginary half. -/
def octQuatSignFlip (x : Fin 8 → ℤ) : Fin 8 → ℤ
  | 0 => x 0
  | 1 => x 1
  | 2 => x 2
  | 3 => x 3
  | 4 => -x 4
  | 5 => -x 5
  | 6 => -x 6
  | 7 => -x 7

/-- `octQuatSignFlip` is an involution and automorphism of `splitOctMul`, preserving
`splitOctNorm` and sending `e₁ + e₄` (`imNull0`) to `e₁ - e₄`. -/
theorem oct_quat_sign_flip_relates_null_rays (x y : Fin 8 → ℤ) :
    octQuatSignFlip (octQuatSignFlip x) = x ∧
      splitOctNorm (octQuatSignFlip x) = splitOctNorm x ∧
      splitOctMul (octQuatSignFlip x) (octQuatSignFlip y) =
        octQuatSignFlip (splitOctMul x y) ∧
      octQuatSignFlip e1AddE4Oct = e1SubE4Oct ∧
      splitOctNorm e1SubE4Oct = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext i; fin_cases i <;> simp [octQuatSignFlip]
  · simp [octQuatSignFlip, splitOctNorm]
  · ext i; fin_cases i <;> simp [octQuatSignFlip, splitOctMul, quatMul] <;> ring
  · ext i; fin_cases i <;> simp [octQuatSignFlip, e1AddE4Oct, e1SubE4Oct, octBasis]
  · simp [splitOctNorm, e1SubE4Oct, octBasis]

/-- Every generator of `euc2Gen` annihilates `e₁ - e₄ = (1, 0, 0, -1, 0, 0, 0)`. -/
theorem euc2_annihilates_e1_sub_e4 (a : Fin 3) :
    euc2Gen a *ᵥ e1SubE4 = 0 ∧ applyDer7 (euc2Gen a) e1SubE4Oct = 0 := by
  constructor
  · fin_cases a <;> ext i <;> fin_cases i <;>
      simp [euc2Gen, so21Gen, e1SubE4, Matrix.mulVec, dotProduct, Fin.sum_univ_seven]
  · fin_cases a <;> ext i <;> fin_cases i <;>
      simp [applyDer7, euc2Gen, so21Gen, e1SubE4Oct, octBasis, Fin.sum_univ_seven]

/-- Left rank-2 factor `L₁ : Matrix (Fin 7) (Fin 2) ℚ` for `toMat7Q (euc2Gen 1)`. -/
def euc2T1LeftQ : Matrix (Fin 7) (Fin 2) ℚ :=
  !![1, 0;
     0, -1;
     0, -1;
     -1, 0;
     0, 0;
     0, -1;
     0, 1]

/-- Right rank-2 factor `R₁ : Matrix (Fin 2) (Fin 7) ℚ` for `toMat7Q (euc2Gen 1)`. -/
def euc2T1RightQ : Matrix (Fin 2) (Fin 7) ℚ :=
  !![0, 1, 1, 0, 0, -1, 1;
     1, 0, 0, 1, 0, 0, 0]

/-- Left rank-2 factor `L₂ : Matrix (Fin 7) (Fin 2) ℚ` for `toMat7Q (euc2Gen 2)`. -/
def euc2T2LeftQ : Matrix (Fin 7) (Fin 2) ℚ :=
  !![1, 0;
     0, -1;
     0, 1;
     -1, 0;
     0, 0;
     0, 1;
     0, 1]

/-- Right rank-2 factor `R₂ : Matrix (Fin 2) (Fin 7) ℚ` for `toMat7Q (euc2Gen 2)`. -/
def euc2T2RightQ : Matrix (Fin 2) (Fin 7) ℚ :=
  !![0, 1, -1, 0, 0, 1, 1;
     1, 0, 0, 1, 0, 0, 0]

/-- Explicit rank-2 outer-product factorization `toMat7Q (euc2Gen 1) = L₁ * R₁`. -/
theorem to_mat7_q_euc2_1_factor :
    toMat7Q (euc2Gen 1) = euc2T1LeftQ * euc2T1RightQ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [toMat7Q, euc2Gen, euc2T1LeftQ, euc2T1RightQ, Matrix.mul_apply, Fin.sum_univ_two]

/-- Explicit rank-2 outer-product factorization `toMat7Q (euc2Gen 2) = L₂ * R₂`. -/
theorem to_mat7_q_euc2_2_factor :
    toMat7Q (euc2Gen 2) = euc2T2LeftQ * euc2T2RightQ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [toMat7Q, euc2Gen, euc2T2LeftQ, euc2T2RightQ, Matrix.mul_apply, Fin.sum_univ_two]

/-- Explicit `2 × 2` nonzero minor for `toMat7Q (euc2Gen 1)` at rows `(0, 1)`, cols `(0, 1)`. -/
theorem to_mat7_q_euc2_1_minor_det_ne_zero :
    (toMat7Q (euc2Gen 1)).submatrix ![0, 1] ![0, 1] = !![0, 1; -1, 0] ∧
      ((toMat7Q (euc2Gen 1)).submatrix ![0, 1] ![0, 1]).det ≠ 0 := by
  have hsub : (toMat7Q (euc2Gen 1)).submatrix ![0, 1] ![0, 1] = !![0, 1; -1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [toMat7Q, euc2Gen]
  refine ⟨hsub, ?_⟩
  rw [hsub, Matrix.det_fin_two]
  norm_num

/-- Explicit `2 × 2` nonzero minor for `toMat7Q (euc2Gen 2)` at rows `(0, 1)`, cols `(0, 1)`. -/
theorem to_mat7_q_euc2_2_minor_det_ne_zero :
    (toMat7Q (euc2Gen 2)).submatrix ![0, 1] ![0, 1] = !![0, 1; -1, 0] ∧
      ((toMat7Q (euc2Gen 2)).submatrix ![0, 1] ![0, 1]).det ≠ 0 := by
  have hsub : (toMat7Q (euc2Gen 2)).submatrix ![0, 1] ![0, 1] = !![0, 1; -1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [toMat7Q, euc2Gen]
  refine ⟨hsub, ?_⟩
  rw [hsub, Matrix.det_fin_two]
  norm_num

private theorem rank_eq_two_of_factor_and_minor (M : Matrix (Fin 7) (Fin 7) ℚ)
    (L : Matrix (Fin 7) (Fin 2) ℚ) (R : Matrix (Fin 2) (Fin 7) ℚ)
    (hfac : M = L * R)
    (hminor : (M.submatrix ![0, 1] ![0, 1]).det ≠ 0) :
    M.rank = 2 := by
  have hle : M.rank ≤ 2 := by
    rw [hfac]
    exact (Matrix.rank_mul_le_right L R).trans (Matrix.rank_le_height R)
  have hli : LinearIndependent ℚ ![M.col 0, M.col 1] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hmul : M.submatrix ![0, 1] ![0, 1] *ᵥ c = 0 := by
      ext i
      have hi := congrFun hc (![0, 1] i)
      fin_cases i <;>
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.submatrix_apply,
          Matrix.col_apply, mul_comm] using hi
    have hc0 : c = 0 := by
      by_contra hne
      exact hminor (Matrix.exists_mulVec_eq_zero_iff.mp ⟨c, hne, hmul⟩)
    intro j
    exact congrFun hc0 j
  have hge : 2 ≤ M.rank := by
    rw [Matrix.rank_eq_finrank_span_cols]
    have hspan : Submodule.span ℚ (Set.range ![M.col 0, M.col 1]) ≤
        Submodule.span ℚ (Set.range M.col) := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      fin_cases j <;> exact Submodule.subset_span ⟨_, rfl⟩
    have hs := Submodule.finrank_mono hspan
    rw [finrank_span_eq_card hli, Fintype.card_fin] at hs
    exact hs
  exact le_antisymm hle hge

/-- Exact rank `2` of both `toMat7Q (euc2Gen 1)` and `toMat7Q (euc2Gen 2)`. -/
theorem euc2_translations_exact_rank_two :
    (toMat7Q (euc2Gen 1)).rank = 2 ∧ (toMat7Q (euc2Gen 2)).rank = 2 :=
  ⟨rank_eq_two_of_factor_and_minor (toMat7Q (euc2Gen 1)) euc2T1LeftQ euc2T1RightQ
      to_mat7_q_euc2_1_factor to_mat7_q_euc2_1_minor_det_ne_zero.2,
    rank_eq_two_of_factor_and_minor (toMat7Q (euc2Gen 2)) euc2T2LeftQ euc2T2RightQ
      to_mat7_q_euc2_2_factor to_mat7_q_euc2_2_minor_det_ne_zero.2⟩

/-- Clean separation between the two 9D parabolics of `g_{2(2)}`:
- **Short-root parabolic `p_1 = gl_2 ⋉ n_5`** (`dim = 9`, codim `5`): ray stabilizer
  `ker (evProjMap imNull0)` hosting the 3-step nilradical `n5Ad` (2D center `Z(n_5)`),
  the injective `e(2)` embedding `e2ToDer`, and the rank-2 square-zero translations
  `euc2Gen 1, euc2Gen 2` annihilating `e₁ - e₄`.
- **2-step contact Heisenberg parabolic `g_0 ⋉ (g_1 ⊕ g_2)`** (`dim = 4 + 4 + 1 = 9`):
  hosts the 2-step nilradical `heis5Ad` (1D center), and excludes `e(2)` via
  `heisenberg_parabolic_e2_nogo`. -/
theorem g22_parabolic_p1_vs_heisenberg_separation :
    (Module.finrank ℝ (LinearMap.ker (evProjMap imNull0)) = 9 ∧
      Module.finrank ℝ (LinearMap.range (evProjMap imNull0)) = 5 ∧
      LinearMap.ker (evMap imNull0.1) < LinearMap.ker (evProjMap imNull0)) ∧
      (n5Ad 3 = 0 ∧ n5Ad 4 = 0 ∧ n5Ad 0 * n5Ad 1 ≠ 0 ∧
        (∀ a b c : Fin 5, n5Ad a * n5Ad b * n5Ad c = 0) ∧
        (∀ a b : Fin 5, (n5Ad a * n5Ad b).trace = 0)) ∧
      ((∀ a : Fin 3, isSplitOctDer (euc2Gen a)) ∧
        (matComm (euc2Gen 0) (euc2Gen 1) = euc2Gen 2 ∧
          matComm (euc2Gen 0) (euc2Gen 2) = -euc2Gen 1 ∧
          matComm (euc2Gen 1) (euc2Gen 2) = 0) ∧
        (euc2Gen 1 * euc2Gen 1 = 0 ∧ euc2Gen 2 * euc2Gen 2 = 0 ∧
          euc2Gen 1 * euc2Gen 2 = 0 ∧ euc2Gen 2 * euc2Gen 1 = 0) ∧
        ((toMat7Q (euc2Gen 1)).rank = 2 ∧ (toMat7Q (euc2Gen 2)).rank = 2) ∧
        (∀ a : Fin 3, euc2Gen a *ᵥ e1SubE4 = 0) ∧
        Function.Injective e2ToDer) ∧
      ((Module.finrank ℝ (gradeSpace (-2)) = 1 ∧
          Module.finrank ℝ (gradeSpace (-1)) = 4 ∧
          Module.finrank ℝ (gradeSpace 0) = 4 ∧
          Module.finrank ℝ (gradeSpace 1) = 4 ∧
          Module.finrank ℝ (gradeSpace 2) = 1) ∧
        (heis5Ad 4 = 0 ∧ (∀ a b : Fin 5, heis5Ad a * heis5Ad b = 0)) ∧
        (¬ ∃ (R T₁ T₂ : Der),
          R ∈ gradeSpace 0 ∧
          T₁ ∈ gradeSpace 1 ⊔ gradeSpace 2 ∧
          T₂ ∈ gradeSpace 1 ⊔ gradeSpace 2 ∧
          LinearIndependent ℝ ![T₁, T₂] ∧
          ⁅R, T₁⁆ = T₂ ∧ ⁅R, T₂⁆ = -T₁ ∧ ⁅T₁, T₂⁆ = 0)) := by
  refine ⟨ev_proj_null_rank_nullity,
    ⟨n5_center_dim_two.1, n5_center_dim_two.2.1, n5_not_two_step,
      n5_three_step_nilpotent, n5_killing_zero⟩,
    ⟨euc2_are_derivations, euc2_brackets, euc2_translations_mutual_product_zero,
      euc2_translations_exact_rank_two, fun a => (euc2_annihilates_e1_sub_e4 a).1,
      e2_to_der_injective⟩,
    ⟨contact_dimensions, ⟨heis5_center_dim_one.1, heis5_two_step_nilpotent⟩,
      heisenberg_parabolic_e2_nogo⟩⟩

end G22ParabolicP1VsHeisenberg

/-! ## Section 4: Non-Commutativity Witnesses (Trap T16) -/

section NonCommutativityWitnesses

/-- Non-commutativity witness for `spin1Spatial` in `Matrix (Fin 3) (Fin 3) ℂ`. -/
theorem spin1_spatial_noncomm :
    spin1Spatial 0 * spin1Spatial 1 ≠ spin1Spatial 1 * spin1Spatial 0 := by
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M 0 1) h
  simp [spin1Spatial, so3Mat1, so3Mat2, Matrix.mul_apply, Fin.sum_univ_three,
    Complex.I_mul_I] at h01

/-- Non-commutativity witness for `Matrix (Fin 7) (Fin 7) ℚ`. -/
theorem mat7_rat_noncomm :
    ∃ A B : Matrix (Fin 7) (Fin 7) ℚ, A * B ≠ B * A := by
  refine ⟨toMat7Q (so3Gen 0), toMat7Q (so3Gen 1), ?_⟩
  intro h
  have h36 := congrArg (fun M : Matrix (Fin 7) (Fin 7) ℚ => M 3 6) h
  simp [toMat7Q, so3Gen, Matrix.mul_apply, Fin.sum_univ_seven] at h36
  norm_num at h36

/-- Aggregated T16 non-commutativity witnesses across every matrix carrier used here. -/
theorem spacetime_matrix_carriers_noncomm :
    (∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A) ∧
      (∃ A B : Matrix (Fin 3) (Fin 3) ℂ, A * B ≠ B * A) ∧
      (∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A) ∧
      (∃ A B : Matrix (Fin 3) (Fin 3) ℝ, A * B ≠ B * A) ∧
      (∃ A B : Matrix (Fin 4) (Fin 4) ℝ, A * B ≠ B * A) ∧
      (∃ A B : Matrix (Fin 5) (Fin 5) ℤ, A * B ≠ B * A) ∧
      (∃ A B : Matrix (Fin 7) (Fin 7) ℤ, A * B ≠ B * A) ∧
      (∃ A B : Matrix (Fin 7) (Fin 7) ℚ, A * B ≠ B * A) :=
  ⟨mat2_complex_noncomm,
    ⟨spin1Spatial 0, spin1Spatial 1, spin1_spatial_noncomm⟩,
    InfoGeometry.PureMath.WignerLittleGroupProjection.mat2_real_noncomm,
    mat3_real_noncomm,
    mat4_real_noncomm,
    mat5_int_noncomm,
    mat7_noncomm,
    mat7_rat_noncomm⟩

end NonCommutativityWitnesses

end InfoGeometry.Synthesis.StabilizerSpacetimeFieldSelection
