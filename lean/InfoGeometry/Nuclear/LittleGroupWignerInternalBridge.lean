/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Algebra.FiniteSpinAlgebra
import InfoGeometry.Nuclear.WignerSouriauContractionBridge
import InfoGeometry.Canonical.KleinianWittBornNullIncidence
import InfoGeometry.Lie.SplitOctonionCDDerivations
import InfoGeometry.Lie.SplitOctonionCDOrbitsAndStabilizers
import InfoGeometry.Synthesis.Cl55SuperGrassmannianKKTSynthesis
import InfoGeometry.Synthesis.GoldstoneThoulessValatinBakamjianBridge
import InfoGeometry.Canonical.Drazin
import InfoGeometry.Canonical.MoorePenroseDrazin
import Mathlib.Algebra.Lie.Killing
import Mathlib.Algebra.Lie.TraceForm
import Mathlib.Tactic

/-!
# Wigner Little Groups & Internal Stabilizers (`R1`: Field & Charge Selection)

Formalizes Contract R1 showing how choosing the little group / stabilizer `H ⊂ G` selects
the active field content, algebraic representations, and quantum numbers across:

1. **Massive Wigner `SU(2)` (`P² = m² > 0`)**:
   - Spin-`0` (`σ`, 1D trivial rep, `C₂ = 0`, `dim = 1`),
   - Spin-`1/2` (`p, n`, 2D `su(2)` rep on `Mat2C` via `FiniteSpinAlgebra`,
     `[S_i, S_j] = i ε_{ijk} S_k`, `C₂ = (3/4) • 1`, plus covariant rest-frame Pauli–Lubanski
     Casimir link via `GoldstoneThoulessValatinBakamjianBridge`),
   - Spin-`1` (`ω, ρ`, 3D `so(3)` rep on `Mat3C` via `WignerSouriauContractionBridge`,
     `C₂ = 2 • 1`),
   - Exact Casimir separation `{0, 3/4, 2}` and multiplet dimensions `{1, 2, 3}`, with
     explicit noncommutativity witnesses (`Trap T16`).

2. **Massless Wigner `E(2) = SO(2) ⋉ ℝ²` (`P² = 0, p ≠ 0`) & `g_{2(2)}` Parabolic `p₁`**:
   - Realization of `e(2) ⊂ so(3,1)` on `Mat4R` preserving `η = diag(-1,1,1,1)` and annihilating
     `p_null = ![1, 0, 0, 1]`, with `[R_z, T₁] = T₂`, `[R_z, T₂] = -T₁`, `[T₁, T₂] = 0`,
     `dim = 3`, longitudinal gauge-shift action `T_k *ᵥ ε = c • p_null`, Weyl helicity `±1/2`
     from `S_z` on `Mat2C`, and `so(3) → e(2)` Inönü–Wigner contraction limit.
   - Realization of `e(2) = so(2) ⋉ Z(n₅) ⊂ p₁ = stabLine_null` inside `Der(𝕆') = g_{2(2)}`
     with Killing form `diag(-2, 0, 0)` and rank-2 square-zero translations `T ∈ Z(n₅)`
     (`T|_{Im}^2 = 0`, `IsDrazinInverse (toImEnd T) 0 2`, `rank = 2`).

3. **Internal Stabilizer `H_int` on `Cl(5,5)_ℂ` / `Spin(10)`**:
   - 5-mode fermionic Fock space `Fock5 := (Fin 5 → Bool) → ℂ` with exact Jordan–Wigner CAR,
     `Cl(5,5)` generators `Γ₊, Γ₋`, `W = W_c ⊕ W_w` (`3 + 2`) split, `S(U(3)_c × U(2)_L)`
     factor commutation `[E_c, E_w] = 0`, `[E_c, Y] = 0`, `[E_w, Y] = 0`, chiral `16_+`
     partition into the 6 Standard Model multiplets `(1, 3, 6, 1, 2, 3)` with
     `Y ∈ {0, -2/3, 1/6, 1, -1/2, 1/3}`, all 5 SM anomaly cancellations, and
     `C₂(su(3)_c) ∈ {0, 4/3}` (`4` singlets, `12` triplets/antitriplets).

4. **Real Split `Der(𝕆') = g_{2(2)}` Norm Orbits**:
   - `g22_norm_orbit_stabilizer_trichotomy` packaging `octNorm (e₁) = +1` (`stabVec_e1`, `dim = 8`,
     `su(2,1)`), `octNorm (e₄) = -1` (`stabVec_e4`, `dim = 8`, `sl(3,ℝ)`), and
     `octNorm (e₁ + e₄) = 0` (`stabVec`, `dim = 8`, and `stabLine_null = p₁`, `dim = 9`).
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Nuclear.LittleGroupWignerInternalBridge

open scoped BigOperators Matrix Matrix.Norms.Frobenius
open Matrix
open InfoGeometry.Algebra.FiniteSpin
open InfoGeometry.Nuclear.WignerSouriauContractionBridge
open InfoGeometry.Canonical.KleinianWittBornNullIncidence
  hiding OctS
open InfoGeometry.Lie.SplitOctonionCDDerivations
open InfoGeometry.Lie.SplitOctonionCDOrbitsAndStabilizers
open InfoGeometry.Synthesis.Cl55SuperGrassmannianKKTSynthesis
open InfoGeometry.Synthesis.GoldstoneThoulessValatinBakamjianBridge
open InfoGeometry.Canonical.Drazin
open InfoGeometry.Canonical.MoorePenroseDrazin

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-! ## 0. Summary Classification Types for M2 Consumers -/

/-- Wigner little-group regime classification for spacetime fields. -/
inductive WignerLittleGroupKind
  | massiveSU2
  | masslessE2
  deriving DecidableEq, Repr

/-- Spacetime field sectors selected by the Wigner little group `K_p ⊂ SO^+(1,3)`. -/
inductive SpacetimeFieldKind
  | sigmaSpin0
  | nucleonSpinHalf
  | omegaRhoSpin1
  | photonGluonMassless
  deriving DecidableEq, Repr

/-- Structural invariants of a Wigner spin/helicity sector. -/
structure WignerSpinSector where
  littleGroup : WignerLittleGroupKind
  casimirValue : ℚ
  multipletDim : ℕ
  hasGaugeRedundancy : Bool
  deriving DecidableEq, Repr

instance : Inhabited WignerSpinSector := ⟨⟨.massiveSU2, 0, 1, false⟩⟩

/-- Exact stabilizer-selected Wigner sector data for each spacetime field kind. -/
def wignerSpinSectorOf : SpacetimeFieldKind → WignerSpinSector
  | .sigmaSpin0 => ⟨.massiveSU2, 0, 1, false⟩
  | .nucleonSpinHalf => ⟨.massiveSU2, 3 / 4, 2, false⟩
  | .omegaRhoSpin1 => ⟨.massiveSU2, 2, 3, false⟩
  | .photonGluonMassless => ⟨.masslessE2, 0, 2, true⟩

/-- The 6 Standard Model Weyl multiplets in the chiral `16_+` of `Spin(10)` under
`S(U(3)_c × U(2)_L)`. -/
inductive SMMultipletKind
  | s0_singlet
  | bab_antidown
  | baa_quarkDoublet
  | b45_positron
  | va_leptonDoublet
  | vc_upAntiquark
  deriving DecidableEq, Repr

/-- Quantum-number specification `(n_c, n_w, dim, Y, C₂(su(3)_c))` of each `16_+` multiplet. -/
structure SMMultipletSpec where
  nc : ℕ
  nw : ℕ
  dim : ℕ
  hypercharge : ℚ
  casimirSU3 : ℚ
  deriving DecidableEq, Repr

instance : Inhabited SMMultipletSpec := ⟨⟨0, 0, 1, 0, 0⟩⟩

/-- Exact `S(U(3)_c × U(2)_L)` multiplet quantum numbers on `16_+`. -/
def smMultipletSpecOf : SMMultipletKind → SMMultipletSpec
  | .s0_singlet => ⟨0, 0, 1, 0, 0⟩
  | .bab_antidown => ⟨2, 0, 3, -2 / 3, 4 / 3⟩
  | .baa_quarkDoublet => ⟨1, 1, 6, 1 / 6, 4 / 3⟩
  | .b45_positron => ⟨0, 2, 1, 1, 0⟩
  | .va_leptonDoublet => ⟨3, 1, 2, -1 / 2, 0⟩
  | .vc_upAntiquark => ⟨2, 2, 3, 1 / 3, 4 / 3⟩

/-- Internal stabilizer / orbit kinds across `Der(𝕆') = g_{2(2)}` and `Spin(10)`. -/
inductive InternalOrbitKind
  | g22PositiveNorm
  | g22NegativeNorm
  | g22NullVector
  | g22NullLineP1
  | spin10StandardModel
  deriving DecidableEq, Repr

/-- Ambient dimension, stabilizer dimension, and orbit codimension for internal orbits. -/
structure InternalOrbitSpec where
  ambientDim : ℕ
  stabilizerDim : ℕ
  orbitDim : ℕ
  deriving DecidableEq, Repr

instance : Inhabited InternalOrbitSpec := ⟨⟨14, 8, 6⟩⟩

/-- Exact orbit-stabilizer dimension data for internal little groups. -/
def internalOrbitSpecOf : InternalOrbitKind → InternalOrbitSpec
  | .g22PositiveNorm => ⟨14, 8, 6⟩
  | .g22NegativeNorm => ⟨14, 8, 6⟩
  | .g22NullVector => ⟨14, 8, 6⟩
  | .g22NullLineP1 => ⟨14, 9, 5⟩
  | .spin10StandardModel => ⟨45, 12, 33⟩

/-! ## 1. Massive Wigner `SU(2)` (`P² = m² > 0`): Spin-`0`, Spin-`1/2`, and Spin-`1` -/

/-- Spin-`0` (`σ` meson) 1D trivial `su(2)` generators on `Matrix (Fin 1) (Fin 1) ℂ`. -/
def spin0S (_ : Fin 3) : Matrix (Fin 1) (Fin 1) ℂ := 0

/-- Spin-`0` quadratic Casimir `C₂(0) = 0`. -/
def spin0Casimir : Matrix (Fin 1) (Fin 1) ℂ :=
  spin0S 0 ^ 2 + spin0S 1 ^ 2 + spin0S 2 ^ 2

theorem spin0_comm (i j : Fin 3) :
    spin0S i * spin0S j - spin0S j * spin0S i = 0 := by
  simp [spin0S]

theorem spin0_casimir_eq : spin0Casimir = (0 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  simp [spin0Casimir, spin0S]

/-- Spin-`1/2` (`p, n` nucleons) `su(2)` generator `S_x = (J_+ + J_-)/2` on `Mat2C`. -/
def spinHalfSx : Mat2C := (1 / 2 : ℂ) • (J_plus + J_minus)

/-- Spin-`1/2` `su(2)` generator `S_y = -i (J_+ - J_-)/2 = (J_+ - J_-)/(2i)` on `Mat2C`. -/
def spinHalfSy : Mat2C := (-(Complex.I / 2)) • (J_plus - J_minus)

/-- Spin-`1/2` `su(2)` generator `S_z = J_0` on `Mat2C`. -/
def spinHalfSz : Mat2C := J_zero

/-- Spin-`1/2` quadratic Casimir `S_x² + S_y² + S_z²`. -/
def spinHalfCasimir : Mat2C :=
  spinHalfSx ^ 2 + spinHalfSy ^ 2 + spinHalfSz ^ 2

/-- Spin-`1/2` commutator `[S_x, S_y] = i S_z` on `Mat2C`. -/
theorem spinHalf_comm_xy :
    comm spinHalfSx spinHalfSy = Complex.I • spinHalfSz := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Algebra.FiniteSpin.comm, spinHalfSx, spinHalfSy, spinHalfSz, J_plus, J_minus, J_zero]
  all_goals ring_nf

/-- Spin-`1/2` commutator `[S_y, S_z] = i S_x` on `Mat2C`. -/
theorem spinHalf_comm_yz :
    comm spinHalfSy spinHalfSz = Complex.I • spinHalfSx := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Algebra.FiniteSpin.comm, spinHalfSx, spinHalfSy, spinHalfSz, J_plus, J_minus, J_zero]
  all_goals ring_nf

/-- Spin-`1/2` commutator `[S_z, S_x] = i S_y` on `Mat2C`. -/
theorem spinHalf_comm_zx :
    comm spinHalfSz spinHalfSx = Complex.I • spinHalfSy := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Algebra.FiniteSpin.comm, spinHalfSx, spinHalfSy, spinHalfSz, J_plus, J_minus, J_zero] <;>
    ring_nf <;>
    norm_num [Complex.I_sq]

/-- Explicit Trap T16 noncommutativity witness on `Mat2C`: `S_x S_y ≠ S_y S_x`. -/
theorem spinHalf_noncomm_xy : spinHalfSx * spinHalfSy ≠ spinHalfSy * spinHalfSx := by
  intro h
  have hcomm : comm spinHalfSx spinHalfSy = 0 := sub_eq_zero.mpr h
  rw [spinHalf_comm_xy] at hcomm
  have h00 := congrFun (congrFun hcomm 0) 0
  simp [spinHalfSz, J_zero] at h00

/-- Spin-`1/2` Casimir identity `S_x² + S_y² + S_z² = (3/4) • 1`. -/
theorem spinHalf_casimir_eq :
    spinHalfCasimir = (3 / 4 : ℂ) • (1 : Mat2C) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spinHalfCasimir, spinHalfSx, spinHalfSy, spinHalfSz, J_plus, J_minus, J_zero, pow_two]
  all_goals ring_nf
  all_goals norm_num [Complex.I_sq]

/-- Spin-`1` (`ω, ρ` vector mesons) Casimir `L_x² + L_y² + L_z²` on `Mat3C`. -/
def spin1Casimir : Mat3C :=
  so3Lx ^ 2 + so3Ly ^ 2 + so3Lz ^ 2

/-- Spin-`1` Casimir identity `L_x² + L_y² + L_z² = 2 • 1`. -/
theorem spin1_casimir_eq :
    spin1Casimir = (2 : ℂ) • (1 : Mat3C) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spin1Casimir, so3Lx, so3Ly, so3Lz, pow_two]
  all_goals norm_num

/-- Covariant rest-frame Pauli–Lubanski link for massive spin sectors `{0, 3/4, 2}`:
combining `GoldstoneThoulessValatinBakamjianBridge.bakamjianThomas_covariant_casimirs` with
`WignerSouriauContractionBridge.pauli_lubanski_casimir_ratio`. -/
theorem massive_covariant_pauli_lubanski_casimirs
    (M : ℝ) (hM : 0 < M) (P j : Fin 3 → ℝ) (J_sq : ℝ)
    (hJ : btSpinSquared j = J_sq) :
    btEnergy M P ^ 2 - btMomentumSquared P = M ^ 2 ∧
    btPauliLubanskiTime P j ^ 2 -
      (∑ i : Fin 3, (btPauliLubanskiSpace M P j i) ^ 2) = -(M ^ 2 * J_sq) ∧
    poincareCasimir2 ⟨M, 1⟩ ⟨j 0, j 1, j 2⟩ / poincareCasimir1 ⟨M, 1⟩ ⟨j 0, j 1, j 2⟩ =
      J_sq := by
  obtain ⟨hShell, _, hWsq⟩ := bakamjianThomas_covariant_casimirs M hM P j
  refine ⟨hShell, ?_, ?_⟩
  · simpa [hJ] using hWsq
  · apply pauli_lubanski_casimir_ratio ⟨M, 1⟩ ⟨j 0, j 1, j 2⟩ J_sq (by simpa using ne_of_gt hM)
    have hSum : j 0 ^ 2 + j 1 ^ 2 + j 2 ^ 2 = btSpinSquared j := by
      simp [btSpinSquared, Fin.sum_univ_three]
    rw [hSum, hJ]

/-- Exact Casimir separation `{0, 3/4, 2}`, multiplet dimensions `{1, 2, 3}`, and
noncommutativity witnesses across spin-`0`, spin-`1/2`, and spin-`1`. -/
theorem massive_wigner_casimir_and_dim_separation :
    spin0Casimir = (0 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) ∧
    spinHalfCasimir = (3 / 4 : ℂ) • (1 : Mat2C) ∧
    spin1Casimir = (2 : ℂ) • (1 : Mat3C) ∧
    ((0 : ℂ) ≠ 3 / 4 ∧ (3 / 4 : ℂ) ≠ 2 ∧ (0 : ℂ) ≠ 2) ∧
    wignerCharacterSum 0 0 = 1 ∧
    wignerCharacterSum 1 0 = 3 ∧
    (wignerSpinSectorOf .sigmaSpin0).multipletDim = 1 ∧
    (wignerSpinSectorOf .nucleonSpinHalf).multipletDim = 2 ∧
    (wignerSpinSectorOf .omegaRhoSpin1).multipletDim = 3 ∧
    spinHalfSx * spinHalfSy ≠ spinHalfSy * spinHalfSx ∧
    so3Lx * so3Ly ≠ so3Ly * so3Lx := by
  refine ⟨spin0_casimir_eq, spinHalf_casimir_eq, spin1_casimir_eq, ?_,
    by simpa using wigner_character_zero 0,
    by have h := wigner_character_zero 1; norm_num at h; exact h,
    rfl, rfl, rfl, spinHalf_noncomm_xy, so3_noncomm_xy⟩
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-! ## 2. Massless Wigner `E(2) = SO(2) ⋉ ℝ²` in `so(3,1)` and `g_{2(2)}` `p₁` -/

/-- Minkowski metric `η = diag(-1, 1, 1, 1)` on `ℝ⁴`. -/
def minkowskiEta4 : Mat4R := Matrix.diagonal ![-1, 1, 1, 1]

/-- Standard massless null momentum `p_null = (1, 0, 0, 1)`. -/
def pNull4 : Fin 4 → ℝ := ![1, 0, 0, 1]

/-- Transverse polarization basis vectors `ε₁ = e₁, ε₂ = e₂` orthogonal to `p_null`. -/
def epsPol1 : Fin 4 → ℝ := ![0, 1, 0, 0]
def epsPol2 : Fin 4 → ℝ := ![0, 0, 1, 0]

/-- `p_null` is nonzero and strictly lightlike (`η(p_null, p_null) = 0`). -/
theorem pNull4_lightlike_nonzero :
    pNull4 ≠ 0 ∧ dotProduct pNull4 (minkowskiEta4.mulVec pNull4) = 0 := by
  refine ⟨?_, ?_⟩
  · intro h
    have h0 := congrFun h 0
    simp [pNull4] at h0
  · simp [pNull4, minkowskiEta4, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- Little-group rotation generator `R_z ∈ e(2) ⊂ so(3,1)` on `Mat4R`. -/
def e2_Rz4 : Mat4R :=
  !![0,  0,  0, 0;
     0,  0, -1, 0;
     0,  1,  0, 0;
     0,  0,  0, 0]

/-- Little-group null-translation generator `T₁ ∈ e(2) ⊂ so(3,1)` on `Mat4R`. -/
def e2_T14 : Mat4R :=
  !![0, 1, 0,  0;
     1, 0, 0, -1;
     0, 0, 0,  0;
     0, 1, 0,  0]

/-- Little-group null-translation generator `T₂ ∈ e(2) ⊂ so(3,1)` on `Mat4R`. -/
def e2_T24 : Mat4R :=
  !![0, 0, 1,  0;
     0, 0, 0,  0;
     1, 0, 0, -1;
     0, 0, 1,  0]

/-- Predicate characterizing Lorentz generators `A ∈ so(3,1)` stabilizing `p_null`:
`Aᵀ η + η A = 0` and `A *ᵥ p_null = 0`. -/
def IsMasslessLittleGroupGen4 (A : Mat4R) : Prop :=
  Aᵀ * minkowskiEta4 + minkowskiEta4 * A = 0 ∧ A.mulVec pNull4 = 0

theorem e2_Rz4_mem_littleGroup : IsMasslessLittleGroupGen4 e2_Rz4 := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [e2_Rz4, minkowskiEta4, Matrix.mul_apply, Fin.sum_univ_four]
  · ext i
    fin_cases i <;> simp [e2_Rz4, pNull4, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

theorem e2_T14_mem_littleGroup : IsMasslessLittleGroupGen4 e2_T14 := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [e2_T14, minkowskiEta4, Matrix.mul_apply, Fin.sum_univ_four]
  · ext i
    fin_cases i <;> simp [e2_T14, pNull4, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

theorem e2_T24_mem_littleGroup : IsMasslessLittleGroupGen4 e2_T24 := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [e2_T24, minkowskiEta4, Matrix.mul_apply, Fin.sum_univ_four]
  · ext i
    fin_cases i <;> simp [e2_T24, pNull4, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- Exact `e(2)` Lie bracket `[R_z, T₁] = T₂` in `so(3,1)`. -/
theorem e2_4_bracket_Rz_T1 :
    e2_Rz4 * e2_T14 - e2_T14 * e2_Rz4 = e2_T24 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [e2_Rz4, e2_T14, e2_T24]

/-- Exact `e(2)` Lie bracket `[R_z, T₂] = -T₁` in `so(3,1)`. -/
theorem e2_4_bracket_Rz_T2 :
    e2_Rz4 * e2_T24 - e2_T24 * e2_Rz4 = -e2_T14 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [e2_Rz4, e2_T14, e2_T24]

/-- Exact `e(2)` Lie bracket `[T₁, T₂] = 0` in `so(3,1)`. -/
theorem e2_4_bracket_T1_T2 :
    e2_T14 * e2_T24 - e2_T24 * e2_T14 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [e2_T14, e2_T24]

/-- Explicit noncommutativity witness on `Mat4R`: `R_z T₁ ≠ T₁ R_z`. -/
theorem e2_4_noncomm_Rz_T1 : e2_Rz4 * e2_T14 ≠ e2_T14 * e2_Rz4 := by
  intro h
  have hdiff : e2_Rz4 * e2_T14 - e2_T14 * e2_Rz4 = 0 := sub_eq_zero.mpr h
  rw [e2_4_bracket_Rz_T1] at hdiff
  have h02 := congrFun (congrFun hdiff 0) 2
  simp [e2_T24] at h02

/-- Linear independence of `(R_z, T₁, T₂)` in `Mat4R` (`dim = 3`). -/
theorem e2_4_linearIndependent :
    LinearIndependent ℝ (fun i : Fin 3 =>
      match i.val with | 0 => e2_Rz4 | 1 => e2_T14 | _ => e2_T24) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h21 := congrFun (congrFun hc 2) 1
  have h01 := congrFun (congrFun hc 0) 1
  have h02 := congrFun (congrFun hc 0) 2
  simp [Fin.sum_univ_three, e2_Rz4, e2_T14, e2_T24] at h21 h01 h02
  fin_cases i <;> assumption

/-- Dimension `3` of the `e(2)` subalgebra spanned by `(R_z, T₁, T₂)` inside `Mat4R`. -/
theorem finrank_e2_4_span :
    Module.finrank ℝ (Submodule.span ℝ ({e2_Rz4, e2_T14, e2_T24} : Set Mat4R)) = 3 := by
  have hEq : ({e2_Rz4, e2_T14, e2_T24} : Set Mat4R) =
      Set.range (fun i : Fin 3 => match i.val with | 0 => e2_Rz4 | 1 => e2_T14 | _ => e2_T24) := by
    ext M
    simp [Fin.exists_fin_succ, eq_comm]
  rw [hEq, finrank_span_eq_card e2_4_linearIndependent, Fintype.card_fin]

/-- Longitudinal gauge-shift action of the `E(2)` translations `T₁, T₂` on transverse
polarizations `ε₁, ε₂`: `T_k *ᵥ ε = c • p_null` (vanishing transverse polarization shift). -/
theorem e2_4_gauge_shift_action (a b c₁ c₂ : ℝ) :
    (a • e2_T14 + b • e2_T24).mulVec (c₁ • epsPol1 + c₂ • epsPol2) =
      (a * c₁ + b * c₂) • pNull4 := by
  ext i
  fin_cases i <;>
    simp [e2_T14, e2_T24, epsPol1, epsPol2, pNull4, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four]

/-- Weyl helicity `±1/2` eigenvalues of `S_z = J_zero` on `Mat2C`. -/
theorem weyl_helicity_plus_minus_half :
    spinHalfSz.mulVec ![1, 0] = (1 / 2 : ℂ) • ![1, 0] ∧
    spinHalfSz.mulVec ![0, 1] = (-1 / 2 : ℂ) • ![0, 1] ∧
    (1 / 2 : ℂ) ≠ (-1 / 2 : ℂ) := by
  refine ⟨?_, ?_, by norm_num⟩
  · ext i; fin_cases i <;> simp [spinHalfSz, J_zero, Matrix.mulVec, dotProduct]
  · ext i; fin_cases i <;> simp [spinHalfSz, J_zero, Matrix.mulVec, dotProduct]; norm_num

/-- Inönü–Wigner `so(3) → e(2)` contraction bridge re-exporting `WignerSouriauContractionBridge`. -/
theorem so3_to_e2_contraction_bridge (Δ : ℝ) :
    (e2Px Δ * e2Py Δ - e2Py Δ * e2Px Δ = (Complex.I * ((Δ ^ 2 : ℝ) : ℂ)) • so3Lz) ∧
    (so3Lz * e2Px Δ - e2Px Δ * so3Lz = Complex.I • e2Py Δ) ∧
    (so3Lz * e2Py Δ - e2Py Δ * so3Lz = (-Complex.I) • e2Px Δ) ∧
    Filter.Tendsto (fun δ : ℝ => ‖e2Px δ * e2Py δ - e2Py δ * e2Px δ‖) (nhds 0) (nhds 0) :=
  ⟨e2_comm_px_py_eq_lz Δ, e2_comm_lz_px Δ, e2_comm_lz_py Δ, e2_comm_px_py_tendsto_zero⟩

/-! ### 2b. `g_{2(2)}` Parabolic `p₁` and `e(2) = so(2) ⋉ Z(n₅)` in `Der(𝕆')` -/

private def basisProdIdxG2 (i j : Fin 8) : Fin 8 :=
  ⟨(i.val ^^^ j.val) % 8, Nat.mod_lt _ (by decide)⟩

private def basisProdSignG2 (i j : Fin 8) : ℤ :=
  match i.val with
  | 0 => 1
  | 1 => match j.val with | 1 => -1 | 3 => -1 | 5 => -1 | 6 => -1 | _ => 1
  | 2 => match j.val with | 1 => -1 | 2 => -1 | 6 => -1 | 7 => -1 | _ => 1
  | 3 => match j.val with | 2 => -1 | 3 => -1 | 5 => -1 | 7 => -1 | _ => 1
  | 4 => match j.val with | 1 => -1 | 2 => -1 | 3 => -1 | 5 => -1 | 6 => -1 | 7 => -1 | _ => 1
  | 5 => match j.val with | 2 => -1 | 7 => -1 | _ => 1
  | 6 => match j.val with | 3 => -1 | 5 => -1 | _ => 1
  | _ => match j.val with | 1 => -1 | 6 => -1 | _ => 1

private def leibnizFastG2 (M : Fin 8 → Fin 8 → ℤ) (i j k : Fin 8) : ℤ :=
  basisProdSignG2 i j * M k (basisProdIdxG2 i j) -
    basisProdSignG2 (basisProdIdxG2 k j) j * M (basisProdIdxG2 k j) i -
    basisProdSignG2 i (basisProdIdxG2 i k) * M (basisProdIdxG2 i k) j

private lemma octS_sum_basisG2 (v : OctS) : v = ∑ r : Fin 8, v r • octBasis r := by
  ext c
  simp [octBasis, Finset.sum_apply, Pi.single_apply]

private lemma octMul_single_singleG2 (i j : Fin 8) :
    octMul (octBasis i) (octBasis j) =
      ((basisProdSignG2 i j : ℤ) : ℝ) • octBasis (basisProdIdxG2 i j) := by
  have hInt : ∀ a b c : Fin 8,
      octMul (Pi.single a (1 : ℤ)) (Pi.single b (1 : ℤ)) c =
        if c = basisProdIdxG2 a b then basisProdSignG2 a b else 0 := by
    decide
  ext k
  have hk := congrArg (Int.cast (R := ℝ)) (hInt i j k)
  have hCast :
      octMul (octBasis i) (octBasis j) k =
        ((octMul (Pi.single i (1 : ℤ)) (Pi.single j (1 : ℤ)) k : ℤ) : ℝ) := by
    fin_cases k <;> simp [octMul, octBasis, Pi.single_apply]
  rw [hCast, hk]
  simp [octBasis, Pi.single_apply]

private lemma octMul_vec_singleG2 (v : OctS) (j k : Fin 8) :
    octMul v (octBasis j) k =
      ((basisProdSignG2 (basisProdIdxG2 k j) j : ℤ) : ℝ) * v (basisProdIdxG2 k j) := by
  have hv : v = ∑ r : Fin 8, v r • octBasis r := octS_sum_basisG2 v
  conv_lhs => rw [hv, octMul_sum_left]
  simp_rw [smul_octMul, octMul_single_singleG2, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    octBasis, Pi.single_apply]
  have hUnique : ∀ a b c : Fin 8, basisProdIdxG2 a b = c ↔ a = basisProdIdxG2 c b := by
    decide
  rw [Finset.sum_eq_single (basisProdIdxG2 k j)]
  · have hSelf := (hUnique (basisProdIdxG2 k j) j k).mpr rfl
    simp [hSelf, mul_comm]
  · intro r _ hr
    have hne : k ≠ basisProdIdxG2 r j := fun h => hr ((hUnique r j k).mp h.symm)
    simp [hne]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

private lemma octMul_single_vecG2 (i : Fin 8) (v : OctS) (k : Fin 8) :
    octMul (octBasis i) v k =
      ((basisProdSignG2 i (basisProdIdxG2 i k) : ℤ) : ℝ) * v (basisProdIdxG2 i k) := by
  have hv : v = ∑ r : Fin 8, v r • octBasis r := octS_sum_basisG2 v
  conv_lhs => rw [hv, octMul_sum_right]
  simp_rw [octMul_smul, octMul_single_singleG2, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    octBasis, Pi.single_apply]
  have hUnique : ∀ a b c : Fin 8, basisProdIdxG2 a b = c ↔ b = basisProdIdxG2 a c := by
    decide
  rw [Finset.sum_eq_single (basisProdIdxG2 i k)]
  · have hSelf := (hUnique i (basisProdIdxG2 i k) k).mpr rfl
    simp [hSelf, mul_comm]
  · intro r _ hr
    have hne : k ≠ basisProdIdxG2 i r := fun h => hr ((hUnique i r k).mp h.symm)
    simp [hne]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

private def toEndIntG2 (M : Fin 8 → Fin 8 → ℤ) : Module.End ℝ OctS :=
  Matrix.toLin' (Matrix.of (fun r c => (M r c : ℝ)))

private lemma toEndIntG2_apply_basis (M : Fin 8 → Fin 8 → ℤ) (c r : Fin 8) :
    toEndIntG2 M (octBasis c) r = (M r c : ℝ) := by
  change (Matrix.of (fun a b => (M a b : ℝ))).mulVec (Pi.single c 1) r = (M r c : ℝ)
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

private lemma toEndIntG2_apply_basis_vec (M : Fin 8 → Fin 8 → ℤ) (c : Fin 8) :
    toEndIntG2 M (octBasis c) = ∑ r : Fin 8, (M r c : ℝ) • octBasis r := by
  ext r
  rw [toEndIntG2_apply_basis, Finset.sum_apply]
  simp [octBasis, Pi.single_apply]

private lemma toEndIntG2_mem_derO' (M : Fin 8 → Fin 8 → ℤ)
    (h : ∀ i j k : Fin 8, leibnizFastG2 M i j k = 0) :
    IsSplitOctDerivation (toEndIntG2 M) := by
  rw [← mem_ker_leibnizOp_iff, LinearMap.mem_ker]
  ext p k
  change toEndIntG2 M (octMul (octBasis p.1) (octBasis p.2)) k -
      (octMul (toEndIntG2 M (octBasis p.1)) (octBasis p.2) k +
       octMul (octBasis p.1) (toEndIntG2 M (octBasis p.2)) k) = 0
  rw [octMul_single_singleG2, map_smul, Pi.smul_apply, smul_eq_mul, toEndIntG2_apply_basis,
    octMul_vec_singleG2, octMul_single_vecG2, toEndIntG2_apply_basis, toEndIntG2_apply_basis]
  have hk := congrArg (Int.cast (R := ℝ)) (h p.1 p.2 k)
  simp only [leibnizFastG2, Int.cast_sub, Int.cast_mul, Int.cast_zero] at hk
  linarith

private def matMulIntG2 (A B : Fin 8 → Fin 8 → ℤ) (r c : Fin 8) : ℤ :=
  ∑ k : Fin 8, A r k * B k c

private def matCommIntG2 (A B : Fin 8 → Fin 8 → ℤ) (r c : Fin 8) : ℤ :=
  matMulIntG2 A B r c - matMulIntG2 B A r c

private lemma toEndIntG2_comp (A B : Fin 8 → Fin 8 → ℤ) :
    (toEndIntG2 A).comp (toEndIntG2 B) = toEndIntG2 (matMulIntG2 A B) := by
  apply octBasis_basis.ext
  intro c
  ext r
  simp only [octBasis_basis_apply, LinearMap.comp_apply, toEndIntG2_apply_basis_vec B c,
    map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, toEndIntG2_apply_basis,
    matMulIntG2, Int.cast_sum, Int.cast_mul, mul_comm]

private lemma toEndIntG2_bracket (A B : Fin 8 → Fin 8 → ℤ) :
    ⁅toEndIntG2 A, toEndIntG2 B⁆ = toEndIntG2 (matCommIntG2 A B) := by
  rw [LieRing.of_associative_ring_bracket]
  apply octBasis_basis.ext
  intro c
  rw [octBasis_basis_apply]
  ext r
  have h1 := congrArg (fun f : Module.End ℝ OctS => f (octBasis c) r) (toEndIntG2_comp A B)
  have h2 := congrArg (fun f : Module.End ℝ OctS => f (octBasis c) r) (toEndIntG2_comp B A)
  simp only [LinearMap.comp_apply] at h1 h2
  simp only [LinearMap.sub_apply, Module.End.mul_eq_comp, LinearMap.comp_apply, Pi.sub_apply]
  rw [h1, h2, toEndIntG2_apply_basis, toEndIntG2_apply_basis, toEndIntG2_apply_basis]
  simp [matCommIntG2]

private def g22JMatInt (r c : Fin 8) : ℤ :=
  match r.val, c.val with
  | 2, 3 => 1 | 3, 2 => -1 | 6, 7 => 1 | 7, 6 => -1 | _, _ => 0

private def g22T1MatInt (r c : Fin 8) : ℤ :=
  match r.val, c.val with
  | 1, 3 => 1 | 1, 6 => 1 | 3, 1 => -1 | 3, 4 => 1
  | 4, 3 => 1 | 4, 6 => 1 | 6, 1 => 1 | 6, 4 => -1 | _, _ => 0

private def g22T2MatInt (r c : Fin 8) : ℤ :=
  match r.val, c.val with
  | 1, 2 => 1 | 1, 7 => -1 | 2, 1 => -1 | 2, 4 => 1
  | 4, 2 => 1 | 4, 7 => -1 | 7, 1 => -1 | 7, 4 => 1 | _, _ => 0

private lemma g22JMatInt_ker : ∀ i j k : Fin 8, leibnizFastG2 g22JMatInt i j k = 0 := by decide
private lemma g22T1MatInt_ker : ∀ i j k : Fin 8, leibnizFastG2 g22T1MatInt i j k = 0 := by decide
private lemma g22T2MatInt_ker : ∀ i j k : Fin 8, leibnizFastG2 g22T2MatInt i j k = 0 := by decide

/-- Compact rotation generator `J ∈ so(2) ⊂ p₁ ⊂ Der(𝕆')`. -/
def g22CompactJ : DerO' :=
  ⟨toEndIntG2 g22JMatInt, toEndIntG2_mem_derO' g22JMatInt g22JMatInt_ker⟩

/-- First central nilradical translation `T₁ ∈ Z(n₅) ⊂ p₁ ⊂ Der(𝕆')`. -/
def g22CenterT1 : DerO' :=
  ⟨toEndIntG2 g22T1MatInt, toEndIntG2_mem_derO' g22T1MatInt g22T1MatInt_ker⟩

/-- Second central nilradical translation `T₂ ∈ Z(n₅) ⊂ p₁ ⊂ Der(𝕆')`. -/
def g22CenterT2 : DerO' :=
  ⟨toEndIntG2 g22T2MatInt, toEndIntG2_mem_derO' g22T2MatInt g22T2MatInt_ker⟩

theorem g22CompactJ_mem_p1 : g22CompactJ ∈ stabLine_null := by
  rw [stabLine_null, mem_stabLine_iff, Submodule.mem_span_singleton]
  refine ⟨0, ?_⟩
  ext r
  rw [zero_smul, Pi.zero_apply, map_add, Pi.add_apply]
  symm
  simp only [g22CompactJ, toEndIntG2_apply_basis]
  fin_cases r <;> simp [g22JMatInt]

theorem g22CenterT1_mem_p1 : g22CenterT1 ∈ stabLine_null := by
  rw [stabLine_null, mem_stabLine_iff, Submodule.mem_span_singleton]
  refine ⟨0, ?_⟩
  ext r
  rw [zero_smul, Pi.zero_apply, map_add, Pi.add_apply]
  symm
  simp only [g22CenterT1, toEndIntG2_apply_basis]
  fin_cases r <;> simp [g22T1MatInt]

theorem g22CenterT2_mem_p1 : g22CenterT2 ∈ stabLine_null := by
  rw [stabLine_null, mem_stabLine_iff, Submodule.mem_span_singleton]
  refine ⟨0, ?_⟩
  ext r
  rw [zero_smul, Pi.zero_apply, map_add, Pi.add_apply]
  symm
  simp only [g22CenterT2, toEndIntG2_apply_basis]
  fin_cases r <;> simp [g22T2MatInt]

theorem g22E2_bracket_J_T1 : ⁅g22CompactJ, g22CenterT1⁆ = g22CenterT2 := by
  have hInt : ∀ r c : Fin 8, matCommIntG2 g22JMatInt g22T1MatInt r c = g22T2MatInt r c := by
    decide
  apply Subtype.ext
  rw [LieSubalgebra.coe_bracket]
  change ⁅toEndIntG2 g22JMatInt, toEndIntG2 g22T1MatInt⁆ = toEndIntG2 g22T2MatInt
  rw [toEndIntG2_bracket]
  apply octBasis_basis.ext
  intro c
  ext r
  simp only [octBasis_basis_apply, toEndIntG2_apply_basis, hInt r c]

theorem g22E2_bracket_J_T2 : ⁅g22CompactJ, g22CenterT2⁆ = -g22CenterT1 := by
  have hInt : ∀ r c : Fin 8, matCommIntG2 g22JMatInt g22T2MatInt r c = -g22T1MatInt r c := by
    decide
  apply Subtype.ext
  rw [LieSubalgebra.coe_bracket]
  change ⁅toEndIntG2 g22JMatInt, toEndIntG2 g22T2MatInt⁆ = -toEndIntG2 g22T1MatInt
  rw [toEndIntG2_bracket]
  apply octBasis_basis.ext
  intro c
  ext r
  simp only [octBasis_basis_apply, LinearMap.neg_apply, Pi.neg_apply,
    toEndIntG2_apply_basis, hInt r c, Int.cast_neg]

theorem g22E2_bracket_T1_T2 : ⁅g22CenterT1, g22CenterT2⁆ = 0 := by
  have hInt : ∀ r c : Fin 8, matCommIntG2 g22T1MatInt g22T2MatInt r c = 0 := by
    decide
  apply Subtype.ext
  rw [LieSubalgebra.coe_bracket]
  change ⁅toEndIntG2 g22T1MatInt, toEndIntG2 g22T2MatInt⁆ = 0
  rw [toEndIntG2_bracket]
  apply octBasis_basis.ext
  intro c
  ext r
  simp only [octBasis_basis_apply, LinearMap.zero_apply, Pi.zero_apply,
    toEndIntG2_apply_basis, hInt r c, Int.cast_zero]

private def g22E2Gen (i : Fin 3) : DerO' :=
  match i.val with
  | 0 => g22CompactJ
  | 1 => g22CenterT1
  | _ => g22CenterT2

/-- The 3D Wigner little-group subalgebra `e(2) = so(2) ⋉ Z(n₅) ⊂ p₁` inside `Der(𝕆') = g_{2(2)}`. -/
def wignerE2_g22 : LieSubalgebra ℝ DerO' where
  toSubmodule := Submodule.span ℝ (Set.range g22E2Gen)
  lie_mem' := by
    intro A B hA hB
    change A ∈ Submodule.span ℝ (Set.range g22E2Gen) at hA
    change B ∈ Submodule.span ℝ (Set.range g22E2Gen) at hB
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hA hB
    rcases hA with ⟨a, rfl⟩
    rcases hB with ⟨b, rfl⟩
    rw [Finsupp.sum_fintype (f := a) (g := fun i r => r • g22E2Gen i) (h := fun _ => zero_smul ℝ _),
      Finsupp.sum_fintype (f := b) (g := fun i r => r • g22E2Gen i) (h := fun _ => zero_smul ℝ _)]
    simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, g22E2Gen,
      add_lie, lie_add, smul_lie, lie_smul, lie_self, smul_zero, add_zero, zero_add,
      g22E2_bracket_J_T1, g22E2_bracket_J_T2, g22E2_bracket_T1_T2]
    have h21 : ⁅g22CenterT2, g22CenterT1⁆ = 0 := by
      rw [← lie_skew, g22E2_bracket_T1_T2, neg_zero]
    have h10 : ⁅g22CenterT1, g22CompactJ⁆ = -g22CenterT2 := by
      rw [← lie_skew, g22E2_bracket_J_T1]
    have h20 : ⁅g22CenterT2, g22CompactJ⁆ = g22CenterT1 := by
      rw [← lie_skew, g22E2_bracket_J_T2, neg_neg]
    rw [h21, h10, h20]
    simp only [smul_zero, add_zero]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ ?_)
      (Submodule.smul_mem _ _ ?_)) (Submodule.smul_mem _ _ ?_)
    · refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)
      · exact Submodule.neg_mem _ (Submodule.subset_span ⟨2, rfl⟩)
      · exact Submodule.subset_span ⟨1, rfl⟩
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩)
    · exact Submodule.smul_mem _ _ (Submodule.neg_mem _ (Submodule.subset_span ⟨1, rfl⟩))

theorem wignerE2_g22_le_p1 : wignerE2_g22 ≤ stabLine_null := by
  intro X hX
  change X ∈ Submodule.span ℝ (Set.range g22E2Gen) at hX
  rw [← LieSubalgebra.mem_toSubmodule]
  refine Submodule.span_le.mpr ?_ hX
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact g22CompactJ_mem_p1
  · exact g22CenterT1_mem_p1
  · exact g22CenterT2_mem_p1

/-- Basis `(J, T₁, T₂)` of `wignerE2_g22`. -/
def wignerE2G22Basis : Module.Basis (Fin 3) ℝ wignerE2_g22 :=
  let v : Fin 3 → wignerE2_g22 := fun i => ⟨g22E2Gen i, Submodule.subset_span ⟨i, rfl⟩⟩
  have hv : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i0
    let eval (k j : Fin 8) : wignerE2_g22 →ₗ[ℝ] ℝ :=
      { toFun := fun X => X.1.1 (octBasis k) j
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hEval (k j : Fin 8) :
        (∑ i : Fin 3, c i * (v i).1.1 (octBasis k) j) = 0 := by
      have h0 := congrArg (eval k j) hc
      simpa only [eval, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul,
        smul_eq_mul, map_zero] using h0
    have h23 := hEval 3 2
    have h13 := hEval 3 1
    have h12 := hEval 2 1
    simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, v, g22E2Gen,
      g22CompactJ, g22CenterT1, g22CenterT2, toEndIntG2_apply_basis,
      g22JMatInt, g22T1MatInt, g22T2MatInt] at h23 h13 h12
    norm_num at h23 h13 h12
    fin_cases i0 <;> dsimp
    · exact h23
    · exact h13
    · exact h12
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
    intro X _
    have hX : X.1 ∈ Submodule.span ℝ (Set.range g22E2Gen) := X.2
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hX ⊢
    rcases hX with ⟨c, hc⟩
    refine ⟨c, ?_⟩
    apply Subtype.ext
    rw [Finsupp.sum_fintype (g := fun i a => a • g22E2Gen i) (h := fun _ => zero_smul ℝ _)] at hc
    change wignerE2_g22.incl.toLinearMap (c.sum (fun i a => a • v i)) = X.1
    rw [Finsupp.sum_fintype (g := fun i a => a • v i) (h := fun _ => zero_smul ℝ _), map_sum]
    simpa [v] using hc
  Module.Basis.mk hv hsp

@[simp]
theorem wignerE2G22Basis_coe (i : Fin 3) : (wignerE2G22Basis i).1 = g22E2Gen i := by
  dsimp [wignerE2G22Basis]
  rw [Module.Basis.mk_apply]

theorem finrank_wignerE2_g22 : Module.finrank ℝ wignerE2_g22 = 3 := by
  rw [Module.finrank_eq_card_basis wignerE2G22Basis, Fintype.card_fin]

theorem wignerE2G22_bracket_J_T1 :
    ⁅wignerE2G22Basis 0, wignerE2G22Basis 1⁆ = wignerE2G22Basis 2 := by
  apply Subtype.ext
  rw [LieSubalgebra.coe_bracket, wignerE2G22Basis_coe, wignerE2G22Basis_coe,
    wignerE2G22Basis_coe]
  exact g22E2_bracket_J_T1

theorem wignerE2G22_bracket_J_T2 :
    ⁅wignerE2G22Basis 0, wignerE2G22Basis 2⁆ = -wignerE2G22Basis 1 := by
  apply Subtype.ext
  rw [LieSubalgebra.coe_bracket, NegMemClass.coe_neg, wignerE2G22Basis_coe,
    wignerE2G22Basis_coe, wignerE2G22Basis_coe]
  exact g22E2_bracket_J_T2

theorem wignerE2G22_bracket_T1_T2 :
    ⁅wignerE2G22Basis 1, wignerE2G22Basis 2⁆ = 0 := by
  apply Subtype.ext
  rw [LieSubalgebra.coe_bracket, ZeroMemClass.coe_zero, wignerE2G22Basis_coe,
    wignerE2G22Basis_coe]
  exact g22E2_bracket_T1_T2

/-- Exact Killing form matrix `diag(-2, 0, 0)` of `e(2) ⊂ p₁ ⊂ Der(𝕆')`. -/
theorem killingForm_wignerE2_g22_matrix :
    Matrix.of (fun i j : Fin 3 =>
      killingForm ℝ wignerE2_g22 (wignerE2G22Basis i) (wignerE2G22Basis j)) =
    Matrix.diagonal ![-2, 0, 0] := by
  apply Matrix.ext
  intro i j
  rw [Matrix.of_apply, killingForm_apply_apply,
    LinearMap.trace_eq_matrix_trace ℝ wignerE2G22Basis]
  simp only [Matrix.trace, Matrix.diag_apply]
  simp_rw [LinearMap.toMatrix_apply, LinearMap.comp_apply, LieAlgebra.ad_apply]
  have h21 : ⁅wignerE2G22Basis 2, wignerE2G22Basis 1⁆ = 0 := by
    rw [← lie_skew, wignerE2G22_bracket_T1_T2, neg_zero]
  have h10 : ⁅wignerE2G22Basis 1, wignerE2G22Basis 0⁆ = -wignerE2G22Basis 2 := by
    rw [← lie_skew, wignerE2G22_bracket_J_T1]
  have h20 : ⁅wignerE2G22Basis 2, wignerE2G22Basis 0⁆ = wignerE2G22Basis 1 := by
    rw [← lie_skew, wignerE2G22_bracket_J_T2, neg_neg]
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_three, wignerE2G22_bracket_J_T1, wignerE2G22_bracket_J_T2,
      wignerE2G22_bracket_T1_T2, h21, h10, h20, lie_self, lie_neg,
      Module.Basis.repr_self, map_neg, Finsupp.coe_neg,
      Pi.neg_apply, Matrix.diagonal]

/-- Restriction `toImEnd T : Module.End ℝ imOctSubmodule` of `T ∈ Der(𝕆')` to `Im(𝕆')`. -/
def toImEnd (T : DerO') : Module.End ℝ imOctSubmodule where
  toFun v := ⟨T.1 v.1, derO'_preserves_imOct T v.2⟩
  map_add' _ _ := by apply Subtype.ext; simp
  map_smul' _ _ := by apply Subtype.ext; simp

@[simp]
theorem toImEnd_apply (T : DerO') (v : imOctSubmodule) :
    (toImEnd T v).1 = T.1 v.1 := rfl

/-- The 2D center `Z(n₅) := span(T₁, T₂) ⊂ p₁` inside `Der(𝕆')`. -/
def centerN5_g22 : Submodule ℝ DerO' :=
  Submodule.span ℝ ({g22CenterT1, g22CenterT2} : Set DerO')

private lemma g22_T1_T2_comp_zero :
    (toEndIntG2 g22T1MatInt).comp (toEndIntG2 g22T1MatInt) = 0 ∧
    (toEndIntG2 g22T1MatInt).comp (toEndIntG2 g22T2MatInt) = 0 ∧
    (toEndIntG2 g22T2MatInt).comp (toEndIntG2 g22T1MatInt) = 0 ∧
    (toEndIntG2 g22T2MatInt).comp (toEndIntG2 g22T2MatInt) = 0 := by
  have h11 : ∀ r c : Fin 8, matMulIntG2 g22T1MatInt g22T1MatInt r c = 0 := by decide
  have h12 : ∀ r c : Fin 8, matMulIntG2 g22T1MatInt g22T2MatInt r c = 0 := by decide
  have h21 : ∀ r c : Fin 8, matMulIntG2 g22T2MatInt g22T1MatInt r c = 0 := by decide
  have h22 : ∀ r c : Fin 8, matMulIntG2 g22T2MatInt g22T2MatInt r c = 0 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (rw [toEndIntG2_comp]; apply octBasis_basis.ext; intro c; ext r;
      simp [toEndIntG2_apply_basis, h11, h12, h21, h22])

private lemma centerN5_g22_decomp {T : DerO'} (hT : T ∈ centerN5_g22) :
    ∃ a b : ℝ, T = a • g22CenterT1 + b • g22CenterT2 := by
  rw [centerN5_g22, Submodule.mem_span_pair] at hT
  rcases hT with ⟨a, b, hab⟩
  exact ⟨a, b, hab.symm⟩

/-- Every translation `T ∈ Z(n₅)` is square-zero on `Im(𝕆')`: `(T|_{Im})^2 = 0`. -/
theorem centerN5_g22_toImEnd_sq_zero {T : DerO'} (hT : T ∈ centerN5_g22) :
    toImEnd T * toImEnd T = 0 := by
  obtain ⟨a, b, rfl⟩ := centerN5_g22_decomp hT
  rcases g22_T1_T2_comp_zero with ⟨h11, h12, h21, h22⟩
  ext v r
  rw [Module.End.mul_eq_comp, LinearMap.comp_apply, toImEnd_apply, toImEnd_apply,
    LinearMap.zero_apply, ZeroMemClass.coe_zero, Pi.zero_apply]
  have hApp : ∀ (A B : DerO'), (A.1.comp B.1 = 0) → A.1 (B.1 v.1) r = 0 := by
    intro A B hAB
    have h0 := congrArg (fun f : Module.End ℝ OctS => f v.1 r) hAB
    simpa [LinearMap.comp_apply] using h0
  change (a • g22CenterT1.1 + b • g22CenterT2.1)
    ((a • g22CenterT1.1 + b • g22CenterT2.1) v.1) r = 0
  simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  rw [hApp g22CenterT1 g22CenterT1 h11, hApp g22CenterT1 g22CenterT2 h12,
    hApp g22CenterT2 g22CenterT1 h21, hApp g22CenterT2 g22CenterT2 h22]
  ring

/-- Every `T ∈ Z(n₅)` has Drazin inverse `0` of index `2` on `Im(𝕆')`, with pure nilpotent
Fitting decomposition (`drazinCore = 0`, `drazinNilp = toImEnd T`). -/
theorem centerN5_g22_toImEnd_drazin_zero {T : DerO'} (hT : T ∈ centerN5_g22) :
    IsDrazinInverse (toImEnd T) 0 2 ∧
    drazinCore (toImEnd T) 0 = 0 ∧
    drazinNilp (toImEnd T) 0 = toImEnd T := by
  have hSq := centerN5_g22_toImEnd_sq_zero hT
  have hDr : IsDrazinInverse (toImEnd T) 0 2 := by
    refine IsDrazinInverse.mk (by simp) (by simp) ?_
    simpa [pow_two] using hSq.symm
  have hCore : drazinCore (toImEnd T) 0 = 0 := by simp [drazinCore]
  have hNil : drazinNilp (toImEnd T) 0 = toImEnd T := by
    have hAdd := drazinCore_add_drazinNilp (toImEnd T) 0
    rw [hCore, zero_add] at hAdd
    exact hAdd
  exact ⟨hDr, hCore, hNil⟩

/-- Every nonzero `T ∈ Z(n₅)` has exact rank `2` on `Im(𝕆')`. -/
theorem centerN5_g22_toImEnd_rank_two {T : DerO'} (hT : T ∈ centerN5_g22) (hT0 : T ≠ 0) :
    Module.finrank ℝ (LinearMap.range (toImEnd T)) = 2 := by
  obtain ⟨a, b, rfl⟩ := centerN5_g22_decomp hT
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra hBoth
    push Not at hBoth
    apply hT0
    rw [hBoth.1, hBoth.2, zero_smul, zero_smul, add_zero]
  let w1 : imOctSubmodule := ⟨octBasis 1 + octBasis 4, by simp [octBasis]⟩
  let w2 : imOctSubmodule := ⟨octBasis 5, by simp [octBasis]⟩
  let w3 : imOctSubmodule := ⟨octBasis 2 + octBasis 7, by simp [octBasis]⟩
  let w4 : imOctSubmodule := ⟨octBasis 3 - octBasis 6, by simp [octBasis]⟩
  let u1 : imOctSubmodule := ⟨octBasis 1 - octBasis 4, by simp [octBasis]⟩
  let u2 : imOctSubmodule := ⟨octBasis 3 + octBasis 6, by simp [octBasis]⟩
  let u3 : imOctSubmodule := ⟨octBasis 2 - octBasis 7, by simp [octBasis]⟩
  have ht1_1 : g22CenterT1.1 (octBasis 1) = -octBasis 3 + octBasis 6 := by
    ext r; change toEndIntG2 g22T1MatInt (octBasis 1) r = _; rw [toEndIntG2_apply_basis]; fin_cases r <;> simp [g22T1MatInt, octBasis]
  have ht1_2 : g22CenterT1.1 (octBasis 2) = 0 := by
    ext r; change toEndIntG2 g22T1MatInt (octBasis 2) r = _; rw [toEndIntG2_apply_basis]; fin_cases r <;> simp [g22T1MatInt]
  have ht1_3 : g22CenterT1.1 (octBasis 3) = octBasis 1 + octBasis 4 := by
    ext r; change toEndIntG2 g22T1MatInt (octBasis 3) r = _; rw [toEndIntG2_apply_basis]; fin_cases r <;> simp [g22T1MatInt, octBasis]
  have ht1_4 : g22CenterT1.1 (octBasis 4) = octBasis 3 - octBasis 6 := by
    ext r; change toEndIntG2 g22T1MatInt (octBasis 4) r = _; rw [toEndIntG2_apply_basis]; fin_cases r <;> simp [g22T1MatInt, octBasis]
  have ht1_5 : g22CenterT1.1 (octBasis 5) = 0 := by
    ext r; change toEndIntG2 g22T1MatInt (octBasis 5) r = _; rw [toEndIntG2_apply_basis]; fin_cases r <;> simp [g22T1MatInt]
  have ht1_6 : g22CenterT1.1 (octBasis 6) = octBasis 1 + octBasis 4 := by
    ext r; change toEndIntG2 g22T1MatInt (octBasis 6) r = _; rw [toEndIntG2_apply_basis]; fin_cases r <;> simp [g22T1MatInt, octBasis]
  have ht1_7 : g22CenterT1.1 (octBasis 7) = 0 := by
    ext r; change toEndIntG2 g22T1MatInt (octBasis 7) r = _; rw [toEndIntG2_apply_basis]; fin_cases r <;> simp [g22T1MatInt]
  have ht2_1 : g22CenterT2.1 (octBasis 1) = -octBasis 2 - octBasis 7 := by
    ext r; change toEndIntG2 g22T2MatInt (octBasis 1) r = _; rw [toEndIntG2_apply_basis]; fin_cases r <;> simp [g22T2MatInt, octBasis]
  have ht2_2 : g22CenterT2.1 (octBasis 2) = octBasis 1 + octBasis 4 := by
    ext r; change toEndIntG2 g22T2MatInt (octBasis 2) r = _; rw [toEndIntG2_apply_basis]; fin_cases r <;> simp [g22T2MatInt, octBasis]
  have ht2_3 : g22CenterT2.1 (octBasis 3) = 0 := by
    ext r; change toEndIntG2 g22T2MatInt (octBasis 3) r = _; rw [toEndIntG2_apply_basis]; fin_cases r <;> simp [g22T2MatInt]
  have ht2_4 : g22CenterT2.1 (octBasis 4) = octBasis 2 + octBasis 7 := by
    ext r; change toEndIntG2 g22T2MatInt (octBasis 4) r = _; rw [toEndIntG2_apply_basis]; fin_cases r <;> simp [g22T2MatInt, octBasis]
  have ht2_5 : g22CenterT2.1 (octBasis 5) = 0 := by
    ext r; change toEndIntG2 g22T2MatInt (octBasis 5) r = _; rw [toEndIntG2_apply_basis]; fin_cases r <;> simp [g22T2MatInt]
  have ht2_6 : g22CenterT2.1 (octBasis 6) = 0 := by
    ext r; change toEndIntG2 g22T2MatInt (octBasis 6) r = _; rw [toEndIntG2_apply_basis]; fin_cases r <;> simp [g22T2MatInt]
  have ht2_7 : g22CenterT2.1 (octBasis 7) = -octBasis 1 - octBasis 4 := by
    ext r; change toEndIntG2 g22T2MatInt (octBasis 7) r = _; rw [toEndIntG2_apply_basis]; fin_cases r <;> simp [g22T2MatInt, octBasis]
  have hKer_w : ∀ v ∈ ({w1, w2, w3, w4} : Finset imOctSubmodule),
      v ∈ LinearMap.ker (toImEnd (a • g22CenterT1 + b • g22CenterT2)) := by
    have hT1_w1 : g22CenterT1.1 w1.1 = 0 := by
      dsimp [w1]; rw [map_add, ht1_1, ht1_4]; abel
    have hT2_w1 : g22CenterT2.1 w1.1 = 0 := by
      dsimp [w1]; rw [map_add, ht2_1, ht2_4]; abel
    have hT1_w2 : g22CenterT1.1 w2.1 = 0 := ht1_5
    have hT2_w2 : g22CenterT2.1 w2.1 = 0 := ht2_5
    have hT1_w3 : g22CenterT1.1 w3.1 = 0 := by
      dsimp [w3]; rw [map_add, ht1_2, ht1_7]; simp
    have hT2_w3 : g22CenterT2.1 w3.1 = 0 := by
      dsimp [w3]; rw [map_add, ht2_2, ht2_7]; abel
    have hT1_w4 : g22CenterT1.1 w4.1 = 0 := by
      dsimp [w4]; rw [map_sub, ht1_3, ht1_6]; simp
    have hT2_w4 : g22CenterT2.1 w4.1 = 0 := by
      dsimp [w4]; rw [map_sub, ht2_3, ht2_6]; simp
    intro v hv
    rw [LinearMap.mem_ker]
    apply Subtype.ext
    rw [toImEnd_apply, ZeroMemClass.coe_zero]
    change (a • g22CenterT1.1 + b • g22CenterT2.1) v.1 = 0
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · simp only [LinearMap.add_apply, LinearMap.smul_apply, hT1_w1, hT2_w1, smul_zero, add_zero]
    · simp only [LinearMap.add_apply, LinearMap.smul_apply, hT1_w2, hT2_w2, smul_zero, add_zero]
    · simp only [LinearMap.add_apply, LinearMap.smul_apply, hT1_w3, hT2_w3, smul_zero, add_zero]
    · simp only [LinearMap.add_apply, LinearMap.smul_apply, hT1_w4, hT2_w4, smul_zero, add_zero]
  let w5 : imOctSubmodule := b • u2 - a • u3
  have hw5Ker : w5 ∈ LinearMap.ker (toImEnd (a • g22CenterT1 + b • g22CenterT2)) := by
    have hT1_u2 : g22CenterT1.1 u2.1 = (2 : ℝ) • w1.1 := by
      dsimp [u2, w1]; rw [map_add, ht1_3, ht1_6, two_smul]
    have hT1_u3 : g22CenterT1.1 u3.1 = 0 := by
      dsimp [u3]; rw [map_sub, ht1_2, ht1_7, sub_zero]
    have hT2_u2 : g22CenterT2.1 u2.1 = 0 := by
      dsimp [u2]; rw [map_add, ht2_3, ht2_6, add_zero]
    have hT2_u3 : g22CenterT2.1 u3.1 = (2 : ℝ) • w1.1 := by
      dsimp [u3, w1]; rw [map_sub, ht2_2, ht2_7, two_smul]; abel
    rw [LinearMap.mem_ker]
    apply Subtype.ext
    rw [toImEnd_apply, ZeroMemClass.coe_zero]
    change (a • g22CenterT1.1 + b • g22CenterT2.1) w5.1 = 0
    simp only [w5, Submodule.coe_sub, Submodule.coe_smul, LinearMap.add_apply,
      LinearMap.smul_apply, map_sub, map_smul, hT1_u2, hT1_u3, hT2_u2, hT2_u3]
    module
  let kerImVecs : Fin 5 → imOctSubmodule := fun i =>
    match i.val with | 0 => w1 | 1 => w2 | 2 => w3 | 3 => w4 | _ => w5
  have hKerLI : LinearIndependent ℝ kerImVecs := by
    refine Fintype.linearIndependent_iff.mpr ?_
    intro c hc
    have hVal : c 0 • w1.1 + c 1 • w2.1 + c 2 • w3.1 + c 3 • w4.1 + c 4 • w5.1 = 0 := by
      have h0 := congrArg Subtype.val hc
      simp only [ZeroMemClass.coe_zero, Fin.sum_univ_five, kerImVecs, add_assoc] at h0
      simpa [add_assoc] using h0
    have hC0 : c 0 = 0 := by
      have hr := congrFun hVal 1
      simp [w1, w2, w3, w4, w5, u2, u3, octBasis] at hr
      exact hr
    have hC1 : c 1 = 0 := by
      have hr := congrFun hVal 5
      simp [w1, w2, w3, w4, w5, u2, u3, octBasis] at hr
      exact hr
    have hC2 : c 2 = 0 := by
      have hr2 := congrFun hVal 2
      have hr7 := congrFun hVal 7
      simp [w1, w2, w3, w4, w5, u2, u3, octBasis] at hr2 hr7
      linarith
    have hC3 : c 3 = 0 := by
      have hr3 := congrFun hVal 3
      have hr6 := congrFun hVal 6
      simp [w1, w2, w3, w4, w5, u2, u3, octBasis] at hr3 hr6
      linarith
    have hC4 : c 4 = 0 := by
      have hr2 := congrFun hVal 2
      have hr3 := congrFun hVal 3
      simp [w1, w2, w3, w4, w5, u2, u3, octBasis, hC2, hC3] at hr2 hr3
      rcases hab with ha | hb
      · exact hr2.resolve_right ha
      · exact hr3.resolve_right hb
    intro i; fin_cases i <;> assumption
  have hKerSpanLe : Submodule.span ℝ (Set.range kerImVecs) ≤
      LinearMap.ker (toImEnd (a • g22CenterT1 + b • g22CenterT2)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact hKer_w w1 (by simp)
    · exact hKer_w w2 (by simp)
    · exact hKer_w w3 (by simp)
    · exact hKer_w w4 (by simp)
    · exact hw5Ker
  have hKerLB : 5 ≤ Module.finrank ℝ (LinearMap.ker (toImEnd (a • g22CenterT1 + b • g22CenterT2))) := by
    have h1 := Submodule.finrank_mono hKerSpanLe
    rw [finrank_span_eq_card hKerLI, Fintype.card_fin] at h1
    exact h1
  let r1 : imOctSubmodule := toImEnd (a • g22CenterT1 + b • g22CenterT2) u1
  let r2_pre : imOctSubmodule := a • u2 + b • u3
  have hr2_eq : toImEnd (a • g22CenterT1 + b • g22CenterT2) r2_pre = (2 * (a ^ 2 + b ^ 2)) • w1 := by
    apply Subtype.ext
    rw [toImEnd_apply, Submodule.coe_smul]
    change (a • g22CenterT1.1 + b • g22CenterT2.1) r2_pre.1 = (2 * (a ^ 2 + b ^ 2)) • w1.1
    simp only [r2_pre, w1, u2, u3, Submodule.coe_add, Submodule.coe_smul,
      LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, map_sub,
      ht1_2, ht1_3, ht1_6, ht1_7, ht2_2, ht2_3, ht2_6, ht2_7]
    ext k; fin_cases k <;> simp [octBasis] <;> ring
  have hr1_eq : r1.1 = (-2 * a) • w4.1 + (-2 * b) • w3.1 := by
    change (a • g22CenterT1.1 + b • g22CenterT2.1) u1.1 = (-2 * a) • w4.1 + (-2 * b) • w3.1
    ext k
    simp only [u1, w3, w4, LinearMap.add_apply, LinearMap.smul_apply, map_sub,
      ht1_1, ht1_4, ht2_1, ht2_4, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    fin_cases k <;> simp [octBasis] <;> ring
  have hPos : 2 * (a ^ 2 + b ^ 2) ≠ 0 := by
    have hsq : 0 < a ^ 2 + b ^ 2 := by
      rcases hab with ha | hb
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha) (sq_nonneg b)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg a) (sq_pos_of_ne_zero hb)
    linarith
  have hw1Range : w1 ∈ LinearMap.range (toImEnd (a • g22CenterT1 + b • g22CenterT2)) := by
    refine ⟨(1 / (2 * (a ^ 2 + b ^ 2))) • r2_pre, ?_⟩
    rw [map_smul, hr2_eq, smul_smul, one_div_mul_cancel hPos, one_smul]
  let rangeVecs : Fin 2 → imOctSubmodule := fun i => match i.val with | 0 => r1 | _ => w1
  have hRangeLI : LinearIndependent ℝ rangeVecs := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hVal : c 0 • r1.1 + c 1 • w1.1 = 0 := by
      have h0 := congrArg Subtype.val hc
      simpa [Submodule.coe_sum, Submodule.coe_smul, ZeroMemClass.coe_zero,
        rangeVecs, Fin.sum_univ_two] using h0
    have hC1 : c 1 = 0 := by
      have hr := congrFun hVal 1
      rw [hr1_eq] at hr
      simp [w1, w3, w4, octBasis] at hr
      exact hr
    have hC0 : c 0 = 0 := by
      have hr2 := congrFun hVal 2
      have hr3 := congrFun hVal 3
      rw [hr1_eq] at hr2 hr3
      simp [w1, w3, w4, octBasis, hC1] at hr2 hr3
      rcases hab with ha | hb
      · exact hr3.resolve_right ha
      · exact hr2.resolve_right hb
    intro i; fin_cases i <;> assumption
  have hSpanLe : Submodule.span ℝ (Set.range rangeVecs) ≤
      LinearMap.range (toImEnd (a • g22CenterT1 + b • g22CenterT2)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact ⟨u1, rfl⟩
    · exact hw1Range
  have hRangeLB : 2 ≤ Module.finrank ℝ (LinearMap.range (toImEnd (a • g22CenterT1 + b • g22CenterT2))) := by
    have h1 := Submodule.finrank_mono hSpanLe
    rw [finrank_span_eq_card hRangeLI, Fintype.card_fin] at h1
    exact h1
  have hrk := LinearMap.finrank_range_add_finrank_ker (toImEnd (a • g22CenterT1 + b • g22CenterT2))
  rw [finrank_imOctSubmodule] at hrk
  omega

/-! ## 3. Internal Stabilizer `H_int` on `Cl(5,5)_ℂ` / `Spin(10)` (`16_+`, `S(U(3)_c × U(2)_L)`) -/

/-- 5-bit fermionic occupation words `(c₁, c₂, c₃, w₁, w₂) ∈ {0,1}⁵` spanning the 32D
Fock spinor space of `Cl(5,5)_ℂ`. -/
abbrev BitWord5 := Fin 5 → Bool

/-- 32-dimensional 5-mode fermionic Fock space `Fock5 := (Fin 5 → Bool) → ℂ`. -/
abbrev Fock5 := BitWord5 → ℂ

/-- Standard basis state `|w⟩` in `Fock5`. -/
def fockBasis (w : BitWord5) : Fock5 := fun u => if u = w then 1 else 0

/-- Jordan–Wigner sign `(-1)^{∑_{j < k} w_j}` for mode `k : Fin 5`. -/
def jwSign (k : Fin 5) (w : BitWord5) : ℂ :=
  (-1 : ℂ) ^ (Finset.univ.filter (fun j : Fin 5 => j < k ∧ w j = true)).card

private lemma jwSign_sq (k : Fin 5) (w : BitWord5) : jwSign k w * jwSign k w = 1 := by
  unfold jwSign
  rw [← pow_add, ← two_mul, pow_mul]
  norm_num

private lemma jwSign_update_self (k : Fin 5) (w : BitWord5) (b : Bool) :
    jwSign k (Function.update w k b) = jwSign k w := by
  unfold jwSign
  congr 2
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hjk, hupd⟩
    refine ⟨hjk, ?_⟩
    rwa [Function.update_of_ne (ne_of_lt hjk)] at hupd
  · rintro ⟨hjk, hwj⟩
    refine ⟨hjk, ?_⟩
    rwa [Function.update_of_ne (ne_of_lt hjk)]

private lemma jwSign_update_lt {i j : Fin 5} (hij : i < j) (w : BitWord5) :
    jwSign j (Function.update w i false) * jwSign j w =
      if w i then -1 else 1 := by
  let s : Finset (Fin 5) := Finset.univ.filter (fun m : Fin 5 => m < j ∧ m ≠ i ∧ w m = true)
  have hi_not : i ∉ s := by
    simp [s]
  have hs_upd : Finset.univ.filter (fun m : Fin 5 => m < j ∧ Function.update w i false m = true) = s := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, s]
    by_cases hm : m = i
    · subst hm; simp [Function.update_self]
    · simp [hm]
  have hs_w : Finset.univ.filter (fun m : Fin 5 => m < j ∧ w m = true) =
      if w i = true then insert i s else s := by
    split_ifs with hwi
    · ext m
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, s]
      by_cases hm : m = i
      · subst hm; simp [hij, hwi]
      · simp [hm]
    · ext m
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, s]
      by_cases hm : m = i
      · subst hm; simp [hwi]
      · simp [hm]
  unfold jwSign
  rw [hs_upd, hs_w]
  by_cases hwi : w i = true
  · simp only [hwi, ↓reduceIte, Finset.card_insert_of_notMem hi_not, ← pow_add]
    have hpow : s.card + (s.card + 1) = 2 * s.card + 1 := by omega
    rw [hpow, pow_add, pow_mul]
    norm_num
  · simp only [hwi, Bool.false_eq_true, ↓reduceIte, ← pow_add, ← two_mul, pow_mul]
    norm_num

private lemma jwSign_update_lt_true {i j : Fin 5} (hij : i < j) (w : BitWord5) :
    jwSign j (Function.update w i true) * jwSign j w =
      if w i then 1 else -1 := by
  let s : Finset (Fin 5) := Finset.univ.filter (fun m : Fin 5 => m < j ∧ m ≠ i ∧ w m = true)
  have hi_not : i ∉ s := by simp [s]
  have hs_upd : Finset.univ.filter (fun m : Fin 5 => m < j ∧ Function.update w i true m = true) =
      insert i s := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, s]
    by_cases hm : m = i
    · subst hm; simp [hij]
    · simp [hm]
  have hs_w : Finset.univ.filter (fun m : Fin 5 => m < j ∧ w m = true) =
      if w i = true then insert i s else s := by
    split_ifs with hwi
    · ext m
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, s]
      by_cases hm : m = i
      · subst hm; simp [hij, hwi]
      · simp [hm]
    · ext m
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, s]
      by_cases hm : m = i
      · subst hm; simp [hwi]
      · simp [hm]
  unfold jwSign
  rw [hs_upd, hs_w, Finset.card_insert_of_notMem hi_not]
  by_cases hwi : w i = true
  · simp only [hwi, ↓reduceIte, Finset.card_insert_of_notMem hi_not, ← pow_add, ← two_mul, pow_mul]
    norm_num
  · simp only [hwi, Bool.false_eq_true, ↓reduceIte, ← pow_add]
    have hpow : (s.card + 1) + s.card = 2 * s.card + 1 := by omega
    rw [hpow, pow_add, pow_mul]
    norm_num

private lemma jwSign_update_gt {i j : Fin 5} (hji : j < i) (w : BitWord5) (b : Bool) :
    jwSign j (Function.update w i b) = jwSign j w := by
  unfold jwSign
  congr 2
  ext m
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hmj, hupd⟩
    refine ⟨hmj, ?_⟩
    rwa [Function.update_of_ne (ne_of_lt (lt_trans hmj hji))] at hupd
  · rintro ⟨hmj, hwm⟩
    refine ⟨hmj, ?_⟩
    rwa [Function.update_of_ne (ne_of_lt (lt_trans hmj hji))]

/-- Jordan–Wigner fermionic creation operator `a†_k` on `Fock5`. -/
def aDag (k : Fin 5) : Module.End ℂ Fock5 where
  toFun ψ w := if w k then jwSign k w * ψ (Function.update w k false) else 0
  map_add' ψ φ := by
    ext w
    by_cases hw : w k <;> simp [hw, mul_add]
  map_smul' r ψ := by
    ext w
    by_cases hw : w k <;> simp [hw]
    ring

/-- Jordan–Wigner fermionic annihilation operator `a_k` on `Fock5`. -/
def aAnn (k : Fin 5) : Module.End ℂ Fock5 where
  toFun ψ w := if w k then 0 else jwSign k w * ψ (Function.update w k true)
  map_add' ψ φ := by
    ext w
    by_cases hw : w k <;> simp [hw, mul_add]
  map_smul' r ψ := by
    ext w
    by_cases hw : w k <;> simp [hw]
    ring

private lemma aDag_aDag_lt {i j : Fin 5} (hij : i < j) :
    aDag i * aDag j + aDag j * aDag i = 0 := by
  refine LinearMap.ext fun ψ => funext fun w => ?_
  rw [LinearMap.add_apply, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
    LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.zero_apply, Pi.zero_apply]
  have hne : i ≠ j := ne_of_lt hij
  dsimp [aDag]
  by_cases hwi : w i = true <;> by_cases hwj : w j = true <;>
    simp [hwi, hwj, Function.update_of_ne hne, Function.update_of_ne hne.symm]
  rw [Function.update_comm hne, jwSign_update_gt hij]
  have hs := jwSign_update_lt hij w
  simp only [hwi, ↓reduceIte] at hs
  have hsum : jwSign j (Function.update w i false) + jwSign j w = 0 := by
    have h1 : jwSign j w * jwSign j w = 1 := jwSign_sq j w
    linear_combination jwSign j w * hs - jwSign j (Function.update w i false) * h1
  calc
    jwSign i w * (jwSign j (Function.update w i false) * ψ (Function.update (Function.update w j false) i false)) +
        jwSign j w * (jwSign i w * ψ (Function.update (Function.update w j false) i false))
        = jwSign i w * (jwSign j (Function.update w i false) + jwSign j w) *
            ψ (Function.update (Function.update w j false) i false) := by ring
    _ = 0 := by rw [hsum, mul_zero, zero_mul]

/-- Exact CAR anticommutation `{a†_i, a†_j} = 0` on `Fock5`. -/
theorem car_aDag_aDag (i j : Fin 5) : aDag i * aDag j + aDag j * aDag i = 0 := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact aDag_aDag_lt hij
  · refine LinearMap.ext fun ψ => funext fun w => ?_
    rw [LinearMap.add_apply, Module.End.mul_eq_comp, LinearMap.comp_apply,
      LinearMap.zero_apply, Pi.zero_apply]
    dsimp [aDag]
    by_cases hw : w i = true <;> simp [hw, Function.update_self]
  · rw [add_comm]
    exact aDag_aDag_lt hji

private lemma aAnn_aAnn_lt {i j : Fin 5} (hij : i < j) :
    aAnn i * aAnn j + aAnn j * aAnn i = 0 := by
  refine LinearMap.ext fun ψ => funext fun w => ?_
  rw [LinearMap.add_apply, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
    LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.zero_apply, Pi.zero_apply]
  have hne : i ≠ j := ne_of_lt hij
  dsimp [aAnn]
  by_cases hwi : w i = true <;> by_cases hwj : w j = true <;>
    simp [hwi, hwj, Function.update_of_ne hne, Function.update_of_ne hne.symm]
  rw [Function.update_comm hne, jwSign_update_gt hij]
  have hs := jwSign_update_lt_true hij w
  simp only [hwi, Bool.false_eq_true, ↓reduceIte] at hs
  have hsum : jwSign j (Function.update w i true) + jwSign j w = 0 := by
    have h1 := jwSign_sq j w
    linear_combination jwSign j w * hs - jwSign j (Function.update w i true) * h1
  calc
    jwSign i w * (jwSign j (Function.update w i true) * ψ (Function.update (Function.update w j true) i true)) +
        jwSign j w * (jwSign i w * ψ (Function.update (Function.update w j true) i true))
        = jwSign i w * (jwSign j (Function.update w i true) + jwSign j w) *
            ψ (Function.update (Function.update w j true) i true) := by ring
    _ = 0 := by rw [hsum, mul_zero, zero_mul]

/-- Exact CAR anticommutation `{a_i, a_j} = 0` on `Fock5`. -/
theorem car_aAnn_aAnn (i j : Fin 5) : aAnn i * aAnn j + aAnn j * aAnn i = 0 := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact aAnn_aAnn_lt hij
  · refine LinearMap.ext fun ψ => funext fun w => ?_
    rw [LinearMap.add_apply, Module.End.mul_eq_comp, LinearMap.comp_apply,
      LinearMap.zero_apply, Pi.zero_apply]
    dsimp [aAnn]
    by_cases hw : w i = true <;> simp [hw, Function.update_self]
  · rw [add_comm]
    exact aAnn_aAnn_lt hji

/-- Exact CAR anticommutation `{a†_i, a_j} = δ_{ij} 1` on `Fock5`. -/
theorem car_aDag_aAnn (i j : Fin 5) :
    aDag i * aAnn j + aAnn j * aDag i = if i = j then 1 else 0 := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hne : i ≠ j := ne_of_lt hij
    simp only [hne, ↓reduceIte]
    refine LinearMap.ext fun ψ => funext fun w => ?_
    rw [LinearMap.add_apply, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
      LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.zero_apply, Pi.zero_apply]
    dsimp [aDag, aAnn]
    by_cases hwi : w i = true <;> by_cases hwj : w j = true <;>
      simp [hwi, hwj, Function.update_of_ne hne, Function.update_of_ne hne.symm]
    rw [Function.update_comm hne, jwSign_update_gt hij]
    have hs := jwSign_update_lt hij w
    simp only [hwi, ↓reduceIte] at hs
    have hsum : jwSign j (Function.update w i false) + jwSign j w = 0 := by
      have h1 := jwSign_sq j w
      linear_combination jwSign j w * hs - jwSign j (Function.update w i false) * h1
    calc
      jwSign i w * (jwSign j (Function.update w i false) * ψ (Function.update (Function.update w j true) i false)) +
          jwSign j w * (jwSign i w * ψ (Function.update (Function.update w j true) i false))
          = jwSign i w * (jwSign j (Function.update w i false) + jwSign j w) *
              ψ (Function.update (Function.update w j true) i false) := by ring
      _ = 0 := by rw [hsum, mul_zero, zero_mul]
  · simp only [↓reduceIte]
    refine LinearMap.ext fun ψ => funext fun w => ?_
    rw [LinearMap.add_apply, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
      LinearMap.comp_apply, LinearMap.comp_apply]
    change (aDag i) ((aAnn i) ψ) w + (aAnn i) ((aDag i) ψ) w = ψ w
    dsimp [aDag, aAnn]
    by_cases hw : w i = true
    · have hupd : Function.update w i true = w := Function.update_eq_self_iff.mpr hw.symm
      simp only [hw, ↓reduceIte, Function.update_self, Bool.false_eq_true, jwSign_update_self,
        Function.update_idem, hupd, add_zero]
      rw [← mul_assoc, jwSign_sq i w, one_mul]
    · have hwf : w i = false := Bool.eq_false_iff.mpr hw
      have hupd : Function.update w i false = w := Function.update_eq_self_iff.mpr hwf.symm
      simp only [hwf, Bool.false_eq_true, ↓reduceIte, Function.update_self, jwSign_update_self,
        Function.update_idem, hupd, zero_add]
      rw [← mul_assoc, jwSign_sq i w, one_mul]
  · have hne : j ≠ i := ne_of_lt hji
    simp only [hne.symm, ↓reduceIte]
    refine LinearMap.ext fun ψ => funext fun w => ?_
    rw [LinearMap.add_apply, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
      LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.zero_apply, Pi.zero_apply]
    dsimp [aDag, aAnn]
    by_cases hwi : w i = true <;> by_cases hwj : w j = true <;>
      simp [hwi, hwj, Function.update_of_ne hne, Function.update_of_ne hne.symm]
    rw [Function.update_comm hne, jwSign_update_gt hji]
    have hs := jwSign_update_lt_true hji w
    simp only [hwj, Bool.false_eq_true, ↓reduceIte] at hs
    have hsum : jwSign i w + jwSign i (Function.update w j true) = 0 := by
      have h1 := jwSign_sq i w
      linear_combination jwSign i w * hs - jwSign i (Function.update w j true) * h1
    calc
      jwSign i w * (jwSign j w * ψ (Function.update (Function.update w i false) j true)) +
          jwSign j w * (jwSign i (Function.update w j true) * ψ (Function.update (Function.update w i false) j true))
          = jwSign j w * (jwSign i w + jwSign i (Function.update w j true)) *
              ψ (Function.update (Function.update w i false) j true) := by ring
      _ = 0 := by rw [hsum, mul_zero, zero_mul]

/-- Explicit noncommutativity witness on `Module.End ℂ Fock5`: `a†₀ a₀ ≠ a₀ a†₀`. -/
theorem fock5_noncomm_witness : aDag 0 * aAnn 0 ≠ aAnn 0 * aDag 0 := by
  intro h
  have hcar := car_aDag_aAnn 0 0
  simp only [↓reduceIte, h] at hcar
  let e0 : Fock5 := fockBasis (fun _ => false)
  have hv := congrFun (congrArg (fun T : Module.End ℂ Fock5 => T e0) hcar) (fun _ => false)
  have hDag0 : (aAnn 0 * aDag 0) e0 (fun _ => false) = 1 := by
    rw [Module.End.mul_eq_comp, LinearMap.comp_apply]
    simp [aAnn, aDag, jwSign, e0, fockBasis, Function.update_eq_self]
  have hOne : (1 : Module.End ℂ Fock5) e0 (fun _ => false) = 1 := by
    simp [e0, fockBasis]
  rw [LinearMap.add_apply, Pi.add_apply, hDag0, hOne] at hv
  norm_num at hv

/-- `Cl(5,5)_ℂ` positive-signature Clifford generator `Γ₊(k) = a†_k + a_k`. -/
def gammaPlus55 (k : Fin 5) : Module.End ℂ Fock5 := aDag k + aAnn k

/-- `Cl(5,5)_ℂ` negative-signature Clifford generator `Γ₋(k) = a†_k - a_k`. -/
def gammaMinus55 (k : Fin 5) : Module.End ℂ Fock5 := aDag k - aAnn k

/-- Exact `Cl(5,5)_ℂ` Clifford relations on `Fock5`. -/
theorem cl55_fock5_clifford_relations (i j : Fin 5) :
    (gammaPlus55 i * gammaPlus55 j + gammaPlus55 j * gammaPlus55 i =
      if i = j then (2 : ℂ) • 1 else 0) ∧
    (gammaMinus55 i * gammaMinus55 j + gammaMinus55 j * gammaMinus55 i =
      if i = j then (-2 : ℂ) • 1 else 0) ∧
    (gammaPlus55 i * gammaMinus55 j + gammaMinus55 j * gammaPlus55 i = 0) := by
  have hdd := car_aDag_aDag i j
  have haa := car_aAnn_aAnn i j
  have hda := car_aDag_aAnn i j
  have had := car_aDag_aAnn j i
  have hsym : (if j = i then (1 : Module.End ℂ Fock5) else 0) = if i = j then 1 else 0 := by
    by_cases h : i = j <;> simp [h, eq_comm]
  rw [hsym] at had
  refine ⟨?_, ?_, ?_⟩
  · unfold gammaPlus55
    calc
      (aDag i + aAnn i) * (aDag j + aAnn j) + (aDag j + aAnn j) * (aDag i + aAnn i)
          = (aDag i * aDag j + aDag j * aDag i) + (aAnn i * aAnn j + aAnn j * aAnn i) +
            (aDag i * aAnn j + aAnn j * aDag i) + (aDag j * aAnn i + aAnn i * aDag j) := by
          simp only [add_mul, mul_add]; abel
      _ = 0 + 0 + (if i = j then 1 else 0) + (if i = j then 1 else 0) := by
          rw [hdd, haa, hda, had]
      _ = if i = j then (2 : ℂ) • 1 else 0 := by
          split_ifs <;> simp [two_smul]
  · unfold gammaMinus55
    calc
      (aDag i - aAnn i) * (aDag j - aAnn j) + (aDag j - aAnn j) * (aDag i - aAnn i)
          = (aDag i * aDag j + aDag j * aDag i) + (aAnn i * aAnn j + aAnn j * aAnn i) -
            (aDag i * aAnn j + aAnn j * aDag i) - (aDag j * aAnn i + aAnn i * aDag j) := by
          simp only [sub_mul, mul_sub]; abel
      _ = 0 + 0 - (if i = j then 1 else 0) - (if i = j then 1 else 0) := by
          rw [hdd, haa, hda, had]
      _ = if i = j then (-2 : ℂ) • 1 else 0 := by
          split_ifs
          · have hneg2 : (-2 : ℂ) • (1 : Module.End ℂ Fock5) = -(1 + 1) := by
              calc
                (-2 : ℂ) • (1 : Module.End ℂ Fock5) = (-(2 : ℂ)) • 1 := by norm_num
                _ = -((2 : ℂ) • (1 : Module.End ℂ Fock5)) := neg_smul (2 : ℂ) (1 : Module.End ℂ Fock5)
                _ = -(1 + 1) := by rw [two_smul]
            rw [hneg2]
            abel
          · simp
  · unfold gammaPlus55 gammaMinus55
    calc
      (aDag i + aAnn i) * (aDag j - aAnn j) + (aDag j - aAnn j) * (aDag i + aAnn i)
          = (aDag i * aDag j + aDag j * aDag i) - (aAnn i * aAnn j + aAnn j * aAnn i) -
            (aDag i * aAnn j + aAnn j * aDag i) + (aDag j * aAnn i + aAnn i * aDag j) := by
          simp only [add_mul, mul_add, sub_mul, mul_sub]; abel
      _ = 0 - 0 - (if i = j then 1 else 0) + (if i = j then 1 else 0) := by
          rw [hdd, haa, hda, had]
      _ = 0 := by simp

/-- Mode occupation number operator `n_k = a†_k a_k`. -/
def nOp (k : Fin 5) : Module.End ℂ Fock5 := aDag k * aAnn k

theorem nOp_apply (k : Fin 5) (ψ : Fock5) (w : BitWord5) :
    nOp k ψ w = if w k then ψ w else 0 := by
  change (aDag k) (aAnn k ψ) w = _
  dsimp [aDag, aAnn]
  by_cases hw : w k = true
  · have hupd : Function.update (Function.update w k false) k true = w := by
      ext m
      by_cases hm : m = k
      · subst hm; simp [hw]
      · simp [hm]
    simp only [hw, ↓reduceIte, Function.update_self, Bool.false_eq_true, jwSign_update_self, hupd]
    rw [← mul_assoc, jwSign_sq k w, one_mul]
  · have hwf : w k = false := Bool.eq_false_iff.mpr hw
    simp [hwf]

/-- Embedding color index `a : Fin 3` into `W_c` (`{0, 1, 2} ⊂ Fin 5`). -/
def colorIdx (a : Fin 3) : Fin 5 := ⟨a.val, by omega⟩

/-- Embedding weak index `p : Fin 2` into `W_w` (`{3, 4} ⊂ Fin 5`). -/
def weakIdx (p : Fin 2) : Fin 5 := ⟨p.val + 3, by omega⟩

private lemma colorIdx_ne_weakIdx (a : Fin 3) (p : Fin 2) : colorIdx a ≠ weakIdx p := by
  intro h
  have hv := congrArg Fin.val h
  simp [colorIdx, weakIdx] at hv
  omega

/-- `u(3)_c` generator `E_c a b = a†_a a_b` acting on the 3D color subspace `W_c`. -/
def E_c (a b : Fin 3) : Module.End ℂ Fock5 :=
  aDag (colorIdx a) * aAnn (colorIdx b)

/-- `u(2)_L` generator `E_w p q = a†_{p+3} a_{q+3}` acting on the 2D weak subspace `W_w`. -/
def E_w (p q : Fin 2) : Module.End ℂ Fock5 :=
  aDag (weakIdx p) * aAnn (weakIdx q)

/-- Color number operator `N_c = n₀ + n₁ + n₂`. -/
def N_c : Module.End ℂ Fock5 := nOp 0 + nOp 1 + nOp 2

/-- Weak number operator `N_w = n₃ + n₄`. -/
def N_w : Module.End ℂ Fock5 := nOp 3 + nOp 4

/-- Standard Model weak hypercharge operator `Y = -(1/3) N_c + (1/2) N_w` on `Fock5`. -/
def hyperchargeOp : Module.End ℂ Fock5 :=
  (-1 / 3 : ℂ) • N_c + (1 / 2 : ℂ) • N_w

private lemma car_comm_four {A B C D : Module.End ℂ Fock5}
    (hAC : A * C = -(C * A)) (hAD : A * D = -(D * A))
    (hBC : B * C = -(C * B)) (hBD : B * D = -(D * B)) :
    (A * B) * (C * D) = (C * D) * (A * B) := by
  have hABD : A * (B * D) = (D * A) * B := by
    calc
      A * (B * D) = A * (-(D * B)) := by rw [hBD]
      _ = -(A * (D * B)) := mul_neg A (D * B)
      _ = -((A * D) * B) := by rw [mul_assoc]
      _ = -((-(D * A)) * B) := by rw [hAD]
      _ = -(-((D * A) * B)) := congrArg Neg.neg (neg_mul (D * A) B)
      _ = (D * A) * B := neg_neg _
  calc
    (A * B) * (C * D) = A * ((B * C) * D) := by simp only [mul_assoc]
    _ = A * ((-(C * B)) * D) := by rw [hBC]
    _ = A * (-(C * B * D)) := congrArg (fun X => A * X) (neg_mul (C * B) D)
    _ = -(A * (C * B * D)) := mul_neg A _
    _ = -((A * C) * (B * D)) := by simp only [mul_assoc]
    _ = -((-(C * A)) * (B * D)) := by rw [hAC]
    _ = -(-(C * A * (B * D))) := congrArg Neg.neg (neg_mul (C * A) (B * D))
    _ = C * (A * (B * D)) := by rw [neg_neg, mul_assoc]
    _ = C * ((D * A) * B) := by rw [hABD]
    _ = (C * D) * (A * B) := by simp only [mul_assoc]

/-- Exact factor commutation `[E_c a b, E_w p q] = 0` (`S(U(3)_c × U(2)_L)` preserves
the `W = W_c ⊕ W_w` (`3 + 2`) splitting). -/
theorem E_c_comm_E_w (a b : Fin 3) (p q : Fin 2) :
    E_c a b * E_w p q - E_w p q * E_c a b = 0 := by
  have had : colorIdx a ≠ weakIdx q := colorIdx_ne_weakIdx a q
  have hbc : colorIdx b ≠ weakIdx p := colorIdx_ne_weakIdx b p
  have h1 : aDag (colorIdx a) * aDag (weakIdx p) = -(aDag (weakIdx p) * aDag (colorIdx a)) :=
    eq_neg_of_add_eq_zero_left (car_aDag_aDag (colorIdx a) (weakIdx p))
  have h2 : aDag (colorIdx a) * aAnn (weakIdx q) = -(aAnn (weakIdx q) * aDag (colorIdx a)) := by
    have h := car_aDag_aAnn (colorIdx a) (weakIdx q)
    simp only [had, ↓reduceIte] at h
    exact eq_neg_of_add_eq_zero_left h
  have h3 : aAnn (colorIdx b) * aDag (weakIdx p) = -(aDag (weakIdx p) * aAnn (colorIdx b)) := by
    have h := car_aDag_aAnn (weakIdx p) (colorIdx b)
    simp only [hbc.symm, ↓reduceIte] at h
    exact eq_neg_of_add_eq_zero_right h
  have h4 : aAnn (colorIdx b) * aAnn (weakIdx q) = -(aAnn (weakIdx q) * aAnn (colorIdx b)) :=
    eq_neg_of_add_eq_zero_left (car_aAnn_aAnn (colorIdx b) (weakIdx q))
  unfold E_c E_w
  rw [car_comm_four h1 h2 h3 h4, sub_self]

private lemma E_c_comm_N_c (a b : Fin 3) :
    E_c a b * N_c - N_c * E_c a b = 0 := by
  refine LinearMap.ext fun ψ => funext fun w => ?_
  rw [LinearMap.sub_apply, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
    LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.zero_apply, Pi.zero_apply]
  have hN_apply : ∀ (φ : Fock5) (u : BitWord5),
      N_c φ u = ((if u 0 then (1 : ℂ) else 0) + (if u 1 then 1 else 0) + (if u 2 then 1 else 0)) * φ u := by
    intro φ u
    simp only [N_c, LinearMap.add_apply, Pi.add_apply, nOp_apply]
    split_ifs <;> ring
  simp only [Pi.sub_apply, E_c, Module.End.mul_eq_comp, LinearMap.comp_apply, aDag, aAnn,
    LinearMap.coe_mk, AddHom.coe_mk, hN_apply]
  by_cases ha : w (colorIdx a) = true
  · simp only [ha, ↓reduceIte]
    by_cases hupd : Function.update w (colorIdx a) false (colorIdx b) = true
    · simp [hupd]
    · simp only [hupd, Bool.false_eq_true, ↓reduceIte]
      have hcount :
          ((if Function.update (Function.update w (colorIdx a) false) (colorIdx b) true 0 then (1 : ℂ) else 0) +
            (if Function.update (Function.update w (colorIdx a) false) (colorIdx b) true 1 then 1 else 0) +
            (if Function.update (Function.update w (colorIdx a) false) (colorIdx b) true 2 then 1 else 0)) =
          ((if w 0 then (1 : ℂ) else 0) + (if w 1 then 1 else 0) + (if w 2 then 1 else 0)) := by
        fin_cases a <;> fin_cases b <;>
          simp [colorIdx] at ha hupd ⊢ <;>
          simp [ha, hupd]
        all_goals ring
      rw [hcount]
      ring
  · have haf : w (colorIdx a) = false := Bool.eq_false_iff.mpr ha
    simp [haf]

private lemma E_w_comm_N_w (p q : Fin 2) :
    E_w p q * N_w - N_w * E_w p q = 0 := by
  refine LinearMap.ext fun ψ => funext fun w => ?_
  rw [LinearMap.sub_apply, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
    LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.zero_apply, Pi.zero_apply]
  have hN_apply : ∀ (φ : Fock5) (u : BitWord5),
      N_w φ u = ((if u 3 then (1 : ℂ) else 0) + (if u 4 then 1 else 0)) * φ u := by
    intro φ u
    simp only [N_w, LinearMap.add_apply, Pi.add_apply, nOp_apply]
    split_ifs <;> ring
  simp only [Pi.sub_apply, E_w, Module.End.mul_eq_comp, LinearMap.comp_apply, aDag, aAnn,
    LinearMap.coe_mk, AddHom.coe_mk, hN_apply]
  by_cases hp : w (weakIdx p) = true
  · simp only [hp, ↓reduceIte]
    by_cases hupd : Function.update w (weakIdx p) false (weakIdx q) = true
    · simp [hupd]
    · simp only [hupd, Bool.false_eq_true, ↓reduceIte]
      have hcount :
          ((if Function.update (Function.update w (weakIdx p) false) (weakIdx q) true 3 then (1 : ℂ) else 0) +
            (if Function.update (Function.update w (weakIdx p) false) (weakIdx q) true 4 then 1 else 0)) =
          ((if w 3 then (1 : ℂ) else 0) + (if w 4 then 1 else 0)) := by
        fin_cases p <;> fin_cases q <;>
          simp [weakIdx] at hp hupd ⊢ <;>
          simp [hp, hupd]
      rw [hcount]
      ring
  · have hpf : w (weakIdx p) = false := Bool.eq_false_iff.mpr hp
    simp [hpf]

/-- `[E_c a b, Y] = 0`: color `su(3)_c` commutes with weak hypercharge `Y`. -/
theorem E_c_comm_Y (a b : Fin 3) :
    E_c a b * hyperchargeOp - hyperchargeOp * E_c a b = 0 := by
  have hNw : E_c a b * N_w - N_w * E_c a b = 0 := by
    have h0 : E_c a b * nOp 3 - nOp 3 * E_c a b = 0 := E_c_comm_E_w a b 0 0
    have h1 : E_c a b * nOp 4 - nOp 4 * E_c a b = 0 := E_c_comm_E_w a b 1 1
    unfold N_w
    calc
      E_c a b * (nOp 3 + nOp 4) - (nOp 3 + nOp 4) * E_c a b
          = (E_c a b * nOp 3 - nOp 3 * E_c a b) + (E_c a b * nOp 4 - nOp 4 * E_c a b) := by
            simp only [mul_add, add_mul]; abel
      _ = 0 := by rw [h0, h1, add_zero]
  have hNc := E_c_comm_N_c a b
  unfold hyperchargeOp
  calc
    E_c a b * ((-1 / 3 : ℂ) • N_c + (1 / 2 : ℂ) • N_w) -
        ((-1 / 3 : ℂ) • N_c + (1 / 2 : ℂ) • N_w) * E_c a b
        = (-1 / 3 : ℂ) • (E_c a b * N_c - N_c * E_c a b) +
            (1 / 2 : ℂ) • (E_c a b * N_w - N_w * E_c a b) := by
          simp only [mul_add, add_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_sub]
          abel
    _ = 0 := by rw [hNc, hNw, smul_zero, smul_zero, add_zero]

/-- `[E_w p q, Y] = 0`: weak `su(2)_L` commutes with weak hypercharge `Y`. -/
theorem E_w_comm_Y (p q : Fin 2) :
    E_w p q * hyperchargeOp - hyperchargeOp * E_w p q = 0 := by
  have hNc : E_w p q * N_c - N_c * E_w p q = 0 := by
    have h0 : nOp 0 * E_w p q - E_w p q * nOp 0 = 0 := E_c_comm_E_w 0 0 p q
    have h1 : nOp 1 * E_w p q - E_w p q * nOp 1 = 0 := E_c_comm_E_w 1 1 p q
    have h2 : nOp 2 * E_w p q - E_w p q * nOp 2 = 0 := E_c_comm_E_w 2 2 p q
    have h0' : E_w p q * nOp 0 - nOp 0 * E_w p q = 0 := by
      rw [← neg_eq_zero]; simpa [neg_sub] using h0
    have h1' : E_w p q * nOp 1 - nOp 1 * E_w p q = 0 := by
      rw [← neg_eq_zero]; simpa [neg_sub] using h1
    have h2' : E_w p q * nOp 2 - nOp 2 * E_w p q = 0 := by
      rw [← neg_eq_zero]; simpa [neg_sub] using h2
    unfold N_c
    calc
      E_w p q * (nOp 0 + nOp 1 + nOp 2) - (nOp 0 + nOp 1 + nOp 2) * E_w p q
          = (E_w p q * nOp 0 - nOp 0 * E_w p q) +
            (E_w p q * nOp 1 - nOp 1 * E_w p q) +
            (E_w p q * nOp 2 - nOp 2 * E_w p q) := by
            simp only [mul_add, add_mul]; abel
      _ = 0 := by rw [h0', h1', h2', add_zero, add_zero]
  have hNw := E_w_comm_N_w p q
  unfold hyperchargeOp
  calc
    E_w p q * ((-1 / 3 : ℂ) • N_c + (1 / 2 : ℂ) • N_w) -
        ((-1 / 3 : ℂ) • N_c + (1 / 2 : ℂ) • N_w) * E_w p q
        = (-1 / 3 : ℂ) • (E_w p q * N_c - N_c * E_w p q) +
            (1 / 2 : ℂ) • (E_w p q * N_w - N_w * E_w p q) := by
          simp only [mul_add, add_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_sub]
          abel
    _ = 0 := by rw [hNc, hNw, smul_zero, smul_zero, add_zero]

/-- Color occupation count `n_c(w) ∈ {0,1,2,3}`. -/
def wordNc (w : BitWord5) : ℕ :=
  (if w 0 then 1 else 0) + (if w 1 then 1 else 0) + (if w 2 then 1 else 0)

/-- Weak occupation count `n_w(w) ∈ {0,1,2}`. -/
def wordNw (w : BitWord5) : ℕ :=
  (if w 3 then 1 else 0) + (if w 4 then 1 else 0)

/-- Total fermion number `popcount(w) = n_c(w) + n_w(w)`. -/
def wordPopcount (w : BitWord5) : ℕ := wordNc w + wordNw w

/-- Fermionic chirality parity operator `Γ₁₁ = (-1)^N` on `Fock5`. -/
def parityOp : Module.End ℂ Fock5 where
  toFun ψ w := (-1 : ℂ) ^ wordPopcount w * ψ w
  map_add' ψ φ := by ext w; simp [mul_add]
  map_smul' r ψ := by ext w; simp; ring

/-- Positive-chirality Weyl projector `P_+ = (1/2)(1 + Γ₁₁)` projecting onto `16_+`. -/
def chiralPlusProj : Module.End ℂ Fock5 :=
  (1 / 2 : ℂ) • (1 + parityOp)

theorem parityOp_sq : parityOp * parityOp = 1 := by
  refine LinearMap.ext fun ψ => funext fun w => ?_
  rw [Module.End.mul_eq_comp, LinearMap.comp_apply]
  change parityOp (parityOp ψ) w = ψ w
  dsimp [parityOp]
  rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  norm_num

theorem chiralPlusProj_idem : chiralPlusProj * chiralPlusProj = chiralPlusProj := by
  unfold chiralPlusProj
  calc
    ((1 / 2 : ℂ) • (1 + parityOp)) * ((1 / 2 : ℂ) • (1 + parityOp))
        = (1 / 4 : ℂ) • (1 + parityOp + parityOp + parityOp * parityOp) := by
          simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul]
          congr 1
          · norm_num
          · simp only [add_mul, mul_add, one_mul, mul_one]; abel
    _ = (1 / 4 : ℂ) • ((2 : ℂ) • (1 + parityOp)) := by
          rw [parityOp_sq]
          congr 1
          rw [two_smul]
          abel
    _ = (1 / 2 : ℂ) • (1 + parityOp) := by
          rw [smul_smul]
          norm_num

/-- Fast `Fin 32` bijection with `BitWord5` for kernel-checked `decide` over `16_+`. -/
def fin32ToWord (n : Fin 32) : BitWord5 := fun k => Nat.testBit n.val k.val

def wordToFin32 (w : BitWord5) : Fin 32 :=
  ⟨(if w 0 then 1 else 0) + 2 * (if w 1 then 1 else 0) +
      4 * (if w 2 then 1 else 0) + 8 * (if w 3 then 1 else 0) +
      16 * (if w 4 then 1 else 0), by
    have h0 : (if w 0 then 1 else 0) ≤ 1 := by split_ifs <;> omega
    have h1 : (if w 1 then 1 else 0) ≤ 1 := by split_ifs <;> omega
    have h2 : (if w 2 then 1 else 0) ≤ 1 := by split_ifs <;> omega
    have h3 : (if w 3 then 1 else 0) ≤ 1 := by split_ifs <;> omega
    have h4 : (if w 4 then 1 else 0) ≤ 1 := by split_ifs <;> omega
    omega⟩

private lemma wordToFin32_fin32ToWord (n : Fin 32) : wordToFin32 (fin32ToWord n) = n := by
  revert n
  decide

private lemma fin32ToWord_wordToFin32 (w : BitWord5) : fin32ToWord (wordToFin32 w) = w := by
  have hTuple : ∀ (b0 b1 b2 b3 b4 : Bool) (k : Fin 5),
      fin32ToWord (wordToFin32 ![b0, b1, b2, b3, b4]) k = ![b0, b1, b2, b3, b4] k := by
    decide
  have hw : w = ![w 0, w 1, w 2, w 3, w 4] := by
    ext k
    fin_cases k <;> rfl
  rw [hw]
  ext k
  exact hTuple (w 0) (w 1) (w 2) (w 3) (w 4) k

private lemma fin32ToWord_injective : Function.Injective fin32ToWord :=
  Function.LeftInverse.injective wordToFin32_fin32ToWord

/-- The 16 even-parity 5-bit words spanning `16_+ = P_+(Fock5)`. -/
def evenWords5 : Finset BitWord5 :=
  (Finset.univ.filter (fun n : Fin 32 => wordPopcount (fin32ToWord n) % 2 = 0)).image fin32ToWord

private lemma mem_evenWords5_iff (w : BitWord5) :
    w ∈ evenWords5 ↔ wordPopcount w % 2 = 0 := by
  simp only [evenWords5, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨n, hn, rfl⟩
    exact hn
  · intro hw
    refine ⟨wordToFin32 w, ?_, fin32ToWord_wordToFin32 w⟩
    rwa [fin32ToWord_wordToFin32]

theorem evenWords5_card : evenWords5.card = 16 := by
  rw [evenWords5, Finset.card_image_of_injective _ fin32ToWord_injective]
  decide

theorem chiralPlusProj_fockBasis (w : BitWord5) :
    chiralPlusProj (fockBasis w) = if w ∈ evenWords5 then fockBasis w else 0 := by
  ext u
  simp only [chiralPlusProj, LinearMap.smul_apply, LinearMap.add_apply,
    Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  change (1 / 2 : ℂ) * (fockBasis w u + parityOp (fockBasis w) u) = _
  dsimp [parityOp]
  by_cases huw : u = w
  · subst huw
    simp only [fockBasis, ↓reduceIte, mul_one]
    by_cases hev : wordPopcount u % 2 = 0
    · have hmem : u ∈ evenWords5 := (mem_evenWords5_iff u).mpr hev
      simp only [hmem, ↓reduceIte]
      obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero hev
      rw [hm, pow_mul]
      norm_num
      simp [fockBasis]
    · have hmem : u ∉ evenWords5 := fun h => hev ((mem_evenWords5_iff u).mp h)
      simp only [hmem, ↓reduceIte]
      have hodd : wordPopcount u = 2 * (wordPopcount u / 2) + 1 := by omega
      rw [hodd, pow_add, pow_mul]
      norm_num
  · simp only [fockBasis, huw, ↓reduceIte, mul_zero, add_zero]
    split_ifs <;> simp [fockBasis, huw]

/-- Rational weak hypercharge of a 5-bit occupation word `Y(w) = -n_c/3 + n_w/2`. -/
def wordHyperchargeQ (w : BitWord5) : ℚ :=
  -(wordNc w : ℚ) / 3 + (wordNw w : ℚ) / 2

theorem hyperchargeOp_fockBasis (w : BitWord5) :
    hyperchargeOp (fockBasis w) = (wordHyperchargeQ w : ℂ) • fockBasis w := by
  ext u
  simp only [hyperchargeOp, N_c, N_w, LinearMap.add_apply, LinearMap.smul_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, nOp_apply]
  by_cases huw : u = w
  · subst huw
    simp only [fockBasis, ↓reduceIte, mul_one, wordHyperchargeQ, wordNc, wordNw]
    push_cast
    split_ifs <;> ring
  · simp [fockBasis, huw]

/-- Exact `su(3)_c` quadratic Casimir operator on `Fock5`:
`C₂ = (1/2) ∑_{a,b} E_c a b * E_c b a - (1/6) N_c²`. -/
def casimirSU3 : Module.End ℂ Fock5 :=
  (1 / 2 : ℂ) • (∑ a : Fin 3, ∑ b : Fin 3, E_c a b * E_c b a) -
    (1 / 6 : ℂ) • (N_c * N_c)

private lemma nOp_idem (k : Fin 5) : nOp k * nOp k = nOp k := by
  refine LinearMap.ext fun ψ => funext fun w => ?_
  rw [Module.End.mul_eq_comp, LinearMap.comp_apply, nOp_apply, nOp_apply]
  by_cases hw : w k = true <;> simp [hw]

private lemma nOp_comm (i j : Fin 5) : nOp i * nOp j = nOp j * nOp i := by
  refine LinearMap.ext fun ψ => funext fun w => ?_
  rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, LinearMap.comp_apply, LinearMap.comp_apply,
    nOp_apply, nOp_apply, nOp_apply, nOp_apply]
  by_cases hi : w i = true <;> by_cases hj : w j = true <;> simp [hi, hj]

private lemma E_c_pair_eq_nOp {a b : Fin 3} (hab : a ≠ b) :
    E_c a b * E_c b a = nOp (colorIdx a) * (1 - nOp (colorIdx b)) := by
  have hne : colorIdx a ≠ colorIdx b := fun h =>
    hab (Fin.ext (by have hv := congrArg Fin.val h; simp [colorIdx] at hv; exact hv))
  have hbb := car_aDag_aAnn (colorIdx b) (colorIdx b)
  simp only [↓reduceIte] at hbb
  have hAnnDag : aAnn (colorIdx b) * aDag (colorIdx b) = 1 - nOp (colorIdx b) := by
    unfold nOp
    exact eq_sub_of_add_eq' hbb
  have h1 : aDag (colorIdx b) * aAnn (colorIdx a) = -(aAnn (colorIdx a) * aDag (colorIdx b)) := by
    have h := car_aDag_aAnn (colorIdx b) (colorIdx a)
    simp only [hne.symm, ↓reduceIte] at h
    exact eq_neg_of_add_eq_zero_left h
  have h2 : aAnn (colorIdx b) * aAnn (colorIdx a) = -(aAnn (colorIdx a) * aAnn (colorIdx b)) :=
    eq_neg_of_add_eq_zero_left (car_aAnn_aAnn (colorIdx b) (colorIdx a))
  have hComm : (aDag (colorIdx b) * aAnn (colorIdx b)) * aAnn (colorIdx a) =
      aAnn (colorIdx a) * (aDag (colorIdx b) * aAnn (colorIdx b)) := by
    calc
      (aDag (colorIdx b) * aAnn (colorIdx b)) * aAnn (colorIdx a)
          = aDag (colorIdx b) * (aAnn (colorIdx b) * aAnn (colorIdx a)) := by
            simp only [mul_assoc]
      _ = aDag (colorIdx b) * (-(aAnn (colorIdx a) * aAnn (colorIdx b))) := by rw [h2]
      _ = (-(aDag (colorIdx b) * aAnn (colorIdx a))) * aAnn (colorIdx b) := by
            simp only [Module.End.mul_eq_comp, LinearMap.comp_neg, LinearMap.neg_comp,
              LinearMap.comp_assoc]
      _ = (aAnn (colorIdx a) * aDag (colorIdx b)) * aAnn (colorIdx b) := by
            rw [h1, neg_neg]
      _ = aAnn (colorIdx a) * (aDag (colorIdx b) * aAnn (colorIdx b)) := by
            rw [mul_assoc]
  calc
    E_c a b * E_c b a
        = aDag (colorIdx a) * ((aAnn (colorIdx b) * aDag (colorIdx b)) * aAnn (colorIdx a)) := by
          unfold E_c; rw [mul_assoc, mul_assoc]
    _ = aDag (colorIdx a) * ((1 - nOp (colorIdx b)) * aAnn (colorIdx a)) := by rw [hAnnDag]
    _ = aDag (colorIdx a) * aAnn (colorIdx a) -
          aDag (colorIdx a) * ((aDag (colorIdx b) * aAnn (colorIdx b)) * aAnn (colorIdx a)) := by
          unfold nOp; simp only [sub_mul, one_mul, mul_sub, mul_assoc]
    _ = nOp (colorIdx a) - nOp (colorIdx a) * nOp (colorIdx b) := by
          rw [hComm]; unfold nOp; simp only [mul_assoc]
    _ = nOp (colorIdx a) * (1 - nOp (colorIdx b)) := by
          rw [mul_sub, mul_one]

/-- Exact operator identity `C₂(su(3)_c) = 2 N_c - (2/3) N_c²` on `Fock5`. -/
theorem casimirSU3_eq_poly_N_c :
    casimirSU3 = (2 : ℂ) • N_c - (2 / 3 : ℂ) • (N_c * N_c) := by
  have hSum : ∑ a : Fin 3, ∑ b : Fin 3, E_c a b * E_c b a = (4 : ℂ) • N_c - N_c * N_c := by
    have h01 := E_c_pair_eq_nOp (a := 0) (b := 1) (by decide)
    have h02 := E_c_pair_eq_nOp (a := 0) (b := 2) (by decide)
    have h10 := E_c_pair_eq_nOp (a := 1) (b := 0) (by decide)
    have h12 := E_c_pair_eq_nOp (a := 1) (b := 2) (by decide)
    have h20 := E_c_pair_eq_nOp (a := 2) (b := 0) (by decide)
    have h21 := E_c_pair_eq_nOp (a := 2) (b := 1) (by decide)
    have h00 : E_c 0 0 * E_c 0 0 = nOp 0 := by
      change nOp 0 * nOp 0 = nOp 0; exact nOp_idem 0
    have h11 : E_c 1 1 * E_c 1 1 = nOp 1 := by
      change nOp 1 * nOp 1 = nOp 1; exact nOp_idem 1
    have h22 : E_c 2 2 * E_c 2 2 = nOp 2 := by
      change nOp 2 * nOp 2 = nOp 2; exact nOp_idem 2
    refine LinearMap.ext fun ψ => funext fun w => ?_
    simp only [Fin.sum_univ_three]
    rw [h00, h01, h02, h10, h11, h12, h20, h21, h22]
    simp only [colorIdx, Fin.val_zero, Fin.val_one, Fin.val_two, LinearMap.sub_apply,
      LinearMap.add_apply, LinearMap.smul_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, mul_sub, mul_one, Module.End.mul_eq_comp, LinearMap.comp_apply, N_c]
    by_cases h0 : w 0 = true <;> by_cases h1 : w 1 = true <;> by_cases h2 : w 2 = true <;>
      simp [nOp_apply, h0, h1, h2] <;> ring
  unfold casimirSU3
  rw [hSum, smul_sub, smul_smul]
  have h1 : (1 / 2 : ℂ) * 4 = 2 := by norm_num
  have h2 : (1 / 2 : ℂ) • (N_c * N_c) + (1 / 6 : ℂ) • (N_c * N_c) = (2 / 3 : ℂ) • (N_c * N_c) := by
    rw [← add_smul]
    congr 1
    norm_num
  rw [h1, sub_sub, h2]

/-- `[casimirSU3, E_c a b] = 0`: `C₂(su(3)_c)` is central in `su(3)_c`. -/
theorem casimirSU3_comm_E_c (a b : Fin 3) :
    casimirSU3 * E_c a b - E_c a b * casimirSU3 = 0 := by
  have hNc : N_c * E_c a b = E_c a b * N_c :=
    (sub_eq_zero.mp (E_c_comm_N_c a b)).symm
  have hNc2 : (N_c * N_c) * E_c a b = E_c a b * (N_c * N_c) := by
    calc
      (N_c * N_c) * E_c a b = N_c * (N_c * E_c a b) := by simp only [mul_assoc]
      _ = N_c * (E_c a b * N_c) := by rw [hNc]
      _ = (N_c * E_c a b) * N_c := by simp only [mul_assoc]
      _ = (E_c a b * N_c) * N_c := by rw [hNc]
      _ = E_c a b * (N_c * N_c) := by simp only [mul_assoc]
  rw [casimirSU3_eq_poly_N_c]
  calc
    ((2 : ℂ) • N_c - (2 / 3 : ℂ) • (N_c * N_c)) * E_c a b -
        E_c a b * ((2 : ℂ) • N_c - (2 / 3 : ℂ) • (N_c * N_c))
        = (2 : ℂ) • (N_c * E_c a b - E_c a b * N_c) -
            (2 / 3 : ℂ) • ((N_c * N_c) * E_c a b - E_c a b * (N_c * N_c)) := by
          simp only [sub_mul, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_sub]
          abel
    _ = 0 := by rw [hNc, hNc2, sub_self, sub_self, smul_zero, smul_zero, sub_zero]

/-- Exact Casimir eigenvalue `C₂(su(3)_c) ∈ {0, 4/3}` on every Fock basis state `|w⟩`:
`4/3` when `n_c(w) ∈ {1, 2}` (triplets/antitriplets) and `0` when `n_c(w) ∈ {0, 3}` (singlets). -/
theorem casimirSU3_fockBasis (w : BitWord5) :
    casimirSU3 (fockBasis w) =
      ((if wordNc w = 1 ∨ wordNc w = 2 then (4 / 3 : ℚ) else 0 : ℚ) : ℂ) • fockBasis w := by
  have hNc_w : N_c (fockBasis w) = (wordNc w : ℂ) • fockBasis w := by
    ext u
    simp only [N_c, LinearMap.add_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, nOp_apply]
    by_cases huw : u = w
    · subst huw
      simp only [fockBasis, ↓reduceIte, mul_one, wordNc]
      push_cast
      split_ifs <;> ring
    · simp [fockBasis, huw]
  have hNc2_w : (N_c * N_c) (fockBasis w) = ((wordNc w : ℂ) ^ 2) • fockBasis w := by
    rw [Module.End.mul_eq_comp, LinearMap.comp_apply, hNc_w, map_smul, hNc_w, smul_smul, pow_two]
  rw [casimirSU3_eq_poly_N_c]
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, hNc_w, hNc2_w, smul_smul]
  rw [← sub_smul]
  congr 1
  have hbound : wordNc w ≤ 3 := by
    unfold wordNc
    split_ifs <;> omega
  rcases (by omega : wordNc w = 0 ∨ wordNc w = 1 ∨ wordNc w = 2 ∨ wordNc w = 3) with
    hc | hc | hc | hc <;> simp [hc] <;> norm_num

/-! ### 3b. Six Standard Model Multiplets in `16_+`, Anomalies, and Casimir Counts -/

/-- Filter of `evenWords5` selecting the `(n_c, n_w)` multiplet. -/
def smMultipletWords (m : SMMultipletKind) : Finset BitWord5 :=
  evenWords5.filter (fun w =>
    wordNc w = (smMultipletSpecOf m).nc ∧ wordNw w = (smMultipletSpecOf m).nw)

private lemma filter_evenWords5_eq_image (p : BitWord5 → Prop) [DecidablePred p] :
    evenWords5.filter p =
      (Finset.univ.filter (fun n : Fin 32 =>
        wordPopcount (fin32ToWord n) % 2 = 0 ∧ p (fin32ToWord n))).image fin32ToWord := by
  ext w
  simp only [Finset.mem_filter, mem_evenWords5_iff, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hev, hp⟩
    refine ⟨wordToFin32 w, ?_, fin32ToWord_wordToFin32 w⟩
    rw [fin32ToWord_wordToFin32]
    exact ⟨hev, hp⟩
  · rintro ⟨n, ⟨hev, hp⟩, rfl⟩
    exact ⟨hev, hp⟩

theorem smMultipletWords_card (m : SMMultipletKind) :
    (smMultipletWords m).card = (smMultipletSpecOf m).dim := by
  rw [smMultipletWords, filter_evenWords5_eq_image,
    Finset.card_image_of_injective _ fin32ToWord_injective]
  cases m <;> decide

theorem smMultipletWords_hypercharge_and_casimir (m : SMMultipletKind) {w : BitWord5}
    (hw : w ∈ smMultipletWords m) :
    chiralPlusProj (fockBasis w) = fockBasis w ∧
    hyperchargeOp (fockBasis w) = ((smMultipletSpecOf m).hypercharge : ℂ) • fockBasis w ∧
    casimirSU3 (fockBasis w) = ((smMultipletSpecOf m).casimirSU3 : ℂ) • fockBasis w := by
  simp only [smMultipletWords, Finset.mem_filter] at hw
  rcases hw with ⟨heven, hnc, hnw⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [chiralPlusProj_fockBasis]; simp [heven]
  · rw [hyperchargeOp_fockBasis, wordHyperchargeQ, hnc, hnw]
    cases m <;> simp [smMultipletSpecOf] <;> norm_num
  · rw [casimirSU3_fockBasis, hnc]
    cases m <;> simp [smMultipletSpecOf]

/-- Exact multiplet dimension sum `1 + 3 + 6 + 1 + 2 + 3 = 16` and Casimir counts
`4` singlets (`C₂ = 0`) + `12` triplets/antitriplets (`C₂ = 4/3`) on `evenWords5`. -/
theorem evenWords5_smMultiplet_partition :
    (smMultipletWords .s0_singlet).card = 1 ∧
    (smMultipletWords .bab_antidown).card = 3 ∧
    (smMultipletWords .baa_quarkDoublet).card = 6 ∧
    (smMultipletWords .b45_positron).card = 1 ∧
    (smMultipletWords .va_leptonDoublet).card = 2 ∧
    (smMultipletWords .vc_upAntiquark).card = 3 ∧
    1 + 3 + 6 + 1 + 2 + 3 = evenWords5.card ∧
    (evenWords5.filter (fun w => wordNc w = 0 ∨ wordNc w = 3)).card = 4 ∧
    (evenWords5.filter (fun w => wordNc w = 1 ∨ wordNc w = 2)).card = 12 := by
  refine ⟨smMultipletWords_card .s0_singlet,
    smMultipletWords_card .bab_antidown,
    smMultipletWords_card .baa_quarkDoublet,
    smMultipletWords_card .b45_positron,
    smMultipletWords_card .va_leptonDoublet,
    smMultipletWords_card .vc_upAntiquark,
    ?_, ?_, ?_⟩
  · rw [evenWords5_card]
  · rw [filter_evenWords5_eq_image, Finset.card_image_of_injective _ fin32ToWord_injective]
    decide
  · rw [filter_evenWords5_eq_image, Finset.card_image_of_injective _ fin32ToWord_injective]
    decide

/-- Integer-scaled weak hypercharge `6 Y(w) = -2 n_c(w) + 3 n_w(w)` for fast kernel reduction. -/
def wordHypercharge6Z (w : BitWord5) : ℤ :=
  -2 * (wordNc w : ℤ) + 3 * (wordNw w : ℤ)

private lemma wordHyperchargeQ_eq_div6 (w : BitWord5) :
    wordHyperchargeQ w = (wordHypercharge6Z w : ℚ) / 6 := by
  unfold wordHyperchargeQ wordHypercharge6Z
  push_cast
  ring

/-- All 5 one-generation Standard Model gauge/gravitational anomaly cancellations on `16_+`:
1. Gravitational `Tr_{16_+}(Y) = 0`,
2. Cubic hypercharge `Tr_{16_+}(Y³) = 0`,
3. Mixed `SU(3)_c² × U(1)_Y` (`∑_{n_c ∈ {1,2}} Y = 0`),
4. Mixed `SU(2)_L² × U(1)_Y` (`∑_{n_w = 1} Y = 0`),
5. Pure `[SU(3)_c]³` (`#{n_c = 1} - #{n_c = 2} = 0`). -/
theorem sm_16plus_five_anomaly_cancellations :
    (∑ w ∈ evenWords5, wordHyperchargeQ w) = 0 ∧
    (∑ w ∈ evenWords5, wordHyperchargeQ w ^ 3) = 0 ∧
    (∑ w ∈ evenWords5.filter (fun w => wordNc w = 1 ∨ wordNc w = 2), wordHyperchargeQ w) = 0 ∧
    (∑ w ∈ evenWords5.filter (fun w => wordNw w = 1), wordHyperchargeQ w) = 0 ∧
    ((evenWords5.filter (fun w => wordNc w = 1)).card : ℤ) -
      ((evenWords5.filter (fun w => wordNc w = 2)).card : ℤ) = 0 := by
  have hz1 : (∑ n ∈ Finset.univ.filter (fun n : Fin 32 =>
      wordPopcount (fin32ToWord n) % 2 = 0), wordHypercharge6Z (fin32ToWord n)) = 0 := by
    decide
  have hz2 : (∑ n ∈ Finset.univ.filter (fun n : Fin 32 =>
      wordPopcount (fin32ToWord n) % 2 = 0), wordHypercharge6Z (fin32ToWord n) ^ 3) = 0 := by
    decide
  have hz3 : (∑ n ∈ Finset.univ.filter (fun n : Fin 32 =>
      wordPopcount (fin32ToWord n) % 2 = 0 ∧
        (wordNc (fin32ToWord n) = 1 ∨ wordNc (fin32ToWord n) = 2)),
      wordHypercharge6Z (fin32ToWord n)) = 0 := by
    decide
  have hz4 : (∑ n ∈ Finset.univ.filter (fun n : Fin 32 =>
      wordPopcount (fin32ToWord n) % 2 = 0 ∧ wordNw (fin32ToWord n) = 1),
      wordHypercharge6Z (fin32ToWord n)) = 0 := by
    decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [evenWords5, Finset.sum_image (fun _ _ _ _ h => fin32ToWord_injective h)]
    simp_rw [wordHyperchargeQ_eq_div6, ← Finset.sum_div]
    norm_cast
  · rw [evenWords5, Finset.sum_image (fun _ _ _ _ h => fin32ToWord_injective h)]
    have hpow : ∀ n : Fin 32,
        wordHyperchargeQ (fin32ToWord n) ^ 3 =
          ((wordHypercharge6Z (fin32ToWord n) ^ 3 : ℤ) : ℚ) / 216 := by
      intro n
      rw [wordHyperchargeQ_eq_div6, div_pow]
      push_cast
      norm_num
    simp_rw [hpow, ← Finset.sum_div]
    norm_cast
  · rw [filter_evenWords5_eq_image,
      Finset.sum_image (fun _ _ _ _ h => fin32ToWord_injective h)]
    simp_rw [wordHyperchargeQ_eq_div6, ← Finset.sum_div]
    norm_cast
  · rw [filter_evenWords5_eq_image,
      Finset.sum_image (fun _ _ _ _ h => fin32ToWord_injective h)]
    simp_rw [wordHyperchargeQ_eq_div6, ← Finset.sum_div]
    norm_cast
  · rw [filter_evenWords5_eq_image, filter_evenWords5_eq_image,
      Finset.card_image_of_injective _ fin32ToWord_injective,
      Finset.card_image_of_injective _ fin32ToWord_injective]
    decide

/-- `S(U(3)_c × U(2)_L)` factor commutation & `Cl(5,5)` carrier link summary. -/
theorem spin10_sm_stabilizer_summary :
    (∀ a b : Fin 3, ∀ p q : Fin 2, E_c a b * E_w p q - E_w p q * E_c a b = 0) ∧
    (∀ a b : Fin 3, E_c a b * hyperchargeOp - hyperchargeOp * E_c a b = 0) ∧
    (∀ p q : Fin 2, E_w p q * hyperchargeOp - hyperchargeOp * E_w p q = 0) ∧
    (∀ a b : Fin 3, casimirSU3 * E_c a b - E_c a b * casimirSU3 = 0) ∧
    (2 ^ 2 * 2 ^ 8 = 2 ^ 10 ∧ 32 ^ 2 = 2 ^ 10 ∧ (1 + 1) + (3 + 3) = 8) :=
  ⟨E_c_comm_E_w, E_c_comm_Y, E_w_comm_Y, casimirSU3_comm_E_c,
    cl11_cl44_cl55_carrier_factorization.2.2.2.1,
    cl11_cl44_cl55_carrier_factorization.2.2.2.2.1,
    spin55_bivector_kkt_decomposition.2.2.2.2.2.2⟩

/-! ## 4. Real Split `Der(𝕆') = g_{2(2)}` Norm Orbits (`N(x) ∈ {+1, -1, 0}`) -/

private def nullVecIm : imOctSubmodule := ⟨octBasis 1 + octBasis 4, by simp [octBasis]⟩
private def e1VecIm : imOctSubmodule := ⟨octBasis 1, by simp [octBasis]⟩
private def e4VecIm : imOctSubmodule := ⟨octBasis 4, by simp [octBasis]⟩

theorem nullVecIm_nonzero_and_null :
    nullVecIm ≠ 0 ∧ octBasis 1 + octBasis 4 ≠ 0 ∧ octNorm (octBasis 1 + octBasis 4) = 0 := by
  have hne : octBasis 1 + octBasis 4 ≠ 0 := by
    intro h
    have h1 := congrFun h 1
    simp [octBasis] at h1
  refine ⟨fun h => hne (congrArg Subtype.val h), hne, ?_⟩
  simp [octNorm, octBasis]

/-- Pointwise vector stabilizer `stabVec (e₁ + e₄)` of the null vector `e₁ + e₄` has `dim = 8`. -/
theorem finrank_stabVec_null :
    Module.finrank ℝ (stabVec (octBasis 1 + octBasis 4)) = 8 := by
  have hNull := (null_evVec_rank_nullity nullVecIm nullVecIm_nonzero_and_null.1
    nullVecIm_nonzero_and_null.2.2).2
  change Module.finrank ℝ (stabVec (octBasis 1 + octBasis 4)).toSubmodule = 8
  rw [show octBasis 1 + octBasis 4 = nullVecIm.1 from rfl, stabVec_toSubmodule_eq_ker]
  exact hNull

/-- Explicit Trap T16 noncommutativity witness in `Der(𝕆') = g_{2(2)}`:
`[J, T₁] = T₂ ≠ 0`. -/
theorem derO'_noncomm_witness :
    g22CompactJ.1 * g22CenterT1.1 ≠ g22CenterT1.1 * g22CompactJ.1 := by
  intro h
  have hbr : ⁅g22CompactJ, g22CenterT1⁆ = 0 := by
    apply Subtype.ext
    rw [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket]
    exact sub_eq_zero.mpr h
  rw [g22E2_bracket_J_T1] at hbr
  have h12 := congrFun (congrArg (fun D : DerO' => D.1 (octBasis 2)) hbr) 1
  change toEndIntG2 g22T2MatInt (octBasis 2) 1 = 0 at h12
  rw [toEndIntG2_apply_basis] at h12
  simp [g22T2MatInt] at h12

/-- **Real Split `Der(𝕆') = g_{2(2)}` Norm-Orbit Trichotomy Theorem**:
1. Positive norm `N(e₁) = +1 > 0` → `stabVec_e1 ≅ su(2,1)` (`dim = 8`, `14 = 6 + 8`);
2. Negative norm `N(e₄) = -1 < 0` → `stabVec_e4 ≅ sl(3,ℝ)` (`dim = 8`, `14 = 6 + 8`);
3. Null orbit `N(e₁ + e₄) = 0` (`e₁ + e₄ ≠ 0`) → `stabVec (e₁ + e₄)` (`dim = 8`, `14 = 6 + 8`)
   and projective line stabilizer `stabLine_null = p₁` (`dim = 9`, `14 = 5 + 9`), containing
   `wignerE2_g22 = so(2) ⋉ Z(n₅)` (`dim = 3`, Killing form `diag(-2, 0, 0)`) with rank-2
   square-zero central translations `T ∈ Z(n₅)`. -/
theorem g22_norm_orbit_stabilizer_trichotomy :
    Module.finrank ℝ DerO' = 14 ∧
    (octNorm (octBasis 1) = 1 ∧ Module.finrank ℝ stabVec_e1 = 8 ∧
      Module.finrank ℝ (LinearMap.range (evVec e1VecIm)) = 6) ∧
    (octNorm (octBasis 4) = -1 ∧ Module.finrank ℝ stabVec_e4 = 8 ∧
      Module.finrank ℝ (LinearMap.range (evVec e4VecIm)) = 6) ∧
    (octNorm (octBasis 1 + octBasis 4) = 0 ∧ octBasis 1 + octBasis 4 ≠ 0 ∧
      Module.finrank ℝ (stabVec (octBasis 1 + octBasis 4)) = 8 ∧
      Module.finrank ℝ stabLine_null = 9 ∧
      Module.finrank ℝ (LinearMap.range (evLine nullVecIm)) = 5 ∧
      wignerE2_g22 ≤ stabLine_null ∧
      Module.finrank ℝ wignerE2_g22 = 3) := by
  have he1_norm : octNorm (octBasis 1) = 1 := by simp [octNorm, octBasis]
  have he4_norm : octNorm (octBasis 4) = -1 := by simp [octNorm, octBasis]
  have he1_rk := (nonnull_evVec_rank_nullity e1VecIm (by simp [e1VecIm, octNorm, octBasis])).1
  have he4_rk := (nonnull_evVec_rank_nullity e4VecIm (by simp [e4VecIm, octNorm, octBasis])).1
  have hnull_rk := (null_evLine_rank_nullity nullVecIm nullVecIm_nonzero_and_null.1
    nullVecIm_nonzero_and_null.2.2).1
  refine ⟨finrank_derO',
    ⟨he1_norm, finrank_stabVec_e1, he1_rk⟩,
    ⟨he4_norm, finrank_stabVec_e4, he4_rk⟩,
    ⟨nullVecIm_nonzero_and_null.2.2, nullVecIm_nonzero_and_null.2.1,
      finrank_stabVec_null, finrank_stabLine_null, hnull_rk,
      wignerE2_g22_le_p1, finrank_wignerE2_g22⟩⟩

end InfoGeometry.Nuclear.LittleGroupWignerInternalBridge
