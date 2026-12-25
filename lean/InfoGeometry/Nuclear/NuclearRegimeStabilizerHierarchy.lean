/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.PureMath.GradedKillingRadicalPairing
import InfoGeometry.PureMath.StructureConstantVielbeinScaleBridge
import InfoGeometry.PureMath.ReductiveHomogeneousNomizuSuperGrassmannian
import InfoGeometry.PureMath.ThoulessHemisphereLegendreHierarchy
import InfoGeometry.PureMath.LangerDefinitizableIndexBound
import InfoGeometry.PureMath.WignerLittleGroupProjection
import InfoGeometry.Algebraic.GoldstoneThoulessValatinDrazin
import InfoGeometry.Algebraic.LangerDefinitizableKreinBridge
import InfoGeometry.Analytic.LogSumExpVariancePositivity
import InfoGeometry.Canonical.SouriauMassieuHessianBridge
import InfoGeometry.Canonical.SouriauMassieuLogSumExpFisher
import InfoGeometry.Nuclear.DiracWaleckaMeanFieldCarrier
import InfoGeometry.Nuclear.RelativisticNambuPeirceKreinRHB
import InfoGeometry.Nuclear.TriaxialPRMRealD2Bridge
import InfoGeometry.Physics.ChiralTiltedAxisCranking
import InfoGeometry.Physics.CovariantSouriauPoincarePairing
import InfoGeometry.Thermodynamics.SouriauNuclearThermodynamicsKernel
import InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge

set_option autoImplicit false

/-!
# Nuclear Regime Stabilizer Hierarchy and Souriau Symmetry-Adapted Blocks

Formalizes Milestone M2 (R2) for all six `ge64-model` nuclear RHB/QRPA regimes
(`doublyMagicSpherical`, `semiMagicSuperfluid`, `axialDeformed`, `triaxialStatic`,
`zAxisCranked`, `tiltedChiralCranked`) and the Souriau temperature stabilizer `H_β`:

1. **Ambient Nuclear Symmetry Group `G` and Six-Regime Stabilizer Hierarchy `H_MF`**:
   Enumerates the 11 ambient generators `(P_x, P_y, P_z, J_x, J_y, J_z, P, T, R_z, N_p, N_n)`
   and proves the strict containment chain of unbroken mean-field stabilizers `H_MF` across all
   six nuclear regimes.
2. **Symplectic Index-2 Drazin Radical (`Q_rad`) and Goldstone–Thouless–Valatin Inertias**:
   Constructs a concrete block-diagonal symplectic QRPA operator `SymplecticIndex2Drazin` over
   `Fin m × Fin 2 → ℝ` realizing every broken continuous generator in `G / H_MF` as an exact
   Goldstone–Thouless–Valatin Jordan chain `(q_a, u_a)` inside `Q_rad = I - P_core` with positive
   inertia `ω(q_a, u_a) > 0`, decoupled from the massive core `P_core`, together with complex
   Langer-definitizable Krein index `≤ 2` (`LangerDefinitizableKreinBridge`,
   `LangerDefinitizableIndexBound`).
3. **Genuine Operator/Matrix Block Structure (`[H_RHB, B_proj] = 0` vs `[H_tilt, R_z] ≠ 0`)**:
   - Parity `γ⁰` commutation for static `DiracWaleckaPotential` mean fields (`V_vec = 0`) and
     `(++, -+, +-, --)` Nambu–Dirac Peirce `0⁺` pairing selection (`RelativisticNambuPeirceKreinRHB`).
   - Triaxial `D₂` projector commutation `[P_{D₂}, H_PRM] = 0` (`TriaxialPRMRealD2Bridge`) with
     3 positive principal moments of inertia `(I_x, I_y, I_z)`.
   - `z`-axis cranked signature decoupling `[H_z, R_z] = 0` on both complex Nambu
     `tiltedRouthian` and 4×4 `waleckaHamiltonian` (`V_x = V_y = 0, V_z ≠ 0`), contrasted with
     explicit non-commutativity `[H_tilt, R_z] ≠ 0` for tilted/chiral cranking
     (`ChiralTiltedAxisCranking`).
4. **Souriau Temperature Vector `β` & Stabilizer `H_β` (`H_MF ∩ H_β`)**:
   Bridges `NuclearThermalControls`, `nuclearNaturalCoordinates`, `souriauVec`, and
   `restFrameSouriauTemp` with the coadjoint stabilizer `H_β ⊂ SO(3)` (`kksForm Ω *ᵥ n = 0` /
   `[kksForm Ω, kksForm n] = 0`), tabulates `H_MF ∩ H_β` across all 6 regimes, and proves the
   **Souriau Symmetry-Adapted Block Theorem** combining `bkmMetric_psd`, 2-charge
   `charge_covariance_psd`, `RegimeBlockStructure`, and `goldstone_thouless_valatin_same_operator`.
-/

noncomputable section

namespace InfoGeometry.Nuclear.NuclearRegimeStabilizerHierarchy

open scoped BigOperators Matrix
open InfoGeometry.PureMath.GradedKillingRadicalPairing
open InfoGeometry.PureMath.StructureConstantVielbeinScaleBridge
open InfoGeometry.PureMath.ReductiveHomogeneousNomizuSuperGrassmannian
open InfoGeometry.PureMath.ThoulessHemisphereLegendreHierarchy
open InfoGeometry.PureMath.LangerDefinitizableIndexBound
open InfoGeometry.PureMath.WignerLittleGroupProjection
open InfoGeometry.Algebraic.GoldstoneThoulessValatinDrazin
open InfoGeometry.Algebraic.LangerDefinitizableKreinBridge
open InfoGeometry.Analytic
open InfoGeometry.Canonical.SouriauMassieuHessianBridge
open InfoGeometry.Canonical.SouriauMassieuLogSumExpFisher
open InfoGeometry.Nuclear.DiracWaleckaMeanFieldCarrier
open InfoGeometry.Nuclear.RelativisticNambuPeirceKreinRHB
open InfoGeometry.Nuclear.TriaxialPRMRealD2Bridge
open InfoGeometry.Physics.ChiralTiltedAxisCranking
open InfoGeometry.Physics.CovariantSouriauPoincarePairing
open InfoGeometry.Thermodynamics.SouriauNuclearThermodynamicsKernel
open InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge
open InfoGeometry.Clifford.DiracPauliGamma
open InfoGeometry.Clifford.DiracCl13KreinCayleyCPT

/-! ## Section 1: T16 Non-Commutativity Witnesses & Ambient Nuclear Symmetries -/

/-- Explicit Trap T16 non-commutativity witness for `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem matrix2_real_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A :=
  InfoGeometry.PureMath.StructureConstantVielbeinScaleBridge.mat2_real_noncomm

/-- Explicit Trap T16 non-commutativity witness for `Matrix (Fin 3) (Fin 3) ℝ`. -/
theorem matrix3_real_noncomm_witness :
    ∃ A B : Matrix (Fin 3) (Fin 3) ℝ, A * B ≠ B * A :=
  InfoGeometry.PureMath.ReductiveHomogeneousNomizuSuperGrassmannian.mat3_real_noncomm

/-- Explicit Trap T16 non-commutativity witness for `Matrix (Fin 4) (Fin 4) ℝ`. -/
theorem matrix4_real_noncomm_witness :
    ∃ A B : Matrix (Fin 4) (Fin 4) ℝ, A * B ≠ B * A :=
  ⟨mat4RE01, mat4RE10, matrix4R_noncommute⟩

/-- Explicit Trap T16 non-commutativity witness for `Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem matrix2_complex_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A := by
  refine ⟨!![0, 1; 1, 0], !![1, 0; 0, -1], ?_⟩
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h01
  norm_num at h01

/-- Explicit Trap T16 non-commutativity witness for `Matrix (Fin 4) (Fin 4) ℂ`. -/
theorem matrix4_complex_noncomm_witness :
    ∃ A B : Matrix (Fin 4) (Fin 4) ℂ, A * B ≠ B * A :=
  walecka_diracMatrix_noncommutative

/-- Explicit Trap T16 non-commutativity witness for `Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ`. -/
theorem matrix2sum2_complex_noncomm_witness :
    ∃ A B : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ, A * B ≠ B * A := by
  refine ⟨crankingOpC !![0, 1; 1, 0], crankingOpC !![1, 0; 0, -1], ?_⟩
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ =>
    M (Sum.inl 0) (Sum.inl 1)) h
  simp [crankingOpC, Matrix.mul_apply, Fin.sum_univ_two] at h01
  norm_num at h01

/-- The 11 ambient symmetry generators of the nuclear RHB/QRPA group `G`:
    translations `(P_x, P_y, P_z)`, rotations `(J_x, J_y, J_z)`, discrete parity `P`,
    time-reversal `T`, signature `R_z = exp(-i π J_z)`, and particle numbers `(N_p, N_n)`. -/
inductive AmbientGenerator
  | px
  | py
  | pz
  | jx
  | jy
  | jz
  | parityP
  | timeRevT
  | sigRz
  | numP
  | numN
  deriving DecidableEq, Repr

/-- Whether an ambient generator is continuous (yielding a QRPA Goldstone zero mode when broken)
    rather than discrete (`P, T, R_z`). -/
def isContinuousGenerator : AmbientGenerator → Bool
  | .px => true
  | .py => true
  | .pz => true
  | .jx => true
  | .jy => true
  | .jz => true
  | .parityP => false
  | .timeRevT => false
  | .sigRz => false
  | .numP => true
  | .numN => true

/-- Equivalence between `AmbientGenerator` and `Fin 11`. -/
def ambientGeneratorEquivFin11 : AmbientGenerator ≃ Fin 11 where
  toFun
    | .px => 0
    | .py => 1
    | .pz => 2
    | .jx => 3
    | .jy => 4
    | .jz => 5
    | .parityP => 6
    | .timeRevT => 7
    | .sigRz => 8
    | .numP => 9
    | .numN => 10
  invFun i :=
    match i.val with
    | 0 => .px
    | 1 => .py
    | 2 => .pz
    | 3 => .jx
    | 4 => .jy
    | 5 => .jz
    | 6 => .parityP
    | 7 => .timeRevT
    | 8 => .sigRz
    | 9 => .numP
    | _ => .numN
  left_inv g := by cases g <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype AmbientGenerator :=
  Fintype.ofEquiv (Fin 11) ambientGeneratorEquivFin11.symm

/-- Enumeration of the six `ge64-model` nuclear RHB/QRPA symmetry regimes. -/
inductive NuclearRegimeId
  | doublyMagicSpherical   -- 16O, 40Ca, 208Pb
  | semiMagicSuperfluid    -- 120Sn
  | axialDeformed          -- 68Se, 72Kr (static)
  | triaxialStatic         -- 64Ge_triax30
  | zAxisCranked           -- 64Ge_z, 68Se_z, 72Kr_z
  | tiltedChiralCranked    -- 64Ge_tilt, 134Pr
  deriving DecidableEq, Repr

/-- Block-diagonal algebraic structure induced by a regime's unbroken stabilizer. -/
inductive RegimeBlockStructure
  | sphericalJPiTau
  | sphericalJPiSuperfluid
  | axialKPi
  | triaxialD2h
  | crankedSignatureRzDecoupled
  | coupledFullNambuKrein
  deriving DecidableEq, Repr

/-- Surviving stabilizer generators `H_MF ⊂ G` for each nuclear regime. -/
def survivingGenerators : NuclearRegimeId → AmbientGenerator → Bool
  | .doublyMagicSpherical, g =>
      match g with
      | .px | .py | .pz => false
      | _ => true
  | .semiMagicSuperfluid, g =>
      match g with
      | .px | .py | .pz | .numN => false
      | _ => true
  | .axialDeformed, g =>
      match g with
      | .jz | .parityP | .timeRevT | .sigRz => true
      | _ => false
  | .triaxialStatic, g =>
      match g with
      | .parityP | .timeRevT | .sigRz => true
      | _ => false
  | .zAxisCranked, g =>
      match g with
      | .parityP | .sigRz => true
      | _ => false
  | .tiltedChiralCranked, g =>
      match g with
      | .parityP => true
      | _ => false

/-- Broken generators `G / H_MF` for each nuclear regime. -/
def brokenGenerators (r : NuclearRegimeId) (g : AmbientGenerator) : Bool :=
  !survivingGenerators r g

/-- Continuous broken generators in `G / H_MF` entering the QRPA Drazin radical `Q_rad`. -/
def brokenContinuousGenerators (r : NuclearRegimeId) (g : AmbientGenerator) : Bool :=
  brokenGenerators r g && isContinuousGenerator g

/-- Block structure assigned to each regime. -/
def regimeBlockStructure : NuclearRegimeId → RegimeBlockStructure
  | .doublyMagicSpherical => .sphericalJPiTau
  | .semiMagicSuperfluid => .sphericalJPiSuperfluid
  | .axialDeformed => .axialKPi
  | .triaxialStatic => .triaxialD2h
  | .zAxisCranked => .crankedSignatureRzDecoupled
  | .tiltedChiralCranked => .coupledFullNambuKrein

/-- List of all 11 ambient generators for exact finite counting. -/
def allAmbientGenerators : List AmbientGenerator :=
  [.px, .py, .pz, .jx, .jy, .jz, .parityP, .timeRevT, .sigRz, .numP, .numN]

/-- Exact count of surviving stabilizer generators in `H_MF`. -/
def survivingGeneratorCount (r : NuclearRegimeId) : Nat :=
  (allAmbientGenerators.filter (survivingGenerators r)).length

/-- Exact count of continuous broken generators `dim(G / H_MF)_cont` entering `Q_rad`. -/
def brokenContinuousCount (r : NuclearRegimeId) : Nat :=
  (allAmbientGenerators.filter (brokenContinuousGenerators r)).length

/-- Exact count of broken rotational Goldstone modes `(J_x, J_y, J_z)` in `Q_rad`. -/
def brokenRotationalCount (r : NuclearRegimeId) : Nat :=
  ([AmbientGenerator.jx, .jy, .jz].filter (brokenGenerators r)).length

/-- Exact count of broken pairing gauge Goldstone modes `(N_p, N_n)` in `Q_rad`. -/
def brokenPairingCount (r : NuclearRegimeId) : Nat :=
  ([AmbientGenerator.numP, .numN].filter (brokenGenerators r)).length

/-- Exact stabilizer counts across the six `ge64-model` nuclear regimes. -/
theorem regime_stabilizer_counts :
    survivingGeneratorCount .doublyMagicSpherical = 8 ∧
    survivingGeneratorCount .semiMagicSuperfluid = 7 ∧
    survivingGeneratorCount .axialDeformed = 4 ∧
    survivingGeneratorCount .triaxialStatic = 3 ∧
    survivingGeneratorCount .zAxisCranked = 2 ∧
    survivingGeneratorCount .tiltedChiralCranked = 1 := by
  decide

/-- Exact continuous Goldstone mode counts `dim(G / H_MF)_cont` and rotational/pairing splits. -/
theorem regime_goldstone_mode_counts :
    (brokenContinuousCount .doublyMagicSpherical = 3 ∧
      brokenRotationalCount .doublyMagicSpherical = 0 ∧
      brokenPairingCount .doublyMagicSpherical = 0) ∧
    (brokenContinuousCount .semiMagicSuperfluid = 4 ∧
      brokenRotationalCount .semiMagicSuperfluid = 0 ∧
      brokenPairingCount .semiMagicSuperfluid = 1) ∧
    (brokenContinuousCount .axialDeformed = 7 ∧
      brokenRotationalCount .axialDeformed = 2 ∧
      brokenPairingCount .axialDeformed = 2) ∧
    (brokenContinuousCount .triaxialStatic = 8 ∧
      brokenRotationalCount .triaxialStatic = 3 ∧
      brokenPairingCount .triaxialStatic = 2) ∧
    (brokenContinuousCount .zAxisCranked = 8 ∧
      brokenRotationalCount .zAxisCranked = 3 ∧
      brokenPairingCount .zAxisCranked = 2) ∧
    (brokenContinuousCount .tiltedChiralCranked = 8 ∧
      brokenRotationalCount .tiltedChiralCranked = 3 ∧
      brokenPairingCount .tiltedChiralCranked = 2) := by
  decide

/-- Strict containment hierarchy of the surviving mean-field stabilizers across all 6 regimes:
    `tiltedChiralCranked ⊂ zAxisCranked ⊂ triaxialStatic ⊂ axialDeformed ⊂ semiMagicSuperfluid
    ⊂ doublyMagicSpherical`. -/
theorem regime_stabilizer_strict_chain :
    (∀ g, survivingGenerators .tiltedChiralCranked g = true →
      survivingGenerators .zAxisCranked g = true) ∧
    survivingGenerators .zAxisCranked .sigRz = true ∧
    survivingGenerators .tiltedChiralCranked .sigRz = false ∧
    (∀ g, survivingGenerators .zAxisCranked g = true →
      survivingGenerators .triaxialStatic g = true) ∧
    survivingGenerators .triaxialStatic .timeRevT = true ∧
    survivingGenerators .zAxisCranked .timeRevT = false ∧
    (∀ g, survivingGenerators .triaxialStatic g = true →
      survivingGenerators .axialDeformed g = true) ∧
    survivingGenerators .axialDeformed .jz = true ∧
    survivingGenerators .triaxialStatic .jz = false ∧
    (∀ g, survivingGenerators .axialDeformed g = true →
      survivingGenerators .semiMagicSuperfluid g = true) ∧
    survivingGenerators .semiMagicSuperfluid .jx = true ∧
    survivingGenerators .axialDeformed .jx = false ∧
    (∀ g, survivingGenerators .semiMagicSuperfluid g = true →
      survivingGenerators .doublyMagicSpherical g = true) ∧
    survivingGenerators .doublyMagicSpherical .numN = true ∧
    survivingGenerators .semiMagicSuperfluid .numN = false := by
  refine ⟨?_, rfl, rfl, ?_, rfl, rfl, ?_, rfl, rfl, ?_, rfl, rfl, ?_, rfl, rfl⟩ <;>
    (intro g hg; cases g <;> simp [survivingGenerators] at hg ⊢)

/-! ## Section 2: Concrete Symplectic Index-2 Drazin QRPA Space (`Q_rad`, `P_core`) -/

/-- Canonical Darboux symplectic form on `Fin m × Fin 2 → ℝ`:
    `ω(x, y) = ∑ k, (x(k, 0) y(k, 1) - x(k, 1) y(k, 0))`. -/
def canonicalSympForm (m : ℕ) :
    (Fin m × Fin 2 → ℝ) →ₗ[ℝ] (Fin m × Fin 2 → ℝ) →ₗ[ℝ] ℝ where
  toFun x :=
    { toFun := fun y => ∑ k : Fin m, (x (k, 0) * y (k, 1) - x (k, 1) * y (k, 0))
      map_add' := fun y₁ y₂ => by
        simp only [Pi.add_apply]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      map_smul' := fun c y => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring }
  map_add' x₁ x₂ := by
    refine LinearMap.ext fun y => ?_
    change ∑ k : Fin m, ((x₁ (k, 0) + x₂ (k, 0)) * y (k, 1) -
        (x₁ (k, 1) + x₂ (k, 1)) * y (k, 0)) =
      (∑ k : Fin m, (x₁ (k, 0) * y (k, 1) - x₁ (k, 1) * y (k, 0))) +
        ∑ k : Fin m, (x₂ (k, 0) * y (k, 1) - x₂ (k, 1) * y (k, 0))
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  map_smul' c x := by
    refine LinearMap.ext fun y => ?_
    change ∑ k : Fin m, ((c * x (k, 0)) * y (k, 1) - (c * x (k, 1)) * y (k, 0)) =
      c * ∑ k : Fin m, (x (k, 0) * y (k, 1) - x (k, 1) * y (k, 0))
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring

theorem canonical_symp_form_alt (m : ℕ) (x : Fin m × Fin 2 → ℝ) :
    canonicalSympForm m x x = 0 := by
  simp only [canonicalSympForm, LinearMap.coe_mk, AddHom.coe_mk]
  refine Finset.sum_eq_zero fun k _ => by ring

theorem canonical_symp_form_nondegenerate (m : ℕ) (x : Fin m × Fin 2 → ℝ)
    (hx : ∀ y, canonicalSympForm m x y = 0) : x = 0 := by
  refine funext fun p => ?_
  rcases p with ⟨k, s⟩
  fin_cases s
  · have h := hx (fun q => if q = (k, 1) then 1 else 0)
    simp only [canonicalSympForm, LinearMap.coe_mk, AddHom.coe_mk] at h
    rw [Finset.sum_eq_single k] at h
    · simpa using h
    · intro b _ hb
      have h0 : (b, (0 : Fin 2)) ≠ (k, 1) := by intro heq; cases heq
      have h1 : (b, (1 : Fin 2)) ≠ (k, 1) := by
        intro heq; apply hb; exact (Prod.ext_iff.mp heq).1
      simp [h0, h1]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  · have h := hx (fun q => if q = (k, 0) then 1 else 0)
    simp only [canonicalSympForm, LinearMap.coe_mk, AddHom.coe_mk] at h
    rw [Finset.sum_eq_single k] at h
    · have hne : (1 : Fin 2) ≠ 0 := by decide
      simpa [hne] using h
    · intro b _ hb
      have h0 : (b, (0 : Fin 2)) ≠ (k, 0) := by
        intro heq; apply hb; exact (Prod.ext_iff.mp heq).1
      have h1 : (b, (1 : Fin 2)) ≠ (k, 0) := by intro heq; cases heq
      simp [h0, h1]
    · intro hk; exact absurd (Finset.mem_univ k) hk

/-- Block-diagonal QRPA linear-response operator `M` on `Fin m × Fin 2 → ℝ`:
    on block `k`, `M (v_{k,0}, v_{k,1}) = (b_k v_{k,1}, -a_k v_{k,0})`.
    Radical Goldstone blocks have `a_k = 0, b_k = μ_k = I_k⁻¹ > 0`;
    massive core blocks have `a_k > 0, b_k > 0`. -/
def blockQrpaMap {m : ℕ} (a b : Fin m → ℝ) : Module.End ℝ (Fin m × Fin 2 → ℝ) where
  toFun v p :=
    match p.2 with
    | ⟨0, _⟩ => b p.1 * v (p.1, 1)
    | ⟨1, _⟩ => -a p.1 * v (p.1, 0)
  map_add' v w := by
    refine funext fun ⟨k, s⟩ => ?_
    fin_cases s <;> simp [Pi.add_apply] <;> ring
  map_smul' c v := by
    refine funext fun ⟨k, s⟩ => ?_
    fin_cases s <;> simp [Pi.smul_apply, smul_eq_mul] <;> ring

/-- Canonical index-2 Drazin inverse `MD` of `blockQrpaMap a b`:
    zero on Goldstone radical blocks (`a_k = 0`) and `[[0, -a_k⁻¹], [b_k⁻¹, 0]]`
    on massive core blocks (`a_k ≠ 0`). -/
def blockQrpaDrazinInv {m : ℕ} (a b : Fin m → ℝ) : Module.End ℝ (Fin m × Fin 2 → ℝ) where
  toFun v p :=
    if a p.1 = 0 then 0 else
      match p.2 with
      | ⟨0, _⟩ => -(a p.1)⁻¹ * v (p.1, 1)
      | ⟨1, _⟩ => (b p.1)⁻¹ * v (p.1, 0)
  map_add' v w := by
    refine funext fun ⟨k, s⟩ => ?_
    change (if a k = 0 then 0 else
      match s with | ⟨0, _⟩ => -(a k)⁻¹ * (v + w) (k, 1) | ⟨1, _⟩ => (b k)⁻¹ * (v + w) (k, 0)) =
      (if a k = 0 then 0 else
        match s with | ⟨0, _⟩ => -(a k)⁻¹ * v (k, 1) | ⟨1, _⟩ => (b k)⁻¹ * v (k, 0)) +
      (if a k = 0 then 0 else
        match s with | ⟨0, _⟩ => -(a k)⁻¹ * w (k, 1) | ⟨1, _⟩ => (b k)⁻¹ * w (k, 0))
    by_cases ha : a k = 0 <;> fin_cases s <;> simp [ha] <;> ring
  map_smul' c v := by
    refine funext fun ⟨k, s⟩ => ?_
    change (if a k = 0 then 0 else
      match s with | ⟨0, _⟩ => -(a k)⁻¹ * (c • v) (k, 1) | ⟨1, _⟩ => (b k)⁻¹ * (c • v) (k, 0)) =
      c * (if a k = 0 then 0 else
        match s with | ⟨0, _⟩ => -(a k)⁻¹ * v (k, 1) | ⟨1, _⟩ => (b k)⁻¹ * v (k, 0))
    by_cases ha : a k = 0 <;> fin_cases s <;> simp [ha] <;> ring

theorem block_qrpa_map_ham {m : ℕ} (a b : Fin m → ℝ) (x y : Fin m × Fin 2 → ℝ) :
    canonicalSympForm m (blockQrpaMap a b x) y +
      canonicalSympForm m x (blockQrpaMap a b y) = 0 := by
  simp only [canonicalSympForm, LinearMap.coe_mk, AddHom.coe_mk, blockQrpaMap]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun k _ => ?_
  ring

theorem block_qrpa_map_is_drazin_inverse {m : ℕ} (a b : Fin m → ℝ)
    (hb_ne : ∀ k, b k ≠ 0) :
    InfoGeometry.Canonical.Drazin.IsDrazinInverse (blockQrpaMap a b) (blockQrpaDrazinInv a b) 2 := by
  refine InfoGeometry.Canonical.Drazin.IsDrazinInverse.mk ?_ ?_ ?_
  · refine LinearMap.ext fun v => funext fun ⟨k, s⟩ => ?_
    change blockQrpaMap a b (blockQrpaDrazinInv a b v) (k, s) =
      blockQrpaDrazinInv a b (blockQrpaMap a b v) (k, s)
    by_cases ha : a k = 0
    · fin_cases s <;> simp [blockQrpaMap, blockQrpaDrazinInv, ha]
    · fin_cases s <;> simp [blockQrpaMap, blockQrpaDrazinInv, ha, hb_ne k, neg_mul, mul_neg]
  · refine LinearMap.ext fun v => funext fun ⟨k, s⟩ => ?_
    change blockQrpaDrazinInv a b (blockQrpaMap a b (blockQrpaDrazinInv a b v)) (k, s) =
      blockQrpaDrazinInv a b v (k, s)
    by_cases ha : a k = 0
    · fin_cases s <;> simp [blockQrpaMap, blockQrpaDrazinInv, ha]
    · fin_cases s <;> simp [blockQrpaMap, blockQrpaDrazinInv, ha, hb_ne k, neg_mul, mul_neg]
  · refine LinearMap.ext fun v => funext fun ⟨k, s⟩ => ?_
    change blockQrpaMap a b (blockQrpaMap a b (blockQrpaMap a b (blockQrpaDrazinInv a b v)))
        (k, s) =
      blockQrpaMap a b (blockQrpaMap a b v) (k, s)
    by_cases ha : a k = 0
    · fin_cases s <;> simp [blockQrpaMap, blockQrpaDrazinInv, ha]
    · fin_cases s <;> simp [blockQrpaMap, blockQrpaDrazinInv, ha, hb_ne k, neg_mul, mul_neg]

/-- Constructive `SymplecticIndex2Drazin` package for a block-diagonal QRPA system with
    `a_k = 0` on Goldstone radical blocks and `a_k ≠ 0` on massive core blocks. -/
def mkBlockSymplecticDrazin {m : ℕ} (a b : Fin m → ℝ) (hb_ne : ∀ k, b k ≠ 0) :
    SymplecticIndex2Drazin ℝ (Fin m × Fin 2 → ℝ) where
  M := blockQrpaMap a b
  MD := blockQrpaDrazinInv a b
  drazin := block_qrpa_map_is_drazin_inverse a b hb_ne
  ω := canonicalSympForm m
  ω_alt := canonical_symp_form_alt m
  ω_nondegenerate := canonical_symp_form_nondegenerate m
  ham := block_qrpa_map_ham a b

/-- Canonical Goldstone basis vector `q_k = e_{k,0}` for block `k : Fin m`. -/
def goldstoneBasisVec {m : ℕ} (k : Fin m) : Fin m × Fin 2 → ℝ :=
  fun p => if p = (k, 0) then 1 else 0

/-- Canonical Thouless–Valatin cranking partner `u_k = (b_k)⁻¹ • e_{k,1}` for block `k : Fin m`. -/
def crankingPartnerVec {m : ℕ} (b : Fin m → ℝ) (k : Fin m) : Fin m × Fin 2 → ℝ :=
  fun p => if p = (k, 1) then (b k)⁻¹ else 0

theorem goldstone_basis_vec_ne_zero {m : ℕ} (k : Fin m) :
    goldstoneBasisVec k ≠ 0 := by
  intro h
  have hk := congrFun h (k, 0)
  simp [goldstoneBasisVec] at hk

/-- Every radical block (`a_k = 0, b_k = μ_k = I_k⁻¹ > 0`) satisfies the full
    Goldstone–Thouless–Valatin–Drazin theorem: `q_k ∈ ker M`, `M u_k = q_k`,
    both `q_k, u_k` lie in `range Q_rad` (`Q_rad = I - P_core`), and the Thouless–Valatin
    inertia is `ω(q_k, u_k) = (b_k)⁻¹ = I_k > 0`. -/
theorem block_symplectic_drazin_goldstone_partner {m : ℕ} (a b : Fin m → ℝ)
    (hb_ne : ∀ j, b j ≠ 0) (k : Fin m) (ha : a k = 0) :
    let S := mkBlockSymplecticDrazin a b hb_ne
    let q := goldstoneBasisVec k
    let u := crankingPartnerVec b k
    S.M q = 0 ∧ S.M u = q ∧
    S.Qrad q = q ∧ S.Pcore q = 0 ∧ S.Nrad q = 0 ∧
    S.Qrad u = u ∧ S.Pcore u = 0 ∧ S.Nrad u = q ∧
    S.ω q u = (b k)⁻¹ := by
  intro S q u
  have hMq : S.M q = 0 := by
    refine funext fun ⟨j, s⟩ => ?_
    change blockQrpaMap a b q (j, s) = 0
    by_cases hj : j = k
    · subst hj; fin_cases s <;> simp [blockQrpaMap, q, goldstoneBasisVec, ha]
    · fin_cases s <;> simp [blockQrpaMap, q, goldstoneBasisVec, hj]
  have hMu : S.M u = q := by
    refine funext fun ⟨j, s⟩ => ?_
    change blockQrpaMap a b u (j, s) = q (j, s)
    by_cases hj : j = k
    · subst hj; fin_cases s <;> simp [blockQrpaMap, q, u, goldstoneBasisVec,
        crankingPartnerVec, hb_ne j]
    · fin_cases s <;> simp [blockQrpaMap, q, u, goldstoneBasisVec, crankingPartnerVec, hj]
  have hgtv := S.goldstone_thouless_valatin_same_operator q u hMq hMu (goldstone_basis_vec_ne_zero k)
  have hω : S.ω q u = (b k)⁻¹ := by
    change canonicalSympForm m q u = (b k)⁻¹
    simp only [canonicalSympForm, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single k]
    · simp [q, u, goldstoneBasisVec, crankingPartnerVec]
    · intro j _ hj
      simp [q, u, goldstoneBasisVec, crankingPartnerVec, hj]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  exact ⟨hMq, hMu, hgtv.2.2.2.1, hgtv.2.2.2.2.1, hgtv.2.2.2.2.2.1,
    hgtv.2.2.2.2.2.2.1, hgtv.2.2.2.2.2.2.2.1, hgtv.2.2.2.2.2.2.2.2, hω⟩

/-- Complex Langer-definitizable Krein stability bridge for any complex QRPA operator
    `M = η * (Rᴴ * R)` (`ηᴴ = η, η² = 1`): Jordan index at `0` is `≤ 2` and every
    Goldstone chain head is strictly Krein-null (`kreinInner η q q = 0`). -/
theorem complex_qrpa_langer_krein_null_goldstone {n : ℕ}
    (η R : Matrix (Fin n) (Fin n) ℂ) (hη : ηᴴ = η) (hη_sq : η * η = 1)
    (q u : Fin n → ℂ)
    (hq : (η * (Rᴴ * R)) *ᵥ q = 0) (hu : (η * (Rᴴ * R)) *ᵥ u = q) :
    (∀ x : Fin n → ℂ,
      (η * (Rᴴ * R)) *ᵥ ((η * (Rᴴ * R)) *ᵥ ((η * (Rᴴ * R)) *ᵥ x)) = 0 →
      (η * (Rᴴ * R)) *ᵥ ((η * (Rᴴ * R)) *ᵥ x) = 0) ∧
    kreinInner η q q = 0 ∧
    0 ≤ (kreinInner η u ((η * (Rᴴ * R)) *ᵥ u)).re := by
  have hM_sa : kreinAdjoint η (η * (Rᴴ * R)) = η * (Rᴴ * R) :=
    kreinSelfAdjoint_of_eta_mul_hermitian η (Rᴴ * R) hη hη_sq (by simp)
  refine ⟨fun x hx => langer_index_le_two_of_psd η R hη hη_sq x hx, ?_, ?_⟩
  · exact langer_goldstone_jordan_is_krein_null η (η * (Rᴴ * R)) hη_sq hM_sa q u hq hu
  · exact (rpa_langer_definitizable_deg1 η R hη_sq u).2

/-! ## Section 3: Commutator Proofs & Operator Witnesses for the 6 Nuclear Regimes -/

/-- Spin-1/2 signature involution `R_z = diag(1, -1)` on 2-component orbital space `Fin 2`. -/
def sigRzMat2 : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 0; 0, -1]

/-- Pauli spin vector `J_k = (1/2) σ_k` on `Fin 2`. -/
def pauliSpin2 : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ
  | ⟨0, _⟩ => (1 / 2 : ℂ) • !![0, 1; 1, 0]
  | ⟨1, _⟩ => (1 / 2 : ℂ) • !![0, -Complex.I; Complex.I, 0]
  | ⟨2, _⟩ => (1 / 2 : ℂ) • !![1, 0; 0, -1]

theorem pauli_spin2_hermitian (k : Fin 3) : (pauliSpin2 k)ᴴ = pauliSpin2 k := by
  fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauliSpin2, Matrix.conjTranspose_apply]

/-- Nambu-lifted signature involution `R_z = diag(σ_z, -σ_z)` on `Fin 2 ⊕ Fin 2`. -/
def sigRzNambu4 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  Matrix.fromBlocks sigRzMat2 0 0 (-sigRzMat2)

theorem sig_rz_nambu4_sq : sigRzNambu4 * sigRzNambu4 = 1 := by
  simp only [sigRzNambu4, sigRzMat2, Matrix.fromBlocks_multiply]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    fin_cases i <;> fin_cases j <;>
    simp

/-- Orthogonal signature projectors `P_+ = (1 + R_z)/2` and `P_- = (1 - R_z)/2` on `Fin 2 ⊕ Fin 2`. -/
def sigProjPlus4 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  (1 / 2 : ℂ) • (1 + sigRzNambu4)

def sigProjMinus4 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  (1 / 2 : ℂ) • (1 - sigRzNambu4)

theorem sig_proj_ortho_complete :
    sigProjPlus4 * sigProjPlus4 = sigProjPlus4 ∧
    sigProjMinus4 * sigProjMinus4 = sigProjMinus4 ∧
    sigProjPlus4 * sigProjMinus4 = 0 ∧
    sigProjMinus4 * sigProjPlus4 = 0 ∧
    sigProjPlus4 + sigProjMinus4 = 1 := by
  have hsq : sigRzNambu4 * sigRzNambu4 = 1 := sig_rz_nambu4_sq
  have hpp : (1 + sigRzNambu4) * (1 + sigRzNambu4) = (2 : ℂ) • (1 + sigRzNambu4) := by
    calc (1 + sigRzNambu4) * (1 + sigRzNambu4)
        = 1 + sigRzNambu4 + sigRzNambu4 + sigRzNambu4 * sigRzNambu4 := by noncomm_ring
      _ = 1 + sigRzNambu4 + sigRzNambu4 + 1 := by rw [hsq]
      _ = (2 : ℂ) • (1 + sigRzNambu4) := by rw [two_smul]; abel
  have hmm : (1 - sigRzNambu4) * (1 - sigRzNambu4) = (2 : ℂ) • (1 - sigRzNambu4) := by
    calc (1 - sigRzNambu4) * (1 - sigRzNambu4)
        = 1 - sigRzNambu4 - sigRzNambu4 + sigRzNambu4 * sigRzNambu4 := by noncomm_ring
      _ = 1 - sigRzNambu4 - sigRzNambu4 + 1 := by rw [hsq]
      _ = (2 : ℂ) • (1 - sigRzNambu4) := by rw [two_smul]; abel
  have hpm : (1 + sigRzNambu4) * (1 - sigRzNambu4) = 0 := by
    calc (1 + sigRzNambu4) * (1 - sigRzNambu4)
        = 1 - sigRzNambu4 * sigRzNambu4 := by noncomm_ring
      _ = 0 := by rw [hsq, sub_self]
  have hmp : (1 - sigRzNambu4) * (1 + sigRzNambu4) = 0 := by
    calc (1 - sigRzNambu4) * (1 + sigRzNambu4)
        = 1 - sigRzNambu4 * sigRzNambu4 := by noncomm_ring
      _ = 0 := by rw [hsq, sub_self]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold sigProjPlus4
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hpp, smul_smul]
    norm_num
  · unfold sigProjMinus4
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hmm, smul_smul]
    norm_num
  · unfold sigProjPlus4 sigProjMinus4
    rw [Matrix.smul_mul, Matrix.mul_smul, hpm, smul_zero, smul_zero]
  · unfold sigProjPlus4 sigProjMinus4
    rw [Matrix.smul_mul, Matrix.mul_smul, hmp, smul_zero, smul_zero]
  · unfold sigProjPlus4 sigProjMinus4
    ext i j; simp; ring

/-- Signature-conserving base HFB Hamiltonian on `Fin 2 ⊕ Fin 2` with single-particle
    levels `(ε₊, ε₋)` and `0⁺` antisymmetric Kramer's-pair gap `del` (`Δ = del • i σ_y`). -/
def baseSignatureHfb (epsP epsM delP delM : ℝ) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  let del := delP + delM
  Matrix.fromBlocks
    !![(epsP : ℂ), 0; 0, (epsM : ℂ)]
    !![0, (del : ℂ); -(del : ℂ), 0]
    !![0, -(del : ℂ); (del : ℂ), 0]
    !![-(epsP : ℂ), 0; 0, -(epsM : ℂ)]

theorem is_complex_hfb_hamiltonian_base_signature_hfb (epsP epsM delP delM : ℝ) :
    IsComplexHfbHamiltonian (baseSignatureHfb epsP epsM delP delM) where
  herm := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      fin_cases i <;> fin_cases j <;>
      simp [baseSignatureHfb, Matrix.conjTranspose_apply]
  ph_odd := by
    simp only [baseSignatureHfb, sigmaXC, conjMat_fromBlocks, Matrix.fromBlocks_multiply,
      Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul, Matrix.mul_one, zero_add, add_zero]
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      fin_cases i <;> fin_cases j <;>
      simp [conjMat]

theorem base_signature_hfb_comm_sig_rz (epsP epsM delP delM : ℝ) :
    baseSignatureHfb epsP epsM delP delM * sigRzNambu4 =
      sigRzNambu4 * baseSignatureHfb epsP epsM delP delM := by
  simp only [baseSignatureHfb, sigRzNambu4, sigRzMat2, Matrix.fromBlocks_multiply]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    fin_cases i <;> fin_cases j <;>
    simp

private lemma proj_comm_zero_minus {n : Type*} [Fintype n] [DecidableEq n]
    (P Q H X : Matrix n n ℂ)
    (hPQ : P * Q = 0) (hHQ : (1 - X) * H = H * (1 - X))
    (hQ : Q = (1 / 2 : ℂ) • (1 - X)) :
    P * H * Q = 0 := by
  calc P * H * Q = P * (H * Q) := Matrix.mul_assoc P H Q
    _ = P * ((1 / 2 : ℂ) • (H * (1 - X))) := by rw [hQ, Matrix.mul_smul]
    _ = P * ((1 / 2 : ℂ) • ((1 - X) * H)) := by rw [← hHQ]
    _ = (1 / 2 : ℂ) • (P * ((1 - X) * H)) := by rw [Matrix.mul_smul]
    _ = (1 / 2 : ℂ) • ((P * (1 - X)) * H) := by rw [← Matrix.mul_assoc]
    _ = ((1 / 2 : ℂ) • (P * (1 - X))) * H := by rw [Matrix.smul_mul]
    _ = (P * ((1 / 2 : ℂ) • (1 - X))) * H := by rw [← Matrix.mul_smul]
    _ = (P * Q) * H := by rw [← hQ]
    _ = 0 := by rw [hPQ, Matrix.zero_mul]

private lemma proj_comm_zero_plus {n : Type*} [Fintype n] [DecidableEq n]
    (P Q H X : Matrix n n ℂ)
    (hPQ : P * Q = 0) (hHQ : (1 + X) * H = H * (1 + X))
    (hQ : Q = (1 / 2 : ℂ) • (1 + X)) :
    P * H * Q = 0 := by
  calc P * H * Q = P * (H * Q) := Matrix.mul_assoc P H Q
    _ = P * ((1 / 2 : ℂ) • (H * (1 + X))) := by rw [hQ, Matrix.mul_smul]
    _ = P * ((1 / 2 : ℂ) • ((1 + X) * H)) := by rw [← hHQ]
    _ = (1 / 2 : ℂ) • (P * ((1 + X) * H)) := by rw [Matrix.mul_smul]
    _ = (1 / 2 : ℂ) • ((P * (1 + X)) * H) := by rw [← Matrix.mul_assoc]
    _ = ((1 / 2 : ℂ) • (P * (1 + X))) * H := by rw [Matrix.smul_mul]
    _ = (P * ((1 / 2 : ℂ) • (1 + X))) * H := by rw [← Matrix.mul_smul]
    _ = (P * Q) * H := by rw [← hQ]
    _ = 0 := by rw [hPQ, Matrix.zero_mul]

/-- **`z`-Axis Cranking Signature Decoupling Theorem**:
    for `ω = (0, 0, ω_z)`, the cranked Routhian `tiltedRouthian (baseSignatureHfb ...) pauliSpin2 ω`
    is a valid complex HFB Hamiltonian that commutes with `sigRzNambu4` (`[H_z, R_z] = 0`) and
    completely decouples the `+` and `-` signature blocks (`P_+ H_z P_- = 0`). -/
theorem z_cranked_routhian_decouples_signature (epsP epsM delP delM ωz : ℝ) :
    let H := tiltedRouthian (baseSignatureHfb epsP epsM delP delM) pauliSpin2 ![0, 0, ωz]
    IsComplexHfbHamiltonian H ∧
    H * sigRzNambu4 = sigRzNambu4 * H ∧
    sigProjPlus4 * H * sigProjMinus4 = 0 ∧
    sigProjMinus4 * H * sigProjPlus4 = 0 := by
  intro H
  have hHfb := isComplexHfbHamiltonian_tiltedRouthian
    (is_complex_hfb_hamiltonian_base_signature_hfb epsP epsM delP delM)
    pauliSpin2 pauli_spin2_hermitian ![0, 0, ωz]
  have hJz : crankingOpC (pauliSpin2 2) * sigRzNambu4 =
      sigRzNambu4 * crankingOpC (pauliSpin2 2) := by
    have h22 : pauliSpin2 2 * sigRzMat2 = sigRzMat2 * pauliSpin2 2 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [pauliSpin2, sigRzMat2]
    have h22c : (-conjMat (pauliSpin2 2)) * (-sigRzMat2) =
        (-sigRzMat2) * (-conjMat (pauliSpin2 2)) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [pauliSpin2, sigRzMat2, conjMat, Matrix.mul_apply, Fin.sum_univ_two]
    simp only [crankingOpC, sigRzNambu4, Matrix.fromBlocks_multiply, Matrix.zero_mul,
      Matrix.mul_zero, zero_add, add_zero, h22, h22c]
  have hcomm : H * sigRzNambu4 = sigRzNambu4 * H := by
    dsimp [H, tiltedRouthian]
    simp only [Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, zero_smul, zero_add]
    rw [Matrix.sub_mul, Matrix.mul_sub, base_signature_hfb_comm_sig_rz,
      Matrix.smul_mul, Matrix.mul_smul, hJz]
  have h1m : (1 - sigRzNambu4) * H = H * (1 - sigRzNambu4) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hcomm]
  have h1p : (1 + sigRzNambu4) * H = H * (1 + sigRzNambu4) := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hcomm]
  obtain ⟨_, _, hpm, hmp, _⟩ := sig_proj_ortho_complete
  refine ⟨hHfb, hcomm, ?_, ?_⟩
  · exact proj_comm_zero_minus sigProjPlus4 sigProjMinus4 H sigRzNambu4 hpm h1m rfl
  · exact proj_comm_zero_plus sigProjMinus4 sigProjPlus4 H sigRzNambu4 hmp h1p rfl

/-- **Tilted / Chiral Cranking Signature-Breaking Witness Theorem**:
    whenever `ω_x ≠ 0 ∨ ω_y ≠ 0`, `tiltedRouthian (baseSignatureHfb ...) pauliSpin2 ω`
    is still a valid complex HFB Hamiltonian (`isComplexHfbHamiltonian_tiltedRouthian`),
    but `[H_tilt, R_z] ≠ 0` and the off-diagonal signature coupling `P_+ H_tilt P_- ≠ 0`
    couples the full Nambu–Krein matrix. -/
theorem tilted_cranked_routhian_breaks_signature (epsP epsM delP delM : ℝ)
    (ω : Fin 3 → ℝ) (hTilt : ω 0 ≠ 0 ∨ ω 1 ≠ 0) :
    let H := tiltedRouthian (baseSignatureHfb epsP epsM delP delM) pauliSpin2 ω
    IsComplexHfbHamiltonian H ∧
    H * sigRzNambu4 ≠ sigRzNambu4 * H ∧
    sigProjPlus4 * H * sigProjMinus4 ≠ 0 := by
  intro H
  have hHfb := isComplexHfbHamiltonian_tiltedRouthian
    (is_complex_hfb_hamiltonian_base_signature_hfb epsP epsM delP delM)
    pauliSpin2 pauli_spin2_hermitian ω
  have hP : sigProjPlus4 = Matrix.fromBlocks !![1, 0; 0, 0] 0 0 !![0, 0; 0, 1] := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      fin_cases i <;> fin_cases j <;>
      simp [sigProjPlus4, sigRzNambu4, sigRzMat2] <;> norm_num
  have hM : sigProjMinus4 = Matrix.fromBlocks !![0, 0; 0, 1] 0 0 !![1, 0; 0, 0] := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      fin_cases i <;> fin_cases j <;>
      simp [sigProjMinus4, sigRzNambu4, sigRzMat2] <;> norm_num
  have h01_eq_H : (sigProjPlus4 * H * sigProjMinus4) (Sum.inl 0) (Sum.inl 1) =
      H (Sum.inl 0) (Sum.inl 1) := by
    rw [hP, hM]
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.zero_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_zero, zero_mul, add_zero, zero_add,
      one_mul, mul_one]
  have hH01 : H (Sum.inl 0) (Sum.inl 1) = -((ω 0 : ℂ) - Complex.I * (ω 1 : ℂ)) / 2 := by
    dsimp [H, tiltedRouthian]
    simp only [Matrix.sum_apply, Fin.sum_univ_three, Fin.isValue,
      Matrix.smul_apply, smul_eq_mul, baseSignatureHfb, crankingOpC, pauliSpin2,
      Matrix.fromBlocks_apply₁₁, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.of_apply, Complex.real_smul]
    ring
  have h01_val : (sigProjPlus4 * H * sigProjMinus4) (Sum.inl 0) (Sum.inl 1) =
      -((ω 0 : ℂ) - Complex.I * (ω 1 : ℂ)) / 2 :=
    h01_eq_H.trans hH01
  have hne_val : -((ω 0 : ℂ) - Complex.I * (ω 1 : ℂ)) / 2 ≠ 0 := by
    intro hz
    have h0 : (ω 0 : ℂ) - Complex.I * (ω 1 : ℂ) = 0 := by
      calc (ω 0 : ℂ) - Complex.I * (ω 1 : ℂ)
          = -2 * (-((ω 0 : ℂ) - Complex.I * (ω 1 : ℂ)) / 2) := by ring
        _ = -2 * 0 := by rw [hz]
        _ = 0 := by ring
    have hre := congrArg Complex.re h0
    have him := congrArg Complex.im h0
    simp at hre him
    rcases hTilt with hx | hy
    · exact hx hre
    · exact hy him
  have hpm_ne : sigProjPlus4 * H * sigProjMinus4 ≠ 0 := by
    intro h0
    have h01 := congrArg (fun M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ =>
      M (Sum.inl 0) (Sum.inl 1)) h0
    rw [h01_val] at h01
    exact hne_val h01
  have hcomm_ne : H * sigRzNambu4 ≠ sigRzNambu4 * H := by
    intro hcomm
    have h1m : (1 - sigRzNambu4) * H = H * (1 - sigRzNambu4) := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hcomm]
    obtain ⟨_, _, hpm, _, _⟩ := sig_proj_ortho_complete
    exact hpm_ne (proj_comm_zero_minus sigProjPlus4 sigProjMinus4 H sigRzNambu4 hpm h1m rfl)
  exact ⟨hHfb, hcomm_ne, hpm_ne⟩

private lemma ring_anticomm_pair_comm {R : Type*} [Ring R] (x a b : R)
    (ha : a * x = -(x * a)) (hb : b * x = -(x * b)) :
    (a * b) * x = x * (a * b) := by
  calc (a * b) * x = a * (b * x) := mul_assoc a b x
    _ = a * (-(x * b)) := by rw [hb]
    _ = -((a * x) * b) := by noncomm_ring
    _ = -(-(x * a) * b) := by rw [ha]
    _ = x * (a * b) := by noncomm_ring

private lemma ring_sq_anticomm_sq {R : Type*} [Ring R] (a b : R)
    (ha : a * a = 1) (hb : b * b = 1) (hab : b * a = -(a * b)) :
    (a * b) * (a * b) = -1 := by
  calc (a * b) * (a * b) = a * (b * a) * b := by noncomm_ring
    _ = a * (-(a * b)) * b := by rw [hab]
    _ = -((a * a) * (b * b)) := by noncomm_ring
    _ = -1 := by rw [ha, hb]; noncomm_ring

/-- Dirac `z`-signature operator `R_z^(D) = i α¹ α² = -i γ¹ γ²` on `DiracMatrix`. -/
def diracSigRz : DiracMatrix :=
  Complex.I • (alphaMatrix 0 * alphaMatrix 1)

theorem dirac_sig_rz_sq : diracSigRz * diracSigRz = 1 := by
  unfold diracSigRz
  have hanti : alphaMatrix 1 * alphaMatrix 0 = -(alphaMatrix 0 * alphaMatrix 1) :=
    eq_neg_of_add_eq_zero_left (alphaMatrix_anticomm (by decide : (1 : Fin 3) ≠ 0))
  have hsq : (alphaMatrix 0 * alphaMatrix 1) * (alphaMatrix 0 * alphaMatrix 1) = -1 :=
    ring_sq_anticomm_sq (alphaMatrix 0) (alphaMatrix 1)
      (alphaMatrix_sq 0) (alphaMatrix_sq 1) hanti
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I, hsq, smul_neg,
    neg_one_smul, neg_neg]

theorem dirac_sig_rz_comm_gamma0 : diracSigRz * gamma0 = gamma0 * diracSigRz := by
  have hγ (i : Fin 3) : alphaMatrix i * gamma0 = -(gamma0 * alphaMatrix i) := by
    have hanti : gamma i.succ * gamma0 = -(gamma0 * gamma i.succ) := by
      have h := gamma_anticomm 0 i.succ
      have hne : (0 : Fin 4) ≠ i.succ := (Fin.succ_ne_zero i).symm
      simp [eta, hne, gamma] at h
      exact eq_neg_of_add_eq_zero_right h
    unfold alphaMatrix
    rw [Matrix.mul_assoc, hanti, Matrix.mul_neg]
  unfold diracSigRz
  rw [Matrix.smul_mul, Matrix.mul_smul]
  exact congrArg (Complex.I • ·)
    (ring_anticomm_pair_comm gamma0 (alphaMatrix 0) (alphaMatrix 1) (hγ 0) (hγ 1))

theorem dirac_sig_rz_comm_alpha2 :
    diracSigRz * alphaMatrix 2 = alphaMatrix 2 * diracSigRz := by
  have h02 : alphaMatrix 0 * alphaMatrix 2 = -(alphaMatrix 2 * alphaMatrix 0) :=
    eq_neg_of_add_eq_zero_left (alphaMatrix_anticomm (by decide : (0 : Fin 3) ≠ 2))
  have h12 : alphaMatrix 1 * alphaMatrix 2 = -(alphaMatrix 2 * alphaMatrix 1) :=
    eq_neg_of_add_eq_zero_left (alphaMatrix_anticomm (by decide : (1 : Fin 3) ≠ 2))
  unfold diracSigRz
  rw [Matrix.smul_mul, Matrix.mul_smul]
  exact congrArg (Complex.I • ·)
    (ring_anticomm_pair_comm (alphaMatrix 2) (alphaMatrix 0) (alphaMatrix 1) h02 h12)

theorem dirac_sig_rz_anticomm_alpha0 :
    diracSigRz * alphaMatrix 0 = -(alphaMatrix 0 * diracSigRz) := by
  have h10 : alphaMatrix 1 * alphaMatrix 0 = -(alphaMatrix 0 * alphaMatrix 1) :=
    eq_neg_of_add_eq_zero_left (alphaMatrix_anticomm (by decide : (1 : Fin 3) ≠ 0))
  unfold diracSigRz
  rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_neg]
  refine congrArg (Complex.I • ·) ?_
  calc (alphaMatrix 0 * alphaMatrix 1) * alphaMatrix 0
      = alphaMatrix 0 * (alphaMatrix 1 * alphaMatrix 0) := Matrix.mul_assoc _ _ _
    _ = alphaMatrix 0 * (-(alphaMatrix 0 * alphaMatrix 1)) := by rw [h10]
    _ = -(alphaMatrix 0 * (alphaMatrix 0 * alphaMatrix 1)) := Matrix.mul_neg _ _

theorem dirac_sig_rz_anticomm_alpha1 :
    diracSigRz * alphaMatrix 1 = -(alphaMatrix 1 * diracSigRz) := by
  have h01 : alphaMatrix 1 * alphaMatrix 0 = -(alphaMatrix 0 * alphaMatrix 1) :=
    eq_neg_of_add_eq_zero_right (alphaMatrix_anticomm (by decide : (0 : Fin 3) ≠ 1))
  unfold diracSigRz
  rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_neg]
  refine congrArg (Complex.I • ·) ?_
  calc (alphaMatrix 0 * alphaMatrix 1) * alphaMatrix 1
      = alphaMatrix 0 * (alphaMatrix 1 * alphaMatrix 1) := Matrix.mul_assoc _ _ _
    _ = alphaMatrix 0 := by rw [alphaMatrix_sq 1, Matrix.mul_one]
    _ = (alphaMatrix 1 * alphaMatrix 1) * alphaMatrix 0 := by rw [alphaMatrix_sq 1, Matrix.one_mul]
    _ = alphaMatrix 1 * (alphaMatrix 1 * alphaMatrix 0) := Matrix.mul_assoc _ _ _
    _ = alphaMatrix 1 * (-(alphaMatrix 0 * alphaMatrix 1)) := by rw [h01]
    _ = -(alphaMatrix 1 * (alphaMatrix 0 * alphaMatrix 1)) := Matrix.mul_neg _ _

private lemma ring_walecka_comm_sub {R : Type*} [Ring R]
    (D b c d : R) (hb : b * D = D * b)
    (hc : c * D = D * c) (hd : d * D = D * d) :
    (b + c - d) * D = D * (b + c - d) := by
  calc (b + c - d) * D = b * D + c * D - d * D := by noncomm_ring
    _ = D * b + D * c - D * d := by rw [hb, hc, hd]
    _ = D * (b + c - d) := by noncomm_ring

private lemma ring_walecka_tilt_comm_diff {R : Type*} [Ring R]
    (D g0 one v0 v1 v2 : R)
    (hg0 : g0 * D = D * g0) (hone : one * D = D * one)
    (hv2 : v2 * D = D * v2)
    (hv0 : D * v0 = -(v0 * D)) (hv1 : D * v1 = -(v1 * D)) :
    (g0 + one - (v0 + v1 + v2)) * D - D * (g0 + one - (v0 + v1 + v2)) =
      (D * v0 + D * v1) + (D * v0 + D * v1) := by
  have hv0' : v0 * D = -(D * v0) := neg_eq_iff_eq_neg.mp hv0.symm
  have hv1' : v1 * D = -(D * v1) := neg_eq_iff_eq_neg.mp hv1.symm
  calc (g0 + one - (v0 + v1 + v2)) * D - D * (g0 + one - (v0 + v1 + v2))
      = g0 * D + one * D - v0 * D - v1 * D - v2 * D -
          (D * g0 + D * one - D * v0 - D * v1 - D * v2) := by noncomm_ring
    _ = D * g0 + D * one - (-(D * v0)) - (-(D * v1)) - D * v2 -
          (D * g0 + D * one - D * v0 - D * v1 - D * v2) := by
        rw [hg0, hone, hv2, hv0', hv1']
    _ = (D * v0 + D * v1) + (D * v0 + D * v1) := by noncomm_ring

/-- **Dirac–Walecka Parity & Signature Commutation Theorem**:
    - When `V_vec = 0` (all 4 static regimes), `[waleckaHamiltonian p 0, γ⁰] = 0` and
      `[waleckaHamiltonian p 0, R_z^(D)] = 0`.
    - When `V_x = V_y = 0` (`z`-axis cranking), `[waleckaHamiltonian p 0, R_z^(D)] = 0`
      even for `V_z ≠ 0`!
    - When `V_x ≠ 0 ∨ V_y ≠ 0` (tilted/chiral cranking), `[waleckaHamiltonian p 0, R_z^(D)] ≠ 0`. -/
theorem walecka_regime_commutation_law (p : DiracWaleckaPotential) :
    (p.vectorSpace = 0 →
      waleckaHamiltonian p 0 * gamma0 = gamma0 * waleckaHamiltonian p 0) ∧
    (p.vectorSpace 0 = 0 ∧ p.vectorSpace 1 = 0 →
      waleckaHamiltonian p 0 * diracSigRz = diracSigRz * waleckaHamiltonian p 0) ∧
    (p.vectorSpace 0 ≠ 0 ∨ p.vectorSpace 1 ≠ 0 →
      waleckaHamiltonian p 0 * diracSigRz ≠ diracSigRz * waleckaHamiltonian p 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hV
    unfold waleckaHamiltonian
    simp only [hV, Pi.zero_apply, Complex.ofReal_zero, zero_smul, Finset.sum_const_zero,
      zero_add, sub_zero]
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  · intro ⟨hVx, hVy⟩
    unfold waleckaHamiltonian
    simp only [Pi.zero_apply, Complex.ofReal_zero, zero_smul, Finset.sum_const_zero, zero_add,
      Fin.sum_univ_three, Fin.isValue, hVx, hVy, add_zero]
    exact ring_walecka_comm_sub diracSigRz ((p.effectiveMass : ℂ) • gamma0)
      ((p.vectorTime : ℂ) • (1 : DiracMatrix)) ((p.vectorSpace 2 : ℂ) • alphaMatrix 2)
      (by rw [Matrix.smul_mul, Matrix.mul_smul, dirac_sig_rz_comm_gamma0])
      (by rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one])
      (by rw [Matrix.smul_mul, Matrix.mul_smul, dirac_sig_rz_comm_alpha2])
  · intro hVxy hcomm
    have h1 : waleckaHamiltonian p 0 * diracSigRz - diracSigRz * waleckaHamiltonian p 0 = 0 :=
      sub_eq_zero.mpr hcomm
    have h2 :
        waleckaHamiltonian p 0 * diracSigRz - diracSigRz * waleckaHamiltonian p 0 =
          ((p.vectorSpace 0 : ℂ) • (diracSigRz * alphaMatrix 0) +
            (p.vectorSpace 1 : ℂ) • (diracSigRz * alphaMatrix 1)) +
          ((p.vectorSpace 0 : ℂ) • (diracSigRz * alphaMatrix 0) +
            (p.vectorSpace 1 : ℂ) • (diracSigRz * alphaMatrix 1)) := by
      unfold waleckaHamiltonian
      simp only [Pi.zero_apply, Complex.ofReal_zero, zero_smul, Finset.sum_const_zero, zero_add,
        Fin.sum_univ_three, Fin.isValue]
      have hraw := ring_walecka_tilt_comm_diff diracSigRz
        ((p.effectiveMass : ℂ) • gamma0) ((p.vectorTime : ℂ) • (1 : DiracMatrix))
        ((p.vectorSpace 0 : ℂ) • alphaMatrix 0) ((p.vectorSpace 1 : ℂ) • alphaMatrix 1)
        ((p.vectorSpace 2 : ℂ) • alphaMatrix 2)
        (by rw [Matrix.smul_mul, Matrix.mul_smul, dirac_sig_rz_comm_gamma0])
        (by rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one])
        (by rw [Matrix.smul_mul, Matrix.mul_smul, dirac_sig_rz_comm_alpha2])
        (by rw [Matrix.mul_smul, dirac_sig_rz_anticomm_alpha0, smul_neg, ← Matrix.smul_mul])
        (by rw [Matrix.mul_smul, dirac_sig_rz_anticomm_alpha1, smul_neg, ← Matrix.smul_mul])
      simp only [Matrix.mul_smul] at hraw
      exact hraw
    rw [h2] at h1
    have hlin : (p.vectorSpace 0 : ℂ) • (diracSigRz * alphaMatrix 0) +
        (p.vectorSpace 1 : ℂ) • (diracSigRz * alphaMatrix 1) = 0 := by
      have hhalf := congrArg (fun M : DiracMatrix => (1 / 2 : ℂ) • M) h1
      rw [← two_smul ℂ, smul_smul, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul,
        smul_zero] at hhalf
      exact hhalf
    have hsq : ∀ i : Fin 3, diracSigRz * (diracSigRz * alphaMatrix i) = alphaMatrix i :=
      fun i => by rw [← Matrix.mul_assoc, dirac_sig_rz_sq, Matrix.one_mul]
    have hterm : ∀ (c : ℂ) (i : Fin 3),
        c • (alphaMatrix 0 * alphaMatrix i) =
          alphaMatrix 0 * (diracSigRz * (c • (diracSigRz * alphaMatrix i))) := fun c i => by
      rw [Matrix.mul_smul, Matrix.mul_smul, hsq i]
    have hmul0 : (p.vectorSpace 0 : ℂ) • (1 : DiracMatrix) +
        (p.vectorSpace 1 : ℂ) • (alphaMatrix 0 * alphaMatrix 1) = 0 := by
      have h0 := congrArg (fun M : DiracMatrix => alphaMatrix 0 * (diracSigRz * M)) hlin
      calc (p.vectorSpace 0 : ℂ) • (1 : DiracMatrix) +
            (p.vectorSpace 1 : ℂ) • (alphaMatrix 0 * alphaMatrix 1)
          = (p.vectorSpace 0 : ℂ) • (alphaMatrix 0 * alphaMatrix 0) +
            (p.vectorSpace 1 : ℂ) • (alphaMatrix 0 * alphaMatrix 1) := by
              rw [alphaMatrix_sq 0]
        _ = alphaMatrix 0 * (diracSigRz * ((p.vectorSpace 0 : ℂ) • (diracSigRz * alphaMatrix 0))) +
            alphaMatrix 0 * (diracSigRz * ((p.vectorSpace 1 : ℂ) • (diracSigRz * alphaMatrix 1))) := by
              rw [hterm _ 0, hterm _ 1]
        _ = alphaMatrix 0 * (diracSigRz * ((p.vectorSpace 0 : ℂ) • (diracSigRz * alphaMatrix 0) +
              (p.vectorSpace 1 : ℂ) • (diracSigRz * alphaMatrix 1))) := by
              rw [← Matrix.mul_add, ← Matrix.mul_add]
        _ = alphaMatrix 0 * (diracSigRz * 0) := h0
        _ = 0 := by rw [Matrix.mul_zero, Matrix.mul_zero]
    have htr : ((p.vectorSpace 0 : ℂ) • (1 : DiracMatrix) +
        (p.vectorSpace 1 : ℂ) • (alphaMatrix 0 * alphaMatrix 1)).trace = 0 := by
      rw [hmul0, Matrix.trace_zero]
    have htr01 : (alphaMatrix 0 * alphaMatrix 1).trace = 0 := by
      have hanti : alphaMatrix 1 * alphaMatrix 0 = -(alphaMatrix 0 * alphaMatrix 1) :=
        eq_neg_of_add_eq_zero_left (alphaMatrix_anticomm (by decide : (1 : Fin 3) ≠ 0))
      have ht : (alphaMatrix 0 * alphaMatrix 1).trace = -(alphaMatrix 0 * alphaMatrix 1).trace := by
        calc (alphaMatrix 0 * alphaMatrix 1).trace
            = (alphaMatrix 1 * alphaMatrix 0).trace := Matrix.trace_mul_comm _ _
          _ = (-(alphaMatrix 0 * alphaMatrix 1)).trace := by rw [hanti]
          _ = -(alphaMatrix 0 * alphaMatrix 1).trace := Matrix.trace_neg _
      have h2t : (2 : ℂ) * (alphaMatrix 0 * alphaMatrix 1).trace = 0 := by
        calc (2 : ℂ) * (alphaMatrix 0 * alphaMatrix 1).trace
            = (alphaMatrix 0 * alphaMatrix 1).trace + (alphaMatrix 0 * alphaMatrix 1).trace := by ring
          _ = (alphaMatrix 0 * alphaMatrix 1).trace + -(alphaMatrix 0 * alphaMatrix 1).trace := by
              conv_lhs => rhs; rw [ht]
          _ = 0 := add_neg_cancel _
      exact (mul_eq_zero.mp h2t).resolve_left (by norm_num)
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one,
      Fintype.card_fin, htr01, smul_zero, add_zero, smul_eq_mul, mul_comm] at htr
    have hVx0 : p.vectorSpace 0 = 0 := by
      have h := (mul_eq_zero.mp htr).resolve_left (by norm_num : (4 : ℂ) ≠ 0)
      exact Complex.ofReal_eq_zero.mp h
    have hVy0 : p.vectorSpace 1 = 0 := by
      rw [hVx0, Complex.ofReal_zero, zero_smul, zero_add] at hlin
      have hmul1 := congrArg (fun M : DiracMatrix => alphaMatrix 1 * (diracSigRz * M)) hlin
      have hsq1 : diracSigRz * (diracSigRz * alphaMatrix 1) = alphaMatrix 1 := by
        rw [← Matrix.mul_assoc, dirac_sig_rz_sq, Matrix.one_mul]
      rw [Matrix.mul_smul, Matrix.mul_smul, hsq1, alphaMatrix_sq 1,
        Matrix.mul_zero, Matrix.mul_zero] at hmul1
      have h00 := congrArg (fun M : DiracMatrix => M 0 0) hmul1
      simp at h00
      exact h00
    rcases hVxy with hx | hy
    · exact hx hVx0
    · exact hy hVy0

/-! ## Section 4: Comprehensive `NuclearRegimeSpec` Across All 6 Regimes -/

/-- Full operator/matrix specification for a nuclear RHB/QRPA regime.
    Every field carries genuine matrix/linear-operator data rather than scalar surrogates. -/
structure NuclearRegimeSpec (m : ℕ) where
  regime : NuclearRegimeId
  blockStructure : RegimeBlockStructure
  omega : Fin 3 → ℝ
  deltaP : ℝ
  deltaN : ℝ
  potential : DiracWaleckaPotential
  drazinA : Fin m → ℝ
  drazinB : Fin m → ℝ
  drazinB_ne : ∀ k, drazinB k ≠ 0
  symplecticOperator : SymplecticIndex2Drazin ℝ (Fin m × Fin 2 → ℝ)
  rotationalInertias : Fin 3 → ℝ
  hfbBase : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ
  hfbBase_valid : IsComplexHfbHamiltonian hfbBase

/-- Cranking angular velocity `ω = (ω_x, ω_y, ω_z)` for the six canonical regimes. -/
def canonicalOmega : NuclearRegimeId → Fin 3 → ℝ
  | .doublyMagicSpherical => ![0, 0, 0]
  | .semiMagicSuperfluid => ![0, 0, 0]
  | .axialDeformed => ![0, 0, 0]
  | .triaxialStatic => ![0, 0, 0]
  | .zAxisCranked => ![0, 0, 0.25]
  | .tiltedChiralCranked => ![0.18, 0.12, 0.25]

/-- Canonical pairing gaps `(Δ_p, Δ_n)` per regime. -/
def canonicalPairingGaps : NuclearRegimeId → ℝ × ℝ
  | .doublyMagicSpherical => (0, 0)
  | .semiMagicSuperfluid => (0, 1.2)
  | .axialDeformed => (1.0, 1.1)
  | .triaxialStatic => (1.0, 1.1)
  | .zAxisCranked => (0.9, 1.0)
  | .tiltedChiralCranked => (0.85, 0.95)

/-- Canonical `DiracWaleckaPotential` per regime (`V_vec = 0` static, `V_z ≠ 0` for `z`-cranked,
    full `(V_x, V_y, V_z)` for tilted/chiral cranked). -/
def canonicalWaleckaPotential : NuclearRegimeId → DiracWaleckaPotential
  | .doublyMagicSpherical => ⟨939, -350, 280, ![0, 0, 0]⟩
  | .semiMagicSuperfluid => ⟨939, -350, 280, ![0, 0, 0]⟩
  | .axialDeformed => ⟨939, -345, 275, ![0, 0, 0]⟩
  | .triaxialStatic => ⟨939, -345, 275, ![0, 0, 0]⟩
  | .zAxisCranked => ⟨939, -345, 275, ![0, 0, 18]⟩
  | .tiltedChiralCranked => ⟨939, -345, 275, ![11, 7, 18]⟩

/-- Canonical rotational moments of inertia `(I_x, I_y, I_z)` per regime:
    `0` for spherical, `(I_⊥, I_⊥, 0)` for axial, and triaxial hydrodynamic `triaxialInertia`
    for triaxial/cranked regimes (`γ = π/6` for `64Ge_triax30`). -/
def canonicalRotationalInertias : NuclearRegimeId → Fin 3 → ℝ
  | .doublyMagicSpherical => ![0, 0, 0]
  | .semiMagicSuperfluid => ![0, 0, 0]
  | .axialDeformed => ![28, 28, 0]
  | .triaxialStatic => triaxialInertia 15 0.25 (Real.pi / 6)
  | .zAxisCranked => triaxialInertia 15 0.25 (Real.pi / 6)
  | .tiltedChiralCranked => triaxialInertia 15 0.25 (Real.pi / 6)

/-- Drazin QRPA block parameters `(a_k, b_k)` on `Fin 9` (first `brokenContinuousCount r` blocks
    are Goldstone radical modes with `a_k = 0, b_k = I_k⁻¹ > 0`; remaining blocks are core modes
    with `a_k = b_k = 4 > 0`). -/
def canonicalDrazinA (r : NuclearRegimeId) (k : Fin 9) : ℝ :=
  if k.val < brokenContinuousCount r then 0 else 4

def canonicalDrazinB (r : NuclearRegimeId) (k : Fin 9) : ℝ :=
  if k.val < brokenContinuousCount r then
    match r, k.val with
    | .axialDeformed, 3 => 1 / 28
    | .axialDeformed, 4 => 1 / 28
    | .triaxialStatic, 3 => 1 / 30
    | .triaxialStatic, 4 => 1 / 12
    | .triaxialStatic, 5 => 1 / 42
    | _, _ => 1 / 40
  else 4

theorem canonical_drazin_b_ne_zero (r : NuclearRegimeId) (k : Fin 9) :
    canonicalDrazinB r k ≠ 0 := by
  unfold canonicalDrazinB
  split_ifs
  · cases r <;> fin_cases k <;> norm_num
  · norm_num

/-- Constructive 9-mode `NuclearRegimeSpec` for each of the 6 `ge64-model` nuclear regimes. -/
def canonicalRegimeSpec (r : NuclearRegimeId) : NuclearRegimeSpec 9 where
  regime := r
  blockStructure := regimeBlockStructure r
  omega := canonicalOmega r
  deltaP := (canonicalPairingGaps r).1
  deltaN := (canonicalPairingGaps r).2
  potential := canonicalWaleckaPotential r
  drazinA := canonicalDrazinA r
  drazinB := canonicalDrazinB r
  drazinB_ne := canonical_drazin_b_ne_zero r
  symplecticOperator :=
    mkBlockSymplecticDrazin (canonicalDrazinA r) (canonicalDrazinB r)
      (canonical_drazin_b_ne_zero r)
  rotationalInertias := canonicalRotationalInertias r
  hfbBase := baseSignatureHfb (-1.5) (-1.5)
    (canonicalPairingGaps r).1 (canonicalPairingGaps r).2
  hfbBase_valid := is_complex_hfb_hamiltonian_base_signature_hfb (-1.5) (-1.5)
    (canonicalPairingGaps r).1 (canonicalPairingGaps r).2

/-- Constructive inhabited instance for `NuclearRegimeSpec 9` (Gate 2.5). -/
instance : Inhabited (NuclearRegimeSpec 9) :=
  ⟨canonicalRegimeSpec .doublyMagicSpherical⟩

/-- **Verification Theorem for All 6 `ge64-model` Regimes**:
    certifies the exact unbroken stabilizer, Goldstone radical modes inside `Q_rad`,
    pairing gaps, cranking frequencies, time-odd vector meson fields `V_vec`, rotational
    inertias, `D₂` projector commutation (`TriaxialPRMRealD2Bridge`), and signature
    commutation / non-commutation (`[H_z, R_z] = 0` vs `[H_tilt, R_z] ≠ 0`). -/
theorem six_nuclear_regimes_verified :
    -- (1) Doubly magic spherical (16O, 40Ca, 208Pb)
    (brokenContinuousCount .doublyMagicSpherical = 3 ∧
      (canonicalRegimeSpec .doublyMagicSpherical).deltaP = 0 ∧
      (canonicalRegimeSpec .doublyMagicSpherical).deltaN = 0 ∧
      (canonicalRegimeSpec .doublyMagicSpherical).omega = 0 ∧
      (canonicalRegimeSpec .doublyMagicSpherical).potential.vectorSpace = 0 ∧
      (canonicalRegimeSpec .doublyMagicSpherical).potential.vectorSpace = 0 ∧
      (canonicalRegimeSpec .doublyMagicSpherical).symplecticOperator.M (goldstoneBasisVec 0) = 0 ∧
      (canonicalRegimeSpec .doublyMagicSpherical).symplecticOperator.Qrad (goldstoneBasisVec 0) =
        goldstoneBasisVec 0) ∧
    -- (2) Semi-magic superfluid (120Sn)
    (brokenContinuousCount .semiMagicSuperfluid = 4 ∧
      (canonicalRegimeSpec .semiMagicSuperfluid).deltaP = 0 ∧
      (canonicalRegimeSpec .semiMagicSuperfluid).deltaN ≠ 0 ∧
      (canonicalRegimeSpec .semiMagicSuperfluid).omega = 0 ∧
      (canonicalRegimeSpec .semiMagicSuperfluid).potential.vectorSpace = 0 ∧
      (canonicalRegimeSpec .semiMagicSuperfluid).symplecticOperator.Qrad (goldstoneBasisVec 3) =
        goldstoneBasisVec 3) ∧
    -- (3) Axial deformed (68Se, 72Kr static)
    (brokenContinuousCount .axialDeformed = 7 ∧
      survivingGenerators .axialDeformed .jz = true ∧
      (canonicalRegimeSpec .axialDeformed).rotationalInertias 0 =
        (canonicalRegimeSpec .axialDeformed).rotationalInertias 1 ∧
      0 < (canonicalRegimeSpec .axialDeformed).rotationalInertias 0 ∧
      (canonicalRegimeSpec .axialDeformed).rotationalInertias 2 = 0 ∧
      (canonicalRegimeSpec .axialDeformed).symplecticOperator.ω
        (goldstoneBasisVec 3) (crankingPartnerVec (canonicalDrazinB .axialDeformed) 3) = 28) ∧
    -- (4) Triaxial static (64Ge_triax30)
    (brokenContinuousCount .triaxialStatic = 8 ∧
      (∀ twoI twoJ A1 A2 A3 gamma kappa,
        prmD2Projector1p twoI twoJ * prmHamiltonian1pReal twoI twoJ A1 A2 A3 gamma kappa =
          prmHamiltonian1pReal twoI twoJ A1 A2 A3 gamma kappa * prmD2Projector1p twoI twoJ) ∧
      (∀ twoI twoJ1 twoJ2 A1 A2 A3 gamma kappa1 kappa2 v_pn,
        prmD2Projector2p twoI twoJ1 twoJ2 *
            prmHamiltonian2pReal twoI twoJ1 twoJ2 A1 A2 A3 gamma kappa1 kappa2 v_pn =
          prmHamiltonian2pReal twoI twoJ1 twoJ2 A1 A2 A3 gamma kappa1 kappa2 v_pn *
            prmD2Projector2p twoI twoJ1 twoJ2) ∧
      0 < (canonicalRegimeSpec .triaxialStatic).rotationalInertias 0 ∧
      0 < (canonicalRegimeSpec .triaxialStatic).rotationalInertias 1 ∧
      0 < (canonicalRegimeSpec .triaxialStatic).rotationalInertias 2) ∧
    -- (5) z-axis cranked (64Ge_z, 68Se_z, 72Kr_z)
    (survivingGenerators .zAxisCranked .sigRz = true ∧
      survivingGenerators .zAxisCranked .timeRevT = false ∧
      (canonicalRegimeSpec .zAxisCranked).omega 2 ≠ 0 ∧
      (canonicalRegimeSpec .zAxisCranked).potential.vectorSpace 0 = 0 ∧
      (canonicalRegimeSpec .zAxisCranked).potential.vectorSpace 1 = 0 ∧
      (canonicalRegimeSpec .zAxisCranked).potential.vectorSpace 2 ≠ 0 ∧
      waleckaHamiltonian (canonicalRegimeSpec .zAxisCranked).potential 0 * diracSigRz =
        diracSigRz * waleckaHamiltonian (canonicalRegimeSpec .zAxisCranked).potential 0 ∧
      tiltedRouthian (canonicalRegimeSpec .zAxisCranked).hfbBase pauliSpin2
          (canonicalRegimeSpec .zAxisCranked).omega * sigRzNambu4 =
        sigRzNambu4 * tiltedRouthian (canonicalRegimeSpec .zAxisCranked).hfbBase pauliSpin2
          (canonicalRegimeSpec .zAxisCranked).omega) ∧
    -- (6) Tilted / chiral cranked (64Ge_tilt, 134Pr)
    (survivingGenerators .tiltedChiralCranked .sigRz = false ∧
      survivingGenerators .tiltedChiralCranked .timeRevT = false ∧
      (canonicalRegimeSpec .tiltedChiralCranked).potential.vectorSpace 0 ≠ 0 ∧
      (canonicalRegimeSpec .tiltedChiralCranked).potential.vectorSpace 1 ≠ 0 ∧
      (canonicalRegimeSpec .tiltedChiralCranked).potential.vectorSpace 2 ≠ 0 ∧
      waleckaHamiltonian (canonicalRegimeSpec .tiltedChiralCranked).potential 0 * diracSigRz ≠
        diracSigRz * waleckaHamiltonian (canonicalRegimeSpec .tiltedChiralCranked).potential 0 ∧
      tiltedRouthian (canonicalRegimeSpec .tiltedChiralCranked).hfbBase pauliSpin2
          (canonicalRegimeSpec .tiltedChiralCranked).omega * sigRzNambu4 ≠
        sigRzNambu4 * tiltedRouthian (canonicalRegimeSpec .tiltedChiralCranked).hfbBase pauliSpin2
          (canonicalRegimeSpec .tiltedChiralCranked).omega) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hω0 : (canonicalRegimeSpec .doublyMagicSpherical).omega = 0 := by
      ext i; fin_cases i <;> simp [canonicalRegimeSpec, canonicalOmega]
    have hV0 : (canonicalRegimeSpec .doublyMagicSpherical).potential.vectorSpace = 0 := by
      ext i; fin_cases i <;> simp [canonicalRegimeSpec, canonicalWaleckaPotential]
    have hc : brokenContinuousCount .doublyMagicSpherical = 3 := regime_goldstone_mode_counts.1.1
    have hg0 := block_symplectic_drazin_goldstone_partner
      (canonicalDrazinA .doublyMagicSpherical) (canonicalDrazinB .doublyMagicSpherical)
      (canonical_drazin_b_ne_zero .doublyMagicSpherical) 0
      (by simp [canonicalDrazinA, hc])
    exact ⟨rfl, rfl, rfl, hω0, hV0, hV0, hg0.1, hg0.2.2.1⟩
  · have hω0 : (canonicalRegimeSpec .semiMagicSuperfluid).omega = 0 := by
      ext i; fin_cases i <;> simp [canonicalRegimeSpec, canonicalOmega]
    have hV0 : (canonicalRegimeSpec .semiMagicSuperfluid).potential.vectorSpace = 0 := by
      ext i; fin_cases i <;> simp [canonicalRegimeSpec, canonicalWaleckaPotential]
    have hdN : (canonicalRegimeSpec .semiMagicSuperfluid).deltaN ≠ 0 := by
      norm_num [canonicalRegimeSpec, canonicalPairingGaps]
    have hc : brokenContinuousCount .semiMagicSuperfluid = 4 := regime_goldstone_mode_counts.2.1.1
    have hg3 := block_symplectic_drazin_goldstone_partner
      (canonicalDrazinA .semiMagicSuperfluid) (canonicalDrazinB .semiMagicSuperfluid)
      (canonical_drazin_b_ne_zero .semiMagicSuperfluid) 3
      (by simp [canonicalDrazinA, hc])
    exact ⟨rfl, rfl, hdN, hω0, hV0, hg3.2.2.1⟩
  · have hc : brokenContinuousCount .axialDeformed = 7 := regime_goldstone_mode_counts.2.2.1.1
    obtain ⟨_, _, _, _, _, _, _, _, hω⟩ := block_symplectic_drazin_goldstone_partner
      (canonicalDrazinA .axialDeformed) (canonicalDrazinB .axialDeformed)
      (canonical_drazin_b_ne_zero .axialDeformed) 3
      (by simp [canonicalDrazinA, hc])
    have hIeq : (canonicalRegimeSpec .axialDeformed).rotationalInertias 0 =
        (canonicalRegimeSpec .axialDeformed).rotationalInertias 1 := by
      simp [canonicalRegimeSpec, canonicalRotationalInertias]
    have hIpos : 0 < (canonicalRegimeSpec .axialDeformed).rotationalInertias 0 := by
      simp [canonicalRegimeSpec, canonicalRotationalInertias]
    have hIz : (canonicalRegimeSpec .axialDeformed).rotationalInertias 2 = 0 := by
      simp [canonicalRegimeSpec, canonicalRotationalInertias]
    have hω28 : (canonicalRegimeSpec .axialDeformed).symplecticOperator.ω
        (goldstoneBasisVec 3) (crankingPartnerVec (canonicalDrazinB .axialDeformed) 3) = 28 := by
      change (mkBlockSymplecticDrazin (canonicalDrazinA .axialDeformed)
          (canonicalDrazinB .axialDeformed) (canonical_drazin_b_ne_zero .axialDeformed)).ω
          (goldstoneBasisVec 3) (crankingPartnerVec (canonicalDrazinB .axialDeformed) 3) = 28
      rw [hω]
      unfold canonicalDrazinB
      rw [hc]
      norm_num
    exact ⟨rfl, rfl, hIeq, hIpos, hIz, hω28⟩
  · have htri : ∀ k : Fin 3, 0 < triaxialInertia 15 0.25 (Real.pi / 6) k := by
      intro k
      unfold triaxialInertia axisSineSq
      have hpos : 0 < (4 * 15 * (0.25 : ℝ) ^ 2 : ℝ) := by norm_num
      refine mul_pos hpos (sq_pos_of_ne_zero ?_)
      fin_cases k
      · have hsin : Real.sin (Real.pi / 6 - 2 * Real.pi * ((0 : ℕ) + 1 : ℕ) / 3) = -1 := by
          have harg : Real.pi / 6 - 2 * Real.pi * ((0 : ℕ) + 1 : ℕ) / 3 = -(Real.pi / 2) := by
            push_cast; ring
          rw [harg, Real.sin_neg, Real.sin_pi_div_two]
        rw [hsin]; norm_num
      · have hsin : Real.sin (Real.pi / 6 - 2 * Real.pi * ((1 : ℕ) + 1 : ℕ) / 3) =
            -Real.sin (7 * Real.pi / 6) := by
          have harg : Real.pi / 6 - 2 * Real.pi * ((1 : ℕ) + 1 : ℕ) / 3 = -(7 * Real.pi / 6) := by
            push_cast; ring
          rw [harg, Real.sin_neg]
        have h76 : Real.sin (7 * Real.pi / 6) = -(1 / 2) := by
          have harg : 7 * Real.pi / 6 = Real.pi / 6 + Real.pi := by ring
          rw [harg, Real.sin_add_pi, Real.sin_pi_div_six]
        rw [hsin, h76]; norm_num
      · have hsin : Real.sin (Real.pi / 6 - 2 * Real.pi * ((2 : ℕ) + 1 : ℕ) / 3) = 1 / 2 := by
          have harg : Real.pi / 6 - 2 * Real.pi * ((2 : ℕ) + 1 : ℕ) / 3 = Real.pi / 6 - 2 * Real.pi := by
            push_cast; ring
          rw [harg, Real.sin_sub_two_pi, Real.sin_pi_div_six]
        rw [hsin]; norm_num
    exact ⟨rfl, prmD2Projector1p_comm_prmHamiltonian1pReal,
      prmD2Projector2p_comm_prmHamiltonian2pReal, htri 0, htri 1, htri 2⟩
  · have hωz : (canonicalRegimeSpec .zAxisCranked).omega 2 ≠ 0 := by
      norm_num [canonicalRegimeSpec, canonicalOmega]
    have hVx : (canonicalRegimeSpec .zAxisCranked).potential.vectorSpace 0 = 0 := by
      simp [canonicalRegimeSpec, canonicalWaleckaPotential]
    have hVy : (canonicalRegimeSpec .zAxisCranked).potential.vectorSpace 1 = 0 := by
      simp [canonicalRegimeSpec, canonicalWaleckaPotential]
    have hVz : (canonicalRegimeSpec .zAxisCranked).potential.vectorSpace 2 ≠ 0 := by
      norm_num [canonicalRegimeSpec, canonicalWaleckaPotential]
    have hwalecka := (walecka_regime_commutation_law
      (canonicalRegimeSpec .zAxisCranked).potential).2.1 ⟨hVx, hVy⟩
    have hrouth := (z_cranked_routhian_decouples_signature (-1.5) (-1.5) 0.9 1.0 0.25).2.1
    exact ⟨rfl, rfl, hωz, hVx, hVy, hVz, hwalecka, hrouth⟩
  · have hVx : (canonicalRegimeSpec .tiltedChiralCranked).potential.vectorSpace 0 ≠ 0 := by
      norm_num [canonicalRegimeSpec, canonicalWaleckaPotential]
    have hVy : (canonicalRegimeSpec .tiltedChiralCranked).potential.vectorSpace 1 ≠ 0 := by
      norm_num [canonicalRegimeSpec, canonicalWaleckaPotential]
    have hVz : (canonicalRegimeSpec .tiltedChiralCranked).potential.vectorSpace 2 ≠ 0 := by
      norm_num [canonicalRegimeSpec, canonicalWaleckaPotential]
    have hwalecka := (walecka_regime_commutation_law
      (canonicalRegimeSpec .tiltedChiralCranked).potential).2.2 (Or.inl hVx)
    have hωx : (canonicalRegimeSpec .tiltedChiralCranked).omega 0 ≠ 0 := by
      norm_num [canonicalRegimeSpec, canonicalOmega]
    have hrouth := (tilted_cranked_routhian_breaks_signature (-1.5) (-1.5) 0.85 0.95
      (canonicalRegimeSpec .tiltedChiralCranked).omega (Or.inl hωx)).2.1
    exact ⟨rfl, rfl, hVx, hVy, hVz, hwalecka, hrouth⟩

/-! ## Section 5: Souriau Temperature Vector `β`, Stabilizer `H_β`, and Block Theorem -/

/-- Six-charge nuclear observable vector `(E, J_x, J_y, J_z, Z, N)`. -/
structure NuclearCharges where
  energy : ℝ
  jx : ℝ
  jy : ℝ
  jz : ℝ
  protons : ℝ
  neutrons : ℝ

instance : Inhabited NuclearCharges :=
  ⟨⟨0, 0, 0, 0, 32, 32⟩⟩

/-- Thermal and cranking controls `(β, Ω_x, Ω_y, Ω_z, μ_p, μ_n)`. -/
structure NuclearThermalControls where
  beta : ℝ
  omegaX : ℝ
  omegaY : ℝ
  omegaZ : ℝ
  muProton : ℝ
  muNeutron : ℝ

instance : Inhabited NuclearThermalControls :=
  ⟨⟨1, 0, 0, 0, -2, -2⟩⟩

/-- Natural Souriau Gibbs coordinates `(β, -β Ω_x, -β Ω_y, -β Ω_z, -β μ_p, -β μ_n)`. -/
def nuclearNaturalCoordinates (t : NuclearThermalControls) : Fin 6 → ℝ :=
  ![t.beta, -t.beta * t.omegaX, -t.beta * t.omegaY,
    -t.beta * t.omegaZ, -t.beta * t.muProton, -t.beta * t.muNeutron]

/-- Coordinate embedding of `NuclearCharges` in `Fin 6 → ℝ`. -/
def nuclearChargeCoordinates (q : NuclearCharges) : Fin 6 → ℝ :=
  nuclearMomentumMap q.energy ![q.jx, q.jy, q.jz] q.protons q.neutrons

/-- Exact bridge from `NuclearThermalControls` to
    `restFrameSouriauTemp` and `souriauVec` (preserving all `-β·Ω` and `-β·μ` Gibbs signs). -/
theorem thermal_controls_eq_souriau_vec (t : NuclearThermalControls) :
    nuclearNaturalCoordinates t =
      souriauVec (1 / t.beta) ![t.omegaX, t.omegaY, t.omegaZ] t.muProton t.muNeutron := by
  ext a
  fin_cases a <;>
    simp [nuclearNaturalCoordinates, souriauVec, one_div] <;>
    ring

/-- Bridge from `NuclearThermalControls` to the Lorentz-covariant `PoincareLieTemp`
    pairing (`CovariantSouriauPoincarePairing`) and `souriau_pairing_eq_grand_potential`. -/
theorem thermal_controls_covariant_pairing_eq (t : NuclearThermalControls)
    (q : NuclearCharges) (P3 K : Fin 3 → ℝ) :
    let ζ := restFrameSouriauTemp (1 / t.beta) ![t.omegaX, t.omegaY, t.omegaZ] 0
      t.muProton t.muNeutron
    let Q := restFramePoincareCharge q.energy P3 ![q.jx, q.jy, q.jz] K q.protons q.neutrons
    covariantSouriauPairing ζ Q =
      souriauPair (nuclearNaturalCoordinates t) (nuclearChargeCoordinates q) ∧
    souriauPair (nuclearNaturalCoordinates t) (nuclearChargeCoordinates q) =
      t.beta * (q.energy -
        (t.omegaX * q.jx + t.omegaY * q.jy + t.omegaZ * q.jz) -
        t.muProton * q.protons - t.muNeutron * q.neutrons) := by
  intro ζ Q
  have h1 : covariantSouriauPairing ζ Q =
      souriauPair (nuclearNaturalCoordinates t) (nuclearChargeCoordinates q) := by
    rw [covariantSouriauPairing_eq_souriauPair, ← thermal_controls_eq_souriau_vec t]
    rfl
  have h2 : souriauPair (nuclearNaturalCoordinates t) (nuclearChargeCoordinates q) =
      t.beta * (q.energy -
        (t.omegaX * q.jx + t.omegaY * q.jy + t.omegaZ * q.jz) -
        t.muProton * q.protons - t.muNeutron * q.neutrons) := by
    rw [thermal_controls_eq_souriau_vec t]
    unfold nuclearChargeCoordinates
    rw [souriau_pairing_eq_grand_potential]
    unfold InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.dot3
    simp
    ring
  exact ⟨h1, h2⟩

/-- Rotational vector `Ω = (ω_x, ω_y, ω_z)` extracted from `NuclearThermalControls`. -/
def thermalOmegaVec (t : NuclearThermalControls) : Fin 3 → ℝ :=
  ![t.omegaX, t.omegaY, t.omegaZ]

/-- Exact Lie-bracket identity `[kksForm Ω, kksForm n] = kksForm (cross3 Ω n)` in `so(3)`. -/
theorem kks_form_comm_eq_cross3 (Ω n : Fin 3 → ℝ) :
    kksForm Ω * kksForm n - kksForm n * kksForm Ω = kksForm (cross3 Ω n) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [kksForm, cross3] <;>
    ring

/-- Exact equivalence between the coadjoint stabilizer equation `Ω × n = 0` and
    matrix commutation `[kksForm Ω, kksForm n] = 0` in `so(3)`. -/
theorem cross3_eq_zero_iff_kks_form_comm (Ω n : Fin 3 → ℝ) :
    cross3 Ω n = 0 ↔ kksForm Ω * kksForm n = kksForm n * kksForm Ω := by
  constructor
  · intro h
    have hdiff : kksForm Ω * kksForm n - kksForm n * kksForm Ω = 0 := by
      rw [kks_form_comm_eq_cross3, h]
      ext i j; fin_cases i <;> fin_cases j <;> simp [kksForm]
    exact sub_eq_zero.mp hdiff
  · intro hcomm
    have hk := kks_form_comm_eq_cross3 Ω n
    rw [hcomm, sub_self] at hk
    ext i
    fin_cases i
    · have h21 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 2 1) hk
      simpa [kksForm] using h21.symm
    · have h02 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 2) hk
      simpa [kksForm] using h02.symm
    · have h10 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 1 0) hk
      simpa [kksForm] using h10.symm

/-- Coadjoint stabilizer predicate `H_β ⊂ SO(3)` on rotational generators `n : Fin 3 → ℝ`:
    `[kksForm Ω, kksForm n] = 0` (equivalently `Ω × n = 0` and `kksForm Ω *ᵥ n = 0`). -/
def inSouriauRotStabilizer (t : NuclearThermalControls) (n : Fin 3 → ℝ) : Prop :=
  kksForm (thermalOmegaVec t) * kksForm n = kksForm n * kksForm (thermalOmegaVec t)

/-- Discrete generator stabilizer predicate of `H_β` induced by `t.omega`:
    - `P` is always preserved (`Ω` is an axial vector),
    - `T` is preserved iff `Ω = 0`,
    - `R_z` is preserved iff `ω_x = 0 ∧ ω_y = 0`,
    - `J_x, J_y, J_z` are preserved iff their axis lies in `H_β ⊂ SO(3)`,
    - `N_p, N_n` commute with `Ω`, while `P_x, P_y, P_z` break under rotation when `Ω ≠ 0`. -/
def souriauBetaStabilizer (t : NuclearThermalControls) (g : AmbientGenerator) : Prop :=
  match g with
  | .px => t.omegaY = 0 ∧ t.omegaZ = 0
  | .py => t.omegaX = 0 ∧ t.omegaZ = 0
  | .pz => t.omegaX = 0 ∧ t.omegaY = 0
  | .jx => inSouriauRotStabilizer t ![1, 0, 0]
  | .jy => inSouriauRotStabilizer t ![0, 1, 0]
  | .jz => inSouriauRotStabilizer t ![0, 0, 1]
  | .parityP => True
  | .timeRevT => t.omegaX = 0 ∧ t.omegaY = 0 ∧ t.omegaZ = 0
  | .sigRz => t.omegaX = 0 ∧ t.omegaY = 0
  | .numP => True
  | .numN => True

/-- Classification of the Souriau stabilizer `H_β`:
    (1) `Ω = 0`: stabilizes all of `SO(3)` and keeps `P, T, R_z`;
    (2) `Ω = (0, 0, ω_z)` with `ω_z ≠ 0`: `H_β = SO(2)_z` (keeps `J_z, R_z, P`, breaks `J_x, J_y, T`);
    (3) tilted `ω_x ≠ 0 ∨ ω_y ≠ 0`: `H_β = SO(2)_{Ω̂}` breaks both `T` and `R_z` while keeping `P`. -/
theorem souriau_beta_stabilizer_classification (t : NuclearThermalControls) :
    (t.omegaX = 0 ∧ t.omegaY = 0 ∧ t.omegaZ = 0 →
      (∀ n : Fin 3 → ℝ, inSouriauRotStabilizer t n) ∧
      souriauBetaStabilizer t .parityP ∧
      souriauBetaStabilizer t .timeRevT ∧
      souriauBetaStabilizer t .sigRz) ∧
    (t.omegaX = 0 ∧ t.omegaY = 0 ∧ t.omegaZ ≠ 0 →
      (∀ n : Fin 3 → ℝ, inSouriauRotStabilizer t n ↔ n 0 = 0 ∧ n 1 = 0) ∧
      souriauBetaStabilizer t .jz ∧
      souriauBetaStabilizer t .sigRz ∧
      souriauBetaStabilizer t .parityP ∧
      ¬ souriauBetaStabilizer t .timeRevT) ∧
    (t.omegaX ≠ 0 ∨ t.omegaY ≠ 0 →
      (∀ n : Fin 3 → ℝ, inSouriauRotStabilizer t n ↔ cross3 (thermalOmegaVec t) n = 0) ∧
      souriauBetaStabilizer t .parityP ∧
      ¬ souriauBetaStabilizer t .timeRevT ∧
      ¬ souriauBetaStabilizer t .sigRz) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ⟨hx, hy, hz⟩
    refine ⟨fun n => ?_, trivial, ⟨hx, hy, hz⟩, ⟨hx, hy⟩⟩
    unfold inSouriauRotStabilizer thermalOmegaVec
    rw [← cross3_eq_zero_iff_kks_form_comm]
    ext i; fin_cases i <;> simp [cross3, hx, hy, hz]
  · intro ⟨hx, hy, hz⟩
    refine ⟨fun n => ?_, ?_, ⟨hx, hy⟩, trivial, fun ⟨_, _, h0⟩ => hz h0⟩
    · unfold inSouriauRotStabilizer thermalOmegaVec
      rw [← cross3_eq_zero_iff_kks_form_comm]
      constructor
      · intro hc
        have h0 := congrFun hc 0
        have h1 := congrFun hc 1
        simp [cross3, hx, hy] at h0 h1
        exact ⟨h1.resolve_left hz, h0.resolve_left hz⟩
      · intro ⟨hn0, hn1⟩
        ext i; fin_cases i <;> simp [cross3, hx, hy, hn0, hn1]
    · unfold souriauBetaStabilizer inSouriauRotStabilizer thermalOmegaVec
      ext i j
      fin_cases i <;> fin_cases j <;> simp [kksForm, hx, hy]
  · intro hxy
    refine ⟨fun n => (cross3_eq_zero_iff_kks_form_comm (thermalOmegaVec t) n).symm,
      trivial, ?_, ?_⟩
    · intro ⟨hx, hy, _⟩; exact hxy.elim (fun h => h hx) (fun h => h hy)
    · intro ⟨hx, hy⟩; exact hxy.elim (fun h => h hx) (fun h => h hy)

/-- Canonical `NuclearThermalControls` associated to each of the 6 regimes (`β = 1`). -/
def canonicalThermalControls (r : NuclearRegimeId) : NuclearThermalControls where
  beta := 1
  omegaX := canonicalOmega r 0
  omegaY := canonicalOmega r 1
  omegaZ := canonicalOmega r 2
  muProton := -2.0
  muNeutron := -2.0

/-- Joint unbroken stabilizer `H_MF ∩ H_β` across the 11 ambient generators. -/
def jointStabilizer (r : NuclearRegimeId) (t : NuclearThermalControls)
    (g : AmbientGenerator) : Prop :=
  survivingGenerators r g = true ∧ souriauBetaStabilizer t g

/-- Exact table of `H_MF ∩ H_β` across all six `ge64-model` nuclear regimes:
    - `doublyMagicSpherical`: `{J_x, J_y, J_z, P, T, R_z, N_p, N_n}` (`SO(3) × P × T × U(1)_p × U(1)_n`)
    - `semiMagicSuperfluid`: `{J_x, J_y, J_z, P, T, R_z, N_p}` (`SO(3) × P × T × U(1)_p`)
    - `axialDeformed`: `{J_z, P, T, R_z}` (`O(2) × P × T`)
    - `triaxialStatic`: `{P, T, R_z}` (`D_2 × P × T`)
    - `zAxisCranked`: `{P, R_z}` (`{I, R_z} × P ⊂ SO(2)_z`)
    - `tiltedChiralCranked`: `{P}` only (`P`, since `SO(2)_{Ω̂} ∩ D_2 = {I}` and `T, R_z` broken). -/
theorem joint_stabilizer_table_all_regimes :
    (∀ g, jointStabilizer .doublyMagicSpherical (canonicalThermalControls .doublyMagicSpherical) g ↔
      survivingGenerators .doublyMagicSpherical g = true) ∧
    (∀ g, jointStabilizer .semiMagicSuperfluid (canonicalThermalControls .semiMagicSuperfluid) g ↔
      survivingGenerators .semiMagicSuperfluid g = true) ∧
    (∀ g, jointStabilizer .axialDeformed (canonicalThermalControls .axialDeformed) g ↔
      survivingGenerators .axialDeformed g = true) ∧
    (∀ g, jointStabilizer .triaxialStatic (canonicalThermalControls .triaxialStatic) g ↔
      survivingGenerators .triaxialStatic g = true) ∧
    (∀ g, jointStabilizer .zAxisCranked (canonicalThermalControls .zAxisCranked) g ↔
      g = .parityP ∨ g = .sigRz) ∧
    (∀ g, jointStabilizer .tiltedChiralCranked (canonicalThermalControls .tiltedChiralCranked) g ↔
      g = .parityP) := by
  have hstatic : ∀ r : NuclearRegimeId, canonicalOmega r = ![0, 0, 0] →
      ∀ g, souriauBetaStabilizer (canonicalThermalControls r) g := by
    intro r hr g
    have h0 : (canonicalThermalControls r).omegaX = 0 ∧
        (canonicalThermalControls r).omegaY = 0 ∧
        (canonicalThermalControls r).omegaZ = 0 := by
      simp [canonicalThermalControls, hr]
    have hrot := (souriau_beta_stabilizer_classification (canonicalThermalControls r)).1 h0
    cases g <;> simp [souriauBetaStabilizer, h0.1, h0.2.1, h0.2.2, hrot.1]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g
    exact and_iff_left (hstatic .doublyMagicSpherical rfl g)
  · intro g
    exact and_iff_left (hstatic .semiMagicSuperfluid rfl g)
  · intro g
    exact and_iff_left (hstatic .axialDeformed rfl g)
  · intro g
    exact and_iff_left (hstatic .triaxialStatic rfl g)
  · intro g
    cases g <;> simp [jointStabilizer, survivingGenerators, souriauBetaStabilizer,
      canonicalThermalControls, canonicalOmega]
  · intro g
    cases g <;> simp [jointStabilizer, survivingGenerators, souriauBetaStabilizer,
      canonicalThermalControls, canonicalOmega]

/-- Finite 6-charge nuclear Gibbs ensemble `(charge, logMultiplicity)`. -/
structure NuclearEnsemble (ι : Type*) where
  charge : ι → NuclearCharges
  logMultiplicity : ι → ℝ

instance : Inhabited (NuclearEnsemble Unit) :=
  ⟨⟨fun _ => default, fun _ => 0⟩⟩

/-- Unnormalized Gibbs weight `exp(logMultiplicity i - ⟨β, Q_i⟩)`. -/
def ensembleWeight {ι : Type*} (F : NuclearEnsemble ι) (β : Fin 6 → ℝ) (i : ι) : ℝ :=
  Real.exp (F.logMultiplicity i -
    souriauPair β (nuclearChargeCoordinates (F.charge i)))

theorem ensemble_weight_pos {ι : Type*} (F : NuclearEnsemble ι) (β : Fin 6 → ℝ) (i : ι) :
    0 < ensembleWeight F β i :=
  Real.exp_pos _

/-- Directional Fisher / Massieu second derivative for a 6-charge `NuclearEnsemble`
    along `v : Fin 6 → ℝ`, backed by `LogSumExp.logSumExpVariance`. -/
def ensembleDirectionalFisher {ι : Type*} [Fintype ι] (F : NuclearEnsemble ι)
    (β v : Fin 6 → ℝ) : ℝ :=
  logSumExpVariance (fun i => ensembleWeight F β i)
    (fun i => -souriauPair v (nuclearChargeCoordinates (F.charge i))) 0

theorem ensemble_directional_fisher_eq_second_deriv {ι : Type*} [Fintype ι] [Nonempty ι]
    (F : NuclearEnsemble ι) (β v : Fin 6 → ℝ) :
    deriv (fun s => deriv (fun t =>
      logSumExp (fun i => ensembleWeight F β i)
        (fun i => -souriauPair v (nuclearChargeCoordinates (F.charge i))) t) s) 0 =
      ensembleDirectionalFisher F β v :=
  logSumExp_secondDeriv_eq_variance (fun i => ensembleWeight F β i)
    (fun i => -souriauPair v (nuclearChargeCoordinates (F.charge i)))
    (ensemble_weight_pos F β) 0

/-- Embeds a finite 6-charge nuclear `NuclearEnsemble ι` at fixed `(β, β Ω)` into
    `SouriauMassieuHessianBridge.TwoChargeSpectrum` for the `(Z, N)` charges,
    recovering the 2×2 particle-number Hessian specialization. -/
def ensembleToTwoChargeSpectrum {ι : Type*} [Fintype ι] (F : NuclearEnsemble ι)
    (t : NuclearThermalControls) : TwoChargeSpectrum where
  dim := Fintype.card ι
  weights i :=
    let q := F.charge ((Fintype.equivFin ι).symm i)
    Real.exp (F.logMultiplicity ((Fintype.equivFin ι).symm i) -
      (t.beta * q.energy + (-t.beta * t.omegaX) * q.jx +
        (-t.beta * t.omegaY) * q.jy + (-t.beta * t.omegaZ) * q.jz))
  h_pos _ := Real.exp_pos _
  charge1 i := (F.charge ((Fintype.equivFin ι).symm i)).protons
  charge2 i := (F.charge ((Fintype.equivFin ι).symm i)).neutrons

theorem ensemble_to_two_charge_spectrum_partition_z {ι : Type*} [Fintype ι]
    (F : NuclearEnsemble ι) (t : NuclearThermalControls) :
    partitionZ (ensembleToTwoChargeSpectrum F t) (t.beta * t.muProton) (t.beta * t.muNeutron) =
      ∑ i : ι, ensembleWeight F (nuclearNaturalCoordinates t) i := by
  unfold partitionZ ensembleWeight
  refine Fintype.sum_equiv (Fintype.equivFin ι).symm _ _ fun i => ?_
  simp only [ensembleToTwoChargeSpectrum, gibbsWeight,
    souriauPair, souriauPairGen, nuclearNaturalCoordinates, nuclearChargeCoordinates,
    nuclearMomentumMap, Fin.sum_univ_six, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  rw [← Real.exp_add]
  congr 1
  ring

/-- **Souriau Symmetry-Adapted Block Theorem**:
    unifies the non-commutative BKM/Massieu Fisher metric PSD (`bkmMetric_psd`,
    `souriau_legendre_entropy_identity`, `souriau_entropy_nonneg`, and 2-charge `(Z, N)`
    specialization `charge_covariance_psd` / `charge_covariance_det_nonneg`),
    symmetry-adapted block commutation across `H_MF ∩ H_β`, and exact Goldstone–Thouless–Valatin
    radical localization (`Q_rad`, `ω_Pcore_Qrad`, `stab_decouple`). -/
theorem souriau_symmetry_adapted_block_theorem
    {m d : ℕ} [NeZero d] (kSpec : Fin d → ℝ)
    (W : Fin d → Fin d → ℝ) (O : Fin m → Fin d → Fin d → ℝ)
    (hW : ∀ i j, 0 ≤ W i j) (v : Fin m → ℝ)
    {ι : Type*} [Fintype ι] [Nonempty ι] (F : NuclearEnsemble ι)
    (t : NuclearThermalControls) (v6 : Fin 6 → ℝ) (a b : ℝ) (r : NuclearRegimeId) :
    -- 1. Non-commuting BKM Fisher metric PSD & Souriau–Legendre entropy identity
    (0 ≤ ∑ p : Fin m, ∑ q : Fin m, v p * bkmMetric W O p q * v q ∧
      Real.log (souriauZ kSpec) + ∑ i : Fin d, souriauProb kSpec i * kSpec i =
        -∑ i : Fin d, souriauProb kSpec i * Real.log (souriauProb kSpec i) ∧
      0 ≤ -∑ i : Fin d, souriauProb kSpec i * Real.log (souriauProb kSpec i)) ∧
    -- 2. 6-charge ensemble directional Fisher & 2-charge (Z, N) Massieu Hessian are PSD
    (0 ≤ ensembleDirectionalFisher F (nuclearNaturalCoordinates t) v6 ∧
      let spec := ensembleToTwoChargeSpectrum F t
      let θp := t.beta * t.muProton
      let θn := t.beta * t.muNeutron
      0 ≤ a ^ 2 * gibbsVar spec θp θn spec.charge1 +
          2 * a * b * gibbsCov spec θp θn spec.charge1 spec.charge2 +
          b ^ 2 * gibbsVar spec θp θn spec.charge2 ∧
      0 ≤ gibbsVar spec θp θn spec.charge1 * gibbsVar spec θp θn spec.charge2 -
          (gibbsCov spec θp θn spec.charge1 spec.charge2) ^ 2) ∧
    -- 3. Every broken continuous generator in G / H_MF localizes in Q_rad and decouples from P_core
    (∀ k : Fin 9, k.val < brokenContinuousCount r →
      let S := (canonicalRegimeSpec r).symplecticOperator
      let q := goldstoneBasisVec k
      let u := crankingPartnerVec (canonicalDrazinB r) k
      S.M q = 0 ∧ S.M u = q ∧ S.Qrad q = q ∧ S.Qrad u = u ∧
      (∀ x y, S.ω (S.Pcore x) (S.Qrad y) = 0 ∧
        S.stab x y = S.ω (S.Mcore x) (S.Pcore y) + S.ω (S.Nrad x) (S.Qrad y))) ∧
    -- 4. Surviving H_MF ∩ H_β stabilizer enforces the exact regime block commutation
    (match r with
      | .triaxialStatic =>
          ∀ twoI twoJ A1 A2 A3 gamma kappa,
            prmD2Projector1p twoI twoJ * prmHamiltonian1pReal twoI twoJ A1 A2 A3 gamma kappa =
              prmHamiltonian1pReal twoI twoJ A1 A2 A3 gamma kappa * prmD2Projector1p twoI twoJ
      | .zAxisCranked =>
          (canonicalRegimeSpec .zAxisCranked).potential.vectorSpace 0 = 0 ∧
          (canonicalRegimeSpec .zAxisCranked).potential.vectorSpace 1 = 0 ∧
          tiltedRouthian (canonicalRegimeSpec .zAxisCranked).hfbBase pauliSpin2
              (canonicalRegimeSpec .zAxisCranked).omega * sigRzNambu4 =
            sigRzNambu4 * tiltedRouthian (canonicalRegimeSpec .zAxisCranked).hfbBase pauliSpin2
              (canonicalRegimeSpec .zAxisCranked).omega
      | .tiltedChiralCranked =>
          tiltedRouthian (canonicalRegimeSpec .tiltedChiralCranked).hfbBase pauliSpin2
              (canonicalRegimeSpec .tiltedChiralCranked).omega * sigRzNambu4 ≠
            sigRzNambu4 * tiltedRouthian (canonicalRegimeSpec .tiltedChiralCranked).hfbBase pauliSpin2
              (canonicalRegimeSpec .tiltedChiralCranked).omega
      | _ =>
          waleckaHamiltonian (canonicalRegimeSpec r).potential 0 * gamma0 =
            gamma0 * waleckaHamiltonian (canonicalRegimeSpec r).potential 0) := by
  refine ⟨⟨bkmMetric_psd W O hW v, souriau_legendre_entropy_identity kSpec,
      souriau_entropy_nonneg kSpec⟩, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · exact logSumExpVariance_nonneg (fun i => ensembleWeight F (nuclearNaturalCoordinates t) i)
        (fun i => -souriauPair v6 (nuclearChargeCoordinates (F.charge i)))
        (ensemble_weight_pos F (nuclearNaturalCoordinates t)) 0
    · have hZ : 0 < partitionZ (ensembleToTwoChargeSpectrum F t)
          (t.beta * t.muProton) (t.beta * t.muNeutron) := by
        rw [ensemble_to_two_charge_spectrum_partition_z]
        exact Finset.sum_pos
          (fun i _ => ensemble_weight_pos F (nuclearNaturalCoordinates t) i)
          Finset.univ_nonempty
      exact charge_covariance_psd (ensembleToTwoChargeSpectrum F t)
        (t.beta * t.muProton) (t.beta * t.muNeutron) a b hZ
    · have hZ : 0 < partitionZ (ensembleToTwoChargeSpectrum F t)
          (t.beta * t.muProton) (t.beta * t.muNeutron) := by
        rw [ensemble_to_two_charge_spectrum_partition_z]
        exact Finset.sum_pos
          (fun i _ => ensemble_weight_pos F (nuclearNaturalCoordinates t) i)
          Finset.univ_nonempty
      exact charge_covariance_det_nonneg (ensembleToTwoChargeSpectrum F t)
        (t.beta * t.muProton) (t.beta * t.muNeutron) hZ
  · intro k hk
    have ha : canonicalDrazinA r k = 0 := by simp [canonicalDrazinA, hk]
    have hg := block_symplectic_drazin_goldstone_partner
      (canonicalDrazinA r) (canonicalDrazinB r) (canonical_drazin_b_ne_zero r) k ha
    refine ⟨hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.2.2.1, fun x y => ?_⟩
    exact ⟨(canonicalRegimeSpec r).symplecticOperator.ω_Pcore_Qrad x y,
      (canonicalRegimeSpec r).symplecticOperator.stab_decouple x y⟩
  · cases r
    · exact (walecka_regime_commutation_law
        (canonicalRegimeSpec .doublyMagicSpherical).potential).1
        (by ext i; fin_cases i <;> simp [canonicalRegimeSpec, canonicalWaleckaPotential])
    · exact (walecka_regime_commutation_law
        (canonicalRegimeSpec .semiMagicSuperfluid).potential).1
        (by ext i; fin_cases i <;> simp [canonicalRegimeSpec, canonicalWaleckaPotential])
    · exact (walecka_regime_commutation_law
        (canonicalRegimeSpec .axialDeformed).potential).1
        (by ext i; fin_cases i <;> simp [canonicalRegimeSpec, canonicalWaleckaPotential])
    · exact prmD2Projector1p_comm_prmHamiltonian1pReal
    · refine ⟨by simp [canonicalRegimeSpec, canonicalWaleckaPotential],
        by simp [canonicalRegimeSpec, canonicalWaleckaPotential],
        (z_cranked_routhian_decouples_signature (-1.5) (-1.5) 0.9 1.0 0.25).2.1⟩
    · exact (tilted_cranked_routhian_breaks_signature (-1.5) (-1.5) 0.85 0.95
        (canonicalRegimeSpec .tiltedChiralCranked).omega
        (Or.inl (by norm_num [canonicalRegimeSpec, canonicalOmega]))).2.1

end InfoGeometry.Nuclear.NuclearRegimeStabilizerHierarchy
