/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Nuclear.ManyNucleonFockAlgebra
import InfoGeometry.Nuclear.FixedJMajoranaConstellationBridge
import InfoGeometry.Physics.NeutronStabilizationPauliBridge
import InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge
import InfoGeometry.Synthesis.ParaKahlerSuperGrassmannianNoether
import InfoGeometry.Nuclear.NeutronStabilizationPauliCartanBridge
import InfoGeometry.Nuclear.WignerSU4ExteriorHodgeKlein
import InfoGeometry.Nuclear.IsospinNambuFourBlockDoubling
import InfoGeometry.Physics.TwoStrandJonesCasimir
import InfoGeometry.Physics.NuclearQuasiparticleCARBridge
import InfoGeometry.Physics.NuclearWignerSupermultipletSymmetry
import InfoGeometry.Physics.NuclearSpinIsospinTensorRepresentation
import InfoGeometry.Physics.NuclearAngularMomentum
import InfoGeometry.SuperGrassmannian.GradedBracketComparison
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.Complex.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Many-Nucleon Fock Symmetry Bridge (Milestone M3)

Synthesizes `ManyNucleonFockAlgebra` (M1) and `FixedJMajoranaConstellationBridge` (M2)
with the repository's nuclear, spacetime, and para-Kähler symmetry bridges:

1. **Preserved Common Single-Nucleon Surface (`SpinIsospinTypedActions`, `ParticleHoleVsCPT`,
   `SelectionRules`)**: preserves `Nucleon1Idx`, `liftSpin`, `liftIsospin`, `isospinMassDiag`,
   `isospinTau1`, `phRefInvolution`, `chargeConjBlock`, `s_wave_antisym_dichotomy`, and
   `isovector_e1_forbidden_between_t0_states` cleanly without warnings.
2. **Fock-Space Commutants & Sheet Decomposition (`FockCommutants`)**: defines `fockCommutant`,
   proves orbital Fock lifts lie in the commutant of spin, isospin, and Wigner `SU(4)`
   generators, and bridges `phRefInvolution` to `cartan_decomposition` and
   `NeutronStabilizationPauliBridge` (`sheetPlus`, `sheetMinus`, `commutant_cannot_flip_sheet`,
   `horizontal_sheet_flip_eq`).
3. **Pair Channels & Fock-Lifted Casimirs (`PairChannelsAndCasimirs`)**: links two-nucleon
   `(S=0, T=1)` vs `(S=1, T=0)` CAR pair channels and `pairPauliDefect` to
   `TwoStrandJonesCasimir`, `WignerSU4ExteriorHodgeKlein` (`6 = 3_{T=1} ⊕ 3_{T=0}`), and
   `IsospinNambuFourBlockDoubling`; defines `fockSpinCasimir` and `fockIsospinCasimir`,
   applying `su2_casimir_comm` and connecting to `wigner_su4_casimir = 15/4`.
4. **Parent–Daughter Beta-Decay Q-Values & Fock Bookkeeping (`BetaDecayFockBookkeeping`)**:
   proves `[N_p, O_{β⁻}] = +O_{β⁻}`, `[N_n, O_{β⁻}] = -O_{β⁻}`, `ΔA = 0`, Pauli-blocked
   transitions `betaAllowed`, and links to `qBetaMinusFromMasses_eq`,
   `rounded_deuteron_beta_decay_energy_forbidden`, and `even_even_pairing_stabilization`.
5. **Fixed-`j` Majorana Constellations on Many-Body & Fock Spin Sectors
   (`FixedJConstellationAttachment`)**: attaches `FixedJMajoranaConstellation` to the
   `S=0` / `S=1` sectors of `TwoStrandJonesCasimir` and to fixed-`j` eigenspaces of
   `fockSpinCasimir` in `⋀[ℂ]^1` and `⋀[ℂ]^2`.
6. **Target Bridges (`TargetBridges`)**: explicit concrete instantiations and bridges to
   `ErlangenNuclearSpacetimeBridge` (`effectiveSpin_spec`, `souriau_pairing_eq_grand_potential`,
   concrete `TripotentFrame`, inhabited `krein_drazin_zero_leakage`),
   `ParaKahlerSuperGrassmannianNoether` (`CyclicTraceAlgebra.noether_charge_comm_zero`,
   `casimir_noether_conserved`, `cartan_decomposition`, balanced-split `ParaKahlerBase`,
   distinct `IsSuperEven`/`IsSuperOdd` parity), and `NeutronStabilizationPauliBridge`.
-/

set_option autoImplicit false

namespace InfoGeometry.Synthesis.ManyNucleonFockSymmetryBridge

noncomputable section

open scoped BigOperators
open Matrix ExteriorAlgebra
open InfoGeometry.Nuclear.ManyNucleonFockAlgebra
open InfoGeometry.Nuclear.FixedJMajoranaConstellationBridge
open InfoGeometry.Physics.NeutronStabilizationPauliBridge
open InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge
open InfoGeometry.Synthesis.ParaKahlerSuperGrassmannianNoether

-- ============================================================================
-- Section 1: Typed Orbital ⊗ Spin ⊗ Isospin Space & Commuting Actions
-- ============================================================================

section SpinIsospinTypedActions

-- Typed single-nucleon index: `orbital × spin (Fin 2) × isospin (Fin 2)` (re-exported from M1 so
-- opening both namespaces produces zero ambiguity).
export InfoGeometry.Nuclear.ManyNucleonFockAlgebra (Nucleon1Idx)

/-- Action lifted purely to the spin slot (`Fin 2`). -/
def liftSpin {n_orb : ℕ} (S : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Nucleon1Idx n_orb) (Nucleon1Idx n_orb) ℝ :=
  fun i j => if i.1 = j.1 ∧ i.2.2 = j.2.2 then S i.2.1 j.2.1 else 0

/-- Action lifted purely to the isospin slot (`Fin 2`). -/
def liftIsospin {n_orb : ℕ} (T : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Nucleon1Idx n_orb) (Nucleon1Idx n_orb) ℝ :=
  fun i j => if i.1 = j.1 ∧ i.2.1 = j.2.1 then T i.2.2 j.2.2 else 0

theorem liftSpin_eq_liftSpinAlg {n_orb : ℕ} (S : Matrix (Fin 2) (Fin 2) ℝ) :
    liftSpin (n_orb := n_orb) S = liftSpinAlg S := rfl

theorem liftIsospin_eq_liftIsospinAlg {n_orb : ℕ} (T : Matrix (Fin 2) (Fin 2) ℝ) :
    liftIsospin (n_orb := n_orb) T = liftIsospinAlg T := rfl

/-- **Spin–Isospin Tensor Factor Commutativity:**
Any pure spin operator and pure isospin operator commute on `Nucleon1Idx n_orb`. -/
theorem liftSpin_comm_liftIsospin {n_orb : ℕ}
    (S T : Matrix (Fin 2) (Fin 2) ℝ) :
    liftSpin (n_orb := n_orb) S * liftIsospin (n_orb := n_orb) T =
      liftIsospin (n_orb := n_orb) T * liftSpin (n_orb := n_orb) S :=
  liftSpinAlg_comm_liftIsospinAlg S T

/-- Isospin-breaking free nucleon mass matrix `diag(m_p, m_n)` on the isospin doublet. -/
def isospinMassDiag (mp mn : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![mp, 0; 0, mn]

/-- Isospin ladder-flip `τ₁ = [[0, 1], [1, 0]]`. -/
def isospinTau1 : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 1; 1, 0]

/-- **Isospin Breaking by `m_n ≠ m_p`:**
The free-nucleon mass difference `m_n - m_p ≠ 0` breaks `SU(2)_T` isospin symmetry
explicitly: `[diag(m_p, m_n), τ₁] ≠ 0`. -/
theorem isospin_broken_of_mass_ne {mp mn : ℝ} (hne : mp ≠ mn) :
    isospinMassDiag mp mn * isospinTau1 ≠ isospinTau1 * isospinMassDiag mp mn := by
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) h
  simp [isospinMassDiag, isospinTau1, Matrix.mul_apply, Fin.sum_univ_two] at h01
  exact hne h01

end SpinIsospinTypedActions

-- ============================================================================
-- Section 2: Particle–Hole Conjugation vs. Relativistic Charge Conjugation
-- ============================================================================

section ParticleHoleVsCPT

/-- Shell-model particle–hole reference involution `2 * P_ref - 1` relative to a
chosen filled-shell projector `P_ref` (`P_ref² = P_ref`). -/
def phRefInvolution {A : Type*} [Ring A] (P_ref : A) : A :=
  2 * P_ref - 1

theorem phRefInvolution_sq {A : Type*} [Ring A] {P_ref : A}
    (hP : P_ref * P_ref = P_ref) :
    phRefInvolution P_ref * phRefInvolution P_ref = 1 := by
  unfold phRefInvolution
  calc (2 * P_ref - 1) * (2 * P_ref - 1)
      = 4 * (P_ref * P_ref) - 4 * P_ref + 1 := by noncomm_ring
    _ = 1 := by rw [hP]; noncomm_ring

/-- Relativistic charge-conjugation swap on the explicitly doubled particle ⊕ antiparticle
space `Fin 2 × ι`: exchanges particle (`0`) and antiparticle (`1`) sheets. -/
def chargeConjBlock {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ :=
  fun i j => if i.1 ≠ j.1 ∧ i.2 = j.2 then 1 else 0

private lemma fin2_ne_mul (a b : Fin 2) :
    (∑ c : Fin 2, (if a ≠ c then (1 : ℝ) else 0) * (if c ≠ b then 1 else 0)) =
      if a = b then 1 else 0 := by
  fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_two]

theorem chargeConjBlock_sq {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (chargeConjBlock (ι := ι)) * chargeConjBlock = 1 := by
  ext i j
  rcases i with ⟨i1, i2⟩
  rcases j with ⟨j1, j2⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [chargeConjBlock, Matrix.one_apply]
  have hinner : ∀ c : Fin 2,
      (∑ k : ι, (if i1 ≠ c ∧ i2 = k then (1 : ℝ) else 0) *
        (if c ≠ j1 ∧ k = j2 then 1 else 0)) =
      (if i1 ≠ c then (1 : ℝ) else 0) * (if c ≠ j1 then 1 else 0) *
        (if i2 = j2 then 1 else 0) := by
    intro c
    rw [Finset.sum_eq_single i2]
    · by_cases h1 : i1 ≠ c <;> by_cases h2 : c ≠ j1 <;> by_cases h3 : i2 = j2 <;>
        simp [h1, h2, h3]
    · intro k _ hk
      have hne : ¬(i2 = k) := hk.symm
      simp [hne]
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim
  simp_rw [hinner, ← Finset.sum_mul, fin2_ne_mul]
  by_cases h1 : i1 = j1 <;> by_cases h2 : i2 = j2 <;> simp [h1, h2]

theorem chargeConjBlock_nucleon1_eq_cptSwap1 (n_orb : ℕ) :
    (chargeConjBlock : Matrix (Fin 2 × Nucleon1Idx n_orb) (Fin 2 × Nucleon1Idx n_orb) ℝ) =
      cptSwap1 n_orb := rfl

end ParticleHoleVsCPT

-- ============================================================================
-- Section 3: Two-Nucleon Antisymmetry & Isovector (ΔT = 1) E1 Selection Rule
-- ============================================================================

section SelectionRules

/-- **Generalized Two-Nucleon Pauli Antisymmetry (`L = 0` s-wave):**
When `ε_L = 1` (even spatial orbital, e.g. `s`-wave) and `ε_S, ε_T ∈ {1, -1}`
satisfy total antisymmetry `ε_L * ε_S * ε_T = -1`, the state must be either
spin-triplet / isospin-singlet (`S=1, T=0`, deuteron) or
spin-singlet / isospin-triplet (`S=0, T=1`, diproton/dineutron). -/
theorem s_wave_antisym_dichotomy {ε_S ε_T : Int}
    (hS : ε_S = 1 ∨ ε_S = -1) (hT : ε_T = 1 ∨ ε_T = -1)
    (h_anti : (1 : Int) * ε_S * ε_T = -1) :
    (ε_S = 1 ∧ ε_T = -1) ∨ (ε_S = -1 ∧ ε_T = 1) := by
  rcases hS with rfl | rfl <;> rcases hT with rfl | rfl
  · simp at h_anti
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · simp at h_anti

/-- **Isovector (`ΔT = 1`) E1 Selection Rule on `N = Z` (`T = 0`) States:**
Any isovector operator `O = T₁ * A - A * T₁` (transforming in the adjoint of `SU(2)_T`
under a symmetric generator `T₁ᵀ = T₁`) has vanishing transition amplitude
`ψ_f ⬝ᵥ (O *ᵥ ψ_i) = 0` between any two `T = 0` isospin-singlet states
(`T₁ *ᵥ ψ_i = 0`, `T₁ *ᵥ ψ_f = 0`). -/
theorem isovector_e1_forbidden_between_t0_states {m : ℕ}
    (T₁ A : Matrix (Fin m) (Fin m) ℝ)
    (hT_symm : T₁.transpose = T₁)
    (ψ_i ψ_f : Fin m → ℝ)
    (hi : T₁ *ᵥ ψ_i = 0)
    (hf : T₁ *ᵥ ψ_f = 0) :
    dotProduct ψ_f ((T₁ * A - A * T₁) *ᵥ ψ_i) = 0 := by
  rw [Matrix.sub_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    hi, Matrix.mulVec_zero, dotProduct_zero, sub_zero,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hT_symm, hf, zero_dotProduct]

end SelectionRules

-- ============================================================================
-- Section 4: Fock-Space Commutants & Particle–Hole Sheet Decomposition
-- ============================================================================

section FockCommutants

/-- Commutant subalgebra in `End_K(Λ(V))` of the Fock-lifted generator set `dΓ(S)`. -/
def fockCommutant {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    (S : Set (Module.End K V)) :
    Subalgebra K (Module.End K (ExteriorAlgebra K V)) where
  carrier := {X | ∀ T ∈ S, X * fockDerivLift T = fockDerivLift T * X}
  mul_mem' {X Y} hX hY T hT := by
    calc (X * Y) * fockDerivLift T = X * (Y * fockDerivLift T) := mul_assoc _ _ _
      _ = X * (fockDerivLift T * Y) := by rw [hY T hT]
      _ = (X * fockDerivLift T) * Y := (mul_assoc _ _ _).symm
      _ = (fockDerivLift T * X) * Y := by rw [hX T hT]
      _ = fockDerivLift T * (X * Y) := mul_assoc _ _ _
  one_mem' T _ := by rw [one_mul, mul_one]
  add_mem' {X Y} hX hY T hT := by
    rw [add_mul, mul_add, hX T hT, hY T hT]
  zero_mem' T _ := by rw [zero_mul, mul_zero]
  algebraMap_mem' r T _ := Algebra.commutes r (fockDerivLift T)

/-- Combined set of single-nucleon spin, isospin, and Gamow–Teller tensor-product
generators `S ⊗ T` on `Nucleon1Space ℂ n_orb`. -/
def spinIsospinGenerators1 (n_orb : ℕ) : Set (Module.End ℂ (Nucleon1Space ℂ n_orb)) :=
  {G | ∃ S T : Matrix (Fin 2) (Fin 2) ℂ, G = toEnd1 (liftSpinAlg S * liftIsospinAlg T)}

theorem liftSpin_mem_spinIsospinGenerators1 {n_orb : ℕ} (S : Matrix (Fin 2) (Fin 2) ℂ) :
    toEnd1 (liftSpinAlg (n_orb := n_orb) S) ∈ spinIsospinGenerators1 n_orb :=
  ⟨S, 1, by simp⟩

theorem liftIsospin_mem_spinIsospinGenerators1 {n_orb : ℕ} (T : Matrix (Fin 2) (Fin 2) ℂ) :
    toEnd1 (liftIsospinAlg (n_orb := n_orb) T) ∈ spinIsospinGenerators1 n_orb :=
  ⟨1, T, by simp⟩

theorem wignerSU4GamowTeller_mem_spinIsospinGenerators1 {n_orb : ℕ} (a b : Fin 3) :
    toEnd1 (wignerSU4GamowTeller (n_orb := n_orb) a b) ∈ spinIsospinGenerators1 n_orb :=
  ⟨(1 / 2 : ℂ) • InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma a,
    InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma b, by
    unfold wignerSU4GamowTeller liftSpinIsospin
    rw [map_smul (liftSpinAlg (K := ℂ) (n_orb := n_orb)), smul_mul_assoc,
      map_smul (toEnd1 (K := ℂ) (n_orb := n_orb))]⟩

/-- Every Fock-lifted orbital operator `dΓ(O ⊗ 1_S ⊗ 1_T)` commutes with all Fock-lifted
spin, isospin, and Wigner `SU(4)` generators, hence lies in `fockCommutant`. -/
theorem liftOrbital_mem_spinIsospin_fockCommutant {n_orb : ℕ}
    (O : Matrix (Fin n_orb) (Fin n_orb) ℂ) :
    fockDerivLift (toEnd1 (liftOrbitalAlg O)) ∈
      fockCommutant (spinIsospinGenerators1 n_orb) := by
  intro G hG
  rcases hG with ⟨S, T, rfl⟩
  apply fockDerivLift_comm_of_comm
  change toEnd1 (liftOrbitalAlg O) * toEnd1 (liftSpinAlg S * liftIsospinAlg T) =
    toEnd1 (liftSpinAlg S * liftIsospinAlg T) * toEnd1 (liftOrbitalAlg O)
  rw [← map_mul, ← map_mul]
  congr 1
  calc liftOrbitalAlg O * (liftSpinAlg S * liftIsospinAlg T)
      = (liftOrbitalAlg O * liftSpinAlg S) * liftIsospinAlg T := (mul_assoc _ _ _).symm
    _ = (liftSpinAlg S * liftOrbitalAlg O) * liftIsospinAlg T := by
        rw [liftOrbitalAlg_comm_liftSpinAlg]
    _ = liftSpinAlg S * (liftOrbitalAlg O * liftIsospinAlg T) := mul_assoc _ _ _
    _ = liftSpinAlg S * (liftIsospinAlg T * liftOrbitalAlg O) := by
        rw [liftOrbitalAlg_comm_liftIsospinAlg]
    _ = (liftSpinAlg S * liftIsospinAlg T) * liftOrbitalAlg O := (mul_assoc _ _ _).symm

/-- Conjugation algebra automorphism `X ↦ J₀ * X * J₀` induced by an involution `J₀² = 1`. -/
def involutionCartanAut {A : Type*} [Ring A] [Algebra ℝ A]
    (J₀ : A) (hJ : J₀ * J₀ = 1) : A →ₐ[ℝ] A where
  toFun X := J₀ * X * J₀
  map_one' := by rw [mul_one, hJ]
  map_mul' X Y := by
    calc J₀ * (X * Y) * J₀ = J₀ * X * (1 * Y) * J₀ := by noncomm_ring
      _ = J₀ * X * ((J₀ * J₀) * Y) * J₀ := by rw [hJ]
      _ = (J₀ * X * J₀) * (J₀ * Y * J₀) := by noncomm_ring
  map_zero' := by simp
  map_add' X Y := by noncomm_ring
  commutes' r := by
    calc J₀ * algebraMap ℝ A r * J₀ = (algebraMap ℝ A r * J₀) * J₀ := by
          rw [← Algebra.commutes]
      _ = algebraMap ℝ A r * (J₀ * J₀) := mul_assoc _ _ _
      _ = algebraMap ℝ A r := by rw [hJ, mul_one]

theorem involutionCartanAut_involutive {A : Type*} [Ring A] [Algebra ℝ A]
    (J₀ : A) (hJ : J₀ * J₀ = 1) (X : A) :
    involutionCartanAut J₀ hJ (involutionCartanAut J₀ hJ X) = X := by
  change J₀ * (J₀ * X * J₀) * J₀ = X
  calc J₀ * (J₀ * X * J₀) * J₀ = (J₀ * J₀) * X * (J₀ * J₀) := by noncomm_ring
    _ = X := by rw [hJ, one_mul, mul_one]

/-- Sheet projectors `sheetPlus (phRefInvolution P_ref) = P_ref` and
`sheetMinus (phRefInvolution P_ref) = 1 - P_ref`, together with the Cartan commutant vs.
horizontal sheet-flip decomposition linking `ParaKahlerSuperGrassmannianNoether` and
`NeutronStabilizationPauliBridge`. -/
theorem phRefInvolution_commutant_vs_horizontal {A : Type*} [Ring A] [Algebra ℝ A]
    {P_ref : A} (hP : P_ref * P_ref = P_ref) (X : A) :
    let J₀ := phRefInvolution P_ref
    let θ := involutionCartanAut J₀ (phRefInvolution_sq hP)
    sheetPlus J₀ = P_ref ∧
    sheetMinus J₀ = 1 - P_ref ∧
    θ (cartanK θ X) = cartanK θ X ∧
    θ (cartanP θ X) = -cartanP θ X ∧
    cartanK θ X + cartanP θ X = X ∧
    P_ref * cartanK θ X * (1 - P_ref) = 0 ∧
    P_ref * cartanP θ X * (1 - P_ref) = P_ref * cartanP θ X := by
  intro J₀ θ
  have hJ : J₀ * J₀ = 1 := phRefInvolution_sq hP
  have hplus : sheetPlus J₀ = P_ref := by
    unfold sheetPlus
    have h1 : 1 + J₀ = (2 : ℝ) • P_ref := by
      dsimp [J₀, phRefInvolution]
      rw [two_smul, two_mul, ← add_sub_assoc (1 : A) (P_ref + P_ref) 1,
        add_comm (1 : A) (P_ref + P_ref), add_sub_cancel_right]
    rw [h1, smul_smul]
    norm_num
  have hminus : sheetMinus J₀ = 1 - P_ref := by
    unfold sheetMinus
    have h1 : 1 - J₀ = (2 : ℝ) • (1 - P_ref) := by
      dsimp [J₀, phRefInvolution]
      rw [show (2 : ℝ) • (1 - P_ref) = 2 * (1 - P_ref) by
        rw [show (2 : ℝ) = 1 + 1 by ring, add_smul, one_smul]; noncomm_ring]
      noncomm_ring
    rw [h1, smul_smul]
    norm_num
  have hcart := cartan_decomposition θ (involutionCartanAut_involutive J₀ hJ) X
  have hcommK : cartanK θ X * J₀ = J₀ * cartanK θ X := by
    have hfix : J₀ * cartanK θ X * J₀ = cartanK θ X := hcart.1
    calc cartanK θ X * J₀ = (J₀ * cartanK θ X * J₀) * J₀ := by rw [hfix]
      _ = J₀ * cartanK θ X * (J₀ * J₀) := by noncomm_ring
      _ = J₀ * cartanK θ X := by rw [hJ, mul_one]
  have hantiP : cartanP θ X * J₀ + J₀ * cartanP θ X = 0 := by
    have hneg : J₀ * cartanP θ X * J₀ = -cartanP θ X := hcart.2.1
    have h1 : cartanP θ X * J₀ = -(J₀ * cartanP θ X) := by
      calc cartanP θ X * J₀ = -((-cartanP θ X) * J₀) := by noncomm_ring
        _ = -((J₀ * cartanP θ X * J₀) * J₀) := by rw [hneg]
        _ = -(J₀ * cartanP θ X * (J₀ * J₀)) := by noncomm_ring
        _ = -(J₀ * cartanP θ X) := by rw [hJ, mul_one]
    rw [h1, neg_add_cancel]
  have hnoflip := commutant_cannot_flip_sheet hJ hcommK
  have hflip := horizontal_sheet_flip_eq hJ hantiP
  rw [hplus, hminus] at hnoflip hflip
  exact ⟨hplus, hminus, hcart.1, hcart.2.1, hcart.2.2, hnoflip, hflip⟩

end FockCommutants

-- ============================================================================
-- Section 5: Pair Channels & Fock-Lifted Casimirs
-- ============================================================================

section PairChannelsAndCasimirs

open InfoGeometry.Physics.NuclearQuasiparticleCAR
open InfoGeometry.Physics.TwoStrandJonesCasimir
open InfoGeometry.Nuclear.WignerSU4ExteriorHodgeKlein
open InfoGeometry.Nuclear.IsospinNambuFourBlockDoubling
open InfoGeometry.Physics.NuclearWignerSupermultiplet
open InfoGeometry.Physics.NuclearSpinIsospinTensorRepresentation

/-- Spin-singlet / isovector `(S = 0, T = 1)` proton–proton pair annihilation operator
`a_{(o₂, ↓, p)} a_{(o₁, ↑, p)} - a_{(o₂, ↑, p)} a_{(o₁, ↓, p)}` in `QuasiparticleCAR`. -/
def pairAnnihilationS0T1_pp {n_orb : ℕ} {A : Type*} [Ring A]
    (car : QuasiparticleCAR (Nucleon1Idx n_orb) A) (o₁ o₂ : Fin n_orb) : A :=
  car.pairAnnihilation (o₁, 0, 0) (o₂, 1, 0) - car.pairAnnihilation (o₁, 1, 0) (o₂, 0, 0)

/-- Spin-singlet / isovector `(S = 0, T = 1)` proton–proton pair creation operator. -/
def pairCreationS0T1_pp {n_orb : ℕ} {A : Type*} [Ring A]
    (car : QuasiparticleCAR (Nucleon1Idx n_orb) A) (o₁ o₂ : Fin n_orb) : A :=
  car.pairCreation (o₁, 0, 0) (o₂, 1, 0) - car.pairCreation (o₁, 1, 0) (o₂, 0, 0)

/-- Spin-triplet / isoscalar `(S = 1, T = 0)` deuteron (`M_S = +1`) pair annihilation operator
`a_{(o₂, ↑, n)} a_{(o₁, ↑, p)} - a_{(o₂, ↑, p)} a_{(o₁, ↑, n)}` in `QuasiparticleCAR`. -/
def pairAnnihilationS1T0_deut {n_orb : ℕ} {A : Type*} [Ring A]
    (car : QuasiparticleCAR (Nucleon1Idx n_orb) A) (o₁ o₂ : Fin n_orb) : A :=
  car.pairAnnihilation (o₁, 0, 0) (o₂, 0, 1) - car.pairAnnihilation (o₁, 0, 1) (o₂, 0, 0)

/-- Spin-triplet / isoscalar `(S = 1, T = 0)` deuteron (`M_S = +1`) pair creation operator. -/
def pairCreationS1T0_deut {n_orb : ℕ} {A : Type*} [Ring A]
    (car : QuasiparticleCAR (Nucleon1Idx n_orb) A) (o₁ o₂ : Fin n_orb) : A :=
  car.pairCreation (o₁, 0, 0) (o₂, 0, 1) - car.pairCreation (o₁, 0, 1) (o₂, 0, 0)

/-- Orbital exchange symmetry of `(S=0, T=1)` and `(S=1, T=0)` pair creators:
both channels are symmetric under orbital swap `o₁ ↔ o₂` (`S`-wave compatible). -/
theorem pairCreation_channels_orbital_symmetric {n_orb : ℕ} {A : Type*} [Ring A]
    (car : QuasiparticleCAR (Nucleon1Idx n_orb) A) (o₁ o₂ : Fin n_orb) :
    pairCreationS0T1_pp car o₂ o₁ = pairCreationS0T1_pp car o₁ o₂ ∧
    pairCreationS1T0_deut car o₂ o₁ = pairCreationS1T0_deut car o₁ o₂ := by
  refine ⟨?_, ?_⟩
  · unfold pairCreationS0T1_pp
    rw [car.pairCreation_swap (o₁, 0, 0) (o₂, 1, 0),
      car.pairCreation_swap (o₁, 1, 0) (o₂, 0, 0)]
    noncomm_ring
  · unfold pairCreationS1T0_deut
    rw [car.pairCreation_swap (o₁, 0, 0) (o₂, 0, 1),
      car.pairCreation_swap (o₁, 0, 1) (o₂, 0, 0)]
    noncomm_ring

/-- Exact QBA commutators and Pauli-blocking defects for `(S=0, T=1)` and `(S=1, T=0)`
intra-orbital pair modes on `QuasiparticleCAR (Nucleon1Idx n_orb) A`. -/
theorem pair_channels_qba_pauli_defect {n_orb : ℕ} {A : Type*} [Ring A] [Algebra ℝ A]
    (car : QuasiparticleCAR (Nucleon1Idx n_orb) A) (o : Fin n_orb) :
    let iS0a : Nucleon1Idx n_orb := (o, 0, 0)
    let iS0b : Nucleon1Idx n_orb := (o, 1, 0)
    let iS1a : Nucleon1Idx n_orb := (o, 0, 0)
    let iS1b : Nucleon1Idx n_orb := (o, 0, 1)
    pairAnnihilationS0T1_pp car o o = (2 : ℝ) • car.pairAnnihilation iS0a iS0b ∧
    pairCreationS0T1_pp car o o = (2 : ℝ) • car.pairCreation iS0a iS0b ∧
    QuasiparticleCAR.comm (car.pairAnnihilation iS0a iS0b) (car.pairCreation iS0a iS0b) =
      1 - car.pairPauliDefect iS0a iS0b iS0a iS0b ∧
    pairAnnihilationS1T0_deut car o o = (2 : ℝ) • car.pairAnnihilation iS1a iS1b ∧
    pairCreationS1T0_deut car o o = (2 : ℝ) • car.pairCreation iS1a iS1b ∧
    QuasiparticleCAR.comm (car.pairAnnihilation iS1a iS1b) (car.pairCreation iS1a iS1b) =
      1 - car.pairPauliDefect iS1a iS1b iS1a iS1b := by
  intro iS0a iS0b iS1a iS1b
  have hne0 : iS0a ≠ iS0b := by intro h; simp [iS0a, iS0b] at h
  have hne1 : iS1a ≠ iS1b := by intro h; simp [iS1a, iS1b] at h
  have htwo : ∀ x : A, x - (-x) = (2 : ℝ) • x := by
    intro x
    rw [sub_neg_eq_add, show (2 : ℝ) = 1 + 1 by ring, add_smul, one_smul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold pairAnnihilationS0T1_pp
    rw [car.pairAnnihilation_swap iS0a iS0b]
    exact htwo _
  · unfold pairCreationS0T1_pp
    rw [car.pairCreation_swap iS0a iS0b]
    exact htwo _
  · rw [car.comm_pairAnnihilation_pairCreation_same iS0a iS0b hne0,
      car.pairPauliDefect_same iS0a iS0b hne0]
  · unfold pairAnnihilationS1T0_deut
    rw [car.pairAnnihilation_swap iS1a iS1b]
    exact htwo _
  · unfold pairCreationS1T0_deut
    rw [car.pairCreation_swap iS1a iS1b]
    exact htwo _
  · rw [car.comm_pairAnnihilation_pairCreation_same iS1a iS1b hne1,
      car.pairPauliDefect_same iS1a iS1b hne1]

/-- Unified `(S=0, T=1) ⊕ (S=1, T=0)` pair-channel synthesis across `TwoStrandJonesCasimir`,
`NeutronStabilizationPauliBridge`, `WignerSU4ExteriorHodgeKlein` (`6 = 3_{T=1} ⊕ 3_{T=0}`),
and `IsospinNambuFourBlockDoubling` (`T = 0 ⊕ T = 1` Peirce split). -/
theorem sWave_pair_channels_unified_synthesis {n : ℕ}
    (g0 g1 : ℂ) (ΔT1 ΔT0 : Matrix (Fin n) (Fin n) ℂ) :
    (antisymSWaveProj.comp projS0T1 = projS0T1 ∧
      totalSpinIsospinExchange.comp projS0T1 = -projS0T1) ∧
    (antisymSWaveProj.comp projS1T0 = projS1T0 ∧
      totalSpinIsospinExchange.comp projS1T0 = -projS1T0) ∧
    (spinLift spinSquared + isospinLift spinSquared).comp antisymSWaveProj =
      (2 : ℂ) • antisymSWaveProj ∧
    (spinLift spinSquared - isospinLift spinSquared).comp antisymSWaveProj =
      (2 : ℂ) • (projS1T0 - projS0T1) ∧
    ((pairingCompetitionHam g0 g1).comp projS0T1 = (-g1) • projS0T1 ∧
      (pairingCompetitionHam g0 g1).comp projS1T0 = (-g0) • projS1T0) ∧
    (twoNucleonTrace pairingChannel01 = 3 ∧
      twoNucleonTrace pairingChannel10 = 3 ∧
      twoNucleonTrace wignerPairing6A = 6 ∧
      twoNucleonSU4Casimir * wignerPairing6A = (5 : ℂ) • wignerPairing6A) ∧
    ((1 / 2 : ℂ) • (pnPairingIso2 ΔT1 ΔT0 + isospinSwap2 * pnPairingIso2 ΔT1 ΔT0 * isospinSwap2) =
        pnPairingIso2 ΔT1 0 ∧
      (1 / 2 : ℂ) • (pnPairingIso2 ΔT1 ΔT0 - isospinSwap2 * pnPairingIso2 ΔT1 ΔT0 * isospinSwap2) =
        pnPairingIso2 0 ΔT0) := by
  have hw := wignerPairing6A_orthogonal_3_plus_3_split
  exact ⟨sWave_pairing_channels_are_antisymmetric.1,
    sWave_pairing_channels_are_antisymmetric.2,
    spin_add_isospin_on_antisymSWave,
    spin_sub_isospin_on_antisymSWave,
    pairingCompetitionHam_on_isovector_and_deuteron g0 g1,
    ⟨hw.2.2.2.2.2.1, hw.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2⟩,
    pnPairingIso2_T1_T0_peirce ΔT1 ΔT0⟩

/-- Orthogonal `isospinProj2Sym` (`T=1`) and `isospinProj2Antisym` (`T=0`) Peirce projectors
from `IsospinNambuFourBlockDoubling` sum to `1` and satisfy projector algebra. -/
theorem isospinProj2_sym_antisym_peirce {n : ℕ} :
    (isospinProj2Sym (n := n)) * isospinProj2Sym = isospinProj2Sym ∧
    (isospinProj2Antisym (n := n)) * isospinProj2Antisym = isospinProj2Antisym ∧
    (isospinProj2Sym (n := n)) * isospinProj2Antisym = 0 ∧
    (isospinProj2Sym (n := n)) + isospinProj2Antisym = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j a b
    fin_cases i <;> fin_cases j <;>
      simp [isospinProj2Sym, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;>
      by_cases h : a = b <;> simp [h] <;> norm_num
  · ext i j a b
    fin_cases i <;> fin_cases j <;>
      simp [isospinProj2Antisym, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;>
      by_cases h : a = b <;> simp [h] <;> norm_num
  · ext i j a b
    fin_cases i <;> fin_cases j <;>
      simp [isospinProj2Sym, isospinProj2Antisym, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.one_apply]
  · ext i j a b
    fin_cases i <;> fin_cases j <;>
      simp [isospinProj2Sym, isospinProj2Antisym, Matrix.one_apply] <;>
      by_cases h : a = b <;> simp [h] <;> norm_num

/-- Skew-Hermitian `su(2)` Fock spin generators `J_a = dΓ(-i S_a)` satisfying
`[J_0, J_1] = J_2`, `[J_1, J_2] = J_0`, `[J_2, J_0] = J_1`. -/
def fockSpinSU2Gen (n_orb : ℕ) (a : Fin 3) : Module.End ℂ (FockAlgebra ℂ n_orb) :=
  fockDerivLift (toEnd1 ((-Complex.I) • wignerSU4Spin (n_orb := n_orb) a))

/-- Skew-Hermitian `su(2)_T` Fock isospin generators `I_b = dΓ(-i T_b)`. -/
def fockIsospinSU2Gen (n_orb : ℕ) (b : Fin 3) : Module.End ℂ (FockAlgebra ℂ n_orb) :=
  fockDerivLift (toEnd1 ((-Complex.I) • wignerSU4Isospin (n_orb := n_orb) b))

/-- Fock-lifted quadratic spin Casimir `S² = ∑ a, (dΓ(S_a))²` on `FockAlgebra ℂ n_orb`. -/
def fockSpinCasimir (n_orb : ℕ) : Module.End ℂ (FockAlgebra ℂ n_orb) :=
  ∑ a : Fin 3,
    fockDerivLift (toEnd1 (wignerSU4Spin (n_orb := n_orb) a)) *
      fockDerivLift (toEnd1 (wignerSU4Spin (n_orb := n_orb) a))

/-- Fock-lifted quadratic isospin Casimir `T² = ∑ b, (dΓ(T_b))²` on `FockAlgebra ℂ n_orb`. -/
def fockIsospinCasimir (n_orb : ℕ) : Module.End ℂ (FockAlgebra ℂ n_orb) :=
  ∑ b : Fin 3,
    fockDerivLift (toEnd1 (wignerSU4Isospin (n_orb := n_orb) b)) *
      fockDerivLift (toEnd1 (wignerSU4Isospin (n_orb := n_orb) b))

private theorem pauli_comm_01 :
    InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma 0 *
        InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma 1 -
      InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma 1 *
        InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma 0 =
      (2 * Complex.I) • InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma 2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma,
      InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma1,
      InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma2,
      InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma3,
      Matrix.mul_apply, Fin.sum_univ_two]
  all_goals ring

private theorem pauli_comm_12_sigma :
    InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma 1 *
        InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma 2 -
      InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma 2 *
        InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma 1 =
      (2 * Complex.I) • InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma,
      InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma1,
      InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma2,
      InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma3,
      Matrix.mul_apply, Fin.sum_univ_two]
  all_goals ring

private theorem pauli_comm_20_sigma :
    InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma 2 *
        InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma 0 -
      InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma 0 *
        InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma 2 =
      (2 * Complex.I) • InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma,
      InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma1,
      InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma2,
      InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma3,
      Matrix.mul_apply, Fin.sum_univ_two]
  all_goals rw [mul_assoc, Complex.I_mul_I]; ring

private theorem fockSpinSU2Gen_eq (n_orb : ℕ) (a : Fin 3) :
    fockSpinSU2Gen n_orb a =
      (-Complex.I) • fockDerivLift (toEnd1 (wignerSU4Spin (n_orb := n_orb) a)) := by
  unfold fockSpinSU2Gen
  rw [map_smul, fockDerivLift_smul]

private theorem fockIsospinSU2Gen_eq (n_orb : ℕ) (b : Fin 3) :
    fockIsospinSU2Gen n_orb b =
      (-Complex.I) • fockDerivLift (toEnd1 (wignerSU4Isospin (n_orb := n_orb) b)) := by
  unfold fockIsospinSU2Gen
  rw [map_smul, fockDerivLift_smul]

private theorem fockSpinCasimir_eq_neg_su2 (n_orb : ℕ) :
    fockSpinCasimir n_orb =
      -(fockSpinSU2Gen n_orb 0 * fockSpinSU2Gen n_orb 0 +
        fockSpinSU2Gen n_orb 1 * fockSpinSU2Gen n_orb 1 +
        fockSpinSU2Gen n_orb 2 * fockSpinSU2Gen n_orb 2) := by
  have hsq : ∀ a : Fin 3,
      fockSpinSU2Gen n_orb a * fockSpinSU2Gen n_orb a =
        -(fockDerivLift (toEnd1 (wignerSU4Spin (n_orb := n_orb) a)) *
          fockDerivLift (toEnd1 (wignerSU4Spin (n_orb := n_orb) a))) := by
    intro a
    rw [fockSpinSU2Gen_eq, smul_mul_assoc, mul_smul_comm, smul_smul]
    have hi : (-Complex.I) * (-Complex.I) = -1 := by
      calc (-Complex.I) * (-Complex.I) = Complex.I ^ 2 := by ring
        _ = -1 := Complex.I_sq
    rw [hi, neg_one_smul]
  unfold fockSpinCasimir
  rw [Fin.sum_univ_three, hsq 0, hsq 1, hsq 2]
  abel

private theorem fockIsospinCasimir_eq_neg_su2 (n_orb : ℕ) :
    fockIsospinCasimir n_orb =
      -(fockIsospinSU2Gen n_orb 0 * fockIsospinSU2Gen n_orb 0 +
        fockIsospinSU2Gen n_orb 1 * fockIsospinSU2Gen n_orb 1 +
        fockIsospinSU2Gen n_orb 2 * fockIsospinSU2Gen n_orb 2) := by
  have hsq : ∀ b : Fin 3,
      fockIsospinSU2Gen n_orb b * fockIsospinSU2Gen n_orb b =
        -(fockDerivLift (toEnd1 (wignerSU4Isospin (n_orb := n_orb) b)) *
          fockDerivLift (toEnd1 (wignerSU4Isospin (n_orb := n_orb) b))) := by
    intro b
    rw [fockIsospinSU2Gen_eq, smul_mul_assoc, mul_smul_comm, smul_smul]
    have hi : (-Complex.I) * (-Complex.I) = -1 := by
      calc (-Complex.I) * (-Complex.I) = Complex.I ^ 2 := by ring
        _ = -1 := Complex.I_sq
    rw [hi, neg_one_smul]
  unfold fockIsospinCasimir
  rw [Fin.sum_univ_three, hsq 0, hsq 1, hsq 2]
  abel

/-- Fock-lifted spin Casimir commutes with every Fock spin generator (via
`ParaKahlerSuperGrassmannianNoether.su2_casimir_comm`). -/
theorem fockSpinCasimir_comm_gens (n_orb : ℕ) :
    let J0 := fockSpinSU2Gen n_orb 0
    let J1 := fockSpinSU2Gen n_orb 1
    let J2 := fockSpinSU2Gen n_orb 2
    algComm J0 J1 = J2 ∧
    algComm J1 J2 = J0 ∧
    algComm J2 J0 = J1 ∧
    algComm (fockSpinCasimir n_orb) (fockDerivLift (toEnd1 (wignerSU4Spin (n_orb := n_orb) 0))) = 0 ∧
    algComm (fockSpinCasimir n_orb) (fockDerivLift (toEnd1 (wignerSU4Spin (n_orb := n_orb) 1))) = 0 ∧
    algComm (fockSpinCasimir n_orb) (fockDerivLift (toEnd1 (wignerSU4Spin (n_orb := n_orb) 2))) = 0 := by
  have hsu2 : ∀ a b c : Fin 3,
      InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma a *
          InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma b -
        InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma b *
          InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma a =
        (2 * Complex.I) • InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma c →
      algComm (fockSpinSU2Gen n_orb a) (fockSpinSU2Gen n_orb b) = fockSpinSU2Gen n_orb c := by
    intro a b c hpauli
    unfold algComm fockSpinSU2Gen
    change fockDerivLift (toEnd1 ((-Complex.I) • wignerSU4Spin a)) *
        fockDerivLift (toEnd1 ((-Complex.I) • wignerSU4Spin b)) -
      fockDerivLift (toEnd1 ((-Complex.I) • wignerSU4Spin b)) *
        fockDerivLift (toEnd1 ((-Complex.I) • wignerSU4Spin a)) =
      fockDerivLift (toEnd1 ((-Complex.I) • wignerSU4Spin c))
    rw [← fockDerivLift_comm]
    congr 1
    change toEnd1 ((-Complex.I) • wignerSU4Spin a) * toEnd1 ((-Complex.I) • wignerSU4Spin b) -
        toEnd1 ((-Complex.I) • wignerSU4Spin b) * toEnd1 ((-Complex.I) • wignerSU4Spin a) =
      toEnd1 ((-Complex.I) • wignerSU4Spin c)
    rw [← map_mul, ← map_mul, ← map_sub]
    congr 1
    unfold wignerSU4Spin
    have hmul :
        ((-Complex.I) • ((1 / 2 : ℂ) •
          liftSpinAlg (n_orb := n_orb) (InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma a))) *
        ((-Complex.I) • ((1 / 2 : ℂ) •
          liftSpinAlg (n_orb := n_orb) (InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma b))) -
        ((-Complex.I) • ((1 / 2 : ℂ) •
          liftSpinAlg (n_orb := n_orb) (InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma b))) *
        ((-Complex.I) • ((1 / 2 : ℂ) •
          liftSpinAlg (n_orb := n_orb) (InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma a))) =
        ((-Complex.I) * (1 / 2 : ℂ) * ((-Complex.I) * (1 / 2 : ℂ))) •
          (liftSpinAlg (n_orb := n_orb) (InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma a *
              InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma b -
            InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma b *
              InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma a)) := by
      rw [map_sub, map_mul, map_mul]
      simp only [smul_smul, smul_mul_assoc, mul_smul_comm, ← smul_sub]
    rw [hmul, hpauli, map_smul (liftSpinAlg (K := ℂ) (n_orb := n_orb)), smul_smul, smul_smul]
    congr 1
    have hi : Complex.I ^ 2 = -1 := Complex.I_sq
    calc (-Complex.I) * (1 / 2 : ℂ) * ((-Complex.I) * (1 / 2 : ℂ)) * (2 * Complex.I)
        = (Complex.I ^ 2) * (1 / 2 : ℂ) * Complex.I := by ring
      _ = (-1) * (1 / 2 : ℂ) * Complex.I := by rw [hi]
      _ = (-Complex.I) * (1 / 2 : ℂ) := by ring
  have h01 := hsu2 0 1 2 pauli_comm_01
  have h12 := hsu2 1 2 0 pauli_comm_12_sigma
  have h20 := hsu2 2 0 1 pauli_comm_20_sigma
  have hcas := su2_casimir_comm
    (fockSpinSU2Gen n_orb 0) (fockSpinSU2Gen n_orb 1) (fockSpinSU2Gen n_orb 2)
    h01 h12 h20
  have hcomm_of : ∀ a : Fin 3,
      algComm (fockSpinSU2Gen n_orb 0 * fockSpinSU2Gen n_orb 0 +
          fockSpinSU2Gen n_orb 1 * fockSpinSU2Gen n_orb 1 +
          fockSpinSU2Gen n_orb 2 * fockSpinSU2Gen n_orb 2)
        (fockSpinSU2Gen n_orb a) = 0 →
      algComm (fockSpinCasimir n_orb)
        (fockDerivLift (toEnd1 (wignerSU4Spin (n_orb := n_orb) a))) = 0 := by
    intro a ha
    rw [fockSpinCasimir_eq_neg_su2]
    have hgen : fockDerivLift (toEnd1 (wignerSU4Spin (n_orb := n_orb) a)) =
        Complex.I • fockSpinSU2Gen n_orb a := by
      rw [fockSpinSU2Gen_eq, smul_smul]
      have hi : Complex.I * (-Complex.I) = 1 := by
        calc Complex.I * (-Complex.I) = -(Complex.I ^ 2) := by ring
          _ = -(-1) := by rw [Complex.I_sq]
          _ = 1 := by norm_num
      rw [hi, one_smul]
    rw [hgen]
    unfold algComm at ha ⊢
    set C := fockSpinSU2Gen n_orb 0 * fockSpinSU2Gen n_orb 0 +
      fockSpinSU2Gen n_orb 1 * fockSpinSU2Gen n_orb 1 +
      fockSpinSU2Gen n_orb 2 * fockSpinSU2Gen n_orb 2
    set J := fockSpinSU2Gen n_orb a
    have hCJ : C * J = J * C := sub_eq_zero.mp ha
    have hneg : J * (-C) = -(J * C) := mul_neg J C
    change -(C * (Complex.I • J)) - (Complex.I • J) * (-C) = 0
    rw [mul_smul_comm, smul_mul_assoc, hneg, smul_neg, hCJ, sub_self]
  exact ⟨h01, h12, h20, hcomm_of 0 hcas.1, hcomm_of 1 hcas.2.1, hcomm_of 2 hcas.2.2⟩

/-- Fock-lifted isospin Casimir commutes with every Fock isospin generator (via
`ParaKahlerSuperGrassmannianNoether.su2_casimir_comm`). -/
theorem fockIsospinCasimir_comm_gens (n_orb : ℕ) :
    let I0 := fockIsospinSU2Gen n_orb 0
    let I1 := fockIsospinSU2Gen n_orb 1
    let I2 := fockIsospinSU2Gen n_orb 2
    algComm I0 I1 = I2 ∧
    algComm I1 I2 = I0 ∧
    algComm I2 I0 = I1 ∧
    algComm (fockIsospinCasimir n_orb)
      (fockDerivLift (toEnd1 (wignerSU4Isospin (n_orb := n_orb) 0))) = 0 ∧
    algComm (fockIsospinCasimir n_orb)
      (fockDerivLift (toEnd1 (wignerSU4Isospin (n_orb := n_orb) 1))) = 0 ∧
    algComm (fockIsospinCasimir n_orb)
      (fockDerivLift (toEnd1 (wignerSU4Isospin (n_orb := n_orb) 2))) = 0 := by
  have hsu2 : ∀ a b c : Fin 3,
      InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma a *
          InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma b -
        InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma b *
          InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma a =
        (2 * Complex.I) • InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma c →
      algComm (fockIsospinSU2Gen n_orb a) (fockIsospinSU2Gen n_orb b) = fockIsospinSU2Gen n_orb c := by
    intro a b c hpauli
    unfold algComm fockIsospinSU2Gen
    change fockDerivLift (toEnd1 ((-Complex.I) • wignerSU4Isospin a)) *
        fockDerivLift (toEnd1 ((-Complex.I) • wignerSU4Isospin b)) -
      fockDerivLift (toEnd1 ((-Complex.I) • wignerSU4Isospin b)) *
        fockDerivLift (toEnd1 ((-Complex.I) • wignerSU4Isospin a)) =
      fockDerivLift (toEnd1 ((-Complex.I) • wignerSU4Isospin c))
    rw [← fockDerivLift_comm]
    congr 1
    change toEnd1 ((-Complex.I) • wignerSU4Isospin a) * toEnd1 ((-Complex.I) • wignerSU4Isospin b) -
        toEnd1 ((-Complex.I) • wignerSU4Isospin b) * toEnd1 ((-Complex.I) • wignerSU4Isospin a) =
      toEnd1 ((-Complex.I) • wignerSU4Isospin c)
    rw [← map_mul, ← map_mul, ← map_sub]
    congr 1
    unfold wignerSU4Isospin
    have hmul :
        ((-Complex.I) • ((1 / 2 : ℂ) •
          liftIsospinAlg (n_orb := n_orb) (InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma a))) *
        ((-Complex.I) • ((1 / 2 : ℂ) •
          liftIsospinAlg (n_orb := n_orb) (InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma b))) -
        ((-Complex.I) • ((1 / 2 : ℂ) •
          liftIsospinAlg (n_orb := n_orb) (InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma b))) *
        ((-Complex.I) • ((1 / 2 : ℂ) •
          liftIsospinAlg (n_orb := n_orb) (InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma a))) =
        ((-Complex.I) * (1 / 2 : ℂ) * ((-Complex.I) * (1 / 2 : ℂ))) •
          (liftIsospinAlg (n_orb := n_orb) (InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma a *
              InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma b -
            InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma b *
              InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma a)) := by
      rw [map_sub, map_mul, map_mul]
      simp only [smul_smul, smul_mul_assoc, mul_smul_comm, ← smul_sub]
    rw [hmul, hpauli, map_smul (liftIsospinAlg (K := ℂ) (n_orb := n_orb)), smul_smul, smul_smul]
    congr 1
    have hi : Complex.I ^ 2 = -1 := Complex.I_sq
    calc (-Complex.I) * (1 / 2 : ℂ) * ((-Complex.I) * (1 / 2 : ℂ)) * (2 * Complex.I)
        = (Complex.I ^ 2) * (1 / 2 : ℂ) * Complex.I := by ring
      _ = (-1) * (1 / 2 : ℂ) * Complex.I := by rw [hi]
      _ = (-Complex.I) * (1 / 2 : ℂ) := by ring
  have h01 := hsu2 0 1 2 pauli_comm_01
  have h12 := hsu2 1 2 0 pauli_comm_12_sigma
  have h20 := hsu2 2 0 1 pauli_comm_20_sigma
  have hcas := su2_casimir_comm
    (fockIsospinSU2Gen n_orb 0) (fockIsospinSU2Gen n_orb 1) (fockIsospinSU2Gen n_orb 2)
    h01 h12 h20
  have hcomm_of : ∀ b : Fin 3,
      algComm (fockIsospinSU2Gen n_orb 0 * fockIsospinSU2Gen n_orb 0 +
          fockIsospinSU2Gen n_orb 1 * fockIsospinSU2Gen n_orb 1 +
          fockIsospinSU2Gen n_orb 2 * fockIsospinSU2Gen n_orb 2)
        (fockIsospinSU2Gen n_orb b) = 0 →
      algComm (fockIsospinCasimir n_orb)
        (fockDerivLift (toEnd1 (wignerSU4Isospin (n_orb := n_orb) b))) = 0 := by
    intro b hb
    rw [fockIsospinCasimir_eq_neg_su2]
    have hgen : fockDerivLift (toEnd1 (wignerSU4Isospin (n_orb := n_orb) b)) =
        Complex.I • fockIsospinSU2Gen n_orb b := by
      rw [fockIsospinSU2Gen_eq, smul_smul]
      have hi : Complex.I * (-Complex.I) = 1 := by
        calc Complex.I * (-Complex.I) = -(Complex.I ^ 2) := by ring
          _ = -(-1) := by rw [Complex.I_sq]
          _ = 1 := by norm_num
      rw [hi, one_smul]
    rw [hgen]
    unfold algComm at hb ⊢
    set C := fockIsospinSU2Gen n_orb 0 * fockIsospinSU2Gen n_orb 0 +
      fockIsospinSU2Gen n_orb 1 * fockIsospinSU2Gen n_orb 1 +
      fockIsospinSU2Gen n_orb 2 * fockIsospinSU2Gen n_orb 2
    set J := fockIsospinSU2Gen n_orb b
    have hCJ : C * J = J * C := sub_eq_zero.mp hb
    have hneg : J * (-C) = -(J * C) := mul_neg J C
    change -(C * (Complex.I • J)) - (Complex.I • J) * (-C) = 0
    rw [mul_smul_comm, smul_mul_assoc, hneg, smul_neg, hCJ, sub_self]
  exact ⟨h01, h12, h20, hcomm_of 0 hcas.1, hcomm_of 1 hcas.2.1, hcomm_of 2 hcas.2.2⟩

/-- Fock spin and isospin Casimirs commute on `FockAlgebra ℂ n_orb`, and single-nucleon
Wigner `SU(4)` Casimir equals `(15/4) • 1` on both `SpinPair` and `Nucleon1Idx n_orb`. -/
theorem fockSpin_comm_fockIsospin_casimir (n_orb : ℕ) :
    fockSpinCasimir n_orb * fockIsospinCasimir n_orb =
      fockIsospinCasimir n_orb * fockSpinCasimir n_orb ∧
    wignerSU4Casimir = (15 / 4 : ℂ) • (1 : ChiralTensorRecoupling.SpinPair) ∧
    su4Casimir = (15 / 4 : ℂ) • (1 : ChiralTensorRecoupling.SpinPair) ∧
    (∑ a : Fin 3, wignerSU4Spin (n_orb := n_orb) a * wignerSU4Spin (n_orb := n_orb) a) +
      (∑ b : Fin 3, wignerSU4Isospin (n_orb := n_orb) b * wignerSU4Isospin (n_orb := n_orb) b) +
      (∑ a : Fin 3, ∑ b : Fin 3,
        wignerSU4GamowTeller (n_orb := n_orb) a b * wignerSU4GamowTeller (n_orb := n_orb) a b) =
      (15 / 4 : ℂ) • (1 : Matrix (Nucleon1Idx n_orb) (Nucleon1Idx n_orb) ℂ) := by
  have hgen : ∀ a b : Fin 3,
      fockDerivLift (toEnd1 (wignerSU4Spin (n_orb := n_orb) a)) *
          fockDerivLift (toEnd1 (wignerSU4Isospin (n_orb := n_orb) b)) =
        fockDerivLift (toEnd1 (wignerSU4Isospin (n_orb := n_orb) b)) *
          fockDerivLift (toEnd1 (wignerSU4Spin (n_orb := n_orb) a)) := by
    intro a b
    unfold wignerSU4Spin wignerSU4Isospin
    rw [map_smul, map_smul, fockDerivLift_smul, fockDerivLift_smul,
      smul_mul_assoc, mul_smul_comm, mul_smul_comm, smul_mul_assoc,
      fockSpin_comm_fockIsospin]
  have hcomm : fockSpinCasimir n_orb * fockIsospinCasimir n_orb =
      fockIsospinCasimir n_orb * fockSpinCasimir n_orb := by
    unfold fockSpinCasimir fockIsospinCasimir
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hab := hgen a b
    calc (fockDerivLift (toEnd1 (wignerSU4Spin a)) * fockDerivLift (toEnd1 (wignerSU4Spin a))) *
          (fockDerivLift (toEnd1 (wignerSU4Isospin b)) * fockDerivLift (toEnd1 (wignerSU4Isospin b)))
        = fockDerivLift (toEnd1 (wignerSU4Spin a)) *
            (fockDerivLift (toEnd1 (wignerSU4Spin a)) * fockDerivLift (toEnd1 (wignerSU4Isospin b))) *
            fockDerivLift (toEnd1 (wignerSU4Isospin b)) := by noncomm_ring
      _ = fockDerivLift (toEnd1 (wignerSU4Spin a)) *
            (fockDerivLift (toEnd1 (wignerSU4Isospin b)) * fockDerivLift (toEnd1 (wignerSU4Spin a))) *
            fockDerivLift (toEnd1 (wignerSU4Isospin b)) := by rw [hab]
      _ = (fockDerivLift (toEnd1 (wignerSU4Spin a)) * fockDerivLift (toEnd1 (wignerSU4Isospin b))) *
            (fockDerivLift (toEnd1 (wignerSU4Spin a)) * fockDerivLift (toEnd1 (wignerSU4Isospin b))) := by
            noncomm_ring
      _ = (fockDerivLift (toEnd1 (wignerSU4Isospin b)) * fockDerivLift (toEnd1 (wignerSU4Spin a))) *
            (fockDerivLift (toEnd1 (wignerSU4Isospin b)) * fockDerivLift (toEnd1 (wignerSU4Spin a))) := by
            rw [hab]
      _ = fockDerivLift (toEnd1 (wignerSU4Isospin b)) *
            (fockDerivLift (toEnd1 (wignerSU4Spin a)) * fockDerivLift (toEnd1 (wignerSU4Isospin b))) *
            fockDerivLift (toEnd1 (wignerSU4Spin a)) := by noncomm_ring
      _ = fockDerivLift (toEnd1 (wignerSU4Isospin b)) *
            (fockDerivLift (toEnd1 (wignerSU4Isospin b)) * fockDerivLift (toEnd1 (wignerSU4Spin a))) *
            fockDerivLift (toEnd1 (wignerSU4Spin a)) := by rw [hab]
      _ = (fockDerivLift (toEnd1 (wignerSU4Isospin b)) * fockDerivLift (toEnd1 (wignerSU4Isospin b))) *
          (fockDerivLift (toEnd1 (wignerSU4Spin a)) * fockDerivLift (toEnd1 (wignerSU4Spin a))) := by
            noncomm_ring
  exact ⟨hcomm, wigner_su4_casimir, su4Casimir_eq_fifteen_fourths, wignerSU4_casimir_nucleon1 n_orb⟩

end PairChannelsAndCasimirs

-- ============================================================================
-- Section 6: Parent–Daughter Beta-Decay Q-Values & Fock Bookkeeping
-- ============================================================================

section BetaDecayFockBookkeeping

/-- Fock proton number operator `N_p = dΓ(P_p)`. -/
def fockProtonNumber (n_orb : ℕ) : Module.End ℂ (FockAlgebra ℂ n_orb) :=
  fockDerivLift (toEnd1 (protonProj1 n_orb))

/-- Fock neutron number operator `N_n = dΓ(P_n)`. -/
def fockNeutronNumber (n_orb : ℕ) : Module.End ℂ (FockAlgebra ℂ n_orb) :=
  fockDerivLift (toEnd1 (neutronProj1 n_orb))

/-- Total Fock baryon number operator `N_A = dΓ(1)`. -/
def fockTotalNumber (n_orb : ℕ) : Module.End ℂ (FockAlgebra ℂ n_orb) :=
  fockDerivLift (1 : Module.End ℂ (Nucleon1Space ℂ n_orb))

/-- Fock-lifted Fermi `β⁻` transition operator `dΓ(τ_+)` converting neutron (`t=1`) → proton (`t=0`). -/
def fockBetaMinusFermi (n_orb : ℕ) : Module.End ℂ (FockAlgebra ℂ n_orb) :=
  fockDerivLift (toEnd1 (liftIsospinAlg (n_orb := n_orb) !![(0 : ℂ), 1; 0, 0]))

/-- Fock-lifted Fermi `β⁺` transition operator `dΓ(τ_-)` converting proton (`t=0`) → neutron (`t=1`). -/
def fockBetaPlusFermi (n_orb : ℕ) : Module.End ℂ (FockAlgebra ℂ n_orb) :=
  fockDerivLift (toEnd1 (liftIsospinAlg (n_orb := n_orb) !![(0 : ℂ), 0; 1, 0]))

/-- Fock-lifted Gamow–Teller `β⁻` transition operator `dΓ(σ_a ⊗ τ_+)`. -/
def fockBetaMinusGT (n_orb : ℕ) (a : Fin 3) : Module.End ℂ (FockAlgebra ℂ n_orb) :=
  fockDerivLift (toEnd1 (liftSpinAlg (InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma a) *
    liftIsospinAlg (n_orb := n_orb) !![(0 : ℂ), 1; 0, 0]))

/-- Exact Fock charge/baryon bookkeeping for Fermi and Gamow–Teller `β⁻`/`β⁺` transitions:
`[N_p, O_{β⁻}] = +O_{β⁻}`, `[N_n, O_{β⁻}] = -O_{β⁻}`, `[N_A, O_{β⁻}] = 0`. -/
theorem fockBeta_number_commutators (n_orb : ℕ) (a : Fin 3) :
    (fockProtonNumber n_orb * fockBetaMinusFermi n_orb -
        fockBetaMinusFermi n_orb * fockProtonNumber n_orb = fockBetaMinusFermi n_orb) ∧
    (fockNeutronNumber n_orb * fockBetaMinusFermi n_orb -
        fockBetaMinusFermi n_orb * fockNeutronNumber n_orb = -fockBetaMinusFermi n_orb) ∧
    (fockTotalNumber n_orb * fockBetaMinusFermi n_orb -
        fockBetaMinusFermi n_orb * fockTotalNumber n_orb = 0) ∧
    (fockProtonNumber n_orb * fockBetaPlusFermi n_orb -
        fockBetaPlusFermi n_orb * fockProtonNumber n_orb = -fockBetaPlusFermi n_orb) ∧
    (fockNeutronNumber n_orb * fockBetaPlusFermi n_orb -
        fockBetaPlusFermi n_orb * fockNeutronNumber n_orb = fockBetaPlusFermi n_orb) ∧
    (fockProtonNumber n_orb * fockBetaMinusGT n_orb a -
        fockBetaMinusGT n_orb a * fockProtonNumber n_orb = fockBetaMinusGT n_orb a) ∧
    (fockNeutronNumber n_orb * fockBetaMinusGT n_orb a -
        fockBetaMinusGT n_orb a * fockNeutronNumber n_orb = -fockBetaMinusGT n_orb a) := by
  have hp_tau : (!![(1 : ℂ), 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) * !![0, 1; 0, 0] -
      !![(0 : ℂ), 1; 0, 0] * !![1, 0; 0, 0] = !![0, 1; 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hn_tau : (!![(0 : ℂ), 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) * !![0, 1; 0, 0] -
      !![(0 : ℂ), 1; 0, 0] * !![0, 0; 0, 1] = -!![0, 1; 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hp_taum : (!![(1 : ℂ), 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) * !![0, 0; 1, 0] -
      !![(0 : ℂ), 0; 1, 0] * !![1, 0; 0, 0] = -!![0, 0; 1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hn_taum : (!![(0 : ℂ), 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) * !![0, 0; 1, 0] -
      !![(0 : ℂ), 0; 1, 0] * !![0, 0; 0, 1] = !![0, 0; 1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hlift : ∀ (M N : Matrix (Fin 2) (Fin 2) ℂ),
      (toEnd1 (liftIsospinAlg (n_orb := n_orb) M)).comp
          (toEnd1 (liftIsospinAlg (n_orb := n_orb) N)) -
        (toEnd1 (liftIsospinAlg (n_orb := n_orb) N)).comp
          (toEnd1 (liftIsospinAlg (n_orb := n_orb) M)) =
        toEnd1 (liftIsospinAlg (n_orb := n_orb) (M * N - N * M)) := by
    intro M N
    change toEnd1 (liftIsospinAlg M) * toEnd1 (liftIsospinAlg N) -
      toEnd1 (liftIsospinAlg N) * toEnd1 (liftIsospinAlg M) = _
    rw [← map_mul (toEnd1 (K := ℂ) (n_orb := n_orb)),
      ← map_mul (toEnd1 (K := ℂ) (n_orb := n_orb)),
      ← map_sub (toEnd1 (K := ℂ) (n_orb := n_orb)),
      ← map_mul (liftIsospinAlg (K := ℂ) (n_orb := n_orb)),
      ← map_mul (liftIsospinAlg (K := ℂ) (n_orb := n_orb)),
      ← map_sub (liftIsospinAlg (K := ℂ) (n_orb := n_orb))]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold fockProtonNumber fockBetaMinusFermi protonProj1
    rw [← fockDerivLift_comm, hlift, hp_tau]
  · unfold fockNeutronNumber fockBetaMinusFermi neutronProj1
    rw [← fockDerivLift_comm, hlift, hn_tau, map_neg, map_neg]
    have hneg : fockDerivLift (-toEnd1 (liftIsospinAlg (n_orb := n_orb) !![(0 : ℂ), 1; 0, 0])) =
        -fockDerivLift (toEnd1 (liftIsospinAlg (n_orb := n_orb) !![(0 : ℂ), 1; 0, 0])) := by
      rw [← neg_one_smul ℂ (toEnd1 (liftIsospinAlg (n_orb := n_orb) !![(0 : ℂ), 1; 0, 0])),
        fockDerivLift_smul]
      module
    exact hneg
  · unfold fockTotalNumber fockBetaMinusFermi
    rw [← fockDerivLift_comm]
    have h1 : (1 : Module.End ℂ (Nucleon1Space ℂ n_orb)).comp
        (toEnd1 (liftIsospinAlg !![(0 : ℂ), 1; 0, 0])) -
      (toEnd1 (liftIsospinAlg !![(0 : ℂ), 1; 0, 0])).comp
        (1 : Module.End ℂ (Nucleon1Space ℂ n_orb)) = 0 := by
      simp [Module.End.one_eq_id]
    rw [h1, fockDerivLift_zero]
  · unfold fockProtonNumber fockBetaPlusFermi protonProj1
    rw [← fockDerivLift_comm, hlift, hp_taum, map_neg, map_neg]
    rw [← neg_one_smul ℂ (toEnd1 (liftIsospinAlg (n_orb := n_orb) !![(0 : ℂ), 0; 1, 0])),
      fockDerivLift_smul]
    module
  · unfold fockNeutronNumber fockBetaPlusFermi neutronProj1
    rw [← fockDerivLift_comm, hlift, hn_taum]
  · unfold fockProtonNumber fockBetaMinusGT protonProj1
    rw [← fockDerivLift_comm]
    have hdiff :
        (toEnd1 (liftIsospinAlg (n_orb := n_orb) !![(1 : ℂ), 0; 0, 0])).comp
            (toEnd1 (liftSpinAlg (InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma a) *
              liftIsospinAlg !![(0 : ℂ), 1; 0, 0])) -
          (toEnd1 (liftSpinAlg (InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma a) *
              liftIsospinAlg !![(0 : ℂ), 1; 0, 0])).comp
            (toEnd1 (liftIsospinAlg (n_orb := n_orb) !![(1 : ℂ), 0; 0, 0])) =
          toEnd1 (liftSpinAlg (InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma a) *
            liftIsospinAlg !![(0 : ℂ), 1; 0, 0]) := by
      change toEnd1 (liftIsospinAlg !![(1 : ℂ), 0; 0, 0]) *
          toEnd1 (liftSpinAlg (InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma a) *
            liftIsospinAlg !![(0 : ℂ), 1; 0, 0]) -
        toEnd1 (liftSpinAlg (InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma a) *
            liftIsospinAlg !![(0 : ℂ), 1; 0, 0]) *
          toEnd1 (liftIsospinAlg !![(1 : ℂ), 0; 0, 0]) = _
      rw [← map_mul (toEnd1 (K := ℂ) (n_orb := n_orb)),
        ← map_mul (toEnd1 (K := ℂ) (n_orb := n_orb)),
        ← map_sub (toEnd1 (K := ℂ) (n_orb := n_orb))]
      congr 1
      calc liftIsospinAlg !![(1 : ℂ), 0; 0, 0] *
            (liftSpinAlg (InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma a) *
              liftIsospinAlg !![(0 : ℂ), 1; 0, 0]) -
          (liftSpinAlg (InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma a) *
            liftIsospinAlg !![(0 : ℂ), 1; 0, 0]) *
            liftIsospinAlg !![(1 : ℂ), 0; 0, 0]
          = liftSpinAlg (InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma a) *
              (liftIsospinAlg !![(1 : ℂ), 0; 0, 0] * liftIsospinAlg !![(0 : ℂ), 1; 0, 0] -
                liftIsospinAlg !![(0 : ℂ), 1; 0, 0] * liftIsospinAlg !![(1 : ℂ), 0; 0, 0]) := by
              rw [← mul_assoc, ← liftSpinAlg_comm_liftIsospinAlg]; noncomm_ring
        _ = liftSpinAlg (InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma a) *
              liftIsospinAlg !![(0 : ℂ), 1; 0, 0] := by
              rw [← map_mul (liftIsospinAlg (K := ℂ) (n_orb := n_orb)),
                ← map_mul (liftIsospinAlg (K := ℂ) (n_orb := n_orb)),
                ← map_sub (liftIsospinAlg (K := ℂ) (n_orb := n_orb)), hp_tau]
    rw [hdiff]
  · unfold fockNeutronNumber fockBetaMinusGT neutronProj1
    rw [← fockDerivLift_comm]
    have hdiff :
        (toEnd1 (liftIsospinAlg (n_orb := n_orb) !![(0 : ℂ), 0; 0, 1])).comp
            (toEnd1 (liftSpinAlg (InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma a) *
              liftIsospinAlg !![(0 : ℂ), 1; 0, 0])) -
          (toEnd1 (liftSpinAlg (InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma a) *
              liftIsospinAlg !![(0 : ℂ), 1; 0, 0])).comp
            (toEnd1 (liftIsospinAlg (n_orb := n_orb) !![(0 : ℂ), 0; 0, 1])) =
          (-1 : ℂ) • toEnd1
            (liftSpinAlg (InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma a) *
              liftIsospinAlg !![(0 : ℂ), 1; 0, 0]) := by
      change toEnd1 (liftIsospinAlg !![(0 : ℂ), 0; 0, 1]) *
          toEnd1 (liftSpinAlg (InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma a) *
            liftIsospinAlg !![(0 : ℂ), 1; 0, 0]) -
        toEnd1 (liftSpinAlg (InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma a) *
            liftIsospinAlg !![(0 : ℂ), 1; 0, 0]) *
          toEnd1 (liftIsospinAlg !![(0 : ℂ), 0; 0, 1]) = _
      rw [← map_mul (toEnd1 (K := ℂ) (n_orb := n_orb)),
        ← map_mul (toEnd1 (K := ℂ) (n_orb := n_orb)),
        ← map_sub (toEnd1 (K := ℂ) (n_orb := n_orb)),
        ← map_smul (toEnd1 (K := ℂ) (n_orb := n_orb))]
      congr 1
      calc liftIsospinAlg !![(0 : ℂ), 0; 0, 1] *
            (liftSpinAlg (InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma a) *
              liftIsospinAlg !![(0 : ℂ), 1; 0, 0]) -
          (liftSpinAlg (InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma a) *
            liftIsospinAlg !![(0 : ℂ), 1; 0, 0]) *
            liftIsospinAlg !![(0 : ℂ), 0; 0, 1]
          = liftSpinAlg (InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma a) *
              (liftIsospinAlg !![(0 : ℂ), 0; 0, 1] * liftIsospinAlg !![(0 : ℂ), 1; 0, 0] -
                liftIsospinAlg !![(0 : ℂ), 1; 0, 0] * liftIsospinAlg !![(0 : ℂ), 0; 0, 1]) := by
              rw [← mul_assoc, ← liftSpinAlg_comm_liftIsospinAlg]; noncomm_ring
        _ = (-1 : ℂ) • (liftSpinAlg (InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma a) *
              liftIsospinAlg !![(0 : ℂ), 1; 0, 0]) := by
              rw [← map_mul (liftIsospinAlg (K := ℂ) (n_orb := n_orb)),
                ← map_mul (liftIsospinAlg (K := ℂ) (n_orb := n_orb)),
                ← map_sub (liftIsospinAlg (K := ℂ) (n_orb := n_orb)), hn_tau,
                map_neg, mul_neg, neg_one_smul]
    rw [hdiff, fockDerivLift_smul]
    module

/-- Pauli-blocked `β⁻` operator filter `betaAllowed`:
on an empty proton target (`Rp = 0`), `tau_+` passes cleanly from the neutron sheet;
on a fully occupied proton sheet (`Rp = protonProj1`), `betaAllowed` vanishes identically. -/
theorem betaAllowed_nucleon1_pauli_gate (n_orb : ℕ) :
    let tauPlus := liftIsospinAlg (n_orb := n_orb) !![(0 : ℂ), 1; 0, 0]
    betaAllowed 0 (neutronProj1 n_orb) tauPlus = tauPlus ∧
    betaAllowed (protonProj1 n_orb) (neutronProj1 n_orb) tauPlus = 0 := by
  intro tauPlus
  have hright : tauPlus * neutronProj1 n_orb = tauPlus := by
    unfold tauPlus neutronProj1
    rw [← map_mul]
    congr 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hocc : protonProj1 n_orb * tauPlus = tauPlus := by
    unfold protonProj1 tauPlus
    rw [← map_mul]
    congr 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨?_, pauli_blocked_zero_of_occupied hocc⟩
  unfold betaAllowed
  rw [sub_zero, one_mul, hright]

/-- Parent–daughter `(Z, N+1) → (Z+1, N)` Fock beta-decay Q-value synthesis connecting
Fock number bookkeeping (`ΔZ = +1, ΔN = -1`) to `NeutronStabilizationPauliBridge` and
`NeutronStabilizationPauliCartanBridge.even_even_pairing_stabilization`. -/
theorem fock_betaMinus_Q_threshold_synthesis
    (mn mp me : ℝ) (B : ℕ → ℕ → ℝ) (Z N : ℕ) :
    (qBetaMinusFromMasses mn mp me B Z N =
        qBetaMinus mn mp me (B Z (N + 1)) (B (Z + 1) N)) ∧
    (qBetaMinus mn mp me (B Z (N + 1)) (B (Z + 1) N) ≤ 0 ↔
        qFree mn mp me ≤ B Z (N + 1) - B (Z + 1) N) ∧
    (∀ Q electronK antineutrinoK recoilK : ℝ,
        Q < 0 → betaMinusEnergyBalance Q electronK antineutrinoK recoilK → False) ∧
    (¬ ∃ electronK antineutrinoK recoilK : ℝ,
        0 ≤ electronK ∧ 0 ≤ antineutrinoK ∧ 0 ≤ recoilK ∧
          qBetaMinus roundedNeutronMass roundedProtonMass roundedElectronMass
            roundedDeuteronBinding 0 = electronK + antineutrinoK + recoilK) ∧
    (∀ Δ : ℝ, 2 * Δ ≤ B Z (N + 1) - B (Z + 1) N → qFree mn mp me < 2 * Δ →
        InfoGeometry.Nuclear.NeutronStabilizationPauliCartanBridge.qBetaMinus
          mn mp me (B Z (N + 1)) (B (Z + 1) N) < 0) := by
  refine ⟨qBetaMinusFromMasses_eq mn mp me B Z N,
    betaMinus_nonpositive_iff_binding_threshold mn mp me (B Z (N + 1)) (B (Z + 1) N),
    fun Q e ν r hQ hb => negative_Q_excludes_energy_balance hQ hb,
    rounded_deuteron_beta_decay_energy_forbidden,
    fun Δ hcost hgap =>
      InfoGeometry.Nuclear.NeutronStabilizationPauliCartanBridge.even_even_pairing_stabilization
        hcost hgap⟩

end BetaDecayFockBookkeeping

-- ============================================================================
-- Section 7: Fixed-j Majorana Constellations on Many-Body & Fock Spin Sectors
-- ============================================================================

section FixedJConstellationAttachment

open InfoGeometry.Physics.TwoStrandJonesCasimir

/-- Embed `SpinSector 0` (`twoJ = 0`, `S = 0`) into the singlet sector of `TwoStrandState`. -/
def spinSector0ToTwoStrandSinglet :
    SpinSector 0 →ₗ[ℂ] TwoStrandState where
  toFun c i j :=
    if i = 0 ∧ j = 1 then c 0 / 2
    else if i = 1 ∧ j = 0 then -(c 0 / 2)
    else 0
  map_add' c₁ c₂ := by
    funext i j; fin_cases i <;> fin_cases j <;> simp [add_div, add_comm]
  map_smul' k c := by
    funext i j; fin_cases i <;> fin_cases j <;> simp [mul_div_assoc]

/-- Project `TwoStrandState` onto `SpinSector 0`. -/
def twoStrandSingletToSpinSector0 :
    TwoStrandState →ₗ[ℂ] SpinSector 0 where
  toFun ψ _ := ψ 0 1 - ψ 1 0
  map_add' ψ φ := by funext k; simp; ring
  map_smul' k ψ := by funext k; simp; ring

/-- Embed `SpinSector 2` (`twoJ = 2`, `S = 1`) in Dicke normalization into the triplet
sector of `TwoStrandState`. -/
def spinSector2ToTwoStrandTriplet :
    SpinSector 2 →ₗ[ℂ] TwoStrandState where
  toFun d i j :=
    if i = 0 ∧ j = 0 then d 0
    else if i = 1 ∧ j = 1 then d 2
    else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then d 1 / (Real.sqrt 2 : ℂ)
    else 0
  map_add' d₁ d₂ := by
    funext i j; fin_cases i <;> fin_cases j <;> simp [add_div]
  map_smul' k d := by
    funext i j; fin_cases i <;> fin_cases j <;> simp [mul_div_assoc]

/-- Project `TwoStrandState` onto `SpinSector 2`. -/
def twoStrandTripletToSpinSector2 :
    TwoStrandState →ₗ[ℂ] SpinSector 2 where
  toFun ψ
    | 0 => ψ 0 0
    | 1 => ((Real.sqrt 2 : ℂ) / 2) * (ψ 0 1 + ψ 1 0)
    | 2 => ψ 1 1
  map_add' ψ φ := by
    funext k
    fin_cases k
    · simp
    · simp; ring
    · simp
  map_smul' k ψ := by
    funext k
    fin_cases k
    · simp
    · simp; ring
    · simp

/-- Round-trip isomorphism and Casimir match attaching any `FixedJMajoranaConstellation 0`
to the `S = 0` singlet sector and any `FixedJMajoranaConstellation 2` to the `S = 1`
triplet sector of `TwoStrandJonesCasimir`. -/
theorem attachConstellations_twoStrand_singlet_and_triplet
    (C0 : FixedJMajoranaConstellation 0) (C2 : FixedJMajoranaConstellation 2) :
    let ψ0 := spinSector0ToTwoStrandSinglet C0.state
    let ψ2 := spinSector2ToTwoStrandTriplet C2.state
    twoStrandSingletToSpinSector0 ψ0 = C0.state ∧
    singletProjector ψ0 = ψ0 ∧
    spinSquared ψ0 = (spinCasimirValue 0 : ℂ) • ψ0 ∧
    twoStrandTripletToSpinSector2 ψ2 = C2.state ∧
    tripletProjector ψ2 = ψ2 ∧
    spinSquared ψ2 = (spinCasimirValue 2 : ℂ) • ψ2 := by
  intro ψ0 ψ2
  have hs2_ne : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hs2_sq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have h0_proj : singletProjector ψ0 = ψ0 := by
    funext i j
    fin_cases i <;> fin_cases j <;> simp [ψ0, singletProjector, spinSector0ToTwoStrandSinglet]
    · ring
    · ring
  have h0_cas : spinSquared ψ0 = (spinCasimirValue 0 : ℂ) • ψ0 := by
    rw [spinSquared_eq_two_complement_singlet]
    simp only [LinearMap.smul_apply, LinearMap.sub_apply, one_apply_eq_self]
    rw [h0_proj, sub_self, smul_zero]
    simp [spinCasimirValue, InfoGeometry.Physics.NuclearSymmetrySectors.spinCasimir]
  have h2_trip : tripletProjector ψ2 = ψ2 := by
    funext i j
    fin_cases i <;> fin_cases j <;>
      simp [ψ2, tripletProjector, singletProjector, spinSector2ToTwoStrandTriplet]
  have h2_cas : spinSquared ψ2 = (spinCasimirValue 2 : ℂ) • ψ2 := by
    rw [spinSquared_eq_two_triplet]
    simp only [LinearMap.smul_apply]
    rw [h2_trip]
    congr 1
    unfold spinCasimirValue InfoGeometry.Physics.NuclearSymmetrySectors.spinCasimir
    norm_num
  refine ⟨?_, h0_proj, h0_cas, ?_, h2_trip, h2_cas⟩
  · funext k
    fin_cases k
    simp [ψ0, twoStrandSingletToSpinSector0, spinSector0ToTwoStrandSinglet]
  · funext k
    fin_cases k
    · simp [ψ2, twoStrandTripletToSpinSector2, spinSector2ToTwoStrandTriplet]
    · simp [ψ2, twoStrandTripletToSpinSector2, spinSector2ToTwoStrandTriplet]
      field_simp [hs2_ne]
      ring
    · simp [ψ2, twoStrandTripletToSpinSector2, spinSector2ToTwoStrandTriplet]

/-- Standard single-nucleon basis vector at orbital `o`, spin `s`, and isospin `t`. -/
def nucleonBasis1 (n_orb : ℕ) (o : Fin n_orb) (s t : Fin 2) : Nucleon1Space ℂ n_orb :=
  Pi.single (o, s, t) 1

private theorem wignerSU4Spin_mul_basis (n_orb : ℕ) (o : Fin n_orb) (t : Fin 2) :
    toEnd1 (wignerSU4Spin (n_orb := n_orb) 0) (nucleonBasis1 n_orb o 0 t) =
        (1 / 2 : ℂ) • nucleonBasis1 n_orb o 1 t ∧
    toEnd1 (wignerSU4Spin (n_orb := n_orb) 0) (nucleonBasis1 n_orb o 1 t) =
        (1 / 2 : ℂ) • nucleonBasis1 n_orb o 0 t ∧
    toEnd1 (wignerSU4Spin (n_orb := n_orb) 1) (nucleonBasis1 n_orb o 0 t) =
        (Complex.I / 2) • nucleonBasis1 n_orb o 1 t ∧
    toEnd1 (wignerSU4Spin (n_orb := n_orb) 1) (nucleonBasis1 n_orb o 1 t) =
        (-Complex.I / 2) • nucleonBasis1 n_orb o 0 t ∧
    toEnd1 (wignerSU4Spin (n_orb := n_orb) 2) (nucleonBasis1 n_orb o 0 t) =
        (1 / 2 : ℂ) • nucleonBasis1 n_orb o 0 t ∧
    toEnd1 (wignerSU4Spin (n_orb := n_orb) 2) (nucleonBasis1 n_orb o 1 t) =
        (-1 / 2 : ℂ) • nucleonBasis1 n_orb o 1 t := by
  have heval : ∀ (S : Matrix (Fin 2) (Fin 2) ℂ) (s : Fin 2),
      toEnd1 (liftSpinAlg (n_orb := n_orb) S) (nucleonBasis1 n_orb o s t) =
        S 0 s • nucleonBasis1 n_orb o 0 t + S 1 s • nucleonBasis1 n_orb o 1 t := by
    intro S s
    ext ⟨o', s', t'⟩
    change (Matrix.toLin' (liftSpinAlg S) (nucleonBasis1 n_orb o s t)) (o', s', t') = _
    rw [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Finset.sum_eq_single (o, s, t)]
    · fin_cases s' <;>
      · by_cases ho : o' = o <;> by_cases ht : t' = t <;>
          simp [nucleonBasis1, ho, ht, Prod.ext_iff]
    · intro x _ hx
      simp [nucleonBasis1, hx]
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim
  have hS : ∀ a (s : Fin 2),
      toEnd1 (wignerSU4Spin (n_orb := n_orb) a) (nucleonBasis1 n_orb o s t) =
        (1 / 2 : ℂ) • toEnd1 (liftSpinAlg (n_orb := n_orb)
          (InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma a))
          (nucleonBasis1 n_orb o s t) := by
    intro a s
    unfold wignerSU4Spin
    rw [map_smul, LinearMap.smul_apply]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hS, heval]; simp [InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma,
      InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma1]
  · rw [hS, heval]; simp [InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma,
      InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma1]
  · rw [hS, heval]
    simp [InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma,
      InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma2, smul_smul]
    module
  · rw [hS, heval]
    simp [InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma,
      InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma2, smul_smul]
    module
  · rw [hS, heval]; simp [InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma,
      InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma3]
  · rw [hS, heval]
    simp [InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma,
      InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma3]
    module

/-- Every `1`-nucleon Fock mode `ι ℂ v ∈ ⋀[ℂ]^1` is an exact eigenvector of
`fockSpinCasimir n_orb` with eigenvalue `spinCasimirValue 1 = 3 / 4`. -/
theorem fockSpinCasimir_single_mode (n_orb : ℕ) (v : Nucleon1Space ℂ n_orb) :
    fockSpinCasimir n_orb (ι ℂ v) = (spinCasimirValue 1 : ℂ) • ι ℂ v := by
  have hterm : ∀ a : Fin 3,
      (fockDerivLift (toEnd1 (wignerSU4Spin (n_orb := n_orb) a)) *
        fockDerivLift (toEnd1 (wignerSU4Spin (n_orb := n_orb) a))) (ι ℂ v) =
      (1 / 4 : ℂ) • ι ℂ v := by
    intro a
    change fockDerivLift (toEnd1 (wignerSU4Spin a))
        (fockDerivLift (toEnd1 (wignerSU4Spin a)) (ι ℂ v)) = _
    rw [fockDerivLift, InfoGeometry.CliffordExteriorLift.exteriorLift_ι,
      InfoGeometry.CliffordExteriorLift.exteriorLift_ι]
    have hmul : (toEnd1 (wignerSU4Spin (n_orb := n_orb) a) *
        toEnd1 (wignerSU4Spin (n_orb := n_orb) a)) v = (1 / 4 : ℂ) • v := by
      rw [← map_mul (toEnd1 (K := ℂ) (n_orb := n_orb))]
      have hsq : wignerSU4Spin (n_orb := n_orb) a * wignerSU4Spin (n_orb := n_orb) a =
          (1 / 4 : ℂ) • 1 := by
        unfold wignerSU4Spin
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← map_mul]
        have hs : InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma a *
            InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma a = 1 := by
          fin_cases a <;>
            · ext i j; fin_cases i <;> fin_cases j <;>
                simp [InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma,
                  InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma1,
                  InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma2,
                  InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma3,
                  Matrix.mul_apply, Fin.sum_univ_two]
        rw [hs, map_one]
        norm_num
      rw [hsq, map_smul, map_one, LinearMap.smul_apply, one_apply_eq_self]
    have hmul' : toEnd1 (wignerSU4Spin (n_orb := n_orb) a)
        (toEnd1 (wignerSU4Spin (n_orb := n_orb) a) v) = (1 / 4 : ℂ) • v := hmul
    rw [hmul', map_smul]
  unfold fockSpinCasimir
  rw [Fin.sum_univ_three, LinearMap.add_apply, LinearMap.add_apply, hterm 0, hterm 1, hterm 2]
  have hval : (spinCasimirValue 1 : ℂ) = 3 / 4 := by
    unfold spinCasimirValue InfoGeometry.Physics.NuclearSymmetrySectors.spinCasimir
    norm_num
  rw [hval]
  module

/-- Embed any `SpinSector 1` (`j = 1/2`) state into the `A = 1` Fock sector at fixed orbital
`o` and isospin `t`. -/
def fockSpin1HalfSectorEmbed (n_orb : ℕ) (o : Fin n_orb) (t : Fin 2) :
    SpinSector 1 →ₗ[ℂ] FockAlgebra ℂ n_orb where
  toFun c := c 0 • ι ℂ (nucleonBasis1 n_orb o 0 t) + c 1 • ι ℂ (nucleonBasis1 n_orb o 1 t)
  map_add' c₁ c₂ := by simp only [Pi.add_apply, add_smul]; abel
  map_smul' k c := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul]

theorem fockSpin1HalfSectorEmbed_mem_and_casimir (n_orb : ℕ) (o : Fin n_orb) (t : Fin 2)
    (C1 : FixedJMajoranaConstellation 1) :
    let ψ := fockSpin1HalfSectorEmbed n_orb o t C1.state
    ψ ∈ ⋀[ℂ]^1 (Nucleon1Space ℂ n_orb) ∧
    fockSpinCasimir n_orb ψ = (spinCasimirValue 1 : ℂ) • ψ := by
  intro ψ
  refine ⟨?_, ?_⟩
  · have hmem : ∀ s : Fin 2, ι ℂ (nucleonBasis1 n_orb o s t) ∈ ⋀[ℂ]^1 (Nucleon1Space ℂ n_orb) := by
      intro s
      rw [← ExteriorAlgebra.ιMulti_span_fixedDegree ℂ 1]
      apply Submodule.subset_span
      refine ⟨fun _ => nucleonBasis1 n_orb o s t, ?_⟩
      simp [ExteriorAlgebra.ιMulti_apply]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (hmem 0)) (Submodule.smul_mem _ _ (hmem 1))
  · dsimp [ψ, fockSpin1HalfSectorEmbed]
    rw [map_add, map_smul, map_smul, fockSpinCasimir_single_mode, fockSpinCasimir_single_mode]
    have hval1 : spinCasimirValue 1 = 3 / 4 := by
      unfold spinCasimirValue InfoGeometry.Physics.NuclearSymmetrySectors.spinCasimir
      norm_num
    rw [Complex.coe_smul, hval1]
    module

private def fockProbe1 (n_orb : ℕ) (idx : Nucleon1Idx n_orb) :
    FockAlgebra ℂ n_orb →ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  ExteriorAlgebra.lift ℂ
    ⟨{ toFun := fun v => v idx • !![(0 : ℂ), 1; 0, 0]
       map_add' := fun u v => by simp [Pi.add_apply, add_smul]
       map_smul' := fun k v => by simp [Pi.smul_apply, smul_eq_mul] },
     fun v => by
       change (v idx • !![(0 : ℂ), 1; 0, 0]) * (v idx • !![(0 : ℂ), 1; 0, 0]) = 0
       rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
       have hnil : (!![(0 : ℂ), 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) * !![0, 1; 0, 0] = 0 := by
         ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
       rw [hnil, smul_zero]⟩

private theorem fockProbe1_basis (n_orb : ℕ) (idx : Nucleon1Idx n_orb)
    (o : Fin n_orb) (s t : Fin 2) :
    fockProbe1 n_orb idx (ι ℂ (nucleonBasis1 n_orb o s t)) =
      if (o, s, t) = idx then !![(0 : ℂ), 1; 0, 0] else 0 := by
  change ExteriorAlgebra.lift ℂ _ (ι ℂ (nucleonBasis1 n_orb o s t)) = _
  rw [ExteriorAlgebra.lift_ι_apply]
  by_cases h : (o, s, t) = idx
  · ext i j; fin_cases i <;> fin_cases j <;> simp [nucleonBasis1, h]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [nucleonBasis1, h]

/-- `fockSpin1HalfSectorEmbed` is injective on `SpinSector 1` (non-vacuous Fock image). -/
theorem fockSpin1HalfSectorEmbed_injective (n_orb : ℕ) (o : Fin n_orb) (t : Fin 2) :
    Function.Injective (fockSpin1HalfSectorEmbed n_orb o t) := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  have hprobe : ∀ s₀ : Fin 2, c s₀ = 0 := by
    intro s₀
    have hp := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1)
      (by rw [hc] :
        fockProbe1 n_orb (o, s₀, t) (fockSpin1HalfSectorEmbed n_orb o t c) =
          fockProbe1 n_orb (o, s₀, t) 0)
    rw [map_zero] at hp
    dsimp [fockSpin1HalfSectorEmbed] at hp
    simp only [map_add, map_smul, fockProbe1_basis] at hp
    fin_cases s₀
    · simpa using hp
    · simpa using hp
  ext i
  fin_cases i
  · exact hprobe 0
  · exact hprobe 1

/-- Any `FixedJMajoranaConstellation 1` embeds to a strictly nonzero `1`-nucleon Fock vector. -/
theorem fockSpin1HalfSectorEmbed_ne_zero (n_orb : ℕ) (o : Fin n_orb) (t : Fin 2)
    (C1 : FixedJMajoranaConstellation 1) :
    fockSpin1HalfSectorEmbed n_orb o t C1.state ≠ 0 :=
  (map_ne_zero_iff _ (fockSpin1HalfSectorEmbed_injective n_orb o t)).mpr C1.state_ne_zero

private theorem fockDerivLift_sq_wedge2 {n_orb : ℕ} (T : Module.End ℂ (Nucleon1Space ℂ n_orb))
    (u v : Nucleon1Space ℂ n_orb) :
    (fockDerivLift T * fockDerivLift T) (ι ℂ u * ι ℂ v) =
      ι ℂ (T (T u)) * ι ℂ v + (2 : ℂ) • (ι ℂ (T u) * ι ℂ (T v)) + ι ℂ u * ι ℂ (T (T v)) := by
  change fockDerivLift T (fockDerivLift T (ι ℂ u * ι ℂ v)) = _
  have h1 : fockDerivLift T (ι ℂ u * ι ℂ v) = ι ℂ (T u) * ι ℂ v + ι ℂ u * ι ℂ (T v) := by
    rw [fockDerivLift, InfoGeometry.CliffordExteriorLift.exteriorLift_even_derivation,
      InfoGeometry.CliffordExteriorLift.exteriorLift_ι,
      InfoGeometry.CliffordExteriorLift.exteriorLift_ι]
  rw [h1, map_add, fockDerivLift, InfoGeometry.CliffordExteriorLift.exteriorLift_even_derivation,
    InfoGeometry.CliffordExteriorLift.exteriorLift_even_derivation,
    InfoGeometry.CliffordExteriorLift.exteriorLift_ι,
    InfoGeometry.CliffordExteriorLift.exteriorLift_ι,
    InfoGeometry.CliffordExteriorLift.exteriorLift_ι,
    InfoGeometry.CliffordExteriorLift.exteriorLift_ι]
  module

private theorem fockSpinCasimir_wedge2_basis (n_orb : ℕ)
    (o₀ o₁ : Fin n_orb) (t₀ t₁ : Fin 2) :
    let e00 := ι ℂ (nucleonBasis1 n_orb o₀ 0 t₀) * ι ℂ (nucleonBasis1 n_orb o₁ 0 t₁)
    let e01 := ι ℂ (nucleonBasis1 n_orb o₀ 0 t₀) * ι ℂ (nucleonBasis1 n_orb o₁ 1 t₁)
    let e10 := ι ℂ (nucleonBasis1 n_orb o₀ 1 t₀) * ι ℂ (nucleonBasis1 n_orb o₁ 0 t₁)
    let e11 := ι ℂ (nucleonBasis1 n_orb o₀ 1 t₀) * ι ℂ (nucleonBasis1 n_orb o₁ 1 t₁)
    fockSpinCasimir n_orb e00 = (2 : ℂ) • e00 ∧
    fockSpinCasimir n_orb e11 = (2 : ℂ) • e11 ∧
    fockSpinCasimir n_orb (e01 + e10) = (2 : ℂ) • (e01 + e10) ∧
    fockSpinCasimir n_orb (e01 - e10) = 0 := by
  intro e00 e01 e10 e11
  have hw0 := wignerSU4Spin_mul_basis n_orb o₀ t₀
  have hw1 := wignerSU4Spin_mul_basis n_orb o₁ t₁
  have hTT : ∀ (a : Fin 3) (o : Fin n_orb) (s t : Fin 2),
      toEnd1 (wignerSU4Spin (n_orb := n_orb) a)
          (toEnd1 (wignerSU4Spin (n_orb := n_orb) a) (nucleonBasis1 n_orb o s t)) =
        (1 / 4 : ℂ) • nucleonBasis1 n_orb o s t := by
    intro a o s t
    have hwa := wignerSU4Spin_mul_basis n_orb o t
    fin_cases a <;> fin_cases s <;> dsimp
    · rw [hwa.1, map_smul, hwa.2.1, smul_smul]; norm_num
    · rw [hwa.2.1, map_smul, hwa.1, smul_smul]; norm_num
    · rw [hwa.2.2.1, map_smul, hwa.2.2.2.1, smul_smul]
      have hc : (Complex.I / 2) * (-Complex.I / 2) = 1 / 4 := by
        calc (Complex.I / 2) * (-Complex.I / 2) = -(Complex.I ^ 2) / 4 := by ring
          _ = -(-1) / 4 := by rw [Complex.I_sq]
          _ = 1 / 4 := by norm_num
      rw [hc]
    · rw [hwa.2.2.2.1, map_smul, hwa.2.2.1, smul_smul]
      have hc : (-Complex.I / 2) * (Complex.I / 2) = 1 / 4 := by
        calc (-Complex.I / 2) * (Complex.I / 2) = -(Complex.I ^ 2) / 4 := by ring
          _ = -(-1) / 4 := by rw [Complex.I_sq]
          _ = 1 / 4 := by norm_num
      rw [hc]
    · rw [hwa.2.2.2.2.1, map_smul, hwa.2.2.2.2.1, smul_smul]; norm_num
    · rw [hwa.2.2.2.2.2, map_smul, hwa.2.2.2.2.2, smul_smul]; norm_num
  have hcas00 : fockSpinCasimir n_orb e00 = (2 : ℂ) • e00 := by
    unfold fockSpinCasimir
    rw [Fin.sum_univ_three, LinearMap.add_apply, LinearMap.add_apply]
    dsimp [e00]
    rw [fockDerivLift_sq_wedge2, fockDerivLift_sq_wedge2, fockDerivLift_sq_wedge2,
      hTT 0 o₀ 0 t₀, hTT 0 o₁ 0 t₁, hTT 1 o₀ 0 t₀, hTT 1 o₁ 0 t₁,
      hTT 2 o₀ 0 t₀, hTT 2 o₁ 0 t₁,
      hw0.1, hw1.1, hw0.2.2.1, hw1.2.2.1, hw0.2.2.2.2.1, hw1.2.2.2.2.1]
    simp only [map_smul, smul_mul_assoc, mul_smul_comm, smul_smul]
    have hi : Complex.I / 2 * (Complex.I / 2) = -1 / 4 := by
      calc Complex.I / 2 * (Complex.I / 2) = Complex.I ^ 2 / 4 := by ring
        _ = -1 / 4 := by rw [Complex.I_sq]
    rw [hi]
    module
  have hcas11 : fockSpinCasimir n_orb e11 = (2 : ℂ) • e11 := by
    unfold fockSpinCasimir
    rw [Fin.sum_univ_three, LinearMap.add_apply, LinearMap.add_apply]
    dsimp [e11]
    rw [fockDerivLift_sq_wedge2, fockDerivLift_sq_wedge2, fockDerivLift_sq_wedge2,
      hTT 0 o₀ 1 t₀, hTT 0 o₁ 1 t₁, hTT 1 o₀ 1 t₀, hTT 1 o₁ 1 t₁,
      hTT 2 o₀ 1 t₀, hTT 2 o₁ 1 t₁,
      hw0.2.1, hw1.2.1, hw0.2.2.2.1, hw1.2.2.2.1, hw0.2.2.2.2.2, hw1.2.2.2.2.2]
    simp only [map_smul, smul_mul_assoc, mul_smul_comm, smul_smul]
    have hi : -Complex.I / 2 * (-Complex.I / 2) = -1 / 4 := by
      calc -Complex.I / 2 * (-Complex.I / 2) = Complex.I ^ 2 / 4 := by ring
        _ = -1 / 4 := by rw [Complex.I_sq]
    rw [hi]
    module
  have hcas01 : fockSpinCasimir n_orb e01 = e01 + e10 := by
    unfold fockSpinCasimir
    rw [Fin.sum_univ_three, LinearMap.add_apply, LinearMap.add_apply]
    dsimp [e01]
    rw [fockDerivLift_sq_wedge2, fockDerivLift_sq_wedge2, fockDerivLift_sq_wedge2,
      hTT 0 o₀ 0 t₀, hTT 0 o₁ 1 t₁, hTT 1 o₀ 0 t₀, hTT 1 o₁ 1 t₁,
      hTT 2 o₀ 0 t₀, hTT 2 o₁ 1 t₁,
      hw0.1, hw1.2.1, hw0.2.2.1, hw1.2.2.2.1, hw0.2.2.2.2.1, hw1.2.2.2.2.2]
    simp only [map_smul, smul_mul_assoc, mul_smul_comm, smul_smul]
    have hi : (-Complex.I / 2) * (Complex.I / 2) = (1 / 4 : ℂ) := by
      calc (-Complex.I / 2) * (Complex.I / 2) = -(Complex.I ^ 2) / 4 := by ring
        _ = -(-1) / 4 := by rw [Complex.I_sq]
        _ = 1 / 4 := by norm_num
    rw [show -Complex.I / 2 * (Complex.I / 2) = (1 / 4 : ℂ) from hi]
    change _ = e01 + e10
    dsimp [e01, e10]
    module
  have hcas10 : fockSpinCasimir n_orb e10 = e10 + e01 := by
    unfold fockSpinCasimir
    rw [Fin.sum_univ_three, LinearMap.add_apply, LinearMap.add_apply]
    dsimp [e10]
    rw [fockDerivLift_sq_wedge2, fockDerivLift_sq_wedge2, fockDerivLift_sq_wedge2,
      hTT 0 o₀ 1 t₀, hTT 0 o₁ 0 t₁, hTT 1 o₀ 1 t₀, hTT 1 o₁ 0 t₁,
      hTT 2 o₀ 1 t₀, hTT 2 o₁ 0 t₁,
      hw0.2.1, hw1.1, hw0.2.2.2.1, hw1.2.2.1, hw0.2.2.2.2.2, hw1.2.2.2.2.1]
    simp only [map_smul, smul_mul_assoc, mul_smul_comm, smul_smul]
    have hi : (Complex.I / 2) * (-Complex.I / 2) = (1 / 4 : ℂ) := by
      calc (Complex.I / 2) * (-Complex.I / 2) = -(Complex.I ^ 2) / 4 := by ring
        _ = -(-1) / 4 := by rw [Complex.I_sq]
        _ = 1 / 4 := by norm_num
    rw [show Complex.I / 2 * (-Complex.I / 2) = (1 / 4 : ℂ) from hi]
    change _ = e10 + e01
    dsimp [e01, e10]
    module
  refine ⟨hcas00, hcas11, ?_, ?_⟩
  · rw [map_add, hcas01, hcas10]
    module
  · rw [map_sub, hcas01, hcas10]
    abel

/-- Two-nucleon `S = 0` (`twoJ = 0`) Fock singlet embedding into `⋀[ℂ]^2`. -/
def fockTwoNucleonSingletEmbed (n_orb : ℕ) (o₀ o₁ : Fin n_orb) (t₀ t₁ : Fin 2) :
    SpinSector 0 →ₗ[ℂ] FockAlgebra ℂ n_orb where
  toFun c := c 0 • (ι ℂ (nucleonBasis1 n_orb o₀ 0 t₀) * ι ℂ (nucleonBasis1 n_orb o₁ 1 t₁) -
      ι ℂ (nucleonBasis1 n_orb o₀ 1 t₀) * ι ℂ (nucleonBasis1 n_orb o₁ 0 t₁))
  map_add' c₁ c₂ := by simp only [Pi.add_apply, add_smul]
  map_smul' k c := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_smul]

/-- Two-nucleon `S = 1` (`twoJ = 2`) Fock triplet embedding into `⋀[ℂ]^2`. -/
def fockTwoNucleonTripletEmbed (n_orb : ℕ) (o₀ o₁ : Fin n_orb) (t₀ t₁ : Fin 2) :
    SpinSector 2 →ₗ[ℂ] FockAlgebra ℂ n_orb where
  toFun d :=
    d 0 • (ι ℂ (nucleonBasis1 n_orb o₀ 0 t₀) * ι ℂ (nucleonBasis1 n_orb o₁ 0 t₁)) +
    (d 1 / (Real.sqrt 2 : ℂ)) •
      (ι ℂ (nucleonBasis1 n_orb o₀ 0 t₀) * ι ℂ (nucleonBasis1 n_orb o₁ 1 t₁) +
       ι ℂ (nucleonBasis1 n_orb o₀ 1 t₀) * ι ℂ (nucleonBasis1 n_orb o₁ 0 t₁)) +
    d 2 • (ι ℂ (nucleonBasis1 n_orb o₀ 1 t₀) * ι ℂ (nucleonBasis1 n_orb o₁ 1 t₁))
  map_add' d₁ d₂ := by
    simp only [Pi.add_apply, add_div, add_smul]; abel
  map_smul' k d := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_div_assoc, smul_add, smul_smul]

/-- Attach `FixedJMajoranaConstellation 0` and `FixedJMajoranaConstellation 2` directly to
fixed-`j` eigenspaces of `fockSpinCasimir` inside the two-nucleon Fock sector `⋀[ℂ]^2`. -/
theorem attachConstellations_fock_twoNucleon_S0_and_S1 (n_orb : ℕ)
    (o₀ o₁ : Fin n_orb) (t₀ t₁ : Fin 2)
    (C0 : FixedJMajoranaConstellation 0) (C2 : FixedJMajoranaConstellation 2) :
    let ψ0 := fockTwoNucleonSingletEmbed n_orb o₀ o₁ t₀ t₁ C0.state
    let ψ2 := fockTwoNucleonTripletEmbed n_orb o₀ o₁ t₀ t₁ C2.state
    ψ0 ∈ ⋀[ℂ]^2 (Nucleon1Space ℂ n_orb) ∧
    fockSpinCasimir n_orb ψ0 = (spinCasimirValue 0 : ℂ) • ψ0 ∧
    ψ2 ∈ ⋀[ℂ]^2 (Nucleon1Space ℂ n_orb) ∧
    fockSpinCasimir n_orb ψ2 = (spinCasimirValue 2 : ℂ) • ψ2 := by
  intro ψ0 ψ2
  have hmem2 : ∀ u v : Nucleon1Space ℂ n_orb,
      ι ℂ u * ι ℂ v ∈ ⋀[ℂ]^2 (Nucleon1Space ℂ n_orb) := by
    intro u v
    rw [← ExteriorAlgebra.ιMulti_span_fixedDegree ℂ 2]
    apply Submodule.subset_span
    refine ⟨![u, v], ?_⟩
    simp [ExteriorAlgebra.ιMulti_apply]
  have hcas := fockSpinCasimir_wedge2_basis n_orb o₀ o₁ t₀ t₁
  have h0_cas : fockSpinCasimir n_orb ψ0 = (spinCasimirValue 0 : ℂ) • ψ0 := by
    dsimp [ψ0, fockTwoNucleonSingletEmbed]
    rw [map_smul, hcas.2.2.2, smul_zero]
    simp [spinCasimirValue, InfoGeometry.Physics.NuclearSymmetrySectors.spinCasimir]
  have h2_cas : fockSpinCasimir n_orb ψ2 = (spinCasimirValue 2 : ℂ) • ψ2 := by
    have hval2 : (spinCasimirValue 2 : ℂ) • ψ2 = (2 : ℂ) • ψ2 := by
      congr 1
      unfold spinCasimirValue InfoGeometry.Physics.NuclearSymmetrySectors.spinCasimir
      norm_num
    rw [hval2]
    dsimp [ψ2, fockTwoNucleonTripletEmbed]
    rw [map_add, map_add, map_smul, map_smul, map_smul,
      hcas.1, hcas.2.2.1, hcas.2.1]
    module
  refine ⟨?_, h0_cas, ?_, h2_cas⟩
  · dsimp [ψ0, fockTwoNucleonSingletEmbed]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (hmem2 _ _) (hmem2 _ _))
  · dsimp [ψ2, fockTwoNucleonTripletEmbed]
    exact Submodule.add_mem _
      (Submodule.add_mem _ (Submodule.smul_mem _ _ (hmem2 _ _))
        (Submodule.smul_mem _ _ (Submodule.add_mem _ (hmem2 _ _) (hmem2 _ _))))
      (Submodule.smul_mem _ _ (hmem2 _ _))

private def grassmannG1 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 1, 0, 0;
     0, 0, 0, 0;
     0, 0, 0, 1;
     0, 0, 0, 0]

private def grassmannG2 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, 1, 0;
     0, 0, 0, -1;
     0, 0, 0, 0;
     0, 0, 0, 0]

private theorem grassmannG_sq_and_anticomm :
    grassmannG1 * grassmannG1 = 0 ∧
    grassmannG2 * grassmannG2 = 0 ∧
    grassmannG1 * grassmannG2 + grassmannG2 * grassmannG1 = 0 ∧
    (grassmannG1 * grassmannG2) 0 3 = -1 ∧
    (grassmannG2 * grassmannG1) 0 3 = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [grassmannG1, Matrix.mul_apply, Fin.sum_univ_four]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [grassmannG2, Matrix.mul_apply, Fin.sum_univ_four]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [grassmannG1, grassmannG2]
  · simp [grassmannG1, grassmannG2, Matrix.mul_apply, Fin.sum_univ_four]
  · simp [grassmannG1, grassmannG2, Matrix.mul_apply, Fin.sum_univ_four]

private def fockProbe2 (n_orb : ℕ) (idx₀ idx₁ : Nucleon1Idx n_orb) :
    FockAlgebra ℂ n_orb →ₐ[ℂ] Matrix (Fin 4) (Fin 4) ℂ :=
  ExteriorAlgebra.lift ℂ
    ⟨{ toFun := fun v => v idx₀ • grassmannG1 + v idx₁ • grassmannG2
       map_add' := fun u v => by
         simp only [Pi.add_apply, add_smul]
         abel
       map_smul' := fun k v => by
         simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul] },
     fun v => by
       change (v idx₀ • grassmannG1 + v idx₁ • grassmannG2) *
         (v idx₀ • grassmannG1 + v idx₁ • grassmannG2) = 0
       have hG := grassmannG_sq_and_anticomm
       have hadd : grassmannG2 * grassmannG1 = -(grassmannG1 * grassmannG2) :=
         eq_neg_of_add_eq_zero_right hG.2.2.1
       have haa : (v idx₀ • grassmannG1) * (v idx₀ • grassmannG1) = 0 := by
         rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hG.1, smul_zero]
       have hbb : (v idx₁ • grassmannG2) * (v idx₁ • grassmannG2) = 0 := by
         rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hG.2.1, smul_zero]
       have hab : (v idx₀ • grassmannG1) * (v idx₁ • grassmannG2) +
           (v idx₁ • grassmannG2) * (v idx₀ • grassmannG1) = 0 := by
         rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
           Matrix.smul_mul, Matrix.mul_smul, smul_smul,
           hadd, smul_neg, mul_comm (v idx₁) (v idx₀), add_neg_cancel]
       rw [add_mul, mul_add, mul_add, haa, hbb, zero_add, add_zero, hab]⟩

private theorem fockProbe2_basis (n_orb : ℕ) (idx₀ idx₁ : Nucleon1Idx n_orb)
    (o : Fin n_orb) (s t : Fin 2) :
    fockProbe2 n_orb idx₀ idx₁ (ι ℂ (nucleonBasis1 n_orb o s t)) =
      (if (o, s, t) = idx₀ then grassmannG1 else 0) +
      (if (o, s, t) = idx₁ then grassmannG2 else 0) := by
  change ExteriorAlgebra.lift ℂ _ (ι ℂ (nucleonBasis1 n_orb o s t)) = _
  rw [ExteriorAlgebra.lift_ι_apply]
  by_cases h0 : (o, s, t) = idx₀ <;> by_cases h1 : (o, s, t) = idx₁ <;>
    simp [nucleonBasis1, Pi.single_apply, h0, h1, eq_comm]

/-- `fockTwoNucleonSingletEmbed` is unconditionally injective on `SpinSector 0` (even when
`(o₀, t₀) = (o₁, t₁)`, because `ι(↑) ∧ ι(↓) - ι(↓) ∧ ι(↑) = 2 ι(↑) ∧ ι(↓) ≠ 0`). -/
theorem fockTwoNucleonSingletEmbed_injective (n_orb : ℕ)
    (o₀ o₁ : Fin n_orb) (t₀ t₁ : Fin 2) :
    Function.Injective (fockTwoNucleonSingletEmbed n_orb o₀ o₁ t₀ t₁) := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  have hG := grassmannG_sq_and_anticomm
  have hp := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M 0 3)
    (by rw [hc] :
      fockProbe2 n_orb (o₀, 0, t₀) (o₁, 1, t₁)
        (fockTwoNucleonSingletEmbed n_orb o₀ o₁ t₀ t₁ c) =
        fockProbe2 n_orb (o₀, 0, t₀) (o₁, 1, t₁) 0)
  rw [map_zero] at hp
  dsimp [fockTwoNucleonSingletEmbed] at hp
  simp only [map_smul, map_sub, map_mul, fockProbe2_basis] at hp
  have h00_01 : ¬ ((o₀, (0 : Fin 2), t₀) = (o₁, (1 : Fin 2), t₁)) := by simp
  have h11_00 : ¬ ((o₁, (1 : Fin 2), t₁) = (o₀, (0 : Fin 2), t₀)) := by simp
  have hc0 : c 0 = 0 := by
    by_cases hpair : (o₀, t₀) = (o₁, t₁)
    · have ho : o₀ = o₁ := congrArg Prod.fst hpair
      have ht : t₀ = t₁ := congrArg Prod.snd hpair
      subst ho; subst ht
      simp only [ite_true, h00_01, ite_false, h11_00,
        add_zero, zero_add, Matrix.smul_apply, Matrix.sub_apply,
        smul_eq_mul, hG.2.2.2.1, hG.2.2.2.2] at hp
      have h2 : (-1 : ℂ) - 1 ≠ 0 := by norm_num
      exact (mul_eq_zero.mp hp).resolve_right h2
    · have h10 : ¬ ((o₀, (1 : Fin 2), t₀) = (o₀, (0 : Fin 2), t₀)) := by simp
      have h01 : ¬ ((o₁, (0 : Fin 2), t₁) = (o₁, (1 : Fin 2), t₁)) := by simp
      have h11' : ¬ ((o₀, (1 : Fin 2), t₀) = (o₁, (1 : Fin 2), t₁)) := by
        intro heq
        exact hpair (Prod.ext (congrArg (fun x : Nucleon1Idx n_orb => x.1) heq)
          (congrArg (fun x : Nucleon1Idx n_orb => x.2.2) heq))
      have h00' : ¬ ((o₁, (0 : Fin 2), t₁) = (o₀, (0 : Fin 2), t₀)) := by
        intro heq
        exact hpair (Prod.ext (congrArg (fun x : Nucleon1Idx n_orb => x.1) heq).symm
          (congrArg (fun x : Nucleon1Idx n_orb => x.2.2) heq).symm)
      simp only [ite_true, h00_01, ite_false, h11_00, h10, h01, h11', h00',
        add_zero, zero_add, mul_zero, sub_zero,
        Matrix.smul_apply, smul_eq_mul, hG.2.2.2.1] at hp
      exact (mul_eq_zero.mp hp).resolve_right (by norm_num)
  ext i
  fin_cases i
  exact hc0

/-- Any `FixedJMajoranaConstellation 0` embeds to a strictly nonzero two-nucleon singlet
Fock vector. -/
theorem fockTwoNucleonSingletEmbed_ne_zero (n_orb : ℕ)
    (o₀ o₁ : Fin n_orb) (t₀ t₁ : Fin 2)
    (C0 : FixedJMajoranaConstellation 0) :
    fockTwoNucleonSingletEmbed n_orb o₀ o₁ t₀ t₁ C0.state ≠ 0 :=
  (map_ne_zero_iff _ (fockTwoNucleonSingletEmbed_injective n_orb o₀ o₁ t₀ t₁)).mpr
    C0.state_ne_zero

/-- `fockTwoNucleonTripletEmbed` is injective on `SpinSector 2` whenever the two nucleons
occupy distinct `(orbital, isospin)` slots `(o₀, t₀) ≠ (o₁, t₁)` (Pauli allows `S = 1`
whenever either orbitals differ or `T = 0` proton–neutron isospins differ). -/
theorem fockTwoNucleonTripletEmbed_injective (n_orb : ℕ)
    (o₀ o₁ : Fin n_orb) (t₀ t₁ : Fin 2) (hpair : (o₀, t₀) ≠ (o₁, t₁)) :
    Function.Injective (fockTwoNucleonTripletEmbed n_orb o₀ o₁ t₀ t₁) := by
  rw [injective_iff_map_eq_zero]
  intro d hd
  have hG := grassmannG_sq_and_anticomm
  have hslot_ne : ∀ s : Fin 2, (o₀, s, t₀) ≠ (o₁, s, t₁) := by
    intro s heq
    exact hpair (Prod.ext (congrArg (fun x : Nucleon1Idx n_orb => x.1) heq)
      (congrArg (fun x : Nucleon1Idx n_orb => x.2.2) heq))
  have hslot_sym : ∀ s : Fin 2, (o₁, s, t₁) ≠ (o₀, s, t₀) := fun s h => hslot_ne s h.symm
  have h01f : ((0 : Fin 2) = 1) = False := by simp
  have h10f : ((1 : Fin 2) = 0) = False := by simp
  have hd0 : d 0 = 0 := by
    have hp := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M 0 3)
      (by rw [hd] :
        fockProbe2 n_orb (o₀, 0, t₀) (o₁, 0, t₁)
          (fockTwoNucleonTripletEmbed n_orb o₀ o₁ t₀ t₁ d) =
          fockProbe2 n_orb (o₀, 0, t₀) (o₁, 0, t₁) 0)
    rw [map_zero] at hp
    dsimp [fockTwoNucleonTripletEmbed] at hp
    simp only [map_add, map_smul, map_mul, fockProbe2_basis] at hp
    simp only [ite_true, hslot_ne 0, hslot_sym 0, ite_false,
      Prod.mk.injEq, h10f, and_false, false_and,
      add_zero, zero_add, mul_zero, zero_mul, smul_zero,
      Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul, hG.2.2.2.1] at hp
    exact (mul_eq_zero.mp hp).resolve_right (by norm_num)
  have hd1 : d 1 = 0 := by
    have hp := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M 0 3)
      (by rw [hd] :
        fockProbe2 n_orb (o₀, 0, t₀) (o₁, 1, t₁)
          (fockTwoNucleonTripletEmbed n_orb o₀ o₁ t₀ t₁ d) =
          fockProbe2 n_orb (o₀, 0, t₀) (o₁, 1, t₁) 0)
    rw [map_zero] at hp
    dsimp [fockTwoNucleonTripletEmbed] at hp
    simp only [map_add, map_smul, map_mul, fockProbe2_basis] at hp
    simp only [ite_true, hslot_ne 1, hslot_sym 0, ite_false,
      Prod.mk.injEq, h01f, h10f, and_false, false_and,
      add_zero, zero_add, mul_zero, zero_mul, smul_zero,
      Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul, hG.2.2.2.1] at hp
    have hdiv : d 1 / (Real.sqrt 2 : ℂ) = 0 := (mul_eq_zero.mp hp).resolve_right (by norm_num)
    have hsqrt_ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))
    exact (div_eq_zero_iff.mp hdiv).resolve_right hsqrt_ne
  have hd2 : d 2 = 0 := by
    have hp := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M 0 3)
      (by rw [hd] :
        fockProbe2 n_orb (o₀, 1, t₀) (o₁, 1, t₁)
          (fockTwoNucleonTripletEmbed n_orb o₀ o₁ t₀ t₁ d) =
          fockProbe2 n_orb (o₀, 1, t₀) (o₁, 1, t₁) 0)
    rw [map_zero] at hp
    dsimp [fockTwoNucleonTripletEmbed] at hp
    simp only [map_add, map_smul, map_mul, fockProbe2_basis] at hp
    simp only [ite_true, hslot_ne 1, hslot_sym 1, ite_false,
      Prod.mk.injEq, h01f, and_false, false_and,
      add_zero, zero_add, mul_zero, zero_mul, smul_zero,
      Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul, hG.2.2.2.1] at hp
    exact (mul_eq_zero.mp hp).resolve_right (by norm_num)
  ext i
  fin_cases i
  · exact hd0
  · exact hd1
  · exact hd2

/-- Under `(o₀, t₀) ≠ (o₁, t₁)`, any `FixedJMajoranaConstellation 2` embeds to a strictly
nonzero two-nucleon spin-triplet Fock vector. -/
theorem fockTwoNucleonTripletEmbed_ne_zero (n_orb : ℕ)
    (o₀ o₁ : Fin n_orb) (t₀ t₁ : Fin 2) (hpair : (o₀, t₀) ≠ (o₁, t₁))
    (C2 : FixedJMajoranaConstellation 2) :
    fockTwoNucleonTripletEmbed n_orb o₀ o₁ t₀ t₁ C2.state ≠ 0 :=
  (map_ne_zero_iff _ (fockTwoNucleonTripletEmbed_injective n_orb o₀ o₁ t₀ t₁ hpair)).mpr
    C2.state_ne_zero

/-- Non-vacuous companion to `attachConstellations_fock_twoNucleon_S0_and_S1`: under
`(o₀, t₀) ≠ (o₁, t₁)`, both embedded Fock constellations are strictly nonzero (`ψ0 ≠ 0`,
`ψ2 ≠ 0`) as well as exact `⋀[ℂ]^2` `fockSpinCasimir` eigenstates. -/
theorem attachConstellations_fock_twoNucleon_S0_and_S1_nontrivial (n_orb : ℕ)
    (o₀ o₁ : Fin n_orb) (t₀ t₁ : Fin 2) (hpair : (o₀, t₀) ≠ (o₁, t₁))
    (C0 : FixedJMajoranaConstellation 0) (C2 : FixedJMajoranaConstellation 2) :
    let ψ0 := fockTwoNucleonSingletEmbed n_orb o₀ o₁ t₀ t₁ C0.state
    let ψ2 := fockTwoNucleonTripletEmbed n_orb o₀ o₁ t₀ t₁ C2.state
    ψ0 ∈ ⋀[ℂ]^2 (Nucleon1Space ℂ n_orb) ∧
    fockSpinCasimir n_orb ψ0 = (spinCasimirValue 0 : ℂ) • ψ0 ∧
    ψ0 ≠ 0 ∧
    ψ2 ∈ ⋀[ℂ]^2 (Nucleon1Space ℂ n_orb) ∧
    fockSpinCasimir n_orb ψ2 = (spinCasimirValue 2 : ℂ) • ψ2 ∧
    ψ2 ≠ 0 := by
  have h := attachConstellations_fock_twoNucleon_S0_and_S1 n_orb o₀ o₁ t₀ t₁ C0 C2
  exact ⟨h.1, h.2.1, fockTwoNucleonSingletEmbed_ne_zero n_orb o₀ o₁ t₀ t₁ C0,
    h.2.2.1, h.2.2.2, fockTwoNucleonTripletEmbed_ne_zero n_orb o₀ o₁ t₀ t₁ hpair C2⟩

end FixedJConstellationAttachment

-- ============================================================================
-- Section 8: Explicit Bridges to Erlangen, Para-Kähler, and Pauli Owners
-- ============================================================================

section TargetBridges

open InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare
open InfoGeometry.Canonical.Drazin

-- 8.1 ErlangenNuclearSpacetimeBridge: effectiveSpin, Souriau Grand Potential,
--     concrete TripotentFrame, and inhabited Krein-Drazin core isolation

/-- `ErlangenNuclearSpacetimeBridge.effectiveSpin` recovers `j = twoJ / 2` from the
fixed-`j` sector Casimir `spinCasimirValue twoJ`. -/
theorem erlangen_effectiveSpin_fock_match (twoJ : ℕ) :
    effectiveSpin (spinCasimirValue twoJ) = (twoJ : ℝ) / 2 :=
  effectiveSpin_of_spinCasimirValue twoJ

/-- Souriau nuclear momentum-map grand-potential pairing matched to Fock proton/neutron
number eigenvalues `(Z, N)` on a `(Z + N)`-nucleon Fock wedge product. -/
theorem souriau_fock_grand_potential {n_orb : ℕ}
    (T : ℝ) (ω J : Fin 3 → ℝ) (E μp μn : ℝ)
    (pModes : List (Fin n_orb × Fin 2)) (nModes : List (Fin n_orb × Fin 2)) :
    let vP := pModes.map fun m => (nucleonBasis1 n_orb m.1 m.2 0)
    let vN := nModes.map fun m => (nucleonBasis1 n_orb m.1 m.2 1)
    let Ψ : FockAlgebra ℂ n_orb := (vP.map (ι ℂ)).prod * (vN.map (ι ℂ)).prod
    fockTotalNumber n_orb Ψ = ((pModes.length + nModes.length : ℕ) : ℂ) • Ψ ∧
    souriauPair (souriauVec T ω μp μn)
        (nuclearMomentumMap E J (pModes.length : ℝ) (nModes.length : ℝ)) =
      (E - InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge.dot3 ω J -
        μp * (pModes.length : ℝ) - μn * (nModes.length : ℝ)) / T := by
  intro vP vN Ψ
  refine ⟨?_, souriau_pairing_eq_grand_potential T ω J E μp μn _ _⟩
  have hconcat : Ψ = ((vP ++ vN).map (ι ℂ)).prod := by
    dsimp [Ψ]
    rw [List.map_append, List.prod_append]
  rw [hconcat]
  have hnum := fockNumberOp_prod_ι (K := ℂ) (vP ++ vN)
  have hlen : (vP ++ vN).length = pModes.length + nModes.length := by
    simp [vP, vN]
  rw [hlen] at hnum
  exact hnum

/-- Core/Valence/Particle-Hole 3-block `TripotentFrame` on `Fin 3 × Nucleon1Idx n_orb`:
block `0` = particle (`Pp`), block `1` = valence (`P0`), block `2` = hole/core (`Pm`). -/
def nucleonCoreValenceFrame (n_orb : ℕ) :
    TripotentFrame (Matrix (Fin 3 × Nucleon1Idx n_orb) (Fin 3 × Nucleon1Idx n_orb) ℝ) where
  Pp := Matrix.diagonal fun p => if p.1 = 0 then 1 else 0
  Pm := Matrix.diagonal fun p => if p.1 = 2 then 1 else 0
  hpp := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; funext p; by_cases h : p.1 = 0 <;> simp [h]
  hmm := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; funext p; by_cases h : p.1 = 2 <;> simp [h]
  hpm := by
    rw [Matrix.diagonal_mul_diagonal]
    ext p q
    rcases p with ⟨b, idx⟩
    rcases q with ⟨b', idx'⟩
    by_cases hpq : (b, idx) = (b', idx')
    · rcases Prod.ext_iff.mp hpq with ⟨rfl, rfl⟩
      fin_cases b <;> simp
    · simp [hpq]
  hmp := by
    rw [Matrix.diagonal_mul_diagonal]
    ext p q
    rcases p with ⟨b, idx⟩
    rcases q with ⟨b', idx'⟩
    by_cases hpq : (b, idx) = (b', idx')
    · rcases Prod.ext_iff.mp hpq with ⟨rfl, rfl⟩
      fin_cases b <;> simp
    · simp [hpq]

theorem nucleonCoreValenceFrame_five_grade_properties (n_orb : ℕ)
    (X Q₁ Q₂ : Matrix (Fin 3 × Nucleon1Idx n_orb) (Fin 3 × Nucleon1Idx n_orb) ℝ) :
    let F := nucleonCoreValenceFrame n_orb
    F.gradeM2 X + F.gradeM1 X + F.grade0 X + F.gradeP1 X + F.gradeP2 X = X ∧
    F.grade0 (F.grade0 X * F.grade0 Q₁) = F.grade0 X * F.grade0 Q₁ ∧
    F.gradeP1 Q₁ * F.gradeP1 Q₂ + F.gradeP1 Q₂ * F.gradeP1 Q₁ =
      F.gradeP2 (Q₁ * F.P0 * Q₂ + Q₂ * F.P0 * Q₁) := by
  intro F
  exact ⟨five_grade_resolution_eq F X, grade0_is_subalgebra F X Q₁,
    gradeP1_anticomm_eq_gradeP2 F Q₁ Q₂⟩

/-- Concrete inhabited `krein_drazin_zero_leakage` instantiation on the common single-nucleon
matrix carrier `Matrix (Nucleon1Idx n_orb) (Nucleon1Idx n_orb) ℝ` (`n_orb > 0`) with
nontrivial core generator `Ω = R * Hc - Hc * R ≠ 0`, Krein involution `K = τ₃`, and
explicit core projector `P_core` projecting onto the proton orbital-`0` spin doublet. -/
theorem nucleon_krein_drazin_zero_leakage {n_orb : ℕ} (hn : 0 < n_orb) :
    let P_core : Matrix (Nucleon1Idx n_orb) (Nucleon1Idx n_orb) ℝ :=
      liftOrbitalAlg (Matrix.diagonal fun o => if o.val = 0 then (1 : ℝ) else 0) *
        liftIsospinAlg !![(1 : ℝ), 0; 0, 0]
    let K : Matrix (Nucleon1Idx n_orb) (Nucleon1Idx n_orb) ℝ :=
      liftIsospinAlg !![(1 : ℝ), 0; 0, -1]
    let H : Matrix (Nucleon1Idx n_orb) (Nucleon1Idx n_orb) ℝ :=
      liftSpinAlg !![(0 : ℝ), 1; 1, 0]
    let R : Matrix (Nucleon1Idx n_orb) (Nucleon1Idx n_orb) ℝ :=
      P_core * liftSpinAlg !![(1 : ℝ), 0; 0, -1] * P_core
    let Hc := P_core * H * P_core
    let Ω := R * Hc - Hc * R
    let τ : Matrix (Nucleon1Idx n_orb) (Nucleon1Idx n_orb) ℝ := (1 / 2 : ℝ) • 1
    let G := τ * Ω
    let P_inv := (1 : Matrix (Nucleon1Idx n_orb) (Nucleon1Idx n_orb) ℝ) -
      (1 / 2 : ℝ) • P_core - (1 / 2 : ℝ) • G
    let C := (1 - G) * P_inv
    let Q := 1 - P_core
    Ω ≠ 0 ∧
    Q * (C * R * kreinAdj K C) = 0 ∧
    (C * R * kreinAdj K C) * Q = 0 := by
  intro P_core K H R Hc Ω τ G P_inv C Q
  let O₀ : Matrix (Fin n_orb) (Fin n_orb) ℝ :=
    Matrix.diagonal fun o => if o.val = 0 then (1 : ℝ) else 0
  have hO₀_sq : O₀ * O₀ = O₀ := by
    dsimp [O₀]
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; funext o; by_cases h : o.val = 0 <;> simp [h]
  have hO₀_tr : O₀ᵀ = O₀ := by
    dsimp [O₀]; simp
  have hP_sq : P_core * P_core = P_core := by
    have hproj2 : (!![(1 : ℝ), 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) * !![1, 0; 0, 0] =
        !![1, 0; 0, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    dsimp [P_core]
    calc (liftOrbitalAlg O₀ * liftIsospinAlg !![(1 : ℝ), 0; 0, 0]) *
          (liftOrbitalAlg O₀ * liftIsospinAlg !![(1 : ℝ), 0; 0, 0])
        = liftOrbitalAlg O₀ *
            (liftIsospinAlg !![(1 : ℝ), 0; 0, 0] * liftOrbitalAlg O₀) *
            liftIsospinAlg !![(1 : ℝ), 0; 0, 0] := by noncomm_ring
      _ = liftOrbitalAlg O₀ *
            (liftOrbitalAlg O₀ * liftIsospinAlg !![(1 : ℝ), 0; 0, 0]) *
            liftIsospinAlg !![(1 : ℝ), 0; 0, 0] := by
            rw [← liftOrbitalAlg_comm_liftIsospinAlg]
      _ = (liftOrbitalAlg O₀ * liftOrbitalAlg O₀) *
            (liftIsospinAlg !![(1 : ℝ), 0; 0, 0] * liftIsospinAlg !![(1 : ℝ), 0; 0, 0]) := by
            noncomm_ring
      _ = liftOrbitalAlg O₀ * liftIsospinAlg !![(1 : ℝ), 0; 0, 0] := by
            rw [← map_mul, hO₀_sq, ← map_mul, hproj2]
  have hDraz : IsDrazinInverse P_core P_core 1 := IsDrazinInverse.of_idempotent hP_sq
  have hProj : IsDrazinInverse.projection P_core P_core = P_core := hP_sq
  have hCompProj : IsDrazinInverse.complementaryProjection P_core P_core = Q := by
    change 1 - IsDrazinInverse.projection P_core P_core = Q
    rw [hProj]
  have hK_sq : K * K = 1 := by
    dsimp [K]
    rw [← map_mul]
    have ht : (!![(1 : ℝ), 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ) * !![1, 0; 0, -1] = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [ht, map_one]
  have hPK : P_core * K = K * P_core := by
    have hpk2 : (!![(1 : ℝ), 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) * !![1, 0; 0, -1] =
        !![1, 0; 0, -1] * !![1, 0; 0, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    dsimp [P_core, K]
    calc (liftOrbitalAlg O₀ * liftIsospinAlg !![(1 : ℝ), 0; 0, 0]) *
          liftIsospinAlg !![(1 : ℝ), 0; 0, -1]
        = liftOrbitalAlg O₀ *
            (liftIsospinAlg !![(1 : ℝ), 0; 0, 0] * liftIsospinAlg !![(1 : ℝ), 0; 0, -1]) := by
            noncomm_ring
      _ = liftOrbitalAlg O₀ *
            (liftIsospinAlg !![(1 : ℝ), 0; 0, -1] * liftIsospinAlg !![(1 : ℝ), 0; 0, 0]) := by
            rw [← map_mul (liftIsospinAlg (K := ℝ) (n_orb := n_orb)), hpk2,
              map_mul (liftIsospinAlg (K := ℝ) (n_orb := n_orb))]
      _ = liftIsospinAlg !![(1 : ℝ), 0; 0, -1] *
            (liftOrbitalAlg O₀ * liftIsospinAlg !![(1 : ℝ), 0; 0, 0]) := by
            rw [← mul_assoc, liftOrbitalAlg_comm_liftIsospinAlg, mul_assoc]
  have hP_star : star P_core = P_core := by
    change P_coreᴴ = P_core
    ext i j
    rcases i with ⟨i1, is, it⟩
    rcases j with ⟨j1, js, jt⟩
    simp only [Matrix.conjTranspose_apply, star_trivial, P_core, Matrix.mul_apply,
      liftOrbitalAlg_apply, liftIsospinAlg_apply, Matrix.diagonal_apply]
    fin_cases is <;> fin_cases js <;> fin_cases it <;> fin_cases jt <;>
      simp [Fintype.sum_prod_type] <;>
      · by_cases hi : i1 = j1 <;> simp [hi, eq_comm]
  have hτP : P_core * τ = τ * P_core := by
    dsimp [τ]; rw [mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  have hR_core : R = P_core * R * P_core := by
    dsimp [R]
    calc P_core * liftSpinAlg !![(1 : ℝ), 0; 0, -1] * P_core
        = (P_core * P_core) * liftSpinAlg !![(1 : ℝ), 0; 0, -1] * (P_core * P_core) := by
            rw [hP_sq]
      _ = P_core * (P_core * liftSpinAlg !![(1 : ℝ), 0; 0, -1] * P_core) * P_core := by
            noncomm_ring
  have hP_comm_S : ∀ S : Matrix (Fin 2) (Fin 2) ℝ,
      P_core * liftSpinAlg S = liftSpinAlg S * P_core := by
    intro S
    dsimp [P_core]
    calc (liftOrbitalAlg O₀ * liftIsospinAlg !![(1 : ℝ), 0; 0, 0]) * liftSpinAlg S
        = liftOrbitalAlg O₀ * (liftIsospinAlg !![(1 : ℝ), 0; 0, 0] * liftSpinAlg S) := by
            noncomm_ring
      _ = liftOrbitalAlg O₀ * (liftSpinAlg S * liftIsospinAlg !![(1 : ℝ), 0; 0, 0]) := by
            rw [← liftSpinAlg_comm_liftIsospinAlg]
      _ = (liftOrbitalAlg O₀ * liftSpinAlg S) * liftIsospinAlg !![(1 : ℝ), 0; 0, 0] := by
            noncomm_ring
      _ = (liftSpinAlg S * liftOrbitalAlg O₀) * liftIsospinAlg !![(1 : ℝ), 0; 0, 0] := by
            rw [liftOrbitalAlg_comm_liftSpinAlg]
      _ = liftSpinAlg S * (liftOrbitalAlg O₀ * liftIsospinAlg !![(1 : ℝ), 0; 0, 0]) := by
            noncomm_ring
  have hΩ_eq : Ω = (2 : ℝ) • (P_core * liftSpinAlg !![(0 : ℝ), 1; -1, 0]) := by
    have hR' : R = P_core * liftSpinAlg !![(1 : ℝ), 0; 0, -1] := by
      dsimp [R]; rw [mul_assoc, ← hP_comm_S, ← mul_assoc, hP_sq]
    have hHc' : Hc = P_core * H := by
      dsimp [Hc, H]; rw [mul_assoc, ← hP_comm_S, ← mul_assoc, hP_sq]
    have hcomm : (!![(1 : ℝ), 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ) * !![0, 1; 1, 0] -
        !![(0 : ℝ), 1; 1, 0] * !![1, 0; 0, -1] =
        (2 : ℝ) • (!![(0 : ℝ), 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
    dsimp [Ω]
    rw [hR', hHc']
    calc (P_core * liftSpinAlg !![(1 : ℝ), 0; 0, -1]) * (P_core * H) -
          (P_core * H) * (P_core * liftSpinAlg !![(1 : ℝ), 0; 0, -1])
        = (P_core * P_core) * (liftSpinAlg !![(1 : ℝ), 0; 0, -1] * H -
            H * liftSpinAlg !![(1 : ℝ), 0; 0, -1]) := by
            calc (P_core * liftSpinAlg !![(1 : ℝ), 0; 0, -1]) * (P_core * H) -
                  (P_core * H) * (P_core * liftSpinAlg !![(1 : ℝ), 0; 0, -1])
                = P_core * (liftSpinAlg !![(1 : ℝ), 0; 0, -1] * P_core) * H -
                  P_core * (H * P_core) * liftSpinAlg !![(1 : ℝ), 0; 0, -1] := by noncomm_ring
              _ = P_core * (P_core * liftSpinAlg !![(1 : ℝ), 0; 0, -1]) * H -
                  P_core * (P_core * H) * liftSpinAlg !![(1 : ℝ), 0; 0, -1] := by
                    rw [← hP_comm_S, ← hP_comm_S]
              _ = _ := by noncomm_ring
      _ = P_core * ((2 : ℝ) • liftSpinAlg !![(0 : ℝ), 1; -1, 0]) := by
            dsimp [H]
            rw [hP_sq, ← map_mul (liftSpinAlg (K := ℝ) (n_orb := n_orb)),
              ← map_mul (liftSpinAlg (K := ℝ) (n_orb := n_orb)),
              ← map_sub (liftSpinAlg (K := ℝ) (n_orb := n_orb)), hcomm,
              map_smul (liftSpinAlg (K := ℝ) (n_orb := n_orb))]
      _ = (2 : ℝ) • (P_core * liftSpinAlg !![(0 : ℝ), 1; -1, 0]) := by
            rw [mul_smul_comm]
  have hG_eq : G = P_core * liftSpinAlg !![(0 : ℝ), 1; -1, 0] := by
    dsimp [G, τ]
    rw [hΩ_eq, smul_mul_assoc, one_mul, smul_smul]
    norm_num
  have hG_sq : G * G = -P_core := by
    have hsq2 : (!![(0 : ℝ), 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℝ) * !![0, 1; -1, 0] = -1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [hG_eq]
    calc (P_core * liftSpinAlg !![(0 : ℝ), 1; -1, 0]) *
          (P_core * liftSpinAlg !![(0 : ℝ), 1; -1, 0])
        = (P_core * P_core) *
            (liftSpinAlg !![(0 : ℝ), 1; -1, 0] * liftSpinAlg !![(0 : ℝ), 1; -1, 0]) := by
            calc (P_core * liftSpinAlg !![(0 : ℝ), 1; -1, 0]) *
                  (P_core * liftSpinAlg !![(0 : ℝ), 1; -1, 0])
                = P_core * (liftSpinAlg !![(0 : ℝ), 1; -1, 0] * P_core) *
                    liftSpinAlg !![(0 : ℝ), 1; -1, 0] := by noncomm_ring
              _ = P_core * (P_core * liftSpinAlg !![(0 : ℝ), 1; -1, 0]) *
                    liftSpinAlg !![(0 : ℝ), 1; -1, 0] := by rw [← hP_comm_S]
              _ = _ := by noncomm_ring
      _ = -P_core := by
            rw [hP_sq, ← map_mul (liftSpinAlg (K := ℝ) (n_orb := n_orb)), hsq2,
              map_neg, map_one, mul_neg, mul_one]
  have hPG : P_core * G = G := by
    rw [hG_eq, ← mul_assoc, hP_sq]
  have hGP : G * P_core = G := by
    rw [hG_eq, mul_assoc, ← hP_comm_S, ← mul_assoc, hP_sq]
  have hL_inv : P_inv * (1 + G) = 1 := by
    dsimp [P_inv]
    calc (1 - (1 / 2 : ℝ) • P_core - (1 / 2 : ℝ) • G) * (1 + G)
        = 1 + G - (1 / 2 : ℝ) • P_core - (1 / 2 : ℝ) • (P_core * G) -
            (1 / 2 : ℝ) • G - (1 / 2 : ℝ) • (G * G) := by
          simp only [sub_mul, mul_add, one_mul, mul_one, smul_mul_assoc]
          module
      _ = 1 := by
          rw [hPG, hG_sq, smul_neg, sub_neg_eq_add]
          module
  have hR_inv : (1 + G) * P_inv = 1 := by
    dsimp [P_inv]
    calc (1 + G) * (1 - (1 / 2 : ℝ) • P_core - (1 / 2 : ℝ) • G)
        = 1 - (1 / 2 : ℝ) • P_core - (1 / 2 : ℝ) • G + G -
            (1 / 2 : ℝ) • (G * P_core) - (1 / 2 : ℝ) • (G * G) := by
          simp only [add_mul, mul_sub, one_mul, mul_one, mul_smul_comm]
          module
      _ = 1 := by
          rw [hGP, hG_sq, smul_neg, sub_neg_eq_add]
          module
  have hΩ_ne : Ω ≠ 0 := by
    intro hzero
    rw [hΩ_eq] at hzero
    let idx0 : Nucleon1Idx n_orb := (⟨0, hn⟩, 0, 0)
    let idx1 : Nucleon1Idx n_orb := (⟨0, hn⟩, 1, 0)
    have h01 := congrArg (fun M : Matrix (Nucleon1Idx n_orb) (Nucleon1Idx n_orb) ℝ =>
      M idx0 idx1) hzero
    have hval : ((2 : ℝ) • (P_core * liftSpinAlg (K := ℝ) (n_orb := n_orb) !![0, 1; -1, 0]))
        idx0 idx1 = 2 := by
      simp only [Matrix.smul_apply, smul_eq_mul, P_core, Matrix.mul_apply,
        liftOrbitalAlg_apply, liftIsospinAlg_apply, liftSpinAlg_apply, Matrix.diagonal_apply,
        idx0, idx1, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single (⟨0, hn⟩ : Fin n_orb)]
      · simp
      · intro x _ hx
        simp [hx]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    rw [hval] at h01
    norm_num at h01
  have hkd := krein_drazin_zero_leakage K P_core P_core H R P_inv τ hDraz
    hK_sq (by rw [hProj]; exact hPK) (by rw [hProj]; exact hP_star)
    (by rw [hProj]; exact hτP) (by rw [hProj]; exact hR_core)
    (by rw [hProj]; exact hL_inv) (by rw [hProj]; exact hR_inv)
  dsimp only at hkd
  rw [hProj, hCompProj] at hkd
  exact ⟨hΩ_ne, hkd.2.2.2.2.2.2.1, hkd.2.2.2.2.2.2.2⟩

-- 8.2 ParaKahlerSuperGrassmannianNoether: CyclicTraceAlgebra Noether charges,
--     Cartan decomposition, balanced particle⊕hole ParaKahlerBase, and Super-Parity

/-- `CyclicTraceAlgebra.noether_charge_comm_zero` & `casimir_noether_conserved` instantiated on
`matrixCyclicTraceAlgebra (Nucleon1Idx n_orb)` for conserved nucleon charges
(filled-shell reference `refProjector S_ref`, proton/neutron sheets, and Casimir observables). -/
theorem nucleon_cyclic_trace_noether {n_orb : ℕ}
    (S_ref : Finset (Nucleon1Idx n_orb))
    (H R : Matrix (Nucleon1Idx n_orb) (Nucleon1Idx n_orb) ℝ)
    (S : Set (Matrix (Nucleon1Idx n_orb) (Nucleon1Idx n_orb) ℝ))
    (C : Matrix (Nucleon1Idx n_orb) (Nucleon1Idx n_orb) ℝ)
    (hH_ref : H * refProjector S_ref = refProjector S_ref * H)
    (hC : CyclicTraceAlgebra.IsCasimir S C) (hH_S : H ∈ S) :
    let T := matrixCyclicTraceAlgebra (Nucleon1Idx n_orb)
    T.noetherCharge (refProjector S_ref) (algComm H R) = 0 ∧
    T.noetherCharge C (algComm H R) = 0 :=
  ⟨(matrixCyclicTraceAlgebra (Nucleon1Idx n_orb)).noether_charge_comm_zero
      H (refProjector S_ref) R hH_ref,
   (matrixCyclicTraceAlgebra (Nucleon1Idx n_orb)).casimir_noether_conserved R hC hH_S⟩

/-- Cartan decomposition on `Matrix (Nucleon1Idx n_orb) (Nucleon1Idx n_orb) ℝ` induced by
`phRefInvolution (refProjector S_ref)`. -/
theorem nucleon_cartan_decomposition {n_orb : ℕ}
    (S_ref : Finset (Nucleon1Idx n_orb))
    (X : Matrix (Nucleon1Idx n_orb) (Nucleon1Idx n_orb) ℝ) :
    let θ := involutionCartanAut (phRefInvolution (refProjector (K := ℝ) S_ref))
      (phRefInvolution_sq (refProjector_sq S_ref))
    θ (cartanK θ X) = cartanK θ X ∧
    θ (cartanP θ X) = -cartanP θ X ∧
    cartanK θ X + cartanP θ X = X :=
  cartan_decomposition _ (involutionCartanAut_involutive _ (phRefInvolution_sq (refProjector_sq S_ref))) X

/-- Balanced particle ⊕ hole split carrier `Fin 2 × Fin n_orb → ℝ` with neutral split
metric `g u v = ∑ o, (u (0, o) * v (1, o) + u (1, o) * v (0, o))` and
`K = phRefInvolution P_half`, instantiating `ParaKahlerBase` and its canonical
`ParaKahlerDatum` without falsely claiming `ParaKahlerBase` on unbalanced spaces. -/
def balancedPHSplitParaKahler (n_orb : ℕ) :
    ParaKahlerBase (Fin 2 × Fin n_orb → ℝ) where
  g u v := ∑ o : Fin n_orb, dotSplit2 (fun s => u (s, o)) (fun s => v (s, o))
  g_symm u v := by
    refine Finset.sum_congr rfl fun o _ => ?_
    unfold dotSplit2; ring
  g_add_left u₁ u₂ v := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun o _ => ?_
    unfold dotSplit2; simp only [Pi.add_apply]; ring
  g_smul_left c u v := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun o _ => ?_
    unfold dotSplit2; simp only [Pi.smul_apply, smul_eq_mul]; ring
  g_nondeg x hx := by
    ext ⟨s, o⟩
    fin_cases s
    · have h := hx (Pi.single ((1 : Fin 2), o) (1 : ℝ))
      have hterm : ∀ o' : Fin n_orb,
          dotSplit2 (fun a => x (a, o'))
              (fun a => (Pi.single ((1 : Fin 2), o) (1 : ℝ) : Fin 2 × Fin n_orb → ℝ) (a, o')) =
            if o' = o then x (0, o) else 0 := by
        intro o'
        unfold dotSplit2
        by_cases ho : o' = o
        · subst ho; simp
        · simp [ho]
      simp_rw [hterm] at h
      simpa using h
    · have h := hx (Pi.single ((0 : Fin 2), o) (1 : ℝ))
      have hterm : ∀ o' : Fin n_orb,
          dotSplit2 (fun a => x (a, o'))
              (fun a => (Pi.single ((0 : Fin 2), o) (1 : ℝ) : Fin 2 × Fin n_orb → ℝ) (a, o')) =
            if o' = o then x (1, o) else 0 := by
        intro o'
        unfold dotSplit2
        by_cases ho : o' = o
        · subst ho; simp
        · simp [ho]
      simp_rw [hterm] at h
      simpa using h
  K := Matrix.toLin' (phRefInvolution (Matrix.diagonal fun p : Fin 2 × Fin n_orb =>
    if p.1 = 0 then (1 : ℝ) else 0))
  K_sq u := by
    rw [← LinearMap.comp_apply, ← Matrix.toLin'_mul, phRefInvolution_sq, Matrix.toLin'_one,
      LinearMap.id_apply]
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; funext p; by_cases h : p.1 = 0 <;> simp [h]
  K_antiisom u v := by
    have hK_eval : ∀ w : Fin 2 × Fin n_orb → ℝ, ∀ s : Fin 2, ∀ o : Fin n_orb,
        Matrix.toLin' (phRefInvolution (Matrix.diagonal fun p : Fin 2 × Fin n_orb =>
          if p.1 = 0 then (1 : ℝ) else 0)) w (s, o) =
          if s = 0 then w (0, o) else -w (1, o) := by
      intro w s o
      rw [Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single (s, o)]
      · unfold phRefInvolution
        rw [two_mul]
        fin_cases s <;> simp
      · intro p _ hp
        have hzero : phRefInvolution (Matrix.diagonal fun p : Fin 2 × Fin n_orb =>
            if p.1 = 0 then (1 : ℝ) else 0) (s, o) p = 0 := by
          unfold phRefInvolution
          rw [two_mul]
          simp [hp.symm]
        rw [hzero, zero_mul]
      · intro hmem
        exact (hmem (Finset.mem_univ _)).elim
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun o _ => ?_
    unfold dotSplit2
    change (Matrix.toLin' (phRefInvolution (Matrix.diagonal fun p : Fin 2 × Fin n_orb =>
          if p.1 = 0 then (1 : ℝ) else 0)) u (0, o)) *
        (Matrix.toLin' (phRefInvolution (Matrix.diagonal fun p : Fin 2 × Fin n_orb =>
          if p.1 = 0 then (1 : ℝ) else 0)) v (1, o)) +
      (Matrix.toLin' (phRefInvolution (Matrix.diagonal fun p : Fin 2 × Fin n_orb =>
          if p.1 = 0 then (1 : ℝ) else 0)) u (1, o)) *
        (Matrix.toLin' (phRefInvolution (Matrix.diagonal fun p : Fin 2 × Fin n_orb =>
          if p.1 = 0 then (1 : ℝ) else 0)) v (0, o)) =
      -(u (0, o) * v (1, o) + u (1, o) * v (0, o))
    rw [hK_eval u 0 o, hK_eval v 1 o, hK_eval u 1 o, hK_eval v 0 o]
    norm_num
    ring

theorem balancedPHSplitParaKahler_toCanonical (n_orb : ℕ)
    (u v : Fin 2 × Fin n_orb → ℝ) :
    (balancedPHSplitParaKahler n_orb).toCanonicalDatum.paraBerryTwoForm u v =
      (balancedPHSplitParaKahler n_orb).omega u v :=
  (balancedPHSplitParaKahler n_orb).toCanonicalDatum_paraBerryTwoForm u v

/-- Super-grassmannian parity (`IsSuperEven`/`IsSuperOdd` with grading `Γ = phRefInvolution P_half`)
is explicitly distinct from spatial orbital parity (`liftOrbitalAlg O_parity`) and spin-`1/2`
time reversal (`liftTimeRev`): `O_parity` is `IsSuperEven` and squares to `+1`, whereas
`liftTimeRev` is antilinear and squares to `-1`, and horizontal particle–hole flip `chargeConjBlock`
is `IsSuperOdd`. -/
theorem superParity_distinct_from_spatialParity_and_timeRev {n_orb : ℕ} (hn : 0 < n_orb)
    (O_parity : Matrix (Fin n_orb) (Fin n_orb) ℝ)
    (hO : O_parity * O_parity = 1) :
    let Γ_super : Matrix (Fin 2 × Nucleon1Idx n_orb) (Fin 2 × Nucleon1Idx n_orb) ℝ :=
      phRefInvolution (Matrix.diagonal fun p => if p.1 = 0 then 1 else 0)
    let O_spatial : Matrix (Fin 2 × Nucleon1Idx n_orb) (Fin 2 × Nucleon1Idx n_orb) ℝ :=
      fun p q => if p.1 = q.1 then liftOrbitalAlg O_parity p.2 q.2 else 0
    IsSuperEven Γ_super O_spatial ∧
    IsSuperOdd Γ_super (chargeConjBlock (ι := Nucleon1Idx n_orb)) ∧
    O_spatial * O_spatial = 1 ∧
    (∀ ψ : Nucleon1Space ℂ n_orb, liftTimeRev n_orb (liftTimeRev n_orb ψ) = -ψ) ∧
    liftTimeRev n_orb ≠ toEnd1 (liftOrbitalAlg (O_parity.map Complex.ofReal)) := by
  intro Γ_super O_spatial
  have hΓ_eval : ∀ p q : Fin 2 × Nucleon1Idx n_orb,
      Γ_super p q = if p = q then (if p.1 = 0 then 1 else -1) else 0 := by
    intro p q
    dsimp [Γ_super]
    unfold phRefInvolution
    rw [two_mul]
    by_cases hpq : p = q
    · subst hpq
      by_cases h0 : p.1 = 0 <;> simp [h0]
    · simp [hpq]
  have hEven : IsSuperEven Γ_super O_spatial := by
    unfold IsSuperEven
    ext p q
    rcases p with ⟨p1, p2⟩
    rcases q with ⟨q1, q2⟩
    rw [Matrix.mul_apply, Finset.sum_eq_single (q1, q2)]
    · rw [Matrix.mul_apply, Finset.sum_eq_single (p1, p2)]
      · fin_cases p1 <;> fin_cases q1 <;> simp [hΓ_eval, O_spatial]
        by_cases h : p2.2 = q2.2 <;> simp [h]
      · intro r _ hr
        simp [hΓ_eval, hr.symm]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    · intro r _ hr
      simp [hΓ_eval, hr]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have hOdd : IsSuperOdd Γ_super (chargeConjBlock (ι := Nucleon1Idx n_orb)) := by
    unfold IsSuperOdd
    ext p q
    rcases p with ⟨p1, p2⟩
    rcases q with ⟨q1, q2⟩
    rw [Matrix.mul_apply, Finset.sum_eq_single (q1, q2)]
    · rw [Matrix.mul_apply, Finset.sum_eq_single (p1, p2)]
      · fin_cases p1 <;> fin_cases q1 <;> simp [hΓ_eval, chargeConjBlock]
        by_cases h : p2 = q2 <;> simp [h]
      · intro r _ hr
        simp [hΓ_eval, hr.symm]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    · intro r _ hr
      simp [hΓ_eval, hr]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have hOsq : O_spatial * O_spatial = 1 := by
    ext p q
    rcases p with ⟨p1, p2⟩
    rcases q with ⟨q1, q2⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [O_spatial, Matrix.one_apply]
    rw [Finset.sum_eq_single p1]
    · by_cases h1 : p1 = q1
      · subst h1
        simp only [↓reduceIte]
        have hmul : (∑ x : Nucleon1Idx n_orb, liftOrbitalAlg O_parity p2 x *
            liftOrbitalAlg O_parity x q2) =
            (liftOrbitalAlg O_parity * liftOrbitalAlg O_parity) p2 q2 := rfl
        rw [hmul, ← map_mul, hO, map_one, Matrix.one_apply]
        by_cases h2 : p2 = q2 <;> simp [h2]
      · simp [h1]
    · intro c _ hc; simp [hc.symm]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have hT_ne_O : liftTimeRev n_orb ≠ toEnd1 (liftOrbitalAlg (O_parity.map Complex.ofReal)) := by
    intro h
    let idx0 : Nucleon1Idx n_orb := (⟨0, hn⟩, 0, 0)
    let ψ : Nucleon1Space ℂ n_orb := Pi.single idx0 1
    have h1 : liftTimeRev n_orb (liftTimeRev n_orb ψ) =
        toEnd1 (liftOrbitalAlg (O_parity.map Complex.ofReal))
          (toEnd1 (liftOrbitalAlg (O_parity.map Complex.ofReal)) ψ) := by
      rw [h]
    rw [liftTimeRev_sq_eq_neg] at h1
    have hOC : O_parity.map Complex.ofReal * O_parity.map Complex.ofReal = 1 := by
      ext i j
      rw [Matrix.mul_apply, Matrix.one_apply]
      simp only [Matrix.map_apply]
      have hmul : (∑ k : Fin n_orb,
          Complex.ofReal (O_parity i k) * Complex.ofReal (O_parity k j)) =
          Complex.ofReal ((O_parity * O_parity) i j) := by
        simp [Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]
      rw [hmul, hO, Matrix.one_apply]
      by_cases hij : i = j <;> simp [hij]
    have hsq : toEnd1 (liftOrbitalAlg (O_parity.map Complex.ofReal))
        (toEnd1 (liftOrbitalAlg (O_parity.map Complex.ofReal)) ψ) = ψ := by
      change (toEnd1 (liftOrbitalAlg (O_parity.map Complex.ofReal)) *
        toEnd1 (liftOrbitalAlg (O_parity.map Complex.ofReal))) ψ = ψ
      rw [← map_mul, ← map_mul, hOC, map_one, map_one, one_apply_eq_self]
    rw [hsq] at h1
    have h0 := congrFun h1 idx0
    simp only [Pi.neg_apply, ψ, Pi.single_eq_same] at h0
    norm_num at h0
  exact ⟨hEven, hOdd, hOsq, fun ψ => liftTimeRev_sq_eq_neg n_orb ψ, hT_ne_O⟩

end TargetBridges

#print axioms liftSpin_comm_liftIsospin
#print axioms isospin_broken_of_mass_ne
#print axioms chargeConjBlock_sq
#print axioms s_wave_antisym_dichotomy
#print axioms isovector_e1_forbidden_between_t0_states
#print axioms liftOrbital_mem_spinIsospin_fockCommutant
#print axioms phRefInvolution_commutant_vs_horizontal
#print axioms pairCreation_channels_orbital_symmetric
#print axioms pair_channels_qba_pauli_defect
#print axioms sWave_pair_channels_unified_synthesis
#print axioms isospinProj2_sym_antisym_peirce
#print axioms fockSpinCasimir_comm_gens
#print axioms fockIsospinCasimir_comm_gens
#print axioms fockSpin_comm_fockIsospin_casimir
#print axioms fockBeta_number_commutators
#print axioms betaAllowed_nucleon1_pauli_gate
#print axioms fock_betaMinus_Q_threshold_synthesis
#print axioms attachConstellations_twoStrand_singlet_and_triplet
#print axioms fockSpinCasimir_single_mode
#print axioms fockSpin1HalfSectorEmbed_mem_and_casimir
#print axioms fockSpin1HalfSectorEmbed_injective
#print axioms fockSpin1HalfSectorEmbed_ne_zero
#print axioms attachConstellations_fock_twoNucleon_S0_and_S1
#print axioms fockTwoNucleonSingletEmbed_injective
#print axioms fockTwoNucleonSingletEmbed_ne_zero
#print axioms fockTwoNucleonTripletEmbed_injective
#print axioms fockTwoNucleonTripletEmbed_ne_zero
#print axioms attachConstellations_fock_twoNucleon_S0_and_S1_nontrivial
#print axioms erlangen_effectiveSpin_fock_match
#print axioms souriau_fock_grand_potential
#print axioms nucleonCoreValenceFrame_five_grade_properties
#print axioms nucleon_krein_drazin_zero_leakage
#print axioms nucleon_cyclic_trace_noether
#print axioms nucleon_cartan_decomposition
#print axioms balancedPHSplitParaKahler_toCanonical
#print axioms superParity_distinct_from_spatialParity_and_timeRev

end

end InfoGeometry.Synthesis.ManyNucleonFockSymmetryBridge
