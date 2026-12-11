/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.LeechTurynCRTAndFiveGradedClosure
import InfoGeometry.Algebra.NoncommutativeCRTIdempotentLifting
import InfoGeometry.OperatorAlgebra.PeirceSpine.ThreeHorizonIntegerFiveGradingBridge
import InfoGeometry.OperatorAlgebra.PeirceSpine.ThreeHorizonHodgeDecompositionPoset
import InfoGeometry.OperatorAlgebra.PeirceSpine.Basic
import InfoGeometry.OperatorAlgebra.PeirceDefectBridge
import InfoGeometry.Canonical.SplitOctonionCliffordTrialityBridge
import InfoGeometry.Algebra.BrauerWallPeriodicity
import InfoGeometry.Canonical.OzakiCRTDFTHeisenbergGaussBridge
import InfoGeometry.Categorical.FourDimColimitContinuumSynthesis
import InfoGeometry.Canonical.SouriauBostConnesTransition
import InfoGeometry.Arithmetic.TaoChowlaFiniteStage
import InfoGeometry.Physics.RelativisticDiracFMDLorentzBridge
import InfoGeometry.OperatorAlgebra.KreinSchurAndHalmosDilation
import InfoGeometry.OperatorAlgebra.OsterwalderSchraderContinuumReconstruction
import InfoGeometry.Modular.SchrodingerGKSLFlowBridge
import InfoGeometry.Modular.SchrodingerGKSL
import InfoGeometry.OperatorAlgebra.CStarModuleKSGNS
import InfoGeometry.Canonical.ComplexMatrixTomitaCommutantDuality
import InfoGeometry.Canonical.CrossPillarOperatorBridges
import Mathlib.NumberTheory.Primorial

/-!
# Cross-Pillar Operator Bridges (Part 2: Bridges F, G, H, J)

Extends `CrossPillarOperatorBridges` with four cross-pillar bridges without
duplicating carriers or conflating mathematical domains:

1. **Bridge F (Leech/Turyn 5-Grading, Noncommutative CRT, Split-Octonion Triality, & `Cl(4,4)` Periodicity):**
   - `leechTuryn_fiveGrade_peirce_corner_weights`: connects the rank-8 Turyn orthogonal
     projectors `P0_24, P1_24, P2_24` in `M₂₄(ℝ)` to `peirce_corner_weyl_weights` on all
     nine Peirce blocks, `embed6to24_intertwines_fiveGrade`, `embed6to24_noncommutative`, and
     `PeirceDefectBridge.oddGrade_square_eq_genV`.
   - `noncommutativeCRT_peirce_idempotent_lift`: connects two-sided and finite
     noncommutative CRT idempotent lifts to square-zero off-diagonal Peirce corners and
     `even_idempotencyDefect_sub`.
   - `splitOctonion_triality_cl44_period8_bridge`: pairs internal Zorn-axis triality and the
     imaginary Dirac gamma action with `Cl(0,8) ≅ Cl(4,4) ≅ M₈|₈(ℝ)` at Brauer–Wall class `0`
     in `ZMod 8`. Realizing `SplitE8Lie` (`248`-dim) inside Turyn `M₂₄(ℝ)` containing
     `dilatonOp24` remains an explicit `BUCKET 3` boundary (#15).
2. **Bridge G (Ozaki CRT–DFT–Heisenberg–Gauss ↔ Primorial Projective/Colimit ↔ Souriau–Bost–Connes):**
   - Constructs a primorial/cutoff finite-state projective system
     `primorialStageState H := (Fin H → Bool × Bool) × Fin (primorial H)` via
     `FourDimColimitContinuumSynthesis.ConcreteProjectiveLimit` and
     `BidirectionalRetractionSectionTower`, linking its observable pullback `DirectLimit` duality
     (`addCommGroupDirectLimitHomEquivProjectiveLimit`) to `master_fourDim_colimit_continuum_unification`,
     Ozaki CRT Garner recovery, Heisenberg–Weyl DFT intertwining, Gauss-sum reciprocity,
     `TaoChowlaFiniteStage`/`TaoChowlaFiniteCorrelation` finite bounds, and
     `SouriauBostConnesTransition` Euler-product and reciprocal-zeta identities while preserving
     the analytic `o(log ω(x))` Chowla limit as `BUCKET 3` boundary (#14).
3. **Bridge H (Relativistic Dirac-FMD Lorentz ↔ Krein–Halmos Dilation ↔ Osterwalder–Schrader):**
   - `fmdRestGaussian_realOSForm`: constructs a non-degenerate real `OSForm` witness over `ℝ`
     weighted by `integral_restHypersurfaceGaussian_sq`.
   - `relativisticDiracFMD_os_halmos_lorentz_bridge`: couples Lorentz covariance of FMD Slater
     blades and massive Dirac positive-range solutions with OS dyadic contraction and Halmos
     `2 × 2` unitary dilation / Krein `kreinSignJ`. Interacting many-body FMD dynamics remains
     `BUCKET 3` boundary (#16).
4. **Bridge J (Arbitrary-Jump GKSL Semigroup ↔ Kraus CPTP / KSGNS ↔ Matrix Tomita–KMS Duality):**
   - Constructs finite-dimensional Kraus CP maps `krausChannelCP`, proves unitality, trace
     preservation, KSGNS cyclic recovery, arbitrary-jump GKSL ODE/trace evolution, and finite-dim
     KMS detailed-balance stationarity for `ρ = exp(-β H)`.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Canonical.CrossPillarOperatorBridgesPart2

/-! ## Bridge F: Leech/Turyn 5-Grading, Noncommutative CRT, Triality & `Cl(4,4)` -/

section BridgeF_LeechTurynCRTTriality

open InfoGeometry.Canonical.LeechTurynCRTAndFiveGradedClosure
open InfoGeometry.Algebra.NoncommutativeCRT
open InfoGeometry.Core.IdempotentGraphGrassmannian
open InfoGeometry.Core.PeirceDecomposition
open InfoGeometry.OperatorAlgebra.PeirceSpine
open InfoGeometry.OperatorAlgebra.PeirceSpine.ParabolicMaurerCartanAndBruhatTransportPoset
open InfoGeometry.OperatorAlgebra.PeirceSpine.ThreeHorizonHodgeDecompositionPoset
open InfoGeometry.OperatorAlgebra.PeirceSpine.ThreeHorizonIntegerFiveGradingBridge
open InfoGeometry.OperatorAlgebra.PeirceDefectBridge
open InfoGeometry.Canonical.RelativisticFMD5Graded
open InfoGeometry.OperatorAlgebra.WeylWeightBalance
open InfoGeometry.Canonical.SplitOctonionCliffordTrialityBridge
open CanonicalZornIntegralTrialityEquivariance
open CanonicalZornRealSpin44
open CanonicalZornIntegralSpinTrialityClosure
open InfoGeometry.Lie.SplitOctonionImaginaryAction
open InfoGeometry.Algebra.BrauerWallPeriodicity

/-- **Bridge F1 (`leechTuryn_fiveGrade_peirce_corner_weights`):**
The Turyn `3 × 8` orthogonal rank-8 projectors `P0_24, P1_24, P2_24` in `M₂₄(ℝ)` satisfy
`P1_24 = 1 - P0_24 - P2_24 = P0_waist P0_24 P2_24`, compute exact `0, ±1, ±2` Weyl weights
under `comm (P0_24 - P2_24)` on all nine Peirce blocks of any `Z : M₂₄(ℝ)`, intertwine
`HasFiveGrade g X` via `embed6to24`, witness genuine noncommutativity inside `embed6to24`'s
image, and satisfy `oddGrade_square_eq_genV` on `(P0_24, embed6to24 X)`. -/
theorem leechTuryn_fiveGrade_peirce_corner_weights
    (Z : Matrix (Fin 24) (Fin 24) ℝ)
    (g : FiveGrade) (X : Matrix (Fin 6) (Fin 6) ℝ) (hX : HasFiveGrade g X) :
    let Hw := P0_24 - P2_24
    P1_24 = 1 - P0_24 - P2_24 ∧
    comm Hw (block11 P0_24 Z) = 0 ∧
    comm Hw (block00 P0_24 P2_24 Z) = 0 ∧
    comm Hw (block22 P2_24 Z) = 0 ∧
    comm Hw (zeroGradeSector P0_24 P2_24 Z) = 0 ∧
    comm Hw (block10 P0_24 P2_24 Z) = block10 P0_24 P2_24 Z ∧
    comm Hw (block02 P0_24 P2_24 Z) = block02 P0_24 P2_24 Z ∧
    comm Hw (block12 P0_24 P2_24 Z) = 2 • block12 P0_24 P2_24 Z ∧
    comm Hw (block01 P0_24 P2_24 Z) = -block01 P0_24 P2_24 Z ∧
    comm Hw (block20 P0_24 P2_24 Z) = -block20 P0_24 P2_24 Z ∧
    comm Hw (block21 P0_24 P2_24 Z) = -(2 • block21 P0_24 P2_24 Z) ∧
    IsWeylGrade P0_24 P2_24 g.weight (embed6to24 X) ∧
    (∃ A B : Matrix (Fin 24) (Fin 24) ℝ, A * B ≠ B * A) ∧
    oddGrade P0_24 (embed6to24 X) * oddGrade P0_24 (embed6to24 X) =
      genV P0_24 (embed6to24 X) (embed6to24 X) := by
  rcases projectors_orthogonal_sum_trace with
    ⟨h00, _, h22, _, h02, _, _, h20, _, hsum, _, _, _⟩
  have hP1 : P1_24 = 1 - P0_24 - P2_24 := by
    calc
      P1_24 = (P0_24 + P1_24 + P2_24) - P0_24 - P2_24 := by abel
      _ = 1 - P0_24 - P2_24 := by rw [hsum]
  obtain ⟨hw11, hw00, hw22, hwZero, hw10, hw02, hw12, hw01, hw20, hw21⟩ :=
    peirce_corner_weyl_weights P0_24 P2_24 Z h00 h22 h02 h20
  exact ⟨hP1, hw11, hw00, hw22, hwZero, hw10, hw02, hw12, hw01, hw20, hw21,
    embed6to24_intertwines_fiveGrade g X hX,
    embed6to24_noncommutative,
    oddGrade_square_eq_genV P0_24 (embed6to24 X) h00⟩

/-- **Bridge F2 (`noncommutativeCRT_peirce_idempotent_lift`):**
Both two-sided Bézout–Newton–Peirce lifting and general finite pairwise-coprime ideal
idempotent lifting produce genuine ambient idempotents with square-zero off-diagonal Peirce
corners and exact `PeirceDefectBridge.even_idempotencyDefect_sub` defect laws. -/
theorem noncommutativeCRT_peirce_idempotent_lift
    {R : Type*} [Ring R]
    (I J : Ideal R) [I.IsTwoSided] [J.IsTwoSided]
    {u v a b : R} (hu : u ∈ I) (hv : v ∈ J) (huv : u + v = 1)
    (ha : idempotencyDefect a ∈ I) (hb : idempotencyDefect b ∈ J)
    {m n : ℕ} (hK : (I ⊓ J) ^ m = ⊥) (hmn : m ≤ 2 ^ n) (x : R)
    {ι : Type*} [Finite ι] (F : ι → Ideal R) [∀ i, (F i).IsTwoSided]
    (hF : Pairwise fun i j => F i ⊔ F j = ⊤)
    (aF : ι → R) (haF : ∀ i, idempotencyDefect (aF i) ∈ F i)
    {mF : ℕ} (hKF : (⨅ i, F i) ^ mF = ⊥) :
    let e := newtonPeirceStep^[n] (rightGlue u v a b)
    IsIdempotentElem e ∧
      e - a ∈ I ∧
      e - b ∈ J ∧
      component10 e x * component10 e x = 0 ∧
      component01 e x * component01 e x = 0 ∧
      evenGrade e (idempotencyDefect x) - idempotencyDefect (evenGrade e x) = genV e x x ∧
      (∃ eF : R, IsIdempotentElem eF ∧ (∀ i, eF - aF i ∈ F i) ∧
        evenGrade eF (idempotencyDefect x) - idempotencyDefect (evenGrade eF x) = genV eF x x ∧
        component10 eF x * component10 eF x = 0 ∧
        component01 eF x * component01 eF x = 0) := by
  dsimp
  obtain ⟨he, hI, hJ⟩ := rightGlue_iterates_idempotent_lift I J hu hv huv ha hb hK hmn
  obtain ⟨h10, h01⟩ := rightGlue_lift_peirce_offDiagonal_sq_zero I J hu hv huv ha hb hK hmn x
  obtain ⟨eF, heF, hresF⟩ := finite_idempotent_lift F hF aF haF hKF
  refine ⟨he, hI, hJ, h10, h01, even_idempotencyDefect_sub _ x he.eq,
    ⟨eF, heF, hresF, even_idempotencyDefect_sub eF x heF.eq,
      component10_sq_eq_zero eF x heF.eq, component01_sq_eq_zero eF x heF.eq⟩⟩

/-- **Bridge F3 (`splitOctonion_triality_cl44_period8_bridge`):**
Packages (a) the internal order-3 Zorn-axis triality on `CanonicalZorn`, `CliffordAlgebra
leftCliffordQuadratic`, and `TrialityCarrier` (alongside the imaginary restriction of
`diracGammaLinear` to `16`-dimensional `DiracSpinor16`), with (b) the real Brauer–Wall
period-8 equivalence `cl08EquivCl44 : Cl(0,8) ≃_gr Cl(4,4)` and `cl44GradedEquivMat88 :
Cl(4,4) ≃_gr M₈|₈(ℝ)`, witnessing that both `ClPQ 4 4` and `ClPQ 0 8` lie in class
`0 : ZMod 8` under `cliffordBWEquivZMod8`.

**Explicit `BUCKET 3` boundary (#15):** Realizing the 248-dimensional split real Lie
algebra `SplitE8Lie` inside Turyn `M₂₄(ℝ)` containing `dilatonOp24` remains an explicit
open frontier in `MasterBucket3Boundaries`. -/
theorem splitOctonion_triality_cl44_period8_bridge
    (X : InfoGeometry.Canonical.ZornMatrix ℝ)
    (a : CliffordAlgebra leftCliffordQuadratic)
    (Y : Imaginary) (S C : InfoGeometry.Canonical.ZornMatrix ℝ)
    (state : InfoGeometry.Algebra.SplitOctonionTriality.TrialityCarrier) :
    canonicalAxisCycle (canonicalAxisCycle (canonicalAxisCycle X)) = X ∧
      leftCliffordAxisCycle (leftCliffordAxisCycle (leftCliffordAxisCycle a)) = a ∧
      InfoGeometry.Canonical.ZornClifford.diracGammaLinear (R := ℝ) Y.1 (S, C) =
        (splitOctonionLeftCliffordRepresentation
            (CliffordAlgebra.ι leftCliffordQuadratic Y) C,
          -(splitOctonionLeftCliffordRepresentation
            (CliffordAlgebra.ι leftCliffordQuadratic Y) S)) ∧
      trialityCarrierAxisCycle (trialityCarrierAxisCycle (trialityCarrierAxisCycle state)) = state ∧
      Nonempty (GradedAlgEquiv (clPQGraded 0 8) (clPQGraded 4 4)) ∧
      Nonempty (GradedAlgEquiv (clPQGraded 4 4) (superMatAlg 8 8)) ∧
      Nonempty (GradedAlgEquiv (clPQGraded 0 8) (superMatAlg 8 8)) ∧
      cliffordBWEquivZMod8 (⟦(4, 4)⟧ : CliffordBWReal) = (0 : ZMod 8) ∧
      cliffordBWEquivZMod8 (⟦(0, 8)⟧ : CliffordBWReal) = (0 : ZMod 8) := by
  refine ⟨canonicalAxisCycle_order_three X,
    leftCliffordAxisCycle_apply_order_three a,
    diracGammaLinear_imaginary_eq_leftMul Y S C,
    trialityCarrierAxisCycle_order_three state,
    ⟨cl08EquivCl44⟩,
    ⟨cl44GradedEquivMat88⟩,
    ⟨cl08GradedEquivMat88⟩,
    ?_, ?_⟩
  · change ((4 : ℕ) : ZMod 8) - ((4 : ℕ) : ZMod 8) = 0
    simp
  · change ((0 : ℕ) : ZMod 8) - ((8 : ℕ) : ZMod 8) = 0
    decide

end BridgeF_LeechTurynCRTTriality

/-! ## Bridge G: Ozaki CRT–DFT–Heisenberg ↔ Primorial Projective/Colimit ↔ Souriau–Bost–Connes -/

section BridgeG_OzakiPrimorialColimitBostConnes

open scoped BigOperators
open CategoryTheory
open InfoGeometry.Canonical.OzakiCRTDFTHeisenbergGaussBridge
open InfoGeometry.Categorical.FourDimColimitContinuumSynthesis
open InfoGeometry.Canonical.SouriauBostConnesTransition
open InfoGeometry.Arithmetic.TaoChowlaFiniteStage
open InfoGeometry.Arithmetic.BostConnesSystem

/-- Finite primorial/cutoff state space `(Fin H → Bool × Bool) × Fin (primorial H)`. -/
def primorialStageState (H : ℕ) : Type :=
  (Fin H → Bool × Bool) × Fin (primorial H)

/-- Compatible restriction map from cutoff `K` down to cutoff `H ≤ K`. -/
def primorialStateRestrict {H K : ℕ} (hHK : H ≤ K) :
    primorialStageState K → primorialStageState H := fun s =>
  (fun j => s.1 (Fin.castLE hHK j),
    ⟨s.2.val % primorial H, Nat.mod_lt _ (primorial_pos H)⟩)

/-- Canonical extension of a cutoff-`H` primorial state to cutoff `K ≥ H`. -/
def primorialStateExtend {H K : ℕ} (hHK : H ≤ K) :
    primorialStageState H → primorialStageState K := fun s =>
  (fun j => if h : j.val < H then s.1 ⟨j.val, h⟩ else (false, false),
    ⟨s.2.val, lt_of_lt_of_le s.2.isLt (primorial_mono hHK)⟩)

theorem primorialStateRestrict_extend {H K : ℕ} (hHK : H ≤ K)
    (s : primorialStageState H) :
    primorialStateRestrict hHK (primorialStateExtend hHK s) = s := by
  apply Prod.ext
  · funext j
    simp [primorialStateRestrict, primorialStateExtend]
  · apply Fin.ext
    simp [primorialStateRestrict, primorialStateExtend, Nat.mod_eq_of_lt s.2.isLt]

theorem primorialStateRestrict_refl (H : ℕ) (s : primorialStageState H) :
    primorialStateRestrict (le_refl H) s = s := by
  apply Prod.ext
  · funext j
    rfl
  · apply Fin.ext
    simp [primorialStateRestrict, Nat.mod_eq_of_lt s.2.isLt]

theorem primorialStateRestrict_comp {H K M : ℕ} (hHK : H ≤ K) (hKM : K ≤ M)
    (s : primorialStageState M) :
    primorialStateRestrict hHK (primorialStateRestrict hKM s) =
      primorialStateRestrict (le_trans hHK hKM) s := by
  apply Prod.ext
  · funext j
    rfl
  · apply Fin.ext
    simp [primorialStateRestrict, Nat.mod_mod_of_dvd _ (primorial_dvd_primorial hHK)]

theorem primorialStateExtend_refl (H : ℕ) (s : primorialStageState H) :
    primorialStateExtend (le_refl H) s = s := by
  apply Prod.ext
  · funext j
    simp [primorialStateExtend]
  · apply Fin.ext
    rfl

theorem primorialStateExtend_comp {H K M : ℕ} (hHK : H ≤ K) (hKM : K ≤ M)
    (s : primorialStageState H) :
    primorialStateExtend hKM (primorialStateExtend hHK s) =
      primorialStateExtend (le_trans hHK hKM) s := by
  apply Prod.ext
  · funext j
    by_cases hK : j.val < K
    · by_cases hH : j.val < H
      · simp [primorialStateExtend, hK, hH]
      · simp [primorialStateExtend, hK, hH]
    · have hH : ¬ j.val < H := fun h => hK (lt_of_lt_of_le h hHK)
      simp [primorialStateExtend, hK, hH]
  · apply Fin.ext
    rfl

/-- Bidirectional retraction–section tower on the primorial cutoff states `primorialStageState`. -/
def primorialStateRetractionTower :
    BidirectionalRetractionSectionTower primorialStageState :=
  ⟨(fun _ _ h => primorialStateExtend h, fun _ _ h => primorialStateRestrict h),
    fun _ _ h s => primorialStateRestrict_extend h s,
    primorialStateExtend_refl,
    fun _ _ _ h1 h2 s => primorialStateExtend_comp h1 h2 s,
    primorialStateRestrict_refl,
    fun _ _ _ h1 h2 s => primorialStateRestrict_comp h1 h2 s⟩

/-- Additive pullback of finite primorial observables along `primorialStateRestrict`. -/
def primorialObservablePullback {H K : ℕ} (hHK : H ≤ K) :
    (primorialStageState H → ℝ) →+ (primorialStageState K → ℝ) where
  toFun f s := f (primorialStateRestrict hHK s)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem primorialObservablePullback_injective {H K : ℕ} (hHK : H ≤ K) :
    Function.Injective (primorialObservablePullback hHK) := by
  intro f g hfg
  funext s
  have heval := congrFun hfg (primorialStateExtend hHK s)
  change f (primorialStateRestrict hHK (primorialStateExtend hHK s)) =
    g (primorialStateRestrict hHK (primorialStateExtend hHK s)) at heval
  rwa [primorialStateRestrict_extend hHK s] at heval

/-- **Bridge G1 (`primorialProjectiveLimit_colimit_bridge`):**
Certifies the primorial cutoff projective limit `ConcreteProjectiveLimit primorialStageState`,
its categorical `equivOppositeSections` equivalence to `inverseSystemFunctor`, surjectivity of
every finite-stage projection, coarse-graining idempotence on `primorialStateRetractionTower`,
injectivity of observable pullbacks, and the universal `AddCommGroup.DirectLimit` ↔
`ConcreteProjectiveLimit` Hom duality over `(primorialStageState · → ℝ)`. -/
theorem primorialProjectiveLimit_colimit_bridge
    {H K : ℕ} (hHK : H ≤ K)
    (target : primorialStageState H) (sK : primorialStageState K)
    (xLim : ConcreteProjectiveLimit primorialStageState
      (fun _ _ h => primorialStateRestrict h)) :
    let πSys : ∀ m n : ℕ, m ≤ n → primorialStageState n → primorialStageState m :=
      fun _ _ h => primorialStateRestrict h
    let eSec := ConcreteProjectiveLimit.equivOppositeSections primorialStageState πSys
      primorialStateRestrict_refl (fun h1 h2 s => primorialStateRestrict_comp h1 h2 s)
    let Obs : ℕ → Type := fun m => primorialStageState m → ℝ
    letI : DirectedSystem Obs (fun _ _ h => primorialObservablePullback h) :=
      { map_self := fun _ f => by
          funext s
          change f (primorialStateRestrict (le_refl _) s) = f s
          rw [primorialStateRestrict_refl]
        map_map := fun _ _ _ hij hjk x => by
          funext s
          change x (primorialStateRestrict hij (primorialStateRestrict hjk s)) =
            x (primorialStateRestrict (le_trans hij hjk) s)
          rw [primorialStateRestrict_comp] }
    let eDual := addCommGroupDirectLimitHomEquivProjectiveLimit
      Obs (fun _ _ h => primorialObservablePullback h) ℝ
    (eSec.symm (eSec xLim) = xLim) ∧
      (∃ th : ConcreteProjectiveLimit primorialStageState πSys,
        ConcreteProjectiveLimit.proj primorialStageState πSys H th = target) ∧
      primorialStateRetractionTower.coarseIdempotent H K hHK
          (primorialStateRetractionTower.coarseIdempotent H K hHK sK) =
        primorialStateRetractionTower.coarseIdempotent H K hHK sK ∧
      Function.Injective (primorialObservablePullback hHK) ∧
      (∀ Ψ : AddCommGroup.DirectLimit Obs
          (fun _ _ h => primorialObservablePullback h) →+ ℝ,
        eDual.symm (eDual Ψ) = Ψ) := by
  intro πSys eSec Obs
  let _instDir : DirectedSystem Obs (fun _ _ h => primorialObservablePullback h) :=
    { map_self := fun _ f => by
        funext s
        change f (primorialStateRestrict (le_refl _) s) = f s
        rw [primorialStateRestrict_refl]
      map_map := fun _ _ _ hij hjk x => by
        funext s
        change x (primorialStateRestrict hij (primorialStateRestrict hjk s)) =
          x (primorialStateRestrict (le_trans hij hjk) s)
        rw [primorialStateRestrict_comp] }
  let eDual := addCommGroupDirectLimitHomEquivProjectiveLimit
    Obs (fun _ _ h => primorialObservablePullback h) ℝ
  refine ⟨eSec.left_inv xLim,
    ⟨⟨fun M => if h : H ≤ M then primorialStateExtend h target
        else primorialStateRestrict (le_of_not_ge h) target, ?_⟩, ?_⟩,
    primorialStateRetractionTower.coarseIdempotent_idem H K hHK sK,
    primorialObservablePullback_injective hHK,
    fun Ψ => eDual.left_inv Ψ⟩
  · intro m n hmn
    by_cases hm : H ≤ m
    · have hn : H ≤ n := le_trans hm hmn
      simp only [hm, hn, ↓reduceDIte]
      calc
        primorialStateRestrict hmn (primorialStateExtend hn target)
            = primorialStateRestrict hmn
                (primorialStateExtend hmn (primorialStateExtend hm target)) := by
              rw [primorialStateExtend_comp hm hmn target]
        _ = primorialStateExtend hm target := primorialStateRestrict_extend hmn _
    · by_cases hn : H ≤ n
      · have hmH : m ≤ H := by omega
        simp only [hm, hn, ↓reduceDIte]
        calc
          primorialStateRestrict hmn (primorialStateExtend hn target)
              = primorialStateRestrict hmH (primorialStateRestrict hn (primorialStateExtend hn target)) := by
                rw [primorialStateRestrict_comp hmH hn]
          _ = primorialStateRestrict hmH target := by rw [primorialStateRestrict_extend hn target]
      · have hnH : n ≤ H := by omega
        simp only [hm, hn, ↓reduceDIte]
        exact primorialStateRestrict_comp hmn hnH target
  · change (if h : H ≤ H then primorialStateExtend h target
      else primorialStateRestrict (le_of_not_ge h) target) = target
    simp only [le_refl, ↓reduceDIte]
    exact primorialStateExtend_refl H target

/-- **Bridge G2 (`ozaki_dft_heisenberg_bostConnes_colimit_bridge`):**
Jointly certifies across the arithmetic, Fourier, colimit, and thermodynamic pillars:
1. Ozaki noncommutative CRT matrix Garner recovery (`ozaki_matrix_entry_garner_recovery`),
   Heisenberg–Weyl DFT intertwining (`dftMatrix_intertwines_hwClock`), genuine noncommutativity
   (`hwClock_hwShift_noncomm`), primitive Dirichlet Gauss-sum reciprocity
   (`dirichlet_dft_eq_inv_mul_gaussSum`), and even-lattice `T`-phase triviality
   (`even_lattice_T_phase_trivial`);
2. Finite-stage Tao–Chowla logarithmic correlation harmonic bound
   (`abs_logWeightedAffineCorrelation_le_harmonic`) and prime-dilation weighted pair sum
   identity (`liouville_prime_dilation_weighted_pair_sum_identity`);
3. 4D colimit–continuum unification (`master_fourDim_colimit_continuum_unification`);
4. Souriau–Bost–Connes Euler product (`dirichletSeriesBC_euler_product`), Möbius
   Möbius L-series reciprocal-zeta identity (`BostConnesThermofield.mobius_lSeries_eq_reciprocal_riemannZeta`), and verified
   finite transition matrix (`souriau_bost_connes_transition_verified`).

**Explicit `BUCKET 3` boundary (#14):** The analytic `o(log ω(x))` Chowla correlation
limit remains an explicit open frontier in `MasterBucket3Boundaries`. -/
theorem ozaki_dft_heisenberg_bostConnes_colimit_bridge
    {nMat : ℕ} (ms : List ℕ) (hpos : ∀ m ∈ ms, 0 < m) (hpair : ms.Pairwise Nat.Coprime)
    (A B : Matrix (Fin nMat) (Fin nMat) ℤ) (i j : Fin nMat)
    (hbound : 2 * |(A * B) i j| < (ms.prod : ℤ))
    (N : ℕ) [NeZero N] (hN : 2 ≤ N)
    {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) (kChar : ZMod N) (mEven : ℤ)
    (a₁ a₂ : ℕ+) (b₁ b₂ : ℤ) (omega : ℝ → ℝ) (x : ℝ)
    (pPrime : ℕ) (hpPrime : Nat.Prime pPrime) (samples : Finset ℕ)
    (hsamples : ∀ s ∈ samples, 1 ≤ s)
    (m4 n4 : ℕ) (hmn4 : m4 ≤ n4) (y4 : Field4D n4) (Ψ4 : Field4DContinuum →+ ℝ)
    {I : Type} [Preorder I] [Nonempty I] [IsDirectedOrder I] [DecidableEq I]
    (Stage : I → Type) [∀ idx, CStarAlgebra (Stage idx)] [∀ idx, PartialOrder (Stage idx)]
    [∀ idx, StarOrderedRing (Stage idx)]
    (sys : CStarStateColimit.Native.ContinuousStarInductiveSystem Stage)
    (ωState : CStarStateColimit.Native.ContinuousStarInductiveSystem.CompatibleStateFamily Stage sys)
    (β : ℝ) (hβ : 1 < β)
    (Pprimes : Finset ℕ) (hPprimes : ∀ p ∈ Pprimes, Nat.Prime p) :
    InfoGeometry.Canonical.OzakiIICRTExactness.symmetricCenter ms.prod
        (InfoGeometry.Canonical.OzakiIICRTExactness.garnerReconstruct ms
          (ms.map fun m => ((A * B) i j) % (m : ℤ))) =
      (A * B) i j ∧
      dftMatrix N * hwClock N = hwShift N * dftMatrix N ∧
      hwClock N * hwShift N ≠ hwShift N * hwClock N ∧
      ZMod.dft (χ : ZMod N → ℂ) kChar = χ⁻¹ (-kChar) * gaussSum χ ZMod.stdAddChar ∧
      Complex.exp (Complex.I * Real.pi * ((2 * mEven : ℤ) : ℂ)) = 1 ∧
      |logWeightedAffineCorrelation a₁ a₂ b₁ b₂ omega x| ≤
        (∑ n ∈ logarithmicWindow x omega, 1 / (n : ℝ)) ∧
      (∑ n ∈ samples,
        (1 / ((pPrime * n : ℕ) : ℝ)) *
          (InfoGeometry.Arithmetic.BostConnesSystem.liouville (pPrime * n) : ℝ) *
          (InfoGeometry.Arithmetic.BostConnesSystem.liouville (pPrime * n + pPrime) : ℝ)) =
        (1 / (pPrime : ℝ)) *
          (∑ n ∈ samples,
            (1 / (n : ℝ)) *
              (InfoGeometry.Arithmetic.BostConnesSystem.liouville n : ℝ) *
              (InfoGeometry.Arithmetic.BostConnesSystem.liouville (n + 1) : ℝ)) ∧
      Fintype.card (SpacetimeLattice4D n4) = 16 ^ n4 ∧
      Function.Injective (spacetime4DRetractionSectionTower.ι m4 n4 hmn4) ∧
      Dense (⋃ idx : I, Set.range (CStarStateColimit.Native.FilteredGNSHilbertColimit.gnsStageToHilbertColimit Stage sys ωState idx)) ∧
      Filter.Tendsto (fun n : ℕ => ∏ p ∈ Nat.primesBelow n, (1 - (p : ℝ) ^ (-β))⁻¹)
        Filter.atTop (nhds (dirichletSeriesBC β hβ)) ∧
      LSeries (fun n : ℕ => (ArithmeticFunction.moebius n : ℂ)) (β : ℂ) =
        (riemannZeta (β : ℂ))⁻¹ ∧
      VerifiedTransitionMatrix
        (souriau_bost_connes_transition_Package Pprimes hPprimes β (lt_trans zero_lt_one hβ)).bulk := by
  have h4d := master_fourDim_colimit_continuum_unification m4 n4 hmn4 y4 Ψ4 Stage sys ωState
  have hprime_sum :
      (∑ n ∈ samples,
        (1 / ((pPrime * n : ℕ) : ℝ)) *
          (InfoGeometry.Arithmetic.BostConnesSystem.liouville (pPrime * n) : ℝ) *
          (InfoGeometry.Arithmetic.BostConnesSystem.liouville (pPrime * n + pPrime) : ℝ)) =
        (1 / (pPrime : ℝ)) *
          (∑ n ∈ samples,
            (1 / (n : ℝ)) *
              (InfoGeometry.Arithmetic.BostConnesSystem.liouville n : ℝ) *
              (InfoGeometry.Arithmetic.BostConnesSystem.liouville (n + 1) : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn1 : 1 ≤ n := hsamples n hn
    have h1 : liouville (pPrime * n) = -liouville n := liouville_prime_mul pPrime n hpPrime hn1
    have h2 : liouville (pPrime * n + pPrime) = -liouville (n + 1) := by
      rw [show pPrime * n + pPrime = pPrime * (n + 1) by ring]
      exact liouville_prime_mul pPrime (n + 1) hpPrime (by omega)
    have hpR : (pPrime : ℝ) ≠ 0 := by exact_mod_cast hpPrime.ne_zero
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    rw [h1, h2]
    push_cast
    field_simp [hpR, hnR]
  refine ⟨ozaki_matrix_entry_garner_recovery ms hpos hpair A B i j hbound,
    dftMatrix_intertwines_hwClock N,
    hwClock_hwShift_noncomm N hN,
    dirichlet_dft_eq_inv_mul_gaussSum hχ kChar,
    even_lattice_T_phase_trivial mEven,
    abs_logWeightedAffineCorrelation_le_harmonic a₁ a₂ b₁ b₂ omega x,
    hprime_sum,
    h4d.2.1,
    h4d.2.2.1,
    h4d.2.2.2.2.2.2.2,
    dirichletSeriesBC_euler_product β hβ,
    bostConnes_witten_index_eq_reciprocal_zeta β hβ,
    souriau_bost_connes_transition_verified Pprimes hPprimes β (lt_trans zero_lt_one hβ)⟩

end BridgeG_OzakiPrimorialColimitBostConnes

/-! ## Bridge H: Relativistic Dirac-FMD Lorentz ↔ Krein–Halmos ↔ Osterwalder–Schrader -/

section BridgeH_RelativisticFMDOSHalmos

open Matrix
open MeasureTheory
open InfoGeometry.Algebra.FiniteSpin
open InfoGeometry.Clifford.DaviauRealDirac8x8
open InfoGeometry.Clifford.DaviauBertrandCl3LorentzDilation
open InfoGeometry.Clifford.DaviauBertrandSpinorLorentzLift
open InfoGeometry.Physics.RealDiracHamiltonian
open InfoGeometry.Physics.RelativisticFMDGaussianCovariance
open InfoGeometry.Physics.RelativisticDiracFMDLorentzBridge
open InfoGeometry.OperatorAlgebra.KreinSchurAndHalmosDilation
open InfoGeometry.OperatorAlgebra.OsterwalderSchraderContinuumReconstruction
open InfoGeometry.Analysis.RealGaussianPairIntegrals

local notation "SL2C" => Matrix.SpecialLinearGroup (Fin 2) ℂ
local notation "Event" => (Fin 4 → ℝ)
local notation "SpatialPosition" => (Fin 3 → ℝ)

/-- **Bridge H1 (`fmdRestGaussian_realOSForm`):**
Genuine non-degenerate real Osterwalder–Schrader bilinear form on `ℝ` weighted by the
exact `L²` rest-hypersurface Gaussian mass `∫ x : Fin 3 → ℝ, restHypersurfaceGaussian width x ^ 2`.
Strictly positive definite for every `0 < width`. -/
def fmdRestGaussian_realOSForm (width : ℝ) : OSForm ℝ where
  toFun x y := (∫ z : SpatialPosition, restHypersurfaceGaussian width z ^ 2) * (x * y)
  symm x y := by ring
  add_left x y z := by ring
  smul_left c x y := by ring
  nonneg x := mul_nonneg (integral_nonneg (fun _ => sq_nonneg _)) (mul_self_nonneg x)

/-- Positivity, Cauchy–Schwarz, and faithful `OSQuotient` GNS inner-product non-vanishing
for `fmdRestGaussian_realOSForm width` (`0 < width`). -/
theorem fmdRestGaussian_realOSForm_faithful
    {width : ℝ} (hwidth : 0 < width) (x y : ℝ)
    (q : OSQuotient (fmdRestGaussian_realOSForm width)) :
    0 < (fmdRestGaussian_realOSForm width).toFun 1 1 ∧
      ((fmdRestGaussian_realOSForm width).toFun x y) ^ 2 ≤
        (fmdRestGaussian_realOSForm width).toFun x x *
          (fmdRestGaussian_realOSForm width).toFun y y ∧
      (osQuotInner (fmdRestGaussian_realOSForm width) q q = 0 ↔ q = 0) ∧
      (Submodule.Quotient.mk (1 : ℝ) : OSQuotient (fmdRestGaussian_realOSForm width)) ≠ 0 := by
  have hmass_pos :
      0 < ∫ z : SpatialPosition, restHypersurfaceGaussian width z ^ 2 := by
    rw [integral_restHypersurfaceGaussian_sq hwidth]
    exact productOverlap_pos (fun _ => hwidth) (fun _ => hwidth) 0 0
  have h11 : 0 < (fmdRestGaussian_realOSForm width).toFun 1 1 := by
    simpa [fmdRestGaussian_realOSForm] using hmass_pos
  refine ⟨h11, os_cauchy_schwarz (fmdRestGaussian_realOSForm width) x y,
    osQuotInner_eq_zero_iff (fmdRestGaussian_realOSForm width) q, ?_⟩
  intro hzero
  rw [Submodule.Quotient.mk_eq_zero] at hzero
  change (fmdRestGaussian_realOSForm width).toFun 1 1 = 0 at hzero
  linarith

/-- **Bridge H2 (`relativisticDiracFMD_os_halmos_lorentz_bridge`):**
Couples (a) `RelativisticDiracFMDLorentzBridge` Lorentz invariance of rest-slice Gaussian
FMD envelopes, FMD Slater blades, and positive-energy Dirac mass-shell solutions, (b) the
`fmdRestGaussian_realOSForm` pre-Hilbert OS reconstruction and dyadic semigroup bound, and
(c) `KreinSchurAndHalmosDilation` unitary dilation (`halmosDilation`) and fundamental Krein
symmetry `kreinSignJ`.

**Explicit `BUCKET 3` boundary (#16):** Constructing an interacting many-body FMD dynamics
beyond single-particle/Slater kinematics remains open in `MasterBucket3Boundaries`. -/
theorem relativisticDiracFMD_os_halmos_lorentz_bridge
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) (hT : ‖T‖ ≤ 1) (xH : H)
    (g : SL2C) (a : Event) (width rapidity massDecay : ℝ) (hwidth : 0 < width)
    (centerSp xSp : SpatialPosition)
    {kOcc : ℕ} (normal : Event) (centers : Fin kOcc → Event) (xEv : Event)
    (U : Matrix (Fin 8) (Fin kOcc) ℝ)
    (p : Fin 3 → ℝ) (m c : ℝ) (hgap : 0 < dispersion p m c)
    (u : Vec8R) (hu : u ∈ positiveRange p m c hgap)
    (xOS : ℝ) (mDy kDy : ℕ) :
    let B := fmdRestGaussian_realOSForm width
    let T_os : ℕ → ℝ →ₗ[ℝ] ℝ := fun n => Real.exp (-(n : ℝ) * massDecay) • LinearMap.id
    covariantGaussian width ![1, 0, 0, 0] (restSpatialEvent centerSp) (restSpatialEvent xSp) =
      productEnvelope (fun _ : Fin 3 => width) centerSp xSp ∧
      covariantGaussian width
          (boostedRestUnitNormal rapidity)
          (boostedRestSpatialEvent rapidity centerSp)
          (boostedRestSpatialEvent rapidity xSp) =
        covariantGaussian width restUnitNormal (restSpatialEvent centerSp) (restSpatialEvent xSp) ∧
      InfoGeometry.OperatorAlgebra.SlaterDeterminantPairing.slaterBlade
          (hypersurfaceGaussianSpinorFrame width
            (lorentzEvent (lorentzDilationMat g.1) normal)
            (fun j => poincareEvent (lorentzDilationMat g.1) a (centers j))
            (poincareEvent (lorentzDilationMat g.1) a xEv)
            (lorentzDilationMat8 g.1 * U)) =
        exteriorPower.map kOcc (lorentzDilationMat8 g.1).mulVecLin
          (InfoGeometry.OperatorAlgebra.SlaterDeterminantPairing.slaterBlade
            (hypersurfaceGaussianSpinorFrame width normal centers xEv U)) ∧
      diracSlash ((lorentzDilationMat (g⁻¹).1).mulVec (positiveMassShellMomentum p m c)) *ᵥ
          (lorentzDilationMat8 (g⁻¹).1 *ᵥ u) =
        (m * c ^ 2) • (lorentzDilationMat8 (g⁻¹).1 *ᵥ u) ∧
      0 < B.toFun 1 1 ∧
      B.toFun (T_os kDy xOS) (T_os kDy xOS) ^ (2 ^ mDy) ≤
        B.toFun xOS xOS ^ (2 ^ mDy - 1) *
          B.toFun (T_os (2 ^ mDy * kDy) xOS) (T_os (2 ^ mDy * kDy) xOS) ∧
      (star (halmosDilation T) * halmosDilation T = 1 ∧
        halmosDilation T * star (halmosDilation T) = 1) ∧
      (halmosDilation T (WithLp.toLp 2 (xH, (0 : H)))).ofLp.1 = T xH ∧
      IsFundamentalSymmetry (kreinSignJ (H := H)) := by
  intro B T_os
  have hTadd : ∀ m₁ n₁ : ℕ, ∀ y : ℝ, T_os (m₁ + n₁) y = T_os m₁ (T_os n₁ y) := by
    intro m₁ n₁ y
    simp only [T_os, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
    have hexp : Real.exp (-((m₁ + n₁ : ℕ) : ℝ) * massDecay) =
        Real.exp (-(m₁ : ℝ) * massDecay) * Real.exp (-(n₁ : ℝ) * massDecay) := by
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
    rw [hexp, mul_assoc]
  have hTsym : ∀ k₁ : ℕ, ∀ y₁ y₂ : ℝ, B.toFun (T_os k₁ y₁) y₂ = B.toFun y₁ (T_os k₁ y₂) := by
    intro k₁ y₁ y₂
    simp only [T_os, LinearMap.smul_apply, LinearMap.id_apply]
    rw [B.smul_left, B.smul_right]
  refine ⟨covariantGaussian_rest_eq_fmdProductEnvelope width centerSp xSp,
    boostedRestGaussian_pullback rapidity width centerSp xSp,
    hypersurfaceGaussianSlaterBlade_sl2c g a width normal centers xEv U,
    lorentz_transport_positiveRange_solution g p m c hgap u hu,
    (fmdRestGaussian_realOSForm_faithful hwidth 1 1 0).1,
    os_semigroup_dyadic_bound B T_os hTadd hTsym xOS mDy kDy,
    halmosDilation_unitary hT,
    halmosDilation_compress T xH,
    kreinSignJ_isFundamentalSymmetry⟩

end BridgeH_RelativisticFMDOSHalmos

/-! ## Bridge J: Arbitrary-Jump GKSL Semigroup ↔ Kraus CPTP / KSGNS ↔ Matrix Tomita–KMS -/

section BridgeJ_KrausGKSLKMS

open scoped CStarAlgebra Matrix.Norms.L2Operator MatrixOrder
open Matrix
open InfoGeometry.Canonical.ComplexMatrixTomitaCommutantDuality
open InfoGeometry.Canonical.CrossPillarOperatorBridges
open InfoGeometry.Modular.SchrodingerGKSL
open InfoGeometry.Modular.SchrodingerGKSLFlowBridge

/-- Genuine finite-dimensional Kraus completely positive map `X ↦ ∑ k, V k * X * star (V k)`
on `HSMat n := Matrix (Fin n) (Fin n) ℂ`. -/
def krausChannelCP {n : ℕ} {ι : Type*} [Fintype ι] (V : ι → HSMat n) :
    HSMat n →CP HSMat n where
  toFun X := ∑ k, V k * X * star (V k)
  map_add' X Y := by
    simp only [mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' c X := by
    simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, Finset.smul_sum, RingHom.id_apply]
  map_cstarMatrix_nonneg' m M hM := by
    classical
    let term : ι → CStarMatrix (Fin m) (Fin m) (HSMat n) := fun k =>
      let D : CStarMatrix (Fin m) (Fin m) (HSMat n) :=
        CStarMatrix.ofMatrix (Matrix.of fun i j => if i = j then star (V k) else 0)
      star D * M * D
    have hsum_nonneg : 0 ≤ ∑ k : ι, term k :=
      Finset.sum_nonneg fun k _ => star_left_conjugate_nonneg hM _
    have hsum_apply : ∀ (s : Finset ι)
        (f : ι → CStarMatrix (Fin m) (Fin m) (HSMat n)) (i j : Fin m),
        (∑ k ∈ s, f k) i j = ∑ k ∈ s, f k i j := by
      intro s f i j
      induction s using Finset.induction with
      | empty => simp [CStarMatrix.zero_apply]
      | @insert a s ha ih => simp [Finset.sum_insert ha, CStarMatrix.add_apply, ih]
    convert hsum_nonneg using 1
    refine CStarMatrix.ext fun i j => ?_
    simp only [CStarMatrix.map_apply, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hsum_apply Finset.univ term i j]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [term, CStarMatrix.mul_apply, CStarMatrix.star_apply, CStarMatrix.ofMatrix_apply,
      Matrix.of_apply]
    rw [Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (fun h => absurd (Finset.mem_univ j) h),
      Finset.sum_eq_single i (fun a _ ha => by simp [ha]) (fun h => absurd (Finset.mem_univ i) h)]
    simp [mul_assoc]

@[simp] theorem krausChannelCP_apply {n : ℕ} {ι : Type*} [Fintype ι]
    (V : ι → HSMat n) (X : HSMat n) :
    krausChannelCP V X = ∑ k, V k * X * star (V k) := rfl

/-- A Kraus channel is unital when `∑ k, V k * star (V k) = 1`. -/
theorem krausChannelCP_one {n : ℕ} {ι : Type*} [Fintype ι]
    (V : ι → HSMat n) (hV : ∑ k, V k * star (V k) = 1) :
    krausChannelCP V 1 = 1 := by
  simpa [krausChannelCP_apply, mul_one] using hV

/-- A Kraus channel preserves matrix trace when `∑ k, star (V k) * V k = 1`. -/
theorem krausChannelCP_trace {n : ℕ} {ι : Type*} [Fintype ι]
    (V : ι → HSMat n) (hV : ∑ k, star (V k) * V k = 1) (X : HSMat n) :
    Matrix.trace (krausChannelCP V X) = Matrix.trace X := by
  rw [krausChannelCP_apply, Matrix.trace_sum]
  have hcyc : ∀ k : ι,
      Matrix.trace (V k * X * star (V k)) = Matrix.trace (star (V k) * V k * X) := by
    intro k
    calc
      Matrix.trace (V k * X * star (V k))
          = Matrix.trace (star (V k) * (V k * X)) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace (star (V k) * V k * X) := by rw [mul_assoc]
  simp_rw [hcyc, ← Matrix.trace_sum, ← Finset.sum_mul, hV, one_mul]

/-- KSGNS Stinespring cyclic vector recovery for `krausChannelCP V`. -/
theorem krausChannelCP_ksgns_cyclic_recovery {n : ℕ} {ι : Type*} [Fintype ι]
    (V : ι → HSMat n) (X : HSMat n) :
    MulOpposite.unop (inner ((HSMat n)ᵐᵒᵖ)
      (ksgnsCyclicVector (krausChannelCP V))
      (ksgnsLeftRep (krausChannelCP V) X (ksgnsCyclicVector (krausChannelCP V)))) =
      ∑ k, V k * X * star (V k) := by
  rw [ksgns_cyclic_recovery_unop, krausChannelCP_apply]

/-- **Bridge J1 (`gkslFlow_arbitraryJumps_trace_ode_bridge`):**
For any finite jump family `V : ι → HSMat n`, connects the semigroup composition law,
autonomous Lindblad ODE orbit, real-trace preservation, and exact trace vanishing of
`schrodingerLindbladian`. -/
theorem gkslFlow_arbitraryJumps_trace_ode_bridge {n : ℕ} {ι : Type*} [Fintype ι]
    (H : HSMat n) (V : ι → HSMat n) (X : HSMat n) (s t : ℝ) :
    gkslFlow H V (s + t) = gkslFlow H V s * gkslFlow H V t ∧
      HasDerivAt (fun u : ℝ => gkslFlow H V u X)
        (schrodingerLindbladian H V (gkslFlow H V t X)) t ∧
      (Matrix.trace (gkslFlow H V t X)).re = (Matrix.trace X).re ∧
      Matrix.trace (schrodingerLindbladian H V X) = 0 :=
  ⟨gkslFlow_add H V s t,
    hasDerivAt_gkslFlow_orbit H V X t,
    realTrace_gkslFlow H V X t,
    trace_schrodingerLindbladian_zero H V X⟩

private lemma neg_real_smul_isHermitian {n : ℕ} (H : HSMat n) (hH : H.IsHermitian) (β : ℝ) :
    (-(β : ℂ) • H).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, neg_smul, Matrix.neg_apply,
    smul_eq_mul, star_neg, star_mul, Complex.star_def, Complex.conj_ofReal]
  have hij : starRingEnd ℂ (H j i) = H i j := hH.apply i j
  rw [hij]
  ring

private lemma exp_intertwines_eigenJump {n : ℕ} (A V : HSMat n) (μ : ℂ)
    (hAV : A * V - V * A = μ • V) :
    NormedSpace.exp A * V = Complex.exp μ • (V * NormedSpace.exp A) := by
  have hpow : ∀ m : ℕ, A ^ m * V = V * (A + μ • (1 : HSMat n)) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have h1 : A * V = V * (A + μ • (1 : HSMat n)) := by
        calc
          A * V = V * A + (A * V - V * A) := by abel
          _ = V * A + μ • V := by rw [hAV]
          _ = V * (A + μ • (1 : HSMat n)) := by
            simp only [mul_add, Algebra.mul_smul_comm, mul_one]
      calc
        A ^ (m + 1) * V = A ^ m * (A * V) := by rw [pow_succ, mul_assoc]
        _ = (A ^ m * V) * (A + μ • (1 : HSMat n)) := by rw [h1, mul_assoc]
        _ = V * (A + μ • (1 : HSMat n)) ^ (m + 1) := by rw [ih, mul_assoc, ← pow_succ]
  have htsumL :
      NormedSpace.exp A * V = ∑' m : ℕ, ((m.factorial : ℂ)⁻¹) • (A ^ m * V) := by
    rw [NormedSpace.exp_eq_tsum ℂ]
    have hs : Summable (fun m : ℕ => ((m.factorial : ℂ)⁻¹) • A ^ m) :=
      NormedSpace.expSeries_summable' A
    rw [← hs.tsum_mul_right V]
    refine tsum_congr fun m => ?_
    rw [Algebra.smul_mul_assoc]
  have htsumR :
      V * NormedSpace.exp (A + μ • (1 : HSMat n)) =
        ∑' m : ℕ, ((m.factorial : ℂ)⁻¹) • (V * (A + μ • (1 : HSMat n)) ^ m) := by
    rw [NormedSpace.exp_eq_tsum ℂ]
    have hs : Summable (fun m : ℕ => ((m.factorial : ℂ)⁻¹) • (A + μ • (1 : HSMat n)) ^ m) :=
      NormedSpace.expSeries_summable' (A + μ • (1 : HSMat n))
    rw [← hs.tsum_mul_left V]
    refine tsum_congr fun m => ?_
    rw [Algebra.mul_smul_comm]
  have hexp_eq : NormedSpace.exp A * V = V * NormedSpace.exp (A + μ • (1 : HSMat n)) := by
    rw [htsumL, htsumR]
    refine tsum_congr fun m => by rw [hpow m]
  have hcomm : Commute A (μ • (1 : HSMat n)) :=
    (Commute.one_right A).smul_right μ
  have hexp_scalar : NormedSpace.exp (μ • (1 : HSMat n)) = Complex.exp μ • (1 : HSMat n) := by
    have hdiag : μ • (1 : HSMat n) = Matrix.diagonal (fun _ : Fin n => μ) := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    rw [hdiag, Matrix.exp_diagonal]
    ext i j
    by_cases hij : i = j <;> simp [hij, Complex.exp_eq_exp_ℂ]
  have hexp_add :
      NormedSpace.exp (A + μ • (1 : HSMat n)) =
        Complex.exp μ • NormedSpace.exp A := by
    rw [Matrix.exp_add_of_commute A (μ • (1 : HSMat n)) hcomm, hexp_scalar,
      Algebra.mul_smul_comm, mul_one]
  rw [hexp_eq, hexp_add, Algebra.mul_smul_comm]

/-- **Bridge J2 (`gkslFlow_kms_detailedBalance_stationary`):**
For any Hermitian Hamiltonian `H : HSMat n`, inverse temperature `β : ℝ`, finite jump family
`V : ι → HSMat n` with Bohr frequencies `ω : ι → ℝ` and pairing `σ : ι ≃ ι` satisfying
`[H, V k] = -ω_k V_k` and `V (σ k) = exp(-β ω_k / 2) • star (V k)`:
1. The Gibbs density `ρ := (expDensityFactor (-(β : ℂ) • H) ...).rho = exp(-β H)` satisfies
   the Tomita modular eigenvalue law `modularOpC F (V k) = exp(β ω_k) • V k`,
   `ρ * V k = exp(β ω_k) • (V k * ρ)`, and the KMS trace identity
   `exp(β ω_k) * Tr(ρ A V_k) = Tr(ρ V_k A)`.
2. `ρ` is a stationary fixed point of the dissipative GKSL semigroup:
   `generatorCLM H V ρ = 0` and `∀ t : ℝ, gkslFlow H V t ρ = ρ`. -/
theorem gkslFlow_kms_detailedBalance_stationary
    {n : ℕ} {ι : Type*} [Fintype ι]
    (H : HSMat n) (hH : H.IsHermitian) (β : ℝ)
    (σ : ι ≃ ι) (ω : ι → ℝ) (V : ι → HSMat n)
    (hcomm : ∀ k : ι, H * V k - V k * H = (-(ω k : ℂ)) • V k)
    (hpair : ∀ k : ι, V (σ k) = Complex.exp (-(β : ℂ) * (ω k : ℂ) / 2) • star (V k)) :
    let F := expDensityFactor (-(β : ℂ) • H) (neg_real_smul_isHermitian H hH β)
    let ρ := F.rho
    (∀ k : ι, modularOpC F (V k) = Complex.exp ((β : ℂ) * (ω k : ℂ)) • V k ∧
      ρ * V k = Complex.exp ((β : ℂ) * (ω k : ℂ)) • (V k * ρ) ∧
      ∀ A : HSMat n,
        Complex.exp ((β : ℂ) * (ω k : ℂ)) * (F.rho * (A * V k)).trace =
          (F.rho * (V k * A)).trace) ∧
      generatorCLM H V ρ = 0 ∧
      ∀ t : ℝ, gkslFlow H V t ρ = ρ := by
  intro F ρ
  have hρ_exp : ρ = NormedSpace.exp (-(β : ℂ) • H) :=
    expDensityFactor_rho (-(β : ℂ) • H) (neg_real_smul_isHermitian H hH β)
  have hρV : ∀ k : ι, ρ * V k = Complex.exp ((β : ℂ) * (ω k : ℂ)) • (V k * ρ) := by
    intro k
    rw [hρ_exp]
    have hAV : (-(β : ℂ) • H) * V k - V k * (-(β : ℂ) • H) =
        ((β : ℂ) * (ω k : ℂ)) • V k := by
      calc
        (-(β : ℂ) • H) * V k - V k * (-(β : ℂ) • H)
            = -(β : ℂ) • (H * V k - V k * H) := by
              simp only [neg_smul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
                neg_mul, mul_neg, sub_neg_eq_add, smul_sub]
        _ = -(β : ℂ) • ((-(ω k : ℂ)) • V k) := by rw [hcomm k]
        _ = ((β : ℂ) * (ω k : ℂ)) • V k := by rw [smul_smul]; ring_nf
    exact exp_intertwines_eigenJump (-(β : ℂ) • H) (V k) ((β : ℂ) * (ω k : ℂ)) hAV
  have hmodV : ∀ k : ι, modularOpC F (V k) = Complex.exp ((β : ℂ) * (ω k : ℂ)) • V k := by
    intro k
    change ρ * V k * F.rhoInv = _
    rw [hρV k, Algebra.smul_mul_assoc, mul_assoc, F.rho_mul_rhoInv, mul_one]
  have hkms : ∀ k : ι, ∀ A : HSMat n,
      Complex.exp ((β : ℂ) * (ω k : ℂ)) * (F.rho * (A * V k)).trace =
        (F.rho * (V k * A)).trace := by
    intro k A
    have h0 := modularOpC_kms_identity F A (V k)
    rw [hmodV k, Algebra.mul_smul_comm, Algebra.mul_smul_comm, Matrix.trace_smul, smul_eq_mul] at h0
    exact h0
  have hVstar_ρ : ∀ k : ι,
      star (V k) * ρ = Complex.exp ((β : ℂ) * (ω k : ℂ)) • (ρ * star (V k)) := by
    intro k
    have hst := congrArg star (hρV k)
    have hρ_star : star ρ = ρ := F.rho_herm
    have hcexp_star : star (Complex.exp ((β : ℂ) * (ω k : ℂ))) =
        Complex.exp ((β : ℂ) * (ω k : ℂ)) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, Complex.star_def, Complex.conj_ofReal]
    rw [star_mul, star_smul, star_mul, hρ_star, hcexp_star] at hst
    exact hst
  have hpair_star : ∀ k : ι,
      star (V (σ k)) = Complex.exp (-(β : ℂ) * (ω k : ℂ) / 2) • V k := by
    intro k
    have hcexp_star : star (Complex.exp (-(β : ℂ) * (ω k : ℂ) / 2)) =
        Complex.exp (-(β : ℂ) * (ω k : ℂ) / 2) := by
      rw [show -(β : ℂ) * (ω k : ℂ) / 2 = ((-β * ω k / 2 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_exp, Complex.star_def, Complex.conj_ofReal]
    rw [hpair k, star_smul, hcexp_star, star_star]
  have hexp_cancel : ∀ k : ι,
      Complex.exp (-(β : ℂ) * (ω k : ℂ) / 2) *
          (Complex.exp (-(β : ℂ) * (ω k : ℂ) / 2) * Complex.exp ((β : ℂ) * (ω k : ℂ))) = 1 := by
    intro k
    rw [← Complex.exp_add, ← Complex.exp_add]
    convert Complex.exp_zero using 2
    ring
  have hterm_pair : ∀ k : ι,
      schrodingerDissipatorTerm (V k) ρ + schrodingerDissipatorTerm (V (σ k)) ρ = 0 := by
    intro k
    have h1 : V (σ k) * ρ * star (V (σ k)) = star (V k) * V k * ρ := by
      calc
        V (σ k) * ρ * star (V (σ k))
            = (Complex.exp (-(β : ℂ) * (ω k : ℂ) / 2) *
                Complex.exp (-(β : ℂ) * (ω k : ℂ) / 2)) • (star (V k) * (ρ * V k)) := by
              rw [hpair_star k, hpair k]
              simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, mul_assoc]
        _ = star (V k) * V k * ρ := by
              rw [hρV k, Algebra.mul_smul_comm, smul_smul, mul_assoc (Complex.exp _),
                hexp_cancel k, one_smul, mul_assoc]
    have h2 : V (σ k) * ρ * star (V (σ k)) = ρ * star (V k) * V k := by
      calc
        V (σ k) * ρ * star (V (σ k))
            = (Complex.exp (-(β : ℂ) * (ω k : ℂ) / 2) *
                Complex.exp (-(β : ℂ) * (ω k : ℂ) / 2)) • ((star (V k) * ρ) * V k) := by
              rw [hpair_star k, hpair k]
              simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
        _ = ρ * star (V k) * V k := by
              rw [hVstar_ρ k, Algebra.smul_mul_assoc, smul_smul, mul_assoc (Complex.exp _),
                hexp_cancel k, one_smul]
    have h3 : star (V (σ k)) * V (σ k) * ρ = V k * ρ * star (V k) := by
      calc
        star (V (σ k)) * V (σ k) * ρ
            = (Complex.exp (-(β : ℂ) * (ω k : ℂ) / 2) *
                Complex.exp (-(β : ℂ) * (ω k : ℂ) / 2)) • (V k * (star (V k) * ρ)) := by
              rw [hpair_star k, hpair k]
              simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, mul_assoc]
        _ = V k * ρ * star (V k) := by
              rw [hVstar_ρ k, Algebra.mul_smul_comm, smul_smul, mul_assoc (Complex.exp _),
                hexp_cancel k, one_smul, mul_assoc]
    have h4 : ρ * star (V (σ k)) * V (σ k) = V k * ρ * star (V k) := by
      calc
        ρ * star (V (σ k)) * V (σ k)
            = (Complex.exp (-(β : ℂ) * (ω k : ℂ) / 2) *
                Complex.exp (-(β : ℂ) * (ω k : ℂ) / 2)) • ((ρ * V k) * star (V k)) := by
              rw [hpair_star k, hpair k]
              simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
        _ = V k * ρ * star (V k) := by
              rw [hρV k, Algebra.smul_mul_assoc, smul_smul, mul_assoc (Complex.exp _),
                hexp_cancel k, one_smul]
    dsimp [schrodingerDissipatorTerm]
    rw [← h1, ← h2, h3, h4]
    have hhalf : ∀ M : HSMat n, (1 / 2 : ℂ) • (M + M) = M := by
      intro M
      rw [← two_smul ℂ M, smul_smul]
      norm_num
    rw [hhalf (V (σ k) * ρ * star (V (σ k))), hhalf (V k * ρ * star (V k))]
    abel
  have hdiss : schrodingerDissipator V ρ = 0 := by
    have hsum_twice :
        (2 : ℂ) • schrodingerDissipator V ρ = 0 := by
      have hswap : ∑ k : ι, schrodingerDissipatorTerm (V (σ k)) ρ =
          ∑ k : ι, schrodingerDissipatorTerm (V k) ρ :=
        Equiv.sum_comp σ (fun k => schrodingerDissipatorTerm (V k) ρ)
      calc
        (2 : ℂ) • schrodingerDissipator V ρ
            = schrodingerDissipator V ρ + schrodingerDissipator V ρ := two_smul ℂ _
        _ = (∑ k, schrodingerDissipatorTerm (V k) ρ) +
              (∑ k, schrodingerDissipatorTerm (V (σ k)) ρ) := by
                change (∑ k, schrodingerDissipatorTerm (V k) ρ) +
                    (∑ k, schrodingerDissipatorTerm (V k) ρ) = _
                rw [← hswap]
        _ = ∑ k, (schrodingerDissipatorTerm (V k) ρ +
              schrodingerDissipatorTerm (V (σ k)) ρ) := by rw [← Finset.sum_add_distrib]
        _ = 0 := Finset.sum_eq_zero fun k _ => hterm_pair k
    have h2 : (2 : ℂ) ≠ 0 := by norm_num
    exact smul_eq_zero.mp hsum_twice |>.resolve_left h2
  have hham : hamiltonianTerm H ρ = 0 := by
    have hHρ : H * ρ = ρ * H := by
      rw [hρ_exp, NormedSpace.exp_eq_tsum ℂ]
      have hs : Summable (fun m : ℕ => ((m.factorial : ℂ)⁻¹) • (-(β : ℂ) • H) ^ m) :=
        NormedSpace.expSeries_summable' (-(β : ℂ) • H)
      rw [← hs.tsum_mul_left H, ← hs.tsum_mul_right H]
      refine tsum_congr fun m => ?_
      rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
      congr 1
      exact ((Commute.refl H).smul_right (-(β : ℂ))).pow_right m |>.eq
    dsimp [hamiltonianTerm]
    rw [hHρ, sub_self, smul_zero]
  have hgen : generatorCLM H V ρ = 0 := by
    rw [generatorCLM_apply]
    dsimp [schrodingerLindbladian]
    rw [hham, hdiss, add_zero]
  have hflow : ∀ t : ℝ, gkslFlow H V t ρ = ρ := by
    have hconst : (fun _ : ℝ => ρ) = fun t => gkslFlow H V t ρ := by
      refine gkslFlow_unique_of_ode H V ρ (fun _ => ρ) (fun t => ?_) rfl
      have hlind : schrodingerLindbladian H V ρ = 0 := by
        rw [← generatorCLM_apply]; exact hgen
      rw [hlind]
      exact hasDerivAt_const t ρ
    intro t
    exact (congrFun hconst t).symm
  exact ⟨fun k => ⟨hmodV k, hρV k, hkms k⟩, hgen, hflow⟩

/-- Specialization of `gkslFlow_kms_detailedBalance_stationary` to commuting self-adjoint
jumps (`ω = 0`, `σ = Equiv.refl ι`), where `H * V k = V k * H` and `star (V k) = V k`. -/
theorem gkslFlow_selfAdjointCommuting_stationary
    {n : ℕ} {ι : Type*} [Fintype ι]
    (H : HSMat n) (hH : H.IsHermitian) (β : ℝ) (V : ι → HSMat n)
    (hcomm : ∀ k : ι, H * V k = V k * H)
    (hsa : ∀ k : ι, star (V k) = V k) :
    let F := expDensityFactor (-(β : ℂ) • H) (neg_real_smul_isHermitian H hH β)
    let ρ := F.rho
    generatorCLM H V ρ = 0 ∧ ∀ t : ℝ, gkslFlow H V t ρ = ρ := by
  have h0 := gkslFlow_kms_detailedBalance_stationary H hH β (Equiv.refl ι) (fun _ => 0) V
    (fun k => by simp [hcomm k])
    (fun k => by simp [hsa k])
  exact h0.2

end BridgeJ_KrausGKSLKMS

end InfoGeometry.Canonical.CrossPillarOperatorBridgesPart2

end noncomputable section
