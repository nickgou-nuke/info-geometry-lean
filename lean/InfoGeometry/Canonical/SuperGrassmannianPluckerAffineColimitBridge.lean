/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.SplitClifford55PositiveGrassmannianColimitBridge
import InfoGeometry.SuperGrassmannian.SuperGrassmannianProjectorBridge
import InfoGeometry.Twistor.PluckerGraphChartEquiv
import InfoGeometry.Twistor.PluckerPinAffineRestriction
import InfoGeometry.Projective.ExteriorPluckerTower
import InfoGeometry.Canonical.CliffordTowerSpectralPermanenceSkeletonBridge
import Mathlib.Tactic

/-!
# SuperGrassmannian, Plücker Quadric, Affine–Projective Chart & Exterior-Tower Colimit Bridge

Connects the SuperGrassmannian, Klein–Plücker, and affine–projective conformal owners in
`InfoGeometry` (`mathlib-v4.36.0`) directly to our spectral-permanence / conditional-expectation
skeleton and inductive colimit transport:

1. **Affine–Projective Klein–Plücker Chart ↔ `Cl(1,1)` Tensor Tower & Skeleton Retraction**:
   Identifies the normalized Klein quadric chart `{P : Plucker6 ℝ // kleinQ P = 0 ∧ P.p23 = 1}`
   with `MatStage 1` (`pluckerChartToMatStage1` / `matStage1ToPluckerChart`), proves that upward
   tower embedding `stageEmbed 1` squares the characteristic polynomial determinant and preserves
   all normalized spectral moments `normalizedTrace 2 ((stageEmbed 1 X)^k) = normalizedTrace 1 (X^k)`,
   and proves exact conditional-expectation retraction back onto the Klein quadric.
2. **SuperGrassmannian Para-Projectors on `SplitCliffordInfinity` & Positive `Gr(2,4)` Blades**:
   Instantiates `paraProjectorPlus` / `paraProjectorMinus` on the lifted grade involution
   `splitCliffordInfinityInvolute`, showing that every pushed positive `Gr(2,4)` chart blade
   from `SplitClifford55PositiveGrassmannianColimitBridge` lies in `primalSheet` with
   `P₊ b = b` and `P₋ b = 0`.
3. **Exterior-Power Plücker Tower Inductive Colimit Transport**:
   Lifts `ExteriorPluckerTower.TowerDatum` transitions along `linSeq` into any compatible
   inductive colimit module `W_inf`, proving stage-invariant Plücker embeddings.
4. **Pin(5,5) Affine Restriction & Master Synthesis**:
   Combines Klein–Plücker chart retraction, `pinInfinityStabilizer_preserves_chartCoordinate`,
   SuperGrassmannian primal-sheet localization, exterior-tower colimit invariance, and explicit
   noncommutativity witnesses (`MatStage 1`, `Matrix (Fin 2) (Fin 2) ℝ`).
-/

noncomputable section

namespace InfoGeometry.Canonical.SuperGrassmannianPluckerAffineColimitBridge

open scoped BigOperators
open InfoGeometry.Projective.KleinQuadricPlucker
open InfoGeometry.Projective.KleinQuadricPlucker.Plucker6
open InfoGeometry.Twistor.PluckerGraphChartEquiv
open InfoGeometry.Twistor.PluckerPinAffineRestriction
open InfoGeometry.Twistor.PluckerCl55InfinityBridge
open InfoGeometry.Canonical.ProjectiveFoundation
open InfoGeometry.Canonical.PACSplit55Cl55CoordinateBridge
open InfoGeometry.Canonical.Cl55WittPinConformalBoundaryBridge
open ProjectiveAffineConformalClosure55
open InfoGeometry.Projective.ExteriorPluckerTower
open InfoGeometry.SuperGrassmannian
open InfoGeometry.Clifford.Clifford55
open InfoGeometry.Clifford.TowerMatrix
open InfoGeometry.Clifford.Cl11TensorTower
open InfoGeometry.Canonical.Cl11CompatibleLocalStateNet
open InfoGeometry.Canonical.SplitCliffordDirectLimit
open InfoGeometry.Canonical.SplitCliffordTensorBridge
open InfoGeometry.Canonical.SplitCliffordSuperGradeColimit
open InfoGeometry.Canonical.SplitClifford55PositiveGrassmannianMatrixBridge
open InfoGeometry.Clifford.Cl55PositiveGrassmannianSplitBridge
open InfoGeometry.Canonical.SplitClifford55PositiveGrassmannianColimitBridge
open InfoGeometry.Canonical.EinsteinCartanFisherOnsagerMaurerCartanColimitBridge
open InfoGeometry.Canonical.CliffordTowerSpectralPermanenceSkeletonBridge

/-! ## Section 1: Affine–Projective Plücker Chart ↔ `Cl(1,1)` Tensor Tower & Retraction -/

section PluckerChartTensorTower

/-- Map a normalized Klein–Plücker point `(kleinQ P = 0 ∧ P.p23 = 1)` into stage `1` of the
`Cl(1,1)` real matrix tower `MatStage 1`. -/
def pluckerChartToMatStage1
    (P : {P : Plucker6 ℝ // kleinQ P = 0 ∧ P.p23 = 1}) : MatStage 1 :=
  (matEquivFinPowTwo 1).symm (normalizedGraphEquiv.symm P)

/-- Map a stage-1 `Cl(1,1)` matrix back to the normalized Klein–Plücker chart. -/
def matStage1ToPluckerChart (A : MatStage 1) :
    {P : Plucker6 ℝ // kleinQ P = 0 ∧ P.p23 = 1} :=
  normalizedGraphEquiv (matEquivFinPowTwo 1 A)

@[simp]
theorem matStage1ToPluckerChart_pluckerChartToMatStage1
    (P : {P : Plucker6 ℝ // kleinQ P = 0 ∧ P.p23 = 1}) :
    matStage1ToPluckerChart (pluckerChartToMatStage1 P) = P := by
  dsimp [matStage1ToPluckerChart, pluckerChartToMatStage1]
  rw [AlgEquiv.apply_symm_apply, Equiv.apply_symm_apply]

@[simp]
theorem pluckerChartToMatStage1_matStage1ToPluckerChart (A : MatStage 1) :
    pluckerChartToMatStage1 (matStage1ToPluckerChart A) = A := by
  dsimp [matStage1ToPluckerChart, pluckerChartToMatStage1]
  rw [Equiv.symm_apply_apply, AlgEquiv.symm_apply_apply]

/-- Pushing an affine Klein–Plücker chart operator up one `Cl(1,1)` tensor stage squares its
characteristic polynomial determinant while retaining its eigenvalue set. -/
theorem pluckerChart_stageEmbed_charpoly_det_sq (r : ℝ)
    (P : {P : Plucker6 ℝ // kleinQ P = 0 ∧ P.p23 = 1}) :
    Matrix.det (r • (1 : MatStage 2) - matStageEmbed 1 (pluckerChartToMatStage1 P)) =
      (Matrix.det (r • (1 : MatStage 1) - pluckerChartToMatStage1 P)) ^ (2 : ℕ) :=
  matStageEmbed_charpoly_det_sq 1 r (pluckerChartToMatStage1 P)

/-- Pushing an affine Klein–Plücker chart operator up the `Cl(1,1)` tensor tower preserves all
normalized spectral trace moments `2⁻ⁿ Tr(Xᵏ)`. -/
theorem pluckerChart_stageEmbed_normalizedTrace_pow (k : ℕ)
    (P : {P : Plucker6 ℝ // kleinQ P = 0 ∧ P.p23 = 1}) :
    normalizedTrace 2 ((stageEmbed 1 (pluckerChartToMatStage1 P)) ^ k) =
      normalizedTrace 1 ((pluckerChartToMatStage1 P) ^ k) :=
  normalizedTrace_stageEmbed_pow 1 k (pluckerChartToMatStage1 P)

/-- Coarse-graining a lifted Klein–Plücker chart operator back down via conditional expectation
`stageRestrict 1` recovers the exact normalized Klein quadric point `P`. -/
theorem pluckerChart_skeleton_retract
    (P : {P : Plucker6 ℝ // kleinQ P = 0 ∧ P.p23 = 1}) :
    matStage1ToPluckerChart (stageRestrict 1 (stageEmbed 1 (pluckerChartToMatStage1 P))) = P := by
  rw [stageRestrict_stageEmbed, matStage1ToPluckerChart_pluckerChartToMatStage1]

end PluckerChartTensorTower

/-! ## Section 2: SuperGrassmannian Para-Projectors on `SplitCliffordInfinity` -/

section SuperGrassmannianColimitProjectors

/-- The lifted grade involution on `SplitCliffordInfinity` viewed as an `ℝ`-linear map. -/
def splitCliffordInfInvoluteLin : SplitCliffordInfinity →ₗ[ℝ] SplitCliffordInfinity :=
  splitCliffordInfinityInvolute.toLinearMap

@[simp]
theorem splitCliffordInfInvoluteLin_apply (x : SplitCliffordInfinity) :
    splitCliffordInfInvoluteLin x = splitCliffordInfinityInvolute x := rfl

/-- SuperGrassmannian positive para-projector `P₊` on `SplitCliffordInfinity` is idempotent. -/
theorem splitCliffordInf_paraProjectorPlus_idempotent (x : SplitCliffordInfinity) :
    paraProjectorPlus splitCliffordInfInvoluteLin
        (paraProjectorPlus splitCliffordInfInvoluteLin x) =
      paraProjectorPlus splitCliffordInfInvoluteLin x :=
  paraProjectorPlus_idempotent splitCliffordInfInvoluteLin splitCliffordInfinityInvolute_involutive x

/-- SuperGrassmannian negative para-projector `P₋` on `SplitCliffordInfinity` is idempotent. -/
theorem splitCliffordInf_paraProjectorMinus_idempotent (x : SplitCliffordInfinity) :
    paraProjectorMinus splitCliffordInfInvoluteLin
        (paraProjectorMinus splitCliffordInfInvoluteLin x) =
      paraProjectorMinus splitCliffordInfInvoluteLin x :=
  paraProjectorMinus_idempotent splitCliffordInfInvoluteLin splitCliffordInfinityInvolute_involutive x

/-- Every positive `Gr(2,4)` chart blade pushed into `SplitCliffordInfinity` lies in the
SuperGrassmannian `primalSheet`, satisfies `P₊ b = b`, and is annihilated by `P₋`. -/
theorem positiveGrassmannianBlade_mem_primalSheet (C : Matrix (Fin 2) (Fin 4) ℝ) :
    let b : SplitCliffordInfinity :=
      DirectLimit.Algebra.of SplitClNNAlg (fun i j hij => splitCliffordMap i j hij) 5
        (positiveGrassmannianBladeSplitImage C)
    b ∈ primalSheet splitCliffordInfInvoluteLin ∧
    paraProjectorPlus splitCliffordInfInvoluteLin b = b ∧
    paraProjectorMinus splitCliffordInfInvoluteLin b = 0 := by
  intro b
  have hfix : splitCliffordInfInvoluteLin b = b := by
    change splitCliffordInfinityInvolute b = b
    exact (positiveGrassmannianBlade_colimit_superGrade_zero_fixed C).2
  have hmem : b ∈ primalSheet splitCliffordInfInvoluteLin := by
    rw [primalSheet, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, hfix, sub_self]
  have hplus : paraProjectorPlus splitCliffordInfInvoluteLin b = b :=
    (mem_primalSheet_iff splitCliffordInfInvoluteLin splitCliffordInfinityInvolute_involutive b).mp hmem
  have hminus : paraProjectorMinus splitCliffordInfInvoluteLin b = 0 := by
    have hsum := paraProjectors_sum_id splitCliffordInfInvoluteLin b
    rw [hplus] at hsum
    calc
      paraProjectorMinus splitCliffordInfInvoluteLin b =
          (b + paraProjectorMinus splitCliffordInfInvoluteLin b) - b := by abel
      _ = b - b := by rw [hsum]
      _ = 0 := sub_self b
  exact ⟨hmem, hplus, hminus⟩

end SuperGrassmannianColimitProjectors

/-! ## Section 3: Exterior-Power Plücker Tower Inductive Colimit Transport -/

section ExteriorPluckerColimit

/-- Iterated frame transition along an `ExteriorPluckerTower.TowerDatum`. -/
def iterFrame {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (D : TowerDatum R V) (n : ℕ) : (m : ℕ) → Frame V n → Frame V (n + m)
  | 0 => id
  | m + 1 => fun v => D.frameTransition (n + m) (iterFrame D n m v)

/-- Compatibility between `linSeq` on exterior powers and iterated frame transitions `iterFrame`. -/
theorem linSeq_pluckerEmbedding {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (D : TowerDatum R V) (n : ℕ) :
    ∀ m (v : Frame V n),
      linSeq (fun s => (Multivector R V s : Type _)) D.transition n m
          (pluckerEmbedding R V n v) =
        pluckerEmbedding R V (n + m) (iterFrame D n m v)
  | 0, v => by simp [linSeq, iterFrame]
  | m + 1, v => by
      change D.transition (n + m)
          (linSeq (fun s => (Multivector R V s : Type _)) D.transition n m
            (pluckerEmbedding R V n v)) =
        pluckerEmbedding R V (n + (m + 1)) (D.frameTransition (n + m) (iterFrame D n m v))
      rw [linSeq_pluckerEmbedding D n m v, D.transition_compatible (n + m)]
      rfl

/-- Inductive colimit invariance of Plücker embeddings along any compatible exterior-power
tower cocone `psi : ∀ k, Multivector R V k →ₗ[R] W_inf`. -/
theorem colimit_tower_pluckerEmbedding_compat {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (D : TowerDatum R V)
    (W_inf : Type*) [AddCommGroup W_inf] [Module R W_inf]
    (psi : ∀ k, Multivector R V k →ₗ[R] W_inf)
    (psi_comm : ∀ k, (psi (k + 1)).comp (D.transition k) = psi k)
    (n m : ℕ) (v : Frame V n) :
    psi (n + m) (pluckerEmbedding R V (n + m) (iterFrame D n m v)) =
      psi n (pluckerEmbedding R V n v) := by
  rw [← linSeq_pluckerEmbedding D n m v]
  exact congrArg (fun f => f (pluckerEmbedding R V n v))
    (psi_comp_linSeq (fun s => (Multivector R V s : Type _)) D.transition W_inf psi psi_comm n m)

end ExteriorPluckerColimit

/-! ## Section 4: Master SuperGrassmannian–Plücker–Affine Colimit Synthesis -/

section MasterSynthesis

/-- Carrier-matched noncommutativity witness on `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem mat2_noncommutative :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A :=
  mat2_real_noncomm_witness

/-- **Master Synthesis: SuperGrassmannian, Plücker Quadric, Pin(5,5) Affine Chart & Colimits**
Combines:
1. Normalized Klein–Plücker chart characteristic determinant squaring, normalized trace moment
   preservation, and exact conditional-expectation skeleton retraction (`pluckerChart_skeleton_retract`);
2. Pin(5,5) infinity-stabilizer preservation of the affine `chartCoordinate55`;
3. SuperGrassmannian para-projector idempotence and positive `Gr(2,4)` colimit blade containment
   in `primalSheet` (`P₊ b = b`, `P₋ b = 0`);
4. Exterior-power Plücker tower inductive colimit invariance;
5. Carrier-matched noncommutativity witnesses (`MatStage 1`, `Matrix (Fin 2) (Fin 2) ℝ`). -/
theorem superGrassmannian_plucker_affine_colimit_synthesis
    (r : ℝ) (k : ℕ) (P : {P : Plucker6 ℝ // kleinQ P = 0 ∧ P.p23 = 1})
    (g : pinInfinityStabilizer) (v55 : V55)
    (C : Matrix (Fin 2) (Fin 4) ℝ)
    {R_ext V_ext : Type*} [CommRing R_ext] [AddCommGroup V_ext] [Module R_ext V_ext]
    (D : TowerDatum R_ext V_ext)
    (W_inf : Type*) [AddCommGroup W_inf] [Module R_ext W_inf]
    (psi : ∀ s, Multivector R_ext V_ext s →ₗ[R_ext] W_inf)
    (psi_comm : ∀ s, (psi (s + 1)).comp (D.transition s) = psi s)
    (n_ext m_ext : ℕ) (frame : Frame V_ext n_ext) :
    (Matrix.det (r • (1 : MatStage 2) - matStageEmbed 1 (pluckerChartToMatStage1 P)) =
        (Matrix.det (r • (1 : MatStage 1) - pluckerChartToMatStage1 P)) ^ (2 : ℕ) ∧
      normalizedTrace 2 ((stageEmbed 1 (pluckerChartToMatStage1 P)) ^ k) =
        normalizedTrace 1 ((pluckerChartToMatStage1 P) ^ k) ∧
      matStage1ToPluckerChart (stageRestrict 1 (stageEmbed 1 (pluckerChartToMatStage1 P))) = P) ∧
    (chartCoordinate55 (pinNativeOrthogonalAction g.1 v55) = chartCoordinate55 v55) ∧
    (let b : SplitCliffordInfinity :=
      DirectLimit.Algebra.of SplitClNNAlg (fun i j hij => splitCliffordMap i j hij) 5
        (positiveGrassmannianBladeSplitImage C);
      b ∈ primalSheet splitCliffordInfInvoluteLin ∧
      paraProjectorPlus splitCliffordInfInvoluteLin b = b ∧
      paraProjectorMinus splitCliffordInfInvoluteLin b = 0) ∧
    (psi (n_ext + m_ext) (pluckerEmbedding R_ext V_ext (n_ext + m_ext)
        (iterFrame D n_ext m_ext frame)) =
      psi n_ext (pluckerEmbedding R_ext V_ext n_ext frame)) ∧
    ((∃ A B : MatStage 1, A * B ≠ B * A) ∧
      (∃ X Y : Matrix (Fin 2) (Fin 2) ℝ, X * Y ≠ Y * X)) := by
  refine ⟨⟨pluckerChart_stageEmbed_charpoly_det_sq r P,
      pluckerChart_stageEmbed_normalizedTrace_pow k P,
      pluckerChart_skeleton_retract P⟩,
    pinInfinityStabilizer_preserves_chartCoordinate g v55,
    positiveGrassmannianBlade_mem_primalSheet C,
    colimit_tower_pluckerEmbedding_compat D W_inf psi psi_comm n_ext m_ext frame,
    ⟨matStage_one_noncommutative, mat2_noncommutative⟩⟩

end MasterSynthesis

end InfoGeometry.Canonical.SuperGrassmannianPluckerAffineColimitBridge
