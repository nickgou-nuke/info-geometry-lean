/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Core.PeirceCompressionDefect
import InfoGeometry.Canonical.FiniteDimensionalCCRNoGo
import InfoGeometry.Canonical.PolarizedThroatGradedPowerAndPrimonBridge
import InfoGeometry.OperatorAlgebra.PeirceSpine.TripotentParity
import InfoGeometry.Canonical.OperatorErlangenGaloisConnection
import InfoGeometry.Geometry.ParaPotentialPullback
import InfoGeometry.Canonical.SuperGrassmannianManifold
import InfoGeometry.Projective.KleinQuadric
import InfoGeometry.Projective.KleinQuadricMonodromy
import InfoGeometry.Canonical.PeirceNullConeKinematicEmbedding
import InfoGeometry.Architecture.MatrixSymmetricConeFisherRao
import InfoGeometry.Canonical.KhesinMisiolekModinInformationGeometryBridge
import InfoGeometry.Canonical.TriaxialNuclearTripodBridge
import InfoGeometry.Analysis.BipolarCrossRatioLog
import InfoGeometry.Canonical.LoxodromicHorizonThreeProjectorFlow
import InfoGeometry.Algebra.FourthRootClockShift
import InfoGeometry.Algebra.FourthRootPeirceProjectors
import InfoGeometry.Quantum.ChiralRelativeModularBerezinianBridge
import InfoGeometry.Algebra.IwasawaCyclotomics
import InfoGeometry.Algebra.MoebiusTraceInvariant
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Formal statements and carriers

This file contains separate families of Lean propositions. The carrier and
hypotheses of each theorem are given by its declaration; names and source
equation references add no assumptions or conclusions.

1. For real algebras and endomorphism algebras: identities for a tripotent `T`
   and the elements `1 - T * T`, `T * T`, and complementary compressions; a
   finite-dimensional range obstruction for a nonzero scalar commutator; and
   an implication between stabilizer subgroups.
2. For a normed real vector space `E`: bilinear forms on `E × E`, linear maps,
   and eigenspaces. For `Matrix (Fin 2) (Fin 2) ℝ`: a coordinate map into
   `Plucker6 ℝ`, a determinant identity, and a metric equality on the `Fin 2`
   screen-shape carrier.
3. For real parameters and complex exponentials: identities for
   `λ = (1 + exp η)⁻¹`, the set `{z : ℂ | z ≠ 0 ∧ z ≠ 1}`, `2 * λ - 1`,
   `4 * exp η / (1 + exp η)^2`, and the declared logarithmic phase.
4. For real functions on compact intervals: interval integrals and continuity;
   for sequences in `ℂ` and `ℝ`: summability; and for ordered algebras with
   continuous functional calculus: conditional order estimates corresponding
   to equations (5.21a–d). `source_5_21ab_to_5_21c` derives the square-root
   estimate when the density is globally positive and invertible, commutes
   with the area element, and the stated square-root CFC is available.
   `source_5_21d_area_order_bound` derives the area estimate when the
   square-root estimate is supplied directly, and
   `source_5_21ab_to_5_21d` composes the two estimates under its global clock
   cutoff. On a real inner-product space, `projected_quadratic_form_area_bound_of_squared_focusing`
   proves the corresponding quadratic-form bound on the range of an invariant
   idempotent self-adjoint linear map; its assumptions are restricted to that
   range and its conclusion is the form of `P A P`. The newer
   `projected_area_bound_of_root_clock_lower_bound` derives that conclusion
   from the unsquared root/clock comparison on the same range. `Algebra.smul_def`
   identifies the algebra-map scalar multiplication in the first estimate
   with the module action used by the second.
5. For concrete `4 × 4` matrices over `ℝ` and `ℂ`: polynomial identities and
   coordinate equalities. On `Fin 4 → ℝ`, the fixed vectors of the transverse
   projector `P0`, the kernel of the boost action `K3`, and the simultaneous
   kernel of `P1` and `P2` have the same coordinate description. A coordinate
   embedding intertwines the transverse spin action `J3` with the four-cycle
   shift and places its image in the `−1` eigenspace of the shift square. This
   is a finite-dimensional matrix
   intertwiner; it does not identify the publication's continuous canonical
   corner variables with this finite clock/shift representation. For
   `Matrix (Fin 2) (Fin 2) ℝ`: trace and determinant identities.
6. For real corner-variation coordinates: the average/relative decomposition
   corresponding to source equations (3.63)–(3.64), and the equality of linear
   functionals on the `(δλ, δγ)` tangent carrier corresponding to Eq. (A.28).
   These are finite real variation identities; they do not formalize the
   field-theoretic surface integral or its symplectic phase space.

These statements formalize only claims on their declared carriers. They do not
assert a completion, unbounded operator, quotient representation, or limit
unless such an object occurs in a theorem type.
-/

noncomputable section

namespace InfoGeometry.Canonical.NullConeP0HorizonIntertwiningBridge

/-! ## Section 1: Tripotent compression, commutators, and stabilizers -/

section TripotentP0Horizon

open InfoGeometry.Core.PeirceCompressionDefect
open InfoGeometry.Physics.Algebra
open InfoGeometry.OperatorAlgebra.PeirceSpine

section RingAlgebra

variable {A : Type*} [Ring A] [Algebra ℝ A]

/-- For any tripotent `T` (`T * T * T = T`), the complementary excursion
through `1 - P₀` splits cleanly across the `P₊` and `P₋` sheets. -/
theorem projZero_excursion_sheet_split {T : A} (x y : A) :
    projZero T * x * (1 - projZero T) * y * projZero T =
      projZero T * x * projPos T * y * projZero T +
        projZero T * x * projNeg T * y * projZero T := by
  rw [one_sub_projZero_eq_projPos_add_projNeg]
  noncomm_ring

/-- The exact failure of an idempotent compression to preserve the commutator.
This is the commutator analogue of `compression_mul_defect`. -/
lemma compression_commutator_defect (p x y : A) (hp : p * p = p) :
    (p * x * p) * (p * y * p) - (p * y * p) * (p * x * p) =
      p * (x * y - y * x) * p - p * x * (1 - p) * y * p + p * y * (1 - p) * x * p := by
  have h1 : (p * x * p) * (p * y * p) = p * (x * y) * p - p * x * (1 - p) * y * p := by
    have h1₁ : p * (x * y) * p - (p * x * p) * (p * y * p) = p * x * (1 - p) * y * p := by
      apply compression_mul_defect p x y hp
    have h1₂ : (p * x * p) * (p * y * p) = p * (x * y) * p - p * x * (1 - p) * y * p := by
      rw [← h1₁]
      noncomm_ring
    exact h1₂
  have h2 : (p * y * p) * (p * x * p) = p * (y * x) * p - p * y * (1 - p) * x * p := by
    have h2₁ : p * (y * x) * p - (p * y * p) * (p * x * p) = p * y * (1 - p) * x * p := by
      apply compression_mul_defect p y x hp
    have h2₂ : (p * y * p) * (p * x * p) = p * (y * x) * p - p * y * (1 - p) * x * p := by
      rw [← h2₁]
      noncomm_ring
    exact h2₂
  calc
    (p * x * p) * (p * y * p) - (p * y * p) * (p * x * p)
      = (p * (x * y) * p - p * x * (1 - p) * y * p) - (p * (y * x) * p - p * y * (1 - p) * x * p) := by
        rw [h1, h2]
      _ = p * (x * y) * p - p * x * (1 - p) * y * p - p * (y * x) * p + p * y * (1 - p) * x * p := by
        noncomm_ring
      _ = p * (x * y - y * x) * p - p * x * (1 - p) * y * p + p * y * (1 - p) * x * p := by
        noncomm_ring

/-- The `P₀`-compressed commutator retains the ambient commutator up to the
difference of the ordered `P₊`/`P₋` sheet excursions. -/
theorem projZero_compressed_commutator_sheet_split
    {T : A} (hT : T * T * T = T) (x y : A) :
    (projZero T * x * projZero T) * (projZero T * y * projZero T) -
        (projZero T * y * projZero T) * (projZero T * x * projZero T) =
      projZero T * (x * y - y * x) * projZero T -
        (projZero T * x * projPos T * y * projZero T +
          projZero T * x * projNeg T * y * projZero T) +
        (projZero T * y * projPos T * x * projZero T +
          projZero T * y * projNeg T * x * projZero T) := by
  have hp : projZero T * projZero T = projZero T := projZero_idempotent hT
  have hdef := compression_commutator_defect (projZero T) x y hp
  rw [projZero_excursion_sheet_split x y,
    projZero_excursion_sheet_split y x] at hdef
  rw [hdef]

/-- The square-compression defect of `P₀` equals the negative left `P₀` corner
of the squared throat-crossing commutator `[P₀, x]^2`. -/
theorem projZero_square_defect_eq_neg_throat_return
    {T : A} (hT : T * T * T = T) (x : A) :
    projZero T * (x * x) * projZero T -
        (projZero T * x * projZero T) * (projZero T * x * projZero T) =
      -(projZero T * PolarizedThroatBridge.ringComm (projZero T) x ^ 2 *
        projZero T) := by
  have hp : projZero T * projZero T = projZero T := projZero_idempotent hT
  rw [compression_mul_defect (projZero T) x x hp,
    PolarizedThroatBridge.ringComm_sq_left_corner hp x]
  simp only [PolarizedThroatBridge.rightPolarization, neg_neg]

/-- Squaring the sum of the two odd five-grade components `(Π₋₁ + Π₁)(x)` and
compressing back into `P₀` reproduces the exact excursion `P₀ x (1 - P₀) x P₀`. -/
theorem projZero_oddGrade_sq_corner_eq_excursion
    {T : A} (hT : T * T * T = T) (x : A) :
    projZero T *
        ((gradeNegOneProjector T x + gradePosOneProjector T x) *
          (gradeNegOneProjector T x + gradePosOneProjector T x)) *
        projZero T =
      projZero T * x * (1 - projZero T) * x * projZero T := by
  have hp : projZero T * projZero T = projZero T := projZero_idempotent hT
  rw [← oddGrade_projZero]
  simp only [oddGrade]
  have hL : ∀ z : A, projZero T * (projZero T * z) = projZero T * z :=
    fun z => by rw [← mul_assoc, hp]
  have hR : ∀ z : A, z * projZero T * projZero T = z * projZero T :=
    fun z => by rw [mul_assoc, hp]
  noncomm_ring [hp, hL, hR]

end RingAlgebra

section RangeEndomorphism

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Realization of a `P₀`-compressed endomorphism on the genuine range
`LinearMap.range (projZero T)` (ambient `E` may be infinite-dimensional). -/
def projZeroRangeEnd (T X : Module.End ℝ E) :
    Module.End ℝ (LinearMap.range (projZero T)) :=
  (projZero T).rangeRestrict.comp (X.comp (projZero T).range.subtype)

@[simp] theorem coe_projZeroRangeEnd_apply
    (T X : Module.End ℝ E) (v : LinearMap.range (projZero T)) :
    ((projZeroRangeEnd T X v : LinearMap.range (projZero T)) : E) =
      projZero T (X (v : E)) := rfl

private theorem projZero_apply_apply
    {T : Module.End ℝ E} (hT : T * T * T = T) (v : E) :
    projZero T (projZero T v) = projZero T v := by
  simpa only [Module.End.mul_apply] using
    congrArg (fun S : Module.End ℝ E => S v) (projZero_idempotent hT)

private theorem projZero_apply_range
    {T : Module.End ℝ E} (hT : T * T * T = T)
    (v : LinearMap.range (projZero T)) :
    projZero T (v : E) = (v : E) := by
  obtain ⟨_, w, rfl⟩ := v
  exact projZero_apply_apply hT w

private theorem nontrivial_range_projZero_of_ne_zero
    {T : Module.End ℝ E} (hP0 : projZero T ≠ 0) :
    Nontrivial (LinearMap.range (projZero T)) := by
  have hex : ∃ v : E, projZero T v ≠ 0 := by
    by_contra! h
    apply hP0
    ext v
    exact h v
  obtain ⟨v, hv⟩ := hex
  refine ⟨⟨⟨projZero T v, ⟨v, rfl⟩⟩, 0, ?_⟩⟩
  intro h
  exact hv (congrArg Subtype.val h)

/-- If the ambient commutator is a nonzero scalar multiple of `1`, no nonzero
finite-rank tripotent horizon projector `P₀` can have equal forward and reverse
`P₊`/`P₋` sheet excursions. The ambient space `E` is not assumed finite-dimensional. -/
theorem projZero_ccr_sheet_excursions_ne
    (T X Y : Module.End ℝ E) [FiniteDimensional ℝ (LinearMap.range (projZero T))]
    (hT : T * T * T = T) (hP0ne : projZero T ≠ 0)
    (c : ℝ) (hc : c ≠ 0)
    (hCCR : X * Y - Y * X = c • (1 : Module.End ℝ E)) :
    projZero T * X * projPos T * Y * projZero T +
        projZero T * X * projNeg T * Y * projZero T ≠
      projZero T * Y * projPos T * X * projZero T +
        projZero T * Y * projNeg T * X * projZero T := by
  let : Nontrivial (LinearMap.range (projZero T)) :=
    nontrivial_range_projZero_of_ne_zero hP0ne
  intro heq
  have hp : projZero T * projZero T = projZero T := projZero_idempotent hT
  have hcorner :
      (projZero T * X * projZero T) * (projZero T * Y * projZero T) -
          (projZero T * Y * projZero T) * (projZero T * X * projZero T) =
        c • projZero T := by
    rw [projZero_compressed_commutator_sheet_split hT X Y, heq, hCCR]
    simp only [mul_smul_comm, mul_one, smul_mul_assoc, hp]
    abel
  have hrange :
      projZeroRangeEnd T X * projZeroRangeEnd T Y -
          projZeroRangeEnd T Y * projZeroRangeEnd T X =
        c • (1 : Module.End ℝ (LinearMap.range (projZero T))) := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    have hv := congrArg (fun S : Module.End ℝ E => S (v : E)) hcorner
    change projZero T (X (projZero T (Y (v : E)))) -
        projZero T (Y (projZero T (X (v : E)))) = c • (v : E)
    simpa only [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      projZero_apply_apply hT, projZero_apply_range hT] using hv
  exact FiniteDimensionalCCRNoGo.commutator_ne_scalar_smul_one
    (projZeroRangeEnd T X) (projZeroRangeEnd T Y) c hc hrange

/-- Corollary: all four individual `P₊`/`P₋` sheet excursions cannot vanish
simultaneously under a nonzero ambient CCR and nonzero finite-rank `P₀`. -/
theorem projZero_ccr_not_all_sheet_excursions_zero
    (T X Y : Module.End ℝ E) [FiniteDimensional ℝ (LinearMap.range (projZero T))]
    (hT : T * T * T = T) (hP0ne : projZero T ≠ 0)
    (c : ℝ) (hc : c ≠ 0)
    (hCCR : X * Y - Y * X = c • (1 : Module.End ℝ E)) :
    ¬ (projZero T * X * projPos T * Y * projZero T = 0 ∧
       projZero T * X * projNeg T * Y * projZero T = 0 ∧
       projZero T * Y * projPos T * X * projZero T = 0 ∧
       projZero T * Y * projNeg T * X * projZero T = 0) := by
  rintro ⟨h1, h2, h3, h4⟩
  apply projZero_ccr_sheet_excursions_ne T X Y hT hP0ne c hc hCCR
  rw [h1, h2, h3, h4]

end RangeEndomorphism

section ErlangenGalois

open InfoGeometry.Canonical.OperatorErlangenFixedPoints

/-- Any group element in the Erlangen stabilizer of `T` automatically fixes
its tripotent zero-mode horizon projector `P₀ = 1 - T * T`. -/
theorem fixingSubgroup_singleton_le_fixingSubgroup_projZero
    {G A : Type*} [Group G] [Ring A] [Algebra ℝ A] [MulSemiringAction G A]
    (T : A) :
    fixingSubgroup (G := G) ({T} : Set A) ≤
      fixingSubgroup (G := G) ({projZero T} : Set A) := by
  intro g hg a ha
  rcases Set.mem_singleton_iff.mp ha with rfl
  have hgT : g • T = T := hg T (Set.mem_singleton T)
  unfold projZero
  rw [smul_sub, smul_one, smul_mul', hgT]

end ErlangenGalois

end TripotentP0Horizon

/-! ## Section 2: Bilinear forms, Plücker coordinates, and metric identities -/

section ParaKahlerAndPlucker

open InfoGeometry.Geometry.ParaPotentialPullback
open InfoGeometry.Canonical.SuperGrassmannianManifold
open InfoGeometry.Projective.KleinQuadric

section ParaKahlerInstantiation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Bilinear `LinearMap` packaging of `ParaPotentialPullback.mixedMetric`. -/
def mixedMetricBilin (H : E →L[ℝ] E →L[ℝ] ℝ) :
    (E × E) →ₗ[ℝ] (E × E) →ₗ[ℝ] ℝ where
  toFun U :=
    { toFun := fun V => mixedMetric H U V
      map_add' := fun V W => by
        simp [mixedMetric, map_add]
        abel
      map_smul' := fun r V => by
        simp [mixedMetric, map_smul, smul_eq_mul]
        ring }
  map_add' U W := by
    ext V
    · change mixedMetric H (U + W) (V, 0) = mixedMetric H U (V, 0) + mixedMetric H W (V, 0)
      simp [mixedMetric, map_add]
    · change mixedMetric H (U + W) (0, V) = mixedMetric H U (0, V) + mixedMetric H W (0, V)
      simp [mixedMetric, map_add]
  map_smul' r U := by
    ext V
    · change mixedMetric H (r • U) (V, 0) = r * mixedMetric H U (V, 0)
      simp [mixedMetric, map_smul, smul_eq_mul]
    · change mixedMetric H (r • U) (0, V) = r * mixedMetric H U (0, V)
      simp [mixedMetric, map_smul, smul_eq_mul]

/-- Bilinear `LinearMap` packaging of `ParaPotentialPullback.mixedOmega`. -/
def mixedOmegaBilin (H : E →L[ℝ] E →L[ℝ] ℝ) :
    (E × E) →ₗ[ℝ] (E × E) →ₗ[ℝ] ℝ where
  toFun U :=
    { toFun := fun V => mixedOmega H U V
      map_add' := fun V W => by
        simp [mixedOmega, map_add]
        abel
      map_smul' := fun r V => by
        simp [mixedOmega, map_smul, smul_eq_mul]
        ring }
  map_add' U W := by
    ext V
    · change mixedOmega H (U + W) (V, 0) = mixedOmega H U (V, 0) + mixedOmega H W (V, 0)
      simp [mixedOmega, map_add]
      abel
    · change mixedOmega H (U + W) (0, V) = mixedOmega H U (0, V) + mixedOmega H W (0, V)
      simp [mixedOmega, map_add]
  map_smul' r U := by
    ext V
    · change mixedOmega H (r • U) (V, 0) = r * mixedOmega H U (V, 0)
      simp [mixedOmega, map_smul, smul_eq_mul]
    · change mixedOmega H (r • U) (0, V) = r * mixedOmega H U (0, V)
      simp [mixedOmega, map_smul, smul_eq_mul]

/-- Sign involution `K(u, v) = (-u, v)` matching `SuperGrassmannianManifold`'s
compatibility sign `g(v, w) = ω(v, K w)` for `mixedMetric`/`mixedOmega`. -/
def paraSignInvolution : (E × E) →ₗ[ℝ] (E × E) where
  toFun U := (-U.1, U.2)
  map_add' U V := by
    ext
    · change -(U.1 + V.1) = -U.1 + -V.1
      abel
    · rfl
  map_smul' r U := by ext <;> simp

@[simp] theorem paraSignInvolution_apply (U : E × E) :
    paraSignInvolution U = (-U.1, U.2) := rfl

theorem paraSignInvolution_isParaComplex :
    ParaComplexStructure (paraSignInvolution (E := E)) :=
  ⟨fun U => by ext <;> simp⟩

/-- Every continuous bilinear map `H` equips `E × E` with an exact algebraic
`SuperGrassmannianManifold.ParaKahlerStructure`. -/
theorem paraPotential_paraKahlerStructure (H : E →L[ℝ] E →L[ℝ] ℝ) :
    ParaKahlerStructure (mixedMetricBilin H) (mixedOmegaBilin H)
      (paraSignInvolution (E := E)) where
  g_symm U V := mixedMetric_symmetric H U V
  omega_skew U V := mixedOmega_skew H U V
  compatibility U V := by
    change mixedMetric H U V = mixedOmega H U (-V.1, V.2)
    simp [mixedMetric, mixedOmega]
  omega_anti_inv U V := by
    change mixedOmega H (-U.1, U.2) (-V.1, V.2) = -mixedOmega H U V
    simp [mixedOmega]
    ring

/-- The `+1` Lagrangian sheet of `paraSignInvolution` is `{0} × E`. -/
theorem inTPlus_paraSignInvolution_iff (U : E × E) :
    InTPlus (paraSignInvolution (E := E)) U ↔ U.1 = 0 := by
  unfold InTPlus
  rw [paraSignInvolution_apply, Prod.ext_iff]
  constructor
  · intro ⟨h1, _⟩
    have h2 : U.1 + U.1 = 0 := by
      calc
        U.1 + U.1 = (-U.1) + U.1 := congrArg (· + U.1) h1.symm
        _ = 0 := neg_add_cancel U.1
    have hsm : (2 : ℝ) • U.1 = 0 := by simpa [two_smul] using h2
    exact (smul_eq_zero.mp hsm).resolve_left (by norm_num)
  · intro h
    exact ⟨by simp [h], rfl⟩

/-- The `-1` Lagrangian sheet of `paraSignInvolution` is `E × {0}`. -/
theorem inTMinus_paraSignInvolution_iff (U : E × E) :
    InTMinus (paraSignInvolution (E := E)) U ↔ U.2 = 0 := by
  unfold InTMinus
  rw [paraSignInvolution_apply, Prod.ext_iff]
  constructor
  · intro ⟨_, h2⟩
    change U.2 = -U.2 at h2
    have hsum : U.2 + U.2 = 0 := by
      calc
        U.2 + U.2 = (-U.2) + U.2 := congrArg (· + U.2) h2
        _ = 0 := neg_add_cancel U.2
    have hsm : (2 : ℝ) • U.2 = 0 := by simpa [two_smul] using hsum
    exact (smul_eq_zero.mp hsm).resolve_left (by norm_num)
  · intro h
    exact ⟨rfl, by simp [h]⟩

end ParaKahlerInstantiation

section PluckerKleinPeirce

/-- Embed a `2 × 2` real matrix into `Plucker6 ℝ` along the `(p01, p02, p13, p23)`
sector so the Klein quadric form equals the matrix determinant. -/
def mat2ToPlucker6 (M : Matrix (Fin 2) (Fin 2) ℝ) : Plucker6 ℝ where
  p01 := M 0 0
  p02 := M 0 1
  p03 := 0
  p12 := 0
  p13 := M 1 0
  p23 := M 1 1

theorem kleinQ_mat2ToPlucker6 (M : Matrix (Fin 2) (Fin 2) ℝ) :
    Plucker6.kleinQ (mat2ToPlucker6 M) = M.det := by
  rw [Matrix.det_fin_two]
  simp [Plucker6.kleinQ, mat2ToPlucker6]

theorem kleinQ_mat2ToPlucker6_eq_channelQuadratic (M : Matrix (Fin 2) (Fin 2) ℝ) :
    Plucker6.kleinQ (mat2ToPlucker6 M) =
      InfoGeometry.Canonical.channelQuadratic
        (InfoGeometry.Canonical.channelCoordinates M) := by
  rw [kleinQ_mat2ToPlucker6, ← InfoGeometry.Canonical.embedRealSplit_quadratic_transport]
  simp [InfoGeometry.Canonical.splitQuadratic,
    InfoGeometry.Canonical.embedRealSplit, Matrix.det_fin_two]

theorem isKlein_mat2ToPlucker6_iff_mem_peirceNullCone
    (M : Matrix (Fin 2) (Fin 2) ℝ) :
    Plucker6.IsKlein (mat2ToPlucker6 M) ↔
      InfoGeometry.Canonical.channelCoordinates M ∈
        InfoGeometry.Canonical.peirceNullCone := by
  unfold Plucker6.IsKlein InfoGeometry.Canonical.peirceNullCone
  rw [kleinQ_mat2ToPlucker6_eq_channelQuadratic]
  rfl

/-- The unit-determinant upper-half-plane screen shape chart `Q(x, y)`. -/
def screenShape (p : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![p.2⁻¹, p.1 * p.2⁻¹;
     p.1 * p.2⁻¹, p.1 ^ 2 * p.2⁻¹ + p.2]

theorem kleinQ_screenShape (p : ℝ × ℝ) (hy : p.2 ≠ 0) :
    Plucker6.kleinQ (mat2ToPlucker6 (screenShape p)) = 1 := by
  rw [kleinQ_mat2ToPlucker6, Matrix.det_fin_two]
  simp [screenShape]
  field_simp [hy]
  ring

/-- Every nonsingular screen shape sits strictly off the Klein quadric (`Q = 1 ≠ 0`). -/
theorem not_isKlein_screenShape (p : ℝ × ℝ) (hy : p.2 ≠ 0) :
    ¬ Plucker6.IsKlein (mat2ToPlucker6 (screenShape p)) := by
  unfold Plucker6.IsKlein
  rw [kleinQ_screenShape p hy]
  exact one_ne_zero

/-- Reconciles KMM's unscaled SPD metric with `MatrixSymmetricCone.fisherRaoMetric`
on `2 × 2` real screen matrices (accounting for the factor `1 / 4` vs `1 / 2`). -/
theorem kmmSPDMetric_eq_two_mul_fisherRaoMetric_screen
    (S_inv X Y : Matrix (Fin 2) (Fin 2) ℝ) :
    InfoGeometry.Canonical.KhesinMisiolekModinBridge.kmmSPDMetric
        S_inv X Y =
      2 * InfoGeometry.Architecture.MatrixSymmetricCone.fisherRaoMetric
        S_inv X Y :=
  InfoGeometry.Canonical.KhesinMisiolekModinBridge.kmmSPDMetric_eq_two_mul_fisherRaoMetric
    S_inv X Y

end PluckerKleinPeirce

end ParaKahlerAndPlucker

/-! ## Section 3: Real parameters and complex cross-ratio identities -/

section PuncturedSphereTripodBoost

open InfoGeometry.Analysis.BipolarCrossRatioLog
open InfoGeometry.Canonical.TriaxialNuclearTripodBridge
open InfoGeometry.Projective.KleinQuadric.DeRhamMonodromy

/-- The cross-ratio parameter on `P¹ \ {0, 1, ∞}` induced by a relative corner boost `η`. -/
def boostCrossRatio (η : ℝ) : ℝ := (1 + Real.exp η)⁻¹

theorem boostCrossRatio_pos (η : ℝ) : 0 < boostCrossRatio η :=
  inv_pos.mpr (by linarith [Real.exp_pos η])

theorem boostCrossRatio_lt_one (η : ℝ) : boostCrossRatio η < 1 := by
  unfold boostCrossRatio
  rw [inv_lt_one_iff₀]
  right
  linarith [Real.exp_pos η]

/-- Complex embedding of `boostCrossRatio η` into `P¹ \ {0, 1, ∞}`. -/
def boostCrossRatioC (η : ℝ) : ℂ := ((boostCrossRatio η : ℝ) : ℂ)

theorem boostCrossRatioC_mem_punctured01 (η : ℝ) :
    boostCrossRatioC η ∈ punctured01 := by
  refine ⟨?_, ?_⟩
  · exact Complex.ofReal_ne_zero.mpr (boostCrossRatio_pos η).ne'
  · intro h
    have h1 : boostCrossRatio η = 1 := Complex.ofReal_inj.mp h
    linarith [boostCrossRatio_lt_one η]

theorem crossRatio01_one_sub_boostCrossRatioC (η : ℝ) :
    crossRatio01 (1 - boostCrossRatioC η) = Complex.exp (η : ℂ) := by
  have hpos : (1 + Real.exp η : ℝ) ≠ 0 := by linarith [Real.exp_pos η]
  have hreal : (1 - boostCrossRatio η) / (1 - (1 - boostCrossRatio η)) = Real.exp η := by
    unfold boostCrossRatio
    field_simp [hpos]
    ring
  change (1 - (boostCrossRatio η : ℂ)) / (1 - (1 - (boostCrossRatio η : ℂ))) =
    Complex.exp (η : ℂ)
  calc
    (1 - (boostCrossRatio η : ℂ)) / (1 - (1 - (boostCrossRatio η : ℂ)))
        = (((1 - boostCrossRatio η) / (1 - (1 - boostCrossRatio η)) : ℝ) : ℂ) := by
          push_cast; rfl
    _ = ((Real.exp η : ℝ) : ℂ) := by rw [hreal]
    _ = Complex.exp (η : ℂ) := by rw [Complex.ofReal_exp]

theorem bipolarEta_one_sub_boostCrossRatioC (η : ℝ) :
    eta (1 - boostCrossRatioC η) = η := by
  rw [(bipolarLog_real_imag (1 - boostCrossRatioC η)).1,
    crossRatio01_one_sub_boostCrossRatioC]
  rw [← Complex.ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos η).le,
    Real.log_exp]

/-- Ray's triaxial asymmetry `κ = 2 λ - 1` at `λ = boostCrossRatio η` equals `-tanh (η / 2)`. -/
theorem boost_asymmetry_eq_neg_tanh (η : ℝ) :
    2 * boostCrossRatio η - 1 = -Real.tanh (η / 2) := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have hexp : Real.exp η = Real.exp (η / 2) * Real.exp (η / 2) := by
    rw [← Real.exp_add, add_halves]
  have hneg : Real.exp (-(η / 2)) = (Real.exp (η / 2))⁻¹ := Real.exp_neg (η / 2)
  have hne : Real.exp (η / 2) ≠ 0 := Real.exp_ne_zero _
  have h1 : 1 + Real.exp (η / 2) * Real.exp (η / 2) ≠ 0 := by
    linarith [mul_pos (Real.exp_pos (η / 2)) (Real.exp_pos (η / 2))]
  have hcosh : (Real.exp (η / 2) + (Real.exp (η / 2))⁻¹) / 2 ≠ 0 := by
    have hpos : 0 < (Real.exp (η / 2))⁻¹ := inv_pos.mpr (Real.exp_pos (η / 2))
    linarith [Real.exp_pos (η / 2)]
  unfold boostCrossRatio
  rw [hexp, hneg]
  field_simp [hne, h1, hcosh]
  ring

/-- Chandrasekaran eq. (5.29) corner-boost ratio `4 e^η / (1 + e^η)²` equals
`4 λ (1 - λ)`, `1 - κ²`, and `1 - tanh²(η / 2)`. -/
theorem chandrasekaran_eq529_identities (η : ℝ) :
    (4 * Real.exp η) / (1 + Real.exp η) ^ 2 =
        4 * boostCrossRatio η * (1 - boostCrossRatio η) ∧
      (4 * Real.exp η) / (1 + Real.exp η) ^ 2 =
        1 - (2 * boostCrossRatio η - 1) ^ 2 ∧
      (4 * Real.exp η) / (1 + Real.exp η) ^ 2 =
        1 - Real.tanh (η / 2) ^ 2 := by
  have hne : 1 + Real.exp η ≠ 0 := by linarith [Real.exp_pos η]
  have h1 : (4 * Real.exp η) / (1 + Real.exp η) ^ 2 =
      4 * boostCrossRatio η * (1 - boostCrossRatio η) := by
    unfold boostCrossRatio
    field_simp [hne]
    ring
  have h2 : 4 * boostCrossRatio η * (1 - boostCrossRatio η) =
      1 - (2 * boostCrossRatio η - 1) ^ 2 := by ring
  have h3 : 1 - (2 * boostCrossRatio η - 1) ^ 2 = 1 - Real.tanh (η / 2) ^ 2 := by
    rw [boost_asymmetry_eq_neg_tanh]
    ring
  exact ⟨h1, h1.trans h2, (h1.trans h2).trans h3⟩

/-- Zero boost `η = 0` corresponds to the maximally triaxial tripod fixed point `λ = 1 / 2`. -/
theorem boostCrossRatio_eq_half_iff_zero (η : ℝ) :
    boostCrossRatio η = 1 / 2 ↔ η = 0 := by
  unfold boostCrossRatio
  have hpos : (1 + Real.exp η : ℝ) ≠ 0 := by linarith [Real.exp_pos η]
  constructor
  · intro h
    have hm : (1 + Real.exp η)⁻¹ = (2 : ℝ)⁻¹ := by simpa [one_div] using h
    have hinv := inv_injective hm
    have hexp : Real.exp η = 1 := by linarith
    exact Real.exp_injective (hexp.trans Real.exp_zero.symm)
  · intro h
    subst h
    norm_num

/-- Reversing the relative corner boost executes the tripod `S₃` involution `λ ↦ 1 - λ`. -/
theorem boost_tripod_s3_reflection (η : ℝ) :
    boostCrossRatio (-η) = 1 - boostCrossRatio η := by
  unfold boostCrossRatio
  rw [Real.exp_neg]
  have he : Real.exp η ≠ 0 := Real.exp_ne_zero η
  have h1 : 1 + Real.exp η ≠ 0 := by linarith [Real.exp_pos η]
  have h2 : 1 + (Real.exp η)⁻¹ ≠ 0 := by
    have : 0 < (Real.exp η)⁻¹ := inv_pos.mpr (Real.exp_pos η)
    linarith
  field_simp [he, h1, h2]
  ring

/-- Adding integer multiples of the logarithmic monodromy phase `2πi n` leaves
the Euclidean continuation `exp(η)` invariant. -/
theorem boost_thermal_period_holonomy (η : ℝ) (n : ℤ) :
    Complex.exp ((η : ℂ) + logarithmicPhase n) = Complex.exp (η : ℂ) := by
  rw [Complex.exp_add, holonomyPhase_is_root_of_unity, mul_one]

end PuncturedSphereTripodBoost

/-! ## Section 4: Interval integrals, summability, and scalar identities -/

section AnalyticAndAsymptoticBridges

open Set MeasureTheory

/-- Weighted focusing integral on `[ε, v]`, matching `NullConeFocusing.focusing`. -/
def tipFocusing (energy : ℝ → ℝ) (ε v : ℝ) : ℝ :=
  (1 / 4 : ℝ) * ∫ s in ε..v, s * energy s

/-- Clock functional on `[ε, 1]`, matching `NullConeFocusing.clock`. -/
def tipClock (energy : ℝ → ℝ) (ε radius : ℝ) : ℝ :=
  radius * ∫ v in ε..1, Real.exp (tipFocusing energy ε v)

/-- Continuity of `energy` on `Icc ε 1` alone (allowing tip singularities at `s = 0`)
already makes `tipFocusing energy ε` continuous on `Icc ε 1`. -/
theorem continuousOn_tipFocusing {energy : ℝ → ℝ} {ε : ℝ}
    (hε1 : ε ≤ 1) (hc : ContinuousOn energy (Icc ε 1)) :
    ContinuousOn (tipFocusing energy ε) (Icc ε 1) := by
  have hmul : ContinuousOn (fun s : ℝ => s * energy s) (uIcc ε 1) := by
    rw [uIcc_of_le hε1]
    exact continuousOn_id.mul hc
  have hint : IntegrableOn (fun s : ℝ => s * energy s) (uIcc ε 1) volume := by
    rw [uIcc_of_le hε1] at hmul ⊢
    exact hmul.integrableOn_Icc
  have hprim : ContinuousOn (fun v : ℝ => ∫ s in ε..v, s * energy s) (uIcc ε 1) :=
    intervalIntegral.continuousOn_primitive_interval hint
  rw [uIcc_of_le hε1] at hprim
  exact continuousOn_const.mul hprim

theorem tipFocusing_nonneg {energy : ℝ → ℝ} {ε v : ℝ}
    (hε : 0 ≤ ε) (hεv : ε ≤ v)
    (he : ∀ s ∈ Icc ε v, 0 ≤ energy s) :
    0 ≤ tipFocusing energy ε v := by
  apply mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)
  apply intervalIntegral.integral_nonneg hεv
  intro s hs
  exact mul_nonneg (hε.trans hs.1) (he s hs)

/-- Tip-singular clock lower bound under `ContinuousOn energy (Icc ε 1)`,
strengthening the global `Continuous` hypothesis. -/
theorem tipClock_lower_bound {energy : ℝ → ℝ} {ε radius : ℝ}
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hr : 0 ≤ radius)
    (hc : ContinuousOn energy (Icc ε 1))
    (he : ∀ s ∈ Icc ε 1, 0 ≤ energy s) :
    radius * (1 - ε) ≤ tipClock energy ε radius := by
  have hcontExp : ContinuousOn (fun v => Real.exp (tipFocusing energy ε v)) (Icc ε 1) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_tipFocusing hε1 hc)
  have hint : IntervalIntegrable (fun v => Real.exp (tipFocusing energy ε v)) volume ε 1 :=
    hcontExp.intervalIntegrable_of_Icc hε1
  have hi : (∫ v in ε..1, (1 : ℝ)) ≤
      ∫ v in ε..1, Real.exp (tipFocusing energy ε v) := by
    apply intervalIntegral.integral_mono_on hε1
      (continuous_const.intervalIntegrable ε 1) hint
    intro v hv
    apply Real.one_le_exp_iff.mpr
    exact tipFocusing_nonneg hε hv.1 fun s hs => he s ⟨hs.1, hs.2.trans hv.2⟩
  have hi' : 1 - ε ≤ ∫ v in ε..1, Real.exp (tipFocusing energy ε v) := by
    simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_one] using hi
  exact mul_le_mul_of_nonneg_left hi' hr

/-- Concrete tip-singular energy `s ↦ (s ^ 2)⁻¹` (discontinuous at `s = 0`)
satisfies the clock lower bound on `[ε, 1]` for every `0 < ε ≤ 1`. -/
theorem tipSingular_inverseSq_clock_lower_bound {ε radius : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hr : 0 ≤ radius) :
    radius * (1 - ε) ≤ tipClock (fun s => (s ^ 2)⁻¹) ε radius := by
  apply tipClock_lower_bound hε.le hε1 hr
  · refine (continuousOn_pow 2).inv₀ ?_
    intro s hs
    exact pow_ne_zero 2 (lt_of_lt_of_le hε hs.1).ne'
  · intro s _
    exact inv_nonneg.mpr (sq_nonneg s)

end AnalyticAndAsymptoticBridges

/-! ## Operator form of the clock-to-area estimate -/

section OperatorClockAreaBound

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- In a partially ordered real star algebra with the stated functional calculus,
if `x` and `y` are nonnegative, commute, and `y ≤ x`, then `y² ≤ x²`. -/
theorem commuting_nonneg_sq_mono
    {B : Type*} [Ring B] [PartialOrder B] [StarRing B] [StarOrderedRing B]
    [TopologicalSpace B] [Algebra ℝ B]
    [ContinuousFunctionalCalculus ℝ B IsSelfAdjoint] [NonnegSpectrumClass ℝ B]
    (x y : B) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : Commute x y) (hle : y ≤ x) :
    y * y ≤ x * x := by
  have hMinus : 0 ≤ x - y := sub_nonneg.mpr hle
  have hPlus : 0 ≤ x + y := add_nonneg hx hy
  have hFactorsComm : Commute (x - y) (x + y) := by
    change (x - y) * (x + y) = (x + y) * (x - y)
    noncomm_ring [hxy.eq]
  have hProd : 0 ≤ (x - y) * (x + y) :=
    Commute.mul_nonneg hMinus hPlus hFactorsComm
  have hFactor : (x - y) * (x + y) = x * x - y * y := by
    noncomm_ring [hxy.eq]
  rw [hFactor] at hProd
  exact sub_nonneg.mp hProd

/-- Operator form of squaring (5.21c): if `Q` is the positive square root of
the area operator, and the clock `U` commutes with `Q`, then the clock lower
bound `c Q ≤ U` implies the squared area estimate `c² A ≤ U²`. -/
theorem source_5_21c_to_squared_area_bound
    {B : Type*} [Ring B] [PartialOrder B] [StarRing B] [StarOrderedRing B]
    [TopologicalSpace B] [Algebra ℝ B] [PosSMulMono ℝ B]
    [ContinuousFunctionalCalculus ℝ B IsSelfAdjoint] [NonnegSpectrumClass ℝ B]
    (U Q A : B) (c : ℝ)
    (hc : 0 ≤ c) (hU : 0 ≤ U) (hQ : 0 ≤ Q)
    (hRoot : Q * Q = A) (hLower : c • Q ≤ U) (hComm : Commute U Q) :
    c ^ 2 • A ≤ U * U := by
  have hCommScaled : Commute U (c • Q) := by
    change U * (c • Q) = (c • Q) * U
    simpa only [mul_smul_comm, smul_mul_assoc] using
      congrArg (fun z : B => c • z) hComm.eq
  have hScaledPos : 0 ≤ c • Q := smul_nonneg hc hQ
  have hSq := commuting_nonneg_sq_mono U (c • Q) hU hScaledPos hCommScaled hLower
  have hScaledSq : (c • Q) * (c • Q) = c ^ 2 • A := by
    calc
      (c • Q) * (c • Q) = c • (c • (Q * Q)) := by
        simp only [smul_mul_assoc, mul_smul_comm]
      _ = (c * c) • A := by rw [smul_smul, hRoot]
      _ = c ^ 2 • A := by rw [pow_two]
  rw [hScaledSq] at hSq
  exact hSq

/-- Functional-calculus specialization of the (5.21c) square step. For a
nonnegative `A`, the canonical C⋆-square-root `CFC.sqrt A` is used; commutation
of `U` with `A` transfers to this root by continuous functional calculus. -/
theorem source_5_21c_to_squared_area_bound_cfc
    {B : Type*} [Ring B] [PartialOrder B] [StarRing B] [StarOrderedRing B]
    [TopologicalSpace B] [T2Space B] [Algebra ℝ B] [PosSMulMono ℝ B]
    [IsTopologicalRing B]
    [ContinuousFunctionalCalculus ℝ B IsSelfAdjoint] [NonnegSpectrumClass ℝ B]
    (U A : B) (c : ℝ) (hA : 0 ≤ A)
    (hc : 0 ≤ c) (hU : 0 ≤ U) (hComm : Commute U A)
    (hLower : c • CFC.sqrt A ≤ U) :
    c ^ 2 • A ≤ U * U := by
  have hQ : 0 ≤ CFC.sqrt A := CFC.sqrt_nonneg A
  have hRoot : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hA
  have hCommQ : Commute U (CFC.sqrt A) := by
    change Commute U (cfcₙ NNReal.sqrt A)
    exact hComm.symm.cfcₙ_nnreal NNReal.sqrt |>.symm
  exact source_5_21c_to_squared_area_bound U (CFC.sqrt A) A c
    hc hU hQ hRoot hLower hCommQ

/-- In a unital real C⋆-algebra, derive
`(1 - ε) * sqrt(area / (4π)) ≤ U` from
`a² ≤ 4π * area` and `(1 - ε) * area * a⁻¹ ≤ U`.

The carrier requires `a` to be globally positive and invertible, to commute
with `area`, and Mathlib's `NNReal` square-root functional calculus. This is a
sufficient global-inverse version of the source's positive-support inverse
condition. Real coefficients act through the central algebra map. -/
theorem source_5_21ab_to_5_21c
    {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [Algebra ℝ B] [SMulPosMono ℝ B] [MulPosMono B] [PosMulMono B]
    [T2Space B] [IsTopologicalRing B]
    [ContinuousFunctionalCalculus ℝ B IsSelfAdjoint]
    [ContinuousFunctionalCalculus NNReal B (fun x => 0 ≤ x)] [NonnegSpectrumClass ℝ B]
    (U area : B) (a : Bˣ) (ε : ℝ) (hε : ε < 1)
    (hArea : 0 ≤ area) (ha : 0 ≤ (a : B))
    (hComm : Commute (a : B) area)
    (hAreaDensitySq : (a : B) * (a : B) ≤
      algebraMap ℝ B (4 * Real.pi) * area)
    (hClockLower : algebraMap ℝ B (1 - ε) *
      (area * (↑a⁻¹ : B)) ≤ U) :
    algebraMap ℝ B (1 - ε) *
      CFC.sqrt (algebraMap ℝ B ((4 * Real.pi)⁻¹) * area) ≤ U := by
  have hp : 0 < 4 * Real.pi := by positivity
  have hsPos : 0 < (4 * Real.pi)⁻¹ := inv_pos.mpr hp
  have hsNonneg : 0 ≤ (4 * Real.pi)⁻¹ := hsPos.le
  have hpB : 0 ≤ algebraMap ℝ B (4 * Real.pi) := algebraMap_nonneg (β := B) hp.le
  have hsB : 0 ≤ algebraMap ℝ B ((4 * Real.pi)⁻¹) := algebraMap_nonneg (β := B) hsNonneg
  have hpInv : algebraMap ℝ B (4 * Real.pi) *
      algebraMap ℝ B ((4 * Real.pi)⁻¹) = 1 := by
    rw [← map_mul]
    rw [mul_inv_cancel₀ (ne_of_gt hp), map_one]
  have hsSqP : algebraMap ℝ B ((4 * Real.pi)⁻¹) *
      algebraMap ℝ B ((4 * Real.pi)⁻¹) *
        algebraMap ℝ B (4 * Real.pi) = algebraMap ℝ B ((4 * Real.pi)⁻¹) := by
    rw [← map_mul, ← map_mul]
    congr 1
    field_simp [ne_of_gt hp]
  let normalizedArea : B := algebraMap ℝ B ((4 * Real.pi)⁻¹) * area
  let normalizedDensity : B := algebraMap ℝ B ((4 * Real.pi)⁻¹) * (a : B)
  have hNormalizedArea : 0 ≤ normalizedArea := by
    dsimp [normalizedArea]
    exact Commute.mul_nonneg hsB hArea (Algebra.commutes _ _)
  have hNormalizedDensity : 0 ≤ normalizedDensity := by
    dsimp [normalizedDensity]
    exact Commute.mul_nonneg hsB ha (Algebra.commutes _ _)
  have hScaleNonneg : 0 ≤ algebraMap ℝ B ((4 * Real.pi)⁻¹) ^ 2 := by
    rw [pow_two]
    exact mul_nonneg hsB hsB
  have hScaledAreaBound := mul_le_mul_of_nonneg_left hAreaDensitySq hScaleNonneg
  have hDensitySq : normalizedDensity * normalizedDensity =
      algebraMap ℝ B ((4 * Real.pi)⁻¹) ^ 2 * ((a : B) * (a : B)) := by
    dsimp [normalizedDensity]
    calc
      (algebraMap ℝ B ((4 * Real.pi)⁻¹) * (a : B)) *
          (algebraMap ℝ B ((4 * Real.pi)⁻¹) * (a : B))
          = algebraMap ℝ B ((4 * Real.pi)⁻¹) *
              ((a : B) * algebraMap ℝ B ((4 * Real.pi)⁻¹) * (a : B)) := by
                noncomm_ring
      _ = algebraMap ℝ B ((4 * Real.pi)⁻¹) *
              (algebraMap ℝ B ((4 * Real.pi)⁻¹) * ((a : B) * (a : B))) := by
                rw [← Algebra.commutes ((4 * Real.pi)⁻¹) (a : B)]
                noncomm_ring
      _ = algebraMap ℝ B ((4 * Real.pi)⁻¹) ^ 2 * ((a : B) * (a : B)) := by
        rw [pow_two]
        noncomm_ring
  have hScaledAreaEq :
      algebraMap ℝ B ((4 * Real.pi)⁻¹) ^ 2 *
        (algebraMap ℝ B (4 * Real.pi) * area) = normalizedArea := by
    dsimp [normalizedArea]
    calc
      algebraMap ℝ B ((4 * Real.pi)⁻¹) ^ 2 *
          (algebraMap ℝ B (4 * Real.pi) * area)
          = (algebraMap ℝ B ((4 * Real.pi)⁻¹) ^ 2 *
              algebraMap ℝ B (4 * Real.pi)) * area := by rw [mul_assoc]
      _ = algebraMap ℝ B ((4 * Real.pi)⁻¹) * area := by
        rw [pow_two, hsSqP]
  have hNormalizedSq : normalizedDensity * normalizedDensity ≤ normalizedArea := by
    rw [hDensitySq]
    exact hScaledAreaBound.trans_eq hScaledAreaEq
  let rootArea : B := CFC.sqrt normalizedArea
  have hRootNonneg : 0 ≤ rootArea := CFC.sqrt_nonneg normalizedArea
  have hDensityRoot : CFC.sqrt (normalizedDensity * normalizedDensity) =
      normalizedDensity := CFC.sqrt_mul_self normalizedDensity hNormalizedDensity
  have hRootComparison : normalizedDensity ≤ rootArea := by
    have h := CFC.sqrt_le_sqrt
      (normalizedDensity * normalizedDensity) normalizedArea hNormalizedSq
    simpa [rootArea, hDensityRoot] using h
  have hCommNormalized : Commute (a : B) normalizedArea := by
    change (a : B) *
        (algebraMap ℝ B ((4 * Real.pi)⁻¹) * area) =
      (algebraMap ℝ B ((4 * Real.pi)⁻¹) * area) * (a : B)
    calc
      (a : B) * (algebraMap ℝ B ((4 * Real.pi)⁻¹) * area)
          = ((a : B) * algebraMap ℝ B ((4 * Real.pi)⁻¹)) * area := by rw [mul_assoc]
      _ = (algebraMap ℝ B ((4 * Real.pi)⁻¹) * (a : B)) * area := by
        rw [← Algebra.commutes ((4 * Real.pi)⁻¹) (a : B)]
      _ = algebraMap ℝ B ((4 * Real.pi)⁻¹) * ((a : B) * area) := by rw [mul_assoc]
      _ = algebraMap ℝ B ((4 * Real.pi)⁻¹) * (area * (a : B)) := by rw [hComm.eq]
      _ = (algebraMap ℝ B ((4 * Real.pi)⁻¹) * area) * (a : B) := by rw [mul_assoc]
  have hCommRoot : Commute (a : B) rootArea := by
    change Commute (a : B) (cfcₙ NNReal.sqrt normalizedArea)
    exact hCommNormalized.symm.cfcₙ_nnreal NNReal.sqrt |>.symm
  have hInvNonneg : 0 ≤ (↑a⁻¹ : B) := CFC.inv_nonneg_of_nonneg a ha
  have hRootInv : Commute rootArea (↑a⁻¹ : B) := hCommRoot.symm.units_inv_right
  have hNormalizedInv : normalizedDensity * (↑a⁻¹ : B) =
      algebraMap ℝ B ((4 * Real.pi)⁻¹) := by
    dsimp [normalizedDensity]
    rw [mul_assoc, Units.mul_inv, mul_one]
  have hRootInvLower : algebraMap ℝ B ((4 * Real.pi)⁻¹) ≤
      rootArea * (↑a⁻¹ : B) := by
    have hMul := mul_le_mul_of_nonneg_right hRootComparison hInvNonneg
    rw [hNormalizedInv] at hMul
    exact hMul
  have hpBRootNonneg : 0 ≤ algebraMap ℝ B (4 * Real.pi) * rootArea :=
    Commute.mul_nonneg hpB hRootNonneg (Algebra.commutes _ _)
  have hAreaInvLower : rootArea ≤ area * (↑a⁻¹ : B) := by
    have hScale := mul_le_mul_of_nonneg_left hRootInvLower hpBRootNonneg
    have hLeft :
        (algebraMap ℝ B (4 * Real.pi) * rootArea) *
          algebraMap ℝ B ((4 * Real.pi)⁻¹) = rootArea := by
      calc
        (algebraMap ℝ B (4 * Real.pi) * rootArea) *
            algebraMap ℝ B ((4 * Real.pi)⁻¹)
            = (algebraMap ℝ B (4 * Real.pi) *
                algebraMap ℝ B ((4 * Real.pi)⁻¹)) * rootArea := by
                  calc
                    (algebraMap ℝ B (4 * Real.pi) * rootArea) *
                        algebraMap ℝ B ((4 * Real.pi)⁻¹)
                        = algebraMap ℝ B (4 * Real.pi) *
                            (rootArea * algebraMap ℝ B ((4 * Real.pi)⁻¹)) := by rw [mul_assoc]
                    _ = algebraMap ℝ B (4 * Real.pi) *
                          (algebraMap ℝ B ((4 * Real.pi)⁻¹) * rootArea) := by
                            exact congrArg (fun z : B => algebraMap ℝ B (4 * Real.pi) * z)
                              (Algebra.commutes ((4 * Real.pi)⁻¹) rootArea).symm
                    _ = (algebraMap ℝ B (4 * Real.pi) *
                          algebraMap ℝ B ((4 * Real.pi)⁻¹)) * rootArea := by rw [← mul_assoc]
        _ = rootArea := by rw [hpInv, one_mul]
    have hRight :
        (algebraMap ℝ B (4 * Real.pi) * rootArea) *
          (rootArea * (↑a⁻¹ : B)) = area * (↑a⁻¹ : B) := by
      calc
        (algebraMap ℝ B (4 * Real.pi) * rootArea) *
            (rootArea * (↑a⁻¹ : B))
            = (algebraMap ℝ B (4 * Real.pi) *
                (rootArea * rootArea)) * (↑a⁻¹ : B) := by
                  simp only [mul_assoc]
        _ = (algebraMap ℝ B (4 * Real.pi) * normalizedArea) *
            (↑a⁻¹ : B) := by
              rw [CFC.sqrt_mul_sqrt_self normalizedArea hNormalizedArea]
        _ = area * (↑a⁻¹ : B) := by
          dsimp [normalizedArea]
          calc
            (algebraMap ℝ B (4 * Real.pi) *
                (algebraMap ℝ B ((4 * Real.pi)⁻¹) * area)) * (↑a⁻¹ : B)
                = ((algebraMap ℝ B (4 * Real.pi) *
                    algebraMap ℝ B ((4 * Real.pi)⁻¹)) * area) * (↑a⁻¹ : B) := by
                      simp only [mul_assoc]
            _ = area * (↑a⁻¹ : B) := by
              rw [hpInv, one_mul]
    calc
      rootArea =
          (algebraMap ℝ B (4 * Real.pi) * rootArea) *
            algebraMap ℝ B ((4 * Real.pi)⁻¹) := hLeft.symm
      _ ≤ (algebraMap ℝ B (4 * Real.pi) * rootArea) *
          (rootArea * (↑a⁻¹ : B)) := hScale
      _ = area * (↑a⁻¹ : B) := hRight
  have hεB : 0 ≤ algebraMap ℝ B (1 - ε) :=
    algebraMap_nonneg (β := B) (sub_nonneg.mpr hε.le)
  have hFinalScale := mul_le_mul_of_nonneg_left hAreaInvLower hεB
  exact hFinalScale.trans hClockLower

/-- Ordered-algebra consequence of (5.21c–d) for an explicitly supplied
positive square root `Q` on a unital real algebra `B`.

The assumptions state the actual root equation, its commutation with the clock,
the lower clock bound, and `0 ≤ U ≤ ell * 1`. The conclusion is the area order
bound. No square root is selected by functional calculus in this theorem. -/
theorem source_5_21d_area_order_bound_of_root
    {B : Type*} [Ring B] [PartialOrder B] [StarRing B] [StarOrderedRing B]
    [TopologicalSpace B] [Algebra ℝ B] [PosSMulMono ℝ B]
    [IsTopologicalRing B]
    [ContinuousFunctionalCalculus ℝ B IsSelfAdjoint]
    [NonnegSpectrumClass ℝ B]
    (U area Q : B) (ε ell : ℝ) (hε : ε < 1)
    (hU : 0 ≤ U) (hQ : 0 ≤ Q) (hRoot : Q * Q = (4 * Real.pi)⁻¹ • area)
    (hComm : Commute U Q)
    (hClockCut : U ≤ ell • (1 : B))
    (hRaychaudhuri : (1 - ε) • Q ≤ U) :
    area ≤ ((4 * Real.pi * ell ^ 2) / (1 - ε) ^ 2) • (1 : B) := by
  have hεpos : 0 < 1 - ε := sub_pos.mpr hε
  have hπpos : 0 < 4 * Real.pi := by positivity
  let normalizedArea : B := (4 * Real.pi)⁻¹ • area
  have hRootArea : Q * Q = normalizedArea := by simpa [normalizedArea] using hRoot
  have hAreaSq := source_5_21c_to_squared_area_bound U Q normalizedArea
    (1 - ε) (le_of_lt hεpos) hU hQ hRootArea hRaychaudhuri hComm
  have hIdPos : 0 ≤ ell • (1 : B) := hU.trans hClockCut
  have hIdComm : Commute (ell • (1 : B)) U := by
    change (ell • (1 : B)) * U = U * (ell • (1 : B))
    simp only [mul_smul_comm, smul_mul_assoc, one_mul, mul_one]
  have hClockSq := commuting_nonneg_sq_mono (ell • (1 : B)) U
    hIdPos hU hIdComm hClockCut
  have hIdSq : (ell • (1 : B)) * (ell • (1 : B)) = ell ^ 2 • (1 : B) := by
    simp only [smul_mul_assoc, mul_smul_comm, one_mul, smul_smul, pow_two]
  rw [hIdSq] at hClockSq
  have hCombined : (1 - ε) ^ 2 • normalizedArea ≤ ell ^ 2 • (1 : B) :=
    hAreaSq.trans hClockSq
  have hScaleNonneg : 0 ≤ (4 * Real.pi) / (1 - ε) ^ 2 := by positivity
  have hScaled := smul_le_smul_of_nonneg_left hCombined hScaleNonneg
  have hLeftScale : ((4 * Real.pi) / (1 - ε) ^ 2) •
      ((1 - ε) ^ 2 • normalizedArea) = area := by
    dsimp [normalizedArea]
    rw [smul_smul, smul_smul]
    field_simp [ne_of_gt hεpos, ne_of_gt hπpos]
    exact one_smul ℝ area
  rw [hLeftScale] at hScaled
  calc
    area ≤ ((4 * Real.pi) / (1 - ε) ^ 2) • (ell ^ 2 • (1 : B)) := hScaled
    _ = ((4 * Real.pi * ell ^ 2) / (1 - ε) ^ 2) • (1 : B) := by
      rw [smul_smul]
      congr 1
      ring

/-- C⋆-algebra specialization of `source_5_21d_area_order_bound_of_root`.
Here the positive root and its commutation with the clock are obtained from
continuous functional calculus. -/
theorem source_5_21d_area_order_bound
    {B : Type*} [Ring B] [PartialOrder B] [StarRing B] [StarOrderedRing B]
    [TopologicalSpace B] [T2Space B] [Algebra ℝ B] [PosSMulMono ℝ B]
    [IsTopologicalRing B]
    [ContinuousFunctionalCalculus ℝ B IsSelfAdjoint] [NonnegSpectrumClass ℝ B]
    (U area : B) (ε ell : ℝ) (hε : ε < 1)
    (hArea : 0 ≤ area) (hU : 0 ≤ U) (hComm : Commute U area)
    (hClockCut : U ≤ ell • (1 : B))
    (hRaychaudhuri : (1 - ε) • CFC.sqrt ((4 * Real.pi)⁻¹ • area) ≤ U) :
    area ≤ ((4 * Real.pi * ell ^ 2) / (1 - ε) ^ 2) • (1 : B) := by
  have hεpos : 0 < 1 - ε := sub_pos.mpr hε
  have hπpos : 0 < 4 * Real.pi := by positivity
  let normalizedArea : B := (4 * Real.pi)⁻¹ • area
  have hNormalizedPos : 0 ≤ normalizedArea := by
    dsimp [normalizedArea]
    exact smul_nonneg (inv_nonneg.mpr hπpos.le) hArea
  have hCommNormalized : Commute U normalizedArea := by
    dsimp [normalizedArea]
    change U * ((4 * Real.pi)⁻¹ • area) = ((4 * Real.pi)⁻¹ • area) * U
    simpa only [mul_smul_comm, smul_mul_assoc] using
      congrArg (fun z : B => (4 * Real.pi)⁻¹ • z) hComm.eq
  have hQ : 0 ≤ CFC.sqrt normalizedArea := CFC.sqrt_nonneg normalizedArea
  have hRoot : CFC.sqrt normalizedArea * CFC.sqrt normalizedArea = normalizedArea :=
    CFC.sqrt_mul_sqrt_self normalizedArea hNormalizedPos
  have hCommQ : Commute U (CFC.sqrt normalizedArea) := by
    change Commute U (cfcₙ NNReal.sqrt normalizedArea)
    exact hCommNormalized.symm.cfcₙ_nnreal NNReal.sqrt |>.symm
  have hRaychaudhuri' : (1 - ε) • CFC.sqrt normalizedArea ≤ U := by
    simpa [normalizedArea] using hRaychaudhuri
  exact source_5_21d_area_order_bound_of_root U area (CFC.sqrt normalizedArea)
    ε ell hε hU hQ hRoot hCommQ hClockCut hRaychaudhuri'

/-- Composition of the density-to-clock estimate (5.21a–c) with the
clock-to-area order estimate (5.21d), on a unital real C⋆-algebra.

The carrier and global hypotheses are those of `source_5_21ab_to_5_21c`:
the density is a positive invertible element commuting with `area`, and the
scaled density square is bounded by the area element. The clock is also
assumed to commute with `area`; this additional hypothesis is needed to
transport commutation through the square-root functional calculus in (5.21d).
The theorem's `NonnegSpectrumClass` premise is indexed by the real module
selected for the supplied `Algebra ℝ B`, as required by the ordered square step.
With the clock cut `U ≤ ell • 1`, the conclusion is an order bound on `area`.
The scalar action conversion uses `Algebra.smul_def`. -/
theorem source_5_21ab_to_5_21d
    {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [Algebra ℝ B] [SMulPosMono ℝ B] [PosSMulMono ℝ B]
    [MulPosMono B] [PosMulMono B]
    [T2Space B] [IsTopologicalRing B]
    [ContinuousFunctionalCalculus ℝ B IsSelfAdjoint]
    [ContinuousFunctionalCalculus NNReal B (fun x => 0 ≤ x)]
    [@NonnegSpectrumClass ℝ B Real.instCommSemiring
      Real.partialOrder Ring.toNonUnitalRing ‹PartialOrder B› (Algebra.toModule)]
    (U area : B) (a : Bˣ) (ε ell : ℝ) (hε : ε < 1)
    (hArea : 0 ≤ area) (ha : 0 ≤ (a : B))
    (hComm : Commute (a : B) area) (hUCommArea : Commute U area)
    (hAreaDensitySq : (a : B) * (a : B) ≤
      algebraMap ℝ B (4 * Real.pi) * area)
    (hClockLower : algebraMap ℝ B (1 - ε) *
      (area * (↑a⁻¹ : B)) ≤ U)
    (hU : 0 ≤ U) (hClockCut : U ≤ ell • (1 : B)) :
    area ≤ ((4 * Real.pi * ell ^ 2) / (1 - ε) ^ 2) • (1 : B) := by
  have hRootLower := source_5_21ab_to_5_21c U area a ε hε hArea ha hComm
    hAreaDensitySq hClockLower
  let normalizedArea : B := algebraMap ℝ B ((4 * Real.pi)⁻¹) * area
  have hNormalizedPos : 0 ≤ normalizedArea := by
    dsimp [normalizedArea]
    exact Commute.mul_nonneg
      (algebraMap_nonneg (β := B) (inv_nonneg.mpr (by positivity : 0 ≤ 4 * Real.pi)))
      hArea (Algebra.commutes _ _)
  let Q : B := CFC.sqrt normalizedArea
  have hQ : 0 ≤ Q := CFC.sqrt_nonneg normalizedArea
  have hRoot : Q * Q = (4 * Real.pi)⁻¹ • area := by
    dsimp [Q]
    simpa only [normalizedArea, Algebra.smul_def] using
      CFC.sqrt_mul_sqrt_self normalizedArea hNormalizedPos
  have hCommNormalized : Commute U normalizedArea := by
    change U * (algebraMap ℝ B ((4 * Real.pi)⁻¹) * area) =
      (algebraMap ℝ B ((4 * Real.pi)⁻¹) * area) * U
    calc
      U * (algebraMap ℝ B ((4 * Real.pi)⁻¹) * area)
          = (U * algebraMap ℝ B ((4 * Real.pi)⁻¹)) * area := by rw [mul_assoc]
      _ = (algebraMap ℝ B ((4 * Real.pi)⁻¹) * U) * area := by
        rw [← Algebra.commutes ((4 * Real.pi)⁻¹) U]
      _ = algebraMap ℝ B ((4 * Real.pi)⁻¹) * (U * area) := by rw [mul_assoc]
      _ = algebraMap ℝ B ((4 * Real.pi)⁻¹) * (area * U) := by
        exact congrArg (fun z : B => algebraMap ℝ B ((4 * Real.pi)⁻¹) * z)
          hUCommArea.eq
      _ = (algebraMap ℝ B ((4 * Real.pi)⁻¹) * area) * U := by rw [mul_assoc]
  have hCommQ : Commute U Q := by
    change Commute U (cfcₙ NNReal.sqrt normalizedArea)
    exact hCommNormalized.symm.cfcₙ_nnreal NNReal.sqrt |>.symm
  have hRootLower' : (1 - ε) • Q ≤ U := by
    simpa only [Q, normalizedArea, Algebra.smul_def] using hRootLower
  exact source_5_21d_area_order_bound_of_root (B := B)
    U area Q ε ell hε hU hQ hRoot
    hCommQ hClockCut hRootLower'

/-- The quadratic-form upper bound `0 ≤ U ≤ ℓ I` implies the corresponding
second-moment bound for a symmetric positive linear operator. -/
theorem clock_square_bound_of_quadratic_bound
    (U : H →ₗ[ℝ] H) (ell : ℝ)
    (hUSymm : ∀ x y : H, inner ℝ (U x) y = inner ℝ x (U y))
    (hUPos : ∀ x : H, 0 ≤ inner ℝ x (U x))
    (hUUpper : ∀ x : H, inner ℝ x (U x) ≤ ell * ‖x‖ ^ 2)
    (x : H) :
    inner ℝ x (U (U x)) ≤ ell ^ 2 * ‖x‖ ^ 2 := by
  have hnorm_eq : inner ℝ x (U (U x)) = ‖U x‖ ^ 2 := by
    rw [← hUSymm x (U x), real_inner_self_eq_norm_sq]
  rw [hnorm_eq]
  by_cases hzero : ‖U x‖ ^ 2 = 0
  · rw [hzero]
    positivity
  · have hnorm_pos : 0 < ‖U x‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hzero)
    let B : LinearMap.BilinForm ℝ H :=
      { toFun := fun u =>
          { toFun := fun v => inner ℝ u (U v)
            map_add' := fun v₁ v₂ => by rw [map_add, inner_add_right]
            map_smul' := fun c v => by rw [map_smul, inner_smul_right]; rfl }
        map_add' := fun u₁ u₂ => by
          ext v
          exact inner_add_left u₁ u₂ (U v)
        map_smul' := fun c u => by
          ext v
          simp [inner_smul_left] }
    have hBSymm : B.IsSymm := by
      refine ⟨?_⟩
      intro u v
      change inner ℝ u (U v) = inner ℝ v (U u)
      rw [← hUSymm u v, real_inner_comm]
    have hLinearSymm : LinearMap.IsSymm B := (B.isSymm_iff).mp hBSymm
    have hcs : (‖U x‖ ^ 2) ^ 2 ≤
        inner ℝ (U x) (U (U x)) * inner ℝ x (U x) := by
      have h := B.apply_sq_le_of_symm hUPos hLinearSymm (U x) x
      change (inner ℝ (U x) (U x)) ^ 2 ≤
        inner ℝ (U x) (U (U x)) * inner ℝ x (U x) at h
      rw [real_inner_self_eq_norm_sq] at h
      exact h
    have hprod :
        inner ℝ (U x) (U (U x)) * inner ℝ x (U x) ≤
          (ell ^ 2 * ‖x‖ ^ 2) * ‖U x‖ ^ 2 := by
      have h1 : inner ℝ (U x) (U (U x)) ≤ ell * ‖U x‖ ^ 2 := hUUpper (U x)
      have h2 : inner ℝ x (U x) ≤ ell * ‖x‖ ^ 2 := hUUpper x
      have h1nonneg : 0 ≤ ell * ‖U x‖ ^ 2 := (hUPos (U x)).trans h1
      have hmul := mul_le_mul h1 h2 (hUPos x) h1nonneg
      nlinarith
    have hsq_le :
        ‖U x‖ ^ 2 * ‖U x‖ ^ 2 ≤ (ell ^ 2 * ‖x‖ ^ 2) * ‖U x‖ ^ 2 := by
      rw [← sq]
      exact hcs.trans hprod
    exact le_of_mul_le_mul_right hsq_le hnorm_pos

/-- On a real inner-product space, symmetric linear maps `A` and `U` satisfy
the stated quadratic-form area bound if the nonnegative form of `A`, the
quadratic upper bound for `U`, and the displayed squared lower bound hold for
every vector. This is a conditional estimate on `H →ₗ[ℝ] H`, not a theorem
about unbounded operators. -/
theorem quadratic_form_area_bound_of_squared_focusing
    (A U : H →ₗ[ℝ] H) (ε ell : ℝ) (hε : ε < 1)
    (hAreaPos : ∀ x : H, 0 ≤ inner ℝ x (A x))
    (hUSymm : ∀ x y : H, inner ℝ (U x) y = inner ℝ x (U y))
    (hUPos : ∀ x : H, 0 ≤ inner ℝ x (U x))
    (hUUpper : ∀ x : H, inner ℝ x (U x) ≤ ell * ‖x‖ ^ 2)
    (hFocusingSq : ∀ x : H,
      ((1 - ε) ^ 2 / (4 * Real.pi)) * inner ℝ x (A x) ≤
        inner ℝ x (U (U x))) :
    ∀ x : H,
      0 ≤ inner ℝ x (A x) ∧
        inner ℝ x (A x) ≤
          ((4 * Real.pi * ell ^ 2) / (1 - ε) ^ 2) * ‖x‖ ^ 2 := by
  intro x
  have hεpos : 0 < 1 - ε := sub_pos.mpr hε
  have hπpos : 0 < Real.pi := Real.pi_pos
  have hcpos : 0 < (1 - ε) ^ 2 / (4 * Real.pi) := by positivity
  have hClockSq := clock_square_bound_of_quadratic_bound U ell
    hUSymm hUPos hUUpper x
  have hraw := (hFocusingSq x).trans hClockSq
  have hscaled :=
    mul_le_mul_of_nonneg_left hraw (le_of_lt (inv_pos.mpr hcpos))
  have hcancel :
      ((1 - ε) ^ 2 / (4 * Real.pi))⁻¹ *
          (((1 - ε) ^ 2 / (4 * Real.pi)) * inner ℝ x (A x)) =
        inner ℝ x (A x) := by
    field_simp [ne_of_gt hεpos, ne_of_gt hπpos]
  rw [hcancel] at hscaled
  refine ⟨hAreaPos x, ?_⟩
  calc
    inner ℝ x (A x)
        ≤ ((1 - ε) ^ 2 / (4 * Real.pi))⁻¹ *
            (ell ^ 2 * ‖x‖ ^ 2) := hscaled
    _ = ((4 * Real.pi * ell ^ 2) / (1 - ε) ^ 2) * ‖x‖ ^ 2 := by
          field_simp [ne_of_gt hεpos, ne_of_gt hπpos]

/-- The clock-to-area estimate on an invariant projected subspace.

The carrier is the range of an idempotent self-adjoint linear map `P` on a real
inner-product space. The symmetric maps `A` and `U` preserve that range, and
area positivity and the clock bounds are assumed only there. The squared
focusing inequality is assumed on the ambient space. The conclusion is the
quadratic-form order bound for the compression `P A P`, rather than a global
bound on `A`. -/
theorem projected_quadratic_form_area_bound_of_squared_focusing
    (P A U : H →ₗ[ℝ] H) (ε ell : ℝ) (hε : ε < 1)
    (hPid : ∀ x : H, P (P x) = P x)
    (hPsymm : ∀ x y : H, inner ℝ (P x) y = inner ℝ x (P y))
    (hACommP : ∀ x : H, A (P x) = P (A x))
    (hUCommP : ∀ x : H, U (P x) = P (U x))
    (hAreaPos : ∀ x : H, P x = x → 0 ≤ inner ℝ x (A x))
    (hASymm : ∀ x y : H, inner ℝ (A x) y = inner ℝ x (A y))
    (hUSymm : ∀ x y : H, inner ℝ (U x) y = inner ℝ x (U y))
    (hUPos : ∀ x : H, P x = x → 0 ≤ inner ℝ x (U x))
    (hUUpper : ∀ x : H, P x = x → inner ℝ x (U x) ≤ ell * ‖x‖ ^ 2)
    (hFocusingSq : ∀ x : H,
      ((1 - ε) ^ 2 / (4 * Real.pi)) * inner ℝ x (A x) ≤
        inner ℝ x (U (U x))) :
    ∀ x : H,
      0 ≤ inner ℝ x (P (A (P x))) ∧
        inner ℝ x (P (A (P x))) ≤
          ((4 * Real.pi * ell ^ 2) / (1 - ε) ^ 2) * inner ℝ x (P x) := by
  let R : Submodule ℝ H := LinearMap.range P
  have hPfix (x : R) : P (x : H) = x := by
    rcases x.property with ⟨y, hy⟩
    calc
      P (x : H) = P (P y) := congrArg P hy.symm
      _ = P y := hPid y
      _ = x := hy
  have hAmem (x : R) : A (x : H) ∈ R := by
    refine ⟨A (x : H), ?_⟩
    calc
      P (A (x : H)) = A (P (x : H)) := (hACommP (x : H)).symm
      _ = A (x : H) := congrArg A (hPfix x)
  have hUmem (x : R) : U (x : H) ∈ R := by
    refine ⟨U (x : H), ?_⟩
    calc
      P (U (x : H)) = U (P (x : H)) := (hUCommP (x : H)).symm
      _ = U (x : H) := congrArg U (hPfix x)
  let A_R : R →ₗ[ℝ] R :=
    LinearMap.codRestrict R (A.comp R.subtype) hAmem
  let U_R : R →ₗ[ℝ] R :=
    LinearMap.codRestrict R (U.comp R.subtype) hUmem
  have hAreaPos_R : ∀ x : R, 0 ≤ inner ℝ x (A_R x) := by
    intro x
    exact hAreaPos x.1 (hPfix x)
  have hASymm_R : ∀ x y : R, inner ℝ (A_R x) y = inner ℝ x (A_R y) := by
    intro x y
    exact hASymm x.1 y.1
  have hUSymm_R : ∀ x y : R, inner ℝ (U_R x) y = inner ℝ x (U_R y) := by
    intro x y
    exact hUSymm x.1 y.1
  have hUPos_R : ∀ x : R, 0 ≤ inner ℝ x (U_R x) := by
    intro x
    exact hUPos x.1 (hPfix x)
  have hUUpper_R : ∀ x : R, inner ℝ x (U_R x) ≤ ell * ‖x‖ ^ 2 := by
    intro x
    exact hUUpper x.1 (hPfix x)
  have hFocusingSq_R : ∀ x : R,
      ((1 - ε) ^ 2 / (4 * Real.pi)) * inner ℝ x (A_R x) ≤
        inner ℝ x (U_R (U_R x)) := by
    intro x
    exact hFocusingSq x.1
  have hBound_R := quadratic_form_area_bound_of_squared_focusing
    A_R U_R ε ell hε hAreaPos_R hUSymm_R hUPos_R hUUpper_R hFocusingSq_R
  intro x
  have hBound := hBound_R ⟨P x, ⟨x, rfl⟩⟩
  have hCompressed :
      inner ℝ (⟨P x, ⟨x, rfl⟩⟩ : R) (A_R ⟨P x, ⟨x, rfl⟩⟩) =
        inner ℝ x (P (A (P x))) := by
    rw [Submodule.coe_inner]
    change inner ℝ (P x) (A (P x)) = inner ℝ x (P (A (P x)))
    exact hPsymm x (A (P x))
  have hNorm : ‖(⟨P x, ⟨x, rfl⟩⟩ : R)‖ ^ 2 = inner ℝ x (P x) := by
    change ‖P x‖ ^ 2 = inner ℝ x (P x)
    calc
      ‖P x‖ ^ 2 = inner ℝ (P x) (P x) := (real_inner_self_eq_norm_sq _).symm
      _ = inner ℝ x (P (P x)) := hPsymm x (P x)
      _ = inner ℝ x (P x) := by rw [hPid]
  rw [hCompressed, hNorm] at hBound
  exact hBound

/-- The projected clock-to-area estimate from the root form of the
Raychaudhuri bound (5.21c). The carrier is the range of an orthogonal
projection `P` on a real inner-product space. On that range, `Q` is a
symmetric positive square-root operator satisfying
`⟪x, Q² x⟫ = (4π)⁻¹ ⟪x, A x⟫`; the clock `U` is symmetric, positive, and
bounded above by `ell`, while it dominates `(1 - ε) Q`. These hypotheses imply
the quadratic-form bound for the compressed area `P A P` (5.21d). The theorem
does not construct the source paper's Borel spectral projection `P_D`. -/
theorem projected_area_bound_of_root_clock_lower_bound
    (P A Q U : H →ₗ[ℝ] H) (ε ell : ℝ) (hε : ε < 1)
    (hPid : ∀ x : H, P (P x) = P x)
    (hPsymm : ∀ x y : H, inner ℝ (P x) y = inner ℝ x (P y))
    (hACommP : ∀ x : H, A (P x) = P (A x))
    (hQCommP : ∀ x : H, Q (P x) = P (Q x))
    (hQSymm : ∀ x y : H, inner ℝ (Q x) y = inner ℝ x (Q y))
    (hQPos : ∀ x : H, P x = x → 0 ≤ inner ℝ x (Q x))
    (hUUpper : ∀ x : H, P x = x → inner ℝ x (U x) ≤ ell * ‖x‖ ^ 2)
    (hRoot : ∀ x : H, P x = x →
      inner ℝ x (Q (Q x)) = (4 * Real.pi)⁻¹ * inner ℝ x (A x))
    (hClockRoot : ∀ x : H, P x = x →
      (1 - ε) * inner ℝ x (Q x) ≤ inner ℝ x (U x)) :
    ∀ x : H,
      0 ≤ inner ℝ x (P (A (P x))) ∧
        inner ℝ x (P (A (P x))) ≤
          ((4 * Real.pi * ell ^ 2) / (1 - ε) ^ 2) * inner ℝ x (P x) := by
  let R : Submodule ℝ H := LinearMap.range P
  have hPfix (x : R) : P (x : H) = x := by
    rcases x.property with ⟨y, hy⟩
    calc
      P (x : H) = P (P y) := congrArg P hy.symm
      _ = P y := hPid y
      _ = x := hy
  have hAmem (x : R) : A (x : H) ∈ R := by
    refine ⟨A (x : H), ?_⟩
    calc
      P (A (x : H)) = A (P (x : H)) := (hACommP (x : H)).symm
      _ = A (x : H) := congrArg A (hPfix x)
  have hQmem (x : R) : Q (x : H) ∈ R := by
    refine ⟨Q (x : H), ?_⟩
    calc
      P (Q (x : H)) = Q (P (x : H)) := (hQCommP (x : H)).symm
      _ = Q (x : H) := congrArg Q (hPfix x)
  let A_R : R →ₗ[ℝ] R := LinearMap.codRestrict R (A.comp R.subtype) hAmem
  let Q_R : R →ₗ[ℝ] R := LinearMap.codRestrict R (Q.comp R.subtype) hQmem
  have hQSymm_R : ∀ x y : R, inner ℝ (Q_R x) y = inner ℝ x (Q_R y) := by
    intro x y
    exact hQSymm x.1 y.1
  have hQPos_R : ∀ x : R, 0 ≤ inner ℝ x (Q_R x) := by
    intro x
    exact hQPos x.1 (hPfix x)
  have hUUpper_R : ∀ x : R, inner ℝ (x : H) (U x.1) ≤ ell * ‖x‖ ^ 2 := by
    intro x
    simpa using hUUpper x.1 (hPfix x)
  have hQUpper_R : ∀ x : R,
      inner ℝ x (Q_R x) ≤ (ell / (1 - ε)) * ‖x‖ ^ 2 := by
    intro x
    have hLower := hClockRoot x.1 (hPfix x)
    have hUpper := hUUpper_R x
    have hCpos : 0 < 1 - ε := sub_pos.mpr hε
    have hLower' : inner ℝ x (Q_R x) * (1 - ε) ≤ ell * ‖x‖ ^ 2 := by
      rw [mul_comm] at hLower
      exact hLower.trans hUpper
    calc
      inner ℝ x (Q_R x) ≤ (ell * ‖x‖ ^ 2) / (1 - ε) :=
        (le_div_iff₀ hCpos).2 hLower'
      _ = (ell / (1 - ε)) * ‖x‖ ^ 2 := by ring
  have hQSquare := clock_square_bound_of_quadratic_bound
    Q_R (ell / (1 - ε)) hQSymm_R hQPos_R hQUpper_R
  have hAreaBounds : ∀ x : R,
      0 ≤ inner ℝ x (A_R x) ∧
        inner ℝ x (A_R x) ≤
          ((4 * Real.pi * ell ^ 2) / (1 - ε) ^ 2) * ‖x‖ ^ 2 := by
    intro x
    have hRootX : inner ℝ x (Q_R (Q_R x)) =
        (4 * Real.pi)⁻¹ * inner ℝ x (A_R x) := by
      change inner ℝ x.1 (Q (Q x.1)) =
        (4 * Real.pi)⁻¹ * inner ℝ x.1 (A x.1)
      exact hRoot x.1 (hPfix x)
    have hRootNorm : inner ℝ x (Q_R (Q_R x)) = ‖Q_R x‖ ^ 2 := by
      rw [← hQSymm_R x (Q_R x), real_inner_self_eq_norm_sq]
    have hAreaEq : inner ℝ x (A_R x) =
        (4 * Real.pi) * ‖Q_R x‖ ^ 2 := by
      calc
        inner ℝ x (A_R x) = (4 * Real.pi) *
            ((4 * Real.pi)⁻¹ * inner ℝ x (A_R x)) := by field_simp
        _ = (4 * Real.pi) * inner ℝ x (Q_R (Q_R x)) := by rw [← hRootX]
        _ = (4 * Real.pi) * ‖Q_R x‖ ^ 2 := by rw [hRootNorm]
    have hSqBound := hQSquare x
    have hSqScaled := mul_le_mul_of_nonneg_left hSqBound (by positivity : 0 ≤ 4 * Real.pi)
    have hUpper : inner ℝ x (A_R x) ≤
        (4 * Real.pi) * ((ell / (1 - ε)) ^ 2 * ‖x‖ ^ 2) := by
      rw [hRootNorm, ← hAreaEq] at hSqScaled
      exact hSqScaled
    constructor
    · rw [hAreaEq]
      positivity
    · calc
        inner ℝ x (A_R x) ≤
            (4 * Real.pi) * ((ell / (1 - ε)) ^ 2 * ‖x‖ ^ 2) := hUpper
        _ = ((4 * Real.pi * ell ^ 2) / (1 - ε) ^ 2) * ‖x‖ ^ 2 := by
          rw [div_pow]
          ring
  intro x
  have hAtP := hAreaBounds ⟨P x, ⟨x, rfl⟩⟩
  have hCompressed :
      inner ℝ (⟨P x, ⟨x, rfl⟩⟩ : R)
          (A_R ⟨P x, ⟨x, rfl⟩⟩) = inner ℝ x (P (A (P x))) := by
    rw [Submodule.coe_inner]
    change inner ℝ (P x) (A (P x)) = inner ℝ x (P (A (P x)))
    exact hPsymm x (A (P x))
  have hNorm : ‖(⟨P x, ⟨x, rfl⟩⟩ : R)‖ ^ 2 = inner ℝ x (P x) := by
    change ‖P x‖ ^ 2 = inner ℝ x (P x)
    calc
      ‖P x‖ ^ 2 = inner ℝ (P x) (P x) := (real_inner_self_eq_norm_sq _).symm
      _ = inner ℝ x (P (P x)) := hPsymm x (P x)
      _ = inner ℝ x (P x) := by rw [hPid]
  rw [hCompressed, hNorm] at hAtP
  exact hAtP

/-- A lower bound on the Gibbs quadratic form and uniform trace control over
finite orthonormal families bound the size of each such family. The carrier is
a real inner-product space `H`, an endomorphism `E : H →ₗ[ℝ] H`, and finite
orthonormal families in `H`. An area bound can supply the stated quadratic-form
lower estimate through functional calculus, but that implication and a
trace-class construction are not assumptions hidden in this theorem. -/
theorem finite_orthonormal_card_of_gibbs_lower_bound_and_uniform_trace_bound
    {N : ℕ} (E : H →ₗ[ℝ] H) (β Amax Zmax : ℝ) (e : Fin N → H)
    (hOrtho : Orthonormal ℝ e)
    (hGibbsLower : ∀ x : H,
      Real.exp (-(β * Amax)) * ‖x‖ ^ 2 ≤ inner ℝ x (E x))
    (hTraceBound : ∀ {M : ℕ} (f : Fin M → H), Orthonormal ℝ f →
      (∑ i : Fin M, inner ℝ (f i) (E (f i))) ≤ Zmax) :
    (N : ℝ) ≤ Real.exp (β * Amax) * Zmax := by
  have hSumLower : (N : ℝ) * Real.exp (-(β * Amax)) ≤
      ∑ i : Fin N, inner ℝ (e i) (E (e i)) := by
    calc
      (N : ℝ) * Real.exp (-(β * Amax)) =
          ∑ _i : Fin N, Real.exp (-(β * Amax)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i : Fin N, inner ℝ (e i) (E (e i)) := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hi := hGibbsLower (e i)
            rw [hOrtho.norm_eq_one i, one_pow, mul_one] at hi
            exact hi
  have hCombined : (N : ℝ) * Real.exp (-(β * Amax)) ≤ Zmax :=
    hSumLower.trans (hTraceBound e hOrtho)
  have hExpPos : 0 < Real.exp (β * Amax) := Real.exp_pos (β * Amax)
  have hScaled := mul_le_mul_of_nonneg_right hCombined hExpPos.le
  have hCancel :
      ((N : ℝ) * Real.exp (-(β * Amax))) * Real.exp (β * Amax) = N := by
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  rw [hCancel] at hScaled
  calc
    (N : ℝ) ≤ Zmax * Real.exp (β * Amax) := hScaled
    _ = Real.exp (β * Amax) * Zmax := mul_comm _ _

/-- A uniform natural-number bound on finite orthonormal families forces the
real inner-product space to be finite-dimensional. The proof takes a finite
independent family from a basis of any hypothetically infinite-dimensional
space, then applies normalized Gram–Schmidt to obtain the forbidden
orthonormal family. -/
theorem finiteDimensional_of_uniform_orthonormal_card_bound (k : ℕ)
    (hbound : ∀ {N : ℕ} (e : Fin N → H), Orthonormal ℝ e → N ≤ k) :
    FiniteDimensional ℝ H := by
  classical
  by_contra hFinite
  let I := Module.Free.ChooseBasisIndex ℝ H
  let b : Module.Basis I ℝ H := Module.Free.chooseBasis ℝ H
  have hIndexNotFinite : ¬ Finite I := by
    intro hI
    exact hFinite b.finiteDimensional_of_finite
  have hIndexInfinite : Infinite I := not_finite_iff_infinite.mp hIndexNotFinite
  let eNat : ℕ ↪ I := Infinite.natEmbedding I
  let v : Fin (k + 1) → H := fun i => b (eNat i)
  have hvInjective : Function.Injective (fun i : Fin (k + 1) => eNat i) := by
    intro i j hij
    exact Fin.ext (eNat.injective hij)
  have hvIndependent : LinearIndependent ℝ v := b.linearIndependent.comp _ hvInjective
  let vOrtho : Fin (k + 1) → H := InnerProductSpace.gramSchmidtNormed ℝ v
  have hvOrtho : Orthonormal ℝ vOrtho :=
    InnerProductSpace.gramSchmidtNormed_orthonormal hvIndependent
  have hcard := hbound vOrtho hvOrtho
  exact (Nat.not_succ_le_self k) hcard

/-- The same uniform bound also bounds `finrank`, after finite-dimensionality
has been established from the finite-family hypothesis. -/
theorem finrank_le_of_uniform_orthonormal_card_bound (k : ℕ)
    (hbound : ∀ {N : ℕ} (e : Fin N → H), Orthonormal ℝ e → N ≤ k) :
    FiniteDimensional ℝ H ∧ Module.finrank ℝ H ≤ k := by
  have hFinite : FiniteDimensional ℝ H :=
    finiteDimensional_of_uniform_orthonormal_card_bound k hbound
  let b : OrthonormalBasis (Fin (Module.finrank ℝ H)) ℝ H := stdOrthonormalBasis ℝ H
  exact ⟨hFinite, hbound b b.orthonormal⟩

end OperatorClockAreaBound

section AnalyticAndAsymptoticBridges

/-- Complex sequence term `exp(-2 i k / s) / (2 s² k²)` for real `s` and
natural index `k`, with the natural number cast to `ℂ`. -/
def gravitonPairTerm (s : ℝ) (k : ℕ) : ℂ :=
  Complex.exp (-2 * Complex.I * (k : ℂ) / (s : ℂ)) / (2 * (s : ℂ) ^ 2 * (k : ℂ) ^ 2)

theorem gravitonPairTerm_norm (s : ℝ) (hs : 0 < s) (k : ℕ) :
    ‖gravitonPairTerm s k‖ = (1 / (2 * s ^ 2)) * (1 / (k : ℝ) ^ 2) := by
  unfold gravitonPairTerm
  have hexpArg : (-2 * Complex.I * (k : ℂ) / (s : ℂ)) =
      (((-2 * (k : ℝ) / s : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [norm_div, hexpArg, Complex.norm_exp_ofReal_mul_I]
  have hden : ‖2 * (s : ℂ) ^ 2 * (k : ℂ) ^ 2‖ = 2 * s ^ 2 * (k : ℝ) ^ 2 := by
    rw [norm_mul, norm_mul, norm_pow, norm_pow,
      show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
      Complex.norm_real, Complex.norm_real,
      show (k : ℂ) = ((k : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num),
      Real.norm_of_nonneg hs.le,
      Real.norm_of_nonneg (Nat.cast_nonneg k)]
  rw [hden]
  ring

theorem summable_gravitonPairTerm_norm (s : ℝ) (hs : 0 < s) :
    Summable (fun k : ℕ => ‖gravitonPairTerm s k‖) := by
  simp_rw [gravitonPairTerm_norm s hs]
  exact (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).mul_left (1 / (2 * s ^ 2))

/-- The sequence `gravitonPairTerm s` is summable in `ℂ` for every real `s > 0`;
the proof uses the exact norm formula and summability of `1 / k²`. -/
theorem summable_gravitonPairTerm (s : ℝ) (hs : 0 < s) :
    Summable (gravitonPairTerm s) :=
  (summable_gravitonPairTerm_norm s hs).of_norm

/-- The real sequence `k ↦ 1 / (s³ k)` is not summable for real `s > 0`, by
reduction to divergence of the harmonic sequence. -/
theorem not_summable_perturbative_cubic_graviton_series (s : ℝ) (hs : 0 < s) :
    ¬ Summable (fun k : ℕ => (1 : ℝ) / (s ^ 3 * (k : ℝ))) := by
  intro hsum
  have hharm : Summable (fun k : ℕ => (1 : ℝ) / (k : ℝ)) := by
    have hmul := hsum.mul_left (s ^ 3)
    have hs3 : s ^ 3 ≠ 0 := pow_ne_zero 3 hs.ne'
    refine hmul.congr fun k => ?_
    by_cases hk : (k : ℝ) = 0
    · simp [hk]
    · field_simp [hs3, hk]
  exact Real.not_summable_one_div_natCast hharm

/-- Exact clock second-moment exponent relation (Chandrasekaran eq. 5.61). -/
theorem clock_second_moment_exponent_algebra (x q : ℝ)
    (h1 : 1 + x ^ 2 ≠ 0) (h2 : 1 - x ^ 2 ≠ 0) (hq : q = x ^ 2 * (2 - q)) :
    q = 2 * x ^ 2 / (1 + x ^ 2) ∧ q / (2 * (1 - q)) = x ^ 2 / (1 - x ^ 2) := by
  have hqval : q = 2 * x ^ 2 / (1 + x ^ 2) := by
    apply (eq_div_iff h1).mpr
    linarith [hq]
  refine ⟨hqval, ?_⟩
  rw [hqval]
  have h1q : 1 - 2 * x ^ 2 / (1 + x ^ 2) ≠ 0 := by
    intro hz
    have heq : (1 - x ^ 2) / (1 + x ^ 2) = 0 := by
      calc
        (1 - x ^ 2) / (1 + x ^ 2) = 1 - 2 * x ^ 2 / (1 + x ^ 2) := by
          field_simp [h1]; ring
        _ = 0 := hz
    exact h2 ((div_eq_zero_iff.mp heq).resolve_right h1)
  have hden : 2 * (1 - 2 * x ^ 2 / (1 + x ^ 2)) = 2 * (1 - x ^ 2) / (1 + x ^ 2) := by
    field_simp [h1]
    ring
  rw [hden]
  field_simp [h1, h2]

/-- Rational check of Sen's one-loop logarithmic coefficient from `q = 257 / 302`
minus the Jacobian `1 / 2` (eq. 5.68–5.69). -/
theorem sen_one_loop_log_coefficient_rat :
    ((257 : ℚ) / 302) / (2 * (1 - (257 : ℚ) / 302)) - 1 / 2 = 106 / 45 := by
  norm_num

/-- Real check of Sen's one-loop logarithmic coefficient from `q = 257 / 302`
minus the Jacobian `1 / 2` (eq. 5.68–5.69). -/
theorem sen_one_loop_log_coefficient_real :
    ((257 : ℝ) / 302) / (2 * (1 - (257 : ℝ) / 302)) - 1 / 2 = 106 / 45 := by
  norm_num

end AnalyticAndAsymptoticBridges

/-! ## Section 5: Finite-matrix polynomial and trace identities -/

section CyclotomicClockShiftLoxodromicBridge

section BifurcateHorizonCyclotomic

open InfoGeometry.Canonical.LoxodromicHorizonThreeProjectorFlow
open InfoGeometry.Physics.Algebra

/-- The transverse bifurcate Killing horizon projector `P0` equals the tripotent
zero-mode projector `projZero K3` of the longitudinal Rindler boost `K3`. -/
theorem loxodromic_projZero_eq_P0 : projZero K3 = P0 := by
  unfold projZero
  have hsq : K3 * K3 = P1 + P2 := boost_algebra.2.1
  have hsum : P1 + P0 + P2 = (1 : Matrix (Fin 4) (Fin 4) ℝ) := projectors_sum_one
  rw [hsq, ← hsum]
  abel

/-- On the concrete carrier `Fin 4 → ℝ`, the fixed vectors of the transverse
projector are exactly those with vanishing longitudinal coordinates. -/
theorem horizon_screen_fixed_iff_coordinates (v : Fin 4 → ℝ) :
    P0.mulVec v = v ↔ v 0 = 0 ∧ v 3 = 0 := by
  constructor
  · intro h
    have h0 := congrFun h 0
    have h3 := congrFun h 3
    constructor
    · simpa [P0, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using h0.symm
    · simpa [P0, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using h3.symm
  · rintro ⟨h0, h3⟩
    ext i
    fin_cases i <;> simp [P0, Matrix.mulVec, dotProduct, Fin.sum_univ_four, h0, h3]

/-- The range of the linear operator represented by `P0` is exactly its fixed
subspace, using the idempotence of the concrete transverse projector. -/
theorem horizon_screen_range_iff_fixed (v : Fin 4 → ℝ) :
    v ∈ LinearMap.range (Matrix.toLin' P0) ↔ P0.mulVec v = v := by
  constructor
  · rintro ⟨w, hw⟩
    have hP0 : P0 * P0 = P0 := projectors_idempotent.2.2
    have hmul : P0.mulVec (P0.mulVec w) = P0.mulVec w := by
      rw [Matrix.mulVec_mulVec]
      exact congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M.mulVec w) hP0
    rw [Matrix.toLin'_apply] at hw
    rw [← hw]
    exact hmul
  · intro hv
    refine ⟨v, ?_⟩
    rw [Matrix.toLin'_apply]
    exact hv

/-- The P0 range is the transverse horizon screen in coordinates: precisely
the vectors with zero longitudinal (`0` and `3`) components. -/
theorem horizon_screen_range_iff_coordinates (v : Fin 4 → ℝ) :
    v ∈ LinearMap.range (Matrix.toLin' P0) ↔ v 0 = 0 ∧ v 3 = 0 := by
  rw [horizon_screen_range_iff_fixed, horizon_screen_fixed_iff_coordinates]

/-- The concrete transverse horizon carrier selected by `P0` has real
dimension two. This is the dimension of `range (Matrix.toLin' P0)` on the
four-coordinate vector space, not a claim about a field-theoretic Hilbert
space or an infinite-dimensional horizon algebra. -/
theorem horizon_screen_range_finrank :
    Module.finrank ℝ (LinearMap.range (Matrix.toLin' P0)) = 2 := by
  rw [Matrix.toLin'_apply']
  change P0.rank = 2
  have hdiag : P0 = Matrix.diagonal (fun i : Fin 4 =>
      if i = 1 ∨ i = 2 then (1 : ℝ) else 0) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P0, Matrix.diagonal]
  rw [hdiag, Matrix.rank_diagonal]
  classical
  rw [Fintype.card_subtype]
  have hfilter :
      ({i : Fin 4 | (if i = 1 ∨ i = 2 then (1 : ℝ) else 0) ≠ 0} : Finset (Fin 4)) =
        {1, 2} := by
    ext i
    fin_cases i <;> norm_num
  rw [hfilter]
  norm_num

/-- The longitudinal boost vanishes on exactly the transverse horizon screen. -/
theorem horizon_screen_boost_kernel_iff_coordinates (v : Fin 4 → ℝ) :
    K3.mulVec v = 0 ↔ v 0 = 0 ∧ v 3 = 0 := by
  constructor
  · intro h
    have h0 := congrFun h 0
    have h3 := congrFun h 3
    constructor
    · simpa [K3, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using h3
    · simpa [K3, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using h0
  · rintro ⟨h0, h3⟩
    ext i
    fin_cases i <;> simp [K3, Matrix.mulVec, dotProduct, Fin.sum_univ_four, h0, h3]

/-- The range of the transverse projector is exactly the kernel of the
longitudinal boost, as a statement about subspaces of the concrete carrier
`Fin 4 → ℝ`. This composes the coordinate characterizations; it does not
identify the projector with a kernel on the matrix-algebra carrier. -/
theorem horizon_screen_range_iff_boost_kernel (v : Fin 4 → ℝ) :
    v ∈ LinearMap.range (Matrix.toLin' P0) ↔ K3.mulVec v = 0 := by
  rw [horizon_screen_range_iff_coordinates,
    horizon_screen_boost_kernel_iff_coordinates]

/-- The two null-sheet projectors vanish simultaneously exactly on `P0`'s
fixed vectors, giving a pointwise three-projector carrier decomposition. -/
theorem horizon_screen_null_sheets_iff_coordinates (v : Fin 4 → ℝ) :
    P1.mulVec v = 0 ∧ P2.mulVec v = 0 ↔ v 0 = 0 ∧ v 3 = 0 := by
  constructor
  · rintro ⟨h1, h2⟩
    have h10 := congrFun h1 0
    have h13 := congrFun h1 3
    have h20 := congrFun h2 0
    have h23 := congrFun h2 3
    constructor <;> simp [P1, P2, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at * <;> linarith
  · rintro ⟨h0, h3⟩
    constructor <;> ext i <;> fin_cases i <;>
      simp [P1, P2, Matrix.mulVec, dotProduct, Fin.sum_univ_four, h0, h3]

/-- On the concrete four-coordinate carrier, the transverse horizon screen
selected by `P0` is exactly the joint kernel of the two complementary
projectors `P1` and `P2`. This identifies the three-projector decomposition
at the level of vectors, rather than only identifying their coordinate
descriptions separately. -/
theorem horizon_screen_iff_null_sheet_kernel (v : Fin 4 → ℝ) :
    P0.mulVec v = v ↔ P1.mulVec v = 0 ∧ P2.mulVec v = 0 := by
  exact (horizon_screen_fixed_iff_coordinates v).trans
    (horizon_screen_null_sheets_iff_coordinates v).symm

/-- Coordinate intertwiner from the real transverse screen into the complex
four-state carrier. Its image has coordinates `(x, y, -x, -y)`. -/
def horizonScreenToAlternating (v : Fin 4 → ℝ) : Fin 4 → ℂ :=
  ![Complex.ofReal (v 1), Complex.ofReal (v 2),
    Complex.ofReal (-v 1), Complex.ofReal (-v 2)]

/-- The four-cycle shift acts on the embedded screen by the same coordinate
rotation as `J3`: `S ∘ F = F ∘ J3`. -/
theorem cyclicShift_intertwines_horizon_spin (v : Fin 4 → ℝ) :
    InfoGeometry.Algebra.FourthRootPeirceProjectors.cyclicShift.mulVec
        (horizonScreenToAlternating v) =
      horizonScreenToAlternating (J3.mulVec v) := by
  ext i
  fin_cases i <;>
    simp [horizonScreenToAlternating,
      InfoGeometry.Algebra.FourthRootPeirceProjectors.cyclicShift,
      J3, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- The complexified transverse horizon projection does not commute with the
four-state cyclic shift. The `(3,2)` matrix entry distinguishes the two
ordered products, so the horizon cut and full shift do not commute.
This is a concrete noncommutative matrix fact on `Matrix (Fin 4) (Fin 4) ℂ`;
the restricted intertwining theorem above concerns the embedded screen states. -/
theorem horizonP0_cyclicShift_noncommute :
    Matrix.map P0 Complex.ofReal *
        InfoGeometry.Algebra.FourthRootPeirceProjectors.cyclicShift ≠
      InfoGeometry.Algebra.FourthRootPeirceProjectors.cyclicShift *
        Matrix.map P0 Complex.ofReal := by
  have hLeft :
      (Matrix.map P0 Complex.ofReal *
        InfoGeometry.Algebra.FourthRootPeirceProjectors.cyclicShift) 3 2 = 0 := by
    norm_num [P0, Matrix.map_apply,
      InfoGeometry.Algebra.FourthRootPeirceProjectors.cyclicShift,
      Matrix.mul_apply, Fin.sum_univ_four]
  have hRight :
      (InfoGeometry.Algebra.FourthRootPeirceProjectors.cyclicShift *
        Matrix.map P0 Complex.ofReal) 3 2 = 1 := by
    norm_num [P0, Matrix.map_apply,
      InfoGeometry.Algebra.FourthRootPeirceProjectors.cyclicShift,
      Matrix.mul_apply, Fin.sum_univ_four]
  intro h
  have hEntry := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M 3 2) h
  rw [hLeft, hRight] at hEntry
  norm_num at hEntry

/-- The noncommutation is witnessed by a nonzero transfer corner from the
transverse horizon range into its complement. In the fixed four-state basis,
the `(3,2)` entry of `(1 - P₀) S P₀` is exactly `1`; thus compression to `P₀`
loses part of the cyclic-shift action. -/
theorem horizonP0_cyclicShift_transfer_entry :
    ((1 - Matrix.map P0 Complex.ofReal) *
        InfoGeometry.Algebra.FourthRootPeirceProjectors.cyclicShift *
        Matrix.map P0 Complex.ofReal) 3 2 = 1 := by
  norm_num [P0, Matrix.map_apply,
    InfoGeometry.Algebra.FourthRootPeirceProjectors.cyclicShift,
    Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply, Fin.sum_univ_four]

/-- Consequently, the cyclic-shift transfer corner out of the horizon
projection is nonzero. This is the concrete leakage term appearing in the
general compression-adjoint defect identity. -/
theorem horizonP0_cyclicShift_transfer_nonzero :
    (1 - Matrix.map P0 Complex.ofReal) *
        InfoGeometry.Algebra.FourthRootPeirceProjectors.cyclicShift *
        Matrix.map P0 Complex.ofReal ≠ 0 := by
  intro h
  have hEntry := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M 3 2) h
  rw [horizonP0_cyclicShift_transfer_entry] at hEntry
  norm_num at hEntry

/-- The complexified transverse horizon projection is the sum of the `i` and
`-1` Fourier spectral projectors of the four-state degree clock. Thus `P₀`
selects exactly clock sectors 1 and 2 in the fixed coordinate order. -/
theorem horizonP0_eq_middle_degreeClock_projectors :
    Matrix.map P0 Complex.ofReal =
      InfoGeometry.Algebra.FourthRootPeirceProjectors.projector
          InfoGeometry.Algebra.FourthRootPeirceProjectors.degreeClock 1 +
        InfoGeometry.Algebra.FourthRootPeirceProjectors.projector
          InfoGeometry.Algebra.FourthRootPeirceProjectors.degreeClock 2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [P0, Matrix.map_apply,
      InfoGeometry.Algebra.FourthRootPeirceProjectors.projector,
      InfoGeometry.Algebra.FourthRootPeirceProjectors.degreeClock,
      InfoGeometry.Algebra.FourthRootPeirceProjectors.phase,
      Matrix.diagonal, Matrix.mul_apply, Matrix.one_apply,
      Fin.sum_univ_four, pow_succ, Complex.I_mul_I]

/-- The four-state shift transports the two clock sectors selected by `P₀`
to sectors 2 and 3. This records the precise clock-sector destination of the
transverse horizon cut under the noncommuting shift action. -/
theorem cyclicShift_transports_horizonP0_to_sectors_two_three :
    InfoGeometry.Algebra.FourthRootPeirceProjectors.cyclicShift *
        Matrix.map P0 Complex.ofReal =
      (InfoGeometry.Algebra.FourthRootPeirceProjectors.projector
          InfoGeometry.Algebra.FourthRootPeirceProjectors.degreeClock 2 +
        InfoGeometry.Algebra.FourthRootPeirceProjectors.projector
          InfoGeometry.Algebra.FourthRootPeirceProjectors.degreeClock 3) *
        InfoGeometry.Algebra.FourthRootPeirceProjectors.cyclicShift := by
  rw [horizonP0_eq_middle_degreeClock_projectors]
  calc
    _ = InfoGeometry.Algebra.FourthRootPeirceProjectors.cyclicShift *
          InfoGeometry.Algebra.FourthRootPeirceProjectors.projector
            InfoGeometry.Algebra.FourthRootPeirceProjectors.degreeClock 1 +
        InfoGeometry.Algebra.FourthRootPeirceProjectors.cyclicShift *
          InfoGeometry.Algebra.FourthRootPeirceProjectors.projector
            InfoGeometry.Algebra.FourthRootPeirceProjectors.degreeClock 2 := by
          rw [mul_add]
    _ = InfoGeometry.Algebra.FourthRootPeirceProjectors.projector
          InfoGeometry.Algebra.FourthRootPeirceProjectors.degreeClock 2 *
            InfoGeometry.Algebra.FourthRootPeirceProjectors.cyclicShift +
        InfoGeometry.Algebra.FourthRootPeirceProjectors.projector
          InfoGeometry.Algebra.FourthRootPeirceProjectors.degreeClock 3 *
            InfoGeometry.Algebra.FourthRootPeirceProjectors.cyclicShift := by
          rw [InfoGeometry.Algebra.FourthRootPeirceProjectors.cyclicShift_projector 1,
            InfoGeometry.Algebra.FourthRootPeirceProjectors.cyclicShift_projector 2]
          rw [show (1 : Fin 4) + 1 = 2 by decide,
            show (2 : Fin 4) + 1 = 3 by decide]
    _ = _ := by
      simpa only [show (1 : Fin 4) + 1 = 2 by decide,
        show (2 : Fin 4) + 1 = 3 by decide] using
        (add_mul
          (InfoGeometry.Algebra.FourthRootPeirceProjectors.projector
            InfoGeometry.Algebra.FourthRootPeirceProjectors.degreeClock 2)
          (InfoGeometry.Algebra.FourthRootPeirceProjectors.projector
            InfoGeometry.Algebra.FourthRootPeirceProjectors.degreeClock 3)
          InfoGeometry.Algebra.FourthRootPeirceProjectors.cyclicShift).symm

/-- Change from clock coordinates `(t, x, y, z)` to the null-sheet basis
`(t + z, x, y, t - z)`. This explicit complex matrix is invertible but is
not asserted to be unitary. -/
def horizonNullClockBasis : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1, 0, 0, 1; 0, 1, 0, 0; 0, 0, 1, 0; 1, 0, 0, -1]

/-- The inverse coordinate map, with the half-sum and half-difference in the
longitudinal coordinates. -/
def clockHorizonBasis : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1 / 2, 0, 0, 1 / 2; 0, 1, 0, 0; 0, 0, 1, 0; 1 / 2, 0, 0, -1 / 2]

theorem clockHorizonBasis_mul_horizonNullClockBasis :
    clockHorizonBasis * horizonNullClockBasis = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [clockHorizonBasis, horizonNullClockBasis, Matrix.mul_apply,
      Fin.sum_univ_four] <;> norm_num

theorem horizonNullClockBasis_mul_clockHorizonBasis :
    horizonNullClockBasis * clockHorizonBasis = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [clockHorizonBasis, horizonNullClockBasis, Matrix.mul_apply,
      Fin.sum_univ_four] <;> norm_num

/-- In clock coordinates the outgoing null-sheet projector `P₁` is precisely
the degree-clock Fourier projector for eigenvalue `1`. -/
theorem horizonP1_conjugates_to_degreeClock_sector0 :
    clockHorizonBasis * Matrix.map P1 Complex.ofReal * horizonNullClockBasis =
      InfoGeometry.Algebra.FourthRootPeirceProjectors.projector
        InfoGeometry.Algebra.FourthRootPeirceProjectors.degreeClock 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [clockHorizonBasis, horizonNullClockBasis, P1, Matrix.map_apply,
      InfoGeometry.Algebra.FourthRootPeirceProjectors.projector,
      InfoGeometry.Algebra.FourthRootPeirceProjectors.degreeClock,
      InfoGeometry.Algebra.FourthRootPeirceProjectors.phase,
      Matrix.diagonal, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Fin.sum_univ_four, pow_succ, Complex.I_mul_I] <;> norm_num

set_option maxHeartbeats 500000
/-- In clock coordinates the ingoing null-sheet projector `P₂` is precisely
the degree-clock Fourier projector for eigenvalue `-i`. -/
theorem horizonP2_conjugates_to_degreeClock_sector3 :
    clockHorizonBasis * Matrix.map P2 Complex.ofReal * horizonNullClockBasis =
      InfoGeometry.Algebra.FourthRootPeirceProjectors.projector
        InfoGeometry.Algebra.FourthRootPeirceProjectors.degreeClock 3 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [clockHorizonBasis, horizonNullClockBasis, P2, Matrix.map_apply,
      InfoGeometry.Algebra.FourthRootPeirceProjectors.projector,
      InfoGeometry.Algebra.FourthRootPeirceProjectors.degreeClock,
      InfoGeometry.Algebra.FourthRootPeirceProjectors.phase,
      Matrix.diagonal, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Fin.sum_univ_four, pow_succ, Complex.I_mul_I] <;> norm_num
set_option maxHeartbeats 500000
/-- The same invertible change of coordinates leaves the transverse horizon
projector equal to the sum of the two middle degree-clock sectors. -/
theorem horizonP0_conjugates_to_middle_degreeClock_sectors :
    clockHorizonBasis * Matrix.map P0 Complex.ofReal * horizonNullClockBasis =
      InfoGeometry.Algebra.FourthRootPeirceProjectors.projector
          InfoGeometry.Algebra.FourthRootPeirceProjectors.degreeClock 1 +
        InfoGeometry.Algebra.FourthRootPeirceProjectors.projector
          InfoGeometry.Algebra.FourthRootPeirceProjectors.degreeClock 2 := by
  rw [horizonP0_eq_middle_degreeClock_projectors]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [clockHorizonBasis, horizonNullClockBasis,
      InfoGeometry.Algebra.FourthRootPeirceProjectors.projector,
      InfoGeometry.Algebra.FourthRootPeirceProjectors.degreeClock,
      InfoGeometry.Algebra.FourthRootPeirceProjectors.phase,
      Matrix.diagonal, Matrix.mul_apply, Matrix.vecMul,
      dotProduct, Fin.sum_univ_four, pow_succ,
      Complex.I_mul_I]

/-- In the same clock basis, the complexified longitudinal boost is the
difference of the two outer Fourier-sector projectors. Consequently its zero
mode is the middle-sector projector identified above as `P0`. -/
theorem horizonK3_conjugates_to_outer_clock_grading :
    clockHorizonBasis * Matrix.map K3 Complex.ofReal * horizonNullClockBasis =
      InfoGeometry.Algebra.FourthRootPeirceProjectors.projector
          InfoGeometry.Algebra.FourthRootPeirceProjectors.degreeClock 0 -
        InfoGeometry.Algebra.FourthRootPeirceProjectors.projector
          InfoGeometry.Algebra.FourthRootPeirceProjectors.degreeClock 3 := by
  have hmap : Matrix.map (P1 - P2) Complex.ofReal =
      Matrix.map P1 Complex.ofReal - Matrix.map P2 Complex.ofReal := by
    ext i j
    simp [Matrix.map_apply]
  calc
    clockHorizonBasis * Matrix.map K3 Complex.ofReal * horizonNullClockBasis =
        clockHorizonBasis *
          (Matrix.map P1 Complex.ofReal - Matrix.map P2 Complex.ofReal) *
          horizonNullClockBasis := by
            rw [boost_algebra.1, hmap]
    _ = (clockHorizonBasis * Matrix.map P1 Complex.ofReal * horizonNullClockBasis) -
        (clockHorizonBasis * Matrix.map P2 Complex.ofReal * horizonNullClockBasis) := by
          noncomm_ring
    _ = _ := by rw [horizonP1_conjugates_to_degreeClock_sector0,
      horizonP2_conjugates_to_degreeClock_sector3]

/-- On `ℂ⁴`, the kernel of the boost matrix in clock coordinates is exactly
the image of the middle-sector projector, which is the conjugate of `P0`.
This is the finite-dimensional zero-mode statement for the horizon center. -/
theorem horizon_clock_boost_kernel_eq_middle_sector_range (v : Fin 4 → ℂ) :
    (clockHorizonBasis * Matrix.map K3 Complex.ofReal * horizonNullClockBasis).mulVec v = 0 ↔
      (clockHorizonBasis * Matrix.map P0 Complex.ofReal * horizonNullClockBasis).mulVec v = v := by
  rw [horizonK3_conjugates_to_outer_clock_grading,
    horizonP0_conjugates_to_middle_degreeClock_sectors]
  let E0 := InfoGeometry.Algebra.FourthRootPeirceProjectors.projector
    InfoGeometry.Algebra.FourthRootPeirceProjectors.degreeClock (0 : Fin 4)
  let E1 := InfoGeometry.Algebra.FourthRootPeirceProjectors.projector
    InfoGeometry.Algebra.FourthRootPeirceProjectors.degreeClock (1 : Fin 4)
  let E2 := InfoGeometry.Algebra.FourthRootPeirceProjectors.projector
    InfoGeometry.Algebra.FourthRootPeirceProjectors.degreeClock (2 : Fin 4)
  let E3 := InfoGeometry.Algebra.FourthRootPeirceProjectors.projector
    InfoGeometry.Algebra.FourthRootPeirceProjectors.degreeClock (3 : Fin 4)
  have h00 : E0 * E0 = E0 := by
    simpa [E0] using
      InfoGeometry.Algebra.FourthRootPeirceProjectors.projector_mul
        InfoGeometry.Algebra.FourthRootPeirceProjectors.degreeClock
        InfoGeometry.Algebra.FourthRootPeirceProjectors.degreeClock_fourth 0 0
  have h03 : E0 * E3 = 0 := by
    simpa [E0, E3] using
      InfoGeometry.Algebra.FourthRootPeirceProjectors.projector_mul
        InfoGeometry.Algebra.FourthRootPeirceProjectors.degreeClock
        InfoGeometry.Algebra.FourthRootPeirceProjectors.degreeClock_fourth 0 3
  have h30 : E3 * E0 = 0 := by
    simpa [E0, E3] using
      InfoGeometry.Algebra.FourthRootPeirceProjectors.projector_mul
        InfoGeometry.Algebra.FourthRootPeirceProjectors.degreeClock
        InfoGeometry.Algebra.FourthRootPeirceProjectors.degreeClock_fourth 3 0
  have h33 : E3 * E3 = E3 := by
    simpa [E3] using
      InfoGeometry.Algebra.FourthRootPeirceProjectors.projector_mul
        InfoGeometry.Algebra.FourthRootPeirceProjectors.degreeClock
        InfoGeometry.Algebra.FourthRootPeirceProjectors.degreeClock_fourth 3 3
  have hsum : E0 + E1 + E2 + E3 = 1 := by
    simpa [E0, E1, E2, E3, Fin.sum_univ_four, add_assoc] using
      (InfoGeometry.Algebra.FourthRootPeirceProjectors.projector_sum
        InfoGeometry.Algebra.FourthRootPeirceProjectors.degreeClock)
  constructor
  · intro h
    have heq : E0.mulVec v = E3.mulVec v := by
      apply sub_eq_zero.mp
      simpa [Matrix.sub_mulVec] using h
    have h0 : E0.mulVec v = 0 := by
      have hh := congrArg E0.mulVec heq
      rw [Matrix.mulVec_mulVec, h00, Matrix.mulVec_mulVec, h03] at hh
      simpa using hh
    have h3 : E3.mulVec v = 0 := by
      have hh := congrArg E3.mulVec heq
      rw [Matrix.mulVec_mulVec, h30, Matrix.mulVec_mulVec, h33] at hh
      simpa using hh.symm
    have hs := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M.mulVec v) hsum
    simpa [Matrix.add_mulVec, Matrix.one_mulVec, h0, h3] using hs
  · intro h
    have hs := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M.mulVec v) hsum
    have hmid : E1.mulVec v + E2.mulVec v = v := by
      simpa [Matrix.add_mulVec] using h
    have houter : E0.mulVec v + E3.mulVec v = 0 := by
      rw [Matrix.add_mulVec, Matrix.add_mulVec, Matrix.add_mulVec,
        Matrix.one_mulVec] at hs
      linear_combination hs - hmid
    have h0 : E0.mulVec v = 0 := by
      have hh := congrArg E0.mulVec houter
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, h00,
        Matrix.mulVec_mulVec, h03] at hh
      simpa using hh
    have h3 : E3.mulVec v = 0 := by
      have hh := congrArg E3.mulVec houter
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, h30,
        Matrix.mulVec_mulVec, h33] at hh
      simpa using hh
    rw [Matrix.sub_mulVec, h0, h3]
    simp
set_option maxHeartbeats 200000

/-- Squaring the four-cycle shift on the embedded horizon screen is the
negative of the embedded transverse projector action: `S² F = -F P0`. -/
theorem cyclicShift_sq_on_horizon_screen (v : Fin 4 → ℝ) :
    (InfoGeometry.Algebra.FourthRootPeirceProjectors.cyclicShift ^ 2).mulVec
        (horizonScreenToAlternating v) =
      -horizonScreenToAlternating (P0.mulVec v) := by
  rw [pow_two, ← Matrix.mulVec_mulVec,
    cyclicShift_intertwines_horizon_spin,
    cyclicShift_intertwines_horizon_spin]
  have hJ2 : J3 * J3 = -P0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [J3, P0, Matrix.mul_apply, Fin.sum_univ_four]
  rw [Matrix.mulVec_mulVec, hJ2, Matrix.neg_mulVec]
  simp [horizonScreenToAlternating]

/-- Every `P0`-fixed vector maps to a `−1` eigenvector of the square of the
cyclic shift. This proves inclusion in that eigenspace; it does not assert
surjectivity onto the full complex eigenspace. -/
theorem cyclicShift_sq_eq_neg_on_horizon_fixed_vectors
    (v : Fin 4 → ℝ) (hfix : P0.mulVec v = v) :
    (InfoGeometry.Algebra.FourthRootPeirceProjectors.cyclicShift ^ 2).mulVec
        (horizonScreenToAlternating v) = -horizonScreenToAlternating v := by
  rw [cyclicShift_sq_on_horizon_screen, hfix]

/-- The coordinate intertwiner is injective on the horizon screen. -/
theorem horizonScreenToAlternating_injective_on_fixed_vectors
    (v w : Fin 4 → ℝ) (hv : P0.mulVec v = v) (hw : P0.mulVec w = w)
    (hmap : horizonScreenToAlternating v = horizonScreenToAlternating w) :
    v = w := by
  have hvc := (horizon_screen_fixed_iff_coordinates v).mp hv
  have hwc := (horizon_screen_fixed_iff_coordinates w).mp hw
  have h1 : v 1 = w 1 := by
    have h := congrFun hmap 0
    exact Complex.ofReal_injective (by simpa [horizonScreenToAlternating] using h)
  have h2 : v 2 = w 2 := by
    have h := congrFun hmap 1
    exact Complex.ofReal_injective (by simpa [horizonScreenToAlternating] using h)
  ext i
  fin_cases i
  · exact hvc.1.trans hwc.1.symm
  · exact h1
  · exact h2
  · exact hvc.2.trans hwc.2.symm

/-! ## Source equations (3.63)–(3.64): corner variation -/

/-- The two corner-charge variation form, expressed in average and relative
coordinates. Here `dGammaR` and `dGammaL` are independent real tangent
coordinates; the common and relative charge components reuse the existing
two-sheet decomposition. This is the pointwise finite-dimensional variation
identity, before imposing the matching condition `kPlus = kMinus`. -/
theorem source_3_64_corner_variation_decomposition
    (kPlus kMinus dGammaR dGammaL : ℝ) :
    InfoGeometry.Quantum.ChiralRelativeModularBerezinianBridge.commonScale
        kPlus kMinus * (dGammaR - dGammaL) +
      InfoGeometry.Quantum.ChiralRelativeModularBerezinianBridge.relativeScale
        kPlus kMinus * (dGammaR + dGammaL) =
      kPlus * dGammaR - kMinus * dGammaL := by
  dsimp [InfoGeometry.Quantum.ChiralRelativeModularBerezinianBridge.commonScale,
    InfoGeometry.Quantum.ChiralRelativeModularBerezinianBridge.relativeScale]
  ring

/-- Under the matching condition `ΔK = 0` (`kPlus = kMinus`), the source
corner variation reduces to the common charge multiplying the relative boost
variation `dGammaR - dGammaL`. -/
theorem source_3_64_matched_corner_variation
    (k dGammaR dGammaL : ℝ) :
    InfoGeometry.Quantum.ChiralRelativeModularBerezinianBridge.commonScale k k *
        (dGammaR - dGammaL) = k * dGammaR - k * dGammaL := by
  dsimp [InfoGeometry.Quantum.ChiralRelativeModularBerezinianBridge.commonScale]
  ring

/-- Source equation (A.28), as equality of real linear functionals on the
two-coordinate tangent space `(δλ, δγ)`. The right-hand side is the linear
functional induced by the difference coordinate `λ - γ`; the left-hand side
is the corner one-form `-K δλ + K δγ`. -/
theorem source_A_28_corner_potential_one_form (K : ℝ) :
    (-K) • LinearMap.fst ℝ ℝ ℝ +
        K • LinearMap.snd ℝ ℝ ℝ =
      (-K) • (LinearMap.fst ℝ ℝ ℝ -
        LinearMap.snd ℝ ℝ ℝ) := by
  apply LinearMap.ext
  intro variation
  rcases variation with ⟨dLambda, dGamma⟩
  simp [LinearMap.fst, LinearMap.snd]
  ring

/-- The outgoing null-cone projector `P1` equals `projPos K3`. -/
theorem loxodromic_projPos_eq_P1 : projPos K3 = P1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [projPos, K3, P1]

/-- The ingoing null-cone projector `P2` equals `projNeg K3`. -/
theorem loxodromic_projNeg_eq_P2 : projNeg K3 = P2 := by
  ext i j
  fin_cases i <;> fin_cases j
  all_goals simp [projNeg, K3, P2]
  all_goals norm_num

/-- Because `K3 ^ 3 = K3`, the Rindler boost satisfies the master 25-potent
cyclotomic operator equation `K3 ^ 25 = K3`. -/
theorem loxodromic_K3_master25 : K3 ^ 25 = K3 := by
  have h3 : K3 ^ 3 = K3 := by
    simpa [pow_succ, pow_one, mul_assoc] using boost_algebra.2.2
  have hpow : ∀ n : ℕ, K3 ^ (2 * n + 1) = K3 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        K3 ^ (2 * (n + 1) + 1) = K3 ^ (2 * n + 1) * K3 * K3 := by
          rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 1 + 1 by omega, pow_succ, pow_succ]
        _ = K3 * K3 * K3 := by rw [ih]
        _ = K3 := boost_algebra.2.2
  exact hpow 12

/-- Operator-lifted 12th cyclotomic identity `Φ₁₂(K3) = K3^4 - K3^2 + 1 = 1`
on the longitudinal Rindler boost `K3`. -/
theorem loxodromic_K3_phi12_eq_one : K3 ^ 4 - K3 ^ 2 + 1 = 1 := by
  have h4 : K3 ^ 4 = K3 ^ 2 := by
    have h3 : K3 ^ 3 = K3 := by
      simpa [pow_succ, pow_one, mul_assoc] using boost_algebra.2.2
    calc
      K3 ^ 4 = K3 ^ 3 * K3 := by rw [pow_succ]
      _ = K3 * K3 := by rw [h3]
      _ = K3 ^ 2 := by rw [pow_two]
  rw [h4, sub_self, zero_add]

/-- On the transverse horizon sector `P0`, the spin generator `J3` satisfies the
quadratic relation `J3^2 + P0 = 0`, and globally satisfies `X · Φ₄(X) = 0`. -/
theorem loxodromic_J3_phi4_on_P0 :
    J3 ^ 2 + P0 = 0 ∧ J3 * (J3 ^ 2 + 1) = 0 := by
  have h2 : J3 ^ 2 = -P0 := by simpa [pow_two] using spin_algebra.1
  have h3 : J3 ^ 3 = -J3 := by
    simpa [pow_succ, pow_one, mul_assoc] using spin_algebra.2
  refine ⟨?_, ?_⟩
  · rw [h2, neg_add_cancel]
  · calc
      J3 * (J3 ^ 2 + 1) = J3 ^ 3 + J3 := by noncomm_ring
      _ = -J3 + J3 := by rw [h3]
      _ = 0 := neg_add_cancel J3

/-- Because `J3 ^ 3 = -J3`, we have `J3 ^ 5 = J3`, hence `J3 ^ 25 = J3`. -/
theorem loxodromic_J3_master25 : J3 ^ 25 = J3 := by
  have h3 : J3 ^ 3 = -J3 := by
    simpa [pow_succ, pow_one, mul_assoc] using spin_algebra.2
  have h5 : J3 ^ 5 = J3 := by
    calc
      J3 ^ 5 = J3 ^ 3 * J3 ^ 2 := by rw [← pow_add]
      _ = (-J3) * J3 ^ 2 := by rw [h3]
      _ = -(J3 ^ 3) := by noncomm_ring
      _ = -(-J3) := by rw [h3]
      _ = J3 := neg_neg J3
  have hpow : ∀ n : ℕ, J3 ^ (4 * n + 1) = J3 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        J3 ^ (4 * (n + 1) + 1) = J3 ^ (4 * n + 1) * J3 ^ 4 := by
          rw [show 4 * (n + 1) + 1 = (4 * n + 1) + 4 by omega, pow_add]
        _ = J3 * J3 ^ 4 := by rw [ih]
        _ = J3 ^ 5 := by noncomm_ring
        _ = J3 := h5
  exact hpow 6

end BifurcateHorizonCyclotomic

section FourthRootClockShiftPhi8

open InfoGeometry.Algebra.FourthRootPeirceProjectors

/-- The Sylvester clock-shift product `C * S` in the `q = i` fourth-root Heisenberg
representation (`FourthRootClockShift`). -/
def clockShiftProd : Matrix (Fin 4) (Fin 4) ℂ := degreeClock * cyclicShift

/-- In the concrete four-state `q = i` Weyl-Heisenberg representation, the
clock-shift product has fourth power `-1`, so it is an operator root of
`Φ₈(X) = X^4 + 1`. This matrix identity is checked on its entries. -/
theorem clockShiftProd_pow_four : clockShiftProd ^ 4 = -1 := by
  unfold clockShiftProd
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [degreeClock, cyclicShift, phase, pow_succ, Matrix.mul_apply,
      Fin.sum_univ_succ, Complex.I_mul_I]

theorem clockShiftProd_phi8 : clockShiftProd ^ 4 + 1 = 0 := by
  rw [clockShiftProd_pow_four, neg_add_cancel]

theorem clockShiftProd_pow_eight : clockShiftProd ^ 8 = 1 := by
  calc
    clockShiftProd ^ 8 = (clockShiftProd ^ 4) ^ 2 := by rw [← pow_mul]
    _ = (-1) ^ 2 := by rw [clockShiftProd_pow_four]
    _ = 1 := by simp

theorem clockShiftProd_master25 : clockShiftProd ^ 25 = clockShiftProd := by
  calc
    clockShiftProd ^ 25 = (clockShiftProd ^ 8) ^ 3 * clockShiftProd := by
      rw [← pow_mul, ← pow_succ]
    _ = clockShiftProd := by rw [clockShiftProd_pow_eight, one_pow, one_mul]

/-- By contrast, any two *commuting* order-4 elements in any ring satisfy `(c * s)^4 = 1`:
the operator root of `Φ₈(X) = X^4 + 1` is genuinely noncommutative in origin. -/
theorem commuting_order_four_mul_pow_four {R : Type*} [Ring R] (c s : R)
    (hc : c ^ 4 = 1) (hs : s ^ 4 = 1) (hcomm : Commute c s) :
    (c * s) ^ 4 = 1 := by
  rw [hcomm.mul_pow, hc, hs, one_mul]

end FourthRootClockShiftPhi8

section TripartiteLoxodromicBoostBridge

open InfoGeometry.GrandUnification.Matrix2KANPauliChain
open InfoGeometry.Algebra.IwasawaCyclotomics

theorem APart_trace_eq (t : ℝ) :
    Matrix.trace (APart t) = Real.exp t + Real.exp (-t) := by
  simp [APart, Matrix.trace, Fin.sum_univ_two]

theorem APart_trace_sq_eq (η : ℝ) :
    Matrix.trace (APart (η / 2)) ^ 2 = (1 + Real.exp η) ^ 2 / Real.exp η := by
  rw [APart_trace_eq, Real.exp_neg]
  have hexp : Real.exp η = Real.exp (η / 2) * Real.exp (η / 2) := by
    rw [← Real.exp_add, add_halves]
  have hne : Real.exp (η / 2) ≠ 0 := Real.exp_ne_zero _
  rw [hexp]
  field_simp [hne]
  ring

/-- The inverse Möbius trace ratio `4 / (Tr(A(η/2))² / det(A(η/2)))` of the hyperbolic
Iwasawa generator equals Chandrasekaran's eq. (5.29) boost factor `4 λ (1 - λ) = 1 - tanh²(η/2)`. -/
theorem four_div_APart_traceRatio_eq_eq529 (η : ℝ) :
    4 / (Matrix.trace (APart (η / 2)) ^ 2 / (APart (η / 2)).det) =
        (4 * Real.exp η) / (1 + Real.exp η) ^ 2 ∧
      4 / (Matrix.trace (APart (η / 2)) ^ 2 / (APart (η / 2)).det) =
        4 * boostCrossRatio η * (1 - boostCrossRatio η) ∧
      4 / (Matrix.trace (APart (η / 2)) ^ 2 / (APart (η / 2)).det) =
        1 - Real.tanh (η / 2) ^ 2 := by
  have hratio : 4 / (Matrix.trace (APart (η / 2)) ^ 2 / (APart (η / 2)).det) =
      (4 * Real.exp η) / (1 + Real.exp η) ^ 2 := by
    rw [APart_det, div_one, APart_trace_sq_eq]
    have h1 : 1 + Real.exp η ≠ 0 := by linarith [Real.exp_pos η]
    have he : Real.exp η ≠ 0 := Real.exp_ne_zero η
    field_simp [h1, he]
  have h529 := chandrasekaran_eq529_identities η
  exact ⟨hratio, hratio.trans h529.1, hratio.trans h529.2.2⟩

/-- The normalized hyperbolic Iwasawa trace discriminant `Δ / Tr²` equals the square
of Ray's tripod asymmetry `κ² = (2λ - 1)² = tanh²(η / 2)`. -/
theorem APart_discriminant_div_traceSq_eq_kappaSq (η : ℝ) :
    traceDiscriminant (APart (η / 2)) / Matrix.trace (APart (η / 2)) ^ 2 =
        (2 * boostCrossRatio η - 1) ^ 2 ∧
      traceDiscriminant (APart (η / 2)) / Matrix.trace (APart (η / 2)) ^ 2 =
        Real.tanh (η / 2) ^ 2 := by
  have hdisc : traceDiscriminant (APart (η / 2)) =
      (Real.exp (η / 2) - Real.exp (-(η / 2))) ^ 2 := APart_discriminant (η / 2)
  have htr : Matrix.trace (APart (η / 2)) =
      Real.exp (η / 2) + Real.exp (-(η / 2)) := APart_trace_eq (η / 2)
  have htanh : traceDiscriminant (APart (η / 2)) / Matrix.trace (APart (η / 2)) ^ 2 =
      Real.tanh (η / 2) ^ 2 := by
    rw [hdisc, htr, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have hpos1 : Real.exp (η / 2) + Real.exp (-(η / 2)) ≠ 0 := by
      linarith [Real.exp_pos (η / 2), Real.exp_pos (-(η / 2))]
    field_simp [hpos1]
  have hkappa : (2 * boostCrossRatio η - 1) ^ 2 = Real.tanh (η / 2) ^ 2 := by
    rw [boost_asymmetry_eq_neg_tanh]
    ring
  exact ⟨htanh.trans hkappa.symm, htanh⟩

end TripartiteLoxodromicBoostBridge

end CyclotomicClockShiftLoxodromicBridge

end InfoGeometry.Canonical.NullConeP0HorizonIntertwiningBridge
