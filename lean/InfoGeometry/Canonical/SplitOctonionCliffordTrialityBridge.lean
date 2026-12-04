/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Algebra.SplitOctonionTriality
import InfoGeometry.Canonical.CanonicalZornIntegralTrialityEquivariance
import InfoGeometry.Canonical.ZornInfinitesimalTriality
import InfoGeometry.Lie.SplitOctonionCliffordAction
import InfoGeometry.Canonical.CanonicalZornNullProjectiveBoundaryBridge

/-!
# Split-octonion internal axis triality, Clifford, regular-action, and Cartan bridge

This module connects the existing split-octonion, Clifford, infinitesimal
triality, integral lattice, and Cartan triality owners without conflating
distinct structures:

* The internal cyclic permutation of the three Zorn axes (`integralAxisCycle`
  on `IntegralZorn`, `canonicalAxisCycle` on `CanonicalZorn = ZornMatrix ℝ`,
  and `trialityCarrierAxisCycle` on `TrialityCarrier`) is strictly distinguished
  from outer Cartan `(8v, 8s, 8c)` triality (`InfoGeometry.Algebra.SplitOctonionTriality.cycle`).
* The 7-dimensional `Imaginary` Clifford representation on 8-dimensional
  `CanonicalZorn` (`splitOctonionLeftCliffordRepresentation`) is strictly
  distinguished from the 8-dimensional `ZornMatrix ℝ` Clifford representation on
  16-dimensional `DiracSpinor16` (`diracGammaLinear`), and related explicitly on
  the trace-zero imaginary hyperplane.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Canonical.SplitOctonionCliffordTrialityBridge

open CanonicalZornIntegralTrialityEquivariance
open IntegralZornII44Bridge
open CanonicalZornRealSpin44
open CanonicalZornIntegralSpinTrialityClosure
open CanonicalZornCompositionTriality
open CanonicalZornOuterTrialityGroup
open InfoGeometry.Canonical.CanonicalZornTrialitySpinEquivariance
open InfoGeometry.Canonical.CanonicalZornNullProjectiveBoundaryBridge
open InfoGeometry.Canonical.ZornInfinitesimalTriality
open InfoGeometry.Lie.SplitOctonionImaginaryAction
open InfoGeometry.Algebra.Zorn.KingdonCanonicalBridge
open InfoGeometry.Algebra.Zorn.G2TrifactorSU3

/-! ## Internal Zorn-axis cycle on `CanonicalZorn = ZornMatrix ℝ` -/

/-- Cyclic permutation of the three off-diagonal coordinate axes on
`CanonicalZorn = ZornMatrix ℝ`. -/
def canonicalAxisCycleLinear : CanonicalZorn →ₗ[ℝ] CanonicalZorn where
  toFun X :=
    { a := X.a
      b := X.b
      x := ![X.x 1, X.x 2, X.x 0]
      y := ![X.y 1, X.y 2, X.y 0] }
  map_add' X Y := by
    apply InfoGeometry.Canonical.ZornMatrix.ext
    · rfl
    · rfl
    · funext i
      fin_cases i <;> rfl
    · funext i
      fin_cases i <;> rfl
  map_smul' r X := by
    apply InfoGeometry.Canonical.ZornMatrix.ext
    · rfl
    · rfl
    · funext i
      fin_cases i <;> rfl
    · funext i
      fin_cases i <;> rfl

theorem canonicalAxisCycleLinear_order_three (X : CanonicalZorn) :
    canonicalAxisCycleLinear
      (canonicalAxisCycleLinear (canonicalAxisCycleLinear X)) = X := by
  apply InfoGeometry.Canonical.ZornMatrix.ext
  · rfl
  · rfl
  · funext i
    fin_cases i <;> rfl
  · funext i
    fin_cases i <;> rfl

/-- The internal axis cycle on `CanonicalZorn` as an `ℝ`-linear equivalence of
order three. -/
def canonicalAxisCycle : CanonicalZorn ≃ₗ[ℝ] CanonicalZorn where
  toFun := canonicalAxisCycleLinear
  invFun X := canonicalAxisCycleLinear (canonicalAxisCycleLinear X)
  left_inv := canonicalAxisCycleLinear_order_three
  right_inv := canonicalAxisCycleLinear_order_three
  map_add' := canonicalAxisCycleLinear.map_add
  map_smul' := canonicalAxisCycleLinear.map_smul

theorem canonicalAxisCycle_order_three (X : CanonicalZorn) :
    canonicalAxisCycle (canonicalAxisCycle (canonicalAxisCycle X)) = X :=
  canonicalAxisCycleLinear_order_three X

@[simp] theorem canonicalAxisCycle_a (X : CanonicalZorn) :
    (canonicalAxisCycle X).a = X.a := rfl

@[simp] theorem canonicalAxisCycle_b (X : CanonicalZorn) :
    (canonicalAxisCycle X).b = X.b := rfl

@[simp] theorem canonicalAxisCycle_x (X : CanonicalZorn) :
    (canonicalAxisCycle X).x = ![X.x 1, X.x 2, X.x 0] := rfl

@[simp] theorem canonicalAxisCycle_y (X : CanonicalZorn) :
    (canonicalAxisCycle X).y = ![X.y 1, X.y 2, X.y 0] := rfl

@[simp] theorem canonicalAxisCycle_one :
    canonicalAxisCycle (1 : CanonicalZorn) = 1 := by
  apply InfoGeometry.Canonical.ZornMatrix.ext
  · rfl
  · rfl
  · funext i
    fin_cases i <;> rfl
  · funext i
    fin_cases i <;> rfl

theorem canonicalAxisCycle_zornConj (X : CanonicalZorn) :
    canonicalAxisCycle (InfoGeometry.Canonical.ZornClifford.zornConj X) =
      InfoGeometry.Canonical.ZornClifford.zornConj (canonicalAxisCycle X) := by
  apply InfoGeometry.Canonical.ZornMatrix.ext
  · rfl
  · rfl
  · funext i
    fin_cases i <;> rfl
  · funext i
    fin_cases i <;> rfl

/-- `canonicalAxisCycle` preserves the canonical nonassociative product `zMul`. -/
theorem canonicalAxisCycle_zMul (X Y : CanonicalZorn) :
    canonicalAxisCycle (zMul X Y) =
      zMul (canonicalAxisCycle X) (canonicalAxisCycle Y) := by
  apply InfoGeometry.Canonical.ZornMatrix.ext
  · simp [zMul, InfoGeometry.Canonical.ZornMatrix.dot]
    ring
  · simp [zMul, InfoGeometry.Canonical.ZornMatrix.dot]
    ring
  · funext i
    fin_cases i <;>
      simp [zMul, InfoGeometry.Canonical.ZornMatrix.cross]
  · funext i
    fin_cases i <;>
      simp [zMul, InfoGeometry.Canonical.ZornMatrix.cross]

theorem canonicalAxisCycle_mul (X Y : CanonicalZorn) :
    canonicalAxisCycle (X * Y) =
      canonicalAxisCycle X * canonicalAxisCycle Y :=
  canonicalAxisCycle_zMul X Y

/-- `canonicalAxisCycle` preserves the canonical scalar trace. -/
theorem canonicalAxisCycle_trace (X : CanonicalZorn) :
    realZornTrace (canonicalAxisCycle X) = realZornTrace X :=
  rfl

/-- `canonicalAxisCycle` preserves `canonicalDet`. -/
theorem canonicalAxisCycle_det (X : CanonicalZorn) :
    canonicalDet (canonicalAxisCycle X) = canonicalDet X := by
  simp [canonicalDet, InfoGeometry.Algebra.Zorn.ZornMatrix.detZ,
    realCrossProduct3, InfoGeometry.Canonical.ZornMatrix.dot]
  ring

theorem canonicalAxisCycle_zornNorm (X : CanonicalZorn) :
    InfoGeometry.Canonical.ZornClifford.zornNorm (R := ℝ) (canonicalAxisCycle X) =
      InfoGeometry.Canonical.ZornClifford.zornNorm (R := ℝ) X :=
  canonicalAxisCycle_det X

theorem canonicalAxisCycle_mem_realZornCompositionAut :
    canonicalAxisCycle ∈ realZornCompositionAut :=
  canonicalAxisCycle_zMul

/-- `canonicalAxisCycle` intertwines `canonicalToCore` with `ZornCore.triality`. -/
theorem canonicalToCore_axisCycle (X : CanonicalZorn) :
    canonicalToCore (canonicalAxisCycle X) =
      ZornCore.triality (canonicalToCore X) := by
  apply ZornCore.Zorn.ext'
  · rfl
  · funext i
    fin_cases i <;> rfl
  · funext i
    fin_cases i <;> rfl
  · rfl

theorem coreToCanonicalReal_triality (X : ZornCore.Zorn) :
    coreToCanonicalReal (ZornCore.triality X) =
      canonicalAxisCycle (coreToCanonicalReal X) := by
  apply InfoGeometry.Canonical.ZornMatrix.ext
  · rfl
  · rfl
  · funext i
    fin_cases i <;> rfl
  · funext i
    fin_cases i <;> rfl

/-- Scalar extension of `integralAxisCycle` via `coreToCanonicalReal ∘ integralToCoreZorn`
intertwines with `canonicalAxisCycle`. -/
theorem coreToCanonicalReal_integralAxisCycle (X : IntegralZorn) :
    coreToCanonicalReal (integralToCoreZorn (integralAxisCycle X)) =
      canonicalAxisCycle (coreToCanonicalReal (integralToCoreZorn X)) := by
  rw [integralToCoreZorn_axisCycle, coreToCanonicalReal_triality]

/-! ## Imaginary hyperplane & left-Clifford axis covariance -/

/-- Restriction of `canonicalAxisCycle` to the 7-dimensional trace-zero
imaginary split-octonion hyperplane. -/
def imaginaryAxisCycle : Imaginary ≃ₗ[ℝ] Imaginary where
  toFun X := ⟨canonicalAxisCycle X.1, by
    rw [mem_imaginary_iff, canonicalAxisCycle_trace]
    exact X.2⟩
  invFun X := ⟨canonicalAxisCycle (canonicalAxisCycle X.1), by
    rw [mem_imaginary_iff, canonicalAxisCycle_trace, canonicalAxisCycle_trace]
    exact X.2⟩
  left_inv X := by
    apply Subtype.ext
    exact canonicalAxisCycle_order_three X.1
  right_inv X := by
    apply Subtype.ext
    exact canonicalAxisCycle_order_three X.1
  map_add' X Y := by
    apply Subtype.ext
    exact canonicalAxisCycle.map_add X.1 Y.1
  map_smul' r X := by
    apply Subtype.ext
    exact canonicalAxisCycle.map_smul r X.1

@[simp] theorem imaginaryAxisCycle_val (X : Imaginary) :
    (imaginaryAxisCycle X).1 = canonicalAxisCycle X.1 := rfl

theorem imaginaryAxisCycle_order_three (X : Imaginary) :
    imaginaryAxisCycle (imaginaryAxisCycle (imaginaryAxisCycle X)) = X := by
  apply Subtype.ext
  exact canonicalAxisCycle_order_three X.1

/-- `imaginaryAxisCycle` as a quadratic isometry of `leftCliffordQuadratic`. -/
def leftCliffordAxisIsometry : leftCliffordQuadratic →qᵢ leftCliffordQuadratic where
  toLinearMap := imaginaryAxisCycle
  map_app' X := by
    change leftCliffordQuadratic (imaginaryAxisCycle X) = leftCliffordQuadratic X
    rw [leftCliffordQuadratic_eq_neg_det, leftCliffordQuadratic_eq_neg_det,
      imaginaryAxisCycle_val]
    exact congrArg Neg.neg (canonicalAxisCycle_det X.1)

/-- Induced algebra automorphism of `CliffordAlgebra leftCliffordQuadratic` of
order three. -/
def leftCliffordAxisCycle :
    CliffordAlgebra leftCliffordQuadratic →ₐ[ℝ]
      CliffordAlgebra leftCliffordQuadratic :=
  CliffordAlgebra.map leftCliffordAxisIsometry

@[simp] theorem leftCliffordAxisCycle_ι (X : Imaginary) :
    leftCliffordAxisCycle (CliffordAlgebra.ι leftCliffordQuadratic X) =
      CliffordAlgebra.ι leftCliffordQuadratic (imaginaryAxisCycle X) :=
  CliffordAlgebra.map_apply_ι leftCliffordAxisIsometry X

theorem leftCliffordAxisCycle_order_three :
    leftCliffordAxisCycle.comp (leftCliffordAxisCycle.comp leftCliffordAxisCycle) =
      AlgHom.id ℝ (CliffordAlgebra leftCliffordQuadratic) := by
  apply CliffordAlgebra.hom_ext
  apply LinearMap.ext
  intro X
  simp [LinearMap.comp_apply, leftCliffordAxisCycle_ι,
    imaginaryAxisCycle_order_three]

theorem leftCliffordAxisCycle_apply_order_three
    (a : CliffordAlgebra leftCliffordQuadratic) :
    leftCliffordAxisCycle (leftCliffordAxisCycle (leftCliffordAxisCycle a)) = a :=
  AlgHom.congr_fun leftCliffordAxisCycle_order_three a

/-- Covariance of the 7-dimensional left-Clifford action on 8-dimensional
`CanonicalZorn` under the internal Zorn-axis cycle. -/
theorem splitOctonionLeftCliffordRepresentation_axis_covariant
    (a : CliffordAlgebra leftCliffordQuadratic) (Z : CanonicalZorn) :
    canonicalAxisCycle (splitOctonionLeftCliffordRepresentation a Z) =
      splitOctonionLeftCliffordRepresentation (leftCliffordAxisCycle a)
        (canonicalAxisCycle Z) := by
  induction a using CliffordAlgebra.induction generalizing Z with
  | algebraMap r =>
      simp
  | ι X =>
      rw [splitOctonionLeftCliffordRepresentation_ι, leftCliffordAxisCycle_ι,
        splitOctonionLeftCliffordRepresentation_ι]
      change canonicalAxisCycle (X.1 * Z) = (imaginaryAxisCycle X).1 * canonicalAxisCycle Z
      rw [imaginaryAxisCycle_val]
      exact canonicalAxisCycle_mul X.1 Z
  | mul a b ha hb =>
      rw [map_mul splitOctonionLeftCliffordRepresentation,
        map_mul leftCliffordAxisCycle,
        map_mul splitOctonionLeftCliffordRepresentation]
      change canonicalAxisCycle
          (splitOctonionLeftCliffordRepresentation a
            (splitOctonionLeftCliffordRepresentation b Z)) =
        splitOctonionLeftCliffordRepresentation (leftCliffordAxisCycle a)
          (splitOctonionLeftCliffordRepresentation (leftCliffordAxisCycle b)
            (canonicalAxisCycle Z))
      rw [ha, hb]
  | add a b ha hb =>
      rw [map_add splitOctonionLeftCliffordRepresentation,
        map_add leftCliffordAxisCycle,
        map_add splitOctonionLeftCliffordRepresentation,
        LinearMap.add_apply, LinearMap.add_apply, map_add, ha, hb]

/-! ## Dirac gamma restriction to `Imaginary` vs `leftRegularRepresentation` -/

theorem zornConj_imaginary_eq_neg (X : Imaginary) :
    InfoGeometry.Canonical.ZornClifford.zornConj X.1 = -X.1 := by
  have htrace : X.1.a + X.1.b = 0 := (mem_imaginary_iff X.1).mp X.2
  apply InfoGeometry.Canonical.ZornMatrix.ext
  · change X.1.b = -X.1.a
    linarith
  · change X.1.a = -X.1.b
    linarith
  · rfl
  · rfl

/-- On the imaginary hyperplane, `imaginaryLeftMul` is literally the restriction
of `leftRegularRepresentation`. -/
theorem imaginaryLeftMul_eq_leftRegularRepresentation (X : Imaginary) :
    imaginaryLeftMul X =
      InfoGeometry.Lie.SplitOctonionEllCircularPeirceBasis.leftRegularRepresentation X.1 := by
  apply LinearMap.ext
  intro Z
  rfl

/-- Explicit relation between the 8D `ZornMatrix ℝ` Clifford action
`diracGammaLinear (R := ℝ)` on `16`-dimensional `DiracSpinor16` and the 7D
`Imaginary` left-Clifford action `splitOctonionLeftCliffordRepresentation` on
8-dimensional `CanonicalZorn`. -/
theorem diracGammaLinear_imaginary_eq_leftMul
    (X : Imaginary) (S C : InfoGeometry.Canonical.ZornMatrix ℝ) :
    InfoGeometry.Canonical.ZornClifford.diracGammaLinear (R := ℝ) X.1 (S, C) =
      (splitOctonionLeftCliffordRepresentation
          (CliffordAlgebra.ι leftCliffordQuadratic X) C,
        -(splitOctonionLeftCliffordRepresentation
          (CliffordAlgebra.ι leftCliffordQuadratic X) S)) := by
  rw [splitOctonionLeftCliffordRepresentation_ι]
  apply Prod.ext
  · rfl
  · change InfoGeometry.Canonical.ZornClifford.zornConj X.1 * S = -(X.1 * S)
    rw [zornConj_imaginary_eq_neg X, ← neg_one_smul ℝ X.1,
      InfoGeometry.Algebra.Zorn.CanonicalVectorMatrixBridge.smul_mul,
      neg_one_smul]

theorem leftRegularRepresentation_axis_covariant (A Z : CanonicalZorn) :
    canonicalAxisCycle
        (InfoGeometry.Lie.SplitOctonionEllCircularPeirceBasis.leftRegularRepresentation A Z) =
      InfoGeometry.Lie.SplitOctonionEllCircularPeirceBasis.leftRegularRepresentation
        (canonicalAxisCycle A) (canonicalAxisCycle Z) :=
  canonicalAxisCycle_mul A Z

/-! ## Infinitesimal bivector triality covariance -/

theorem zornNorm_polarBilin_axisCycle (x y : CanonicalZorn) :
    QuadraticMap.polarBilin (InfoGeometry.Canonical.ZornClifford.zornNorm (R := ℝ))
        (canonicalAxisCycle x) (canonicalAxisCycle y) =
      QuadraticMap.polarBilin (InfoGeometry.Canonical.ZornClifford.zornNorm (R := ℝ))
        x y := by
  change InfoGeometry.Canonical.ZornClifford.zornNorm (R := ℝ)
      (canonicalAxisCycle x + canonicalAxisCycle y) -
    InfoGeometry.Canonical.ZornClifford.zornNorm (R := ℝ) (canonicalAxisCycle x) -
    InfoGeometry.Canonical.ZornClifford.zornNorm (R := ℝ) (canonicalAxisCycle y) =
    InfoGeometry.Canonical.ZornClifford.zornNorm (R := ℝ) (x + y) -
    InfoGeometry.Canonical.ZornClifford.zornNorm (R := ℝ) x -
    InfoGeometry.Canonical.ZornClifford.zornNorm (R := ℝ) y
  rw [← map_add canonicalAxisCycle x y,
    canonicalAxisCycle_zornNorm (x + y),
    canonicalAxisCycle_zornNorm x,
    canonicalAxisCycle_zornNorm y]

theorem vectorBivector_axis_covariant (a b v : CanonicalZorn) :
    canonicalAxisCycle (vectorBivector a b v) =
      vectorBivector (canonicalAxisCycle a) (canonicalAxisCycle b)
        (canonicalAxisCycle v) := by
  simp only [vectorBivector_apply, map_smul, map_sub,
    zornNorm_polarBilin_axisCycle]

theorem spinPlusBivector_axis_covariant (a b s : CanonicalZorn) :
    canonicalAxisCycle (spinPlusBivector a b s) =
      spinPlusBivector (canonicalAxisCycle a) (canonicalAxisCycle b)
        (canonicalAxisCycle s) := by
  simp only [spinPlusBivector_apply, map_smul, map_sub,
    canonicalAxisCycle_mul, canonicalAxisCycle_zornConj]

theorem spinMinusBivector_axis_covariant (a b s : CanonicalZorn) :
    canonicalAxisCycle (spinMinusBivector a b s) =
      spinMinusBivector (canonicalAxisCycle a) (canonicalAxisCycle b)
        (canonicalAxisCycle s) := by
  simp only [spinMinusBivector_apply, map_smul, map_sub,
    canonicalAxisCycle_mul, canonicalAxisCycle_zornConj]

/-- `canonicalAxisCycle` intertwines all three components
(`spinPlusBivector`, `vectorBivector`, `spinMinusBivector`) of
`bivectorTrialityTriple`. -/
theorem bivectorTrialityTriple_axis_covariant
    (a b v s : CanonicalZorn) :
    canonicalAxisCycle ((bivectorTrialityTriple a b).t₁ s) =
      (bivectorTrialityTriple (canonicalAxisCycle a)
        (canonicalAxisCycle b)).t₁ (canonicalAxisCycle s) ∧
    canonicalAxisCycle ((bivectorTrialityTriple a b).t₂ v) =
      (bivectorTrialityTriple (canonicalAxisCycle a)
        (canonicalAxisCycle b)).t₂ (canonicalAxisCycle v) ∧
    canonicalAxisCycle ((bivectorTrialityTriple a b).t₃ s) =
      (bivectorTrialityTriple (canonicalAxisCycle a)
        (canonicalAxisCycle b)).t₃ (canonicalAxisCycle s) :=
  ⟨spinPlusBivector_axis_covariant a b s,
    vectorBivector_axis_covariant a b v,
    spinMinusBivector_axis_covariant a b s⟩

/-! ## Integral axis cycle vs `SplitOctonionTriality.diagonal` and outer `cycle` -/

/-- The internal Zorn-axis cycle acting diagonally on the three typed
components of `InfoGeometry.Algebra.SplitOctonionTriality.TrialityCarrier`.
This is an internal order-three automorphism, distinct from the outer Cartan
cycle `(8v, 8s, 8c) ↦ (8c, 8v, 8s)`. -/
def trialityCarrierAxisCycle :
    InfoGeometry.Algebra.SplitOctonionTriality.TrialityCarrier ≃ₗ[ℂ]
      InfoGeometry.Algebra.SplitOctonionTriality.TrialityCarrier :=
  LinearEquiv.prodCongr vectorAxisCycle
    (LinearEquiv.prodCongr spinorPlusAxisCycle spinorMinusAxisCycle)

theorem trialityCarrierAxisCycle_order_three
    (state : InfoGeometry.Algebra.SplitOctonionTriality.TrialityCarrier) :
    trialityCarrierAxisCycle
      (trialityCarrierAxisCycle (trialityCarrierAxisCycle state)) = state := by
  apply Prod.ext
  · exact vectorAxisCycle_order_three state.1
  · apply Prod.ext
    · exact axisCycleCopy_order_three state.2.1
    · exact axisCycleCopy_order_three state.2.2

/-- The internal Zorn-axis cycle commutes with the outer Cartan triality cycle
on all of `TrialityCarrier`. -/
theorem trialityCarrierAxisCycle_comm_cycle
    (state : InfoGeometry.Algebra.SplitOctonionTriality.TrialityCarrier) :
    InfoGeometry.Algebra.SplitOctonionTriality.cycle
        (trialityCarrierAxisCycle state) =
      trialityCarrierAxisCycle
        (InfoGeometry.Algebra.SplitOctonionTriality.cycle state) := by
  apply Prod.ext
  · exact spinorMinusToVector_axisCycle state.2.2
  · apply Prod.ext
    · exact vectorToSpinorPlus_axisCycle state.1
    · exact spinorPlusToSpinorMinus_axisCycle state.2.1

theorem diagonal_vectorAxisCycle (V : Vector8) :
    InfoGeometry.Algebra.SplitOctonionTriality.diagonal (vectorAxisCycle V) =
      trialityCarrierAxisCycle
        (InfoGeometry.Algebra.SplitOctonionTriality.diagonal V) := by
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · exact vectorToSpinorPlus_axisCycle V
    · change spinorPlusToSpinorMinus (vectorToSpinorPlus (vectorAxisCycle V)) =
        spinorMinusAxisCycle (spinorPlusToSpinorMinus (vectorToSpinorPlus V))
      rw [vectorToSpinorPlus_axisCycle, spinorPlusToSpinorMinus_axisCycle]

/-- Scalar extension of `integralAxisCycle` via
`realSplit44ToVector8 ∘ integralZornToRealSplit44` maps into
`SplitOctonionTriality.diagonal` (intertwining with `trialityCarrierAxisCycle`),
lands in the fixed diagonal locus of outer `SplitOctonionTriality.cycle`, and
commutes with `SplitOctonionTriality.cycle`. -/
theorem splitOctonionTriality_diagonal_integralAxisCycle (X : IntegralZorn) :
    realSplit44ToVector8 (integralZornToRealSplit44 (integralAxisCycle X)) =
      vectorAxisCycle (realSplit44ToVector8 (integralZornToRealSplit44 X)) ∧
    InfoGeometry.Algebra.SplitOctonionTriality.diagonal
        (realSplit44ToVector8
          (integralZornToRealSplit44 (integralAxisCycle X))) =
      trialityCarrierAxisCycle
        (InfoGeometry.Algebra.SplitOctonionTriality.diagonal
          (realSplit44ToVector8 (integralZornToRealSplit44 X))) ∧
    InfoGeometry.Algebra.SplitOctonionTriality.cycle
        (InfoGeometry.Algebra.SplitOctonionTriality.diagonal
          (realSplit44ToVector8
            (integralZornToRealSplit44 (integralAxisCycle X)))) =
      InfoGeometry.Algebra.SplitOctonionTriality.diagonal
        (realSplit44ToVector8
          (integralZornToRealSplit44 (integralAxisCycle X))) ∧
    InfoGeometry.Algebra.SplitOctonionTriality.cycle
        (trialityCarrierAxisCycle
          (InfoGeometry.Algebra.SplitOctonionTriality.diagonal
            (realSplit44ToVector8 (integralZornToRealSplit44 X)))) =
      trialityCarrierAxisCycle
        (InfoGeometry.Algebra.SplitOctonionTriality.cycle
          (InfoGeometry.Algebra.SplitOctonionTriality.diagonal
            (realSplit44ToVector8 (integralZornToRealSplit44 X)))) := by
  have hinter := integralAxisCycle_vector_intertwining X
  refine ⟨hinter, ?_, ?_, ?_⟩
  · rw [hinter]
    exact diagonal_vectorAxisCycle _
  · exact InfoGeometry.Algebra.SplitOctonionTriality.cycle_diagonal _
  · exact trialityCarrierAxisCycle_comm_cycle _

end InfoGeometry.Canonical.SplitOctonionCliffordTrialityBridge

end noncomputable section
