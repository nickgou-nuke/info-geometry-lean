/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.OperatorAlgebra.FiniteCAROneModeSDP
import InfoGeometry.Canonical.PolarFrameTraceDensity
import InfoGeometry.Canonical.GNSColimitRepresentation
import InfoGeometry.OperatorAlgebra.GNSMathlibBridge
import Mathlib.LinearAlgebra.Isomorphisms

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Canonical.GNSStateGramQuotient

open CStarStateColimit.Native
open InfoGeometry.Canonical.GNSColimitRepresentation

variable {A V : Type*}
variable [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable [AddCommGroup V] [Module ℂ V]

/-- The state-observed operator family, followed by the canonical quotient
map into the native GNS null-space quotient. -/
def stateOrbitMap (s : State A) (φ : V →ₗ[ℂ] A) :
    V →ₗ[ℂ] A ⧸ InfoGeometry.Modular.ColimitGNS.gnsNullSubmodule
      (InfoGeometry.Canonical.GNSColimitRepresentation.stateToColimitGNSState s) :=
  (InfoGeometry.Modular.ColimitGNS.gnsNullSubmodule
    (InfoGeometry.Canonical.GNSColimitRepresentation.stateToColimitGNSState s)).mkQ ∘ₗ φ

/-- The state Gram radical of `φ`, defined as the kernel of its actual GNS
orbit map. -/
def stateGramRadical (s : State A) (φ : V →ₗ[ℂ] A) : Submodule ℂ V :=
  LinearMap.ker (stateOrbitMap s φ)

@[simp] theorem stateGramRadical_mem_iff (s : State A)
    (φ : V →ₗ[ℂ] A) (x : V) :
    x ∈ stateGramRadical s φ ↔
      s.functional (star (φ x) * φ x) = 0 := by
  change stateOrbitMap s φ x = 0 ↔ _
  simp only [stateOrbitMap, LinearMap.comp_apply, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero]
  exact InfoGeometry.Canonical.GNSColimitRepresentation.mem_gnsNullSubmodule_iff
    s (φ x)

/-- The quotient by the state Gram radical identifies with the range of the
induced GNS orbit map. -/
noncomputable def stateGramQuotientEquivRange (s : State A)
    (φ : V →ₗ[ℂ] A) :=
  (stateOrbitMap s φ).quotKerEquivRange

@[simp] theorem stateGramQuotientEquivRange_mk (s : State A)
    (φ : V →ₗ[ℂ] A) (x : V) :
    stateGramQuotientEquivRange s φ (Submodule.Quotient.mk x) =
      ⟨stateOrbitMap s φ x, ⟨x, rfl⟩⟩ := by
  apply Subtype.ext
  exact LinearMap.quotKerEquivRange_apply_mk (stateOrbitMap s φ) x

end InfoGeometry.Canonical.GNSStateGramQuotient

namespace InfoGeometry.OperatorAlgebra.FiniteCAROneModeGNSBridge

open Matrix
open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator
open InfoGeometry.OperatorAlgebra.FiniteCAROneModeSDP
open InfoGeometry.Canonical.PolarFrameTraceDensity
open CStarStateColimit.Native

/-- The diagonal density used by the one-mode CAR model is positive when its
occupation parameter lies in the probability interval. -/
theorem density_nonneg {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    0 ≤ density p := by
  rw [show density p = Matrix.diagonal ![(p : ℂ), ((1 - p : ℝ) : ℂ)] by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [density]]
  apply (Matrix.nonneg_iff_posSemidef).2
  apply Matrix.PosSemidef.diagonal
  intro i
  fin_cases i
  · exact Complex.nonneg_iff.mpr ⟨hp₀, by simp⟩
  · exact Complex.nonneg_iff.mpr ⟨sub_nonneg.mpr hp₁, by simp⟩

/-- Away from the vacuum and fully occupied endpoints, the one-mode density
has no kernel. -/
theorem density_strictlyPositive {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    IsStrictlyPositive (density p) := by
  rw [show density p = Matrix.diagonal ![(p : ℂ), ((1 - p : ℝ) : ℂ)] by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [density]]
  rw [Matrix.isStrictlyPositive_iff_posDef]
  apply Matrix.PosDef.diagonal
  intro i
  fin_cases i
  · exact Complex.zero_lt_real.mpr hp₀
  · exact Complex.zero_lt_real.mpr (sub_pos.mpr hp₁)

/-- A normalized positive functional on the full two by two complex matrix
algebra, obtained from the concrete one-mode CAR density. -/
def carState (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) : State Mat2C where
  functional := positiveTraceDensity (density p) (density_nonneg hp₀ hp₁)
  normalized := by
    change Matrix.trace (density p * (1 : Mat2C)) = 1
    rw [Matrix.mul_one]
    exact density_trace p

@[simp] theorem carState_apply (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (X : Mat2C) :
    (carState p hp₀ hp₁).functional X = Matrix.trace (density p * X) := rfl

/-- The GNS cyclic matrix coefficient of the concrete number operator is its
occupation parameter. This identifies the finite CAR expectation with the
native completed GNS representation coefficient. -/
theorem gns_cyclic_number_coefficient (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    let s := carState p hp₀ hp₁
    ⟪InfoGeometry.OperatorAlgebra.GNSMathlibBridge.cyclicVector s.functional,
      s.functional.gnsStarAlgHom numberOperator
        (InfoGeometry.OperatorAlgebra.GNSMathlibBridge.cyclicVector s.functional)⟫_ℂ =
      (p : ℂ) := by
  dsimp
  rw [InfoGeometry.OperatorAlgebra.GNSMathlibBridge.cyclicVector_inner_gnsStarAlgHom]
  exact expectation_numberOperator p

/-- The completed GNS representation preserves the one-mode CAR relation, so
the concrete annihilation and creation operators remain fermionic operators
on the represented Hilbert space. -/
theorem gns_car_identity (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    let ρ := (carState p hp₀ hp₁).functional.gnsStarAlgHom
    ρ annihilation * ρ creation + ρ creation * ρ annihilation = 1 := by
  dsimp
  calc
    (carState p hp₀ hp₁).functional.gnsStarAlgHom annihilation *
        (carState p hp₀ hp₁).functional.gnsStarAlgHom creation +
        (carState p hp₀ hp₁).functional.gnsStarAlgHom creation *
        (carState p hp₀ hp₁).functional.gnsStarAlgHom annihilation =
      (carState p hp₀ hp₁).functional.gnsStarAlgHom (annihilation * creation) +
        (carState p hp₀ hp₁).functional.gnsStarAlgHom (creation * annihilation) := by
          rw [map_mul, map_mul]
    _ = (carState p hp₀ hp₁).functional.gnsStarAlgHom
          (annihilation * creation + creation * annihilation) := by rw [map_add]
    _ = (carState p hp₀ hp₁).functional.gnsStarAlgHom 1 := by rw [car_identity]
    _ = 1 := map_one _

/-- The GNS representation preserves the adjoint relation between the concrete
creation and annihilation operators. -/
theorem gns_creation_eq_adjoint_annihilation
    (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    (carState p hp₀ hp₁).functional.gnsStarAlgHom creation =
      star ((carState p hp₀ hp₁).functional.gnsStarAlgHom annihilation) := by
  rw [← creation_eq_adjoint]
  exact map_star _ _

/-- The abstract GNS null-submodule test for the finite CAR state is exactly
the vanishing of the concrete density expectation of `Xᴴ X`. -/
theorem carState_null_iff (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (X : Mat2C) :
    X ∈ InfoGeometry.Modular.ColimitGNS.gnsNullSubmodule
        (InfoGeometry.Canonical.GNSColimitRepresentation.stateToColimitGNSState
          (carState p hp₀ hp₁)) ↔
      Matrix.trace (density p * (star X * X)) = 0 := by
  rw [InfoGeometry.Canonical.GNSColimitRepresentation.mem_gnsNullSubmodule_iff]
  rfl

/-- For a projection density `P`, the quadratic GNS form is the ordinary
Hilbert--Schmidt square of `X * P`. Thus its null space is the right
annihilator of the support projection. -/
theorem projectionDensity_quadratic_eq_zero_iff (P X : Mat2C)
    (hPstar : star P = P) (hPid : P * P = P) :
    Matrix.trace (P * (star X * X)) = 0 ↔ X * P = 0 := by
  have htrace : Matrix.trace (P * (star X * X)) =
      Matrix.trace (star (X * P) * (X * P)) := by
    calc
      Matrix.trace (P * (star X * X)) =
          Matrix.trace ((P * P) * (star X * X)) := by rw [hPid]
      _ = Matrix.trace (P * (P * (star X * X))) := by
        exact congrArg Matrix.trace (mul_assoc P P (star X * X))
      _ = Matrix.trace ((P * (star X * X)) * P) := by
        simpa [mul_assoc] using Matrix.trace_mul_comm P (P * star X * X)
      _ = Matrix.trace (star (X * P) * (X * P)) := by
        rw [star_mul, hPstar]
        simp [mul_assoc]
  rw [htrace]
  exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff

/-- At the vacuum endpoint, the GNS null submodule is exactly the right
annihilator of the complementary occupation projection. -/
theorem vacuum_gnsNull_iff (X : Mat2C) :
    X ∈ InfoGeometry.Modular.ColimitGNS.gnsNullSubmodule
      (InfoGeometry.Canonical.GNSColimitRepresentation.stateToColimitGNSState
        (carState 0 (by norm_num) (by norm_num))) ↔
      X * complementaryNumberOperator = 0 := by
  rw [carState_null_iff 0 (by norm_num) (by norm_num) X]
  rw [show density 0 = complementaryNumberOperator by
    rw [density, complementaryNumberOperator_explicit]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num]
  exact projectionDensity_quadratic_eq_zero_iff complementaryNumberOperator X
    (by rw [complementaryNumberOperator_explicit]; ext i j
        fin_cases i <;> fin_cases j <;> simp)
    (by rw [complementaryNumberOperator_explicit]; ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])

/-- The vacuum GNS class of an operator is determined by its surviving second
column; the kernel consists exactly of operators with zero second column. -/
def vacuumColumnMap : Mat2C →ₗ[ℂ] (Fin 2 → ℂ) where
  toFun X i := X i 1
  map_add' X Y := by
    funext i
    simp
  map_smul' c X := by
    funext i
    simp

theorem vacuumColumnMap_surjective : Function.Surjective vacuumColumnMap := by
  intro v
  refine ⟨!![0, v 0; 0, v 1], ?_⟩
  funext i
  fin_cases i <;> simp [vacuumColumnMap]

theorem vacuum_gnsNull_iff_column_zero (X : Mat2C) :
    X ∈ InfoGeometry.Modular.ColimitGNS.gnsNullSubmodule
      (InfoGeometry.Canonical.GNSColimitRepresentation.stateToColimitGNSState
        (carState 0 (by norm_num) (by norm_num))) ↔
      vacuumColumnMap X = 0 := by
  rw [vacuum_gnsNull_iff, complementaryNumberOperator_explicit]
  have hmul : X * (!![(0 : ℂ), 0; 0, 1] : Mat2C) =
      !![(0 : ℂ), X 0 1; 0, X 1 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [hmul]
  constructor
  · intro h
    have h01 : X 0 1 = 0 := by
      have h := congrFun (congrFun h 0) 1
      simpa using h
    have h11 : X 1 1 = 0 := by
      have h := congrFun (congrFun h 1) 1
      simpa using h
    ext i
    fin_cases i <;> simp [vacuumColumnMap, h01, h11]
  · intro h
    have h01 : X 0 1 = 0 := by
      have h := congrFun h 0
      simpa [vacuumColumnMap] using h
    have h11 : X 1 1 = 0 := by
      have h := congrFun h 1
      simpa [vacuumColumnMap] using h
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h01, h11]

theorem vacuum_gnsNull_eq_columnMap_ker :
    InfoGeometry.Modular.ColimitGNS.gnsNullSubmodule
      (InfoGeometry.Canonical.GNSColimitRepresentation.stateToColimitGNSState
        (carState 0 (by norm_num) (by norm_num))) = LinearMap.ker vacuumColumnMap := by
  ext X
  rw [LinearMap.mem_ker, vacuum_gnsNull_iff_column_zero]

/-- The vacuum GNS null space as an explicitly typed complex submodule of the
one-mode operator algebra. -/
def vacuumGNSNullSubmodule : Submodule ℂ Mat2C :=
  InfoGeometry.Modular.ColimitGNS.gnsNullSubmodule
    (InfoGeometry.Canonical.GNSColimitRepresentation.stateToColimitGNSState
      (carState 0 (by norm_num) (by norm_num)))

/-- The vacuum GNS quotient of the one-mode CAR operator algebra is concretely
linearly equivalent to its two-dimensional surviving column. -/
noncomputable def vacuumGNSQuotientEquivColumn :=
  (Submodule.quotEquivOfEq vacuumGNSNullSubmodule
      (LinearMap.ker vacuumColumnMap) (by
        simpa [vacuumGNSNullSubmodule] using vacuum_gnsNull_eq_columnMap_ker)).trans
    (LinearMap.quotKerEquivOfSurjective vacuumColumnMap vacuumColumnMap_surjective)

@[simp] theorem vacuumGNSQuotientEquivColumn_mk (X : Mat2C) :
    vacuumGNSQuotientEquivColumn (Submodule.Quotient.mk X) = vacuumColumnMap X := by
  have hker : vacuumGNSNullSubmodule = LinearMap.ker vacuumColumnMap := by
    simpa [vacuumGNSNullSubmodule] using vacuum_gnsNull_eq_columnMap_ker
  change (LinearMap.quotKerEquivOfSurjective vacuumColumnMap
      vacuumColumnMap_surjective)
      ((Submodule.quotEquivOfEq vacuumGNSNullSubmodule
        (LinearMap.ker vacuumColumnMap) hker)
        (Submodule.Quotient.mk X)) = vacuumColumnMap X
  rw [Submodule.quotEquivOfEq_mk]
  exact LinearMap.quotKerEquivOfSurjective_apply_mk
    vacuumColumnMap vacuumColumnMap_surjective X

/-- At full occupation, the GNS null submodule is exactly the right
annihilator of the number projection. -/
theorem fullOccupation_gnsNull_iff (X : Mat2C) :
    X ∈ InfoGeometry.Modular.ColimitGNS.gnsNullSubmodule
      (InfoGeometry.Canonical.GNSColimitRepresentation.stateToColimitGNSState
        (carState 1 (by norm_num) (by norm_num))) ↔
      X * numberOperator = 0 := by
  rw [carState_null_iff 1 (by norm_num) (by norm_num) X]
  rw [show density 1 = numberOperator by
    rw [density, numberOperator_explicit]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num]
  exact projectionDensity_quadratic_eq_zero_iff numberOperator X
    (by rw [numberOperator_explicit]; ext i j
        fin_cases i <;> fin_cases j <;> simp)
    (by rw [numberOperator_explicit]; ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])

/-- The fully occupied GNS quotient retains the first column of an operator. -/
def fullOccupationColumnMap : Mat2C →ₗ[ℂ] (Fin 2 → ℂ) where
  toFun X i := X i 0
  map_add' X Y := by
    funext i
    simp
  map_smul' c X := by
    funext i
    simp

theorem fullOccupationColumnMap_surjective :
    Function.Surjective fullOccupationColumnMap := by
  intro v
  refine ⟨!![v 0, 0; v 1, 0], ?_⟩
  funext i
  fin_cases i <;> simp [fullOccupationColumnMap]

theorem fullOccupation_gnsNull_iff_column_zero (X : Mat2C) :
    X ∈ InfoGeometry.Modular.ColimitGNS.gnsNullSubmodule
      (InfoGeometry.Canonical.GNSColimitRepresentation.stateToColimitGNSState
        (carState 1 (by norm_num) (by norm_num))) ↔
      fullOccupationColumnMap X = 0 := by
  rw [fullOccupation_gnsNull_iff, numberOperator_explicit]
  have hmul : X * (!![(1 : ℂ), 0; 0, 0] : Mat2C) =
      !![X 0 0, 0; X 1 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [hmul]
  constructor
  · intro h
    have h00 : X 0 0 = 0 := by
      have h := congrFun (congrFun h 0) 0
      simpa using h
    have h10 : X 1 0 = 0 := by
      have h := congrFun (congrFun h 1) 0
      simpa using h
    ext i
    fin_cases i <;> simp [fullOccupationColumnMap, h00, h10]
  · intro h
    have h00 : X 0 0 = 0 := by
      have h := congrFun h 0
      simpa [fullOccupationColumnMap] using h
    have h10 : X 1 0 = 0 := by
      have h := congrFun h 1
      simpa [fullOccupationColumnMap] using h
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h00, h10]

theorem fullOccupation_gnsNull_eq_columnMap_ker :
    InfoGeometry.Modular.ColimitGNS.gnsNullSubmodule
      (InfoGeometry.Canonical.GNSColimitRepresentation.stateToColimitGNSState
        (carState 1 (by norm_num) (by norm_num))) =
      LinearMap.ker fullOccupationColumnMap := by
  ext X
  rw [LinearMap.mem_ker, fullOccupation_gnsNull_iff_column_zero]

/-- At full occupation, the one-mode CAR GNS quotient is linearly equivalent
to the two-dimensional surviving first column. -/
noncomputable def fullOccupationGNSQuotientEquivColumn :=
  (Submodule.quotEquivOfEq
      (InfoGeometry.Modular.ColimitGNS.gnsNullSubmodule
        (InfoGeometry.Canonical.GNSColimitRepresentation.stateToColimitGNSState
          (carState 1 (by norm_num) (by norm_num))))
      (LinearMap.ker fullOccupationColumnMap)
      fullOccupation_gnsNull_eq_columnMap_ker).trans
    (LinearMap.quotKerEquivOfSurjective fullOccupationColumnMap
      fullOccupationColumnMap_surjective)

@[simp] theorem fullOccupationGNSQuotientEquivColumn_mk (X : Mat2C) :
    fullOccupationGNSQuotientEquivColumn (Submodule.Quotient.mk X) =
      fullOccupationColumnMap X := by
  change (LinearMap.quotKerEquivOfSurjective fullOccupationColumnMap
      fullOccupationColumnMap_surjective)
      ((Submodule.quotEquivOfEq
        (InfoGeometry.Modular.ColimitGNS.gnsNullSubmodule
          (InfoGeometry.Canonical.GNSColimitRepresentation.stateToColimitGNSState
            (carState 1 (by norm_num) (by norm_num))))
        (LinearMap.ker fullOccupationColumnMap) fullOccupation_gnsNull_eq_columnMap_ker)
        (Submodule.Quotient.mk X)) = fullOccupationColumnMap X
  rw [Submodule.quotEquivOfEq_mk]
  exact LinearMap.quotKerEquivOfSurjective_apply_mk
    fullOccupationColumnMap fullOccupationColumnMap_surjective X

/-- For an interior occupation parameter, the concrete CAR state is faithful:
its GNS null submodule is zero. At `p = 0` or `p = 1`, the density loses
strict positivity, so this conclusion does not apply. -/
theorem carState_null_iff_zero {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (X : Mat2C) :
    X ∈ InfoGeometry.Modular.ColimitGNS.gnsNullSubmodule
        (InfoGeometry.Canonical.GNSColimitRepresentation.stateToColimitGNSState
          (carState p hp₀.le hp₁.le)) ↔ X = 0 := by
  rw [carState_null_iff p hp₀.le hp₁.le X]
  have hGram : 0 ≤ star X * X := by
    exact (Matrix.nonneg_iff_posSemidef).2 (Matrix.posSemidef_conjTranspose_mul_self X)
  change traceDensityLinear (density p) (star X * X) = 0 ↔ X = 0
  rw [traceDensityLinear_eq_zero_iff (density p) (star X * X)
    (density_strictlyPositive hp₀ hp₁) hGram]
  exact CStarRing.star_mul_self_eq_zero_iff X

/-- For an interior one-mode occupation state, the state Gram form on the
entire operator algebra has zero radical. This is the concrete faithful-state
instance of the generic GNS Gram quotient theorem. -/
theorem carState_operatorGramRadical_eq_bot {p : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1) :
    InfoGeometry.Canonical.GNSStateGramQuotient.stateGramRadical
      (carState p hp₀.le hp₁.le) LinearMap.id = ⊥ := by
  ext X
  rw [Submodule.mem_bot]
  rw [InfoGeometry.Canonical.GNSStateGramQuotient.stateGramRadical_mem_iff]
  change Matrix.trace (density p * (star X * X)) = 0 ↔ X = 0
  rw [← carState_null_iff p hp₀.le hp₁.le X]
  exact carState_null_iff_zero hp₀ hp₁ X

/-- The vacuum state has a nonzero GNS-null vector: the number projection is
annihilated by the vacuum density. -/
theorem vacuum_numberOperator_mem_gnsNull :
    numberOperator ∈ InfoGeometry.Modular.ColimitGNS.gnsNullSubmodule
      (InfoGeometry.Canonical.GNSColimitRepresentation.stateToColimitGNSState
        (carState 0 (by norm_num) (by norm_num))) := by
  rw [vacuum_gnsNull_iff, numberOperator_explicit,
    complementaryNumberOperator_explicit]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The vacuum GNS null space is nontrivial, witnessed by the nonzero number
projection. -/
theorem vacuum_numberOperator_ne_zero : numberOperator ≠ 0 := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  norm_num [numberOperator_explicit] at h00

/-- The fully occupied state has a nonzero GNS-null vector, witnessed by the
complementary occupation projection. -/
theorem full_complementaryNumberOperator_mem_gnsNull :
    complementaryNumberOperator ∈ InfoGeometry.Modular.ColimitGNS.gnsNullSubmodule
      (InfoGeometry.Canonical.GNSColimitRepresentation.stateToColimitGNSState
        (carState 1 (by norm_num) (by norm_num))) := by
  rw [fullOccupation_gnsNull_iff, complementaryNumberOperator_explicit,
    numberOperator_explicit]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The complementary occupation projection is nonzero. -/
theorem complementaryNumberOperator_ne_zero :
    complementaryNumberOperator ≠ 0 := by
  intro h
  have h11 := congrFun (congrFun h 1) 1
  norm_num [complementaryNumberOperator_explicit] at h11

end InfoGeometry.OperatorAlgebra.FiniteCAROneModeGNSBridge
