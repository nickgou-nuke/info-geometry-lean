/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Tactic
import InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge
import InfoGeometry.Synthesis.FiveGradedPart2Invariants

set_option autoImplicit false

/-!
# Covariant Souriau pairing with thermal vorticity

This owner extends the repository's real, mostly-minus rest-frame Souriau
pairing to the translation and Lorentz-bivector sectors of iso(3,1)^*, retaining
the two nuclear U(1) charges. It proves the exact rest-frame reduction to
souriau_pairing_eq_grand_potential, invariance under any matrix action satisfying
the Lorentz Gram identity, and compatibility with the three explicit
coordinate-axis boost actions already used by the Erlangen spacetime owner.

The bivector convention is M^{0i}=K_i, M^{ij}=epsilon_{ijk} J_k, so
(1/2) Ω^{μν} M_{μν} = Ω_rot · J - Ω_boost · K in signature (+---).
The general scalar invariance theorem needs only `Λᵀ η Λ = η`; it does not
assert time-orientation preservation or the translation part of the full
Poincare coadjoint action. This module does not construct a unitary
representation of the Poincare group.
-/

noncomputable section

namespace InfoGeometry.Synthesis.CovariantSouriauPoincarePairing

open InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge
open scoped BigOperators Matrix

/-- Six real components of an antisymmetric Lorentz bivector, split into
rotation and boost components. -/
structure LorentzBivector where
  rotation : Fin 3 → ℝ
  boost : Fin 3 → ℝ

/-- The zero Lorentz bivector. -/
def zeroLorentzBivector : LorentzBivector where
  rotation := fun _ => 0
  boost := fun _ => 0

instance : Inhabited LorentzBivector := ⟨zeroLorentzBivector⟩

/-- Upper-index antisymmetric tensor corresponding to a rotation/boost pair,
with M^{0i}=K_i and M^{ij}=epsilon_{ijk}J_k. -/
def lorentzBivectorTensor (B : LorentzBivector) (μ ν : Fin 4) : ℝ :=
  match μ, ν with
  | 0, 1 => B.boost 0
  | 1, 0 => -B.boost 0
  | 0, 2 => B.boost 1
  | 2, 0 => -B.boost 1
  | 0, 3 => B.boost 2
  | 3, 0 => -B.boost 2
  | 1, 2 => B.rotation 2
  | 2, 1 => -B.rotation 2
  | 2, 3 => B.rotation 0
  | 3, 2 => -B.rotation 0
  | 3, 1 => B.rotation 1
  | 1, 3 => -B.rotation 1
  | _, _ => 0

/-- The tensor associated to a rotation/boost pair is antisymmetric. -/
theorem lorentzBivectorTensor_skew (B : LorentzBivector) (μ ν : Fin 4) :
    lorentzBivectorTensor B μ ν = -lorentzBivectorTensor B ν μ := by
  fin_cases μ <;> fin_cases ν <;> simp [lorentzBivectorTensor]

/-- Invariant bilinear form on Lorentz bivectors in signature (+---).
It is the tensor contraction (1/2) A^{μν} B_{μν}. -/
def lorentzBivectorPair (A B : LorentzBivector) : ℝ :=
  dot3 A.rotation B.rotation - dot3 A.boost B.boost

abbrev SpacetimeMatrix := Matrix (Fin 4) (Fin 4) ℝ

/-- Two matrix units on the spacetime carrier, used to record its genuine
noncommutative operator product. -/
def spacetimeE01 : SpacetimeMatrix :=
  fun i j => if i = 0 ∧ j = 1 then 1 else 0

def spacetimeE10 : SpacetimeMatrix :=
  fun i j => if i = 1 ∧ j = 0 then 1 else 0

/-- Matrix composition on the spacetime carrier is not commutative:
`E₀₁ E₁₀ = E₀₀` while `E₁₀ E₀₁ = E₁₁`. -/
theorem spacetimeMatrix_mul_not_commutative :
    spacetimeE01 * spacetimeE10 ≠ spacetimeE10 * spacetimeE01 := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  norm_num [spacetimeE01, spacetimeE10, Matrix.mul_apply,
    Fin.sum_univ_four] at h00

private def minkowskiSign (i : Fin 4) : ℝ :=
  if i = 0 then 1 else -1

/-- The Minkowski metric in the chosen `(+---)` convention. -/
def minkowskiMetric4 : SpacetimeMatrix :=
  InfoGeometry.Superalgebra.FiveGradedSuperalgebraFamilies.minkowskiEtaMat

/-- The vector action of a real four-by-four Lorentz matrix. -/
def lorentzVectorAction (Λ : SpacetimeMatrix) (v : Fin 4 → ℝ) : Fin 4 → ℝ :=
  Λ.mulVec v

/-- The contravariant rank-two tensor action `A ↦ Λ A Λᵀ`. -/
def lorentzTensorAction (Λ A : SpacetimeMatrix) : SpacetimeMatrix :=
  Λ * A * Λ.transpose

/-- The metric contraction of two contravariant rank-two tensors. -/
def lorentzTensorPair (A B : SpacetimeMatrix) : ℝ :=
  (1 / 2 : ℝ) * ∑ μ : Fin 4, ∑ ν : Fin 4,
    minkowskiSign μ * minkowskiSign ν * A μ ν * B μ ν

/-- The vector Minkowski pairing is the matrix contraction with `η`. -/
theorem minkDot_eq_metric_mulVec (a b : Fin 4 → ℝ) :
    minkDot a b = a ⬝ᵥ (minkowskiMetric4.mulVec b) := by
  calc
    minkDot a b =
        InfoGeometry.Physics.PoincarePauliLubanskiAlgebraBridge.pairDot
          (InfoGeometry.Physics.PoincarePauliLubanskiAlgebraBridge.minkowskiLower a) b := by
            simp [minkDot,
              InfoGeometry.Physics.PoincarePauliLubanskiAlgebraBridge.pairDot,
              InfoGeometry.Physics.PoincarePauliLubanskiAlgebraBridge.minkowskiLower]
            ring
    _ = a ⬝ᵥ
        (InfoGeometry.Superalgebra.FiveGradedSuperalgebraFamilies.minkowskiEtaMat *ᵥ b) :=
          InfoGeometry.Synthesis.FiveGradedPart2Invariants.pairDot_minkowskiLower_eq_dotProduct
            a b
    _ = a ⬝ᵥ (minkowskiMetric4.mulVec b) := rfl

/-- Any real matrix preserving the Minkowski Gram matrix preserves the
Minkowski pairing of four-vectors. No determinant or time-orientation
hypothesis is needed for this scalar invariance statement. -/
theorem minkDot_lorentzVectorAction_invariant
    (Λ : SpacetimeMatrix)
    (hΛ : Λ.transpose * minkowskiMetric4 * Λ = minkowskiMetric4)
    (a b : Fin 4 → ℝ) :
    minkDot (lorentzVectorAction Λ a) (lorentzVectorAction Λ b) = minkDot a b := by
  have h1 : ∀ u v : Fin 4 → ℝ,
      minkDot u v =
        InfoGeometry.Physics.PoincarePauliLubanskiAlgebraBridge.pairDot
          (InfoGeometry.Physics.PoincarePauliLubanskiAlgebraBridge.minkowskiLower u) v := by
    intro u v
    simp [minkDot,
      InfoGeometry.Physics.PoincarePauliLubanskiAlgebraBridge.pairDot,
      InfoGeometry.Physics.PoincarePauliLubanskiAlgebraBridge.minkowskiLower]
    abel
  rw [h1, h1]
  exact InfoGeometry.Synthesis.FiveGradedPart2Invariants.lorentz_preserves_minkowskiDot
    Λ hΛ a b

/-- The tensor contraction is a trace pairing after raising/lowering the
two indices with `η`. -/
theorem lorentzTensorPair_eq_trace (A B : SpacetimeMatrix) :
    lorentzTensorPair A B =
      (1 / 2 : ℝ) * Matrix.trace
        (A.transpose * minkowskiMetric4 * B * minkowskiMetric4) := by
  have hM : ∀ i j : Fin 4, minkowskiMetric4 i j = if i = j then minkowskiSign i else 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [minkowskiMetric4, InfoGeometry.Superalgebra.FiveGradedSuperalgebraFamilies.minkowskiEtaMat,
        minkowskiSign]
  simp only [lorentzTensorPair, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.transpose_apply, hM, mul_ite, ite_mul, zero_mul, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp only [Fin.sum_univ_four, minkowskiSign]
  ring

/-- The tensor contraction is invariant under every matrix satisfying the
Lorentz Gram identity `Λᵀ η Λ = η`. -/
theorem lorentzTensorPair_action_invariant
    (Λ : SpacetimeMatrix)
    (hΛ : Λ.transpose * minkowskiMetric4 * Λ = minkowskiMetric4)
    (A B : SpacetimeMatrix) :
    lorentzTensorPair (lorentzTensorAction Λ A) (lorentzTensorAction Λ B) =
      lorentzTensorPair A B := by
  rw [lorentzTensorPair_eq_trace, lorentzTensorPair_eq_trace]
  apply congrArg ((1 / 2 : ℝ) * ·)
  calc
    Matrix.trace
        ((lorentzTensorAction Λ A).transpose * minkowskiMetric4 *
          lorentzTensorAction Λ B * minkowskiMetric4) =
        Matrix.trace
          (Λ * (A.transpose * (Λ.transpose * minkowskiMetric4 * Λ) *
            B * Λ.transpose * minkowskiMetric4)) := by
              apply congrArg Matrix.trace
              simp only [lorentzTensorAction, Matrix.transpose_mul,
                Matrix.transpose_transpose, Matrix.mul_assoc]
    _ = Matrix.trace
          (Λ * (A.transpose * minkowskiMetric4 * B * Λ.transpose * minkowskiMetric4)) := by
            rw [hΛ]
    _ = Matrix.trace
          ((A.transpose * minkowskiMetric4 * B * Λ.transpose * minkowskiMetric4) * Λ) := by
            rw [Matrix.trace_mul_comm]
    _ = Matrix.trace
          (A.transpose * minkowskiMetric4 * B *
            (Λ.transpose * minkowskiMetric4 * Λ)) := by
            apply congrArg Matrix.trace
            simp only [Matrix.mul_assoc]
    _ = Matrix.trace (A.transpose * minkowskiMetric4 * B * minkowskiMetric4) := by
          rw [hΛ]

/-- Tensor-index form of (1/2) A^{μν} B_{μν} using the diagonal metric
diag(1,-1,-1,-1). -/
def lorentzBivectorTensorPair (A B : LorentzBivector) : ℝ :=
  (1 / 2 : ℝ) * ∑ μ : Fin 4, ∑ ν : Fin 4,
    minkowskiSign μ * minkowskiSign ν *
      lorentzBivectorTensor A μ ν * lorentzBivectorTensor B μ ν

/-- The tensor contraction agrees with the rotation/boost bilinear form,
including the minus sign on boost components. -/
theorem lorentzBivectorTensorPair_eq (A B : LorentzBivector) :
    lorentzBivectorTensorPair A B = lorentzBivectorPair A B := by
  rcases A with ⟨AJ, AK⟩
  rcases B with ⟨BJ, BK⟩
  simp [lorentzBivectorTensorPair, lorentzBivectorPair,
    lorentzBivectorTensor, minkowskiSign, dot3, Fin.sum_univ_four]
  ring

/-- Decode a skew tensor into the six independent rotation and boost
components in the convention used by `lorentzBivectorTensor`. -/
def lorentzBivectorOfTensor (A : SpacetimeMatrix) : LorentzBivector where
  rotation := fun i => match i with
    | 0 => A 2 3
    | 1 => A 3 1
    | 2 => A 1 2
  boost := fun i => match i with
    | 0 => A 0 1
    | 1 => A 0 2
    | 2 => A 0 3

/-- A skew tensor is reconstructed exactly from its six independent
components. -/
theorem lorentzBivectorTensor_ofTensor_of_skew
    (A : SpacetimeMatrix) (hA : A.transpose = -A) :
    lorentzBivectorTensor (lorentzBivectorOfTensor A) = A := by
  have hskew : ∀ i j : Fin 4, A i j = -A j i := by
    intro i j
    have h := congrFun (congrFun hA j) i
    simpa [Matrix.transpose_apply] using h
  have hdiag : ∀ k : Fin 4, A k k = 0 := fun k => by
    have hk : A k k + A k k = 0 := add_eq_zero_iff_eq_neg.mpr (hskew k k)
    rw [← two_mul] at hk
    exact (mul_eq_zero.mp hk).resolve_left two_ne_zero
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [lorentzBivectorTensor, lorentzBivectorOfTensor,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_fin_one]
  all_goals first | rfl | exact hdiag _ | exact (hdiag _).symm | exact hskew _ _ | exact (hskew _ _).symm

/-- An orthogonal change of spacetime frame preserves skewness of a bivector
tensor. -/
theorem lorentzTensorAction_skew
    (Λ A : SpacetimeMatrix) (hA : A.transpose = -A) :
    (lorentzTensorAction Λ A).transpose = -(lorentzTensorAction Λ A) := by
  simp [lorentzTensorAction, Matrix.transpose_mul, Matrix.transpose_transpose, hA, Matrix.mul_assoc]

/-- Lorentz action on the six-component bivector presentation, obtained by
transporting its antisymmetric tensor. -/
def lorentzBivectorAction (Λ : SpacetimeMatrix) (A : LorentzBivector) :
    LorentzBivector :=
  lorentzBivectorOfTensor (lorentzTensorAction Λ (lorentzBivectorTensor A))

/-- The tensor carried by the decoded Lorentz action is exactly the tensor
transport `Λ A Λᵀ`. -/
theorem lorentzBivectorTensor_action
    (Λ : SpacetimeMatrix) (A : LorentzBivector) :
    lorentzBivectorTensor (lorentzBivectorAction Λ A) =
      lorentzTensorAction Λ (lorentzBivectorTensor A) := by
  exact lorentzBivectorTensor_ofTensor_of_skew _
    (lorentzTensorAction_skew Λ _ (by
      ext i j
      exact lorentzBivectorTensor_skew A j i))

/-- The component pairing of Lorentz bivectors is invariant under the
transport induced by every Lorentz matrix. -/
theorem lorentzBivectorPair_action_invariant
    (Λ : SpacetimeMatrix)
    (hΛ : Λ.transpose * minkowskiMetric4 * Λ = minkowskiMetric4)
    (A B : LorentzBivector) :
    lorentzBivectorPair (lorentzBivectorAction Λ A) (lorentzBivectorAction Λ B) =
      lorentzBivectorPair A B := by
  rw [← lorentzBivectorTensorPair_eq (lorentzBivectorAction Λ A)
      (lorentzBivectorAction Λ B),
    ← lorentzBivectorTensorPair_eq A B]
  unfold lorentzBivectorTensorPair
  rw [lorentzBivectorTensor_action, lorentzBivectorTensor_action]
  exact lorentzTensorPair_action_invariant Λ hΛ _ _

/-- Souriau pairing of a translation temperature, thermal vorticity,
momentum, Lorentz charges, and two nuclear number charges. alphaP and alphaN
are dimensionless chemical potentials mu/T. -/
def covariantSouriauPairing
    (beta : Fin 4 → ℝ) (thermalVorticity : LorentzBivector)
    (momentum : Fin 4 → ℝ) (angularMomentum : LorentzBivector)
    (alphaP alphaN Z N : ℝ) : ℝ :=
  minkDot beta momentum + lorentzBivectorPair thermalVorticity angularMomentum -
    alphaP * Z - alphaN * N

/-- The full covariant Souriau exponent is invariant under every real
four-dimensional transformation satisfying `Λᵀ η Λ = η`, when its vector and
bivector arguments are transported in their respective representations. The
dimensionless internal charges remain scalars. -/
theorem covariantSouriauPairing_lorentz_invariant
    (Λ : SpacetimeMatrix)
    (hΛ : Λ.transpose * minkowskiMetric4 * Λ = minkowskiMetric4)
    (beta momentum : Fin 4 → ℝ)
    (thermalVorticity angularMomentum : LorentzBivector)
    (alphaP alphaN Z N : ℝ) :
    covariantSouriauPairing (lorentzVectorAction Λ beta)
      (lorentzBivectorAction Λ thermalVorticity)
      (lorentzVectorAction Λ momentum)
      (lorentzBivectorAction Λ angularMomentum) alphaP alphaN Z N =
    covariantSouriauPairing beta thermalVorticity momentum angularMomentum
      alphaP alphaN Z N := by
  unfold covariantSouriauPairing
  rw [minkDot_lorentzVectorAction_invariant Λ hΛ,
    lorentzBivectorPair_action_invariant Λ hΛ]

/-- Covariant inverse-temperature four-vector `β=u/T`, stored by its
contravariant components. -/
def inverseTemperatureVector (T : ℝ) (u : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun μ => u μ / T

/-- The Minkowski norm of `β=u/T` scales as `u²/T²`. -/
theorem inverseTemperatureVector_minkDot
    (T : ℝ) (hT : T ≠ 0) (u : Fin 4 → ℝ) :
    minkDot (inverseTemperatureVector T u) (inverseTemperatureVector T u) =
      minkDot u u / T ^ 2 := by
  unfold inverseTemperatureVector minkDot
  simp only [Fin.sum_univ_four]
  field_simp [hT]

/-- A future unit-timelike fluid velocity yields a future timelike Souriau
temperature vector with norm `T⁻²`. -/
theorem inverseTemperatureVector_futureTimelike
    (T : ℝ) (hT : 0 < T) (u : Fin 4 → ℝ)
    (hu0 : 0 < u 0) (hu : minkDot u u = 1) :
    0 < inverseTemperatureVector T u 0 ∧
      minkDot (inverseTemperatureVector T u) (inverseTemperatureVector T u) =
        1 / T ^ 2 := by
  constructor
  · exact div_pos hu0 hT
  · rw [inverseTemperatureVector_minkDot T (ne_of_gt hT), hu]

/-- Rest-frame inverse-temperature vector u/T for u=(1,0,0,0). -/
def restBeta (T : ℝ) : Fin 4 → ℝ := ![1 / T, 0, 0, 0]

/-- The rest-frame inverse-temperature vector is future timelike for positive
temperature, with Minkowski norm squared `T⁻²`. -/
theorem restBeta_futureTimelike (T : ℝ) (hT : 0 < T) :
    0 < restBeta T 0 ∧ minkDot (restBeta T) (restBeta T) = 1 / T ^ 2 := by
  constructor
  · change 0 < 1 / T
    exact div_pos one_pos hT
  · simp [restBeta, minkDot]
    ring

/-- Rest-frame four-momentum. -/
def restMomentum (E : ℝ) : Fin 4 → ℝ := ![E, 0, 0, 0]

/-- Purely rotational thermal vorticity in the rest frame. -/
def restThermalVorticity (T : ℝ) (omega : Fin 3 → ℝ) : LorentzBivector where
  rotation := fun i => -omega i / T
  boost := fun _ => 0

/-- Rest-frame thermal vorticity with angular velocity `omega` and acceleration
`acceleration`, using `Ω^{0i}=a^i/T` and the rotation convention fixed above. -/
def restThermalVorticityWithAcceleration
    (T : ℝ) (omega acceleration : Fin 3 → ℝ) : LorentzBivector where
  rotation := fun i => -omega i / T
  boost := fun i => acceleration i / T

/-- Lorentz charge bivector with rotation J and boost charge K. -/
def lorentzCharge (J K : Fin 3 → ℝ) : LorentzBivector where
  rotation := J
  boost := K

/-- With nonzero temperature, the covariant pairing reduces to the existing
grand-potential exponent, including proton and neutron number terms. -/
theorem covariantSouriauPairing_rest_frame
    (T : ℝ) (hT : T ≠ 0) (omega J K : Fin 3 → ℝ)
    (E muP muN Z N : ℝ) :
    covariantSouriauPairing (restBeta T) (restThermalVorticity T omega)
      (restMomentum E) (lorentzCharge J K) (muP / T) (muN / T) Z N =
        (E - dot3 omega J - muP * Z - muN * N) / T := by
  simp [covariantSouriauPairing, restBeta, restThermalVorticity,
    restMomentum, lorentzCharge, minkDot, lorentzBivectorPair, dot3]
  field_simp [hT]
  ring

/-- In the rest frame the acceleration part of thermal vorticity couples to
the boost charge with the Lorentzian minus sign. -/
theorem covariantSouriauPairing_rest_frame_with_acceleration
    (T : ℝ) (hT : T ≠ 0) (omega acceleration J K : Fin 3 → ℝ)
    (E muP muN Z N : ℝ) :
    covariantSouriauPairing (restBeta T)
      (restThermalVorticityWithAcceleration T omega acceleration)
      (restMomentum E) (lorentzCharge J K) (muP / T) (muN / T) Z N =
        (E - dot3 omega J - dot3 acceleration K - muP * Z - muN * N) / T := by
  simp [covariantSouriauPairing, restBeta,
    restThermalVorticityWithAcceleration, restMomentum, lorentzCharge,
    minkDot, lorentzBivectorPair, dot3]
  field_simp [hT]
  ring

/-- The covariant rest-frame value is exactly the legacy six-component Souriau
pairing, not merely an analogous scalar expression. -/
theorem covariantSouriauPairing_rest_eq_existing
    (T : ℝ) (hT : T ≠ 0) (omega J K : Fin 3 → ℝ)
    (E muP muN Z N : ℝ) :
    covariantSouriauPairing (restBeta T) (restThermalVorticity T omega)
      (restMomentum E) (lorentzCharge J K) (muP / T) (muN / T) Z N =
      souriauPair (souriauVec T omega muP muN)
        (nuclearMomentumMap E J Z N) := by
  rw [covariantSouriauPairing_rest_frame T hT omega J K E muP muN Z N,
    souriau_pairing_eq_grand_potential]

/-- Lorentz-bivector action of the x-axis boost in the source owner's
rotation/boost convention. -/
def boostXBivector (c s : ℝ) (B : LorentzBivector) : LorentzBivector where
  rotation := boostXJ c s B.rotation B.boost
  boost := boostXK c s B.rotation B.boost

/-- Lorentz-bivector action of the y-axis boost. -/
def boostYBivector (c s : ℝ) (B : LorentzBivector) : LorentzBivector where
  rotation := boostYJ c s B.rotation B.boost
  boost := boostYK c s B.rotation B.boost

/-- Lorentz-bivector action of the z-axis boost. -/
def boostZBivector (c s : ℝ) (B : LorentzBivector) : LorentzBivector where
  rotation := boostZJ c s B.rotation B.boost
  boost := boostZK c s B.rotation B.boost

/-- The Lorentz-bivector pairing is invariant under the x-axis boost. -/
theorem boostX_lorentzBivectorPair_invariant
    (c s : ℝ) (hcs : c ^ 2 - s ^ 2 = 1) (A B : LorentzBivector) :
    lorentzBivectorPair (boostXBivector c s A) (boostXBivector c s B) =
      lorentzBivectorPair A B := by
  rcases A with ⟨AJ, AK⟩
  rcases B with ⟨BJ, BK⟩
  simp [lorentzBivectorPair, boostXBivector, dot3, boostXJ, boostXK]
  linear_combination
    (AJ 1 * BJ 1 + AJ 2 * BJ 2 - AK 1 * BK 1 - AK 2 * BK 2) * hcs

/-- The Lorentz-bivector pairing is invariant under the y-axis boost. -/
theorem boostY_lorentzBivectorPair_invariant
    (c s : ℝ) (hcs : c ^ 2 - s ^ 2 = 1) (A B : LorentzBivector) :
    lorentzBivectorPair (boostYBivector c s A) (boostYBivector c s B) =
      lorentzBivectorPair A B := by
  rcases A with ⟨AJ, AK⟩
  rcases B with ⟨BJ, BK⟩
  simp [lorentzBivectorPair, boostYBivector, dot3, boostYJ, boostYK]
  linear_combination
    (AJ 0 * BJ 0 + AJ 2 * BJ 2 - AK 0 * BK 0 - AK 2 * BK 2) * hcs

/-- The Lorentz-bivector pairing is invariant under the z-axis boost. -/
theorem boostZ_lorentzBivectorPair_invariant
    (c s : ℝ) (hcs : c ^ 2 - s ^ 2 = 1) (A B : LorentzBivector) :
    lorentzBivectorPair (boostZBivector c s A) (boostZBivector c s B) =
      lorentzBivectorPair A B := by
  rcases A with ⟨AJ, AK⟩
  rcases B with ⟨BJ, BK⟩
  simp [lorentzBivectorPair, boostZBivector, dot3, boostZJ, boostZK]
  linear_combination
    (AJ 0 * BJ 0 + AJ 1 * BJ 1 - AK 0 * BK 0 - AK 1 * BK 1) * hcs

/-- The full Souriau exponent is invariant under the explicit x-axis boost
when both vector and bivector data are transformed. -/
theorem covariantSouriauPairing_boostX_invariant
    (c s : ℝ) (hcs : c ^ 2 - s ^ 2 = 1)
    (beta momentum : Fin 4 → ℝ) (thermalVorticity angularMomentum : LorentzBivector)
    (alphaP alphaN Z N : ℝ) :
    covariantSouriauPairing (boostXVec c s beta)
      (boostXBivector c s thermalVorticity) (boostXVec c s momentum)
      (boostXBivector c s angularMomentum) alphaP alphaN Z N =
    covariantSouriauPairing beta thermalVorticity momentum angularMomentum
      alphaP alphaN Z N := by
  unfold covariantSouriauPairing
  rw [minkDot_boostX_invariant c s hcs beta momentum,
    boostX_lorentzBivectorPair_invariant c s hcs]

/-- The full Souriau exponent is invariant under the explicit y-axis boost. -/
theorem covariantSouriauPairing_boostY_invariant
    (c s : ℝ) (hcs : c ^ 2 - s ^ 2 = 1)
    (beta momentum : Fin 4 → ℝ) (thermalVorticity angularMomentum : LorentzBivector)
    (alphaP alphaN Z N : ℝ) :
    covariantSouriauPairing (boostYVec c s beta)
      (boostYBivector c s thermalVorticity) (boostYVec c s momentum)
      (boostYBivector c s angularMomentum) alphaP alphaN Z N =
    covariantSouriauPairing beta thermalVorticity momentum angularMomentum
      alphaP alphaN Z N := by
  unfold covariantSouriauPairing
  rw [minkDot_boostY_invariant c s hcs beta momentum,
    boostY_lorentzBivectorPair_invariant c s hcs]

/-- The full Souriau exponent is invariant under the explicit z-axis boost. -/
theorem covariantSouriauPairing_boostZ_invariant
    (c s : ℝ) (hcs : c ^ 2 - s ^ 2 = 1)
    (beta momentum : Fin 4 → ℝ) (thermalVorticity angularMomentum : LorentzBivector)
    (alphaP alphaN Z N : ℝ) :
    covariantSouriauPairing (boostZVec c s beta)
      (boostZBivector c s thermalVorticity) (boostZVec c s momentum)
      (boostZBivector c s angularMomentum) alphaP alphaN Z N =
    covariantSouriauPairing beta thermalVorticity momentum angularMomentum
      alphaP alphaN Z N := by
  unfold covariantSouriauPairing
  rw [minkDot_boostZ_invariant c s hcs beta momentum,
    boostZ_lorentzBivectorPair_invariant c s hcs]

end InfoGeometry.Synthesis.CovariantSouriauPoincarePairing

end
