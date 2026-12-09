/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.OperatorAlgebra.PeirceSpine.PositroidClusterTwistPoset
import InfoGeometry.Core.IdempotentDefectIteration
import Mathlib.Algebra.Lie.Killing
import Mathlib.LinearAlgebra.Matrix.Notation

/-! Skew associative triple products remain in their Peirce corners. -/

namespace InfoGeometry.OperatorAlgebra.PeirceSpine

variable {B : Type*} [Ring B]

/-- The antisymmetrized associative homotope on the upper Peirce corner. -/
def upperHomotopeBracket (P C A Z : B) : B :=
  opKantorAnomaly (conePlus P A) (conePlus P Z) (coneMinus P C)

/-- The same upper-corner bracket written as the ordered triple cross-product
used in the transcript. This is a product in the associative Peirce carrier,
not the cross-product of the nonassociative `ZornVectorMatrix` algebra. -/
def upperCornerCrossProduct (P C A Z : B) : B :=
  conePlus P A * coneMinus P C * conePlus P Z -
    conePlus P Z * coneMinus P C * conePlus P A

/-- The upper homotope bracket is supported in the upper off-diagonal Peirce
corner and is square-zero for an idempotent cut. -/
theorem upperHomotopeBracket_corner_and_square_zero {P : B}
    (hP : P * P = P) (C A Z : B) :
    P * upperHomotopeBracket P C A Z = upperHomotopeBracket P C A Z ∧
    upperHomotopeBracket P C A Z * (1 - P) = upperHomotopeBracket P C A Z ∧
    upperHomotopeBracket P C A Z * upperHomotopeBracket P C A Z = 0 := by
  simp only [upperHomotopeBracket, opKantorAnomaly, conePlus, coneMinus]
  peirce_nf hP
  simp

/-- The upper homotope bracket is alternating in its two cone inputs. This
is a law of the associative Peirce homotope, not of the concrete Zorn
element commutator. -/
theorem upperHomotopeBracket_skew (P C A Z : B) :
    upperHomotopeBracket P C A Z = -upperHomotopeBracket P C Z A := by
  simp [upperHomotopeBracket, opKantorAnomaly, conePlus, coneMinus]

/-- The upper homotope bracket vanishes when its cone inputs agree. -/
theorem upperHomotopeBracket_self (P C A : B) :
    upperHomotopeBracket P C A A = 0 := by
  simp [upperHomotopeBracket, opKantorAnomaly]

/-- Additivity in the first upper-corner input of the fixed-reference
homotope bracket. -/
theorem upperHomotopeBracket_add_left (P C A A' Z : B) :
    upperHomotopeBracket P C (A + A') Z =
      upperHomotopeBracket P C A Z + upperHomotopeBracket P C A' Z := by
  simp only [upperHomotopeBracket, opKantorAnomaly, conePlus, coneMinus]
  noncomm_ring

/-- Additivity in the second upper-corner input of the fixed-reference
homotope bracket. -/
theorem upperHomotopeBracket_add_right (P C A Z Z' : B) :
    upperHomotopeBracket P C A (Z + Z') =
      upperHomotopeBracket P C A Z + upperHomotopeBracket P C A Z' := by
  simp only [upperHomotopeBracket, opKantorAnomaly, conePlus, coneMinus]
  noncomm_ring

/-- Ring homomorphisms transport the upper homotope bracket along with the
idempotent candidate and both of its oriented inputs. -/
theorem map_upperHomotopeBracket {D : Type*} [Ring D] (f : B →+* D)
    (P C A Z : B) :
    f (upperHomotopeBracket P C A Z) =
      upperHomotopeBracket (f P) (f C) (f A) (f Z) := by
  simp [upperHomotopeBracket, opKantorAnomaly, conePlus, coneMinus]

/-- The homotope bracket satisfies Jacobi for every idempotent and every
reference lower-corner element. -/
theorem upper_homotope_jacobi {P : B} (hP : P * P = P) (C A Z W : B) :
    upperHomotopeBracket P C A (upperHomotopeBracket P C Z W) +
      upperHomotopeBracket P C Z (upperHomotopeBracket P C W A) +
      upperHomotopeBracket P C W (upperHomotopeBracket P C A Z) = 0 := by
  simp only [upperHomotopeBracket, opKantorAnomaly, conePlus, coneMinus]
  peirce_nf hP

/-- The explicit associative Peirce triple cross-product satisfies Jacobi.
This theorem concerns the homotope product through a fixed lower-corner
reference, not the commutator or vector cross-product of split octonions. -/
theorem upper_corner_cross_product_jacobi {P : B} (hP : P * P = P)
    (C A Z W : B) :
    upperCornerCrossProduct P C A (upperCornerCrossProduct P C Z W) +
      upperCornerCrossProduct P C Z (upperCornerCrossProduct P C W A) +
      upperCornerCrossProduct P C W (upperCornerCrossProduct P C A Z) = 0 := by
  simpa [upperCornerCrossProduct, upperHomotopeBracket, opKantorAnomaly]
    using upper_homotope_jacobi hP C A Z W

/-- Lower-corner counterpart, written as an ordered triple cross-product
through a fixed upper-corner reference. -/
def lowerCornerCrossProduct (P A Y W : B) : B :=
  coneMinus P Y * conePlus P A * coneMinus P W -
    coneMinus P W * conePlus P A * coneMinus P Y

/-- The lower corner cross-product is supported in the lower off-diagonal
Peirce corner and is square-zero for an idempotent cut. -/
theorem lowerCornerCrossProduct_corner_and_square_zero {P : B}
    (hP : P * P = P) (A Y W : B) :
    (1 - P) * lowerCornerCrossProduct P A Y W = lowerCornerCrossProduct P A Y W ∧
    lowerCornerCrossProduct P A Y W * P = lowerCornerCrossProduct P A Y W ∧
    lowerCornerCrossProduct P A Y W * lowerCornerCrossProduct P A Y W = 0 := by
  simp only [lowerCornerCrossProduct, conePlus, coneMinus]
  peirce_nf hP
  simp

/-- The lower associative Peirce homotope cross-product also satisfies Jacobi. -/
theorem lower_corner_cross_product_jacobi {P : B} (hP : P * P = P)
    (A Y W U : B) :
    lowerCornerCrossProduct P A Y (lowerCornerCrossProduct P A W U) +
      lowerCornerCrossProduct P A W (lowerCornerCrossProduct P A U Y) +
      lowerCornerCrossProduct P A U (lowerCornerCrossProduct P A Y W) = 0 := by
  simp only [lowerCornerCrossProduct, conePlus, coneMinus]
  peirce_nf hP

theorem upper_kantor_anomaly_corner {P : B} (hP : P * P = P)
    (A C Z : B) :
    P * opKantorAnomaly (conePlus P A) (conePlus P Z) (coneMinus P C) * (1 - P) =
      opKantorAnomaly (conePlus P A) (conePlus P Z) (coneMinus P C) ∧
    opKantorAnomaly (conePlus P A) (conePlus P Z) (coneMinus P C) *
      opKantorAnomaly (conePlus P A) (conePlus P Z) (coneMinus P C) = 0 := by
  constructor <;> simp only [opKantorAnomaly, conePlus, coneMinus] <;> peirce_nf hP

theorem lower_kantor_anomaly_corner {P : B} (hP : P * P = P)
    (A C Z : B) :
    (1 - P) * opKantorAnomaly (coneMinus P A) (coneMinus P Z) (conePlus P C) * P =
      opKantorAnomaly (coneMinus P A) (coneMinus P Z) (conePlus P C) ∧
    opKantorAnomaly (coneMinus P A) (coneMinus P Z) (conePlus P C) *
      opKantorAnomaly (coneMinus P A) (coneMinus P Z) (conePlus P C) = 0 := by
  constructor <;> simp only [opKantorAnomaly, conePlus, coneMinus] <;> peirce_nf hP

/-- Pairing the upper skew triple with its reference lower corner gives
the commutator of the two associated upper-corner products. -/
theorem upper_anomaly_reference_pairing {P : B} (hP : P * P = P)
    (A C Z : B) :
    opKantorAnomaly (conePlus P A) (conePlus P Z) (coneMinus P C) * coneMinus P C =
      comm (qgtPlus P A C) (qgtPlus P Z C) := by
  simp only [opKantorAnomaly, comm, qgtPlus, conePlus, coneMinus]
  peirce_nf hP

/-- Pairing on the left yields the commutator of the lower-corner products.
The order of the two arguments is unchanged; there is no extra minus sign. -/
theorem upper_anomaly_left_reference_pairing (P A C Z : B) :
    coneMinus P C * upperHomotopeBracket P C A Z =
      comm (qgtMinus P A C) (qgtMinus P Z C) := by
  simp only [upperHomotopeBracket, opKantorAnomaly, comm, qgtMinus]
  noncomm_ring

/-- The lower reference corner intertwines the upper and lower commutators.
No inverse or equivalence of the two corners is assumed. -/
theorem reference_corner_commutator_intertwines (P A C Z : B) :
    coneMinus P C * comm (qgtPlus P A C) (qgtPlus P Z C) =
      comm (qgtMinus P A C) (qgtMinus P Z C) * coneMinus P C := by
  simp only [comm, qgtPlus, qgtMinus]
  noncomm_ring

/-- Defect iteration preserves the orthogonal Peirce separation of the two
corner commutators, while the reference cone transports every lower iterate
to its matching upper iterate. -/
theorem reference_corner_commutator_defect_orbits {P : B} (hP : P * P = P)
    (A C Z : B) (n m : ℕ) :
    InfoGeometry.Core.IdempotentGraphGrassmannian.idempotencyDefect^[n]
        (comm (qgtPlus P A C) (qgtPlus P Z C)) *
      InfoGeometry.Core.IdempotentGraphGrassmannian.idempotencyDefect^[m]
        (comm (qgtMinus P A C) (qgtMinus P Z C)) = 0 ∧
    InfoGeometry.Core.IdempotentGraphGrassmannian.idempotencyDefect^[m]
        (comm (qgtMinus P A C) (qgtMinus P Z C)) *
      InfoGeometry.Core.IdempotentGraphGrassmannian.idempotencyDefect^[n]
        (comm (qgtPlus P A C) (qgtPlus P Z C)) = 0 ∧
    InfoGeometry.Core.IdempotentGraphGrassmannian.idempotencyDefect^[n]
        (comm (qgtMinus P A C) (qgtMinus P Z C)) * coneMinus P C =
      coneMinus P C * InfoGeometry.Core.IdempotentGraphGrassmannian.idempotencyDefect^[n]
        (comm (qgtPlus P A C) (qgtPlus P Z C)) := by
  let upper := comm (qgtPlus P A C) (qgtPlus P Z C)
  let lower := comm (qgtMinus P A C) (qgtMinus P Z C)
  have hUpperLeft : P * upper = upper := by
    simp only [upper, comm, qgtPlus, conePlus, coneMinus]
    peirce_nf hP
  have hUpperRight : upper * P = upper := by
    simp only [upper, comm, qgtPlus, conePlus, coneMinus]
    peirce_nf hP
  have hLowerLeft : (1 - P) * lower = lower := by
    simp only [lower, comm, qgtMinus, conePlus, coneMinus]
    peirce_nf hP
  have hLowerRight : lower * (1 - P) = lower := by
    simp only [lower, comm, qgtMinus, conePlus, coneMinus]
    peirce_nf hP
  have hUpperLowerCut : P * (1 - P) = 0 := by simp [mul_sub, hP]
  have hLowerUpperCut : (1 - P) * P = 0 := by simp [sub_mul, hP]
  have hUpperIterLeft (k : ℕ) :
      P * InfoGeometry.Core.IdempotentGraphGrassmannian.idempotencyDefect^[k] upper =
        InfoGeometry.Core.IdempotentGraphGrassmannian.idempotencyDefect^[k] upper :=
    InfoGeometry.Core.IdempotentGraphGrassmannian.idempotencyDefect_iterates_left_support
      hUpperLeft k
  have hUpperIterRight (k : ℕ) :
      InfoGeometry.Core.IdempotentGraphGrassmannian.idempotencyDefect^[k] upper * P =
        InfoGeometry.Core.IdempotentGraphGrassmannian.idempotencyDefect^[k] upper :=
    InfoGeometry.Core.IdempotentGraphGrassmannian.idempotencyDefect_iterates_right_support
      hUpperRight k
  have hLowerIterLeft (k : ℕ) :
      (1 - P) * InfoGeometry.Core.IdempotentGraphGrassmannian.idempotencyDefect^[k] lower =
        InfoGeometry.Core.IdempotentGraphGrassmannian.idempotencyDefect^[k] lower :=
    InfoGeometry.Core.IdempotentGraphGrassmannian.idempotencyDefect_iterates_left_support
      hLowerLeft k
  have hLowerIterRight (k : ℕ) :
      InfoGeometry.Core.IdempotentGraphGrassmannian.idempotencyDefect^[k] lower * (1 - P) =
        InfoGeometry.Core.IdempotentGraphGrassmannian.idempotencyDefect^[k] lower :=
    InfoGeometry.Core.IdempotentGraphGrassmannian.idempotencyDefect_iterates_right_support
      hLowerRight k
  have hUpperLowerZero :
      InfoGeometry.Core.IdempotentGraphGrassmannian.idempotencyDefect^[n] upper *
        InfoGeometry.Core.IdempotentGraphGrassmannian.idempotencyDefect^[m] lower = 0 := by
    have hCut : P * InfoGeometry.Core.IdempotentGraphGrassmannian.idempotencyDefect^[m] lower = 0 := by
      calc
        _ = P * ((1 - P) * InfoGeometry.Core.IdempotentGraphGrassmannian.idempotencyDefect^[m] lower) := by
          exact congrArg (P * ·) (hLowerIterLeft m).symm
        _ = (P * (1 - P)) *
            InfoGeometry.Core.IdempotentGraphGrassmannian.idempotencyDefect^[m] lower := by
          rw [← mul_assoc]
        _ = 0 := by rw [hUpperLowerCut, zero_mul]
    calc
      _ = (InfoGeometry.Core.IdempotentGraphGrassmannian.idempotencyDefect^[n] upper * P) *
          InfoGeometry.Core.IdempotentGraphGrassmannian.idempotencyDefect^[m] lower := by
        rw [hUpperIterRight n]
      _ = InfoGeometry.Core.IdempotentGraphGrassmannian.idempotencyDefect^[n] upper *
          (P * InfoGeometry.Core.IdempotentGraphGrassmannian.idempotencyDefect^[m] lower) := by
        rw [mul_assoc]
      _ = 0 := by rw [hCut, mul_zero]
  have hLowerUpperZero :
      InfoGeometry.Core.IdempotentGraphGrassmannian.idempotencyDefect^[m] lower *
        InfoGeometry.Core.IdempotentGraphGrassmannian.idempotencyDefect^[n] upper = 0 := by
    have hCut : (1 - P) * InfoGeometry.Core.IdempotentGraphGrassmannian.idempotencyDefect^[n] upper = 0 := by
      calc
        _ = (1 - P) * (P * InfoGeometry.Core.IdempotentGraphGrassmannian.idempotencyDefect^[n] upper) := by
          exact congrArg ((1 - P) * ·) (hUpperIterLeft n).symm
        _ = ((1 - P) * P) *
            InfoGeometry.Core.IdempotentGraphGrassmannian.idempotencyDefect^[n] upper := by
          rw [← mul_assoc]
        _ = 0 := by rw [hLowerUpperCut, zero_mul]
    calc
      _ = (InfoGeometry.Core.IdempotentGraphGrassmannian.idempotencyDefect^[m] lower * (1 - P)) *
          InfoGeometry.Core.IdempotentGraphGrassmannian.idempotencyDefect^[n] upper := by
        rw [hLowerIterRight m]
      _ = InfoGeometry.Core.IdempotentGraphGrassmannian.idempotencyDefect^[m] lower *
          ((1 - P) * InfoGeometry.Core.IdempotentGraphGrassmannian.idempotencyDefect^[n] upper) := by
        rw [mul_assoc]
      _ = 0 := by rw [hCut, mul_zero]
  have hBase : lower * coneMinus P C = coneMinus P C * upper :=
    (reference_corner_commutator_intertwines P A C Z).symm
  have hOrbit (k : ℕ) :
      InfoGeometry.Core.IdempotentGraphGrassmannian.idempotencyDefect^[k] lower * coneMinus P C =
        coneMinus P C * InfoGeometry.Core.IdempotentGraphGrassmannian.idempotencyDefect^[k] upper := by
    induction k with
    | zero => exact hBase
    | succ k ih =>
        simpa only [Function.iterate_succ_apply'] using
          InfoGeometry.Core.IdempotentGraphGrassmannian.idempotencyDefect_intertwines ih
  exact ⟨hUpperLowerZero, hLowerUpperZero, hOrbit n⟩

/-! ## Skew tripotent Cayley completion

The split-complex relation `Ω² = -1` can be weakened to `Ω³ = -Ω`. The
resulting polynomial `1 + Ω²` is an idempotent support, and the corrected
Cartan element below is an involution without division. -/

/-- Polynomial Peirce supports associated to a skew-tripoten­t. -/
def quaternionSupport (Ω : B) : B := -(Ω * Ω)

def anisotropicSupport (Ω : B) : B := 1 + Ω * Ω

/-- The division-free involution obtained from `J` and a skew-tripoten­t. -/
def tripotentCayleyInvolution (J Ω : B) : B :=
  J * Ω + J * (1 + Ω * Ω)

/-- The Cayley numerator and its polynomial companion multiply to `2`. -/
theorem skewTripotent_cayley_product (Ω : B) (hΩ : Ω * Ω * Ω = -Ω) :
    (1 + Ω) * (2 - Ω + Ω * Ω) = 2 := by
  have htwo : (2 : B) = 1 + 1 := by norm_num
  calc
    (1 + Ω) * (2 - Ω + Ω * Ω) = 2 + Ω + Ω * Ω * Ω := by
      noncomm_ring
      norm_num
      ac_rfl
    _ = 2 := by rw [hΩ, htwo]; abel

/-- The polynomial `-Ω²` is idempotent when `Ω³ = -Ω`. -/
theorem quaternionSupport_idempotent (Ω : B)
    (hΩ : Ω * Ω * Ω = -Ω) :
    quaternionSupport Ω * quaternionSupport Ω = quaternionSupport Ω := by
  have hΩ4 : Ω * Ω * Ω * Ω = -(Ω * Ω) := by
    calc
      Ω * Ω * Ω * Ω = Ω * (Ω * Ω * Ω) := by noncomm_ring
      _ = Ω * (-Ω) := by rw [hΩ]
      _ = -(Ω * Ω) := by noncomm_ring
  have hΩ4' : (Ω * Ω) * (Ω * Ω) = -(Ω * Ω) := by
    calc
      (Ω * Ω) * (Ω * Ω) = Ω * Ω * Ω * Ω := by noncomm_ring
      _ = -(Ω * Ω) := hΩ4
  simp only [quaternionSupport]
  calc
    -(Ω * Ω) * -(Ω * Ω) = (Ω * Ω) * (Ω * Ω) := by noncomm_ring
    _ = -(Ω * Ω) := hΩ4'

/-- The complementary polynomial `1+Ω²` is idempotent and orthogonal to
`-Ω²`; their sum is the unit. -/
theorem skewTripotent_orthogonal_supports (Ω : B)
    (hΩ : Ω * Ω * Ω = -Ω) :
    quaternionSupport Ω * quaternionSupport Ω = quaternionSupport Ω ∧
    anisotropicSupport Ω * anisotropicSupport Ω = anisotropicSupport Ω ∧
    quaternionSupport Ω * anisotropicSupport Ω = 0 ∧
    anisotropicSupport Ω * quaternionSupport Ω = 0 ∧
    quaternionSupport Ω + anisotropicSupport Ω = 1 := by
  have hΩ4 : Ω * Ω * Ω * Ω = -(Ω * Ω) := by
    calc
      Ω * Ω * Ω * Ω = Ω * (Ω * Ω * Ω) := by noncomm_ring
      _ = Ω * (-Ω) := by rw [hΩ]
      _ = -(Ω * Ω) := by noncomm_ring
  have hΩ4' : (Ω * Ω) * (Ω * Ω) = -(Ω * Ω) := by
    calc
      (Ω * Ω) * (Ω * Ω) = Ω * Ω * Ω * Ω := by noncomm_ring
      _ = -(Ω * Ω) := hΩ4
  refine ⟨quaternionSupport_idempotent Ω hΩ, ?_, ?_, ?_, ?_⟩
  · simp only [anisotropicSupport, add_mul, mul_add, one_mul, mul_one]
    rw [hΩ4']
    abel
  · simp only [quaternionSupport, anisotropicSupport, neg_mul, mul_add, mul_one]
    rw [hΩ4']
    abel
  · simp only [anisotropicSupport, quaternionSupport, add_mul, mul_neg, one_mul]
    rw [hΩ4']
    abel
  · simp [quaternionSupport, anisotropicSupport]

/-- Under the split-quaternion anticommutation relation, the corrected
tripotent Cayley element is an involution over every ring. -/
theorem skewTripotent_cayley_involution (J Ω : B)
    (hJ : J * J = 1) (hΩ : Ω * Ω * Ω = -Ω)
    (hJΩ : J * Ω + Ω * J = 0) :
    tripotentCayleyInvolution J Ω * tripotentCayleyInvolution J Ω = 1 := by
  have hΩJ : Ω * J = -(J * Ω) := by
    calc
      Ω * J = (J * Ω + Ω * J) - J * Ω := by noncomm_ring
      _ = -(J * Ω) := by rw [hJΩ]; noncomm_ring
  have hJΩ' : J * Ω = -(Ω * J) := by
    calc
      J * Ω = (J * Ω + Ω * J) - Ω * J := by noncomm_ring
      _ = -(Ω * J) := by rw [hJΩ]; noncomm_ring
  have hJΩJ : J * Ω * J = -Ω := by
    calc
      J * Ω * J = -(Ω * J) * J := by rw [hJΩ']
      _ = -(Ω * (J * J)) := by
        rw [neg_mul]
        exact congrArg Neg.neg (mul_assoc Ω J J)
      _ = -Ω := by rw [hJ, mul_one]
  have hJΩ2 : J * Ω * Ω = Ω * Ω * J := by
    calc
      J * Ω * Ω = -(Ω * J) * Ω := by rw [hΩJ]; noncomm_ring
      _ = -(Ω * (J * Ω)) := by noncomm_ring
      _ = -(Ω * (-(Ω * J))) := by rw [hJΩ']
      _ = Ω * Ω * J := by noncomm_ring
  have hJΩ2' : J * (Ω * Ω) = Ω * Ω * J := by
    calc
      J * (Ω * Ω) = J * Ω * Ω := by noncomm_ring
      _ = Ω * Ω * J := hJΩ2
  have hΩ4 : Ω * Ω * Ω * Ω = -(Ω * Ω) := by
    calc
      Ω * Ω * Ω * Ω = Ω * (Ω * Ω * Ω) := by noncomm_ring
      _ = Ω * (-Ω) := by rw [hΩ]
      _ = -(Ω * Ω) := by noncomm_ring
  have hJΩ2J : J * (Ω * Ω) * J = Ω * Ω := by
    calc
      J * (Ω * Ω) * J = (Ω * Ω * J) * J := by rw [hJΩ2']
      _ = Ω * Ω * (J * J) := by noncomm_ring
      _ = Ω * Ω := by rw [hJ, mul_one]
  have hJqJ : J * (1 + Ω + Ω * Ω) * J = 1 - Ω + Ω * Ω := by
    simp only [add_mul, mul_add, one_mul, mul_one]
    rw [hJ, hJΩJ, hJΩ2J]
    abel
  have hΩ4' : (Ω * Ω) * (Ω * Ω) = -(Ω * Ω) := by
    calc
      (Ω * Ω) * (Ω * Ω) = Ω * Ω * Ω * Ω := by noncomm_ring
      _ = -(Ω * Ω) := hΩ4
  have hΩ4assoc : Ω * (Ω * (Ω * Ω)) = -(Ω * Ω) := by
    calc
      Ω * (Ω * (Ω * Ω)) = (Ω * Ω) * (Ω * Ω) := by noncomm_ring
      _ = -(Ω * Ω) := hΩ4'
  have hqprod : (1 - Ω + Ω * Ω) * (1 + Ω + Ω * Ω) = 1 := by
    noncomm_ring
    rw [hΩ4assoc]
    abel
  have hTform : tripotentCayleyInvolution J Ω = J * (1 + Ω + Ω * Ω) := by
    simp only [tripotentCayleyInvolution, add_mul]
    noncomm_ring
  rw [hTform]
  calc
    J * (1 + Ω + Ω * Ω) * (J * (1 + Ω + Ω * Ω)) =
        (J * (1 + Ω + Ω * Ω) * J) * (1 + Ω + Ω * Ω) := by noncomm_ring
    _ = 1 := by rw [hJqJ, hqprod]


/-- A cyclic additive functional annihilates the left reference pairing. -/
theorem upper_anomaly_left_reference_pairing_trace_zero
    {R : Type*} [AddCommGroup R] (τ : B →+ R)
    (hcyc : ∀ X Y : B, τ (X * Y) = τ (Y * X)) (P A C Z : B) :
    τ (coneMinus P C * upperHomotopeBracket P C A Z) = 0 := by
  rw [upper_anomaly_left_reference_pairing]
  change τ (qgtMinus P A C * qgtMinus P Z C - qgtMinus P Z C * qgtMinus P A C) = 0
  rw [map_sub, hcyc, sub_self]

/-- Sandwiching the upper homotope bracket between lower-corner elements
produces an element supported in the lower Peirce corner. This is a corner
statement, not an identification with a Zorn cross product. -/
theorem upper_anomaly_lower_sandwich_corner {P : B} (hP : P * P = P)
    (A C Z : B) :
    (1 - P) * (coneMinus P C * upperHomotopeBracket P C A Z * coneMinus P C) * P =
      coneMinus P C * upperHomotopeBracket P C A Z * coneMinus P C := by
  simp only [upperHomotopeBracket, opKantorAnomaly, conePlus, coneMinus]
  peirce_nf hP

/-- Any two such lower-corner sandwiches annihilate in this order, including
when their upper inputs and lower reference elements differ. -/
theorem upper_anomaly_lower_sandwich_mul_zero {P : B} (hP : P * P = P)
    (A C Z A' C' Z' : B) :
    (coneMinus P C * upperHomotopeBracket P C A Z * coneMinus P C) *
      (coneMinus P C' * upperHomotopeBracket P C' A' Z' * coneMinus P C') = 0 := by
  let X := coneMinus P C * upperHomotopeBracket P C A Z * coneMinus P C
  let Y := coneMinus P C' * upperHomotopeBracket P C' A' Z' * coneMinus P C'
  have hX : coneMinus P X = X := upper_anomaly_lower_sandwich_corner hP A C Z
  have hY : coneMinus P Y = Y := upper_anomaly_lower_sandwich_corner hP A' C' Z'
  change X * Y = 0
  calc
    X * Y = coneMinus P X * coneMinus P Y := by rw [hX, hY]
    _ = 0 := coneMinus_mul_coneMinus hP X Y

/-- The same lower-corner sandwich has grading eigenvalue minus two. -/
theorem upper_anomaly_lower_sandwich_grading {P : B} (hP : P * P = P)
    (A C Z : B) :
    comm (invS P) (coneMinus P C * upperHomotopeBracket P C A Z * coneMinus P C) =
      -((2 : ℤ) • (coneMinus P C * upperHomotopeBracket P C A Z * coneMinus P C)) := by
  simp only [upperHomotopeBracket, opKantorAnomaly, conePlus, coneMinus]
  peirce_nf hP

/-- The skew triple has the grading charge of the corner in which it lies. -/
theorem kantor_corner_anomaly_grading {P : B} (hP : P * P = P)
    (A C Z : B) :
    comm (invS P) (opKantorAnomaly (conePlus P A) (conePlus P Z) (coneMinus P C)) =
      (2 : ℤ) • opKantorAnomaly (conePlus P A) (conePlus P Z) (coneMinus P C) ∧
    comm (invS P) (opKantorAnomaly (coneMinus P A) (coneMinus P Z) (conePlus P C)) =
      -((2 : ℤ) • opKantorAnomaly (coneMinus P A) (coneMinus P Z) (conePlus P C)) := by
  constructor <;> simp only [opKantorAnomaly, comm, invS, conePlus, coneMinus] <;> peirce_nf hP

/-- An upper skew triple followed by any lower-corner element is neutral
for the Peirce grading. -/
theorem upper_anomaly_lower_pair_neutral {P : B} (hP : P * P = P)
    (A C Z W : B) :
    comm (invS P)
      (opKantorAnomaly (conePlus P A) (conePlus P Z) (coneMinus P C) * coneMinus P W) = 0 := by
  simp only [opKantorAnomaly, comm, invS, conePlus, coneMinus]
  peirce_nf hP

/-- A cyclic additive functional annihilates the reference-paired triple. -/
theorem upper_anomaly_reference_pairing_trace_zero
    {R : Type*} [AddCommGroup R] (τ : B →+ R)
    (hcyc : ∀ X Y : B, τ (X * Y) = τ (Y * X))
    {P : B} (hP : P * P = P) (A C Z : B) :
    τ (opKantorAnomaly (conePlus P A) (conePlus P Z) (coneMinus P C) * coneMinus P C) = 0 := by
  rw [upper_anomaly_reference_pairing hP]
  change τ (qgtPlus P A C * qgtPlus P Z C - qgtPlus P Z C * qgtPlus P A C) = 0
  rw [map_sub, hcyc, sub_self]

/-- The reference-paired triples obey Jacobi after a further commutator
with the third upper-corner product. -/
theorem upper_anomaly_reference_pairing_jacobi {P : B} (hP : P * P = P)
    (A₁ A₂ A₃ C : B) :
    comm (opKantorAnomaly (conePlus P A₁) (conePlus P A₂) (coneMinus P C) * coneMinus P C)
        (qgtPlus P A₃ C) +
      comm (opKantorAnomaly (conePlus P A₂) (conePlus P A₃) (coneMinus P C) * coneMinus P C)
        (qgtPlus P A₁ C) +
      comm (opKantorAnomaly (conePlus P A₃) (conePlus P A₁) (coneMinus P C) * coneMinus P C)
        (qgtPlus P A₂ C) = 0 := by
  rw [upper_anomaly_reference_pairing hP, upper_anomaly_reference_pairing hP,
    upper_anomaly_reference_pairing hP]
  unfold comm
  noncomm_ring

/-- The cyclic contraction of three upper corners through a fixed lower corner
is the alternating degree-three polynomial in their ordered corner products.
No identification with a color representation or determinant is asserted. -/
theorem upper_anomaly_cyclic_contraction (P : B)
    (A₁ A₂ A₃ C : B) :
    conePlus P A₁ * (coneMinus P C *
      upperHomotopeBracket P C A₂ A₃ * coneMinus P C) +
    conePlus P A₂ * (coneMinus P C *
      upperHomotopeBracket P C A₃ A₁ * coneMinus P C) +
    conePlus P A₃ * (coneMinus P C *
      upperHomotopeBracket P C A₁ A₂ * coneMinus P C) =
    qgtPlus P A₁ C * qgtPlus P A₂ C * qgtPlus P A₃ C -
    qgtPlus P A₁ C * qgtPlus P A₃ C * qgtPlus P A₂ C +
    qgtPlus P A₂ C * qgtPlus P A₃ C * qgtPlus P A₁ C -
    qgtPlus P A₂ C * qgtPlus P A₁ C * qgtPlus P A₃ C +
    qgtPlus P A₃ C * qgtPlus P A₁ C * qgtPlus P A₂ C -
    qgtPlus P A₃ C * qgtPlus P A₂ C * qgtPlus P A₁ C := by
  simp only [upperHomotopeBracket, opKantorAnomaly, qgtPlus]
  noncomm_ring

/-- The cyclic contraction is supported in the upper diagonal corner.
This support statement does not assert color-singlet invariance. -/
theorem upper_anomaly_cyclic_contraction_corner {P : B} (hP : P * P = P)
    (A₁ A₂ A₃ C : B) :
    P * (conePlus P A₁ * (coneMinus P C * upperHomotopeBracket P C A₂ A₃ * coneMinus P C) +
      conePlus P A₂ * (coneMinus P C * upperHomotopeBracket P C A₃ A₁ * coneMinus P C) +
      conePlus P A₃ * (coneMinus P C * upperHomotopeBracket P C A₁ A₂ * coneMinus P C)) * P =
    conePlus P A₁ * (coneMinus P C * upperHomotopeBracket P C A₂ A₃ * coneMinus P C) +
      conePlus P A₂ * (coneMinus P C * upperHomotopeBracket P C A₃ A₁ * coneMinus P C) +
      conePlus P A₃ * (coneMinus P C * upperHomotopeBracket P C A₁ A₂ * coneMinus P C) := by
  simp only [upperHomotopeBracket, opKantorAnomaly, conePlus, coneMinus]
  peirce_nf hP

/-- The cyclic contraction has zero Peirce grading charge. This follows from
its diagonal-corner support, without any color-group assumptions. -/
theorem upper_anomaly_cyclic_contraction_neutral {P : B} (hP : P * P = P)
    (A₁ A₂ A₃ C : B) :
    comm (invS P)
      (conePlus P A₁ * (coneMinus P C * upperHomotopeBracket P C A₂ A₃ * coneMinus P C) +
       conePlus P A₂ * (coneMinus P C * upperHomotopeBracket P C A₃ A₁ * coneMinus P C) +
       conePlus P A₃ * (coneMinus P C * upperHomotopeBracket P C A₁ A₂ * coneMinus P C)) = 0 := by
  have hcorner := upper_anomaly_cyclic_contraction_corner hP A₁ A₂ A₃ C
  conv_lhs => arg 2; rw [← hcorner]
  peirce_nf hP

/-- The cyclic contraction admits the opposite ordering: each commutator of
upper-corner products can be placed to the left of the remaining product. -/
theorem upper_anomaly_cyclic_contraction_right (P A₁ A₂ A₃ C : B) :
    conePlus P A₁ * (coneMinus P C * upperHomotopeBracket P C A₂ A₃ * coneMinus P C) +
      conePlus P A₂ * (coneMinus P C * upperHomotopeBracket P C A₃ A₁ * coneMinus P C) +
      conePlus P A₃ * (coneMinus P C * upperHomotopeBracket P C A₁ A₂ * coneMinus P C) =
    comm (qgtPlus P A₂ C) (qgtPlus P A₃ C) * qgtPlus P A₁ C +
      comm (qgtPlus P A₃ C) (qgtPlus P A₁ C) * qgtPlus P A₂ C +
      comm (qgtPlus P A₁ C) (qgtPlus P A₂ C) * qgtPlus P A₃ C := by
  rw [upper_anomaly_cyclic_contraction]
  unfold comm
  noncomm_ring

/-- Interchanging the first two inputs reverses the cyclic contraction.
This is algebraic alternation, not a fermionic-statistics assertion. -/
theorem upper_anomaly_cyclic_contraction_swap (P A₁ A₂ A₃ C : B) :
    (conePlus P A₂ * (coneMinus P C * upperHomotopeBracket P C A₁ A₃ * coneMinus P C) +
      conePlus P A₁ * (coneMinus P C * upperHomotopeBracket P C A₃ A₂ * coneMinus P C) +
      conePlus P A₃ * (coneMinus P C * upperHomotopeBracket P C A₂ A₁ * coneMinus P C)) =
    -(conePlus P A₁ * (coneMinus P C * upperHomotopeBracket P C A₂ A₃ * coneMinus P C) +
      conePlus P A₂ * (coneMinus P C * upperHomotopeBracket P C A₃ A₁ * coneMinus P C) +
      conePlus P A₃ * (coneMinus P C * upperHomotopeBracket P C A₁ A₂ * coneMinus P C)) := by
  rw [upper_anomaly_cyclic_contraction, upper_anomaly_cyclic_contraction]
  noncomm_ring

/-- The cyclic contraction vanishes when its first two inputs coincide.
The proof works even in characteristic two and does not divide by two. -/
theorem upper_anomaly_cyclic_contraction_repeat (P A Z C : B) :
    conePlus P A * (coneMinus P C * upperHomotopeBracket P C A Z * coneMinus P C) +
      conePlus P A * (coneMinus P C * upperHomotopeBracket P C Z A * coneMinus P C) +
      conePlus P Z * (coneMinus P C * upperHomotopeBracket P C A A * coneMinus P C) = 0 := by
  rw [upper_anomaly_cyclic_contraction]
  noncomm_ring

/-! ## Matrix realization of the ordered associative homotope

The corner multiplication below is represented inside the native matrix ring
over the original, possibly noncommutative coefficient ring. This preserves
the order of factors and makes the antisymmetric information observable. -/

/-- Upper-right embedding of a coefficient into the `2 × 2` matrix ring. -/
def associativeUpperCorner (x : B) : Matrix (Fin 2) (Fin 2) B :=
  !![0, x; 0, 0]

/-- Lower-left embedding used as the middle factor of the homotope. -/
def associativeLowerCorner (x : B) : Matrix (Fin 2) (Fin 2) B :=
  !![0, 0; x, 0]

/-- The upper-corner embedding is injective, so an ordered product recovered
in the matrix algebra retains the original coefficient exactly. -/
theorem associativeUpperCorner_injective :
    Function.Injective (associativeUpperCorner : B → Matrix (Fin 2) (Fin 2) B) := by
  intro x y h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) B => M 0 1) h
  simpa [associativeUpperCorner] using h01

/-- Ordered homotope recovery: upper × lower × upper realizes multiplication
in precisely the stated noncommutative order. -/
theorem associative_homotope_recovers_mul (x y : B) :
    associativeUpperCorner x * associativeLowerCorner (1 : B) *
        associativeUpperCorner y = associativeUpperCorner (x * y) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [associativeUpperCorner, associativeLowerCorner,
      Matrix.mul_apply, Fin.sum_univ_two]

/-- Reversing the two upper factors recovers the reverse product. -/
theorem associative_homotope_recovers_mul_reverse (x y : B) :
    associativeUpperCorner y * associativeLowerCorner (1 : B) *
        associativeUpperCorner x = associativeUpperCorner (y * x) :=
  associative_homotope_recovers_mul y x

/-- The antisymmetrized matrix homotope is exactly the embedded
noncommutative commutator. -/
theorem associative_homotope_recovers_commutator (x y : B) :
    associativeUpperCorner x * associativeLowerCorner (1 : B) *
        associativeUpperCorner y -
      associativeUpperCorner y * associativeLowerCorner (1 : B) *
        associativeUpperCorner x = associativeUpperCorner (x * y - y * x) := by
  rw [associative_homotope_recovers_mul, associative_homotope_recovers_mul_reverse]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [associativeUpperCorner]

/-- The symmetrized KKT product retains only the Jordan part of multiplication. -/
theorem associative_homotope_recovers_anticommutator (x y : B) :
    associativeUpperCorner x * associativeLowerCorner (1 : B) *
        associativeUpperCorner y +
      associativeUpperCorner y * associativeLowerCorner (1 : B) *
        associativeUpperCorner x = associativeUpperCorner (x * y + y * x) := by
  rw [associative_homotope_recovers_mul, associative_homotope_recovers_mul_reverse]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [associativeUpperCorner]

/-- On anticommuting coefficients the symmetrized homotope vanishes, while
the ordered homotope remains the embedded product. -/
theorem associative_homotope_anticommuting_readout (x y : B)
    (hxy : x * y = -(y * x)) :
    (associativeUpperCorner x * associativeLowerCorner (1 : B) *
        associativeUpperCorner y +
      associativeUpperCorner y * associativeLowerCorner (1 : B) *
        associativeUpperCorner x = 0) ∧
    (associativeUpperCorner x * associativeLowerCorner (1 : B) *
        associativeUpperCorner y = associativeUpperCorner (x * y)) := by
  constructor
  · rw [associative_homotope_recovers_anticommutator]
    rw [hxy]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [associativeUpperCorner]
  · exact associative_homotope_recovers_mul x y

/-- The three-graded matrix commutator recovers the KKT triple product in
its ordered noncommutative form. The middle argument is the lower-left
matrix corner; no symmetrization or commutative coefficient assumption is
used. -/
theorem associative_matrix_kkt_triple_product (x y z : B) :
    (associativeUpperCorner x * associativeLowerCorner y -
        associativeLowerCorner y * associativeUpperCorner x) *
        associativeUpperCorner z -
      associativeUpperCorner z *
        (associativeUpperCorner x * associativeLowerCorner y -
          associativeLowerCorner y * associativeUpperCorner x) =
      associativeUpperCorner (x * y * z + z * y * x) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [associativeUpperCorner, associativeLowerCorner,
      Matrix.mul_apply, Fin.sum_univ_two] <;> noncomm_ring

/-! ## The corrected Peirce Walsh operator

This superoperator keeps the operator order in `K * X * K + J * X`.  The
identities below use only the Cl(1,1) relations and hold in a possibly
noncommutative coefficient ring. -/

/-- The ordered Walsh-type superoperator associated to a Cl(1,1) pair. -/
def peirceWalshOperator (J Ω X : B) : B :=
  (J * Ω) * X * (J * Ω) + J * X

/-- The algebraic relations needed to square the Walsh operator. -/
theorem peirceWalshOperator_square (J Ω X : B)
    (hJ : J * J = 1) (hΩ : Ω * Ω = -1)
    (hanticomm : J * Ω + Ω * J = 0) :
    peirceWalshOperator J Ω (peirceWalshOperator J Ω X) = 2 • X := by
  have hΩJ : Ω * J = -(J * Ω) := by
    calc
      Ω * J = (J * Ω + Ω * J) - J * Ω := by abel
      _ = -(J * Ω) := by rw [hanticomm, zero_sub]
  let K := J * Ω
  have hK2 : K * K = 1 := by
    dsimp [K]
    calc
      (J * Ω) * (J * Ω) = J * (Ω * J) * Ω := by noncomm_ring
      _ = J * (-(J * Ω)) * Ω := by rw [hΩJ]
      _ = 1 := by simp [mul_assoc, hJ, hΩ]
  have hcross : K * J + J * K = 0 := by
    dsimp [K]
    calc
      (J * Ω) * J + J * (J * Ω) = J * (Ω * J) + (J * J) * Ω := by
        noncomm_ring
      _ = J * (-(J * Ω)) + 1 * Ω := by rw [hΩJ, hJ]
      _ = 0 := by
        calc
          J * (-(J * Ω)) + 1 * Ω = J * (-(J * Ω)) + Ω := by simp
          _ = -(J * (J * Ω)) + Ω := by rw [mul_neg]
          _ = -((J * J) * Ω) + Ω := by congr 1; noncomm_ring
          _ = 0 := by rw [hJ]; simp
  change K * (K * X * K + J * X) * K + J * (K * X * K + J * X) = 2 • X
  calc
    K * (K * X * K + J * X) * K + J * (K * X * K + J * X) =
        (K * K) * X * (K * K) + (K * J + J * K) * X * K + (J * J) * X := by
      noncomm_ring
    _ = X + X := by rw [hK2, hcross, hJ]; simp
    _ = 2 • X := by abel

/-- The first four Walsh outputs, with the signs fixed by the operator-order
definition rather than inferred from a mnemonic gate name. -/
theorem peirceWalshOperator_basis (J Ω : B)
    (hJ : J * J = 1) (hΩ : Ω * Ω = -1)
    (hanticomm : J * Ω + Ω * J = 0) :
    peirceWalshOperator J Ω 1 = 1 + J ∧
    peirceWalshOperator J Ω J = 1 - J ∧
    peirceWalshOperator J Ω (J * Ω) = J * Ω + Ω ∧
    peirceWalshOperator J Ω Ω = J * Ω - Ω := by
  have hΩJ : Ω * J = -(J * Ω) := by
    calc
      Ω * J = (J * Ω + Ω * J) - J * Ω := by abel
      _ = -(J * Ω) := by rw [hanticomm, zero_sub]
  have hK2 : (J * Ω) * (J * Ω) = 1 := by
    calc
      (J * Ω) * (J * Ω) = J * (Ω * J) * Ω := by noncomm_ring
      _ = J * (-(J * Ω)) * Ω := by rw [hΩJ]
      _ = 1 := by simp [mul_assoc, hJ, hΩ]
  have hKJ : (J * Ω) * J = -Ω := by
    calc
      (J * Ω) * J = J * (Ω * J) := by noncomm_ring
      _ = J * (-(J * Ω)) := by rw [hΩJ]
      _ = -Ω := by
        calc
          J * (-(J * Ω)) = -(J * (J * Ω)) := by rw [mul_neg]
          _ = -Ω := by rw [← mul_assoc, hJ, one_mul]
  have hJK : J * (J * Ω) = Ω := by
    calc
      J * (J * Ω) = (J * J) * Ω := by noncomm_ring
      _ = Ω := by rw [hJ, one_mul]
  have hOmegaK : Ω * (J * Ω) = J := by
    calc
      Ω * (J * Ω) = (Ω * J) * Ω := by noncomm_ring
      _ = -(J * Ω) * Ω := by rw [hΩJ]
      _ = J := by
        calc
          -(J * Ω) * Ω = -((J * Ω) * Ω) := by rw [neg_mul]
          _ = -(J * (Ω * Ω)) := by congr 1; noncomm_ring
          _ = J := by rw [hΩ]; simp
  have hKJK : (J * Ω) * J * (J * Ω) = -J := by
    calc
      (J * Ω) * J * (J * Ω) = -Ω * (J * Ω) := by rw [hKJ]
      _ = -J := by rw [neg_mul, hOmegaK]
  have hKΩK : (J * Ω) * Ω * (J * Ω) = -Ω := by
    calc
      (J * Ω) * Ω * (J * Ω) = J * (Ω * Ω) * (J * Ω) := by noncomm_ring
      _ = -Ω := by
        rw [hΩ]
        calc
          J * -1 * (J * Ω) = -(J * (J * Ω)) := by noncomm_ring
          _ = -Ω := by rw [hJK]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [peirceWalshOperator, hK2]
  · change (J * Ω) * J * (J * Ω) + J * J = 1 - J
    rw [hKJK, hJ]
    abel
  · change (J * Ω) * (J * Ω) * (J * Ω) + J * (J * Ω) = J * Ω + Ω
    rw [hK2, hJK]
    simp
  · change (J * Ω) * Ω * (J * Ω) + J * Ω = J * Ω - Ω
    rw [hKΩK]
    abel

section MatrixWitness

/-- The `2 × 2` homotope matrix algebra is genuinely noncommutative over every
nontrivial coefficient ring. -/
theorem matTwo_homotope_noncommute [Nontrivial B] :
    ∃ matI matJ : Matrix (Fin 2) (Fin 2) B,
      matI * matJ ≠ matJ * matI := by
  refine ⟨!![(0 : B), 1; 0, 0], !![0, 0; 1, 0], ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) B => M 0 0) h
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00

end MatrixWitness

section CubicDerivationCartanInvolution

set_option autoImplicit false

/-- Cartan involution `Θ = Q - P = 1 + 2 A²` associated with a cubic endomorphism `A³ = -A`. -/
def cubicCartanTheta {R L : Type*} [Ring R] [AddCommGroup L] [Module R L]
    (A : Module.End R L) : Module.End R L :=
  anisotropicSupport A - quaternionSupport A

theorem cubicCartanTheta_sq {R L : Type*} [Ring R] [AddCommGroup L] [Module R L]
    (A : Module.End R L) (hA3 : A * A * A = -A) :
    cubicCartanTheta A * cubicCartanTheta A = 1 := by
  obtain ⟨hPP, hQQ, hPQ, hQP, hsum⟩ := skewTripotent_orthogonal_supports A hA3
  unfold cubicCartanTheta
  calc
    (anisotropicSupport A - quaternionSupport A) *
        (anisotropicSupport A - quaternionSupport A)
        = anisotropicSupport A * anisotropicSupport A -
            anisotropicSupport A * quaternionSupport A -
            quaternionSupport A * anisotropicSupport A +
            quaternionSupport A * quaternionSupport A := by noncomm_ring
    _ = anisotropicSupport A + quaternionSupport A := by
          rw [hQQ, hQP, hPQ, hPP, sub_zero, sub_zero]
    _ = 1 := by rw [add_comm, hsum]

theorem cubicCartanTheta_anisotropic_apply
    {R L : Type*} [Ring R] [AddCommGroup L] [Module R L]
    (A : Module.End R L) (hA3 : A * A * A = -A) (x : L) :
    cubicCartanTheta A (anisotropicSupport A x) = anisotropicSupport A x := by
  obtain ⟨_, hQQ, hPQ, _, _⟩ := skewTripotent_orthogonal_supports A hA3
  unfold cubicCartanTheta
  change (anisotropicSupport A - quaternionSupport A) (anisotropicSupport A x) = _
  rw [LinearMap.sub_apply, ← Module.End.mul_apply (anisotropicSupport A),
    ← Module.End.mul_apply (quaternionSupport A), hQQ, hPQ, LinearMap.zero_apply, sub_zero]

theorem cubicCartanTheta_quaternion_apply
    {R L : Type*} [Ring R] [AddCommGroup L] [Module R L]
    (A : Module.End R L) (hA3 : A * A * A = -A) (x : L) :
    cubicCartanTheta A (quaternionSupport A x) = -(quaternionSupport A x) := by
  obtain ⟨hPP, _, _, hQP, _⟩ := skewTripotent_orthogonal_supports A hA3
  unfold cubicCartanTheta
  change (anisotropicSupport A - quaternionSupport A) (quaternionSupport A x) = _
  rw [LinearMap.sub_apply, ← Module.End.mul_apply (anisotropicSupport A),
    ← Module.End.mul_apply (quaternionSupport A), hQP, hPP, LinearMap.zero_apply, zero_sub]

/-- Any Lie derivation `A` satisfying `A³ = -A` over a scalar ring with `3` invertible
turns `Θ = I + 2A²` into a Lie algebra involution `L ≃ₗ⁅R⁆ L` (a Cartan decomposition
`g = k ⊕ p` with `k = range Q = ker A` and `p = range P`). -/
theorem cubicCartanTheta_map_lie
    {R L : Type*} [CommRing R] [Invertible (3 : R)] [LieRing L] [LieAlgebra R L]
    (A : Module.End R L) (hder : ∀ x y : L, A ⁅x, y⁆ = ⁅A x, y⁆ + ⁅x, A y⁆)
    (hA3 : A * A * A = -A) (x y : L) :
    cubicCartanTheta A ⁅x, y⁆ = ⁅cubicCartanTheta A x, cubicCartanTheta A y⁆ := by
  let P := quaternionSupport A
  let Q := anisotropicSupport A
  have hPQ_sum : ∀ z : L, Q z + P z = z := by
    intro z
    obtain ⟨_, _, _, _, hsum⟩ := skewTripotent_orthogonal_supports A hA3
    have hz := congrArg (fun f : Module.End R L => f z) hsum
    simpa [P, Q, add_comm] using hz
  have hAQ : ∀ z : L, A (Q z) = 0 := by
    intro z
    change A (z + (A * A) z) = 0
    rw [map_add, ← Module.End.mul_apply A (A * A), ← mul_assoc A A A, hA3]
    simp
  have hA2P : ∀ z : L, (A * A) (P z) = -(P z) := by
    intro z
    obtain ⟨hPP, _, _, _, _⟩ := skewTripotent_orthogonal_supports A hA3
    have hP_def : P = -(A * A) := rfl
    calc
      (A * A) (P z) = (-P) (P z) := by simp [P, quaternionSupport]
      _ = -((P * P) z) := by simp [Module.End.mul_apply]
      _ = -(P z) := by rw [hPP]
  -- Bracket relations on `k = range Q` and `p = range P`
  have hkk : ∀ u v : L, A u = 0 → A v = 0 → A ⁅u, v⁆ = 0 := by
    intro u v hu hv
    rw [hder u v, hu, hv, zero_lie, lie_zero, add_zero]
  have hkp : ∀ u v : L, A u = 0 → (A * A) v = -v → (A * A) ⁅u, v⁆ = -⁅u, v⁆ := by
    intro u v hu hv
    have h1 : A ⁅u, v⁆ = ⁅u, A v⁆ := by rw [hder u v, hu, zero_lie, zero_add]
    calc
      (A * A) ⁅u, v⁆ = A (A ⁅u, v⁆) := rfl
      _ = A ⁅u, A v⁆ := by rw [h1]
      _ = ⁅A u, A v⁆ + ⁅u, (A * A) v⁆ := by rw [hder u (A v)]; rfl
      _ = -⁅u, v⁆ := by rw [hu, hv, zero_lie, zero_add, lie_neg]
  have hpk : ∀ u v : L, (A * A) u = -u → A v = 0 → (A * A) ⁅u, v⁆ = -⁅u, v⁆ := by
    intro u v hu hv
    calc
      (A * A) ⁅u, v⁆ = (A * A) (-⁅v, u⁆) := by rw [← lie_skew u v]
      _ = -((A * A) ⁅v, u⁆) := by rw [map_neg]
      _ = -(-⁅v, u⁆) := by rw [hkp v u hv hu]
      _ = ⁅v, u⁆ := neg_neg _
      _ = -⁅u, v⁆ := by rw [← lie_skew v u]
  have hpp : ∀ u v : L, (A * A) u = -u → (A * A) v = -v → A ⁅u, v⁆ = 0 := by
    intro u v hu hv
    have hAxy_sq : (A * A) ⁅u, v⁆ = -⁅u, v⁆ + (⁅A u, A v⁆ + ⁅A u, A v⁆) - ⁅u, v⁆ := by
      calc
        (A * A) ⁅u, v⁆ = A (A ⁅u, v⁆) := rfl
        _ = A (⁅A u, v⁆ + ⁅u, A v⁆) := by rw [hder u v]
        _ = (⁅(A * A) u, v⁆ + ⁅A u, A v⁆) + (⁅A u, A v⁆ + ⁅u, (A * A) v⁆) := by
              rw [map_add, hder (A u) v, hder u (A v)]; rfl
        _ = -⁅u, v⁆ + (⁅A u, A v⁆ + ⁅A u, A v⁆) - ⁅u, v⁆ := by
              rw [hu, hv, neg_lie, lie_neg]; abel
    have hAAuAv : A ⁅A u, A v⁆ = -A ⁅u, v⁆ := by
      calc
        A ⁅A u, A v⁆ = ⁅(A * A) u, A v⁆ + ⁅A u, (A * A) v⁆ := by rw [hder (A u) (A v)]; rfl
        _ = ⁅-u, A v⁆ + ⁅A u, -v⁆ := by rw [hu, hv]
        _ = -(⁅u, A v⁆ + ⁅A u, v⁆) := by rw [neg_lie, lie_neg]; abel
        _ = -A ⁅u, v⁆ := by rw [hder u v, add_comm]
    have hcube : A ((A * A) ⁅u, v⁆) = -A ⁅u, v⁆ := by
      rw [← Module.End.mul_apply A (A * A), ← mul_assoc A A A, hA3]
      rfl
    have h4 : -A ⁅u, v⁆ = -(4 • A ⁅u, v⁆) := by
      calc
        -A ⁅u, v⁆ = A ((A * A) ⁅u, v⁆) := hcube.symm
        _ = -A ⁅u, v⁆ + (A ⁅A u, A v⁆ + A ⁅A u, A v⁆) - A ⁅u, v⁆ := by
              rw [hAxy_sq, map_sub, map_add, map_add, map_neg]
        _ = -(4 • A ⁅u, v⁆) := by
              rw [hAAuAv]
              rw [show (4 : ℕ) = 1 + 1 + 1 + 1 by rfl, add_nsmul, add_nsmul, add_nsmul, one_nsmul]
              abel
    have h41 : 4 • A ⁅u, v⁆ = A ⁅u, v⁆ := neg_injective h4.symm
    rw [show (4 : ℕ) = 3 + 1 by rfl, add_nsmul, one_nsmul] at h41
    have h3 : 3 • A ⁅u, v⁆ = 0 := add_right_cancel (h41.trans (zero_add _).symm)
    have h3R : (3 : R) • A ⁅u, v⁆ = 0 := by
      simpa using (Nat.cast_smul_eq_nsmul R 3 (A ⁅u, v⁆)).trans h3
    simpa [smul_smul] using congrArg (⅟(3 : R) • ·) h3R
  -- Notice `Θ z = z` when `A z = 0` and `Θ z = -z` when `A² z = -z`
  have hTheta_of_k : ∀ z : L, A z = 0 → cubicCartanTheta A z = z := by
    intro z hz
    have hQz : Q z = z := by
      change z + (A * A) z = z
      rw [Module.End.mul_apply, hz, map_zero, add_zero]
    rw [← hQz]
    exact cubicCartanTheta_anisotropic_apply A hA3 z
  have hTheta_of_p : ∀ z : L, (A * A) z = -z → cubicCartanTheta A z = -z := by
    intro z hz
    have hPz : P z = z := by
      change -((A * A) z) = z
      rw [hz, neg_neg]
    rw [← hPz]
    exact cubicCartanTheta_quaternion_apply A hA3 z
  -- Split `x = Q x + P x`, `y = Q y + P y`
  have hTheta_Q : ∀ z : L, cubicCartanTheta A (Q z) = Q z :=
    fun z => cubicCartanTheta_anisotropic_apply A hA3 z
  have hTheta_P : ∀ z : L, cubicCartanTheta A (P z) = -(P z) :=
    fun z => cubicCartanTheta_quaternion_apply A hA3 z
  have hQxQy : cubicCartanTheta A ⁅Q x, Q y⁆ = ⁅Q x, Q y⁆ :=
    hTheta_of_k _ (hkk _ _ (hAQ x) (hAQ y))
  have hQxPy : cubicCartanTheta A ⁅Q x, P y⁆ = -⁅Q x, P y⁆ :=
    hTheta_of_p _ (hkp _ _ (hAQ x) (hA2P y))
  have hPxQy : cubicCartanTheta A ⁅P x, Q y⁆ = -⁅P x, Q y⁆ :=
    hTheta_of_p _ (hpk _ _ (hA2P x) (hAQ y))
  have hPxPy : cubicCartanTheta A ⁅P x, P y⁆ = ⁅P x, P y⁆ :=
    hTheta_of_k _ (hpp _ _ (hA2P x) (hA2P y))
  calc
    cubicCartanTheta A ⁅x, y⁆
        = cubicCartanTheta A ⁅Q x + P x, Q y + P y⁆ := by rw [hPQ_sum x, hPQ_sum y]
    _ = cubicCartanTheta A ⁅Q x, Q y⁆ + cubicCartanTheta A ⁅Q x, P y⁆ +
          cubicCartanTheta A ⁅P x, Q y⁆ + cubicCartanTheta A ⁅P x, P y⁆ := by
          simp only [add_lie, lie_add, map_add]; abel
    _ = ⁅Q x, Q y⁆ - ⁅Q x, P y⁆ - ⁅P x, Q y⁆ + ⁅P x, P y⁆ := by
          rw [hQxQy, hQxPy, hPxQy, hPxPy]; abel
    _ = ⁅Q x - P x, Q y - P y⁆ := by
          simp only [sub_lie, lie_sub]; abel
    _ = ⁅cubicCartanTheta A x, cubicCartanTheta A y⁆ := by
          have hx : cubicCartanTheta A x = Q x - P x := by
            conv_lhs => rw [← hPQ_sum x, map_add, hTheta_Q, hTheta_P, ← sub_eq_add_neg]
          have hy : cubicCartanTheta A y = Q y - P y := by
            conv_lhs => rw [← hPQ_sum y, map_add, hTheta_Q, hTheta_P, ← sub_eq_add_neg]
          rw [hx, hy]

/-- Package `Θ = I + 2 A²` as a Lie algebra automorphism `L ≃ₗ⁅R⁆ L`. -/
def cubicCartanLieEquiv
    {R L : Type*} [CommRing R] [Invertible (3 : R)] [LieRing L] [LieAlgebra R L]
    (A : Module.End R L) (hder : ∀ x y : L, A ⁅x, y⁆ = ⁅A x, y⁆ + ⁅x, A y⁆)
    (hA3 : A * A * A = -A) : L ≃ₗ⁅R⁆ L where
  toLinearMap := cubicCartanTheta A
  invFun := cubicCartanTheta A
  left_inv x := by
    have := congrArg (fun f : Module.End R L => f x) (cubicCartanTheta_sq A hA3)
    simpa using this
  right_inv x := by
    have := congrArg (fun f : Module.End R L => f x) (cubicCartanTheta_sq A hA3)
    simpa using this
  map_lie' {x y} := cubicCartanTheta_map_lie A hder hA3 x y

/-- The Cartan involution `Θ = I + 2 A²` preserves the Killing form and makes `-B(-, Θ -)`
symmetric automatically. -/
theorem killingForm_cubicCartanTheta_invariant_and_symm
    {R L : Type*} [CommRing R] [Invertible (3 : R)] [LieRing L] [LieAlgebra R L]
    [Module.Free R L] [Module.Finite R L]
    (A : Module.End R L) (hder : ∀ x y : L, A ⁅x, y⁆ = ⁅A x, y⁆ + ⁅x, A y⁆)
    (hA3 : A * A * A = -A) (x y : L) :
    killingForm R L (cubicCartanTheta A x) (cubicCartanTheta A y) = killingForm R L x y ∧
      -(killingForm R L x (cubicCartanTheta A y)) = -(killingForm R L y (cubicCartanTheta A x)) := by
  let Θ := cubicCartanLieEquiv A hder hA3
  have hinv_all : ∀ a b : L,
      killingForm R L (cubicCartanTheta A a) (cubicCartanTheta A b) = killingForm R L a b :=
    fun a b => LieAlgebra.killingForm_of_equiv_apply Θ a b
  have hinv : killingForm R L (cubicCartanTheta A x) (cubicCartanTheta A y) =
      killingForm R L x y :=
    hinv_all x y
  have hsymm : killingForm R L x (cubicCartanTheta A y) =
      killingForm R L y (cubicCartanTheta A x) := by
    calc
      killingForm R L x (cubicCartanTheta A y)
          = killingForm R L (cubicCartanTheta A x) (cubicCartanTheta A (cubicCartanTheta A y)) :=
              (hinv_all x (cubicCartanTheta A y)).symm
      _ = killingForm R L (cubicCartanTheta A x) y := by
            have h2 := congrArg (fun f : Module.End R L => f y) (cubicCartanTheta_sq A hA3)
            simpa using congrArg (killingForm R L (cubicCartanTheta A x)) h2
      _ = killingForm R L y (cubicCartanTheta A x) := LieModule.traceForm_comm R L L _ _
  exact ⟨hinv, congrArg Neg.neg hsymm⟩

/-- Killing orthogonality of `k = range Q` and `p = range P` when `2` and `3` are invertible. -/
theorem killingForm_anisotropicSupport_quaternionSupport_eq_zero
    {R L : Type*} [CommRing R] [Invertible (2 : R)] [Invertible (3 : R)]
    [LieRing L] [LieAlgebra R L] [Module.Free R L] [Module.Finite R L]
    (A : Module.End R L) (hder : ∀ x y : L, A ⁅x, y⁆ = ⁅A x, y⁆ + ⁅x, A y⁆)
    (hA3 : A * A * A = -A) (x y : L) :
    killingForm R L (anisotropicSupport A x) (quaternionSupport A y) = 0 := by
  have hinv :
      killingForm R L (anisotropicSupport A x) (quaternionSupport A y) =
        -(killingForm R L (anisotropicSupport A x) (quaternionSupport A y)) := by
    calc
      killingForm R L (anisotropicSupport A x) (quaternionSupport A y)
          = killingForm R L (cubicCartanTheta A (anisotropicSupport A x))
              (cubicCartanTheta A (quaternionSupport A y)) :=
            (killingForm_cubicCartanTheta_invariant_and_symm A hder hA3 _ _).1.symm
      _ = killingForm R L (anisotropicSupport A x) (-(quaternionSupport A y)) := by
            rw [cubicCartanTheta_anisotropic_apply A hA3, cubicCartanTheta_quaternion_apply A hA3]
      _ = -(killingForm R L (anisotropicSupport A x) (quaternionSupport A y)) := by
            rw [map_neg]
  have h2 :
      (2 : R) * killingForm R L (anisotropicSupport A x) (quaternionSupport A y) = 0 := by
    rw [two_mul]
    exact add_eq_zero_iff_eq_neg.mpr hinv
  calc
    killingForm R L (anisotropicSupport A x) (quaternionSupport A y)
        = ⅟(2 : R) * ((2 : R) * killingForm R L (anisotropicSupport A x) (quaternionSupport A y)) := by
            rw [← mul_assoc, invOf_mul_self, one_mul]
    _ = 0 := by rw [h2, mul_zero]

/-- Specialization to the adjoint operator `ad R L J` whenever `(ad R L J)^3 = -ad R L J`. -/
def adjointCubicCartanLieEquiv
    {R L : Type*} [CommRing R] [Invertible (3 : R)] [LieRing L] [LieAlgebra R L]
    (J : L) (hcubic : LieAlgebra.ad R L J ^ 3 = -LieAlgebra.ad R L J) :
    L ≃ₗ⁅R⁆ L :=
  cubicCartanLieEquiv (LieAlgebra.ad R L J)
    (fun x y => by simpa only [LieAlgebra.ad_apply] using leibniz_lie J x y)
    (by simpa [pow_succ', pow_two, mul_assoc] using hcubic)

/-- For `A³ = -A`, `anisotropicSupport A` is a native `LinearMap.IsProj` onto `ker A`,
and `quaternionSupport A` is a native `LinearMap.IsProj` onto `range A`, where `A` restricts
to an almost-complex operator `A_act² = -1`. -/
theorem cubic_supports_isProj_and_range_sq_neg_one
    {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
    (A : Module.End R V) (hA3 : A * A * A = -A) :
    LinearMap.IsProj (LinearMap.ker A) (anisotropicSupport A) ∧
      LinearMap.IsProj (LinearMap.range A) (quaternionSupport A) ∧
      (A.restrict fun x (_ : x ∈ LinearMap.range A) =>
          LinearMap.mem_range.mpr ⟨x, rfl⟩) ^ 2 = -1 := by
  obtain ⟨hPP, hQQ, _, _, _⟩ := skewTripotent_orthogonal_supports A hA3
  have hQ_range : LinearMap.range (anisotropicSupport A) = LinearMap.ker A := by
    apply le_antisymm
    · rintro y ⟨x, rfl⟩
      rw [LinearMap.mem_ker]
      change A (x + (A * A) x) = 0
      rw [map_add, ← Module.End.mul_apply A (A * A), ← mul_assoc A A A, hA3]
      simp
    · intro y hy
      refine ⟨y, ?_⟩
      change y + (A * A) y = y
      rw [Module.End.mul_apply, LinearMap.mem_ker.mp hy, map_zero, add_zero]
  have hP_range : LinearMap.range (quaternionSupport A) = LinearMap.range A := by
    apply le_antisymm
    · rintro y ⟨x, rfl⟩
      refine ⟨-(A x), ?_⟩
      simp [quaternionSupport]
    · rintro y ⟨x, rfl⟩
      refine ⟨A x, ?_⟩
      change -((A * A) (A x)) = A x
      rw [← Module.End.mul_apply (A * A) A, hA3]
      simp
  have hprojQ : LinearMap.IsProj (LinearMap.ker A) (anisotropicSupport A) := by
    rw [← hQ_range]
    exact (LinearMap.isProj_range_iff_isIdempotentElem _).mpr hQQ
  have hprojP : LinearMap.IsProj (LinearMap.range A) (quaternionSupport A) := by
    rw [← hP_range]
    exact (LinearMap.isProj_range_iff_isIdempotentElem _).mpr hPP
  refine ⟨hprojQ, hprojP, ?_⟩
  ext ⟨y, x, rfl⟩
  change A (A (A x)) = -(A x)
  rw [← Module.End.mul_apply A A, ← Module.End.mul_apply (A * A) A, hA3, LinearMap.neg_apply]

end CubicDerivationCartanInvolution

end InfoGeometry.OperatorAlgebra.PeirceSpine
