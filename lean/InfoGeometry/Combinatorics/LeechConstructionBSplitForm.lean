/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Combinatorics.LeechConstructionBIdentification
import InfoGeometry.Combinatorics.LeechConstructionBIndex
import InfoGeometry.Combinatorics.LeechEvenIntegral
import Mathlib.LinearAlgebra.Basis.Basic
set_option autoImplicit false

/-!
# An integral split-signature form on the Construction-B carrier

The positive-definite coordinate norm is not the only bilinear form one can
put on the same carrier. This file restricts the diagonal form with twelve
positive and twelve negative coordinate directions, multiplied by eight to
make its values integral in the repository's `1 / sqrt 8` normalization.
It proves evenness, exhibits lattice vectors of both signs, and computes the
exact Gram determinant `8^24` in every integral basis. Thus this integral form
is nondegenerate but not unimodular; it is not asserted to be preserved by the
full Leech automorphism group.
-/

noncomputable section

namespace InfoGeometry.Combinatorics.LeechConstructionBSplitForm

open InfoGeometry.Combinatorics.ExtendedBinaryGolay
open InfoGeometry.Combinatorics.GolayConstructionA
open InfoGeometry.Combinatorics.LeechLattice
open InfoGeometry.Combinatorics.LeechEvenIntegral
open Module

/-- Coordinate signs defining the split form: `(12,12)` on the ambient
24-dimensional real coordinate space. -/
def splitSign (i : Fin 24) : ℤ := if i.val < 12 then 1 else -1

/-- The first twelve coordinates carry positive sign. -/
theorem splitSign_positive_iff (i : Fin 24) :
    splitSign i = 1 ↔ i.val < 12 := by
  simp [splitSign]

/-- The last twelve coordinates carry negative sign. -/
theorem splitSign_negative_iff (i : Fin 24) :
    splitSign i = -1 ↔ 12 ≤ i.val := by
  simp [splitSign]

/-- The integral numerator form associated to the ambient split diagonal. -/
def splitPairingNumerator (a b : IntegerWord24) : ℤ :=
  ∑ i, splitSign i * a i * b i

/-- The same split form on real coordinates, scaled by eight so that it takes
integer values on the repository's `1 / sqrt 8` lattice realization. -/
def splitRealPairing (x y : Fin 24 → ℝ) : ℝ :=
  8 * ∑ i, (splitSign i : ℝ) * x i * y i

/-- Matrix of the ambient signature operator with twelve positive and twelve
negative directions. -/
def splitSignMatrix : Matrix (Fin 24) (Fin 24) ℝ :=
  Matrix.diagonal fun i => (splitSign i : ℝ)

/-- The sign operator has determinant one: its twelve negative eigenvalues
contribute the even sign `(-1)^12`. -/
theorem splitSignMatrix_det : splitSignMatrix.det = 1 := by
  rw [splitSignMatrix, Matrix.det_diagonal]
  norm_num [splitSign, Fin.prod_univ_succ]

/-- Gram matrix of the integral split pairing on a chosen basis of the
Construction-B numerator, expressed in the actual scaled real realization. -/
def splitGramMatrix
    (b : Basis (Fin 24) ℤ numeratorAddSubgroup) :
    Matrix (Fin 24) (Fin 24) ℝ :=
  Matrix.of fun i j => splitRealPairing
    (scaledRealization (b i)) (scaledRealization (b j))

/-- Integer Gram matrix of the scaled ambient split form in a numerator
basis. The factor eight in `splitRealPairing` makes these entries integral. -/
def splitGramIntegerMatrix
    (b : Basis (Fin 24) ℤ numeratorAddSubgroup) :
    Matrix (Fin 24) (Fin 24) ℤ :=
  Matrix.of fun i j => splitPairingNumerator (b i) (b j)

/-- The ambient split form has exact discriminant `8^24` on the Construction-B
carrier. The Euclidean Gram determinant contributes one, the signature
operator has determinant one, and the normalization factor eight contributes
one factor per basis dimension. -/
theorem splitGramMatrix_det
    (b : Basis (Fin 24) ℤ numeratorAddSubgroup) :
    (splitGramMatrix b).det = (8 : ℝ) ^ 24 := by
  let V := InfoGeometry.Combinatorics.LeechConstructionBIndex.scaledRealBasisMatrix b
  have hsplit : splitGramMatrix b =
      (8 : ℝ) • (Matrix.transpose V * splitSignMatrix * V) := by
    ext i j
    simp [splitGramMatrix, splitRealPairing, V, splitSignMatrix,
      InfoGeometry.Combinatorics.LeechConstructionBIndex.scaledRealBasisMatrix,
      Matrix.diagonal_apply, Matrix.smul_apply, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  have heuclidean :
      (Matrix.of fun i j =>
        InfoGeometry.Combinatorics.LeechEvenIntegral.scaledInnerProduct
          (b i) (b j)) = Matrix.transpose V * V := by
    ext i j
    simp [V,
      InfoGeometry.Combinatorics.LeechConstructionBIndex.scaledRealBasisMatrix,
      InfoGeometry.Combinatorics.LeechEvenIntegral.scaledInnerProduct,
      Matrix.mul_apply]
  have hdetE : (Matrix.transpose V * V).det = 1 := by
    rw [← heuclidean]
    exact InfoGeometry.Combinatorics.LeechConstructionBIndex.det_gram_scaled_realization b
  have hdetV : V.det * V.det = 1 := by
    rw [Matrix.det_mul, Matrix.det_transpose] at hdetE
    exact hdetE
  rw [hsplit, Matrix.det_smul, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, splitSignMatrix_det, Fintype.card_fin]
  calc
    (8 : ℝ) ^ 24 * (V.det * 1 * V.det) = (8 : ℝ) ^ 24 := by
      rw [mul_one, hdetV]
      ring

/-- Positive Peirce component for the chosen twelve-versus-twelve cut. -/
def positivePart (x : Fin 24 → ℝ) : Fin 24 → ℝ :=
  fun i => if i.val < 12 then x i else 0

/-- Negative Peirce component for the chosen twelve-versus-twelve cut. -/
def negativePart (x : Fin 24 → ℝ) : Fin 24 → ℝ :=
  fun i => if i.val < 12 then 0 else x i

/-- Coordinate vector used to test nondegeneracy of the ambient form. -/
def coordinateVector (j : Fin 24) : Fin 24 → ℝ :=
  fun i => if i = j then 1 else 0

/-- Coordinate projection on the positive half, defined on integer numerators. -/
def positiveNumeratorPart (a : IntegerWord24) : IntegerWord24 :=
  fun i => if i.val < 12 then a i else 0

/-- The two coordinate Peirce components reconstruct every ambient vector. -/
theorem peirce_decomposition (x : Fin 24 → ℝ) :
    (fun i => positivePart x i + negativePart x i) = x := by
  funext i
  by_cases hi : i.val < 12 <;> simp [positivePart, negativePart, hi]

/-- The two Peirce sectors are orthogonal for the split form. -/
theorem peirce_sectors_orthogonal (x y : Fin 24 → ℝ) :
    splitRealPairing (positivePart x) (negativePart y) = 0 := by
  unfold splitRealPairing
  rw [Finset.sum_eq_zero]
  · simp
  · intro i hi
    by_cases h : i.val < 12 <;> simp [positivePart, negativePart, h]

/-- The ambient split pairing is the positive-sector contribution minus the
unsigned negative-sector contribution. -/
theorem peirce_pairing_decomposition (x y : Fin 24 → ℝ) :
    splitRealPairing x y =
      8 * (∑ i, positivePart x i * positivePart y i) -
        8 * (∑ i, negativePart x i * negativePart y i) := by
  change 8 * (∑ i, (splitSign i : ℝ) * x i * y i) =
    8 * (∑ i, positivePart x i * positivePart y i) -
      8 * (∑ i, negativePart x i * negativePart y i)
  have hsum : (∑ i, (splitSign i : ℝ) * x i * y i) =
      (∑ i, positivePart x i * positivePart y i) -
        (∑ i, negativePart x i * negativePart y i) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases h : i.val < 12
    · simp [splitSign, positivePart, negativePart, h]
    · simp [splitSign, positivePart, negativePart, h]
  rw [hsum]
  ring

/-- Pairing against a coordinate vector reads off the corresponding signed
coordinate, so the ambient split form is nondegenerate. -/
theorem splitRealPairing_coordinateVector (x : Fin 24 → ℝ) (j : Fin 24) :
    splitRealPairing x (coordinateVector j) =
      8 * (splitSign j : ℝ) * x j := by
  unfold splitRealPairing coordinateVector
  rw [Finset.sum_eq_single j]
  · simp
    ring
  · intro i hi hij
    simp [hij]
  · simp

/-- The ambient `(12,12)` split pairing has zero radical. -/
theorem splitRealPairing_nondegenerate (x : Fin 24 → ℝ)
    (hx : ∀ y, splitRealPairing x y = 0) : x = 0 := by
  funext i
  have h := hx (coordinateVector i)
  rw [splitRealPairing_coordinateVector] at h
  have hs : (splitSign i : ℝ) = 1 ∨ (splitSign i : ℝ) = -1 := by
    unfold splitSign
    split_ifs <;> norm_num
  rcases hs with hs | hs <;> simp_all

/-- Under coordinate scaling, the real split pairing is exactly the integer
numerator pairing. -/
theorem splitRealPairing_scaled (a b : IntegerWord24) :
    splitRealPairing (scaledRealization a) (scaledRealization b) =
      (splitPairingNumerator a b : ℝ) := by
  unfold splitRealPairing splitPairingNumerator scaledRealization
  have hterm (i : Fin 24) :
      (splitSign i : ℝ) * ((a i : ℝ) / Real.sqrt 8) *
          ((b i : ℝ) / Real.sqrt 8) =
        (splitSign i : ℝ) * (a i : ℝ) * (b i : ℝ) / 8 := by
    calc
      (splitSign i : ℝ) * ((a i : ℝ) / Real.sqrt 8) *
          ((b i : ℝ) / Real.sqrt 8) =
        ((splitSign i : ℝ) * (a i : ℝ) * (b i : ℝ)) /
          (Real.sqrt 8 * Real.sqrt 8) := by ring
      _ = ((splitSign i : ℝ) * (a i : ℝ) * (b i : ℝ)) / 8 := by
        rw [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 8)]
  simp_rw [hterm]
  calc
    8 * ∑ i : Fin 24,
        ((splitSign i : ℝ) * (a i : ℝ) * (b i : ℝ)) / 8 =
      ∑ i : Fin 24, (splitSign i : ℝ) * (a i : ℝ) * (b i : ℝ) := by
        rw [← Finset.sum_div]
        field_simp
    _ = (∑ i : Fin 24, splitSign i * a i * b i : ℤ) := by norm_cast

/-- Casting the integral split Gram matrix to the reals gives the actual
scaled split Gram matrix. -/
theorem splitGramIntegerMatrix_cast
    (b : Basis (Fin 24) ℤ numeratorAddSubgroup) :
    (Int.castRingHom ℝ).mapMatrix (splitGramIntegerMatrix b) =
      splitGramMatrix b := by
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.of_apply, splitGramIntegerMatrix,
    splitGramMatrix]
  exact (splitRealPairing_scaled (b i) (b j)).symm

/-- The integral split form on Construction B has exact discriminant `8^24`
in every integral basis. -/
theorem splitGramIntegerMatrix_det
    (b : Basis (Fin 24) ℤ numeratorAddSubgroup) :
    (splitGramIntegerMatrix b).det = (8 : ℤ) ^ 24 := by
  have hmap := RingHom.map_det (Int.castRingHom ℝ)
    (splitGramIntegerMatrix b)
  change ((splitGramIntegerMatrix b).det : ℝ) =
      ((Int.castRingHom ℝ).mapMatrix (splitGramIntegerMatrix b)).det at hmap
  rw [splitGramIntegerMatrix_cast, splitGramMatrix_det] at hmap
  exact_mod_cast hmap

/-- The integral ambient split form is not unimodular: its discriminant is
strictly larger than one. -/
theorem splitGramIntegerMatrix_not_unimodular
    (b : Basis (Fin 24) ℤ numeratorAddSubgroup) :
    (splitGramIntegerMatrix b).det ≠ 1 ∧
      (splitGramIntegerMatrix b).det ≠ -1 := by
  rw [splitGramIntegerMatrix_det]
  norm_num

/-- Determinant transformation law for the coordinate split form under an
integral change-of-basis matrix. -/
theorem splitGramIntegerMatrix_congruence_det
    (b : Basis (Fin 24) ℤ numeratorAddSubgroup)
    (P : Matrix (Fin 24) (Fin 24) ℤ) :
    (P.transpose * splitGramIntegerMatrix b * P).det =
      P.det ^ 2 * (8 : ℤ) ^ 24 := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    splitGramIntegerMatrix_det]
  ring

/-- No integral unimodular change of basis can turn the coordinate Peirce
form into a unimodular integral form. In particular, its split discriminant
cannot be identified with the perfect basis-transported hyperbolic pairing
merely by changing integral basis. -/
theorem split_form_not_integrally_congruent_to_unimodular
    (b : Basis (Fin 24) ℤ numeratorAddSubgroup)
    (P : Matrix (Fin 24) (Fin 24) ℤ)
    (hP : P.det = 1 ∨ P.det = -1)
    (hU : (P.transpose * splitGramIntegerMatrix b * P).det = 1 ∨
      (P.transpose * splitGramIntegerMatrix b * P).det = -1) : False := by
  rw [splitGramIntegerMatrix_congruence_det] at hU
  rcases hP with hP | hP <;> simp [hP] at hU

private theorem splitTerm_sub_normTerm_dvd_two (i : Fin 24) (a : IntegerWord24) :
    2 ∣ splitSign i * a i * a i - a i * a i := by
  by_cases hi : i.val < 12
  · simp [splitSign, hi]
  · simp [splitSign, hi]
    refine ⟨-(a i * a i), ?_⟩
    ring

/-- The split quadratic numerator has the same parity as the positive
quadratic numerator, since changing a coordinate sign changes a square by an
even integer. -/
theorem splitQuadratic_even {a : IntegerWord24} (ha : a ∈ numerator) :
    Even (splitPairingNumerator a a) := by
  have hdiff : 2 ∣ splitPairingNumerator a a - LeechLattice.normSqNumerator a := by
    simp only [splitPairingNumerator, LeechLattice.normSqNumerator]
    rw [← Finset.sum_sub_distrib]
    exact Finset.dvd_sum (fun i _ => splitTerm_sub_normTerm_dvd_two i a)
  obtain ⟨k, hk⟩ := leech_sixteen_dvd_normSq ha
  obtain ⟨m, hm⟩ := hdiff
  refine ⟨8 * k + m, ?_⟩
  have hsplit : splitPairingNumerator a a = LeechLattice.normSqNumerator a + 2 * m := by
    omega
  rw [hsplit, hk]
  ring

/-- Every split pairing of two scaled Construction-B vectors is integral. -/
theorem splitRealPairing_integer (a b : IntegerWord24) :
    ∃ n : ℤ,
      splitRealPairing (scaledRealization a) (scaledRealization b) = (n : ℝ) := by
  refine ⟨splitPairingNumerator a b, ?_⟩
  exact splitRealPairing_scaled a b

/-- The diagonal split form is even on the Construction-B lattice. -/
theorem splitRealPairing_even {a : IntegerWord24} (ha : a ∈ numerator) :
    ∃ n : ℤ,
      splitRealPairing (scaledRealization a) (scaledRealization a) = (2 * n : ℝ) := by
  obtain ⟨n, hn⟩ := splitQuadratic_even ha
  refine ⟨n, ?_⟩
  rw [splitRealPairing_scaled]
  norm_cast at hn ⊢
  omega

/-- An explicit positive vector for the split form, supported in its first
two positive coordinate directions. -/
theorem exists_positive_split_vector :
    ∃ a : IntegerWord24, a ∈ numerator ∧
      0 < splitRealPairing (scaledRealization a) (scaledRealization a) := by
  let z := twoCoordinateParameterAt 0 1 1 1
  let a := evenNumerator (0 : Word24) z
  have hmem : a ∈ numerator := by
    dsimp [a, z]
    exact (signed_two_coordinate_vector_has_scaled_norm_four 0 1 (by decide)
      1 1 (Or.inl rfl) (Or.inl rfl)).1
  refine ⟨a, hmem, ?_⟩
  rw [splitRealPairing_scaled]
  have hv : splitPairingNumerator a a = 32 := by
    norm_num [splitPairingNumerator, splitSign, a, z, evenNumerator,
      twoCoordinateParameterAt, wordLift, bitLift, Fin.sum_univ_succ]
  rw [hv]
  norm_num

/-- An explicit negative vector for the split form, supported in its two
negative coordinate directions. -/
theorem exists_negative_split_vector :
    ∃ a : IntegerWord24, a ∈ numerator ∧
      splitRealPairing (scaledRealization a) (scaledRealization a) < 0 := by
  let z := twoCoordinateParameterAt 12 13 1 1
  let a := evenNumerator (0 : Word24) z
  have hmem : a ∈ numerator := by
    dsimp [a, z]
    exact (signed_two_coordinate_vector_has_scaled_norm_four 12 13 (by decide)
      1 1 (Or.inl rfl) (Or.inl rfl)).1
  refine ⟨a, hmem, ?_⟩
  rw [splitRealPairing_scaled]
  have hv : splitPairingNumerator a a = -32 := by
    norm_num [splitPairingNumerator, splitSign, a, z, evenNumerator,
      twoCoordinateParameterAt, wordLift, bitLift, Fin.sum_univ_succ]
  rw [hv]
  norm_num

/-- The coordinate Peirce projection need not preserve the Construction-B
numerator. A mixed two-coordinate Leech vector projects to a nonzero vector of
numerator norm 16, below the carrier's minimum 32. Thus the ambient Peirce
decomposition is not a direct-sum decomposition of this lattice. -/
theorem positive_projection_not_numerator :
    let z := twoCoordinateParameterAt 0 12 1 1
    let a := evenNumerator (0 : Word24) z
    positiveNumeratorPart a ∉ numerator := by
  dsimp
  let z := twoCoordinateParameterAt 0 12 1 1
  let a := evenNumerator (0 : Word24) z
  let p := positiveNumeratorPart a
  intro hp
  have hp0 : p ≠ 0 := by
    intro hzero
    have hcoord := congrFun hzero 0
    norm_num [p, positiveNumeratorPart, a, z, evenNumerator,
      twoCoordinateParameterAt, wordLift, bitLift] at hcoord
  have hbound := numerator_normSq_ge_32_of_ne_zero hp hp0
  have hnorm : LeechLattice.normSqNumerator p = 16 := by
    norm_num [p, positiveNumeratorPart, a, z, evenNumerator,
      twoCoordinateParameterAt, wordLift, bitLift, LeechLattice.normSqNumerator,
      Fin.sum_univ_succ]
  rw [hnorm] at hbound
  omega

end InfoGeometry.Combinatorics.LeechConstructionBSplitForm
