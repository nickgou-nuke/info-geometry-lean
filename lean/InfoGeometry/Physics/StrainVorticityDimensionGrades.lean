/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Data.ZMod.Basic
import InfoGeometry.Analysis.PlanarStrainVorticity

/-!
# Dimension-specific grades for symmetric/skew matrix interactions

The transpose-parity owner establishes dimension-independent parity of mixed
commutators and anticommutators.  This file records the first dimension-specific
refinements: the exact trace factor in dimension two, a counterexample when the
trace-free hypothesis is omitted, and a three-dimensional nonzero model.

These are finite matrix statements.  They do not assert Euler regularity,
vortex stretching along a solution, or finite-time singularity formation.
-/

namespace InfoGeometry.Physics.StrainVorticityDimensionGrades

open Matrix

/-- The simultaneous commutator weight of the matrix unit `Eᵢⱼ` for a family
of diagonal operators indexed by `κ`.  Its `q`th coordinate is the difference
of the `q`th diagonal entries at `i` and `j`. -/
def diagonalFamilyRootWeight {R : Type*} [CommRing R]
    {κ ι : Type*} (d : κ → ι → R) (i j : ι) : κ → R :=
  fun q => d q i - d q j

/-- The noncommutative root action on a coefficient between diagonal weights
`di` and `dj`. This is a left-right action, not scalar multiplication. -/
def leftRightRootAction {R : Type*} [Ring R] (di dj r : R) : R :=
  di * r - r * dj

/-- Left-right root actions compose along an intermediate diagonal weight.
The two occurrences of that intermediate weight cancel without commuting any
coefficients. -/
theorem leftRightRootAction_comp {R : Type*} [Ring R]
    (di dj dk r s : R) :
    leftRightRootAction di dj r * s + r * leftRightRootAction dj dk s =
      leftRightRootAction di dk (r * s) := by
  unfold leftRightRootAction
  noncomm_ring

/-- For a diagonal operator, the anticommutator with an arbitrary matrix has
the coordinate weight `d i + d j`. This works in every finite dimension and
over any commutative ring. -/
theorem diagonal_anticommutator_apply {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → R) (W : Matrix ι ι R) (i j : ι) :
    (Matrix.diagonal d * W + W * Matrix.diagonal d) i j =
      (d i + d j) * W i j := by
  simp only [Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  ring

/-- For a diagonal operator, the commutator with an arbitrary matrix has the
coordinate weight `d i - d j`. -/
theorem diagonal_commutator_apply {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → R) (W : Matrix ι ι R) (i j : ι) :
    (Matrix.diagonal d * W - W * Matrix.diagonal d) i j =
      (d i - d j) * W i j := by
  simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  ring

/-- Matrix units are homogeneous for the diagonal Jordan action: the unit in
position `(i,j)` has grade `d i + d j`. -/
theorem diagonal_anticommutator_matrixUnit {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → R) (i j : ι) (r : R) :
    Matrix.diagonal d * Matrix.single i j r +
        Matrix.single i j r * Matrix.diagonal d =
      Matrix.single i j ((d i + d j) * r) := by
  ext k l
  rw [diagonal_anticommutator_apply]
  by_cases hik : k = i
  · subst k
    by_cases hjl : l = j
    · subst l
      simp
    · have hlj : j ≠ l := fun h => hjl h.symm
      simp [hlj]
  · by_cases hjl : l = j
    · subst l
      have hki : i ≠ k := Ne.symm hik
      simp [hki]
    · have hki : i ≠ k := Ne.symm hik
      have hlj : j ≠ l := fun h => hjl h.symm
      simp [hki, hlj]

/-- Matrix units are homogeneous for the diagonal commutator action: the unit
in position `(i,j)` has grade `d i - d j`. -/
theorem diagonal_commutator_matrixUnit {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → R) (i j : ι) (r : R) :
    Matrix.diagonal d * Matrix.single i j r -
        Matrix.single i j r * Matrix.diagonal d =
      Matrix.single i j ((d i - d j) * r) := by
  ext k l
  rw [diagonal_commutator_apply]
  by_cases hik : k = i
  · subst k
    by_cases hjl : l = j
    · subst l
      simp
    · have hlj : j ≠ l := fun h => hjl h.symm
      simp [hlj]
  · by_cases hjl : l = j
    · subst l
      have hki : i ≠ k := Ne.symm hik
      simp [hki]
    · have hki : i ≠ k := Ne.symm hik
      have hlj : j ≠ l := fun h => hjl h.symm
      simp [hki, hlj]

/-- Over a possibly noncommutative coefficient ring, the diagonal commutator
acts on a matrix-unit coefficient by the left-right difference
`d i * r - r * d j`. It need not be multiplication by a scalar root weight. -/
theorem diagonal_commutator_matrixUnit_noncomm {R : Type*} [Ring R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → R) (i j : ι) (r : R) :
    Matrix.diagonal d * Matrix.single i j r -
        Matrix.single i j r * Matrix.diagonal d =
      Matrix.single i j (leftRightRootAction (d i) (d j) r) := by
  ext k l
  simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.single_apply]
  by_cases hik : k = i
  · subst k
    by_cases hjl : l = j
    · subst l
      simp [leftRightRootAction]
    · have hlj : j ≠ l := fun h => hjl h.symm
      simp [hlj]
  · have hki : i ≠ k := fun h => hik h.symm
    simp [hki]

/-- The familiar scalar root-weight formula for the left-right coefficient
action is valid exactly when the right diagonal coefficient commutes with the
matrix-unit coefficient. This isolates the obstruction in a noncommutative
base ring. -/
theorem leftRightRootAction_eq_scalarWeight_iff_commute {R : Type*} [Ring R]
    (di dj r : R) :
    leftRightRootAction di dj r = (di - dj) * r ↔ dj * r = r * dj := by
  change di * r - r * dj = (di - dj) * r ↔ dj * r = r * dj
  constructor
  · intro h
    have h' : di * r + -(r * dj) = di * r + -(dj * r) := by
      calc
        di * r + -(r * dj) = di * r - r * dj := (sub_eq_add_neg _ _).symm
        _ = (di - dj) * r := h
        _ = di * r - dj * r := by rw [sub_mul]
        _ = di * r + -(dj * r) := sub_eq_add_neg _ _
    exact (neg_injective (add_left_cancel h')).symm
  · intro h
    calc
      di * r - r * dj = di * r - dj * r := by rw [h]
      _ = (di - dj) * r := by rw [sub_mul]

/-- The first diagonal matrix unit used as a coefficient in the obstruction
example. -/
def matrixCoefficientD1 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.single 0 0 1

/-- The off-diagonal matrix-unit coefficient in the obstruction example. -/
def matrixCoefficientR : Matrix (Fin 3) (Fin 3) ℝ := Matrix.single 0 1 1

/-- These concrete operator coefficients fail to commute, so the scalar
root-weight reduction genuinely needs its commutation hypothesis. -/
theorem matrixCoefficient_noncommute :
    matrixCoefficientD1 * matrixCoefficientR ≠
      matrixCoefficientR * matrixCoefficientD1 := by
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 1) h
  norm_num [matrixCoefficientD1, matrixCoefficientR, Matrix.mul_apply,
    Fin.sum_univ_three] at h01

/-- A concrete `M₃(ℝ)` coefficient shows that the commutation condition cannot
be dropped: the left-right root action need not equal the scalar-weight
expression in a noncommutative coefficient algebra. -/
theorem matrixCoefficient_scalarRootWeight_counterexample :
    leftRightRootAction 0 matrixCoefficientD1 matrixCoefficientR ≠
      (0 - matrixCoefficientD1) * matrixCoefficientR := by
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 1) h
  norm_num [leftRightRootAction, matrixCoefficientD1,
    matrixCoefficientR, Matrix.mul_apply, Fin.sum_univ_three] at h01

/-- A matrix unit is a simultaneous eigenvector for any family of diagonal
commutator actions, with weight given by `diagonalFamilyRootWeight`. -/
theorem diagonalFamily_commutator_matrixUnit {R : Type*} [CommRing R]
    {κ ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : κ → ι → R) (i j : ι) (r : R) :
    ∀ q, Matrix.diagonal (d q) * Matrix.single i j r -
        Matrix.single i j r * Matrix.diagonal (d q) =
      Matrix.single i j (diagonalFamilyRootWeight d i j q * r) := by
  intro q
  simpa only [diagonalFamilyRootWeight] using
    (diagonal_commutator_matrixUnit (d q) i j r)

/-- Simultaneous matrix-unit root weights add along composable indices. -/
theorem diagonalFamily_rootWeight_add {R : Type*} [CommRing R]
    {κ ι : Type*} (d : κ → ι → R) (i j k : ι) :
    diagonalFamilyRootWeight d i j + diagonalFamilyRootWeight d j k =
      diagonalFamilyRootWeight d i k := by
  funext q
  change (d q i - d q j) + (d q j - d q k) = d q i - d q k
  ring

/-- Support in a common simultaneous root weight implies the corresponding
family of diagonal commutator eigen-equations. This formulation requires no
domain hypothesis: it records the exact coefficientwise support condition. -/
theorem diagonalFamily_commutator_eigen_of_support {R : Type*} [CommRing R]
    {κ ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : κ → ι → R) (W : Matrix ι ι R) (grade : κ → R)
    (hsupport : ∀ q i j, W i j ≠ 0 → d q i - d q j = grade q) :
    ∀ q, Matrix.diagonal (d q) * W - W * Matrix.diagonal (d q) =
      grade q • W := by
  intro q
  ext i j
  rw [diagonal_commutator_apply, Matrix.smul_apply]
  by_cases hW : W i j = 0
  · simp [hW]
  · rw [hsupport q i j hW]
    simp only [smul_eq_mul]

/-- Matrix-unit multiplication composes matching middle indices and vanishes
when those indices do not match. -/
theorem matrixUnit_mul {R : Type*} [Ring R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i j k l : ι) (r s : R) :
    Matrix.single i j r * Matrix.single k l s =
      if j = k then Matrix.single i l (r * s) else 0 := by
  by_cases hjk : j = k
  · subst k
    simp
  · simp [Matrix.single_mul_single_of_ne, hjk]

/-- The Lie commutator of two matrix units has the two index-composition
channels. This is the finite-matrix root-grade interaction law. -/
theorem matrixUnit_commutator {R : Type*} [Ring R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i j k l : ι) (r s : R) :
    Matrix.single i j r * Matrix.single k l s -
        Matrix.single k l s * Matrix.single i j r =
      (if j = k then Matrix.single i l (r * s) else 0) -
        (if l = i then Matrix.single k j (s * r) else 0) := by
  rw [matrixUnit_mul, matrixUnit_mul]

/-- When the reverse composition channel is absent (`k ≠ i`), the commutator of
composable off-diagonal matrix units produces the composite matrix unit. -/
theorem matrixUnit_root_bracket {R : Type*} [Ring R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i j k : ι) (hki : k ≠ i) :
    Matrix.single i j (1 : R) * Matrix.single j k 1 -
        Matrix.single j k 1 * Matrix.single i j 1 =
      Matrix.single i k 1 := by
  rw [matrixUnit_commutator]
  simp [hki]

/-- Composable matrix-unit roots add their index grades with arbitrary
noncommutative coefficients: the resulting coefficient is the ordered product
`r * s`. The condition `k ≠ i` removes the reverse-composition channel. -/
theorem matrixUnit_root_bracket_coeff {R : Type*} [Ring R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i j k : ι) (r s : R) (hki : k ≠ i) :
    Matrix.single i j r * Matrix.single j k s -
        Matrix.single j k s * Matrix.single i j r =
      Matrix.single i k (r * s) := by
  rw [matrixUnit_commutator]
  simp [hki]

/-- Opposite matrix-unit grades bracket to a diagonal grade-zero generator.
This is the Cartan channel complementary to `matrixUnit_root_bracket`: the
noncommuting pair `Eᵢⱼ, Eⱼᵢ` does not vanish, even though its two diagonal
commutator weights sum to zero. -/
theorem matrixUnit_opposite_root_bracket {R : Type*} [Ring R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i j : ι) :
    Matrix.single i j (1 : R) * Matrix.single j i 1 -
        Matrix.single j i 1 * Matrix.single i j 1 =
      Matrix.single i i 1 - Matrix.single j j 1 := by
  rw [matrixUnit_commutator]
  simp

/-- Opposite root units with arbitrary coefficients produce the exact
grade-zero diagonal bracket. The two diagonal coefficients retain opposite
orders, `r * s` and `s * r`; identifying them requires a commutativity
hypothesis on those coefficients. -/
theorem matrixUnit_opposite_root_bracket_coeff {R : Type*} [Ring R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i j : ι) (r s : R) :
    Matrix.single i j r * Matrix.single j i s -
        Matrix.single j i s * Matrix.single i j r =
      Matrix.single i i (r * s) - Matrix.single j j (s * r) := by
  rw [matrixUnit_commutator]
  simp

/-- The diagonal generator produced by opposite roots has grade zero for every
diagonal grading operator. -/
theorem matrixUnit_opposite_root_bracket_grade_zero {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → R) (i j : ι) :
    Matrix.diagonal d * (Matrix.single i i (1 : R) - Matrix.single j j 1) -
        (Matrix.single i i 1 - Matrix.single j j 1) * Matrix.diagonal d = 0 := by
  ext k l
  rw [diagonal_commutator_apply]
  by_cases hkl : k = l
  · subst l
    simp
  · have hi : ¬(i = k ∧ i = l) := by
      rintro ⟨hik, hil⟩
      exact hkl (hik.symm.trans hil)
    have hj : ¬(j = k ∧ j = l) := by
      rintro ⟨hjk, hjl⟩
      exact hkl (hjk.symm.trans hjl)
    simp [hi, hj]

/-- The commutator weights add along a composable pair of matrix units. -/
theorem diagonal_commutator_grade_add {R : Type*} [CommRing R]
    {ι : Type*}
    (d : ι → R) (i j k : ι) :
    (d i - d j) + (d j - d k) = d i - d k := by
  ring

/-- Over any commutative ring, vanishing of the diagonal anticommutator is
equivalent to each entry being annihilated by its sum of diagonal weights. -/
theorem diagonal_anticommutator_eq_zero_iff_weight_annihilation
    {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → R) (W : Matrix ι ι R) :
    Matrix.diagonal d * W + W * Matrix.diagonal d = 0 ↔
      ∀ i j, (d i + d j) * W i j = 0 := by
  constructor
  · intro h i j
    have hentry := congrArg (fun M : Matrix ι ι R => M i j) h
    rw [diagonal_anticommutator_apply] at hentry
    simpa using hentry
  · intro h
    ext i j
    rw [diagonal_anticommutator_apply]
    exact h i j

/-- Over a commutative ring without zero divisors, the diagonal commutator
vanishes exactly when the matrix has no entries connecting distinct diagonal
weight spaces. -/
theorem diagonal_commutator_eq_zero_iff_weight_annihilation
    {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → R) (W : Matrix ι ι R) :
    Matrix.diagonal d * W - W * Matrix.diagonal d = 0 ↔
      ∀ i j, (d i - d j) * W i j = 0 := by
  constructor
  · intro h i j
    have hentry := congrArg (fun M : Matrix ι ι R => M i j) h
    rw [diagonal_commutator_apply] at hentry
    simpa using hentry
  · intro h
    ext i j
    rw [diagonal_commutator_apply]
    exact h i j

/-- Every commutator grade is described entrywise: a matrix is a `grade`-eigenvector
for commutation by a diagonal matrix exactly when each coefficient is
annihilated by its weight difference minus the specified grade. -/
theorem diagonal_commutator_eigenvalue_iff_weight_annihilation
    {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → R) (W : Matrix ι ι R) (grade : R) :
    Matrix.diagonal d * W - W * Matrix.diagonal d = grade • W ↔
      ∀ i j, ((d i - d j) - grade) * W i j = 0 := by
  constructor
  · intro h i j
    have hentry := congrArg (fun M : Matrix ι ι R => M i j) h
    rw [diagonal_commutator_apply, Matrix.smul_apply] at hentry
    have hentry' : (d i - d j) * W i j = grade * W i j := by
      simpa [smul_eq_mul] using hentry
    calc
      ((d i - d j) - grade) * W i j =
          (d i - d j) * W i j - grade * W i j := by ring
      _ = 0 := by rw [← hentry']; ring
  · intro h
    ext i j
    rw [diagonal_commutator_apply, Matrix.smul_apply]
    calc
      (d i - d j) * W i j =
          grade * W i j + ((d i - d j) - grade) * W i j := by ring
      _ = grade * W i j := by rw [h i j]; ring

/-- Every Jordan grade is described entrywise: a matrix is a `grade`-eigenvector
for the anticommutator with a diagonal matrix exactly when each coefficient is
annihilated by its weight sum minus the specified grade. -/
theorem diagonal_anticommutator_eigenvalue_iff_weight_annihilation
    {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → R) (W : Matrix ι ι R) (grade : R) :
    Matrix.diagonal d * W + W * Matrix.diagonal d = grade • W ↔
      ∀ i j, ((d i + d j) - grade) * W i j = 0 := by
  constructor
  · intro h i j
    have hentry := congrArg (fun M : Matrix ι ι R => M i j) h
    rw [diagonal_anticommutator_apply, Matrix.smul_apply] at hentry
    have hentry' : (d i + d j) * W i j = grade * W i j := by
      simpa [smul_eq_mul] using hentry
    calc
      ((d i + d j) - grade) * W i j =
          (d i + d j) * W i j - grade * W i j := by ring
      _ = 0 := by rw [← hentry']; ring
  · intro h
    ext i j
    rw [diagonal_anticommutator_apply, Matrix.smul_apply]
    calc
      (d i + d j) * W i j =
          grade * W i j + ((d i + d j) - grade) * W i j := by ring
      _ = grade * W i j := by rw [h i j]; ring

/-- Over a domain, the commutator eigenspace of grade `grade` is exactly the
matrices supported on pairs whose diagonal-weight difference equals `grade`.
-/
theorem diagonal_commutator_eigenvalue_iff_weight_support
    {R : Type*} [CommRing R] [NoZeroDivisors R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → R) (W : Matrix ι ι R) (grade : R) :
    Matrix.diagonal d * W - W * Matrix.diagonal d = grade • W ↔
      ∀ i j, d i - d j ≠ grade → W i j = 0 := by
  rw [diagonal_commutator_eigenvalue_iff_weight_annihilation]
  constructor
  · intro h i j hweight
    rcases mul_eq_zero.mp (h i j) with hzero | hentry
    · exact (hweight (sub_eq_zero.mp hzero)).elim
    · exact hentry
  · intro h i j
    by_cases hweight : d i - d j = grade
    · simp [hweight]
    · simp [h i j hweight]

/-- Over a domain, the Jordan eigenspace of grade `grade` is exactly the
matrices supported on pairs whose diagonal-weight sum equals `grade`. -/
theorem diagonal_anticommutator_eigenvalue_iff_weight_support
    {R : Type*} [CommRing R] [NoZeroDivisors R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → R) (W : Matrix ι ι R) (grade : R) :
    Matrix.diagonal d * W + W * Matrix.diagonal d = grade • W ↔
      ∀ i j, d i + d j ≠ grade → W i j = 0 := by
  rw [diagonal_anticommutator_eigenvalue_iff_weight_annihilation]
  constructor
  · intro h i j hweight
    rcases mul_eq_zero.mp (h i j) with hzero | hentry
    · exact (hweight (sub_eq_zero.mp hzero)).elim
    · exact hentry
  · intro h i j
    by_cases hweight : d i + d j = grade
    · simp [hweight]
    · simp [h i j hweight]

/-- Over a commutative ring without zero divisors, the diagonal
anticommutator vanishes exactly when the matrix is supported on pairs of
opposite diagonal weights. -/
theorem diagonal_anticommutator_eq_zero_iff_opposite_weight_support
    {R : Type*} [CommRing R] [NoZeroDivisors R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → R) (W : Matrix ι ι R) :
    Matrix.diagonal d * W + W * Matrix.diagonal d = 0 ↔
      ∀ i j, d i + d j ≠ 0 → W i j = 0 := by
  constructor
  · intro h i j hweight
    have hentry := Matrix.ext_iff.mpr h i j
    rw [diagonal_anticommutator_apply] at hentry
    have hprod : (d i + d j) * W i j = 0 := hentry
    rcases mul_eq_zero.mp hprod with hzero | hzero
    · exact (hweight hzero).elim
    · exact hzero
  · intro h
    ext i j
    rw [diagonal_anticommutator_apply]
    by_cases hweight : d i + d j = 0
    · simp [hweight]
    · simp [h i j hweight]

/-- Over a commutative ring without zero divisors, the diagonal commutator
vanishes exactly when the matrix has no entries connecting distinct
diagonal weight spaces. -/
theorem diagonal_commutator_eq_zero_iff_equal_weight_support
    {R : Type*} [CommRing R] [NoZeroDivisors R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → R) (W : Matrix ι ι R) :
    Matrix.diagonal d * W - W * Matrix.diagonal d = 0 ↔
      ∀ i j, d i ≠ d j → W i j = 0 := by
  constructor
  · intro h i j hweight
    have hentry := Matrix.ext_iff.mpr h i j
    rw [diagonal_commutator_apply] at hentry
    have hprod : (d i - d j) * W i j = 0 := hentry
    rcases mul_eq_zero.mp hprod with hzero | hzero
    · exact (hweight (sub_eq_zero.mp hzero)).elim
    · exact hzero
  · intro h
    ext i j
    rw [diagonal_commutator_apply]
    by_cases hweight : d i = d j
    · simp [hweight]
    · simp [h i j hweight]

/-- A skew matrix with a nonzero off-diagonal entry over `ZMod 6`. -/
def zeroDivisorSkew2 : Matrix (Fin 2) (Fin 2) (ZMod 6) :=
  !![0, 3; 3, 0]

/-- Equal weights whose sum is a nonzero zero divisor in `ZMod 6`. -/
def zeroDivisorJordanWeights2 : Fin 2 → ZMod 6 := fun _ => 1

/-- Distinct weights whose difference is a nonzero zero divisor in `ZMod 6`. -/
def zeroDivisorCommutatorWeights2 : Fin 2 → ZMod 6 :=
  fun i => if i = 0 then 0 else 2

/-- The two off-diagonal root generators in the `2 × 2` matrix algebra over
`ZMod 6`. -/
def zmod6Root01 : Matrix (Fin 2) (Fin 2) (ZMod 6) := Matrix.single 0 1 1

/-- The root generator opposite to `zmod6Root01`. -/
def zmod6Root10 : Matrix (Fin 2) (Fin 2) (ZMod 6) := Matrix.single 1 0 1

/-- The diagonal grade-zero element generated by the two opposite roots. -/
def zmod6Cartan : Matrix (Fin 2) (Fin 2) (ZMod 6) :=
  Matrix.single 0 0 1 - Matrix.single 1 1 1

/-- Opposite roots in `M₂(ZMod 6)` generate a nonzero diagonal bracket. -/
theorem zmod6_opposite_root_generates_nonzero_cartan :
    zmod6Root01 * zmod6Root10 ≠ zmod6Root10 * zmod6Root01 ∧
    zmod6Root01 * zmod6Root10 - zmod6Root10 * zmod6Root01 = zmod6Cartan := by
  constructor
  · intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 6) => M 0 0) h
    norm_num [zmod6Root01, zmod6Root10, Matrix.mul_apply, Fin.sum_univ_two] at h00
    exact (by decide : (1 : ZMod 6) ≠ 0) h00
  · exact matrixUnit_opposite_root_bracket (R := ZMod 6) 0 1

/-- In `ZMod 6`, nonzero grade coefficients can annihilate nonzero skew
entries, making both the anticommutator and commutator vanish despite a
forbidden support entry. -/
theorem zero_divisors_break_weight_support_criteria :
    (Matrix.diagonal zeroDivisorJordanWeights2 * zeroDivisorSkew2 +
        zeroDivisorSkew2 * Matrix.diagonal zeroDivisorJordanWeights2 = 0 ∧
      zeroDivisorJordanWeights2 0 + zeroDivisorJordanWeights2 1 ≠ 0 ∧
      zeroDivisorSkew2 0 1 ≠ 0 ∧
      zeroDivisorSkew2.transpose = -zeroDivisorSkew2) ∧
    (Matrix.diagonal zeroDivisorCommutatorWeights2 * zeroDivisorSkew2 -
        zeroDivisorSkew2 * Matrix.diagonal zeroDivisorCommutatorWeights2 = 0 ∧
      zeroDivisorCommutatorWeights2 0 ≠ zeroDivisorCommutatorWeights2 1 ∧
      zeroDivisorSkew2 0 1 ≠ 0 ∧
      zeroDivisorSkew2.transpose = -zeroDivisorSkew2) := by
  decide

/-- A concrete counterexample shows that symmetry/skew-symmetry alone do not
force the two-dimensional mixed Jordan product to vanish. -/
theorem two_dim_mixed_product_counterexample_without_tracefree :
    let S : Matrix (Fin 2) (Fin 2) ℝ := 1
    let W : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]
    S.transpose = S ∧ W.transpose = -W ∧
      Matrix.trace S ≠ 0 ∧ S * W + W * S ≠ 0 := by
  dsimp
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num
  · norm_num
  · intro h
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) h
    norm_num at h01

/-- A diagonal trace-free strain model in three dimensions. -/
def diagonalStrain3 (lam : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![lam, 0, 0; 0, 0, 0; 0, 0, -lam]

/-- A skew rotation in the first coordinate plane in three dimensions. -/
def planarSpin3 (ω : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, -ω, 0; ω, 0, 0; 0, 0, 0]

/-- A three-dimensional diagonal strain and planar skew matrix produce the
displayed mixed Jordan term.  The statement is an explicit finite matrix
calculation, not a claim about the evolution of a fluid. -/
theorem three_dim_strain_skew_anticommutator (lam ω : ℝ) :
    diagonalStrain3 lam * planarSpin3 ω + planarSpin3 ω * diagonalStrain3 lam =
      !![0, -lam * ω, 0; lam * ω, 0, 0; 0, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j
  all_goals
    simp [diagonalStrain3, planarSpin3]
  all_goals ring

/-- The three-dimensional mixed Jordan term is nonzero whenever both
parameters are nonzero. -/
theorem three_dim_strain_skew_anticommutator_ne_zero
    (lam ω : ℝ) (hlamω : lam * ω ≠ 0) :
    diagonalStrain3 lam * planarSpin3 ω + planarSpin3 ω * diagonalStrain3 lam ≠ 0 := by
  rw [three_dim_strain_skew_anticommutator]
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 1) h
  simp at h01
  rcases h01 with hzero | hzero
  · exact hlamω (by simp [hzero])
  · exact hlamω (by simp [hzero])

/-- The same concrete strain and rotation do not commute. -/
theorem three_dim_strain_spin_noncommute
    (lam ω : ℝ) (hlamω : lam * ω ≠ 0) :
    diagonalStrain3 lam * planarSpin3 ω ≠
      planarSpin3 ω * diagonalStrain3 lam := by
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 1) h
  simp [diagonalStrain3, planarSpin3] at h01
  rcases h01 with hzero | hzero
  · exact hlamω (by simp [hzero])
  · exact hlamω (by simp [hzero])

/-- The upper off-diagonal root generator in the real three-dimensional
matrix algebra. -/
def real3Root01 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.single 0 1 1

/-- The root generator opposite to `real3Root01`. -/
def real3Root10 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.single 1 0 1

/-- The grade-zero diagonal element generated by the two real three-dimensional
opposite roots. -/
def real3Cartan : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.single 0 0 1 - Matrix.single 1 1 1

/-- The concrete real three-dimensional root bracket, with its exact diagonal
value and noncommutativity. -/
theorem real3_opposite_root_generates_nonzero_cartan :
    real3Root01 * real3Root10 ≠ real3Root10 * real3Root01 ∧
    real3Root01 * real3Root10 - real3Root10 * real3Root01 = real3Cartan := by
  constructor
  · intro h
    have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 0) h
    norm_num [real3Root01, real3Root10, Matrix.mul_apply, Fin.sum_univ_three] at h00
  · exact matrixUnit_opposite_root_bracket (R := ℝ) 0 1

/-! ## Scalar Riccati core (finite algebraic/analytic model)

The rational solution of `ȧ + a² = 0` and its singularity locus.  This is a
one-dimensional ODE calculation; it is not a construction of an Euler or
Navier--Stokes singularity and makes no claim about any external proof.
-/

/-- The scalar Riccati solution `a(s) = a₀ / (1 + a₀ s)` satisfies `ȧ = -a²`
wherever its denominator is nonzero. -/
theorem hasDerivAt_riccatiSol (a₀ t : ℝ) (hden : 1 + a₀ * t ≠ 0) :
    HasDerivAt (fun s : ℝ => a₀ / (1 + a₀ * s))
      (-(a₀ / (1 + a₀ * t)) ^ 2) t := by
  have hlin : HasDerivAt (fun s : ℝ => 1 + a₀ * s) a₀ t := by
    have hmul : HasDerivAt (fun s : ℝ => a₀ * s) a₀ t := by
      simpa using (HasDerivAt.const_mul a₀ (hasDerivAt_id t))
    convert (hasDerivAt_const t (1 : ℝ)).add hmul using 1
    ring
  have hdiv : HasDerivAt (fun s : ℝ => a₀ / (1 + a₀ * s))
      ((0 * (1 + a₀ * t) - a₀ * a₀) / (1 + a₀ * t) ^ 2) t := by
    exact (hasDerivAt_const t a₀).div hlin hden
  convert hdiv using 1
  field_simp [hden]
  ring

/-- The derivative readout of the scalar Riccati solution. -/
theorem deriv_riccatiSol (a₀ t : ℝ) (hden : 1 + a₀ * t ≠ 0) :
    deriv (fun s : ℝ => a₀ / (1 + a₀ * s)) t =
      -(a₀ / (1 + a₀ * t)) ^ 2 :=
  (hasDerivAt_riccatiSol a₀ t hden).deriv

/-- The finite-time singularity locus of the scalar model: the denominator
vanishes exactly at `t = -1/a₀` for nonzero initial data. -/
theorem riccatiSol_denominator_zero_iff (a₀ t : ℝ) (ha₀ : a₀ ≠ 0) :
    1 + a₀ * t = 0 ↔ t = -1 / a₀ := by
  constructor
  · intro h
    field_simp [ha₀] at h ⊢
    linarith
  · intro h
    rw [h]
    field_simp [ha₀]
    norm_num

/-! ## Matrix-valued idempotent Riccati pole

The scalar Riccati solution above has a finite-matrix extension along any
idempotent direction.  The derivative below is a genuine `HasDerivAt`
statement; it does not identify this finite-dimensional ODE solution with an
Euler or Navier--Stokes flow.
-/

open scoped Matrix.Norms.Elementwise in
/-- A scalar pole multiplying an idempotent matrix solves the unforced
matrix Riccati equation away from its pole.  Matrix multiplication need not
commute: the only algebraic input is the idempotence of `P`. -/
theorem hasDerivAt_matrixIdempotentRiccatiPole
    {n : Type*} [Fintype n] [DecidableEq n]
    (P : Matrix n n ℝ) (hP : P * P = P) (tStar t : ℝ) (ht : t ≠ tStar) :
    HasDerivAt (fun s : ℝ => (s - tStar)⁻¹ • P)
      ( -((t - tStar) ^ 2)⁻¹ • P) t ∧
    ( -((t - tStar) ^ 2)⁻¹ • P) +
        ((t - tStar)⁻¹ • P) * ((t - tStar)⁻¹ • P) = 0 := by
  have hden : t - tStar ≠ 0 := sub_ne_zero.mpr ht
  have hlinear : HasDerivAt (fun s : ℝ => s - tStar) 1 t := by
    simpa using (hasDerivAt_id t).sub_const tStar
  have hinv : HasDerivAt (fun s : ℝ => (s - tStar)⁻¹)
      (-((t - tStar) ^ 2)⁻¹) t := by
    simpa [div_eq_mul_inv] using hlinear.fun_inv hden
  refine ⟨hinv.smul_const P, ?_⟩
  have hmul : ((t - tStar)⁻¹ • P) * ((t - tStar)⁻¹ • P) =
      ((t - tStar)⁻¹) ^ 2 • (P * P) := by
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_two]
  rw [hmul, hP, inv_pow, ← add_smul, neg_add_cancel, zero_smul]

end InfoGeometry.Physics.StrainVorticityDimensionGrades
