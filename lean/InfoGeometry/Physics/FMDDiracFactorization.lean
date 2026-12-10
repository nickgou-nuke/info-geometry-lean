/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Clifford.DaviauRealDirac8x8
import InfoGeometry.OperatorAlgebra.FreedGradedCalculus
import InfoGeometry.OperatorAlgebra.FiniteMatrixNoncommutativeWitness
set_option autoImplicit false

/-!
# Ordered Dirac and Lévy–Leblond factorization identities

The momentum operator uses the existing real `8 × 8` Daviau gamma matrices
and their proved full Clifford anticommutator with signature `(+---)`.
Their four-component linear combination gives the massive opposite-sign
factorization and the residual of replacing that product by a same-sign
square. The real parameter `μ` denotes the entire scalar mass coefficient.

This is the Daviau representation. The repository also proves a Weyl-basis
factorization in `PolarizedWeylDiracLorentzColorBridge`; this module does not
identify the two representations or assert an intertwiner between them.

The Lévy–Leblond block is a matrix over an arbitrary associative ring. Its
square retains the ordered products and all commutator residuals. The real
endomorphism specialization takes the mass block to be `(2 * m) • 1`.
No commutation law between the temporal and spatial operators is implicit.

These are algebraic statements. They do not construct unbounded differential
operators, an interacting FMD Hamiltonian, a no-pair spectral bound, or a
variational stability theorem.
-/

noncomputable section

namespace InfoGeometry.Physics.FMDDiracFactorization

open InfoGeometry.Algebra.SupermatrixKoszul
open InfoGeometry.OperatorAlgebra.FreedGradedCalculus
open InfoGeometry.OperatorAlgebra.FiniteMatrixNoncommutativeWitness
open InfoGeometry.Algebra.FiniteSpin
open InfoGeometry.Clifford.DaviauRealDirac8x8

/-- Four real momentum coefficients in the existing Daviau gamma basis.
All products below remain products of real `8 × 8` matrices. -/
def momentumDirac8 (p₀ p₁ p₂ p₃ : ℝ) : Mat8R :=
  p₀ • gammaR 0 + p₁ • gammaR 1 + p₂ • gammaR 2 + p₃ • gammaR 3

/-- The full momentum square follows from the existing Clifford
anticommutators. No matrix products are replaced by scalar multiplication. -/
theorem momentumDirac8_sq (p₀ p₁ p₂ p₃ : ℝ) :
    momentumDirac8 p₀ p₁ p₂ p₃ * momentumDirac8 p₀ p₁ p₂ p₃ =
      (p₀ ^ 2 - p₁ ^ 2 - p₂ ^ 2 - p₃ ^ 2) • (1 : Mat8R) := by
  let D := momentumDirac8 p₀ p₁ p₂ p₃
  have hDouble : D * D + D * D =
      (2 * (p₀ ^ 2 - p₁ ^ 2 - p₂ ^ 2 - p₃ ^ 2)) • (1 : Mat8R) := by
    calc
      _ = p₀ ^ 2 • (gammaR 0 * gammaR 0 + gammaR 0 * gammaR 0) +
          p₁ ^ 2 • (gammaR 1 * gammaR 1 + gammaR 1 * gammaR 1) +
          p₂ ^ 2 • (gammaR 2 * gammaR 2 + gammaR 2 * gammaR 2) +
          p₃ ^ 2 • (gammaR 3 * gammaR 3 + gammaR 3 * gammaR 3) +
          (2 * p₀ * p₁) • (gammaR 0 * gammaR 1 + gammaR 1 * gammaR 0) +
          (2 * p₀ * p₂) • (gammaR 0 * gammaR 2 + gammaR 2 * gammaR 0) +
          (2 * p₀ * p₃) • (gammaR 0 * gammaR 3 + gammaR 3 * gammaR 0) +
          (2 * p₁ * p₂) • (gammaR 1 * gammaR 2 + gammaR 2 * gammaR 1) +
          (2 * p₁ * p₃) • (gammaR 1 * gammaR 3 + gammaR 3 * gammaR 1) +
          (2 * p₂ * p₃) • (gammaR 2 * gammaR 3 + gammaR 3 * gammaR 2) := by
        dsimp only [D, momentumDirac8]
        simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
          smul_add, smul_smul]
        module
      _ = _ := by
        simp only [gammaR_anticomm]
        norm_num [minkowskiMetricR, minkowskiMetricZ, smul_smul]; module
  change D * D = _
  calc
    _ = (1 / 2 : ℝ) • (D * D + D * D) := by module
    _ = (1 / 2 : ℝ) •
        ((2 * (p₀ ^ 2 - p₁ ^ 2 - p₂ ^ 2 - p₃ ^ 2)) • (1 : Mat8R)) := by
      rw [hDouble]
    _ = _ := by
      simp only [smul_smul]
      module

/-- The scalar mass cancels the mixed terms in the opposite-sign product
on the actual Daviau momentum operator. -/
theorem momentumDirac8_mass_factorization (p₀ p₁ p₂ p₃ μ : ℝ) :
    (momentumDirac8 p₀ p₁ p₂ p₃ - μ • 1) *
        (momentumDirac8 p₀ p₁ p₂ p₃ + μ • 1) =
      (p₀ ^ 2 - p₁ ^ 2 - p₂ ^ 2 - p₃ ^ 2 - μ ^ 2) • (1 : Mat8R) := by
  rw [sub_mul, mul_add, mul_add, momentumDirac8_sq]
  simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul]
  module

/-- The same-sign square differs from the opposite-sign massive product
by the displayed operator-valued residual. -/
theorem momentumDirac8_mass_shift_square_residual (p₀ p₁ p₂ p₃ μ : ℝ) :
    (momentumDirac8 p₀ p₁ p₂ p₃ - μ • 1) ^ 2 -
        (p₀ ^ 2 - p₁ ^ 2 - p₂ ^ 2 - p₃ ^ 2 - μ ^ 2) • 1 =
      (2 * μ ^ 2) • 1 - (2 * μ) • momentumDirac8 p₀ p₁ p₂ p₃ := by
  rw [pow_two, sub_mul, mul_sub, mul_sub, momentumDirac8_sq]
  simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul]
  module

section NoncommutativeBlocks

variable {R : Type*} [Ring R]

/-- The ordered block `[[S, -M], [T, -S]]`. Here `M` is the full mass block;
its scalar specialization below is `(2 * m) • 1`. -/
def levyLeblondBlock (S M T : R) : Matrix (Fin 2) (Fin 2) R :=
  evenBlock S (-S) + oddBlock (-M) T

/-- The exact square, derived from the existing noncommutative block owner.
The two diagonal entries need not agree and neither odd entry is discarded. -/
theorem levyLeblondBlock_sq (S M T : R) :
    levyLeblondBlock S M T ^ 2 =
      evenBlock (S * S - M * T) (S * S - T * M) +
        oddBlock (M * S - S * M) (T * S - S * T) := by
  simpa only [levyLeblondBlock, neg_mul, mul_neg, neg_neg,
    sub_eq_add_neg, add_comm] using block_square S (-S) (-M) T

/-- Equality to the proposed repeated diagonal is equivalent to all three
missing commutation laws, over any associative ring. -/
theorem levyLeblondBlock_sq_eq_repeated_diagonal_iff (S M T : R) :
    levyLeblondBlock S M T ^ 2 =
        evenBlock (S * S - M * T) (S * S - M * T) ↔
      Commute M S ∧ Commute T S ∧ Commute M T := by
  rw [levyLeblondBlock_sq]
  constructor
  · intro h
    have h01 : M * S - S * M = 0 := by
      simpa using congrArg (fun A : Matrix (Fin 2) (Fin 2) R => A 0 1) h
    have h10 : T * S - S * T = 0 := by
      simpa using congrArg (fun A : Matrix (Fin 2) (Fin 2) R => A 1 0) h
    have h11 : S * S - T * M = S * S - M * T := by
      simpa using congrArg (fun A : Matrix (Fin 2) (Fin 2) R => A 1 1) h
    refine ⟨?_, ?_, ?_⟩
    · change M * S = S * M
      exact sub_eq_zero.mp h01
    · change T * S = S * T
      exact sub_eq_zero.mp h10
    · change M * T = T * M
      exact (sub_right_inj.mp h11).symm
  · rintro ⟨hMS, hTS, hMT⟩
    rw [hMS.eq, hTS.eq, hMT.eq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [evenBlock, oddBlock]

/-- Existing noncommuting real matrix units obstruct the unqualified
Lévy–Leblond factorization for every scalar mass. -/
theorem matrix_units_levyLeblond_sq_ne_repeated_diagonal (m : ℝ) :
    levyLeblondBlock matrixUnit10 ((2 * m) • 1) matrixUnit01 ^ 2 ≠
      evenBlock
        (matrixUnit10 * matrixUnit10 - ((2 * m) • 1) * matrixUnit01)
        (matrixUnit10 * matrixUnit10 - ((2 * m) • 1) * matrixUnit01) := by
  intro h
  have hTS :=
    (levyLeblondBlock_sq_eq_repeated_diagonal_iff
      matrixUnit10 ((2 * m) • 1) matrixUnit01).mp h
  exact matrix_units_noncommute hTS.2.1.eq

/-- Explicit non-commutativity witness for the real `2 × 2` matrix units used above. -/
theorem fmd_matrix_units_noncomm :
    matrixUnit10 * matrixUnit01 ≠ matrixUnit01 * matrixUnit10 :=
  fun h => matrix_units_noncommute h.symm

end NoncommutativeBlocks

section RealEndomorphisms

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- On real endomorphisms the scalar mass commutes automatically. The temporal
and spatial commutator is still present in the lower-left block. -/
theorem real_levyLeblondBlock_sq (S T : Module.End ℝ V) (m : ℝ) :
    levyLeblondBlock S ((2 * m) • 1) T ^ 2 =
      evenBlock (S * S - (2 * m) • T) (S * S - (2 * m) • T) +
        oddBlock 0 (T * S - S * T) := by
  rw [levyLeblondBlock_sq]
  simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, sub_self]

/-- With a constant scalar mass, the repeated-diagonal factorization holds
exactly when the temporal and spatial endomorphisms commute. -/
theorem real_levyLeblondBlock_sq_eq_repeated_diagonal_iff
    (S T : Module.End ℝ V) (m : ℝ) :
    levyLeblondBlock S ((2 * m) • 1) T ^ 2 =
        evenBlock (S * S - (2 * m) • T) (S * S - (2 * m) • T) ↔
      Commute T S := by
  rw [real_levyLeblondBlock_sq]
  constructor
  · intro h
    change T * S = S * T
    apply sub_eq_zero.mp
    simpa using congrArg
      (fun A : Matrix (Fin 2) (Fin 2) (Module.End ℝ V) => A 1 0) h
  · intro h
    rw [h.eq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [evenBlock, oddBlock]

/-- A specified spatial square and actual commutation identify the resulting
second-order block. The equality `S * S = P` is an explicit input. -/
theorem real_levyLeblondBlock_sq_of_spatial_square
    (S T P : Module.End ℝ V) (m : ℝ)
    (hSpatial : S * S = P) (hTimeSpace : Commute T S) :
    levyLeblondBlock S ((2 * m) • 1) T ^ 2 =
      evenBlock (P - (2 * m) • T) (P - (2 * m) • T) := by
  rw [← hSpatial]
  exact (real_levyLeblondBlock_sq_eq_repeated_diagonal_iff S T m).mpr hTimeSpace

end RealEndomorphisms

end InfoGeometry.Physics.FMDDiracFactorization

end
