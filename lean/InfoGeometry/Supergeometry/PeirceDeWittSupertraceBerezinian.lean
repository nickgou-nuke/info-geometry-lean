/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Matrix.Basic
import InfoGeometry.Algebra.DeWittPeirceSuperalgebra
import InfoGeometry.Algebra.SupermatrixKoszul
import InfoGeometry.Algebra.ChakravalaGA
import InfoGeometry.SuperGrassmannian.WeylBerezinianDeformation
import InfoGeometry.Supergeometry.BerezinianDecomposition

/-!
# Peirce–DeWitt Supermatrix Split, Koszul Supercommutator Vanishing & Berezinian Exponential Bridge

Connects the ring-general `ChiralPeirceSystem` (`DeWittPeirceSuperalgebra`), the concrete
`2 × 2` supermatrix parity blocks (`SupermatrixKoszul`), the `ℤ₂`-graded `superBracket`
(`ChakravalaGA`), the `2 × 2` supertrace (`WeylBerezinian`), and the `2 × 2` Schur-complement
Berezinian (`Berezinian`):

1. `mat2ChiralPeirceSystem`: instantiates `ChiralPeirceSystem (Matrix (Fin 2) (Fin 2) R)` over any
   associative ring `R` using `PL := evenBlock 1 0` and `PR := evenBlock 0 1` (not registered
   globally).
2. `mat2_body_eq_evenPart`, `mat2_soul_eq_oddPart`, `mat2_PL_sub_PR_eq_parityBlock`: identifies
   Peirce `body`, `soul`, and `PL - PR` with `evenPart`, `oddPart`, and `parityBlock`.
3. `superTrace_superBracket_homogeneous`: proves `superTrace` vanishes on `superBracket p q X Y`
   across all four homogeneous parity sectors (`[even, even]`, `[even, odd]`, `[odd, even]`,
   `{odd, odd}`).
4. `berezinian_super_lu_mul`: proves multiplicativity of `berezinian` on the `Super-LU`
   trifactor decomposition `factorL M invD * factorH M invD * factorR M invD`.
5. `berezinian_exp_evenBlock`: proves `berezinian (evenBlock (exp a) (exp d)) (exp (-d)) =
   exp (superTrace (evenBlock a d))` for diagonal Cartan superblocks over `ℝ`.
-/

namespace InfoGeometry.Supergeometry.PeirceDeWittSupertraceBerezinian

open Matrix
open InfoGeometry.Algebra.DeWittPeirceSuperalgebra
open InfoGeometry.Algebra.SupermatrixKoszul
open InfoGeometry.SuperGrassmannian.WeylBerezinian
open InfoGeometry.Supergeometry.Berezinian

section PeirceMatrixSplit

/-- Non-global `ChiralPeirceSystem` on `2 × 2` matrices over any associative ring `R`,
with chiral projectors `PL = !![1, 0; 0, 0]` and `PR = !![0, 0; 0, 1]`. -/
@[instance_reducible]
def mat2ChiralPeirceSystem (R : Type*) [Ring R] :
    ChiralPeirceSystem (Matrix (Fin 2) (Fin 2) R) where
  PL := evenBlock 1 0
  PR := evenBlock 0 1
  h_PL_sq := by
    rw [evenBlock_mul_evenBlock, mul_one, mul_zero]
  h_PR_sq := by
    rw [evenBlock_mul_evenBlock, mul_zero, mul_one]
  h_sum := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [evenBlock]
  h_PL_PR := by
    rw [evenBlock_mul_evenBlock, mul_zero, zero_mul]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [evenBlock]

section LocalPeirceInstance

attribute [local instance] mat2ChiralPeirceSystem

/-- Under `mat2ChiralPeirceSystem R`, the DeWitt `body` projection equals `evenPart`. -/
theorem mat2_body_eq_evenPart {R : Type*} [Ring R] (M : Matrix (Fin 2) (Fin 2) R) :
    body M = evenPart M := by
  change evenBlock (1 : R) 0 * M * evenBlock 1 0 + evenBlock 0 1 * M * evenBlock 0 1 = evenPart M
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [evenBlock, evenPart, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

/-- Under `mat2ChiralPeirceSystem R`, the DeWitt `soul` projection equals `oddPart`. -/
theorem mat2_soul_eq_oddPart {R : Type*} [Ring R] (M : Matrix (Fin 2) (Fin 2) R) :
    soul M = oddPart M := by
  change evenBlock (1 : R) 0 * M * evenBlock 0 1 + evenBlock 0 1 * M * evenBlock 1 0 = oddPart M
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [evenBlock, oddPart, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

/-- The chiral grading involution `PL - PR` equals `parityBlock`. -/
theorem mat2_PL_sub_PR_eq_parityBlock {R : Type*} [Ring R] :
    (evenBlock (1 : R) 0) - evenBlock 0 1 = parityBlock := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [evenBlock, parityBlock]

/-- Under `mat2ChiralPeirceSystem R`, the chiral grading operator `G` equals `parityBlock`. -/
theorem mat2_G_eq_parityBlock {R : Type*} [Ring R] :
    G (A := Matrix (Fin 2) (Fin 2) R) = parityBlock :=
  mat2_PL_sub_PR_eq_parityBlock

end LocalPeirceInstance

end PeirceMatrixSplit

section KoszulSupertrace

/-- Supertrace vanishes on the `ℤ₂`-graded `superBracket` across all four homogeneous parity
sectors: `[even, even]`, `[even, odd]`, `[odd, even]`, and `{odd, odd}`. -/
theorem superTrace_superBracket_homogeneous {R : Type*} [CommRing R]
    (p q : ChakravalaGA.Parity) (X Y : Matrix (Fin 2) (Fin 2) R)
    (hX : match p with | .even => X = evenPart X | .odd => X = oddPart X)
    (hY : match q with | .even => Y = evenPart Y | .odd => Y = oddPart Y) :
    superTrace (ChakravalaGA.superBracket (R := R) p q X Y) = 0 := by
  cases p <;> cases q
  · dsimp only at hX hY
    rw [ChakravalaGA.superBracket_bosonic, hX, hY]
    dsimp [superTrace, evenPart]
    simp only [Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      mul_zero, add_zero, zero_add]
    rw [mul_comm (Y 0 0) (X 0 0), mul_comm (Y 1 1) (X 1 1), sub_self, sub_self, sub_self]
  · dsimp only at hX hY
    rw [ChakravalaGA.superBracket_even_odd, hX, hY]
    dsimp [superTrace, evenPart, oddPart]
    simp only [Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      mul_zero, zero_mul, add_zero, sub_self]
  · dsimp only at hX hY
    rw [ChakravalaGA.superBracket_odd_even, hX, hY]
    dsimp [superTrace, oddPart, evenPart]
    simp only [Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      mul_zero, zero_mul, add_zero, sub_self]
  · dsimp only at hX hY
    rw [ChakravalaGA.superBracket_fermionic, hX, hY]
    exact odd_anticommutator_superTrace (X 0 1) (X 1 0) (Y 0 1) (Y 1 0)

end KoszulSupertrace

section BerezinianLUAndExp

/-- The Berezinian factors multiplicatively over the Super-LU trifactor decomposition
`L(M) * H(M) * R(M)` whenever `M 1 1 * invD = 1`. -/
theorem berezinian_super_lu_mul {R : Type*} [CommRing R]
    (M : Matrix (Fin 2) (Fin 2) R) (invD : R) (hD : M 1 1 * invD = 1) :
    berezinian (factorL M invD * factorH M invD * factorR M invD) invD =
      berezinian (factorL M invD) 1 * berezinian (factorH M invD) invD *
        berezinian (factorR M invD) 1 := by
  rw [super_lu_factorization M invD hD]
  have hL : berezinian (factorL M invD) 1 = 1 :=
    unipotent_L_berezinian (M 0 1 * invD)
  have hR : berezinian (factorR M invD) 1 = 1 :=
    unipotent_R_berezinian (invD * M 1 0)
  have hH : berezinian (factorH M invD) invD = berezinian M invD := by
    dsimp [factorH]
    rw [diagonal_berezinian]
    rfl
  rw [hL, hR, hH, one_mul, mul_one]

/-- Exponential Berezinian-supertrace bridge on diagonal `1|1` Cartan blocks over `ℝ`:
`Ber(diag(exp a, exp d)) = exp(STr(diag(a, d)))`. -/
theorem berezinian_exp_evenBlock (a d : ℝ) :
    berezinian (evenBlock (Real.exp a) (Real.exp d)) (Real.exp (-d)) =
      Real.exp (superTrace (evenBlock a d)) := by
  dsimp [evenBlock, superTrace]
  rw [diagonal_berezinian, ← Real.exp_add, sub_eq_add_neg]

end BerezinianLUAndExp

end InfoGeometry.Supergeometry.PeirceDeWittSupertraceBerezinian
