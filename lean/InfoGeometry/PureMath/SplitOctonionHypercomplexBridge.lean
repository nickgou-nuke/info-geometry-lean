/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

/-
  InfoGeometry/PureMath/SplitOctonionHypercomplexBridge.lean

  Pure-mathematics formalization over ℤ of:
  1. Cayley-Dickson split octonions O' = H ⊕ Hℓ (ℓ² = +1), universal split
     8-square composition law N(xy) = N(x)N(y), and non-associativity witness.
  2. Left and right multiplication operators `L_{e_i}, R_{e_i} ∈ Mat_8(ℤ)`
     realizing the two opposite 8D real spinor summands of Cl(4,3):
       L₁⋯L₇ = -I₈,   R₁⋯R₇ = +I₈,   L₄ L₅ L₆ L₇ = η_{4,4}.
  3. Flat para-Kähler base J = L_{e₄} with maximal isotropic sheets W± = im(1 ± J).
  4. Splitting A: para-hypercomplex triple (I = L_{e₁}, J = L_{e₄}, K = I J) and
     associator grading involution Γ_{H'} = L_{e₁} L_{e₄} L_{e₅} = diag(1,1,-1,-1,1,1,-1,-1).
  5. Splitting B: compact hypercomplex triple (I₁ = L_{e₁}, I₂ = L_{e₂}, I₃ = I₁ I₂),
     exact recovery of η_{4,4} = -L_{e₁} L_{e₂} L_{e₃}, and I₃ J = J I₃.
  6. Integral Zorn vector-matrix product, multiplicative norm N(Z) = ab - u·v,
     and even-lattice bilinear identity B(Z, Z) = 2 N(Z).

  Zero sorry, zero custom axioms, zero physics prose.
-/

import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace InfoGeometry.PureMath.SplitOctonionHypercomplexBridge

open scoped Matrix

-- ============================================================================
-- Section 1: Cayley-Dickson Split Octonions over ℤ
-- ============================================================================

/-- Quaternion product on 4-tuples over `ℤ`. -/
def quatMul (a0 a1 a2 a3 b0 b1 b2 b3 : ℤ) : Fin 4 → ℤ
  | 0 => a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3
  | 1 => a0 * b1 + a1 * b0 + a2 * b3 - a3 * b2
  | 2 => a0 * b2 - a1 * b3 + a2 * b0 + a3 * b1
  | 3 => a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0

/-- Split-octonion Cayley-Dickson product `(a, b)(c, d) = (a c + d̄ b, d a + b c̄)`. -/
def splitOctMul (x y : Fin 8 → ℤ) : Fin 8 → ℤ :=
  let ac  := quatMul (x 0) (x 1) (x 2) (x 3) (y 0) (y 1) (y 2) (y 3)
  let dbb := quatMul (y 4) (-y 5) (-y 6) (-y 7) (x 4) (x 5) (x 6) (x 7)
  let da  := quatMul (y 4) (y 5) (y 6) (y 7) (x 0) (x 1) (x 2) (x 3)
  let bcb := quatMul (x 4) (x 5) (x 6) (x 7) (y 0) (-y 1) (-y 2) (-y 3)
  fun
    | 0 => ac 0 + dbb 0
    | 1 => ac 1 + dbb 1
    | 2 => ac 2 + dbb 2
    | 3 => ac 3 + dbb 3
    | 4 => da 0 + bcb 0
    | 5 => da 1 + bcb 1
    | 6 => da 2 + bcb 2
    | 7 => da 3 + bcb 3

/-- Split quadratic norm `N(a, b) = ‖a‖² - ‖b‖²` of signature `(4, 4)`. -/
def splitOctNorm (x : Fin 8 → ℤ) : ℤ :=
  (x 0)^2 + (x 1)^2 + (x 2)^2 + (x 3)^2 - (x 4)^2 - (x 5)^2 - (x 6)^2 - (x 7)^2

/-- Universal split 8-square composition law `N(x · y) = N(x) · N(y)`. -/
theorem split_oct_norm_mul (x y : Fin 8 → ℤ) :
    splitOctNorm (splitOctMul x y) = splitOctNorm x * splitOctNorm y := by
  dsimp [splitOctNorm, splitOctMul, quatMul]
  ring

/-- Standard basis vector `e_i` of `O'`. -/
def octBasis (i : Fin 8) : Fin 8 → ℤ := fun k => if k = i then 1 else 0

/-- Explicit non-associativity witness: `(e₁ · e₅) · e₆ ≠ e₁ · (e₅ · e₆)`. -/
theorem split_oct_nonassociative :
    splitOctMul (splitOctMul (octBasis 1) (octBasis 5)) (octBasis 6) ≠
      splitOctMul (octBasis 1) (splitOctMul (octBasis 5) (octBasis 6)) := by
  intro h
  have h2 := congrFun h 2
  revert h2
  decide

/-- Left-multiplication matrix `L_{e_i} ∈ Mat₈(ℤ)` derived directly from `splitOctMul`. -/
def leftMulMat (i : Fin 8) : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of fun r c => splitOctMul (octBasis i) (octBasis c) r

/-- Right-multiplication matrix `R_{e_i} ∈ Mat₈(ℤ)` derived directly from `splitOctMul`. -/
def rightMulMat (i : Fin 8) : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of fun r c => splitOctMul (octBasis c) (octBasis i) r

/-- Signature `(4, 4)` fundamental symmetry `η_{4,4} = diag(+1,+1,+1,+1,-1,-1,-1,-1)`. -/
def eta44 : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.diagonal fun i => if i.val < 4 then (1 : ℤ) else -1

/-- Signature `(2,2) ⊕ (2,2)` grading `diag(+1,+1,-1,-1,+1,+1,-1,-1)`. -/
def gammaHPrimeDiag : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.diagonal fun i => if i.val % 4 < 2 then (1 : ℤ) else -1

-- ============================================================================
-- Section 2: Cl(4,3) Spinor Representations (Γ₇ = -I₈ vs Γ₇ = +I₈)
-- ============================================================================

private lemma mat8_eq_of_fin64 {A B : Matrix (Fin 8) (Fin 8) ℤ}
    (h : ∀ k : Fin 64,
      A ⟨k.val / 8, by omega⟩ ⟨k.val % 8, by omega⟩ =
      B ⟨k.val / 8, by omega⟩ ⟨k.val % 8, by omega⟩) : A = B := by
  ext r c
  have h1 := h ⟨r.val * 8 + c.val, by omega⟩
  have hr : (r.val * 8 + c.val) / 8 = r.val := by omega
  have hc : (r.val * 8 + c.val) % 8 = c.val := by omega
  simpa [Fin.ext_iff, hr, hc] using h1

/-- Squares of imaginary left-multiplication operators (`-1` on `1..3`, `+1` on `4..7`). -/
theorem left_mul_sq (i : Fin 7) :
    leftMulMat i.succ * leftMulMat i.succ =
      if i.val < 3 then -(1 : Matrix (Fin 8) (Fin 8) ℤ) else (1 : Matrix (Fin 8) (Fin 8) ℤ) := by
  apply mat8_eq_of_fin64
  revert i
  decide

/-- Squares of imaginary right-multiplication operators (`-1` on `1..3`, `+1` on `4..7`). -/
theorem right_mul_sq (i : Fin 7) :
    rightMulMat i.succ * rightMulMat i.succ =
      if i.val < 3 then -(1 : Matrix (Fin 8) (Fin 8) ℤ) else (1 : Matrix (Fin 8) (Fin 8) ℤ) := by
  apply mat8_eq_of_fin64
  revert i
  decide

/-- The cubic power distinguishes complex-type and para-complex-type basis
operators by the sign of their square: `A² = -1` gives `A³ = -A`, while
`A² = 1` gives `A³ = A`. -/
theorem left_mul_cube_sign (i : Fin 7) :
    leftMulMat i.succ ^ 3 =
      if i.val < 3 then -leftMulMat i.succ else leftMulMat i.succ := by
  rw [pow_succ, pow_two, left_mul_sq]
  split_ifs <;> simp

/-- Every imaginary left-multiplication operator is a fourth root of the
identity, whether its square is `+1` or `-1`. -/
theorem left_mul_fourth_eq_one (i : Fin 7) :
    leftMulMat i.succ ^ 4 = (1 : Matrix (Fin 8) (Fin 8) ℤ) := by
  rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, pow_two, left_mul_sq]
  split_ifs <;> simp

/-- The fifth power of each imaginary left-multiplication operator returns
the operator itself. -/
theorem left_mul_fifth_eq_self (i : Fin 7) :
    leftMulMat i.succ ^ 5 = leftMulMat i.succ := by
  rw [pow_succ, left_mul_fourth_eq_one, one_mul]

/-- The cubic power of right multiplication has the same sign split. -/
theorem right_mul_cube_sign (i : Fin 7) :
    rightMulMat i.succ ^ 3 =
      if i.val < 3 then -rightMulMat i.succ else rightMulMat i.succ := by
  rw [pow_succ, pow_two, right_mul_sq]
  split_ifs <;> simp

/-- Every imaginary right-multiplication operator is a fourth root of the
identity. -/
theorem right_mul_fourth_eq_one (i : Fin 7) :
    rightMulMat i.succ ^ 4 = (1 : Matrix (Fin 8) (Fin 8) ℤ) := by
  rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, pow_two, right_mul_sq]
  split_ifs <;> simp

/-- The fifth power of each imaginary right-multiplication operator returns
the operator itself. -/
theorem right_mul_fifth_eq_self (i : Fin 7) :
    rightMulMat i.succ ^ 5 = rightMulMat i.succ := by
  rw [pow_succ, right_mul_fourth_eq_one, one_mul]

/-- All distinct imaginary left-multiplication operators strictly anticommute. -/
theorem left_mul_anticomm (i j : Fin 7) (hij : i ≠ j) :
    leftMulMat i.succ * leftMulMat j.succ + leftMulMat j.succ * leftMulMat i.succ = 0 := by
  have hall : ∀ a b : Fin 7, a ≠ b → ∀ k : Fin 64,
      (leftMulMat a.succ * leftMulMat b.succ + leftMulMat b.succ * leftMulMat a.succ)
        ⟨k.val / 8, by omega⟩ ⟨k.val % 8, by omega⟩ =
      (0 : Matrix (Fin 8) (Fin 8) ℤ) ⟨k.val / 8, by omega⟩ ⟨k.val % 8, by omega⟩ := by
    decide
  exact mat8_eq_of_fin64 (hall i j hij)

/-- All distinct imaginary right-multiplication operators strictly anticommute. -/
theorem right_mul_anticomm (i j : Fin 7) (hij : i ≠ j) :
    rightMulMat i.succ * rightMulMat j.succ + rightMulMat j.succ * rightMulMat i.succ = 0 := by
  have hall : ∀ a b : Fin 7, a ≠ b → ∀ k : Fin 64,
      (rightMulMat a.succ * rightMulMat b.succ + rightMulMat b.succ * rightMulMat a.succ)
        ⟨k.val / 8, by omega⟩ ⟨k.val % 8, by omega⟩ =
      (0 : Matrix (Fin 8) (Fin 8) ℤ) ⟨k.val / 8, by omega⟩ ⟨k.val % 8, by omega⟩ := by
    decide
  exact mat8_eq_of_fin64 (hall i j hij)

/-- Closed T16 non-commutativity witness on `Matrix (Fin 8) (Fin 8) ℤ`. -/
theorem mat8_noncomm :
    ∃ A B : Matrix (Fin 8) (Fin 8) ℤ, A * B ≠ B * A := by
  refine ⟨leftMulMat 1, leftMulMat 2, ?_⟩
  intro h
  have h30 := congrArg (fun M : Matrix (Fin 8) (Fin 8) ℤ => M 3 0) h
  revert h30
  decide

/-- Four-fold product `L₄ L₅ L₆ L₇ = η_{4,4}`. -/
theorem left_mul_quad_eq_eta44 :
    leftMulMat 4 * leftMulMat 5 * leftMulMat 6 * leftMulMat 7 = eta44 := by
  apply mat8_eq_of_fin64; decide

/-- Left multiplication realizes the `Γ₇ = -I₈` irreducible 8D spinor summand of `Cl(4,3)`. -/
theorem left_mul_volume_eq_neg_one :
    leftMulMat 1 * leftMulMat 2 * leftMulMat 3 *
      leftMulMat 4 * leftMulMat 5 * leftMulMat 6 * leftMulMat 7 =
      -(1 : Matrix (Fin 8) (Fin 8) ℤ) := by
  apply mat8_eq_of_fin64; decide

/-- Right multiplication realizes the opposite `Γ₇ = +I₈` irreducible 8D spinor summand of `Cl(4,3)`. -/
theorem right_mul_volume_eq_one :
    rightMulMat 1 * rightMulMat 2 * rightMulMat 3 *
      rightMulMat 4 * rightMulMat 5 * rightMulMat 6 * rightMulMat 7 =
      (1 : Matrix (Fin 8) (Fin 8) ℤ) := by
  apply mat8_eq_of_fin64; decide

-- ============================================================================
-- Section 3: Para-Kähler Base `J = L_{e₄}` & Maximal Isotropic Sheets `W±`
-- ============================================================================

def opJ : Matrix (Fin 8) (Fin 8) ℤ := leftMulMat 4

/-- `J = L_{e₄}` defines a flat para-Kähler structure on `(O', η_{4,4})`,
    with both eigensheets `im(1 ± J)` maximal isotropic under both `η_{4,4}` and `η_{4,4} J`. -/
theorem para_kahler_base_properties :
    opJ * opJ = 1 ∧
    opJ.transpose * eta44 * opJ = -eta44 ∧
    (eta44 * opJ).transpose = -(eta44 * opJ) ∧
    (1 + opJ).transpose * eta44 * (1 + opJ) = 0 ∧
    (1 - opJ).transpose * eta44 * (1 - opJ) = 0 ∧
    (1 + opJ).transpose * (eta44 * opJ) * (1 + opJ) = 0 ∧
    (1 - opJ).transpose * (eta44 * opJ) * (1 - opJ) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (apply mat8_eq_of_fin64; decide)

-- ============================================================================
-- Section 4: Splitting A — Para-Hypercomplex Triple `(I, J, K)`
-- ============================================================================

def opI : Matrix (Fin 8) (Fin 8) ℤ := leftMulMat 1
def opK : Matrix (Fin 8) (Fin 8) ℤ := opI * opJ
def gammaHPrime : Matrix (Fin 8) (Fin 8) ℤ := leftMulMat 1 * leftMulMat 4 * leftMulMat 5

/-- `(I, J, K)` forms a split-quaternionic para-hyperkähler triple whose associator
    involution `Γ_{H'} = L_{e₁} L_{e₄} L_{e₅}` commutes with `(I, J, K)` and yields `(2,2) ⊕ (2,2)`. -/
theorem para_hypercomplex_splitting_a :
    opI * opI = -1 ∧ opJ * opJ = 1 ∧ opK * opK = 1 ∧
    opI * opJ = opK ∧ opJ * opI = -opK ∧
    opI.transpose * eta44 * opI = eta44 ∧
    opK.transpose * eta44 * opK = -eta44 ∧
    opI * (1 + opJ) = (1 - opJ) * opI ∧
    opK * (1 + opJ) = (1 - opJ) * opK ∧
    gammaHPrime = gammaHPrimeDiag ∧
    gammaHPrime * gammaHPrime = 1 ∧
    gammaHPrime * opI = opI * gammaHPrime ∧
    gammaHPrime * opJ = opJ * gammaHPrime ∧
    gammaHPrime * opK = opK * gammaHPrime := by
  have hg : gammaHPrime = gammaHPrimeDiag := by apply mat8_eq_of_fin64; decide
  have hg_sq : gammaHPrime * gammaHPrime = 1 := by rw [hg]; apply mat8_eq_of_fin64; decide
  have hg_I : gammaHPrime * opI = opI * gammaHPrime := by rw [hg]; apply mat8_eq_of_fin64; decide
  have hg_J : gammaHPrime * opJ = opJ * gammaHPrime := by rw [hg]; apply mat8_eq_of_fin64; decide
  have hg_K : gammaHPrime * opK = opK * gammaHPrime := by
    calc gammaHPrime * opK = (gammaHPrime * opI) * opJ := by dsimp [opK]; rw [Matrix.mul_assoc]
      _ = (opI * gammaHPrime) * opJ := by rw [hg_I]
      _ = opI * (gammaHPrime * opJ) := by rw [Matrix.mul_assoc]
      _ = opI * (opJ * gammaHPrime) := by rw [hg_J]
      _ = opK * gammaHPrime := by dsimp [opK]; rw [Matrix.mul_assoc]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hg, hg_sq, hg_I, hg_J, hg_K⟩ <;>
    (apply mat8_eq_of_fin64; decide)

-- ============================================================================
-- Section 5: Splitting B — Compact Hypercomplex Triple `(I₁, I₂, I₃)` & `η_{4,4}`
-- ============================================================================

def opI1 : Matrix (Fin 8) (Fin 8) ℤ := leftMulMat 1
def opI2 : Matrix (Fin 8) (Fin 8) ℤ := leftMulMat 2
def opI3 : Matrix (Fin 8) (Fin 8) ℤ := opI1 * opI2
def gammaH : Matrix (Fin 8) (Fin 8) ℤ := -(leftMulMat 1 * leftMulMat 2 * leftMulMat 3)

/-- `(I₁, I₂, I₃)` forms an indefinite hyperkähler triple whose associator involution
    `-L_{e₁} L_{e₂} L_{e₃}` equals `η_{4,4}`, with `I₃` commuting with `J`. -/
theorem compact_hypercomplex_splitting_b :
    opI1 * opI1 = -1 ∧ opI2 * opI2 = -1 ∧ opI3 * opI3 = -1 ∧
    opI1 * opI2 * opI3 = -1 ∧
    opI1.transpose * eta44 * opI1 = eta44 ∧
    opI2.transpose * eta44 * opI2 = eta44 ∧
    opI3.transpose * eta44 * opI3 = eta44 ∧
    gammaH = eta44 ∧
    opI3 * opJ = opJ * opI3 ∧
    opI1 * (1 + opJ) = (1 - opJ) * opI1 ∧
    opI2 * (1 + opJ) = (1 - opJ) * opI2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (apply mat8_eq_of_fin64; decide)

-- ============================================================================
-- Section 6: Integral Zorn Vector-Matrix Algebra (Even Lattice Γ^{4,4})
-- ============================================================================

/-- Integral Zorn vector-matrix `(a, u₀, u₁, u₂, v₀, v₁, v₂, b) ∈ ℤ⁸`. -/
def zornMul (x y : Fin 8 → ℤ) : Fin 8 → ℤ
  | 0 => x 0 * y 0 + (x 1 * y 4 + x 2 * y 5 + x 3 * y 6)
  | 1 => x 0 * y 1 + y 7 * x 1 - (x 5 * y 6 - x 6 * y 5)
  | 2 => x 0 * y 2 + y 7 * x 2 - (x 6 * y 4 - x 4 * y 6)
  | 3 => x 0 * y 3 + y 7 * x 3 - (x 4 * y 5 - x 5 * y 4)
  | 4 => y 0 * x 4 + x 7 * y 4 + (x 2 * y 3 - x 3 * y 2)
  | 5 => y 0 * x 5 + x 7 * y 5 + (x 3 * y 1 - x 1 * y 3)
  | 6 => y 0 * x 6 + x 7 * y 6 + (x 1 * y 2 - x 2 * y 1)
  | 7 => x 7 * y 7 + (x 4 * y 1 + x 5 * y 2 + x 6 * y 3)

def zornNorm (x : Fin 8 → ℤ) : ℤ :=
  x 0 * x 7 - (x 1 * x 4 + x 2 * x 5 + x 3 * x 6)

def zornBilin (x y : Fin 8 → ℤ) : ℤ :=
  x 0 * y 7 + x 7 * y 0 -
    (x 1 * y 4 + x 2 * y 5 + x 3 * y 6 + x 4 * y 1 + x 5 * y 2 + x 6 * y 3)

/-- Exact multiplicative norm law on integral Zorn vector-matrices. -/
theorem zorn_norm_mul (x y : Fin 8 → ℤ) :
    zornNorm (zornMul x y) = zornNorm x * zornNorm y := by
  dsimp [zornNorm, zornMul]
  ring

/-- Every diagonal pairing of `zornBilin` is even (`B(Z, Z) = 2 N(Z)`), matching `Γ^{4,4}`. -/
theorem zorn_bilin_self_eq_two_mul_norm (x : Fin 8 → ℤ) :
    zornBilin x x = 2 * zornNorm x := by
  dsimp [zornBilin, zornNorm]
  ring

#print axioms split_oct_norm_mul
#print axioms split_oct_nonassociative
#print axioms left_mul_sq
#print axioms right_mul_sq
#print axioms left_mul_cube_sign
#print axioms left_mul_fourth_eq_one
#print axioms left_mul_fifth_eq_self
#print axioms right_mul_cube_sign
#print axioms right_mul_fourth_eq_one
#print axioms right_mul_fifth_eq_self
#print axioms left_mul_anticomm
#print axioms right_mul_anticomm
#print axioms mat8_noncomm
#print axioms left_mul_quad_eq_eta44
#print axioms left_mul_volume_eq_neg_one
#print axioms right_mul_volume_eq_one
#print axioms para_kahler_base_properties
#print axioms para_hypercomplex_splitting_a
#print axioms compact_hypercomplex_splitting_b
#print axioms zorn_norm_mul
#print axioms zorn_bilin_self_eq_two_mul_norm

end InfoGeometry.PureMath.SplitOctonionHypercomplexBridge
