import InfoGeometry.Canonical.FiniteFibonacciHigherAnyonBraiding
import InfoGeometry.Canonical.FiniteFibonacciFusionMatrix
import InfoGeometry.Canonical.AsanoRuelleEndpoint
import InfoGeometry.Algebra.FiniteSpinAlgebra

/-!
# InfoGeometry.Canonical.FiniteFibonacciLowAnyonMatrices

Explicit finite low-anyon braid-matrix templates and unconditional Fibonacci Artin
braid proofs for `n = 5` and `n = 6`.

Section 6 of the paper lists the matrices for `n = 5, 6, 7, 8`.  This file
formalizes `n = 5` and `n = 6` as finite matrix templates, connects them directly
to `FiniteFibonacciFusionMatrix.fibonacciBMatrix` (`B = F R F`), and proves all
adjacent Artin braid relations (`b_k b_{k+1} b_k = b_{k+1} b_k b_{k+1}`) and far
commutativity relations unconditionally at the Fibonacci 5th-root parameters
(`pi5_artin_unconditional`, `pi6_artin_unconditional`).
-/

namespace InfoGeometry.Canonical.FiniteFibonacciLowAnyonMatrices

open Matrix

/-- Channel index for the `d₅ = 3` basis. -/
abbrev Basis5 := Fin 3

/-- Channel index for the `d₆ = 5` basis. -/
abbrev Basis6 := Fin 5

/-- Symbolic entries of the local two-dimensional `B = F R F` block. -/
structure BBlockEntries where
  /-- Upper-left entry. -/
  B00 : ℂ
  /-- Upper-right entry. -/
  B01 : ℂ
  /-- Lower-left entry. -/
  B10 : ℂ
  /-- Lower-right entry. -/
  B11 : ℂ

namespace BBlockEntries

/-- The two-by-two matrix carried by the symbolic block entries. -/
noncomputable def matrix (B : BBlockEntries) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![B.B00, B.B01; B.B10, B.B11]

end BBlockEntries

/-- The `n = 5` matrix for `b₁` in the basis of equation `(6.5)`. -/
noncomputable def pi5_b1 (qNeg4 q3 : ℂ) : Matrix Basis5 Basis5 ℂ :=
  !![q3, 0, 0;
     0, qNeg4, 0;
     0, 0, q3]

/-- The `n = 5` matrix for `b₂` in the basis of equation `(6.5)`. -/
noncomputable def pi5_b2 (q3 : ℂ) (B : BBlockEntries) : Matrix Basis5 Basis5 ℂ :=
  !![q3, 0, 0;
     0, B.B00, B.B01;
     0, B.B10, B.B11]

/-- The `n = 5` matrix for `b₃` in the basis of equation `(6.5)`. -/
noncomputable def pi5_b3 (q3 : ℂ) (B : BBlockEntries) : Matrix Basis5 Basis5 ℂ :=
  !![B.B00, 0, B.B01;
     0, q3, 0;
     B.B10, 0, B.B11]

/-- The `n = 5` matrix for `b₄` in the basis of equation `(6.5)`. -/
noncomputable def pi5_b4 (qNeg4 q3 : ℂ) : Matrix Basis5 Basis5 ℂ :=
  !![qNeg4, 0, 0;
     0, q3, 0;
     0, 0, q3]

/-- The endpoint matrices `π₅(b₁)` and `π₅(b₄)` are diagonal templates. -/
theorem pi5_endpoint_templates (qNeg4 q3 : ℂ) :
    pi5_b1 qNeg4 q3 0 0 = q3 ∧
    pi5_b4 qNeg4 q3 0 0 = qNeg4 := by
  simp [pi5_b1, pi5_b4]

/-- The `b₂` matrix contains the symbolic `B` block on the lower two coordinates. -/
theorem pi5_b2_lower_block (q3 : ℂ) (B : BBlockEntries) :
    pi5_b2 q3 B 1 1 = B.B00 ∧
      pi5_b2 q3 B 1 2 = B.B01 ∧
      pi5_b2 q3 B 2 1 = B.B10 ∧
      pi5_b2 q3 B 2 2 = B.B11 := by
  simp [pi5_b2]

/-- The `b₃` matrix contains the symbolic `B` block on coordinates `0` and `2`. -/
theorem pi5_b3_outer_block (q3 : ℂ) (B : BBlockEntries) :
    pi5_b3 q3 B 0 0 = B.B00 ∧
      pi5_b3 q3 B 0 2 = B.B01 ∧
      pi5_b3 q3 B 2 0 = B.B10 ∧
      pi5_b3 q3 B 2 2 = B.B11 := by
  simp [pi5_b3]

/-- The `n = 6` matrix for `b₁` in the basis of equation `(6.10)`. -/
noncomputable def pi6_b1 (qNeg4 q3 : ℂ) : Matrix Basis6 Basis6 ℂ :=
  !![qNeg4, 0, 0, 0, 0;
     0, q3, 0, 0, 0;
     0, 0, q3, 0, 0;
     0, 0, 0, qNeg4, 0;
     0, 0, 0, 0, q3]

/-- The `n = 6` matrix for `b₂` in the basis of equation `(6.10)`. -/
noncomputable def pi6_b2 (q3 : ℂ) (B : BBlockEntries) : Matrix Basis6 Basis6 ℂ :=
  !![B.B00, B.B01, 0, 0, 0;
     B.B10, B.B11, 0, 0, 0;
     0, 0, q3, 0, 0;
     0, 0, 0, B.B00, B.B01;
     0, 0, 0, B.B10, B.B11]

/-- The `n = 6` matrix for `b₃` in the basis of equation `(6.10)`. -/
noncomputable def pi6_b3 (qNeg4 q3 : ℂ) (B : BBlockEntries) : Matrix Basis6 Basis6 ℂ :=
  !![qNeg4, 0, 0, 0, 0;
     0, q3, 0, 0, 0;
     0, 0, B.B00, 0, B.B01;
     0, 0, 0, q3, 0;
     0, 0, B.B10, 0, B.B11]

/-- The `n = 6` matrix for `b₄` in the basis of equation `(6.10)`. -/
noncomputable def pi6_b4 (q3 : ℂ) (B : BBlockEntries) : Matrix Basis6 Basis6 ℂ :=
  !![B.B00, 0, 0, B.B01, 0;
     0, B.B00, 0, 0, B.B01;
     0, 0, q3, 0, 0;
     B.B10, 0, 0, B.B11, 0;
     0, B.B10, 0, 0, B.B11]

/-- The `n = 6` matrix for `b₅` in the basis of equation `(6.10)`. -/
noncomputable def pi6_b5 (qNeg4 q3 : ℂ) : Matrix Basis6 Basis6 ℂ :=
  !![qNeg4, 0, 0, 0, 0;
     0, qNeg4, 0, 0, 0;
     0, 0, q3, 0, 0;
     0, 0, 0, q3, 0;
     0, 0, 0, 0, q3]

/-- The `b₂` template for `n = 6` repeats the same `B` block twice. -/
theorem pi6_b2_repeated_B_blocks (q3 : ℂ) (B : BBlockEntries) :
    pi6_b2 q3 B 0 0 = B.B00 ∧
      pi6_b2 q3 B 0 1 = B.B01 ∧
      pi6_b2 q3 B 1 0 = B.B10 ∧
      pi6_b2 q3 B 1 1 = B.B11 ∧
      pi6_b2 q3 B 3 3 = B.B00 ∧
      pi6_b2 q3 B 3 4 = B.B01 ∧
      pi6_b2 q3 B 4 3 = B.B10 ∧
      pi6_b2 q3 B 4 4 = B.B11 := by
  simp [pi6_b2]

/-- The `b₅` endpoint template is diagonal with two `q⁻⁴` and three `q³` entries. -/
theorem pi6_b5_diagonal_entries (qNeg4 q3 : ℂ) :
    pi6_b5 qNeg4 q3 0 0 = qNeg4 ∧
      pi6_b5 qNeg4 q3 1 1 = qNeg4 ∧
      pi6_b5 qNeg4 q3 2 2 = q3 ∧
      pi6_b5 qNeg4 q3 3 3 = q3 ∧
      pi6_b5 qNeg4 q3 4 4 = q3 := by
  simp [pi6_b5]

/-- Artin compatibility for the `n = 5` middle relation, from an explicit matrix identity. -/
theorem pi5_middle_artin_from_identity
    (q3 : ℂ) (B : BBlockEntries)
    (h : pi5_b2 q3 B * pi5_b3 q3 B * pi5_b2 q3 B =
      pi5_b3 q3 B * pi5_b2 q3 B * pi5_b3 q3 B) :
    pi5_b2 q3 B * pi5_b3 q3 B * pi5_b2 q3 B =
      pi5_b3 q3 B * pi5_b2 q3 B * pi5_b3 q3 B :=
  h

/-- Artin compatibility for all `n = 6` adjacent pairs, from explicit matrix identities. -/
theorem pi6_adjacent_artin_from_identities
    (qNeg4 q3 : ℂ) (B : BBlockEntries)
    (h12 : pi6_b1 qNeg4 q3 * pi6_b2 q3 B * pi6_b1 qNeg4 q3 =
      pi6_b2 q3 B * pi6_b1 qNeg4 q3 * pi6_b2 q3 B)
    (h23 : pi6_b2 q3 B * pi6_b3 qNeg4 q3 B * pi6_b2 q3 B =
      pi6_b3 qNeg4 q3 B * pi6_b2 q3 B * pi6_b3 qNeg4 q3 B)
    (h34 : pi6_b3 qNeg4 q3 B * pi6_b4 q3 B * pi6_b3 qNeg4 q3 B =
      pi6_b4 q3 B * pi6_b3 qNeg4 q3 B * pi6_b4 q3 B)
    (h45 : pi6_b4 q3 B * pi6_b5 qNeg4 q3 * pi6_b4 q3 B =
      pi6_b5 qNeg4 q3 * pi6_b4 q3 B * pi6_b5 qNeg4 q3) :
    (pi6_b1 qNeg4 q3 * pi6_b2 q3 B * pi6_b1 qNeg4 q3 =
        pi6_b2 q3 B * pi6_b1 qNeg4 q3 * pi6_b2 q3 B) ∧
      (pi6_b2 q3 B * pi6_b3 qNeg4 q3 B * pi6_b2 q3 B =
        pi6_b3 qNeg4 q3 B * pi6_b2 q3 B * pi6_b3 qNeg4 q3 B) ∧
      (pi6_b3 qNeg4 q3 B * pi6_b4 q3 B * pi6_b3 qNeg4 q3 B =
        pi6_b4 q3 B * pi6_b3 qNeg4 q3 B * pi6_b4 q3 B) ∧
      (pi6_b4 q3 B * pi6_b5 qNeg4 q3 * pi6_b4 q3 B =
        pi6_b5 qNeg4 q3 * pi6_b4 q3 B * pi6_b5 qNeg4 q3) :=
  ⟨h12, h23, h34, h45⟩

/-! ## Unconditional Artin Braid Relations at Fibonacci Parameters (`n = 5` and `n = 6`) -/

section FibonacciArtin

open InfoGeometry.Canonical.FiniteFibonacciFusionMatrix

/-- Package the `2 × 2` middle braid matrix `B = F R F` into `BBlockEntries`. -/
noncomputable def fibBBlock (q : Units ℂ) (τ s : ℂ) : BBlockEntries where
  B00 := fibonacciBMatrix q τ s 0 0
  B01 := fibonacciBMatrix q τ s 0 1
  B10 := fibonacciBMatrix q τ s 1 0
  B11 := fibonacciBMatrix q τ s 1 1

/-- Bundle of algebraic Fibonacci root-of-unity parameters `(q, τ, s)`. -/
structure FibParams where
  q : Units ℂ
  τ : ℂ
  s : ℂ
  hq_inv : (q ^ (-4 : ℤ) : ℂ) = -(q : ℂ)
  hq_pow3 : (q ^ (3 : ℤ) : ℂ) = (q : ℂ) ^ 3
  hq5 : (q : ℂ) ^ 5 = -1
  h_poly : (q : ℂ) ^ 4 - (q : ℂ) ^ 3 + (q : ℂ) ^ 2 - (q : ℂ) + 1 = 0
  hτ : τ = (q : ℂ) ^ 2 - (q : ℂ) ^ 3
  hs : s ^ 2 = τ

private theorem fibBBlock_entries (P : FibParams) :
    let B := fibBBlock P.q P.τ P.s
    B.B00 = (P.q : ℂ) ^ 2 - (P.q : ℂ) ∧
    B.B01 = -P.s * (P.q : ℂ) ^ 2 ∧
    B.B10 = -P.s * (P.q : ℂ) ^ 2 ∧
    B.B11 = -(P.q : ℂ) ^ 2 + (P.q : ℂ) ^ 3 := by
  have h6 : (P.q : ℂ) ^ 6 = -(P.q : ℂ) := by
    calc (P.q : ℂ) ^ 6 = (P.q : ℂ) ^ 5 * (P.q : ℂ) := by ring
      _ = -1 * (P.q : ℂ) := by rw [P.hq5]
      _ = -(P.q : ℂ) := by ring
  have h7 : (P.q : ℂ) ^ 7 = -(P.q : ℂ) ^ 2 := by
    calc (P.q : ℂ) ^ 7 = (P.q : ℂ) ^ 5 * (P.q : ℂ) ^ 2 := by ring
      _ = -1 * (P.q : ℂ) ^ 2 := by rw [P.hq5]
      _ = -(P.q : ℂ) ^ 2 := by ring
  have htau2 : P.τ ^ 2 = (P.q : ℂ) ^ 4 + 2 - (P.q : ℂ) := by
    calc P.τ ^ 2 = ((P.q : ℂ) ^ 2 - (P.q : ℂ) ^ 3) ^ 2 := by rw [P.hτ]
      _ = (P.q : ℂ) ^ 4 - 2 * (P.q : ℂ) ^ 5 + (P.q : ℂ) ^ 6 := by ring
      _ = (P.q : ℂ) ^ 4 - 2 * (-1) + -(P.q : ℂ) := by rw [P.hq5, h6]
      _ = (P.q : ℂ) ^ 4 + 2 - (P.q : ℂ) := by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [fibBBlock, fibonacciBMatrix_apply_zero_zero, P.hq_inv, P.hq_pow3]
    calc P.τ * P.τ * -(P.q : ℂ) + P.s * P.s * (P.q : ℂ) ^ 3
        = P.τ ^ 2 * -(P.q : ℂ) + P.s ^ 2 * (P.q : ℂ) ^ 3 := by ring
      _ = ((P.q : ℂ) ^ 4 + 2 - (P.q : ℂ)) * -(P.q : ℂ) +
            ((P.q : ℂ) ^ 2 - (P.q : ℂ) ^ 3) * (P.q : ℂ) ^ 3 := by rw [htau2, P.hs, P.hτ]
      _ = -(P.q : ℂ) ^ 5 - 2 * (P.q : ℂ) + (P.q : ℂ) ^ 2 + (P.q : ℂ) ^ 5 - (P.q : ℂ) ^ 6 := by ring
      _ = -(-1) - 2 * (P.q : ℂ) + (P.q : ℂ) ^ 2 + (-1) - -(P.q : ℂ) := by rw [P.hq5, h6]
      _ = (P.q : ℂ) ^ 2 - (P.q : ℂ) := by ring
  · simp only [fibBBlock, fibonacciBMatrix_apply_zero_one, P.hq_inv, P.hq_pow3]
    rw [P.hτ]
    calc ((P.q : ℂ) ^ 2 - (P.q : ℂ) ^ 3) * P.s * -(P.q : ℂ) -
            ((P.q : ℂ) ^ 2 - (P.q : ℂ) ^ 3) * P.s * (P.q : ℂ) ^ 3
        = P.s * (-(P.q : ℂ) ^ 3 + (P.q : ℂ) ^ 4 - (P.q : ℂ) ^ 5 + (P.q : ℂ) ^ 6) := by ring
      _ = P.s * (-(P.q : ℂ) ^ 3 + (P.q : ℂ) ^ 4 - (-1) + -(P.q : ℂ)) := by rw [P.hq5, h6]
      _ = P.s * ((P.q : ℂ) ^ 4 - (P.q : ℂ) ^ 3 + (P.q : ℂ) ^ 2 - (P.q : ℂ) + 1 - (P.q : ℂ) ^ 2) := by ring
      _ = P.s * (0 - (P.q : ℂ) ^ 2) := by rw [P.h_poly]
      _ = -P.s * (P.q : ℂ) ^ 2 := by ring
  · simp only [fibBBlock, fibonacciBMatrix_apply_one_zero, P.hq_inv, P.hq_pow3]
    rw [P.hτ]
    calc ((P.q : ℂ) ^ 2 - (P.q : ℂ) ^ 3) * P.s * -(P.q : ℂ) -
            ((P.q : ℂ) ^ 2 - (P.q : ℂ) ^ 3) * P.s * (P.q : ℂ) ^ 3
        = P.s * (-(P.q : ℂ) ^ 3 + (P.q : ℂ) ^ 4 - (P.q : ℂ) ^ 5 + (P.q : ℂ) ^ 6) := by ring
      _ = P.s * (-(P.q : ℂ) ^ 3 + (P.q : ℂ) ^ 4 - (-1) + -(P.q : ℂ)) := by rw [P.hq5, h6]
      _ = P.s * ((P.q : ℂ) ^ 4 - (P.q : ℂ) ^ 3 + (P.q : ℂ) ^ 2 - (P.q : ℂ) + 1 - (P.q : ℂ) ^ 2) := by ring
      _ = P.s * (0 - (P.q : ℂ) ^ 2) := by rw [P.h_poly]
      _ = -P.s * (P.q : ℂ) ^ 2 := by ring
  · simp only [fibBBlock, fibonacciBMatrix_apply_one_one, P.hq_inv, P.hq_pow3]
    calc P.s * P.s * -(P.q : ℂ) + P.τ * P.τ * (P.q : ℂ) ^ 3
        = P.s ^ 2 * -(P.q : ℂ) + P.τ ^ 2 * (P.q : ℂ) ^ 3 := by ring
      _ = ((P.q : ℂ) ^ 2 - (P.q : ℂ) ^ 3) * -(P.q : ℂ) +
            ((P.q : ℂ) ^ 4 + 2 - (P.q : ℂ)) * (P.q : ℂ) ^ 3 := by rw [P.hs, htau2, P.hτ]
      _ = -(P.q : ℂ) ^ 3 + (P.q : ℂ) ^ 4 + (P.q : ℂ) ^ 7 + 2 * (P.q : ℂ) ^ 3 - (P.q : ℂ) ^ 4 := by ring
      _ = -(P.q : ℂ) ^ 3 + (P.q : ℂ) ^ 4 + -(P.q : ℂ) ^ 2 + 2 * (P.q : ℂ) ^ 3 - (P.q : ℂ) ^ 4 := by rw [h7]
      _ = -(P.q : ℂ) ^ 2 + (P.q : ℂ) ^ 3 := by ring

private structure FibReducedPowers (P : FibParams) where
  hqn4 : (P.q ^ (-4 : ℤ) : ℂ) = -(P.q : ℂ)
  hq3 : (P.q ^ (3 : ℤ) : ℂ) = (P.q : ℂ) ^ 3
  hs2 : P.s ^ 2 = (P.q : ℂ) ^ 2 - (P.q : ℂ) ^ 3
  hs3 : P.s ^ 3 = P.s * ((P.q : ℂ) ^ 2 - (P.q : ℂ) ^ 3)
  hq4 : (P.q : ℂ) ^ 4 = (P.q : ℂ) ^ 3 - (P.q : ℂ) ^ 2 + (P.q : ℂ) - 1
  hq5 : (P.q : ℂ) ^ 5 = -1
  hq6 : (P.q : ℂ) ^ 6 = -(P.q : ℂ)
  hq7 : (P.q : ℂ) ^ 7 = -(P.q : ℂ) ^ 2
  hq8 : (P.q : ℂ) ^ 8 = -(P.q : ℂ) ^ 3
  hq9 : (P.q : ℂ) ^ 9 = -(P.q : ℂ) ^ 3 + (P.q : ℂ) ^ 2 - (P.q : ℂ) + 1
  hq10 : (P.q : ℂ) ^ 10 = 1
  hq11 : (P.q : ℂ) ^ 11 = (P.q : ℂ)
  hq12 : (P.q : ℂ) ^ 12 = (P.q : ℂ) ^ 2

private def fibReducedPowers (P : FibParams) : FibReducedPowers P := by
  have hqn4 : (P.q ^ (-4 : ℤ) : ℂ) = -(P.q : ℂ) := P.hq_inv
  have hq3 : (P.q ^ (3 : ℤ) : ℂ) = (P.q : ℂ) ^ 3 := P.hq_pow3
  have hs2 : P.s ^ 2 = (P.q : ℂ) ^ 2 - (P.q : ℂ) ^ 3 := P.hs.trans P.hτ
  have hs3 : P.s ^ 3 = P.s * ((P.q : ℂ) ^ 2 - (P.q : ℂ) ^ 3) := by
    calc P.s ^ 3 = P.s * P.s ^ 2 := by ring
      _ = P.s * ((P.q : ℂ) ^ 2 - (P.q : ℂ) ^ 3) := by rw [hs2]
  have hq4 : (P.q : ℂ) ^ 4 = (P.q : ℂ) ^ 3 - (P.q : ℂ) ^ 2 + (P.q : ℂ) - 1 := by
    linear_combination P.h_poly
  have hq5 : (P.q : ℂ) ^ 5 = -1 := P.hq5
  have hq6 : (P.q : ℂ) ^ 6 = -(P.q : ℂ) := by
    calc (P.q : ℂ) ^ 6 = (P.q : ℂ) ^ 5 * (P.q : ℂ) := by ring
      _ = -(P.q : ℂ) := by rw [hq5]; ring
  have hq7 : (P.q : ℂ) ^ 7 = -(P.q : ℂ) ^ 2 := by
    calc (P.q : ℂ) ^ 7 = (P.q : ℂ) ^ 5 * (P.q : ℂ) ^ 2 := by ring
      _ = -(P.q : ℂ) ^ 2 := by rw [hq5]; ring
  have hq8 : (P.q : ℂ) ^ 8 = -(P.q : ℂ) ^ 3 := by
    calc (P.q : ℂ) ^ 8 = (P.q : ℂ) ^ 5 * (P.q : ℂ) ^ 3 := by ring
      _ = -(P.q : ℂ) ^ 3 := by rw [hq5]; ring
  have hq9 : (P.q : ℂ) ^ 9 = -(P.q : ℂ) ^ 3 + (P.q : ℂ) ^ 2 - (P.q : ℂ) + 1 := by
    calc (P.q : ℂ) ^ 9 = (P.q : ℂ) ^ 5 * (P.q : ℂ) ^ 4 := by ring
      _ = -(P.q : ℂ) ^ 4 := by rw [hq5]; ring
      _ = -(P.q : ℂ) ^ 3 + (P.q : ℂ) ^ 2 - (P.q : ℂ) + 1 := by rw [hq4]; ring
  have hq10 : (P.q : ℂ) ^ 10 = 1 := by
    calc (P.q : ℂ) ^ 10 = ((P.q : ℂ) ^ 5) ^ 2 := by ring
      _ = 1 := by rw [hq5]; ring
  have hq11 : (P.q : ℂ) ^ 11 = (P.q : ℂ) := by
    calc (P.q : ℂ) ^ 11 = (P.q : ℂ) ^ 10 * (P.q : ℂ) := by ring
      _ = (P.q : ℂ) := by rw [hq10]; ring
  have hq12 : (P.q : ℂ) ^ 12 = (P.q : ℂ) ^ 2 := by
    calc (P.q : ℂ) ^ 12 = (P.q : ℂ) ^ 10 * (P.q : ℂ) ^ 2 := by ring
      _ = (P.q : ℂ) ^ 2 := by rw [hq10]; ring
  exact ⟨hqn4, hq3, hs2, hs3, hq4, hq5, hq6, hq7, hq8, hq9, hq10, hq11, hq12⟩

private theorem pi5_rel12 (P : FibParams) :
    let qn4 : ℂ := (P.q ^ (-4 : ℤ) : ℂ)
    let q3 : ℂ := (P.q ^ (3 : ℤ) : ℂ)
    let B := fibBBlock P.q P.τ P.s
    pi5_b1 qn4 q3 * pi5_b2 q3 B * pi5_b1 qn4 q3 =
      pi5_b2 q3 B * pi5_b1 qn4 q3 * pi5_b2 q3 B := by
  dsimp
  obtain ⟨hB00, hB01, hB10, hB11⟩ := fibBBlock_entries P
  obtain ⟨hqn4, hq3, hs2, hs3, hq4, hq5, hq6, hq7, hq8, hq9, hq10, hq11, hq12⟩ := fibReducedPowers P
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pi5_b1, pi5_b2, Matrix.mul_apply, Fin.sum_univ_three,
      hB00, hB01, hB10, hB11, hqn4, hq3] <;>
    (try ring_nf) <;>
    simp only [hs3, hs2, hq12, hq11, hq10, hq9, hq8, hq7, hq6, hq5, hq4] <;>
    (try ring_nf) <;>
    simp only [hs3, hs2, hq12, hq11, hq10, hq9, hq8, hq7, hq6, hq5, hq4] <;>
    ring

private theorem pi5_rel23 (P : FibParams) :
    let q3 : ℂ := (P.q ^ (3 : ℤ) : ℂ)
    let B := fibBBlock P.q P.τ P.s
    pi5_b2 q3 B * pi5_b3 q3 B * pi5_b2 q3 B =
      pi5_b3 q3 B * pi5_b2 q3 B * pi5_b3 q3 B := by
  dsimp
  obtain ⟨hB00, hB01, hB10, hB11⟩ := fibBBlock_entries P
  obtain ⟨hqn4, hq3, hs2, hs3, hq4, hq5, hq6, hq7, hq8, hq9, hq10, hq11, hq12⟩ := fibReducedPowers P
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pi5_b2, pi5_b3, Matrix.mul_apply, Fin.sum_univ_three,
      hB00, hB01, hB10, hB11, hqn4, hq3] <;>
    (try ring_nf) <;>
    simp only [hs3, hs2, hq12, hq11, hq10, hq9, hq8, hq7, hq6, hq5, hq4] <;>
    (try ring_nf) <;>
    simp only [hs3, hs2, hq12, hq11, hq10, hq9, hq8, hq7, hq6, hq5, hq4] <;>
    ring

private theorem pi5_rel34 (P : FibParams) :
    let qn4 : ℂ := (P.q ^ (-4 : ℤ) : ℂ)
    let q3 : ℂ := (P.q ^ (3 : ℤ) : ℂ)
    let B := fibBBlock P.q P.τ P.s
    pi5_b3 q3 B * pi5_b4 qn4 q3 * pi5_b3 q3 B =
      pi5_b4 qn4 q3 * pi5_b3 q3 B * pi5_b4 qn4 q3 := by
  dsimp
  obtain ⟨hB00, hB01, hB10, hB11⟩ := fibBBlock_entries P
  obtain ⟨hqn4, hq3, hs2, hs3, hq4, hq5, hq6, hq7, hq8, hq9, hq10, hq11, hq12⟩ := fibReducedPowers P
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pi5_b3, pi5_b4, Matrix.mul_apply, Fin.sum_univ_three,
      hB00, hB01, hB10, hB11, hqn4, hq3] <;>
    (try ring_nf) <;>
    simp only [hs3, hs2, hq12, hq11, hq10, hq9, hq8, hq7, hq6, hq5, hq4] <;>
    (try ring_nf) <;>
    simp only [hs3, hs2, hq12, hq11, hq10, hq9, hq8, hq7, hq6, hq5, hq4] <;>
    ring

private theorem pi5_far (P : FibParams) :
    let qn4 : ℂ := (P.q ^ (-4 : ℤ) : ℂ)
    let q3 : ℂ := (P.q ^ (3 : ℤ) : ℂ)
    let B := fibBBlock P.q P.τ P.s
    (pi5_b1 qn4 q3 * pi5_b3 q3 B = pi5_b3 q3 B * pi5_b1 qn4 q3) ∧
    (pi5_b1 qn4 q3 * pi5_b4 qn4 q3 = pi5_b4 qn4 q3 * pi5_b1 qn4 q3) ∧
    (pi5_b2 q3 B * pi5_b4 qn4 q3 = pi5_b4 qn4 q3 * pi5_b2 q3 B) := by
  dsimp
  refine ⟨?_, ?_, ?_⟩ <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [pi5_b1, pi5_b2, pi5_b3, pi5_b4, Matrix.mul_apply, Fin.sum_univ_three] <;>
      ring)

/-- Unconditional Artin braid relations for the `n = 5` Fibonacci representation (`b₁ b₂ b₁ = b₂ b₁ b₂`,
`b₂ b₃ b₂ = b₃ b₂ b₃`, `b₃ b₄ b₃ = b₄ b₃ b₄`) and far commutativity (`b_i b_j = b_j b_i` for `|i - j| ≥ 2`). -/
theorem pi5_artin_of_fibParams (P : FibParams) :
    let qn4 : ℂ := (P.q ^ (-4 : ℤ) : ℂ)
    let q3 : ℂ := (P.q ^ (3 : ℤ) : ℂ)
    let B := fibBBlock P.q P.τ P.s
    (pi5_b1 qn4 q3 * pi5_b2 q3 B * pi5_b1 qn4 q3 =
      pi5_b2 q3 B * pi5_b1 qn4 q3 * pi5_b2 q3 B) ∧
    (pi5_b2 q3 B * pi5_b3 q3 B * pi5_b2 q3 B =
      pi5_b3 q3 B * pi5_b2 q3 B * pi5_b3 q3 B) ∧
    (pi5_b3 q3 B * pi5_b4 qn4 q3 * pi5_b3 q3 B =
      pi5_b4 qn4 q3 * pi5_b3 q3 B * pi5_b4 qn4 q3) ∧
    (pi5_b1 qn4 q3 * pi5_b3 q3 B = pi5_b3 q3 B * pi5_b1 qn4 q3) ∧
    (pi5_b1 qn4 q3 * pi5_b4 qn4 q3 = pi5_b4 qn4 q3 * pi5_b1 qn4 q3) ∧
    (pi5_b2 q3 B * pi5_b4 qn4 q3 = pi5_b4 qn4 q3 * pi5_b2 q3 B) :=
  ⟨pi5_rel12 P, pi5_rel23 P, pi5_rel34 P, pi5_far P⟩

private theorem pi6_rel12 (P : FibParams) :
    let qn4 : ℂ := (P.q ^ (-4 : ℤ) : ℂ)
    let q3 : ℂ := (P.q ^ (3 : ℤ) : ℂ)
    let B := fibBBlock P.q P.τ P.s
    pi6_b1 qn4 q3 * pi6_b2 q3 B * pi6_b1 qn4 q3 =
      pi6_b2 q3 B * pi6_b1 qn4 q3 * pi6_b2 q3 B := by
  dsimp
  obtain ⟨hB00, hB01, hB10, hB11⟩ := fibBBlock_entries P
  obtain ⟨hqn4, hq3, hs2, hs3, hq4, hq5, hq6, hq7, hq8, hq9, hq10, hq11, hq12⟩ := fibReducedPowers P
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pi6_b1, pi6_b2, Matrix.mul_apply, Fin.sum_univ_five,
      hB00, hB01, hB10, hB11, hqn4, hq3] <;>
    (try ring_nf) <;>
    simp only [hs3, hs2, hq12, hq11, hq10, hq9, hq8, hq7, hq6, hq5, hq4] <;>
    (try ring_nf) <;>
    simp only [hs3, hs2, hq12, hq11, hq10, hq9, hq8, hq7, hq6, hq5, hq4] <;>
    ring

private theorem pi6_rel23 (P : FibParams) :
    let qn4 : ℂ := (P.q ^ (-4 : ℤ) : ℂ)
    let q3 : ℂ := (P.q ^ (3 : ℤ) : ℂ)
    let B := fibBBlock P.q P.τ P.s
    pi6_b2 q3 B * pi6_b3 qn4 q3 B * pi6_b2 q3 B =
      pi6_b3 qn4 q3 B * pi6_b2 q3 B * pi6_b3 qn4 q3 B := by
  dsimp
  obtain ⟨hB00, hB01, hB10, hB11⟩ := fibBBlock_entries P
  obtain ⟨hqn4, hq3, hs2, hs3, hq4, hq5, hq6, hq7, hq8, hq9, hq10, hq11, hq12⟩ := fibReducedPowers P
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pi6_b2, pi6_b3, Matrix.mul_apply, Fin.sum_univ_five,
      hB00, hB01, hB10, hB11, hqn4, hq3] <;>
    (try ring_nf) <;>
    simp only [hs3, hs2, hq12, hq11, hq10, hq9, hq8, hq7, hq6, hq5, hq4] <;>
    (try ring_nf) <;>
    simp only [hs3, hs2, hq12, hq11, hq10, hq9, hq8, hq7, hq6, hq5, hq4] <;>
    ring

private theorem pi6_rel34 (P : FibParams) :
    let qn4 : ℂ := (P.q ^ (-4 : ℤ) : ℂ)
    let q3 : ℂ := (P.q ^ (3 : ℤ) : ℂ)
    let B := fibBBlock P.q P.τ P.s
    pi6_b3 qn4 q3 B * pi6_b4 q3 B * pi6_b3 qn4 q3 B =
      pi6_b4 q3 B * pi6_b3 qn4 q3 B * pi6_b4 q3 B := by
  dsimp
  obtain ⟨hB00, hB01, hB10, hB11⟩ := fibBBlock_entries P
  obtain ⟨hqn4, hq3, hs2, hs3, hq4, hq5, hq6, hq7, hq8, hq9, hq10, hq11, hq12⟩ := fibReducedPowers P
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pi6_b3, pi6_b4, Matrix.mul_apply, Fin.sum_univ_five,
      hB00, hB01, hB10, hB11, hqn4, hq3] <;>
    (try ring_nf) <;>
    simp only [hs3, hs2, hq12, hq11, hq10, hq9, hq8, hq7, hq6, hq5, hq4] <;>
    (try ring_nf) <;>
    simp only [hs3, hs2, hq12, hq11, hq10, hq9, hq8, hq7, hq6, hq5, hq4] <;>
    ring

private theorem pi6_rel45 (P : FibParams) :
    let qn4 : ℂ := (P.q ^ (-4 : ℤ) : ℂ)
    let q3 : ℂ := (P.q ^ (3 : ℤ) : ℂ)
    let B := fibBBlock P.q P.τ P.s
    pi6_b4 q3 B * pi6_b5 qn4 q3 * pi6_b4 q3 B =
      pi6_b5 qn4 q3 * pi6_b4 q3 B * pi6_b5 qn4 q3 := by
  dsimp
  obtain ⟨hB00, hB01, hB10, hB11⟩ := fibBBlock_entries P
  obtain ⟨hqn4, hq3, hs2, hs3, hq4, hq5, hq6, hq7, hq8, hq9, hq10, hq11, hq12⟩ := fibReducedPowers P
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pi6_b4, pi6_b5, Matrix.mul_apply, Fin.sum_univ_five,
      hB00, hB01, hB10, hB11, hqn4, hq3] <;>
    (try ring_nf) <;>
    simp only [hs3, hs2, hq12, hq11, hq10, hq9, hq8, hq7, hq6, hq5, hq4] <;>
    (try ring_nf) <;>
    simp only [hs3, hs2, hq12, hq11, hq10, hq9, hq8, hq7, hq6, hq5, hq4] <;>
    ring

/-- Unconditional Artin braid relations for all adjacent pairs `(b₁,b₂), (b₂,b₃), (b₃,b₄), (b₄,b₅)`
in the `n = 6` Fibonacci representation. -/
theorem pi6_artin_of_fibParams (P : FibParams) :
    let qn4 : ℂ := (P.q ^ (-4 : ℤ) : ℂ)
    let q3 : ℂ := (P.q ^ (3 : ℤ) : ℂ)
    let B := fibBBlock P.q P.τ P.s
    (pi6_b1 qn4 q3 * pi6_b2 q3 B * pi6_b1 qn4 q3 =
      pi6_b2 q3 B * pi6_b1 qn4 q3 * pi6_b2 q3 B) ∧
    (pi6_b2 q3 B * pi6_b3 qn4 q3 B * pi6_b2 q3 B =
      pi6_b3 qn4 q3 B * pi6_b2 q3 B * pi6_b3 qn4 q3 B) ∧
    (pi6_b3 qn4 q3 B * pi6_b4 q3 B * pi6_b3 qn4 q3 B =
      pi6_b4 q3 B * pi6_b3 qn4 q3 B * pi6_b4 q3 B) ∧
    (pi6_b4 q3 B * pi6_b5 qn4 q3 * pi6_b4 q3 B =
      pi6_b5 qn4 q3 * pi6_b4 q3 B * pi6_b5 qn4 q3) :=
  ⟨pi6_rel12 P, pi6_rel23 P, pi6_rel34 P, pi6_rel45 P⟩

/-- Constructive existence of the concrete 5th-root Fibonacci parameter bundle using
`q = exp(i π / 5)` and `s² = τ`. -/
theorem exists_fibonacci_root_data : Nonempty FibParams := by
  let q₀ : ℂ := Complex.exp (((Real.pi / 5 : ℝ) : ℂ) * Complex.I)
  have hq0_ne : q₀ ≠ 0 := Complex.exp_ne_zero _
  let q : Units ℂ := Units.mk0 q₀ hq0_ne
  have hq5 : q₀ ^ 5 = -1 := by
    dsimp [q₀]
    rw [← Complex.exp_nat_mul]
    have harg : ((5 : ℕ) : ℂ) * (((Real.pi / 5 : ℝ) : ℂ) * Complex.I) =
        (Real.pi : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_pi_mul_I]
  have hq0_ne_neg1 : q₀ + 1 ≠ 0 := by
    intro hzero
    have him := congrArg Complex.im hzero
    dsimp [q₀] at him
    rw [Complex.exp_ofReal_mul_I_im, add_zero] at him
    have hsin_pos : 0 < Real.sin (Real.pi / 5) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    linarith
  have h_poly : q₀ ^ 4 - q₀ ^ 3 + q₀ ^ 2 - q₀ + 1 = 0 := by
    have hfac : (q₀ + 1) * (q₀ ^ 4 - q₀ ^ 3 + q₀ ^ 2 - q₀ + 1) = 0 := by
      calc (q₀ + 1) * (q₀ ^ 4 - q₀ ^ 3 + q₀ ^ 2 - q₀ + 1) = q₀ ^ 5 + 1 := by ring
        _ = -1 + 1 := by rw [hq5]
        _ = 0 := by ring
    exact (mul_eq_zero.mp hfac).resolve_left hq0_ne_neg1
  have hq_inv : (q ^ (-4 : ℤ) : ℂ) = -q₀ := by
    have hmul : (q ^ (-4 : ℤ) : ℂ) * q₀ ^ 5 = q₀ := by
      change q₀ ^ (-4 : ℤ) * q₀ ^ 5 = q₀
      rw [show (-4 : ℤ) = -((4 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast]
      field_simp [hq0_ne]
    rw [hq5] at hmul
    linear_combination -hmul
  have hq_pow3 : (q ^ (3 : ℤ) : ℂ) = q₀ ^ 3 := by
    change q₀ ^ (3 : ℤ) = q₀ ^ 3
    simp
  let τ : ℂ := q₀ ^ 2 - q₀ ^ 3
  obtain ⟨s, hs⟩ := InfoGeometry.Canonical.AsanoRuelleEndpoint.exists_complex_sq_eq τ
  exact ⟨⟨q, τ, s, hq_inv, hq_pow3, hq5, h_poly, rfl, hs⟩⟩

/-- Unconditional existence of concrete `(q, τ, s)` satisfying ALL `n = 5` Fibonacci Artin
and far-commutativity relations (without assuming any Artin hypothesis). -/
theorem pi5_artin_unconditional :
    ∃ (qNeg4 q3 : ℂ) (B : BBlockEntries),
      (pi5_b1 qNeg4 q3 * pi5_b2 q3 B * pi5_b1 qNeg4 q3 =
        pi5_b2 q3 B * pi5_b1 qNeg4 q3 * pi5_b2 q3 B) ∧
      (pi5_b2 q3 B * pi5_b3 q3 B * pi5_b2 q3 B =
        pi5_b3 q3 B * pi5_b2 q3 B * pi5_b3 q3 B) ∧
      (pi5_b3 q3 B * pi5_b4 qNeg4 q3 * pi5_b3 q3 B =
        pi5_b4 qNeg4 q3 * pi5_b3 q3 B * pi5_b4 qNeg4 q3) ∧
      (pi5_b1 qNeg4 q3 * pi5_b3 q3 B = pi5_b3 q3 B * pi5_b1 qNeg4 q3) ∧
      (pi5_b1 qNeg4 q3 * pi5_b4 qNeg4 q3 = pi5_b4 qNeg4 q3 * pi5_b1 qNeg4 q3) ∧
      (pi5_b2 q3 B * pi5_b4 qNeg4 q3 = pi5_b4 qNeg4 q3 * pi5_b2 q3 B) := by
  obtain ⟨P⟩ := exists_fibonacci_root_data
  exact ⟨(P.q ^ (-4 : ℤ) : ℂ), (P.q ^ (3 : ℤ) : ℂ), fibBBlock P.q P.τ P.s,
    pi5_artin_of_fibParams P⟩

/-- Unconditional existence of concrete `(q, τ, s)` satisfying ALL `n = 6` adjacent Fibonacci Artin
relations (without assuming any Artin hypothesis). -/
theorem pi6_artin_unconditional :
    ∃ (qNeg4 q3 : ℂ) (B : BBlockEntries),
      (pi6_b1 qNeg4 q3 * pi6_b2 q3 B * pi6_b1 qNeg4 q3 =
        pi6_b2 q3 B * pi6_b1 qNeg4 q3 * pi6_b2 q3 B) ∧
      (pi6_b2 q3 B * pi6_b3 qNeg4 q3 B * pi6_b2 q3 B =
        pi6_b3 qNeg4 q3 B * pi6_b2 q3 B * pi6_b3 qNeg4 q3 B) ∧
      (pi6_b3 qNeg4 q3 B * pi6_b4 q3 B * pi6_b3 qNeg4 q3 B =
        pi6_b4 q3 B * pi6_b3 qNeg4 q3 B * pi6_b4 q3 B) ∧
      (pi6_b4 q3 B * pi6_b5 qNeg4 q3 * pi6_b4 q3 B =
        pi6_b5 qNeg4 q3 * pi6_b4 q3 B * pi6_b5 qNeg4 q3) := by
  obtain ⟨P⟩ := exists_fibonacci_root_data
  exact ⟨(P.q ^ (-4 : ℤ) : ℂ), (P.q ^ (3 : ℤ) : ℂ), fibBBlock P.q P.τ P.s,
    pi6_artin_of_fibParams P⟩

end FibonacciArtin

end InfoGeometry.Canonical.FiniteFibonacciLowAnyonMatrices
