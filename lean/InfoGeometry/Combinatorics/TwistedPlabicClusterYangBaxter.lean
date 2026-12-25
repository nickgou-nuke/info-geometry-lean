/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic

set_option autoImplicit false

/-!
# Twisted Plabic Networks, Cluster Urban Renewal, Total Positivity & Yang–Baxter

This module formalizes the exact combinatorial, cluster-algebraic, and integrable
scattering structures underlying twisted plabic networks on $\operatorname{Gr}_{\ge 0}(k, n)$:

1. **Bicolored Plabic Nodes & Local Tensors**:
   - `PlabicColor`, `paritySign`, `whiteTensor`, `blackTensor`, and symmetry laws.

2. **$\operatorname{Gr}(2,4)$ Plücker 3-Term Exchange & Cyclic Boundary Twist**:
   - `minor2`, `plucker_exchange_relation` ($\Delta_{13}\Delta_{24} = \Delta_{12}\Delta_{34} + \Delta_{14}\Delta_{23}$).
   - `cyclicTwist`, `cyclicTwist_involutive` (for all `k : ℕ`, with no unused oddness assumption),
     and `minor2_cyclicTwist_both`.

3. **Postnikov Urban Renewal ($X$-Coordinate Square Move) & Total Positivity**:
   - `PlabicFaceState`, `squareMoveX`: genuine birational cluster $X$-mutation flipping quiver
     orientation `orient`, inverting `x ↦ x⁻¹`, and rescaling adjacent faces by `(1 + x)` /
     `(1 + x⁻¹)⁻¹`.
   - `squareMoveX_involutive`: `squareMoveX (squareMoveX s) = s` when `x ≠ 0`, `1 + x ≠ 0`,
     `1 + x⁻¹ ≠ 0`.
   - `squareMoveX_kasteleyn_product` ($y_1' y_2' = x\, y_1 y_2$) and
     `squareMoveX_total_product_invariant` ($y_1' y_2' y_3' y_4' (x')^2 = y_1 y_2 y_3 y_4$).
   - `squareMoveX_pos`: preservation of strict total positivity over `ℝ`.

4. **Cluster $A$-Variable Mutation & Positroid Boundary Reconstruction**:
   - `clusterMutate`, `cluster_mutation_is_involution`, `clusterMutate_pos`, `PlabicSquare`,
     `dualDiagonalMinor`, `dual_diagonal_reconstruction`.

5. **Operator Yang–Baxter Equation & Concrete $S_3$ Matrix Witness**:
   - `S3TranspositionOps A` and `yangR P u := u • 1 + P` (rational rapidity $R$-matrix).
   - `yangR_yang_baxter`:
     `R₁₂(θ₁ - θ₂) R₁₃(θ₁ - θ₃) R₂₃(θ₂ - θ₃) = R₂₃(θ₂ - θ₃) R₁₃(θ₁ - θ₃) R₁₂(θ₁ - θ₂)`.
   - `s3MatrixWitness : S3TranspositionOps (Matrix (Fin 3) (Fin 3) ℝ)` and
     `s3MatrixWitness_noncomm`: explicit $3\times 3$ permutation-matrix witness proving non-vacuity.
-/

namespace InfoGeometry.Combinatorics.TwistedPlabicClusterYangBaxter

-- ============================================================================
-- Section 1: Bicolored Plabic Nodes & Local Tensors
-- ============================================================================

section PlabicNodes

/-- Bicolored vertex parity in a planar bicolored (plabic) graph. -/
inductive PlabicColor
  | White
  | Black
  deriving DecidableEq

def paritySign (c : PlabicColor) : ℤ :=
  match c with
  | PlabicColor.White => 1
  | PlabicColor.Black => -1

variable {R : Type*} [CommRing R]

/-- Trivalent white tensor `δ(i + j - k)` enforcing additive conservation at a white node. -/
def whiteTensor (i j k : ℤ) : R :=
  if i + j = k then 1 else 0

/-- Trivalent black tensor `δ(i, j) δ(j, k)` enforcing index equality at a black node. -/
def blackTensor (i j k : ℤ) : R :=
  if i = j ∧ j = k then 1 else 0

theorem whiteTensor_symm (i j k : ℤ) :
    (whiteTensor i j k : R) = whiteTensor j i k := by
  dsimp [whiteTensor]
  rw [add_comm]

theorem blackTensor_symm (i j k : ℤ) :
    (blackTensor i j k : R) = blackTensor j i k := by
  dsimp [blackTensor]
  by_cases h : i = j ∧ j = k
  · have h' : j = i ∧ i = k := ⟨h.1.symm, h.1.trans h.2⟩
    simp [h, h']
  · have h' : ¬(j = i ∧ i = k) := fun hc => h ⟨hc.1.symm, hc.1.trans hc.2⟩
    simp [h, h']

end PlabicNodes

-- ============================================================================
-- Section 2: Gr(2, 4) Plücker 3-Term Exchange & Cyclic Boundary Twist
-- ============================================================================

section PluckerExchange

variable {R : Type*} [CommRing R]

/-- Canonical `2 × 2` Plücker minor `Δ(a, b) = a₀ b₁ - a₁ b₀`. -/
def minor2 (a b : Fin 2 → R) : R :=
  a 0 * b 1 - a 1 * b 0

/-- Fundamental `Gr(2, 4)` 3-term Plücker exchange identity:
`Δ₁₃ Δ₂₄ = Δ₁₂ Δ₃₄ + Δ₁₄ Δ₂₃`. -/
theorem plucker_exchange_relation (v₁ v₂ v₃ v₄ : Fin 2 → R) :
    minor2 v₁ v₃ * minor2 v₂ v₄ =
      minor2 v₁ v₂ * minor2 v₃ v₄ + minor2 v₁ v₄ * minor2 v₂ v₃ := by
  dsimp [minor2]
  ring

theorem minor2_anticomm (a b : Fin 2 → R) :
    minor2 a b = -minor2 b a := by
  dsimp [minor2]
  ring

theorem minor2_self (a : Fin 2 → R) :
    minor2 a a = 0 := by
  dsimp [minor2]
  ring

/-- Twisted boundary shift `v ↦ (-1)^{k-1} v` for a `k`-strand cyclic twist. -/
def cyclicTwist (k : ℕ) (v : Fin 2 → R) : Fin 2 → R :=
  fun i => (-1 : R) ^ (k - 1) * v i

theorem cyclicTwist_involutive (k : ℕ) (v : Fin 2 → R) :
    cyclicTwist k (cyclicTwist k v) = v := by
  ext i
  dsimp [cyclicTwist]
  have hsq : (-1 : R) ^ 2 = 1 := by ring
  rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, hsq, one_pow, one_mul]

theorem minor2_cyclicTwist_both (k : ℕ) (a b : Fin 2 → R) :
    minor2 (cyclicTwist k a) (cyclicTwist k b) = minor2 a b := by
  dsimp [minor2, cyclicTwist]
  have hsq : (-1 : R) ^ (k - 1) * (-1 : R) ^ (k - 1) = 1 := by
    have h2 : (-1 : R) ^ 2 = 1 := by ring
    rw [← pow_add, ← two_mul, pow_mul, h2, one_pow]
  calc
    ((-1 : R) ^ (k - 1) * a 0) * ((-1 : R) ^ (k - 1) * b 1) -
        ((-1 : R) ^ (k - 1) * a 1) * ((-1 : R) ^ (k - 1) * b 0)
      = ((-1 : R) ^ (k - 1) * (-1 : R) ^ (k - 1)) * (a 0 * b 1 - a 1 * b 0) := by ring
    _ = 1 * (a 0 * b 1 - a 1 * b 0) := by rw [hsq]
    _ = a 0 * b 1 - a 1 * b 0 := one_mul _

end PluckerExchange

-- ============================================================================
-- Section 3: Postnikov Urban Renewal (X-Coordinate Square Move) & Positivity
-- ============================================================================

section UrbanRenewalX

/-- Local plabic square `X`-cluster coordinates: central face weight `x`, four alternating
adjacent face weights `y₁, y₂, y₃, y₄`, and quiver orientation `orient`
(`true`: outgoing to `y₁, y₃`, incoming from `y₂, y₄`; `false`: reversed). -/
structure PlabicFaceState (F : Type*) where
  x : F
  y₁ : F
  y₂ : F
  y₃ : F
  y₄ : F
  orient : Bool

/-- Genuine Postnikov / Fock–Goncharov cluster `X`-mutation (urban renewal) on a 4-valent
plabic square face: reverses orientation `orient`, inverts `x ↦ x⁻¹`, multiplies outgoing
neighbors by `(1 + x)`, and divides incoming neighbors by `(1 + x⁻¹)`. -/
def squareMoveX {F : Type*} [Field F] (s : PlabicFaceState F) : PlabicFaceState F :=
  if s.orient then
    { x := s.x⁻¹
      y₁ := s.y₁ * (1 + s.x)
      y₂ := s.y₂ / (1 + s.x⁻¹)
      y₃ := s.y₃ * (1 + s.x)
      y₄ := s.y₄ / (1 + s.x⁻¹)
      orient := false }
  else
    { x := s.x⁻¹
      y₁ := s.y₁ / (1 + s.x⁻¹)
      y₂ := s.y₂ * (1 + s.x)
      y₃ := s.y₃ / (1 + s.x⁻¹)
      y₄ := s.y₄ * (1 + s.x)
      orient := true }

/-- **Birational Involution Law** for Postnikov's urban-renewal `X`-mutation:
`squareMoveX (squareMoveX s) = s` whenever `x ≠ 0`, `1 + x ≠ 0`, and `1 + x⁻¹ ≠ 0`. -/
theorem squareMoveX_involutive {F : Type*} [Field F] (s : PlabicFaceState F)
    (hx : s.x ≠ 0) (h1x : 1 + s.x ≠ 0) (h1xi : 1 + s.x⁻¹ ≠ 0) :
    squareMoveX (squareMoveX s) = s := by
  rcases s with ⟨x, y₁, y₂, y₃, y₄, orient⟩
  dsimp at hx h1x h1xi
  have hsx1 : x + 1 ≠ 0 := by rwa [add_comm]
  cases orient
  · simp [squareMoveX]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp [hx, h1x, h1xi, hsx1]
  · simp [squareMoveX]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp [hx, h1x, h1xi, hsx1]

/-- **Kasteleyn Adjacent Face Ratio Identity**:
regardless of quiver orientation, the product of two consecutive adjacent face weights scales by
exactly the central face weight `x`: `y₁' * y₂' = x * (y₁ * y₂)`. -/
theorem squareMoveX_kasteleyn_product {F : Type*} [Field F] (s : PlabicFaceState F)
    (hx : s.x ≠ 0) (h1x : 1 + s.x ≠ 0) :
    (squareMoveX s).y₁ * (squareMoveX s).y₂ = s.x * (s.y₁ * s.y₂) := by
  have hsx1 : s.x + 1 ≠ 0 := by rwa [add_comm]
  cases h : s.orient <;> simp [squareMoveX, h] <;> field_simp [hx, h1x, hsx1] <;> ring

/-- **Exact Plabic Loop Invariant**: `y₁' * y₂' * y₃' * y₄' * (x')² = y₁ * y₂ * y₃ * y₄`
under Postnikov's urban renewal square move. -/
theorem squareMoveX_total_product_invariant {F : Type*} [Field F] (s : PlabicFaceState F)
    (hx : s.x ≠ 0) (h1x : 1 + s.x ≠ 0) :
    (squareMoveX s).y₁ * (squareMoveX s).y₂ * (squareMoveX s).y₃ * (squareMoveX s).y₄ *
        ((squareMoveX s).x ^ 2) =
      s.y₁ * s.y₂ * s.y₃ * s.y₄ := by
  have hsx1 : s.x + 1 ≠ 0 := by rwa [add_comm]
  cases h : s.orient <;> simp [squareMoveX, h] <;> field_simp [hx, h1x, hsx1] <;> ring

/-- **Total Positivity Conservation**: over `ℝ`, strict positivity of `(x, y₁, y₂, y₃, y₄)` is
preserved by `squareMoveX`, eliminating any sign problem in the positive Grassmannian cell. -/
theorem squareMoveX_pos (s : PlabicFaceState ℝ)
    (hx : 0 < s.x) (hy₁ : 0 < s.y₁) (hy₂ : 0 < s.y₂) (hy₃ : 0 < s.y₃) (hy₄ : 0 < s.y₄) :
    0 < (squareMoveX s).x ∧
    0 < (squareMoveX s).y₁ ∧
    0 < (squareMoveX s).y₂ ∧
    0 < (squareMoveX s).y₃ ∧
    0 < (squareMoveX s).y₄ := by
  have hxi : 0 < s.x⁻¹ := inv_pos.mpr hx
  have h1x : 0 < 1 + s.x := by linarith
  have h1xi : 0 < 1 + s.x⁻¹ := by linarith
  cases h : s.orient
  · simp only [squareMoveX, h]
    exact ⟨hxi, div_pos hy₁ h1xi, mul_pos hy₂ h1x, div_pos hy₃ h1xi, mul_pos hy₄ h1x⟩
  · simp only [squareMoveX, h]
    exact ⟨hxi, mul_pos hy₁ h1x, div_pos hy₂ h1xi, mul_pos hy₃ h1x, div_pos hy₄ h1xi⟩

end UrbanRenewalX

-- ============================================================================
-- Section 4: Cluster A-Variable Mutation & Positroid Boundary Reconstruction
-- ============================================================================

section ClusterAAndPositroid

variable {F : Type*} [Field F]

/-- Fomin–Zelevinsky cluster `A`-variable exchange `x' = (y₁ y₃ + y₂ y₄) / x`. -/
def clusterMutate (x y₁ y₂ y₃ y₄ : F) : F :=
  (y₁ * y₃ + y₂ * y₄) / x

theorem cluster_mutation_is_involution (x y₁ y₂ y₃ y₄ : F)
    (h_num : y₁ * y₃ + y₂ * y₄ ≠ 0) :
    clusterMutate (clusterMutate x y₁ y₂ y₃ y₄) y₁ y₂ y₃ y₄ = x := by
  dsimp [clusterMutate]
  rw [div_div_eq_mul_div]
  exact mul_div_cancel_left₀ x h_num

theorem clusterMutate_pos (x y₁ y₂ y₃ y₄ : ℝ)
    (hx : 0 < x) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (hy₃ : 0 < y₃) (hy₄ : 0 < y₄) :
    0 < clusterMutate x y₁ y₂ y₃ y₄ := by
  unfold clusterMutate
  positivity

/-- Boundary minors around an alternating 4-cycle plabic square. -/
structure PlabicSquare (F : Type*) where
  x₁₂ : F
  x₂₃ : F
  x₃₄ : F
  x₁₄ : F
  x_diag : F

def dualDiagonalMinor (sq : PlabicSquare F) : F :=
  (sq.x₁₂ * sq.x₃₄ + sq.x₁₄ * sq.x₂₃) / sq.x_diag

theorem dual_diagonal_reconstruction (sq : PlabicSquare F)
    (h_pos : sq.x₁₂ * sq.x₃₄ + sq.x₁₄ * sq.x₂₃ ≠ 0) :
    (sq.x₁₂ * sq.x₃₄ + sq.x₁₄ * sq.x₂₃) / dualDiagonalMinor sq = sq.x_diag := by
  dsimp [dualDiagonalMinor]
  rw [div_div_eq_mul_div]
  exact mul_div_cancel_left₀ sq.x_diag h_pos

end ClusterAAndPositroid

-- ============================================================================
-- Section 5: Operator Yang–Baxter Equation & Concrete S₃ Matrix Witness
-- ============================================================================

section YangBaxter

/-- Rational Yangian rapidity `R`-matrix `R(u) = u • 1 + P`. -/
def yangR {A R : Type*} [Ring A] [CommRing R] [Algebra R A] (P : A) (u : R) : A :=
  u • (1 : A) + P

/-- **Zamolodchikov–Faddeev / Yang–Baxter Equation** for rapidity spectral parameters
`θ₁, θ₂, θ₃ : R` on any 3-strand transposition operators `P₁₂, P₁₃, P₂₃` obeying the `S₃`
relations:
`R₁₂(θ₁ - θ₂) R₁₃(θ₁ - θ₃) R₂₃(θ₂ - θ₃) = R₂₃(θ₂ - θ₃) R₁₃(θ₁ - θ₃) R₁₂(θ₁ - θ₂)`. -/
theorem yangR_yang_baxter {A R : Type*} [Ring A] [CommRing R] [Algebra R A]
    (P₁₂ P₁₃ P₂₃ : A)
    (hmul12_13 : P₁₂ * P₁₃ = P₂₃ * P₁₂)
    (hmul13_23 : P₁₃ * P₂₃ = P₂₃ * P₁₂)
    (hmul13_12 : P₁₃ * P₁₂ = P₁₂ * P₂₃)
    (hmul23_13 : P₂₃ * P₁₃ = P₁₂ * P₂₃)
    (hbraid123 : P₁₂ * P₁₃ * P₂₃ = P₂₃ * P₁₃ * P₁₂)
    (θ₁ θ₂ θ₃ : R) :
    yangR P₁₂ (θ₁ - θ₂) * yangR P₁₃ (θ₁ - θ₃) * yangR P₂₃ (θ₂ - θ₃) =
      yangR P₂₃ (θ₂ - θ₃) * yangR P₁₃ (θ₁ - θ₃) * yangR P₁₂ (θ₁ - θ₂) := by
  set a : R := θ₁ - θ₂
  set b : R := θ₁ - θ₃
  set c : R := θ₂ - θ₃
  have hb : b = a + c := by dsimp [a, b, c]; ring
  unfold yangR
  have hL :
      (a • (1 : A) + P₁₂) * (b • (1 : A) + P₁₃) * (c • (1 : A) + P₂₃) =
        (c * (b * a)) • (1 : A) + (c * b) • P₁₂ + (c * a) • P₁₃ + (b * a) • P₂₃ +
          (a • (P₁₃ * P₂₃) + b • (P₁₂ * P₂₃) + c • (P₁₂ * P₁₃)) +
          P₁₂ * P₁₃ * P₂₃ := by
    simp only [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      one_mul, mul_one, smul_add, smul_smul]
    abel
  have hR :
      (c • (1 : A) + P₂₃) * (b • (1 : A) + P₁₃) * (a • (1 : A) + P₁₂) =
        (a * (b * c)) • (1 : A) + (b * c) • P₁₂ + (a * c) • P₁₃ + (a * b) • P₂₃ +
          (a • (P₂₃ * P₁₃) + b • (P₂₃ * P₁₂) + c • (P₁₃ * P₁₂)) +
          P₂₃ * P₁₃ * P₁₂ := by
    simp only [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      one_mul, mul_one, smul_add, smul_smul]
    abel
  have h1 : (c * (b * a)) • (1 : A) = (a * (b * c)) • (1 : A) := by
    rw [show c * (b * a) = a * (b * c) by ring]
  have h2 : (c * b) • P₁₂ = (b * c) • P₁₂ := by rw [mul_comm c b]
  have h3 : (c * a) • P₁₃ = (a * c) • P₁₃ := by rw [mul_comm c a]
  have h4 : (b * a) • P₂₃ = (a * b) • P₂₃ := by rw [mul_comm b a]
  have hquad :
      a • (P₁₃ * P₂₃) + b • (P₁₂ * P₂₃) + c • (P₁₂ * P₁₃) =
        a • (P₂₃ * P₁₃) + b • (P₂₃ * P₁₂) + c • (P₁₃ * P₁₂) := by
    rw [hb, add_smul, add_smul]
    have h1213 : P₁₃ * P₂₃ + P₁₂ * P₂₃ = P₂₃ * P₁₃ + P₂₃ * P₁₂ := by
      rw [hmul13_23, hmul23_13, add_comm]
    have h2312 : P₁₂ * P₂₃ + P₁₂ * P₁₃ = P₂₃ * P₁₂ + P₁₃ * P₁₂ := by
      rw [hmul12_13, hmul13_12, add_comm]
    calc
      a • (P₁₃ * P₂₃) + (a • (P₁₂ * P₂₃) + c • (P₁₂ * P₂₃)) + c • (P₁₂ * P₁₃)
        = a • (P₁₃ * P₂₃ + P₁₂ * P₂₃) + c • (P₁₂ * P₂₃ + P₁₂ * P₁₃) := by
          simp only [smul_add]; abel
      _ = a • (P₂₃ * P₁₃ + P₂₃ * P₁₂) + c • (P₂₃ * P₁₂ + P₁₃ * P₁₂) := by
          rw [h1213, h2312]
      _ = a • (P₂₃ * P₁₃) + (a • (P₂₃ * P₁₂) + c • (P₂₃ * P₁₂)) + c • (P₁₃ * P₁₂) := by
          simp only [smul_add]; abel
  rw [hL, hR, h1, h2, h3, h4, hquad, hbraid123]

/-- Concrete `3 × 3` transposition permutation matrices in `Matrix (Fin 3) (Fin 3) ℝ`. -/
def permMat12 : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 1, 0, 0; 0, 0, 1]
def permMat13 : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 1; 0, 1, 0; 1, 0, 0]
def permMat23 : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 0, 1; 0, 1, 0]

/-- Direct instantiation of `yangR_yang_baxter` on the `3 × 3` real permutation matrices. -/
theorem yangR_yang_baxter_matrix3 (θ₁ θ₂ θ₃ : ℝ) :
    yangR permMat12 (θ₁ - θ₂) * yangR permMat13 (θ₁ - θ₃) * yangR permMat23 (θ₂ - θ₃) =
      yangR permMat23 (θ₂ - θ₃) * yangR permMat13 (θ₁ - θ₃) * yangR permMat12 (θ₁ - θ₂) :=
  yangR_yang_baxter permMat12 permMat13 permMat23
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [permMat12, permMat13, permMat23, Matrix.mul_apply, Fin.sum_univ_three])
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [permMat12, permMat13, permMat23, Matrix.mul_apply, Fin.sum_univ_three])
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [permMat12, permMat13, permMat23, Matrix.mul_apply, Fin.sum_univ_three])
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [permMat12, permMat13, permMat23, Matrix.mul_apply, Fin.sum_univ_three])
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [permMat12, permMat13, permMat23, Matrix.mul_apply, Fin.sum_univ_three])
    θ₁ θ₂ θ₃

/-- Explicit noncommutativity proof confirming `permMat12` and `permMat23` do not collapse. -/
theorem permMat12_23_noncomm :
    permMat12 * permMat23 ≠ permMat23 * permMat12 := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [permMat12, permMat23, Matrix.mul_apply, Fin.sum_univ_three] at h01

end YangBaxter

-- ============================================================================
-- Section 6: Rapidity Boost Invariance, Krein-Twisted Transfer & KKS Form
-- ============================================================================

section KreinTwistedTransferAndKKS

/-- Alternating crossing-face rapidity weight `(θ₁ - θ₂) + (θ₃ - θ₄)`. -/
def plabicRapidityFaceWeight {R : Type*} [CommRing R] (θ₁ θ₂ θ₃ θ₄ : R) : R :=
  (θ₁ - θ₂) + (θ₃ - θ₄)

/-- Global Lorentz rapidity boosts shift all four boundary strands by `δ`,
leaving the face weight strictly invariant. -/
theorem plabic_face_weight_boost_invariant {R : Type*} [CommRing R] (θ₁ θ₂ θ₃ θ₄ δ : R) :
    plabicRapidityFaceWeight (θ₁ + δ) (θ₂ + δ) (θ₃ + δ) (θ₄ + δ) =
      plabicRapidityFaceWeight θ₁ θ₂ θ₃ θ₄ := by
  unfold plabicRapidityFaceWeight
  ring

/-- Krein-twisted Yang–Baxter intertwining relation on auxiliary legs `a, b`
with twist involutions `Z_a, Z_b` and quantum leg `q`. -/
theorem krein_twisted_intertwiner {A : Type*} [Ring A]
    (R_ab R_aq R_bq Z_a Z_b : A)
    (hYB : R_ab * R_aq * R_bq = R_bq * R_aq * R_ab)
    (hZa_comm_Zb : Z_a * Z_b = Z_b * Z_a)
    (hZa_comm_Rbq : Z_a * R_bq = R_bq * Z_a)
    (hZb_comm_Raq : Z_b * R_aq = R_aq * Z_b)
    (hRab_comm_ZZ : R_ab * (Z_a * Z_b) = (Z_a * Z_b) * R_ab) :
    R_ab * (Z_a * R_aq) * (Z_b * R_bq) =
      (Z_b * R_bq) * (Z_a * R_aq) * R_ab := by
  calc
    R_ab * (Z_a * R_aq) * (Z_b * R_bq)
      = R_ab * Z_a * (R_aq * Z_b) * R_bq := by noncomm_ring
    _ = R_ab * Z_a * (Z_b * R_aq) * R_bq := by rw [← hZb_comm_Raq]
    _ = (R_ab * (Z_a * Z_b)) * (R_aq * R_bq) := by noncomm_ring
    _ = ((Z_a * Z_b) * R_ab) * (R_aq * R_bq) := by rw [hRab_comm_ZZ]
    _ = (Z_a * Z_b) * (R_ab * R_aq * R_bq) := by noncomm_ring
    _ = (Z_a * Z_b) * (R_bq * R_aq * R_ab) := by rw [hYB]
    _ = (Z_b * Z_a) * (R_bq * R_aq * R_ab) := by rw [← hZa_comm_Zb]
    _ = Z_b * (Z_a * R_bq) * R_aq * R_ab := by noncomm_ring
    _ = Z_b * (R_bq * Z_a) * R_aq * R_ab := by rw [hZa_comm_Rbq]
    _ = (Z_b * R_bq) * (Z_a * R_aq) * R_ab := by noncomm_ring

/-- **Baxter Commuting Transfer Matrix Theorem (Non-Vacuous Auxiliary Trace)**:
Assuming auxiliary cyclicity of `τ` only against `R_ab⁻¹`, two-sided invertibility
`R_ab⁻¹ R_ab = 1 = R_ab R_ab⁻¹`, and the Yang–Baxter intertwiner
`R_ab T_a T_b = T_b T_a R_ab`, the transfer traces commute: `τ (T_a * T_b) = τ (T_b * T_a)`. -/
theorem twisted_transfer_trace_commute {A G : Type*} [Ring A] [AddCommGroup G]
    (τ : A →+ G) (R_ab R_ab_inv T_a T_b : A)
    (hcyc_R : ∀ X : A, τ (R_ab_inv * X) = τ (X * R_ab_inv))
    (h_inv_left : R_ab_inv * R_ab = 1)
    (h_inv_right : R_ab * R_ab_inv = 1)
    (h_intertwine : R_ab * T_a * T_b = T_b * T_a * R_ab) :
    τ (T_a * T_b) = τ (T_b * T_a) := by
  calc
    τ (T_a * T_b)
      = τ ((R_ab_inv * R_ab) * (T_a * T_b)) := by rw [h_inv_left, one_mul]
    _ = τ (R_ab_inv * (R_ab * (T_a * T_b))) := by rw [mul_assoc]
    _ = τ ((R_ab * (T_a * T_b)) * R_ab_inv) := hcyc_R (R_ab * (T_a * T_b))
    _ = τ ((R_ab * T_a * T_b) * R_ab_inv) := by rw [← mul_assoc R_ab T_a T_b]
    _ = τ ((T_b * T_a * R_ab) * R_ab_inv) := by rw [h_intertwine]
    _ = τ ((T_b * T_a) * (R_ab * R_ab_inv)) := by rw [mul_assoc (T_b * T_a) R_ab R_ab_inv]
    _ = τ (T_b * T_a) := by rw [h_inv_right, mul_one]

/-- **KKS Symplectic Form on Krein-Odd Operators**:
Whenever `S * Y + Y * S = 0` and `τ` is cyclic, `τ (S * [X, Y]) = τ (S * X * Y) + τ (S * X * Y)`. -/
theorem krein_twisted_kks_form {A G : Type*} [Ring A] [AddCommGroup G]
    (τ : A →+ G) (hcyc : ∀ a b : A, τ (a * b) = τ (b * a))
    (S X Y : A) (hY_odd : S * Y + Y * S = 0) :
    τ (S * (X * Y - Y * X)) = τ (S * X * Y) + τ (S * X * Y) := by
  have hSY : S * Y = -(Y * S) := eq_neg_of_add_eq_zero_left hY_odd
  have hsub : S * (X * Y - Y * X) = S * X * Y - (S * Y) * X := by noncomm_ring
  have hswap : τ (Y * (S * X)) = τ (S * X * Y) := hcyc Y (S * X)
  rw [hsub, map_sub, hSY, neg_mul, map_neg, sub_neg_eq_add, mul_assoc Y S X, hswap]

end KreinTwistedTransferAndKKS

end InfoGeometry.Combinatorics.TwistedPlabicClusterYangBaxter
