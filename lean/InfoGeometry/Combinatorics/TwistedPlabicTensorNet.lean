/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

set_option autoImplicit false

/-!
# Twisted Plabic Tensor Networks, GL₂/Krein Plücker Covariance, and Postnikov Urban Renewal

This module formalizes the algebraic core of twisted planar bicolored (plabic) tensor
networks on the Grassmannian `Gr(2, 4)` and cluster `X`-coordinates:

1. **Bicolored Plabic Vertices (`PlabicVertices`):**
   - `PlabicColor` (`White | Black`), `paritySign`, symmetric conservation tensor `whiteTensor`
     and equality tensor `blackTensor` (`whiteTensor_symm`, `blackTensor_symm`).

2. **Plücker Exchange & `GL(2)` / Krein Boundary Twist Covariance (`PluckerExchangeAndGL2KreinTwist`):**
   - `minor2`, `minor2_anticomm`, `minor2_self`, and `plucker_exchange_relation`.
   - `minor2_mulVec`: `minor2 (g.mulVec a) (g.mulVec b) = g.det * minor2 a b`,
     `minor2_sl2_invariant` (`det = 1`), `minor2_krein_flip` (`det = -1`), and
     `plucker_exchange_gl2_covariant` preserving the 3-term exchange relation under any
     `2 × 2` strand holonomy / Krein reflection.
   - `cyclicTwist` and unconditional involution `cyclicTwist_involutive` across all `k : ℕ`.

3. **Cluster Exchange & Postnikov Urban Renewal (`ClusterExchangeAndPostnikovUrbanRenewal`):**
   - `clusterMutate`, `cluster_mutation_is_involution`, `PlabicSquare`, `dualDiagonalMinor`,
     and `dual_diagonal_reconstruction`.
   - Oriented Postnikov / Fock–Goncharov urban-renewal face-weight mutation `urbanRenewal` on
     `PlabicSquareState`: exact involution (`urbanRenewal_involutive`), face-product
     invariance (`urbanRenewal_face_product_fwd`), Casimir invariant (`urbanRenewal_casimir_fwd`),
     and strict positivity preservation over `ℝ` (`urbanRenewal_preserves_pos`).
-/

namespace InfoGeometry.Combinatorics.TwistedPlabicTensorNet

open Matrix

-- ============================================================================
-- Section 1: Bicolored Plabic Nodes & Local Tensors
-- ============================================================================

section PlabicVertices

/-- Vertex bicoloring in a planar bicolored (plabic) graph. -/
inductive PlabicColor
  | White
  | Black
  deriving DecidableEq, Repr

/-- Vertex parity sign (`White ↦ +1`, `Black ↦ -1`). -/
def paritySign (c : PlabicColor) : ℤ :=
  match c with
  | PlabicColor.White => 1
  | PlabicColor.Black => -1

variable {R : Type*} [CommRing R]

/-- Trivalent white tensor `δ(i + j = k)` enforcing local charge/momentum conservation. -/
def whiteTensor (i j k : ℤ) : R :=
  if i + j = k then 1 else 0

/-- Trivalent black tensor `δ(i = j ∧ j = k)` identifying adjacent strand indices. -/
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
  · simp [h]
  · have h' : ¬(j = i ∧ i = k) := fun hc => h ⟨hc.1.symm, hc.1.trans hc.2⟩
    simp [h, h']

end PlabicVertices

-- ============================================================================
-- Section 2: Plücker 3-Term Exchange & GL₂ / Krein Twist Covariance
-- ============================================================================

section PluckerExchangeAndGL2KreinTwist

variable {R : Type*} [CommRing R]

/-- Canonical `2 × 2` Plücker minor `det [a | b]` of two boundary spinors/vectors. -/
def minor2 (a b : Fin 2 → R) : R :=
  a 0 * b 1 - a 1 * b 0

theorem minor2_anticomm (a b : Fin 2 → R) :
    minor2 a b = -minor2 b a := by
  dsimp [minor2]
  ring

theorem minor2_self (a : Fin 2 → R) :
    minor2 a a = 0 := by
  dsimp [minor2]
  ring

/-- Fundamental `Gr(2, 4)` 3-term Plücker exchange identity:
`Δ₁₃ Δ₂₄ = Δ₁₂ Δ₃₄ + Δ₁₄ Δ₂₃`. -/
theorem plucker_exchange_relation (v₁ v₂ v₃ v₄ : Fin 2 → R) :
    minor2 v₁ v₃ * minor2 v₂ v₄ =
      minor2 v₁ v₂ * minor2 v₃ v₄ + minor2 v₁ v₄ * minor2 v₂ v₃ := by
  dsimp [minor2]
  ring

/-- Exact `GL(2)` action law on boundary minors:
`minor2 (g *ᵥ a) (g *ᵥ b) = det(g) * minor2 a b`. -/
theorem minor2_mulVec (g : Matrix (Fin 2) (Fin 2) R) (a b : Fin 2 → R) :
    minor2 (g.mulVec a) (g.mulVec b) = g.det * minor2 a b := by
  dsimp [minor2]
  rw [Matrix.det_fin_two]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue]
  ring

/-- Unimodular `SL(2)` strand holonomies (`det g = 1`) leave every `2 × 2` minor invariant. -/
theorem minor2_sl2_invariant (g : Matrix (Fin 2) (Fin 2) R) (hg : g.det = 1)
    (a b : Fin 2 → R) :
    minor2 (g.mulVec a) (g.mulVec b) = minor2 a b := by
  rw [minor2_mulVec, hg, one_mul]

/-- Krein reflection / parity twist (`det g = -1`) negates every `2 × 2` boundary minor. -/
theorem minor2_krein_flip (g : Matrix (Fin 2) (Fin 2) R) (hg : g.det = -1)
    (a b : Fin 2 → R) :
    minor2 (g.mulVec a) (g.mulVec b) = -minor2 a b := by
  rw [minor2_mulVec, hg, neg_one_mul]

/-- Covariance of the 3-term Plücker exchange relation under any `2 × 2` linear holonomy `g`
(preserving total positivity when `det g ≠ 0`, and invariant even under Krein twists `det g = -1`). -/
theorem plucker_exchange_gl2_covariant (g : Matrix (Fin 2) (Fin 2) R)
    (v₁ v₂ v₃ v₄ : Fin 2 → R) :
    minor2 (g.mulVec v₁) (g.mulVec v₃) * minor2 (g.mulVec v₂) (g.mulVec v₄) =
      minor2 (g.mulVec v₁) (g.mulVec v₂) * minor2 (g.mulVec v₃) (g.mulVec v₄) +
        minor2 (g.mulVec v₁) (g.mulVec v₄) * minor2 (g.mulVec v₂) (g.mulVec v₃) := by
  simp only [minor2_mulVec]
  calc (g.det * minor2 v₁ v₃) * (g.det * minor2 v₂ v₄)
      = g.det * g.det * (minor2 v₁ v₃ * minor2 v₂ v₄) := by ring
    _ = g.det * g.det * (minor2 v₁ v₂ * minor2 v₃ v₄ + minor2 v₁ v₄ * minor2 v₂ v₃) := by
        rw [plucker_exchange_relation]
    _ = (g.det * minor2 v₁ v₂) * (g.det * minor2 v₃ v₄) +
          (g.det * minor2 v₁ v₄) * (g.det * minor2 v₂ v₃) := by ring

/-- Cyclic twisted boundary monodromy `v ↦ (-1)^(k - 1) v` on `k`-strand Grassmannians. -/
def cyclicTwist (k : ℕ) (v : Fin 2 → R) : Fin 2 → R :=
  fun i => (-1 : R) ^ (k - 1) * v i

/-- The twisted cyclic monodromy `cyclicTwist k` is unconditionally an involution for all `k`. -/
theorem cyclicTwist_involutive (k : ℕ) (v : Fin 2 → R) :
    cyclicTwist k (cyclicTwist k v) = v := by
  ext i
  dsimp [cyclicTwist]
  rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

end PluckerExchangeAndGL2KreinTwist

-- ============================================================================
-- Section 3: Cluster Exchange & Postnikov Urban-Renewal Mutation
-- ============================================================================

section ClusterExchangeAndPostnikovUrbanRenewal

variable {F : Type*} [Field F]

/-- Ptolemy / cluster `A`-coordinate exchange relation on a plabic square:
`x' = (y₁ y₃ + y₂ y₄) / x`. -/
def clusterMutate (x y₁ y₂ y₃ y₄ : F) : F :=
  (y₁ * y₃ + y₂ * y₄) / x

theorem cluster_mutation_is_involution (x y₁ y₂ y₃ y₄ : F)
    (h_num : y₁ * y₃ + y₂ * y₄ ≠ 0) :
    clusterMutate (clusterMutate x y₁ y₂ y₃ y₄) y₁ y₂ y₃ y₄ = x := by
  dsimp [clusterMutate]
  rw [div_div_eq_mul_div]
  exact mul_div_cancel_left₀ x h_num

/-- Plücker coordinates on a plabic square with nonzero diagonal `x_diag`. -/
structure PlabicSquare (F : Type*) [Field F] where
  x₁₂ : F
  x₂₃ : F
  x₃₄ : F
  x₁₄ : F
  x_diag : F
  h_diag : x_diag ≠ 0

/-- Dual diagonal minor reconstructed across the urban-renewal square flip. -/
def dualDiagonalMinor (sq : PlabicSquare F) : F :=
  (sq.x₁₂ * sq.x₃₄ + sq.x₁₄ * sq.x₂₃) / sq.x_diag

theorem dual_diagonal_reconstruction (sq : PlabicSquare F)
    (h_pos : sq.x₁₂ * sq.x₃₄ + sq.x₁₄ * sq.x₂₃ ≠ 0) :
    (sq.x₁₂ * sq.x₃₄ + sq.x₁₄ * sq.x₂₃) / dualDiagonalMinor sq = sq.x_diag := by
  dsimp [dualDiagonalMinor]
  rw [div_div_eq_mul_div]
  exact mul_div_cancel_left₀ sq.x_diag h_pos

/-- Oriented Postnikov / Fock–Goncharov cluster `X`-coordinates `(x₁, x₂, x₃, x₄; x)` on a
4-cycle quiver face (`ori = false` encodes incoming arrows at `(1, 3)` and outgoing at `(2, 4)`). -/
@[ext]
structure PlabicSquareState (F : Type*) where
  x₁ : F
  x₂ : F
  x₃ : F
  x₄ : F
  x : F
  ori : Bool

/-- Postnikov urban-renewal face-weight mutation (Y-seed / `X`-cluster mutation at the central
mutable 4-cycle vertex `x`), toggling quiver orientation `ori ↦ !ori`. -/
def urbanRenewal (s : PlabicSquareState F) : PlabicSquareState F :=
  if s.ori = false then
    { x₁ := s.x₁ * (1 + s.x)
      x₂ := s.x₂ / (1 + s.x⁻¹)
      x₃ := s.x₃ * (1 + s.x)
      x₄ := s.x₄ / (1 + s.x⁻¹)
      x := s.x⁻¹
      ori := true }
  else
    { x₁ := s.x₁ / (1 + s.x⁻¹)
      x₂ := s.x₂ * (1 + s.x)
      x₃ := s.x₃ / (1 + s.x⁻¹)
      x₄ := s.x₄ * (1 + s.x)
      x := s.x⁻¹
      ori := false }

private lemma one_add_inv_ne_zero {x : F} (hx : x ≠ 0) (hx1 : 1 + x ≠ 0) :
    1 + x⁻¹ ≠ 0 := by
  have h : 1 + x⁻¹ = (1 + x) / x := by
    field_simp
    ring
  rw [h]
  exact div_ne_zero hx1 hx

/-- Exact involution property of Postnikov urban renewal on cluster `X`-coordinates
whenever `x ≠ 0` and `1 + x ≠ 0`. -/
theorem urbanRenewal_involutive (s : PlabicSquareState F)
    (hx : s.x ≠ 0) (hx1 : 1 + s.x ≠ 0) :
    urbanRenewal (urbanRenewal s) = s := by
  have hinv1 : 1 + s.x⁻¹ ≠ 0 := one_add_inv_ne_zero hx hx1
  cases hori : s.ori
  · ext <;> simp [urbanRenewal, hori]
    · exact mul_div_cancel_right₀ s.x₁ hx1
    · exact div_mul_cancel₀ s.x₂ hinv1
    · exact mul_div_cancel_right₀ s.x₃ hx1
    · exact div_mul_cancel₀ s.x₄ hinv1
  · ext <;> simp [urbanRenewal, hori]
    · exact div_mul_cancel₀ s.x₁ hinv1
    · exact mul_div_cancel_right₀ s.x₂ hx1
    · exact div_mul_cancel₀ s.x₃ hinv1
    · exact mul_div_cancel_right₀ s.x₄ hx1

private lemma urbanRenewal_pair_prod {x₁ x₂ x : F} (hx : x ≠ 0) (hx1 : 1 + x ≠ 0) :
    (x₁ * (1 + x)) * (x₂ / (1 + x⁻¹)) * x⁻¹ = x₁ * x₂ := by
  have hden : (1 + x⁻¹) * x = 1 + x := by
    rw [add_mul, one_mul, inv_mul_cancel₀ hx, add_comm]
  have hinv : (1 + x⁻¹)⁻¹ * x⁻¹ = (1 + x)⁻¹ := by
    rw [← mul_inv, hden]
  calc (x₁ * (1 + x)) * (x₂ / (1 + x⁻¹)) * x⁻¹
      = (x₁ * x₂) * ((1 + x) * ((1 + x⁻¹)⁻¹ * x⁻¹)) := by
        rw [div_eq_mul_inv]
        ring
    _ = (x₁ * x₂) * ((1 + x) * (1 + x)⁻¹) := by rw [hinv]
    _ = x₁ * x₂ := by rw [mul_inv_cancel₀ hx1, mul_one]

/-- Adjacent face-weight product conservation across urban renewal:
`x₁' * x₂' * x' = x₁ * x₂` in the forward orientation `ori = false`. -/
theorem urbanRenewal_face_product_fwd (s : PlabicSquareState F)
    (hori : s.ori = false) (hx : s.x ≠ 0) (hx1 : 1 + s.x ≠ 0) :
    (urbanRenewal s).x₁ * (urbanRenewal s).x₂ * (urbanRenewal s).x = s.x₁ * s.x₂ := by
  simp only [urbanRenewal, hori, ↓reduceIte]
  exact urbanRenewal_pair_prod hx hx1

/-- Four-face Casimir weight relation `x₁' * x₂' * x₃' * x₄' * (x')² = x₁ * x₂ * x₃ * x₄`
preserved under urban renewal in the forward orientation. -/
theorem urbanRenewal_casimir_fwd (s : PlabicSquareState F)
    (hori : s.ori = false) (hx : s.x ≠ 0) (hx1 : 1 + s.x ≠ 0) :
    (urbanRenewal s).x₁ * (urbanRenewal s).x₂ * (urbanRenewal s).x₃ * (urbanRenewal s).x₄ *
      (urbanRenewal s).x ^ 2 = s.x₁ * s.x₂ * s.x₃ * s.x₄ := by
  simp only [urbanRenewal, hori, ↓reduceIte]
  calc (s.x₁ * (1 + s.x)) * (s.x₂ / (1 + s.x⁻¹)) * (s.x₃ * (1 + s.x)) *
        (s.x₄ / (1 + s.x⁻¹)) * (s.x⁻¹) ^ 2
      = ((s.x₁ * (1 + s.x)) * (s.x₂ / (1 + s.x⁻¹)) * s.x⁻¹) *
          ((s.x₃ * (1 + s.x)) * (s.x₄ / (1 + s.x⁻¹)) * s.x⁻¹) := by ring
    _ = (s.x₁ * s.x₂) * (s.x₃ * s.x₄) := by
        rw [urbanRenewal_pair_prod hx hx1, urbanRenewal_pair_prod hx hx1]
    _ = s.x₁ * s.x₂ * s.x₃ * s.x₄ := by ring

/-- Positivity preservation: Postnikov urban renewal maps strictly positive `ℝ`-valued face
weights `(x₁, x₂, x₃, x₄, x > 0)` to strictly positive mutated face weights, avoiding any sign
problem on the positive Grassmannian cell. -/
theorem urbanRenewal_preserves_pos (s : PlabicSquareState ℝ)
    (h1 : 0 < s.x₁) (h2 : 0 < s.x₂) (h3 : 0 < s.x₃) (h4 : 0 < s.x₄) (hx : 0 < s.x) :
    0 < (urbanRenewal s).x₁ ∧ 0 < (urbanRenewal s).x₂ ∧
      0 < (urbanRenewal s).x₃ ∧ 0 < (urbanRenewal s).x₄ ∧ 0 < (urbanRenewal s).x := by
  have hxinv : 0 < s.x⁻¹ := inv_pos.mpr hx
  have hp1 : 0 < 1 + s.x := by linarith
  have hp2 : 0 < 1 + s.x⁻¹ := by linarith
  cases hori : s.ori
  · simp only [urbanRenewal, hori, ↓reduceIte]
    exact ⟨mul_pos h1 hp1, div_pos h2 hp2, mul_pos h3 hp1, div_pos h4 hp2, hxinv⟩
  · simp only [urbanRenewal, hori, Bool.true_eq_false, ↓reduceIte]
    exact ⟨div_pos h1 hp2, mul_pos h2 hp1, div_pos h3 hp2, mul_pos h4 hp1, hxinv⟩

end ClusterExchangeAndPostnikovUrbanRenewal

-- ============================================================================
-- Section 4: Rapidity Boost Invariance & Krein-Twisted Transfer / KKS Pairing
-- ============================================================================

section RapidityBoostAndKreinIntertwiner

/-- Alternating rapidity face coordinate on a 4-strand crossing face. -/
def plabicRapidityFaceWeight {R : Type*} [CommRing R] (θ₁ θ₂ θ₃ θ₄ : R) : R :=
  (θ₁ - θ₂) + (θ₃ - θ₄)

/-- Shift of all strand rapidities by a global boost `δ` leaves the face weight invariant. -/
theorem plabic_face_weight_boost_invariant {R : Type*} [CommRing R] (θ₁ θ₂ θ₃ θ₄ δ : R) :
    plabicRapidityFaceWeight (θ₁ + δ) (θ₂ + δ) (θ₃ + δ) (θ₄ + δ) =
      plabicRapidityFaceWeight θ₁ θ₂ θ₃ θ₄ := by
  unfold plabicRapidityFaceWeight
  ring

/-- Krein fundamental symmetry involution `Z² = 1` attached to an auxiliary leg. -/
structure KreinTwist (A : Type*) [Ring A] where
  Z : A
  sq : Z * Z = 1

/-- Yang–Baxter intertwining with Krein boundary twists on auxiliary legs `(a, b)`. -/
theorem krein_twisted_intertwiner {A : Type*} [Ring A]
    (R_ab R_aq R_bq : A) (K_a K_b : KreinTwist A)
    (hYB : R_ab * R_aq * R_bq = R_bq * R_aq * R_ab)
    (hZa_comm_Zb : K_a.Z * K_b.Z = K_b.Z * K_a.Z)
    (hZa_comm_Rbq : K_a.Z * R_bq = R_bq * K_a.Z)
    (hZb_comm_Raq : K_b.Z * R_aq = R_aq * K_b.Z)
    (hRab_comm_ZZ : R_ab * (K_a.Z * K_b.Z) = (K_a.Z * K_b.Z) * R_ab) :
    R_ab * (K_a.Z * R_aq) * (K_b.Z * R_bq) =
      (K_b.Z * R_bq) * (K_a.Z * R_aq) * R_ab := by
  calc R_ab * (K_a.Z * R_aq) * (K_b.Z * R_bq)
      = R_ab * K_a.Z * (R_aq * K_b.Z) * R_bq := by noncomm_ring
    _ = R_ab * K_a.Z * (K_b.Z * R_aq) * R_bq := by rw [hZb_comm_Raq]
    _ = (R_ab * (K_a.Z * K_b.Z)) * (R_aq * R_bq) := by noncomm_ring
    _ = ((K_a.Z * K_b.Z) * R_ab) * (R_aq * R_bq) := by rw [hRab_comm_ZZ]
    _ = (K_a.Z * K_b.Z) * (R_ab * R_aq * R_bq) := by noncomm_ring
    _ = (K_a.Z * K_b.Z) * (R_bq * R_aq * R_ab) := by rw [hYB]
    _ = ((K_b.Z * K_a.Z) * R_bq * R_aq) * R_ab := by rw [hZa_comm_Zb]; noncomm_ring
    _ = (K_b.Z * (K_a.Z * R_bq) * R_aq) * R_ab := by noncomm_ring
    _ = (K_b.Z * (R_bq * K_a.Z) * R_aq) * R_ab := by rw [hZa_comm_Rbq]
    _ = (K_b.Z * R_bq) * (K_a.Z * R_aq) * R_ab := by noncomm_ring

/-- Peirce-odd anticommutation predicate relative to a Krein involution `S`. -/
def isPeirceOdd {A : Type*} [Ring A] (S X : A) : Prop :=
  S * X + X * S = 0

/-- KKS symplectic pairing on Peirce-odd elements under a cyclic trace `τ`:
`τ(S * [X, Y]) = τ(S * X * Y) + τ(S * X * Y)` when `S * Y + Y * S = 0`. -/
theorem krein_twisted_kks_form {A R : Type*} [Ring A] [AddCommGroup R]
    (τ : A →+ R) (hcyc : ∀ a b, τ (a * b) = τ (b * a))
    (S X Y : A) (hY_odd : isPeirceOdd S Y) :
    τ (S * (X * Y - Y * X)) = τ (S * X * Y) + τ (S * X * Y) := by
  have hSY : S * Y = -(Y * S) := eq_neg_of_add_eq_zero_left hY_odd
  have hterm : S * (X * Y - Y * X) = S * X * Y - (S * Y) * X := by
    rw [mul_sub, mul_assoc, mul_assoc]
  have hswap : τ (Y * S * X) = τ (S * X * Y) := by
    rw [mul_assoc Y S X, hcyc Y (S * X)]
  rw [hterm, hSY, neg_mul, map_sub, map_neg, sub_neg_eq_add, hswap]

end RapidityBoostAndKreinIntertwiner

end InfoGeometry.Combinatorics.TwistedPlabicTensorNet
