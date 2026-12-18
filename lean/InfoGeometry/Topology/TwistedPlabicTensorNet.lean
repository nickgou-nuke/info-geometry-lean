/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Ring.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Plabic Networks, Twisted Boundary Holonomy, and Cluster Face-Weight Reduction

Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors

Formalizes the finite-dimensional combinatorial and cluster-algebraic building blocks of
twisted plabic tensor networks:

1. **Bicolored Plabic Vertices (`PlabicNodes`):**
   - `PlabicColor` (`White | Black`), `paritySign`, `whiteTensor`, `blackTensor`, and port
     symmetry (`whiteTensor_symm`, `blackTensor_symm`).

2. **Plücker 3-Term Exchange Relation (`PluckerExchange`):**
   - `minor2` on `Fin 2 → R`, antisymmetry `minor2_anticomm`, `minor2_self`, and the
     Grassmannian `Gr(2, 4)` 3-term identity `plucker_exchange_relation`.

3. **Twisted Boundary Holonomy (`TwistedBoundary`):**
   - `twisted_plucker_exchange` under any Krein/sign involution `ε² = 1`.
   - `cyclicTwist` and its unconditional involution `cyclicTwist_involution`.

4. **Cluster `A`-Coordinate Mutation & Positroid Reconstruction (`ClusterAMutation`):**
   - `clusterMutate`, `cluster_mutation_is_involution`, `face_weight_involution`,
     `PlabicSquare`, `dual_diagonal_reconstruction`, and positivity `clusterMutate_pos`.

5. **Postnikov 5-Face `X`-Coordinate Urban Renewal (`PostnikovFaceMutation`):**
   - `FiveFaceWeights`, forward/reverse square moves `faceSquareMoveFwd` / `faceSquareMoveRev`,
     exact quiver-reversed involutions (`faceSquareMoveRev_comp_fwd`, `faceSquareMoveFwd_comp_rev`),
     product conservation (`faceSquareMoveFwd_prod_invariant`), and total positivity
     (`faceSquareMoveFwd_pos`).
-/

namespace InfoGeometry.Topology.TwistedPlabicTensorNet

/-! ## Section 1: Bicolored Plabic Nodes & Local Tensors -/

section PlabicNodes

/-- Color of a trivalent plabic vertex (`White` = conservation/sum, `Black` = equality/copy). -/
inductive PlabicColor
  | White
  | Black
  deriving DecidableEq, Repr

/-- Vertex sign `±1` associated with white (`+1`) and black (`-1`) plabic nodes. -/
def paritySign (c : PlabicColor) : ℤ :=
  match c with
  | PlabicColor.White => 1
  | PlabicColor.Black => -1

theorem paritySign_sq (c : PlabicColor) : paritySign c * paritySign c = 1 := by
  cases c <;> rfl

/-- Trivalent white tensor `δ(i + j - k)` enforcing additive rapidity/flux conservation. -/
def whiteTensor {R : Type*} [Zero R] [One R] (i j k : ℤ) : R :=
  if i + j = k then 1 else 0

/-- Trivalent black tensor `δ(i, j) δ(j, k)` enforcing strand index equality. -/
def blackTensor {R : Type*} [Zero R] [One R] (i j k : ℤ) : R :=
  if i = j ∧ j = k then 1 else 0

theorem whiteTensor_symm {R : Type*} [Zero R] [One R] (i j k : ℤ) :
    (whiteTensor i j k : R) = whiteTensor j i k := by
  dsimp [whiteTensor]
  rw [add_comm]

theorem blackTensor_symm {R : Type*} [Zero R] [One R] (i j k : ℤ) :
    (blackTensor i j k : R) = blackTensor j i k := by
  dsimp [blackTensor]
  congr 1
  exact propext ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h1.trans h2⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h1.trans h2⟩⟩

end PlabicNodes

/-! ## Section 2: Plücker 3-Term Relation on `Gr(2, 4)` -/

section PluckerExchange

variable {R : Type*} [CommRing R]

/-- Canonical `2 × 2` Plücker minor of two vectors in `Fin 2 → R`. -/
def minor2 (a b : Fin 2 → R) : R :=
  a 0 * b 1 - a 1 * b 0

/-- Fundamental Plücker 3-term exchange relation `Δ₁₃ Δ₂₄ = Δ₁₂ Δ₃₄ + Δ₁₄ Δ₂₃`. -/
theorem plucker_exchange_relation (v₁ v₂ v₃ v₄ : Fin 2 → R) :
    minor2 v₁ v₃ * minor2 v₂ v₄ =
      minor2 v₁ v₂ * minor2 v₃ v₄ + minor2 v₁ v₄ * minor2 v₂ v₃ := by
  dsimp [minor2]
  ring

theorem minor2_anticomm (a b : Fin 2 → R) : minor2 a b = -minor2 b a := by
  dsimp [minor2]
  ring

theorem minor2_self (a : Fin 2 → R) : minor2 a a = 0 := by
  dsimp [minor2]
  ring

end PluckerExchange

/-! ## Section 3: Twisted Boundary Holonomy -/

section TwistedBoundary

variable {R : Type*} [CommRing R]

/-- Under a Krein/sign holonomy `ε` with `ε² = 1`, the Plücker 3-term relation is preserved. -/
theorem twisted_plucker_exchange (v₁ v₂ v₃ v₄ : Fin 2 → R) (ε : R) (hε : ε ^ 2 = 1) :
    minor2 v₁ v₃ * minor2 v₂ v₄ =
      minor2 v₁ v₂ * minor2 v₃ v₄ + ε ^ 2 * (minor2 v₁ v₄ * minor2 v₂ v₃) := by
  rw [hε, one_mul]
  exact plucker_exchange_relation v₁ v₂ v₃ v₄

/-- Cyclic boundary twist `v ↦ (-1)^{k - 1} v` for a `k`-strand twisted plabic strip on `Fin m`. -/
def cyclicTwist {m : ℕ} (k : ℕ) (v : Fin m → R) : Fin m → R :=
  fun i => (-1 : R) ^ (k - 1) * v i

theorem cyclicTwist_involution {m : ℕ} (k : ℕ) (v : Fin m → R) :
    cyclicTwist k (cyclicTwist k v) = v := by
  ext i
  dsimp [cyclicTwist]
  rw [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

theorem minor2_cyclicTwist_right (k : ℕ) (a b : Fin 2 → R) :
    minor2 a (cyclicTwist k b) = (-1 : R) ^ (k - 1) * minor2 a b := by
  dsimp [minor2, cyclicTwist]
  ring

end TwistedBoundary

/-! ## Section 4: Cluster `A`-Coordinate Mutation & Positroid Reconstruction -/

section ClusterAMutation

/-- Cluster `A`-coordinate exchange mutation `x' = (y₁ y₃ + y₂ y₄) / x` at a square face. -/
def clusterMutate {F : Type*} [Field F] (x y₁ y₂ y₃ y₄ : F) : F :=
  (y₁ * y₃ + y₂ * y₄) / x

/-- Involution property of the cluster `A`-coordinate square move under nonzero coordinates. -/
theorem cluster_mutation_is_involution {F : Type*} [Field F] (x y₁ y₂ y₃ y₄ : F)
    (hx : x ≠ 0) (h_num : y₁ * y₃ + y₂ * y₄ ≠ 0) :
    clusterMutate (clusterMutate x y₁ y₂ y₃ y₄) y₁ y₂ y₃ y₄ = x := by
  dsimp [clusterMutate]
  field_simp [hx, h_num]

/-- Central face weight inversion `t ↦ t⁻¹` is an involution on nonzero weights. -/
theorem face_weight_involution {F : Type*} [Field F] {t : F} (ht : t ≠ 0) :
    (t⁻¹)⁻¹ = t := by
  field_simp [ht]

/-- Positive-weight closure of cluster `A`-mutation on `ℝ_{> 0}`. -/
theorem clusterMutate_pos {x y₁ y₂ y₃ y₄ : ℝ}
    (hx : 0 < x) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (hy₃ : 0 < y₃) (hy₄ : 0 < y₄) :
    0 < clusterMutate x y₁ y₂ y₃ y₄ := by
  dsimp [clusterMutate]
  exact div_pos (add_pos (mul_pos hy₁ hy₃) (mul_pos hy₂ hy₄)) hx

/-- Dual diagonal minor reconstructed across a plabic square via the 3-term exchange relation. -/
def dualDiagonalMinor {F : Type*} [Field F] (x₁₂ x₂₃ x₃₄ x₁₄ x_diag : F) : F :=
  (x₁₂ * x₃₄ + x₁₄ * x₂₃) / x_diag

theorem dual_diagonal_reconstruction {F : Type*} [Field F]
    (x₁₂ x₂₃ x₃₄ x₁₄ x_diag : F) (h_diag : x_diag ≠ 0)
    (h_pos : x₁₂ * x₃₄ + x₁₄ * x₂₃ ≠ 0) :
    (x₁₂ * x₃₄ + x₁₄ * x₂₃) / dualDiagonalMinor x₁₂ x₂₃ x₃₄ x₁₄ x_diag = x_diag := by
  dsimp [dualDiagonalMinor]
  field_simp [h_diag, h_pos]

end ClusterAMutation

/-! ## Section 5: Postnikov 5-Face `X`-Coordinate Urban Renewal -/

section PostnikovFaceMutation

private lemma one_add_inv_eq {F : Type*} [Field F] {x : F} (hx : x ≠ 0) :
    1 + x⁻¹ = (1 + x) / x := by
  field_simp [hx]
  ring

/-- Postnikov urban renewal / square move on 5 face `X`-coordinates `(x₀, x₁, x₂, x₃, x₄)`
(central face `x₀`, incoming faces `x₁, x₃`, outgoing faces `x₂, x₄`). -/
def faceSquareMoveFwd {F : Type*} [Field F] (w : F × F × F × F × F) : F × F × F × F × F :=
  let (x₀, x₁, x₂, x₃, x₄) := w
  (x₀⁻¹, x₁ * (1 + x₀), x₂ * (1 + x₀⁻¹)⁻¹, x₃ * (1 + x₀), x₄ * (1 + x₀⁻¹)⁻¹)

/-- Quiver-reversed urban renewal square move at `x₀` (after arrow reversal at `x₀`). -/
def faceSquareMoveRev {F : Type*} [Field F] (w : F × F × F × F × F) : F × F × F × F × F :=
  let (x₀, x₁, x₂, x₃, x₄) := w
  (x₀⁻¹, x₁ * (1 + x₀⁻¹)⁻¹, x₂ * (1 + x₀), x₃ * (1 + x₀⁻¹)⁻¹, x₄ * (1 + x₀))

theorem faceSquareMoveRev_comp_fwd {F : Type*} [Field F] (x₀ x₁ x₂ x₃ x₄ : F)
    (hx₀ : x₀ ≠ 0) (h1px₀ : 1 + x₀ ≠ 0) :
    faceSquareMoveRev (faceSquareMoveFwd (x₀, x₁, x₂, x₃, x₄)) = (x₀, x₁, x₂, x₃, x₄) := by
  have hinv : 1 + x₀⁻¹ = (1 + x₀) / x₀ := one_add_inv_eq hx₀
  dsimp [faceSquareMoveRev, faceSquareMoveFwd]
  simp only [inv_inv, hinv, Prod.mk.injEq]
  refine ⟨trivial, ?_, ?_, ?_, ?_⟩ <;> field_simp [hx₀, h1px₀]

theorem faceSquareMoveFwd_comp_rev {F : Type*} [Field F] (x₀ x₁ x₂ x₃ x₄ : F)
    (hx₀ : x₀ ≠ 0) (h1px₀ : 1 + x₀ ≠ 0) :
    faceSquareMoveFwd (faceSquareMoveRev (x₀, x₁, x₂, x₃, x₄)) = (x₀, x₁, x₂, x₃, x₄) := by
  have hinv : 1 + x₀⁻¹ = (1 + x₀) / x₀ := one_add_inv_eq hx₀
  dsimp [faceSquareMoveFwd, faceSquareMoveRev]
  simp only [inv_inv, hinv, Prod.mk.injEq]
  refine ⟨trivial, ?_, ?_, ?_, ?_⟩ <;> field_simp [hx₀, h1px₀]

/-- **Total-Face Product Conservation (Rapidity Flux Invariance)**: The product of the five
face weights around a plabic square is strictly invariant under urban renewal. -/
theorem faceSquareMoveFwd_prod_invariant {F : Type*} [Field F] (x₀ x₁ x₂ x₃ x₄ : F)
    (hx₀ : x₀ ≠ 0) (h1px₀ : 1 + x₀ ≠ 0) :
    let w' := faceSquareMoveFwd (x₀, x₁, x₂, x₃, x₄)
    w'.1 * w'.2.1 * w'.2.2.1 * w'.2.2.2.1 * w'.2.2.2.2 = x₀ * x₁ * x₂ * x₃ * x₄ := by
  have hinv : 1 + x₀⁻¹ = (1 + x₀) / x₀ := one_add_inv_eq hx₀
  dsimp [faceSquareMoveFwd]
  rw [hinv]
  field_simp [hx₀, h1px₀]

/-- **Total Positivity Preservation**: On `ℝ_{> 0}`, Postnikov urban renewal maps strictly
positive face weights to strictly positive face weights. -/
theorem faceSquareMoveFwd_pos (x₀ x₁ x₂ x₃ x₄ : ℝ)
    (h₀ : 0 < x₀) (h₁ : 0 < x₁) (h₂ : 0 < x₂) (h₃ : 0 < x₃) (h₄ : 0 < x₄) :
    let w' := faceSquareMoveFwd (x₀, x₁, x₂, x₃, x₄)
    0 < w'.1 ∧ 0 < w'.2.1 ∧ 0 < w'.2.2.1 ∧ 0 < w'.2.2.2.1 ∧ 0 < w'.2.2.2.2 := by
  dsimp [faceSquareMoveFwd]
  have h1p : 0 < 1 + x₀ := add_pos zero_lt_one h₀
  have h1pi : 0 < (1 + x₀⁻¹)⁻¹ := inv_pos.mpr (add_pos zero_lt_one (inv_pos.mpr h₀))
  exact ⟨inv_pos.mpr h₀, mul_pos h₁ h1p, mul_pos h₂ h1pi, mul_pos h₃ h1p, mul_pos h₄ h1pi⟩

end PostnikovFaceMutation

/-! ## Section 6: Rapidity Shifts, Krein-Twisted Intertwiners & KKS Pairing -/

section RapidityKreinIntertwiner

/-- Alternating cross-ratio rapidity weight `(θ₁ - θ₂) + (θ₃ - θ₄)` of a 4-strand face. -/
def plabicRapidityFaceWeight {R : Type*} [CommRing R] (θ₁ θ₂ θ₃ θ₄ : R) : R :=
  (θ₁ - θ₂) + (θ₃ - θ₄)

/-- Global rapidity boost invariance under uniform shifts `θᵢ ↦ θᵢ + δ`. -/
theorem plabic_face_weight_boost_invariant {R : Type*} [CommRing R]
    (θ₁ θ₂ θ₃ θ₄ δ : R) :
    plabicRapidityFaceWeight (θ₁ + δ) (θ₂ + δ) (θ₃ + δ) (θ₄ + δ) =
      plabicRapidityFaceWeight θ₁ θ₂ θ₃ θ₄ := by
  unfold plabicRapidityFaceWeight
  ring

/-- Additive logarithmic-derivative identity on cluster products. -/
theorem dlog_product_additive {R : Type*} [CommRing R] (u v du dv : R) :
    (u * v) * (du * v + u * dv) = u ^ 2 * (v * dv) + v ^ 2 * (u * du) := by
  ring

/-- Auxiliary Yang–Baxter intertwining identity with mutually commuting Krein twists `(Za, Zb)`. -/
theorem krein_twisted_intertwiner {A : Type*} [Ring A]
    (R_ab R_aq R_bq Za Zb : A)
    (hYB : R_ab * R_aq * R_bq = R_bq * R_aq * R_ab)
    (hZa_comm_Zb : Za * Zb = Zb * Za)
    (hZa_comm_Rbq : Za * R_bq = R_bq * Za)
    (hZb_comm_Raq : Zb * R_aq = R_aq * Zb)
    (hRab_comm_ZZ : R_ab * (Za * Zb) = (Za * Zb) * R_ab) :
    R_ab * (Za * R_aq) * (Zb * R_bq) =
      (Zb * R_bq) * (Za * R_aq) * R_ab := by
  calc
    R_ab * (Za * R_aq) * (Zb * R_bq)
        = R_ab * Za * (R_aq * Zb) * R_bq := by noncomm_ring
    _ = R_ab * Za * (Zb * R_aq) * R_bq := by rw [hZb_comm_Raq]
    _ = R_ab * (Za * Zb) * (R_aq * R_bq) := by noncomm_ring
    _ = (Za * Zb) * R_ab * (R_aq * R_bq) := by rw [hRab_comm_ZZ]
    _ = (Za * Zb) * (R_ab * R_aq * R_bq) := by noncomm_ring
    _ = (Za * Zb) * (R_bq * R_aq * R_ab) := by rw [hYB]
    _ = (Zb * Za * R_bq * R_aq) * R_ab := by rw [hZa_comm_Zb]; noncomm_ring
    _ = (Zb * (Za * R_bq) * R_aq) * R_ab := by noncomm_ring
    _ = (Zb * (R_bq * Za) * R_aq) * R_ab := by rw [hZa_comm_Rbq]
    _ = (Zb * R_bq) * (Za * R_aq) * R_ab := by noncomm_ring

/-- Similarity intertwining identity `R_ab (T_a T_b) R_ab⁻¹ = T_b T_a` under `R_ab * R_ab_inv = 1`. -/
theorem twisted_transfer_intertwine_conj {A : Type*} [Ring A]
    (R_ab R_ab_inv T_a T_b : A)
    (h_inv : R_ab * R_ab_inv = 1)
    (h_intertwine : R_ab * T_a * T_b = T_b * T_a * R_ab) :
    R_ab * (T_a * T_b) * R_ab_inv = T_b * T_a := by
  calc
    R_ab * (T_a * T_b) * R_ab_inv
        = (R_ab * T_a * T_b) * R_ab_inv := by noncomm_ring
    _ = (T_b * T_a * R_ab) * R_ab_inv := by rw [h_intertwine]
    _ = T_b * T_a * (R_ab * R_ab_inv) := by noncomm_ring
    _ = T_b * T_a * 1 := by rw [h_inv]
    _ = T_b * T_a := mul_one _

/-- Peirce-odd anticommutation condition `S * X + X * S = 0` relative to `S`. -/
def isPeirceOdd {A : Type*} [Ring A] (S X : A) : Prop :=
  S * X + X * S = 0

/-- **KKS Symplectic Form on Peirce-Odd Tangent Modes**:
Under any cyclic trace `τ` and Peirce-odd `Y` (`S * Y + Y * S = 0`), the Krein-twisted Lie
bracket evaluates to `τ(S * [X, Y]) = 2 * τ(S * X * Y)`. -/
theorem krein_twisted_kks_form {A R : Type*} [Ring A] [AddCommGroup R]
    (τ : A →+ R) (hcyc : ∀ a b, τ (a * b) = τ (b * a))
    {S X Y : A} (hY_odd : isPeirceOdd S Y) :
    τ (S * (X * Y - Y * X)) = τ (S * X * Y) + τ (S * X * Y) := by
  have hSY : S * Y = -(Y * S) := eq_neg_of_add_eq_zero_left hY_odd
  have h1 : τ (S * (X * Y) - S * (Y * X)) = τ (S * X * Y) - τ (S * Y * X) := by
    rw [map_sub, ← mul_assoc S X Y, ← mul_assoc S Y X]
  have h2 : τ (Y * S * X) = τ (S * X * Y) := by
    calc
      τ (Y * S * X) = τ (Y * (S * X)) := by rw [mul_assoc]
      _ = τ ((S * X) * Y) := hcyc Y (S * X)
  calc
    τ (S * (X * Y - Y * X))
        = τ (S * (X * Y) - S * (Y * X)) := by rw [mul_sub]
    _ = τ (S * X * Y) - τ (S * Y * X) := h1
    _ = τ (S * X * Y) - τ (-(Y * S * X)) := by rw [hSY, neg_mul]
    _ = τ (S * X * Y) + τ (Y * S * X) := by rw [map_neg, sub_neg_eq_add]
    _ = τ (S * X * Y) + τ (S * X * Y) := by rw [h2]

end RapidityKreinIntertwiner

end InfoGeometry.Topology.TwistedPlabicTensorNet

end
