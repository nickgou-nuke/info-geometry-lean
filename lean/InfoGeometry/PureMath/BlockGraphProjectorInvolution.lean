/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.PureMath.OddsDensityResolventPolar
import Mathlib.Data.Matrix.Block
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing

/-!
# Block Graph Projectors, Involutions, and Subsystem Density Blocks

Formalizes the complementary `2 × 2` block graph projectors `graphProjectorBot` and
`graphProjectorTop`, their involutions `2 • P - 1`, push-through resolvent commutation,
off-diagonal variance identity `K * Kᴴ = R * (1 - R)`, unconditional `ℂ` and `ℝ` matrix
instantiations with trace-zero involutions, and Trap T16 non-commutativity witnesses.

## Epistemic Boundary
- **Kernel-proved in this module (Lean 4.36.0, standard axioms only):**
  - Abstract `[Ring R] [StarRing R]` push-through resolvent identities
    `W * U1 = U2 * W` and `Wᴴ * U2 = U1 * Wᴴ`.
  - Idempotence, Hermitian symmetry, complementary sum `P_bot(W) + P_top(-W) = 1`,
    involution square `(2 • P - 1)^2 = 1`, top-left density block `P_top(W)₁₁ = R`,
    and off-diagonal variance `K * Kᴴ = R * (1 - R)` with `(2 • R - 1)^2 + 4 • (K * Kᴴ) = 1`.
  - Unconditional `Matrix (Fin n) (Fin n) ℂ` and `ℝ` instantiations via
    `(1 + Wᴴ * W).PosDef` and `(1 + W * Wᴴ).PosDef`, plus `trace (graphInvolution) = 0`.
  - Closed Trap T16 non-commutativity witnesses on `2 × 2` and `(2 ⊕ 2) × (2 ⊕ 2)` matrices.
- **CAS-verified identities (external audit artifact):**
  - Concrete `2 × 2` rational checks in
    `scripts/cas/parakahler_odds_berezinian_twinframe_audit.json` (`round_trip_verified: true`).
- **Out-of-scope (not formalized here):**
  - Infinite-dimensional Hilbert-space graph projections and physical state interpretations.
-/

set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators MatrixOrder ComplexOrder

namespace InfoGeometry.PureMath.BlockGraphProjectorInvolution

open InfoGeometry.PureMath.OddsDensityResolventPolar

section AbstractBlockProjectors

variable {R : Type*} [Ring R] [StarRing R] {n : ℕ}

def graphProjectorBot (W U1 : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R :=
  Matrix.fromBlocks U1 (U1 * Wᴴ) (W * U1) (W * U1 * Wᴴ)

def graphProjectorTop (W U2 : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R :=
  Matrix.fromBlocks (Wᴴ * U2 * W) (Wᴴ * U2) (U2 * W) U2

private lemma inv_conj_transpose_eq_self {A U : Matrix (Fin n) (Fin n) R}
    (hA : Aᴴ = A) (hUr : A * U = 1) : Uᴴ = U := by
  have hUr' : Uᴴ * A = 1 := by
    calc
      Uᴴ * A = Uᴴ * Aᴴ := by rw [hA]
      _ = (A * U)ᴴ := (Matrix.conjTranspose_mul A U).symm
      _ = 1 := by rw [hUr, Matrix.conjTranspose_one]
  calc
    Uᴴ = Uᴴ * (A * U) := by rw [hUr, mul_one]
    _ = (Uᴴ * A) * U := by rw [mul_assoc]
    _ = U := by rw [hUr', one_mul]

private lemma one_add_co_gram_herm (W : Matrix (Fin n) (Fin n) R) :
    (1 + W * Wᴴ)ᴴ = 1 + W * Wᴴ := by
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]

theorem push_through_resolvent {W U1 U2 : Matrix (Fin n) (Fin n) R}
    (hU1l : U1 * (1 + Wᴴ * W) = 1) (hU1r : (1 + Wᴴ * W) * U1 = 1)
    (hU2l : U2 * (1 + W * Wᴴ) = 1) (hU2r : (1 + W * Wᴴ) * U2 = 1) :
    W * U1 = U2 * W ∧ Wᴴ * U2 = U1 * Wᴴ := by
  have hW : W * (1 + Wᴴ * W) = (1 + W * Wᴴ) * W := by noncomm_ring
  have hWh : Wᴴ * (1 + W * Wᴴ) = (1 + Wᴴ * W) * Wᴴ := by noncomm_ring
  have h1 : W * U1 = U2 * W := by
    calc
      W * U1 = (U2 * (1 + W * Wᴴ)) * (W * U1) := by rw [hU2l, one_mul]
      _ = U2 * (((1 + W * Wᴴ) * W) * U1) := by simp only [mul_assoc]
      _ = U2 * ((W * (1 + Wᴴ * W)) * U1) := by rw [← hW]
      _ = U2 * (W * ((1 + Wᴴ * W) * U1)) := by simp only [mul_assoc]
      _ = U2 * W := by rw [hU1r, mul_one]
  have h2 : Wᴴ * U2 = U1 * Wᴴ := by
    calc
      Wᴴ * U2 = (U1 * (1 + Wᴴ * W)) * (Wᴴ * U2) := by rw [hU1l, one_mul]
      _ = U1 * (((1 + Wᴴ * W) * Wᴴ) * U2) := by simp only [mul_assoc]
      _ = U1 * ((Wᴴ * (1 + W * Wᴴ)) * U2) := by rw [← hWh]
      _ = U1 * (Wᴴ * ((1 + W * Wᴴ) * U2)) := by simp only [mul_assoc]
      _ = U1 * Wᴴ := by rw [hU2r, mul_one]
  exact ⟨h1, h2⟩

theorem graph_projector_bot_idempotent {W U1 : Matrix (Fin n) (Fin n) R}
    (hU1l : U1 * (1 + Wᴴ * W) = 1) :
    graphProjectorBot W U1 * graphProjectorBot W U1 = graphProjectorBot W U1 := by
  unfold graphProjectorBot
  rw [Matrix.fromBlocks_multiply]
  have hb11 : U1 * U1 + (U1 * Wᴴ) * (W * U1) = U1 := by
    calc
      U1 * U1 + (U1 * Wᴴ) * (W * U1) = (U1 * (1 + Wᴴ * W)) * U1 := by noncomm_ring
      _ = U1 := by rw [hU1l, one_mul]
  have hb12 : U1 * (U1 * Wᴴ) + (U1 * Wᴴ) * (W * U1 * Wᴴ) = U1 * Wᴴ := by
    calc
      U1 * (U1 * Wᴴ) + (U1 * Wᴴ) * (W * U1 * Wᴴ) =
          (U1 * (1 + Wᴴ * W)) * (U1 * Wᴴ) := by noncomm_ring
      _ = U1 * Wᴴ := by rw [hU1l, one_mul]
  have hb21 : (W * U1) * U1 + (W * U1 * Wᴴ) * (W * U1) = W * U1 := by
    calc
      (W * U1) * U1 + (W * U1 * Wᴴ) * (W * U1) =
          W * ((U1 * (1 + Wᴴ * W)) * U1) := by noncomm_ring
      _ = W * U1 := by rw [hU1l, one_mul]
  have hb22 : (W * U1) * (U1 * Wᴴ) + (W * U1 * Wᴴ) * (W * U1 * Wᴴ) = W * U1 * Wᴴ := by
    calc
      (W * U1) * (U1 * Wᴴ) + (W * U1 * Wᴴ) * (W * U1 * Wᴴ) =
          W * ((U1 * (1 + Wᴴ * W)) * U1) * Wᴴ := by noncomm_ring
      _ = W * U1 * Wᴴ := by rw [hU1l, one_mul]
  rw [hb11, hb12, hb21, hb22]

theorem graph_projector_top_idempotent {W U2 : Matrix (Fin n) (Fin n) R}
    (hU2l : U2 * (1 + W * Wᴴ) = 1) :
    graphProjectorTop W U2 * graphProjectorTop W U2 = graphProjectorTop W U2 := by
  unfold graphProjectorTop
  rw [Matrix.fromBlocks_multiply]
  have hb11 : (Wᴴ * U2 * W) * (Wᴴ * U2 * W) + (Wᴴ * U2) * (U2 * W) = Wᴴ * U2 * W := by
    calc
      (Wᴴ * U2 * W) * (Wᴴ * U2 * W) + (Wᴴ * U2) * (U2 * W) =
          Wᴴ * ((U2 * (1 + W * Wᴴ)) * U2) * W := by noncomm_ring
      _ = Wᴴ * U2 * W := by rw [hU2l, one_mul]
  have hb12 : (Wᴴ * U2 * W) * (Wᴴ * U2) + (Wᴴ * U2) * U2 = Wᴴ * U2 := by
    calc
      (Wᴴ * U2 * W) * (Wᴴ * U2) + (Wᴴ * U2) * U2 =
          Wᴴ * ((U2 * (1 + W * Wᴴ)) * U2) := by noncomm_ring
      _ = Wᴴ * U2 := by rw [hU2l, one_mul]
  have hb21 : (U2 * W) * (Wᴴ * U2 * W) + U2 * (U2 * W) = U2 * W := by
    calc
      (U2 * W) * (Wᴴ * U2 * W) + U2 * (U2 * W) =
          (U2 * (1 + W * Wᴴ)) * (U2 * W) := by noncomm_ring
      _ = U2 * W := by rw [hU2l, one_mul]
  have hb22 : (U2 * W) * (Wᴴ * U2) + U2 * U2 = U2 := by
    calc
      (U2 * W) * (Wᴴ * U2) + U2 * U2 = (U2 * (1 + W * Wᴴ)) * U2 := by noncomm_ring
      _ = U2 := by rw [hU2l, one_mul]
  rw [hb11, hb12, hb21, hb22]

theorem graph_projector_bot_hermitian {W U1 : Matrix (Fin n) (Fin n) R}
    (hU1 : U1ᴴ = U1) :
    (graphProjectorBot W U1)ᴴ = graphProjectorBot W U1 := by
  unfold graphProjectorBot
  rw [Matrix.fromBlocks_conjTranspose]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hU1, mul_assoc]

theorem graph_projector_top_hermitian {W U2 : Matrix (Fin n) (Fin n) R}
    (hU2 : U2ᴴ = U2) :
    (graphProjectorTop W U2)ᴴ = graphProjectorTop W U2 := by
  unfold graphProjectorTop
  rw [Matrix.fromBlocks_conjTranspose]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hU2, mul_assoc]

theorem graph_projector_bot_add_top_neg {W U1 U2 : Matrix (Fin n) (Fin n) R}
    (hU1l : U1 * (1 + Wᴴ * W) = 1) (hU1r : (1 + Wᴴ * W) * U1 = 1)
    (hU2l : U2 * (1 + W * Wᴴ) = 1) (hU2r : (1 + W * Wᴴ) * U2 = 1) :
    graphProjectorBot W U1 + graphProjectorTop (-W) U2 = 1 := by
  have hpt := push_through_resolvent hU1l hU1r hU2l hU2r
  have hWU : W * U1 = U2 * W := hpt.1
  have hWhU : Wᴴ * U2 = U1 * Wᴴ := hpt.2
  unfold graphProjectorBot graphProjectorTop
  rw [Matrix.fromBlocks_add, Matrix.conjTranspose_neg, ← Matrix.fromBlocks_one]
  have hb11 : U1 + (-Wᴴ) * U2 * (-W) = 1 := by
    calc
      U1 + (-Wᴴ) * U2 * (-W) = U1 + (Wᴴ * U2) * W := by noncomm_ring
      _ = U1 + (U1 * Wᴴ) * W := by rw [hWhU]
      _ = U1 * (1 + Wᴴ * W) := by noncomm_ring
      _ = 1 := hU1l
  have hb12 : U1 * Wᴴ + (-Wᴴ) * U2 = 0 := by
    calc
      U1 * Wᴴ + (-Wᴴ) * U2 = U1 * Wᴴ - Wᴴ * U2 := by noncomm_ring
      _ = 0 := by rw [hWhU, sub_self]
  have hb21 : W * U1 + U2 * (-W) = 0 := by
    calc
      W * U1 + U2 * (-W) = W * U1 - U2 * W := by noncomm_ring
      _ = 0 := by rw [hWU, sub_self]
  have hb22 : W * U1 * Wᴴ + U2 = 1 := by
    calc
      W * U1 * Wᴴ + U2 = W * (U1 * Wᴴ) + U2 := by rw [mul_assoc]
      _ = W * (Wᴴ * U2) + U2 := by rw [hWhU]
      _ = (1 + W * Wᴴ) * U2 := by noncomm_ring
      _ = 1 := hU2r
  rw [hb11, hb12, hb21, hb22]

omit [StarRing R] in
theorem graph_involution_sq_eq_one
    {P : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R} (hP : P * P = P) :
    (2 • P - 1) * (2 • P - 1) = 1 := by
  rw [two_smul]
  calc
    (P + P - 1) * (P + P - 1) =
        (P * P + P * P + P * P + P * P) - (P + P + P + P) + 1 := by noncomm_ring
    _ = (P + P + P + P) - (P + P + P + P) + 1 := by rw [hP]
    _ = 1 := by noncomm_ring

theorem graph_involution_hermitian
    {P : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R} (hP : Pᴴ = P) :
    (2 • P - 1)ᴴ = 2 • P - 1 := by
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, two_smul,
    Matrix.conjTranspose_add, hP]

theorem graph_projector_top_block11_eq_density {W U1 U2 : Matrix (Fin n) (Fin n) R}
    (hU1l : U1 * (1 + Wᴴ * W) = 1) (hU1r : (1 + Wᴴ * W) * U1 = 1)
    (hU2l : U2 * (1 + W * Wᴴ) = 1) (hU2r : (1 + W * Wᴴ) * U2 = 1) :
    (graphProjectorTop W U2).toBlocks₁₁ = Wᴴ * W * U1 := by
  have hWU : W * U1 = U2 * W := (push_through_resolvent hU1l hU1r hU2l hU2r).1
  unfold graphProjectorTop
  rw [Matrix.toBlocks_fromBlocks₁₁, mul_assoc, ← hWU, ← mul_assoc]

theorem off_diag_block_mul_adj_eq_density_one_sub {W U1 U2 : Matrix (Fin n) (Fin n) R}
    (hU1l : U1 * (1 + Wᴴ * W) = 1) (hU1r : (1 + Wᴴ * W) * U1 = 1)
    (hU2l : U2 * (1 + W * Wᴴ) = 1) (hU2r : (1 + W * Wᴴ) * U2 = 1) :
    let K := Wᴴ * U2
    let D := Wᴴ * W * U1
    K * Kᴴ = D * (1 - D) ∧ (2 • D - 1) * (2 • D - 1) + 4 • (K * Kᴴ) = 1 := by
  have hpt := push_through_resolvent hU1l hU1r hU2l hU2r
  have hU2h : U2ᴴ = U2 := inv_conj_transpose_eq_self (one_add_co_gram_herm W) hU2r
  have hK : (Wᴴ * U2) * (Wᴴ * U2)ᴴ = (Wᴴ * W * U1) * (1 - Wᴴ * W * U1) := by
    have hKh : (Wᴴ * U2)ᴴ = U2 * W := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hU2h]
    calc
      (Wᴴ * U2) * (Wᴴ * U2)ᴴ = (Wᴴ * U2) * (U2 * W) := by rw [hKh]
      _ = (U1 * Wᴴ) * (W * U1) := by rw [hpt.2, ← hpt.1]
      _ = U1 * (Wᴴ * W) * U1 := by simp only [mul_assoc]
      _ = (Wᴴ * W * U1) * (1 - Wᴴ * W * U1) :=
        resolvent_variance_eq_density_one_sub hU1l hU1r
  refine ⟨hK, ?_⟩
  have h4 : ∀ X : Matrix (Fin n) (Fin n) R, (4 : ℕ) • X = X + X + X + X := fun X => by
    rw [show (4 : ℕ) = 1 + 1 + 1 + 1 from rfl, add_nsmul, add_nsmul, add_nsmul, one_nsmul,
      add_assoc, add_assoc]
  rw [hK, two_smul, h4]
  set D := Wᴴ * W * U1
  calc
    (D + D - 1) * (D + D - 1) + (D * (1 - D) + D * (1 - D) + D * (1 - D) + D * (1 - D)) =
        1 := by noncomm_ring

end AbstractBlockProjectors

section TraceAndMatrixInstantiations

section CommRingTrace

variable {R : Type*} [CommRing R] [StarRing R] {n : ℕ}

omit [StarRing R] in
private lemma trace_from_blocks (A B C D : Matrix (Fin n) (Fin n) R) :
    Matrix.trace (Matrix.fromBlocks A B C D) = Matrix.trace A + Matrix.trace D := by
  simp only [Matrix.trace, Matrix.diag, Matrix.fromBlocks]
  rw [Fintype.sum_sum_type]
  rfl

theorem graph_proj_bot_trace {W U1 : Matrix (Fin n) (Fin n) R}
    (hU1r : (1 + Wᴴ * W) * U1 = 1) :
    Matrix.trace (graphProjectorBot W U1) = (n : R) := by
  unfold graphProjectorBot
  rw [trace_from_blocks]
  have hcyc : Matrix.trace (W * U1 * Wᴴ) = Matrix.trace (Wᴴ * W * U1) := by
    rw [Matrix.trace_mul_comm (W * U1) Wᴴ, ← mul_assoc]
  rw [hcyc, ← Matrix.trace_add]
  have hsum : U1 + Wᴴ * W * U1 = 1 := by
    calc
      U1 + Wᴴ * W * U1 = (1 + Wᴴ * W) * U1 := by noncomm_ring
      _ = 1 := hU1r
  rw [hsum, Matrix.trace_one, Fintype.card_fin]

theorem graph_proj_top_trace {W U2 : Matrix (Fin n) (Fin n) R}
    (hU2r : (1 + W * Wᴴ) * U2 = 1) :
    Matrix.trace (graphProjectorTop W U2) = (n : R) := by
  unfold graphProjectorTop
  rw [trace_from_blocks]
  have hcyc : Matrix.trace (Wᴴ * U2 * W) = Matrix.trace (W * Wᴴ * U2) := by
    rw [Matrix.trace_mul_comm (Wᴴ * U2) W, ← mul_assoc]
  rw [hcyc, ← Matrix.trace_add]
  have hsum : W * Wᴴ * U2 + U2 = 1 := by
    calc
      W * Wᴴ * U2 + U2 = (1 + W * Wᴴ) * U2 := by noncomm_ring
      _ = 1 := hU2r
  rw [hsum, Matrix.trace_one, Fintype.card_fin]

omit [StarRing R] in
theorem graph_involution_trace_zero_of_trace
    {P : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R}
    (hP : Matrix.trace P = (n : R)) :
    Matrix.trace (2 • P - 1) = 0 := by
  rw [Matrix.trace_sub, two_smul, Matrix.trace_add, hP, Matrix.trace_one,
    Fintype.card_sum, Fintype.card_fin, Nat.cast_add, sub_self]

end CommRingTrace

variable {n : ℕ}

def coGramMatrix (W : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  W * Wᴴ

def realCoGramMatrix (W : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  W * Wᵀ

theorem co_gram_pos_semidef (W : Matrix (Fin n) (Fin n) ℂ) :
    (coGramMatrix W).PosSemidef :=
  Matrix.posSemidef_self_mul_conjTranspose W

theorem real_co_gram_pos_semidef (W : Matrix (Fin n) (Fin n) ℝ) :
    (realCoGramMatrix W).PosSemidef := by
  change (W * Wᵀ).PosSemidef
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose W

theorem pos_def_one_add_co_gram (W : Matrix (Fin n) (Fin n) ℂ) :
    (1 + coGramMatrix W).PosDef :=
  pos_def_one_add_pos_semidef_complex (co_gram_pos_semidef W)

theorem pos_def_one_add_real_co_gram (W : Matrix (Fin n) (Fin n) ℝ) :
    (1 + realCoGramMatrix W).PosDef :=
  pos_def_one_add_pos_semidef_real (real_co_gram_pos_semidef W)

private lemma inv_mul_self_c {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.PosDef) :
    M⁻¹ * M = 1 :=
  Matrix.nonsing_inv_mul M (Matrix.isUnit_iff_isUnit_det M |>.mp hM.isUnit)

private lemma mul_inv_self_c {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.PosDef) :
    M * M⁻¹ = 1 :=
  Matrix.mul_nonsing_inv M (Matrix.isUnit_iff_isUnit_det M |>.mp hM.isUnit)

private lemma inv_mul_self_r {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    M⁻¹ * M = 1 :=
  Matrix.nonsing_inv_mul M (Matrix.isUnit_iff_isUnit_det M |>.mp hM.isUnit)

private lemma mul_inv_self_r {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    M * M⁻¹ = 1 :=
  Matrix.mul_nonsing_inv M (Matrix.isUnit_iff_isUnit_det M |>.mp hM.isUnit)

def graphProjBot (W : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  graphProjectorBot W (1 + gramMatrix W)⁻¹

def graphProjTop (W : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  graphProjectorTop W (1 + coGramMatrix W)⁻¹

def graphInvolutionBot (W : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  2 • graphProjBot W - 1

def graphInvolutionTop (W : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  2 • graphProjTop W - 1

def realGraphProjBot (W : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  graphProjectorBot W (1 + realGramMatrix W)⁻¹

def realGraphProjTop (W : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  graphProjectorTop W (1 + realCoGramMatrix W)⁻¹

def realGraphInvolutionBot (W : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  2 • realGraphProjBot W - 1

def realGraphInvolutionTop (W : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  2 • realGraphProjTop W - 1

theorem graph_proj_bot_idempotent (W : Matrix (Fin n) (Fin n) ℂ) :
    graphProjBot W * graphProjBot W = graphProjBot W :=
  graph_projector_bot_idempotent (inv_mul_self_c (pos_def_one_add_gram W))

theorem graph_proj_top_idempotent (W : Matrix (Fin n) (Fin n) ℂ) :
    graphProjTop W * graphProjTop W = graphProjTop W :=
  graph_projector_top_idempotent (inv_mul_self_c (pos_def_one_add_co_gram W))

theorem graph_proj_bot_hermitian (W : Matrix (Fin n) (Fin n) ℂ) :
    (graphProjBot W)ᴴ = graphProjBot W :=
  graph_projector_bot_hermitian (pos_def_one_add_gram W).inv.isHermitian

theorem graph_proj_top_hermitian (W : Matrix (Fin n) (Fin n) ℂ) :
    (graphProjTop W)ᴴ = graphProjTop W :=
  graph_projector_top_hermitian (pos_def_one_add_co_gram W).inv.isHermitian

theorem graph_proj_bot_add_top_neg (W : Matrix (Fin n) (Fin n) ℂ) :
    graphProjBot W + graphProjTop (-W) = 1 := by
  have hco : coGramMatrix (-W) = coGramMatrix W := by
    simp [coGramMatrix]
  unfold graphProjBot graphProjTop
  rw [hco]
  exact graph_projector_bot_add_top_neg
    (inv_mul_self_c (pos_def_one_add_gram W))
    (mul_inv_self_c (pos_def_one_add_gram W))
    (inv_mul_self_c (pos_def_one_add_co_gram W))
    (mul_inv_self_c (pos_def_one_add_co_gram W))

theorem graph_involution_bot_sq_eq_one (W : Matrix (Fin n) (Fin n) ℂ) :
    graphInvolutionBot W * graphInvolutionBot W = 1 :=
  graph_involution_sq_eq_one (graph_proj_bot_idempotent W)

theorem graph_involution_top_sq_eq_one (W : Matrix (Fin n) (Fin n) ℂ) :
    graphInvolutionTop W * graphInvolutionTop W = 1 :=
  graph_involution_sq_eq_one (graph_proj_top_idempotent W)

theorem graph_involution_bot_hermitian (W : Matrix (Fin n) (Fin n) ℂ) :
    (graphInvolutionBot W)ᴴ = graphInvolutionBot W :=
  graph_involution_hermitian (graph_proj_bot_hermitian W)

theorem graph_involution_top_hermitian (W : Matrix (Fin n) (Fin n) ℂ) :
    (graphInvolutionTop W)ᴴ = graphInvolutionTop W :=
  graph_involution_hermitian (graph_proj_top_hermitian W)

theorem graph_proj_top_to_blocks11_eq_density_of_weight (W : Matrix (Fin n) (Fin n) ℂ) :
    (graphProjTop W).toBlocks₁₁ = densityOfWeight W := by
  exact graph_projector_top_block11_eq_density
    (inv_mul_self_c (pos_def_one_add_gram W))
    (mul_inv_self_c (pos_def_one_add_gram W))
    (inv_mul_self_c (pos_def_one_add_co_gram W))
    (mul_inv_self_c (pos_def_one_add_co_gram W))

theorem graph_proj_top_off_diag_mul_adj (W : Matrix (Fin n) (Fin n) ℂ) :
    (graphProjTop W).toBlocks₁₂ * ((graphProjTop W).toBlocks₁₂)ᴴ =
      densityOfWeight W * (1 - densityOfWeight W) := by
  have h := (off_diag_block_mul_adj_eq_density_one_sub (W := W)
    (inv_mul_self_c (pos_def_one_add_gram W))
    (mul_inv_self_c (pos_def_one_add_gram W))
    (inv_mul_self_c (pos_def_one_add_co_gram W))
    (mul_inv_self_c (pos_def_one_add_co_gram W))).1
  simpa only [graphProjTop, graphProjectorTop, Matrix.toBlocks_fromBlocks₁₂,
    densityOfWeight, gramMatrix, coGramMatrix, mul_assoc] using h

theorem graph_involution_trace_zero (W : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.trace (graphInvolutionTop W) = 0 :=
  graph_involution_trace_zero_of_trace
    (graph_proj_top_trace (mul_inv_self_c (pos_def_one_add_co_gram W)))

theorem graph_involution_bot_trace_zero (W : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.trace (graphInvolutionBot W) = 0 :=
  graph_involution_trace_zero_of_trace
    (graph_proj_bot_trace (mul_inv_self_c (pos_def_one_add_gram W)))

theorem real_graph_proj_bot_idempotent (W : Matrix (Fin n) (Fin n) ℝ) :
    realGraphProjBot W * realGraphProjBot W = realGraphProjBot W := by
  have h1 : (1 + realGramMatrix W)⁻¹ * (1 + Wᴴ * W) = 1 := by
    simpa [realGramMatrix, Matrix.conjTranspose_eq_transpose_of_trivial] using
      inv_mul_self_r (pos_def_one_add_real_gram W)
  exact graph_projector_bot_idempotent h1

theorem real_graph_proj_top_idempotent (W : Matrix (Fin n) (Fin n) ℝ) :
    realGraphProjTop W * realGraphProjTop W = realGraphProjTop W := by
  have h1 : (1 + realCoGramMatrix W)⁻¹ * (1 + W * Wᴴ) = 1 := by
    simpa [realCoGramMatrix, Matrix.conjTranspose_eq_transpose_of_trivial] using
      inv_mul_self_r (pos_def_one_add_real_co_gram W)
  exact graph_projector_top_idempotent h1

theorem real_graph_proj_bot_symm (W : Matrix (Fin n) (Fin n) ℝ) :
    (realGraphProjBot W)ᵀ = realGraphProjBot W := by
  have hH : ((1 + realGramMatrix W)⁻¹)ᴴ = (1 + realGramMatrix W)⁻¹ :=
    (pos_def_one_add_real_gram W).inv.isHermitian
  unfold realGraphProjBot
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    graph_projector_bot_hermitian hH

theorem real_graph_proj_top_symm (W : Matrix (Fin n) (Fin n) ℝ) :
    (realGraphProjTop W)ᵀ = realGraphProjTop W := by
  have hH : ((1 + realCoGramMatrix W)⁻¹)ᴴ = (1 + realCoGramMatrix W)⁻¹ :=
    (pos_def_one_add_real_co_gram W).inv.isHermitian
  unfold realGraphProjTop
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    graph_projector_top_hermitian hH

theorem real_graph_proj_bot_add_top_neg (W : Matrix (Fin n) (Fin n) ℝ) :
    realGraphProjBot W + realGraphProjTop (-W) = 1 := by
  have hco : realCoGramMatrix (-W) = realCoGramMatrix W := by
    simp [realCoGramMatrix]
  unfold realGraphProjBot realGraphProjTop
  rw [hco]
  have h1l : (1 + realGramMatrix W)⁻¹ * (1 + Wᴴ * W) = 1 := by
    simpa [realGramMatrix, Matrix.conjTranspose_eq_transpose_of_trivial] using
      inv_mul_self_r (pos_def_one_add_real_gram W)
  have h1r : (1 + Wᴴ * W) * (1 + realGramMatrix W)⁻¹ = 1 := by
    simpa [realGramMatrix, Matrix.conjTranspose_eq_transpose_of_trivial] using
      mul_inv_self_r (pos_def_one_add_real_gram W)
  have h2l : (1 + realCoGramMatrix W)⁻¹ * (1 + W * Wᴴ) = 1 := by
    simpa [realCoGramMatrix, Matrix.conjTranspose_eq_transpose_of_trivial] using
      inv_mul_self_r (pos_def_one_add_real_co_gram W)
  have h2r : (1 + W * Wᴴ) * (1 + realCoGramMatrix W)⁻¹ = 1 := by
    simpa [realCoGramMatrix, Matrix.conjTranspose_eq_transpose_of_trivial] using
      mul_inv_self_r (pos_def_one_add_real_co_gram W)
  exact graph_projector_bot_add_top_neg h1l h1r h2l h2r

theorem real_graph_involution_bot_sq_eq_one (W : Matrix (Fin n) (Fin n) ℝ) :
    realGraphInvolutionBot W * realGraphInvolutionBot W = 1 :=
  graph_involution_sq_eq_one (real_graph_proj_bot_idempotent W)

theorem real_graph_involution_top_sq_eq_one (W : Matrix (Fin n) (Fin n) ℝ) :
    realGraphInvolutionTop W * realGraphInvolutionTop W = 1 :=
  graph_involution_sq_eq_one (real_graph_proj_top_idempotent W)

theorem real_graph_involution_bot_symm (W : Matrix (Fin n) (Fin n) ℝ) :
    (realGraphInvolutionBot W)ᵀ = realGraphInvolutionBot W := by
  have hH : (realGraphProjBot W)ᴴ = realGraphProjBot W := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using real_graph_proj_bot_symm W
  have h1 : (realGraphInvolutionBot W)ᴴ = realGraphInvolutionBot W :=
    graph_involution_hermitian hH
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using h1

theorem real_graph_involution_top_symm (W : Matrix (Fin n) (Fin n) ℝ) :
    (realGraphInvolutionTop W)ᵀ = realGraphInvolutionTop W := by
  have hH : (realGraphProjTop W)ᴴ = realGraphProjTop W := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using real_graph_proj_top_symm W
  have h1 : (realGraphInvolutionTop W)ᴴ = realGraphInvolutionTop W :=
    graph_involution_hermitian hH
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using h1

theorem real_graph_proj_top_to_blocks11_eq_real_density_of_weight
    (W : Matrix (Fin n) (Fin n) ℝ) :
    (realGraphProjTop W).toBlocks₁₁ = realDensityOfWeight W := by
  have h1l : (1 + realGramMatrix W)⁻¹ * (1 + Wᴴ * W) = 1 := by
    simpa [realGramMatrix, Matrix.conjTranspose_eq_transpose_of_trivial] using
      inv_mul_self_r (pos_def_one_add_real_gram W)
  have h1r : (1 + Wᴴ * W) * (1 + realGramMatrix W)⁻¹ = 1 := by
    simpa [realGramMatrix, Matrix.conjTranspose_eq_transpose_of_trivial] using
      mul_inv_self_r (pos_def_one_add_real_gram W)
  have h2l : (1 + realCoGramMatrix W)⁻¹ * (1 + W * Wᴴ) = 1 := by
    simpa [realCoGramMatrix, Matrix.conjTranspose_eq_transpose_of_trivial] using
      inv_mul_self_r (pos_def_one_add_real_co_gram W)
  have h2r : (1 + W * Wᴴ) * (1 + realCoGramMatrix W)⁻¹ = 1 := by
    simpa [realCoGramMatrix, Matrix.conjTranspose_eq_transpose_of_trivial] using
      mul_inv_self_r (pos_def_one_add_real_co_gram W)
  unfold realGraphProjTop
  simpa [realDensityOfWeight, realGramMatrix, Matrix.conjTranspose_eq_transpose_of_trivial] using
    graph_projector_top_block11_eq_density h1l h1r h2l h2r

theorem real_graph_involution_trace_zero (W : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.trace (realGraphInvolutionTop W) = 0 := by
  have h2r : (1 + W * Wᴴ) * (1 + realCoGramMatrix W)⁻¹ = 1 := by
    simpa [realCoGramMatrix, Matrix.conjTranspose_eq_transpose_of_trivial] using
      mul_inv_self_r (pos_def_one_add_real_co_gram W)
  exact graph_involution_trace_zero_of_trace (graph_proj_top_trace h2r)

theorem real_graph_involution_bot_trace_zero (W : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.trace (realGraphInvolutionBot W) = 0 := by
  have h1r : (1 + Wᴴ * W) * (1 + realGramMatrix W)⁻¹ = 1 := by
    simpa [realGramMatrix, Matrix.conjTranspose_eq_transpose_of_trivial] using
      mul_inv_self_r (pos_def_one_add_real_gram W)
  exact graph_involution_trace_zero_of_trace (graph_proj_bot_trace h1r)

end TraceAndMatrixInstantiations

section NoncommutativityWitnesses

theorem block_mat2_real_noncomm :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A :=
  mat2_real_noncomm

theorem block_mat2_complex_noncomm :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A :=
  mat2_complex_noncomm

theorem block_sum2_real_noncomm :
    ∃ A B : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ, A * B ≠ B * A := by
  let A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := Matrix.fromBlocks !![0, 1; 0, 0] 0 0 0
  let B : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := Matrix.fromBlocks !![1, 0; 0, 0] 0 0 0
  refine ⟨A, B, ?_⟩
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ =>
    M (Sum.inl 0) (Sum.inl 1)) h
  simp [A, B, Matrix.mul_apply, Fin.sum_univ_two] at h01

theorem block_sum2_complex_noncomm :
    ∃ A B : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ, A * B ≠ B * A := by
  let A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ := Matrix.fromBlocks !![0, 1; 0, 0] 0 0 0
  let B : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ := Matrix.fromBlocks !![1, 0; 0, 0] 0 0 0
  refine ⟨A, B, ?_⟩
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ =>
    M (Sum.inl 0) (Sum.inl 1)) h
  simp [A, B, Matrix.mul_apply, Fin.sum_univ_two] at h01

private lemma inv_diag_two_one_c :
    (!![(2 : ℂ), 0; 0, 1])⁻¹ = !![(1 / 2 : ℂ), 0; 0, 1] := by
  have hM : (!![(2 : ℂ), 0; 0, 1]).PosDef := by
    have hG : !![(2 : ℂ), 0; 0, 1] = 1 + gramMatrix !![(1 : ℂ), 0; 0, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [gramMatrix, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hG]
    exact pos_def_one_add_gram _
  have hl : (!![(2 : ℂ), 0; 0, 1])⁻¹ * !![(2 : ℂ), 0; 0, 1] = 1 :=
    Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hM.isUnit)
  have hr : !![(2 : ℂ), 0; 0, 1] * !![(1 / 2 : ℂ), 0; 0, 1] = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  calc
    (!![(2 : ℂ), 0; 0, 1])⁻¹ = (!![(2 : ℂ), 0; 0, 1])⁻¹ *
        (!![(2 : ℂ), 0; 0, 1] * !![(1 / 2 : ℂ), 0; 0, 1]) := by rw [hr, mul_one]
    _ = ((!![(2 : ℂ), 0; 0, 1])⁻¹ * !![(2 : ℂ), 0; 0, 1]) *
        !![(1 / 2 : ℂ), 0; 0, 1] := by rw [mul_assoc]
    _ = !![(1 / 2 : ℂ), 0; 0, 1] := by rw [hl, one_mul]

private lemma inv_diag_two_one_r :
    (!![(2 : ℝ), 0; 0, 1])⁻¹ = !![(1 / 2 : ℝ), 0; 0, 1] := by
  have hM : (!![(2 : ℝ), 0; 0, 1]).PosDef := by
    have hG : !![(2 : ℝ), 0; 0, 1] = 1 + realGramMatrix !![(1 : ℝ), 0; 0, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [realGramMatrix, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hG]
    exact pos_def_one_add_real_gram _
  have hl : (!![(2 : ℝ), 0; 0, 1])⁻¹ * !![(2 : ℝ), 0; 0, 1] = 1 :=
    Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hM.isUnit)
  have hr : !![(2 : ℝ), 0; 0, 1] * !![(1 / 2 : ℝ), 0; 0, 1] = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  calc
    (!![(2 : ℝ), 0; 0, 1])⁻¹ = (!![(2 : ℝ), 0; 0, 1])⁻¹ *
        (!![(2 : ℝ), 0; 0, 1] * !![(1 / 2 : ℝ), 0; 0, 1]) := by rw [hr, mul_one]
    _ = ((!![(2 : ℝ), 0; 0, 1])⁻¹ * !![(2 : ℝ), 0; 0, 1]) *
        !![(1 / 2 : ℝ), 0; 0, 1] := by rw [mul_assoc]
    _ = !![(1 / 2 : ℝ), 0; 0, 1] := by rw [hl, one_mul]

theorem graph_proj_top_noncomm_witness_complex :
    ∃ W₁ W₂ : Matrix (Fin 2) (Fin 2) ℂ,
      graphProjTop W₁ * graphProjTop W₂ ≠ graphProjTop W₂ * graphProjTop W₁ := by
  let W₁ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
  let W₂ : Matrix (Fin 2) (Fin 2) ℂ := !![0, Complex.I; 0, 0]
  refine ⟨W₁, W₂, ?_⟩
  have h1 : 1 + coGramMatrix W₁ = !![(2 : ℂ), 0; 0, 1] := by
    ext i j
    rw [Matrix.add_apply, Matrix.one_apply, coGramMatrix, Matrix.mul_apply]
    (fin_cases i <;> fin_cases j <;> simp [W₁, Fin.sum_univ_two]); norm_num
  have hU1 : (1 + coGramMatrix W₁)⁻¹ = !![(1 / 2 : ℂ), 0; 0, 1] := by
    rw [h1, inv_diag_two_one_c]
  have h2 : 1 + coGramMatrix W₂ = !![(2 : ℂ), 0; 0, 1] := by
    ext i j
    rw [Matrix.add_apply, Matrix.one_apply, coGramMatrix, Matrix.mul_apply]
    (fin_cases i <;> fin_cases j <;> simp [W₂, Fin.sum_univ_two]); norm_num
  have hU2 : (1 + coGramMatrix W₂)⁻¹ = !![(1 / 2 : ℂ), 0; 0, 1] := by
    rw [h2, inv_diag_two_one_c]
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ =>
    M (Sum.inl 0) (Sum.inl 1)) h
  unfold graphProjTop graphProjectorTop at h01
  rw [hU1, hU2, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply] at h01
  simp [W₁, W₂, Matrix.fromBlocks, Matrix.mul_apply, Fin.sum_univ_two] at h01

theorem graph_proj_top_noncomm_witness_real :
    ∃ W₁ W₂ : Matrix (Fin 2) (Fin 2) ℝ,
      realGraphProjTop W₁ * realGraphProjTop W₂ ≠
        realGraphProjTop W₂ * realGraphProjTop W₁ := by
  let W₁ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
  let W₂ : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
  refine ⟨W₁, W₂, ?_⟩
  have h1 : 1 + realCoGramMatrix W₁ = !![(2 : ℝ), 0; 0, 1] := by
    ext i j
    rw [Matrix.add_apply, Matrix.one_apply, realCoGramMatrix, Matrix.mul_apply]
    (fin_cases i <;> fin_cases j <;> simp [W₁, Fin.sum_univ_two]); norm_num
  have hU1 : (1 + realCoGramMatrix W₁)⁻¹ = !![(1 / 2 : ℝ), 0; 0, 1] := by
    rw [h1, inv_diag_two_one_r]
  have h2 : 1 + realCoGramMatrix W₂ = !![(2 : ℝ), 0; 0, 1] := by
    ext i j
    rw [Matrix.add_apply, Matrix.one_apply, realCoGramMatrix, Matrix.mul_apply]
    (fin_cases i <;> fin_cases j <;> simp [W₂, Fin.sum_univ_two]); norm_num
  have hU2 : (1 + realCoGramMatrix W₂)⁻¹ = !![(1 / 2 : ℝ), 0; 0, 1] := by
    rw [h2, inv_diag_two_one_r]
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ =>
    M (Sum.inl 0) (Sum.inl 1)) h
  unfold realGraphProjTop graphProjectorTop at h01
  rw [hU1, hU2, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply] at h01
  simp [W₁, W₂, Matrix.fromBlocks, Matrix.mul_apply, Fin.sum_univ_two] at h01

end NoncommutativityWitnesses

end InfoGeometry.PureMath.BlockGraphProjectorInvolution

end

#print axioms InfoGeometry.PureMath.BlockGraphProjectorInvolution.push_through_resolvent
#print axioms InfoGeometry.PureMath.BlockGraphProjectorInvolution.graph_projector_bot_idempotent
#print axioms InfoGeometry.PureMath.BlockGraphProjectorInvolution.graph_projector_top_idempotent
#print axioms InfoGeometry.PureMath.BlockGraphProjectorInvolution.graph_projector_bot_hermitian
#print axioms InfoGeometry.PureMath.BlockGraphProjectorInvolution.graph_projector_top_hermitian
#print axioms InfoGeometry.PureMath.BlockGraphProjectorInvolution.graph_projector_bot_add_top_neg
#print axioms InfoGeometry.PureMath.BlockGraphProjectorInvolution.graph_involution_sq_eq_one
#print axioms InfoGeometry.PureMath.BlockGraphProjectorInvolution.graph_projector_top_block11_eq_density
#print axioms InfoGeometry.PureMath.BlockGraphProjectorInvolution.off_diag_block_mul_adj_eq_density_one_sub
#print axioms InfoGeometry.PureMath.BlockGraphProjectorInvolution.graph_proj_top_to_blocks11_eq_density_of_weight
#print axioms InfoGeometry.PureMath.BlockGraphProjectorInvolution.graph_involution_trace_zero
#print axioms InfoGeometry.PureMath.BlockGraphProjectorInvolution.graph_involution_bot_trace_zero
#print axioms InfoGeometry.PureMath.BlockGraphProjectorInvolution.real_graph_involution_trace_zero
#print axioms InfoGeometry.PureMath.BlockGraphProjectorInvolution.graph_proj_top_noncomm_witness_complex
#print axioms InfoGeometry.PureMath.BlockGraphProjectorInvolution.graph_proj_top_noncomm_witness_real
