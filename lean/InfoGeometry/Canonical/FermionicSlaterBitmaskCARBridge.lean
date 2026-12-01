/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Physics.SplitCliffordAlgebras
import InfoGeometry.NCG.PeirceProjectorSpectralBounds
import Mathlib.Tactic.NoncommRing

/-!
# One-mode CAR projectors and the generalized HFB density criterion

Reuses `SplitClifford.CARPair` instead of a new CAR structure, and the existing
`PeirceProjectorSpectralBounds` block-projector owner for the real consumer.

* For a CAR pair in an arbitrary (noncommutative) ring, `N = a† a` and
  `Ñ = a a†` are complementary orthogonal idempotents.
* For matrices `ρ κ` over a commutative star ring, with entrywise conjugation
  `X̄ = X.map star`, the generalized density
  `ℛ = [[ρ, κ], [-κ̄, 1 - ρ̄]]` is idempotent iff
  `ρ - ρ² = -(κ κ̄)` and `ρ κ = κ ρ̄`.
  No symmetry of `ρ` or skewness of `κ` is needed for this equivalence; with
  `ρ` Hermitian and `κ` skew it is the usual `ρ - ρ² = κ κ†`, `ρ κ = κ ρᵀ`.
  The matrices `ρ`, `κ` need not commute with each other.

The bitmask/Pfaffian computational tiers are not formalized here.
-/

noncomputable section

open Matrix

namespace InfoGeometry.Canonical.FermionicSlaterBitmaskCARBridge

section CAR

variable {B : Type*} [Ring B]

open SplitClifford

theorem car_cre_ann_cre (C : CARPair B) : C.cre * C.ann * C.cre = C.cre := by
  calc C.cre * C.ann * C.cre
      = C.cre * (C.ann * C.cre + C.cre * C.ann) - (C.cre * C.cre) * C.ann := by noncomm_ring
    _ = C.cre := by rw [C.anti, C.cre_sq]; noncomm_ring

theorem car_ann_cre_ann (C : CARPair B) : C.ann * C.cre * C.ann = C.ann := by
  calc C.ann * C.cre * C.ann
      = (C.ann * C.cre + C.cre * C.ann) * C.ann - C.cre * (C.ann * C.ann) := by noncomm_ring
    _ = C.ann := by rw [C.anti, C.ann_sq]; noncomm_ring

/-- Particle number `a† a` and hole number `a a†` are complementary orthogonal idempotents. -/
theorem car_number_hole_idempotents (C : CARPair B) :
    (C.cre * C.ann) * (C.cre * C.ann) = C.cre * C.ann ∧
    (C.ann * C.cre) * (C.ann * C.cre) = C.ann * C.cre ∧
    C.cre * C.ann + C.ann * C.cre = 1 ∧
    (C.cre * C.ann) * (C.ann * C.cre) = 0 ∧
    (C.ann * C.cre) * (C.cre * C.ann) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · calc (C.cre * C.ann) * (C.cre * C.ann) = (C.cre * C.ann * C.cre) * C.ann := by noncomm_ring
      _ = C.cre * C.ann := by rw [car_cre_ann_cre]
  · calc (C.ann * C.cre) * (C.ann * C.cre) = (C.ann * C.cre * C.ann) * C.cre := by noncomm_ring
      _ = C.ann * C.cre := by rw [car_ann_cre_ann]
  · rw [add_comm]; exact C.anti
  · calc (C.cre * C.ann) * (C.ann * C.cre) = C.cre * (C.ann * C.ann) * C.cre := by noncomm_ring
      _ = 0 := by rw [C.ann_sq]; noncomm_ring
  · calc (C.ann * C.cre) * (C.cre * C.ann) = C.ann * (C.cre * C.cre) * C.ann := by noncomm_ring
      _ = 0 := by rw [C.cre_sq]; noncomm_ring

/-- The concrete one-mode matrix seed of the existing owner satisfies the projector laws. -/
theorem carPair_matrix_number_idempotent :
    (carPair_matrix.cre * carPair_matrix.ann) * (carPair_matrix.cre * carPair_matrix.ann) =
      carPair_matrix.cre * carPair_matrix.ann :=
  (car_number_hole_idempotents carPair_matrix).1

end CAR

section HFB

variable {n K : Type*} [Fintype n] [DecidableEq n] [CommRing K] [StarRing K]

/-- Entrywise conjugate of a matrix. -/
def conjEntries (X : Matrix n n K) : Matrix n n K := X.map (starRingEnd K)

omit [Fintype n] [DecidableEq n] in
@[simp] theorem conjEntries_conjEntries (X : Matrix n n K) : conjEntries (conjEntries X) = X := by
  ext i j; simp [conjEntries]

@[simp] theorem conjEntries_mul (X Y : Matrix n n K) :
    conjEntries (X * Y) = conjEntries X * conjEntries Y := by
  simp [conjEntries, Matrix.map_mul]

omit [Fintype n] in
@[simp] theorem conjEntries_one : conjEntries (1 : Matrix n n K) = 1 := by
  simp [conjEntries]

omit [Fintype n] [DecidableEq n] in
@[simp] theorem conjEntries_sub (X Y : Matrix n n K) :
    conjEntries (X - Y) = conjEntries X - conjEntries Y := by
  simp [conjEntries, Matrix.map_sub]

omit [Fintype n] [DecidableEq n] in
@[simp] theorem conjEntries_neg (X : Matrix n n K) : conjEntries (-X) = -conjEntries X := by
  simp [conjEntries, Matrix.map_neg]

omit [Fintype n] [DecidableEq n] in
theorem conjEntries_injective : Function.Injective (conjEntries (n := n) (K := K)) := by
  intro X Y h
  simpa using congrArg conjEntries h

/-- Generalized HFB density `ℛ = [[ρ, κ], [-κ̄, 1 - ρ̄]]`. -/
def hfbDensity (ρ κ : Matrix n n K) : Matrix (n ⊕ n) (n ⊕ n) K :=
  Matrix.fromBlocks ρ κ (-conjEntries κ) (1 - conjEntries ρ)

/-- Exact idempotency criterion for the generalized HFB density. -/
theorem hfbDensity_idempotent_iff (ρ κ : Matrix n n K) :
    hfbDensity ρ κ * hfbDensity ρ κ = hfbDensity ρ κ ↔
      (ρ - ρ * ρ = -(κ * conjEntries κ) ∧ ρ * κ = κ * conjEntries ρ) := by
  unfold hfbDensity
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_inj]
  have eTL : ρ * ρ + κ * -conjEntries κ = ρ ↔ ρ - ρ * ρ = -(κ * conjEntries κ) := by
    constructor <;> intro h
    · rw [← sub_eq_zero] at h ⊢; rw [← neg_eq_zero, ← h]; noncomm_ring
    · rw [← sub_eq_zero] at h ⊢; rw [← neg_eq_zero, ← h]; noncomm_ring
  have eTR : ρ * κ + κ * (1 - conjEntries ρ) = κ ↔ ρ * κ = κ * conjEntries ρ := by
    constructor <;> intro h
    · rw [← sub_eq_zero] at h ⊢; rw [← h]; noncomm_ring
    · rw [← sub_eq_zero] at h ⊢; rw [← h]; noncomm_ring
  have eBL : -conjEntries κ * ρ + (1 - conjEntries ρ) * -conjEntries κ = -conjEntries κ ↔
      ρ * κ = κ * conjEntries ρ := by
    rw [← conjEntries_injective.eq_iff (a := ρ * κ)]
    simp only [conjEntries_mul, conjEntries_conjEntries]
    constructor <;> intro h <;> rw [← sub_eq_zero] at h ⊢ <;>
      first | (rw [← h]; noncomm_ring; done) | (rw [← neg_eq_zero, ← h]; noncomm_ring; done)
  have eBR : -conjEntries κ * κ + (1 - conjEntries ρ) * (1 - conjEntries ρ) = 1 - conjEntries ρ ↔
      ρ - ρ * ρ = -(κ * conjEntries κ) := by
    rw [← conjEntries_injective.eq_iff (a := ρ - ρ * ρ)]
    simp only [conjEntries_mul, conjEntries_conjEntries, conjEntries_sub, conjEntries_neg]
    constructor <;> intro h <;> rw [← sub_eq_zero] at h ⊢ <;>
      first | (rw [← h]; noncomm_ring; done) | (rw [← neg_eq_zero, ← h]; noncomm_ring; done)
  rw [eTL, eTR, eBL, eBR]
  tauto

end HFB

section RealConsumer

variable {n : Type*} [Fintype n] [DecidableEq n]

open InfoGeometry.NCG.PeirceProjectorSpectralBounds

omit [DecidableEq n] in
theorem conjEntries_real (X : Matrix n n ℝ) : conjEntries X = X := by
  ext i j; simp [conjEntries]

/-- Real symmetric `ρ`, skew `κ`: the generalized density is symmetric. -/
theorem hfbDensity_real_isHermitian (ρ κ : Matrix n n ℝ) (hρ : ρᵀ = ρ) (hκ : κᵀ = -κ) :
    (hfbDensity ρ κ).IsHermitian := by
  unfold hfbDensity Matrix.IsHermitian
  rw [conjEntries_real, conjEntries_real, Matrix.fromBlocks_conjTranspose]
  simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_neg,
    Matrix.transpose_sub, Matrix.transpose_one, hρ, hκ, neg_neg]

/-- A real pure HFB density is an orthogonal block projector, so the existing
`1/4`–`3/4` block bounds apply to its pairing part. -/
theorem hfbDensity_real_block_bounds (ρ κ : Matrix n n ℝ) (hρ : ρᵀ = ρ) (hκ : κᵀ = -κ)
    (hpure : ρ - ρ * ρ = -(κ * κ)) (hcomm : ρ * κ = κ * ρ) :
    (blockOdd κ (-κ) * blockOdd κ (-κ)).PosSemidef ∧
    ((1 / 4 : ℝ) • (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ) - blockOdd κ (-κ) * blockOdd κ (-κ)).PosSemidef ∧
    (((1 : Matrix (n ⊕ n) (n ⊕ n) ℝ) - blockOdd κ (-κ) * blockOdd κ (-κ)) -
      (3 / 4 : ℝ) • (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ)).PosSemidef ∧
    ((1 : Matrix (n ⊕ n) (n ⊕ n) ℝ) - blockOdd κ (-κ) * blockOdd κ (-κ)).PosDef := by
  have hid : IsIdempotentElem (hfbDensity ρ κ) :=
    (hfbDensity_idempotent_iff ρ κ).2 ⟨by rwa [conjEntries_real], by rwa [conjEntries_real]⟩
  have hH := hfbDensity_real_isHermitian ρ κ hρ hκ
  unfold hfbDensity at hid hH
  rw [conjEntries_real, conjEntries_real] at hid hH
  exact orthogonalProjector_block_bounds hid hH

end RealConsumer

end InfoGeometry.Canonical.FermionicSlaterBitmaskCARBridge
