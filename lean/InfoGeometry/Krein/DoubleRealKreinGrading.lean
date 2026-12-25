/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Orthogonal.O55SubgroupsAndComplexObstruction
import InfoGeometry.Algebra.BrauerWallPeriodicity
import InfoGeometry.Clifford.Cl44Cl11Periodicity
import InfoGeometry.Canonical.CuntzO2SplitClifford55CARTower
import InfoGeometry.Algebra.ChiralDoubledRealBlock
import InfoGeometry.Nuclear.SuperGrassmannianKreinCayleyBridge

/-!
# `4N` Double Real Krein Space, Parity Forcing, and `ℤ₂ × ℤ₂` Double Grading

This module formalizes why doubling `ℝ^{2N} ↦ ℝ^{4N}` (double real Krein space) and the
`ℤ₂ × ℤ₂` double grading `(τ₃, σ₃)` / `(J, K)` are structurally forced:

1. **Complex-structure parity obstruction & `ℝ^{2N} ↦ ℝ^{4N}` doubling**:
   Extending `O55SubgroupsAndComplexObstruction.even_sigPos_of_orthogonal_complex_structure`
   and `no_orthogonal_complex_structure_55`, realifying `ℂ^N → ℝ^{2N}` (`realifyMatrix`) and
   doubling `ℝ^{2N} → ℝ^{4N}` (`doubleRealKreinBlock`, `(A, B) ↦ [[A, -Bᵀ], [B, Aᵀ]]`)
   doubles the signature `(p, q) ↦ (2p, 2q)` (`doubledKreinMetric p q`), forcing both
   inertia indices to be even. At `(p, q) = (5, 5)` this gives the `(10, 10)` doubled Krein
   metric on `ℝ^{20}` (`N = 5` doubled, distinct from the `32`-dimensional spinor carrier at
   `N = 8`), where an orthogonal complex structure `J` (`J² = -1`), Krein parity `K`
   (`K² = +1`), particle–hole conjugation `Ξ` (`Ξ² = +1`, `Ξ J + J Ξ = 0`), and
   Cayley–Hestenes rotors coexist.
2. **`Cl(p + 1, q + 1) ≃ₐ[ℝ] M₂(Cl(p, q)) ≃ₐ[ℝ] Cl(p, q) ⊗[ℝ] Cl(1, 1)` & `ℤ₂ × ℤ₂` grading**:
   Formalizes the ungraded tensor isomorphism `clPQ_succ_succ_equiv_tensor` alongside the
   Koszul-graded isomorphism `BrauerWallPeriodicity.clPQ_succ_succ_graded`, the `Cl(1, 1)`
   volume element `Γ = e₊e₋` (`cl11VolumeGamma`), and the commuting `ℤ₂ × ℤ₂` double
   grading `(tau3Mat, sigma3Mat)` on `4N × 4N` real Krein space (specializing to `4N = 32`
   at `N = 8` for `Cl(5, 5) ≃ Cl(4, 4) ⊗ Cl(1, 1)`).
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Krein.DoubleRealKreinGrading

open scoped Matrix TensorProduct
open Matrix
open InfoGeometry.Orthogonal.O55SubgroupsAndComplexObstruction
open InfoGeometry.Clifford.O55SymmetricBlockGrading
open InfoGeometry.Algebra.BrauerWallPeriodicity
open InfoGeometry.Clifford.Cl44Cl11Periodicity
open InfoGeometry.Canonical.CuntzO2SplitClifford55CARTower
open InfoGeometry.Algebra (DoubledRealCarrier doubledKreinEta)
open InfoGeometry.Nuclear.SuperGrassmannianKreinCayleyBridge

/-! ## Section 1: Realification `ℂ^N → ℝ^{2N}` and Cayley–Dickson / Nambu–Gor'kov Doubling -/

/-- Canonical index equivalence `Fin 2 × Fin N ≃ Fin (2 * N)`. -/
def realifyIndexEquiv (N : ℕ) : Fin 2 × Fin N ≃ Fin (2 * N) :=
  finProdFinEquiv

/-- Canonical index equivalence `Fin 2 × Fin (2 * N) ≃ Fin (4 * N)`. -/
def doubleIndexEquiv (N : ℕ) : Fin 2 × Fin (2 * N) ≃ Fin (4 * N) :=
  finProdFinEquiv.trans (finCongr (by omega))

/-- Canonical index equivalence `(Fin 2 × Fin 2) × Fin N ≃ Fin (4 * N)` separating the
Krein sheet bit, the complexification bit, and the `N`-dimensional base index. -/
def quadIndexEquiv (N : ℕ) : (Fin 2 × Fin 2) × Fin N ≃ Fin (4 * N) :=
  ((Equiv.prodAssoc (Fin 2) (Fin 2) (Fin N)).trans
    (Equiv.prodCongr (Equiv.refl (Fin 2)) (realifyIndexEquiv N))).trans (doubleIndexEquiv N)

/-- Realification `ℂ^N → ℝ^{2N}` sending `(A, B)` to the `2N × 2N` real block matrix
`[[A, -B], [B, A]]`. -/
def realifyMatrix {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ :=
  Matrix.reindex (realifyIndexEquiv N) (realifyIndexEquiv N)
    (Matrix.of fun p q : Fin 2 × Fin N =>
      match p.1, q.1 with
      | 0, 0 => A p.2 q.2
      | 0, 1 => -B p.2 q.2
      | 1, 0 => B p.2 q.2
      | 1, 1 => A p.2 q.2)

@[simp] theorem realifyMatrix_zero (N : ℕ) :
    realifyMatrix (0 : Matrix (Fin N) (Fin N) ℝ) 0 = 0 := by
  ext i j
  obtain ⟨⟨p1, p2⟩, rfl⟩ := (realifyIndexEquiv N).surjective i
  obtain ⟨⟨q1, q2⟩, rfl⟩ := (realifyIndexEquiv N).surjective j
  fin_cases p1 <;> fin_cases q1 <;> simp [realifyMatrix]

@[simp] theorem realifyMatrix_one (N : ℕ) :
    realifyMatrix (1 : Matrix (Fin N) (Fin N) ℝ) 0 = 1 := by
  ext i j
  obtain ⟨⟨p1, p2⟩, rfl⟩ := (realifyIndexEquiv N).surjective i
  obtain ⟨⟨q1, q2⟩, rfl⟩ := (realifyIndexEquiv N).surjective j
  fin_cases p1 <;> fin_cases q1 <;>
    simp [realifyMatrix, Matrix.one_apply, Prod.ext_iff]

theorem realifyMatrix_add {N : ℕ} (A₁ B₁ A₂ B₂ : Matrix (Fin N) (Fin N) ℝ) :
    realifyMatrix (A₁ + A₂) (B₁ + B₂) = realifyMatrix A₁ B₁ + realifyMatrix A₂ B₂ := by
  ext i j
  obtain ⟨⟨p1, p2⟩, rfl⟩ := (realifyIndexEquiv N).surjective i
  obtain ⟨⟨q1, q2⟩, rfl⟩ := (realifyIndexEquiv N).surjective j
  fin_cases p1 <;> fin_cases q1 <;> simp [realifyMatrix, add_comm]

theorem realifyMatrix_smul {N : ℕ} (r : ℝ) (A B : Matrix (Fin N) (Fin N) ℝ) :
    realifyMatrix (r • A) (r • B) = r • realifyMatrix A B := by
  ext i j
  obtain ⟨⟨p1, p2⟩, rfl⟩ := (realifyIndexEquiv N).surjective i
  obtain ⟨⟨q1, q2⟩, rfl⟩ := (realifyIndexEquiv N).surjective j
  fin_cases p1 <;> fin_cases q1 <;> simp [realifyMatrix]

theorem realifyMatrix_transpose {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℝ) :
    (realifyMatrix A B)ᵀ = realifyMatrix Aᵀ (-Bᵀ) := by
  ext i j
  obtain ⟨⟨p1, p2⟩, rfl⟩ := (realifyIndexEquiv N).surjective i
  obtain ⟨⟨q1, q2⟩, rfl⟩ := (realifyIndexEquiv N).surjective j
  fin_cases p1 <;> fin_cases q1 <;> simp [realifyMatrix]

theorem realifyMatrix_mul {N : ℕ} (A₁ B₁ A₂ B₂ : Matrix (Fin N) (Fin N) ℝ) :
    realifyMatrix A₁ B₁ * realifyMatrix A₂ B₂ =
      realifyMatrix (A₁ * A₂ - B₁ * B₂) (A₁ * B₂ + B₁ * A₂) := by
  ext i j
  obtain ⟨⟨p1, p2⟩, rfl⟩ := (realifyIndexEquiv N).surjective i
  obtain ⟨⟨q1, q2⟩, rfl⟩ := (realifyIndexEquiv N).surjective j
  rw [Matrix.mul_apply, ← Equiv.sum_comp (realifyIndexEquiv N), Fintype.sum_prod_type]
  fin_cases p1 <;> fin_cases q1 <;>
    (simp [realifyMatrix, Matrix.mul_apply, Fin.sum_univ_two]; ring)

/-- Cayley–Dickson / Nambu–Gor'kov doubling `ℝ^{2N} → ℝ^{4N}` sending `(A, B)` to the
`4N × 4N` real block matrix `[[A, -Bᵀ], [B, Aᵀ]]`. -/
def doubleRealKreinBlock {N : ℕ} (A B : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ) :
    Matrix (Fin (4 * N)) (Fin (4 * N)) ℝ :=
  Matrix.reindex (doubleIndexEquiv N) (doubleIndexEquiv N)
    (Matrix.of fun p q : Fin 2 × Fin (2 * N) =>
      match p.1, q.1 with
      | 0, 0 => A p.2 q.2
      | 0, 1 => -Bᵀ p.2 q.2
      | 1, 0 => B p.2 q.2
      | 1, 1 => Aᵀ p.2 q.2)

@[simp] theorem doubleRealKreinBlock_one (N : ℕ) :
    doubleRealKreinBlock (1 : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ) 0 = 1 := by
  ext i j
  obtain ⟨⟨p1, p2⟩, rfl⟩ := (doubleIndexEquiv N).surjective i
  obtain ⟨⟨q1, q2⟩, rfl⟩ := (doubleIndexEquiv N).surjective j
  fin_cases p1 <;> fin_cases q1 <;>
    simp [doubleRealKreinBlock, Matrix.one_apply, Prod.ext_iff, eq_comm]

theorem doubleRealKreinBlock_add {N : ℕ} (A₁ B₁ A₂ B₂ : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ) :
    doubleRealKreinBlock (A₁ + A₂) (B₁ + B₂) =
      doubleRealKreinBlock A₁ B₁ + doubleRealKreinBlock A₂ B₂ := by
  ext i j
  obtain ⟨⟨p1, p2⟩, rfl⟩ := (doubleIndexEquiv N).surjective i
  obtain ⟨⟨q1, q2⟩, rfl⟩ := (doubleIndexEquiv N).surjective j
  fin_cases p1 <;> fin_cases q1 <;> simp [doubleRealKreinBlock, add_comm]

theorem doubleRealKreinBlock_smul {N : ℕ} (r : ℝ)
    (A B : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ) :
    doubleRealKreinBlock (r • A) (r • B) = r • doubleRealKreinBlock A B := by
  ext i j
  obtain ⟨⟨p1, p2⟩, rfl⟩ := (doubleIndexEquiv N).surjective i
  obtain ⟨⟨q1, q2⟩, rfl⟩ := (doubleIndexEquiv N).surjective j
  fin_cases p1 <;> fin_cases q1 <;> simp [doubleRealKreinBlock]

theorem doubleRealKreinBlock_transpose {N : ℕ}
    (A B : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ) :
    (doubleRealKreinBlock A B)ᵀ = doubleRealKreinBlock Aᵀ (-B) := by
  ext i j
  obtain ⟨⟨p1, p2⟩, rfl⟩ := (doubleIndexEquiv N).surjective i
  obtain ⟨⟨q1, q2⟩, rfl⟩ := (doubleIndexEquiv N).surjective j
  fin_cases p1 <;> fin_cases q1 <;> simp [doubleRealKreinBlock]

theorem doubleRealKreinBlock_mul_of_comm {N : ℕ}
    (A₁ B₁ A₂ B₂ : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ)
    (hAB : A₁ᵀ * B₂ = B₂ * A₁ᵀ) (hBA : B₁ * A₂ = A₂ * B₁)
    (hAA : A₁ᵀ * A₂ᵀ = A₂ᵀ * A₁ᵀ) (hBB : B₁ * B₂ᵀ = B₂ᵀ * B₁) :
    doubleRealKreinBlock A₁ B₁ * doubleRealKreinBlock A₂ B₂ =
      doubleRealKreinBlock (A₁ * A₂ - B₁ᵀ * B₂) (B₁ * A₂ + A₁ᵀ * B₂) := by
  ext i j
  obtain ⟨⟨p1, p2⟩, rfl⟩ := (doubleIndexEquiv N).surjective i
  obtain ⟨⟨q1, q2⟩, rfl⟩ := (doubleIndexEquiv N).surjective j
  rw [Matrix.mul_apply, ← Equiv.sum_comp (doubleIndexEquiv N), Fintype.sum_prod_type]
  fin_cases p1 <;> fin_cases q1
  · simp [doubleRealKreinBlock, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · have hAB' : A₁ * B₂ᵀ = B₂ᵀ * A₁ := by
      have hT := congrArg Matrix.transpose hAB
      simpa [Matrix.transpose_mul, Matrix.transpose_transpose] using hT.symm
    have hBA' : B₁ᵀ * A₂ᵀ = A₂ᵀ * B₁ᵀ := by
      have hT := congrArg Matrix.transpose hBA
      simpa [Matrix.transpose_mul] using hT.symm
    simp only [doubleRealKreinBlock, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_apply_apply, Matrix.of_apply, Fin.sum_univ_two,
      Matrix.transpose_apply, Matrix.add_apply]
    have hL : ∑ x : Fin (2 * N), A₁ p2 x * -B₂ q2 x +
        ∑ x : Fin (2 * N), -B₁ x p2 * A₂ q2 x =
        -((A₁ * B₂ᵀ) p2 q2 + (B₁ᵀ * A₂ᵀ) p2 q2) := by
      simp only [mul_neg, neg_mul, Finset.sum_neg_distrib, Matrix.mul_apply,
        Matrix.transpose_apply]
      ring
    have hR : -((B₁ * A₂) q2 p2 + (A₁ᵀ * B₂) q2 p2) =
        -((A₂ᵀ * B₁ᵀ) p2 q2 + (B₂ᵀ * A₁) p2 q2) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      congr 1
      congr 1 <;> refine Finset.sum_congr rfl fun x _ => mul_comm _ _
    rw [hL, hR, congrFun (congrFun hAB' p2) q2, congrFun (congrFun hBA' p2) q2]
    ring
  · simp only [doubleRealKreinBlock, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_apply_apply, Matrix.of_apply, Fin.sum_univ_two,
      Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply]
  · have h1 : (A₁ᵀ * A₂ᵀ) p2 q2 = (A₂ᵀ * A₁ᵀ) p2 q2 := congrFun (congrFun hAA p2) q2
    have h2 : (B₁ * B₂ᵀ) p2 q2 = (B₂ᵀ * B₁) p2 q2 := congrFun (congrFun hBB p2) q2
    simp only [doubleRealKreinBlock, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_apply_apply, Matrix.of_apply, Fin.sum_univ_two,
      Matrix.sub_apply, Matrix.transpose_apply]
    have hL : ∑ x : Fin (2 * N), B₁ p2 x * -B₂ q2 x +
        ∑ x : Fin (2 * N), A₁ x p2 * A₂ q2 x =
        -(B₁ * B₂ᵀ) p2 q2 + (A₁ᵀ * A₂ᵀ) p2 q2 := by
      simp only [mul_neg, Finset.sum_neg_distrib, Matrix.mul_apply, Matrix.transpose_apply]
    have hR : (A₁ * A₂) q2 p2 - (B₁ᵀ * B₂) q2 p2 =
        (A₂ᵀ * A₁ᵀ) p2 q2 - (B₂ᵀ * B₁) p2 q2 := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      congr 1 <;> refine Finset.sum_congr rfl fun x _ => mul_comm _ _
    rw [hL, hR, h1, h2]
    ring

/-! ## Section 2: Doubled Krein Metric `(2p, 2q)`, Signature Parity, `J`, and `Ξ` -/

/-- Canonical equivalence `Fin 2 × (Fin p ⊕ Fin q) ≃ Fin (2 * (p + q))`. -/
def doubledSplitEquiv (p q : ℕ) : Fin 2 × (Fin p ⊕ Fin q) ≃ Fin (2 * (p + q)) :=
  (Equiv.prodCongr (Equiv.refl (Fin 2)) finSumFinEquiv).trans finProdFinEquiv

/-- The `(2p, 2q)` doubled Krein metric on `ℝ^{2(p + q)}`, assigning `+1` to both copies of
`Fin p` and `-1` to both copies of `Fin q`. At `(p, q) = (5, 5)`, this is the `(10, 10)`
metric on `ℝ^{20}` (`N = 5` doubled, distinct from the `32`-dim spinor space at `N = 8`). -/
def doubledKreinMetric (p q : ℕ) :
    Matrix (Fin (2 * (p + q))) (Fin (2 * (p + q))) ℝ :=
  Matrix.reindex (doubledSplitEquiv p q) (doubledSplitEquiv p q)
    (Matrix.diagonal fun x : Fin 2 × (Fin p ⊕ Fin q) =>
      match x.2 with
      | Sum.inl _ => (1 : ℝ)
      | Sum.inr _ => -1)

theorem doubledKreinMetric_sq (p q : ℕ) :
    doubledKreinMetric p q * doubledKreinMetric p q = 1 := by
  ext i j
  obtain ⟨x, rfl⟩ := (doubledSplitEquiv p q).surjective i
  obtain ⟨y, rfl⟩ := (doubledSplitEquiv p q).surjective j
  rw [Matrix.mul_apply, ← Equiv.sum_comp (doubledSplitEquiv p q)]
  simp only [doubledKreinMetric, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Matrix.diagonal_apply, Matrix.one_apply, Equiv.apply_eq_iff_eq]
  rw [Finset.sum_eq_single x]
  · rcases x.2 with a | b <;> by_cases hxy : x = y <;> simp [hxy]
  · intro k _ hkx
    simp [hkx.symm]
  · intro hx
    exact absurd (Finset.mem_univ x) hx

theorem doubledKreinMetric_transpose (p q : ℕ) :
    (doubledKreinMetric p q)ᵀ = doubledKreinMetric p q := by
  ext i j
  obtain ⟨x, rfl⟩ := (doubledSplitEquiv p q).surjective i
  obtain ⟨y, rfl⟩ := (doubledSplitEquiv p q).surjective j
  simp only [doubledKreinMetric, Matrix.transpose_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.diagonal_apply]
  by_cases h : x = y <;> simp [h, eq_comm]

/-- Symmetric bilinear form on `ℝ^{2(p + q)}` induced by `doubledKreinMetric p q`. -/
def doubledKreinBilin (p q : ℕ) : LinearMap.BilinForm ℝ (Fin (2 * (p + q)) → ℝ) :=
  Matrix.toBilin' (doubledKreinMetric p q)

theorem doubledKreinBilin_apply (p q : ℕ) (u v : Fin (2 * (p + q)) → ℝ) :
    doubledKreinBilin p q u v = u ⬝ᵥ (doubledKreinMetric p q *ᵥ v) := by
  simp [doubledKreinBilin, Matrix.toBilin'_apply']

theorem doubledKreinBilin_symm (p q : ℕ) : (doubledKreinBilin p q).IsSymm := by
  rw [LinearMap.BilinForm.isSymm_def]
  intro u v
  rw [doubledKreinBilin_apply, doubledKreinBilin_apply, dotProduct_comm]
  conv_lhs => rw [← doubledKreinMetric_transpose p q]
  rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]

theorem doubledKreinBilin_nondegenerate (p q : ℕ) : (doubledKreinBilin p q).Nondegenerate := by
  have hL : ∀ u : Fin (2 * (p + q)) → ℝ,
      (∀ v : Fin (2 * (p + q)) → ℝ, doubledKreinBilin p q u v = 0) → u = 0 := by
    intro u hu
    ext s
    have h1 := hu (doubledKreinMetric p q *ᵥ Pi.single s (1 : ℝ))
    rw [doubledKreinBilin_apply, Matrix.mulVec_mulVec, doubledKreinMetric_sq,
      Matrix.one_mulVec, dotProduct_single, mul_one] at h1
    exact h1
  refine ⟨hL, fun v hv => hL v (fun u => ?_)⟩
  rw [(LinearMap.BilinForm.isSymm_def.mp (doubledKreinBilin_symm p q)) v u]
  exact hv u

/-- The positive inertia index `sigPos` of `doubledKreinBilin p q` is exactly `2 * p`. -/
theorem sigPos_doubledKreinBilin (p q : ℕ) :
    sigPos (LinearMap.BilinMap.toQuadraticMap (doubledKreinBilin p q)) = 2 * p := by
  let w : Fin 2 × (Fin p ⊕ Fin q) → ℝ := fun x =>
    match x.2 with
    | Sum.inl _ => 1
    | Sum.inr _ => -1
  let Qw := QuadraticMap.weightedSumSquares ℝ w
  let eLin : (Fin (2 * (p + q)) → ℝ) ≃ₗ[ℝ] (Fin 2 × (Fin p ⊕ Fin q) → ℝ) :=
    LinearEquiv.funCongrLeft ℝ ℝ (doubledSplitEquiv p q)
  let e : (LinearMap.BilinMap.toQuadraticMap (doubledKreinBilin p q)).IsometryEquiv Qw :=
    { toLinearEquiv := eLin
      map_app' := fun v => by
        change Qw (v ∘ doubledSplitEquiv p q) = doubledKreinBilin p q v v
        rw [QuadraticMap.weightedSumSquares_apply, doubledKreinBilin_apply,
          dotProduct, ← Equiv.sum_comp (doubledSplitEquiv p q)]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp (doubledSplitEquiv p q)]
        simp only [doubledKreinMetric, Matrix.reindex_apply, Matrix.submatrix_apply,
          Equiv.symm_apply_apply, Matrix.diagonal_apply, Function.comp_apply, smul_eq_mul]
        rw [Finset.sum_eq_single x]
        · rcases x with ⟨b, a | c⟩ <;> simp [w, mul_neg, neg_mul]
        · intro y _ hyx
          simp [hyx.symm]
        · intro hx
          exact absurd (Finset.mem_univ x) hx }
  rw [QuadraticForm.sigPos_of_equiv_weightedSumSquares ⟨e⟩]
  have hset : { x : Fin 2 × (Fin p ⊕ Fin q) | 0 < w x } =
      ((Finset.univ.filter (fun x : Fin 2 × (Fin p ⊕ Fin q) => 0 < w x) :
        Finset _) : Set _) := by
    ext x; simp
  rw [hset, Set.ncard_coe_finset]
  have hfilt : Finset.univ.filter (fun x : Fin 2 × (Fin p ⊕ Fin q) => 0 < w x) =
      (Finset.univ : Finset (Fin 2 × Fin p)).map
        ⟨fun a => (a.1, Sum.inl a.2), fun a b hab => by
          cases a; cases b; cases hab; rfl⟩ := by
    ext ⟨b, s⟩
    rcases s with i | j
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      exact ⟨fun _ => ⟨(b, i), rfl⟩, fun _ => by simp [w]⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      refine ⟨fun h => absurd h (by simp [w]), ?_⟩
      rintro ⟨a, ha⟩
      cases ha
  rw [hfilt, Finset.card_map, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin]

/-- Doubling `(p, q) ↦ (2p, 2q)` forces both signature indices to be even. -/
theorem doubled_signature_both_even (p q : ℕ) : Even (2 * p) ∧ Even (2 * q) :=
  ⟨⟨p, by omega⟩, ⟨q, by omega⟩⟩

/-- Canonical orthogonal complex structure `J = [[0, -I_n], [I_n, 0]]` on `ℝ^{2n}`. -/
def doubledComplexJ (n : ℕ) : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
  realifyMatrix (0 : Matrix (Fin n) (Fin n) ℝ) 1

theorem doubledComplexJ_sq (n : ℕ) :
    doubledComplexJ n * doubledComplexJ n = -1 := by
  dsimp [doubledComplexJ]
  rw [realifyMatrix_mul, mul_zero, zero_mul, zero_add, zero_sub, mul_one]
  ext i j
  obtain ⟨⟨p1, p2⟩, rfl⟩ := (realifyIndexEquiv n).surjective i
  obtain ⟨⟨q1, q2⟩, rfl⟩ := (realifyIndexEquiv n).surjective j
  fin_cases p1 <;> fin_cases q1 <;>
    simp [realifyMatrix, Matrix.one_apply, Prod.ext_iff]

theorem doubledComplexJ_transpose (n : ℕ) :
    (doubledComplexJ n)ᵀ = -doubledComplexJ n := by
  dsimp [doubledComplexJ]
  rw [realifyMatrix_transpose, Matrix.transpose_zero, Matrix.transpose_one]
  ext i j
  obtain ⟨⟨p1, p2⟩, rfl⟩ := (realifyIndexEquiv n).surjective i
  obtain ⟨⟨q1, q2⟩, rfl⟩ := (realifyIndexEquiv n).surjective j
  fin_cases p1 <;> fin_cases q1 <;> simp [realifyMatrix]

/-- `J`-orthogonality on the doubled `(2p, 2q)` Krein space:
`Jᵀ * η_{2p,2q} * J = η_{2p,2q}` for every `(p, q)`. -/
theorem j_orthogonal_doubled_krein (p q : ℕ) :
    (doubledComplexJ (p + q))ᵀ * doubledKreinMetric p q * doubledComplexJ (p + q) =
      doubledKreinMetric p q := by
  have hcomm : doubledComplexJ (p + q) * doubledKreinMetric p q =
      doubledKreinMetric p q * doubledComplexJ (p + q) := by
    ext i j
    obtain ⟨x, rfl⟩ := (doubledSplitEquiv p q).surjective i
    obtain ⟨y, rfl⟩ := (doubledSplitEquiv p q).surjective j
    rw [Matrix.mul_apply, Matrix.mul_apply,
      ← Equiv.sum_comp (doubledSplitEquiv p q), ← Equiv.sum_comp (doubledSplitEquiv p q)]
    have hdiagL : ∀ a b : Fin 2 × (Fin p ⊕ Fin q),
        doubledComplexJ (p + q) (doubledSplitEquiv p q a) (doubledSplitEquiv p q b) =
          if a.2 = b.2 then
            (if a.1 = 0 ∧ b.1 = 1 then -1 else if a.1 = 1 ∧ b.1 = 0 then 1 else 0)
          else 0 := by
      intro a b
      rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
      dsimp [doubledComplexJ, realifyMatrix, doubledSplitEquiv, realifyIndexEquiv]
      fin_cases a1 <;> fin_cases b1
      · simp
      · simp [Matrix.one_apply, finSumFinEquiv.apply_eq_iff_eq]
        split_ifs <;> simp
      · simp [Matrix.one_apply, finSumFinEquiv.apply_eq_iff_eq]
      · simp
    rw [Finset.sum_eq_single y, Finset.sum_eq_single x]
    · simp only [doubledKreinMetric, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.symm_apply_apply, Matrix.diagonal_apply, ↓reduceIte]
      change doubledComplexJ (p + q) (doubledSplitEquiv p q x) (doubledSplitEquiv p q y) * _ =
        _ * doubledComplexJ (p + q) (doubledSplitEquiv p q x) (doubledSplitEquiv p q y)
      rw [hdiagL x y]
      rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩
      rcases x2 with ax | bx <;> rcases y2 with ay | by_
      · simp
      · simp
      · simp
      · simp [mul_comm]
    · intro k _ hkx
      simp [doubledKreinMetric, hkx.symm]
    · intro hx; exact absurd (Finset.mem_univ x) hx
    · intro k _ hky
      simp [doubledKreinMetric, hky]
    · intro hy; exact absurd (Finset.mem_univ y) hy
  rw [doubledComplexJ_transpose, Matrix.neg_mul, neg_mul, Matrix.mul_assoc, ← hcomm,
    ← Matrix.mul_assoc, doubledComplexJ_sq, Matrix.neg_mul, Matrix.one_mul, neg_neg]

/-- Any finite-dimensional real nondegenerate symmetric bilinear form admitting an orthogonal
complex structure `J` has even `sigPos` (by
`O55SubgroupsAndComplexObstruction.even_sigPos_of_orthogonal_complex_structure`), and the
doubled Krein space `doubledKreinBilin p q` evades the obstruction with `sigPos = 2 * p`
and explicit orthogonal complex structure `doubledComplexJ (p + q)`. -/
theorem orthogonal_complex_structure_parity_forcing (p q : ℕ) :
    (∀ {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
      (B : LinearMap.BilinForm ℝ V), B.IsSymm → B.Nondegenerate →
      ∀ (J : V →ₗ[ℝ] V), (∀ v : V, J (J v) = -v) → (∀ u v : V, B (J u) (J v) = B u v) →
      Even (sigPos (LinearMap.BilinMap.toQuadraticMap B))) ∧
    Even (sigPos (LinearMap.BilinMap.toQuadraticMap (doubledKreinBilin p q))) := by
  refine ⟨fun B hS hND J hJsq hJiso =>
    even_sigPos_of_orthogonal_complex_structure B hS hND J hJsq hJiso, ?_⟩
  rw [sigPos_doubledKreinBilin p q]
  exact (doubled_signature_both_even p q).1

/-- Connection between `O55SubgroupsAndComplexObstruction.no_orthogonal_complex_structure_55`
and doubling: `(5, 5)` has `sigPos = 5` (odd, obstructing `J² = -1` by
`even_sigPos_of_orthogonal_complex_structure`), whereas doubling `(5, 5) ↦ (10, 10)` gives
`ℝ^{20}` (`20 ≠ 32` spinor dimension at `N = 8`) with `sigPos = 10` even and an explicit
`J`-orthogonal complex structure. -/
theorem parity_forcing_55_vs_doubled_krein :
    (¬ ∃ J : Mat55, Jᵀ * splitMetric * J = splitMetric ∧ J * J = -1) ∧
    sigPos (LinearMap.BilinMap.toQuadraticMap (doubledKreinBilin 5 5)) = 10 ∧
    Even (sigPos (LinearMap.BilinMap.toQuadraticMap (doubledKreinBilin 5 5))) ∧
    2 * (5 + 5) = 20 ∧ 2 * (5 + 5) ≠ 32 ∧
    (doubledComplexJ 10 * doubledComplexJ 10 = -1) ∧
    ((doubledComplexJ 10)ᵀ * doubledKreinMetric 5 5 * doubledComplexJ 10 =
      doubledKreinMetric 5 5) := by
  refine ⟨no_orthogonal_complex_structure_55, sigPos_doubledKreinBilin 5 5, ?_, by norm_num,
    by norm_num, doubledComplexJ_sq 10, j_orthogonal_doubled_krein 5 5⟩
  rw [sigPos_doubledKreinBilin 5 5]
  exact ⟨5, by norm_num⟩

/-! ## Section 3: `4N × 4N` Krein `ℤ₂ × ℤ₂` Grading `(τ₃, σ₃)`, Particle–Hole `Ξ`, and Rotors -/

/-- Complex-structure / Nambu–Gor'kov grading matrix `τ₃` (`τ₃² = -1`) on `ℝ^{4N}`,
acting as `I₂ ⊗ [[0, -1], [1, 0]] ⊗ I_N`. -/
def tau3Mat (N : ℕ) : Matrix (Fin (4 * N)) (Fin (4 * N)) ℝ :=
  Matrix.reindex (quadIndexEquiv N) (quadIndexEquiv N)
    (Matrix.of fun p q : (Fin 2 × Fin 2) × Fin N =>
      if p.1.1 = q.1.1 ∧ p.2 = q.2 then
        match p.1.2, q.1.2 with
        | 0, 1 => -1
        | 1, 0 => 1
        | _, _ => 0
      else 0)

/-- Krein / Dirac-sea sheet grading matrix `σ₃` (`σ₃² = +1`) on `ℝ^{4N}`,
acting as `[[1, 0], [0, -1]] ⊗ I₂ ⊗ I_N` (signature `(2N, 2N)`, i.e. `(10, 10)` at `N = 5`). -/
def sigma3Mat (N : ℕ) : Matrix (Fin (4 * N)) (Fin (4 * N)) ℝ :=
  Matrix.reindex (quadIndexEquiv N) (quadIndexEquiv N)
    (Matrix.diagonal fun p : (Fin 2 × Fin 2) × Fin N =>
      if p.1.1 = 0 then (1 : ℝ) else -1)

/-- Particle–hole conjugation involution `Ξ` on `ℝ^{4N}` (`Ξ² = +1`, anticommuting with `τ₃`
and commuting with `σ₃`), acting as `I₂ ⊗ [[1, 0], [0, -1]] ⊗ I_N`. -/
def particleHoleXi (N : ℕ) : Matrix (Fin (4 * N)) (Fin (4 * N)) ℝ :=
  Matrix.reindex (quadIndexEquiv N) (quadIndexEquiv N)
    (Matrix.diagonal fun p : (Fin 2 × Fin 2) × Fin N =>
      if p.1.2 = 0 then (1 : ℝ) else -1)

theorem tau3Mat_sq (N : ℕ) : tau3Mat N * tau3Mat N = -1 := by
  ext i j
  obtain ⟨⟨⟨s, a⟩, u⟩, rfl⟩ := (quadIndexEquiv N).surjective i
  obtain ⟨⟨⟨t, b⟩, v⟩, rfl⟩ := (quadIndexEquiv N).surjective j
  rw [Matrix.mul_apply, ← Equiv.sum_comp (quadIndexEquiv N), Fintype.sum_prod_type,
    Fintype.sum_prod_type]
  simp only [tau3Mat, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Matrix.of_apply, Matrix.neg_apply, Matrix.one_apply, Equiv.apply_eq_iff_eq, Prod.ext_iff]
  rw [Finset.sum_eq_single s]
  · rw [Fin.sum_univ_two]
    rw [Finset.sum_eq_single u (fun k _ hku => by simp [hku.symm]) (by simp)]
    rw [Finset.sum_eq_single u (fun k _ hku => by simp [hku.symm]) (by simp)]
    fin_cases a <;> fin_cases b <;> by_cases hst : s = t <;> by_cases huv : u = v <;>
      simp [hst, huv]
  · intro c _ hcs
    simp [hcs.symm]
  · intro hs; exact absurd (Finset.mem_univ s) hs

theorem tau3Mat_transpose (N : ℕ) : (tau3Mat N)ᵀ = -tau3Mat N := by
  ext i j
  obtain ⟨⟨⟨s, a⟩, u⟩, rfl⟩ := (quadIndexEquiv N).surjective i
  obtain ⟨⟨⟨t, b⟩, v⟩, rfl⟩ := (quadIndexEquiv N).surjective j
  fin_cases s <;> fin_cases t <;> fin_cases a <;> fin_cases b <;>
    by_cases huv : u = v <;> simp [tau3Mat, huv, eq_comm]

theorem sigma3Mat_sq (N : ℕ) : sigma3Mat N * sigma3Mat N = 1 := by
  ext i j
  obtain ⟨⟨⟨p1, p2⟩, p3⟩, rfl⟩ := (quadIndexEquiv N).surjective i
  obtain ⟨q, rfl⟩ := (quadIndexEquiv N).surjective j
  rw [Matrix.mul_apply, ← Equiv.sum_comp (quadIndexEquiv N)]
  simp only [sigma3Mat, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Matrix.diagonal_apply, Matrix.one_apply, Equiv.apply_eq_iff_eq]
  rw [Finset.sum_eq_single ((p1, p2), p3)]
  · by_cases hpq : ((p1, p2), p3) = q
    · subst hpq; fin_cases p1 <;> simp
    · simp [hpq]
  · intro k _ hkp; simp [hkp.symm]
  · intro hp; exact absurd (Finset.mem_univ ((p1, p2), p3)) hp

theorem sigma3Mat_transpose (N : ℕ) : (sigma3Mat N)ᵀ = sigma3Mat N := by
  ext i j
  obtain ⟨p, rfl⟩ := (quadIndexEquiv N).surjective i
  obtain ⟨q, rfl⟩ := (quadIndexEquiv N).surjective j
  simp only [sigma3Mat, Matrix.transpose_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Matrix.diagonal_apply]
  by_cases h : p = q <;> simp [h, eq_comm]

theorem particleHoleXi_sq (N : ℕ) : particleHoleXi N * particleHoleXi N = 1 := by
  ext i j
  obtain ⟨⟨⟨p1, p2⟩, p3⟩, rfl⟩ := (quadIndexEquiv N).surjective i
  obtain ⟨q, rfl⟩ := (quadIndexEquiv N).surjective j
  rw [Matrix.mul_apply, ← Equiv.sum_comp (quadIndexEquiv N)]
  simp only [particleHoleXi, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Matrix.diagonal_apply, Matrix.one_apply, Equiv.apply_eq_iff_eq]
  rw [Finset.sum_eq_single ((p1, p2), p3)]
  · by_cases hpq : ((p1, p2), p3) = q
    · subst hpq; fin_cases p2 <;> simp
    · simp [hpq]
  · intro k _ hkp; simp [hkp.symm]
  · intro hp; exact absurd (Finset.mem_univ ((p1, p2), p3)) hp

theorem particleHoleXi_transpose (N : ℕ) : (particleHoleXi N)ᵀ = particleHoleXi N := by
  ext i j
  obtain ⟨p, rfl⟩ := (quadIndexEquiv N).surjective i
  obtain ⟨q, rfl⟩ := (quadIndexEquiv N).surjective j
  simp only [particleHoleXi, Matrix.transpose_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Matrix.diagonal_apply]
  by_cases h : p = q <;> simp [h, eq_comm]

theorem tau3Mat_comm_sigma3Mat (N : ℕ) :
    tau3Mat N * sigma3Mat N = sigma3Mat N * tau3Mat N := by
  ext i j
  obtain ⟨⟨⟨s, a⟩, u⟩, rfl⟩ := (quadIndexEquiv N).surjective i
  obtain ⟨⟨⟨t, b⟩, v⟩, rfl⟩ := (quadIndexEquiv N).surjective j
  rw [Matrix.mul_apply, Matrix.mul_apply,
    ← Equiv.sum_comp (quadIndexEquiv N), ← Equiv.sum_comp (quadIndexEquiv N)]
  rw [Finset.sum_eq_single ((t, b), v), Finset.sum_eq_single ((s, a), u)]
  · simp only [tau3Mat, sigma3Mat, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_apply_apply, Matrix.of_apply, Matrix.diagonal_apply, ↓reduceIte]
    fin_cases s <;> fin_cases t <;> fin_cases a <;> fin_cases b <;>
      by_cases huv : u = v <;> simp [huv]
  · intro k _ hkp
    simp [sigma3Mat, hkp.symm]
  · intro hp; exact absurd (Finset.mem_univ ((s, a), u)) hp
  · intro k _ hkq
    simp [sigma3Mat, hkq]
  · intro hq; exact absurd (Finset.mem_univ ((t, b), v)) hq

theorem particleHoleXi_comm_sigma3Mat (N : ℕ) :
    particleHoleXi N * sigma3Mat N = sigma3Mat N * particleHoleXi N := by
  ext i j
  obtain ⟨p, rfl⟩ := (quadIndexEquiv N).surjective i
  obtain ⟨q, rfl⟩ := (quadIndexEquiv N).surjective j
  rw [Matrix.mul_apply, Matrix.mul_apply,
    ← Equiv.sum_comp (quadIndexEquiv N), ← Equiv.sum_comp (quadIndexEquiv N)]
  rw [Finset.sum_eq_single q, Finset.sum_eq_single p]
  · simp only [particleHoleXi, sigma3Mat, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_apply_apply, Matrix.diagonal_apply, ↓reduceIte]
    by_cases hpq : p = q
    · subst hpq; simp [mul_comm]
    · simp [hpq]
  · intro k _ hkp; simp [sigma3Mat, hkp.symm]
  · intro hp; exact absurd (Finset.mem_univ p) hp
  · intro k _ hkq; simp [sigma3Mat, hkq]
  · intro hq; exact absurd (Finset.mem_univ q) hq

theorem particleHoleXi_anticomm_tau3Mat (N : ℕ) :
    particleHoleXi N * tau3Mat N + tau3Mat N * particleHoleXi N = 0 := by
  ext i j
  obtain ⟨⟨⟨s, a⟩, u⟩, rfl⟩ := (quadIndexEquiv N).surjective i
  obtain ⟨⟨⟨t, b⟩, v⟩, rfl⟩ := (quadIndexEquiv N).surjective j
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply,
    ← Equiv.sum_comp (quadIndexEquiv N), ← Equiv.sum_comp (quadIndexEquiv N)]
  rw [Finset.sum_eq_single ((s, a), u), Finset.sum_eq_single ((t, b), v)]
  · simp only [particleHoleXi, tau3Mat, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_apply_apply, Matrix.diagonal_apply, Matrix.of_apply, Matrix.zero_apply, ↓reduceIte]
    fin_cases a <;> fin_cases b <;> by_cases hst : s = t <;> by_cases huv : u = v <;>
      simp [hst, huv]
  · intro k _ hkt; simp [particleHoleXi, hkt]
  · intro ht; exact absurd (Finset.mem_univ ((t, b), v)) ht
  · intro k _ hks; simp [particleHoleXi, hks.symm]
  · intro hs; exact absurd (Finset.mem_univ ((s, a), u)) hs

theorem tau3Mat_orthogonal_sigma3Mat (N : ℕ) :
    (tau3Mat N)ᵀ * sigma3Mat N * tau3Mat N = sigma3Mat N := by
  rw [tau3Mat_transpose, Matrix.neg_mul, neg_mul, Matrix.mul_assoc, ← tau3Mat_comm_sigma3Mat,
    ← Matrix.mul_assoc, tau3Mat_sq, Matrix.neg_mul, Matrix.one_mul, neg_neg]

theorem particleHoleXi_orthogonal_sigma3Mat (N : ℕ) :
    (particleHoleXi N)ᵀ * sigma3Mat N * particleHoleXi N = sigma3Mat N := by
  rw [particleHoleXi_transpose, Matrix.mul_assoc, ← particleHoleXi_comm_sigma3Mat,
    ← Matrix.mul_assoc, particleHoleXi_sq, Matrix.one_mul]

/-- The `ℤ₂ × ℤ₂` double grading laws on `ℝ^{4(N + 1)}`:
`τ₃² = -1`, `σ₃² = +1`, and `[τ₃, σ₃] = 0`. -/
theorem z2_z2_grading_laws (N : ℕ) :
    tau3Mat (N + 1) ^ 2 = -1 ∧
    sigma3Mat (N + 1) ^ 2 = 1 ∧
    tau3Mat (N + 1) * sigma3Mat (N + 1) = sigma3Mat (N + 1) * tau3Mat (N + 1) := by
  rw [pow_two, pow_two]
  exact ⟨tau3Mat_sq (N + 1), sigma3Mat_sq (N + 1), tau3Mat_comm_sigma3Mat (N + 1)⟩

/-- Coexistence of Kähler (`τ₃² = -1`), Krein (`σ₃² = +1`), particle–hole (`Ξ`), and
Cayley–Hestenes rotors on `ℝ^{4(N + 1)}`: any `σ₃`-skew generator `B` commuting with `τ₃`
produces a rational Cayley rotor `cayley B inv1pB` that preserves the Krein metric `σ₃`
and commutes with `τ₃`. -/
theorem coexistence_krein_cayley_rotor (N : ℕ)
    {B inv1pB : Matrix (Fin (4 * (N + 1))) (Fin (4 * (N + 1))) ℝ}
    (h_skew : sigma3Mat (N + 1) * B + Bᵀ * sigma3Mat (N + 1) = 0)
    (h_comm : tau3Mat (N + 1) * B = B * tau3Mat (N + 1))
    (hL : inv1pB * (1 + B) = 1) (hR : (1 + B) * inv1pB = 1) :
    (cayley B inv1pB)ᵀ * sigma3Mat (N + 1) * cayley B inv1pB = sigma3Mat (N + 1) ∧
    tau3Mat (N + 1) * cayley B inv1pB = cayley B inv1pB * tau3Mat (N + 1) :=
  ⟨krein_cayley_preserves_metric h_skew hR,
   krein_cayley_comm_complex_structure h_comm hL hR⟩

/-- Bridge between `sigma3Mat N` on `Fin (4 * N) → ℝ` and
`ChiralDoubledRealBlock.doubledKreinEta` on `DoubledRealCarrier (Fin (2 * N) → ℝ)`. -/
def doubledKreinVectorEquiv (N : ℕ) :
    (Fin (4 * N) → ℝ) ≃ₗ[ℝ] DoubledRealCarrier (Fin (2 * N) → ℝ) where
  toFun v :=
    (fun i => v (doubleIndexEquiv N (0, i)),
     fun i => v (doubleIndexEquiv N (1, i)))
  invFun p i :=
    let q := (doubleIndexEquiv N).symm i
    if q.1 = 0 then p.1 q.2 else p.2 q.2
  left_inv v := by
    ext i
    obtain ⟨⟨b, r⟩, rfl⟩ := (doubleIndexEquiv N).surjective i
    fin_cases b <;> simp
  right_inv p := by
    ext i <;> simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem sigma3Mat_intertwines_doubledKreinEta (N : ℕ) (v : Fin (4 * N) → ℝ) :
    doubledKreinVectorEquiv N ((sigma3Mat N).mulVec v) =
      doubledKreinEta (H := Fin (2 * N) → ℝ) (doubledKreinVectorEquiv N v) := by
  ext i
  · change ((sigma3Mat N).mulVec v) (doubleIndexEquiv N (0, i)) =
      v (doubleIndexEquiv N (0, i))
    obtain ⟨⟨b, r⟩, hir⟩ := (realifyIndexEquiv N).surjective i
    have hidx : doubleIndexEquiv N (0, i) = quadIndexEquiv N ((0, b), r) := by
      dsimp [quadIndexEquiv, doubleIndexEquiv, realifyIndexEquiv] at hir ⊢
      subst hir
      rfl
    rw [hidx, Matrix.mulVec, dotProduct, ← Equiv.sum_comp (quadIndexEquiv N)]
    rw [Finset.sum_eq_single ((0, b), r)]
    · simp [sigma3Mat]
    · intro k _ hk
      simp [sigma3Mat, hk.symm]
    · intro hk; exact absurd (Finset.mem_univ ((0, b), r)) hk
  · change ((sigma3Mat N).mulVec v) (doubleIndexEquiv N (1, i)) =
      -(v (doubleIndexEquiv N (1, i)))
    obtain ⟨⟨b, r⟩, hir⟩ := (realifyIndexEquiv N).surjective i
    have hidx : doubleIndexEquiv N (1, i) = quadIndexEquiv N ((1, b), r) := by
      dsimp [quadIndexEquiv, doubleIndexEquiv, realifyIndexEquiv] at hir ⊢
      subst hir
      rfl
    rw [hidx, Matrix.mulVec, dotProduct, ← Equiv.sum_comp (quadIndexEquiv N)]
    rw [Finset.sum_eq_single ((1, b), r)]
    · simp [sigma3Mat]
    · intro k _ hk
      simp [sigma3Mat, hk.symm]
    · intro hk; exact absurd (Finset.mem_univ ((1, b), r)) hk

/-! ## Section 4: `Cl(p + 1, q + 1) ≃ₐ[ℝ] M₂(Cl(p, q)) ≃ₐ[ℝ] Cl(p, q) ⊗[ℝ] Cl(1, 1)` & `Γ = e₊e₋` -/

/-- Ungraded real algebra isomorphism
`ClPQ (p + 1) (q + 1) ≃ₐ[ℝ] ClPQ p q ⊗[ℝ] ClPQ 1 1`, extending
`BrauerWallPeriodicity.clPQ_succ_succ_equiv_mat2` and `clPQ11EquivMat2` alongside the
Koszul-graded isomorphism `clPQ_succ_succ_graded`. -/
def clPQ_succ_succ_equiv_tensor (p q : ℕ) :
    ClPQ (p + 1) (q + 1) ≃ₐ[ℝ] ClPQ p q ⊗[ℝ] ClPQ 1 1 :=
  (clPQ_succ_succ_equiv_mat2 p q).trans
    ((matrixEquivTensor (Fin 2) ℝ (ClPQ p q)).trans
      (Algebra.TensorProduct.congr AlgEquiv.refl clPQ11EquivMat2.symm))

/-- Positive generator `e₊` of `ClPQ 1 1`. -/
def cl11PosGen : ClPQ 1 1 :=
  CliffordAlgebra.ι (realQuad 1 1) (fun _ => (1 : ℝ), 0)

/-- Negative generator `e₋` of `ClPQ 1 1`. -/
def cl11NegGen : ClPQ 1 1 :=
  CliffordAlgebra.ι (realQuad 1 1) (0, fun _ => (1 : ℝ))

/-- Natural `ℤ₂` chirality / volume element `Γ = e₊ e₋` in `ClPQ 1 1`. -/
def cl11VolumeGamma : ClPQ 1 1 :=
  cl11PosGen * cl11NegGen

theorem cl11PosGen_sq : cl11PosGen * cl11PosGen = 1 := by
  dsimp [cl11PosGen]
  rw [CliffordAlgebra.ι_sq_scalar]
  have hq : realQuad 1 1 (fun _ => (1 : ℝ), 0) = 1 := by
    simp [realQuad, posQuad]
  rw [hq, _root_.map_one]

theorem cl11NegGen_sq : cl11NegGen * cl11NegGen = -1 := by
  dsimp [cl11NegGen]
  rw [CliffordAlgebra.ι_sq_scalar]
  have hq : realQuad 1 1 (0, fun _ => (1 : ℝ)) = -1 := by
    simp [realQuad, posQuad]
  rw [hq, map_neg, _root_.map_one]

theorem cl11PosGen_anticomm_negGen :
    cl11PosGen * cl11NegGen + cl11NegGen * cl11PosGen = 0 := by
  dsimp [cl11PosGen, cl11NegGen]
  rw [CliffordAlgebra.ι_mul_ι_add_swap]
  have hpol : QuadraticMap.polar (realQuad 1 1)
      (fun _ => (1 : ℝ), (0 : Fin 1 → ℝ)) ((0 : Fin 1 → ℝ), fun _ => (1 : ℝ)) = 0 := by
    simp [QuadraticMap.polar, realQuad, posQuad]
  rw [hpol, map_zero]

theorem clPQ11EquivMat2_cl11PosGen :
    clPQ11EquivMat2 cl11PosGen = !![(0 : ℝ), 1; 1, 0] := by
  dsimp [clPQ11EquivMat2, cl11PosGen]
  rw [CliffordAlgebra.equivOfIsometry_apply, CliffordAlgebra.map_apply_ι]
  change InfoGeometry.Clifford.Cl11GradedMorita.cl11StandardEquiv
    (CliffordAlgebra.ι InfoGeometry.Clifford.Cl11Matrix.q11 (1, 0)) = !![(0 : ℝ), 1; 1, 0]
  rw [InfoGeometry.Clifford.Cl11GradedMorita.cl11StandardEquiv_iota_pos]
  rfl

theorem clPQ11EquivMat2_cl11NegGen :
    clPQ11EquivMat2 cl11NegGen = !![(0 : ℝ), -1; 1, 0] := by
  dsimp [clPQ11EquivMat2, cl11NegGen]
  rw [CliffordAlgebra.equivOfIsometry_apply, CliffordAlgebra.map_apply_ι]
  change InfoGeometry.Clifford.Cl11GradedMorita.cl11StandardEquiv
    (CliffordAlgebra.ι InfoGeometry.Clifford.Cl11Matrix.q11 (0, 1)) = !![(0 : ℝ), -1; 1, 0]
  rw [InfoGeometry.Clifford.Cl11GradedMorita.cl11StandardEquiv_iota_neg]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [InfoGeometry.Clifford.Cl11Matrix.Eminus]

theorem clPQ11EquivMat2_cl11VolumeGamma :
    clPQ11EquivMat2 cl11VolumeGamma = !![(1 : ℝ), 0; 0, -1] := by
  unfold cl11VolumeGamma
  rw [map_mul, clPQ11EquivMat2_cl11PosGen, clPQ11EquivMat2_cl11NegGen]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem cl11VolumeGamma_sq : cl11VolumeGamma ^ 2 = 1 := by
  apply clPQ11EquivMat2.injective
  rw [pow_two, map_mul, _root_.map_one, clPQ11EquivMat2_cl11VolumeGamma]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem cl11VolumeGamma_anticomm :
    cl11VolumeGamma * cl11PosGen + cl11PosGen * cl11VolumeGamma = 0 ∧
    cl11VolumeGamma * cl11NegGen + cl11NegGen * cl11VolumeGamma = 0 := by
  constructor
  · apply clPQ11EquivMat2.injective
    rw [map_add, map_mul, map_mul, map_zero, clPQ11EquivMat2_cl11VolumeGamma,
      clPQ11EquivMat2_cl11PosGen]
    ext i j; fin_cases i <;> fin_cases j <;>
      · simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply]
        norm_num
  · apply clPQ11EquivMat2.injective
    rw [map_add, map_mul, map_mul, map_zero, clPQ11EquivMat2_cl11VolumeGamma,
      clPQ11EquivMat2_cl11NegGen]
    ext i j; fin_cases i <;> fin_cases j <;>
      · simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply]
        norm_num

theorem clPQ_succ_succ_equiv_tensor_gamma (p q : ℕ) :
    clPQ_succ_succ_equiv_tensor p q
      (CliffordAlgebra.ι (realQuad (p + 1) (q + 1)) (Pi.single 0 (1 : ℝ), 0) *
        CliffordAlgebra.ι (realQuad (p + 1) (q + 1)) (0, Pi.single 0 (1 : ℝ))) =
      (1 : ClPQ p q) ⊗ₜ[ℝ] cl11VolumeGamma := by
  have hpos :
      CliffordAlgebra.prodEquiv InfoGeometry.Clifford.Cl11Matrix.q11 (realQuad p q)
        (CliffordAlgebra.equivOfIsometry (realQuadSuccSuccIso p q)
          (CliffordAlgebra.ι (realQuad (p + 1) (q + 1)) (Pi.single 0 (1 : ℝ), 0))) =
        (CliffordAlgebra.ι InfoGeometry.Clifford.Cl11Matrix.q11 (1, 0) ᵍ⊗ₜ[ℝ] (1 : ClPQ p q)) := by
    rw [CliffordAlgebra.equivOfIsometry_apply, CliffordAlgebra.map_apply_ι]
    change CliffordAlgebra.ofProd InfoGeometry.Clifford.Cl11Matrix.q11 (realQuad p q)
      (CliffordAlgebra.ι (InfoGeometry.Clifford.Cl11Matrix.q11.prod (realQuad p q)) ((1, 0), (0, 0))) = _
    rw [CliffordAlgebra.ofProd_ι_mk]
    have hz : CliffordAlgebra.ι (realQuad p q) ((0 : Fin p → ℝ), (0 : Fin q → ℝ)) = 0 :=
      LinearMap.map_zero _
    rw [hz]
    simp [GradedTensorProduct.tmul]
  have hneg :
      CliffordAlgebra.prodEquiv InfoGeometry.Clifford.Cl11Matrix.q11 (realQuad p q)
        (CliffordAlgebra.equivOfIsometry (realQuadSuccSuccIso p q)
          (CliffordAlgebra.ι (realQuad (p + 1) (q + 1)) (0, Pi.single 0 (1 : ℝ)))) =
        (CliffordAlgebra.ι InfoGeometry.Clifford.Cl11Matrix.q11 (0, 1) ᵍ⊗ₜ[ℝ] (1 : ClPQ p q)) := by
    rw [CliffordAlgebra.equivOfIsometry_apply, CliffordAlgebra.map_apply_ι]
    change CliffordAlgebra.ofProd InfoGeometry.Clifford.Cl11Matrix.q11 (realQuad p q)
      (CliffordAlgebra.ι (InfoGeometry.Clifford.Cl11Matrix.q11.prod (realQuad p q)) ((0, 1), (0, 0))) = _
    rw [CliffordAlgebra.ofProd_ι_mk]
    have hz : CliffordAlgebra.ι (realQuad p q) ((0 : Fin p → ℝ), (0 : Fin q → ℝ)) = 0 :=
      LinearMap.map_zero _
    rw [hz]
    simp [GradedTensorProduct.tmul]
  have hmat :
      InfoGeometry.Algebra.Z2GradedKoszulTensor.cl11_koszulTensor_equiv_matrix2
        (CliffordAlgebra.evenOdd (realQuad p q))
        (CliffordAlgebra.ι InfoGeometry.Clifford.Cl11Matrix.q11 (1, 0) ᵍ⊗ₜ[ℝ] (1 : ClPQ p q) *
          (CliffordAlgebra.ι InfoGeometry.Clifford.Cl11Matrix.q11 (0, 1) ᵍ⊗ₜ[ℝ] (1 : ClPQ p q))) =
        !![(1 : ClPQ p q), 0; 0, -1] := by
    rw [map_mul]
    simp only [InfoGeometry.Algebra.Z2GradedKoszulTensor.cl11_koszulTensor_equiv_matrix2,
      InfoGeometry.Clifford.Cl11GradedTensorMorita.tensorMatrixEquiv_head]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [InfoGeometry.Clifford.Cl11Matrix.J1, InfoGeometry.Clifford.Cl11Matrix.Eminus,
        Matrix.mul_apply, Fin.sum_univ_two]
  have hinner : clPQ_succ_succ_equiv_mat2 p q
      (CliffordAlgebra.ι (realQuad (p + 1) (q + 1)) (Pi.single 0 (1 : ℝ), 0) *
        CliffordAlgebra.ι (realQuad (p + 1) (q + 1)) (0, Pi.single 0 (1 : ℝ))) =
      !![(1 : ClPQ p q), 0; 0, -1] := by
    dsimp [clPQ_succ_succ_equiv_mat2]
    rw [map_mul, map_mul, hpos, hneg, hmat]
  change Algebra.TensorProduct.congr (AlgEquiv.refl : ClPQ p q ≃ₐ[ℝ] ClPQ p q)
      clPQ11EquivMat2.symm
      (matrixEquivTensor (Fin 2) ℝ (ClPQ p q)
        (clPQ_succ_succ_equiv_mat2 p q _)) = (1 : ClPQ p q) ⊗ₜ[ℝ] cl11VolumeGamma
  rw [hinner]
  have hsymm : matrixEquivTensor (Fin 2) ℝ (ClPQ p q) !![(1 : ClPQ p q), 0; 0, -1] =
      (1 : ClPQ p q) ⊗ₜ[ℝ] !![(1 : ℝ), 0; 0, -1] := by
    apply (matrixEquivTensor (Fin 2) ℝ (ClPQ p q)).symm.injective
    rw [AlgEquiv.symm_apply_apply]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [matrixEquivTensor_apply_symm]
  rw [hsymm]
  rw [Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul]
  dsimp
  rw [← clPQ11EquivMat2_cl11VolumeGamma, AlgEquiv.symm_apply_apply]

/-- At `(p, q) = (4, 4)` (`N = 8` for `4N = 32`), `Cl(5, 5)` admits both the Koszul-graded
tensor decomposition `clPQ_succ_succ_graded 4 4` and the ungraded tensor decomposition
`clPQ_succ_succ_equiv_tensor 4 4`, matching `Cl44Cl11Periodicity.cl44TensorCl11EquivCl55`
and `CuntzO2SplitClifford55CARTower.cl55EquivMat32`. -/
theorem cl55_koszul_and_ungraded_periodicity :
    Module.finrank ℝ (ClPQ 5 5) = 32 ^ 2 ∧
    Module.finrank ℝ (ClPQ 4 4 ⊗[ℝ] ClPQ 1 1) = 32 ^ 2 ∧
    4 * 8 = 32 ∧
    Nonempty (ClPQ 5 5 ≃ₐ[ℝ] Matrix (Fin 32) (Fin 32) ℝ) ∧
    Nonempty (ClPQ 5 5 ≃ₐ[ℝ] ClPQ 4 4 ⊗[ℝ] ClPQ 1 1) ∧
    Nonempty (GradedAlgEquiv (clPQGraded 5 5) ((superMatAlg 1 1).koszulTensor (clPQGraded 4 4))) :=
  ⟨by rw [(clPQ_finrank 5 5).2]; norm_num,
   by rw [(clPQ_succ_succ_equiv_tensor 4 4).symm.toLinearEquiv.finrank_eq, (clPQ_finrank 5 5).2]
      norm_num,
   by norm_num,
   ⟨cl55EquivMat32⟩,
   ⟨clPQ_succ_succ_equiv_tensor 4 4⟩,
   ⟨clPQ_succ_succ_graded 4 4⟩⟩

/-! ## Section 5: Closed Non-Commutativity Witnesses -/

/-- Closed non-commutativity witness on `4(N + 1) × 4(N + 1)` real Krein matrices. -/
theorem krein4N_noncommutative (N : ℕ) :
    tau3Mat (N + 1) * particleHoleXi (N + 1) ≠ particleHoleXi (N + 1) * tau3Mat (N + 1) := by
  intro h
  have hanti := particleHoleXi_anticomm_tau3Mat (N + 1)
  have hmul : (2 : ℝ) • (tau3Mat (N + 1) * particleHoleXi (N + 1)) = 0 := by
    rw [two_smul]
    calc tau3Mat (N + 1) * particleHoleXi (N + 1) +
          tau3Mat (N + 1) * particleHoleXi (N + 1)
        = particleHoleXi (N + 1) * tau3Mat (N + 1) +
          tau3Mat (N + 1) * particleHoleXi (N + 1) := by rw [h]
      _ = 0 := hanti
  have hz : tau3Mat (N + 1) * particleHoleXi (N + 1) = 0 :=
    (smul_eq_zero.mp hmul).resolve_left (by norm_num)
  have hsq : tau3Mat (N + 1) * (tau3Mat (N + 1) * particleHoleXi (N + 1)) *
      particleHoleXi (N + 1) = 0 := by
    rw [hz, Matrix.mul_zero, Matrix.zero_mul]
  rw [show tau3Mat (N + 1) * (tau3Mat (N + 1) * particleHoleXi (N + 1)) * particleHoleXi (N + 1) =
      (tau3Mat (N + 1) * tau3Mat (N + 1)) * (particleHoleXi (N + 1) * particleHoleXi (N + 1)) by
      noncomm_ring,
    tau3Mat_sq, particleHoleXi_sq, Matrix.neg_mul, Matrix.one_mul, neg_eq_zero] at hsq
  have h00 := congrFun (congrFun hsq 0) 0
  simp at h00

/-- Closed non-commutativity witness on `20 × 20` doubled Krein matrices. -/
theorem krein20_noncommutative :
    tau3Mat 5 * particleHoleXi 5 ≠ particleHoleXi 5 * tau3Mat 5 :=
  krein4N_noncommutative 4

/-- Closed non-commutativity witness in `ClPQ 1 1`. -/
theorem cl11_noncommutative :
    cl11PosGen * cl11NegGen ≠ cl11NegGen * cl11PosGen := by
  intro h
  have hanti := cl11PosGen_anticomm_negGen
  rw [h, ← two_smul ℝ] at hanti
  have hz : cl11NegGen * cl11PosGen = 0 :=
    (smul_eq_zero.mp hanti).resolve_left (by norm_num)
  have hsq := congrArg (fun x => cl11NegGen * x * cl11PosGen) hz
  rw [mul_zero, zero_mul,
    show cl11NegGen * (cl11NegGen * cl11PosGen) * cl11PosGen =
      (cl11NegGen * cl11NegGen) * (cl11PosGen * cl11PosGen) by noncomm_ring,
    cl11NegGen_sq, cl11PosGen_sq, neg_mul, one_mul, neg_eq_zero] at hsq
  have hmat := congrArg clPQ11EquivMat2 hsq
  rw [_root_.map_one, map_zero] at hmat
  have h00 := congrFun (congrFun hmat 0) 0
  norm_num at h00

end InfoGeometry.Krein.DoubleRealKreinGrading
