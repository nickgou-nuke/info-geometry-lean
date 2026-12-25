/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Algebraic.GeneralizedNarainLattice
import InfoGeometry.Canonical.PalatiniBoundaryStokesBridge
import InfoGeometry.Canonical.ChernSimonsGaugeInvarianceBridge
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Sqrt
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Generalized Abelian Narain-Chern-Simons Theory & Chiral Boundary Split

Formalizes Sections 5.1–5.2, 5.3.1–5.3.2, 6.2, and 7 of El Hassan Saidi,
*From Lie Superalgebra Root Lattices to Generalized Narain-Chern-Simons Theory* (`arXiv:2612.05626v1`):
1. `etaDiagonal N p : Matrix (Fin N) (Fin N) ℝ`: canonical signature-`(p, N - p)` diagonal form.
2. `AbelianNarainCSData N`: integral symmetric nondegenerate `K`-matrix, inertia counts `(p, q)`
   (`p + q = N`), realification `KR`, and real congruence `Wᵀ * KR * W = etaDiagonal N p` (`W.det ≠ 0`),
   with closed constructive T17 inhabitants `canonicalHyperbolicCSData` (`N = 2, p = 1, q = 1`) and
   `canonicalEuclideanCSData N`.
3. **Sylvester Inertia Uniqueness (`sylvester_inertia_unique`)**: if `W₁ᵀ * KR * W₁ = etaDiagonal N p₁`
   and `W₂ᵀ * KR * W₂ = etaDiagonal N p₂` with `W₁.det ≠ 0`, `W₂.det ≠ 0`, then `p₁ = p₂` (and `q₁ = q₂`),
   making `chiralCentralChargeImbalance D = (p : ℤ) - q`, `extraU1Rank D = |p - q|` (`ν`), and
   `balancedRank D = min p q` (`r`, satisfying `2 * r + ν = N`, realizing
   `U(1)_L^r × U(1)_R^r × U(1)_extra^ν`) intrinsic invariants of `K`.
4. Bosonic vs. spin Chern-Simons dichotomy (`bosonicCS_iff_even_lattice`, `isSpinCS_iff_odd_lattice`).
5. `AbelianCSComplex` extending `StokesBoundaryComplex` (`PalatiniBoundaryStokesBridge`), with:
   - closed constructive T17 inhabitant `canonicalAbelianCSComplex`,
   - bulk flatness `KR *ᵥ F = 0 → F = 0` from `K.det ≠ 0`,
   - `GL(N, ℤ)` period-lattice invariance vs. non-unimodular `D ↦ D / 2` charge-lattice shift,
   - chiral boundary projector split `P_minus := 1 - P_plus` (`P_plus * P_minus = 0`,
     `P_minus * P_plus = 0`), `Θ = v • P_plus - v • P_minus`, symmetric boundary variational
     compatibility `(KR * Θ)ᵀ = KR * Θ`, and `(I_N ∂_t - Θ ∂_x) Y = 0 ↔ (∂_t - v ∂_x)(P_plus Y) = 0 ∧
     (∂_t + v ∂_x)(P_minus Y) = 0`.
6. Direct realization of balanced `rank2rSuperGram` (`U(1)_L^r × U(1)_R^r`, bosonic) and unbalanced
   `rank3rSuperGram` (`U(1)_L^r × U(1)_R^r × U(1)_extra^ν`, spin-CS for `r ≥ 1`) inside
   `AbelianNarainCSData`.
-/

namespace InfoGeometry.Canonical.GeneralizedNarainChernSimons

open scoped BigOperators
open Matrix
open InfoGeometry.Superalgebra.GLpqRootWeightLattices
open InfoGeometry.Algebraic.SaidiSuperNarainOddReflectionBridge
open InfoGeometry.Algebraic.GeneralizedNarainLattice
open InfoGeometry.Canonical.PalatiniBoundaryStokesBridge

section SignatureAndSylvester

/-- Canonical real diagonal signature matrix `η_{p, N-p}` on `Fin N`. -/
def etaDiagonal (N p : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal (fun i : Fin N => if i.val < p then (1 : ℝ) else -1)

theorem etaDiagonal_symm (N p : ℕ) : (etaDiagonal N p)ᵀ = etaDiagonal N p := by
  simp [etaDiagonal]

theorem etaDiagonal_mul_self (N p : ℕ) : etaDiagonal N p * etaDiagonal N p = 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [etaDiagonal, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq,
      Matrix.one_apply_eq]
    split_ifs <;> norm_num
  · simp [etaDiagonal, Matrix.diagonal_mul_diagonal, hij]

theorem etaDiagonal_det_ne_zero (N p : ℕ) : (etaDiagonal N p).det ≠ 0 := by
  intro h0
  have h1 : (etaDiagonal N p * etaDiagonal N p).det = 1 := by
    rw [etaDiagonal_mul_self, Matrix.det_one]
  rw [Matrix.det_mul, h0, zero_mul] at h1
  exact zero_ne_one h1

/-- Quadratic form of `etaDiagonal N p` on `v : Fin N → ℝ`. -/
theorem dotProduct_etaDiagonal_mulVec (N p : ℕ) (v : Fin N → ℝ) :
    dotProduct v (etaDiagonal N p *ᵥ v) =
      ∑ i : Fin N, (if i.val < p then (1 : ℝ) else -1) * (v i) ^ 2 := by
  simp only [dotProduct, etaDiagonal, Matrix.mulVec_diagonal]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private def posSubmodule (N p : ℕ) : Submodule ℝ (Fin N → ℝ) where
  carrier := { v | ∀ i : Fin N, p ≤ i.val → v i = 0 }
  zero_mem' _ _ := rfl
  add_mem' {u v} hu hv i hi := by
    simp [hu i hi, hv i hi]
  smul_mem' c {v} hv i hi := by
    simp [hv i hi]

private def negSubmodule (N p : ℕ) : Submodule ℝ (Fin N → ℝ) where
  carrier := { v | ∀ i : Fin N, i.val < p → v i = 0 }
  zero_mem' _ _ := rfl
  add_mem' {u v} hu hv i hi := by
    simp [hu i hi, hv i hi]
  smul_mem' c {v} hv i hi := by
    simp [hv i hi]

private def posSubmoduleEquiv {N p : ℕ} (hp : p ≤ N) :
    posSubmodule N p ≃ₗ[ℝ] (Fin p → ℝ) where
  toFun v j := v.1 ⟨j.val, lt_of_lt_of_le j.isLt hp⟩
  invFun w := ⟨fun i => if h : i.val < p then w ⟨i.val, h⟩ else 0, by
    intro i hi
    simp [not_lt.mpr hi]⟩
  left_inv v := by
    ext i
    dsimp
    split_ifs with h
    · rfl
    · exact (v.2 i (not_lt.mp h)).symm
  right_inv w := by
    ext j
    simp [j.isLt]
  map_add' u v := by ext j; rfl
  map_smul' c v := by ext j; rfl

private def negSubmoduleEquiv {N p : ℕ} (hp : p ≤ N) :
    negSubmodule N p ≃ₗ[ℝ] (Fin (N - p) → ℝ) where
  toFun v j := v.1 ⟨p + j.val, by omega⟩
  invFun w := ⟨fun i => if h : p ≤ i.val then w ⟨i.val - p, by omega⟩ else 0, by
    intro i hi
    simp [not_le.mpr hi]⟩
  left_inv v := by
    ext i
    dsimp
    split_ifs with h
    · exact congrArg v.1 (Fin.ext (by dsimp; omega))
    · exact (v.2 i (not_le.mp h)).symm
  right_inv w := by
    ext j
    have hj : p ≤ p + j.val := Nat.le_add_right p j.val
    simp [hj]
  map_add' u v := by ext j; rfl
  map_smul' c v := by ext j; rfl

private theorem finrank_posSubmodule {N p : ℕ} (hp : p ≤ N) :
    Module.finrank ℝ (posSubmodule N p) = p := by
  rw [(posSubmoduleEquiv hp).finrank_eq, Module.finrank_fin_fun]

private theorem finrank_negSubmodule {N p : ℕ} (hp : p ≤ N) :
    Module.finrank ℝ (negSubmodule N p) = N - p := by
  rw [(negSubmoduleEquiv hp).finrank_eq, Module.finrank_fin_fun]

private theorem posSubmodule_quad_pos {N p : ℕ} {v : Fin N → ℝ}
    (hv : v ∈ posSubmodule N p) (hne : v ≠ 0) :
    0 < dotProduct v (etaDiagonal N p *ᵥ v) := by
  rw [dotProduct_etaDiagonal_mulVec]
  have hterm : ∀ i : Fin N,
      (if i.val < p then (1 : ℝ) else -1) * (v i) ^ 2 = (v i) ^ 2 := by
    intro i
    split_ifs with hi
    · ring
    · have h0 : v i = 0 := hv i (not_lt.mp hi)
      simp [h0]
  simp_rw [hterm]
  have hne_exists : ∃ i : Fin N, v i ≠ 0 := by
    by_contra h
    push_neg at h
    exact hne (funext h)
  rcases hne_exists with ⟨i₀, hi₀⟩
  refine Finset.sum_pos' (fun i _ => sq_nonneg (v i)) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  exact sq_pos_of_ne_zero hi₀

private theorem negSubmodule_quad_nonpos {N p : ℕ} {v : Fin N → ℝ}
    (hv : v ∈ negSubmodule N p) :
    dotProduct v (etaDiagonal N p *ᵥ v) ≤ 0 := by
  rw [dotProduct_etaDiagonal_mulVec]
  refine Finset.sum_nonpos fun i _ => ?_
  split_ifs with hi
  · have h0 : v i = 0 := hv i hi
    simp [h0]
  · nlinarith [sq_nonneg (v i)]

private theorem inertia_le_of_congruence {N p₁ p₂ : ℕ}
    (hp₁ : p₁ ≤ N) (hp₂ : p₂ ≤ N) (Q : Matrix (Fin N) (Fin N) ℝ)
    (hQ_det : Q.det ≠ 0) (hQ_cong : Qᵀ * etaDiagonal N p₁ * Q = etaDiagonal N p₂) :
    p₂ ≤ p₁ := by
  have hInj : Function.Injective Q.mulVecLin := by
    have hUnit : IsUnit Q.det := isUnit_iff_ne_zero.mpr hQ_det
    haveI : Invertible Q := Matrix.invertibleOfIsUnitDet Q hUnit
    intro x y hxy
    have h1 := congrArg (fun z => Q⁻¹ *ᵥ z) hxy
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Q hUnit] using h1
  let U : Submodule ℝ (Fin N → ℝ) := (posSubmodule N p₂).map Q.mulVecLin
  let V : Submodule ℝ (Fin N → ℝ) := negSubmodule N p₁
  have hU_dim : Module.finrank ℝ U = p₂ := by
    rw [(Submodule.equivMapOfInjective Q.mulVecLin hInj (posSubmodule N p₂)).symm.finrank_eq,
      finrank_posSubmodule hp₂]
  have hV_dim : Module.finrank ℝ V = N - p₁ := finrank_negSubmodule hp₁
  have hDisj : U ⊓ V = ⊥ := by
    rw [eq_bot_iff]
    intro w hw
    rcases hw with ⟨⟨v, hvPos, rfl⟩, hwNeg⟩
    by_cases hv0 : v = 0
    · simp [hv0]
    · have hPos : 0 < dotProduct (Q.mulVecLin v) (etaDiagonal N p₁ *ᵥ Q.mulVecLin v) := by
        have hEq :
            dotProduct (Q.mulVecLin v) (etaDiagonal N p₁ *ᵥ Q.mulVecLin v) =
              dotProduct v (etaDiagonal N p₂ *ᵥ v) := by
          calc
            dotProduct (Q *ᵥ v) (etaDiagonal N p₁ *ᵥ (Q *ᵥ v))
                = dotProduct v (Qᵀ *ᵥ (etaDiagonal N p₁ *ᵥ (Q *ᵥ v))) := by
                  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
                    dotProduct_comm]
            _ = dotProduct v ((Qᵀ * etaDiagonal N p₁ * Q) *ᵥ v) := by
                  simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
            _ = dotProduct v (etaDiagonal N p₂ *ᵥ v) := by rw [hQ_cong]
        rw [hEq]
        exact posSubmodule_quad_pos hvPos hv0
      have hNonpos : dotProduct (Q.mulVecLin v) (etaDiagonal N p₁ *ᵥ Q.mulVecLin v) ≤ 0 :=
        negSubmodule_quad_nonpos hwNeg
      linarith
  have hSum : Module.finrank ℝ U + Module.finrank ℝ V ≤ N := by
    have hEq := Submodule.finrank_sup_add_finrank_inf_eq U V
    rw [hDisj, show Module.finrank ℝ (⊥ : Submodule ℝ (Fin N → ℝ)) = 0 from finrank_bot ℝ (Fin N → ℝ),
      add_zero] at hEq
    rw [← hEq]
    calc Module.finrank ℝ (↥(U ⊔ V))
        ≤ Module.finrank ℝ (Fin N → ℝ) := Submodule.finrank_le (U ⊔ V)
      _ = N := Module.finrank_fin_fun ℝ
  rw [hU_dim, hV_dim] at hSum
  omega

/-- **Sylvester Inertia Uniqueness (`sylvester_inertia_unique`):**
If a real symmetric matrix `KR` is congruent to `etaDiagonal N p₁` via an invertible matrix `W₁`
and also congruent to `etaDiagonal N p₂` via an invertible matrix `W₂`, then `p₁ = p₂`. -/
theorem sylvester_inertia_unique {N : ℕ} (KR : Matrix (Fin N) (Fin N) ℝ)
    (W₁ W₂ : Matrix (Fin N) (Fin N) ℝ) (p₁ p₂ : ℕ)
    (hp₁ : p₁ ≤ N) (hp₂ : p₂ ≤ N)
    (hW₁_det : W₁.det ≠ 0) (hW₂_det : W₂.det ≠ 0)
    (hW₁ : W₁ᵀ * KR * W₁ = etaDiagonal N p₁)
    (hW₂ : W₂ᵀ * KR * W₂ = etaDiagonal N p₂) :
    p₁ = p₂ := by
  have hCong : ∀ (A B : Matrix (Fin N) (Fin N) ℝ) (pa pb : ℕ),
      A.det ≠ 0 → B.det ≠ 0 →
      Aᵀ * KR * A = etaDiagonal N pa → Bᵀ * KR * B = etaDiagonal N pb →
      (A⁻¹ * B).det ≠ 0 ∧ (A⁻¹ * B)ᵀ * etaDiagonal N pa * (A⁻¹ * B) = etaDiagonal N pb := by
    intro A B pa pb hAdet hBdet hA hB
    have hAu : IsUnit A.det := isUnit_iff_ne_zero.mpr hAdet
    refine ⟨?_, ?_⟩
    · rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
      exact mul_ne_zero (inv_ne_zero hAdet) hBdet
    · calc
        (A⁻¹ * B)ᵀ * etaDiagonal N pa * (A⁻¹ * B)
            = Bᵀ * (A⁻¹)ᵀ * (Aᵀ * KR * A) * (A⁻¹ * B) := by
              rw [hA, Matrix.transpose_mul, Matrix.mul_assoc]
        _ = Bᵀ * ((A⁻¹)ᵀ * Aᵀ) * KR * (A * A⁻¹) * B := by
              simp only [Matrix.mul_assoc]
        _ = Bᵀ * KR * B := by
              have h1 : (A⁻¹)ᵀ * Aᵀ = 1 := by
                rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv A hAu, Matrix.transpose_one]
              rw [h1, Matrix.mul_nonsing_inv A hAu, Matrix.mul_one, Matrix.mul_one]
        _ = etaDiagonal N pb := hB
  obtain ⟨hQ12_det, hQ12_cong⟩ := hCong W₁ W₂ p₁ p₂ hW₁_det hW₂_det hW₁ hW₂
  obtain ⟨hQ21_det, hQ21_cong⟩ := hCong W₂ W₁ p₂ p₁ hW₂_det hW₁_det hW₂ hW₁
  exact le_antisymm
    (inertia_le_of_congruence hp₂ hp₁ (W₂⁻¹ * W₁) hQ21_det hQ21_cong)
    (inertia_le_of_congruence hp₁ hp₂ (W₁⁻¹ * W₂) hQ12_det hQ12_cong)

end SignatureAndSylvester

section AbelianNarainCSDataSection

/-- Abelian Narain-Chern-Simons data of rank `N`:
an integral symmetric non-degenerate level matrix `K`, signature counts `(p, q)` with `p + q = N`,
and a real congruence `Wᵀ * KR * W = etaDiagonal N p` (`W.det ≠ 0`). -/
structure AbelianNarainCSData (N : ℕ) where
  K : Matrix (Fin N) (Fin N) ℤ
  hK_symm : Kᵀ = K
  hK_det : K.det ≠ 0
  p : ℕ
  q : ℕ
  hpq : p + q = N
  W : Matrix (Fin N) (Fin N) ℝ
  hW_det : W.det ≠ 0
  hW_cong : Wᵀ * K.map (Int.cast : ℤ → ℝ) * W = etaDiagonal N p

/-- Realification `K_ℝ` of the integer Chern-Simons level matrix `K`. -/
def AbelianNarainCSData.KR {N : ℕ} (D : AbelianNarainCSData N) : Matrix (Fin N) (Fin N) ℝ :=
  D.K.map (Int.cast : ℤ → ℝ)

/-- Canonical T17 closed constructive inhabitant for `N = 2, p = 1, q = 1`:
the rank-2 hyperbolic Narain cell `K = !![0, 1; 1, 0]` (`gramC2`) diagonalized by
`W = !![1/2, 1/2; 1, -1]` (`det W = -1 ≠ 0`). -/
noncomputable def canonicalHyperbolicCSData : AbelianNarainCSData 2 where
  K := gramC2
  hK_symm := by ext i j; fin_cases i <;> fin_cases j <;> simp [gramC2]
  hK_det := by simp [gramC2, Matrix.det_fin_two]
  p := 1
  q := 1
  hpq := rfl
  W := !![(1 / 2 : ℝ), 1 / 2; 1, -1]
  hW_det := by
    simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num
  hW_cong := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [gramC2, etaDiagonal, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- Canonical Euclidean T17 closed constructive inhabitant `K = I_N`, `(p, q) = (N, 0)` for any `N`. -/
def canonicalEuclideanCSData (N : ℕ) : AbelianNarainCSData N where
  K := 1
  hK_symm := Matrix.transpose_one
  hK_det := by simp
  p := N
  q := 0
  hpq := add_zero N
  W := 1
  hW_det := by simp
  hW_cong := by
    have hmap : ((1 : Matrix (Fin N) (Fin N) ℤ).map (Int.cast : ℤ → ℝ)) = 1 := by
      ext i j
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    rw [hmap, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [etaDiagonal, Matrix.diagonal_apply_eq, Matrix.one_apply_eq, i.isLt, ite_true]
    · simp [etaDiagonal, hij]

instance (N : ℕ) : Inhabited (AbelianNarainCSData N) :=
  ⟨canonicalEuclideanCSData N⟩

/-- Chiral central charge imbalance `c_L - c_R = ν = p - q` (Eq. 1 & §7). -/
def chiralCentralChargeImbalance {N : ℕ} (D : AbelianNarainCSData N) : ℤ :=
  (D.p : ℤ) - (D.q : ℤ)

/-- Number of extra chiral `U(1)` factors `ν = |p - q|` in `U(1)_L^r × U(1)_R^r × U(1)_extra^ν`. -/
def extraU1Rank {N : ℕ} (D : AbelianNarainCSData N) : ℕ :=
  Int.natAbs (chiralCentralChargeImbalance D)

/-- Balanced rank `r = min(p, q)` of the paired `U(1)_L^r × U(1)_R^r` sector. -/
def balancedRank {N : ℕ} (D : AbelianNarainCSData N) : ℕ :=
  Nat.min D.p D.q

/-- **Generalized Narain-CS Symmetry Split (`U(1)_L^r × U(1)_R^r × U(1)_extra^ν`):**
For every `D : AbelianNarainCSData N`, `2 * balancedRank D + extraU1Rank D = N`. -/
theorem abelianNarainCS_rank_split {N : ℕ} (D : AbelianNarainCSData N) :
    2 * balancedRank D + extraU1Rank D = N := by
  unfold balancedRank extraU1Rank chiralCentralChargeImbalance
  have hpq := D.hpq
  by_cases h : D.p ≤ D.q
  · simp only [Nat.min_def, h, ↓reduceIte]; omega
  · simp only [Nat.min_def, h, ↓reduceIte]; omega

/-- Intrinsic invariance of `(p, q)` and the chiral central charge imbalance under any choice
of real diagonalizing congruence `W` for the same integer `K`-matrix. -/
theorem abelianNarainCS_invariants_unique {N : ℕ} (D₁ D₂ : AbelianNarainCSData N)
    (hK : D₁.K = D₂.K) :
    D₁.p = D₂.p ∧ D₁.q = D₂.q ∧
    chiralCentralChargeImbalance D₁ = chiralCentralChargeImbalance D₂ ∧
    balancedRank D₁ = balancedRank D₂ ∧
    extraU1Rank D₁ = extraU1Rank D₂ := by
  have h1 := D₁.hpq
  have h2 := D₂.hpq
  have hp : D₁.p = D₂.p := by
    refine sylvester_inertia_unique (D₁.K.map (Int.cast : ℤ → ℝ)) D₁.W D₂.W D₁.p D₂.p
      (by omega) (by omega) D₁.hW_det D₂.hW_det D₁.hW_cong ?_
    rw [hK]
    exact D₂.hW_cong
  have hq : D₁.q = D₂.q := by omega
  refine ⟨hp, hq, ?_, ?_, ?_⟩
  · simp [chiralCentralChargeImbalance, hp, hq]
  · simp [balancedRank, hp, hq]
  · simp [extraU1Rank, chiralCentralChargeImbalance, hp, hq]

/-- A Narain-Chern-Simons theory is bosonic iff every diagonal level entry `K_{II}` is even. -/
def isBosonicCS {N : ℕ} (D : AbelianNarainCSData N) : Prop :=
  ∀ i : Fin N, (2 : ℤ) ∣ D.K i i

/-- A Narain-Chern-Simons theory is spin-CS iff it is not bosonic (some `K_{II}` is odd). -/
def isSpinCS {N : ℕ} (D : AbelianNarainCSData N) : Prop :=
  ¬ isBosonicCS D

/-- **Bosonic CS ⇔ Even Lattice Form:**
`isBosonicCS D` holds iff every charge vector `x : Fin N → ℤ` has even quadratic norm `2 ∣ xᵀ K x`. -/
theorem bosonicCS_iff_even_lattice {N : ℕ} (D : AbelianNarainCSData N) :
    isBosonicCS D ↔ ∀ x : Fin N → ℤ, (2 : ℤ) ∣ dotProduct x (D.K *ᵥ x) := by
  constructor
  · intro hBos
    exact even_quadForm_of_symm_evenDiag D.K D.hK_symm hBos
  · intro hEven i
    let e : Fin N → ℤ := fun j => if j = i then 1 else 0
    have he := hEven e
    have hQuad : dotProduct e (D.K *ᵥ e) = D.K i i := by
      simp only [dotProduct, Matrix.mulVec, e]
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte, one_mul]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hj; simp [hj]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      · intro j _ hj; simp [hj]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    rwa [hQuad] at he

theorem isSpinCS_iff_odd_lattice {N : ℕ} (D : AbelianNarainCSData N) :
    isSpinCS D ↔ ∃ x : Fin N → ℤ, ¬ ((2 : ℤ) ∣ dotProduct x (D.K *ᵥ x)) := by
  unfold isSpinCS
  rw [bosonicCS_iff_even_lattice]
  push_neg
  rfl

end AbelianNarainCSDataSection

section SuperalgebraToNarainCS

private theorem diagonal_perm_congruence {N : ℕ} (d : Fin N → ℝ)
    (hd : ∀ i : Fin N, d i = 1 ∨ d i = -1) :
    let p := (Finset.univ.filter (fun i : Fin N => d i = 1)).card
    ∃ P : Matrix (Fin N) (Fin N) ℝ, P.det ≠ 0 ∧ Pᵀ * Matrix.diagonal d * P = etaDiagonal N p := by
  intro p
  let S := { i : Fin N // d i = 1 }
  let Sc := { i : Fin N // ¬ (d i = 1) }
  have hp : Fintype.card S = p := Fintype.card_subtype _
  have hq : Fintype.card Sc = N - p := by
    have hsum := Fintype.card_subtype_compl (fun i : Fin N => d i = 1)
    rw [Fintype.card_fin] at hsum
    rw [← hp]
    exact hsum
  let e1 : S ≃ Fin p := Fintype.equivFinOfCardEq hp
  let e2 : Sc ≃ Fin (N - p) := Fintype.equivFinOfCardEq hq
  have hpN : p ≤ N := by
    rw [← hp]
    have := Fintype.card_subtype_le (fun i : Fin N => d i = 1)
    rwa [Fintype.card_fin] at this
  let eSum : Fin p ⊕ Fin (N - p) ≃ Fin N :=
    { toFun := Sum.elim (fun j => ⟨j.val, lt_of_lt_of_le j.isLt hpN⟩)
        (fun j => ⟨p + j.val, by omega⟩)
      invFun := fun k =>
        if h : k.val < p then Sum.inl ⟨k.val, h⟩
        else Sum.inr ⟨k.val - p, by omega⟩
      left_inv := fun x => by
        rcases x with j | j
        · simp [j.isLt]
        · have hnot : ¬ (p + j.val < p) := by omega
          simp [hnot]
      right_inv := fun k => by
        by_cases h : k.val < p
        · simp [h]
        · apply Fin.ext; simp [h]; omega }
  let σ : Equiv.Perm (Fin N) :=
    (eSum.symm.trans (Equiv.sumCongr e1.symm e2.symm)).trans (Equiv.sumCompl (fun i : Fin N => d i = 1))
  let P : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j => if i = σ j then (1 : ℝ) else 0
  refine ⟨P, ?_, ?_⟩
  · have hPT_mul : Pᵀ * P = 1 := by
      ext a b
      rw [Matrix.mul_apply]
      simp only [Matrix.transpose_apply, P, Matrix.of_apply]
      rw [Finset.sum_eq_single (σ a)]
      · simp only [↓reduceIte, one_mul, Matrix.one_apply]
        by_cases hab : a = b
        · subst hab; simp
        · simp [hab, σ.injective.ne hab]
      · intro i _ hi
        simp [hi, Ne.symm hi]
      · intro ha; exact (ha (Finset.mem_univ (σ a))).elim
    intro h0
    have h1 : (Pᵀ * P).det = 1 := by rw [hPT_mul, Matrix.det_one]
    rw [Matrix.det_mul, Matrix.det_transpose, h0, mul_zero] at h1
    exact zero_ne_one h1
  · ext a b
    have hEntry : (Pᵀ * Matrix.diagonal d * P) a b =
        if a = b then d (σ a) else 0 := by
      rw [Matrix.mul_assoc, Matrix.mul_apply]
      simp only [Matrix.transpose_apply, P, Matrix.of_apply]
      rw [Finset.sum_eq_single (σ a)]
      · simp only [↓reduceIte, one_mul]
        rw [Matrix.mul_apply, Finset.sum_eq_single (σ b)]
        · simp only [Matrix.diagonal_apply, ↓reduceIte, mul_one]
          by_cases hab : a = b
          · subst hab; simp
          · simp [hab, σ.injective.ne hab]
        · intro j _ hj
          simp [hj]
        · intro hb; exact (hb (Finset.mem_univ (σ b))).elim
      · intro i _ hi
        simp [hi, Ne.symm hi]
      · intro ha; exact (ha (Finset.mem_univ (σ a))).elim
    rw [hEntry]
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte, etaDiagonal, Matrix.diagonal_apply_eq]
      by_cases hlt : a.val < p
      · simp only [hlt, ↓reduceIte]
        have hmem : σ a = (e1.symm ⟨a.val, hlt⟩).1 := by
          dsimp only [σ, Equiv.trans_apply, Equiv.sumCongr_apply]
          have hsum : eSum.symm a = Sum.inl ⟨a.val, hlt⟩ := by
            apply eSum.injective
            simp [eSum, hlt]
          rw [hsum]
          rfl
        rw [hmem]
        exact (e1.symm ⟨a.val, hlt⟩).2
      · simp only [hlt, ↓reduceIte]
        have hmem : σ a = (e2.symm ⟨a.val - p, by omega⟩).1 := by
          dsimp only [σ, Equiv.trans_apply, Equiv.sumCongr_apply]
          have hsum : eSum.symm a = Sum.inr ⟨a.val - p, by omega⟩ := by
            apply eSum.injective
            simp [eSum, hlt]
          rw [hsum]
          rfl
        have hne : d (σ a) ≠ 1 := by
          rw [hmem]
          exact (e2.symm ⟨a.val - p, by omega⟩).2
        rcases hd (σ a) with h1 | hm1
        · exact absurd h1 hne
        · exact hm1
    · simp [etaDiagonal, hab]

private noncomputable def sl21BlockW (a : Fin 6) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / Real.sqrt 2) • (sl21CongruenceW a).map (Int.cast : ℤ → ℝ)

private theorem sl21BlockW_det_ne_zero (a : Fin 6) : (sl21BlockW a).det ≠ 0 := by
  unfold sl21BlockW
  rw [Matrix.det_smul, Fintype.card_fin]
  have hsqrt : (1 / Real.sqrt 2 : ℝ) ^ 2 = 1 / 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  rw [hsqrt]
  have hW : ((sl21CongruenceW a).map (Int.cast : ℤ → ℝ)).det = 2 ∨
      ((sl21CongruenceW a).map (Int.cast : ℤ → ℝ)).det = -2 := by
    fin_cases a <;> simp [sl21CongruenceW, Matrix.det_fin_two] <;> norm_num
  rcases hW with h | h <;> rw [h] <;> norm_num

private theorem sl21BlockW_cong (a : Fin 6) :
    (sl21BlockW a)ᵀ * (sl21OddGram a).map (Int.cast : ℤ → ℝ) * sl21BlockW a =
      !![(1 : ℝ), 0; 0, -1] := by
  have hZ := (sl21OddGram_congruence_diag a).1
  have hR : ((sl21CongruenceW a).map (Int.cast : ℤ → ℝ))ᵀ *
      (sl21OddGram a).map (Int.cast : ℤ → ℝ) *
      (sl21CongruenceW a).map (Int.cast : ℤ → ℝ) =
      diagTwoMinusTwo.map (Int.cast : ℤ → ℝ) := by
    calc
      ((sl21CongruenceW a).map (Int.cast : ℤ → ℝ))ᵀ *
          (sl21OddGram a).map (Int.cast : ℤ → ℝ) *
          (sl21CongruenceW a).map (Int.cast : ℤ → ℝ)
          = (((sl21CongruenceW a)ᵀ * sl21OddGram a * sl21CongruenceW a).map
              (Int.cast : ℤ → ℝ)) := by
            ext i j
            simp [Matrix.mul_apply, Fin.sum_univ_two]
      _ = diagTwoMinusTwo.map (Int.cast : ℤ → ℝ) := by rw [hZ]
  unfold sl21BlockW
  rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, hR, smul_smul]
  have hhalf : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2) = 1 / 2 := by
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    calc (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2)
        = 1 / (Real.sqrt 2 * Real.sqrt 2) := by ring
      _ = 1 / 2 := by rw [hsq]
  rw [hhalf]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagTwoMinusTwo] <;> norm_num

private noncomputable def embed1Block (c : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  !![c, 0, 0; 0, M 0 0, M 0 1; 0, M 1 0, M 1 1]

private theorem embed1Block_transpose (c : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (embed1Block c M)ᵀ = embed1Block c Mᵀ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [embed1Block]

private theorem embed1Block_mul (c₁ c₂ : ℝ) (M₁ M₂ : Matrix (Fin 2) (Fin 2) ℝ) :
    embed1Block c₁ M₁ * embed1Block c₂ M₂ = embed1Block (c₁ * c₂) (M₁ * M₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [embed1Block, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two]

private theorem embed1Block_det (c : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (embed1Block c M).det = c * M.det := by
  simp [embed1Block, Matrix.det_fin_three, Matrix.det_fin_two]
  ring

private noncomputable def rank3BlockW (tag : Bool × Fin 3) : Matrix (Fin 3) (Fin 3) ℝ :=
  match tag.1, tag.2 with
  | true, 0 => embed1Block 1 (sl21BlockW 0)
  | true, 1 => embed1Block 1 (sl21BlockW 1)
  | true, 2 => embed1Block 1 (sl21BlockW 2)
  | false, 0 => embed1Block 1 (sl21BlockW 5) * !![0, 1, 0; 1, 0, 0; 0, 0, 1]
  | false, 1 => embed1Block 1 (sl21BlockW 4) * !![0, 1, 0; 1, 0, 0; 0, 0, 1]
  | false, 2 => embed1Block 1 (sl21BlockW 3) * !![0, 1, 0; 1, 0, 0; 0, 0, 1]

private theorem rank3BlockW_det_ne_zero (tag : Bool × Fin 3) : (rank3BlockW tag).det ≠ 0 := by
  have hP : (!![(0 : ℝ), 1, 0; 1, 0, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℝ).det = -1 := by
    simp [Matrix.det_fin_three]
  rcases tag with ⟨b, a⟩
  cases b <;> fin_cases a
  · unfold rank3BlockW
    rw [Matrix.det_mul, embed1Block_det, one_mul, hP]
    exact mul_ne_zero (sl21BlockW_det_ne_zero 5) (by norm_num)
  · unfold rank3BlockW
    rw [Matrix.det_mul, embed1Block_det, one_mul, hP]
    exact mul_ne_zero (sl21BlockW_det_ne_zero 4) (by norm_num)
  · unfold rank3BlockW
    rw [Matrix.det_mul, embed1Block_det, one_mul, hP]
    exact mul_ne_zero (sl21BlockW_det_ne_zero 3) (by norm_num)
  · unfold rank3BlockW
    rw [embed1Block_det, one_mul]
    exact sl21BlockW_det_ne_zero 0
  · unfold rank3BlockW
    rw [embed1Block_det, one_mul]
    exact sl21BlockW_det_ne_zero 1
  · unfold rank3BlockW
    rw [embed1Block_det, one_mul]
    exact sl21BlockW_det_ne_zero 2

private theorem rank3BlockW_cong (tag : Bool × Fin 3) :
    (rank3BlockW tag)ᵀ * (rank3BlockGram tag).map (Int.cast : ℤ → ℝ) * rank3BlockW tag =
      if tag.1 then !![(1 : ℝ), 0, 0; 0, 1, 0; 0, 0, -1]
      else !![(1 : ℝ), 0, 0; 0, -1, 0; 0, 0, -1] := by
  have hConj : ∀ (c : ℝ) (a : Fin 6),
      (embed1Block 1 (sl21BlockW a))ᵀ *
          embed1Block c ((sl21OddGram a).map (Int.cast : ℤ → ℝ)) *
          embed1Block 1 (sl21BlockW a) =
        embed1Block c !![(1 : ℝ), 0; 0, -1] := by
    intro c a
    rw [embed1Block_transpose, embed1Block_mul, embed1Block_mul, sl21BlockW_cong a]
    simp
  have hSwapDiag :
      (!![(0 : ℝ), 1, 0; 1, 0, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *
        embed1Block (-1) !![(1 : ℝ), 0; 0, -1] *
        !![(0 : ℝ), 1, 0; 1, 0, 0; 0, 0, 1] =
      !![(1 : ℝ), 0, 0; 0, -1, 0; 0, 0, -1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [embed1Block, Matrix.mul_apply, Fin.sum_univ_three]
  have hPermCong : ∀ (a : Fin 6),
      (embed1Block 1 (sl21BlockW a) * !![0, 1, 0; 1, 0, 0; 0, 0, 1])ᵀ *
          embed1Block (-1) ((sl21OddGram a).map (Int.cast : ℤ → ℝ)) *
          (embed1Block 1 (sl21BlockW a) * !![0, 1, 0; 1, 0, 0; 0, 0, 1]) =
        !![(1 : ℝ), 0, 0; 0, -1, 0; 0, 0, -1] := by
    intro a
    rw [Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (embed1Block 1 (sl21BlockW a))ᵀ,
      ← Matrix.mul_assoc ((embed1Block 1 (sl21BlockW a))ᵀ * _), hConj (-1) a,
      ← Matrix.mul_assoc, hSwapDiag]
  rcases tag with ⟨b, a⟩
  cases b <;> fin_cases a
  · have hK : (rank3BlockGram (false, 0)).map (Int.cast : ℤ → ℝ) =
        embed1Block (-1) ((sl21OddGram 5).map (Int.cast : ℤ → ℝ)) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [rank3BlockGram, gl12GramNegCentral, embed1Block, sl21OddGram, gramC3]
    change (embed1Block 1 (sl21BlockW 5) * !![0, 1, 0; 1, 0, 0; 0, 0, 1])ᵀ *
        (rank3BlockGram (false, 0)).map (Int.cast : ℤ → ℝ) *
        (embed1Block 1 (sl21BlockW 5) * !![0, 1, 0; 1, 0, 0; 0, 0, 1]) = _
    rw [hK, hPermCong 5]
    rfl
  · have hK : (rank3BlockGram (false, 1)).map (Int.cast : ℤ → ℝ) =
        embed1Block (-1) ((sl21OddGram 4).map (Int.cast : ℤ → ℝ)) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [rank3BlockGram, gl12GramNegCentral, embed1Block, sl21OddGram, gramC2]
    change (embed1Block 1 (sl21BlockW 4) * !![0, 1, 0; 1, 0, 0; 0, 0, 1])ᵀ *
        (rank3BlockGram (false, 1)).map (Int.cast : ℤ → ℝ) *
        (embed1Block 1 (sl21BlockW 4) * !![0, 1, 0; 1, 0, 0; 0, 0, 1]) = _
    rw [hK, hPermCong 4]
    rfl
  · have hK : (rank3BlockGram (false, 2)).map (Int.cast : ℤ → ℝ) =
        embed1Block (-1) ((sl21OddGram 3).map (Int.cast : ℤ → ℝ)) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [rank3BlockGram, gl12GramNegCentral, embed1Block, sl21OddGram, gramC1]
    change (embed1Block 1 (sl21BlockW 3) * !![0, 1, 0; 1, 0, 0; 0, 0, 1])ᵀ *
        (rank3BlockGram (false, 2)).map (Int.cast : ℤ → ℝ) *
        (embed1Block 1 (sl21BlockW 3) * !![0, 1, 0; 1, 0, 0; 0, 0, 1]) = _
    rw [hK, hPermCong 3]
    rfl
  · have hK : (rank3BlockGram (true, 0)).map (Int.cast : ℤ → ℝ) =
        embed1Block 1 ((sl21OddGram 0).map (Int.cast : ℤ → ℝ)) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [rank3BlockGram, gl21Gram, embed1Block, sl21OddGram, gramC1]
    change (embed1Block 1 (sl21BlockW 0))ᵀ *
        (rank3BlockGram (true, 0)).map (Int.cast : ℤ → ℝ) *
        embed1Block 1 (sl21BlockW 0) = _
    rw [hK, hConj 1 0]
    ext i j; fin_cases i <;> fin_cases j <;> simp [embed1Block]
  · have hK : (rank3BlockGram (true, 1)).map (Int.cast : ℤ → ℝ) =
        embed1Block 1 ((sl21OddGram 1).map (Int.cast : ℤ → ℝ)) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [rank3BlockGram, gl21Gram, embed1Block, sl21OddGram, gramC2]
    change (embed1Block 1 (sl21BlockW 1))ᵀ *
        (rank3BlockGram (true, 1)).map (Int.cast : ℤ → ℝ) *
        embed1Block 1 (sl21BlockW 1) = _
    rw [hK, hConj 1 1]
    ext i j; fin_cases i <;> fin_cases j <;> simp [embed1Block]
  · have hK : (rank3BlockGram (true, 2)).map (Int.cast : ℤ → ℝ) =
        embed1Block 1 ((sl21OddGram 2).map (Int.cast : ℤ → ℝ)) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [rank3BlockGram, gl21Gram, embed1Block, sl21OddGram, gramC3]
    change (embed1Block 1 (sl21BlockW 2))ᵀ *
        (rank3BlockGram (true, 2)).map (Int.cast : ℤ → ℝ) *
        embed1Block 1 (sl21BlockW 2) = _
    rw [hK, hConj 1 2]
    ext i j; fin_cases i <;> fin_cases j <;> simp [embed1Block]

private theorem assembleBlockDiag_map {r d : ℕ}
    (blocks : Fin r → Matrix (Fin d) (Fin d) ℤ) :
    (assembleBlockDiag blocks).map (Int.cast : ℤ → ℝ) =
      assembleBlockDiag (fun k => (blocks k).map (Int.cast : ℤ → ℝ)) := by
  ext i j
  unfold assembleBlockDiag
  simp only [Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  set pi := (blockFinEquiv r d).symm i
  set pj := (blockFinEquiv r d).symm j
  by_cases h : pi.2 = pj.2
  · simp [Matrix.blockDiagonal_apply, h]
  · simp [Matrix.blockDiagonal_apply, h]

/-- Realize any balanced `rank2rSuperGram r choices` as an `AbelianNarainCSData (r * 2)`
with signature `(r, r)` (`chiralCentralChargeImbalance = 0`, `isBosonicCS`). -/
noncomputable def rank2rAbelianNarainCS (r : ℕ) (choices : Fin r → Fin 6) :
    AbelianNarainCSData (r * 2) :=
  let W0 : Matrix (Fin (r * 2)) (Fin (r * 2)) ℝ :=
    assembleBlockDiag (fun k => sl21BlockW (choices k))
  let d : Fin (r * 2) → ℝ := fun idx =>
    if ((blockFinEquiv r 2).symm idx).1 = 0 then (1 : ℝ) else -1
  let hd : ∀ idx, d idx = 1 ∨ d idx = -1 := fun idx => by
    dsimp [d]; split_ifs <;> simp
  let P := Classical.choose (diagonal_perm_congruence d hd)
  let hP := Classical.choose_spec (diagonal_perm_congruence d hd)
  have hpCard : (Finset.univ.filter (fun idx : Fin (r * 2) => d idx = 1)).card = r := by
    have hEq :
        (Finset.univ.filter (fun idx : Fin (r * 2) => d idx = 1)) =
          Finset.univ.map ⟨fun k : Fin r => blockFinEquiv r 2 (0, k),
            fun k₁ k₂ h => by
              have h' := (blockFinEquiv r 2).injective h
              exact congrArg Prod.snd h'⟩ := by
      ext idx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      constructor
      · intro h1
        have hp0 : ((blockFinEquiv r 2).symm idx).1 = 0 := by
          by_contra hne
          simp [d, hne] at h1
          norm_num at h1
        refine ⟨((blockFinEquiv r 2).symm idx).2, ?_⟩
        conv_rhs => rw [← (blockFinEquiv r 2).apply_symm_apply idx]
        apply congrArg (blockFinEquiv r 2)
        exact Prod.ext hp0.symm rfl
      · rintro ⟨k, rfl⟩
        change d (blockFinEquiv r 2 (0, k)) = 1
        simp [d]
    rw [hEq, Finset.card_map, Finset.card_fin]
  { K := rank2rSuperGram r choices
    hK_symm := rank2rSuperGram_symm r choices
    hK_det := by
      rw [rank2rSuperGram_det]
      exact pow_ne_zero r (by norm_num)
    p := r
    q := r
    hpq := by omega
    W := W0 * P
    hW_det := by
      rw [Matrix.det_mul]
      refine mul_ne_zero ?_ hP.1
      unfold W0
      rw [assembleBlockDiag_det]
      exact Finset.prod_ne_zero_iff.mpr fun k _ => sl21BlockW_det_ne_zero (choices k)
    hW_cong := by
      have hW0 :
          W0ᵀ * (rank2rSuperGram r choices).map (Int.cast : ℤ → ℝ) * W0 =
            Matrix.diagonal d := by
        unfold W0 rank2rSuperGram
        rw [assembleBlockDiag_map, assembleBlockDiag_transpose,
          assembleBlockDiag_mul, assembleBlockDiag_mul]
        have hBlocks :
            (fun k => (sl21BlockW (choices k))ᵀ *
                (sl21OddGram (choices k)).map (Int.cast : ℤ → ℝ) * sl21BlockW (choices k)) =
              fun _ => !![(1 : ℝ), 0; 0, -1] := by
          ext k i j
          exact congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M i j)
            (sl21BlockW_cong (choices k))
        rw [hBlocks]
        ext i j
        unfold assembleBlockDiag
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.diagonal_apply]
        by_cases hij : i = j
        · subst hij
          rw [Matrix.blockDiagonal_apply_eq]
          dsimp [d]
          have hval : ((blockFinEquiv r 2).symm i).1 = 0 ∨ ((blockFinEquiv r 2).symm i).1 = 1 := by
            have := ((blockFinEquiv r 2).symm i).1.isLt; omega
          rcases hval with h0 | h0 <;> simp [h0]
        · set pi := (blockFinEquiv r 2).symm i
          set pj := (blockFinEquiv r 2).symm j
          by_cases hk : pi.2 = pj.2
          · simp only [Matrix.blockDiagonal_apply, hk, ite_true]
            have h1 : pi.1 ≠ pj.1 := by
              intro heq
              apply hij
              apply (blockFinEquiv r 2).symm.injective
              exact Prod.ext heq hk
            have hvals : (pi.1 = 0 ∨ pi.1 = 1) ∧ (pj.1 = 0 ∨ pj.1 = 1) :=
              ⟨by have := pi.1.isLt; omega, by have := pj.1.isLt; omega⟩
            rcases hvals with ⟨hpi | hpi, hpj | hpj⟩ <;>
              first | exact False.elim (h1 (hpi.trans hpj.symm)) | simp [hij, hpi, hpj]
          · rw [Matrix.blockDiagonal_apply_ne _ _ _ hk]
            simp [hij]
      calc
        (W0 * P)ᵀ * (rank2rSuperGram r choices).map (Int.cast : ℤ → ℝ) * (W0 * P)
            = Pᵀ * (W0ᵀ * (rank2rSuperGram r choices).map (Int.cast : ℤ → ℝ) * W0) * P := by
              rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
        _ = Pᵀ * Matrix.diagonal d * P := by rw [hW0]
        _ = etaDiagonal (r * 2) r := by
              convert hP.2 using 2
              exact hpCard.symm }

theorem rank2rAbelianNarainCS_isBosonic_balanced (r : ℕ) (choices : Fin r → Fin 6) :
    isBosonicCS (rank2rAbelianNarainCS r choices) ∧
    chiralCentralChargeImbalance (rank2rAbelianNarainCS r choices) = 0 ∧
    balancedRank (rank2rAbelianNarainCS r choices) = r ∧
    extraU1Rank (rank2rAbelianNarainCS r choices) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    exact rank2rSuperGram_evenDiag r choices i
  · simp [chiralCentralChargeImbalance, rank2rAbelianNarainCS]
  · simp [balancedRank, rank2rAbelianNarainCS]
  · simp [extraU1Rank, chiralCentralChargeImbalance, rank2rAbelianNarainCS]

/-- Realize any unbalanced `rank3rSuperGram r s` as an `AbelianNarainCSData (r * 3)`
with exact signature counts `(2r - n, r + n)` and chiral imbalance `ν = r - 2n`. -/
noncomputable def rank3rAbelianNarainCS (r : ℕ) (s : Fin r → Bool × Fin 3) :
    AbelianNarainCSData (r * 3) :=
  let W0 : Matrix (Fin (r * 3)) (Fin (r * 3)) ℝ :=
    assembleBlockDiag (fun k => rank3BlockW (s k))
  let d : Fin (r * 3) → ℝ := fun idx =>
    let p := (blockFinEquiv r 3).symm idx
    if p.1 = 0 then (1 : ℝ)
    else if p.1 = 1 then (if (s p.2).1 then (1 : ℝ) else -1)
    else -1
  let hd : ∀ idx, d idx = 1 ∨ d idx = -1 := fun idx => by
    dsimp [d]; split_ifs <;> simp
  let P := Classical.choose (diagonal_perm_congruence d hd)
  let hP := Classical.choose_spec (diagonal_perm_congruence d hd)
  have hpCard :
      (Finset.univ.filter (fun idx : Fin (r * 3) => d idx = 1)).card = rank3rPosCount r s := by
    have hPart :
        (Finset.univ.filter (fun idx : Fin (r * 3) => d idx = 1)).card =
          r + (Finset.univ.filter (fun k : Fin r => (s k).1 = true)).card := by
      have hPre :
          (Finset.univ.filter (fun idx : Fin (r * 3) => d idx = 1)) =
            Finset.map ⟨blockFinEquiv r 3, (blockFinEquiv r 3).injective⟩
              ((Finset.univ : Finset (Fin 3 × Fin r)).filter
                (fun q => q.1 = 0 ∨ (q.1 = 1 ∧ (s q.2).1 = true))) := by
        ext idx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Function.Embedding.coeFn_mk]
        constructor
        · intro h1
          refine ⟨(blockFinEquiv r 3).symm idx, ?_, (blockFinEquiv r 3).apply_symm_apply idx⟩
          dsimp [d] at h1
          match hm : ((blockFinEquiv r 3).symm idx).1 with
          | 0 => left; rfl
          | 1 =>
            right; refine ⟨rfl, ?_⟩
            simp only [hm] at h1
            by_cases hst : (s ((blockFinEquiv r 3).symm idx).2).1 = true
            · exact hst
            · simp [hst] at h1; norm_num at h1
          | 2 => simp [hm] at h1; norm_num at h1
        · rintro ⟨⟨a, k⟩, ha, rfl⟩
          dsimp [d]
          simp only [Equiv.symm_apply_apply]
          rcases ha with rfl | ⟨rfl, hst⟩
          · simp
          · simp [hst]
      rw [hPre, Finset.card_map]
      have hSplit :
          (Finset.univ.filter (fun q : Fin 3 × Fin r => q.1 = 0 ∨ (q.1 = 1 ∧ (s q.2).1 = true))).card =
            (Finset.univ.filter (fun q : Fin 3 × Fin r => q.1 = 0)).card +
            (Finset.univ.filter (fun q : Fin 3 × Fin r => q.1 = 1 ∧ (s q.2).1 = true)).card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1
          ext q
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        · rw [Finset.disjoint_left]
          intro q h0 h1
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h0 h1
          rw [h0] at h1
          exact absurd h1.1 (by decide)
      rw [hSplit]
      congr 1
      · conv_rhs => rw [← Finset.card_fin r]
        refine Finset.card_bij (fun (q : Fin 3 × Fin r) _ => q.2) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro q₁ h1 q₂ h2 heq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          exact Prod.ext (h1.trans h2.symm) heq
        · intro k _
          exact ⟨(0, k), by simp, rfl⟩
      · refine Finset.card_bij (fun (q : Fin 3 × Fin r) _ => q.2) ?_ ?_ ?_
        · intro q hq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
          exact hq.2
        · intro q₁ h1 q₂ h2 heq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          exact Prod.ext (h1.1.trans h2.1.symm) heq
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          exact ⟨(1, k), by simp [hk], rfl⟩
    have hComp :
        (Finset.univ.filter (fun k : Fin r => (s k).1 = true)).card +
          rank3rNegBlockCount r s = r := by
      unfold rank3rNegBlockCount
      have hNot : ∀ k : Fin r, (s k).1 ≠ true ↔ (s k).1 = false := fun k => by
        cases (s k).1 <;> simp
      simp_rw [← hNot]
      rw [Finset.filter_not]
      have := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin r))
        (Finset.univ.filter (fun k : Fin r => (s k).1 = true))
      simp only [Finset.univ_inter, Finset.card_fin] at this
      rw [← Finset.filter_not]
      have hEq : Finset.univ \ Finset.univ.filter (fun k : Fin r => (s k).1 = true) =
          Finset.univ.filter (fun k : Fin r => ¬ (s k).1 = true) := by
        ext k; simp
      rw [← hEq]
      omega
    rw [hPart]
    unfold rank3rPosCount
    omega
  have hpq : rank3rPosCount r s + rank3rNegCount r s = r * 3 :=
    (rank3rSuperGram_signature_counts r s).1
  { K := rank3rSuperGram r s
    hK_symm := rank3rSuperGram_symm r s
    hK_det := by
      rcases (rank3rSuperGram_det_abs_one r s).1 with h | h <;> simp [h]
    p := rank3rPosCount r s
    q := rank3rNegCount r s
    hpq := hpq
    W := W0 * P
    hW_det := by
      rw [Matrix.det_mul]
      refine mul_ne_zero ?_ hP.1
      unfold W0
      rw [assembleBlockDiag_det]
      exact Finset.prod_ne_zero_iff.mpr fun k _ => rank3BlockW_det_ne_zero (s k)
    hW_cong := by
      have hW0 :
          W0ᵀ * (rank3rSuperGram r s).map (Int.cast : ℤ → ℝ) * W0 = Matrix.diagonal d := by
        unfold W0 rank3rSuperGram
        rw [assembleBlockDiag_map, assembleBlockDiag_transpose,
          assembleBlockDiag_mul, assembleBlockDiag_mul]
        have hBlocks :
            (fun k => (rank3BlockW (s k))ᵀ *
                (rank3BlockGram (s k)).map (Int.cast : ℤ → ℝ) * rank3BlockW (s k)) =
              fun k => if (s k).1 then !![(1 : ℝ), 0, 0; 0, 1, 0; 0, 0, -1]
                else !![(1 : ℝ), 0, 0; 0, -1, 0; 0, 0, -1] := by
          ext k i j
          exact congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M i j)
            (rank3BlockW_cong (s k))
        rw [hBlocks]
        ext i j
        unfold assembleBlockDiag
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.diagonal_apply]
        by_cases hij : i = j
        · subst hij
          rw [Matrix.blockDiagonal_apply_eq]
          dsimp [d]
          have hvals : ((blockFinEquiv r 3).symm i).1 = 0 ∨
              ((blockFinEquiv r 3).symm i).1 = 1 ∨
              ((blockFinEquiv r 3).symm i).1 = 2 := by
            have := ((blockFinEquiv r 3).symm i).1.isLt; omega
          rcases hvals with h0 | h0 | h0 <;>
            cases (s ((blockFinEquiv r 3).symm i).2).1 <;> simp [h0]
        · set pi := (blockFinEquiv r 3).symm i
          set pj := (blockFinEquiv r 3).symm j
          by_cases hk : pi.2 = pj.2
          · simp only [Matrix.blockDiagonal_apply, hk, ite_true]
            have h1 : pi.1 ≠ pj.1 := by
              intro heq
              apply hij
              apply (blockFinEquiv r 3).symm.injective
              exact Prod.ext heq hk
            have hvals : (pi.1 = 0 ∨ pi.1 = 1 ∨ pi.1 = 2) ∧ (pj.1 = 0 ∨ pj.1 = 1 ∨ pj.1 = 2) :=
              ⟨by have := pi.1.isLt; omega, by have := pj.1.isLt; omega⟩
            rcases hvals with ⟨hpi | hpi | hpi, hpj | hpj | hpj⟩ <;> cases (s pj.2).1 <;>
              first | exact False.elim (h1 (hpi.trans hpj.symm)) | simp [hij, hpi, hpj]
          · rw [Matrix.blockDiagonal_apply_ne _ _ _ hk]
            simp [hij]
      calc
        (W0 * P)ᵀ * (rank3rSuperGram r s).map (Int.cast : ℤ → ℝ) * (W0 * P)
            = Pᵀ * (W0ᵀ * (rank3rSuperGram r s).map (Int.cast : ℤ → ℝ) * W0) * P := by
              rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
        _ = Pᵀ * Matrix.diagonal d * P := by rw [hW0]
        _ = etaDiagonal (r * 3) (rank3rPosCount r s) := by
              convert hP.2 using 2
              exact hpCard.symm }

theorem rank3rAbelianNarainCS_isSpin_and_imbalance {r : ℕ} (hr : 1 ≤ r)
    (s : Fin r → Bool × Fin 3) :
    isSpinCS (rank3rAbelianNarainCS r s) ∧
    chiralCentralChargeImbalance (rank3rAbelianNarainCS r s) =
      (r : ℤ) - 2 * (rank3rNegBlockCount r s : ℤ) := by
  refine ⟨?_, ?_⟩
  · rw [isSpinCS_iff_odd_lattice]
    exact rank3rSuperGram_odd_witness hr s
  · exact (rank3rSuperGram_signature_counts r s).2.2.2

end SuperalgebraToNarainCS

section BulkBoundaryChernSimonsComplex

/-- Complementary chiral boundary projector `P⁻ = I_N - P⁺`. -/
def chiralPMinus {N : ℕ} (P_plus : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  1 - P_plus

/-- Boundary velocity matrix `Θ = v • P⁺ - v • P⁻` (Eqs. 166–167). -/
def chiralTheta {N : ℕ} (v : ℝ) (P_plus : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  v • P_plus - v • chiralPMinus P_plus

theorem chiralPMinus_idem {N : ℕ} (P_plus : Matrix (Fin N) (Fin N) ℝ)
    (hP : P_plus * P_plus = P_plus) :
    chiralPMinus P_plus * chiralPMinus P_plus = chiralPMinus P_plus := by
  unfold chiralPMinus
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hP]
  abel

theorem chiralPPlus_mul_PMinus {N : ℕ} (P_plus : Matrix (Fin N) (Fin N) ℝ)
    (hP : P_plus * P_plus = P_plus) :
    P_plus * chiralPMinus P_plus = 0 := by
  unfold chiralPMinus
  rw [Matrix.mul_sub, Matrix.mul_one, hP, sub_self]

theorem chiralPMinus_mul_PPlus {N : ℕ} (P_plus : Matrix (Fin N) (Fin N) ℝ)
    (hP : P_plus * P_plus = P_plus) :
    chiralPMinus P_plus * P_plus = 0 := by
  unfold chiralPMinus
  rw [Matrix.sub_mul, Matrix.one_mul, hP, sub_self]

theorem chiralPPlus_add_PMinus {N : ℕ} (P_plus : Matrix (Fin N) (Fin N) ℝ) :
    P_plus + chiralPMinus P_plus = 1 := by
  unfold chiralPMinus
  abel

theorem chiralTheta_mul_PPlus {N : ℕ} (v : ℝ) (P_plus : Matrix (Fin N) (Fin N) ℝ)
    (hP : P_plus * P_plus = P_plus) :
    chiralTheta v P_plus * P_plus = v • P_plus ∧
    P_plus * chiralTheta v P_plus = v • P_plus := by
  unfold chiralTheta
  constructor
  · rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, hP,
      chiralPMinus_mul_PPlus P_plus hP, smul_zero, sub_zero]
  · rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, hP,
      chiralPPlus_mul_PMinus P_plus hP, smul_zero, sub_zero]

theorem chiralTheta_mul_PMinus {N : ℕ} (v : ℝ) (P_plus : Matrix (Fin N) (Fin N) ℝ)
    (hP : P_plus * P_plus = P_plus) :
    chiralTheta v P_plus * chiralPMinus P_plus = -(v • chiralPMinus P_plus) ∧
    chiralPMinus P_plus * chiralTheta v P_plus = -(v • chiralPMinus P_plus) := by
  unfold chiralTheta
  constructor
  · rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul,
      chiralPPlus_mul_PMinus P_plus hP, chiralPMinus_idem P_plus hP,
      smul_zero, zero_sub]
  · rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul,
      chiralPMinus_mul_PPlus P_plus hP, chiralPMinus_idem P_plus hP,
      smul_zero, zero_sub]

/-- **Symmetric Boundary Variational Compatibility (`(K_ℝ * Θ)ᵀ = K_ℝ * Θ`):**
When `K_ℝᵀ = K_ℝ` and `(K_ℝ * P⁺)ᵀ = K_ℝ * P⁺`, the boundary variation operator `K_ℝ * Θ`
is symmetric (Eq. 167). -/
theorem boundary_variational_compat {N : ℕ} (KR P_plus : Matrix (Fin N) (Fin N) ℝ) (v : ℝ)
    (hKR : KRᵀ = KR) (hKP : (KR * P_plus)ᵀ = KR * P_plus) :
    (KR * chiralTheta v P_plus)ᵀ = KR * chiralTheta v P_plus := by
  have hTheta : chiralTheta v P_plus = (2 * v) • P_plus - v • (1 : Matrix (Fin N) (Fin N) ℝ) := by
    unfold chiralTheta chiralPMinus
    ext i j
    simp [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hTheta, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_smul, hKP, hKR]

/-- **Chiral Boundary PDE Split:**
Under an idempotent projector `P⁺` (`P⁺² = P⁺`) and `P⁻ = 1 - P⁺`, the boundary matrix PDE
`(I_N ∂_t - Θ ∂_x) Y = 0` splits iff `(∂_t - v ∂_x)(P⁺ Y) = 0` and `(∂_t + v ∂_x)(P⁻ Y) = 0`. -/
theorem chiralBoundaryEquation_split {N : ℕ} (v : ℝ) (P_plus : Matrix (Fin N) (Fin N) ℝ)
    (hP : P_plus * P_plus = P_plus) (Yt Yx : Fin N → ℝ) :
    Yt - chiralTheta v P_plus *ᵥ Yx = 0 ↔
      (P_plus *ᵥ Yt - v • (P_plus *ᵥ Yx) = 0) ∧
      (chiralPMinus P_plus *ᵥ Yt + v • (chiralPMinus P_plus *ᵥ Yx) = 0) := by
  constructor
  · intro hEq
    have hL : P_plus *ᵥ (Yt - chiralTheta v P_plus *ᵥ Yx) = 0 := by rw [hEq, Matrix.mulVec_zero]
    have hR : chiralPMinus P_plus *ᵥ (Yt - chiralTheta v P_plus *ᵥ Yx) = 0 := by
      rw [hEq, Matrix.mulVec_zero]
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, (chiralTheta_mul_PPlus v P_plus hP).2,
      Matrix.smul_mulVec] at hL
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, (chiralTheta_mul_PMinus v P_plus hP).2,
      Matrix.neg_mulVec, Matrix.smul_mulVec, sub_neg_eq_add] at hR
    exact ⟨hL, hR⟩
  · rintro ⟨hL, hR⟩
    have hSum :
        (P_plus *ᵥ Yt - v • (P_plus *ᵥ Yx)) +
          (chiralPMinus P_plus *ᵥ Yt + v • (chiralPMinus P_plus *ᵥ Yx)) = 0 := by
      rw [hL, hR, add_zero]
    have hAdd : (P_plus + chiralPMinus P_plus) *ᵥ Yt -
        (v • P_plus - v • chiralPMinus P_plus) *ᵥ Yx = 0 := by
      rw [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
        Matrix.smul_mulVec]
      calc (P_plus *ᵥ Yt + chiralPMinus P_plus *ᵥ Yt) -
            (v • (P_plus *ᵥ Yx) - v • (chiralPMinus P_plus *ᵥ Yx))
          = (P_plus *ᵥ Yt - v • (P_plus *ᵥ Yx)) +
              (chiralPMinus P_plus *ᵥ Yt + v • (chiralPMinus P_plus *ᵥ Yx)) := by abel
        _ = 0 := hSum
    rw [chiralPPlus_add_PMinus, Matrix.one_mulVec] at hAdd
    exact hAdd

/-- **Bulk Flatness from Non-Degenerate Chern-Simons Level:**
`K_{IJ} F^J = 0` forces `F^J = 0` whenever `K.det ≠ 0`. -/
theorem bulk_flatness_of_nondegenerate {N : ℕ} (K : Matrix (Fin N) (Fin N) ℤ)
    (hK : K.det ≠ 0) (F : Fin N → ℝ)
    (hFlat : (K.map (Int.cast : ℤ → ℝ)) *ᵥ F = 0) :
    F = 0 := by
  let KR : Matrix (Fin N) (Fin N) ℝ := K.map (Int.cast : ℤ → ℝ)
  have hDet : KR.det ≠ 0 := by
    have hEq : KR.det = (K.det : ℝ) := by
      simpa [KR] using (RingHom.map_det (Int.castRingHom ℝ) K).symm
    rw [hEq]
    exact Int.cast_ne_zero.mpr hK
  have hInv := congrArg (fun v => KR⁻¹ *ᵥ v) hFlat
  simpa [KR, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul KR (isUnit_iff_ne_zero.mpr hDet)] using hInv

/-- **GL(N, ℤ) Period-Lattice Invariance:**
An integral unimodular basis change `U ∈ GL(N, ℤ)` (`det U = ±1`) preserves symmetry,
even-unimodular Narain status, and induces a bijection on the integer holonomy period lattice
`Fin N → ℤ` (with exact integral inverse `± U.adjugate`). -/
theorem glNZ_holonomy_lattice_invariance {N : ℕ} (K U : Matrix (Fin N) (Fin N) ℤ)
    (hU : U.det = 1 ∨ U.det = -1) :
    (Uᵀ * K * U).det = K.det ∧
    (IsEvenUnimodularGram K → IsEvenUnimodularGram (Uᵀ * K * U)) ∧
    Function.Bijective (fun x : Fin N → ℤ => U *ᵥ x) := by
  refine ⟨cs_kmatrix_unimodular_det_invariant K U hU, ?_, ?_⟩
  · intro hK
    refine ⟨?_, ?_, ?_⟩
    · rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hK.1,
        Matrix.mul_assoc]
    · rw [cs_kmatrix_unimodular_det_invariant K U hU]
      exact hK.2.1
    · intro i
      have hQuad : (Uᵀ * K * U) i i = dotProduct (U.col i) (K *ᵥ U.col i) := by
        simp only [dotProduct, Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec,
          Matrix.col_apply, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        ring
      rw [hQuad]
      exact even_quadForm_of_evenDiag hK (U.col i)
  · have hUnit : IsUnit U.det := by
      rcases hU with h | h <;> rw [h] <;> simp
    haveI : Invertible U := Matrix.invertibleOfIsUnitDet U hUnit
    refine ⟨fun x y hxy => ?_, fun y => ⟨U⁻¹ *ᵥ y, ?_⟩⟩
    · have h1 := congrArg (fun z => U⁻¹ *ᵥ z) hxy
      simpa [Matrix.mulVec_mulVec] using h1
    · simp [Matrix.mulVec_mulVec]

/-- **Non-Unimodular `D ↦ D/2` Charge-Lattice Shift (Eqs. 255–265):**
Rescaling `diagTwoMinusTwo = !![2, 0; 0, -2]` via `W₁ = !![1, 1; 1, -1]` (`|det W₁| = 2`)
maps `ℤ²` onto the index-2 sublattice `{y ∈ ℤ² | (y 0 : ZMod 2) = (y 1 : ZMod 2)}`, shifting
compact `U(1)` periodicities and Wilson-line charges relative to `U = !![0, 1; 1, 0]`. -/
theorem diagTwoMinusTwo_index2_charge_shift (y : Fin 2 → ℤ) :
    (∃ x : Fin 2 → ℤ, !![1, 1; 1, -1] *ᵥ x = y) ↔
      (y 0 : ZMod 2) = (y 1 : ZMod 2) := by
  constructor
  · rintro ⟨x, rfl⟩
    simp only [Matrix.mulVec, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two,
      Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_one, Int.cast_neg]
    have h2 : ((2 : ℤ) : ZMod 2) = 0 := by decide
    have hEq : ((x 0 : ZMod 2) + 1 * (x 1 : ZMod 2)) -
        ((x 0 : ZMod 2) + (-1) * (x 1 : ZMod 2)) =
        (x 1 : ZMod 2) * ((2 : ℤ) : ZMod 2) := by ring
    rw [h2, mul_zero] at hEq
    exact sub_eq_zero.mp (by simpa using hEq)
  · intro hy
    have hdvd : (2 : ℤ) ∣ (y 0 - y 1) := by
      have h0 : ((y 0 - y 1 : ℤ) : ZMod 2) = 0 := by
        rw [Int.cast_sub, hy, sub_self]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd (y 0 - y 1) 2).mp h0
    rcases hdvd with ⟨k, hk⟩
    refine ⟨![y 1 + k, k], ?_⟩
    ext i
    fin_cases i
    · change (![![1, 1], ![1, -1]] *ᵥ ![y 1 + k, k]) (0 : Fin 2) = y 0
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      omega
    · change (![![1, 1], ![1, -1]] *ᵥ ![y 1 + k, k]) (1 : Fin 2) = y 1
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Bulk-boundary Abelian Narain-Chern-Simons complex extending `StokesBoundaryComplex`
(`PalatiniBoundaryStokesBridge`) with an `AbelianNarainCSData N` level matrix, chiral boundary
projector `P⁺`, boundary velocity `v`, and symmetric variational compatibility. -/
structure AbelianCSComplex (N : ℕ)
    (Ω2 Ω3 Ω4 Ω3_bd : Type*)
    [AddCommGroup Ω2] [Module ℝ Ω2]
    [AddCommGroup Ω3] [Module ℝ Ω3]
    [AddCommGroup Ω4] [Module ℝ Ω4]
    [AddCommGroup Ω3_bd] [Module ℝ Ω3_bd]
    extends StokesBoundaryComplex ℝ Ω2 Ω3 Ω4 Ω3_bd where
  csData : AbelianNarainCSData N
  P_plus : Matrix (Fin N) (Fin N) ℝ
  hP_idem : P_plus * P_plus = P_plus
  v : ℝ
  hK_P_symm : (csData.KR * P_plus)ᵀ = csData.KR * P_plus

/-- Closed constructive T17 inhabitant of `AbelianCSComplex N` over `ℝ`. -/
def canonicalAbelianCSComplex (N : ℕ) : AbelianCSComplex N ℝ ℝ ℝ ℝ where
  d2 := 0
  d3 := 0
  d_squared _ := rfl
  pullback := LinearMap.id
  integrateBulk := LinearMap.id
  integrateBoundary := 0
  boundary_pairing_eq _ := by simp
  csData := canonicalEuclideanCSData N
  P_plus := 1
  hP_idem := Matrix.one_mul 1
  v := 1
  hK_P_symm := by
    rw [Matrix.mul_one]
    have hmap : ((1 : Matrix (Fin N) (Fin N) ℤ).map (Int.cast : ℤ → ℝ)) = 1 := by
      ext i j; simp [Matrix.one_apply]
    simp [AbelianNarainCSData.KR, canonicalEuclideanCSData, hmap]

instance (N : ℕ) : Inhabited (AbelianCSComplex N ℝ ℝ ℝ ℝ) :=
  ⟨canonicalAbelianCSComplex N⟩

theorem AbelianCSComplex.bulk_flatness {N : ℕ}
    {Ω2 Ω3 Ω4 Ω3_bd : Type*}
    [AddCommGroup Ω2] [Module ℝ Ω2]
    [AddCommGroup Ω3] [Module ℝ Ω3]
    [AddCommGroup Ω4] [Module ℝ Ω4]
    [AddCommGroup Ω3_bd] [Module ℝ Ω3_bd]
    (C : AbelianCSComplex N Ω2 Ω3 Ω4 Ω3_bd) (F : Fin N → ℝ)
    (hFlat : C.csData.KR *ᵥ F = 0) :
    F = 0 :=
  bulk_flatness_of_nondegenerate C.csData.K C.csData.hK_det F hFlat

theorem AbelianCSComplex.boundary_variational_compat {N : ℕ}
    {Ω2 Ω3 Ω4 Ω3_bd : Type*}
    [AddCommGroup Ω2] [Module ℝ Ω2]
    [AddCommGroup Ω3] [Module ℝ Ω3]
    [AddCommGroup Ω4] [Module ℝ Ω4]
    [AddCommGroup Ω3_bd] [Module ℝ Ω3_bd]
    (C : AbelianCSComplex N Ω2 Ω3 Ω4 Ω3_bd) :
    (C.csData.KR * chiralTheta C.v C.P_plus)ᵀ = C.csData.KR * chiralTheta C.v C.P_plus := by
  have hKR : C.csData.KRᵀ = C.csData.KR := by
    ext i j
    simp only [AbelianNarainCSData.KR, Matrix.transpose_apply, Matrix.map_apply]
    exact congrArg (Int.cast : ℤ → ℝ)
      (congrArg (fun M : Matrix (Fin N) (Fin N) ℤ => M i j) C.csData.hK_symm)
  exact _root_.InfoGeometry.Canonical.GeneralizedNarainChernSimons.boundary_variational_compat
    C.csData.KR C.P_plus C.v hKR C.hK_P_symm

theorem AbelianCSComplex.chiralBoundaryEquation_split {N : ℕ}
    {Ω2 Ω3 Ω4 Ω3_bd : Type*}
    [AddCommGroup Ω2] [Module ℝ Ω2]
    [AddCommGroup Ω3] [Module ℝ Ω3]
    [AddCommGroup Ω4] [Module ℝ Ω4]
    [AddCommGroup Ω3_bd] [Module ℝ Ω3_bd]
    (C : AbelianCSComplex N Ω2 Ω3 Ω4 Ω3_bd) (Yt Yx : Fin N → ℝ) :
    Yt - chiralTheta C.v C.P_plus *ᵥ Yx = 0 ↔
      (C.P_plus *ᵥ Yt - C.v • (C.P_plus *ᵥ Yx) = 0) ∧
      (chiralPMinus C.P_plus *ᵥ Yt + C.v • (chiralPMinus C.P_plus *ᵥ Yx) = 0) :=
  _root_.InfoGeometry.Canonical.GeneralizedNarainChernSimons.chiralBoundaryEquation_split
    C.v C.P_plus C.hP_idem Yt Yx

end BulkBoundaryChernSimonsComplex

section T16MatrixWitnesses

/-- T16 non-commutativity witness for `Matrix (Fin N) (Fin N) ℝ` whenever `2 ≤ N`. -/
theorem matrixNR_mul_noncomm {N : ℕ} (hN : 2 ≤ N) :
    ∃ A B : Matrix (Fin N) (Fin N) ℝ, A * B ≠ B * A := by
  let u : Fin N := ⟨0, Nat.lt_of_lt_of_le (by decide) hN⟩
  let v : Fin N := ⟨1, Nat.lt_of_lt_of_le (by decide) hN⟩
  have huv : u ≠ v := by
    intro h
    have hv := congrArg Fin.val h
    simp [u, v] at hv
  let A : Matrix (Fin N) (Fin N) ℝ := Matrix.single u v 1
  let B : Matrix (Fin N) (Fin N) ℝ := Matrix.single v u 1
  refine ⟨A, B, ?_⟩
  intro hcomm
  have h00 := congrArg (fun M : Matrix (Fin N) (Fin N) ℝ => M u u) hcomm
  have hAB : (A * B) u u = 1 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single v]
    · simp [A, B]
    · intro w _ hw
      simp [A, hw.symm]
    · intro hvMem
      exact (hvMem (Finset.mem_univ v)).elim
  have hBA : (B * A) u u = 0 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun w _ => ?_
    simp only [B, mul_eq_zero]
    left
    rw [Matrix.single_apply]
    split_ifs with hsingle
    · exfalso; exact huv hsingle.1.symm
    · rfl
  rw [hAB, hBA] at h00
  exact one_ne_zero h00

/-- T16 non-commutativity witness for `Matrix (Fin N) (Fin N) ℤ` whenever `2 ≤ N`. -/
theorem matrixNZ_mul_noncomm {N : ℕ} (hN : 2 ≤ N) :
    ∃ A B : Matrix (Fin N) (Fin N) ℤ, A * B ≠ B * A := by
  let u : Fin N := ⟨0, Nat.lt_of_lt_of_le (by decide) hN⟩
  let v : Fin N := ⟨1, Nat.lt_of_lt_of_le (by decide) hN⟩
  have huv : u ≠ v := by
    intro h
    have hv := congrArg Fin.val h
    simp [u, v] at hv
  let A : Matrix (Fin N) (Fin N) ℤ := Matrix.single u v 1
  let B : Matrix (Fin N) (Fin N) ℤ := Matrix.single v u 1
  refine ⟨A, B, ?_⟩
  intro hcomm
  have h00 := congrArg (fun M : Matrix (Fin N) (Fin N) ℤ => M u u) hcomm
  have hAB : (A * B) u u = 1 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single v]
    · simp [A, B]
    · intro w _ hw
      simp [A, hw.symm]
    · intro hvMem
      exact (hvMem (Finset.mem_univ v)).elim
  have hBA : (B * A) u u = 0 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun w _ => ?_
    simp only [B, mul_eq_zero]
    left
    rw [Matrix.single_apply]
    split_ifs with hsingle
    · exfalso; exact huv hsingle.1.symm
    · rfl
  rw [hAB, hBA] at h00
  exact one_ne_zero h00

def mat2RA : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
def mat2RB : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 1, 0]

/-- T16 non-commutativity witness for `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem matrix2R_mul_noncomm : mat2RA * mat2RB ≠ mat2RB * mat2RA := by
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
  simp [mat2RA, mat2RB, Matrix.mul_apply, Fin.sum_univ_two] at h00

def mat3RA : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 0, 0, 0; 0, 0, 0]
def mat3RB : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 0; 1, 0, 0; 0, 0, 0]

/-- T16 non-commutativity witness for `Matrix (Fin 3) (Fin 3) ℝ`. -/
theorem matrix3R_mul_noncomm : mat3RA * mat3RB ≠ mat3RB * mat3RA := by
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 0) h
  simp [mat3RA, mat3RB, Matrix.mul_apply, Fin.sum_univ_three] at h00

end T16MatrixWitnesses

end InfoGeometry.Canonical.GeneralizedNarainChernSimons
