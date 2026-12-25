/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

/-
  InfoGeometry/PureMath/LangerDefinitizableIndexBound.lean

  Pure-mathematics formalization of the algebraic index bound for
  definitizable self-adjoint operators with respect to a symmetric
  non-degenerate bilinear form (indefinite inner product):

  1. For any symmetric non-degenerate bilinear form `B` on a real vector space `V`
     and any `B`-self-adjoint endomorphism `A : V →ₗ[ℝ] V` satisfying the
     monomial positivity condition `∀ x, 0 ≤ B ((A ^ m) x) x`, the kernel chain
     stabilizes at order `m + 1`:
       `∀ r ≥ m + 1, ∀ x, (A ^ r) x = 0 → (A ^ (m + 1)) x = 0`.
     In particular, for `m = 1` (`∀ x, 0 ≤ B (A x) x`), `ker(A³) = ker(A²)`,
     so the nilpotency / Drazin index at `0` is at most `2` (`m + 1`, not `m`).
  2. Every chain head `x = A y` with `A x = 0` is `B`-isotropic (`B x x = 0`).
  3. Involution–PSD factorization corollary: for `M = J ∘ₗ S` with `J` a
     `G`-symmetric involution and `S` a `G`-symmetric positive-semidefinite
     operator, `M` is self-adjoint and order-1 definitizable with respect to
     the indefinite form `kreinForm G J (x, y) = G (J x) y`, giving
     `ker(M³) = ker(M²)` and isotropic chain heads.
  4. Concrete `2×2` real sharpness witness (`J = diag(1, -1)`, `S = !![1,1;1,1]`,
     `M = J * S`) with `M² = 0`, `M ≠ 0`, `xᵀ J M x = (x₀ + x₁)² ≥ 0`,
     isotropic chain head `q = ![1, -1]`, and explicit non-commutativity witness.

  Zero sorry, zero custom axioms.
-/

import Mathlib.Data.Real.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace InfoGeometry.PureMath.LangerDefinitizableIndexBound

open scoped Matrix

-- ============================================================================
-- Section 1: Abstract Langer Definitizable Index Bound
-- ============================================================================

section AbstractLangerBound

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A symmetric bilinear form `Q` with `Q x x ≥ 0` everywhere satisfies
    `Q x x = 0 → ∀ y, Q x y = 0` (radical characterization via real quadratic). -/
theorem psd_bilinear_radical_of_zero
    (Q : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (h_sym : ∀ x y, Q x y = Q y x)
    (h_psd : ∀ x, 0 ≤ Q x x)
    {x : V} (hx : Q x x = 0) (y : V) : Q x y = 0 := by
  by_contra hne
  let t : ℝ := -(Q y y + 1) / (2 * Q x y)
  have h2 : (2 : ℝ) * Q x y ≠ 0 := mul_ne_zero (by norm_num) hne
  have h_eval : Q (y + t • x) (y + t • x) = -1 := by
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [h_sym y x, hx]
    have ht : 2 * t * Q x y = -(Q y y + 1) := by
      dsimp [t]
      field_simp [h2]
    linarith
  have h_nonneg : 0 ≤ Q (y + t • x) (y + t • x) := h_psd (y + t • x)
  linarith

/-- Powers of a `B`-self-adjoint endomorphism remain `B`-self-adjoint. -/
theorem self_adjoint_pow
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (A : V →ₗ[ℝ] V)
    (h_sa : ∀ x y, B (A x) y = B x (A y)) :
    ∀ (n : ℕ) (x y : V), B ((A ^ n) x) y = B x ((A ^ n) y)
  | 0, x, y => by simp
  | n + 1, x, y => by
      calc B ((A ^ (n + 1)) x) y
          = B ((A ^ n) (A x)) y := by rw [pow_succ]; rfl
        _ = B (A x) ((A ^ n) y) := self_adjoint_pow B A h_sa n (A x) y
        _ = B x (A ((A ^ n) y)) := h_sa x ((A ^ n) y)
        _ = B x ((A ^ (n + 1)) y) := by rw [pow_succ']; rfl

/-- Exact kernel stabilization step for a monomial-definitizable operator:
    if `B` is symmetric and non-degenerate, `A` is `B`-self-adjoint, and
    `∀ x, 0 ≤ B ((A ^ m) x) x`, then `ker(A^(m+2)) ⊆ ker(A^(m+1))`. -/
theorem langer_monomial_definitizable_ker_stabilizes
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (h_sym : ∀ x y, B x y = B y x)
    (h_nondeg : ∀ x, (∀ y, B x y = 0) → x = 0)
    (A : V →ₗ[ℝ] V)
    (h_sa : ∀ x y, B (A x) y = B x (A y))
    (m : ℕ)
    (h_pos : ∀ x, 0 ≤ B ((A ^ m) x) x)
    {x : V} (hx : (A ^ (m + 2)) x = 0) : (A ^ (m + 1)) x = 0 := by
  let Q : V →ₗ[ℝ] V →ₗ[ℝ] ℝ := B.comp (A ^ m)
  have hQ_sym : ∀ u v, Q u v = Q v u := by
    intro u v
    calc B ((A ^ m) u) v
        = B u ((A ^ m) v) := self_adjoint_pow B A h_sa m u v
      _ = B ((A ^ m) v) u := h_sym u ((A ^ m) v)
  have hQ_zero : Q (A x) (A x) = 0 := by
    calc B ((A ^ m) (A x)) (A x)
        = B (A ((A ^ m) (A x))) x := by rw [h_sym, h_sa, h_sym]
      _ = B ((A ^ (m + 2)) x) x := by
          have hpow : A * (A ^ m * A) = A ^ (m + 2) := by
            calc A * (A ^ m * A) = (A * A ^ m) * A := by rw [mul_assoc]
              _ = A ^ (m + 1) * A := by rw [← pow_succ']
              _ = A ^ (m + 2) := by rw [← pow_succ]
          have hx2 : A ((A ^ m) (A x)) = (A ^ (m + 2)) x :=
            congrArg (fun T : V →ₗ[ℝ] V => T x) hpow
          rw [hx2]
      _ = 0 := by rw [hx, map_zero, LinearMap.zero_apply]
  refine h_nondeg ((A ^ (m + 1)) x) ?_
  intro y
  have hrad := psd_bilinear_radical_of_zero Q hQ_sym h_pos hQ_zero y
  have hpow1 : (A ^ m) (A x) = (A ^ (m + 1)) x := by
    rw [pow_succ]; rfl
  simpa [Q, hpow1] using hrad

/-- Full Langer multiplicity bound for monomial-definitizable operators:
    for all `r ≥ m + 1`, `A^r x = 0 → A^(m+1) x = 0`, so the nilpotency index at `0`
    is bounded above by `m + 1`. -/
theorem langer_monomial_definitizable_index_bound
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (h_sym : ∀ x y, B x y = B y x)
    (h_nondeg : ∀ x, (∀ y, B x y = 0) → x = 0)
    (A : V →ₗ[ℝ] V)
    (h_sa : ∀ x y, B (A x) y = B x (A y))
    (m r : ℕ)
    (h_pos : ∀ x, 0 ≤ B ((A ^ m) x) x)
    (hr : m + 1 ≤ r)
    {x : V} (hx : (A ^ r) x = 0) : (A ^ (m + 1)) x = 0 := by
  have h_shift : ∀ d : ℕ, ∀ z : V, (A ^ (m + 1 + d)) z = 0 → (A ^ (m + 1)) z = 0 := by
    intro d
    induction d with
    | zero =>
        intro z hz
        simpa using hz
    | succ d ih =>
        intro z hz
        have hz' : (A ^ (m + 2)) ((A ^ d) z) = 0 := by
          have hpow : (A ^ (m + 2)) * (A ^ d) = A ^ (m + 1 + (d + 1)) := by
            rw [← pow_add]
            congr 1
            omega
          rw [← hpow] at hz
          exact hz
        have hstep : (A ^ (m + 1)) ((A ^ d) z) = 0 :=
          langer_monomial_definitizable_ker_stabilizes B h_sym h_nondeg A h_sa m h_pos hz'
        have hz_prev : (A ^ (m + 1 + d)) z = 0 := by
          rw [pow_add]
          exact hstep
        exact ih z hz_prev
  have heq : r = m + 1 + (r - (m + 1)) := (Nat.add_sub_of_le hr).symm
  rw [heq] at hx
  exact h_shift (r - (m + 1)) x hx

/-- Order-1 specialization (`m = 1`): `∀ x, 0 ≤ B (A x) x` implies `ker(A³) ⊆ ker(A²)`. -/
theorem langer_order_one_index_le_two
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (h_sym : ∀ x y, B x y = B y x)
    (h_nondeg : ∀ x, (∀ y, B x y = 0) → x = 0)
    (A : V →ₗ[ℝ] V)
    (h_sa : ∀ x y, B (A x) y = B x (A y))
    (h_pos : ∀ x, 0 ≤ B (A x) x)
    {x : V} (hx : (A ^ 3) x = 0) : (A ^ 2) x = 0 := by
  refine langer_monomial_definitizable_ker_stabilizes B h_sym h_nondeg A h_sa 1 ?_ ?_
  · intro z; simpa using h_pos z
  · simpa using hx

/-- Every length-2 Jordan chain head at `0` for a `B`-self-adjoint operator
    is `B`-isotropic (`B x x = 0`). -/
theorem langer_jordan_head_isotropic
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (A : V →ₗ[ℝ] V)
    (h_sa : ∀ x y, B (A x) y = B x (A y))
    {x y : V} (hy : A y = x) (hx : A x = 0) : B x x = 0 := by
  calc B x x = B (A y) x := by rw [hy]
    _ = B y (A x) := h_sa y x
    _ = B y 0 := by rw [hx]
    _ = 0 := map_zero (B y)

end AbstractLangerBound

-- ============================================================================
-- Section 2: Involution–PSD Factorization Corollary (`M = J ∘ₗ S`)
-- ============================================================================

section InvolutionPsdOperator

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Indefinite bilinear form induced by a `G`-symmetric involution `J`: `(x, y) ↦ G (J x) y`. -/
def kreinForm (G : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (J : V →ₗ[ℝ] V) : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  G.comp J

theorem krein_form_sym
    (G : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hG_sym : ∀ x y, G x y = G y x)
    (J : V →ₗ[ℝ] V) (hJ_sa : ∀ x y, G (J x) y = G x (J y)) :
    ∀ x y, kreinForm G J x y = kreinForm G J y x := by
  intro x y
  calc G (J x) y = G x (J y) := hJ_sa x y
    _ = G (J y) x := hG_sym x (J y)

theorem krein_form_nondeg
    (G : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hG_nondeg : ∀ x, (∀ y, G x y = 0) → x = 0)
    (J : V →ₗ[ℝ] V) (hJ_inv : J ∘ₗ J = LinearMap.id) :
    ∀ x, (∀ y, kreinForm G J x y = 0) → x = 0 := by
  intro x hx
  have hJx : J x = 0 := hG_nondeg (J x) hx
  have hJJx : J (J x) = x := by
    have := congrArg (fun T : V →ₗ[ℝ] V => T x) hJ_inv
    simpa using this
  rw [← hJJx, hJx, map_zero]

theorem involution_psd_self_adjoint
    (G : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (J S : V →ₗ[ℝ] V)
    (hJ_inv : J ∘ₗ J = LinearMap.id)
    (hJ_sa : ∀ x y, G (J x) y = G x (J y))
    (hS_sa : ∀ x y, G (S x) y = G x (S y)) :
    ∀ x y, kreinForm G J ((J ∘ₗ S) x) y = kreinForm G J x ((J ∘ₗ S) y) := by
  intro x y
  have hJJ : ∀ z, J (J z) = z := fun z => by
    have := congrArg (fun T : V →ₗ[ℝ] V => T z) hJ_inv
    simpa using this
  calc G (J (J (S x))) y = G (S x) y := by rw [hJJ]
    _ = G x (S y) := hS_sa x y
    _ = G (J (J x)) (S y) := by rw [hJJ]
    _ = G (J x) (J (S y)) := hJ_sa (J x) (S y)

theorem involution_psd_definitizable_order_one
    (G : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (J S : V →ₗ[ℝ] V)
    (hJ_inv : J ∘ₗ J = LinearMap.id)
    (hS_psd : ∀ x, 0 ≤ G (S x) x) :
    ∀ x, 0 ≤ kreinForm G J ((J ∘ₗ S) x) x := by
  intro x
  have hJJ : J (J (S x)) = S x := by
    have := congrArg (fun T : V →ₗ[ℝ] V => T (S x)) hJ_inv
    simpa using this
  show 0 ≤ G (J (J (S x))) x
  rw [hJJ]
  exact hS_psd x

/-- Every involution–PSD operator `M = J ∘ₗ S` has `ker(M³) ⊆ ker(M²)` (index `≤ 2`). -/
theorem involution_psd_index_le_two
    (G : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hG_sym : ∀ x y, G x y = G y x)
    (hG_nondeg : ∀ x, (∀ y, G x y = 0) → x = 0)
    (J S : V →ₗ[ℝ] V)
    (hJ_inv : J ∘ₗ J = LinearMap.id)
    (hJ_sa : ∀ x y, G (J x) y = G x (J y))
    (hS_sa : ∀ x y, G (S x) y = G x (S y))
    (hS_psd : ∀ x, 0 ≤ G (S x) x)
    {x : V} (hx : ((J ∘ₗ S) ^ 3) x = 0) : ((J ∘ₗ S) ^ 2) x = 0 :=
  langer_order_one_index_le_two
    (kreinForm G J)
    (krein_form_sym G hG_sym J hJ_sa)
    (krein_form_nondeg G hG_nondeg J hJ_inv)
    (J ∘ₗ S)
    (involution_psd_self_adjoint G J S hJ_inv hJ_sa hS_sa)
    (involution_psd_definitizable_order_one G J S hJ_inv hS_psd)
    hx

/-- Every Jordan chain head at `0` of `M = J ∘ₗ S` is isotropic under `kreinForm G J`. -/
theorem involution_psd_jordan_head_isotropic
    (G : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (J S : V →ₗ[ℝ] V)
    (hJ_inv : J ∘ₗ J = LinearMap.id)
    (hJ_sa : ∀ x y, G (J x) y = G x (J y))
    (hS_sa : ∀ x y, G (S x) y = G x (S y))
    {x y : V} (hy : (J ∘ₗ S) y = x) (hx : (J ∘ₗ S) x = 0) : kreinForm G J x x = 0 :=
  langer_jordan_head_isotropic
    (kreinForm G J)
    (J ∘ₗ S)
    (involution_psd_self_adjoint G J S hJ_inv hJ_sa hS_sa)
    hy hx

end InvolutionPsdOperator

-- ============================================================================
-- Section 3: Concrete 2x2 Sharpness Witness (Index = 2 = m + 1)
-- ============================================================================

section SharpnessWitness2x2

def jMat2 : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]
def sMat2 : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, 1]
def mMat2 : Matrix (Fin 2) (Fin 2) ℝ := jMat2 * sMat2

theorem j_mat2_involution : jMat2 * jMat2 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [jMat2, Matrix.mul_apply, Fin.sum_univ_two]

theorem m_mat2_self_adjoint : jMat2 * mMat2 = mMat2.transpose * jMat2 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [jMat2, sMat2, mMat2, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]

/-- `mMat2` is order-1 definitizable with respect to `jMat2`:
    `xᵀ (J M) x = (x₀ + x₁)² ≥ 0` for all `x ∈ ℝ²`. -/
theorem m_mat2_order_one_definitizable (x : Fin 2 → ℝ) :
    0 ≤ dotProduct x (jMat2 *ᵥ (mMat2 *ᵥ x)) := by
  have heq : dotProduct x (jMat2 *ᵥ (mMat2 *ᵥ x)) = (x 0 + x 1) ^ 2 := by
    simp [jMat2, sMat2, mMat2, dotProduct, Matrix.mulVec, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  rw [heq]
  exact sq_nonneg (x 0 + x 1)

/-- Sharpness: `mMat2` has nilpotency index strictly equal to `2 = m + 1`
    (`M² = 0` and `M ≠ 0`), refuting the weakened bound `k ≤ m = 1`. -/
theorem m_mat2_index_eq_two : mMat2 * mMat2 = 0 ∧ mMat2 ≠ 0 := by
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [jMat2, sMat2, mMat2, Matrix.mul_apply, Fin.sum_univ_two]
  · intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
    norm_num [jMat2, sMat2, mMat2, Matrix.mul_apply, Fin.sum_univ_two] at h00

/-- Concrete Jordan chain `M ![1, 0] = ![1, -1]`, `M ![1, -1] = 0`,
    with `jMat2`-isotropic head `qᵀ J q = 0`. -/
theorem m_mat2_isotropic_jordan_head :
    let q : Fin 2 → ℝ := ![1, -1]
    mMat2 *ᵥ ![1, 0] = q ∧
    mMat2 *ᵥ q = 0 ∧
    dotProduct q (jMat2 *ᵥ q) = 0 := by
  intro q
  refine ⟨?_, ?_, ?_⟩
  · ext i; fin_cases i <;>
      norm_num [q, jMat2, sMat2, mMat2, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i; fin_cases i <;>
      norm_num [q, jMat2, sMat2, mMat2, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two]
  · norm_num [q, jMat2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Closed T16 non-commutativity witness on `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem mat2_real_noncomm :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A := by
  refine ⟨jMat2, sMat2, ?_⟩
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) h
  norm_num [jMat2, sMat2, Matrix.mul_apply, Fin.sum_univ_two] at h01

end SharpnessWitness2x2

#print axioms psd_bilinear_radical_of_zero
#print axioms self_adjoint_pow
#print axioms langer_monomial_definitizable_ker_stabilizes
#print axioms langer_monomial_definitizable_index_bound
#print axioms langer_order_one_index_le_two
#print axioms langer_jordan_head_isotropic
#print axioms krein_form_sym
#print axioms krein_form_nondeg
#print axioms involution_psd_self_adjoint
#print axioms involution_psd_definitizable_order_one
#print axioms involution_psd_index_le_two
#print axioms involution_psd_jordan_head_isotropic
#print axioms j_mat2_involution
#print axioms m_mat2_self_adjoint
#print axioms m_mat2_order_one_definitizable
#print axioms m_mat2_index_eq_two
#print axioms m_mat2_isotropic_jordan_head
#print axioms mat2_real_noncomm

end InfoGeometry.PureMath.LangerDefinitizableIndexBound
