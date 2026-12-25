/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic

set_option autoImplicit false

/-!
# Langer (1965) Definitizable Krein Operators and Index-2 QRPA Splitting

This module formalizes Heinz Langer's (1965) definitizable operator theory in
finite-dimensional Krein spaces `(ℂⁿ, η)` and connects it directly to the
nuclear QRPA stability operator `M = η * S` (`S = Rᴴ * R ≥ 0`):

1. **Dirac–Krein Conjugation & Cayley Rotors**:
   `kreinAdjoint η A = η * Aᴴ * η` is involutive, anti-multiplicative, and
   makes `M = η * S` Krein-self-adjoint whenever `Sᴴ = S`. Any Cayley rotor
   `S = (1 - B) * (1 + B)⁻¹` with `B^[†] = -B` is strictly Krein-unitary.
2. **Langer Definitizability of QRPA (`p(λ) = λ`)**:
   `[M x, x]_η = ‖R x‖² ≥ 0` for all `x`.
3. **Langer–Nakada Index-2 Bound**:
   `M³ x = 0 → M² x = 0` for every `x`, proved constructively without external
   spectral axioms via the Hermitian sandwich `T = R * η * Rᴴ`.
4. **Non-Zero Real Semisimplicity & Krein-Null Goldstone Modes**:
   Every non-zero eigenvalue of `M` is real, has non-zero Krein norm, and
   admits no nontrivial Jordan chains; conversely, any nontrivial Jordan chain
   at `λ = 0` (`M q = 0`, `M u = q`) forces `[q, q]_η = 0`.
-/

namespace InfoGeometry.Algebraic.LangerDefinitizableKreinBridge

open Matrix

section KreinSpace

variable {n : ℕ}

/-- Indefinite Krein inner product `[x, y]_η = xᴴ η y` on `Fin n → ℂ`. -/
def kreinInner (η : Matrix (Fin n) (Fin n) ℂ) (x y : Fin n → ℂ) : ℂ :=
  star x ⬝ᵥ (η *ᵥ y)

/-- Dirac–Krein adjoint `A^[†] = η Aᴴ η` with respect to fundamental symmetry `η`. -/
def kreinAdjoint (η A : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  η * Aᴴ * η

@[simp]
lemma kreinInner_smul_right (η : Matrix (Fin n) (Fin n) ℂ) (c : ℂ) (x y : Fin n → ℂ) :
    kreinInner η x (c • y) = c * kreinInner η x y := by
  simp [kreinInner, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]

@[simp]
lemma kreinInner_smul_left (η : Matrix (Fin n) (Fin n) ℂ) (c : ℂ) (x y : Fin n → ℂ) :
    kreinInner η (c • x) y = star c * kreinInner η x y := by
  unfold kreinInner
  rw [star_smul, smul_dotProduct, smul_eq_mul]

@[simp]
lemma kreinInner_sub_left (η : Matrix (Fin n) (Fin n) ℂ) (x₁ x₂ y : Fin n → ℂ) :
    kreinInner η (x₁ - x₂) y = kreinInner η x₁ y - kreinInner η x₂ y := by
  unfold kreinInner
  rw [star_sub, sub_dotProduct]

@[simp]
lemma kreinInner_zero_right (η : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ) :
    kreinInner η x 0 = 0 := by
  simp [kreinInner]

/-- Dirac–Krein conjugation is involutive when `ηᴴ = η` and `η² = 1`. -/
theorem kreinAdjoint_involutive (η A : Matrix (Fin n) (Fin n) ℂ)
    (hη : ηᴴ = η) (hη_sq : η * η = 1) :
    kreinAdjoint η (kreinAdjoint η A) = A := by
  unfold kreinAdjoint
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hη]
  rw [← Matrix.mul_assoc η η (A * η), hη_sq, Matrix.one_mul, Matrix.mul_assoc, hη_sq, Matrix.mul_one]

/-- Dirac–Krein conjugation reverses multiplication when `η² = 1`. -/
theorem kreinAdjoint_mul (η A B : Matrix (Fin n) (Fin n) ℂ)
    (hη_sq : η * η = 1) :
    kreinAdjoint η (A * B) = kreinAdjoint η B * kreinAdjoint η A := by
  unfold kreinAdjoint
  rw [Matrix.conjTranspose_mul]
  calc
    η * (Bᴴ * Aᴴ) * η = η * Bᴴ * 1 * Aᴴ * η := by noncomm_ring
    _ = η * Bᴴ * (η * η) * Aᴴ * η := by rw [hη_sq]
    _ = (η * Bᴴ * η) * (η * Aᴴ * η) := by noncomm_ring

/-- Fundamental adjoint identity `[A x, y]_η = [x, A^[†] y]_η`. -/
theorem kreinInner_adjoint (η A : Matrix (Fin n) (Fin n) ℂ)
    (hη_sq : η * η = 1) (x y : Fin n → ℂ) :
    kreinInner η (A *ᵥ x) y = kreinInner η x (kreinAdjoint η A *ᵥ y) := by
  unfold kreinInner kreinAdjoint
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]
  simp only [Matrix.mulVec_mulVec]
  rw [← Matrix.mul_assoc η (η * Aᴴ) η, ← Matrix.mul_assoc η η Aᴴ, hη_sq, Matrix.one_mul]

/-- Any `M = η * S` with `S` Hermitian is Krein-self-adjoint (`M^[†] = M`). -/
theorem kreinSelfAdjoint_of_eta_mul_hermitian (η S : Matrix (Fin n) (Fin n) ℂ)
    (hη : ηᴴ = η) (hη_sq : η * η = 1) (hS : Sᴴ = S) :
    kreinAdjoint η (η * S) = η * S := by
  unfold kreinAdjoint
  rw [Matrix.conjTranspose_mul, hη, hS]
  calc
    η * (S * η) * η = η * S * (η * η) := by noncomm_ring
    _ = η * S * 1 := by rw [hη_sq]
    _ = η * S := by rw [mul_one]

/-- Rational Cayley–Hestenes rotor `S = (1 - B) * Q` with `B^[†] = -B` and
    `Q = (1 + B)⁻¹` is strictly Krein-unitary (`S^[†] * S = 1`). -/
theorem cayleyRotor_kreinUnitary (η B Q : Matrix (Fin n) (Fin n) ℂ)
    (hη_sq : η * η = 1) (hB : kreinAdjoint η B = -B)
    (hinv1 : (1 + B) * Q = 1) :
    kreinAdjoint η ((1 - B) * Q) * ((1 - B) * Q) = 1 := by
  have hQ_adj : kreinAdjoint η Q * (1 - B) = 1 := by
    have h1 : kreinAdjoint η ((1 + B) * Q) = kreinAdjoint η 1 := by rw [hinv1]
    rw [kreinAdjoint_mul η (1 + B) Q hη_sq] at h1
    have h_one : kreinAdjoint η (1 : Matrix (Fin n) (Fin n) ℂ) = 1 := by
      unfold kreinAdjoint
      rw [Matrix.conjTranspose_one, mul_one, hη_sq]
    have h_plus : kreinAdjoint η (1 + B) = 1 - B := by
      unfold kreinAdjoint at hB ⊢
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one]
      calc
        η * (1 + Bᴴ) * η = η * η + η * Bᴴ * η := by noncomm_ring
        _ = 1 + (-B) := by rw [hη_sq, hB]
        _ = 1 - B := (sub_eq_add_neg 1 B).symm
    rw [h_plus, h_one] at h1
    exact h1
  have h_minus : kreinAdjoint η (1 - B) = 1 + B := by
    unfold kreinAdjoint at hB ⊢
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one]
    calc
      η * (1 - Bᴴ) * η = η * η - η * Bᴴ * η := by noncomm_ring
      _ = 1 - (-B) := by rw [hη_sq, hB]
      _ = 1 + B := by noncomm_ring
  rw [kreinAdjoint_mul η (1 - B) Q hη_sq, h_minus]
  calc
    kreinAdjoint η Q * (1 + B) * ((1 - B) * Q)
        = kreinAdjoint η Q * ((1 + B) * (1 - B)) * Q := by noncomm_ring
    _ = kreinAdjoint η Q * ((1 - B) * (1 + B)) * Q := by
          have hcomm : (1 + B) * (1 - B) = (1 - B) * (1 + B) := by noncomm_ring
          rw [hcomm]
    _ = (kreinAdjoint η Q * (1 - B)) * ((1 + B) * Q) := by noncomm_ring
    _ = 1 * 1 := by rw [hQ_adj, hinv1]
    _ = 1 := one_mul 1

end KreinSpace

section LangerDefinitizable

variable {n : ℕ}

private lemma euclid_normSq_re (v : Fin n → ℂ) :
    (star v ⬝ᵥ v).re = ∑ i : Fin n, ((v i).re ^ 2 + (v i).im ^ 2) := by
  unfold dotProduct
  change (Complex.reAddGroupHom (∑ i : Fin n, star (v i) * v i)) =
    ∑ i : Fin n, ((v i).re ^ 2 + (v i).im ^ 2)
  rw [map_sum]
  refine Finset.sum_congr rfl ?_
  intro i _hi
  change (star (v i) * v i).re = (v i).re ^ 2 + (v i).im ^ 2
  rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private lemma euclid_normSq_im (v : Fin n → ℂ) :
    (star v ⬝ᵥ v).im = 0 := by
  unfold dotProduct
  change (Complex.imAddGroupHom (∑ i : Fin n, star (v i) * v i)) = 0
  rw [map_sum]
  refine Finset.sum_eq_zero ?_
  intro i _hi
  change (star (v i) * v i).im = 0
  rw [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

private lemma euclid_normSq_eq_zero_iff (v : Fin n → ℂ) :
    star v ⬝ᵥ v = 0 ↔ v = 0 := by
  constructor
  · intro h
    have hre : (star v ⬝ᵥ v).re = 0 := by rw [h]; simp
    rw [euclid_normSq_re, Finset.sum_eq_zero_iff_of_nonneg] at hre
    · ext i
      have hi := hre i (Finset.mem_univ i)
      have hre_i : (v i).re = 0 := by nlinarith [sq_nonneg (v i).re, sq_nonneg (v i).im]
      have him_i : (v i).im = 0 := by nlinarith [sq_nonneg (v i).re, sq_nonneg (v i).im]
      exact Complex.ext hre_i him_i
    · intro i _hi
      positivity
  · intro h
    subst h
    simp

private lemma kreinInner_self_im_eq_zero (η : Matrix (Fin n) (Fin n) ℂ)
    (hη : ηᴴ = η) (v : Fin n → ℂ) :
    (kreinInner η v v).im = 0 := by
  have hconj : star (kreinInner η v v) = kreinInner η v v := by
    unfold kreinInner
    calc
      star (star v ⬝ᵥ (η *ᵥ v)) = star (η *ᵥ v) ⬝ᵥ v := (star_dotProduct (η *ᵥ v) v).symm
      _ = (star v ᵥ* ηᴴ) ⬝ᵥ v := by rw [Matrix.star_mulVec]
      _ = (star v ᵥ* η) ⬝ᵥ v := by rw [hη]
      _ = star v ⬝ᵥ (η *ᵥ v) := (Matrix.dotProduct_mulVec _ _ _).symm
  have him : (kreinInner η v v).im = -(kreinInner η v v).im := by
    simpa [Complex.star_def] using (congrArg Complex.im hconj).symm
  exact self_eq_neg.mp him

/-- **Langer (1965) Definitizability of QRPA (`p(λ) = λ`)**:
    For `M = η * (Rᴴ * R)` with `η² = 1`, `[M x, x]_η = ‖R x‖²`, so
    `[M x, x]_η` is real and non-negative for every `x`. -/
theorem rpa_langer_definitizable_deg1 (η R : Matrix (Fin n) (Fin n) ℂ)
    (hη_sq : η * η = 1) (x : Fin n → ℂ) :
    kreinInner η x ((η * (Rᴴ * R)) *ᵥ x) = star (R *ᵥ x) ⬝ᵥ (R *ᵥ x) ∧
      0 ≤ (kreinInner η x ((η * (Rᴴ * R)) *ᵥ x)).re := by
  have heq : kreinInner η x ((η * (Rᴴ * R)) *ᵥ x) = star (R *ᵥ x) ⬝ᵥ (R *ᵥ x) := by
    unfold kreinInner
    simp only [Matrix.mulVec_mulVec]
    rw [← Matrix.mul_assoc η η (Rᴴ * R), hη_sq, Matrix.one_mul]
    rw [← Matrix.mulVec_mulVec, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]
  refine ⟨heq, ?_⟩
  rw [heq, euclid_normSq_re]
  exact Finset.sum_nonneg fun i _ => by positivity

/-- **Langer (1965) / Nakada (2016) Index-2 Jordan Bound**:
    If `M = η * (Rᴴ * R)` with `ηᴴ = η` and `η² = 1`, then `M³ x = 0` implies
    `M² x = 0`. Thus every zero-mode Jordan chain has length at most 2. -/
theorem langer_index_le_two_of_psd (η R : Matrix (Fin n) (Fin n) ℂ)
    (hη : ηᴴ = η) (hη_sq : η * η = 1) (x : Fin n → ℂ) :
    let M := η * (Rᴴ * R)
    M *ᵥ (M *ᵥ (M *ᵥ x)) = 0 → M *ᵥ (M *ᵥ x) = 0 := by
  intro M hM3
  let T : Matrix (Fin n) (Fin n) ℂ := R * η * Rᴴ
  have hT_herm : Tᴴ = T := by
    dsimp [T]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hη]
    noncomm_ring
  have hηM3 : η *ᵥ (M *ᵥ (M *ᵥ (M *ᵥ x))) = 0 := by
    rw [hM3, Matrix.mulVec_zero]
  have h_expand : η *ᵥ (M *ᵥ (M *ᵥ (M *ᵥ x))) = Rᴴ *ᵥ (T *ᵥ (T *ᵥ (R *ᵥ x))) := by
    dsimp [M, T]
    simp only [Matrix.mulVec_mulVec]
    have h_mat : η * (η * (Rᴴ * R) * (η * (Rᴴ * R) * (η * (Rᴴ * R)))) =
        Rᴴ * (R * η * Rᴴ * (R * η * Rᴴ * R)) := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc η η, hη_sq, Matrix.one_mul]
    rw [h_mat]
  rw [h_expand] at hηM3
  have hdot : star (T *ᵥ (R *ᵥ x)) ⬝ᵥ (T *ᵥ (R *ᵥ x)) = 0 := by
    calc
      star (T *ᵥ (R *ᵥ x)) ⬝ᵥ (T *ᵥ (R *ᵥ x))
          = (star (R *ᵥ x) ᵥ* Tᴴ) ⬝ᵥ (T *ᵥ (R *ᵥ x)) := by rw [Matrix.star_mulVec]
      _ = star (R *ᵥ x) ⬝ᵥ (T *ᵥ (T *ᵥ (R *ᵥ x))) := by rw [hT_herm, ← Matrix.dotProduct_mulVec]
      _ = (star x ᵥ* Rᴴ) ⬝ᵥ (T *ᵥ (T *ᵥ (R *ᵥ x))) := by rw [Matrix.star_mulVec]
      _ = star x ⬝ᵥ (Rᴴ *ᵥ (T *ᵥ (T *ᵥ (R *ᵥ x)))) := by rw [← Matrix.dotProduct_mulVec]
      _ = star x ⬝ᵥ 0 := by rw [hηM3]
      _ = 0 := dotProduct_zero _
  have hTRx : T *ᵥ (R *ᵥ x) = 0 := (euclid_normSq_eq_zero_iff _).mp hdot
  have hmat2 : M * M = η * (Rᴴ * (T * R)) := by
    dsimp [M, T]
    noncomm_ring
  have hM2_expand : M *ᵥ (M *ᵥ x) = η *ᵥ (Rᴴ *ᵥ (T *ᵥ (R *ᵥ x))) := by
    rw [Matrix.mulVec_mulVec, hmat2, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [hM2_expand, hTRx, Matrix.mulVec_zero, Matrix.mulVec_zero]

/-- **Langer Non-Zero Spectral Reality & Krein Definiteness**:
    If `M = η * (Rᴴ * R)` and `M v = μ • v` with `μ ≠ 0`, `v ≠ 0`, then
    `[v, v]_η ≠ 0` and `μ` is strictly real (`μ.im = 0`). -/
theorem langer_nonzero_eigenvalue_real_and_krein_definite
    (η R : Matrix (Fin n) (Fin n) ℂ) (hη : ηᴴ = η) (hη_sq : η * η = 1)
    (v : Fin n → ℂ) (μ : ℂ) (hv : v ≠ 0) (hμ : μ ≠ 0)
    (heig : (η * (Rᴴ * R)) *ᵥ v = μ • v) :
    kreinInner η v v ≠ 0 ∧ μ.im = 0 := by
  have hRv_ne : R *ᵥ v ≠ 0 := by
    intro hRv
    have hMv0 : (η * (Rᴴ * R)) *ᵥ v = 0 := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hRv, Matrix.mulVec_zero, Matrix.mulVec_zero]
    rw [hMv0] at heig
    exact smul_ne_zero hμ hv heig.symm
  have h_def := (rpa_langer_definitizable_deg1 η R hη_sq v).1
  rw [heig, kreinInner_smul_right] at h_def
  have hnorm_ne : star (R *ᵥ v) ⬝ᵥ (R *ᵥ v) ≠ 0 := by
    intro h0
    exact hRv_ne ((euclid_normSq_eq_zero_iff _).mp h0)
  have hvv_ne : kreinInner η v v ≠ 0 := by
    intro hvv
    rw [hvv, mul_zero] at h_def
    exact hnorm_ne h_def.symm
  have hvv_im : (kreinInner η v v).im = 0 := kreinInner_self_im_eq_zero η hη v
  have hvv_re_ne : (kreinInner η v v).re ≠ 0 := by
    intro hre
    apply hvv_ne
    exact Complex.ext hre hvv_im
  have him_prod : (μ * kreinInner η v v).im = 0 := by
    rw [h_def, euclid_normSq_im]
  rw [Complex.mul_im, hvv_im, mul_zero, zero_add] at him_prod
  have hμ_im : μ.im = 0 := (mul_eq_zero.mp him_prod).resolve_right hvv_re_ne
  exact ⟨hvv_ne, hμ_im⟩

/-- **Langer Non-Zero Semisimplicity (No Non-Zero Jordan Blocks)**:
    At any non-zero eigenvalue `μ ≠ 0` of `M = η * (Rᴴ * R)`, `(M - μ I)² v = 0`
    forces `(M - μ I) v = 0`. -/
theorem langer_nonzero_jordan_chain_trivial
    (η R : Matrix (Fin n) (Fin n) ℂ) (hη : ηᴴ = η) (hη_sq : η * η = 1)
    (v w : Fin n → ℂ) (μ : ℂ) (hμ : μ ≠ 0)
    (hw : (η * (Rᴴ * R)) *ᵥ w = μ • w)
    (hv : (η * (Rᴴ * R)) *ᵥ v = μ • v + w) :
    w = 0 := by
  by_contra hw_ne
  have ⟨hww_ne, hμ_im⟩ :=
    langer_nonzero_eigenvalue_real_and_krein_definite η R hη hη_sq w μ hw_ne hμ hw
  have hM_sa : kreinAdjoint η (η * (Rᴴ * R)) = η * (Rᴴ * R) :=
    kreinSelfAdjoint_of_eta_mul_hermitian η (Rᴴ * R) hη hη_sq (by simp)
  have hw_eq : w = (η * (Rᴴ * R)) *ᵥ v - μ • v := by
    rw [hv]; abel
  have hww_zero : kreinInner η w w = 0 := by
    calc
      kreinInner η w w
          = kreinInner η ((η * (Rᴴ * R)) *ᵥ v - μ • v) w := by rw [← hw_eq]
      _ = kreinInner η ((η * (Rᴴ * R)) *ᵥ v) w - kreinInner η (μ • v) w := by
            rw [kreinInner_sub_left]
      _ = kreinInner η v ((η * (Rᴴ * R)) *ᵥ w) - star μ * kreinInner η v w := by
            rw [kreinInner_adjoint η (η * (Rᴴ * R)) hη_sq v w, hM_sa, kreinInner_smul_left]
      _ = μ * kreinInner η v w - star μ * kreinInner η v w := by
            rw [hw, kreinInner_smul_right]
      _ = (μ - star μ) * kreinInner η v w := by ring
      _ = 0 := by
            have hreal : star μ = μ := Complex.ext (by simp) (by simp [hμ_im])
            rw [hreal, sub_self, zero_mul]
  exact hww_ne hww_zero

/-- **Krein-Null Goldstone Mode Theorem**:
    Any nontrivial Jordan chain at `λ = 0` (`M q = 0`, `M u = q`) for a
    Krein-self-adjoint operator forces the Goldstone eigenvector `q` to be
    strictly Krein-null (`[q, q]_η = 0`). -/
theorem langer_goldstone_jordan_is_krein_null
    (η M : Matrix (Fin n) (Fin n) ℂ) (hη_sq : η * η = 1)
    (hM : kreinAdjoint η M = M) (q u : Fin n → ℂ)
    (hq : M *ᵥ q = 0) (hu : M *ᵥ u = q) :
    kreinInner η q q = 0 := by
  calc
    kreinInner η q q = kreinInner η (M *ᵥ u) q := by rw [hu]
    _ = kreinInner η u (kreinAdjoint η M *ᵥ q) := kreinInner_adjoint η M hη_sq u q
    _ = kreinInner η u (M *ᵥ q) := by rw [hM]
    _ = 0 := by rw [hq, kreinInner_zero_right]

/-- **Krein Non-Real Eigenmode Nullity**:
    Any eigenmode `M v = μ • v` of a Krein-self-adjoint operator `M^[†] = M`
    with non-real eigenvalue (`μ.im ≠ 0`) is strictly Krein-null (`[v, v]_η = 0`). -/
theorem langer_nonreal_mode_is_krein_null
    (η M : Matrix (Fin n) (Fin n) ℂ) (hη_sq : η * η = 1)
    (hM : kreinAdjoint η M = M) (v : Fin n → ℂ) (μ : ℂ)
    (hμ_im : μ.im ≠ 0) (heig : M *ᵥ v = μ • v) :
    kreinInner η v v = 0 := by
  have h_adj : kreinInner η v (kreinAdjoint η M *ᵥ v) = kreinInner η (M *ᵥ v) v :=
    (kreinInner_adjoint η M hη_sq v v).symm
  rw [hM] at h_adj
  have h1 : μ * kreinInner η v v = star μ * kreinInner η v v := by
    calc
      μ * kreinInner η v v = kreinInner η v (μ • v) := (kreinInner_smul_right η μ v v).symm
      _ = kreinInner η v (M *ᵥ v) := by rw [heig]
      _ = kreinInner η (M *ᵥ v) v := h_adj
      _ = kreinInner η (μ • v) v := by rw [heig]
      _ = star μ * kreinInner η v v := kreinInner_smul_left η μ v v
  have hdiff : (μ - star μ) * kreinInner η v v = 0 := by
    rw [sub_mul, h1, sub_self]
  have hne : μ - star μ ≠ 0 := by
    intro h0
    have him : (μ - star μ).im = 0 := by rw [h0]; simp
    rw [Complex.sub_im, Complex.star_def, Complex.conj_im, sub_neg_eq_add] at him
    exact hμ_im (by linarith)
  exact (mul_eq_zero.mp hdiff).resolve_left hne

/-- **Langer Hyperbolic Pair Real Factorization (`Δdeg = 2`)**:
    A purely imaginary saddle pair `{± i γ}` factors into the real-coefficient
    quadratic `z² + γ²`. -/
theorem langer_hyperbolic_pair_factorization (z γ : ℂ) :
    (z - Complex.I * γ) * (z + Complex.I * γ) = z ^ 2 + γ ^ 2 := by
  ring_nf
  rw [Complex.I_sq]
  ring

/-- **Langer Loxodromic Quartet Real Factorization (`Δdeg = 4`)**:
    A loxodromic quartet `{±(ω + i γ), ±(ω - i γ)}` factors into the
    real-coefficient quartic `z⁴ - 2(ω² - γ²)z² + (ω² + γ²)²`. -/
theorem langer_loxodromic_quartet_factorization (z ω γ : ℂ) :
    (z ^ 2 - (ω + Complex.I * γ) ^ 2) * (z ^ 2 - (ω - Complex.I * γ) ^ 2) =
      z ^ 4 - 2 * (ω ^ 2 - γ ^ 2) * z ^ 2 + (ω ^ 2 + γ ^ 2) ^ 2 := by
  have hI4 : (Complex.I : ℂ) ^ 4 = 1 := by
    calc (Complex.I : ℂ) ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [Complex.I_sq]
      _ = 1 := by norm_num
  ring_nf
  rw [hI4, Complex.I_sq]
  ring

/-- **Squared Drazin–Schulz Krein Symmetry (`B = -A² = M²`)**:
    For `A = i • M` with `M^[†] = M`, `-(A * A) = M * M` and `(-(A * A))^[†] = -(A * A)`. -/
theorem squared_drazin_krein_selfAdjoint
    (η M : Matrix (Fin n) (Fin n) ℂ) (hη_sq : η * η = 1) (hM : kreinAdjoint η M = M) :
    let A := Complex.I • M;
    -(A * A) = M * M ∧ kreinAdjoint η (-(A * A)) = -(A * A) := by
  intro A
  have hsq : -(A * A) = M * M := by
    dsimp [A]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I]
    simp
  refine ⟨hsq, ?_⟩
  rw [hsq, kreinAdjoint_mul η M M hη_sq, hM]

/-- **Cubic Dirac-Sea Langer Definitizing Operator (`p(λ) = λ (Ω_gap² - λ²)`)**:
    Separates valence excitations (`0 ≤ λ ≤ Ω_gap`, `η = +1`) from the negative-metric
    Dirac sea (`λ ≥ Ω_gap`, `η = -1`) while keeping `λ = 0` a simple root (`Ω_gap² > 0`). -/
def langerCubicOp (Ω_gap : ℝ) (M : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  M * ((Ω_gap ^ 2 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - M * M)

theorem langerCubicOp_valence_nonneg (η M : Matrix (Fin n) (Fin n) ℂ)
    (Ω_gap lam : ℝ) (hΩ : 0 ≤ Ω_gap) (hlam0 : 0 ≤ lam) (hlam : lam ≤ Ω_gap)
    (x : Fin n → ℂ) (hηx : η *ᵥ x = x) (hMx : M *ᵥ x = (lam : ℂ) • x) :
    0 ≤ (kreinInner η x (langerCubicOp Ω_gap M *ᵥ x)).re := by
  have heig : langerCubicOp Ω_gap M *ᵥ x = ((lam * (Ω_gap ^ 2 - lam ^ 2) : ℝ) : ℂ) • x := by
    unfold langerCubicOp
    rw [← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      ← Matrix.mulVec_mulVec, hMx, Matrix.mulVec_smul, hMx, smul_smul,
      Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, hMx, smul_smul, smul_smul,
      ← sub_smul]
    congr 1
    push_cast
    ring
  have hinner : kreinInner η x (langerCubicOp Ω_gap M *ᵥ x) =
      ((lam * (Ω_gap ^ 2 - lam ^ 2) : ℝ) : ℂ) * (star x ⬝ᵥ x) := by
    rw [heig, kreinInner_smul_right]
    unfold kreinInner
    rw [hηx]
  rw [hinner, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hnorm : 0 ≤ (star x ⬝ᵥ x).re := by
    rw [euclid_normSq_re]
    exact Finset.sum_nonneg fun i _ => by positivity
  have hpoly : 0 ≤ lam * (Ω_gap ^ 2 - lam ^ 2) := by
    have hsq : lam ^ 2 ≤ Ω_gap ^ 2 := by nlinarith [hΩ, hlam, hlam0]
    exact mul_nonneg hlam0 (sub_nonneg.mpr hsq)
  exact mul_nonneg hpoly hnorm

private lemma scalar_cubic_neg_cast (lam Ω_gap : ℝ) :
    -((lam * (Ω_gap ^ 2 - lam ^ 2) : ℝ) : ℂ) = ((-lam * (Ω_gap ^ 2 - lam ^ 2) : ℝ) : ℂ) := by
  push_cast
  ring

theorem langerCubicOp_diracSea_nonneg (η M : Matrix (Fin n) (Fin n) ℂ)
    (Ω_gap lam : ℝ) (hΩ : 0 ≤ Ω_gap) (hlam : Ω_gap ≤ lam)
    (x : Fin n → ℂ) (hηx : η *ᵥ x = -x) (hMx : M *ᵥ x = (lam : ℂ) • x) :
    0 ≤ (kreinInner η x (langerCubicOp Ω_gap M *ᵥ x)).re := by
  have heig : langerCubicOp Ω_gap M *ᵥ x = ((lam * (Ω_gap ^ 2 - lam ^ 2) : ℝ) : ℂ) • x := by
    unfold langerCubicOp
    rw [← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      ← Matrix.mulVec_mulVec, hMx, Matrix.mulVec_smul, hMx, smul_smul,
      Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, hMx, smul_smul, smul_smul,
      ← sub_smul]
    congr 1
    push_cast
    ring
  have hinner : kreinInner η x (langerCubicOp Ω_gap M *ᵥ x) =
      ((-lam * (Ω_gap ^ 2 - lam ^ 2) : ℝ) : ℂ) * (star x ⬝ᵥ x) := by
    rw [heig, kreinInner_smul_right]
    unfold kreinInner
    rw [hηx, dotProduct_neg, mul_neg, ← neg_mul, scalar_cubic_neg_cast]
  rw [hinner, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hnorm : 0 ≤ (star x ⬝ᵥ x).re := by
    rw [euclid_normSq_re]
    exact Finset.sum_nonneg fun i _ => by positivity
  have hpoly : 0 ≤ -lam * (Ω_gap ^ 2 - lam ^ 2) := by
    have hlam0 : 0 ≤ lam := le_trans hΩ hlam
    have hsq : Ω_gap ^ 2 ≤ lam ^ 2 := by nlinarith
    have hsub : Ω_gap ^ 2 - lam ^ 2 ≤ 0 := sub_nonpos.mpr hsq
    nlinarith
  exact mul_nonneg hpoly hnorm

/-- **Mostafazadeh Core Involution (`C² = P_core`)**:
    On the active core projector `P_core`, if `M_core` commutes with `B_D_sqrt` and
    `M_core² * B_D_sqrt² = P_core`, then `C := M_core * B_D_sqrt` satisfies `C² = P_core`. -/
theorem mostafazadeh_C_involution
    (P_core M_core B_D_sqrt : Matrix (Fin n) (Fin n) ℂ)
    (hcomm : M_core * B_D_sqrt = B_D_sqrt * M_core)
    (hsq : M_core * M_core * (B_D_sqrt * B_D_sqrt) = P_core) :
    (M_core * B_D_sqrt) * (M_core * B_D_sqrt) = P_core := by
  calc
    (M_core * B_D_sqrt) * (M_core * B_D_sqrt)
        = M_core * (B_D_sqrt * M_core) * B_D_sqrt := by noncomm_ring
    _ = M_core * (M_core * B_D_sqrt) * B_D_sqrt := by rw [hcomm]
    _ = M_core * M_core * (B_D_sqrt * B_D_sqrt) := by noncomm_ring
    _ = P_core := hsq

/-- **Mostafazadeh Positive Core Metric (`η_+ M_core = M_coreᴴ η_+` & `η_+ Q_rad = 0`)**:
    With `M_core = η * H_core`, Hermitian `η` (`η² = 1`) and `H_core`, Krein-self-adjoint
    `B_D_sqrt := (B_core^D)^{1/2}` (`B_D_sqrtᴴ * η = η * B_D_sqrt`) commuting with
    `M_core` (without assuming `B_D_sqrtᴴ = B_D_sqrt` or `[H_core, B_D_sqrt] = 0`),
    the metric operator `η_+ := η * C` (`C := M_core * B_D_sqrt`) equals `H_core * B_D_sqrt`,
    is Hermitian, intertwines `M_core` with `M_coreᴴ`, and both `η_+` and `C` annihilate
    any radical operator `Q_rad` in `ker(B_D_sqrt) ∩ ker(H_core)`. -/
theorem mostafazadeh_etaPlus_intertwines_core
    (η H_core B_D_sqrt Q_rad : Matrix (Fin n) (Fin n) ℂ)
    (hη : ηᴴ = η) (hη_sq : η * η = 1)
    (hH : H_coreᴴ = H_core)
    (hB_krein : B_D_sqrtᴴ * η = η * B_D_sqrt)
    (hMB : (η * H_core) * B_D_sqrt = B_D_sqrt * (η * H_core))
    (hBQ : B_D_sqrt * Q_rad = 0) :
    let M_core := η * H_core
    let C := M_core * B_D_sqrt
    let η_plus := η * C
    η_plus = H_core * B_D_sqrt ∧
      η_plusᴴ = η_plus ∧
      η_plus * M_core = M_coreᴴ * η_plus ∧
      (η_plus * Q_rad = 0 ∧ Q_radᴴ * η_plus = 0) ∧
      (η * H_core * B_D_sqrt) * Q_rad = 0 := by
  intro M_core C η_plus
  have hη_plus_eq : η_plus = H_core * B_D_sqrt := by
    dsimp [η_plus, C, M_core]
    calc
      η * (η * H_core * B_D_sqrt) = (η * η) * (H_core * B_D_sqrt) := by noncomm_ring
      _ = 1 * (H_core * B_D_sqrt) := by rw [hη_sq]
      _ = H_core * B_D_sqrt := one_mul _
  have hη_plus_herm : η_plusᴴ = η_plus := by
    rw [hη_plus_eq, Matrix.conjTranspose_mul, hH]
    calc
      B_D_sqrtᴴ * H_core = B_D_sqrtᴴ * 1 * H_core := by noncomm_ring
      _ = B_D_sqrtᴴ * (η * η) * H_core := by rw [hη_sq]
      _ = (B_D_sqrtᴴ * η) * (η * H_core) := by noncomm_ring
      _ = (η * B_D_sqrt) * (η * H_core) := by rw [hB_krein]
      _ = η * (B_D_sqrt * (η * H_core)) := by noncomm_ring
      _ = η * ((η * H_core) * B_D_sqrt) := by rw [← hMB]
      _ = (η * η) * (H_core * B_D_sqrt) := by noncomm_ring
      _ = 1 * (H_core * B_D_sqrt) := by rw [hη_sq]
      _ = H_core * B_D_sqrt := one_mul _
  have hM_adj : M_coreᴴ = H_core * η := by
    dsimp [M_core]
    rw [Matrix.conjTranspose_mul, hH, hη]
  have h_inter : η_plus * M_core = M_coreᴴ * η_plus := by
    rw [hη_plus_eq]
    calc
      (H_core * B_D_sqrt) * (η * H_core)
          = H_core * (B_D_sqrt * (η * H_core)) := by noncomm_ring
      _ = H_core * ((η * H_core) * B_D_sqrt) := by rw [← hMB]
      _ = (H_core * η) * (H_core * B_D_sqrt) := by noncomm_ring
      _ = M_coreᴴ * (H_core * B_D_sqrt) := by rw [hM_adj]
  have h_ann_right : η_plus * Q_rad = 0 := by
    rw [hη_plus_eq]
    calc
      (H_core * B_D_sqrt) * Q_rad = H_core * (B_D_sqrt * Q_rad) := by noncomm_ring
      _ = H_core * 0 := by rw [hBQ]
      _ = 0 := Matrix.mul_zero _
  have h_ann_left : Q_radᴴ * η_plus = 0 := by
    have h0 : (η_plus * Q_rad)ᴴ = 0 := by rw [h_ann_right, Matrix.conjTranspose_zero]
    rwa [Matrix.conjTranspose_mul, hη_plus_herm] at h0
  have hC_ann : (η * H_core * B_D_sqrt) * Q_rad = 0 := by
    calc
      (η * H_core * B_D_sqrt) * Q_rad = (η * H_core) * (B_D_sqrt * Q_rad) := by noncomm_ring
      _ = (η * H_core) * 0 := by rw [hBQ]
      _ = 0 := Matrix.mul_zero _
  exact ⟨hη_plus_eq, hη_plus_herm, h_inter, ⟨h_ann_right, h_ann_left⟩, hC_ann⟩

/-- **Mostafazadeh Core Involution & Radical Annihilation (`C² = P_core`, `C Q_rad = 0`)**:
    With `B_D_sqrt := (B_core^D)^{1/2}` commuting with `M_core` and satisfying
    `B_D_sqrt² * M_core² = P_core` on the idempotent core projector `P_core`
    (`P_core² = P_core`), the sign operator `C := M_core * B_D_sqrt` is supported on
    `P_core` (`C * P_core = C`, `P_core * C = C`), squares to `P_core` (`C² = P_core`,
    hence is invertible on `im P_core`), and annihilates any radical `Q_rad` with
    `P_core * Q_rad = 0`. -/
theorem mostafazadeh_C_core_involution
    (P_core M_core B_D_sqrt Q_rad : Matrix (Fin n) (Fin n) ℂ)
    (hcomm : M_core * B_D_sqrt = B_D_sqrt * M_core)
    (hPM : P_core * M_core = M_core)
    (hBP : B_D_sqrt * P_core = B_D_sqrt)
    (hsq : B_D_sqrt * B_D_sqrt * (M_core * M_core) = P_core)
    (hPQ : P_core * Q_rad = 0) :
    let C := M_core * B_D_sqrt
    C * P_core = C ∧
      P_core * C = C ∧
      C * C = P_core ∧
      C * Q_rad = 0 ∧
      (∀ x : Fin n → ℂ, P_core *ᵥ x = x →
        P_core *ᵥ (C *ᵥ x) = C *ᵥ x ∧ C *ᵥ (C *ᵥ x) = x) := by
  intro C
  have hCP : C * P_core = C := by
    dsimp [C]
    calc
      (M_core * B_D_sqrt) * P_core = M_core * (B_D_sqrt * P_core) := by noncomm_ring
      _ = M_core * B_D_sqrt := by rw [hBP]
  have hPC : P_core * C = C := by
    dsimp [C]
    calc
      P_core * (M_core * B_D_sqrt) = (P_core * M_core) * B_D_sqrt := by noncomm_ring
      _ = M_core * B_D_sqrt := by rw [hPM]
  have hCC : C * C = P_core := by
    dsimp [C]
    calc
      (M_core * B_D_sqrt) * (M_core * B_D_sqrt)
          = (B_D_sqrt * M_core) * (B_D_sqrt * M_core) := by rw [hcomm]
      _ = B_D_sqrt * (M_core * B_D_sqrt) * M_core := by noncomm_ring
      _ = B_D_sqrt * (B_D_sqrt * M_core) * M_core := by rw [hcomm]
      _ = B_D_sqrt * B_D_sqrt * (M_core * M_core) := by noncomm_ring
      _ = P_core := hsq
  have hCQ : C * Q_rad = 0 := by
    calc
      C * Q_rad = (C * P_core) * Q_rad := by rw [hCP]
      _ = C * (P_core * Q_rad) := by noncomm_ring
      _ = C * 0 := by rw [hPQ]
      _ = 0 := Matrix.mul_zero _
  have hcore_inv : ∀ x : Fin n → ℂ, P_core *ᵥ x = x →
      P_core *ᵥ (C *ᵥ x) = C *ᵥ x ∧ C *ᵥ (C *ᵥ x) = x := by
    intro x hx
    refine ⟨?_, ?_⟩
    · rw [Matrix.mulVec_mulVec, hPC]
    · rw [Matrix.mulVec_mulVec, hCC, hx]
  exact ⟨hCP, hPC, hCC, hCQ, hcore_inv⟩

/-- **Mostafazadeh Core Metric Positivity (`η_+ = (K S)ᴴ (K S) ≥ 0`, strictly `> 0` on core)**:
    From the factorization `H_core = Sᴴ * S` and `S * B_D_sqrt = (Kᴴ * K) * S`,
    the Mostafazadeh metric `η_+ := H_core * B_D_sqrt` factors as `(K * S)ᴴ * (K * S)`,
    is real and positive semidefinite everywhere, and is strictly positive definite whenever
    `(K * S) *ᵥ x ≠ 0` (in particular on all nonzero vectors in `im P_core` when `L * (K * S) = P_core`). -/
theorem mostafazadeh_etaPlus_core_nonneg
    (H_core B_D_sqrt S K : Matrix (Fin n) (Fin n) ℂ)
    (hH : H_core = Sᴴ * S)
    (hSB : S * B_D_sqrt = (Kᴴ * K) * S) :
    let η_plus := H_core * B_D_sqrt
    η_plus = (K * S)ᴴ * (K * S) ∧
      (∀ x : Fin n → ℂ,
        0 ≤ (star x ⬝ᵥ (η_plus *ᵥ x)).re ∧ (star x ⬝ᵥ (η_plus *ᵥ x)).im = 0) ∧
      (∀ x : Fin n → ℂ, (K * S) *ᵥ x ≠ 0 →
        0 < (star x ⬝ᵥ (η_plus *ᵥ x)).re) ∧
      (∀ L P_core : Matrix (Fin n) (Fin n) ℂ, L * (K * S) = P_core →
        ∀ x : Fin n → ℂ, P_core *ᵥ x = x → x ≠ 0 →
          0 < (star x ⬝ᵥ (η_plus *ᵥ x)).re) := by
  intro η_plus
  have hfac : η_plus = (K * S)ᴴ * (K * S) := by
    dsimp [η_plus]
    calc
      H_core * B_D_sqrt = (Sᴴ * S) * B_D_sqrt := by rw [hH]
      _ = Sᴴ * (S * B_D_sqrt) := by noncomm_ring
      _ = Sᴴ * ((Kᴴ * K) * S) := by rw [hSB]
      _ = (Sᴴ * Kᴴ) * (K * S) := by noncomm_ring
      _ = (K * S)ᴴ * (K * S) := by rw [Matrix.conjTranspose_mul]
  have hquad : ∀ x : Fin n → ℂ,
      star x ⬝ᵥ (η_plus *ᵥ x) = star ((K * S) *ᵥ x) ⬝ᵥ ((K * S) *ᵥ x) := by
    intro x
    rw [hfac, ← Matrix.mulVec_mulVec, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]
  have hnonneg : ∀ x : Fin n → ℂ,
      0 ≤ (star x ⬝ᵥ (η_plus *ᵥ x)).re ∧ (star x ⬝ᵥ (η_plus *ᵥ x)).im = 0 := by
    intro x
    rw [hquad x, euclid_normSq_re, euclid_normSq_im]
    refine ⟨Finset.sum_nonneg fun i _ => by positivity, rfl⟩
  have hpos : ∀ x : Fin n → ℂ, (K * S) *ᵥ x ≠ 0 →
      0 < (star x ⬝ᵥ (η_plus *ᵥ x)).re := by
    intro x hKSx
    have hre_nonneg := (hnonneg x).1
    have him := (hnonneg x).2
    have hre_ne : (star x ⬝ᵥ (η_plus *ᵥ x)).re ≠ 0 := by
      intro hre0
      have hzero : star x ⬝ᵥ (η_plus *ᵥ x) = 0 := Complex.ext hre0 him
      rw [hquad x, euclid_normSq_eq_zero_iff] at hzero
      exact hKSx hzero
    exact lt_of_le_of_ne hre_nonneg hre_ne.symm
  have hcore_pos : ∀ L P_core : Matrix (Fin n) (Fin n) ℂ, L * (K * S) = P_core →
      ∀ x : Fin n → ℂ, P_core *ᵥ x = x → x ≠ 0 →
        0 < (star x ⬝ᵥ (η_plus *ᵥ x)).re := by
    intro L P_core hL x hxP hx0
    apply hpos x
    intro hKSx
    apply hx0
    calc
      x = P_core *ᵥ x := hxP.symm
      _ = (L * (K * S)) *ᵥ x := by rw [hL]
      _ = L *ᵥ ((K * S) *ᵥ x) := by rw [Matrix.mulVec_mulVec]
      _ = L *ᵥ 0 := by rw [hKSx]
      _ = 0 := Matrix.mulVec_zero _
  exact ⟨hfac, hnonneg, hpos, hcore_pos⟩

/-- **Bogoliubov Frame Congruence (`Uᴴ η U = η ⟹ U⁻¹ (η H) U = η (Uᴴ H U)`)**:
    A Krein-unitary Bogoliubov frame transport `U` has explicit inverse `U⁻¹ = η Uᴴ η`
    and transforms the dynamical generator `η H` by congruence of the Hessian `H`. -/
theorem mostafazadeh_bogoliubov_congruence
    (η U H : Matrix (Fin n) (Fin n) ℂ)
    (hη_sq : η * η = 1) (hU : Uᴴ * η * U = η) (hH : Hᴴ = H) :
    (η * Uᴴ * η) * U = 1 ∧
      (Uᴴ * H * U)ᴴ = Uᴴ * H * U ∧
      (η * Uᴴ * η) * (η * H) * U = η * (Uᴴ * H * U) := by
  have hU_inv : (η * Uᴴ * η) * U = 1 := by
    calc
      (η * Uᴴ * η) * U = η * (Uᴴ * η * U) := by noncomm_ring
      _ = η * η := by rw [hU]
      _ = 1 := hη_sq
  have hH_herm : (Uᴴ * H * U)ᴴ = Uᴴ * H * U := by
    simp [Matrix.conjTranspose_mul, hH, Matrix.mul_assoc]
  have h_conj : (η * Uᴴ * η) * (η * H) * U = η * (Uᴴ * H * U) := by
    calc
      (η * Uᴴ * η) * (η * H) * U
          = η * Uᴴ * (η * η) * H * U := by noncomm_ring
      _ = η * Uᴴ * 1 * H * U := by rw [hη_sq]
      _ = η * (Uᴴ * H * U) := by noncomm_ring
  exact ⟨hU_inv, hH_herm, h_conj⟩

end LangerDefinitizable

section AxiomChecks

#print axioms kreinInner
#print axioms kreinAdjoint
#print axioms kreinInner_smul_right
#print axioms kreinInner_smul_left
#print axioms kreinInner_sub_left
#print axioms kreinInner_zero_right
#print axioms kreinAdjoint_involutive
#print axioms kreinAdjoint_mul
#print axioms kreinInner_adjoint
#print axioms kreinSelfAdjoint_of_eta_mul_hermitian
#print axioms cayleyRotor_kreinUnitary
#print axioms euclid_normSq_re
#print axioms euclid_normSq_im
#print axioms euclid_normSq_eq_zero_iff
#print axioms kreinInner_self_im_eq_zero
#print axioms rpa_langer_definitizable_deg1
#print axioms langer_index_le_two_of_psd
#print axioms langer_nonzero_eigenvalue_real_and_krein_definite
#print axioms langer_nonzero_jordan_chain_trivial
#print axioms langer_goldstone_jordan_is_krein_null
#print axioms langer_nonreal_mode_is_krein_null
#print axioms langer_hyperbolic_pair_factorization
#print axioms langer_loxodromic_quartet_factorization
#print axioms squared_drazin_krein_selfAdjoint
#print axioms langerCubicOp
#print axioms langerCubicOp_valence_nonneg
#print axioms scalar_cubic_neg_cast
#print axioms langerCubicOp_diracSea_nonneg
#print axioms mostafazadeh_C_involution
#print axioms mostafazadeh_C_core_involution
#print axioms mostafazadeh_etaPlus_intertwines_core
#print axioms mostafazadeh_etaPlus_core_nonneg
#print axioms mostafazadeh_bogoliubov_congruence

end AxiomChecks

end InfoGeometry.Algebraic.LangerDefinitizableKreinBridge
