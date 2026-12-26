/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.CartanFrameCurvatureDeRhamBKMUnification
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Basic.Complex.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Para-Kähler QGT, Cartan Soldering Curvature, and Amari–Chentsov Curvature Bridge

This module bridges Hermitian Bogoliubov–Kubo–Mori (BKM) susceptibilities, the complex Quantum
Geometric Tensor (QGT), Grassmannian / Cartan soldering curvature, and the Amari–Chentsov
Levi-Civita Riemann curvature tensor:

1. **Hermitian BKM Susceptibility & Quantum Geometric Tensor (`QGT = g_Fisher + i · ω_Berry`):**
   - `HermitianBKMSusceptibility n`: `ℂ`-linear Hermitian self-adjoint strictly positive-definite
     operator `K : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ`.
   - Real/imaginary splitting into the symmetric, positive-definite Fisher–BKM metric
     `fisherMetric` and the skew-symmetric Berry symplectic form `berryForm`.
   - Polarization identity for `fisherMetric`, exact Cauchy–Schwarz bound
     `g(A, B)² + ω(A, B)² ≤ g(A, A) g(B, B)`, and Berry–Fisher metric dominance
     `ω(A, B)² ≤ g(A, A) g(B, B)`.
   - Canonical non-toy Hilbert–Schmidt witness `hilbertSchmidtSusceptibility n`.
2. **Exact Grassmannian / Cartan Soldering Curvature Bridge:**
   - For Hermitian idempotents `P` and `Q` and soldering forms `θ_X = Q A P`, `θ_Y = Q B P`,
     `θ_Xᴴ * θ_Y = P Aᴴ Q B P`, giving the exact sign relation
     `P Bᴴ Q A P - P Aᴴ Q B P = -(θ_Xᴴ θ_Y - θ_Yᴴ θ_X)` (equivalently
     `-(P Aᴴ Q B P - P Bᴴ Q A P) = -(θ_Xᴴ θ_Y - θ_Yᴴ θ_X)`).
   - Direct bridges to `CartanFrameCurvatureDeRhamBKMUnification.cartanProjectedCurvature` for
     both Hermitian (`Θᴴ = Θ`) and skew-Hermitian unitary (`Θᴴ = -Θ`) Maurer–Cartan forms.
3. **Amari–Chentsov Levi-Civita Curvature (`R^{(0)}`) & Unification:**
   - All four Riemann tensor symmetries (skew-symmetry in `(X, Y)` and `(Z, W)`, pair symmetry,
     and first Bianchi identity) plus the sectional curvature specialization.
   - Unified theorems instantiating `amariFisherRiemannCurvature` directly with
     `CartanFrameCurvatureDeRhamBKMUnification.solderingBKMMetric` and with
     `HermitianBKMSusceptibility.fisherMetric`.
-/

noncomputable section

namespace InfoGeometry.Canonical.ParaKahlerQGTAmariCurvatureBridge

open InfoGeometry.Canonical.CartanFrameCurvatureDeRhamBKMUnification
open KuboMoriBogoliubov
open scoped Matrix BigOperators

/-! ## 1. Hermitian BKM Susceptibility & Quantum Geometric Tensor -/

/-- `ℂ`-linear Hermitian self-adjoint strictly positive-definite susceptibility operator
    `𝒦_ρ` on `Matrix n n ℂ`. -/
structure HermitianBKMSusceptibility (n : Type*) [Fintype n] [DecidableEq n] where
  K : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ
  herm_symm : ∀ A B : Matrix n n ℂ,
    Matrix.trace (Aᴴ * K B) = star (Matrix.trace (Bᴴ * K A))
  pos_re : ∀ A : Matrix n n ℂ, 0 ≤ (Matrix.trace (Aᴴ * K A)).re
  faithful_re : ∀ A : Matrix n n ℂ, (Matrix.trace (Aᴴ * K A)).re = 0 → A = 0

namespace HermitianBKMSusceptibility

variable {n : Type*} [Fintype n] [DecidableEq n] (H : HermitianBKMSusceptibility n)

/-- Complex Quantum Geometric Tensor `QGT(A, B) = Tr(Aᴴ * K B)`. -/
def qgt (A B : Matrix n n ℂ) : ℂ :=
  Matrix.trace (Aᴴ * H.K B)

/-- Para-Kähler Fisher–BKM Riemannian metric `g_Fisher(A, B) = Re(QGT(A, B))`. -/
def fisherMetric (A B : Matrix n n ℂ) : ℝ :=
  (H.qgt A B).re

/-- Para-Kähler Berry symplectic form `ω_Berry(A, B) = Im(QGT(A, B))`. -/
def berryForm (A B : Matrix n n ℂ) : ℝ :=
  (H.qgt A B).im

theorem qgt_add_left (A₁ A₂ B : Matrix n n ℂ) :
    H.qgt (A₁ + A₂) B = H.qgt A₁ B + H.qgt A₂ B := by
  unfold qgt
  rw [Matrix.conjTranspose_add, add_mul, Matrix.trace_add]

theorem qgt_add_right (A B₁ B₂ : Matrix n n ℂ) :
    H.qgt A (B₁ + B₂) = H.qgt A B₁ + H.qgt A B₂ := by
  unfold qgt
  rw [map_add, mul_add, Matrix.trace_add]

theorem qgt_smul_left (c : ℂ) (A B : Matrix n n ℂ) :
    H.qgt (c • A) B = star c * H.qgt A B := by
  unfold qgt
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

theorem qgt_smul_right (c : ℂ) (A B : Matrix n n ℂ) :
    H.qgt A (c • B) = c * H.qgt A B := by
  unfold qgt
  rw [map_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

theorem qgt_sub_left (A₁ A₂ B : Matrix n n ℂ) :
    H.qgt (A₁ - A₂) B = H.qgt A₁ B - H.qgt A₂ B := by
  unfold qgt
  rw [Matrix.conjTranspose_sub, sub_mul, Matrix.trace_sub]

theorem qgt_sub_right (A B₁ B₂ : Matrix n n ℂ) :
    H.qgt A (B₁ - B₂) = H.qgt A B₁ - H.qgt A B₂ := by
  unfold qgt
  rw [map_sub, mul_sub, Matrix.trace_sub]

/-- Symmetry of the Fisher–BKM metric. -/
theorem fisherMetric_symm (A B : Matrix n n ℂ) :
    H.fisherMetric A B = H.fisherMetric B A := by
  unfold fisherMetric qgt
  rw [H.herm_symm A B, Complex.star_def, Complex.conj_re]

/-- Nonnegativity of the Fisher–BKM metric. -/
theorem fisherMetric_nonneg (A : Matrix n n ℂ) :
    0 ≤ H.fisherMetric A A :=
  H.pos_re A

/-- Strict positivity of the Fisher–BKM metric characterizes nonzero tangent matrices. -/
theorem fisherMetric_pos_iff (A : Matrix n n ℂ) :
    0 < H.fisherMetric A A ↔ A ≠ 0 := by
  constructor
  · intro hpos h0
    subst h0
    unfold fisherMetric qgt at hpos
    simp at hpos
  · intro hne
    exact lt_of_le_of_ne (H.fisherMetric_nonneg A) (Ne.symm fun h0 => hne (H.faithful_re A h0))

/-- Real polarization recovers the full symmetric Fisher–BKM metric from its quadratic energy. -/
theorem fisherMetric_polarization (A B : Matrix n n ℂ) :
    H.fisherMetric A B =
      (1 / 4 : ℝ) * (H.fisherMetric (A + B) (A + B) - H.fisherMetric (A - B) (A - B)) := by
  have hadd : H.fisherMetric (A + B) (A + B) =
      H.fisherMetric A A + 2 * H.fisherMetric A B + H.fisherMetric B B := by
    unfold fisherMetric
    rw [H.qgt_add_left, H.qgt_add_right, H.qgt_add_right]
    simp only [Complex.add_re]
    have hsym := H.fisherMetric_symm B A
    unfold fisherMetric at hsym
    rw [hsym]
    norm_num
    simp only [two_smul, two_mul]
    abel
  have hsub : H.fisherMetric (A - B) (A - B) =
      H.fisherMetric A A - 2 * H.fisherMetric A B + H.fisherMetric B B := by
    unfold fisherMetric
    rw [H.qgt_sub_left, H.qgt_sub_right, H.qgt_sub_right]
    simp only [Complex.sub_re]
    have hsym := H.fisherMetric_symm B A
    unfold fisherMetric at hsym
    rw [hsym]
    norm_num
    simp only [neg_smul, two_smul, two_mul]
    abel
  rw [hadd, hsub]
  ring_nf

/-- Skew-symmetry of the Berry symplectic form. -/
theorem berryForm_skew (A B : Matrix n n ℂ) :
    H.berryForm A B = -H.berryForm B A := by
  unfold berryForm qgt
  rw [H.herm_symm A B, Complex.star_def, Complex.conj_im]

/-- Diagonal vanishing of the Berry symplectic form. -/
theorem berryForm_self (A : Matrix n n ℂ) :
    H.berryForm A A = 0 := by
  have h := H.berryForm_skew A A
  have htwo : (2 : ℝ) * H.berryForm A A = 0 := by
    linear_combination h
  exact (mul_eq_zero.mp htwo).resolve_left (by norm_num)

/-- On the diagonal, the QGT is purely real and equals the Fisher–BKM metric. -/
theorem qgt_self_eq_fisher (A : Matrix n n ℂ) :
    H.qgt A A = (H.fisherMetric A A : ℂ) := by
  apply Complex.ext
  · rfl
  · exact H.berryForm_self A

/-- Para-Kähler decomposition `QGT(A, B) = g_Fisher(A, B) + i · ω_Berry(A, B)`. -/
theorem qgt_eq_fisher_add_I_mul_berry (A B : Matrix n n ℂ) :
    H.qgt A B = (H.fisherMetric A B : ℂ) + Complex.I * (H.berryForm A B : ℂ) := by
  unfold fisherMetric berryForm
  rw [mul_comm Complex.I]
  exact (Complex.re_add_im (H.qgt A B)).symm

/-- Exact Cauchy–Schwarz inequality for the complex Quantum Geometric Tensor:
    `g_Fisher(A, B)² + ω_Berry(A, B)² ≤ g_Fisher(A, A) * g_Fisher(B, B)`. -/
theorem qgt_cauchy_schwarz (A B : Matrix n n ℂ) :
    H.fisherMetric A B ^ 2 + H.berryForm A B ^ 2 ≤
      H.fisherMetric A A * H.fisherMetric B B := by
  let b : ℝ := H.fisherMetric B B
  have hb_nonneg : 0 ≤ b := H.fisherMetric_nonneg B
  rcases eq_or_lt_of_le hb_nonneg with hb0 | hb_pos
  · have hB0 : B = 0 := H.faithful_re B hb0.symm
    subst hB0
    have hq : H.qgt A 0 = 0 := by unfold qgt; simp
    have hf : H.fisherMetric A 0 = 0 := by unfold fisherMetric; rw [hq]; rfl
    have hw : H.berryForm A 0 = 0 := by unfold berryForm; rw [hq]; rfl
    have hbb : H.fisherMetric 0 0 = 0 := by unfold fisherMetric qgt; simp
    rw [hf, hw, hbb]
    norm_num
  · let z : ℂ := H.qgt B A
    let v : Matrix n n ℂ := (b : ℂ) • A - z • B
    have hz_star : star z = H.qgt A B := by
      dsimp only [z, qgt]
      exact (H.herm_symm A B).symm
    have hnormSq : z * H.qgt A B = (Complex.normSq (H.qgt A B) : ℂ) := by
      rw [← hz_star, Complex.star_def, Complex.mul_conj, Complex.normSq_conj]
    have hvv_eq :
        H.qgt v v =
          ((b * (H.fisherMetric A A * b - Complex.normSq (H.qgt A B)) : ℝ) : ℂ) := by
      dsimp only [v]
      have h1 : H.qgt ((b : ℂ) • A) ((b : ℂ) • A) = (b : ℂ) * ((b : ℂ) * (H.fisherMetric A A : ℂ)) := by
        rw [H.qgt_smul_left, H.qgt_smul_right, H.qgt_self_eq_fisher A, Complex.star_def, Complex.conj_ofReal]
      have h2 : H.qgt ((b : ℂ) • A) (z • B) = (b : ℂ) * (z * H.qgt A B) := by
        rw [H.qgt_smul_left, H.qgt_smul_right, Complex.star_def, Complex.conj_ofReal]
      have h3 : H.qgt (z • B) ((b : ℂ) • A) = star z * ((b : ℂ) * z) := by
        rw [H.qgt_smul_left, H.qgt_smul_right]
      have h4 : H.qgt (z • B) (z • B) = star z * (z * (b : ℂ)) := by
        rw [H.qgt_smul_left, H.qgt_smul_right, H.qgt_self_eq_fisher B]
      rw [H.qgt_sub_left, H.qgt_sub_right, H.qgt_sub_right, h1, h2, h3, h4, hz_star]
      have hmid : (b : ℂ) * (z * H.qgt A B) = (b : ℂ) * (Complex.normSq (H.qgt A B) : ℂ) := by
        rw [hnormSq]
      push_cast
      linear_combination -hmid
    have hvv_nonneg : 0 ≤ (H.qgt v v).re := H.fisherMetric_nonneg v
    rw [hvv_eq, Complex.ofReal_re] at hvv_nonneg
    have hsub_nonneg : 0 ≤ H.fisherMetric A A * b - Complex.normSq (H.qgt A B) := by
      exact nonneg_of_mul_nonneg_right hvv_nonneg hb_pos
    have hns_eq : Complex.normSq (H.qgt A B) = H.fisherMetric A B ^ 2 + H.berryForm A B ^ 2 := by
      rw [Complex.normSq_apply]
      unfold fisherMetric berryForm
      simp [pow_two, mul_comm, add_comm, add_left_comm]
    rw [hns_eq] at hsub_nonneg
    simpa [b] using hsub_nonneg

/-- Berry–Fisher metric dominance bound: `ω_Berry(A, B)² ≤ g_Fisher(A, A) * g_Fisher(B, B)`. -/
theorem berryForm_sq_le_fisherMetric_mul (A B : Matrix n n ℂ) :
    H.berryForm A B ^ 2 ≤ H.fisherMetric A A * H.fisherMetric B B := by
  have hcs := H.qgt_cauchy_schwarz A B
  have hsq : 0 ≤ H.fisherMetric A B ^ 2 := sq_nonneg _
  calc
    H.berryForm A B ^ 2 ≤ H.fisherMetric A B ^ 2 + H.berryForm A B ^ 2 :=
      le_add_of_nonneg_left hsq
    _ ≤ H.fisherMetric A A * H.fisherMetric B B := hcs

end HermitianBKMSusceptibility

/-- Canonical non-toy Hilbert–Schmidt susceptibility witness on `Matrix n n ℂ` (`K = id`). -/
def hilbertSchmidtSusceptibility (n : Type*) [Fintype n] [DecidableEq n] :
    HermitianBKMSusceptibility n where
  K := LinearMap.id
  herm_symm := by
    intro A B
    change Matrix.trace (Aᴴ * B) = star (Matrix.trace (Bᴴ * A))
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  pos_re := by
    intro A
    change 0 ≤ (Matrix.trace (Aᴴ * A)).re
    simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
    apply Finset.sum_nonneg
    intro i _
    rw [Matrix.mul_apply, Complex.re_sum]
    apply Finset.sum_nonneg
    intro j _
    rw [Matrix.conjTranspose_apply, Complex.star_def, mul_comm, Complex.mul_conj,
      Complex.ofReal_re]
    exact Complex.normSq_nonneg (A j i)
  faithful_re := by
    intro A h0
    change (Matrix.trace (Aᴴ * A)).re = 0 at h0
    simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum] at h0
    have hdiag : ∀ i : n, (∑ j : n, Complex.normSq (A j i)) = 0 := by
      have hnonneg : ∀ i ∈ Finset.univ, 0 ≤ ((Aᴴ * A) i i).re := by
        intro i _
        rw [Matrix.mul_apply, Complex.re_sum]
        apply Finset.sum_nonneg
        intro j _
        rw [Matrix.conjTranspose_apply, Complex.star_def, mul_comm, Complex.mul_conj,
          Complex.ofReal_re]
        exact Complex.normSq_nonneg (A j i)
      intro i
      have hi := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp h0 i (Finset.mem_univ i)
      rw [Matrix.mul_apply, Complex.re_sum] at hi
      have hterm : ∀ j : n, (Aᴴ i j * A j i).re = Complex.normSq (A j i) := by
        intro j
        rw [Matrix.conjTranspose_apply, Complex.star_def, mul_comm, Complex.mul_conj,
          Complex.ofReal_re]
      simpa only [hterm] using hi
    ext j i
    have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => Complex.normSq_nonneg (A k i))).mp
      (hdiag i) j (Finset.mem_univ j)
    exact Complex.normSq_eq_zero.mp hj

instance (n : Type*) [Fintype n] [DecidableEq n] :
    Inhabited (HermitianBKMSusceptibility n) :=
  ⟨hilbertSchmidtSusceptibility n⟩

def unitHermitianBKMSusceptibility :
    HermitianBKMSusceptibility (Fin 1) :=
  hilbertSchmidtSusceptibility (Fin 1)

/-! ## 2. Exact Grassmannian / Cartan Soldering Curvature Bridge -/

section GrassmannianSolderingBridge

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- Product identity for Hermitian-idempotent soldering forms `θ_X = Q A P` and `θ_Y = Q B P`. -/
theorem soldering_adj_mul_eq (P Q A B : Matrix n n ℂ)
    (hQ_idem : Q * Q = Q) (hP_herm : Pᴴ = P) (hQ_herm : Qᴴ = Q) :
    (Q * A * P)ᴴ * (Q * B * P) = P * Aᴴ * Q * B * P := by
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hP_herm, hQ_herm]
  calc
    (P * (Aᴴ * Q)) * (Q * B * P)
        = P * Aᴴ * (Q * Q) * B * P := by simp only [mul_assoc]
    _ = P * Aᴴ * Q * B * P := by rw [hQ_idem]

omit [DecidableEq n] in
/-- Exact sign law for Grassmannian soldering curvature (correcting the sign mismatch in naive
    draft statements):
    `-(P Aᴴ Q B P - P Bᴴ Q A P) = -(θ_Xᴴ θ_Y - θ_Yᴴ θ_X)` and
    `P Bᴴ Q A P - P Aᴴ Q B P = -(θ_Xᴴ θ_Y - θ_Yᴴ θ_X)`. -/
theorem grassmann_curvature_eq_neg_soldering_comm (P Q A B : Matrix n n ℂ)
    (hQ_idem : Q * Q = Q) (hP_herm : Pᴴ = P) (hQ_herm : Qᴴ = Q) :
    let θ_X := Q * A * P
    let θ_Y := Q * B * P
    (-(P * Aᴴ * Q * B * P - P * Bᴴ * Q * A * P) = -(θ_Xᴴ * θ_Y - θ_Yᴴ * θ_X)) ∧
      (P * Bᴴ * Q * A * P - P * Aᴴ * Q * B * P = -(θ_Xᴴ * θ_Y - θ_Yᴴ * θ_X)) := by
  intro θ_X θ_Y
  have h1 : θ_Xᴴ * θ_Y = P * Aᴴ * Q * B * P :=
    soldering_adj_mul_eq P Q A B hQ_idem hP_herm hQ_herm
  have h2 : θ_Yᴴ * θ_X = P * Bᴴ * Q * A * P :=
    soldering_adj_mul_eq P Q B A hQ_idem hP_herm hQ_herm
  constructor
  · rw [h1, h2]
  · rw [h1, h2]
    abel

/-- Bridge to `CartanFrameCurvatureDeRhamBKMUnification.cartanProjectedCurvature` for a
    Hermitian idempotent `P` and Hermitian Maurer–Cartan components `ΘXᴴ = ΘX`, `ΘYᴴ = ΘY`:
    `F_P(X, Y) = -(e_Xᴴ e_Y - e_Yᴴ e_X)`. -/
theorem cartan_projected_curvature_hermitian_eq_neg_soldering_comm
    (P dΘ ΘX ΘY : Matrix n n ℂ)
    (hP_idem : P * P = P) (hP_herm : Pᴴ = P)
    (hΘX_herm : ΘXᴴ = ΘX) (hΘY_herm : ΘYᴴ = ΘY)
    (hflat : dΘ + bracket ΘX ΘY = 0) :
    cartanProjectedCurvature P dΘ ΘX ΘY =
      -((solderingForm P ΘX)ᴴ * solderingForm P ΘY -
        (solderingForm P ΘY)ᴴ * solderingForm P ΘX) := by
  have hadj : ∀ Θ : Matrix n n ℂ, Θᴴ = Θ → (solderingForm P Θ)ᴴ = adjSolderingForm P Θ := by
    intro Θ hΘ
    unfold solderingForm adjSolderingForm
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hP_herm, hΘ,
      Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP_herm, mul_assoc]
  rw [cartan_projected_curvature_eq_neg_soldering P dΘ ΘX ΘY hP_idem hflat,
    hadj ΘX hΘX_herm, hadj ΘY hΘY_herm]

/-- Bridge to `CartanFrameCurvatureDeRhamBKMUnification.cartanProjectedCurvature` for a
    Hermitian idempotent `P` and skew-Hermitian (unitary) Maurer–Cartan components
    `ΘXᴴ = -ΘX`, `ΘYᴴ = -ΘY`: `F_P(X, Y) = e_Xᴴ e_Y - e_Yᴴ e_X`. -/
theorem cartan_projected_curvature_skewHermitian_eq_soldering_comm
    (P dΘ ΘX ΘY : Matrix n n ℂ)
    (hP_idem : P * P = P) (hP_herm : Pᴴ = P)
    (hΘX_skew : ΘXᴴ = -ΘX) (hΘY_skew : ΘYᴴ = -ΘY)
    (hflat : dΘ + bracket ΘX ΘY = 0) :
    cartanProjectedCurvature P dΘ ΘX ΘY =
      (solderingForm P ΘX)ᴴ * solderingForm P ΘY -
        (solderingForm P ΘY)ᴴ * solderingForm P ΘX := by
  have hadj : ∀ Θ : Matrix n n ℂ, Θᴴ = -Θ → adjSolderingForm P Θ = -(solderingForm P Θ)ᴴ := by
    intro Θ hΘ
    unfold solderingForm adjSolderingForm
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hP_herm, hΘ,
      Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP_herm]
    noncomm_ring
  rw [cartan_projected_curvature_eq_neg_soldering P dΘ ΘX ΘY hP_idem hflat,
    hadj ΘX hΘX_skew, hadj ΘY hΘY_skew]
  noncomm_ring

end GrassmannianSolderingBridge

/-! ## 3. Amari–Chentsov Levi-Civita Curvature (`R^{(0)}`) & Unification -/

section AmariChentsovCurvature

/-- Amari–Chentsov para-Kähler Levi-Civita curvature tensor (`α = 0`) on a dually flat manifold:
    `R^{(0)}(X, Y, Z, W) = (1/4) (g(T X W, T Y Z) - g(T X Z, T Y W))`. -/
def amariFisherRiemannCurvature {V : Type*}
    (g : V → V → ℝ) (T : V → V → V) (X Y Z W : V) : ℝ :=
  (1 / 4 : ℝ) * (g (T X W) (T Y Z) - g (T X Z) (T Y W))

/-- All four algebraic Riemann tensor symmetries (skew in `(X, Y)`, skew in `(Z, W)`,
    pair symmetry, and first Bianchi identity) for `amariFisherRiemannCurvature`. -/
theorem amariFisherRiemannCurvature_symmetries {V : Type*}
    (g : V → V → ℝ) (hg_symm : ∀ u v : V, g u v = g v u)
    (T : V → V → V) (hT_symm : ∀ u v : V, T u v = T v u)
    (X Y Z W : V) :
    amariFisherRiemannCurvature g T X Y Z W = -amariFisherRiemannCurvature g T Y X Z W ∧
      amariFisherRiemannCurvature g T X Y Z W = -amariFisherRiemannCurvature g T X Y W Z ∧
      amariFisherRiemannCurvature g T X Y Z W = amariFisherRiemannCurvature g T Z W X Y ∧
      amariFisherRiemannCurvature g T X Y Z W +
        amariFisherRiemannCurvature g T Y Z X W +
        amariFisherRiemannCurvature g T Z X Y W = 0 := by
  unfold amariFisherRiemannCurvature
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hg_symm (T Y W) (T X Z), hg_symm (T Y Z) (T X W)]
    ring
  · ring
  · rw [hg_symm (T X W) (T Y Z), hg_symm (T X Z) (T Y W),
      hT_symm Y Z, hT_symm X W, hT_symm Y W, hT_symm X Z, hg_symm (T W Y) (T Z X)]
  · rw [hT_symm Y W, hT_symm Z W, hT_symm X W, hT_symm Y X, hT_symm Z Y, hT_symm Z X,
      hg_symm (T W Y) (T X Z), hg_symm (T W X) (T Y Z), hg_symm (T W Z) (T X Y)]
    ring

/-- Sectional curvature numerator formula `R^{(0)}(X, Y, Y, X) = (1/4) (g(T X X, T Y Y) - g(T X Y, T X Y))`. -/
theorem amariFisherSectionalCurvature_formula {V : Type*}
    (g : V → V → ℝ) (T : V → V → V) (hT_symm : ∀ u v : V, T u v = T v u)
    (X Y : V) :
    amariFisherRiemannCurvature g T X Y Y X =
      (1 / 4 : ℝ) * (g (T X X) (T Y Y) - g (T X Y) (T X Y)) := by
  unfold amariFisherRiemannCurvature
  rw [hT_symm Y X]

/-- Direct unification instantiating `amariFisherRiemannCurvature` with
    `CartanFrameCurvatureDeRhamBKMUnification.solderingBKMMetric`. -/
theorem solderingBKMMetric_amari_unification
    {n : Type*} [Fintype n] [DecidableEq n]
    (rho : FaithfulDensityState n) (P : Matrix n n ℝ)
    (T : Matrix n n ℝ → Matrix n n ℝ → Matrix n n ℝ)
    (hT_symm : ∀ u v : Matrix n n ℝ, T u v = T v u)
    (ΘX ΘY ΘZ ΘW : Matrix n n ℝ) :
    let g := solderingBKMMetric rho P
    g ΘX ΘY = g ΘY ΘX ∧
      0 ≤ g ΘX ΘX ∧
      (0 < g ΘX ΘX ↔ solderingForm P ΘX ≠ 0) ∧
      g ΘX ΘY = (1 / 4 : ℝ) * (g (ΘX + ΘY) (ΘX + ΘY) - g (ΘX - ΘY) (ΘX - ΘY)) ∧
      amariFisherRiemannCurvature g T ΘX ΘY ΘZ ΘW =
        -amariFisherRiemannCurvature g T ΘY ΘX ΘZ ΘW ∧
      amariFisherRiemannCurvature g T ΘX ΘY ΘZ ΘW =
        -amariFisherRiemannCurvature g T ΘX ΘY ΘW ΘZ ∧
      amariFisherRiemannCurvature g T ΘX ΘY ΘZ ΘW =
        amariFisherRiemannCurvature g T ΘZ ΘW ΘX ΘY ∧
      amariFisherRiemannCurvature g T ΘX ΘY ΘZ ΘW +
        amariFisherRiemannCurvature g T ΘY ΘZ ΘX ΘW +
        amariFisherRiemannCurvature g T ΘZ ΘX ΘY ΘW = 0 := by
  intro g
  have hcurv := amariFisherRiemannCurvature_symmetries g (solderingBKMMetric_symm rho P)
    T hT_symm ΘX ΘY ΘZ ΘW
  exact ⟨solderingBKMMetric_symm rho P ΘX ΘY,
    solderingBKMMetric_nonneg rho P ΘX,
    solderingBKMMetric_pos_iff rho P ΘX,
    solderingBKMMetric_polarization rho P ΘX ΘY,
    hcurv.1, hcurv.2.1, hcurv.2.2.1, hcurv.2.2.2⟩

/-- Direct unification instantiating `amariFisherRiemannCurvature` with
    `HermitianBKMSusceptibility.fisherMetric`, combining QGT decomposition, Berry–Fisher metric
    dominance, strict positivity, and all four Riemann/Bianchi symmetries. -/
theorem paraKahler_fisher_amari_unification
    {n : Type*} [Fintype n] [DecidableEq n]
    (H : HermitianBKMSusceptibility n)
    (T : Matrix n n ℂ → Matrix n n ℂ → Matrix n n ℂ)
    (hT_symm : ∀ u v : Matrix n n ℂ, T u v = T v u)
    (θX θY θZ θW : Matrix n n ℂ) :
    H.qgt θX θY = (H.fisherMetric θX θY : ℂ) + Complex.I * (H.berryForm θX θY : ℂ) ∧
      H.berryForm θX θY ^ 2 ≤ H.fisherMetric θX θX * H.fisherMetric θY θY ∧
      (0 < H.fisherMetric θX θX ↔ θX ≠ 0) ∧
      amariFisherRiemannCurvature H.fisherMetric T θX θY θZ θW =
        -amariFisherRiemannCurvature H.fisherMetric T θY θX θZ θW ∧
      amariFisherRiemannCurvature H.fisherMetric T θX θY θZ θW =
        -amariFisherRiemannCurvature H.fisherMetric T θX θY θW θZ ∧
      amariFisherRiemannCurvature H.fisherMetric T θX θY θZ θW =
        amariFisherRiemannCurvature H.fisherMetric T θZ θW θX θY ∧
      amariFisherRiemannCurvature H.fisherMetric T θX θY θZ θW +
        amariFisherRiemannCurvature H.fisherMetric T θY θZ θX θW +
        amariFisherRiemannCurvature H.fisherMetric T θZ θX θY θW = 0 := by
  have hcurv := amariFisherRiemannCurvature_symmetries H.fisherMetric H.fisherMetric_symm
    T hT_symm θX θY θZ θW
  exact ⟨H.qgt_eq_fisher_add_I_mul_berry θX θY,
    H.berryForm_sq_le_fisherMetric_mul θX θY,
    H.fisherMetric_pos_iff θX,
    hcurv.1, hcurv.2.1, hcurv.2.2.1, hcurv.2.2.2⟩

end AmariChentsovCurvature

end InfoGeometry.Canonical.ParaKahlerQGTAmariCurvatureBridge
