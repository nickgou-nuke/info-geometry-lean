/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import InfoGeometry.Algebra.ZornVectorMatrix
import InfoGeometry.Clifford.DaviauRealDirac8x8

/-!
# Full 16-Rank `Cl(3,1)` Chiral Zorn Doublet & Triaxial Dikin-Ellipsoid Kronecker Bridge

1. Exact equivalence `Clifford16Bilinears R ≃ ZornVectorMatrix R × ZornVectorMatrix R`
   partitioning the 16 Clifford ranks by chiral parity (`16 = 8_even ⊕ 8_odd`):
   - `Z_even` (grades `0, 2, 4`): `(σ, 𝐄, 𝐁, ω)`, norm `σ ω - 𝐄 · 𝐁`.
   - `Z_odd` (grades `1, 3`): `(J⁰, 𝐉, 𝐀, A⁰)`, norm `J⁰ A⁰ - 𝐉 · 𝐀 = J_μ A^μ`.
2. Exact FPK nullity: `Z_odd` lies on the split-octonion null cone whenever `J_μ A^μ = 0`,
   and `Z_even` lies on the null cone whenever `σ ω = 𝐄 · 𝐁`.
3. Purely algebraic proof that the Daviau real Dirac momentum kernel `Γ⁰ Γ^k P₃` is
   skew-symmetric (`(Γ⁰ Γ^k P₃)ᵀ = -(Γ⁰ Γ^k P₃)`) and that its Kronecker lift with any
   real skew-symmetric triaxial HO momentum matrix `Aᵀ = -A` is strictly real symmetric
   (`(A ⊗ₖ (Γ⁰ Γ^k P₃))ᵀ = A ⊗ₖ (Γ⁰ Γ^k P₃)`).
-/

noncomputable section

namespace InfoGeometry.Canonical.Clifford16ChiralZornDoubletBridge

open Matrix
open scoped Kronecker
open InfoGeometry.Algebra
open InfoGeometry.Algebra.FiniteSpin
open InfoGeometry.Clifford.DaviauRealDirac8x8

/-- Explicit Trap T16 non-commutativity witness on `M₈(ℝ)`. -/
theorem mat8R_noncomm_witness : ∃ A B : Mat8R, A * B ≠ B * A :=
  ⟨gammaR 0, gammaR 1, daviau_mat8_noncomm.1⟩

/-- Flat 16-rank `Cl(3,1)` bilinear multiplet `(σ, J⁰, 𝐉, 𝐄, 𝐁, A⁰, 𝐀, ω)`. -/
@[ext]
structure Clifford16Bilinears (R : Type*) where
  sigma : R
  J0 : R
  Jvec : ZornVec3 R
  Evec : ZornVec3 R
  Bvec : ZornVec3 R
  A0 : R
  Avec : ZornVec3 R
  omega : R

/-- Exact chiral-grade decomposition `16 = 8_even ⊕ 8_odd` into two Zorn vector-matrices. -/
def chiralZornDoubletEquiv (R : Type*) :
    Clifford16Bilinears R ≃ ZornVectorMatrix R × ZornVectorMatrix R where
  toFun b :=
    (⟨b.sigma, b.Evec, b.Bvec, b.omega⟩,
     ⟨b.J0, b.Jvec, b.Avec, b.A0⟩)
  invFun p :=
    ⟨p.1.a, p.2.a, p.2.v, p.1.v, p.1.w, p.2.b, p.2.w, p.1.b⟩
  left_inv b := by cases b; rfl
  right_inv p := by rcases p with ⟨⟨ea, ev, ew, eb⟩, ⟨oa, ov, ow, ob⟩⟩; rfl

/-- Minkowski pairing `J_μ A^μ = J⁰ A⁰ - 𝐉 · 𝐀` in signature `(+,-,-,-)`. -/
def minkowskiJA {R : Type*} [Ring R] (b : Clifford16Bilinears R) : R :=
  b.J0 * b.A0 - ZornVec3.dot b.Jvec b.Avec

/-- Split-octonion norm of the odd chiral Zorn sector equals the Minkowski scalar `J_μ A^μ`. -/
theorem zorn_odd_norm_eq_minkowski_JA {R : Type*} [Ring R] (b : Clifford16Bilinears R) :
    (chiralZornDoubletEquiv R b).2.norm = minkowskiJA b :=
  rfl

/-- Exact FPK nullity: `Z_odd` lies on the split-octonion null cone whenever `J_μ A^μ = 0`. -/
theorem zorn_odd_null_of_fpk {R : Type*} [Ring R] (b : Clifford16Bilinears R)
    (hfpk : minkowskiJA b = 0) :
    (chiralZornDoubletEquiv R b).2.norm = 0 := by
  rw [zorn_odd_norm_eq_minkowski_JA, hfpk]

/-- Split-octonion norm of the even chiral Zorn sector equals `σ ω - 𝐄 · 𝐁`. -/
theorem zorn_even_norm_eq_pseudoscalar_minus_EB {R : Type*} [Ring R]
    (b : Clifford16Bilinears R) :
    (chiralZornDoubletEquiv R b).1.norm = b.sigma * b.omega - ZornVec3.dot b.Evec b.Bvec :=
  rfl

/-- `Z_even` lies on the split-octonion null cone whenever `σ ω = 𝐄 · 𝐁`. -/
theorem zorn_even_null_of_self_dual_EB {R : Type*} [Ring R] (b : Clifford16Bilinears R)
    (h : b.sigma * b.omega = ZornVec3.dot b.Evec b.Bvec) :
    (chiralZornDoubletEquiv R b).1.norm = 0 := by
  rw [zorn_even_norm_eq_pseudoscalar_minus_EB, h, sub_self]

/-- Kronecker symmetry of kinetic coupling `A ⊗ₖ (G * P)` for skew `A, P`, symmetric `G`, `[G, P] = 0`. -/
theorem dikin_triaxial_kronecker_symm {n m : Type*} [Fintype m]
    (A : Matrix n n ℝ) (G P : Matrix m m ℝ)
    (hA : Aᵀ = -A) (hG : Gᵀ = G) (hP : Pᵀ = -P) (hGP : G * P = P * G) :
    (A ⊗ₖ (G * P))ᵀ = A ⊗ₖ (G * P) := by
  have hk_tr : (A ⊗ₖ (G * P))ᵀ = Aᵀ ⊗ₖ (G * P)ᵀ := by
    ext ⟨i, a⟩ ⟨j, b⟩; rfl
  have hGP_skew : (G * P)ᵀ = -(G * P) := by
    rw [Matrix.transpose_mul, hP, hG, neg_mul, hGP]
  rw [hk_tr, hA, hGP_skew]
  ext ⟨i, a⟩ ⟨j, b⟩
  simp [Matrix.kroneckerMap_apply]

private lemma daviau_gamma0_sq : gammaR 0 * gammaR 0 = (1 : Mat8R) := by
  have h := gammaR_anticomm 0 0
  simp [minkowskiMetricR, minkowskiMetricZ] at h
  ext i j
  have hij := congr_fun (congr_fun h i) j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hij
  linarith

private lemma daviau_gamma0_transpose : (gammaR 0)ᵀ = gammaR 0 :=
  calc
    (gammaR 0)ᵀ = (gammaR 0)ᵀ * (gammaR 0 * gammaR 0) := by rw [daviau_gamma0_sq, Matrix.mul_one]
    _ = ((gammaR 0)ᵀ * gammaR 0) * gammaR 0 := by rw [Matrix.mul_assoc]
    _ = (gammaR 0 * gammaR 0) * gammaR 0 := by rw [gammaR_krein_adjoint 0]
    _ = gammaR 0 := by rw [daviau_gamma0_sq, Matrix.one_mul]

/-- The Daviau real Dirac momentum kernel `Γ⁰ Γ^k P₃` is strictly skew-symmetric. -/
theorem daviau_spatial_dirac_quat_skew (k : Fin 4) :
    (gammaR 0 * gammaR k * quatPR 2)ᵀ = -(gammaR 0 * gammaR k * quatPR 2) := by
  have hG_symm : (gammaR 0 * gammaR k)ᵀ = gammaR 0 * gammaR k := by
    rw [Matrix.transpose_mul, daviau_gamma0_transpose, gammaR_krein_adjoint k]
  have hG_comm : (gammaR 0 * gammaR k) * quatPR 2 = quatPR 2 * (gammaR 0 * gammaR k) := by
    calc
      (gammaR 0 * gammaR k) * quatPR 2
          = gammaR 0 * (gammaR k * quatPR 2) := by rw [Matrix.mul_assoc]
      _ = gammaR 0 * (quatPR 2 * gammaR k) := by rw [gammaR_comm_quatPR k 2]
      _ = (gammaR 0 * quatPR 2) * gammaR k := by rw [← Matrix.mul_assoc]
      _ = (quatPR 2 * gammaR 0) * gammaR k := by rw [gammaR_comm_quatPR 0 2]
      _ = quatPR 2 * (gammaR 0 * gammaR k) := by rw [Matrix.mul_assoc]
  rw [Matrix.transpose_mul, quatPR_transpose 2, hG_symm, neg_mul, hG_comm]

/-- Triaxial Dikin-ellipsoid kinetic term `A ⊗ₖ (Γ⁰ Γ^k P₃)` is strictly real symmetric. -/
theorem dikin_triaxial_daviau_kinetic_symm {n : Type*}
    (A : Matrix n n ℝ) (hA : Aᵀ = -A) (k : Fin 4) :
    (A ⊗ₖ (gammaR 0 * gammaR k * quatPR 2))ᵀ = A ⊗ₖ (gammaR 0 * gammaR k * quatPR 2) := by
  have hk_tr : (A ⊗ₖ (gammaR 0 * gammaR k * quatPR 2))ᵀ =
      Aᵀ ⊗ₖ (gammaR 0 * gammaR k * quatPR 2)ᵀ := by
    ext ⟨i, a⟩ ⟨j, b⟩; rfl
  rw [hk_tr, hA, daviau_spatial_dirac_quat_skew k]
  ext ⟨i, a⟩ ⟨j, b⟩
  simp [Matrix.kroneckerMap_apply]

/-- Combined triaxial Dikin-Dirac operator
`c_kin (A_x ⊗ Γ⁰Γ¹P₃ + A_y ⊗ Γ⁰Γ²P₃ + A_z ⊗ Γ⁰Γ³P₃) + c_pot (V_d ⊗ Γ⁰)`
is strictly real symmetric for skew `A_k` and symmetric `V_d`. -/
theorem dikin_triaxial_full_hamiltonian_symm {n : Type*}
    (Ax Ay Az Vd : Matrix n n ℝ)
    (hAx : Axᵀ = -Ax) (hAy : Ayᵀ = -Ay) (hAz : Azᵀ = -Az) (hVd : Vdᵀ = Vd)
    (c_kin c_pot : ℝ) :
    let H := c_kin • (Ax ⊗ₖ (gammaR 0 * gammaR 1 * quatPR 2) +
                      Ay ⊗ₖ (gammaR 0 * gammaR 2 * quatPR 2) +
                      Az ⊗ₖ (gammaR 0 * gammaR 3 * quatPR 2)) +
             c_pot • (Vd ⊗ₖ gammaR 0)
    Hᵀ = H := by
  intro H
  have hV_tr : (Vd ⊗ₖ gammaR 0)ᵀ = Vd ⊗ₖ gammaR 0 := by
    have hk_tr : (Vd ⊗ₖ gammaR 0)ᵀ = Vdᵀ ⊗ₖ (gammaR 0)ᵀ := by
      ext ⟨i, a⟩ ⟨j, b⟩; rfl
    rw [hk_tr, hVd, daviau_gamma0_transpose]
  dsimp [H]
  rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul,
    Matrix.transpose_add, Matrix.transpose_add,
    dikin_triaxial_daviau_kinetic_symm Ax hAx 1,
    dikin_triaxial_daviau_kinetic_symm Ay hAy 2,
    dikin_triaxial_daviau_kinetic_symm Az hAz 3,
    hV_tr]

/-- Exact entrywise formula for the Krein signature matrix `Γ⁰ = diag(+1,+1,+1,+1,-1,-1,-1,-1)`. -/
theorem daviau_gamma0_entry (i j : Fin 8) :
    gammaR 0 i j = if i = j then (if i.val < 4 then (1 : ℝ) else -1) else 0 := by
  fin_cases i <;> fin_cases j <;> norm_num [gammaR, gammaZ, gamma0Z, castZ8]

/-- Exact entrywise formula for the multi-orbital LHWR mass kernel
`κ (Ω₁ ⊗ Γ⁰ + Ω₂ ⊗ (Γ⁰ Γ⁰¹²³))`, matching the GPU assembly kernel
`val_lhwr = (if i = j then sgn(i) * Ω₁[a,b] else 0) + Ω₂[a,b] * (Γ⁰ Γ⁰¹²³)[i,j]`. -/
theorem lifted_lhwr_mass_entry_exact {n : ℕ}
    (κ : ℝ) (Ω₁ Ω₂ : Matrix (Fin n) (Fin n) ℝ)
    (a b : Fin n) (i j : Fin 8) :
    (κ • (Ω₁ ⊗ₖ gammaR 0 + Ω₂ ⊗ₖ (gammaR 0 * gamma0123R))) (a, i) (b, j) =
      κ * ((if i = j then (if i.val < 4 then (1 : ℝ) else -1) * Ω₁ a b else 0) +
           Ω₂ a b * (gammaR 0 * gamma0123R) i j) := by
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.kroneckerMap_apply,
    daviau_gamma0_entry, smul_eq_mul]
  by_cases h : i = j
  · simp [h, mul_comm]
  · simp [h]

end InfoGeometry.Canonical.Clifford16ChiralZornDoubletBridge
