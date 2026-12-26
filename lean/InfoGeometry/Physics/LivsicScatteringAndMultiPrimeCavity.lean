/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Open-Channel Livšic Scattering Matrix & Multi-Prime Euler-Product Cavity Assembly

This module formalizes two extensions of the Relative Spectral Shift–Schur–Birman–Krein stack:

1. **Open-Channel Livšic Scattering Matrix & Matrix Wigner–Smith Time Delay**:
   For a Hermitian cavity `D` (`Dᴴ = D`) coupled to open channels via `W : Matrix nP nQ ℂ`
   at complexified energy `K(E) = E I_Q - D + i η Wᴴ W` with certified resolvent `R` (`K * R = 1`, `R * K = 1`),
   the Livšic scattering matrix
   `S(E) = I_P - 2 i η W R Wᴴ`
   is unconditionally unitary (`Sᴴ * S = 1` and `S * Sᴴ = 1`), and its Wigner–Smith time-delay
   matrix `Q = -i Sᴴ S'` satisfies the exact Smith–Livšic positivity identity
   `Q = 2 η (W Rᴴ) (W Rᴴ)ᴴ` (hence `Q` is Hermitian and `Tr Q = 2 η ∑_{i,j} ‖(W Rᴴ) i j‖² ≥ 0` for `η ≥ 0`).

2. **Multi-Prime Euler-Product Cavity Assembly**:
   For any finite set of primes `P : Finset ℕ`, Galois representation `ρ : G →* Matrix d d 𝕜`,
   and nonzero local weights `α : ℕ → 𝕜` (e.g. `α p = p⁻ˢ`), assembling the block-diagonal
   Peirce guide-cavity system over `(nP × P)` and `(nQ × P)` yields
   `D_rel(z) = ∏ p ∈ P, det(I_d - α p • ρ (frob p))`.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Physics.LivsicScatteringAndMultiPrimeCavity

open scoped BigOperators
open Matrix

/-! ## Section 1: Open-Channel Livšic Scattering Matrix & Wigner–Smith Time Delay -/

section LivsicScattering

variable {nP nQ : Type*} [Fintype nP] [Fintype nQ] [DecidableEq nP] [DecidableEq nQ]

/-- Effective non-Hermitian Livšic cavity pencil `K(E, η) = E I_Q - D + i η Wᴴ W`. -/
def livsicPencil (D : Matrix nQ nQ ℂ) (W : Matrix nP nQ ℂ) (E η : ℝ) :
    Matrix nQ nQ ℂ :=
  (E : ℂ) • (1 : Matrix nQ nQ ℂ) - D + (Complex.I * (η : ℂ)) • (Wᴴ * W)

/-- Open-channel Livšic scattering matrix `S = I_P - 2 i η W R Wᴴ`. -/
def livsicSMatrix (W : Matrix nP nQ ℂ) (R : Matrix nQ nQ ℂ) (η : ℝ) :
    Matrix nP nP ℂ :=
  (1 : Matrix nP nP ℂ) - (2 * Complex.I * (η : ℂ)) • (W * R * Wᴴ)

private lemma livsicPencil_sub_conjTranspose
    {D : Matrix nQ nQ ℂ} (hD : D.IsHermitian) (W : Matrix nP nQ ℂ) (E η : ℝ) :
    livsicPencil D W E η - (livsicPencil D W E η)ᴴ =
      (2 * Complex.I * (η : ℂ)) • (Wᴴ * W) := by
  unfold livsicPencil
  have h1 : ((E : ℂ) • (1 : Matrix nQ nQ ℂ) - D)ᴴ = (E : ℂ) • (1 : Matrix nQ nQ ℂ) - D := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hD.eq]
    simp
  have h2 : ((Complex.I * (η : ℂ)) • (Wᴴ * W))ᴴ = (-(Complex.I * (η : ℂ))) • (Wᴴ * W) := by
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    congr 1
    simp
  rw [Matrix.conjTranspose_add, h1, h2]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private lemma resolvent_conjTranspose_sub_right
    {D : Matrix nQ nQ ℂ} (hD : D.IsHermitian) (W : Matrix nP nQ ℂ) (E η : ℝ)
    (R : Matrix nQ nQ ℂ) (hKR : livsicPencil D W E η * R = 1) :
    Rᴴ - R = (2 * Complex.I * (η : ℂ)) • (Rᴴ * Wᴴ * W * R) := by
  have hRK_conj : Rᴴ * (livsicPencil D W E η)ᴴ = 1 := by
    calc Rᴴ * (livsicPencil D W E η)ᴴ
        = (livsicPencil D W E η * R)ᴴ := (Matrix.conjTranspose_mul _ _).symm
      _ = (1 : Matrix nQ nQ ℂ)ᴴ := by rw [hKR]
      _ = 1 := Matrix.conjTranspose_one
  calc Rᴴ - R
      = Rᴴ * (livsicPencil D W E η * R) - (Rᴴ * (livsicPencil D W E η)ᴴ) * R := by
          rw [hKR, hRK_conj, Matrix.mul_one, Matrix.one_mul]
    _ = Rᴴ * (livsicPencil D W E η - (livsicPencil D W E η)ᴴ) * R := by
          noncomm_ring
    _ = Rᴴ * ((2 * Complex.I * (η : ℂ)) • (Wᴴ * W)) * R := by
          rw [livsicPencil_sub_conjTranspose hD W E η]
    _ = (2 * Complex.I * (η : ℂ)) • (Rᴴ * Wᴴ * W * R) := by
          rw [Matrix.mul_smul, Matrix.smul_mul]
          simp only [Matrix.mul_assoc]

private lemma resolvent_conjTranspose_sub_left
    {D : Matrix nQ nQ ℂ} (hD : D.IsHermitian) (W : Matrix nP nQ ℂ) (E η : ℝ)
    (R : Matrix nQ nQ ℂ) (hRK : R * livsicPencil D W E η = 1) :
    Rᴴ - R = (2 * Complex.I * (η : ℂ)) • (R * Wᴴ * W * Rᴴ) := by
  have hKR_conj : (livsicPencil D W E η)ᴴ * Rᴴ = 1 := by
    calc (livsicPencil D W E η)ᴴ * Rᴴ
        = (R * livsicPencil D W E η)ᴴ := (Matrix.conjTranspose_mul _ _).symm
      _ = (1 : Matrix nQ nQ ℂ)ᴴ := by rw [hRK]
      _ = 1 := Matrix.conjTranspose_one
  calc Rᴴ - R
      = (R * livsicPencil D W E η) * Rᴴ - R * ((livsicPencil D W E η)ᴴ * Rᴴ) := by
          rw [hRK, hKR_conj, Matrix.one_mul, Matrix.mul_one]
    _ = R * (livsicPencil D W E η - (livsicPencil D W E η)ᴴ) * Rᴴ := by
          noncomm_ring
    _ = R * ((2 * Complex.I * (η : ℂ)) • (Wᴴ * W)) * Rᴴ := by
          rw [livsicPencil_sub_conjTranspose hD W E η]
    _ = (2 * Complex.I * (η : ℂ)) • (R * Wᴴ * W * Rᴴ) := by
          rw [Matrix.mul_smul, Matrix.smul_mul]
          simp only [Matrix.mul_assoc]

private lemma livsicSMatrix_conjTranspose (W : Matrix nP nQ ℂ) (R : Matrix nQ nQ ℂ) (η : ℝ) :
    (livsicSMatrix W R η)ᴴ =
      (1 : Matrix nP nP ℂ) + (2 * Complex.I * (η : ℂ)) • (W * Rᴴ * Wᴴ) := by
  unfold livsicSMatrix
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hstar : star (2 * Complex.I * (η : ℂ)) = -(2 * Complex.I * (η : ℂ)) := by
    simp [mul_comm]
  rw [hstar, neg_smul, sub_neg_eq_add, Matrix.mul_assoc]

/-- **Livšic Unitarity (Left)**: `Sᴴ * S = I_P` for any Hermitian `D` and certified resolvent `R`. -/
theorem livsicSMatrix_conjTranspose_mul_self
    {D : Matrix nQ nQ ℂ} (hD : D.IsHermitian) (W : Matrix nP nQ ℂ) (E η : ℝ)
    (R : Matrix nQ nQ ℂ) (hKR : livsicPencil D W E η * R = 1) :
    (livsicSMatrix W R η)ᴴ * livsicSMatrix W R η = 1 := by
  rw [livsicSMatrix_conjTranspose]
  unfold livsicSMatrix
  let c : ℂ := 2 * Complex.I * (η : ℂ)
  have hRdiff : Rᴴ - R = c • (Rᴴ * Wᴴ * W * R) :=
    resolvent_conjTranspose_sub_right hD W E η R hKR
  calc (1 + c • (W * Rᴴ * Wᴴ)) * (1 - c • (W * R * Wᴴ))
      = 1 + c • (W * (Rᴴ - R - c • (Rᴴ * Wᴴ * W * R)) * Wᴴ) := by
          simp only [add_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
            Matrix.mul_smul, smul_smul, Matrix.mul_sub, Matrix.sub_mul, smul_sub,
            Matrix.mul_assoc]
          abel
    _ = 1 + c • (W * (0 : Matrix nQ nQ ℂ) * Wᴴ) := by rw [hRdiff, sub_self]
    _ = 1 := by simp

/-- **Livšic Unitarity (Right)**: `S * Sᴴ = I_P` for any Hermitian `D` and certified resolvent `R`. -/
theorem livsicSMatrix_mul_conjTranspose_self
    {D : Matrix nQ nQ ℂ} (hD : D.IsHermitian) (W : Matrix nP nQ ℂ) (E η : ℝ)
    (R : Matrix nQ nQ ℂ) (hRK : R * livsicPencil D W E η = 1) :
    livsicSMatrix W R η * (livsicSMatrix W R η)ᴴ = 1 := by
  rw [livsicSMatrix_conjTranspose]
  unfold livsicSMatrix
  let c : ℂ := 2 * Complex.I * (η : ℂ)
  have hRdiff : Rᴴ - R = c • (R * Wᴴ * W * Rᴴ) :=
    resolvent_conjTranspose_sub_left hD W E η R hRK
  calc (1 - c • (W * R * Wᴴ)) * (1 + c • (W * Rᴴ * Wᴴ))
      = 1 + c • (W * (Rᴴ - R - c • (R * Wᴴ * W * Rᴴ)) * Wᴴ) := by
          simp only [sub_mul, mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
            Matrix.mul_smul, smul_smul, Matrix.mul_sub, Matrix.sub_mul, smul_sub,
            Matrix.mul_assoc]
          abel
    _ = 1 + c • (W * (0 : Matrix nQ nQ ℂ) * Wᴴ) := by rw [hRdiff, sub_self]
    _ = 1 := by simp

/-- Matrix Wigner–Smith time-delay operator `Q(E) = -i S(E)ᴴ S'(E)`, where `S'(E) = 2 i η W R² Wᴴ`. -/
def livsicWignerSmithDelay (W : Matrix nP nQ ℂ) (R : Matrix nQ nQ ℂ) (η : ℝ) :
    Matrix nP nP ℂ :=
  (-Complex.I) • ((livsicSMatrix W R η)ᴴ * ((2 * Complex.I * (η : ℂ)) • (W * (R * R) * Wᴴ)))

/-- **Smith–Livšic Positivity Identity**:
`Q(E) = -i S(E)ᴴ S'(E) = (2 η) • ((W * Rᴴ) * (W * Rᴴ)ᴴ)`.
Hence `Q(E)` is Hermitian and positive semidefinite for `η ≥ 0`. -/
theorem livsicWignerSmithDelay_eq_gram
    {D : Matrix nQ nQ ℂ} (hD : D.IsHermitian) (W : Matrix nP nQ ℂ) (E η : ℝ)
    (R : Matrix nQ nQ ℂ) (hKR : livsicPencil D W E η * R = 1) :
    livsicWignerSmithDelay W R η = (2 * (η : ℂ)) • ((W * Rᴴ) * (W * Rᴴ)ᴴ) := by
  unfold livsicWignerSmithDelay
  rw [livsicSMatrix_conjTranspose]
  let c : ℂ := 2 * Complex.I * (η : ℂ)
  have hRdiff : Rᴴ - R = c • (Rᴴ * Wᴴ * W * R) :=
    resolvent_conjTranspose_sub_right hD W E η R hKR
  have hprod :
      (1 + c • (W * Rᴴ * Wᴴ)) * (c • (W * (R * R) * Wᴴ)) =
        c • (W * (Rᴴ * R) * Wᴴ) := by
    calc (1 + c • (W * Rᴴ * Wᴴ)) * (c • (W * (R * R) * Wᴴ))
        = c • (W * (R * R + c • (Rᴴ * Wᴴ * W * R * R)) * Wᴴ) := by
            simp only [add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
              Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, smul_add]
      _ = c • (W * (R * R + (Rᴴ - R) * R) * Wᴴ) := by
            have hterm : c • (Rᴴ * Wᴴ * W * R * R) = (Rᴴ - R) * R := by
              rw [hRdiff, Matrix.smul_mul]
            rw [hterm]
      _ = c • (W * (Rᴴ * R) * Wᴴ) := by
            have halg : R * R + (Rᴴ - R) * R = Rᴴ * R := by noncomm_ring
            rw [halg]
  rw [hprod, smul_smul]
  have hcoeff : -Complex.I * (2 * Complex.I * (η : ℂ)) = 2 * (η : ℂ) := by
    calc -Complex.I * (2 * Complex.I * (η : ℂ))
        = -2 * (Complex.I ^ 2) * (η : ℂ) := by ring
      _ = 2 * (η : ℂ) := by rw [Complex.I_sq]; ring
  rw [hcoeff, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]

/-- Wigner–Smith time-delay trace is nonnegative for `η ≥ 0`:
`Tr(Q(E)) = 2 η ∑_{i,j} ‖(W Rᴴ) i j‖² ≥ 0`. -/
theorem livsicWignerSmithDelay_trace_nonneg
    {D : Matrix nQ nQ ℂ} (hD : D.IsHermitian) (W : Matrix nP nQ ℂ) (E η : ℝ) (hη : 0 ≤ η)
    (R : Matrix nQ nQ ℂ) (hKR : livsicPencil D W E η * R = 1) :
    0 ≤ (livsicWignerSmithDelay W R η).trace.re := by
  rw [livsicWignerSmithDelay_eq_gram hD W E η R hKR, Matrix.trace_smul, smul_eq_mul]
  have hre : ((2 * (η : ℂ)) * ((W * Rᴴ) * (W * Rᴴ)ᴴ).trace).re =
      2 * η * ∑ i : nP, ∑ j : nQ, ‖(W * Rᴴ) i j‖ ^ 2 := by
    have htr : ((W * Rᴴ) * (W * Rᴴ)ᴴ).trace.re = ∑ i : nP, ∑ j : nQ, ‖(W * Rᴴ) i j‖ ^ 2 := by
      rw [Matrix.trace]
      simp only [Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum,
        Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, mul_neg, sub_neg_eq_add]
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.sq_norm, Complex.normSq_apply, Complex.re_sum]
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, mul_neg, sub_neg_eq_add]
    have him : ((2 * (η : ℂ))).im = 0 := by simp
    rw [Complex.mul_re, him, zero_mul, sub_zero, htr]
    simp
  rw [hre]
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)

end LivsicScattering

/-! ## Section 2: Multi-Prime Euler-Product Cavity Assembly -/

section MultiPrimeCavity

/-- Coupled multi-prime Peirce Hamiltonian on `(d × P) ⊕ (d × P)` assembling `∏_{p ∈ P} L_p(s, ρ)⁻¹`. -/
def multiPrimeCoupledH {G 𝕜 d : Type*} [Monoid G] [Field 𝕜] [Fintype d] [DecidableEq d]
    (P : Finset ℕ) (ρ : G →* Matrix d d 𝕜) (frob : ℕ → G) (α : ℕ → 𝕜) (z : 𝕜) :
    Matrix ((d × P) ⊕ (d × P)) ((d × P) ⊕ (d × P)) 𝕜 :=
  Matrix.fromBlocks
    ((z - 1) • (1 : Matrix (d × P) (d × P) 𝕜))
    (1 : Matrix (d × P) (d × P) 𝕜)
    (Matrix.blockDiagonal (fun p : P => ρ (frob p.1)))
    (Matrix.blockDiagonal (fun p : P => (z - (α p.1)⁻¹) • (1 : Matrix d d 𝕜)))

/-- Decoupled multi-prime Peirce reference on `(d × P) ⊕ (d × P)`. -/
def multiPrimeDecoupledH {𝕜 d : Type*} [Field 𝕜] [Fintype d] [DecidableEq d]
    (P : Finset ℕ) (α : ℕ → 𝕜) (z : 𝕜) :
    Matrix ((d × P) ⊕ (d × P)) ((d × P) ⊕ (d × P)) 𝕜 :=
  Matrix.fromBlocks
    ((z - 1) • (1 : Matrix (d × P) (d × P) 𝕜))
    0
    0
    (Matrix.blockDiagonal (fun p : P => (z - (α p.1)⁻¹) • (1 : Matrix d d 𝕜)))

/-- **Multi-Prime Euler-Product Cavity Assembly Theorem**:
for any finite set of primes `P` and nonzero weights `α p ≠ 0`, the relative determinant
`det(zI - H_multi) / det(zI - H₀_multi)` of the single coupled block-diagonal Peirce system
equals the Euler product `∏_{p ∈ P} det(I_d - α p • ρ(frob p))`. -/
theorem multiPrime_relativeDet_eq_euler_product
    {G 𝕜 d : Type*} [Monoid G] [Field 𝕜] [Fintype d] [DecidableEq d]
    (P : Finset ℕ) (ρ : G →* Matrix d d 𝕜) (frob : ℕ → G) (α : ℕ → 𝕜)
    (hα : ∀ p ∈ P, α p ≠ 0) (z : 𝕜) :
    Matrix.det (z • (1 : Matrix ((d × P) ⊕ (d × P)) ((d × P) ⊕ (d × P)) 𝕜) -
        multiPrimeCoupledH P ρ frob α z) /
      Matrix.det (z • (1 : Matrix ((d × P) ⊕ (d × P)) ((d × P) ⊕ (d × P)) 𝕜) -
        multiPrimeDecoupledH P α z) =
      ∏ p ∈ P, Matrix.det ((1 : Matrix d d 𝕜) - α p • ρ (frob p)) := by
  let MP : Matrix (d × P) (d × P) 𝕜 := 1
  let MQ : Matrix (d × P) (d × P) 𝕜 :=
    Matrix.blockDiagonal (fun p : P => (α p.1)⁻¹ • (1 : Matrix d d 𝕜))
  let RQ : Matrix (d × P) (d × P) 𝕜 :=
    Matrix.blockDiagonal (fun p : P => (α p.1) • (1 : Matrix d d 𝕜))
  let B : Matrix (d × P) (d × P) 𝕜 := 1
  let C : Matrix (d × P) (d × P) 𝕜 :=
    Matrix.blockDiagonal (fun p : P => ρ (frob p.1))
  have hMQRQ : MQ * RQ = 1 := by
    dsimp only [MQ, RQ]
    rw [← Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_one]
    congr 1
    funext p
    rw [smul_mul_smul_comm, mul_one, inv_mul_cancel₀ (hα p.1 p.2), one_smul]
    rfl
  have hMQ_det : Matrix.det MQ ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det hMQRQ
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
    exact zero_ne_one h1
  have hzC :
      z • (1 : Matrix ((d × P) ⊕ (d × P)) ((d × P) ⊕ (d × P)) 𝕜) -
          multiPrimeCoupledH P ρ frob α z =
        Matrix.fromBlocks MP (-B) (-C) MQ := by
    unfold multiPrimeCoupledH MP MQ B C
    rw [← Matrix.fromBlocks_one]
    ext (⟨i, p⟩ | ⟨i, p⟩) (⟨j, q⟩ | ⟨j, q⟩)
    · simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.fromBlocks_apply₁₁,
        Matrix.one_apply, Prod.mk.injEq, smul_eq_mul]
      by_cases h : i = j ∧ p = q
      · simp [h]
      · simp [h]
    · simp
    · simp [Matrix.blockDiagonal_apply]
    · simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.fromBlocks_apply₂₂,
        Matrix.one_apply, Matrix.blockDiagonal_apply, Prod.mk.injEq, smul_eq_mul]
      by_cases hpq : p = q
      · subst hpq
        by_cases hij : i = j
        · simp [hij]
        · simp [hij]
      · simp [hpq]
  have hzD :
      z • (1 : Matrix ((d × P) ⊕ (d × P)) ((d × P) ⊕ (d × P)) 𝕜) -
          multiPrimeDecoupledH P α z =
        Matrix.fromBlocks MP 0 0 MQ := by
    unfold multiPrimeDecoupledH MP MQ
    rw [← Matrix.fromBlocks_one]
    ext (⟨i, p⟩ | ⟨i, p⟩) (⟨j, q⟩ | ⟨j, q⟩)
    · simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.fromBlocks_apply₁₁,
        Matrix.one_apply, Prod.mk.injEq, smul_eq_mul]
      by_cases h : i = j ∧ p = q <;> simp [h]
    · simp
    · simp [Matrix.blockDiagonal_apply]
    · simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.fromBlocks_apply₂₂,
        Matrix.one_apply, Matrix.blockDiagonal_apply, Prod.mk.injEq, smul_eq_mul]
      by_cases hpq : p = q
      · subst hpq
        by_cases hij : i = j <;> simp [hij]
      · simp [hpq]
  have hLDU :
      Matrix.fromBlocks MP (-B) (-C) MQ * Matrix.fromBlocks 1 0 (RQ * C) 1 =
        Matrix.fromBlocks (MP - B * RQ * C) (-B) 0 MQ := by
    rw [Matrix.fromBlocks_multiply]
    have h21 : -C + MQ * (RQ * C) = 0 := by
      dsimp only [MQ, RQ]
      rw [← Matrix.mul_assoc, hMQRQ, Matrix.one_mul, neg_add_cancel]
    have h11 : MP + -B * (RQ * C) = MP - B * RQ * C := by
      rw [Matrix.neg_mul, ← Matrix.mul_assoc, sub_eq_add_neg]
    simp only [Matrix.mul_one, Matrix.mul_zero, zero_add, add_zero, h21, h11]
  have hdet1 :
      Matrix.det (Matrix.fromBlocks (1 : Matrix (d × P) (d × P) 𝕜) 0 (RQ * C)
        (1 : Matrix (d × P) (d × P) 𝕜)) = 1 := by
    rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]
  have hSchur :
      Matrix.det (Matrix.fromBlocks MP (-B) (-C) MQ) =
        Matrix.det (MP - B * RQ * C) * Matrix.det MQ := by
    calc Matrix.det (Matrix.fromBlocks MP (-B) (-C) MQ)
        = Matrix.det (Matrix.fromBlocks MP (-B) (-C) MQ) *
            Matrix.det (Matrix.fromBlocks 1 0 (RQ * C) 1) := by rw [hdet1, mul_one]
      _ = Matrix.det (Matrix.fromBlocks (MP - B * RQ * C) (-B) 0 MQ) := by
            rw [← Matrix.det_mul, hLDU]
      _ = Matrix.det (MP - B * RQ * C) * Matrix.det MQ := Matrix.det_fromBlocks_zero₂₁ _ _ _
  have hDec : Matrix.det (Matrix.fromBlocks MP 0 0 MQ) = Matrix.det MQ := by
    rw [Matrix.det_fromBlocks_zero₂₁, show Matrix.det MP = 1 from Matrix.det_one, one_mul]
  rw [hzC, hzD, hSchur, hDec, mul_div_cancel_right₀ _ hMQ_det]
  have hblock :
      MP - B * RQ * C =
        Matrix.blockDiagonal (fun p : P => (1 : Matrix d d 𝕜) - α p.1 • ρ (frob p.1)) := by
    unfold MP B RQ C
    rw [one_mul, ← Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_one,
      ← Matrix.blockDiagonal_sub]
    congr 1
    funext p
    simp only [Pi.sub_apply, Pi.one_apply, Pi.mul_apply, Matrix.smul_mul, Matrix.one_mul]
  rw [hblock, Matrix.det_blockDiagonal]
  exact Finset.prod_coe_sort P (fun p => Matrix.det ((1 : Matrix d d 𝕜) - α p • ρ (frob p)))

end MultiPrimeCavity

end InfoGeometry.Physics.LivsicScatteringAndMultiPrimeCavity
