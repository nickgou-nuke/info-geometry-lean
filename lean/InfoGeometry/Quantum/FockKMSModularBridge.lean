/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Quantum.FockProjectiveSupertrace
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-!
# Finite Fock KMS Modular Flow, Graded Parity Expectation, and Fermi–Dirac Law

Extends `FockProjectiveSupertrace` to the finite CAR matrix algebra
`Matrix (FockBasis n) (FockBasis n) ℂ` at inverse temperature `β : ℝ` and mode energies
`E : Fin n → ℝ`:

1. `fockEnergy`, `unnormFockVec_neg_beta`, and `modularFlow`: complex one-parameter
   modular automorphism group `σ_t` (`modularFlow_zero`, `modularFlow_add`,
   `modularFlow_one`, `modularFlow_mul`).
2. `gibbsDiag` and `gibbsState`: normalized Gibbs state `ω_β(A) = Tr(e^{-βH} A) / Z(β)`
   (`gibbsState_one`).
3. `gibbsState_kms`: exact finite KMS boundary condition
   `ω_β(A * σ_{iβ}(B)) = ω_β(B * A)`.
4. `gibbsState_fermionParity`: exact bridge to `fockSupertraceZ_div_partitionZ`, proving
   `ω_β((-1)^N) = ∏ i, tanh(β Eᵢ / 2)`.
5. `gibbsState_modeNumber`: exact Fermi–Dirac occupation law
   `ω_β(nᵢ) = (1 + exp(β Eᵢ))⁻¹`.
-/

noncomputable section

namespace InfoGeometry.Quantum.FockKMSModularBridge

open InfoGeometry.Quantum.FockProjectiveSupertrace
open scoped BigOperators Matrix

set_option autoImplicit false

/-- Single-particle additive Hamiltonian eigenvalue `H(s) = ∑ᵢ sᵢ Eᵢ` on occupation `s`. -/
def fockEnergy {n : ℕ} (E : Fin n → ℝ) (s : FockBasis n) : ℝ :=
  ∑ i : Fin n, if s i then E i else 0

theorem unnormFockVec_neg_beta {n : ℕ} (E : Fin n → ℝ) (β : ℝ) (s : FockBasis n) :
    unnormFockVec (fun i => -β * E i) s = Real.exp (-β * fockEnergy E s) := by
  unfold unnormFockVec fockEnergy
  have hterm :
      ∀ i : Fin n, (if s i then Real.exp (-β * E i) else 1) =
        Real.exp (-β * (if s i then E i else 0)) := by
    intro i
    by_cases hs : s i <;> simp [hs]
  simp_rw [hterm, ← Real.exp_sum, ← Finset.mul_sum]

/-- Modular automorphism flow `σ_t(A) = e^{i t H} A e^{-i t H}` on `Mat(FockBasis n, ℂ)`. -/
def modularFlow {n : ℕ} (E : Fin n → ℝ) (t : ℂ)
    (A : Matrix (FockBasis n) (FockBasis n) ℂ) : Matrix (FockBasis n) (FockBasis n) ℂ :=
  fun s s' => Complex.exp (Complex.I * t * ((fockEnergy E s : ℂ) - (fockEnergy E s' : ℂ))) * A s s'

@[simp]
theorem modularFlow_zero {n : ℕ} (E : Fin n → ℝ)
    (A : Matrix (FockBasis n) (FockBasis n) ℂ) :
    modularFlow E 0 A = A := by
  ext s s'
  simp [modularFlow]

theorem modularFlow_add {n : ℕ} (E : Fin n → ℝ) (t₁ t₂ : ℂ)
    (A : Matrix (FockBasis n) (FockBasis n) ℂ) :
    modularFlow E (t₁ + t₂) A = modularFlow E t₁ (modularFlow E t₂ A) := by
  ext s s'
  simp only [modularFlow]
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  ring

@[simp]
theorem modularFlow_one {n : ℕ} (E : Fin n → ℝ) (t : ℂ) :
    modularFlow E t (1 : Matrix (FockBasis n) (FockBasis n) ℂ) = 1 := by
  ext s s'
  by_cases h : s = s'
  · subst h; simp [modularFlow]
  · simp [modularFlow, h]

theorem modularFlow_mul {n : ℕ} (E : Fin n → ℝ) (t : ℂ)
    (A B : Matrix (FockBasis n) (FockBasis n) ℂ) :
    modularFlow E t (A * B) = modularFlow E t A * modularFlow E t B := by
  ext s s'
  simp only [modularFlow, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hexp :
      Complex.exp (Complex.I * t * ((fockEnergy E s : ℂ) - (fockEnergy E s' : ℂ))) =
        Complex.exp (Complex.I * t * ((fockEnergy E s : ℂ) - (fockEnergy E u : ℂ))) *
          Complex.exp (Complex.I * t * ((fockEnergy E u : ℂ) - (fockEnergy E s' : ℂ))) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [hexp]
  ring

/-- Unnormalized diagonal Gibbs density matrix `e^{-β H}`. -/
def gibbsDiag {n : ℕ} (E : Fin n → ℝ) (β : ℝ) : Matrix (FockBasis n) (FockBasis n) ℂ :=
  Matrix.diagonal fun s => (unnormFockVec (fun i => -β * E i) s : ℂ)

/-- Normalized finite Fock Gibbs state `ω_β(A) = Tr(e^{-β H} A) / Z(-β E)`. -/
def gibbsState {n : ℕ} (E : Fin n → ℝ) (β : ℝ)
    (A : Matrix (FockBasis n) (FockBasis n) ℂ) : ℂ :=
  (gibbsDiag E β * A).trace / (fockPartitionZ (fun i => -β * E i) : ℂ)

theorem gibbsDiag_trace {n : ℕ} (E : Fin n → ℝ) (β : ℝ) :
    (gibbsDiag E β).trace = (fockPartitionZ (fun i => -β * E i) : ℂ) := by
  simp [gibbsDiag, fockPartitionZ, Matrix.trace]

theorem gibbsState_one {n : ℕ} (E : Fin n → ℝ) (β : ℝ) :
    gibbsState E β 1 = 1 := by
  rw [gibbsState, mul_one, gibbsDiag_trace]
  exact div_self (Complex.ofReal_ne_zero.mpr (fockPartitionZ_pos n (fun i => -β * E i)).ne')

/-- Exact Kubo–Martin–Schwinger (KMS) boundary condition:
`ω_β(A * σ_{iβ}(B)) = ω_β(B * A)`. -/
theorem gibbsState_kms {n : ℕ} (E : Fin n → ℝ) (β : ℝ)
    (A B : Matrix (FockBasis n) (FockBasis n) ℂ) :
    gibbsState E β (A * modularFlow E (Complex.I * (β : ℂ)) B) = gibbsState E β (B * A) := by
  unfold gibbsState
  refine congrArg (· / (fockPartitionZ (fun i => -β * E i) : ℂ)) ?_
  have hdiag : ∀ X : Matrix (FockBasis n) (FockBasis n) ℂ,
      (gibbsDiag E β * X).trace =
        ∑ s : FockBasis n, (unnormFockVec (fun i => -β * E i) s : ℂ) * X s s := by
    intro X
    simp only [Matrix.trace, Matrix.diag, gibbsDiag, Matrix.mul_apply, Matrix.diagonal_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp
  rw [hdiag, hdiag]
  simp only [Matrix.mul_apply, modularFlow, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  refine Finset.sum_congr rfl fun s _ => ?_
  have hs : (unnormFockVec (fun i => -β * E i) s : ℂ) =
      Complex.exp (-((β : ℂ) * (fockEnergy E s : ℂ))) := by
    rw [unnormFockVec_neg_beta, Complex.ofReal_exp]
    simp
  have hu : (unnormFockVec (fun i => -β * E i) u : ℂ) =
      Complex.exp (-((β : ℂ) * (fockEnergy E u : ℂ))) := by
    rw [unnormFockVec_neg_beta, Complex.ofReal_exp]
    simp
  have hstep :
      Complex.exp (-((β : ℂ) * (fockEnergy E s : ℂ))) *
          Complex.exp (Complex.I * (Complex.I * (β : ℂ)) *
            ((fockEnergy E u : ℂ) - (fockEnergy E s : ℂ))) =
        Complex.exp (-((β : ℂ) * (fockEnergy E u : ℂ))) := by
    rw [← Complex.exp_add]
    congr 1
    have hi2 : Complex.I * Complex.I = (-1 : ℂ) := by simp
    calc
      -((β : ℂ) * (fockEnergy E s : ℂ)) +
          Complex.I * (Complex.I * (β : ℂ)) * ((fockEnergy E u : ℂ) - (fockEnergy E s : ℂ))
        = -((β : ℂ) * (fockEnergy E s : ℂ)) +
            (-(β : ℂ)) * ((fockEnergy E u : ℂ) - (fockEnergy E s : ℂ)) := by
              rw [← mul_assoc Complex.I Complex.I (β : ℂ), hi2, neg_one_mul]
      _ = -((β : ℂ) * (fockEnergy E u : ℂ)) := by
            rw [neg_mul, ← neg_add, mul_sub, add_comm, sub_add_cancel]
  rw [hs, hu]
  calc
    Complex.exp (-((β : ℂ) * (fockEnergy E s : ℂ))) *
        (A s u * (Complex.exp (Complex.I * (Complex.I * (β : ℂ)) *
          ((fockEnergy E u : ℂ) - (fockEnergy E s : ℂ))) * B u s))
      = (Complex.exp (-((β : ℂ) * (fockEnergy E s : ℂ))) *
          Complex.exp (Complex.I * (Complex.I * (β : ℂ)) *
            ((fockEnergy E u : ℂ) - (fockEnergy E s : ℂ)))) * (A s u * B u s) := by ac_rfl
    _ = Complex.exp (-((β : ℂ) * (fockEnergy E u : ℂ))) * (B u s * A s u) := by
          rw [hstep, mul_comm (A s u) (B u s)]

/-- Diagonal fermion parity matrix `(-1)^N`. -/
def fermionParityMat {n : ℕ} : Matrix (FockBasis n) (FockBasis n) ℂ :=
  Matrix.diagonal fun s => (fermionParity s : ℂ)

/-- Gibbs expectation value of fermion parity `ω_β((-1)^N) = ∏ᵢ tanh(β Eᵢ / 2)`. -/
theorem gibbsState_fermionParity {n : ℕ} (E : Fin n → ℝ) (β : ℝ) :
    gibbsState E β (fermionParityMat : Matrix (FockBasis n) (FockBasis n) ℂ) =
      ∏ i : Fin n, (Real.tanh (β * E i / 2) : ℂ) := by
  have htr :
      (gibbsDiag E β * fermionParityMat).trace =
        (fockSupertraceZ (fun i => -β * E i) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag, gibbsDiag, fermionParityMat,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, fockSupertraceZ,
      Complex.ofReal_sum, Complex.ofReal_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    exact mul_comm _ _
  rw [gibbsState, htr, ← Complex.ofReal_div, fockSupertraceZ_div_partitionZ, Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  have htanh : -Real.tanh ((-β * E i) / 2) = Real.tanh (β * E i / 2) := by
    rw [show (-β * E i) / 2 = -(β * E i / 2) by ring, Real.tanh_neg, neg_neg]
  rw [htanh]

/-- Diagonal occupation number matrix `nᵢ` for mode `i`. -/
def modeNumberMat {n : ℕ} (i : Fin n) : Matrix (FockBasis n) (FockBasis n) ℂ :=
  Matrix.diagonal fun s => if s i then 1 else 0

private def flipMode {n : ℕ} (i : Fin n) : Equiv.Perm (FockBasis n) where
  toFun s j := if j = i then !s j else s j
  invFun s j := if j = i then !s j else s j
  left_inv s := by
    ext j
    by_cases h : j = i <;> simp [h]
  right_inv s := by
    ext j
    by_cases h : j = i <;> simp [h]

private theorem unnormFockVec_flipMode {n : ℕ} (z : Fin n → ℝ) (i : Fin n) (s : FockBasis n)
    (hs : s i = false) :
    unnormFockVec z (flipMode i s) = Real.exp (z i) * unnormFockVec z s := by
  unfold unnormFockVec
  rw [← Finset.mul_prod_erase Finset.univ (fun j => if (flipMode i s) j then Real.exp (z j) else 1) (Finset.mem_univ i)]
  rw [← Finset.mul_prod_erase Finset.univ (fun j => if s j then Real.exp (z j) else 1) (Finset.mem_univ i)]
  have hi_flip : (flipMode i s) i = true := by simp [flipMode, hs]
  simp only [hi_flip, hs, ↓reduceIte, Bool.false_eq_true, one_mul]
  refine congrArg (Real.exp (z i) * ·) (Finset.prod_congr rfl fun j hj => ?_)
  have hji : j ≠ i := (Finset.mem_erase.mp hj).1
  simp [flipMode, hji]

/-- Exact Fermi–Dirac occupation law: `ω_β(nᵢ) = (1 + exp(β Eᵢ))⁻¹`. -/
theorem gibbsState_modeNumber {n : ℕ} (E : Fin n → ℝ) (β : ℝ) (i : Fin n) :
    gibbsState E β (modeNumberMat i) = ((1 + Real.exp (β * E i))⁻¹ : ℂ) := by
  let z : Fin n → ℝ := fun j => -β * E j
  let S₁ : ℝ := ∑ s : FockBasis n, if s i then unnormFockVec z s else 0
  let S₀ : ℝ := ∑ s : FockBasis n, if !s i then unnormFockVec z s else 0
  have hpart : S₁ + S₀ = fockPartitionZ z := by
    simp only [S₁, S₀, fockPartitionZ, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    cases hs : s i <;> simp
  have hrel : S₁ = Real.exp (z i) * S₀ := by
    simp only [S₁, S₀, Finset.mul_sum]
    rw [← Fintype.sum_equiv (flipMode i)
      (fun s => if (flipMode i s) i then unnormFockVec z (flipMode i s) else 0)
      (fun s => if s i then unnormFockVec z s else 0)
      (fun _ => rfl)]
    refine Finset.sum_congr rfl fun s _ => ?_
    cases hs : s i
    · have hf : (flipMode i s) i = true := by simp [flipMode, hs]
      simp [hf, unnormFockVec_flipMode z i s hs]
    · have hf : (flipMode i s) i = false := by simp [flipMode, hs]
      simp [hf]
  have hS₀_pos : 0 < S₀ := by
    have hZ := fockPartitionZ_pos n z
    have hZ_eq : fockPartitionZ z = (1 + Real.exp (z i)) * S₀ := by
      rw [← hpart, hrel]; ring
    have hpos : 0 < 1 + Real.exp (z i) := by linarith [Real.exp_pos (z i)]
    nlinarith
  have hreal : S₁ / fockPartitionZ z = (1 + Real.exp (β * E i))⁻¹ := by
    rw [← hpart, hrel]
    have hneg : Real.exp (z i) = (Real.exp (β * E i))⁻¹ := by
      dsimp [z]
      rw [← Real.exp_neg]
      simp
    rw [hneg]
    have hexp_ne : Real.exp (β * E i) ≠ 0 := (Real.exp_pos _).ne'
    have hden1 : 1 + Real.exp (β * E i) ≠ 0 := by linarith [Real.exp_pos (β * E i)]
    have hS₀_ne : S₀ ≠ 0 := hS₀_pos.ne'
    field_simp [hS₀_ne, hexp_ne, hden1]
  have htr : (gibbsDiag E β * modeNumberMat i).trace = (S₁ : ℂ) := by
    simp only [Matrix.trace, Matrix.diag, gibbsDiag, modeNumberMat,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, S₁, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    cases hs : s i <;> simp [z]
  rw [gibbsState, htr]
  change (S₁ : ℂ) / (fockPartitionZ z : ℂ) = ((1 + Real.exp (β * E i))⁻¹ : ℂ)
  rw [← Complex.ofReal_div, hreal]
  simp [Complex.ofReal_inv]

end InfoGeometry.Quantum.FockKMSModularBridge
