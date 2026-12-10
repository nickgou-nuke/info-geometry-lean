/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Clifford.DaviauRealDirac8x8
import InfoGeometry.OperatorAlgebra.EnergySignInvolution
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Real.Sqrt
set_option autoImplicit false

/-!
# A concrete real Dirac Hamiltonian and its energy projections

The carrier is the existing full algebra of real `8 × 8` Daviau matrices.
The symmetric Hamiltonian generators are `β = Γ₀` and `αᵢ = Γ₀ Γᵢ₊₁`.
Their proved Clifford relations give the three-momentum dispersion identity.
At a positive gap, the existing energy-sign construction supplies complementary
projectors, which are symmetric orthogonal projections on native Euclidean space.

All statements concern finite momentum fibers. In particular, the positive-range
energy identity is not a continuum no-pair stability theorem. The final theorem
shows that a nonzero fixed spinor cannot be a positive-energy eigenvector at both
opposite nonzero momenta. No Gaussian family, Fourier transform, interacting
Hamiltonian, or Foldy--Wouthuysen transform is assumed or constructed here.

Provenance and scope: `docs/verification/RELATIVISTIC_FMD_DIRAC_CONTRACT.md`.
-/

noncomputable section

namespace InfoGeometry.Physics.RealDiracHamiltonian

open Matrix
open InfoGeometry.Algebra.FiniteSpin
open InfoGeometry.Clifford.DaviauRealDirac8x8
open InfoGeometry.OperatorAlgebra
open InfoGeometry.OperatorAlgebra.EnergySign
open scoped BigOperators

/-- The actual symmetric mass generator. -/
def beta : Mat8R := gammaR 0

/-- The three actual symmetric kinetic generators. -/
def alpha (i : Fin 3) : Mat8R := beta * gammaR i.succ

private theorem alpha_eq_symBasis (i : Fin 3) :
    alpha i = symBasis36R ⟨i.val + 2, by have hi := i.isLt; omega⟩ := by
  fin_cases i <;>
    simp [alpha, beta, gammaR, gammaZ, symBasis36R, symBasis36Z]

@[simp] theorem beta_transpose : betaᵀ = beta := by
  change (symBasis36R 1)ᵀ = symBasis36R 1
  exact symBasis36R_mem_sym8 1

@[simp] theorem beta_sq : beta * beta = (1 : Mat8R) := by
  change symBasis36R 1 * symBasis36R 1 = 1
  exact symBasis36R_sq 1

@[simp] theorem alpha_transpose (i : Fin 3) : (alpha i)ᵀ = alpha i := by
  rw [alpha_eq_symBasis]
  exact symBasis36R_mem_sym8 _

@[simp] theorem alpha_sq (i : Fin 3) : alpha i * alpha i = (1 : Mat8R) := by
  rw [alpha_eq_symBasis]
  exact symBasis36R_sq _

private theorem spatial_gamma_beta_anticomm (i : Fin 3) :
    gammaR i.succ * beta + beta * gammaR i.succ = 0 := by
  simpa [beta] using gammaR_anticomm i.succ 0

private theorem spatial_gamma_mul_beta (i : Fin 3) :
    gammaR i.succ * beta = -(beta * gammaR i.succ) :=
  eq_neg_of_add_eq_zero_left (spatial_gamma_beta_anticomm i)

/-- The full matrix mass and kinetic terms anticommute. -/
theorem alpha_beta_anticomm (i : Fin 3) :
    alpha i * beta + beta * alpha i = 0 := by
  change (beta * gammaR i.succ) * beta + beta * (beta * gammaR i.succ) = 0
  calc
    _ = beta * (gammaR i.succ * beta + beta * gammaR i.succ) := by noncomm_ring
    _ = 0 := by rw [spatial_gamma_beta_anticomm, mul_zero]

private theorem alpha_mul_alpha (i j : Fin 3) :
    alpha i * alpha j = -(gammaR i.succ * gammaR j.succ) := by
  change (beta * gammaR i.succ) * (beta * gammaR j.succ) = _
  calc
    _ = beta * (gammaR i.succ * beta) * gammaR j.succ := by noncomm_ring
    _ = -(beta * beta * (gammaR i.succ * gammaR j.succ)) := by
      rw [spatial_gamma_mul_beta]
      noncomm_ring
    _ = -(gammaR i.succ * gammaR j.succ) := by rw [beta_sq, one_mul]

theorem alpha_anticomm_of_ne (i j : Fin 3) (hij : i ≠ j) :
    alpha i * alpha j + alpha j * alpha i = 0 := by
  have hsucc : i.succ ≠ j.succ := by simpa using hij
  have hgamma : gammaR i.succ * gammaR j.succ +
      gammaR j.succ * gammaR i.succ = 0 := by
    simpa [hsucc] using gammaR_anticomm i.succ j.succ
  rw [alpha_mul_alpha, alpha_mul_alpha, ← neg_add, hgamma, neg_zero]

/-- The positive-sign Clifford anticommutator of the Hamiltonian generators. -/
theorem alpha_anticomm (i j : Fin 3) :
    alpha i * alpha j + alpha j * alpha i =
      (if i = j then (2 : ℝ) else 0) • (1 : Mat8R) := by
  by_cases hij : i = j
  · subst j
    simp only [alpha_sq, ite_true, two_smul]
  · simp only [hij, ite_false, zero_smul]
    exact alpha_anticomm_of_ne i j hij

/-- A fixed real complex structure from the concrete quaternionic commutant. -/
def phase : Mat8R := quatPR 0

@[simp] theorem phase_sq : phase * phase = -(1 : Mat8R) := quatPR_sq 0

@[simp] theorem phase_transpose : phaseᵀ = -phase := quatPR_transpose 0

theorem beta_phase_comm : beta * phase = phase * beta := gammaR_comm_quatPR 0 0

theorem alpha_comm_phase (i : Fin 3) : alpha i * phase = phase * alpha i := by
  have hphase : gammaR i.succ * phase = phase * gammaR i.succ := gammaR_comm_quatPR i.succ 0
  change (beta * gammaR i.succ) * phase = phase * (beta * gammaR i.succ)
  calc
    _ = beta * (gammaR i.succ * phase) := by rw [mul_assoc]
    _ = beta * (phase * gammaR i.succ) := by rw [hphase]
    _ = (beta * phase) * gammaR i.succ := by rw [mul_assoc]
    _ = phase * (beta * gammaR i.succ) := by rw [beta_phase_comm, mul_assoc]

/-- The kinetic part on a three-dimensional momentum fiber. -/
def kinetic (p : Fin 3 → ℝ) (c : ℝ) : Mat8R :=
  ∑ i : Fin 3, (c * p i) • alpha i

/-- The actual real massive Dirac Hamiltonian. -/
def hamiltonian (p : Fin 3 → ℝ) (m c : ℝ) : Mat8R :=
  kinetic p c + (m * c ^ 2) • beta

/-- The scalar dispersion polynomial proved for the matrix square below. -/
def dispersion (p : Fin 3 → ℝ) (m c : ℝ) : ℝ :=
  c ^ 2 * (∑ i : Fin 3, p i ^ 2) + m ^ 2 * c ^ 4

/-- The nonnegative energy branch; projectors require a strictly positive gap. -/
def energy (p : Fin 3 → ℝ) (m c : ℝ) : ℝ := Real.sqrt (dispersion p m c)

theorem kinetic_eq_three (p : Fin 3 → ℝ) (c : ℝ) :
    kinetic p c = (c * p 0) • alpha 0 + (c * p 1) • alpha 1 +
      (c * p 2) • alpha 2 := by
  simp [kinetic, Fin.sum_univ_three, add_assoc]

@[simp] theorem kinetic_transpose (p : Fin 3 → ℝ) (c : ℝ) :
    (kinetic p c)ᵀ = kinetic p c := by
  simp only [kinetic, Matrix.transpose_sum, Matrix.transpose_smul, alpha_transpose]

@[simp] theorem hamiltonian_transpose (p : Fin 3 → ℝ) (m c : ℝ) :
    (hamiltonian p m c)ᵀ = hamiltonian p m c := by
  simp only [hamiltonian, Matrix.transpose_add, Matrix.transpose_smul,
    kinetic_transpose, beta_transpose]

theorem kinetic_beta_anticomm (p : Fin 3 → ℝ) (c : ℝ) :
    kinetic p c * beta + beta * kinetic p c = 0 := by
  unfold kinetic
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i _
  rw [smul_mul_assoc, mul_smul_comm, ← smul_add, alpha_beta_anticomm, smul_zero]

private theorem kinetic_coefficient (x y z c : ℝ) :
    (c * x) ^ 2 + (c * y) ^ 2 + (c * z) ^ 2 = c ^ 2 * (x ^ 2 + y ^ 2 + z ^ 2) := by
  ring

private theorem mass_coefficient (m c : ℝ) : (m * c ^ 2) ^ 2 = m ^ 2 * c ^ 4 := by
  ring

/-- The kinetic square, with all off-diagonal matrix products cancelled by
their concrete anticommutators. -/
theorem kinetic_sq (p : Fin 3 → ℝ) (c : ℝ) :
    kinetic p c * kinetic p c =
      (c ^ 2 * (∑ i : Fin 3, p i ^ 2)) • (1 : Mat8R) := by
  have h01 := alpha_anticomm_of_ne 0 1 (by decide)
  have h02 := alpha_anticomm_of_ne 0 2 (by decide)
  have h12 := alpha_anticomm_of_ne 1 2 (by decide)
  have hexpand : kinetic p c * kinetic p c =
      ((c * p 0) ^ 2) • (alpha 0 * alpha 0) +
      ((c * p 1) ^ 2) • (alpha 1 * alpha 1) +
      ((c * p 2) ^ 2) • (alpha 2 * alpha 2) +
      ((c * p 0) * (c * p 1)) • (alpha 0 * alpha 1 + alpha 1 * alpha 0) +
      ((c * p 0) * (c * p 2)) • (alpha 0 * alpha 2 + alpha 2 * alpha 0) +
      ((c * p 1) * (c * p 2)) • (alpha 1 * alpha 2 + alpha 2 * alpha 1) := by
    rw [kinetic_eq_three]
    simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul, pow_two]
    module
  rw [hexpand, alpha_sq, alpha_sq, alpha_sq, h01, h02, h12]
  simp only [smul_zero, add_zero, ← add_smul]
  rw [kinetic_coefficient, Fin.sum_univ_three]

/-- The massive dispersion law is proved for the constructed full real matrix. -/
theorem hamiltonian_sq (p : Fin 3 → ℝ) (m c : ℝ) :
    hamiltonian p m c * hamiltonian p m c = dispersion p m c • (1 : Mat8R) := by
  have hexpand : hamiltonian p m c * hamiltonian p m c =
      kinetic p c * kinetic p c +
      (m * c ^ 2) • (kinetic p c * beta + beta * kinetic p c) +
      (m * c ^ 2) ^ 2 • (beta * beta) := by
    simp only [hamiltonian, mul_add, add_mul, smul_mul_assoc, mul_smul_comm,
      smul_add, smul_smul, pow_two]
    module
  rw [hexpand, kinetic_sq, kinetic_beta_anticomm, beta_sq, mass_coefficient]
  simp only [smul_zero, add_zero, ← add_smul, dispersion]

theorem kinetic_phase_comm (p : Fin 3 → ℝ) (c : ℝ) :
    kinetic p c * phase = phase * kinetic p c := by
  simp only [kinetic, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
    mul_smul_comm, alpha_comm_phase]

theorem hamiltonian_phase_comm (p : Fin 3 → ℝ) (m c : ℝ) :
    hamiltonian p m c * phase = phase * hamiltonian p m c := by
  simp only [hamiltonian, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    kinetic_phase_comm, beta_phase_comm]

private theorem trace_zero_of_anticomm (A B : Mat8R) (hB : B * B = 1)
    (hAB : A * B + B * A = 0) : Matrix.trace A = 0 := by
  have hBA : B * A = -(A * B) := eq_neg_of_add_eq_zero_right hAB
  have hconj : (B * A) * B = -A := by
    rw [hBA, neg_mul, mul_assoc, hB, mul_one]
  have htrace : Matrix.trace A = -(Matrix.trace A) := by
    calc
      Matrix.trace A = Matrix.trace (B * (B * A)) := by rw [← mul_assoc, hB, one_mul]
      _ = Matrix.trace ((B * A) * B) := Matrix.trace_mul_comm _ _
      _ = -(Matrix.trace A) := by rw [hconj, Matrix.trace_neg]
  linarith

@[simp] theorem beta_trace : Matrix.trace beta = 0 :=
  trace_zero_of_anticomm beta (alpha 0) (alpha_sq 0)
    (by simpa only [add_comm] using alpha_beta_anticomm 0)

@[simp] theorem alpha_trace (i : Fin 3) : Matrix.trace (alpha i) = 0 :=
  trace_zero_of_anticomm (alpha i) beta beta_sq (alpha_beta_anticomm i)

@[simp] theorem hamiltonian_trace (p : Fin 3 → ℝ) (m c : ℝ) :
    Matrix.trace (hamiltonian p m c) = 0 := by
  simp only [hamiltonian, kinetic, Matrix.trace_add, Matrix.trace_sum, Matrix.trace_smul,
    alpha_trace, beta_trace, smul_zero, Finset.sum_const_zero, add_zero]

theorem momentum_sq_sum_nonneg (p : Fin 3 → ℝ) : 0 ≤ ∑ i : Fin 3, p i ^ 2 :=
  Finset.sum_nonneg fun i _ => sq_nonneg (p i)

theorem momentum_sq_sum_pos (p : Fin 3 → ℝ) (hp : p ≠ 0) :
    0 < ∑ i : Fin 3, p i ^ 2 := by
  have hne : (∑ i : Fin 3, p i ^ 2) ≠ 0 := by
    intro h
    apply hp
    funext i
    have hi : p i ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (p j))).mp h i (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp hi
  exact lt_of_le_of_ne (momentum_sq_sum_nonneg p) hne.symm

theorem dispersion_nonneg (p : Fin 3 → ℝ) (m c : ℝ) : 0 ≤ dispersion p m c := by
  unfold dispersion
  exact add_nonneg (mul_nonneg (sq_nonneg c) (momentum_sq_sum_nonneg p))
    (mul_nonneg (sq_nonneg m) (by positivity))

/-- Positive mass and positive speed give a gap at every momentum. -/
theorem dispersion_pos_of_mass (p : Fin 3 → ℝ) (m c : ℝ) (hm : 0 < m) (hc : 0 < c) :
    0 < dispersion p m c := by
  unfold dispersion
  exact add_pos_of_nonneg_of_pos
    (mul_nonneg (sq_nonneg c) (momentum_sq_sum_nonneg p))
    (mul_pos (sq_pos_of_pos hm) (pow_pos hc 4))

theorem dispersion_pos_of_momentum (p : Fin 3 → ℝ) (m c : ℝ)
    (hp : p ≠ 0) (hc : c ≠ 0) : 0 < dispersion p m c := by
  unfold dispersion
  exact add_pos_of_pos_of_nonneg
    (mul_pos (sq_pos_of_ne_zero hc) (momentum_sq_sum_pos p hp))
    (mul_nonneg (sq_nonneg m) (by positivity))

theorem energy_nonneg (p : Fin 3 → ℝ) (m c : ℝ) : 0 ≤ energy p m c := Real.sqrt_nonneg _

theorem energy_sq (p : Fin 3 → ℝ) (m c : ℝ) : energy p m c ^ 2 = dispersion p m c :=
  Real.sq_sqrt (dispersion_nonneg p m c)

theorem energy_pos (p : Fin 3 → ℝ) (m c : ℝ) (hgap : 0 < dispersion p m c) :
    0 < energy p m c := Real.sqrt_pos.mpr hgap

theorem energy_ne_zero (p : Fin 3 → ℝ) (m c : ℝ) (hgap : 0 < dispersion p m c) :
    energy p m c ≠ 0 := ne_of_gt (energy_pos p m c hgap)

/-- The positive branch is at least the signed rest coefficient; in particular
this is the usual rest-energy lower bound when the mass is nonnegative. -/
theorem rest_le_energy (p : Fin 3 → ℝ) (m c : ℝ) : m * c ^ 2 ≤ energy p m c := by
  apply Real.le_sqrt_of_sq_le
  rw [mass_coefficient, dispersion]
  exact le_add_of_nonneg_left (mul_nonneg (sq_nonneg c) (momentum_sq_sum_nonneg p))

/-- An explicit two-sided inverse, derived from the concrete dispersion law. -/
theorem hamiltonian_inverse (p : Fin 3 → ℝ) (m c : ℝ) (hgap : 0 < dispersion p m c) :
    (dispersion p m c)⁻¹ • hamiltonian p m c * hamiltonian p m c = 1 ∧
      hamiltonian p m c * ((dispersion p m c)⁻¹ • hamiltonian p m c) = 1 := by
  have h := scaledHamiltonian_inverse (hamiltonian p m c) (energy p m c)
    (energy_ne_zero p m c hgap) (by rw [energy_sq, hamiltonian_sq])
  simpa only [energy_sq] using h

/-- The energy sign of the actual Hamiltonian. Its involution proof is derived,
and the only external restriction is the positive dispersion gap. -/
def energyInvolution (p : Fin 3 → ℝ) (m c : ℝ) (hgap : 0 < dispersion p m c) :
    ChiralInvolution Mat8R :=
  energySignInvolution (hamiltonian p m c) (energy p m c) (energy_ne_zero p m c hgap)
    (by rw [energy_sq, hamiltonian_sq])

/-- The derived positive-energy projector. -/
def positiveProjector (p : Fin 3 → ℝ) (m c : ℝ) (hgap : 0 < dispersion p m c) : Mat8R :=
  (energyInvolution p m c hgap).Pleft

/-- The derived negative-energy projector. -/
def negativeProjector (p : Fin 3 → ℝ) (m c : ℝ) (hgap : 0 < dispersion p m c) : Mat8R :=
  (energyInvolution p m c hgap).Pright

theorem positiveProjector_eq (p : Fin 3 → ℝ) (m c : ℝ) (hgap : 0 < dispersion p m c) :
    positiveProjector p m c hgap =
      (1 / 2 : ℝ) • (1 + (energy p m c)⁻¹ • hamiltonian p m c) := rfl

theorem negativeProjector_eq (p : Fin 3 → ℝ) (m c : ℝ) (hgap : 0 < dispersion p m c) :
    negativeProjector p m c hgap =
      (1 / 2 : ℝ) • (1 - (energy p m c)⁻¹ • hamiltonian p m c) := rfl

@[simp] theorem positiveProjector_sq (p : Fin 3 → ℝ) (m c : ℝ)
    (hgap : 0 < dispersion p m c) :
    positiveProjector p m c hgap * positiveProjector p m c hgap = positiveProjector p m c hgap :=
  (energyInvolution p m c hgap).Pleft_idem

@[simp] theorem negativeProjector_sq (p : Fin 3 → ℝ) (m c : ℝ)
    (hgap : 0 < dispersion p m c) :
    negativeProjector p m c hgap * negativeProjector p m c hgap = negativeProjector p m c hgap :=
  (energyInvolution p m c hgap).Pright_idem

theorem positive_mul_negative (p : Fin 3 → ℝ) (m c : ℝ) (hgap : 0 < dispersion p m c) :
    positiveProjector p m c hgap * negativeProjector p m c hgap = 0 :=
  (energyInvolution p m c hgap).Pleft_mul_Pright

theorem negative_mul_positive (p : Fin 3 → ℝ) (m c : ℝ) (hgap : 0 < dispersion p m c) :
    negativeProjector p m c hgap * positiveProjector p m c hgap = 0 :=
  (energyInvolution p m c hgap).Pright_mul_Pleft

theorem positive_add_negative (p : Fin 3 → ℝ) (m c : ℝ) (hgap : 0 < dispersion p m c) :
    positiveProjector p m c hgap + negativeProjector p m c hgap = 1 :=
  (energyInvolution p m c hgap).Pleft_add_Pright

@[simp] theorem positiveProjector_transpose (p : Fin 3 → ℝ) (m c : ℝ)
    (hgap : 0 < dispersion p m c) :
    (positiveProjector p m c hgap)ᵀ = positiveProjector p m c hgap := by
  simp only [positiveProjector_eq, Matrix.transpose_smul, Matrix.transpose_add,
    Matrix.transpose_one, hamiltonian_transpose]

@[simp] theorem negativeProjector_transpose (p : Fin 3 → ℝ) (m c : ℝ)
    (hgap : 0 < dispersion p m c) :
    (negativeProjector p m c hgap)ᵀ = negativeProjector p m c hgap := by
  simp only [negativeProjector_eq, Matrix.transpose_smul, Matrix.transpose_sub,
    Matrix.transpose_one, hamiltonian_transpose]

/-- The positive sector is nontrivial at every positive gap. -/
theorem positiveProjector_trace (p : Fin 3 → ℝ) (m c : ℝ)
    (hgap : 0 < dispersion p m c) : Matrix.trace (positiveProjector p m c hgap) = 4 := by
  rw [positiveProjector_eq, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one,
    Matrix.trace_smul, hamiltonian_trace]
  norm_num

theorem negativeProjector_trace (p : Fin 3 → ℝ) (m c : ℝ)
    (hgap : 0 < dispersion p m c) : Matrix.trace (negativeProjector p m c hgap) = 4 := by
  rw [negativeProjector_eq, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_one,
    Matrix.trace_smul, hamiltonian_trace]
  norm_num

theorem positiveProjector_ne_zero (p : Fin 3 → ℝ) (m c : ℝ)
    (hgap : 0 < dispersion p m c) : positiveProjector p m c hgap ≠ 0 := by
  intro hzero
  have h := positiveProjector_trace p m c hgap
  rw [hzero, Matrix.trace_zero] at h
  norm_num at h

theorem negativeProjector_ne_zero (p : Fin 3 → ℝ) (m c : ℝ)
    (hgap : 0 < dispersion p m c) : negativeProjector p m c hgap ≠ 0 := by
  intro hzero
  have h := negativeProjector_trace p m c hgap
  rw [hzero, Matrix.trace_zero] at h
  norm_num at h

private theorem energy_smul_sign (p : Fin 3 → ℝ) (m c : ℝ)
    (hgap : 0 < dispersion p m c) :
    energy p m c • (energyInvolution p m c hgap).chi = hamiltonian p m c := by
  change energy p m c • ((energy p m c)⁻¹ • hamiltonian p m c) = _
  rw [smul_smul, mul_inv_cancel₀ (energy_ne_zero p m c hgap), one_smul]

theorem hamiltonian_mul_positive (p : Fin 3 → ℝ) (m c : ℝ)
    (hgap : 0 < dispersion p m c) :
    hamiltonian p m c * positiveProjector p m c hgap =
      energy p m c • positiveProjector p m c hgap := by
  rw [← energy_smul_sign p m c hgap, smul_mul_assoc]
  exact congrArg (fun A : Mat8R => energy p m c • A)
    (energyInvolution p m c hgap).chi_mul_Pleft

theorem hamiltonian_mul_negative (p : Fin 3 → ℝ) (m c : ℝ)
    (hgap : 0 < dispersion p m c) :
    hamiltonian p m c * negativeProjector p m c hgap =
      -(energy p m c) • negativeProjector p m c hgap := by
  rw [← energy_smul_sign p m c hgap, smul_mul_assoc]
  change energy p m c •
      ((energyInvolution p m c hgap).chi * (energyInvolution p m c hgap).Pright) = _
  rw [(energyInvolution p m c hgap).chi_mul_Pright, smul_neg, neg_smul]
  rfl

theorem positive_mul_hamiltonian (p : Fin 3 → ℝ) (m c : ℝ)
    (hgap : 0 < dispersion p m c) :
    positiveProjector p m c hgap * hamiltonian p m c =
      energy p m c • positiveProjector p m c hgap := by
  have h := congrArg Matrix.transpose (hamiltonian_mul_positive p m c hgap)
  simpa only [Matrix.transpose_mul, Matrix.transpose_smul, hamiltonian_transpose,
    positiveProjector_transpose] using h

theorem negative_mul_hamiltonian (p : Fin 3 → ℝ) (m c : ℝ)
    (hgap : 0 < dispersion p m c) :
    negativeProjector p m c hgap * hamiltonian p m c =
      -(energy p m c) • negativeProjector p m c hgap := by
  have h := congrArg Matrix.transpose (hamiltonian_mul_negative p m c hgap)
  simpa only [Matrix.transpose_mul, Matrix.transpose_smul, hamiltonian_transpose,
    negativeProjector_transpose] using h

/-- Ordered rectangular compression on positive columns returns the positive
dispersion branch times the actual Gram matrix. -/
theorem positive_compression {κ : Type*}
    (p : Fin 3 → ℝ) (m c : ℝ) (hgap : 0 < dispersion p m c)
    (W : Matrix (Fin 8) κ ℝ) (hW : positiveProjector p m c hgap * W = W) :
    Wᵀ * hamiltonian p m c * W = energy p m c • (Wᵀ * W) := by
  calc
    Wᵀ * hamiltonian p m c * W = Wᵀ * (hamiltonian p m c * W) := by rw [Matrix.mul_assoc]
    _ = Wᵀ * (hamiltonian p m c * (positiveProjector p m c hgap * W)) := by rw [hW]
    _ = Wᵀ * ((hamiltonian p m c * positiveProjector p m c hgap) * W) := by
      rw [Matrix.mul_assoc]
    _ = energy p m c • (Wᵀ * W) := by
      rw [hamiltonian_mul_positive, Matrix.smul_mul, Matrix.mul_smul, hW]

theorem positive_compression_of_orthonormal {κ : Type*} [DecidableEq κ]
    (p : Fin 3 → ℝ) (m c : ℝ) (hgap : 0 < dispersion p m c)
    (W : Matrix (Fin 8) κ ℝ) (hW : positiveProjector p m c hgap * W = W)
    (hGram : Wᵀ * W = 1) :
    Wᵀ * hamiltonian p m c * W = energy p m c • (1 : Matrix κ κ ℝ) := by
  rw [positive_compression p m c hgap W hW, hGram]

theorem hamiltonian_isHermitian (p : Fin 3 → ℝ) (m c : ℝ) :
    (hamiltonian p m c).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (hamiltonian_transpose p m c)

/-- Native Euclidean symmetry uses the positive definite inner product. -/
theorem hamiltonian_isSymmetric (p : Fin 3 → ℝ) (m c : ℝ) :
    (hamiltonian p m c).toEuclideanLin.IsSymmetric :=
  Matrix.isSymmetric_toEuclideanLin_iff.mpr (hamiltonian_isHermitian p m c)

/-- The actual Euclidean adjoint agrees with the Hamiltonian linear map. -/
theorem hamiltonian_adjoint (p : Fin 3 → ℝ) (m c : ℝ) :
    (hamiltonian p m c).toEuclideanLin.adjoint = (hamiltonian p m c).toEuclideanLin := by
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    (hamiltonian_isHermitian p m c).eq]

/-- A native symmetric projection, with idempotence transported by the matrix
representation rather than assumed in an additional structure. -/
theorem positiveProjector_isSymmetricProjection (p : Fin 3 → ℝ) (m c : ℝ)
    (hgap : 0 < dispersion p m c) :
    (positiveProjector p m c hgap).toEuclideanLin.IsSymmetricProjection := by
  constructor
  · change (positiveProjector p m c hgap).toEuclideanLin.comp
        (positiveProjector p m c hgap).toEuclideanLin = _
    have h := congrArg (fun A : Mat8R => A.toEuclideanLin) (positiveProjector_sq p m c hgap)
    simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same] using h
  · exact Matrix.isSymmetric_toEuclideanLin_iff.mpr
      (Matrix.isHermitian_iff_isSymm.mpr (positiveProjector_transpose p m c hgap))

theorem negativeProjector_isSymmetricProjection (p : Fin 3 → ℝ) (m c : ℝ)
    (hgap : 0 < dispersion p m c) :
    (negativeProjector p m c hgap).toEuclideanLin.IsSymmetricProjection := by
  constructor
  · change (negativeProjector p m c hgap).toEuclideanLin.comp
        (negativeProjector p m c hgap).toEuclideanLin = _
    have h := congrArg (fun A : Mat8R => A.toEuclideanLin) (negativeProjector_sq p m c hgap)
    simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same] using h
  · exact Matrix.isSymmetric_toEuclideanLin_iff.mpr
      (Matrix.isHermitian_iff_isSymm.mpr (negativeProjector_transpose p m c hgap))

/-- The actual range of the positive projector on real spinor coordinates. -/
def positiveRange (p : Fin 3 → ℝ) (m c : ℝ) (hgap : 0 < dispersion p m c) :
    Submodule ℝ (Fin 8 → ℝ) := LinearMap.range (Matrix.toLin' (positiveProjector p m c hgap))

/-- Nonvacuity of the actual positive range, derived from the trace-four matrix. -/
theorem exists_nonzero_mem_positiveRange (p : Fin 3 → ℝ) (m c : ℝ)
    (hgap : 0 < dispersion p m c) :
    ∃ u : Fin 8 → ℝ, u ∈ positiveRange p m c hgap ∧ u ≠ 0 := by
  classical
  have hlin : Matrix.toLin' (positiveProjector p m c hgap) ≠ 0 := by
    intro hzero
    apply positiveProjector_ne_zero p m c hgap
    apply Matrix.toLin'.injective
    simpa only [map_zero] using hzero
  obtain ⟨v, hv⟩ : ∃ v : Fin 8 → ℝ,
      Matrix.toLin' (positiveProjector p m c hgap) v ≠ 0 := by
    by_contra h
    apply hlin
    apply LinearMap.ext
    intro v
    change Matrix.toLin' (positiveProjector p m c hgap) v = 0
    by_contra hne
    exact h ⟨v, hne⟩
  exact ⟨Matrix.toLin' (positiveProjector p m c hgap) v, ⟨v, rfl⟩, hv⟩

theorem hamiltonian_mulVec_of_mem_positiveRange (p : Fin 3 → ℝ) (m c : ℝ)
    (hgap : 0 < dispersion p m c) (u : Fin 8 → ℝ)
    (hu : u ∈ positiveRange p m c hgap) :
    hamiltonian p m c *ᵥ u = energy p m c • u := by
  rcases hu with ⟨v, hv⟩
  change positiveProjector p m c hgap *ᵥ v = u at hv
  rw [← hv, Matrix.mulVec_mulVec, hamiltonian_mul_positive, Matrix.smul_mulVec]

/-- The constructed positive range is precisely the positive-energy kernel. -/
theorem mem_positiveRange_iff (p : Fin 3 → ℝ) (m c : ℝ)
    (hgap : 0 < dispersion p m c) (u : Fin 8 → ℝ) :
    u ∈ positiveRange p m c hgap ↔ hamiltonian p m c *ᵥ u = energy p m c • u := by
  constructor
  · exact hamiltonian_mulVec_of_mem_positiveRange p m c hgap u
  · intro hu
    refine ⟨u, ?_⟩
    change positiveProjector p m c hgap *ᵥ u = u
    rw [positiveProjector_eq, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec, hu, smul_smul, inv_mul_cancel₀ (energy_ne_zero p m c hgap), one_smul,
      ← two_smul ℝ u, smul_smul]
    norm_num

theorem positiveRange_eq_ker (p : Fin 3 → ℝ) (m c : ℝ)
    (hgap : 0 < dispersion p m c) :
    positiveRange p m c hgap =
      LinearMap.ker (Matrix.toLin' (hamiltonian p m c - energy p m c • (1 : Mat8R))) := by
  ext u
  rw [mem_positiveRange_iff, LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.sub_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero]

/-- Exact positive-range energy in the coordinate Euclidean pairing. -/
theorem positiveRange_energy (p : Fin 3 → ℝ) (m c : ℝ)
    (hgap : 0 < dispersion p m c) (u : Fin 8 → ℝ)
    (hu : u ∈ positiveRange p m c hgap) :
    dotProduct u (hamiltonian p m c *ᵥ u) = energy p m c * dotProduct u u := by
  rw [hamiltonian_mulVec_of_mem_positiveRange p m c hgap u hu, dotProduct_smul, smul_eq_mul]

theorem positiveRange_energy_nonneg (p : Fin 3 → ℝ) (m c : ℝ)
    (hgap : 0 < dispersion p m c) (u : Fin 8 → ℝ)
    (hu : u ∈ positiveRange p m c hgap) :
    0 ≤ dotProduct u (hamiltonian p m c *ᵥ u) := by
  rw [positiveRange_energy p m c hgap u hu]
  exact mul_nonneg (energy_nonneg p m c) (Finset.sum_nonneg fun i _ => mul_self_nonneg (u i))

theorem positiveRange_energy_pos (p : Fin 3 → ℝ) (m c : ℝ)
    (hgap : 0 < dispersion p m c) (u : Fin 8 → ℝ)
    (hu : u ∈ positiveRange p m c hgap) (hne : u ≠ 0) :
    0 < dotProduct u (hamiltonian p m c *ᵥ u) := by
  have hdot : dotProduct u u ≠ 0 := by
    intro hzero
    apply hne
    funext i
    have hi : u i * u i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (u j))).mp
        hzero i (Finset.mem_univ i)
    exact (mul_eq_zero.mp hi).elim id id
  have hdotpos : 0 < dotProduct u u :=
    lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)) hdot.symm
  rw [positiveRange_energy p m c hgap u hu]
  exact mul_pos (energy_pos p m c hgap) hdotpos

/-- The free positive-range quadratic energy obeys the signed rest bound. -/
theorem positiveRange_energy_ge_rest (p : Fin 3 → ℝ) (m c : ℝ)
    (hgap : 0 < dispersion p m c) (u : Fin 8 → ℝ)
    (hu : u ∈ positiveRange p m c hgap) :
    (m * c ^ 2) * dotProduct u u ≤ dotProduct u (hamiltonian p m c *ᵥ u) := by
  rw [positiveRange_energy p m c hgap u hu]
  exact mul_le_mul_of_nonneg_right (rest_le_energy p m c)
    (Finset.sum_nonneg fun i _ => mul_self_nonneg (u i))

@[simp] theorem kinetic_neg (p : Fin 3 → ℝ) (c : ℝ) : kinetic (-p) c = -kinetic p c := by
  simp [kinetic, mul_neg, neg_smul]

@[simp] theorem dispersion_neg (p : Fin 3 → ℝ) (m c : ℝ) :
    dispersion (-p) m c = dispersion p m c := by simp [dispersion]

@[simp] theorem energy_neg (p : Fin 3 → ℝ) (m c : ℝ) : energy (-p) m c = energy p m c := by
  simp only [energy, dispersion_neg]

theorem hamiltonian_sub_neg (p : Fin 3 → ℝ) (m c : ℝ) :
    hamiltonian p m c - hamiltonian (-p) m c = (2 : ℝ) • kinetic p c := by
  simp only [hamiltonian, kinetic_neg, two_smul]
  abel

/-- A fixed spinor cannot belong to both positive-energy fibers at opposite
nonzero momenta. A centroid condition is therefore weaker than an exact
momentum-dependent positive-energy restriction. -/
theorem eq_zero_of_common_positive_eigenvector (p : Fin 3 → ℝ) (m c : ℝ)
    (hp : p ≠ 0) (hc : c ≠ 0) (u : Fin 8 → ℝ)
    (hpos : hamiltonian p m c *ᵥ u = energy p m c • u)
    (hneg : hamiltonian (-p) m c *ᵥ u = energy (-p) m c • u) : u = 0 := by
  have htwice : (2 : ℝ) • (kinetic p c *ᵥ u) = 0 := by
    rw [← Matrix.smul_mulVec, ← hamiltonian_sub_neg p m c, Matrix.sub_mulVec,
      hpos, hneg, energy_neg, sub_self]
  have hkin : kinetic p c *ᵥ u = 0 :=
    (smul_eq_zero.mp htwice).resolve_left (by norm_num)
  have hsquare := congrArg (fun v : Fin 8 → ℝ => kinetic p c *ᵥ v) hkin
  rw [Matrix.mulVec_mulVec, kinetic_sq, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_zero] at hsquare
  exact (smul_eq_zero.mp hsquare).resolve_left
    (ne_of_gt (mul_pos (sq_pos_of_ne_zero hc) (momentum_sq_sum_pos p hp)))

end InfoGeometry.Physics.RealDiracHamiltonian
