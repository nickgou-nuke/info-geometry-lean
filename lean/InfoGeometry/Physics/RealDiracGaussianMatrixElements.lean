/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Physics.RealDiracHamiltonian
import InfoGeometry.Analysis.RealGaussianProductDerivatives
set_option autoImplicit false

/-!
# Actual differential Dirac matrix elements between real Gaussian spinors

The operator acts by coordinate derivatives on functions `ℝ³ → ℝ⁸` and uses
the concrete commuting real complex structure from `RealDiracHamiltonian`.
It is not represented as a bounded operator on all of `L²`. The Gaussian
overlap and first-derivative integrals are evaluated by their analytic owners.

These fixed-spinor envelopes are not asserted to lie in the positive-energy
subspace. Exact momentum-dependent projection changes the ansatz. Real
envelopes, arbitrary real spinors, and three independent positive precisions
are the complete scope of the integral formula below.
-/

noncomputable section

namespace InfoGeometry.Physics.RealDiracGaussianMatrixElements

open Matrix MeasureTheory
open InfoGeometry.Physics.RealDiracHamiltonian
open InfoGeometry.Analysis.RealGaussianPairIntegrals
open scoped BigOperators

local notation "Position" => Fin 3 → ℝ
local notation "Spinor" => Fin 8 → ℝ

/-- A real anisotropic envelope times a fixed real eight-coordinate spinor. -/
def packet (a r : Position) (u : Spinor) (x : Position) : Spinor :=
  productEnvelope a r x • u

/-- Componentwise derivative on the actual coordinate line. -/
def spinorDerivative (f : Position → Spinor) (i : Fin 3) (x : Position) : Spinor :=
  fun j => deriv (fun s : ℝ => f (Function.update x i s) j) (x i)

/-- The first-order real Dirac differential expression, on functions for which
the derivatives have the intended meaning. Differentiability is proved for packets. -/
def diracAction (m c ℏ : ℝ) (f : Position → Spinor) (x : Position) : Spinor :=
  (∑ i : Fin 3, (-(ℏ * c)) • ((alpha i * phase) *ᵥ spinorDerivative f i x)) +
    (m * c ^ 2) • (beta *ᵥ f x)

/-- Ordered real kinetic spinor pairing. -/
def kineticPairing (i : Fin 3) (u v : Spinor) : ℝ :=
  u ⬝ᵥ ((alpha i * phase) *ᵥ v)

/-- The real mass spinor pairing. -/
def massPairing (u v : Spinor) : ℝ := u ⬝ᵥ (beta *ᵥ v)

/-- Actual Lebesgue integral of the differential matrix element. -/
def matrixElement (a b r t : Position) (u v : Spinor) (m c ℏ : ℝ) : ℝ :=
  ∫ x : Position, packet a r u x ⬝ᵥ diracAction m c ℏ (packet b t v) x

theorem spinorDerivative_packet (a r : Position) (u : Spinor) (i : Fin 3) (x : Position) :
    spinorDerivative (packet a r u) i x =
      coordinateDerivative (productEnvelope a r) i x • u := by
  ext j
  have h := ((hasDerivAt_productEnvelope_coordinate a r x i).mul_const (u j)).deriv
  simpa only [spinorDerivative, packet, Pi.smul_apply, smul_eq_mul,
    coordinateDerivative_productEnvelope] using h

theorem diracAction_packet (a r : Position) (u : Spinor) (m c ℏ : ℝ) (x : Position) :
    diracAction m c ℏ (packet a r u) x =
      (∑ i : Fin 3, (-(ℏ * c) * coordinateDerivative (productEnvelope a r) i x) •
        ((alpha i * phase) *ᵥ u)) +
      (m * c ^ 2 * productEnvelope a r x) • (beta *ᵥ u) := by
  simp only [diracAction, spinorDerivative_packet, packet, mulVec_smul, smul_smul]

theorem packet_pairing_pointwise (a b r t : Position) (u v : Spinor)
    (m c ℏ : ℝ) (x : Position) :
    packet a r u x ⬝ᵥ diracAction m c ℏ (packet b t v) x =
      (∑ i : Fin 3, (-(ℏ * c)) *
        (productEnvelope a r x * coordinateDerivative (productEnvelope b t) i x) *
          kineticPairing i u v) +
      (m * c ^ 2) * (productEnvelope a r x * productEnvelope b t x) * massPairing u v := by
  simp only [diracAction_packet, packet, dotProduct_add, dotProduct_sum,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, kineticPairing, massPairing]
  refine congrArg₂ (· + ·) ?_ ?_
  · apply Finset.sum_congr rfl
    intro i _
    ring
  · ring

theorem integrable_matrixElement {a b : Position}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (r t : Position) (u v : Spinor) (m c ℏ : ℝ) :
    Integrable (fun x : Position =>
      packet a r u x ⬝ᵥ diracAction m c ℏ (packet b t v) x) := by
  simp_rw [packet_pairing_pointwise]
  have hk (i : Fin 3) : Integrable (fun x : Position => (-(ℏ * c)) *
      (productEnvelope a r x * coordinateDerivative (productEnvelope b t) i x) *
        kineticPairing i u v) :=
    ((integrable_product_pair_derivative ha hb r t i).const_mul (-(ℏ * c))).mul_const _
  have hm : Integrable (fun x : Position => (m * c ^ 2) *
      (productEnvelope a r x * productEnvelope b t x) * massPairing u v) :=
    ((integrable_product_pair ha hb r t).const_mul (m * c ^ 2)).mul_const _
  exact Integrable.add (integrable_finsetSum (Finset.univ : Finset (Fin 3)) (fun i _ => hk i)) hm

/-- Evaluated three-dimensional first-order Dirac matrix element. All order
of the genuine matrix factors `αᵢ J` is retained. -/
theorem matrixElement_eq {a b : Position}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (r t : Position) (u v : Spinor) (m c ℏ : ℝ) :
    matrixElement a b r t u v m c ℏ =
      productOverlap a b r t *
        ((m * c ^ 2) * massPairing u v -
          (ℏ * c) * ∑ i : Fin 3,
            (a i * b i * (t i - r i) / (a i + b i)) * kineticPairing i u v) := by
  unfold matrixElement
  simp_rw [packet_pairing_pointwise]
  have hk (i : Fin 3) : Integrable (fun x : Position => (-(ℏ * c)) *
      (productEnvelope a r x * coordinateDerivative (productEnvelope b t) i x) *
        kineticPairing i u v) :=
    ((integrable_product_pair_derivative ha hb r t i).const_mul (-(ℏ * c))).mul_const _
  have hm : Integrable (fun x : Position => (m * c ^ 2) *
      (productEnvelope a r x * productEnvelope b t x) * massPairing u v) :=
    ((integrable_product_pair ha hb r t).const_mul (m * c ^ 2)).mul_const _
  rw [integral_add (integrable_finsetSum _ (fun i _ => hk i)) hm,
    integral_finsetSum _ (fun i _ => hk i)]
  simp_rw [integral_mul_const, integral_const_mul,
    integral_product_pair_derivative ha hb, integral_product_pair ha hb]
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  ring

theorem kinetic_matrix_transpose (i : Fin 3) :
    (alpha i * phase)ᵀ = -(alpha i * phase) := by
  rw [transpose_mul, phase_transpose, alpha_transpose, neg_mul, ← alpha_comm_phase]

theorem kinetic_matrix_sq (i : Fin 3) :
    (alpha i * phase) * (alpha i * phase) = -(1 : Matrix (Fin 8) (Fin 8) ℝ) := by
  calc
    _ = alpha i * (phase * alpha i) * phase := by noncomm_ring
    _ = (alpha i * alpha i) * (phase * phase) := by
      rw [← alpha_comm_phase]
      noncomm_ring
    _ = -(1 : Matrix (Fin 8) (Fin 8) ℝ) := by rw [alpha_sq, phase_sq, one_mul]

theorem kineticPairing_skew (i : Fin 3) (u v : Spinor) :
    kineticPairing i u v = -kineticPairing i v u := by
  have h := dotProduct_transpose_mulVec (alpha i * phase) u v
  rw [kinetic_matrix_transpose, neg_mulVec, dotProduct_neg] at h
  unfold kineticPairing
  linarith

theorem kineticPairing_self (i : Fin 3) (u : Spinor) : kineticPairing i u u = 0 := by
  have h := kineticPairing_skew i u u
  linarith

theorem massPairing_symm (u v : Spinor) : massPairing u v = massPairing v u := by
  have h := dotProduct_transpose_mulVec beta u v
  simpa only [beta_transpose, massPairing] using h

/-- The derivative integral and spinor factor both change sign, so the actual
real differential matrix element is symmetric under exchange of packets. -/
theorem matrixElement_symm {a b : Position}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (r t : Position) (u v : Spinor) (m c ℏ : ℝ) :
    matrixElement a b r t u v m c ℏ = matrixElement b a t r v u m c ℏ := by
  have hterms : (∑ i : Fin 3,
      (a i * b i * (t i - r i) / (a i + b i)) * kineticPairing i u v) =
      ∑ i : Fin 3,
        (b i * a i * (r i - t i) / (b i + a i)) * kineticPairing i v u := by
    apply Finset.sum_congr rfl
    intro i _
    rw [kineticPairing_skew i u v]
    ring
  rw [matrixElement_eq ha hb, matrixElement_eq hb ha,
    productOverlap_symm ha hb, massPairing_symm u v, hterms]

/-- Distinct spinor directions exhibit a nonzero kinetic factor whenever `u ≠ 0`. -/
theorem kineticPairing_rotated (i : Fin 3) (u : Spinor) :
    kineticPairing i u (-((alpha i * phase) *ᵥ u)) = u ⬝ᵥ u := by
  unfold kineticPairing
  rw [mulVec_neg, mulVec_mulVec, kinetic_matrix_sq, neg_mulVec, one_mulVec, neg_neg]

/-- A concrete separated-center family with nonzero mixed kinetic matrix element.
The massless differential example is not a positive-energy packet assertion. -/
theorem mixed_matrixElement_negative (u : Spinor) (hu : u ≠ 0) :
    matrixElement (fun _ => 1) (fun _ => 1) (fun _ => 0) ![1, 0, 0]
      u (-((alpha 0 * phase) *ᵥ u)) 0 1 1 < 0 := by
  rw [matrixElement_eq (a := fun _ => 1) (b := fun _ => 1)
    (fun _ => by norm_num) (fun _ => by norm_num)]
  have hsum :
      (∑ i : Fin 3,
        (1 * 1 * (![1, 0, 0] i - 0) / (1 + 1)) *
          kineticPairing i u (-((alpha 0 * phase) *ᵥ u))) =
        (1 / 2) * (u ⬝ᵥ u) := by
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
    rw [kineticPairing_rotated]
    have hlast : (![0, 0] : Fin 2 → ℝ) (Fin.succ 0) = 0 := rfl
    simp only [Function.comp_apply, hlast]
    ring_nf
  rw [hsum]
  have hS := productOverlap_pos (a := fun _ => 1) (b := fun _ => 1)
    (fun _ : Fin 3 => by norm_num)
    (fun _ : Fin 3 => by norm_num) (fun _ => 0) ![1, 0, 0]
  have hnorm : 0 < u ⬝ᵥ u := lt_of_le_of_ne
    (Finset.sum_nonneg (fun i _ => mul_self_nonneg (u i)))
    (Ne.symm (dotProduct_self_eq_zero.not.mpr hu))
  have hhalf :
      productOverlap (fun _ => 1) (fun _ => 1) (fun _ => 0) ![1, 0, 0] *
          (-(1 / 2 : ℝ) * (u ⬝ᵥ u)) < 0 := by
    have hpos : 0 < (1 / 2 : ℝ) * (u ⬝ᵥ u) :=
      mul_pos (by norm_num) hnorm
    have hneg : -(1 / 2 : ℝ) * (u ⬝ᵥ u) < 0 := by
      rw [neg_mul]
      exact neg_lt_zero.mpr hpos
    exact mul_neg_of_pos_of_neg hS hneg
  simpa [sub_eq_add_neg, mul_assoc, mul_comm, mul_left_comm] using hhalf

end InfoGeometry.Physics.RealDiracGaussianMatrixElements
