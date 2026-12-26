/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Canonical.FaithfulModularDrazin
import InfoGeometry.Canonical.SouriauMaurerCartanQuantization

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Canonical.GradedModularKuboCurvature
open ModularLogarithmicMean FaithfulModularDrazin
open KleinEquivariantMaurerCartan KleinPinSpectralEquivariance
open GradedSpectralResolvent DrazinPeirceSpectralResolvent
open SouriauMaurerCartanQuantization Matrix

section Algebra
variable {R : Type*} [Ring R]

/-- A Drazin inverse fixes the regular component, but leaves the radical response
as independent data. Valid even when the radical is not semisimple. -/
theorem drazin_response_split {A : R} (D : DrazinWitness A) (B F : R)
    (h : A*F=B) : F = D.inverse*B + D.radical*F := by
  rw [← h, ← mul_assoc, ← D.commute, ← DrazinWitness.stable]
  rw [← add_mul, D.stable_add_radical, one_mul]

theorem drazin_semisimple_response {A : R} (D : DrazinWitness A) (B F : R)
    (h : A*F=B) (hQ : D.radical*F=D.radical) :
    F = D.inverse*B + D.radical := by
  rw [← hQ]
  exact drazin_response_split D B F h

theorem compressed_left_support (P A B : R) (hP : P*P=P) :
    P*compressedCurvature P A B = compressedCurvature P A B := by
  unfold compressedCurvature
  rw [mul_sub]
  simp only [← mul_assoc, hP]

theorem complementary_curvature_zero (P Q A B : R) (hQP : Q*P=0) :
    Q*compressedCurvature P A B = 0 := by
  unfold compressedCurvature
  rw [mul_sub]
  simp only [← mul_assoc, hQP, zero_mul, sub_self]

end Algebra

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem transport_add (U : (Matrix ι ι ℝ)ˣ) (A B : Matrix ι ι ℝ) :
    transport U (A+B) = transport U A + transport U B := by
  simp [transport, Matrix.mul_add, Matrix.add_mul]

theorem transport_sub (U : (Matrix ι ι ℝ)ˣ) (A B : Matrix ι ι ℝ) :
    transport U (A-B) = transport U A - transport U B := by
  simp [transport, Matrix.mul_sub, Matrix.sub_mul]

theorem transport_pow (U : (Matrix ι ι ℝ)ˣ) (A : Matrix ι ι ℝ) (n : ℕ) :
    transport U (A^n) = (transport U A)^n := by
  induction n with
  | zero => simp [transport_identity]
  | succ n ih => rw [pow_succ, ← transport_product, ih, pow_succ]

def transportDrazin (U : (Matrix ι ι ℝ)ˣ) (H : Matrix ι ι ℝ) (D : DrazinWitness H) :
    DrazinWitness (transport U H) where
  inverse := transport U D.inverse
  index := D.index
  commute := by rw [transport_product, transport_product, D.commute]
  reflexive := by rw [transport_product, transport_product, D.reflexive]
  power := by rw [← transport_pow, transport_product, D.power, transport_pow]

theorem transported_stable (U : (Matrix ι ι ℝ)ˣ) (H : Matrix ι ι ℝ) (D : DrazinWitness H) :
    (transportDrazin U H D).stable = transport U D.stable := by
  unfold DrazinWitness.stable transportDrazin
  exact transport_product U H D.inverse

theorem transported_radical (U : (Matrix ι ι ℝ)ˣ) (H : Matrix ι ι ℝ) (D : DrazinWitness H) :
    (transportDrazin U H D).radical = transport U D.radical := by
  rw [DrazinWitness.radical, transported_stable, DrazinWitness.radical, transport_sub, transport_identity]

theorem transport_compressed_curvature (U : (Matrix ι ι ℝ)ˣ) (P A B : Matrix ι ι ℝ) :
    compressedCurvature (transport U P) (transport U A) (transport U B) =
      transport U (compressedCurvature P A B) := by
  unfold compressedCurvature SouriauMaurerCartanQuantization.comm
  simp only [transport_sub, ← transport_product]

/-- The Drazin-corrected Kubo formula is equivariant in any invertible Liouville frame. -/
theorem kubo_drazin_transport (p : ι → ℝ) (U : (Matrix (Mode ι) (Mode ι) ℝ)ˣ) :
    transport U (kuboMatrix p) = transport U (rightWeight p) *
      ((transportDrazin U (generator p) (generatorDrazin p)).inverse *
        (transport U (delta p) - 1) +
        (transportDrazin U (generator p) (generatorDrazin p)).radical) := by
  rw [kubo_drazin_correspondence, transported_radical, transportDrazin]
  simp only [transport_add, transport_sub, transport_identity, ← transport_product]

/-- Weighted curvature on the active sector loses no response by the Drazin reduction. -/
theorem kubo_stable_curvature (p : ι → ℝ) (A B : Matrix (Mode ι) (Mode ι) ℝ) :
    kuboMatrix p * compressedCurvature (generatorDrazin p).stable A B =
      rightWeight p * (generatorDrazin p).inverse * (delta p - 1) *
        compressedCurvature (generatorDrazin p).stable A B := by
  rw [kubo_drazin_correspondence]
  rw [Matrix.mul_add, Matrix.add_mul, mul_assoc (rightWeight p) (generatorDrazin p).radical,
    complementary_curvature_zero _ _ _ _ (generatorDrazin p).radical_stable_zero, mul_zero, add_zero]
  simp only [mul_assoc]

/-- The zero-frequency projector retains the right-weight contribution. -/
theorem kubo_radical_curvature (p : ι → ℝ) (A B : Matrix (Mode ι) (Mode ι) ℝ) :
    kuboMatrix p * compressedCurvature (generatorDrazin p).radical A B =
      rightWeight p * compressedCurvature (generatorDrazin p).radical A B := by
  have hh := compressed_left_support (generatorDrazin p).radical A B (generatorDrazin p).radical_idempotent
  nth_rw 1 [← hh]
  rw [← mul_assoc, generator_radical, centralizer_response, ← generator_radical, mul_assoc, hh]

/-- Covariant transport of the response operator in an actual matrix derivation direction. -/
theorem kubo_MC_covariant (p : ι → ℝ) (U : (Matrix (Mode ι) (Mode ι) ℝ)ˣ)
    (D : Matrix (Mode ι) (Mode ι) ℝ →ₗ[ℝ] Matrix (Mode ι) (Mode ι) ℝ)
    (hD : Leibniz D) :
    covariant D U (transport U (kuboMatrix p)) =
      transport U (D (rightWeight p *
        ((generatorDrazin p).inverse * (delta p - 1) + (generatorDrazin p).radical))) := by
  rw [covariant_transport D hD, ← kubo_drazin_correspondence]

/-- A susceptibility-weighted curvature trace is not itself a Chern form. -/
def weightedCurvature (W P A B : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  W * compressedCurvature P A B

theorem weighted_curvature_transport (U : (Matrix ι ι ℝ)ˣ) (W P A B : Matrix ι ι ℝ) :
    weightedCurvature (transport U W) (transport U P) (transport U A) (transport U B) =
      transport U (weightedCurvature W P A B) := by
  unfold weightedCurvature
  rw [transport_compressed_curvature, transport_product]

theorem graded_weighted_curvature_equivariant
    (U : (Matrix ι ι ℝ)ˣ) (V : (Matrix κ κ ℝ)ˣ)
    (W P A B : Matrix ι ι ℝ) (W' P' A' B' : Matrix κ κ ℝ) :
    supertrace
      (weightedCurvature (transport U W) (transport U P) (transport U A) (transport U B))
      (weightedCurvature (transport V W') (transport V P') (transport V A') (transport V B')) =
    supertrace (weightedCurvature W P A B) (weightedCurvature W' P' A' B') := by
  rw [weighted_curvature_transport, weighted_curvature_transport, supertrace_transport]

theorem graded_weighted_curvature_swap
    (W P A B : Matrix ι ι ℝ) (W' P' A' B' : Matrix κ κ ℝ) :
    supertrace (weightedCurvature W' P' A' B') (weightedCurvature W P A B) =
      -supertrace (weightedCurvature W P A B) (weightedCurvature W' P' A' B') :=
  supertrace_swap _ _

end InfoGeometry.Canonical.GradedModularKuboCurvature
