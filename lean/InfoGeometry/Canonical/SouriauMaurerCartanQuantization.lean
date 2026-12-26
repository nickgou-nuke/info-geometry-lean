/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Canonical.KleinPinSpectralEquivariance
import InfoGeometry.Canonical.DrazinPeirceSpectralResolvent

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Canonical.SouriauMaurerCartanQuantization
open GradedSpectralResolvent KleinEquivariantMaurerCartan KleinPinSpectralEquivariance
open DrazinPeirceSpectralResolvent Matrix
open InfoGeometry.Canonical.KleinPresentedGroup
open InfoGeometry.Canonical.KleinPinProjectiveLift

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def frameBer (E : Matrix ι ι ℝ) (O : Matrix κ κ ℝ) : ℝ := E.det / O.det

/-- Graded infinitesimal determinant-line quantization on a certified regular frame. -/
theorem frame_ber_jacobi (E dE : Matrix ι ι ℝ) (O dO : Matrix κ κ ℝ)
    (CE : InverseCertificate E) (CO : InverseCertificate O) :
    HasDerivAt (fun t : ℝ => frameBer (E+t • dE) (O+t • dO))
      (frameBer E O * supertrace (CE.inverse*dE) (CO.inverse*dO)) 0 := by
  have h := (jacobi_affine E dE CE).div (jacobi_affine O dO CO) (by
    simpa using CO.det_ne_zero)
  convert h using 1
  · rfl
  · unfold frameBer supertrace
    simp only [zero_smul, add_zero]
    field_simp [CO.det_ne_zero]

theorem frame_ber_logDerivative (E dE : Matrix ι ι ℝ) (O dO : Matrix κ κ ℝ)
    (CE : InverseCertificate E) (CO : InverseCertificate O) :
    deriv (fun t : ℝ => frameBer (E+t • dE) (O+t • dO)) 0 / frameBer E O =
      supertrace (CE.inverse*dE) (CO.inverse*dO) := by
  rw [(frame_ber_jacobi E dE O dO CE CO).deriv]
  have h : frameBer E O ≠ 0 := div_ne_zero CE.det_ne_zero CO.det_ne_zero
  field_simp [h]

def gradedConnection
    (D : Matrix ι ι ℝ →ₗ[ℝ] Matrix ι ι ℝ)
    (E : Matrix κ κ ℝ →ₗ[ℝ] Matrix κ κ ℝ)
    (U : (Matrix ι ι ℝ)ˣ) (V : (Matrix κ κ ℝ)ˣ) : ℝ :=
  supertrace (theta D U) (theta E V)

theorem graded_connection_gauge_product
    (D : Matrix ι ι ℝ →ₗ[ℝ] Matrix ι ι ℝ) (hD : Leibniz D)
    (E : Matrix κ κ ℝ →ₗ[ℝ] Matrix κ κ ℝ) (hE : Leibniz E)
    (U U' : (Matrix ι ι ℝ)ˣ) (V V' : (Matrix κ κ ℝ)ˣ) :
    gradedConnection D E (U*U') (V*V') =
      gradedConnection D E U V + gradedConnection D E U' V' := by
  unfold gradedConnection supertrace
  rw [theta_product D hD, theta_product E hE, Matrix.trace_add, Matrix.trace_add]
  unfold transport
  rw [Matrix.trace_units_conj', Matrix.trace_units_conj']
  abel

theorem graded_connection_projective
    (D : Matrix ι ι ℝ →ₗ[ℝ] Matrix ι ι ℝ) (hD : Leibniz D)
    (E : Matrix κ κ ℝ →ₗ[ℝ] Matrix κ κ ℝ) (hE : Leibniz E)
    (U : ProjectiveLift (Matrix ι ι ℝ)ˣ) (V : ProjectiveLift (Matrix κ κ ℝ)ˣ)
    (hu : ∀ t, D ↑(U.z t) = 0) (hv : ∀ t, E ↑(V.z t) = 0)
    (g h : KleinGroup) :
    gradedConnection D E (U.U (g*h)) (V.U (g*h)) =
      gradedConnection D E (U.U g) (V.U g) + gradedConnection D E (U.U h) (V.U h) := by
  unfold gradedConnection supertrace
  rw [trace_projective_MC D hD U hu, trace_projective_MC E hE V hv]
  abel

theorem graded_MC_flat
    (D D' : Matrix ι ι ℝ →ₗ[ℝ] Matrix ι ι ℝ) (hD : Leibniz D) (hD' : Leibniz D')
    (E E' : Matrix κ κ ℝ →ₗ[ℝ] Matrix κ κ ℝ) (hE : Leibniz E) (hE' : Leibniz E')
    (U : (Matrix ι ι ℝ)ˣ) (V : (Matrix κ κ ℝ)ˣ) :
    supertrace (curvature D D' U) (curvature E E' V) = 0 := by
  rw [maurerCartan_flat D D' hD hD', maurerCartan_flat E E' hE hE']
  simp [supertrace]

/-- Covariant Lax differentiation of a transported modular commutator. -/
theorem modular_commutator_covariant
    (D : Matrix ι ι ℝ →ₗ[ℝ] Matrix ι ι ℝ) (hD : Leibniz D)
    (U : (Matrix ι ι ℝ)ˣ) (K B : Matrix ι ι ℝ) :
    covariant D U (transport U K * transport U B - transport U B * transport U K) =
      transport U (D K * B + K * D B - D B * K - B * D K) := by
  rw [transport_product, transport_product]
  have ht : transport U (K*B) - transport U (B*K) = transport U (K*B-B*K) := by
    simp [transport, Matrix.mul_sub, Matrix.sub_mul]
  rw [ht, covariant_transport D hD, map_sub, hD, hD]
  congr 1
  abel

section ConnectionAction
variable {R : Type*} [Ring R] [Algebra ℝ R]

/-- Covariant left connection on the regular module. -/
def connectionAction (D : R →ₗ[ℝ] R) (a : R) (x : R) : R := D x + a*x

theorem connection_action_commutator (D E : R →ₗ[ℝ] R) (hD : Leibniz D) (hE : Leibniz E)
    (a b c x : R) :
    connectionAction D a (connectionAction E b x) -
      connectionAction E b (connectionAction D a x) -
      connectionAction (D.comp E - E.comp D) c x =
      (D b - E a - c + a*b - b*a)*x := by
  unfold connectionAction
  simp only [map_add, LinearMap.sub_apply, LinearMap.comp_apply]
  rw [hD b x, hE a x]
  noncomm_ring

/-- The Maurer--Cartan connection acts as an exact representation of the
derivation bracket before projection; there is no central defect locally. -/
theorem flat_MC_action_bracket (D E : R →ₗ[ℝ] R) (hD : Leibniz D) (hE : Leibniz E)
    (U : Rˣ) (x : R) :
    connectionAction D (theta D U) (connectionAction E (theta E U) x) -
      connectionAction E (theta E U) (connectionAction D (theta D U) x) =
      connectionAction (D.comp E - E.comp D) (theta (D.comp E - E.comp D) U) x := by
  apply sub_eq_zero.mp
  rw [connection_action_commutator D E hD hE]
  change curvature D E U * x = 0
  rw [maurerCartan_flat D E hD hE, zero_mul]

end ConnectionAction

section Peirce
variable {R : Type*} [Ring R]
def comm (A B : R) : R := A*B-B*A
def compressedCurvature (P A B : R) : R :=
  P*comm A P*comm B P*P - P*comm B P*comm A P*P

/-- Off-diagonal Peirce transport is exactly the projected curvature,
even when the full frame connection is flat. -/
theorem peirce_curvature (P A B : R) (hP : P*P = P) :
    compressedCurvature P A B =
      P*B*(1-P)*A*P - P*A*(1-P)*B*P := by
  unfold compressedCurvature comm
  have hc (x : R) : P*(P*x) = P*x := by rw [← mul_assoc, hP]
  noncomm_ring
  simp only [hc, hP]
  abel

theorem drazin_peirce_curvature (H : R) (D : DrazinWitness H) (A B : R) :
    compressedCurvature D.stable A B =
      D.stable*B*D.radical*A*D.stable - D.stable*A*D.radical*B*D.stable :=
  peirce_curvature D.stable A B D.stable_idempotent

end Peirce

end InfoGeometry.Canonical.SouriauMaurerCartanQuantization
