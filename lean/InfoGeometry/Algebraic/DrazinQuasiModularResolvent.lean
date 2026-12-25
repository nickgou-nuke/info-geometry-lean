/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import InfoGeometry.Algebraic.GoldstoneThoulessValatinDrazin
import InfoGeometry.OperatorAlgebra.OperatorSiegelHomogeneousSpace
import InfoGeometry.OperatorAlgebra.SquareZeroPolynomial
import InfoGeometry.PureMath.OperatorQuasiModularDerivations

set_option autoImplicit false

/-!
# Drazin radical resolvent truncation

This module connects the canonical index-at-most-two Drazin splitting to the
square-zero inverse perturbation identity.  The operator carrier is the actual
endomorphism ring `Module.End 𝕜 V`; no commutative matrix surrogate is used.
The two-sided inverse of the core denominator is explicit input, so this
identity does not assert invertibility at a singular or boundary point.
-/

namespace InfoGeometry.Algebraic.DrazinQuasiModularResolvent

open InfoGeometry.Algebraic.GoldstoneThoulessValatinDrazin

variable {𝕜 : Type*} [CommRing 𝕜]
variable {V : Type*} [AddCommGroup V] [Module 𝕜 V]

/-- Evaluating a scalar polynomial on an index-at-most-two Drazin operator
splits into its value on the core plus the formal derivative applied to the
radical.  This is an identity in the full endomorphism ring; it uses the
Drazin cross-products `M_core * N_rad = N_rad * M_core = 0`. -/
theorem polynomial_aeval_drazin_split
    (D : Index2Drazin 𝕜 V) (p : Polynomial 𝕜) :
    Polynomial.aeval D.M p =
      Polynomial.aeval D.Mcore p +
        Polynomial.aeval D.Mcore p.derivative * D.Nrad := by
  have hcomm : Commute D.Mcore D.Nrad := by
    change D.Mcore * D.Nrad = D.Nrad * D.Mcore
    calc
      D.Mcore * D.Nrad = 0 := by
        simpa only [Module.End.mul_eq_comp] using D.Mcore_comp_Nrad
      _ = D.Nrad * D.Mcore := by
        symm
        simpa only [Module.End.mul_eq_comp] using D.Nrad_comp_Mcore
  have hrad : D.Nrad * D.Nrad = 0 := by
    simpa only [Module.End.mul_eq_comp] using D.Nrad_sq_eq_zero
  rw [D.M_eq_Mcore_add_Nrad]
  exact OperatorAlgebra.SquareZeroPolynomial.aeval_add_of_commute_sq_zero
    p hcomm hrad

/-- The coefficient of the Drazin radical in polynomial evaluation is the
linear coefficient of `p`.  The general square-zero expansion first gives
`p.derivative(Mcore) * Nrad`; the cross-annihilation `Mcore * Nrad = 0`
reduces that expression to `p.derivative.eval 0 • Nrad`. -/
theorem polynomial_aeval_drazin_first_coefficient
    (D : Index2Drazin 𝕜 V) (p : Polynomial 𝕜) :
    Polynomial.aeval D.M p =
      Polynomial.aeval D.Mcore p +
        algebraMap 𝕜 (Module.End 𝕜 V) (p.derivative.eval 0) * D.Nrad := by
  have hcore : D.Mcore * D.Nrad = 0 := by
    simpa only [Module.End.mul_eq_comp] using D.Mcore_comp_Nrad
  calc
    Polynomial.aeval D.M p =
        Polynomial.aeval D.Mcore p +
          Polynomial.aeval D.Mcore p.derivative * D.Nrad :=
      polynomial_aeval_drazin_split D p
    _ = Polynomial.aeval D.Mcore p +
          algebraMap 𝕜 (Module.End 𝕜 V) (p.derivative.eval 0) * D.Nrad := by
      rw [OperatorAlgebra.SquareZeroPolynomial.aeval_mul_of_mul_eq_zero
        p.derivative hcore]

/-- On the canonical Drazin core/radical split, a scalar-affine core operator
`c M_core + d` commutes with `c N_rad`.  The proof uses both cross-vanishing
identities of the Drazin owner and centrality of scalars in `Module.End`. -/
theorem core_denominator_commutes_radical
    (D : Index2Drazin 𝕜 V) (c d : 𝕜) :
    (algebraMap 𝕜 (Module.End 𝕜 V) c * D.Mcore +
      algebraMap 𝕜 (Module.End 𝕜 V) d) * D.Nrad =
    D.Nrad * (algebraMap 𝕜 (Module.End 𝕜 V) c * D.Mcore +
      algebraMap 𝕜 (Module.End 𝕜 V) d) := by
  have hZN : D.Mcore * D.Nrad = 0 := by
    simpa only [Module.End.mul_eq_comp] using D.Mcore_comp_Nrad
  have hNZ : D.Nrad * D.Mcore = 0 := by
    simpa only [Module.End.mul_eq_comp] using D.Nrad_comp_Mcore
  have hcd : algebraMap 𝕜 (Module.End 𝕜 V) d * D.Nrad =
      D.Nrad * algebraMap 𝕜 (Module.End 𝕜 V) d := Algebra.commutes d D.Nrad
  have hcc : algebraMap 𝕜 (Module.End 𝕜 V) c * D.Nrad =
      D.Nrad * algebraMap 𝕜 (Module.End 𝕜 V) c := Algebra.commutes c D.Nrad
  have hczero : D.Nrad *
      (algebraMap 𝕜 (Module.End 𝕜 V) c * D.Mcore) = 0 := by
    calc
      D.Nrad * (algebraMap 𝕜 (Module.End 𝕜 V) c * D.Mcore) =
          (D.Nrad * algebraMap 𝕜 (Module.End 𝕜 V) c) * D.Mcore := by noncomm_ring
      _ = (algebraMap 𝕜 (Module.End 𝕜 V) c * D.Nrad) * D.Mcore := by rw [hcc.symm]
      _ = algebraMap 𝕜 (Module.End 𝕜 V) c * (D.Nrad * D.Mcore) := by noncomm_ring
      _ = 0 := by rw [hNZ, mul_zero]
  calc
    (algebraMap 𝕜 (Module.End 𝕜 V) c * D.Mcore +
        algebraMap 𝕜 (Module.End 𝕜 V) d) * D.Nrad =
      algebraMap 𝕜 (Module.End 𝕜 V) c * (D.Mcore * D.Nrad) +
        algebraMap 𝕜 (Module.End 𝕜 V) d * D.Nrad := by noncomm_ring
    _ = D.Nrad * (algebraMap 𝕜 (Module.End 𝕜 V) c * D.Mcore +
        algebraMap 𝕜 (Module.End 𝕜 V) d) := by
      rw [hZN, mul_zero, zero_add, hcd]
      rw [mul_add, hczero, zero_add]

/-- The resolvent-weighted commutator of the canonical Drazin radical is a
genuine Hochschild 1-cocycle in the conjugated bimodule determined by the
core resolvent. The coefficient is supplied as a unit of the endomorphism ring;
this is exactly the condition needed to define the left conjugation action. -/
theorem drazin_radical_resolvent_twisted_cocycle
    (D : Index2Drazin 𝕜 V) (c d : 𝕜) (U : Module.End 𝕜 V)
    (cunit : (Module.End 𝕜 V)ˣ)
    (hcunit : (cunit : Module.End 𝕜 V) = algebraMap 𝕜 (Module.End 𝕜 V) c)
    (hUL : U * (algebraMap 𝕜 (Module.End 𝕜 V) c * D.Mcore +
        algebraMap 𝕜 (Module.End 𝕜 V) d) = 1)
    (hUR : (algebraMap 𝕜 (Module.End 𝕜 V) c * D.Mcore +
        algebraMap 𝕜 (Module.End 𝕜 V) d) * U = 1)
    (x y : Module.End 𝕜 V) :
    let Uunit : (Module.End 𝕜 V)ˣ :=
      Units.mk U (algebraMap 𝕜 (Module.End 𝕜 V) c * D.Mcore +
        algebraMap 𝕜 (Module.End 𝕜 V) d) hUL hUR
    InfoGeometry.PureMath.OperatorQuasiModularDerivations.twistedHochschildD1
      (Uunit * cunit) Uunit
      (fun z => U * algebraMap 𝕜 (Module.End 𝕜 V) c *
        (D.Nrad * z - z * D.Nrad) * U) x y = 0 := by
  intro Uunit
  have hUunit : (Uunit : Module.End 𝕜 V) = U := rfl
  have hleft : ((Uunit * cunit : (Module.End 𝕜 V)ˣ) : Module.End 𝕜 V) =
      U * algebraMap 𝕜 (Module.End 𝕜 V) c := by
    rw [Units.val_mul, hUunit, hcunit]
  open InfoGeometry.PureMath.OperatorQuasiModularDerivations in
  exact bimodule_hochschild_cocycle_is_twisted_cocycle
      U (algebraMap 𝕜 (Module.End 𝕜 V) c) D.Nrad (Uunit * cunit) Uunit
      hleft hUunit x y

/-- An inverse of a core denominator commutes with the Drazin radical when
the denominator itself commutes with that radical. -/
theorem inverse_commutes_radical
    {A N U : Module.End 𝕜 V}
    (hUA : U * A = 1) (hAU : A * U = 1) (hAN : A * N = N * A) :
    U * N = N * U := by
  calc
    U * N = U * N * (A * U) := by rw [hAU]; noncomm_ring
    _ = U * (N * A) * U := by noncomm_ring
    _ = U * (A * N) * U := by rw [hAN]
    _ = (U * A) * N * U := by noncomm_ring
    _ = N * U := by rw [hUA]; noncomm_ring

/-- The first-order inverse expression is a two-sided inverse of the
scalar-affine core denominator perturbed by the actual radical operator from
the index-at-most-two Drazin splitting. -/
theorem drazin_radical_resolvent_is_inverse
    (D : Index2Drazin 𝕜 V) (c d : 𝕜) (U : Module.End 𝕜 V)
    (hUL : U * (algebraMap 𝕜 (Module.End 𝕜 V) c * D.Mcore +
        algebraMap 𝕜 (Module.End 𝕜 V) d) = 1)
    (hUR : (algebraMap 𝕜 (Module.End 𝕜 V) c * D.Mcore +
        algebraMap 𝕜 (Module.End 𝕜 V) d) * U = 1) :
    (U - U * (algebraMap 𝕜 (Module.End 𝕜 V) c * D.Nrad) * U) *
        ((algebraMap 𝕜 (Module.End 𝕜 V) c * D.Mcore +
          algebraMap 𝕜 (Module.End 𝕜 V) d) +
          algebraMap 𝕜 (Module.End 𝕜 V) c * D.Nrad) = 1 ∧
    ((algebraMap 𝕜 (Module.End 𝕜 V) c * D.Mcore +
        algebraMap 𝕜 (Module.End 𝕜 V) d) +
        algebraMap 𝕜 (Module.End 𝕜 V) c * D.Nrad) *
        (U - U * (algebraMap 𝕜 (Module.End 𝕜 V) c * D.Nrad) * U) = 1 := by
  let A : Module.End 𝕜 V :=
    algebraMap 𝕜 (Module.End 𝕜 V) c * D.Mcore +
      algebraMap 𝕜 (Module.End 𝕜 V) d
  let K : Module.End 𝕜 V := algebraMap 𝕜 (Module.End 𝕜 V) c * D.Nrad
  have hNN : D.Nrad * D.Nrad = 0 := by
    simpa only [Module.End.mul_eq_comp] using D.Nrad_sq_eq_zero
  have hAN : A * D.Nrad = D.Nrad * A := by
    dsimp [A]
    exact core_denominator_commutes_radical D c d
  have hUN : U * D.Nrad = D.Nrad * U :=
    inverse_commutes_radical hUL hUR hAN
  have hcN : algebraMap 𝕜 (Module.End 𝕜 V) c * D.Nrad =
      D.Nrad * algebraMap 𝕜 (Module.End 𝕜 V) c := Algebra.commutes c D.Nrad
  have hcU : algebraMap 𝕜 (Module.End 𝕜 V) c * U =
      U * algebraMap 𝕜 (Module.End 𝕜 V) c := Algebra.commutes c U
  have hNUN : D.Nrad * U * D.Nrad = 0 := by
    calc
      D.Nrad * U * D.Nrad = U * D.Nrad * D.Nrad := by
        rw [hUN.symm]
      _ = U * (D.Nrad * D.Nrad) := by noncomm_ring
      _ = 0 := by rw [hNN, mul_zero]
  have hleft :
      (U - U * (algebraMap 𝕜 (Module.End 𝕜 V) c * D.Nrad) * U) *
        (A + K) = 1 := by
    simpa [A, K] using
      InfoGeometry.PureMath.OperatorQuasiModularDerivations.noncomm_perturbation_inv_left
        hcU hcN (by simpa [A] using hUL) hNUN
  have hright : (A + K) *
      (U - U * (algebraMap 𝕜 (Module.End 𝕜 V) c * D.Nrad) * U) = 1 := by
    simpa [A, K] using
      InfoGeometry.PureMath.OperatorQuasiModularDerivations.noncomm_perturbation_inv_right
        hcU hcN (by simpa [A] using hUR) hNUN
  simpa [A, K] using And.intro hleft hright

/-- Any right inverse of the perturbed denominator equals the exact
first-order expression obtained from the canonical Drazin radical. -/
theorem drazin_radical_inverse_truncated
    (D : Index2Drazin 𝕜 V) (c d : 𝕜) (U Vpert : Module.End 𝕜 V)
    (hUL : U * (algebraMap 𝕜 (Module.End 𝕜 V) c * D.Mcore +
        algebraMap 𝕜 (Module.End 𝕜 V) d) = 1)
    (hUR : (algebraMap 𝕜 (Module.End 𝕜 V) c * D.Mcore +
        algebraMap 𝕜 (Module.End 𝕜 V) d) * U = 1)
    (hpert : ((algebraMap 𝕜 (Module.End 𝕜 V) c * D.Mcore +
        algebraMap 𝕜 (Module.End 𝕜 V) d) +
        algebraMap 𝕜 (Module.End 𝕜 V) c * D.Nrad) * Vpert = 1) :
    Vpert = U - U * (algebraMap 𝕜 (Module.End 𝕜 V) c * D.Nrad) * U := by
  let A : Module.End 𝕜 V :=
    algebraMap 𝕜 (Module.End 𝕜 V) c * D.Mcore +
      algebraMap 𝕜 (Module.End 𝕜 V) d
  let K : Module.End 𝕜 V := algebraMap 𝕜 (Module.End 𝕜 V) c * D.Nrad
  have hAV : (A + K) * Vpert = 1 := by
    simpa [A, K] using hpert
  have hpair := drazin_radical_resolvent_is_inverse D c d U hUL hUR
  calc
    Vpert = 1 * Vpert := by simp
    _ = ((U - U * K * U) * (A + K)) * Vpert := by rw [hpair.1]
    _ = (U - U * K * U) * ((A + K) * Vpert) := by rw [mul_assoc]
    _ = U - U * K * U := by rw [hAV]; simp

section MöbiusTangent

variable {K : Type*} [Field K]
variable {W : Type*} [AddCommGroup W] [Module K W]

/-- Exact first-order Möbius variation on the canonical core/radical
decomposition of an index-at-most-two Drazin endomorphism.  The determinant
condition is `a*d-b*c=1`; `d ≠ 0` and a two-sided inverse for the core
denominator are explicit.  The result is an equality in `Module.End K W`:
the radical coefficient is exactly `d⁻²`, with no commutative-matrix
replacement of the endomorphism carrier. -/
theorem drazin_radical_mobius_tangent
    (D : Index2Drazin K W) (a b c d : K) (hd : d ≠ 0)
    (U : Module.End K W)
    (hUL : U * (algebraMap K (Module.End K W) c * D.Mcore +
        algebraMap K (Module.End K W) d) = 1)
    (hUR : (algebraMap K (Module.End K W) c * D.Mcore +
        algebraMap K (Module.End K W) d) * U = 1)
    (hdet : a * d - b * c = 1) :
    (algebraMap K (Module.End K W) a * D.M +
        algebraMap K (Module.End K W) b) *
      (U - U * (algebraMap K (Module.End K W) c * D.Nrad) * U) =
    (algebraMap K (Module.End K W) a * D.Mcore +
        algebraMap K (Module.End K W) b) * U +
      algebraMap K (Module.End K W) (d⁻¹ ^ 2) * D.Nrad := by
  let ι : K →+* Module.End K W := algebraMap K (Module.End K W)
  let Z := D.Mcore
  let N := D.Nrad
  let A : Module.End K W := ι c * Z + ι d
  have hZN : Z * N = 0 := by
    simpa only [Module.End.mul_eq_comp] using D.Mcore_comp_Nrad
  have hNZ : N * Z = 0 := by
    simpa only [Module.End.mul_eq_comp] using D.Nrad_comp_Mcore
  have hNN : N * N = 0 := by
    simpa only [Module.End.mul_eq_comp] using D.Nrad_sq_eq_zero
  have hAN : A * N = N * A := by
    dsimp [A, Z, N]
    exact core_denominator_commutes_radical D c d
  have hUN : U * N = N * U := inverse_commutes_radical hUL hUR hAN
  have hAN_eq : A * N = ι d * N := by
    calc
      A * N = ι c * (Z * N) + ι d * N := by dsimp [A]; noncomm_ring
      _ = ι d * N := by rw [hZN]; simp
  have hNU : N * U = ι (d⁻¹) * N := by
    have hscale : ι d * (N * U) = N := by
      calc
        ι d * (N * U) = (A * N) * U := by rw [hAN_eq]; noncomm_ring
        _ = A * (N * U) := by rw [mul_assoc]
        _ = A * (U * N) := by rw [hUN.symm]
        _ = (A * U) * N := by rw [← mul_assoc]
        _ = N := by rw [hUR]; noncomm_ring
    calc
      N * U = ι (d⁻¹) * (ι d * (N * U)) := by
        rw [← mul_assoc, ← map_mul]
        simp [hd]
      _ = ι (d⁻¹) * N := by rw [hscale]
  have hUNscale : U * N = ι (d⁻¹) * N := by rw [hUN, hNU]
  have hcomm : Z * N = N * Z := hZN.trans hNZ.symm
  have hM : D.M = Z + N := D.M_eq_Mcore_add_Nrad
  have hMobius :=
    InfoGeometry.PureMath.OperatorQuasiModularDerivations.commuting_square_zero_mobius_tangent
      a b c d Z N U hdet hcomm hNN hUL hUR
  have hscale : ι d * (N * U) = N := by
    calc
      ι d * (N * U) = (A * N) * U := by rw [hAN_eq]; noncomm_ring
      _ = A * (N * U) := by rw [mul_assoc]
      _ = A * (U * N) := by rw [hUN.symm]
      _ = (A * U) * N := by rw [← mul_assoc]
      _ = N := by rw [hUR]; noncomm_ring
  have hNU : N * U = ι (d⁻¹) * N := by
    calc
      N * U = ι (d⁻¹) * (ι d * (N * U)) := by
        rw [← mul_assoc, ← map_mul]
        simp [hd]
      _ = ι (d⁻¹) * N := by rw [hscale]
  have hUNscale : U * N = ι (d⁻¹) * N := by rw [hUN, hNU]
  have hcoeff : U * U * N = ι (d⁻¹ ^ 2) * N := by
    calc
      U * U * N = U * (U * N) := by rw [mul_assoc]
      _ = U * (ι (d⁻¹) * N) := by rw [hUNscale]
      _ = (U * ι (d⁻¹)) * N := by rw [← mul_assoc]
      _ = (ι (d⁻¹) * U) * N := by rw [← Algebra.commutes (d⁻¹) U]
      _ = ι (d⁻¹) * (U * N) := by rw [mul_assoc]
      _ = ι (d⁻¹) * (ι (d⁻¹) * N) := by rw [hUNscale]
      _ = ι (d⁻¹ ^ 2) * N := by
        calc
          ι (d⁻¹) * (ι (d⁻¹) * N) =
              ι (d⁻¹) * ι (d⁻¹) * N := by rw [← mul_assoc]
          _ = ι (d⁻¹ * d⁻¹) * N := by rw [← map_mul]
          _ = ι (d⁻¹ ^ 2) * N := by congr 2; ring
  calc
    (ι a * D.M + ι b) * (U - U * (ι c * N) * U) =
        (ι a * (Z + N) + ι b) * (U - U * (ι c * N) * U) := by rw [hM]
    _ = (ι a * Z + ι b) * U + U * U * N := hMobius
    _ = (ι a * Z + ι b) * U + ι (d⁻¹ ^ 2) * N := by rw [hcoeff]

/-- Polynomial functional calculus transports exactly along the Möbius tangent
of the Drazin radical.  If `M = Mcore + Nrad` is the canonical index-at-most-two
split and the core denominator is invertible, then evaluating a polynomial at
the transformed operator adds the formal derivative at the transformed core,
multiplied by the exact radical tangent `d⁻² Nrad`.  This is an identity in
the full endomorphism ring, not a commutative replacement. -/
theorem polynomial_aeval_drazin_mobius_tangent
    (D : Index2Drazin K W) (p : Polynomial K) (a b c d : K) (hd : d ≠ 0)
    (U : Module.End K W)
    (hUL : U * (algebraMap K (Module.End K W) c * D.Mcore +
        algebraMap K (Module.End K W) d) = 1)
    (hUR : (algebraMap K (Module.End K W) c * D.Mcore +
        algebraMap K (Module.End K W) d) * U = 1)
    (hdet : a * d - b * c = 1) :
    Polynomial.aeval
        ((algebraMap K (Module.End K W) a * D.M +
          algebraMap K (Module.End K W) b) *
          (U - U * (algebraMap K (Module.End K W) c * D.Nrad) * U)) p =
      Polynomial.aeval
          ((algebraMap K (Module.End K W) a * D.Mcore +
            algebraMap K (Module.End K W) b) * U) p +
        Polynomial.aeval
            ((algebraMap K (Module.End K W) a * D.Mcore +
              algebraMap K (Module.End K W) b) * U) p.derivative *
          (algebraMap K (Module.End K W) (d⁻¹ ^ 2) * D.Nrad) := by
  let ι : K →+* Module.End K W := algebraMap K (Module.End K W)
  let N : Module.End K W := D.Nrad
  let C : Module.End K W := (ι a * D.Mcore + ι b) * U
  let Nγ : Module.End K W := ι (d⁻¹ ^ 2) * N
  let G : Module.End K W := (ι a * D.M + ι b) * (U - U * (ι c * N) * U)
  have hMob : G = C + Nγ := by
    simpa only [G, C, Nγ, N, ι] using
      drazin_radical_mobius_tangent D a b c d hd U hUL hUR hdet
  have hNN : N * N = 0 := by
    simpa only [Module.End.mul_eq_comp, N] using D.Nrad_sq_eq_zero
  have hAN :
      (ι c * D.Mcore + ι d) * N = N * (ι c * D.Mcore + ι d) := by
    simpa only [N, ι] using core_denominator_commutes_radical D c d
  have hUN : U * N = N * U := inverse_commutes_radical hUL hUR hAN
  have hBN : (ι a * D.Mcore + ι b) * N = N * (ι a * D.Mcore + ι b) := by
    have hZN : D.Mcore * N = 0 := by
      simpa only [Module.End.mul_eq_comp, N] using D.Mcore_comp_Nrad
    have hNZ : N * D.Mcore = 0 := by
      simpa only [Module.End.mul_eq_comp, N] using D.Nrad_comp_Mcore
    calc
      (ι a * D.Mcore + ι b) * N = ι a * (D.Mcore * N) + ι b * N := by
        noncomm_ring
      _ = ι b * N := by rw [hZN]; simp
      _ = N * (ι a * D.Mcore + ι b) := by
        have hfirst : N * (ι a * D.Mcore) = 0 := by
          calc
            N * (ι a * D.Mcore) = (N * ι a) * D.Mcore := by rw [mul_assoc]
            _ = (ι a * N) * D.Mcore := by rw [Algebra.commutes a N]
            _ = ι a * (N * D.Mcore) := by rw [← mul_assoc]
            _ = 0 := by rw [hNZ]; simp
        calc
          ι b * N = N * ι b := Algebra.commutes b N
          _ = N * (ι a * D.Mcore) + N * ι b := by rw [hfirst, zero_add]
          _ = N * (ι a * D.Mcore + ι b) := by rw [mul_add]
  have hCN : C * N = N * C := by
    calc
      C * N = (ι a * D.Mcore + ι b) * (U * N) := by
        dsimp [C]; rw [mul_assoc]
      _ = (ι a * D.Mcore + ι b) * (N * U) := by rw [hUN]
      _ = ((ι a * D.Mcore + ι b) * N) * U := by rw [← mul_assoc]
      _ = (N * (ι a * D.Mcore + ι b)) * U := by rw [hBN]
      _ = N * C := by dsimp [C]; rw [mul_assoc]
  have hscalarC : C * ι (d⁻¹ ^ 2) = ι (d⁻¹ ^ 2) * C :=
    (Algebra.commutes (d⁻¹ ^ 2) C).symm
  have hCNγ : C * Nγ = Nγ * C := by
    calc
      C * Nγ = (C * ι (d⁻¹ ^ 2)) * N := by
        dsimp [Nγ]
        noncomm_ring
      _ = (ι (d⁻¹ ^ 2) * C) * N := by rw [hscalarC]
      _ = ι (d⁻¹ ^ 2) * (C * N) := by rw [mul_assoc]
      _ = ι (d⁻¹ ^ 2) * (N * C) := by rw [hCN]
      _ = Nγ * C := by dsimp [Nγ]; rfl
  have hNγ : Nγ * Nγ = 0 := by
    dsimp [Nγ]
    calc
      (ι (d⁻¹ ^ 2) * N) * (ι (d⁻¹ ^ 2) * N) =
          ι (d⁻¹ ^ 2) * ι (d⁻¹ ^ 2) * (N * N) := by
            calc
              (ι (d⁻¹ ^ 2) * N) * (ι (d⁻¹ ^ 2) * N) =
                  ι (d⁻¹ ^ 2) * (N * ι (d⁻¹ ^ 2)) * N := by noncomm_ring
              _ = ι (d⁻¹ ^ 2) * (ι (d⁻¹ ^ 2) * N) * N := by
                rw [Algebra.commutes (d⁻¹ ^ 2) N]
              _ = ι (d⁻¹ ^ 2) * ι (d⁻¹ ^ 2) * (N * N) := by noncomm_ring
      _ = 0 := by rw [hNN, mul_zero]
  change Polynomial.aeval G p = Polynomial.aeval C p +
    Polynomial.aeval C p.derivative * Nγ
  rw [hMob]
  exact OperatorAlgebra.SquareZeroPolynomial.aeval_add_of_commute_sq_zero
    p (by change C * Nγ = Nγ * C; exact hCNγ) hNγ

/-- Radical-coefficient consequence of polynomial modular covariance for the
canonical index-at-most-two Drazin split.  The covariance laws on the full
operator and on the active core are explicit hypotheses.  The conclusion is
an equality in `Module.End K W`; no cancellation of `Nrad` is performed, so it
remains valid when the radical vanishes. -/
theorem drazin_polynomial_modular_radical_coefficient
    (D : Index2Drazin K W) (p : Polynomial K) (k : ℕ)
    (a b c d : K) (hd : d ≠ 0)
    (U : Module.End K W)
    (hUL : U * (algebraMap K (Module.End K W) c * D.Mcore +
        algebraMap K (Module.End K W) d) = 1)
    (hUR : (algebraMap K (Module.End K W) c * D.Mcore +
        algebraMap K (Module.End K W) d) * U = 1)
    (hdet : a * d - b * c = 1)
    (hmod : Polynomial.aeval
        ((algebraMap K (Module.End K W) a * D.M +
          algebraMap K (Module.End K W) b) *
          (U - U * (algebraMap K (Module.End K W) c * D.Nrad) * U)) p =
      (algebraMap K (Module.End K W) c * D.M +
        algebraMap K (Module.End K W) d) ^ k * Polynomial.aeval D.M p)
    (hcore : Polynomial.aeval
        ((algebraMap K (Module.End K W) a * D.Mcore +
          algebraMap K (Module.End K W) b) * U) p =
      (algebraMap K (Module.End K W) c * D.Mcore +
        algebraMap K (Module.End K W) d) ^ k * Polynomial.aeval D.Mcore p) :
    Polynomial.aeval
        ((algebraMap K (Module.End K W) a * D.Mcore +
          algebraMap K (Module.End K W) b) * U) p.derivative *
        (algebraMap K (Module.End K W) (d⁻¹ ^ 2) * D.Nrad) =
      algebraMap K (Module.End K W)
        ((k : K) * c * d ^ (k - 1) * p.eval 0 +
          d ^ k * p.derivative.eval 0) * D.Nrad := by
  let ι : K →+* Module.End K W := algebraMap K (Module.End K W)
  let L : Polynomial K := Polynomial.C c * Polynomial.X + Polynomial.C d
  let Q : Polynomial K := L ^ k * p
  let C : Module.End K W := (ι a * D.Mcore + ι b) * U
  let G : Module.End K W := (ι a * D.M + ι b) * (U - U * (ι c * D.Nrad) * U)
  have hleft : Polynomial.aeval G p =
      Polynomial.aeval C p +
        Polynomial.aeval C p.derivative * (ι (d⁻¹ ^ 2) * D.Nrad) := by
    simpa only [G, C, ι] using
      polynomial_aeval_drazin_mobius_tangent D p a b c d hd U hUL hUR hdet
  have hQfull : Polynomial.aeval D.M Q =
      (ι c * D.M + ι d) ^ k * Polynomial.aeval D.M p := by
    simp [Q, L, ι, Polynomial.aeval_mul, Polynomial.aeval_X]
  have hQcore : Polynomial.aeval D.Mcore Q =
      (ι c * D.Mcore + ι d) ^ k * Polynomial.aeval D.Mcore p := by
    simp [Q, L, ι, Polynomial.aeval_mul, Polynomial.aeval_X]
  have hL0 : L.eval 0 = d := by simp [L]
  have hLderiv0 : L.derivative.eval 0 = c := by simp [L]
  have hpowDeriv : (L ^ k).derivative.eval 0 =
      (k : K) * c * d ^ (k - 1) := by
    cases k with
    | zero => simp
    | succ n =>
        rw [Polynomial.derivative_pow]
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          hL0, hLderiv0, Nat.succ_sub_one]
        ac_rfl
  have hQderiv : Q.derivative.eval 0 =
      (k : K) * c * d ^ (k - 1) * p.eval 0 +
        d ^ k * p.derivative.eval 0 := by
    simp only [Q, Polynomial.derivative_mul, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_pow, hpowDeriv, hL0]
  have hright := polynomial_aeval_drazin_first_coefficient D Q
  have hsum : Polynomial.aeval C p +
        Polynomial.aeval C p.derivative * (ι (d⁻¹ ^ 2) * D.Nrad) =
      Polynomial.aeval C p +
        ι ((k : K) * c * d ^ (k - 1) * p.eval 0 +
          d ^ k * p.derivative.eval 0) * D.Nrad := by
    calc
      Polynomial.aeval C p +
          Polynomial.aeval C p.derivative * (ι (d⁻¹ ^ 2) * D.Nrad) =
        Polynomial.aeval G p := hleft.symm
      _ = (ι c * D.M + ι d) ^ k * Polynomial.aeval D.M p := by
        simpa only [G, ι] using hmod
      _ = Polynomial.aeval D.M Q := hQfull.symm
      _ = Polynomial.aeval D.Mcore Q + ι (Q.derivative.eval 0) * D.Nrad := hright
      _ = Polynomial.aeval C p + ι (Q.derivative.eval 0) * D.Nrad := by
        rw [hQcore, ← hcore]
      _ = Polynomial.aeval C p +
          ι ((k : K) * c * d ^ (k - 1) * p.eval 0 +
            d ^ k * p.derivative.eval 0) * D.Nrad := by rw [hQderiv]
  exact add_left_cancel hsum

end MöbiusTangent

section OperatorSiegelInterior

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A bounded operator in the strict operator Siegel domain has no nonzero
Drazin radical when it is the operator in an index-at-most-two Drazin witness.
The strict lower bound on its imaginary part implies injectivity; the Drazin
radical therefore vanishes. This pins any nonzero index-two radical to the
boundary or outside this positive-imaginary domain. -/
theorem drazin_radical_eq_zero_of_isStrictPosIm
    (D : Index2Drazin ℂ H) (Z : H →L[ℂ] H)
    (hM : D.M = Z.toLinearMap)
    (hZ : InfoGeometry.OperatorAlgebra.OperatorSiegelHomogeneousSpace.IsStrictPosIm Z) :
    D.Nrad = 0 := by
  apply D.Nrad_eq_zero_of_injective
  have hZinj :=
    InfoGeometry.OperatorAlgebra.OperatorSiegelHomogeneousSpace.injective_of_isStrictPosIm Z hZ
  intro x y hxy
  apply hZinj
  have hxy' : Z x = Z y := by
    change D.M x = D.M y at hxy
    rw [hM] at hxy
    exact hxy
  exact hxy'

end OperatorSiegelInterior

#print axioms core_denominator_commutes_radical
#print axioms inverse_commutes_radical
#print axioms polynomial_aeval_drazin_split
#print axioms polynomial_aeval_drazin_first_coefficient
#print axioms drazin_radical_resolvent_is_inverse
#print axioms drazin_radical_inverse_truncated
#print axioms drazin_radical_mobius_tangent
#print axioms polynomial_aeval_drazin_mobius_tangent
#print axioms drazin_polynomial_modular_radical_coefficient
#print axioms drazin_radical_eq_zero_of_isStrictPosIm

end InfoGeometry.Algebraic.DrazinQuasiModularResolvent
