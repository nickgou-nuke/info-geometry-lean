/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.FilteredGNSTomitaFriedrichsResolvent
import InfoGeometry.Canonical.ClosedTomitaAdjointSquare

/-! # The actual modular resolvent domain and its bounded impedance

The form resolvent and the adjoint square already live on the same original
GNS Hilbert space. The former is a bounded complex-linear map; the latter is
the actual real partial operator S†S on its composition domain.

Taking real parts of the existing variational identity supplies the witness
z - Rz for the native unbounded adjoint. This proves Rz ∈ dom Δ and
Δ(Rz) = z - Rz. Positivity supplies uniqueness, giving the converse identity
R(x + Δx) = x and the exact equality of ran R with dom Δ.

The bounded complex-linear impedance is 2R - I. Its domain-aware expression
is Rz - Δ(Rz), and its exact energy defect proves that it is a self-adjoint
contraction. It is not identified with a Krein symmetry, a Tomita conjugation,
or an involution. No bounded inverse of R or polar-decomposition owner is
assumed or constructed. Closability of the original Tomita core remains an
explicit hypothesis throughout.
-/

noncomputable section

namespace CStarStateColimit.Native.TomitaResolventImpedance

open CStarStateColimit.Native
open CStarStateColimit.Native.FilteredGNSTomitaClosability
open CStarStateColimit.Native.FilteredGNSTomitaClosedOperator
open CStarStateColimit.Native.FilteredGNSTomitaFriedrichsResolvent
open CStarStateColimit.Native.ClosedTomitaAdjointSquare
open scoped InnerProductSpace

universe u

variable {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

local instance realGNSInnerProduct (ω : State A) : InnerProductSpace ℝ ω.functional.GNS :=
  InnerProductSpace.complexToReal

variable (ω : State A) (hclos : IsClosableTomitaCore ω)

/-! ## The form resolvent belongs to the actual modular domain -/

/-- The real part of the Friedrichs variational identity is exactly the
adjoint-domain pairing for the closed real Tomita partial map. -/
theorem tomitaFormResolvent_real_adjoint_pairing
    (z : ω.functional.GNS) (y : closedTomitaRealDomain ω) :
    inner ℝ (z - tomitaFormResolventCLM ω hclos z) (y : ω.functional.GNS) =
      inner ℝ
        (closedTomitaOperator ω hclos (tomitaFormResolventDomCLM ω hclos z).val)
        (closedTomitaOperator ω hclos y) := by
  have hv := congrArg Complex.re
    (tomitaFormResolvent_variational ω hclos z (⟨y⟩ : TomitaGraphDom ω hclos))
  rw [Complex.add_re] at hv
  change inner ℝ (tomitaFormResolventCLM ω hclos z) (y : ω.functional.GNS) +
      inner ℝ (closedTomitaOperator ω hclos y)
        (closedTomitaOperator ω hclos (tomitaFormResolventDomCLM ω hclos z).val) =
      inner ℝ z (y : ω.functional.GNS) at hv
  rw [inner_sub_left,
    real_inner_comm (closedTomitaOperator ω hclos y)
      (closedTomitaOperator ω hclos (tomitaFormResolventDomCLM ω hclos z).val)]
  linarith

/-- The Tomita image of the form resolvent lies in the actual unbounded
adjoint domain, with z - Rz as the constructed representing vector. -/
theorem tomitaFormResolvent_tomita_mem_adjoint_domain (z : ω.functional.GNS) :
    closedTomitaOperator ω hclos (tomitaFormResolventDomCLM ω hclos z).val ∈
      (closedTomitaRealPMap ω hclos).adjoint.domain := by
  refine LinearPMap.mem_adjoint_domain_of_exists _
    ⟨z - tomitaFormResolventCLM ω hclos z, ?_⟩
  intro y
  exact tomitaFormResolvent_real_adjoint_pairing ω hclos z y

/-- The bounded form resolvent takes values in the exact composition domain
of the existing partial modular operator S†S. -/
theorem tomitaFormResolvent_mem_modularOperator_domain (z : ω.functional.GNS) :
    tomitaFormResolventCLM ω hclos z ∈ (modularOperator ω hclos).domain := by
  refine (mem_modularOperator_domain ω hclos _).2
    ⟨(tomitaFormResolventDomCLM ω hclos z).val.property, ?_⟩
  exact tomitaFormResolvent_tomita_mem_adjoint_domain ω hclos z

/-- Literal resolvent identity for the actual unbounded adjoint square.
The domain witness is proved above, rather than supplied as an assumption. -/
theorem modularOperator_tomitaFormResolvent (z : ω.functional.GNS) :
    modularOperator ω hclos
        ⟨tomitaFormResolventCLM ω hclos z,
          tomitaFormResolvent_mem_modularOperator_domain ω hclos z⟩ =
      z - tomitaFormResolventCLM ω hclos z := by
  change (closedTomitaRealPMap ω hclos).adjoint
      ⟨closedTomitaOperator ω hclos (tomitaFormResolventDomCLM ω hclos z).val,
        tomitaFormResolvent_tomita_mem_adjoint_domain ω hclos z⟩ =
    z - tomitaFormResolventCLM ω hclos z
  exact LinearPMap.adjoint_apply_eq (T := closedTomitaRealPMap ω hclos)
    (closedTomitaRealDomain_dense ω) _
    (tomitaFormResolvent_real_adjoint_pairing ω hclos z)

/-- The existing bounded complementary resolvent is now identified with
ΔR using the exact domain of the partial operator. -/
theorem tomitaFormComplementaryResolvent_apply_eq_modularOperator
    (z : ω.functional.GNS) :
    tomitaFormComplementaryResolventCLM ω hclos z =
      modularOperator ω hclos
        ⟨tomitaFormResolventCLM ω hclos z,
          tomitaFormResolvent_mem_modularOperator_domain ω hclos z⟩ := by
  change z - tomitaFormResolventCLM ω hclos z = _
  exact (modularOperator_tomitaFormResolvent ω hclos z).symm

/-! ## Inverse identity on the exact operator domain -/

/-- Positivity of the actual modular operator makes I + Δ injective on
its domain. This is a domain-level statement, not bounded invertibility. -/
theorem add_modularOperator_injective :
    Function.Injective (fun x : (modularOperator ω hclos).domain =>
      (x : ω.functional.GNS) + modularOperator ω hclos x) := by
  intro x y hxy
  let w : (modularOperator ω hclos).domain := x - y
  have hzero : (w : ω.functional.GNS) + modularOperator ω hclos w = 0 := by
    change (x : ω.functional.GNS) - (y : ω.functional.GNS) +
      modularOperator ω hclos (x - y) = 0
    rw [LinearPMap.map_sub]
    calc
      (x : ω.functional.GNS) - (y : ω.functional.GNS) +
          (modularOperator ω hclos x - modularOperator ω hclos y) =
        ((x : ω.functional.GNS) + modularOperator ω hclos x) -
          ((y : ω.functional.GNS) + modularOperator ω hclos y) := by abel
      _ = 0 := sub_eq_zero.mpr hxy
  have hip := congrArg (fun v : ω.functional.GNS => inner ℝ (w : ω.functional.GNS) v)
    hzero
  rw [inner_add_right, real_inner_self_eq_norm_sq, inner_zero_right] at hip
  have hnonneg := modularOperator_nonneg ω hclos w
  have hwzero : (w : ω.functional.GNS) = 0 := by
    apply norm_eq_zero.mp
    nlinarith only [hip, hnonneg, norm_nonneg (w : ω.functional.GNS)]
  change (x : ω.functional.GNS) - (y : ω.functional.GNS) = 0 at hwzero
  exact Subtype.ext (sub_eq_zero.mp hwzero)

/-- The converse resolvent identity holds for every vector in the genuine
modular domain, making the cross-owner identification two-sided there. -/
theorem tomitaFormResolvent_add_modularOperator
    (x : (modularOperator ω hclos).domain) :
    tomitaFormResolventCLM ω hclos
      ((x : ω.functional.GNS) + modularOperator ω hclos x) = (x : ω.functional.GNS) := by
  let z : ω.functional.GNS := (x : ω.functional.GNS) + modularOperator ω hclos x
  let y : (modularOperator ω hclos).domain :=
    ⟨tomitaFormResolventCLM ω hclos z,
      tomitaFormResolvent_mem_modularOperator_domain ω hclos z⟩
  have hy : (y : ω.functional.GNS) + modularOperator ω hclos y =
      (x : ω.functional.GNS) + modularOperator ω hclos x := by
    change tomitaFormResolventCLM ω hclos z +
      modularOperator ω hclos
        ⟨tomitaFormResolventCLM ω hclos z,
          tomitaFormResolvent_mem_modularOperator_domain ω hclos z⟩ = z
    rw [modularOperator_tomitaFormResolvent]
    abel
  have hyx : y = x := add_modularOperator_injective ω hclos hy
  exact congrArg Subtype.val hyx

/-- The range of the bounded form resolvent equals the exact unbounded
modular domain as a set in the original GNS Hilbert space. -/
theorem tomitaFormResolvent_range_eq_modularOperator_domain :
    Set.range (tomitaFormResolventCLM ω hclos) =
      ((modularOperator ω hclos).domain : Set ω.functional.GNS) := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    exact tomitaFormResolvent_mem_modularOperator_domain ω hclos z
  · intro hx
    refine ⟨x + modularOperator ω hclos ⟨x, hx⟩, ?_⟩
    exact tomitaFormResolvent_add_modularOperator ω hclos ⟨x, hx⟩

/-! ## The bounded complex-linear impedance -/

/-- The bounded impedance with the sign convention 2R - I. It is a
complex-linear operator even though the domain-aware Δ above is real-linear. -/
def tomitaImpedanceCLM : ω.functional.GNS →L[ℂ] ω.functional.GNS :=
  (2 : ℂ) • tomitaFormResolventCLM ω hclos - ContinuousLinearMap.id ℂ ω.functional.GNS

@[simp]
theorem tomitaImpedanceCLM_apply (z : ω.functional.GNS) :
    tomitaImpedanceCLM ω hclos z =
      tomitaFormResolventCLM ω hclos z + tomitaFormResolventCLM ω hclos z - z := by
  change (2 : ℂ) • tomitaFormResolventCLM ω hclos z - z = _
  rw [two_smul ℂ]

/-- The impedance has the literal domain-aware expression Rz - Δ(Rz).
No expression applies the unbounded operator outside its proved domain. -/
theorem tomitaImpedance_apply_eq_resolvent_sub_modularOperator (z : ω.functional.GNS) :
    tomitaImpedanceCLM ω hclos z =
      tomitaFormResolventCLM ω hclos z -
        modularOperator ω hclos
          ⟨tomitaFormResolventCLM ω hclos z,
            tomitaFormResolvent_mem_modularOperator_domain ω hclos z⟩ := by
  rw [tomitaImpedanceCLM_apply, modularOperator_tomitaFormResolvent]
  abel

/-- Self-adjointness is inherited from the constructed complex form
resolvent, using its bounded-operator adjoint. -/
theorem tomitaImpedance_isSelfAdjoint : IsSelfAdjoint (tomitaImpedanceCLM ω hclos) := by
  rw [tomitaImpedanceCLM, two_smul ℂ]
  exact ((tomitaFormResolvent_isSelfAdjoint ω hclos).add
    (tomitaFormResolvent_isSelfAdjoint ω hclos)).sub
      (IsSelfAdjoint.one (ω.functional.GNS →L[ℂ] ω.functional.GNS))

/-- Exact energy defect for the bounded impedance and the existing real
Tomita-resolvent companion. This identity retains the full nonzero S term. -/
theorem tomitaImpedance_energy (z : ω.functional.GNS) :
    ‖tomitaImpedanceCLM ω hclos z‖ ^ 2 +
      4 * ‖tomitaSCompResolventRLM ω hclos z‖ ^ 2 = ‖z‖ ^ 2 := by
  have he := tomitaFormResolvent_energy ω hclos z
  change ‖tomitaFormResolventCLM ω hclos z‖ ^ 2 +
    ‖tomitaSCompResolventRLM ω hclos z‖ ^ 2 =
      inner ℝ z (tomitaFormResolventCLM ω hclos z) at he
  rw [tomitaImpedanceCLM_apply, norm_sub_sq_real, norm_add_sq_real]
  simp only [inner_add_left, real_inner_self_eq_norm_sq,
    real_inner_comm z (tomitaFormResolventCLM ω hclos z)]
  nlinarith only [he]

/-- The energy identity derives contraction, without assuming an
involutivity or unitary certificate. -/
theorem tomitaImpedance_norm_le (z : ω.functional.GNS) :
    ‖tomitaImpedanceCLM ω hclos z‖ ≤ ‖z‖ := by
  have he := tomitaImpedance_energy ω hclos z
  nlinarith only [he, sq_nonneg ‖tomitaSCompResolventRLM ω hclos z‖,
    norm_nonneg (tomitaImpedanceCLM ω hclos z), norm_nonneg z]

theorem tomitaImpedance_opNorm_le : ‖tomitaImpedanceCLM ω hclos‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
    rw [one_mul]
    exact tomitaImpedance_norm_le ω hclos z

end CStarStateColimit.Native.TomitaResolventImpedance
