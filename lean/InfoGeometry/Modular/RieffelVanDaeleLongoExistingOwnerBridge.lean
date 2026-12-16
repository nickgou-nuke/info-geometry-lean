/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Modular.RieffelVanDaeleLongoCuttingBridge
import InfoGeometry.Modular.RieffelVanDaeleBoundedTomita

set_option autoImplicit false

/-!
# Compatibility with the existing realified Tomita owner

An opt-in adapter for the repository's existing complex-Hilbert-carrier API.
All exported operator identities below are over the real-linear operator
ring; no new use of complex scalar multiplication is introduced. Users
working entirely over real Hilbert spaces may import only CuttingBridge.
-/

noncomputable section

namespace InfoGeometry.Modular.RieffelVanDaeleLongoExistingOwnerBridge

open InfoGeometry.Core.UniversalTwoIdempotentClifford
open InfoGeometry.Canonical.RealTomitaStandardSubspace
open InfoGeometry.Modular.RieffelVanDaeleBoundedTomita
open InfoGeometry.Modular.RieffelVanDaeleLongoCuttingBridge

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (K : Submodule ℝ H) [CompleteSpace K]
variable [CompleteSpace (ImaginarySubmodule (H := H) K)]

/-- The earlier Rieffel–van Daele owner's `R` is the uncentered sum. -/
theorem overlap_eq_rvdR_sub_one :
    overlap (projK (H := H) K) (projIK (H := H) K) = rvdR (H := H) K - 1 := rfl

/-- The earlier Rieffel–van Daele owner's `T` is the relative difference. -/
theorem difference_eq_rvdT :
    difference (projK (H := H) K) (projIK (H := H) K) = rvdT (H := H) K := rfl

theorem modularRatio_eq_rvd (rInv : H →L[ℝ] H) :
    modularRatio (projK (H := H) K) (projIK (H := H) K) rInv =
      (1 + 1 - rvdR (H := H) K) * rInv := by
  unfold modularRatio overlap rvdR
  congr 1
  abel

/-- On the full partial cutting domain the existing orthogonal projections
satisfy the inverse-free Longo equation `Π (R−1) x = P x`. -/
theorem existing_cut_on_overlap (h : K ⊓ symplCompSubmodule (H := H) K = ⊥) (x : H) :
    ∃ hx : (rvdR (H := H) K - 1) x ∈
      (cutting K (symplCompSubmodule (H := H) K) h).domain,
      cutting K (symplCompSubmodule (H := H) K) h ⟨(rvdR (H := H) K - 1) x, hx⟩ =
        projK (H := H) K x := by
  letI : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
  exact ⟨overlap_mem_cutting_domain K (ImaginarySubmodule (H := H) K) h x,
    cutting_apply_overlap K (ImaginarySubmodule (H := H) K) h x⟩

/-- Native bounded inverse certificate, without any condition on a trace or
any generalized inverse of the modular operator. -/
theorem existing_bounded_cut_agrees (h : K ⊓ symplCompSubmodule (H := H) K = ⊥)
    (bInv : H →L[ℝ] H) (hr : (rvdR (H := H) K - 1) * bInv = 1) (x : H) :
    ∃ hx : x ∈ (cutting K (symplCompSubmodule (H := H) K) h).domain,
      cutting K (symplCompSubmodule (H := H) K) h ⟨x, hx⟩ =
        boundedCut (projK (H := H) K) bInv x := by
  letI : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
  exact bounded_cut_agrees K (ImaginarySubmodule (H := H) K) h bInv hr x

end InfoGeometry.Modular.RieffelVanDaeleLongoExistingOwnerBridge
