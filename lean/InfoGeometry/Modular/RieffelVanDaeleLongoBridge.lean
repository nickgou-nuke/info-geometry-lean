/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Modular.RieffelVanDaeleBoundedTomita
import InfoGeometry.OperatorAlgebra.TwoIdempotentModularCutting

/-!
# Rieffel–van Daele Projections and the Algebraic Longo Cutting Identity

This module specializes the repository's unit-certified two-idempotent cutting
identity to the bounded real orthogonal projections onto `K` and `iK`. It is a
bounded-operator, conditional identity: invertibility of `Υ`, the modular
factorization, and invertibility of `1 - Δ` are explicit hypotheses. It does
not formalize Longo's closed unbounded cutting operator or derive a spectral
gap from standard-subspace assumptions.
-/

namespace InfoGeometry.Modular.RieffelVanDaeleLongoBridge

open InfoGeometry.Modular.RieffelVanDaeleBoundedTomita
open InfoGeometry.OperatorAlgebra.TwoIdempotentModularCutting
open InfoGeometry.Canonical.RealTomitaStandardSubspace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The Rieffel–van Daele sum coordinate is `1 + B` for its two projection
corners. This identifies the operator already owned by
`RieffelVanDaeleBoundedTomita` with the ring coordinate used below. -/
theorem rvdR_eq_one_add_B
    (K : Submodule ℝ H) [CompleteSpace K]
    [CompleteSpace (ImaginarySubmodule (H := H) K)] :
    rvdR (H := H) K =
      1 + B (projK (H := H) K) (projIK (H := H) K) := by
  dsimp only [rvdR, B]
  noncomm_ring

/-- The Rieffel–van Daele difference coordinate is exactly `D=P-Q`. -/
theorem rvdT_eq_D
    (K : Submodule ℝ H) [CompleteSpace K]
    [CompleteSpace (ImaginarySubmodule (H := H) K)] :
    rvdT (H := H) K =
      D (projK (H := H) K) (projIK (H := H) K) := rfl

/-- In the Cayley chart based at the unit `1+B`, the numerator is the
complementary Rieffel–van Daele coordinate `2-R`. -/
theorem cayleyDelta_eq_complementary_rvdR
    (K : Submodule ℝ H) [CompleteSpace K]
    [CompleteSpace (ImaginarySubmodule (H := H) K)]
    (v : (H →L[ℝ] H)ˣ) :
    cayleyDelta (projK (H := H) K) (projIK (H := H) K) v =
      (2 - rvdR (H := H) K) * (↑(v⁻¹) : H →L[ℝ] H) := by
  have hnum : 1 - B (projK (H := H) K) (projIK (H := H) K) =
      2 - rvdR (H := H) K := by
    rw [rvdR_eq_one_add_B]
    have htwo : (2 : H →L[ℝ] H) = 1 + 1 := by norm_num
    rw [htwo, sub_add_eq_sub_sub, add_sub_cancel_right]
  rw [cayleyDelta, hnum]

/-- Under a unit certificate for `Υ` and `1 - Δ`, and the stated modular
factorization, the mixed bounded projection onto `K` along `(iK)ᗮ` has the
Longo modular formula. This is conditional; the hypotheses are not inferred
from standardness. -/
theorem rvd_cutting_eq_modular
    (K : Submodule ℝ H) [CompleteSpace K]
    [CompleteSpace (ImaginarySubmodule (H := H) K)]
    {u w : (H →L[ℝ] H)ˣ}
    (hu : (u : H →L[ℝ] H) =
      upsilon (projK (H := H) K) (projIK (H := H) K))
    (Δ : H →L[ℝ] H)
    (hw : (w : H →L[ℝ] H) = 1 - Δ)
    (hfactor : B (projK (H := H) K) (projIK (H := H) K) * (1 + Δ) = 1 - Δ) :
    projK (H := H) K * (↑u⁻¹ : H →L[ℝ] H) * projIK (H := H) K =
      projK (H := H) K * (1 + Δ) * (↑w⁻¹ : H →L[ℝ] H) := by
  exact longos_cutting_delta_form
    (P := projK (H := H) K) (Q := projIK (H := H) K)
    hu Δ hw hfactor (projK_mul_self K) (projIK_mul_self K)

/-- Bounded mixed projection defined from an `IsUnit` certificate for the
two-projection element `Υ`. -/
noncomputable def rvdCuttingProjection
    (K : Submodule ℝ H) [CompleteSpace K]
    [CompleteSpace (ImaginarySubmodule (H := H) K)]
    (hΥ : IsUnit (upsilon (projK (H := H) K) (projIK (H := H) K))) :
    H →L[ℝ] H :=
  projK (H := H) K * (↑(hΥ.unit⁻¹) : H →L[ℝ] H) * projIK (H := H) K

/-- The mixed projection fixes every vector in `K`. -/
theorem rvdCuttingProjection_apply_mem_K
    (K : Submodule ℝ H) [CompleteSpace K]
    [CompleteSpace (ImaginarySubmodule (H := H) K)]
    (hΥ : IsUnit (upsilon (projK (H := H) K) (projIK (H := H) K)))
    {x : H} (hx : x ∈ K) :
    rvdCuttingProjection K hΥ x = x := by
  have hxP : projK (H := H) K x = x := (projK_eq_self_iff K x).mpr hx
  have hmul : rvdCuttingProjection K hΥ * projK (H := H) K =
      projK (H := H) K := by
    change (projK (H := H) K * (↑(hΥ.unit⁻¹) : H →L[ℝ] H) *
      projIK (H := H) K) * projK (H := H) K = projK (H := H) K
    exact (longos_cutting_algebraic
      (P := projK (H := H) K) (Q := projIK (H := H) K) (u := hΥ.unit)
      hΥ.unit_spec (projK_mul_self K) (projIK_mul_self K)).2.1
  calc
    rvdCuttingProjection K hΥ x =
        rvdCuttingProjection K hΥ (projK (H := H) K x) := by rw [hxP]
    _ = (rvdCuttingProjection K hΥ * projK (H := H) K) x := rfl
    _ = projK (H := H) K x := by rw [hmul]
    _ = x := hxP

/-- The mixed projection annihilates the symplectic complement `(iK)ᗮ`. -/
theorem rvdCuttingProjection_apply_mem_symplComp
    [CompleteSpace H]
    (K : Submodule ℝ H) [CompleteSpace K]
    [CompleteSpace (ImaginarySubmodule (H := H) K)]
    (hΥ : IsUnit (upsilon (projK (H := H) K) (projIK (H := H) K)))
    {y : H} (hy : y ∈ symplCompSubmodule (H := H) K) :
    rvdCuttingProjection K hΥ y = 0 := by
  let : CompleteSpace (symplCompSubmodule (H := H) K) :=
    completeSpace_symplCompSubmodule (H := H) K
  have hyS : projK (H := H) (symplCompSubmodule (H := H) K) y = y :=
    (projK_eq_self_iff (symplCompSubmodule (H := H) K) y).mpr hy
  rw [projK_symplComp (H := H) K] at hyS
  have hmul : rvdCuttingProjection K hΥ *
      (1 - projIK (H := H) K) = 0 := by
    change (projK (H := H) K * (↑(hΥ.unit⁻¹) : H →L[ℝ] H) *
      projIK (H := H) K) * (1 - projIK (H := H) K) = 0
    exact (longos_cutting_algebraic
      (P := projK (H := H) K) (Q := projIK (H := H) K) (u := hΥ.unit)
      hΥ.unit_spec (projK_mul_self K) (projIK_mul_self K)).2.2
  calc
    rvdCuttingProjection K hΥ y =
        rvdCuttingProjection K hΥ ((1 - projIK (H := H) K) y) := by rw [hyS]
    _ = (rvdCuttingProjection K hΥ * (1 - projIK (H := H) K)) y := rfl
    _ = (0 : H →L[ℝ] H) y := by rw [hmul]
    _ = 0 := rfl

/-- On the algebraic sum `K + (iK)ᗮ`, the bounded mixed projection returns the
`K` component. -/
theorem rvdCuttingProjection_apply_add [CompleteSpace H]
    (K : Submodule ℝ H) [CompleteSpace K]
    [CompleteSpace (ImaginarySubmodule (H := H) K)]
    (hΥ : IsUnit (upsilon (projK (H := H) K) (projIK (H := H) K)))
    {x y : H} (hx : x ∈ K)
    (hy : y ∈ symplCompSubmodule (H := H) K) :
    rvdCuttingProjection K hΥ (x + y) = x := by
  rw [map_add, rvdCuttingProjection_apply_mem_K K hΥ hx,
    rvdCuttingProjection_apply_mem_symplComp K hΥ hy, add_zero]

/-- The left projection support of the mixed cutting operator. -/
theorem rvdCuttingProjection_left_support
    (K : Submodule ℝ H) [CompleteSpace K]
    [CompleteSpace (ImaginarySubmodule (H := H) K)]
    (hΥ : IsUnit (upsilon (projK (H := H) K) (projIK (H := H) K))) :
    projK (H := H) K * rvdCuttingProjection K hΥ =
      rvdCuttingProjection K hΥ := by
  change projK (H := H) K *
    (projK (H := H) K * (↑(hΥ.unit⁻¹) : H →L[ℝ] H) * projIK (H := H) K) = _
  calc
    projK (H := H) K *
        (projK (H := H) K * (↑(hΥ.unit⁻¹) : H →L[ℝ] H) * projIK (H := H) K) =
        (projK (H := H) K * projK (H := H) K) *
          (↑(hΥ.unit⁻¹) : H →L[ℝ] H) * projIK (H := H) K := by
            simp only [mul_assoc]
    _ = projK (H := H) K * (↑(hΥ.unit⁻¹) : H →L[ℝ] H) *
          projIK (H := H) K := by rw [projK_mul_self K]

/-- The right projection support of the mixed cutting operator. -/
theorem rvdCuttingProjection_right_support
    (K : Submodule ℝ H) [CompleteSpace K]
    [CompleteSpace (ImaginarySubmodule (H := H) K)]
    (hΥ : IsUnit (upsilon (projK (H := H) K) (projIK (H := H) K))) :
    projIK (H := H) K * rvdCuttingProjection K hΥ = projIK (H := H) K := by
  let P := projK (H := H) K
  let Q := projIK (H := H) K
  have hsymm : upsilon P Q = upsilon Q P := by
    dsimp only [upsilon, B]
    rw [add_comm P Q]
  have hQups : Q * upsilon P Q = Q * P * Q := by
    calc
      Q * upsilon P Q = Q * upsilon Q P := by rw [hsymm]
      _ = Q * P * Q := P_mul_upsilon Q P (projIK_mul_self K) (projK_mul_self K)
  have hcQ : Commute (↑(hΥ.unit⁻¹) : H →L[ℝ] H) Q :=
    (hΥ.unit_spec ▸ commute_Q_upsilon P Q (projK_mul_self K) (projIK_mul_self K)).symm.units_inv_left
  have hunitInv : upsilon P Q * (↑(hΥ.unit⁻¹) : H →L[ℝ] H) = 1 := by
    calc
      upsilon P Q * (↑(hΥ.unit⁻¹) : H →L[ℝ] H) =
          (↑hΥ.unit : H →L[ℝ] H) * (↑(hΥ.unit⁻¹) : H →L[ℝ] H) := by
            rw [hΥ.unit_spec]
      _ = 1 := Units.mul_inv hΥ.unit
  change Q * (P * (↑(hΥ.unit⁻¹) : H →L[ℝ] H) * Q) = Q
  calc
    Q * (P * (↑(hΥ.unit⁻¹) : H →L[ℝ] H) * Q) =
        Q * P * ((↑(hΥ.unit⁻¹) : H →L[ℝ] H) * Q) := by simp only [mul_assoc]
    _ = Q * P * (Q * (↑(hΥ.unit⁻¹) : H →L[ℝ] H)) := by rw [hcQ.eq]
    _ = (Q * P * Q) * (↑(hΥ.unit⁻¹) : H →L[ℝ] H) := by simp only [mul_assoc]
    _ = (Q * upsilon P Q) * (↑(hΥ.unit⁻¹) : H →L[ℝ] H) := by rw [← hQups]
    _ = Q := by rw [mul_assoc, hunitInv, mul_one]

/-- The range of the bounded cutting operator is exactly `K`. -/
theorem rvdCuttingProjection_range_eq_K
    (K : Submodule ℝ H) [CompleteSpace K]
    [CompleteSpace (ImaginarySubmodule (H := H) K)]
    (hΥ : IsUnit (upsilon (projK (H := H) K) (projIK (H := H) K))) :
    Set.range (rvdCuttingProjection K hΥ) = (K : Set H) := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    apply (projK_eq_self_iff K _).mp
    have h := congrArg (fun T : H →L[ℝ] H => T y)
      (rvdCuttingProjection_left_support K hΥ)
    exact h
  · intro hx
    exact ⟨x, rvdCuttingProjection_apply_mem_K K hΥ hx⟩

/-- Membership in the symplectic complement is equivalent to being killed by
the orthogonal projection onto `iK`. -/
private theorem mem_symplComp_iff_projIK_eq_zero [CompleteSpace H]
    (K : Submodule ℝ H) [CompleteSpace (ImaginarySubmodule (H := H) K)]
    (x : H) :
    x ∈ symplCompSubmodule (H := H) K ↔ projIK (H := H) K x = 0 := by
  letI : CompleteSpace (symplCompSubmodule (H := H) K) :=
    completeSpace_symplCompSubmodule (H := H) K
  constructor
  · intro hx
    have hproj : projK (H := H) (symplCompSubmodule (H := H) K) x = x :=
      (projK_eq_self_iff (symplCompSubmodule (H := H) K) x).mpr hx
    rw [projK_symplComp (H := H) K] at hproj
    change x - projIK (H := H) K x = x at hproj
    exact sub_eq_self.mp hproj
  · intro hx
    apply (projK_eq_self_iff (symplCompSubmodule (H := H) K) x).mp
    rw [projK_symplComp (H := H) K]
    change x - projIK (H := H) K x = x
    rw [hx, sub_zero]

/-- The kernel of the bounded cutting operator is exactly the symplectic
complement `(iK)ᗮ`; thus the operator is the oblique projection onto `K` along
that complement. -/
theorem rvdCuttingProjection_ker_eq_symplComp [CompleteSpace H]
    (K : Submodule ℝ H) [CompleteSpace K]
    [CompleteSpace (ImaginarySubmodule (H := H) K)]
    (hΥ : IsUnit (upsilon (projK (H := H) K) (projIK (H := H) K)))
    (x : H) :
    rvdCuttingProjection K hΥ x = 0 ↔
      x ∈ symplCompSubmodule (H := H) K := by
  rw [mem_symplComp_iff_projIK_eq_zero (H := H) K x]
  constructor
  · intro hTx
    have h := congrArg (fun T : H →L[ℝ] H => T x)
      (rvdCuttingProjection_right_support K hΥ)
    change projIK (H := H) K (rvdCuttingProjection K hΥ x) =
      projIK (H := H) K x at h
    rw [hTx, map_zero] at h
    exact h.symm
  · intro hQx
    exact rvdCuttingProjection_apply_mem_symplComp K hΥ
      ((mem_symplComp_iff_projIK_eq_zero (H := H) K x).2 hQx)

/-- The bounded mixed operator is idempotent, so it is an actual continuous
projection on `H`. -/
theorem rvdCuttingProjection_mul_self
    (K : Submodule ℝ H) [CompleteSpace K]
    [CompleteSpace (ImaginarySubmodule (H := H) K)]
    (hΥ : IsUnit (upsilon (projK (H := H) K) (projIK (H := H) K))) :
    rvdCuttingProjection K hΥ * rvdCuttingProjection K hΥ =
      rvdCuttingProjection K hΥ := by
  let P := projK (H := H) K
  let Q := projIK (H := H) K
  have hPT := rvdCuttingProjection_left_support K hΥ
  have hTP : rvdCuttingProjection K hΥ * P = P := by
    change (P * (↑(hΥ.unit⁻¹) : H →L[ℝ] H) * Q) * P = P
    exact (longos_cutting_algebraic
      (P := projK (H := H) K) (Q := projIK (H := H) K) (u := hΥ.unit)
      hΥ.unit_spec (projK_mul_self K) (projIK_mul_self K)).2.1
  calc
    rvdCuttingProjection K hΥ * rvdCuttingProjection K hΥ =
        rvdCuttingProjection K hΥ * (P * rvdCuttingProjection K hΥ) :=
          congrArg (fun T => rvdCuttingProjection K hΥ * T) hPT.symm
    _ = (rvdCuttingProjection K hΥ * P) * rvdCuttingProjection K hΥ := by
          rw [mul_assoc]
    _ = P * rvdCuttingProjection K hΥ := by rw [hTP]
    _ = rvdCuttingProjection K hΥ := hPT

/-- The `IsUnit`-certificate form of the Rieffel–van Daele modular cutting
identity. All unit and factorization assumptions remain explicit. -/
theorem rvdCuttingProjection_eq_modular
    (K : Submodule ℝ H) [CompleteSpace K]
    [CompleteSpace (ImaginarySubmodule (H := H) K)]
    (hΥ : IsUnit (upsilon (projK (H := H) K) (projIK (H := H) K)))
    {Δ : H →L[ℝ] H}
    (hfactor : B (projK (H := H) K) (projIK (H := H) K) * (1 + Δ) = 1 - Δ)
    (hgap : IsUnit (1 - Δ)) :
    rvdCuttingProjection K hΥ =
      projK (H := H) K * (1 + Δ) * (↑(hgap.unit⁻¹) : H →L[ℝ] H) := by
  exact longos_cutting_delta_form
    (P := projK (H := H) K) (Q := projIK (H := H) K) (u := hΥ.unit)
    hΥ.unit_spec Δ hgap.unit_spec hfactor
    (projK_mul_self K) (projIK_mul_self K)

/-- In the real endomorphism algebra, the Cayley chart converts the `Υ` unit
condition exactly into a unit condition for `1 - Δ`. The chart itself still
requires a supplied unit certificate for `1 + B`. -/
theorem rvd_cayley_gap_iff_upsilon
    (K : Submodule ℝ H) [CompleteSpace K]
    [CompleteSpace (ImaginarySubmodule (H := H) K)]
    {v : (H →L[ℝ] H)ˣ}
    (hv : (v : H →L[ℝ] H) =
      1 + B (projK (H := H) K) (projIK (H := H) K)) :
    IsUnit (1 - cayleyDelta (projK (H := H) K) (projIK (H := H) K) v) ↔
      IsUnit (upsilon (projK (H := H) K) (projIK (H := H) K)) := by
  have h2R : IsUnit (2 : ℝ) :=
    isUnit_iff_ne_zero.mpr (by norm_num : (2 : ℝ) ≠ 0)
  have hnum : algebraMap ℝ (H →L[ℝ] H) (2 : ℝ) = (2 : H →L[ℝ] H) := by
    exact map_ofNat (algebraMap ℝ (H →L[ℝ] H)) 2
  have h2 : IsUnit (2 : H →L[ℝ] H) := by
    rw [← hnum]
    exact IsUnit.map (algebraMap ℝ (H →L[ℝ] H)) h2R
  exact isUnit_one_sub_cayleyDelta_iff_upsilon
    (projK (H := H) K) (projIK (H := H) K) v hv
    h2

/-- Cayley-coordinate form of the bounded Longo cutting projection on the
Rieffel–van Daele real projection pair. Given a unit certificate for `1 + B`
and a unit certificate for `Υ`, the latter supplies the required inverse of
`1 - Δ`. -/
theorem rvdCuttingProjection_eq_cayley
    (K : Submodule ℝ H) [CompleteSpace K]
    [CompleteSpace (ImaginarySubmodule (H := H) K)]
    (hΥ : IsUnit (upsilon (projK (H := H) K) (projIK (H := H) K)))
    {v : (H →L[ℝ] H)ˣ}
    (hv : (v : H →L[ℝ] H) =
      1 + B (projK (H := H) K) (projIK (H := H) K)) :
    rvdCuttingProjection K hΥ =
      projK (H := H) K *
        (1 + cayleyDelta (projK (H := H) K) (projIK (H := H) K) v) *
        (↑((rvd_cayley_gap_iff_upsilon K hv).2 hΥ).unit⁻¹ : H →L[ℝ] H) := by
  exact rvdCuttingProjection_eq_modular K hΥ
    (B_mul_one_add_cayleyDelta_eq
      (projK (H := H) K) (projIK (H := H) K) v hv)
    ((rvd_cayley_gap_iff_upsilon K hv).2 hΥ)

end InfoGeometry.Modular.RieffelVanDaeleLongoBridge
