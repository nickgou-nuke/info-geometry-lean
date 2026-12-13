/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Algebra.FiniteRankTrace
import InfoGeometry.Canonical.DrazinCoreFlow
import InfoGeometry.Canonical.DrazinCommutant
import InfoGeometry.Canonical.DrazinAnomaly
import InfoGeometry.Krein.FundamentalSymmetryProjectors
import InfoGeometry.KK.DiracFredholmIndex
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Projection
set_option autoImplicit false

/-!
# A computed chiral index of the Drazin generalized kernel

The sectors in this owner are the actual subspaces
`ker (A ^ k) ⊓ range ((1 ± Γ) / 2)`. Their index is the integer difference
of native Mathlib finranks, with finite-dimensionality of both sectors required.
The Drazin range identity is reused from `DrazinCoreFlow`.

An involution commuting with the complementary Drazin projector gives the
finite-rank trace formula `trace_fin (Γ * (1 - A * D)) = index` on an arbitrary
ambient real vector space. Finite chiral sectors suffice; a finite-dimensional
generalized kernel supplies them. The proof constructs the two actual range
projections and contracts their finite tensors. In finite ambient dimension it
agrees with native `LinearMap.trace`. Compatibility is also derived when the
source commutes or anticommutes with the grading.

The existing `DrazinAnomalyReadout` receives a constructor whose integer is
computed from these subspaces. At Drazin index one, the actual bounded Dirac
module's chiral kernel index agrees with the complementary-projector range
count. This owner does not identify `ker (1 - A * D)` with the generalized
kernel and does not assume an index equality as a structure field.
-/

noncomputable section

namespace InfoGeometry.Canonical.DrazinGeneralizedKernelIndex

open Drazin
open InfoGeometry.Algebra
open InfoGeometry.Krein.FundamentalSymmetryProjectors

section RingGrading

variable {R : Type*} [Ring R] {A D Γ : R} {k : ℕ}

/-- Squaring both members of a Drazin pair preserves the stated index bound. -/
theorem drazin_square (hD : IsDrazinInverse A D k) :
    IsDrazinInverse (A ^ 2) (D ^ 2) k := by
  have hcomm : Commute A D := hD.comm
  have hDAD : Commute (D * A) D := by
    change D * A * D = D * (D * A)
    rw [mul_assoc, hD.comm]
  refine IsDrazinInverse.mk (hcomm.pow_pow 2 2).eq ?_ ?_
  · calc
      D ^ 2 * A ^ 2 * D ^ 2 = (D * A) ^ 2 * D ^ 2 := by
        rw [hcomm.symm.mul_pow]
      _ = (D * A * D) ^ 2 := (hDAD.mul_pow 2).symm
      _ = D ^ 2 := by rw [hD.idempotent]
  · calc
      (A ^ 2) ^ (k + 1) * D ^ 2 = (A ^ (k + 1)) ^ 2 * D ^ 2 := by
        rw [← pow_mul, ← pow_mul, Nat.mul_comm 2 (k + 1)]
      _ = (A ^ (k + 1) * D) ^ 2 := ((hcomm.pow_left (k + 1)).mul_pow 2).symm
      _ = (A ^ k) ^ 2 := by rw [hD.power]
      _ = (A ^ 2) ^ k := by rw [← pow_mul, ← pow_mul, Nat.mul_comm k 2]

/-- An anticommuting symmetry also anticommutes with the actual Drazin inverse.
This follows from commutant transport for the squared Drazin pair. -/
theorem drazinInverse_anticommutes (hD : IsDrazinInverse A D k)
    (hΓA : Γ * A = -(A * Γ)) : Γ * D = -(D * Γ) := by
  have hΓA2 : Γ * A ^ 2 = A ^ 2 * Γ := by
    calc
      Γ * A ^ 2 = (Γ * A) * A := by rw [pow_two, mul_assoc]
      _ = -(A * Γ) * A := by rw [hΓA]
      _ = -(A * (Γ * A)) := by noncomm_ring
      _ = -(A * (-(A * Γ))) := by rw [hΓA]
      _ = A ^ 2 * Γ := by noncomm_ring
  have hD2Γ : D ^ 2 * Γ = Γ * D ^ 2 :=
    DrazinCommutant.inverse_commutes_of_commutes (drazin_square hD) Γ hΓA2.symm
  have hreduce : D = D ^ 2 * A := by
    simpa only [pow_two] using DrazinSpectralFittingBridge.drazin_pow_one hD
  calc
    Γ * D = Γ * (D ^ 2 * A) := by rw [← hreduce]
    _ = (Γ * D ^ 2) * A := by rw [mul_assoc]
    _ = (D ^ 2 * Γ) * A := by rw [hD2Γ]
    _ = D ^ 2 * (Γ * A) := by rw [mul_assoc]
    _ = D ^ 2 * (-(A * Γ)) := by rw [hΓA]
    _ = -((D ^ 2 * A) * Γ) := by noncomm_ring
    _ = -(D * Γ) := by rw [← hreduce]

/-- A commuting symmetry preserves the complementary Drazin projector. -/
theorem grading_commutes_complement_of_commutes (hD : IsDrazinInverse A D k)
    (hΓA : Γ * A = A * Γ) :
    Γ * (1 - A * D) = (1 - A * D) * Γ := by
  have hΓD : Γ * D = D * Γ :=
    (DrazinCommutant.inverse_commutes_of_commutes hD Γ hΓA.symm).symm
  calc
    Γ * (1 - A * D) = Γ - (Γ * A) * D := by noncomm_ring
    _ = Γ - (A * Γ) * D := by rw [hΓA]
    _ = Γ - A * (Γ * D) := by rw [mul_assoc]
    _ = Γ - A * (D * Γ) := by rw [hΓD]
    _ = (1 - A * D) * Γ := by noncomm_ring

/-- An anticommuting symmetry also preserves the complementary Drazin projector. -/
theorem grading_commutes_complement_of_anticommutes (hD : IsDrazinInverse A D k)
    (hΓA : Γ * A = -(A * Γ)) :
    Γ * (1 - A * D) = (1 - A * D) * Γ := by
  have hΓD := drazinInverse_anticommutes hD hΓA
  calc
    Γ * (1 - A * D) = Γ - (Γ * A) * D := by noncomm_ring
    _ = Γ - (-(A * Γ)) * D := by rw [hΓA]
    _ = Γ + A * (Γ * D) := by noncomm_ring
    _ = Γ + A * (-(D * Γ)) := by rw [hΓD]
    _ = (1 - A * D) * Γ := by noncomm_ring

end RingGrading

section LinearIndex

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Positive chiral generalized zero modes, defined as a native intersection. -/
def positiveCore (A Γ : Module.End ℝ V) (k : ℕ) : Submodule ℝ V :=
  (A ^ k).ker ⊓ LinearMap.range (K_plus ((2 : ℝ)⁻¹) Γ)

/-- Negative chiral generalized zero modes, defined as a native intersection. -/
def negativeCore (A Γ : Module.End ℝ V) (k : ℕ) : Submodule ℝ V :=
  (A ^ k).ker ⊓ LinearMap.range (K_minus ((2 : ℝ)⁻¹) Γ)

/-- The two counted chiral sectors must be finite-dimensional. -/
def FiniteChiralCore (A Γ : Module.End ℝ V) (k : ℕ) : Prop :=
  FiniteDimensional ℝ (positiveCore A Γ k) ∧
    FiniteDimensional ℝ (negativeCore A Γ k)

/-- The computed integer index of the two actual generalized-kernel sectors. -/
def chiralIndex (A Γ : Module.End ℝ V) (k : ℕ)
    (hFinite : FiniteChiralCore A Γ k) : ℤ := by
  rcases hFinite with ⟨hPlus, hMinus⟩
  letI := hPlus
  letI := hMinus
  exact (Module.finrank ℝ (positiveCore A Γ k) : ℤ) -
    (Module.finrank ℝ (negativeCore A Γ k) : ℤ)

theorem chiralIndex_eq (A Γ : Module.End ℝ V) (k : ℕ)
    (hFinite : FiniteChiralCore A Γ k) :
    chiralIndex A Γ k hFinite =
      (Module.finrank ℝ (positiveCore A Γ k) : ℤ) -
        (Module.finrank ℝ (negativeCore A Γ k) : ℤ) := by
  rcases hFinite with ⟨hPlus, hMinus⟩
  rfl

theorem finiteChiralCore_of_finiteAmbient [FiniteDimensional ℝ V]
    (A Γ : Module.End ℝ V) (k : ℕ) : FiniteChiralCore A Γ k :=
  ⟨by infer_instance, by infer_instance⟩

theorem mem_positiveCore_iff (A Γ : Module.End ℝ V) (k : ℕ)
    (hΓ : Γ * Γ = 1) (x : V) :
    x ∈ positiveCore A Γ k ↔ (A ^ k) x = 0 ∧ Γ x = x := by
  constructor
  · rintro ⟨hx, y, rfl⟩
    exact ⟨hx, J_K_plus Γ hΓ ((2 : ℝ)⁻¹) y⟩
  · rintro ⟨hx, hΓx⟩
    refine ⟨hx, x, ?_⟩
    rw [K_plus_apply, hΓx]
    module

theorem mem_negativeCore_iff (A Γ : Module.End ℝ V) (k : ℕ)
    (hΓ : Γ * Γ = 1) (x : V) :
    x ∈ negativeCore A Γ k ↔ (A ^ k) x = 0 ∧ Γ x = -x := by
  constructor
  · rintro ⟨hx, y, rfl⟩
    exact ⟨hx, J_K_minus Γ hΓ ((2 : ℝ)⁻¹) y⟩
  · rintro ⟨hx, hΓx⟩
    refine ⟨hx, x, ?_⟩
    rw [K_minus_apply, hΓx]
    module

/-- The positive core uses the range of the complementary projector. -/
theorem positiveCore_eq_range {A D Γ : Module.End ℝ V} {k : ℕ}
    (hD : IsDrazinInverse A D k) :
    positiveCore A Γ k = LinearMap.range (1 - A * D) ⊓
      LinearMap.range (K_plus ((2 : ℝ)⁻¹) Γ) := by
  simpa only [positiveCore, IsDrazinInverse.drazinCore,
    IsDrazinInverse.complementaryProjection, IsDrazinInverse.projection] using
    congrArg (fun S : Submodule ℝ V => S ⊓
      LinearMap.range (K_plus ((2 : ℝ)⁻¹) Γ))
      (IsDrazinInverse.complementaryProjection_range_eq_drazinCore hD).symm

/-- The negative core uses the same complementary-projector range. -/
theorem negativeCore_eq_range {A D Γ : Module.End ℝ V} {k : ℕ}
    (hD : IsDrazinInverse A D k) :
    negativeCore A Γ k = LinearMap.range (1 - A * D) ⊓
      LinearMap.range (K_minus ((2 : ℝ)⁻¹) Γ) := by
  simpa only [negativeCore, IsDrazinInverse.drazinCore,
    IsDrazinInverse.complementaryProjection, IsDrazinInverse.projection] using
    congrArg (fun S : Submodule ℝ V => S ⊓
      LinearMap.range (K_minus ((2 : ℝ)⁻¹) Γ))
      (IsDrazinInverse.complementaryProjection_range_eq_drazinCore hD).symm

/-- Changing a certified Drazin index bound does not change the positive sector. -/
theorem positiveCore_eq_of_drazinIndices {A D D' Γ : Module.End ℝ V} {k l : ℕ}
    (hD : IsDrazinInverse A D k) (hD' : IsDrazinInverse A D' l) :
    positiveCore A Γ k = positiveCore A Γ l := by
  rw [positiveCore_eq_range hD, positiveCore_eq_range hD',
    IsDrazinInverse.unique_of_indices hD hD']

/-- Changing a certified Drazin index bound does not change the negative sector. -/
theorem negativeCore_eq_of_drazinIndices {A D D' Γ : Module.End ℝ V} {k l : ℕ}
    (hD : IsDrazinInverse A D k) (hD' : IsDrazinInverse A D' l) :
    negativeCore A Γ k = negativeCore A Γ l := by
  rw [negativeCore_eq_range hD, negativeCore_eq_range hD',
    IsDrazinInverse.unique_of_indices hD hD']

/-- The computed index is independent of the chosen certified Drazin inverse
and of a nonminimal index bound. -/
theorem chiralIndex_eq_of_drazinIndices {A D D' Γ : Module.End ℝ V} {k l : ℕ}
    (hD : IsDrazinInverse A D k) (hD' : IsDrazinInverse A D' l)
    (hFinite : FiniteChiralCore A Γ k) (hFinite' : FiniteChiralCore A Γ l) :
    chiralIndex A Γ k hFinite = chiralIndex A Γ l hFinite' := by
  rw [chiralIndex_eq, chiralIndex_eq, positiveCore_eq_of_drazinIndices hD hD',
    negativeCore_eq_of_drazinIndices hD hD']

/-- The product of commuting projections projects onto the actual intersection. -/
theorem commutingProjectors_isProj_intersection (P Q : Module.End ℝ V)
    (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q) (hPQ : Commute P Q) :
    LinearMap.IsProj (LinearMap.range P ⊓ LinearMap.range Q) (P * Q) where
  map_mem x := by
    constructor
    · exact ⟨Q x, rfl⟩
    · refine ⟨P x, ?_⟩
      exact congrArg (fun T : Module.End ℝ V => T x) hPQ.eq.symm
  map_id x hx := by
    change P (Q x) = x
    rw [(LinearMap.IsIdempotentElem.mem_range_iff hQ).mp hx.2,
      (LinearMap.IsIdempotentElem.mem_range_iff hP).mp hx.1]

/-- Finite-dimensional generalized kernel implies finite-dimensional chiral
slices without any finite-dimensionality assumption on the ambient carrier. -/
theorem finiteChiralCore_of_finiteGeneralizedKernel (A Γ : Module.End ℝ V) (k : ℕ)
    (hCore : FiniteDimensional ℝ (LinearMap.ker (A ^ k))) :
    FiniteChiralCore A Γ k := by
  letI := hCore
  constructor
  · exact Submodule.finiteDimensional_of_le
      (show positiveCore A Γ k ≤ LinearMap.ker (A ^ k) from inf_le_left)
  · exact Submodule.finiteDimensional_of_le
      (show negativeCore A Γ k ≤ LinearMap.ker (A ^ k) from inf_le_left)

/-- The two products with the complementary Drazin projector project onto
the actual positive and negative generalized-kernel sectors. -/
theorem complementaryChiral_isProj {A D Γ : Module.End ℝ V} {k : ℕ}
    (hD : IsDrazinInverse A D k) (hΓ : Γ * Γ = 1)
    (hGrade : Γ * (1 - A * D) = (1 - A * D) * Γ) :
    LinearMap.IsProj (positiveCore A Γ k)
        ((1 - A * D) * K_plus ((2 : ℝ)⁻¹) Γ) ∧
      LinearMap.IsProj (negativeCore A Γ k)
        ((1 - A * D) * K_minus ((2 : ℝ)⁻¹) Γ) := by
  let Q : Module.End ℝ V := 1 - A * D
  have hQ : IsIdempotentElem Q :=
    IsDrazinInverse.complementaryProjection_is_idempotent hD
  have hPlus : IsIdempotentElem (K_plus ((2 : ℝ)⁻¹) Γ) := by
    change _ * _ = _
    ext x
    exact K_plus_idempotent Γ hΓ ((2 : ℝ)⁻¹) (by norm_num) x
  have hMinus : IsIdempotentElem (K_minus ((2 : ℝ)⁻¹) Γ) := by
    change _ * _ = _
    ext x
    exact K_minus_idempotent Γ hΓ ((2 : ℝ)⁻¹) (by norm_num) x
  have hPoint (x : V) : Q (Γ x) = Γ (Q x) :=
    congrArg (fun T : Module.End ℝ V => T x) hGrade.symm
  have hQPlus : Commute Q (K_plus ((2 : ℝ)⁻¹) Γ) := by
    change Q * K_plus ((2 : ℝ)⁻¹) Γ = K_plus ((2 : ℝ)⁻¹) Γ * Q
    ext x
    change Q (K_plus ((2 : ℝ)⁻¹) Γ x) = K_plus ((2 : ℝ)⁻¹) Γ (Q x)
    simp only [K_plus_apply, map_smul, map_add, hPoint]
  have hQMinus : Commute Q (K_minus ((2 : ℝ)⁻¹) Γ) := by
    change Q * K_minus ((2 : ℝ)⁻¹) Γ = K_minus ((2 : ℝ)⁻¹) Γ * Q
    ext x
    change Q (K_minus ((2 : ℝ)⁻¹) Γ x) = K_minus ((2 : ℝ)⁻¹) Γ (Q x)
    simp only [K_minus_apply, map_smul, map_sub, hPoint]
  rw [positiveCore_eq_range hD, negativeCore_eq_range hD]
  exact ⟨commutingProjectors_isProj_intersection Q _ hQ hPlus hQPlus,
    commutingProjectors_isProj_intersection Q _ hQ hMinus hQMinus⟩

/-- The graded complementary operator is the signed difference of the two
actual chiral range projections. -/
theorem gradedComplement_eq_chiralDifference {A D Γ : Module.End ℝ V}
    (hGrade : Γ * (1 - A * D) = (1 - A * D) * Γ) :
    Γ * (1 - A * D) =
      (1 - A * D) * K_plus ((2 : ℝ)⁻¹) Γ -
        (1 - A * D) * K_minus ((2 : ℝ)⁻¹) Γ := by
  rw [← mul_sub, K_plus_sub_K_minus_eq_J Γ ((2 : ℝ)⁻¹) (by norm_num)]
  exact hGrade

/-- Finite chiral sectors give actual finite-rank membership of both
complementary chiral projections. -/
theorem complementaryChiral_mem_finiteRank {A D Γ : Module.End ℝ V} {k : ℕ}
    (hD : IsDrazinInverse A D k) (hΓ : Γ * Γ = 1)
    (hGrade : Γ * (1 - A * D) = (1 - A * D) * Γ)
    (hFinite : FiniteChiralCore A Γ k) :
    (1 - A * D) * K_plus ((2 : ℝ)⁻¹) Γ ∈ FiniteRankTrace.finiteRankEnd ℝ V ∧
      (1 - A * D) * K_minus ((2 : ℝ)⁻¹) Γ ∈ FiniteRankTrace.finiteRankEnd ℝ V := by
  obtain ⟨hPlus, hMinus⟩ := complementaryChiral_isProj hD hΓ hGrade
  rcases hFinite with ⟨hFinitePlus, hFiniteMinus⟩
  constructor
  · apply (FiniteRankTrace.mem_iff_finiteDimensional_range ℝ V _).mpr
    rw [hPlus.range]
    exact hFinitePlus
  · apply (FiniteRankTrace.mem_iff_finiteDimensional_range ℝ V _).mpr
    rw [hMinus.range]
    exact hFiniteMinus

/-- The graded complementary operator itself has finite rank, derived from
finite generalized-kernel sectors rather than assumed as an extra trace premise. -/
theorem gradedComplement_mem_finiteRank {A D Γ : Module.End ℝ V} {k : ℕ}
    (hD : IsDrazinInverse A D k) (hΓ : Γ * Γ = 1)
    (hGrade : Γ * (1 - A * D) = (1 - A * D) * Γ)
    (hFinite : FiniteChiralCore A Γ k) :
    Γ * (1 - A * D) ∈ FiniteRankTrace.finiteRankEnd ℝ V := by
  obtain ⟨hPlus, hMinus⟩ := complementaryChiral_mem_finiteRank hD hΓ hGrade hFinite
  rw [gradedComplement_eq_chiralDifference hGrade]
  exact (FiniteRankTrace.finiteRankEnd ℝ V).sub_mem hPlus hMinus

/-- The finite-kernel chiral index formula on an arbitrary ambient real vector
space. The left side is the constructed tensor-contraction finite-rank trace;
no ambient trace or finite-dimensional ambient-space assumption occurs. -/
theorem finiteRankTrace_complement_eq_chiralIndex {A D Γ : Module.End ℝ V} {k : ℕ}
    (hD : IsDrazinInverse A D k) (hΓ : Γ * Γ = 1)
    (hGrade : Γ * (1 - A * D) = (1 - A * D) * Γ)
    (hFinite : FiniteChiralCore A Γ k) :
    FiniteRankTrace.trace ℝ V
        ⟨Γ * (1 - A * D), gradedComplement_mem_finiteRank hD hΓ hGrade hFinite⟩ =
      (chiralIndex A Γ k hFinite : ℝ) := by
  have hProj := complementaryChiral_isProj hD hΓ hGrade
  have hMem := complementaryChiral_mem_finiteRank hD hΓ hGrade hFinite
  let Pplus : FiniteRankTrace.finiteRankEnd ℝ V :=
    ⟨(1 - A * D) * K_plus ((2 : ℝ)⁻¹) Γ, hMem.1⟩
  let Pminus : FiniteRankTrace.finiteRankEnd ℝ V :=
    ⟨(1 - A * D) * K_minus ((2 : ℝ)⁻¹) Γ, hMem.2⟩
  have hSplit :
      (⟨Γ * (1 - A * D), gradedComplement_mem_finiteRank hD hΓ hGrade hFinite⟩ :
        FiniteRankTrace.finiteRankEnd ℝ V) = Pplus - Pminus := by
    apply Subtype.ext
    exact gradedComplement_eq_chiralDifference hGrade
  have hTracePlus : FiniteRankTrace.trace ℝ V Pplus =
      (Module.finrank ℝ (positiveCore A Γ k) : ℝ) :=
    FiniteRankTrace.trace_eq_finrank_of_isProj ℝ V Pplus hProj.1
  have hTraceMinus : FiniteRankTrace.trace ℝ V Pminus =
      (Module.finrank ℝ (negativeCore A Γ k) : ℝ) :=
    FiniteRankTrace.trace_eq_finrank_of_isProj ℝ V Pminus hProj.2
  rw [hSplit, map_sub, hTracePlus, hTraceMinus, chiralIndex_eq]
  simp only [Int.cast_sub, Int.cast_natCast]


/-- The finite trace formula is derived from the two chiral range projections. -/
theorem trace_complement_eq_chiralIndex [FiniteDimensional ℝ V]
    {A D Γ : Module.End ℝ V} {k : ℕ}
    (hD : IsDrazinInverse A D k) (hΓ : Γ * Γ = 1)
    (hGrade : Γ * (1 - A * D) = (1 - A * D) * Γ)
    (hFinite : FiniteChiralCore A Γ k) :
    LinearMap.trace ℝ V (Γ * (1 - A * D)) =
      (chiralIndex A Γ k hFinite : ℝ) := by
  let T : FiniteRankTrace.finiteRankEnd ℝ V :=
    ⟨Γ * (1 - A * D), gradedComplement_mem_finiteRank hD hΓ hGrade hFinite⟩
  calc
    LinearMap.trace ℝ V (Γ * (1 - A * D)) = FiniteRankTrace.trace ℝ V T :=
      (FiniteRankTrace.trace_eq_native ℝ V T).symm
    _ = (chiralIndex A Γ k hFinite : ℝ) :=
      finiteRankTrace_complement_eq_chiralIndex hD hΓ hGrade hFinite

theorem trace_complement_eq_chiralIndex_of_commutes [FiniteDimensional ℝ V]
    {A D Γ : Module.End ℝ V} {k : ℕ}
    (hD : IsDrazinInverse A D k) (hΓ : Γ * Γ = 1)
    (hΓA : Γ * A = A * Γ) (hFinite : FiniteChiralCore A Γ k) :
    LinearMap.trace ℝ V (Γ * (1 - A * D)) =
      (chiralIndex A Γ k hFinite : ℝ) :=
  trace_complement_eq_chiralIndex hD hΓ
    (grading_commutes_complement_of_commutes hD hΓA) hFinite

theorem trace_complement_eq_chiralIndex_of_anticommutes [FiniteDimensional ℝ V]
    {A D Γ : Module.End ℝ V} {k : ℕ}
    (hD : IsDrazinInverse A D k) (hΓ : Γ * Γ = 1)
    (hΓA : Γ * A = -(A * Γ)) (hFinite : FiniteChiralCore A Γ k) :
    LinearMap.trace ℝ V (Γ * (1 - A * D)) =
      (chiralIndex A Γ k hFinite : ℝ) :=
  trace_complement_eq_chiralIndex hD hΓ
    (grading_commutes_complement_of_anticommutes hD hΓA) hFinite

end LinearIndex

section SplitSpinorReadout

open DrazinAnomaly

/-- Populate the existing packet with the computed generalized-kernel
dimension difference while preserving its actual singular/Drazin certificate.
The grading involution is required separately for the trace formula below. -/
def computedReadout (Γ A D : SpinorOp) (k : ℕ)
    (hD : InfoGeometry.Singular.Drazin.IsDrazinInverse A D k) :
    DrazinAnomalyReadout Γ A k where
  drazinInverse := D
  anomalyIndex := chiralIndex (Matrix.toLin' A) (Matrix.toLin' Γ) k
    (finiteChiralCore_of_finiteAmbient _ _ _)
  drazinProof := hD

theorem computedReadout_index_eq (Γ A D : SpinorOp) (k : ℕ)
    (hD : InfoGeometry.Singular.Drazin.IsDrazinInverse A D k) :
    drazin_anomaly_index (computedReadout Γ A D k hD) =
      (Module.finrank ℝ (positiveCore (Matrix.toLin' A) (Matrix.toLin' Γ) k) : ℤ) -
        (Module.finrank ℝ (negativeCore (Matrix.toLin' A) (Matrix.toLin' Γ) k) : ℤ) :=
  chiralIndex_eq (Matrix.toLin' A) (Matrix.toLin' Γ) k
    (finiteChiralCore_of_finiteAmbient _ _ _)

/-- The existing split-spinor packet's computed value satisfies the matrix
trace formula; no independently supplied index equality is used. -/
theorem computedReadout_trace (Γ A D : SpinorOp) (k : ℕ)
    (hΓ : Γ * Γ = 1)
    (hD : InfoGeometry.Singular.Drazin.IsDrazinInverse A D k)
    (hGrade : Γ * (1 - A * D) = (1 - A * D) * Γ) :
    Matrix.trace (Γ * (1 - A * D)) =
      (drazin_anomaly_index (computedReadout Γ A D k hD) : ℝ) := by
  let e : SpinorOp ≃ₐ[ℝ] Module.End ℝ (Fin 32 → ℝ) := Matrix.toLinAlgEquiv'
  have hCanonical : IsDrazinInverse A D k :=
    IsDrazinInverse.mk hD.comm hD.dad_eq_d hD.pow_eq_pow_succ_mul.symm
  have hDLin : IsDrazinInverse (e A) (e D) k :=
    IsDrazinInverse.map_ringEquiv e.toRingEquiv hCanonical
  have hΓLin : e Γ * e Γ = 1 := by
    simpa only [map_mul, map_one] using congrArg e hΓ
  have hGradeLin : e Γ * (1 - e A * e D) = (1 - e A * e D) * e Γ := by
    simpa only [map_mul, map_sub, map_one] using congrArg e hGrade
  calc
    Matrix.trace (Γ * (1 - A * D)) =
        LinearMap.trace ℝ (Fin 32 → ℝ) (e (Γ * (1 - A * D))) :=
      (Matrix.trace_toLin'_eq (Γ * (1 - A * D))).symm
    _ = LinearMap.trace ℝ (Fin 32 → ℝ) (e Γ * (1 - e A * e D)) := by
      have he : e (Γ * (1 - A * D)) = e Γ * (1 - e A * e D) := by
        rw [map_mul, map_sub, map_one, map_mul]
      rw [he]
    _ = (chiralIndex (e A) (e Γ) k
        (finiteChiralCore_of_finiteAmbient _ _ _) : ℝ) :=
      trace_complement_eq_chiralIndex hDLin hΓLin hGradeLin _
    _ = (drazin_anomaly_index (computedReadout Γ A D k hD) : ℝ) := rfl

theorem computedReadout_trace_of_commutes (Γ A D : SpinorOp) (k : ℕ)
    (hΓ : Γ * Γ = 1)
    (hD : InfoGeometry.Singular.Drazin.IsDrazinInverse A D k)
    (hΓA : Γ * A = A * Γ) :
    Matrix.trace (Γ * (1 - A * D)) =
      (drazin_anomaly_index (computedReadout Γ A D k hD) : ℝ) :=
  computedReadout_trace Γ A D k hΓ hD
    (grading_commutes_complement_of_commutes
      (IsDrazinInverse.mk hD.comm hD.dad_eq_d hD.pow_eq_pow_succ_mul.symm) hΓA)

theorem computedReadout_trace_of_anticommutes (Γ A D : SpinorOp) (k : ℕ)
    (hΓ : Γ * Γ = 1)
    (hD : InfoGeometry.Singular.Drazin.IsDrazinInverse A D k)
    (hΓA : Γ * A = -(A * Γ)) :
    Matrix.trace (Γ * (1 - A * D)) =
      (drazin_anomaly_index (computedReadout Γ A D k hD) : ℝ) :=
  computedReadout_trace Γ A D k hΓ hD
    (grading_commutes_complement_of_anticommutes
      (IsDrazinInverse.mk hD.comm hD.dad_eq_d hD.pow_eq_pow_succ_mul.symm) hΓA)

end SplitSpinorReadout

section DiracFredholm

open InfoGeometry.Krein InfoGeometry.KK
open InfoGeometry.KK.RealSplitKreinKasparovCycle

variable {A B H : Type*}
variable [NormedRing A] [NormedRing B]
variable [NormedAlgebra ℝ A] [NormedAlgebra ℝ B]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [KreinSpace H] [KreinGradedModule H]

/-- The positive Drazin range slice of a bounded Dirac operator, formed in the
underlying linear-map carrier. -/
def diracDrazinPositiveSlice (X : RealSplitKreinDiracFredholmModule A B H)
    (D : H →L[ℝ] H) : Submodule ℝ H :=
  LinearMap.range ((1 - X.diracOperator * D).toLinearMap) ⊓
    LinearMap.range X.chiralProjectorPlus.toLinearMap

/-- The negative Drazin range slice of a bounded Dirac operator. -/
def diracDrazinNegativeSlice (X : RealSplitKreinDiracFredholmModule A B H)
    (D : H →L[ℝ] H) : Submodule ℝ H :=
  LinearMap.range ((1 - X.diracOperator * D).toLinearMap) ⊓
    LinearMap.range X.chiralProjectorMinus.toLinearMap

theorem positiveCore_dirac_index_one
    (X : RealSplitKreinDiracFredholmModule A B H) :
    positiveCore X.diracOperator.toLinearMap X.chirality.toLinearMap 1 =
      X.chiralKernelSlicePlus := by
  simp only [positiveCore, pow_one, chiralKernelSlicePlus] <;> rfl

theorem negativeCore_dirac_index_one
    (X : RealSplitKreinDiracFredholmModule A B H) :
    negativeCore X.diracOperator.toLinearMap X.chirality.toLinearMap 1 =
      X.chiralKernelSliceMinus := by
  simp only [negativeCore, pow_one, chiralKernelSliceMinus] <;> rfl

theorem finiteChiralCore_of_dirac
    (X : RealSplitKreinDiracFredholmModule A B H) (hX : ChiralFredholmSurface X) :
    FiniteChiralCore X.diracOperator.toLinearMap X.chirality.toLinearMap 1 := by
  unfold FiniteChiralCore
  rw [positiveCore_dirac_index_one, negativeCore_dirac_index_one]
  exact hX

/-- At exponent one these are the actual existing Dirac chiral kernels,
including on an infinite ambient Hilbert space with finite kernel slices. -/
theorem chiralIndex_dirac_eq_analyticalIndex
    (X : RealSplitKreinDiracFredholmModule A B H) (hX : ChiralFredholmSurface X) :
    chiralIndex X.diracOperator.toLinearMap X.chirality.toLinearMap 1
      (finiteChiralCore_of_dirac X hX) = X.analyticalIndex hX := by
  rw [chiralIndex_eq, positiveCore_dirac_index_one, negativeCore_dirac_index_one]
  rcases hX with ⟨hPlus, hMinus⟩
  rfl

/-- An actual index-one Drazin inverse identifies the existing Dirac index
with the two chiral ranges of its complementary projector. -/
theorem analyticalIndex_eq_drazinRangeDifference
    (X : RealSplitKreinDiracFredholmModule A B H) (D : H →L[ℝ] H)
    (hD : IsDrazinInverse X.diracOperator D 1) (hX : ChiralFredholmSurface X) :
    X.analyticalIndex hX =
      (Module.finrank ℝ (diracDrazinPositiveSlice X D) : ℤ) -
      (Module.finrank ℝ (diracDrazinNegativeSlice X D) : ℤ) := by
  let f : (H →L[ℝ] H) →+* Module.End ℝ H := ContinuousLinearMap.toLinearMapRingHom
  have hDLin : IsDrazinInverse (f X.diracOperator) (f D) 1 := by
    refine IsDrazinInverse.mk ?_ ?_ ?_
    · simpa only [map_mul] using congrArg f hD.comm
    · simpa only [map_mul] using congrArg f hD.idempotent
    · simpa only [map_mul, map_pow] using congrArg f hD.power
  rw [← chiralIndex_dirac_eq_analyticalIndex X hX, chiralIndex_eq]
  change (Module.finrank ℝ
      (positiveCore (f X.diracOperator) (f X.chirality) 1) : ℤ) -
      (Module.finrank ℝ
        (negativeCore (f X.diracOperator) (f X.chirality) 1) : ℤ) = _
  rw [positiveCore_eq_range hDLin, negativeCore_eq_range hDLin]
  simp [diracDrazinPositiveSlice, diracDrazinNegativeSlice, f,
    K_plus, K_minus, InfoGeometry.Canonical.HodgeStarSelfDualAlgebra.P_plus,
    InfoGeometry.Canonical.HodgeStarSelfDualAlgebra.P_minus,
    chiralProjectorPlus, chiralProjectorMinus,
    KreinGradedModule.gradeProjPlus, KreinGradedModule.gradeProjMinus] <;> rfl

end DiracFredholm

end InfoGeometry.Canonical.DrazinGeneralizedKernelIndex
