/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
module

public import InfoGeometry.Noncommutative.IdempotentEquivalenceKTheory
public import Mathlib.Topology.Algebra.Ring.Basic
public import Mathlib.Topology.Algebra.Star
public import Mathlib.Analysis.Normed.Algebra.Basic
public import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Tactic.NoncommRing

@[expose] public section

/-!
# Noncommutative Topological Rings, Bicommutant Topology, and Operator Spectrum

This module develops foundational **noncommutative topology** and **noncommutative
spectral theory** over arbitrary topological rings `[Ring A] [TopologicalSpace A]
[IsTopologicalRing A]` and normed algebras `[NormedField 𝕜] [NormedRing A]
[NormedAlgebra 𝕜 A] [HasSummableGeomSeries A]`:

1. **Topological Closure of Noncommutative Ideals & Subrings**:
   Continuity of addition, negation, and left/right multiplication preserves ideal
   and subring closure properties under `closure`.
2. **Commutant, Bicommutant Galois Connection, and T₂ Closedness**:
   `commutant S`, `bicommutant S`, `S ⊆ bicommutant S`, `commutant (bicommutant S) = commutant S`,
   subring closure of `commutant S`, and closedness in any `T2Space A`.
3. **Closedness of Algebraic Loci**:
   Idempotents, nilpotents, and (with `[ContinuousStar A]`) self-adjoint elements,
   projections, isometries, and unitaries form closed subsets.
4. **Noncommutative Spectrum & Resolvent Theory**:
   - Jacobson nonzero-spectrum commutation `lam ∈ ncSpectrum (a * b) ↔ lam ∈ ncSpectrum (b * a)`
     for `lam ≠ 0` over arbitrary noncommutative `[Algebra 𝕜 A]`.
   - First resolvent identity `r₁ - r₂ = (mu - lam) • (r₁ * r₂)` and resolvent commutation
     `r₁ * r₂ = r₂ * r₁`.
   - Closedness and boundedness (`‖lam‖ ≤ ‖a‖`) of `ncSpectrum a` over any normed algebra
     with summable geometric series.
-/

namespace InfoGeometry.Noncommutative.TopologicalRingSpectrumAndClosure

open InfoGeometry.Noncommutative.IdempotentEquivalenceKTheory

section RingBicommutant

variable {A : Type*} [Ring A]

/-- The commutant of a subset `S` in a noncommutative ring `A`. -/
def commutant (S : Set A) : Set A :=
  { x : A | ∀ s ∈ S, x * s = s * x }

/-- The bicommutant of a subset `S` in a noncommutative ring `A`. -/
def bicommutant (S : Set A) : Set A :=
  commutant (commutant S)

theorem subset_bicommutant (S : Set A) : S ⊆ bicommutant S := by
  intro s hs x hx
  exact (hx s hs).symm

theorem commutant_antitone {S T : Set A} (hST : S ⊆ T) : commutant T ⊆ commutant S :=
  fun _ hx s hs => hx s (hST hs)

theorem commutant_bicommutant_eq (S : Set A) :
    commutant (bicommutant S) = commutant S := by
  refine Set.Subset.antisymm ?_ (subset_bicommutant (commutant S))
  exact commutant_antitone (subset_bicommutant S)

theorem one_mem_commutant (S : Set A) : (1 : A) ∈ commutant S := by
  intro s _
  rw [one_mul, mul_one]

theorem add_mem_commutant {S : Set A} {x y : A}
    (hx : x ∈ commutant S) (hy : y ∈ commutant S) : x + y ∈ commutant S := by
  intro s hs
  rw [add_mul, mul_add, hx s hs, hy s hs]

theorem neg_mem_commutant {S : Set A} {x : A} (hx : x ∈ commutant S) :
    -x ∈ commutant S := by
  intro s hs
  rw [neg_mul, mul_neg, hx s hs]

theorem mul_mem_commutant {S : Set A} {x y : A}
    (hx : x ∈ commutant S) (hy : y ∈ commutant S) : x * y ∈ commutant S := by
  intro s hs
  calc
    (x * y) * s = x * (y * s) := mul_assoc _ _ _
    _ = x * (s * y) := by rw [hy s hs]
    _ = (x * s) * y := (mul_assoc _ _ _).symm
    _ = (s * x) * y := by rw [hx s hs]
    _ = s * (x * y) := mul_assoc _ _ _

end RingBicommutant

section TopologicalRingClosure

variable {A : Type*} [Ring A] [TopologicalSpace A] [IsTopologicalRing A]

theorem closure_add_mem {S : Set A} (hadd : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S)
    {x y : A} (hx : x ∈ closure S) (hy : y ∈ closure S) :
    x + y ∈ closure S := by
  have h1 : ∀ a ∈ S, ∀ b ∈ closure S, a + b ∈ closure S := by
    intro a ha b hb
    have hsub : (fun z : A => a + z) '' closure S ⊆ closure ((fun z : A => a + z) '' S) :=
      image_closure_subset_closure_image (continuous_const.add continuous_id)
    have hmem : a + b ∈ closure ((fun z : A => a + z) '' S) := hsub ⟨b, hb, rfl⟩
    refine closure_mono ?_ hmem
    rintro _ ⟨z, hz, rfl⟩
    exact hadd a ha z hz
  have hsub2 : (fun z : A => z + y) '' closure S ⊆ closure ((fun z : A => z + y) '' S) :=
    image_closure_subset_closure_image (continuous_id.add continuous_const)
  have hmem2 : x + y ∈ closure ((fun z : A => z + y) '' S) := hsub2 ⟨x, hx, rfl⟩
  have hcl : closure ((fun z : A => z + y) '' S) ⊆ closure S := by
    refine closure_minimal ?_ isClosed_closure
    rintro _ ⟨z, hz, rfl⟩
    exact h1 z hz y hy
  exact hcl hmem2

theorem closure_neg_mem {S : Set A} (hneg : ∀ x ∈ S, -x ∈ S)
    {x : A} (hx : x ∈ closure S) : -x ∈ closure S := by
  have hsub : Neg.neg '' closure S ⊆ closure (Neg.neg '' S) :=
    image_closure_subset_closure_image continuous_neg
  refine closure_mono ?_ (hsub ⟨x, hx, rfl⟩)
  rintro _ ⟨z, hz, rfl⟩
  exact hneg z hz

theorem closure_mul_mem {S : Set A} (hmul : ∀ x ∈ S, ∀ y ∈ S, x * y ∈ S)
    {x y : A} (hx : x ∈ closure S) (hy : y ∈ closure S) :
    x * y ∈ closure S := by
  have h1 : ∀ a ∈ S, ∀ b ∈ closure S, a * b ∈ closure S := by
    intro a ha b hb
    have hsub : (fun z : A => a * z) '' closure S ⊆ closure ((fun z : A => a * z) '' S) :=
      image_closure_subset_closure_image (continuous_const.mul continuous_id)
    refine closure_mono ?_ (hsub ⟨b, hb, rfl⟩)
    rintro _ ⟨z, hz, rfl⟩
    exact hmul a ha z hz
  have hsub2 : (fun z : A => z * y) '' closure S ⊆ closure ((fun z : A => z * y) '' S) :=
    image_closure_subset_closure_image (continuous_id.mul continuous_const)
  have hcl : closure ((fun z : A => z * y) '' S) ⊆ closure S := by
    refine closure_minimal ?_ isClosed_closure
    rintro _ ⟨z, hz, rfl⟩
    exact h1 z hz y hy
  exact hcl (hsub2 ⟨x, hx, rfl⟩)

theorem closure_leftIdeal_mul {S : Set A} (hleft : ∀ a : A, ∀ x ∈ S, a * x ∈ S)
    (a : A) {x : A} (hx : x ∈ closure S) : a * x ∈ closure S := by
  have hsub : (fun z : A => a * z) '' closure S ⊆ closure ((fun z : A => a * z) '' S) :=
    image_closure_subset_closure_image (continuous_const.mul continuous_id)
  refine closure_mono ?_ (hsub ⟨x, hx, rfl⟩)
  rintro _ ⟨z, hz, rfl⟩
  exact hleft a z hz

theorem closure_rightIdeal_mul {S : Set A} (hright : ∀ x ∈ S, ∀ a : A, x * a ∈ S)
    {x : A} (hx : x ∈ closure S) (a : A) : x * a ∈ closure S := by
  have hsub : (fun z : A => z * a) '' closure S ⊆ closure ((fun z : A => z * a) '' S) :=
    image_closure_subset_closure_image (continuous_id.mul continuous_const)
  refine closure_mono ?_ (hsub ⟨x, hx, rfl⟩)
  rintro _ ⟨z, hz, rfl⟩
  exact hright z hz a

section BicommutantTopology

theorem isClosed_commutant [T2Space A] (S : Set A) : IsClosed (commutant S) := by
  have heq : commutant S = ⋂ s ∈ S, { x : A | x * s = s * x } := by
    ext x
    simp [commutant]
  rw [heq]
  refine isClosed_biInter fun s _ => ?_
  exact isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)

theorem isClosed_bicommutant [T2Space A] (S : Set A) : IsClosed (bicommutant S) :=
  isClosed_commutant (commutant S)

end BicommutantTopology

section AlgebraicLoci

theorem isClosed_idempotents [T2Space A] : IsClosed { p : A | IsIdempotent p } :=
  isClosed_eq (continuous_id.mul continuous_id) continuous_id

theorem isClosed_nilpotents [T2Space A] (n : ℕ) : IsClosed { x : A | x ^ n = 0 } :=
  isClosed_eq (continuous_pow n) continuous_const

section StarLoci

variable [StarRing A] [ContinuousStar A]

omit [IsTopologicalRing A] in
theorem isClosed_selfAdjoint [T2Space A] : IsClosed { x : A | star x = x } :=
  isClosed_eq continuous_star continuous_id

theorem isClosed_projections [T2Space A] : IsClosed { p : A | IsProj p } := by
  have h : { p : A | IsProj p } = { p : A | IsIdempotent p } ∩ { p : A | star p = p } := by
    ext p
    rfl
  rw [h]
  exact isClosed_idempotents.inter isClosed_selfAdjoint

theorem isClosed_isometries [T2Space A] : IsClosed { v : A | star v * v = 1 } :=
  isClosed_eq (continuous_star.mul continuous_id) continuous_const

theorem isClosed_unitaries [T2Space A] :
    IsClosed { u : A | star u * u = 1 ∧ u * star u = 1 } := by
  have h : { u : A | star u * u = 1 ∧ u * star u = 1 } =
      { u : A | star u * u = 1 } ∩ { u : A | u * star u = 1 } := rfl
  rw [h]
  refine isClosed_isometries.inter ?_
  exact isClosed_eq (continuous_id.mul continuous_star) continuous_const

end StarLoci

end AlgebraicLoci

end TopologicalRingClosure

section SpectrumAndResolvent

section AlgebraicSpectrum

variable {𝕜 A : Type*} [Field 𝕜] [Ring A] [Algebra 𝕜 A]

/-- Spectrum of an element `a` in a noncommutative algebra `A` over `𝕜`. -/
def ncSpectrum (a : A) : Set 𝕜 :=
  { lam : 𝕜 | ¬ IsUnit (algebraMap 𝕜 A lam - a) }

private theorem isUnit_unit_mul_iff {u : Aˣ} {x : A} :
    IsUnit ((u : A) * x) ↔ IsUnit x := by
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨u⁻¹ * w, ?_⟩
    calc
      ((u⁻¹ * w : Aˣ) : A) = (↑u⁻¹ : A) * (w : A) := Units.val_mul _ _
      _ = (↑u⁻¹ : A) * ((u : A) * x) := by rw [← hw]
      _ = ((↑u⁻¹ : A) * (u : A)) * x := (mul_assoc _ _ _).symm
      _ = x := by rw [u.inv_mul, one_mul]
  · intro hx
    exact u.isUnit.mul hx

/-- **Noncommutative Jacobson Spectrum Commutation Theorem**:
for any `a b : A` in an arbitrary noncommutative algebra `A` and any nonzero `lam : 𝕜`,
`lam ∈ ncSpectrum (a * b) ↔ lam ∈ ncSpectrum (b * a)`. -/
theorem mem_ncSpectrum_mul_comm (a b : A) {lam : 𝕜} (hlam : lam ≠ 0) :
    lam ∈ ncSpectrum (a * b) ↔ lam ∈ ncSpectrum (b * a) := by
  dsimp [ncSpectrum]
  let ulam : Aˣ := Units.map (algebraMap 𝕜 A : 𝕜 →* A) (Units.mk0 lam hlam)
  have hulam_val : (ulam : A) = algebraMap 𝕜 A lam := rfl
  have hinv_eq : (algebraMap 𝕜 A lam) * (algebraMap 𝕜 A lam⁻¹) = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hlam, map_one]
  have hab : algebraMap 𝕜 A lam - a * b =
      (ulam : A) * (1 - (algebraMap 𝕜 A lam⁻¹ * a) * b) := by
    rw [hulam_val, mul_sub, mul_one, ← mul_assoc, ← mul_assoc, hinv_eq, one_mul]
  have hba : algebraMap 𝕜 A lam - b * a =
      (ulam : A) * (1 - b * (algebraMap 𝕜 A lam⁻¹ * a)) := by
    rw [hulam_val]
    have hcomm : algebraMap 𝕜 A lam * (b * (algebraMap 𝕜 A lam⁻¹ * a)) = b * a := by
      calc
        algebraMap 𝕜 A lam * (b * (algebraMap 𝕜 A lam⁻¹ * a))
            = (algebraMap 𝕜 A lam * b) * (algebraMap 𝕜 A lam⁻¹ * a) := by noncomm_ring
        _ = (b * algebraMap 𝕜 A lam) * (algebraMap 𝕜 A lam⁻¹ * a) := by
              rw [Algebra.commutes]
        _ = b * ((algebraMap 𝕜 A lam * algebraMap 𝕜 A lam⁻¹) * a) := by noncomm_ring
        _ = b * a := by rw [hinv_eq, one_mul]
    rw [mul_sub, mul_one, hcomm]
  rw [hab, hba, isUnit_unit_mul_iff, isUnit_unit_mul_iff,
    isUnit_one_sub_mul_comm (algebraMap 𝕜 A lam⁻¹ * a) b]

/-- **Noncommutative First Resolvent Identity**:
if `r₁` is a two-sided inverse of `lam • 1 - a` and `r₂` is a two-sided inverse of
`mu • 1 - a`, then `r₁ - r₂ = (mu - lam) • (r₁ * r₂)`. -/
theorem resolvent_sub_eq {a r₁ r₂ : A} {lam mu : 𝕜}
    (hr₁L : r₁ * (algebraMap 𝕜 A lam - a) = 1)
    (hr₂R : (algebraMap 𝕜 A mu - a) * r₂ = 1) :
    r₁ - r₂ = (mu - lam) • (r₁ * r₂) := by
  have hdiff : (algebraMap 𝕜 A mu - a) - (algebraMap 𝕜 A lam - a) =
      algebraMap 𝕜 A (mu - lam) := by
    rw [map_sub]
    noncomm_ring
  calc
    r₁ - r₂ = r₁ * ((algebraMap 𝕜 A mu - a) * r₂) - (r₁ * (algebraMap 𝕜 A lam - a)) * r₂ := by
          rw [hr₂R, hr₁L, mul_one, one_mul]
    _ = r₁ * ((algebraMap 𝕜 A mu - a) - (algebraMap 𝕜 A lam - a)) * r₂ := by noncomm_ring
    _ = r₁ * algebraMap 𝕜 A (mu - lam) * r₂ := by rw [hdiff]
    _ = (algebraMap 𝕜 A (mu - lam) * r₁) * r₂ := by rw [← Algebra.commutes]
    _ = algebraMap 𝕜 A (mu - lam) * (r₁ * r₂) := by noncomm_ring
    _ = (mu - lam) • (r₁ * r₂) := (Algebra.smul_def (mu - lam) (r₁ * r₂)).symm

/-- **Noncommutative Resolvent Commutation**:
two resolvents of the same element `a` at `lam` and `mu` commute (`r₁ * r₂ = r₂ * r₁`). -/
theorem resolvent_mul_comm {a r₁ r₂ : A} {lam mu : 𝕜}
    (hr₁L : r₁ * (algebraMap 𝕜 A lam - a) = 1)
    (hr₂L : r₂ * (algebraMap 𝕜 A mu - a) = 1)
    (hr₁R : (algebraMap 𝕜 A lam - a) * r₁ = 1)
    (hr₂R : (algebraMap 𝕜 A mu - a) * r₂ = 1) :
    r₁ * r₂ = r₂ * r₁ := by
  by_cases h : mu = lam
  · subst h
    have hr_eq : r₁ = r₂ := by
      calc
        r₁ = r₁ * ((algebraMap 𝕜 A mu - a) * r₂) := by rw [hr₂R, mul_one]
        _ = (r₁ * (algebraMap 𝕜 A mu - a)) * r₂ := (mul_assoc _ _ _).symm
        _ = r₂ := by rw [hr₁L, one_mul]
    rw [hr_eq]
  · have hsub1 : r₁ - r₂ = (mu - lam) • (r₁ * r₂) := resolvent_sub_eq hr₁L hr₂R
    have hsub2 : r₂ - r₁ = (lam - mu) • (r₂ * r₁) := resolvent_sub_eq hr₂L hr₁R
    have hsmul : (mu - lam) • (r₁ * r₂) = (mu - lam) • (r₂ * r₁) := by
      calc
        (mu - lam) • (r₁ * r₂) = r₁ - r₂ := hsub1.symm
        _ = -(r₂ - r₁) := by noncomm_ring
        _ = -((lam - mu) • (r₂ * r₁)) := by rw [hsub2]
        _ = (-(lam - mu)) • (r₂ * r₁) := by rw [neg_smul]
        _ = (mu - lam) • (r₂ * r₁) := by rw [neg_sub]
    have hne : mu - lam ≠ 0 := sub_ne_zero.mpr h
    calc
      r₁ * r₂ = (mu - lam)⁻¹ • ((mu - lam) • (r₁ * r₂)) := by
            rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
      _ = (mu - lam)⁻¹ • ((mu - lam) • (r₂ * r₁)) := by rw [hsmul]
      _ = r₂ * r₁ := by rw [smul_smul, inv_mul_cancel₀ hne, one_smul]

end AlgebraicSpectrum

section NormedSpectrum

variable {𝕜 A : Type*} [NormedField 𝕜] [NormedRing A] [NormedAlgebra 𝕜 A]
  [HasSummableGeomSeries A]

/-- The spectrum of any element in a normed algebra with summable geometric series is closed. -/
theorem isClosed_ncSpectrum (a : A) : IsClosed (ncSpectrum (𝕜 := 𝕜) a) := by
  have hpre : ncSpectrum (𝕜 := 𝕜) a =
      (fun lam : 𝕜 => algebraMap 𝕜 A lam - a) ⁻¹' nonunits A := by
    ext lam
    rfl
  rw [hpre]
  refine nonunits.isClosed.preimage ?_
  have hmap : (fun lam : 𝕜 => algebraMap 𝕜 A lam - a) = fun lam : 𝕜 => lam • (1 : A) - a := by
    ext lam
    rw [Algebra.algebraMap_eq_smul_one]
  rw [hmap]
  exact (continuous_id.smul continuous_const).sub continuous_const

/-- Spectral radius bound: every spectral value `lam ∈ ncSpectrum a` satisfies `‖lam‖ ≤ ‖a‖`. -/
theorem norm_le_of_mem_ncSpectrum (a : A) {lam : 𝕜}
    (hlam : lam ∈ ncSpectrum (𝕜 := 𝕜) a) : ‖lam‖ ≤ ‖a‖ := by
  by_contra hlt
  have hgt : ‖a‖ < ‖lam‖ := not_le.mp hlt
  have hnorm_pos : 0 < ‖lam‖ := lt_of_le_of_lt (norm_nonneg a) hgt
  have hne : lam ≠ 0 := norm_pos_iff.mp hnorm_pos
  have hsmall : ‖lam⁻¹ • a‖ < 1 := by
    have hle : ‖lam⁻¹ • a‖ ≤ ‖lam⁻¹‖ * ‖a‖ := norm_smul_le lam⁻¹ a
    have hmul : ‖lam‖⁻¹ * ‖a‖ < 1 := by
      calc
        ‖lam‖⁻¹ * ‖a‖ < ‖lam‖⁻¹ * ‖lam‖ :=
          mul_lt_mul_of_pos_left hgt (inv_pos.mpr hnorm_pos)
        _ = 1 := inv_mul_cancel₀ (ne_of_gt hnorm_pos)
    rw [norm_inv] at hle
    exact lt_of_le_of_lt hle hmul
  have hunit_sub : IsUnit (1 - lam⁻¹ • a) := by
    simpa [Units.val_oneSub] using (Units.oneSub (lam⁻¹ • a) hsmall).isUnit
  let ulam : Aˣ := Units.map (algebraMap 𝕜 A : 𝕜 →* A) (Units.mk0 lam hne)
  have hfact : algebraMap 𝕜 A lam - a = (ulam : A) * (1 - lam⁻¹ • a) := by
    have hulam_val : (ulam : A) = algebraMap 𝕜 A lam := rfl
    rw [hulam_val, mul_sub, mul_one, Algebra.smul_def, ← mul_assoc,
      ← map_mul, mul_inv_cancel₀ hne, map_one, one_mul]
  have hunit : IsUnit (algebraMap 𝕜 A lam - a) := by
    rw [hfact]
    exact ulam.isUnit.mul hunit_sub
  exact hlam hunit

/-- The spectrum of any element in a normed algebra with summable geometric series is bounded. -/
theorem isBounded_ncSpectrum (a : A) : Bornology.IsBounded (ncSpectrum (𝕜 := 𝕜) a) := by
  have hsub : ncSpectrum (𝕜 := 𝕜) a ⊆ Metric.closedBall (0 : 𝕜) ‖a‖ := by
    intro lam hlam
    rw [Metric.mem_closedBall, dist_zero_right]
    exact norm_le_of_mem_ncSpectrum a hlam
  exact Metric.isBounded_closedBall.subset hsub

end NormedSpectrum

end SpectrumAndResolvent

end InfoGeometry.Noncommutative.TopologicalRingSpectrumAndClosure
