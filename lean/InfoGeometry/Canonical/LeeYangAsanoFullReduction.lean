/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Tactic
import InfoGeometry.Algebra.FiniteSpinAlgebra
import Mathlib.Tactic.FieldSimp
import InfoGeometry.Canonical.LeeYangAsanoDigest
import InfoGeometry.Canonical.LeeYangAsanoNativeCore
import InfoGeometry.Canonical.LeeYangAsanoNondegeneratePrep
import InfoGeometry.Canonical.LeeYangAsanoEndpointNative
import InfoGeometry.Canonical.AsanoRuelleTopologicalEndpoint
import InfoGeometry.Canonical.AsanoRuelleNondegenerateBridge
import InfoGeometry.Canonical.AsanoRuelleNondegenerateClosure
import InfoGeometry.Canonical.AsanoRuelleSymmetricEndpoint
import InfoGeometry.Analysis.AsanoContractionNative
import InfoGeometry.AsanoRuelle.TopologicalEndpoint

/-!
# InfoGeometry.Canonical.LeeYangAsanoFullReduction

Native proof of full Asano A.1 for arbitrary closed forbidden sets.

This file is not a witness packet.

The nondegenerate branch is proved by a Möbius involution and connectedness of
the complex plane with at most one point removed. The `D = 0` and determinant
zero branches use the existing algebraic lemmas.
-/

noncomputable section

namespace InfoGeometry.Canonical.LeeYangAsanoNativeCore

open Filter

/-- Nondegenerate Asano root-localization target, proved below for closed sets. -/
@[rep_depth operator]
def AsanoNondegenerateTopologicalTheorem : Prop :=
  ∀ {K₁ K₂ : Set ℂ}
    {A B C D z : ℂ},
    (0 : ℂ) ∉ K₁ →
    (0 : ℂ) ∉ K₂ →
    IsClosed K₁ →
    IsClosed K₂ →
    D ≠ 0 →
    A * D - B * C ≠ 0 →
    (∀ z₁ z₂ : ℂ,
      z₁ ∉ K₁ →
      z₂ ∉ K₂ →
      asanoPhi A B C D z₁ z₂ ≠ 0) →
    A + D * z = 0 →
    z ∈ negProductSet K₁ K₂

/--
Bounded-left-branch native nondegenerate theorem (`K₂` bounded).

This is the concrete theorem currently closed by direct native proofs.
-/
@[rep_depth operator]
def AsanoNondegenerateTopologicalTheoremLeftBounded : Prop :=
  ∀ {K₁ K₂ : Set ℂ}
    {A B C D z : ℂ},
    (0 : ℂ) ∉ K₁ →
    (0 : ℂ) ∉ K₂ →
    IsClosed K₁ →
    Bornology.IsBounded K₂ →
    D ≠ 0 →
    A * D - B * C ≠ 0 →
    (∀ z₁ z₂ : ℂ,
      z₁ ∉ K₁ →
      z₂ ∉ K₂ →
      asanoPhi A B C D z₁ z₂ ≠ 0) →
    A + D * z = 0 →
    z ∈ negProductSet K₁ K₂

/--
Native nondegenerate theorem with combined boundedness:
`Bornology.IsBounded K₁ ∨ Bornology.IsBounded K₂`.
-/
@[rep_depth operator]
def AsanoNondegenerateTopologicalTheoremBoundedOr : Prop :=
  ∀ {K₁ K₂ : Set ℂ}
    {A B C D z : ℂ},
    (0 : ℂ) ∉ K₁ →
    (0 : ℂ) ∉ K₂ →
    IsClosed K₁ →
    IsClosed K₂ →
    (Bornology.IsBounded K₁ ∨ Bornology.IsBounded K₂) →
    D ≠ 0 →
    A * D - B * C ≠ 0 →
    (∀ z₁ z₂ : ℂ,
      z₁ ∉ K₁ →
      z₂ ∉ K₂ →
      asanoPhi A B C D z₁ z₂ ≠ 0) →
    A + D * z = 0 →
    z ∈ negProductSet K₁ K₂

private def asanoMobiusDomain (A B : ℂ) : Set ℂ :=
  {u | A + B * u ≠ 0}

private def asanoMobiusInvolution (A B C D u : ℂ) : ℂ :=
  -(A * (C + D * u)) / (D * (A + B * u))

private def asanoReciprocalImage (A D : ℂ) (K₂ : Set ℂ) : Set ℂ :=
  {0} ∪ {w | w ≠ 0 ∧ A / (D * w) ∈ K₂}

private theorem asano_reciprocalImage_closed
    {A D : ℂ} {K₂ : Set ℂ} (hD : D ≠ 0)
    (hK₂ : IsClosed K₂) : IsClosed (asanoReciprocalImage A D K₂) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro w hw
  have hw0 : w ≠ 0 := by
    intro hzero
    apply hw
    simp [asanoReciprocalImage, hzero]
  have hw₂ : A / (D * w) ∉ K₂ := by
    intro hmem
    apply hw
    simp only [asanoReciprocalImage, Set.mem_union, Set.mem_singleton_iff,
      Set.mem_setOf_eq]
    exact Or.inr ⟨hw0, hmem⟩
  have hden : D * w ≠ 0 := mul_ne_zero hD hw0
  have hcont : ContinuousAt (fun x : ℂ => A / (D * x)) w := by
    convert (continuousAt_const.div (continuousAt_const.mul continuousAt_id) hden) using 1
    rfl
  have hnear₂ : {x : ℂ | A / (D * x) ∉ K₂} ∈ nhds w :=
    hcont.preimage_mem_nhds (hK₂.isOpen_compl.mem_nhds hw₂)
  have hnear₀ : {x : ℂ | x ≠ 0} ∈ nhds w := isOpen_ne.mem_nhds hw0
  filter_upwards [hnear₂, hnear₀] with x hx₂ hx₀
  intro hxF
  have hxF' : x = 0 ∨ x ≠ 0 ∧ A / (D * x) ∈ K₂ := by
    simpa [asanoReciprocalImage, Set.mem_union, Set.mem_singleton_iff,
      Set.mem_setOf_eq] using hxF
  rcases hxF' with hxF' | ⟨_, hxF'⟩
  · exact hx₀ hxF'
  · exact hx₂ hxF'

private theorem asano_mobius_domain_connected {A B : ℂ} (hA : A ≠ 0) :
    IsConnected (asanoMobiusDomain A B) := by
  by_cases hB : B = 0
  · simpa [asanoMobiusDomain, hB, hA] using (isConnected_univ : IsConnected (Set.univ : Set ℂ))
  · have hroot : ∀ u : ℂ, A + B * u = 0 ↔ u = -A / B := by
      intro u
      constructor
      · intro hu
        have hmul : B * u = -A := by linear_combination hu
        calc
          u = (B * u) / B := by field_simp [hB]
          _ = -A / B := by rw [hmul]
      · rintro rfl
        field_simp [hB]
        ring_nf
    have hdom : asanoMobiusDomain A B = ({-A / B} : Set ℂ)ᶜ := by
      ext u
      simp only [asanoMobiusDomain, Set.mem_setOf_eq, Set.mem_compl_iff,
        Set.mem_singleton_iff]
      exact (hroot u).not
    rw [hdom]
    exact isConnected_compl_singleton_of_one_lt_rank
      (Complex.rank_real_complex ▸ Nat.one_lt_ofNat) _

private theorem asano_mobius_domain_dense {A B : ℂ} (hA : A ≠ 0) :
    Dense (asanoMobiusDomain A B) := by
  by_cases hB : B = 0
  · simp [asanoMobiusDomain, hB, hA]
  · have hroot : ∀ u : ℂ, A + B * u = 0 ↔ u = -A / B := by
      intro u
      constructor
      · intro hu
        have hmul : B * u = -A := by linear_combination hu
        calc
          u = (B * u) / B := by field_simp [hB]
          _ = -A / B := by rw [hmul]
      · rintro rfl
        field_simp [hB]
        ring_nf
    have hdom : asanoMobiusDomain A B = ({-A / B} : Set ℂ)ᶜ := by
      ext u
      simp only [asanoMobiusDomain, Set.mem_setOf_eq, Set.mem_compl_iff,
        Set.mem_singleton_iff]
      exact (hroot u).not
    rw [hdom]
    exact dense_compl_singleton _

private theorem asano_mobius_involution
    {A B C D u : ℂ} (hA : A ≠ 0) (hD : D ≠ 0) (hDet : A * D - B * C ≠ 0)
    (hu : A + B * u ≠ 0) :
    A + B * asanoMobiusInvolution A B C D u ≠ 0 ∧
      asanoMobiusInvolution A B C D (asanoMobiusInvolution A B C D u) = u := by
  have hden : D * (A + B * u) ≠ 0 := mul_ne_zero hD hu
  have himage : A + B * asanoMobiusInvolution A B C D u =
      (A * (A * D - B * C)) / (D * (A + B * u)) := by
    unfold asanoMobiusInvolution
    field_simp [hden]
    ring
  have himage_ne : A + B * asanoMobiusInvolution A B C D u ≠ 0 := by
    rw [himage]
    exact div_ne_zero (mul_ne_zero hA hDet) hden
  refine ⟨himage_ne, ?_⟩
  have hnum : C + D * asanoMobiusInvolution A B C D u =
      -(D * u * (A * D - B * C)) / (D * (A + B * u)) := by
    unfold asanoMobiusInvolution
    have hu' : A + u * B ≠ 0 := by simpa [mul_comm] using hu
    field_simp [hD, hu', hden]
    <;> ring
  change -(A * (C + D * asanoMobiusInvolution A B C D u)) /
    (D * (A + B * asanoMobiusInvolution A B C D u)) = u
  rw [hnum, himage]
  have hu' : A + u * B ≠ 0 := by simpa [mul_comm] using hu
  field_simp [hD, hu, hu', hA, hDet]
  <;> ring_nf

private theorem asano_mobius_maps_outside_to_reciprocalImage
    {K₁ K₂ : Set ℂ} {A B C D u : ℂ}
    (hA : A ≠ 0) (hD : D ≠ 0)
    (hPhi : ∀ z₁ z₂ : ℂ, z₁ ∉ K₁ → z₂ ∉ K₂ →
      asanoPhi A B C D z₁ z₂ ≠ 0)
    (hu₁ : u ∉ K₁) (huX : A + B * u ≠ 0) :
    asanoMobiusInvolution A B C D u ∈ asanoReciprocalImage A D K₂ := by
  by_cases hden : C + D * u = 0
  · left
    unfold asanoMobiusInvolution
    simp [hden]
  · let v := asanoRootMap A B C D u
    have hv0 : v ≠ 0 := by
      dsimp [v, asanoRootMap]
      exact neg_ne_zero.mpr (div_ne_zero huX hden)
    have hvK : v ∈ K₂ := by
      by_contra hvnot
      have hzero : asanoPhi A B C D u v = 0 := by
        exact asanoPhi_rootMap_zero (A := A) (B := B) (C := C) (D := D) hden
      exact (hPhi u v hu₁ hvnot) hzero
    right
    refine ⟨?_, ?_⟩
    · intro hzero
      have hnum : A * (C + D * u) ≠ 0 := mul_ne_zero hA hden
      have hden' : D * (A + B * u) ≠ 0 := mul_ne_zero hD huX
      have hne : -(A * (C + D * u)) / (D * (A + B * u)) ≠ 0 :=
        div_ne_zero (neg_ne_zero.mpr hnum) hden'
      exact hne (by simpa [asanoMobiusInvolution] using hzero)
    · have hquot : A / (D * asanoMobiusInvolution A B C D u) = v := by
        dsimp [v, asanoRootMap]
        unfold asanoMobiusInvolution
        field_simp [hD, huX, hden, hA] <;> ring_nf
      rw [hquot]
      exact hvK

/--
The nondegenerate Asano root-localization theorem for arbitrary closed
forbidden sets. The proof uses the involutive Möbius root map on the complement
of one point and connectedness of that punctured complex plane.
-/
@[rep_depth operator]
theorem asanoNondegenerateTopologicalTheorem_native :
    AsanoNondegenerateTopologicalTheorem := by
  intro K₁ K₂ A B C D z h0K₁ h0K₂ hClosed₁ hClosed₂ hD hDet hPhi hroot
  by_contra hzNot
  have hA : A ≠ 0 := by
    intro h
    have hbad : asanoPhi A B C D 0 0 = 0 := by simp [asanoPhi, h]
    exact (hPhi 0 0 h0K₁ h0K₂) hbad
  let X := asanoMobiusDomain A B
  let F := asanoReciprocalImage A D K₂
  have hXconn : IsConnected X := by
    simpa [X] using asano_mobius_domain_connected hA
  have hXdense : Dense X := by
    simpa [X] using asano_mobius_domain_dense hA
  have hFclosed : IsClosed F := by
    simpa [F] using asano_reciprocalImage_closed hD hClosed₂
  have hzval : z = -A / D := by
    have hDz : D * z = -A := by linear_combination hroot
    calc
      z = (D * z) / D := by field_simp [hD]
      _ = -A / D := by rw [hDz]
  have hF_subset : F ⊆ K₁ᶜ := by
    intro w hwF hwK₁
    have hwF' : w = 0 ∨ w ≠ 0 ∧ A / (D * w) ∈ K₂ := by
      simpa [F, asanoReciprocalImage, Set.mem_union, Set.mem_singleton_iff,
        Set.mem_setOf_eq] using hwF
    rcases hwF' with hwzero | ⟨hwne, hvK₂⟩
    · exact h0K₁ (by simpa [hwzero] using hwK₁)
    · have hprod : z = -(w * (A / (D * w))) := by
        rw [hzval]
        field_simp [hD, hwne] <;> ring_nf
      exact hzNot ⟨w, hwK₁, A / (D * w), hvK₂, hprod⟩
  have hUtoF : ∀ u : ℂ, u ∉ K₁ → u ∈ X → u ∈ F := by
    intro u hu₁ huX
    have hinv := asano_mobius_involution hA hD hDet huX
    have hTuX : asanoMobiusInvolution A B C D u ∈ X := hinv.1
    have hTuF : asanoMobiusInvolution A B C D u ∈ F := by
      exact asano_mobius_maps_outside_to_reciprocalImage
        hA hD hPhi hu₁ huX
    have hTu₁ : asanoMobiusInvolution A B C D u ∉ K₁ := hF_subset hTuF
    have hTTuF : asanoMobiusInvolution A B C D
        (asanoMobiusInvolution A B C D u) ∈ F := by
      exact asano_mobius_maps_outside_to_reciprocalImage
        hA hD hPhi hTu₁ hTuX
    simpa [hinv.2] using hTTuF
  have hFtoU : ∀ u : ℂ, u ∈ F → u ∈ X → u ∉ K₁ := by
    intro u huF huX
    exact hF_subset huF
  have hUF : {u : ℂ | u ∉ K₁ ∧ u ∈ X} = F ∩ X := by
    ext u
    constructor
    · rintro ⟨hu₁, huX⟩
      exact ⟨hUtoF u hu₁ huX, huX⟩
    · rintro ⟨huF, huX⟩
      exact ⟨hFtoU u huF huX, huX⟩
  have hU_eq_F_on_X : ∀ u : ℂ, u ∈ X → (u ∉ K₁ ↔ u ∈ F) := by
    intro u huX
    constructor
    · intro hu₁
      have huF : u ∈ F ∩ X := by
        rw [← hUF]
        exact ⟨hu₁, huX⟩
      exact huF.1
    · intro huF
      exact hF_subset huF
  have hcover : X ⊆ K₁ᶜ ∪ Fᶜ := by
    intro u huX
    by_cases hu₁ : u ∈ K₁
    · right
      intro huF
      exact hF_subset huF hu₁
    · exact Or.inl hu₁
  have hdisj : X ∩ (K₁ᶜ ∩ Fᶜ) = ∅ := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨huX, hu₁, huF⟩
    exact huF ((hU_eq_F_on_X u huX).mp hu₁)
  have hside : X ⊆ K₁ᶜ ∨ X ⊆ Fᶜ :=
    (isPreconnected_iff_subset_of_disjoint.mp hXconn.isPreconnected)
      K₁ᶜ Fᶜ hClosed₁.isOpen_compl hFclosed.isOpen_compl hcover hdisj
  have h0X : (0 : ℂ) ∈ X := by
    simp [X, asanoMobiusDomain, hA]
  have h0F : (0 : ℂ) ∈ F := by simp [F, asanoReciprocalImage]
  have hXsubsetF : X ⊆ F := by
    rcases hside with hK | hF
    · intro u huX
      exact (hU_eq_F_on_X u huX).mp (hK huX)
    · exfalso
      exact (hF h0X) h0F
  have hFdense : Dense F := hXdense.mono hXsubsetF
  have hFuniv : F = Set.univ := hFclosed.dense_iff.mp hFdense
  have hnonzero_subset : ({0} : Set ℂ)ᶜ ⊆ K₂ := by
    intro v hv
    let w := A / (D * v)
    have hw : w ≠ 0 := div_ne_zero hA (mul_ne_zero hD hv)
    have hwF : w ∈ F := by rw [hFuniv]; trivial
    have hvK : A / (D * w) ∈ K₂ := by
      have hwF' : w = 0 ∨ w ≠ 0 ∧ A / (D * w) ∈ K₂ := by
        simpa [F, asanoReciprocalImage, Set.mem_union, Set.mem_singleton_iff,
          Set.mem_setOf_eq] using hwF
      rcases hwF' with hwzero | ⟨_, hK₂⟩
      · exact (hw hwzero).elim
      · exact hK₂
    have hquot : A / (D * w) = v := by
      dsimp [w]
      field_simp [hD, hv, hA] <;> ring
    rw [hquot] at hvK
    exact hvK
  have hK₂dense : Dense K₂ := (dense_compl_singleton (0 : ℂ)).mono hnonzero_subset
  have hK₂univ : K₂ = Set.univ := hClosed₂.dense_iff.mp hK₂dense
  exact h0K₂ (by rw [hK₂univ]; simp)

/--
Direct realization of the bounded nondegenerate theorem from the native
Asano-Ruelle closure module.
-/
@[rep_depth operator]
theorem asanoNondegenerateTopologicalTheoremLeftBounded_native :
    AsanoNondegenerateTopologicalTheoremLeftBounded := by
  intro K₁ K₂ A B C D z h0K₁ h0K₂ hClosed₁ hBdd₂ hD hDet hPhi hroot
  exact
    InfoGeometry.Canonical.AsanoRuelle.asano_nondegenerate_closure_left_bdd
      A B C D z K₁ K₂ hD hDet hClosed₁ hBdd₂ h0K₁ h0K₂ hPhi hroot

/--
Direct realization of the combined-bounded native nondegenerate theorem.
-/
@[rep_depth operator]
theorem asanoNondegenerateTopologicalTheoremBoundedOr_native :
    AsanoNondegenerateTopologicalTheoremBoundedOr := by
  intro K₁ K₂ A B C D z h0K₁ h0K₂ hClosed₁ hClosed₂ hBddOr hD hDet hPhi hroot
  exact
    InfoGeometry.Canonical.AsanoRuelle.asano_nondegenerate_closure_bdd_or
      A B C D z K₁ K₂ hD hDet hClosed₁ hClosed₂ hBddOr h0K₁ h0K₂ hPhi hroot

/--
Direct bridge: the Asano-Ruelle source claim implies the abstract
nondegenerate topological Asano theorem.

This discharges the topological branch from a single literature-owned source
theorem surface, without endpoint certificates.
-/
@[rep_depth operator]
theorem asanoNondegenerateTopologicalTheorem_of_asanoRuelleSource
    (hAR :
      InfoGeometry.Canonical.LeeYangAsanoDigest.AsanoRuelleLemmaSourceClaim) :
    AsanoNondegenerateTopologicalTheorem := by
  intro K₁ K₂ A B C D z h0K₁ h0K₂ hClosed₁ hClosed₂ _hD _hDet hPhi hroot
  let P : InfoGeometry.Canonical.LeeYangAsanoDigest.TwoVarAffinePolynomial :=
    { A := A, B := B, C := C, D := D }
  have hPhiP :
      ∀ z₁ z₂ : ℂ, z₁ ∉ K₁ → z₂ ∉ K₂ →
        InfoGeometry.Canonical.LeeYangAsanoDigest.TwoVarAffinePolynomial.eval P z₁ z₂ ≠ 0 := by
    intro z₁ z₂ hz₁ hz₂
    simpa [P, InfoGeometry.Canonical.LeeYangAsanoDigest.TwoVarAffinePolynomial.eval, asanoPhi]
      using hPhi z₁ z₂ hz₁ hz₂
  by_contra hzNot
  have hzNotForbidden :
      z ∉ InfoGeometry.Canonical.LeeYangAsanoDigest.asanoForbiddenSet K₁ K₂ := by
    simpa [negProductSet, InfoGeometry.Canonical.LeeYangAsanoDigest.asanoForbiddenSet] using hzNot
  have hcontractNe :
      InfoGeometry.Canonical.LeeYangAsanoDigest.TwoVarAffinePolynomial.contract P z ≠ 0 :=
    hAR K₁ K₂ P h0K₁ h0K₂ hClosed₁ hClosed₂ hPhiP z hzNotForbidden
  have hcontractZero :
      InfoGeometry.Canonical.LeeYangAsanoDigest.TwoVarAffinePolynomial.contract P z = 0 := by
    simpa [P, InfoGeometry.Canonical.LeeYangAsanoDigest.TwoVarAffinePolynomial.contract, asanoPhi] using hroot
  exact hcontractNe hcontractZero

/--
Full Asano contraction derived directly from the Asano-Ruelle source claim.

This bypasses endpoint-certificate surfaces and routes through the single
source theorem bridge.
-/
@[rep_depth operator]
theorem asano_contraction_full_of_asanoRuelleSource
    (hAR :
      InfoGeometry.Canonical.LeeYangAsanoDigest.AsanoRuelleLemmaSourceClaim)
    {K₁ K₂ : Set ℂ}
    {A B C D z : ℂ}
    (h0K₁ : (0 : ℂ) ∉ K₁)
    (h0K₂ : (0 : ℂ) ∉ K₂)
    (hClosed₁ : IsClosed K₁)
    (hClosed₂ : IsClosed K₂)
    (hPhi :
      ∀ z₁ z₂ : ℂ,
        z₁ ∉ K₁ →
        z₂ ∉ K₂ →
        A + B * z₁ + C * z₂ + D * z₁ * z₂ ≠ 0)
    (hzOff : z ∉ negProductSet K₁ K₂) :
    A + D * z ≠ 0 := by
  let P : InfoGeometry.Canonical.LeeYangAsanoDigest.TwoVarAffinePolynomial :=
    { A := A, B := B, C := C, D := D }
  have hPhiP :
      ∀ z₁ z₂ : ℂ, z₁ ∉ K₁ → z₂ ∉ K₂ →
        InfoGeometry.Canonical.LeeYangAsanoDigest.TwoVarAffinePolynomial.eval P z₁ z₂ ≠ 0 := by
    intro z₁ z₂ hz₁ hz₂
    simpa [P, InfoGeometry.Canonical.LeeYangAsanoDigest.TwoVarAffinePolynomial.eval, asanoPhi]
      using hPhi z₁ z₂ hz₁ hz₂
  have hzOffForbidden :
      z ∉ InfoGeometry.Canonical.LeeYangAsanoDigest.asanoForbiddenSet K₁ K₂ := by
    simpa [negProductSet, InfoGeometry.Canonical.LeeYangAsanoDigest.asanoForbiddenSet] using hzOff
  have hcontractNe :
      InfoGeometry.Canonical.LeeYangAsanoDigest.TwoVarAffinePolynomial.contract P z ≠ 0 :=
    hAR K₁ K₂ P h0K₁ h0K₂ hClosed₁ hClosed₂ hPhiP z hzOffForbidden
  simpa [P, InfoGeometry.Canonical.LeeYangAsanoDigest.TwoVarAffinePolynomial.contract, asanoPhi]
    using hcontractNe

/--
Contrapositive root-localization form derived directly from the Asano-Ruelle
source claim.
-/
@[rep_depth operator]
theorem asano_contraction_root_mem_negProductSet_of_asanoRuelleSource
    (hAR :
      InfoGeometry.Canonical.LeeYangAsanoDigest.AsanoRuelleLemmaSourceClaim)
    {K₁ K₂ : Set ℂ}
    {A B C D z : ℂ}
    (h0K₁ : (0 : ℂ) ∉ K₁)
    (h0K₂ : (0 : ℂ) ∉ K₂)
    (hClosed₁ : IsClosed K₁)
    (hClosed₂ : IsClosed K₂)
    (hPhi :
      ∀ z₁ z₂ : ℂ,
        z₁ ∉ K₁ →
        z₂ ∉ K₂ →
        asanoPhi A B C D z₁ z₂ ≠ 0)
    (hroot : A + D * z = 0) :
    z ∈ negProductSet K₁ K₂ := by
  by_contra hzOff
  exact
    (asano_contraction_full_of_asanoRuelleSource
      hAR h0K₁ h0K₂ hClosed₁ hClosed₂ hPhi hzOff) hroot

/--
Paired full Asano closure derived directly from the Asano-Ruelle source claim:
1) outside forbidden set implies contraction nonvanishing;
2) contracted root implies forbidden-set membership.
-/
@[rep_depth operator]
theorem asano_contraction_pair_of_asanoRuelleSource
    (hAR :
      InfoGeometry.Canonical.LeeYangAsanoDigest.AsanoRuelleLemmaSourceClaim)
    {K₁ K₂ : Set ℂ}
    {A B C D z : ℂ}
    (h0K₁ : (0 : ℂ) ∉ K₁)
    (h0K₂ : (0 : ℂ) ∉ K₂)
    (hClosed₁ : IsClosed K₁)
    (hClosed₂ : IsClosed K₂)
    (hPhi :
      ∀ z₁ z₂ : ℂ,
        z₁ ∉ K₁ →
        z₂ ∉ K₂ →
        asanoPhi A B C D z₁ z₂ ≠ 0) :
    (z ∉ negProductSet K₁ K₂ → A + D * z ≠ 0)
      ∧ (A + D * z = 0 → z ∈ negProductSet K₁ K₂) := by
  refine ⟨?_, ?_⟩
  · intro hzOff
    exact
      asano_contraction_full_of_asanoRuelleSource
        hAR h0K₁ h0K₂ hClosed₁ hClosed₂ hPhi hzOff
  · intro hroot
    exact
      asano_contraction_root_mem_negProductSet_of_asanoRuelleSource
        hAR h0K₁ h0K₂ hClosed₁ hClosed₂ hPhi hroot

/--
The nondegenerate topological Asano theorem implies the closed-set
Asano-Ruelle source claim.
-/
@[rep_depth operator]
theorem asanoRuelleLemmaSourceClaimClosed_of_nondegenerateTopological
    (hTop : AsanoNondegenerateTopologicalTheorem) :
    InfoGeometry.Canonical.LeeYangAsanoDigest.AsanoRuelleLemmaSourceClaimClosed := by
  intro K1 K2 P h0K1 h0K2 hClosed1 hClosed2 hPhi z hzOff
  have hPhi' :
      ∀ z1 z2 : ℂ, z1 ∉ K1 → z2 ∉ K2 →
        asanoPhi P.A P.B P.C P.D z1 z2 ≠ 0 := by
    intro z1 z2 hz1 hz2
    simpa [asanoPhi, InfoGeometry.Canonical.LeeYangAsanoDigest.TwoVarAffinePolynomial.eval]
      using hPhi z1 z2 hz1 hz2
  have hzOff' : z ∉ negProductSet K1 K2 := by
    simpa [negProductSet, InfoGeometry.Canonical.LeeYangAsanoDigest.asanoForbiddenSet] using hzOff
  have hne : P.A + P.D * z ≠ 0 := by
    by_cases hD : P.D = 0
    · rw [hD]
      have hPhi0 :
          ∀ z1 z2 : ℂ,
            z1 ∉ K1 → z2 ∉ K2 →
              asanoPhi P.A P.B P.C 0 z1 z2 ≠ 0 := by
        intro z1 z2 hz1 hz2
        simpa [hD] using hPhi' z1 z2 hz1 hz2
      exact asano_contraction_D_eq_zero_nonzero h0K1 h0K2 hPhi0
    · by_cases hDet : P.A * P.D - P.B * P.C = 0
      · exact
          asano_det_zero_contraction_nonzero_off_negProductSet
            h0K1 h0K2 hD hDet hPhi' hzOff'
      · intro hroot
        exact hzOff'
          (hTop h0K1 h0K2 hClosed1 hClosed2 hD hDet hPhi' hroot)
  simpa [InfoGeometry.Canonical.LeeYangAsanoDigest.TwoVarAffinePolynomial.contract] using hne

/--
Bounded closed-set Asano-Ruelle source claim from the nondegenerate topological theorem.

This is the corrected positive theorem surface used by the Lee--Yang lane.
-/
@[rep_depth operator]
theorem asanoRuelleLemmaSourceClaimClosedBounded_of_nondegenerateTopological
    (hTop : AsanoNondegenerateTopologicalTheorem) :
    InfoGeometry.Canonical.LeeYangAsanoDigest.AsanoRuelleLemmaSourceClaimClosedBounded := by
  intro K1 K2 P h0K1 h0K2 hClosed1 hClosed2 _hB1 _hB2 hPhi z hzOff
  have hPhi' :
      ∀ z1 z2 : ℂ, z1 ∉ K1 → z2 ∉ K2 →
        asanoPhi P.A P.B P.C P.D z1 z2 ≠ 0 := by
    intro z1 z2 hz1 hz2
    simpa [asanoPhi, InfoGeometry.Canonical.LeeYangAsanoDigest.TwoVarAffinePolynomial.eval]
      using hPhi z1 z2 hz1 hz2
  have hzOff' : z ∉ negProductSet K1 K2 := by
    simpa [negProductSet, InfoGeometry.Canonical.LeeYangAsanoDigest.asanoForbiddenSet] using hzOff
  have hne : P.A + P.D * z ≠ 0 := by
    by_cases hD : P.D = 0
    · rw [hD]
      have hPhi0 :
          ∀ z1 z2 : ℂ,
            z1 ∉ K1 → z2 ∉ K2 →
              asanoPhi P.A P.B P.C 0 z1 z2 ≠ 0 := by
        intro z1 z2 hz1 hz2
        simpa [hD] using hPhi' z1 z2 hz1 hz2
      exact asano_contraction_D_eq_zero_nonzero h0K1 h0K2 hPhi0
    · by_cases hDet : P.A * P.D - P.B * P.C = 0
      · exact
          asano_det_zero_contraction_nonzero_off_negProductSet
            h0K1 h0K2 hD hDet hPhi' hzOff'
      · intro hroot
        exact hzOff'
          (hTop h0K1 h0K2 hClosed1 hClosed2 hD hDet hPhi' hroot)
  simpa [InfoGeometry.Canonical.LeeYangAsanoDigest.TwoVarAffinePolynomial.contract] using hne

/--
Conversely, the closed-set Asano-Ruelle source claim implies the abstract
nondegenerate topological Asano theorem.
-/
@[rep_depth operator]
theorem asanoNondegenerateTopologicalTheorem_of_asanoRuelleClosed
    (hARc :
      _root_.InfoGeometry.Canonical.LeeYangAsanoDigest.AsanoRuelleLemmaSourceClaimClosed) :
    AsanoNondegenerateTopologicalTheorem := by
  intro K₁ K₂ A B C D z h0K₁ h0K₂ hClosed₁ hClosed₂ _hD _hDet hPhi hroot
  let P : _root_.InfoGeometry.Canonical.LeeYangAsanoDigest.TwoVarAffinePolynomial :=
    { A := A, B := B, C := C, D := D }
  have hPhiP :
      ∀ z₁ z₂ : ℂ,
        z₁ ∉ K₁ → z₂ ∉ K₂ →
          _root_.InfoGeometry.Canonical.LeeYangAsanoDigest.TwoVarAffinePolynomial.eval P z₁ z₂ ≠ 0 := by
    intro z₁ z₂ hz₁ hz₂
    simpa [P, _root_.InfoGeometry.Canonical.LeeYangAsanoDigest.TwoVarAffinePolynomial.eval, asanoPhi]
      using hPhi z₁ z₂ hz₁ hz₂
  by_contra hzNot
  have hzOff :
      z ∉ _root_.InfoGeometry.Canonical.LeeYangAsanoDigest.asanoForbiddenSet K₁ K₂ := by
    simpa [negProductSet, _root_.InfoGeometry.Canonical.LeeYangAsanoDigest.asanoForbiddenSet] using hzNot
  have hne :
      _root_.InfoGeometry.Canonical.LeeYangAsanoDigest.TwoVarAffinePolynomial.contract P z ≠ 0 :=
    hARc K₁ K₂ P h0K₁ h0K₂ hClosed₁ hClosed₂ hPhiP z hzOff
  have hzero :
      _root_.InfoGeometry.Canonical.LeeYangAsanoDigest.TwoVarAffinePolynomial.contract P z = 0 := by
    simpa [P, _root_.InfoGeometry.Canonical.LeeYangAsanoDigest.TwoVarAffinePolynomial.contract, asanoPhi] using hroot
  exact hne hzero

/--
Bounded nondegenerate topological Asano theorem.

This is the bounded variant that exactly matches the corrected
closed-bounded source-claim surface.
-/
@[rep_depth operator]
def AsanoNondegenerateTopologicalTheoremBounded : Prop :=
  ∀ {K₁ K₂ : Set ℂ}
    {A B C D z : ℂ},
    (0 : ℂ) ∉ K₁ →
    (0 : ℂ) ∉ K₂ →
    IsClosed K₁ →
    IsClosed K₂ →
    Bornology.IsBounded K₁ →
    Bornology.IsBounded K₂ →
    D ≠ 0 →
    A * D - B * C ≠ 0 →
    (∀ z₁ z₂ : ℂ,
      z₁ ∉ K₁ →
      z₂ ∉ K₂ →
      asanoPhi A B C D z₁ z₂ ≠ 0) →
    A + D * z = 0 →
    z ∈ negProductSet K₁ K₂

/--
Closed-bounded Asano-Ruelle source claim implies the bounded nondegenerate
topological Asano theorem.
-/
@[rep_depth operator]
theorem asanoNondegenerateTopologicalTheoremBounded_of_asanoRuelleClosedBounded
    (hARcb :
      _root_.InfoGeometry.Canonical.LeeYangAsanoDigest.AsanoRuelleLemmaSourceClaimClosedBounded) :
    AsanoNondegenerateTopologicalTheoremBounded := by
  intro K₁ K₂ A B C D z h0K₁ h0K₂ hClosed₁ hClosed₂ hB1 hB2 _hD _hDet hPhi hroot
  let P : _root_.InfoGeometry.Canonical.LeeYangAsanoDigest.TwoVarAffinePolynomial :=
    { A := A, B := B, C := C, D := D }
  have hPhiP :
      ∀ z₁ z₂ : ℂ,
        z₁ ∉ K₁ → z₂ ∉ K₂ →
          _root_.InfoGeometry.Canonical.LeeYangAsanoDigest.TwoVarAffinePolynomial.eval P z₁ z₂ ≠ 0 := by
    intro z₁ z₂ hz₁ hz₂
    simpa [P, _root_.InfoGeometry.Canonical.LeeYangAsanoDigest.TwoVarAffinePolynomial.eval, asanoPhi]
      using hPhi z₁ z₂ hz₁ hz₂
  by_contra hzNot
  have hzOff :
      z ∉ _root_.InfoGeometry.Canonical.LeeYangAsanoDigest.asanoForbiddenSet K₁ K₂ := by
    simpa [negProductSet, _root_.InfoGeometry.Canonical.LeeYangAsanoDigest.asanoForbiddenSet] using hzNot
  have hne :
      _root_.InfoGeometry.Canonical.LeeYangAsanoDigest.TwoVarAffinePolynomial.contract P z ≠ 0 :=
    hARcb K₁ K₂ P h0K₁ h0K₂ hClosed₁ hClosed₂ hB1 hB2 hPhiP z hzOff
  have hzero :
      _root_.InfoGeometry.Canonical.LeeYangAsanoDigest.TwoVarAffinePolynomial.contract P z = 0 := by
    simpa [P, _root_.InfoGeometry.Canonical.LeeYangAsanoDigest.TwoVarAffinePolynomial.contract, asanoPhi] using hroot
  exact hne hzero

/--
Exact equivalence between the abstract nondegenerate topological Asano theorem
and the closed-set Asano-Ruelle source claim.
-/
@[rep_depth operator]
theorem asanoNondegenerateTopological_iff_asanoRuelleClosed :
    AsanoNondegenerateTopologicalTheorem ↔
      _root_.InfoGeometry.Canonical.LeeYangAsanoDigest.AsanoRuelleLemmaSourceClaimClosed := by
  constructor
  · exact asanoRuelleLemmaSourceClaimClosed_of_nondegenerateTopological
  · exact asanoNondegenerateTopologicalTheorem_of_asanoRuelleClosed

/--
Closed-set Asano-Ruelle source claim from the endpoint-nondegenerate hypothesis.
-/
@[rep_depth operator]
theorem asanoRuelleLemmaSourceClaimClosed_of_endpointNonDeg
    (hEndpointNonDeg :
      ∀ {K₁ K₂ : Set ℂ} {A B C D : ℂ},
        (0 : ℂ) ∉ K₁ →
        (0 : ℂ) ∉ K₂ →
        (∀ z₁ z₂ : ℂ,
          z₁ ∉ K₁ →
          z₂ ∉ K₂ →
          InfoGeometry.Analysis.AsanoContractionNative.asanoPoly A B C D z₁ z₂ ≠ 0) →
        D ≠ 0 →
        A * D - B * C ≠ 0 →
        ((C ≠ 0 ∧ -(C / D) ∈ K₁) ∨ (B ≠ 0 ∧ -(B / D) ∈ K₂))) :
    _root_.InfoGeometry.Canonical.LeeYangAsanoDigest.AsanoRuelleLemmaSourceClaimClosed := by
  exact
    _root_.InfoGeometry.Canonical.LeeYangAsanoDigest.asanoRuelleLemmaSourceClaim_of_endpointNonDeg
      hEndpointNonDeg

/--
Bounded closed-set Asano-Ruelle source claim from the endpoint-nondegenerate hypothesis.
-/
@[rep_depth operator]
theorem asanoRuelleLemmaSourceClaimClosedBounded_of_endpointNonDeg
    (hEndpointNonDeg :
      ∀ {K₁ K₂ : Set ℂ} {A B C D : ℂ},
        (0 : ℂ) ∉ K₁ →
        (0 : ℂ) ∉ K₂ →
        (∀ z₁ z₂ : ℂ,
          z₁ ∉ K₁ →
          z₂ ∉ K₂ →
          InfoGeometry.Analysis.AsanoContractionNative.asanoPoly A B C D z₁ z₂ ≠ 0) →
        D ≠ 0 →
        A * D - B * C ≠ 0 →
        ((C ≠ 0 ∧ -(C / D) ∈ K₁) ∨ (B ≠ 0 ∧ -(B / D) ∈ K₂))) :
    _root_.InfoGeometry.Canonical.LeeYangAsanoDigest.AsanoRuelleLemmaSourceClaimClosedBounded := by
  intro K1 K2 P h0K1 h0K2 hClosed1 hClosed2 _hB1 _hB2 hPhi z hzOff
  exact
    _root_.InfoGeometry.Canonical.LeeYangAsanoDigest.asanoRuelleLemmaSourceClaim_of_endpointNonDeg
      hEndpointNonDeg K1 K2 P h0K1 h0K2 hClosed1 hClosed2 hPhi z hzOff

/--
If the concrete endpoint-alternative theorem is available, then the abstract
nondegenerate topological Asano target is discharged.
-/
@[rep_depth operator]
theorem asanoNondegenerateTopologicalTheorem_of_endpoint
    (hEndpointNonDeg :
      ∀ {K₁ K₂ : Set ℂ} {A B C D z : ℂ},
        (0 : ℂ) ∉ K₁ →
        (0 : ℂ) ∉ K₂ →
        IsClosed K₁ →
        IsClosed K₂ →
        D ≠ 0 →
        A * D - B * C ≠ 0 →
        (∀ z₁ z₂ : ℂ,
          z₁ ∉ K₁ →
          z₂ ∉ K₂ →
          asanoPhi A B C D z₁ z₂ ≠ 0) →
        A + D * z = 0 →
        ((C ≠ 0 ∧ -(C / D) ∈ K₁) ∨ (B ≠ 0 ∧ -(B / D) ∈ K₂))) :
    AsanoNondegenerateTopologicalTheorem := by
  intro K₁ K₂ A B C D z h0K₁ h0K₂ hClosed₁ hClosed₂ hD hDet hPhi hroot
  have hend :
      (C ≠ 0 ∧ -(C / D) ∈ K₁) ∨ (B ≠ 0 ∧ -(B / D) ∈ K₂) :=
    hEndpointNonDeg h0K₁ h0K₂ hClosed₁ hClosed₂ hD hDet hPhi hroot
  exact
    asano_nondegenerate_root_mem_negProductSet_of_endpoint
      h0K₁ h0K₂ hD hPhi hroot hend

/--
Bounded nondegenerate topological Asano theorem from the explicit
topological-endpoint claim surface.
-/
@[rep_depth operator]
theorem asanoNondegenerateTopologicalTheoremBounded_of_topologicalEndpoint
    (hTop :
      ∀ {K₁ K₂ : Set ℂ} {A B C D z : ℂ},
        (h0K₁ : (0 : ℂ) ∉ K₁) →
        (h0K₂ : (0 : ℂ) ∉ K₂) →
        (hClosed₁ : IsClosed K₁) →
        (hClosed₂ : IsClosed K₂) →
        (hB₂ : Bornology.IsBounded K₂) →
        (hPhi :
          ∀ z₁ z₂ : ℂ,
            z₁ ∉ K₁ →
            z₂ ∉ K₂ →
            A + B * z₁ + C * z₂ + D * z₁ * z₂ ≠ 0) →
        (hD : D ≠ 0) →
        (hDet : A * D - B * C ≠ 0) →
        (hQ : A + D * z = 0) →
        InfoGeometry.AsanoRuelle.asanoRuelleTopologicalEndpointClaim
          K₁ K₂ hClosed₁ hClosed₂ hB₂ A B C D z hPhi hD hDet hQ) :
    AsanoNondegenerateTopologicalTheoremBounded := by
  intro K₁ K₂ A B C D z h0K₁ h0K₂ hClosed₁ hClosed₂ _hB₁ hB₂ hD hDet hPhi hroot
  have hend :
      (C ≠ 0 ∧ -(C / D) ∈ K₁) ∨ (B ≠ 0 ∧ -(B / D) ∈ K₂) := by
    have hclaim :=
      hTop h0K₁ h0K₂ hClosed₁ hClosed₂ hB₂
        (fun z₁ z₂ hz₁ hz₂ => hPhi z₁ z₂ hz₁ hz₂)
        hD hDet hroot
    simpa [InfoGeometry.AsanoRuelle.asanoRuelleTopologicalEndpointClaim, neg_div] using hclaim
  exact
    asano_nondegenerate_root_mem_negProductSet_of_endpoint
      h0K₁ h0K₂ hD hPhi hroot hend

/--
Pointwise endpoint alternative derived from the explicit topological-endpoint
claim surface.

This bridges `AsanoRuelle.TopologicalEndpoint` into the native nondegenerate
Asano lane for fixed coefficients and forbidden sets.
-/
@[rep_depth operator]
theorem endpoint_alternative_of_topologicalEndpoint_pointwise
    {K₁ K₂ : Set ℂ} {A B C D : ℂ}
    (h0K₁ : (0 : ℂ) ∉ K₁)
    (h0K₂ : (0 : ℂ) ∉ K₂)
    (hClosed₁ : IsClosed K₁)
    (hClosed₂ : IsClosed K₂)
    (hK₂_bdd : Bornology.IsBounded K₂)
    (hD : D ≠ 0)
    (hDet : A * D - B * C ≠ 0)
    (hPhi :
      ∀ z₁ z₂ : ℂ,
        z₁ ∉ K₁ →
        z₂ ∉ K₂ →
        asanoPhi A B C D z₁ z₂ ≠ 0)
    (hTop :
      ∀ z : ℂ, ∀ hQ : A + D * z = 0,
        InfoGeometry.AsanoRuelle.asanoRuelleTopologicalEndpointClaim
          K₁ K₂ hClosed₁ hClosed₂ hK₂_bdd
          A B C D z
          (fun z₁ z₂ hz₁ hz₂ => hPhi z₁ z₂ hz₁ hz₂)
          hD hDet hQ) :
    (C ≠ 0 ∧ -(C / D) ∈ K₁) ∨ (B ≠ 0 ∧ -(B / D) ∈ K₂) := by
  have hzf :
      InfoGeometry.Analysis.AsanoContractionNative.ZeroFreeOutside K₁ K₂ A B C D := by
    intro z₁ z₂ hz₁ hz₂
    simpa [InfoGeometry.Analysis.AsanoContractionNative.asanoPoly,
      InfoGeometry.Canonical.LeeYangAsanoNativeCore.asanoPhi]
      using hPhi z₁ z₂ hz₁ hz₂
  exact InfoGeometry.Analysis.AsanoContractionNative.nonDegenerate_endpoint_of_topologicalEndpointSpec
    hClosed₁ hClosed₂ hK₂_bdd hzf hD hDet
    (by
      intro z hQ
      simpa [InfoGeometry.AsanoRuelle.asanoRuelleTopologicalEndpointClaim] using hTop z hQ)

/--
Conditional full two-variable Asano contraction from the abstract
nondegenerate theorem hypothesis.

The unconditional native theorem is `asano_contraction_full_native` below.
-/
@[rep_depth operator]
theorem asano_contraction_full_of_nondegenerate_topology
    (hTop : AsanoNondegenerateTopologicalTheorem)
    {K₁ K₂ : Set ℂ}
    {A B C D z : ℂ}
    (h0K₁ : (0 : ℂ) ∉ K₁)
    (h0K₂ : (0 : ℂ) ∉ K₂)
    (hClosed₁ : IsClosed K₁)
    (hClosed₂ : IsClosed K₂)
    (hPhi :
      ∀ z₁ z₂ : ℂ,
        z₁ ∉ K₁ →
        z₂ ∉ K₂ →
        asanoPhi A B C D z₁ z₂ ≠ 0)
    (hzOff : z ∉ negProductSet K₁ K₂) :
    A + D * z ≠ 0 := by
  by_cases hD : D = 0
  · subst hD
    exact asano_contraction_D_eq_zero_nonzero h0K₁ h0K₂ hPhi

  by_cases hDet : A * D - B * C = 0
  · exact
      asano_det_zero_contraction_nonzero_off_negProductSet
        h0K₁ h0K₂ hD hDet hPhi hzOff

  · intro hroot
    exact hzOff
      (hTop
        h0K₁ h0K₂ hClosed₁ hClosed₂
        hD hDet hPhi hroot)

/--
Contrapositive root-location form of the full Asano contraction.

If `A + D*z = 0`, then `z` lies in the contracted forbidden set,
assuming the abstract nondegenerate topological theorem.
-/
@[rep_depth operator]
theorem asano_contraction_root_mem_negProductSet_of_nondegenerate_topology
    (hTop : AsanoNondegenerateTopologicalTheorem)
    {K₁ K₂ : Set ℂ}
    {A B C D z : ℂ}
    (h0K₁ : (0 : ℂ) ∉ K₁)
    (h0K₂ : (0 : ℂ) ∉ K₂)
    (hClosed₁ : IsClosed K₁)
    (hClosed₂ : IsClosed K₂)
    (hPhi :
      ∀ z₁ z₂ : ℂ,
        z₁ ∉ K₁ →
        z₂ ∉ K₂ →
        asanoPhi A B C D z₁ z₂ ≠ 0)
    (hroot : A + D * z = 0) :
    z ∈ negProductSet K₁ K₂ := by
  by_contra hzOff
  exact
    (asano_contraction_full_of_nondegenerate_topology
      hTop h0K₁ h0K₂ hClosed₁ hClosed₂ hPhi hzOff)
      hroot

/--
Unconditional closed-set Asano contraction. No boundedness hypothesis is
required on either forbidden set.
-/
@[rep_depth operator]
theorem asano_contraction_full_native
    {K₁ K₂ : Set ℂ}
    {A B C D z : ℂ}
    (h0K₁ : (0 : ℂ) ∉ K₁)
    (h0K₂ : (0 : ℂ) ∉ K₂)
    (hClosed₁ : IsClosed K₁)
    (hClosed₂ : IsClosed K₂)
    (hPhi : ∀ z₁ z₂ : ℂ,
      z₁ ∉ K₁ → z₂ ∉ K₂ → asanoPhi A B C D z₁ z₂ ≠ 0)
    (hzOff : z ∉ negProductSet K₁ K₂) :
    A + D * z ≠ 0 :=
  asano_contraction_full_of_nondegenerate_topology
    asanoNondegenerateTopologicalTheorem_native
    h0K₁ h0K₂ hClosed₁ hClosed₂ hPhi hzOff

/-- A zero of the contracted affine polynomial lies in the forbidden product. -/
@[rep_depth operator]
theorem asano_contraction_root_mem_negProductSet_native
    {K₁ K₂ : Set ℂ}
    {A B C D z : ℂ}
    (h0K₁ : (0 : ℂ) ∉ K₁)
    (h0K₂ : (0 : ℂ) ∉ K₂)
    (hClosed₁ : IsClosed K₁)
    (hClosed₂ : IsClosed K₂)
    (hPhi : ∀ z₁ z₂ : ℂ,
      z₁ ∉ K₁ → z₂ ∉ K₂ → asanoPhi A B C D z₁ z₂ ≠ 0)
    (hroot : A + D * z = 0) :
    z ∈ negProductSet K₁ K₂ := by
  by_contra hzOff
  exact (asano_contraction_full_native
    h0K₁ h0K₂ hClosed₁ hClosed₂ hPhi hzOff) hroot

/--
Paired full Asano closure under the abstract nondegenerate topological branch:
1) outside forbidden set implies contraction nonvanishing;
2) contracted root implies forbidden-set membership.
-/
@[rep_depth operator]
theorem asano_contraction_pair_of_nondegenerate_topology
    (hTop : AsanoNondegenerateTopologicalTheorem)
    {K₁ K₂ : Set ℂ}
    {A B C D z : ℂ}
    (h0K₁ : (0 : ℂ) ∉ K₁)
    (h0K₂ : (0 : ℂ) ∉ K₂)
    (hClosed₁ : IsClosed K₁)
    (hClosed₂ : IsClosed K₂)
    (hPhi :
      ∀ z₁ z₂ : ℂ,
        z₁ ∉ K₁ →
        z₂ ∉ K₂ →
        asanoPhi A B C D z₁ z₂ ≠ 0) :
    (z ∉ negProductSet K₁ K₂ → A + D * z ≠ 0)
      ∧ (A + D * z = 0 → z ∈ negProductSet K₁ K₂) := by
  refine ⟨?_, ?_⟩
  · intro hzOff
    exact asano_contraction_full_of_nondegenerate_topology
      hTop h0K₁ h0K₂ hClosed₁ hClosed₂ hPhi hzOff
  · intro hroot
    exact asano_contraction_root_mem_negProductSet_of_nondegenerate_topology
      hTop h0K₁ h0K₂ hClosed₁ hClosed₂ hPhi hroot

/--
Contrapositive form under the abstract nondegenerate topological branch:
outside the forbidden set, the contracted polynomial cannot vanish.
-/
@[rep_depth operator]
theorem not_root_of_not_mem_negProductSet_of_nondegenerate_topology
    (hTop : AsanoNondegenerateTopologicalTheorem)
    {K₁ K₂ : Set ℂ}
    {A B C D z : ℂ}
    (h0K₁ : (0 : ℂ) ∉ K₁)
    (h0K₂ : (0 : ℂ) ∉ K₂)
    (hClosed₁ : IsClosed K₁)
    (hClosed₂ : IsClosed K₂)
    (hPhi :
      ∀ z₁ z₂ : ℂ,
        z₁ ∉ K₁ →
        z₂ ∉ K₂ →
        asanoPhi A B C D z₁ z₂ ≠ 0)
    (hzOff : z ∉ negProductSet K₁ K₂) :
    ¬ (A + D * z = 0) := by
  intro hroot
  exact hzOff
    (asano_contraction_root_mem_negProductSet_of_nondegenerate_topology
      hTop h0K₁ h0K₂ hClosed₁ hClosed₂ hPhi hroot)

/--
Full two-variable Asano contraction from a concrete nondegenerate endpoint
alternative hypothesis.

This removes the abstract nondegenerate root-membership premise and replaces it
with the endpoint alternative used by the native endpoint theorem.
-/
@[rep_depth operator]
theorem asano_contraction_full_of_endpoint_nondegenerate
    (hEndpointNonDeg :
      ∀ {K₁ K₂ : Set ℂ} {A B C D z : ℂ},
        (0 : ℂ) ∉ K₁ →
        (0 : ℂ) ∉ K₂ →
        IsClosed K₁ →
        IsClosed K₂ →
        D ≠ 0 →
        A * D - B * C ≠ 0 →
        (∀ z₁ z₂ : ℂ,
          z₁ ∉ K₁ →
          z₂ ∉ K₂ →
          asanoPhi A B C D z₁ z₂ ≠ 0) →
        A + D * z = 0 →
        ((C ≠ 0 ∧ -(C / D) ∈ K₁) ∨ (B ≠ 0 ∧ -(B / D) ∈ K₂)))
    {K₁ K₂ : Set ℂ}
    {A B C D z : ℂ}
    (h0K₁ : (0 : ℂ) ∉ K₁)
    (h0K₂ : (0 : ℂ) ∉ K₂)
    (hClosed₁ : IsClosed K₁)
    (hClosed₂ : IsClosed K₂)
    (hPhi :
      ∀ z₁ z₂ : ℂ,
        z₁ ∉ K₁ →
        z₂ ∉ K₂ →
        asanoPhi A B C D z₁ z₂ ≠ 0)
    (hzOff : z ∉ negProductSet K₁ K₂) :
    A + D * z ≠ 0 :=
  asano_contraction_full_of_nondegenerate_topology
    (asanoNondegenerateTopologicalTheorem_of_endpoint hEndpointNonDeg)
    h0K₁ h0K₂ hClosed₁ hClosed₂ hPhi hzOff

/--
Full Asano contraction from the concrete topological-left endpoint theorem.

This removes explicit endpoint assumptions and consumes the proved
`asano_endpoint_disjunction_left` surface (bounded `K₂`, closed `K₁`).
-/
@[rep_depth operator]
theorem asano_contraction_full_of_topological_left
    {K₁ K₂ : Set ℂ}
    {A B C D z : ℂ}
    (h0K₁ : (0 : ℂ) ∉ K₁)
    (h0K₂ : (0 : ℂ) ∉ K₂)
    (hClosed₁ : IsClosed K₁)
    (hClosed₂ : IsClosed K₂)
    (hBdd₂ : Bornology.IsBounded K₂)
    (hPhi :
      ∀ z₁ z₂ : ℂ,
        z₁ ∉ K₁ →
        z₂ ∉ K₂ →
        asanoPhi A B C D z₁ z₂ ≠ 0)
    (hzOff : z ∉ negProductSet K₁ K₂) :
    A + D * z ≠ 0 := by
  by_cases hD : D = 0
  · subst hD
    exact asano_contraction_D_eq_zero_nonzero h0K₁ h0K₂ hPhi
  · by_cases hdet : A * D - B * C = 0
    · exact asano_det_zero_contraction_nonzero_off_negProductSet
        h0K₁ h0K₂ hD hdet hPhi hzOff
    · intro hroot
      exact hzOff
        (asano_nondegenerate_root_mem_negProductSet_of_topological_left
          h0K₁ h0K₂ hClosed₁ hBdd₂ hD hdet hPhi hroot)

/--
Full Asano contraction from the combined symmetric endpoint disjunction:
`K₁`, `K₂` closed and at least one bounded.
-/
@[rep_depth operator]
theorem asano_contraction_full_of_topological_combined
    {K₁ K₂ : Set ℂ}
    {A B C D z : ℂ}
    (h0K₁ : (0 : ℂ) ∉ K₁)
    (h0K₂ : (0 : ℂ) ∉ K₂)
    (hClosed₁ : IsClosed K₁)
    (hClosed₂ : IsClosed K₂)
    (hBddOr : Bornology.IsBounded K₁ ∨ Bornology.IsBounded K₂)
    (hPhi :
      ∀ z₁ z₂ : ℂ,
        z₁ ∉ K₁ →
        z₂ ∉ K₂ →
        asanoPhi A B C D z₁ z₂ ≠ 0)
    (hzOff : z ∉ negProductSet K₁ K₂) :
    A + D * z ≠ 0 := by
  by_cases hD : D = 0
  · subst hD
    exact asano_contraction_D_eq_zero_nonzero h0K₁ h0K₂ hPhi
  · by_cases hDet : A * D - B * C = 0
    · exact asano_det_zero_contraction_nonzero_off_negProductSet
        h0K₁ h0K₂ hD hDet hPhi hzOff
    · intro hroot
      have hEnd :
          (C ≠ 0 ∧ -(C / D) ∈ K₁) ∨ (B ≠ 0 ∧ -(B / D) ∈ K₂) := by
        simpa [neg_div] using
          InfoGeometry.Canonical.AsanoRuelleSymmetricEndpoint.asano_endpoint_disjunction_combined
            A B C D K₁ K₂ hD hDet hClosed₁ hClosed₂ hBddOr h0K₁ h0K₂ hPhi
      exact hzOff
        (asano_nondegenerate_root_mem_negProductSet_of_endpoint
          h0K₁ h0K₂ hD hPhi hroot hEnd)

/--
Contrapositive root-location form of endpoint-based full Asano contraction.

If `A + D*z = 0`, then `z` lies in the contracted forbidden set, assuming the
concrete nondegenerate endpoint alternative hypothesis.
-/
@[rep_depth operator]
theorem asano_contraction_root_mem_negProductSet_of_endpoint_nondegenerate
    (hEndpointNonDeg :
      ∀ {K₁ K₂ : Set ℂ} {A B C D z : ℂ},
        (0 : ℂ) ∉ K₁ →
        (0 : ℂ) ∉ K₂ →
        IsClosed K₁ →
        IsClosed K₂ →
        D ≠ 0 →
        A * D - B * C ≠ 0 →
        (∀ z₁ z₂ : ℂ,
          z₁ ∉ K₁ →
          z₂ ∉ K₂ →
          asanoPhi A B C D z₁ z₂ ≠ 0) →
        A + D * z = 0 →
        ((C ≠ 0 ∧ -(C / D) ∈ K₁) ∨ (B ≠ 0 ∧ -(B / D) ∈ K₂)))
    {K₁ K₂ : Set ℂ}
    {A B C D z : ℂ}
    (h0K₁ : (0 : ℂ) ∉ K₁)
    (h0K₂ : (0 : ℂ) ∉ K₂)
    (hClosed₁ : IsClosed K₁)
    (hClosed₂ : IsClosed K₂)
    (hPhi :
      ∀ z₁ z₂ : ℂ,
        z₁ ∉ K₁ →
        z₂ ∉ K₂ →
        asanoPhi A B C D z₁ z₂ ≠ 0)
    (hroot : A + D * z = 0) :
    z ∈ negProductSet K₁ K₂ := by
  by_contra hzOff
  exact
    (asano_contraction_full_of_endpoint_nondegenerate
      hEndpointNonDeg h0K₁ h0K₂ hClosed₁ hClosed₂ hPhi hzOff)
      hroot

/--
Paired full endpoint-based Asano closure:
1) outside forbidden set implies the contracted polynomial is nonzero;
2) a contracted root lies in the forbidden set.
-/
@[rep_depth operator]
theorem asano_contraction_pair_of_endpoint_nondegenerate
    (hEndpointNonDeg :
      ∀ {K₁ K₂ : Set ℂ} {A B C D z : ℂ},
        (0 : ℂ) ∉ K₁ →
        (0 : ℂ) ∉ K₂ →
        IsClosed K₁ →
        IsClosed K₂ →
        D ≠ 0 →
        A * D - B * C ≠ 0 →
        (∀ z₁ z₂ : ℂ,
          z₁ ∉ K₁ →
          z₂ ∉ K₂ →
          asanoPhi A B C D z₁ z₂ ≠ 0) →
        A + D * z = 0 →
        ((C ≠ 0 ∧ -(C / D) ∈ K₁) ∨ (B ≠ 0 ∧ -(B / D) ∈ K₂)))
    {K₁ K₂ : Set ℂ}
    {A B C D z : ℂ}
    (h0K₁ : (0 : ℂ) ∉ K₁)
    (h0K₂ : (0 : ℂ) ∉ K₂)
    (hClosed₁ : IsClosed K₁)
    (hClosed₂ : IsClosed K₂)
    (hPhi :
      ∀ z₁ z₂ : ℂ,
        z₁ ∉ K₁ →
        z₂ ∉ K₂ →
        asanoPhi A B C D z₁ z₂ ≠ 0) :
    (z ∉ negProductSet K₁ K₂ → A + D * z ≠ 0)
      ∧ (A + D * z = 0 → z ∈ negProductSet K₁ K₂) :=
  asano_contraction_pair_of_nondegenerate_topology
    (asanoNondegenerateTopologicalTheorem_of_endpoint hEndpointNonDeg)
    h0K₁ h0K₂ hClosed₁ hClosed₂ hPhi

/--
Endpoint-based paired closure: first-component readout.
-/
@[rep_depth operator]
theorem asano_contraction_full_of_endpoint_nondegenerate_via_pair
    (hEndpointNonDeg :
      ∀ {K₁ K₂ : Set ℂ} {A B C D z : ℂ},
        (0 : ℂ) ∉ K₁ →
        (0 : ℂ) ∉ K₂ →
        IsClosed K₁ →
        IsClosed K₂ →
        D ≠ 0 →
        A * D - B * C ≠ 0 →
        (∀ z₁ z₂ : ℂ,
          z₁ ∉ K₁ →
          z₂ ∉ K₂ →
          asanoPhi A B C D z₁ z₂ ≠ 0) →
        A + D * z = 0 →
        ((C ≠ 0 ∧ -(C / D) ∈ K₁) ∨ (B ≠ 0 ∧ -(B / D) ∈ K₂)))
    {K₁ K₂ : Set ℂ}
    {A B C D z : ℂ}
    (h0K₁ : (0 : ℂ) ∉ K₁)
    (h0K₂ : (0 : ℂ) ∉ K₂)
    (hClosed₁ : IsClosed K₁)
    (hClosed₂ : IsClosed K₂)
    (hPhi :
      ∀ z₁ z₂ : ℂ,
        z₁ ∉ K₁ →
        z₂ ∉ K₂ →
        asanoPhi A B C D z₁ z₂ ≠ 0)
    (hzOff : z ∉ negProductSet K₁ K₂) :
    A + D * z ≠ 0 := by
  exact (asano_contraction_pair_of_endpoint_nondegenerate
    hEndpointNonDeg h0K₁ h0K₂ hClosed₁ hClosed₂ hPhi).1 hzOff

/--
Contrapositive form of endpoint-based full Asano contraction:
outside the forbidden set, the contracted polynomial cannot vanish.
-/
@[rep_depth operator]
theorem not_root_of_not_mem_negProductSet_of_endpoint_nondegenerate
    (hEndpointNonDeg :
      ∀ {K₁ K₂ : Set ℂ} {A B C D z : ℂ},
        (0 : ℂ) ∉ K₁ →
        (0 : ℂ) ∉ K₂ →
        IsClosed K₁ →
        IsClosed K₂ →
        D ≠ 0 →
        A * D - B * C ≠ 0 →
        (∀ z₁ z₂ : ℂ,
          z₁ ∉ K₁ →
          z₂ ∉ K₂ →
          asanoPhi A B C D z₁ z₂ ≠ 0) →
        A + D * z = 0 →
        ((C ≠ 0 ∧ -(C / D) ∈ K₁) ∨ (B ≠ 0 ∧ -(B / D) ∈ K₂)))
    {K₁ K₂ : Set ℂ}
    {A B C D z : ℂ}
    (h0K₁ : (0 : ℂ) ∉ K₁)
    (h0K₂ : (0 : ℂ) ∉ K₂)
    (hClosed₁ : IsClosed K₁)
    (hClosed₂ : IsClosed K₂)
    (hPhi :
      ∀ z₁ z₂ : ℂ,
        z₁ ∉ K₁ →
        z₂ ∉ K₂ →
        asanoPhi A B C D z₁ z₂ ≠ 0)
    (hzOff : z ∉ negProductSet K₁ K₂) :
    ¬ (A + D * z = 0) := by
  intro hroot
  exact hzOff
    (asano_contraction_root_mem_negProductSet_of_endpoint_nondegenerate
      hEndpointNonDeg h0K₁ h0K₂ hClosed₁ hClosed₂ hPhi hroot)

end InfoGeometry.Canonical.LeeYangAsanoNativeCore
