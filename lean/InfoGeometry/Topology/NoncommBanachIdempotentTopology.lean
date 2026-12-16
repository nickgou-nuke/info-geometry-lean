/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Algebraic.NoncommMoritaPeirceEquivalence
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.UnitInterval
import Mathlib.Tactic.NoncommRing

/-!
# Noncommutative Banach-Ring Idempotent Topology and Homotopy Invariance of K₀-Classes

Formalizes the noncommutative analytic/topological stability of idempotents over any
noncommutative normed ring with summable geometric series `[NormedRing A] [HasSummableGeomSeries A]`
(covering all noncommutative Banach algebras and C*-algebras, without commutativity):

1. **Kato–Riesz Intertwiner `katoIntertwiner e f := e * f + (1 - e) * (1 - f)`:**
   - Bare-ring algebraic identities `katoIntertwiner_eq_one_sub` and `mul_katoIntertwiner`.
   - Whenever `‖e - f‖ * ‖1 - 2 * f‖ < 1`, `katoIntertwiner e f` is an explicit unit
     (`katoIntertwinerUnit`) conjugating `f` to `e` (`SimilarIdem e f`, `AlgEquivIdem e f`,
     and `CornerRing e he ≃+* CornerRing f hf`).
2. **Clopen Equivalence Classes on `Idem A := {e : A // e * e = e}`:**
   - Both similarity classes (`SimilarIdem`) and algebraic K₀-equivalence classes
     (`AlgEquivIdem`) are clopen (`IsClopen`) in the subspace topology of `Idem A`.
3. **Connected & Path-Homotopy Invariance:**
   - Continuous families `γ : C(X, Idem A)` from any `[PreconnectedSpace X]` (in particular
     homotopies on `unitInterval`) preserve `SimilarIdem`, `AlgEquivIdem`, and Peirce corner ring
     isomorphism classes `CornerRing (γ x₀).1 _ ≃+* CornerRing (γ x₁).1 _`.
-/

namespace InfoGeometry.Topology.NoncommBanachIdempotent

open InfoGeometry.Algebraic.NoncommMoritaPeirce

section KatoIntertwinerAlgebra

variable {A : Type*} [Ring A]

/-- Kato–Riesz intertwiner `U(e, f) := e f + (1 - e)(1 - f)` in an arbitrary ring `A`. -/
def katoIntertwiner (e f : A) : A :=
  e * f + (1 - e) * (1 - f)

lemma katoIntertwiner_eq_one_sub {e f : A} (hf : f * f = f) :
    katoIntertwiner e f = 1 - (e - f) * (1 - 2 * f) := by
  unfold katoIntertwiner
  rw [two_mul]
  calc e * f + (1 - e) * (1 - f)
      = 1 - (e - f) * (1 - (f + f)) - 2 * (f - f * f) := by noncomm_ring
    _ = 1 - (e - f) * (1 - (f + f)) := by rw [hf, sub_self, mul_zero, sub_zero]

lemma mul_katoIntertwiner {e f : A} (he : e * e = e) (hf : f * f = f) :
    e * katoIntertwiner e f = katoIntertwiner e f * f := by
  unfold katoIntertwiner
  calc e * (e * f + (1 - e) * (1 - f))
      = (e * e) * f + (e - e * e) * (1 - f) := by noncomm_ring
    _ = e * f := by rw [he, sub_self, zero_mul, add_zero]
    _ = e * (f * f) + (1 - e) * (f - f * f) := by rw [hf, sub_self, mul_zero, add_zero]
    _ = (e * f + (1 - e) * (1 - f)) * f := by noncomm_ring

end KatoIntertwinerAlgebra

section NormedRingKatoStability

variable {A : Type*} [NormedRing A] [HasSummableGeomSeries A]

/-- Explicit unit `katoIntertwinerUnit` when `‖e - f‖ * ‖1 - 2 * f‖ < 1`. -/
noncomputable def katoIntertwinerUnit {e f : A} (hf : f * f = f)
    (hnorm : ‖e - f‖ * ‖1 - 2 * f‖ < 1) : Aˣ :=
  Units.copy
    (Units.oneSub ((e - f) * (1 - 2 * f)) (lt_of_le_of_lt (norm_mul_le _ _) hnorm))
    (katoIntertwiner e f)
    (katoIntertwiner_eq_one_sub hf)
    _ rfl

@[simp]
lemma katoIntertwinerUnit_val {e f : A} (hf : f * f = f)
    (hnorm : ‖e - f‖ * ‖1 - 2 * f‖ < 1) :
    ((katoIntertwinerUnit hf hnorm : Aˣ) : A) = katoIntertwiner e f :=
  rfl

theorem katoIntertwinerUnit_conj {e f : A} (he : e * e = e) (hf : f * f = f)
    (hnorm : ‖e - f‖ * ‖1 - 2 * f‖ < 1) :
    ((katoIntertwinerUnit hf hnorm : Aˣ) : A) * f *
        (((katoIntertwinerUnit hf hnorm)⁻¹ : Aˣ) : A) = e := by
  let u : Aˣ := katoIntertwinerUnit hf hnorm
  calc (u : A) * f * ((u⁻¹ : Aˣ) : A)
      = (e * (u : A)) * ((u⁻¹ : Aˣ) : A) := by
          rw [show (u : A) * f = e * (u : A) from (mul_katoIntertwiner he hf).symm]
    _ = e * ((u : A) * ((u⁻¹ : Aˣ) : A)) := by noncomm_ring
    _ = e := by simp

theorem similarIdem_of_norm_mul_lt_one {e f : A} (he : e * e = e) (hf : f * f = f)
    (hnorm : ‖e - f‖ * ‖1 - 2 * f‖ < 1) : SimilarIdem e f :=
  ⟨katoIntertwinerUnit hf hnorm, katoIntertwinerUnit_conj he hf hnorm⟩

theorem algEquivIdem_of_norm_mul_lt_one {e f : A} (he : e * e = e) (hf : f * f = f)
    (hnorm : ‖e - f‖ * ‖1 - 2 * f‖ < 1) : AlgEquivIdem e f :=
  algEquivIdem_of_similar he hf (similarIdem_of_norm_mul_lt_one he hf hnorm)

theorem cornerRingEquiv_of_norm_mul_lt_one {e f : A} (he : e * e = e) (hf : f * f = f)
    (hnorm : ‖e - f‖ * ‖1 - 2 * f‖ < 1) :
    Nonempty (CornerRing e he ≃+* CornerRing f hf) :=
  CornerRing.cornerRingEquiv_nonempty_of_algEquivIdem hf
    (algEquivIdem_of_norm_mul_lt_one he hf hnorm)

/-- When the reflection `1 - 2 * f` has norm `≤ 1` (e.g., orthogonal projections in C*-algebras),
`‖e - f‖ < 1` suffices for similarity and `AlgEquivIdem`. -/
theorem similarIdem_of_norm_sub_lt_one {e f : A} (he : e * e = e) (hf : f * f = f)
    (hrefl : ‖1 - 2 * f‖ ≤ 1) (hdist : ‖e - f‖ < 1) : SimilarIdem e f := by
  refine similarIdem_of_norm_mul_lt_one he hf ?_
  calc ‖e - f‖ * ‖1 - 2 * f‖ ≤ ‖e - f‖ * 1 :=
        mul_le_mul_of_nonneg_left hrefl (norm_nonneg _)
    _ = ‖e - f‖ := mul_one _
    _ < 1 := hdist

end NormedRingKatoStability

section IdempotentSpaceTopology

variable (A : Type*) [NormedRing A] [HasSummableGeomSeries A]

/-- The topological space of idempotents `{e : A // e * e = e}` with the induced metric/subspace
topology from a noncommutative normed ring `A`. -/
abbrev Idem := {e : A // e * e = e}

variable {A}

omit [HasSummableGeomSeries A] in
private lemma norm_mul_reflection_lt_one_of_dist_lt {e f : Idem A}
    (h : dist e f < (‖1 - 2 * f.1‖ + 1)⁻¹) : ‖e.1 - f.1‖ * ‖1 - 2 * f.1‖ < 1 := by
  have hden_pos : 0 < ‖1 - 2 * f.1‖ + 1 := by
    have := norm_nonneg (1 - 2 * f.1)
    linarith
  have hdist : ‖e.1 - f.1‖ < (‖1 - 2 * f.1‖ + 1)⁻¹ := by
    simpa [Subtype.dist_eq, dist_eq_norm] using h
  calc ‖e.1 - f.1‖ * ‖1 - 2 * f.1‖
      ≤ ‖e.1 - f.1‖ * (‖1 - 2 * f.1‖ + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
    _ < (‖1 - 2 * f.1‖ + 1)⁻¹ * (‖1 - 2 * f.1‖ + 1) :=
        mul_lt_mul_of_pos_right hdist hden_pos
    _ = 1 := inv_mul_cancel₀ hden_pos.ne'

theorem isOpen_similarClass (e₀ : Idem A) :
    IsOpen {f : Idem A | SimilarIdem e₀.1 f.1} := by
  rw [Metric.isOpen_iff]
  intro f₀ hf₀
  have hpos : 0 < (‖1 - 2 * f₀.1‖ + 1)⁻¹ := by
    apply inv_pos.mpr
    have := norm_nonneg (1 - 2 * f₀.1)
    linarith
  refine ⟨(‖1 - 2 * f₀.1‖ + 1)⁻¹, hpos, fun f hf => ?_⟩
  rw [Metric.mem_ball] at hf
  have hsim : SimilarIdem f.1 f₀.1 :=
    similarIdem_of_norm_mul_lt_one f.2 f₀.2 (norm_mul_reflection_lt_one_of_dist_lt hf)
  exact similarIdem_trans hf₀ (similarIdem_symm hsim)

theorem isClopen_similarClass (e₀ : Idem A) :
    IsClopen {f : Idem A | SimilarIdem e₀.1 f.1} := by
  refine ⟨?_, isOpen_similarClass e₀⟩
  rw [← isOpen_compl_iff]
  have hcompl : ({f : Idem A | SimilarIdem e₀.1 f.1})ᶜ =
      ⋃ (g : Idem A) (_ : ¬ SimilarIdem e₀.1 g.1), {f : Idem A | SimilarIdem g.1 f.1} := by
    ext f
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    constructor
    · intro hne
      exact ⟨f, hne, similarIdem_refl f.1⟩
    · rintro ⟨g, hg, hgf⟩ he
      exact hg (similarIdem_trans he (similarIdem_symm hgf))
  rw [hcompl]
  exact isOpen_iUnion fun g => isOpen_iUnion fun _ => isOpen_similarClass g

theorem isOpen_algEquivClass (e₀ : Idem A) :
    IsOpen {f : Idem A | AlgEquivIdem e₀.1 f.1} := by
  rw [Metric.isOpen_iff]
  intro f₀ hf₀
  have hpos : 0 < (‖1 - 2 * f₀.1‖ + 1)⁻¹ := by
    apply inv_pos.mpr
    have := norm_nonneg (1 - 2 * f₀.1)
    linarith
  refine ⟨(‖1 - 2 * f₀.1‖ + 1)⁻¹, hpos, fun f hf => ?_⟩
  rw [Metric.mem_ball] at hf
  have heq : AlgEquivIdem f.1 f₀.1 :=
    algEquivIdem_of_norm_mul_lt_one f.2 f₀.2 (norm_mul_reflection_lt_one_of_dist_lt hf)
  exact algEquivIdem_trans hf₀ (algEquivIdem_symm heq)

theorem isClopen_algEquivClass (e₀ : Idem A) :
    IsClopen {f : Idem A | AlgEquivIdem e₀.1 f.1} := by
  refine ⟨?_, isOpen_algEquivClass e₀⟩
  rw [← isOpen_compl_iff]
  have hcompl : ({f : Idem A | AlgEquivIdem e₀.1 f.1})ᶜ =
      ⋃ (g : Idem A) (_ : ¬ AlgEquivIdem e₀.1 g.1), {f : Idem A | AlgEquivIdem g.1 f.1} := by
    ext f
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    constructor
    · intro hne
      exact ⟨f, hne, algEquivIdem_refl f.2⟩
    · rintro ⟨g, hg, hgf⟩ he
      exact hg (algEquivIdem_trans he (algEquivIdem_symm hgf))
  rw [hcompl]
  exact isOpen_iUnion fun g => isOpen_iUnion fun _ => isOpen_algEquivClass g

section HomotopyInvariance

/-- **Connected Invariance of Similarity:** any continuous family `γ : C(X, Idem A)` from a
preconnected space `X` keeps all values conjugate-similar in `Aˣ`. -/
theorem connected_similarIdem {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    (γ : C(X, Idem A)) (x₀ x₁ : X) : SimilarIdem (γ x₀).1 (γ x₁).1 := by
  let S : Set X := γ ⁻¹' {f : Idem A | SimilarIdem (γ x₀).1 f.1}
  have hclopen : IsClopen S := (isClopen_similarClass (γ x₀)).preimage γ.continuous
  have hdisj := isClopen_iff.mp hclopen
  rcases hdisj with hemp | huniv
  · have hx₀ : x₀ ∈ S := similarIdem_refl (γ x₀).1
    rw [hemp] at hx₀
    exact False.elim hx₀
  · have hx₁ : x₁ ∈ S := huniv.symm ▸ Set.mem_univ x₁
    exact hx₁

/-- **Connected Invariance of K₀-Equivalence:** any continuous family `γ : C(X, Idem A)` from
a preconnected space preserves `AlgEquivIdem`. -/
theorem connected_algEquivIdem {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    (γ : C(X, Idem A)) (x₀ x₁ : X) : AlgEquivIdem (γ x₀).1 (γ x₁).1 :=
  algEquivIdem_of_similar (γ x₀).2 (γ x₁).2 (connected_similarIdem γ x₀ x₁)

/-- **Connected Invariance of Peirce Corner Rings:** continuous families of idempotents over any
preconnected base induce isomorphic noncommutative Peirce corner rings. -/
theorem connected_cornerRingEquiv {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    (γ : C(X, Idem A)) (x₀ x₁ : X) :
    Nonempty (CornerRing (γ x₀).1 (γ x₀).2 ≃+* CornerRing (γ x₁).1 (γ x₁).2) :=
  CornerRing.cornerRingEquiv_nonempty_of_algEquivIdem (γ x₁).2
    (connected_algEquivIdem γ x₀ x₁)

/-- **Path-Homotopy Invariance (`unitInterval`):** homotopic idempotents in any noncommutative
Banach ring are conjugate-similar, algebraically equivalent, and have isomorphic Peirce corner rings. -/
theorem homotopy_similarIdem (γ : C(unitInterval, Idem A)) :
    SimilarIdem (γ 0).1 (γ 1).1 :=
  connected_similarIdem γ 0 1

theorem homotopy_algEquivIdem (γ : C(unitInterval, Idem A)) :
    AlgEquivIdem (γ 0).1 (γ 1).1 :=
  connected_algEquivIdem γ 0 1

theorem homotopy_cornerRingEquiv (γ : C(unitInterval, Idem A)) :
    Nonempty (CornerRing (γ 0).1 (γ 0).2 ≃+* CornerRing (γ 1).1 (γ 1).2) :=
  connected_cornerRingEquiv γ 0 1

end HomotopyInvariance

end IdempotentSpaceTopology

end InfoGeometry.Topology.NoncommBanachIdempotent
