/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.PrimeMellinJetSynthesis
import InfoGeometry.Canonical.ArithmeticExplicitFormulaNormalization

/-!
# Arithmetic Spectral Relative Faithfulness

Sharp reflection-pair curvature-visibility criterion for arithmetic relative faithfulness.
-/

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Canonical.ArithmeticSpectralRelativeFaithfulness
open PrimeMellinJetSynthesis SynthesisFaithfulnessCriterion

variable {n : ℕ} {a : Type*} [Fintype a] [DecidableEq a]
local notation "Mat" => Matrix a a ℂ

/-- Linear permutation of packet coefficients, not anti-linear conjugation. -/
def reflection (sigma : Fin n → Fin n) : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) where
  toFun v i := v (sigma i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem reflection_involutive (sigma : Fin n → Fin n) (hs : Function.Involutive sigma)
    (v : Fin n → ℂ) : reflection sigma (reflection sigma v) = v := by
  funext i
  exact congrArg v (hs i)

theorem reflection_id_iff (sigma : Fin n → Fin n) :
    reflection sigma = LinearMap.id ↔ ∀ i, sigma i = i := by
  classical
  constructor
  · intro h i
    by_contra hn
    let v : Fin n → ℂ := fun k => if k=i then 1 else 0
    have hh := congrArg (fun T : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) => T v i) h
    change v (sigma i) = v i at hh
    simp [v,hn] at hh
  · intro h
    apply LinearMap.ext
    intro v
    funext i
    change v (sigma i) = v i
    rw [h]

def mirror (z : ℂ) : ℂ := ⟨1-z.re,z.im⟩

theorem mirror_fixed_iff (z : ℂ) : mirror z = z ↔ z.re = 1/2 := by
  constructor
  · intro h
    have he := congrArg Complex.re h
    change 1-z.re=z.re at he
    linarith
  · intro h
    apply Complex.ext
    · change 1-z.re=z.re
      linarith
    · rfl

theorem reflection_critical_iff (z : Fin n → ℂ) (hz : Function.Injective z)
    (sigma : Fin n → Fin n) (hm : ∀ i, z (sigma i)=mirror (z i)) :
    reflection sigma = LinearMap.id ↔ ∀ i, (z i).re=1/2 := by
  rw [reflection_id_iff]
  constructor
  · intro h i
    apply (mirror_fixed_iff _).mp
    rw [← hm i,h i]
  · intro h i
    apply hz
    rw [hm,(mirror_fixed_iff _).mpr (h i)]

/-- Only one endpoint of each off-diagonal reflection pair must be visible. -/
def PairVisible (sigma : Fin n → Fin n) (F : Fin n → ℕ → Mat) : Prop :=
  ∀ i, sigma i ≠ i → ∃ j, F i j ≠ 0 ∨ F (sigma i) j ≠ 0

/-- Arithmetic separation removes the abstract transversality assumption:
it is equivalent to a local curvature-seed condition on each odd pair. -/
theorem relative_faithfulness_iff (z : Fin n → ℂ) (hz : Function.Injective z)
    (sigma : Fin n → Fin n) (hs : Function.Involutive sigma) (F : Fin n → ℕ → Mat) :
    FamilyTransverse (channel z F) (reflection sigma) ↔ PairVisible sigma F := by
  classical
  constructor
  · intro ht i hi
    by_contra hn
    have hzero (j : ℕ) : F i j = 0 ∧ F (sigma i) j = 0 := by
      constructor
      · by_contra h
        exact hn ⟨j,Or.inl h⟩
      · by_contra h
        exact hn ⟨j,Or.inr h⟩
    let v : Fin n → ℂ := fun j => if j=i then 1 else 0
    have hker : ∀ s, channel z F s (v-reflection sigma v)=0 := by
      apply (joint_kernel_iff z hz F _).mpr
      intro k j
      by_cases hk : k=i
      · subst k
        rw [(hzero j).1, smul_zero]
      · by_cases hsk : sigma k=i
        · have he : k=sigma i := by
            calc
              k = sigma (sigma k) := (hs k).symm
              _ = sigma i := congrArg sigma hsk
          rw [he,(hzero j).2,smul_zero]
        · change (v k-v (sigma k)) • F k j=0
          simp [v,hk,hsk]
    have h := congrFun (ht v hker) i
    change v i-v (sigma i)=0 at h
    simp [v,hi] at h
  · intro hvis v hv
    have hk := (joint_kernel_iff z hz F _).mp hv
    funext i
    change v i-v (sigma i)=0
    by_cases hi : sigma i=i
    · rw [hi,sub_self]
    · obtain ⟨j,hj⟩ := hvis i hi
      rcases hj with hj | hj
      · have he : (v-reflection sigma v) i=0 :=
          (smul_eq_zero.mp (hk i j)).resolve_right hj
        exact he
      · have he := (smul_eq_zero.mp (hk (sigma i) j)).resolve_right hj
        change v (sigma i)-v (sigma (sigma i))=0 at he
        rw [hs i] at he
        exact sub_eq_zero.mpr (sub_eq_zero.mp he).symm

/-- Uniform nilpotence reduces the exact visibility test to finite jet orders. -/
theorem finite_pair_visibility (sigma : Fin n → Fin n) (F : Fin n → ℕ → Mat)
    (k : ℕ) (hF : ∀ i j, k ≤ j → F i j = 0) :
    PairVisible sigma F ↔
      ∀ i, sigma i ≠ i → ∃ j : Fin k, F i j.val ≠ 0 ∨ F (sigma i) j.val ≠ 0 := by
  constructor
  · intro h i hi
    obtain ⟨j,hj⟩ := h i hi
    have hjk : j < k := by
      by_contra hn
      have hh := le_of_not_gt hn
      rw [hF i j hh,hF (sigma i) j hh] at hj
      simp at hj
    exact ⟨⟨j,hjk⟩,hj⟩
  · intro h i hi
    obtain ⟨j,hj⟩ := h i hi
    exact ⟨j.val,hj⟩

/-- In a certified commuting Drazin split, operator-valued relative visibility
reduces to the zeroth Peirce seed on either endpoint. -/
theorem drazin_pair_visibility_iff (sigma : Fin n → Fin n)
    (Gamma Omega N Q : Fin n → Mat) (hQ : ∀ i, Q i * N i = N i * Q i) :
    PairVisible sigma (drazinFeature Gamma Omega N Q) ↔
      ∀ i, sigma i ≠ i →
        drazinFeature Gamma Omega N Q i 0 ≠ 0 ∨
        drazinFeature Gamma Omega N Q (sigma i) 0 ≠ 0 := by
  constructor
  · intro h i hi
    obtain ⟨j,hj⟩ := h i hi
    rcases hj with hj | hj
    · exact Or.inl ((drazin_seed_visible_iff Gamma Omega N Q i (hQ i)).mp ⟨j,hj⟩)
    · exact Or.inr ((drazin_seed_visible_iff Gamma Omega N Q (sigma i)
        (hQ (sigma i))).mp ⟨j,hj⟩)
  · intro h i hi
    exact ⟨0,h i hi⟩

/-- Explicit formula with an arbitrarily small upper correction remains an
analytic obligation, while its required relative faithfulness is now proved. -/
theorem arithmetic_reduction {Test : Type*} (z : Fin n → ℂ)
    (hz : Function.Injective z) (sigma : Fin n → Fin n) (hs : Function.Involutive sigma)
    (hm : ∀ i, z (sigma i)=mirror (z i)) (F : Fin n → ℕ → Mat)
    (hvis : PairVisible sigma F) (B : Stage → Mat → Mat → ℝ)
    (hneg : ∀ s X Y, B s X (-Y) = -B s X Y)
    (hpos : ∀ s X, X ≠ 0 → 0 < B s X X)
    (Weil : Test → ℝ)
    (E : ArithmeticExplicitFormulaNormalization.OddTestRealization
      (reflection sigma) (channel z F) B Weil)
    (hw : ∀ g, 0 ≤ Weil g) : ∀ i, (z i).re=1/2 := by
  apply (reflection_critical_iff z hz sigma hm).mp
  exact ArithmeticExplicitFormulaNormalization.weil_positivity_implies_reflection_id
    (reflection sigma) (reflection_involutive sigma hs) (channel z F) B Weil E
    hneg hpos ((relative_faithfulness_iff z hz sigma hs F).mpr hvis) hw

end InfoGeometry.Canonical.ArithmeticSpectralRelativeFaithfulness
