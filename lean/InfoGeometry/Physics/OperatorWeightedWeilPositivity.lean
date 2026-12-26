/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Physics.PolarizedChiralCurvatureGram

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Physics.OperatorWeightedWeilPositivity
open InfoGeometry.Canonical
open InfoGeometry.Physics.PolarizedChiralCurvatureGram
open FiniteTomitaKuboMori Matrix
open scoped BigOperators

variable {ι I : Type*} [Fintype ι] [DecidableEq ι] [Fintype I]

def twist (σ : I → I) (v : I → ℝ) : I → ℝ := fun i => v (σ i)

def operatorWeil (p : ι → ℝ) (F : I → Matrix ι ι ℝ) (σ : I → I) (v : I → ℝ) : ℝ :=
  gramForm p F v (twist σ v)

theorem operatorWeil_eq_matrix (p : ι → ℝ) (F : I → Matrix ι ι ℝ)
    (σ : I → I) (v : I → ℝ) :
    operatorWeil p F σ v=∑ i, ∑ j, v i*gram p F i j*v (σ j) :=
  gramForm_eq_matrix p F v (twist σ v)

omit [Fintype ι] [DecidableEq ι] in
theorem synthesis_twist (F : I → Matrix ι ι ℝ) (σ : I → I)
    (hσ : Function.Involutive σ) (v : I → ℝ) :
    synthesis F (twist σ v)=synthesis (fun i => F (σ i)) v := by
  let e : I ≃ I := ⟨σ,σ,hσ,hσ⟩
  unfold synthesis twist
  calc
    (∑ i, v (σ i) • F i) = ∑ i, v (σ (σ i)) • F (σ i) :=
      (Equiv.sum_comp e (fun i => v (σ i) • F i)).symm
    _ = _ := Finset.sum_congr rfl fun i _ => by rw [hσ i]

/-- Sharp operator criterion even for singular Gram matrices: positivity
is equivalent to killing the entire anti-invariant synthesized sector.
No commutation hypothesis on the Gram is needed. -/
theorem operator_weil_positivity_iff_kernel (p : ι → ℝ) (hp : ∀ i, 0 < p i)
    (F : I → Matrix ι ι ℝ) (σ : I → I) (hσ : Function.Involutive σ) :
    (∀ v, 0 ≤ operatorWeil p F σ v) ↔
      ∀ v, synthesis F (v-twist σ v)=0 := by
  constructor
  · intro h v
    let a := v-twist σ v
    have ha : twist σ a= -a := by
      funext i
      simp only [twist,a,Pi.sub_apply,Pi.neg_apply]
      rw [hσ i]
      ring
    have hn := h a
    unfold operatorWeil gramForm at hn
    rw [ha,synthesis_neg,pair_neg_right] at hn
    change synthesis F a=0
    by_contra hne
    have hpos := kubo_pair_positive p hp (synthesis F a) hne
    linarith
  · intro h v
    have hh := h v
    rw [synthesis_sub] at hh
    have he := sub_eq_zero.mp hh
    unfold operatorWeil gramForm
    rw [← he]
    exact pair_nonneg p hp _

variable [DecidableEq I]

def basisVector (i : I) : I → ℝ := fun j => if j=i then 1 else 0

omit [Fintype ι] [DecidableEq ι] in
theorem synthesis_basis (F : I → Matrix ι ι ℝ) (i : I) :
    synthesis F (basisVector i)=F i := by
  unfold synthesis basisVector
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

omit [Fintype I] in
theorem twist_basis (σ : I → I) (hσ : Function.Involutive σ) (i : I) :
    twist σ (basisVector i)=basisVector (σ i) := by
  funext j
  by_cases h : j=σ i
  · subst j
    simp [twist,basisVector,hσ i]
  · have hh : σ j≠i := by
      intro he
      apply h
      rw [← hσ j,he]
    simp [twist,basisVector,h,hh]

/-- The positive form cannot distinguish a reflected pair unless their
operator features are distinct. This is stronger than diagonal weights. -/
theorem operator_weil_positivity_iff_features (p : ι → ℝ) (hp : ∀ i, 0 < p i)
    (F : I → Matrix ι ι ℝ) (σ : I → I) (hσ : Function.Involutive σ) :
    (∀ v, 0 ≤ operatorWeil p F σ v) ↔ ∀ i, F (σ i)=F i := by
  rw [operator_weil_positivity_iff_kernel p hp F σ hσ]
  constructor
  · intro h i
    have hh := h (basisVector i)
    rw [synthesis_sub,twist_basis σ hσ,synthesis_basis,synthesis_basis] at hh
    exact (sub_eq_zero.mp hh).symm
  · intro h v
    rw [synthesis_sub,synthesis_twist F σ hσ]
    simp only [h,sub_self]

theorem faithful_operator_weil_iff (p : ι → ℝ) (hp : ∀ i, 0 < p i)
    (F : I → Matrix ι ι ℝ) (hinj : Function.Injective F)
    (σ : I → I) (hσ : Function.Involutive σ) :
    (∀ v, 0 ≤ operatorWeil p F σ v) ↔ ∀ i, σ i=i := by
  rw [operator_weil_positivity_iff_features p hp F σ hσ]
  constructor
  · intro h i
    exact hinj (h i)
  · intro h i
    rw [h i]

/-- A nonzero difference of reflected curvature features produces an
explicit strictly negative test: the antisymmetric basis vector. -/
theorem reflected_pair_negative (p : ι → ℝ) (hp : ∀ i, 0 < p i)
    (F : I → Matrix ι ι ℝ) (σ : I → I) (hσ : Function.Involutive σ)
    (i : I) (hne : F i≠F (σ i)) :
    operatorWeil p F σ (basisVector i-basisVector (σ i)) < 0 := by
  let v := basisVector i-basisVector (σ i)
  have ht : twist σ v= -v := by
    funext j
    change basisVector i (σ j)-basisVector (σ i) (σ j) =
      -(basisVector i j-basisVector (σ i) j)
    have h₁ := congrFun (twist_basis σ hσ i) j
    have h₂ := congrFun (twist_basis σ hσ (σ i)) j
    change basisVector i (σ j)=basisVector (σ i) j at h₁
    change basisVector (σ i) (σ j)=basisVector (σ (σ i)) j at h₂
    rw [h₁,h₂,hσ i]
    ring
  have hn : synthesis F v≠0 := by
    change synthesis F (basisVector i-basisVector (σ i))≠0
    rw [synthesis_sub,synthesis_basis,synthesis_basis]
    exact sub_ne_zero.mpr hne
  change operatorWeil p F σ v < 0
  unfold operatorWeil gramForm
  rw [ht,synthesis_neg,pair_neg_right]
  exact neg_neg_of_pos (kubo_pair_positive p hp _ hn)

/-- Finite realization only: the spectral involution is supplied, not
inferred from the prime distribution. Pairwise separation suffices;
full linear independence of the Gram features is not needed. -/
theorem operator_critical_line_criterion {Test : Type*}
    (p : ι → ℝ) (hp : ∀ i, 0 < p i) (F : I → Matrix ι ι ℝ)
    (σ : I → I) (hσ : Function.Involutive σ)
    (hsep : ∀ i, σ i≠i → F (σ i)≠F i)
    (ρ : I → ℂ) (hinj : Function.Injective ρ)
    (hr : ∀ i, ρ (σ i)=1-star (ρ i))
    (eval : Test → I → ℝ) (hs : Function.Surjective eval) :
    (∀ t, 0 ≤ operatorWeil p F σ (eval t)) ↔ ∀ i, (ρ i).re=1/2 := by
  have hv : (∀ t, 0 ≤ operatorWeil p F σ (eval t)) ↔ (∀ v, 0 ≤ operatorWeil p F σ v) := by
    constructor
    · intro h v
      obtain ⟨t,rfl⟩ := hs v
      exact h t
    · intro h t
      exact h (eval t)
  rw [hv,operator_weil_positivity_iff_features p hp F σ hσ]
  constructor
  · intro h i
    have hi : σ i=i := by
      by_contra hn
      exact hsep i hn (h i)
    have hh := congrArg Complex.re (hr i)
    rw [hi] at hh
    simp at hh
    have hre : (ρ i).re = 1 / 2 := by
      linarith
    exact hre
  · intro h i
    have hi : σ i=i := by
      apply hinj
      rw [hr i]
      apply Complex.ext
      · simp [h i]
        norm_num
      · simp
    rw [hi]

end InfoGeometry.Physics.OperatorWeightedWeilPositivity
