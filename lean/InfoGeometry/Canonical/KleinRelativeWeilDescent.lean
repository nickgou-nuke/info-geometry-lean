/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Canonical.RelativeBerezinianSchur
import InfoGeometry.Canonical.CurvatureDrazinSpectralJet

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Canonical.KleinRelativeWeilDescent
open Matrix VirtualSpectralMeasure RelativeDistributionalSpectralShift RelativeBerezinianSchur
open KleinPinSpectralEquivariance KleinEquivariantMaurerCartan
open KleinPresentedGroup KleinBerezinianCocycle KleinPinMultiplierComparison
open KleinPinProjectiveLift KleinGlobalBerezinianDescent
open CategoryTheory groupCohomology
open scoped SchwartzMap BigOperators

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {X : Type*} [MulAction KleinGroup X]

/-- Scalar relative determinant descends even when the projective lifts have
a nontrivial multiplier. This does not imply line-bundle descent. -/
def descendedRelativeBer (E E₀ : X → Matrix ι ι ℝ) (O O₀ : X → Matrix κ κ ℝ)
    (U U₀ : KleinGroup → (Matrix ι ι ℝ)ˣ) (V V₀ : KleinGroup → (Matrix κ κ ℝ)ˣ)
    (he : ∀ g x, E (g • x) = transport (U g) (E x))
    (hr : ∀ g x, E₀ (g • x) = transport (U₀ g) (E₀ x))
    (ho : ∀ g x, O (g • x) = transport (V g) (O x))
    (hs : ∀ g x, O₀ (g • x) = transport (V₀ g) (O₀ x)) :
    StrictFactor.BaseQuot (X := X) → ℝ → ℝ :=
  Quotient.lift (fun x z => relativeBer (E x) (E₀ x) (O x) (O₀ x) z) (by
    intro x y h
    obtain ⟨g,hg⟩ := MulAction.mem_orbit_iff.mp h
    funext z
    rw [← hg, he, hr, ho, hs, relative_transport])

/-- Relative virtual multiplicities and their cumulative shift descend under
grade-preserving equivariance. -/
def descendedRelativeSpectrum (e r : X → ι → ℝ) (o s : X → κ → ℝ)
    (U U₀ : KleinGroup → Equiv.Perm ι) (V V₀ : KleinGroup → Equiv.Perm κ)
    (he : ∀ g x, e (g • x) = e x ∘ U g)
    (hr : ∀ g x, r (g • x) = r x ∘ U₀ g)
    (ho : ∀ g x, o (g • x) = o x ∘ V g)
    (hs : ∀ g x, s (g • x) = s x ∘ V₀ g) :
    StrictFactor.BaseQuot (X := X) → Spectrum :=
  fun q => relative (KleinVirtualSpectrumDescent.descendedVirtualSpectrum e o U V he ho q)
    (KleinVirtualSpectrumDescent.descendedVirtualSpectrum r s U₀ V₀ hr hs q)

theorem descended_relative_rank_zero (e r : X → ι → ℝ) (o s : X → κ → ℝ)
    (U U₀ : KleinGroup → Equiv.Perm ι) (V V₀ : KleinGroup → Equiv.Perm κ)
    (he : ∀ g x, e (g • x) = e x ∘ U g)
    (hr : ∀ g x, r (g • x) = r x ∘ U₀ g)
    (ho : ∀ g x, o (g • x) = o x ∘ V g)
    (hs : ∀ g x, s (g • x) = s x ∘ V₀ g) (q : StrictFactor.BaseQuot (X := X)) :
    KleinVirtualSpectrumDescent.virtualRank (descendedRelativeSpectrum e r o s U U₀ V V₀ he hr ho hs q) = 0 := by
  induction q using Quotient.inductionOn with
  | h x => exact relative_virtual_rank_zero (e x) (r x) (o x) (s x)

/-- Relative determinant lines carry the difference of two graded multipliers. -/
def gradedMultiplier (E : ProjectiveLift (Matrix ι ι ℝ)ˣ)
    (O : ProjectiveLift (Matrix κ κ ℝ)ˣ) : Multiplier :=
  subtract (dimensionMultiplier (Fintype.card ι) E.multiplier)
    (dimensionMultiplier (Fintype.card κ) O.multiplier)

theorem relative_pin_class (E E₀ : ProjectiveLift (Matrix ι ι ℝ)ˣ)
    (O O₀ : ProjectiveLift (Matrix κ κ ℝ)ˣ) :
    H2π Coeff (nativeCocycle (subtract (gradedMultiplier E O) (gradedMultiplier E₀ O₀))) =
      kleinClass ((Fintype.card ι : F₂) * (defect E.multiplier - defect E₀.multiplier) -
        (Fintype.card κ : F₂) * (defect O.multiplier - defect O₀.multiplier)) := by
  rw [comparison_class]
  unfold gradedMultiplier
  simp only [defect_subtract, dimension_defect]
  congr 1
  rw [mul_sub, mul_sub]
  abel

theorem relative_pin_anomaly_cancels (E E₀ : ProjectiveLift (Matrix ι ι ℝ)ˣ)
    (O O₀ : ProjectiveLift (Matrix κ κ ℝ)ˣ)
    (he : defect E.multiplier = defect E₀.multiplier)
    (ho : defect O.multiplier = defect O₀.multiplier) :
    defect (subtract (gradedMultiplier E O) (gradedMultiplier E₀ O₀)) = 0 := by
  unfold gradedMultiplier
  simp [defect_subtract, dimension_defect, he, ho]

/-- Actual strict relative transition factor from cancellation of the
relative Klein obstruction. The factor is rephased rather than assumed strict. -/
def relativeStrictFactor {u v : Multiplier} (T : ProjectiveFactor X u)
    (T₀ : ProjectiveFactor X v) (h : defect u = defect v) : StrictFactor X := by
  have hz : defect (subtract u v) = 0 := by rw [defect_subtract, h, sub_self]
  let hf := primitive_of_defect_zero (subtract u v) hz
  exact strictOfPrimitive (berFactor T T₀) (Classical.choose hf) (Classical.choose_spec hf)

theorem relative_strict_factor_exists {u v : Multiplier} (T : ProjectiveFactor X u)
    (T₀ : ProjectiveFactor X v) (h : defect u = defect v) :
    Nonempty (StrictFactor X) := ⟨relativeStrictFactor T T₀ h⟩

/-- The actual matrix determinant factors yield a strict relative
Berezinian transition rule under equality of the grade-wise defects. -/
def relativeMatrixStrictFactor (E E₀ : ProjectiveLift (Matrix ι ι ℝ)ˣ)
    (O O₀ : ProjectiveLift (Matrix κ κ ℝ)ˣ)
    (hE : ∀ t, (↑(E.z t) : Matrix ι ι ℝ) = sign t • 1)
    (hE₀ : ∀ t, (↑(E₀.z t) : Matrix ι ι ℝ) = sign t • 1)
    (hO : ∀ t, (↑(O.z t) : Matrix κ κ ℝ) = sign t • 1)
    (hO₀ : ∀ t, (↑(O₀.z t) : Matrix κ κ ℝ) = sign t • 1)
    (he : defect E.multiplier = defect E₀.multiplier)
    (ho : defect O.multiplier = defect O₀.multiplier) : StrictFactor X :=
  relativeStrictFactor
    (berFactor (determinantFactor E hE) (determinantFactor O hO))
    (berFactor (determinantFactor E₀ hE₀) (determinantFactor O₀ hO₀))
    (by
      change defect (gradedMultiplier E O) = defect (gradedMultiplier E₀ O₀)
      exact sub_eq_zero.mp (by
        rw [← defect_subtract]
        exact relative_pin_anomaly_cancels E E₀ O O₀ he ho))

/-- The relative atomic measure as a genuine tempered distribution. -/
def atomicDistribution (w : Spectrum) : 𝓢'(ℝ, ℂ) :=
  ∑ a ∈ w.support, (w a : ℂ) • TemperedDistribution.delta a

theorem atomicDistribution_apply (w : Spectrum) (f : 𝓢(ℝ, ℂ)) :
    atomicDistribution w f = ∑ a ∈ w.support, (w a : ℂ) * f a := by
  simp [atomicDistribution, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]

/-- Curvature jets live on the orbit quotient, without a freeness hypothesis,
provided the actual weighted distribution is equivariant. -/
def descendedCurvatureJet (J : X → 𝓢'(ℝ, ℂ))
    (hJ : ∀ (g : KleinGroup) x, J (g • x) = J x) : StrictFactor.BaseQuot (X := X) → 𝓢'(ℝ, ℂ) :=
  Quotient.lift J (by
    intro x y h
    obtain ⟨g,hg⟩ := MulAction.mem_orbit_iff.mp h
    rw [← hg, hJ])

/-- Dependent Drazin data packaged with the two curvature directions. -/
structure CurvatureDatum (ι : Type*) [Fintype ι] [DecidableEq ι] where
  G : Matrix ι ι ℝ
  D : DrazinPeirceSpectralResolvent.DrazinWitness G
  A : Matrix ι ι ℝ
  B : Matrix ι ι ℝ

def CurvatureDatum.transportBy (U : (Matrix ι ι ℝ)ˣ) (K : CurvatureDatum ι) : CurvatureDatum ι :=
  ⟨transport U K.G, GradedModularKuboCurvature.transportDrazin U K.G K.D,
    transport U K.A, transport U K.B⟩

def CurvatureDatum.observe (K : CurvatureDatum ι) : 𝓢'(ℝ, ℂ) :=
  CurvatureDrazinSpectralJet.curvatureJet K.G K.D K.A K.B

theorem CurvatureDatum.observe_transport (U : (Matrix ι ι ℝ)ˣ) (K : CurvatureDatum ι) :
    (K.transportBy U).observe = K.observe :=
  CurvatureDrazinSpectralJet.curvatureJet_transport U K.G K.D K.A K.B

/-- Actual graded relative curvature distribution descends under transported
certified Drazin data in each of the four sectors. -/
def descendedRelativeCurvature (E E₀ : X → CurvatureDatum ι) (O O₀ : X → CurvatureDatum κ)
    (U U₀ : KleinGroup → (Matrix ι ι ℝ)ˣ) (V V₀ : KleinGroup → (Matrix κ κ ℝ)ˣ)
    (he : ∀ g x, E (g • x) = (E x).transportBy (U g))
    (hr : ∀ g x, E₀ (g • x) = (E₀ x).transportBy (U₀ g))
    (ho : ∀ g x, O (g • x) = (O x).transportBy (V g))
    (hs : ∀ g x, O₀ (g • x) = (O₀ x).transportBy (V₀ g)) :
    StrictFactor.BaseQuot (X := X) → 𝓢'(ℝ, ℂ) :=
  descendedCurvatureJet (fun x => ((E x).observe - (O x).observe) -
    ((E₀ x).observe - (O₀ x).observe)) (by
      intro g x
      rw [he, hr, ho, hs, CurvatureDatum.observe_transport, CurvatureDatum.observe_transport,
        CurvatureDatum.observe_transport, CurvatureDatum.observe_transport])

/-- A finite real Weil-type form for a paired spectral test vector.
The test-space interpolation hypothesis is explicit below. -/
def weilForm {I : Type*} [Fintype I] (σ : I → I) (v : I → ℝ) : ℝ :=
  ∑ i, v i * v (σ i)

theorem finite_weil_positivity_iff {I : Type*} [Fintype I] [DecidableEq I]
    (σ : I → I) (hσ : Function.Involutive σ) :
    (∀ v : I → ℝ, 0 ≤ weilForm σ v) ↔ ∀ i, σ i = i := by
  constructor
  · intro hp i
    by_contra hi
    let v : I → ℝ := fun j => if j=i then 1 else if j=σ i then -1 else 0
    have hneg : ∀ j : I, v j * v (σ j) ≤ 0 := by
      intro j
      by_cases hj : j=i
      · subst j
        simp [v, hi]
      · by_cases hk : j=σ i
        · subst j
          simp [v, hi, hσ i]
        · simp [v, hj, hk]
    have hstrict : v i * v (σ i) < 0 := by simp [v, hi]
    have hh := Finset.sum_neg' (fun j (_ : j ∈ Finset.univ) => hneg j)
      ⟨i, Finset.mem_univ _, hstrict⟩
    exact (not_lt_of_ge (hp v)) hh
  · intro h v
    unfold weilForm
    simp_rw [h]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

theorem finite_weil_test_space {I T : Type*} [Fintype I] [DecidableEq I]
    (σ : I → I) (hσ : Function.Involutive σ) (eval : T → I → ℝ)
    (hs : Function.Surjective eval) :
    (∀ t, 0 ≤ weilForm σ (eval t)) ↔ ∀ i, σ i = i := by
  rw [← finite_weil_positivity_iff σ hσ]
  constructor
  · intro h v
    obtain ⟨t,rfl⟩ := hs v
    exact h t
  · intro h t
    exact h (eval t)

/-- A finite list of distinct complex labels, closed under the Weil
involution rho -> 1-conj(rho), is on the critical line iff the finite
test form is nonnegative on a test space with surjective evaluations.
This is a finite interpolation theorem, not the analytic RH criterion. -/
theorem finite_critical_line_criterion {I T : Type*} [Fintype I] [DecidableEq I]
    (σ : I → I) (hσ : Function.Involutive σ) (ρ : I → ℂ)
    (hinj : Function.Injective ρ)
    (hρ : ∀ i, ρ (σ i) = 1 - star (ρ i))
    (eval : T → I → ℝ) (hs : Function.Surjective eval) :
    (∀ t, 0 ≤ weilForm σ (eval t)) ↔ ∀ i, (ρ i).re = 1/2 := by
  rw [finite_weil_test_space σ hσ eval hs]
  constructor
  · intro h i
    have hh := congrArg Complex.re (hρ i)
    rw [h i] at hh
    simp at hh
    linarith
  · intro h i
    apply hinj
    rw [hρ i]
    apply Complex.ext
    · simp [h i]
      norm_num
    · simp

end InfoGeometry.Canonical.KleinRelativeWeilDescent
