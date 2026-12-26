/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.MellinTestLocalization
import InfoGeometry.Canonical.ArchimedeanCountertermBound
import InfoGeometry.Canonical.MellinCartanKreinPrefix

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Physics.AdelicMellinWeilTestLocalization
open InfoGeometry.Canonical
open MellinTestLocalization ArchimedeanCountertermBound
open MellinCartanKreinPrefix SynthesisFaithfulnessCriterion
open ConfluentSpectralFunctional

variable {I n A J : Type*} [Fintype I] [DecidableEq I] [Fintype n] [DecidableEq n]
    [AddCommGroup A] [Module ℂ A] [Fintype J]
local notation "CM" => Matrix n n ℂ

/-- Adding an evaluation-invisible probe keeps both pole cancellation
and all spectral readouts. This is the available counterterm optimization
space; no assumption that its cost can approach zero is made. -/
theorem adjusted_spectral (L : TranslationEvaluator (I ⊕ Fin 2) A)
    (v : I → ℂ) (h : A) (hh : L.ev h=0) :
    spectralEval L (poleFreeLift L v+h)=v := by
  funext i
  simp [spectralEval,map_add,hh,poleFreeLift,L.lift_eval,zeroPoleTarget]

theorem adjusted_pole (L : TranslationEvaluator (I ⊕ Fin 2) A)
    (v : I → ℂ) (h : A) (hh : L.ev h=0) :
    poleTerm L (poleFreeLift L v+h)=0 := by
  simp [poleTerm,map_add,hh,poleFree_eval]

def energy (F : Packet ℂ CM I) (w : n → ℝ) (v : I → ℂ) : ℝ :=
  stackedGram F w (prefixMap F F.length v) (prefixMap F F.length v)

omit [DecidableEq I] in
theorem energy_pos (F : Packet ℂ CM I) (w : n → ℝ) (hw : ∀ i,0<w i)
    (v : I → ℂ) (hv : prefixMap F F.length v≠0) : 0<energy F w v :=
  stacked_pos F w hw _ hv

omit [DecidableEq I] in
theorem odd_twisted (F : Packet ℂ CM I) (w : n → ℝ) (σ : I → I)
    (v : I → ℂ) (hv : reflection σ v= -v) :
    twisted (stackedGram F w) (prefixMap F F.length) (reflection σ) v =
      -energy F w v := by
  unfold twisted energy
  rw [hv,map_neg,stacked_neg]

/-- Joint finite formula contract. The archimedean symbol is bounded
pointwise by the proven digamma envelope (or another certified symbol).
The actual arithmetic explicit formula and truncation residual are
inputs, not conclusions of finite interpolation. -/
structure LocalizedWeilModel (F : Packet ℂ CM I) (w : n → ℝ)
    (σ : I → I) (L : TranslationEvaluator (I ⊕ Fin 2) A) (J : Type*) [Fintype J] where
  quadratureWeight : J → ℝ
  nonnegative : ∀ j,0≤quadratureWeight j
  frequency : J → ℝ
  symbol : J → ℝ
  envelope : ℝ
  symbol_bound : ∀ j,symbol j≤envelope*(1+(frequency j)^2)
  frequencyReadout : A → J → ℂ
  remainder : A → ℝ
  remainderBudget : A → ℝ
  remainder_bound : ∀ g,remainder g≤remainderBudget g
  Weil : A → ℝ
  formula : ∀ g,Weil g =
    twisted (stackedGram F w) (prefixMap F F.length) (reflection σ) (spectralEval L g) +
    poleTerm L g + archResponse quadratureWeight symbol (frequencyReadout g) + remainder g

/-- Constructive witness for `LocalizedWeilModel` on the empty packet with `emptyTranslationEvaluator`. -/
def emptyLocalizedWeilModel :
    LocalizedWeilModel (emptyPacket : Packet ℂ (Matrix (Fin 1) (Fin 1) ℂ) (Fin 0))
      (fun _ => (1 : ℝ)) id emptyTranslationEvaluator (Fin 0) where
  quadratureWeight := Fin.elim0
  nonnegative := fun j => Fin.elim0 j
  frequency := Fin.elim0
  symbol := Fin.elim0
  envelope := 0
  symbol_bound := fun j => Fin.elim0 j
  frequencyReadout := fun _ j => Fin.elim0 j
  remainder := fun _ => 0
  remainderBudget := fun _ => 0
  remainder_bound := fun _ => le_rfl
  Weil := fun g => poleTerm emptyTranslationEvaluator g
  formula := by
    intro g
    have hlen : (emptyPacket : Packet ℂ (Matrix (Fin 1) (Fin 1) ℂ) (Fin 0)).length = 0 := by
      simp [emptyPacket, Packet.length]
    simp [twisted, stackedGram, readoutGram, hlen, archResponse]

namespace LocalizedWeilModel

/-- The explicit computable-form budget on the finite test model. -/
def budget {F : Packet ℂ CM I} {w : n → ℝ} {σ : I → I}
    {L : TranslationEvaluator (I ⊕ Fin 2) A}
    (M : LocalizedWeilModel F w σ L J) (g : A) : ℝ :=
  M.envelope*archCost M.quadratureWeight M.frequency (M.frequencyReadout g) +
    M.remainderBudget g

theorem counterterm_upper {F : Packet ℂ CM I} {w : n → ℝ} {σ : I → I}
    {L : TranslationEvaluator (I ⊕ Fin 2) A}
    (M : LocalizedWeilModel F w σ L J) (g : A) :
    archResponse M.quadratureWeight M.symbol (M.frequencyReadout g)+M.remainder g≤
      M.budget g :=
  add_le_add (archResponse_upper _ _ _ M.nonnegative _ M.symbol_bound _) (M.remainder_bound g)

/-- Quantitative contradiction: a relative margin suffices, not arbitrarily
small absolute archimedean correction. -/
theorem odd_negative_margin {F : Packet ℂ CM I} {w : n → ℝ} {σ : I → I}
    {L : TranslationEvaluator (I ⊕ Fin 2) A}
    (M : LocalizedWeilModel F w σ L J)
    (u : I → ℂ) (hu : reflection σ u= -u)
    (h : A) (hh : L.ev h=0) (θ : ℝ) (hθ : θ<1)
    (he : 0<energy F w u)
    (hm : M.budget (poleFreeLift L u+h)≤θ*energy F w u) :
    M.Weil (poleFreeLift L u+h)<0 := by
  have hf := M.formula (poleFreeLift L u+h)
  rw [adjusted_spectral L u h hh,adjusted_pole L u h hh,odd_twisted F w σ u hu] at hf
  have hb := M.counterterm_upper (poleFreeLift L u+h)
  have hc : θ*energy F w u<energy F w u := by
    simpa using mul_lt_mul_of_pos_right hθ he
  linarith [hm]

/-- The arithmetic realization only needs a relative budget on each
nonzero observable odd packet, with freedom to optimize inside ker ev. -/
theorem odd_observation_zero {F : Packet ℂ CM I} {w : n → ℝ} {σ : I → I}
    {L : TranslationEvaluator (I ⊕ Fin 2) A}
    (M : LocalizedWeilModel F w σ L J)
    (hw : ∀ i,0<w i)
    (θ : ℝ) (hθ : θ<1)
    (hmargin : ∀ u,reflection σ u= -u → prefixMap F F.length u≠0 →
      ∃ h : A,L.ev h=0 ∧ M.budget (poleFreeLift L u+h)≤θ*energy F w u)
    (hWeil : ∀ g,0≤M.Weil g)
    (u : I → ℂ) (hu : reflection σ u= -u) :
    prefixMap F F.length u=0 := by
  by_contra hn
  obtain ⟨h,hh,hm⟩ := hmargin u hu hn
  exact (not_lt_of_ge (hWeil _))
    (M.odd_negative_margin u hu h hh θ hθ (energy_pos F w hw u hn) hm)

/-- The reconstructed full prefix separates every odd reflection pair
having a visible curvature seed. -/
theorem reflection_identity {F : Packet ℂ CM I} {w : n → ℝ} {σ : I → I}
    {L : TranslationEvaluator (I ⊕ Fin 2) A}
    (M : LocalizedWeilModel F w σ L J)
    (hw : ∀ i,0<w i) (hs : Function.Involutive σ)
    (hn : ∀ i,F.node i≠0)
    (hv : ∀ i,σ i≠i→F.seed i≠0 ∨ F.seed (σ i)≠0)
    (θ : ℝ) (hθ : θ<1)
    (hmargin : ∀ u,reflection σ u= -u → prefixMap F F.length u≠0 →
      ∃ h : A,L.ev h=0 ∧ M.budget (poleFreeLift L u+h)≤θ*energy F w u)
    (hWeil : ∀ g,0≤M.Weil g) :
    reflection σ=LinearMap.id := by
  apply LinearMap.ext
  intro v
  let u := v-reflection σ v
  have hu : reflection σ u= -u := by
    dsimp [u]
    rw [map_sub,reflection_invol σ hs,neg_sub]
  have hz := M.odd_observation_zero hw θ hθ hmargin hWeil u hu
  have hall : ∀ k,prefixMap F k u=0 := by
    intro k
    funext j
    have hj := congrArg (fun X : Fin F.length → CM => X j) hz
    have hsample : ConfluentHankelGeometry.sample F j u=0 := by
      simpa only [prefix_full,Pi.zero_apply] using hj
    simp [prefix_apply,hsample]
  have hdiff : v-reflection σ v=0 :=
    (prefix_transverse F hn σ hs hv) v hall
  exact (sub_eq_zero.mp hdiff).symm

/-- Adelic Mellin--Weil test localization and archimedean counterterm
correspondence. Finite, conditional on arithmetic realization and a
relative budget; not the Riemann hypothesis. -/
theorem adelic_mellin_weil_test_localization_archimedean_counterterm
    {F : Packet ℂ CM I} {w : n → ℝ} {σ : I → I}
    {L : TranslationEvaluator (I ⊕ Fin 2) A}
    (M : LocalizedWeilModel F w σ L J)
    (hw : ∀ i,0<w i) (hs : Function.Involutive σ)
    (ρ : I → ℂ) (hρ : ∀ i,ρ (σ i)=1-star (ρ i))
    (hn : ∀ i,F.node i≠0)
    (hv : ∀ i,σ i≠i→F.seed i≠0 ∨ F.seed (σ i)≠0)
    (θ : ℝ) (hθ : θ<1)
    (hmargin : ∀ u,reflection σ u= -u → prefixMap F F.length u≠0 →
      ∃ h : A,L.ev h=0 ∧ M.budget (poleFreeLift L u+h)≤θ*energy F w u)
    (hWeil : ∀ g,0≤M.Weil g) :
    ∀ i,(ρ i).re=1/2 := by
  have h := M.reflection_identity hw hs hn hv θ hθ hmargin hWeil
  intro i
  have he := hρ i
  rw [reflection_fixed σ h i] at he
  have hre := congrArg Complex.re he
  simp only [Complex.sub_re,Complex.one_re,Complex.star_def,Complex.conj_re] at hre
  linarith

end LocalizedWeilModel

open ModularCartanKreinMetric FaithfulModularDrazin

/-- Select the actual logarithmic-mean weights on relative modular modes. -/
theorem modular_adelic_mellin_weil
    (p : n → ℝ) (hp : ∀ i,0<p i)
    (F : Packet ℂ (Matrix (Mode n) (Mode n) ℂ) I)
    (σ : I → I) (hs : Function.Involutive σ)
    (ρ : I → ℂ) (hρ : ∀ i,ρ (σ i)=1-star (ρ i))
    (L : TranslationEvaluator (I ⊕ Fin 2) A)
    (M : LocalizedWeilModel F (kuboWeight p) σ L J)
    (hn : ∀ i,F.node i≠0)
    (hv : ∀ i,σ i≠i→F.seed i≠0 ∨ F.seed (σ i)≠0)
    (θ : ℝ) (hθ : θ<1)
    (hmargin : ∀ u,reflection σ u= -u → prefixMap F F.length u≠0 →
      ∃ h : A,L.ev h=0 ∧ M.budget (poleFreeLift L u+h)≤θ*energy F (kuboWeight p) u)
    (hWeil : ∀ g,0≤M.Weil g) : ∀ i,(ρ i).re=1/2 :=
  M.adelic_mellin_weil_test_localization_archimedean_counterterm
    (kuboWeight_pos p hp) hs ρ hρ hn hv θ hθ hmargin hWeil

end InfoGeometry.Physics.AdelicMellinWeilTestLocalization
end
