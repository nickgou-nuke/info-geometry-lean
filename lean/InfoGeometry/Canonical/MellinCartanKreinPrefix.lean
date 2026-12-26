/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Physics.ConfluentMellinPronyWeil
import InfoGeometry.Canonical.CartanKreinWeilFaithfulness

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Canonical.MellinCartanKreinPrefix
open ConfluentSpectralFunctional ConfluentHankelGeometry
open ModularCartanKreinMetric SynthesisFaithfulnessCriterion CartanKreinWeilFaithfulness
open scoped BigOperators

variable {I n : Type*} [Fintype I] [Fintype n] [DecidableEq n]
local notation "CM" => Matrix n n ℂ
local notation "RM" => Matrix n n ℝ

def realPart (X : CM) : RM := fun i j => (X i j).re
def imagPart (X : CM) : RM := fun i j => (X i j).im

/-- Realification of the positive endomorphism metric induced by BKM.
Complex arithmetic coordinates are read as two real matrices. -/
def readoutGram (w : n → ℝ) (X Y : CM) : ℝ :=
  kreinGram w (realPart X) (realPart Y) +
  kreinGram w (imagPart X) (imagPart Y)

theorem readout_zero (w : n → ℝ) : readoutGram w 0 0=0 := by
  have hr : realPart (0 : CM)=0 := by ext i j; simp [realPart]
  have hi : imagPart (0 : CM)=0 := by ext i j; simp [imagPart]
  rw [readoutGram,hr,hi,gram_zero,add_zero]

theorem readout_neg (w : n → ℝ) (X Y : CM) :
    readoutGram w X (-Y)= -readoutGram w X Y := by
  have hr : realPart (-Y)= -realPart Y := by ext i j; simp [realPart]
  have hi : imagPart (-Y)= -imagPart Y := by ext i j; simp [imagPart]
  rw [readoutGram,hr,hi,gram_neg_right,gram_neg_right,readoutGram]
  ring

theorem readout_nonneg (w : n → ℝ) (hw : ∀ i,0<w i) (X : CM) :
    0≤readoutGram w X X :=
  add_nonneg (gram_nonneg w hw _) (gram_nonneg w hw _)

theorem readout_pos (w : n → ℝ) (hw : ∀ i,0<w i) (X : CM) (hx : X≠0) :
    0<readoutGram w X X := by
  by_cases hr : realPart X=0
  · have hi : imagPart X≠0 := by
      intro hi
      apply hx
      ext i j
      apply Complex.ext
      · simpa [realPart] using congrArg (fun M : RM => M i j) hr
      · simpa [imagPart] using congrArg (fun M : RM => M i j) hi
    exact add_pos_of_nonneg_of_pos (gram_nonneg w hw _) (gram_pos w hw _ hi)
  · exact add_pos_of_pos_of_nonneg (gram_pos w hw _ hr) (gram_nonneg w hw _)

section WithPacket

def prefixMap (F : Packet ℂ CM I) (k : ℕ) : (I → ℂ) →ₗ[ℝ] (Fin F.length → CM) where
  toFun v m := if m.val<k then sample F m v else 0
  map_add' v u := by
    funext m
    by_cases h : m.val<k <;> simp [h,map_add]
  map_smul' c v := by
    funext m
    by_cases h : m.val<k
    · simp only [h,ite_true,Pi.smul_apply]
      exact ((sample F m).restrictScalars ℝ).map_smul c v
    · simp [h]

theorem prefix_apply (F : Packet ℂ CM I) (k : ℕ) (v : I → ℂ) (m : Fin F.length) :
    prefixMap F k v m=if m.val<k then sample F m v else 0 := rfl

theorem prefix_full (F : Packet ℂ CM I) (v : I → ℂ) (m : Fin F.length) :
    prefixMap F F.length v m=sample F m v := by
  simp [prefix_apply,m.isLt]

def stackedGram (F : Packet ℂ CM I) (w : n → ℝ) (X Y : Fin F.length → CM) : ℝ :=
  ∑ m,readoutGram w (X m) (Y m)

theorem stacked_neg (F : Packet ℂ CM I) (w : n → ℝ) (X Y : Fin F.length → CM) :
    stackedGram F w X (-Y)= -stackedGram F w X Y := by
  simp only [stackedGram,Pi.neg_apply,readout_neg,Finset.sum_neg_distrib]

theorem stacked_pos (F : Packet ℂ CM I) (w : n → ℝ) (hw : ∀ i,0<w i)
    (X : Fin F.length → CM) (hX : X≠0) : 0<stackedGram F w X X := by
  classical
  have he : ∃ m,X m≠0 := by
    by_contra hn
    push Not at hn
    apply hX
    funext m
    exact hn m
  obtain ⟨m,hm⟩ := he
  exact lt_of_lt_of_le (readout_pos w hw _ hm)
    (Finset.single_le_sum (fun j _ => readout_nonneg w hw (X j)) (Finset.mem_univ m))

theorem prefix_energy_mono (F : Packet ℂ CM I) (w : n → ℝ) (hw : ∀ i,0<w i)
    (v : I → ℂ) {k l : ℕ} (hkl : k≤l) :
    stackedGram F w (prefixMap F k v) (prefixMap F k v) ≤
      stackedGram F w (prefixMap F l v) (prefixMap F l v) := by
  unfold stackedGram
  apply Finset.sum_le_sum
  intro m _
  by_cases hm : m.val<k
  · have hl := lt_of_lt_of_le hm hkl
    simp [prefix_apply,hm,hl]
  · by_cases hl : m.val<l
    · simp only [prefix_apply,hm,hl,ite_false,ite_true,readout_zero]
      exact readout_nonneg w hw _
    · simp [prefix_apply,hm,hl]

def reflection (σ : I → I) : (I → ℂ) →ₗ[ℝ] (I → ℂ) :=
  (InfoGeometry.Physics.ConfluentMellinPronyWeil.reflect σ).restrictScalars ℝ

theorem reflection_invol (σ : I → I) (hs : Function.Involutive σ) (v : I → ℂ) :
    reflection σ (reflection σ v)=v :=
  InfoGeometry.Physics.ConfluentMellinPronyWeil.reflect_invol σ hs v

omit [Fintype I] in
theorem reflection_fixed (σ : I → I) (h : reflection σ=LinearMap.id) (i : I) :
    σ i=i := by
  classical
  by_contra hn
  let v : I → ℂ := fun j => if j=i then 1 else 0
  have he := congrArg (fun T : (I → ℂ) →ₗ[ℝ] (I → ℂ) => T v i) h
  change v (σ i)=v i at he
  simp [v,hn] at he

theorem prefix_transverse (F : Packet ℂ CM I) (hn : ∀ i,F.node i≠0) (σ : I → I)
    (hs : Function.Involutive σ)
    (hv : ∀ i,σ i≠i→F.seed i≠0 ∨ F.seed (σ i)≠0) :
    FamilyTransverse (prefixMap F) (reflection σ) := by
  intro v hz
  apply InfoGeometry.Physics.ConfluentMellinPronyWeil.combined_transverse F hn σ hs hv v
  intro m
  have h := congrArg (fun X : Fin F.length → CM => X m) (hz F.length)
  simp only [prefix_full,Pi.zero_apply] at h
  exact h

/-- Only the analytic inputs remain. Monotonicity is not a field. -/
structure PrefixRealization (F : Packet ℂ CM I) {Test : Type*} (w : n → ℝ) (σ : I → I)
    (Weil : Test → ℝ) where
  /-- A distinguished test records the nonempty test sector required by the prefix model. -/
  anchor : Test
  eval : Test → (I → ℂ)
  correction : ℕ → Test → ℝ
  formula : ∀ k g, Weil g=twisted (stackedGram F w) (prefixMap F k) (reflection σ) (eval g)+correction k g
  tail_localize : ∀ u, reflection σ u= -u → ∀ k (ε : ℝ),0<ε →
    ∃ l ≥ k, ∃ g : Test, prefixMap F l (eval g)=prefixMap F l u ∧
      prefixMap F l (reflection σ (eval g))= -(prefixMap F l u) ∧ correction l g<ε

def PrefixRealization.toTail {F : Packet ℂ CM I} {Test : Type*} {w : n → ℝ} {σ : I → I}
    {Weil : Test → ℝ} (E : PrefixRealization F w σ Weil) (hw : ∀ i,0<w i) :
    TailRealization (reflection σ) (prefixMap F) (fun _ => stackedGram F w) Weil where
  anchor := E.anchor
  eval := E.eval
  correction := E.correction
  formula := E.formula
  tail_localize := E.tail_localize
  monotone_odd := fun u _ _k _l h => prefix_energy_mono F w hw u h

theorem prefix_weil_reflection (F : Packet ℂ CM I) {Test : Type*} (w : n → ℝ) (hw : ∀ i,0<w i)
    (σ : I → I) (hs : Function.Involutive σ)
    (hn : ∀ i,F.node i≠0)
    (hv : ∀ i,σ i≠i→F.seed i≠0 ∨ F.seed (σ i)≠0)
    (Weil : Test → ℝ) (E : PrefixRealization F w σ Weil)
    (hWeil : ∀ g,0≤Weil g) : reflection σ=LinearMap.id :=
  tail_weil_reflection_id (reflection σ) (reflection_invol σ hs)
    (prefixMap F) _ Weil (E.toTail hw) (fun _ => stacked_neg F w)
    (fun _ => stacked_pos F w hw) (prefix_transverse F hn σ hs hv) hWeil

theorem prefix_critical_line (F : Packet ℂ CM I) {Test : Type*} (w : n → ℝ) (hw : ∀ i,0<w i)
    (σ : I → I) (hs : Function.Involutive σ)
    (ρ : I → ℂ) (hr : ∀ i,ρ (σ i)=1-star (ρ i))
    (hn : ∀ i,F.node i≠0)
    (hv : ∀ i,σ i≠i→F.seed i≠0 ∨ F.seed (σ i)≠0)
    (Weil : Test → ℝ) (E : PrefixRealization F w σ Weil)
    (hWeil : ∀ g,0≤Weil g) : ∀ i,(ρ i).re=1/2 := by
  have h := prefix_weil_reflection F w hw σ hs hn hv Weil E hWeil
  intro i
  have he := hr i
  rw [reflection_fixed σ h i] at he
  have hre := congrArg Complex.re he
  simp only [Complex.sub_re,Complex.one_re,Complex.star_def,Complex.conj_re] at hre
  linarith

end WithPacket

/-- Constructive empty-packet witness showing `PrefixRealization` is inhabited without weakening its hypotheses. -/
def emptyPrefixRealization :
    PrefixRealization (emptyPacket : Packet ℂ (Matrix (Fin 1) (Fin 1) ℂ) (Fin 0))
      (fun _ => (1 : ℝ)) id (fun _ : Unit => (0 : ℝ)) where
  anchor := ()
  eval := fun _ => 0
  correction := fun _ _ => 0
  formula := by
    intro k _
    have hlen : (emptyPacket : Packet ℂ (Matrix (Fin 1) (Fin 1) ℂ) (Fin 0)).length = 0 := by
      simp [emptyPacket, Packet.length]
    simp [twisted, stackedGram, readoutGram, hlen]
  tail_localize := by
    intro _ _ k _ _
    have hlen : (emptyPacket : Packet ℂ (Matrix (Fin 1) (Fin 1) ℂ) (Fin 0)).length = 0 := by
      simp [emptyPacket, Packet.length]
    refine ⟨k, le_rfl, (), ?_, ?_, ?_⟩
    · exact funext (fun m => Fin.elim0 (hlen ▸ m))
    · exact funext (fun m => Fin.elim0 (hlen ▸ m))
    · assumption

end InfoGeometry.Canonical.MellinCartanKreinPrefix
end
