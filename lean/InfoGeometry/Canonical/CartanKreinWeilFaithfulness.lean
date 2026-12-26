/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Canonical.EquivariantCartanKreinChernWeil
import InfoGeometry.Canonical.SynthesisFaithfulnessCriterion

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Canonical.CartanKreinWeilFaithfulness
open SynthesisFaithfulnessCriterion ModularCartanKreinMetric FaithfulModularDrazin

section Tail
variable {V O Test : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup O] [Module ℝ O]

/-- A one-sided tail version of arithmetic realization. Only one test at
a sufficiently late stage is needed for each odd packet and tolerance.
Monotonicity is required for odd energies, not for signed Weil forms. -/
structure TailRealization (T : V →ₗ[ℝ] V) (S : ℕ → V →ₗ[ℝ] O)
    (B : ℕ → O → O → ℝ) (Weil : Test → ℝ) where
  /-- A distinguished test records the nonempty test sector required by the tail model. -/
  anchor : Test
  eval : Test → V
  correction : ℕ → Test → ℝ
  formula : ∀ k g, Weil g=twisted (B k) (S k) T (eval g)+correction k g
  tail_localize : ∀ u, T u= -u → ∀ k (ε : ℝ),0<ε →
    ∃ l ≥ k, ∃ g : Test, S l (eval g)=S l u ∧
      S l (T (eval g))= -(S l u) ∧ correction l g<ε
  monotone_odd : ∀ u, T u= -u → ∀ k l, k≤l →
    B k (S k u) (S k u)≤B l (S l u) (S l u)

/-- A concrete nondegenerate tail model: reflection on `ℝ`, identity synthesis,
and the signed product pairing.  This instance witnesses that the tail
realization structure is inhabited without weakening its hypotheses. -/
def realTailRealization :
    TailRealization
      (-LinearMap.id : ℝ →ₗ[ℝ] ℝ)
      (fun _ : ℕ => (LinearMap.id : ℝ →ₗ[ℝ] ℝ))
      (fun (_ : ℕ) (x y : ℝ) => x * y)
      (fun g : ℝ => -(g * g)) := by
  refine
    { anchor := 0
      eval := fun g => g
      correction := fun _ _ => 0
      formula := ?_
      tail_localize := ?_
      monotone_odd := ?_ }
  · intro k g
    simp [SynthesisFaithfulnessCriterion.twisted]
  · intro u hu k ε hε
    refine ⟨k, le_rfl, u, ?_, ?_, ?_⟩
    · rfl
    · simpa using hu
    · change (0 : ℝ) < ε
      exact hε
  · intro u hu k l hkl
    rfl

/-- A positive odd energy at any stage forces a negative actual Weil
test in a later stage, even when the counterterm is strictly positive. -/
theorem odd_energy_negative_test (T : V →ₗ[ℝ] V)
    (S : ℕ → V →ₗ[ℝ] O) (B : ℕ → O → O → ℝ)
    (Weil : Test → ℝ) (E : TailRealization T S B Weil)
    (hn : ∀ k x y,B k x (-y)= -B k x y)
    (u : V) (hu : T u= -u) (k : ℕ)
    (hpos : 0<B k (S k u) (S k u)) :
    ∃ g : Test, Weil g < -(B k (S k u) (S k u))/2 := by
  have hhalf : 0 < B k (S k u) (S k u) / 2 := by linarith [hpos]
  obtain ⟨l,hkl,g,hg,htg,hc⟩ :=
    E.tail_localize u hu k (B k (S k u) (S k u)/2) hhalf
  have he := E.formula l g
  unfold twisted at he
  rw [hg,htg,hn] at he
  have hm := E.monotone_odd u hu k l hkl
  exact ⟨g,by linarith⟩

theorem odd_observations_vanish (T : V →ₗ[ℝ] V)
    (S : ℕ → V →ₗ[ℝ] O) (B : ℕ → O → O → ℝ)
    (Weil : Test → ℝ) (E : TailRealization T S B Weil)
    (hn : ∀ k x y,B k x (-y)= -B k x y)
    (hp : ∀ k x,x≠0 → 0<B k x x) (hWeil : ∀ g,0≤Weil g)
    (u : V) (hu : T u= -u) (k : ℕ) : S k u=0 := by
  by_contra hne
  have hs := hp k (S k u) hne
  obtain ⟨g,hg⟩ := odd_energy_negative_test T S B Weil E hn u hu k hs
  have hw := hWeil g
  linarith

theorem tail_weil_reflection_id (T : V →ₗ[ℝ] V)
    (hT : ∀ v,T (T v)=v) (S : ℕ → V →ₗ[ℝ] O) (B : ℕ → O → O → ℝ)
    (Weil : Test → ℝ) (E : TailRealization T S B Weil)
    (hn : ∀ k x y,B k x (-y)= -B k x y)
    (hp : ∀ k x,x≠0 → 0<B k x x)
    (ht : FamilyTransverse S T) (hWeil : ∀ g,0≤Weil g) :
    T=LinearMap.id := by
  ext v
  have hodd : T (v-T v)= -(v-T v) := by rw [map_sub,hT,neg_sub]
  have hz : ∀ k,S k (v-T v)=0 := fun k =>
    odd_observations_vanish T S B Weil E hn hp hWeil _ hodd k
  exact (sub_eq_zero.mp (ht v hz)).symm

/-- Scalar descent under the same reflection is not faithfulness. If
every realization is already reflection-invariant, relative separation
would force the reflection to have been trivial in the first place. -/
theorem invisible_odd_obstruction (T : V →ₗ[ℝ] V)
    (S : ℕ → V →ₗ[ℝ] O) (hS : ∀ k v,S k (T v)=S k v)
    (ht : FamilyTransverse S T) : T=LinearMap.id := by
  ext v
  have hz : ∀ k,S k (v-T v)=0 := by
    intro k
    rw [map_sub,hS,sub_self]
  exact (sub_eq_zero.mp (ht v hz)).symm

end Tail

section Matrix
variable {n V Test : Type*} [Fintype n] [DecidableEq n]
    [AddCommGroup V] [Module ℝ V]
local notation "Mat" => Matrix n n ℝ

theorem polarized_tail_weil (w : ℕ → n → ℝ) (hw : ∀ k i,0<w k i)
    (T : V →ₗ[ℝ] V) (hT : ∀ v,T (T v)=v)
    (S : ℕ → V →ₗ[ℝ] Mat) (Weil : Test → ℝ)
    (E : TailRealization T S (fun k => kreinGram (w k)) Weil)
    (ht : FamilyTransverse S T) (hWeil : ∀ g,0≤Weil g) : T=LinearMap.id :=
  tail_weil_reflection_id T hT S _ Weil E
    (fun k => gram_neg_right (w k)) (fun k => gram_pos (w k) (hw k)) ht hWeil

/-- Use the actual modular logarithmic-mean weights at every stage,
rather than an arbitrary positive scalar metric. -/
theorem modular_tail_weil (p : ℕ → n → ℝ) (hp : ∀ k i,0<p k i)
    (T : V →ₗ[ℝ] V) (hT : ∀ v,T (T v)=v)
    (S : ℕ → V →ₗ[ℝ] Matrix (Mode n) (Mode n) ℝ) (Weil : Test → ℝ)
    (E : TailRealization T S (fun k => kreinGram (kuboWeight (p k))) Weil)
    (ht : FamilyTransverse S T) (hWeil : ∀ g,0≤Weil g) : T=LinearMap.id :=
  polarized_tail_weil (fun k => kuboWeight (p k))
    (fun k => kuboWeight_pos (p k) (hp k)) T hT S Weil E ht hWeil

end Matrix

section Arithmetic
variable {I n Test : Type*} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℝ

/-- Real spectral packet reflection, with complex numbers used only
as labels for arithmetic zeros. -/
def reflect (σ : I → I) : (I → ℝ) →ₗ[ℝ] (I → ℝ) where
  toFun v i := v (σ i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem reflect_invol (σ : I → I) (hs : Function.Involutive σ) (v : I → ℝ) :
    reflect σ (reflect σ v)=v := by
  funext i
  exact congrArg v (hs i)

theorem reflect_id_fixed (σ : I → I) (h : reflect σ=LinearMap.id) (i : I) :
    σ i=i := by
  classical
  by_contra hn
  let v : I → ℝ := fun j => if j=i then 1 else 0
  have hh := congrArg (fun T : (I → ℝ) →ₗ[ℝ] (I → ℝ) => T v i) h
  change v (σ i)=v i at hh
  simp [v,hn] at hh

/-- Conditional finite or abstract labelled spectral realization, not a
proof of the Riemann hypothesis. The actual explicit formula, localization,
metric monotonicity and relative synthesis separation are all hypotheses. -/
theorem arithmetic_critical_line (σ : I → I) (hs : Function.Involutive σ)
    (ρ : I → ℂ) (hr : ∀ i,ρ (σ i)=1-star (ρ i))
    (w : ℕ → n → ℝ) (hw : ∀ k i,0<w k i)
    (S : ℕ → (I → ℝ) →ₗ[ℝ] Mat) (Weil : Test → ℝ)
    (E : TailRealization (reflect σ) S (fun k => kreinGram (w k)) Weil)
    (ht : FamilyTransverse S (reflect σ)) (hWeil : ∀ g,0≤Weil g) :
    ∀ i,(ρ i).re=1/2 := by
  have h := polarized_tail_weil w hw (reflect σ) (reflect_invol σ hs) S Weil E ht hWeil
  intro i
  have hh := hr i
  rw [reflect_id_fixed σ h i] at hh
  have he := congrArg Complex.re hh
  simp only [Complex.sub_re,Complex.one_re,Complex.star_def,Complex.conj_re] at he
  linarith

end Arithmetic
end InfoGeometry.Canonical.CartanKreinWeilFaithfulness
end
