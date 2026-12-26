/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.ArithmeticExplicitFormulaNormalization
import InfoGeometry.Canonical.DrazinMonodromyCurvature

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Canonical.EquivariantWeilTransport
open SynthesisFaithfulnessCriterion ArithmeticExplicitFormulaNormalization

section Transport
variable {V W V' W' : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] [AddCommGroup V'] [Module ℝ V']
    [AddCommGroup W'] [Module ℝ W']

/-- Gauge covariance of the reflection-sensitive quadratic form. Both
the synthesis AND the reflection must be transported. -/
theorem twisted_transport (S : V →ₗ[ℝ] W) (S' : V' →ₗ[ℝ] W')
    (T : V →ₗ[ℝ] V) (T' : V' →ₗ[ℝ] V')
    (R : V ≃ₗ[ℝ] V') (U : W ≃ₗ[ℝ] W')
    (B : W → W → ℝ) (B' : W' → W' → ℝ)
    (hS : ∀ v, S' (R v)=U (S v))
    (hT : ∀ v, T' (R v)=R (T v))
    (hB : ∀ x y, B' (U x) (U y)=B x y) (v : V) :
    twisted B' S' T' (R v)=twisted B S T v := by
  simp only [twisted,hT,hS,hB]

theorem positivity_transport_iff (S : V →ₗ[ℝ] W) (S' : V' →ₗ[ℝ] W')
    (T : V →ₗ[ℝ] V) (T' : V' →ₗ[ℝ] V')
    (R : V ≃ₗ[ℝ] V') (U : W ≃ₗ[ℝ] W')
    (B : W → W → ℝ) (B' : W' → W' → ℝ)
    (hS : ∀ v, S' (R v)=U (S v))
    (hT : ∀ v, T' (R v)=R (T v))
    (hB : ∀ x y, B' (U x) (U y)=B x y) :
    (∀ v, 0≤twisted B S T v) ↔ ∀ v, 0≤twisted B' S' T' v := by
  constructor
  · intro h v
    obtain ⟨u,rfl⟩ := R.surjective v
    rw [twisted_transport S S' T T' R U B B' hS hT hB]
    exact h u
  · intro h v
    rw [← twisted_transport S S' T T' R U B B' hS hT hB]
    exact h (R v)

theorem transversality_transport (S : V →ₗ[ℝ] W) (S' : V' →ₗ[ℝ] W')
    (T : V →ₗ[ℝ] V) (T' : V' →ₗ[ℝ] V')
    (R : V ≃ₗ[ℝ] V') (U : W ≃ₗ[ℝ] W')
    (hS : ∀ v, S' (R v)=U (S v))
    (hT : ∀ v, T' (R v)=R (T v)) :
    Transverse S T ↔ Transverse S' T' := by
  have he (v : V) : S' (R v-T' (R v))=U (S (v-T v)) := by
    rw [hT,← map_sub,hS]
  constructor
  · intro ht v hv
    obtain ⟨u,rfl⟩ := R.surjective v
    rw [he] at hv
    have hz : S (u-T u)=0 := U.injective (hv.trans (map_zero U).symm)
    rw [hT, ← map_sub, ht u hz, map_zero]
  · intro ht v hv
    have h : S' (R v-T' (R v))=0 := by rw [he,hv,map_zero]
    have hh := ht (R v) h
    rw [hT,← map_sub] at hh
    exact R.injective (hh.trans (map_zero R).symm)

end Transport

section OrbitDescent
variable {G V W : Type*} [Group G] [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] [MulAction G V]

/-- Observable scalar descent only needs adjoint covariance/isometry;
a Pin multiplier may still obstruct line descent. -/
def descendedTwisted (S : V →ₗ[ℝ] W) (T : V →ₗ[ℝ] V)
    (B : W → W → ℝ) (R : G → V ≃ₗ[ℝ] V) (U : G → W ≃ₗ[ℝ] W)
    (ha : ∀ g v, R g v=g • v)
    (hS : ∀ g v, S (R g v)=U g (S v))
    (hT : ∀ g v, T (R g v)=R g (T v))
    (hB : ∀ g x y, B (U g x) (U g y)=B x y) :
    Quotient (MulAction.orbitRel G V) → ℝ :=
  Quotient.lift (twisted B S T) (by
    intro x y he
    obtain ⟨g,hg⟩ := MulAction.mem_orbit_iff.mp he
    have hh := twisted_transport S S T T (R g) (U g) B B
      (hS g) (hT g) (hB g) y
    rw [ha g y,hg] at hh
    exact hh)

/-- Positivity of an invariant form is exactly positivity on its
orbit quotient, not positivity after averaging away the odd sector. -/
theorem descended_positive_iff (S : V →ₗ[ℝ] W) (T : V →ₗ[ℝ] V)
    (B : W → W → ℝ) (R : G → V ≃ₗ[ℝ] V) (U : G → W ≃ₗ[ℝ] W)
    (ha : ∀ g v, R g v=g • v)
    (hS : ∀ g v, S (R g v)=U g (S v))
    (hT : ∀ g v, T (R g v)=R g (T v))
    (hB : ∀ g x y, B (U g x) (U g y)=B x y) :
    (∀ v,0≤twisted B S T v) ↔
      ∀ q, 0≤descendedTwisted S T B R U ha hS hT hB q := by
  constructor
  · intro h q
    induction q using Quotient.inductionOn with
    | _ v => exact h v
  · intro h v
    exact h (Quotient.mk _ v)

end OrbitDescent

section Polarization
variable {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W]

/-- Positive geometric coarse-graining may erase precisely the
reflection-odd sector that the Weil criterion needs to observe. -/
def evenProjector (T : V →ₗ[ℝ] V) : V →ₗ[ℝ] V :=
  (1/2 : ℝ) • (LinearMap.id+T)

theorem evenProjector_invariant (T : V →ₗ[ℝ] V)
    (hT : ∀ v, T (T v)=v) (v : V) :
    evenProjector T (T v)=evenProjector T v := by
  simp only [evenProjector,LinearMap.smul_apply,LinearMap.add_apply,
    LinearMap.id_apply,hT,add_comm]

theorem evenProjector_odd_zero (T : V →ₗ[ℝ] V) (u : V) (hu : T u= -u) :
    evenProjector T u=0 := by
  simp [evenProjector,hu]

theorem even_synthesis_positive (B : LinearMap.BilinForm ℝ W)
    (hp : ∀ x, x≠0 → 0<B x x)
    (S : V →ₗ[ℝ] W) (T : V →ₗ[ℝ] V) (hT : ∀ v,T (T v)=v) :
    ∀ v, 0≤twisted (fun x y => B x y) (S.comp (evenProjector T)) T v := by
  apply (twisted_nonneg_iff_synthesis (fun x y => B x y) (by simp) (fun x y => map_neg (B x) y)
    hp _ T hT).mpr
  intro v
  change S (evenProjector T (T v))=S (evenProjector T v)
  rw [evenProjector_invariant T hT]

theorem even_synthesis_not_transverse (S : V →ₗ[ℝ] W)
    (T : V →ₗ[ℝ] V) (hT : ∀ v,T (T v)=v) (v : V) (hv : T v≠v) :
    ¬ Transverse (S.comp (evenProjector T)) T := by
  intro ht
  have hz : (S.comp (evenProjector T)) (v-T v)=0 := by
    change S (evenProjector T (v-T v))=0
    rw [evenProjector_odd_zero T _ (difference_odd T hT v),map_zero]
  exact hv (sub_eq_zero.mp (ht v hz)).symm

end Polarization
end InfoGeometry.Canonical.EquivariantWeilTransport
