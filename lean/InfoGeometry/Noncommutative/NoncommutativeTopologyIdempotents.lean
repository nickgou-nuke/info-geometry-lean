/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
module

public import InfoGeometry.Noncommutative.IdempotentEquivalenceKTheory
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.Connected.Clopen
import Mathlib.Tactic.NoncommRing

@[expose] public section

/-!
# Noncommutative Topology of Idempotents and K₀ Path-Homotopy Invariance

This module develops core **noncommutative topological K-theory** over an arbitrary
noncommutative normed ring `[NormedRing A] [HasSummableGeomSeries A]` (for instance,
any Banach ring or `C*`-algebra, without any commutativity or finite-dimensionality):

1. **Norm-Closeness Implies Similarity**:
   If `p, q : A` are idempotents with `‖p - q‖ < 1`, then `1 - (p - q)^2` is a unit via
   the geometric Neumann series (`Units.oneSub`), so the Sz.-Nagy intertwiner
   `intertwiner q p` is a genuine two-sided unit conjugating `p` to `q` (`IdemEquiv p q`).
2. **Clopenness of Similarity Orbits in `IdemSpace A`**:
   Every similarity orbit `SimClass p` in the subspace `IdemSpace A := {p : A // p * p = p}`
   is both open and closed (`IsClopen`).
3. **Connectedness & Path-Homotopy Invariance (`K₀` Homotopy Theorem)**:
   For any continuous map `f : X → A` from a preconnected space `X` into idempotents,
   all values `f x` and `f y` are globally similar (`∃ u : Aˣ, u * f x * u⁻¹ = f y`)
   and `IdemEquiv`. In particular, homotopy of idempotents along `unitInterval` preserves
   `IdemEquiv` and any tracial additive invariant `τ(a * b) = τ(b * a)`.
-/

namespace InfoGeometry.Noncommutative.NoncommutativeTopologyIdempotents

open InfoGeometry.Noncommutative.IdempotentEquivalenceKTheory

section RingIdemSpace

variable {A : Type*} [Ring A]

/-- The topological subspace of all idempotents in `A`. -/
abbrev IdemSpace (A : Type*) [Ring A] : Type _ :=
  { p : A // p * p = p }

/-- Similarity equivalence class of an idempotent `p` inside `IdemSpace A`. -/
def SimClass (p : IdemSpace A) : Set (IdemSpace A) :=
  { q | ∃ u : Aˣ, (u : A) * p.1 * (↑u⁻¹ : A) = q.1 }

theorem mem_simClass_self (p : IdemSpace A) : p ∈ SimClass p :=
  ⟨1, by simp⟩

theorem simClass_trans {p q r : IdemSpace A}
    (hpq : q ∈ SimClass p) (hqr : r ∈ SimClass q) : r ∈ SimClass p := by
  rcases hpq with ⟨u, hu⟩
  rcases hqr with ⟨v, hv⟩
  refine ⟨v * u, ?_⟩
  calc
    ((v * u : Aˣ) : A) * p.1 * (↑(v * u)⁻¹ : A)
        = (v : A) * ((u : A) * p.1 * (↑u⁻¹ : A)) * (↑v⁻¹ : A) := by
            rw [Units.val_mul, mul_inv_rev, Units.val_mul]
            noncomm_ring
    _ = (v : A) * q.1 * (↑v⁻¹ : A) := by rw [hu]
    _ = r.1 := hv

theorem simClass_symm {p q : IdemSpace A} (hpq : q ∈ SimClass p) : p ∈ SimClass q := by
  rcases hpq with ⟨u, hu⟩
  refine ⟨u⁻¹, ?_⟩
  calc
    ((u⁻¹ : Aˣ) : A) * q.1 * (↑(u⁻¹)⁻¹ : A)
        = (↑u⁻¹ : A) * ((u : A) * p.1 * (↑u⁻¹ : A)) * (u : A) := by
            rw [← hu, inv_inv]
    _ = ((↑u⁻¹ : A) * (u : A)) * p.1 * ((↑u⁻¹ : A) * (u : A)) := by noncomm_ring
    _ = p.1 := by rw [u.inv_mul, one_mul, mul_one]

end RingIdemSpace

section NormedIdempotents

variable {A : Type*} [NormedRing A] [HasSummableGeomSeries A]

/-- If `‖p - q‖ < 1` in a normed ring with summable geometric series, then
`1 - (p - q) * (p - q)` is a unit. -/
theorem isUnit_one_sub_sq_of_norm_lt_one {p q : A} (h : ‖p - q‖ < 1) :
    IsUnit (1 - (p - q) * (p - q)) := by
  have hsq : ‖(p - q) * (p - q)‖ < 1 := by
    have hle : ‖(p - q) * (p - q)‖ ≤ ‖p - q‖ * ‖p - q‖ := norm_mul_le _ _
    have hnn : 0 ≤ ‖p - q‖ := norm_nonneg _
    have hmul_lt : ‖p - q‖ * ‖p - q‖ < 1 := by nlinarith
    exact lt_of_le_of_lt hle hmul_lt
  simpa [Units.val_oneSub] using (Units.oneSub ((p - q) * (p - q)) hsq).isUnit

/-- **Norm-Closeness Implies Similarity** for idempotents in an arbitrary noncommutative
normed ring with summable geometric series. -/
theorem similar_of_norm_sub_lt_one {p q : A}
    (hp : IsIdempotent p) (hq : IsIdempotent q) (h : ‖p - q‖ < 1) :
    ∃ u : Aˣ, (u : A) = intertwiner q p ∧ (u : A) * p * (↑u⁻¹ : A) = q :=
  isUnit_intertwiner_of_isUnit_one_sub_sq hp hq (isUnit_one_sub_sq_of_norm_lt_one h)

/-- Norm-close idempotents (`‖p - q‖ < 1`) are `IdemEquiv` (define the same `K₀` class). -/
theorem idemEquiv_of_norm_sub_lt_one {p q : A}
    (hp : IsIdempotent p) (hq : IsIdempotent q) (h : ‖p - q‖ < 1) :
    IdemEquiv p q :=
  idemEquiv_of_isUnit_one_sub_sq hp hq (isUnit_one_sub_sq_of_norm_lt_one h)

/-- Every similarity orbit `SimClass p` is open in `IdemSpace A`. -/
theorem isOpen_simClass (p : IdemSpace A) : IsOpen (SimClass p) := by
  rw [isOpen_iff_forall_mem_open]
  intro q hq
  refine ⟨Subtype.val ⁻¹' Metric.ball q.1 1, ?_, ?_, ?_⟩
  · intro r hr
    rw [Set.mem_preimage, Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hr
    rcases similar_of_norm_sub_lt_one q.2 r.2 hr with ⟨v, -, hv⟩
    exact simClass_trans hq ⟨v, hv⟩
  · exact Metric.isOpen_ball.preimage continuous_subtype_val
  · rw [Set.mem_preimage, Metric.mem_ball, dist_self]
    exact zero_lt_one

/-- Every similarity orbit `SimClass p` is closed in `IdemSpace A`. -/
theorem isClosed_simClass (p : IdemSpace A) : IsClosed (SimClass p) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro q hq
  refine ⟨Subtype.val ⁻¹' Metric.ball q.1 1, ?_, ?_, ?_⟩
  · intro r hr hrin
    rw [Set.mem_preimage, Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hr
    rcases similar_of_norm_sub_lt_one q.2 r.2 hr with ⟨v, -, hv⟩
    exact hq (simClass_trans hrin (simClass_symm ⟨v, hv⟩))
  · exact Metric.isOpen_ball.preimage continuous_subtype_val
  · rw [Set.mem_preimage, Metric.mem_ball, dist_self]
    exact zero_lt_one

/-- Every similarity orbit `SimClass p` is clopen in `IdemSpace A`. -/
theorem isClopen_simClass (p : IdemSpace A) : IsClopen (SimClass p) :=
  ⟨isClosed_simClass p, isOpen_simClass p⟩

/-- **Noncommutative Connectedness Theorem for Idempotents**:
Any continuous map from a preconnected space `X` into the idempotent locus of a
noncommutative normed ring with summable geometric series takes all its values in a
single similarity orbit. -/
theorem similar_along_connected {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {f : X → A} (hf_cont : Continuous f) (hf_idem : ∀ x : X, IsIdempotent (f x))
    (x y : X) : ∃ u : Aˣ, (u : A) * f x * (↑u⁻¹ : A) = f y := by
  let g : X → IdemSpace A := fun z => ⟨f z, hf_idem z⟩
  have hg_cont : Continuous g := hf_cont.subtype_mk hf_idem
  have hclopen : IsClopen (g ⁻¹' SimClass (g x)) :=
    (isClopen_simClass (g x)).preimage hg_cont
  have hne : (g ⁻¹' SimClass (g x)).Nonempty :=
    ⟨x, mem_simClass_self (g x)⟩
  have huniv : g ⁻¹' SimClass (g x) = Set.univ := hclopen.eq_univ hne
  have hy : y ∈ g ⁻¹' SimClass (g x) := by
    rw [huniv]
    trivial
  exact hy

/-- **Noncommutative Path-Homotopy Theorem (`K₀` Homotopy Invariance)**:
Any continuous path `γ : unitInterval → A` of idempotents has globally similar endpoints. -/
theorem similar_along_path {γ : unitInterval → A}
    (hγ_cont : Continuous γ) (hγ_idem : ∀ t : unitInterval, IsIdempotent (γ t)) :
    ∃ u : Aˣ, (u : A) * γ 0 * (↑u⁻¹ : A) = γ 1 :=
  similar_along_connected hγ_cont hγ_idem 0 1

/-- Homotopic idempotents over a noncommutative normed ring with summable geometric series
are `IdemEquiv` (represent the same algebraic `K₀` class). -/
theorem idemEquiv_along_path {γ : unitInterval → A}
    (hγ_cont : Continuous γ) (hγ_idem : ∀ t : unitInterval, IsIdempotent (γ t)) :
    IdemEquiv (γ 0) (γ 1) := by
  rcases similar_along_path hγ_cont hγ_idem with ⟨u, hu⟩
  rw [← hu]
  exact idemEquiv_of_similar (hγ_idem 0) u

/-- Any tracial map `τ : A → M` (even without continuity assumptions on `τ`) is
constant on connected families of idempotents. -/
theorem trace_constant_along_connected {X M : Type*}
    [TopologicalSpace X] [PreconnectedSpace X]
    {f : X → A} (hf_cont : Continuous f) (hf_idem : ∀ x : X, IsIdempotent (f x))
    (τ : A → M) (hτ : ∀ a b : A, τ (a * b) = τ (b * a)) (x y : X) :
    τ (f x) = τ (f y) := by
  rcases similar_along_connected hf_cont hf_idem x y with ⟨u, hu⟩
  calc
    τ (f x) = τ ((↑u⁻¹ : A) * ((u : A) * f x)) := by
          rw [← mul_assoc, u.inv_mul, one_mul]
    _ = τ (((u : A) * f x) * (↑u⁻¹ : A)) := hτ _ _
    _ = τ (f y) := by rw [hu]

/-- Homotopic idempotents have equal value under every trace `τ`. -/
theorem trace_invariant_along_idempotent_path {M : Type*}
    {γ : unitInterval → A} (hγ_cont : Continuous γ)
    (hγ_idem : ∀ t : unitInterval, IsIdempotent (γ t))
    (τ : A → M) (hτ : ∀ a b : A, τ (a * b) = τ (b * a)) :
    τ (γ 0) = τ (γ 1) :=
  trace_constant_along_connected hγ_cont hγ_idem τ hτ 0 1

end NormedIdempotents

end InfoGeometry.Noncommutative.NoncommutativeTopologyIdempotents
