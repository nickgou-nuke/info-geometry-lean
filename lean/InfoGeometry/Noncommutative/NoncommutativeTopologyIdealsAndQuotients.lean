/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
module

public import InfoGeometry.Noncommutative.JacobsonRadicalQuasiRegularity
public import InfoGeometry.Noncommutative.TopologicalRingSpectrumAndClosure
public import Mathlib.RingTheory.Ideal.Maximal
public import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Tactic.NoncommRing

@[expose] public section

/-!
# Noncommutative Maximal Left Ideals, Perlis–Jacobson Theorem, and Banach-Ring Radical Topology

This module connects the algebraic Jacobson radical with noncommutative ideal structure
and Banach-ring topology over arbitrary noncommutative rings `[Ring A]` and normed rings
`[NormedRing A] [HasSummableGeomSeries A]`:

1. **Perlis–Jacobson Bootstrap (`left_inv_to_isUnit_of_all_left_inv`)**:
   If `1 - a * x` has a left inverse for every `a : A`, then `1 - a * x` is two-sided
   invertible for every `a : A` (`x ∈ jacobsonRad A`).
2. **Characterization as Intersection of Maximal Left Ideals (`jacobsonRad_eq_iInter_isMaximal`)**:
   Over an arbitrary noncommutative ring `[Ring A]`,
   `x ∈ jacobsonRad A ↔ ∀ M : Ideal A, M.IsMaximal → x ∈ M`.
3. **Closedness of `jacobsonRad A` in Noncommutative Banach/Normed Rings (`isClosed_jacobsonRad`)**:
   Over any `[NormedRing A] [HasSummableGeomSeries A]`, every maximal left ideal is closed
   (`Ideal.IsMaximal.isClosed`), whence `jacobsonRad A` is closed.
4. **Right & Two-Sided Ideal Topology**:
   Proper right ideals have `1 ∉ closure I`, and every maximal proper two-sided ideal is closed.
5. **Homomorphic Functoriality (`map_mem_jacobsonRad_of_surjective`)**:
   Surjective ring homomorphisms preserve membership in `jacobsonRad`.
-/

namespace InfoGeometry.Noncommutative.NoncommutativeTopologyIdealsAndQuotients

open InfoGeometry.Noncommutative.JacobsonRadicalQuasiRegularity
open InfoGeometry.Noncommutative.TopologicalRingSpectrumAndClosure

section PerlisJacobsonMaximal

variable {A : Type*} [Ring A]

/-- **Perlis–Jacobson Noncommutative Left-Inverse Bootstrap**:
if `1 - a * x` admits a left inverse for every `a : A`, then every `1 - a * x`
is a genuine two-sided unit (`x ∈ jacobsonRad A`). -/
theorem left_inv_to_isUnit_of_all_left_inv {x : A}
    (hleft : ∀ a : A, ∃ b : A, b * (1 - a * x) = 1) :
    x ∈ jacobsonRad A := by
  intro a
  rcases hleft a with ⟨b, hb⟩
  have hb_form : b = 1 - (-b * a) * x := by
    calc
      b = b * (1 - a * x) + b * a * x := by noncomm_ring
      _ = 1 + b * a * x := by rw [hb]
      _ = 1 - (-b * a) * x := by noncomm_ring
  rcases hleft (-b * a) with ⟨c, hc⟩
  rw [← hb_form] at hc
  have hcb : c = 1 - a * x := by
    calc
      c = c * (b * (1 - a * x)) := by rw [hb, mul_one]
      _ = (c * b) * (1 - a * x) := (mul_assoc _ _ _).symm
      _ = 1 - a * x := by rw [hc, one_mul]
  have hR : (1 - a * x) * b = 1 := by
    rw [← hcb]
    exact hc
  exact ⟨⟨1 - a * x, b, hR, hb⟩, rfl⟩

/-- **Noncommutative Maximal-Left-Ideal Characterization of the Jacobson Radical**:
over an arbitrary noncommutative ring `[Ring A]`,
`x ∈ jacobsonRad A ↔ ∀ M : Ideal A, M.IsMaximal → x ∈ M`. -/
theorem jacobsonRad_eq_iInter_isMaximal {x : A} :
    x ∈ jacobsonRad A ↔ ∀ M : Ideal A, M.IsMaximal → x ∈ M := by
  constructor
  · intro hx M hM
    by_contra hxnot
    rcases Ideal.IsMaximal.exists_inv hM hxnot with ⟨y, i, hiM, hyxi⟩
    have hi_eq : i = 1 - y * x := by
      calc
        i = (y * x + i) - y * x := by noncomm_ring
        _ = 1 - y * x := by rw [hyxi]
    rcases hx y with ⟨u, hu⟩
    have huM : (u : A) ∈ M := by
      rw [hu, ← hi_eq]
      exact hiM
    have honeM : (1 : A) ∈ M := by
      have hmul : (↑u⁻¹ : A) • (u : A) ∈ M := M.smul_mem (↑u⁻¹ : A) huM
      simpa [smul_eq_mul, u.inv_mul] using hmul
    exact hM.ne_top ((Ideal.eq_top_iff_one M).mpr honeM)
  · intro hxM
    apply left_inv_to_isUnit_of_all_left_inv
    intro a
    let I : Ideal A := Ideal.span ({1 - a * x} : Set A)
    have htop : I = ⊤ := by
      by_contra hne
      rcases Ideal.exists_le_maximal I hne with ⟨M, hM, hIM⟩
      have h1ax : 1 - a * x ∈ M := hIM (Ideal.subset_span (Set.mem_singleton _))
      have hax : a * x ∈ M := by
        simpa [smul_eq_mul] using M.smul_mem a (hxM M hM)
      have hone : (1 : A) ∈ M := by
        have hadd := M.add_mem h1ax hax
        simpa [sub_add_cancel] using hadd
      exact hM.ne_top ((Ideal.eq_top_iff_one M).mpr hone)
    have honeI : (1 : A) ∈ I := (Ideal.eq_top_iff_one I).mp htop
    rcases Submodule.mem_span_singleton.mp honeI with ⟨b, hb⟩
    exact ⟨b, by simpa [smul_eq_mul] using hb⟩

end PerlisJacobsonMaximal

section NormedIdealTopology

variable {A : Type*} [NormedRing A] [HasSummableGeomSeries A]

/-- In any noncommutative normed ring with summable geometric series (e.g., any Banach
algebra), the Jacobson radical `jacobsonRad A` is topologically closed. -/
theorem isClosed_jacobsonRad : IsClosed (jacobsonRad A) := by
  have heq : jacobsonRad A = ⋂ (M : Ideal A) (_ : M.IsMaximal), (M : Set A) := by
    ext x
    simp [jacobsonRad_eq_iInter_isMaximal]
  rw [heq]
  refine isClosed_iInter fun M => isClosed_iInter fun hM => ?_
  exact Ideal.IsMaximal.isClosed (hI := hM)

/-- Predicate for a right ideal in a noncommutative ring. -/
structure IsRightIdeal (I : Set A) : Prop where
  zero_mem : (0 : A) ∈ I
  add_mem : ∀ {x y : A}, x ∈ I → y ∈ I → x + y ∈ I
  neg_mem : ∀ {x : A}, x ∈ I → -x ∈ I
  mul_mem_right : ∀ {x : A}, x ∈ I → ∀ a : A, x * a ∈ I

/-- Predicate for a two-sided ideal in a noncommutative ring. -/
structure IsTwoSidedIdeal (I : Set A) : Prop extends IsRightIdeal I where
  mul_mem_left : ∀ a : A, ∀ {x : A}, x ∈ I → a * x ∈ I

/-- Every proper right ideal has `1 ∉ closure I`. -/
theorem one_not_mem_closure_of_proper_rightIdeal {I : Set A}
    (hI : IsRightIdeal I) (hproper : (1 : A) ∉ I) : (1 : A) ∉ closure I := by
  have hsub : I ⊆ nonunits A := by
    intro x hx ⟨u, hu⟩
    have h1 : (1 : A) ∈ I := by
      have hm := hI.mul_mem_right hx (↑u⁻¹ : A)
      rw [← hu, u.mul_inv] at hm
      exact hm
    exact hproper h1
  have hcl : closure I ⊆ nonunits A := closure_minimal hsub nonunits.isClosed
  intro h1cl
  exact one_notMem_nonunits (hcl h1cl)

/-- Every maximal proper two-sided ideal of a noncommutative normed ring with summable
geometric series is closed. -/
theorem isClosed_of_maximal_twoSidedIdeal {I : Set A}
    (hI : IsTwoSidedIdeal I) (hproper : (1 : A) ∉ I)
    (hmax : ∀ J : Set A, IsTwoSidedIdeal J → (1 : A) ∉ J → I ⊆ J → J = I) :
    IsClosed I := by
  have hcl_ideal : IsTwoSidedIdeal (closure I) :=
    { zero_mem := subset_closure hI.zero_mem
      add_mem := fun hx hy => closure_add_mem (fun _ ha _ hb => hI.add_mem ha hb) hx hy
      neg_mem := fun hx => closure_neg_mem (fun _ ha => hI.neg_mem ha) hx
      mul_mem_right := fun hx a =>
        closure_rightIdeal_mul (fun _ hz b => hI.mul_mem_right hz b) hx a
      mul_mem_left := fun a _ hx =>
        closure_leftIdeal_mul (fun b _ hz => hI.mul_mem_left b hz) a hx }
  have h1cl : (1 : A) ∉ closure I :=
    one_not_mem_closure_of_proper_rightIdeal hI.toIsRightIdeal hproper
  have heq : closure I = I := hmax (closure I) hcl_ideal h1cl subset_closure
  exact isClosed_of_closure_subset heq.subset

end NormedIdealTopology

section Functoriality

/-- Surjective ring homomorphisms preserve membership in the noncommutative Jacobson radical. -/
theorem map_mem_jacobsonRad_of_surjective {A B : Type*} [Ring A] [Ring B]
    {φ : A →+* B} (hsurj : Function.Surjective φ)
    {x : A} (hx : x ∈ jacobsonRad A) : φ x ∈ jacobsonRad B := by
  intro b
  rcases hsurj b with ⟨a, rfl⟩
  have hunit : IsUnit (1 - a * x) := hx a
  simpa [map_sub, map_one, map_mul] using hunit.map φ

end Functoriality

end InfoGeometry.Noncommutative.NoncommutativeTopologyIdealsAndQuotients
