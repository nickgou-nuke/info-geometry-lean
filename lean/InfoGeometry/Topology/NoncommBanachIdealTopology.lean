/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Contributors
-/
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.RingTheory.TwoSidedIdeal.Lattice
import Mathlib.RingTheory.Ideal.Maximal
import InfoGeometry.Algebraic.NoncommJacobsonRadical

/-!
# Ideal Topology and Quasinilpotent Radical Criterion in Noncommutative Banach Algebras

This file develops topological ideal theory over arbitrary noncommutative topological rings
`[Ring A] [TopologicalSpace A] [IsTopologicalRing A]` and noncommutative normed rings with
summable geometric series `[NormedRing A] [HasSummableGeomSeries A]`:

1. **Topological closures of ideals**: `twoSidedIdealClosure` and `leftIdealClosure`.
2. **Unit-ball separation of proper ideals**: in `[NormedRing A] [HasSummableGeomSeries A]`,
   no proper left or two-sided ideal meets the open unit ball `Metric.ball 1 1`
   (`one_le_norm_one_sub_of_mem_proper_twoSided`, `one_le_norm_one_sub_of_mem_proper_left`),
   so the closure of any proper ideal remains proper (`twoSidedIdealClosure_ne_top`,
   `leftIdealClosure_ne_top`).
3. **Automatic closedness**: every maximal proper two-sided ideal is closed
   (`isClosed_of_isMaximal_twoSidedIdeal`), every maximal left ideal is closed
   (`isClosed_of_isMaximal_leftIdeal`), and the Jacobson radical `jacobsonRadical A` is closed
   (`isClosed_jacobsonRadical`).
4. **Quasinilpotent criterion**: `‖x ^ n‖ < 1 → IsUnit (1 - x)` (`isUnit_one_sub_of_norm_pow_lt_one`),
   yielding `mem_jacobsonRadical_of_quasinilpotent` and `le_jacobsonRadical_of_quasinilpotent_ideal`.
-/

namespace InfoGeometry.Topology.NoncommBanachIdeal

open InfoGeometry.Algebraic.NoncommJacobson

section TopologicalClosure

variable {A : Type*} [Ring A] [TopologicalSpace A] [IsTopologicalRing A]

/-- The topological closure of a two-sided ideal in a noncommutative topological ring
is again a two-sided ideal. -/
def twoSidedIdealClosure (I : TwoSidedIdeal A) : TwoSidedIdeal A :=
  TwoSidedIdeal.mk'
    (closure (I : Set A))
    (subset_closure (I.zero_mem))
    (fun {_ _} hx hy =>
      map_mem_closure₂ continuous_add hx hy fun _ ha _ hb => I.add_mem ha hb)
    (fun {_} hx =>
      map_mem_closure continuous_neg hx fun _ ha => I.neg_mem ha)
    (fun {r _} hx =>
      map_mem_closure (continuous_const_mul r) hx fun _ ha => I.mul_mem_left r _ ha)
    (fun {_ r} hx =>
      map_mem_closure (f := fun z : A => z * r) (continuous_mul_const r) hx
        fun _ ha => I.mul_mem_right _ r ha)

@[simp]
lemma mem_twoSidedIdealClosure {I : TwoSidedIdeal A} {x : A} :
    x ∈ twoSidedIdealClosure I ↔ x ∈ closure (I : Set A) := by
  unfold twoSidedIdealClosure
  exact TwoSidedIdeal.mem_mk' _ _ _ _ _ _ x

@[simp]
lemma coe_twoSidedIdealClosure (I : TwoSidedIdeal A) :
    (twoSidedIdealClosure I : Set A) = closure (I : Set A) :=
  Set.ext fun _ => mem_twoSidedIdealClosure

lemma le_twoSidedIdealClosure (I : TwoSidedIdeal A) : I ≤ twoSidedIdealClosure I := by
  intro x hx
  rw [mem_twoSidedIdealClosure]
  exact subset_closure hx

/-- The topological closure of a left ideal `L : Ideal A` in a noncommutative topological
ring is again a left ideal. -/
def leftIdealClosure (L : Ideal A) : Ideal A where
  carrier := closure (L : Set A)
  zero_mem' := subset_closure L.zero_mem
  add_mem' hx hy :=
    map_mem_closure₂ continuous_add hx hy fun _ ha _ hb => L.add_mem ha hb
  smul_mem' r _ hx :=
    map_mem_closure (continuous_const_mul r) hx fun _ ha => L.smul_mem r ha

@[simp]
lemma coe_leftIdealClosure (L : Ideal A) :
    (leftIdealClosure L : Set A) = closure (L : Set A) :=
  rfl

lemma le_leftIdealClosure (L : Ideal A) : L ≤ leftIdealClosure L :=
  subset_closure

end TopologicalClosure

section NormedProperClosure

variable {A : Type*} [NormedRing A] [HasSummableGeomSeries A]

/-- No element of a proper two-sided ideal can lie in the open ball `‖1 - x‖ < 1`. -/
theorem one_le_norm_one_sub_of_mem_proper_twoSided {I : TwoSidedIdeal A} (hI : I ≠ ⊤)
    {x : A} (hx : x ∈ I) : (1 : ℝ) ≤ ‖1 - x‖ := by
  by_contra hlt
  push Not at hlt
  let u : Aˣ := Units.oneSub (1 - x) hlt
  have hu : (u : A) = x := by
    rw [Units.val_oneSub, sub_sub_cancel]
  have h1 : (1 : A) ∈ I := by
    have hmul : ((u⁻¹ : Aˣ) : A) * x = 1 := by
      rw [← hu, Units.inv_mul]
    rw [← hmul]
    exact I.mul_mem_left _ x hx
  exact hI ((TwoSidedIdeal.one_mem_iff I).mp h1)

/-- No element of a proper left ideal can lie in the open ball `‖1 - x‖ < 1`. -/
theorem one_le_norm_one_sub_of_mem_proper_left {L : Ideal A} (hL : L ≠ ⊤)
    {x : A} (hx : x ∈ L) : (1 : ℝ) ≤ ‖1 - x‖ := by
  by_contra hlt
  push Not at hlt
  let u : Aˣ := Units.oneSub (1 - x) hlt
  have hu : (u : A) = x := by
    rw [Units.val_oneSub, sub_sub_cancel]
  have h1 : (1 : A) ∈ L := by
    have hmul : ((u⁻¹ : Aˣ) : A) * x = 1 := by
      rw [← hu, Units.inv_mul]
    rw [← hmul]
    exact L.smul_mem ((u⁻¹ : Aˣ) : A) hx
  exact hL ((Ideal.eq_top_iff_one L).mpr h1)

/-- The closure of a proper two-sided ideal in a Banach/summable-geometric-series ring
cannot contain `1`. -/
theorem twoSidedIdealClosure_ne_top {I : TwoSidedIdeal A} (hI : I ≠ ⊤) :
    twoSidedIdealClosure I ≠ ⊤ := by
  intro htop
  have h1 : (1 : A) ∈ twoSidedIdealClosure I := htop ▸ TwoSidedIdeal.mem_top A
  have h1_cl : (1 : A) ∈ closure (I : Set A) := by
    rwa [← SetLike.mem_coe, coe_twoSidedIdealClosure] at h1
  rw [Metric.mem_closure_iff] at h1_cl
  obtain ⟨x, hxI, hdist⟩ := h1_cl 1 one_pos
  have hnorm : ‖1 - x‖ < 1 := by
    simpa [dist_eq_norm] using hdist
  exact absurd (one_le_norm_one_sub_of_mem_proper_twoSided hI hxI) (not_le_of_gt hnorm)

/-- The closure of a proper left ideal in a Banach/summable-geometric-series ring
cannot contain `1`. -/
theorem leftIdealClosure_ne_top {L : Ideal A} (hL : L ≠ ⊤) :
    leftIdealClosure L ≠ ⊤ := by
  intro htop
  have h1 : (1 : A) ∈ leftIdealClosure L := htop ▸ Submodule.mem_top
  have h1_cl : (1 : A) ∈ closure (L : Set A) := h1
  rw [Metric.mem_closure_iff] at h1_cl
  obtain ⟨x, hxL, hdist⟩ := h1_cl 1 one_pos
  have hnorm : ‖1 - x‖ < 1 := by
    simpa [dist_eq_norm] using hdist
  exact absurd (one_le_norm_one_sub_of_mem_proper_left hL hxL) (not_le_of_gt hnorm)

/-- Every maximal proper two-sided ideal in `[NormedRing A] [HasSummableGeomSeries A]`
is topologically closed. -/
theorem isClosed_of_isMaximal_twoSidedIdeal (M : TwoSidedIdeal A)
    (hmax : Maximal (· ≠ (⊤ : TwoSidedIdeal A)) M) : IsClosed (M : Set A) := by
  have heq : M = twoSidedIdealClosure M :=
    hmax.eq_of_le (twoSidedIdealClosure_ne_top hmax.prop) (le_twoSidedIdealClosure M)
  rw [← closure_eq_iff_isClosed, ← coe_twoSidedIdealClosure, ← heq]

/-- Every maximal left ideal in `[NormedRing A] [HasSummableGeomSeries A]`
is topologically closed. -/
theorem isClosed_of_isMaximal_leftIdeal (L : Ideal A) (hL : L.IsMaximal) :
    IsClosed (L : Set A) := by
  have heq : L = leftIdealClosure L :=
    hL.eq_of_le (leftIdealClosure_ne_top hL.ne_top) (le_leftIdealClosure L)
  rw [← closure_eq_iff_isClosed, ← coe_leftIdealClosure, ← heq]

/-- **Closedness of the Jacobson radical**: in any noncommutative normed ring with
summable geometric series, `jacobsonRadical A` is topologically closed. -/
theorem isClosed_jacobsonRadical (A : Type*) [NormedRing A] [HasSummableGeomSeries A] :
    IsClosed (jacobsonRadical A : Set A) := by
  have hset : (jacobsonRadical A : Set A) =
      ⋂ (L : Ideal A) (_ : L.IsMaximal), (L : Set A) := by
    ext x
    simp only [SetLike.mem_coe, Set.mem_iInter]
    exact mem_jacobsonRadical_iff_forall_isMaximal_leftIdeal
  rw [hset]
  exact isClosed_iInter fun L => isClosed_iInter fun hL => isClosed_of_isMaximal_leftIdeal L hL

end NormedProperClosure

section QuasinilpotentCriterion

variable {A : Type*} [NormedRing A] [HasSummableGeomSeries A]

omit [HasSummableGeomSeries A] in
private lemma one_sub_mul_sum_range (x : A) (n : ℕ) :
    (1 - x) * (∑ k ∈ Finset.range n, x ^ k) = 1 - x ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ']
    noncomm_ring

omit [HasSummableGeomSeries A] in
private lemma sum_range_mul_one_sub (x : A) (n : ℕ) :
    (∑ k ∈ Finset.range n, x ^ k) * (1 - x) = 1 - x ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
    noncomm_ring

/-- **Power-norm unit criterion**: if `‖x ^ n‖ < 1` for some `n : ℕ` (in particular for
every quasinilpotent element `x` since `lim ‖x ^ n‖^(1/n) = 0`), then `1 - x` is a unit. -/
theorem isUnit_one_sub_of_norm_pow_lt_one {x : A} {n : ℕ} (h : ‖x ^ n‖ < 1) :
    IsUnit (1 - x) := by
  let u : Aˣ := Units.oneSub (x ^ n) h
  let s : A := ∑ k ∈ Finset.range n, x ^ k
  have hu : (u : A) = 1 - x ^ n := Units.val_oneSub (x ^ n) h
  have hL : (((u⁻¹ : Aˣ) : A) * s) * (1 - x) = 1 := by
    calc (((u⁻¹ : Aˣ) : A) * s) * (1 - x)
        = ((u⁻¹ : Aˣ) : A) * (s * (1 - x)) := by noncomm_ring
      _ = ((u⁻¹ : Aˣ) : A) * (1 - x ^ n) := by rw [sum_range_mul_one_sub]
      _ = ((u⁻¹ : Aˣ) : A) * (u : A) := by rw [← hu]
      _ = 1 := Units.inv_mul u
  have hR : (1 - x) * (s * ((u⁻¹ : Aˣ) : A)) = 1 := by
    calc (1 - x) * (s * ((u⁻¹ : Aˣ) : A))
        = ((1 - x) * s) * ((u⁻¹ : Aˣ) : A) := by noncomm_ring
      _ = (1 - x ^ n) * ((u⁻¹ : Aˣ) : A) := by rw [one_sub_mul_sum_range]
      _ = (u : A) * ((u⁻¹ : Aˣ) : A) := by rw [← hu]
      _ = 1 := Units.mul_inv u
  have hlr : ((u⁻¹ : Aˣ) : A) * s = s * ((u⁻¹ : Aˣ) : A) := by
    calc ((u⁻¹ : Aˣ) : A) * s
        = (((u⁻¹ : Aˣ) : A) * s) * ((1 - x) * (s * ((u⁻¹ : Aˣ) : A))) := by rw [hR, mul_one]
      _ = ((((u⁻¹ : Aˣ) : A) * s) * (1 - x)) * (s * ((u⁻¹ : Aˣ) : A)) := by noncomm_ring
      _ = 1 * (s * ((u⁻¹ : Aˣ) : A)) := by rw [hL]
      _ = s * ((u⁻¹ : Aˣ) : A) := one_mul _
  exact ⟨⟨1 - x, s * ((u⁻¹ : Aˣ) : A), hR, hlr ▸ hL⟩, rfl⟩

/-- If every left multiple `r * x` has some power of norm `< 1`, then `x ∈ jacobsonRadical A`. -/
theorem mem_jacobsonRadical_of_quasinilpotent {x : A}
    (hx : ∀ r : A, ∃ n : ℕ, ‖(r * x) ^ n‖ < 1) : x ∈ jacobsonRadical A := by
  rw [mem_jacobsonRadical_iff_isUnit_left]
  intro r
  obtain ⟨n, hn⟩ := hx r
  exact isUnit_one_sub_of_norm_pow_lt_one hn

/-- Every two-sided ideal consisting of topologically nilpotent / power-contracting elements
lies in `jacobsonRadical A`. -/
theorem le_jacobsonRadical_of_quasinilpotent_ideal (I : TwoSidedIdeal A)
    (hI : ∀ x ∈ I, ∃ n : ℕ, ‖x ^ n‖ < 1) : I ≤ jacobsonRadical A := by
  intro x hx
  exact mem_jacobsonRadical_of_quasinilpotent fun r => hI (r * x) (I.mul_mem_left r x hx)

end QuasinilpotentCriterion

end InfoGeometry.Topology.NoncommBanachIdeal
