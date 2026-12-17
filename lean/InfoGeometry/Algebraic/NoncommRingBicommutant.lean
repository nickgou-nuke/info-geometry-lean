/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Ring.Center
import Mathlib.Algebra.Star.Subalgebra
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Algebra.Logarithm
import InfoGeometry.Algebraic.NoncommMoritaPeirceEquivalence

/-!
# Commutant, Bicommutant, and Spectral-Invariance Theory in Noncommutative Rings and Banach Algebras

Formalizes the noncommutative commutant/bicommutant Galois connection and its algebraic, *-ring,
topological, and analytic invariances over arbitrary noncommutative rings (`[Ring A]`,
`[Ring A] [StarRing A]`, `[IsTopologicalRing A] [T2Space A]`, and
`[NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]`):

1. **Commutant & Bicommutant Galois Connection**:
   - `commutant S : Subring A` and `bicommutant S : Subring A`,
   - antitonicity `commutant_anti`, monotonicity `bicommutant_mono`,
   - triple-commutant identity `commutant_bicommutant` ($S''' = S'$),
   - idempotence `bicommutant_idem` ($S'''' = S''$), `commutant_univ : commutant univ = center A`,
   - adjunction equivalence `subring_le_commutant_iff`.
2. **Abelian Bicommutants, Maximal Abelian Subrings, and Inverse-Closedness**:
   - `bicommutant_comm_of_comm`: the bicommutant of a commuting subset is commutative,
   - `isMaximalAbelian_iff_commutant_eq`: maximal abelian subrings equal their own commutant,
   - `inv_mem_commutant` and `inv_mem_bicommutant`: inverse-closedness for units `u : Aˣ`.
3. **Peirce-Even Commutant Characterization**:
   - `mem_commutant_singleton_idem_iff`: commuting with an idempotent `e` characterizes the
     Peirce diagonal `e x e + (1 - e) x (1 - e)`.
4. ***-Invariance, Topological Closedness, and Banach Analytic Closure**:
   - `star_mem_commutant` and `star_mem_bicommutant` for self-adjoint sets `S`,
   - `isClosed_commutant`, `isClosed_bicommutant`, and `closure_subset_bicommutant`,
   - `exp_mem_commutant`, `log_mem_commutant`, and `exp_mem_bicommutant`.
-/

namespace InfoGeometry.Algebraic.NoncommRingBicommutant

section CommutantCore

variable {A : Type*} [Ring A]

/-- The commutant subring `S' := {x : A | ∀ s ∈ S, Commute x s}` in an arbitrary ring `A`. -/
def commutant (S : Set A) : Subring A where
  carrier := {x : A | ∀ s ∈ S, Commute x s}
  one_mem' _ _ := Commute.one_left _
  mul_mem' hx hy s hs := (hx s hs).mul_left (hy s hs)
  zero_mem' _ _ := Commute.zero_left _
  add_mem' hx hy s hs := (hx s hs).add_left (hy s hs)
  neg_mem' hx s hs := (hx s hs).neg_left

/-- The bicommutant subring `S'' := (S')'` in an arbitrary ring `A`. -/
def bicommutant (S : Set A) : Subring A :=
  commutant (commutant S : Set A)

@[simp]
theorem mem_commutant_iff {S : Set A} {x : A} :
    x ∈ commutant S ↔ ∀ s ∈ S, Commute x s :=
  Iff.rfl

@[simp]
theorem mem_bicommutant_iff {S : Set A} {x : A} :
    x ∈ bicommutant S ↔ ∀ y ∈ commutant S, Commute x y :=
  Iff.rfl

theorem commutant_anti {S T : Set A} (h : S ⊆ T) : commutant T ≤ commutant S :=
  fun _ hx s hs => hx s (h hs)

theorem subset_bicommutant (S : Set A) : S ⊆ (bicommutant S : Set A) :=
  fun s hs _ hy => (hy s hs).symm

theorem bicommutant_mono {S T : Set A} (h : S ⊆ T) : bicommutant S ≤ bicommutant T :=
  commutant_anti (commutant_anti h)

/-- **Triple-Commutant Theorem ($S''' = S'$)** over any ring `A`. -/
theorem commutant_bicommutant (S : Set A) :
    commutant (bicommutant S : Set A) = commutant S :=
  le_antisymm (commutant_anti (subset_bicommutant S)) (subset_bicommutant (commutant S : Set A))

/-- **Bicommutant Closure Idempotence ($S'''' = S''$)** over any ring `A`. -/
theorem bicommutant_idem (S : Set A) :
    bicommutant (bicommutant S : Set A) = bicommutant S := by
  change commutant (commutant (bicommutant S : Set A) : Set A) = bicommutant S
  rw [commutant_bicommutant]
  rfl

theorem commutant_univ : commutant (Set.univ : Set A) = Subring.center A := by
  ext x
  rw [mem_commutant_iff, Subring.mem_center_iff]
  exact ⟨fun h g => (h g (Set.mem_univ g)).symm.eq, fun h g _ => (h g).symm⟩

theorem commutant_empty : commutant (∅ : Set A) = ⊤ := by
  ext x
  simp

theorem subring_le_commutant_iff (R₁ R₂ : Subring A) :
    R₁ ≤ commutant (R₂ : Set A) ↔ R₂ ≤ commutant (R₁ : Set A) :=
  ⟨fun h y hy _x hx => (h hx y hy).symm, fun h x hx _y hy => (h hy x hx).symm⟩

end CommutantCore

section AbelianAndSpectral

variable {A : Type*} [Ring A]

/-- If `S` is a commuting subset, then `S ⊆ S'` and `S''` is still commutative. -/
theorem le_commutant_self_of_comm {S : Set A} (hS : ∀ x ∈ S, ∀ y ∈ S, Commute x y) :
    bicommutant S ≤ commutant S := by
  have hsub : S ⊆ (commutant S : Set A) := fun x hx y hy => hS x hx y hy
  exact commutant_anti hsub

theorem bicommutant_comm_of_comm {S : Set A} (hS : ∀ x ∈ S, ∀ y ∈ S, Commute x y) :
    ∀ x ∈ bicommutant S, ∀ y ∈ bicommutant S, Commute x y := by
  intro x hx y hy
  exact hx y (le_commutant_self_of_comm hS hy)

/-- A commutative subring `M` is maximal abelian iff `commutant M = M`. -/
theorem isMaximalAbelian_iff_commutant_eq (M : Subring A)
    (hM : ∀ x ∈ M, ∀ y ∈ M, Commute x y) :
    (∀ N : Subring A, M ≤ N → (∀ x ∈ N, ∀ y ∈ N, Commute x y) → N = M) ↔
      commutant (M : Set A) = M := by
  constructor
  · intro hmax
    have hMle : M ≤ commutant (M : Set A) := fun x hx y hy => hM x hx y hy
    refine le_antisymm ?_ hMle
    intro x hx
    let S := (M : Set A) ∪ {x}
    have hScomm : ∀ a ∈ S, ∀ b ∈ S, Commute a b := by
      rintro a ha b hb
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · exact hM a ha b hb
      · rw [Set.mem_singleton_iff.mp hb]
        exact (hx a ha).symm
      · rw [Set.mem_singleton_iff.mp ha]
        exact hx b hb
      · rw [Set.mem_singleton_iff.mp ha, Set.mem_singleton_iff.mp hb]
    have hbicomm : ∀ a ∈ bicommutant S, ∀ b ∈ bicommutant S, Commute a b :=
      bicommutant_comm_of_comm hScomm
    have hMbic : M ≤ bicommutant S := fun m hm =>
      subset_bicommutant S (Or.inl hm)
    have heq := hmax (bicommutant S) hMbic hbicomm
    have hxmem : x ∈ bicommutant S := subset_bicommutant S (Or.inr rfl)
    rwa [heq] at hxmem
  · intro hcomm N hMN hNcomm
    have hNle : N ≤ commutant (M : Set A) := fun n hn m hm => hNcomm n hn m (hMN hm)
    rw [hcomm] at hNle
    exact le_antisymm hNle hMN

/-- Inverse-closedness: if a unit `u` commutes with `S`, so does `u⁻¹`. -/
theorem inv_mem_commutant {S : Set A} (u : Aˣ) (hu : (u : A) ∈ commutant S) :
    ((u⁻¹ : Aˣ) : A) ∈ commutant S :=
  fun s hs => (hu s hs).units_inv_left

/-- Inverse-closedness of the bicommutant subring for units of `A`. -/
theorem inv_mem_bicommutant {S : Set A} (u : Aˣ) (hu : (u : A) ∈ bicommutant S) :
    ((u⁻¹ : Aˣ) : A) ∈ bicommutant S :=
  inv_mem_commutant u hu

end AbelianAndSpectral

section PeirceCommutant

variable {A : Type*} [Ring A]

/-- Commuting with an idempotent `e` is equivalent to lying in the Peirce diagonal
`e x e + (1 - e) x (1 - e)`. -/
theorem mem_commutant_singleton_idem_iff {e x : A} (he : e * e = e) :
    x ∈ commutant ({e} : Set A) ↔ x = e * x * e + (1 - e) * x * (1 - e) := by
  constructor
  · intro hx
    have hxe : x * e = e * x := hx e rfl
    calc
      x = (e + (1 - e)) * x * (e + (1 - e)) := by simp
      _ = e * x * e + e * (x * (1 - e)) + (1 - e) * (x * e) + (1 - e) * x * (1 - e) := by
            noncomm_ring
      _ = e * x * e + e * ((1 - e) * x) + (1 - e) * (e * x) + (1 - e) * x * (1 - e) := by
            have h1 : x * (1 - e) = (1 - e) * x := by
              calc
                x * (1 - e) = x - x * e := by noncomm_ring
                _ = x - e * x := by rw [hxe]
                _ = (1 - e) * x := by noncomm_ring
            rw [h1, hxe]
      _ = e * x * e + (1 - e) * x * (1 - e) := by
            have he1 : e * (1 - e) = 0 := by
              calc
                e * (1 - e) = e - e * e := by noncomm_ring
                _ = 0 := by rw [he, sub_self]
            have h1e : (1 - e) * e = 0 := by
              calc
                (1 - e) * e = e - e * e := by noncomm_ring
                _ = 0 := by rw [he, sub_self]
            rw [← mul_assoc e (1 - e) x, he1, zero_mul, add_zero,
              ← mul_assoc (1 - e) e x, h1e, zero_mul, add_zero]
  · intro hdiag s hs
    rw [Set.mem_singleton_iff.mp hs]
    have he1 : e * (1 - e) = 0 := by
      calc
        e * (1 - e) = e - e * e := by noncomm_ring
        _ = 0 := by rw [he, sub_self]
    have h1e : (1 - e) * e = 0 := by
      calc
        (1 - e) * e = e - e * e := by noncomm_ring
        _ = 0 := by rw [he, sub_self]
    change x * e = e * x
    rw [hdiag]
    calc
      (e * x * e + (1 - e) * x * (1 - e)) * e
          = e * x * (e * e) + (1 - e) * x * ((1 - e) * e) := by noncomm_ring
      _ = e * x * e := by rw [he, h1e, mul_zero, add_zero]
      _ = (e * e) * x * e + (e * (1 - e)) * x * (1 - e) := by rw [he, he1, zero_mul, zero_mul, add_zero]
      _ = e * (e * x * e + (1 - e) * x * (1 - e)) := by noncomm_ring

theorem mem_center_iff_commutant_singleton_eq_top (a : A) :
    a ∈ Subring.center A ↔ commutant ({a} : Set A) = ⊤ := by
  rw [Subring.mem_center_iff, eq_top_iff]
  constructor
  · intro ha x _ s hs
    rw [Set.mem_singleton_iff.mp hs]
    exact ha x
  · intro h x
    exact (h trivial a rfl).eq

end PeirceCommutant

section StarAndTopology

theorem star_mem_commutant {A : Type*} [Ring A] [StarRing A] {S : Set A}
    (hS : ∀ s ∈ S, star s ∈ S) {x : A} (hx : x ∈ commutant S) :
    star x ∈ commutant S := by
  intro s hs
  have hcomm : Commute x (star s) := hx (star s) (hS s hs)
  simpa using hcomm.star_star

theorem star_mem_bicommutant {A : Type*} [Ring A] [StarRing A] {S : Set A}
    (hS : ∀ s ∈ S, star s ∈ S) {x : A} (hx : x ∈ bicommutant S) :
    star x ∈ bicommutant S :=
  star_mem_commutant (fun _ hy => star_mem_commutant hS hy) hx

theorem isClosed_commutant {A : Type*} [Ring A] [TopologicalSpace A]
    [IsTopologicalRing A] [T2Space A] (S : Set A) :
    IsClosed (commutant S : Set A) := by
  have heq : (commutant S : Set A) = ⋂ s ∈ S, {x : A | x * s = s * x} := by
    ext x
    simp [commutant, Commute, SemiconjBy]
  rw [heq]
  exact isClosed_biInter fun s _ =>
    isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)

theorem isClosed_bicommutant {A : Type*} [Ring A] [TopologicalSpace A]
    [IsTopologicalRing A] [T2Space A] (S : Set A) :
    IsClosed (bicommutant S : Set A) :=
  isClosed_commutant (commutant S : Set A)

theorem closure_subset_bicommutant {A : Type*} [Ring A] [TopologicalSpace A]
    [IsTopologicalRing A] [T2Space A] (S : Set A) :
    closure S ⊆ (bicommutant S : Set A) :=
  closure_minimal (subset_bicommutant S) (isClosed_bicommutant S)

end StarAndTopology

section BanachExpLog

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

omit [CompleteSpace A] in
theorem exp_mem_commutant (S : Set A) {x : A} (hx : x ∈ commutant S) :
    NormedSpace.exp x ∈ commutant S := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  intro s hs
  exact ((hx s hs).symm.exp_right).symm

omit [NormedAlgebra ℝ A] [CompleteSpace A] in
theorem log_mem_commutant (S : Set A) {x : A} (hx : x ∈ commutant S) :
    NormedSpace.log x ∈ commutant S := by
  intro s hs
  exact (hx s hs).log_left

omit [CompleteSpace A] in
theorem exp_mem_bicommutant (S : Set A) {x : A} (hx : x ∈ bicommutant S) :
    NormedSpace.exp x ∈ bicommutant S :=
  exp_mem_commutant (commutant S : Set A) hx

omit [NormedAlgebra ℝ A] [CompleteSpace A] in
theorem log_mem_bicommutant (S : Set A) {x : A} (hx : x ∈ bicommutant S) :
    NormedSpace.log x ∈ bicommutant S :=
  log_mem_commutant (commutant S : Set A) hx

end BanachExpLog

end InfoGeometry.Algebraic.NoncommRingBicommutant
