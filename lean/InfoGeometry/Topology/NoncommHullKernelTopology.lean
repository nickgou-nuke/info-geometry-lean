/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.RingTheory.TwoSidedIdeal.Operations
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Basic
import Mathlib.Order.Zorn

/-!
# Noncommutative Hull–Kernel (Jacobson–Zariski) Topology on Prime Two-Sided Ideals

Formalizes the genuine noncommutative prime spectrum `NoncommSpec A` over any unital
noncommutative ring `[Ring A]`, built on `TwoSidedIdeal A` (no commutativity assumed):

1. **Noncommutative Prime Two-Sided Ideals (`IsPrimeTwoSided P`):**
   - `P ≠ ⊤` and `∀ a b : A, (∀ r : A, a * r * b ∈ P) → a ∈ P ∨ b ∈ P`.
   - Equivalence `isPrimeTwoSided_iff_ideal_mul`: `I * J ≤ P → I ≤ P ∨ J ≤ P` on two-sided ideals.
2. **Zorn's Lemma and Maximal Proper Two-Sided Ideals:**
   - Every proper two-sided ideal `I ≠ ⊤` is contained in a maximal proper two-sided ideal `M`
     (`exists_max_proper_twoSidedIdeal`), and every maximal proper two-sided ideal is prime
     (`isPrimeTwoSided_of_maximal`).
3. **Hull–Kernel Topology on `NoncommSpec A`:**
   - Galois connection between `hull : Set A → Set (NoncommSpec A)` and
     `ker : Set (NoncommSpec A) → TwoSidedIdeal A`.
   - Kuratowski closed-set axioms using `prodSet s t := {z | ∃ a ∈ s, ∃ b ∈ t, ∃ r : A, z = a * r * b}`.
   - Topological space instance via `TopologicalSpace.ofClosed`, closure characterization
     `closure_eq_hull_ker`, `closure_singleton_eq`, `isClosed_singleton_iff_maximal`,
     `T0Space (NoncommSpec A)`, and **quasi-compactness `CompactSpace (NoncommSpec A)`**.
4. **Surjective Functoriality:**
   - Every surjective ring homomorphism `f : A →+* B` induces a continuous closed map
     `comapSurj f hf : NoncommSpec B → NoncommSpec A` whose image is `hull {a | f a = 0}`.
-/

namespace InfoGeometry.Topology.NoncommHullKernel

section PrimeTwoSidedIdeals

variable {A : Type*} [Ring A]

/-- A two-sided ideal `P` of a noncommutative ring `A` is prime iff `P ≠ ⊤` and
`(∀ r : A, a * r * b ∈ P) → a ∈ P ∨ b ∈ P`. -/
structure IsPrimeTwoSided (P : TwoSidedIdeal A) : Prop where
  ne_top : P ≠ ⊤
  mem_or_mem : ∀ a b : A, (∀ r : A, a * r * b ∈ P) → a ∈ P ∨ b ∈ P

/-- Element-wise two-sided multiplication witness `x * r * y ∈ P` lifts from generators `a, b`
to `TwoSidedIdeal.span {a}` and `TwoSidedIdeal.span {b}`. -/
private lemma mul_sandwich_mem_of_generators {P : TwoSidedIdeal A} {a b : A}
    (h : ∀ r : A, a * r * b ∈ P) :
    ∀ x ∈ TwoSidedIdeal.span ({a} : Set A), ∀ y ∈ TwoSidedIdeal.span ({b} : Set A),
      ∀ r : A, x * r * y ∈ P := by
  have hleft : ∀ x ∈ TwoSidedIdeal.span ({a} : Set A), ∀ r : A, x * r * b ∈ P := by
    intro x hx
    induction hx using TwoSidedIdeal.span_induction with
    | mem z hz =>
      rw [Set.mem_singleton_iff] at hz
      subst hz
      exact h
    | zero =>
      intro r
      simp
    | add x₁ x₂ _ _ ih₁ ih₂ =>
      intro r
      rw [add_mul, add_mul]
      exact P.add_mem (ih₁ r) (ih₂ r)
    | neg x₁ _ ih =>
      intro r
      rw [neg_mul, neg_mul]
      exact P.neg_mem (ih r)
    | left_absorb c x₁ _ ih =>
      intro r
      rw [mul_assoc, mul_assoc]
      exact P.mul_mem_left c (x₁ * (r * b)) (by rw [← mul_assoc]; exact ih r)
    | right_absorb c x₁ _ ih =>
      intro r
      rw [mul_assoc x₁ c r]
      exact ih (c * r)
  intro x hx y hy
  induction hy using TwoSidedIdeal.span_induction with
  | mem z hz =>
    rw [Set.mem_singleton_iff] at hz
    subst hz
    exact hleft x hx
  | zero =>
    intro r
    simp
  | add y₁ y₂ _ _ ih₁ ih₂ =>
    intro r
    rw [mul_add]
    exact P.add_mem (ih₁ r) (ih₂ r)
  | neg y₁ _ ih =>
    intro r
    rw [mul_neg]
    exact P.neg_mem (ih r)
  | left_absorb c y₁ _ ih =>
    intro r
    rw [← mul_assoc (x * r) c y₁, mul_assoc x r c]
    exact ih (r * c)
  | right_absorb c y₁ _ ih =>
    intro r
    rw [← mul_assoc (x * r) y₁ c]
    exact P.mul_mem_right _ c (ih r)

/-- Characterization of prime two-sided ideals via product containment `I * J ≤ P → I ≤ P ∨ J ≤ P`. -/
theorem isPrimeTwoSided_iff_ideal_mul (P : TwoSidedIdeal A) :
    IsPrimeTwoSided P ↔
      P ≠ ⊤ ∧ ∀ I J : TwoSidedIdeal A, (∀ x ∈ I, ∀ y ∈ J, x * y ∈ P) → I ≤ P ∨ J ≤ P := by
  constructor
  · intro hP
    refine ⟨hP.ne_top, fun I J hIJ => ?_⟩
    by_cases hI : I ≤ P
    · exact Or.inl hI
    · right
      have hnot : ∃ a ∈ I, a ∉ P := by
        by_contra hall
        push Not at hall
        exact hI hall
      rcases hnot with ⟨a, haI, haP⟩
      intro b hbJ
      have hab : ∀ r : A, a * r * b ∈ P := fun r => hIJ (a * r) (I.mul_mem_right a r haI) b hbJ
      rcases hP.mem_or_mem a b hab with h | h
      · exact absurd h haP
      · exact h
  · rintro ⟨hne, hIJ⟩
    refine ⟨hne, fun a b hab => ?_⟩
    have hmul : ∀ x ∈ TwoSidedIdeal.span ({a} : Set A),
        ∀ y ∈ TwoSidedIdeal.span ({b} : Set A), x * y ∈ P := by
      intro x hx y hy
      simpa using mul_sandwich_mem_of_generators hab x hx y hy 1
    rcases hIJ _ _ hmul with h1 | h2
    · exact Or.inl (h1 (TwoSidedIdeal.subset_span (Set.mem_singleton a)))
    · exact Or.inr (h2 (TwoSidedIdeal.subset_span (Set.mem_singleton b)))

/-- Every proper two-sided ideal of a unital ring is contained in a maximal proper two-sided ideal. -/
theorem exists_max_proper_twoSidedIdeal {I : TwoSidedIdeal A} (hI : I ≠ ⊤) :
    ∃ M : TwoSidedIdeal A, I ≤ M ∧ Maximal (· ≠ (⊤ : TwoSidedIdeal A)) M := by
  refine zorn_le_nonempty₀ {K : TwoSidedIdeal A | K ≠ ⊤} ?_ I hI
  intro c hcs hc y hyc
  let carrier : Set A := ⋃ K ∈ c, (K : Set A)
  have hz : (0 : A) ∈ carrier := Set.mem_biUnion hyc (TwoSidedIdeal.zero_mem y)
  have hadd : ∀ {a b : A}, a ∈ carrier → b ∈ carrier → a + b ∈ carrier := by
    intro a b ha hb
    rcases Set.mem_iUnion₂.mp ha with ⟨K₁, hK₁, ha₁⟩
    rcases Set.mem_iUnion₂.mp hb with ⟨K₂, hK₂, hb₂⟩
    rcases hc.total hK₁ hK₂ with h12 | h21
    · exact Set.mem_biUnion hK₂ (K₂.add_mem (h12 ha₁) hb₂)
    · exact Set.mem_biUnion hK₁ (K₁.add_mem ha₁ (h21 hb₂))
  have hneg : ∀ {a : A}, a ∈ carrier → -a ∈ carrier := by
    intro a ha
    rcases Set.mem_iUnion₂.mp ha with ⟨K, hK, haK⟩
    exact Set.mem_biUnion hK (K.neg_mem haK)
  have hl : ∀ {a b : A}, b ∈ carrier → a * b ∈ carrier := by
    intro a b hb
    rcases Set.mem_iUnion₂.mp hb with ⟨K, hK, hbK⟩
    exact Set.mem_biUnion hK (K.mul_mem_left a b hbK)
  have hr : ∀ {a b : A}, a ∈ carrier → a * b ∈ carrier := by
    intro a b ha
    rcases Set.mem_iUnion₂.mp ha with ⟨K, hK, haK⟩
    exact Set.mem_biUnion hK (K.mul_mem_right a b haK)
  let U : TwoSidedIdeal A := TwoSidedIdeal.mk' carrier hz hadd hneg hl hr
  have hU_ne : U ≠ ⊤ := by
    intro htop
    have h1 : (1 : A) ∈ U := htop ▸ TwoSidedIdeal.mem_top A
    rw [TwoSidedIdeal.mem_mk'] at h1
    rcases Set.mem_iUnion₂.mp h1 with ⟨K, hKc, h1K⟩
    exact hcs hKc ((TwoSidedIdeal.one_mem_iff K).mp h1K)
  refine ⟨U, hU_ne, fun K hKc x hxK => ?_⟩
  rw [TwoSidedIdeal.mem_mk']
  exact Set.mem_biUnion hKc hxK

/-- Every maximal proper two-sided ideal of a unital ring is prime (`IsPrimeTwoSided`). -/
theorem isPrimeTwoSided_of_maximal {M : TwoSidedIdeal A}
    (hmax : Maximal (· ≠ (⊤ : TwoSidedIdeal A)) M) : IsPrimeTwoSided M := by
  refine ⟨hmax.prop, fun a b hab => ?_⟩
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨ha, hb⟩
  have hMa : M ⊔ TwoSidedIdeal.span ({a} : Set A) = ⊤ := by
    by_contra hne
    have heq := hmax.eq_of_le hne le_sup_left
    exact ha (heq ▸ TwoSidedIdeal.mem_sup_right (TwoSidedIdeal.subset_span (Set.mem_singleton a)))
  have hMb : M ⊔ TwoSidedIdeal.span ({b} : Set A) = ⊤ := by
    by_contra hne
    have heq := hmax.eq_of_le hne le_sup_left
    exact hb (heq ▸ TwoSidedIdeal.mem_sup_right (TwoSidedIdeal.subset_span (Set.mem_singleton b)))
  have h1a : (1 : A) ∈ M ⊔ TwoSidedIdeal.span ({a} : Set A) := hMa ▸ TwoSidedIdeal.mem_top A
  have h1b : (1 : A) ∈ M ⊔ TwoSidedIdeal.span ({b} : Set A) := hMb ▸ TwoSidedIdeal.mem_top A
  rw [TwoSidedIdeal.mem_sup] at h1a h1b
  rcases h1a with ⟨m₁, hm₁, s₁, hs₁, hsum₁⟩
  rcases h1b with ⟨m₂, hm₂, s₂, hs₂, hsum₂⟩
  have hs₁₂ : s₁ * s₂ ∈ M := by
    simpa using mul_sandwich_mem_of_generators hab s₁ hs₁ s₂ hs₂ 1
  have h1M : (1 : A) ∈ M := by
    have hid : (1 : A) = m₁ * (m₂ + s₂) + (s₁ * m₂ + s₁ * s₂) := by
      calc (1 : A) = 1 * 1 := (mul_one 1).symm
        _ = (m₁ + s₁) * 1 := by rw [← hsum₁]
        _ = (m₁ + s₁) * (m₂ + s₂) := by rw [← hsum₂]
        _ = m₁ * (m₂ + s₂) + (s₁ * m₂ + s₁ * s₂) := by
              rw [add_mul, mul_add s₁ m₂ s₂]
    rw [hid]
    exact M.add_mem (M.mul_mem_right m₁ _ hm₁) (M.add_mem (M.mul_mem_left s₁ m₂ hm₂) hs₁₂)
  exact hmax.prop ((TwoSidedIdeal.one_mem_iff M).mp h1M)

end PrimeTwoSidedIdeals

section HullKernelSpace

variable (A : Type*) [Ring A]

/-- The prime spectrum of two-sided ideals of an arbitrary noncommutative ring `A`. -/
@[ext]
structure NoncommSpec where
  asIdeal : TwoSidedIdeal A
  isPrime : IsPrimeTwoSided asIdeal

variable {A}

theorem exists_prime_ge {I : TwoSidedIdeal A} (hI : I ≠ ⊤) :
    ∃ P : NoncommSpec A, I ≤ P.asIdeal := by
  rcases exists_max_proper_twoSidedIdeal hI with ⟨M, hIM, hmax⟩
  exact ⟨⟨M, isPrimeTwoSided_of_maximal hmax⟩, hIM⟩

/-- The hull `V(S) = {P ∈ NoncommSpec A | S ⊆ P}`. -/
def hull (S : Set A) : Set (NoncommSpec A) :=
  {P | S ⊆ (P.asIdeal : Set A)}

/-- The kernel `k(X) = ⋂_{P ∈ X} P` as a two-sided ideal of `A`. -/
def ker (X : Set (NoncommSpec A)) : TwoSidedIdeal A :=
  ⨅ P ∈ X, P.asIdeal

@[simp]
lemma mem_hull {S : Set A} {P : NoncommSpec A} : P ∈ hull S ↔ S ⊆ (P.asIdeal : Set A) :=
  Iff.rfl

@[simp]
lemma mem_ker {X : Set (NoncommSpec A)} {x : A} : x ∈ ker X ↔ ∀ P ∈ X, x ∈ P.asIdeal := by
  simp only [ker, iInf, TwoSidedIdeal.mem_sInf, Set.mem_range, forall_exists_index,
    forall_apply_eq_imp_iff]

theorem subset_ker_iff_subset_hull (S : Set A) (X : Set (NoncommSpec A)) :
    S ⊆ (ker X : Set A) ↔ X ⊆ hull S := by
  constructor
  · intro h P hP x hx
    exact (mem_ker.mp (h hx)) P hP
  · intro h x hx
    exact mem_ker.mpr fun P hP => h hP hx

lemma hull_empty : hull (∅ : Set A) = Set.univ := by
  ext P; simp

lemma hull_univ : hull (Set.univ : Set A) = ∅ := by
  ext P
  simp only [mem_hull, Set.mem_empty_iff_false, iff_false]
  intro h
  exact P.isPrime.ne_top ((TwoSidedIdeal.one_mem_iff P.asIdeal).mp (h (Set.mem_univ 1)))

lemma hull_span (S : Set A) : hull (TwoSidedIdeal.span S : Set A) = hull S := by
  ext P
  simp only [mem_hull]
  exact ⟨fun h => TwoSidedIdeal.subset_span.trans h, fun h => TwoSidedIdeal.span_le.mpr h⟩

lemma hull_eq_empty_iff_one_mem_span (S : Set A) :
    hull S = ∅ ↔ (1 : A) ∈ TwoSidedIdeal.span S := by
  rw [← hull_span]
  constructor
  · intro h
    by_contra h1
    have hne : TwoSidedIdeal.span S ≠ ⊤ := fun htop =>
      h1 (htop ▸ TwoSidedIdeal.mem_top A)
    rcases exists_prime_ge hne with ⟨P, hP⟩
    have hmem : P ∈ hull (TwoSidedIdeal.span S : Set A) := hP
    rw [h] at hmem
    exact hmem
  · intro h1
    ext P
    simp only [mem_hull, Set.mem_empty_iff_false, iff_false]
    intro hsub
    exact P.isPrime.ne_top ((TwoSidedIdeal.one_mem_iff P.asIdeal).mp (hsub h1))

/-- Product-sandwich generator set for union of noncommutative hulls. -/
def prodSet (s t : Set A) : Set A :=
  {z | ∃ a ∈ s, ∃ b ∈ t, ∃ r : A, z = a * r * b}

lemma hull_union_prodSet (s t : Set A) : hull s ∪ hull t = hull (prodSet s t) := by
  ext P
  constructor
  · rintro (hs | ht) z ⟨a, ha, b, hb, r, rfl⟩
    · exact P.asIdeal.mul_mem_right _ b (P.asIdeal.mul_mem_right a r (hs ha))
    · exact P.asIdeal.mul_mem_left (a * r) b (ht hb)
  · intro hprod
    by_cases hs : P ∈ hull s
    · exact Or.inl hs
    · right
      have hnot : ∃ a ∈ s, a ∉ P.asIdeal := by
        by_contra hall
        push Not at hall
        exact hs hall
      rcases hnot with ⟨a, has, haP⟩
      intro b hbt
      have hab : ∀ r : A, a * r * b ∈ P.asIdeal := fun r =>
        hprod ⟨a, has, b, hbt, r, rfl⟩
      rcases P.isPrime.mem_or_mem a b hab with h | h
      · exact absurd h haP
      · exact h

lemma hull_iUnion {ι : Sort*} (S : ι → Set A) : hull (⋃ i, S i) = ⋂ i, hull (S i) := by
  ext P
  simp [hull, Set.iUnion_subset_iff]

/-- The hull–kernel (Jacobson–Zariski) topology on `NoncommSpec A`: closed sets are
precisely `hull S` for `S ⊆ A`. -/
instance hullKernelTopology : TopologicalSpace (NoncommSpec A) :=
  TopologicalSpace.ofClosed (Set.range (hull (A := A)))
    ⟨Set.univ, hull_univ⟩
    (by
      intro F hF
      rw [Set.sInter_eq_iInter]
      choose f hf using fun i : F => hF i.prop
      refine ⟨⋃ i : F, f i, ?_⟩
      rw [hull_iUnion]
      congr 1
      ext i P
      simp [hf i])
    (by
      rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩
      exact ⟨prodSet s t, (hull_union_prodSet s t).symm⟩)

theorem isOpen_iff_hull_compl (U : Set (NoncommSpec A)) :
    IsOpen U ↔ ∃ S : Set A, Uᶜ = hull S := by
  simp only [@eq_comm _ Uᶜ]
  rfl

theorem isClosed_iff_exists_hull (Z : Set (NoncommSpec A)) :
    IsClosed Z ↔ ∃ S : Set A, Z = hull S := by
  rw [← isOpen_compl_iff, isOpen_iff_hull_compl, compl_compl]

theorem isClosed_iff_exists_twoSidedIdeal_hull (Z : Set (NoncommSpec A)) :
    IsClosed Z ↔ ∃ I : TwoSidedIdeal A, Z = hull (I : Set A) := by
  rw [isClosed_iff_exists_hull]
  exact ⟨fun ⟨S, hS⟩ => ⟨TwoSidedIdeal.span S, hS.trans (hull_span S).symm⟩,
    fun ⟨I, hI⟩ => ⟨(I : Set A), hI⟩⟩

theorem isClosed_hull (S : Set A) : IsClosed (hull S) :=
  (isClosed_iff_exists_hull (hull S)).mpr ⟨S, rfl⟩

theorem closure_eq_hull_ker (X : Set (NoncommSpec A)) :
    closure X = hull (ker X : Set A) := by
  rcases (isClosed_iff_exists_hull (closure X)).mp isClosed_closure with ⟨S, hS⟩
  apply subset_antisymm
  · exact (isClosed_hull _).closure_subset_iff.mpr ((subset_ker_iff_subset_hull _ _).mp subset_rfl)
  · have hXS : X ⊆ hull S := hS ▸ subset_closure
    have hSK : S ⊆ (ker X : Set A) := (subset_ker_iff_subset_hull S X).mpr hXS
    intro P hP
    have hsub : P ∈ hull S := fun y hy => hP (hSK hy)
    rw [← hS] at hsub
    exact hsub

theorem closure_singleton_eq (P : NoncommSpec A) :
    closure ({P} : Set (NoncommSpec A)) = hull (P.asIdeal : Set A) := by
  rw [closure_eq_hull_ker]
  ext Q
  simp only [mem_hull, SetLike.coe_subset_coe]
  constructor
  · intro h x hx
    exact h (mem_ker.mpr fun R hR => (Set.mem_singleton_iff.mp hR) ▸ hx)
  · intro h x hx
    exact h (mem_ker.mp hx P (Set.mem_singleton P))

theorem isClosed_singleton_iff_maximal (P : NoncommSpec A) :
    IsClosed ({P} : Set (NoncommSpec A)) ↔ Maximal (· ≠ (⊤ : TwoSidedIdeal A)) P.asIdeal := by
  rw [← closure_subset_iff_isClosed, closure_singleton_eq]
  constructor
  · intro H
    rcases exists_max_proper_twoSidedIdeal P.isPrime.ne_top with ⟨M, hPM, hmax⟩
    have hQP : (⟨M, isPrimeTwoSided_of_maximal hmax⟩ : NoncommSpec A) = P := H hPM
    have heq : M = P.asIdeal := congrArg NoncommSpec.asIdeal hQP
    exact heq ▸ hmax
  · intro hmax Q hPQ
    exact NoncommSpec.ext (hmax.eq_of_le Q.isPrime.ne_top hPQ).symm

instance : T0Space (NoncommSpec A) where
  t0 P Q h := by
    have hP : P ∈ closure ({Q} : Set (NoncommSpec A)) := by
      rw [mem_closure_iff_nhds]
      intro U hU
      rw [h] at hU
      exact ⟨Q, mem_of_mem_nhds hU, Set.mem_singleton Q⟩
    have hQ : Q ∈ closure ({P} : Set (NoncommSpec A)) := by
      rw [mem_closure_iff_nhds]
      intro U hU
      rw [← h] at hU
      exact ⟨P, mem_of_mem_nhds hU, Set.mem_singleton P⟩
    rw [closure_singleton_eq, mem_hull] at hP hQ
    exact NoncommSpec.ext (le_antisymm hQ hP)

/-- Every element in the two-sided ideal spanned by a union of sets lies in the span of a
finite subfamily. -/
private lemma exists_finset_mem_span_biUnion {ι : Type*} (S : ι → Set A) {x : A}
    (hx : x ∈ TwoSidedIdeal.span (⋃ i, S i)) :
    ∃ G : Finset ι, x ∈ TwoSidedIdeal.span (⋃ i ∈ G, S i) := by
  classical
  induction hx using TwoSidedIdeal.span_induction with
  | mem z hz =>
    rcases Set.mem_iUnion.mp hz with ⟨i, hi⟩
    refine ⟨{i}, TwoSidedIdeal.subset_span (Set.mem_biUnion (Finset.mem_singleton_self i) hi)⟩
  | zero =>
    exact ⟨∅, TwoSidedIdeal.zero_mem _⟩
  | add x₁ x₂ _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨G₁, h₁⟩
    rcases ih₂ with ⟨G₂, h₂⟩
    have hsub₁ : (⋃ i ∈ G₁, S i) ⊆ (⋃ i ∈ G₁ ∪ G₂, S i) := fun z hz => by
      rcases Set.mem_iUnion₂.mp hz with ⟨i, hi, hzi⟩
      exact Set.mem_biUnion (Finset.mem_union_left G₂ hi) hzi
    have hsub₂ : (⋃ i ∈ G₂, S i) ⊆ (⋃ i ∈ G₁ ∪ G₂, S i) := fun z hz => by
      rcases Set.mem_iUnion₂.mp hz with ⟨i, hi, hzi⟩
      exact Set.mem_biUnion (Finset.mem_union_right G₁ hi) hzi
    exact ⟨G₁ ∪ G₂, TwoSidedIdeal.add_mem _ (TwoSidedIdeal.span_mono hsub₁ h₁)
      (TwoSidedIdeal.span_mono hsub₂ h₂)⟩
  | neg x₁ _ ih =>
    rcases ih with ⟨G, hG⟩
    exact ⟨G, TwoSidedIdeal.neg_mem _ hG⟩
  | left_absorb c x₁ _ ih =>
    rcases ih with ⟨G, hG⟩
    exact ⟨G, TwoSidedIdeal.mul_mem_left _ c x₁ hG⟩
  | right_absorb c x₁ _ ih =>
    rcases ih with ⟨G, hG⟩
    exact ⟨G, TwoSidedIdeal.mul_mem_right _ x₁ c hG⟩

/-- **Quasi-compactness of `NoncommSpec A`** under the hull–kernel topology for any unital
noncommutative ring `A`. -/
instance : CompactSpace (NoncommSpec A) :=
  compactSpace_of_finite_subfamily_closed fun {ι} F hFc hFint => by
    choose S hS using fun i => (isClosed_iff_exists_hull (F i)).mp (hFc i)
    have hEmpty : hull (⋃ i, S i) = ∅ := by
      rw [hull_iUnion]
      calc ⋂ i, hull (S i) = ⋂ i, F i := by congr 1; ext i P; simp [hS i]
        _ = ∅ := hFint
    have h1 : (1 : A) ∈ TwoSidedIdeal.span (⋃ i, S i) :=
      (hull_eq_empty_iff_one_mem_span (⋃ i, S i)).mp hEmpty
    rcases exists_finset_mem_span_biUnion S h1 with ⟨G, hG⟩
    have hGempty : hull (⋃ i ∈ G, S i) = ∅ :=
      (hull_eq_empty_iff_one_mem_span _).mpr hG
    refine ⟨G, ?_⟩
    ext P
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
    intro hP
    have hPhull : P ∈ hull (⋃ i ∈ G, S i) := by
      intro x hx
      rcases Set.mem_iUnion₂.mp hx with ⟨i, hiG, hxi⟩
      have hPi : P ∈ hull (S i) := hS i ▸ hP i hiG
      exact hPi hxi
    rw [hGempty] at hPhull
    exact hPhull

end HullKernelSpace

section SurjectiveFunctoriality

variable {A B : Type*} [Ring A] [Ring B]

/-- Pullback of a prime two-sided ideal along a **surjective** noncommutative ring homomorphism
`f : A →+* B` remains a prime two-sided ideal of `A`. -/
theorem isPrimeTwoSided_comap_of_surjective (f : A →+* B) (hf : Function.Surjective f)
    {Q : TwoSidedIdeal B} (hQ : IsPrimeTwoSided Q) :
    IsPrimeTwoSided (Q.comap f) := by
  refine ⟨?_, fun a b hab => ?_⟩
  · intro htop
    have h1 : (1 : A) ∈ Q.comap f := htop ▸ TwoSidedIdeal.mem_top A
    rw [TwoSidedIdeal.mem_comap f, map_one] at h1
    exact hQ.ne_top ((TwoSidedIdeal.one_mem_iff Q).mp h1)
  · have hB : ∀ y : B, f a * y * f b ∈ Q := by
      intro y
      rcases hf y with ⟨r, rfl⟩
      have harb : a * r * b ∈ Q.comap f := hab r
      rw [TwoSidedIdeal.mem_comap f, map_mul, map_mul] at harb
      exact harb
    rcases hQ.mem_or_mem (f a) (f b) hB with ha | hb
    · exact Or.inl ((TwoSidedIdeal.mem_comap f).mpr ha)
    · exact Or.inr ((TwoSidedIdeal.mem_comap f).mpr hb)

/-- Induced spectral map `Spec(B) → Spec(A)` for any surjective noncommutative ring homomorphism. -/
def comapSurj (f : A →+* B) (hf : Function.Surjective f) :
    NoncommSpec B → NoncommSpec A :=
  fun Q => ⟨Q.asIdeal.comap f, isPrimeTwoSided_comap_of_surjective f hf Q.isPrime⟩

lemma preimage_hull_comapSurj (f : A →+* B) (hf : Function.Surjective f) (S : Set A) :
    comapSurj f hf ⁻¹' hull S = hull (f '' S) := by
  ext Q
  simp only [Set.mem_preimage, mem_hull, comapSurj, Set.image_subset_iff]
  constructor
  · intro h x hx
    exact (TwoSidedIdeal.mem_comap f).mp (h hx)
  · intro h x hx
    exact (TwoSidedIdeal.mem_comap f).mpr (h hx)

theorem continuous_comapSurj (f : A →+* B) (hf : Function.Surjective f) :
    Continuous (comapSurj f hf) := by
  rw [continuous_iff_isClosed]
  intro Z hZ
  rcases (isClosed_iff_exists_hull Z).mp hZ with ⟨S, rfl⟩
  rw [preimage_hull_comapSurj]
  exact isClosed_hull (f '' S)

private lemma mem_map_preimage_of_ker_subset (f : A →+* B) (hf : Function.Surjective f)
    {P : TwoSidedIdeal A} (hker : ∀ a : A, f a = 0 → a ∈ P)
    {z : B} (hz : z ∈ TwoSidedIdeal.map f P) :
    ∀ a : A, f a = z → a ∈ P := by
  induction hz using TwoSidedIdeal.span_induction with
  | mem w hw =>
    rcases hw with ⟨u, hu, rfl⟩
    intro a ha
    have hd : a - u ∈ P := hker (a - u) (by rw [map_sub, ha, sub_self])
    have hid : a = (a - u) + u := by abel
    rw [hid]
    exact P.add_mem hd hu
  | zero =>
    intro a ha
    exact hker a ha
  | add z₁ z₂ _ _ ih₁ ih₂ =>
    intro a ha
    rcases hf z₁ with ⟨a₁, rfl⟩
    rcases hf z₂ with ⟨a₂, rfl⟩
    have hd : a - (a₁ + a₂) ∈ P := hker _ (by rw [map_sub, map_add, ha, sub_self])
    have hid : a = (a - (a₁ + a₂)) + (a₁ + a₂) := by abel
    rw [hid]
    exact P.add_mem hd (P.add_mem (ih₁ a₁ rfl) (ih₂ a₂ rfl))
  | neg z₁ _ ih =>
    intro a ha
    rcases hf z₁ with ⟨a₁, rfl⟩
    have hd : a - (-a₁) ∈ P := hker _ (by rw [map_sub, map_neg, ha, sub_self])
    have hid : a = (a - (-a₁)) + (-a₁) := by abel
    rw [hid]
    exact P.add_mem hd (P.neg_mem (ih a₁ rfl))
  | left_absorb c z₁ _ ih =>
    intro a ha
    rcases hf c with ⟨c₀, rfl⟩
    rcases hf z₁ with ⟨a₁, rfl⟩
    have hd : a - c₀ * a₁ ∈ P := hker _ (by rw [map_sub, map_mul, ha, sub_self])
    have hid : a = (a - c₀ * a₁) + c₀ * a₁ := by abel
    rw [hid]
    exact P.add_mem hd (P.mul_mem_left c₀ a₁ (ih a₁ rfl))
  | right_absorb c z₁ _ ih =>
    intro a ha
    rcases hf c with ⟨c₀, rfl⟩
    rcases hf z₁ with ⟨a₁, rfl⟩
    have hd : a - a₁ * c₀ ∈ P := hker _ (by rw [map_sub, map_mul, ha, sub_self])
    have hid : a = (a - a₁ * c₀) + a₁ * c₀ := by abel
    rw [hid]
    exact P.add_mem hd (P.mul_mem_right a₁ c₀ (ih a₁ rfl))

theorem image_hull_comapSurj (f : A →+* B) (hf : Function.Surjective f) (T : Set B) :
    comapSurj f hf '' hull T = hull (f ⁻¹' T ∪ {a : A | f a = 0}) := by
  ext P
  constructor
  · rintro ⟨Q, hQ, rfl⟩ x (hxT | hx0)
    · exact (TwoSidedIdeal.mem_comap f).mpr (hQ hxT)
    · dsimp only [comapSurj]
      rw [SetLike.mem_coe, TwoSidedIdeal.mem_comap f, hx0]
      exact Q.asIdeal.zero_mem
  · intro hP
    let Q₀ : TwoSidedIdeal B := TwoSidedIdeal.map f P.asIdeal
    have hP_ker : ∀ a : A, f a = 0 → a ∈ P.asIdeal := fun a ha => hP (Or.inr ha)
    have hQ₀_comap : Q₀.comap f = P.asIdeal := by
      apply le_antisymm
      · intro x hx
        exact mem_map_preimage_of_ker_subset f hf hP_ker
          ((TwoSidedIdeal.mem_comap f).mp hx) x rfl
      · intro x hx
        rw [TwoSidedIdeal.mem_comap f]
        exact TwoSidedIdeal.subset_span ⟨x, hx, rfl⟩
    have hQ₀_ne : Q₀ ≠ ⊤ := by
      intro htop
      have h1 : (1 : B) ∈ Q₀ := htop ▸ TwoSidedIdeal.mem_top B
      have h1P : (1 : A) ∈ P.asIdeal := by
        rw [← hQ₀_comap, TwoSidedIdeal.mem_comap f, map_one]
        exact h1
      exact P.isPrime.ne_top ((TwoSidedIdeal.one_mem_iff P.asIdeal).mp h1P)
    have hQ₀_prime : IsPrimeTwoSided Q₀ := by
      refine ⟨hQ₀_ne, fun b₁ b₂ hb => ?_⟩
      rcases hf b₁ with ⟨a₁, rfl⟩
      rcases hf b₂ with ⟨a₂, rfl⟩
      have ha : ∀ r : A, a₁ * r * a₂ ∈ P.asIdeal := by
        intro r
        rw [← hQ₀_comap, TwoSidedIdeal.mem_comap f, map_mul, map_mul]
        exact hb (f r)
      rcases P.isPrime.mem_or_mem a₁ a₂ ha with h₁ | h₂
      · exact Or.inl (TwoSidedIdeal.subset_span ⟨a₁, h₁, rfl⟩)
      · exact Or.inr (TwoSidedIdeal.subset_span ⟨a₂, h₂, rfl⟩)
    refine ⟨⟨Q₀, hQ₀_prime⟩, ?_, ?_⟩
    · intro y hyT
      rcases hf y with ⟨x, rfl⟩
      exact TwoSidedIdeal.subset_span ⟨x, hP (Or.inl hyT), rfl⟩
    · exact NoncommSpec.ext hQ₀_comap

theorem isClosedMap_comapSurj (f : A →+* B) (hf : Function.Surjective f) :
    IsClosedMap (comapSurj f hf) := by
  intro Z hZ
  rcases (isClosed_iff_exists_hull Z).mp hZ with ⟨T, rfl⟩
  rw [image_hull_comapSurj]
  exact isClosed_hull _

end SurjectiveFunctoriality

end InfoGeometry.Topology.NoncommHullKernel
