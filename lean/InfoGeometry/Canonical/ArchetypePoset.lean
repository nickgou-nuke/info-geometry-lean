/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Order.Bounds.Basic
import Mathlib.Order.Fin.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Tactic
import InfoGeometry.Canonical.EquivariantSpectralJetBundleChernWeil

/-!
# Archetype Poset

Finite poset of spectral archetypes `Fin (k + 1)`, antitone Artinian annihilator ideal
embeddings, degeneracy strata wiring, and filtered colimit cocone over `ℕ`.
-/

set_option autoImplicit false

namespace InfoGeometry.Canonical.ArchetypePoset

open Polynomial Matrix InfoGeometry.Canonical

noncomputable section

/-! ## 1. The Poset of Mathematical Archetypes & Antitone Ideal Embedding -/

section CoreArchetypePoset

/-- **The Poset of Mathematical Archetypes (`Fin (k + 1)`):**
Ordered by observable scheme length `r ≤ k`:
- `r = 0`: Annihilated / topological vacuum (`W = 0`, `𝕜[X]/(1) = 0`)
- `r = 1`: Reduced point / semisimple index (`W ≠ 0, W N = 0`, `𝕜[X]/(X) ≅ 𝕜`)
- `r = 2`: First nilpotent thickening / BKM tangent jet (`W N ≠ 0, W N² = 0`, `𝕜[X]/(X²)`)
- `r = 3`: Triple point / 2-simplex triangle holonomy (`W N² ≠ 0, W N³ = 0`, `𝕜[X]/(X³)`)
- `r = k`: Maximal Drazin radical realization (`𝕜[X]/(X^k)`). -/
abbrev SpectralArchetype (k : ℕ) := Fin (k + 1)

/-- Canonical naming classifier for the low-order mathematical archetypes. -/
inductive ArchetypeClass
  | TopologicalVacuum      -- `r = 0`: pure index / zero curvature seed
  | ReducedSemisimple      -- `r = 1`: ordinary eigenvalue / reduced scheme
  | TangentFirstJet        -- `r = 2`: dual numbers `𝕜[ε]/(ε²)`, linear response
  | CurvatureTriplePoint   -- `r = 3`: triple point `𝕜[ε]/(ε³)`, 3-tensor holonomy
  | HigherNilpotentJet     -- `r ≥ 4`: higher-order Drazin–Bernoulli–Todd jet
  deriving DecidableEq, Repr

def classifyArchetype {k : ℕ} (r : SpectralArchetype k) : ArchetypeClass :=
  match (r : ℕ) with
  | 0 => .TopologicalVacuum
  | 1 => .ReducedSemisimple
  | 2 => .TangentFirstJet
  | 3 => .CurvatureTriplePoint
  | _ => .HigherNilpotentJet

variable (𝕜 : Type*) [CommRing 𝕜]

/-- **Artinian Annihilator Ideal Map `r ↦ (X^r)`:**
Maps an observable archetype `r : Fin (k + 1)` to its scheme-theoretic annihilator ideal
`Ideal.span {X ^ (r : ℕ)}` in `𝕜[X]`. -/
def archetypeAnnihilator {k : ℕ} (r : SpectralArchetype k) : Ideal 𝕜[X] :=
  Ideal.span {(X : 𝕜[X]) ^ (r : ℕ)}

/-- **Antitone Poset Embedding into `Ideal 𝕜[X]`:**
Coarse-graining (`r₁ ≤ r₂`, passing from fine observable length `r₂` to coarse length `r₁`)
enlarges the annihilator ideal: `(X^{r₂}) ≤ (X^{r₁})`. -/
theorem archetypeAnnihilator_anti {k : ℕ} {r₁ r₂ : SpectralArchetype k} (h : r₁ ≤ r₂) :
    archetypeAnnihilator 𝕜 r₂ ≤ archetypeAnnihilator 𝕜 r₁ := by
  unfold archetypeAnnihilator
  rw [Ideal.span_singleton_le_span_singleton]
  exact pow_dvd_pow X h

/-- **Strict Order-Embedding over Nontrivial Commutative Rings:**
Distinct observable scheme lengths `r₁ < r₂` define strictly distinct annihilator ideals
`(X^{r₂}) < (X^{r₁})`. -/
theorem archetypeAnnihilator_strictAnti [Nontrivial 𝕜] {k : ℕ}
    {r₁ r₂ : SpectralArchetype k} (h : r₁ < r₂) :
    archetypeAnnihilator 𝕜 r₂ < archetypeAnnihilator 𝕜 r₁ := by
  refine lt_of_le_of_ne (archetypeAnnihilator_anti 𝕜 (le_of_lt h)) ?_
  intro heq
  have hdvd : (X : 𝕜[X]) ^ (r₂ : ℕ) ∣ (X : 𝕜[X]) ^ (r₁ : ℕ) := by
    rw [← Ideal.span_singleton_le_span_singleton]
    exact heq.symm.le
  rcases hdvd with ⟨q, hq⟩
  have hcoeff := congrArg (fun p : 𝕜[X] => p.coeff (r₁ : ℕ)) hq
  rw [Polynomial.coeff_X_pow_self, Polynomial.coeff_X_pow_mul'] at hcoeff
  have hnotle : ¬((r₂ : ℕ) ≤ (r₁ : ℕ)) := not_le_of_gt h
  simp only [hnotle, ↓reduceIte] at hcoeff
  exact one_ne_zero hcoeff

/-- Meet `r₁ ⊓ r₂` maps to ideal join `(X^{r₁}) ⊔ (X^{r₂})`. -/
theorem archetypeAnnihilator_inf {k : ℕ} (r₁ r₂ : SpectralArchetype k) :
    archetypeAnnihilator 𝕜 (r₁ ⊓ r₂) =
      archetypeAnnihilator 𝕜 r₁ ⊔ archetypeAnnihilator 𝕜 r₂ := by
  apply le_antisymm
  · rcases le_total r₁ r₂ with h | h
    · rw [inf_of_le_left h]; exact le_sup_left
    · rw [inf_of_le_right h]; exact le_sup_right
  · exact sup_le (archetypeAnnihilator_anti 𝕜 inf_le_left)
      (archetypeAnnihilator_anti 𝕜 inf_le_right)

/-- Join `r₁ ⊔ r₂` maps to ideal meet `(X^{r₁}) ⊓ (X^{r₂})`. -/
theorem archetypeAnnihilator_sup {k : ℕ} (r₁ r₂ : SpectralArchetype k) :
    archetypeAnnihilator 𝕜 (r₁ ⊔ r₂) =
      archetypeAnnihilator 𝕜 r₁ ⊓ archetypeAnnihilator 𝕜 r₂ := by
  apply le_antisymm
  · exact le_inf (archetypeAnnihilator_anti 𝕜 le_sup_left)
      (archetypeAnnihilator_anti 𝕜 le_sup_right)
  · rcases le_total r₁ r₂ with h | h
    · rw [sup_of_le_right h]; exact inf_le_right
    · rw [sup_of_le_left h]; exact inf_le_left

/-- **Observable Rank Assignment from Operator Seed `(W, N)` (`N^k = 0`):**
Assigns the exact minimal archetype `r ∈ Fin (k + 1)` with `W * N^r = 0`. -/
def observableArchetype {n : Type*} [Fintype n] [DecidableEq n]
    (W N : Matrix n n 𝕜) (k : ℕ) (hNk : N ^ k = 0) : SpectralArchetype k := by
  classical
  have hex : ∃ j : ℕ, j ≤ k ∧ W * N ^ j = 0 := ⟨k, le_rfl, by rw [hNk, Matrix.mul_zero]⟩
  exact ⟨Nat.find hex, Nat.lt_succ_of_le (Nat.find_spec hex).1⟩

theorem observableArchetype_spec {n : Type*} [Fintype n] [DecidableEq n]
    (W N : Matrix n n 𝕜) (k : ℕ) (hNk : N ^ k = 0) :
    W * N ^ (observableArchetype 𝕜 W N k hNk : ℕ) = 0 ∧
    ∀ j < (observableArchetype 𝕜 W N k hNk : ℕ), W * N ^ j ≠ 0 := by
  classical
  have hex : ∃ j : ℕ, j ≤ k ∧ W * N ^ j = 0 := ⟨k, le_rfl, by rw [hNk, Matrix.mul_zero]⟩
  have hval : (observableArchetype 𝕜 W N k hNk : ℕ) = Nat.find hex := by
    unfold observableArchetype
    rfl
  refine ⟨?_, ?_⟩
  · rw [hval]; exact (Nat.find_spec hex).2
  · intro j hj hzero
    rw [hval] at hj
    have hle : j ≤ k := le_trans (le_of_lt hj) (Nat.find_spec hex).1
    exact Nat.find_min hex hj ⟨hle, hzero⟩

/-- **Coarse-Graining Monotonicity on the Archetype Poset:**
Post-composing a seed `W` with any commuting linear coarse-graining filter `π`
descends in the archetype poset: `observableArchetype (π W) N ≤ observableArchetype W N`. -/
theorem coarse_grain_archetype_le {n : Type*} [Fintype n] [DecidableEq n]
    (π : Matrix n n 𝕜 →ₗ[𝕜] Matrix n n 𝕜)
    (W N : Matrix n n 𝕜) (k : ℕ) (hNk : N ^ k = 0)
    (hcomm : ∀ j : ℕ, π (W * N ^ j) = π W * N ^ j) :
    observableArchetype 𝕜 (π W) N k hNk ≤ observableArchetype 𝕜 W N k hNk := by
  classical
  have hex_coarse : ∃ j : ℕ, j ≤ k ∧ π W * N ^ j = 0 := ⟨k, le_rfl, by rw [hNk, Matrix.mul_zero]⟩
  change (observableArchetype 𝕜 (π W) N k hNk : ℕ) ≤ (observableArchetype 𝕜 W N k hNk : ℕ)
  have hval : (observableArchetype 𝕜 (π W) N k hNk : ℕ) = Nat.find hex_coarse := by
    unfold observableArchetype
    rfl
  rw [hval]
  apply Nat.find_min'
  obtain ⟨hW0, _⟩ := observableArchetype_spec 𝕜 W N k hNk
  refine ⟨Nat.le_of_lt_succ (observableArchetype 𝕜 W N k hNk).2, ?_⟩
  rw [← hcomm, hW0, map_zero]

end CoreArchetypePoset

/-! ## 2. Wiring into `SpectralJetFamily` Degeneracy Strata -/

section SpectralJetFamilyWiring

variable {M 𝕜 n : Type*} [CommRing 𝕜] [Fintype n] [DecidableEq n]

/-- Degeneracy stratum `Σ_r` indexed directly by `r : SpectralArchetype F.k`. -/
def archetypeStratum (F : SpectralJetFamily M 𝕜 n) (r : SpectralArchetype F.k) : Set M :=
  F.degeneracyStratum (r : ℕ)

theorem archetypeStratum_mono (F : SpectralJetFamily M 𝕜 n)
    {r₁ r₂ : SpectralArchetype F.k} (h : r₁ ≤ r₂) :
    archetypeStratum F r₁ ⊆ archetypeStratum F r₂ :=
  F.degeneracyStratum_mono h

theorem archetypeStratum_top (F : SpectralJetFamily M 𝕜 n) :
    archetypeStratum F (Fin.last F.k) = Set.univ :=
  F.degeneracyStratum_top

/-- Constant-length stratum `U_r = Σ_r \ Σ_{r-1}` indexed by `r : SpectralArchetype F.k`. -/
def archetypeConstantStratum (F : SpectralJetFamily M 𝕜 n) (r : SpectralArchetype F.k) : Set M :=
  F.constantLengthStratum (r : ℕ)

theorem archetypeConstantStratum_disjoint (F : SpectralJetFamily M 𝕜 n)
    {r₁ r₂ : SpectralArchetype F.k} (h : r₁ < r₂) :
    Disjoint (archetypeConstantStratum F r₁) (archetypeConstantStratum F r₂) :=
  F.constantLengthStratum_disjoint h

/-- Pointwise archetype assignment `x ↦ r(x) : SpectralArchetype F.k`. -/
def familyArchetypeAt (F : SpectralJetFamily M 𝕜 n) (x : M) : SpectralArchetype F.k :=
  observableArchetype 𝕜 (F.W x) (F.N x) F.k (F.uniform_nilpotent x)

/-- Membership in `Σ_r` holds iff the pointwise archetype satisfies `r(x) ≤ r`. -/
theorem mem_archetypeStratum_iff_le (F : SpectralJetFamily M 𝕜 n)
    (r : SpectralArchetype F.k) (x : M) :
    x ∈ archetypeStratum F r ↔ familyArchetypeAt F x ≤ r := by
  classical
  constructor
  · intro hx
    have hex : ∃ j : ℕ, j ≤ F.k ∧ F.W x * (F.N x) ^ j = 0 :=
      ⟨F.k, le_rfl, by rw [F.uniform_nilpotent x, Matrix.mul_zero]⟩
    change (observableArchetype 𝕜 (F.W x) (F.N x) F.k (F.uniform_nilpotent x) : ℕ) ≤ (r : ℕ)
    have hval : (observableArchetype 𝕜 (F.W x) (F.N x) F.k (F.uniform_nilpotent x) : ℕ) =
        Nat.find hex := by
      unfold observableArchetype
      rfl
    rw [hval]
    exact Nat.find_min' hex ⟨Nat.le_of_lt_succ r.2, hx⟩
  · intro hle
    obtain ⟨hzero, _⟩ := observableArchetype_spec 𝕜 (F.W x) (F.N x) F.k (F.uniform_nilpotent x)
    exact F.degeneracyStratum_mono hle hzero

/-- For `r > 0`, membership in `U_r = Σ_r \ Σ_{r-1}` holds iff `r(x) = r`. -/
theorem mem_archetypeConstantStratum_iff_eq (F : SpectralJetFamily M 𝕜 n)
    {r : SpectralArchetype F.k} (hr : 0 < (r : ℕ)) (x : M) :
    x ∈ archetypeConstantStratum F r ↔ familyArchetypeAt F x = r := by
  unfold archetypeConstantStratum SpectralJetFamily.constantLengthStratum
  simp only [Set.mem_sdiff]
  have hsub : (r : ℕ) - 1 < (r : ℕ) := Nat.sub_lt hr zero_lt_one
  let rprev : SpectralArchetype F.k := ⟨(r : ℕ) - 1, lt_trans hsub r.2⟩
  constructor
  · rintro ⟨hin, hout⟩
    have hle : (familyArchetypeAt F x : ℕ) ≤ (r : ℕ) :=
      (mem_archetypeStratum_iff_le F r x).mp hin
    have hnotle : ¬((familyArchetypeAt F x : ℕ) ≤ (r : ℕ) - 1) := by
      intro hlt
      apply hout
      exact (mem_archetypeStratum_iff_le F rprev x).mpr hlt
    exact Fin.ext (by omega)
  · intro heq
    refine ⟨?_, ?_⟩
    · exact (mem_archetypeStratum_iff_le F r x).mpr (le_of_eq heq)
    · intro hprev
      have hle : familyArchetypeAt F x ≤ rprev := (mem_archetypeStratum_iff_le F rprev x).mp hprev
      rw [heq] at hle
      exact absurd (show (r : ℕ) ≤ (r : ℕ) - 1 from hle) (not_le_of_gt hsub)

/-- Concrete wall-crossing witness at `t = 0`: archetype drops to `1` (`ReducedSemisimple`). -/
theorem witnessJetFamily_archetype_zero :
    (familyArchetypeAt witnessJetFamily 0 : ℕ) = 1 ∧
    classifyArchetype (familyArchetypeAt witnessJetFamily 0) = .ReducedSemisimple := by
  have heq :
      familyArchetypeAt witnessJetFamily 0 =
        (⟨1, by decide⟩ : SpectralArchetype witnessJetFamily.k) :=
    (mem_archetypeConstantStratum_iff_eq witnessJetFamily (by decide) 0).mp
      witnessJetFamily_at_zero_len1
  rw [heq]
  exact ⟨rfl, rfl⟩

/-- Concrete wall-crossing witness for `t ≠ 0`: archetype is `3` (`CurvatureTriplePoint`). -/
theorem witnessJetFamily_archetype_nonzero (t : ℝ) (ht : t ≠ 0) :
    (familyArchetypeAt witnessJetFamily t : ℕ) = 3 ∧
    classifyArchetype (familyArchetypeAt witnessJetFamily t) = .CurvatureTriplePoint := by
  have heq :
      familyArchetypeAt witnessJetFamily t =
        (⟨3, by decide⟩ : SpectralArchetype witnessJetFamily.k) :=
    (mem_archetypeConstantStratum_iff_eq witnessJetFamily (by decide) t).mp
      (witnessJetFamily_nonzero_len3 t ht)
  rw [heq]
  exact ⟨rfl, rfl⟩

end SpectralJetFamilyWiring

/-! ## 3. Filtered Colimit Tower Over `ℕ` Along Cantor Depth -/

section FilteredArchetypeTower

/-- Step order-embedding `SpectralArchetype k ↪o SpectralArchetype (k + 1)` via `Fin.castSucc`. -/
def archetypeStepEmbed (k : ℕ) : SpectralArchetype k ↪o SpectralArchetype (k + 1) where
  toFun := Fin.castSucc
  inj' := Fin.castSucc_injective (k + 1)
  map_rel_iff' := by intro a b; rfl

/-- Transition order-embedding `SpectralArchetype k ↪o SpectralArchetype m` for `k ≤ m`. -/
def archetypeTowerEmbed {k m : ℕ} (h : k ≤ m) :
    SpectralArchetype k ↪o SpectralArchetype m where
  toFun := Fin.castLE (Nat.succ_le_succ h)
  inj' := Fin.castLE_injective (Nat.succ_le_succ h)
  map_rel_iff' := by intro a b; rfl

/-- Alias for `archetypeTowerEmbed`. -/
def archetypeEmbedOfLe {k m : ℕ} (h : k ≤ m) :
    SpectralArchetype k ↪o SpectralArchetype m :=
  archetypeTowerEmbed h

/-- Canonical cocone embedding `SpectralArchetype k ↪o ℕ` into the filtered depth index `ℕ`. -/
def archetypeToNat (k : ℕ) : SpectralArchetype k ↪o ℕ where
  toFun := Fin.val
  inj' := Fin.val_injective
  map_rel_iff' := by intro a b; rfl

theorem archetypeToNat_comp_towerEmbed {k m : ℕ} (h : k ≤ m) (r : SpectralArchetype k) :
    archetypeToNat m (archetypeTowerEmbed h r) = archetypeToNat k r := rfl

theorem archetypeTowerEmbed_classify {k m : ℕ} (h : k ≤ m) (r : SpectralArchetype k) :
    classifyArchetype (archetypeTowerEmbed h r) = classifyArchetype r := rfl

theorem classifyArchetype_stepEmbed (k : ℕ) (r : SpectralArchetype k) :
    classifyArchetype (archetypeStepEmbed k r) = classifyArchetype r :=
  archetypeTowerEmbed_classify (Nat.le_succ k) r

variable (𝕜 : Type*) [CommRing 𝕜]

theorem archetypeTowerEmbed_annihilator {k m : ℕ} (h : k ≤ m) (r : SpectralArchetype k) :
    archetypeAnnihilator 𝕜 (archetypeTowerEmbed h r) = archetypeAnnihilator 𝕜 r := rfl

theorem archetypeAnnihilator_stepEmbed (k : ℕ) (r : SpectralArchetype k) :
    archetypeAnnihilator 𝕜 (archetypeStepEmbed k r) = archetypeAnnihilator 𝕜 r :=
  archetypeTowerEmbed_annihilator 𝕜 (Nat.le_succ k) r

/-- Filtered-limit annihilator ideal map `n ↦ (X^n)` on all of `ℕ`. -/
def archetypeLimitAnnihilator (n : ℕ) : Ideal 𝕜[X] :=
  Ideal.span {(X : 𝕜[X]) ^ n}

theorem archetypeLimitAnnihilator_comp_toNat {k : ℕ} (r : SpectralArchetype k) :
    archetypeLimitAnnihilator 𝕜 (archetypeToNat k r) = archetypeAnnihilator 𝕜 r := rfl

theorem archetypeLimitAnnihilator_anti {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) :
    archetypeLimitAnnihilator 𝕜 n₂ ≤ archetypeLimitAnnihilator 𝕜 n₁ := by
  unfold archetypeLimitAnnihilator
  rw [Ideal.span_singleton_le_span_singleton]
  exact pow_dvd_pow X h

theorem archetypeLimitAnnihilator_strictAnti [Nontrivial 𝕜] {n₁ n₂ : ℕ} (h : n₁ < n₂) :
    archetypeLimitAnnihilator 𝕜 n₂ < archetypeLimitAnnihilator 𝕜 n₁ := by
  refine lt_of_le_of_ne (archetypeLimitAnnihilator_anti 𝕜 (le_of_lt h)) ?_
  intro heq
  have hdvd : (X : 𝕜[X]) ^ n₂ ∣ (X : 𝕜[X]) ^ n₁ := by
    rw [← Ideal.span_singleton_le_span_singleton]
    exact heq.symm.le
  rcases hdvd with ⟨q, hq⟩
  have hcoeff := congrArg (fun p : 𝕜[X] => p.coeff n₁) hq
  rw [Polynomial.coeff_X_pow_self, Polynomial.coeff_X_pow_mul'] at hcoeff
  have hnotle : ¬(n₂ ≤ n₁) := not_le_of_gt h
  simp only [hnotle, ↓reduceIte] at hcoeff
  exact one_ne_zero hcoeff

end FilteredArchetypeTower

/-! ## 4. Filtered Colimit Cocone Universal Property & Krull Intersection Collapse -/

section ArchetypeCoconeAndFormalSeriesColimit

/-- **Compatible Cocone Over the Archetype Tower:**
A target type `P` equipped with stagewise maps `ι k : SpectralArchetype k → P`
commuting with `archetypeStepEmbed k`. -/
structure ArchetypeCocone (P : Type*) where
  ι : ∀ k : ℕ, SpectralArchetype k → P
  compat : ∀ (k : ℕ) (r : SpectralArchetype k), ι (k + 1) (archetypeStepEmbed k r) = ι k r

/-- Constructive `Inhabited` witness for `ArchetypeCocone ℕ` (Trap T17). -/
instance : Inhabited (ArchetypeCocone ℕ) :=
  ⟨{ ι := fun _ r => (r : ℕ), compat := fun _ _ => rfl }⟩

namespace ArchetypeCocone

variable {P : Type*} (C : ArchetypeCocone P)

/-- Stepwise compatibility upgrades inductively to arbitrary `k ≤ m`. -/
theorem compat_of_le : ∀ {k m : ℕ} (h : k ≤ m) (r : SpectralArchetype k),
    C.ι m (archetypeTowerEmbed h r) = C.ι k r
  | k, m, h, r => by
    induction h with
    | refl => rfl
    | @step m' hm' ih =>
      have hcomp :
          archetypeTowerEmbed (Nat.le_succ_of_le hm') r =
            archetypeStepEmbed m' (archetypeTowerEmbed hm' r) := rfl
      rw [hcomp, C.compat m', ih]

/-- **Universal Mediator `ℕ → P` from the Filtered Colimit `ℕ`.** -/
def desc (n : ℕ) : P :=
  C.ι n ⟨n, Nat.lt_succ_self n⟩

/-- Factorization law: `C.desc (archetypeToNat k r) = C.ι k r`. -/
theorem desc_fac (k : ℕ) (r : SpectralArchetype k) :
    C.desc (archetypeToNat k r) = C.ι k r := by
  unfold desc archetypeToNat
  change C.ι (r : ℕ) ⟨(r : ℕ), Nat.lt_succ_self (r : ℕ)⟩ = C.ι k r
  have hle : (r : ℕ) ≤ k := Nat.le_of_lt_succ r.2
  have heq_fin :
      archetypeTowerEmbed hle ⟨(r : ℕ), Nat.lt_succ_self (r : ℕ)⟩ = r := by
    ext; rfl
  calc
    C.ι (r : ℕ) ⟨(r : ℕ), Nat.lt_succ_self (r : ℕ)⟩
        = C.ι k (archetypeTowerEmbed hle ⟨(r : ℕ), Nat.lt_succ_self (r : ℕ)⟩) :=
            (C.compat_of_le hle _).symm
    _ = C.ι k r := by rw [heq_fin]

/-- Uniqueness of the mediating map from `ℕ`. -/
theorem desc_unique (g : ℕ → P)
    (hg : ∀ (k : ℕ) (r : SpectralArchetype k), g (archetypeToNat k r) = C.ι k r) :
    g = C.desc := by
  funext n
  have h := hg n ⟨n, Nat.lt_succ_self n⟩
  simpa [archetypeToNat, desc] using h

/-- Order-preserving upgrade `ℕ →o P` for stagewise monotone cocones. -/
def descOrderHom [Preorder P]
    (hmono : ∀ k : ℕ, Monotone (C.ι k)) : ℕ →o P where
  toFun := C.desc
  monotone' a b hab := by
    let ra : SpectralArchetype b := ⟨a, Nat.lt_succ_of_le hab⟩
    let rb : SpectralArchetype b := ⟨b, Nat.lt_succ_self b⟩
    change C.desc (archetypeToNat b ra) ≤ C.desc (archetypeToNat b rb)
    rw [C.desc_fac b ra, C.desc_fac b rb]
    exact hmono b hab

end ArchetypeCocone

variable (𝕜 : Type*) [CommRing 𝕜]

/-- **Artinian Annihilator Cocone into `OrderDual (Ideal 𝕜[X])`.** -/
def annihilatorIdealCocone : ArchetypeCocone (OrderDual (Ideal 𝕜[X])) where
  ι _ r := OrderDual.toDual (archetypeAnnihilator 𝕜 r)
  compat k r := by
    exact congrArg OrderDual.toDual (archetypeTowerEmbed_annihilator 𝕜 (Nat.le_succ k) r)

theorem annihilatorIdealCocone_mono (k : ℕ) :
    Monotone ((annihilatorIdealCocone 𝕜).ι k) := by
  intro r₁ r₂ h
  exact archetypeAnnihilator_anti 𝕜 h

/-- **Universal Filtered Colimit Map `ℕ →o (Ideal 𝕜[X])ᵒᵖ`.** -/
def annihilatorLimitMap : ℕ →o OrderDual (Ideal 𝕜[X]) :=
  (annihilatorIdealCocone 𝕜).descOrderHom (annihilatorIdealCocone_mono 𝕜)

@[simp]
theorem annihilatorLimitMap_apply (n : ℕ) :
    OrderDual.ofDual (annihilatorLimitMap 𝕜 n) = Ideal.span {(X : 𝕜[X]) ^ n} :=
  rfl

/-- **Krull / Formal Power-Series Intersection Collapse (`⋂_{n ∈ ℕ} (X^n) = (0)`):**
Holds over any commutative ring `𝕜` (without requiring `NoZeroDivisors 𝕜`). -/
theorem iInf_archetypeAnnihilator_eq_bot :
    (⨅ n : ℕ, OrderDual.ofDual (annihilatorLimitMap 𝕜 n)) = (⊥ : Ideal 𝕜[X]) := by
  rw [eq_bot_iff]
  intro p hp
  rw [Ideal.mem_iInf] at hp
  have hmem := hp (p.natDegree + 1)
  rw [annihilatorLimitMap_apply, Ideal.mem_span_singleton] at hmem
  rcases hmem with ⟨q, hq⟩
  rw [Ideal.mem_bot]
  ext m
  by_cases hm : m ≤ p.natDegree
  · rw [hq, Polynomial.coeff_X_pow_mul']
    have hnot : ¬(p.natDegree + 1 ≤ m) := by omega
    simp [hnot]
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

/-- **Dual Colimit Formulation in `(Ideal 𝕜[X])ᵒᵖ`:** `⨆ n, annihilatorLimitMap 𝕜 n = ⊤`. -/
theorem iSup_annihilatorLimitMap_eq_top :
    (⨆ n : ℕ, annihilatorLimitMap 𝕜 n) = (⊤ : OrderDual (Ideal 𝕜[X])) := by
  refine le_antisymm le_top ?_
  change OrderDual.ofDual (⨆ n : ℕ, annihilatorLimitMap 𝕜 n) ≤ (⊥ : Ideal 𝕜[X])
  rw [← iInf_archetypeAnnihilator_eq_bot 𝕜]
  exact le_iInf fun n => le_iSup (annihilatorLimitMap 𝕜) n

/-- Non-commutativity witness on `Matrix (Fin 2) (Fin 2) ℝ` (Trap T16). -/
theorem archetypePoset_matrix2_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A := by
  refine ⟨!![0, 1; 0, 0], !![1, 0; 0, 0], ?_⟩
  intro h
  have h01 := congr_fun (congr_fun h 0) 1
  norm_num [Matrix.mul_apply, Fin.sum_univ_two] at h01

end ArchetypeCoconeAndFormalSeriesColimit

end

end InfoGeometry.Canonical.ArchetypePoset
