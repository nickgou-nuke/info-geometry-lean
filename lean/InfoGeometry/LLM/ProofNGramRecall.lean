/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.LLM.ProofNGramSmoothing
import InfoGeometry.LLM.ProofNGramTraffic
import InfoGeometry.Routing.ProofNGram
import InfoGeometry.Spectrometry.TableBalancing
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Empirical Proof N-Gram Recall, Marginalization, and Bounded Geometric Scoring

Connects finite tactic-history observations in `InfoGeometry.Routing.ProofNGram`,
joint traffic in `InfoGeometry.LLM.ProofNGramTraffic`, and smoothed / Sinkhorn-scaled
tables in `InfoGeometry.LLM.ProofNGramSmoothing` to conditional expectation,
weighted hierarchical backoff, exact recall optimality, and bounded tie-breaking.

All results are established constructively over finite observation sets without `sorry`,
`admit`, `native_decide`, or non-foundational axioms.
-/

namespace InfoGeometry.LLM.ProofNGramRecall

open scoped BigOperators
open InfoGeometry.Routing.ProofNGram
open InfoGeometry.LLM.CausalNGramMemory
open InfoGeometry.LLM.ProofNGramTraffic
open InfoGeometry.LLM.ProofNGramSmoothing
open InfoGeometry.Spectrometry.TableBalancing

section FiniteEmpirical

variable {X B E D : Type*} [Fintype X] [DecidableEq B] [DecidableEq E] [DecidableEq D]

/-- The finite fiber of observations addressing bucket `b`. -/
def fiber (a : X → B) (b : B) : Finset X :=
  Finset.univ.filter (fun x => a x = b)

/-- Number of observations addressing bucket `b`. -/
def fiberCount (a : X → B) (b : B) : ℕ :=
  (fiber a b).card

/-- Empirical `(b, e)` coincidence count over finite observation space `X`. -/
def empiricalCount (a : X → B) (f : X → E) (b : B) (e : E) : ℕ :=
  frequency (fiber a b) f e

/-- Frozen fiber-average conditional expectation of an observable `φ : X → ℝ`. -/
noncomputable def frozenAvg (a : X → B) (φ : X → ℝ) (x : X) : ℝ :=
  (∑ y ∈ fiber a (a x), φ y) / (fiberCount a (a x) : ℝ)

/-- Empirical conditional frequency `P(e | b) = C_{be} / n_b` (0 when fiber is empty). -/
noncomputable def empiricalCond (a : X → B) (f : X → E) (b : B) (e : E) : ℝ :=
  (empiricalCount a f b e : ℝ) / (fiberCount a b : ℝ)

/-- Indicator of taking action `e` at an observation. -/
noncomputable def actionIndicator (f : X → E) (e : E) (x : X) : ℝ :=
  if f x = e then 1 else 0

/-- Total empirical observation hits recovered by shortlist `S` at bucket `b`. -/
def hits (a : X → B) (f : X → E) (b : B) (S : Finset E) : ℕ :=
  ∑ i ∈ S, empiricalCount a f b i

@[simp]
theorem mem_fiber {a : X → B} {b : B} {x : X} :
    x ∈ fiber a b ↔ a x = b := by
  simp [fiber]

theorem self_mem_fiber (a : X → B) (x : X) :
    x ∈ fiber a (a x) := by
  simp [fiber]

theorem fiberCount_pos_of_mem {a : X → B} (x : X) :
    0 < fiberCount a (a x) :=
  Finset.card_pos.mpr ⟨x, self_mem_fiber a x⟩

theorem empiricalCount_le_fiberCount (a : X → B) (f : X → E) (b : B) (e : E) :
    empiricalCount a f b e ≤ fiberCount a b := by
  unfold empiricalCount frequency fiberCount
  exact Finset.card_filter_le (fiber a b) (fun x => f x = e)

theorem fiberCount_eq_sum_empiricalCount [Fintype E]
    (a : X → B) (f : X → E) (b : B) :
    fiberCount a b = ∑ e : E, empiricalCount a f b e := by
  classical
  unfold fiberCount empiricalCount frequency
  calc
    (fiber a b).card
        = ∑ _x ∈ fiber a b, (1 : ℕ) := by simp
    _ = ∑ x ∈ fiber a b, ∑ e : E, (if f x = e then 1 else 0) := by
        refine Finset.sum_congr rfl ?_
        intro x _
        simp
    _ = ∑ e : E, ∑ x ∈ fiber a b, (if f x = e then 1 else 0) := Finset.sum_comm
    _ = ∑ e : E, ((fiber a b).filter (fun x => f x = e)).card := by
        refine Finset.sum_congr rfl ?_
        intro e _
        rw [Finset.card_filter]

theorem hits_eq_filter_card (a : X → B) (f : X → E) (b : B) (S : Finset E) :
    hits a f b S = ((fiber a b).filter (fun x => f x ∈ S)).card := by
  classical
  unfold hits empiricalCount frequency
  calc
    ∑ i ∈ S, ((fiber a b).filter (fun x => f x = i)).card
        = ∑ i ∈ S, ∑ x ∈ fiber a b, (if f x = i then 1 else 0) := by
          refine Finset.sum_congr rfl ?_
          intro i _
          rw [Finset.card_filter]
    _ = ∑ x ∈ fiber a b, ∑ i ∈ S, (if f x = i then 1 else 0) := Finset.sum_comm
    _ = ∑ x ∈ fiber a b, (if f x ∈ S then 1 else 0) := by
        refine Finset.sum_congr rfl ?_
        intro x _
        by_cases hx : f x ∈ S
        · have hsingle : ∑ i ∈ S, (if f x = i then 1 else 0) = 1 := by
            rw [Finset.sum_eq_single (f x)]
            · simp
            · intro i _ hne
              simp [hne.symm]
            · intro hnot
              exact (hnot hx).elim
          simp [hx, hsingle]
        · have hzero : ∑ i ∈ S, (if f x = i then 1 else 0) = 0 := by
            refine Finset.sum_eq_zero ?_
            intro i hi
            have hne : f x ≠ i := fun heq => hx (heq ▸ hi)
            simp [hne]
          simp [hx, hzero]
    _ = ((fiber a b).filter (fun x => f x ∈ S)).card := by
        rw [Finset.card_filter]

/-- Reading empirical `P(e | a x)` agrees with frozen fiber-averaging of the action indicator. -/
theorem empirical_eq_frozen (a : X → B) (f : X → E) (x : X) (e : E) :
    empiricalCond a f (a x) e = frozenAvg a (actionIndicator f e) x := by
  classical
  unfold empiricalCond frozenAvg empiricalCount frequency actionIndicator
  congr 1
  have hcast :
      (((fiber a (a x)).filter (fun y => f y = e)).card : ℝ) =
        ∑ y ∈ fiber a (a x), if f y = e then (1 : ℝ) else 0 := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl ?_
    intro y _
    by_cases hy : f y = e <;> simp [hy]
  exact hcast

/-- Frozen fiber averaging is idempotent on arbitrary observables. -/
theorem frozenAvg_idempotent (a : X → B) (φ : X → ℝ) (x : X) :
    frozenAvg a (frozenAvg a φ) x = frozenAvg a φ x := by
  have hconst : ∀ y ∈ fiber a (a x), frozenAvg a φ y = frozenAvg a φ x := by
    intro y hy
    have ha : a y = a x := mem_fiber.mp hy
    unfold frozenAvg
    rw [ha]
  have hsum :
      (∑ y ∈ fiber a (a x), frozenAvg a φ y) =
        ∑ _y ∈ fiber a (a x), frozenAvg a φ x :=
    Finset.sum_congr rfl hconst
  calc
    frozenAvg a (frozenAvg a φ) x
        = (∑ y ∈ fiber a (a x), frozenAvg a φ y) / (fiberCount a (a x) : ℝ) := rfl
    _ = (∑ _y ∈ fiber a (a x), frozenAvg a φ x) / (fiberCount a (a x) : ℝ) := by
          rw [hsum]
    _ = ((fiberCount a (a x) : ℝ) * frozenAvg a φ x) / (fiberCount a (a x) : ℝ) := by
          simp [fiberCount, Finset.sum_const, nsmul_eq_mul]
    _ = frozenAvg a φ x := by
          have hpos : (fiberCount a (a x) : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.ne_of_gt (fiberCount_pos_of_mem x))
          exact mul_div_cancel_left₀ _ hpos

/-- Frozen fiber averaging is symmetric under the uniform `l²(X)` inner product. -/
theorem frozenAvg_symmetric [Fintype B] (a : X → B) (φ ψ : X → ℝ) :
    ∑ x : X, ψ x * frozenAvg a φ x = ∑ x : X, frozenAvg a ψ x * φ x := by
  classical
  have sum_by_fiber : ∀ (g : X → ℝ),
      ∑ x : X, g x = ∑ b : B, ∑ x ∈ fiber a b, g x := by
    intro g
    rw [← Finset.sum_fiberwise Finset.univ a g]
    refine Finset.sum_congr rfl ?_
    intro b _
    rfl
  rw [sum_by_fiber (fun x => ψ x * frozenAvg a φ x),
      sum_by_fiber (fun x => frozenAvg a ψ x * φ x)]
  refine Finset.sum_congr rfl ?_
  intro b _
  by_cases hb : (fiber a b).Nonempty
  · have hne : (fiberCount a b : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hb)
    have hL :
        (∑ x ∈ fiber a b, ψ x * frozenAvg a φ x) =
          ((∑ x ∈ fiber a b, ψ x) * (∑ y ∈ fiber a b, φ y)) / (fiberCount a b : ℝ) := by
      calc
        ∑ x ∈ fiber a b, ψ x * frozenAvg a φ x
            = ∑ x ∈ fiber a b, ψ x * ((∑ y ∈ fiber a b, φ y) / (fiberCount a b : ℝ)) := by
              refine Finset.sum_congr rfl ?_
              intro x hx
              have ha : a x = b := mem_fiber.mp hx
              simp [frozenAvg, ha]
        _ = (∑ x ∈ fiber a b, ψ x) * ((∑ y ∈ fiber a b, φ y) / (fiberCount a b : ℝ)) := by
            rw [← Finset.sum_mul]
        _ = ((∑ x ∈ fiber a b, ψ x) * (∑ y ∈ fiber a b, φ y)) / (fiberCount a b : ℝ) := by
            ring
    have hR :
        (∑ x ∈ fiber a b, frozenAvg a ψ x * φ x) =
          ((∑ x ∈ fiber a b, ψ x) * (∑ y ∈ fiber a b, φ y)) / (fiberCount a b : ℝ) := by
      calc
        ∑ x ∈ fiber a b, frozenAvg a ψ x * φ x
            = ∑ x ∈ fiber a b, ((∑ y ∈ fiber a b, ψ y) / (fiberCount a b : ℝ)) * φ x := by
              refine Finset.sum_congr rfl ?_
              intro x hx
              have ha : a x = b := mem_fiber.mp hx
              simp [frozenAvg, ha]
        _ = ((∑ y ∈ fiber a b, ψ y) / (fiberCount a b : ℝ)) * (∑ x ∈ fiber a b, φ x) := by
            rw [← Finset.mul_sum]
        _ = ((∑ x ∈ fiber a b, ψ x) * (∑ y ∈ fiber a b, φ y)) / (fiberCount a b : ℝ) := by
            ring
    rw [hL, hR]
  · rw [Finset.not_nonempty_iff_eq_empty] at hb
    simp [hb]

/-- Coarsening an address map sums coincidence counts across the coarsened fiber. -/
theorem count_coarsen [Fintype B] (a : X → B) (f : X → E) (g : B → D) (d : D) (e : E) :
    empiricalCount (fun x => g (a x)) f d e =
      ∑ b ∈ Finset.univ.filter (fun b => g b = d), empiricalCount a f b e := by
  classical
  unfold empiricalCount frequency fiber
  simp only [Finset.card_filter, Finset.sum_filter]
  calc
    ∑ x : X, (if g (a x) = d then (if f x = e then (1 : ℕ) else 0) else 0)
        = ∑ x : X, ∑ b ∈ Finset.univ.filter (fun b => g b = d),
            if a x = b then (if f x = e then (1 : ℕ) else 0) else 0 := by
          refine Finset.sum_congr rfl ?_
          intro x _
          by_cases hgx : g (a x) = d
          · have hsingle :
                (∑ b ∈ Finset.univ.filter (fun b => g b = d),
                    if a x = b then (if f x = e then (1 : ℕ) else 0) else 0) =
                  if f x = e then 1 else 0 := by
              rw [Finset.sum_eq_single (a x)]
              · simp
              · intro b _ hne
                simp [hne.symm]
              · intro hnot
                exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgx⟩)).elim
            simp [hgx, hsingle]
          · have hzero :
                (∑ b ∈ Finset.univ.filter (fun b => g b = d),
                    if a x = b then (if f x = e then (1 : ℕ) else 0) else 0) = 0 := by
              refine Finset.sum_eq_zero ?_
              intro b hb
              have hgb : g b = d := (Finset.mem_filter.mp hb).2
              have hne : a x ≠ b := fun heq => hgx (heq ▸ hgb)
              simp [hne]
            simp [hgx, hzero]
    _ = ∑ b ∈ Finset.univ.filter (fun b => g b = d),
          ∑ x : X, if a x = b then (if f x = e then (1 : ℕ) else 0) else 0 := Finset.sum_comm
    _ = ∑ b : B, if g b = d then ∑ x : X, if a x = b then if f x = e then 1 else 0 else 0 else 0 := by
          rw [Finset.sum_filter]

/-- Coarsening an address map sums fiber counts across the coarsened fiber. -/
theorem fiberCount_coarsen [Fintype B] (a : X → B) (g : B → D) (d : D) :
    fiberCount (fun x => g (a x)) d =
      ∑ b ∈ Finset.univ.filter (fun b => g b = d), fiberCount a b := by
  classical
  unfold fiberCount fiber
  rw [← Finset.card_biUnion]
  · congr 1
    ext x
    simp
  · intro b₁ _ b₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left, Finset.mem_filter, Finset.mem_univ,
      true_and]
    intro x hx₁ hx₂
    exact hne (hx₁.symm.trans hx₂)

/-- Pooling conditional probabilities along a coarsening `g : B → D` weights each fine bucket by `fiberCount a b`. -/
theorem pool_conditional [Fintype B] (a : X → B) (f : X → E) (g : B → D) (d : D) (e : E) :
    empiricalCond (fun x => g (a x)) f d e =
      (∑ b ∈ Finset.univ.filter (fun b => g b = d), (fiberCount a b : ℝ) * empiricalCond a f b e) /
        (∑ b ∈ Finset.univ.filter (fun b => g b = d), (fiberCount a b : ℝ)) := by
  unfold empiricalCond
  rw [count_coarsen a f g d e, fiberCount_coarsen a g d, Nat.cast_sum, Nat.cast_sum]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro b _
  by_cases hb : fiberCount a b = 0
  · have he0 : empiricalCount a f b e = 0 :=
      Nat.eq_zero_of_le_zero (hb ▸ empiricalCount_le_fiberCount a f b e)
    simp [hb, he0]
  · have hne : (fiberCount a b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb
    rw [mul_div_cancel₀ _ hne]

/-- Exact exchange equivalence for empirical hit maximality at bucket `b`. -/
theorem hits_maximal_iff (a : X → B) (f : X → E) (b : B) (S : Finset E) :
    (∀ T : Finset E, T.card ≤ S.card → hits a f b T ≤ hits a f b S) ↔
      (∀ i ∈ S, ∀ j ∉ S, empiricalCount a f b j ≤ empiricalCount a f b i) := by
  constructor
  · intro hmax i hi j hj
    let T : Finset E := insert j (S.erase i)
    have hj_not_erase : j ∉ S.erase i := fun h => hj (Finset.mem_of_mem_erase h)
    have hcard : T.card ≤ S.card := by
      dsimp [T]
      rw [Finset.card_insert_of_notMem hj_not_erase, Finset.card_erase_of_mem hi]
      have hpos : 0 < S.card := Finset.card_pos.mpr ⟨i, hi⟩
      omega
    have hle : hits a f b T ≤ hits a f b S := hmax T hcard
    have hS : hits a f b S = empiricalCount a f b i + hits a f b (S.erase i) := by
      unfold hits
      exact (Finset.add_sum_erase S (fun k => empiricalCount a f b k) hi).symm
    have hT : hits a f b T = empiricalCount a f b j + hits a f b (S.erase i) := by
      unfold hits
      dsimp [T]
      exact Finset.sum_insert hj_not_erase
    omega
  · intro htop T hcard
    rw [hits_eq_filter_card, hits_eq_filter_card]
    exact empirical_hits_maximal (fiber a b) f S T hcard htop

/-- Positive row/column diagonal scaling preserves empirical hit optimality under cross-gain weighting,
including under any uniform row-additive smoothing pseudocount `ε`. -/
theorem smoothed_recall_iff (a : X → B) (f : X → E) (r : B → ℝ) (c : E → ℝ)
    (ε : ℝ) (b : B) (hr : 0 < r b) (hc : ∀ e, 0 < c e) (S : Finset E) :
    (∀ i ∈ S, ∀ j ∉ S,
        diagonalScale r c (smoothCounts a f ε) b j * c i ≤
          diagonalScale r c (smoothCounts a f ε) b i * c j) ↔
      (∀ T : Finset E, T.card ≤ S.card → hits a f b T ≤ hits a f b S) := by
  rw [hits_maximal_iff]
  constructor
  · intro hscaled i hi j hj
    have hle := hscaled i hi j hj
    unfold diagonalScale smoothCounts InfoGeometry.Routing.ProofNGram.frequency at hle
    change r b * (((fiber a b).filter (fun x => f x = j)).card + ε) * c j * c i ≤
      r b * (((fiber a b).filter (fun x => f x = i)).card + ε) * c i * c j at hle
    have hfactor : 0 < r b * c i * c j := mul_pos (mul_pos hr (hc i)) (hc j)
    have hrearr :
        (r b * c i * c j) * (((fiber a b).filter (fun x => f x = j)).card : ℝ) +
            r b * ε * c i * c j ≤
          (r b * c i * c j) * (((fiber a b).filter (fun x => f x = i)).card : ℝ) +
            r b * ε * c i * c j := by
      linarith
    have hcnt :
        (r b * c i * c j) * (((fiber a b).filter (fun x => f x = j)).card : ℝ) ≤
          (r b * c i * c j) * (((fiber a b).filter (fun x => f x = i)).card : ℝ) :=
      le_of_add_le_add_right hrearr
    have hreal :
        (((fiber a b).filter (fun x => f x = j)).card : ℝ) ≤
          (((fiber a b).filter (fun x => f x = i)).card : ℝ) :=
      (mul_le_mul_iff_right₀ hfactor).mp hcnt
    exact_mod_cast hreal
  · intro hcnt i hi j hj
    have hle : empiricalCount a f b j ≤ empiricalCount a f b i := hcnt i hi j hj
    have hreal :
        (((fiber a b).filter (fun x => f x = j)).card : ℝ) ≤
          (((fiber a b).filter (fun x => f x = i)).card : ℝ) := by
      exact_mod_cast hle
    have hfactor : 0 ≤ r b * c i * c j := (mul_pos (mul_pos hr (hc i)) (hc j)).le
    have hmul :
        (r b * c i * c j) * (((fiber a b).filter (fun x => f x = j)).card : ℝ) ≤
          (r b * c i * c j) * (((fiber a b).filter (fun x => f x = i)).card : ℝ) :=
      mul_le_mul_of_nonneg_left hreal hfactor
    unfold diagonalScale smoothCounts InfoGeometry.Routing.ProofNGram.frequency
    change r b * (((fiber a b).filter (fun x => f x = j)).card + ε) * c j * c i ≤
      r b * (((fiber a b).filter (fun x => f x = i)).card + ε) * c i * c j
    linarith

/-- Specialization of `smoothed_recall_iff` to unsmoothed positively scaled empirical counts (`ε = 0`). -/
theorem scaled_hits_maximal_iff (a : X → B) (f : X → E) (r : B → ℝ) (c : E → ℝ)
    (b : B) (hr : 0 < r b) (hc : ∀ e, 0 < c e) (S : Finset E) :
    (∀ i ∈ S, ∀ j ∉ S,
        diagonalScale r c (smoothCounts a f 0) b j * c i ≤
          diagonalScale r c (smoothCounts a f 0) b i * c j) ↔
      (∀ T : Finset E, T.card ≤ S.card → hits a f b T ≤ hits a f b S) :=
  smoothed_recall_iff a f r c 0 b hr hc S

/-- Any secondary score perturbation with strict spread `< 1` preserves raw empirical hit optimality. -/
theorem bounded_bonus_preserves_hits (a : X → B) (f : X → E) (u : E → ℝ)
    (b : B) (S : Finset E)
    (hscore : ∀ i ∈ S, ∀ j ∉ S,
      (empiricalCount a f b j : ℝ) + u j ≤ (empiricalCount a f b i : ℝ) + u i)
    (hgap : ∀ i ∈ S, ∀ j ∉ S, u i - u j < 1) :
    ∀ T : Finset E, T.card ≤ S.card → hits a f b T ≤ hits a f b S := by
  rw [hits_maximal_iff]
  intro i hi j hj
  by_contra hgt
  have hlt : empiricalCount a f b i < empiricalCount a f b j := Nat.lt_of_not_ge hgt
  have hsucc : empiricalCount a f b i + 1 ≤ empiricalCount a f b j := hlt
  have hreal : (empiricalCount a f b i : ℝ) + 1 ≤ (empiricalCount a f b j : ℝ) := by
    exact_mod_cast hsucc
  have hs := hscore i hi j hj
  have hg := hgap i hi j hj
  linarith

/-- Adding `1/2 * g(e)` for any `[0, 1]`-valued score `g` acts as a hit-preserving tie-breaker. -/
theorem bounded_unit_tiebreak_preserves_hits (a : X → B) (f : X → E) (g : E → ℝ)
    (b : B) (S : Finset E)
    (hunit : ∀ e, 0 ≤ g e ∧ g e ≤ 1)
    (hscore : ∀ i ∈ S, ∀ j ∉ S,
      (empiricalCount a f b j : ℝ) + (1 / 2 : ℝ) * g j ≤
        (empiricalCount a f b i : ℝ) + (1 / 2 : ℝ) * g i) :
    ∀ T : Finset E, T.card ≤ S.card → hits a f b T ≤ hits a f b S := by
  refine bounded_bonus_preserves_hits a f (fun e => (1 / 2 : ℝ) * g e) b S hscore ?_
  intro i _ j _
  have hi := (hunit i).2
  have hj := (hunit j).1
  linarith

/-- Bridge between `empiricalCount` and the uniform empirical joint table in `ProofNGramTraffic`. -/
theorem joint_empiricalCount_eq [Nonempty X] [DecidableEq X] [Fintype B] [Fintype E]
    (a : X → B) (f : X → E) (b : B) (e : E) :
    joint a (uniformRows X) (hashKernel f) b e * (Fintype.card X : ℝ) =
      (empiricalCount a f b e : ℝ) := by
  rw [uniform_joint_frequency]
  have hne : (Fintype.card X : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [div_mul_cancel₀ _ hne]
  rfl

end FiniteEmpirical

end InfoGeometry.LLM.ProofNGramRecall
