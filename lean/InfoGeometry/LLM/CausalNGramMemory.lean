/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.LLM.CliffordCantorGraphRouting
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Pi

/-!
# Causal n-gram memory and sparse expert evaluation

A history includes the current token. A short history supplies all its tokens.
Each head chooses its own width and hash. Rows may be shared between heads,
or the row key can include a head identifier. A gate can inspect the hidden
state and the fetched value. No ordering or training rule for experts is assumed.
-/

open scoped BigOperators
namespace InfoGeometry.LLM.CausalNGramMemory

variable {Token H B V W : Type*}

/-- Hash a suffix in chronological order, before inspecting hidden state. -/
def address (width : H → ℕ) (key : H → List Token → B)
    (history : List Token) (h : H) : B :=
  key h (history.reverse.take (width h)).reverse

/-- Appending any continuation leaves all addresses at the cut unchanged. -/
theorem address_at_cut (width : H → ℕ) (key : H → List Token → B)
    (seen future : List Token) :
    address width key ((seen ++ future).take seen.length) = address width key seen := by
  rw [List.take_append_length]

/-- A sufficiently long suffix makes prior tokens irrelevant to the hash. -/
theorem address_of_suffix (width : H → ℕ) (key : H → List Token → B)
    (past tail : List Token) (hw : ∀ h, width h ≤ tail.length) :
    address width key (past ++ tail) = address width key tail := by
  funext h
  have ht : width h ≤ tail.reverse.length := by simpa using hw h
  simp only [address, List.reverse_append, List.take_append_of_le_length ht]

/-! ### Predictive equivalence of histories

The quotient below identifies histories exactly when every possible finite
continuation gives the same observation. It is an observational quotient; the
development does not assert that this quotient is finite or that an arbitrary
grammar has a finite-dimensional linear realization.
-/

/-- Histories are predictively equivalent when every future continuation gives
the same observable output. -/
def predictivelyEquivalent {Token O : Type*} (observe : List Token → O)
    (h₁ h₂ : List Token) : Prop :=
  ∀ future, observe (h₁ ++ future) = observe (h₂ ++ future)

/-- The setoid of histories indistinguishable by all future observations. -/
def predictiveSetoid {Token O : Type*} (observe : List Token → O) :
    Setoid (List Token) where
  r := predictivelyEquivalent observe
  iseqv := {
    refl := fun _ _ => rfl
    symm := fun h _ => (h _).symm
    trans := fun h₁₂ h₂₃ _ => (h₁₂ _).trans (h₂₃ _)
  }

/-- Predictive states are equivalence classes of histories with identical
future-observation behavior. -/
abbrev PredictiveState {Token O : Type*} (observe : List Token → O) :=
  Quotient (predictiveSetoid observe)

/-- Appending a token preserves predictive equivalence: its effect is simply to
prepend that token to the continuation being tested. -/
theorem predictivelyEquivalent_append_token {Token O : Type*}
    (observe : List Token → O) (h₁ h₂ : List Token)
    (hh : predictivelyEquivalent observe h₁ h₂) (token : Token) :
    predictivelyEquivalent observe (h₁ ++ [token]) (h₂ ++ [token]) := by
  intro future
  simpa [List.append_assoc] using hh (token :: future)

/-- Any state representation that predicts every continuation correctly can
merge only predictively equivalent histories. This is the minimality property
of the observational quotient, without a finite-state assumption. -/
theorem predictivelyEquivalent_of_predictor_eq {Token O S : Type*}
    (observe : List Token → O) (encode : List Token → S)
    (predict : S → List Token → O)
    (hsound : ∀ history future, predict (encode history) future =
      observe (history ++ future))
    {h₁ h₂ : List Token} (heq : encode h₁ = encode h₂) :
    predictivelyEquivalent observe h₁ h₂ := by
  intro future
  calc
    observe (h₁ ++ future) = predict (encode h₁) future := (hsound h₁ future).symm
    _ = predict (encode h₂) future := congrArg (fun state => predict state future) heq
    _ = observe (h₂ ++ future) := hsound h₂ future

/-- The quotient transition induced by appending one token. -/
def predictiveAdvance {Token O : Type*} (observe : List Token → O) (token : Token) :
    PredictiveState observe → PredictiveState observe :=
  Quotient.map (fun h => h ++ [token]) (by
    intro h₁ h₂ hh
    change predictivelyEquivalent observe h₁ h₂ at hh
    exact predictivelyEquivalent_append_token observe h₁ h₂ hh token)

/-- Advance a predictive state through a finite token continuation. -/
def predictiveAdvanceMany {Token O : Type*} (observe : List Token → O) :
    List Token → PredictiveState observe → PredictiveState observe
  | [], state => state
  | token :: future, state =>
      predictiveAdvanceMany observe future (predictiveAdvance observe token state)

/-- The current observation descends to predictive states. -/
def predictiveOutput {Token O : Type*} (observe : List Token → O) :
    PredictiveState observe → O :=
  Quotient.lift observe (by
    intro h₁ h₂ hh
    simpa using hh [])

/-- Equality of predictive states is exactly equality of all future
observations; the quotient merges no distinguishable histories. -/
theorem predictiveState_mk_eq_iff {Token O : Type*}
    (observe : List Token → O) (h₁ h₂ : List Token) :
    (Quotient.mk (predictiveSetoid observe) h₁ =
      Quotient.mk (predictiveSetoid observe) h₂) ↔
      predictivelyEquivalent observe h₁ h₂ := by
  constructor
  · intro h
    exact Quotient.exact h
  · intro h
    exact Quotient.sound h

@[simp] theorem predictiveOutput_advance_mk {Token O : Type*}
    (observe : List Token → O) (history : List Token) (token : Token) :
    predictiveOutput observe
      (predictiveAdvance observe token
        (Quotient.mk (predictiveSetoid observe) history)) =
      observe (history ++ [token]) := by
  rw [predictiveAdvance, Quotient.map_mk, predictiveOutput, Quotient.lift_mk]

/-- Reading a predictive state after any finite continuation agrees with
observing the original history followed by that continuation. -/
theorem predictiveOutput_advanceMany_mk {Token O : Type*}
    (observe : List Token → O) (history future : List Token) :
    predictiveOutput observe
      (predictiveAdvanceMany observe future
        (Quotient.mk (predictiveSetoid observe) history)) =
      observe (history ++ future) := by
  induction future generalizing history with
  | nil => simp [predictiveAdvanceMany, predictiveOutput]
  | cons token future ih =>
      simp only [predictiveAdvanceMany, predictiveAdvance, Quotient.map_mk]
      rw [ih (history ++ [token])]
      simp [List.append_assoc]

/-- The left-fold transition convention gives the same prediction after a
finite continuation. -/
theorem predictiveOutput_foldl_advance_mk {Token O : Type*}
    (observe : List Token → O) (history future : List Token) :
    predictiveOutput observe
      (List.foldl (fun state token => predictiveAdvance observe token state)
        (Quotient.mk (predictiveSetoid observe) history) future) =
      observe (history ++ future) := by
  induction future generalizing history with
  | nil => simp [predictiveOutput, List.foldl]
  | cons token future ih =>
      simp only [List.foldl_cons]
      rw [predictiveAdvance, Quotient.map_mk, ih (history ++ [token])]
      simp [List.append_assoc]

/-- A finite Moore realization of a sequence observation: its state changes
deterministically with each token and its output reproduces every finite input
sequence. -/
structure FiniteMooreRealization {Token O : Type*}
    (observe : List Token → O) where
  State : Type*
  [finiteState : Fintype State]
  initial : State
  advance : State → Token → State
  output : State → O
  realizes : ∀ tokens,
    output (List.foldl advance initial tokens) = observe tokens

/-- If the predictive quotient has finitely many classes, it itself is a finite
deterministic realization. No finiteness of the quotient is inferred here. -/
noncomputable def finitePredictiveRealization {Token O : Type*}
    (observe : List Token → O) [Finite (PredictiveState observe)] :
    FiniteMooreRealization observe where
  State := PredictiveState observe
  finiteState := Fintype.ofFinite _
  initial := Quotient.mk (predictiveSetoid observe) []
  advance := fun state token => predictiveAdvance observe token state
  output := predictiveOutput observe
  realizes := by
    intro tokens
    simpa using predictiveOutput_foldl_advance_mk observe [] tokens

/-! ### Linearization of a finite predictive realization

For real-valued observations, a finite Moore realization induces a finite
dimensional linear representation on functions of its state. A token acts by
pullback along the deterministic transition. This is a linear representation
of the same observations; no posterior, positive state, or GNS identification
is part of this construction.
-/

/-- Pullback of state observables along one deterministic Moore transition. -/
def moorePullback {Token : Type*} {observe : List Token → ℝ}
    (M : FiniteMooreRealization observe) (token : Token) :
    (M.State → ℝ) →ₗ[ℝ] (M.State → ℝ) where
  toFun f s := f (M.advance s token)
  map_add' f g := by
    funext s
    rfl
  map_smul' c f := by
    funext s
    rfl

/-- The function space used by the linear representation is finite-dimensional
because the Moore state type is finite. -/
theorem mooreStateFunctionSpace_finiteDimensional {Token : Type*}
    {observe : List Token → ℝ} (M : FiniteMooreRealization observe) :
    FiniteDimensional ℝ (M.State → ℝ) := by
  let : Fintype M.State := M.finiteState
  infer_instance

/-- Pullback representation of a finite token sequence, in the order that
matches left-to-right state advancement. -/
def moorePullbackMany {Token : Type*} {observe : List Token → ℝ}
    (M : FiniteMooreRealization observe) :
    List Token → (M.State → ℝ) →ₗ[ℝ] (M.State → ℝ)
  | [] => LinearMap.id
  | token :: future => (moorePullback M token).comp (moorePullbackMany M future)

/-- Evaluating the pulled-back output after a sequence agrees with running the
deterministic state transitions on that sequence. -/
theorem moorePullbackMany_output_apply {Token : Type*} {observe : List Token → ℝ}
    (M : FiniteMooreRealization observe) (tokens : List Token) (state : M.State) :
    moorePullbackMany M tokens M.output state =
      M.output (List.foldl M.advance state tokens) := by
  induction tokens generalizing state with
  | nil => rfl
  | cons token future ih =>
      change moorePullbackMany M future M.output (M.advance state token) =
        M.output (List.foldl M.advance (M.advance state token) future)
      exact ih (M.advance state token)

/-- Every finite real-valued Moore realization is also a linear representation
on its finite state-function space, with the same sequence outputs. -/
theorem finiteMoore_linear_realizes {Token : Type*} {observe : List Token → ℝ}
    (M : FiniteMooreRealization observe) (tokens : List Token) :
    moorePullbackMany M tokens M.output M.initial = observe tokens := by
  rw [moorePullbackMany_output_apply]
  exact M.realizes tokens

/-- Pullbacks turn concatenation into composition, with the prefix acting on
the future readout. -/
theorem moorePullbackMany_append {Token : Type*} {observe : List Token → ℝ}
    (M : FiniteMooreRealization observe) (historyPrefix suffix : List Token) :
    moorePullbackMany M (historyPrefix ++ suffix) =
      (moorePullbackMany M historyPrefix).comp (moorePullbackMany M suffix) := by
  induction historyPrefix with
  | nil => simp [moorePullbackMany]
  | cons token shorterPrefix ih =>
      ext f state
      change moorePullbackMany M (shorterPrefix ++ suffix) f (M.advance state token) =
        moorePullbackMany M shorterPrefix (moorePullbackMany M suffix f)
          (M.advance state token)
      rw [ih]
      rfl

/-- Every prefix/suffix entry of the sequence Hankel function is a matrix
coefficient of the finite-state linear representation. This is the scalar
factorization identity for the entries; no matrix-rank bound is asserted. -/
theorem finiteMoore_hankel_entry {Token : Type*} {observe : List Token → ℝ}
    (M : FiniteMooreRealization observe) (historyPrefix suffix : List Token) :
    observe (historyPrefix ++ suffix) =
      moorePullbackMany M historyPrefix (moorePullbackMany M suffix M.output) M.initial := by
  calc
    observe (historyPrefix ++ suffix) =
        M.output (List.foldl M.advance M.initial (historyPrefix ++ suffix)) :=
      (M.realizes (historyPrefix ++ suffix)).symm
    _ = moorePullbackMany M (historyPrefix ++ suffix) M.output M.initial := by
      rw [← moorePullbackMany_output_apply M (historyPrefix ++ suffix) M.initial]
    _ = moorePullbackMany M historyPrefix (moorePullbackMany M suffix M.output) M.initial := by
      rw [moorePullbackMany_append]
      rfl

/-- If the predictive quotient is finite, its canonical predictive realization
therefore has a finite dimensional linear realization of every real-valued
observation sequence. -/
theorem finitePredictive_linear_realizes {Token : Type*}
    (observe : List Token → ℝ) [Finite (PredictiveState observe)]
    (tokens : List Token) :
    moorePullbackMany (finitePredictiveRealization observe) tokens
      (finitePredictiveRealization observe).output
      (finitePredictiveRealization observe).initial = observe tokens :=
  finiteMoore_linear_realizes (finitePredictiveRealization observe) tokens

/-- The predictive quotient's Hankel entries have the same finite-state
matrix-coefficient representation. -/
theorem finitePredictive_hankel_entry {Token : Type*}
    (observe : List Token → ℝ) [Finite (PredictiveState observe)]
    (historyPrefix suffix : List Token) :
    observe (historyPrefix ++ suffix) =
      moorePullbackMany (finitePredictiveRealization observe) historyPrefix
        (moorePullbackMany (finitePredictiveRealization observe) suffix
          (finitePredictiveRealization observe).output)
        (finitePredictiveRealization observe).initial :=
  finiteMoore_hankel_entry (finitePredictiveRealization observe) historyPrefix suffix

/-- The finite Hankel table sampled at supplied prefix and suffix families. -/
def mooreHankelTable {Token U V : Type*} [Fintype U] [Fintype V]
    {observe : List Token → ℝ}
    (historyPrefix : U → List Token) (suffix : V → List Token) : Matrix U V ℝ :=
  fun u v => observe (historyPrefix u ++ suffix v)

/-- Prefix-state indicator matrix for the Moore realization. -/
noncomputable def mooreHankelPrefixFactor {Token U : Type*} [Fintype U]
    {observe : List Token → ℝ} (M : FiniteMooreRealization observe)
    (historyPrefix : U → List Token) : Matrix U M.State ℝ := by
  classical
  exact fun u s =>
    if List.foldl M.advance M.initial (historyPrefix u) = s then 1 else 0

/-- Suffix-output matrix for the Moore realization. -/
def mooreHankelSuffixFactor {Token V : Type*} [Fintype V]
    {observe : List Token → ℝ} (M : FiniteMooreRealization observe)
    (suffix : V → List Token) : Matrix M.State V ℝ :=
  fun s v => M.output (List.foldl M.advance s (suffix v))

/-- The finite Hankel table factors through the Moore state set. -/
theorem mooreHankelTable_eq_factorization {Token U V : Type*}
    [Fintype U] [Fintype V]
    {observe : List Token → ℝ} (M : FiniteMooreRealization observe)
    [Fintype M.State]
    (historyPrefix : U → List Token) (suffix : V → List Token) :
    mooreHankelTable (observe := observe) historyPrefix suffix =
      mooreHankelPrefixFactor M historyPrefix * mooreHankelSuffixFactor M suffix := by
  classical
  funext u v
  have hsum (state : M.State) :
      ∑ s : M.State,
        (if state = s then (1 : ℝ) else 0) *
          M.output (List.foldl M.advance s (suffix v)) =
        M.output (List.foldl M.advance state (suffix v)) := by
    rw [Finset.sum_eq_single state]
    · simp
    · intro s hs hne
      simp [Ne.symm hne]
    · simp
  simp only [mooreHankelTable, mooreHankelPrefixFactor,
    mooreHankelSuffixFactor, Matrix.mul_apply]
  rw [← M.realizes (historyPrefix u ++ suffix v), List.foldl_append]
  exact (hsum (List.foldl M.advance M.initial (historyPrefix u))).symm

/-- Every finite submatrix of a Moore sequence's Hankel function has rank at
most the number of states in its realization. -/
theorem mooreHankelTable_rank_le_stateCard {Token U V : Type*}
    [Fintype U] [Fintype V]
    {observe : List Token → ℝ} (M : FiniteMooreRealization observe)
    [Fintype M.State]
    (historyPrefix : U → List Token) (suffix : V → List Token) :
    (mooreHankelTable (observe := observe) historyPrefix suffix).rank ≤ Fintype.card M.State := by
  rw [mooreHankelTable_eq_factorization M historyPrefix suffix]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)

/-- Exact representability by an unrestricted decoder on the fetched tuple.
An injective table makes the joint address the only obstruction. -/
theorem decode_iff_constant_on_collisions [Nonempty W]
    (width : H → ℕ) (key : H → List Token → B) (table : B → V)
    (ht : Function.Injective table) (target : List Token → W) :
    (∃ decode : (H → V) → W,
      target = decode ∘ (fun xs => table ∘ address width key xs)) ↔
    ∀ xs ys, address width key xs = address width key ys → target xs = target ys := by
  constructor
  · rintro ⟨decode, rfl⟩ xs ys h
    simp only [Function.comp_apply, h]
  · intro hf
    apply (Function.factorsThrough_iff target).mp
    intro xs ys h
    exact hf xs ys (funext fun k => ht (congrFun h k))

section Reads
variable [Fintype H] [DecidableEq B]

/-- These are the distinct row keys for one multi-head query. -/
def footprint (a : H → B) : Finset B := Finset.univ.image a

theorem footprint_card_le (a : H → B) :
    (footprint a).card ≤ Fintype.card H :=
  Finset.card_image_le.trans_eq Finset.card_univ

theorem footprint_full_iff (a : H → B) :
    (footprint a).card = Fintype.card H ↔ Function.Injective a := by
  rw [footprint, ← Finset.card_univ, Finset.card_image_iff]
  simp

variable [AddCommMonoid V] [Module ℝ V]

/-- A residual step with one scalar coefficient per head. -/
noncomputable def injectMemory (a : H → B) (table : B → V)
    (gate : H → V → V → ℝ) (x : V) : V :=
  x + ∑ h, gate h x (table (a h)) • table (a h)

/-- Reading each distinct row once requires summing all its head coefficients. -/
theorem injectMemory_grouped (a : H → B) (table : B → V)
    (gate : H → V → V → ℝ) (x : V) :
    injectMemory a table gate x =
      x + ∑ b ∈ footprint a, (∑ h with a h = b, gate h x (table b)) • table b := by
  unfold injectMemory
  apply congrArg (x + ·)
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := footprint a)
    (g := a) (fun h hh => Finset.mem_image_of_mem a hh)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_smul]
  exact Finset.sum_congr rfl fun h hh => by rw [(Finset.mem_filter.mp hh).2]

omit [DecidableEq B] in
theorem injectMemory_closed (a : H → B) (table : B → V)
    (gate : H → V → V → ℝ) (x : V) (hz : ∀ h, gate h x (table (a h)) = 0) :
    injectMemory a table gate x = x := by
  have off (h : H) : gate h x (table (a h)) • table (a h) = 0 := by
    rw [hz h, zero_smul]
  rw [injectMemory, Finset.sum_eq_zero (fun h _ => off h), add_zero]

/-- An offloaded copy may differ arbitrarily outside the fetched keys. -/
theorem injectMemory_eq_of_agree (a : H → B) (table cache : B → V)
    (gate : H → V → V → ℝ) (x : V)
    (hc : ∀ b ∈ footprint a, cache b = table b) :
    injectMemory a cache gate x = injectMemory a table gate x := by
  rw [injectMemory_grouped, injectMemory_grouped]
  apply congrArg (x + ·)
  exact Finset.sum_congr rfl fun b hb => by rw [hc b hb]

open InfoGeometry.Canonical.MoE
open InfoGeometry.LLM.CliffordCantorGraphRouting

variable {Node F : Type*} {n : ℕ}

/-- Evaluating the original masked sum on the full table agrees with an
active-only expert sum on prefetched rows. The mask is chosen *after* the
memory update. The shared expert is evaluated independently of this mask. -/
theorem prefetch_active_experts (width : H → ℕ) (key : H → List Token → B)
    (seen future : List Token) (table cache : B → V) (gate : H → V → V → ℝ)
    (x : V) (R : RouterGeometry (X := V) (Node := Node) (F := F) (n := n))
    (mask : V → SparseMask n) (layer : MoELayer n V) (shared : V → V)
    (α β γ τ : ℝ) (hc : ∀ b ∈ footprint (address width key seen), cache b = table b) :
    let y := injectMemory (address width key ((seen ++ future).take seen.length)) table gate x
    let z := injectMemory (address width key seen) cache gate x
    shared y + (∑ e, maskedRoutingWeight R (mask y) α β γ τ y e • (layer.experts e).apply y) =
      shared z + ∑ e with (mask z).active e,
        routingSoftmaxWeight R α β γ τ z e • (layer.experts e).apply z := by
  dsimp only
  rw [address_at_cut, injectMemory_eq_of_agree _ table cache gate x hc]
  simp [Finset.sum_filter, maskedRoutingWeight, ite_smul]

end Reads

section Approximation
variable [Fintype H] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A perturbed cache may change both the row and the gate. This bound stops
at the residual, before any possibly discontinuous routing decision. -/
theorem injectMemory_error_le (a : H → B) (table cache : B → V)
    (gate : H → V → V → ℝ) (x : V) (ε δ M : ℝ)
    (hrow : ∀ h, ‖cache (a h) - table (a h)‖ ≤ ε)
    (hsize : ∀ h, ‖table (a h)‖ ≤ M)
    (hgate : ∀ h, ‖gate h x (cache (a h))‖ ≤ 1)
    (hdelta : ∀ h, ‖gate h x (cache (a h)) - gate h x (table (a h))‖ ≤ δ) :
    ‖injectMemory a cache gate x - injectMemory a table gate x‖ ≤
      (Fintype.card H : ℝ) * (ε + δ * M) := by
  let term := fun (t : B → V) (h : H) => gate h x (t (a h)) • t (a h)
  have step (h : H) : ‖term cache h - term table h‖ ≤ ε + δ * M := by
    have splitTerm : term cache h - term table h =
        gate h x (cache (a h)) • (cache (a h) - table (a h)) +
        (gate h x (cache (a h)) - gate h x (table (a h))) • table (a h) := by
      dsimp only [term]
      rw [smul_sub, sub_smul]
      abel
    rw [splitTerm]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul]
      exact (mul_le_mul (hgate h) (hrow h) (norm_nonneg _) zero_le_one).trans_eq (one_mul ε)
    · rw [norm_smul]
      exact mul_le_mul (hdelta h) (hsize h) (norm_nonneg _) ((norm_nonneg _).trans (hdelta h))
  have hd : injectMemory a cache gate x - injectMemory a table gate x =
      ∑ h, (term cache h - term table h) := by
    rw [Finset.sum_sub_distrib]
    unfold injectMemory term
    abel
  rw [hd]
  refine (norm_sum_le _ _).trans ?_
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun h _ => step h)

end Approximation
end InfoGeometry.LLM.CausalNGramMemory

#print axioms InfoGeometry.LLM.CausalNGramMemory.predictivelyEquivalent_of_predictor_eq
#print axioms InfoGeometry.LLM.CausalNGramMemory.predictiveState_mk_eq_iff
#print axioms InfoGeometry.LLM.CausalNGramMemory.finitePredictive_linear_realizes
#print axioms InfoGeometry.LLM.CausalNGramMemory.finiteMoore_hankel_entry
#print axioms InfoGeometry.LLM.CausalNGramMemory.mooreHankelTable_eq_factorization
#print axioms InfoGeometry.LLM.CausalNGramMemory.mooreHankelTable_rank_le_stateCard
