/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Categorical.MarkovCategoryAndColimitInformation
import SelfReference.AgentTraceCategory

set_option autoImplicit false

/-!
# Deterministic execution traces as finite Markov channels

For a finite-state agent, a fixed input trace acts on every initial state and
therefore defines a deterministic Markov kernel. Concatenation of traces is
sent to sequential composition of those kernels. This is a functor from the
execution category to the existing finite Markov category. It connects the
agent's operational arrows to probability transport without identifying
irreversible stochastic kernels with deterministic traces.
-/

noncomputable section

namespace InfoGeometry.Categorical.AgentTraceMarkovBridge

open CategoryTheory
open InfoGeometry.Categorical.MarkovCategoryAndColimitInformation
open InfoGeometry.Epistemology.VariationalRG
open InfoGeometry.Epistemology.ChentsovMetricInvariance
open InfoGeometry.InformationGeometry.CsiszarAlphaDivergenceAndChentsovMonotonicity
open SelfReference.AgentTraceCategory

universe u

variable (A : SelfReference.Agent.{u})
variable [Fintype A.State] [DecidableEq A.State]

/-- The Markov channel induced by applying a fixed input list to every
possible initial state of a finite agent. -/
def traceKernel (xs : List A.Input) : MarkovKernel A.State A.State :=
  detKernel (fun s => runInputs A s xs)

/-- Every state in the execution category is sent to the same finite state
space; a trace arrow is sent to its deterministic transition kernel. -/
def traceMarkovFunctor : A.State ⥤ FinSampleSpace where
  obj _ := FinSampleSpace.of A.State
  map {s t} f := traceKernel A f.1
  map_id s := by
    change detKernel (fun x : A.State => runInputs A x []) = idKernel A.State
    have hid : (fun x : A.State => runInputs A x []) = id := by
      funext x
      rfl
    rw [hid, detKernel_id]
  map_comp f g := by
    change detKernel (fun x : A.State => runInputs A x (f.1 ++ g.1)) =
      compose (detKernel (fun x : A.State => runInputs A x f.1))
        (detKernel (fun x : A.State => runInputs A x g.1))
    have hcomp := detKernel_comp
      (fun x : A.State => runInputs A x f.1)
      (fun x : A.State => runInputs A x g.1)
    rw [Function.comp_def] at hcomp
    calc
      detKernel (fun x : A.State => runInputs A x (f.1 ++ g.1)) =
          detKernel (fun x : A.State => runInputs A (runInputs A x f.1) g.1) := by
            congr 1
            funext x
            exact runInputs_append A x f.1 g.1
      _ = compose (detKernel (fun x : A.State => runInputs A x f.1))
          (detKernel (fun x : A.State => runInputs A x g.1)) := hcomp.symm

/-- The functorial channel of a composite trace is the sequential composite
of its two trace channels. -/
theorem traceKernel_append (xs ys : List A.Input) :
    traceKernel A (xs ++ ys) =
      compose (traceKernel A xs) (traceKernel A ys) := by
  change detKernel (fun x : A.State => runInputs A x (xs ++ ys)) =
    compose (detKernel (fun x : A.State => runInputs A x xs))
      (detKernel (fun x : A.State => runInputs A x ys))
  have hcomp := detKernel_comp
    (fun x : A.State => runInputs A x xs)
    (fun x : A.State => runInputs A x ys)
  rw [Function.comp_def] at hcomp
  calc
    detKernel (fun x : A.State => runInputs A x (xs ++ ys)) =
        detKernel (fun x : A.State => runInputs A (runInputs A x xs) ys) := by
          congr 1
          funext x
          exact runInputs_append A x xs ys
    _ = compose (detKernel (fun x : A.State => runInputs A x xs))
        (detKernel (fun x : A.State => runInputs A x ys)) := hcomp.symm

/-- A symmetry of the agent conjugates the Markov channel of a trace by its
deterministic state permutation.  The inverse action is applied to the input
state first, then the original trace, and finally the symmetry; this order is
forced by `runInputs_equivariant`. -/
theorem traceKernel_map_eq_state_conjugate
    {G : Type*} [Group G] [MulAction G A.State] [MulAction G A.Input]
    (g : G) (xs : List A.Input)
    (step_equivariant : ∀ s i,
      (A.step (g • s) (g • i)).1 = g • (A.step s i).1) :
    traceKernel A (xs.map (fun i => g • i)) =
      compose (detKernel (fun s : A.State => g⁻¹ • s))
        (compose (traceKernel A xs)
          (detKernel (fun s : A.State => g • s))) := by
  change detKernel (fun s : A.State => runInputs A s (xs.map (fun i => g • i))) =
    compose (detKernel (fun s : A.State => g⁻¹ • s))
      (compose (detKernel (fun s : A.State => runInputs A s xs))
        (detKernel (fun s : A.State => g • s)))
  rw [detKernel_comp]
  rw [detKernel_comp]
  congr 1
  funext s
  have h := runInputs_equivariant A g (g⁻¹ • s) xs step_equivariant
  simpa [mul_smul] using h

/-- On distributions, the same symmetry law is the corresponding pushforward
conjugacy: pull back the initial distribution by the inverse state action,
execute the original trace, then push forward by the state action. -/
theorem pushforward_traceKernel_map_eq_state_conjugate
    {G : Type*} [Group G] [MulAction G A.State] [MulAction G A.Input]
    (g : G) (xs : List A.Input) (P : ProbDist A.State)
    (step_equivariant : ∀ s i,
      (A.step (g • s) (g • i)).1 = g • (A.step s i).1) :
    pushforward (traceKernel A (xs.map (fun i => g • i))) P =
      pushforward (detKernel (fun s : A.State => g • s))
        (pushforward (traceKernel A xs)
          (pushforward (detKernel (fun s : A.State => g⁻¹ • s)) P)) := by
  rw [traceKernel_map_eq_state_conjugate A g xs step_equivariant]
  rw [pushforward_compose_eq, pushforward_compose_eq]

/-- The induced action on probability distributions, obtained by composing
the trace-to-channel functor with the existing finite-distribution functor. -/
def traceDistributionFunctor : A.State ⥤ Type u :=
  traceMarkovFunctor A ⋙ probDistFunctor

/-- A trace acts on a state distribution by the Markov pushforward of its
deterministic execution channel. -/
theorem traceDistributionFunctor_map {s t : A.State} (f : s ⟶ t)
    (P : ProbDist A.State) :
    ((traceDistributionFunctor A).map f) P =
      InfoGeometry.Epistemology.VariationalRG.pushforward
        (traceKernel A f.1) P := rfl

/-- Appending two traces transports distributions by the two corresponding
pushforwards in execution order. -/
theorem pushforward_traceKernel_append (xs ys : List A.Input)
    (P : ProbDist A.State) :
    InfoGeometry.Epistemology.VariationalRG.pushforward
        (traceKernel A (xs ++ ys)) P =
      InfoGeometry.Epistemology.VariationalRG.pushforward (traceKernel A ys)
        (InfoGeometry.Epistemology.VariationalRG.pushforward (traceKernel A xs) P) := by
  rw [traceKernel_append]
  exact pushforward_compose_eq (traceKernel A xs) (traceKernel A ys) P

/-! ### Column-Nondegeneracy, Fisher Contraction, and Csiszár `f`-Divergence DPI -/

/-- A deterministic Markov kernel is column-non-degenerate if and only if its
underlying state map is surjective. -/
theorem colNondegenerate_detKernel_iff_surjective {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq β] (f : α → β) :
    ColNondegenerate (detKernel f) ↔ Function.Surjective f := by
  constructor
  · intro h b
    rcases h b with ⟨a, ha⟩
    dsimp [detKernel] at ha
    split_ifs at ha with hfab
    · exact ⟨a, hfab⟩
    · exact absurd ha (lt_irrefl 0)
  · intro h b
    rcases h b with ⟨a, rfl⟩
    exact ⟨a, by simp [detKernel]⟩

/-- The trace kernel `traceKernel A xs` is column-non-degenerate if and only if
execution along `xs` is surjective on `A.State`. -/
theorem colNondegenerate_traceKernel_iff_surjective (xs : List A.Input) :
    ColNondegenerate (traceKernel A xs) ↔
      Function.Surjective (fun s => runInputs A s xs) :=
  colNondegenerate_detKernel_iff_surjective (fun s => runInputs A s xs)

omit [Fintype A.State] [DecidableEq A.State] in
/-- If every single-input step is surjective on states, then every finite trace
acts surjectively on states. -/
theorem runInputs_surjective_of_step_surjective
    (hstep : ∀ i : A.Input, Function.Surjective (fun s => (A.step s i).1))
    (xs : List A.Input) :
    Function.Surjective (fun s => runInputs A s xs) := by
  induction xs with
  | nil => exact Function.surjective_id
  | cons i xs ih => exact ih.comp (hstep i)

/-- If every single-input step is surjective on states, then `traceKernel A xs`
is column-non-degenerate for every finite trace `xs`. -/
theorem colNondegenerate_traceKernel_of_step_surjective
    (hstep : ∀ i : A.Input, Function.Surjective (fun s => (A.step s i).1))
    (xs : List A.Input) :
    ColNondegenerate (traceKernel A xs) :=
  (colNondegenerate_traceKernel_iff_surjective A xs).mpr
    (runInputs_surjective_of_step_surjective A hstep xs)

omit [Fintype A.State] [DecidableEq A.State] in
/-- Concatenation of two surjective traces is surjective. -/
theorem surjective_runInputs_append {xs ys : List A.Input}
    (hxs : Function.Surjective (fun s => runInputs A s xs))
    (hys : Function.Surjective (fun s => runInputs A s ys)) :
    Function.Surjective (fun s => runInputs A s (xs ++ ys)) := by
  have hcomp : (fun s => runInputs A s (xs ++ ys)) =
      (fun s => runInputs A s ys) ∘ (fun s => runInputs A s xs) := by
    funext s
    exact runInputs_append A s xs ys
  rw [hcomp]
  exact hys.comp hxs

/-- Fisher information metric monotonicity along a surjective agent execution trace. -/
theorem traceKernel_fisher_contraction (xs : List A.Input)
    (hsurj : Function.Surjective (fun s => runInputs A s xs))
    (P : ProbInterior A.State) (u : A.State → ℝ) :
    fisherMetric
        (pushInterior (traceKernel A xs) P
          ((colNondegenerate_traceKernel_iff_surjective A xs).mpr hsurj))
        (pushforwardTangentVec (traceKernel A xs) u)
        (pushforwardTangentVec (traceKernel A xs) u) ≤
      fisherMetric P u u :=
  chentsov_markov_fisher_contraction (traceKernel A xs) P
    ((colNondegenerate_traceKernel_iff_surjective A xs).mpr hsurj) u

/-- Two-step Fisher information metric monotonicity along concatenated surjective
traces `xs ++ ys`, factoring through the intermediate state distribution. -/
theorem traceKernel_fisher_contraction_append (xs ys : List A.Input)
    (hxs : Function.Surjective (fun s => runInputs A s xs))
    (hys : Function.Surjective (fun s => runInputs A s ys))
    (P : ProbInterior A.State) (u : A.State → ℝ) :
    fisherMetric
        (pushInterior (traceKernel A (xs ++ ys)) P
          ((colNondegenerate_traceKernel_iff_surjective A (xs ++ ys)).mpr
            (surjective_runInputs_append A hxs hys)))
        (pushforwardTangentVec (traceKernel A (xs ++ ys)) u)
        (pushforwardTangentVec (traceKernel A (xs ++ ys)) u) ≤
      fisherMetric
        (pushInterior (traceKernel A xs) P
          ((colNondegenerate_traceKernel_iff_surjective A xs).mpr hxs))
        (pushforwardTangentVec (traceKernel A xs) u)
        (pushforwardTangentVec (traceKernel A xs) u) ∧
    fisherMetric
        (pushInterior (traceKernel A xs) P
          ((colNondegenerate_traceKernel_iff_surjective A xs).mpr hxs))
        (pushforwardTangentVec (traceKernel A xs) u)
        (pushforwardTangentVec (traceKernel A xs) u) ≤
      fisherMetric P u u := by
  let h₁ : ColNondegenerate (traceKernel A xs) :=
    (colNondegenerate_traceKernel_iff_surjective A xs).mpr hxs
  let h₂ : ColNondegenerate (traceKernel A ys) :=
    (colNondegenerate_traceKernel_iff_surjective A ys).mpr hys
  let h₁₂ : ColNondegenerate (traceKernel A (xs ++ ys)) :=
    (colNondegenerate_traceKernel_iff_surjective A (xs ++ ys)).mpr
      (surjective_runInputs_append A hxs hys)
  have hcomp := categorical_fisher_contraction_comp
    (X := FinSampleSpace.of A.State)
    (Y := FinSampleSpace.of A.State)
    (Z := FinSampleSpace.of A.State)
    (traceKernel A xs) (traceKernel A ys) h₁ h₂ P u
  change fisherMetric
      (pushInterior (compose (traceKernel A xs) (traceKernel A ys)) P
        (colNondegenerate_compose h₁ h₂))
      (pushforwardTangentVec (compose (traceKernel A xs) (traceKernel A ys)) u)
      (pushforwardTangentVec (compose (traceKernel A xs) (traceKernel A ys)) u) ≤
    fisherMetric (pushInterior (traceKernel A xs) P h₁)
      (pushforwardTangentVec (traceKernel A xs) u)
      (pushforwardTangentVec (traceKernel A xs) u) ∧
    fisherMetric (pushInterior (traceKernel A xs) P h₁)
      (pushforwardTangentVec (traceKernel A xs) u)
      (pushforwardTangentVec (traceKernel A xs) u) ≤
      fisherMetric P u u at hcomp
  have hpush :
      pushInterior (traceKernel A (xs ++ ys)) P h₁₂ =
        pushInterior (compose (traceKernel A xs) (traceKernel A ys)) P
          (colNondegenerate_compose h₁ h₂) := by
    apply probInterior_ext
    change (pushforward (traceKernel A (xs ++ ys)) (toProbDist P)).p =
      (pushforward (compose (traceKernel A xs) (traceKernel A ys)) (toProbDist P)).p
    rw [traceKernel_append A xs ys]
  have htan :
      pushforwardTangentVec (traceKernel A (xs ++ ys)) u =
        pushforwardTangentVec (compose (traceKernel A xs) (traceKernel A ys)) u := by
    rw [traceKernel_append A xs ys]
  change fisherMetric (pushInterior (traceKernel A (xs ++ ys)) P h₁₂)
      (pushforwardTangentVec (traceKernel A (xs ++ ys)) u)
      (pushforwardTangentVec (traceKernel A (xs ++ ys)) u) ≤ _ ∧ _
  rw [hpush, htan]
  exact hcomp

/-- Csiszár `f`-divergence Data Processing Inequality along a surjective agent
execution trace for any convex generator `f` on `[0, ∞)`. -/
theorem traceKernel_csiszar_dpi (xs : List A.Input)
    (hsurj : Function.Surjective (fun s => runInputs A s xs))
    (f : ℝ → ℝ) (hf : ConvexOn ℝ (Set.Ici (0 : ℝ)) f)
    (P Q : ProbInterior A.State) :
    csiszarFDivergence f
        (pushInterior (traceKernel A xs) P
          ((colNondegenerate_traceKernel_iff_surjective A xs).mpr hsurj)).p
        (pushInterior (traceKernel A xs) Q
          ((colNondegenerate_traceKernel_iff_surjective A xs).mpr hsurj)).p ≤
      csiszarFDivergence f P.p Q.p :=
  csiszarFDivergence_markov_contraction (traceKernel A xs)
    ((colNondegenerate_traceKernel_iff_surjective A xs).mpr hsurj) f hf P Q

/-- Two-step Csiszár `f`-divergence Data Processing Inequality along concatenated
surjective traces `xs ++ ys`, factoring through the intermediate distribution. -/
theorem traceKernel_csiszar_dpi_append (xs ys : List A.Input)
    (hxs : Function.Surjective (fun s => runInputs A s xs))
    (hys : Function.Surjective (fun s => runInputs A s ys))
    (f : ℝ → ℝ) (hf : ConvexOn ℝ (Set.Ici (0 : ℝ)) f)
    (P Q : ProbInterior A.State) :
    csiszarFDivergence f
        (pushInterior (traceKernel A (xs ++ ys)) P
          ((colNondegenerate_traceKernel_iff_surjective A (xs ++ ys)).mpr
            (surjective_runInputs_append A hxs hys))).p
        (pushInterior (traceKernel A (xs ++ ys)) Q
          ((colNondegenerate_traceKernel_iff_surjective A (xs ++ ys)).mpr
            (surjective_runInputs_append A hxs hys))).p ≤
      csiszarFDivergence f
        (pushInterior (traceKernel A xs) P
          ((colNondegenerate_traceKernel_iff_surjective A xs).mpr hxs)).p
        (pushInterior (traceKernel A xs) Q
          ((colNondegenerate_traceKernel_iff_surjective A xs).mpr hxs)).p ∧
    csiszarFDivergence f
        (pushInterior (traceKernel A xs) P
          ((colNondegenerate_traceKernel_iff_surjective A xs).mpr hxs)).p
        (pushInterior (traceKernel A xs) Q
          ((colNondegenerate_traceKernel_iff_surjective A xs).mpr hxs)).p ≤
      csiszarFDivergence f P.p Q.p := by
  let h₁ : ColNondegenerate (traceKernel A xs) :=
    (colNondegenerate_traceKernel_iff_surjective A xs).mpr hxs
  let h₂ : ColNondegenerate (traceKernel A ys) :=
    (colNondegenerate_traceKernel_iff_surjective A ys).mpr hys
  let h₁₂ : ColNondegenerate (traceKernel A (xs ++ ys)) :=
    (colNondegenerate_traceKernel_iff_surjective A (xs ++ ys)).mpr
      (surjective_runInputs_append A hxs hys)
  have hcomp := categorical_csiszar_dpi_comp
    (X := FinSampleSpace.of A.State)
    (Y := FinSampleSpace.of A.State)
    (Z := FinSampleSpace.of A.State)
    (traceKernel A xs) (traceKernel A ys) h₁ h₂ f hf P Q
  change csiszarFDivergence f
      (pushInterior (compose (traceKernel A xs) (traceKernel A ys)) P
        (colNondegenerate_compose h₁ h₂)).p
      (pushInterior (compose (traceKernel A xs) (traceKernel A ys)) Q
        (colNondegenerate_compose h₁ h₂)).p ≤
    csiszarFDivergence f (pushInterior (traceKernel A xs) P h₁).p
      (pushInterior (traceKernel A xs) Q h₁).p ∧
    csiszarFDivergence f (pushInterior (traceKernel A xs) P h₁).p
      (pushInterior (traceKernel A xs) Q h₁).p ≤
      csiszarFDivergence f P.p Q.p at hcomp
  have hpush (R : ProbInterior A.State) :
      pushInterior (traceKernel A (xs ++ ys)) R h₁₂ =
        pushInterior (compose (traceKernel A xs) (traceKernel A ys)) R
          (colNondegenerate_compose h₁ h₂) := by
    apply probInterior_ext
    change (pushforward (traceKernel A (xs ++ ys)) (toProbDist R)).p =
      (pushforward (compose (traceKernel A xs) (traceKernel A ys)) (toProbDist R)).p
    rw [traceKernel_append A xs ys]
  change csiszarFDivergence f
      (pushInterior (traceKernel A (xs ++ ys)) P h₁₂).p
      (pushInterior (traceKernel A (xs ++ ys)) Q h₁₂).p ≤ _ ∧ _
  rw [hpush P, hpush Q]
  exact hcomp

/-- Column-non-degeneracy of a trace kernel is preserved by any equivariant group
action on states and inputs. -/
theorem colNondegenerate_traceKernel_equivariant
    {G : Type*} [Group G] [MulAction G A.State] [MulAction G A.Input]
    (g : G) (xs : List A.Input)
    (step_equivariant : ∀ s i,
      (A.step (g • s) (g • i)).1 = g • (A.step s i).1)
    (hcol : ColNondegenerate (traceKernel A xs)) :
    ColNondegenerate (traceKernel A (xs.map (fun i => g • i))) := by
  rw [traceKernel_map_eq_state_conjugate A g xs step_equivariant]
  refine colNondegenerate_compose ?_ (colNondegenerate_compose hcol ?_)
  · exact (colNondegenerate_detKernel_iff_surjective (fun s : A.State => g⁻¹ • s)).mpr
      (fun b => ⟨g • b, inv_smul_smul g b⟩)
  · exact (colNondegenerate_detKernel_iff_surjective (fun s : A.State => g • s)).mpr
      (fun b => ⟨g⁻¹ • b, smul_inv_smul g b⟩)

end InfoGeometry.Categorical.AgentTraceMarkovBridge
