/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Tactic
import InfoGeometry.Canonical.ConfluentSpectralFunctional
import InfoGeometry.Physics.MellinPrimeJetSynthesis

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Canonical.MellinTestLocalization
open scoped BigOperators
open InfoGeometry.Physics.MellinPrimeJetSynthesis

/-- Translation of the centered additive Mellin kernel. -/
theorem kernel_add (z : ℂ) (u v : ℝ) :
    exponentialKernel z (u+v)=exponentialKernel z u*exponentialKernel z v := by
  unfold exponentialKernel
  rw [Complex.ofReal_add,mul_add,Complex.exp_add]

/-- Discrete log-prime translations give ordinary powers of the Mellin node. -/
theorem kernel_nat_mul (z : ℂ) (u : ℝ) (m : ℕ) :
    exponentialKernel z ((m:ℝ)*u)=exponentialKernel z u^m := by
  induction m with
  | zero => simp [exponentialKernel]
  | succ m ih =>
    rw [Nat.cast_succ,add_mul,one_mul,kernel_add,ih,pow_succ]

section Localize
variable {J A : Type*} [Fintype J] [DecidableEq J] [AddCommGroup A] [Module ℂ A]

/-- Native finite interpolation in a translation-stable admissible
test module. For smooth compactly supported tests, the shift is translation
in the logarithmic variable and ev is centered Mellin evaluation.
Neither small archimedean cost nor an explicit formula is a field here. -/
structure TranslationEvaluator (J A : Type*) [Fintype J]
    [AddCommGroup A] [Module ℂ A] where
  node : J → ℂ
  distinct : Function.Injective node
  ev : A →ₗ[ℂ] (J → ℂ)
  shift : A →ₗ[ℂ] A
  shift_eval : ∀ g j, ev (shift g) j=node j*ev g j
  bump : A
  bump_nonzero : ∀ j,ev bump j≠0

/-- Constructive witness for `TranslationEvaluator` on `Fin 0 ⊕ Fin 2` via diagonal scaling. -/
def emptyTranslationEvaluator :
    TranslationEvaluator (Fin 0 ⊕ Fin 2) (Fin 0 ⊕ Fin 2 → ℂ) where
  node := Sum.elim Fin.elim0 (fun j => (j : ℂ))
  distinct := by
    intro a b hab
    rcases a with a | a <;> rcases b with b | b
    · exact Fin.elim0 a
    · exact Fin.elim0 a
    · exact Fin.elim0 b
    · congr 1
      fin_cases a
      · fin_cases b
        · rfl
        · norm_num at hab
      · fin_cases b
        · norm_num at hab
        · rfl
  ev := LinearMap.id
  shift :=
    { toFun := fun g j => Sum.elim Fin.elim0 (fun k => ((k : ℕ) : ℂ)) j * g j
      map_add' := by intro x y; funext j; simp [mul_add]
      map_smul' := by intro c x; funext j; simp [smul_eq_mul]; ring }
  shift_eval := by
    intro g j
    rcases j with j | j
    · exact Fin.elim0 j
    · rfl
  bump := fun _ => 1
  bump_nonzero := by intro j; simp

namespace TranslationEvaluator
variable (L : TranslationEvaluator J A)

/-- A translated difference annihilates one evaluation and multiplies
all the others by their node differences. -/
def difference (j : J) (g : A) : A := L.shift g-L.node j • g

theorem difference_eval (j i : J) (g : A) :
    L.ev (L.difference j g) i=(L.node i-L.node j)*L.ev g i := by
  simp only [difference,map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    L.shift_eval,sub_mul]

/-- Construct the selector by successive translated differences, not
by assuming surjectivity of test evaluation. -/
theorem exists_raw_selector (i : J) (s : Finset J) (hi : i∉s) :
    ∃ g : A,L.ev g i≠0 ∧ ∀ j∈s,L.ev g j=0 := by
  classical
  revert hi
  induction s using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨L.bump,L.bump_nonzero i,by simp⟩
  | @insert j s hj ih =>
    intro hi
    have hij : i≠j := by
      intro h
      apply hi
      simp [h]
    have his : i∉s := fun h => hi (Finset.mem_insert_of_mem h)
    obtain ⟨g,hg,hz⟩ := ih his
    refine ⟨L.difference j g,?_,?_⟩
    · rw [L.difference_eval]
      exact mul_ne_zero (sub_ne_zero.mpr (fun h => hij (L.distinct h))) hg
    · intro l hl
      rw [L.difference_eval]
      rcases Finset.mem_insert.mp hl with rfl | hl
      · simp
      · rw [hz _ hl,mul_zero]

theorem exists_selector (i : J) :
    ∃ g : A, ∀ j,L.ev g j=if j=i then 1 else 0 := by
  classical
  obtain ⟨g,hg,hz⟩ := L.exists_raw_selector i (Finset.univ.erase i) (by simp)
  refine ⟨(L.ev g i)⁻¹ • g,?_⟩
  intro j
  simp only [map_smul,Pi.smul_apply,smul_eq_mul]
  by_cases h : j=i
  · subst j
    simp [hg]
  · have hj : j∈Finset.univ.erase i := Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩
    simp [h,hz j hj]

/-- A fixed choice of normalized finite interpolation probes. -/
def selector (i : J) : A := Classical.choose (L.exists_selector i)

theorem selector_eval (i j : J) : L.ev (L.selector i) j=if j=i then 1 else 0 :=
  Classical.choose_spec (L.exists_selector i) j

def lift (v : J → ℂ) : A := ∑ i,v i • L.selector i

theorem lift_eval (v : J → ℂ) : L.ev (L.lift v)=v := by
  classical
  funext j
  simp only [lift,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    selector_eval]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi
    simp [Ne.symm hi]
  · simp

theorem eval_surjective : Function.Surjective L.ev :=
  fun v => ⟨L.lift v,L.lift_eval v⟩

end TranslationEvaluator
end Localize

section Atomic
open Polynomial
variable {J : Type*} [Fintype J] [DecidableEq J]

/-- Concrete test algebra of finite translated atoms: polynomials in a
single log-prime translation. The constant polynomial is the base atom.
For smooth tests the common bump introduces a nonzero Mellin multiplier. -/
def polynomialEvaluator (a : J → ℂ) (ha : Function.Injective a) :
    TranslationEvaluator J (Polynomial ℂ) where
  node := a
  distinct := ha
  ev :=
    { toFun := fun f i => Polynomial.aeval (a i) f
      map_add' := by
        intro f g
        funext i
        simp
      map_smul' := by
        intro c f
        funext i
        simp }
  shift :=
    { toFun := fun f => Polynomial.X*f
      map_add' := fun f g => mul_add _ _ _
      map_smul' := by
        intro c f
        simp [mul_smul_comm] }
  shift_eval := by
    intro f i
    simp [map_mul,Polynomial.aeval_X]
  bump := 1
  bump_nonzero := by
    intro i
    simp

theorem atomic_monomial_eval (ρ : J → ℂ) (u : ℝ)
    (h : Function.Injective (fun i => exponentialKernel (ρ i) u)) (m : ℕ) (i : J) :
    (polynomialEvaluator (fun i => exponentialKernel (ρ i) u) h).ev (X^m) i =
      exponentialKernel (ρ i) ((m:ℝ)*u) := by
  change Polynomial.aeval (exponentialKernel (ρ i) u) (X^m) = _
  rw [map_pow,Polynomial.aeval_X,kernel_nat_mul]

end Atomic

section Poles
variable {I A : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A] [Module ℂ A]

/-- Include the two pole evaluations in the same interpolation system. -/
def zeroPoleTarget (v : I → ℂ) : I ⊕ Fin 2 → ℂ := Sum.elim v (fun _ => 0)

def poleFreeLift (L : TranslationEvaluator (I ⊕ Fin 2) A) (v : I → ℂ) : A :=
  L.lift (zeroPoleTarget v)

def spectralEval (L : TranslationEvaluator (I ⊕ Fin 2) A) (g : A) (i : I) : ℂ :=
  L.ev g (Sum.inl i)

def poleTerm (L : TranslationEvaluator (I ⊕ Fin 2) A) (g : A) : ℝ :=
  2*(L.ev g (Sum.inr 0)*star (L.ev g (Sum.inr 1))).re

theorem poleFree_spectral (L : TranslationEvaluator (I ⊕ Fin 2) A) (v : I → ℂ) :
    spectralEval L (poleFreeLift L v)=v := by
  funext i
  simp [spectralEval,poleFreeLift,L.lift_eval,zeroPoleTarget]

theorem poleFree_eval (L : TranslationEvaluator (I ⊕ Fin 2) A) (v : I → ℂ) (j : Fin 2) :
    L.ev (poleFreeLift L v) (Sum.inr j)=0 := by
  simp [poleFreeLift,L.lift_eval,zeroPoleTarget]

theorem poleFree_pole (L : TranslationEvaluator (I ⊕ Fin 2) A) (v : I → ℂ) :
    poleTerm L (poleFreeLift L v)=0 := by
  simp [poleTerm,poleFree_eval]

end Poles

section Jets
open ConfluentSpectralFunctional
variable {J : Type*} [Fintype J]

/-- Arbitrary finite Taylor residue prescriptions, including zero residues
at additional pole nodes. This is native polynomial CRT, not a global
Paley--Wiener interpolation assertion. -/
def jetIdeal (a : J → ℂ) (r : J → ℕ) (i : J) : Ideal (Polynomial ℂ) :=
  Ideal.span {localFactor (a i) (r i)}

theorem jetIdeals_coprime (a : J → ℂ) (r : J → ℕ)
    (ha : Function.Injective a) :
    Pairwise (Function.onFun IsCoprime (jetIdeal a r)) := by
  intro i j hij
  exact (Ideal.isCoprime_span_singleton_iff _ _).mpr
    (localFactor_coprime (fun h => hij (ha h)) _ _)

theorem exists_jet_localizer (a : J → ℂ) (r : J → ℕ)
    (ha : Function.Injective a) (q : J → Polynomial ℂ) :
    ∃ f : Polynomial ℂ, ∀ i,localFactor (a i) (r i) ∣ f-q i := by
  classical
  let v : (i : J) → Polynomial ℂ ⧸ jetIdeal a r i :=
    fun i => Ideal.Quotient.mk _ (q i)
  obtain ⟨f,hf⟩ := Ideal.pi_quotient_surjective (jetIdeals_coprime a r ha) v
  refine ⟨f,fun i => ?_⟩
  have hz : Ideal.Quotient.mk (jetIdeal a r i) (f-q i)=0 := by
    rw [map_sub,hf i]
    change v i-v i=0
    exact sub_self _
  exact Ideal.mem_span_singleton.mp ((Ideal.Quotient.eq_zero_iff_mem).mp hz)

/-- The selected polynomial realizes the actual operator readout on each
Drazin packet, not only the abstract residue congruences. -/
theorem exists_packet_readout_localizer {B : Type*} [Ring B] [Algebra ℂ B] [DecidableEq J]
    (F : Packet ℂ B J) (q : J → Polynomial ℂ) :
    ∃ f : Polynomial ℂ,∀ i,F.block i f=F.block i (q i) := by
  obtain ⟨f,hf⟩ := exists_jet_localizer F.node F.order F.distinct q
  refine ⟨f,fun i => ?_⟩
  simpa only [one_mul] using F.local_mul_congr i f (q i) 1 (hf i)

end Jets
end InfoGeometry.Canonical.MellinTestLocalization
end
