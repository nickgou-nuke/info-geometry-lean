/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.DrazinCyclicModule
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.RingTheory.Coprime.Ideal
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.GCDMonoid.Finset

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Canonical.ConfluentSpectralFunctional
open Polynomial
open scoped BigOperators

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

def localFactor (a : K) (r : ℕ) : Polynomial K := (X - C a)^r

def localResponse (a : K) (W N : A) : Polynomial K →ₗ[K] A :=
  DrazinCyclicModule.synthesis W (algebraMap K A a + N)

theorem translated_eval (a : K) (W N : A) (p : Polynomial K) :
    localResponse a W N p =
      DrazinCyclicModule.synthesis W N (p.comp (X + C a)) := by
  simp only [localResponse, DrazinCyclicModule.synthesis_apply, aeval_comp,
    map_add, aeval_X, aeval_C]
  rw [add_comm N (algebraMap K A a)]

theorem translate_factor (a : K) (r : ℕ) :
    (localFactor a r).comp (X+C a) = X^r := by
  simp [localFactor, pow_comp, sub_comp]

theorem translate_dvd_iff (a : K) (r : ℕ) (p : Polynomial K) :
    (X^r : Polynomial K) ∣ p.comp (X+C a) ↔ localFactor a r ∣ p := by
  constructor
  · rintro ⟨q,hq⟩
    refine ⟨q.comp (X-C a), ?_⟩
    have h := congrArg (fun f : Polynomial K => f.comp (X-C a)) hq
    simpa [comp_assoc, add_comp, mul_comp, pow_comp, localFactor] using h
  · rintro ⟨q,rfl⟩
    rw [mul_comp,translate_factor]
    exact dvd_mul_right _ _

theorem local_kernel (a : K) (W N : A) (r : ℕ)
    (h : DrazinCyclicModule.ExactOrder W N r) (p : Polynomial K) :
    localResponse a W N p = 0 ↔ localFactor a r ∣ p := by
  rw [translated_eval, DrazinCyclicModule.annihilator_divisibility W N r h,
    translate_dvd_iff]

theorem local_congr (a : K) (W N : A) (r : ℕ)
    (h : DrazinCyclicModule.ExactOrder W N r) (p q : Polynomial K)
    (hpq : localFactor a r ∣ p-q) :
    localResponse a W N p = localResponse a W N q := by
  exact sub_eq_zero.mp (by
    rw [← map_sub, local_kernel a W N r h]
    exact hpq)

theorem localFactor_monic (a : K) (r : ℕ) : (localFactor a r).Monic :=
  (monic_X_sub_C a).pow r

theorem localFactor_degree (a : K) (r : ℕ) : (localFactor a r).natDegree = r := by
  simp [localFactor, natDegree_pow]

theorem localFactor_coprime {a b : K} (h : a ≠ b) (r s : ℕ) :
    IsCoprime (localFactor a r) (localFactor b s) := by
  have hc : IsCoprime (X-C a : Polynomial K) (X-C b) := by
    refine ⟨C (b-a)⁻¹, -C (b-a)⁻¹, ?_⟩
    calc
      _ = C ((b-a)⁻¹ * (b-a)) := by rw [map_mul,map_sub]; ring
      _ = 1 := by rw [inv_mul_cancel₀ (sub_ne_zero.mpr h.symm),map_one]
  exact hc.pow

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Observable local Artinian lengths are exact relative orders, not
necessarily the full algebraic multiplicities of the original Drazin operator. -/
structure Packet (K A I : Type*) [Field K] [Ring A] [Algebra K A] where
  node : I → K
  distinct : Function.Injective node
  seed : I → A
  radical : I → A
  order : I → ℕ
  exactOrder : ∀ i, DrazinCyclicModule.ExactOrder (seed i) (radical i) (order i)

/-- The empty packet is the canonical finite-family base case.  Its fields are
    total maps on `Fin 0`, so all conditions are discharged by elimination. -/
def emptyPacket : Packet K A (Fin 0) where
  node := Fin.elim0
  distinct := by
    intro i
    exact Fin.elim0 i
  seed := Fin.elim0
  radical := Fin.elim0
  order := Fin.elim0
  exactOrder := by
    intro i
    exact Fin.elim0 i

namespace Packet
variable (F : Packet K A I)

def factor (i : I) := localFactor (F.node i) (F.order i)
def divisor : Polynomial K := ∏ i, F.factor i
def length : ℕ := ∑ i, F.order i
def block (i : I) : Polynomial K →ₗ[K] A :=
  localResponse (F.node i) (F.seed i) (F.radical i)

def aggregate : Polynomial K →ₗ[K] A := ∑ i, F.block i

theorem aggregate_apply (p : Polynomial K) : F.aggregate p = ∑ i, F.block i p := by
  simp [aggregate, LinearMap.sum_apply]

theorem factor_coprime : Pairwise (fun i j => IsCoprime (F.factor i) (F.factor j)) :=
  fun i j h => localFactor_coprime (fun he => h (F.distinct he)) _ _

theorem divisor_monic : F.divisor.Monic := by
  classical
  unfold divisor
  have hm (s : Finset I) : (∏ i ∈ s, F.factor i).Monic := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.prod_insert hi]
      exact (localFactor_monic (F.node i) (F.order i)).mul ih
  exact hm Finset.univ

theorem divisor_degree : F.divisor.natDegree = F.length := by
  classical
  unfold divisor length
  have hd (s : Finset I) :
      (∏ i ∈ s, F.factor i).natDegree = ∑ i ∈ s, F.order i ∧
        (∏ i ∈ s, F.factor i).Monic := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      have hmi : (F.factor i).Monic := localFactor_monic (F.node i) (F.order i)
      refine ⟨?_, hmi.mul ih.2⟩
      rw [natDegree_mul hmi.ne_zero ih.2.ne_zero, ih.1]
      simp [factor, localFactor_degree]
  exact (hd Finset.univ).1

theorem divisor_dvd_iff (p : Polynomial K) :
    F.divisor ∣ p ↔ ∀ i, F.factor i ∣ p := by
  classical
  constructor
  · intro h i
    exact dvd_trans (Finset.dvd_prod_of_mem F.factor (Finset.mem_univ i)) h
  · intro h
    exact Fintype.prod_dvd_of_coprime F.factor_coprime h

def localIdeal (i : I) : Ideal (Polynomial K) := Ideal.span {F.factor i}

theorem ideals_coprime : Pairwise (Function.onFun IsCoprime F.localIdeal) := by
  intro i j hij
  exact (Ideal.isCoprime_span_singleton_iff _ _).mpr (F.factor_coprime hij)

/-- Native CRT gives a polynomial selector. No direct-sum assumption on the
target matrix features is needed. -/
theorem exists_selector (i : I) :
    ∃ e : Polynomial K, ∀ j,
      F.factor j ∣ e - (if j=i then 1 else 0) := by
  classical
  let f : (j : I) → Polynomial K ⧸ F.localIdeal j :=
    fun j => Ideal.Quotient.mk _ (if j=i then 1 else 0)
  obtain ⟨e,he⟩ := Ideal.pi_quotient_surjective F.ideals_coprime f
  refine ⟨e,fun j => ?_⟩
  have hz : Ideal.Quotient.mk (F.localIdeal j) (e - (if j=i then 1 else 0)) = 0 := by
    rw [map_sub,he j]
    change f j - f j = 0
    exact sub_self _
  have hm := (Ideal.Quotient.eq_zero_iff_mem).mp hz
  exact Ideal.mem_span_singleton.mp hm

theorem local_zero_iff (i : I) (p : Polynomial K) :
    F.block i p=0 ↔ F.factor i ∣ p :=
  local_kernel _ _ _ _ (F.exactOrder i) p

theorem local_mul_congr (i : I) (e q p : Polynomial K)
    (he : F.factor i ∣ e-q) : F.block i (p*e)=F.block i (p*q) := by
  apply sub_eq_zero.mp
  rw [← map_sub, ← mul_sub, F.local_zero_iff]
  obtain ⟨d,hd⟩ := he
  refine ⟨p*d, ?_⟩
  rw [hd]
  ring

theorem aggregate_selector (i : I) (p e : Polynomial K)
    (he : ∀ j,F.factor j ∣ e-(if j=i then 1 else 0)) :
    F.aggregate (p*e) = F.block i p := by
  classical
  rw [aggregate_apply]
  calc
    _ = ∑ j, F.block j (p*(if j=i then 1 else 0)) := by
      apply Finset.sum_congr rfl
      intro j _
      exact F.local_mul_congr j e _ p (he j)
    _ = _ := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [hj]
      · simp

/-- The kernel of aggregate alone need not be an ideal. Its Hankel
annihilator tests all polynomial multiples and is exactly the observable
spectral ideal. -/
theorem hankel_annihilator (p : Polynomial K) :
    (∀ q : Polynomial K, F.aggregate (p*q)=0) ↔ F.divisor ∣ p := by
  constructor
  · intro h
    apply (F.divisor_dvd_iff p).mpr
    intro i
    obtain ⟨e,he⟩ := F.exists_selector i
    apply (F.local_zero_iff i p).mp
    rw [← F.aggregate_selector i p e he]
    exact h e
  · intro h q
    rw [aggregate_apply]
    apply Finset.sum_eq_zero
    intro i _
    exact (F.local_zero_iff i _).mpr
      (dvd_trans ((F.divisor_dvd_iff p).mp h i) (dvd_mul_right p q))

/-- The underlying ideal is the intersection of local ideals by CRT. -/
theorem spectral_ideal_eq : (Ideal.span {F.divisor} : Ideal (Polynomial K)) =
    ⨅ i, F.localIdeal i := by
  ext p
  simp only [Ideal.mem_span_singleton, Ideal.mem_iInf, localIdeal]
  exact F.divisor_dvd_iff p

abbrev spectralAlgebra : Type _ := Polynomial K ⧸ Ideal.span {F.divisor}

noncomputable def spectralCRT :
    F.spectralAlgebra ≃+* ((i : I) → Polynomial K ⧸ F.localIdeal i) :=
  (Ideal.quotEquivOfEq F.spectral_ideal_eq).trans
    (Ideal.quotientInfRingEquivPiQuotient F.localIdeal F.ideals_coprime)

end Packet
end InfoGeometry.Canonical.ConfluentSpectralFunctional
