/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.ConfluentSpectralFunctional

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Canonical.ArithmeticPronyReconstruction
open Polynomial ConfluentSpectralFunctional
open scoped BigOperators

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Every polynomial of degree < d is a sum of the first d monomials,
including the zero polynomial when d=0. -/
theorem low_degree_expansion (p : Polynomial K) (d : ℕ)
    (hp : p.degree < (d : WithBot ℕ)) :
    p = ∑ n ∈ Finset.range d, monomial n (p.coeff n) := by
  classical
  ext n
  conv_rhs => rw [← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, coeff_monomial, Finsupp.single_apply]
  by_cases hn : n < d
  · simp [hn]
  · have hz := (degree_lt_iff_coeff_zero p d).mp hp n (Nat.le_of_not_gt hn)
    simp [hn, hz]

/-- A functional annihilating the multiples of a monic polynomial is
completely determined by its first degree-many samples. -/
theorem finite_samples_zero (L : Polynomial K →ₗ[K] V) (P : Polynomial K)
    (hm : P.Monic) (hann : ∀ q,L (P*q)=0)
    (hs : ∀ m<P.natDegree,L (X^m)=0) : ∀ p,L p=0 := by
  intro p
  let q := p %ₘ P
  have hd : q.degree < (P.natDegree : WithBot ℕ) := by
    rw [← degree_eq_natDegree hm.ne_zero]
    exact degree_modByMonic_lt p hm
  have hq : L q=0 := by
    rw [low_degree_expansion q P.natDegree hd, map_sum]
    apply Finset.sum_eq_zero
    intro n hn
    rw [← smul_X_eq_monomial, map_smul, hs n (Finset.mem_range.mp hn), smul_zero]
  calc
    L p = L (q + P*(p /ₘ P)) := by
      dsimp [q]
      rw [modByMonic_add_div]
    _ = 0 := by rw [map_add,hq,hann,zero_add]

/-- Positive powers suffice when zero is not a node. Use
P = X * P.divX + C(P.coeff 0) to obtain the missing zeroth sample. -/
theorem positive_samples_zero (L : Polynomial K →ₗ[K] V) (P : Polynomial K)
    (hm : P.Monic) (h0 : P.coeff 0 ≠ 0) (hP : ∀ q,L (P*q)=0)
    (hs : ∀ m<P.natDegree,L (X^(m+1))=0) : ∀ p,L p=0 := by
  let T : Polynomial K →ₗ[K] V := {
    toFun := fun p => L (X*p)
    map_add' := by intro p q; rw [mul_add,map_add]
    map_smul' := by intro c p; simp }
  have hT : ∀ q,T (P*q)=0 := by
    intro q
    change L (X*(P*q))=0
    rw [show X*(P*q)=P*(X*q) by ring,hP]
  have hS : ∀ m<P.natDegree,T (X^m)=0 := by
    intro m hm'
    change L (X*X^m)=0
    rw [← pow_succ']
    exact hs m hm'
  have hz := finite_samples_zero T P hm hT hS
  intro p
  have h := hP p
  rw [← X_mul_divX_add P,add_mul,mul_assoc,map_add] at h
  have hx : L (X*(P.divX*p))=0 := hz _
  rw [hx,zero_add] at h
  have hc : L (C (P.coeff 0)*p)=P.coeff 0 • L p := by
    rw [← smul_eq_C_mul,map_smul]
  rw [hc] at h
  exact (smul_eq_zero.mp h).resolve_left h0

variable {A I : Type*} [Ring A] [Algebra K A] [Fintype I] [DecidableEq I]

namespace Packet
variable (F : ConfluentSpectralFunctional.Packet K A I)

/-- Combined samples: all local jet orders are observed together. -/
def moment (m : ℕ) : A := F.aggregate (X^m)

theorem moment_formula (m : ℕ) :
    moment F m = ∑ i, F.seed i * (algebraMap K A (F.node i)+F.radical i)^m := by
  simp [moment,ConfluentSpectralFunctional.Packet.aggregate_apply,
    ConfluentSpectralFunctional.Packet.block,localResponse,
    DrazinCyclicModule.synthesis_apply]

omit [DecidableEq I] in
theorem constant_nonzero (h : ∀ i,F.node i≠0) : F.divisor.coeff 0≠0 := by
  classical
  rw [Polynomial.coeff_zero_eq_eval_zero, ConfluentSpectralFunctional.Packet.divisor, eval_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  simp [ConfluentSpectralFunctional.Packet.factor,localFactor,h i]

/-- Multiplication of the testing polynomial is the Hankel shift. The
positive window of length R suffices to test the full recurrence ideal. -/
theorem finite_hankel_kernel (h : ∀ i,F.node i≠0) (p : Polynomial K) :
    (∀ m<F.length,F.aggregate (p*X^(m+1))=0) ↔ F.divisor ∣ p := by
  constructor
  · intro hs
    let L : Polynomial K →ₗ[K] A := {
      toFun := fun q => F.aggregate (p*q)
      map_add' := by intro q r; rw [mul_add,map_add]
      map_smul' := by intro c q; simp }
    have ha : ∀ q,L (F.divisor*q)=0 := by
      intro q
      change F.aggregate (p*(F.divisor*q))=0
      rw [show p*(F.divisor*q)=F.divisor*(p*q) by ring]
      exact (F.hankel_annihilator F.divisor).mpr (dvd_refl _) _
    have hb : ∀ m<F.divisor.natDegree,L (X^(m+1))=0 := by
      intro m hm
      have hm' : m < F.length := by simpa only [F.divisor_degree] using hm
      exact hs m hm'
    exact (F.hankel_annihilator p).mp
      (positive_samples_zero L F.divisor F.divisor_monic (constant_nonzero F h) ha hb)
  · intro hp m _
    exact (F.hankel_annihilator p).mpr hp _

/-- Prony uniqueness: a monic polynomial of degree ≤ R satisfying the
finite Hankel constraints must be the exact divisor. -/
theorem prony_unique (h : ∀ i,F.node i≠0) (p : Polynomial K)
    (hp : p.Monic) (hd : p.natDegree ≤ F.length)
    (hr : ∀ m<F.length,F.aggregate (p*X^(m+1))=0) : p=F.divisor := by
  have hv := (finite_hankel_kernel F h p).mp hr
  exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le F.divisor_monic hp hv
    (by simpa only [F.divisor_degree] using hd)

/-- Any second functional obeying the same divisor and matching the first
R positive samples is equal on all polynomials. -/
theorem reconstruction_unique (h : ∀ i,F.node i≠0)
    (L : Polynomial K →ₗ[K] A) (ha : ∀ q,L (F.divisor*q)=0)
    (hs : ∀ m<F.length,L (X^(m+1))=moment F (m+1)) : L=F.aggregate := by
  have hz := positive_samples_zero (L-F.aggregate) F.divisor F.divisor_monic
    (constant_nonzero F h)
    (by intro q; change L (F.divisor*q)-F.aggregate (F.divisor*q)=0
        rw [ha,(F.hankel_annihilator F.divisor).mpr (dvd_refl _) q,sub_self])
    (by intro m hm; change L (X^(m+1))-F.aggregate (X^(m+1))=0
        have h' : m<F.length := by simpa only [F.divisor_degree] using hm
        rw [hs m h']; exact sub_self _)
  have hzero : L-F.aggregate=0 := by
    apply LinearMap.ext
    intro p
    exact hz p
  exact sub_eq_zero.mp hzero

end Packet
end InfoGeometry.Canonical.ArithmeticPronyReconstruction
