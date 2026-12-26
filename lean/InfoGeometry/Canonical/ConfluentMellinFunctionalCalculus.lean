/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.ArithmeticPronyReconstruction
import InfoGeometry.Canonical.PrimeMellinSeparation

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Canonical.ConfluentMellinFunctionalCalculus
open Polynomial
open scoped BigOperators

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

/-- A nonzero linear term in a local coordinate change preserves the
relative Drazin length. The remaining terms may be arbitrary commuting
higher powers. -/
def reparam (N H : A) (c : K) : A := N * (algebraMap K A c + N*H)

theorem power_constant_remainder (N H : A) (c : K) (j : ℕ) :
    ∃ B : A, (algebraMap K A c+N*H)^j=algebraMap K A (c^j)+N*B := by
  induction j with
  | zero => exact ⟨0,by simp⟩
  | succ j ih =>
    obtain ⟨B,hB⟩ := ih
    refine ⟨algebraMap K A (c^j)*H + B*(algebraMap K A c+N*H),?_⟩
    rw [pow_succ,hB,pow_succ,map_mul]
    have hc : algebraMap K A (c^j)*N=N*algebraMap K A (c^j) :=
      Algebra.commutes (c^j) N
    calc
      _ = algebraMap K A (c^j)*algebraMap K A c +
          (algebraMap K A (c^j)*N)*H +
          N*(B*(algebraMap K A c+N*H)) := by noncomm_ring
      _ = _ := by rw [hc]; noncomm_ring

theorem reparam_power (N H : A) (c : K) (hc : Commute N H) (j : ℕ) :
    reparam N H c ^ j=N^j*(algebraMap K A c+N*H)^j := by
  have hc' : Commute N (algebraMap K A c+N*H) :=
    Commute.add_right (Algebra.commutes c N).symm ((Commute.refl N).mul_right hc)
  exact hc'.mul_pow j

theorem reparam_top (W N H : A) (c : K) (hc : Commute N H) (j : ℕ)
    (hz : W*N^(j+1)=0) :
    W*reparam N H c^j = c^j • (W*N^j) := by
  obtain ⟨B,hB⟩ := power_constant_remainder N H c j
  rw [reparam_power N H c hc,hB,←mul_assoc,mul_add,←mul_assoc (W*N^j) N B,
    mul_assoc W (N^j) N,←pow_succ,hz,zero_mul,add_zero]
  rw [Algebra.algebraMap_eq_smul_one,mul_smul_comm,mul_one]

theorem reparam_exactOrder (W N H : A) (c : K) (hc : c≠0)
    (hcomm : Commute N H) (r : ℕ)
    (hr : DrazinCyclicModule.ExactOrder W N r) :
    DrazinCyclicModule.ExactOrder W (reparam N H c) r := by
  constructor
  · rw [reparam_power N H c hcomm,←mul_assoc,hr.1,zero_mul]
  · intro j hj hzero
    cases r with
    | zero => omega
    | succ r =>
      have htop : W*reparam N H c^r=0 := by
        obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show j≤r by omega)
        rw [hd,pow_add,←mul_assoc,hzero,zero_mul]
      rw [reparam_top W N H c hcomm r hr.1] at htop
      exact (hr.2 r (by omega)) ((smul_eq_zero.mp htop).resolve_left (pow_ne_zero _ hc))

section Mellin
variable {A : Type*} [Ring A] [Algebra ℂ A]
open InfoGeometry.Canonical.PrimeMellinSeparation

/-- The higher polynomial in the transformed nilpotent coordinate. Terms
of degree ≥ k vanish if N^k=0. The explicit linear term is retained also
when k=0 or 1; it acts trivially on those nilpotent blocks. -/
def tailPolynomial (a l : ℂ) (k : ℕ) : Polynomial ℂ :=
  ∑ j ∈ Finset.range (k-2), monomial j (a*l^(j+2)/( (j+2).factorial : ℂ))

def mellinRadical (p : ℕ) (z : ℂ) (N : A) (k : ℕ) : A :=
  let a := node p z
  let l := (Real.log (p : ℝ) : ℂ)
  reparam N (aeval N (tailPolynomial a l k)) (a*l)

theorem tail_commutes (N : A) (a l : ℂ) (k : ℕ) :
    Commute N (aeval N (tailPolynomial a l k)) := by
  change N*aeval N (tailPolynomial a l k)=aeval N (tailPolynomial a l k)*N
  simpa only [map_mul,aeval_X] using
    congrArg (fun q : Polynomial ℂ => aeval N q) (mul_comm X (tailPolynomial a l k))

theorem mellin_exactOrder {p : ℕ} (hp : p.Prime) (z : ℂ)
    (W N : A) (k r : ℕ) (h : DrazinCyclicModule.ExactOrder W N r) :
    DrazinCyclicModule.ExactOrder W (mellinRadical p z N k) r := by
  unfold mellinRadical
  apply reparam_exactOrder
  · apply mul_ne_zero (node_ne_zero p z)
    exact_mod_cast (log_prime_pos hp).ne'
  · exact tail_commutes _ _ _ _
  · exact h

variable {I : Type*} [Fintype I]

/-- All orders survive the arithmetic coordinate change. The prime is
required to separate the reduced support; the preceding arithmetic
separation theorem provides such primes for finite distinct labels. -/
def mellinPacket (p : ℕ) (hp : p.Prime) (z : I → ℂ)
    (hsep : Function.Injective (fun i => node p (z i)))
    (W N : I → A) (k r : I → ℕ)
    (hr : ∀ i,DrazinCyclicModule.ExactOrder (W i) (N i) (r i)) :
    ConfluentSpectralFunctional.Packet ℂ A I where
  node i := node p (z i)
  distinct := hsep
  seed := W
  radical i := mellinRadical p (z i) (N i) (k i)
  order := r
  exactOrder i := mellin_exactOrder hp (z i) (W i) (N i) (k i) (r i) (hr i)

theorem exists_mellinPacket (z : I → ℂ) (hz : Function.Injective z)
    (W N : I → A) (k r : I → ℕ)
    (hr : ∀ i,DrazinCyclicModule.ExactOrder (W i) (N i) (r i)) (L : ℕ) :
    ∃ (p : ℕ) (hp : p.Prime) (hs : Function.Injective (fun i => node p (z i))),
      L ≤ p ∧ (mellinPacket p hp z hs W N k r hr).length=∑ i,r i := by
  obtain ⟨p,hL,hp,hs⟩ := exists_separating_prime z hz L
  exact ⟨p,hp,hs,hL,rfl⟩

end Mellin
end InfoGeometry.Canonical.ConfluentMellinFunctionalCalculus
