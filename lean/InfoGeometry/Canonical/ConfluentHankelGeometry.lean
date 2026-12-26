/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.ConfluentMellinFunctionalCalculus
import InfoGeometry.Canonical.SpectralJetScheme

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Canonical.ConfluentHankelGeometry
open Polynomial ConfluentSpectralFunctional ArithmeticPronyReconstruction AlgebraicGeometry
open scoped BigOperators

variable {K A I : Type*} [Field K] [Ring A] [Algebra K A] [Fintype I]
variable (F : ConfluentSpectralFunctional.Packet K A I)

/-- Finite Hankel response embeds the observable scheme, even if the image
of a single aggregate polynomial response has smaller dimension. -/
def hankel : Polynomial K →ₗ[K] (Fin F.length → A) where
  toFun p m := F.aggregate (p*X^(m.val+1))
  map_add' p q := by funext m; simp [add_mul,map_add]
  map_smul' c p := by funext m; simp [map_smul]

theorem hankel_ker (h : ∀ i,F.node i≠0) :
    (hankel F).ker = (Ideal.span {F.divisor} : Ideal (Polynomial K)).restrictScalars K := by
  classical
  ext p
  change hankel F p=0 ↔ p ∈ (Ideal.span {F.divisor} : Ideal (Polynomial K))
  rw [Ideal.mem_span_singleton,← Packet.finite_hankel_kernel F h]
  constructor
  · intro hp m hm
    exact congrFun hp ⟨m,hm⟩
  · intro hp
    funext m
    exact hp m.val m.isLt

def realization (h : ∀ i,F.node i≠0) :
    F.spectralAlgebra ≃ₗ[K] LinearMap.range (hankel F) := by
  let P : Ideal (Polynomial K) := Ideal.span {F.divisor}
  have e1 : (Polynomial K ⧸ P.restrictScalars K) ≃ₗ[K] LinearMap.range (hankel F) :=
    (Submodule.quotEquivOfEq _ _ (hankel_ker F h).symm).trans (hankel F).quotKerEquivRange
  have e2 : (Polynomial K ⧸ P) ≃ₗ[K] (Polynomial K ⧸ P.restrictScalars K) :=
    (Submodule.Quotient.restrictScalarsEquiv K P).symm
  exact e2.trans e1

theorem algebra_finrank : Module.finrank K F.spectralAlgebra = F.length := by
  classical
  change Module.finrank K (AdjoinRoot F.divisor) = F.length
  rw [(AdjoinRoot.powerBasis' F.divisor_monic).finrank, AdjoinRoot.powerBasis'_dim,
    F.divisor_degree]

theorem hankel_finrank (h : ∀ i,F.node i≠0) :
    Module.finrank K (LinearMap.range (hankel F))=F.length := by
  rw [← (realization F h).finrank_eq,algebra_finrank]

def grassmannPoint (h : ∀ i,F.node i≠0) :
    SpectralJetScheme.GrassmannPoint (K:=K) (A:=Fin F.length → A) F.length :=
  ⟨LinearMap.range (hankel F),hankel_finrank F h⟩

/-- An actual native affine scheme, with its coordinate CRT equivalence
in ConfluentSpectralFunctional.Packet.spectralCRT. -/
def observableScheme : AlgebraicGeometry.Scheme :=
  Spec (CommRingCat.of F.spectralAlgebra)

/-- All finite Hankel coefficients are actual moments, not free parameters. -/
theorem hankel_monomial (j : ℕ) (m : Fin F.length) :
    hankel F (X^j) m=Packet.moment F (j+m.val+1) := by
  change F.aggregate (X^j*X^(m.val+1))=F.aggregate (X^(j+m.val+1))
  rw [← pow_add, add_assoc]

/-- A packet with polynomial coefficients of degree ≤ R uses only
moments 1..2R in the Prony window. -/
theorem hankel_coefficients (p : Polynomial K) (m : Fin F.length) :
    hankel F p m =
      ∑ j ∈ Finset.range (p.natDegree+1), p.coeff j • Packet.moment F (j+m.val+1) := by
  have hd : p.degree < ((p.natDegree+1 : ℕ) : WithBot ℕ) := by
    exact lt_of_le_of_lt (by exact degree_le_natDegree) (by exact_mod_cast Nat.lt_succ_self p.natDegree)
  calc
    _ = hankel F (∑ j ∈ Finset.range (p.natDegree+1),monomial j (p.coeff j)) m := by
      rw [← low_degree_expansion p _ hd]
    _ = _ := by
      rw [map_sum]
      simp only [Finset.sum_apply,← smul_X_eq_monomial,map_smul,Pi.smul_apply,hankel_monomial]

/-- Independently weighted packet; the observation is still the sum of
all jet contributions, without any individual jet-order channel. -/
def weighted (v : I → K) : Polynomial K →ₗ[K] A :=
  ∑ i, v i • F.block i

theorem weighted_apply (v : I → K) (p : Polynomial K) :
    weighted F v p=∑ i,v i • F.block i p := by
  simp [weighted,LinearMap.sum_apply]

theorem weighted_annihilates (v : I → K) (q : Polynomial K) :
    weighted F v (F.divisor*q)=0 := by
  classical
  rw [weighted_apply]
  apply Finset.sum_eq_zero
  intro i _
  have hzero : F.block i (F.divisor * q) = 0 :=
    (F.local_zero_iff i (F.divisor * q)).mpr
      (dvd_trans ((F.divisor_dvd_iff F.divisor).mp (dvd_refl _) i) (dvd_mul_right _ _))
  rw [hzero, smul_zero]

def sample (m : Fin F.length) : (I → K) →ₗ[K] A where
  toFun v := ∑ i,v i • F.block i (X^(m.val+1))
  map_add' v w := by simp [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' a v := by
    simp [Pi.smul_apply,smul_smul,Finset.smul_sum]

theorem sample_eq (m : Fin F.length) (v : I → K) :
    sample F m v=weighted F v (X^(m.val+1)) := by
  rw [weighted_apply]
  rfl

theorem exact_sample_kernel (h : ∀ i,F.node i≠0) (v : I → K) :
    (∀ m,sample F m v=0) ↔ ∀ i,v i • F.seed i=0 := by
  classical
  constructor
  · intro hs i
    have hz : ∀ p,weighted F v p=0 := positive_samples_zero
      (weighted F v) F.divisor F.divisor_monic (Packet.constant_nonzero F h)
      (weighted_annihilates F v) (by
        intro m hm
        have h' : m<F.length := by simpa only [F.divisor_degree] using hm
        rw [← sample_eq F ⟨m,h'⟩ v]
        exact hs _)
    obtain ⟨e,he⟩ := F.exists_selector i
    have hh := hz e
    rw [weighted_apply] at hh
    have hsum : (∑ j,v j • F.block j e)=v i • F.seed i := by
      calc
        _ = ∑ j,v j • F.block j (if j=i then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro j _
          congr 1
          have hlocal := F.local_mul_congr j e _ 1 (he j)
          simpa only [one_mul] using hlocal
        _ = _ := by
          rw [Finset.sum_eq_single i]
          · simp [ConfluentSpectralFunctional.Packet.block,localResponse,
              DrazinCyclicModule.synthesis_apply]
          · intro j _ hj
            simp [hj]
          · simp
    rw [hsum] at hh
    exact hh
  · intro hseed m
    change (∑ i,v i • F.block i (X^(m.val+1)))=0
    apply Finset.sum_eq_zero
    intro i _
    change v i • (F.seed i * aeval (algebraMap K A (F.node i)+F.radical i) (X^(m.val+1)))=0
    rw [← smul_mul_assoc,hseed i,zero_mul]

end InfoGeometry.Canonical.ConfluentHankelGeometry
