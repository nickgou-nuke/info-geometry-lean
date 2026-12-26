/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Physics.ChiralHodgeDrazinBerezinianLocalIndex
import InfoGeometry.Canonical.FiniteTomitaKuboMori

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Physics.PolarizedChiralCurvatureGram
open InfoGeometry.Canonical
open InfoGeometry.Physics.ChiralHodgeDiracDrazinBerezinianBridge
open InfoGeometry.Physics.ChiralHodgeDrazinBerezinianLocalIndex
open ChiralHodgeDrazinTriple FiniteTomitaKuboMori FaithfulModularDrazin
open KleinEquivariantMaurerCartan KleinPinSpectralEquivariance
open GradedModularKuboCurvature Matrix
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Retain the operator before taking the signed chiral trace. -/
def chiralFeature (T : ChiralHodgeDrazinTriple ι)
    (A B : Matrix ι ι ℝ) (j : ℕ) : Matrix ι ι ℝ :=
  T.Γ*T.peirceCurvature A B*T.N^j*T.Q

theorem feature_trace (T : ChiralHodgeDrazinTriple ι)
    (A B : Matrix ι ι ℝ) (j : ℕ) :
    (chiralFeature T A B j).trace=chiralCurvatureMoment T A B j := rfl

theorem feature_truncation (T : ChiralHodgeDrazinTriple ι)
    (A B : Matrix ι ι ℝ) (j : ℕ) (hj : T.k ≤ j) :
    chiralFeature T A B j=0 := by
  unfold chiralFeature
  rw [mul_assoc (T.Γ*T.peirceCurvature A B),T.radical_power_truncation j hj,mul_zero]

theorem feature_swap (T : ChiralHodgeDrazinTriple ι)
    (A B : Matrix ι ι ℝ) (j : ℕ) :
    chiralFeature T B A j= -chiralFeature T A B j := by
  have h : T.peirceCurvature B A = -T.peirceCurvature A B := by
    rw [T.peirceCurvature_eq,T.peirceCurvature_eq]
    abel
  unfold chiralFeature
  rw [h,Matrix.mul_neg,Matrix.neg_mul,Matrix.neg_mul]

theorem feature_transport (T S : ChiralHodgeDrazinTriple ι)
    (U : (Matrix ι ι ℝ)ˣ) (A B : Matrix ι ι ℝ)
    (hD : S.D=transport U T.D) (hQ : S.Q=transport U T.Q)
    (hΓ : S.Γ=transport U T.Γ) (j : ℕ) :
    chiralFeature S (transport U A) (transport U B) j =
      transport U (chiralFeature T A B j) := by
  have hN : S.N=transport U T.N := by
    unfold N
    rw [hD,hQ,transport_product]
  have hΩ : S.peirceCurvature (transport U A) (transport U B)=
      transport U (T.peirceCurvature A B) := by
    unfold peirceCurvature
    rw [hQ,transport_compressed_curvature]
  unfold chiralFeature
  rw [hΓ,hN,hQ,hΩ,← transport_pow,transport_product,transport_product,transport_product]

/-- Use the existing native finite modular susceptibility, not a scalar
substitute for the logarithmic mean. -/
theorem kubo_pair_drazin (p : ι → ℝ) (X Y : Matrix ι ι ℝ) :
    kuboPair p X Y = ∑ ij : Mode ι, flatten X ij *
      ((rightWeight p * ((generatorDrazin p).inverse *
        (delta p - 1) + (generatorDrazin p).radical)) *ᵥ flatten Y) ij := by
  rw [← kubo_drazin_correspondence]
  rw [← kubo_flatten]
  rfl

omit [DecidableEq ι] in
theorem pair_zero_right (p : ι → ℝ) (X : Matrix ι ι ℝ) :
    kuboPair p X 0=0 := by
  simp [kuboPair,hsPair,kuboAction]

omit [DecidableEq ι] in
theorem pair_neg_right (p : ι → ℝ) (X Y : Matrix ι ι ℝ) :
    kuboPair p X (-Y)= -kuboPair p X Y := by
  unfold kuboPair hsPair
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro ij _
  simp [kuboAction]

omit [DecidableEq ι] in
theorem pair_add_right (p : ι → ℝ) (X Y Z : Matrix ι ι ℝ) :
    kuboPair p X (Y+Z)=kuboPair p X Y+kuboPair p X Z := by
  unfold kuboPair hsPair
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ij _
  simp only [kuboAction,Matrix.of_apply,Matrix.add_apply]
  rw [mul_add, mul_add]

omit [DecidableEq ι] in
theorem pair_smul_right (p : ι → ℝ) (X Y : Matrix ι ι ℝ) (a : ℝ) :
    kuboPair p X (a • Y)=a*kuboPair p X Y := by
  unfold kuboPair hsPair
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ij _
  simp only [kuboAction,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul]
  rw [mul_left_comm _ a, mul_left_comm _ a]

theorem pair_neg_left (p : ι → ℝ) (X Y : Matrix ι ι ℝ) :
    kuboPair p (-X) Y= -kuboPair p X Y := by
  rw [kubo_pair_symm p (-X) Y,pair_neg_right,kubo_pair_symm p Y X]

theorem pair_nonneg (p : ι → ℝ) (hp : ∀ i, 0 < p i) (X : Matrix ι ι ℝ) :
    0 ≤ kuboPair p X X := by
  by_cases h : X=0
  · rw [h,pair_zero_right]
  · exact (kubo_pair_positive p hp X h).le

theorem pair_self_eq_zero_iff (p : ι → ℝ) (hp : ∀ i, 0 < p i) (X : Matrix ι ι ℝ) :
    kuboPair p X X=0 ↔ X=0 := by
  constructor
  · intro h
    by_contra hn
    exact (ne_of_gt (kubo_pair_positive p hp X hn)) h
  · intro h
    rw [h,pair_zero_right]

variable {I : Type*} [Fintype I]

def synthesis (F : I → Matrix ι ι ℝ) (v : I → ℝ) : Matrix ι ι ℝ :=
  ∑ i, v i • F i

omit [Fintype ι] [DecidableEq ι] in
theorem synthesis_sub (F : I → Matrix ι ι ℝ) (v w : I → ℝ) :
    synthesis F (v-w)=synthesis F v-synthesis F w := by
  simp only [synthesis,Pi.sub_apply,sub_smul,Finset.sum_sub_distrib]

omit [Fintype ι] [DecidableEq ι] in
theorem synthesis_neg (F : I → Matrix ι ι ℝ) (v : I → ℝ) :
    synthesis F (-v)= -synthesis F v := by
  simp only [synthesis,Pi.neg_apply,neg_smul,Finset.sum_neg_distrib]

omit [Fintype ι] [DecidableEq ι] in
theorem synthesis_feature_neg (F : I → Matrix ι ι ℝ) (v : I → ℝ) :
    synthesis (fun i => -F i) v= -synthesis F v := by
  simp only [synthesis,smul_neg,Finset.sum_neg_distrib]

def gram (p : ι → ℝ) (F : I → Matrix ι ι ℝ) : Matrix I I ℝ :=
  Matrix.of fun i j => kuboPair p (F i) (F j)

def gramForm (p : ι → ℝ) (F : I → Matrix ι ι ℝ) (v w : I → ℝ) : ℝ :=
  kuboPair p (synthesis F v) (synthesis F w)

theorem pair_smul_left (p : ι → ℝ) (X Y : Matrix ι ι ℝ) (a : ℝ) :
    kuboPair p (a • X) Y=a*kuboPair p X Y := by
  rw [kubo_pair_symm p (a • X) Y,pair_smul_right,kubo_pair_symm p Y X]

omit [DecidableEq ι] in
theorem pair_sum_right {J : Type*} (p : ι → ℝ) (X : Matrix ι ι ℝ)
    (F : J → Matrix ι ι ℝ) (s : Finset J) :
    kuboPair p X (∑ j ∈ s, F j)=∑ j ∈ s, kuboPair p X (F j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pair_zero_right]
  | insert j s hj ih => rw [Finset.sum_insert hj,Finset.sum_insert hj,pair_add_right,ih]

theorem pair_sum_left {J : Type*} (p : ι → ℝ) (X : Matrix ι ι ℝ)
    (F : J → Matrix ι ι ℝ) (s : Finset J) :
    kuboPair p (∑ j ∈ s, F j) X=∑ j ∈ s, kuboPair p (F j) X := by
  rw [kubo_pair_symm p _ X,pair_sum_right]
  apply Finset.sum_congr rfl
  intro j _
  exact kubo_pair_symm p X (F j)

theorem gramForm_eq_matrix (p : ι → ℝ) (F : I → Matrix ι ι ℝ)
    (v w : I → ℝ) :
    gramForm p F v w=∑ i, ∑ j, v i*gram p F i j*w j := by
  unfold gramForm synthesis
  rw [pair_sum_left]
  apply Finset.sum_congr rfl
  intro i _
  rw [pair_sum_right]
  apply Finset.sum_congr rfl
  intro j _
  rw [pair_smul_left,pair_smul_right]
  change v i*(w j*kuboPair p (F i) (F j))=v i*kuboPair p (F i) (F j)*w j
  ring

omit [Fintype I] in
theorem gram_symmetric (p : ι → ℝ) (F : I → Matrix ι ι ℝ) :
    (gram p F)ᵀ=gram p F := by
  ext i j
  exact kubo_pair_symm p (F j) (F i)

theorem gram_nonnegative (p : ι → ℝ) (hp : ∀ i, 0 < p i)
    (F : I → Matrix ι ι ℝ) (v : I → ℝ) :
    0 ≤ gramForm p F v v :=
  pair_nonneg p hp (synthesis F v)

theorem gram_kernel (p : ι → ℝ) (hp : ∀ i, 0 < p i)
    (F : I → Matrix ι ι ℝ) (v : I → ℝ) :
    gramForm p F v v=0 ↔ synthesis F v=0 :=
  pair_self_eq_zero_iff p hp _

theorem gram_strict (p : ι → ℝ) (hp : ∀ i, 0 < p i)
    (F : I → Matrix ι ι ℝ) (hinj : Function.Injective (synthesis F))
    (v : I → ℝ) (hv : v≠0) : 0 < gramForm p F v v := by
  apply kubo_pair_positive p hp
  intro h
  apply hv
  apply hinj
  simpa [synthesis] using h

omit [Fintype I] in
/-- This positive Gram is unchanged by simultaneous reversal of the
curvature orientation, unlike the signed linear trace. -/
theorem gram_feature_neg (p : ι → ℝ) (F : I → Matrix ι ι ℝ) :
    gram p (fun i => -F i)=gram p F := by
  ext i j
  change kuboPair p (-F i) (-F j)=kuboPair p (F i) (F j)
  rw [pair_neg_left,pair_neg_right,neg_neg]

def curvatureGram (p : ι → ℝ) (T : ChiralHodgeDrazinTriple ι)
    (A B : Matrix ι ι ℝ) (j : I → ℕ) : Matrix I I ℝ :=
  gram p (fun i => chiralFeature T A B (j i))

omit [Fintype I] in
theorem curvatureGram_swap (p : ι → ℝ) (T : ChiralHodgeDrazinTriple ι)
    (A B : Matrix ι ι ℝ) (j : I → ℕ) :
    curvatureGram p T B A j=curvatureGram p T A B j := by
  unfold curvatureGram
  have h : (fun i => chiralFeature T B A (j i)) = (fun i => -chiralFeature T A B (j i)) := by
    funext i; exact feature_swap T A B (j i)
  rw [h, gram_feature_neg]

/-- Every nonzero signed moment remains detectable in the polarized
diagonal susceptibility; the converse is not asserted. -/
theorem nonzero_moment_detected (p : ι → ℝ) (hp : ∀ i, 0 < p i)
    (T : ChiralHodgeDrazinTriple ι) (A B : Matrix ι ι ℝ) (j : ℕ)
    (hm : chiralCurvatureMoment T A B j≠0) :
    0 < kuboPair p (chiralFeature T A B j) (chiralFeature T A B j) := by
  apply kubo_pair_positive p hp
  intro h
  apply hm
  rw [← feature_trace,h,Matrix.trace_zero]

end InfoGeometry.Physics.PolarizedChiralCurvatureGram
