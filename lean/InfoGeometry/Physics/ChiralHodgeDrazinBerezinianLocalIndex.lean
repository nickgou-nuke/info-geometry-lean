/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Physics.ChiralHodgeDiracDrazinBerezinianBridge
import InfoGeometry.Canonical.KleinRelativeWeilDescent
import InfoGeometry.Canonical.WeilPrimeDistribution
import InfoGeometry.Canonical.KleinBerezinianVectorBundleCore

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Physics.ChiralHodgeDrazinBerezinianLocalIndex
open InfoGeometry.Canonical
open InfoGeometry.Physics.ChiralHodgeDiracDrazinBerezinianBridge
open ChiralHodgeDrazinTriple DrazinPeirceSpectralResolvent
open GradedSpectralResolvent ChiralHodgeIndexTrace
open CurvatureDrazinSpectralJet DrazinDiracJet
open KleinEquivariantMaurerCartan GradedModularKuboCurvature
open KleinPinSpectralEquivariance KleinPresentedGroup KleinGlobalBerezinianDescent
open KleinPinProjectiveLift KleinBerezinianCocycle KleinPinMultiplierComparison
open CategoryTheory groupCohomology Matrix
open scoped BigOperators SchwartzMap

section LocalIndex
variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- Rectangular supersymmetric partner Laplacians have the same normalized
determinant, by native Mathlib's Weinstein–Aronszajn identity. -/
theorem normalized_partner_det (B : Matrix α β ℝ) (C : Matrix β α ℝ) (t : ℝ) :
    (1-t • (B*C)).det=(1-t • (C*B)).det := by
  simpa only [Matrix.smul_mul, Matrix.mul_smul] using
    (Matrix.det_one_sub_mul_comm (t • B) C)

omit [DecidableEq β] in
theorem partner_spectralDet (B : Matrix α β ℝ) (C : Matrix β α ℝ) (z : ℝ) (hz : z ≠ 0) :
    spectralDet (B*C) z = z^(Fintype.card α) * (1-z⁻¹ • (B*C)).det := by
  unfold spectralDet pencil
  rw [← Matrix.det_smul]
  congr 1
  rw [smul_sub,smul_smul,mul_inv_cancel₀ hz,one_smul]

theorem partner_berezinian (B : Matrix α β ℝ) (C : Matrix β α ℝ) (z : ℝ)
    (hz : z ≠ 0) (ho : spectralDet (C*B) z ≠ 0) :
    spectralBerezinian (B*C) (C*B) z =
      z^(Fintype.card α) / z^(Fintype.card β) := by
  unfold spectralBerezinian
  rw [partner_spectralDet B C z hz,partner_spectralDet C B z hz,
    normalized_partner_det B C z⁻¹]
  have hn : (1-z⁻¹ • (C*B)).det ≠ 0 := by
    rw [partner_spectralDet C B z hz] at ho
    exact (mul_ne_zero_iff.mp ho).2
  field_simp [hz,hn]

theorem hodge_block_square (T : ChiralHodgeDrazinTriple (α ⊕ β))
    (B : Matrix α β ℝ) (C : Matrix β α ℝ)
    (hD : T.D=fromBlocks 0 B C 0) :
    T.hodgeLaplacian=fromBlocks (B*C) 0 0 (C*B) := by
  unfold hodgeLaplacian
  rw [hD,Matrix.fromBlocks_multiply]
  simp

/-- On the regular real locus the actual log Berezinian derivative is
the localized chiral index divided by z. -/
theorem chiral_hodge_berezinian_local_index (T : ChiralHodgeDrazinTriple (α ⊕ β))
    (B : Matrix α β ℝ) (C : Matrix β α ℝ) (hΓ : T.Γ=grading)
    (z : ℝ) (hz : z ≠ 0)
    (CO : InverseCertificate (pencil (C*B) z)) :
    HasDerivAt (fun t => Real.log (spectralBerezinian (B*C) (C*B) t))
      (z⁻¹*(T.Γ*T.Q).trace) z := by
  have hidx : (T.Γ*T.Q).trace=(Fintype.card α : ℝ)-(Fintype.card β : ℝ) := by
    rw [← T.index_localization,hΓ,grading_trace]
  rw [hidx]
  have hd := ((Real.hasDerivAt_log hz).const_mul
    ((Fintype.card α : ℝ)-(Fintype.card β : ℝ)))
  rw [mul_comm] at hd
  apply hd.congr_of_eventuallyEq
  have eo := (spectralDet_deriv (C*B) z CO).continuousAt.eventually_ne CO.det_ne_zero
  have ez := continuousAt_id.eventually_ne hz
  filter_upwards [eo,ez] with t ht ht0
  change t ≠ 0 at ht0
  rw [partner_berezinian B C t ht0 ht,Real.log_div (pow_ne_zero _ ht0) (pow_ne_zero _ ht0),
    Real.log_pow,Real.log_pow]
  ring

theorem local_index_resolvent (T : ChiralHodgeDrazinTriple (α ⊕ β))
    (B : Matrix α β ℝ) (C : Matrix β α ℝ) (hΓ : T.Γ=grading)
    (z : ℝ) (hz : z ≠ 0)
    (CE : InverseCertificate (pencil (B*C) z))
    (CO : InverseCertificate (pencil (C*B) z)) :
    GradedSpectralResolvent.supertrace CE.inverse CO.inverse =
      z⁻¹ * (T.Γ*T.Q).trace :=
  (real_logBer_deriv (B*C) (C*B) z CE CO).unique
    (chiral_hodge_berezinian_local_index T B C hΓ z hz CO)

end LocalIndex

section Jets
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (T : ChiralHodgeDrazinTriple ι)

/-- The Berezinian curvature weight inserts chirality before taking trace. -/
def chiralCurvatureMoment (A B : Matrix ι ι ℝ) (j : ℕ) : ℝ :=
  (T.Γ*T.peirceCurvature A B*T.N^j*T.Q).trace

def chiralCurvatureJet (A B : Matrix ι ι ℝ) : 𝓢'(ℝ, ℂ) :=
  jet (fun j => (chiralCurvatureMoment T A B j : ℂ)) T.k

theorem chiral_curvature_truncation (A B : Matrix ι ι ℝ) (j : ℕ) (hj : T.k ≤ j) :
    chiralCurvatureMoment T A B j=0 := by
  unfold chiralCurvatureMoment
  rw [mul_assoc (T.Γ*T.peirceCurvature A B),T.radical_power_truncation j hj,mul_zero,Matrix.trace_zero]

theorem chiral_curvature_jet_apply (A B : Matrix ι ι ℝ) (f : 𝓢(ℝ, ℂ)) :
    chiralCurvatureJet T A B f =
      ∑ j ∈ Finset.range T.k, (chiralCurvatureMoment T A B j : ℂ) *
        (testDerivative j f 0 / (j.factorial : ℂ)) := jet_apply _ _ _

theorem chiral_curvature_jet_eq_weighted (A B : Matrix ι ι ℝ) :
    chiralCurvatureJet T A B = weightedJet T.D T.D_D (T.Γ*T.peirceCurvature A B) := by
  unfold chiralCurvatureJet weightedJet
  change jet (fun j => (chiralCurvatureMoment T A B j : ℂ)) T.k =
    jet (fun j => (chiralCurvatureMoment T A B j : ℂ)) (T.k+1)
  unfold jet
  rw [Finset.sum_range_succ]
  simp only [chiral_curvature_truncation T A B T.k le_rfl,Complex.ofReal_zero,mul_zero,zero_div]
  ext f
  simp

theorem chiral_curvature_resolvent (A B : Matrix ι ι ℝ) (z : ℝ) :
    (T.Γ*T.peirceCurvature A B*radicalResolvent T.D T.D_D z).trace =
      ∑ j ∈ Finset.range T.k, z⁻¹^(j+1)*chiralCurvatureMoment T A B j := by
  rw [weighted_radical_resolvent]
  change (∑ j ∈ Finset.range (T.k+1), z⁻¹^(j+1)*chiralCurvatureMoment T A B j)=_
  rw [Finset.sum_range_succ,chiral_curvature_truncation T A B T.k le_rfl,mul_zero,add_zero]

theorem curvature_even (A B : Matrix ι ι ℝ) (hA : Commute T.Γ A) (hB : Commute T.Γ B) :
    Commute T.Γ (T.peirceCurvature A B) := by
  rw [T.peirceCurvature_eq]
  exact ((((T.Γ_comm_Q.mul_right hB).mul_right T.Γ_comm_P).mul_right hA).mul_right T.Γ_comm_Q).sub_right
    ((((T.Γ_comm_Q.mul_right hA).mul_right T.Γ_comm_P).mul_right hB).mul_right T.Γ_comm_Q)

theorem radical_odd : T.Γ*T.N= -(T.N*T.Γ) := by
  unfold N
  rw [← mul_assoc,T.Γ_anticomm_D,Matrix.neg_mul,mul_assoc,T.Γ_comm_Q.eq,← mul_assoc]

theorem radical_square_even : Commute T.Γ (T.N*T.N) := by
  change T.Γ*(T.N*T.N)=(T.N*T.N)*T.Γ
  rw [← mul_assoc,radical_odd,Matrix.neg_mul,mul_assoc,radical_odd,Matrix.mul_neg,neg_neg,← mul_assoc]

/-- Even curvature probes see no odd Dirac jets, even with nilpotent radicals. -/
theorem chiral_curvature_odd_zero (A B : Matrix ι ι ℝ)
    (hA : Commute T.Γ A) (hB : Commute T.Γ B) (m : ℕ) :
    chiralCurvatureMoment T A B (2*m+1)=0 := by
  have hpow : Commute T.Γ (T.N^(2*m)) := by
    rw [pow_mul,pow_two]
    exact (radical_square_even T).pow_right m
  have hW := (curvature_even T A B hA hB).mul_right hpow
  have hX : T.Γ*(T.peirceCurvature A B*T.N^(2*m+1)*T.Q)=
      -(T.peirceCurvature A B*T.N^(2*m+1)*T.Q*T.Γ) := by
    rw [pow_succ]
    calc
      _ = T.Γ*(T.peirceCurvature A B*T.N^(2*m))*T.N*T.Q := by noncomm_ring
      _ = (T.peirceCurvature A B*T.N^(2*m))*(T.Γ*T.N)*T.Q := by rw [hW.eq]; noncomm_ring
      _ = -(T.peirceCurvature A B*T.N^(2*m)*T.N*(T.Γ*T.Q)) := by rw [radical_odd]; noncomm_ring
      _ = _ := by rw [T.Γ_comm_Q.eq]; noncomm_ring
  let X := T.peirceCurvature A B*T.N^(2*m+1)*T.Q
  have hx : T.Γ*X= -(X*T.Γ) := hX
  have he : (T.Γ*X).trace= -(T.Γ*X).trace := by
    calc
      _ = -(X*T.Γ).trace := by rw [hx,Matrix.trace_neg]
      _ = _ := by rw [Matrix.trace_mul_comm]
  have hz : (T.Γ*X).trace=0 := by linarith
  unfold chiralCurvatureMoment
  simpa only [X,mul_assoc] using hz

theorem chiral_curvature_swap (A B : Matrix ι ι ℝ) (j : ℕ) :
    chiralCurvatureMoment T B A j = -chiralCurvatureMoment T A B j := by
  have h : T.peirceCurvature B A = -T.peirceCurvature A B := by
    rw [T.peirceCurvature_eq,T.peirceCurvature_eq]
    abel
  unfold chiralCurvatureMoment
  rw [h,Matrix.mul_neg,Matrix.neg_mul,Matrix.neg_mul,Matrix.trace_neg]

/-- The unweighted chiral Dirac trace loses every positive nilpotent moment. -/
theorem index_moment_succ_zero (j : ℕ) :
    (T.Γ*T.N^(j+1)*T.Q).trace=0 := by
  rw [mul_assoc,T.radical_power_support,pow_succ',mul_assoc]
  have hc : Commute (T.D^j*T.Q) T.D :=
    ((Commute.refl T.D).pow_left j).mul_left T.D_D.radical_commutes.symm
  exact odd_trace_zero T.Γ T.D (T.D^j*T.Q) T.Γ_anticomm_D hc

def indexJet : 𝓢'(ℝ, ℂ) :=
  jet (fun j => ((T.Γ*T.N^j*T.Q).trace : ℂ)) T.k

theorem index_jet_delta : indexJet T = (T.Γ.trace : ℂ) • TemperedDistribution.delta (0 : ℝ) := by
  by_cases hk : T.k=0
  · have hq : T.Q=0 := by
      have hh := T.radical_power_truncation 0 (by rw [hk])
      simpa using hh
    have ht : T.Γ.trace=0 := by rw [T.index_localization,hq,mul_zero,Matrix.trace_zero]
    unfold indexJet jet
    rw [hk,Finset.sum_range_zero,ht,Complex.ofReal_zero]
    ext f
    simp
  · unfold indexJet jet
    rw [Finset.sum_eq_single 0]
    · simp [deltaDerivative,← T.index_localization]
    · intro j _ hj
      obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
      simp only [index_moment_succ_zero,Complex.ofReal_zero,mul_zero,zero_div]
      ext f
      simp
    · intro h
      exact False.elim (h (Finset.mem_range.mpr (Nat.pos_of_ne_zero hk)))

/-- When the direction pair is reversed the weight changes sign.
Nonnegativity in both orientations therefore forces it to vanish. -/
theorem curvature_weight_orientation_obstruction (A B : Matrix ι ι ℝ) (j : ℕ)
    (h₁ : 0 ≤ chiralCurvatureMoment T A B j)
    (h₂ : 0 ≤ chiralCurvatureMoment T B A j) :
    chiralCurvatureMoment T A B j=0 := by
  exact le_antisymm (by have h := h₂; rw [chiral_curvature_swap] at h; exact neg_nonneg.mp h) h₁

theorem semisimple_chiral_curvature_delta (A B : Matrix ι ι ℝ)
    (hk : 0 < T.k) (hN : T.N=0) :
    chiralCurvatureJet T A B =
      (chiralCurvatureMoment T A B 0 : ℂ) • TemperedDistribution.delta (0 : ℝ) := by
  unfold chiralCurvatureJet jet
  rw [Finset.sum_eq_single 0]
  · simp [deltaDerivative]
  · intro j _ hj
    simp [chiralCurvatureMoment,hN,zero_pow hj]
    ext f
    simp
  · intro h
    exact False.elim (h (Finset.mem_range.mpr hk))

end Jets

section Descent
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Covariance of all chiral moments with a transported radical, grading and
Dirac operator. No commutation of the curvature weight with D is required. -/
theorem chiral_moment_transport (T S : ChiralHodgeDrazinTriple ι)
    (U : (Matrix ι ι ℝ)ˣ) (A B : Matrix ι ι ℝ)
    (hD : S.D=transport U T.D) (hQ : S.Q=transport U T.Q)
    (hΓ : S.Γ=transport U T.Γ) (j : ℕ) :
    chiralCurvatureMoment S (transport U A) (transport U B) j =
      chiralCurvatureMoment T A B j := by
  have hN : S.N=transport U T.N := by
    unfold N
    rw [hD,hQ,transport_product]
  have hΩ : S.peirceCurvature (transport U A) (transport U B)=
      transport U (T.peirceCurvature A B) := by
    unfold peirceCurvature
    rw [hQ,transport_compressed_curvature]
  unfold chiralCurvatureMoment
  rw [hΓ,hN,hQ,hΩ,← transport_pow,transport_product,transport_product,transport_product]
  exact Matrix.trace_units_conj' U _

theorem chiral_jet_transport (T S : ChiralHodgeDrazinTriple ι)
    (U : (Matrix ι ι ℝ)ˣ) (A B : Matrix ι ι ℝ)
    (hD : S.D=transport U T.D) (hQ : S.Q=transport U T.Q)
    (hΓ : S.Γ=transport U T.Γ) (hk : S.k=T.k) :
    chiralCurvatureJet S (transport U A) (transport U B)=chiralCurvatureJet T A B := by
  unfold chiralCurvatureJet
  rw [hk]
  simp only [chiral_moment_transport T S U A B hD hQ hΓ]

variable {X : Type*} [MulAction KleinGroup X]

/-- A family with simultaneous transport of the certified zero projection,
Dirac operator, chirality and two Peirce directions. -/
structure EquivariantChiralFamily (X ι : Type*) [MulAction KleinGroup X]
    [Fintype ι] [DecidableEq ι] where
  T : X → ChiralHodgeDrazinTriple ι
  A : X → Matrix ι ι ℝ
  B : X → Matrix ι ι ℝ
  U : KleinGroup → (Matrix ι ι ℝ)ˣ
  hD : ∀ (g : KleinGroup) (x : X), (T (g • x)).D=transport (U g) (T x).D
  hQ : ∀ (g : KleinGroup) (x : X), (T (g • x)).Q=transport (U g) (T x).Q
  hΓ : ∀ (g : KleinGroup) (x : X), (T (g • x)).Γ=transport (U g) (T x).Γ
  hk : ∀ (g : KleinGroup) (x : X), (T (g • x)).k=(T x).k
  hA : ∀ (g : KleinGroup) (x : X), A (g • x)=transport (U g) (A x)
  hB : ∀ (g : KleinGroup) (x : X), B (g • x)=transport (U g) (B x)

namespace EquivariantChiralFamily
variable (F : EquivariantChiralFamily X ι)

theorem moment_invariant (g : KleinGroup) (x : X) (j : ℕ) :
    chiralCurvatureMoment (F.T (g • x)) (F.A (g • x)) (F.B (g • x)) j =
      chiralCurvatureMoment (F.T x) (F.A x) (F.B x) j := by
  rw [F.hA,F.hB]
  exact chiral_moment_transport (F.T x) (F.T (g • x)) (F.U g) (F.A x) (F.B x)
    (F.hD g x) (F.hQ g x) (F.hΓ g x) j

def descendedMoment : StrictFactor.BaseQuot (X := X) → ℕ → ℝ :=
  Quotient.lift (fun x => chiralCurvatureMoment (F.T x) (F.A x) (F.B x)) (by
    intro x y h
    obtain ⟨g,hg⟩ := MulAction.mem_orbit_iff.mp h
    funext j
    rw [← hg,F.moment_invariant])

def descendedJet : StrictFactor.BaseQuot (X := X) → 𝓢'(ℝ, ℂ) :=
  KleinRelativeWeilDescent.descendedCurvatureJet
    (fun x => chiralCurvatureJet (F.T x) (F.A x) (F.B x)) (by
      intro g x
      rw [F.hA,F.hB]
      exact chiral_jet_transport (F.T x) (F.T (g • x)) (F.U g) (F.A x) (F.B x)
        (F.hD g x) (F.hQ g x) (F.hΓ g x) (F.hk g x))

def descendedIndex : StrictFactor.BaseQuot (X := X) → ℝ :=
  ChiralHodgeKleinEquivariance.descendedHarmonicIndex
    (fun x => (F.T x).Γ) (fun x => (F.T x).Q) F.U F.hΓ F.hQ

theorem descended_index_mk (x : X) :
    F.descendedIndex (Quotient.mk _ x)=(F.T x).Γ.trace := (F.T x).index_localization.symm

theorem descended_jet_apply (x : X) (f : 𝓢(ℝ, ℂ)) :
    F.descendedJet (Quotient.mk _ x) f =
      ∑ j ∈ Finset.range (F.T x).k, (F.descendedMoment (Quotient.mk _ x) j : ℂ) *
        (testDerivative j f 0 / (j.factorial : ℂ)) :=
  chiral_curvature_jet_apply (F.T x) (F.A x) (F.B x) f
end EquivariantChiralFamily
end Descent

def unitEquivariantChiralFamily : EquivariantChiralFamily Unit (Fin 1) where
  T := fun _ => default
  A := fun _ => 0
  B := fun _ => 0
  U := fun _ => 1
  hD := fun _ _ => by simp [transport]
  hQ := fun _ _ => by simp [transport]
  hΓ := fun _ _ => by simp [transport]
  hk := fun _ _ => rfl
  hA := fun _ _ => by simp [transport]
  hB := fun _ _ => by simp [transport]

section Pin
variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
variable {X : Type*} [MulAction KleinGroup X]

def indexParity : F₂ := (Fintype.card α : F₂)-(Fintype.card β : F₂)

/-- The native H² class is the binary local index times the common lift defect. -/
theorem local_index_pin_class (E : ProjectiveLift (Matrix α α ℝ)ˣ)
    (O : ProjectiveLift (Matrix β β ℝ)ˣ)
    (h : defect E.multiplier=defect O.multiplier) :
    H2π Coeff (nativeCocycle (subtract (dimensionMultiplier (Fintype.card α) E.multiplier)
      (dimensionMultiplier (Fintype.card β) O.multiplier))) =
      kleinClass ((indexParity (α := α) (β := β))*defect E.multiplier) := by
  rw [matrix_ber_pin_class,← h]
  unfold indexParity
  rw [sub_mul]

/-- Anomaly cancellation gives an actual strict transition rule, not just
a conjugacy-invariant scalar. The obstruction is the mod-two local index. -/
def localIndexStrictFactor (E : ProjectiveLift (Matrix α α ℝ)ˣ)
    (O : ProjectiveLift (Matrix β β ℝ)ˣ)
    (hE : ∀ t, (↑(E.z t) : Matrix α α ℝ)=sign t • 1)
    (hO : ∀ t, (↑(O.z t) : Matrix β β ℝ)=sign t • 1)
    (h : defect E.multiplier=defect O.multiplier)
    (hc : indexParity (α := α) (β := β)*defect E.multiplier=0) :
    StrictFactor X := by
  let M := subtract (dimensionMultiplier (Fintype.card α) E.multiplier)
    (dimensionMultiplier (Fintype.card β) O.multiplier)
  have hz : defect M=0 := by
    dsimp [M]
    rw [defect_subtract,dimension_defect,dimension_defect,← h,← sub_mul]
    exact hc
  let f := primitive_of_defect_zero M hz
  exact strictOfPrimitive (berFactor (determinantFactor E hE) (determinantFactor O hO))
    (Classical.choose f) (Classical.choose_spec f)

theorem index_rephase_iff [Nonempty X] (E : ProjectiveLift (Matrix α α ℝ)ˣ)
    (O : ProjectiveLift (Matrix β β ℝ)ˣ)
    (hE : ∀ t, (↑(E.z t) : Matrix α α ℝ)=sign t • 1)
    (hO : ∀ t, (↑(O.z t) : Matrix β β ℝ)=sign t • 1)
    (h : defect E.multiplier=defect O.multiplier) :
    (∃ f : KleinGroup → F₂, ∀ g h (x : X),
      corrected (berFactor (determinantFactor E hE) (determinantFactor O hO)) f g (h • x) *
      corrected (berFactor (determinantFactor E hE) (determinantFactor O hO)) f h x =
      corrected (berFactor (determinantFactor E hE) (determinantFactor O hO)) f (g*h) x) ↔
      indexParity (α := α) (β := β)*defect E.multiplier=0 := by
  rw [matrix_ber_rephase_iff,← h,← sub_eq_zero,← sub_mul]
  rfl

/-- Real rank-one bundle core over the actual quotient, using the corrected
matrix determinant factors and an atlas with continuous transitions. -/
def localIndexBundleCore {J : Type*} [TopologicalSpace X]
    (atlas : KleinBerezinianVectorBundleCore.Atlas X J)
    (E : ProjectiveLift (Matrix α α ℝ)ˣ) (O : ProjectiveLift (Matrix β β ℝ)ˣ)
    (hE : ∀ t, (↑(E.z t) : Matrix α α ℝ)=sign t • 1)
    (hO : ∀ t, (↑(O.z t) : Matrix β β ℝ)=sign t • 1)
    (h : defect E.multiplier=defect O.multiplier)
    (hc : indexParity (α := α) (β := β)*defect E.multiplier=0)
    (hcont : ∀ i j, ContinuousOn
      (atlas.transition (localIndexStrictFactor E O hE hO h hc) i j)
      (atlas.baseSet i ∩ atlas.baseSet j)) :
    VectorBundleCore ℝ (StrictFactor.BaseQuot (X := X)) ℝ J :=
  atlas.vectorBundleCore (localIndexStrictFactor E O hE hO h hc) hcont

/-- The descended Berezinian logarithmic derivative equals the descended
chiral index on the actual orbit quotient. -/
theorem descended_berezinian_local_index
    (F : EquivariantChiralFamily X (α ⊕ β))
    (B : X → Matrix α β ℝ) (C : X → Matrix β α ℝ)
    (E : ProjectiveLift (Matrix α α ℝ)ˣ) (O : ProjectiveLift (Matrix β β ℝ)ˣ)
    (hΓ : ∀ x, (F.T x).Γ=grading)
    (he : ∀ (g : KleinGroup) (x : X), B (g • x)*C (g • x)=transport (E.U g) (B x*C x))
    (ho : ∀ (g : KleinGroup) (x : X), C (g • x)*B (g • x)=transport (O.U g) (C x*B x))
    (x : X) (z : ℝ) (hz : z ≠ 0)
    (CO : InverseCertificate (pencil (C x*B x) z)) :
    HasDerivAt (fun t => Real.log (descendedSpectralBer
      (fun x => B x*C x) (fun x => C x*B x) E.U O.U he ho (Quotient.mk _ x) t))
      (z⁻¹*F.descendedIndex (Quotient.mk _ x)) z :=
  chiral_hodge_berezinian_local_index (F.T x) (B x) (C x) (hΓ x) z hz CO


end Pin

section Weil
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Curvature-weighted finite Weil form. Weights can be signed; positivity
is a separate condition rather than a consequence of equivariance. -/
def weightedWeil (σ : I → I) (w v : I → ℝ) : ℝ := ∑ i, w i*v i*v (σ i)

/-- Complete criterion: fixed points must have nonnegative weight and
nonfixed involution pairs must carry zero weight. -/
theorem weighted_weil_positivity_iff (σ : I → I) (hσ : Function.Involutive σ)
    (w : I → ℝ) (hw : ∀ i, w (σ i)=w i) :
    (∀ v, 0 ≤ weightedWeil σ w v) ↔
      (∀ i, σ i=i → 0 ≤ w i) ∧ (∀ i, σ i≠i → w i=0) := by
  constructor
  · intro hp
    constructor
    · intro i hi
      let v : I → ℝ := fun j => if j=i then 1 else 0
      have hh := hp v
      unfold weightedWeil at hh
      rw [Finset.sum_eq_single i] at hh
      · simpa [v,hi] using hh
      · intro j _ hj
        simp [v,hj]
      · simp
    · intro i hi
      by_contra hn
      let v : I → ℝ := fun j => if j=i then 1 else if j=σ i then -w i else 0
      have hnonpos (j : I) : w j*v j*v (σ j) ≤ 0 := by
        by_cases hj : j=i
        · subst j
          simp [v,hi]
          nlinarith [sq_nonneg (w i)]
        · by_cases hk : j=σ i
          · subst j
            simp [v,hi,hσ i,hw i]
            nlinarith [sq_nonneg (w i)]
          · simp [v,hj,hk]
      have hstrict : w i*v i*v (σ i) < 0 := by
        simp [v,hi]
        nlinarith [sq_pos_of_ne_zero hn]
      have hz := Finset.sum_neg' (fun j (_ : j ∈ Finset.univ) => hnonpos j)
        ⟨i,Finset.mem_univ _,hstrict⟩
      exact (not_lt_of_ge (hp v)) hz
  · rintro ⟨hf,hn⟩ v
    unfold weightedWeil
    apply Finset.sum_nonneg
    intro i _
    by_cases hi : σ i=i
    · rw [hi]
      nlinarith [mul_nonneg (hf i hi) (sq_nonneg (v i))]
    · rw [hn i hi,zero_mul,zero_mul]

theorem weighted_weil_test_space {Test : Type*} (σ : I → I) (hσ : Function.Involutive σ)
    (w : I → ℝ) (hw : ∀ i, w (σ i)=w i) (eval : Test → I → ℝ)
    (hs : Function.Surjective eval) :
    (∀ t, 0 ≤ weightedWeil σ w (eval t)) ↔
      (∀ i, σ i=i → 0 ≤ w i) ∧ (∀ i, σ i≠i → w i=0) := by
  rw [← weighted_weil_positivity_iff σ hσ w hw]
  constructor
  · intro h v
    obtain ⟨t,rfl⟩ := hs v
    exact h t
  · intro h t
    exact h (eval t)

/-- Nonzero weights detect every off-critical label; strictly positive
weights then also establish the reverse implication. -/
theorem weighted_critical_line_criterion {Test : Type*}
    (σ : I → I) (hσ : Function.Involutive σ) (ρ : I → ℂ)
    (hinj : Function.Injective ρ) (hr : ∀ i, ρ (σ i)=1-star (ρ i))
    (w : I → ℝ) (hw : ∀ i, w (σ i)=w i) (hp : ∀ i, 0 < w i)
    (eval : Test → I → ℝ) (hs : Function.Surjective eval) :
    (∀ t, 0 ≤ weightedWeil σ w (eval t)) ↔ ∀ i, (ρ i).re=1/2 := by
  rw [weighted_weil_test_space σ hσ w hw eval hs]
  constructor
  · rintro ⟨_,hn⟩ i
    have hi : σ i=i := by
      by_contra hi
      exact (ne_of_gt (hp i)) (hn i hi)
    have hh := congrArg Complex.re (hr i)
    rw [hi] at hh
    simp at hh
    linarith
  · intro h
    refine ⟨fun i _ => (hp i).le,?_⟩
    intro i hi
    exfalso
    apply hi
    apply hinj
    rw [hr i]
    apply Complex.ext
    · simp [h i]
      norm_num
    · simp

variable {ι X : Type*} [Fintype ι] [DecidableEq ι] [MulAction KleinGroup X]

/-- The descended finite Weil form is built from actual descended chiral
curvature moments. Surjective evaluations, invariant strictly positive
weights and spectral labels are explicit extra realization hypotheses. -/
theorem descended_curvature_weil_criterion {Test : Type*}
    (F : EquivariantChiralFamily X ι) (q : StrictFactor.BaseQuot (X := X))
    (j : I → ℕ) (σ : I → I) (hσ : Function.Involutive σ) (ρ : I → ℂ)
    (hinj : Function.Injective ρ) (hr : ∀ i, ρ (σ i)=1-star (ρ i))
    (hw : ∀ i, F.descendedMoment q (j (σ i))=F.descendedMoment q (j i))
    (hp : ∀ i, 0 < F.descendedMoment q (j i))
    (eval : Test → I → ℝ) (hs : Function.Surjective eval) :
    (∀ t, 0 ≤ weightedWeil σ (fun i => F.descendedMoment q (j i)) (eval t)) ↔
      ∀ i, (ρ i).re=1/2 :=
  weighted_critical_line_criterion σ hσ ρ hinj hr _ hw hp eval hs

/-- Conditional finite explicit-formula realization. The prime term is the
actual half-density-weighted von Mangoldt measure. Archimedean/pole terms
and the spectral equality must be supplied, not inferred from chirality. -/
theorem arithmetic_curvature_weil_criterion {Test : Type*}
    (F : EquivariantChiralFamily X ι) (q : StrictFactor.BaseQuot (X := X))
    (j : I → ℕ) (σ : I → I) (hσ : Function.Involutive σ) (ρ : I → ℂ)
    (hinj : Function.Injective ρ) (hr : ∀ i, ρ (σ i)=1-star (ρ i))
    (hw : ∀ i, F.descendedMoment q (j (σ i))=F.descendedMoment q (j i))
    (hp : ∀ i, 0 < F.descendedMoment q (j i))
    (eval : Test → I → ℝ) (hs : Function.Surjective eval)
    (test : Test → ℝ → ℝ) (arch pole : Test → ℝ)
    (hformula : ∀ t, arch t+pole t+WeilPrimeDistribution.primeTerm (test t) =
       weightedWeil σ (fun i => F.descendedMoment q (j i)) (eval t)) :
    (∀ t, 0 ≤ arch t+pole t+WeilPrimeDistribution.primeTerm (test t)) ↔
      ∀ i, (ρ i).re=1/2 := by
  simp only [hformula]
  exact descended_curvature_weil_criterion F q j σ hσ ρ hinj hr hw hp eval hs

end Weil

/-- The local index correspondence: partner Laplacian, actual Berezinian,
certified resolvent, unweighted delta and graded curvature Laurent jet. -/
theorem chiral_hodge_drazin_berezinian_local_index_correspondence
    {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (T : ChiralHodgeDrazinTriple (α ⊕ β))
    (B : Matrix α β ℝ) (C : Matrix β α ℝ) (hΓ : T.Γ=grading)
    (hD : T.D=fromBlocks 0 B C 0) (A L : Matrix (α ⊕ β) (α ⊕ β) ℝ)
    (z : ℝ) (hz : z ≠ 0)
    (CE : InverseCertificate (pencil (B*C) z))
    (CO : InverseCertificate (pencil (C*B) z)) :
    T.hodgeLaplacian=fromBlocks (B*C) 0 0 (C*B) ∧
    spectralBerezinian (B*C) (C*B) z=z^(Fintype.card α)/z^(Fintype.card β) ∧
    GradedSpectralResolvent.supertrace CE.inverse CO.inverse=z⁻¹*(T.Γ*T.Q).trace ∧
    indexJet T=(T.Γ.trace : ℂ) • TemperedDistribution.delta (0 : ℝ) ∧
    (T.Γ*T.peirceCurvature A L*radicalResolvent T.D T.D_D z).trace =
      ∑ j ∈ Finset.range T.k, z⁻¹^(j+1)*chiralCurvatureMoment T A L j :=
  ⟨hodge_block_square T B C hD,partner_berezinian B C z hz CO.det_ne_zero,
    local_index_resolvent T B C hΓ z hz CE CO,index_jet_delta T,
    chiral_curvature_resolvent T A L z⟩

end InfoGeometry.Physics.ChiralHodgeDrazinBerezinianLocalIndex
