/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.CyclicEquivariantBerezinian
import InfoGeometry.Physics.ChiralHodgeDrazinBerezinianLocalIndex
import InfoGeometry.Physics.ChiralHodgeDrazinBerezinianJetExample
import InfoGeometry.Physics.SpectralJetScheme
import InfoGeometry.Physics.SynthesisGrassmannianBundle
import Mathlib.Basic.Real.Basic

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Physics.ChiralCyclicSpectralSchemeBridge
open InfoGeometry.Canonical
open InfoGeometry.Canonical.DrazinCyclicModule
open InfoGeometry.Canonical.SpectralJetScheme
open InfoGeometry.Canonical.SynthesisQuotientGeometry
open InfoGeometry.Canonical.SynthesisProjectorCurvature
open InfoGeometry.Canonical.CyclicEquivariantBerezinian
open InfoGeometry.Physics.ChiralHodgeDiracDrazinBerezinianBridge
open InfoGeometry.Physics.ChiralHodgeDrazinBerezinianLocalIndex
open ChiralHodgeDrazinTriple KleinPresentedGroup KleinGlobalBerezinianDescent
open KleinPinProjectiveLift KleinPinMultiplierComparison KleinBerezinianCocycle
open KleinPinSpectralEquivariance CategoryTheory groupCohomology Matrix
open KuboMoriBogoliubov
open scoped Matrix

section CoreBridge

variable {n : Type*} [Fintype n] [DecidableEq n]

def curvatureSeed (T : ChiralHodgeDrazinTriple n) (A B : Matrix n n ℝ) :
    Matrix n n ℝ := T.Γ * T.peirceCurvature A B * T.Q

theorem seed_power (T : ChiralHodgeDrazinTriple n) (A B : Matrix n n ℝ) (j : ℕ) :
    curvatureSeed T A B * T.N ^ j = T.Γ * T.peirceCurvature A B * T.N ^ j * T.Q := by
  have hQ : Commute T.Q T.N := by
    unfold ChiralHodgeDrazinTriple.N
    exact (T.D_D.radical_commutes.symm).mul_right (Commute.refl _)
  unfold curvatureSeed
  calc
    _ = T.Γ * T.peirceCurvature A B * (T.Q * T.N ^ j) := by noncomm_ring
    _ = T.Γ * T.peirceCurvature A B * (T.N ^ j * T.Q) := by rw [(hQ.pow_right j).eq]
    _ = _ := by noncomm_ring

theorem seed_trace (T : ChiralHodgeDrazinTriple n) (A B : Matrix n n ℝ) (j : ℕ) :
    (curvatureSeed T A B * T.N ^ j).trace = chiralCurvatureMoment T A B j := by
  rw [seed_power]
  rfl

theorem curvature_visible_order (T : ChiralHodgeDrazinTriple n) (A B : Matrix n n ℝ) :
    ∃ r ≤ T.k, ExactOrder (curvatureSeed T A B) T.N r := by
  apply exactOrder_exists _ _ T.k
  rw [seed_power, mul_assoc (T.Γ * T.peirceCurvature A B),
    T.radical_power_truncation T.k le_rfl, mul_zero]

/-- A faithful BKM form on the observed Drazin spectral scheme. -/
theorem chiral_cyclic_correspondence (T : ChiralHodgeDrazinTriple n) (A B : Matrix n n ℝ)
    (rho : FaithfulDensityState n) :
    ∃ r ≤ T.k, ∃ hr : ExactOrder (curvatureSeed T A B) T.N r,
      Module.finrank ℝ (LinearMap.range (synthesis (K := ℝ) (curvatureSeed T A B) T.N)) = r ∧
      ∀ v : JetAlgebra ℝ r, v ≠ 0 →
        0 < SynthesisQuotientGeometry.jetBKM rho (curvatureSeed T A B) T.N r hr v v := by
  obtain ⟨r, hk, hr⟩ := curvature_visible_order T A B
  exact ⟨r, hk, hr, cyclicRange_finrank _ _ _ hr,
    fun v hv => SynthesisQuotientGeometry.jetBKM_pos rho _ _ _ hr v hv⟩

/-- Parity of a cyclic alternating grade basis. Even seed convention.
For an odd seed the two ranks are interchanged; binary parity is unchanged. -/
theorem cyclic_index_parity (r : ℕ) :
    indexParity (α := Fin (evenRank r)) (β := Fin (oddRank r)) = (r : F₂) := by
  have hn : -(oddRank r : F₂) = (oddRank r : F₂) := by
    rw [neg_eq_iff_add_eq_zero, ← two_mul]
    have h2 : (2 : F₂) = 0 := CharP.cast_eq_zero F₂ 2
    rw [h2, zero_mul]
  unfold indexParity
  simp only [Fintype.card_fin, sub_eq_add_neg]
  rw [hn, ← Nat.cast_add, cyclic_grade_rank_sum]

/-- Specialize the existing Klein H² theorem to graded cyclic dimensions.
The projective lifts must be supplied on the actual graded module:
adjoint covariance alone does not produce a nontrivial Pin multiplier. -/
theorem cyclic_pin_class (r : ℕ)
    (E : ProjectiveLift (Matrix (Fin (evenRank r)) (Fin (evenRank r)) ℝ)ˣ)
    (O : ProjectiveLift (Matrix (Fin (oddRank r)) (Fin (oddRank r)) ℝ)ˣ)
    (h : defect E.multiplier = defect O.multiplier) :
    H2π Coeff (nativeCocycle (subtract (dimensionMultiplier (evenRank r) E.multiplier)
      (dimensionMultiplier (oddRank r) O.multiplier))) =
      kleinClass ((r : F₂) * defect E.multiplier) := by
  simpa only [Fintype.card_fin, cyclic_index_parity] using local_index_pin_class E O h

variable {X : Type*} [MulAction KleinGroup X]

/-- Actual strict scalar Berezinian transition factor, conditional on
the existing project's sign and zero-defect certificates. -/
def cyclicStrictFactor (r : ℕ)
    (E : ProjectiveLift (Matrix (Fin (evenRank r)) (Fin (evenRank r)) ℝ)ˣ)
    (O : ProjectiveLift (Matrix (Fin (oddRank r)) (Fin (oddRank r)) ℝ)ˣ)
    (hE : ∀ t, (↑(E.z t) : Matrix (Fin (evenRank r)) (Fin (evenRank r)) ℝ) = sign t • 1)
    (hO : ∀ t, (↑(O.z t) : Matrix (Fin (oddRank r)) (Fin (oddRank r)) ℝ) = sign t • 1)
    (h : defect E.multiplier = defect O.multiplier)
    (hc : (r : F₂) * defect E.multiplier = 0) :
    StrictFactor X :=
  localIndexStrictFactor E O hE hO h (by rw [cyclic_index_parity]; exact hc)

end CoreBridge

section PhysicsReconciliation

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem curvatureSeed_eq_physics_seed (T : ChiralHodgeDrazinTriple n) (A B : Matrix n n ℝ) :
    curvatureSeed T A B = InfoGeometry.Physics.DrazinCyclicModule.seed T A B := rfl

theorem synthesis_eq_physics_polyEval (W N : Matrix n n ℝ) (p : Polynomial ℝ) :
    synthesis (K := ℝ) W N p = InfoGeometry.Physics.DrazinCyclicModule.polyEval W N p := rfl

theorem annihilator_eq_physics_relAnnihilator (W N : Matrix n n ℝ) :
    annihilator (K := ℝ) W N = InfoGeometry.Physics.DrazinCyclicModule.relAnnihilator W N := by
  ext p
  rfl

theorem exactOrder_of_minAnnihilatingOrder (W N : Matrix n n ℝ) (k : ℕ)
    (hW : W ≠ 0) (hnil : W * N ^ k = 0) :
    ExactOrder W N
      (InfoGeometry.Physics.DrazinCyclicModule.minAnnihilatingOrder W N k hW hnil) :=
  ⟨InfoGeometry.Physics.DrazinCyclicModule.seed_mul_N_pow_minOrder_eq_zero W N k hW hnil,
   fun _ hm =>
     InfoGeometry.Physics.DrazinCyclicModule.seed_mul_N_pow_lt_minOrder_ne_zero W N k hW hnil hm⟩

theorem exactOrder_iff_minAnnihilatingOrder (W N : Matrix n n ℝ) (k : ℕ)
    (hW : W ≠ 0) (hnil : W * N ^ k = 0) (r : ℕ) :
    ExactOrder W N r ↔
      r = InfoGeometry.Physics.DrazinCyclicModule.minAnnihilatingOrder W N k hW hnil :=
  ⟨fun hr => exactOrder_unique W N hr (exactOrder_of_minAnnihilatingOrder W N k hW hnil),
   fun hr => hr ▸ exactOrder_of_minAnnihilatingOrder W N k hW hnil⟩

theorem physics_truncPoly_eq_coefficientPolynomial (r : ℕ) (v : Fin r → ℝ) :
    InfoGeometry.Physics.SpectralJetScheme.truncPoly r v = coefficientPolynomial r v := by
  unfold InfoGeometry.Physics.SpectralJetScheme.truncPoly coefficientPolynomial
  simp only [LinearMap.coe_mk, AddHom.coe_mk, Polynomial.C_mul_X_pow_eq_monomial]

theorem physics_krylovSynthesis_eq_canonical (W N : Matrix n n ℝ) (r : ℕ) (v : Fin r → ℝ) :
    InfoGeometry.Physics.SpectralJetScheme.krylovSynthesis W N r v =
      synthesis (K := ℝ) W N (coefficientPolynomial r v) := by
  rw [InfoGeometry.Physics.SpectralJetScheme.krylovSynthesis_eq_polyEval,
    ← synthesis_eq_physics_polyEval, physics_truncPoly_eq_coefficientPolynomial]

theorem physics_range_krylovSynthesis_eq_canonical (W N : Matrix n n ℝ) (r : ℕ)
    (hr : 0 < r) (hnil : W * N ^ r = 0) :
    LinearMap.range (InfoGeometry.Physics.SpectralJetScheme.krylovSynthesis W N r) =
      LinearMap.range (synthesis (K := ℝ) W N) := by
  rw [InfoGeometry.Physics.SpectralJetScheme.range_krylovSynthesis_eq_range_polyEval W N r hr hnil]
  rfl

def physics_jetRealization_equiv_krylovRange (W N : Matrix n n ℝ) (r : ℕ)
    (hr : 0 < r) (hord : ExactOrder W N r) :
    JetAlgebra ℝ r ≃ₗ[ℝ]
      LinearMap.range (InfoGeometry.Physics.SpectralJetScheme.krylovSynthesis W N r) :=
  (jetRealization W N r hord).trans
    (LinearEquiv.ofEq _ _ (physics_range_krylovSynthesis_eq_canonical W N r hr hord.1).symm)

/-- Construct a canonical `SynthesisCertificate A` from a certified Moore–Penrose
Gram pseudoinverse witness, preserving the observable projector identically. -/
def certifiedGramPseudoinverse_to_synthesisCertificate {m r : Type*}
    [Fintype m] [Fintype r] [DecidableEq m] [DecidableEq r]
    {A : Matrix m r ℝ}
    (C : InfoGeometry.Physics.SynthesisGrassmannianBundle.CertifiedGramPseudoinverse A) :
    SynthesisCertificate A where
  inverse := C.Gplus * Aᵀ
  inner := by
    rw [← Matrix.mul_assoc A C.Gplus Aᵀ]
    exact C.observableProjector_mul_self_left
  selfAdjoint := by
    rw [← Matrix.mul_assoc A C.Gplus Aᵀ]
    exact C.observableProjector_symm

theorem certifiedGramPseudoinverse_to_synthesisCertificate_projector {m r : Type*}
    [Fintype m] [Fintype r] [DecidableEq m] [DecidableEq r]
    {A : Matrix m r ℝ}
    (C : InfoGeometry.Physics.SynthesisGrassmannianBundle.CertifiedGramPseudoinverse A) :
    observableProjector A (certifiedGramPseudoinverse_to_synthesisCertificate C) =
      C.observableProjector := by
  unfold observableProjector certifiedGramPseudoinverse_to_synthesisCertificate
    InfoGeometry.Physics.SynthesisGrassmannianBundle.CertifiedGramPseudoinverse.observableProjector
  rw [← Matrix.mul_assoc A C.Gplus Aᵀ]

theorem grassmannianCurvature_eq_projectorCurvature (P A B : Matrix n n ℝ) :
    InfoGeometry.Physics.SynthesisGrassmannianBundle.grassmannianCurvature P
      (comm A P) (comm B P) = projectorCurvature P A B := rfl

theorem grassmannianCurvature_peirce_and_compression (P A B : Matrix n n ℝ) (hP : P * P = P) :
    InfoGeometry.Physics.SynthesisGrassmannianBundle.grassmannianCurvature P
        (comm A P) (comm B P) =
      P * B * (1 - P) * A * P - P * A * (1 - P) * B * P ∧
    InfoGeometry.Physics.SynthesisGrassmannianBundle.grassmannianCurvature P
        (comm A P) (comm B P) =
      comm (P * A * P) (P * B * P) - P * comm A B * P := by
  rw [grassmannianCurvature_eq_projectorCurvature]
  exact ⟨projector_curvature_peirce P A B hP, curvature_is_compression_defect P A B hP⟩

theorem bkmWeight_eq_logMean (rho : FaithfulDensityState n) (i j : n) :
    rho.bkmWeight i j =
      InfoGeometry.Canonical.ModularLogarithmicMean.logMean
        (rho.eigenvalues i) (rho.eigenvalues j) := by
  unfold FaithfulDensityState.bkmWeight
  by_cases h : rho.eigenvalues i = rho.eigenvalues j
  · rw [ite_eq_left h, h, InfoGeometry.Canonical.ModularLogarithmicMean.logMean_same]
  · rw [ite_eq_right h,
      InfoGeometry.Canonical.ModularLogarithmicMean.logMean_formula
        (rho.p_pos i) (rho.p_pos j) h]

theorem bkmBilinForm_eq_oneSimplexBKMForm (rho : FaithfulDensityState n) (X Y : Matrix n n ℝ) :
    rho.bkmBilinForm X Y =
      InfoGeometry.Physics.DrazinCyclicModule.oneSimplexBKMForm rho.eigenvalues X Y := by
  change rho.bkmInnerProduct X Y =
    InfoGeometry.Canonical.FiniteTomitaKuboMori.kuboPair rho.eigenvalues X Y
  unfold FaithfulDensityState.bkmInnerProduct
    InfoGeometry.Canonical.FiniteTomitaKuboMori.kuboPair
    InfoGeometry.Canonical.FiniteTomitaKuboMori.hsPair
    InfoGeometry.Canonical.FiniteTomitaKuboMori.kuboAction
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  simp only [Matrix.of_apply]
  rw [rho.bkm_weight_symmetric i j, bkmWeight_eq_logMean, mul_assoc (X j i), mul_comm (Y j i)]

theorem cyclicBKM_eq_oneSimplexBKMForm (rho : FaithfulDensityState n) (W N : Matrix n n ℝ)
    (p q : Polynomial ℝ) :
    cyclicBKM rho W N p q =
      InfoGeometry.Physics.DrazinCyclicModule.oneSimplexBKMForm rho.eigenvalues
        (synthesis (K := ℝ) W N p) (synthesis (K := ℝ) W N q) :=
  bkmBilinForm_eq_oneSimplexBKMForm rho _ _

theorem jetBKM_eq_oneSimplexBKMForm (rho : FaithfulDensityState n) (W N : Matrix n n ℝ) (r : ℕ)
    (hr : ExactOrder W N r) (p q : Polynomial ℝ) :
    jetBKM rho W N r hr (Ideal.Quotient.mk (jetIdeal ℝ r) p)
        (Ideal.Quotient.mk (jetIdeal ℝ r) q) =
      InfoGeometry.Physics.DrazinCyclicModule.oneSimplexBKMForm rho.eigenvalues
        (synthesis (K := ℝ) W N p) (synthesis (K := ℝ) W N q) := by
  have hinc (f : Polynomial ℝ) :
      jetInclusion W N r hr (Ideal.Quotient.mk (jetIdeal ℝ r) f) = synthesis (K := ℝ) W N f := rfl
  change rho.bkmBilinForm
    (jetInclusion W N r hr (Ideal.Quotient.mk (jetIdeal ℝ r) p))
    (jetInclusion W N r hr (Ideal.Quotient.mk (jetIdeal ℝ r) q)) = _
  rw [hinc p, hinc q]
  exact bkmBilinForm_eq_oneSimplexBKMForm rho _ _

theorem jetBKM_monomial_eq_gram (rho : FaithfulDensityState n) (W N : Matrix n n ℝ) (r : ℕ)
    (hr : ExactOrder W N r) (i j : Fin r) :
    jetBKM rho W N r hr
        (Ideal.Quotient.mk (jetIdeal ℝ r) (Polynomial.X ^ (i : ℕ)))
        (Ideal.Quotient.mk (jetIdeal ℝ r) (Polynomial.X ^ (j : ℕ))) =
      InfoGeometry.Physics.PolarizedChiralCurvatureGram.gram
        rho.eigenvalues (fun m : Fin r => W * N ^ (m : ℕ)) i j := by
  rw [jetBKM_eq_oneSimplexBKMForm]
  change InfoGeometry.Canonical.FiniteTomitaKuboMori.kuboPair rho.eigenvalues
      (synthesis (K := ℝ) W N (Polynomial.X ^ (i : ℕ)))
      (synthesis (K := ℝ) W N (Polynomial.X ^ (j : ℕ))) =
    InfoGeometry.Canonical.FiniteTomitaKuboMori.kuboPair rho.eigenvalues
      (W * N ^ (i : ℕ)) (W * N ^ (j : ℕ))
  simp only [synthesis_apply, map_pow, Polynomial.aeval_X]

end PhysicsReconciliation

section ConcreteWitnesses

def E20 : Matrix (Fin 5) (Fin 5) ℝ := ChiralHodgeDrazinBerezinianJetExample.W

def E21 : Matrix (Fin 5) (Fin 5) ℝ :=
  !![0, 0, 0, 0, 0;
     0, 0, 0, 0, 0;
     0, 1, 0, 0, 0;
     0, 0, 0, 0, 0;
     0, 0, 0, 0, 0]

def E22 : Matrix (Fin 5) (Fin 5) ℝ :=
  !![0, 0, 0, 0, 0;
     0, 0, 0, 0, 0;
     0, 0, 1, 0, 0;
     0, 0, 0, 0, 0;
     0, 0, 0, 0, 0]

private theorem N_pow_three_eq_zero : ChiralHodgeDrazinBerezinianJetExample.N ^ 3 = 0 := by
  rw [pow_succ, pow_two, ChiralHodgeDrazinBerezinianJetExample.NN]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [ChiralHodgeDrazinBerezinianJetExample.N2,
      ChiralHodgeDrazinBerezinianJetExample.N, Matrix.mul_apply, Fin.sum_univ_succ]

theorem witness5_drazin_order_one_N :
    ExactOrder (1 : Matrix (Fin 5) (Fin 5) ℝ) ChiralHodgeDrazinBerezinianJetExample.N 3 := by
  constructor
  · rw [one_mul, N_pow_three_eq_zero]
  · intro j hj
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · intro h
      have h00 := congrFun (congrFun h 0) 0
      norm_num [Matrix.one_apply] at h00
    · intro h
      have h01 := congrFun (congrFun h 0) 1
      norm_num [ChiralHodgeDrazinBerezinianJetExample.N, Matrix.one_apply,
        Matrix.mul_apply, Fin.sum_univ_succ] at h01
    · intro h
      have h02 := congrFun (congrFun h 0) 2
      rw [one_mul, pow_two, ChiralHodgeDrazinBerezinianJetExample.NN] at h02
      norm_num [ChiralHodgeDrazinBerezinianJetExample.N2] at h02

theorem witness5_curvatureSeed_eq_W :
    curvatureSeed ChiralHodgeDrazinBerezinianJetExample.triple
      ChiralHodgeDrazinBerezinianJetExample.A ChiralHodgeDrazinBerezinianJetExample.B =
      ChiralHodgeDrazinBerezinianJetExample.W := by
  unfold curvatureSeed
  rw [ChiralHodgeDrazinBerezinianJetExample.curvature_W,
    ChiralHodgeDrazinBerezinianJetExample.triple_Q]
  change ChiralHodgeDrazinBerezinianJetExample.Γ * ChiralHodgeDrazinBerezinianJetExample.W *
    ChiralHodgeDrazinBerezinianJetExample.Q = ChiralHodgeDrazinBerezinianJetExample.W
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [ChiralHodgeDrazinBerezinianJetExample.Γ,
      ChiralHodgeDrazinBerezinianJetExample.W, ChiralHodgeDrazinBerezinianJetExample.Q,
      Matrix.mul_apply, Matrix.diagonal_apply, Matrix.vecMul_diagonal, Fin.sum_univ_succ]

theorem witness5_cyclic_basis :
    ChiralHodgeDrazinBerezinianJetExample.W * ChiralHodgeDrazinBerezinianJetExample.N ^ 0 = E20 ∧
    ChiralHodgeDrazinBerezinianJetExample.W * ChiralHodgeDrazinBerezinianJetExample.N ^ 1 = E21 ∧
    ChiralHodgeDrazinBerezinianJetExample.W * ChiralHodgeDrazinBerezinianJetExample.N ^ 2 = E22 := by
  refine ⟨by rw [pow_zero, mul_one]; rfl, ?_, ?_⟩
  · rw [pow_one]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [ChiralHodgeDrazinBerezinianJetExample.W,
        ChiralHodgeDrazinBerezinianJetExample.N, E21, Matrix.mul_apply, Fin.sum_univ_succ]
  · rw [pow_two, ChiralHodgeDrazinBerezinianJetExample.NN]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [ChiralHodgeDrazinBerezinianJetExample.W,
        ChiralHodgeDrazinBerezinianJetExample.N2, E22, Matrix.mul_apply, Fin.sum_univ_succ]

theorem witness5_E20_exactOrder :
    ExactOrder ChiralHodgeDrazinBerezinianJetExample.W ChiralHodgeDrazinBerezinianJetExample.N 3 := by
  constructor
  · rw [N_pow_three_eq_zero, mul_zero]
  · intro j hj
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · intro h
      have h20 := congrFun (congrFun h 2) 0
      rw [witness5_cyclic_basis.1] at h20
      norm_num [E20, ChiralHodgeDrazinBerezinianJetExample.W] at h20
    · intro h
      have h21 := congrFun (congrFun h 2) 1
      rw [witness5_cyclic_basis.2.1] at h21
      norm_num [E21] at h21
    · intro h
      have h22 := congrFun (congrFun h 2) 2
      rw [witness5_cyclic_basis.2.2] at h22
      norm_num [E22] at h22

theorem witness5_E22_exactOrder : ExactOrder E22 ChiralHodgeDrazinBerezinianJetExample.N 1 := by
  constructor
  · rw [pow_one]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [E22, ChiralHodgeDrazinBerezinianJetExample.N, Matrix.mul_apply, Fin.sum_univ_succ]
  · intro j hj
    obtain rfl : j = 0 := by omega
    intro h
    have h22 := congrFun (congrFun h 2) 2
    norm_num [E22] at h22

theorem witness5_strict_order_drop : (1 : ℕ) < 3 := by omega

def uniformDensity5 : FaithfulDensityState (Fin 5) where
  eigenvalues _ := (1 / 5 : ℝ)
  p_pos _ := by norm_num
  p_sum := by norm_num

private theorem uniformDensity5_bkmWeight (i j : Fin 5) :
    uniformDensity5.bkmWeight i j = (1 / 5 : ℝ) := by
  simp [FaithfulDensityState.bkmWeight, uniformDensity5]

theorem witness5_bkm_gram_eq_one_fifth :
    ∀ i j : Fin 3,
      jetBKM uniformDensity5 ChiralHodgeDrazinBerezinianJetExample.W
          ChiralHodgeDrazinBerezinianJetExample.N 3 witness5_E20_exactOrder
          (Ideal.Quotient.mk (jetIdeal ℝ 3) (Polynomial.X ^ (i : ℕ)))
          (Ideal.Quotient.mk (jetIdeal ℝ 3) (Polynomial.X ^ (j : ℕ))) =
        if i = j then (1 / 5 : ℝ) else 0 := by
  have hjet (i j : Fin 3) :
      jetBKM uniformDensity5 ChiralHodgeDrazinBerezinianJetExample.W
          ChiralHodgeDrazinBerezinianJetExample.N 3 witness5_E20_exactOrder
          (Ideal.Quotient.mk (jetIdeal ℝ 3) (Polynomial.X ^ (i : ℕ)))
          (Ideal.Quotient.mk (jetIdeal ℝ 3) (Polynomial.X ^ (j : ℕ))) =
        ∑ a : Fin 5, ∑ b : Fin 5,
          (ChiralHodgeDrazinBerezinianJetExample.W *
            ChiralHodgeDrazinBerezinianJetExample.N ^ (i : ℕ)) b a *
          (ChiralHodgeDrazinBerezinianJetExample.W *
            ChiralHodgeDrazinBerezinianJetExample.N ^ (j : ℕ)) b a * (1 / 5 : ℝ) := by
    have hinc (k : Fin 3) :
        jetInclusion ChiralHodgeDrazinBerezinianJetExample.W
            ChiralHodgeDrazinBerezinianJetExample.N 3 witness5_E20_exactOrder
            (Ideal.Quotient.mk (jetIdeal ℝ 3) (Polynomial.X ^ (k : ℕ))) =
          ChiralHodgeDrazinBerezinianJetExample.W *
            ChiralHodgeDrazinBerezinianJetExample.N ^ (k : ℕ) := by
      change synthesis (K := ℝ) ChiralHodgeDrazinBerezinianJetExample.W
        ChiralHodgeDrazinBerezinianJetExample.N (Polynomial.X ^ (k : ℕ)) = _
      simp [synthesis_apply]
    change uniformDensity5.bkmBilinForm
        (jetInclusion ChiralHodgeDrazinBerezinianJetExample.W
          ChiralHodgeDrazinBerezinianJetExample.N 3 witness5_E20_exactOrder
          (Ideal.Quotient.mk (jetIdeal ℝ 3) (Polynomial.X ^ (i : ℕ))))
        (jetInclusion ChiralHodgeDrazinBerezinianJetExample.W
          ChiralHodgeDrazinBerezinianJetExample.N 3 witness5_E20_exactOrder
          (Ideal.Quotient.mk (jetIdeal ℝ 3) (Polynomial.X ^ (j : ℕ)))) = _
    rw [hinc i, hinc j]
    change uniformDensity5.bkmInnerProduct
      (ChiralHodgeDrazinBerezinianJetExample.W *
        ChiralHodgeDrazinBerezinianJetExample.N ^ (i : ℕ))
      (ChiralHodgeDrazinBerezinianJetExample.W *
        ChiralHodgeDrazinBerezinianJetExample.N ^ (j : ℕ)) = _
    unfold FaithfulDensityState.bkmInnerProduct
    simp_rw [uniformDensity5_bkmWeight]
  intro i j
  rw [hjet i j]
  fin_cases i <;> fin_cases j <;>
    simp only [witness5_cyclic_basis.1, witness5_cyclic_basis.2.1, witness5_cyclic_basis.2.2] <;>
    norm_num [E20, E21, E22, ChiralHodgeDrazinBerezinianJetExample.W, Fin.sum_univ_succ]

theorem witness5_chiral_reflection :
    ChiralHodgeDrazinBerezinianJetExample.Γ * ChiralHodgeDrazinBerezinianJetExample.N *
      ChiralHodgeDrazinBerezinianJetExample.Γ = -ChiralHodgeDrazinBerezinianJetExample.N ∧
    ChiralHodgeDrazinBerezinianJetExample.Γ * ChiralHodgeDrazinBerezinianJetExample.W *
      ChiralHodgeDrazinBerezinianJetExample.Γ = ChiralHodgeDrazinBerezinianJetExample.W ∧
    ChiralHodgeDrazinBerezinianJetExample.Γ *
      (ChiralHodgeDrazinBerezinianJetExample.W * ChiralHodgeDrazinBerezinianJetExample.N ^ 0) *
      ChiralHodgeDrazinBerezinianJetExample.Γ =
      ChiralHodgeDrazinBerezinianJetExample.W * ChiralHodgeDrazinBerezinianJetExample.N ^ 0 ∧
    ChiralHodgeDrazinBerezinianJetExample.Γ *
      (ChiralHodgeDrazinBerezinianJetExample.W * ChiralHodgeDrazinBerezinianJetExample.N ^ 1) *
      ChiralHodgeDrazinBerezinianJetExample.Γ =
      -(ChiralHodgeDrazinBerezinianJetExample.W * ChiralHodgeDrazinBerezinianJetExample.N ^ 1) ∧
    ChiralHodgeDrazinBerezinianJetExample.Γ *
      (ChiralHodgeDrazinBerezinianJetExample.W * ChiralHodgeDrazinBerezinianJetExample.N ^ 2) *
      ChiralHodgeDrazinBerezinianJetExample.Γ =
      ChiralHodgeDrazinBerezinianJetExample.W * ChiralHodgeDrazinBerezinianJetExample.N ^ 2 := by
  have hN : ChiralHodgeDrazinBerezinianJetExample.Γ * ChiralHodgeDrazinBerezinianJetExample.N *
      ChiralHodgeDrazinBerezinianJetExample.Γ = -ChiralHodgeDrazinBerezinianJetExample.N := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [ChiralHodgeDrazinBerezinianJetExample.Γ, ChiralHodgeDrazinBerezinianJetExample.N,
        Matrix.mul_apply, Matrix.diagonal_apply, Matrix.vecMul_diagonal, Fin.sum_univ_succ]
  have hW : ChiralHodgeDrazinBerezinianJetExample.Γ * ChiralHodgeDrazinBerezinianJetExample.W *
      ChiralHodgeDrazinBerezinianJetExample.Γ = ChiralHodgeDrazinBerezinianJetExample.W := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [ChiralHodgeDrazinBerezinianJetExample.Γ, ChiralHodgeDrazinBerezinianJetExample.W,
        Matrix.mul_apply, Matrix.diagonal_apply, Matrix.vecMul_diagonal, Fin.sum_univ_succ]
  have h0 : ChiralHodgeDrazinBerezinianJetExample.Γ *
      (ChiralHodgeDrazinBerezinianJetExample.W * ChiralHodgeDrazinBerezinianJetExample.N ^ 0) *
      ChiralHodgeDrazinBerezinianJetExample.Γ =
      ChiralHodgeDrazinBerezinianJetExample.W * ChiralHodgeDrazinBerezinianJetExample.N ^ 0 := by
    rw [pow_zero, mul_one]
    exact hW
  have h1 : ChiralHodgeDrazinBerezinianJetExample.Γ *
      (ChiralHodgeDrazinBerezinianJetExample.W * ChiralHodgeDrazinBerezinianJetExample.N ^ 1) *
      ChiralHodgeDrazinBerezinianJetExample.Γ =
      -(ChiralHodgeDrazinBerezinianJetExample.W * ChiralHodgeDrazinBerezinianJetExample.N ^ 1) := by
    rw [pow_one]
    calc
      ChiralHodgeDrazinBerezinianJetExample.Γ *
          (ChiralHodgeDrazinBerezinianJetExample.W * ChiralHodgeDrazinBerezinianJetExample.N) *
          ChiralHodgeDrazinBerezinianJetExample.Γ
          = ChiralHodgeDrazinBerezinianJetExample.Γ * ChiralHodgeDrazinBerezinianJetExample.W *
              (ChiralHodgeDrazinBerezinianJetExample.Γ * ChiralHodgeDrazinBerezinianJetExample.Γ) *
              ChiralHodgeDrazinBerezinianJetExample.N *
              ChiralHodgeDrazinBerezinianJetExample.Γ := by
            rw [ChiralHodgeDrazinBerezinianJetExample.Γ_sq, mul_one]
            noncomm_ring
      _ = (ChiralHodgeDrazinBerezinianJetExample.Γ * ChiralHodgeDrazinBerezinianJetExample.W *
              ChiralHodgeDrazinBerezinianJetExample.Γ) *
            (ChiralHodgeDrazinBerezinianJetExample.Γ * ChiralHodgeDrazinBerezinianJetExample.N *
              ChiralHodgeDrazinBerezinianJetExample.Γ) := by noncomm_ring
      _ = ChiralHodgeDrazinBerezinianJetExample.W *
            (-ChiralHodgeDrazinBerezinianJetExample.N) := by rw [hW, hN]
      _ = -(ChiralHodgeDrazinBerezinianJetExample.W *
            ChiralHodgeDrazinBerezinianJetExample.N) := by noncomm_ring
  have h2 : ChiralHodgeDrazinBerezinianJetExample.Γ *
      (ChiralHodgeDrazinBerezinianJetExample.W * ChiralHodgeDrazinBerezinianJetExample.N ^ 2) *
      ChiralHodgeDrazinBerezinianJetExample.Γ =
      ChiralHodgeDrazinBerezinianJetExample.W * ChiralHodgeDrazinBerezinianJetExample.N ^ 2 := by
    rw [pow_two]
    have hG : ChiralHodgeDrazinBerezinianJetExample.Γ * ChiralHodgeDrazinBerezinianJetExample.Γ =
        1 := ChiralHodgeDrazinBerezinianJetExample.Γ_sq
    calc
      ChiralHodgeDrazinBerezinianJetExample.Γ *
          (ChiralHodgeDrazinBerezinianJetExample.W *
            (ChiralHodgeDrazinBerezinianJetExample.N * ChiralHodgeDrazinBerezinianJetExample.N)) *
          ChiralHodgeDrazinBerezinianJetExample.Γ
          = ChiralHodgeDrazinBerezinianJetExample.Γ * ChiralHodgeDrazinBerezinianJetExample.W *
              (ChiralHodgeDrazinBerezinianJetExample.Γ * ChiralHodgeDrazinBerezinianJetExample.Γ) *
              ChiralHodgeDrazinBerezinianJetExample.N *
              (ChiralHodgeDrazinBerezinianJetExample.Γ * ChiralHodgeDrazinBerezinianJetExample.Γ) *
              ChiralHodgeDrazinBerezinianJetExample.N *
              ChiralHodgeDrazinBerezinianJetExample.Γ := by
            rw [hG, mul_one, mul_one]
            noncomm_ring
      _ = (ChiralHodgeDrazinBerezinianJetExample.Γ * ChiralHodgeDrazinBerezinianJetExample.W *
              ChiralHodgeDrazinBerezinianJetExample.Γ) *
            (ChiralHodgeDrazinBerezinianJetExample.Γ * ChiralHodgeDrazinBerezinianJetExample.N *
              ChiralHodgeDrazinBerezinianJetExample.Γ) *
            (ChiralHodgeDrazinBerezinianJetExample.Γ * ChiralHodgeDrazinBerezinianJetExample.N *
              ChiralHodgeDrazinBerezinianJetExample.Γ) := by noncomm_ring
      _ = ChiralHodgeDrazinBerezinianJetExample.W *
            (-ChiralHodgeDrazinBerezinianJetExample.N) *
            (-ChiralHodgeDrazinBerezinianJetExample.N) := by rw [hW, hN]
      _ = ChiralHodgeDrazinBerezinianJetExample.W *
            (ChiralHodgeDrazinBerezinianJetExample.N *
              ChiralHodgeDrazinBerezinianJetExample.N) := by noncomm_ring
  exact ⟨hN, hW, h0, h1, h2⟩

theorem witness5_pin_parity_contrast :
    evenRank 3 = 2 ∧
    oddRank 3 = 1 ∧
    indexParity (α := Fin (evenRank 3)) (β := Fin (oddRank 3)) = 1 ∧
    defect (canonical (1 : F₂)) = 1 ∧
    kleinClass (indexParity (α := Fin (evenRank 3)) (β := Fin (oddRank 3)) *
      defect (canonical (1 : F₂))) ≠ 0 ∧
    evenRank 2 = 1 ∧
    oddRank 2 = 1 ∧
    indexParity (α := Fin (evenRank 2)) (β := Fin (oddRank 2)) = 0 ∧
    kleinClass (indexParity (α := Fin (evenRank 2)) (β := Fin (oddRank 2)) *
      defect (canonical (1 : F₂))) = 0 := by
  have he3 : evenRank 3 = 2 := rfl
  have ho3 : oddRank 3 = 1 := rfl
  have hp3 : indexParity (α := Fin (evenRank 3)) (β := Fin (oddRank 3)) = 1 := by
    rw [cyclic_index_parity]
    decide
  have hd : defect (canonical (1 : F₂)) = 1 := canonical_defect 1
  have hk1 : kleinClass (indexParity (α := Fin (evenRank 3)) (β := Fin (oddRank 3)) *
      defect (canonical (1 : F₂))) ≠ 0 := by
    rw [hp3, hd, mul_one]
    exact kleinClass_one_ne_zero
  have he2 : evenRank 2 = 1 := rfl
  have ho2 : oddRank 2 = 1 := rfl
  have hp2 : indexParity (α := Fin (evenRank 2)) (β := Fin (oddRank 2)) = 0 := by
    rw [cyclic_index_parity]
    exact CharP.cast_eq_zero F₂ 2
  have hk0 : kleinClass (indexParity (α := Fin (evenRank 2)) (β := Fin (oddRank 2)) *
      defect (canonical (1 : F₂))) = 0 := by
    rw [hp2, zero_mul]
    exact (kleinClass_eq_zero_iff 0).mpr rfl
  exact ⟨he3, ho3, hp3, hd, hk1, he2, ho2, hp2, hk0⟩

theorem witness5_pin_parity_lift_contrast
    (E3 : ProjectiveLift (Matrix (Fin (evenRank 3)) (Fin (evenRank 3)) ℝ)ˣ)
    (O3 : ProjectiveLift (Matrix (Fin (oddRank 3)) (Fin (oddRank 3)) ℝ)ˣ)
    (h3 : defect E3.multiplier = defect O3.multiplier) (hd3 : defect E3.multiplier = 1)
    (E2 : ProjectiveLift (Matrix (Fin (evenRank 2)) (Fin (evenRank 2)) ℝ)ˣ)
    (O2 : ProjectiveLift (Matrix (Fin (oddRank 2)) (Fin (oddRank 2)) ℝ)ˣ)
    (h2 : defect E2.multiplier = defect O2.multiplier) :
    H2π Coeff (nativeCocycle (subtract (dimensionMultiplier (evenRank 3) E3.multiplier)
      (dimensionMultiplier (oddRank 3) O3.multiplier))) ≠ 0 ∧
    H2π Coeff (nativeCocycle (subtract (dimensionMultiplier (evenRank 2) E2.multiplier)
      (dimensionMultiplier (oddRank 2) O2.multiplier))) = 0 := by
  rw [cyclic_pin_class 3 E3 O3 h3, cyclic_pin_class 2 E2 O2 h2,
    show ((3 : ℕ) : F₂) = 1 by decide, hd3, mul_one,
    show ((2 : ℕ) : F₂) = 0 from CharP.cast_eq_zero F₂ 2, zero_mul]
  exact ⟨kleinClass_one_ne_zero, (kleinClass_eq_zero_iff 0).mpr rfl⟩

def P₂ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
def A₂ : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
def B₂ : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 1, 0]

theorem bridge_matrix_noncommutative_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A := by
  refine ⟨A₂, B₂, ?_⟩
  intro h
  have h00 := congrFun (congrFun h 0) 0
  norm_num [A₂, B₂, Matrix.mul_apply, Fin.sum_univ_succ] at h00

theorem witness2_projector_curvature_nonzero :
    P₂ * P₂ = P₂ ∧
    A₂ * B₂ ≠ B₂ * A₂ ∧
    projectorCurvature P₂ A₂ B₂ =
      P₂ * B₂ * (1 - P₂) * A₂ * P₂ - P₂ * A₂ * (1 - P₂) * B₂ * P₂ ∧
    projectorCurvature P₂ A₂ B₂ =
      comm (P₂ * A₂ * P₂) (P₂ * B₂ * P₂) - P₂ * comm A₂ B₂ * P₂ ∧
    projectorCurvature P₂ A₂ B₂ = !![-1, 0; 0, 0] ∧
    projectorCurvature P₂ A₂ B₂ ≠ 0 ∧
    (projectorCurvature P₂ A₂ B₂).trace = -1 ∧
    (projectorCurvature P₂ A₂ B₂).trace ≠ 0 := by
  have hP : P₂ * P₂ = P₂ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [P₂, Matrix.mul_apply, Fin.sum_univ_succ]
  have hAB : A₂ * B₂ ≠ B₂ * A₂ := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    norm_num [A₂, B₂, Matrix.mul_apply, Fin.sum_univ_succ] at h00
  have hpeirce := projector_curvature_peirce P₂ A₂ B₂ hP
  have hcomp := curvature_is_compression_defect P₂ A₂ B₂ hP
  have hval : projectorCurvature P₂ A₂ B₂ = !![-1, 0; 0, 0] := by
    rw [hpeirce]
    ext i j
    fin_cases i <;> fin_cases j <;>
      · simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ]
        norm_num [P₂, A₂, B₂]
  have hne : projectorCurvature P₂ A₂ B₂ ≠ 0 := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    rw [hval] at h00
    norm_num at h00
  have htr : (projectorCurvature P₂ A₂ B₂).trace = -1 := by
    rw [hval]
    norm_num [Matrix.trace, Fin.sum_univ_succ]
  have htr_ne : (projectorCurvature P₂ A₂ B₂).trace ≠ 0 := by
    rw [htr]
    norm_num
  exact ⟨hP, hAB, hpeirce, hcomp, hval, hne, htr, htr_ne⟩

end ConcreteWitnesses

end InfoGeometry.Physics.ChiralCyclicSpectralSchemeBridge
