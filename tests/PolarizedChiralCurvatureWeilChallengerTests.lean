/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Physics.ChiralHodgeDiracDrazinBerezinianBridge
import InfoGeometry.Physics.ChiralHodgeDrazinBerezinianLocalIndex
import InfoGeometry.Physics.ChiralHodgeDrazinBerezinianJetExample
import InfoGeometry.Physics.PolarizedChiralCurvatureGram
import InfoGeometry.Physics.OperatorWeightedWeilPositivity
import InfoGeometry.Physics.KleinPinPolarizedWeilDescent
import InfoGeometry.Canonical.PolarizedChiralCurvatureWeilBridge
import InfoGeometry.Canonical.SpectralBirmanKreinLivsicErlangenBridge
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Gate-2 Challenger Regression & Boundary Tests: Polarized Chiral Curvature–Weil

Empirical and boundary probes complementing `PolarizedChiralCurvatureWeilAcceptanceTests`:
1. Non-uniform faithful state `p = (1/10, 2/10, 3/10, 2/10, 2/10)`: BKM positivity,
   `reflected_pair_negative`, and collapsed feature nonnegativity.
2. Boundary case `k = 0` (invertible Dirac operator on `Fin 2`) vs `k ≥ 1` in `toBismutTriple`
   and `chiralTriple_mckean_singer_exprel_magnus`.
3. Non-trivial involution `σ ≠ id` (`Equiv.swap 0 1`) in `operator_critical_line_criterion`
   and `PolarizedFamily.polarized_chiral_curvature_weil_positive_realization`, plus a
   non-trivial free `KleinGroup` action (`X = KleinGroup`) with non-trivial `frame`/`phase`.
4. Concrete instantiation of the bridge theorems left uninstantiated in acceptance tests:
   `chiralFeature_kato_drazin_bkm_cramer_rao`, `clifford_orthogonal_flow_curvatureGram_invariant`
   at `t = 1 ≠ 0`, `relativeBerezinian_chiral_local_index_peirce` on `Fin 2 ⊕ Fin 2`, and
   `polarizedPinFamily_anomaly_matches_fiveGen`.
-/

set_option autoImplicit false

noncomputable section

namespace PolarizedChiralCurvatureWeilChallengerTests

open Matrix
open scoped BigOperators Matrix

open InfoGeometry.Canonical
open InfoGeometry.Canonical.PolarizedChiralCurvatureWeilBridge
open InfoGeometry.Physics.ChiralHodgeDiracDrazinBerezinianBridge
open InfoGeometry.Physics.ChiralHodgeDrazinBerezinianLocalIndex
open InfoGeometry.Physics.ChiralHodgeDrazinBerezinianJetExample
open InfoGeometry.Physics.PolarizedChiralCurvatureGram
open InfoGeometry.Physics.OperatorWeightedWeilPositivity
open InfoGeometry.Physics.KleinPinPolarizedWeilDescent

-- ============================================================================
-- Section 1: Non-uniform faithful state p = (1/10, 2/10, 3/10, 2/10, 2/10)
-- ============================================================================

def pNonUnif : Fin 5 → ℝ := ![1 / 10, 2 / 10, 3 / 10, 2 / 10, 2 / 10]

theorem pNonUnif_pos : ∀ i, 0 < pNonUnif i := by
  intro i
  fin_cases i <;> norm_num [pNonUnif]

theorem pNonUnif_normalized : (∑ i : Fin 5, pNonUnif i) = 1 := by
  simp [pNonUnif, Fin.sum_univ_five]
  norm_num

theorem probe_nonuniform_bkm_positive_and_reflected_negative :
    0 < FiniteTomitaKuboMori.kuboPair pNonUnif (chiralFeature triple A B 2) (chiralFeature triple A B 2) ∧
    FiniteTomitaKuboMori.kuboPair pNonUnif (chiralFeature triple A B 2) (chiralFeature triple A B 2) = 3 / 10 ∧
    operatorWeil pNonUnif jordanEvenFeatures jordanSwap (basisVector 0 - basisVector (jordanSwap 0)) < 0 ∧
    (∀ w : Fin 2 → ℝ, 0 ≤ operatorWeil pNonUnif
      (fun _ : Fin 2 => chiralFeature triple A B 2) jordanSwap w) := by
  have hpos := jordan_second_gram_positive pNonUnif pNonUnif_pos
  have h2_val : FiniteTomitaKuboMori.kuboPair pNonUnif
      (chiralFeature triple A B 2) (chiralFeature triple A B 2) = 3 / 10 := by
    have hf2 : chiralFeature triple A B 2 =
        Matrix.of (fun i j : Fin 5 => if i = 2 ∧ j = 2 then (1 : ℝ) else 0) := by
      unfold chiralFeature
      rw [curvature_W, triple_N, pow_two, NN, triple_Q]
      change Γ * W * N2 * Q = _
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [Γ, W, N2, Q, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.vecMul_diagonal,
          Fin.sum_univ_succ]
    rw [hf2]
    unfold FiniteTomitaKuboMori.kuboPair FiniteTomitaKuboMori.hsPair
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (2 : Fin 5)]
    · rw [Finset.sum_eq_single (2 : Fin 5)]
      · simp [FiniteTomitaKuboMori.kuboAction, pNonUnif, ModularLogarithmicMean.logMean_same]
      · intro j _ hj; simp [FiniteTomitaKuboMori.kuboAction, hj]
      · simp
    · intro i _ hi; simp [FiniteTomitaKuboMori.kuboAction, hi]
    · simp
  have hne01 : jordanEvenFeatures 0 ≠ jordanEvenFeatures (jordanSwap 0) := by
    intro heq
    have h00 := congrFun (congrFun heq 2) 0
    have hf0 : chiralFeature triple A B 0 =
        Matrix.of (fun i j : Fin 5 => if i = 2 ∧ j = 0 then (1 : ℝ) else 0) := by
      unfold chiralFeature
      rw [curvature_W, pow_zero, mul_one, triple_Q]
      change Γ * W * Q = _
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [Γ, W, Q, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.vecMul_diagonal,
          Fin.sum_univ_succ]
    have hf2 : chiralFeature triple A B 2 =
        Matrix.of (fun i j : Fin 5 => if i = 2 ∧ j = 2 then (1 : ℝ) else 0) := by
      unfold chiralFeature
      rw [curvature_W, triple_N, pow_two, NN, triple_Q]
      change Γ * W * N2 * Q = _
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [Γ, W, N2, Q, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.vecMul_diagonal,
          Fin.sum_univ_succ]
    simp [jordanEvenFeatures, jordanSwap, hf0, hf2] at h00
  have hneg := reflected_pair_negative pNonUnif pNonUnif_pos jordanEvenFeatures jordanSwap
    (fun i => by fin_cases i <;> rfl) 0 hne01
  have hcol := (operator_weil_positivity_iff_features pNonUnif pNonUnif_pos
    (fun _ : Fin 2 => chiralFeature triple A B 2) jordanSwap
    (fun i => by fin_cases i <;> rfl)).mpr (fun _ => rfl)
  exact ⟨hpos, h2_val, hneg, hcol⟩

-- ============================================================================
-- Section 2: Boundary case k = 0 (invertible Dirac) vs k = 1 in toBismutTriple
-- ============================================================================

def inv2d : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
def inv2delta : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 1, 0]
def inv2Gamma : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, -1]

theorem inv2_d_delta_noncomm : inv2d * inv2delta ≠ inv2delta * inv2d := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  norm_num [inv2d, inv2delta, Matrix.mul_apply, Fin.sum_univ_two] at h00

def inv2Triple : ChiralHodgeDrazinTriple (Fin 2) where
  d := inv2d
  δ := inv2delta
  Γ := inv2Gamma
  d_sq := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [inv2d, Matrix.mul_apply, Fin.sum_univ_two]
  δ_sq := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [inv2delta, Matrix.mul_apply, Fin.sum_univ_two]
  Γ_sq := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [inv2Gamma, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.one_apply, Fin.sum_univ_two]
  Γ_d := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [inv2Gamma, inv2d, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.vecMul_diagonal, Fin.sum_univ_two]
  Γ_δ := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [inv2Gamma, inv2delta, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.vecMul_diagonal, Fin.sum_univ_two]
  D_D :=
    { inverse := inv2d + inv2delta
      index := 0
      commute := rfl
      reflexive := by
        ext i j; fin_cases i <;> fin_cases j <;>
          norm_num [inv2d, inv2delta, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two]
      power := by
        ext i j; fin_cases i <;> fin_cases j <;>
          norm_num [inv2d, inv2delta, Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two] }

theorem probe_k0_toBismutTriple :
    inv2Triple.k = 0 ∧
    (toBismutTriple inv2Triple).k = 1 ∧
    inv2Triple.P = 1 ∧
    inv2Triple.Q = 0 ∧
    (toBismutTriple inv2Triple).N = 0 ∧
    chiralCurvatureMoment inv2Triple inv2d inv2delta 0 = 0 ∧
    inv2Triple.Γ.trace = 0 := by
  have hP : inv2Triple.P = 1 := by
    change (inv2d + inv2delta) * (inv2d + inv2delta) = 1
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [inv2d, inv2delta, Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]
  have hQ : inv2Triple.Q = 0 := by
    change 1 - inv2Triple.P = 0
    rw [hP, sub_self]
  have hN : (toBismutTriple inv2Triple).N = 0 := by
    rw [(toBismutTriple_projections inv2Triple).2.2.2.2.1]
    unfold ChiralHodgeDrazinTriple.N
    rw [hQ, mul_zero]
  have hmom : chiralCurvatureMoment inv2Triple inv2d inv2delta 0 = 0 :=
    chiral_curvature_truncation inv2Triple inv2d inv2delta 0 le_rfl
  have htr : inv2Triple.Γ.trace = 0 := by
    rw [inv2Triple.index_localization, hQ, mul_zero, Matrix.trace_zero]
  exact ⟨rfl, rfl, hP, hQ, hN, hmom, htr⟩

def nil2Triple : ChiralHodgeDrazinTriple (Fin 2) where
  d := inv2d
  δ := 0
  Γ := inv2Gamma
  d_sq := inv2Triple.d_sq
  δ_sq := by simp
  Γ_sq := inv2Triple.Γ_sq
  Γ_d := inv2Triple.Γ_d
  Γ_δ := by simp
  D_D :=
    { inverse := 0
      index := 2
      commute := by simp
      reflexive := by simp
      power := by
        rw [mul_zero, add_zero, pow_two]
        exact inv2Triple.d_sq.symm }

theorem probe_k2_mckean_singer_magnus :
    nil2Triple.k = 2 ∧
    (toBismutTriple nil2Triple).k = 3 ∧
    Matrix.trace ((toBismutTriple nil2Triple).Γ *
      NormedSpace.exp ((-1 : ℝ) • (toBismutTriple nil2Triple).Δ)) =
      Matrix.trace (nil2Triple.Γ * nil2Triple.Q) := by
  have hms := chiralTriple_mckean_singer_exprel_magnus nil2Triple (by decide : 1 ≤ nil2Triple.k) 1 0 0
  exact ⟨rfl, rfl, hms.2.1⟩

-- ============================================================================
-- Section 3: Non-trivial involution σ ≠ id & free KleinGroup PolarizedFamily
-- ============================================================================

private def offLinePair : Fin 2 → ℂ :=
  ![((3 / 4 : ℝ) : ℂ) + Complex.I, ((1 / 4 : ℝ) : ℂ) + Complex.I]

private lemma offLinePair_inj : Function.Injective offLinePair := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · rfl
  · exfalso
    have hre := congrArg Complex.re hij
    simp [offLinePair] at hre
    norm_num at hre
  · exfalso
    have hre := congrArg Complex.re hij
    simp [offLinePair] at hre
    norm_num at hre
  · rfl

private lemma offLinePair_symm (i : Fin 2) :
    offLinePair (jordanSwap i) = 1 - star (offLinePair i) := by
  fin_cases i <;> apply Complex.ext <;> simp [offLinePair, jordanSwap] <;> norm_num

private def freeKleinPolarizedFamily :
    PolarizedFamily KleinPresentedGroup.KleinGroup (Fin 5) where
  chiral :=
    { T := fun _ => triple
      A := fun _ => A
      B := fun _ => B
      U := fun _ => KleinEquivariantMaurerCartan.scalarSign 1
      hD := fun _ _ => by
        simp [KleinEquivariantMaurerCartan.transport, KleinEquivariantMaurerCartan.scalarSign,
          show (1 : KleinBerezinianCocycle.F₂) ≠ 0 by decide]
      hQ := fun _ _ => by
        simp [KleinEquivariantMaurerCartan.transport, KleinEquivariantMaurerCartan.scalarSign,
          show (1 : KleinBerezinianCocycle.F₂) ≠ 0 by decide]
      hΓ := fun _ _ => by
        simp [KleinEquivariantMaurerCartan.transport, KleinEquivariantMaurerCartan.scalarSign,
          show (1 : KleinBerezinianCocycle.F₂) ≠ 0 by decide]
      hk := fun _ _ => rfl
      hA := fun _ _ => by
        simp [KleinEquivariantMaurerCartan.transport, KleinEquivariantMaurerCartan.scalarSign,
          show (1 : KleinBerezinianCocycle.F₂) ≠ 0 by decide]
      hB := fun _ _ => by
        simp [KleinEquivariantMaurerCartan.transport, KleinEquivariantMaurerCartan.scalarSign,
          show (1 : KleinBerezinianCocycle.F₂) ≠ 0 by decide] }
  p := fun _ => pNonUnif
  positive := fun _ => pNonUnif_pos
  frame := fun _ => KleinEquivariantMaurerCartan.scalarSign 1
  phase := fun _ _ => 1
  p_invariant := fun _ _ => rfl
  frame_rule := fun _ _ => rfl

/-- Non-trivial involution `σ = Equiv.swap 0 1` with `F 0 ≠ F 1` falsifies BOTH sides
of `operator_critical_line_criterion` and `polarized_chiral_curvature_weil_positive_realization`
consistently on a non-uniform `p` and free `KleinGroup` action! -/
theorem probe_nontrivial_involution_critical_line :
    ((∀ v : Fin 2 → ℝ, 0 ≤ operatorWeil pNonUnif jordanEvenFeatures jordanSwap v) ↔
      ∀ i : Fin 2, (offLinePair i).re = 1 / 2) ∧
    ¬ (∀ v : Fin 2 → ℝ, 0 ≤ operatorWeil pNonUnif jordanEvenFeatures jordanSwap v) ∧
    ¬ (∀ i : Fin 2, (offLinePair i).re = 1 / 2) ∧
    (let q0 : KleinGlobalBerezinianDescent.StrictFactor.BaseQuot
        (X := KleinPresentedGroup.KleinGroup) := Quotient.mk _ 1
     let j0 : Fin 2 → ℕ := ![0, 2]
     let arch0 : (Fin 2 → ℝ) → ℝ := fun v =>
       freeKleinPolarizedFamily.descendedWeil q0 j0 jordanSwap v
     let pole0 : (Fin 2 → ℝ) → ℝ := fun _ => 0
     let test0 : (Fin 2 → ℝ) → ℝ → ℝ := fun _ _ => 0
     (∀ t : Fin 2 → ℝ, 0 ≤ arch0 t + pole0 t + WeilPrimeDistribution.primeTerm (test0 t)) ↔
       ∀ i : Fin 2, (offLinePair i).re = 1 / 2) := by
  have hf0 : chiralFeature triple A B 0 =
      Matrix.of (fun r c : Fin 5 => if r = 2 ∧ c = 0 then (1 : ℝ) else 0) := by
    unfold chiralFeature
    rw [curvature_W, pow_zero, mul_one, triple_Q]
    change Γ * W * Q = _
    ext r c; fin_cases r <;> fin_cases c <;>
      norm_num [Γ, W, Q, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.vecMul_diagonal, Fin.sum_univ_succ]
  have hf2 : chiralFeature triple A B 2 =
      Matrix.of (fun r c : Fin 5 => if r = 2 ∧ c = 2 then (1 : ℝ) else 0) := by
    unfold chiralFeature
    rw [curvature_W, triple_N, pow_two, NN, triple_Q]
    change Γ * W * N2 * Q = _
    ext r c; fin_cases r <;> fin_cases c <;>
      norm_num [Γ, W, N2, Q, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.vecMul_diagonal, Fin.sum_univ_succ]
  have hsep : ∀ i : Fin 2, jordanSwap i ≠ i →
      jordanEvenFeatures (jordanSwap i) ≠ jordanEvenFeatures i := by
    intro i _ heq
    have h00 := congrFun (congrFun heq 2) 0
    fin_cases i <;> simp [jordanEvenFeatures, jordanSwap, hf0, hf2] at h00
  have hcrit := operator_critical_line_criterion pNonUnif pNonUnif_pos jordanEvenFeatures
    jordanSwap (fun i => by fin_cases i <;> rfl) hsep
    offLinePair offLinePair_inj offLinePair_symm id Function.surjective_id
  have hnot_re : ¬ (∀ i : Fin 2, (offLinePair i).re = 1 / 2) := by
    intro h
    have h0 := h 0
    simp [offLinePair] at h0
    norm_num at h0
  refine ⟨hcrit, fun hpos => hnot_re (hcrit.mp hpos), hnot_re, ?_⟩
  intro q0 j0 arch0 pole0 test0
  have hsep_desc : ∀ i : Fin 2, jordanSwap i ≠ i →
      freeKleinPolarizedFamily.descendedFeature q0 (j0 (jordanSwap i)) ≠
        freeKleinPolarizedFamily.descendedFeature q0 (j0 i) := by
    intro i _ heq
    have htr_id : ∀ M : Matrix (Fin 5) (Fin 5) ℝ,
        KleinEquivariantMaurerCartan.transport (KleinEquivariantMaurerCartan.scalarSign 1) M = M := by
      intro M
      simp [KleinEquivariantMaurerCartan.transport, KleinEquivariantMaurerCartan.scalarSign,
        show (1 : KleinBerezinianCocycle.F₂) ≠ 0 by decide]
    have h20 := congrFun (congrFun heq 2) 0
    change freeKleinPolarizedFamily.feature 1 (j0 (jordanSwap i)) 2 0 =
        freeKleinPolarizedFamily.feature 1 (j0 i) 2 0 at h20
    simp only [PolarizedFamily.feature, freeKleinPolarizedFamily, htr_id] at h20
    fin_cases i
    · simp [j0, jordanSwap, hf0, hf2] at h20
    · simp [j0, jordanSwap, hf0, hf2] at h20
  have hprime0 : ∀ t : Fin 2 → ℝ, WeilPrimeDistribution.primeTerm (test0 t) = 0 := by
    intro t
    unfold WeilPrimeDistribution.primeTerm WeilPrimeDistribution.primeKernel
    simp [test0]
  exact freeKleinPolarizedFamily.polarized_chiral_curvature_weil_positive_realization
    q0 j0 jordanSwap (fun i => by fin_cases i <;> rfl) hsep_desc
    offLinePair offLinePair_inj offLinePair_symm id Function.surjective_id
    test0 arch0 pole0 (fun t => by simp [arch0, pole0, hprime0 t])

-- ============================================================================
-- Section 4: Uninstantiated Bridge Theorems (`kato_drazin`, `clifford_flow`, `relativeBerezinian`)
-- ============================================================================

private def dualObs2 : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j => if i = 2 ∧ j = 2 then 1 else 0

private lemma dualObs2_unbiased :
    ∑ ij : Fin 5 × Fin 5, chiralFeature triple A B 2 ij.1 ij.2 * dualObs2 ij.1 ij.2 = 1 := by
  have hf2 : chiralFeature triple A B 2 = dualObs2 := by
    unfold chiralFeature
    rw [curvature_W, triple_N, pow_two, NN, triple_Q]
    change Γ * W * N2 * Q = dualObs2
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [Γ, W, N2, Q, dualObs2, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.vecMul_diagonal, Fin.sum_univ_succ]
  rw [hf2, Fintype.sum_prod_type, Finset.sum_eq_single (2 : Fin 5)]
  · rw [Finset.sum_eq_single (2 : Fin 5)]
    · simp [dualObs2]
    · intro j _ hj; simp [dualObs2, hj]
    · simp
  · intro i _ hi; simp [dualObs2, hi]
  · simp

theorem probe_kato_drazin_bkm_cramer_rao :
    1 ≤ FiniteTomitaKuboMori.kuboPair pNonUnif (chiralFeature triple A B 2) (chiralFeature triple A B 2) *
      (∑ m : Fin 5 × Fin 5,
        (ModularDrazinApplicationsBridge.bkmKernel pNonUnif pNonUnif m)⁻¹ * (dualObs2 m.1 m.2) ^ 2) :=
  (chiralFeature_kato_drazin_bkm_cramer_rao triple pNonUnif pNonUnif_pos A B dualObs2 2
    dualObs2_unbiased 0 0 0 0
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)).1.2.2.2

/-- Non-trivial `t = 1 ≠ 0` Clifford orthogonal flow invariance! -/
theorem probe_clifford_flow_t1 :
    let D := SpectralBirmanKreinLivsicErlangenBridge.witnessCliffordModular4
    let Umat := NormedSpace.exp ((1 : ℝ) • (D.J * D.H))
    Umatᵀ * Umat = 1 ∧ Umat * Umatᵀ = 1 := by
  let D := SpectralBirmanKreinLivsicErlangenBridge.witnessCliffordModular4
  have hU_left : (NormedSpace.exp ((1 : ℝ) • (D.J * D.H)))ᵀ *
      NormedSpace.exp ((1 : ℝ) • (D.J * D.H)) = 1 :=
    SpectralErlangenResolventBerezinian.real_orthogonal_spectral_flow_unitary D 1
  have hdet : IsUnit (NormedSpace.exp ((1 : ℝ) • (D.J * D.H))).det :=
    isUnit_iff_exists_inv.mpr ⟨(NormedSpace.exp ((1 : ℝ) • (D.J * D.H)))ᵀ.det, by
      rw [mul_comm, ← Matrix.det_mul, hU_left, Matrix.det_one]⟩
  have hU_right : NormedSpace.exp ((1 : ℝ) • (D.J * D.H)) *
      (NormedSpace.exp ((1 : ℝ) • (D.J * D.H)))ᵀ = 1 := by
    have hTU : (NormedSpace.exp ((1 : ℝ) • (D.J * D.H)))ᵀ =
        (NormedSpace.exp ((1 : ℝ) • (D.J * D.H)))⁻¹ := by
      calc (NormedSpace.exp ((1 : ℝ) • (D.J * D.H)))ᵀ
          = (NormedSpace.exp ((1 : ℝ) • (D.J * D.H)))ᵀ *
              (NormedSpace.exp ((1 : ℝ) • (D.J * D.H)) *
               (NormedSpace.exp ((1 : ℝ) • (D.J * D.H)))⁻¹) := by
              rw [Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
        _ = ((NormedSpace.exp ((1 : ℝ) • (D.J * D.H)))ᵀ *
              NormedSpace.exp ((1 : ℝ) • (D.J * D.H))) *
              (NormedSpace.exp ((1 : ℝ) • (D.J * D.H)))⁻¹ := (Matrix.mul_assoc _ _ _).symm
        _ = (NormedSpace.exp ((1 : ℝ) • (D.J * D.H)))⁻¹ := by rw [hU_left, Matrix.one_mul]
    rw [hTU, Matrix.mul_nonsing_inv _ hdet]
  let Uunit : (Matrix (Fin 4) (Fin 4) ℝ)ˣ :=
    ⟨NormedSpace.exp ((1 : ℝ) • (D.J * D.H)),
     (NormedSpace.exp ((1 : ℝ) • (D.J * D.H)))ᵀ, hU_right, hU_left⟩
  let T0 : ChiralHodgeDrazinTriple (Fin 4) :=
    { d := 0, δ := 0, Γ := 1, d_sq := by simp, δ_sq := by simp, Γ_sq := by simp,
      Γ_d := by simp, Γ_δ := by simp,
      D_D := { inverse := 0, index := 1, commute := by simp, reflexive := by simp, power := by simp } }
  have hflow := clifford_orthogonal_flow_curvatureGram_invariant D 1 T0 T0
    (0 : Matrix (Fin 4) (Fin 4) ℝ) 0 (fun _ : Fin 1 => 0) (by norm_num : (0 : ℝ) < 1 / 4)
    (by
      have hD0 : T0.D = 0 := by simp [T0, ChiralHodgeDrazinTriple.D]
      rw [hD0]
      simp [KleinEquivariantMaurerCartan.transport])
    (by
      have hQ : T0.Q = 1 := by
        simp [ChiralHodgeDrazinTriple.Q, DrazinPeirceSpectralResolvent.DrazinWitness.radical,
          DrazinPeirceSpectralResolvent.DrazinWitness.stable, T0]
      rw [hQ]
      simpa [KleinEquivariantMaurerCartan.transport, Uunit, one_smul] using hU_left.symm)
    (by simpa [T0, KleinEquivariantMaurerCartan.transport, Uunit, one_smul] using hU_left.symm)
  exact ⟨hflow.1, hflow.2.1⟩

instance : TopologicalSpace KleinPresentedGroup.KleinGroup := ⊥
instance : DiscreteTopology KleinPresentedGroup.KleinGroup := ⟨rfl⟩

private def freeKleinAtlas :
    KleinBerezinianVectorBundleCore.Atlas KleinPresentedGroup.KleinGroup Unit where
  baseSet _ := Set.univ
  isOpen_baseSet _ := isOpen_univ
  indexAt _ := ()
  mem_baseSet_at _ := Set.mem_univ _
  lift _ q := Quotient.out q
  lift_class _ q _ := Quotient.out_eq q
  deck _ _ _ := 1
  deck_lift _ _ q _ _ := one_smul _ _
  free g p hg := by
    change g * p = p at hg
    exact mul_right_cancel (hg.trans (one_mul p).symm)

private lemma f2_cases (x : KleinBerezinianCocycle.F₂) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private def twoProjectiveLift :
    KleinPinProjectiveLift.ProjectiveLift (Matrix (Fin 2) (Fin 2) ℝ)ˣ where
  z := KleinEquivariantMaurerCartan.scalarSign
  z_zero := by simp [KleinEquivariantMaurerCartan.scalarSign]
  z_add x y := by
    rcases f2_cases x with rfl | rfl <;> rcases f2_cases y with rfl | rfl <;>
      simp [KleinEquivariantMaurerCartan.scalarSign, show (1 : KleinBerezinianCocycle.F₂) ≠ 0 by decide,
        show (1 : KleinBerezinianCocycle.F₂) + 1 = 0 by decide]
  z_central t x := by
    by_cases ht : t = 0 <;> simp [KleinEquivariantMaurerCartan.scalarSign, ht]
  z_injective x y h := by
    rcases f2_cases x with rfl | rfl <;> rcases f2_cases y with rfl | rfl
    · rfl
    · exfalso
      have h00 := congrArg (fun u : (Matrix (Fin 2) (Fin 2) ℝ)ˣ =>
        (↑u : Matrix (Fin 2) (Fin 2) ℝ) 0 0) h
      simp [KleinEquivariantMaurerCartan.scalarSign, show (1 : KleinBerezinianCocycle.F₂) ≠ 0 by decide] at h00
      norm_num at h00
    · exfalso
      have h00 := congrArg (fun u : (Matrix (Fin 2) (Fin 2) ℝ)ˣ =>
        (↑u : Matrix (Fin 2) (Fin 2) ℝ) 0 0) h
      simp [KleinEquivariantMaurerCartan.scalarSign, show (1 : KleinBerezinianCocycle.F₂) ≠ 0 by decide] at h00
      norm_num at h00
    · rfl
  U _ := 1
  U_one := rfl
  c _ _ := 0
  mul_rule _ _ := by simp [KleinEquivariantMaurerCartan.scalarSign]

private def B22 : Matrix (Fin 2) (Fin 2) ℝ := 1
private def C22 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]

private def T_block22 : ChiralHodgeDrazinTriple (Fin 2 ⊕ Fin 2) where
  d := Matrix.fromBlocks 0 B22 0 0
  δ := Matrix.fromBlocks 0 0 C22 0
  Γ := ChiralHodgeIndexTrace.grading
  d_sq := by rw [Matrix.fromBlocks_multiply]; simp
  δ_sq := by rw [Matrix.fromBlocks_multiply]; simp
  Γ_sq := by
    rw [ChiralHodgeIndexTrace.grading, Matrix.diagonal_mul_diagonal]
    rw [show (fun x : Fin 2 ⊕ Fin 2 =>
        Sum.elim (fun _ => (1 : ℝ)) (fun _ => -1) x *
        Sum.elim (fun _ => (1 : ℝ)) (fun _ => -1) x) = fun _ => 1 from
      funext fun x => by rcases x with x | x <;> norm_num, Matrix.diagonal_one]
  Γ_d := by
    ext (i | i) (j | j) <;> simp [ChiralHodgeIndexTrace.grading, Matrix.fromBlocks, B22]
  Γ_δ := by
    ext (i | i) (j | j) <;> simp [ChiralHodgeIndexTrace.grading, Matrix.fromBlocks, C22]
  D_D :=
    { inverse := 0
      index := 4
      commute := by simp
      reflexive := by simp
      power := by
        rw [show (4 : ℕ) + 1 = 5 by decide, mul_zero]
        have hD : Matrix.fromBlocks (0 : Matrix (Fin 2) (Fin 2) ℝ) B22 0 0 +
            Matrix.fromBlocks 0 0 C22 0 = Matrix.fromBlocks 0 B22 C22 0 := by
          ext (i | i) (j | j) <;> simp
        rw [hD, pow_succ, pow_succ, pow_succ, pow_one]
        simp only [Matrix.fromBlocks_multiply, mul_zero, zero_mul, add_zero, zero_add]
        have hCC : C22 * C22 = 0 := by
          ext i j; fin_cases i <;> fin_cases j <;> norm_num [C22, Matrix.mul_apply, Fin.sum_univ_two]
        have hB : B22 = 1 := rfl
        simp [hB, hCC] }

private def T_Q22 : ChiralHodgeDrazinTriple (Fin 2 ⊕ Fin 2) where
  d := Matrix.fromBlocks !![0, 1; 0, 0] 0 0 0
  δ := Matrix.fromBlocks !![0, 0; 1, 0] 0 0 0
  Γ := Matrix.fromBlocks (diagonal ![1, -1]) 0 0 1
  d_sq := by
    rw [Matrix.fromBlocks_multiply]
    have h : (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) * !![0, 1; 0, 0] = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
    simp [h]
  δ_sq := by
    rw [Matrix.fromBlocks_multiply]
    have h : (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) * !![0, 0; 1, 0] = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
    simp [h]
  Γ_sq := by
    rw [Matrix.fromBlocks_multiply]
    have h : diagonal ![1, -1] * diagonal ![1, -1] = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.one_apply, Fin.sum_univ_two]
    simp [h, ← Matrix.fromBlocks_one]
  Γ_d := by
    ext (i | i) (j | j) <;>
      fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.fromBlocks, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.vecMul_diagonal, Fin.sum_univ_two]
  Γ_δ := by
    ext (i | i) (j | j) <;>
      fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.fromBlocks, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.vecMul_diagonal, Fin.sum_univ_two]
  D_D :=
    { inverse := Matrix.fromBlocks !![0, 1; 1, 0] 0 0 0
      index := 1
      commute := by
        have hd : (Matrix.fromBlocks !![0, 1; 0, 0] 0 0 0 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) +
            Matrix.fromBlocks !![0, 0; 1, 0] 0 0 0 =
            Matrix.fromBlocks !![0, 1; 1, 0] 0 0 0 := by
          ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> norm_num
        rw [hd]
      reflexive := by
        have hd : (Matrix.fromBlocks !![0, 1; 0, 0] 0 0 0 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) +
            Matrix.fromBlocks !![0, 0; 1, 0] 0 0 0 =
            Matrix.fromBlocks !![0, 1; 1, 0] 0 0 0 := by
          ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> norm_num
        rw [hd, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
        have h : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) * !![0, 1; 1, 0] = 1 := by
          ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]
        simp [h]
      power := by
        have hd : (Matrix.fromBlocks !![0, 1; 0, 0] 0 0 0 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) +
            Matrix.fromBlocks !![0, 0; 1, 0] 0 0 0 =
            Matrix.fromBlocks !![0, 1; 1, 0] 0 0 0 := by
          ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> norm_num
        rw [hd, pow_two, pow_one, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
        have h : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) * !![0, 1; 1, 0] = 1 := by
          ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]
        simp [h] }

theorem block22_noncomm : T_Q22.d * T_Q22.δ ≠ T_Q22.δ * T_Q22.d := by
  intro h
  have h00 := congrFun (congrFun h (Sum.inl 0)) (Sum.inl 0)
  norm_num [T_Q22, Matrix.fromBlocks, Matrix.mul_apply] at h00

private def freeFpin22 :
    PolarizedPinFamily KleinPresentedGroup.KleinGroup (Fin 2) (Fin 2) where
  polarized :=
    { chiral :=
        { T := fun _ => T_block22
          A := fun _ => 0
          B := fun _ => 0
          U := fun _ => 1
          hD := fun _ _ => by simp [KleinEquivariantMaurerCartan.transport]
          hQ := fun _ _ => by simp [KleinEquivariantMaurerCartan.transport]
          hΓ := fun _ _ => by simp [KleinEquivariantMaurerCartan.transport]
          hk := fun _ _ => rfl
          hA := fun _ _ => by simp [KleinEquivariantMaurerCartan.transport]
          hB := fun _ _ => by simp [KleinEquivariantMaurerCartan.transport] }
      p := fun _ _ => 1 / 4
      positive := fun _ _ => by norm_num
      frame := fun _ => 1
      phase := fun _ _ => 0
      p_invariant := fun _ _ => rfl
      frame_rule := fun _ _ => by simp [KleinEquivariantMaurerCartan.scalarSign] }
  E := twoProjectiveLift
  O := twoProjectiveLift
  block_lift _ := by simp [twoProjectiveLift, Matrix.fromBlocks_one]
  grading_fixed _ := rfl
  E_sign t := by by_cases ht : t = 0 <;> simp [twoProjectiveLift, KleinEquivariantMaurerCartan.scalarSign, KleinBerezinianCocycle.sign, ht]
  O_sign t := by by_cases ht : t = 0 <;> simp [twoProjectiveLift, KleinEquivariantMaurerCartan.scalarSign, KleinBerezinianCocycle.sign, ht]
  same_defect := rfl

theorem probe_relativeBerezinian_chiral_local_index_peirce :
    GradedSpectralResolvent.spectralBerezinian (B22 * C22) (C22 * B22) 2 = 1 ∧
    T_Q22.peirceCurvature
      (InfoGeometry.Spectral.RelativeBirmanKrein.coupledPeirceH 0 B22 C22 0)
      (InfoGeometry.Spectral.RelativeBirmanKrein.coupledPeirceH 0 B22 (2 • C22) 0) =
      Matrix.fromBlocks 0 0 0 ((2 • C22) * B22 - C22 * B22) ∧
    FiveGeneralizationsSynthesis.pinAnomalyClass 2 2 0 0 = 0 := by
  have hD : T_block22.D = Matrix.fromBlocks 0 B22 C22 0 := by
    ext (i | i) (j | j) <;> simp [T_block22, ChiralHodgeDrazinTriple.D]
  have hQ : T_Q22.Q = Matrix.fromBlocks 0 0 0 1 := by
    unfold ChiralHodgeDrazinTriple.Q DrazinPeirceSpectralResolvent.DrazinWitness.radical
      DrazinPeirceSpectralResolvent.DrazinWitness.stable
    have hd : T_Q22.d + T_Q22.δ = Matrix.fromBlocks !![0, 1; 1, 0] 0 0 0 := by
      ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> norm_num [T_Q22]
    change 1 - (T_Q22.d + T_Q22.δ) * Matrix.fromBlocks !![0, 1; 1, 0] 0 0 0 = _
    rw [hd, Matrix.fromBlocks_multiply]
    have h : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) * !![0, 1; 1, 0] = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]
    rw [h]
    ext (i | i) (j | j) <;> simp [Matrix.one_apply, Matrix.fromBlocks]
  have hnil : ((B22 * C22) ^ 2 = 0) ∧ ((C22 * B22) ^ 2 = 0) := by
    have hCC : C22 * C22 = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [C22, Matrix.mul_apply, Fin.sum_univ_two]
    have hB : B22 = 1 := rfl
    simp [hB, pow_two, hCC]
  let CE := DrazinPeirceSpectralResolvent.nilpotent_resolvent_certificate (B22 * C22) 2 hnil.1 2 (by norm_num)
  let CO := DrazinPeirceSpectralResolvent.nilpotent_resolvent_certificate (C22 * B22) 2 hnil.2 2 (by norm_num)
  have hdetC : ∀ (X : Matrix (Fin 2) (Fin 2) ℂ), X ^ 2 = 0 →
      ((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - X).det ≠ 0 := by
    intro X hX
    have h1 := DrazinPeirceSpectralResolvent.nilpotent_resolvent_certificate X 2 hX (2 : ℂ) (by norm_num)
    exact h1.det_ne_zero
  have hmapBC : ((B22 * C22).map Complex.ofReal) ^ 2 = 0 := by
    rw [pow_two]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [B22, C22, Matrix.mul_apply, Fin.sum_univ_two]
  have hmapCB : ((C22 * B22).map Complex.ofReal) ^ 2 = 0 := by
    rw [pow_two]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [B22, C22, Matrix.mul_apply, Fin.sum_univ_two]
  have hc : indexParity (α := Fin 2) (β := Fin 2) *
      KleinPinMultiplierComparison.defect freeFpin22.E.multiplier = 0 := by
    simp [indexParity]
  have hrel := relativeBerezinian_chiral_local_index_peirce
    T_block22 B22 C22 rfl hD 2 (by norm_num) CE CO (2 : ℂ) (by norm_num)
    (hdetC _ hmapBC) (hdetC _ hmapCB)
    T_Q22 hQ B22 B22 C22 (2 • C22) freeFpin22 freeKleinAtlas hc
    (fun _ _ => continuous_of_discreteTopology.continuousOn)
  have hanom := polarizedPinFamily_anomaly_matches_fiveGen freeFpin22 freeKleinAtlas
  exact ⟨by simpa using hrel.2.1, hrel.2.2.2.2.2.2.1.1, hanom.1.mp hc⟩

#print axioms probe_nonuniform_bkm_positive_and_reflected_negative
#print axioms probe_k0_toBismutTriple
#print axioms probe_k2_mckean_singer_magnus
#print axioms probe_nontrivial_involution_critical_line
#print axioms probe_kato_drazin_bkm_cramer_rao
#print axioms probe_clifford_flow_t1
#print axioms probe_relativeBerezinian_chiral_local_index_peirce

end PolarizedChiralCurvatureWeilChallengerTests

end
