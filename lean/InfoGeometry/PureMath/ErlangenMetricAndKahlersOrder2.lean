/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.PureMath.ErlangenLogPotentialOrder01
import InfoGeometry.Analysis.LogDetSelfConcordantBarrier
import InfoGeometry.PureMath.SymmetricConeCayleyLegendre
import InfoGeometry.Architecture.MatrixSymmetricConeFisherRao
import InfoGeometry.Canonical.OperatorLogDetDikinGeometry
import InfoGeometry.InformationGeometry.BKMMetricModularBridge
import InfoGeometry.Analysis.QuantumInfoFrechetCalculus
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-!
# Kleinian Erlangen Program from the Operator Logarithm Potential (Order 2)

Pure-mathematics formalization of Order 2 of the Kleinian Erlangen Program:

1. **Dikin / Koszul Metric as Actual 2nd Fréchet Derivative & Congruence Invariance:**
   - `dikinHessianCLM` and `dikinMetric` (`g_X(V, W) = Tr(X⁻¹ V X⁻¹ W)`).
   - Native 2nd Fréchet derivative `has_fderiv_at_grad_neg_log_det_real` on ambient
     `Matrix (Fin n) (Fin n) ℝ` (`Matrix.Norms.L2Operator`) at every `X.PosDef`.
   - `GL (Fin n) ℝ` congruence invariance `dikin_metric_gl_congr_invariant`, symmetry,
     positivity, and exact bridges to `LogDetSelfConcordantBarrier.hessianPhi`,
     `SymmetricConeCayleyLegendre.coneHessianMetric`,
     `MatrixSymmetricCone.fisherRaoMetric`, and `OperatorLogDetDikinGeometry.hessianMap`.
2. **Full-Cone BKM Metric & Cartan-Slice Collapse:**
   - Real `bkmMetricResolvent` (`Tr(Vᵀ ℒ_ρ⁻¹(W))`) and complex `complexBkmMetric`
     (`Re Tr(Vᴴ ℒ_ρ⁻¹(W))`) defined via the `[0, ∞)` resolvent integral on all `PosDef` /
     `IsStrictlyPositive` states `ρ`.
   - Symmetry, strict positive definiteness, spectral equivalence with
     `BKMMetricModularBridge.bkmInnerProduct`, agreement with
     `QuantumInfoFrechetCalculus.gBKM` on `‖ρ - 1‖ < 1`, and Cartan-slice collapse under
     commutation `[ρ, V] = 0` or `[ρ, W] = 0`.
3. **Symplectic / Para-Kähler / Kähler / KKS / Tomita–Takesaki Triad:**
   - On `SymmMat n × SymmMat n`: Para-Kähler involution `K(V, W) = (V, -W)` (`K² = +I`),
     Kähler complex structure `J(V, W) = (-W, V)` (`J² = -I`), Darboux / KKS symplectic
     form `ω`, Dikin- and BKM-weighted Kähler & Para-Kähler structures, non-degeneracy,
     triad compatibilities `g(J ξ, η) = ω(ξ, η)` and `g_Para(K ξ, η) = ω(ξ, η)`, and
     bridges to `bkmParaMetric`, `bkmParaSymp`, and `bregmanDarbouxSymp`.
   - Tomita–Takesaki modular operator `Δ_ρ(A) = ρ A ρ⁻¹`, modular conjugation `J_TT(A) = A†`
     (and real transpose variant), modular automorphism group `σ_t^ρ`, and exact commutation
     of `Δ_ρ` and `J_TT` with `ℒ_ρ⁻¹` and `ℒ_ρ`.
4. **Trap T16 Non-Commutativity Witnesses:**
   - Explicit `2 × 2` and general `(n + 2) × (n + 2)` non-commutativity witnesses for both
     `Matrix _ _ ℝ` and `Matrix _ _ ℂ`.
-/

set_option autoImplicit false

noncomputable section

open Matrix MeasureTheory Filter
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator ComplexOrder Topology Interval InfoGeometryJordan

open InfoGeometry.Jordan
open InfoGeometry.Architecture.MatrixSymmetricCone
open InfoGeometry.PureMath.SymmetricConeCayleyLegendre
open InfoGeometry.PureMath.ErlangenLogPotentialOrder01
open InfoGeometry.Analysis
open InfoGeometry.Analysis.SelfConcordant
open InfoGeometry.Analysis.NoncommBanachLogFrechetHessian
open InfoGeometry.Analysis.QuantumInfoFrechetCalculus
open InfoGeometry.Analysis.ComplexMatrixLogDetCalculus
open InfoGeometry.Canonical.OperatorLogDetDikinGeometry
open InfoGeometry.InformationGeometry.BKM

namespace InfoGeometry.PureMath.ErlangenMetricAndKahlersOrder2

section Order2DikinSecondFrechetAndCongruence

variable {n : ℕ}

/-- Continuous bilinear Dikin / Koszul Hessian form on ambient `Matrix (Fin n) (Fin n) ℝ`:
`dikinHessianCLM X V W = Tr(X⁻¹ V X⁻¹ W)`. -/
def dikinHessianCLM (X : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] (Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ) :=
  ((ContinuousLinearMap.compL ℝ (Matrix (Fin n) (Fin n) ℝ)
      (Matrix (Fin n) (Fin n) ℝ) ℝ (realMatrixTraceCLM n)).comp
    (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℝ))).comp
    (ContinuousLinearMap.mulLeftRight ℝ (Matrix (Fin n) (Fin n) ℝ) X⁻¹ X⁻¹)

@[simp]
lemma dikin_hessian_clm_apply (X V W : Matrix (Fin n) (Fin n) ℝ) :
    dikinHessianCLM X V W = Matrix.trace (X⁻¹ * V * X⁻¹ * W) := rfl

/-- Dikin / Koszul Riemannian metric on `SPD n`: `g_X(V, W) = Tr(X⁻¹ V X⁻¹ W)`. -/
def dikinMetric (X : SPD n) (V W : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Matrix.trace (X.mat⁻¹ * V * X.mat⁻¹ * W)

@[simp]
lemma dikin_metric_eq_clm (X : SPD n) (V W : Matrix (Fin n) (Fin n) ℝ) :
    dikinMetric X V W = dikinHessianCLM X.mat V W := rfl

private lemma has_fderiv_at_real_matrix_inv {X : Matrix (Fin n) (Fin n) ℝ} (hX : IsUnit X) :
    HasFDerivAt (fun B : Matrix (Fin n) (Fin n) ℝ => B⁻¹)
      (-ContinuousLinearMap.mulLeftRight ℝ (Matrix (Fin n) (Fin n) ℝ) X⁻¹ X⁻¹) X := by
  rcases hX with ⟨u, rfl⟩
  simpa only [Matrix.nonsing_inv_eq_ringInverse, Ring.inverse_unit] using
    (hasFDerivAt_ringInverse (𝕜 := ℝ) u)

/-- First Fréchet derivative of the Koszul 1-form `X ↦ koszulOneForm X` on ambient
`Matrix (Fin n) (Fin n) ℝ` at any invertible `X`. -/
theorem has_fderiv_at_koszul_one_form {X : Matrix (Fin n) (Fin n) ℝ} (hX : IsUnit X) :
    HasFDerivAt koszulOneForm (dikinHessianCLM X) X := by
  let L : Matrix (Fin n) (Fin n) ℝ →L[ℝ] (Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ) :=
    -((ContinuousLinearMap.compL ℝ (Matrix (Fin n) (Fin n) ℝ)
      (Matrix (Fin n) (Fin n) ℝ) ℝ (realMatrixTraceCLM n)).comp
      (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℝ)))
  have hL : HasFDerivAt (fun B : Matrix (Fin n) (Fin n) ℝ => L B) L X⁻¹ := L.hasFDerivAt
  have hcomp := hL.comp X (has_fderiv_at_real_matrix_inv hX)
  change HasFDerivAt koszulOneForm (dikinHessianCLM X) X
  have heq : (fun B : Matrix (Fin n) (Fin n) ℝ => L B) ∘ Inv.inv = koszulOneForm := rfl
  rw [← heq]
  refine hcomp.congr_fderiv ?_
  ext V W
  simp [L, dikinHessianCLM, ContinuousLinearMap.comp_apply]

/-- **Actual Second Fréchet Derivative of `-ln det` on `Matrix (Fin n) (Fin n) ℝ`**:
At every `X.PosDef` (and more generally every invertible `X`), the ambient Fréchet derivative
`fderiv ℝ negLogDetMat` is differentiable with Fréchet derivative `dikinHessianCLM X`. -/
theorem has_fderiv_at_grad_neg_log_det_real {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.PosDef) :
    HasFDerivAt (fderiv ℝ negLogDetMat) (dikinHessianCLM X) X := by
  refine (has_fderiv_at_koszul_one_form hX.isUnit).congr_of_eventuallyEq ?_
  have hopen : IsOpen ((Matrix.det : Matrix (Fin n) (Fin n) ℝ → ℝ) ⁻¹' Set.Ioi 0) :=
    isOpen_Ioi.preimage differentiable_det_real.continuous
  filter_upwards [hopen.mem_nhds hX.det_pos] with B hB
  exact (has_fderiv_at_neg_log_det_pos_det hB).fderiv

/-- Evaluation of the actual 2nd Fréchet derivative: `D(dΨ)_X(V)(W) = Tr(X⁻¹ V X⁻¹ W)`. -/
theorem fderiv_fderiv_neg_log_det_real_apply {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.PosDef)
    (V W : Matrix (Fin n) (Fin n) ℝ) :
    fderiv ℝ (fderiv ℝ negLogDetMat) X V W = Matrix.trace (X⁻¹ * V * X⁻¹ * W) := by
  rw [(has_fderiv_at_grad_neg_log_det_real hX).fderiv, dikin_hessian_clm_apply]

/-- Inverse congruence transformation law on `SPD n`:
`(g • X)⁻¹ = (gᵀ)⁻¹ X⁻¹ g⁻¹`. -/
theorem spd_congr_inv (g : GL (Fin n) ℝ) (X : SPD n) :
    (g • X).mat⁻¹ = g.invᵀ * X.mat⁻¹ * g.inv := by
  have hT_R : g.valᵀ * g.invᵀ = 1 := by
    rw [← Matrix.transpose_mul, g.inv_val, Matrix.transpose_one]
  have hDet : IsUnit (g.val * X.mat * g.valᵀ).det :=
    isUnit_iff_ne_zero.mpr (g • X).det_ne_zero
  have hXdet : IsUnit X.mat.det := isUnit_iff_ne_zero.mpr X.det_ne_zero
  have hR : (g.val * X.mat * g.valᵀ) * (g.invᵀ * X.mat⁻¹ * g.inv) = 1 := by
    calc
      (g.val * X.mat * g.valᵀ) * (g.invᵀ * X.mat⁻¹ * g.inv)
          = g.val * X.mat * (g.valᵀ * g.invᵀ) * X.mat⁻¹ * g.inv := by simp only [mul_assoc]
      _ = g.val * (X.mat * X.mat⁻¹) * g.inv := by rw [hT_R, mul_one]; simp only [mul_assoc]
      _ = 1 := by rw [Matrix.mul_nonsing_inv X.mat hXdet, mul_one, g.val_inv]
  rw [smul_spd_mat]
  calc
    (g.val * X.mat * g.valᵀ)⁻¹
        = (g.val * X.mat * g.valᵀ)⁻¹ * ((g.val * X.mat * g.valᵀ) *
            (g.invᵀ * X.mat⁻¹ * g.inv)) := by rw [hR, mul_one]
    _ = ((g.val * X.mat * g.valᵀ)⁻¹ * (g.val * X.mat * g.valᵀ)) *
          (g.invᵀ * X.mat⁻¹ * g.inv) := by simp only [mul_assoc]
    _ = g.invᵀ * X.mat⁻¹ * g.inv := by rw [Matrix.nonsing_inv_mul _ hDet, one_mul]

/-- Bridge between `dikinMetric` and `LogDetSelfConcordantBarrier.hessianPhi`. -/
theorem dikin_metric_eq_hessian_phi (X : SPD n) (V W : Matrix (Fin n) (Fin n) ℝ) :
    dikinMetric X V W = hessianPhi X.mat⁻¹ V W := rfl

/-- Bridge between `dikinMetric` and `SymmetricConeCayleyLegendre.coneHessianMetric`. -/
theorem dikin_metric_eq_cone_hessian_metric (X : SPD n) (V W : Matrix (Fin n) (Fin n) ℝ) :
    dikinMetric X V W = coneHessianMetric 1 X V W := by
  unfold dikinMetric coneHessianMetric
  rw [one_mul]

/-- Factor-of-2 normalization bridge between `dikinMetric` and `MatrixSymmetricCone.fisherRaoMetric`. -/
theorem dikin_metric_eq_two_mul_fisher_rao (X : SPD n) (V W : Matrix (Fin n) (Fin n) ℝ) :
    dikinMetric X V W = 2 * fisherRaoMetric X.mat⁻¹ V W := by
  rw [dikin_metric_eq_cone_hessian_metric, cone_hessian_metric_eq_two_mul_fisher_rao, mul_one]

/-- **`GL (Fin n) ℝ` Congruence Invariance of the Dikin / Koszul Metric**:
`g_{g • X}(g V gᵀ, g W gᵀ) = g_X(V, W)`. -/
theorem dikin_metric_gl_congr_invariant (g : GL (Fin n) ℝ) (X : SPD n)
    (V W : Matrix (Fin n) (Fin n) ℝ) :
    dikinMetric (g • X) (congruenceAction g.val V) (congruenceAction g.val W) =
      dikinMetric X V W := by
  rw [dikin_metric_eq_two_mul_fisher_rao, dikin_metric_eq_two_mul_fisher_rao, spd_congr_inv]
  congr 1
  exact fisherRaoMetric_congruence_invariant g.val X.mat⁻¹ g.inv g.inv_val V W

/-- Symmetry of the Dikin / Koszul metric: `g_X(V, W) = g_X(W, V)`. -/
theorem dikin_metric_symm (X : SPD n) (V W : Matrix (Fin n) (Fin n) ℝ) :
    dikinMetric X V W = dikinMetric X W V :=
  hessianPhi_symm X.mat⁻¹ V W

/-- Strict positivity of `dikinMetric` on nonzero symmetric tangents `V : SymmMat n`. -/
theorem dikin_metric_pos (X : SPD n) (V : SymmMat n) (hV : V.1 ≠ 0) :
    0 < dikinMetric X V.1 V.1 := by
  rw [dikin_metric_eq_cone_hessian_metric]
  exact cone_hessian_metric_pos 1 zero_lt_one X V hV

/-- Nonnegativity of `dikinMetric` on all symmetric tangents `V : SymmMat n`. -/
theorem dikin_metric_nonneg (X : SPD n) (V : SymmMat n) :
    0 ≤ dikinMetric X V.1 V.1 := by
  by_cases hV : V.1 = 0
  · simp [dikinMetric, hV]
  · exact (dikin_metric_pos X V hV).le

private lemma symm_mat_coe_zero :
    (0 : SymmMat n).1 = 0 := rfl

private lemma symm_mat_coe_neg (A : SymmMat n) :
    (-A : SymmMat n).1 = -A.1 := rfl

/-- Nondegeneracy of `dikinMetric` on `SymmMat n`. -/
theorem dikin_metric_eq_zero_iff (X : SPD n) (V : SymmMat n) :
    dikinMetric X V.1 V.1 = 0 ↔ V = 0 := by
  constructor
  · intro h0
    by_contra hne
    have hV : V.1 ≠ 0 := fun h => hne (SymmMat.ext h)
    exact (dikin_metric_pos X V hV).ne' h0
  · rintro rfl
    simp [dikinMetric, symm_mat_coe_zero]

/-- Bridge between real `dikinMetric` and complex `OperatorLogDetDikinGeometry.hessianMap negLogDet`. -/
theorem dikin_metric_of_real_eq_complex_hessian (X : SPD n) (V W : Matrix (Fin n) (Fin n) ℝ) :
    dikinMetric X V W =
      InfoGeometry.Geometry.LegendreDifferential.hessianMap negLogDet
        (ofRealMat X.mat) (ofRealMat V) (ofRealMat W) := by
  have hPos : (ofRealMat X.mat).PosDef := of_real_mat_pos_def X
  rw [hessianMap_negLogDet _ _ _ hPos.isUnit]
  have hXinv : (ofRealMat X.mat)⁻¹ = ofRealMat X.mat⁻¹ := by
    have hXdet : IsUnit X.mat.det := isUnit_iff_ne_zero.mpr X.det_ne_zero
    have hCdet : IsUnit (ofRealMat X.mat).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hPos.isUnit
    have hmul : ofRealMat X.mat * ofRealMat X.mat⁻¹ = 1 := by
      have hm : ofRealMat (X.mat * X.mat⁻¹) = ofRealMat 1 :=
        congrArg ofRealMat (Matrix.mul_nonsing_inv X.mat hXdet)
      have hmap : ofRealMat (X.mat * X.mat⁻¹) = ofRealMat X.mat * ofRealMat X.mat⁻¹ := by
        ext i j
        simp only [ofRealMat, Matrix.map_apply, Matrix.mul_apply, Complex.ofReal_sum,
          Complex.ofReal_mul]
      rw [← hmap, hm]
      ext i j
      by_cases hij : i = j
      · subst hij; simp [ofRealMat]
      · simp [ofRealMat, hij]
    calc
      (ofRealMat X.mat)⁻¹
          = (ofRealMat X.mat)⁻¹ * (ofRealMat X.mat * ofRealMat X.mat⁻¹) := by rw [hmul, mul_one]
      _ = ((ofRealMat X.mat)⁻¹ * ofRealMat X.mat) * ofRealMat X.mat⁻¹ := by rw [mul_assoc]
      _ = ofRealMat X.mat⁻¹ := by rw [Matrix.nonsing_inv_mul _ hCdet, one_mul]
  rw [hXinv]
  have hprod :
      ofRealMat X.mat⁻¹ * ofRealMat V * ofRealMat X.mat⁻¹ * ofRealMat W =
        ofRealMat (X.mat⁻¹ * V * X.mat⁻¹ * W) := by
    change (Complex.ofRealHom).mapMatrix X.mat⁻¹ * (Complex.ofRealHom).mapMatrix V *
        (Complex.ofRealHom).mapMatrix X.mat⁻¹ * (Complex.ofRealHom).mapMatrix W =
      (Complex.ofRealHom).mapMatrix (X.mat⁻¹ * V * X.mat⁻¹ * W)
    simp [Matrix.map_mul]
  rw [hprod]
  have htr : Matrix.trace (ofRealMat (X.mat⁻¹ * V * X.mat⁻¹ * W)) =
      Complex.ofReal (Matrix.trace (X.mat⁻¹ * V * X.mat⁻¹ * W)) := by
    simp [Matrix.trace, Matrix.diag, ofRealMat]
  rw [htr, Complex.ofReal_re]
  rfl

end Order2DikinSecondFrechetAndCongruence

section Order2FullConeBKMMetricAndCartanCollapse

variable {n : ℕ}

/-- Full-cone real BKM metric defined via L1's improper `[0, ∞)` resolvent integral:
`g_ρ^{BKM}(V, W) = Tr(Vᵀ ℒ_ρ⁻¹(W))`, valid on **all** `ρ.PosDef`. -/
def bkmMetricResolvent (ρ V W : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Matrix.trace (Vᵀ * resolventInvL ρ W)

/-- Dual Kubo–Mori covariance bilinear form `Tr(Aᵀ ℒ_ρ(B))`. -/
def bkmMetricCovariance (ρ A B : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Matrix.trace (Aᵀ * kuboMoriL ρ B)

private lemma pos_def_add_smul_one_real {ρ : Matrix (Fin n) (Fin n) ℝ} (hρ : ρ.PosDef)
    {s : ℝ} (hs : 0 ≤ s) :
    (ρ + s • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := by
  have hsymm : (ρ + s • (1 : Matrix (Fin n) (Fin n) ℝ)).IsSymm :=
    hρ.isHermitian.add (Matrix.isHermitian_one.smul (IsSelfAdjoint.all s))
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun x hx => ?_
  have h1 : 0 < x† ⬝ᵥ (ρ *ᵥ x) := hρ.dotProduct_mulVec_pos hx
  have h2 : 0 ≤ s * (x† ⬝ᵥ x) := mul_nonneg hs (dotProduct_self_star_nonneg x)
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul]
  exact add_pos_of_pos_of_nonneg h1 h2

/-- Symmetry of the full-cone BKM metric on all `ρ.PosDef` and arbitrary `V, W`:
`g_ρ^{BKM}(V, W) = g_ρ^{BKM}(W, V)`. -/
theorem bkm_metric_resolvent_symm {ρ : Matrix (Fin n) (Fin n) ℝ} (hρ : ρ.PosDef)
    (V W : Matrix (Fin n) (Fin n) ℝ) :
    bkmMetricResolvent ρ V W = bkmMetricResolvent ρ W V := by
  let L_V : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
    (realMatrixTraceCLM n).comp (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℝ) Vᵀ)
  let L_W : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
    (realMatrixTraceCLM n).comp (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℝ) Wᵀ)
  have hint_W := integrable_on_resolvent_inv_integrand hρ W
  have hint_V := integrable_on_resolvent_inv_integrand hρ V
  have h1 : bkmMetricResolvent ρ V W =
      ∫ s in Set.Ioi (0 : ℝ),
        Matrix.trace (Vᵀ * ((ρ + s • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ * W *
          (ρ + s • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹)) := by
    unfold bkmMetricResolvent resolventInvL
    exact (L_V.integral_comp_comm hint_W).symm
  have h2 : bkmMetricResolvent ρ W V =
      ∫ s in Set.Ioi (0 : ℝ),
        Matrix.trace (Wᵀ * ((ρ + s • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ * V *
          (ρ + s • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹)) := by
    unfold bkmMetricResolvent resolventInvL
    exact (L_W.integral_comp_comm hint_V).symm
  rw [h1, h2]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  let R := (ρ + s • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹
  have hR_symm : Rᵀ = R := by
    dsimp [R]
    rw [Matrix.transpose_nonsing_inv]
    congr 1
    exact (pos_def_add_smul_one_real hρ (le_of_lt hs)).isHermitian.eq
  calc
    Matrix.trace (Vᵀ * (R * W * R))
        = Matrix.trace ((Vᵀ * (R * W * R))ᵀ) := (Matrix.trace_transpose _).symm
    _ = Matrix.trace (R * Wᵀ * R * V) := by
          rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
            Matrix.transpose_transpose, hR_symm]
          simp only [mul_assoc]
    _ = Matrix.trace (Wᵀ * (R * V * R)) := by
          have h1 : R * Wᵀ * R * V = R * (Wᵀ * (R * V)) := by simp only [mul_assoc]
          rw [h1, Matrix.trace_mul_comm R (Wᵀ * (R * V))]
          simp only [mul_assoc]

private lemma trace_transpose_mul_sum_single (A : Matrix (Fin n) (Fin n) ℝ)
    (c : Fin n → Fin n → ℝ) :
    Matrix.trace (Aᵀ * ∑ i : Fin n, ∑ j : Fin n, (c i j) • Matrix.single i j (1 : ℝ)) =
      ∑ i : Fin n, ∑ j : Fin n, c i j * A i j := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.single_apply, Matrix.transpose_apply, smul_eq_mul, ite_and, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single i (fun x _ hx => by simp [hx]) (fun h => absurd (Finset.mem_univ i) h),
    Finset.sum_eq_single j (fun x _ hx => by simp [hx]) (fun h => absurd (Finset.mem_univ j) h)]
  simp only [↓reduceIte]
  ring

/-- Spectral eigenbasis expansion of `bkmMetricResolvent ρ V W` for all `ρ.PosDef`. -/
theorem bkm_metric_resolvent_eigenbasis {ρ : Matrix (Fin n) (Fin n) ℝ} (hρ : ρ.PosDef)
    (V W : Matrix (Fin n) (Fin n) ℝ) :
    bkmMetricResolvent ρ V W =
      ∑ i : Fin n, ∑ j : Fin n,
        logDividedDifference (hρ.isHermitian.eigenvalues i) (hρ.isHermitian.eigenvalues j) *
          (star (hρ.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) * V *
            (hρ.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)) j i *
          (star (hρ.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) * W *
            (hρ.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)) j i := by
  let U : Matrix (Fin n) (Fin n) ℝ := hρ.isHermitian.eigenvectorUnitary
  let Vt : Matrix (Fin n) (Fin n) ℝ := star U * V * U
  have hUU : U * star U = 1 := Unitary.coe_mul_star_self hρ.isHermitian.eigenvectorUnitary
  have hUstar_T : (star U)ᵀ = U := Matrix.transpose_transpose U
  have hUT_star : Uᵀ = star U := rfl
  have hVtT : star U * Vᵀ * U = Vtᵀ := by
    dsimp [Vt]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hUT_star, hUstar_T, mul_assoc]
  have htr : Matrix.trace (Vᵀ * resolventInvL ρ W) =
      Matrix.trace (Vtᵀ * (star U * resolventInvL ρ W * U)) := by
    have hprod : (star U * Vᵀ * U) * (star U * resolventInvL ρ W * U) =
        star U * (Vᵀ * resolventInvL ρ W) * U := by
      calc
        (star U * Vᵀ * U) * (star U * resolventInvL ρ W * U)
            = star U * Vᵀ * (U * star U) * resolventInvL ρ W * U := by simp only [mul_assoc]
        _ = star U * (Vᵀ * resolventInvL ρ W) * U := by
              rw [hUU, mul_one]; simp only [mul_assoc]
    rw [← hVtT, hprod, Matrix.trace_mul_cycle, hUU, Matrix.one_mul]
  unfold bkmMetricResolvent
  rw [htr, resolvent_inv_l_eigenbasis hρ W, trace_transpose_mul_sum_single]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [logDividedDifference_symm (hρ.isHermitian.eigenvalues i) (hρ.isHermitian.eigenvalues j)]
  dsimp only [Vt, U]
  rw [mul_right_comm (logDividedDifference (hρ.isHermitian.eigenvalues j)
    (hρ.isHermitian.eigenvalues i))]

/-- Nonnegativity of `bkmMetricResolvent` for all `ρ.PosDef` and all `V`. -/
theorem bkm_metric_resolvent_nonneg {ρ : Matrix (Fin n) (Fin n) ℝ} (hρ : ρ.PosDef)
    (V : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ bkmMetricResolvent ρ V V := by
  rw [bkm_metric_resolvent_eigenbasis hρ V V]
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  have hlog : 0 < logDividedDifference (hρ.isHermitian.eigenvalues i)
      (hρ.isHermitian.eigenvalues j) :=
    logDividedDifference_pos (hρ.eigenvalues_pos i) (hρ.eigenvalues_pos j)
  have hsq : 0 ≤ (star (hρ.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) * V *
      (hρ.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)) j i *
      (star (hρ.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) * V *
      (hρ.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)) j i := mul_self_nonneg _
  rw [mul_assoc]
  exact mul_nonneg hlog.le hsq

/-- Strict positive definiteness of `bkmMetricResolvent`: `g_ρ^{BKM}(V, V) = 0 ↔ V = 0`
for all `ρ.PosDef` and all `V : Matrix (Fin n) (Fin n) ℝ`. -/
theorem bkm_metric_resolvent_eq_zero_iff {ρ : Matrix (Fin n) (Fin n) ℝ} (hρ : ρ.PosDef)
    (V : Matrix (Fin n) (Fin n) ℝ) :
    bkmMetricResolvent ρ V V = 0 ↔ V = 0 := by
  let U : Matrix (Fin n) (Fin n) ℝ := hρ.isHermitian.eigenvectorUnitary
  let Vt : Matrix (Fin n) (Fin n) ℝ := star U * V * U
  have hUU : U * star U = 1 := Unitary.coe_mul_star_self hρ.isHermitian.eigenvectorUnitary
  constructor
  · intro h0
    rw [bkm_metric_resolvent_eigenbasis hρ V V] at h0
    have hterm_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        0 ≤ ∑ j : Fin n,
          logDividedDifference (hρ.isHermitian.eigenvalues i) (hρ.isHermitian.eigenvalues j) *
            Vt j i * Vt j i := fun i _ => Finset.sum_nonneg fun j _ => by
      have hlog := (logDividedDifference_pos (hρ.eigenvalues_pos i) (hρ.eigenvalues_pos j)).le
      rw [mul_assoc]
      exact mul_nonneg hlog (mul_self_nonneg _)
    have hrow0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp h0
    have hVt0 : Vt = 0 := by
      ext j i
      have hi := hrow0 i (Finset.mem_univ i)
      have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => by
        have hlog := (logDividedDifference_pos (hρ.eigenvalues_pos i) (hρ.eigenvalues_pos k)).le
        rw [mul_assoc]
        exact mul_nonneg hlog (mul_self_nonneg _))).mp hi j (Finset.mem_univ j)
      have hlog_pos : 0 < logDividedDifference (hρ.isHermitian.eigenvalues i)
          (hρ.isHermitian.eigenvalues j) :=
        logDividedDifference_pos (hρ.eigenvalues_pos i) (hρ.eigenvalues_pos j)
      have hsq : logDividedDifference (hρ.isHermitian.eigenvalues i)
          (hρ.isHermitian.eigenvalues j) * (Vt j i * Vt j i) = 0 := by
        simpa [mul_assoc] using hj
      have hvv : Vt j i * Vt j i = 0 :=
        (mul_eq_zero.mp hsq).resolve_left hlog_pos.ne'
      exact mul_self_eq_zero.mp hvv
    calc
      V = (U * star U) * V * (U * star U) := by rw [hUU, one_mul, mul_one]
      _ = U * Vt * star U := by dsimp [Vt]; simp only [mul_assoc]
      _ = 0 := by rw [hVt0, Matrix.mul_zero, Matrix.zero_mul]
  · rintro rfl
    simp [bkmMetricResolvent]

theorem bkm_metric_resolvent_pos {ρ : Matrix (Fin n) (Fin n) ℝ} (hρ : ρ.PosDef)
    {V : Matrix (Fin n) (Fin n) ℝ} (hV : V ≠ 0) :
    0 < bkmMetricResolvent ρ V V :=
  lt_of_le_of_ne (bkm_metric_resolvent_nonneg hρ V)
    (Ne.symm (mt (bkm_metric_resolvent_eq_zero_iff hρ V).mp hV))

/-- Exact reciprocal relation between `BKMMetricModularBridge.bkmWeightScalar` and
`BKMResolventIntegral.logDividedDifference`:
`(bkmWeightScalar (-log p) (-log q))⁻¹ = logDividedDifference p q`. -/
theorem bkm_weight_scalar_inv_eq_log_divided_diff {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    (bkmWeightScalar (-Real.log p) (-Real.log q))⁻¹ = logDividedDifference p q := by
  by_cases hpq : p = q
  · subst hpq
    simp [bkmWeightScalar, Real.exp_log hp]
  · have hK : -Real.log p ≠ -Real.log q := by
      intro h
      exact hpq (Real.log_injOn_pos hp hq (by linarith))
    unfold bkmWeightScalar logDividedDifference
    rw [ite_eq_right hK, ite_eq_right hpq, neg_neg, neg_neg, Real.exp_log hp, Real.exp_log hq, inv_div]
    field_simp [sub_ne_zero.mpr hpq, sub_ne_zero.mpr hK]
    ring

/-- Forward Kubo–Mori equivalence with `BKMMetricModularBridge.bkmInnerProduct`:
In the eigenbasis of `ρ.PosDef`, with `K i = -Real.log (λ_i)`,
`bkmMetricResolvent ρ (kuboMoriL ρ A) (kuboMoriL ρ B)` equals
`(BKM.bkmInnerProduct K (ofRealMat (Uᵀ * A * U)) (ofRealMat (Uᵀ * B * U))).re`. -/
theorem bkm_metric_resolvent_kubo_mori_eq_spectral_bkm {ρ : Matrix (Fin n) (Fin n) ℝ}
    (hρ : ρ.PosDef) (A B : Matrix (Fin n) (Fin n) ℝ) :
    let U : Matrix (Fin n) (Fin n) ℝ := hρ.isHermitian.eigenvectorUnitary
    let K : Fin n → ℝ := fun i => -Real.log (hρ.isHermitian.eigenvalues i)
    bkmMetricResolvent ρ (kuboMoriL ρ A) (kuboMoriL ρ B) =
      (bkmInnerProduct K (ofRealMat (star U * A * U)) (ofRealMat (star U * B * U))).re := by
  intro U K
  have h1 : bkmMetricResolvent ρ (kuboMoriL ρ A) (kuboMoriL ρ B) =
      bkmMetricCovariance ρ A B := by
    have hr := resolvent_inv_l_comp_kubo_mori_l hρ B
    have hT : (kuboMoriL ρ A)ᵀ = kuboMoriL ρ Aᵀ := by
      have hcomm_tr : (kuboMoriL ρ A)ᵀ =
          ∫ u in (0 : ℝ)..1, (CFC.rpow ρ u * A * CFC.rpow ρ (1 - u))ᵀ := by
        let trCLM : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
          LinearMap.toContinuousLinearMap
            { toFun := Matrix.transpose
              map_add' := Matrix.transpose_add
              map_smul' := fun r M => Matrix.transpose_smul r M }
        have hcont : Continuous fun u : ℝ => CFC.rpow ρ u * A * CFC.rpow ρ (1 - u) := by
          have hc1 : Continuous fun u : ℝ => CFC.rpow ρ u := by
            have heq : (fun u : ℝ => CFC.rpow ρ u) =
                fun u : ℝ => U * Matrix.diagonal (fun i => hρ.isHermitian.eigenvalues i ^ u) * star U := by
              funext u
              have hpow : CFC.rpow ρ u =
                  U * Matrix.diagonal (fun i => hρ.isHermitian.eigenvalues i ^ u) * star U := by
                rw [CFC.rpow_eq_pow, CFC.rpow_eq_cfc_real hρ.posSemidef.nonneg,
                    hρ.isHermitian.cfc_eq (fun x : ℝ => x ^ u)]
                rfl
              exact hpow
            rw [heq]
            have hdiag : Continuous fun u : ℝ =>
                Matrix.diagonal (fun i : Fin n => hρ.isHermitian.eigenvalues i ^ u) := by
              refine continuous_matrix fun i j => ?_
              by_cases hij : i = j
              · subst hij
                simp only [Matrix.diagonal_apply_eq]
                exact Continuous.rpow continuous_const continuous_id fun _ =>
                  Or.inl (hρ.eigenvalues_pos i).ne'
              · simp [Matrix.diagonal, hij]; exact continuous_const
            exact (continuous_const.mul hdiag).mul continuous_const
          have hc2 : Continuous fun u : ℝ => CFC.rpow ρ (1 - u) :=
            hc1.comp (continuous_const.sub continuous_id)
          exact (hc1.mul continuous_const).mul hc2
        exact (trCLM.intervalIntegral_comp_comm (hcont.intervalIntegrable 0 1)).symm
      rw [hcomm_tr]
      have hsub :
          (∫ u in (0 : ℝ)..1, (CFC.rpow ρ u * A * CFC.rpow ρ (1 - u))ᵀ) =
            ∫ u in (0 : ℝ)..1, CFC.rpow ρ (1 - u) * Aᵀ * CFC.rpow ρ u := by
        refine intervalIntegral.integral_congr fun u _ => ?_
        have hsa (r : ℝ) : (CFC.rpow ρ r)ᵀ = CFC.rpow ρ r :=
          Matrix.isHermitian_iff_isSymm.mp (IsSelfAdjoint.of_nonneg CFC.rpow_nonneg)
        rw [Matrix.transpose_mul, Matrix.transpose_mul, hsa u, hsa (1 - u), mul_assoc]
      rw [hsub]
      simpa [kuboMoriL] using
        (intervalIntegral.integral_comp_sub_left
          (f := fun u : ℝ => CFC.rpow ρ u * Aᵀ * CFC.rpow ρ (1 - u))
          (a := (0 : ℝ)) (b := 1) 1)
    unfold bkmMetricResolvent bkmMetricCovariance
    rw [hr, hT, Matrix.trace_mul_comm (kuboMoriL ρ Aᵀ) B]
    have hUU : U * star U = 1 := Unitary.coe_mul_star_self hρ.isHermitian.eigenvectorUnitary
    have hBt : (star U * B * U)ᵀ = star U * Bᵀ * U := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul]
      have hU1 : Uᵀ = star U := rfl
      have hU2 : (star U)ᵀ = U := Matrix.transpose_transpose U
      rw [hU1, hU2, mul_assoc]
    have hAt : (star U * A * U)ᵀ = star U * Aᵀ * U := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul]
      have hU1 : Uᵀ = star U := rfl
      have hU2 : (star U)ᵀ = U := Matrix.transpose_transpose U
      rw [hU1, hU2, mul_assoc]
    have htr_A : Matrix.trace (B * kuboMoriL ρ Aᵀ) =
        Matrix.trace ((star U * Bᵀ * U)ᵀ * (star U * kuboMoriL ρ Aᵀ * U)) := by
      rw [← hBt, Matrix.transpose_transpose]
      have hprod : (star U * B * U) * (star U * kuboMoriL ρ Aᵀ * U) =
          star U * (B * kuboMoriL ρ Aᵀ) * U := by
        calc
          (star U * B * U) * (star U * kuboMoriL ρ Aᵀ * U)
              = star U * B * (U * star U) * kuboMoriL ρ Aᵀ * U := by simp only [mul_assoc]
          _ = star U * (B * kuboMoriL ρ Aᵀ) * U := by
                rw [hUU, mul_one]; simp only [mul_assoc]
      rw [hprod, Matrix.trace_mul_cycle, hUU, Matrix.one_mul]
    have htr_B : Matrix.trace (Aᵀ * kuboMoriL ρ B) =
        Matrix.trace ((star U * A * U)ᵀ * (star U * kuboMoriL ρ B * U)) := by
      rw [hAt]
      have hprod : (star U * Aᵀ * U) * (star U * kuboMoriL ρ B * U) =
          star U * (Aᵀ * kuboMoriL ρ B) * U := by
        calc
          (star U * Aᵀ * U) * (star U * kuboMoriL ρ B * U)
              = star U * Aᵀ * (U * star U) * kuboMoriL ρ B * U := by simp only [mul_assoc]
          _ = star U * (Aᵀ * kuboMoriL ρ B) * U := by
                rw [hUU, mul_one]; simp only [mul_assoc]
      rw [hprod, Matrix.trace_mul_cycle, hUU, Matrix.one_mul]
    rw [htr_A, htr_B, kubo_mori_l_eigenbasis hρ Aᵀ, kubo_mori_l_eigenbasis hρ B,
      trace_transpose_mul_sum_single, trace_transpose_mul_sum_single]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hBt_entry : (star (hρ.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) * Bᵀ *
        (hρ.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)) j i =
        (star (hρ.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) * B *
        (hρ.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)) i j := by
      change (star U * Bᵀ * U) j i = (star U * B * U)ᵀ j i
      rw [hBt]
    have hAt_entry : (star (hρ.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) * Aᵀ *
        (hρ.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)) j i =
        (star (hρ.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) * A *
        (hρ.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)) i j := by
      change (star U * Aᵀ * U) j i = (star U * A * U)ᵀ j i
      rw [hAt]
    rw [hBt_entry, hAt_entry,
      logDividedDifference_symm (hρ.isHermitian.eigenvalues i) (hρ.isHermitian.eigenvalues j)]
    ring
  rw [h1]
  have hUU : U * star U = 1 := Unitary.coe_mul_star_self hρ.isHermitian.eigenvectorUnitary
  have hAt : star U * Aᵀ * U = (star U * A * U)ᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul]
    have hU1 : Uᵀ = star U := rfl
    have hU2 : (star U)ᵀ = U := Matrix.transpose_transpose U
    rw [hU1, hU2, mul_assoc]
  have htr_cov : bkmMetricCovariance ρ A B =
      Matrix.trace ((star U * A * U)ᵀ * (star U * kuboMoriL ρ B * U)) := by
    unfold bkmMetricCovariance
    have hprod : (star U * Aᵀ * U) * (star U * kuboMoriL ρ B * U) =
        star U * (Aᵀ * kuboMoriL ρ B) * U := by
      calc
        (star U * Aᵀ * U) * (star U * kuboMoriL ρ B * U)
            = star U * Aᵀ * (U * star U) * kuboMoriL ρ B * U := by simp only [mul_assoc]
        _ = star U * (Aᵀ * kuboMoriL ρ B) * U := by
              rw [hUU, mul_one]; simp only [mul_assoc]
    rw [← hAt, hprod, Matrix.trace_mul_cycle, hUU, Matrix.one_mul]
  rw [htr_cov, kubo_mori_l_eigenbasis hρ B, trace_transpose_mul_sum_single]
  unfold bkmInnerProduct ofRealMat
  have hre : (∑ i : Fin n, ∑ j : Fin n,
      (bkmWeightScalar (K i) (K j) : ℂ) *
        starRingEnd ℂ ((star U * A * U : Matrix (Fin n) (Fin n) ℝ).map Complex.ofReal i j) *
        ((star U * B * U : Matrix (Fin n) (Fin n) ℝ).map Complex.ofReal i j)).re =
      ∑ i : Fin n, ∑ j : Fin n,
        bkmWeightScalar (K i) (K j) * (star U * A * U) i j * (star U * B * U) i j := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Complex.conj_ofReal]
  rw [hre]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hwb : (logDividedDifference (hρ.isHermitian.eigenvalues i)
      (hρ.isHermitian.eigenvalues j))⁻¹ = bkmWeightScalar (K i) (K j) := by
    dsimp [K]
    rw [← bkm_weight_scalar_inv_eq_log_divided_diff (hρ.eigenvalues_pos i) (hρ.eigenvalues_pos j),
      inv_inv]
  rw [hwb]
  change bkmWeightScalar (K i) (K j) *
      (star (hρ.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) * B *
        (hρ.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)) i j *
      (star (hρ.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) * A *
        (hρ.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)) i j = _
  dsimp [U]
  ring

/-- Direct agreement of `bkmMetricResolvent` with `QuantumInfoFrechetCalculus.gBKM`
on the unit ball `‖ρ - 1‖ < 1` (assuming `[NeZero n]`). -/
theorem bkm_metric_resolvent_eq_g_bkm [NeZero n] {ρ : Matrix (Fin n) (Fin n) ℝ}
    (hρ : ρ.PosDef) (hball : ‖ρ - 1‖ < 1) (V W : Matrix (Fin n) (Fin n) ℝ)
    (hV : V.IsSymm) :
    bkmMetricResolvent ρ V W = gBKM (realMatrixTraceCLM n) ρ W V := by
  have hL : logFDeriv ρ = resolventInvLCLM ρ hρ := by
    have h1 := smul_inv_log_fderiv_eq_resolvent_inv_l hρ one_pos (by simpa using hball)
    simpa using h1
  rw [gBKM_apply, hL, resolvent_inv_l_clm_apply, real_matrix_trace_clm_apply,
    Matrix.trace_mul_comm]
  unfold bkmMetricResolvent
  rw [hV.eq]

/-- Complex full-cone improper resolvent integral `ℒ_ρ⁻¹(V) = ∫₀^∞ (ρ + s I)⁻¹ V (ρ + s I)⁻¹ ds`
on `Matrix (Fin n) (Fin n) ℂ`. -/
def complexResolventInvL (ρ V : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  ∫ s in Set.Ioi (0 : ℝ), (ρ + (s : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ * V *
    (ρ + (s : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹

/-- Complex full-cone BKM metric `g_ρ^{BKM}(V, W) = Re Tr(Vᴴ ℒ_ρ⁻¹(W))` on all
strictly positive Hermitian matrices `IsStrictlyPositive ρ`. -/
def complexBkmMetric (ρ V W : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  (Matrix.trace (Vᴴ * complexResolventInvL ρ W)).re

private lemma complex_pos_def_add_smul_one {ρ : Matrix (Fin n) (Fin n) ℂ} (hρ : ρ.PosDef)
    {s : ℝ} (hs : 0 ≤ s) :
    (ρ + (s : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).PosDef := by
  have hsymm : (ρ + (s : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).IsHermitian := by
    refine hρ.isHermitian.add ?_
    change ((s : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))ᴴ = _
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun x hx => ?_
  have h1 : 0 < x† ⬝ᵥ (ρ *ᵥ x) := hρ.dotProduct_mulVec_pos hx
  have hxx : 0 ≤ x† ⬝ᵥ x := dotProduct_star_self_nonneg x
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul]
  have h2 : 0 ≤ (s : ℂ) * (x† ⬝ᵥ x) := by
    have hs_c : (0 : ℂ) ≤ (s : ℂ) := by exact_mod_cast hs
    exact mul_nonneg hs_c hxx
  exact add_pos_of_pos_of_nonneg h1 h2

private lemma complex_resolvent_eq_conj_diagonal {ρ : Matrix (Fin n) (Fin n) ℂ} (hρ : ρ.PosDef)
    {s : ℝ} (hs : 0 ≤ s) :
    (ρ + (s : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ =
      (hρ.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *
        Matrix.diagonal (fun i : Fin n => ((hρ.isHermitian.eigenvalues i + s : ℝ) : ℂ)⁻¹) *
        star (hρ.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) := by
  let U := hρ.isHermitian.eigenvectorUnitary
  let φ := Unitary.conjStarAlgAut ℂ (Matrix (Fin n) (Fin n) ℂ) U
  let D : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.diagonal (fun i => ((hρ.isHermitian.eigenvalues i + s : ℝ) : ℂ))
  let Dinv : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.diagonal (fun i => ((hρ.isHermitian.eigenvalues i + s : ℝ) : ℂ)⁻¹)
  have hD : D * Dinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      have hpos : (hρ.isHermitian.eigenvalues i + s : ℝ) ≠ 0 :=
        (add_pos_of_pos_of_nonneg (hρ.eigenvalues_pos i) hs).ne'
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      change ((hρ.isHermitian.eigenvalues i + s : ℝ) : ℂ) *
          ((hρ.isHermitian.eigenvalues i + s : ℝ) : ℂ)⁻¹ = 1
      rw [mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hpos)]
    · simp [hij]
  have hdiag : φ D = ρ + (s : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    have hD' : D = Matrix.diagonal (RCLike.ofReal ∘ hρ.isHermitian.eigenvalues) +
        (s : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
      ext i j
      by_cases hij : i = j <;> simp [D, hij]
    rw [hD', map_add, map_smul, map_one, ← hρ.isHermitian.spectral_theorem]
  have hR : (ρ + (s : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) * φ Dinv = 1 := by
    rw [← hdiag, ← map_mul, hD, map_one]
  have hDet : IsUnit (ρ + (s : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (complex_pos_def_add_smul_one hρ hs).isUnit
  calc
    (ρ + (s : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹
        = (ρ + (s : ℂ) • 1)⁻¹ * ((ρ + (s : ℂ) • 1) * φ Dinv) := by rw [hR, mul_one]
    _ = ((ρ + (s : ℂ) • 1)⁻¹ * (ρ + (s : ℂ) • 1)) * φ Dinv := by rw [mul_assoc]
    _ = φ Dinv := by rw [Matrix.nonsing_inv_mul _ hDet, one_mul]
    _ = (U : Matrix (Fin n) (Fin n) ℂ) * Dinv * star (U : Matrix (Fin n) (Fin n) ℂ) := rfl

private lemma complex_matrix_eq_sum_single (M : Matrix (Fin n) (Fin n) ℂ) :
    M = ∑ i : Fin n, ∑ j : Fin n, M i j • Matrix.single i j (1 : ℂ) := by
  ext a b
  simp [Matrix.sum_apply, Matrix.single_apply, smul_eq_mul, ite_and]

private lemma complex_resolvent_integrand_eigenbasis {ρ : Matrix (Fin n) (Fin n) ℂ}
    (hρ : ρ.PosDef) (V : Matrix (Fin n) (Fin n) ℂ) {s : ℝ} (hs : 0 ≤ s) :
    (ρ + (s : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ * V *
        (ρ + (s : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ =
      Unitary.conjStarAlgAut ℂ (Matrix (Fin n) (Fin n) ℂ) hρ.isHermitian.eigenvectorUnitary
        (∑ i : Fin n, ∑ j : Fin n,
          ((1 / ((hρ.isHermitian.eigenvalues i + s) * (hρ.isHermitian.eigenvalues j + s))) •
            ((star (hρ.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) * V *
              (hρ.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)) i j)) •
            Matrix.single i j (1 : ℂ)) := by
  let U : Matrix (Fin n) (Fin n) ℂ := hρ.isHermitian.eigenvectorUnitary
  let Vt : Matrix (Fin n) (Fin n) ℂ := star U * V * U
  let Dinv : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.diagonal (fun i => ((hρ.isHermitian.eigenvalues i + s : ℝ) : ℂ)⁻¹)
  have hUU : U * star U = 1 := Unitary.coe_mul_star_self hρ.isHermitian.eigenvectorUnitary
  have hUsU : star U * U = 1 := Unitary.coe_star_mul_self hρ.isHermitian.eigenvectorUnitary
  have hV_eq : V = U * Vt * star U := by
    dsimp [Vt]
    calc
      V = (U * star U) * V * (U * star U) := by rw [hUU, one_mul, mul_one]
      _ = U * (star U * V * U) * star U := by simp only [mul_assoc]
  have hDmat : Dinv * Vt * Dinv =
      ∑ i : Fin n, ∑ j : Fin n,
        ((1 / ((hρ.isHermitian.eigenvalues i + s) * (hρ.isHermitian.eigenvalues j + s))) •
          Vt i j) • Matrix.single i j (1 : ℂ) := by
    have hmat := complex_matrix_eq_sum_single (Dinv * Vt * Dinv)
    conv_lhs => rw [hmat]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    congr 1
    simp only [Dinv, Matrix.diagonal_mul, Matrix.mul_diagonal, Complex.real_smul]
    have ha : (hρ.isHermitian.eigenvalues i + s : ℝ) ≠ 0 :=
      (add_pos_of_pos_of_nonneg (hρ.eigenvalues_pos i) hs).ne'
    have hb : (hρ.isHermitian.eigenvalues j + s : ℝ) ≠ 0 :=
      (add_pos_of_pos_of_nonneg (hρ.eigenvalues_pos j) hs).ne'
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr ha, Complex.ofReal_ne_zero.mpr hb]
  conv_lhs => rw [complex_resolvent_eq_conj_diagonal hρ hs, hV_eq]
  change (U * Dinv * star U) * (U * Vt * star U) * (U * Dinv * star U) =
    U * (∑ i : Fin n, ∑ j : Fin n, _) * star U
  rw [← hDmat]
  calc
    (U * Dinv * star U) * (U * Vt * star U) * (U * Dinv * star U)
        = U * (Dinv * (star U * U) * Vt * (star U * U) * Dinv) * star U := by
          simp only [mul_assoc]
    _ = U * (Dinv * Vt * Dinv) * star U := by
          simp [hUsU]

/-- Integrability of the complex resolvent integrand on `(0, ∞)` for all `IsStrictlyPositive ρ`. -/
theorem integrable_on_complex_resolvent_inv_integrand {ρ : Matrix (Fin n) (Fin n) ℂ}
    (hρ : IsStrictlyPositive ρ) (V : Matrix (Fin n) (Fin n) ℂ) :
    IntegrableOn
      (fun s : ℝ =>
        (ρ + (s : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ * V *
          (ρ + (s : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹)
      (Set.Ioi 0) := by
  have hpd : ρ.PosDef := Matrix.isStrictlyPositive_iff_posDef.mp hρ
  let U : Matrix (Fin n) (Fin n) ℂ := hpd.isHermitian.eigenvectorUnitary
  let Vt : Matrix (Fin n) (Fin n) ℂ := star U * V * U
  let conjCLM : Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
    (ContinuousLinearMap.mulLeftRight ℂ (Matrix (Fin n) (Fin n) ℂ) U (star U)).restrictScalars ℝ
  have hsum_int : IntegrableOn
      (fun s : ℝ => ∑ i : Fin n, ∑ j : Fin n,
        ((1 / ((hpd.isHermitian.eigenvalues i + s) * (hpd.isHermitian.eigenvalues j + s))) •
          Vt i j) • Matrix.single i j (1 : ℂ))
      (Set.Ioi 0) := by
    refine MeasureTheory.integrable_finsetSum _ fun i _ =>
      MeasureTheory.integrable_finsetSum _ fun j _ => ?_
    have hk : IntegrableOn
        (fun s : ℝ => 1 / ((hpd.isHermitian.eigenvalues i + s) *
          (hpd.isHermitian.eigenvalues j + s)))
        (Set.Ioi 0) :=
      integrableOn_Ioi_logResolventKernel (hpd.eigenvalues_pos i) (hpd.eigenvalues_pos j)
    exact (hk.smul_const (Vt i j)).smul_const (Matrix.single i j (1 : ℂ))
  have hcomp := conjCLM.integrable_comp hsum_int
  exact MeasureTheory.IntegrableOn.congr_fun hcomp (fun s hs =>
    (complex_resolvent_integrand_eigenbasis hpd V (le_of_lt hs)).symm) measurableSet_Ioi

private lemma complex_trace_conjTranspose_mul_sum_single (A : Matrix (Fin n) (Fin n) ℂ)
    (c : Fin n → Fin n → ℂ) :
    Matrix.trace (Aᴴ * ∑ i : Fin n, ∑ j : Fin n, (c i j) • Matrix.single i j (1 : ℂ)) =
      ∑ i : Fin n, ∑ j : Fin n, starRingEnd ℂ (A i j) * c i j := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.single_apply, Matrix.conjTranspose_apply, smul_eq_mul, ite_and, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single i (fun x _ hx => by simp [hx]) (fun h => absurd (Finset.mem_univ i) h),
    Finset.sum_eq_single j (fun x _ hx => by simp [hx]) (fun h => absurd (Finset.mem_univ j) h)]
  simp only [↓reduceIte, starRingEnd_apply]

/-- Spectral eigenbasis expansion of `complexResolventInvL` on all `IsStrictlyPositive ρ`. -/
theorem complex_resolvent_inv_l_eigenbasis {ρ : Matrix (Fin n) (Fin n) ℂ}
    (hρ : IsStrictlyPositive ρ) (V : Matrix (Fin n) (Fin n) ℂ) :
    let hpd : ρ.PosDef := Matrix.isStrictlyPositive_iff_posDef.mp hρ
    star (hpd.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *
        complexResolventInvL ρ V *
        (hpd.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) =
      ∑ i : Fin n, ∑ j : Fin n,
        (logDividedDifference (hpd.isHermitian.eigenvalues i) (hpd.isHermitian.eigenvalues j) •
          (star (hpd.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) * V *
            (hpd.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)) i j) •
          Matrix.single i j (1 : ℂ) := by
  intro hpd
  let U : Matrix (Fin n) (Fin n) ℂ := hpd.isHermitian.eigenvectorUnitary
  let Vt : Matrix (Fin n) (Fin n) ℂ := star U * V * U
  let conjSymmCLM : Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
    (ContinuousLinearMap.mulLeftRight ℂ (Matrix (Fin n) (Fin n) ℂ) (star U) U).restrictScalars ℝ
  have hUsU : star U * U = 1 := Unitary.coe_star_mul_self hpd.isHermitian.eigenvectorUnitary
  have hint := integrable_on_complex_resolvent_inv_integrand hρ V
  have hcomm := conjSymmCLM.integral_comp_comm hint
  change conjSymmCLM (∫ s in Set.Ioi (0 : ℝ), _) = _
  rw [← hcomm]
  have hpt : ∀ s ∈ Set.Ioi (0 : ℝ),
      conjSymmCLM ((ρ + (s : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ * V *
          (ρ + (s : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹) =
        ∑ i : Fin n, ∑ j : Fin n,
          ((1 / ((hpd.isHermitian.eigenvalues i + s) * (hpd.isHermitian.eigenvalues j + s))) •
            Vt i j) • Matrix.single i j (1 : ℂ) := by
    intro s hs
    rw [complex_resolvent_integrand_eigenbasis hpd V (le_of_lt hs)]
    change star U * (U * _ * star U) * U = _
    rw [mul_assoc (star U) (U * _ * star U) U, mul_assoc (U * _) (star U) U, hUsU, mul_one,
      ← mul_assoc (star U) U _, hUsU, one_mul]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hpt]
  have hsum_int : ∀ i : Fin n, IntegrableOn
      (fun s : ℝ => ∑ j : Fin n,
        ((1 / ((hpd.isHermitian.eigenvalues i + s) * (hpd.isHermitian.eigenvalues j + s))) •
          Vt i j) • Matrix.single i j (1 : ℂ))
      (Set.Ioi 0) := fun i =>
    MeasureTheory.integrable_finsetSum _ fun j _ =>
      ((integrableOn_Ioi_logResolventKernel (hpd.eigenvalues_pos i)
        (hpd.eigenvalues_pos j)).smul_const (Vt i j)).smul_const (Matrix.single i j (1 : ℂ))
  rw [MeasureTheory.integral_finsetSum _ fun i _ => hsum_int i]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MeasureTheory.integral_finsetSum _ fun j _ =>
    ((integrableOn_Ioi_logResolventKernel (hpd.eigenvalues_pos i)
      (hpd.eigenvalues_pos j)).smul_const (Vt i j)).smul_const (Matrix.single i j (1 : ℂ))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_smul_const, integral_smul_const,
    integral_Ioi_logResolventKernel (hpd.eigenvalues_pos i) (hpd.eigenvalues_pos j)]

/-- Spectral formula for `complexBkmMetric ρ V W` on all `IsStrictlyPositive ρ`. -/
theorem complex_bkm_metric_eigenbasis {ρ : Matrix (Fin n) (Fin n) ℂ} (hρ : IsStrictlyPositive ρ)
    (V W : Matrix (Fin n) (Fin n) ℂ) :
    let hpd : ρ.PosDef := Matrix.isStrictlyPositive_iff_posDef.mp hρ
    let U : Matrix (Fin n) (Fin n) ℂ := hpd.isHermitian.eigenvectorUnitary
    complexBkmMetric ρ V W =
      (∑ i : Fin n, ∑ j : Fin n,
        (logDividedDifference (hpd.isHermitian.eigenvalues i) (hpd.isHermitian.eigenvalues j) : ℂ) *
          starRingEnd ℂ ((star U * V * U) j i) * (star U * W * U) j i).re := by
  intro hpd U
  let Vt : Matrix (Fin n) (Fin n) ℂ := star U * V * U
  have hUU : U * star U = 1 := Unitary.coe_mul_star_self hpd.isHermitian.eigenvectorUnitary
  have hVtH : star U * Vᴴ * U = Vtᴴ := by
    dsimp [Vt]
    have h1 : (star U : Matrix (Fin n) (Fin n) ℂ)ᴴ = U := by
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
    have h2 : (U : Matrix (Fin n) (Fin n) ℂ)ᴴ = star U :=
      (Matrix.star_eq_conjTranspose U).symm
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, h1, h2, mul_assoc]
  have htr : Matrix.trace (Vᴴ * complexResolventInvL ρ W) =
      Matrix.trace (Vtᴴ * (star U * complexResolventInvL ρ W * U)) := by
    have hprod : (star U * Vᴴ * U) * (star U * complexResolventInvL ρ W * U) =
        star U * (Vᴴ * complexResolventInvL ρ W) * U := by
      calc
        (star U * Vᴴ * U) * (star U * complexResolventInvL ρ W * U)
            = star U * Vᴴ * (U * star U) * complexResolventInvL ρ W * U := by simp only [mul_assoc]
        _ = star U * (Vᴴ * complexResolventInvL ρ W) * U := by
              rw [hUU, mul_one]; simp only [mul_assoc]
    rw [← hVtH, hprod, Matrix.trace_mul_cycle, hUU, Matrix.one_mul]
  unfold complexBkmMetric
  rw [htr, complex_resolvent_inv_l_eigenbasis hρ W, complex_trace_conjTranspose_mul_sum_single]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  dsimp [Vt]
  rw [logDividedDifference_symm (hpd.isHermitian.eigenvalues j) (hpd.isHermitian.eigenvalues i)]
  dsimp only [U]
  rw [mul_left_comm, ← mul_assoc]

/-- Symmetry of the complex full-cone BKM metric on all `IsStrictlyPositive ρ`. -/
theorem complex_bkm_metric_symm {ρ : Matrix (Fin n) (Fin n) ℂ} (hρ : IsStrictlyPositive ρ)
    (V W : Matrix (Fin n) (Fin n) ℂ) :
    complexBkmMetric ρ V W = complexBkmMetric ρ W V := by
  have hpd := Matrix.isStrictlyPositive_iff_posDef.mp hρ
  rw [complex_bkm_metric_eigenbasis hρ V W, complex_bkm_metric_eigenbasis hρ W V]
  let U : Matrix (Fin n) (Fin n) ℂ := hpd.isHermitian.eigenvectorUnitary
  rw [Complex.re_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.re_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hconj_re : ∀ a b : ℂ, (starRingEnd ℂ a * b).re = (starRingEnd ℂ b * a).re := by
    intro a b
    simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  rw [mul_assoc (logDividedDifference (hpd.isHermitian.eigenvalues i)
      (hpd.isHermitian.eigenvalues j) : ℂ), Complex.re_ofReal_mul]
  rw [mul_assoc (logDividedDifference (hpd.isHermitian.eigenvalues i)
      (hpd.isHermitian.eigenvalues j) : ℂ), Complex.re_ofReal_mul, hconj_re]

/-- Positive definiteness of `complexBkmMetric`: `complexBkmMetric ρ V V = 0 ↔ V = 0`
for all `IsStrictlyPositive ρ`. -/
theorem complex_bkm_metric_eq_zero_iff {ρ : Matrix (Fin n) (Fin n) ℂ} (hρ : IsStrictlyPositive ρ)
    (V : Matrix (Fin n) (Fin n) ℂ) :
    complexBkmMetric ρ V V = 0 ↔ V = 0 := by
  have hpd := Matrix.isStrictlyPositive_iff_posDef.mp hρ
  let U : Matrix (Fin n) (Fin n) ℂ := hpd.isHermitian.eigenvectorUnitary
  let Vt : Matrix (Fin n) (Fin n) ℂ := star U * V * U
  have hUU : U * star U = 1 := Unitary.coe_mul_star_self hpd.isHermitian.eigenvectorUnitary
  have hre : complexBkmMetric ρ V V =
      ∑ i : Fin n, ∑ j : Fin n,
        logDividedDifference (hpd.isHermitian.eigenvalues i) (hpd.isHermitian.eigenvalues j) *
          Complex.normSq (Vt j i) := by
    rw [complex_bkm_metric_eigenbasis hρ V V, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hns : starRingEnd ℂ (Vt j i) * Vt j i = (Complex.normSq (Vt j i) : ℂ) := by
      apply Complex.ext <;> simp [Complex.normSq]; ring
    rw [mul_assoc]
    dsimp only [Vt, U] at hns ⊢
    rw [hns, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hre]
  constructor
  · intro h0
    have hterm_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        0 ≤ ∑ j : Fin n, logDividedDifference (hpd.isHermitian.eigenvalues i)
          (hpd.isHermitian.eigenvalues j) * Complex.normSq (Vt j i) := fun i _ =>
      Finset.sum_nonneg fun j _ => mul_nonneg
        (logDividedDifference_pos (hpd.eigenvalues_pos i) (hpd.eigenvalues_pos j)).le
        (Complex.normSq_nonneg _)
    have hrow0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp h0
    have hVt0 : Vt = 0 := by
      ext j i
      have hi := hrow0 i (Finset.mem_univ i)
      have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => mul_nonneg
        (logDividedDifference_pos (hpd.eigenvalues_pos i) (hpd.eigenvalues_pos k)).le
        (Complex.normSq_nonneg _))).mp hi j (Finset.mem_univ j)
      have hlog_pos := logDividedDifference_pos (hpd.eigenvalues_pos i) (hpd.eigenvalues_pos j)
      have hns0 : Complex.normSq (Vt j i) = 0 := (mul_eq_zero.mp hj).resolve_left hlog_pos.ne'
      exact Complex.normSq_eq_zero.mp hns0
    calc
      V = (U * star U) * V * (U * star U) := by rw [hUU, one_mul, mul_one]
      _ = U * Vt * star U := by dsimp [Vt]; simp only [mul_assoc]
      _ = 0 := by rw [hVt0, Matrix.mul_zero, Matrix.zero_mul]
  · rintro rfl
    simp [Vt]

theorem complex_bkm_metric_pos {ρ : Matrix (Fin n) (Fin n) ℂ} (hρ : IsStrictlyPositive ρ)
    {V : Matrix (Fin n) (Fin n) ℂ} (hV : V ≠ 0) :
    0 < complexBkmMetric ρ V V := by
  have hpd := Matrix.isStrictlyPositive_iff_posDef.mp hρ
  let U : Matrix (Fin n) (Fin n) ℂ := hpd.isHermitian.eigenvectorUnitary
  have hnonneg : 0 ≤ complexBkmMetric ρ V V := by
    rw [complex_bkm_metric_eigenbasis hρ V V, Complex.re_sum]
    refine Finset.sum_nonneg fun i _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_nonneg fun j _ => ?_
    have hns : starRingEnd ℂ ((star U * V * U) j i) * (star U * V * U) j i =
        (Complex.normSq ((star U * V * U) j i) : ℂ) := by
      apply Complex.ext <;> simp [Complex.normSq]; ring
    rw [mul_assoc]
    dsimp only [U] at hns ⊢
    rw [hns, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact mul_nonneg (logDividedDifference_pos (hpd.eigenvalues_pos i) (hpd.eigenvalues_pos j)).le
      (Complex.normSq_nonneg _)
  exact lt_of_le_of_ne hnonneg (Ne.symm (mt (complex_bkm_metric_eq_zero_iff hρ V).mp hV))

/-- Compatibility of `complexBkmMetric` with real `bkmMetricResolvent` via `ofRealMat`. -/
theorem complex_bkm_metric_of_real {ρ : Matrix (Fin n) (Fin n) ℝ} (hρ : ρ.PosDef)
    (V W : Matrix (Fin n) (Fin n) ℝ) :
    complexBkmMetric (ofRealMat ρ) (ofRealMat V) (ofRealMat W) =
      bkmMetricResolvent ρ V W := by
  let ofR : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := ofRealMat
        map_add' := fun A B => by ext i j; simp [ofRealMat]
        map_smul' := fun r A => by ext i j; simp [ofRealMat] }
  have hofR_mul (A B : Matrix (Fin n) (Fin n) ℝ) :
      ofRealMat (A * B) = ofRealMat A * ofRealMat B := by
    change (Complex.ofRealHom).mapMatrix (A * B) =
      (Complex.ofRealHom).mapMatrix A * (Complex.ofRealHom).mapMatrix B
    exact Matrix.map_mul
  have hofR_inv (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef) :
      (ofRealMat A)⁻¹ = ofRealMat A⁻¹ := by
    have hAdet : IsUnit A.det := isUnit_iff_ne_zero.mpr hA.det_pos.ne'
    have hCpos : (ofRealMat A).PosDef := of_real_mat_pos_def ⟨A, hA.isHermitian, hA⟩
    have hCdet : IsUnit (ofRealMat A).det := (Matrix.isUnit_iff_isUnit_det _).mp hCpos.isUnit
    have hmul : ofRealMat A * ofRealMat A⁻¹ = 1 := by
      rw [← hofR_mul, Matrix.mul_nonsing_inv A hAdet]
      ext i j; by_cases hij : i = j <;> simp [ofRealMat, hij, Matrix.one_apply]
    calc
      (ofRealMat A)⁻¹ = (ofRealMat A)⁻¹ * (ofRealMat A * ofRealMat A⁻¹) := by rw [hmul, mul_one]
      _ = ((ofRealMat A)⁻¹ * ofRealMat A) * ofRealMat A⁻¹ := by rw [mul_assoc]
      _ = ofRealMat A⁻¹ := by rw [Matrix.nonsing_inv_mul _ hCdet, one_mul]
  have hres : complexResolventInvL (ofRealMat ρ) (ofRealMat W) =
      ofRealMat (resolventInvL ρ W) := by
    unfold complexResolventInvL resolventInvL
    have hint := integrable_on_resolvent_inv_integrand hρ W
    change _ = ofR (∫ s in Set.Ioi (0 : ℝ),
      (ρ + s • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ * W *
        (ρ + s • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹)
    rw [← ofR.integral_comp_comm hint]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    change ((ofRealMat ρ + (s : ℂ) • 1)⁻¹ * ofRealMat W * (ofRealMat ρ + (s : ℂ) • 1)⁻¹) =
      ofRealMat ((ρ + s • 1)⁻¹ * W * (ρ + s • 1)⁻¹)
    have hsum : ofRealMat ρ + (s : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) =
        ofRealMat (ρ + s • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
      ext i j; by_cases hij : i = j <;> simp [ofRealMat, hij]
    rw [hsum, hofR_inv _ (pos_def_add_smul_one_real hρ (le_of_lt hs)), ← hofR_mul, ← hofR_mul]
  have hVH : (ofRealMat V)ᴴ = ofRealMat Vᵀ := by
    ext i j; simp [ofRealMat, Complex.conj_ofReal]
  unfold complexBkmMetric bkmMetricResolvent
  rw [hres, hVH, ← hofR_mul]
  have htr : Matrix.trace (ofRealMat (Vᵀ * resolventInvL ρ W)) =
      Complex.ofReal (Matrix.trace (Vᵀ * resolventInvL ρ W)) := by
    simp [Matrix.trace, Matrix.diag, ofRealMat]
  rw [htr, Complex.ofReal_re]

private lemma commute_inv_of_commute_mat {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsUnit A) (hAB : Commute A B) : Commute A⁻¹ B := by
  have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hL : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hAdet
  have hR : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hAdet
  change A⁻¹ * B = B * A⁻¹
  calc
    A⁻¹ * B = A⁻¹ * B * (A * A⁻¹) := by rw [hR, mul_one]
    _ = A⁻¹ * (B * A) * A⁻¹ := by simp only [mul_assoc]
    _ = A⁻¹ * (A * B) * A⁻¹ := by rw [hAB.symm.eq]
    _ = (A⁻¹ * A) * B * A⁻¹ := by simp only [mul_assoc]
    _ = B * A⁻¹ := by rw [hL, one_mul]

/-- Commutation collapse of the full-cone resolvent operator:
when `ρ.PosDef` and `Commute ρ W`, `ℒ_ρ⁻¹(W) = ρ⁻¹ * W` for ALL `ρ.PosDef`. -/
theorem resolvent_inv_l_of_commute {ρ W : Matrix (Fin n) (Fin n) ℝ} (hρ : ρ.PosDef)
    (hcomm : Commute ρ W) :
    resolventInvL ρ W = ρ⁻¹ * W := by
  let U : Matrix (Fin n) (Fin n) ℝ := hρ.isHermitian.eigenvectorUnitary
  let Wt : Matrix (Fin n) (Fin n) ℝ := star U * W * U
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal hρ.isHermitian.eigenvalues
  have hUU : U * star U = 1 := Unitary.coe_mul_star_self hρ.isHermitian.eigenvectorUnitary
  have hUsU : star U * U = 1 := Unitary.coe_star_mul_self hρ.isHermitian.eigenvectorUnitary
  have hspec : ρ = U * D * star U := hρ.isHermitian.spectral_theorem
  have hD_comm : Commute D Wt := by
    change D * (star U * W * U) = (star U * W * U) * D
    have hD_eq : D = star U * ρ * U := by
      rw [hspec]
      rw [mul_assoc (star U) (U * D * star U) U, mul_assoc (U * D) (star U) U, hUsU, mul_one,
        ← mul_assoc (star U) U D, hUsU, one_mul]
    rw [hD_eq]
    calc
      (star U * ρ * U) * (star U * W * U)
          = star U * ρ * (U * star U) * W * U := by simp only [mul_assoc]
      _ = star U * (ρ * W) * U := by rw [hUU, mul_one]; simp only [mul_assoc]
      _ = star U * (W * ρ) * U := by rw [hcomm.eq]
      _ = (star U * W) * (U * star U) * ρ * U := by rw [hUU, mul_one]; simp only [mul_assoc]
      _ = (star U * W * U) * (star U * ρ * U) := by simp only [mul_assoc]
  have hWt_offdiag : ∀ i j : Fin n,
      hρ.isHermitian.eigenvalues i ≠ hρ.isHermitian.eigenvalues j → Wt i j = 0 := by
    intro i j hij
    have hM := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i j) hD_comm.eq
    simp only [D, Matrix.diagonal_mul, Matrix.mul_diagonal] at hM
    have hsub : (hρ.isHermitian.eigenvalues i - hρ.isHermitian.eigenvalues j) * Wt i j = 0 := by
      linarith
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hij)
  have hconj_res : star U * resolventInvL ρ W * U = star U * (ρ⁻¹ * W) * U := by
    rw [resolvent_inv_l_eigenbasis hρ W]
    have hDinv : star U * ρ⁻¹ * U =
        Matrix.diagonal (fun i => (hρ.isHermitian.eigenvalues i)⁻¹) := by
      have hDet : IsUnit D.det := by
        rw [Matrix.det_diagonal]
        exact isUnit_iff_ne_zero.mpr
          (Finset.prod_ne_zero_iff.mpr fun i _ => (hρ.eigenvalues_pos i).ne')
      have hR : D * Matrix.diagonal (fun i => (hρ.isHermitian.eigenvalues i)⁻¹) = 1 := by
        rw [Matrix.diagonal_mul_diagonal]
        ext i j; by_cases hij : i = j
        · subst hij; simp [(hρ.eigenvalues_pos i).ne']
        · simp [hij]
      have hρR : ρ * (U * Matrix.diagonal (fun i => (hρ.isHermitian.eigenvalues i)⁻¹) * star U) = 1 := by
        nth_rw 1 [hspec]
        calc
          (U * D * star U) * (U * Matrix.diagonal (fun i => (hρ.isHermitian.eigenvalues i)⁻¹) * star U)
              = U * D * (star U * U) * Matrix.diagonal (fun i => (hρ.isHermitian.eigenvalues i)⁻¹) *
                  star U := by simp only [mul_assoc]
          _ = U * (D * Matrix.diagonal (fun i => (hρ.isHermitian.eigenvalues i)⁻¹)) * star U := by
                rw [hUsU, mul_one]; simp only [mul_assoc]
          _ = 1 := by rw [hR, mul_one, hUU]
      have hρdet : IsUnit ρ.det := isUnit_iff_ne_zero.mpr hρ.det_pos.ne'
      have hρinv : ρ⁻¹ = U * Matrix.diagonal (fun i => (hρ.isHermitian.eigenvalues i)⁻¹) * star U := by
        calc
          ρ⁻¹ = ρ⁻¹ * (ρ * (U * Matrix.diagonal (fun i => (hρ.isHermitian.eigenvalues i)⁻¹) * star U)) := by
                rw [hρR, mul_one]
          _ = (ρ⁻¹ * ρ) * (U * Matrix.diagonal (fun i => (hρ.isHermitian.eigenvalues i)⁻¹) * star U) := by
                simp only [mul_assoc]
          _ = U * Matrix.diagonal (fun i => (hρ.isHermitian.eigenvalues i)⁻¹) * star U := by
                rw [Matrix.nonsing_inv_mul _ hρdet, one_mul]
      rw [hρinv]
      rw [mul_assoc (star U) (U * _ * star U) U, mul_assoc (U * _) (star U) U, hUsU, mul_one,
        ← mul_assoc (star U) U _, hUsU, one_mul]
    have hmul : star U * (ρ⁻¹ * W) * U =
        Matrix.diagonal (fun i => (hρ.isHermitian.eigenvalues i)⁻¹) * Wt := by
      rw [← hDinv]
      calc
        star U * (ρ⁻¹ * W) * U
            = star U * ρ⁻¹ * 1 * W * U := by simp only [mul_one, mul_assoc]
        _ = star U * ρ⁻¹ * (U * star U) * W * U := by rw [hUU]
        _ = (star U * ρ⁻¹ * U) * (star U * W * U) := by simp only [mul_assoc]
    rw [hmul]
    ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, ite_and,
      Matrix.diagonal_mul]
    rw [Finset.sum_eq_single i (fun x _ hx => by simp [hx]) (fun h => absurd (Finset.mem_univ i) h),
      Finset.sum_eq_single j (fun x _ hx => by simp [hx]) (fun h => absurd (Finset.mem_univ j) h)]
    simp only [↓reduceIte]
    change logDividedDifference (hρ.isHermitian.eigenvalues i) (hρ.isHermitian.eigenvalues j) *
        Wt i j * 1 = (hρ.isHermitian.eigenvalues i)⁻¹ * Wt i j
    by_cases hij : hρ.isHermitian.eigenvalues i = hρ.isHermitian.eigenvalues j
    · rw [hij, logDividedDifference_self, mul_one]
    · rw [hWt_offdiag i j hij, mul_zero, zero_mul, mul_zero]
  calc
    resolventInvL ρ W = (U * star U) * resolventInvL ρ W * (U * star U) := by
          rw [hUU, one_mul, mul_one]
    _ = U * (star U * resolventInvL ρ W * U) * star U := by simp only [mul_assoc]
    _ = U * (star U * (ρ⁻¹ * W) * U) * star U := by rw [hconj_res]
    _ = (U * star U) * (ρ⁻¹ * W) * (U * star U) := by simp only [mul_assoc]
    _ = ρ⁻¹ * W := by rw [hUU, one_mul, mul_one]

/-- **Cartan-Slice Collapse of `bkmMetricResolvent` to Classical Fisher–Rao**:
When `ρ.PosDef` and either `Commute ρ V` or `Commute ρ W`, `g_ρ^{BKM}(V, W) = Tr(Vᵀ ρ⁻¹ W)`. -/
theorem bkm_metric_resolvent_collapse_of_commute {ρ V W : Matrix (Fin n) (Fin n) ℝ}
    (hρ : ρ.PosDef) (hcomm : Commute ρ V ∨ Commute ρ W) :
    bkmMetricResolvent ρ V W = Matrix.trace (Vᵀ * ρ⁻¹ * W) := by
  rcases hcomm with hV | hW
  · rw [bkm_metric_resolvent_symm hρ V W]
    unfold bkmMetricResolvent
    have hρT : ρᵀ = ρ := hρ.isHermitian.eq
    rw [resolvent_inv_l_of_commute hρ hV, ← Matrix.trace_transpose,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hρT,
      Matrix.transpose_transpose]
  · unfold bkmMetricResolvent
    rw [resolvent_inv_l_of_commute hρ hW, mul_assoc]

/-- Symmetric square root of `ρ : SPD n` in `SPD n`. -/
def spdSqrt (ρ : SPD n) : SPD n where
  mat := CFC.sqrt ρ.mat
  symm := (CFC.sqrt_nonneg ρ.mat).posSemidef.isHermitian
  pos := by
    have hpsd := (CFC.sqrt_nonneg ρ.mat).posSemidef
    have hunit : IsUnit (CFC.sqrt ρ.mat) :=
      (CFC.isUnit_sqrt_iff ρ.mat ρ.pos.posSemidef.nonneg).2 ρ.pos.isUnit
    have hdet : (CFC.sqrt ρ.mat).det ≠ 0 :=
      (Matrix.isUnit_iff_isUnit_det _).mp hunit |>.ne_zero
    refine hpsd.isHermitian.posDef_iff_eigenvalues_pos.mpr fun i => ?_
    have hne : hpsd.1.eigenvalues i ≠ 0 := by
      intro hz
      apply hdet
      rw [hpsd.isHermitian.det_eq_prod_eigenvalues]
      exact Finset.prod_eq_zero (Finset.mem_univ i) hz
    exact lt_of_le_of_ne (hpsd.eigenvalues_nonneg i) (Ne.symm hne)

/-- **Cartan-Slice Collapse Linking BKM and Dikin Metrics**:
On the commuting Cartan slice (`Commute ρ.mat V` or `Commute ρ.mat W`, with `V.IsSymm`),
1. `bkmMetricResolvent ρ.mat V W = dikinMetric ρ (ρ.mat * V) W` (multiplicative tangent rescaling);
2. at the identity `ρ = SPD.identity n`, `bkmMetricResolvent 1 V W = dikinMetric 1 V W`;
3. when `V` commutes with `ρ^{1/2}` (e.g., spectral polynomials in `ρ`),
   `bkmMetricResolvent ρ.mat V W = dikinMetric (spdSqrt ρ) V W`. -/
theorem bkm_metric_collapse_dikin_of_commute (ρ : SPD n) (V W : Matrix (Fin n) (Fin n) ℝ)
    (hV_symm : V.IsSymm) (hcomm : Commute ρ.mat V ∨ Commute ρ.mat W) :
    bkmMetricResolvent ρ.mat V W = dikinMetric ρ (ρ.mat * V) W ∧
      (ρ = SPD.identity n → bkmMetricResolvent ρ.mat V W = dikinMetric ρ V W) ∧
      (Commute (spdSqrt ρ).mat V → bkmMetricResolvent ρ.mat V W = dikinMetric (spdSqrt ρ) V W) := by
  have hcol := bkm_metric_resolvent_collapse_of_commute ρ.pos hcomm
  rw [hV_symm.eq] at hcol
  have hρdet : IsUnit ρ.mat.det := isUnit_iff_ne_zero.mpr ρ.det_ne_zero
  have hinv_mul : ρ.mat⁻¹ * ρ.mat = 1 := Matrix.nonsing_inv_mul ρ.mat hρdet
  have hdikin_rescaled : dikinMetric ρ (ρ.mat * V) W = Matrix.trace (V * ρ.mat⁻¹ * W) := by
    unfold dikinMetric
    simp only [← mul_assoc]
    rw [hinv_mul, one_mul]
  refine ⟨hcol.trans hdikin_rescaled.symm, ?_, ?_⟩
  · rintro rfl
    simpa [dikinMetric] using hcol
  · intro hsqrt_comm
    have hS_inv_comm : Commute (spdSqrt ρ).mat⁻¹ V :=
      commute_inv_of_commute_mat (spdSqrt ρ).pos.isUnit hsqrt_comm
    have hS_sq : (spdSqrt ρ).mat * (spdSqrt ρ).mat = ρ.mat :=
      CFC.sqrt_mul_sqrt_self ρ.mat ρ.pos.posSemidef.nonneg
    have hS_inv_sq : (spdSqrt ρ).mat⁻¹ * (spdSqrt ρ).mat⁻¹ = ρ.mat⁻¹ := by
      have hDetS : IsUnit (spdSqrt ρ).mat.det :=
        isUnit_iff_ne_zero.mpr (spdSqrt ρ).det_ne_zero
      have hR : ρ.mat * ((spdSqrt ρ).mat⁻¹ * (spdSqrt ρ).mat⁻¹) = 1 := by
        rw [← hS_sq]
        calc
          ((spdSqrt ρ).mat * (spdSqrt ρ).mat) * ((spdSqrt ρ).mat⁻¹ * (spdSqrt ρ).mat⁻¹)
              = (spdSqrt ρ).mat * ((spdSqrt ρ).mat * (spdSqrt ρ).mat⁻¹) * (spdSqrt ρ).mat⁻¹ := by
                  simp only [mul_assoc]
          _ = 1 := by
                rw [Matrix.mul_nonsing_inv _ hDetS, mul_one, Matrix.mul_nonsing_inv _ hDetS]
      calc
        (spdSqrt ρ).mat⁻¹ * (spdSqrt ρ).mat⁻¹
            = 1 * ((spdSqrt ρ).mat⁻¹ * (spdSqrt ρ).mat⁻¹) := (one_mul _).symm
        _ = (ρ.mat⁻¹ * ρ.mat) * ((spdSqrt ρ).mat⁻¹ * (spdSqrt ρ).mat⁻¹) := by rw [hinv_mul]
        _ = ρ.mat⁻¹ * (ρ.mat * ((spdSqrt ρ).mat⁻¹ * (spdSqrt ρ).mat⁻¹)) := by
              simp only [mul_assoc]
        _ = ρ.mat⁻¹ := by rw [hR, mul_one]
    rw [hcol]
    unfold dikinMetric
    rw [hS_inv_comm.eq, mul_assoc V (spdSqrt ρ).mat⁻¹ (spdSqrt ρ).mat⁻¹, hS_inv_sq]

end Order2FullConeBKMMetricAndCartanCollapse

section Order2SymplecticKahlerParaKahlerAndTomitaTriad

variable {n : ℕ}

/-- Para-Kähler involution `K(V, W) = (V, -W)` on the doubled tangent bundle
`SymmMat n × SymmMat n` (`K² = +I`). -/
def coneParaK (n : ℕ) : SymmMat n × SymmMat n →ₗ[ℝ] SymmMat n × SymmMat n where
  toFun ξ := (ξ.1, -ξ.2)
  map_add' ξ η := Prod.ext rfl (SymmMat.ext (neg_add ξ.2.1 η.2.1))
  map_smul' r ξ := Prod.ext rfl (SymmMat.ext (smul_neg r ξ.2.1).symm)

@[simp]
lemma cone_para_k_apply (ξ : SymmMat n × SymmMat n) :
    coneParaK n ξ = (ξ.1, -ξ.2) := rfl

/-- Para-Kähler involutivity `K² = +I`. -/
theorem cone_para_k_sq (ξ : SymmMat n × SymmMat n) :
    coneParaK n (coneParaK n ξ) = ξ :=
  Prod.ext rfl (neg_neg ξ.2)

/-- Kähler complex structure `J(V, W) = (-W, V)` on `SymmMat n × SymmMat n` (`J² = -I`). -/
def coneKahlerJ (n : ℕ) : SymmMat n × SymmMat n →ₗ[ℝ] SymmMat n × SymmMat n where
  toFun ξ := (-ξ.2, ξ.1)
  map_add' ξ η := Prod.ext (SymmMat.ext (neg_add ξ.2.1 η.2.1)) rfl
  map_smul' r ξ := Prod.ext (SymmMat.ext (smul_neg r ξ.2.1).symm) rfl

@[simp]
lemma cone_kahler_j_apply (ξ : SymmMat n × SymmMat n) :
    coneKahlerJ n ξ = (-ξ.2, ξ.1) := rfl

/-- Kähler complex structure identity `J² = -I`. -/
theorem cone_kahler_j_sq (ξ : SymmMat n × SymmMat n) :
    coneKahlerJ n (coneKahlerJ n ξ) = -ξ :=
  rfl

/-- Exact anti-commutation `K(J ξ) + J(K ξ) = 0` of the Para-Kähler and Kähler structures. -/
theorem cone_para_k_comp_kahler_j (ξ : SymmMat n × SymmMat n) :
    coneParaK n (coneKahlerJ n ξ) + coneKahlerJ n (coneParaK n ξ) = 0 :=
  Prod.ext (SymmMat.ext (add_neg_cancel _)) (SymmMat.ext (neg_add_cancel _))

/-- Canonical Darboux / KKS symplectic form on `SymmMat n × SymmMat n`:
`ω((V₁, W₁), (V₂, W₂)) = Tr(V₁ W₂ - V₂ W₁)`. -/
def coneDarbouxSymp (ξ η : SymmMat n × SymmMat n) : ℝ :=
  Matrix.trace (ξ.1.1 * η.2.1 - η.1.1 * ξ.2.1)

/-- Canonical flat Kähler metric on `SymmMat n × SymmMat n`:
`g((V₁, W₁), (V₂, W₂)) = Tr(V₁ V₂ + W₁ W₂)`. -/
def coneKahlerMetric (ξ η : SymmMat n × SymmMat n) : ℝ :=
  Matrix.trace (ξ.1.1 * η.1.1 + ξ.2.1 * η.2.1)

/-- Canonical flat Para-Kähler neutral metric on `SymmMat n × SymmMat n`:
`g_Para((V₁, W₁), (V₂, W₂)) = Tr(V₁ W₂ + V₂ W₁)`. -/
def coneParaMetric (ξ η : SymmMat n × SymmMat n) : ℝ :=
  Matrix.trace (ξ.1.1 * η.2.1 + η.1.1 * ξ.2.1)

/-- Dikin-weighted Kähler metric on `SymmMat n × SymmMat n` at `X : SPD n`. -/
def dikinKahlerMetric (X : SPD n) (ξ η : SymmMat n × SymmMat n) : ℝ :=
  dikinMetric X ξ.1.1 η.1.1 + dikinMetric X ξ.2.1 η.2.1

/-- Dikin-weighted Para-Kähler metric on `SymmMat n × SymmMat n` at `X : SPD n`. -/
def dikinParaMetric (X : SPD n) (ξ η : SymmMat n × SymmMat n) : ℝ :=
  dikinMetric X ξ.1.1 η.2.1 + dikinMetric X η.1.1 ξ.2.1

/-- Dikin-weighted KKS / Darboux symplectic form on `SymmMat n × SymmMat n` at `X : SPD n`. -/
def dikinSymp (X : SPD n) (ξ η : SymmMat n × SymmMat n) : ℝ :=
  dikinMetric X ξ.1.1 η.2.1 - dikinMetric X η.1.1 ξ.2.1

/-- Full-cone BKM-weighted Kähler metric on `SymmMat n × SymmMat n` at `ρ.PosDef`. -/
def bkmKahlerMetric (ρ : Matrix (Fin n) (Fin n) ℝ) (ξ η : SymmMat n × SymmMat n) : ℝ :=
  bkmMetricResolvent ρ ξ.1.1 η.1.1 + bkmMetricResolvent ρ ξ.2.1 η.2.1

/-- Full-cone BKM-weighted Para-Kähler neutral metric on `SymmMat n × SymmMat n`. -/
def bkmParaMetricDoubled (ρ : Matrix (Fin n) (Fin n) ℝ) (ξ η : SymmMat n × SymmMat n) : ℝ :=
  bkmMetricResolvent ρ ξ.1.1 η.2.1 + bkmMetricResolvent ρ η.1.1 ξ.2.1

/-- Full-cone BKM-weighted KKS / Darboux symplectic 2-form on `SymmMat n × SymmMat n`. -/
def bkmSymp (ρ : Matrix (Fin n) (Fin n) ℝ) (ξ η : SymmMat n × SymmMat n) : ℝ :=
  bkmMetricResolvent ρ ξ.1.1 η.2.1 - bkmMetricResolvent ρ η.1.1 ξ.2.1

/-- Bridge between `coneDarbouxSymp` and `QuantumInfoFrechetCalculus.bregmanDarbouxSymp`. -/
theorem cone_darboux_symp_eq_bregman (ξ η : SymmMat n × SymmMat n) :
    coneDarbouxSymp ξ η =
      bregmanDarbouxSymp (realMatrixTraceCLM n) (ξ.1.1, ξ.2.1) (η.1.1, η.2.1) := by
  unfold coneDarbouxSymp bregmanDarbouxSymp
  simp [Matrix.trace_sub]

/-- Bridge between `dikinParaMetric` and `QuantumInfoFrechetCalculus.bkmParaMetric`. -/
theorem dikin_para_metric_eq_bkm_para_metric (X : SPD n) (ξ η : SymmMat n × SymmMat n) :
    dikinParaMetric X ξ η =
      bkmParaMetric (realMatrixTraceCLM n) X.mat (ξ.1.1, ξ.2.1) (η.1.1, η.2.1) := by
  have hXinv : Ring.inverse X.mat = X.mat⁻¹ := by
    rw [Matrix.nonsing_inv_eq_ringInverse]
  unfold dikinParaMetric dikinMetric bkmParaMetric
    InfoGeometry.ModularForms.OperatorSiegel.paraMetric
    InfoGeometry.ModularForms.OperatorSiegel.paraHessian
  rw [hXinv]
  rfl

/-- Bridge between `dikinSymp` and `QuantumInfoFrechetCalculus.bkmParaSymp`. -/
theorem dikin_symp_eq_bkm_para_symp (X : SPD n) (ξ η : SymmMat n × SymmMat n) :
    dikinSymp X ξ η =
      bkmParaSymp (realMatrixTraceCLM n) X.mat (ξ.1.1, ξ.2.1) (η.1.1, η.2.1) := by
  have hXinv : Ring.inverse X.mat = X.mat⁻¹ := by
    rw [Matrix.nonsing_inv_eq_ringInverse]
  unfold dikinSymp dikinMetric bkmParaSymp
    InfoGeometry.ModularForms.OperatorSiegel.paraSymp
    InfoGeometry.ModularForms.OperatorSiegel.paraHessian
  rw [hXinv]
  rfl

/-- Bridge between `bkmSymp` (on all `ρ.PosDef`) and `bregmanDarbouxSymp` via `resolventInvL`,
plus `bkmParaSymp_from_traceLogHessian` on `‖ρ - 1‖ < 1`. -/
theorem bkm_symp_eq_bregman_darboux (ρ : Matrix (Fin n) (Fin n) ℝ)
    (ξ η : SymmMat n × SymmMat n) :
    bkmSymp ρ ξ η =
      bregmanDarbouxSymp (realMatrixTraceCLM n)
        (ξ.1.1, resolventInvL ρ ξ.2.1) (η.1.1, resolventInvL ρ η.2.1) := by
  unfold bkmSymp bkmMetricResolvent bregmanDarbouxSymp
  rw [ξ.1.2.eq, η.1.2.eq]
  rfl

theorem dikin_symp_from_trace_log_hessian [NeZero n] {X : SPD n} (hball : ‖X.mat - 1‖ < 1)
    (ξ η : SymmMat n × SymmMat n) :
    dikinSymp X ξ η =
      fderiv ℝ (fderiv ℝ (fun M : Matrix (Fin n) (Fin n) ℝ =>
        Matrix.trace (NormedSpace.log M))) X.mat η.1.1 ξ.2.1 -
      fderiv ℝ (fderiv ℝ (fun M : Matrix (Fin n) (Fin n) ℝ =>
        Matrix.trace (NormedSpace.log M))) X.mat ξ.1.1 η.2.1 := by
  rw [dikin_symp_eq_bkm_para_symp]
  exact (bkmParaSymp_from_traceLogHessian (realMatrixTraceCLM n)
    (fun a b => Matrix.trace_mul_comm a b) hball (ξ.1.1, ξ.2.1) (η.1.1, η.2.1)).1

/-- **Flat Kähler / Para-Kähler / Darboux Triad Identities** on `SymmMat n × SymmMat n`. -/
theorem cone_kahler_para_kahler_triad (ξ η : SymmMat n × SymmMat n) :
    coneDarbouxSymp ξ η = -coneDarbouxSymp η ξ ∧
    coneKahlerMetric (coneKahlerJ n ξ) η = coneDarbouxSymp ξ η ∧
    coneParaMetric (coneParaK n ξ) η = coneDarbouxSymp ξ η ∧
    coneParaMetric (coneParaK n ξ) η + coneParaMetric ξ (coneParaK n η) = 0 ∧
    coneKahlerMetric (coneKahlerJ n ξ) (coneKahlerJ n η) = coneKahlerMetric ξ η ∧
    coneDarbouxSymp (coneKahlerJ n ξ) (coneKahlerJ n η) = coneDarbouxSymp ξ η ∧
    coneDarbouxSymp (coneParaK n ξ) (coneParaK n η) = -coneDarbouxSymp ξ η := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold coneDarbouxSymp
    rw [← Matrix.trace_neg]
    congr 1
    abel
  · unfold coneKahlerMetric coneDarbouxSymp
    simp only [cone_kahler_j_apply, symm_mat_coe_neg, Matrix.neg_mul, Matrix.trace_add,
      Matrix.trace_neg, Matrix.trace_sub, Matrix.trace_mul_comm ξ.2.1 η.1.1]
    abel
  · unfold coneParaMetric coneDarbouxSymp
    simp only [cone_para_k_apply, symm_mat_coe_neg, Matrix.mul_neg, Matrix.trace_add,
      Matrix.trace_neg, Matrix.trace_sub]
    abel
  · unfold coneParaMetric
    simp only [cone_para_k_apply, symm_mat_coe_neg, Matrix.mul_neg, Matrix.trace_add,
      Matrix.trace_neg]
    abel
  · unfold coneKahlerMetric
    simp only [cone_kahler_j_apply, symm_mat_coe_neg, Matrix.neg_mul, Matrix.mul_neg,
      neg_neg, Matrix.trace_add]
    rw [add_comm]
  · unfold coneDarbouxSymp
    simp only [cone_kahler_j_apply, symm_mat_coe_neg, Matrix.neg_mul,
      Matrix.trace_sub, Matrix.trace_neg, Matrix.trace_mul_comm ξ.2.1 η.1.1,
      Matrix.trace_mul_comm η.2.1 ξ.1.1]
    abel
  · unfold coneDarbouxSymp
    simp only [cone_para_k_apply, symm_mat_coe_neg, Matrix.mul_neg, Matrix.trace_sub,
      Matrix.trace_neg]
    abel

/-- **Dikin-Weighted Kähler / Para-Kähler / Symplectic Triad Identities** at every `X : SPD n`. -/
theorem dikin_kahler_para_kahler_triad (X : SPD n) (ξ η : SymmMat n × SymmMat n) :
    dikinSymp X ξ η = -dikinSymp X η ξ ∧
    dikinKahlerMetric X (coneKahlerJ n ξ) η = dikinSymp X ξ η ∧
    dikinParaMetric X (coneParaK n ξ) η = dikinSymp X ξ η ∧
    dikinParaMetric X (coneParaK n ξ) η + dikinParaMetric X ξ (coneParaK n η) = 0 ∧
    dikinKahlerMetric X (coneKahlerJ n ξ) (coneKahlerJ n η) = dikinKahlerMetric X ξ η ∧
    dikinSymp X (coneKahlerJ n ξ) (coneKahlerJ n η) = dikinSymp X ξ η ∧
    dikinSymp X (coneParaK n ξ) (coneParaK n η) = -dikinSymp X ξ η := by
  have hneg_L (A B : Matrix (Fin n) (Fin n) ℝ) :
      dikinMetric X (-A) B = -dikinMetric X A B := by
    simp [dikinMetric]
  have hneg_R (A B : Matrix (Fin n) (Fin n) ℝ) :
      dikinMetric X A (-B) = -dikinMetric X A B := by
    simp [dikinMetric]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold dikinSymp; abel
  · unfold dikinKahlerMetric dikinSymp
    simp only [cone_kahler_j_apply, symm_mat_coe_neg, hneg_L,
      dikin_metric_symm X ξ.2.1 η.1.1]
    abel
  · unfold dikinParaMetric dikinSymp
    simp only [cone_para_k_apply, symm_mat_coe_neg, hneg_R]
    abel
  · unfold dikinParaMetric
    simp only [cone_para_k_apply, symm_mat_coe_neg, hneg_R]
    abel
  · unfold dikinKahlerMetric
    simp only [cone_kahler_j_apply, symm_mat_coe_neg, hneg_L, hneg_R, neg_neg]
    abel
  · unfold dikinSymp
    simp only [cone_kahler_j_apply, symm_mat_coe_neg, hneg_L,
      dikin_metric_symm X ξ.2.1 η.1.1, dikin_metric_symm X η.2.1 ξ.1.1]
    abel
  · unfold dikinSymp
    simp only [cone_para_k_apply, symm_mat_coe_neg, hneg_R]
    abel

/-- **Full-Cone BKM Kähler / Para-Kähler / Symplectic Triad Identities** at every `ρ.PosDef`. -/
theorem bkm_kahler_para_kahler_triad {ρ : Matrix (Fin n) (Fin n) ℝ} (hρ : ρ.PosDef)
    (ξ η : SymmMat n × SymmMat n) :
    bkmSymp ρ ξ η = -bkmSymp ρ η ξ ∧
    bkmKahlerMetric ρ (coneKahlerJ n ξ) η = bkmSymp ρ ξ η ∧
    bkmParaMetricDoubled ρ (coneParaK n ξ) η = bkmSymp ρ ξ η ∧
    bkmParaMetricDoubled ρ (coneParaK n ξ) η + bkmParaMetricDoubled ρ ξ (coneParaK n η) = 0 ∧
    bkmKahlerMetric ρ (coneKahlerJ n ξ) (coneKahlerJ n η) = bkmKahlerMetric ρ ξ η ∧
    bkmSymp ρ (coneKahlerJ n ξ) (coneKahlerJ n η) = bkmSymp ρ ξ η ∧
    bkmSymp ρ (coneParaK n ξ) (coneParaK n η) = -bkmSymp ρ ξ η := by
  have hneg_L (A B : Matrix (Fin n) (Fin n) ℝ) :
      bkmMetricResolvent ρ (-A) B = -bkmMetricResolvent ρ A B := by
    simp [bkmMetricResolvent]
  have hneg_R (A B : Matrix (Fin n) (Fin n) ℝ) :
      bkmMetricResolvent ρ A (-B) = -bkmMetricResolvent ρ A B := by
    have h1 := bkm_metric_resolvent_symm hρ A (-B)
    have h2 := bkm_metric_resolvent_symm hρ A B
    rw [h1, hneg_L, ← h2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold bkmSymp; abel
  · unfold bkmKahlerMetric bkmSymp
    simp only [cone_kahler_j_apply, symm_mat_coe_neg, hneg_L,
      bkm_metric_resolvent_symm hρ ξ.2.1 η.1.1]
    abel
  · unfold bkmParaMetricDoubled bkmSymp
    simp only [cone_para_k_apply, symm_mat_coe_neg, hneg_R]
    abel
  · unfold bkmParaMetricDoubled
    simp only [cone_para_k_apply, symm_mat_coe_neg, hneg_R]
    abel
  · unfold bkmKahlerMetric
    simp only [cone_kahler_j_apply, symm_mat_coe_neg, hneg_L, hneg_R, neg_neg]
    abel
  · unfold bkmSymp
    simp only [cone_kahler_j_apply, symm_mat_coe_neg, hneg_L,
      bkm_metric_resolvent_symm hρ ξ.2.1 η.1.1, bkm_metric_resolvent_symm hρ η.2.1 ξ.1.1]
    abel
  · unfold bkmSymp
    simp only [cone_para_k_apply, symm_mat_coe_neg, hneg_R]
    abel

/-- Nondegeneracy of `coneDarbouxSymp`: `∀ η, ω(ξ, η) = 0 ↔ ξ = 0`. -/
theorem cone_darboux_symp_nondegenerate (ξ : SymmMat n × SymmMat n) :
    (∀ η : SymmMat n × SymmMat n, coneDarbouxSymp ξ η = 0) ↔ ξ = 0 := by
  constructor
  · intro h
    have hJ := h (coneKahlerJ n ξ)
    have h1 := (cone_kahler_para_kahler_triad ξ (coneKahlerJ n ξ)).2.1
    rw [hJ] at h1
    have hsq : coneKahlerMetric (coneKahlerJ n ξ) (coneKahlerJ n ξ) = coneKahlerMetric ξ ξ :=
      (cone_kahler_para_kahler_triad ξ ξ).2.2.2.2.1
    rw [hsq] at h1
    have htr1 : 0 ≤ SymmMat.traceInner ξ.1 ξ.1 := SymmMat.trace_inner_self_nonneg ξ.1
    have htr2 : 0 ≤ SymmMat.traceInner ξ.2 ξ.2 := SymmMat.trace_inner_self_nonneg ξ.2
    have hsum : SymmMat.traceInner ξ.1 ξ.1 + SymmMat.traceInner ξ.2 ξ.2 = 0 := by
      change Matrix.trace (ξ.1.1 * ξ.1.1) + Matrix.trace (ξ.2.1 * ξ.2.1) = 0
      rw [← Matrix.trace_add]
      exact h1
    have hboth := (add_eq_zero_iff_of_nonneg htr1 htr2).mp hsum
    have hx1 : ξ.1 = 0 := (SymmMat.trace_inner_self_eq_zero_iff ξ.1).mp hboth.1
    have hx2 : ξ.2 = 0 := (SymmMat.trace_inner_self_eq_zero_iff ξ.2).mp hboth.2
    exact Prod.ext hx1 hx2
  · rintro rfl η
    simp [coneDarbouxSymp, symm_mat_coe_zero]

/-- Nondegeneracy of `dikinSymp` at every `X : SPD n`. -/
theorem dikin_symp_nondegenerate (X : SPD n) (ξ : SymmMat n × SymmMat n) :
    (∀ η : SymmMat n × SymmMat n, dikinSymp X ξ η = 0) ↔ ξ = 0 := by
  constructor
  · intro h
    have hJ := h (coneKahlerJ n ξ)
    have h1 := (dikin_kahler_para_kahler_triad X ξ (coneKahlerJ n ξ)).2.1
    have hsq := (dikin_kahler_para_kahler_triad X ξ ξ).2.2.2.2.1
    rw [hJ] at h1
    rw [hsq] at h1
    have h1n : 0 ≤ dikinMetric X ξ.1.1 ξ.1.1 := dikin_metric_nonneg X ξ.1
    have h2n : 0 ≤ dikinMetric X ξ.2.1 ξ.2.1 := dikin_metric_nonneg X ξ.2
    have hsum : dikinMetric X ξ.1.1 ξ.1.1 + dikinMetric X ξ.2.1 ξ.2.1 = 0 := h1
    have hboth := (add_eq_zero_iff_of_nonneg h1n h2n).mp hsum
    have hx1 : ξ.1 = 0 := (dikin_metric_eq_zero_iff X ξ.1).mp hboth.1
    have hx2 : ξ.2 = 0 := (dikin_metric_eq_zero_iff X ξ.2).mp hboth.2
    exact Prod.ext hx1 hx2
  · rintro rfl η
    simp [dikinSymp, dikinMetric, symm_mat_coe_zero]

/-- Nondegeneracy of `bkmSymp` at every `ρ.PosDef`. -/
theorem bkm_symp_nondegenerate {ρ : Matrix (Fin n) (Fin n) ℝ} (hρ : ρ.PosDef)
    (ξ : SymmMat n × SymmMat n) :
    (∀ η : SymmMat n × SymmMat n, bkmSymp ρ ξ η = 0) ↔ ξ = 0 := by
  constructor
  · intro h
    have hJ := h (coneKahlerJ n ξ)
    have h1 := (bkm_kahler_para_kahler_triad hρ ξ (coneKahlerJ n ξ)).2.1
    have hsq := (bkm_kahler_para_kahler_triad hρ ξ ξ).2.2.2.2.1
    rw [hJ] at h1
    rw [hsq] at h1
    have h1n : 0 ≤ bkmMetricResolvent ρ ξ.1.1 ξ.1.1 := bkm_metric_resolvent_nonneg hρ ξ.1.1
    have h2n : 0 ≤ bkmMetricResolvent ρ ξ.2.1 ξ.2.1 := bkm_metric_resolvent_nonneg hρ ξ.2.1
    have hsum : bkmMetricResolvent ρ ξ.1.1 ξ.1.1 + bkmMetricResolvent ρ ξ.2.1 ξ.2.1 = 0 := h1
    have hx1 : ξ.1 = 0 := SymmMat.ext ((bkm_metric_resolvent_eq_zero_iff hρ ξ.1.1).mp (by linarith))
    have hx2 : ξ.2 = 0 := SymmMat.ext ((bkm_metric_resolvent_eq_zero_iff hρ ξ.2.1).mp (by linarith))
    exact Prod.ext hx1 hx2
  · rintro rfl η
    simp [bkmSymp, bkmMetricResolvent, resolventInvL, symm_mat_coe_zero]

/-- Kirillov–Kostant–Souriau (KKS) coadjoint symplectic 2-form at momentum `M`:
`ω_M^{KKS}(A, B) = Tr(M [A, B])`. -/
def kksCoadjointForm (M A B : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Matrix.trace (M * (A * B - B * A))

theorem kks_coadjoint_form_skew (M A B : Matrix (Fin n) (Fin n) ℝ) :
    kksCoadjointForm M A B = -kksCoadjointForm M B A := by
  unfold kksCoadjointForm
  rw [← Matrix.trace_neg]
  congr 1
  noncomm_ring

theorem kks_coadjoint_form_cocycle (M A B C : Matrix (Fin n) (Fin n) ℝ) :
    kksCoadjointForm M (A * B - B * A) C +
      kksCoadjointForm M (B * C - C * B) A +
      kksCoadjointForm M (C * A - A * C) B = 0 := by
  unfold kksCoadjointForm
  rw [← Matrix.trace_add, ← Matrix.trace_add]
  have hjac :
      M * ((A * B - B * A) * C - C * (A * B - B * A)) +
        M * ((B * C - C * B) * A - A * (B * C - C * B)) +
        M * ((C * A - A * C) * B - B * (C * A - A * C)) = 0 := by
    noncomm_ring
  rw [hjac, Matrix.trace_zero]

/-- Real Tomita–Takesaki modular operator `Δ_ρ(A) = ρ A ρ⁻¹`. -/
def tomitaDeltaReal (ρ : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  ContinuousLinearMap.mulLeftRight ℝ (Matrix (Fin n) (Fin n) ℝ) ρ ρ⁻¹

/-- Real Tomita–Takesaki modular conjugation `J_TT(A) = Aᵀ`. -/
def tomitaJReal (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.transpose
      map_add' := Matrix.transpose_add
      map_smul' := fun r A => Matrix.transpose_smul r A }

/-- Real Tomita–Takesaki modular flow `σ_{-it}^ρ(A) = ρ^t A ρ^{-t}` on `ρ.PosDef`. -/
def modularFlowReal (ρ : Matrix (Fin n) (Fin n) ℝ) (t : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  CFC.rpow ρ t * A * CFC.rpow ρ (-t)

/-- Complex Tomita–Takesaki modular operator `Δ_ρ(A) = ρ A ρ⁻¹`. -/
def tomitaDeltaComplex (ρ : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ →L[ℂ] Matrix (Fin n) (Fin n) ℂ :=
  ContinuousLinearMap.mulLeftRight ℂ (Matrix (Fin n) (Fin n) ℂ) ρ ρ⁻¹

/-- Complex Tomita–Takesaki modular conjugation `J_TT(A) = Aᴴ` (conjugate-linear). -/
def tomitaJComplex (A : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Aᴴ

/-- Complex Tomita–Takesaki unitary modular automorphism group
`σ_t^ρ(A) = exp(i t log ρ) A exp(-i t log ρ)`. -/
def modularAutomorphismComplex (ρ : Matrix (Fin n) (Fin n) ℂ) (t : ℝ)
    (A : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  NormedSpace.exp ((Complex.I * (t : ℂ)) • CFC.log ρ) * A *
    NormedSpace.exp (-(Complex.I * (t : ℂ)) • CFC.log ρ)

@[simp]
lemma tomita_delta_real_apply (ρ A : Matrix (Fin n) (Fin n) ℝ) :
    tomitaDeltaReal ρ A = ρ * A * ρ⁻¹ := rfl

@[simp]
lemma tomita_j_real_apply (A : Matrix (Fin n) (Fin n) ℝ) :
    tomitaJReal n A = Aᵀ := rfl

@[simp]
lemma tomita_delta_complex_apply (ρ A : Matrix (Fin n) (Fin n) ℂ) :
    tomitaDeltaComplex ρ A = ρ * A * ρ⁻¹ := rfl

@[simp]
lemma tomita_j_complex_apply (A : Matrix (Fin n) (Fin n) ℂ) :
    tomitaJComplex A = Aᴴ := rfl

/-- Tomita–Takesaki modular conjugation involutivity `J_TT² = id` (real and complex),
anti-linearity, and Hilbert–Schmidt anti-unitarity / orthogonality. -/
theorem tomita_j_involutive_and_antiunitary :
    (∀ A : Matrix (Fin n) (Fin n) ℝ, tomitaJReal n (tomitaJReal n A) = A) ∧
    (∀ A : Matrix (Fin n) (Fin n) ℂ, tomitaJComplex (tomitaJComplex A) = A) ∧
    (∀ (c : ℂ) (A B : Matrix (Fin n) (Fin n) ℂ),
      tomitaJComplex (c • A + B) = starRingEnd ℂ c • tomitaJComplex A + tomitaJComplex B) ∧
    (∀ A B : Matrix (Fin n) (Fin n) ℂ,
      Matrix.trace ((tomitaJComplex A)ᴴ * tomitaJComplex B) =
        starRingEnd ℂ (Matrix.trace (Aᴴ * B))) ∧
    (∀ A B : Matrix (Fin n) (Fin n) ℝ,
      Matrix.trace ((tomitaJReal n A)ᵀ * tomitaJReal n B) = Matrix.trace (Aᵀ * B)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro A; simp [Matrix.transpose_transpose]
  · intro A; simp [Matrix.conjTranspose_conjTranspose]
  · intro c A B
    ext i j
    simp only [tomita_j_complex_apply, Matrix.conjTranspose_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, starRingEnd_apply, star_add, star_mul]
    ring
  · intro A B
    simp only [tomitaJComplex, Matrix.conjTranspose_conjTranspose]
    calc
      Matrix.trace (A * Bᴴ)
          = Matrix.trace (Bᴴ * A) := Matrix.trace_mul_comm A Bᴴ
      _ = Matrix.trace ((Aᴴ * B)ᴴ) := by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      _ = starRingEnd ℂ (Matrix.trace (Aᴴ * B)) := Matrix.trace_conjTranspose _
  · intro A B
    simp only [tomitaJReal]
    calc
      Matrix.trace (A * Bᵀ)
          = Matrix.trace (Bᵀ * A) := Matrix.trace_mul_comm A Bᵀ
      _ = Matrix.trace ((Aᵀ * B)ᵀ) := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      _ = Matrix.trace (Aᵀ * B) := Matrix.trace_transpose _

/-- Tomita–Takesaki fundamental intertwining `J_TT Δ_ρ J_TT = Δ_ρ⁻¹ = Δ_{ρ⁻¹}`
and Hilbert–Schmidt self-adjointness / positivity of `Δ_ρ` for `IsStrictlyPositive ρ`. -/
theorem tomita_delta_intertwining_and_self_adjoint {ρ : Matrix (Fin n) (Fin n) ℂ}
    (hρ : IsStrictlyPositive ρ) (A B : Matrix (Fin n) (Fin n) ℂ) :
    tomitaJComplex (tomitaDeltaComplex ρ (tomitaJComplex A)) = tomitaDeltaComplex ρ⁻¹ A ∧
    Matrix.trace (Aᴴ * tomitaDeltaComplex ρ B) =
      Matrix.trace ((tomitaDeltaComplex ρ A)ᴴ * B) ∧
    0 ≤ (Matrix.trace (Aᴴ * tomitaDeltaComplex ρ A)).re := by
  have hρpos : ρ.PosDef := Matrix.isStrictlyPositive_iff_posDef.mp hρ
  have hρH : ρᴴ = ρ := hρpos.isHermitian.eq
  have hρinvH : ρ⁻¹ᴴ = ρ⁻¹ := hρpos.inv.isHermitian.eq
  have hρdet : IsUnit ρ.det := (Matrix.isUnit_iff_isUnit_det ρ).mp hρ.isUnit
  have hρinv_inv : (ρ⁻¹)⁻¹ = ρ := by
    have : Invertible ρ := Matrix.invertibleOfIsUnitDet ρ hρdet
    exact Matrix.inv_inv_of_invertible ρ
  refine ⟨?_, ?_, ?_⟩
  · simp only [tomitaJComplex, tomita_delta_complex_apply, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hρH, hρinvH, hρinv_inv, mul_assoc]
  · rw [tomita_delta_complex_apply, tomita_delta_complex_apply]
    simp only [Matrix.conjTranspose_mul, hρH, hρinvH]
    rw [← mul_assoc Aᴴ (ρ * B) ρ⁻¹, Matrix.trace_mul_comm (Aᴴ * (ρ * B)) ρ⁻¹]
    simp only [mul_assoc]
  · let S : Matrix (Fin n) (Fin n) ℂ := CFC.sqrt ρ
    let Sinv : Matrix (Fin n) (Fin n) ℂ := S⁻¹
    have hSH : Sᴴ = S := (CFC.sqrt_nonneg ρ).posSemidef.isHermitian.eq
    have hSinvH : Sinvᴴ = Sinv := by
      dsimp only [Sinv]
      rw [Matrix.conjTranspose_nonsing_inv, hSH]
    have hSsq : S * S = ρ := CFC.sqrt_mul_sqrt_self ρ hρpos.posSemidef.nonneg
    have hSunit : IsUnit S := (CFC.isUnit_sqrt_iff ρ hρpos.posSemidef.nonneg).2 hρ.isUnit
    have hSdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hSunit
    have hSinv_sq : Sinv * Sinv = ρ⁻¹ := by
      have hR : ρ * (Sinv * Sinv) = 1 := by
        rw [← hSsq]
        calc
          (S * S) * (Sinv * Sinv) = S * (S * Sinv) * Sinv := by simp only [mul_assoc]
          _ = 1 := by
                rw [Matrix.mul_nonsing_inv S hSdet, mul_one, Matrix.mul_nonsing_inv S hSdet]
      calc
        Sinv * Sinv = 1 * (Sinv * Sinv) := (one_mul _).symm
        _ = (ρ⁻¹ * ρ) * (Sinv * Sinv) := by rw [Matrix.nonsing_inv_mul ρ hρdet]
        _ = ρ⁻¹ * (ρ * (Sinv * Sinv)) := by simp only [mul_assoc]
        _ = ρ⁻¹ := by rw [hR, mul_one]
    have htr : Matrix.trace (Aᴴ * tomitaDeltaComplex ρ A) =
        Matrix.trace ((S * A * Sinv)ᴴ * (S * A * Sinv)) := by
      rw [tomita_delta_complex_apply, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        hSH, hSinvH, ← hSinv_sq, ← hSsq, ← mul_assoc (Aᴴ) (S * S * A) (Sinv * Sinv),
        ← mul_assoc (Aᴴ * (S * S * A)) Sinv Sinv, Matrix.trace_mul_comm]
      simp only [mul_assoc]
    rw [htr]
    exact (Matrix.posSemidef_conjTranspose_mul_self (S * A * Sinv)).trace_nonneg.1

/-- Real modular flow group laws (`σ_0 = id`, `σ_1 = Δ_ρ`, `σ_{s+t} = σ_s ∘ σ_t`,
`σ_t(A * B) = σ_t(A) * σ_t(B)`). -/
theorem modular_flow_real_group_laws {ρ : Matrix (Fin n) (Fin n) ℝ} (hρ : ρ.PosDef)
    (s t : ℝ) (A B : Matrix (Fin n) (Fin n) ℝ) :
    modularFlowReal ρ 0 A = A ∧
    modularFlowReal ρ 1 A = tomitaDeltaReal ρ A ∧
    modularFlowReal ρ (s + t) A = modularFlowReal ρ s (modularFlowReal ρ t A) ∧
    modularFlowReal ρ t (A * B) = modularFlowReal ρ t A * modularFlowReal ρ t B := by
  have hunit : IsUnit ρ := hρ.isUnit
  have h0 : CFC.rpow ρ 0 = 1 := CFC.rpow_zero ρ
  have h1 : CFC.rpow ρ 1 = ρ := CFC.rpow_one ρ
  have hmul (u v : ℝ) : CFC.rpow ρ u * CFC.rpow ρ v = CFC.rpow ρ (u + v) :=
    (CFC.rpow_add hunit (x := u) (y := v)).symm
  have hm1 : CFC.rpow ρ (-1) = ρ⁻¹ := by
    have hρdet : IsUnit ρ.det := (Matrix.isUnit_iff_isUnit_det ρ).mp hunit
    have hL : CFC.rpow ρ (-1) * ρ = 1 := by
      calc
        CFC.rpow ρ (-1) * ρ = CFC.rpow ρ (-1) * CFC.rpow ρ 1 := by rw [h1]
        _ = CFC.rpow ρ (-1 + 1) := hmul (-1) 1
        _ = CFC.rpow ρ 0 := by norm_num
        _ = 1 := h0
    calc
      CFC.rpow ρ (-1) = CFC.rpow ρ (-1) * (ρ * ρ⁻¹) := by
            rw [Matrix.mul_nonsing_inv ρ hρdet, mul_one]
      _ = (CFC.rpow ρ (-1) * ρ) * ρ⁻¹ := by simp only [mul_assoc]
      _ = ρ⁻¹ := by rw [hL, one_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold modularFlowReal
    rw [neg_zero, h0, one_mul, mul_one]
  · unfold modularFlowReal
    rw [h1, hm1, tomita_delta_real_apply]
  · unfold modularFlowReal
    rw [← hmul s t, show -(s + t) = -t + -s by rw [neg_add, add_comm], ← hmul (-t) (-s)]
    simp only [mul_assoc]
  · unfold modularFlowReal
    have hid : CFC.rpow ρ (-t) * CFC.rpow ρ t = 1 := by
      rw [hmul (-t) t, neg_add_cancel, h0]
    calc
      CFC.rpow ρ t * (A * B) * CFC.rpow ρ (-t)
          = CFC.rpow ρ t * A * (CFC.rpow ρ (-t) * CFC.rpow ρ t) * B * CFC.rpow ρ (-t) := by
            rw [hid, mul_one]; simp only [mul_assoc]
      _ = (CFC.rpow ρ t * A * CFC.rpow ρ (-t)) * (CFC.rpow ρ t * B * CFC.rpow ρ (-t)) := by
            simp only [mul_assoc]

/-- Complex unitary modular automorphism group laws (`σ_0 = id`, `σ_{s+t} = σ_s ∘ σ_t`,
`*`-homomorphism, and KMS trace invariance `Tr(ρ σ_t(A)) = Tr(ρ A)`). -/
theorem modular_automorphism_complex_laws {ρ : Matrix (Fin n) (Fin n) ℂ}
    (hρ : IsStrictlyPositive ρ) (s t : ℝ) (A B : Matrix (Fin n) (Fin n) ℂ) :
    modularAutomorphismComplex ρ 0 A = A ∧
    modularAutomorphismComplex ρ (s + t) A =
      modularAutomorphismComplex ρ s (modularAutomorphismComplex ρ t A) ∧
    modularAutomorphismComplex ρ t (A * B) =
      modularAutomorphismComplex ρ t A * modularAutomorphismComplex ρ t B ∧
    modularAutomorphismComplex ρ t Aᴴ = (modularAutomorphismComplex ρ t A)ᴴ ∧
    Matrix.trace (ρ * modularAutomorphismComplex ρ t A) = Matrix.trace (ρ * A) := by
  let +nondep : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℂ) :=
    NormedAlgebra.restrictScalars ℚ ℂ (Matrix (Fin n) (Fin n) ℂ)
  have hlog_sa : star (CFC.log ρ) = CFC.log ρ := IsSelfAdjoint.log
  have hcomm_smul (a b : ℂ) : Commute (a • CFC.log ρ) (b • CFC.log ρ) :=
    ((Commute.refl (CFC.log ρ)).smul_left a).smul_right b
  have hexp_add (a b : ℂ) :
      NormedSpace.exp (a • CFC.log ρ) * NormedSpace.exp (b • CFC.log ρ) =
        NormedSpace.exp ((a + b) • CFC.log ρ) := by
    rw [← NormedSpace.exp_add_of_commute (hcomm_smul a b), ← add_smul]
  have hexp_neg (a : ℂ) :
      NormedSpace.exp (-a • CFC.log ρ) * NormedSpace.exp (a • CFC.log ρ) = 1 := by
    rw [hexp_add (-a) a, neg_add_cancel, zero_smul, NormedSpace.exp_zero]
  have hstar_exp (r : ℝ) :
      (NormedSpace.exp ((Complex.I * (r : ℂ)) • CFC.log ρ))ᴴ =
        NormedSpace.exp (-(Complex.I * (r : ℂ)) • CFC.log ρ) := by
    rw [← Matrix.star_eq_conjTranspose, NormedSpace.star_exp, star_smul, hlog_sa]
    congr 1
    simp [mul_comm]
  have hstar_exp_neg (r : ℝ) :
      (NormedSpace.exp (-(Complex.I * (r : ℂ)) • CFC.log ρ))ᴴ =
        NormedSpace.exp ((Complex.I * (r : ℂ)) • CFC.log ρ) := by
    rw [← hstar_exp r, Matrix.conjTranspose_conjTranspose]
  have hρ_eq : ρ = NormedSpace.exp (CFC.log ρ) := (CFC.exp_log ρ hρ).symm
  have hcomm_ρ (a : ℂ) : Commute ρ (NormedSpace.exp (a • CFC.log ρ)) := by
    nth_rw 1 [hρ_eq]
    have hc : Commute (CFC.log ρ) (a • CFC.log ρ) :=
      (Commute.refl (CFC.log ρ)).smul_right a
    exact (hc.exp_left).exp_right
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold modularAutomorphismComplex
    simp
  · unfold modularAutomorphismComplex
    have hadd : (Complex.I * ((s + t : ℝ) : ℂ)) =
        Complex.I * (s : ℂ) + Complex.I * (t : ℂ) := by push_cast; ring
    have hneg_add : -(Complex.I * (s : ℂ) + Complex.I * (t : ℂ)) =
        -(Complex.I * (t : ℂ)) + -(Complex.I * (s : ℂ)) := by ring
    rw [hadd, hneg_add, ← hexp_add, ← hexp_add]
    simp only [mul_assoc]
  · unfold modularAutomorphismComplex
    have hid : NormedSpace.exp (-(Complex.I * (t : ℂ)) • CFC.log ρ) *
        NormedSpace.exp ((Complex.I * (t : ℂ)) • CFC.log ρ) = 1 := by
      simpa [neg_smul] using hexp_neg (Complex.I * (t : ℂ))
    calc
      NormedSpace.exp ((Complex.I * (t : ℂ)) • CFC.log ρ) * (A * B) *
          NormedSpace.exp (-(Complex.I * (t : ℂ)) • CFC.log ρ)
          = NormedSpace.exp ((Complex.I * (t : ℂ)) • CFC.log ρ) * A *
              (NormedSpace.exp (-(Complex.I * (t : ℂ)) • CFC.log ρ) *
              NormedSpace.exp ((Complex.I * (t : ℂ)) • CFC.log ρ)) * B *
              NormedSpace.exp (-(Complex.I * (t : ℂ)) • CFC.log ρ) := by
            rw [hid, mul_one]; simp only [mul_assoc]
      _ = (NormedSpace.exp ((Complex.I * (t : ℂ)) • CFC.log ρ) * A *
              NormedSpace.exp (-(Complex.I * (t : ℂ)) • CFC.log ρ)) *
            (NormedSpace.exp ((Complex.I * (t : ℂ)) • CFC.log ρ) * B *
              NormedSpace.exp (-(Complex.I * (t : ℂ)) • CFC.log ρ)) := by
            simp only [mul_assoc]
  · unfold modularAutomorphismComplex
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hstar_exp t, hstar_exp_neg t,
      mul_assoc]
  · unfold modularAutomorphismComplex
    have hid : NormedSpace.exp (-(Complex.I * (t : ℂ)) • CFC.log ρ) *
        NormedSpace.exp ((Complex.I * (t : ℂ)) • CFC.log ρ) = 1 := by
      simpa [neg_smul] using hexp_neg (Complex.I * (t : ℂ))
    calc
      Matrix.trace (ρ * (NormedSpace.exp ((Complex.I * (t : ℂ)) • CFC.log ρ) * A *
          NormedSpace.exp (-(Complex.I * (t : ℂ)) • CFC.log ρ)))
          = Matrix.trace ((ρ * NormedSpace.exp ((Complex.I * (t : ℂ)) • CFC.log ρ) * A) *
              NormedSpace.exp (-(Complex.I * (t : ℂ)) • CFC.log ρ)) := by
            simp only [mul_assoc]
      _ = Matrix.trace (NormedSpace.exp (-(Complex.I * (t : ℂ)) • CFC.log ρ) *
              (ρ * NormedSpace.exp ((Complex.I * (t : ℂ)) • CFC.log ρ) * A)) :=
            Matrix.trace_mul_comm _ _
      _ = Matrix.trace (NormedSpace.exp (-(Complex.I * (t : ℂ)) • CFC.log ρ) *
              (NormedSpace.exp ((Complex.I * (t : ℂ)) • CFC.log ρ) * ρ * A)) := by
            rw [(hcomm_ρ (Complex.I * (t : ℂ))).eq]
      _ = Matrix.trace ((NormedSpace.exp (-(Complex.I * (t : ℂ)) • CFC.log ρ) *
              NormedSpace.exp ((Complex.I * (t : ℂ)) • CFC.log ρ)) * ρ * A) := by
            simp only [mul_assoc]
      _ = Matrix.trace (ρ * A) := by rw [hid, one_mul]

/-- **Exact Commutation of `Δ_ρ` and `J_TT` with `ℒ_ρ⁻¹` and `ℒ_ρ` (Real Cone)**:
For all `ρ.PosDef`, both `tomitaDeltaReal ρ` and `tomitaJReal n` commute with
`resolventInvL ρ` and `kuboMoriL ρ`, and `modularFlowReal ρ t` commutes with `resolventInvL ρ`. -/
theorem tomita_commutes_with_resolvent_and_kubo_mori_real
    {ρ : Matrix (Fin n) (Fin n) ℝ} (hρ : ρ.PosDef) (V : Matrix (Fin n) (Fin n) ℝ) :
    tomitaDeltaReal ρ (resolventInvL ρ V) = resolventInvL ρ (tomitaDeltaReal ρ V) ∧
    tomitaDeltaReal ρ (kuboMoriL ρ V) = kuboMoriL ρ (tomitaDeltaReal ρ V) ∧
    tomitaJReal n (resolventInvL ρ V) = resolventInvL ρ (tomitaJReal n V) ∧
    tomitaJReal n (kuboMoriL ρ V) = kuboMoriL ρ (tomitaJReal n V) := by
  have hρdet : IsUnit ρ.det := isUnit_iff_ne_zero.mpr hρ.det_pos.ne'
  have hint_res := integrable_on_resolvent_inv_integrand hρ V
  have hcomm_res (s : ℝ) (hs : 0 ≤ s) :
      Commute ρ ((ρ + s • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹) := by
    have h1 : Commute (ρ + s • (1 : Matrix (Fin n) (Fin n) ℝ)) ρ :=
      (Commute.refl ρ).add_left ((Commute.one_left ρ).smul_left s)
    exact (commute_inv_of_commute_mat (pos_def_add_smul_one_real hρ hs).isUnit h1).symm
  have hcomm_res_inv (s : ℝ) (hs : 0 ≤ s) :
      Commute ρ⁻¹ ((ρ + s • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹) :=
    commute_inv_of_commute_mat hρ.isUnit (hcomm_res s hs)
  have hcont_kubo : Continuous fun u : ℝ => CFC.rpow ρ u * V * CFC.rpow ρ (1 - u) := by
    let U : Matrix (Fin n) (Fin n) ℝ := hρ.isHermitian.eigenvectorUnitary
    have hc1 : Continuous fun u : ℝ => CFC.rpow ρ u := by
      have heq : (fun u : ℝ => CFC.rpow ρ u) =
          fun u : ℝ => U * Matrix.diagonal (fun i => hρ.isHermitian.eigenvalues i ^ u) * star U := by
        funext u
        rw [CFC.rpow_eq_pow, CFC.rpow_eq_cfc_real hρ.posSemidef.nonneg,
            hρ.isHermitian.cfc_eq (fun x : ℝ => x ^ u)]
        rfl
      rw [heq]
      have hdiag : Continuous fun u : ℝ =>
          Matrix.diagonal (fun i : Fin n => hρ.isHermitian.eigenvalues i ^ u) := by
        refine continuous_matrix fun i j => ?_
        by_cases hij : i = j
        · subst hij
          simp only [Matrix.diagonal_apply_eq]
          exact Continuous.rpow continuous_const continuous_id fun _ =>
            Or.inl (hρ.eigenvalues_pos i).ne'
        · simp [Matrix.diagonal, hij]; exact continuous_const
      exact (continuous_const.mul hdiag).mul continuous_const
    exact (hc1.mul continuous_const).mul (hc1.comp (continuous_const.sub continuous_id))
  have hcomm_rpow (u : ℝ) : Commute ρ (CFC.rpow ρ u) := by
    have h1 : ρ = CFC.rpow ρ 1 := (CFC.rpow_one ρ).symm
    have ha1 : CFC.rpow ρ 1 * CFC.rpow ρ u = CFC.rpow ρ (1 + u) :=
      (CFC.rpow_add hρ.isUnit (x := 1) (y := u)).symm
    have ha2 : CFC.rpow ρ u * CFC.rpow ρ 1 = CFC.rpow ρ (u + 1) :=
      (CFC.rpow_add hρ.isUnit (x := u) (y := 1)).symm
    change ρ * CFC.rpow ρ u = CFC.rpow ρ u * ρ
    calc
      ρ * CFC.rpow ρ u = CFC.rpow ρ 1 * CFC.rpow ρ u := by nth_rw 1 [h1]
      _ = CFC.rpow ρ (1 + u) := ha1
      _ = CFC.rpow ρ (u + 1) := by rw [add_comm]
      _ = CFC.rpow ρ u * CFC.rpow ρ 1 := ha2.symm
      _ = CFC.rpow ρ u * ρ := by rw [← h1]
  have hcomm_rpow_inv (u : ℝ) : Commute ρ⁻¹ (CFC.rpow ρ u) :=
    commute_inv_of_commute_mat hρ.isUnit (hcomm_rpow u)
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold resolventInvL
    rw [← (tomitaDeltaReal ρ).integral_comp_comm hint_res]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    simp only [tomita_delta_real_apply]
    have hL := (hcomm_res s (le_of_lt hs)).eq
    have hR := (hcomm_res_inv s (le_of_lt hs)).eq
    calc
      ρ * ((ρ + s • 1)⁻¹ * V * (ρ + s • 1)⁻¹) * ρ⁻¹
          = (ρ * (ρ + s • 1)⁻¹) * V * ((ρ + s • 1)⁻¹ * ρ⁻¹) := by simp only [mul_assoc]
      _ = ((ρ + s • 1)⁻¹ * ρ) * V * (ρ⁻¹ * (ρ + s • 1)⁻¹) := by rw [hL, hR]
      _ = (ρ + s • 1)⁻¹ * (ρ * V * ρ⁻¹) * (ρ + s • 1)⁻¹ := by simp only [mul_assoc]
  · unfold kuboMoriL
    rw [← (tomitaDeltaReal ρ).intervalIntegral_comp_comm (hcont_kubo.intervalIntegrable 0 1)]
    refine intervalIntegral.integral_congr fun u _ => ?_
    simp only [tomita_delta_real_apply]
    have hL := (hcomm_rpow u).eq
    have hR := (hcomm_rpow_inv (1 - u)).eq
    calc
      ρ * (CFC.rpow ρ u * V * CFC.rpow ρ (1 - u)) * ρ⁻¹
          = (ρ * CFC.rpow ρ u) * V * (CFC.rpow ρ (1 - u) * ρ⁻¹) := by simp only [mul_assoc]
      _ = (CFC.rpow ρ u * ρ) * V * (ρ⁻¹ * CFC.rpow ρ (1 - u)) := by rw [hL, hR]
      _ = CFC.rpow ρ u * (ρ * V * ρ⁻¹) * CFC.rpow ρ (1 - u) := by simp only [mul_assoc]
  · unfold resolventInvL
    rw [← (tomitaJReal n).integral_comp_comm hint_res]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    simp only [tomita_j_real_apply]
    have hsymm : ((ρ + s • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹)ᵀ =
        (ρ + s • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ := by
      rw [Matrix.transpose_nonsing_inv]
      congr 1
      exact (pos_def_add_smul_one_real hρ (le_of_lt hs)).isHermitian.eq
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hsymm, mul_assoc]
  · unfold kuboMoriL
    rw [← (tomitaJReal n).intervalIntegral_comp_comm (hcont_kubo.intervalIntegrable 0 1)]
    have hsub :
        (∫ u in (0 : ℝ)..1, tomitaJReal n (CFC.rpow ρ u * V * CFC.rpow ρ (1 - u))) =
          ∫ u in (0 : ℝ)..1, CFC.rpow ρ (1 - u) * Vᵀ * CFC.rpow ρ u := by
      refine intervalIntegral.integral_congr fun u _ => ?_
      have hsa (r : ℝ) : (CFC.rpow ρ r)ᵀ = CFC.rpow ρ r :=
        Matrix.isHermitian_iff_isSymm.mp (IsSelfAdjoint.of_nonneg CFC.rpow_nonneg)
      simp only [tomita_j_real_apply, Matrix.transpose_mul, hsa u, hsa (1 - u), mul_assoc]
    rw [hsub]
    simpa only [sub_sub_cancel, sub_self, sub_zero, tomita_j_real_apply] using
      (intervalIntegral.integral_comp_sub_left
        (f := fun u : ℝ => CFC.rpow ρ u * Vᵀ * CFC.rpow ρ (1 - u))
        (a := (0 : ℝ)) (b := 1) 1)

/-- **Exact Commutation of `Δ_ρ` and `J_TT` with `complexResolventInvL` (Complex Cone)**:
For all `IsStrictlyPositive ρ`, both `tomitaDeltaComplex ρ` and `tomitaJComplex` commute with
`complexResolventInvL ρ`. -/
theorem tomita_commutes_with_resolvent_complex {ρ : Matrix (Fin n) (Fin n) ℂ}
    (hρ : IsStrictlyPositive ρ) (V : Matrix (Fin n) (Fin n) ℂ) :
    tomitaDeltaComplex ρ (complexResolventInvL ρ V) =
      complexResolventInvL ρ (tomitaDeltaComplex ρ V) ∧
    tomitaJComplex (complexResolventInvL ρ V) =
      complexResolventInvL ρ (tomitaJComplex V) := by
  have hρpos : ρ.PosDef := Matrix.isStrictlyPositive_iff_posDef.mp hρ
  have hint := integrable_on_complex_resolvent_inv_integrand hρ V
  have hcomm_res (s : ℝ) (hs : 0 ≤ s) :
      Commute ρ ((ρ + (s : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹) := by
    have h1 : Commute (ρ + (s : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) ρ :=
      (Commute.refl ρ).add_left ((Commute.one_left ρ).smul_left (s : ℂ))
    have hdet : IsUnit (ρ + (s : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (complex_pos_def_add_smul_one hρpos hs).isUnit
    have hL : (ρ + (s : ℂ) • 1)⁻¹ * (ρ + (s : ℂ) • 1) = 1 := Matrix.nonsing_inv_mul _ hdet
    have hR : (ρ + (s : ℂ) • 1) * (ρ + (s : ℂ) • 1)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet
    change ρ * (ρ + (s : ℂ) • 1)⁻¹ = (ρ + (s : ℂ) • 1)⁻¹ * ρ
    calc
      ρ * (ρ + (s : ℂ) • 1)⁻¹
          = ((ρ + (s : ℂ) • 1)⁻¹ * (ρ + (s : ℂ) • 1)) * ρ * (ρ + (s : ℂ) • 1)⁻¹ := by
            rw [hL, one_mul]
      _ = (ρ + (s : ℂ) • 1)⁻¹ * ((ρ + (s : ℂ) • 1) * ρ) * (ρ + (s : ℂ) • 1)⁻¹ := by
            simp only [mul_assoc]
      _ = (ρ + (s : ℂ) • 1)⁻¹ * (ρ * (ρ + (s : ℂ) • 1)) * (ρ + (s : ℂ) • 1)⁻¹ := by
            rw [h1.eq]
      _ = (ρ + (s : ℂ) • 1)⁻¹ * ρ * ((ρ + (s : ℂ) • 1) * (ρ + (s : ℂ) • 1)⁻¹) := by
            simp only [mul_assoc]
      _ = (ρ + (s : ℂ) • 1)⁻¹ * ρ := by rw [hR, mul_one]
  have hcomm_res_inv (s : ℝ) (hs : 0 ≤ s) :
      Commute ρ⁻¹ ((ρ + (s : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹) := by
    have hdet : IsUnit ρ.det := (Matrix.isUnit_iff_isUnit_det ρ).mp hρ.isUnit
    have hL : ρ⁻¹ * ρ = 1 := Matrix.nonsing_inv_mul ρ hdet
    have hR : ρ * ρ⁻¹ = 1 := Matrix.mul_nonsing_inv ρ hdet
    change ρ⁻¹ * (ρ + (s : ℂ) • 1)⁻¹ = (ρ + (s : ℂ) • 1)⁻¹ * ρ⁻¹
    calc
      ρ⁻¹ * (ρ + (s : ℂ) • 1)⁻¹
          = ρ⁻¹ * (ρ + (s : ℂ) • 1)⁻¹ * (ρ * ρ⁻¹) := by rw [hR, mul_one]
      _ = ρ⁻¹ * ((ρ + (s : ℂ) • 1)⁻¹ * ρ) * ρ⁻¹ := by simp only [mul_assoc]
      _ = ρ⁻¹ * (ρ * (ρ + (s : ℂ) • 1)⁻¹) * ρ⁻¹ := by rw [(hcomm_res s hs).eq]
      _ = (ρ⁻¹ * ρ) * (ρ + (s : ℂ) • 1)⁻¹ * ρ⁻¹ := by simp only [mul_assoc]
      _ = (ρ + (s : ℂ) • 1)⁻¹ * ρ⁻¹ := by rw [hL, one_mul]
  let deltaR : Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
    (tomitaDeltaComplex ρ).restrictScalars ℝ
  let starCLM : Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
    { toFun := tomitaJComplex
      map_add' := fun A B => Matrix.conjTranspose_add A B
      map_smul' := fun r A => by
        change (r • A)ᴴ = r • Aᴴ
        rw [Matrix.conjTranspose_smul, star_trivial]
      cont := by
        change Continuous (fun A : Matrix (Fin n) (Fin n) ℂ => star A)
        exact continuous_star }
  refine ⟨?_, ?_⟩
  · unfold complexResolventInvL
    change deltaR (∫ s in Set.Ioi (0 : ℝ), _) = _
    rw [← deltaR.integral_comp_comm hint]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    simp only [deltaR, ContinuousLinearMap.coe_restrictScalars', tomita_delta_complex_apply]
    have hL := (hcomm_res s (le_of_lt hs)).eq
    have hR := (hcomm_res_inv s (le_of_lt hs)).eq
    calc
      ρ * ((ρ + (s : ℂ) • 1)⁻¹ * V * (ρ + (s : ℂ) • 1)⁻¹) * ρ⁻¹
          = (ρ * (ρ + (s : ℂ) • 1)⁻¹) * V * ((ρ + (s : ℂ) • 1)⁻¹ * ρ⁻¹) := by
            simp only [mul_assoc]
      _ = ((ρ + (s : ℂ) • 1)⁻¹ * ρ) * V * (ρ⁻¹ * (ρ + (s : ℂ) • 1)⁻¹) := by rw [hL, hR]
      _ = (ρ + (s : ℂ) • 1)⁻¹ * (ρ * V * ρ⁻¹) * (ρ + (s : ℂ) • 1)⁻¹ := by
            simp only [mul_assoc]
  · unfold complexResolventInvL
    change starCLM (∫ s in Set.Ioi (0 : ℝ), _) = _
    rw [← starCLM.integral_comp_comm hint]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    change ((ρ + (s : ℂ) • 1)⁻¹ * V * (ρ + (s : ℂ) • 1)⁻¹)ᴴ =
      (ρ + (s : ℂ) • 1)⁻¹ * Vᴴ * (ρ + (s : ℂ) • 1)⁻¹
    have hsymm : ((ρ + (s : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹)ᴴ =
        (ρ + (s : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ :=
      (complex_pos_def_add_smul_one hρpos (le_of_lt hs)).inv.isHermitian.eq
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hsymm, mul_assoc]

end Order2SymplecticKahlerParaKahlerAndTomitaTriad

section TrapT16NoncommutativityWitnesses

/-- Explicit Trap T16 non-commutativity witness on `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem mat2_real_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A :=
  ErlangenLogPotentialOrder01.mat2_real_noncomm_witness

/-- Explicit Trap T16 non-commutativity witness on `Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ`
for every `n : ℕ`. -/
theorem mat_n_plus_two_real_noncomm_witness (n : ℕ) :
    ∃ A B : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ, A * B ≠ B * A :=
  ErlangenLogPotentialOrder01.mat_n_plus_two_real_noncomm_witness n

/-- Explicit Trap T16 non-commutativity witness on `Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem mat2_complex_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A :=
  ⟨!![0, 1; 0, 0], !![0, 0; 1, 0], by
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h
    norm_num [Matrix.mul_apply, Fin.sum_univ_two] at h00⟩

/-- Explicit Trap T16 non-commutativity witness on `Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ`
for every `n : ℕ`. -/
theorem mat_n_plus_two_complex_noncomm_witness (n : ℕ) :
    ∃ A B : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ, A * B ≠ B * A := by
  let e0 : Fin (n + 2) := ⟨0, by omega⟩
  let e1 : Fin (n + 2) := ⟨1, by omega⟩
  let A : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ := Matrix.single e0 e1 1
  let B : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ := Matrix.single e1 e0 1
  refine ⟨A, B, ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ => M e0 e0) h
  have hne : e0 ≠ e1 := by simp [e0, e1]
  simp only [A, B, Matrix.mul_apply, Matrix.single_apply, ite_and] at h00
  simp [Ne.symm hne] at h00

end TrapT16NoncommutativityWitnesses

end InfoGeometry.PureMath.ErlangenMetricAndKahlersOrder2

end
