/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.PureMath.ErlangenLogPotentialOrder01
import InfoGeometry.PureMath.ErlangenMetricAndKahlersOrder2
import InfoGeometry.PureMath.HessianCurvatureJordan
import InfoGeometry.PureMath.LogitLegendreCovarianceDrazin
import InfoGeometry.PureMath.OddsDensityResolventPolar
import InfoGeometry.Analysis.DikinWeylBoundedness
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unified Pauli / Dikin Logarithmic Generating Potential `Φ(R) = -ln det[R(I - R)]` (Orders 0–3 & Horizons)

Formalization of the unified matrix logarithmic generating potential on the Pauli / operator
interval interior `0 ≺ R ≺ I` (`IsPauliInterior R := R.PosDef ∧ (1 - R).PosDef`):

1. **Order 0 — Potential, Equator Minimum, & Pure-Limit Horizons:**
   - `pauliPhiMat R = -Real.log (Matrix.det (R * (1 - R)))` and `pauliOpPhi R = -CFC.log (R * (1 - R))`.
   - `pauli_interior_prod_pos_def`, `pauli_phi_eq_sum_neg_log_det`, `pauli_phi_particle_hole_symm`.
   - Andreev equator `R = (1/2) • I`: exact value `2 * n * log 2`, global minimum
     `pauli_phi_ge_andreev_equator`, and uniqueness `pauli_phi_eq_andreev_equator_iff`.
   - Pure-limit horizons: idempotent determinant collapse `R * R = R → det (R * (1 - R)) = 0`,
     boundary involution bridge `1 - boundaryInvolution R ^ 2 = 4 • (R * (1 - R))`, and
     analytic `Filter.Tendsto` divergence to `+∞` as `t → 0⁺` (`𝓝[>] 0`) and `t → 1⁻` (`𝓝[<] 1`).
2. **Order 1 — Modular / Logit Readout Gradient:**
   - `pauliGradCLM R V = -Tr((R⁻¹ - (1 - R)⁻¹) * V)`, Fréchet derivative `has_fderiv_at_pauli_phi`,
     vanishing at the Andreev equator `pauli_grad_andreev_equator_zero`, and exact spectral
     logit bridge `CFC.log (1 - R) - CFC.log R = H`, `R⁻¹ - (1 - R)⁻¹ = exp H - exp (-H)`.
3. **Order 2 — Positive-Definite Dikin–Pauli Hessian & Commuting-Slice Separation:**
   - `pauliHessianCLM R := dikinHessianCLM R + dikinHessianCLM (1 - R)`, 2nd Fréchet derivative
     `has_fderiv_at_grad_pauli_phi`, symmetry `pauli_hessian_symm`, strict positivity
     `pauli_hessian_pos` on nonzero symmetric tangents `V : SymmMat n`, commuting-slice
     collapse `pauli_hessian_commuting_slice`, Andreev equator `= 8 * Tr(V * W)`, and
     non-commuting operator Fréchet separation witness `[R, V] ≠ 0`.
4. **Order 3 — Amari Skewness Tensor & Andreev Equator Vanishing:**
   - `pauliSkewness R U V W := skewnessTensorRaw R⁻¹ U V W - skewnessTensorRaw (1 - R)⁻¹ U V W`.
   - Directional derivative `has_deriv_at_pauli_hessian`, `S₃` total symmetry
     `pauli_skewness_totally_symmetric`, particle-hole antisymmetry
     `pauli_skewness_particle_hole_antisymm`, equator vanishing
     `pauli_skewness_andreev_equator_zero`, and explicit off-equator `2 × 2` nonzero witness.
5. **Trap T16 Non-Commutativity Witnesses & Axiom Audit.**
-/

set_option autoImplicit false

noncomputable section

open Filter Matrix
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator Topology InfoGeometryJordan

open InfoGeometry.Jordan
open InfoGeometry.PureMath.SymmetricConeCayleyLegendre
open InfoGeometry.PureMath.ErlangenLogPotentialOrder01
open InfoGeometry.PureMath.ErlangenMetricAndKahlersOrder2
open InfoGeometry.PureMath.HessianCurvatureJordan
open InfoGeometry.PureMath.LogitLegendreCovarianceDrazin
open InfoGeometry.PureMath.OddsDensityResolventPolar
open InfoGeometry.Analysis.SelfConcordant
open InfoGeometry.Analysis.DikinWeylBoundedness

namespace InfoGeometry.Synthesis.PauliDikinLogPotentialOrders0To3

-- ============================================================================
-- Section 0: Pauli Interior Predicate & Scalar/Spectral Helpers
-- ============================================================================

section PauliInterior

variable {n : ℕ}

/-- Operator-interval interior `0 ≺ R ≺ I` for real matrices. -/
def IsPauliInterior (R : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  R.PosDef ∧ (1 - R).PosDef

lemma is_pauli_interior_symm {R : Matrix (Fin n) (Fin n) ℝ} (hR : IsPauliInterior R) :
    IsPauliInterior (1 - R) := by
  refine ⟨hR.2, ?_⟩
  simpa only [sub_sub_cancel] using hR.1

/-- The Andreev equator `R = (1/2) • I` lies in `IsPauliInterior`. -/
theorem is_pauli_interior_andreev_equator (n : ℕ) :
    IsPauliInterior ((1 / 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  have hhalf : ((1 / 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (by norm_num)
  have hsub : (1 : Matrix (Fin n) (Fin n) ℝ) - (1 / 2 : ℝ) • 1 = (1 / 2 : ℝ) • 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp; norm_num
    · simp [hij]
  refine ⟨hhalf, ?_⟩
  rw [hsub]
  exact hhalf

private lemma inv_mul_self_of_pos_def {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    M⁻¹ * M = 1 :=
  Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hM.det_pos.ne')

private lemma mul_inv_self_of_pos_def {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    M * M⁻¹ = 1 :=
  Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM.det_pos.ne')

private lemma scalar_sum_pos_of_ne_zero {d x : Fin n → ℝ} (hd : ∀ i, 0 < d i) (hx : x ≠ 0) :
    0 < ∑ i : Fin n, x i * (d i * x i) := by
  have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ x i * (d i * x i) := by
    intro i _
    have hmul : x i * (d i * x i) = d i * (x i * x i) := by ring
    rw [hmul]
    exact mul_nonneg (hd i).le (mul_self_nonneg (x i))
  obtain ⟨i, hi⟩ : ∃ i : Fin n, x i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hx (funext hall)
  have hpos : 0 < x i * (d i * x i) := by
    have hmul : x i * (d i * x i) = d i * (x i * x i) := by ring
    rw [hmul]
    exact mul_pos (hd i) (mul_self_pos.mpr hi)
  exact Finset.sum_pos' hnonneg ⟨i, Finset.mem_univ i, hpos⟩

private lemma two_log_two_le_neg_log_mul_one_sub {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    2 * Real.log 2 ≤ -Real.log (x * (1 - x)) := by
  have hpos : 0 < x * (1 - x) := mul_pos hx.1 (sub_pos.mpr hx.2)
  have hle : x * (1 - x) ≤ 1 / 4 := by nlinarith [sq_nonneg (x - 1 / 2)]
  have hlog_le : Real.log (x * (1 - x)) ≤ Real.log (1 / 4 : ℝ) := Real.log_le_log hpos hle
  have hlog_quarter : Real.log (1 / 4 : ℝ) = -2 * Real.log 2 := by
    rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℤ) by norm_num, Real.log_zpow]
    norm_num
  linarith

private lemma eq_half_of_neg_log_mul_one_sub_eq {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (heq : 2 * Real.log 2 = -Real.log (x * (1 - x))) : x = 1 / 2 := by
  have hpos : 0 < x * (1 - x) := mul_pos hx.1 (sub_pos.mpr hx.2)
  have hlog_quarter : Real.log (1 / 4 : ℝ) = -2 * Real.log 2 := by
    rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℤ) by norm_num, Real.log_zpow]
    norm_num
  have hlog_eq : Real.log (x * (1 - x)) = Real.log (1 / 4 : ℝ) := by linarith [heq, hlog_quarter]
  have hprod_eq : x * (1 - x) = 1 / 4 := Real.log_injOn_pos hpos (by norm_num) hlog_eq
  have hsq0 : (x - 1 / 2) ^ 2 = 0 := by linarith
  linarith [sq_eq_zero_iff.mp hsq0]

private lemma sum_const_two_log_two (n : ℕ) :
    (∑ _i : Fin n, 2 * Real.log 2) = 2 * (n : ℝ) * Real.log 2 := by
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  ring

private lemma spectral_mat_pos_def_of_pos {U : Matrix (Fin n) (Fin n) ℝ}
    (hUUt : U * Uᵀ = 1) (hUtU : Uᵀ * U = 1) {d : Fin n → ℝ} (hd : ∀ i, 0 < d i) :
    (spectralMat U d).PosDef := by
  have hD_symm : (Matrix.diagonal d).IsSymm := by simp
  have hD_pd : (Matrix.diagonal d).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hD_symm fun x hx => ?_
    change 0 < x† ⬝ᵥ (Matrix.diagonal d *ᵥ x)
    rw [star_trivial]
    simpa [dotProduct, Matrix.mulVec_diagonal] using scalar_sum_pos_of_ne_zero hd hx
  have hU_unit : IsUnit (Uᵀ) := ⟨⟨Uᵀ, U, hUtU, hUUt⟩, rfl⟩
  have hmul : spectralMat U d = (Uᵀ)ᴴ * Matrix.diagonal d * Uᵀ := by
    unfold spectralMat
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
  rw [hmul]
  exact hD_pd.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hU_unit)

end PauliInterior

-- ============================================================================
-- Section 1: Order 0 — Potential, Equator Minimum, & Pure-Limit Horizons
-- ============================================================================

section Order0PotentialAndHorizons

variable {n : ℕ}

/-- Scalar Pauli / Dikin logarithmic generating potential `Φ(R) = -ln det[R(I - R)]`. -/
def pauliPhiMat (R : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  -Real.log (Matrix.det (R * (1 - R)))

/-- Operator Pauli / Dikin logarithmic generating potential `Φ̂(R) = -CFC.log[R(I - R)]`. -/
def pauliOpPhi (R : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  -CFC.log (R * (1 - R))

/-- On `IsPauliInterior R`, the product `R * (1 - R)` is strictly positive definite. -/
theorem pauli_interior_prod_pos_def {R : Matrix (Fin n) (Fin n) ℝ} (hR : IsPauliInterior R) :
    (R * (1 - R)).PosDef := by
  let S : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt R
  have hRnn : 0 ≤ R := hR.1.posSemidef.nonneg
  have hSsq : S * S = R := CFC.sqrt_mul_sqrt_self R hRnn
  have hSherm : Sᴴ = S := (CFC.sqrt_nonneg R).posSemidef.isHermitian
  have hSunit : IsUnit S := (CFC.isUnit_sqrt_iff R hRnn).2 hR.1.isUnit
  have hcomm_R : Commute R (1 - R) := commute_density_one_sub R
  have hcomm_S : Commute S (1 - R) := hcomm_R.cfcₙ_nnreal NNReal.sqrt
  have hprod : R * (1 - R) = Sᴴ * (1 - R) * S := by
    calc
      R * (1 - R) = (S * S) * (1 - R) := by rw [hSsq]
      _ = S * (S * (1 - R)) := by rw [mul_assoc]
      _ = S * ((1 - R) * S) := by rw [hcomm_S.eq]
      _ = Sᴴ * (1 - R) * S := by rw [hSherm, mul_assoc]
  rw [hprod]
  exact hR.2.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hSunit)

/-- Splitting identity: `pauliPhiMat R = negLogDetMat R + negLogDetMat (1 - R)` and
`pauliPhiMat R = Matrix.trace (pauliOpPhi R)` on `IsPauliInterior R`. -/
theorem pauli_phi_eq_sum_neg_log_det {R : Matrix (Fin n) (Fin n) ℝ} (hR : IsPauliInterior R) :
    pauliPhiMat R = negLogDetMat R + negLogDetMat (1 - R) ∧
      pauliPhiMat R = Matrix.trace (pauliOpPhi R) := by
  have hprod_pd : (R * (1 - R)).PosDef := pauli_interior_prod_pos_def hR
  have h1 : pauliPhiMat R = negLogDetMat R + negLogDetMat (1 - R) := by
    unfold pauliPhiMat negLogDetMat
    rw [Matrix.det_mul, Real.log_mul hR.1.det_pos.ne' hR.2.det_pos.ne']
    ring
  have h2 : pauliPhiMat R = Matrix.trace (pauliOpPhi R) := by
    unfold pauliPhiMat pauliOpPhi
    rw [Matrix.trace_neg, trace_cfc_log_eq_log_det (R * (1 - R)) hprod_pd]
  exact ⟨h1, h2⟩

/-- Particle–hole duality symmetry: `Φ(I - R) = Φ(R)` for all matrices `R`. -/
theorem pauli_phi_particle_hole_symm (R : Matrix (Fin n) (Fin n) ℝ) :
    pauliPhiMat (1 - R) = pauliPhiMat R := by
  unfold pauliPhiMat
  have hprod : (1 - R) * (1 - (1 - R)) = R * (1 - R) := by noncomm_ring
  rw [hprod]

/-- Exact value at the Andreev equator `R = (1/2) • I`: `Φ((1/2) I) = 2 n ln 2`. -/
theorem pauli_phi_andreev_equator_val (n : ℕ) :
    pauliPhiMat ((1 / 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) = 2 * (n : ℝ) * Real.log 2 := by
  have hprod : ((1 / 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) *
      (1 - (1 / 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) =
      (1 / 4 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp; norm_num
    · simp [hij]
  unfold pauliPhiMat
  rw [hprod, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, Real.log_pow]
  have hlog : Real.log (1 / 4 : ℝ) = -2 * Real.log 2 := by
    rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℤ) by norm_num, Real.log_zpow]
    norm_num
  rw [hlog]
  ring

private lemma pauli_interior_spectral_eigenvalues {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : IsPauliInterior R) :
    ∀ i : Fin n, hR.1.isHermitian.eigenvalues i ∈ Set.Ioo (0 : ℝ) 1 := by
  let U : Matrix (Fin n) (Fin n) ℝ := hR.1.isHermitian.eigenvectorUnitary
  let lam : Fin n → ℝ := hR.1.isHermitian.eigenvalues
  have hUU : U * star U = 1 := Unitary.coe_mul_star_self hR.1.isHermitian.eigenvectorUnitary
  have hUsU : star U * U = 1 := Unitary.coe_star_mul_self hR.1.isHermitian.eigenvectorUnitary
  have hR_spec : R = U * Matrix.diagonal lam * star U := by
    have hs := hR.1.isHermitian.spectral_theorem
    simpa [U, lam, Unitary.conjStarAlgAut_apply] using hs
  have h1mR_spec : 1 - R = U * Matrix.diagonal (fun i => 1 - lam i) * star U := by
    calc
      1 - R = U * (1 : Matrix (Fin n) (Fin n) ℝ) * star U - U * Matrix.diagonal lam * star U := by
        rw [mul_one, hUU, hR_spec]
      _ = U * (1 - Matrix.diagonal lam) * star U := by noncomm_ring
      _ = U * Matrix.diagonal (fun i => 1 - lam i) * star U := by
        congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
  have hdiag_pd : (Matrix.diagonal (fun i => 1 - lam i)).PosDef := by
    have hconj : Matrix.diagonal (fun i => 1 - lam i) = Uᴴ * (1 - R) * U := by
      have hU_herm : Uᴴ = star U := rfl
      rw [hU_herm, h1mR_spec]
      calc
        Matrix.diagonal (fun i => 1 - lam i)
            = (star U * U) * Matrix.diagonal (fun i => 1 - lam i) * (star U * U) := by
              rw [hUsU, one_mul, mul_one]
        _ = star U * (U * Matrix.diagonal (fun i => 1 - lam i) * star U) * U := by
              noncomm_ring
    have hU_unit : IsUnit U := ⟨⟨U, star U, hUU, hUsU⟩, rfl⟩
    rw [hconj]
    exact hR.2.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hU_unit)
  intro i
  refine ⟨hR.1.eigenvalues_pos i, ?_⟩
  have hquad := hdiag_pd.dotProduct_mulVec_pos (x := Pi.single i (1 : ℝ)) (by
    intro h0
    have hi := congrFun h0 i
    simp at hi)
  have hval : (Pi.single i (1 : ℝ))† ⬝ᵥ (Matrix.diagonal (fun k => 1 - lam k) *ᵥ Pi.single i 1) =
      1 - lam i := by
    rw [star_trivial]
    simp [dotProduct, Matrix.mulVec_diagonal, Pi.single_apply]
  rw [hval] at hquad
  linarith

private lemma pauli_phi_eq_sum_neg_log_eigenvalues {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : IsPauliInterior R) :
    pauliPhiMat R = ∑ i : Fin n, -Real.log (hR.1.isHermitian.eigenvalues i *
      (1 - hR.1.isHermitian.eigenvalues i)) := by
  let U : Matrix (Fin n) (Fin n) ℝ := hR.1.isHermitian.eigenvectorUnitary
  let lam : Fin n → ℝ := hR.1.isHermitian.eigenvalues
  have hUU : U * star U = 1 := Unitary.coe_mul_star_self hR.1.isHermitian.eigenvectorUnitary
  have hUsU : star U * U = 1 := Unitary.coe_star_mul_self hR.1.isHermitian.eigenvectorUnitary
  have hR_spec : R = U * Matrix.diagonal lam * star U := by
    have hs := hR.1.isHermitian.spectral_theorem
    simpa [U, lam, Unitary.conjStarAlgAut_apply] using hs
  have h1mR_spec : 1 - R = U * Matrix.diagonal (fun i => 1 - lam i) * star U := by
    calc
      1 - R = U * (1 : Matrix (Fin n) (Fin n) ℝ) * star U - U * Matrix.diagonal lam * star U := by
        rw [mul_one, hUU, hR_spec]
      _ = U * (1 - Matrix.diagonal lam) * star U := by noncomm_ring
      _ = U * Matrix.diagonal (fun i => 1 - lam i) * star U := by
        congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
  have hprod_spec : R * (1 - R) = U * Matrix.diagonal (fun i => lam i * (1 - lam i)) * star U := by
    calc
      R * (1 - R) = (U * Matrix.diagonal lam * star U) *
          (U * Matrix.diagonal (fun i => 1 - lam i) * star U) := by
            conv_lhs =>
              arg 1
              rw [hR_spec]
            conv_lhs =>
              arg 2
              rw [h1mR_spec]
      _ = U * (Matrix.diagonal lam * (star U * U) *
            Matrix.diagonal (fun i => 1 - lam i)) * star U := by noncomm_ring
      _ = U * (Matrix.diagonal lam * Matrix.diagonal (fun i => 1 - lam i)) * star U := by
            rw [hUsU, mul_one]
      _ = U * Matrix.diagonal (fun i => lam i * (1 - lam i)) * star U := by
            rw [Matrix.diagonal_mul_diagonal]
  have hdet : Matrix.det (R * (1 - R)) = ∏ i : Fin n, lam i * (1 - lam i) := by
    rw [hprod_spec, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul,
      hUU, Matrix.det_one, one_mul, Matrix.det_diagonal]
  have hmem := pauli_interior_spectral_eigenvalues hR
  have hne : ∀ i : Fin n, lam i * (1 - lam i) ≠ 0 := fun i =>
    (mul_pos (hmem i).1 (sub_pos.mpr (hmem i).2)).ne'
  unfold pauliPhiMat
  rw [hdet, Real.log_prod (fun i _ => hne i), ← Finset.sum_neg_distrib]

/-- **Global Minimum at the Andreev Equator**: for every `R` with `0 ≺ R ≺ I`,
`Φ((1/2) I) ≤ Φ(R)`. -/
theorem pauli_phi_ge_andreev_equator {R : Matrix (Fin n) (Fin n) ℝ} (hR : IsPauliInterior R) :
    pauliPhiMat ((1 / 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) ≤ pauliPhiMat R := by
  rw [pauli_phi_andreev_equator_val, pauli_phi_eq_sum_neg_log_eigenvalues hR,
    ← sum_const_two_log_two n]
  have hmem := pauli_interior_spectral_eigenvalues hR
  exact Finset.sum_le_sum fun i _ => two_log_two_le_neg_log_mul_one_sub (hmem i)

/-- **Unique Minimizer Characterization**: for `0 ≺ R ≺ I`,
`Φ(R) = Φ((1/2) I) ↔ R = (1/2) I`. -/
theorem pauli_phi_eq_andreev_equator_iff {R : Matrix (Fin n) (Fin n) ℝ} (hR : IsPauliInterior R) :
    pauliPhiMat R = pauliPhiMat ((1 / 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) ↔
      R = (1 / 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  constructor
  · intro heq
    rw [pauli_phi_andreev_equator_val, pauli_phi_eq_sum_neg_log_eigenvalues hR] at heq
    have hmem := pauli_interior_spectral_eigenvalues hR
    let lam : Fin n → ℝ := hR.1.isHermitian.eigenvalues
    have hle : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        2 * Real.log 2 ≤ -Real.log (lam i * (1 - lam i)) :=
      fun i _ => two_log_two_le_neg_log_mul_one_sub (hmem i)
    have hsum_eq : ∑ _i : Fin n, 2 * Real.log 2 = ∑ i : Fin n, -Real.log (lam i * (1 - lam i)) :=
      (sum_const_two_log_two n).trans heq.symm
    have hpt := (Finset.sum_eq_sum_iff_of_le hle).mp hsum_eq
    have hlam_eq : ∀ i : Fin n, lam i = 1 / 2 := fun i =>
      eq_half_of_neg_log_mul_one_sub_eq (hmem i) (hpt i (Finset.mem_univ i))
    let U : Matrix (Fin n) (Fin n) ℝ := hR.1.isHermitian.eigenvectorUnitary
    have hUU : U * star U = 1 := Unitary.coe_mul_star_self hR.1.isHermitian.eigenvectorUnitary
    have hR_spec : R = U * Matrix.diagonal lam * star U := by
      have hs := hR.1.isHermitian.spectral_theorem
      simpa [U, lam, Unitary.conjStarAlgAut_apply] using hs
    rw [hR_spec]
    have hdiag : Matrix.diagonal lam = (1 / 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [hlam_eq i]
      · simp [hij]
    rw [hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU]
  · intro hR_eq
    rw [hR_eq]

/-- Pure-limit horizon: every idempotent (`R * R = R`, covering pure states and projections `0, I`)
annihilates `det (R * (1 - R))` when `[NeZero n]`. -/
theorem pauli_horizon_idempotent_det_zero [NeZero n] {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : R * R = R) :
    Matrix.det (R * (1 - R)) = 0 := by
  have hzero : R * (1 - R) = 0 := by
    calc
      R * (1 - R) = R - R * R := by noncomm_ring
      _ = 0 := by rw [hR, sub_self]
  rw [hzero, Matrix.det_zero]

/-- Horizon boundary-involution bridge from `LogitLegendreCovarianceDrazin`:
`1 - boundaryInvolution R ^ 2 = 4 • (R * (1 - R))`. -/
theorem pauli_horizon_boundary_involution (R : Matrix (Fin n) (Fin n) ℝ) :
    1 - boundaryInvolution R ^ 2 = (4 : ℕ) • (R * (1 - R)) := by
  rw [pow_two]
  exact one_sub_boundary_involution_sq R

/-- Analytic pure-limit divergence at `t → 0⁺` (`𝓝[>] 0`) along `t • I` for `[NeZero n]`. -/
theorem pauli_phi_tendsto_at_top_zero [NeZero n] :
    Filter.Tendsto (fun t : ℝ => pauliPhiMat (t • (1 : Matrix (Fin n) (Fin n) ℝ)))
      (𝓝[>] 0) Filter.atTop := by
  have hpos_n : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hneg_n : -(n : ℝ) < 0 := neg_lt_zero.mpr hpos_n
  have hprod_tend : Filter.Tendsto (fun t : ℝ => t * (1 - t)) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : ContinuousAt (fun t : ℝ => t * (1 - t)) 0 := by fun_prop
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    · rw [eventually_nhdsWithin_iff]
      filter_upwards [Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)] with t (ht1 : t < 1) (ht0 : 0 < t)
      exact mul_pos ht0 (sub_pos.mpr ht1)
  have hlog_bot : Filter.Tendsto (fun t : ℝ => Real.log (t * (1 - t))) (𝓝[>] 0) Filter.atBot :=
    Real.tendsto_log_nhdsGT_zero.comp hprod_tend
  have hmul_top : Filter.Tendsto (fun t : ℝ => (-(n : ℝ)) * Real.log (t * (1 - t)))
      (𝓝[>] 0) Filter.atTop :=
    Filter.Tendsto.const_mul_atBot_of_neg hneg_n hlog_bot
  refine hmul_top.congr' (eventuallyEq_of_mem (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1))
    fun t _ => ?_)
  have hprod : (t • (1 : Matrix (Fin n) (Fin n) ℝ)) *
      (1 - t • (1 : Matrix (Fin n) (Fin n) ℝ)) =
      (t * (1 - t)) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  unfold pauliPhiMat
  rw [hprod, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, Real.log_pow]
  ring

/-- Analytic pure-limit divergence at `t → 1⁻` (`𝓝[<] 1`) along `t • I` for `[NeZero n]`. -/
theorem pauli_phi_tendsto_at_top_one [NeZero n] :
    Filter.Tendsto (fun t : ℝ => pauliPhiMat (t • (1 : Matrix (Fin n) (Fin n) ℝ)))
      (𝓝[<] 1) Filter.atTop := by
  have hmap : Filter.Tendsto (fun t : ℝ => 1 - t) (𝓝[<] 1) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : ContinuousAt (fun t : ℝ => 1 - t) 1 := by fun_prop
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t (ht : t < 1)
      exact sub_pos.mpr ht
  have hcomp := pauli_phi_tendsto_at_top_zero (n := n) |>.comp hmap
  refine hcomp.congr fun t => ?_
  dsimp [Function.comp_def]
  have hsub : (1 - t) • (1 : Matrix (Fin n) (Fin n) ℝ) =
      1 - t • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hsub, pauli_phi_particle_hole_symm]

end Order0PotentialAndHorizons

-- ============================================================================
-- Section 2: Order 1 — Modular / Logit Readout Gradient
-- ============================================================================

section Order1GradientAndLogitBridge

variable {n : ℕ}

/-- First-order gradient functional of `Φ(R)` on ambient `Matrix (Fin n) (Fin n) ℝ`:
`pauliGradCLM R V = -Tr((R⁻¹ - (1 - R)⁻¹) * V)`. -/
def pauliGradCLM (R : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
  koszulOneForm R - koszulOneForm (1 - R)

@[simp]
theorem pauli_grad_clm_apply (R V : Matrix (Fin n) (Fin n) ℝ) :
    pauliGradCLM R V = -Matrix.trace ((R⁻¹ - (1 - R)⁻¹) * V) := by
  unfold pauliGradCLM
  simp only [FunLike.coe_sub, Pi.sub_apply, koszul_one_form_apply, sub_mul,
    Matrix.trace_sub]
  ring

private lemma differentiable_one_sub_det_real :
    Differentiable ℝ (fun X : Matrix (Fin n) (Fin n) ℝ => Matrix.det (1 - X)) := by
  have hsub : Differentiable ℝ (fun X : Matrix (Fin n) (Fin n) ℝ => 1 - X) :=
    (differentiable_const (1 : Matrix (Fin n) (Fin n) ℝ)).sub differentiable_id
  exact differentiable_det_real.comp hsub

private theorem has_fderiv_at_pauli_phi_pos_det {R : Matrix (Fin n) (Fin n) ℝ}
    (hR1 : 0 < R.det) (hR2 : 0 < (1 - R).det) :
    HasFDerivAt pauliPhiMat (pauliGradCLM R) R := by
  have hopen1 : IsOpen {X : Matrix (Fin n) (Fin n) ℝ | 0 < X.det} :=
    (isOpen_Ioi : IsOpen (Set.Ioi (0 : ℝ))).preimage differentiable_det_real.continuous
  have hopen2 : IsOpen {X : Matrix (Fin n) (Fin n) ℝ | 0 < (1 - X).det} :=
    (isOpen_Ioi : IsOpen (Set.Ioi (0 : ℝ))).preimage differentiable_one_sub_det_real.continuous
  have hnhds : {X : Matrix (Fin n) (Fin n) ℝ | 0 < X.det ∧ 0 < (1 - X).det} ∈ 𝓝 R :=
    (hopen1.inter hopen2).mem_nhds ⟨hR1, hR2⟩
  have h1 : HasFDerivAt negLogDetMat (koszulOneForm R) R :=
    has_fderiv_at_neg_log_det_pos_det hR1
  have hsub := ((hasFDerivAt_id (𝕜 := ℝ) R).const_sub (1 : Matrix (Fin n) (Fin n) ℝ))
  have h2_comp := (has_fderiv_at_neg_log_det_pos_det hR2).comp R hsub
  have h2 : HasFDerivAt (fun X : Matrix (Fin n) (Fin n) ℝ => negLogDetMat (1 - X))
      (-koszulOneForm (1 - R)) R := by
    refine h2_comp.congr_fderiv ?_
    ext V
    simp
  have hsum := h1.add h2
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [hnhds] with X hX
  dsimp only [Pi.add_apply]
  unfold pauliPhiMat negLogDetMat
  rw [Matrix.det_mul, Real.log_mul hX.1.ne' hX.2.ne']
  ring

/-- **Order 1 Fréchet Derivative Theorem**: at every `R` with `0 ≺ R ≺ I`,
`HasFDerivAt pauliPhiMat (pauliGradCLM R) R`. -/
theorem has_fderiv_at_pauli_phi {R : Matrix (Fin n) (Fin n) ℝ} (hR : IsPauliInterior R) :
    HasFDerivAt pauliPhiMat (pauliGradCLM R) R :=
  has_fderiv_at_pauli_phi_pos_det hR.1.det_pos hR.2.det_pos

/-- Evaluation of the Order 1 Fréchet derivative:
`fderiv ℝ pauliPhiMat R V = -Tr((R⁻¹ - (1 - R)⁻¹) * V)`. -/
theorem fderiv_pauli_phi_apply {R : Matrix (Fin n) (Fin n) ℝ} (hR : IsPauliInterior R)
    (V : Matrix (Fin n) (Fin n) ℝ) :
    fderiv ℝ pauliPhiMat R V = -Matrix.trace ((R⁻¹ - (1 - R)⁻¹) * V) := by
  rw [(has_fderiv_at_pauli_phi hR).fderiv, pauli_grad_clm_apply]

/-- Vanishing of the gradient at the Andreev equator `R = (1/2) • I`. -/
theorem pauli_grad_andreev_equator_zero (n : ℕ) :
    pauliGradCLM ((1 / 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) = 0 := by
  have hsub : (1 : Matrix (Fin n) (Fin n) ℝ) - (1 / 2 : ℝ) • 1 = (1 / 2 : ℝ) • 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp; norm_num
    · simp [hij]
  unfold pauliGradCLM
  rw [hsub, sub_self]

/-- **Order 1 Modular / Logit Bridge**: on an orthogonally diagonalized logistic state
`R = spectralMat U (logisticScalar ∘ hEig)` with modular Hamiltonian `H = spectralMat U hEig`,
`R` lies in `IsPauliInterior`, `CFC.log (1 - R) - CFC.log R = H`, and
`R⁻¹ - (1 - R)⁻¹ = NormedSpace.exp H - NormedSpace.exp (-H)` so
`pauliGradCLM R V = -Tr((exp H - exp (-H)) * V)`. -/
theorem pauli_grad_logit_bridge (U : Matrix (Fin n) (Fin n) ℝ)
    (hUUt : U * Uᵀ = 1) (hUtU : Uᵀ * U = 1) (hEig : Fin n → ℝ) :
    let H := spectralMat U hEig
    let R := spectralMat U (fun i => logisticScalar (hEig i))
    IsPauliInterior R ∧
      CFC.log (1 - R) - CFC.log R = H ∧
      R⁻¹ - (1 - R)⁻¹ = NormedSpace.exp H - NormedSpace.exp (-H) ∧
      ∀ V : Matrix (Fin n) (Fin n) ℝ,
        pauliGradCLM R V = -Matrix.trace ((NormedSpace.exp H - NormedSpace.exp (-H)) * V) := by
  intro H R
  have hmem : ∀ i : Fin n, logisticScalar (hEig i) ∈ Set.Ioo (0 : ℝ) 1 :=
    fun i => logistic_mem_unit_interval (hEig i)
  have hR_pd : R.PosDef := spectral_mat_pos_def_of_pos hUUt hUtU (fun i => (hmem i).1)
  have h1mR_eq : 1 - R = spectralMat U (fun i => 1 - logisticScalar (hEig i)) := by
    rw [← spectral_mat_one U hUUt, spectral_mat_sub]
  have h1mR_pd : (1 - R).PosDef := by
    rw [h1mR_eq]
    exact spectral_mat_pos_def_of_pos hUUt hUtU (fun i => sub_pos.mpr (hmem i).2)
  have hInt : IsPauliInterior R := ⟨hR_pd, h1mR_pd⟩
  have hml := matrix_logit_inverse_equiv U hUUt hUtU hEig
  have hR_inv : R⁻¹ = 1 + NormedSpace.exp H := by
    have hinv_l : R⁻¹ * R = 1 := inv_mul_self_of_pos_def hR_pd
    calc
      R⁻¹ = R⁻¹ * (R * (1 + NormedSpace.exp H)) := by rw [hml.1, mul_one]
      _ = (R⁻¹ * R) * (1 + NormedSpace.exp H) := by rw [mul_assoc]
      _ = 1 + NormedSpace.exp H := by rw [hinv_l, one_mul]
  have h1mR_prod : (1 - R) * (1 + NormedSpace.exp (-H)) = 1 := by
    have hexp_neg : NormedSpace.exp (-H) = spectralMat U (fun i => Real.exp (-hEig i)) := by
      dsimp [H]
      rw [spectral_mat_neg, exp_spectral_mat U hUUt hUtU]
    have h1exp : (1 : Matrix (Fin n) (Fin n) ℝ) + NormedSpace.exp (-H) =
        spectralMat U (fun i => 1 + Real.exp (-hEig i)) := by
      rw [← spectral_mat_one U hUUt, hexp_neg, spectral_mat_add]
    rw [h1mR_eq, h1exp, spectral_mat_mul U hUtU]
    have h1 : (fun i => (1 - logisticScalar (hEig i)) * (1 + Real.exp (-hEig i))) =
        fun _ => 1 := by
      ext i
      unfold logisticScalar
      rw [Real.exp_neg]
      have hpos : 1 + Real.exp (hEig i) ≠ 0 := by positivity
      have hexp0 : Real.exp (hEig i) ≠ 0 := (Real.exp_pos _).ne'
      field_simp [hpos, hexp0]
      ring
    rw [h1, spectral_mat_one U hUUt]
  have h1mR_inv : (1 - R)⁻¹ = 1 + NormedSpace.exp (-H) := by
    have hinv_l : (1 - R)⁻¹ * (1 - R) = 1 := inv_mul_self_of_pos_def h1mR_pd
    calc
      (1 - R)⁻¹ = (1 - R)⁻¹ * ((1 - R) * (1 + NormedSpace.exp (-H))) := by
        rw [h1mR_prod, mul_one]
      _ = ((1 - R)⁻¹ * (1 - R)) * (1 + NormedSpace.exp (-H)) := by rw [mul_assoc]
      _ = 1 + NormedSpace.exp (-H) := by rw [hinv_l, one_mul]
  have hdiff : R⁻¹ - (1 - R)⁻¹ = NormedSpace.exp H - NormedSpace.exp (-H) := by
    rw [hR_inv, h1mR_inv]
    abel
  refine ⟨hInt, hml.2.2.2.symm, hdiff, fun V => ?_⟩
  rw [pauli_grad_clm_apply, hdiff]

end Order1GradientAndLogitBridge

-- ============================================================================
-- Section 3: Order 2 — Positive-Definite Hessian & Commuting-Slice Separation
-- ============================================================================

section Order2HessianMetric

variable {n : ℕ}

/-- Continuous bilinear Hessian of `Φ(R)` on ambient `Matrix (Fin n) (Fin n) ℝ`:
`pauliHessianCLM R := dikinHessianCLM R + dikinHessianCLM (1 - R)`. -/
def pauliHessianCLM (R : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] (Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ) :=
  dikinHessianCLM R + dikinHessianCLM (1 - R)

@[simp]
theorem pauli_hessian_clm_apply (R V W : Matrix (Fin n) (Fin n) ℝ) :
    pauliHessianCLM R V W =
      Matrix.trace (R⁻¹ * V * R⁻¹ * W) + Matrix.trace ((1 - R)⁻¹ * V * (1 - R)⁻¹ * W) := by
  unfold pauliHessianCLM
  simp [dikin_hessian_clm_apply]

/-- First-order derivative of `Z ↦ Z⁻¹` on `Matrix (Fin n) (Fin n) ℝ` at invertible `X`. -/
private lemma has_fderiv_at_real_matrix_inv' {X : Matrix (Fin n) (Fin n) ℝ} (hX : IsUnit X) :
    HasFDerivAt (fun B : Matrix (Fin n) (Fin n) ℝ => B⁻¹)
      (-ContinuousLinearMap.mulLeftRight ℝ (Matrix (Fin n) (Fin n) ℝ) X⁻¹ X⁻¹) X := by
  rcases hX with ⟨u, rfl⟩
  simpa only [Matrix.nonsing_inv_eq_ringInverse, Ring.inverse_unit] using
    (hasFDerivAt_ringInverse (𝕜 := ℝ) u)

/-- **Order 2 Fréchet Derivative Theorem**: at every `R` with `0 ≺ R ≺ I`,
`fderiv ℝ pauliPhiMat` has Fréchet derivative `pauliHessianCLM R`. -/
theorem has_fderiv_at_grad_pauli_phi {R : Matrix (Fin n) (Fin n) ℝ} (hR : IsPauliInterior R) :
    HasFDerivAt (fderiv ℝ pauliPhiMat) (pauliHessianCLM R) R := by
  let L : Matrix (Fin n) (Fin n) ℝ →L[ℝ] (Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ) :=
    -((ContinuousLinearMap.compL ℝ (Matrix (Fin n) (Fin n) ℝ)
      (Matrix (Fin n) (Fin n) ℝ) ℝ (realMatrixTraceCLM n)).comp
      (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℝ)))
  have h1_inv := has_fderiv_at_real_matrix_inv' hR.1.isUnit
  have hsub := (hasFDerivAt_id (𝕜 := ℝ) R).const_sub (1 : Matrix (Fin n) (Fin n) ℝ)
  have h2_inv := (has_fderiv_at_real_matrix_inv' hR.2.isUnit).comp R hsub
  have hdiff_inv := h1_inv.sub h2_inv
  have hcomp := L.hasFDerivAt.comp R hdiff_inv
  have hsum' : HasFDerivAt pauliGradCLM (pauliHessianCLM R) R := by
    refine (hcomp.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun X => ?_)
    · ext V W
      simp [L, pauliHessianCLM, ContinuousLinearMap.comp_apply]
    · ext W
      simp [L, pauliGradCLM, ContinuousLinearMap.comp_apply]
      ring
  refine hsum'.congr_of_eventuallyEq ?_
  have hopen1 : IsOpen {X : Matrix (Fin n) (Fin n) ℝ | 0 < X.det} :=
    (isOpen_Ioi : IsOpen (Set.Ioi (0 : ℝ))).preimage differentiable_det_real.continuous
  have hopen2 : IsOpen {X : Matrix (Fin n) (Fin n) ℝ | 0 < (1 - X).det} :=
    (isOpen_Ioi : IsOpen (Set.Ioi (0 : ℝ))).preimage differentiable_one_sub_det_real.continuous
  filter_upwards [(hopen1.inter hopen2).mem_nhds ⟨hR.1.det_pos, hR.2.det_pos⟩] with X hX
  exact (has_fderiv_at_pauli_phi_pos_det hX.1 hX.2).fderiv

/-- Symmetry of the Pauli–Dikin Hessian bilinear form. -/
theorem pauli_hessian_symm (R V W : Matrix (Fin n) (Fin n) ℝ) :
    pauliHessianCLM R V W = pauliHessianCLM R W V := by
  rw [pauli_hessian_clm_apply, pauli_hessian_clm_apply]
  change hessianPhi R⁻¹ V W + hessianPhi (1 - R)⁻¹ V W =
    hessianPhi R⁻¹ W V + hessianPhi (1 - R)⁻¹ W V
  rw [hessianPhi_symm R⁻¹ V W, hessianPhi_symm (1 - R)⁻¹ V W]

/-- Strict positivity of `pauliHessianCLM` on nonzero symmetric tangents `V : SymmMat n`. -/
theorem pauli_hessian_pos {R : Matrix (Fin n) (Fin n) ℝ} (hR : IsPauliInterior R)
    (V : SymmMat n) (hV : V.1 ≠ 0) :
    0 < pauliHessianCLM R V.1 V.1 := by
  let X₁ : SPD n := ⟨R, hR.1.isHermitian, hR.1⟩
  let X₂ : SPD n := ⟨1 - R, hR.2.isHermitian, hR.2⟩
  have h1 : 0 < dikinMetric X₁ V.1 V.1 := dikin_metric_pos X₁ V hV
  have h2 : 0 < dikinMetric X₂ V.1 V.1 := dikin_metric_pos X₂ V hV
  have heq : pauliHessianCLM R V.1 V.1 = dikinMetric X₁ V.1 V.1 + dikinMetric X₂ V.1 V.1 := by
    rw [pauli_hessian_clm_apply]
    rfl
  rw [heq]
  exact add_pos h1 h2

/-- Commuting-slice collapse: when `[R, V] = 0`, the operator Hessian collapses to
`Tr((R⁻² + (I - R)⁻²) V W)`. -/
theorem pauli_hessian_commuting_slice {R V W : Matrix (Fin n) (Fin n) ℝ}
    (hR : IsPauliInterior R) (hcomm : R * V = V * R) :
    pauliHessianCLM R V W =
      Matrix.trace ((R⁻¹ * R⁻¹ + (1 - R)⁻¹ * (1 - R)⁻¹) * V * W) := by
  have hR_invL : R⁻¹ * R = 1 := inv_mul_self_of_pos_def hR.1
  have hR_invR : R * R⁻¹ = 1 := mul_inv_self_of_pos_def hR.1
  have h1R_invL : (1 - R)⁻¹ * (1 - R) = 1 := inv_mul_self_of_pos_def hR.2
  have h1R_invR : (1 - R) * (1 - R)⁻¹ = 1 := mul_inv_self_of_pos_def hR.2
  have hinv_comm : R⁻¹ * V = V * R⁻¹ := by
    calc
      R⁻¹ * V = R⁻¹ * (V * (R * R⁻¹)) := by rw [hR_invR, mul_one]
      _ = R⁻¹ * ((V * R) * R⁻¹) := by simp only [mul_assoc]
      _ = R⁻¹ * ((R * V) * R⁻¹) := by rw [hcomm]
      _ = (R⁻¹ * R) * (V * R⁻¹) := by simp only [mul_assoc]
      _ = V * R⁻¹ := by rw [hR_invL, one_mul]
  have hcomm_1R : (1 - R) * V = V * (1 - R) := by
    calc
      (1 - R) * V = V - R * V := by noncomm_ring
      _ = V - V * R := by rw [hcomm]
      _ = V * (1 - R) := by noncomm_ring
  have h1R_inv_comm : (1 - R)⁻¹ * V = V * (1 - R)⁻¹ := by
    calc
      (1 - R)⁻¹ * V = (1 - R)⁻¹ * (V * ((1 - R) * (1 - R)⁻¹)) := by rw [h1R_invR, mul_one]
      _ = (1 - R)⁻¹ * ((V * (1 - R)) * (1 - R)⁻¹) := by simp only [mul_assoc]
      _ = (1 - R)⁻¹ * (((1 - R) * V) * (1 - R)⁻¹) := by rw [hcomm_1R]
      _ = ((1 - R)⁻¹ * (1 - R)) * (V * (1 - R)⁻¹) := by simp only [mul_assoc]
      _ = V * (1 - R)⁻¹ := by rw [h1R_invL, one_mul]
  rw [pauli_hessian_clm_apply]
  have t1 : R⁻¹ * V * R⁻¹ * W = (R⁻¹ * R⁻¹) * V * W := by
    calc
      R⁻¹ * V * R⁻¹ * W = R⁻¹ * (V * R⁻¹) * W := by simp only [mul_assoc]
      _ = R⁻¹ * (R⁻¹ * V) * W := by rw [← hinv_comm]
      _ = (R⁻¹ * R⁻¹) * V * W := by simp only [mul_assoc]
  have t2 : (1 - R)⁻¹ * V * (1 - R)⁻¹ * W = ((1 - R)⁻¹ * (1 - R)⁻¹) * V * W := by
    calc
      (1 - R)⁻¹ * V * (1 - R)⁻¹ * W = (1 - R)⁻¹ * (V * (1 - R)⁻¹) * W := by simp only [mul_assoc]
      _ = (1 - R)⁻¹ * ((1 - R)⁻¹ * V) * W := by rw [← h1R_inv_comm]
      _ = ((1 - R)⁻¹ * (1 - R)⁻¹) * V * W := by simp only [mul_assoc]
  rw [t1, t2, ← Matrix.trace_add]
  congr 1
  noncomm_ring

/-- Andreev equator Hessian evaluation: `g_{(1/2) I}(V, W) = 8 Tr(V W)`. -/
theorem pauli_hessian_andreev_equator (n : ℕ) (V W : Matrix (Fin n) (Fin n) ℝ) :
    pauliHessianCLM ((1 / 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) V W =
      8 * Matrix.trace (V * W) := by
  have hhalf_inv : ((1 / 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ =
      (2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    have hpd : ((1 / 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef :=
      (is_pauli_interior_andreev_equator n).1
    have hl : ((1 / 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *
        ((1 / 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) = 1 := inv_mul_self_of_pos_def hpd
    have hmul : ((1 / 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) *
        ((2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) = 1 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul]; norm_num
    calc
      ((1 / 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹
          = ((1 / 2 : ℝ) • 1)⁻¹ * (((1 / 2 : ℝ) • 1) * ((2 : ℝ) • 1)) := by rw [hmul, mul_one]
      _ = (((1 / 2 : ℝ) • 1)⁻¹ * ((1 / 2 : ℝ) • 1)) * ((2 : ℝ) • 1) := by rw [mul_assoc]
      _ = (2 : ℝ) • 1 := by rw [hl, one_mul]
  have hsub : (1 : Matrix (Fin n) (Fin n) ℝ) - (1 / 2 : ℝ) • 1 = (1 / 2 : ℝ) • 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp; norm_num
    · simp [hij]
  rw [pauli_hessian_clm_apply, hsub, hhalf_inv]
  have hterm : (2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) * V *
      ((2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) * W = (4 : ℝ) • (V * W) := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, smul_smul]
    norm_num
  rw [hterm, Matrix.trace_smul, smul_eq_mul]
  ring

/-- Non-commuting operator Fréchet separation witness `[R, V] ≠ 0`:
the true operator Fréchet Hessian `18` differs strictly from the naive commuting-slice
expression `45/2`. -/
theorem pauli_hessian_noncomm_separation_witness :
    ∃ R V W : Matrix (Fin 2) (Fin 2) ℝ,
      IsPauliInterior R ∧
      R * V ≠ V * R ∧
      pauliHessianCLM R V W ≠
        Matrix.trace ((R⁻¹ * R⁻¹ + (1 - R)⁻¹ * (1 - R)⁻¹) * V * W) := by
  let R : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 3, 0; 0, 2 / 3]
  let V : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
  have h1mR : 1 - R = !![(2 / 3 : ℝ), 0; 0, 1 / 3] := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [R]
  have hR_pd : R.PosDef := by
    have hR_eq : R = spectralMat (1 : Matrix (Fin 2) (Fin 2) ℝ) ![1 / 3, 2 / 3] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [R, spectralMat]
    rw [hR_eq]
    refine spectral_mat_pos_def_of_pos (by simp) (by simp) fun i => ?_
    fin_cases i <;> norm_num
  have h1mR_pd : (1 - R).PosDef := by
    have h_eq : 1 - R = spectralMat (1 : Matrix (Fin 2) (Fin 2) ℝ) ![2 / 3, 1 / 3] := by
      rw [h1mR]; ext i j; fin_cases i <;> fin_cases j <;> simp [spectralMat]
    rw [h_eq]
    refine spectral_mat_pos_def_of_pos (by simp) (by simp) fun i => ?_
    fin_cases i <;> norm_num
  have hR_inv : R⁻¹ = !![(3 : ℝ), 0; 0, 3 / 2] := by
    have hl : R⁻¹ * R = 1 := inv_mul_self_of_pos_def hR_pd
    have hmul : R * !![(3 : ℝ), 0; 0, 3 / 2] = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [R, Matrix.mul_apply, Fin.sum_univ_two]
    calc
      R⁻¹ = R⁻¹ * (R * !![(3 : ℝ), 0; 0, 3 / 2]) := by rw [hmul, mul_one]
      _ = (R⁻¹ * R) * !![(3 : ℝ), 0; 0, 3 / 2] := by rw [mul_assoc]
      _ = !![(3 : ℝ), 0; 0, 3 / 2] := by rw [hl, one_mul]
  have h1mR_inv : (1 - R)⁻¹ = !![(3 / 2 : ℝ), 0; 0, 3] := by
    have hl : (1 - R)⁻¹ * (1 - R) = 1 := inv_mul_self_of_pos_def h1mR_pd
    have hmul : (1 - R) * !![(3 / 2 : ℝ), 0; 0, 3] = 1 := by
      rw [h1mR]
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [Matrix.mul_apply, Fin.sum_univ_two]
    calc
      (1 - R)⁻¹ = (1 - R)⁻¹ * ((1 - R) * !![(3 / 2 : ℝ), 0; 0, 3]) := by rw [hmul, mul_one]
      _ = ((1 - R)⁻¹ * (1 - R)) * !![(3 / 2 : ℝ), 0; 0, 3] := by rw [mul_assoc]
      _ = !![(3 / 2 : ℝ), 0; 0, 3] := by rw [hl, one_mul]
  refine ⟨R, V, V, ⟨hR_pd, h1mR_pd⟩, ?_, ?_⟩
  · intro h
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) h
    norm_num [R, V, Matrix.mul_apply, Fin.sum_univ_two] at h01
  · rw [pauli_hessian_clm_apply, hR_inv, h1mR_inv]
    have hLHS : Matrix.trace (!![(3 : ℝ), 0; 0, 3 / 2] * V * !![(3 : ℝ), 0; 0, 3 / 2] * V) +
        Matrix.trace (!![(3 / 2 : ℝ), 0; 0, 3] * V * !![(3 / 2 : ℝ), 0; 0, 3] * V) = 18 := by
      simp [V, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
      norm_num
    have hRHS : Matrix.trace ((!![(3 : ℝ), 0; 0, 3 / 2] * !![(3 : ℝ), 0; 0, 3 / 2] +
        !![(3 / 2 : ℝ), 0; 0, 3] * !![(3 / 2 : ℝ), 0; 0, 3]) * V * V) = 45 / 2 := by
      simp [V, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
      norm_num
    rw [hLHS, hRHS]
    norm_num

end Order2HessianMetric

-- ============================================================================
-- Section 4: Order 3 — Amari Skewness Tensor & Andreev Equator Vanishing
-- ============================================================================

section Order3AmariSkewness

variable {n : ℕ}

/-- Order-3 Amari–Chentsov skewness tensor of `Φ(R)`:
`T_R(U, V, W) = skewnessTensorRaw R⁻¹ U V W - skewnessTensorRaw (1 - R)⁻¹ U V W`. -/
def pauliSkewness (R U V W : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  skewnessTensorRaw R⁻¹ U V W - skewnessTensorRaw (1 - R)⁻¹ U V W

private lemma skewness_tensor_raw_neg_left (Y U V W : Matrix (Fin n) (Fin n) ℝ) :
    skewnessTensorRaw Y (-U) V W = -skewnessTensorRaw Y U V W := by
  unfold skewnessTensorRaw
  have h : Y * (-U) * Y * V * Y * W + Y * V * Y * (-U) * Y * W =
      -(Y * U * Y * V * Y * W + Y * V * Y * U * Y * W) := by noncomm_ring
  rw [h, Matrix.trace_neg]

/-- **Order 3 Directional Derivative Theorem**: at every `R` with `0 ≺ R ≺ I`,
`d/dt|_{t=0} pauliHessianCLM (R + t • U) V W = pauliSkewness R U V W`. -/
theorem has_deriv_at_pauli_hessian {R : Matrix (Fin n) (Fin n) ℝ} (hR : IsPauliInterior R)
    (U V W : Matrix (Fin n) (Fin n) ℝ) :
    HasDerivAt (fun t : ℝ => pauliHessianCLM (R + t • U) V W) (pauliSkewness R U V W) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => Matrix.trace ((R + t • U)⁻¹ * V * (R + t • U)⁻¹ * W))
      (skewnessTensorRaw R⁻¹ U V W) 0 :=
    has_deriv_at_dikin_metric hR.1 U V W
  have h2_raw : HasDerivAt
      (fun t : ℝ => Matrix.trace (((1 - R) + t • (-U))⁻¹ * V * ((1 - R) + t • (-U))⁻¹ * W))
      (skewnessTensorRaw (1 - R)⁻¹ (-U) V W) 0 :=
    has_deriv_at_dikin_metric hR.2 (-U) V W
  have h2 : HasDerivAt
      (fun t : ℝ => Matrix.trace ((1 - (R + t • U))⁻¹ * V * (1 - (R + t • U))⁻¹ * W))
      (-skewnessTensorRaw (1 - R)⁻¹ U V W) 0 := by
    rw [← skewness_tensor_raw_neg_left]
    refine h2_raw.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    dsimp only
    have heq : 1 - (R + t • U) = (1 - R) + t • (-U) := by
      rw [smul_neg, sub_add_eq_sub_sub, sub_eq_add_neg]
    rw [heq]
  have hsum := h1.add h2
  refine hsum.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  simp [pauli_hessian_clm_apply]

/-- Total `S₃`-symmetry of `pauliSkewness` across all permutations of `(U, V, W)`. -/
theorem pauli_skewness_totally_symmetric (R U V W : Matrix (Fin n) (Fin n) ℝ) :
    pauliSkewness R U V W = pauliSkewness R V U W ∧
    pauliSkewness R U V W = pauliSkewness R U W V ∧
    pauliSkewness R U V W = pauliSkewness R W V U ∧
    pauliSkewness R U V W = pauliSkewness R V W U ∧
    pauliSkewness R U V W = pauliSkewness R W U V := by
  have h12 : ∀ A B C, pauliSkewness R A B C = pauliSkewness R B A C := fun A B C => by
    unfold pauliSkewness
    rw [skewness_tensor_raw_symm_12 R⁻¹ A B C, skewness_tensor_raw_symm_12 (1 - R)⁻¹ A B C]
  have h23 : ∀ A B C, pauliSkewness R A B C = pauliSkewness R A C B := fun A B C => by
    unfold pauliSkewness
    rw [skewness_tensor_raw_symm_23 R⁻¹ A B C, skewness_tensor_raw_symm_23 (1 - R)⁻¹ A B C]
  refine ⟨h12 U V W, h23 U V W, ?_, ?_, ?_⟩
  · rw [h12 U V W, h23 V U W, h12 V W U]
  · rw [h12 U V W, h23 V U W]
  · rw [h23 U V W, h12 U W V]

/-- Particle–hole antisymmetry of the Order-3 skewness tensor:
`pauliSkewness (1 - R) U V W = -pauliSkewness R U V W`. -/
theorem pauli_skewness_particle_hole_antisymm (R U V W : Matrix (Fin n) (Fin n) ℝ) :
    pauliSkewness (1 - R) U V W = -pauliSkewness R U V W := by
  unfold pauliSkewness
  rw [sub_sub_cancel, neg_sub]

/-- Vanishing of the Order-3 skewness tensor at the Andreev equator `R = (1/2) • I`. -/
theorem pauli_skewness_andreev_equator_zero (n : ℕ) (U V W : Matrix (Fin n) (Fin n) ℝ) :
    pauliSkewness ((1 / 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) U V W = 0 := by
  have hsub : (1 : Matrix (Fin n) (Fin n) ℝ) - (1 / 2 : ℝ) • 1 = (1 / 2 : ℝ) • 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp; norm_num
    · simp [hij]
  unfold pauliSkewness
  rw [hsub, sub_self]

/-- Explicit off-equator `2 × 2` witness with `IsPauliInterior R`, `R ≠ (1/2) I`,
and `pauliSkewness R U V W = -189/4 ≠ 0`. -/
theorem pauli_skewness_off_equator_nonzero_witness :
    ∃ R U V W : Matrix (Fin 2) (Fin 2) ℝ,
      IsPauliInterior R ∧
      R ≠ (1 / 2 : ℝ) • 1 ∧
      pauliSkewness R U V W = -(189 / 4 : ℝ) ∧
      pauliSkewness R U V W ≠ 0 := by
  let R : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 3, 0; 0, 2 / 3]
  let U : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
  have h1mR : 1 - R = !![(2 / 3 : ℝ), 0; 0, 1 / 3] := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [R]
  have hR_pd : R.PosDef := by
    have hR_eq : R = spectralMat (1 : Matrix (Fin 2) (Fin 2) ℝ) ![1 / 3, 2 / 3] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [R, spectralMat]
    rw [hR_eq]
    refine spectral_mat_pos_def_of_pos (by simp) (by simp) fun i => ?_
    fin_cases i <;> norm_num
  have h1mR_pd : (1 - R).PosDef := by
    have h_eq : 1 - R = spectralMat (1 : Matrix (Fin 2) (Fin 2) ℝ) ![2 / 3, 1 / 3] := by
      rw [h1mR]; ext i j; fin_cases i <;> fin_cases j <;> simp [spectralMat]
    rw [h_eq]
    refine spectral_mat_pos_def_of_pos (by simp) (by simp) fun i => ?_
    fin_cases i <;> norm_num
  have hR_inv : R⁻¹ = !![(3 : ℝ), 0; 0, 3 / 2] := by
    have hl : R⁻¹ * R = 1 := inv_mul_self_of_pos_def hR_pd
    have hmul : R * !![(3 : ℝ), 0; 0, 3 / 2] = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [R, Matrix.mul_apply, Fin.sum_univ_two]
    calc
      R⁻¹ = R⁻¹ * (R * !![(3 : ℝ), 0; 0, 3 / 2]) := by rw [hmul, mul_one]
      _ = (R⁻¹ * R) * !![(3 : ℝ), 0; 0, 3 / 2] := by rw [mul_assoc]
      _ = !![(3 : ℝ), 0; 0, 3 / 2] := by rw [hl, one_mul]
  have h1mR_inv : (1 - R)⁻¹ = !![(3 / 2 : ℝ), 0; 0, 3] := by
    have hl : (1 - R)⁻¹ * (1 - R) = 1 := inv_mul_self_of_pos_def h1mR_pd
    have hmul : (1 - R) * !![(3 / 2 : ℝ), 0; 0, 3] = 1 := by
      rw [h1mR]
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [Matrix.mul_apply, Fin.sum_univ_two]
    calc
      (1 - R)⁻¹ = (1 - R)⁻¹ * ((1 - R) * !![(3 / 2 : ℝ), 0; 0, 3]) := by rw [hmul, mul_one]
      _ = ((1 - R)⁻¹ * (1 - R)) * !![(3 / 2 : ℝ), 0; 0, 3] := by rw [mul_assoc]
      _ = !![(3 / 2 : ℝ), 0; 0, 3] := by rw [hl, one_mul]
  have hne : R ≠ (1 / 2 : ℝ) • 1 := by
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
    norm_num [R] at h00
  have hval : pauliSkewness R U U U = -(189 / 4 : ℝ) := by
    unfold pauliSkewness skewnessTensorRaw
    rw [hR_inv, h1mR_inv]
    simp [U, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    norm_num
  refine ⟨R, U, U, U, ⟨hR_pd, h1mR_pd⟩, hne, hval, ?_⟩
  rw [hval]
  norm_num

end Order3AmariSkewness

-- ============================================================================
-- Section 5: Trap T16 Non-Commutativity Witnesses & Axiom Audit
-- ============================================================================

section NoncommutativityWitnesses

/-- Non-commuting pair of Pauli-interior density matrices in `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem pauli_interior_noncomm_witness :
    ∃ R₁ R₂ : Matrix (Fin 2) (Fin 2) ℝ,
      IsPauliInterior R₁ ∧ IsPauliInterior R₂ ∧ R₁ * R₂ ≠ R₂ * R₁ := by
  let R₁ : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 3, 0; 0, 2 / 3]
  let U : Matrix (Fin 2) (Fin 2) ℝ :=
    !![(3 / 5 : ℝ), -(4 / 5); 4 / 5, 3 / 5]
  have hUUt : U * Uᵀ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [U, Matrix.mul_apply, Fin.sum_univ_two]
  have hUtU : Uᵀ * U = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [U, Matrix.mul_apply, Fin.sum_univ_two]
  let R₂ : Matrix (Fin 2) (Fin 2) ℝ := spectralMat U ![1 / 4, 3 / 4]
  have hR₁_pd : R₁.PosDef := by
    have h_eq : R₁ = spectralMat (1 : Matrix (Fin 2) (Fin 2) ℝ) ![1 / 3, 2 / 3] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [R₁, spectralMat]
    rw [h_eq]
    refine spectral_mat_pos_def_of_pos (by simp) (by simp) fun i => ?_
    fin_cases i <;> norm_num
  have h1mR₁_pd : (1 - R₁).PosDef := by
    have h_eq : 1 - R₁ = spectralMat (1 : Matrix (Fin 2) (Fin 2) ℝ) ![2 / 3, 1 / 3] := by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [R₁, spectralMat]
    rw [h_eq]
    refine spectral_mat_pos_def_of_pos (by simp) (by simp) fun i => ?_
    fin_cases i <;> norm_num
  have hR₂_pd : R₂.PosDef := by
    refine spectral_mat_pos_def_of_pos hUUt hUtU fun i => ?_
    fin_cases i <;> norm_num
  have h1mR₂_pd : (1 - R₂).PosDef := by
    have h_eq : 1 - R₂ = spectralMat U (fun i => 1 - (![1 / 4, 3 / 4] : Fin 2 → ℝ) i) := by
      dsimp [R₂]
      rw [← spectral_mat_one U hUUt, spectral_mat_sub]
    rw [h_eq]
    refine spectral_mat_pos_def_of_pos hUUt hUtU fun i => ?_
    fin_cases i <;> norm_num
  have hR₂_val : R₂ = !![(57 / 100 : ℝ), -(24 / 100); -(24 / 100), 43 / 100] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      (dsimp only [R₂, spectralMat, U]
       simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
         Matrix.of_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
         Matrix.cons_val_fin_one]
       norm_num)
  refine ⟨R₁, R₂, ⟨hR₁_pd, h1mR₁_pd⟩, ⟨hR₂_pd, h1mR₂_pd⟩, ?_⟩
  rw [hR₂_val]
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) h
  norm_num [R₁, Matrix.mul_apply, Fin.sum_univ_two] at h01

/-- Explicit Trap T16 non-commutativity witness on `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem mat2_real_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A :=
  InfoGeometry.PureMath.ErlangenLogPotentialOrder01.mat2_real_noncomm_witness

/-- Explicit Trap T16 non-commutativity witness on `Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ`. -/
theorem mat_n_plus_two_real_noncomm_witness (n : ℕ) :
    ∃ A B : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ, A * B ≠ B * A :=
  InfoGeometry.PureMath.ErlangenLogPotentialOrder01.mat_n_plus_two_real_noncomm_witness n

end NoncommutativityWitnesses

section AxiomAudit

#print axioms is_pauli_interior_andreev_equator
#print axioms pauli_interior_prod_pos_def
#print axioms pauli_phi_eq_sum_neg_log_det
#print axioms pauli_phi_particle_hole_symm
#print axioms pauli_phi_andreev_equator_val
#print axioms pauli_phi_ge_andreev_equator
#print axioms pauli_phi_eq_andreev_equator_iff
#print axioms pauli_horizon_idempotent_det_zero
#print axioms pauli_horizon_boundary_involution
#print axioms pauli_phi_tendsto_at_top_zero
#print axioms pauli_phi_tendsto_at_top_one
#print axioms pauli_grad_clm_apply
#print axioms has_fderiv_at_pauli_phi
#print axioms fderiv_pauli_phi_apply
#print axioms pauli_grad_andreev_equator_zero
#print axioms pauli_grad_logit_bridge
#print axioms pauli_hessian_clm_apply
#print axioms has_fderiv_at_grad_pauli_phi
#print axioms pauli_hessian_symm
#print axioms pauli_hessian_pos
#print axioms pauli_hessian_commuting_slice
#print axioms pauli_hessian_andreev_equator
#print axioms pauli_hessian_noncomm_separation_witness
#print axioms has_deriv_at_pauli_hessian
#print axioms pauli_skewness_totally_symmetric
#print axioms pauli_skewness_particle_hole_antisymm
#print axioms pauli_skewness_andreev_equator_zero
#print axioms pauli_skewness_off_equator_nonzero_witness
#print axioms pauli_interior_noncomm_witness
#print axioms mat2_real_noncomm_witness
#print axioms mat_n_plus_two_real_noncomm_witness

end AxiomAudit

end InfoGeometry.Synthesis.PauliDikinLogPotentialOrders0To3

end noncomputable section
