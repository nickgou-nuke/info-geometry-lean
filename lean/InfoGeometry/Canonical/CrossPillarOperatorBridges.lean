/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.OperatorAlgebra.PeirceDefectBridge
import InfoGeometry.OperatorAlgebra.KreinSchurAndHalmosDilation
import InfoGeometry.OperatorAlgebra.CStarModuleKSGNS
import InfoGeometry.Canonical.ComplexMatrixTomitaCommutantDuality
import InfoGeometry.Modular.ConnesCocycle
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import InfoGeometry.Modular.SchrodingerGKSLFlowBridge
import InfoGeometry.Canonical.BostConnesFullKMSMasterArchitectureCapstone
import InfoGeometry.Canonical.SouriauBostConnesTransition
import InfoGeometry.Canonical.SouriauNeebWeinsteinFoliationBridge
import InfoGeometry.Categorical.AgentTraceMarkovBridge

/-!
# Cross-Pillar Operator Bridges

Connects five distinct repository pillars directly into the canonical operator-algebra
and categorical backbone without duplicating carriers or conflating mathematical domains:

1. **Bridge A (Peirce Defect Backbone ↔ Halmos/Julia Unitary Dilation & Feshbach Corners):**
   Identifies the Peirce even/odd grading and boundary quadratic term `genV` under the
   upper-block orthogonal projection `upperBlockProj := blockCLM 1 0 0 0` on
   `WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)`. For any Hilbert contraction `‖T‖ ≤ 1`,
   `genV` of `juliaOp T` and `halmosDilation T` computes the exact defect operator terms,
   and two-sided Feshbach corner support `(1 - P) R = R`, `R P = R` yields `genV P (P + R) (P + R) = 0`.
2. **Bridge B (Tomita–Connes Modular Flow ↔ Zero-Dissipation Schrödinger GKSL Flow):**
   Proves by ODE differentiation and `gkslFlow_unique_of_ode` that the matrix Tomita modular
   flow `matrixModularFlow H hH t X` equals `gkslFlow (-H) Fin.elim0 t X`, yielding trace
   conservation and GKSL intertwining for `matrixConnesCocycle`.
3. **Bridge C (Bost–Connes Arithmetic Modular Phase ↔ Operator Modular Flow & Gibbs Trace):**
   Realizes the finite-cutoff logarithmic Hamiltonian `bcHamiltonian N` as an explicit
   Hermitian matrix whose modular flow entry `(i, j)` equals `monomialFlowPhase` and whose
   Gibbs density trace equals the finite Dirichlet partial sum bounded by `dirichletSeriesBC β`.
4. **Bridge D (Deterministic Agent Trace Markov Channels ↔ Souriau–Gibbs Exponential Family):**
   Transports finite Souriau–Gibbs equilibrium distributions on `Fin m` through
   `AgentTraceMarkovBridge.traceKernel`, combining Souriau–Koszul–Fisher variance positivity
   with Fisher metric contraction and Csiszár `f`-divergence Data Processing Inequality.
5. **Bridge E (CPTP Channels ↔ KSGNS Stinespring Correspondence):**
   Packages unitary conjugacy as a completely positive map, proves the modular-flow time
   slice is unital and trace-preserving, and identifies the KSGNS cyclic expectation of that
   CPTP channel with the zero-dissipation Schrödinger–GKSL orbit.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Canonical.CrossPillarOperatorBridges

/-! ## Bridge A: Peirce Defect Backbone ↔ Krein/Halmos Unitary Dilation -/

section BridgeA_PeirceHalmos

open InfoGeometry.OperatorAlgebra.PeirceSpine
open InfoGeometry.OperatorAlgebra.PeirceDefectBridge
open InfoGeometry.OperatorAlgebra.KreinSchurAndHalmosDilation
open InfoGeometry.Core.IdempotentGraphGrassmannian

section BlockPeirce

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Upper-block orthogonal projection `[[1, 0], [0, 0]]` on `WithLp 2 (H × H)`. -/
def upperBlockProj : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H) := blockCLM 1 0 0 0

lemma upperBlockProj_idempotent : (upperBlockProj (H := H)) * upperBlockProj = upperBlockProj := by
  simp [upperBlockProj, blockCLM_mul]

lemma one_sub_upperBlockProj :
    (1 : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) - upperBlockProj = blockCLM 0 0 0 1 := by
  rw [← blockCLM_one, upperBlockProj, blockCLM_sub]; simp

lemma upperBlockProj_star [CompleteSpace H] : star (upperBlockProj (H := H)) = upperBlockProj := by
  simp [upperBlockProj, blockCLM_star]

/-- Exact block-matrix decomposition of `evenGrade`, `oddGrade`, and `genV` with respect to
`upperBlockProj`. -/
theorem peirce_oddGrade_blockCLM (A B C D : H →L[ℂ] H) :
    evenGrade upperBlockProj (blockCLM A B C D) = blockCLM A 0 0 D ∧
      oddGrade upperBlockProj (blockCLM A B C D) = blockCLM 0 B C 0 ∧
      genV upperBlockProj (blockCLM A B C D) (blockCLM A B C D) = blockCLM (B * C) 0 0 (C * B) := by
  have hEven : evenGrade upperBlockProj (blockCLM A B C D) = blockCLM A 0 0 D := by
    rw [evenGrade, one_sub_upperBlockProj, upperBlockProj]; simp [blockCLM_mul, blockCLM_add]
  have hOdd : oddGrade upperBlockProj (blockCLM A B C D) = blockCLM 0 B C 0 := by
    rw [oddGrade, one_sub_upperBlockProj, upperBlockProj]; simp [blockCLM_mul, blockCLM_add]
  have hGenV : genV upperBlockProj (blockCLM A B C D) (blockCLM A B C D) = blockCLM (B * C) 0 0 (C * B) := by
    rw [← oddGrade_square_eq_genV upperBlockProj (blockCLM A B C D) upperBlockProj_idempotent, hOdd, blockCLM_mul]; simp
  exact ⟨hEven, hOdd, hGenV⟩

end BlockPeirce

section ContractionPeirce

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- For any Hilbert contraction `‖T‖ ≤ 1`, the Peirce defect `genV` of `juliaOp T` equals
`blockCLM (-(T * star T)) 0 0 (-(star T * T))` and complements `(evenGrade upperBlockProj (juliaOp T))^2` to `1`. -/
theorem juliaOp_peirce_genV_and_unitarity {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1) :
    genV upperBlockProj (juliaOp T) (juliaOp T) = blockCLM (-(T * star T)) 0 0 (-(star T * T)) ∧
      evenGrade upperBlockProj (juliaOp T) * evenGrade upperBlockProj (juliaOp T) -
          genV upperBlockProj (juliaOp T) (juliaOp T) = 1 := by
  obtain ⟨hEven, _, hGenV⟩ := peirce_oddGrade_blockCLM (defectOp (star T)) T (-star T) (defectOp T)
  have hGenV' : genV upperBlockProj (juliaOp T) (juliaOp T) = blockCLM (-(T * star T)) 0 0 (-(star T * T)) := by
    change genV upperBlockProj (juliaOp T) (juliaOp T) = blockCLM (T * (-star T)) 0 0 ((-star T) * T) at hGenV
    simpa [mul_neg, neg_mul] using hGenV
  refine ⟨hGenV', ?_⟩
  change evenGrade upperBlockProj (juliaOp T) = blockCLM (defectOp (star T)) 0 0 (defectOp T) at hEven
  rw [hEven, hGenV', blockCLM_mul]; simp only [mul_zero, zero_mul, add_zero]
  rw [defectOp_star_sq hT, defectOp_sq hT, blockCLM_sub]
  simp only [sub_neg_eq_add, sub_add_cancel, sub_zero, zero_add]; exact blockCLM_one (H := H)

/-- For a self-adjoint Hilbert contraction `‖T‖ ≤ 1`, `star T = T`, `genV` of `halmosDilation T` is `1 - T^2`. -/
theorem halmosDilation_selfAdjoint_peirce_genV {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1) (hsa : star T = T) :
    genV upperBlockProj (halmosDilation T) (halmosDilation T) = blockCLM (1 - T * T) 0 0 (1 - T * T) := by
  obtain ⟨_, _, hGenV⟩ := peirce_oddGrade_blockCLM T (defectOp (star T)) (defectOp T) (-star T)
  change genV upperBlockProj (halmosDilation T) (halmosDilation T) =
    blockCLM (defectOp (star T) * defectOp T) 0 0 (defectOp T * defectOp (star T)) at hGenV
  rw [hGenV, hsa, defectOp_sq hT, hsa]

/-- For a self-adjoint Hilbert contraction, `genV` of `halmosDilation T` vanishes iff `T * T = 1`. -/
theorem halmosDilation_selfAdjoint_peirce_genV_eq_zero_iff {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1) (hsa : star T = T) :
    genV upperBlockProj (halmosDilation T) (halmosDilation T) = 0 ↔ T * T = 1 := by
  rw [halmosDilation_selfAdjoint_peirce_genV hT hsa, ← blockCLM_zero]
  exact ⟨fun h => (sub_eq_zero.mp (blockCLM_inj h).1).symm, fun h => by rw [h, sub_self]⟩

/-- Two-sided Feshbach corner support `(1 - P) R = R`, `R P = R` forces `oddGrade P (P + R) = R` and `genV = 0`. -/
theorem twoSided_feshbach_peirce_genV_zero {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (P R : K →L[ℂ] K) (hP : P * P = P) (hleft : (1 - P) * R = R) (hright : R * P = R) :
    oddGrade P (P + R) = R ∧ genV P (P + R) (P + R) = 0 := by
  have hPR : P * R = 0 := by calc P * R = R - (1 - P) * R := by noncomm_ring
    _ = 0 := by rw [hleft, sub_self]
  have h1P_P : (1 - P) * P = 0 := by noncomm_ring [hP]
  have hP_1P : P * (1 - P) = 0 := by noncomm_ring [hP]
  have hOdd : oddGrade P (P + R) = R := by
    simp only [oddGrade, mul_add, add_mul]; rw [h1P_P, zero_mul, hP, hP_1P, hPR, zero_mul, hleft, hright]; simp
  exact ⟨hOdd, by rw [← oddGrade_square_eq_genV P (P + R) hP, hOdd]; exact (twoSided_corner_idempotent_clm P R hP hleft hright).1⟩

end ContractionPeirce

end BridgeA_PeirceHalmos

/-! ## Bridge B: Tomita–Connes Modular Flow ↔ Zero-Dissipation GKSL Flow -/

section BridgeB_ModularGKSL

open Matrix
open scoped Matrix.Norms.L2Operator
open InfoGeometry.Modular.ConnesCocycle
open InfoGeometry.Canonical.ComplexMatrixTomitaCommutantDuality
open InfoGeometry.Modular.SchrodingerGKSL
open InfoGeometry.Modular.SchrodingerGKSLFlowBridge

private lemma herm_smul_real_eq {n : ℕ} {H : HSMat n} (hH : H.IsHermitian) (c : ℂ) (hc : star c = c) :
    (c • H)ᴴ = c • H := by rw [Matrix.conjTranspose_smul, hH.eq, show star c = c from hc]

/-- Exponential density factor `r = exp((1/2) H)`, `rInv = exp(-(1/2) H)` for `H.IsHermitian`. -/
def expDensityFactor {n : ℕ} (H : HSMat n) (hH : H.IsHermitian) : PositiveComplexDensityFactor n where
  r := NormedSpace.exp ((1 / 2 : ℂ) • H)
  rInv := NormedSpace.exp ((-(1 / 2 : ℂ)) • H)
  r_herm := by rw [← Matrix.exp_conjTranspose]; exact congrArg NormedSpace.exp (herm_smul_real_eq hH _ (by simp))
  rInv_herm := by rw [← Matrix.exp_conjTranspose]; exact congrArg NormedSpace.exp (herm_smul_real_eq hH _ (by simp))
  r_mul_rInv := by
    have hc : Commute ((1 / 2 : ℂ) • H) ((-(1 / 2 : ℂ)) • H) := ((Commute.refl H).smul_left _).smul_right _
    rw [← Matrix.exp_add_of_commute _ _ hc, ← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero]
  rInv_mul_r := by
    have hc : Commute ((-(1 / 2 : ℂ)) • H) ((1 / 2 : ℂ) • H) := ((Commute.refl H).smul_left _).smul_right _
    rw [← Matrix.exp_add_of_commute _ _ hc, ← add_smul, neg_add_cancel, zero_smul, NormedSpace.exp_zero]

theorem expDensityFactor_rho {n : ℕ} (H : HSMat n) (hH : H.IsHermitian) :
    (expDensityFactor H hH).rho = NormedSpace.exp H := by
  change NormedSpace.exp ((1 / 2 : ℂ) • H) * NormedSpace.exp ((1 / 2 : ℂ) • H) = NormedSpace.exp H
  rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul]; norm_num

/-- One-parameter unitary group `exp(i t H)` in `unitary (HSMat n)`. -/
def matrixModUnitary {n : ℕ} (H : HSMat n) (hH : H.IsHermitian) (t : ℝ) : unitary (HSMat n) :=
  ⟨NormedSpace.exp ((Complex.I * (t : ℂ)) • H), by
    have hstar : star (NormedSpace.exp ((Complex.I * (t : ℂ)) • H)) = NormedSpace.exp ((-(Complex.I * (t : ℂ))) • H) := by
      change (NormedSpace.exp ((Complex.I * (t : ℂ)) • H))ᴴ = _
      rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hH.eq]; simp [star_mul, mul_comm]
    have hc : Commute ((-(Complex.I * (t : ℂ))) • H) ((Complex.I * (t : ℂ)) • H) := ((Commute.refl H).smul_left _).smul_right _
    rw [Unitary.mem_iff, hstar, ← Matrix.exp_add_of_commute _ _ hc, ← Matrix.exp_add_of_commute _ _ hc.symm,
      ← add_smul, ← add_smul, neg_add_cancel, add_neg_cancel, zero_smul, NormedSpace.exp_zero]; exact ⟨rfl, rfl⟩⟩

private lemma matrixModUnitary_add {n : ℕ} (H : HSMat n) (hH : H.IsHermitian) (s t : ℝ) :
    matrixModUnitary H hH (s + t) = matrixModUnitary H hH s * matrixModUnitary H hH t := by
  ext i j
  change (NormedSpace.exp ((Complex.I * ((s + t : ℝ) : ℂ)) • H)) i j =
    (NormedSpace.exp ((Complex.I * (s : ℂ)) • H) * NormedSpace.exp ((Complex.I * (t : ℂ)) • H)) i j
  have hc : Commute ((Complex.I * (s : ℂ)) • H) ((Complex.I * (t : ℂ)) • H) := ((Commute.refl H).smul_left _).smul_right _
  rw [← Matrix.exp_add_of_commute _ _ hc, ← add_smul]; simp [mul_add]

private lemma matrixModUnitary_coe_star {n : ℕ} (H : HSMat n) (hH : H.IsHermitian) (t : ℝ) :
    star (matrixModUnitary H hH t : HSMat n) = (matrixModUnitary H hH (-t) : HSMat n) := by
  ext i j; change (NormedSpace.exp ((Complex.I * (t : ℂ)) • H))ᴴ i j = (NormedSpace.exp ((Complex.I * ((-t : ℝ) : ℂ)) • H)) i j
  rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hH.eq]; simp [star_mul, mul_comm]

private lemma matrixModUnitary_coe_neg_mul {n : ℕ} (H : HSMat n) (hH : H.IsHermitian) (t : ℝ) :
    (matrixModUnitary H hH (-t) : HSMat n) * (matrixModUnitary H hH t : HSMat n) = 1 := by
  change ((matrixModUnitary H hH (-t) * matrixModUnitary H hH t : unitary (HSMat n)) : HSMat n) = 1
  rw [← matrixModUnitary_add, neg_add_cancel]; ext i j; simp [matrixModUnitary]

/-- Matrix Tomita modular automorphism flow `σ_t^H(X) = exp(i t H) X exp(-i t H)`. -/
def matrixModularFlow {n : ℕ} (H : HSMat n) (hH : H.IsHermitian) : ModularFlow ℂ (HSMat n) where
  toFun t := (Unitary.conjStarAlgAut ℂ (HSMat n) (matrixModUnitary H hH t)).toStarAlgHom
  map_zero := by ext1 X; simp [matrixModUnitary]
  map_add s t X := by
    change (Unitary.conjStarAlgAut ℂ (HSMat n) (matrixModUnitary H hH (s + t))) X =
      (Unitary.conjStarAlgAut ℂ (HSMat n) (matrixModUnitary H hH s)) ((Unitary.conjStarAlgAut ℂ (HSMat n) (matrixModUnitary H hH t)) X)
    rw [matrixModUnitary_add, Unitary.conjStarAlgAut_mul_apply]

theorem matrixModularFlow_apply {n : ℕ} (H : HSMat n) (hH : H.IsHermitian) (t : ℝ) (X : HSMat n) :
    matrixModularFlow H hH t X = NormedSpace.exp ((Complex.I * (t : ℂ)) • H) * X * NormedSpace.exp ((-(Complex.I * (t : ℂ))) • H) := by
  change (matrixModUnitary H hH t : HSMat n) * X * star (matrixModUnitary H hH t : HSMat n) = _
  rw [matrixModUnitary_coe_star]; simp [matrixModUnitary]

/-- Connes Radon–Nikodym 1-cocycle `u_t = exp(i t H₂) exp(-i t H₁)` comparing `H₁` and `H₂`. -/
def matrixConnesCocycle {n : ℕ} (H₁ H₂ : HSMat n) (h₁ : H₁.IsHermitian) (h₂ : H₂.IsHermitian) :
    ConnesOneCocycle (matrixModularFlow H₁ h₁) where
  u t := (matrixModUnitary H₂ h₂ t : HSMat n) * (matrixModUnitary H₁ h₁ (-t) : HSMat n)
  cocycle_id s t := by
    have hU2 : (matrixModUnitary H₂ h₂ (s + t) : HSMat n) = (matrixModUnitary H₂ h₂ s : HSMat n) * (matrixModUnitary H₂ h₂ t : HSMat n) := by rw [matrixModUnitary_add]; rfl
    have hU1 : (matrixModUnitary H₁ h₁ (-(s + t)) : HSMat n) = (matrixModUnitary H₁ h₁ (-t) : HSMat n) * (matrixModUnitary H₁ h₁ (-s) : HSMat n) := by rw [neg_add_rev, matrixModUnitary_add]; rfl
    change _ = _ * ((Unitary.conjStarAlgAut ℂ (HSMat n) (matrixModUnitary H₁ h₁ s)) _)
    rw [hU2, hU1, Unitary.conjStarAlgAut_apply, matrixModUnitary_coe_star]; simp only [mul_assoc]
    rw [← mul_assoc (matrixModUnitary H₁ h₁ (-s) : HSMat n), matrixModUnitary_coe_neg_mul H₁ h₁ s, one_mul]
  cocycle_zero := by simp [matrixModUnitary]
  unitary_left t := by
    rw [star_mul, matrixModUnitary_coe_star, matrixModUnitary_coe_star, neg_neg, mul_assoc (matrixModUnitary H₂ h₂ t : HSMat n),
      ← mul_assoc (matrixModUnitary H₁ h₁ (-t) : HSMat n), matrixModUnitary_coe_neg_mul H₁ h₁ t, one_mul]; simpa using matrixModUnitary_coe_neg_mul H₂ h₂ (-t)
  unitary_right t := by
    rw [star_mul, matrixModUnitary_coe_star, matrixModUnitary_coe_star, neg_neg, mul_assoc (matrixModUnitary H₁ h₁ t : HSMat n),
      ← mul_assoc (matrixModUnitary H₂ h₂ (-t) : HSMat n), matrixModUnitary_coe_neg_mul H₂ h₂ t, one_mul]; simpa using matrixModUnitary_coe_neg_mul H₁ h₁ (-t)

theorem matrixConnesCocycle_intertwines {n : ℕ} (H₁ H₂ : HSMat n) (h₁ : H₁.IsHermitian) (h₂ : H₂.IsHermitian) (t : ℝ) (X : HSMat n) :
    matrixModularFlow H₂ h₂ t X * (matrixConnesCocycle H₁ H₂ h₁ h₂).u t = (matrixConnesCocycle H₁ H₂ h₁ h₂).u t * matrixModularFlow H₁ h₁ t X := by
  change ((matrixModUnitary H₂ h₂ t : HSMat n) * X * star (matrixModUnitary H₂ h₂ t : HSMat n)) * ((matrixModUnitary H₂ h₂ t : HSMat n) * (matrixModUnitary H₁ h₁ (-t) : HSMat n)) =
    ((matrixModUnitary H₂ h₂ t : HSMat n) * (matrixModUnitary H₁ h₁ (-t) : HSMat n)) * ((matrixModUnitary H₁ h₁ t : HSMat n) * X * star (matrixModUnitary H₁ h₁ t : HSMat n))
  rw [matrixModUnitary_coe_star, matrixModUnitary_coe_star]; simp only [mul_assoc]
  rw [← mul_assoc (matrixModUnitary H₂ h₂ (-t) : HSMat n), matrixModUnitary_coe_neg_mul H₂ h₂ t, one_mul, ← mul_assoc (matrixModUnitary H₁ h₁ (-t) : HSMat n), matrixModUnitary_coe_neg_mul H₁ h₁ t, one_mul]

private lemma hasDerivAt_matrix_exp_smul (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (c : ℂ) (t : ℝ)
    (hright : Bool) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp ((c * (s : ℂ)) • A))
      (if hright then NormedSpace.exp ((c * (t : ℂ)) • A) * (c • A)
       else (c • A) * NormedSpace.exp ((c * (t : ℂ)) • A)) t := by
  have hsmul (u : ℝ) : u • (c • A) = (c * (u : ℂ)) • A := by
    ext i j; simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]; ring
  have hfun : (fun u : ℝ => NormedSpace.exp (u • (c • A))) =
      (fun s : ℝ => NormedSpace.exp ((c * (s : ℂ)) • A)) := by
    funext u; rw [hsmul u]
  cases hright
  · have h := hasDerivAt_exp_smul_const' (𝔸 := Matrix (Fin n) (Fin n) ℂ) (𝕂 := ℝ) (c • A) t
    rw [hfun, hsmul t] at h; exact h
  · have h := hasDerivAt_exp_smul_const (𝔸 := Matrix (Fin n) (Fin n) ℂ) (𝕂 := ℝ) (c • A) t
    rw [hfun, hsmul t] at h; exact h

/-- `matrixModularFlow H hH t X` solves the zero-dissipation Schrödinger–GKSL ODE for `-H`. -/
theorem hasDerivAt_matrixModularFlow {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ)
    (hH : H.IsHermitian) (X : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => matrixModularFlow H hH s X)
      (schrodingerLindbladian (-H) (Fin.elim0 : Fin 0 → Matrix (Fin n) (Fin n) ℂ)
        (matrixModularFlow H hH t X)) t := by
  let L : ℝ → Matrix (Fin n) (Fin n) ℂ :=
    fun s => NormedSpace.exp ((Complex.I * (s : ℂ)) • H)
  let R : ℝ → Matrix (Fin n) (Fin n) ℂ :=
    fun s => NormedSpace.exp (((-Complex.I) * (s : ℂ)) • H)
  have hL : HasDerivAt L ((Complex.I • H) * L t) t :=
    hasDerivAt_matrix_exp_smul n H Complex.I t false
  have hR : HasDerivAt R (R t * (-Complex.I • H)) t :=
    hasDerivAt_matrix_exp_smul n H (-Complex.I) t true
  have hLX : HasDerivAt (fun s => L s * X) (((Complex.I • H) * L t) * X) t := hL.mul_const X
  have hLXR : HasDerivAt (fun s => L s * X * R s)
      (((Complex.I • H) * L t) * X * R t + (L t * X) * (R t * (-Complex.I • H))) t :=
    hLX.mul hR
  have hfun : (fun s : ℝ => L s * X * R s) = (fun s : ℝ => matrixModularFlow H hH s X) := by
    funext s; simp only [L, R, matrixModularFlow_apply]; congr 2; ring_nf
  rw [hfun] at hLXR
  have hval :
      ((Complex.I • H) * L t) * X * R t + (L t * X) * (R t * (-Complex.I • H)) =
        schrodingerLindbladian (-H) (Fin.elim0 : Fin 0 → Matrix (Fin n) (Fin n) ℂ)
          (matrixModularFlow H hH t X) := by
    have hY : L t * X * R t = matrixModularFlow H hH t X := by
      simp only [L, R, matrixModularFlow_apply]; congr 2; ring_nf
    have hLind :
        schrodingerLindbladian (-H) (Fin.elim0 : Fin 0 → Matrix (Fin n) (Fin n) ℂ)
            (matrixModularFlow H hH t X) =
          -Complex.I • ((-H) * matrixModularFlow H hH t X -
            matrixModularFlow H hH t X * (-H)) := by
      simp [schrodingerLindbladian, hamiltonianTerm, schrodingerDissipator]
    rw [hLind, ← hY]
    simp only [Matrix.smul_mul, Matrix.mul_smul, neg_smul, Matrix.neg_mul, Matrix.mul_neg,
      Matrix.mul_assoc]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hval] at hLXR
  exact hLXR

/-- The Tomita–Connes matrix modular flow is identically the zero-dissipation Schrödinger–GKSL
exponential flow `gkslFlow (-H) Fin.elim0`. -/
theorem matrixModularFlow_eq_gkslFlow_zeroDissipation {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ)
    (hH : H.IsHermitian) (t : ℝ) (X : Matrix (Fin n) (Fin n) ℂ) :
    matrixModularFlow H hH t X =
      gkslFlow (-H) (Fin.elim0 : Fin 0 → Matrix (Fin n) (Fin n) ℂ) t X :=
  congrFun (gkslFlow_unique_of_ode (-H) (Fin.elim0 : Fin 0 → Matrix (Fin n) (Fin n) ℂ) X
    (fun s => matrixModularFlow H hH s X) (fun s => hasDerivAt_matrixModularFlow H hH X s) (by simp)) t

/-- Real part of the matrix trace is conserved along `matrixModularFlow`. -/
theorem realTrace_matrixModularFlow {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ)
    (hH : H.IsHermitian) (t : ℝ) (X : Matrix (Fin n) (Fin n) ℂ) :
    (Matrix.trace (matrixModularFlow H hH t X)).re = (Matrix.trace X).re := by
  rw [matrixModularFlow_eq_gkslFlow_zeroDissipation]
  exact realTrace_gkslFlow (-H) (Fin.elim0 : Fin 0 → Matrix (Fin n) (Fin n) ℂ) X t

/-- Connes' Radon–Nikodym cocycle `matrixConnesCocycle H₁ H₂` intertwines zero-dissipation GKSL flows. -/
theorem matrixConnesCocycle_intertwines_gkslFlow {n : ℕ} (H₁ H₂ : Matrix (Fin n) (Fin n) ℂ)
    (h₁ : H₁.IsHermitian) (h₂ : H₂.IsHermitian) (t : ℝ) (X : Matrix (Fin n) (Fin n) ℂ) :
    gkslFlow (-H₂) (Fin.elim0 : Fin 0 → Matrix (Fin n) (Fin n) ℂ) t X * (matrixConnesCocycle H₁ H₂ h₁ h₂).u t =
      (matrixConnesCocycle H₁ H₂ h₁ h₂).u t * gkslFlow (-H₁) (Fin.elim0 : Fin 0 → Matrix (Fin n) (Fin n) ℂ) t X := by
  rw [← matrixModularFlow_eq_gkslFlow_zeroDissipation H₂ h₂ t X, ← matrixModularFlow_eq_gkslFlow_zeroDissipation H₁ h₁ t X]
  exact matrixConnesCocycle_intertwines H₁ H₂ h₁ h₂ t X

end BridgeB_ModularGKSL

/-! ## Bridge C: Bost–Connes Arithmetic Phase ↔ Operator Modular Flow & Cocycle -/

section BridgeC_BostConnesModular

open Matrix
open InfoGeometry.Canonical.ComplexMatrixTomitaCommutantDuality
open InfoGeometry.Canonical.FullKMSMaster
open InfoGeometry.Canonical.SouriauBostConnesTransition

/-- Finite-cutoff Bost–Connes logarithmic Hamiltonian `diag(log 1, log 2, ..., log N)`. -/
def bcHamiltonian (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal (fun k : Fin N => ((Real.log ((k.val + 1 : ℕ) : ℝ) : ℝ) : ℂ))

lemma bcHamiltonian_isHermitian (N : ℕ) : (bcHamiltonian N).IsHermitian := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [bcHamiltonian]
  · simp [bcHamiltonian, hij, Ne.symm hij]

lemma bcHamiltonian_smul_isHermitian (N : ℕ) (c : ℂ) (hc : star c = c) : (c • bcHamiltonian N).IsHermitian := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [bcHamiltonian, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.diagonal_apply, ↓reduceIte, smul_eq_mul, star_mul]
    change star ((Real.log ((i.val + 1 : ℕ) : ℝ) : ℝ) : ℂ) * star c = c * ((Real.log ((i.val + 1 : ℕ) : ℝ) : ℝ) : ℂ)
    rw [hc, Complex.star_def, Complex.conj_ofReal, mul_comm]
  · simp [bcHamiltonian, hij, Ne.symm hij]

private lemma smul_diagonal_eq {N : ℕ} (c : ℂ) (d : Fin N → ℂ) :
    c • Matrix.diagonal d = Matrix.diagonal (fun k => c * d k) := by
  ext i j; simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]; split_ifs <;> simp

lemma exp_diagonal_apply {N : ℕ} (d : Fin N → ℂ) (i j : Fin N) :
    (NormedSpace.exp (Matrix.diagonal d)) i j = if i = j then Complex.exp (d i) else 0 := by
  rw [Matrix.exp_diagonal]; simp [Matrix.diagonal_apply, Complex.exp_eq_exp_ℂ]

private lemma exp_smul_bcHamiltonian (N : ℕ) (c : ℂ) :
    NormedSpace.exp (c • bcHamiltonian N) =
      Matrix.diagonal (fun k : Fin N => Complex.exp (c * ((Real.log ((k.val + 1 : ℕ) : ℝ) : ℝ) : ℂ))) := by
  rw [bcHamiltonian, smul_diagonal_eq, Matrix.exp_diagonal]; congr 1; funext k; simp [Complex.exp_eq_exp_ℂ]

/-- On `M_N(ℂ)`, the modular flow of `bcHamiltonian N` acts entrywise by `monomialFlowPhase (i+1) (j+1) t`. -/
theorem matrixModularFlow_bcHamiltonian_entry (N : ℕ) (t : ℝ) (X : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) :
    matrixModularFlow (bcHamiltonian N) (bcHamiltonian_isHermitian N) t X i j =
      monomialFlowPhase ⟨i.val + 1, Nat.succ_pos _⟩ ⟨j.val + 1, Nat.succ_pos _⟩ t * X i j := by
  rw [matrixModularFlow_apply, exp_smul_bcHamiltonian, exp_smul_bcHamiltonian, Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [monomialFlowPhase]; rw [mul_right_comm _ (X i j) _, ← Complex.exp_add]
  congr 1; congr 1; simp only [PNat.mk_coe]; ring

/-- Gibbs density trace of `-(β : ℂ) • bcHamiltonian N` equals the Dirichlet partial sum `∑_{k < N} (k + 1)^{-β}`. -/
theorem trace_expDensityFactor_bcHamiltonian (N : ℕ) (β : ℝ) :
    Matrix.trace (expDensityFactor ((-(β : ℂ)) • bcHamiltonian N)
        (bcHamiltonian_smul_isHermitian N (-(β : ℂ)) (by simp))).rho =
      ∑ k : Fin N, (((((k.val + 1 : ℕ) : ℝ) ^ (-β)) : ℝ) : ℂ) := by
  rw [expDensityFactor_rho, exp_smul_bcHamiltonian, Matrix.trace_diagonal]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : (0 : ℝ) < ((k.val + 1 : ℕ) : ℝ) := by positivity
  rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp]; congr 1
  rw [Real.rpow_def_of_pos hk, mul_comm (-β) (Real.log ((k.val + 1 : ℕ) : ℝ))]

/-- For `1 < β`, the real trace of the finite-cutoff Bost–Connes Gibbs density is bounded by `dirichletSeriesBC β hβ`. -/
theorem re_trace_expDensityFactor_bcHamiltonian_le_dirichletSeriesBC (N : ℕ) (β : ℝ) (hβ : 1 < β) :
    (Matrix.trace (expDensityFactor ((-(β : ℂ)) • bcHamiltonian N)
        (bcHamiltonian_smul_isHermitian N (-(β : ℂ)) (by simp))).rho).re ≤ dirichletSeriesBC β hβ := by
  rw [trace_expDensityFactor_bcHamiltonian, Complex.re_sum]; simp only [Complex.ofReal_re]
  let S : Finset ℕ := (Finset.range N).image (fun k => k + 1)
  have hSumEq : (∑ k : Fin N, ((k.val + 1 : ℕ) : ℝ) ^ (-β)) = ∑ m ∈ S, (m : ℝ) ^ (-β) := by
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ (-β)) N]; symm
    refine Finset.sum_image ?_; intro a _ b _ hab; exact Nat.succ.inj hab
  rw [hSumEq]; have hHas := dirichletSeriesBC_hasSum β hβ; rw [← hHas.tsum_eq]
  exact hHas.summable.sum_le_tsum S (fun n _ => Real.rpow_nonneg (Nat.cast_nonneg n) _)

/-- The Connes Radon–Nikodym cocycle comparing two inverse temperatures `β₁, β₂` on
`bcHamiltonian N` is diagonal with exact relative phase `(k+1)^{i t (β₁ - β₂)}`. -/
theorem matrixConnesCocycle_bcHamiltonian_entry (N : ℕ) (β₁ β₂ t : ℝ) (i j : Fin N) :
    (matrixConnesCocycle ((-(β₁ : ℂ)) • bcHamiltonian N) ((-(β₂ : ℂ)) • bcHamiltonian N)
        (bcHamiltonian_smul_isHermitian N (-(β₁ : ℂ)) (by simp))
        (bcHamiltonian_smul_isHermitian N (-(β₂ : ℂ)) (by simp))).u t i j =
      if i = j then
        Complex.exp (Complex.I * (t : ℂ) * ((β₁ - β₂ : ℝ) : ℂ) *
          ((Real.log ((i.val + 1 : ℕ) : ℝ) : ℝ) : ℂ))
      else 0 := by
  change ((matrixModUnitary ((-(β₂ : ℂ)) • bcHamiltonian N)
      (bcHamiltonian_smul_isHermitian N (-(β₂ : ℂ)) (by simp)) t : Matrix (Fin N) (Fin N) ℂ) *
    (matrixModUnitary ((-(β₁ : ℂ)) • bcHamiltonian N)
      (bcHamiltonian_smul_isHermitian N (-(β₁ : ℂ)) (by simp)) (-t) : Matrix (Fin N) (Fin N) ℂ)) i j = _
  have h2 :
      (matrixModUnitary ((-(β₂ : ℂ)) • bcHamiltonian N)
          (bcHamiltonian_smul_isHermitian N (-(β₂ : ℂ)) (by simp)) t : Matrix (Fin N) (Fin N) ℂ) =
        Matrix.diagonal (fun k : Fin N => Complex.exp
          (((Complex.I * (t : ℂ)) * (-(β₂ : ℂ))) * ((Real.log ((k.val + 1 : ℕ) : ℝ) : ℝ) : ℂ))) := by
    change NormedSpace.exp ((Complex.I * (t : ℂ)) • ((-(β₂ : ℂ)) • bcHamiltonian N)) = _
    rw [smul_smul, exp_smul_bcHamiltonian]
  have h1 :
      (matrixModUnitary ((-(β₁ : ℂ)) • bcHamiltonian N)
          (bcHamiltonian_smul_isHermitian N (-(β₁ : ℂ)) (by simp)) (-t) : Matrix (Fin N) (Fin N) ℂ) =
        Matrix.diagonal (fun k : Fin N => Complex.exp
          (((Complex.I * ((-t : ℝ) : ℂ)) * (-(β₁ : ℂ))) * ((Real.log ((k.val + 1 : ℕ) : ℝ) : ℝ) : ℂ))) := by
    change NormedSpace.exp ((Complex.I * ((-t : ℝ) : ℂ)) • ((-(β₁ : ℂ)) • bcHamiltonian N)) = _
    rw [smul_smul, exp_smul_bcHamiltonian]
  rw [h2, h1, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
  split_ifs with hij
  · rw [← Complex.exp_add]; congr 1; push_cast; ring
  · rfl

end BridgeC_BostConnesModular

/-! ## Bridge D: Agent Trace Markov Channels ↔ Souriau–Gibbs Exponential Family -/

section BridgeD_AgentSouriauMarkov

open InfoGeometry.Categorical.MarkovCategoryAndColimitInformation
open InfoGeometry.Categorical.AgentTraceMarkovBridge
open InfoGeometry.Canonical.SouriauNeebWeinsteinFoliationBridge
open InfoGeometry.Epistemology.ChentsovMetricInvariance
open InfoGeometry.InformationGeometry.CsiszarAlphaDivergenceAndChentsovMonotonicity
open SelfReference.AgentTraceCategory

/-- Finite Souriau–Gibbs equilibrium distribution `q_i = exp(-β e_i) / Z(β)` on `Fin m` (`m > 0`). -/
def souriauGibbsProb {m : ℕ} (hm : 0 < m) (e : Fin m → ℝ) (β : ℝ) : ProbInterior (Fin m) :=
  let Z : ℝ := ∑ j : Fin m, Real.exp (-β * e j)
  have hZpos : 0 < Z := lt_of_lt_of_le (Real.exp_pos _)
    (Finset.single_le_sum (fun j _ => (Real.exp_pos (-β * e j)).le) (Finset.mem_univ ⟨0, hm⟩))
  { p := fun i => Real.exp (-β * e i) / Z
    pos := fun i => div_pos (Real.exp_pos _) hZpos
    sum_one := by rw [← Finset.sum_div]; exact div_self hZpos.ne' }

/-- Pullback of a Souriau–Gibbs equilibrium distribution along an equivalence `φ : A.State ≃ Fin m`. -/
def souriauGibbsStateProb {m : ℕ} (hm : 0 < m) (A : SelfReference.Agent.{0}) [Fintype A.State]
    (φ : A.State ≃ Fin m) (e : Fin m → ℝ) (β : ℝ) : ProbInterior A.State where
  p s := (souriauGibbsProb hm e β).p (φ s)
  pos s := (souriauGibbsProb hm e β).pos (φ s)
  sum_one := by rw [Equiv.sum_comp φ (souriauGibbsProb hm e β).p]; exact (souriauGibbsProb hm e β).sum_one

/-- For any finite deterministic agent `A` with state equivalence `φ : A.State ≃ Fin m` and
surjective trace `xs`, transporting a Souriau–Gibbs state satisfies Fisher contraction, Csiszár
`f`-divergence data processing against any second Souriau–Gibbs state, and Souriau–Koszul–Fisher
variance positivity on `Fin m`. -/
theorem souriauGibbs_agentTrace_fisher_contraction_and_dpi
    {m : ℕ} (hm : 0 < m) (A : SelfReference.Agent.{0}) [Fintype A.State] [DecidableEq A.State]
    (φ : A.State ≃ Fin m) (e₁ e₂ h : Fin m → ℝ) (β₁ β₂ : ℝ)
    (xs : List A.Input) (hsurj : Function.Surjective (fun s => runInputs A s xs))
    (u : A.State → ℝ) (f : ℝ → ℝ) (hf : ConvexOn ℝ (Set.Ici (0 : ℝ)) f) :
    let P₁ := souriauGibbsStateProb hm A φ e₁ β₁
    let P₂ := souriauGibbsStateProb hm A φ e₂ β₂
    let q₁ := (souriauGibbsProb hm e₁ β₁).p
    let hBar := ∑ i : Fin m, q₁ i * h i
    (fisherMetric (pushInterior (traceKernel A xs) P₁ ((colNondegenerate_traceKernel_iff_surjective A xs).mpr hsurj))
        (pushforwardTangentVec (traceKernel A xs) u) (pushforwardTangentVec (traceKernel A xs) u) ≤
      fisherMetric P₁ u u) ∧
    (csiszarFDivergence f
        (pushInterior (traceKernel A xs) P₁ ((colNondegenerate_traceKernel_iff_surjective A xs).mpr hsurj)).p
        (pushInterior (traceKernel A xs) P₂ ((colNondegenerate_traceKernel_iff_surjective A xs).mpr hsurj)).p ≤
      csiszarFDivergence f P₁.p P₂.p) ∧
    (0 ≤ (∑ i : Fin m, q₁ i * h i ^ 2) - hBar ^ 2) := by
  dsimp
  refine ⟨traceKernel_fisher_contraction A xs hsurj _ u, traceKernel_csiszar_dpi A xs hsurj f hf _ _, ?_⟩
  exact (souriau_fisher_variance_nonneg (souriauGibbsProb hm e₁ β₁).p h
    (fun i => (souriauGibbsProb hm e₁ β₁).pos i |>.le) (souriauGibbsProb hm e₁ β₁).sum_one).2.1

end BridgeD_AgentSouriauMarkov

/-! ## Bridge E: CPTP Channels ↔ KSGNS Stinespring Correspondence -/

section BridgeE_CPTPKSGNS

open scoped CStarAlgebra

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Every unitary conjugacy `a ↦ u a u*` is a completely positive map, since it is a
non-unital star algebra homomorphism. -/
noncomputable def unitaryConjugationCP (u : unitary A) : A →CP A :=
  Unitary.conjStarAlgAut ℂ A u

@[simp] theorem unitaryConjugationCP_apply (u : unitary A) (a : A) :
    unitaryConjugationCP u a = (u : A) * a * star (u : A) := by
  change (Unitary.conjStarAlgAut ℂ A u) a = _
  rw [Unitary.conjStarAlgAut_apply]

@[simp] theorem unitaryConjugationCP_one (u : unitary A) :
    unitaryConjugationCP u 1 = 1 := by
  rw [unitaryConjugationCP_apply, mul_one]
  simp

end BridgeE_CPTPKSGNS

section BridgeE_MatrixGKSL

open scoped CStarAlgebra Matrix.Norms.L2Operator MatrixOrder
open InfoGeometry.Canonical.ComplexMatrixTomitaCommutantDuality
open InfoGeometry.Modular.SchrodingerGKSLFlowBridge

/-- Unitary conjugacy preserves the finite-matrix trace. -/
theorem unitaryConjugationCP_trace {n : ℕ} (u : unitary (HSMat n)) (X : HSMat n) :
    Matrix.trace (unitaryConjugationCP u X) = Matrix.trace X := by
  rw [unitaryConjugationCP_apply,
    Matrix.trace_mul_comm ((u : HSMat n) * X) (star (u : HSMat n)), ← mul_assoc,
    Unitary.coe_star_mul_self, one_mul]

/-- The Tomita modular-flow time slice packaged as a completely positive map. -/
noncomputable def modularFlowCP {n : ℕ} (H : HSMat n) (hH : H.IsHermitian) (t : ℝ) :
    HSMat n →CP HSMat n :=
  unitaryConjugationCP (matrixModUnitary H hH t)

@[simp] theorem modularFlowCP_one {n : ℕ} (H : HSMat n) (hH : H.IsHermitian) (t : ℝ) :
    modularFlowCP H hH t 1 = 1 := by
  rw [modularFlowCP, unitaryConjugationCP_one]

theorem modularFlowCP_apply {n : ℕ} (H : HSMat n) (hH : H.IsHermitian) (t : ℝ) (X : HSMat n) :
    modularFlowCP H hH t X =
      NormedSpace.exp ((Complex.I * (t : ℂ)) • H) * X *
        NormedSpace.exp ((-(Complex.I * (t : ℂ))) • H) := by
  change matrixModularFlow H hH t X = _
  exact matrixModularFlow_apply H hH t X

/-- The CPTP modular-flow slice is exactly the zero-dissipation Schrödinger–GKSL orbit. -/
theorem modularFlowCP_eq_gkslFlow {n : ℕ} (H : HSMat n) (hH : H.IsHermitian) (t : ℝ)
    (X : HSMat n) :
    modularFlowCP H hH t X =
      gkslFlow (-H) (Fin.elim0 : Fin 0 → HSMat n) t X := by
  rw [modularFlowCP_apply, ← matrixModularFlow_apply H hH t X]
  exact matrixModularFlow_eq_gkslFlow_zeroDissipation H hH t X

/-- The KSGNS cyclic expectation of the modular-flow channel recovers the GKSL orbit. -/
theorem modularFlowCP_ksgns_cyclic_recovery {n : ℕ} (H : HSMat n) (hH : H.IsHermitian)
    (t : ℝ) (X : HSMat n) :
    MulOpposite.unop (inner ((HSMat n)ᵐᵒᵖ)
      (ksgnsCyclicVector (modularFlowCP H hH t))
      (ksgnsLeftRep (modularFlowCP H hH t) X
        (ksgnsCyclicVector (modularFlowCP H hH t)))) =
      gkslFlow (-H) (Fin.elim0 : Fin 0 → HSMat n) t X := by
  rw [ksgns_cyclic_recovery_unop, modularFlowCP_eq_gkslFlow]

/-- The modular-flow channel preserves the real matrix trace at every time. -/
theorem modularFlowCP_trace {n : ℕ} (H : HSMat n) (hH : H.IsHermitian) (t : ℝ)
    (X : HSMat n) :
    (Matrix.trace (modularFlowCP H hH t X)).re = (Matrix.trace X).re := by
  rw [modularFlowCP_eq_gkslFlow]
  exact realTrace_gkslFlow (-H) (Fin.elim0 : Fin 0 → HSMat n) X t

end BridgeE_MatrixGKSL

end InfoGeometry.Canonical.CrossPillarOperatorBridges

end noncomputable section
