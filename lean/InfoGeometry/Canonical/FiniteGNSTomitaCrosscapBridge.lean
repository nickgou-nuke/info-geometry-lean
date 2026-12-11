/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib
import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic
import InfoGeometry.Canonical.ComplexMatrixTomitaCommutantDuality
import InfoGeometry.Arithmetic.ZetaLogCylinderKleinGlide

set_option autoImplicit false

/-!
# Finite GNS–Tomita–Crosscap Identity, Orientifold Split, Euclidean Damping & Connes Discipline

This module reconciles the GNS–Tomita–Klein-crosscap duality rigorously inside finite-dimensional
complex Hilbert–Schmidt matrix algebras (`HSMat n = Matrix (Fin n) (Fin n) ℂ` from
`ComplexMatrixTomitaCommutantDuality`) and affine Klein cylinders (`CylinderPoint = ℝ × ℝ` from
`ZetaLogCylinderKleinGlide`), enforcing four mathematical distinctions:

1. **Exact Finite GNS–Tomita Mode & Crosscap Boundary Identity (`M_n(ℂ)`):**
   * On `r = ρ^{1/2}`, `S r = J r = Δ^{1/2} r = Δ^{-1/2} r = Δ r = r`;
   * Exact Tomita entanglement law `(L_A - Δ^{-1/2} ∘ J ∘ L_{Aᴴ} ∘ J)(r) = 0`;
   * Exact modular eigenmode crosscap law: `Δ^{-1/2}(A) = c • A` implies
     `L_A(r) = c • J(L_{Aᴴ}(J r))`.
2. **Antilinearity of `S = J Δ^{1/2}` vs. `ℂ`-Linear Spatial `ℤ₂` Orientifold Projection:**
   * `tomitaOpC F` is strictly conjugate-linear (`S(c • X) = star c • S X`), never `ℂ`-linear
     for `0 < n`;
   * `orientifoldProj X = 2⁻¹ • (X + J X)` is kept and documented as the **antilinear / ℝ-linear**
     Hermitian real-part projection (not `ℂ`-linear for `0 < n`);
   * By contrast, a `ℂ`-linear unitary `ℤ₂` spatial involution `ℐ(X) = U * X * U` (`U² = 1`,
     `Uᴴ U = 1`) induces `orientifoldLinearProj U X = 2⁻¹ • (X + U * X * U)`, which is a genuine
     `ℂ`-linear idempotent.
   * Under phase rotation `X ↦ e^{iθ} X`, antilinear `S` collapses the Hilbert–Schmidt pairing
     by `e^{-2iθ}` (`⟨e^{iθ} X, S(e^{iθ} X)⟩_HS = e^{-2iθ} ⟨X, S X⟩_HS`, flipping sign at
     `θ = π / 2`), whereas any `ℂ`-linear Klein parity operator `Ω_P` satisfies exact phase
     invariance `⟨e^{iθ} X, Ω_P(e^{iθ} X)⟩_HS = ⟨X, Ω_P X⟩_HS`.
3. **Bare Crosscap Divergence vs. Euclidean-Smeared Convergence:**
   * Exact Euclidean crosscap involution `(τ, σ) ↦ (-τ, σ + π)` (`2π`-periodic in `σ`, reversing
     `τ`, with exact `ℝ × Real.Angle` involution);
   * Separation of positive real Euclidean damping `e^{-πω} > 0` from unitary `ℤ₂` parity
     `(-1)^n ∈ {±1}`;
   * Divergence of unweighted partial norms `∑_{n < N} ‖(-1)^n‖² = N` vs. geometric-series
     convergence of thermally damped partial norms
     `∑_{n < N} e^{-βωn/2} < (1 - e^{-βω/2})⁻¹` for `β, ω > 0`.
4. **Exterior KMS Equivalence with Global Topological Splitting & Connes First-Order Discipline:**
   * Two globally inequivalent `ℤ₂` two-sided / quotient actions on `M_2(ℂ)` (and on `ℝ × ℝ`)
     share the identical exterior readout `A ↦ Tr(ρ A)` and exterior KMS law on `M(W_R)` while
     remaining globally distinct;
   * Connes order-zero `[L_a, J L_{bᴴ} J⁻¹] = 0` holds unconditionally on `M_n(ℂ)`, whereas
     Connes first-order `[[D, L_a], J L_{bᴴ} J⁻¹] = 0` separates first-order Dirac operators
     `D = L_{D₀} + R_{D₁}` from two-sided sandwich operators `D_bad(X) = M X M` (witnessed
     explicitly on `M_2(ℂ)`).

## Scope Boundaries (Finite/Algebraic Carrier vs. Continuum Theory)

Every theorem in this module is proved constructively/algebraically on finite matrix carriers
`M_n(ℂ)`, finite-dimensional Hilbert–Schmidt inner products, affine `ℝ × ℝ` / `ℝ × Real.Angle`
coordinates, and explicit real geometric series. Continuum QFT and continuum KMS realizations,
Type III₁ factor crosscap states, unbounded/analytic infinite-dimensional spectral triples,
Witten Type II crossed products, and Strassen's asymptotic spectrum are outside the proved
scope of this file and are not claimed here.
-/

noncomputable section

namespace InfoGeometry.Canonical.FiniteGNSTomitaCrosscapBridge

open Matrix Complex
open InfoGeometry.Canonical.ComplexMatrixTomitaCommutantDuality
open InfoGeometry.Arithmetic.ZetaLogCylinderKleinGlide

/-! ## 1. Finite GNS Vacuum Invariants & Tomita–Crosscap Mode Identity -/

/-- The cyclic separating GNS vacuum `r = ρ^{1/2}` is simultaneously fixed by `S`, `J`,
`Δ^{1/2}`, `Δ^{-1/2}`, and `Δ`. -/
theorem gns_vacuum_invariants {n : ℕ} (F : PositiveComplexDensityFactor n) :
    tomitaOpC F F.r = F.r ∧
    modularConjC F.r = F.r ∧
    modularSqrtC F F.r = F.r ∧
    modularInvSqrtC F F.r = F.r ∧
    modularOpC F F.r = F.r := by
  refine ⟨?_, F.r_herm, ?_, ?_, ?_⟩
  · dsimp [tomitaOpC]
    rw [F.r_herm, F.rInv_mul_r, Matrix.one_mul]
  · dsimp [modularSqrtC]
    rw [Matrix.mul_assoc, F.r_mul_rInv, Matrix.mul_one]
  · dsimp [modularInvSqrtC]
    rw [F.rInv_mul_r, Matrix.one_mul]
  · dsimp [modularOpC, PositiveComplexDensityFactor.rho, PositiveComplexDensityFactor.rhoInv]
    calc
      F.r * F.r * F.r * (F.rInv * F.rInv)
          = F.r * F.r * (F.r * F.rInv) * F.rInv := by simp only [Matrix.mul_assoc]
      _ = F.r * F.r * F.rInv := by rw [F.r_mul_rInv, Matrix.mul_one]
      _ = F.r := by rw [Matrix.mul_assoc, F.r_mul_rInv, Matrix.mul_one]

/-- Exact finite-matrix Tomita identity intertwining `leftMulC A` with its commutant image
`J ∘ leftMulC Aᴴ ∘ J = rightMulC A` on the GNS vacuum `r`. -/
theorem gns_tomita_crosscap_identity {n : ℕ} (F : PositiveComplexDensityFactor n)
    (A : HSMat n) :
    leftMulC A F.r -
        modularInvSqrtC F (modularConjC (leftMulC Aᴴ (modularConjC F.r))) = 0 := by
  dsimp [leftMulC, modularInvSqrtC, modularConjC]
  rw [F.r_herm, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, F.r_herm,
    ← Matrix.mul_assoc F.rInv F.r A, F.rInv_mul_r, Matrix.one_mul, sub_self]

/-- Mode-by-mode modular crosscap boundary condition: if `Δ^{-1/2} A = c • A`
(e.g. `c = e^{-βω/2}`), then `(L_A - c • (J ∘ L_{Aᴴ} ∘ J)) r = 0`. -/
theorem gns_modular_eigenmode_crosscap {n : ℕ} (F : PositiveComplexDensityFactor n)
    (A : HSMat n) (c : ℂ) (heig : modularInvSqrtC F A = c • A) :
    leftMulC A F.r = c • modularConjC (leftMulC Aᴴ (modularConjC F.r)) := by
  dsimp [leftMulC, modularConjC]
  rw [F.r_herm, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, F.r_herm]
  have h1 : A * F.r = F.r * modularInvSqrtC F A := by
    dsimp [modularInvSqrtC]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, F.r_mul_rInv, Matrix.one_mul]
  rw [h1, heig, Matrix.mul_smul]

/-! ## 2. Antilinearity of `S` & Finite Type-I Unoriented Inner-Product Trace -/

theorem tomitaOpC_antilinear {n : ℕ} (F : PositiveComplexDensityFactor n)
    (c : ℂ) (X : HSMat n) :
    tomitaOpC F (c • X) = star c • tomitaOpC F X := by
  dsimp [tomitaOpC]
  rw [Matrix.conjTranspose_smul, mul_smul_comm, smul_mul_assoc, Complex.star_def]

/-- `S = J Δ^{1/2}` is strictly antilinear, not `ℂ`-linear, on any non-trivial `M_n(ℂ)`. -/
theorem tomitaOpC_not_complex_linear {n : ℕ} (hn : 0 < n)
    (F : PositiveComplexDensityFactor n) :
    tomitaOpC F (Complex.I • F.r) ≠ Complex.I • tomitaOpC F F.r := by
  rw [tomitaOpC_antilinear, (gns_vacuum_invariants F).1]
  intro h
  have hdiff : (2 * Complex.I) • F.r = 0 := by
    calc
      (2 * Complex.I) • F.r = Complex.I • F.r - (-Complex.I) • F.r := by
        rw [neg_smul, sub_neg_eq_add, ← add_smul]
        congr 1; ring
      _ = 0 := by
        have h' : (-Complex.I) • F.r = Complex.I • F.r := by
          simpa using h
        rw [h', sub_self]
  have hmul := congrArg (· * F.rInv) hdiff
  rw [smul_mul_assoc, F.r_mul_rInv, Matrix.zero_mul] at hmul
  let idx : Fin n := ⟨0, hn⟩
  have h00 := congrArg (fun M : HSMat n => M idx idx) hmul
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, mul_one,
    Matrix.zero_apply, mul_eq_zero, OfNat.ofNat_ne_zero, false_or] at h00
  exact Complex.I_ne_zero h00

/-- Finite Type-I Hilbert–Schmidt readout matching the operator trace `Tr(ρ A)`. -/
theorem finite_typeI_unoriented_pairing {n : ℕ} (F : PositiveComplexDensityFactor n)
    (A : HSMat n) :
    hsInnerC F.r (leftMulC A (tomitaOpC F F.r)) = (F.rho * A).trace ∧
    hsInnerC F.r (tomitaOpC F F.r) = F.rho.trace := by
  have hvac := (gns_vacuum_invariants F).1
  rw [hvac]
  refine ⟨?_, ?_⟩
  · dsimp [hsInnerC, leftMulC, PositiveComplexDensityFactor.rho]
    rw [F.r_herm, ← Matrix.mul_assoc, Matrix.trace_mul_comm (F.r * A) F.r, ← Matrix.mul_assoc]
  · dsimp [hsInnerC, PositiveComplexDensityFactor.rho]
    rw [F.r_herm]

/-! ## 3. Antilinear vs. `ℂ`-Linear Orientifold Projections & Trace Phase Laws -/

/-- An unquotiented regular representation keeps left algebra `M` strictly separate from right
commutant `M'` whenever `n ≥ 2`. -/
theorem twoSided_leftReg_not_subset_rightReg :
    ∃ A : HSMat 2, leftMulC A ∉ rightRegSet 2 := by
  let A : HSMat 2 := !![1, 0; 0, 0]
  refine ⟨A, ?_⟩
  rintro ⟨B, hAB⟩
  have h1 := congrArg (fun f : HSMat 2 → HSMat 2 => f (1 : HSMat 2)) hAB
  simp only [leftMulC, rightMulC, Matrix.mul_one, Matrix.one_mul] at h1
  subst h1
  let X : HSMat 2 := !![0, 1; 0, 0]
  have hX := congrArg (fun f : HSMat 2 → HSMat 2 => f X) hAB
  have h01 := congrArg (fun M : HSMat 2 => M 0 1) hX
  simp [A, X, leftMulC, rightMulC, Matrix.mul_apply] at h01

/-- **Antilinear / ℝ-linear Hermitian real-part projection** `P_J(X) = (X + J X) / 2` built
from the conjugate-linear Tomita conjugation `J(X) = Xᴴ`. Retained for contrast against the
`ℂ`-linear unitary `ℤ₂` orientifold projection `orientifoldLinearProj`: `orientifoldProj` projects
onto Hermitian matrices and is only `ℝ`-linear, failing `ℂ`-linearity on every nontrivial
`M_n(ℂ)`. -/
def orientifoldProj {n : ℕ} (X : HSMat n) : HSMat n :=
  (2⁻¹ : ℂ) • (X + modularConjC X)

theorem orientifoldProj_idem {n : ℕ} (X : HSMat n) :
    orientifoldProj (orientifoldProj X) = orientifoldProj X := by
  dsimp [orientifoldProj, modularConjC]
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose,
    show star (2⁻¹ : ℂ) = (2⁻¹ : ℂ) by norm_num, ← smul_add, add_comm Xᴴ X]
  rw [show X + Xᴴ + (X + Xᴴ) = (2 : ℂ) • (X + Xᴴ) by rw [two_smul],
    smul_smul, smul_smul]
  norm_num

theorem orientifoldProj_herm {n : ℕ} (X : HSMat n) :
    modularConjC (orientifoldProj X) = orientifoldProj X := by
  dsimp [orientifoldProj, modularConjC]
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose,
    show star (2⁻¹ : ℂ) = (2⁻¹ : ℂ) by norm_num, add_comm]

theorem orientifoldProj_eq_self_iff {n : ℕ} (X : HSMat n) :
    orientifoldProj X = X ↔ modularConjC X = X := by
  constructor
  · intro h
    rw [← h]
    exact orientifoldProj_herm X
  · intro h
    dsimp [orientifoldProj]
    rw [h, ← two_smul ℂ X, smul_smul]
    norm_num

/-- Contrast lemma: the antilinear real-part projection `orientifoldProj` is not `ℂ`-linear on
any nontrivial `M_n(ℂ)` (`0 < n`), because `orientifoldProj (i • 1) = 0 ≠ i • 1 = i • orientifoldProj 1`. -/
theorem orientifoldProj_not_complex_linear {n : ℕ} (hn : 0 < n) :
    orientifoldProj (Complex.I • (1 : HSMat n)) ≠ Complex.I • orientifoldProj (1 : HSMat n) := by
  have hlhs : orientifoldProj (Complex.I • (1 : HSMat n)) = 0 := by
    dsimp [orientifoldProj, modularConjC]
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def,
      show (starRingEnd ℂ) Complex.I = -Complex.I by simp, neg_smul, add_neg_cancel, smul_zero]
  have hrhs : Complex.I • orientifoldProj (1 : HSMat n) = Complex.I • (1 : HSMat n) := by
    rw [show orientifoldProj (1 : HSMat n) = (1 : HSMat n) from
      (orientifoldProj_eq_self_iff 1).mpr Matrix.conjTranspose_one]
  rw [hlhs, hrhs]
  intro h
  let idx : Fin n := ⟨0, hn⟩
  have h00 := congrArg (fun M : HSMat n => M idx idx) h
  simp only [Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, mul_one] at h00
  exact Complex.I_ne_zero h00.symm

/-- Explicit `ℂ`-linear `ℤ₂` spatial involution `ℐ(X) = U * X * U` induced by an involutive
unitary matrix `U : HSMat n` (`U * U = 1`, `Uᴴ * U = 1`), strictly distinct from antilinear
Tomita conjugation `J(X) = Xᴴ`. -/
def spatialInvolution {n : ℕ} (U X : HSMat n) : HSMat n :=
  U * X * U

/-- `spatialInvolution U` packaged as a `ℂ`-linear endomorphism of `HSMat n`. -/
def spatialInvolutionLM {n : ℕ} (U : HSMat n) : HSMat n →ₗ[ℂ] HSMat n where
  toFun := spatialInvolution U
  map_add' X Y := by simp [spatialInvolution, Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by simp [spatialInvolution]

theorem spatialInvolution_involutive {n : ℕ} (U : HSMat n) (hU_sq : U * U = 1) (X : HSMat n) :
    spatialInvolution U (spatialInvolution U X) = X := by
  dsimp [spatialInvolution]
  calc U * (U * X * U) * U
      = (U * U) * X * (U * U) := by simp only [Matrix.mul_assoc]
    _ = 1 * X * 1 := by rw [hU_sq]
    _ = X := by simp

theorem spatialInvolution_unitary {n : ℕ} (U : HSMat n) (hU_unit : Uᴴ * U = 1)
    (X Y : HSMat n) :
    hsInnerC (spatialInvolution U X) (spatialInvolution U Y) = hsInnerC X Y := by
  have hU_right : U * Uᴴ = 1 := mul_eq_one_comm.mp hU_unit
  dsimp [hsInnerC, spatialInvolution]
  have hprod : (U * X * U)ᴴ * (U * Y * U) = Uᴴ * (Xᴴ * (Uᴴ * U) * Y) * U := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [hprod, hU_unit, Matrix.mul_one, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, hU_right, Matrix.one_mul]

/-- `ℂ`-linear unitary `ℤ₂` orientifold projection `P_ℐ(X) = 2⁻¹ • (X + U * X * U)`. -/
def orientifoldLinearProj {n : ℕ} (U X : HSMat n) : HSMat n :=
  (2⁻¹ : ℂ) • (X + spatialInvolution U X)

/-- `orientifoldLinearProj U` as a `ℂ`-linear endomorphism `HSMat n →ₗ[ℂ] HSMat n`. -/
def orientifoldLinearProjLM {n : ℕ} (U : HSMat n) : HSMat n →ₗ[ℂ] HSMat n where
  toFun := orientifoldLinearProj U
  map_add' X Y := by
    dsimp [orientifoldLinearProj, spatialInvolution]
    rw [← smul_add]
    congr 1
    rw [Matrix.mul_add, Matrix.add_mul]
    abel
  map_smul' c X := by
    dsimp [orientifoldLinearProj, spatialInvolution]
    rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add, smul_comm]

theorem orientifoldLinearProj_complex_linear {n : ℕ} (U : HSMat n) (c : ℂ) (X : HSMat n) :
    orientifoldLinearProj U (c • X) = c • orientifoldLinearProj U X :=
  (orientifoldLinearProjLM U).map_smul c X

theorem orientifoldLinearProj_add {n : ℕ} (U : HSMat n) (X Y : HSMat n) :
    orientifoldLinearProj U (X + Y) =
      orientifoldLinearProj U X + orientifoldLinearProj U Y :=
  (orientifoldLinearProjLM U).map_add X Y

theorem orientifoldLinearProj_idem {n : ℕ} (U : HSMat n) (hU_sq : U * U = 1) (X : HSMat n) :
    orientifoldLinearProj U (orientifoldLinearProj U X) = orientifoldLinearProj U X := by
  have hlin : spatialInvolution U (orientifoldLinearProj U X) = orientifoldLinearProj U X := by
    calc spatialInvolution U (orientifoldLinearProj U X)
        = (spatialInvolutionLM U) ((2⁻¹ : ℂ) • (X + spatialInvolution U X)) := rfl
      _ = (2⁻¹ : ℂ) • (spatialInvolution U X + spatialInvolution U (spatialInvolution U X)) := by
            rw [(spatialInvolutionLM U).map_smul, (spatialInvolutionLM U).map_add]; rfl
      _ = (2⁻¹ : ℂ) • (spatialInvolution U X + X) := by
            rw [spatialInvolution_involutive U hU_sq]
      _ = (2⁻¹ : ℂ) • (X + spatialInvolution U X) := by rw [add_comm]
      _ = orientifoldLinearProj U X := rfl
  dsimp [orientifoldLinearProj]
  change (2⁻¹ : ℂ) • (orientifoldLinearProj U X + spatialInvolution U (orientifoldLinearProj U X)) =
    orientifoldLinearProj U X
  rw [hlin, ← two_smul ℂ (orientifoldLinearProj U X), smul_smul]
  norm_num

theorem orientifoldLinearProj_eq_self_iff {n : ℕ} (U : HSMat n) (hU_sq : U * U = 1)
    (X : HSMat n) :
    orientifoldLinearProj U X = X ↔ spatialInvolution U X = X := by
  constructor
  · intro h
    have hinv : spatialInvolution U (orientifoldLinearProj U X) = orientifoldLinearProj U X := by
      calc spatialInvolution U (orientifoldLinearProj U X)
          = (spatialInvolutionLM U) ((2⁻¹ : ℂ) • (X + spatialInvolution U X)) := rfl
        _ = (2⁻¹ : ℂ) • (spatialInvolution U X + spatialInvolution U (spatialInvolution U X)) := by
              rw [(spatialInvolutionLM U).map_smul, (spatialInvolutionLM U).map_add]; rfl
        _ = (2⁻¹ : ℂ) • (X + spatialInvolution U X) := by
              rw [spatialInvolution_involutive U hU_sq, add_comm]
    rw [← h]
    exact hinv
  · intro h
    dsimp [orientifoldLinearProj]
    rw [h, ← two_smul ℂ X, smul_smul]
    norm_num

/-- Explicit `2 × 2` Pauli-`Z` unitary `ℤ₂` spatial involution matrix `U = diag(1, -1)`. -/
def pauliZ2 : HSMat 2 := !![1, 0; 0, -1]

theorem pauliZ2_involutive_and_unitary :
    pauliZ2 * pauliZ2 = 1 ∧ pauliZ2ᴴ * pauliZ2 = 1 := by
  refine ⟨?_, ?_⟩ <;>
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [pauliZ2, Matrix.mul_apply]

theorem pauliZ2_spatialInvolution_nontrivial :
    spatialInvolution pauliZ2 !![0, 1; 0, 0] = -!![0, 1; 0, 0] ∧
    orientifoldLinearProj pauliZ2 (orientifoldLinearProj pauliZ2 !![0, 1; 0, 0]) =
      orientifoldLinearProj pauliZ2 !![0, 1; 0, 0] := by
  refine ⟨?_, orientifoldLinearProj_idem pauliZ2 pauliZ2_involutive_and_unitary.1 _⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [spatialInvolution, pauliZ2, Matrix.mul_apply]

/-- **Antilinear trace collapse:** rotating `X ↦ e^{iθ} X` multiplies the Tomita pairing
`⟨X, S X⟩_HS` by `e^{-2iθ}`. -/
theorem tomitaOpC_phase_inner_collapse {n : ℕ} (F : PositiveComplexDensityFactor n)
    (θ : ℝ) (X : HSMat n) :
    hsInnerC (Complex.exp (Complex.I * (θ : ℂ)) • X)
        (tomitaOpC F (Complex.exp (Complex.I * (θ : ℂ)) • X)) =
      Complex.exp (-(2 : ℂ) * Complex.I * (θ : ℂ)) * hsInnerC X (tomitaOpC F X) := by
  rw [tomitaOpC_antilinear]
  dsimp [hsInnerC]
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul,
    smul_eq_mul]
  congr 1
  have hconj : (starRingEnd ℂ) (Complex.exp (Complex.I * (θ : ℂ))) =
      Complex.exp (-Complex.I * (θ : ℂ)) := by
    rw [← Complex.exp_conj]
    congr 1
    simp [map_mul, Complex.conj_ofReal]
  rw [Complex.star_def, hconj, ← Complex.exp_add]
  congr 1
  ring

/-- Explicit phase-dependence counterexample at `θ = π / 2`: `⟨e^{iπ/2} X, S(e^{iπ/2} X)⟩_HS`
flips sign relative to `⟨X, S X⟩_HS`. -/
theorem tomitaOpC_phase_collapse_pi_half {n : ℕ} (F : PositiveComplexDensityFactor n)
    (X : HSMat n) :
    hsInnerC (Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) • X)
        (tomitaOpC F (Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) • X)) =
      -hsInnerC X (tomitaOpC F X) := by
  rw [tomitaOpC_phase_inner_collapse]
  have hexp : Complex.exp (-(2 : ℂ) * Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = -1 := by
    have harg : -(2 : ℂ) * Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = -(Real.pi * Complex.I) := by
      push_cast
      ring
    rw [harg, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  rw [hexp, neg_one_mul]

/-- On any nontrivial `M_n(ℂ)` (`0 < n`), the `θ = π / 2` sign flip at `X = F.r` is strictly
non-zero and genuinely violates phase invariance. -/
theorem tomitaOpC_phase_collapse_sign_flip_witness {n : ℕ} (hn : 0 < n)
    (F : PositiveComplexDensityFactor n) :
    hsInnerC (Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) • F.r)
        (tomitaOpC F (Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) • F.r)) =
      -hsInnerC F.r (tomitaOpC F F.r) ∧
    hsInnerC (Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) • F.r)
        (tomitaOpC F (Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) • F.r)) ≠
      hsInnerC F.r (tomitaOpC F F.r) := by
  have hflip := tomitaOpC_phase_collapse_pi_half F F.r
  refine ⟨hflip, ?_⟩
  rw [hflip, (gns_vacuum_invariants F).1]
  intro hneg
  have hzero : hsInnerC F.r F.r = 0 := by
    have h2 : (2 : ℂ) * hsInnerC F.r F.r = 0 := by
      calc (2 : ℂ) * hsInnerC F.r F.r
          = hsInnerC F.r F.r - (-hsInnerC F.r F.r) := by ring
        _ = hsInnerC F.r F.r - hsInnerC F.r F.r := by rw [hneg]
        _ = 0 := sub_self _
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have hr0 : F.r = 0 := (hsInnerC_self_eq_zero_iff F.r).mp hzero
  have hmul : F.r * F.rInv = 1 := F.r_mul_rInv
  rw [hr0, Matrix.zero_mul] at hmul
  let idx : Fin n := ⟨0, hn⟩
  have h00 := congrArg (fun M : HSMat n => M idx idx) hmul
  simp at h00

/-- **Linear Klein trace invariance:** for any `ℂ`-linear Klein parity operator
`Ω_P : HSMat n →ₗ[ℂ] HSMat n` (e.g. `spatialInvolutionLM U` or `orientifoldLinearProjLM U`),
the Hilbert–Schmidt pairing `⟨X, Ω_P X⟩_HS` is strictly invariant under `X ↦ e^{iθ} X`. -/
theorem linear_klein_phase_inner_invariance {n : ℕ}
    (Ω_P : HSMat n →ₗ[ℂ] HSMat n) (θ : ℝ) (X : HSMat n) :
    hsInnerC (Complex.exp (Complex.I * (θ : ℂ)) • X)
        (Ω_P (Complex.exp (Complex.I * (θ : ℂ)) • X)) =
      hsInnerC X (Ω_P X) := by
  rw [Ω_P.map_smul]
  dsimp [hsInnerC]
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul,
    smul_eq_mul]
  have hconj : star (Complex.exp (Complex.I * (θ : ℂ))) *
      Complex.exp (Complex.I * (θ : ℂ)) = 1 := by
    rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    have hzero : (starRingEnd ℂ) (Complex.I * (θ : ℂ)) + Complex.I * (θ : ℂ) = 0 := by
      simp [map_mul, Complex.conj_ofReal]
    rw [hzero, Complex.exp_zero]
  rw [hconj, one_mul]

theorem spatialInvolution_phase_invariance {n : ℕ} (U : HSMat n) (θ : ℝ) (X : HSMat n) :
    hsInnerC (Complex.exp (Complex.I * (θ : ℂ)) • X)
        (spatialInvolution U (Complex.exp (Complex.I * (θ : ℂ)) • X)) =
      hsInnerC X (spatialInvolution U X) :=
  linear_klein_phase_inner_invariance (spatialInvolutionLM U) θ X

theorem orientifoldLinearProj_phase_invariance {n : ℕ} (U : HSMat n) (θ : ℝ) (X : HSMat n) :
    hsInnerC (Complex.exp (Complex.I * (θ : ℂ)) • X)
        (orientifoldLinearProj U (Complex.exp (Complex.I * (θ : ℂ)) • X)) =
      hsInnerC X (orientifoldLinearProj U X) :=
  linear_klein_phase_inner_invariance (orientifoldLinearProjLM U) θ X

/-! ## 4. Bare Crosscap Divergence vs. Euclidean-Smeared Convergence -/

/-- Geometric Klein glide squared equals one full Euclidean thermal circle period `β`. -/
theorem klein_glide_sq_eq_thermal_period (β : ℝ) (X : CylinderPoint) :
    glide β (glide β X) = cylinderTranslation β X :=
  glide_comp_glide β X

theorem klein_glide_half_period_flip (β x t : ℝ) :
    (glide β (x, t)).1 = -x ∧ (glide β (x, t)).2 = t + β / 2 :=
  ⟨rfl, rfl⟩

/-- Exact Euclidean crosscap involution `(τ, σ) ↦ (-τ, σ + π)` on `ℝ × ℝ`, reversing `τ` and
shifting `σ` by half of the `2π` spatial circle period. -/
def euclideanCrosscap (p : CylinderPoint) : CylinderPoint :=
  glide (2 * Real.pi) p

@[simp]
theorem euclideanCrosscap_apply (τ σ : ℝ) :
    euclideanCrosscap (τ, σ) = (-τ, σ + Real.pi) := by
  dsimp [euclideanCrosscap, glide]
  ring_nf

theorem euclideanCrosscap_sq_eq_two_pi_shift (τ σ : ℝ) :
    euclideanCrosscap (euclideanCrosscap (τ, σ)) = (τ, σ + 2 * Real.pi) := by
  dsimp [euclideanCrosscap, glide]
  ext <;> dsimp <;> ring

theorem euclideanCrosscap_periodic_observable (f : ℝ → ℝ)
    (hf : ∀ s : ℝ, f (s + 2 * Real.pi) = f s) (τ σ : ℝ) :
    f (euclideanCrosscap (euclideanCrosscap (τ, σ))).2 = f σ := by
  rw [euclideanCrosscap_sq_eq_two_pi_shift]
  exact hf σ

/-- Exact involutive action `(τ, [σ]) ↦ (-τ, [σ + π])` on `ℝ × Real.Angle`, where `σ` is taken
modulo `2π` (`Real.Angle = AddCircle (2 * Real.pi)`). -/
def euclideanCrosscapAngle (p : ℝ × Real.Angle) : ℝ × Real.Angle :=
  (-p.1, p.2 + (Real.pi : Real.Angle))

theorem euclideanCrosscapAngle_involutive (p : ℝ × Real.Angle) :
    euclideanCrosscapAngle (euclideanCrosscapAngle p) = p := by
  rcases p with ⟨τ, σ⟩
  dsimp [euclideanCrosscapAngle]
  ext
  · simp
  · dsimp
    rw [add_assoc, ← Real.Angle.coe_add, show Real.pi + Real.pi = 2 * Real.pi by ring,
      Real.Angle.coe_two_pi, add_zero]

/-- Euclidean-damped crosscap mode weight `e^{-πω} (-1)^n` separating positive real damping
`e^{-πω} > 0` from unitary `ℤ₂` parity `(-1)^n ∈ {±1}`. -/
def dampedCrosscapWeight (ω : ℝ) (n : ℕ) : ℂ :=
  (Real.exp (-Real.pi * ω) : ℂ) * ((-1 : ℂ) ^ n)

theorem euclidean_damping_pos (ω : ℝ) : 0 < Real.exp (-Real.pi * ω) :=
  Real.exp_pos (-Real.pi * ω)

theorem euclidean_damping_lt_one {ω : ℝ} (hω : 0 < ω) : Real.exp (-Real.pi * ω) < 1 :=
  Real.exp_lt_one_iff.mpr (by rw [neg_mul]; exact neg_neg_of_pos (mul_pos Real.pi_pos hω))

theorem unitary_parity_mem_pm_one (n : ℕ) :
    (-1 : ℂ) ^ n = 1 ∨ (-1 : ℂ) ^ n = -1 := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · left
    rw [← two_mul, pow_mul]
    norm_num
  · right
    rw [pow_add, pow_mul]
    norm_num

theorem unitary_parity_norm_eq_one (n : ℕ) : ‖(-1 : ℂ) ^ n‖ = 1 := by
  simp

theorem dampedCrosscapWeight_norm_separation (ω : ℝ) (n : ℕ) :
    ‖dampedCrosscapWeight ω n‖ = Real.exp (-Real.pi * ω) := by
  dsimp [dampedCrosscapWeight]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    unitary_parity_norm_eq_one, mul_one]

/-- Divergence of unweighted bare crosscap partial norms: `∑_{n < N} ‖(-1)^n‖² = N`. -/
theorem bare_crosscap_partial_norm_sq (N : ℕ) :
    (∑ n ∈ Finset.range N, ‖(-1 : ℂ) ^ n‖ ^ 2) = (N : ℝ) := by
  simp

theorem bare_crosscap_partial_norm_sq_diverges :
    Filter.Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, ‖(-1 : ℂ) ^ n‖ ^ 2)
      Filter.atTop Filter.atTop := by
  simpa [bare_crosscap_partial_norm_sq] using
    (tendsto_natCast_atTop_atTop : Filter.Tendsto (fun N : ℕ => (N : ℝ)) Filter.atTop Filter.atTop)

/-- Geometric-series bound on thermally damped partial norms for `β > 0, ω > 0`:
`∑_{n < N} e^{-βωn/2} < (1 - e^{-βω/2})⁻¹`. -/
theorem thermal_damped_partial_sum_lt {β ω : ℝ} (hβ : 0 < β) (hω : 0 < ω) (N : ℕ) :
    (∑ n ∈ Finset.range N, Real.exp (-(β * ω * (n : ℝ) / 2))) <
      (1 - Real.exp (-(β * ω / 2)))⁻¹ := by
  let r : ℝ := Real.exp (-(β * ω / 2))
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt_one : r < 1 := by
    dsimp [r]
    rw [Real.exp_lt_one_iff]
    exact neg_neg_of_pos (div_pos (mul_pos hβ hω) zero_lt_two)
  have hr_ne_one : r ≠ 1 := ne_of_lt hr_lt_one
  have hterm : ∀ n : ℕ, Real.exp (-(β * ω * (n : ℝ) / 2)) = r ^ n := by
    intro n
    dsimp [r]
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  simp_rw [hterm]
  rw [geom_sum_eq hr_ne_one]
  have hpow_pos : 0 < r ^ N := pow_pos hr_pos N
  have hden_pos : 0 < 1 - r := sub_pos.mpr hr_lt_one
  have hrew : (r ^ N - 1) / (r - 1) = (1 - r ^ N) / (1 - r) := by
    have h1 : r - 1 = -(1 - r) := by ring
    have h2 : r ^ N - 1 = -(1 - r ^ N) := by ring
    rw [h1, h2, neg_div_neg_eq]
  rw [hrew, inv_eq_one_div]
  exact div_lt_div_of_pos_right (by linarith) hden_pos

/-- Equivalent norm-squared form of the thermally damped partial sum bound:
`∑_{n < N} ‖e^{-βωn/4} (-1)^n‖² < (1 - e^{-βω/2})⁻¹`. -/
theorem thermal_damped_mode_norm_sq_lt {β ω : ℝ} (hβ : 0 < β) (hω : 0 < ω) (N : ℕ) :
    (∑ n ∈ Finset.range N,
        ‖(Real.exp (-(β * ω * (n : ℝ) / 4)) : ℂ) * ((-1 : ℂ) ^ n)‖ ^ 2) <
      (1 - Real.exp (-(β * ω / 2)))⁻¹ := by
  have hrew : ∀ n : ℕ,
      ‖(Real.exp (-(β * ω * (n : ℝ) / 4)) : ℂ) * ((-1 : ℂ) ^ n)‖ ^ 2 =
        Real.exp (-(β * ω * (n : ℝ) / 2)) := by
    intro n
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      unitary_parity_norm_eq_one, mul_one, sq, ← Real.exp_add]
    congr 1
    ring
  simp_rw [hrew]
  exact thermal_damped_partial_sum_lt hβ hω N

/-- Infinite geometric-series summability of the thermally damped weights to `(1 - e^{-βω/2})⁻¹`. -/
theorem thermal_damped_hasSum {β ω : ℝ} (hβ : 0 < β) (hω : 0 < ω) :
    HasSum (fun n : ℕ => Real.exp (-(β * ω * (n : ℝ) / 2)))
      (1 - Real.exp (-(β * ω / 2)))⁻¹ := by
  let r : ℝ := Real.exp (-(β * ω / 2))
  have hr_nonneg : 0 ≤ r := (Real.exp_pos _).le
  have hr_lt_one : r < 1 :=
    Real.exp_lt_one_iff.mpr (neg_neg_of_pos (div_pos (mul_pos hβ hω) zero_lt_two))
  have hterm : (fun n : ℕ => Real.exp (-(β * ω * (n : ℝ) / 2))) = fun n : ℕ => r ^ n := by
    funext n
    dsimp [r]
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [hterm]
  exact hasSum_geometric_of_lt_one hr_nonneg hr_lt_one

/-! ## 5. Exterior KMS Equivalence with Global Topological Splitting -/

/-- Any unitary `U` acting on the commutant (right) sheet `X ↦ rightMulC U X` commutes with
the entire exterior algebra `leftRegSet n`, leaves the exterior readout `A ↦ Tr(ρ A)` unchanged,
and preserves the exact exterior KMS identity on `M(W_R)`. -/
theorem exterior_kms_invariant_under_commutant_unitary {n : ℕ}
    (F : PositiveComplexDensityFactor n) (U : HSMat n) (hU_unit : Uᴴ * U = 1) :
    (∀ A X : HSMat n, rightMulC U (leftMulC A X) = leftMulC A (rightMulC U X)) ∧
    (∀ A : HSMat n,
      hsInnerC (rightMulC U F.r) (leftMulC A (rightMulC U F.r)) = (F.rho * A).trace) ∧
    (∀ A B : HSMat n,
      hsInnerC (rightMulC U F.r) (leftMulC (A * modularOpC F B) (rightMulC U F.r)) =
        hsInnerC (rightMulC U F.r) (leftMulC (B * A) (rightMulC U F.r))) := by
  have hU_right : U * Uᴴ = 1 := mul_eq_one_comm.mp hU_unit
  have hread : ∀ M : HSMat n,
      hsInnerC (rightMulC U F.r) (leftMulC M (rightMulC U F.r)) = (F.rho * M).trace := by
    intro M
    dsimp [hsInnerC, rightMulC, leftMulC, PositiveComplexDensityFactor.rho]
    rw [Matrix.conjTranspose_mul, F.r_herm]
    calc (Uᴴ * F.r * (M * (F.r * U))).trace
        = (Uᴴ * (F.r * M * F.r) * U).trace := by simp only [Matrix.mul_assoc]
      _ = (U * (Uᴴ * (F.r * M * F.r))).trace := Matrix.trace_mul_comm _ U
      _ = ((U * Uᴴ) * (F.r * M * F.r)).trace := by simp only [Matrix.mul_assoc]
      _ = (F.r * M * F.r).trace := by rw [hU_right, Matrix.one_mul]
      _ = (F.r * (F.r * M)).trace := Matrix.trace_mul_comm (F.r * M) F.r
      _ = (F.r * F.r * M).trace := by simp only [Matrix.mul_assoc]
  refine ⟨fun A X => (leftMulC_comm_rightMulC A U X).symm, hread, fun A B => ?_⟩
  rw [hread (A * modularOpC F B), hread (B * A)]
  exact modularOpC_kms_identity F A B

/-- Explicit global topological splitting on `M_2(ℂ)`: the untwisted right action `rightMulC 1`
and the `ℤ₂`-twisted right action `rightMulC pauliZ2` are both `ℂ`-linear unitary `ℤ₂`
involutions that share the identical exterior readout `A ↦ Tr(ρ A)` and exterior KMS identity
on `M(W_R)`, yet have genuinely distinct global `ℤ₂` fixed-point spaces and global overlaps. -/
theorem exterior_kms_global_topological_splitting_witness
    (F : PositiveComplexDensityFactor 2) :
    (∀ A : HSMat 2,
      hsInnerC (rightMulC (1 : HSMat 2) F.r) (leftMulC A (rightMulC (1 : HSMat 2) F.r)) =
        (F.rho * A).trace ∧
      hsInnerC (rightMulC pauliZ2 F.r) (leftMulC A (rightMulC pauliZ2 F.r)) =
        (F.rho * A).trace) ∧
    (∀ A B : HSMat 2,
      hsInnerC (rightMulC (1 : HSMat 2) F.r)
          (leftMulC (A * modularOpC F B) (rightMulC (1 : HSMat 2) F.r)) =
        hsInnerC (rightMulC (1 : HSMat 2) F.r)
          (leftMulC (B * A) (rightMulC (1 : HSMat 2) F.r)) ∧
      hsInnerC (rightMulC pauliZ2 F.r)
          (leftMulC (A * modularOpC F B) (rightMulC pauliZ2 F.r)) =
        hsInnerC (rightMulC pauliZ2 F.r)
          (leftMulC (B * A) (rightMulC pauliZ2 F.r))) ∧
    (rightMulC (1 : HSMat 2) !![0, 1; 0, 0] = !![0, 1; 0, 0] ∧
      rightMulC pauliZ2 !![0, 1; 0, 0] = -!![0, 1; 0, 0] ∧
      rightMulC pauliZ2 !![0, 1; 0, 0] ≠ !![0, 1; 0, 0]) ∧
    (hsInnerC (1 : HSMat 2) (rightMulC (1 : HSMat 2) (1 : HSMat 2)) ≠
      hsInnerC (1 : HSMat 2) (rightMulC pauliZ2 (1 : HSMat 2))) := by
  have h1 := exterior_kms_invariant_under_commutant_unitary F (1 : HSMat 2) (by simp)
  have hZ := exterior_kms_invariant_under_commutant_unitary F pauliZ2
    pauliZ2_involutive_and_unitary.2
  refine ⟨fun A => ⟨h1.2.1 A, hZ.2.1 A⟩, fun A B => ⟨h1.2.2 A B, hZ.2.2 A B⟩, ?_, ?_⟩
  · refine ⟨by simp [rightMulC], ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [rightMulC, pauliZ2, Matrix.mul_apply]
    · intro h
      have h01 := congrArg (fun M : HSMat 2 => M 0 1) h
      simp [rightMulC, pauliZ2, Matrix.mul_apply] at h01
      norm_num at h01
  · intro h
    have htr : hsInnerC (1 : HSMat 2) (rightMulC (1 : HSMat 2) (1 : HSMat 2)) = (2 : ℂ) := by
      dsimp [hsInnerC, rightMulC]
      simp [Matrix.trace, Matrix.diag]
    have htrZ : hsInnerC (1 : HSMat 2) (rightMulC pauliZ2 (1 : HSMat 2)) = 0 := by
      dsimp [hsInnerC, rightMulC, pauliZ2]
      simp [Matrix.trace, Matrix.diag]
    rw [htr, htrZ] at h
    norm_num at h

/-- Geometric cylinder half-period shift `(τ, σ) ↦ (τ, σ + β/2)` vs. Klein crosscap glide
`(τ, σ) ↦ (-τ, σ + β/2)`: both square to `cylinderTranslation β`, yet are globally distinct
(`τ`-orientation-preserving vs. `τ`-reversing) for every `τ ≠ 0`. -/
def cylinderHalfPeriod (β : ℝ) (p : CylinderPoint) : CylinderPoint :=
  (p.1, p.2 + β / 2)

theorem cylinder_vs_klein_global_splitting (β τ σ : ℝ) :
    cylinderHalfPeriod β (cylinderHalfPeriod β (τ, σ)) = cylinderTranslation β (τ, σ) ∧
    glide β (glide β (τ, σ)) = cylinderTranslation β (τ, σ) ∧
    (τ ≠ 0 → (cylinderHalfPeriod β (τ, σ)).1 ≠ (glide β (τ, σ)).1) := by
  refine ⟨?_, glide_comp_glide β (τ, σ), ?_⟩
  · dsimp [cylinderHalfPeriod, cylinderTranslation]
    ext <;> dsimp
    ring
  · intro hτ h
    dsimp [cylinderHalfPeriod, glide] at h
    exact hτ (by linarith)

/-! ## 6. Connes Order-Zero vs. First-Order Discipline -/

/-- Operator commutator `[T₁, T₂] = T₁ ∘ T₂ - T₂ ∘ T₁` on `ℂ`-linear endomorphisms of `HSMat n`. -/
def endComm {n : ℕ} (T₁ T₂ : HSMat n →ₗ[ℂ] HSMat n) : HSMat n →ₗ[ℂ] HSMat n :=
  T₁.comp T₂ - T₂.comp T₁

@[simp]
theorem endComm_apply {n : ℕ} (T₁ T₂ : HSMat n →ₗ[ℂ] HSMat n) (X : HSMat n) :
    endComm T₁ T₂ X = T₁ (T₂ X) - T₂ (T₁ X) := rfl

/-- Left multiplication `L_A(X) = A * X` as a `ℂ`-linear endomorphism of `HSMat n`. -/
def leftMulLM {n : ℕ} (A : HSMat n) : HSMat n →ₗ[ℂ] HSMat n where
  toFun := leftMulC A
  map_add' X Y := by simp [leftMulC, Matrix.mul_add]
  map_smul' c X := by simp [leftMulC]

@[simp]
theorem leftMulLM_apply {n : ℕ} (A X : HSMat n) :
    leftMulLM A X = leftMulC A X := rfl

/-- Right multiplication `R_B(X) = X * B` as a `ℂ`-linear endomorphism of `HSMat n`. -/
def rightMulLM {n : ℕ} (B : HSMat n) : HSMat n →ₗ[ℂ] HSMat n where
  toFun := rightMulC B
  map_add' X Y := by simp [rightMulC, Matrix.add_mul]
  map_smul' c X := by simp [rightMulC]

@[simp]
theorem rightMulLM_apply {n : ℕ} (B X : HSMat n) :
    rightMulLM B X = rightMulC B X := rfl

/-- Explicit Tomita identity `J (L_{bᴴ} (J X)) = R_b X` (`J⁻¹ = J`). -/
theorem adJ_leftMulC_conjTranspose {n : ℕ} (b X : HSMat n) :
    modularConjC (leftMulC bᴴ (modularConjC X)) = rightMulC b X := by
  dsimp [modularConjC, leftMulC, rightMulC]
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_conjTranspose]

/-- **Connes order-zero condition:** `[L_a, J L_{bᴴ} J⁻¹] = 0` holds unconditionally for all
`a, b : HSMat n`. -/
theorem connes_order_zero_holds {n : ℕ} (a b : HSMat n) :
    endComm (leftMulLM a) (rightMulLM b) = 0 ∧
    ∀ X : HSMat n,
      leftMulC a (modularConjC (leftMulC bᴴ (modularConjC X))) -
        modularConjC (leftMulC bᴴ (modularConjC (leftMulC a X))) = 0 := by
  refine ⟨?_, ?_⟩
  · apply LinearMap.ext
    intro X
    simp [leftMulC, rightMulC, Matrix.mul_assoc]
  · intro X
    rw [adJ_leftMulC_conjTranspose, adJ_leftMulC_conjTranspose]
    simp [leftMulC, rightMulC, Matrix.mul_assoc]

/-- **Connes first-order condition satisfied:** any Dirac operator of left-plus-right form
`D = L_{D₀} + R_{D₁}` satisfies `[[D, L_a], J L_{bᴴ} J⁻¹] = 0` for all `a, b : HSMat n`. -/
theorem connes_first_order_of_left_right_dirac {n : ℕ} (D₀ D₁ a b : HSMat n) :
    endComm (endComm (leftMulLM D₀ + rightMulLM D₁) (leftMulLM a)) (rightMulLM b) = 0 := by
  apply LinearMap.ext
  intro X
  simp only [endComm_apply, LinearMap.add_apply, leftMulLM_apply, rightMulLM_apply,
    leftMulC, rightMulC, LinearMap.zero_apply]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_assoc]
  abel

/-- Symmetric two-sided sandwich operator `D_M(X) = M * X * M` on `HSMat n`. -/
def twoSidedSandwichLM {n : ℕ} (M : HSMat n) : HSMat n →ₗ[ℂ] HSMat n where
  toFun X := M * X * M
  map_add' X Y := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by simp

@[simp]
theorem twoSidedSandwichLM_apply {n : ℕ} (M X : HSMat n) :
    twoSidedSandwichLM M X = M * X * M := rfl

theorem twoSidedSandwichLM_self_adjoint {n : ℕ} (M : HSMat n) (hM : Mᴴ = M)
    (X Y : HSMat n) :
    hsInnerC (twoSidedSandwichLM M X) Y = hsInnerC X (twoSidedSandwichLM M Y) := by
  dsimp [hsInnerC, twoSidedSandwichLM]
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hM]
  calc (M * (Xᴴ * M) * Y).trace
      = (M * ((Xᴴ * M) * Y)).trace := by simp only [Matrix.mul_assoc]
    _ = ((Xᴴ * M) * Y * M).trace := Matrix.trace_mul_comm M ((Xᴴ * M) * Y)
    _ = (Xᴴ * (M * Y * M)).trace := by simp only [Matrix.mul_assoc]

/-- **Explicit finite separation witness (order-zero vs. first-order):** on `M_2(ℂ)`, the
`ℂ`-linear, `hsInnerC`-self-adjoint operator `D_bad(X) = M * X * M` with `M = !![1, 0; 0, 0]`
satisfies Connes order-zero `[L_a, J L_{bᴴ} J⁻¹] = 0` for all `a, b`, yet violates Connes
first-order `[[D_bad, L_a], J L_{bᴴ} J⁻¹] = 0` at `a = b = !![0, 1; 0, 0]`, `X = !![0, 0; 1, 0]`. -/
theorem connes_order_zero_vs_first_order_witness :
    let M : HSMat 2 := !![1, 0; 0, 0]
    let a : HSMat 2 := !![0, 1; 0, 0]
    let b : HSMat 2 := !![0, 1; 0, 0]
    let X : HSMat 2 := !![0, 0; 1, 0]
    let D_bad := twoSidedSandwichLM M
    (∀ x y : HSMat 2, endComm (leftMulLM x) (rightMulLM y) = 0) ∧
    (∀ Y Z : HSMat 2, hsInnerC (D_bad Y) Z = hsInnerC Y (D_bad Z)) ∧
    (endComm (endComm D_bad (leftMulLM a)) (rightMulLM b) X ≠ 0) ∧
    (D_bad (leftMulC a (modularConjC (leftMulC bᴴ (modularConjC X)))) -
        leftMulC a (D_bad (modularConjC (leftMulC bᴴ (modularConjC X)))) -
        (modularConjC (leftMulC bᴴ (modularConjC (D_bad (leftMulC a X)))) -
          modularConjC (leftMulC bᴴ (modularConjC (leftMulC a (D_bad X))))) ≠ 0) := by
  dsimp only
  let M : HSMat 2 := !![1, 0; 0, 0]
  let a : HSMat 2 := !![0, 1; 0, 0]
  let b : HSMat 2 := !![0, 1; 0, 0]
  let X : HSMat 2 := !![0, 0; 1, 0]
  have hM : Mᴴ = M := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M]
  have hne : endComm (endComm (twoSidedSandwichLM M) (leftMulLM a)) (rightMulLM b) X ≠ 0 := by
    intro h
    simp only [endComm_apply, twoSidedSandwichLM_apply, leftMulLM_apply, rightMulLM_apply,
      leftMulC, rightMulC] at h
    have h01 := congrArg (fun K : HSMat 2 => K 0 1) h
    simp [M, a, b, X] at h01
  refine ⟨fun x y => (connes_order_zero_holds x y).1,
    twoSidedSandwichLM_self_adjoint M hM, hne, ?_⟩
  intro h
  apply hne
  simp only [endComm_apply, twoSidedSandwichLM_apply, leftMulLM_apply, rightMulLM_apply,
    rightMulC, Matrix.sub_mul, M, a, b, X]
  simpa only [twoSidedSandwichLM_apply, adJ_leftMulC_conjTranspose, rightMulC] using h

end InfoGeometry.Canonical.FiniteGNSTomitaCrosscapBridge
