/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
module

public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open scoped Matrix

set_option autoImplicit false

/-!
# Dirac–Walecka Elliptic Sobolev Regularity $H^1(\mathbb{R}^3, \mathbb{C}^4)$

Formalizes the 3+1D massive Dirac–Walecka operator on tempered distributions
`𝓢'(EuclideanSpace ℝ (Fin 3), EuclideanSpace ℂ (Fin 4))` built directly on Mathlib's
`TemperedDistribution.MemSobolev` and `fourierMultiplierCLM`:

1. **4×4 Hermitian Clifford Dirac Matrices (`alphaMat`, `betaMat`)**:
   - Exact Hermiticity `αⱼᴴ = αⱼ`, `βᴴ = β`, involution `αⱼ² = 1`, `β² = 1`, Clifford
     anticommutation `αⱼ αₖ + αₖ αⱼ = 0` (`j ≠ k`), `αⱼ β + β αⱼ = 0`, and explicit
     `T16` non-commutativity witness `α₀ α₁ ≠ α₁ α₀`.
   - Exact elliptic symbol identity `(diracSymbol ξ M)^2 = (‖ξ‖^2 + M^2) • 1`.
2. **Spinor Matrix Lifting on `Lp` and `𝓢'(Space3, Spinor4)`**:
   - `spinorPostcomp` lifts `Spinor4 →L[ℂ] Spinor4` to `𝓢'(Space3, Spinor4)` commuting with
     `𝓕`, `𝓕⁻`, `smulLeftCLM`, `fourierMultiplierCLM`, `besselPotential`, and `∂_{m}`, and
     preserving `MemSobolev s 2`.
3. **Dirac Operator `diracOp M : H¹(ℝ³, ℂ⁴) → L²(ℝ³, ℂ⁴)` & Elliptic Regularity**:
   - Boundedness `MemSobolev s 2 u → MemSobolev (s - 1) 2 (diracOp M u)` (in particular `H¹ → L²`).
   - Unconditional graph regularity `MemSobolev 0 2 u → MemSobolev 0 2 (diracOp M u) → MemSobolev 1 2 u`
     via the global Clifford parametrix with denominator `1 + (2π)^2 ‖p‖^2 + M^2`.
   - Elliptic $H^1(\mathbb{R}^3, \mathbb{C}^4)$ regularity for nonzero mass:
     `M ≠ 0 → MemSobolev 0 2 (diracOp M u) → MemSobolev 1 2 u` (and the `MemSobolev 0 2 u`
     combined statement).
4. **Bounded Walecka Potential Stability (`waleckaPot`)**:
   - Bounded smooth scalar/vector potentials `(S_pot, V_pot : Space3 → ℝ)` preserve `L²`,
     so `(diracOp M + waleckaPot S_pot V_pot)` maps `H¹ → L²` and preserves full $H^1$
     elliptic regularity.
-/

noncomputable section

namespace InfoGeometry.Physics.DiracWaleckaSobolevRegularity

open FourierTransform TemperedDistribution MeasureTheory
open scoped LineDeriv Real SchwartzMap BoundedContinuousFunction

/-- Spatial domain `ℝ³` equipped with standard Euclidean norm and inner product. -/
abbrev Space3 := EuclideanSpace ℝ (Fin 3)

/-- Dirac 4-spinor fiber `ℂ⁴` equipped with standard Hilbert inner product. -/
abbrev Spinor4 := EuclideanSpace ℂ (Fin 4)

/-! ## Section 1: 4×4 Hermitian Clifford Dirac Matrices & Elliptic Symbol Identity -/

section CliffordDiracMatrices

/-- Dirac `α_j` matrices (`j = 0, 1, 2`) in the standard Dirac–Pauli representation. -/
def alphaMat (j : Fin 3) : Matrix (Fin 4) (Fin 4) ℂ :=
  match j with
  | 0 => !![0, 0, 0, 1;
            0, 0, 1, 0;
            0, 1, 0, 0;
            1, 0, 0, 0]
  | 1 => !![0, 0, 0, -Complex.I;
            0, 0, Complex.I, 0;
            0, -Complex.I, 0, 0;
            Complex.I, 0, 0, 0]
  | 2 => !![0, 0, 1, 0;
            0, 0, 0, -1;
            1, 0, 0, 0;
            0, -1, 0, 0]

/-- Dirac `β = diag(1, 1, -1, -1)` mass matrix. -/
def betaMat : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1, 0, 0, 0;
     0, 1, 0, 0;
     0, 0, -1, 0;
     0, 0, 0, -1]

theorem alphaMat_hermitian (j : Fin 3) : (alphaMat j)ᴴ = alphaMat j := by
  fin_cases j <;>
    · ext a b
      fin_cases a <;> fin_cases b <;>
        simp [alphaMat, Matrix.conjTranspose_apply]

theorem betaMat_hermitian : betaMatᴴ = betaMat := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [betaMat, Matrix.conjTranspose_apply]

theorem alphaMat_sq (j : Fin 3) : alphaMat j * alphaMat j = 1 := by
  fin_cases j <;>
    · ext a b
      fin_cases a <;> fin_cases b <;>
        simp [alphaMat, Matrix.mul_apply, Fin.sum_univ_four]

theorem betaMat_sq : betaMat * betaMat = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [betaMat, Matrix.mul_apply, Fin.sum_univ_four]

theorem alphaMat_anticomm {j k : Fin 3} (hjk : j ≠ k) :
    alphaMat j * alphaMat k + alphaMat k * alphaMat j = 0 := by
  fin_cases j <;> fin_cases k
  · exact absurd rfl hjk
  · ext a b; fin_cases a <;> fin_cases b <;>
      simp [alphaMat, Matrix.mul_apply, Fin.sum_univ_four]
  · ext a b; fin_cases a <;> fin_cases b <;>
      simp [alphaMat, Matrix.mul_apply, Fin.sum_univ_four]
  · ext a b; fin_cases a <;> fin_cases b <;>
      simp [alphaMat, Matrix.mul_apply, Fin.sum_univ_four]
  · exact absurd rfl hjk
  · ext a b; fin_cases a <;> fin_cases b <;>
      simp [alphaMat, Matrix.mul_apply, Fin.sum_univ_four]
  · ext a b; fin_cases a <;> fin_cases b <;>
      simp [alphaMat, Matrix.mul_apply, Fin.sum_univ_four]
  · ext a b; fin_cases a <;> fin_cases b <;>
      simp [alphaMat, Matrix.mul_apply, Fin.sum_univ_four]
  · exact absurd rfl hjk

theorem alphaMat_betaMat_anticomm (j : Fin 3) :
    alphaMat j * betaMat + betaMat * alphaMat j = 0 := by
  fin_cases j <;>
    · ext a b
      fin_cases a <;> fin_cases b <;>
        simp [alphaMat, betaMat, Matrix.mul_apply, Fin.sum_univ_four]

/-- First Dirac `α` generator `α₀ : Matrix (Fin 4) (Fin 4) ℂ`. -/
def alpha0 : Matrix (Fin 4) (Fin 4) ℂ := alphaMat 0

/-- Second Dirac `α` generator `α₁ : Matrix (Fin 4) (Fin 4) ℂ`. -/
def alpha1 : Matrix (Fin 4) (Fin 4) ℂ := alphaMat 1

/-- Explicit `T16` non-commutativity witness for 4×4 Clifford Dirac matrices (`α₀ α₁ ≠ α₁ α₀`). -/
theorem alphaMat_noncomm_witness : alpha0 * alpha1 ≠ alpha1 * alpha0 := by
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M 0 0) h
  simp [alpha0, alpha1, alphaMat, Matrix.mul_apply, Fin.sum_univ_four] at h00
  have him := congrArg Complex.im h00
  simp at him
  norm_num at him

/-- Momentum-space Dirac symbol `D(ξ, M) = ∑ j, ξ_j α_j + M β` in `Matrix (Fin 4) (Fin 4) ℂ`. -/
def diracSymbol (ξ : Space3) (M : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (∑ j : Fin 3, (ξ j : ℂ) • alphaMat j) + (M : ℂ) • betaMat

theorem diracSymbol_hermitian (ξ : Space3) (M : ℝ) :
    (diracSymbol ξ M)ᴴ = diracSymbol ξ M := by
  unfold diracSymbol
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
    betaMat_hermitian]
  simp only [star_trivial, Complex.star_def, Complex.conj_ofReal]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.conjTranspose_smul, alphaMat_hermitian, Complex.star_def, Complex.conj_ofReal]

/-- Exact Clifford elliptic symbol identity: `D(ξ, M)² = (‖ξ‖² + M²) • I₄`. -/
theorem diracSymbol_sq (ξ : Space3) (M : ℝ) :
    diracSymbol ξ M * diracSymbol ξ M =
      ((‖ξ‖ ^ 2 + M ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  have hNormSq : ‖ξ‖ ^ 2 = (ξ 0) ^ 2 + (ξ 1) ^ 2 + (ξ 2) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  have h01 : alphaMat 0 * alphaMat 1 + alphaMat 1 * alphaMat 0 = 0 :=
    alphaMat_anticomm (by decide)
  have h02 : alphaMat 0 * alphaMat 2 + alphaMat 2 * alphaMat 0 = 0 :=
    alphaMat_anticomm (by decide)
  have h12 : alphaMat 1 * alphaMat 2 + alphaMat 2 * alphaMat 1 = 0 :=
    alphaMat_anticomm (by decide)
  have h0b : alphaMat 0 * betaMat + betaMat * alphaMat 0 = 0 := alphaMat_betaMat_anticomm 0
  have h1b : alphaMat 1 * betaMat + betaMat * alphaMat 1 = 0 := alphaMat_betaMat_anticomm 1
  have h2b : alphaMat 2 * betaMat + betaMat * alphaMat 2 = 0 := alphaMat_betaMat_anticomm 2
  have h01' : alphaMat 1 * alphaMat 0 = -(alphaMat 0 * alphaMat 1) :=
    eq_neg_of_add_eq_zero_right h01
  have h02' : alphaMat 2 * alphaMat 0 = -(alphaMat 0 * alphaMat 2) :=
    eq_neg_of_add_eq_zero_right h02
  have h12' : alphaMat 2 * alphaMat 1 = -(alphaMat 1 * alphaMat 2) :=
    eq_neg_of_add_eq_zero_right h12
  have h0b' : betaMat * alphaMat 0 = -(alphaMat 0 * betaMat) :=
    eq_neg_of_add_eq_zero_right h0b
  have h1b' : betaMat * alphaMat 1 = -(alphaMat 1 * betaMat) :=
    eq_neg_of_add_eq_zero_right h1b
  have h2b' : betaMat * alphaMat 2 = -(alphaMat 2 * betaMat) :=
    eq_neg_of_add_eq_zero_right h2b
  unfold diracSymbol
  rw [Fin.sum_univ_three]
  simp only [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
  rw [alphaMat_sq 0, alphaMat_sq 1, alphaMat_sq 2, betaMat_sq, h01', h02', h12', h0b', h1b', h2b']
  simp only [smul_add, smul_neg, smul_smul]
  rw [mul_comm (ξ 1 : ℂ) (ξ 0 : ℂ), mul_comm (ξ 2 : ℂ) (ξ 0 : ℂ),
    mul_comm (ξ 2 : ℂ) (ξ 1 : ℂ), mul_comm (M : ℂ) (ξ 0 : ℂ),
    mul_comm (M : ℂ) (ξ 1 : ℂ), mul_comm (M : ℂ) (ξ 2 : ℂ)]
  simp only [hNormSq, Complex.ofReal_add, Complex.ofReal_pow, add_smul]
  simp only [← sq]
  abel

end CliffordDiracMatrices

/-! ## Section 2: Spinor Matrix Lifting on `Lp` and `𝓢'(Space3, Spinor4)` -/

section SpinorLifting

/-- Continuous linear map on `Spinor4` induced by a `4 × 4` complex matrix. -/
def matToSpinorCLM (A : Matrix (Fin 4) (Fin 4) ℂ) : Spinor4 →L[ℂ] Spinor4 :=
  A.toEuclideanLin.toContinuousLinearMap

theorem matToSpinorCLM_one : matToSpinorCLM (1 : Matrix (Fin 4) (Fin 4) ℂ) = 1 := by
  ext x i
  simp [matToSpinorCLM, Matrix.toEuclideanLin]

theorem matToSpinorCLM_mul (A B : Matrix (Fin 4) (Fin 4) ℂ) :
    matToSpinorCLM (A * B) = matToSpinorCLM A ∘L matToSpinorCLM B := by
  ext x i
  change ((A * B).toEuclideanLin x) i = (A.toEuclideanLin (B.toEuclideanLin x)) i
  have hMul : (A * B).toEuclideanLin = A.toEuclideanLin.comp B.toEuclideanLin := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal,
      Matrix.toLin_mul (EuclideanSpace.basisFun (Fin 4) ℂ).toBasis
        (EuclideanSpace.basisFun (Fin 4) ℂ).toBasis]
  rw [hMul]
  rfl

theorem matToSpinorCLM_add (A B : Matrix (Fin 4) (Fin 4) ℂ) :
    matToSpinorCLM (A + B) = matToSpinorCLM A + matToSpinorCLM B := by
  ext x i
  simp [matToSpinorCLM, map_add]

theorem matToSpinorCLM_smul (c : ℂ) (A : Matrix (Fin 4) (Fin 4) ℂ) :
    matToSpinorCLM (c • A) = c • matToSpinorCLM A := by
  ext x i
  simp [matToSpinorCLM, map_smul]

/-- Post-composition by a spinor operator `T : Spinor4 →L[ℂ] Spinor4` on tempered
distributions `𝓢'(Space3, Spinor4)`. -/
def spinorPostcomp (T : Spinor4 →L[ℂ] Spinor4) :
    𝓢'(Space3, Spinor4) →L[ℂ] 𝓢'(Space3, Spinor4) :=
  PointwiseConvergenceCLM.postcomp 𝓢(Space3, ℂ) T

@[simp]
theorem spinorPostcomp_apply_apply (T : Spinor4 →L[ℂ] Spinor4)
    (u : 𝓢'(Space3, Spinor4)) (φ : 𝓢(Space3, ℂ)) :
    spinorPostcomp T u φ = T (u φ) :=
  rfl

theorem spinorPostcomp_id :
    spinorPostcomp (ContinuousLinearMap.id ℂ Spinor4) = ContinuousLinearMap.id ℂ _ := by
  ext u φ
  rfl

theorem spinorPostcomp_comp (T₁ T₂ : Spinor4 →L[ℂ] Spinor4) :
    spinorPostcomp (T₁ ∘L T₂) = spinorPostcomp T₁ ∘L spinorPostcomp T₂ := by
  ext u φ
  rfl

theorem spinorPostcomp_add (T₁ T₂ : Spinor4 →L[ℂ] Spinor4) :
    spinorPostcomp (T₁ + T₂) = spinorPostcomp T₁ + spinorPostcomp T₂ := by
  ext u φ
  simp

theorem spinorPostcomp_smul (c : ℂ) (T : Spinor4 →L[ℂ] Spinor4) :
    spinorPostcomp (c • T) = c • spinorPostcomp T := by
  ext u φ
  simp

theorem spinorPostcomp_fourier (T : Spinor4 →L[ℂ] Spinor4) (u : 𝓢'(Space3, Spinor4)) :
    𝓕 (spinorPostcomp T u) = spinorPostcomp T (𝓕 u) := by
  ext φ
  rfl

theorem spinorPostcomp_fourierInv (T : Spinor4 →L[ℂ] Spinor4) (u : 𝓢'(Space3, Spinor4)) :
    𝓕⁻ (spinorPostcomp T u) = spinorPostcomp T (𝓕⁻ u) := by
  ext φ
  rfl

theorem spinorPostcomp_smulLeftCLM (T : Spinor4 →L[ℂ] Spinor4) (g : Space3 → ℂ)
    (u : 𝓢'(Space3, Spinor4)) :
    smulLeftCLM Spinor4 g (spinorPostcomp T u) = spinorPostcomp T (smulLeftCLM Spinor4 g u) := by
  ext φ
  rfl

theorem spinorPostcomp_fourierMultiplierCLM (T : Spinor4 →L[ℂ] Spinor4) (g : Space3 → ℂ)
    (u : 𝓢'(Space3, Spinor4)) :
    fourierMultiplierCLM Spinor4 g (spinorPostcomp T u) =
      spinorPostcomp T (fourierMultiplierCLM Spinor4 g u) := by
  ext φ
  rfl

theorem spinorPostcomp_besselPotential (T : Spinor4 →L[ℂ] Spinor4) (s : ℝ)
    (u : 𝓢'(Space3, Spinor4)) :
    besselPotential Space3 Spinor4 s (spinorPostcomp T u) =
      spinorPostcomp T (besselPotential Space3 Spinor4 s u) := by
  ext φ
  rfl

theorem spinorPostcomp_lineDerivOp (T : Spinor4 →L[ℂ] Spinor4) (m : Space3)
    (u : 𝓢'(Space3, Spinor4)) :
    ∂_{m} (spinorPostcomp T u) = spinorPostcomp T (∂_{m} u) := by
  ext φ
  rfl

theorem compLp_toTemperedDistribution (T : Spinor4 →L[ℂ] Spinor4)
    (f : Lp Spinor4 2 (volume : Measure Space3)) :
    ((T.compLp f : Lp Spinor4 2 (volume : Measure Space3)) : 𝓢'(Space3, Spinor4)) =
      spinorPostcomp T (f : 𝓢'(Space3, Spinor4)) := by
  refine ContinuousLinearMap.ext fun φ => ?_
  have h1 : Integrable (fun x : Space3 => φ x • f x) (volume : Measure Space3) :=
    memLp_one_iff_integrable.1 <|
      (ContinuousLinearMap.lsmul ℂ ℂ (E := Spinor4)).memLp_of_bilin 1
        (φ.memLp 2 volume) (Lp.memLp f)
  have hComm := T.integral_comp_comm h1
  have hCoe : ∀ᵐ x ∂(volume : Measure Space3), T (φ x • f x) = φ x • T.compLp f x := by
    filter_upwards [T.coeFn_compLp f] with x hx
    rw [map_smul, hx]
  calc
    (T.compLp f : 𝓢'(Space3, Spinor4)) φ
        = ∫ x : Space3, φ x • T.compLp f x := Lp.toTemperedDistribution_apply (T.compLp f) φ
    _ = ∫ x : Space3, T (φ x • f x) := (integral_congr_ae hCoe).symm
    _ = T (∫ x : Space3, φ x • f x) := hComm
    _ = spinorPostcomp T (f : 𝓢'(Space3, Spinor4)) φ := by
        simp [spinorPostcomp_apply_apply, Lp.toTemperedDistribution_apply]

/-- Spinor matrix post-composition preserves `MemSobolev s 2` for every Sobolev order `s`. -/
theorem memSobolev_spinorPostcomp {s : ℝ} (T : Spinor4 →L[ℂ] Spinor4)
    {u : 𝓢'(Space3, Spinor4)} (hu : MemSobolev s 2 u) :
    MemSobolev s 2 (spinorPostcomp T u) := by
  obtain ⟨f', hf'⟩ := hu
  refine ⟨T.compLp f', ?_⟩
  rw [spinorPostcomp_besselPotential, hf', compLp_toTemperedDistribution]

/-- Bounded temperate-growth scalar multipliers preserve `L²` (`MemSobolev 0 2`). -/
theorem memSobolev_zero_smulLeftCLM_of_bounded {u : 𝓢'(Space3, Spinor4)}
    (hu : MemSobolev 0 2 u) {g : Space3 → ℂ} (hg₁ : g.HasTemperateGrowth)
    (hg₂ : ∃ C, ∀ x, ‖g x‖ ≤ C) :
    MemSobolev 0 2 (smulLeftCLM Spinor4 g u) := by
  rw [memSobolev_zero_iff] at hu ⊢
  obtain ⟨f', hf'⟩ := hu
  obtain ⟨C, hC⟩ := hg₂
  have hg_mem : MemLp g ⊤ (volume : Measure Space3) :=
    memLp_top_of_bound hg₁.1.continuous.aestronglyMeasurable C (Filter.Eventually.of_forall hC)
  refine ⟨hg_mem.toLp g • f', ?_⟩
  rw [MeasureTheory.Lp.toTemperedDistribution_smul_eq hg₁, hf']

end SpinorLifting

/-! ## Section 3: Spatial Dirac Operator & $H^1(\mathbb{R}^3, \mathbb{C}^4)$ Elliptic Regularity -/

section DiracOperatorAndRegularity

/-- Standard coordinate basis vector `e_j` of `ℝ³`. -/
def diracCoordVec (j : Fin 3) : Space3 :=
  EuclideanSpace.basisFun (Fin 3) ℝ j

/-- The massive 3D spatial Dirac operator `D_M = ∑_j (-i α_j ∂_j) + M β` on `𝓢'(ℝ³, ℂ⁴)`. -/
def diracOp (M : ℝ) : 𝓢'(Space3, Spinor4) →L[ℂ] 𝓢'(Space3, Spinor4) :=
  (∑ j : Fin 3,
    (-Complex.I) • (spinorPostcomp (matToSpinorCLM (alphaMat j)) ∘L
      LineDeriv.lineDerivOpCLM ℂ 𝓢'(Space3, Spinor4) (diracCoordVec j))) +
    (M : ℂ) • spinorPostcomp (matToSpinorCLM betaMat)

theorem diracOp_apply (M : ℝ) (u : 𝓢'(Space3, Spinor4)) :
    diracOp M u =
      (∑ j : Fin 3,
        (-Complex.I) • spinorPostcomp (matToSpinorCLM (alphaMat j)) (∂_{diracCoordVec j} u)) +
      (M : ℂ) • spinorPostcomp (matToSpinorCLM betaMat) u := by
  simp only [diracOp, ContinuousLinearMap.add_apply, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply]
  rfl

/-- Exact Fourier symbol action of `diracOp M`:
`𝓕 (D_M u) = ∑_j α_j (2π p_j · 𝓕 u) + β (M · 𝓕 u)`. -/
theorem fourier_diracOp (M : ℝ) (u : 𝓢'(Space3, Spinor4)) :
    𝓕 (diracOp M u) =
      (∑ j : Fin 3,
        spinorPostcomp (matToSpinorCLM (alphaMat j))
          (smulLeftCLM Spinor4 (fun p : Space3 => ((2 * π * p j : ℝ) : ℂ)) (𝓕 u))) +
      spinorPostcomp (matToSpinorCLM betaMat)
        (smulLeftCLM Spinor4 (fun _ : Space3 => (M : ℂ)) (𝓕 u)) := by
  rw [diracOp_apply, FourierTransform.fourier_add, FourierTransform.fourier_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [FourierTransform.fourier_smul, spinorPostcomp_fourier,
      TemperedDistribution.fourier_lineDerivOp_eq]
    have hInn : (fun p : Space3 => Complex.ofReal (inner ℝ p (diracCoordVec j))) =
        fun p : Space3 => (p j : ℂ) := by
      ext p
      congr 1
      rw [diracCoordVec, EuclideanSpace.basisFun_apply, PiLp.inner_apply, Fin.sum_univ_three]
      fin_cases j <;> simp
    have hTemp1 : (fun p : Space3 => (p j : ℂ)).HasTemperateGrowth := by
      have : (fun p : Space3 => (p j : ℂ)) =
          fun p : Space3 => Complex.ofReal (inner ℝ p (diracCoordVec j)) := hInn.symm
      rw [this]
      fun_prop
    have hTemp2 : (fun p : Space3 => ((2 * π * p j : ℝ) : ℂ)).HasTemperateGrowth := by
      have : (fun p : Space3 => ((2 * π * p j : ℝ) : ℂ)) =
          (fun _ : Space3 => (2 * π : ℂ)) * fun p : Space3 => (p j : ℂ) := by
        ext p
        simp [mul_assoc]
      rw [this]
      exact (Function.HasTemperateGrowth.const (2 * π : ℂ)).mul hTemp1
    rw [hInn, ← ContinuousLinearMap.map_smul, smul_smul]
    have hCoeff : (-Complex.I) * (2 * ↑π * Complex.I) = (2 * π : ℂ) := by
      calc
        (-Complex.I) * (2 * ↑π * Complex.I)
            = -(2 * ↑π) * (Complex.I * Complex.I) := by ring
        _ = -(2 * ↑π) * (-1) := by rw [Complex.I_mul_I]
        _ = (2 * π : ℂ) := by ring
    rw [hCoeff, ← ContinuousLinearMap.smul_apply, ← smulLeftCLM_smul hTemp1 (2 * π : ℂ)]
    have hEqFn : (2 * π : ℂ) • (fun p : Space3 => (p j : ℂ)) =
        fun p : Space3 => ((2 * π * p j : ℝ) : ℂ) := by
      ext p
      simp [mul_assoc]
    rw [hEqFn]
  · rw [FourierTransform.fourier_smul, spinorPostcomp_fourier, ← smulLeftCLM_const,
      spinorPostcomp_smulLeftCLM]

/-- `diracOp M` is bounded from `H^s(ℝ³, ℂ⁴)` to `H^{s - 1}(ℝ³, ℂ⁴)` for every `s : ℝ`. -/
theorem diracOp_maps_sobolev (M s : ℝ) {u : 𝓢'(Space3, Spinor4)} (hu : MemSobolev s 2 u) :
    MemSobolev (s - 1) 2 (diracOp M u) := by
  rw [diracOp_apply]
  refine MemSobolev.add ?_ ?_
  · rw [Fin.sum_univ_three]
    haveI : Fact (1 ≤ (2 : ENNReal)) := ⟨by norm_num⟩
    have h0 : MemSobolev (s - 1) 2 (∂_{diracCoordVec 0} u) := hu.lineDerivOp
    have h1 : MemSobolev (s - 1) 2 (∂_{diracCoordVec 1} u) := hu.lineDerivOp
    have h2 : MemSobolev (s - 1) 2 (∂_{diracCoordVec 2} u) := hu.lineDerivOp
    have h0s : MemSobolev (s - 1) 2 (spinorPostcomp (matToSpinorCLM (alphaMat 0)) (∂_{diracCoordVec 0} u)) :=
      memSobolev_spinorPostcomp _ h0
    have h1s : MemSobolev (s - 1) 2 (spinorPostcomp (matToSpinorCLM (alphaMat 1)) (∂_{diracCoordVec 1} u)) :=
      memSobolev_spinorPostcomp _ h1
    have h2s : MemSobolev (s - 1) 2 (spinorPostcomp (matToSpinorCLM (alphaMat 2)) (∂_{diracCoordVec 2} u)) :=
      memSobolev_spinorPostcomp _ h2
    refine MemSobolev.add (MemSobolev.add ?_ ?_) ?_
    · exact MemSobolev.smul (s := s - 1) (p := 2) (-Complex.I) h0s
    · exact MemSobolev.smul (s := s - 1) (p := 2) (-Complex.I) h1s
    · exact MemSobolev.smul (s := s - 1) (p := 2) (-Complex.I) h2s
  · haveI : Fact (1 ≤ (2 : ENNReal)) := ⟨by norm_num⟩
    exact MemSobolev.smul (s := s - 1) (p := 2) (M : ℂ) (memSobolev_spinorPostcomp (matToSpinorCLM betaMat)
      (hu.mono (by linarith)))

/-- Boundedness `diracOp M : H¹(ℝ³, ℂ⁴) → L²(ℝ³, ℂ⁴)`. -/
theorem diracOp_maps_H1_to_L2 (M : ℝ) {u : 𝓢'(Space3, Spinor4)} (hu : MemSobolev 1 2 u) :
    MemSobolev 0 2 (diracOp M u) := by
  simpa using diracOp_maps_sobolev M 1 hu

/-! ### Helper Bounds & Temperate Growth for the Clifford Elliptic Parametrix -/

private theorem two_pi_gt_one : (1 : ℝ) < 2 * π := by
  have hpi : (3 : ℝ) < π := Real.pi_gt_three
  linarith

private theorem hasTemperateGrowth_const_add_mul_norm_sq_rpow
    {c d : ℝ} (hc : 0 < c) (hd : 0 ≤ d) (r : ℝ) :
    (fun p : Space3 => (c + d * ‖p‖ ^ 2) ^ r).HasTemperateGrowth := by
  let L : Space3 →L[ℝ] Space3 := Real.sqrt (d / c) • ContinuousLinearMap.id ℝ Space3
  have hEq : (fun p : Space3 => (c + d * ‖p‖ ^ 2) ^ r) =
      fun p : Space3 => c ^ r * (1 + ‖L p‖ ^ 2) ^ r := by
    ext p
    have hL : ‖L p‖ ^ 2 = (d / c) * ‖p‖ ^ 2 := by
      simp only [L, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, norm_smul,
        Real.norm_eq_abs, mul_pow, sq_abs, Real.sq_sqrt (div_nonneg hd hc.le)]
    rw [← Real.mul_rpow hc.le (by positivity : 0 ≤ 1 + ‖L p‖ ^ 2)]
    congr 1
    rw [hL]
    field_simp [hc.ne']
  rw [hEq]
  have hBase : (fun p : Space3 => (1 + ‖L p‖ ^ 2) ^ r).HasTemperateGrowth :=
    (Function.hasTemperateGrowth_one_add_norm_sq_rpow Space3 r).comp L.hasTemperateGrowth
  exact (Function.HasTemperateGrowth.const (c ^ r)).mul hBase

private theorem hasTemperateGrowth_coord_complex (j : Fin 3) :
    (fun p : Space3 => (p j : ℂ)).HasTemperateGrowth := by
  have hEq : (fun p : Space3 => (p j : ℂ)) =
      fun p : Space3 => Complex.ofReal (inner ℝ p (diracCoordVec j)) := by
    ext p
    congr 1
    rw [diracCoordVec, EuclideanSpace.basisFun_apply, PiLp.inner_apply, Fin.sum_univ_three]
    fin_cases j <;> simp
  rw [hEq]
  fun_prop

private lemma two_pi_coord_sq_le_norm_sq (p : Space3) (j : Fin 3) :
    (2 * π * p j) ^ 2 ≤ (2 * π) ^ 2 * ‖p‖ ^ 2 := by
  have hcoord : (p j) ^ 2 ≤ ‖p‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    fin_cases j <;> dsimp <;> nlinarith [sq_nonneg (p 0), sq_nonneg (p 1), sq_nonneg (p 2)]
  calc
    (2 * π * p j) ^ 2 = (2 * π) ^ 2 * (p j) ^ 2 := by ring
    _ ≤ (2 * π) ^ 2 * ‖p‖ ^ 2 := mul_le_mul_of_nonneg_left hcoord (sq_nonneg _)

private lemma dirac_rearrange16_cancel {E : Type*} [AddCommGroup E]
    {d0 d1 d2 dm x01 x02 x12 x0b x1b x2b x10 x20 x21 xb0 xb1 xb2 : E}
    (h01 : x01 + x10 = 0) (h02 : x02 + x20 = 0) (h12 : x12 + x21 = 0)
    (h0b : x0b + xb0 = 0) (h1b : x1b + xb1 = 0) (h2b : x2b + xb2 = 0)
    {rhs : E} (hsum : d0 + (d1 + (d2 + dm)) = rhs) :
    d0 + (x01 + (x02 + (x0b + (x10 + (d1 + (x12 + (x1b + (x20 + (x21 + (d2 + (x2b +
        (xb0 + (xb1 + (xb2 + dm)))))))))))))) = rhs := by
  calc
    _ = (d0 + (d1 + (d2 + dm))) +
        ((x01 + x10) + ((x02 + x20) + ((x12 + x21) + ((x0b + xb0) + ((x1b + xb1) + (x2b + xb2)))))) := by
      abel
    _ = rhs := by
      rw [h01, h02, h12, h0b, h1b, h2b, add_zero, add_zero, add_zero, add_zero, add_zero, add_zero,
        hsum]

set_option maxHeartbeats 400000 in
/-- Unconditional $H^1(\mathbb{R}^3, \mathbb{C}^4)$ regularity from `u ∈ L²` and `D_M u ∈ L²`
(valid for every mass `M : ℝ`), via the global Clifford elliptic parametrix. -/
theorem diracOp_H1_regularity (M : ℝ) (u : 𝓢'(Space3, Spinor4))
    (hu : MemSobolev 0 2 u) (hDu : MemSobolev 0 2 (diracOp M u)) :
    MemSobolev 1 2 u := by
  let Q : Space3 → ℝ := fun p => (1 + M ^ 2) + (2 * π) ^ 2 * ‖p‖ ^ 2
  have hQ_pos : ∀ p : Space3, 0 < Q p := fun p => by
    dsimp [Q]
    positivity
  have h1_le_Q : ∀ p : Space3, 1 + ‖p‖ ^ 2 ≤ Q p := fun p => by
    dsimp [Q]
    have h2pi : (1 : ℝ) ≤ (2 * π) ^ 2 := by nlinarith [two_pi_gt_one]
    nlinarith [sq_nonneg M, sq_nonneg ‖p‖]
  let w : Space3 → ℝ := fun p => (1 + ‖p‖ ^ 2) ^ (1 / 2 : ℝ) * (Q p) ^ (-1 / 2 : ℝ)
  have hTempQinv : (fun p : Space3 => (Q p) ^ (-1 / 2 : ℝ)).HasTemperateGrowth :=
    hasTemperateGrowth_const_add_mul_norm_sq_rpow (by positivity) (sq_nonneg _) (-1 / 2)
  have hTempQinv1 : (fun p : Space3 => (Q p) ^ (-1 : ℝ)).HasTemperateGrowth :=
    hasTemperateGrowth_const_add_mul_norm_sq_rpow (by positivity) (sq_nonneg _) (-1)
  have hTemp1p : (fun p : Space3 => (1 + ‖p‖ ^ 2) ^ (1 / 2 : ℝ)).HasTemperateGrowth :=
    Function.hasTemperateGrowth_one_add_norm_sq_rpow Space3 (1 / 2)
  have hTempW : w.HasTemperateGrowth := hTemp1p.mul hTempQinv
  have hw_bound : ∀ p : Space3, |w p| ≤ 1 := fun p => by
    have hw_nn : 0 ≤ w p := by
      dsimp [w]
      positivity
    rw [abs_of_nonneg hw_nn]
    dsimp [w]
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (hQ_pos p).le,
      ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos (hQ_pos p) _)]
    exact Real.rpow_le_rpow (by positivity) (h1_le_Q p) (by norm_num)
  let g0 : Space3 → ℂ := fun p => ((w p * (Q p) ^ (-1 / 2 : ℝ) : ℝ) : ℂ)
  let gj : Fin 3 → Space3 → ℂ := fun j p =>
    ((w p * (Q p) ^ (-1 / 2 : ℝ) * (2 * π * p j) : ℝ) : ℂ)
  let gM : Space3 → ℂ := fun p => ((w p * (Q p) ^ (-1 / 2 : ℝ) * M : ℝ) : ℂ)
  have hg0_temp : g0.HasTemperateGrowth := Complex.hasTemperateGrowth_ofReal.comp (hTempW.mul hTempQinv)
  have hgj_temp : ∀ j : Fin 3, (gj j).HasTemperateGrowth := fun j => by
    have hCoordR : (fun p : Space3 => 2 * π * p j).HasTemperateGrowth := by
      have : (fun p : Space3 => 2 * π * p j) =
          fun p : Space3 => (2 * π) * inner ℝ p (diracCoordVec j) := by
        ext p
        congr 1
        rw [diracCoordVec, EuclideanSpace.basisFun_apply, PiLp.inner_apply, Fin.sum_univ_three]
        fin_cases j <;> simp
      rw [this]
      exact (Function.HasTemperateGrowth.const (2 * π)).mul (by fun_prop)
    exact Complex.hasTemperateGrowth_ofReal.comp ((hTempW.mul hTempQinv).mul hCoordR)
  have hgM_temp : gM.HasTemperateGrowth :=
    Complex.hasTemperateGrowth_ofReal.comp ((hTempW.mul hTempQinv).mul (Function.HasTemperateGrowth.const M))
  have hg0_bound : ∃ C, ∀ p : Space3, ‖g0 p‖ ≤ C := ⟨1, fun p => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
    have hw1 : |w p| ≤ 1 := hw_bound p
    have hq1 : (Q p) ^ (-1 / 2 : ℝ) ≤ 1 := by
      rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (hQ_pos p).le]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith [h1_le_Q p, sq_nonneg ‖p‖]) (by norm_num))
    rw [abs_of_nonneg (Real.rpow_nonneg (hQ_pos p).le _)]
    calc |w p| * (Q p) ^ (-1 / 2 : ℝ) ≤ 1 * 1 :=
        mul_le_mul hw1 hq1 (Real.rpow_nonneg (hQ_pos p).le _) zero_le_one
      _ = 1 := one_mul 1⟩
  have hgj_bound : ∀ j : Fin 3, ∃ C, ∀ p : Space3, ‖gj j p‖ ≤ C := fun j => ⟨1, fun p => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul]
    have h1 : |w p| ≤ 1 := hw_bound p
    have h2 : |(Q p) ^ (-1 / 2 : ℝ)| * |2 * π * p j| ≤ 1 := by
      rw [abs_of_nonneg (Real.rpow_nonneg (hQ_pos p).le _)]
      rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (hQ_pos p).le,
        ← div_eq_inv_mul, div_le_one (Real.rpow_pos_of_pos (hQ_pos p) _)]
      rw [← abs_of_pos (Real.rpow_pos_of_pos (hQ_pos p) (1 / 2)),
        ← sq_le_sq₀ (abs_nonneg _) (abs_nonneg _), sq_abs, sq_abs]
      rw [show (Q p) ^ (1 / 2 : ℝ) = Real.sqrt (Q p) from (Real.sqrt_eq_rpow (Q p)).symm,
        Real.sq_sqrt (hQ_pos p).le]
      dsimp [Q]
      have hc := two_pi_coord_sq_le_norm_sq p j
      nlinarith [sq_nonneg M]
    calc
      |w p| * |(Q p) ^ (-1 / 2 : ℝ)| * |2 * π * p j|
          = |w p| * (|(Q p) ^ (-1 / 2 : ℝ)| * |2 * π * p j|) := by ring
      _ ≤ 1 * 1 := mul_le_mul h1 h2 (by positivity) zero_le_one
      _ = 1 := one_mul 1⟩
  have hgM_bound : ∃ C, ∀ p : Space3, ‖gM p‖ ≤ C := ⟨1, fun p => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul]
    have h1 : |w p| ≤ 1 := hw_bound p
    have h2 : |(Q p) ^ (-1 / 2 : ℝ)| * |M| ≤ 1 := by
      rw [abs_of_nonneg (Real.rpow_nonneg (hQ_pos p).le _)]
      rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (hQ_pos p).le,
        ← div_eq_inv_mul, div_le_one (Real.rpow_pos_of_pos (hQ_pos p) _)]
      rw [← abs_of_pos (Real.rpow_pos_of_pos (hQ_pos p) (1 / 2)),
        ← sq_le_sq₀ (abs_nonneg _) (abs_nonneg _), sq_abs, sq_abs]
      rw [show (Q p) ^ (1 / 2 : ℝ) = Real.sqrt (Q p) from (Real.sqrt_eq_rpow (Q p)).symm,
        Real.sq_sqrt (hQ_pos p).le]
      dsimp [Q]
      nlinarith [sq_nonneg ((2 * π) * ‖p‖)]
    calc
      |w p| * |(Q p) ^ (-1 / 2 : ℝ)| * |M|
          = |w p| * (|(Q p) ^ (-1 / 2 : ℝ)| * |M|) := by ring
      _ ≤ 1 * 1 := mul_le_mul h1 h2 (by positivity) zero_le_one
      _ = 1 := one_mul 1⟩
  let term0 : 𝓢'(Space3, Spinor4) := fourierMultiplierCLM Spinor4 g0 u
  let termD : 𝓢'(Space3, Spinor4) :=
    (∑ j : Fin 3,
      spinorPostcomp (matToSpinorCLM (alphaMat j)) (fourierMultiplierCLM Spinor4 (gj j) (diracOp M u))) +
    spinorPostcomp (matToSpinorCLM betaMat) (fourierMultiplierCLM Spinor4 gM (diracOp M u))
  have hBesselEq : besselPotential Space3 Spinor4 1 u = term0 + termD := by
    suffices hF : 𝓕 (besselPotential Space3 Spinor4 1 u) = 𝓕 (term0 + termD) by
      calc besselPotential Space3 Spinor4 1 u
          = 𝓕⁻ (𝓕 (besselPotential Space3 Spinor4 1 u)) := (FourierTransform.fourierInv_fourier_eq _).symm
        _ = 𝓕⁻ (𝓕 (term0 + termD)) := by rw [hF]
        _ = term0 + termD := FourierTransform.fourierInv_fourier_eq _
    rw [fourier_besselPotential_eq_smulLeftCLM_fourier_apply, FourierTransform.fourier_add]
    have hFT0 : 𝓕 term0 = smulLeftCLM Spinor4 g0 (𝓕 u) := by
      simp [term0, fourierMultiplierCLM_apply]
    have hFTD : 𝓕 termD =
        (∑ j : Fin 3,
          spinorPostcomp (matToSpinorCLM (alphaMat j))
            (smulLeftCLM Spinor4 (gj j) (𝓕 (diracOp M u)))) +
        spinorPostcomp (matToSpinorCLM betaMat)
          (smulLeftCLM Spinor4 gM (𝓕 (diracOp M u))) := by
      dsimp [termD]
      rw [FourierTransform.fourier_add, FourierTransform.fourier_sum]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [spinorPostcomp_fourier]
        simp [fourierMultiplierCLM_apply]
      · rw [spinorPostcomp_fourier]
        simp [fourierMultiplierCLM_apply]
    rw [hFT0, hFTD, fourier_diracOp]
    -- Expand matrix-valued composition `D(2πp, M) * D(2πp, M)` on `𝓕 u`
    have hExpandD :
        (∑ j : Fin 3,
          spinorPostcomp (matToSpinorCLM (alphaMat j))
            (smulLeftCLM Spinor4 (gj j)
              ((∑ k : Fin 3,
                spinorPostcomp (matToSpinorCLM (alphaMat k))
                  (smulLeftCLM Spinor4 (fun p : Space3 => ((2 * π * p k : ℝ) : ℂ)) (𝓕 u))) +
              spinorPostcomp (matToSpinorCLM betaMat)
                (smulLeftCLM Spinor4 (fun _ : Space3 => (M : ℂ)) (𝓕 u))))) +
        spinorPostcomp (matToSpinorCLM betaMat)
          (smulLeftCLM Spinor4 gM
            ((∑ k : Fin 3,
              spinorPostcomp (matToSpinorCLM (alphaMat k))
                (smulLeftCLM Spinor4 (fun p : Space3 => ((2 * π * p k : ℝ) : ℂ)) (𝓕 u))) +
            spinorPostcomp (matToSpinorCLM betaMat)
              (smulLeftCLM Spinor4 (fun _ : Space3 => (M : ℂ)) (𝓕 u)))) =
        smulLeftCLM Spinor4 (fun p : Space3 =>
          ((w p * (Q p) ^ (-1 / 2 : ℝ) * ((2 * π) ^ 2 * ‖p‖ ^ 2 + M ^ 2) : ℝ) : ℂ)) (𝓕 u) := by
      -- Pull `smulLeftCLM` and `spinorPostcomp` together using `matToSpinorCLM_mul`
      have hCoordTemp : ∀ k : Fin 3, (fun p : Space3 => ((2 * π * p k : ℝ) : ℂ)).HasTemperateGrowth := by
        intro k
        have : (fun p : Space3 => ((2 * π * p k : ℝ) : ℂ)) =
            (fun _ : Space3 => (2 * π : ℂ)) * fun p : Space3 => (p k : ℂ) := by
          ext p; simp [mul_assoc]
        rw [this]
        exact (Function.HasTemperateGrowth.const _).mul (hasTemperateGrowth_coord_complex k)
      have hMTemp : (fun _ : Space3 => (M : ℂ)).HasTemperateGrowth := Function.HasTemperateGrowth.const _
      have hMulTerm : ∀ (A B : Matrix (Fin 4) (Fin 4) ℂ) (f₁ f₂ : Space3 → ℂ),
          f₁.HasTemperateGrowth → f₂.HasTemperateGrowth →
          spinorPostcomp (matToSpinorCLM A) (smulLeftCLM Spinor4 f₁
            (spinorPostcomp (matToSpinorCLM B) (smulLeftCLM Spinor4 f₂ (𝓕 u)))) =
          spinorPostcomp (matToSpinorCLM (A * B)) (smulLeftCLM Spinor4 (f₂ * f₁) (𝓕 u)) := by
        intro A B f₁ f₂ hf₁ hf₂
        rw [spinorPostcomp_smulLeftCLM, ← ContinuousLinearMap.comp_apply, ← spinorPostcomp_comp,
          ← matToSpinorCLM_mul, smulLeftCLM_smulLeftCLM_apply hf₂ hf₁]
      simp only [map_add, map_sum]
      -- Simplify each of the four groups: α_j α_k, α_j β, β α_k, β²
      have h01 : alphaMat 0 * alphaMat 1 + alphaMat 1 * alphaMat 0 = 0 :=
        alphaMat_anticomm (by decide)
      have h02 : alphaMat 0 * alphaMat 2 + alphaMat 2 * alphaMat 0 = 0 :=
        alphaMat_anticomm (by decide)
      have h12 : alphaMat 1 * alphaMat 2 + alphaMat 2 * alphaMat 1 = 0 :=
        alphaMat_anticomm (by decide)
      have h0b : alphaMat 0 * betaMat + betaMat * alphaMat 0 = 0 := alphaMat_betaMat_anticomm 0
      have h1b : alphaMat 1 * betaMat + betaMat * alphaMat 1 = 0 := alphaMat_betaMat_anticomm 1
      have h2b : alphaMat 2 * betaMat + betaMat * alphaMat 2 = 0 := alphaMat_betaMat_anticomm 2
      rw [Fin.sum_univ_three]
      simp only [map_add, hMulTerm (alphaMat _) (alphaMat _) _ _ (hgj_temp _) (hCoordTemp _),
        hMulTerm (alphaMat _) betaMat _ _ (hgj_temp _) hMTemp,
        hMulTerm betaMat (alphaMat _) _ _ hgM_temp (hCoordTemp _),
        hMulTerm betaMat betaMat _ _ hgM_temp hMTemp]
      -- Group cross terms and diagonal terms cleanly via pointwise equality on `φ : 𝓢(Space3, ℂ)`
      have hCross : ∀ (A B : Matrix (Fin 4) (Fin 4) ℂ) (f : Space3 → ℂ),
          A + B = 0 →
          spinorPostcomp (matToSpinorCLM A) (smulLeftCLM Spinor4 f (𝓕 u)) +
            spinorPostcomp (matToSpinorCLM B) (smulLeftCLM Spinor4 f (𝓕 u)) = 0 := by
        intro A B f hAB
        rw [← ContinuousLinearMap.add_apply, ← spinorPostcomp_add, ← matToSpinorCLM_add, hAB]
        ext φ
        simp [matToSpinorCLM, Matrix.toEuclideanLin]
      have hDiag : ∀ (f : Space3 → ℂ),
          spinorPostcomp (matToSpinorCLM (1 : Matrix (Fin 4) (Fin 4) ℂ))
            (smulLeftCLM Spinor4 f (𝓕 u)) = smulLeftCLM Spinor4 f (𝓕 u) := by
        intro f
        rw [matToSpinorCLM_one]
        exact congrArg (fun T : 𝓢'(Space3, Spinor4) →L[ℂ] 𝓢'(Space3, Spinor4) => T _) spinorPostcomp_id
      -- Rewrite scalar products using commutativity of `ℂ`
      have hComm01 : (fun p : Space3 => ((2 * π * p 1 : ℝ) : ℂ)) * gj 0 =
          (fun p : Space3 => ((2 * π * p 0 : ℝ) : ℂ)) * gj 1 := by
        ext p; simp [gj]; ring
      have hComm02 : (fun p : Space3 => ((2 * π * p 2 : ℝ) : ℂ)) * gj 0 =
          (fun p : Space3 => ((2 * π * p 0 : ℝ) : ℂ)) * gj 2 := by
        ext p; simp [gj]; ring
      have hComm12 : (fun p : Space3 => ((2 * π * p 2 : ℝ) : ℂ)) * gj 1 =
          (fun p : Space3 => ((2 * π * p 1 : ℝ) : ℂ)) * gj 2 := by
        ext p; simp [gj]; ring
      have hComm0b : (fun _ : Space3 => (M : ℂ)) * gj 0 =
          (fun p : Space3 => ((2 * π * p 0 : ℝ) : ℂ)) * gM := by
        ext p; simp [gj, gM]; ring
      have hComm1b : (fun _ : Space3 => (M : ℂ)) * gj 1 =
          (fun p : Space3 => ((2 * π * p 1 : ℝ) : ℂ)) * gM := by
        ext p; simp [gj, gM]; ring
      have hComm2b : (fun _ : Space3 => (M : ℂ)) * gj 2 =
          (fun p : Space3 => ((2 * π * p 2 : ℝ) : ℂ)) * gM := by
        ext p; simp [gj, gM]; ring
      simp only [Fin.sum_univ_three]
      rw [hComm01, hComm02, hComm12, hComm0b, hComm1b, hComm2b]
      rw [alphaMat_sq 0, alphaMat_sq 1, alphaMat_sq 2, betaMat_sq]
      rw [hDiag, hDiag, hDiag, hDiag]
      have hAnt01 : spinorPostcomp (matToSpinorCLM (alphaMat 0 * alphaMat 1))
          (smulLeftCLM Spinor4 ((fun p : Space3 => ((2 * π * p 0 : ℝ) : ℂ)) * gj 1) (𝓕 u)) +
          spinorPostcomp (matToSpinorCLM (alphaMat 1 * alphaMat 0))
            (smulLeftCLM Spinor4 ((fun p : Space3 => ((2 * π * p 0 : ℝ) : ℂ)) * gj 1) (𝓕 u)) = 0 :=
        hCross _ _ _ h01
      have hAnt02 : spinorPostcomp (matToSpinorCLM (alphaMat 0 * alphaMat 2))
          (smulLeftCLM Spinor4 ((fun p : Space3 => ((2 * π * p 0 : ℝ) : ℂ)) * gj 2) (𝓕 u)) +
          spinorPostcomp (matToSpinorCLM (alphaMat 2 * alphaMat 0))
            (smulLeftCLM Spinor4 ((fun p : Space3 => ((2 * π * p 0 : ℝ) : ℂ)) * gj 2) (𝓕 u)) = 0 :=
        hCross _ _ _ h02
      have hAnt12 : spinorPostcomp (matToSpinorCLM (alphaMat 1 * alphaMat 2))
          (smulLeftCLM Spinor4 ((fun p : Space3 => ((2 * π * p 1 : ℝ) : ℂ)) * gj 2) (𝓕 u)) +
          spinorPostcomp (matToSpinorCLM (alphaMat 2 * alphaMat 1))
            (smulLeftCLM Spinor4 ((fun p : Space3 => ((2 * π * p 1 : ℝ) : ℂ)) * gj 2) (𝓕 u)) = 0 :=
        hCross _ _ _ h12
      have hAnt0b : spinorPostcomp (matToSpinorCLM (alphaMat 0 * betaMat))
          (smulLeftCLM Spinor4 ((fun p : Space3 => ((2 * π * p 0 : ℝ) : ℂ)) * gM) (𝓕 u)) +
          spinorPostcomp (matToSpinorCLM (betaMat * alphaMat 0))
            (smulLeftCLM Spinor4 ((fun p : Space3 => ((2 * π * p 0 : ℝ) : ℂ)) * gM) (𝓕 u)) = 0 :=
        hCross _ _ _ h0b
      have hAnt1b : spinorPostcomp (matToSpinorCLM (alphaMat 1 * betaMat))
          (smulLeftCLM Spinor4 ((fun p : Space3 => ((2 * π * p 1 : ℝ) : ℂ)) * gM) (𝓕 u)) +
          spinorPostcomp (matToSpinorCLM (betaMat * alphaMat 1))
            (smulLeftCLM Spinor4 ((fun p : Space3 => ((2 * π * p 1 : ℝ) : ℂ)) * gM) (𝓕 u)) = 0 :=
        hCross _ _ _ h1b
      have hAnt2b : spinorPostcomp (matToSpinorCLM (alphaMat 2 * betaMat))
          (smulLeftCLM Spinor4 ((fun p : Space3 => ((2 * π * p 2 : ℝ) : ℂ)) * gM) (𝓕 u)) +
          spinorPostcomp (matToSpinorCLM (betaMat * alphaMat 2))
            (smulLeftCLM Spinor4 ((fun p : Space3 => ((2 * π * p 2 : ℝ) : ℂ)) * gM) (𝓕 u)) = 0 :=
        hCross _ _ _ h2b
      -- Rearrange sum to cancel anticommuting pairs and sum the 4 diagonal multipliers
      have hSum4 :
          smulLeftCLM Spinor4 ((fun p : Space3 => ((2 * π * p 0 : ℝ) : ℂ)) * gj 0) (𝓕 u) +
            (smulLeftCLM Spinor4 ((fun p : Space3 => ((2 * π * p 1 : ℝ) : ℂ)) * gj 1) (𝓕 u) +
              (smulLeftCLM Spinor4 ((fun p : Space3 => ((2 * π * p 2 : ℝ) : ℂ)) * gj 2) (𝓕 u) +
                smulLeftCLM Spinor4 ((fun _ : Space3 => (M : ℂ)) * gM) (𝓕 u))) =
          smulLeftCLM Spinor4 (fun p : Space3 =>
            ((w p * (Q p) ^ (-1 / 2 : ℝ) * ((2 * π) ^ 2 * ‖p‖ ^ 2 + M ^ 2) : ℝ) : ℂ)) (𝓕 u) := by
        have hAlg : (fun p : Space3 => ((2 * π * p 0 : ℝ) : ℂ)) * gj 0 +
            ((fun p : Space3 => ((2 * π * p 1 : ℝ) : ℂ)) * gj 1 +
              ((fun p : Space3 => ((2 * π * p 2 : ℝ) : ℂ)) * gj 2 +
                (fun _ : Space3 => (M : ℂ)) * gM)) =
            fun p : Space3 =>
              ((w p * (Q p) ^ (-1 / 2 : ℝ) * ((2 * π) ^ 2 * ‖p‖ ^ 2 + M ^ 2) : ℝ) : ℂ) := by
          ext p
          have hNormSq : ‖p‖ ^ 2 = (p 0) ^ 2 + (p 1) ^ 2 + (p 2) ^ 2 := by
            rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
          simp only [Pi.add_apply, Pi.mul_apply, gj, gM, hNormSq, ← Complex.ofReal_mul,
            ← Complex.ofReal_add]
          congr 1
          ring
        rw [← ContinuousLinearMap.add_apply, ← smulLeftCLM_add ((hCoordTemp 2).mul (hgj_temp 2)) (hMTemp.mul hgM_temp),
          ← ContinuousLinearMap.add_apply, ← smulLeftCLM_add ((hCoordTemp 1).mul (hgj_temp 1))
            (((hCoordTemp 2).mul (hgj_temp 2)).add (hMTemp.mul hgM_temp)),
          ← ContinuousLinearMap.add_apply, ← smulLeftCLM_add ((hCoordTemp 0).mul (hgj_temp 0))
            (((hCoordTemp 1).mul (hgj_temp 1)).add (((hCoordTemp 2).mul (hgj_temp 2)).add (hMTemp.mul hgM_temp))),
          hAlg]
      simp only [add_assoc]
      refine dirac_rearrange16_cancel ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · exact hAnt01
      · exact hAnt02
      · exact hAnt12
      · exact hAnt0b
      · exact hAnt1b
      · exact hAnt2b
      · exact hSum4
    rw [hExpandD]
    have hSumTot : g0 + (fun p : Space3 =>
        ((w p * (Q p) ^ (-1 / 2 : ℝ) * ((2 * π) ^ 2 * ‖p‖ ^ 2 + M ^ 2) : ℝ) : ℂ)) =
        fun p : Space3 => (((1 + ‖p‖ ^ 2 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
      ext p
      simp only [Pi.add_apply, g0, ← Complex.ofReal_add]
      congr 1
      have hFact : w p * (Q p) ^ (-1 / 2 : ℝ) +
          w p * (Q p) ^ (-1 / 2 : ℝ) * ((2 * π) ^ 2 * ‖p‖ ^ 2 + M ^ 2) =
          w p * ((Q p) ^ (-1 / 2 : ℝ) * Q p) := by
        dsimp [Q]
        ring
      have hQhalf : (Q p) ^ (-1 / 2 : ℝ) * Q p = (Q p) ^ (1 / 2 : ℝ) := by
        conv_rhs => rw [show (Q p) ^ (1 / 2 : ℝ) = (Q p) ^ (-1 / 2 : ℝ) * (Q p) ^ (1 : ℝ) by
          rw [← Real.rpow_add (hQ_pos p)]; norm_num]
        simp [Real.rpow_one]
      have hWcancel : w p * (Q p) ^ (1 / 2 : ℝ) = (1 + ‖p‖ ^ 2) ^ (1 / 2 : ℝ) := by
        dsimp [w]
        rw [mul_assoc, ← Real.rpow_add (hQ_pos p)]
        norm_num
      rw [hFact, hQhalf, hWcancel]
    have hTempD : (fun p : Space3 =>
        ((w p * (Q p) ^ (-1 / 2 : ℝ) * ((2 * π) ^ 2 * ‖p‖ ^ 2 + M ^ 2) : ℝ) : ℂ)).HasTemperateGrowth := by
      have h1 : (fun p : Space3 => (2 * π) ^ 2 * ‖p‖ ^ 2 + M ^ 2).HasTemperateGrowth :=
        ((Function.HasTemperateGrowth.const _).mul (Function.hasTemperateGrowth_norm_sq Space3)).add
          (Function.HasTemperateGrowth.const _)
      exact Complex.hasTemperateGrowth_ofReal.comp ((hTempW.mul hTempQinv).mul h1)
    rw [← ContinuousLinearMap.add_apply, ← smulLeftCLM_add (F := Spinor4) hg0_temp hTempD, hSumTot]
  -- Both `term0` and `termD` lie in `L²` (`MemSobolev 0 2`), so `besselPotential 1 u ∈ L²`.
  have hT0_L2 : MemSobolev 0 2 term0 := hu.fourierMultiplierCLM_of_bounded hg0_temp hg0_bound
  have hTD_L2 : MemSobolev 0 2 termD := by
    refine MemSobolev.add ?_ ?_
    · rw [Fin.sum_univ_three]
      refine MemSobolev.add (MemSobolev.add ?_ ?_) ?_
      · exact memSobolev_spinorPostcomp _ (hDu.fourierMultiplierCLM_of_bounded (hgj_temp 0) (hgj_bound 0))
      · exact memSobolev_spinorPostcomp _ (hDu.fourierMultiplierCLM_of_bounded (hgj_temp 1) (hgj_bound 1))
      · exact memSobolev_spinorPostcomp _ (hDu.fourierMultiplierCLM_of_bounded (hgj_temp 2) (hgj_bound 2))
    · exact memSobolev_spinorPostcomp _ (hDu.fourierMultiplierCLM_of_bounded hgM_temp hgM_bound)
  have hBessel_L2 : MemSobolev 0 2 (besselPotential Space3 Spinor4 1 u) := by
    rw [hBesselEq]
    exact hT0_L2.add hTD_L2
  simpa using (memSobolev_besselPotential_iff (s := 0) (r := 1) (p := 2) (f := u)).mp hBessel_L2

set_option maxHeartbeats 400000 in
/-- **Elliptic $H^1(\mathbb{R}^3, \mathbb{C}^4)$ Regularity for Massive Dirac (`M ≠ 0`)**:
If `M ≠ 0` and `diracOp M u ∈ L²(ℝ³, ℂ⁴)`, then `u ∈ L²(ℝ³, ℂ⁴)` and hence `u ∈ H¹(ℝ³, ℂ⁴)`. -/
theorem diracOp_elliptic_H1_regularity {M : ℝ} (hM : M ≠ 0) (u : 𝓢'(Space3, Spinor4))
    (hDu : MemSobolev 0 2 (diracOp M u)) :
    MemSobolev 1 2 u := by
  -- First recover `u ∈ L²` via `u = R(p)⁻¹ D_M(2πp, M) (D_M u)` with `R(p) = (2π)²‖p‖² + M² ≥ M² > 0`.
  let R : Space3 → ℝ := fun p => M ^ 2 + (2 * π) ^ 2 * ‖p‖ ^ 2
  have hM2_pos : 0 < M ^ 2 := sq_pos_of_ne_zero hM
  have hR_pos : ∀ p : Space3, 0 < R p := fun p => by dsimp [R]; positivity
  have hTempRinv : (fun p : Space3 => (R p) ^ (-1 : ℝ)).HasTemperateGrowth :=
    hasTemperateGrowth_const_add_mul_norm_sq_rpow hM2_pos (sq_nonneg _) (-1)
  let rj : Fin 3 → Space3 → ℂ := fun j p => (((R p) ^ (-1 : ℝ) * (2 * π * p j) : ℝ) : ℂ)
  let rM : Space3 → ℂ := fun p => (((R p) ^ (-1 : ℝ) * M : ℝ) : ℂ)
  have hrj_temp : ∀ j : Fin 3, (rj j).HasTemperateGrowth := fun j => by
    have hCoordR : (fun p : Space3 => 2 * π * p j).HasTemperateGrowth := by
      have : (fun p : Space3 => 2 * π * p j) =
          fun p : Space3 => (2 * π) * inner ℝ p (diracCoordVec j) := by
        ext p
        congr 1
        rw [diracCoordVec, EuclideanSpace.basisFun_apply, PiLp.inner_apply, Fin.sum_univ_three]
        fin_cases j <;> simp
      rw [this]
      exact (Function.HasTemperateGrowth.const (2 * π)).mul (by fun_prop)
    exact Complex.hasTemperateGrowth_ofReal.comp (hTempRinv.mul hCoordR)
  have hrM_temp : rM.HasTemperateGrowth :=
    Complex.hasTemperateGrowth_ofReal.comp (hTempRinv.mul (Function.HasTemperateGrowth.const M))
  have hrj_bound : ∀ j : Fin 3, ∃ C, ∀ p : Space3, ‖rj j p‖ ≤ C := fun j => ⟨|M|⁻¹, fun p => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, Real.rpow_neg_one, abs_inv,
      abs_of_pos (hR_pos p), ← div_eq_inv_mul]
    have h1 : |2 * π * p j| ≤ Real.sqrt (R p) := by
      rw [← Real.sqrt_sq (abs_nonneg _)]
      refine Real.sqrt_le_sqrt ?_
      rw [sq_abs]
      dsimp [R]
      linarith [two_pi_coord_sq_le_norm_sq p j, sq_nonneg M]
    have h2 : |M| ≤ Real.sqrt (R p) := by
      rw [← Real.sqrt_sq (abs_nonneg _)]
      refine Real.sqrt_le_sqrt ?_
      rw [sq_abs]
      dsimp [R]
      linarith [sq_nonneg ((2 * π) * ‖p‖)]
    rw [div_le_iff₀ (hR_pos p)]
    calc
      |2 * π * p j| ≤ Real.sqrt (R p) := h1
      _ = (Real.sqrt (R p) * Real.sqrt (R p)) * (Real.sqrt (R p))⁻¹ := by
          rw [mul_inv_cancel_right₀ (Real.sqrt_pos.mpr (hR_pos p)).ne']
      _ = R p * (Real.sqrt (R p))⁻¹ := by rw [Real.mul_self_sqrt (hR_pos p).le]
      _ ≤ R p * |M|⁻¹ := by
          refine mul_le_mul_of_nonneg_left ?_ (hR_pos p).le
          exact (inv_le_inv₀ (Real.sqrt_pos.mpr (hR_pos p)) (abs_pos.mpr hM)).mpr h2
      _ = |M|⁻¹ * R p := mul_comm _ _⟩
  have hrM_bound : ∃ C, ∀ p : Space3, ‖rM p‖ ≤ C := ⟨|M|⁻¹, fun p => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, Real.rpow_neg_one, abs_inv,
      abs_of_pos (hR_pos p), ← div_eq_inv_mul, div_le_iff₀ (hR_pos p)]
    have hM_le : M ^ 2 ≤ R p := by dsimp [R]; linarith [sq_nonneg (2 * π * ‖p‖)]
    have h1 : |M| * |M| = M ^ 2 := by rw [← sq, sq_abs]
    calc
      |M| = |M|⁻¹ * (|M| * |M|) := by rw [← mul_assoc, inv_mul_cancel₀ (abs_pos.mpr hM).ne', one_mul]
      _ = |M|⁻¹ * M ^ 2 := by rw [h1]
      _ ≤ |M|⁻¹ * R p := mul_le_mul_of_nonneg_left hM_le (by positivity)⟩
  let uRec : 𝓢'(Space3, Spinor4) :=
    (∑ j : Fin 3,
      spinorPostcomp (matToSpinorCLM (alphaMat j)) (fourierMultiplierCLM Spinor4 (rj j) (diracOp M u))) +
    spinorPostcomp (matToSpinorCLM betaMat) (fourierMultiplierCLM Spinor4 rM (diracOp M u))
  have huEq : u = uRec := by
    suffices hF : 𝓕 uRec = 𝓕 u by
      calc u = 𝓕⁻ (𝓕 u) := (FourierTransform.fourierInv_fourier_eq u).symm
        _ = 𝓕⁻ (𝓕 uRec) := by rw [← hF]
        _ = uRec := FourierTransform.fourierInv_fourier_eq uRec
    rw [FourierTransform.fourier_add, FourierTransform.fourier_sum]
    have hSimp :
        (∑ j : Fin 3, 𝓕 (spinorPostcomp (matToSpinorCLM (alphaMat j))
          (fourierMultiplierCLM Spinor4 (rj j) (diracOp M u)))) +
        𝓕 (spinorPostcomp (matToSpinorCLM betaMat)
          (fourierMultiplierCLM Spinor4 rM (diracOp M u))) =
        (∑ j : Fin 3, spinorPostcomp (matToSpinorCLM (alphaMat j))
          (smulLeftCLM Spinor4 (rj j) (𝓕 (diracOp M u)))) +
        spinorPostcomp (matToSpinorCLM betaMat)
          (smulLeftCLM Spinor4 rM (𝓕 (diracOp M u))) := by
      congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [spinorPostcomp_fourier]
        simp [fourierMultiplierCLM_apply]
      · rw [spinorPostcomp_fourier]
        simp [fourierMultiplierCLM_apply]
    rw [hSimp, fourier_diracOp]
    have hCoordTemp : ∀ k : Fin 3, (fun p : Space3 => ((2 * π * p k : ℝ) : ℂ)).HasTemperateGrowth := by
      intro k
      have : (fun p : Space3 => ((2 * π * p k : ℝ) : ℂ)) =
          (fun _ : Space3 => (2 * π : ℂ)) * fun p : Space3 => (p k : ℂ) := by
        ext p; simp [mul_assoc]
      rw [this]
      exact (Function.HasTemperateGrowth.const _).mul (hasTemperateGrowth_coord_complex k)
    have hMTemp : (fun _ : Space3 => (M : ℂ)).HasTemperateGrowth := Function.HasTemperateGrowth.const _
    have hMulTerm : ∀ (A B : Matrix (Fin 4) (Fin 4) ℂ) (f₁ f₂ : Space3 → ℂ),
        f₁.HasTemperateGrowth → f₂.HasTemperateGrowth →
        spinorPostcomp (matToSpinorCLM A) (smulLeftCLM Spinor4 f₁
          (spinorPostcomp (matToSpinorCLM B) (smulLeftCLM Spinor4 f₂ (𝓕 u)))) =
        spinorPostcomp (matToSpinorCLM (A * B)) (smulLeftCLM Spinor4 (f₂ * f₁) (𝓕 u)) := by
      intro A B f₁ f₂ hf₁ hf₂
      rw [spinorPostcomp_smulLeftCLM, ← ContinuousLinearMap.comp_apply, ← spinorPostcomp_comp,
        ← matToSpinorCLM_mul, smulLeftCLM_smulLeftCLM_apply hf₂ hf₁]
    have h01 : alphaMat 0 * alphaMat 1 + alphaMat 1 * alphaMat 0 = 0 := alphaMat_anticomm (by decide)
    have h02 : alphaMat 0 * alphaMat 2 + alphaMat 2 * alphaMat 0 = 0 := alphaMat_anticomm (by decide)
    have h12 : alphaMat 1 * alphaMat 2 + alphaMat 2 * alphaMat 1 = 0 := alphaMat_anticomm (by decide)
    have h0b : alphaMat 0 * betaMat + betaMat * alphaMat 0 = 0 := alphaMat_betaMat_anticomm 0
    have h1b : alphaMat 1 * betaMat + betaMat * alphaMat 1 = 0 := alphaMat_betaMat_anticomm 1
    have h2b : alphaMat 2 * betaMat + betaMat * alphaMat 2 = 0 := alphaMat_betaMat_anticomm 2
    simp only [map_add, map_sum]
    rw [Fin.sum_univ_three]
    simp only [hMulTerm (alphaMat _) (alphaMat _) _ _ (hrj_temp _) (hCoordTemp _),
      hMulTerm (alphaMat _) betaMat _ _ (hrj_temp _) hMTemp,
      hMulTerm betaMat (alphaMat _) _ _ hrM_temp (hCoordTemp _),
      hMulTerm betaMat betaMat _ _ hrM_temp hMTemp]
    have hCross : ∀ (A B : Matrix (Fin 4) (Fin 4) ℂ) (f : Space3 → ℂ),
        A + B = 0 →
        spinorPostcomp (matToSpinorCLM A) (smulLeftCLM Spinor4 f (𝓕 u)) +
          spinorPostcomp (matToSpinorCLM B) (smulLeftCLM Spinor4 f (𝓕 u)) = 0 := by
      intro A B f hAB
      rw [← ContinuousLinearMap.add_apply, ← spinorPostcomp_add, ← matToSpinorCLM_add, hAB]
      ext φ
      simp [matToSpinorCLM, Matrix.toEuclideanLin]
    have hDiag : ∀ (f : Space3 → ℂ),
        spinorPostcomp (matToSpinorCLM (1 : Matrix (Fin 4) (Fin 4) ℂ))
          (smulLeftCLM Spinor4 f (𝓕 u)) = smulLeftCLM Spinor4 f (𝓕 u) := by
      intro f
      rw [matToSpinorCLM_one]
      exact congrArg (fun T : 𝓢'(Space3, Spinor4) →L[ℂ] 𝓢'(Space3, Spinor4) => T _) spinorPostcomp_id
    have hComm01 : (fun p : Space3 => ((2 * π * p 1 : ℝ) : ℂ)) * rj 0 =
        (fun p : Space3 => ((2 * π * p 0 : ℝ) : ℂ)) * rj 1 := by
      ext p; simp [rj]; ring
    have hComm02 : (fun p : Space3 => ((2 * π * p 2 : ℝ) : ℂ)) * rj 0 =
        (fun p : Space3 => ((2 * π * p 0 : ℝ) : ℂ)) * rj 2 := by
      ext p; simp [rj]; ring
    have hComm12 : (fun p : Space3 => ((2 * π * p 2 : ℝ) : ℂ)) * rj 1 =
        (fun p : Space3 => ((2 * π * p 1 : ℝ) : ℂ)) * rj 2 := by
      ext p; simp [rj]; ring
    have hComm0b : (fun _ : Space3 => (M : ℂ)) * rj 0 =
        (fun p : Space3 => ((2 * π * p 0 : ℝ) : ℂ)) * rM := by
      ext p; simp [rj, rM]; ring
    have hComm1b : (fun _ : Space3 => (M : ℂ)) * rj 1 =
        (fun p : Space3 => ((2 * π * p 1 : ℝ) : ℂ)) * rM := by
      ext p; simp [rj, rM]; ring
    have hComm2b : (fun _ : Space3 => (M : ℂ)) * rj 2 =
        (fun p : Space3 => ((2 * π * p 2 : ℝ) : ℂ)) * rM := by
      ext p; simp [rj, rM]; ring
    simp only [Fin.sum_univ_three]
    rw [hComm01, hComm02, hComm12, hComm0b, hComm1b, hComm2b]
    rw [alphaMat_sq 0, alphaMat_sq 1, alphaMat_sq 2, betaMat_sq]
    rw [hDiag, hDiag, hDiag, hDiag]
    have hAnt01 : spinorPostcomp (matToSpinorCLM (alphaMat 0 * alphaMat 1))
        (smulLeftCLM Spinor4 ((fun p : Space3 => ((2 * π * p 0 : ℝ) : ℂ)) * rj 1) (𝓕 u)) +
        spinorPostcomp (matToSpinorCLM (alphaMat 1 * alphaMat 0))
          (smulLeftCLM Spinor4 ((fun p : Space3 => ((2 * π * p 0 : ℝ) : ℂ)) * rj 1) (𝓕 u)) = 0 :=
      hCross _ _ _ h01
    have hAnt02 : spinorPostcomp (matToSpinorCLM (alphaMat 0 * alphaMat 2))
        (smulLeftCLM Spinor4 ((fun p : Space3 => ((2 * π * p 0 : ℝ) : ℂ)) * rj 2) (𝓕 u)) +
        spinorPostcomp (matToSpinorCLM (alphaMat 2 * alphaMat 0))
          (smulLeftCLM Spinor4 ((fun p : Space3 => ((2 * π * p 0 : ℝ) : ℂ)) * rj 2) (𝓕 u)) = 0 :=
      hCross _ _ _ h02
    have hAnt12 : spinorPostcomp (matToSpinorCLM (alphaMat 1 * alphaMat 2))
        (smulLeftCLM Spinor4 ((fun p : Space3 => ((2 * π * p 1 : ℝ) : ℂ)) * rj 2) (𝓕 u)) +
        spinorPostcomp (matToSpinorCLM (alphaMat 2 * alphaMat 1))
          (smulLeftCLM Spinor4 ((fun p : Space3 => ((2 * π * p 1 : ℝ) : ℂ)) * rj 2) (𝓕 u)) = 0 :=
      hCross _ _ _ h12
    have hAnt0b : spinorPostcomp (matToSpinorCLM (alphaMat 0 * betaMat))
        (smulLeftCLM Spinor4 ((fun p : Space3 => ((2 * π * p 0 : ℝ) : ℂ)) * rM) (𝓕 u)) +
        spinorPostcomp (matToSpinorCLM (betaMat * alphaMat 0))
          (smulLeftCLM Spinor4 ((fun p : Space3 => ((2 * π * p 0 : ℝ) : ℂ)) * rM) (𝓕 u)) = 0 :=
      hCross _ _ _ h0b
    have hAnt1b : spinorPostcomp (matToSpinorCLM (alphaMat 1 * betaMat))
        (smulLeftCLM Spinor4 ((fun p : Space3 => ((2 * π * p 1 : ℝ) : ℂ)) * rM) (𝓕 u)) +
        spinorPostcomp (matToSpinorCLM (betaMat * alphaMat 1))
          (smulLeftCLM Spinor4 ((fun p : Space3 => ((2 * π * p 1 : ℝ) : ℂ)) * rM) (𝓕 u)) = 0 :=
      hCross _ _ _ h1b
    have hAnt2b : spinorPostcomp (matToSpinorCLM (alphaMat 2 * betaMat))
        (smulLeftCLM Spinor4 ((fun p : Space3 => ((2 * π * p 2 : ℝ) : ℂ)) * rM) (𝓕 u)) +
        spinorPostcomp (matToSpinorCLM (betaMat * alphaMat 2))
          (smulLeftCLM Spinor4 ((fun p : Space3 => ((2 * π * p 2 : ℝ) : ℂ)) * rM) (𝓕 u)) = 0 :=
      hCross _ _ _ h2b
    have hSum4 :
        smulLeftCLM Spinor4 ((fun p : Space3 => ((2 * π * p 0 : ℝ) : ℂ)) * rj 0) (𝓕 u) +
          (smulLeftCLM Spinor4 ((fun p : Space3 => ((2 * π * p 1 : ℝ) : ℂ)) * rj 1) (𝓕 u) +
            (smulLeftCLM Spinor4 ((fun p : Space3 => ((2 * π * p 2 : ℝ) : ℂ)) * rj 2) (𝓕 u) +
              smulLeftCLM Spinor4 ((fun _ : Space3 => (M : ℂ)) * rM) (𝓕 u))) =
        𝓕 u := by
      have hAlg : (fun p : Space3 => ((2 * π * p 0 : ℝ) : ℂ)) * rj 0 +
          ((fun p : Space3 => ((2 * π * p 1 : ℝ) : ℂ)) * rj 1 +
            ((fun p : Space3 => ((2 * π * p 2 : ℝ) : ℂ)) * rj 2 +
              (fun _ : Space3 => (M : ℂ)) * rM)) = fun _ : Space3 => (1 : ℂ) := by
        ext p
        simp only [Pi.add_apply, Pi.mul_apply, rj, rM, ← Complex.ofReal_mul, ← Complex.ofReal_add]
        congr 1
        have hNormSq : (p 0) ^ 2 + (p 1) ^ 2 + (p 2) ^ 2 = ‖p‖ ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
        have hNumer : (2 * π * p 0) * ((R p) ^ (-1 : ℝ) * (2 * π * p 0)) +
            ((2 * π * p 1) * ((R p) ^ (-1 : ℝ) * (2 * π * p 1)) +
              ((2 * π * p 2) * ((R p) ^ (-1 : ℝ) * (2 * π * p 2)) +
                M * ((R p) ^ (-1 : ℝ) * M))) = (R p) ^ (-1 : ℝ) * R p := by
          dsimp [R]
          rw [← hNormSq]
          ring
        rw [hNumer, Real.rpow_neg_one, inv_mul_cancel₀ (hR_pos p).ne']
      rw [← ContinuousLinearMap.add_apply, ← smulLeftCLM_add ((hCoordTemp 2).mul (hrj_temp 2)) (hMTemp.mul hrM_temp),
        ← ContinuousLinearMap.add_apply, ← smulLeftCLM_add ((hCoordTemp 1).mul (hrj_temp 1))
          (((hCoordTemp 2).mul (hrj_temp 2)).add (hMTemp.mul hrM_temp)),
        ← ContinuousLinearMap.add_apply, ← smulLeftCLM_add ((hCoordTemp 0).mul (hrj_temp 0))
          (((hCoordTemp 1).mul (hrj_temp 1)).add (((hCoordTemp 2).mul (hrj_temp 2)).add (hMTemp.mul hrM_temp))),
        hAlg, smulLeftCLM_const, one_smul]
    simp only [add_assoc]
    refine dirac_rearrange16_cancel ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact hAnt01
    · exact hAnt02
    · exact hAnt12
    · exact hAnt0b
    · exact hAnt1b
    · exact hAnt2b
    · exact hSum4
  have hu_L2 : MemSobolev 0 2 u := by
    rw [huEq]
    refine MemSobolev.add ?_ ?_
    · rw [Fin.sum_univ_three]
      refine MemSobolev.add (MemSobolev.add ?_ ?_) ?_
      · exact memSobolev_spinorPostcomp _ (hDu.fourierMultiplierCLM_of_bounded (hrj_temp 0) (hrj_bound 0))
      · exact memSobolev_spinorPostcomp _ (hDu.fourierMultiplierCLM_of_bounded (hrj_temp 1) (hrj_bound 1))
      · exact memSobolev_spinorPostcomp _ (hDu.fourierMultiplierCLM_of_bounded (hrj_temp 2) (hrj_bound 2))
    · exact memSobolev_spinorPostcomp _ (hDu.fourierMultiplierCLM_of_bounded hrM_temp hrM_bound)
  exact diracOp_H1_regularity M u hu_L2 hDu

end DiracOperatorAndRegularity

/-! ## Section 4: Bounded Walecka Potential Stability on $H^1(\mathbb{R}^3, \mathbb{C}^4)$ -/

section WaleckaPotentialStability

/-- Relativistic Dirac–Walecka mean-field potential `W = β S(x) + V(x)` acting on `𝓢'(ℝ³, ℂ⁴)`. -/
def waleckaPot (S_pot V_pot : Space3 → ℝ) : 𝓢'(Space3, Spinor4) →L[ℂ] 𝓢'(Space3, Spinor4) :=
  spinorPostcomp (matToSpinorCLM betaMat) ∘L
    PointwiseConvergenceCLM.precomp Spinor4 (SchwartzMap.smulLeftCLM ℂ (fun x => (S_pot x : ℂ))) +
  PointwiseConvergenceCLM.precomp Spinor4 (SchwartzMap.smulLeftCLM ℂ (fun x => (V_pot x : ℂ)))

theorem waleckaPot_apply (S_pot V_pot : Space3 → ℝ) (u : 𝓢'(Space3, Spinor4)) :
    waleckaPot S_pot V_pot u =
      spinorPostcomp (matToSpinorCLM betaMat) (smulLeftCLM Spinor4 (fun x => (S_pot x : ℂ)) u) +
      smulLeftCLM Spinor4 (fun x => (V_pot x : ℂ)) u :=
  rfl

/-- Bounded smooth scalar/vector Walecka potentials preserve `L²(ℝ³, ℂ⁴)`. -/
theorem waleckaPot_maps_L2_to_L2 {S_pot V_pot : Space3 → ℝ}
    (hS_temp : S_pot.HasTemperateGrowth) (hV_temp : V_pot.HasTemperateGrowth)
    (hS_bdd : ∃ C, ∀ x, |S_pot x| ≤ C) (hV_bdd : ∃ C, ∀ x, |V_pot x| ≤ C)
    {u : 𝓢'(Space3, Spinor4)} (hu : MemSobolev 0 2 u) :
    MemSobolev 0 2 (waleckaPot S_pot V_pot u) := by
  have hS_tempC : (fun x : Space3 => (S_pot x : ℂ)).HasTemperateGrowth :=
    Complex.hasTemperateGrowth_ofReal.comp hS_temp
  have hV_tempC : (fun x : Space3 => (V_pot x : ℂ)).HasTemperateGrowth :=
    Complex.hasTemperateGrowth_ofReal.comp hV_temp
  have hS_bddC : ∃ C, ∀ x : Space3, ‖(S_pot x : ℂ)‖ ≤ C := by
    obtain ⟨C, hC⟩ := hS_bdd
    exact ⟨C, fun x => by simpa [Complex.norm_real, Real.norm_eq_abs] using hC x⟩
  have hV_bddC : ∃ C, ∀ x : Space3, ‖(V_pot x : ℂ)‖ ≤ C := by
    obtain ⟨C, hC⟩ := hV_bdd
    exact ⟨C, fun x => by simpa [Complex.norm_real, Real.norm_eq_abs] using hC x⟩
  rw [waleckaPot_apply]
  exact (memSobolev_spinorPostcomp _ (memSobolev_zero_smulLeftCLM_of_bounded hu hS_tempC hS_bddC)).add
    (memSobolev_zero_smulLeftCLM_of_bounded hu hV_tempC hV_bddC)

/-- Perturbed Dirac–Walecka operator maps `H¹(ℝ³, ℂ⁴)` into `L²(ℝ³, ℂ⁴)`. -/
theorem diracWalecka_maps_H1_to_L2 (M : ℝ) {S_pot V_pot : Space3 → ℝ}
    (hS_temp : S_pot.HasTemperateGrowth) (hV_temp : V_pot.HasTemperateGrowth)
    (hS_bdd : ∃ C, ∀ x, |S_pot x| ≤ C) (hV_bdd : ∃ C, ∀ x, |V_pot x| ≤ C)
    {u : 𝓢'(Space3, Spinor4)} (hu : MemSobolev 1 2 u) :
    MemSobolev 0 2 ((diracOp M + waleckaPot S_pot V_pot) u) := by
  have hu0 : MemSobolev 0 2 u := hu.mono (by norm_num)
  exact (diracOp_maps_H1_to_L2 M hu).add
    (waleckaPot_maps_L2_to_L2 hS_temp hV_temp hS_bdd hV_bdd hu0)

/-- **Walecka Potential Stability of $H^1(\mathbb{R}^3, \mathbb{C}^4)$ Elliptic Regularity**:
For any bounded smooth Walecka scalar/vector potentials `(S_pot, V_pot)`, if `u ∈ L²` and
`(diracOp M + waleckaPot S_pot V_pot) u ∈ L²`, then `u ∈ H¹(ℝ³, ℂ⁴)`. -/
theorem diracWalecka_H1_regularity (M : ℝ) {S_pot V_pot : Space3 → ℝ}
    (hS_temp : S_pot.HasTemperateGrowth) (hV_temp : V_pot.HasTemperateGrowth)
    (hS_bdd : ∃ C, ∀ x, |S_pot x| ≤ C) (hV_bdd : ∃ C, ∀ x, |V_pot x| ≤ C)
    (u : 𝓢'(Space3, Spinor4)) (hu : MemSobolev 0 2 u)
    (hDWu : MemSobolev 0 2 ((diracOp M + waleckaPot S_pot V_pot) u)) :
    MemSobolev 1 2 u := by
  have hWu : MemSobolev 0 2 (waleckaPot S_pot V_pot u) :=
    waleckaPot_maps_L2_to_L2 hS_temp hV_temp hS_bdd hV_bdd hu
  have hDu : MemSobolev 0 2 (diracOp M u) := by
    have hEq : diracOp M u = (diracOp M + waleckaPot S_pot V_pot) u - waleckaPot S_pot V_pot u := by
      simp [ContinuousLinearMap.add_apply]
    rw [hEq]
    exact hDWu.sub hWu
  exact diracOp_H1_regularity M u hu hDu

end WaleckaPotentialStability

end InfoGeometry.Physics.DiracWaleckaSobolevRegularity
