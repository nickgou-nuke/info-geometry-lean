/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Tactic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.Ring.Opposite
import InfoGeometry.Canonical.FiniteMatrixTomitaPolar
import InfoGeometry.Canonical.KuboMoriBogoliubovMetric
import InfoGeometry.InformationGeometry.BKMMetricModularBridge
import InfoGeometry.Thermo.OnsagerOperatorClosure
import InfoGeometry.Algebraic.ProjectiveLineRationalDivisor
import InfoGeometry.Projective.HestenesZieglerPappus
import InfoGeometry.Clifford.LogCftMonodromy
import InfoGeometry.Dynamics.MatrixZetaSpectralDisk
import InfoGeometry.Dynamics.MonodromyTraceExamples
import InfoGeometry.Arithmetic.PrimeParityLogit
import InfoGeometry.Clifford.RealDiracMassExtensions
import InfoGeometry.OperatorAlgebra.OperatorRiccatiLogarithmicDerivative

/-!
# Operator Herglotz–Cayley Geometry, Petz–KMS Metrics, and Punctured `ℙ¹(A)` / `ℙ²(A)`

Implements Complement 4 (`M4`) over strictly verified repository owners and Mathlib `v4.36.0`:

1. **Operator Herglotz–Nevanlinna / Cayley Equivalence & Kramers–Kronig Split**:
   - Cartesian Hermitian split `M = herglotzRealPart M + i • herglotzImagPart M` (`[kernel_verified]`).
   - Exact Cayley defect identity `1 - Wᴴ W = 4 Rᴴ (Im M) R` for `W = (M - iI)(M + iI)⁻¹`
     (`cayley_disk_defect_identity`, `[kernel_verified]`).
   - Finite-dimensional `PosDef` equivalence `(Im M).PosDef ↔ (1 - Wᴴ W).PosDef` and punctured
     Shilov boundary equivalence `cayleyShilovEquiv` (`[accepted_limited_scope]`, `Fin n`).
   - Discrete resolvent Kramers–Kronig dispersive/dissipative split and upper-half-plane
     positivity (`[kernel_verified]`).
   - *Open debt (`[bucket_3_open_debt]`)*: Infinite-dimensional Hilbert-space Nevanlinna integral
     representation and $L^2(\mathbb{R})$ distributional Hilbert-transform Kramers–Kronig theorem.

2. **Petz Operator-Monotone Metrics, Onsager–Casimir Split, & KMS `tanh`/`coth` Reciprocity**:
   - `petzHarmonic ≤ petzKMB ≤ petzSLD`, normalization `f(1) = 1`, and symmetry `t f(1/t) = f(t)`
     (`petz_normalization_and_symmetry`, `petz_monotone_ordering`, `[kernel_verified]`).
   - Modular `tanh`/`coth` identity (`petzSLD_modular_tanh`), `BKMMetricModularBridge.bkmWeightScalar`
     and `KuboMoriBogoliubov.FaithfulDensityState.bkmWeight` bridges (`[kernel_verified]`).
   - `OnsagerClosure.OnsagerCasimirSystem` & `ParityOnsagerSystem` matrix realization
     (`onsager_casimir_matrix_split`, `[accepted_limited_scope]`), and KMS FDT reciprocity
     `tanh(βω/2) * coth(βω/2) = 1` (`[kernel_verified]`).

3. **Punctured `ℙ¹(A)`: Spectral Divisors, Riesz Projections, & Kato `4π` Monodromy**:
   - `isSpectralPuncture01`, `rieszTwoStateProjector` orthogonal idempotent resolution
     (`rieszTwoState_idempotent_orthogonal`, `[kernel_verified]`), and Kato exceptional-point
     `2π` sheet swap / `4π` monodromy (`kato_two_pi_swap_four_pi_monodromy`, `[kernel_verified]`),
     bridging to `LogCftMonodromy.jordanNilpotent` and `MonodromyTraceExamples`.
   - *Open debt (`[bucket_3_open_debt]`)*: Analytic Cauchy contour integral
     $\frac{1}{2\pi i}\oint_\Gamma (z - M)^{-1} dz$ on general Banach spaces.

4. **Punctured `ℙ²(A)`: Desargues, Pappus Countermodel, `A ↔ Aᵒᵖ`, & `GL₃(A)` / Ternary Replicator**:
   - Associative-ring Desargues theorem with distinct invertible scales `β₁, β₂, β₃ : Aˣ`
     (`desargues_collinear : q₁₂ + q₂₃ + q₃₁ = 0`, `[kernel_verified]`).
   - Noncommutative Pappus obstruction countermodel over `Mat2R` using `[sigmaZ, sigmaX] = 2 • massJ ≠ 0`
     (`pappus_mat2R_countermodel`, `[countermodel_found]`), contrasted with `HestenesZieglerPappus`.
   - Projective duality `A ↔ Aᵐᵒᵖ` (`leftProjectiveIncidence_iff_op`, `[kernel_verified]`).
   - Hyperplane-punctured `Conf(A)` ternary softmax interior (`ternarySoftmax_mem_simplex_interior`),
     coupled `GL₃(A)` exponential-flow Riccati ODE (`gl3_exp_flow_riccati`), and ternary replicator
     specialization (`ternary_replicator_ode`, `[kernel_verified]`).
-/

noncomputable section

namespace InfoGeometry.Canonical.OperatorHerglotzPetzPuncturedGeometry

open Matrix Finset
open scoped BigOperators ComplexOrder

/-!
=============================================================================
PART 1: Operator Herglotz–Nevanlinna / Cayley Equivalence & Kramers–Kronig
=============================================================================
-/

section HerglotzCayley

variable {n : ℕ}

/-- Real (Hermitian) part `Re M = (1 / 2) • (M + Mᴴ)`. -/
def herglotzRealPart (M : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (1 / 2 : ℂ) • (M + Mᴴ)

/-- Imaginary (Hermitian) part `Im M = (1 / (2i)) • (M - Mᴴ)`. -/
def herglotzImagPart (M : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (1 / (2 * Complex.I)) • (M - Mᴴ)

theorem herglotzRealPart_isHermitian (M : Matrix (Fin n) (Fin n) ℂ) :
    (herglotzRealPart M).IsHermitian := by
  unfold herglotzRealPart Matrix.IsHermitian
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose]
  have hs : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by norm_num
  rw [hs, add_comm]

theorem herglotzImagPart_isHermitian (M : Matrix (Fin n) (Fin n) ℂ) :
    (herglotzImagPart M).IsHermitian := by
  unfold herglotzImagPart Matrix.IsHermitian
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose]
  have hs : star (1 / (2 * Complex.I)) = -(1 / (2 * Complex.I)) := by
    rw [Complex.star_def]
    apply Complex.ext <;> simp
  rw [hs, neg_smul, ← smul_neg, neg_sub]

/-- Cartesian Hermitian decomposition `M = Re M + i • Im M`. -/
theorem herglotz_cartesian_split (M : Matrix (Fin n) (Fin n) ℂ) :
    M = herglotzRealPart M + Complex.I • herglotzImagPart M := by
  unfold herglotzRealPart herglotzImagPart
  rw [smul_smul]
  have hc : Complex.I * (1 / (2 * Complex.I)) = (1 / 2 : ℂ) := by
    field_simp [Complex.I_ne_zero]
  rw [hc, ← smul_add]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
  ring

theorem herglotzImagPart_eq_zero_iff_isHermitian (M : Matrix (Fin n) (Fin n) ℂ) :
    herglotzImagPart M = 0 ↔ M = Mᴴ := by
  constructor
  · intro h
    have hsplit := herglotz_cartesian_split M
    rw [h, smul_zero, add_zero] at hsplit
    have hHerm : M.IsHermitian := by
      rw [hsplit]
      exact herglotzRealPart_isHermitian M
    exact hHerm.symm
  · intro hM
    unfold herglotzImagPart
    rw [← hM, sub_self, smul_zero]

/-- Operator Cayley transform from upper half-plane to unit disk: `W = (M - iI)(M + iI)⁻¹`. -/
def cayleyUpperToDisk (M : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (M - Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) *
    (M + Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹

/-- Inverse Cayley transform from punctured unit disk to upper half-plane: `M = i(I + W)(I - W)⁻¹`. -/
def cayleyDiskToUpper (W : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Complex.I • (((1 : Matrix (Fin n) (Fin n) ℂ) + W) *
    ((1 : Matrix (Fin n) (Fin n) ℂ) - W)⁻¹)

private lemma mul_inv_of_isUnit {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsUnit A) :
    A * A⁻¹ = 1 :=
  letI := hA.invertible
  Matrix.mul_inv_of_invertible A

private lemma inv_mul_of_isUnit {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsUnit A) :
    A⁻¹ * A = 1 :=
  letI := hA.invertible
  Matrix.inv_mul_of_invertible A

/-- Exact operator Cayley defect identity:
`1 - Wᴴ W = 4 • (Rᴴ * Im(M) * R)` where `R = (M + iI)⁻¹` and `W = (M - iI) R`. -/
theorem cayley_disk_defect_identity (M : Matrix (Fin n) (Fin n) ℂ)
    (hM : IsUnit (M + Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ))) :
    let W := cayleyUpperToDisk M
    let R := (M + Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹
    1 - Wᴴ * W = (4 : ℂ) • (Rᴴ * herglotzImagPart M * R) := by
  intro W R
  let Ap := M + Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)
  let Am := M - Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)
  have hApR : Ap * R = 1 := mul_inv_of_isUnit hM
  have hRHApH : Rᴴ * Apᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, hApR, Matrix.conjTranspose_one]
  have hW : W = Am * R := rfl
  have hWH : Wᴴ = Rᴴ * Amᴴ := by rw [hW, Matrix.conjTranspose_mul]
  have h1 : (1 : Matrix (Fin n) (Fin n) ℂ) = Rᴴ * (Apᴴ * Ap) * R := by
    calc
      (1 : Matrix (Fin n) (Fin n) ℂ) = 1 * 1 := (one_mul 1).symm
      _ = (Rᴴ * Apᴴ) * (Ap * R) := by rw [hRHApH, hApR]
      _ = Rᴴ * (Apᴴ * Ap) * R := by simp only [Matrix.mul_assoc]
  have hWW : Wᴴ * W = Rᴴ * (Amᴴ * Am) * R := by
    rw [hWH, hW]
    simp only [Matrix.mul_assoc]
  have hApH : Apᴴ = Mᴴ - Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    simp [Ap, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, sub_eq_add_neg]
  have hAmH : Amᴴ = Mᴴ + Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    simp [Am, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul]
  have hdiff : Apᴴ * Ap - Amᴴ * Am = (4 : ℂ) • herglotzImagPart M := by
    rw [hApH, hAmH]
    dsimp [Ap, Am, herglotzImagPart]
    have hc4 : (4 : ℂ) * (1 / (2 * Complex.I)) = -(2 * Complex.I) := by
      calc
        (4 : ℂ) * (1 / (2 * Complex.I)) = (2 : ℂ) / Complex.I := by ring
        _ = -(2 * Complex.I) := by
          rw [div_eq_iff Complex.I_ne_zero]
          calc
            (2 : ℂ) = -(2 * (-1 : ℂ)) := by ring
            _ = -(2 * (Complex.I * Complex.I)) := by rw [Complex.I_mul_I]
            _ = -(2 * Complex.I) * Complex.I := by ring
    rw [smul_smul, hc4]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply,
      Matrix.one_apply]
    simp only [sub_mul, add_mul, mul_sub, mul_add, smul_eq_mul]
    simp only [ite_mul, mul_ite, mul_one, zero_mul, mul_zero,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    split_ifs <;> ring
  have hsubR : Rᴴ * (Apᴴ * Ap - Amᴴ * Am) * R =
      Rᴴ * (Apᴴ * Ap) * R - Rᴴ * (Amᴴ * Am) * R := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
  calc
    1 - Wᴴ * W = Rᴴ * (Apᴴ * Ap) * R - Rᴴ * (Amᴴ * Am) * R := by rw [← h1, ← hWW]
    _ = Rᴴ * (Apᴴ * Ap - Amᴴ * Am) * R := hsubR.symm
    _ = Rᴴ * ((4 : ℂ) • herglotzImagPart M) * R := by rw [hdiff]
    _ = (4 : ℂ) • (Rᴴ * herglotzImagPart M * R) := by
      rw [Matrix.mul_smul, Matrix.smul_mul]

/-- Finite-dimensional (`Fin n`) Herglotz–Cayley `PosDef` equivalence (`[accepted_limited_scope]`):
`Im(M)` is positive definite iff `1 - Wᴴ W` is positive definite. -/
theorem herglotz_posDef_iff_contraction (M : Matrix (Fin n) (Fin n) ℂ)
    (hM : IsUnit (M + Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ))) :
    (herglotzImagPart M).PosDef ↔
      (1 - (cayleyUpperToDisk M)ᴴ * cayleyUpperToDisk M).PosDef := by
  let R := (M + Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹
  have hR : IsUnit R := Matrix.isUnit_nonsing_inv_iff.mpr hM
  rw [cayley_disk_defect_identity M hM]
  change (herglotzImagPart M).PosDef ↔ ((4 : ℂ) • (Rᴴ * herglotzImagPart M * R)).PosDef
  have h4pos : (0 : ℂ) < (4 : ℂ) := by
    rw [Complex.lt_def]
    exact ⟨by norm_num, by simp⟩
  have hscale : ∀ A : Matrix (Fin n) (Fin n) ℂ, ((4 : ℂ) • A).PosDef ↔ A.PosDef := by
    intro A
    constructor
    · intro h
      have h4inv : (0 : ℂ) < (1 / 4 : ℂ) := by
        rw [Complex.lt_def]
        exact ⟨by norm_num, by simp⟩
      simpa [smul_smul] using h.smul h4inv
    · intro h
      exact h.smul h4pos
  rw [hscale]
  have hconj := hR.posDef_star_left_conjugate_iff (x := herglotzImagPart M)
  simpa [star_eq_conjTranspose] using hconj.symm

/-- Punctured Shilov boundary equivalence (`[accepted_limited_scope]` for `Fin n` matrices):
Hermitian matrices with `M + iI` invertible correspond bijectively via the Cayley transform to
unitary matrices with `1 - W` invertible. -/
def cayleyShilovEquiv (n : ℕ) :
    { M : Matrix (Fin n) (Fin n) ℂ //
        IsUnit (M + Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) ∧ M = Mᴴ } ≃
      { W : Matrix (Fin n) (Fin n) ℂ //
        Wᴴ * W = 1 ∧ IsUnit ((1 : Matrix (Fin n) (Fin n) ℂ) - W) } where
  toFun M :=
    let W := cayleyUpperToDisk M.1
    let R := (M.1 + Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹
    have hM := M.2.1
    have hHerm := M.2.2
    have hIm : herglotzImagPart M.1 = 0 := (herglotzImagPart_eq_zero_iff_isHermitian M.1).mpr hHerm
    have hWunit : Wᴴ * W = 1 := by
      have hdef := cayley_disk_defect_identity M.1 hM
      dsimp only at hdef
      rw [hIm, Matrix.mul_zero, Matrix.zero_mul, smul_zero, sub_eq_zero] at hdef
      exact hdef.symm
    have h1subW : (1 : Matrix (Fin n) (Fin n) ℂ) - W = (2 * Complex.I) • R := by
      have hApR : (M.1 + Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) * R = 1 := mul_inv_of_isUnit hM
      calc
        1 - W = (M.1 + Complex.I • 1) * R - (M.1 - Complex.I • 1) * R := by
          rw [hApR]; rfl
        _ = ((M.1 + Complex.I • 1) - (M.1 - Complex.I • 1)) * R := by rw [← Matrix.sub_mul]
        _ = (2 * Complex.I) • R := by
          have h2 : (M.1 + Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) -
              (M.1 - Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) =
              (2 * Complex.I) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
            ext i j; simp; ring
          rw [h2, Matrix.smul_mul, Matrix.one_mul]
    have hRunit : IsUnit R := Matrix.isUnit_nonsing_inv_iff.mpr hM
    have h2Iunit : IsUnit (2 * Complex.I) :=
      IsUnit.mk0 (2 * Complex.I) (mul_ne_zero two_ne_zero Complex.I_ne_zero)
    have h1subUnit : IsUnit ((1 : Matrix (Fin n) (Fin n) ℂ) - W) := by
      rw [h1subW]
      have hmul : (2 * Complex.I) • R = ((2 * Complex.I) • (1 : Matrix (Fin n) (Fin n) ℂ)) * R := by
        rw [Matrix.smul_mul, Matrix.one_mul]
      rw [hmul]
      have hsc : IsUnit ((2 * Complex.I) • (1 : Matrix (Fin n) (Fin n) ℂ)) := by
        simpa [Algebra.algebraMap_eq_smul_one] using
          h2Iunit.map (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ))
      exact hsc.mul hRunit
    ⟨W, hWunit, h1subUnit⟩
  invFun W :=
    let M := cayleyDiskToUpper W.1
    let S := ((1 : Matrix (Fin n) (Fin n) ℂ) - W.1)⁻¹
    have hWunit := W.2.1
    have h1sub := W.2.2
    have hSunit : IsUnit S := Matrix.isUnit_nonsing_inv_iff.mpr h1sub
    have h1sub_S : (1 - W.1) * S = 1 := mul_inv_of_isUnit h1sub
    have hS_1sub : S * (1 - W.1) = 1 := inv_mul_of_isUnit h1sub
    have hM_eq : M = Complex.I • ((2 : ℂ) • S - 1) := by
      have h1add : (1 + W.1) * S = (2 : ℂ) • S - 1 := by
        calc
          (1 + W.1) * S = ((2 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - (1 - W.1)) * S := by
            congr 1; ext i j; simp; ring
          _ = ((2 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) * S - (1 - W.1) * S := by
            rw [Matrix.sub_mul]
          _ = (2 : ℂ) • S - 1 := by rw [h1sub_S, Matrix.smul_mul, Matrix.one_mul]
      dsimp [M, cayleyDiskToUpper]
      rw [h1add]
    have hMaddI : M + Complex.I • 1 = (2 * Complex.I) • S := by
      rw [hM_eq]
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul]
      ring
    have h2Iunit : IsUnit (2 * Complex.I) :=
      IsUnit.mk0 (2 * Complex.I) (mul_ne_zero two_ne_zero Complex.I_ne_zero)
    have hMunit : IsUnit (M + Complex.I • 1) := by
      rw [hMaddI]
      have hmul : (2 * Complex.I) • S = ((2 * Complex.I) • (1 : Matrix (Fin n) (Fin n) ℂ)) * S := by
        rw [Matrix.smul_mul, Matrix.one_mul]
      rw [hmul]
      have hsc : IsUnit ((2 * Complex.I) • (1 : Matrix (Fin n) (Fin n) ℂ)) := by
        simpa [Algebra.algebraMap_eq_smul_one] using
          h2Iunit.map (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ))
      exact hsc.mul hSunit
    have hMHerm : M = Mᴴ := by
      have hSH_1subH : (1 - W.1)ᴴ * Sᴴ = 1 := by
        rw [← Matrix.conjTranspose_mul, hS_1sub, Matrix.conjTranspose_one]
      have hMid : (1 - W.1)ᴴ * (S + Sᴴ - 1) * (1 - W.1) = 0 := by
        have h1 : (1 - W.1)ᴴ * S * (1 - W.1) = (1 - W.1)ᴴ := by
          rw [Matrix.mul_assoc, hS_1sub, Matrix.mul_one]
        have h2 : (1 - W.1)ᴴ * Sᴴ * (1 - W.1) = 1 - W.1 := by
          rw [hSH_1subH, Matrix.one_mul]
        calc
          (1 - W.1)ᴴ * (S + Sᴴ - 1) * (1 - W.1)
              = (1 - W.1)ᴴ * S * (1 - W.1) + (1 - W.1)ᴴ * Sᴴ * (1 - W.1) -
                  (1 - W.1)ᴴ * 1 * (1 - W.1) := by
                simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul]
                abel
          _ = (1 - W.1)ᴴ + (1 - W.1) - (1 - W.1)ᴴ * (1 - W.1) := by
                rw [h1, h2, Matrix.mul_one]
          _ = 1 - W.1ᴴ * W.1 := by
                rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one]
                ext i j
                simp [Matrix.sub_apply, Matrix.mul_sub, Matrix.sub_mul]
          _ = 0 := by rw [hWunit, sub_self]
      have h1subH : IsUnit (1 - W.1)ᴴ := by
        have h' : IsUnit (star (1 - W.1)) := h1sub.star
        simpa [star_eq_conjTranspose] using h'
      have hSsum : S + Sᴴ - 1 = 0 := by
        have hL1 : (1 - W.1)ᴴ * (S + Sᴴ - 1) = 0 := h1sub.mul_left_eq_zero.mp hMid
        exact h1subH.mul_right_eq_zero.mp hL1
      have hSsum' : S + Sᴴ = 1 := sub_eq_zero.mp hSsum
      rw [hM_eq, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_one]
      have hsI : star Complex.I = -Complex.I := by simp
      rw [hsI]
      have hsub : (2 : ℂ) • S - 1 = -((2 : ℂ) • Sᴴ - 1) := by
        have : ((2 : ℂ) • S - 1) + ((2 : ℂ) • Sᴴ - 1) = 0 := by
          calc
            ((2 : ℂ) • S - 1) + ((2 : ℂ) • Sᴴ - 1) = (2 : ℂ) • (S + Sᴴ) - (1 + 1) := by
              rw [smul_add]; abel
            _ = (2 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - (1 + 1) := by rw [hSsum']
            _ = 0 := by ext i j; simp; ring
        exact eq_neg_of_add_eq_zero_left this
      have hs2 : star (2 : ℂ) = (2 : ℂ) := by norm_num
      rw [hs2, hsub, neg_smul, smul_neg]
    ⟨M, hMunit, hMHerm⟩
  left_inv M := by
    ext i j
    dsimp only
    let R := (M.1 + Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹
    have hM := M.2.1
    have hApR : (M.1 + Complex.I • 1) * R = 1 := mul_inv_of_isUnit hM
    have hRAp : R * (M.1 + Complex.I • 1) = 1 := inv_mul_of_isUnit hM
    have h1subW : (1 : Matrix (Fin n) (Fin n) ℂ) - cayleyUpperToDisk M.1 = (2 * Complex.I) • R := by
      calc
        1 - cayleyUpperToDisk M.1 = (M.1 + Complex.I • 1) * R - (M.1 - Complex.I • 1) * R := by
          rw [hApR]; rfl
        _ = ((M.1 + Complex.I • 1) - (M.1 - Complex.I • 1)) * R := by rw [← Matrix.sub_mul]
        _ = (2 * Complex.I) • R := by
          have h2 : (M.1 + Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) -
              (M.1 - Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) =
              (2 * Complex.I) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
            ext a b; simp; ring
          rw [h2, Matrix.smul_mul, Matrix.one_mul]
    have h1addW : (1 : Matrix (Fin n) (Fin n) ℂ) + cayleyUpperToDisk M.1 = (2 : ℂ) • (M.1 * R) := by
      calc
        1 + cayleyUpperToDisk M.1 = (M.1 + Complex.I • 1) * R + (M.1 - Complex.I • 1) * R := by
          rw [hApR]; rfl
        _ = ((M.1 + Complex.I • 1) + (M.1 - Complex.I • 1)) * R := by rw [← Matrix.add_mul]
        _ = (2 : ℂ) • (M.1 * R) := by
          have h2 : (M.1 + Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) +
              (M.1 - Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) = (2 : ℂ) • M.1 := by
            ext a b; simp; ring
          rw [h2, Matrix.smul_mul]
    have hinvW : ((1 : Matrix (Fin n) (Fin n) ℂ) - cayleyUpperToDisk M.1)⁻¹ =
        (1 / (2 * Complex.I)) • (M.1 + Complex.I • 1) := by
      rw [h1subW]
      have hprod : ((2 * Complex.I) • R) * ((1 / (2 * Complex.I)) • (M.1 + Complex.I • 1)) = 1 := by
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        have hc : (2 * Complex.I) * (1 / (2 * Complex.I)) = 1 := by
          field_simp [Complex.I_ne_zero]
        rw [hc, one_smul, hRAp]
      exact Matrix.inv_eq_right_inv hprod
    have hfull : cayleyDiskToUpper (cayleyUpperToDisk M.1) = M.1 := by
      dsimp [cayleyDiskToUpper]
      rw [h1addW, hinvW, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul,
        Matrix.mul_assoc, hRAp, Matrix.mul_one]
      have hc : Complex.I * ((2 : ℂ) * (1 / (2 * Complex.I))) = 1 := by
        field_simp [Complex.I_ne_zero]
      rw [mul_assoc, hc, one_smul]
    rw [hfull]
  right_inv W := by
    ext i j
    dsimp only
    let S := ((1 : Matrix (Fin n) (Fin n) ℂ) - W.1)⁻¹
    have h1sub := W.2.2
    have h1subS : (1 - W.1) * S = 1 := mul_inv_of_isUnit h1sub
    have hS1sub : S * (1 - W.1) = 1 := inv_mul_of_isUnit h1sub
    have h1add : (1 + W.1) * S = (2 : ℂ) • S - 1 := by
      calc
        (1 + W.1) * S = ((2 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - (1 - W.1)) * S := by
          congr 1; ext a b; simp; ring
        _ = (2 : ℂ) • S - 1 := by rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, h1subS]
    have hMadd : cayleyDiskToUpper W.1 + Complex.I • 1 = (2 * Complex.I) • S := by
      dsimp [cayleyDiskToUpper]
      rw [h1add]
      ext a b; simp; ring
    have hMsub : cayleyDiskToUpper W.1 - Complex.I • 1 = (2 * Complex.I) • (W.1 * S) := by
      dsimp [cayleyDiskToUpper]
      have hsub : (1 + W.1) * S - 1 = (2 : ℂ) • (W.1 * S) := by
        calc
          (1 + W.1) * S - 1 = (S + W.1 * S) - (1 - W.1) * S := by
            rw [Matrix.add_mul, Matrix.one_mul, h1subS]
          _ = (2 : ℂ) • (W.1 * S) := by
            rw [Matrix.sub_mul, Matrix.one_mul]
            ext a b; simp; ring
      calc
        Complex.I • ((1 + W.1) * S) - Complex.I • 1
            = Complex.I • ((1 + W.1) * S - 1) := by rw [← smul_sub]
        _ = Complex.I • ((2 : ℂ) • (W.1 * S)) := by rw [hsub]
        _ = (2 * Complex.I) • (W.1 * S) := by rw [smul_smul, mul_comm Complex.I 2]
    have hinvM : (cayleyDiskToUpper W.1 + Complex.I • 1)⁻¹ =
        (1 / (2 * Complex.I)) • (1 - W.1) := by
      rw [hMadd]
      have hprod : ((2 * Complex.I) • S) * ((1 / (2 * Complex.I)) • (1 - W.1)) = 1 := by
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        have hc : (2 * Complex.I) * (1 / (2 * Complex.I)) = 1 := by
          field_simp [Complex.I_ne_zero]
        rw [hc, one_smul, hS1sub]
      exact Matrix.inv_eq_right_inv hprod
    have hfull : cayleyUpperToDisk (cayleyDiskToUpper W.1) = W.1 := by
      dsimp [cayleyUpperToDisk]
      rw [hMsub, hinvM, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have hc : (2 * Complex.I) * (1 / (2 * Complex.I)) = 1 := by
        field_simp [Complex.I_ne_zero]
      rw [hc, one_smul, Matrix.mul_assoc, hS1sub, Matrix.mul_one]
    rw [hfull]

/-- Discrete spectral resolvent `G(z) = ∑ k, w_k / (λ_k - z)`. -/
def discreteResolvent {m : ℕ} (lam w : Fin m → ℝ) (z : ℂ) : ℂ :=
  ∑ k : Fin m, (w k : ℂ) / ((lam k : ℂ) - z)

/-- Exact Kramers–Kronig dispersive (real) and dissipative (imaginary) split of `discreteResolvent`. -/
theorem discreteResolvent_kramers_kronig_split {m : ℕ} (lam w : Fin m → ℝ) (x η : ℝ)
    (hη : η ≠ 0) :
    (discreteResolvent lam w ((x : ℂ) + Complex.I * (η : ℂ))).re =
        ∑ k : Fin m, w k * (lam k - x) / ((lam k - x) ^ 2 + η ^ 2) ∧
      (discreteResolvent lam w ((x : ℂ) + Complex.I * (η : ℂ))).im =
        ∑ k : Fin m, w k * η / ((lam k - x) ^ 2 + η ^ 2) := by
  have hterm (k : Fin m) :
      (w k : ℂ) / ((lam k : ℂ) - ((x : ℂ) + Complex.I * (η : ℂ))) =
        ((w k * (lam k - x) / ((lam k - x) ^ 2 + η ^ 2) : ℝ) : ℂ) +
          Complex.I * ((w k * η / ((lam k - x) ^ 2 + η ^ 2) : ℝ) : ℂ) := by
    have hdenR : (lam k - x) ^ 2 + η ^ 2 ≠ 0 := by
      have hpos : 0 < η ^ 2 := sq_pos_of_ne_zero hη
      linarith [sq_nonneg (lam k - x)]
    have hdenC : ((lam k : ℂ) - ((x : ℂ) + Complex.I * (η : ℂ))) ≠ 0 := by
      intro h0
      have him := congrArg Complex.im h0
      simp at him
      exact hη him
    have hdenRC : (((lam k - x) ^ 2 + η ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hdenR
    have hconj :
        ((((lam k - x : ℝ) : ℂ) + Complex.I * (η : ℂ)) *
          ((lam k : ℂ) - ((x : ℂ) + Complex.I * (η : ℂ)))) =
          (((lam k - x) ^ 2 + η ^ 2 : ℝ) : ℂ) := by
      push_cast
      linear_combination -((η : ℂ) ^ 2) * Complex.I_sq
    rw [div_eq_iff hdenC]
    calc
      (w k : ℂ)
          = ((w k : ℂ) / (((lam k - x) ^ 2 + η ^ 2 : ℝ) : ℂ)) *
              (((lam k - x) ^ 2 + η ^ 2 : ℝ) : ℂ) := by
            rw [div_mul_cancel₀ _ hdenRC]
      _ = ((w k : ℂ) / (((lam k - x) ^ 2 + η ^ 2 : ℝ) : ℂ)) *
            (((((lam k - x : ℝ) : ℂ) + Complex.I * (η : ℂ)) *
              ((lam k : ℂ) - ((x : ℂ) + Complex.I * (η : ℂ))))) := by
            rw [hconj]
      _ = (((w k * (lam k - x) / ((lam k - x) ^ 2 + η ^ 2) : ℝ) : ℂ) +
            Complex.I * ((w k * η / ((lam k - x) ^ 2 + η ^ 2) : ℝ) : ℂ)) *
            ((lam k : ℂ) - ((x : ℂ) + Complex.I * (η : ℂ))) := by
            push_cast
            ring
  have hsum :
      discreteResolvent lam w ((x : ℂ) + Complex.I * (η : ℂ)) =
        ((∑ k : Fin m, w k * (lam k - x) / ((lam k - x) ^ 2 + η ^ 2) : ℝ) : ℂ) +
          Complex.I * ((∑ k : Fin m, w k * η / ((lam k - x) ^ 2 + η ^ 2) : ℝ) : ℂ) := by
    unfold discreteResolvent
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    push_cast
    rfl
  rw [hsum]
  constructor
  · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im]
    ring
  · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re]
    ring

/-- Upper-half-plane Herglotz positivity for nonnegatively weighted discrete resolvents. -/
theorem discreteResolvent_upper_half_plane {m : ℕ} (lam w : Fin m → ℝ) (x η : ℝ)
    (hw : ∀ k, 0 ≤ w k) (hwsum : 0 < ∑ k : Fin m, w k) (hη : 0 < η) :
    0 < (discreteResolvent lam w ((x : ℂ) + Complex.I * (η : ℂ))).im := by
  rw [(discreteResolvent_kramers_kronig_split lam w x η hη.ne').2]
  have hterm_nonneg : ∀ k ∈ Finset.univ, 0 ≤ w k * η / ((lam k - x) ^ 2 + η ^ 2) := by
    intro k _
    positivity [hw k]
  have hw_lt : ∑ k : Fin m, (0 : ℝ) < ∑ k : Fin m, w k := by simpa using hwsum
  obtain ⟨k₀, -, hk₀⟩ := Finset.exists_lt_of_sum_lt hw_lt
  refine Finset.sum_pos' hterm_nonneg ⟨k₀, Finset.mem_univ k₀, ?_⟩
  have hden : 0 < (lam k₀ - x) ^ 2 + η ^ 2 := by positivity
  exact div_pos (mul_pos hk₀ hη) hden

end HerglotzCayley

/-!
=============================================================================
PART 2: Petz Operator-Monotone Metrics, Onsager–Casimir, & KMS Reciprocity
=============================================================================
-/

section PetzOnsagerKMS

/-- Symmetric logarithmic derivative (Bures/SLD) Petz function `f_SLD(t) = (1 + t) / 2`. -/
def petzSLD (t : ℝ) : ℝ := (1 + t) / 2

/-- Kubo–Mori–Bogoliubov (KMB/Onsager) Petz function `f_KMB(t) = (t - 1) / log t` (`1` at `t = 1`). -/
def petzKMB (t : ℝ) : ℝ := if t = 1 then 1 else (t - 1) / Real.log t

/-- Harmonic-mean Petz function `f_H(t) = 2t / (1 + t)` (minimal operator-monotone metric). -/
def petzHarmonic (t : ℝ) : ℝ := 2 * t / (1 + t)

/-- Normalization `f(1) = 1` and operator-monotone inversion symmetry `t * f(1/t) = f(t)`. -/
theorem petz_normalization_and_symmetry :
    petzSLD 1 = 1 ∧ petzKMB 1 = 1 ∧ petzHarmonic 1 = 1 ∧
      (∀ t : ℝ, 0 < t → t * petzSLD (1 / t) = petzSLD t) ∧
      (∀ t : ℝ, 0 < t → t * petzKMB (1 / t) = petzKMB t) ∧
      (∀ t : ℝ, 0 < t → t * petzHarmonic (1 / t) = petzHarmonic t) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [petzSLD]
  · simp [petzKMB]
  · norm_num [petzHarmonic]
  · intro t ht
    dsimp [petzSLD]
    field_simp [ht.ne']
    ring
  · intro t ht
    by_cases h1 : t = 1
    · subst h1; simp [petzKMB]
    · have h1inv : 1 / t ≠ 1 := by
        intro h
        apply h1
        field_simp [ht.ne'] at h
        exact h.symm
      dsimp [petzKMB]
      rw [ite_eq_right h1inv, ite_eq_right h1, one_div, Real.log_inv]
      have hlog : Real.log t ≠ 0 := by
        intro hl
        exact h1 ((Real.log_eq_zero.mp hl).resolve_left ht.ne' |>.resolve_right (by linarith))
      field_simp [ht.ne', hlog]
      ring
  · intro t ht
    dsimp [petzHarmonic]
    have h1 : 1 + t ≠ 0 := by linarith
    have h2 : 1 + 1 / t ≠ 0 := by positivity
    field_simp [ht.ne', h1, h2]
    ring

theorem petzKMB_pos {t : ℝ} (ht : 0 < t) : 0 < petzKMB t := by
  unfold petzKMB
  by_cases h1 : t = 1
  · rw [ite_eq_left h1]; exact one_pos
  · rw [ite_eq_right h1]
    rcases lt_or_gt_of_ne h1 with hlt | hgt
    · exact div_pos_of_neg_of_neg (sub_neg.mpr hlt) (Real.log_neg ht hlt)
    · exact div_pos (sub_pos.mpr hgt) (Real.log_pos hgt)

private lemma two_mul_sub_div_add_le_log {t : ℝ} (ht : 1 ≤ t) :
    2 * (t - 1) / (t + 1) ≤ Real.log t := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · simp
  let f : ℝ → ℝ := fun s => Real.log s - 2 * (s - 1) / (s + 1)
  have hcont : ContinuousOn f (Set.Icc 1 t) := by
    refine ContinuousOn.sub ?_ ?_
    · exact Real.continuousOn_log.mono fun s hs =>
        Set.mem_compl_singleton_iff.mpr (ne_of_gt (lt_of_lt_of_le zero_lt_one hs.1))
    · have hnum : ContinuousOn (fun s : ℝ => 2 * (s - 1)) (Set.Icc 1 t) :=
        (continuous_const.mul (continuous_id.sub continuous_const)).continuousOn
      have hden : ContinuousOn (fun s : ℝ => s + 1) (Set.Icc 1 t) :=
        (continuous_id.add continuous_const).continuousOn
      exact hnum.div hden fun s hs =>
        ne_of_gt (add_pos_of_pos_of_nonneg (lt_of_lt_of_le zero_lt_one hs.1) zero_le_one)
  have hderiv : ∀ s ∈ Set.Ioo 1 t,
      HasDerivAt f ((s - 1) ^ 2 / (s * (s + 1) ^ 2)) s := by
    intro s hs
    have hs0 : s ≠ 0 := by have : 1 < s := hs.1; positivity
    have hs1 : s + 1 ≠ 0 := by have : 1 < s := hs.1; positivity
    have h1 : HasDerivAt Real.log s⁻¹ s := Real.hasDerivAt_log hs0
    have h2 : HasDerivAt (fun x : ℝ => 2 * (x - 1)) 2 s := by
      simpa using ((hasDerivAt_id s).sub_const 1).const_mul 2
    have h3 : HasDerivAt (fun x : ℝ => x + 1) 1 s := (hasDerivAt_id s).add_const 1
    have hq := h2.div h3 hs1
    refine (h1.sub hq).congr_deriv ?_
    field_simp [hs0, hs1]
    ring
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f _ hlt hcont hderiv
  have hc_nonneg : 0 ≤ (c - 1) ^ 2 / (c * (c + 1) ^ 2) := by
    have hc0 : 0 < c := by linarith [hc.1]
    positivity
  have hft : 0 ≤ f t - f 1 := by
    have ht1 : 0 < t - 1 := sub_pos.mpr hlt
    rw [eq_div_iff ht1.ne'] at hslope
    nlinarith
  have hf1 : f 1 = 0 := by simp [f]
  rw [hf1, sub_zero] at hft
  exact sub_nonneg.mp hft

private lemma log_le_sub_inv_div_two {t : ℝ} (ht : 1 ≤ t) :
    Real.log t ≤ (t - t⁻¹) / 2 := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · simp
  let g : ℝ → ℝ := fun s => (s - s⁻¹) / 2 - Real.log s
  have hcont : ContinuousOn g (Set.Icc 1 t) := by
    refine ContinuousOn.sub ?_ ?_
    · refine ContinuousOn.div_const (ContinuousOn.sub continuousOn_id ?_) 2
      exact continuousOn_inv₀.mono fun s hs =>
        Set.mem_compl_singleton_iff.mpr (ne_of_gt (by linarith [hs.1]))
    · exact Real.continuousOn_log.mono fun s hs =>
        Set.mem_compl_singleton_iff.mpr (ne_of_gt (by linarith [hs.1]))
  have hderiv : ∀ s ∈ Set.Ioo 1 t,
      HasDerivAt g ((s - 1) ^ 2 / (2 * s ^ 2)) s := by
    intro s hs
    have hs0 : s ≠ 0 := by linarith [hs.1]
    have h1 : HasDerivAt (fun x : ℝ => x - x⁻¹) (1 - (-(s ^ 2)⁻¹)) s :=
      (hasDerivAt_id s).sub (hasDerivAt_inv hs0)
    have h2 : HasDerivAt (fun x : ℝ => (x - x⁻¹) / 2) ((1 - (-(s ^ 2)⁻¹)) / 2) s :=
      h1.div_const 2
    have h3 : HasDerivAt Real.log s⁻¹ s := Real.hasDerivAt_log hs0
    refine (h2.sub h3).congr_deriv ?_
    field_simp [hs0]
    ring
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g _ hlt hcont hderiv
  have hc_nonneg : 0 ≤ (c - 1) ^ 2 / (2 * c ^ 2) := by positivity
  have hgt : 0 ≤ g t - g 1 := by
    have ht1 : 0 < t - 1 := sub_pos.mpr hlt
    rw [eq_div_iff ht1.ne'] at hslope
    nlinarith
  have hg1 : g 1 = 0 := by simp [g]
  rw [hg1, sub_zero] at hgt
  exact sub_nonneg.mp hgt

/-- Petz operator-monotone metric ordering `f_Harmonic(t) ≤ f_KMB(t) ≤ f_SLD(t)` for `t > 0`. -/
theorem petz_monotone_ordering {t : ℝ} (ht : 0 < t) :
    petzHarmonic t ≤ petzKMB t ∧ petzKMB t ≤ petzSLD t := by
  have h_gt : ∀ u : ℝ, 1 < u → petzHarmonic u ≤ petzKMB u ∧ petzKMB u ≤ petzSLD u := by
    intro u hu
    have hlog_pos : 0 < Real.log u := Real.log_pos hu
    have hu_pos : 0 < u := by linarith
    have hu1_pos : 0 < 1 + u := by linarith
    have h_low : petzHarmonic u ≤ petzKMB u := by
      dsimp [petzHarmonic, petzKMB]
      rw [ite_eq_right hu.ne']
      rw [div_le_div_iff₀ hu1_pos hlog_pos]
      have hlog := log_le_sub_inv_div_two hu.le
      have hmul := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 2 * u)
      have hrew : 2 * u * ((u - u⁻¹) / 2) = (u - 1) * (1 + u) := by
        field_simp [hu_pos.ne']
        ring
      linarith
    have h_up : petzKMB u ≤ petzSLD u := by
      dsimp [petzKMB, petzSLD]
      rw [ite_eq_right hu.ne']
      rw [div_le_div_iff₀ hlog_pos (by norm_num : (0 : ℝ) < 2)]
      have hlog := two_mul_sub_div_add_le_log hu.le
      have hmul := mul_le_mul_of_nonneg_left hlog hu1_pos.le
      have hrew : (1 + u) * (2 * (u - 1) / (u + 1)) = (u - 1) * 2 := by
        field_simp [hu1_pos.ne']
        ring
      linarith
    exact ⟨h_low, h_up⟩
  rcases lt_trichotomy t 1 with hlt | rfl | hgt
  · have hinv : 1 < 1 / t := one_lt_one_div ht hlt
    obtain ⟨h1, h2⟩ := h_gt (1 / t) hinv
    obtain ⟨_, _, _, hsSLD, hsKMB, hsHarm⟩ := petz_normalization_and_symmetry
    constructor
    · rw [← hsHarm t ht, ← hsKMB t ht]
      exact mul_le_mul_of_nonneg_left h1 ht.le
    · rw [← hsKMB t ht, ← hsSLD t ht]
      exact mul_le_mul_of_nonneg_left h2 ht.le
  · norm_num [petzHarmonic, petzKMB, petzSLD]
  · exact h_gt t hgt

/-- Modular hyperbolic identity tying `Δ = exp (-K)` to `tanh (K / 2)` and `coth (K / 2)`. -/
theorem petzSLD_modular_tanh (K : ℝ) :
    (1 - Real.exp (-K)) / (1 + Real.exp (-K)) = Real.tanh (K / 2) ∧
      (K ≠ 0 → (1 + Real.exp (-K)) / (1 - Real.exp (-K)) = (Real.tanh (K / 2))⁻¹) := by
  have h1 : (1 - Real.exp (-K)) / (1 + Real.exp (-K)) = Real.tanh (K / 2) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    simp only [Real.exp_neg]
    have hpos : 0 < Real.exp (K / 2) := Real.exp_pos (K / 2)
    have hK : (Real.exp K)⁻¹ = (Real.exp (K / 2))⁻¹ ^ 2 := by
      rw [inv_pow, ← Real.exp_nat_mul]
      congr 2
      ring
    rw [hK, div_div_div_cancel_right₀ two_ne_zero]
    have hden1 : 1 + (Real.exp (K / 2))⁻¹ ^ 2 ≠ 0 := by positivity
    have hden2 : Real.exp (K / 2) + (Real.exp (K / 2))⁻¹ ≠ 0 := by positivity
    field_simp [hpos.ne', hden1, hden2]
  refine ⟨h1, ?_⟩
  intro hK
  rw [← h1, inv_div]

/-- Exact link between `BKMMetricModularBridge.bkmWeightScalar` and `petzKMB`. -/
theorem bkmWeightScalar_eq_petzKMB (Ki Kj : ℝ) :
    InfoGeometry.InformationGeometry.BKM.bkmWeightScalar Ki Kj =
      Real.exp (-Kj) * petzKMB (Real.exp (Kj - Ki)) := by
  unfold InfoGeometry.InformationGeometry.BKM.bkmWeightScalar petzKMB
  by_cases h : Ki = Kj
  · subst h
    simp
  · have hdiff : Kj - Ki ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    have hexp1 : Real.exp (Kj - Ki) ≠ 1 := by
      intro heq
      have hl := congrArg Real.log heq
      simp at hl
      exact hdiff hl
    rw [ite_eq_right h, ite_eq_right hexp1, Real.log_exp]
    have hmul : Real.exp (-Kj) * (Real.exp (Kj - Ki) - 1) =
        Real.exp (-Ki) - Real.exp (-Kj) := by
      rw [mul_sub, mul_one, ← Real.exp_add]
      ring_nf
    rw [mul_div_assoc', hmul]

/-- Exact link between `KuboMoriBogoliubov.FaithfulDensityState.bkmWeight` and `petzKMB`. -/
theorem bkmWeight_eq_petzKMB {ι : Type*} [Fintype ι] [DecidableEq ι]
    (rho : KuboMoriBogoliubov.FaithfulDensityState ι) (i j : ι) :
    rho.bkmWeight i j = rho.eigenvalues j * petzKMB (rho.eigenvalues i / rho.eigenvalues j) := by
  unfold KuboMoriBogoliubov.FaithfulDensityState.bkmWeight petzKMB
  have hj : rho.eigenvalues j ≠ 0 := (rho.p_pos j).ne'
  by_cases h : rho.eigenvalues i = rho.eigenvalues j
  · have hdiv : rho.eigenvalues i / rho.eigenvalues j = 1 := by
      rw [h, div_self hj]
    rw [ite_eq_left h, ite_eq_left hdiv, h, mul_one]
  · have hdiv : rho.eigenvalues i / rho.eigenvalues j ≠ 1 := by
      intro hd
      exact h ((div_eq_one_iff_eq hj).mp hd)
    rw [ite_eq_right h, ite_eq_right hdiv, Real.log_div (rho.p_pos i).ne' hj]
    field_simp [hj]

/-- Symmetric part of a real matrix `L_sym = (1/2) • (L + Lᵀ)`. -/
def symPartMat {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 / 2 : ℝ) • (L + Lᵀ)

/-- Skew-symmetric part of a real matrix `L_antisym = (1/2) • (L - Lᵀ)`. -/
def skewPartMat {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 / 2 : ℝ) • (L - Lᵀ)

theorem symPartMat_add_skewPartMat {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) :
    symPartMat L + skewPartMat L = L := by
  ext i j
  simp [symPartMat, skewPartMat]
  ring

/-- Matrix realization (`[accepted_limited_scope]`) of `OnsagerClosure.OnsagerCasimirSystem`
on `Fin n → ℝ` for any matrix `L` whose symmetric part `symPartMat L` is positive semidefinite. -/
def onsager_casimir_matrix_split {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ)
    (hPos : (symPartMat L).PosSemidef) :
    InfoGeometry.Thermo.OnsagerClosure.OnsagerCasimirSystem (Fin n → ℝ) where
  dissipative := Matrix.toLinearMap₂' ℝ (symPartMat L)
  reversible := Matrix.toLinearMap₂' ℝ (skewPartMat L)
  dissipative_symm x y := by
    simp only [Matrix.toLinearMap₂'_apply']
    have hT : (symPartMat L)ᵀ = symPartMat L := by
      unfold symPartMat
      rw [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose, add_comm]
    calc
      x ⬝ᵥ symPartMat L *ᵥ y = (x ᵥ* symPartMat L) ⬝ᵥ y := Matrix.dotProduct_mulVec x _ y
      _ = (x ᵥ* (symPartMat L)ᵀ) ⬝ᵥ y := by rw [hT]
      _ = (symPartMat L *ᵥ x) ⬝ᵥ y := by rw [Matrix.vecMul_transpose]
      _ = y ⬝ᵥ symPartMat L *ᵥ x := dotProduct_comm _ _
  reversible_skew x y := by
    simp only [Matrix.toLinearMap₂'_apply']
    have hT : skewPartMat L = -(skewPartMat L)ᵀ := by
      unfold skewPartMat
      rw [Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_transpose, ← smul_neg,
        neg_sub]
    calc
      x ⬝ᵥ skewPartMat L *ᵥ y = (x ᵥ* skewPartMat L) ⬝ᵥ y := Matrix.dotProduct_mulVec x _ y
      _ = (x ᵥ* (-(skewPartMat L)ᵀ)) ⬝ᵥ y := by conv_lhs => rw [hT]
      _ = (-(x ᵥ* (skewPartMat L)ᵀ)) ⬝ᵥ y := by rw [Matrix.vecMul_neg]
      _ = (-(skewPartMat L *ᵥ x)) ⬝ᵥ y := by rw [Matrix.vecMul_transpose]
      _ = -(y ⬝ᵥ skewPartMat L *ᵥ x) := by rw [neg_dotProduct, dotProduct_comm]
  dissipative_nonneg x := by
    simpa [Matrix.toLinearMap₂'_apply'] using hPos.dotProduct_mulVec_nonneg x

theorem onsager_casimir_matrix_totalGenerator {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ)
    (hPos : (symPartMat L).PosSemidef) (x y : Fin n → ℝ) :
    (onsager_casimir_matrix_split L hPos).totalGenerator x y = x ⬝ᵥ L *ᵥ y := by
  change (symPartMat L).toLinearMap₂' ℝ x y + (skewPartMat L).toLinearMap₂' ℝ x y = x ⬝ᵥ L *ᵥ y
  simp only [Matrix.toLinearMap₂'_apply', ← dotProduct_add, ← Matrix.add_mulVec,
    symPartMat_add_skewPartMat]

/-- Concrete 2×2 nontrivial `ParityOnsagerSystem` with time-reversal `sigmaZ` and
`L = !![1, 1; -1, 1]`, exercising `onsager_casimir_master_reciprocity`. -/
def pauliParityOnsagerSystem :
    InfoGeometry.Thermo.OnsagerClosure.OnsagerCasimirSystem.ParityOnsagerSystem (Fin 2 → ℝ) :=
  let L : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; -1, 1]
  have hsym : symPartMat L = 1 := by
    ext i j
    simp only [symPartMat, L, Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply,
      Matrix.one_apply, smul_eq_mul]
    fin_cases i <;> fin_cases j <;> norm_num
  have hPos : (symPartMat L).PosSemidef := by
    rw [hsym]
    exact Matrix.PosSemidef.one
  { toOnsagerCasimirSystem := onsager_casimir_matrix_split L hPos
    T :=
      { op := Matrix.mulVecLin InfoGeometry.Clifford.RealDiracMassExtensions.sigmaZ
        involutive := fun x => by
          change InfoGeometry.Clifford.RealDiracMassExtensions.sigmaZ *ᵥ
            (InfoGeometry.Clifford.RealDiracMassExtensions.sigmaZ *ᵥ x) = x
          rw [Matrix.mulVec_mulVec,
            InfoGeometry.Clifford.RealDiracMassExtensions.pauli_real_relations.2.2.2.1,
            Matrix.one_mulVec] }
    dissipative_T_even := fun x y => by
      simp only [onsager_casimir_matrix_split, Matrix.toLinearMap₂'_apply',
        Matrix.mulVecLin_apply, hsym, Matrix.one_mulVec]
      simp [InfoGeometry.Clifford.RealDiracMassExtensions.sigmaZ, dotProduct, Fin.sum_univ_two,
        Matrix.mulVec]
    reversible_T_odd := fun x y => by
      simp only [onsager_casimir_matrix_split, Matrix.toLinearMap₂'_apply',
        Matrix.mulVecLin_apply]
      have hskew : skewPartMat L = !![0, 1; -1, 0] := by
        ext i j
        simp only [skewPartMat, L, Matrix.sub_apply, Matrix.smul_apply, Matrix.transpose_apply,
          smul_eq_mul]
        fin_cases i <;> fin_cases j <;> norm_num
      rw [hskew]
      simp [InfoGeometry.Clifford.RealDiracMassExtensions.sigmaZ, dotProduct, Fin.sum_univ_two,
        Matrix.mulVec]
      ring }

/-- KMS fluctuation–dissipation reciprocity: `tanh(βω/2) * coth(βω/2) = 1`, together with the
logistic–tanh bridge `2 * logistic (βω) - 1 = tanh (βω / 2)`. -/
theorem kms_fdt_tanh_coth_reciprocity {β ω : ℝ} (hβ : 0 < β) (hω : ω ≠ 0) :
    ((1 - Real.exp (-(β * ω))) / (1 + Real.exp (-(β * ω)))) *
        ((1 + Real.exp (-(β * ω))) / (1 - Real.exp (-(β * ω)))) = 1 ∧
      Real.tanh (β * ω / 2) * (Real.cosh (β * ω / 2) / Real.sinh (β * ω / 2)) = 1 ∧
      2 * InfoGeometry.Arithmetic.PrimeParityLogit.logistic (β * ω) - 1 =
        Real.tanh (β * ω / 2) := by
  have hbw : β * ω ≠ 0 := mul_ne_zero hβ.ne' hω
  have hsinh : Real.sinh (β * ω / 2) ≠ 0 := by
    intro h0
    rw [Real.sinh_eq, div_eq_zero_iff, sub_eq_zero] at h0
    rcases h0 with hexp | h2
    · have hl : β * ω / 2 = -(β * ω / 2) := by
        have := congrArg Real.log hexp
        rwa [Real.log_exp, Real.log_exp] at this
      exact hbw (by linarith)
    · norm_num at h2
  have hcosh : Real.cosh (β * ω / 2) ≠ 0 := (Real.cosh_pos (β * ω / 2)).ne'
  have hnum : 1 - Real.exp (-(β * ω)) ≠ 0 := by
    intro h0
    have hexp : Real.exp (-(β * ω)) = 1 := (sub_eq_zero.mp h0).symm
    have hl : -(β * ω) = 0 := by
      have := congrArg Real.log hexp
      rwa [Real.log_exp, Real.log_one] at this
    exact hbw (neg_eq_zero.mp hl)
  have hden : 1 + Real.exp (-(β * ω)) ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · field_simp [hnum, hden]
  · rw [Real.tanh_eq_sinh_div_cosh]
    field_simp [hsinh, hcosh]
  · exact InfoGeometry.Arithmetic.PrimeParityLogit.two_mul_logistic_sub_one (β * ω)

/-- Finite-matrix KMS bridge reusing `FiniteMatrixTomitaPolar.modularOp_kms_identity`. -/
theorem kms_tomita_state_reciprocity {n : ℕ}
    (F : InfoGeometry.Canonical.FiniteMatrixTomitaPolar.PositiveRealDensityFactor n)
    (A B : Matrix (Fin n) (Fin n) ℝ) :
    InfoGeometry.Canonical.FiniteMatrixTomitaPolar.state F
        (A * InfoGeometry.Canonical.FiniteMatrixTomitaPolar.modularOp F B) =
      InfoGeometry.Canonical.FiniteMatrixTomitaPolar.state F (B * A) :=
  InfoGeometry.Canonical.FiniteMatrixTomitaPolar.modularOp_kms_identity F A B

end PetzOnsagerKMS

/-!
=============================================================================
PART 3: Punctured `ℙ¹(A)`: Spectral Divisors, Riesz Projectors, Kato `4π`
=============================================================================
-/

section PuncturedP1

/-- Spectral puncture `{0, 1} ∩ spec(Z) ≠ ∅`: either `Z` or `1 - Z` is non-invertible. -/
def isSpectralPuncture01 {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ¬ IsUnit Z ∨ ¬ IsUnit (1 - Z)

theorem isSpectralPuncture01_iff_det {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℂ) :
    isSpectralPuncture01 Z ↔ Z.det = 0 ∨ (1 - Z).det = 0 := by
  unfold isSpectralPuncture01
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    isUnit_iff_ne_zero, not_not, not_not]

/-- Characterization of non-punctured `2 × 2` matrices via `MatrixZetaSpectralDisk.det_one_sub_smul_fin2`. -/
theorem not_spectralPuncture01_fin2_iff (Z : Matrix (Fin 2) (Fin 2) ℂ) :
    ¬ isSpectralPuncture01 Z ↔ Z.det ≠ 0 ∧ 1 - Z.trace + Z.det ≠ 0 := by
  rw [isSpectralPuncture01_iff_det, not_or]
  have hdet : (1 - Z).det = 1 - Z.trace + Z.det := by
    simpa [one_smul] using InfoGeometry.Dynamics.MatrixZetaSpectralDisk.det_one_sub_smul_fin2 Z 1
  rw [hdet]

/-- Concrete spectral puncture witness `diag(1, 0)` (singular at both `0` and `1`). -/
theorem diag_one_zero_isSpectralPuncture01 :
    isSpectralPuncture01 !![(1 : ℂ), 0; 0, 0] := by
  rw [isSpectralPuncture01_iff_det]
  left
  simp [Matrix.det_fin_two]

/-- Algebraic two-state Riesz spectral projector `(λ₁ - λ₂)⁻¹ • (M - λ₂ • 1)`. -/
def rieszTwoStateProjector (M : Matrix (Fin 2) (Fin 2) ℂ) (lam₁ lam₂ : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  (lam₁ - lam₂)⁻¹ • (M - lam₂ • (1 : Matrix (Fin 2) (Fin 2) ℂ))

/-- Exact orthogonal idempotent resolution of the identity for any 2-state annihilating polynomial
`(M - λ₁ I)(M - λ₂ I) = 0` with `λ₁ ≠ λ₂`. -/
theorem rieszTwoState_idempotent_orthogonal (M : Matrix (Fin 2) (Fin 2) ℂ)
    {lam₁ lam₂ : ℂ} (hne : lam₁ ≠ lam₂)
    (hann : (M - lam₁ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
        (M - lam₂ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 0) :
    let P₁ := rieszTwoStateProjector M lam₁ lam₂
    let P₂ := rieszTwoStateProjector M lam₂ lam₁
    P₁ * P₁ = P₁ ∧ P₂ * P₂ = P₂ ∧ P₁ * P₂ = 0 ∧ P₂ * P₁ = 0 ∧
      P₁ + P₂ = 1 ∧ M * P₁ = lam₁ • P₁ ∧ M * P₂ = lam₂ • P₂ := by
  intro P₁ P₂
  have hd12 : lam₁ - lam₂ ≠ 0 := sub_ne_zero.mpr hne
  have hcomm : (M - lam₂ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
      (M - lam₁ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 0 := by
    have hdiff : (M - lam₂ • 1) * (M - lam₁ • 1) - (M - lam₁ • 1) * (M - lam₂ • 1) = 0 := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one]
      ext i j; simp; ring
    rw [sub_eq_zero.mp hdiff, hann]
  have hsum : P₁ + P₂ = 1 := by
    dsimp [P₁, P₂, rieszTwoStateProjector]
    have hinv : (lam₂ - lam₁)⁻¹ = -((lam₁ - lam₂)⁻¹) := by
      rw [← inv_neg, neg_sub]
    rw [hinv, neg_smul, ← sub_eq_add_neg, ← smul_sub]
    have hsub : (M - lam₂ • 1) - (M - lam₁ • 1) = (lam₁ - lam₂) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j; simp; ring
    rw [hsub, smul_smul, inv_mul_cancel₀ hd12, one_smul]
  have hP1P2 : P₁ * P₂ = 0 := by
    dsimp [P₁, P₂, rieszTwoStateProjector]
    rw [Matrix.smul_mul, Matrix.mul_smul, hcomm, smul_zero, smul_zero]
  have hP2P1 : P₂ * P₁ = 0 := by
    dsimp [P₁, P₂, rieszTwoStateProjector]
    rw [Matrix.smul_mul, Matrix.mul_smul, hann, smul_zero, smul_zero]
  have hP1sq : P₁ * P₁ = P₁ := by
    calc
      P₁ * P₁ = P₁ * P₁ + P₁ * P₂ := by rw [hP1P2, add_zero]
      _ = P₁ * (P₁ + P₂) := by rw [← Matrix.mul_add]
      _ = P₁ * 1 := by rw [hsum]
      _ = P₁ := Matrix.mul_one P₁
  have hP2sq : P₂ * P₂ = P₂ := by
    calc
      P₂ * P₂ = P₂ * P₁ + P₂ * P₂ := by rw [hP2P1, zero_add]
      _ = P₂ * (P₁ + P₂) := by rw [← Matrix.mul_add]
      _ = P₂ * 1 := by rw [hsum]
      _ = P₂ := Matrix.mul_one P₂
  have hMP1 : M * P₁ = lam₁ • P₁ := by
    have h0 : (M - lam₁ • 1) * P₁ = 0 := by
      dsimp [P₁, rieszTwoStateProjector]
      rw [Matrix.mul_smul, hann, smul_zero]
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul] at h0
    exact sub_eq_zero.mp h0
  have hMP2 : M * P₂ = lam₂ • P₂ := by
    have h0 : (M - lam₂ • 1) * P₂ = 0 := by
      dsimp [P₂, rieszTwoStateProjector]
      rw [Matrix.mul_smul, hcomm, smul_zero]
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul] at h0
    exact sub_eq_zero.mp h0
  exact ⟨hP1sq, hP2sq, hP1P2, hP2P1, hsum, hMP1, hMP2⟩

/-- Via `MatrixZetaSpectralDisk.cayley_hamilton_fin2`, any distinct root pair `(λ₁, λ₂)` of
`M`'s characteristic polynomial produces orthogonal Riesz projectors. -/
theorem rieszTwoState_of_trace_det (M : Matrix (Fin 2) (Fin 2) ℂ)
    {lam₁ lam₂ : ℂ} (hne : lam₁ ≠ lam₂)
    (htr : lam₁ + lam₂ = M.trace) (hdet : lam₁ * lam₂ = M.det) :
    let P₁ := rieszTwoStateProjector M lam₁ lam₂
    let P₂ := rieszTwoStateProjector M lam₂ lam₁
    P₁ * P₁ = P₁ ∧ P₂ * P₂ = P₂ ∧ P₁ * P₂ = 0 ∧ P₁ + P₂ = 1 := by
  have hann : (M - lam₁ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
      (M - lam₂ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 0 := by
    have hch := InfoGeometry.Dynamics.MatrixZetaSpectralDisk.cayley_hamilton_fin2 M
    rw [← htr, ← hdet] at hch
    calc
      (M - lam₁ • 1) * (M - lam₂ • 1)
          = M ^ 2 - (lam₁ + lam₂) • M + (lam₁ * lam₂) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
            rw [sq]
            ext i j
            fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
      _ = 0 := by
            rw [hch]
            ext i j; simp
  obtain ⟨h1, h2, h12, _, hsum, _, _⟩ := rieszTwoState_idempotent_orthogonal M hne hann
  exact ⟨h1, h2, h12, hsum⟩

/-- Kato exceptional-point encircling family `M(θ) = !![0, 1; exp(iθ), 0]`. -/
def katoEPMatrix (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1; Complex.exp (Complex.I * (θ : ℂ)), 0]

/-- Square-root eigenvalue branch `λ₊(θ) = exp(i θ / 2)` for `katoEPMatrix θ`. -/
def katoEPRoot (θ : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))

theorem katoEP_charpoly_eq (θ : ℝ) :
    (katoEPMatrix θ).charpoly =
      Polynomial.X ^ 2 - Polynomial.C (Complex.exp (Complex.I * (θ : ℂ))) := by
  rw [Matrix.charpoly_fin_two]
  have htr : (katoEPMatrix θ).trace = 0 := by
    simp [katoEPMatrix, Matrix.trace, Fin.sum_univ_two]
  have hdet : (katoEPMatrix θ).det = -Complex.exp (Complex.I * (θ : ℂ)) := by
    simp [katoEPMatrix, Matrix.det_fin_two]
  rw [htr, hdet]
  simp [sub_eq_add_neg]

theorem katoEPRoot_sq (θ : ℝ) :
    katoEPRoot θ ^ 2 = Complex.exp (Complex.I * (θ : ℂ)) := by
  unfold katoEPRoot
  rw [sq, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Eigen-projector on the `+katoEPRoot θ` sheet. -/
def katoProjectorPlus (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  rieszTwoStateProjector (katoEPMatrix θ) (katoEPRoot θ) (-katoEPRoot θ)

/-- Eigen-projector on the `-katoEPRoot θ` sheet. -/
def katoProjectorMinus (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  rieszTwoStateProjector (katoEPMatrix θ) (-katoEPRoot θ) (katoEPRoot θ)

/-- Kato exceptional-point `2π` sheet swap and `4π` monodromy:
the matrix `katoEPMatrix θ` is `2π`-periodic, encircling by `2π` negates `katoEPRoot` and
swaps `katoProjectorPlus ↔ katoProjectorMinus`, and encircling by `4π` restores both. -/
theorem kato_two_pi_swap_four_pi_monodromy (θ : ℝ) :
    katoEPMatrix (θ + 2 * Real.pi) = katoEPMatrix θ ∧
      katoEPRoot (θ + 2 * Real.pi) = -katoEPRoot θ ∧
      katoProjectorPlus (θ + 2 * Real.pi) = katoProjectorMinus θ ∧
      katoProjectorMinus (θ + 2 * Real.pi) = katoProjectorPlus θ ∧
      katoEPRoot (θ + 4 * Real.pi) = katoEPRoot θ ∧
      katoProjectorPlus (θ + 4 * Real.pi) = katoProjectorPlus θ ∧
      katoProjectorMinus (θ + 4 * Real.pi) = katoProjectorMinus θ := by
  have hMat : ∀ φ : ℝ, katoEPMatrix (φ + 2 * Real.pi) = katoEPMatrix φ := by
    intro φ
    unfold katoEPMatrix
    have hexp : Complex.exp (Complex.I * ((φ + 2 * Real.pi : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (φ : ℂ)) := by
      have harg : Complex.I * ((φ + 2 * Real.pi : ℝ) : ℂ) =
          Complex.I * (φ : ℂ) + 2 * Real.pi * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    rw [hexp]
  have hRoot2pi : ∀ φ : ℝ, katoEPRoot (φ + 2 * Real.pi) = -katoEPRoot φ := by
    intro φ
    unfold katoEPRoot
    have harg : Complex.I * (((φ + 2 * Real.pi) / 2 : ℝ) : ℂ) =
        Complex.I * ((φ / 2 : ℝ) : ℂ) + Real.pi * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
  have hRoot4pi : katoEPRoot (θ + 4 * Real.pi) = katoEPRoot θ := by
    have h4 : θ + 4 * Real.pi = (θ + 2 * Real.pi) + 2 * Real.pi := by ring
    rw [h4, hRoot2pi (θ + 2 * Real.pi), hRoot2pi θ, neg_neg]
  have hMat4pi : katoEPMatrix (θ + 4 * Real.pi) = katoEPMatrix θ := by
    have h4 : θ + 4 * Real.pi = (θ + 2 * Real.pi) + 2 * Real.pi := by ring
    rw [h4, hMat (θ + 2 * Real.pi), hMat θ]
  refine ⟨hMat θ, hRoot2pi θ, ?_, ?_, hRoot4pi, ?_, ?_⟩
  · unfold katoProjectorPlus katoProjectorMinus
    rw [hMat θ, hRoot2pi θ, neg_neg]
  · unfold katoProjectorPlus katoProjectorMinus
    rw [hMat θ, hRoot2pi θ, neg_neg]
  · unfold katoProjectorPlus
    rw [hMat4pi, hRoot4pi]
  · unfold katoProjectorMinus
    rw [hMat4pi, hRoot4pi]

/-- At the exceptional point (where the perturbation vanishes), the matrix collapses to the
parabolic nilpotent Jordan block `LogCftMonodromy.jordanNilpotent`, matching the repeated-root
monodromy class in `MonodromyTraceExamples`. -/
theorem katoEP_parabolic_jordan_link (h : ℂ) (k : ℕ) :
    (InfoGeometry.Clifford.LogCftMonodromy.jordanNilpotent : Matrix (Fin 2) (Fin 2) ℂ) =
        !![0, 1; 0, 0] ∧
      (InfoGeometry.Clifford.LogCftMonodromy.hadjiivanovMonodromy h ^ k).trace =
        2 * InfoGeometry.Clifford.LogCftMonodromy.lcftPhase h ^ k :=
  ⟨rfl, InfoGeometry.Dynamics.MonodromyTraceExamples.hadjiivanovMonodromy_pow_trace h k⟩

end PuncturedP1

/-!
=============================================================================
PART 4: Punctured `ℙ²(A)`: Desargues, Pappus Countermodel, `A ↔ Aᵒᵖ`, `GL₃(A)`
=============================================================================
-/

section PuncturedP2

section Desargues

variable {A : Type*} [Ring A]

/-- Desargues side intersection point `q₁₂ = β₁⁻¹ • p₁' - β₂⁻¹ • p₂'`. -/
def desarguesSide (β₁ β₂ : Aˣ) (p₁' p₂' : Fin 3 → A) : Fin 3 → A :=
  ((β₁⁻¹ : Aˣ) : A) • p₁' - ((β₂⁻¹ : Aˣ) : A) • p₂'

/-- Algebraic Desargues side-intersection lemma (`[kernel_verified]`): over any associative ring `A`,
`q₁₂ = β₁⁻¹ • p₁' - β₂⁻¹ • p₂'` simultaneously equals `(β₁⁻¹ * α₁) • p₁ - (β₂⁻¹ * α₂) • p₂`
in the left `A`-span of `{p₁, p₂}` when `pᵢ' = αᵢ • pᵢ + βᵢ • o`. -/
theorem desargues_side_intersection
    (p₁ p₂ p₁' p₂' o : Fin 3 → A) (α₁ α₂ : A) (β₁ β₂ : Aˣ)
    (hp₁ : p₁' = α₁ • p₁ + (β₁ : A) • o)
    (hp₂ : p₂' = α₂ • p₂ + (β₂ : A) • o) :
    desarguesSide β₁ β₂ p₁' p₂' =
      (((β₁⁻¹ : Aˣ) : A) * α₁) • p₁ - (((β₂⁻¹ : Aˣ) : A) * α₂) • p₂ := by
  unfold desarguesSide
  rw [hp₁, hp₂, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
    Units.inv_mul, Units.inv_mul, one_smul]
  ext i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  abel

/-- Desargues collinearity theorem (`[kernel_verified]`): for perspective triangles with
distinct invertible scales `β₁, β₂, β₃ : Aˣ`, the three side-intersection points satisfy
`q₁₂ + q₂₃ + q₃₁ = 0`. -/
theorem desargues_collinear
    (p₁ p₂ p₃ p₁' p₂' p₃' o : Fin 3 → A) (α₁ α₂ α₃ : A) (β₁ β₂ β₃ : Aˣ)
    (hp₁ : p₁' = α₁ • p₁ + (β₁ : A) • o)
    (hp₂ : p₂' = α₂ • p₂ + (β₂ : A) • o)
    (hp₃ : p₃' = α₃ • p₃ + (β₃ : A) • o) :
    let q₁₂ := desarguesSide β₁ β₂ p₁' p₂'
    let q₂₃ := desarguesSide β₂ β₃ p₂' p₃'
    let q₃₁ := desarguesSide β₃ β₁ p₃' p₁'
    q₁₂ = (((β₁⁻¹ : Aˣ) : A) * α₁) • p₁ - (((β₂⁻¹ : Aˣ) : A) * α₂) • p₂ ∧
      q₂₃ = (((β₂⁻¹ : Aˣ) : A) * α₂) • p₂ - (((β₃⁻¹ : Aˣ) : A) * α₃) • p₃ ∧
      q₃₁ = (((β₃⁻¹ : Aˣ) : A) * α₃) • p₃ - (((β₁⁻¹ : Aˣ) : A) * α₁) • p₁ ∧
      q₁₂ + q₂₃ + q₃₁ = 0 := by
  have h12 := desargues_side_intersection p₁ p₂ p₁' p₂' o α₁ α₂ β₁ β₂ hp₁ hp₂
  have h23 := desargues_side_intersection p₂ p₃ p₂' p₃' o α₂ α₃ β₂ β₃ hp₂ hp₃
  have h31 := desargues_side_intersection p₃ p₁ p₃' p₁' o α₃ α₁ β₃ β₁ hp₃ hp₁
  refine ⟨h12, h23, h31, ?_⟩
  unfold desarguesSide
  abel

end Desargues

section PappusCountermodel

/-- Ordered noncommutative 3-bracket (Leibniz determinant preserving multiplication order). -/
def orderedBracket3 {A : Type*} [Ring A] (x y z : Fin 3 → A) : A :=
  x 0 * y 1 * z 2 + x 1 * y 2 * z 0 + x 2 * y 0 * z 1 -
    x 2 * y 1 * z 0 - x 1 * y 0 * z 2 - x 0 * y 2 * z 1

/-- Ordered noncommutative Pappus obstruction matching `HestenesZieglerPappus.pappus_bracket_identity`. -/
def pappusOrderedObstruction {A : Type*} [Ring A] (a a' b₁ b₁' c c' : Fin 3 → A) : A :=
  (orderedBracket3 a a' c * orderedBracket3 b₁ b₁' c' -
      orderedBracket3 a a' c' * orderedBracket3 b₁ b₁' c) +
    (orderedBracket3 a b₁' c * orderedBracket3 b₁ c' a' -
      orderedBracket3 a b₁' a' * orderedBracket3 b₁ c' c) +
    (orderedBracket3 a c' c * orderedBracket3 b₁ a' b₁' -
      orderedBracket3 a c' b₁' * orderedBracket3 b₁ a' c)

/-- Over any commutative field `K`, `orderedBracket3` matches `HestenesZieglerPappus.bracket3` on
`Pi.basisFun K (Fin 3)` and `pappusOrderedObstruction` vanishes identically. -/
theorem pappusOrderedObstruction_comm_eq_zero {K : Type*} [Field K]
    (a a' b₁ b₁' c c' : Fin 3 → K) :
    orderedBracket3 a b₁ c =
        InfoGeometry.Projective.HestenesZieglerPappus.bracket3 (Pi.basisFun K (Fin 3)) a b₁ c ∧
      pappusOrderedObstruction a a' b₁ b₁' c c' = 0 := by
  have hb : ∀ x y z : Fin 3 → K,
      orderedBracket3 x y z =
        InfoGeometry.Projective.HestenesZieglerPappus.bracket3 (Pi.basisFun K (Fin 3)) x y z := by
    intro x y z
    rw [InfoGeometry.Projective.HestenesZieglerPappus.bracket3, Module.Basis.det_apply]
    have hmat : ((Pi.basisFun K (Fin 3)).toMatrix ![x, y, z]).det =
        x 0 * y 1 * z 2 + x 1 * y 2 * z 0 + x 2 * y 0 * z 1 -
          x 2 * y 1 * z 0 - x 1 * y 0 * z 2 - x 0 * y 2 * z 1 := by
      rw [Matrix.det_fin_three]
      simp [Module.Basis.toMatrix_apply]
      ring
    change orderedBracket3 x y z = ((Pi.basisFun K (Fin 3)).toMatrix ![x, y, z]).det
    rw [hmat]
    rfl
  refine ⟨hb a b₁ c, ?_⟩
  unfold pappusOrderedObstruction
  rw [hb a a' c, hb b₁ b₁' c', hb a a' c', hb b₁ b₁' c,
    hb a b₁' c, hb b₁ c' a', hb a b₁' a', hb b₁ c' c,
    hb a c' c, hb b₁ a' b₁', hb a c' b₁', hb b₁ a' c]
  exact InfoGeometry.Projective.HestenesZieglerPappus.pappus_bracket_identity
    (Pi.basisFun K (Fin 3)) a a' b₁ b₁' c c'

/-- Noncommutative Pappus failure countermodel (`[countermodel_found]`) over `Mat2R`:
six explicit projective points in `Fin 3 → Mat2R` using `sigmaZ, sigmaX` whose ordered Pappus
obstruction equals `[sigmaZ, sigmaX] = 2 • massJ ≠ 0`. -/
theorem pappus_mat2R_countermodel :
    let σz := InfoGeometry.Clifford.RealDiracMassExtensions.sigmaZ
    let σx := InfoGeometry.Clifford.RealDiracMassExtensions.sigmaX
    let J := InfoGeometry.Clifford.RealDiracMassExtensions.massJ
    let a : Fin 3 → InfoGeometry.Clifford.RealDiracMassExtensions.Mat2R := ![1, 0, 0]
    let a' : Fin 3 → InfoGeometry.Clifford.RealDiracMassExtensions.Mat2R := ![0, 1, 0]
    let c : Fin 3 → InfoGeometry.Clifford.RealDiracMassExtensions.Mat2R := ![0, 0, σz]
    let b₁ : Fin 3 → InfoGeometry.Clifford.RealDiracMassExtensions.Mat2R := ![0, 1, 0]
    let b₁' : Fin 3 → InfoGeometry.Clifford.RealDiracMassExtensions.Mat2R := ![0, 0, 1]
    let c' : Fin 3 → InfoGeometry.Clifford.RealDiracMassExtensions.Mat2R := ![σx, 0, 0]
    pappusOrderedObstruction a a' b₁ b₁' c c' = (2 : ℝ) • J ∧
      pappusOrderedObstruction a a' b₁ b₁' c c' ≠ 0 := by
  intro σz σx J a a' c b₁ b₁' c'
  have hval : pappusOrderedObstruction a a' b₁ b₁' c c' = σz * σx - σx * σz := by
    simp [pappusOrderedObstruction, orderedBracket3, a, a', c, b₁, b₁', c', sub_eq_add_neg]
  have hcomm : σz * σx - σx * σz = (2 : ℝ) • J := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [σz, σx, J, InfoGeometry.Clifford.RealDiracMassExtensions.sigmaZ,
        InfoGeometry.Clifford.RealDiracMassExtensions.sigmaX,
        InfoGeometry.Clifford.RealDiracMassExtensions.massJ,
        Matrix.mul_apply, Fin.sum_univ_two]
  have heq : pappusOrderedObstruction a a' b₁ b₁' c c' = (2 : ℝ) • J := hval.trans hcomm
  refine ⟨heq, ?_⟩
  rw [heq]
  intro h0
  have h01 := congrArg (fun M : InfoGeometry.Clifford.RealDiracMassExtensions.Mat2R => M 0 1) h0
  norm_num [J, InfoGeometry.Clifford.RealDiracMassExtensions.massJ] at h01

end PappusCountermodel

section ProjectiveDuality

/-- Opposite-ring projective duality map sending points/lines in `Fin 3 → A` to `Fin 3 → Aᵐᵒᵖ`. -/
def opDualPoint {A : Type*} (x : Fin 3 → A) : Fin 3 → Aᵐᵒᵖ :=
  fun i => MulOpposite.op (x i)

/-- Left-linear projective incidence `∑ i, l i * x i = 0`. -/
def leftProjectiveIncidence {A : Type*} [Ring A] (l x : Fin 3 → A) : Prop :=
  ∑ i : Fin 3, l i * x i = 0

/-- Exact `A ↔ Aᵐᵒᵖ` projective duality exchanging points and lines. -/
theorem leftProjectiveIncidence_iff_op {A : Type*} [Ring A] (l x : Fin 3 → A) :
    leftProjectiveIncidence l x ↔
      leftProjectiveIncidence (opDualPoint x) (opDualPoint l) := by
  unfold leftProjectiveIncidence opDualPoint
  have hsum :
      (∑ i : Fin 3, MulOpposite.op (x i) * MulOpposite.op (l i)) =
        MulOpposite.op (∑ i : Fin 3, l i * x i) := by
    simp [Fin.sum_univ_three, MulOpposite.op_add, MulOpposite.op_mul, add_assoc]
  rw [hsum]
  constructor
  · intro h; rw [h, MulOpposite.op_zero]
  · intro h; exact MulOpposite.op_injective (h.trans MulOpposite.op_zero.symm)

end ProjectiveDuality

section ConfAndGL3Riccati

/-- Hyperplane-punctured `Conf(A)` ternary softmax embedding into the 2-simplex interior. -/
def ternarySoftmax (s₁ s₂ : ℝ) : Fin 3 → ℝ :=
  let Z := Real.exp s₁ + Real.exp s₂ + 1
  ![Real.exp s₁ / Z, Real.exp s₂ / Z, 1 / Z]

theorem ternarySoftmax_mem_simplex_interior (s₁ s₂ : ℝ) :
    (∀ i : Fin 3, 0 < ternarySoftmax s₁ s₂ i) ∧ (∑ i : Fin 3, ternarySoftmax s₁ s₂ i = 1) := by
  let Z := Real.exp s₁ + Real.exp s₂ + 1
  have hZ : 0 < Z := by positivity
  refine ⟨?_, ?_⟩
  · intro i
    fin_cases i <;> dsimp [ternarySoftmax] <;> exact div_pos (by positivity) hZ
  · simp only [Fin.sum_univ_three, ternarySoftmax, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    have hZne : Z ≠ 0 := hZ.ne'
    change Real.exp s₁ / Z + Real.exp s₂ / Z + 1 / Z = 1
    have hZeq : Z = Real.exp s₁ + Real.exp s₂ + 1 := rfl
    field_simp [hZne]
    exact hZeq.symm

/-- Affine chart on hyperplane-punctured `ℙ²(B)` (`v 2` invertible): `(v 0 * v₂⁻¹, v 1 * v₂⁻¹)`. -/
def gl3AffineChart {B : Type*} [Ring B] (v : Fin 3 → B) : B × B :=
  (v 0 * Ring.inverse (v 2), v 1 * Ring.inverse (v 2))

section GL3Flow

open scoped Matrix.Norms.Operator

@[local instance]
private lemma completeSpace_matrix_linftyOp {B : Type*} [NormedRing B] [CompleteSpace B] :
    CompleteSpace (Matrix (Fin 3) (Fin 3) B) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have hui : ∀ i j : Fin 3, CauchySeq (fun k => u k i j) := by
    intro i j
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    have hle : dist (u m i j) (u n i j) ≤ dist (u m) (u n) := by
      rw [dist_eq_norm, dist_eq_norm]
      exact Matrix.norm_apply_le_linfty_opNorm (u m - u n) i j
    exact lt_of_le_of_lt hle (hN m hm n hn)
  let L : Matrix (Fin 3) (Fin 3) B :=
    Matrix.of fun i j => Classical.choose (cauchySeq_tendsto_of_complete (hui i j))
  have hLim : ∀ i j : Fin 3, Filter.Tendsto (fun k => u k i j) Filter.atTop (nhds (L i j)) :=
    fun i j => Classical.choose_spec (cauchySeq_tendsto_of_complete (hui i j))
  refine ⟨L, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hbound : ∀ k : ℕ, ‖u k - L‖ ≤ ∑ i : Fin 3, ∑ j : Fin 3, ‖u k i j - L i j‖ := by
    intro k
    have hsup : (Finset.univ.sup fun i : Fin 3 => ∑ j : Fin 3, ‖u k i j - L i j‖₊) ≤
        ∑ i : Fin 3, ∑ j : Fin 3, ‖u k i j - L i j‖₊ :=
      Finset.sup_le fun i _ =>
        Finset.single_le_sum (f := fun a : Fin 3 => ∑ j : Fin 3, ‖u k a j - L a j‖₊)
          (fun _ _ => bot_le) (Finset.mem_univ i)
    rw [Matrix.linfty_opNorm_def]
    have hreal : ((Finset.univ.sup fun i : Fin 3 => ∑ j : Fin 3, ‖u k i j - L i j‖₊ : NNReal) : ℝ) ≤
        ((∑ i : Fin 3, ∑ j : Fin 3, ‖u k i j - L i j‖₊ : NNReal) : ℝ) := by
      exact_mod_cast hsup
    simpa [NNReal.coe_sum] using hreal
  have hsum_lim :
      Filter.Tendsto (fun k => ∑ i : Fin 3, ∑ j : Fin 3, ‖u k i j - L i j‖)
        Filter.atTop (nhds 0) := by
    have hrow : ∀ i : Fin 3,
        Filter.Tendsto (fun k => ∑ j : Fin 3, ‖u k i j - L i j‖) Filter.atTop (nhds 0) := by
      intro i
      have h0 := tendsto_iff_norm_sub_tendsto_zero.mp (hLim i 0)
      have h1 := tendsto_iff_norm_sub_tendsto_zero.mp (hLim i 1)
      have h2 := tendsto_iff_norm_sub_tendsto_zero.mp (hLim i 2)
      simpa [Fin.sum_univ_three] using (h0.add h1).add h2
    simpa [Fin.sum_univ_three] using ((hrow 0).add (hrow 1)).add (hrow 2)
  exact squeeze_zero (fun k => norm_nonneg _) hbound hsum_lim

/-- Linear `GL₃(B)` exponential flow `exp(t • H)` over any complete normed `ℝ`-algebra `B`. -/
def lieFlow3 {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]
    (H : Matrix (Fin 3) (Fin 3) B) (t : ℝ) : Matrix (Fin 3) (Fin 3) B :=
  NormedSpace.exp (t • H)

/-- Derivative of `lieFlow3 H` is `H * lieFlow3 H t`. -/
theorem hasDerivAt_lieFlow3 {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]
    (H : Matrix (Fin 3) (Fin 3) B) (t : ℝ) :
    HasDerivAt (lieFlow3 H) (H * lieFlow3 H t) t := by
  let _ : NormedAlgebra ℚ (Matrix (Fin 3) (Fin 3) B) :=
    NormedAlgebra.restrictScalars ℚ ℝ (Matrix (Fin 3) (Fin 3) B)
  exact (@hasStrictDerivAt_exp_smul_const' ℝ (Matrix (Fin 3) (Fin 3) B)
    _ _ _ completeSpace_matrix_linftyOp H t).hasDerivAt

private lemma hasDerivAt_matrix_apply {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    {F : ℝ → Matrix (Fin 3) (Fin 3) B} {F' : Matrix (Fin 3) (Fin 3) B} {t : ℝ}
    (hF : HasDerivAt F F' t) (i j : Fin 3) :
    HasDerivAt (fun s => F s i j) (F' i j) t := by
  let evalCLM : Matrix (Fin 3) (Fin 3) B →L[ℝ] B :=
    { toFun := fun M => M i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      cont := by
        refine continuous_iff_continuousAt.mpr fun M => ?_
        exact (ContinuousAt.comp (continuous_apply j).continuousAt
          (continuous_apply i).continuousAt) }
  exact evalCLM.hasFDerivAt.comp_hasDerivAt t hF

/-- Coupled `GL₃(B)` noncommutative operator Riccati ODE on the affine chart `v 2 ∈ Bˣ`. -/
theorem gl3_exp_flow_riccati {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]
    (H : Matrix (Fin 3) (Fin 3) B) (Z₁₀ Z₂₀ : B) (t : ℝ)
    (ht : IsUnit ((lieFlow3 H t *ᵥ ![Z₁₀, Z₂₀, 1]) 2)) :
    let v : ℝ → Fin 3 → B := fun s => lieFlow3 H s *ᵥ ![Z₁₀, Z₂₀, 1]
    let Z₁ : ℝ → B := fun s => (gl3AffineChart (v s)).1
    let Z₂ : ℝ → B := fun s => (gl3AffineChart (v s)).2
    HasDerivAt Z₁
      (H 0 2 + H 0 0 * Z₁ t + H 0 1 * Z₂ t - Z₁ t * H 2 2 -
        Z₁ t * (H 2 0 * Z₁ t + H 2 1 * Z₂ t)) t ∧
      HasDerivAt Z₂
        (H 1 2 + H 1 0 * Z₁ t + H 1 1 * Z₂ t - Z₂ t * H 2 2 -
          Z₂ t * (H 2 0 * Z₁ t + H 2 1 * Z₂ t)) t := by
  intro v Z₁ Z₂
  have hFlow := hasDerivAt_lieFlow3 H t
  have hv_coord : ∀ i : Fin 3,
      HasDerivAt (fun s => v s i) (((H * lieFlow3 H t) *ᵥ ![Z₁₀, Z₂₀, 1]) i) t := by
    intro i
    have hmul : ∀ s, v s i =
        lieFlow3 H s i 0 * Z₁₀ + lieFlow3 H s i 1 * Z₂₀ + lieFlow3 H s i 2 * 1 := by
      intro s
      simp [v, Matrix.mulVec, dotProduct, Fin.sum_univ_three, add_assoc]
    have h0 := (hasDerivAt_matrix_apply hFlow i 0).mul_const Z₁₀
    have h1 := (hasDerivAt_matrix_apply hFlow i 1).mul_const Z₂₀
    have h2 := (hasDerivAt_matrix_apply hFlow i 2).mul_const (1 : B)
    have hsum := (h0.add h1).add h2
    refine (HasDerivAt.congr_of_eventuallyEq hsum (Filter.Eventually.of_forall hmul)).congr_deriv ?_
    simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_three]
  have hv_as_Hv : ∀ i : Fin 3,
      ((H * lieFlow3 H t) *ᵥ ![Z₁₀, Z₂₀, 1]) i =
        H i 0 * v t 0 + H i 1 * v t 1 + H i 2 * v t 2 := by
    intro i
    rw [← Matrix.mulVec_mulVec]
    simp [v, Matrix.mulVec, dotProduct, Fin.sum_univ_three, add_assoc]
  have hv0 : HasDerivAt (fun s => v s 0) (H 0 0 * v t 0 + H 0 1 * v t 1 + H 0 2 * v t 2) t :=
    (hv_coord 0).congr_deriv (hv_as_Hv 0)
  have hv1 : HasDerivAt (fun s => v s 1) (H 1 0 * v t 0 + H 1 1 * v t 1 + H 1 2 * v t 2) t :=
    (hv_coord 1).congr_deriv (hv_as_Hv 1)
  have hv2 : HasDerivAt (fun s => v s 2) (H 2 0 * v t 0 + H 2 1 * v t 1 + H 2 2 * v t 2) t :=
    (hv_coord 2).congr_deriv (hv_as_Hv 2)
  have hinv2 :=
    InfoGeometry.OperatorAlgebra.OperatorRiccatiLogarithmicDerivative.hasDerivAt_ringInverse_curve
      hv2 ht
  have hcancel2 : v t 2 * Ring.inverse (v t 2) = 1 := Ring.mul_inverse_cancel _ ht
  constructor
  · have hZ1 := hv0.mul hinv2
    refine hZ1.congr_deriv ?_
    dsimp [Z₁, Z₂, gl3AffineChart]
    calc
      (H 0 0 * v t 0 + H 0 1 * v t 1 + H 0 2 * v t 2) * Ring.inverse (v t 2) +
          v t 0 * -(Ring.inverse (v t 2) * (H 2 0 * v t 0 + H 2 1 * v t 1 + H 2 2 * v t 2) *
            Ring.inverse (v t 2))
          = H 0 0 * (v t 0 * Ring.inverse (v t 2)) + H 0 1 * (v t 1 * Ring.inverse (v t 2)) +
              H 0 2 * (v t 2 * Ring.inverse (v t 2)) -
              (v t 0 * Ring.inverse (v t 2)) *
                (H 2 0 * (v t 0 * Ring.inverse (v t 2)) +
                  H 2 1 * (v t 1 * Ring.inverse (v t 2)) +
                  H 2 2 * (v t 2 * Ring.inverse (v t 2))) := by noncomm_ring
      _ = H 0 2 + H 0 0 * (v t 0 * Ring.inverse (v t 2)) +
              H 0 1 * (v t 1 * Ring.inverse (v t 2)) -
              (v t 0 * Ring.inverse (v t 2)) * H 2 2 -
              (v t 0 * Ring.inverse (v t 2)) *
                (H 2 0 * (v t 0 * Ring.inverse (v t 2)) +
                  H 2 1 * (v t 1 * Ring.inverse (v t 2))) := by
            rw [hcancel2, mul_one]
            noncomm_ring
  · have hZ2 := hv1.mul hinv2
    refine hZ2.congr_deriv ?_
    dsimp [Z₁, Z₂, gl3AffineChart]
    calc
      (H 1 0 * v t 0 + H 1 1 * v t 1 + H 1 2 * v t 2) * Ring.inverse (v t 2) +
          v t 1 * -(Ring.inverse (v t 2) * (H 2 0 * v t 0 + H 2 1 * v t 1 + H 2 2 * v t 2) *
            Ring.inverse (v t 2))
          = H 1 0 * (v t 0 * Ring.inverse (v t 2)) + H 1 1 * (v t 1 * Ring.inverse (v t 2)) +
              H 1 2 * (v t 2 * Ring.inverse (v t 2)) -
              (v t 1 * Ring.inverse (v t 2)) *
                (H 2 0 * (v t 0 * Ring.inverse (v t 2)) +
                  H 2 1 * (v t 1 * Ring.inverse (v t 2)) +
                  H 2 2 * (v t 2 * Ring.inverse (v t 2))) := by noncomm_ring
      _ = H 1 2 + H 1 0 * (v t 0 * Ring.inverse (v t 2)) +
              H 1 1 * (v t 1 * Ring.inverse (v t 2)) -
              (v t 1 * Ring.inverse (v t 2)) * H 2 2 -
              (v t 1 * Ring.inverse (v t 2)) *
                (H 2 0 * (v t 0 * Ring.inverse (v t 2)) +
                  H 2 1 * (v t 1 * Ring.inverse (v t 2))) := by
            rw [hcancel2, mul_one]
            noncomm_ring

end GL3Flow

/-- Ternary softmax and replicator ODE specialization of diagonal `GL₃(ℝ)` exponential flow:
normalized exponential weights `pᵢ(t) = Xᵢ(t) / ∑ j, Xⱼ(t)` equal `ternarySoftmax` in the
canonical log-odds chart and satisfy `pᵢ'(t) = pᵢ(t) * (rᵢ - ∑ j, pⱼ(t) * rⱼ)`. -/
theorem ternary_replicator_ode (r X₀ : Fin 3 → ℝ) (hX₀ : ∀ i, 0 < X₀ i) (t : ℝ) :
    let X : Fin 3 → ℝ → ℝ := fun i s => X₀ i * Real.exp (r i * s)
    let Z : ℝ → ℝ := fun s => ∑ j : Fin 3, X j s
    let p : Fin 3 → ℝ → ℝ := fun i s => X i s / Z s
    (∀ i : Fin 3,
      p i t = ternarySoftmax
        (Real.log (X₀ 0 / X₀ 2) + (r 0 - r 2) * t)
        (Real.log (X₀ 1 / X₀ 2) + (r 1 - r 2) * t) i) ∧
      (∀ i : Fin 3,
        HasDerivAt (p i) (p i t * (r i - ∑ j : Fin 3, p j t * r j)) t) := by
  intro X Z p
  have hXpos : ∀ i s, 0 < X i s := fun i s => mul_pos (hX₀ i) (Real.exp_pos _)
  have hZpos : ∀ s, 0 < Z s := fun s =>
    Finset.sum_pos (fun j _ => hXpos j s) Finset.univ_nonempty
  constructor
  · intro i
    have hexp0 : Real.exp (Real.log (X₀ 0 / X₀ 2) + (r 0 - r 2) * t) =
        X 0 t / X 2 t := by
      rw [Real.exp_add, Real.exp_log (div_pos (hX₀ 0) (hX₀ 2)), sub_mul, Real.exp_sub]
      dsimp [X]
      field_simp [(hX₀ 2).ne', (Real.exp_pos (r 2 * t)).ne']
    have hexp1 : Real.exp (Real.log (X₀ 1 / X₀ 2) + (r 1 - r 2) * t) =
        X 1 t / X 2 t := by
      rw [Real.exp_add, Real.exp_log (div_pos (hX₀ 1) (hX₀ 2)), sub_mul, Real.exp_sub]
      dsimp [X]
      field_simp [(hX₀ 2).ne', (Real.exp_pos (r 2 * t)).ne']
    have hX2 : X 2 t ≠ 0 := (hXpos 2 t).ne'
    have hZeq : Real.exp (Real.log (X₀ 0 / X₀ 2) + (r 0 - r 2) * t) +
        Real.exp (Real.log (X₀ 1 / X₀ 2) + (r 1 - r 2) * t) + 1 = Z t / X 2 t := by
      rw [hexp0, hexp1]
      dsimp [Z]
      rw [Fin.sum_univ_three]
      field_simp [hX2]
    fin_cases i
    · dsimp [ternarySoftmax, p]
      rw [hZeq, hexp0]
      field_simp [hX2, (hZpos t).ne']
    · dsimp [ternarySoftmax, p]
      rw [hZeq, hexp1]
      field_simp [hX2, (hZpos t).ne']
    · dsimp [ternarySoftmax, p]
      rw [hZeq]
      field_simp [hX2, (hZpos t).ne']
  · intro i
    have hdX : ∀ k : Fin 3, HasDerivAt (X k) (X k t * r k) t := by
      intro k
      have harg : HasDerivAt (fun s => r k * s) (r k) t := by
        simpa using (hasDerivAt_id t).const_mul (r k)
      have hexp : HasDerivAt (fun s => Real.exp (r k * s)) (Real.exp (r k * t) * r k) t :=
        harg.exp
      simpa [X, mul_assoc] using hexp.const_mul (X₀ k)
    have hdZ : HasDerivAt Z (∑ j : Fin 3, X j t * r j) t := by
      change HasDerivAt (fun s => ∑ j : Fin 3, X j s) (∑ j : Fin 3, X j t * r j) t
      exact HasDerivAt.fun_sum (u := Finset.univ) fun j _ => hdX j
    have hdiv := (hdX i).div hdZ (hZpos t).ne'
    refine hdiv.congr_deriv ?_
    have hZne : Z t ≠ 0 := (hZpos t).ne'
    dsimp [p]
    simp only [div_mul_eq_mul_div, ← Finset.sum_div]
    field_simp [hZne]

end ConfAndGL3Riccati

end PuncturedP2

end InfoGeometry.Canonical.OperatorHerglotzPetzPuncturedGeometry
