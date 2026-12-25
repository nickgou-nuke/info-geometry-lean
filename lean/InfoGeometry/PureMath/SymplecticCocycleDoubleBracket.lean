/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Algebraic.OperatorModularForms
import InfoGeometry.Algebraic.FiniteAbelianFourierTransform
import InfoGeometry.Algebraic.FiniteWeilRepresentation
import InfoGeometry.QuantumGeometry.HacklBianchiKahlerGaussianBridge
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing

/-!
# Noncommutative `Sp₂(A)` Cocycles, Double-Bracket Flows, and Finite Weil Operators

Pure-mathematics formalization for Archetype 5, reusing and extending:
* `InfoGeometry.Algebraic.OperatorModularForms` (`Sp2`, `automorphyCocycle_mul`,
  `mobius_mul`, `slashAction_mul`, `opKernel_mobius_eq`, `cayley_one_sub_star_mul_eq`),
* `InfoGeometry.Algebraic.FiniteAbelianFourierTransform` and `FiniteWeilRepresentation`,
* `InfoGeometry.QuantumGeometry.HacklBianchiKahlerGaussianBridge.brockett_double_comm_trace`.

Main results:
1. **Cartan-orthogonal double-bracket matrix field** `doubleBracketField H γ ρ` on
   `Matrix (Fin n) (Fin n) ℂ`: Hermiticity tangency, zero trace, Hilbert–Schmidt / Killing
   orthogonality between the skew commutator and double-bracket gradient parts, exact quadratic
   invariant `Tr(ρ²)` conservation along `HasDerivAt` curves, monotone `Tr(H ρ)` dissipation,
   and unitary equivariance.
2. **Noncommutative `Sp₂(A)` embeddings**: unitary diagonal homomorphism `unitaryToSp2Hom`,
   parabolic unipotent shear homomorphism `parabolicShearHom`, Möbius action evaluations,
   and inversion non-commutativity in `Sp₂(A)`.
3. **Finite Weil / DFT operator algebra**: `LinearMap` realization of `weilS`, `weilT`, `weilC`
   over any `QuadraticModule G`, concrete unitary `2 × 2` matrix realization on `ZMod 2 → ℂ`,
   and explicit T16 non-commutativity witness on `Matrix (Fin 2) (Fin 2) ℂ`.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.PureMath.SymplecticCocycleDoubleBracket

open scoped BigOperators Matrix Matrix.Norms.L2Operator
open InfoGeometry.Algebraic.OperatorModularForms
open InfoGeometry.Algebraic.FiniteAbelianFourier
open InfoGeometry.Algebraic.FiniteWeilRepresentation
open InfoGeometry.QuantumGeometry.HacklBianchiKahlerGaussianBridge

section DoubleBracketFlow

variable {n : ℕ}

/-- Skew commutator component `-(i • [H, ρ])` of the double-bracket vector field. -/
def doubleBracketSkewPart (H ρ : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  -(Complex.I • (H * ρ - ρ * H))

/-- Gradient double-bracket component `-(γ • [ρ, [ρ, H]])` of the vector field. -/
def doubleBracketGradPart (H : Matrix (Fin n) (Fin n) ℂ) (γ : ℝ)
    (ρ : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  -((γ : ℂ) • (ρ * (ρ * H - H * ρ) - (ρ * H - H * ρ) * ρ))

/-- Combined Cartan-orthogonal double-bracket vector field
`F_{H,γ}(ρ) = -i(Hρ - ρH) - γ(ρ(ρH - Hρ) - (ρH - Hρ)ρ)`. -/
def doubleBracketField (H : Matrix (Fin n) (Fin n) ℂ) (γ : ℝ)
    (ρ : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  doubleBracketSkewPart H ρ + doubleBracketGradPart H γ ρ

theorem double_bracket_field_eq (H : Matrix (Fin n) (Fin n) ℂ) (γ : ℝ)
    (ρ : Matrix (Fin n) (Fin n) ℂ) :
    doubleBracketField H γ ρ =
      -(Complex.I • (H * ρ - ρ * H)) -
        (γ : ℂ) • (ρ * (ρ * H - H * ρ) - (ρ * H - H * ρ) * ρ) := by
  unfold doubleBracketField doubleBracketSkewPart doubleBracketGradPart
  rw [← sub_eq_add_neg]

theorem double_bracket_skew_part_is_hermitian {H ρ : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHermitian) (hρ : ρ.IsHermitian) :
    (doubleBracketSkewPart H ρ).IsHermitian := by
  change (doubleBracketSkewPart H ρ)ᴴ = doubleBracketSkewPart H ρ
  unfold doubleBracketSkewPart
  rw [Matrix.conjTranspose_neg, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hH.eq, hρ.eq]
  have hstarI : star Complex.I = -Complex.I := by simp
  rw [hstarI, neg_smul, neg_neg, ← smul_neg, neg_sub]

theorem double_bracket_grad_part_is_hermitian {H ρ : Matrix (Fin n) (Fin n) ℂ}
    (γ : ℝ) (hH : H.IsHermitian) (hρ : ρ.IsHermitian) :
    (doubleBracketGradPart H γ ρ).IsHermitian := by
  change (doubleBracketGradPart H γ ρ)ᴴ = doubleBracketGradPart H γ ρ
  unfold doubleBracketGradPart
  rw [Matrix.conjTranspose_neg, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hH.eq, hρ.eq]
  have hstarG : star (γ : ℂ) = (γ : ℂ) := Complex.conj_ofReal γ
  rw [hstarG]
  congr 2
  noncomm_ring

/-- Hermiticity tangency: if `H` and `ρ` are Hermitian, then `F_{H,γ}(ρ)` is Hermitian. -/
theorem double_bracket_field_is_hermitian {H ρ : Matrix (Fin n) (Fin n) ℂ}
    (γ : ℝ) (hH : H.IsHermitian) (hρ : ρ.IsHermitian) :
    (doubleBracketField H γ ρ).IsHermitian := by
  unfold doubleBracketField
  exact (double_bracket_skew_part_is_hermitian hH hρ).add (double_bracket_grad_part_is_hermitian γ hH hρ)

/-- Trace invariance: `Tr(F_{H,γ}(ρ)) = 0` unconditionally. -/
theorem trace_double_bracket_field_eq_zero (H : Matrix (Fin n) (Fin n) ℂ) (γ : ℝ)
    (ρ : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.trace (doubleBracketField H γ ρ) = 0 := by
  unfold doubleBracketField doubleBracketSkewPart doubleBracketGradPart
  rw [Matrix.trace_add, Matrix.trace_neg, Matrix.trace_neg, Matrix.trace_smul,
    Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_sub,
    Matrix.trace_mul_comm H ρ, Matrix.trace_mul_comm ρ (ρ * H - H * ρ),
    sub_self, sub_self, smul_zero, smul_zero, neg_zero, add_zero]

/-- Hilbert–Schmidt / Killing Cartan orthogonality: the skew commutator part and the
double-bracket gradient part are orthogonal under the Frobenius trace inner product. -/
theorem double_bracket_cartan_orthogonal {H ρ : Matrix (Fin n) (Fin n) ℂ}
    (γ : ℝ) (hH : H.IsHermitian) (hρ : ρ.IsHermitian) :
    Matrix.trace ((doubleBracketSkewPart H ρ)ᴴ * doubleBracketGradPart H γ ρ) = 0 := by
  rw [(double_bracket_skew_part_is_hermitian hH hρ).eq]
  unfold doubleBracketSkewPart doubleBracketGradPart
  set C : Matrix (Fin n) (Fin n) ℂ := ρ * H - H * ρ
  have hSkew : -(Complex.I • (H * ρ - ρ * H)) = Complex.I • C := by
    dsimp [C]
    rw [← smul_neg, neg_sub]
  rw [hSkew, Matrix.mul_neg, Matrix.trace_neg,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul]
  have hC : Matrix.trace (C * (ρ * C - C * ρ)) = 0 := by
    rw [mul_sub, Matrix.trace_sub, Matrix.trace_mul_comm C (ρ * C)]
    calc
      Matrix.trace ((ρ * C) * C) - Matrix.trace (C * (C * ρ))
          = Matrix.trace ((ρ * C) * C) - Matrix.trace ((C * C) * ρ) := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((ρ * C) * C) - Matrix.trace (ρ * (C * C)) := by
            rw [Matrix.trace_mul_comm (C * C) ρ]
      _ = 0 := by simp [Matrix.mul_assoc]
  rw [hC, smul_zero, smul_zero, neg_zero]

/-- Algebraic quadratic Casimir identity: `Tr(ρ * F_{H,γ}(ρ)) = 0` unconditionally. -/
theorem trace_mul_double_bracket_field_eq_zero (H : Matrix (Fin n) (Fin n) ℂ) (γ : ℝ)
    (ρ : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.trace (ρ * doubleBracketField H γ ρ) = 0 := by
  unfold doubleBracketField doubleBracketSkewPart doubleBracketGradPart
  set C : Matrix (Fin n) (Fin n) ℂ := ρ * H - H * ρ
  have h1 : Matrix.trace (ρ * (H * ρ - ρ * H)) = 0 := by
    rw [mul_sub, Matrix.trace_sub]
    calc
      Matrix.trace (ρ * (H * ρ)) - Matrix.trace (ρ * (ρ * H))
          = Matrix.trace ((ρ * H) * ρ) - Matrix.trace (ρ * (ρ * H)) := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.trace (ρ * (ρ * H)) - Matrix.trace (ρ * (ρ * H)) := by
            rw [Matrix.trace_mul_comm (ρ * H) ρ]
      _ = 0 := sub_self _
  have h2 : Matrix.trace (ρ * (ρ * C - C * ρ)) = 0 := by
    rw [mul_sub, Matrix.trace_sub]
    calc
      Matrix.trace (ρ * (ρ * C)) - Matrix.trace (ρ * (C * ρ))
          = Matrix.trace (ρ * (ρ * C)) - Matrix.trace ((ρ * C) * ρ) := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.trace (ρ * (ρ * C)) - Matrix.trace (ρ * (ρ * C)) := by
            rw [Matrix.trace_mul_comm (ρ * C) ρ]
      _ = 0 := sub_self _
  rw [mul_add, Matrix.trace_add, Matrix.mul_neg, Matrix.trace_neg,
    Matrix.mul_neg, Matrix.trace_neg, Matrix.mul_smul, Matrix.trace_smul,
    Matrix.mul_smul, Matrix.trace_smul, h1, h2, smul_zero, smul_zero, neg_zero, add_zero]

/-- Quadratic Casimir conservation along any differentiable curve solving
`ρ'(t) = F_{H,γ}(ρ(t))`: `(d/dt) Tr(ρ(t)²) = 0`. -/
theorem has_deriv_at_trace_sq_double_bracket (H : Matrix (Fin n) (Fin n) ℂ) (γ : ℝ)
    (ρ : ℝ → Matrix (Fin n) (Fin n) ℂ) (t : ℝ)
    (hρ : HasDerivAt ρ (doubleBracketField H γ (ρ t)) t) :
    HasDerivAt (fun s => Matrix.trace (ρ s * ρ s)) 0 t := by
  have hsq : HasDerivAt (fun s => ρ s * ρ s)
      (doubleBracketField H γ (ρ t) * ρ t + ρ t * doubleBracketField H γ (ρ t)) t :=
    hρ.mul hρ
  let trCLM : Matrix (Fin n) (Fin n) ℂ →L[ℝ] ℂ :=
    (Matrix.traceLinearMap (Fin n) ℝ ℂ).toContinuousLinearMap
  have htr := trCLM.hasFDerivAt.comp_hasDerivAt t hsq
  refine htr.congr_deriv ?_
  change Matrix.trace (doubleBracketField H γ (ρ t) * ρ t + ρ t * doubleBracketField H γ (ρ t)) = 0
  rw [Matrix.trace_add, Matrix.trace_mul_comm (doubleBracketField H γ (ρ t)) (ρ t),
    trace_mul_double_bracket_field_eq_zero H γ (ρ t), add_zero]

/-- Exact potential dissipation identity via `brockett_double_comm_trace`:
`Tr(H * F_{H,γ}(ρ)) = -γ * Tr((i [ρ, H])ᴴ * (i [ρ, H]))` when `H` and `ρ` are Hermitian. -/
theorem trace_potential_double_bracket_field {H ρ : Matrix (Fin n) (Fin n) ℂ}
    (γ : ℝ) (hH : H.IsHermitian) (hρ : ρ.IsHermitian) :
    Matrix.trace (H * doubleBracketField H γ ρ) =
      -(γ : ℂ) * Matrix.trace ((Complex.I • (ρ * H - H * ρ))ᴴ * (Complex.I • (ρ * H - H * ρ))) := by
  set C : Matrix (Fin n) (Fin n) ℂ := ρ * H - H * ρ
  have hSkewTr : Matrix.trace (H * doubleBracketSkewPart H ρ) = 0 := by
    unfold doubleBracketSkewPart
    rw [Matrix.mul_neg, Matrix.trace_neg, Matrix.mul_smul, Matrix.trace_smul]
    have htr : Matrix.trace (H * (H * ρ - ρ * H)) = 0 := by
      rw [mul_sub, Matrix.trace_sub]
      calc
        Matrix.trace (H * (H * ρ)) - Matrix.trace (H * (ρ * H))
            = Matrix.trace (H * (H * ρ)) - Matrix.trace ((H * ρ) * H) := by
              simp only [Matrix.mul_assoc]
        _ = Matrix.trace (H * (H * ρ)) - Matrix.trace (H * (H * ρ)) := by
              rw [Matrix.trace_mul_comm (H * ρ) H]
        _ = 0 := sub_self _
    rw [htr, smul_zero, neg_zero]
  have hCH : Cᴴ = -C := by
    dsimp [C]
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      hH.eq, hρ.eq, neg_sub]
  have hNorm : (Complex.I • C)ᴴ * (Complex.I • C) = -(C * C) := by
    rw [Matrix.conjTranspose_smul, hCH]
    have hstarI : star Complex.I = -Complex.I := by simp
    rw [hstarI, neg_smul, smul_neg, neg_neg, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Complex.I_mul_I, neg_one_smul]
  unfold doubleBracketField
  rw [mul_add, Matrix.trace_add, hSkewTr, zero_add]
  unfold doubleBracketGradPart
  rw [Matrix.mul_neg, Matrix.trace_neg, Matrix.mul_smul, Matrix.trace_smul,
    brockett_double_comm_trace H ρ, hNorm, Matrix.trace_neg, smul_eq_mul]
  ring

private lemma trace_conjTranspose_mul_self_re_nonneg (X : Matrix (Fin n) (Fin n) ℂ) :
    0 ≤ (Matrix.trace (Xᴴ * X)).re := by
  have hsum : (Matrix.trace (Xᴴ * X)).re =
      ∑ i : Fin n, ∑ j : Fin n, Complex.normSq (X j i) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    change ((starRingEnd ℂ (X j i)) * X j i).re = Complex.normSq (X j i)
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]
  rw [hsum]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

private lemma trace_conjTranspose_mul_self_re_pos {X : Matrix (Fin n) (Fin n) ℂ} (hX : X ≠ 0) :
    0 < (Matrix.trace (Xᴴ * X)).re := by
  have hsum : (Matrix.trace (Xᴴ * X)).re =
      ∑ i : Fin n, ∑ j : Fin n, Complex.normSq (X j i) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    change ((starRingEnd ℂ (X j i)) * X j i).re = Complex.normSq (X j i)
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]
  rw [hsum]
  have hex : ∃ j i : Fin n, X j i ≠ 0 := by
    by_contra h
    push Not at h
    apply hX
    ext j i
    exact h j i
  rcases hex with ⟨j₀, i₀, hji⟩
  refine Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _)
    ⟨i₀, Finset.mem_univ i₀, ?_⟩
  refine Finset.sum_pos' (fun j _ => Complex.normSq_nonneg _)
    ⟨j₀, Finset.mem_univ j₀, Complex.normSq_pos.mpr hji⟩

/-- Monotone dissipation sign: for `γ ≥ 0` and Hermitian `H, ρ`,
`Re Tr(H * F_{H,γ}(ρ)) ≤ 0`, with strict negativity when `γ > 0` and `[ρ, H] ≠ 0`. -/
theorem trace_potential_double_bracket_field_re_nonpos {H ρ : Matrix (Fin n) (Fin n) ℂ}
    {γ : ℝ} (hγ : 0 ≤ γ) (hH : H.IsHermitian) (hρ : ρ.IsHermitian) :
    (Matrix.trace (H * doubleBracketField H γ ρ)).re ≤ 0 := by
  rw [trace_potential_double_bracket_field γ hH hρ, neg_mul, Complex.neg_re, Complex.re_ofReal_mul]
  have hnn := trace_conjTranspose_mul_self_re_nonneg (Complex.I • (ρ * H - H * ρ))
  nlinarith [hγ, hnn]

theorem trace_potential_double_bracket_field_re_neg {H ρ : Matrix (Fin n) (Fin n) ℂ}
    {γ : ℝ} (hγ : 0 < γ) (hH : H.IsHermitian) (hρ : ρ.IsHermitian)
    (hcomm : ρ * H - H * ρ ≠ 0) :
    (Matrix.trace (H * doubleBracketField H γ ρ)).re < 0 := by
  rw [trace_potential_double_bracket_field γ hH hρ, neg_mul, Complex.neg_re, Complex.re_ofReal_mul]
  have hne : Complex.I • (ρ * H - H * ρ) ≠ 0 := by
    intro h
    apply hcomm
    have h1 := congrArg ((-Complex.I) • ·) h
    simpa [smul_smul, Complex.I_mul_I] using h1
  have hpos := trace_conjTranspose_mul_self_re_pos hne
  nlinarith [hγ, hpos]

/-- Monotone dissipation along any differentiable curve `ρ'(t) = F_{H,γ}(ρ(t))`:
the real-valued potential `t ↦ Re Tr(H * ρ(t))` has nonpositive derivative (and strictly
negative derivative whenever `γ > 0` and `[ρ(t), H] ≠ 0`). -/
theorem has_deriv_at_potential_trace_re_nonpos {H : Matrix (Fin n) (Fin n) ℂ}
    {γ : ℝ} (hγ : 0 ≤ γ) (hH : H.IsHermitian)
    (ρ : ℝ → Matrix (Fin n) (Fin n) ℂ) (t : ℝ)
    (hρHerm : (ρ t).IsHermitian)
    (hρ : HasDerivAt ρ (doubleBracketField H γ (ρ t)) t) :
    HasDerivAt (fun s => (Matrix.trace (H * ρ s)).re)
      (Matrix.trace (H * doubleBracketField H γ (ρ t))).re t ∧
      deriv (fun s => (Matrix.trace (H * ρ s)).re) t ≤ 0 := by
  have hmul : HasDerivAt (fun s => H * ρ s) (H * doubleBracketField H γ (ρ t)) t :=
    hρ.const_mul H
  let trReCLM : Matrix (Fin n) (Fin n) ℂ →L[ℝ] ℝ :=
    Complex.reCLM.comp (Matrix.traceLinearMap (Fin n) ℝ ℂ).toContinuousLinearMap
  have hderiv : HasDerivAt (fun s => (Matrix.trace (H * ρ s)).re)
      (Matrix.trace (H * doubleBracketField H γ (ρ t))).re t :=
    trReCLM.hasFDerivAt.comp_hasDerivAt t hmul
  refine ⟨hderiv, ?_⟩
  rw [hderiv.deriv]
  exact trace_potential_double_bracket_field_re_nonpos hγ hH hρHerm

/-- Unitary equivariance of the double-bracket vector field. -/
theorem double_bracket_field_unitary_equivariant (H ρ U : Matrix (Fin n) (Fin n) ℂ)
    (γ : ℝ) (hU1 : Uᴴ * U = 1) :
    doubleBracketField (U * H * Uᴴ) γ (U * ρ * Uᴴ) =
      U * doubleBracketField H γ ρ * Uᴴ := by
  have hconjComm : (U * H * Uᴴ) * (U * ρ * Uᴴ) - (U * ρ * Uᴴ) * (U * H * Uᴴ) =
      U * (H * ρ - ρ * H) * Uᴴ := by
    calc
      (U * H * Uᴴ) * (U * ρ * Uᴴ) - (U * ρ * Uᴴ) * (U * H * Uᴴ)
          = U * H * (Uᴴ * U) * ρ * Uᴴ - U * ρ * (Uᴴ * U) * H * Uᴴ := by
            simp only [Matrix.mul_assoc]
      _ = U * H * 1 * ρ * Uᴴ - U * ρ * 1 * H * Uᴴ := by rw [hU1]
      _ = U * (H * ρ - ρ * H) * Uᴴ := by
            simp only [Matrix.mul_one, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  have hconjCommRev : (U * ρ * Uᴴ) * (U * H * Uᴴ) - (U * H * Uᴴ) * (U * ρ * Uᴴ) =
      U * (ρ * H - H * ρ) * Uᴴ := by
    calc
      (U * ρ * Uᴴ) * (U * H * Uᴴ) - (U * H * Uᴴ) * (U * ρ * Uᴴ)
          = U * ρ * (Uᴴ * U) * H * Uᴴ - U * H * (Uᴴ * U) * ρ * Uᴴ := by
            simp only [Matrix.mul_assoc]
      _ = U * ρ * 1 * H * Uᴴ - U * H * 1 * ρ * Uᴴ := by rw [hU1]
      _ = U * (ρ * H - H * ρ) * Uᴴ := by
            simp only [Matrix.mul_one, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  have hdouble :
      (U * ρ * Uᴴ) * (U * (ρ * H - H * ρ) * Uᴴ) -
        (U * (ρ * H - H * ρ) * Uᴴ) * (U * ρ * Uᴴ) =
      U * (ρ * (ρ * H - H * ρ) - (ρ * H - H * ρ) * ρ) * Uᴴ := by
    calc
      (U * ρ * Uᴴ) * (U * (ρ * H - H * ρ) * Uᴴ) -
          (U * (ρ * H - H * ρ) * Uᴴ) * (U * ρ * Uᴴ)
          = U * ρ * (Uᴴ * U) * (ρ * H - H * ρ) * Uᴴ -
            U * (ρ * H - H * ρ) * (Uᴴ * U) * ρ * Uᴴ := by
            simp only [Matrix.mul_assoc]
      _ = U * ρ * 1 * (ρ * H - H * ρ) * Uᴴ -
            U * (ρ * H - H * ρ) * 1 * ρ * Uᴴ := by rw [hU1]
      _ = U * (ρ * (ρ * H - H * ρ) - (ρ * H - H * ρ) * ρ) * Uᴴ := by
            simp only [Matrix.mul_one, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  unfold doubleBracketField doubleBracketSkewPart doubleBracketGradPart
  rw [hconjComm, hconjCommRev, hdouble]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul,
    Matrix.mul_smul, Matrix.smul_mul]

end DoubleBracketFlow

section Sp2Embeddings

variable {A : Type*} [Ring A] [StarRing A]

/-- Diagonal embedding of the unitary group `unitary A` into `Sp2 A`: `u ↦ diag(u, u)`. -/
def unitaryDiagSp2 (u : unitary A) : Sp2 A where
  a := u.1
  b := 0
  c := 0
  d := u.1
  h_ac := by simp
  h_bd := by simp
  h_ad_cb := by
    have hu : star u.1 * u.1 = 1 := (Unitary.mem_iff.mp u.2).1
    simp [hu]
  h_ab := by simp
  h_cd := by simp
  h_ad_bc := by
    have hu : u.1 * star u.1 = 1 := (Unitary.mem_iff.mp u.2).2
    simp [hu]

/-- Group homomorphism `unitary A →* Sp2 A` given by `u ↦ diag(u, u)`. -/
def unitaryToSp2Hom (A : Type*) [Ring A] [StarRing A] : unitary A →* Sp2 A where
  toFun := unitaryDiagSp2
  map_one' := by
    ext <;> rfl
  map_mul' u v := by
    ext
    · change (u * v : A) = u.1 * v.1 + 0 * 0; simp
    · change (0 : A) = u.1 * 0 + 0 * v.1; simp
    · change (0 : A) = 0 * v.1 + u.1 * 0; simp
    · change (u * v : A) = 0 * 0 + u.1 * v.1; simp

/-- View `u : unitary A` as an element of `Aˣ` with inverse `star u`. -/
def unitaryToUnit (u : unitary A) : Aˣ where
  val := u.1
  inv := star u.1
  val_inv := (Unitary.mem_iff.mp u.2).2
  inv_val := (Unitary.mem_iff.mp u.2).1

/-- Under `unitaryDiagSp2 u`, the Möbius action is unitary conjugation `u Z u*`,
and `opIm` transforms covariantly as `u (opIm Z) u*`. -/
theorem unitary_diag_sp2_mobius_and_im [Algebra ℂ A] (u : unitary A) (Z : A) :
    Sp2.j (unitaryDiagSp2 u) Z = (unitaryToUnit u : A) ∧
    Sp2.mobius (unitaryDiagSp2 u) Z (unitaryToUnit u) = u.1 * Z * star u.1 ∧
    opIm (Sp2.mobius (unitaryDiagSp2 u) Z (unitaryToUnit u)) = u.1 * opIm Z * star u.1 := by
  have hj : Sp2.j (unitaryDiagSp2 u) Z = (unitaryToUnit u : A) := by
    change (0 : A) * Z + u.1 = u.1
    simp
  have hmob : Sp2.mobius (unitaryDiagSp2 u) Z (unitaryToUnit u) = u.1 * Z * star u.1 := by
    change (u.1 * Z + 0) * star u.1 = u.1 * Z * star u.1
    simp
  have him := im_mobius_eq (unitaryDiagSp2 u) Z (unitaryToUnit u) hj
  have hinv : (↑(unitaryToUnit u)⁻¹ : A) = star u.1 := rfl
  rw [hinv, star_star] at him
  exact ⟨hj, hmob, him⟩

/-- Parabolic unipotent shear `[[1, t • B], [0, 1]]` in `Sp2 A` for self-adjoint `B`. -/
def parabolicShear [Algebra ℝ A] [StarModule ℝ A] (B : A) (hB : star B = B) (t : ℝ) : Sp2 A where
  a := 1
  b := t • B
  c := 0
  d := 1
  h_ac := by simp
  h_bd := by
    rw [star_smul, star_trivial, hB]
    simp
  h_ad_cb := by simp
  h_ab := by
    rw [star_smul, star_trivial, hB]
    simp
  h_cd := by simp
  h_ad_bc := by simp

theorem parabolic_shear_zero [Algebra ℝ A] [StarModule ℝ A] (B : A) (hB : star B = B) :
    parabolicShear B hB 0 = 1 := by
  ext <;> simp [parabolicShear] <;> rfl

theorem parabolic_shear_add [Algebra ℝ A] [StarModule ℝ A] (B : A) (hB : star B = B)
    (t s : ℝ) :
    parabolicShear B hB (t + s) = parabolicShear B hB t * parabolicShear B hB s := by
  ext
  · change (1 : A) = 1 * 1 + (t • B) * 0; simp
  · change (t + s) • B = 1 * (s • B) + (t • B) * 1; rw [add_smul]; simp [add_comm]
  · change (0 : A) = 0 * 1 + 1 * 0; simp
  · change (1 : A) = 0 * (s • B) + 1 * 1; simp

/-- Group homomorphism `(ℝ, +) → Sp₂(A)` sending `t` to the unipotent shear `[[1, t • B], [0, 1]]`. -/
def parabolicShearHom [Algebra ℝ A] [StarModule ℝ A] (B : A) (hB : star B = B) :
    Multiplicative ℝ →* Sp2 A where
  toFun t := parabolicShear B hB (Multiplicative.toAdd t)
  map_one' := parabolic_shear_zero B hB
  map_mul' t s := parabolic_shear_add B hB (Multiplicative.toAdd t) (Multiplicative.toAdd s)

theorem parabolic_shear_mobius [Algebra ℝ A] [StarModule ℝ A] (B : A) (hB : star B = B)
    (t : ℝ) (Z : A) :
    Sp2.j (parabolicShear B hB t) Z = (1 : Aˣ) ∧
    Sp2.mobius (parabolicShear B hB t) Z 1 = Z + t • B := by
  refine ⟨?_, ?_⟩
  · change (0 : A) * Z + 1 = 1; simp
  · change (1 * Z + t • B) * (1 : A) = Z + t • B; simp

/-- Canonical `Sp₂(A)` inversion element `[[0, -1], [1, 0]]`. -/
def sp2Inversion : Sp2 A where
  a := 0
  b := -1
  c := 1
  d := 0
  h_ac := by simp
  h_bd := by simp
  h_ad_cb := by simp
  h_ab := by simp
  h_cd := by simp
  h_ad_bc := by simp

/-- Non-commutativity of `Sp₂(A)`: `sp2Inversion` and `parabolicShear 1` do not commute
whenever `A` is nontrivial. -/
theorem sp2_inversion_parabolic_shear_noncomm [Nontrivial A] [Algebra ℝ A] [StarModule ℝ A] :
    sp2Inversion * parabolicShear (1 : A) (by simp) 1 ≠
      parabolicShear (1 : A) (by simp) 1 * sp2Inversion := by
  intro h
  have ha := congrArg Sp2.a h
  change (0 : A) * 1 + (-1 : A) * 0 = 1 * 0 + (1 : ℝ) • (1 : A) * 1 at ha
  simp only [mul_zero, mul_one, add_zero, zero_add, one_smul] at ha
  exact zero_ne_one ha

end Sp2Embeddings

section FiniteWeilOperators

open QuadraticModule

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Finite Weil `S`-operator as a `ℂ`-linear endomorphism of `G → ℂ`. -/
def weilSLin (M : QuadraticModule G) (c : ℂ) : Module.End ℂ (G → ℂ) where
  toFun := M.weilS c
  map_add' f h := by
    funext x
    simp [QuadraticModule.weilS, mul_add, Finset.sum_add_distrib]
  map_smul' α f := by
    funext x
    simp only [QuadraticModule.weilS, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => by ring

/-- Finite Weil `T`-operator as a `ℂ`-linear endomorphism of `G → ℂ`. -/
def weilTLin (M : QuadraticModule G) : Module.End ℂ (G → ℂ) where
  toFun := M.weilT
  map_add' f h := by
    funext x
    simp [QuadraticModule.weilT, mul_add]
  map_smul' α f := by
    funext x
    simp only [QuadraticModule.weilT, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- Parity operator `C(f)(x) = f(-x)` as a `ℂ`-linear endomorphism of `G → ℂ`. -/
def weilCLin (G : Type*) [AddCommGroup G] : Module.End ℂ (G → ℂ) where
  toFun := weilC
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem weil_s_lin_sq (M : QuadraticModule G) (c : ℂ)
    (hc : c ^ 2 * (Fintype.card G : ℂ) = 1) :
    weilSLin M c ^ 2 = weilCLin G := by
  apply LinearMap.ext
  intro f
  funext x
  change weilSLin M c (weilSLin M c f) x = weilCLin G f x
  exact congrFun (M.weilS_sq_eq_weilC c hc f) x

theorem weil_s_lin_pow_four (M : QuadraticModule G) (c : ℂ)
    (hc : c ^ 2 * (Fintype.card G : ℂ) = 1) :
    weilSLin M c ^ 4 = 1 := by
  apply LinearMap.ext
  intro f
  funext x
  change weilSLin M c (weilSLin M c (weilSLin M c (weilSLin M c f))) x = f x
  exact congrFun (M.weilS_pow_four c hc f) x

theorem weil_s_lin_weil_t_lin_cube (M : QuadraticModule G) (c : ℂ)
    (hc : c ^ 2 * (Fintype.card G : ℂ) = 1) :
    (weilSLin M c * weilTLin M) ^ 3 = (c * M.gaussSum) • weilCLin G := by
  apply LinearMap.ext
  intro f
  funext x
  change M.weilS c (M.weilT (M.weilS c (M.weilT (M.weilS c (M.weilT f))))) x =
    (c * M.gaussSum) * weilC f x
  exact congrFun (M.weil_ST_cube c hc f) x

/-- Explicit `2 × 2` matrix realization of `weilS` on `ZMod 2 → ℂ`. -/
def weilSMat2 (c : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  c • !![1, 1; 1, -1]

/-- Explicit `2 × 2` matrix realization of `weilT` on `ZMod 2 → ℂ` for `zmod2QuadraticModule`. -/
def weilTMat2 : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 0; 0, Complex.I]

theorem weil_s_mat2_unitary (c : ℂ) (hc : star c * c * 2 = 1) :
    (weilSMat2 c)ᴴ * weilSMat2 c = 1 := by
  unfold weilSMat2
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hM : (!![(1 : ℂ), 1; 1, -1])ᴴ * !![1, 1; 1, -1] = (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  rw [hM, smul_smul, show star c * c * 2 = 1 from hc, one_smul]

theorem weil_t_mat2_unitary : weilTMat2ᴴ * weilTMat2 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [weilTMat2, Matrix.mul_apply, Fin.sum_univ_two]

theorem weil_s_mat2_sq (c : ℂ) (hc : c ^ 2 * 2 = 1) :
    weilSMat2 c * weilSMat2 c = 1 := by
  unfold weilSMat2
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_two]
  have hM : !![(1 : ℂ), 1; 1, -1] * !![1, 1; 1, -1] = (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  rw [hM, smul_smul, hc, one_smul]

theorem weil_s_mat2_weil_t_mat2_cube (c : ℂ) (hc : c ^ 2 * 2 = 1) :
    (weilSMat2 c * weilTMat2) ^ 3 = (c * (1 + Complex.I)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hbase : !![(1 : ℂ), 1; 1, -1] * weilTMat2 = !![1, Complex.I; 1, -Complex.I] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [weilTMat2, Matrix.mul_apply, Fin.sum_univ_two]
  have hcube : (!![(1 : ℂ), Complex.I; 1, -Complex.I]) ^ 3 =
      (2 * (1 + Complex.I)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [pow_three]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      ring_nf <;>
      simp [Complex.I_sq] <;>
      ring
  unfold weilSMat2
  rw [Matrix.smul_mul, hbase, smul_pow, hcube, smul_smul, pow_three,
    show c * (c * c) * (2 * (1 + Complex.I)) = (c ^ 2 * 2) * (c * (1 + Complex.I)) by ring,
    hc, one_mul]

/-- Explicit T16 non-commutativity witness for `Matrix (Fin 2) (Fin 2) ℂ`
(using the Weil generators `weilSMat2 1` and `weilTMat2`). -/
theorem mat2_complex_noncomm :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A := by
  refine ⟨weilSMat2 1, weilTMat2, ?_⟩
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [weilSMat2, weilTMat2, Matrix.mul_apply, Fin.sum_univ_two] at h01
  have him := congrArg Complex.im h01
  norm_num at him

end FiniteWeilOperators

#print axioms double_bracket_field_is_hermitian
#print axioms trace_double_bracket_field_eq_zero
#print axioms double_bracket_cartan_orthogonal
#print axioms trace_mul_double_bracket_field_eq_zero
#print axioms has_deriv_at_trace_sq_double_bracket
#print axioms trace_potential_double_bracket_field
#print axioms trace_potential_double_bracket_field_re_nonpos
#print axioms has_deriv_at_potential_trace_re_nonpos
#print axioms double_bracket_field_unitary_equivariant
#print axioms unitaryToSp2Hom
#print axioms unitary_diag_sp2_mobius_and_im
#print axioms parabolicShearHom
#print axioms sp2_inversion_parabolic_shear_noncomm
#print axioms weil_s_lin_sq
#print axioms weil_s_lin_pow_four
#print axioms weil_s_lin_weil_t_lin_cube
#print axioms weil_s_mat2_unitary
#print axioms weil_s_mat2_weil_t_mat2_cube
#print axioms mat2_complex_noncomm

end InfoGeometry.PureMath.SymplecticCocycleDoubleBracket
