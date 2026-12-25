/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.PureMath.SymmetricConeCayleyLegendre
import InfoGeometry.Modular.AmariChentsovDualConnections
import InfoGeometry.Statistical.DualFlatCurvature
import InfoGeometry.InformationGeometry.EguchiMetricsAndDualFlatCurvature
import InfoGeometry.Core.SymmetricLie
import InfoGeometry.Analysis.LogDetSelfConcordantBarrier
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Order-3 Hessian Geometry on the Symmetric Positive-Definite Cone

Canonical pure-mathematics owner for Order-3 information geometry on `SPD n` / `SymmMat n`:

1. **Amari–Chentsov Skewness Tensor:**
   `skewnessTensor` $T_X(U, V, W) = -2\operatorname{Tr}_{\text{sym}}(Y U Y V Y W) = -\operatorname{Tr}(Y U Y V Y W + Y V Y U Y W)$
   ($Y = X^{-1}$), total symmetry in $(U, V, W)$, coincidence with `thirdDerivPhi` on the diagonal,
   and `has_deriv_at_dikin_metric` proving $\frac{d}{dt}\big|_{t=0} g_{X + t U}(V, W) = T_X(U, V, W)$
   via Fréchet calculus on ambient `Matrix (Fin n) (Fin n) ℝ` (`Matrix.Norms.L2Operator`).
2. **$(1, 2)$ Tensor & Dual Connections:**
   `tTensor` $T_Y(U, V) = -(U Y V + V Y U)$ on `SymmMat n`, metric duality
   $g_X(T_Y(U, V), W) = T_X(U, V, W)$, and `spdDualConnectionManifold : DualConnectionManifold (SymmMat n)`
   with $\nabla^{(+1)} = 0$, $\nabla^{(-1)} = T_Y$, $\nabla^{(\alpha)} = \frac{1-\alpha}{2} T_Y$,
   $\nabla^{(0)} = \frac{1}{2} T_Y$, and `amariCubicForm = skewnessTensor`.
3. **Shima–Koszul Curvature & Cartan Lie Triple Product:**
   Fréchet proof (via `hasFDerivAt_ringInverse` on `Matrix (Fin n) (Fin n) ℝ`) that $\nabla^{(-1)}$
   is flat and $R^{(\alpha)}_X(U, V)W = -\frac{1-\alpha^2}{4}[T_U, T_V]W$, specializing at $\alpha = 0$
   to $R^{(0)}_X(U, V)W = -\frac{1}{4}[T_U, T_V]W$, bridging to `dualManifoldCurvaturePacket`
   (`EguchiMetricsAndDualFlatCurvature`) and `dual_flat_curvature_difference` (`DualFlatCurvature`),
   identifying $[T_U, T_V]W = [[U, V]_Y, W]_Y = (U Y V - V Y U) Y W - W Y (U Y V - V Y U)$, and
   constructing the `LieTripleSystem (SymmMat n)` instance at $Y$.
4. **Bianchi Identity, $G$-Equivariance, & Non-Positive Sectional Curvature:**
   First Bianchi identity, exact $\mathrm{GL}(n, \mathbb{R})$-congruence equivariance of $T_X$, $T_Y$,
   and $R_X$, non-positive sectional curvature
   $g_I(R_I(U, V)V, U) = \frac{1}{4}\operatorname{Tr}([U, V]^2) = -\frac{1}{4}\|[U, V]\|_F^2 \le 0$
   at $I$ and $g_X(R_X(U, V)V, U) \le 0$ for all $X \in \mathrm{SPD}(n)$, plus an explicit $2 \times 2$
   non-commuting strict $< 0$ witness and Trap T16 non-commutativity witnesses.
-/

set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator InfoGeometryJordan

namespace InfoGeometry.PureMath.HessianCurvatureJordan

open InfoGeometry.Jordan
open InfoGeometry.PureMath.SymmetricConeCayleyLegendre
open InfoGeometry.Modular.AmariChentsovDualConnections
open InfoGeometry.Statistical
open InfoGeometry.InformationGeometry.EguchiMetricsAndDualFlatCurvature
open InfoGeometry.Core
open InfoGeometry.Analysis.SelfConcordant

/-! ### 1. Amari–Chentsov Skewness Tensor and Dikin Metric Derivative -/

section SkewnessTensor

variable {n : ℕ}

/-- Matrix-level Amari–Chentsov skewness tensor at inverse point `Y`:
`T(U, V, W) = -Tr(Y U Y V Y W + Y V Y U Y W)`. -/
def skewnessTensorRaw (Y U V W : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  -Matrix.trace (Y * U * Y * V * Y * W + Y * V * Y * U * Y * W)

/-- Amari–Chentsov skewness tensor on `SPD n`:
`T_X(U, V, W) = -Tr(X⁻¹ U X⁻¹ V X⁻¹ W + X⁻¹ V X⁻¹ U X⁻¹ W)`. -/
def skewnessTensor (X : SPD n) (U V W : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  skewnessTensorRaw X.mat⁻¹ U V W

lemma skewness_tensor_def (X : SPD n) (U V W : Matrix (Fin n) (Fin n) ℝ) :
    skewnessTensor X U V W =
      -Matrix.trace (X.mat⁻¹ * U * X.mat⁻¹ * V * X.mat⁻¹ * W +
        X.mat⁻¹ * V * X.mat⁻¹ * U * X.mat⁻¹ * W) := rfl

lemma skewness_tensor_raw_symm_12 (Y U V W : Matrix (Fin n) (Fin n) ℝ) :
    skewnessTensorRaw Y U V W = skewnessTensorRaw Y V U W := by
  unfold skewnessTensorRaw
  rw [add_comm]

lemma skewness_tensor_raw_symm_23 (Y U V W : Matrix (Fin n) (Fin n) ℝ) :
    skewnessTensorRaw Y U V W = skewnessTensorRaw Y U W V := by
  unfold skewnessTensorRaw
  have h1 : Matrix.trace (Y * U * Y * V * Y * W) = Matrix.trace (Y * W * Y * U * Y * V) := by
    rw [mul_assoc (Y * U * Y * V) Y W, Matrix.trace_mul_comm (Y * U * Y * V) (Y * W),
      ← mul_assoc (Y * W) (Y * U * Y) V, ← mul_assoc (Y * W) (Y * U) Y, ← mul_assoc (Y * W) Y U]
  have h2 : Matrix.trace (Y * V * Y * U * Y * W) = Matrix.trace (Y * U * Y * W * Y * V) := by
    rw [mul_assoc (Y * V * Y * U) Y W, mul_assoc (Y * V * Y) U (Y * W),
      mul_assoc (Y * V) Y (U * (Y * W)), ← mul_assoc Y U (Y * W), ← mul_assoc (Y * U) Y W,
      Matrix.trace_mul_comm (Y * V) (Y * U * Y * W), ← mul_assoc (Y * U * Y * W) Y V]
  rw [Matrix.trace_add, Matrix.trace_add, h1, h2, add_comm]

/-- Symmetry in the first two arguments `(U, V)`. -/
theorem skewness_tensor_symm_12 (X : SPD n) (U V W : Matrix (Fin n) (Fin n) ℝ) :
    skewnessTensor X U V W = skewnessTensor X V U W :=
  skewness_tensor_raw_symm_12 X.mat⁻¹ U V W

/-- Symmetry in the last two arguments `(V, W)`. -/
theorem skewness_tensor_symm_23 (X : SPD n) (U V W : Matrix (Fin n) (Fin n) ℝ) :
    skewnessTensor X U V W = skewnessTensor X U W V :=
  skewness_tensor_raw_symm_23 X.mat⁻¹ U V W

/-- Symmetry in the outer two arguments `(U, W)`. -/
theorem skewness_tensor_symm_13 (X : SPD n) (U V W : Matrix (Fin n) (Fin n) ℝ) :
    skewnessTensor X U V W = skewnessTensor X W V U := by
  rw [skewness_tensor_symm_12, skewness_tensor_symm_23, skewness_tensor_symm_12]

/-- Total `S₃`-symmetry of `skewnessTensor` across all permutations of `(U, V, W)`. -/
theorem skewness_tensor_totally_symmetric (X : SPD n) (U V W : Matrix (Fin n) (Fin n) ℝ) :
    skewnessTensor X U V W = skewnessTensor X V U W ∧
    skewnessTensor X U V W = skewnessTensor X U W V ∧
    skewnessTensor X U V W = skewnessTensor X W V U ∧
    skewnessTensor X U V W = skewnessTensor X V W U ∧
    skewnessTensor X U V W = skewnessTensor X W U V := by
  refine ⟨skewness_tensor_symm_12 X U V W,
    skewness_tensor_symm_23 X U V W,
    skewness_tensor_symm_13 X U V W, ?_, ?_⟩
  · rw [skewness_tensor_symm_12, skewness_tensor_symm_23]
  · rw [skewness_tensor_symm_23, skewness_tensor_symm_12]

theorem skewness_tensor_add_left (X : SPD n) (U₁ U₂ V W : Matrix (Fin n) (Fin n) ℝ) :
    skewnessTensor X (U₁ + U₂) V W =
      skewnessTensor X U₁ V W + skewnessTensor X U₂ V W := by
  unfold skewnessTensor skewnessTensorRaw
  have h :
      X.mat⁻¹ * (U₁ + U₂) * X.mat⁻¹ * V * X.mat⁻¹ * W +
        X.mat⁻¹ * V * X.mat⁻¹ * (U₁ + U₂) * X.mat⁻¹ * W =
      (X.mat⁻¹ * U₁ * X.mat⁻¹ * V * X.mat⁻¹ * W +
        X.mat⁻¹ * V * X.mat⁻¹ * U₁ * X.mat⁻¹ * W) +
      (X.mat⁻¹ * U₂ * X.mat⁻¹ * V * X.mat⁻¹ * W +
        X.mat⁻¹ * V * X.mat⁻¹ * U₂ * X.mat⁻¹ * W) := by
    noncomm_ring
  rw [h, Matrix.trace_add]
  ring

theorem skewness_tensor_smul_left (X : SPD n) (r : ℝ) (U V W : Matrix (Fin n) (Fin n) ℝ) :
    skewnessTensor X (r • U) V W = r * skewnessTensor X U V W := by
  unfold skewnessTensor skewnessTensorRaw
  have h :
      X.mat⁻¹ * (r • U) * X.mat⁻¹ * V * X.mat⁻¹ * W +
        X.mat⁻¹ * V * X.mat⁻¹ * (r • U) * X.mat⁻¹ * W =
      r • (X.mat⁻¹ * U * X.mat⁻¹ * V * X.mat⁻¹ * W +
        X.mat⁻¹ * V * X.mat⁻¹ * U * X.mat⁻¹ * W) := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_add]
  rw [h, Matrix.trace_smul, smul_eq_mul]
  ring

theorem skewness_tensor_add_mid (X : SPD n) (U V₁ V₂ W : Matrix (Fin n) (Fin n) ℝ) :
    skewnessTensor X U (V₁ + V₂) W =
      skewnessTensor X U V₁ W + skewnessTensor X U V₂ W := by
  rw [skewness_tensor_symm_12, skewness_tensor_add_left,
    skewness_tensor_symm_12 X V₁ U W, skewness_tensor_symm_12 X V₂ U W]

theorem skewness_tensor_smul_mid (X : SPD n) (r : ℝ) (U V W : Matrix (Fin n) (Fin n) ℝ) :
    skewnessTensor X U (r • V) W = r * skewnessTensor X U V W := by
  rw [skewness_tensor_symm_12, skewness_tensor_smul_left, skewness_tensor_symm_12]

theorem skewness_tensor_add_right (X : SPD n) (U V W₁ W₂ : Matrix (Fin n) (Fin n) ℝ) :
    skewnessTensor X U V (W₁ + W₂) =
      skewnessTensor X U V W₁ + skewnessTensor X U V W₂ := by
  rw [skewness_tensor_symm_13, skewness_tensor_add_left,
    skewness_tensor_symm_13 X W₁ V U, skewness_tensor_symm_13 X W₂ V U]

theorem skewness_tensor_smul_right (X : SPD n) (r : ℝ) (U V W : Matrix (Fin n) (Fin n) ℝ) :
    skewnessTensor X U V (r • W) = r * skewnessTensor X U V W := by
  rw [skewness_tensor_symm_13, skewness_tensor_smul_left, skewness_tensor_symm_13]

/-- On the diagonal `U = V = W`, `skewnessTensor` coincides with
`LogDetSelfConcordantBarrier.thirdDerivPhi`. -/
theorem skewness_tensor_self_eq_third_deriv_phi (X : SPD n) (U : Matrix (Fin n) (Fin n) ℝ) :
    skewnessTensor X U U U = thirdDerivPhi X.mat⁻¹ U := by
  unfold skewnessTensor skewnessTensorRaw thirdDerivPhi
  rw [Matrix.trace_add]
  have h1 : X.mat⁻¹ * U * X.mat⁻¹ * U * X.mat⁻¹ * U =
      (X.mat⁻¹ * U) * (X.mat⁻¹ * U) * (X.mat⁻¹ * U) := by noncomm_ring
  rw [h1, ← two_mul, ← neg_mul]

private def matTraceCLM (n : ℕ) : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
  (Matrix.traceLinearMap (Fin n) ℝ ℝ).toContinuousLinearMap

private lemma has_fderiv_at_matrix_inv {X : Matrix (Fin n) (Fin n) ℝ} (hX : IsUnit X) :
    HasFDerivAt (fun Z : Matrix (Fin n) (Fin n) ℝ => Z⁻¹)
      (-ContinuousLinearMap.mulLeftRight ℝ (Matrix (Fin n) (Fin n) ℝ) X⁻¹ X⁻¹) X := by
  have hring : (fun Z : Matrix (Fin n) (Fin n) ℝ => Z⁻¹) = Ring.inverse := by
    funext Z
    exact Matrix.nonsing_inv_eq_ringInverse Z
  rw [hring]
  rcases hX with ⟨u, hu⟩
  have hF := hasFDerivAt_ringInverse (𝕜 := ℝ) u
  have hinv : ((u⁻¹ : (Matrix (Fin n) (Fin n) ℝ)ˣ) : Matrix (Fin n) (Fin n) ℝ) = X⁻¹ := by
    rw [Matrix.nonsing_inv_eq_ringInverse, ← hu, Ring.inverse_unit]
  simpa [hu, hinv] using hF

/-- Skewness linear functional `U ↦ skewnessTensorRaw Y U V W` as a `ContinuousLinearMap`. -/
def skewnessCLM (Y V W : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun U => skewnessTensorRaw Y U V W
      map_add' := fun U₁ U₂ => by
        unfold skewnessTensorRaw
        have h :
            Y * (U₁ + U₂) * Y * V * Y * W + Y * V * Y * (U₁ + U₂) * Y * W =
              (Y * U₁ * Y * V * Y * W + Y * V * Y * U₁ * Y * W) +
                (Y * U₂ * Y * V * Y * W + Y * V * Y * U₂ * Y * W) := by
          noncomm_ring
        rw [h, Matrix.trace_add, neg_add]
      map_smul' := fun r U => by
        unfold skewnessTensorRaw
        have h :
            Y * (r • U) * Y * V * Y * W + Y * V * Y * (r • U) * Y * W =
              r • (Y * U * Y * V * Y * W + Y * V * Y * U * Y * W) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, smul_add]
        rw [h, Matrix.trace_smul, smul_eq_mul, RingHom.id_apply, smul_eq_mul, ← mul_neg] }

@[simp]
lemma skewness_clm_apply (Y V W U : Matrix (Fin n) (Fin n) ℝ) :
    skewnessCLM Y V W U = skewnessTensorRaw Y U V W := rfl

/-- Fréchet derivative of the Dikin/Koszul metric `Z ↦ Tr(Z⁻¹ V Z⁻¹ W)` on ambient
`Matrix (Fin n) (Fin n) ℝ` at any `X.PosDef`. -/
theorem has_fderiv_at_dikin_metric {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.PosDef)
    (V W : Matrix (Fin n) (Fin n) ℝ) :
    HasFDerivAt (fun Z : Matrix (Fin n) (Fin n) ℝ => Matrix.trace (Z⁻¹ * V * Z⁻¹ * W))
      (skewnessCLM X⁻¹ V W) X := by
  let mulCLM := ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℝ)
  have hInv := has_fderiv_at_matrix_inv hX.isUnit
  have h1 : HasFDerivAt (fun Z : Matrix (Fin n) (Fin n) ℝ => Z⁻¹ * V)
      ((mulCLM.flip V).comp (-ContinuousLinearMap.mulLeftRight ℝ (Matrix (Fin n) (Fin n) ℝ) X⁻¹ X⁻¹)) X :=
    (mulCLM.flip V).hasFDerivAt.comp X hInv
  have h1L : HasFDerivAt (fun Z : Matrix (Fin n) (Fin n) ℝ => mulCLM (Z⁻¹ * V))
      (mulCLM.comp ((mulCLM.flip V).comp
        (-ContinuousLinearMap.mulLeftRight ℝ (Matrix (Fin n) (Fin n) ℝ) X⁻¹ X⁻¹))) X :=
    mulCLM.hasFDerivAt.comp X h1
  have h2 := h1L.clm_apply hInv
  have h3 := (mulCLM.flip W).hasFDerivAt.comp X h2
  have hComp := (matTraceCLM n).hasFDerivAt.comp X h3
  have hfun : (fun Z : Matrix (Fin n) (Fin n) ℝ => Matrix.trace (Z⁻¹ * V * Z⁻¹ * W)) =
      (⇑(matTraceCLM n) ∘ ⇑(mulCLM.flip W) ∘
        fun x => (mulCLM (x⁻¹ * V)) x⁻¹) := by
    funext Z
    simp [matTraceCLM, mulCLM, mul_assoc]
  have hderiv :
      (matTraceCLM n).comp ((mulCLM.flip W).comp
        ((mulCLM (X⁻¹ * V)).comp
            (-ContinuousLinearMap.mulLeftRight ℝ (Matrix (Fin n) (Fin n) ℝ) X⁻¹ X⁻¹) +
          ((mulCLM.comp ((mulCLM.flip V).comp
            (-ContinuousLinearMap.mulLeftRight ℝ (Matrix (Fin n) (Fin n) ℝ) X⁻¹ X⁻¹))).flip
              X⁻¹))) =
        skewnessCLM X⁻¹ V W := by
    ext1 U
    simp only [skewness_clm_apply, skewnessTensorRaw, ContinuousLinearMap.comp_apply, matTraceCLM,
      LinearMap.coe_toContinuousLinearMap', Matrix.traceLinearMap_apply,
      add_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.mul_apply', neg_apply, ContinuousLinearMap.mulLeftRight_apply, mulCLM]
    have hmul :
        (X⁻¹ * V * -(X⁻¹ * U * X⁻¹) + -(X⁻¹ * U * X⁻¹) * V * X⁻¹) * W =
          -(X⁻¹ * U * X⁻¹ * V * X⁻¹ * W + X⁻¹ * V * X⁻¹ * U * X⁻¹ * W) := by
      noncomm_ring
    rw [hmul, Matrix.trace_neg]
  rw [hfun, ← hderiv]
  exact hComp

/-- Directional derivative of the Dikin/Koszul metric `t ↦ g_{X + t U}(V, W)` at `t = 0`:
equals `skewnessTensorRaw X⁻¹ U V W` on ambient `Matrix (Fin n) (Fin n) ℝ` at `X.PosDef`. -/
theorem has_deriv_at_dikin_metric {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.PosDef)
    (U V W : Matrix (Fin n) (Fin n) ℝ) :
    HasDerivAt (fun t : ℝ => Matrix.trace ((X + t • U)⁻¹ * V * (X + t • U)⁻¹ * W))
      (skewnessTensorRaw X⁻¹ U V W) 0 := by
  have hLine : HasDerivAt (fun t : ℝ => X + t • U) U 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const U).const_add X
  have hComp := (has_fderiv_at_dikin_metric hX V W).comp_hasDerivAt_of_eq 0 hLine (by simp)
  simpa [Function.comp_def, skewness_clm_apply] using hComp

/-- `SPD n` specialization of `has_deriv_at_dikin_metric`:
`d/dt|_{t=0} g_{X + t U}(V, W) = skewnessTensor X U V W`. -/
theorem has_deriv_at_dikin_metric_spd (X : SPD n)
    (U V W : Matrix (Fin n) (Fin n) ℝ) :
    HasDerivAt (fun t : ℝ => Matrix.trace ((X.mat + t • U)⁻¹ * V * (X.mat + t • U)⁻¹ * W))
      (skewnessTensor X U V W) 0 :=
  has_deriv_at_dikin_metric X.pos U V W

end SkewnessTensor

/-! ### 2. `(1, 2)` Difference Tensor and Dual Connection Manifold on `SymmMat n` -/

section DualConnections

variable {n : ℕ}

/-- Inverse of `X : SPD n` bundled as a `SymmMat n`. -/
def spdInvSymm (X : SPD n) : SymmMat n :=
  ⟨X.mat⁻¹, X.pos.inv.isHermitian⟩

@[simp]
lemma spd_inv_symm_val (X : SPD n) : (spdInvSymm X).1 = X.mat⁻¹ := rfl

/-- Raw `(1, 2)` difference tensor `T_Y(U, V) = -(U Y V + V Y U)` on matrices. -/
def tTensorMat (Y U V : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  -(U * Y * V + V * Y * U)

private lemma t_tensor_isSymm (Y U V : SymmMat n) :
    (tTensorMat Y.1 U.1 V.1).IsSymm := by
  change (-(U.1 * Y.1 * V.1 + V.1 * Y.1 * U.1))ᵀ = -(U.1 * Y.1 * V.1 + V.1 * Y.1 * U.1)
  rw [Matrix.transpose_neg, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_mul, U.2.eq, Y.2.eq, V.2.eq]
  noncomm_ring

/-- Symmetric `(1, 2)` difference tensor `T_Y(U, V) = -(U Y V + V Y U)` on `SymmMat n`. -/
def tTensor (Y U V : SymmMat n) : SymmMat n :=
  ⟨tTensorMat Y.1 U.1 V.1, t_tensor_isSymm Y U V⟩

@[simp]
lemma t_tensor_val (Y U V : SymmMat n) :
    (tTensor Y U V).1 = -(U.1 * Y.1 * V.1 + V.1 * Y.1 * U.1) := rfl

theorem t_tensor_comm (Y U V : SymmMat n) :
    tTensor Y U V = tTensor Y V U := by
  ext1
  simp only [t_tensor_val, add_comm]

theorem t_tensor_add_left (Y U₁ U₂ V : SymmMat n) :
    tTensor Y (U₁ + U₂) V = tTensor Y U₁ V + tTensor Y U₂ V := by
  ext1
  change -((U₁.1 + U₂.1) * Y.1 * V.1 + V.1 * Y.1 * (U₁.1 + U₂.1)) =
    -(U₁.1 * Y.1 * V.1 + V.1 * Y.1 * U₁.1) + -(U₂.1 * Y.1 * V.1 + V.1 * Y.1 * U₂.1)
  noncomm_ring

theorem t_tensor_add_right (Y U V₁ V₂ : SymmMat n) :
    tTensor Y U (V₁ + V₂) = tTensor Y U V₁ + tTensor Y U V₂ := by
  rw [t_tensor_comm, t_tensor_add_left, t_tensor_comm Y V₁ U, t_tensor_comm Y V₂ U]

theorem t_tensor_smul_left (Y : SymmMat n) (r : ℝ) (U V : SymmMat n) :
    tTensor Y (r • U) V = r • tTensor Y U V := by
  ext1
  change -((r • U.1) * Y.1 * V.1 + V.1 * Y.1 * (r • U.1)) =
    r • (-(U.1 * Y.1 * V.1 + V.1 * Y.1 * U.1))
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_neg]

theorem t_tensor_smul_right (Y : SymmMat n) (r : ℝ) (U V : SymmMat n) :
    tTensor Y U (r • V) = r • tTensor Y U V := by
  rw [t_tensor_comm, t_tensor_smul_left, t_tensor_comm]

/-- At the identity `Y = 1`, `T_I(U, V) = -2 (U ⊙ V)` in the Euclidean Jordan algebra `SymmMat n`. -/
theorem t_tensor_at_one_eq_neg_two_jordan (U V : SymmMat n) :
    tTensor (1 : SymmMat n) U V = (-2 : ℝ) • (U ⊙ V) := by
  ext1
  change -(U.1 * (1 : Matrix (Fin n) (Fin n) ℝ) * V.1 +
    V.1 * (1 : Matrix (Fin n) (Fin n) ℝ) * U.1) =
    (-2 : ℝ) • ((1 / 2 : ℝ) • (U.1 * V.1 + V.1 * U.1))
  rw [mul_one, mul_one, smul_smul]
  norm_num
  rw [add_comm]

/-- Metric duality between `tTensor` and `skewnessTensor`:
`g_X(T_Y(U, V), W) = T_X(U, V, W)` for `Y = X⁻¹`. -/
theorem dikin_metric_t_tensor_eq_skewness (X : SPD n) (U V W : SymmMat n) :
    coneHessianMetric 1 X (tTensor (spdInvSymm X) U V).1 W.1 =
      skewnessTensor X U.1 V.1 W.1 := by
  unfold coneHessianMetric skewnessTensor skewnessTensorRaw
  rw [one_mul, t_tensor_val, spd_inv_symm_val]
  have h :
      X.mat⁻¹ * -(U.1 * X.mat⁻¹ * V.1 + V.1 * X.mat⁻¹ * U.1) * X.mat⁻¹ * W.1 =
        -(X.mat⁻¹ * U.1 * X.mat⁻¹ * V.1 * X.mat⁻¹ * W.1 +
          X.mat⁻¹ * V.1 * X.mat⁻¹ * U.1 * X.mat⁻¹ * W.1) := by
    noncomm_ring
  rw [h, Matrix.trace_neg]

/-- Canonical `DualConnectionManifold (SymmMat n)` at basepoint `X : SPD n` with
`g = coneHessianMetric 1 X`, `diff_g = skewnessTensor X`, `∇^(+1) = 0`, and `∇^(-1) = T_Y`. -/
def spdDualConnectionManifold (X : SPD n) : DualConnectionManifold (SymmMat n) where
  g U V := coneHessianMetric 1 X U.1 V.1
  g_add_left U₁ U₂ V := by
    unfold coneHessianMetric
    change 1 * Matrix.trace (X.mat⁻¹ * (U₁.1 + U₂.1) * X.mat⁻¹ * V.1) =
      1 * Matrix.trace (X.mat⁻¹ * U₁.1 * X.mat⁻¹ * V.1) +
        1 * Matrix.trace (X.mat⁻¹ * U₂.1 * X.mat⁻¹ * V.1)
    have h : X.mat⁻¹ * (U₁.1 + U₂.1) * X.mat⁻¹ * V.1 =
        X.mat⁻¹ * U₁.1 * X.mat⁻¹ * V.1 + X.mat⁻¹ * U₂.1 * X.mat⁻¹ * V.1 := by
      noncomm_ring
    rw [h, Matrix.trace_add]
    ring
  g_add_right U V₁ V₂ := by
    unfold coneHessianMetric
    change 1 * Matrix.trace (X.mat⁻¹ * U.1 * X.mat⁻¹ * (V₁.1 + V₂.1)) =
      1 * Matrix.trace (X.mat⁻¹ * U.1 * X.mat⁻¹ * V₁.1) +
        1 * Matrix.trace (X.mat⁻¹ * U.1 * X.mat⁻¹ * V₂.1)
    have h : X.mat⁻¹ * U.1 * X.mat⁻¹ * (V₁.1 + V₂.1) =
        X.mat⁻¹ * U.1 * X.mat⁻¹ * V₁.1 + X.mat⁻¹ * U.1 * X.mat⁻¹ * V₂.1 := by
      noncomm_ring
    rw [h, Matrix.trace_add]
    ring
  g_smul_left r U V := by
    unfold coneHessianMetric
    change 1 * Matrix.trace (X.mat⁻¹ * (r • U.1) * X.mat⁻¹ * V.1) =
      r * (1 * Matrix.trace (X.mat⁻¹ * U.1 * X.mat⁻¹ * V.1))
    have h : X.mat⁻¹ * (r • U.1) * X.mat⁻¹ * V.1 =
        r • (X.mat⁻¹ * U.1 * X.mat⁻¹ * V.1) := by
      simp only [Matrix.mul_smul, Matrix.smul_mul]
    rw [h, Matrix.trace_smul, smul_eq_mul]
    ring
  g_smul_right r U V := by
    unfold coneHessianMetric
    change 1 * Matrix.trace (X.mat⁻¹ * U.1 * X.mat⁻¹ * (r • V.1)) =
      r * (1 * Matrix.trace (X.mat⁻¹ * U.1 * X.mat⁻¹ * V.1))
    have h : X.mat⁻¹ * U.1 * X.mat⁻¹ * (r • V.1) =
        r • (X.mat⁻¹ * U.1 * X.mat⁻¹ * V.1) := by
      simp only [Matrix.mul_smul]
    rw [h, Matrix.trace_smul, smul_eq_mul]
    ring
  g_symm U V := by
    unfold coneHessianMetric
    exact congrArg (1 * ·) (hessianPhi_symm X.mat⁻¹ U.1 V.1)
  g_pos_def U hU :=
    cone_hessian_metric_pos 1 zero_lt_one X U (fun h => hU (SymmMat.ext h))
  diff_g U V W := skewnessTensor X U.1 V.1 W.1
  diff_g_symm U V W := skewness_tensor_symm_23 X U.1 V.1 W.1
  diff_g_add U₁ U₂ V W := skewness_tensor_add_left X U₁.1 U₂.1 V.1 W.1
  nabla_e _ _ := 0
  nabla_m U V := tTensor (spdInvSymm X) U V
  nabla_e_add_left _ _ _ := by simp
  nabla_e_add_right _ _ _ := by simp
  nabla_e_smul_left _ _ _ := by simp
  nabla_e_smul_right _ _ _ := by simp
  nabla_m_add_left := t_tensor_add_left (spdInvSymm X)
  nabla_m_add_right := t_tensor_add_right (spdInvSymm X)
  nabla_m_smul_left := t_tensor_smul_left (spdInvSymm X)
  nabla_m_smul_right := t_tensor_smul_right (spdInvSymm X)
  amari_duality U V W := by
    have h0 : coneHessianMetric 1 X (0 : SymmMat n).1 W.1 = 0 := by
      unfold coneHessianMetric
      change 1 * Matrix.trace (X.mat⁻¹ * (0 : Matrix (Fin n) (Fin n) ℝ) * X.mat⁻¹ * W.1) = 0
      simp
    have hsymm :
        coneHessianMetric 1 X V.1 (tTensor (spdInvSymm X) U W).1 =
          coneHessianMetric 1 X (tTensor (spdInvSymm X) U W).1 V.1 := by
      unfold coneHessianMetric
      exact congrArg (1 * ·) (hessianPhi_symm X.mat⁻¹ V.1 (tTensor (spdInvSymm X) U W).1)
    change skewnessTensor X U.1 V.1 W.1 =
      coneHessianMetric 1 X (0 : SymmMat n).1 W.1 +
        coneHessianMetric 1 X V.1 (tTensor (spdInvSymm X) U W).1
    rw [h0, zero_add, hsymm, dikin_metric_t_tensor_eq_skewness, skewness_tensor_symm_23]

@[simp]
theorem spd_dual_conn_nabla_e (X : SPD n) (U V : SymmMat n) :
    (spdDualConnectionManifold X).nabla_e U V = 0 := rfl

@[simp]
theorem spd_dual_conn_nabla_m (X : SPD n) (U V : SymmMat n) :
    (spdDualConnectionManifold X).nabla_m U V = tTensor (spdInvSymm X) U V := rfl

/-- The α-connection on `spdDualConnectionManifold X` is `∇^(α)_U V = ((1 - α) / 2) • T_Y(U, V)`. -/
theorem spd_dual_conn_alpha (X : SPD n) (α : ℝ) (U V : SymmMat n) :
    alphaConnection (spdDualConnectionManifold X) α U V =
      ((1 - α) / 2 : ℝ) • tTensor (spdInvSymm X) U V := by
  simp [alphaConnection]

/-- The midpoint `α = 0` Levi–Civita connection is `∇^(0)_U V = (1 / 2) • T_Y(U, V)`. -/
theorem spd_dual_conn_levi_civita (X : SPD n) (U V : SymmMat n) :
    alphaConnection (spdDualConnectionManifold X) 0 U V =
      (1 / 2 : ℝ) • tTensor (spdInvSymm X) U V ∧
    leviCivitaBridge (spdDualConnectionManifold X) U V =
      (1 / 2 : ℝ) • tTensor (spdInvSymm X) U V := by
  constructor
  · rw [spd_dual_conn_alpha]; norm_num
  · simp [leviCivitaBridge]

/-- The Amari–Chentsov cubic form of `spdDualConnectionManifold X` equals `skewnessTensor X`. -/
theorem spd_dual_conn_amari_cubic_form (X : SPD n) (U V W : SymmMat n) :
    amariCubicForm (spdDualConnectionManifold X) U V W =
      skewnessTensor X U.1 V.1 W.1 := by
  unfold amariCubicForm
  change coneHessianMetric 1 X (tTensor (spdInvSymm X) U V - 0).1 W.1 = skewnessTensor X U.1 V.1 W.1
  rw [sub_zero, dikin_metric_t_tensor_eq_skewness]

end DualConnections

/-! ### 3. Shima–Koszul Curvature, Dual Flatness, and Cartan Lie Triple Product -/

section ShimaKoszulAndLieTriple

variable {n : ℕ}

/-- Linear endomorphism `W ↦ T_Y(U, W)` on `SymmMat n`. -/
def tTensorEnd (Y U : SymmMat n) : Module.End ℝ (SymmMat n) where
  toFun := tTensor Y U
  map_add' := t_tensor_add_right Y U
  map_smul' r V := t_tensor_smul_right Y r U V

@[simp]
lemma t_tensor_end_apply (Y U W : SymmMat n) :
    tTensorEnd Y U W = tTensor Y U W := rfl

/-- Linear connection map `U ↦ T_Y(U, ·) : SymmMat n →ₗ[ℝ] Module.End ℝ (SymmMat n)`. -/
def tTensorLinear (Y : SymmMat n) : SymmMat n →ₗ[ℝ] Module.End ℝ (SymmMat n) where
  toFun := tTensorEnd Y
  map_add' U₁ U₂ := by
    ext1 W
    exact t_tensor_add_left Y U₁ U₂ W
  map_smul' r U := by
    ext1 W
    exact t_tensor_smul_left Y r U W

@[simp]
lemma t_tensor_linear_apply (Y U : SymmMat n) :
    tTensorLinear Y U = tTensorEnd Y U := rfl

/-- Directional derivative CLM `U ↦ V X⁻¹ U X⁻¹ W + W X⁻¹ U X⁻¹ V` for `Z ↦ T_{Z⁻¹}(V, W)`. -/
def tTensorInvDerivCLM (X V W : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun U => V * X⁻¹ * U * X⁻¹ * W + W * X⁻¹ * U * X⁻¹ * V
      map_add' := fun U₁ U₂ => by noncomm_ring
      map_smul' := fun r U => by
        simp only [Matrix.mul_smul, Matrix.smul_mul, smul_add, RingHom.id_apply] }

@[simp]
lemma t_tensor_inv_deriv_clm_apply (X V W U : Matrix (Fin n) (Fin n) ℝ) :
    tTensorInvDerivCLM X V W U = V * X⁻¹ * U * X⁻¹ * W + W * X⁻¹ * U * X⁻¹ * V := rfl

/-- Fréchet derivative of `Z ↦ T_{Z⁻¹}(V, W)` on ambient `Matrix (Fin n) (Fin n) ℝ` at `X.PosDef`
via `hasFDerivAt_ringInverse`. -/
theorem has_fderiv_at_t_tensor_inv {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.PosDef)
    (V W : Matrix (Fin n) (Fin n) ℝ) :
    HasFDerivAt (fun Z : Matrix (Fin n) (Fin n) ℝ => tTensorMat Z⁻¹ V W)
      (tTensorInvDerivCLM X V W) X := by
  let mulCLM := ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℝ)
  have hInv := has_fderiv_at_matrix_inv hX.isUnit
  have h1 := ((mulCLM.flip W).comp (mulCLM V)).hasFDerivAt.comp X hInv
  have h2 := ((mulCLM.flip V).comp (mulCLM W)).hasFDerivAt.comp X hInv
  have hSum := (h1.add h2).neg
  have hfun : (fun Z : Matrix (Fin n) (Fin n) ℝ => tTensorMat Z⁻¹ V W) =
      -(⇑((mulCLM.flip W).comp (mulCLM V)) ∘ (fun Z => Z⁻¹) +
        ⇑((mulCLM.flip V).comp (mulCLM W)) ∘ (fun Z => Z⁻¹)) := by
    funext Z
    simp [tTensorMat, mulCLM, mul_assoc]
  have hderiv :
      -(((mulCLM.flip W).comp (mulCLM V)).comp
          (-ContinuousLinearMap.mulLeftRight ℝ (Matrix (Fin n) (Fin n) ℝ) X⁻¹ X⁻¹) +
        ((mulCLM.flip V).comp (mulCLM W)).comp
          (-ContinuousLinearMap.mulLeftRight ℝ (Matrix (Fin n) (Fin n) ℝ) X⁻¹ X⁻¹)) =
        tTensorInvDerivCLM X V W := by
    ext1 U
    simp only [t_tensor_inv_deriv_clm_apply, neg_apply, add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.mul_apply', ContinuousLinearMap.mulLeftRight_apply, mulCLM]
    noncomm_ring
  rw [hfun, ← hderiv]
  exact hSum

/-- Scaled connection coefficient `Γ^(α)_Z(V, W) = ((1 - α)/2) • T_{Z⁻¹}(V, W)`. -/
def gammaAlphaMat (α : ℝ) (Z V W : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ((1 - α) / 2 : ℝ) • tTensorMat Z⁻¹ V W

/-- Ambient directional derivative `D_U (Γ^(α)_Z(V, W))|_{Z = X}` extracted from `fderiv`. -/
def gammaAlphaDerivMat (α : ℝ) (X : SPD n) (U V W : SymmMat n) : Matrix (Fin n) (Fin n) ℝ :=
  fderiv ℝ (fun Z : Matrix (Fin n) (Fin n) ℝ => gammaAlphaMat α Z V.1 W.1) X.mat U.1

/-- Explicit formula for `D_U (Γ^(α)_Z(V, W))|_{Z = X}` from `has_fderiv_at_t_tensor_inv`. -/
theorem gamma_alpha_deriv_mat_eq (α : ℝ) (X : SPD n) (U V W : SymmMat n) :
    gammaAlphaDerivMat α X U V W =
      ((1 - α) / 2 : ℝ) •
        (V.1 * X.mat⁻¹ * U.1 * X.mat⁻¹ * W.1 + W.1 * X.mat⁻¹ * U.1 * X.mat⁻¹ * V.1) := by
  have hF : HasFDerivAt (fun Z : Matrix (Fin n) (Fin n) ℝ => gammaAlphaMat α Z V.1 W.1)
      (((1 - α) / 2 : ℝ) • tTensorInvDerivCLM X.mat V.1 W.1) X.mat :=
    (has_fderiv_at_t_tensor_inv X.pos V.1 W.1).const_smul ((1 - α) / 2 : ℝ)
  unfold gammaAlphaDerivMat
  rw [hF.fderiv]
  simp only [smul_apply, t_tensor_inv_deriv_clm_apply]

private lemma gamma_alpha_deriv_isSymm (α : ℝ) (X : SPD n) (U V W : SymmMat n) :
    (gammaAlphaDerivMat α X U V W).IsSymm := by
  rw [gamma_alpha_deriv_mat_eq]
  change (((1 - α) / 2 : ℝ) •
      (V.1 * X.mat⁻¹ * U.1 * X.mat⁻¹ * W.1 + W.1 * X.mat⁻¹ * U.1 * X.mat⁻¹ * V.1))ᵀ =
    ((1 - α) / 2 : ℝ) •
      (V.1 * X.mat⁻¹ * U.1 * X.mat⁻¹ * W.1 + W.1 * X.mat⁻¹ * U.1 * X.mat⁻¹ * V.1)
  rw [Matrix.transpose_smul, Matrix.transpose_add]
  have hXinv : (X.mat⁻¹)ᵀ = X.mat⁻¹ := (spdInvSymm X).2.eq
  simp only [Matrix.transpose_mul, hXinv, U.2.eq, V.2.eq, W.2.eq, mul_assoc]
  rw [add_comm]

/-- Directional derivative `D_U (Γ^(α)_Z(V, W))|_{Z = X}` in `SymmMat n`. -/
def gammaAlphaDeriv (α : ℝ) (X : SPD n) (U V W : SymmMat n) : SymmMat n :=
  ⟨gammaAlphaDerivMat α X U V W, gamma_alpha_deriv_isSymm α X U V W⟩

/-- Twisted commutator `[U, V]_Y = U Y V - V Y U` on matrices. -/
def twistedCommMat (Y U V : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  U * Y * V - V * Y * U

/-- Cartan Lie triple product `[[U, V]_Y, W]_Y = (U Y V - V Y U) Y W - W Y (U Y V - V Y U)`
on matrices. -/
def cartanTripleMat (Y U V W : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  twistedCommMat Y (twistedCommMat Y U V) W

private lemma cartan_triple_isSymm (Y U V W : SymmMat n) :
    (cartanTripleMat Y.1 U.1 V.1 W.1).IsSymm := by
  change (cartanTripleMat Y.1 U.1 V.1 W.1)ᵀ = cartanTripleMat Y.1 U.1 V.1 W.1
  unfold cartanTripleMat twistedCommMat
  rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_sub,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
    U.2.eq, V.2.eq, W.2.eq, Y.2.eq]
  noncomm_ring

/-- Cartan Lie triple product `[[U, V]_Y, W]_Y` on `SymmMat n`. -/
def cartanTriple (Y U V W : SymmMat n) : SymmMat n :=
  ⟨cartanTripleMat Y.1 U.1 V.1 W.1, cartan_triple_isSymm Y U V W⟩

@[simp]
lemma cartan_triple_val (Y U V W : SymmMat n) :
    (cartanTriple Y U V W).1 =
      (U.1 * Y.1 * V.1 - V.1 * Y.1 * U.1) * Y.1 * W.1 -
        W.1 * Y.1 * (U.1 * Y.1 * V.1 - V.1 * Y.1 * U.1) := rfl

/-- Algebraic identification of the commutator `[T_U, T_V] W` with the Cartan Lie triple product
`[[U, V]_Y, W]_Y = (U Y V - V Y U) Y W - W Y (U Y V - V Y U)`. -/
theorem end_comm_t_tensor_eq_cartan_triple (Y U V W : SymmMat n) :
    endComm (tTensorEnd Y U) (tTensorEnd Y V) W = cartanTriple Y U V W := by
  ext1
  change -(U.1 * Y.1 * -(V.1 * Y.1 * W.1 + W.1 * Y.1 * V.1) +
      -(V.1 * Y.1 * W.1 + W.1 * Y.1 * V.1) * Y.1 * U.1) -
    -(V.1 * Y.1 * -(U.1 * Y.1 * W.1 + W.1 * Y.1 * U.1) +
      -(U.1 * Y.1 * W.1 + W.1 * Y.1 * U.1) * Y.1 * V.1) =
    (U.1 * Y.1 * V.1 - V.1 * Y.1 * U.1) * Y.1 * W.1 -
      W.1 * Y.1 * (U.1 * Y.1 * V.1 - V.1 * Y.1 * U.1)
  noncomm_ring

private lemma twisted_comm_leibniz (Y K A B : Matrix (Fin n) (Fin n) ℝ) :
    twistedCommMat Y K (twistedCommMat Y A B) =
      twistedCommMat Y (twistedCommMat Y K A) B +
      twistedCommMat Y A (twistedCommMat Y K B) := by
  unfold twistedCommMat
  noncomm_ring

/-- `SymmMat n` carries a canonical `LieTripleSystem (SymmMat n)` structure at any symmetric `Y`
via the Cartan Lie triple product `[[U, V]_Y, W]_Y`. -/
def symmMatLieTripleSystem (Y : SymmMat n) : LieTripleSystem (SymmMat n) where
  triple := cartanTriple Y
  skew₁ U V W := by
    ext1
    simp only [cartan_triple_val]
    change (U.1 * Y.1 * V.1 - V.1 * Y.1 * U.1) * Y.1 * W.1 -
        W.1 * Y.1 * (U.1 * Y.1 * V.1 - V.1 * Y.1 * U.1) =
      -((V.1 * Y.1 * U.1 - U.1 * Y.1 * V.1) * Y.1 * W.1 -
        W.1 * Y.1 * (V.1 * Y.1 * U.1 - U.1 * Y.1 * V.1))
    noncomm_ring
  jacobi_like X Y' Z U V := by
    ext1
    change cartanTripleMat Y.1 X.1 Y'.1 (cartanTripleMat Y.1 Z.1 U.1 V.1) =
      cartanTripleMat Y.1 (cartanTripleMat Y.1 X.1 Y'.1 Z.1) U.1 V.1 +
      cartanTripleMat Y.1 Z.1 (cartanTripleMat Y.1 X.1 Y'.1 U.1) V.1 +
      cartanTripleMat Y.1 Z.1 U.1 (cartanTripleMat Y.1 X.1 Y'.1 V.1)
    unfold cartanTripleMat
    rw [twisted_comm_leibniz Y.1 (twistedCommMat Y.1 X.1 Y'.1) (twistedCommMat Y.1 Z.1 U.1) V.1,
      twisted_comm_leibniz Y.1 (twistedCommMat Y.1 X.1 Y'.1) Z.1 U.1]
    unfold twistedCommMat
    noncomm_ring

/-- Full coordinate Riemann curvature action of the α-connection `∇^(α)` on `SymmMat n` at
`X : SPD n`:
`R^(α)_X(U, V)W = D_U(Γ^(α)_X(V, W)) - D_V(Γ^(α)_X(U, W)) + [Γ^(α)_U, Γ^(α)_V]W`. -/
def alphaRiemannCurvatureApply (α : ℝ) (X : SPD n) (U V W : SymmMat n) : SymmMat n :=
  gammaAlphaDeriv α X U V W - gammaAlphaDeriv α X V U W +
    endComm (((1 - α) / 2 : ℝ) • tTensorEnd (spdInvSymm X) U)
      (((1 - α) / 2 : ℝ) • tTensorEnd (spdInvSymm X) V) W

private lemma gamma_alpha_deriv_antisymm_eq (α : ℝ) (X : SPD n) (U V W : SymmMat n) :
    gammaAlphaDeriv α X U V W - gammaAlphaDeriv α X V U W =
      (-((1 - α) / 2 : ℝ)) • endComm (tTensorEnd (spdInvSymm X) U) (tTensorEnd (spdInvSymm X) V) W := by
  rw [end_comm_t_tensor_eq_cartan_triple]
  ext1
  change gammaAlphaDerivMat α X U V W - gammaAlphaDerivMat α X V U W =
    (-((1 - α) / 2 : ℝ)) • (cartanTriple (spdInvSymm X) U V W).1
  rw [gamma_alpha_deriv_mat_eq, gamma_alpha_deriv_mat_eq, cartan_triple_val, spd_inv_symm_val]
  rw [← smul_sub, neg_smul, ← smul_neg]
  congr 1
  noncomm_ring

private lemma alpha_curv_scalar_coef (α : ℝ) :
    -((1 - α) / 2 : ℝ) + ((1 - α) / 2 : ℝ) * ((1 - α) / 2 : ℝ) = -((1 - α ^ 2) / 4 : ℝ) := by
  ring

/-- Exact Shima–Koszul curvature formula for every `α : ℝ`, derived via `hasFDerivAt_ringInverse`:
`R^(α)_X(U, V)W = -((1 - α²)/4) • [T_U, T_V]W`. -/
theorem alpha_riemann_curvature_apply_eq (α : ℝ) (X : SPD n) (U V W : SymmMat n) :
    alphaRiemannCurvatureApply α X U V W =
      (-((1 - α ^ 2) / 4 : ℝ)) •
        endComm (tTensorEnd (spdInvSymm X) U) (tTensorEnd (spdInvSymm X) V) W := by
  unfold alphaRiemannCurvatureApply
  rw [gamma_alpha_deriv_antisymm_eq, CurvatureDecompositionPacket.endComm_smul_smul]
  simp only [LinearMap.smul_apply]
  rw [← add_smul, alpha_curv_scalar_coef]

/-- Linear endomorphism `R^(α)_X(U, V) : Module.End ℝ (SymmMat n)`. -/
def alphaRiemannCurvature (α : ℝ) (X : SPD n) (U V : SymmMat n) : Module.End ℝ (SymmMat n) where
  toFun := alphaRiemannCurvatureApply α X U V
  map_add' W₁ W₂ := by
    rw [alpha_riemann_curvature_apply_eq, alpha_riemann_curvature_apply_eq,
      alpha_riemann_curvature_apply_eq, map_add, smul_add]
  map_smul' r W := by
    rw [alpha_riemann_curvature_apply_eq, alpha_riemann_curvature_apply_eq, map_smul, smul_comm,
      RingHom.id_apply]

@[simp]
lemma alpha_riemann_curvature_apply (α : ℝ) (X : SPD n) (U V W : SymmMat n) :
    alphaRiemannCurvature α X U V W = alphaRiemannCurvatureApply α X U V W := rfl

theorem alpha_riemann_curvature_eq (α : ℝ) (X : SPD n) (U V : SymmMat n) :
    alphaRiemannCurvature α X U V =
      (-((1 - α ^ 2) / 4 : ℝ)) •
        endComm (tTensorEnd (spdInvSymm X) U) (tTensorEnd (spdInvSymm X) V) := by
  ext1 W
  exact alpha_riemann_curvature_apply_eq α X U V W

/-- Flatness of the exponential `+1`-connection `∇^(+1)` on `SPD n`. -/
theorem nabla_plus_one_flat (X : SPD n) (U V : SymmMat n) :
    alphaRiemannCurvature 1 X U V = 0 := by
  rw [alpha_riemann_curvature_eq]
  norm_num

/-- Fréchet proof (via `hasFDerivAt_ringInverse`) of the flatness of the mixture
`-1`-connection `∇^(-1) = T_{X⁻¹}` on `SPD n`. -/
theorem nabla_minus_one_flat (X : SPD n) (U V : SymmMat n) :
    alphaRiemannCurvature (-1) X U V = 0 := by
  rw [alpha_riemann_curvature_eq]
  norm_num

/-- **Shima–Koszul Levi–Civita Curvature Identity:**
`R^(0)_X(U, V) = -(1/4) • [T_U, T_V]`. -/
theorem levi_civita_curvature_eq_shima_koszul (X : SPD n) (U V : SymmMat n) :
    alphaRiemannCurvature 0 X U V =
      (-1 / 4 : ℝ) • endComm (tTensorEnd (spdInvSymm X) U) (tTensorEnd (spdInvSymm X) V) := by
  rw [alpha_riemann_curvature_eq]
  norm_num

/-- Genuine manifold `CurvatureDecompositionPacket (SymmMat n)` at `X : SPD n`, where
`Rnabla = R^(+1)_X = 0`, `RnablaStar = R^(-1)_X = 0`, and `Rzero = R^(0)_X`. -/
def spdCurvaturePacket (X : SPD n) : CurvatureDecompositionPacket (SymmMat n) where
  Rnabla := alphaRiemannCurvature 1 X
  RnablaStar := alphaRiemannCurvature (-1) X
  Rzero := alphaRiemannCurvature 0 X
  K U := (-1 / 2 : ℝ) • tTensorEnd (spdInvSymm X) U
  dK _ _ := 0
  curvature_sum U V := by
    rw [nabla_plus_one_flat, nabla_minus_one_flat, levi_civita_curvature_eq_shima_koszul,
      CurvatureDecompositionPacket.endComm_smul_smul, zero_add, smul_smul, smul_smul, ← add_smul]
    norm_num
  curvature_diff U V := by
    rw [nabla_plus_one_flat, nabla_minus_one_flat, sub_zero, smul_zero]

theorem spd_curvature_packet_dual_flat (X : SPD n) (U V : SymmMat n) :
    (spdCurvaturePacket X).Rnabla U V = 0 ∧ (spdCurvaturePacket X).RnablaStar U V = 0 :=
  ⟨nabla_plus_one_flat X U V, nabla_minus_one_flat X U V⟩

/-- The difference tensor of `spdCurvaturePacket X` matches the difference tensor of
`dualManifoldCurvaturePacket (spdDualConnectionManifold X)` and equals `tTensorEnd (spdInvSymm X)`. -/
theorem spd_curvature_packet_difference_eq_dual_manifold (X : SPD n) (U : SymmMat n) :
    (spdCurvaturePacket X).difference U =
      (dualManifoldCurvaturePacket (spdDualConnectionManifold X)).difference U ∧
    (spdCurvaturePacket X).difference U = tTensorEnd (spdInvSymm X) U := by
  have h1 : (spdCurvaturePacket X).difference U = tTensorEnd (spdInvSymm X) U := by
    simp [spdCurvaturePacket, CurvatureDecompositionPacket.difference, smul_smul]
    rw [show (2 : ℝ) * (-1 / 2) = -1 by norm_num, neg_one_smul, neg_neg]
  have h2 : (dualManifoldCurvaturePacket (spdDualConnectionManifold X)).difference U =
      tTensorEnd (spdInvSymm X) U := by
    ext W
    simp [dualManifoldCurvaturePacket, affineCurvatureDecompositionPacket,
      CurvatureDecompositionPacket.difference, skewConnTensor, connEnd]
  exact ⟨h1.trans h2.symm, h1⟩

/-- Bridge to `Statistical.CurvatureDecompositionPacket.dual_flat_curvature_difference` and
`EguchiMetricsAndDualFlatCurvature.dualManifoldCurvaturePacket`:
dual flatness of `(spdCurvaturePacket X)` yields `R^(0)_X(U, V) = -(1/4) • [D_U, D_V]`. -/
theorem spd_curvature_packet_shima_koszul_bridge (X : SPD n) (U V : SymmMat n) :
    alphaRiemannCurvature 0 X U V =
      (-1 / 4 : ℝ) • endComm
        ((dualManifoldCurvaturePacket (spdDualConnectionManifold X)).difference U)
        ((dualManifoldCurvaturePacket (spdDualConnectionManifold X)).difference V) := by
  have hflat := (spdCurvaturePacket X).dual_flat_curvature_difference
    (spd_curvature_packet_dual_flat X) U V
  have hU := (spd_curvature_packet_difference_eq_dual_manifold X U).1
  have hV := (spd_curvature_packet_difference_eq_dual_manifold X V).1
  change (spdCurvaturePacket X).Rzero U V = _
  rwa [← hU, ← hV]

/-- Riemann curvature tensor `R_X(U, V)W = -(1/4) [[U, V]_Y, W]_Y` on `SymmMat n`. -/
def riemannCurvature (X : SPD n) (U V W : SymmMat n) : SymmMat n :=
  alphaRiemannCurvature 0 X U V W

/-- Identification of the Levi–Civita Riemann curvature with the Cartan Lie triple product:
`R_X(U, V)W = -(1/4) • [[U, V]_Y, W]_Y`. -/
theorem riemann_curvature_eq_cartan_triple (X : SPD n) (U V W : SymmMat n) :
    riemannCurvature X U V W = (-1 / 4 : ℝ) • cartanTriple (spdInvSymm X) U V W := by
  unfold riemannCurvature
  rw [levi_civita_curvature_eq_shima_koszul, LinearMap.smul_apply,
    end_comm_t_tensor_eq_cartan_triple]

end ShimaKoszulAndLieTriple

/-! ### 4. Bianchi Identity, `GL(n, ℝ)`-Equivariance, and Non-Positive Sectional Curvature -/

section CurvatureIdentities

variable {n : ℕ}

theorem riemann_curvature_skew (X : SPD n) (U V W : SymmMat n) :
    riemannCurvature X U V W = -riemannCurvature X V U W := by
  rw [riemann_curvature_eq_cartan_triple, riemann_curvature_eq_cartan_triple]
  change (-1 / 4 : ℝ) • (symmMatLieTripleSystem (spdInvSymm X)).triple U V W =
    -((-1 / 4 : ℝ) • (symmMatLieTripleSystem (spdInvSymm X)).triple V U W)
  rw [(symmMatLieTripleSystem (spdInvSymm X)).skew₁ U V W, smul_neg]

/-- **First Bianchi Identity** on the SPD cone:
`R_X(U, V)W + R_X(V, W)U + R_X(W, U)V = 0`. -/
theorem first_bianchi_identity (X : SPD n) (U V W : SymmMat n) :
    riemannCurvature X U V W + riemannCurvature X V W U + riemannCurvature X W U V = 0 := by
  rw [riemann_curvature_eq_cartan_triple, riemann_curvature_eq_cartan_triple,
    riemann_curvature_eq_cartan_triple, ← smul_add, ← smul_add]
  have hjac :
      cartanTriple (spdInvSymm X) U V W + cartanTriple (spdInvSymm X) V W U +
        cartanTriple (spdInvSymm X) W U V = 0 := by
    ext1
    change (cartanTriple (spdInvSymm X) U V W).1 +
        (cartanTriple (spdInvSymm X) V W U).1 +
        (cartanTriple (spdInvSymm X) W U V).1 = 0
    simp only [cartan_triple_val]
    noncomm_ring
  rw [hjac, smul_zero]

private lemma gl_congr_isSymm (g : GL (Fin n) ℝ) (U : SymmMat n) :
    (g.val * U.1 * g.valᵀ).IsSymm := by
  change (g.val * U.1 * g.valᵀ)ᵀ = g.val * U.1 * g.valᵀ
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, U.2.eq, mul_assoc]

/-- Congruence action of `GL(n, ℝ)` on `SymmMat n`: `g · U = g U gᵀ`. -/
def glCongrSymm (g : GL (Fin n) ℝ) (U : SymmMat n) : SymmMat n :=
  ⟨g.val * U.1 * g.valᵀ, gl_congr_isSymm g U⟩

@[simp]
lemma gl_congr_symm_val (g : GL (Fin n) ℝ) (U : SymmMat n) :
    (glCongrSymm g U).1 = g.val * U.1 * g.valᵀ := rfl

private lemma gl_congr_posDef (g : GL (Fin n) ℝ) (X : SPD n) :
    (g.val * X.mat * g.valᵀ).PosDef := by
  have hu : IsUnit g.valᵀ := by
    refine ⟨⟨g.valᵀ, (g⁻¹.val)ᵀ, ?_, ?_⟩, rfl⟩
    · rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]
    · rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
  have hmul : g.val * X.mat * g.valᵀ = (g.valᵀ)ᴴ * X.mat * g.valᵀ := by
    rw [show (g.valᵀ)ᴴ = (g.valᵀ)ᵀ from rfl, Matrix.transpose_transpose]
  rw [hmul]
  exact X.pos.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hu)

/-- Congruence action of `GL(n, ℝ)` on `SPD n`: `g · X = g X gᵀ`. -/
def glCongrSPD (g : GL (Fin n) ℝ) (X : SPD n) : SPD n where
  mat := g.val * X.mat * g.valᵀ
  symm := gl_congr_isSymm g ⟨X.mat, X.symm⟩
  pos := gl_congr_posDef g X

@[simp]
lemma gl_congr_spd_mat (g : GL (Fin n) ℝ) (X : SPD n) :
    (glCongrSPD g X).mat = g.val * X.mat * g.valᵀ := rfl

/-- Exact inverse formula under `GL(n, ℝ)` congruence: `(g X gᵀ)⁻¹ = (g⁻¹)ᵀ X⁻¹ g⁻¹`. -/
theorem gl_congr_spd_inv (g : GL (Fin n) ℝ) (X : SPD n) :
    (glCongrSPD g X).mat⁻¹ = (g⁻¹.val)ᵀ * X.mat⁻¹ * g⁻¹.val := by
  have hL : ((g⁻¹.val)ᵀ * X.mat⁻¹ * g⁻¹.val) * (g.val * X.mat * g.valᵀ) = 1 := by
    have hXinv : X.mat⁻¹ * X.mat = 1 :=
      Matrix.nonsing_inv_mul X.mat (isUnit_iff_ne_zero.mpr X.det_ne_zero)
    have hgL : g⁻¹.val * g.val = 1 := Units.inv_mul g
    have hgLT : (g⁻¹.val)ᵀ * g.valᵀ = 1 := by
      rw [← Matrix.transpose_mul, Units.mul_inv g, Matrix.transpose_one]
    calc
      ((g⁻¹.val)ᵀ * X.mat⁻¹ * g⁻¹.val) * (g.val * X.mat * g.valᵀ)
          = (g⁻¹.val)ᵀ * (X.mat⁻¹ * (g⁻¹.val * g.val) * X.mat) * g.valᵀ := by noncomm_ring
      _ = (g⁻¹.val)ᵀ * (X.mat⁻¹ * X.mat) * g.valᵀ := by rw [hgL, mul_one]
      _ = (g⁻¹.val)ᵀ * g.valᵀ := by rw [hXinv, mul_one]
      _ = 1 := hgLT
  exact Matrix.inv_eq_left_inv hL

/-- Exact `GL(n, ℝ)`-congruence invariance of the Amari–Chentsov skewness tensor. -/
theorem skewness_tensor_gl_congr_invariant (g : GL (Fin n) ℝ) (X : SPD n) (U V W : SymmMat n) :
    skewnessTensor (glCongrSPD g X)
        (glCongrSymm g U).1 (glCongrSymm g V).1 (glCongrSymm g W).1 =
      skewnessTensor X U.1 V.1 W.1 := by
  unfold skewnessTensor skewnessTensorRaw
  rw [gl_congr_spd_inv, gl_congr_symm_val, gl_congr_symm_val, gl_congr_symm_val]
  have hgL : g⁻¹.val * g.val = 1 := Units.inv_mul g
  have hgLT : g.valᵀ * (g⁻¹.val)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, hgL, Matrix.transpose_one]
  have h1 :
      ((g⁻¹.val)ᵀ * X.mat⁻¹ * g⁻¹.val) * (g.val * U.1 * g.valᵀ) *
        ((g⁻¹.val)ᵀ * X.mat⁻¹ * g⁻¹.val) * (g.val * V.1 * g.valᵀ) *
        ((g⁻¹.val)ᵀ * X.mat⁻¹ * g⁻¹.val) * (g.val * W.1 * g.valᵀ) =
      (g⁻¹.val)ᵀ * (X.mat⁻¹ * U.1 * X.mat⁻¹ * V.1 * X.mat⁻¹ * W.1) * g.valᵀ := by
    calc
      ((g⁻¹.val)ᵀ * X.mat⁻¹ * g⁻¹.val) * (g.val * U.1 * g.valᵀ) *
          ((g⁻¹.val)ᵀ * X.mat⁻¹ * g⁻¹.val) * (g.val * V.1 * g.valᵀ) *
          ((g⁻¹.val)ᵀ * X.mat⁻¹ * g⁻¹.val) * (g.val * W.1 * g.valᵀ)
          = (g⁻¹.val)ᵀ * X.mat⁻¹ * (g⁻¹.val * g.val) * U.1 * (g.valᵀ * (g⁻¹.val)ᵀ) *
              X.mat⁻¹ * (g⁻¹.val * g.val) * V.1 * (g.valᵀ * (g⁻¹.val)ᵀ) *
              X.mat⁻¹ * (g⁻¹.val * g.val) * W.1 * g.valᵀ := by noncomm_ring
      _ = (g⁻¹.val)ᵀ * (X.mat⁻¹ * U.1 * X.mat⁻¹ * V.1 * X.mat⁻¹ * W.1) * g.valᵀ := by
          rw [hgL, hgLT]; noncomm_ring
  have h2 :
      ((g⁻¹.val)ᵀ * X.mat⁻¹ * g⁻¹.val) * (g.val * V.1 * g.valᵀ) *
        ((g⁻¹.val)ᵀ * X.mat⁻¹ * g⁻¹.val) * (g.val * U.1 * g.valᵀ) *
        ((g⁻¹.val)ᵀ * X.mat⁻¹ * g⁻¹.val) * (g.val * W.1 * g.valᵀ) =
      (g⁻¹.val)ᵀ * (X.mat⁻¹ * V.1 * X.mat⁻¹ * U.1 * X.mat⁻¹ * W.1) * g.valᵀ := by
    calc
      ((g⁻¹.val)ᵀ * X.mat⁻¹ * g⁻¹.val) * (g.val * V.1 * g.valᵀ) *
          ((g⁻¹.val)ᵀ * X.mat⁻¹ * g⁻¹.val) * (g.val * U.1 * g.valᵀ) *
          ((g⁻¹.val)ᵀ * X.mat⁻¹ * g⁻¹.val) * (g.val * W.1 * g.valᵀ)
          = (g⁻¹.val)ᵀ * X.mat⁻¹ * (g⁻¹.val * g.val) * V.1 * (g.valᵀ * (g⁻¹.val)ᵀ) *
              X.mat⁻¹ * (g⁻¹.val * g.val) * U.1 * (g.valᵀ * (g⁻¹.val)ᵀ) *
              X.mat⁻¹ * (g⁻¹.val * g.val) * W.1 * g.valᵀ := by noncomm_ring
      _ = (g⁻¹.val)ᵀ * (X.mat⁻¹ * V.1 * X.mat⁻¹ * U.1 * X.mat⁻¹ * W.1) * g.valᵀ := by
          rw [hgL, hgLT]; noncomm_ring
  change -Matrix.trace (
    ((g⁻¹.val)ᵀ * X.mat⁻¹ * g⁻¹.val) * (g.val * U.1 * g.valᵀ) *
      ((g⁻¹.val)ᵀ * X.mat⁻¹ * g⁻¹.val) * (g.val * V.1 * g.valᵀ) *
      ((g⁻¹.val)ᵀ * X.mat⁻¹ * g⁻¹.val) * (g.val * W.1 * g.valᵀ) +
    ((g⁻¹.val)ᵀ * X.mat⁻¹ * g⁻¹.val) * (g.val * V.1 * g.valᵀ) *
      ((g⁻¹.val)ᵀ * X.mat⁻¹ * g⁻¹.val) * (g.val * U.1 * g.valᵀ) *
      ((g⁻¹.val)ᵀ * X.mat⁻¹ * g⁻¹.val) * (g.val * W.1 * g.valᵀ)) =
    -Matrix.trace (X.mat⁻¹ * U.1 * X.mat⁻¹ * V.1 * X.mat⁻¹ * W.1 +
      X.mat⁻¹ * V.1 * X.mat⁻¹ * U.1 * X.mat⁻¹ * W.1)
  rw [h1, h2, ← Matrix.add_mul, ← Matrix.mul_add]
  congr 1
  rw [Matrix.trace_mul_cycle, hgLT, one_mul]

/-- Exact `GL(n, ℝ)`-congruence equivariance of the `(1, 2)` tensor `tTensor`. -/
theorem t_tensor_gl_congr_equivariant (g : GL (Fin n) ℝ) (X : SPD n) (U V : SymmMat n) :
    tTensor (spdInvSymm (glCongrSPD g X)) (glCongrSymm g U) (glCongrSymm g V) =
      glCongrSymm g (tTensor (spdInvSymm X) U V) := by
  ext1
  simp only [t_tensor_val, spd_inv_symm_val, gl_congr_symm_val, gl_congr_spd_inv]
  have hgLT : g.valᵀ * (g⁻¹.val)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, Units.inv_mul g, Matrix.transpose_one]
  have hgL : g⁻¹.val * g.val = 1 := Units.inv_mul g
  calc
    -((g.val * U.1 * g.valᵀ) * ((g⁻¹.val)ᵀ * X.mat⁻¹ * g⁻¹.val) * (g.val * V.1 * g.valᵀ) +
        (g.val * V.1 * g.valᵀ) * ((g⁻¹.val)ᵀ * X.mat⁻¹ * g⁻¹.val) * (g.val * U.1 * g.valᵀ))
        = -(g.val * U.1 * (g.valᵀ * (g⁻¹.val)ᵀ) * X.mat⁻¹ * (g⁻¹.val * g.val) * V.1 * g.valᵀ +
            g.val * V.1 * (g.valᵀ * (g⁻¹.val)ᵀ) * X.mat⁻¹ * (g⁻¹.val * g.val) * U.1 * g.valᵀ) := by
          noncomm_ring
    _ = g.val * -(U.1 * X.mat⁻¹ * V.1 + V.1 * X.mat⁻¹ * U.1) * g.valᵀ := by
          rw [hgLT, hgL]; noncomm_ring

/-- Exact `GL(n, ℝ)`-congruence equivariance of the Cartan Lie triple product. -/
theorem cartan_triple_gl_congr_equivariant (g : GL (Fin n) ℝ) (X : SPD n) (U V W : SymmMat n) :
    cartanTriple (spdInvSymm (glCongrSPD g X))
        (glCongrSymm g U) (glCongrSymm g V) (glCongrSymm g W) =
      glCongrSymm g (cartanTriple (spdInvSymm X) U V W) := by
  ext1
  simp only [cartan_triple_val, spd_inv_symm_val, gl_congr_symm_val, gl_congr_spd_inv]
  have hgLT : g.valᵀ * (g⁻¹.val)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, Units.inv_mul g, Matrix.transpose_one]
  have hgL : g⁻¹.val * g.val = 1 := Units.inv_mul g
  have hcomm :
      (g.val * U.1 * g.valᵀ) * ((g⁻¹.val)ᵀ * X.mat⁻¹ * g⁻¹.val) * (g.val * V.1 * g.valᵀ) -
        (g.val * V.1 * g.valᵀ) * ((g⁻¹.val)ᵀ * X.mat⁻¹ * g⁻¹.val) * (g.val * U.1 * g.valᵀ) =
      g.val * (U.1 * X.mat⁻¹ * V.1 - V.1 * X.mat⁻¹ * U.1) * g.valᵀ := by
    calc
      (g.val * U.1 * g.valᵀ) * ((g⁻¹.val)ᵀ * X.mat⁻¹ * g⁻¹.val) * (g.val * V.1 * g.valᵀ) -
          (g.val * V.1 * g.valᵀ) * ((g⁻¹.val)ᵀ * X.mat⁻¹ * g⁻¹.val) * (g.val * U.1 * g.valᵀ)
          = g.val * U.1 * (g.valᵀ * (g⁻¹.val)ᵀ) * X.mat⁻¹ * (g⁻¹.val * g.val) * V.1 * g.valᵀ -
              g.val * V.1 * (g.valᵀ * (g⁻¹.val)ᵀ) * X.mat⁻¹ * (g⁻¹.val * g.val) * U.1 * g.valᵀ := by
            noncomm_ring
      _ = g.val * (U.1 * X.mat⁻¹ * V.1 - V.1 * X.mat⁻¹ * U.1) * g.valᵀ := by
            rw [hgLT, hgL]; noncomm_ring
  rw [hcomm]
  set C := U.1 * X.mat⁻¹ * V.1 - V.1 * X.mat⁻¹ * U.1
  calc
    (g.val * C * g.valᵀ) * ((g⁻¹.val)ᵀ * X.mat⁻¹ * g⁻¹.val) * (g.val * W.1 * g.valᵀ) -
        (g.val * W.1 * g.valᵀ) * ((g⁻¹.val)ᵀ * X.mat⁻¹ * g⁻¹.val) * (g.val * C * g.valᵀ)
        = g.val * C * (g.valᵀ * (g⁻¹.val)ᵀ) * X.mat⁻¹ * (g⁻¹.val * g.val) * W.1 * g.valᵀ -
            g.val * W.1 * (g.valᵀ * (g⁻¹.val)ᵀ) * X.mat⁻¹ * (g⁻¹.val * g.val) * C * g.valᵀ := by
          noncomm_ring
    _ = g.val * (C * X.mat⁻¹ * W.1 - W.1 * X.mat⁻¹ * C) * g.valᵀ := by
          rw [hgLT, hgL]; noncomm_ring

/-- **Exact `GL(n, ℝ)`-Congruence Equivariance of the Riemann Curvature Tensor:**
`R_{g X gᵀ}(g U gᵀ, g V gᵀ)(g W gᵀ) = g R_X(U, V)W gᵀ`. -/
theorem riemann_curvature_gl_congr_equivariant (g : GL (Fin n) ℝ) (X : SPD n)
    (U V W : SymmMat n) :
    riemannCurvature (glCongrSPD g X)
        (glCongrSymm g U) (glCongrSymm g V) (glCongrSymm g W) =
      glCongrSymm g (riemannCurvature X U V W) := by
  rw [riemann_curvature_eq_cartan_triple, riemann_curvature_eq_cartan_triple,
    cartan_triple_gl_congr_equivariant]
  ext1
  change ((-1 / 4 : ℝ) • (glCongrSymm g (cartanTriple (spdInvSymm X) U V W)).1) =
    (glCongrSymm g ((-1 / 4 : ℝ) • cartanTriple (spdInvSymm X) U V W)).1
  simp only [gl_congr_symm_val]
  change (-1 / 4 : ℝ) • (g.val * (cartanTriple (spdInvSymm X) U V W).1 * g.valᵀ) =
    g.val * ((-1 / 4 : ℝ) • (cartanTriple (spdInvSymm X) U V W).1) * g.valᵀ
  simp only [Matrix.smul_mul, Matrix.mul_smul]

/-- Exact `GL(n, ℝ)`-congruence invariance of the Dikin metric `coneHessianMetric 1`. -/
theorem dikin_metric_gl_congr_invariant (g : GL (Fin n) ℝ) (X : SPD n) (U V : SymmMat n) :
    coneHessianMetric 1 (glCongrSPD g X) (glCongrSymm g U).1 (glCongrSymm g V).1 =
      coneHessianMetric 1 X U.1 V.1 := by
  unfold coneHessianMetric
  rw [gl_congr_spd_inv, gl_congr_symm_val, gl_congr_symm_val]
  have hgL : g⁻¹.val * g.val = 1 := Units.inv_mul g
  have hgLT : g.valᵀ * (g⁻¹.val)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, hgL, Matrix.transpose_one]
  have hinner :
      ((g⁻¹.val)ᵀ * X.mat⁻¹ * g⁻¹.val) * (g.val * U.1 * g.valᵀ) *
        ((g⁻¹.val)ᵀ * X.mat⁻¹ * g⁻¹.val) * (g.val * V.1 * g.valᵀ) =
      (g⁻¹.val)ᵀ * (X.mat⁻¹ * U.1 * X.mat⁻¹ * V.1) * g.valᵀ := by
    calc
      ((g⁻¹.val)ᵀ * X.mat⁻¹ * g⁻¹.val) * (g.val * U.1 * g.valᵀ) *
          ((g⁻¹.val)ᵀ * X.mat⁻¹ * g⁻¹.val) * (g.val * V.1 * g.valᵀ)
          = (g⁻¹.val)ᵀ * X.mat⁻¹ * (g⁻¹.val * g.val) * U.1 * (g.valᵀ * (g⁻¹.val)ᵀ) *
              X.mat⁻¹ * (g⁻¹.val * g.val) * V.1 * g.valᵀ := by noncomm_ring
      _ = (g⁻¹.val)ᵀ * (X.mat⁻¹ * U.1 * X.mat⁻¹ * V.1) * g.valᵀ := by
          rw [hgL, hgLT]; noncomm_ring
  change 1 * Matrix.trace (
    ((g⁻¹.val)ᵀ * X.mat⁻¹ * g⁻¹.val) * (g.val * U.1 * g.valᵀ) *
      ((g⁻¹.val)ᵀ * X.mat⁻¹ * g⁻¹.val) * (g.val * V.1 * g.valᵀ)) =
    1 * Matrix.trace (X.mat⁻¹ * U.1 * X.mat⁻¹ * V.1)
  congr 1
  rw [hinner, Matrix.trace_mul_cycle, ← mul_assoc, hgLT, one_mul]

/-- Squared Frobenius norm `‖A‖_F² = ∑ i, ∑ j, (A i j)²`. -/
def frobeniusNormSq (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, (A i j) ^ 2

theorem frobenius_norm_sq_eq_trace_transpose_mul (A : Matrix (Fin n) (Fin n) ℝ) :
    frobeniusNormSq A = Matrix.trace (Aᵀ * A) := by
  unfold frobeniusNormSq
  dsimp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [sq]

theorem frobenius_norm_sq_nonneg (A : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ frobeniusNormSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem frobenius_norm_sq_eq_zero_iff (A : Matrix (Fin n) (Fin n) ℝ) :
    frobeniusNormSq A = 0 ↔ A = 0 := by
  unfold frobeniusNormSq
  constructor
  · intro h
    ext i j
    have hi := (Finset.sum_eq_zero_iff_of_nonneg
      (fun k _ => Finset.sum_nonneg (fun l _ => sq_nonneg (A k l)))).mp h i (Finset.mem_univ i)
    have hj := (Finset.sum_eq_zero_iff_of_nonneg
      (fun l _ => sq_nonneg (A i l))).mp hi j (Finset.mem_univ j)
    exact sq_eq_zero_iff.mp hj
  · intro h
    subst h
    simp

/-- Trace formula for sectional curvature at the identity `I`:
`g_I(R_I(U, V)V, U) = (1/4) Tr([U, V]²)`. -/
theorem sectional_curvature_at_identity_trace (U V : SymmMat n) :
    coneHessianMetric 1 (SPD.identity n)
        (riemannCurvature (SPD.identity n) U V V).1 U.1 =
      (1 / 4 : ℝ) * Matrix.trace ((U.1 * V.1 - V.1 * U.1) * (U.1 * V.1 - V.1 * U.1)) := by
  rw [riemann_curvature_eq_cartan_triple]
  unfold coneHessianMetric
  have hIinv : (SPD.identity n).mat⁻¹ = (1 : Matrix (Fin n) (Fin n) ℝ) := by
    simp [SPD.identity_mat]
  change 1 * Matrix.trace ((SPD.identity n).mat⁻¹ *
      ((-1 / 4 : ℝ) • (cartanTriple (spdInvSymm (SPD.identity n)) U V V).1) *
      (SPD.identity n).mat⁻¹ * U.1) = _
  simp only [cartan_triple_val, spd_inv_symm_val, hIinv, one_mul, mul_one]
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  set C := U.1 * V.1 - V.1 * U.1
  have h1 : (C * V.1 - V.1 * C) * U.1 = C * (V.1 * U.1) - (V.1 * C) * U.1 := by noncomm_ring
  have htr : Matrix.trace ((C * V.1 - V.1 * C) * U.1) = -Matrix.trace (C * C) := by
    rw [h1, Matrix.trace_sub, Matrix.trace_mul_comm (V.1 * C) U.1]
    have h2 : U.1 * (V.1 * C) = (U.1 * V.1) * C := by noncomm_ring
    rw [h2, Matrix.trace_mul_comm (U.1 * V.1) C, ← Matrix.trace_sub, ← Matrix.mul_sub]
    have h3 : C * (V.1 * U.1 - U.1 * V.1) = -(C * C) := by
      dsimp [C]
      noncomm_ring
    rw [h3, Matrix.trace_neg]
  rw [htr]
  ring

/-- **Non-Positive Sectional Curvature at `I` (Frobenius Norm Formula):**
`g_I(R_I(U, V)V, U) = -(1/4) ‖[U, V]‖_F²`. -/
theorem sectional_curvature_at_identity_frobenius (U V : SymmMat n) :
    coneHessianMetric 1 (SPD.identity n)
        (riemannCurvature (SPD.identity n) U V V).1 U.1 =
      -(1 / 4 : ℝ) * frobeniusNormSq (U.1 * V.1 - V.1 * U.1) := by
  rw [sectional_curvature_at_identity_trace, frobenius_norm_sq_eq_trace_transpose_mul]
  have hC : (U.1 * V.1 - V.1 * U.1)ᵀ = -(U.1 * V.1 - V.1 * U.1) := by
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, U.2.eq, V.2.eq]
    noncomm_ring
  rw [hC, Matrix.neg_mul, Matrix.trace_neg]
  ring

/-- Non-positivity of sectional curvature at the identity `I`:
`g_I(R_I(U, V)V, U) ≤ 0`. -/
theorem sectional_curvature_at_identity_nonpos (U V : SymmMat n) :
    coneHessianMetric 1 (SPD.identity n)
        (riemannCurvature (SPD.identity n) U V V).1 U.1 ≤ 0 := by
  rw [sectional_curvature_at_identity_frobenius]
  have hsq : 0 ≤ frobeniusNormSq (U.1 * V.1 - V.1 * U.1) := frobenius_norm_sq_nonneg _
  linarith

/-- **General `SPD n` Non-Positive Sectional Curvature Theorem:**
for every `X ∈ SPD(n)` and `U, V ∈ SymmMat n`, `g_X(R_X(U, V)V, U) ≤ 0`. -/
theorem sectional_curvature_spd_nonpos (X : SPD n) (U V : SymmMat n) :
    coneHessianMetric 1 X (riemannCurvature X U V V).1 U.1 ≤ 0 := by
  let S : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt X.mat⁻¹
  have hXnonneg : 0 ≤ X.mat⁻¹ := X.pos.inv.posSemidef.nonneg
  have hSunit : IsUnit S := (CFC.isUnit_sqrt_iff X.mat⁻¹ hXnonneg).2 X.pos.inv.isUnit
  have hSsymm : Sᵀ = S := (CFC.sqrt_nonneg X.mat⁻¹).posSemidef.isHermitian
  have hSsq : S * S = X.mat⁻¹ := CFC.sqrt_mul_sqrt_self X.mat⁻¹ hXnonneg
  rcases hSunit with ⟨gS, hgS⟩
  have hCongrX : glCongrSPD gS X = SPD.identity n := by
    ext1
    rw [gl_congr_spd_mat, SPD.identity_mat, hgS, hSsymm]
    have hXinv : X.mat * X.mat⁻¹ = 1 :=
      Matrix.mul_nonsing_inv X.mat (isUnit_iff_ne_zero.mpr X.det_ne_zero)
    have hXinvL : X.mat⁻¹ * X.mat = 1 :=
      Matrix.nonsing_inv_mul X.mat (isUnit_iff_ne_zero.mpr X.det_ne_zero)
    have hScomm : S * X.mat = X.mat * S := by
      have hSXinv : S * X.mat⁻¹ = X.mat⁻¹ * S := by
        rw [← hSsq]
        noncomm_ring
      calc
        S * X.mat = X.mat * (X.mat⁻¹ * S * X.mat) := by
            rw [← mul_assoc, ← mul_assoc, hXinv, one_mul]
        _ = X.mat * (S * X.mat⁻¹ * X.mat) := by rw [hSXinv]
        _ = X.mat * S := by rw [mul_assoc, hXinvL, mul_one]
    calc
      S * X.mat * S = X.mat * (S * S) := by rw [hScomm, mul_assoc]
      _ = X.mat * X.mat⁻¹ := by rw [hSsq]
      _ = 1 := hXinv
  have hEquiv := dikin_metric_gl_congr_invariant gS X (riemannCurvature X U V V) U
  rw [← riemann_curvature_gl_congr_equivariant gS X U V V, hCongrX] at hEquiv
  rw [← hEquiv]
  exact sectional_curvature_at_identity_nonpos (glCongrSymm gS U) (glCongrSymm gS V)

/-- Explicit `2 × 2` non-commuting symmetric witness with strictly negative sectional curvature:
`U₂ = diag(1, -1)`, `V₂ = [[0, 1], [1, 0]]`, `[U₂, V₂] ≠ 0`, and `g_I(R_I(U₂, V₂)V₂, U₂) = -2 < 0`. -/
theorem sectional_curvature_strict_neg_witness_mat2 :
    ∃ U V : SymmMat 2,
      U.1 * V.1 ≠ V.1 * U.1 ∧
      coneHessianMetric 1 (SPD.identity 2)
        (riemannCurvature (SPD.identity 2) U V V).1 U.1 = -2 ∧
      coneHessianMetric 1 (SPD.identity 2)
        (riemannCurvature (SPD.identity 2) U V V).1 U.1 < 0 := by
  have hU_symm : (!![(1 : ℝ), 0; 0, -1]).IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hV_symm : (!![(0 : ℝ), 1; 1, 0]).IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  let U : SymmMat 2 := ⟨!![1, 0; 0, -1], hU_symm⟩
  let V : SymmMat 2 := ⟨!![0, 1; 1, 0], hV_symm⟩
  refine ⟨U, V, ?_, ?_, ?_⟩
  · intro h
    have h01 := congr_fun (congr_fun h 0) 1
    norm_num [U, V, Matrix.mul_apply, Fin.sum_univ_two] at h01
  · rw [sectional_curvature_at_identity_frobenius]
    have hcomm : U.1 * V.1 - V.1 * U.1 = !![(0 : ℝ), 2; -2, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [U, V, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hcomm]
    unfold frobeniusNormSq
    simp only [Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  · rw [sectional_curvature_at_identity_frobenius]
    have hcomm : U.1 * V.1 - V.1 * U.1 = !![(0 : ℝ), 2; -2, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [U, V, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hcomm]
    unfold frobeniusNormSq
    simp only [Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num

/-! ### 5. Explicit Trap T16 Non-Commutativity Witnesses -/

/-- Explicit Trap T16 non-commutativity witness on `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem mat2_real_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A :=
  SymmetricConeCayleyLegendre.matrix2_real_noncomm_witness

/-- Explicit Trap T16 non-commutativity witness on `Matrix (Fin n) (Fin n) ℝ` for every `n ≥ 2`. -/
theorem matrix_n_real_noncomm_witness {n : ℕ} (hn : 2 ≤ n) :
    ∃ A B : Matrix (Fin n) (Fin n) ℝ, A * B ≠ B * A := by
  let i0 : Fin n := ⟨0, lt_of_lt_of_le (by norm_num) hn⟩
  let i1 : Fin n := ⟨1, lt_of_lt_of_le (by norm_num) hn⟩
  have h01 : i0 ≠ i1 := by
    intro h
    have := congrArg Fin.val h
    simp [i0, i1] at this
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => if i = i0 ∧ j = i1 then 1 else 0
  let B : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => if i = i1 ∧ j = i0 then 1 else 0
  refine ⟨A, B, ?_⟩
  intro h
  have h00 := congr_fun (congr_fun h i0) i0
  have hAB : (A * B) i0 i0 = 1 := by
    simp [A, B, Matrix.mul_apply]
  have hBA : (B * A) i0 i0 = 0 := by
    simp [A, B, Matrix.mul_apply, h01]
  rw [hAB, hBA] at h00
  exact one_ne_zero h00

end CurvatureIdentities

end InfoGeometry.PureMath.HessianCurvatureJordan

end noncomputable section
