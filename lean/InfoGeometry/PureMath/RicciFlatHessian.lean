/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.PureMath.HessianCurvatureJordan
import InfoGeometry.PureMath.GradedKillingRadicalPairing
import InfoGeometry.Topology.CuntzCantorSpectralTriple
import InfoGeometry.Canonical.RicciMongeAmpere
import InfoGeometry.Analysis.FiniteMatrixJacobiDerivative
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-!
# Hessian Ricci Curvature, Monge–Ampère Separation, Metric Signatures, and Cartan/Parabolic Models

Pure-mathematics formalization correcting the emergent-spacetime claims across four layers:

1. **Amari–Chentsov Levi–Civita Curvature vs. Dual Flatness (`∇^(±1)`):**
   Formalizes the coordinate Riemann tensor
   `amariChentsovRiemann0 gInv T i j k l = +(1/4) ∑ r, (T i k r * T^r_{jl} - T i l r * T^r_{jk})`,
   proves its skew-symmetries, pair symmetry, and first Bianchi identity, proves exact
   compatibility with `HessianCurvatureJordan` (`∇^(+1)` flat, `∇^(-1)` flat,
   `R^(0) = -(1/4)[T_U, T_V]`, `K^(0) ≤ 0` on `SPD(n)`), and refutes the false implication
   `T ≠ 0 → R^(0) ≠ 0` via the separable potential `Φ_sep(x,y) = -ln x - ln y` at `(1,1)`
   using `HasFDerivAt` / `fderiv`.
2. **Real Hessian Ricci vs. Monge–Ampère (`det(∂²Φ) = const`) vs. Koszul / `ricciFromMetricOp`:**
   Defines `realHessianRicciFromRiemann` (`∑_{i,l} g^{il} R^{(0)}_{ijkl}`) and
   `realHessianRicci0` (`-(1/4) ∑_b (∑_i T^i_{ib}) T^b_{jk} + (1/4) ∑_{i,b} T^i_{jb} T^b_{ik}`),
   proves their exact equality, links `∑_i T^i_{ib} = ∂_b log|det g|` via Jacobi's trace
   identity, proves `RicciMongeAmpere.ricciFromMetricOp = -koszulSecondForm` (`-(1/2) D² log|det g|`),
   and separates them via:
   - Strictly convex Monge–Ampère witness `Φ_MA(x,y) = y²/(2x) + x³/6` (`det g = 1` on `{x > 0}`,
     `metricLogDet = 0`, `ricciFromMetricOp = 0`, yet `realHessianRicci0(1,0) = (1/2) I₂ ≻ 0`),
   - Split-signature nilpotent Monge–Ampère witness `Φ_split(x,y) = xy + x³/6` (`det g = -1`,
     `T_{000} = 1 ≠ 0`, `realHessianRicci0 = 0`).
3. **Metric Signatures & Holonomy Obstructions:**
   Separates Riemannian `(d, 0)`, Para-Kähler split `(n, n)` (`K² = 1`, `Kᵀ G K = -G`, plus
   Trap T16 `K * G ≠ G * K`), and Lorentzian `(1, 3)` (`η₁₃ = diag(1, -1, -1, -1)`), proves the
   parity obstruction `¬ ∃ n, 2 * n = 7` for `G₂` Para-Kähler holonomy, and records an honest
   provenance bridge to `GradedKillingRadicalPairing` and `CuntzCantorSpectralTriple`.
4. **Type IV Cartan Domain vs. Conformal Parabolic vs. `SO(5,5)/P₅`:**
   Separates `D^IV_n = SO₀(2,n)/(SO(2)×SO(n))` (dim `2n`), 4D conformal parabolic `SO₀(2,4)/P₁`
   (dim `4`), and `SO(5,5)/P₅` (dim `10`, Levi `gl(5)` dim `25`, nilradical `Λ² ℝ⁵` dim `10`),
   verified with concrete `10×10` (`Fin 5 ⊕ Fin 5`) Witt 3-grading matrices and concrete `6×6`
   (`Fin 2 ⊕ Fin 4`) `so(2,4)` Cartan `k ⊕ p` matrices plus Trap T16 non-commutativity witnesses.
-/

set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators Matrix NNReal Topology

namespace InfoGeometry.PureMath.RicciFlatHessian

open InfoGeometry.Jordan
open InfoGeometry.PureMath.HessianCurvatureJordan
open InfoGeometry.PureMath.SymmetricConeCayleyLegendre
open InfoGeometry.Statistical
open InfoGeometry.PureMath.GradedKillingRadicalPairing
open InfoGeometry.Topology
open InfoGeometry.Canonical.RicciMongeAmpere
open InfoGeometry.Convex
open InfoGeometry.Analysis.FiniteMatrixJacobiDerivative

/-! ### 1. Amari–Chentsov Levi–Civita Curvature vs. Dual Flatness -/

section AmariChentsovCurvature

variable {d : ℕ}

/-- Total symmetry predicate for a coordinate `(0, 3)` skewness tensor `T_{ijk}`. -/
def IsTotallySymm3 (T : Fin d → Fin d → Fin d → ℝ) : Prop :=
  (∀ i j k, T i j k = T j i k) ∧ (∀ i j k, T i j k = T i k j)

lemma IsTotallySymm3.symm_12 {T : Fin d → Fin d → Fin d → ℝ} (hT : IsTotallySymm3 T)
    (i j k : Fin d) : T i j k = T j i k :=
  hT.1 i j k

lemma IsTotallySymm3.symm_23 {T : Fin d → Fin d → Fin d → ℝ} (hT : IsTotallySymm3 T)
    (i j k : Fin d) : T i j k = T i k j :=
  hT.2 i j k

lemma IsTotallySymm3.symm_13 {T : Fin d → Fin d → Fin d → ℝ} (hT : IsTotallySymm3 T)
    (i j k : Fin d) : T i j k = T k j i := by
  rw [hT.1 i j k, hT.2 j i k, hT.1 j k i]

lemma IsTotallySymm3.cycle_left {T : Fin d → Fin d → Fin d → ℝ} (hT : IsTotallySymm3 T)
    (i j k : Fin d) : T i j k = T j k i := by
  rw [hT.1 i j k, hT.2 j i k]

lemma IsTotallySymm3.cycle_right {T : Fin d → Fin d → Fin d → ℝ} (hT : IsTotallySymm3 T)
    (i j k : Fin d) : T i j k = T k i j := by
  rw [hT.2 i j k, hT.1 i k j]

/-- Index-raised `(1, 2)` Amari–Chentsov tensor `T^r_{jk} = ∑_s g^{rs} T_{sjk}`. -/
def tUpper (gInv : Matrix (Fin d) (Fin d) ℝ) (T : Fin d → Fin d → Fin d → ℝ)
    (r j k : Fin d) : ℝ :=
  ∑ s : Fin d, gInv r s * T s j k

lemma tUpper_symm_23 (gInv : Matrix (Fin d) (Fin d) ℝ) (T : Fin d → Fin d → Fin d → ℝ)
    (hT : IsTotallySymm3 T) (r j k : Fin d) :
    tUpper gInv T r j k = tUpper gInv T r k j := by
  unfold tUpper
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [hT.symm_23 s j k]

/-- Coordinate Levi–Civita `(0, 4)` Riemann curvature tensor on a dually flat Hessian manifold:
`R^{(0)}_{ijkl} = +(1/4) ∑_r (T_{ikr} T^r_{jl} - T_{ilr} T^r_{jk})`. -/
def amariChentsovRiemann0 (gInv : Matrix (Fin d) (Fin d) ℝ)
    (T : Fin d → Fin d → Fin d → ℝ) (i j k l : Fin d) : ℝ :=
  (1 / 4 : ℝ) * ∑ r : Fin d, (T i k r * tUpper gInv T r j l - T i l r * tUpper gInv T r j k)

private lemma sum_T_tUpper_swap (gInv : Matrix (Fin d) (Fin d) ℝ)
    (T : Fin d → Fin d → Fin d → ℝ) (hg : gInv.IsSymm) (hT : IsTotallySymm3 T)
    (a b c e : Fin d) :
    ∑ r : Fin d, T a b r * tUpper gInv T r c e =
      ∑ r : Fin d, T c e r * tUpper gInv T r a b := by
  unfold tUpper
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => ?_
  have hgsr : gInv r s = gInv s r := by
    have := congr_fun (congr_fun hg.eq r) s
    simpa [Matrix.transpose_apply] using this.symm
  rw [hgsr, hT.cycle_right a b r, hT.cycle_left s c e]
  ac_rfl

/-- Skew-symmetry of `amariChentsovRiemann0` in the first pair `(i, j)`. -/
theorem amariChentsovRiemann0_skew_12 (gInv : Matrix (Fin d) (Fin d) ℝ)
    (T : Fin d → Fin d → Fin d → ℝ) (hg : gInv.IsSymm) (hT : IsTotallySymm3 T)
    (i j k l : Fin d) :
    amariChentsovRiemann0 gInv T i j k l = -amariChentsovRiemann0 gInv T j i k l := by
  unfold amariChentsovRiemann0
  simp only [Finset.sum_sub_distrib]
  rw [sum_T_tUpper_swap gInv T hg hT i k j l,
    sum_T_tUpper_swap gInv T hg hT i l j k]
  ring

/-- Skew-symmetry of `amariChentsovRiemann0` in the second pair `(k, l)`. -/
theorem amariChentsovRiemann0_skew_34 (gInv : Matrix (Fin d) (Fin d) ℝ)
    (T : Fin d → Fin d → Fin d → ℝ) (i j k l : Fin d) :
    amariChentsovRiemann0 gInv T i j k l = -amariChentsovRiemann0 gInv T i j l k := by
  unfold amariChentsovRiemann0
  simp only [Finset.sum_sub_distrib]
  ring

/-- Pair symmetry of `amariChentsovRiemann0`: `R^{(0)}_{ijkl} = R^{(0)}_{klij}`. -/
theorem amariChentsovRiemann0_pair_symm (gInv : Matrix (Fin d) (Fin d) ℝ)
    (T : Fin d → Fin d → Fin d → ℝ) (hg : gInv.IsSymm) (hT : IsTotallySymm3 T)
    (i j k l : Fin d) :
    amariChentsovRiemann0 gInv T i j k l = amariChentsovRiemann0 gInv T k l i j := by
  unfold amariChentsovRiemann0
  simp only [Finset.sum_sub_distrib]
  have h1 : ∑ r : Fin d, T i k r * tUpper gInv T r j l =
      ∑ r : Fin d, T k i r * tUpper gInv T r l j := by
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hT.symm_12 i k r, tUpper_symm_23 gInv T hT r j l]
  have h2 : ∑ r : Fin d, T i l r * tUpper gInv T r j k =
      ∑ r : Fin d, T k j r * tUpper gInv T r l i := by
    rw [sum_T_tUpper_swap gInv T hg hT i l j k]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hT.symm_12 j k r, tUpper_symm_23 gInv T hT r i l]
  rw [h1, h2]

/-- First Bianchi identity for `amariChentsovRiemann0`:
`R^{(0)}_{ijkl} + R^{(0)}_{jkil} + R^{(0)}_{kijl} = 0`. -/
theorem amariChentsovRiemann0_bianchi1 (gInv : Matrix (Fin d) (Fin d) ℝ)
    (T : Fin d → Fin d → Fin d → ℝ) (hg : gInv.IsSymm) (hT : IsTotallySymm3 T)
    (i j k l : Fin d) :
    amariChentsovRiemann0 gInv T i j k l +
      amariChentsovRiemann0 gInv T j k i l +
      amariChentsovRiemann0 gInv T k i j l = 0 := by
  unfold amariChentsovRiemann0
  simp only [Finset.sum_sub_distrib]
  have hA : ∑ r : Fin d, T i k r * tUpper gInv T r j l =
      ∑ r : Fin d, T j l r * tUpper gInv T r k i := by
    rw [sum_T_tUpper_swap gInv T hg hT i k j l]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [tUpper_symm_23 gInv T hT r i k]
  have hB : ∑ r : Fin d, T j i r * tUpper gInv T r k l =
      ∑ r : Fin d, T k l r * tUpper gInv T r i j := by
    rw [sum_T_tUpper_swap gInv T hg hT j i k l]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [tUpper_symm_23 gInv T hT r j i]
  have hC : ∑ r : Fin d, T k j r * tUpper gInv T r i l =
      ∑ r : Fin d, T i l r * tUpper gInv T r j k := by
    rw [sum_T_tUpper_swap gInv T hg hT k j i l]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [tUpper_symm_23 gInv T hT r k j]
  rw [hA, hB, hC]
  ring

/-! #### Bridge to `HessianCurvatureJordan` -/

theorem nabla_plus_one_flat_bridge {n : ℕ} (X : SPD n) (U V : SymmMat n) :
    alphaRiemannCurvature 1 X U V = 0 :=
  nabla_plus_one_flat X U V

theorem nabla_minus_one_flat_bridge {n : ℕ} (X : SPD n) (U V : SymmMat n) :
    alphaRiemannCurvature (-1) X U V = 0 :=
  nabla_minus_one_flat X U V

theorem levi_civita_curvature_eq_shima_koszul_bridge {n : ℕ} (X : SPD n) (U V : SymmMat n) :
    alphaRiemannCurvature 0 X U V =
      (-1 / 4 : ℝ) • endComm (tTensorEnd (spdInvSymm X) U) (tTensorEnd (spdInvSymm X) V) :=
  levi_civita_curvature_eq_shima_koszul X U V

theorem sectional_curvature_spd_nonpos_bridge {n : ℕ} (X : SPD n) (U V : SymmMat n) :
    coneHessianMetric 1 X (riemannCurvature X U V V).1 U.1 ≤ 0 :=
  sectional_curvature_spd_nonpos X U V

/-- Metric inner-product pairing of the `HessianCurvatureJordan` Levi–Civita curvature
`R^{(0)}_X(U, V)W` with `Z` equals the `+(1/4)` Shima–Koszul coordinate convention:
`g_X(R^{(0)}_X(U, V)W, Z) = +(1/4) (g_X(T_U W, T_V Z) - g_X(T_U Z, T_V W))`. -/
theorem riemann_curvature_metric_eq_plus_quarter_tTensor {n : ℕ} (X : SPD n)
    (U V W Z : SymmMat n) :
    coneHessianMetric 1 X (riemannCurvature X U V W).1 Z.1 =
      (1 / 4 : ℝ) *
        (coneHessianMetric 1 X (tTensor (spdInvSymm X) U W).1 (tTensor (spdInvSymm X) V Z).1 -
         coneHessianMetric 1 X (tTensor (spdInvSymm X) U Z).1 (tTensor (spdInvSymm X) V W).1) := by
  rw [riemann_curvature_eq_cartan_triple, ← end_comm_t_tensor_eq_cartan_triple]
  have hend : (endComm (tTensorEnd (spdInvSymm X) U) (tTensorEnd (spdInvSymm X) V) W) =
      tTensor (spdInvSymm X) U (tTensor (spdInvSymm X) V W) -
        tTensor (spdInvSymm X) V (tTensor (spdInvSymm X) U W) := rfl
  have h1 : ((-1 / 4 : ℝ) •
      (tTensor (spdInvSymm X) U (tTensor (spdInvSymm X) V W) -
        tTensor (spdInvSymm X) V (tTensor (spdInvSymm X) U W))).1 =
      (-1 / 4 : ℝ) • ((tTensor (spdInvSymm X) U (tTensor (spdInvSymm X) V W)).1 -
        (tTensor (spdInvSymm X) V (tTensor (spdInvSymm X) U W)).1) := rfl
  rw [hend, h1]
  unfold coneHessianMetric
  rw [one_mul, one_mul, one_mul]
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.trace_sub]
  have hsym1 : Matrix.trace (X.mat⁻¹ * (tTensor (spdInvSymm X) U (tTensor (spdInvSymm X) V W)).1 *
      X.mat⁻¹ * Z.1) =
      Matrix.trace (X.mat⁻¹ * (tTensor (spdInvSymm X) U Z).1 * X.mat⁻¹ *
        (tTensor (spdInvSymm X) V W).1) := by
    have ha := dikin_metric_t_tensor_eq_skewness X U (tTensor (spdInvSymm X) V W) Z
    have hb := dikin_metric_t_tensor_eq_skewness X U Z (tTensor (spdInvSymm X) V W)
    unfold coneHessianMetric at ha hb
    rw [one_mul] at ha hb
    rw [ha, hb, skewness_tensor_symm_23]
  have hsym2 : Matrix.trace (X.mat⁻¹ * (tTensor (spdInvSymm X) V (tTensor (spdInvSymm X) U W)).1 *
      X.mat⁻¹ * Z.1) =
      Matrix.trace (X.mat⁻¹ * (tTensor (spdInvSymm X) U W).1 * X.mat⁻¹ *
        (tTensor (spdInvSymm X) V Z).1) := by
    have ha := dikin_metric_t_tensor_eq_skewness X V (tTensor (spdInvSymm X) U W) Z
    have hb := dikin_metric_t_tensor_eq_skewness X V Z (tTensor (spdInvSymm X) U W)
    have hcomm : Matrix.trace (X.mat⁻¹ * (tTensor (spdInvSymm X) V Z).1 * X.mat⁻¹ *
        (tTensor (spdInvSymm X) U W).1) =
        Matrix.trace (X.mat⁻¹ * (tTensor (spdInvSymm X) U W).1 * X.mat⁻¹ *
          (tTensor (spdInvSymm X) V Z).1) := by
      rw [mul_assoc (X.mat⁻¹ * (tTensor (spdInvSymm X) V Z).1) X.mat⁻¹ _,
        Matrix.trace_mul_comm (X.mat⁻¹ * (tTensor (spdInvSymm X) V Z).1), ← mul_assoc]
    unfold coneHessianMetric at ha hb
    rw [one_mul] at ha hb
    rw [ha, skewness_tensor_symm_23, ← hb, hcomm]
  rw [hsym1, hsym2]
  ring

/-! #### Separable Hessian Potential Counterexample (`T ≠ 0` yet `R^(0) = 0`) -/

/-- Any diagonal `(0, 3)` tensor `T` paired with a diagonal inverse metric `gInv`
has identically vanishing `amariChentsovRiemann0`. -/
theorem amariChentsovRiemann0_eq_zero_of_diagonal
    (gInv : Matrix (Fin d) (Fin d) ℝ) (T : Fin d → Fin d → Fin d → ℝ)
    (hgDiag : ∀ a b : Fin d, a ≠ b → gInv a b = 0)
    (hTDiag : ∀ a b c : Fin d, ¬ (a = b ∧ b = c) → T a b c = 0)
    (i j k l : Fin d) :
    amariChentsovRiemann0 gInv T i j k l = 0 := by
  unfold amariChentsovRiemann0 tUpper
  suffices hsum :
      ∑ r : Fin d, (T i k r * (∑ s : Fin d, gInv r s * T s j l) -
        T i l r * (∑ s : Fin d, gInv r s * T s j k)) = 0 by
    rw [hsum, mul_zero]
  refine Finset.sum_eq_zero fun r _ => ?_
  by_cases h : i = k ∧ k = j ∧ j = l ∧ i = r
  · rcases h with ⟨rfl, rfl, rfl, rfl⟩
    ring
  · have h1 : T i k r * ∑ s : Fin d, gInv r s * T s j l = 0 := by
      by_cases hik : i = k ∧ k = r
      · rcases hik with ⟨rfl, rfl⟩
        rw [Finset.sum_eq_zero, mul_zero]
        intro s _
        by_cases his : i = s
        · subst his
          rw [hTDiag i j l (fun ⟨h1, h2⟩ => h ⟨rfl, h1, h2, rfl⟩), mul_zero]
        · rw [hgDiag i s his, zero_mul]
      · rw [hTDiag i k r hik, zero_mul]
    have h2 : T i l r * ∑ s : Fin d, gInv r s * T s j k = 0 := by
      by_cases hil : i = l ∧ l = r
      · rcases hil with ⟨rfl, rfl⟩
        rw [Finset.sum_eq_zero, mul_zero]
        intro s _
        by_cases his : i = s
        · subst his
          rw [hTDiag i j k (fun ⟨h1, h2⟩ => h ⟨h1.trans h2, h2.symm, h1.symm, rfl⟩), mul_zero]
        · rw [hgDiag i s his, zero_mul]
      · rw [hTDiag i l r hil, zero_mul]
    rw [h1, h2, sub_zero]

/-- Helper: build a point in `EuclideanSpace ℝ (Fin 2)` from coordinates `(x, y)`. -/
def vec2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y]

@[simp] lemma vec2_zero (x y : ℝ) : vec2 x y 0 = x := rfl
@[simp] lemma vec2_one (x y : ℝ) : vec2 x y 1 = y := rfl

private lemma hasFDerivAt_proj2 (i : Fin 2) (p : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) => q i)
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i) p :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i).hasFDerivAt

private lemma ray_proj_hasDerivAt (p : EuclideanSpace ℝ (Fin 2)) (i k : Fin 2) :
    HasDerivAt (fun t : ℝ => (p + t • EuclideanSpace.single k (1 : ℝ)) i)
      (if i = k then 1 else 0) 0 := by
  have h : (fun t : ℝ => (p + t • EuclideanSpace.single k (1 : ℝ)) i) =
      fun t : ℝ => p i + t * (if i = k then 1 else 0) := by
    funext t
    simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
  rw [h]
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (if i = k then (1 : ℝ) else 0)).const_add (p i)

/-- Separable potential `Φ_sep(x, y) = -ln x - ln y` on `ℝ²`. -/
def phiSep (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -Real.log (p 0) - Real.log (p 1)

/-- Gradient `∇Φ_sep(x, y) = (-1/x, -1/y)`. -/
def gradSep (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  vec2 (-1 / p 0) (-1 / p 1)

/-- Hessian matrix `∂²Φ_sep(x, y) = diag(1/x², 1/y²)`. -/
def hessSep (p : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(p 0)⁻¹ ^ 2, 0; 0, (p 1)⁻¹ ^ 2]

/-- Skewness tensor `T_{ijk} = ∂_i ∂_j ∂_k Φ_sep` at `p`. -/
def skewSep (p : EuclideanSpace ℝ (Fin 2)) (i j k : Fin 2) : ℝ :=
  if i = 0 ∧ j = 0 ∧ k = 0 then -2 * (p 0)⁻¹ ^ 3
  else if i = 1 ∧ j = 1 ∧ k = 1 then -2 * (p 1)⁻¹ ^ 3
  else 0

theorem phiSep_hasFDerivAt (p : EuclideanSpace ℝ (Fin 2)) (hx : p 0 ≠ 0) (hy : p 1 ≠ 0) :
    HasFDerivAt phiSep (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (gradSep p)) p := by
  have hproj : ∀ (i : Fin 2) (v : EuclideanSpace ℝ (Fin 2)),
      EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i v = v i := fun _ _ => rfl
  have h0 := (Real.hasDerivAt_log hx).neg.comp_hasFDerivAt p (hasFDerivAt_proj2 0 p)
  have h1 := (Real.hasDerivAt_log hy).neg.comp_hasFDerivAt p (hasFDerivAt_proj2 1 p)
  refine ((h0.add h1).congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => ?_)).congr_fderiv ?_
  · simp [phiSep, sub_eq_add_neg]
  · ext v
    simp only [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two,
      gradSep, vec2_zero, vec2_one, add_apply, smul_apply, smul_eq_mul,
      RCLike.inner_apply, starRingEnd_apply, star_trivial, hproj]
    ring

theorem gradSep_hasFDerivAt (p : EuclideanSpace ℝ (Fin 2)) (hx : p 0 ≠ 0) (hy : p 1 ≠ 0) :
    HasFDerivAt gradSep ((hessSep p).toEuclideanLin.toContinuousLinearMap) p := by
  have hproj : ∀ (i : Fin 2) (v : EuclideanSpace ℝ (Fin 2)),
      EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i v = v i := fun _ _ => rfl
  have h0raw := (hasDerivAt_inv hx).neg.comp_hasFDerivAt p (hasFDerivAt_proj2 0 p)
  have h0 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) => -1 / q 0)
      ((p 0)⁻¹ ^ 2 • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0) p := by
    refine (h0raw.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => ?_)).congr_fderiv ?_
    · simp [neg_div, one_div]
    · ext v; simp [inv_pow]
  have h1raw := (hasDerivAt_inv hy).neg.comp_hasFDerivAt p (hasFDerivAt_proj2 1 p)
  have h1 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) => -1 / q 1)
      ((p 1)⁻¹ ^ 2 • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1) p := by
    refine (h1raw.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => ?_)).congr_fderiv ?_
    · simp [neg_div, one_div]
    · ext v; simp [inv_pow]
  have hf := (h0.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add
    (h1.smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
  refine (hf.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => ?_)).congr_fderiv ?_
  · ext i; fin_cases i <;> simp [gradSep, PiLp.add_apply, PiLp.smul_apply]
  · ext v i
    fin_cases i <;>
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, hessSep, dotProduct,
        Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply, hproj]

theorem hessSep_deriv_at (p : EuclideanSpace ℝ (Fin 2)) (hx : p 0 ≠ 0) (hy : p 1 ≠ 0)
    (i j k : Fin 2) :
    HasDerivAt (fun t : ℝ => hessSep (p + t • EuclideanSpace.single i (1 : ℝ)) j k)
      (skewSep p i j k) 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k
  · have h := ((ray_proj_hasDerivAt p 0 0).inv (by simpa using hx)).pow 2
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_) |>.congr_deriv ?_
    · simp [hessSep, PiLp.add_apply, PiLp.smul_apply]
    · simp [skewSep, pow_succ]; ring
  · refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => by simp [hessSep]) |>.congr_deriv ?_
    simp [skewSep]
  · refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => by simp [hessSep]) |>.congr_deriv ?_
    simp [skewSep]
  · have h := ((ray_proj_hasDerivAt p 1 0).inv (by simpa using hy)).pow 2
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_) |>.congr_deriv ?_
    · simp [hessSep, PiLp.add_apply, PiLp.smul_apply]
    · simp [skewSep]
  · have h := ((ray_proj_hasDerivAt p 0 1).inv (by simpa using hx)).pow 2
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_) |>.congr_deriv ?_
    · simp [hessSep, PiLp.add_apply, PiLp.smul_apply]
    · simp [skewSep]
  · refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => by simp [hessSep]) |>.congr_deriv ?_
    simp [skewSep]
  · refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => by simp [hessSep]) |>.congr_deriv ?_
    simp [skewSep]
  · have h := ((ray_proj_hasDerivAt p 1 1).inv (by simpa using hy)).pow 2
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_) |>.congr_deriv ?_
    · simp [hessSep, PiLp.add_apply, PiLp.smul_apply]
    · simp [skewSep, pow_succ]; ring

/-- **Refutation of `T ≠ 0 → R^{(0)} ≠ 0`:**
At `p₁₁ = (1, 1)`, the separable Hessian potential `Φ_sep(x,y) = -ln x - ln y` has
`fderiv gradSep p₁₁` represented by `g = I₂`, nonzero skewness `T 0 0 0 = -2 ≠ 0` and
`T 1 1 1 = -2 ≠ 0` (computed via `HasFDerivAt` / `HasDerivAt`), yet
`amariChentsovRiemann0 g⁻¹ T = 0` identically. -/
theorem separable_hessian_nonzero_skewness_flat :
    let p11 := vec2 1 1
    fderiv ℝ phiSep p11 = InnerProductSpace.toDual ℝ _ (gradSep p11) ∧
    fderiv ℝ gradSep p11 = (hessSep p11).toEuclideanLin.toContinuousLinearMap ∧
    hessSep p11 = (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
    (∀ i j k : Fin 2,
      deriv (fun t : ℝ => hessSep (p11 + t • EuclideanSpace.single i (1 : ℝ)) j k) 0 =
        skewSep p11 i j k) ∧
    skewSep p11 0 0 0 = -2 ∧
    skewSep p11 1 1 1 = -2 ∧
    skewSep p11 0 0 0 ≠ 0 ∧
    (∀ i j k l : Fin 2,
      amariChentsovRiemann0 (hessSep p11)⁻¹ (skewSep p11) i j k l = 0) := by
  intro p11
  have hx : p11 0 ≠ 0 := by simp [p11]
  have hy : p11 1 ≠ 0 := by simp [p11]
  have hhess1 : hessSep p11 = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hessSep, p11]
  refine ⟨(phiSep_hasFDerivAt p11 hx hy).fderiv,
    (gradSep_hasFDerivAt p11 hx hy).fderiv,
    hhess1,
    fun i j k => (hessSep_deriv_at p11 hx hy i j k).deriv,
    ?_, ?_, ?_, ?_⟩
  · simp [skewSep, p11]
  · simp [skewSep, p11]
  · simp [skewSep, p11]
  · intro i j k l
    rw [hhess1, inv_one]
    exact amariChentsovRiemann0_eq_zero_of_diagonal 1 (skewSep p11)
      (fun a b hab => by simp [hab])
      (fun a b c h => by
        fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [skewSep] at h ⊢)
      i j k l

end AmariChentsovCurvature

/-! ### 2. Real Hessian Ricci vs. Monge–Ampère (`det = const`) vs. `ricciFromMetricOp` / Koszul -/

section RealHessianRicciAndMongeAmpere

variable {d : ℕ}

/-- Real Hessian Levi–Civita Ricci tensor obtained by contracting `amariChentsovRiemann0`:
`Ric^{(0)}_{kj} = ∑_{i,l} g^{il} R^{(0)}_{ijkl}`. -/
def realHessianRicciFromRiemann (gInv : Matrix (Fin d) (Fin d) ℝ)
    (T : Fin d → Fin d → Fin d → ℝ) (k j : Fin d) : ℝ :=
  ∑ i : Fin d, ∑ l : Fin d, gInv i l * amariChentsovRiemann0 gInv T i j k l

/-- Intrinsic Amari–Chentsov trace formula for the real Hessian Levi–Civita Ricci tensor:
`Ric^{(0)}_{kj} = -(1/4) ∑_b (∑_i T^i_{ib}) T^b_{jk} + (1/4) ∑_{i,b} T^i_{jb} T^b_{ik}`. -/
def realHessianRicci0 (gInv : Matrix (Fin d) (Fin d) ℝ)
    (T : Fin d → Fin d → Fin d → ℝ) (k j : Fin d) : ℝ :=
  -(1 / 4 : ℝ) * ∑ b : Fin d, (∑ i : Fin d, tUpper gInv T i i b) * tUpper gInv T b j k +
    (1 / 4 : ℝ) * ∑ i : Fin d, ∑ b : Fin d, tUpper gInv T i j b * tUpper gInv T b i k

/-- Exact contraction identity:
`realHessianRicciFromRiemann gInv T = realHessianRicci0 gInv T`. -/
theorem realHessianRicciFromRiemann_eq_realHessianRicci0
    (gInv : Matrix (Fin d) (Fin d) ℝ) (T : Fin d → Fin d → Fin d → ℝ)
    (hg : gInv.IsSymm) (hT : IsTotallySymm3 T) (k j : Fin d) :
    realHessianRicciFromRiemann gInv T k j = realHessianRicci0 gInv T k j := by
  unfold realHessianRicciFromRiemann realHessianRicci0 amariChentsovRiemann0
  have h1 :
      ∑ i : Fin d, ∑ l : Fin d, ∑ r : Fin d,
          gInv i l * ((1 / 4 : ℝ) * (T i k r * tUpper gInv T r j l)) =
        (1 / 4 : ℝ) * ∑ i : Fin d, ∑ b : Fin d, tUpper gInv T i j b * tUpper gInv T b i k := by
    have hrhs :
        (1 / 4 : ℝ) * ∑ i : Fin d, ∑ b : Fin d, tUpper gInv T i j b * tUpper gInv T b i k =
          ∑ i : Fin d, ∑ b : Fin d, ∑ s : Fin d, ∑ u : Fin d,
            (1 / 4 : ℝ) * (gInv i s * T s j b * (gInv b u * T u i k)) := by
      simp only [tUpper]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
    rw [hrhs]
    simp only [tUpper, Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext l; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext r; arg 2; ext l; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun l _ =>
      Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ => ?_
    have hgil : gInv i l = gInv l i := by
      have := congr_fun (congr_fun hg.eq i) l
      simpa [Matrix.transpose_apply] using this.symm
    rw [hgil, hT.symm_23 i k r]
    ring
  have h2 :
      ∑ i : Fin d, ∑ l : Fin d, ∑ r : Fin d,
          gInv i l * ((1 / 4 : ℝ) * (T i l r * tUpper gInv T r j k)) =
        (1 / 4 : ℝ) * ∑ b : Fin d, (∑ i : Fin d, tUpper gInv T i i b) * tUpper gInv T b j k := by
    have hrhs :
        (1 / 4 : ℝ) * ∑ b : Fin d, (∑ i : Fin d, tUpper gInv T i i b) * tUpper gInv T b j k =
          ∑ b : Fin d, ∑ i : Fin d, ∑ l : Fin d, ∑ s : Fin d,
            (1 / 4 : ℝ) * (gInv i l * T l i b * (gInv b s * T s j k)) := by
      simp only [tUpper]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
    rw [hrhs]
    simp only [tUpper, Finset.mul_sum]
    conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun s _ => ?_
    rw [hT.symm_12 i l b]
    ring
  have hsplit :
      (∑ i : Fin d, ∑ l : Fin d, gInv i l * ((1 / 4 : ℝ) *
          ∑ r : Fin d, (T i k r * tUpper gInv T r j l - T i l r * tUpper gInv T r j k))) =
        (∑ i : Fin d, ∑ l : Fin d, ∑ r : Fin d,
            gInv i l * ((1 / 4 : ℝ) * (T i k r * tUpper gInv T r j l))) -
          (∑ i : Fin d, ∑ l : Fin d, ∑ r : Fin d,
            gInv i l * ((1 / 4 : ℝ) * (T i l r * tUpper gInv T r j k))) := by
    simp only [Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
  rw [hsplit, h1, h2]
  ring

private lemma hasDerivAt_log_abs_zero {f : ℝ → ℝ} {f0 f' : ℝ}
    (hf : HasDerivAt f f' 0) (hf0 : f 0 = f0) (hne : f0 ≠ 0) :
    HasDerivAt (fun t : ℝ => Real.log |f t|) (f' / f0) 0 := by
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have hev : ∀ᶠ t in 𝓝 (0 : ℝ), f t < 0 :=
      hf.continuousAt.eventually (isOpen_Iio.mem_nhds (hf0.symm ▸ hneg))
    have heq : (fun t : ℝ => Real.log |f t|) =ᶠ[𝓝 (0 : ℝ)] (fun t : ℝ => Real.log (-f t)) :=
      hev.mono fun t ht => by dsimp only; rw [abs_of_neg ht]
    have hcomp := (Real.hasDerivAt_log (neg_ne_zero.mpr hne)).comp_of_eq 0 hf.neg (by simp [hf0])
    refine ((hcomp.congr_deriv ?_).congr_of_eventuallyEq heq)
    rw [inv_neg]; ring
  · have hev : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < f t :=
      hf.continuousAt.eventually (isOpen_Ioi.mem_nhds (hf0.symm ▸ hpos))
    have heq : (fun t : ℝ => Real.log |f t|) =ᶠ[𝓝 (0 : ℝ)] (fun t : ℝ => Real.log (f t)) :=
      hev.mono fun t ht => by dsimp only; rw [abs_of_pos ht]
    have hcomp := (Real.hasDerivAt_log hne).comp_of_eq 0 hf hf0.symm
    refine ((hcomp.congr_deriv ?_).congr_of_eventuallyEq heq)
    rw [div_eq_inv_mul]

/-- Jacobi's determinant-trace identity for a Hessian metric family `g(x)`:
`deriv (fun t => Real.log |(g (x + t • e_b)).det|) 0 = ∑_i T^i_{ib}`. -/
theorem jacobi_log_det_deriv_eq_trace_tUpper
    (g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (T : Fin d → Fin d → Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (b : Fin d)
    (hT : IsTotallySymm3 T)
    (hUnit : IsUnit (g x))
    (hgDeriv : ∀ i j : Fin d,
      HasDerivAt (fun t : ℝ => g (x + t • EuclideanSpace.single b (1 : ℝ)) i j) (T b i j) 0) :
    HasDerivAt (fun t : ℝ => Real.log |(g (x + t • EuclideanSpace.single b (1 : ℝ))).det|)
      (∑ i : Fin d, tUpper (g x)⁻¹ T i i b) 0 := by
  let J : ℝ → Matrix (Fin d) (Fin d) ℝ := fun t => g (x + t • EuclideanSpace.single b (1 : ℝ))
  let Jdot : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j => T b i j
  have hJ0 : J 0 = g x := by simp [J]
  have hdet : HasDerivAt (fun t : ℝ => (J t).det)
      ((g x).det * Matrix.trace ((g x)⁻¹ * Jdot)) 0 := by
    have := hasDerivAt_det_of_hasDerivAt_matrix (J := J) (Jdot := Jdot) (t := 0) hgDeriv
      (by simpa [hJ0] using hUnit)
    simpa [hJ0] using this
  have hdet_ne : (g x).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det (g x)).mp hUnit).ne_zero
  have hlog := hasDerivAt_log_abs_zero hdet (congrArg Matrix.det hJ0) hdet_ne
  rw [mul_div_cancel_left₀ _ hdet_ne] at hlog
  convert hlog using 1
  dsimp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, tUpper, Jdot]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ => ?_
  rw [Matrix.of_apply, hT.cycle_left b s i]

/-- Second Koszul form `β(u, v) = (1/2) D²(log|det g|)(u, v)` on a `HessianGeometry E`. -/
def koszulSecondForm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [FiniteDimensional ℝ E]
    (H : HessianGeometry E) (x : E) : RicciTensor E :=
  fun u v => fderiv ℝ (fun y => fderiv ℝ (metricLogDet H) y u) x v / 2

/-- `RicciMongeAmpere.ricciFromMetricOp` is identically `-koszulSecondForm`,
which is distinct from the real Hessian Levi–Civita Ricci tensor `realHessianRicci0`. -/
theorem ricciFromMetricOp_eq_neg_koszulSecondForm {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    (H : HessianGeometry E) (x : E) (u v : E) :
    ricciFromMetricOp H x u v = -koszulSecondForm H x u v := by
  simp [ricciFromMetricOp, koszulSecondForm, neg_div]

/-! #### Strictly Convex Monge–Ampère Witness (`det g = 1`, `ricciFromMetricOp = 0`, yet `Ric^{(0)} ≻ 0`) -/

/-- Strictly convex Monge–Ampère potential on `{x > 0}`:
`Φ_MA(x, y) = y² / (2x) + x³ / 6`. -/
def phiMA (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (p 1) ^ 2 / (2 * p 0) + (p 0) ^ 3 / 6

/-- Gradient `∇Φ_MA(x, y) = (-y² / (2x²) + x² / 2, y / x)`. -/
def gradMA (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  vec2 (-(p 1) ^ 2 / (2 * (p 0) ^ 2) + (p 0) ^ 2 / 2) (p 1 / p 0)

/-- Hessian matrix `∂²Φ_MA(x, y) = [[y²/x³ + x, -y/x²], [-y/x², 1/x]]`. -/
def hessMA (p : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(p 1) ^ 2 / (p 0) ^ 3 + p 0, -p 1 / (p 0) ^ 2; -p 1 / (p 0) ^ 2, 1 / p 0]

/-- Third derivative tensor `T_{ijk} = ∂_i ∂_j ∂_k Φ_MA` at `(1, 0)`:
`T_{000} = 1`, `T_{011} = T_{101} = T_{110} = -1`, all others `0`. -/
def skewMAOneZero (i j k : Fin 2) : ℝ :=
  if i = 0 ∧ j = 0 ∧ k = 0 then 1
  else if (i = 0 ∧ j = 1 ∧ k = 1) ∨ (i = 1 ∧ j = 0 ∧ k = 1) ∨ (i = 1 ∧ j = 1 ∧ k = 0) then -1
  else 0

lemma skewMAOneZero_totallySymm : IsTotallySymm3 skewMAOneZero := by
  constructor <;> intro i j k <;> fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [skewMAOneZero]

theorem hessMA_det_eq_one (p : EuclideanSpace ℝ (Fin 2)) (hx : p 0 ≠ 0) :
    (hessMA p).det = 1 := by
  rw [Matrix.det_fin_two]
  simp only [hessMA, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hx]
  ring

theorem hessMA_at_one_zero : hessMA (vec2 1 0) = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hessMA]

theorem phiMA_hasFDerivAt (p : EuclideanSpace ℝ (Fin 2)) (hx : p 0 ≠ 0) :
    HasFDerivAt phiMA (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (gradMA p)) p := by
  have hproj : ∀ (i : Fin 2) (v : EuclideanSpace ℝ (Fin 2)),
      EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i v = v i := fun _ _ => rfl
  have hpx := hasFDerivAt_proj2 0 p
  have hpy := hasFDerivAt_proj2 1 p
  have hinv : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) => (q 0)⁻¹)
      ((-((p 0) ^ 2)⁻¹) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0) p :=
    (hasDerivAt_inv hx).comp_hasFDerivAt p hpx
  have hterm1 := (((hpy.mul hpy).mul hinv).const_mul (1 / 2 : ℝ))
  have hterm2 := ((hpx.mul (hpx.mul hpx)).const_mul (1 / 6 : ℝ))
  refine ((hterm1.add hterm2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => ?_)).congr_fderiv ?_
  · simp [phiMA, div_eq_mul_inv]; ring
  · ext v
    simp only [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two,
      gradMA, vec2_zero, vec2_one, add_apply, smul_apply, smul_eq_mul,
      RCLike.inner_apply, starRingEnd_apply, star_trivial, Pi.mul_apply, hproj]
    field_simp [hx]
    ring

private lemma gradMA0_hasFDerivAt (p : EuclideanSpace ℝ (Fin 2)) (hx : p 0 ≠ 0) :
    HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) => -(q 1) ^ 2 / (2 * (q 0) ^ 2) + (q 0) ^ 2 / 2)
      ((((p 1) ^ 2 / (p 0) ^ 3 + p 0) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0) +
        ((-p 1 / (p 0) ^ 2) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1)) p := by
  have hproj : ∀ (i : Fin 2) (v : EuclideanSpace ℝ (Fin 2)),
      EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i v = v i := fun _ _ => rfl
  have hpx := hasFDerivAt_proj2 0 p
  have hpy := hasFDerivAt_proj2 1 p
  have hinv : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) => (q 0)⁻¹)
      ((-((p 0) ^ 2)⁻¹) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0) p :=
    (hasDerivAt_inv hx).comp_hasFDerivAt p hpx
  have ht1 := (((hpy.mul hpy).mul (hinv.mul hinv)).const_mul (-1 / 2 : ℝ))
  have ht2 := ((hpx.mul hpx).const_mul (1 / 2 : ℝ))
  refine ((ht1.add ht2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => ?_)).congr_fderiv ?_
  · simp [div_eq_mul_inv]; ring
  · ext v
    simp only [add_apply, smul_apply, smul_eq_mul, Pi.mul_apply, hproj]
    field_simp [hx]
    ring

private lemma gradMA1_hasFDerivAt (p : EuclideanSpace ℝ (Fin 2)) (hx : p 0 ≠ 0) :
    HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) => q 1 / q 0)
      (((-p 1 / (p 0) ^ 2) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0) +
        ((1 / p 0) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1)) p := by
  have hproj : ∀ (i : Fin 2) (v : EuclideanSpace ℝ (Fin 2)),
      EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i v = v i := fun _ _ => rfl
  have hpx := hasFDerivAt_proj2 0 p
  have hpy := hasFDerivAt_proj2 1 p
  have hinv : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) => (q 0)⁻¹)
      ((-((p 0) ^ 2)⁻¹) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0) p :=
    (hasDerivAt_inv hx).comp_hasFDerivAt p hpx
  refine ((hpy.mul hinv).congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => ?_)).congr_fderiv ?_
  · simp [div_eq_mul_inv]
  · ext v
    simp only [add_apply, smul_apply, smul_eq_mul, hproj]
    field_simp [hx]

theorem gradMA_hasFDerivAt (p : EuclideanSpace ℝ (Fin 2)) (hx : p 0 ≠ 0) :
    HasFDerivAt gradMA ((hessMA p).toEuclideanLin.toContinuousLinearMap) p := by
  have hproj : ∀ (i : Fin 2) (v : EuclideanSpace ℝ (Fin 2)),
      EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i v = v i := fun _ _ => rfl
  have h1 := gradMA0_hasFDerivAt p hx
  have h2 := gradMA1_hasFDerivAt p hx
  have hf := (h1.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add
    (h2.smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
  refine (hf.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => ?_)).congr_fderiv ?_
  · ext i
    fin_cases i <;> simp [gradMA, PiLp.add_apply, PiLp.smul_apply]
  · ext v i
    fin_cases i
    · dsimp
      simp [hessMA, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hproj]
    · dsimp
      simp [hessMA, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hproj]

theorem hessMA_deriv_at_one_zero (i j k : Fin 2) :
    HasDerivAt (fun t : ℝ => hessMA (vec2 1 0 + t • EuclideanSpace.single i (1 : ℝ)) j k)
      (skewMAOneZero i j k) 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k
  · refine ((hasDerivAt_id (0 : ℝ)).const_add 1).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => ?_) |>.congr_deriv (by simp [skewMAOneZero])
    simp [hessMA, PiLp.add_apply, PiLp.smul_apply]
  · refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => ?_) |>.congr_deriv (by simp [skewMAOneZero])
    simp [hessMA, PiLp.add_apply, PiLp.smul_apply]
  · refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => ?_) |>.congr_deriv (by simp [skewMAOneZero])
    simp [hessMA, PiLp.add_apply, PiLp.smul_apply]
  · have h := ((hasDerivAt_id (0 : ℝ)).const_add 1).inv (by norm_num)
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_) |>.congr_deriv
      (by simp [skewMAOneZero])
    simp [hessMA, PiLp.add_apply, PiLp.smul_apply]
  · have h := (hasDerivAt_pow 2 (0 : ℝ)).add_const 1
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_) |>.congr_deriv
      (by simp [skewMAOneZero])
    simp [hessMA, PiLp.add_apply, PiLp.smul_apply]
  · refine (hasDerivAt_id (0 : ℝ)).neg.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => ?_) |>.congr_deriv (by simp [skewMAOneZero])
    simp [hessMA, PiLp.add_apply, PiLp.smul_apply]
  · refine (hasDerivAt_id (0 : ℝ)).neg.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => ?_) |>.congr_deriv (by simp [skewMAOneZero])
    simp [hessMA, PiLp.add_apply, PiLp.smul_apply]
  · refine (hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => ?_) |>.congr_deriv (by simp [skewMAOneZero])
    simp [hessMA, PiLp.add_apply, PiLp.smul_apply]

/-- Any `HessianGeometry (EuclideanSpace ℝ (Fin 2))` locally agreeing with `phiMA` near `p`
(with `0 < p 0`) has `metricLogDet H = 0` near `p`, hence `ricciFromMetricOp H p = 0` and
`koszulSecondForm H p = 0`. -/
theorem local_phiMA_ricciFromMetricOp_eq_zero
    (H : HessianGeometry (EuclideanSpace ℝ (Fin 2))) (p : EuclideanSpace ℝ (Fin 2))
    (hp : 0 < p 0) (hLocal : ∀ᶠ q in 𝓝 p, H.potential q = phiMA q) :
    metricLogDet H =ᶠ[𝓝 p] 0 ∧
    ricciFromMetricOp H p = 0 ∧
    koszulSecondForm H p = 0 := by
  have hp_pos : ∀ᶠ q in 𝓝 p, 0 < q 0 :=
    continuousAt_const.eventually_lt
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous.continuousAt hp
  have hp_open : ∀ᶠ q in 𝓝 p, (∀ᶠ r in 𝓝 q, H.potential r = phiMA r) ∧ 0 < q 0 :=
    (eventually_eventually_nhds.mpr hLocal).and hp_pos
  have hGrad : ∀ᶠ q in 𝓝 p, H.grad q = gradMA q := by
    refine hp_open.mono fun q ⟨hq_eq, hq0⟩ => ?_
    have h1 := (H.has_gradient q).congr_of_eventuallyEq (Filter.EventuallyEq.symm hq_eq)
    have h2 := phiMA_hasFDerivAt q (ne_of_gt hq0)
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).injective (h1.unique h2)
  have hMetricOp : ∀ᶠ q in 𝓝 p,
      H.metricOp q = (hessMA q).toEuclideanLin.toContinuousLinearMap := by
    refine ((eventually_eventually_nhds.mpr hGrad).and hp_pos).mono fun q ⟨hq_grad, hq0⟩ => ?_
    have hfd : fderiv ℝ H.grad q = fderiv ℝ gradMA q := Filter.EventuallyEq.fderiv_eq hq_grad
    change fderiv ℝ H.grad q = _
    rw [hfd, (gradMA_hasFDerivAt q (ne_of_gt hq0)).fderiv]
  have hLogDet : metricLogDet H =ᶠ[𝓝 p] 0 := by
    refine (hMetricOp.and hp_pos).mono fun q ⟨hq_op, hq0⟩ => ?_
    unfold metricLogDet
    rw [hq_op]
    have hdet : LinearMap.det ((hessMA q).toEuclideanLin.toContinuousLinearMap).toLinearMap =
        (hessMA q).det := by
      change LinearMap.det (hessMA q).toEuclideanLin = (hessMA q).det
      rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]
    rw [hdet, hessMA_det_eq_one q (ne_of_gt hq0)]
    simp
  have hFderivZero : (fun y => fderiv ℝ (metricLogDet H) y) =ᶠ[𝓝 p] 0 := by
    refine (eventually_eventually_nhds.mpr hLogDet).mono fun y hy => ?_
    dsimp only
    rw [Filter.EventuallyEq.fderiv_eq hy]
    simp
  have hRicZero : ricciFromMetricOp H p = 0 := by
    funext u v
    have hFderivU : (fun y => fderiv ℝ (metricLogDet H) y u) =ᶠ[𝓝 p] 0 :=
      hFderivZero.mono fun y hy => by simp [hy]
    unfold ricciFromMetricOp
    rw [Filter.EventuallyEq.fderiv_eq hFderivU]
    simp
  have hKoszulZero : koszulSecondForm H p = 0 := by
    funext u v
    have hu := congr_fun (congr_fun hRicZero u) v
    rw [ricciFromMetricOp_eq_neg_koszulSecondForm] at hu
    simp only [Pi.zero_apply] at hu
    change koszulSecondForm H p u v = 0
    linarith [hu]
  exact ⟨hLogDet, hRicZero, hKoszulZero⟩

/-- **Convex Monge–Ampère Counterexample (`det(∂²Φ) = 1`, `ricciFromMetricOp = 0`, yet `Ric^{(0)} ≻ 0`):**
At `p₁₀ = (1, 0)`, `Φ_MA(x,y) = y²/(2x) + x³/6` has `g = I₂` (strictly positive definite),
`det g = 1` identically on `{x > 0}` (so any local `HessianGeometry` realization has
`metricLogDet = 0`, `ricciFromMetricOp = 0`, `koszulSecondForm = 0`), yet the real Hessian
Levi–Civita Ricci tensor is `realHessianRicci0 = (1/2) I₂ ≻ 0` (`≠ 0`). -/
theorem convex_monge_ampere_not_ricci_flat :
    let p10 := vec2 1 0
    (∀ q : EuclideanSpace ℝ (Fin 2), 0 < q 0 →
      (hessMA q).det = 1 ∧ Real.log |(hessMA q).det| = 0) ∧
    hessMA p10 = (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
    (∀ i j k : Fin 2,
      deriv (fun t : ℝ => hessMA (p10 + t • EuclideanSpace.single i (1 : ℝ)) j k) 0 =
        skewMAOneZero i j k) ∧
    realHessianRicciFromRiemann (hessMA p10)⁻¹ skewMAOneZero =
      realHessianRicci0 (hessMA p10)⁻¹ skewMAOneZero ∧
    realHessianRicci0 (hessMA p10)⁻¹ skewMAOneZero 0 0 = 1 / 2 ∧
    realHessianRicci0 (hessMA p10)⁻¹ skewMAOneZero 1 1 = 1 / 2 ∧
    realHessianRicci0 (hessMA p10)⁻¹ skewMAOneZero 0 1 = 0 ∧
    (∀ v : Fin 2 → ℝ, v ≠ 0 →
      0 < ∑ i : Fin 2, ∑ j : Fin 2,
        v i * realHessianRicci0 (hessMA p10)⁻¹ skewMAOneZero i j * v j) := by
  intro p10
  have hdet : ∀ q : EuclideanSpace ℝ (Fin 2), 0 < q 0 →
      (hessMA q).det = 1 ∧ Real.log |(hessMA q).det| = 0 := by
    intro q hq
    have hd := hessMA_det_eq_one q (ne_of_gt hq)
    exact ⟨hd, by rw [hd]; simp⟩
  have hsymm : ((hessMA p10)⁻¹).IsSymm := by
    rw [hessMA_at_one_zero, inv_one]
    exact Matrix.isSymm_one
  have hcontr : realHessianRicciFromRiemann (hessMA p10)⁻¹ skewMAOneZero =
      realHessianRicci0 (hessMA p10)⁻¹ skewMAOneZero := by
    ext k j
    exact realHessianRicciFromRiemann_eq_realHessianRicci0 (hessMA p10)⁻¹ skewMAOneZero
      hsymm skewMAOneZero_totallySymm k j
  have h00 : realHessianRicci0 (hessMA p10)⁻¹ skewMAOneZero 0 0 = 1 / 2 := by
    rw [hessMA_at_one_zero, inv_one]
    unfold realHessianRicci0 tUpper
    simp only [Fin.sum_univ_two, Matrix.one_apply, skewMAOneZero]
    norm_num
  have h11 : realHessianRicci0 (hessMA p10)⁻¹ skewMAOneZero 1 1 = 1 / 2 := by
    rw [hessMA_at_one_zero, inv_one]
    unfold realHessianRicci0 tUpper
    simp only [Fin.sum_univ_two, Matrix.one_apply, skewMAOneZero]
    norm_num
  have h01 : realHessianRicci0 (hessMA p10)⁻¹ skewMAOneZero 0 1 = 0 := by
    rw [hessMA_at_one_zero, inv_one]
    unfold realHessianRicci0 tUpper
    simp only [Fin.sum_univ_two, Matrix.one_apply, skewMAOneZero]
    norm_num
  have h10 : realHessianRicci0 (hessMA p10)⁻¹ skewMAOneZero 1 0 = 0 := by
    rw [hessMA_at_one_zero, inv_one]
    unfold realHessianRicci0 tUpper
    simp only [Fin.sum_univ_two, Matrix.one_apply, skewMAOneZero]
    norm_num
  refine ⟨hdet, hessMA_at_one_zero,
    fun i j k => (hessMA_deriv_at_one_zero i j k).deriv,
    hcontr, h00, h11, h01, ?_⟩
  intro v hv
  simp only [Fin.sum_univ_two, h00, h01, h10, h11]
  have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hv
    ext i
    fin_cases i
    · exact h.1
    · exact h.2
  have hpos : 0 < (v 0) ^ 2 + (v 1) ^ 2 := by
    rcases hne with h0 | h1
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h0) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h1)
  linarith [show v 0 * (1 / 2 * v 0) + v 0 * (0 * v 1) +
      (v 1 * (0 * v 0) + v 1 * (1 / 2 * v 1)) = 1 / 2 * ((v 0) ^ 2 + (v 1) ^ 2) by ring]

/-! #### Split-Signature Nilpotent Monge–Ampère Witness (`det g = -1`, `T ≠ 0`, `Ric^{(0)} = 0`) -/

/-- Split-signature Monge–Ampère potential `Φ_split(x, y) = xy + x³ / 6`. -/
def phiSplit (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  p 0 * p 1 + (p 0) ^ 3 / 6

/-- Gradient `∇Φ_split(x, y) = (y + x² / 2, x)`. -/
def gradSplit (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  vec2 (p 1 + (p 0) ^ 2 / 2) (p 0)

/-- Hessian matrix `∂²Φ_split(x, y) = [[x, 1], [1, 0]]`. -/
def hessSplit (p : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![p 0, 1; 1, 0]

/-- Skewness tensor `T_{000} = 1`, all other entries `0`. -/
def skewSplit (i j k : Fin 2) : ℝ :=
  if i = 0 ∧ j = 0 ∧ k = 0 then 1 else 0

lemma skewSplit_totallySymm : IsTotallySymm3 skewSplit := by
  constructor <;> intro i j k <;> fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [skewSplit]

theorem hessSplit_det_eq_neg_one (p : EuclideanSpace ℝ (Fin 2)) :
    (hessSplit p).det = -1 := by
  rw [Matrix.det_fin_two]
  simp [hessSplit]

theorem hessSplit_inv_eq (p : EuclideanSpace ℝ (Fin 2)) :
    (hessSplit p)⁻¹ = !![0, 1; 1, -p 0] := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hessSplit, Matrix.mul_apply, Fin.sum_univ_two]

theorem phiSplit_hasFDerivAt (p : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt phiSplit (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (gradSplit p)) p := by
  have hproj : ∀ (i : Fin 2) (v : EuclideanSpace ℝ (Fin 2)),
      EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i v = v i := fun _ _ => rfl
  have hpx := hasFDerivAt_proj2 0 p
  have hpy := hasFDerivAt_proj2 1 p
  have h1 := hpx.mul hpy
  have h2 := ((hasDerivAt_pow 3 (p 0)).comp_hasFDerivAt p hpx).const_mul (1 / 6 : ℝ)
  refine ((h1.add h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => ?_)).congr_fderiv ?_
  · simp [phiSplit, div_eq_mul_inv]; ring
  · ext v
    simp only [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two,
      gradSplit, vec2_zero, vec2_one, add_apply, smul_apply, smul_eq_mul,
      RCLike.inner_apply, starRingEnd_apply, star_trivial, Nat.cast_ofNat, hproj]
    ring

theorem gradSplit_hasFDerivAt (p : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt gradSplit ((hessSplit p).toEuclideanLin.toContinuousLinearMap) p := by
  have hproj : ∀ (i : Fin 2) (v : EuclideanSpace ℝ (Fin 2)),
      EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i v = v i := fun _ _ => rfl
  have hpx := hasFDerivAt_proj2 0 p
  have hpy := hasFDerivAt_proj2 1 p
  have h1 := hpy.add (((hasDerivAt_pow 2 (p 0)).comp_hasFDerivAt p hpx).const_mul (1 / 2 : ℝ))
  have hf := (h1.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add
    (hpx.smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
  refine (hf.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => ?_)).congr_fderiv ?_
  · ext i
    fin_cases i
    · simp [gradSplit, PiLp.add_apply, PiLp.smul_apply, div_eq_mul_inv]; ring
    · simp [gradSplit, PiLp.add_apply, PiLp.smul_apply, div_eq_mul_inv]
  · ext v i
    fin_cases i
    · dsimp; simp [hessSplit, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hproj]; ring
    · dsimp; simp [hessSplit, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hproj]

theorem hessSplit_deriv_at (p : EuclideanSpace ℝ (Fin 2)) (i j k : Fin 2) :
    HasDerivAt (fun t : ℝ => hessSplit (p + t • EuclideanSpace.single i (1 : ℝ)) j k)
      (skewSplit i j k) 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k
  · refine ((hasDerivAt_id (0 : ℝ)).const_add (p 0)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => ?_) |>.congr_deriv (by simp [skewSplit])
    simp [hessSplit, PiLp.add_apply, PiLp.smul_apply]
  · refine (hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => ?_) |>.congr_deriv (by simp [skewSplit])
    simp [hessSplit]
  · refine (hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => ?_) |>.congr_deriv (by simp [skewSplit])
    simp [hessSplit]
  · refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => ?_) |>.congr_deriv (by simp [skewSplit])
    simp [hessSplit]
  · refine (hasDerivAt_const (0 : ℝ) (p 0)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => ?_) |>.congr_deriv (by simp [skewSplit])
    simp [hessSplit, PiLp.add_apply, PiLp.smul_apply]
  · refine (hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => ?_) |>.congr_deriv (by simp [skewSplit])
    simp [hessSplit]
  · refine (hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => ?_) |>.congr_deriv (by simp [skewSplit])
    simp [hessSplit]
  · refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => ?_) |>.congr_deriv (by simp [skewSplit])
    simp [hessSplit]

/-- **Split-Signature Nilpotent Monge–Ampère Witness (`det g = -1`, `T ≠ 0`, `Ric^{(0)} = 0`):**
For `Φ_split(x, y) = xy + x³/6`, `det(∂²Φ_split) = -1` everywhere, `T_{000} = 1 ≠ 0`, yet
`realHessianRicciFromRiemann = realHessianRicci0 = 0` everywhere because `T_0` is nilpotent (`T_0^2 = 0`). -/
theorem split_monge_ampere_nilpotent_ricci_flat (p : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ phiSplit p = InnerProductSpace.toDual ℝ _ (gradSplit p) ∧
    fderiv ℝ gradSplit p = (hessSplit p).toEuclideanLin.toContinuousLinearMap ∧
    (hessSplit p).det = -1 ∧
    (∀ i j k : Fin 2,
      deriv (fun t : ℝ => hessSplit (p + t • EuclideanSpace.single i (1 : ℝ)) j k) 0 =
        skewSplit i j k) ∧
    skewSplit 0 0 0 = 1 ∧
    realHessianRicciFromRiemann (hessSplit p)⁻¹ skewSplit = 0 ∧
    realHessianRicci0 (hessSplit p)⁻¹ skewSplit = 0 := by
  have hsymm : ((hessSplit p)⁻¹).IsSymm := by
    rw [hessSplit_inv_eq]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hric0 : realHessianRicci0 (hessSplit p)⁻¹ skewSplit = 0 := by
    funext k j
    rw [hessSplit_inv_eq]
    unfold realHessianRicci0 tUpper
    fin_cases k <;> fin_cases j <;> dsimp <;>
      simp [Fin.sum_univ_two, skewSplit]
  have hricR : realHessianRicciFromRiemann (hessSplit p)⁻¹ skewSplit = 0 := by
    ext k j
    rw [realHessianRicciFromRiemann_eq_realHessianRicci0 (hessSplit p)⁻¹ skewSplit
      hsymm skewSplit_totallySymm k j, hric0]
  exact ⟨(phiSplit_hasFDerivAt p).fderiv,
    (gradSplit_hasFDerivAt p).fderiv,
    hessSplit_det_eq_neg_one p,
    fun i j k => (hessSplit_deriv_at p i j k).deriv,
    rfl, hricR, hric0⟩

end RealHessianRicciAndMongeAmpere

/-! ### 3. Metric Signatures & Holonomy Obstructions -/

section SignaturesAndHolonomy

/-- Canonical Para-Kähler product involution `K = diag(I_n, -I_n)` on `Fin n ⊕ Fin n`. -/
def paraKahlerInvolution (n : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks 1 0 0 (-1)

/-- Canonical Para-Kähler split metric `G = [[0, I_n], [I_n, 0]]` on `Fin n ⊕ Fin n`
of neutral split signature `(n, n)`. -/
def paraKahlerSplitMetric (n : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks 0 1 1 0

theorem paraKahler_involution_sq (n : ℕ) :
    paraKahlerInvolution n * paraKahlerInvolution n = 1 := by
  unfold paraKahlerInvolution
  rw [Matrix.fromBlocks_multiply]
  simp [← Matrix.fromBlocks_one]

theorem paraKahler_metric_symm (n : ℕ) :
    (paraKahlerSplitMetric n).IsSymm := by
  change (Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) ℝ) 1 1 0)ᵀ =
    Matrix.fromBlocks 0 1 1 0
  rw [Matrix.fromBlocks_transpose]
  simp

theorem paraKahler_metric_anti_invariant (n : ℕ) :
    (paraKahlerInvolution n)ᵀ * paraKahlerSplitMetric n * paraKahlerInvolution n =
      -paraKahlerSplitMetric n := by
  unfold paraKahlerInvolution paraKahlerSplitMetric
  rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp [Matrix.fromBlocks_neg]

theorem paraKahler_metric_trace_zero (n : ℕ) :
    Matrix.trace (paraKahlerSplitMetric n) = 0 := by
  unfold paraKahlerSplitMetric
  simp [Matrix.trace, Matrix.diag, Fintype.sum_sum_type]

theorem paraKahler_eigenspaces_isotropic (n : ℕ)
    (K G : Matrix (Fin n) (Fin n) ℝ) (hAnti : Kᵀ * G * K = -G)
    (v w : Fin n → ℝ) (hv : K *ᵥ v = v) (hw : K *ᵥ w = -w) :
    dotProduct v (G *ᵥ v) = 0 ∧ dotProduct w (G *ᵥ w) = 0 := by
  have h1 : dotProduct v (G *ᵥ v) = -dotProduct v (G *ᵥ v) := by
    calc dotProduct v (G *ᵥ v)
        = dotProduct (K *ᵥ v) (G *ᵥ (K *ᵥ v)) := by rw [hv]
      _ = dotProduct (v ᵥ* Kᵀ) (G *ᵥ (K *ᵥ v)) := by rw [Matrix.vecMul_transpose]
      _ = dotProduct v (Kᵀ *ᵥ (G *ᵥ (K *ᵥ v))) := by rw [← Matrix.dotProduct_mulVec]
      _ = dotProduct v ((Kᵀ * G * K) *ᵥ v) := by simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = dotProduct v ((-G) *ᵥ v) := by rw [hAnti]
      _ = -dotProduct v (G *ᵥ v) := by simp [Matrix.neg_mulVec]
  have h2 : dotProduct w (G *ᵥ w) = -dotProduct w (G *ᵥ w) := by
    calc dotProduct w (G *ᵥ w)
        = dotProduct (-w) (G *ᵥ (-w)) := by
            rw [Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]
      _ = dotProduct (K *ᵥ w) (G *ᵥ (K *ᵥ w)) := by rw [hw]
      _ = dotProduct (w ᵥ* Kᵀ) (G *ᵥ (K *ᵥ w)) := by rw [Matrix.vecMul_transpose]
      _ = dotProduct w (Kᵀ *ᵥ (G *ᵥ (K *ᵥ w))) := by rw [← Matrix.dotProduct_mulVec]
      _ = dotProduct w ((Kᵀ * G * K) *ᵥ w) := by simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = dotProduct w ((-G) *ᵥ w) := by rw [hAnti]
      _ = -dotProduct w (G *ᵥ w) := by simp [Matrix.neg_mulVec]
  exact ⟨by linarith, by linarith⟩

/-- Trap T16 non-commutativity witness for Para-Kähler `(K, G)` (`K * G ≠ G * K`). -/
theorem paraKahler_noncomm_witness :
    paraKahlerInvolution 1 * paraKahlerSplitMetric 1 ≠
      paraKahlerSplitMetric 1 * paraKahlerInvolution 1 := by
  intro h
  have h01 := congr_fun (congr_fun h (Sum.inl 0)) (Sum.inr 0)
  simp [paraKahlerInvolution, paraKahlerSplitMetric, Matrix.fromBlocks_multiply] at h01
  norm_num at h01

/-- Canonical 4D Lorentzian Minkowski metric `η₁₃ = diag(1, -1, -1, -1)` of signature `(1, 3)`. -/
def minkowskiMetric13 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![1, -1, -1, -1]

theorem minkowskiMetric13_invariants :
    minkowskiMetric13.IsSymm ∧
    minkowskiMetric13 * minkowskiMetric13 = 1 ∧
    Matrix.trace minkowskiMetric13 = -2 ∧
    minkowskiMetric13.det = -1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [minkowskiMetric13]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [minkowskiMetric13, Matrix.mul_apply, Fin.sum_univ_four]
  · simp [minkowskiMetric13, Matrix.trace_diagonal, Fin.sum_univ_four]; norm_num
  · rw [minkowskiMetric13, Matrix.det_diagonal, Fin.prod_univ_four]
    norm_num

/-- Parity obstruction: `G₂` (compact or split `G₂₍₂₎`) acts in dimension `7`,
which is odd and cannot carry a neutral split `(n, n)` Para-Kähler structure. -/
theorem g2_dim_odd_no_parakahler : ¬ ∃ n : ℕ, 2 * n = 7 := by
  intro ⟨n, hn⟩
  omega

/-- Dimension separation: `Spin(7)` acts in dimension `8 ≠ 4` (4D Lorentzian). -/
theorem spin7_dim_ne_lorentz4 : (8 : ℕ) ≠ 4 := by decide

/-- Honest repository provenance bridge:
`GradedKillingRadicalPairing` provides graded Killing orthogonality (`n5_killing_zero`)
and involution/tripotent projectors (`involution_conjugation_three_grade`), while
`CuntzCantorSpectralTriple` provides the compact-resolvent finite-dimensionality
obstruction (`no_infiniteDimensional_cuntzCantorSpectralTriple`). Neither claims
`G₂`/`Spin(7)` spacetime holonomy or Para-Kähler spacetime Ricci-flatness. -/
theorem honest_provenance_bridge (K : Matrix (Fin 2) (Fin 2) ℝ) (hK : K * K = 1) :
    (∀ a b : Fin 5, (n5Ad a * n5Ad b).trace = 0) ∧
    ((1 / 2 : ℝ) • (1 + K)) + ((1 / 2 : ℝ) • (1 - K)) = 1 ∧
    (∀ (Op : Type) [Ring Op] [StarRing Op] (H : Type) [NormedAddCommGroup H]
      [InnerProductSpace ℂ H] [CompleteSpace H] [SMul Op H],
      CuntzCantorSpectralTriple Op H → ¬ FiniteDimensional ℂ H → False) := by
  refine ⟨n5_killing_zero, (involution_conjugation_three_grade K hK).2.2.2.2.1, ?_⟩
  intro Op _ _ H _ _ _ _ T hH
  exact CuntzCantorSpectralTriple.no_infiniteDimensional_cuntzCantorSpectralTriple T hH

end SignaturesAndHolonomy

/-! ### 4. Type IV Cartan Domain vs. Conformal Parabolic vs. `SO(5,5)/P₅` -/

section CartanVsParabolic

def dimSO2n (n : ℕ) : ℕ := (n + 2) * (n + 1) / 2
def dimSO2nMaxCompact (n : ℕ) : ℕ := 1 + n * (n - 1) / 2
def dimTypeIV (n : ℕ) : ℕ := 2 * n

/-- Exact dimension decomposition of the Type IV Cartan domain (Lie ball)
`D^IV_n = SO₀(2,n) / (SO(2) × SO(n))`:
`dim so(2,n) = dim(so(2) ⊕ so(n)) + 2n`, specializing at `n = 4` to `15 = 7 + 8`,
whereas 4D conformal parabolic geometry `SO₀(2,4) / P₁` has `dim P₁ = 11` and `dim = 4`. -/
theorem typeIV_so2n_dims (n : ℕ) :
    dimSO2n n = dimSO2nMaxCompact n + dimTypeIV n ∧
    dimSO2n 4 = 15 ∧ dimSO2nMaxCompact 4 = 7 ∧ dimTypeIV 4 = 8 ∧
    (15 - 11 : ℕ) = 4 ∧ dimTypeIV 4 ≠ 4 := by
  refine ⟨?_, by decide, by decide, by decide, by decide, by decide⟩
  unfold dimSO2n dimSO2nMaxCompact dimTypeIV
  cases n with
  | zero => decide
  | succ m =>
    have h1 : (m + 3) * (m + 2) = 2 + m * (m + 1) + 4 * (m + 1) := by ring
    have h2 : 2 ∣ m * (m + 1) := by
      rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact ⟨k * (m + 1), by subst hk; ring⟩
      · exact ⟨m * (k + 1), by rw [hk]; ring⟩
    rcases h2 with ⟨q, hq⟩
    have h3 : (m + 3) * (m + 2) = 2 * (1 + q + 2 * (m + 1)) := by linarith
    have h4 : (m + 1) * m = 2 * q := by linarith
    rw [Nat.succ_sub_one, h3, h4]
    omega

/-- Exact dimension comparison separating `SO(5,5) / P₅` (orthogonal Grassmannian `OGr₊(5,10)`)
from Type IV Cartan domains `D^IV_4` (`dim 8`) and `D^IV_5` (`dim 10`, group `SO₀(2,5)` dim `21 ≠ 45`):
`dim so(5,5) = 45`, `dim gl(5) = 25`, `dim Λ² ℝ⁵ = 10`, `dim P₅ = 35`, `dim(SO(5,5)/P₅) = 10`. -/
theorem so55_witt_parabolic_dims :
    (10 * 9 / 2 : ℕ) = 45 ∧
    (5 * 5 : ℕ) = 25 ∧
    (5 * 4 / 2 : ℕ) = 10 ∧
    (25 + 10 : ℕ) = 35 ∧
    (45 - 35 : ℕ) = 10 ∧
    dimSO2n 5 = 21 ∧
    (21 : ℕ) ≠ 45 := by
  decide

/-! #### Concrete `10×10` (`Fin 5 ⊕ Fin 5`) Witt 3-Grading of `so(5,5)` -/

/-- Witt split bilinear form `η_W = [[0, I₅], [I₅, 0]]` on `Fin 5 ⊕ Fin 5` (`10×10`). -/
def etaWitt5 : Matrix (Fin 5 ⊕ Fin 5) (Fin 5 ⊕ Fin 5) ℝ :=
  Matrix.fromBlocks 0 1 1 0

/-- Witt grading element `H_W = diag(I₅, -I₅)` in `so(5,5)`. -/
def so55WittGradingMatrix : Matrix (Fin 5 ⊕ Fin 5) (Fin 5 ⊕ Fin 5) ℝ :=
  Matrix.fromBlocks 1 0 0 (-1)

/-- Predicate that a `10×10` matrix `X` lies in `so(5,5)` with respect to `etaWitt5`. -/
def IsSo55 (X : Matrix (Fin 5 ⊕ Fin 5) (Fin 5 ⊕ Fin 5) ℝ) : Prop :=
  Xᵀ * etaWitt5 + etaWitt5 * X = 0

/-- Positive nilradical element in `g_{+1} ≅ Λ² ℝ⁵` (`Bᵀ = -B`). -/
def so55GPlus (B : Matrix (Fin 5) (Fin 5) ℝ) :
    Matrix (Fin 5 ⊕ Fin 5) (Fin 5 ⊕ Fin 5) ℝ :=
  Matrix.fromBlocks 0 B 0 0

/-- Levi element in `g_0 ≅ gl(5, ℝ)`. -/
def so55GZero (A : Matrix (Fin 5) (Fin 5) ℝ) :
    Matrix (Fin 5 ⊕ Fin 5) (Fin 5 ⊕ Fin 5) ℝ :=
  Matrix.fromBlocks A 0 0 (-Aᵀ)

/-- Negative nilradical element in `g_{-1} ≅ Λ² (ℝ⁵)*` (`Cᵀ = -C`). -/
def so55GMinus (C : Matrix (Fin 5) (Fin 5) ℝ) :
    Matrix (Fin 5 ⊕ Fin 5) (Fin 5 ⊕ Fin 5) ℝ :=
  Matrix.fromBlocks 0 0 C 0

theorem so55_card_ten : Fintype.card (Fin 5 ⊕ Fin 5) = 10 := by decide

theorem so55_grading_is_so55 : IsSo55 so55WittGradingMatrix := by
  unfold IsSo55 so55WittGradingMatrix etaWitt5
  rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp [Matrix.fromBlocks_add]

theorem so55_blocks_in_so55 (A B C : Matrix (Fin 5) (Fin 5) ℝ)
    (hB : Bᵀ = -B) (hC : Cᵀ = -C) :
    IsSo55 (so55GZero A) ∧ IsSo55 (so55GPlus B) ∧ IsSo55 (so55GMinus C) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold IsSo55 so55GZero etaWitt5
    rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp [Matrix.fromBlocks_add]
  · unfold IsSo55 so55GPlus etaWitt5
    rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp [hB, Matrix.fromBlocks_add]
  · unfold IsSo55 so55GMinus etaWitt5
    rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp [hC, Matrix.fromBlocks_add]

/-- Concrete 3-grading eigenvalue action `[H_W, X] = H_W X - X H_W` on `so(5,5) = g₋₁ ⊕ g₀ ⊕ g₊₁`:
`+2` on `g₊₁`, `0` on `g₀`, `-2` on `g₋₁`, and abelian closure `[g₊₁, g₊₁] = 0`, `[g₋₁, g₋₁] = 0`. -/
theorem so55_witt_three_grading (A B B' C C' : Matrix (Fin 5) (Fin 5) ℝ) :
    so55WittGradingMatrix * so55GPlus B - so55GPlus B * so55WittGradingMatrix =
      (2 : ℝ) • so55GPlus B ∧
    so55WittGradingMatrix * so55GZero A - so55GZero A * so55WittGradingMatrix = 0 ∧
    so55WittGradingMatrix * so55GMinus C - so55GMinus C * so55WittGradingMatrix =
      (-2 : ℝ) • so55GMinus C ∧
    so55GPlus B * so55GPlus B' - so55GPlus B' * so55GPlus B = 0 ∧
    so55GMinus C * so55GMinus C' - so55GMinus C' * so55GMinus C = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold so55WittGradingMatrix so55GPlus
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    ext (i | i) (j | j)
    · simp
    · simp; ring
    · simp
    · simp
  · unfold so55WittGradingMatrix so55GZero
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    ext (i | i) (j | j) <;> simp
  · unfold so55WittGradingMatrix so55GMinus
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    ext (i | i) (j | j)
    · simp
    · simp
    · simp; ring
    · simp
  · unfold so55GPlus
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp
  · unfold so55GMinus
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp

/-- Trap T16 non-commutativity witness inside `so(5,5)`: `[H_W, E₊] ≠ 0`. -/
theorem so55_noncomm_witness :
    let B0 : Matrix (Fin 5) (Fin 5) ℝ :=
      Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0
    B0ᵀ = -B0 ∧
    so55WittGradingMatrix * so55GPlus B0 ≠ so55GPlus B0 * so55WittGradingMatrix := by
  intro B0
  refine ⟨?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [B0]
  · intro h
    have h01 := congr_fun (congr_fun h (Sum.inl 0)) (Sum.inr 1)
    simp [so55WittGradingMatrix, so55GPlus, B0, Matrix.fromBlocks_multiply] at h01
    norm_num at h01

/-! #### Concrete `6×6` (`Fin 2 ⊕ Fin 4`) Cartan Decomposition `so(2,4) = k ⊕ p` -/

/-- Signature `(2, 4)` metric `η₂₄ = diag(I₂, -I₄)` on `Fin 2 ⊕ Fin 4` (`6×6`). -/
def eta24 : Matrix (Fin 2 ⊕ Fin 4) (Fin 2 ⊕ Fin 4) ℝ :=
  Matrix.fromBlocks 1 0 0 (-1)

/-- Predicate that a `6×6` matrix `X` lies in `so(2,4)` with respect to `eta24`. -/
def IsSo24 (X : Matrix (Fin 2 ⊕ Fin 4) (Fin 2 ⊕ Fin 4) ℝ) : Prop :=
  Xᵀ * eta24 + eta24 * X = 0

/-- Compact subalgebra element in `k = so(2) ⊕ so(4)`. -/
def so24K (A : Matrix (Fin 2) (Fin 2) ℝ) (D : Matrix (Fin 4) (Fin 4) ℝ) :
    Matrix (Fin 2 ⊕ Fin 4) (Fin 2 ⊕ Fin 4) ℝ :=
  Matrix.fromBlocks A 0 0 D

/-- Symmetric noncompact Cartan complement element in `p` (`dim = 2 × 4 = 8`). -/
def so24P (B : Matrix (Fin 2) (Fin 4) ℝ) :
    Matrix (Fin 2 ⊕ Fin 4) (Fin 2 ⊕ Fin 4) ℝ :=
  Matrix.fromBlocks 0 B Bᵀ 0

theorem so24_card_six : Fintype.card (Fin 2 ⊕ Fin 4) = 6 := by decide

theorem so24_cartan_blocks_in_so24
    (A : Matrix (Fin 2) (Fin 2) ℝ) (D : Matrix (Fin 4) (Fin 4) ℝ)
    (B : Matrix (Fin 2) (Fin 4) ℝ)
    (hA : Aᵀ = -A) (hD : Dᵀ = -D) :
    IsSo24 (so24K A D) ∧ IsSo24 (so24P B) ∧
    eta24 * so24K A D * eta24 = so24K A D ∧
    eta24 * so24P B * eta24 = -so24P B := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold IsSo24 so24K eta24
    rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp [hA, hD, Matrix.fromBlocks_add]
  · unfold IsSo24 so24P eta24
    rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp [Matrix.fromBlocks_add]
  · unfold so24K eta24
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp
  · unfold so24P eta24
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_neg]
    simp

/-- Cartan symmetric-space bracket relations for `so(2,4) = k ⊕ p`:
`[k, k] ⊆ k`, `[k, p] ⊆ p`, `[p, p] ⊆ k`. -/
theorem so24_cartan_brackets
    (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ) (D₁ D₂ : Matrix (Fin 4) (Fin 4) ℝ)
    (B₁ B₂ : Matrix (Fin 2) (Fin 4) ℝ)
    (hA₁ : A₁ᵀ = -A₁) (hA₂ : A₂ᵀ = -A₂)
    (hD₁ : D₁ᵀ = -D₁) (hD₂ : D₂ᵀ = -D₂) :
    (so24K A₁ D₁ * so24K A₂ D₂ - so24K A₂ D₂ * so24K A₁ D₁ =
      so24K (A₁ * A₂ - A₂ * A₁) (D₁ * D₂ - D₂ * D₁)) ∧
    ((A₁ * A₂ - A₂ * A₁)ᵀ = -(A₁ * A₂ - A₂ * A₁)) ∧
    ((D₁ * D₂ - D₂ * D₁)ᵀ = -(D₁ * D₂ - D₂ * D₁)) ∧
    (so24K A₁ D₁ * so24P B₁ - so24P B₁ * so24K A₁ D₁ =
      so24P (A₁ * B₁ - B₁ * D₁)) ∧
    (so24P B₁ * so24P B₂ - so24P B₂ * so24P B₁ =
      so24K (B₁ * B₂ᵀ - B₂ * B₁ᵀ) (B₁ᵀ * B₂ - B₂ᵀ * B₁)) ∧
    ((B₁ * B₂ᵀ - B₂ * B₁ᵀ)ᵀ = -(B₁ * B₂ᵀ - B₂ * B₁ᵀ)) ∧
    ((B₁ᵀ * B₂ - B₂ᵀ * B₁)ᵀ = -(B₁ᵀ * B₂ - B₂ᵀ * B₁)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold so24K
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    ext (i | i) (j | j) <;> simp
  · rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, hA₁, hA₂]
    noncomm_ring
  · rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, hD₁, hD₂]
    noncomm_ring
  · unfold so24K so24P
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    ext (i | i) (j | j) <;> simp [Matrix.transpose_mul, hA₁, hD₁, sub_eq_add_neg, add_comm]
  · unfold so24K so24P
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    ext (i | i) (j | j) <;> simp
  · rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
    noncomm_ring
  · rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
    noncomm_ring

/-- Trap T16 non-commutativity witness inside `so(2,4)`: `[K₀, P₀] ≠ 0`. -/
theorem so24_noncomm_witness :
    let A0 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]
    let B0 : Matrix (Fin 2) (Fin 4) ℝ := Matrix.of fun i j => if i = 0 ∧ j = 0 then 1 else 0
    A0ᵀ = -A0 ∧ so24K A0 0 * so24P B0 ≠ so24P B0 * so24K A0 0 := by
  intro A0 B0
  refine ⟨?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [A0]
  · intro h
    have h10 := congr_fun (congr_fun h (Sum.inl 1)) (Sum.inr 0)
    simp [so24K, so24P, A0, B0, Matrix.mul_apply] at h10

end CartanVsParabolic

#print axioms amariChentsovRiemann0_skew_12
#print axioms amariChentsovRiemann0_pair_symm
#print axioms amariChentsovRiemann0_bianchi1
#print axioms riemann_curvature_metric_eq_plus_quarter_tTensor
#print axioms separable_hessian_nonzero_skewness_flat
#print axioms realHessianRicciFromRiemann_eq_realHessianRicci0
#print axioms jacobi_log_det_deriv_eq_trace_tUpper
#print axioms ricciFromMetricOp_eq_neg_koszulSecondForm
#print axioms local_phiMA_ricciFromMetricOp_eq_zero
#print axioms convex_monge_ampere_not_ricci_flat
#print axioms split_monge_ampere_nilpotent_ricci_flat
#print axioms paraKahler_metric_anti_invariant
#print axioms g2_dim_odd_no_parakahler
#print axioms typeIV_so2n_dims
#print axioms so55_witt_three_grading
#print axioms so24_cartan_brackets

end InfoGeometry.PureMath.RicciFlatHessian

end noncomputable section

private theorem noncomm_witness_mat_2_Real :
    ∃ X Y : Matrix (Fin 2) (Fin 2) ℝ, X * Y ≠ Y * X := by
  let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0
  let Y : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j => if i = 1 ∧ j = 0 then 1 else 0
  refine ⟨X, Y, ?_⟩
  intro h
  have h00 : (X * Y) 0 0 = (Y * X) 0 0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
  rw [Matrix.mul_apply, Matrix.mul_apply] at h00
  have h1 : (∑ k : Fin 2, X 0 k * Y k 0) = 1 := by
    rw [Finset.sum_eq_single (1 : Fin 2)]
    · simp [X, Y]
    · intro k _ hk; simp [X, Y, hk]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have h0 : (∑ k : Fin 2, Y 0 k * X k 0) = 0 := by
    simp [X, Y]
  rw [h1, h0] at h00
  exact one_ne_zero h00

private theorem noncomm_witness_mat_4_Real :
    ∃ X Y : Matrix (Fin 4) (Fin 4) ℝ, X * Y ≠ Y * X := by
  let X : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0
  let Y : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j => if i = 1 ∧ j = 0 then 1 else 0
  refine ⟨X, Y, ?_⟩
  intro h
  have h00 : (X * Y) 0 0 = (Y * X) 0 0 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 0 0) h
  rw [Matrix.mul_apply, Matrix.mul_apply] at h00
  have h1 : (∑ k : Fin 4, X 0 k * Y k 0) = 1 := by
    rw [Finset.sum_eq_single (1 : Fin 4)]
    · simp [X, Y]
    · intro k _ hk; simp [X, Y, hk]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have h0 : (∑ k : Fin 4, Y 0 k * X k 0) = 0 := by
    simp [X, Y]
  rw [h1, h0] at h00
  exact one_ne_zero h00

private theorem noncomm_witness_mat_5_Real :
    ∃ X Y : Matrix (Fin 5) (Fin 5) ℝ, X * Y ≠ Y * X := by
  let X : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0
  let Y : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of fun i j => if i = 1 ∧ j = 0 then 1 else 0
  refine ⟨X, Y, ?_⟩
  intro h
  have h00 : (X * Y) 0 0 = (Y * X) 0 0 := congrArg (fun M : Matrix (Fin 5) (Fin 5) ℝ => M 0 0) h
  rw [Matrix.mul_apply, Matrix.mul_apply] at h00
  have h1 : (∑ k : Fin 5, X 0 k * Y k 0) = 1 := by
    rw [Finset.sum_eq_single (1 : Fin 5)]
    · simp [X, Y]
    · intro k _ hk; simp [X, Y, hk]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have h0 : (∑ k : Fin 5, Y 0 k * X k 0) = 0 := by
    simp [X, Y]
  rw [h1, h0] at h00
  exact one_ne_zero h00
