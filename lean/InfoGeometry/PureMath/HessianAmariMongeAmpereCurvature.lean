/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.PureMath.HessianCurvatureJordan
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Coordinate Hessian Geometry, Monge–Ampère Koszul–Ricci Flatness, and Para-Kähler Bundles

Pure-mathematics formalization complementing `HessianCurvatureJordan.lean` and
`AmariChentsovDualConnections.lean` in general coordinate Hessian geometry:

1. **`HessianJetData n`**:
   Pointwise 2nd-, 3rd-, and 4th-order jet data `(g, T, Q)` of a $C^4$ strictly convex
   potential $\Phi$, with symmetric positive-definite metric $g$, totally symmetric
   Amari–Chentsov tensor $T_{ijk}$, and totally symmetric 4th-derivative jet $Q_{ijkl}$.
2. **Connections, Fréchet Inverse Derivative, & Shima–Koszul Curvature**:
   Levi-Civita (`α = 0`) and `α`-connection Christoffel symbols $\Gamma^{(\alpha)m}_{ij}$,
   exact coordinate derivative $\partial_i g^{-1} = -g^{-1} (\partial_i g) g^{-1}$ via
   Mathlib `HasFDerivAt` (`hasFDerivAt_ringInverse` composed with `x ↦ g x`), cancellation of
   the 4th-derivative $Q$-term in $R^{(\alpha)m}{}_{kij}$, flatness at $\alpha = \pm 1$, and
   lowered $(0, 4)$ Riemann tensor $R^{(0)}_{rkij}$ symmetries and first Bianchi identity.
3. **Curvature Witnesses**:
   Vanishing when $T = 0$ (`hessian_riemann_zero_of_t_zero`) and an explicit $n = 2$ non-zero
   curvature witness for a harmonic cubic potential (`hessian_riemann_nonzero_cubic_witness`).
4. **Monge–Ampère, Koszul Forms, & Ricci-Flatness Separation**:
   First Koszul form $\alpha_k$, second Koszul / Kähler–Ricci form $\beta_{jk}$, Riemannian
   Levi-Civita Ricci contraction identity in terms of $T$ and $\alpha$, separation theorem
   `monge_ampere_koszul_ricci_flat` ($\alpha = 0, \beta = 0 \implies \mathrm{Ric}^{(0)}_{jj} \ge 0$),
   quadratic regime `monge_ampere_riemannian_ricci_flat_of_t_zero`, and explicit $n = 2$ local
   witness with $\alpha = 0, \beta = 0, T \neq 0, \mathrm{Ric}^{(0)} \neq 0$.
5. **Para-Kähler Split-Signature $(n, n)$ Bundle & Dikin Ellipsoid**:
   `ParaKahlerHessianSpace` on $V \times V$ with neutral metric $G$, product structure $K$
   ($K^2 = \mathrm{id}$), anti-isometry, skew symplectic form $\omega$, null/Lagrangian $\pm 1$
   eigenspaces, and $n = 2$ witness; `DikinEllipsoid` with convexity and origin membership.
6. **Trap T16 Non-Commutativity Witnesses**:
   Closed matrix non-commutativity witnesses for `Matrix (Fin 2) (Fin 2) ℝ` and polymorphic
   `Matrix (Fin n) (Fin n) ℝ` ($2 \le n$).
-/

set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator

namespace InfoGeometry.PureMath.HessianAmariMongeAmpereCurvature

open InfoGeometry.PureMath.HessianCurvatureJordan

/-! ### 1. Coordinate Hessian Jet Data `(g, T, Q)` -/

section JetData

/-- Pointwise coordinate jet data `(g, T, Q)` of a strictly convex $C^4$ Hessian potential
at a basepoint in `ℝⁿ`: positive-definite symmetric metric `g`, totally symmetric 3-tensor `T`,
and totally symmetric 4-tensor `Q`. -/
structure HessianJetData (n : ℕ) where
  g : Matrix (Fin n) (Fin n) ℝ
  g_symm : g.IsSymm
  g_pos : g.PosDef
  T : Fin n → Fin n → Fin n → ℝ
  T_symm_12 : ∀ i j k, T i j k = T j i k
  T_symm_23 : ∀ i j k, T i j k = T i k j
  Q : Fin n → Fin n → Fin n → Fin n → ℝ
  Q_symm_12 : ∀ i j k l, Q i j k l = Q j i k l
  Q_symm_23 : ∀ i j k l, Q i j k l = Q i k j l
  Q_symm_34 : ∀ i j k l, Q i j k l = Q i j l k

/-- Trivial flat Euclidean `HessianJetData n` witness (`g = Iₙ`, `T = 0`, `Q = 0`). -/
instance instInhabitedHessianJetData (n : ℕ) : Inhabited (HessianJetData n) :=
  ⟨{ g := 1
     g_symm := Matrix.isSymm_one
     g_pos := Matrix.PosDef.one
     T := fun _ _ _ => 0
     T_symm_12 := fun _ _ _ => rfl
     T_symm_23 := fun _ _ _ => rfl
     Q := fun _ _ _ _ => 0
     Q_symm_12 := fun _ _ _ _ => rfl
     Q_symm_23 := fun _ _ _ _ => rfl
     Q_symm_34 := fun _ _ _ _ => rfl }⟩

namespace HessianJetData

variable {n : ℕ} (data : HessianJetData n)

lemma t_symm_13 (i j k : Fin n) : data.T i j k = data.T k j i := by
  rw [data.T_symm_12, data.T_symm_23, data.T_symm_12]

lemma t_symm_231 (i j k : Fin n) : data.T i j k = data.T j k i := by
  rw [data.T_symm_12, data.T_symm_23]

lemma t_symm_312 (i j k : Fin n) : data.T i j k = data.T k i j := by
  rw [data.T_symm_23, data.T_symm_12]

lemma q_symm_13 (i j k l : Fin n) : data.Q i j k l = data.Q k j i l := by
  rw [data.Q_symm_12, data.Q_symm_23, data.Q_symm_12]

lemma q_symm_24 (i j k l : Fin n) : data.Q i j k l = data.Q i l k j := by
  rw [data.Q_symm_23, data.Q_symm_34, data.Q_symm_23]

lemma q_symm_14 (i j k l : Fin n) : data.Q i j k l = data.Q l j k i := by
  rw [data.Q_symm_12, data.q_symm_24, data.Q_symm_12]

/-- Inverse metric `g⁻¹`. -/
def ginv : Matrix (Fin n) (Fin n) ℝ := data.g⁻¹

@[simp]
lemma ginv_def : data.ginv = data.g⁻¹ := rfl

lemma ginv_pos : data.ginv.PosDef := data.g_pos.inv

lemma ginv_symm : data.ginv.IsSymm := data.ginv_pos.isHermitian

lemma ginv_symm_apply (a b : Fin n) : data.ginv a b = data.ginv b a := by
  simpa using congr_fun (congr_fun data.ginv_symm.eq b) a

lemma g_mul_ginv : data.g * data.ginv = 1 :=
  Matrix.mul_nonsing_inv data.g (isUnit_iff_ne_zero.mpr data.g_pos.det_pos.ne')

lemma ginv_mul_g : data.ginv * data.g = 1 :=
  Matrix.nonsing_inv_mul data.g (isUnit_iff_ne_zero.mpr data.g_pos.det_pos.ne')

lemma g_mul_ginv_entry (r a : Fin n) :
    ∑ m : Fin n, data.g r m * data.ginv m a = if r = a then 1 else 0 := by
  have h := congr_fun (congr_fun data.g_mul_ginv r) a
  simpa [Matrix.mul_apply, Matrix.one_apply] using h

/-- Symmetric matrix slice `T_j` with entries `(T_j)_{ab} = T_{jab}`. -/
def tSlice (j : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun a b => data.T j a b

lemma t_slice_is_symm (j : Fin n) : (data.tSlice j).IsSymm := by
  ext a b
  simpa [tSlice] using data.T_symm_23 j b a

end HessianJetData

end JetData

/-! ### 2. `α`-Connections, `HasFDerivAt` Inverse Derivative, and Hessian Riemann Curvature -/

section ConnectionsAndCurvature

variable {n : ℕ}

/-- Levi-Civita (`α = 0`) Christoffel symbols `Γ^(0)m_ij = (1/2) ∑ p, g⁻¹ m p * T i j p`. -/
def christoffelLeviCivita (data : HessianJetData n) (m i j : Fin n) : ℝ :=
  (1 / 2 : ℝ) * ∑ p : Fin n, data.ginv m p * data.T i j p

/-- Amari `α`-connection Christoffel symbols `Γ^(α)m_ij = ((1 - α)/2) ∑ p, g⁻¹ m p * T i j p`. -/
def christoffelAlpha (data : HessianJetData n) (α : ℝ) (m i j : Fin n) : ℝ :=
  ((1 - α) / 2 : ℝ) * ∑ p : Fin n, data.ginv m p * data.T i j p

theorem christoffel_alpha_zero (data : HessianJetData n) (m i j : Fin n) :
    christoffelAlpha data 0 m i j = christoffelLeviCivita data m i j := by
  unfold christoffelAlpha christoffelLeviCivita
  norm_num

theorem christoffel_alpha_plus_one (data : HessianJetData n) (m i j : Fin n) :
    christoffelAlpha data 1 m i j = 0 := by
  unfold christoffelAlpha
  norm_num

theorem christoffel_alpha_minus_one (data : HessianJetData n) (m i j : Fin n) :
    christoffelAlpha data (-1) m i j = 2 * christoffelLeviCivita data m i j := by
  unfold christoffelAlpha christoffelLeviCivita
  ring

theorem christoffel_alpha_symm (data : HessianJetData n) (α : ℝ) (m i j : Fin n) :
    christoffelAlpha data α m i j = christoffelAlpha data α m j i := by
  unfold christoffelAlpha
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [data.T_symm_12 i j p]

private def entryCLM (m p : Fin n) : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => M m p
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

@[simp]
private lemma entry_clm_apply (m p : Fin n) (M : Matrix (Fin n) (Fin n) ℝ) :
    entryCLM m p M = M m p := rfl

private lemma has_fderiv_at_matrix_inv_self {X : Matrix (Fin n) (Fin n) ℝ} (hX : IsUnit X) :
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

/-- Exact Fréchet derivative of `y ↦ (gMap y)⁻¹` via Mathlib `hasFDerivAt_ringInverse`
composed with a differentiable metric field `gMap : E → Matrix (Fin n) (Fin n) ℝ`:
`D(g⁻¹)(v) = -g(x)⁻¹ * (dg v) * g(x)⁻¹`. -/
theorem has_fderiv_at_inv_metric_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {gMap : E → Matrix (Fin n) (Fin n) ℝ} {dg : E →L[ℝ] Matrix (Fin n) (Fin n) ℝ}
    {x : E} (hg : HasFDerivAt gMap dg x) (hpos : (gMap x).PosDef) :
    HasFDerivAt (fun y => (gMap y)⁻¹)
      ((-ContinuousLinearMap.mulLeftRight ℝ (Matrix (Fin n) (Fin n) ℝ) (gMap x)⁻¹ (gMap x)⁻¹).comp dg)
      x :=
  (has_fderiv_at_matrix_inv_self hpos.isUnit).comp x hg

/-- Coordinate partial derivative of the inverse metric along `e_i = Pi.single i 1`:
`∂_i g⁻¹ = -g⁻¹ (∂_i g) g⁻¹`, both in matrix form and entrywise. -/
theorem coord_deriv_inv_metric_eq
    {gMap : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {dg : (Fin n → ℝ) →L[ℝ] Matrix (Fin n) (Fin n) ℝ}
    {x : Fin n → ℝ} (hg : HasFDerivAt gMap dg x) (hpos : (gMap x).PosDef)
    (i m p : Fin n) :
    fderiv ℝ (fun y => (gMap y)⁻¹) x (Pi.single i 1) =
      -(gMap x)⁻¹ * dg (Pi.single i 1) * (gMap x)⁻¹ ∧
    (fderiv ℝ (fun y => (gMap y)⁻¹) x (Pi.single i 1)) m p =
      -∑ a : Fin n, ∑ b : Fin n, (gMap x)⁻¹ m a * dg (Pi.single i 1) a b * (gMap x)⁻¹ b p := by
  have hF := has_fderiv_at_inv_metric_comp hg hpos
  have hmat : fderiv ℝ (fun y => (gMap y)⁻¹) x (Pi.single i 1) =
      -(gMap x)⁻¹ * dg (Pi.single i 1) * (gMap x)⁻¹ := by
    rw [hF.fderiv]
    simp only [ContinuousLinearMap.comp_apply, neg_apply,
      ContinuousLinearMap.mulLeftRight_apply]
    noncomm_ring
  refine ⟨hmat, ?_⟩
  rw [hmat]
  simp only [Matrix.neg_apply, Matrix.mul_apply, Finset.sum_neg_distrib, neg_mul]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_mul]

/-- Exact Fréchet derivative of the coordinate `α`-Christoffel field
`y ↦ ((1 - α) / 2) * ∑ p, (gMap y)⁻¹ m p * TMap y j k p` along `e_i = Pi.single i 1`,
proved from `hasFDerivAt_ringInverse` and product/sum differentiation rules. -/
theorem coord_deriv_christoffel_alpha_fderiv
    (data : HessianJetData n) (α : ℝ)
    {gMap : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {dg : (Fin n → ℝ) →L[ℝ] Matrix (Fin n) (Fin n) ℝ}
    {TMap : (Fin n → ℝ) → Fin n → Fin n → Fin n → ℝ}
    {dT : Fin n → Fin n → Fin n → ((Fin n → ℝ) →L[ℝ] ℝ)}
    {x : Fin n → ℝ}
    (hgx : gMap x = data.g) (hTx : TMap x = data.T)
    (hg : HasFDerivAt gMap dg x)
    (hdg : ∀ i a b, dg (Pi.single i 1) a b = data.T i a b)
    (hT : ∀ j k p, HasFDerivAt (fun y => TMap y j k p) (dT j k p) x)
    (hdT : ∀ i j k p, dT j k p (Pi.single i 1) = data.Q i j k p)
    (m i j k : Fin n) :
    fderiv ℝ (fun y => ((1 - α) / 2 : ℝ) * ∑ p : Fin n, (gMap y)⁻¹ m p * TMap y j k p) x
        (Pi.single i 1) =
      ((1 - α) / 2 : ℝ) *
        (∑ p : Fin n, data.ginv m p * data.Q i j k p -
          ∑ a : Fin n, ∑ b : Fin n, ∑ p : Fin n,
            data.ginv m a * data.ginv b p * data.T i a b * data.T j k p) := by
  have hpos : (gMap x).PosDef := by simpa [hgx] using data.g_pos
  have hInv := has_fderiv_at_inv_metric_comp hg hpos
  let dInv :=
    (-ContinuousLinearMap.mulLeftRight ℝ (Matrix (Fin n) (Fin n) ℝ) (gMap x)⁻¹ (gMap x)⁻¹).comp dg
  have hTerm : ∀ p : Fin n,
      HasFDerivAt (fun y => (gMap y)⁻¹ m p * TMap y j k p)
        ((gMap x)⁻¹ m p • dT j k p + TMap x j k p • ((entryCLM m p).comp dInv)) x := by
    intro p
    have hEntry : HasFDerivAt (fun y => (gMap y)⁻¹ m p) ((entryCLM m p).comp dInv) x :=
      (entryCLM m p).hasFDerivAt.comp x hInv
    exact hEntry.mul (hT j k p)
  have hSum :
      HasFDerivAt (fun y => ∑ p : Fin n, (gMap y)⁻¹ m p * TMap y j k p)
        (∑ p : Fin n, ((gMap x)⁻¹ m p • dT j k p +
          TMap x j k p • ((entryCLM m p).comp dInv))) x := by
    convert HasFDerivAt.sum fun p _ => hTerm p
    simp only [Finset.sum_apply]
  have hFull := hSum.const_mul ((1 - α) / 2 : ℝ)
  rw [hFull.fderiv]
  simp only [smul_apply, sum_apply, add_apply, ContinuousLinearMap.comp_apply,
    entry_clm_apply, smul_eq_mul]
  have hdInv : ∀ p : Fin n,
      dInv (Pi.single i 1) m p =
        -∑ a : Fin n, ∑ b : Fin n, data.ginv m a * data.T i a b * data.ginv b p := by
    intro p
    have hmat : dInv (Pi.single i 1) = -(gMap x)⁻¹ * dg (Pi.single i 1) * (gMap x)⁻¹ := by
      simp only [dInv, ContinuousLinearMap.comp_apply, neg_apply,
        ContinuousLinearMap.mulLeftRight_apply]
      noncomm_ring
    rw [hmat, hgx]
    simp only [Matrix.neg_apply, Matrix.mul_apply, Finset.sum_neg_distrib, neg_mul,
      HessianJetData.ginv_def, hdg]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_mul]
  have hsum_simp :
      ∑ p : Fin n, ((gMap x)⁻¹ m p * dT j k p (Pi.single i 1) +
          TMap x j k p * dInv (Pi.single i 1) m p) =
        ∑ p : Fin n, data.ginv m p * data.Q i j k p -
          ∑ a : Fin n, ∑ b : Fin n, ∑ p : Fin n,
            data.ginv m a * data.ginv b p * data.T i a b * data.T j k p := by
    have h1 : ∀ p : Fin n,
        (gMap x)⁻¹ m p * dT j k p (Pi.single i 1) + TMap x j k p * dInv (Pi.single i 1) m p =
          data.ginv m p * data.Q i j k p -
            ∑ a : Fin n, ∑ b : Fin n,
              data.ginv m a * data.ginv b p * data.T i a b * data.T j k p := by
      intro p
      rw [hdInv p, hTx, hgx, hdT i j k p, ← HessianJetData.ginv_def]
      rw [mul_neg, Finset.mul_sum]
      have hreorder :
          (∑ a : Fin n, data.T j k p *
            ∑ b : Fin n, data.ginv m a * data.T i a b * data.ginv b p) =
            ∑ a : Fin n, ∑ b : Fin n,
              data.ginv m a * data.ginv b p * data.T i a b * data.T j k p := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        ring
      rw [hreorder]
      ring
    simp_rw [h1, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
  rw [hsum_simp]

/-- Coordinate derivative `∂_i Γ^(α)m_jk` from jet data `(g, T, Q)`. -/
def coordDerivChristoffelAlpha (data : HessianJetData n) (α : ℝ) (i m j k : Fin n) : ℝ :=
  ((1 - α) / 2 : ℝ) *
    (∑ p : Fin n, data.ginv m p * data.Q i j k p -
      ∑ a : Fin n, ∑ b : Fin n, ∑ p : Fin n,
        data.ginv m a * data.ginv b p * data.T i a b * data.T j k p)

/-- Full coordinate Riemann curvature tensor of the `α`-connection from jet data:
`R^(α)m_{kij} = ∂_i Γ^(α)m_{jk} - ∂_j Γ^(α)m_{ik} + ∑ r (Γ^(α)m_{ir} Γ^(α)r_{jk} - Γ^(α)m_{jr} Γ^(α)r_{ik})`. -/
def coordRiemannAlpha (data : HessianJetData n) (α : ℝ) (m k i j : Fin n) : ℝ :=
  coordDerivChristoffelAlpha data α i m j k - coordDerivChristoffelAlpha data α j m i k +
    ∑ r : Fin n,
      (christoffelAlpha data α m i r * christoffelAlpha data α r j k -
        christoffelAlpha data α m j r * christoffelAlpha data α r i k)

/-- Simplified Hessian Riemann curvature tensor after cancellation of `Q`:
`R^(α)m_{kij} = -((1 - α²)/4) ∑ a b p, g⁻¹_{ma} g⁻¹_{bp} (T_{iab} T_{jkp} - T_{jab} T_{ikp})`. -/
def riemannAlpha (data : HessianJetData n) (α : ℝ) (m k i j : Fin n) : ℝ :=
  -((1 - α ^ 2) / 4 : ℝ) *
    ∑ a : Fin n, ∑ b : Fin n, ∑ p : Fin n,
      data.ginv m a * data.ginv b p * (data.T i a b * data.T j k p - data.T j a b * data.T i k p)

/-- **Cancellation of the 4th-derivative `Q`-term** and exact Shima–Koszul coordinate formula:
`coordRiemannAlpha data α m k i j = riemannAlpha data α m k i j`. -/
theorem coord_riemann_alpha_eq (data : HessianJetData n) (α : ℝ) (m k i j : Fin n) :
    coordRiemannAlpha data α m k i j = riemannAlpha data α m k i j := by
  unfold coordRiemannAlpha coordDerivChristoffelAlpha christoffelAlpha riemannAlpha
  have hQ :
      ∑ p : Fin n, data.ginv m p * data.Q i j k p =
        ∑ p : Fin n, data.ginv m p * data.Q j i k p := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [data.Q_symm_12 i j k p]
  have hDeriv :
      ((1 - α) / 2 : ℝ) *
          (∑ p : Fin n, data.ginv m p * data.Q i j k p -
            ∑ a : Fin n, ∑ b : Fin n, ∑ p : Fin n,
              data.ginv m a * data.ginv b p * data.T i a b * data.T j k p) -
        ((1 - α) / 2 : ℝ) *
          (∑ p : Fin n, data.ginv m p * data.Q j i k p -
            ∑ a : Fin n, ∑ b : Fin n, ∑ p : Fin n,
              data.ginv m a * data.ginv b p * data.T j a b * data.T i k p) =
        -((1 - α) / 2 : ℝ) *
          ∑ a : Fin n, ∑ b : Fin n, ∑ p : Fin n,
            data.ginv m a * data.ginv b p *
              (data.T i a b * data.T j k p - data.T j a b * data.T i k p) := by
    rw [hQ, ← mul_sub]
    have hsub :
        (∑ p : Fin n, data.ginv m p * data.Q j i k p -
            ∑ a : Fin n, ∑ b : Fin n, ∑ p : Fin n,
              data.ginv m a * data.ginv b p * data.T i a b * data.T j k p) -
          (∑ p : Fin n, data.ginv m p * data.Q j i k p -
            ∑ a : Fin n, ∑ b : Fin n, ∑ p : Fin n,
              data.ginv m a * data.ginv b p * data.T j a b * data.T i k p) =
          -(∑ a : Fin n, ∑ b : Fin n, ∑ p : Fin n,
              data.ginv m a * data.ginv b p *
                (data.T i a b * data.T j k p - data.T j a b * data.T i k p)) := by
      have hterm :
          (∑ a : Fin n, ∑ b : Fin n, ∑ p : Fin n,
              data.ginv m a * data.ginv b p * data.T i a b * data.T j k p) -
            (∑ a : Fin n, ∑ b : Fin n, ∑ p : Fin n,
              data.ginv m a * data.ginv b p * data.T j a b * data.T i k p) =
            ∑ a : Fin n, ∑ b : Fin n, ∑ p : Fin n,
              data.ginv m a * data.ginv b p *
                (data.T i a b * data.T j k p - data.T j a b * data.T i k p) := by
        simp only [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun p _ => by ring
      rw [← hterm]
      ring
    rw [hsub, mul_neg, neg_mul]
  have hGamma :
      (∑ r : Fin n,
        ((((1 - α) / 2 : ℝ) * ∑ a : Fin n, data.ginv m a * data.T i r a) *
          (((1 - α) / 2 : ℝ) * ∑ p : Fin n, data.ginv r p * data.T j k p) -
        (((1 - α) / 2 : ℝ) * ∑ a : Fin n, data.ginv m a * data.T j r a) *
          (((1 - α) / 2 : ℝ) * ∑ p : Fin n, data.ginv r p * data.T i k p))) =
        (((1 - α) / 2 : ℝ) * ((1 - α) / 2 : ℝ)) *
          ∑ a : Fin n, ∑ b : Fin n, ∑ p : Fin n,
            data.ginv m a * data.ginv b p *
              (data.T i a b * data.T j k p - data.T j a b * data.T i k p) := by
    have hsingle : ∀ u v : Fin n,
        (∑ r : Fin n,
          (((1 - α) / 2 : ℝ) * ∑ a : Fin n, data.ginv m a * data.T u r a) *
            (((1 - α) / 2 : ℝ) * ∑ p : Fin n, data.ginv r p * data.T v k p)) =
          (((1 - α) / 2 : ℝ) * ((1 - α) / 2 : ℝ)) *
            ∑ a : Fin n, ∑ b : Fin n, ∑ p : Fin n,
              data.ginv m a * data.ginv b p * data.T u a b * data.T v k p := by
      intro u v
      have hfactor : ∀ r : Fin n,
          (((1 - α) / 2 : ℝ) * ∑ a : Fin n, data.ginv m a * data.T u r a) *
            (((1 - α) / 2 : ℝ) * ∑ p : Fin n, data.ginv r p * data.T v k p) =
            (((1 - α) / 2 : ℝ) * ((1 - α) / 2 : ℝ)) *
              ∑ a : Fin n, ∑ p : Fin n,
                data.ginv m a * data.ginv r p * data.T u a r * data.T v k p := by
        intro r
        have hexp :
            (∑ a : Fin n, data.ginv m a * data.T u r a) *
              (∑ p : Fin n, data.ginv r p * data.T v k p) =
              ∑ a : Fin n, ∑ p : Fin n,
                data.ginv m a * data.ginv r p * data.T u a r * data.T v k p := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [data.T_symm_23 u r a]
          ring
        calc
          (((1 - α) / 2 : ℝ) * ∑ a : Fin n, data.ginv m a * data.T u r a) *
              (((1 - α) / 2 : ℝ) * ∑ p : Fin n, data.ginv r p * data.T v k p)
              = (((1 - α) / 2 : ℝ) * ((1 - α) / 2 : ℝ)) *
                  ((∑ a : Fin n, data.ginv m a * data.T u r a) *
                    (∑ p : Fin n, data.ginv r p * data.T v k p)) := by ring
          _ = (((1 - α) / 2 : ℝ) * ((1 - α) / 2 : ℝ)) *
                ∑ a : Fin n, ∑ p : Fin n,
                  data.ginv m a * data.ginv r p * data.T u a r * data.T v k p := by
              rw [hexp]
      simp_rw [hfactor, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
    rw [Finset.sum_sub_distrib, hsingle i j, hsingle j i, ← mul_sub]
    congr 1
    simp only [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun p _ => by ring
  rw [hDeriv, hGamma, ← add_mul]
  have hcoef :
      -((1 - α) / 2 : ℝ) + ((1 - α) / 2 : ℝ) * ((1 - α) / 2 : ℝ) = -((1 - α ^ 2) / 4 : ℝ) := by
    ring
  rw [hcoef]

/-- Flatness of the exponential `+1`-connection: `R^(+1) = 0`. -/
theorem alpha_riemann_plus_one_zero (data : HessianJetData n) (m k i j : Fin n) :
    coordRiemannAlpha data 1 m k i j = 0 := by
  rw [coord_riemann_alpha_eq]
  unfold riemannAlpha
  norm_num

/-- Flatness of the mixture `-1`-connection: `R^(-1) = 0`. -/
theorem alpha_riemann_minus_one_zero (data : HessianJetData n) (m k i j : Fin n) :
    coordRiemannAlpha data (-1) m k i j = 0 := by
  rw [coord_riemann_alpha_eq]
  unfold riemannAlpha
  norm_num

/-- Lowered `(0, 4)` Levi-Civita Riemann curvature tensor:
`R^(0)_{rkij} = (1/4) ∑ p q, g⁻¹_{pq} (T_{ikp} T_{jrq} - T_{jkp} T_{irq})`. -/
def riemannLowered (data : HessianJetData n) (r k i j : Fin n) : ℝ :=
  (1 / 4 : ℝ) * ∑ p : Fin n, ∑ q : Fin n,
    data.ginv p q * (data.T i k p * data.T j r q - data.T j k p * data.T i r q)

/-- Lowering the first index of `R^(0)m_{kij}` by `g_{rm}` yields `riemannLowered data r k i j`. -/
theorem g_mul_riemann_zero_eq_lowered (data : HessianJetData n) (r k i j : Fin n) :
    ∑ m : Fin n, data.g r m * coordRiemannAlpha data 0 m k i j =
      riemannLowered data r k i j := by
  simp_rw [coord_riemann_alpha_eq]
  unfold riemannAlpha riemannLowered
  rw [show (-((1 - (0 : ℝ) ^ 2) / 4 : ℝ)) = (-1 / 4 : ℝ) by norm_num]
  have hpush :
      ∑ m : Fin n, data.g r m *
          ((-1 / 4 : ℝ) * ∑ a : Fin n, ∑ b : Fin n, ∑ p : Fin n,
            data.ginv m a * data.ginv b p *
              (data.T i a b * data.T j k p - data.T j a b * data.T i k p)) =
        (-1 / 4 : ℝ) *
          ∑ a : Fin n, ∑ b : Fin n, ∑ p : Fin n,
            (∑ m : Fin n, data.g r m * data.ginv m a) * data.ginv b p *
              (data.T i a b * data.T j k p - data.T j a b * data.T i k p) := by
    have h1 : ∀ m : Fin n,
        data.g r m *
          ((-1 / 4 : ℝ) * ∑ a : Fin n, ∑ b : Fin n, ∑ p : Fin n,
            data.ginv m a * data.ginv b p *
              (data.T i a b * data.T j k p - data.T j a b * data.T i k p)) =
          (-1 / 4 : ℝ) * ∑ a : Fin n, ∑ b : Fin n, ∑ p : Fin n,
            (data.g r m * data.ginv m a) * data.ginv b p *
              (data.T i a b * data.T j k p - data.T j a b * data.T i k p) := by
      intro m
      rw [mul_left_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => by ring
    simp_rw [h1, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_mul, ← Finset.sum_mul]
  rw [hpush]
  have hcontract :
      (∑ a : Fin n, ∑ b : Fin n, ∑ p : Fin n,
        (∑ m : Fin n, data.g r m * data.ginv m a) * data.ginv b p *
          (data.T i a b * data.T j k p - data.T j a b * data.T i k p)) =
        -(∑ p : Fin n, ∑ q : Fin n,
          data.ginv p q * (data.T i k p * data.T j r q - data.T j k p * data.T i r q)) := by
    have hdelta : ∀ a : Fin n,
        (∑ b : Fin n, ∑ p : Fin n,
          (∑ m : Fin n, data.g r m * data.ginv m a) * data.ginv b p *
            (data.T i a b * data.T j k p - data.T j a b * data.T i k p)) =
          if r = a then
            ∑ b : Fin n, ∑ p : Fin n,
              data.ginv b p * (data.T i r b * data.T j k p - data.T j r b * data.T i k p)
          else 0 := by
      intro a
      rw [data.g_mul_ginv_entry r a]
      split_ifs with h
      · subst h
        simp
      · simp
    simp_rw [hdelta, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [data.ginv_symm_apply q p]
    ring
  rw [hcontract]
  ring

theorem riemann_lowered_skew_last (data : HessianJetData n) (r k i j : Fin n) :
    riemannLowered data r k i j = -riemannLowered data r k j i := by
  unfold riemannLowered
  rw [← mul_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun q _ => by ring

theorem riemann_lowered_skew_first (data : HessianJetData n) (r k i j : Fin n) :
    riemannLowered data r k i j = -riemannLowered data k r i j := by
  unfold riemannLowered
  rw [← mul_neg, ← Finset.sum_neg_distrib]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [data.ginv_symm_apply p q]
  ring

theorem riemann_lowered_pair_symm (data : HessianJetData n) (r k i j : Fin n) :
    riemannLowered data r k i j = riemannLowered data i j r k := by
  unfold riemannLowered
  congr 1
  have hsplit :
      (∑ p : Fin n, ∑ q : Fin n,
        data.ginv p q * (data.T i k p * data.T j r q - data.T j k p * data.T i r q)) =
        (∑ p : Fin n, ∑ q : Fin n, data.ginv p q * (data.T i k p * data.T j r q)) -
          (∑ p : Fin n, ∑ q : Fin n, data.ginv p q * (data.T j k p * data.T i r q)) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  have hsplit2 :
      (∑ p : Fin n, ∑ q : Fin n,
        data.ginv p q * (data.T r j p * data.T k i q - data.T k j p * data.T r i q)) =
        (∑ p : Fin n, ∑ q : Fin n, data.ginv p q * (data.T r j p * data.T k i q)) -
          (∑ p : Fin n, ∑ q : Fin n, data.ginv p q * (data.T k j p * data.T r i q)) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  rw [hsplit, hsplit2]
  have ht1 :
      (∑ p : Fin n, ∑ q : Fin n, data.ginv p q * (data.T i k p * data.T j r q)) =
        ∑ p : Fin n, ∑ q : Fin n, data.ginv p q * (data.T r j p * data.T k i q) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
    rw [data.ginv_symm_apply p q, data.T_symm_12 j r q, data.T_symm_12 i k p]
    ring
  have ht2 :
      (∑ p : Fin n, ∑ q : Fin n, data.ginv p q * (data.T j k p * data.T i r q)) =
        ∑ p : Fin n, ∑ q : Fin n, data.ginv p q * (data.T k j p * data.T r i q) := by
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [data.T_symm_12 j k p, data.T_symm_12 i r q]
  rw [ht1, ht2]

/-- **First Bianchi identity** for the lowered `(0, 4)` Riemann tensor:
`R^(0)_{rkij} + R^(0)_{rijk} + R^(0)_{rjki} = 0`. -/
theorem riemann_lowered_first_bianchi (data : HessianJetData n) (r k i j : Fin n) :
    riemannLowered data r k i j + riemannLowered data r i j k + riemannLowered data r j k i = 0 := by
  unfold riemannLowered
  rw [← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have hzero :
      ∑ p : Fin n, ∑ q : Fin n,
        (data.ginv p q * (data.T i k p * data.T j r q - data.T j k p * data.T i r q) +
          data.ginv p q * (data.T j i p * data.T k r q - data.T k i p * data.T j r q) +
          data.ginv p q * (data.T k j p * data.T i r q - data.T i j p * data.T k r q)) = 0 := by
    refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
    rw [data.T_symm_12 j i p, data.T_symm_12 k i p, data.T_symm_12 k j p]
    ring
  have hsplit :
      (∑ p : Fin n,
        ((∑ q : Fin n,
            data.ginv p q * (data.T i k p * data.T j r q - data.T j k p * data.T i r q)) +
          (∑ q : Fin n,
            data.ginv p q * (data.T j i p * data.T k r q - data.T k i p * data.T j r q)) +
          (∑ q : Fin n,
            data.ginv p q * (data.T k j p * data.T i r q - data.T i j p * data.T k r q)))) =
        ∑ p : Fin n, ∑ q : Fin n,
          (data.ginv p q * (data.T i k p * data.T j r q - data.T j k p * data.T i r q) +
            data.ginv p q * (data.T j i p * data.T k r q - data.T k i p * data.T j r q) +
            data.ginv p q * (data.T k j p * data.T i r q - data.T i j p * data.T k r q)) := by
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [← Finset.sum_add_distrib]
  rw [hsplit, hzero, mul_zero]

/-- **First Bianchi identity** for the `(1, 3)` `α`-connection Riemann tensor:
`R^(α)m_{kij} + R^(α)m_{ijk} + R^(α)m_{jki} = 0`. -/
theorem riemann_alpha_first_bianchi (data : HessianJetData n) (α : ℝ) (m k i j : Fin n) :
    coordRiemannAlpha data α m k i j + coordRiemannAlpha data α m i j k +
      coordRiemannAlpha data α m j k i = 0 := by
  simp_rw [coord_riemann_alpha_eq]
  unfold riemannAlpha
  rw [← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have hzero :
      ∑ a : Fin n, ∑ b : Fin n, ∑ p : Fin n,
        (data.ginv m a * data.ginv b p *
            (data.T i a b * data.T j k p - data.T j a b * data.T i k p) +
          data.ginv m a * data.ginv b p *
            (data.T j a b * data.T k i p - data.T k a b * data.T j i p) +
          data.ginv m a * data.ginv b p *
            (data.T k a b * data.T i j p - data.T i a b * data.T k j p)) = 0 := by
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun p _ => ?_
    rw [data.T_symm_12 k i p, data.T_symm_12 k j p, data.T_symm_12 j i p]
    ring
  have hsplit :
      (∑ a : Fin n,
        ((∑ b : Fin n, ∑ p : Fin n,
            data.ginv m a * data.ginv b p *
              (data.T i a b * data.T j k p - data.T j a b * data.T i k p)) +
          (∑ b : Fin n, ∑ p : Fin n,
            data.ginv m a * data.ginv b p *
              (data.T j a b * data.T k i p - data.T k a b * data.T j i p)) +
          (∑ b : Fin n, ∑ p : Fin n,
            data.ginv m a * data.ginv b p *
              (data.T k a b * data.T i j p - data.T i a b * data.T k j p)))) =
        ∑ a : Fin n, ∑ b : Fin n, ∑ p : Fin n,
          (data.ginv m a * data.ginv b p *
              (data.T i a b * data.T j k p - data.T j a b * data.T i k p) +
            data.ginv m a * data.ginv b p *
              (data.T j a b * data.T k i p - data.T k a b * data.T j i p) +
            data.ginv m a * data.ginv b p *
              (data.T k a b * data.T i j p - data.T i a b * data.T k j p)) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [← Finset.sum_add_distrib]
  rw [hsplit, hzero, mul_zero]

end ConnectionsAndCurvature

/-! ### 3. Vanishing vs. Non-Zero Cubic Curvature Witnesses -/

section CurvatureWitnesses

variable {n : ℕ}

/-- If the Amari–Chentsov 3-tensor `T` vanishes identically, then all `α`-connection and lowered
Riemann curvature tensors vanish. -/
theorem hessian_riemann_zero_of_t_zero (data : HessianJetData n)
    (hT : ∀ i j k, data.T i j k = 0) :
    (∀ α m k i j, coordRiemannAlpha data α m k i j = 0) ∧
      (∀ r k i j, riemannLowered data r k i j = 0) := by
  constructor
  · intro α m k i j
    rw [coord_riemann_alpha_eq]
    unfold riemannAlpha
    simp [hT]
  · intro r k i j
    unfold riemannLowered
    simp [hT]

private def harmonicCubicT (i j k : Fin 2) : ℝ :=
  if i = 0 ∧ j = 0 ∧ k = 0 then 1
  else if (i = 0 ∧ j = 1 ∧ k = 1) ∨ (i = 1 ∧ j = 0 ∧ k = 1) ∨ (i = 1 ∧ j = 1 ∧ k = 0) then -1
  else 0

private def quarticDiagQ (i j k l : Fin 2) : ℝ :=
  if i = j ∧ j = k ∧ k = l then 2 else 0

/-- Explicit `n = 2` jet data for the Monge–Ampère harmonic cubic + quartic potential
`Φ(x, y) = (x² + y²)/2 + (x³ - 3xy²)/6 + (x⁴ + y⁴)/12` at `(0, 0)`. -/
def harmonicCubicJet2 : HessianJetData 2 where
  g := 1
  g_symm := Matrix.isSymm_one
  g_pos := Matrix.PosDef.one
  T := harmonicCubicT
  T_symm_12 i j k := by fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl
  T_symm_23 i j k := by fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl
  Q := quarticDiagQ
  Q_symm_12 i j k l := by fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> rfl
  Q_symm_23 i j k l := by fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> rfl
  Q_symm_34 i j k l := by fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> rfl

/-- Explicit `n = 2` non-zero Hessian Riemann curvature witness for the cubic potential
`T₀₀₀ = 1, T₀₁₁ = -1` at `g = I₂`: `R^(0)⁰_{101} = 1/2 ≠ 0` and `R^(0)_{0101} = 1/2 ≠ 0`. -/
theorem hessian_riemann_nonzero_cubic_witness :
    ∃ data : HessianJetData 2,
      data.g = 1 ∧
      data.T 0 0 0 = 1 ∧
      data.T 0 1 1 = -1 ∧
      coordRiemannAlpha data 0 0 1 0 1 = (1 / 2 : ℝ) ∧
      coordRiemannAlpha data 0 0 1 0 1 ≠ 0 ∧
      riemannLowered data 0 1 0 1 = (1 / 2 : ℝ) := by
  refine ⟨harmonicCubicJet2, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · rw [coord_riemann_alpha_eq]
    unfold riemannAlpha
    have hginv : harmonicCubicJet2.ginv = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      simp [HessianJetData.ginv, harmonicCubicJet2]
    rw [hginv]
    simp [Fin.sum_univ_two, harmonicCubicJet2, harmonicCubicT]
    norm_num
  · rw [coord_riemann_alpha_eq]
    unfold riemannAlpha
    have hginv : harmonicCubicJet2.ginv = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      simp [HessianJetData.ginv, harmonicCubicJet2]
    rw [hginv]
    simp [Fin.sum_univ_two, harmonicCubicJet2, harmonicCubicT]
  · unfold riemannLowered
    have hginv : harmonicCubicJet2.ginv = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      simp [HessianJetData.ginv, harmonicCubicJet2]
    rw [hginv]
    simp [Fin.sum_univ_two, harmonicCubicJet2, harmonicCubicT]
    norm_num

end CurvatureWitnesses

/-! ### 4. Monge–Ampère, Koszul Forms, and Ricci-Flatness Separation -/

section MongeAmpereAndRicci

variable {n : ℕ}

/-- First Koszul 1-form `α_k = ∂_k log det(g) = ∑ a b, g⁻¹_{ab} T_{kab}`. -/
def koszulOneForm (data : HessianJetData n) (k : Fin n) : ℝ :=
  ∑ a : Fin n, ∑ b : Fin n, data.ginv a b * data.T k a b

/-- Second Koszul / Kähler–Ricci 2-form:
`β_{jk} = ∂_j ∂_k log det(g) = ∑ a b, g⁻¹_{ab} Q_{jkab} - ∑ a b c d, g⁻¹_{ac} g⁻¹_{db} T_{jcd} T_{kab}`. -/
def koszulTwoForm (data : HessianJetData n) (j k : Fin n) : ℝ :=
  ∑ a : Fin n, ∑ b : Fin n, data.ginv a b * data.Q j k a b -
    ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
      data.ginv a c * data.ginv d b * data.T j c d * data.T k a b

/-- Riemannian Levi-Civita Ricci contraction `Ric^(0)_{jk} = ∑ i, R^(0)i_{kij}`. -/
def ricciLeviCivita (data : HessianJetData n) (j k : Fin n) : ℝ :=
  ∑ i : Fin n, coordRiemannAlpha data 0 i k i j

private lemma sum_riemann_split (data : HessianJetData n) (j k : Fin n) :
    (∑ i : Fin n, ∑ a : Fin n, ∑ b : Fin n, ∑ p : Fin n,
      data.ginv i a * data.ginv b p *
        (data.T i a b * data.T j k p - data.T j a b * data.T i k p)) =
      (∑ i : Fin n, ∑ a : Fin n, ∑ b : Fin n, ∑ p : Fin n,
          data.ginv i a * data.ginv b p * data.T i a b * data.T j k p) -
        (∑ i : Fin n, ∑ a : Fin n, ∑ b : Fin n, ∑ p : Fin n,
          data.ginv i a * data.ginv b p * data.T j a b * data.T i k p) := by
  simp only [mul_sub, mul_assoc, Finset.sum_sub_distrib]

private lemma sum_koszul_contract (data : HessianJetData n) (j k : Fin n) :
    (∑ i : Fin n, ∑ a : Fin n, ∑ b : Fin n, ∑ p : Fin n,
        data.ginv i a * data.ginv b p * data.T i a b * data.T j k p) =
      ∑ b : Fin n, ∑ p : Fin n, koszulOneForm data b * data.ginv b p * data.T j k p := by
  have h1 :
      (∑ i : Fin n, ∑ a : Fin n, ∑ b : Fin n, ∑ p : Fin n,
          data.ginv i a * data.ginv b p * data.T i a b * data.T j k p) =
        ∑ i : Fin n, ∑ b : Fin n, ∑ p : Fin n, ∑ a : Fin n,
          data.ginv i a * data.ginv b p * data.T i a b * data.T j k p := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    exact Finset.sum_comm
  have h2 :
      (∑ i : Fin n, ∑ b : Fin n, ∑ p : Fin n, ∑ a : Fin n,
          data.ginv i a * data.ginv b p * data.T i a b * data.T j k p) =
        ∑ b : Fin n, ∑ p : Fin n, ∑ i : Fin n, ∑ a : Fin n,
          (data.ginv i a * data.T b i a) * (data.ginv b p * data.T j k p) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun a _ => ?_
    rw [data.t_symm_312 i a b]
    ring
  rw [h1, h2]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun p _ => ?_
  simp_rw [← Finset.sum_mul, koszulOneForm, mul_assoc]

/-- **Riemannian Levi-Civita Ricci Contraction Identity** in terms of `T` and the first
Koszul form `α`:
`Ric^(0)_{jk} = (1/4) ∑ i a b p, g⁻¹_{ia} g⁻¹_{bp} T_{jab} T_{ikp} - (1/4) ∑ b p, α_b g⁻¹_{bp} T_{jkp}`. -/
theorem ricci_levi_civita_eq_t_and_koszul (data : HessianJetData n) (j k : Fin n) :
    ricciLeviCivita data j k =
      (1 / 4 : ℝ) * ∑ i : Fin n, ∑ a : Fin n, ∑ b : Fin n, ∑ p : Fin n,
          data.ginv i a * data.ginv b p * data.T j a b * data.T i k p -
        (1 / 4 : ℝ) * ∑ b : Fin n, ∑ p : Fin n,
          koszulOneForm data b * data.ginv b p * data.T j k p := by
  unfold ricciLeviCivita
  simp_rw [coord_riemann_alpha_eq]
  unfold riemannAlpha
  rw [show (-((1 - (0 : ℝ) ^ 2) / 4 : ℝ)) = -(1 / 4 : ℝ) by norm_num]
  rw [← Finset.mul_sum, sum_riemann_split, sum_koszul_contract]
  ring

private lemma trace_ginv_mul_tslice_sq_eq (data : HessianJetData n) (j k : Fin n) :
    Matrix.trace (data.ginv * data.tSlice j * data.ginv * data.tSlice k) =
      ∑ i : Fin n, ∑ a : Fin n, ∑ b : Fin n, ∑ p : Fin n,
        data.ginv i a * data.ginv b p * data.T j a b * data.T i k p := by
  rw [Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, HessianJetData.tSlice, Matrix.of_apply]
  have hL : ∀ p : Fin n,
      (∑ b : Fin n, (∑ a : Fin n, data.ginv i a * data.T j a b) * data.ginv b p) * data.T k p i =
        ∑ a : Fin n, ∑ b : Fin n, data.ginv i a * data.ginv b p * data.T j a b * data.T i k p := by
    intro p
    rw [Finset.sum_mul]
    have hswap :
        (∑ b : Fin n, (∑ a : Fin n, data.ginv i a * data.T j a b) * data.ginv b p * data.T k p i) =
          ∑ a : Fin n, ∑ b : Fin n,
            data.ginv i a * data.T j a b * data.ginv b p * data.T k p i := by
      have h1 : ∀ b : Fin n,
          (∑ a : Fin n, data.ginv i a * data.T j a b) * data.ginv b p * data.T k p i =
            ∑ a : Fin n, data.ginv i a * data.T j a b * data.ginv b p * data.T k p i := by
        intro b
        rw [Finset.sum_mul, Finset.sum_mul]
      simp_rw [h1]
      exact Finset.sum_comm
    rw [hswap]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [data.t_symm_312 k p i]
    ring
  simp_rw [hL]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_comm

private lemma trace_ginv_mul_symm_sq_nonneg (data : HessianJetData n)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm) :
    0 ≤ Matrix.trace (data.ginv * A * data.ginv * A) := by
  let S : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt data.ginv
  have hnonneg : 0 ≤ data.ginv := data.ginv_pos.posSemidef.nonneg
  have hSsymm : Sᵀ = S := (CFC.sqrt_nonneg data.ginv).posSemidef.isHermitian
  have hSsq : S * S = data.ginv := CFC.sqrt_mul_sqrt_self data.ginv hnonneg
  have htr : Matrix.trace (data.ginv * A * data.ginv * A) =
      Matrix.trace ((S * A * S)ᵀ * (S * A * S)) := by
    have hSAS : (S * A * S)ᵀ = S * A * S := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, hSsymm, hA.eq, mul_assoc]
    rw [hSAS]
    calc
      Matrix.trace (data.ginv * A * data.ginv * A)
          = Matrix.trace ((S * S) * A * (S * S) * A) := by rw [hSsq]
      _ = Matrix.trace (S * ((S * A * S) * (S * A))) := by noncomm_ring
      _ = Matrix.trace (((S * A * S) * (S * A)) * S) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((S * A * S) * (S * A * S)) := by noncomm_ring
  rw [htr, ← frobenius_norm_sq_eq_trace_transpose_mul]
  exact frobenius_norm_sq_nonneg _

/-- **Monge–Ampère Koszul/Kähler Ricci-Flatness vs. Riemannian Ricci Non-Negativity:**
when the first and second Koszul forms vanish (`α = 0` and `β = 0`), the Kähler–Ricci
tensor on `TM` vanishes (`β = 0`), while the Riemannian Levi-Civita Ricci tensor reduces to
`Ric^(0)_{jk} = (1/4) Tr(g⁻¹ T_j g⁻¹ T_k)` and has non-negative diagonal `Ric^(0)_{jj} ≥ 0`. -/
theorem monge_ampere_koszul_ricci_flat (data : HessianJetData n)
    (hα : ∀ k, koszulOneForm data k = 0)
    (hβ : ∀ j k, koszulTwoForm data j k = 0) :
    (∀ j k, koszulTwoForm data j k = 0) ∧
      (∀ j k, ricciLeviCivita data j k =
        (1 / 4 : ℝ) * Matrix.trace (data.ginv * data.tSlice j * data.ginv * data.tSlice k)) ∧
      (∀ j, 0 ≤ ricciLeviCivita data j j) := by
  have hRic : ∀ j k, ricciLeviCivita data j k =
      (1 / 4 : ℝ) * Matrix.trace (data.ginv * data.tSlice j * data.ginv * data.tSlice k) := by
    intro j k
    rw [ricci_levi_civita_eq_t_and_koszul, trace_ginv_mul_tslice_sq_eq]
    simp [hα]
  refine ⟨hβ, hRic, ?_⟩
  intro j
  rw [hRic j j]
  exact mul_nonneg (by norm_num)
    (trace_ginv_mul_symm_sq_nonneg data (data.tSlice j) (data.t_slice_is_symm j))

/-- Quadratic / global Jörgens–Calabi–Pogorelov regime: if `T = 0`, then the Riemannian
Levi-Civita Ricci tensor vanishes identically (`Ric^(0) = 0`). -/
theorem monge_ampere_riemannian_ricci_flat_of_t_zero (data : HessianJetData n)
    (hT : ∀ i j k, data.T i j k = 0) :
    ∀ j k, ricciLeviCivita data j k = 0 := by
  intro j k
  rw [ricci_levi_civita_eq_t_and_koszul]
  simp [hT]

/-- **Explicit `n = 2` Local Monge–Ampère Separation Witness:**
`harmonicCubicJet2` satisfies exact 2nd-order Monge–Ampère Koszul Ricci-flatness (`α = 0` and
`β = 0`), has `T ≠ 0`, and has strictly positive Riemannian Ricci tensor `Ric^(0)_{00} = 1/2 ≠ 0`. -/
theorem monge_ampere_local_nonzero_riemannian_ricci_witness :
    ∃ data : HessianJetData 2,
      (∀ k, koszulOneForm data k = 0) ∧
      (∀ j k, koszulTwoForm data j k = 0) ∧
      data.T 0 0 0 ≠ 0 ∧
      ricciLeviCivita data 0 0 = (1 / 2 : ℝ) ∧
      ricciLeviCivita data 0 0 ≠ 0 := by
  have hginv : harmonicCubicJet2.ginv = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    simp [HessianJetData.ginv, harmonicCubicJet2]
  refine ⟨harmonicCubicJet2, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    unfold koszulOneForm
    rw [hginv]
    fin_cases k <;> simp [Fin.sum_univ_two, harmonicCubicJet2, harmonicCubicT]
  · intro j k
    unfold koszulTwoForm
    rw [hginv]
    fin_cases j <;> fin_cases k <;>
      simp [Fin.sum_univ_two, harmonicCubicJet2, harmonicCubicT, quarticDiagQ] <;> norm_num
  · simp [harmonicCubicJet2, harmonicCubicT]
  · rw [ricci_levi_civita_eq_t_and_koszul]
    rw [hginv]
    simp [Fin.sum_univ_two, koszulOneForm, harmonicCubicJet2, harmonicCubicT]
    norm_num
  · rw [ricci_levi_civita_eq_t_and_koszul]
    rw [hginv]
    simp [Fin.sum_univ_two, koszulOneForm, harmonicCubicJet2, harmonicCubicT]

end MongeAmpereAndRicci

/-! ### 5. Para-Kähler Split-Signature `(n, n)` Bundle and Dikin Ellipsoid -/

section ParaKahlerAndDikin

/-- Split-signature `(n, n)` Para-Kähler Hessian tangent bundle `V × V` (`V = Fin n → ℝ`)
induced by a symmetric positive-definite Hessian metric `g`. -/
structure ParaKahlerHessianSpace (n : ℕ) where
  g : Matrix (Fin n) (Fin n) ℝ
  g_symm : g.IsSymm
  g_pos : g.PosDef

/-- Standard Euclidean `ParaKahlerHessianSpace n` witness (`g = Iₙ`). -/
instance instInhabitedParaKahlerHessianSpace (n : ℕ) : Inhabited (ParaKahlerHessianSpace n) :=
  ⟨{ g := 1
     g_symm := Matrix.isSymm_one
     g_pos := Matrix.PosDef.one }⟩

namespace HessianJetData

/-- Canonical Para-Kähler bundle associated to pointwise `HessianJetData n`. -/
def toParaKahler {n : ℕ} (data : HessianJetData n) : ParaKahlerHessianSpace n where
  g := data.g
  g_symm := data.g_symm
  g_pos := data.g_pos

end HessianJetData

namespace ParaKahlerHessianSpace

variable {n : ℕ} (P : ParaKahlerHessianSpace n)

/-- Fiberwise Hessian inner product `g(u, v) = u ⬝ᵥ (g *ᵥ v)` on `Fin n → ℝ`. -/
def innerG (u v : Fin n → ℝ) : ℝ :=
  dotProduct u (P.g.mulVec v)

lemma inner_g_symm (u v : Fin n → ℝ) : P.innerG u v = P.innerG v u := by
  unfold innerG
  rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose, P.g_symm.eq]

lemma inner_g_pos {u : Fin n → ℝ} (hu : u ≠ 0) : 0 < P.innerG u u :=
  P.g_pos.dotProduct_mulVec_pos hu

/-- Neutral split-signature `(n, n)` metric `G((u₁, v₁), (u₂, v₂)) = g(u₁, u₂) - g(v₁, v₂)`. -/
def neutralMetric (X Y : (Fin n → ℝ) × (Fin n → ℝ)) : ℝ :=
  P.innerG X.1 Y.1 - P.innerG X.2 Y.2

/-- Para-complex product structure `K(u, v) = (v, u)` on `V × V`. -/
def productStructure : ((Fin n → ℝ) × (Fin n → ℝ)) →ₗ[ℝ] ((Fin n → ℝ) × (Fin n → ℝ)) where
  toFun X := (X.2, X.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
lemma product_structure_apply (X : (Fin n → ℝ) × (Fin n → ℝ)) :
    productStructure X = (X.2, X.1) := rfl

/-- Symplectic 2-form `ω(X, Y) = G(K X, Y)`. -/
def symplecticForm (X Y : (Fin n → ℝ) × (Fin n → ℝ)) : ℝ :=
  P.neutralMetric (productStructure X) Y

theorem product_structure_sq (X : (Fin n → ℝ) × (Fin n → ℝ)) :
    productStructure (productStructure X) = X := by
  cases X
  rfl

theorem neutral_metric_symm (X Y : (Fin n → ℝ) × (Fin n → ℝ)) :
    P.neutralMetric X Y = P.neutralMetric Y X := by
  unfold neutralMetric
  rw [P.inner_g_symm X.1 Y.1, P.inner_g_symm X.2 Y.2]

theorem neutral_metric_split_signature {u v : Fin n → ℝ} (hu : u ≠ 0) (hv : v ≠ 0) :
    0 < P.neutralMetric (u, 0) (u, 0) ∧ P.neutralMetric (0, v) (0, v) < 0 := by
  unfold neutralMetric innerG
  simp only [Matrix.mulVec_zero, dotProduct_zero, sub_zero, zero_sub, neg_lt_zero]
  exact ⟨P.inner_g_pos hu, P.inner_g_pos hv⟩

/-- Anti-isometry of the para-complex structure: `G(K X, K Y) = -G(X, Y)`. -/
theorem para_kahler_anti_isometry (X Y : (Fin n → ℝ) × (Fin n → ℝ)) :
    P.neutralMetric (productStructure X) (productStructure Y) = -P.neutralMetric X Y := by
  unfold neutralMetric
  simp only [product_structure_apply]
  ring

/-- Skew-symmetry of the Para-Kähler symplectic form: `ω(X, Y) = -ω(Y, X)`. -/
theorem symplectic_form_skew (X Y : (Fin n → ℝ) × (Fin n → ℝ)) :
    P.symplecticForm X Y = -P.symplecticForm Y X := by
  unfold symplecticForm neutralMetric
  simp only [product_structure_apply]
  rw [P.inner_g_symm X.2 Y.1, P.inner_g_symm X.1 Y.2]
  ring

/-- Non-degeneracy of `ω`: if `ω(X, Y) = 0` for all `Y`, then `X = 0`. -/
theorem symplectic_form_nondeg {X : (Fin n → ℝ) × (Fin n → ℝ)}
    (hX : ∀ Y, P.symplecticForm X Y = 0) : X = 0 := by
  have h1 : P.innerG X.2 X.2 = 0 := by
    have h := hX (X.2, 0)
    simpa [symplecticForm, neutralMetric, innerG] using h
  have h2 : P.innerG X.1 X.1 = 0 := by
    have h := hX (0, X.1)
    simpa [symplecticForm, neutralMetric, innerG] using h
  have hx1 : X.1 = 0 := by
    by_contra hne
    exact (P.inner_g_pos hne).ne' h2
  have hx2 : X.2 = 0 := by
    by_contra hne
    exact (P.inner_g_pos hne).ne' h1
  ext <;> simp [hx1, hx2]

/-- The `+1` and `-1` eigenspaces `{(u, ±u)}` of `K` are `G`-null and `ω`-Lagrangian. -/
theorem eigenspaces_null_and_lagrangian (u v : Fin n → ℝ) :
    productStructure (u, u) = (u, u) ∧
    productStructure (u, -u) = -(u, -u) ∧
    P.neutralMetric (u, u) (v, v) = 0 ∧
    P.neutralMetric (u, -u) (v, -v) = 0 ∧
    P.symplecticForm (u, u) (v, v) = 0 ∧
    P.symplecticForm (u, -u) (v, -v) = 0 := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · ext <;> simp
  · unfold neutralMetric; ring
  · unfold neutralMetric innerG
    simp only [Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg, sub_self]
  · unfold symplecticForm neutralMetric
    simp only [product_structure_apply]
    ring
  · unfold symplecticForm neutralMetric innerG
    simp only [product_structure_apply, Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct]
    ring

end ParaKahlerHessianSpace

/-- Non-trivial `n = 2` Para-Kähler witness with `G(KX, KY) = -G(X, Y) ≠ 0` and
`ω(X, Y) = -ω(Y, X) ≠ 0`. -/
theorem para_kahler_nontrivial_two_witness :
    ∃ (P : ParaKahlerHessianSpace 2) (X Y : (Fin 2 → ℝ) × (Fin 2 → ℝ)),
      ParaKahlerHessianSpace.productStructure X ≠ X ∧
      P.neutralMetric (ParaKahlerHessianSpace.productStructure X)
        (ParaKahlerHessianSpace.productStructure Y) = -P.neutralMetric X Y ∧
      P.neutralMetric X Y ≠ 0 ∧
      P.symplecticForm X Y = -P.symplecticForm Y X ∧
      P.symplecticForm X Y ≠ 0 := by
  let P : ParaKahlerHessianSpace 2 :=
    ⟨1, Matrix.isSymm_one, Matrix.PosDef.one⟩
  let u : Fin 2 → ℝ := ![1, 0]
  let X : (Fin 2 → ℝ) × (Fin 2 → ℝ) := (u, 0)
  let Y : (Fin 2 → ℝ) × (Fin 2 → ℝ) := (u, u)
  refine ⟨P, X, Y, ?_, P.para_kahler_anti_isometry X Y, ?_, P.symplectic_form_skew X Y, ?_⟩
  · intro h
    have h1 := congr_fun (congrArg Prod.fst h) 0
    simp [X, u] at h1
  · simp [P, ParaKahlerHessianSpace.neutralMetric, ParaKahlerHessianSpace.innerG, X, Y, u,
      dotProduct, Fin.sum_univ_two]
  · simp [P, ParaKahlerHessianSpace.symplecticForm, ParaKahlerHessianSpace.neutralMetric,
      ParaKahlerHessianSpace.innerG, X, Y, u, dotProduct, Fin.sum_univ_two]

/-- Open Dikin ellipsoid `{v : g(v, v) < r²}` of radius `r` around the origin. -/
structure DikinEllipsoid (n : ℕ) where
  g : Matrix (Fin n) (Fin n) ℝ
  g_symm : g.IsSymm
  g_pos : g.PosDef
  radius : ℝ

/-- Unit Euclidean `DikinEllipsoid n` witness (`g = Iₙ`, `radius = 1`). -/
instance instInhabitedDikinEllipsoid (n : ℕ) : Inhabited (DikinEllipsoid n) :=
  ⟨{ g := 1
     g_symm := Matrix.isSymm_one
     g_pos := Matrix.PosDef.one
     radius := 1 }⟩

namespace DikinEllipsoid

variable {n : ℕ} (E : DikinEllipsoid n)

/-- Underlying open subset `{v : Fin n → ℝ | v ⬝ᵥ (g *ᵥ v) < r²}`. -/
def toSet : Set (Fin n → ℝ) :=
  { v | dotProduct v (E.g.mulVec v) < E.radius ^ 2 }

lemma mem_to_set_iff (v : Fin n → ℝ) :
    v ∈ E.toSet ↔ dotProduct v (E.g.mulVec v) < E.radius ^ 2 :=
  Iff.rfl

/-- Origin membership in the Dikin ellipsoid whenever `0 < radius`. -/
theorem zero_mem_dikin_ellipsoid (hr : 0 < E.radius) : (0 : Fin n → ℝ) ∈ E.toSet := by
  change dotProduct (0 : Fin n → ℝ) (E.g.mulVec 0) < E.radius ^ 2
  simpa using sq_pos_of_pos hr

/-- **Convexity of the Dikin Ellipsoid**: `{v | v ⬝ᵥ g *ᵥ v < r²}` is convex in `ℝⁿ`. -/
theorem convex_dikin_ellipsoid : Convex ℝ E.toSet := by
  rw [convex_iff_forall_pos]
  intro u hu v hv a b ha hb hab
  rw [mem_to_set_iff] at hu hv ⊢
  let q : (Fin n → ℝ) → ℝ := fun w => dotProduct w (E.g.mulVec w)
  have hsymm : ∀ x y : Fin n → ℝ, dotProduct x (E.g.mulVec y) = dotProduct y (E.g.mulVec x) := by
    intro x y
    rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose, E.g_symm.eq]
  have hquad_diff : 0 ≤ q (u - v) := by
    simpa [q, star_trivial] using E.g_pos.posSemidef.dotProduct_mulVec_nonneg (u - v)
  have hcs : 2 * dotProduct u (E.g.mulVec v) ≤ q u + q v := by
    have hexp : q (u - v) = q u - 2 * dotProduct u (E.g.mulVec v) + q v := by
      dsimp [q]
      simp only [sub_eq_add_neg, Matrix.mulVec_add, Matrix.mulVec_neg, dotProduct_add,
        add_dotProduct, dotProduct_neg, neg_dotProduct, hsymm v u]
      ring
    linarith
  have hcomb : q (a • u + b • v) =
      a ^ 2 * q u + 2 * a * b * dotProduct u (E.g.mulVec v) + b ^ 2 * q v := by
    dsimp [q]
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, hsymm v u]
    ring
  have hab_nonneg : 0 ≤ a * b := mul_nonneg ha.le hb.le
  have hbound : q (a • u + b • v) ≤ a * q u + b * q v := by
    calc
      q (a • u + b • v)
          = a ^ 2 * q u + (a * b) * (2 * dotProduct u (E.g.mulVec v)) + b ^ 2 * q v := by
            rw [hcomb]; ring
      _ ≤ a ^ 2 * q u + (a * b) * (q u + q v) + b ^ 2 * q v := by
            have := mul_le_mul_of_nonneg_left hcs hab_nonneg
            linarith
      _ = (a + b) * (a * q u + b * q v) := by ring
      _ = a * q u + b * q v := by rw [hab, one_mul]
  have hlt : a * q u + b * q v < E.radius ^ 2 := by
    calc
      a * q u + b * q v < a * E.radius ^ 2 + b * E.radius ^ 2 := by
        exact add_lt_add (mul_lt_mul_of_pos_left hu ha) (mul_lt_mul_of_pos_left hv hb)
      _ = (a + b) * E.radius ^ 2 := by ring
      _ = E.radius ^ 2 := by rw [hab, one_mul]
  exact lt_of_le_of_lt hbound hlt

end DikinEllipsoid

end ParaKahlerAndDikin

/-! ### 6. Explicit Trap T16 Non-Commutativity Witnesses -/

section NonCommutativityWitnesses

/-- Closed Trap T16 non-commutativity witness on `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem mat2_real_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A :=
  HessianCurvatureJordan.mat2_real_noncomm_witness

/-- Closed Trap T16 non-commutativity witness on `Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ`. -/
theorem matrix_succ_succ_real_noncomm_witness (n : ℕ) :
    ∃ A B : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ, A * B ≠ B * A :=
  HessianCurvatureJordan.matrix_n_real_noncomm_witness (Nat.le_add_left 2 n)

/-- Trap T16 non-commutativity witness on `Matrix (Fin n) (Fin n) ℝ` for every `2 ≤ n`. -/
theorem matrix_n_real_noncomm_witness {n : ℕ} (hn : 2 ≤ n) :
    ∃ A B : Matrix (Fin n) (Fin n) ℝ, A * B ≠ B * A :=
  HessianCurvatureJordan.matrix_n_real_noncomm_witness hn

end NonCommutativityWitnesses

end InfoGeometry.PureMath.HessianAmariMongeAmpereCurvature

end noncomputable section
