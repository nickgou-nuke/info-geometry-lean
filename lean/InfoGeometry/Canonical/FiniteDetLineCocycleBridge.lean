/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.FreedProjectiveAnomalyBridge
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Layer 3: Finite Determinant Line, KKS Curvature 2-Form, and Krein 2-Cocycle Bridge

This module formalizes the finite-dimensional Layer-3 core connecting Freed's projective
anomaly framework (`InfoGeometry.Canonical.FreedProjectiveAnomalyBridge`) with finite
determinant line bundles and Krein-Grassmannian central extensions:

1. **Finite Determinant Line & Smooth `τ`-Section (Kato–Bruhat Horizon):**
   `τ(P, Q) = det Υ = det((P + Q - 1)²) = det(P + Q - 1)²` vanishes precisely where
   `Υ = (P + Q - 1)²` loses invertibility (the Kato–Bruhat horizon), factors via Kato's
   intertwiners `det(W₂₁) * det(W₁₂) = quillenSection W₂₁ W₁₂` (`tauSection_vs_quillen_horizon`),
   and evaluates to `cos⁴ θ` on two-projection angle matrices.
2. **Peirce-Tangent KKS Curvature 2-Form (`PR #532`):**
   `ω_P(X, Y) = tr(P [X, Y])` is alternating and skew-symmetric, satisfies
   `2 ω_P(X, Y) = tr(S [X, Y])` universally (`S = 2 P - 1`), reduces to `tr(S X Y) = ω_P(X, Y)`
   on Peirce tangent directions `P X + X P = X`, and transforms anti-invariantly (`-ω_P(X, Y)`)
   under the para-complex operator `K_P(X) = [P, X]`.
3. **Finite Krein Grassmannian `U(p, q)` Determinant 2-Cocycle & Freed `CentralExt`:**
   For `g ∈ KreinUnitaryGroup p q` (`gᴴ J g = J` with `J = diag(1_p, -1_q)`), the top-left
   compression satisfies `(topLeft g)ᴴ (topLeft g) = 1 + (bottomLeft g)ᴴ (bottomLeft g)`,
   so `det(topLeft g) ≠ 0` globally on `U(p, q)`. Hence the ratio
   `c(g₁, g₂) = det(topLeft (g₁ g₂)) / (det(topLeft g₁) det(topLeft g₂)) = det(1 + A₁⁻¹ B₁ C₂ A₂⁻¹)`
   defines both a `GroupTwoCocycle (KreinUnitaryGroup p q) ℂˣ` and Freed's
   `NormTwoCocycle (KreinUnitaryGroup p q) ℂ`, with an explicit group isomorphism
   `centralExtEquivFreed : CentralExt (kreinUnitaryGroupTwoCocycle p q) ≃* FreedProjectiveAnomalyBridge.CentralExt ...`.
4. **Chiral (Peirce-Odd) vs. Even Determinant Transformation & Stacking Invariance:**
   Chiral operators `D ↦ W D U⁻¹` transform by `det W · (det U)⁻¹` (`chiral_det_equivariant`),
   leaving projective correlation ratios invariant under Freed's `Proj2Mor` rescaling
   (`chiral_det_stacking_ratio_invariant`, via `correlation_ratio_stacking_invariant`), whereas
   even operators `Dᵀ D` yield an orthogonally invariant nonnegative scalar `(det D)² ≥ 0`
   (`even_det_invariant_nonneg`).
5. **Generalized Quillen Determinant Sections:**
   `quillenSection` works over arbitrary finite index types `{ι κ : Type*}` so rectangular
   `U(p, q)` frames `Matrix (Fin p ⊕ Fin q) (Fin p) ℂ` evaluate directly without reindexing.

## Honest Scope Boundary

* Infinite-dimensional Fredholm determinants, Schatten `S₁`/`S₂` ideals (Shale–Stinespring), and
  analytic `ζ`-regularized Quillen/Bismut–Freed holonomies on infinite-dimensional bundles
  remain outside this finite-dimensional matrix module.
-/

namespace InfoGeometry.Canonical.FiniteDetLineCocycleBridge

open Matrix

section FiniteTauSection

variable {n : ℕ} {K : Type*}

/-- Smooth finite determinant `τ`-section `τ(P, Q) = det((P + Q - 1)²)`. -/
def tauSection [CommRing K] (P Q : Matrix (Fin n) (Fin n) K) : K :=
  ((P + Q - 1) * (P + Q - 1)).det

theorem tauSection_eq_det_sumShift_sq [CommRing K] (P Q : Matrix (Fin n) (Fin n) K) :
    tauSection P Q = (P + Q - 1).det ^ 2 := by
  dsimp [tauSection]
  rw [Matrix.det_mul, sq]

/-- Zero-locus characterization over any field `K`: `τ(P, Q) ≠ 0` iff `Υ = (P + Q - 1)²` is a
unit in `Matrix (Fin n) (Fin n) K`. -/
theorem tauSection_ne_zero_iff_isUnit_upsilon [Field K] (P Q : Matrix (Fin n) (Fin n) K) :
    tauSection P Q ≠ 0 ↔ IsUnit ((P + Q - 1) * (P + Q - 1)) := by
  rw [tauSection, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

/-- Kato-intertwiner determinant factorization for two idempotents:
`τ(P, Q) = det(Q P + (1 - Q)(1 - P)) * det(P Q + (1 - P)(1 - Q))`. -/
theorem tauSection_eq_det_kato_mul_rev [CommRing K] (P Q : Matrix (Fin n) (Fin n) K)
    (hP : P * P = P) (hQ : Q * Q = Q) :
    tauSection P Q =
      (Q * P + (1 - Q) * (1 - P)).det * (P * Q + (1 - P) * (1 - Q)).det := by
  have hmul : (Q * P + (1 - Q) * (1 - P)) * (P * Q + (1 - P) * (1 - Q)) =
      (P + Q - 1) * (P + Q - 1) := by
    calc
      (Q * P + (1 - Q) * (1 - P)) * (P * Q + (1 - P) * (1 - Q))
        = (2 * (Q * P) - P - Q + 1) * (2 * (P * Q) - P - Q + 1) := by noncomm_ring
      _ = 4 * (Q * (P * P) * Q) - 2 * (Q * (P * P)) - 2 * (Q * P * Q) + 2 * (Q * P)
          - 2 * ((P * P) * Q) + (P * P) + P * Q - P
          - 2 * (Q * P * Q) + Q * P + Q * Q - Q
          + 2 * (P * Q) - P - Q + 1 := by noncomm_ring
      _ = 4 * (Q * P * Q) - 2 * (Q * P) - 2 * (Q * P * Q) + 2 * (Q * P)
          - 2 * (P * Q) + P + P * Q - P
          - 2 * (Q * P * Q) + Q * P + Q - Q
          + 2 * (P * Q) - P - Q + 1 := by rw [hP, hQ]
      _ = P + Q + 1 + P * Q + Q * P - 2 * P - 2 * Q := by noncomm_ring
      _ = (P * P) + (Q * Q) + 1 + P * Q + Q * P - 2 * P - 2 * Q := by rw [hP, hQ]
      _ = (P + Q - 1) * (P + Q - 1) := by noncomm_ring
  dsimp [tauSection]
  rw [← hmul, Matrix.det_mul]

/-- Explicit 2×2 orthogonal-projection witness: `τ(P, Q(θ)) = cos⁴ θ`, vanishing smoothly at
`θ = π / 2` where complementarity is lost. -/
noncomputable def rotProj (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos θ ^ 2, Real.sin θ * Real.cos θ;
     Real.sin θ * Real.cos θ, Real.sin θ ^ 2]

theorem tauSection_angle_witness (θ : ℝ) :
    tauSection !![(1 : ℝ), 0; 0, 0] (rotProj θ) = Real.cos θ ^ 4 := by
  rw [tauSection_eq_det_sumShift_sq]
  have h1 : (!![(1 : ℝ), 0; 0, 0] + rotProj θ - 1).det =
      ((1 : ℝ) + Real.cos θ ^ 2 - 1) * (Real.sin θ ^ 2 - 1) -
        (Real.sin θ * Real.cos θ) * (Real.sin θ * Real.cos θ) := by
    simp [rotProj, Matrix.det_fin_two]
  rw [h1]
  have htrig : ((1 : ℝ) + Real.cos θ ^ 2 - 1) * (Real.sin θ ^ 2 - 1) -
      (Real.sin θ * Real.cos θ) * (Real.sin θ * Real.cos θ) = -(Real.cos θ ^ 2) := by
    nlinarith [Real.cos_sq_add_sin_sq θ]
  rw [htrig]
  ring

end FiniteTauSection

section KKSCurvatureForm

variable {n : ℕ} {K : Type*} [CommRing K]

/-- Peirce involution `S = 2 • P - 1`. -/
def peirceInvolution (P : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K :=
  (2 : K) • P - 1

/-- Tangent para-complex operator `K_P(X) = [P, X] = P X - X P`. -/
def paraComplexOp (P X : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K :=
  P * X - X * P

/-- Kirillov–Kostant–Souriau (KKS) curvature 2-form `ω_P(X, Y) = tr(P [X, Y])`. -/
def kksForm (P X Y : Matrix (Fin n) (Fin n) K) : K :=
  Matrix.trace (P * (X * Y - Y * X))

theorem kksForm_self (P X : Matrix (Fin n) (Fin n) K) : kksForm P X X = 0 := by
  simp [kksForm]

theorem kksForm_skew (P X Y : Matrix (Fin n) (Fin n) K) :
    kksForm P Y X = -kksForm P X Y := by
  dsimp [kksForm]
  have hneg : P * (Y * X - X * Y) = -(P * (X * Y - Y * X)) := by noncomm_ring
  rw [hneg, Matrix.trace_neg]

/-- Universal relation `2 * ω_P(X, Y) = tr(S [X, Y])` for `S = 2 • P - 1`. -/
theorem two_mul_kksForm_eq_trace_S_comm (P X Y : Matrix (Fin n) (Fin n) K) :
    2 * kksForm P X Y = Matrix.trace (peirceInvolution P * (X * Y - Y * X)) := by
  dsimp [kksForm, peirceInvolution]
  have hsplit : ((2 : K) • P - 1) * (X * Y - Y * X) =
      (2 : K) • (P * (X * Y - Y * X)) - (X * Y - Y * X) := by
    rw [sub_mul, Matrix.smul_mul, one_mul]
  have htr_comm : Matrix.trace (X * Y - Y * X) = 0 := by
    rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
  rw [hsplit, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, htr_comm, sub_zero]

/-- On Peirce tangent directions (`P X + X P = X`), `tr(S X Y) = ω_P(X, Y) = tr(P [X, Y])`. -/
theorem trace_S_mul_eq_kksForm (P X Y : Matrix (Fin n) (Fin n) K)
    (hX : P * X + X * P = X) :
    Matrix.trace (peirceInvolution P * X * Y) = kksForm P X Y := by
  have hXP : X * P = X - P * X := eq_sub_of_add_eq' hX
  have hcyc : Matrix.trace (P * (Y * X)) = Matrix.trace (X * Y) - Matrix.trace (P * X * Y) := by
    calc
      Matrix.trace (P * (Y * X))
        = Matrix.trace ((P * Y) * X) := by rw [← mul_assoc]
      _ = Matrix.trace (X * (P * Y)) := Matrix.trace_mul_comm (P * Y) X
      _ = Matrix.trace ((X * P) * Y) := by rw [mul_assoc]
      _ = Matrix.trace ((X - P * X) * Y) := by rw [hXP]
      _ = Matrix.trace (X * Y) - Matrix.trace (P * X * Y) := by
            rw [sub_mul, Matrix.trace_sub]
  have hkks : kksForm P X Y = 2 * Matrix.trace (P * X * Y) - Matrix.trace (X * Y) := by
    dsimp [kksForm]
    rw [mul_sub, Matrix.trace_sub, ← mul_assoc (P) X Y, hcyc]
    ring
  have hS : Matrix.trace (peirceInvolution P * X * Y) =
      2 * Matrix.trace (P * X * Y) - Matrix.trace (X * Y) := by
    dsimp [peirceInvolution]
    have hexp : ((2 : K) • P - 1) * X * Y = (2 : K) • (P * X * Y) - X * Y := by
      rw [sub_mul, sub_mul, Matrix.smul_mul, Matrix.smul_mul, one_mul]
    rw [hexp, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
  rw [hkks, hS]

private lemma peirceInvolution_anticomm_tangent (P X : Matrix (Fin n) (Fin n) K)
    (hX : P * X + X * P = X) :
    peirceInvolution P * X = -X * peirceInvolution P ∧
      peirceInvolution P * X = paraComplexOp P X := by
  dsimp [peirceInvolution, paraComplexOp]
  constructor
  · calc
      ((2 : K) • P - 1) * X = (2 : K) • (P * X) - X := by rw [sub_mul, Matrix.smul_mul, one_mul]
      _ = (2 : K) • (P * X) - (P * X + X * P) := by rw [hX]
      _ = P * X - X * P := by rw [two_smul]; abel
      _ = (P * X + X * P) - (2 : K) • (X * P) := by rw [two_smul]; abel
      _ = X - (2 : K) • (X * P) := by rw [hX]
      _ = -X * ((2 : K) • P - 1) := by
            rw [neg_mul, mul_sub, Matrix.mul_smul, mul_one, neg_sub]
  · calc
      ((2 : K) • P - 1) * X = (2 : K) • (P * X) - X := by rw [sub_mul, Matrix.smul_mul, one_mul]
      _ = (2 : K) • (P * X) - (P * X + X * P) := by rw [hX]
      _ = P * X - X * P := by rw [two_smul]; abel

private lemma peirceInvolution_sq (P : Matrix (Fin n) (Fin n) K) (hP : P * P = P) :
    peirceInvolution P * peirceInvolution P = 1 := by
  dsimp [peirceInvolution]
  have h22 : (2 : K) • P + (2 : K) • P = (4 : K) • P := by
    rw [← add_smul]; norm_num
  have h4 : ((2 : K) * 2) = (4 : K) := by norm_num
  calc
    ((2 : K) • P - 1) * ((2 : K) • P - 1)
      = (4 : K) • (P * P) - (4 : K) • P + 1 := by
          simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one,
            smul_smul, h4]
          calc
            ((4 : K) • (P * P) - (2 : K) • P) - ((2 : K) • P - 1)
              = (4 : K) • (P * P) - ((2 : K) • P + (2 : K) • P) + 1 := by abel
            _ = (4 : K) • (P * P) - (4 : K) • P + 1 := by rw [h22]
    _ = 1 := by rw [hP, sub_self, zero_add]

private lemma tangent_of_paraComplex (P X : Matrix (Fin n) (Fin n) K)
    (hP : P * P = P) :
    P * paraComplexOp P X + paraComplexOp P X * P = paraComplexOp P X := by
  dsimp [paraComplexOp]
  calc
    P * (P * X - X * P) + (P * X - X * P) * P
      = (P * P) * X - P * X * P + P * X * P - X * (P * P) := by noncomm_ring
    _ = P * X - X * P := by rw [hP]; abel

/-- Para-complex anti-invariance of the KKS curvature 2-form on Peirce tangent directions:
`ω_P(K_P(X), K_P(Y)) = -ω_P(X, Y)`. -/
theorem kksForm_paraComplex_anti_invariant (P X Y : Matrix (Fin n) (Fin n) K)
    (hP : P * P = P) (hX : P * X + X * P = X) (hY : P * Y + Y * P = Y) :
    kksForm P (paraComplexOp P X) (paraComplexOp P Y) = -kksForm P X Y := by
  have hKX := tangent_of_paraComplex P X hP
  obtain ⟨hanti_X, hSX⟩ := peirceInvolution_anticomm_tangent P X hX
  obtain ⟨_, hSY⟩ := peirceInvolution_anticomm_tangent P Y hY
  have hSsq := peirceInvolution_sq P hP
  rw [← trace_S_mul_eq_kksForm P (paraComplexOp P X) (paraComplexOp P Y) hKX]
  rw [← hSX, ← hSY]
  have hmat : peirceInvolution P * (peirceInvolution P * X) * (peirceInvolution P * Y) =
      -(peirceInvolution P * X * Y) := by
    calc
      peirceInvolution P * (peirceInvolution P * X) * (peirceInvolution P * Y)
        = ((peirceInvolution P * peirceInvolution P) * X) * (peirceInvolution P * Y) := by
            simp only [mul_assoc]
      _ = (X * peirceInvolution P) * Y := by rw [hSsq, one_mul, mul_assoc]
      _ = -(peirceInvolution P * X) * Y := by
            have hneg : X * peirceInvolution P = -(peirceInvolution P * X) := by
              have := congrArg Neg.neg hanti_X
              simpa [neg_mul] using this.symm
            rw [hneg]
      _ = -(peirceInvolution P * X * Y) := by rw [neg_mul]
  rw [hmat, Matrix.trace_neg, trace_S_mul_eq_kksForm P X Y hX]

end KKSCurvatureForm

section KreinDetCocycle

/-- Top-left `p × p` compression `P_+ g P_+` of a `(p + q) × (p + q)` block matrix. -/
def topLeft {p q : ℕ} {𝕜 : Type*} (g : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) 𝕜) :
    Matrix (Fin p) (Fin p) 𝕜 :=
  g.submatrix Sum.inl Sum.inl

/-- Top-right `p × q` block `P_+ g P_-` of a `(p + q) × (p + q)` block matrix. -/
def topRight {p q : ℕ} {𝕜 : Type*} (g : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) 𝕜) :
    Matrix (Fin p) (Fin q) 𝕜 :=
  g.submatrix Sum.inl Sum.inr

/-- Bottom-left `q × p` block `P_- g P_+` of a `(p + q) × (p + q)` block matrix. -/
def bottomLeft {p q : ℕ} {𝕜 : Type*} (g : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) 𝕜) :
    Matrix (Fin q) (Fin p) 𝕜 :=
  g.submatrix Sum.inr Sum.inl

/-- Bottom-right `q × q` block `P_- g P_-` of a `(p + q) × (p + q)` block matrix. -/
def bottomRight {p q : ℕ} {𝕜 : Type*} (g : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) 𝕜) :
    Matrix (Fin q) (Fin q) 𝕜 :=
  g.submatrix Sum.inr Sum.inr

theorem fromBlocks_topLeft_topRight_bottomLeft_bottomRight {p q : ℕ} {𝕜 : Type*}
    (g : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) 𝕜) :
    Matrix.fromBlocks (topLeft g) (topRight g) (bottomLeft g) (bottomRight g) = g := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> rfl

theorem topLeft_fromBlocks {p q : ℕ} {𝕜 : Type*}
    (A : Matrix (Fin p) (Fin p) 𝕜) (B : Matrix (Fin p) (Fin q) 𝕜)
    (C : Matrix (Fin q) (Fin p) 𝕜) (D : Matrix (Fin q) (Fin q) 𝕜) :
    topLeft (Matrix.fromBlocks A B C D) = A := by
  ext i j
  simp [topLeft]

theorem topRight_fromBlocks {p q : ℕ} {𝕜 : Type*}
    (A : Matrix (Fin p) (Fin p) 𝕜) (B : Matrix (Fin p) (Fin q) 𝕜)
    (C : Matrix (Fin q) (Fin p) 𝕜) (D : Matrix (Fin q) (Fin q) 𝕜) :
    topRight (Matrix.fromBlocks A B C D) = B := by
  ext i j
  simp [topRight]

theorem bottomLeft_fromBlocks {p q : ℕ} {𝕜 : Type*}
    (A : Matrix (Fin p) (Fin p) 𝕜) (B : Matrix (Fin p) (Fin q) 𝕜)
    (C : Matrix (Fin q) (Fin p) 𝕜) (D : Matrix (Fin q) (Fin q) 𝕜) :
    bottomLeft (Matrix.fromBlocks A B C D) = C := by
  ext i j
  simp [bottomLeft]

theorem bottomRight_fromBlocks {p q : ℕ} {𝕜 : Type*}
    (A : Matrix (Fin p) (Fin p) 𝕜) (B : Matrix (Fin p) (Fin q) 𝕜)
    (C : Matrix (Fin q) (Fin p) 𝕜) (D : Matrix (Fin q) (Fin q) 𝕜) :
    bottomRight (Matrix.fromBlocks A B C D) = D := by
  ext i j
  simp [bottomRight]

theorem topLeft_mul_fromBlocks {p q : ℕ} {𝕜 : Type*} [CommRing 𝕜]
    (A₁ : Matrix (Fin p) (Fin p) 𝕜) (B₁ : Matrix (Fin p) (Fin q) 𝕜)
    (C₁ : Matrix (Fin q) (Fin p) 𝕜) (D₁ : Matrix (Fin q) (Fin q) 𝕜)
    (A₂ : Matrix (Fin p) (Fin p) 𝕜) (B₂ : Matrix (Fin p) (Fin q) 𝕜)
    (C₂ : Matrix (Fin q) (Fin p) 𝕜) (D₂ : Matrix (Fin q) (Fin q) 𝕜) :
    topLeft (Matrix.fromBlocks A₁ B₁ C₁ D₁ * Matrix.fromBlocks A₂ B₂ C₂ D₂) =
      A₁ * A₂ + B₁ * C₂ := by
  rw [Matrix.fromBlocks_multiply, topLeft_fromBlocks]

/-- Finite Krein Grassmannian determinant 2-cocycle (Atiyah 1987):
`c(g₁, g₂) = det(topLeft (g₁ g₂)) / (det(topLeft g₁) det(topLeft g₂))`. -/
noncomputable def kreinDetCocycle {p q : ℕ} {𝕜 : Type*} [Field 𝕜]
    (g₁ g₂ : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) 𝕜) : 𝕜 :=
  (topLeft (g₁ * g₂)).det / ((topLeft g₁).det * (topLeft g₂).det)

/-- Block overlap formula: on block matrices with invertible `A₁, A₂`,
`c(g₁, g₂) = det(1 + A₁⁻¹ B₁ C₂ A₂⁻¹)`. -/
theorem kreinDetCocycle_eq_det_one_add {p q : ℕ} {𝕜 : Type*} [Field 𝕜]
    (A₁ : Matrix (Fin p) (Fin p) 𝕜) (B₁ : Matrix (Fin p) (Fin q) 𝕜)
    (C₁ : Matrix (Fin q) (Fin p) 𝕜) (D₁ : Matrix (Fin q) (Fin q) 𝕜)
    (A₂ : Matrix (Fin p) (Fin p) 𝕜) (B₂ : Matrix (Fin p) (Fin q) 𝕜)
    (C₂ : Matrix (Fin q) (Fin p) 𝕜) (D₂ : Matrix (Fin q) (Fin q) 𝕜)
    (hA₁ : A₁.det ≠ 0) (hA₂ : A₂.det ≠ 0) :
    kreinDetCocycle (Matrix.fromBlocks A₁ B₁ C₁ D₁) (Matrix.fromBlocks A₂ B₂ C₂ D₂) =
      (1 + A₁⁻¹ * B₁ * C₂ * A₂⁻¹).det := by
  dsimp [kreinDetCocycle]
  rw [topLeft_mul_fromBlocks, topLeft_fromBlocks, topLeft_fromBlocks]
  have h1 : A₁ * A₁⁻¹ = 1 := Matrix.mul_nonsing_inv A₁ (isUnit_iff_ne_zero.mpr hA₁)
  have h2 : A₂⁻¹ * A₂ = 1 := Matrix.nonsing_inv_mul A₂ (isUnit_iff_ne_zero.mpr hA₂)
  have hsub : A₁ * (A₁⁻¹ * B₁ * C₂ * A₂⁻¹) * A₂ = B₁ * C₂ := by
    calc A₁ * (A₁⁻¹ * B₁ * C₂ * A₂⁻¹) * A₂
        = (A₁ * A₁⁻¹) * (B₁ * C₂) * (A₂⁻¹ * A₂) := by simp only [Matrix.mul_assoc]
      _ = B₁ * C₂ := by rw [h1, h2, Matrix.one_mul, Matrix.mul_one]
  have hfac : A₁ * A₂ + B₁ * C₂ = A₁ * (1 + A₁⁻¹ * B₁ * C₂ * A₂⁻¹) * A₂ := by
    calc A₁ * A₂ + B₁ * C₂
        = A₁ * 1 * A₂ + A₁ * (A₁⁻¹ * B₁ * C₂ * A₂⁻¹) * A₂ := by
          rw [Matrix.mul_one, hsub]
      _ = (A₁ * 1 + A₁ * (A₁⁻¹ * B₁ * C₂ * A₂⁻¹)) * A₂ := by rw [← Matrix.add_mul]
      _ = A₁ * (1 + A₁⁻¹ * B₁ * C₂ * A₂⁻¹) * A₂ := by rw [← Matrix.mul_add]
  rw [hfac, Matrix.det_mul, Matrix.det_mul]
  field_simp [hA₁, hA₂]

/-- Exact multiplicative group 2-cocycle law:
`c(g₁, g₂) * c(g₁ g₂, g₃) = c(g₁, g₂ g₃) * c(g₂, g₃)`. -/
theorem kreinDetCocycle_two_cocycle {p q : ℕ} {𝕜 : Type*} [Field 𝕜]
    (g₁ g₂ g₃ : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) 𝕜)
    (h₁ : (topLeft g₁).det ≠ 0) (h₂ : (topLeft g₂).det ≠ 0) (h₃ : (topLeft g₃).det ≠ 0)
    (h₁₂ : (topLeft (g₁ * g₂)).det ≠ 0) (h₂₃ : (topLeft (g₂ * g₃)).det ≠ 0) :
    kreinDetCocycle g₁ g₂ * kreinDetCocycle (g₁ * g₂) g₃ =
      kreinDetCocycle g₁ (g₂ * g₃) * kreinDetCocycle g₂ g₃ := by
  dsimp [kreinDetCocycle]
  rw [mul_assoc g₁ g₂ g₃]
  field_simp [h₁, h₂, h₃, h₁₂, h₂₃]

/-- Normalized 2-cocycle data classifying a central extension `1 → A → E → G → 1`. -/
structure GroupTwoCocycle (G A : Type*) [Group G] [CommGroup A] where
  c : G → G → A
  one_left : ∀ g : G, c 1 g = 1
  one_right : ∀ g : G, c g 1 = 1
  cocycle : ∀ x y z : G, c x y * c (x * y) z = c x (y * z) * c y z

/-- Trivial normalized 2-cocycle `1`. -/
def trivialGroupTwoCocycle (G A : Type*) [Group G] [CommGroup A] :
    GroupTwoCocycle G A where
  c _ _ := 1
  one_left _ := rfl
  one_right _ := rfl
  cocycle _ _ _ := by simp

/-- Concrete non-parametric witness of `GroupTwoCocycle`. -/
def unitGroupTwoCocycle : GroupTwoCocycle Unit ℂˣ :=
  trivialGroupTwoCocycle Unit ℂˣ

instance (G A : Type*) [Group G] [CommGroup A] : Inhabited (GroupTwoCocycle G A) :=
  ⟨trivialGroupTwoCocycle G A⟩

/-- Carrier `G × A` twisted by a normalized 2-cocycle. -/
@[ext]
structure CentralExt {G A : Type*} [Group G] [CommGroup A] (ω : GroupTwoCocycle G A) where
  base : G
  fiber : A

/-- Concrete non-parametric witness of `CentralExt`. -/
def unitCentralExt : CentralExt unitGroupTwoCocycle where
  base := ()
  fiber := 1

instance {G A : Type*} [Group G] [CommGroup A] (ω : GroupTwoCocycle G A) :
    Inhabited (CentralExt ω) :=
  ⟨⟨1, 1⟩⟩

private def ce_mul_fn {G A : Type*} [Group G] [CommGroup A] (ω : GroupTwoCocycle G A)
    (x y : CentralExt ω) :
    CentralExt ω :=
  ⟨x.base * y.base, x.fiber * y.fiber * ω.c x.base y.base⟩

private def ce_inv_fn {G A : Type*} [Group G] [CommGroup A] (ω : GroupTwoCocycle G A)
    (x : CentralExt ω) :
    CentralExt ω :=
  ⟨x.base⁻¹, x.fiber⁻¹ * (ω.c x.base⁻¹ x.base)⁻¹⟩

instance {G A : Type*} [Group G] [CommGroup A] (ω : GroupTwoCocycle G A) :
    Group (CentralExt ω) where
  one := ⟨1, 1⟩
  mul := ce_mul_fn ω
  inv := ce_inv_fn ω
  mul_assoc x y z := by
    apply CentralExt.ext
    · exact mul_assoc x.base y.base z.base
    · change (x.fiber * y.fiber * ω.c x.base y.base) * z.fiber * ω.c (x.base * y.base) z.base =
        x.fiber * (y.fiber * z.fiber * ω.c y.base z.base) * ω.c x.base (y.base * z.base)
      have hcoc := ω.cocycle x.base y.base z.base
      calc
        (x.fiber * y.fiber * ω.c x.base y.base) * z.fiber * ω.c (x.base * y.base) z.base
          = (x.fiber * y.fiber * z.fiber) * (ω.c x.base y.base * ω.c (x.base * y.base) z.base) := by
              ac_rfl
        _ = (x.fiber * y.fiber * z.fiber) * (ω.c x.base (y.base * z.base) * ω.c y.base z.base) := by
              rw [hcoc]
        _ = x.fiber * (y.fiber * z.fiber * ω.c y.base z.base) * ω.c x.base (y.base * z.base) := by
              ac_rfl
  one_mul x := by
    apply CentralExt.ext
    · exact one_mul x.base
    · change 1 * x.fiber * ω.c 1 x.base = x.fiber
      rw [ω.one_left, one_mul, mul_one]
  mul_one x := by
    apply CentralExt.ext
    · exact mul_one x.base
    · change x.fiber * 1 * ω.c x.base 1 = x.fiber
      rw [ω.one_right, mul_one, mul_one]
  inv_mul_cancel x := by
    apply CentralExt.ext
    · exact inv_mul_cancel x.base
    · change (x.fiber⁻¹ * (ω.c x.base⁻¹ x.base)⁻¹) * x.fiber * ω.c x.base⁻¹ x.base = 1
      calc
        (x.fiber⁻¹ * (ω.c x.base⁻¹ x.base)⁻¹) * x.fiber * ω.c x.base⁻¹ x.base
          = (x.fiber⁻¹ * x.fiber) * ((ω.c x.base⁻¹ x.base)⁻¹ * ω.c x.base⁻¹ x.base) := by ac_rfl
        _ = 1 := by rw [inv_mul_cancel, inv_mul_cancel, one_mul]

/-- Central inclusion `A →* CentralExt ω`. -/
def centralInclusion {G A : Type*} [Group G] [CommGroup A] (ω : GroupTwoCocycle G A)
    (a : A) : CentralExt ω :=
  ⟨1, a⟩

theorem centralInclusion_comm {G A : Type*} [Group G] [CommGroup A]
    (ω : GroupTwoCocycle G A) (a : A) (g : CentralExt ω) :
    centralInclusion ω a * g = g * centralInclusion ω a := by
  apply CentralExt.ext
  · change 1 * g.base = g.base * 1
    rw [one_mul, mul_one]
  · change a * g.fiber * ω.c 1 g.base = g.fiber * a * ω.c g.base 1
    rw [ω.one_left, ω.one_right, mul_one, mul_one, mul_comm]

end KreinDetCocycle

section ChiralVsEvenDet

/-- **Chiral (Peirce-odd) determinant equivariance:**
Under a basis change `(U, W)` on source and target (`V⁺ → V⁻`), `det(W D U⁻¹) = det W · (det U)⁻¹ · det D`,
transforming as an element of the line `(det V⁺)* ⊗ (det V⁻)`. -/
theorem chiral_det_equivariant {n : ℕ} {K : Type*} [Field K]
    (W D U : Matrix (Fin n) (Fin n) K) :
    (W * D * U⁻¹).det = W.det * U.det⁻¹ * D.det := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
  ring

/-- **Even positive determinant invariance:**
`Dᵀ D` transforms orthogonally as an invariant nonnegative scalar `(det D)² ≥ 0`. -/
theorem even_det_invariant_nonneg {n : ℕ} (D U : Matrix (Fin n) (Fin n) ℝ)
    (hU : Uᵀ * U = 1) :
    (Uᵀ * (Dᵀ * D) * U).det = (Dᵀ * D).det ∧ 0 ≤ (Dᵀ * D).det := by
  have hUdet : Uᵀ.det * U.det = 1 := by
    calc
      Uᵀ.det * U.det = (Uᵀ * U).det := (Matrix.det_mul Uᵀ U).symm
      _ = (1 : Matrix (Fin n) (Fin n) ℝ).det := by rw [hU]
      _ = 1 := Matrix.det_one
  refine ⟨?_, ?_⟩
  · rw [Matrix.det_mul, Matrix.det_mul, mul_assoc]
    calc
      Uᵀ.det * ((Dᵀ * D).det * U.det) = (Uᵀ.det * U.det) * (Dᵀ * D).det := by ring
      _ = (Dᵀ * D).det := by rw [hUdet, one_mul]
  · rw [Matrix.det_mul, Matrix.det_transpose, ← sq]
    exact sq_nonneg _

end ChiralVsEvenDet

section FierzBaseVsQuillenFiber

/-- Universal homogeneous Fierz quadratic identity: `(Ψ Ψ̄)² = Ψ (Ψ̄ Ψ) Ψ̄`. -/
theorem fierz_outer_sq_eq_gram {m k : ℕ} {R : Type*} [CommRing R]
    (Ψ : Matrix (Fin m) (Fin k) R) (Ψbar : Matrix (Fin k) (Fin m) R) :
    (Ψ * Ψbar) * (Ψ * Ψbar) = Ψ * (Ψbar * Ψ) * Ψbar := by
  simp only [Matrix.mul_assoc]

/-- Rank-1 Fierz bispinor identity `M² = (Ψ̄ Ψ)₀₀ • M` for `M = Ψ Ψ̄`. -/
theorem fierz_rank1_sq_eq_smul {m : ℕ} {R : Type*} [CommRing R]
    (Ψ : Matrix (Fin m) (Fin 1) R) (Ψbar : Matrix (Fin 1) (Fin m) R) :
    (Ψ * Ψbar) * (Ψ * Ψbar) = ((Ψbar * Ψ) 0 0) • (Ψ * Ψbar) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_one]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro x _
  ring

/-- Off the Bruhat / scalar horizon (`S⁻¹ S = 1`), `R = S⁻¹ • (Ψ Ψ̄)` is an idempotent projector. -/
theorem fierz_rank1_projector_of_scalar_inv {m : ℕ} {R : Type*} [CommRing R]
    (Ψ : Matrix (Fin m) (Fin 1) R) (Ψbar : Matrix (Fin 1) (Fin m) R)
    (Sinv : R) (hS : Sinv * (Ψbar * Ψ) 0 0 = 1) :
    (Sinv • (Ψ * Ψbar)) * (Sinv • (Ψ * Ψbar)) = Sinv • (Ψ * Ψbar) := by
  calc
    (Sinv • (Ψ * Ψbar)) * (Sinv • (Ψ * Ψbar))
        = (Sinv * Sinv) • ((Ψ * Ψbar) * (Ψ * Ψbar)) := by
            rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    _ = (Sinv * Sinv) • (((Ψbar * Ψ) 0 0) • (Ψ * Ψbar)) := by
            rw [fierz_rank1_sq_eq_smul]
    _ = (Sinv * (Sinv * (Ψbar * Ψ) 0 0)) • (Ψ * Ψbar) := by
            rw [smul_smul, mul_assoc]
    _ = Sinv • (Ψ * Ψbar) := by rw [hS, mul_one]

/-- On the lightcone / chiral / Bruhat horizon (`(Ψ̄ Ψ)₀₀ = 0`), `M = Ψ Ψ̄` is strictly nilpotent (`M² = 0`). -/
theorem fierz_rank1_nilpotent_on_horizon {m : ℕ} {R : Type*} [CommRing R]
    (Ψ : Matrix (Fin m) (Fin 1) R) (Ψbar : Matrix (Fin 1) (Fin m) R)
    (hS : (Ψbar * Ψ) 0 0 = 0) :
    (Ψ * Ψbar) * (Ψ * Ψbar) = 0 := by
  rw [fierz_rank1_sq_eq_smul, hS, zero_smul]

/-- Generalized rank-`k` Fierz–Grassmannian projector idempotency `R² = R` for `R = Ψ G⁻¹ Ψ̄`. -/
theorem fierz_base_projector_idem {m k : ℕ} {R : Type*} [CommRing R]
    (Ψ : Matrix (Fin m) (Fin k) R) (Ψbar : Matrix (Fin k) (Fin m) R)
    (Ginv : Matrix (Fin k) (Fin k) R) (hG : Ginv * (Ψbar * Ψ) = 1) :
    (Ψ * Ginv * Ψbar) * (Ψ * Ginv * Ψbar) = Ψ * Ginv * Ψbar := by
  calc
    (Ψ * Ginv * Ψbar) * (Ψ * Ginv * Ψbar)
        = Ψ * (Ginv * (Ψbar * Ψ)) * Ginv * Ψbar := by simp only [Matrix.mul_assoc]
    _ = Ψ * Ginv * Ψbar := by rw [hG, Matrix.mul_one]

/-- Exact internal-frame gauge invariance of the Fierz base projector `R = Ψ G⁻¹ Ψ̄` (and hence of all
all-rank tensor currents `tr(R Γ)`) under `(Ψ, Ψ̄) ↦ (Ψ U, V Ψ̄)`. -/
theorem fierz_base_projector_gauge_invariant {m k : ℕ} {R : Type*} [CommRing R]
    (Ψ : Matrix (Fin m) (Fin k) R) (Ψbar : Matrix (Fin k) (Fin m) R)
    (Ginv U Uinv V Vinv : Matrix (Fin k) (Fin k) R)
    (hU : U * Uinv = 1) (hV : Vinv * V = 1) :
    (Ψ * U) * (Uinv * Ginv * Vinv) * (V * Ψbar) = Ψ * Ginv * Ψbar := by
  calc
    (Ψ * U) * (Uinv * Ginv * Vinv) * (V * Ψbar)
        = Ψ * (U * Uinv) * Ginv * (Vinv * V) * Ψbar := by simp only [Matrix.mul_assoc]
    _ = Ψ * Ginv * Ψbar := by rw [hU, hV, Matrix.mul_one, Matrix.mul_one]

/-- Krein self-adjointness (`J Rᵀ J = R`) of the Dirac–Fierz projector `R = Ψ G⁻¹ (Ψᵀ J)`. -/
theorem fierz_base_projector_krein_selfAdjoint {m k : ℕ} {R : Type*} [CommRing R]
    (Ψ : Matrix (Fin m) (Fin k) R) (J : Matrix (Fin m) (Fin m) R)
    (Ginv : Matrix (Fin k) (Fin k) R)
    (hJ_sym : Jᵀ = J) (hJ_sq : J * J = 1) (hG_sym : Ginvᵀ = Ginv) :
    let P := Ψ * Ginv * (Ψᵀ * J)
    J * Pᵀ * J = P := by
  dsimp
  calc
    J * (Ψ * Ginv * (Ψᵀ * J))ᵀ * J
        = J * ((Jᵀ * Ψᵀᵀ) * Ginvᵀ * Ψᵀ) * J := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = (J * J) * Ψ * Ginv * Ψᵀ * J := by
            rw [hJ_sym, Matrix.transpose_transpose, hG_sym]
            simp only [Matrix.mul_assoc]
    _ = Ψ * Ginv * (Ψᵀ * J) := by
            rw [hJ_sq, Matrix.one_mul]
            simp only [Matrix.mul_assoc]

/-- Canonical finite Quillen determinant section `σ(Ψ) = det(Ψ̄₀ Ψ)` over the Fierz base,
generalized to arbitrary finite index types `ι, κ` (including rectangular `U(p, q)` frames). -/
def quillenSection {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {R : Type*} [CommRing R]
    (Ψbar₀ : Matrix κ ι R) (Ψ : Matrix ι κ R) : R :=
  (Ψbar₀ * Ψ).det

/-- Exact determinant 1-cocycle equivariance `σ(Ψ U) = σ(Ψ) · det(U)` under internal frame changes. -/
theorem quillenSection_frame_cocycle
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {R : Type*} [CommRing R]
    (Ψbar₀ : Matrix κ ι R) (Ψ : Matrix ι κ R)
    (U : Matrix κ κ R) :
    quillenSection Ψbar₀ (Ψ * U) = quillenSection Ψbar₀ Ψ * U.det := by
  unfold quillenSection
  rw [← Matrix.mul_assoc, Matrix.det_mul]

/-- The Quillen determinant section vanishes precisely on the Bruhat horizon where `Ψ̄₀ Ψ` loses invertibility. -/
theorem quillenSection_eq_zero_iff_bruhat_horizon
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {K : Type*} [Field K]
    (Ψbar₀ : Matrix κ ι K) (Ψ : Matrix ι κ K) :
    quillenSection Ψbar₀ Ψ = 0 ↔ ¬ IsUnit (Ψbar₀ * Ψ) := by
  unfold quillenSection
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]

end FierzBaseVsQuillenFiber

section KreinUnitaryGroupAndFreedBridge

/-- Fundamental Krein-space involution `J = diag(1_p, -1_q)` on `ℂ^p ⊕ ℂ^q`. -/
def kreinJ (p q : ℕ) : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ :=
  Matrix.fromBlocks 1 0 0 (-1)

theorem kreinJ_sq (p q : ℕ) : kreinJ p q * kreinJ p q = 1 := by
  dsimp [kreinJ]
  rw [Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_one, Matrix.mul_zero, Matrix.mul_neg, neg_neg, add_zero, zero_add]
  exact Matrix.fromBlocks_one

theorem kreinJ_conjTranspose (p q : ℕ) : (kreinJ p q)ᴴ = kreinJ p q := by
  dsimp [kreinJ]
  rw [Matrix.fromBlocks_conjTranspose]
  simp [Matrix.conjTranspose_one, Matrix.conjTranspose_zero, Matrix.conjTranspose_neg]

/-- Indefinite unitary group `U(p, q) = { g ∈ M_{p+q}(ℂ) | gᴴ J g = J }`. -/
abbrev KreinUnitaryGroup (p q : ℕ) : Type :=
  { g : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ // gᴴ * kreinJ p q * g = kreinJ p q }

private lemma kreinJ_mul_conj_mul_eq_one {p q : ℕ} (g : KreinUnitaryGroup p q) :
    (kreinJ p q * g.1ᴴ * kreinJ p q) * g.1 = 1 := by
  calc
    (kreinJ p q * g.1ᴴ * kreinJ p q) * g.1
        = kreinJ p q * (g.1ᴴ * kreinJ p q * g.1) := by simp only [Matrix.mul_assoc]
    _ = kreinJ p q * kreinJ p q := by rw [g.2]
    _ = 1 := kreinJ_sq p q

private lemma kreinUnitary_mul_right_inv {p q : ℕ} (g : KreinUnitaryGroup p q) :
    g.1 * (kreinJ p q * g.1ᴴ * kreinJ p q) = 1 :=
  mul_eq_one_comm.mpr (kreinJ_mul_conj_mul_eq_one g)

instance instGroupKreinUnitaryGroup (p q : ℕ) : Group (KreinUnitaryGroup p q) where
  one := ⟨1, by simp⟩
  mul g₁ g₂ := ⟨g₁.1 * g₂.1, by
    calc
      (g₁.1 * g₂.1)ᴴ * kreinJ p q * (g₁.1 * g₂.1)
          = g₂.1ᴴ * (g₁.1ᴴ * kreinJ p q * g₁.1) * g₂.1 := by
              rw [Matrix.conjTranspose_mul]
              simp only [Matrix.mul_assoc]
      _ = g₂.1ᴴ * kreinJ p q * g₂.1 := by rw [g₁.2]
      _ = kreinJ p q := g₂.2⟩
  inv g := ⟨kreinJ p q * g.1ᴴ * kreinJ p q, by
    have hconj : (kreinJ p q * g.1ᴴ * kreinJ p q)ᴴ = kreinJ p q * g.1 * kreinJ p q := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        kreinJ_conjTranspose, Matrix.mul_assoc]
    rw [hconj]
    calc
      (kreinJ p q * g.1 * kreinJ p q) * kreinJ p q * (kreinJ p q * g.1ᴴ * kreinJ p q)
          = kreinJ p q * g.1 * (kreinJ p q * kreinJ p q) * (kreinJ p q * g.1ᴴ * kreinJ p q) := by
              simp only [Matrix.mul_assoc]
      _ = kreinJ p q * (g.1 * (kreinJ p q * g.1ᴴ * kreinJ p q)) := by
              rw [kreinJ_sq, Matrix.mul_one]
              simp only [Matrix.mul_assoc]
      _ = kreinJ p q * 1 := by rw [kreinUnitary_mul_right_inv g]
      _ = kreinJ p q := Matrix.mul_one _⟩
  mul_assoc a b c := Subtype.ext (Matrix.mul_assoc a.1 b.1 c.1)
  one_mul a := Subtype.ext (Matrix.one_mul a.1)
  mul_one a := Subtype.ext (Matrix.mul_one a.1)
  inv_mul_cancel a := Subtype.ext (kreinJ_mul_conj_mul_eq_one a)

@[simp]
theorem kreinUnitary_one_val (p q : ℕ) :
    ((1 : KreinUnitaryGroup p q) : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) = 1 :=
  rfl

@[simp]
theorem kreinUnitary_mul_val {p q : ℕ} (g₁ g₂ : KreinUnitaryGroup p q) :
    ((g₁ * g₂ : KreinUnitaryGroup p q) : Matrix _ _ ℂ) = g₁.1 * g₂.1 :=
  rfl

@[simp]
theorem kreinUnitary_inv_val {p q : ℕ} (g : KreinUnitaryGroup p q) :
    ((g⁻¹ : KreinUnitaryGroup p q) : Matrix _ _ ℂ) = kreinJ p q * g.1ᴴ * kreinJ p q :=
  rfl

/-- Block identity on `U(p, q)`:
`(topLeft g)ᴴ * topLeft g = 1 + (bottomLeft g)ᴴ * bottomLeft g`. -/
theorem kreinUnitary_topLeft_conjTranspose_mul {p q : ℕ} (g : KreinUnitaryGroup p q) :
    (topLeft g.1)ᴴ * topLeft g.1 = 1 + (bottomLeft g.1)ᴴ * bottomLeft g.1 := by
  have hsub := congrArg (fun M : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ =>
      topLeft M) g.2
  have hrhs : topLeft (kreinJ p q) = (1 : Matrix (Fin p) (Fin p) ℂ) := by
    dsimp [kreinJ]
    exact topLeft_fromBlocks 1 0 0 (-1)
  have hlhs : topLeft (g.1ᴴ * kreinJ p q * g.1) =
      (topLeft g.1)ᴴ * topLeft g.1 - (bottomLeft g.1)ᴴ * bottomLeft g.1 := by
    have hg : g.1 = Matrix.fromBlocks (topLeft g.1) (topRight g.1) (bottomLeft g.1) (bottomRight g.1) :=
      (fromBlocks_topLeft_topRight_bottomLeft_bottomRight g.1).symm
    conv_lhs =>
      rw [hg, Matrix.fromBlocks_conjTranspose]
      dsimp [kreinJ]
      rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, topLeft_fromBlocks]
    simp only [Matrix.mul_one, Matrix.mul_zero, Matrix.mul_neg,
      add_zero, zero_add, sub_eq_add_neg]
    simp only [Matrix.neg_mul]
  rw [hlhs, hrhs] at hsub
  exact eq_add_of_sub_eq hsub

/-- **Global `U(p, q)` Top-Left Invertibility:**
For every `g ∈ U(p, q)`, `(topLeft g)ᴴ (topLeft g) = 1 + (bottomLeft g)ᴴ (bottomLeft g)`
is strictly positive definite on `ℂ^p`, so `topLeft g` has trivial kernel and `det (topLeft g) ≠ 0`. -/
theorem kreinUnitary_topLeft_det_ne_zero {p q : ℕ} (g : KreinUnitaryGroup p q) :
    (topLeft g.1).det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hgram := congrArg (fun M : Matrix (Fin p) (Fin p) ℂ =>
      star v ⬝ᵥ (M *ᵥ v)) (kreinUnitary_topLeft_conjTranspose_mul g)
  have hlhs : star v ⬝ᵥ (((topLeft g.1)ᴴ * topLeft g.1) *ᵥ v) = 0 := by
    rw [← Matrix.mulVec_mulVec, hv_ker, Matrix.mulVec_zero, dotProduct_zero]
  have hrhs : star v ⬝ᵥ ((1 + (bottomLeft g.1)ᴴ * bottomLeft g.1) *ᵥ v) =
      (star v ⬝ᵥ v) + (star ((bottomLeft g.1) *ᵥ v) ⬝ᵥ ((bottomLeft g.1) *ᵥ v)) := by
    rw [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec]
    congr 1
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star]
  rw [hlhs, hrhs] at hgram
  have hre := congrArg Complex.re hgram
  simp only [Complex.zero_re, Complex.add_re, dotProduct, Pi.star_apply, Complex.re_sum] at hre
  have hterm_re : ∀ (z : ℂ), (star z * z).re = Complex.normSq z := by
    intro z
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
  have hsum_v : 0 ≤ ∑ i : Fin p, (star (v i) * v i).re := by
    refine Finset.sum_nonneg fun i _ => ?_
    rw [hterm_re (v i)]
    exact Complex.normSq_nonneg _
  have hsum_w : 0 ≤ ∑ i : Fin q,
      (star (((bottomLeft g.1) *ᵥ v) i) * ((bottomLeft g.1) *ᵥ v) i).re := by
    refine Finset.sum_nonneg fun i _ => ?_
    rw [hterm_re (((bottomLeft g.1) *ᵥ v) i)]
    exact Complex.normSq_nonneg _
  have hzero_v : ∑ i : Fin p, (star (v i) * v i).re = 0 := by linarith
  apply hv_ne
  ext i
  have hi_le : (star (v i) * v i).re ≤ ∑ j : Fin p, (star (v j) * v j).re :=
    Finset.single_le_sum
      (f := fun j : Fin p => (star (v j) * v j).re)
      (fun j _ => by rw [hterm_re (v j)]; exact Complex.normSq_nonneg _)
      (Finset.mem_univ i)
  have hi_nonneg : 0 ≤ (star (v i) * v i).re := by
    rw [hterm_re (v i)]
    exact Complex.normSq_nonneg _
  have hi_zero : Complex.normSq (v i) = 0 := by
    rw [← hterm_re (v i)]
    linarith
  exact Complex.normSq_eq_zero.mp hi_zero

theorem kreinUnitary_topLeft_isUnit {p q : ℕ} (g : KreinUnitaryGroup p q) :
    IsUnit (topLeft g.1) :=
  (Matrix.isUnit_iff_isUnit_det (topLeft g.1)).mpr
    (isUnit_iff_ne_zero.mpr (kreinUnitary_topLeft_det_ne_zero g))

private lemma kreinDetCocycle_ne_zero_of_kreinUnitary {p q : ℕ}
    (g₁ g₂ : KreinUnitaryGroup p q) :
    kreinDetCocycle g₁.1 g₂.1 ≠ 0 := by
  dsimp [kreinDetCocycle]
  exact div_ne_zero
    (kreinUnitary_topLeft_det_ne_zero (g₁ * g₂))
    (mul_ne_zero (kreinUnitary_topLeft_det_ne_zero g₁) (kreinUnitary_topLeft_det_ne_zero g₂))

/-- Freed `NormTwoCocycle` on `U(p, q)` realizing `c(g₁, g₂) = det(topLeft(g₁ g₂)) / (det(topLeft g₁) det(topLeft g₂))`. -/
noncomputable def kreinUnitaryNormTwoCocycle (p q : ℕ) :
    FreedProjectiveAnomalyBridge.NormTwoCocycle (KreinUnitaryGroup p q) ℂ where
  c g₁ g₂ := Units.mk0 (kreinDetCocycle g₁.1 g₂.1) (kreinDetCocycle_ne_zero_of_kreinUnitary g₁ g₂)
  cocycle g₁ g₂ g₃ := by
    ext
    dsimp [Units.val_mul]
    rw [kreinDetCocycle_two_cocycle g₁.1 g₂.1 g₃.1
      (kreinUnitary_topLeft_det_ne_zero g₁)
      (kreinUnitary_topLeft_det_ne_zero g₂)
      (kreinUnitary_topLeft_det_ne_zero g₃)
      (kreinUnitary_topLeft_det_ne_zero (g₁ * g₂))
      (kreinUnitary_topLeft_det_ne_zero (g₂ * g₃))]
    exact mul_comm _ _
  one_left g := by
    apply Units.ext
    change kreinDetCocycle (1 : KreinUnitaryGroup p q).1 g.1 = 1
    dsimp [kreinDetCocycle]
    have htop1 : topLeft (1 : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) = 1 := by
      rw [← Matrix.fromBlocks_one]
      exact topLeft_fromBlocks 1 0 0 1
    rw [Matrix.one_mul, htop1, Matrix.det_one, one_mul,
      div_self (kreinUnitary_topLeft_det_ne_zero g)]
  one_right g := by
    apply Units.ext
    change kreinDetCocycle g.1 (1 : KreinUnitaryGroup p q).1 = 1
    dsimp [kreinDetCocycle]
    have htop1 : topLeft (1 : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) = 1 := by
      rw [← Matrix.fromBlocks_one]
      exact topLeft_fromBlocks 1 0 0 1
    rw [Matrix.mul_one, htop1, Matrix.det_one, mul_one,
      div_self (kreinUnitary_topLeft_det_ne_zero g)]

/-- `GroupTwoCocycle` on `U(p, q)` with values in `ℂˣ` wrapping `kreinDetCocycle`. -/
noncomputable def kreinUnitaryGroupTwoCocycle (p q : ℕ) :
    GroupTwoCocycle (KreinUnitaryGroup p q) ℂˣ where
  c g₁ g₂ := (kreinUnitaryNormTwoCocycle p q).c g₁ g₂
  one_left g := (kreinUnitaryNormTwoCocycle p q).one_left g
  one_right g := (kreinUnitaryNormTwoCocycle p q).one_right g
  cocycle x y z := by
    rw [(kreinUnitaryNormTwoCocycle p q).cocycle x y z, mul_comm]

/-- Block overlap formula on `U(p, q)`:
`c(g₁, g₂) = det(1 + A₁⁻¹ B₁ C₂ A₂⁻¹)`. -/
theorem kreinUnitaryNormTwoCocycle_eq_det_one_add {p q : ℕ}
    (g₁ g₂ : KreinUnitaryGroup p q) :
    ((kreinUnitaryNormTwoCocycle p q).c g₁ g₂ : ℂ) =
      (1 + (topLeft g₁.1)⁻¹ * topRight g₁.1 * bottomLeft g₂.1 * (topLeft g₂.1)⁻¹).det := by
  change kreinDetCocycle g₁.1 g₂.1 = _
  conv_lhs =>
    rw [← fromBlocks_topLeft_topRight_bottomLeft_bottomRight g₁.1,
      ← fromBlocks_topLeft_topRight_bottomLeft_bottomRight g₂.1]
  exact kreinDetCocycle_eq_det_one_add
    (topLeft g₁.1) (topRight g₁.1) (bottomLeft g₁.1) (bottomRight g₁.1)
    (topLeft g₂.1) (topRight g₂.1) (bottomLeft g₂.1) (bottomRight g₂.1)
    (kreinUnitary_topLeft_det_ne_zero g₁)
    (kreinUnitary_topLeft_det_ne_zero g₂)

/-- Explicit group isomorphism identifying the finite Krein determinant central extension
`CentralExt (kreinUnitaryGroupTwoCocycle p q)` with Freed's central extension
`FreedProjectiveAnomalyBridge.CentralExt (KreinUnitaryGroup p q) ℂ (kreinUnitaryNormTwoCocycle p q)`. -/
noncomputable def centralExtEquivFreed {p q : ℕ} :
    CentralExt (kreinUnitaryGroupTwoCocycle p q) ≃*
      FreedProjectiveAnomalyBridge.CentralExt
        (KreinUnitaryGroup p q) ℂ (kreinUnitaryNormTwoCocycle p q) where
  toFun x := ⟨x.fiber, x.base⟩
  invFun y := ⟨y.g, y.z⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' x y := by
    ext
    · rfl
    · rfl

/-- **Chiral Determinant Stacking Ratio Invariance (R2.3):**
Combines `chiral_det_equivariant`, Freed's `Proj2Mor` scaling (`T₁ = λ • T₀`), and
`correlation_ratio_stacking_invariant`: under invertible chiral basis changes `(W, U)` and any
`Proj2Mor` scale factor `α.scale`, the determinant ratio `det(D₁) / det(D₂)` is invariant. -/
theorem chiral_det_stacking_ratio_invariant {n : ℕ} {V W' : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W'] [Module ℂ W']
    {T₀ T₁ : V →ₗ[ℂ] W'} (α : FreedProjectiveAnomalyBridge.Proj2Mor T₀ T₁)
    (W U D₁ D₂ : Matrix (Fin n) (Fin n) ℂ) (hW : W.det ≠ 0) (hU : U.det ≠ 0) :
    (W * (α.scale.1 • D₁) * U⁻¹).det / (W * (α.scale.1 • D₂) * U⁻¹).det =
      D₁.det / D₂.det := by
  have hlam : W.det * U.det⁻¹ * α.scale.1 ^ n ≠ 0 :=
    mul_ne_zero (mul_ne_zero hW (inv_ne_zero hU)) (pow_ne_zero n α.scale.ne_zero)
  have hfac : ∀ D : Matrix (Fin n) (Fin n) ℂ,
      (W * (α.scale.1 • D) * U⁻¹).det = (W.det * U.det⁻¹ * α.scale.1 ^ n) * D.det := by
    intro D
    rw [chiral_det_equivariant, Matrix.det_smul, Fintype.card_fin]
    ring
  rw [hfac D₁, hfac D₂]
  exact FreedProjectiveAnomalyBridge.correlation_ratio_stacking_invariant
    (W.det * U.det⁻¹ * α.scale.1 ^ n) D₁.det D₂.det hlam

/-- Contrast pairing `chiral_det_stacking_ratio_invariant` with `even_det_invariant_nonneg`:
chiral operators transform projectively with invariant ratios, whereas positive operators
`Dᵀ D` yield an orthogonally invariant nonnegative scalar `(det D)² ≥ 0`. -/
theorem chiral_vs_even_det_bridge {n : ℕ} {V W' : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W'] [Module ℂ W']
    {T₀ T₁ : V →ₗ[ℂ] W'} (α : FreedProjectiveAnomalyBridge.Proj2Mor T₀ T₁)
    (W U D₁ D₂ : Matrix (Fin n) (Fin n) ℂ) (hW : W.det ≠ 0) (hU : U.det ≠ 0)
    (D_even U_even : Matrix (Fin n) (Fin n) ℝ) (hU_even : U_evenᵀ * U_even = 1) :
    ((W * (α.scale.1 • D₁) * U⁻¹).det / (W * (α.scale.1 • D₂) * U⁻¹).det =
      D₁.det / D₂.det) ∧
    ((U_evenᵀ * (D_evenᵀ * D_even) * U_even).det = (D_evenᵀ * D_even).det ∧
      0 ≤ (D_evenᵀ * D_even).det) :=
  ⟨chiral_det_stacking_ratio_invariant α W U D₁ D₂ hW hU,
    even_det_invariant_nonneg D_even U_even hU_even⟩

/-- **Kato–Bruhat Horizon Bridge (`τ`-Section vs. Quillen Determinant Section):**
For idempotents `P, Q`, `tauSection P Q` equals `quillenSection` evaluated on Kato's
intertwiners `W₂₁ = Q P + (1 - Q)(1 - P)` and `W₁₂ = P Q + (1 - P)(1 - Q)`, and vanishes
precisely where `P + Q - 1` (equivalently `W₂₁ * W₁₂`) loses invertibility. -/
theorem tauSection_vs_quillen_horizon {n : ℕ} {K : Type*} [Field K]
    (P Q : Matrix (Fin n) (Fin n) K) (hP : P * P = P) (hQ : Q * Q = Q) :
    tauSection P Q =
      quillenSection (Q * P + (1 - Q) * (1 - P)) (P * Q + (1 - P) * (1 - Q)) ∧
    (tauSection P Q = 0 ↔ ¬ IsUnit (P + Q - 1)) ∧
    (tauSection P Q = 0 ↔
      ¬ IsUnit ((Q * P + (1 - Q) * (1 - P)) * (P * Q + (1 - P) * (1 - Q)))) := by
  have htau_eq : tauSection P Q =
      quillenSection (Q * P + (1 - Q) * (1 - P)) (P * Q + (1 - P) * (1 - Q)) := by
    rw [tauSection_eq_det_kato_mul_rev P Q hP hQ]
    dsimp [quillenSection]
    rw [Matrix.det_mul]
  have htau_sum : tauSection P Q = 0 ↔ ¬ IsUnit (P + Q - 1) := by
    rw [tauSection_eq_det_sumShift_sq, sq_eq_zero_iff, Matrix.isUnit_iff_isUnit_det,
      isUnit_iff_ne_zero, not_not]
  have htau_quillen : tauSection P Q = 0 ↔
      ¬ IsUnit ((Q * P + (1 - Q) * (1 - P)) * (P * Q + (1 - P) * (1 - Q))) := by
    rw [htau_eq]
    exact quillenSection_eq_zero_iff_bruhat_horizon
      (Q * P + (1 - Q) * (1 - P)) (P * Q + (1 - P) * (1 - Q))
  exact ⟨htau_eq, htau_sum, htau_quillen⟩

/-- Noncommutativity witness in `Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem mat2C_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A := by
  refine ⟨!![0, 1; 1, 0], !![1, 0; 0, -1], ?_⟩
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [Matrix.mul_apply] at h01
  norm_num at h01

/-- Noncommutativity witness in `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem mat2R_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A := by
  refine ⟨!![0, 1; 1, 0], !![1, 0; 0, -1], ?_⟩
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [Matrix.mul_apply] at h01
  norm_num at h01

end KreinUnitaryGroupAndFreedBridge

end InfoGeometry.Canonical.FiniteDetLineCocycleBridge
