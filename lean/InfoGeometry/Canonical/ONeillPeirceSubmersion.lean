/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace InfoGeometry.Canonical.ONeillPeirceSubmersion

open Matrix Finset BigOperators
open scoped Matrix

noncomputable section

/-! ## 1. Algebraic O'Neill–Peirce Submersion Split & `A`-Tensor -/

/-- **O'Neill–Peirce Submersion Split `(P, Q)`:**
`P` projects onto the horizontal observable subbundle (`im P`),
and `Q = 1 - P` projects onto the vertical fiber radical (`im Q`). -/
structure ONeillPeirceSplit (𝕜 n : Type*) [CommRing 𝕜] [Fintype n] [DecidableEq n] where
  P : Matrix n n 𝕜
  Q : Matrix n n 𝕜
  P_idem : P * P = P
  Q_idem : Q * Q = Q
  P_add_Q : P + Q = 1
  P_mul_Q : P * Q = 0
  Q_mul_P : Q * P = 0

instance : Inhabited (ONeillPeirceSplit ℝ (Fin 1)) where
  default :=
    { P := 1
      Q := 0
      P_idem := by simp
      Q_idem := by simp
      P_add_Q := by simp
      P_mul_Q := by simp
      Q_mul_P := by simp }

section ONeillPeirceCorrespondence

variable {𝕜 n : Type*} [CommRing 𝕜] [Fintype n] [DecidableEq n]

namespace ONeillPeirceSplit

variable (S : ONeillPeirceSplit 𝕜 n)

/-- **O'Neill Horizontal Non-Integrability `A`-Tensor:**
Measures the vertical component `Q [P X P, P Y P] Q` of the commutator of two
purely horizontal operators `P X P` and `P Y P`. -/
def oneillATensor (X Y : Matrix n n 𝕜) : Matrix n n 𝕜 :=
  S.Q * ((S.P * X * S.P) * (S.P * Y * S.P) - (S.P * Y * S.P) * (S.P * X * S.P)) * S.Q

/-- **Theorem 1 (Vanishing of O'Neill `A`-Tensor for Purely Horizontal Operators):**
Because `S.Q * S.P = 0`, any commutator of purely horizontal operators
`P X P` and `P Y P` stays strictly inside `P (...) P`, so `Q [P X P, P Y P] Q = 0`. -/
theorem oneillATensor_of_pure_horizontal_eq_zero (X Y : Matrix n n 𝕜) :
    S.oneillATensor X Y = 0 := by
  unfold oneillATensor
  rw [Matrix.mul_sub, Matrix.sub_mul]
  have h1 : S.Q * ((S.P * X * S.P) * (S.P * Y * S.P)) * S.Q = 0 := by
    calc
      S.Q * ((S.P * X * S.P) * (S.P * Y * S.P)) * S.Q
          = (S.Q * S.P) * X * S.P * (S.P * Y * S.P) * S.Q := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [S.Q_mul_P]; simp
  have h2 : S.Q * ((S.P * Y * S.P) * (S.P * X * S.P)) * S.Q = 0 := by
    calc
      S.Q * ((S.P * Y * S.P) * (S.P * X * S.P)) * S.Q
          = (S.Q * S.P) * Y * S.P * (S.P * X * S.P) * S.Q := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [S.Q_mul_P]; simp
  rw [h1, h2, sub_self]

/-- **O'Neill Connection / Tangent Lift `A`-Tensor (Peirce Triangle Holonomy `Ω_Q(X, Y)`):**
When horizontal lifts include off-diagonal couplings `Q X P` and `P X Q`
connecting the horizontal base `P` and vertical fiber `Q`, the vertical non-integrability
defect equals `Ω_Q(X, Y) = Q X P Y Q - Q Y P X Q`. -/
def oneillLiftHolonomy (X Y : Matrix n n 𝕜) : Matrix n n 𝕜 :=
  S.Q * X * S.P * Y * S.Q - S.Q * Y * S.P * X * S.Q

/-- **Theorem 2 (Exact O'Neill–Peirce Submersion Curvature Identity):**
`Ω_Q(X, Y) = Q [X, Y] Q - [Q X Q, Q Y Q]`. -/
theorem oneillLiftHolonomy_eq_vertical_commutator_defect (X Y : Matrix n n 𝕜) :
    S.oneillLiftHolonomy X Y =
      S.Q * (X * Y - Y * X) * S.Q -
        ((S.Q * X * S.Q) * (S.Q * Y * S.Q) - (S.Q * Y * S.Q) * (S.Q * X * S.Q)) := by
  have hP : S.P = 1 - S.Q := eq_sub_of_add_eq S.P_add_Q
  have hterm : ∀ U V : Matrix n n 𝕜,
      S.Q * U * S.P * V * S.Q = S.Q * U * V * S.Q - (S.Q * U * S.Q) * (S.Q * V * S.Q) := by
    intro U V
    rw [hP]
    calc
      S.Q * U * (1 - S.Q) * V * S.Q
          = S.Q * U * V * S.Q - S.Q * U * S.Q * V * S.Q := by noncomm_ring
      _ = S.Q * U * V * S.Q - S.Q * U * (S.Q * S.Q) * V * S.Q := by rw [S.Q_idem]
      _ = S.Q * U * V * S.Q - (S.Q * U * S.Q) * (S.Q * V * S.Q) := by
          simp only [Matrix.mul_assoc]
  unfold oneillLiftHolonomy
  rw [hterm X Y, hterm Y X]
  noncomm_ring

end ONeillPeirceSplit

end ONeillPeirceCorrespondence

/-! ## 2. O'Neill Submersion Sectional Curvature Formula -/

section ONeillMetricSubmersionCurvature

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **O'Neill Submersion Sectional Curvature Formula (`K_base = K_total + 3 ‖A_X Y‖_B²`).** -/
def oneillBaseSectionalCurvature
    (S : ONeillPeirceSplit ℝ n)
    (B : Matrix n n ℝ → Matrix n n ℝ → ℝ)
    (K_total : ℝ) (X Y : Matrix n n ℝ) : ℝ :=
  K_total + 3 * B (S.oneillLiftHolonomy X Y) (S.oneillLiftHolonomy X Y)

/-- **Theorem 3 (Non-Negativity of Coarse-Grained Base Curvature on Flat Ambient Spaces).** -/
theorem oneillBaseSectionalCurvature_nonneg_of_flat
    (S : ONeillPeirceSplit ℝ n)
    (B : Matrix n n ℝ → Matrix n n ℝ → ℝ)
    (hB_nonneg : ∀ U : Matrix n n ℝ, 0 ≤ B U U)
    (X Y : Matrix n n ℝ) :
    0 ≤ oneillBaseSectionalCurvature S B 0 X Y := by
  unfold oneillBaseSectionalCurvature
  rw [zero_add]
  exact mul_nonneg (by norm_num) (hB_nonneg (S.oneillLiftHolonomy X Y))

/-- Strict positivity whenever the Peirce–O'Neill holonomy `Ω_Q(X, Y) ≠ 0`. -/
theorem oneillBaseSectionalCurvature_pos_of_holonomy_ne_zero
    (S : ONeillPeirceSplit ℝ n)
    (B : Matrix n n ℝ → Matrix n n ℝ → ℝ)
    (hB_pos_def : ∀ U : Matrix n n ℝ, 0 ≤ B U U ∧ (B U U = 0 → U = 0))
    {X Y : Matrix n n ℝ} (hhol : S.oneillLiftHolonomy X Y ≠ 0) :
    0 < oneillBaseSectionalCurvature S B 0 X Y := by
  unfold oneillBaseSectionalCurvature
  rw [zero_add]
  have hge : 0 ≤ B (S.oneillLiftHolonomy X Y) (S.oneillLiftHolonomy X Y) :=
    (hB_pos_def _).1
  have hne : B (S.oneillLiftHolonomy X Y) (S.oneillLiftHolonomy X Y) ≠ 0 := by
    intro h0
    exact hhol ((hB_pos_def _).2 h0)
  have hgt : 0 < B (S.oneillLiftHolonomy X Y) (S.oneillLiftHolonomy X Y) :=
    lt_of_le_of_ne hge (Ne.symm hne)
  exact mul_pos (by norm_num) hgt

end ONeillMetricSubmersionCurvature

/-! ## 3. Hermitian O'Neill–Grassmannian Dual Curvature Identity -/

/-- **Hermitian O'Neill–Peirce Split `(P, Q)` over `ℂ`:**
Adds `Pᴴ = P` and `Qᴴ = Q` so that off-diagonal lifts `α(X) = Q X P` dualize cleanly via
`α(X)ᴴ = P Xᴴ Q`. -/
structure HermitianONeillPeirceSplit (n : Type*) [Fintype n] [DecidableEq n] where
  P : Matrix n n ℂ
  Q : Matrix n n ℂ
  P_idem : P * P = P
  Q_idem : Q * Q = Q
  P_add_Q : P + Q = 1
  P_mul_Q : P * Q = 0
  Q_mul_P : Q * P = 0
  P_herm : Pᴴ = P
  Q_herm : Qᴴ = Q

instance : Inhabited (HermitianONeillPeirceSplit (Fin 1)) where
  default :=
    { P := 1
      Q := 0
      P_idem := by simp
      Q_idem := by simp
      P_add_Q := by simp
      P_mul_Q := by simp
      Q_mul_P := by simp
      P_herm := by simp
      Q_herm := by simp }

section ONeillDualCurvature

variable {n : Type*} [Fintype n] [DecidableEq n]

namespace HermitianONeillPeirceSplit

variable (S : HermitianONeillPeirceSplit n)

/-- Infinitesimal projector tangent `δ_X P = [X, P] = X P - P X`. -/
def projTangent (X : Matrix n n ℂ) : Matrix n n ℂ :=
  X * S.P - S.P * X

/-- **Peirce-Off-Diagonal Tangent Condition (`dP = dP * P + P * dP`):**
Every commutator tangent `δ_X P = [X, P]` satisfies the projector variation law. -/
theorem projTangent_peirce (X : Matrix n n ℂ) :
    S.projTangent X = S.projTangent X * S.P + S.P * S.projTangent X := by
  unfold projTangent
  calc
    X * S.P - S.P * X
        = (X * (S.P * S.P) - S.P * X * S.P) + (S.P * X * S.P - (S.P * S.P) * X) := by
            rw [S.P_idem]
            abel
    _ = (X * S.P - S.P * X) * S.P + S.P * (X * S.P - S.P * X) := by noncomm_ring

theorem P_mul_projTangent (X : Matrix n n ℂ) :
    S.P * S.projTangent X = S.projTangent X * S.Q := by
  have hQ : S.Q = 1 - S.P := eq_sub_of_add_eq' S.P_add_Q
  rw [hQ, Matrix.mul_sub, Matrix.mul_one]
  calc
    S.P * S.projTangent X
        = (S.projTangent X * S.P + S.P * S.projTangent X) - S.projTangent X * S.P := by abel
    _ = S.projTangent X - S.projTangent X * S.P := by rw [← S.projTangent_peirce X]

theorem Q_mul_projTangent (X : Matrix n n ℂ) :
    S.Q * S.projTangent X = S.projTangent X * S.P := by
  have hQ : S.Q = 1 - S.P := eq_sub_of_add_eq' S.P_add_Q
  rw [hQ, Matrix.sub_mul, Matrix.one_mul]
  calc
    S.projTangent X - S.P * S.projTangent X
        = (S.projTangent X * S.P + S.P * S.projTangent X) - S.P * S.projTangent X := by
            rw [← S.projTangent_peirce X]
    _ = S.projTangent X * S.P := by abel

theorem P_mul_projTangent_mul_P (X : Matrix n n ℂ) :
    S.P * S.projTangent X * S.P = 0 := by
  calc
    S.P * S.projTangent X * S.P = (S.projTangent X * S.Q) * S.P := by
        rw [S.P_mul_projTangent X]
    _ = S.projTangent X * (S.Q * S.P) := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [S.Q_mul_P, Matrix.mul_zero]

/-- **Horizontal Grassmannian Connection Curvature `F_P(X, Y) = P [δ_X P, δ_Y P] P`.** -/
def grassmannCurvature (X Y : Matrix n n ℂ) : Matrix n n ℂ :=
  S.P * (S.projTangent X * S.projTangent Y - S.projTangent Y * S.projTangent X) * S.P

/-- **Vertical O'Neill `A`-Tensor `A_O'Neill(X, Y) = Q X P Y Q - Q Y P X Q`.** -/
def oneillATensor (X Y : Matrix n n ℂ) : Matrix n n ℂ :=
  S.Q * X * S.P * Y * S.Q - S.Q * Y * S.P * X * S.Q

/-- **Off-Diagonal O'Neill Lift Operator `α(X) = Q X P`.** -/
def liftBlock (X : Matrix n n ℂ) : Matrix n n ℂ :=
  S.Q * X * S.P

theorem liftBlock_conjTranspose (X : Matrix n n ℂ) :
    (S.liftBlock X)ᴴ = S.P * Xᴴ * S.Q := by
  unfold liftBlock
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, S.P_herm, S.Q_herm, Matrix.mul_assoc]

/-- **Peirce Expansion of Grassmannian Curvature:**
`F_P(X, Y) = P [δ_X P, δ_Y P] P = P Y Q X P - P X Q Y P`. -/
theorem grassmannCurvature_eq_peirce (X Y : Matrix n n ℂ) :
    S.grassmannCurvature X Y = S.P * Y * S.Q * X * S.P - S.P * X * S.Q * Y * S.P := by
  have hQ : S.Q = 1 - S.P := eq_sub_of_add_eq' S.P_add_Q
  unfold grassmannCurvature projTangent
  rw [hQ]
  have hterm : ∀ U V : Matrix n n ℂ,
      S.P * ((U * S.P - S.P * U) * (V * S.P - S.P * V)) * S.P =
        -(S.P * U * (1 - S.P) * V * S.P) := by
    intro U V
    have hL : S.P * (U * S.P - S.P * U) = S.P * U * S.P - S.P * U := by
      rw [Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, S.P_idem]
    have hR : (V * S.P - S.P * V) * S.P = V * S.P - S.P * V * S.P := by
      rw [Matrix.sub_mul, Matrix.mul_assoc V S.P S.P, S.P_idem]
    calc
      S.P * ((U * S.P - S.P * U) * (V * S.P - S.P * V)) * S.P
          = (S.P * (U * S.P - S.P * U)) * ((V * S.P - S.P * V) * S.P) := by
              simp only [Matrix.mul_assoc]
      _ = (S.P * U * S.P - S.P * U) * (V * S.P - S.P * V * S.P) := by rw [hL, hR]
      _ = (S.P * U * S.P * (V * S.P) - S.P * U * S.P * (S.P * V * S.P)) -
            (S.P * U * (V * S.P) - S.P * U * (S.P * V * S.P)) := by
            rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
      _ = (S.P * U * S.P * V * S.P - S.P * U * (S.P * S.P) * V * S.P) -
            (S.P * U * V * S.P - S.P * U * S.P * V * S.P) := by
            simp only [Matrix.mul_assoc]
      _ = -(S.P * U * V * S.P - S.P * U * S.P * V * S.P) := by
            rw [S.P_idem, sub_self, zero_sub]
      _ = -(S.P * U * (1 - S.P) * V * S.P) := by
            rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.sub_mul]
  rw [Matrix.mul_sub, Matrix.sub_mul, hterm X Y, hterm Y X]
  abel

/-- **Simultaneous Factorization Through `α(X) = Q X P`:**
For Hermitian directions `Xᴴ = X` and `Yᴴ = Y`:
- `A_O'Neill(X, Y) = α(X) α(Y)ᴴ - α(Y) α(X)ᴴ`
- `F_P(X, Y)     = α(Y)ᴴ α(X) - α(X)ᴴ α(Y)`. -/
theorem oneill_and_grassmann_factorization
    {X Y : Matrix n n ℂ} (hX : Xᴴ = X) (hY : Yᴴ = Y) :
    S.oneillATensor X Y = S.liftBlock X * (S.liftBlock Y)ᴴ - S.liftBlock Y * (S.liftBlock X)ᴴ ∧
    S.grassmannCurvature X Y =
      (S.liftBlock Y)ᴴ * S.liftBlock X - (S.liftBlock X)ᴴ * S.liftBlock Y := by
  have hXY : S.liftBlock X * (S.liftBlock Y)ᴴ = S.Q * X * S.P * Y * S.Q := by
    rw [S.liftBlock_conjTranspose, hY]
    unfold liftBlock
    calc
      (S.Q * X * S.P) * (S.P * Y * S.Q)
          = S.Q * X * (S.P * S.P) * Y * S.Q := by simp only [Matrix.mul_assoc]
      _ = S.Q * X * S.P * Y * S.Q := by rw [S.P_idem]
  have hYX : S.liftBlock Y * (S.liftBlock X)ᴴ = S.Q * Y * S.P * X * S.Q := by
    rw [S.liftBlock_conjTranspose, hX]
    unfold liftBlock
    calc
      (S.Q * Y * S.P) * (S.P * X * S.Q)
          = S.Q * Y * (S.P * S.P) * X * S.Q := by simp only [Matrix.mul_assoc]
      _ = S.Q * Y * S.P * X * S.Q := by rw [S.P_idem]
  have hYadjX : (S.liftBlock Y)ᴴ * S.liftBlock X = S.P * Y * S.Q * X * S.P := by
    rw [S.liftBlock_conjTranspose, hY]
    unfold liftBlock
    calc
      (S.P * Y * S.Q) * (S.Q * X * S.P)
          = S.P * Y * (S.Q * S.Q) * X * S.P := by simp only [Matrix.mul_assoc]
      _ = S.P * Y * S.Q * X * S.P := by rw [S.Q_idem]
  have hXadjY : (S.liftBlock X)ᴴ * S.liftBlock Y = S.P * X * S.Q * Y * S.P := by
    rw [S.liftBlock_conjTranspose, hX]
    unfold liftBlock
    calc
      (S.P * X * S.Q) * (S.Q * Y * S.P)
          = S.P * X * (S.Q * S.Q) * Y * S.P := by simp only [Matrix.mul_assoc]
      _ = S.P * X * S.Q * Y * S.P := by rw [S.Q_idem]
  refine ⟨?_, ?_⟩
  · unfold oneillATensor; rw [hXY, hYX]
  · rw [S.grassmannCurvature_eq_peirce, hYadjX, hXadjY]

private theorem scalar_trace_diff_id (gp gq c1 c2 : ℂ) :
    (2 * gp - c1 - c2) - (2 * gq - c1 - c2) = 2 * gp - 2 * gq := by
  ring

private theorem scalar_skew_trace_alg (gp c1 c2 : ℂ) :
    -((c1 - gp) - (gp - c2)) = 2 * gp - c1 - c2 := by
  ring

private theorem trace_swap_pair {n : Type*} [Fintype n] (A B C D : Matrix n n ℂ) :
    Matrix.trace ((A * B) * (C * D)) = Matrix.trace ((D * A) * (B * C)) := by
  calc
    Matrix.trace ((A * B) * (C * D))
        = Matrix.trace (C * (D * (A * B))) := by
            rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
    _ = Matrix.trace ((D * (A * B)) * C) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace ((D * A) * (B * C)) := by simp only [Matrix.mul_assoc]

private theorem trace_cycle_left {n : Type*} [Fintype n] (A B : Matrix n n ℂ) :
    Matrix.trace ((A * B) * (A * B)) = Matrix.trace (B * A * B * A) := by
  calc
    Matrix.trace ((A * B) * (A * B))
        = Matrix.trace (A * (B * (A * B))) := by rw [Matrix.mul_assoc]
    _ = Matrix.trace ((B * (A * B)) * A) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace (B * A * B * A) := by simp only [Matrix.mul_assoc]

/-- **O'Neill–Grassmannian Dual Squared-Norm Identity:**
`Tr(Aᴴ A) - Tr(Fᴴ F) = 2 Tr(G_P(X) G_P(Y)) - 2 Tr(G_Q(X) G_Q(Y))`,
where `G_P(U) = α(U)ᴴ α(U)` and `G_Q(U) = α(U) α(U)ᴴ`. -/
theorem trace_oneillATensor_sq_sub_trace_grassmann_sq
    {X Y : Matrix n n ℂ} (hX : Xᴴ = X) (hY : Yᴴ = Y) :
    let A := S.oneillATensor X Y
    let F := S.grassmannCurvature X Y
    let αX := S.liftBlock X
    let αY := S.liftBlock Y
    Matrix.trace (Aᴴ * A) - Matrix.trace (Fᴴ * F) =
      2 * Matrix.trace ((αXᴴ * αX) * (αYᴴ * αY)) -
      2 * Matrix.trace ((αX * αXᴴ) * (αY * αYᴴ)) := by
  intro A F αX αY
  rcases S.oneill_and_grassmann_factorization hX hY with ⟨hA_eq, hF_eq⟩
  have hA_def : A = αX * αYᴴ - αY * αXᴴ := hA_eq
  have hF_def : F = αYᴴ * αX - αXᴴ * αY := hF_eq
  have hA_herm : Aᴴ = -A := by
    rw [hA_def, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose]
    abel
  have hF_herm : Fᴴ = -F := by
    rw [hF_def, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose]
    abel
  have hTrA :
      Matrix.trace (Aᴴ * A) =
        2 * Matrix.trace ((αXᴴ * αX) * (αYᴴ * αY)) -
        Matrix.trace (αX * αYᴴ * αX * αYᴴ) -
        Matrix.trace (αY * αXᴴ * αY * αXᴴ) := by
    rw [hA_herm, Matrix.neg_mul, Matrix.trace_neg, hA_def, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub]
    have hc1 : Matrix.trace (αX * αYᴴ * (αX * αYᴴ)) =
        Matrix.trace (αX * αYᴴ * αX * αYᴴ) := by
      rw [Matrix.mul_assoc (αX * αYᴴ) αX αYᴴ]
    have hc2 : Matrix.trace (αY * αXᴴ * (αX * αYᴴ)) =
        Matrix.trace ((αXᴴ * αX) * (αYᴴ * αY)) := by
      rw [Matrix.trace_mul_comm (αY * αXᴴ) (αX * αYᴴ)]
      exact trace_swap_pair αX αYᴴ αY αXᴴ
    have hc3 : Matrix.trace (αX * αYᴴ * (αY * αXᴴ)) =
        Matrix.trace ((αXᴴ * αX) * (αYᴴ * αY)) :=
      trace_swap_pair αX αYᴴ αY αXᴴ
    have hc4 : Matrix.trace (αY * αXᴴ * (αY * αXᴴ)) =
        Matrix.trace (αY * αXᴴ * αY * αXᴴ) := by
      rw [Matrix.mul_assoc (αY * αXᴴ) αY αXᴴ]
    rw [hc1, hc2, hc3, hc4]
    exact scalar_skew_trace_alg _ _ _
  have hTrF :
      Matrix.trace (Fᴴ * F) =
        2 * Matrix.trace ((αX * αXᴴ) * (αY * αYᴴ)) -
        Matrix.trace (αX * αYᴴ * αX * αYᴴ) -
        Matrix.trace (αY * αXᴴ * αY * αXᴴ) := by
    rw [hF_herm, Matrix.neg_mul, Matrix.trace_neg, hF_def, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub]
    have hc1 : Matrix.trace (αYᴴ * αX * (αYᴴ * αX)) =
        Matrix.trace (αX * αYᴴ * αX * αYᴴ) :=
      trace_cycle_left αYᴴ αX
    have hc2 : Matrix.trace (αXᴴ * αY * (αYᴴ * αX)) =
        Matrix.trace ((αX * αXᴴ) * (αY * αYᴴ)) := by
      rw [Matrix.trace_mul_comm (αXᴴ * αY) (αYᴴ * αX), trace_swap_pair αYᴴ αX αXᴴ αY,
        Matrix.trace_mul_comm (αY * αYᴴ)]
    have hc3 : Matrix.trace (αYᴴ * αX * (αXᴴ * αY)) =
        Matrix.trace ((αX * αXᴴ) * (αY * αYᴴ)) := by
      rw [trace_swap_pair αYᴴ αX αXᴴ αY, Matrix.trace_mul_comm (αY * αYᴴ)]
    have hc4 : Matrix.trace (αXᴴ * αY * (αXᴴ * αY)) =
        Matrix.trace (αY * αXᴴ * αY * αXᴴ) :=
      trace_cycle_left αXᴴ αY
    rw [hc1, hc2, hc3, hc4]
    exact scalar_skew_trace_alg _ _ _
  rw [hTrA, hTrF]
  exact scalar_trace_diff_id _ _ _ _

theorem trace_oneillATensor_sq_eq_trace_grassmann_sq_of_gram_trace_eq
    {X Y : Matrix n n ℂ} (hX : Xᴴ = X) (hY : Yᴴ = Y)
    (hgram :
      Matrix.trace (((S.liftBlock X)ᴴ * S.liftBlock X) * ((S.liftBlock Y)ᴴ * S.liftBlock Y)) =
      Matrix.trace ((S.liftBlock X * (S.liftBlock X)ᴴ) * (S.liftBlock Y * (S.liftBlock Y)ᴴ))) :
    Matrix.trace ((S.oneillATensor X Y)ᴴ * S.oneillATensor X Y) =
      Matrix.trace ((S.grassmannCurvature X Y)ᴴ * S.grassmannCurvature X Y) := by
  have h := S.trace_oneillATensor_sq_sub_trace_grassmann_sq hX hY
  dsimp only at h
  rw [hgram, sub_self] at h
  exact sub_eq_zero.mp h

end HermitianONeillPeirceSplit

end ONeillDualCurvature

/-! ## 4. Rank-1 Lift Specialization & Explicit `2 × 2` Pauli Witness -/

section RankOneSpecialization

/-- Rank-1 outer product operator `|u⟩⟨v|` (`(u vᴴ)_{ij} = u_i * star v_j`). -/
def rankOneOp {n : Type*} (u v : n → ℂ) : Matrix n n ℂ :=
  Matrix.of fun i j => u i * star (v j)

/-- Hermitian inner product `⟨x, y⟩ = ∑ i, star (x i) * y i`. -/
def vecInner {n : Type*} [Fintype n] (x y : n → ℂ) : ℂ :=
  ∑ i : n, star (x i) * y i

theorem rankOneOp_conjTranspose {n : Type*} (u v : n → ℂ) :
    (rankOneOp u v)ᴴ = rankOneOp v u := by
  ext i j
  simp [rankOneOp, Matrix.conjTranspose_apply, mul_comm]

theorem rankOneOp_mul {n : Type*} [Fintype n] (u₁ v₁ u₂ v₂ : n → ℂ) :
    rankOneOp u₁ v₁ * rankOneOp u₂ v₂ = vecInner v₁ u₂ • rankOneOp u₁ v₂ := by
  ext i j
  simp only [rankOneOp, vecInner, Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply,
    smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

theorem trace_rankOneOp {n : Type*} [Fintype n] (u v : n → ℂ) :
    Matrix.trace (rankOneOp u v) = vecInner v u := by
  simp only [Matrix.trace, Matrix.diag, rankOneOp, vecInner, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact mul_comm _ _

/-- Exact trace of the horizontal Gramian product for rank-1 lifts. -/
theorem trace_rankOne_gramP {n : Type*} [Fintype n] (uX vX uY vY : n → ℂ) :
    Matrix.trace (((rankOneOp uX vX)ᴴ * rankOneOp uX vX) *
        ((rankOneOp uY vY)ᴴ * rankOneOp uY vY)) =
      vecInner uX uX * vecInner uY uY * (vecInner vX vY * vecInner vY vX) := by
  rw [rankOneOp_conjTranspose, rankOneOp_conjTranspose,
    rankOneOp_mul, rankOneOp_mul, Matrix.smul_mul, Matrix.mul_smul, rankOneOp_mul,
    smul_smul, smul_smul, Matrix.trace_smul, trace_rankOneOp, smul_eq_mul]
  exact mul_assoc _ _ _

/-- Exact trace of the vertical Gramian product for rank-1 lifts. -/
theorem trace_rankOne_gramQ {n : Type*} [Fintype n] (uX vX uY vY : n → ℂ) :
    Matrix.trace ((rankOneOp uX vX * (rankOneOp uX vX)ᴴ) *
        (rankOneOp uY vY * (rankOneOp uY vY)ᴴ)) =
      vecInner vX vX * vecInner vY vY * (vecInner uX uY * vecInner uY uX) := by
  rw [rankOneOp_conjTranspose, rankOneOp_conjTranspose,
    rankOneOp_mul, rankOneOp_mul, Matrix.smul_mul, Matrix.mul_smul, rankOneOp_mul,
    smul_smul, smul_smul, Matrix.trace_smul, trace_rankOneOp, smul_eq_mul]
  exact mul_assoc _ _ _

/-- **Rank-1 Specialization of the O'Neill–Grassmannian Dual Norm Identity.** -/
theorem trace_oneillATensor_sq_sub_trace_grassmann_sq_rankOne
    {n : Type*} [Fintype n] [DecidableEq n]
    (S : HermitianONeillPeirceSplit n)
    {X Y : Matrix n n ℂ} (hX : Xᴴ = X) (hY : Yᴴ = Y)
    (uX vX uY vY : n → ℂ)
    (hαX : S.liftBlock X = rankOneOp uX vX)
    (hαY : S.liftBlock Y = rankOneOp uY vY) :
    Matrix.trace ((S.oneillATensor X Y)ᴴ * S.oneillATensor X Y) -
      Matrix.trace ((S.grassmannCurvature X Y)ᴴ * S.grassmannCurvature X Y) =
      2 * (vecInner uX uX * vecInner uY uY * (vecInner vX vY * vecInner vY vX)) -
      2 * (vecInner vX vX * vecInner vY vY * (vecInner uX uY * vecInner uY uX)) := by
  have h := S.trace_oneillATensor_sq_sub_trace_grassmann_sq hX hY
  dsimp only at h
  rw [hαX, hαY, trace_rankOne_gramP, trace_rankOne_gramQ] at h
  exact h

/-- **Rank-1 Balanced Equality Corollary:**
Whenever the rank-1 horizontal and vertical Gramian invariants coincide (for instance,
biorthogonal or equal-overlap rank-1 lifts), the O'Neill and Grassmannian Hilbert–Schmidt
squared norms are identically equal. -/
theorem trace_oneillATensor_sq_eq_trace_grassmann_sq_of_rankOne_balanced
    {n : Type*} [Fintype n] [DecidableEq n]
    (S : HermitianONeillPeirceSplit n)
    {X Y : Matrix n n ℂ} (hX : Xᴴ = X) (hY : Yᴴ = Y)
    (uX vX uY vY : n → ℂ)
    (hαX : S.liftBlock X = rankOneOp uX vX)
    (hαY : S.liftBlock Y = rankOneOp uY vY)
    (hbal :
      vecInner uX uX * vecInner uY uY * (vecInner vX vY * vecInner vY vX) =
      vecInner vX vX * vecInner vY vY * (vecInner uX uY * vecInner uY uX)) :
    Matrix.trace ((S.oneillATensor X Y)ᴴ * S.oneillATensor X Y) =
      Matrix.trace ((S.grassmannCurvature X Y)ᴴ * S.grassmannCurvature X Y) := by
  have h := trace_oneillATensor_sq_sub_trace_grassmann_sq_rankOne S hX hY uX vX uY vY hαX hαY
  rw [hbal, sub_self] at h
  exact sub_eq_zero.mp h

end RankOneSpecialization

/-- Explicit closed `2 × 2` complex matrix non-commutativity witness (`A * B ≠ B * A`, Trap T16). -/
theorem matrix2_complex_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A := by
  refine ⟨!![0, 1; 0, 0], !![0, 0; 1, 0], ?_⟩
  intro h
  have h00 := congr_fun (congr_fun h 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00

/-- Concrete `2 × 2` Hermitian O'Neill–Peirce split (`P = E_{00}`, `Q = E_{11}`). -/
def pauliONeillSplit : HermitianONeillPeirceSplit (Fin 2) where
  P := !![1, 0; 0, 0]
  Q := !![0, 0; 0, 1]
  P_idem := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  Q_idem := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  P_add_Q := by ext i j; fin_cases i <;> fin_cases j <;> simp
  P_mul_Q := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  Q_mul_P := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  P_herm := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]
  Q_herm := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]

private theorem scalar_neg_conj_two_I_sq :
    -((starRingEnd ℂ) (2 : ℂ) * Complex.I * ((2 : ℂ) * Complex.I)) = 4 := by
  simp only [map_ofNat]
  rw [show (2 : ℂ) * Complex.I * ((2 : ℂ) * Complex.I) = 4 * (Complex.I * Complex.I) by ring,
    Complex.I_mul_I]
  norm_num

/-- Concrete Pauli witness: both `A_O'Neill(σ_x, σ_y)` and `F_P(σ_x, σ_y)` are nonzero and have
exact Hilbert–Schmidt squared norm `4`. -/
theorem oneill_pauli_witness_norms :
    let X : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
    let Y : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]
    let A := pauliONeillSplit.oneillATensor X Y
    let F := pauliONeillSplit.grassmannCurvature X Y
    A ≠ 0 ∧ F ≠ 0 ∧ Matrix.trace (Aᴴ * A) = 4 ∧ Matrix.trace (Fᴴ * F) = 4 := by
  intro X Y A F
  have hA_eq : A = !![0, 0; 0, -2 * Complex.I] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, X, Y, pauliONeillSplit, HermitianONeillPeirceSplit.oneillATensor]
    ring
  have hF_eq : F = !![-2 * Complex.I, 0; 0, 0] := by
    have hFp := pauliONeillSplit.grassmannCurvature_eq_peirce X Y
    ext i j
    have hij := congr_fun (congr_fun hFp i) j
    fin_cases i <;> fin_cases j <;>
      simp [F, X, Y, pauliONeillSplit] at hij ⊢ <;>
      exact hij.trans (by ring)
  have hA_ne : A ≠ 0 := by
    intro h
    have h11 := congr_fun (congr_fun (hA_eq.symm.trans h) 1) 1
    simp [Complex.I_ne_zero] at h11
  have hF_ne : F ≠ 0 := by
    intro h
    have h00 := congr_fun (congr_fun (hF_eq.symm.trans h) 0) 0
    simp [Complex.I_ne_zero] at h00
  have hTrA : Matrix.trace (Aᴴ * A) = 4 := by
    rw [hA_eq]
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two]
    exact scalar_neg_conj_two_I_sq
  have hTrF : Matrix.trace (Fᴴ * F) = 4 := by
    rw [hF_eq]
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two]
    exact scalar_neg_conj_two_I_sq
  exact ⟨hA_ne, hF_ne, hTrA, hTrF⟩

end

end InfoGeometry.Canonical.ONeillPeirceSubmersion
