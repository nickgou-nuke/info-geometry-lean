/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Inference.LatentCoincidenceTriFactor
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recursive-NMU Underapproximation and Graph-Regularized NMF (GNMF) for Coincidence Matrices

Completes the two previously absent algebraic layers atop
`InfoGeometry.Inference.LatentCoincidenceTriFactor`:

1. **Recursive Nonnegative Matrix Underapproximation (Recursive-NMU, Gillis–Glineur / Gillis–Plemmons)**:
   - `IsUnderapprox M A`: entrywise `0 ≤ A i j ≤ M i j`.
   - `nmuResidual_nonneg_of_underapprox`: peeling `A` preserves nonnegativity (`0 ≤ M - A`).
   - `nmu_step_frobSq_identity` & `nmu_step_frobSq_decrease`: exact non-negative residual cross-term
     proves `‖M - A‖_F² + ‖A‖_F² ≤ ‖M‖_F²`.
   - `latentCoincidence_underapprox_of_core_le`: peeling any underapproximating bipartite coupling
     `S₁ ≤ S` inside `L * S * Rᵀ` yields a nonnegative residual coincidence matrix
     `latentCoincidence L (S - S₁) R`.
2. **Graph-Regularized NMF (GNMF, Cai–He–Han–Huang)**:
   - `graphLaplacian W`: `Diagonal (fun i => ∑ j, W i j) - W`.
   - `gnmfTraceReg_eq_dirichletEnergy`: for any symmetric graph affinity `W i j = W j i`,
     `Tr(Uᵀ L_W U) = (1/2) ∑_k ∑_{i,j} W_{ij} (U_{ik} - U_{jk})²`.
   - `gnmfTraceReg_nonneg`, `gnmfTraceReg_eq_zero_of_const`, and `gnmfObjective_nonneg`.
-/

noncomputable section
set_option autoImplicit false

namespace InfoGeometry.Inference.RecursiveNMUAndGNMFCoincidence

open InfoGeometry.Inference.LatentCoincidenceTriFactor
open scoped BigOperators Matrix

section RecursiveNMU

variable {I J A B : Type*} [Fintype I] [Fintype J] [Fintype A] [Fintype B]

/-- Entrywise nonnegativity of a real matrix. -/
def IsNonnegMat (M : Matrix I J ℝ) : Prop :=
  ∀ i j, 0 ≤ M i j

/-- Underapproximation predicate `0 ≤ A ≤ M` entrywise (Gillis–Glineur constraint). -/
def IsUnderapprox (M A : Matrix I J ℝ) : Prop :=
  IsNonnegMat A ∧ ∀ i j, A i j ≤ M i j

/-- Residual matrix after subtracting an NMU component. -/
def nmuResidual (M A : Matrix I J ℝ) : Matrix I J ℝ := M - A

/-- Squared Frobenius norm `∑_{i,j} M_{ij}²`. -/
def frobSq (M : Matrix I J ℝ) : ℝ :=
  ∑ i : I, ∑ j : J, (M i j) ^ 2

theorem frobSq_nonneg (M : Matrix I J ℝ) : 0 ≤ frobSq M := by
  unfold frobSq
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _

omit [Fintype I] [Fintype J] in
theorem nmuResidual_nonneg_of_underapprox {M A : Matrix I J ℝ}
    (h : IsUnderapprox M A) : IsNonnegMat (nmuResidual M A) := fun i j =>
  sub_nonneg.mpr (h.2 i j)

omit [Fintype I] [Fintype J] in
theorem nmuResidual_le_orig {M A : Matrix I J ℝ}
    (h : IsUnderapprox M A) (i : I) (j : J) : nmuResidual M A i j ≤ M i j := by
  dsimp [nmuResidual]
  linarith [h.1 i j]

/-- Exact Frobenius decomposition of an additive residual step `M = (M - A) + A`. -/
theorem nmu_step_frobSq_identity (M A : Matrix I J ℝ) :
    frobSq M = frobSq (M - A) + frobSq A +
      2 * ∑ i : I, ∑ j : J, (M i j - A i j) * A i j := by
  unfold frobSq
  have hpoint (i : I) (j : J) :
      (M i j) ^ 2 = (M i j - A i j) ^ 2 + (A i j) ^ 2 + 2 * ((M i j - A i j) * A i j) := by
    ring
  calc
    ∑ i : I, ∑ j : J, (M i j) ^ 2
        = ∑ i : I, ∑ j : J,
            ((M i j - A i j) ^ 2 + (A i j) ^ 2 + 2 * ((M i j - A i j) * A i j)) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hpoint i j
    _ = ∑ i : I, (∑ j : J, ((M i j - A i j) ^ 2 + (A i j) ^ 2) +
          ∑ j : J, 2 * ((M i j - A i j) * A i j)) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_add_distrib
    _ = (∑ i : I, ∑ j : J, ((M i j - A i j) ^ 2 + (A i j) ^ 2)) +
          ∑ i : I, ∑ j : J, 2 * ((M i j - A i j) * A i j) := Finset.sum_add_distrib
    _ = (∑ i : I, ∑ j : J, (M i j - A i j) ^ 2) + (∑ i : I, ∑ j : J, (A i j) ^ 2) +
          2 * ∑ i : I, ∑ j : J, (M i j - A i j) * A i j := by
          have h1 :
              ∑ i : I, ∑ j : J, ((M i j - A i j) ^ 2 + (A i j) ^ 2) =
                (∑ i : I, ∑ j : J, (M i j - A i j) ^ 2) + ∑ i : I, ∑ j : J, (A i j) ^ 2 := by
            calc
              ∑ i : I, ∑ j : J, ((M i j - A i j) ^ 2 + (A i j) ^ 2)
                  = ∑ i : I, (∑ j : J, (M i j - A i j) ^ 2 + ∑ j : J, (A i j) ^ 2) := by
                    refine Finset.sum_congr rfl fun i _ => Finset.sum_add_distrib
              _ = _ := Finset.sum_add_distrib
          have h2 :
              ∑ i : I, ∑ j : J, 2 * ((M i j - A i j) * A i j) =
                2 * ∑ i : I, ∑ j : J, (M i j - A i j) * A i j := by
            calc
              ∑ i : I, ∑ j : J, 2 * ((M i j - A i j) * A i j)
                  = ∑ i : I, 2 * ∑ j : J, (M i j - A i j) * A i j := by
                    refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
              _ = 2 * ∑ i : I, ∑ j : J, (M i j - A i j) * A i j :=
                    (Finset.mul_sum _ _ _).symm
          rw [h1, h2]

/-- **Monotone Recursive-NMU Descent:** Every nonnegative underapproximation `0 ≤ A ≤ M`
strictly captures `‖A‖_F²` out of `‖M‖_F²`: `‖M - A‖_F² + ‖A‖_F² ≤ ‖M‖_F²`. -/
theorem nmu_step_frobSq_decrease {M A : Matrix I J ℝ} (h : IsUnderapprox M A) :
    frobSq (nmuResidual M A) + frobSq A ≤ frobSq M := by
  have hcross : 0 ≤ ∑ i : I, ∑ j : J, (M i j - A i j) * A i j := by
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    exact mul_nonneg (sub_nonneg.mpr (h.2 i j)) (h.1 i j)
  unfold nmuResidual
  linarith [nmu_step_frobSq_identity M A]

omit [Fintype I] [Fintype J] in
/-- Residual of peeling a sub-coupling `S₁` from a tri-factor coincidence matrix
`latentCoincidence L S R` equals `latentCoincidence L (S - S₁) R`. -/
theorem latentCoincidence_sub_middle
    (L : Matrix I A ℝ) (S S₁ : Matrix A B ℝ) (R : Matrix J B ℝ) :
    latentCoincidence L S R - latentCoincidence L S₁ R =
      latentCoincidence L (S - S₁) R := by
  ext i j
  simp only [Matrix.sub_apply, latentCoincidence_apply]
  have hterm (a : A) :
      (∑ b : B, (L i a * S a b) * R j b) - (∑ b : B, (L i a * S₁ a b) * R j b) =
        ∑ b : B, (L i a * (S a b - S₁ a b)) * R j b := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => hterm a

omit [Fintype I] [Fintype J] in
/-- Peeling any underapproximating bipartite edge coupling `0 ≤ S₁ ≤ S` preserves
underapproximation and nonnegativity on the full tri-factor coincidence surface. -/
theorem latentCoincidence_underapprox_of_core_le
    (L : Matrix I A ℝ) (S S₁ : Matrix A B ℝ) (R : Matrix J B ℝ)
    (hL : ∀ i a, 0 ≤ L i a) (hR : ∀ j b, 0 ≤ R j b) (hS : IsUnderapprox S S₁) :
    IsUnderapprox (latentCoincidence L S R) (latentCoincidence L S₁ R) := by
  refine ⟨fun i j => latentCoincidence_nonneg L S₁ R hL hS.1 hR i j, fun i j => ?_⟩
  have hdiff :
      0 ≤ latentCoincidence L (S - S₁) R i j :=
    latentCoincidence_nonneg L (S - S₁) R hL (fun a b => sub_nonneg.mpr (hS.2 a b)) hR i j
  have heq := congrFun (congrFun (latentCoincidence_sub_middle L S S₁ R) i) j
  simp only [Matrix.sub_apply] at heq
  linarith

end RecursiveNMU

section GraphRegularizedNMF

variable {I J K A B : Type*} [Fintype I] [DecidableEq I] [Fintype K]

/-- Vertex degree `d_i = ∑_j W_{ij}` for a coincidence affinity matrix `W`. -/
def graphDeg (W : Matrix I I ℝ) (i : I) : ℝ :=
  ∑ j : I, W i j

/-- Unnormalized graph Laplacian `L_W = D_W - W`. -/
def graphLaplacian (W : Matrix I I ℝ) : Matrix I I ℝ :=
  Matrix.diagonal (graphDeg W) - W

/-- Graph Dirichlet smoothness energy `(1/2) ∑_k ∑_{i,j} W_{ij} (U_{ik} - U_{jk})²`. -/
def graphDirichletEnergy (W : Matrix I I ℝ) (U : Matrix I K ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ k : K, ∑ i : I, ∑ j : I, W i j * (U i k - U j k) ^ 2

/-- GNMF trace regularizer `Tr(Uᵀ L_W U)`. -/
def gnmfTraceReg (W : Matrix I I ℝ) (U : Matrix I K ℝ) : ℝ :=
  Matrix.trace (Uᵀ * graphLaplacian W * U)

/-- **Cai–He–Han–Huang GNMF Identity:**
For every symmetric graph weight matrix `W i j = W j i`,
`Tr(Uᵀ L_W U) = (1/2) ∑_k ∑_{i,j} W_{ij} (U_{ik} - U_{jk})²`. -/
theorem gnmfTraceReg_eq_dirichletEnergy (W : Matrix I I ℝ) (U : Matrix I K ℝ)
    (hW : ∀ i j, W i j = W j i) :
    gnmfTraceReg W U = graphDirichletEnergy W U := by
  unfold gnmfTraceReg graphDirichletEnergy Matrix.trace Matrix.diag
  have hcol (k : K) :
      (Uᵀ * graphLaplacian W * U) k k =
        (1 / 2 : ℝ) * ∑ i : I, ∑ j : I, W i j * (U i k - U j k) ^ 2 := by
    have hdiag :
        (Uᵀ * Matrix.diagonal (graphDeg W) * U) k k =
          ∑ i : I, ∑ j : I, W i j * (U i k) ^ 2 := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply]
      calc
        ∑ x : I, (∑ x_1 : I, U x_1 k * if x_1 = x then graphDeg W x_1 else 0) * U x k
            = ∑ x : I, (U x k * graphDeg W x) * U x k := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.sum_eq_single x]
              · simp
              · intro x1 _ hx1
                simp [hx1]
              · intro hx
                exact False.elim (hx (Finset.mem_univ x))
        _ = ∑ i : I, graphDeg W i * (U i k) ^ 2 := by
              refine Finset.sum_congr rfl fun i _ => by ring
        _ = ∑ i : I, ∑ j : I, W i j * (U i k) ^ 2 := by
              refine Finset.sum_congr rfl fun i _ => ?_
              unfold graphDeg
              rw [Finset.sum_mul]
    have hWmat :
        (Uᵀ * W * U) k k = ∑ i : I, ∑ j : I, W i j * (U i k * U j k) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      calc
        ∑ j : I, (∑ i : I, U i k * W i j) * U j k
            = ∑ j : I, ∑ i : I, W i j * (U i k * U j k) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => by ring
        _ = ∑ i : I, ∑ j : I, W i j * (U i k * U j k) := Finset.sum_comm
    have hsplit :
        (Uᵀ * graphLaplacian W * U) k k =
          (Uᵀ * Matrix.diagonal (graphDeg W) * U) k k - (Uᵀ * W * U) k k := by
      unfold graphLaplacian
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply]
    have hswap :
        ∑ i : I, ∑ j : I, W i j * (U j k) ^ 2 =
          ∑ i : I, ∑ j : I, W i j * (U i k) ^ 2 := by
      calc
        ∑ i : I, ∑ j : I, W i j * (U j k) ^ 2
            = ∑ j : I, ∑ i : I, W i j * (U j k) ^ 2 := Finset.sum_comm
        _ = ∑ j : I, ∑ i : I, W j i * (U j k) ^ 2 := by
              refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
                rw [hW i j]
    have hdir :
        ∑ i : I, ∑ j : I, W i j * (U i k - U j k) ^ 2 =
          2 * ((Uᵀ * Matrix.diagonal (graphDeg W) * U) k k - (Uᵀ * W * U) k k) := by
      have hexp (i j : I) :
          W i j * (U i k - U j k) ^ 2 =
            W i j * (U i k) ^ 2 + W i j * (U j k) ^ 2 - 2 * (W i j * (U i k * U j k)) := by
        ring
      calc
        ∑ i : I, ∑ j : I, W i j * (U i k - U j k) ^ 2
            = ∑ i : I, ∑ j : I,
                (W i j * (U i k) ^ 2 + W i j * (U j k) ^ 2 - 2 * (W i j * (U i k * U j k))) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hexp i j
        _ = (∑ i : I, ∑ j : I, (W i j * (U i k) ^ 2 + W i j * (U j k) ^ 2)) -
              ∑ i : I, ∑ j : I, 2 * (W i j * (U i k * U j k)) := by
              simp only [Finset.sum_sub_distrib]
        _ = ((∑ i : I, ∑ j : I, W i j * (U i k) ^ 2) +
              ∑ i : I, ∑ j : I, W i j * (U j k) ^ 2) -
              2 * ∑ i : I, ∑ j : I, W i j * (U i k * U j k) := by
              have ha :
                  ∑ i : I, ∑ j : I, (W i j * (U i k) ^ 2 + W i j * (U j k) ^ 2) =
                    (∑ i : I, ∑ j : I, W i j * (U i k) ^ 2) +
                      ∑ i : I, ∑ j : I, W i j * (U j k) ^ 2 := by
                calc
                  ∑ i : I, ∑ j : I, (W i j * (U i k) ^ 2 + W i j * (U j k) ^ 2)
                      = ∑ i : I, (∑ j : I, W i j * (U i k) ^ 2 + ∑ j : I, W i j * (U j k) ^ 2) := by
                        refine Finset.sum_congr rfl fun i _ => Finset.sum_add_distrib
                  _ = _ := Finset.sum_add_distrib
              have hb :
                  ∑ i : I, ∑ j : I, 2 * (W i j * (U i k * U j k)) =
                    2 * ∑ i : I, ∑ j : I, W i j * (U i k * U j k) := by
                calc
                  ∑ i : I, ∑ j : I, 2 * (W i j * (U i k * U j k))
                      = ∑ i : I, 2 * ∑ j : I, W i j * (U i k * U j k) := by
                        refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
                  _ = _ := (Finset.mul_sum _ _ _).symm
              rw [ha, hb]
        _ = 2 * ((Uᵀ * Matrix.diagonal (graphDeg W) * U) k k - (Uᵀ * W * U) k k) := by
              rw [hswap, hdiag, hWmat]
              ring
    rw [hsplit, hdir]
    ring
  calc
    ∑ k : K, (Uᵀ * graphLaplacian W * U) k k
        = ∑ k : K, (1 / 2 : ℝ) * ∑ i : I, ∑ j : I, W i j * (U i k - U j k) ^ 2 := by
          refine Finset.sum_congr rfl fun k _ => hcol k
    _ = (1 / 2 : ℝ) * ∑ k : K, ∑ i : I, ∑ j : I, W i j * (U i k - U j k) ^ 2 :=
          (Finset.mul_sum _ _ _).symm

/-- Nonnegativity of GNMF graph regularization `0 ≤ Tr(Uᵀ L_W U)` for symmetric `W ≥ 0`. -/
theorem gnmfTraceReg_nonneg (W : Matrix I I ℝ) (U : Matrix I K ℝ)
    (hW_sym : ∀ i j, W i j = W j i) (hW_nn : ∀ i j, 0 ≤ W i j) :
    0 ≤ gnmfTraceReg W U := by
  rw [gnmfTraceReg_eq_dirichletEnergy W U hW_sym]
  unfold graphDirichletEnergy
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ =>
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (hW_nn i j) (sq_nonneg _))

/-- Constant feature columns lie identically in the kernel of the GNMF regularizer. -/
theorem gnmfTraceReg_eq_zero_of_const (W : Matrix I I ℝ) (c : K → ℝ)
    (hW_sym : ∀ i j, W i j = W j i) :
    gnmfTraceReg W (fun _ k => c k) = 0 := by
  rw [gnmfTraceReg_eq_dirichletEnergy W (fun _ k => c k) hW_sym]
  simp [graphDirichletEnergy]

/-- Full coupled tri-factor GNMF objective `‖M - L S Rᵀ‖_F² + λ Tr(Lᵀ L_W L)` is nonnegative. -/
theorem gnmfObjective_nonneg [Fintype J] [Fintype A] [Fintype B]
    (M : Matrix I J ℝ) (L : Matrix I A ℝ) (S : Matrix A B ℝ) (R : Matrix J B ℝ)
    (W : Matrix I I ℝ) (lam : ℝ)
    (hlam : 0 ≤ lam) (hW_sym : ∀ i j, W i j = W j i) (hW_nn : ∀ i j, 0 ≤ W i j) :
    0 ≤ frobSq (M - latentCoincidence L S R) + lam * gnmfTraceReg W L :=
  add_nonneg (frobSq_nonneg _) (mul_nonneg hlam (gnmfTraceReg_nonneg W L hW_sym hW_nn))

end GraphRegularizedNMF

end InfoGeometry.Inference.RecursiveNMUAndGNMFCoincidence
