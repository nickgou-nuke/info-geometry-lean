/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.SuperGrassmannian.GradedBracketComparison
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Data.Matrix.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace InfoGeometry.Quantization.ParaKahlerSuperGrassmannianKilling

noncomputable section

-- ============================================================================
-- Section 1: Para-Kähler Operator Geometry & Split-Signature Matrix Triple
-- ============================================================================

section ParaKahlerStructure

variable {A : Type*} [Ring A]
variable {R : Type*} [AddCommGroup R]

/-- A paracomplex structure on an associative operator algebra:
an involution `K` satisfying `K² = 1`. -/
structure ParacomplexStructure (A : Type*) [Ring A] where
  K : A
  sq : K * K = 1

/-- Constructive `ParacomplexStructure` witness on `Matrix (Fin 2) (Fin 2) ℝ`. -/
def paracomplexMatrix2Witness : ParacomplexStructure (Matrix (Fin 2) (Fin 2) ℝ) where
  K := !![1, 0; 0, -1]
  sq := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Symmetric trace metric `g(X, Y) := τ(X Y + Y X)`. -/
def paraMetric (τ : A →+ R) (X Y : A) : R :=
  τ (X * Y + Y * X)

/-- Symplectic 2-form `ω(X, Y) := τ(K (X Y - Y X))`. -/
def paraSymplectic (τ : A →+ R) (K : A) (X Y : A) : R :=
  τ (K * (X * Y - Y * X))

/-- Skew-symmetry of the induced symplectic 2-form: `ω(Y, X) = -ω(X, Y)`. -/
theorem parasymplectic_skew
    (τ : A →+ R) (K : A) (X Y : A) :
    paraSymplectic τ K Y X = - paraSymplectic τ K X Y := by
  unfold paraSymplectic
  have hsub : K * (Y * X - X * Y) = - (K * (X * Y - Y * X)) := by
    calc K * (Y * X - X * Y)
        = K * (-(X * Y - Y * X)) := by
          have : Y * X - X * Y = -(X * Y - Y * X) := by abel
          rw [this]
      _ = - (K * (X * Y - Y * X)) := by rw [mul_neg]
  rw [hsub, map_neg]

end ParaKahlerStructure

section ParaKahlerMatrixTriple

variable {n : ℕ}

/-- Matrix Para-Kähler triple `(G, Ω, K)` with `K = G ω = Ω g` and `K² = 1`. -/
structure ParaKahlerTriple (n : ℕ) where
  G : Matrix (Fin n) (Fin n) ℝ
  g : Matrix (Fin n) (Fin n) ℝ
  Ω : Matrix (Fin n) (Fin n) ℝ
  ω : Matrix (Fin n) (Fin n) ℝ
  K : Matrix (Fin n) (Fin n) ℝ
  G_symm : G.transpose = G
  g_symm : g.transpose = g
  Ω_skew : Ω.transpose = -Ω
  ω_skew : ω.transpose = -ω
  Gg : G * g = 1
  gG : g * G = 1
  Ωω : Ω * ω = 1
  ωΩ : ω * Ω = 1
  K_eq_Gω : K = G * ω
  K_eq_Ωg : K = Ω * g
  K_sq : K * K = 1

/-- Concrete `2×2` split-signature witness for `ParaKahlerTriple 2` (Gate 2.5):
`G = [[0, 1], [1, 0]]`, `Ω = [[0, 1], [-1, 0]]`, `K = [[1, 0], [0, -1]]`. -/
def paraKahlerTriple2Witness : ParaKahlerTriple 2 where
  G := !![0, 1; 1, 0]
  g := !![0, 1; 1, 0]
  Ω := !![0, 1; -1, 0]
  ω := !![0, -1; 1, 0]
  K := !![1, 0; 0, -1]
  G_symm := by ext i j; fin_cases i <;> fin_cases j <;> simp
  g_symm := by ext i j; fin_cases i <;> fin_cases j <;> simp
  Ω_skew := by ext i j; fin_cases i <;> fin_cases j <;> simp
  ω_skew := by ext i j; fin_cases i <;> fin_cases j <;> simp
  Gg := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  gG := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  Ωω := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  ωΩ := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  K_eq_Gω := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  K_eq_Ωg := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  K_sq := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

instance : Inhabited (ParaKahlerTriple 2) := ⟨paraKahlerTriple2Witness⟩

def matE2 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
def matF2 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 1, 0]

theorem matE2_mul_matF2_ne : matE2 * matF2 ≠ matF2 * matE2 := by
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
  simp [matE2, matF2, Matrix.mul_apply, Fin.sum_univ_two] at h00

namespace ParaKahlerTriple

variable (P : ParaKahlerTriple n)

theorem K_transpose_eq_neg_ωG : P.K.transpose = -(P.ω * P.G) := by
  rw [P.K_eq_Gω, Matrix.transpose_mul, P.ω_skew, P.G_symm]; noncomm_ring

theorem K_transpose_eq_neg_gΩ : P.K.transpose = -(P.g * P.Ω) := by
  rw [P.K_eq_Ωg, Matrix.transpose_mul, P.g_symm, P.Ω_skew]; noncomm_ring

theorem K_mul_Ω : P.K * P.Ω = P.G := by
  rw [P.K_eq_Gω, Matrix.mul_assoc, P.ωΩ, mul_one]

theorem Ω_mul_K_transpose : P.Ω * P.K.transpose = -P.G := by
  rw [P.K_transpose_eq_neg_ωG]
  calc P.Ω * -(P.ω * P.G) = -(P.Ω * P.ω) * P.G := by noncomm_ring
    _ = -P.G := by rw [P.Ωω, neg_one_mul]

theorem K_mul_G : P.K * P.G = P.Ω := by
  rw [P.K_eq_Ωg, Matrix.mul_assoc, P.gG, mul_one]

theorem G_mul_K_transpose : P.G * P.K.transpose = -P.Ω := by
  rw [P.K_transpose_eq_neg_gΩ]
  calc P.G * -(P.g * P.Ω) = -(P.G * P.g) * P.Ω := by noncomm_ring
    _ = -P.Ω := by rw [P.Gg, neg_one_mul]

theorem K_mul_Ω_mul_K_transpose : P.K * P.Ω * P.K.transpose = -P.Ω := by
  rw [P.K_mul_Ω, P.G_mul_K_transpose]

theorem K_mul_G_mul_K_transpose : P.K * P.G * P.K.transpose = -P.G := by
  rw [P.K_mul_G, P.Ω_mul_K_transpose]

theorem K_transpose_mul_g : P.K.transpose * P.g = -P.ω := by
  rw [P.K_transpose_eq_neg_ωG]
  calc -(P.ω * P.G) * P.g = -P.ω * (P.G * P.g) := by noncomm_ring
    _ = -P.ω := by rw [P.Gg, mul_one]

theorem g_mul_K : P.g * P.K = P.ω := by
  rw [P.K_eq_Gω, ← Matrix.mul_assoc, P.gG, one_mul]

/-- Genuine Para-Kähler anti-isometry: `Kᵀ g + g K = 0`, `Kᵀ g K = -g`,
and on vectors `ℝⁿ`, `g(K x, y) + g(x, K y) = 0` and `g(K x, K y) = -g(x, y)`. -/
theorem anti_isometry :
    P.K.transpose * P.g + P.g * P.K = 0 ∧
    P.K.transpose * P.g * P.K = -P.g ∧
    (∀ x y : Fin n → ℝ,
      dotProduct (Matrix.mulVec P.K x) (Matrix.mulVec P.g y) +
        dotProduct x (Matrix.mulVec P.g (Matrix.mulVec P.K y)) = 0) ∧
    (∀ x y : Fin n → ℝ,
      dotProduct (Matrix.mulVec P.K x) (Matrix.mulVec P.g (Matrix.mulVec P.K y)) =
        -dotProduct x (Matrix.mulVec P.g y)) := by
  have h1 : P.K.transpose * P.g + P.g * P.K = 0 := by
    rw [P.K_transpose_mul_g, P.g_mul_K, neg_add_cancel]
  have h2 : P.K.transpose * P.g * P.K = -P.g := by
    have hKt : P.K.transpose * P.g = -(P.g * P.K) := eq_neg_of_add_eq_zero_left h1
    rw [hKt, neg_mul, Matrix.mul_assoc, P.K_sq, mul_one]
  refine ⟨h1, h2, ?_, ?_⟩
  · intro x y
    have hleft : dotProduct (Matrix.mulVec P.K x) (Matrix.mulVec P.g y) =
        dotProduct x (Matrix.mulVec (P.K.transpose * P.g) y) := by
      have hKmul : Matrix.mulVec P.K x = Matrix.vecMul x P.K.transpose := by
        simpa [Matrix.transpose_transpose] using Matrix.mulVec_transpose P.K.transpose x
      rw [Matrix.dotProduct_mulVec, hKmul, Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec]
    have hright : dotProduct x (Matrix.mulVec P.g (Matrix.mulVec P.K y)) =
        dotProduct x (Matrix.mulVec (P.g * P.K) y) := by
      rw [Matrix.mulVec_mulVec]
    rw [hleft, hright, ← dotProduct_add, ← Matrix.add_mulVec, h1, Matrix.zero_mulVec, dotProduct_zero]
  · intro x y
    have hstep : dotProduct (Matrix.mulVec P.K x) (Matrix.mulVec P.g (Matrix.mulVec P.K y)) =
        dotProduct x (Matrix.mulVec (P.K.transpose * P.g * P.K) y) := by
      have hKmul : Matrix.mulVec P.K x = Matrix.vecMul x P.K.transpose := by
        simpa [Matrix.transpose_transpose] using Matrix.mulVec_transpose P.K.transpose x
      rw [Matrix.dotProduct_mulVec, hKmul, Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec,
        Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hstep, h2, Matrix.neg_mulVec, dotProduct_neg]

def projPlus : Matrix (Fin n) (Fin n) ℝ := (1 / 2 : ℝ) • (1 + P.K)

def projMinus : Matrix (Fin n) (Fin n) ℝ := (1 / 2 : ℝ) • (1 - P.K)

theorem projPlus_add_projMinus : P.projPlus + P.projMinus = 1 := by
  unfold projPlus projMinus
  rw [← smul_add]
  have h : (1 + P.K) + (1 - P.K) = (2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [two_smul]; abel
  rw [h, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]

theorem projPlus_sq : P.projPlus * P.projPlus = P.projPlus := by
  unfold projPlus
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have h : (1 + P.K) * (1 + P.K) = (2 : ℝ) • (1 + P.K) := by
    calc (1 + P.K) * (1 + P.K) = 1 + P.K + P.K + P.K * P.K := by noncomm_ring
      _ = 1 + P.K + P.K + 1 := by rw [P.K_sq]
      _ = (2 : ℝ) • (1 + P.K) := by rw [two_smul]; abel
  rw [h, smul_smul, show (1 / 2 : ℝ) * (1 / 2 : ℝ) * 2 = 1 / 2 by norm_num]

theorem projMinus_sq : P.projMinus * P.projMinus = P.projMinus := by
  unfold projMinus
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have h : (1 - P.K) * (1 - P.K) = (2 : ℝ) • (1 - P.K) := by
    calc (1 - P.K) * (1 - P.K) = 1 - P.K - P.K + P.K * P.K := by noncomm_ring
      _ = 1 - P.K - P.K + 1 := by rw [P.K_sq]
      _ = (2 : ℝ) • (1 - P.K) := by rw [two_smul]; abel
  rw [h, smul_smul, show (1 / 2 : ℝ) * (1 / 2 : ℝ) * 2 = 1 / 2 by norm_num]

theorem projPlus_mul_projMinus : P.projPlus * P.projMinus = 0 := by
  unfold projPlus projMinus
  rw [Matrix.smul_mul, Matrix.mul_smul]
  have h : (1 + P.K) * (1 - P.K) = 0 := by
    calc (1 + P.K) * (1 - P.K) = 1 - P.K * P.K := by noncomm_ring
      _ = 1 - 1 := by rw [P.K_sq]
      _ = 0 := sub_self _
  rw [h, smul_zero, smul_zero]

theorem projMinus_mul_projPlus : P.projMinus * P.projPlus = 0 := by
  unfold projPlus projMinus
  rw [Matrix.smul_mul, Matrix.mul_smul]
  have h : (1 - P.K) * (1 + P.K) = 0 := by
    calc (1 - P.K) * (1 + P.K) = 1 - P.K * P.K := by noncomm_ring
      _ = 1 - 1 := by rw [P.K_sq]
      _ = 0 := sub_self _
  rw [h, smul_zero, smul_zero]

theorem biLagrangian_isotropic_plus :
    P.projPlus * P.Ω * P.projPlus.transpose = 0 ∧
    P.projPlus * P.G * P.projPlus.transpose = 0 := by
  unfold projPlus
  constructor
  · rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.transpose_add, Matrix.transpose_one]
    have h0 : (1 + P.K) * P.Ω * (1 + P.K.transpose) = 0 := by
      calc (1 + P.K) * P.Ω * (1 + P.K.transpose)
          = P.Ω + P.K * P.Ω + P.Ω * P.K.transpose + P.K * P.Ω * P.K.transpose := by noncomm_ring
        _ = P.Ω + P.G + (-P.G) + (-P.Ω) := by
              rw [P.K_mul_Ω_mul_K_transpose, P.K_mul_Ω, P.Ω_mul_K_transpose]
        _ = 0 := by abel
    rw [h0, smul_zero, smul_zero]
  · rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.transpose_add, Matrix.transpose_one]
    have h0 : (1 + P.K) * P.G * (1 + P.K.transpose) = 0 := by
      calc (1 + P.K) * P.G * (1 + P.K.transpose)
          = P.G + P.K * P.G + P.G * P.K.transpose + P.K * P.G * P.K.transpose := by noncomm_ring
        _ = P.G + P.Ω + (-P.Ω) + (-P.G) := by
              rw [P.K_mul_G_mul_K_transpose, P.K_mul_G, P.G_mul_K_transpose]
        _ = 0 := by abel
    rw [h0, smul_zero, smul_zero]

theorem biLagrangian_isotropic_minus :
    P.projMinus * P.Ω * P.projMinus.transpose = 0 ∧
    P.projMinus * P.G * P.projMinus.transpose = 0 := by
  unfold projMinus
  constructor
  · rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.transpose_sub, Matrix.transpose_one]
    have h0 : (1 - P.K) * P.Ω * (1 - P.K.transpose) = 0 := by
      calc (1 - P.K) * P.Ω * (1 - P.K.transpose)
          = P.Ω - P.K * P.Ω - P.Ω * P.K.transpose + P.K * P.Ω * P.K.transpose := by noncomm_ring
        _ = P.Ω - P.G - (-P.G) + (-P.Ω) := by
              rw [P.K_mul_Ω_mul_K_transpose, P.K_mul_Ω, P.Ω_mul_K_transpose]
        _ = 0 := by abel
    rw [h0, smul_zero, smul_zero]
  · rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.transpose_sub, Matrix.transpose_one]
    have h0 : (1 - P.K) * P.G * (1 - P.K.transpose) = 0 := by
      calc (1 - P.K) * P.G * (1 - P.K.transpose)
          = P.G - P.K * P.G - P.G * P.K.transpose + P.K * P.G * P.K.transpose := by noncomm_ring
        _ = P.G - P.Ω - (-P.Ω) + (-P.G) := by
              rw [P.K_mul_G_mul_K_transpose, P.K_mul_G, P.G_mul_K_transpose]
        _ = 0 := by abel
    rw [h0, smul_zero, smul_zero]

def cartanInvolution (X : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  P.K * X * P.K

theorem cartanInvolution_involutive (X : Matrix (Fin n) (Fin n) ℝ) :
    P.cartanInvolution (P.cartanInvolution X) = X := by
  unfold cartanInvolution
  calc P.K * (P.K * X * P.K) * P.K = (P.K * P.K) * X * (P.K * P.K) := by noncomm_ring
    _ = X := by rw [P.K_sq, one_mul, mul_one]

def cartanK (X : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 / 2 : ℝ) • (X + P.cartanInvolution X)

def cartanP (X : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 / 2 : ℝ) • (X - P.cartanInvolution X)

theorem cartan_split_and_killing_orth (X : Matrix (Fin n) (Fin n) ℝ) :
    P.cartanK X + P.cartanP X = X ∧
    P.cartanK X * P.K = P.K * P.cartanK X ∧
    P.cartanP X * P.K + P.K * P.cartanP X = 0 ∧
    Matrix.trace (P.cartanP X * P.cartanK X) = 0 := by
  have hsum : P.cartanK X + P.cartanP X = X := by
    unfold cartanK cartanP
    rw [← smul_add]
    have : (X + P.cartanInvolution X) + (X - P.cartanInvolution X) = (2 : ℝ) • X := by
      rw [show (2 : ℝ) = 1 + 1 by ring, add_smul, one_smul]; abel
    rw [this, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by ring, one_smul]
  have hcomm : P.cartanK X * P.K = P.K * P.cartanK X := by
    unfold cartanK cartanInvolution
    rw [Matrix.smul_mul, Matrix.mul_smul]
    congr 1
    calc (X + P.K * X * P.K) * P.K = X * P.K + P.K * X * (P.K * P.K) := by noncomm_ring
      _ = X * P.K + P.K * X := by rw [P.K_sq, mul_one]
      _ = (P.K * P.K) * X * P.K + P.K * X := by rw [P.K_sq, one_mul]
      _ = P.K * (X + P.K * X * P.K) := by noncomm_ring
  have hanti : P.cartanP X * P.K + P.K * P.cartanP X = 0 := by
    unfold cartanP cartanInvolution
    rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_add]
    have hz : (X - P.K * X * P.K) * P.K + P.K * (X - P.K * X * P.K) = 0 := by
      calc (X - P.K * X * P.K) * P.K + P.K * (X - P.K * X * P.K)
          = X * P.K - P.K * X * (P.K * P.K) + P.K * X - (P.K * P.K) * X * P.K := by noncomm_ring
        _ = 0 := by rw [P.K_sq]; noncomm_ring
    rw [hz, smul_zero]
  have horth : Matrix.trace (P.cartanP X * P.cartanK X) = 0 := by
    have htr : Matrix.trace (P.cartanP X * P.cartanK X) =
        -Matrix.trace (P.cartanP X * P.cartanK X) := by
      calc Matrix.trace (P.cartanP X * P.cartanK X)
          = Matrix.trace ((P.cartanP X * P.cartanK X * P.K) * P.K) := by
              rw [Matrix.mul_assoc, P.K_sq, mul_one]
        _ = Matrix.trace ((P.K * P.cartanP X) * (P.cartanK X * P.K)) := by
              rw [Matrix.trace_mul_comm]; congr 1; noncomm_ring
        _ = Matrix.trace ((-(P.cartanP X * P.K)) * (P.K * P.cartanK X)) := by
              rw [eq_neg_of_add_eq_zero_right hanti, hcomm]
        _ = -Matrix.trace (P.cartanP X * (P.K * P.K) * P.cartanK X) := by
              rw [neg_mul, Matrix.trace_neg]; congr 2; noncomm_ring
        _ = -Matrix.trace (P.cartanP X * P.cartanK X) := by rw [P.K_sq, mul_one]
    linarith
  exact ⟨hsum, hcomm, hanti, horth⟩

end ParaKahlerTriple

/-- Top-level Para-Kähler anti-isometry theorem (`Kᵀ g + g K = 0` and `Kᵀ g K = -g`,
together with vector bilinear identities `g(Kx, y) + g(x, Ky) = 0` and `g(Kx, Ky) = -g(x, y)`). -/
theorem parakahler_anti_isometry (P : ParaKahlerTriple n) :
    P.K.transpose * P.g + P.g * P.K = 0 ∧
    P.K.transpose * P.g * P.K = -P.g ∧
    (∀ x y : Fin n → ℝ,
      dotProduct (Matrix.mulVec P.K x) (Matrix.mulVec P.g y) +
        dotProduct x (Matrix.mulVec P.g (Matrix.mulVec P.K y)) = 0) ∧
    (∀ x y : Fin n → ℝ,
      dotProduct (Matrix.mulVec P.K x) (Matrix.mulVec P.g (Matrix.mulVec P.K y)) =
        -dotProduct x (Matrix.mulVec P.g y)) :=
  P.anti_isometry

end ParaKahlerMatrixTriple

-- ============================================================================
-- Section 2: Cartan Decomposition by Involution & Unified ε = ±1 Framework
-- ============================================================================

section CartanDecomposition

variable {A : Type*} [Ring A] [Algebra ℝ A]

/-- An algebraic Cartan involution: an `ℝ`-algebra automorphism `θ` of `A` squaring to the identity. -/
structure CartanInvolution (A : Type*) [Ring A] [Algebra ℝ A] where
  θ : A →ₐ[ℝ] A
  involutive : ∀ x, θ (θ x) = x

/-- Constructive `CartanInvolution` witness (`id` on `ℝ`, Gate 2.5). -/
def cartanInvolutionIdWitness : CartanInvolution ℝ where
  θ := AlgHom.id ℝ ℝ
  involutive _ := rfl

instance : Inhabited (CartanInvolution ℝ) := ⟨cartanInvolutionIdWitness⟩

namespace CartanInvolution

variable (C : CartanInvolution A)

/-- Even subspace projection (compact / maximal subgroup sector `k`): `θ(X) = X`. -/
def projK (X : A) : A := (1 / 2 : ℝ) • (X + C.θ X)

/-- Odd subspace projection (noncompact / symmetric space sector `p`): `θ(X) = -X`. -/
def projP (X : A) : A := (1 / 2 : ℝ) • (X - C.θ X)

theorem projK_add_projP (X : A) : C.projK X + C.projP X = X := by
  unfold projK projP
  rw [← smul_add]
  have h : (X + C.θ X) + (X - C.θ X) = (2 : ℝ) • X := by
    rw [two_smul]; abel
  rw [h, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]

theorem projK_is_even (X : A) : C.θ (C.projK X) = C.projK X := by
  unfold projK
  rw [map_smul, map_add, C.involutive, add_comm]

theorem projP_is_odd (X : A) : C.θ (C.projP X) = - C.projP X := by
  unfold projP
  rw [map_smul, map_sub, C.involutive, ← smul_neg, neg_sub]

theorem projK_idem (X : A) : C.projK (C.projK X) = C.projK X := by
  calc C.projK (C.projK X)
      = (1 / 2 : ℝ) • (C.projK X + C.θ (C.projK X)) := rfl
    _ = (1 / 2 : ℝ) • (C.projK X + C.projK X) := by rw [C.projK_is_even]
    _ = (1 / 2 : ℝ) • ((2 : ℝ) • C.projK X) := by rw [two_smul]
    _ = C.projK X := by rw [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]

theorem projP_idem (X : A) : C.projP (C.projP X) = C.projP X := by
  calc C.projP (C.projP X)
      = (1 / 2 : ℝ) • (C.projP X - C.θ (C.projP X)) := rfl
    _ = (1 / 2 : ℝ) • (C.projP X + C.projP X) := by rw [C.projP_is_odd, sub_neg_eq_add]
    _ = (1 / 2 : ℝ) • ((2 : ℝ) • C.projP X) := by rw [two_smul]
    _ = C.projP X := by rw [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]

theorem projK_projP (X : A) : C.projK (C.projP X) = 0 := by
  unfold projK
  rw [C.projP_is_odd, add_neg_cancel, smul_zero]

theorem projP_projK (X : A) : C.projP (C.projK X) = 0 := by
  unfold projP
  rw [C.projK_is_even, sub_self, smul_zero]

/-- Lie bracket: `[X, Y] := X Y - Y X`. -/
def bracket (X Y : A) : A := X * Y - Y * X

lemma theta_bracket (X Y : A) : C.θ (bracket X Y) = bracket (C.θ X) (C.θ Y) := by
  unfold bracket
  simp only [map_sub, map_mul]

/-- **Cartan Commutation Law 1:** `[k, k] ⊆ k`. -/
theorem cartan_bracket_kk {X Y : A}
    (hX : C.θ X = X) (hY : C.θ Y = Y) :
    C.θ (bracket X Y) = bracket X Y := by
  rw [theta_bracket, hX, hY]

/-- **Cartan Commutation Law 2:** `[k, p] ⊆ p`. -/
theorem cartan_bracket_kp {X Y : A}
    (hX : C.θ X = X) (hY : C.θ Y = -Y) :
    C.θ (bracket X Y) = - bracket X Y := by
  rw [theta_bracket, hX, hY]
  unfold bracket
  calc X * (-Y) - (-Y) * X
      = -(X * Y) - (-(Y * X)) := by rw [mul_neg, neg_mul]
    _ = -(X * Y - Y * X) := by abel

/-- **Cartan Commutation Law 3:** `[p, p] ⊆ k`. -/
theorem cartan_bracket_pp {X Y : A}
    (hX : C.θ X = -X) (hY : C.θ Y = -Y) :
    C.θ (bracket X Y) = bracket X Y := by
  rw [theta_bracket, hX, hY]
  unfold bracket
  calc (-X) * (-Y) - (-Y) * (-X)
      = X * Y - Y * X := by
        have h1 : (-X) * (-Y) = X * Y := neg_mul_neg X Y
        have h2 : (-Y) * (-X) = Y * X := neg_mul_neg Y X
        rw [h1, h2]

end CartanInvolution

/-- Unified `ε = ±1` Cartan involution generator `(I₀, ε)` satisfying `ε² = 1` and `I₀² = ε • 1`.
- `ε = +1`: paracomplex structure `K² = 1` with `θ(X) = K * X * K` (`ParaKahlerTriple`).
- `ε = -1`: complex structure `J² = -1` with `θ(X) = -J * X * J` (`KahlerTriple`). -/
structure UnifiedCartanStructure (A : Type*) [Ring A] [Algebra ℝ A] where
  I₀ : A
  ε : ℝ
  ε_sq : ε * ε = 1
  I₀_sq : I₀ * I₀ = ε • (1 : A)

namespace UnifiedCartanStructure

variable (U : UnifiedCartanStructure A)

/-- Unified Cartan involution `θ(X) = ε • (I₀ * X * I₀)`. -/
def theta (X : A) : A := U.ε • (U.I₀ * X * U.I₀)

theorem theta_one : U.theta 1 = 1 := by
  unfold theta
  rw [mul_one, U.I₀_sq, smul_smul, U.ε_sq, one_smul]

theorem theta_mul (X Y : A) : U.theta (X * Y) = U.theta X * U.theta Y := by
  unfold theta
  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
  have hmid : (U.I₀ * X * U.I₀) * (U.I₀ * Y * U.I₀) = U.ε • (U.I₀ * (X * Y) * U.I₀) := by
    calc (U.I₀ * X * U.I₀) * (U.I₀ * Y * U.I₀)
        = U.I₀ * X * (U.I₀ * U.I₀) * Y * U.I₀ := by noncomm_ring
      _ = U.I₀ * X * (U.ε • (1 : A)) * Y * U.I₀ := by rw [U.I₀_sq]
      _ = U.ε • (U.I₀ * (X * Y) * U.I₀) := by
            simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one, mul_assoc]
  rw [hmid, smul_smul, show U.ε * U.ε * U.ε = U.ε by
    calc U.ε * U.ε * U.ε = (U.ε * U.ε) * U.ε := rfl
      _ = 1 * U.ε := by rw [U.ε_sq]
      _ = U.ε := one_mul U.ε]

theorem theta_involutive (X : A) : U.theta (U.theta X) = X := by
  unfold theta
  rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul, U.ε_sq, one_smul]
  calc U.I₀ * (U.I₀ * X * U.I₀) * U.I₀
      = (U.I₀ * U.I₀) * X * (U.I₀ * U.I₀) := by noncomm_ring
    _ = (U.ε • (1 : A)) * X * (U.ε • (1 : A)) := by rw [U.I₀_sq]
    _ = (U.ε * U.ε) • X := by
          simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, one_mul, mul_one, smul_smul]
    _ = X := by rw [U.ε_sq, one_smul]

/-- Underlying `CartanInvolution A` for any `UnifiedCartanStructure A`. -/
def toCartanInvolution : CartanInvolution A where
  θ :=
    { toFun := U.theta
      map_one' := U.theta_one
      map_mul' := U.theta_mul
      map_zero' := by unfold theta; simp
      map_add' := fun X Y => by unfold theta; rw [mul_add, add_mul, smul_add]
      commutes' := fun r => by
        unfold theta
        rw [← Algebra.commutes r U.I₀, mul_assoc, U.I₀_sq, Algebra.mul_smul_comm, mul_one,
          smul_smul, U.ε_sq, one_smul] }
  involutive := U.theta_involutive

@[simp] theorem toCartanInvolution_apply (X : A) :
    U.toCartanInvolution.θ X = U.theta X := rfl

def cartanK (X : A) : A := (1 / 2 : ℝ) • (X + U.theta X)
def cartanP (X : A) : A := (1 / 2 : ℝ) • (X - U.theta X)

theorem cartanK_eq_projK (X : A) : U.cartanK X = U.toCartanInvolution.projK X := rfl
theorem cartanP_eq_projP (X : A) : U.cartanP X = U.toCartanInvolution.projP X := rfl

theorem cartan_split_and_orth (X : A) :
    U.cartanK X + U.cartanP X = X ∧
    U.cartanK X * U.I₀ = U.I₀ * U.cartanK X ∧
    U.cartanP X * U.I₀ + U.I₀ * U.cartanP X = 0 := by
  have hsum : U.cartanK X + U.cartanP X = X := U.toCartanInvolution.projK_add_projP X
  have hthetaI : U.theta X * U.I₀ = U.I₀ * X := by
    unfold theta
    rw [Algebra.smul_mul_assoc, mul_assoc (U.I₀ * X) U.I₀ U.I₀, U.I₀_sq, Algebra.mul_smul_comm,
      mul_one, smul_smul, U.ε_sq, one_smul]
  have hItheta : U.I₀ * U.theta X = X * U.I₀ := by
    unfold theta
    rw [Algebra.mul_smul_comm, ← mul_assoc U.I₀ (U.I₀ * X) U.I₀, ← mul_assoc U.I₀ U.I₀ X,
      U.I₀_sq, Algebra.smul_mul_assoc, one_mul, Algebra.smul_mul_assoc, smul_smul, U.ε_sq,
      one_smul]
  have hcomm : U.cartanK X * U.I₀ = U.I₀ * U.cartanK X := by
    unfold cartanK
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, add_mul, mul_add, hthetaI, hItheta,
      add_comm]
  have hanti : U.cartanP X * U.I₀ + U.I₀ * U.cartanP X = 0 := by
    unfold cartanP
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ← smul_add, sub_mul, mul_sub,
      hthetaI, hItheta]
    have hz : (X * U.I₀ - U.I₀ * X) + (U.I₀ * X - X * U.I₀) = 0 := by abel
    rw [hz, smul_zero]
  exact ⟨hsum, hcomm, hanti⟩

end UnifiedCartanStructure

/-- Every matrix `ParaKahlerTriple n` instantiates the unified Cartan involution with
`ε = +1` and `I₀ = P.K`. -/
def ParaKahlerTriple.toUnifiedCartan {n : ℕ} (P : ParaKahlerTriple n) :
    UnifiedCartanStructure (Matrix (Fin n) (Fin n) ℝ) where
  I₀ := P.K
  ε := 1
  ε_sq := one_mul 1
  I₀_sq := by rw [one_smul]; exact P.K_sq

theorem ParaKahlerTriple.toUnifiedCartan_eq {n : ℕ} (P : ParaKahlerTriple n)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    P.toUnifiedCartan.theta X = P.cartanInvolution X ∧
    P.toUnifiedCartan.cartanK X = P.cartanK X ∧
    P.toUnifiedCartan.cartanP X = P.cartanP X := by
  have hth : P.toUnifiedCartan.theta X = P.cartanInvolution X := by
    unfold UnifiedCartanStructure.theta ParaKahlerTriple.toUnifiedCartan
      ParaKahlerTriple.cartanInvolution
    rw [one_smul]
  refine ⟨hth, ?_, ?_⟩
  · unfold UnifiedCartanStructure.cartanK ParaKahlerTriple.cartanK
    rw [hth]
  · unfold UnifiedCartanStructure.cartanP ParaKahlerTriple.cartanP
    rw [hth]

/-- Constructive `ε = +1` `UnifiedCartanStructure` witness from `paraKahlerTriple2Witness`. -/
def unifiedCartanPlus2Witness : UnifiedCartanStructure (Matrix (Fin 2) (Fin 2) ℝ) :=
  paraKahlerTriple2Witness.toUnifiedCartan

/-- Constructive `ε = -1` `UnifiedCartanStructure` witness from `J = !![0, 1; -1, 0]`. -/
def unifiedCartanMinus2Witness : UnifiedCartanStructure (Matrix (Fin 2) (Fin 2) ℝ) where
  I₀ := !![0, 1; -1, 0]
  ε := -1
  ε_sq := by norm_num
  I₀_sq := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]

instance : Inhabited (UnifiedCartanStructure (Matrix (Fin 2) (Fin 2) ℝ)) :=
  ⟨unifiedCartanPlus2Witness⟩

end CartanDecomposition

-- ============================================================================
-- Section 3: Killing Operator Fields & Noether Current Conservation
-- ============================================================================

section KillingNoether

variable {A : Type*} [Ring A]
variable {R : Type*} [AddCommGroup R]

/-- Lie bracket on the operator algebra. -/
def lie (X Y : A) : A := X * Y - Y * X

/-- **Killing Vector Field Theorem:**
Under any cyclic trace functional `τ`, every inner derivation operator `ad_X`
satisfies the exact Killing condition: `τ(Y [X, Z] + Z [X, Y]) = 0`. -/
theorem killing_operator_preserves_metric
    (τ : A →+ R) (hcyc : ∀ a b, τ (a * b) = τ (b * a))
    (X Y Z : A) :
    τ (Y * lie X Z + Z * lie X Y) = 0 := by
  unfold lie
  have hexp : Y * (X * Z - Z * X) + Z * (X * Y - Y * X) =
      (Y * X * Z - Y * Z * X) + (Z * X * Y - Z * Y * X) := by noncomm_ring
  rw [hexp, map_add, map_sub, map_sub]
  have t1 : τ (Y * X * Z) = τ (Z * Y * X) := by
    calc τ (Y * X * Z) = τ ((Y * X) * Z) := by noncomm_ring
      _ = τ (Z * (Y * X)) := hcyc (Y * X) Z
      _ = τ (Z * Y * X) := by noncomm_ring
  have t2 : τ (Y * Z * X) = τ (Z * X * Y) := by
    calc τ (Y * Z * X) = τ ((Y * Z) * X) := by noncomm_ring
      _ = τ (X * (Y * Z)) := hcyc (Y * Z) X
      _ = τ ((X * Y) * Z) := by noncomm_ring
      _ = τ (Z * (X * Y)) := hcyc (X * Y) Z
      _ = τ (Z * X * Y) := by noncomm_ring
  rw [t1, t2]
  abel

/-- Noether charge operator: `Q_X(ρ) := τ(ρ X)`. -/
def noetherCharge (τ : A →+ R) (ρ X : A) : R :=
  τ (ρ * X)

/-- **Noether Charge Conservation Theorem:**
Under the Hamiltonian flow `dρ/dt = [H, ρ]`, the Noether charge of any symmetry
operator `X` commuting with `H` (`[H, X] = 0`) is strictly conserved: `τ([H, ρ] * X) = 0`. -/
theorem noether_charge_conservation
    (τ : A →+ R) (hcyc : ∀ a b, τ (a * b) = τ (b * a))
    (H ρ X : A) (h_symm : H * X - X * H = 0) :
    τ (lie H ρ * X) = 0 := by
  unfold lie
  have h_comm : H * X = X * H := sub_eq_zero.mp h_symm
  calc τ ((H * ρ - ρ * H) * X)
      = τ (H * ρ * X - ρ * H * X) := by noncomm_ring
    _ = τ (H * ρ * X) - τ (ρ * H * X) := map_sub τ _ _
    _ = τ (ρ * X * H) - τ (ρ * (H * X)) := by
        rw [mul_assoc H ρ X, hcyc H (ρ * X), ← mul_assoc, mul_assoc ρ H X]
    _ = τ (ρ * (X * H)) - τ (ρ * (X * H)) := by
        rw [h_comm, mul_assoc]
    _ = 0 := sub_self _

/-- Any inner derivation `[X, S]` generated against an involution `S² = 1`
is tangent to the involution manifold (`S * [X, S] + [X, S] * S = 0`) and lies
in the odd Cartan eigenspace (`S * [X, S] * S = -[X, S]`). -/
theorem killing_field_tangent_of_sq_one
    (S X : A) (hS : S * S = 1) :
    let dS := lie X S
    S * dS + dS * S = 0 ∧ S * dS * S = -dS := by
  intro dS
  dsimp only [dS]
  unfold lie
  constructor
  · calc S * (X * S - S * X) + (X * S - S * X) * S
        = S * X * S - (S * S) * X + X * (S * S) - S * X * S := by noncomm_ring
      _ = S * X * S - X + X - S * X * S := by rw [hS, one_mul, mul_one]
      _ = 0 := by abel
  · calc S * (X * S - S * X) * S
        = S * X * (S * S) - (S * S) * X * S := by noncomm_ring
      _ = S * X - X * S := by rw [hS, mul_one, one_mul]
      _ = -(X * S - S * X) := by abel

/-- **Noether Charge Derivative Identity:**
Under the Heisenberg/von Neumann flow `dρ/dt = [H, ρ]` in a normed `ℝ`-algebra with
continuous cyclic trace `τ : A →L[ℝ] ℝ`, the time derivative of `Q_X(ρ(t)) = τ(ρ(t) * X)`
equals `τ(ρ(t) * [X, H])`. -/
theorem noether_charge_trace_deriv
    {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    (τ : B →L[ℝ] ℝ) (hcyc : ∀ a b : B, τ (a * b) = τ (b * a))
    (ρ : ℝ → B) (H X : B) (t : ℝ)
    (h_heis : HasDerivAt ρ (lie H (ρ t)) t) :
    HasDerivAt (fun s => noetherCharge τ.toAddMonoidHom (ρ s) X)
      (τ (ρ t * lie X H)) t := by
  have hmul : HasDerivAt (fun s => ρ s * X) (lie H (ρ t) * X) t :=
    h_heis.mul_const X
  have hcomp : HasDerivAt (fun s => τ (ρ s * X)) (τ (lie H (ρ t) * X)) t :=
    HasFDerivAt.comp_hasDerivAt t τ.hasFDerivAt hmul
  have heq : τ (lie H (ρ t) * X) = τ (ρ t * lie X H) := by
    unfold lie
    rw [sub_mul, mul_sub, map_sub, map_sub]
    have h1 : τ (H * ρ t * X) = τ (ρ t * (X * H)) := by
      rw [mul_assoc H (ρ t) X, hcyc H (ρ t * X), mul_assoc]
    have h2 : τ (ρ t * H * X) = τ (ρ t * (H * X)) := by
      rw [mul_assoc]
    rw [h1, h2]
  exact heq ▸ hcomp

/-- **Noether Charge Conservation (Differential Form):**
When `[H, X] = 0`, `d/dt Q_X(ρ(t)) = 0` under `dρ/dt = [H, ρ]`. -/
theorem noether_charge_conserved_of_comm
    {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    (τ : B →L[ℝ] ℝ) (hcyc : ∀ a b : B, τ (a * b) = τ (b * a))
    (ρ : ℝ → B) (H X : B) (t : ℝ)
    (h_heis : HasDerivAt ρ (lie H (ρ t)) t)
    (h_comm : H * X - X * H = 0) :
    HasDerivAt (fun s => noetherCharge τ.toAddMonoidHom (ρ s) X) 0 t := by
  have hderiv := noether_charge_trace_deriv τ hcyc ρ H X t h_heis
  have hzero : τ (ρ t * lie X H) = 0 := by
    have hHX : X * H - H * X = 0 := by
      calc X * H - H * X = -(H * X - X * H) := by abel
        _ = 0 := by rw [h_comm, neg_zero]
    unfold lie
    rw [hHX, mul_zero, map_zero]
  exact hzero ▸ hderiv

end KillingNoether

section MetricDistinction

/-- Cyclic trace pairing `τ_cyc(X, Y) := Matrix.trace (X * Y)` on `n × n` real matrices. -/
def cyclicTraceBilin (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ℝ where
  toFun X :=
    { toFun := fun Y => Matrix.trace (X * Y)
      map_add' := fun Y₁ Y₂ => by rw [mul_add, Matrix.trace_add]
      map_smul' := fun r Y => by
        simp only [RingHom.id_apply, Algebra.mul_smul_comm, Matrix.trace_smul, smul_eq_mul] }
  map_add' X₁ X₂ := by ext Y; simp [add_mul, Matrix.trace_add]
  map_smul' r X := by ext Y; simp [Matrix.trace_smul, smul_eq_mul]

/-- Euclidean / Hilbert–Schmidt pairing `B_HS(X, Y) := Matrix.trace (Xᵀ * Y)` on `n × n` real matrices. -/
def hilbertSchmidtBilin (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ℝ where
  toFun X :=
    { toFun := fun Y => Matrix.trace (X.transpose * Y)
      map_add' := fun Y₁ Y₂ => by rw [mul_add, Matrix.trace_add]
      map_smul' := fun r Y => by
        simp only [RingHom.id_apply, Algebra.mul_smul_comm, Matrix.trace_smul, smul_eq_mul] }
  map_add' X₁ X₂ := by ext Y; simp [Matrix.transpose_add, add_mul, Matrix.trace_add]
  map_smul' r X := by ext Y; simp [Matrix.transpose_smul, Matrix.trace_smul, smul_eq_mul]

/-- **Cyclic-Trace Metric Unconditional Killing Property:**
For EVERY `K : Matrix (Fin n) (Fin n) ℝ`, `ad_K(X) = K * X - X * K` is skew-symmetric
with respect to the cyclic trace pairing `τ(X * Y) = Tr(X * Y)`. -/
theorem cyclic_trace_ad_unconditionally_skew (n : ℕ)
    (K X Y : Matrix (Fin n) (Fin n) ℝ) :
    cyclicTraceBilin n (lie K X) Y + cyclicTraceBilin n X (lie K Y) = 0 := by
  change Matrix.trace ((K * X - X * K) * Y) + Matrix.trace (X * (K * Y - Y * K)) = 0
  have hcyc : Matrix.trace (K * (X * Y)) = Matrix.trace ((X * Y) * K) :=
    Matrix.trace_mul_comm K (X * Y)
  rw [sub_mul, mul_sub, Matrix.trace_sub, Matrix.trace_sub]
  simp only [mul_assoc]
  rw [hcyc]
  simp only [mul_assoc]
  abel

/-- **Hilbert–Schmidt Metric Exact Killing Obstruction Formula:**
With respect to the Hilbert–Schmidt pairing `B_HS(X, Y) = Tr(Xᵀ * Y)`, `ad_K` satisfies
`B_HS(ad_K X, Y) + B_HS(X, ad_K Y) = Tr(Xᵀ * [Kᵀ + K, Y])`, which vanishes for all `X, Y`
if and only if `Kᵀ + K` is central — NOT unconditionally. -/
theorem hilbert_schmidt_ad_skew_formula (n : ℕ)
    (K X Y : Matrix (Fin n) (Fin n) ℝ) :
    hilbertSchmidtBilin n (lie K X) Y + hilbertSchmidtBilin n X (lie K Y) =
      Matrix.trace (X.transpose * ((K.transpose + K) * Y - Y * (K.transpose + K))) := by
  change Matrix.trace ((K * X - X * K).transpose * Y) + Matrix.trace (X.transpose * (K * Y - Y * K)) =
    Matrix.trace (X.transpose * ((K.transpose + K) * Y - Y * (K.transpose + K)))
  have h1 : Matrix.trace (K.transpose * (X.transpose * Y)) =
      Matrix.trace (X.transpose * (Y * K.transpose)) := by
    rw [Matrix.trace_mul_comm K.transpose (X.transpose * Y), mul_assoc]
  rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, sub_mul, Matrix.trace_sub,
    mul_sub, Matrix.trace_sub, mul_assoc X.transpose K.transpose Y,
    mul_assoc K.transpose X.transpose Y, h1]
  simp only [add_mul, mul_add, mul_sub, Matrix.trace_sub, Matrix.trace_add]
  ring

/-- **Explicit Metric-Separation Witness (`2×2`):**
For the symmetric paracomplex operator `K = paraKahlerTriple2Witness.K = !![1, 0; 0, -1]`,
`ad_K` is skew for `cyclicTraceBilin` on all `X, Y`, yet FAILS skew-symmetry for
`hilbertSchmidtBilin` at `X = Y = matE2`. -/
theorem hilbert_schmidt_ad_not_unconditionally_skew_witness :
    let K := paraKahlerTriple2Witness.K
    (∀ X Y, cyclicTraceBilin 2 (lie K X) Y + cyclicTraceBilin 2 X (lie K Y) = 0) ∧
    hilbertSchmidtBilin 2 (lie K matE2) matE2 + hilbertSchmidtBilin 2 matE2 (lie K matE2) ≠ 0 := by
  intro K
  refine ⟨fun X Y => cyclic_trace_ad_unconditionally_skew 2 K X Y, ?_⟩
  simp only [hilbertSchmidtBilin, LinearMap.coe_mk, AddHom.coe_mk, lie, K,
    paraKahlerTriple2Witness, matE2, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.sub_apply, Matrix.transpose_apply, Fin.sum_univ_two]
  norm_num

end MetricDistinction

-- ============================================================================
-- Section 4: Modular Surprisal Hamiltonian as an Invariant Killing Field
-- ============================================================================

section ModularSurprisal

variable {A : Type*} [Ring A]
variable {R : Type*} [AddCommGroup R]

/-- A density operator `ρ` and its modular surprisal Hamiltonian `H_mod = -log(ρ)`
satisfying the KMS centralizer condition `[H_mod, ρ] = 0`. -/
structure ModularState (A : Type*) [Ring A] where
  ρ : A
  H_mod : A
  kms_comm : H_mod * ρ - ρ * H_mod = 0

/-- Constructive `ModularState` witness on `ℝ` (Gate 2.5). -/
def modularStateRealWitness : ModularState ℝ where
  ρ := 1
  H_mod := 0
  kms_comm := by ring

namespace ModularState

variable (M : ModularState A)

theorem modular_flow_preserves_state :
    M.H_mod * M.ρ - M.ρ * M.H_mod = 0 := M.kms_comm

/-- The modular generator `H_mod` annihilates the state `ρ` under `lie`: `ad_{H_mod}(ρ) = 0`,
so every Noether observable `τ([H_mod, ρ] * X) = 0` is invariant along the modular flow. -/
theorem modular_killing_fixes_state (τ : A →+ R) (X : A) :
    lie M.H_mod M.ρ = 0 ∧ noetherCharge τ (lie M.H_mod M.ρ) X = 0 := by
  have h0 : lie M.H_mod M.ρ = 0 := M.kms_comm
  refine ⟨h0, ?_⟩
  unfold noetherCharge
  rw [h0, zero_mul, map_zero]

theorem modular_surprisal_conserved
    (τ : A →+ R) :
    τ ((M.H_mod * M.ρ - M.ρ * M.H_mod) * M.H_mod) = 0 := by
  rw [M.kms_comm, zero_mul, map_zero]

end ModularState

end ModularSurprisal

section CasimirConservation

variable {A : Type*} [Ring A]
variable {R : Type*} [AddCommGroup R]

/-- **Universal Casimir Conservation Theorem:**
Any central Casimir element `C` (`∀ H, C * H = H * C`) has vanishing Noether-charge variation
`τ([H, ρ] * C) = 0` under EVERY inner Killing derivation `ad_H`. -/
theorem casimir_conserved_under_all_killing
    (τ : A →+ R) (hcyc : ∀ a b, τ (a * b) = τ (b * a))
    (C : A) (hC : ∀ H : A, C * H = H * C) (H ρ : A) :
    τ (lie H ρ * C) = 0 :=
  noether_charge_conservation τ hcyc H ρ C (sub_eq_zero.mpr (hC H).symm)

end CasimirConservation

-- ============================================================================
-- Section 5: Cartan Subalgebra, Parity Involutions, and Quadratic Casimir
-- ============================================================================

section CartanParityCasimir

variable {A : Type*} [Ring A]

/-- A pair of commuting Cartan generators `(H₁, H₂)` spanning a rank-2 Cartan subalgebra. -/
structure CartanSubalgebra2 (A : Type*) [Ring A] where
  H1 : A
  H2 : A
  comm : H1 * H2 - H2 * H1 = 0

/-- Constructive `CartanSubalgebra2` witness on `Matrix (Fin 2) (Fin 2) ℝ`. -/
def cartanSubalgebra2MatrixWitness : CartanSubalgebra2 (Matrix (Fin 2) (Fin 2) ℝ) where
  H1 := !![1, 0; 0, 0]
  H2 := !![0, 0; 0, 1]
  comm := by ext i j; fin_cases i <;> fin_cases j <;> simp

/-- A parity involution `Z_P = 2P - 1` generated by an idempotent projector `P` (`P² = P`). -/
structure ParityCharge (A : Type*) [Ring A] where
  P : A
  idem : P * P = P

/-- Constructive `ParityCharge` witness on `Matrix (Fin 2) (Fin 2) ℝ`. -/
def parityChargeMatrix2Witness : ParityCharge (Matrix (Fin 2) (Fin 2) ℝ) where
  P := !![1, 0; 0, 0]
  idem := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

namespace ParityCharge

variable (PC : ParityCharge A)

def ZP : A := 2 * PC.P - 1

/-- Parity involution squares to the identity: `Z_P² = 1`. -/
theorem parity_involution_sq : PC.ZP * PC.ZP = 1 := by
  unfold ZP
  calc (2 * PC.P - 1) * (2 * PC.P - 1)
      = 4 * (PC.P * PC.P) - 4 * PC.P + 1 := by noncomm_ring
    _ = 4 * PC.P - 4 * PC.P + 1 := by rw [PC.idem]
    _ = 1 := by noncomm_ring

/-- Parity grading decomposes `A` into even and odd eigenspaces of `ad_{Z_P}`. -/
theorem parity_eigenspace_split (X : A) :
    let X_even := PC.P * X * PC.P + (1 - PC.P) * X * (1 - PC.P)
    let X_odd  := PC.P * X * (1 - PC.P) + (1 - PC.P) * X * PC.P
    PC.ZP * X_even = X_even * PC.ZP ∧
    PC.ZP * X_odd + X_odd * PC.ZP = 0 := by
  intro X_even X_odd
  have hP0 : PC.P * (1 - PC.P) = 0 := by
    calc PC.P * (1 - PC.P) = PC.P - PC.P * PC.P := by noncomm_ring
      _ = 0 := by rw [PC.idem, sub_self]
  have h0P : (1 - PC.P) * PC.P = 0 := by
    calc (1 - PC.P) * PC.P = PC.P - PC.P * PC.P := by noncomm_ring
      _ = 0 := by rw [PC.idem, sub_self]
  constructor
  · have hL : PC.ZP * X_even = PC.P * X * PC.P - (1 - PC.P) * X * (1 - PC.P) := by
      unfold ZP X_even
      calc (2 * PC.P - 1) * (PC.P * X * PC.P + (1 - PC.P) * X * (1 - PC.P))
          = 2 * (PC.P * PC.P * X * PC.P) + 2 * (PC.P * (1 - PC.P) * X * (1 - PC.P)) -
            (PC.P * X * PC.P + (1 - PC.P) * X * (1 - PC.P)) := by noncomm_ring
        _ = 2 * (PC.P * X * PC.P) + 0 - (PC.P * X * PC.P + (1 - PC.P) * X * (1 - PC.P)) := by
            rw [PC.idem, hP0]; simp
        _ = PC.P * X * PC.P - (1 - PC.P) * X * (1 - PC.P) := by noncomm_ring
    have hR : X_even * PC.ZP = PC.P * X * PC.P - (1 - PC.P) * X * (1 - PC.P) := by
      unfold ZP X_even
      calc (PC.P * X * PC.P + (1 - PC.P) * X * (1 - PC.P)) * (2 * PC.P - 1)
          = 2 * (PC.P * X * (PC.P * PC.P)) + 2 * ((1 - PC.P) * X * ((1 - PC.P) * PC.P)) -
            (PC.P * X * PC.P + (1 - PC.P) * X * (1 - PC.P)) := by noncomm_ring
        _ = 2 * (PC.P * X * PC.P) + 0 - (PC.P * X * PC.P + (1 - PC.P) * X * (1 - PC.P)) := by
            rw [PC.idem, h0P]; simp
        _ = PC.P * X * PC.P - (1 - PC.P) * X * (1 - PC.P) := by noncomm_ring
    exact hL.trans hR.symm
  · unfold ZP X_odd
    calc (2 * PC.P - 1) * (PC.P * X * (1 - PC.P) + (1 - PC.P) * X * PC.P) +
         (PC.P * X * (1 - PC.P) + (1 - PC.P) * X * PC.P) * (2 * PC.P - 1)
        = (2 * (PC.P * PC.P * X * (1 - PC.P)) + 2 * (PC.P * (1 - PC.P) * X * PC.P) -
           (PC.P * X * (1 - PC.P) + (1 - PC.P) * X * PC.P)) +
          (2 * (PC.P * X * ((1 - PC.P) * PC.P)) + 2 * ((1 - PC.P) * X * (PC.P * PC.P)) -
           (PC.P * X * (1 - PC.P) + (1 - PC.P) * X * PC.P)) := by noncomm_ring
      _ = (2 * (PC.P * X * (1 - PC.P)) + 0 -
           (PC.P * X * (1 - PC.P) + (1 - PC.P) * X * PC.P)) +
          (0 + 2 * ((1 - PC.P) * X * PC.P) -
           (PC.P * X * (1 - PC.P) + (1 - PC.P) * X * PC.P)) := by
          rw [PC.idem, hP0, h0P]
          simp only [zero_mul, mul_zero, add_zero, zero_add]
      _ = 0 := by noncomm_ring

end ParityCharge

/-- Quadratic Casimir operator for an `sl₂(ℝ)` triple `(H, E, F)`:
`C₂ = H² + 2(EF + FE)`. -/
structure Sl2Triple (A : Type*) [Ring A] where
  H : A
  E : A
  F : A
  comm_HE : H * E - E * H = 2 * E
  comm_HF : H * F - F * H = -(2 * F)
  comm_EF : E * F - F * E = H

/-- Constructive `Sl2Triple` witness on `Matrix (Fin 2) (Fin 2) ℝ`. -/
def sl2TripleMatrix2Witness : Sl2Triple (Matrix (Fin 2) (Fin 2) ℝ) where
  H := !![1, 0; 0, -1]
  E := !![0, 1; 0, 0]
  F := !![0, 0; 1, 0]
  comm_HE := by ext i j; fin_cases i <;> fin_cases j <;> simp [two_mul]
  comm_HF := by ext i j; fin_cases i <;> fin_cases j <;> simp [two_mul]; norm_num
  comm_EF := by ext i j; fin_cases i <;> fin_cases j <;> simp

namespace Sl2Triple

variable (S : Sl2Triple A)

def casimir2 : A :=
  S.H * S.H + 2 * (S.E * S.F + S.F * S.E)

/-- **Casimir Centrality Theorem:** `[C₂, E] = 0`. -/
theorem casimir_comm_E : S.casimir2 * S.E - S.E * S.casimir2 = 0 := by
  have h1 : S.H * S.H * S.E - S.E * (S.H * S.H) = 2 * (S.H * S.E + S.E * S.H) := by
    calc S.H * S.H * S.E - S.E * (S.H * S.H)
        = S.H * (S.H * S.E - S.E * S.H) + (S.H * S.E - S.E * S.H) * S.H := by noncomm_ring
      _ = S.H * (2 * S.E) + (2 * S.E) * S.H := by rw [S.comm_HE]
      _ = 2 * (S.H * S.E + S.E * S.H) := by noncomm_ring
  have hFE : S.F * S.E - S.E * S.F = -S.H := by
    calc S.F * S.E - S.E * S.F = -(S.E * S.F - S.F * S.E) := by abel
      _ = -S.H := by rw [S.comm_EF]
  have h2 : 2 * (S.E * S.F + S.F * S.E) * S.E - S.E * (2 * (S.E * S.F + S.F * S.E)) =
      -(2 * (S.H * S.E + S.E * S.H)) := by
    calc 2 * (S.E * S.F + S.F * S.E) * S.E - S.E * (2 * (S.E * S.F + S.F * S.E))
        = 2 * ((S.F * S.E - S.E * S.F) * S.E + S.E * (S.F * S.E - S.E * S.F)) := by noncomm_ring
      _ = 2 * ((-S.H) * S.E + S.E * (-S.H)) := by rw [hFE]
      _ = -(2 * (S.H * S.E + S.E * S.H)) := by noncomm_ring
  unfold casimir2
  calc (S.H * S.H + 2 * (S.E * S.F + S.F * S.E)) * S.E -
       S.E * (S.H * S.H + 2 * (S.E * S.F + S.F * S.E))
      = (S.H * S.H * S.E - S.E * (S.H * S.H)) +
        (2 * (S.E * S.F + S.F * S.E) * S.E - S.E * (2 * (S.E * S.F + S.F * S.E))) := by
          noncomm_ring
    _ = 2 * (S.H * S.E + S.E * S.H) + -(2 * (S.H * S.E + S.E * S.H)) := by rw [h1, h2]
    _ = 0 := add_neg_cancel _

/-- **Casimir Centrality Theorem:** `[C₂, H] = 0`. -/
theorem casimir_comm_H : S.casimir2 * S.H - S.H * S.casimir2 = 0 := by
  have hHE : S.H * S.E - S.E * S.H = 2 * S.E := S.comm_HE
  have hHF : S.H * S.F - S.F * S.H = -(2 * S.F) := S.comm_HF
  have hEF_H : (S.E * S.F) * S.H - S.H * (S.E * S.F) = 0 := by
    calc (S.E * S.F) * S.H - S.H * (S.E * S.F)
        = S.E * (S.F * S.H) - (S.H * S.E) * S.F := by noncomm_ring
      _ = S.E * (S.H * S.F + 2 * S.F) - (S.E * S.H + 2 * S.E) * S.F := by
          have : S.F * S.H = S.H * S.F + 2 * S.F := by
            calc S.F * S.H = S.H * S.F - (S.H * S.F - S.F * S.H) := by abel
              _ = S.H * S.F - (-(2 * S.F)) := by rw [hHF]
              _ = S.H * S.F + 2 * S.F := by noncomm_ring
          rw [this]
          have : S.H * S.E = S.E * S.H + 2 * S.E := by
            calc S.H * S.E = (S.H * S.E - S.E * S.H) + S.E * S.H := by abel
              _ = 2 * S.E + S.E * S.H := by rw [hHE]
              _ = S.E * S.H + 2 * S.E := by noncomm_ring
          rw [this]
      _ = 0 := by noncomm_ring
  have hFE_H : (S.F * S.E) * S.H - S.H * (S.F * S.E) = 0 := by
    calc (S.F * S.E) * S.H - S.H * (S.F * S.E)
        = S.F * (S.E * S.H) - (S.H * S.F) * S.E := by noncomm_ring
      _ = S.F * (S.H * S.E - 2 * S.E) - (S.F * S.H - 2 * S.F) * S.E := by
          have : S.E * S.H = S.H * S.E - 2 * S.E := by
            calc S.E * S.H = S.H * S.E - (S.H * S.E - S.E * S.H) := by abel
              _ = S.H * S.E - 2 * S.E := by rw [hHE]
          rw [this]
          have : S.H * S.F = S.F * S.H - 2 * S.F := by
            calc S.H * S.F = (S.H * S.F - S.F * S.H) + S.F * S.H := by abel
              _ = -(2 * S.F) + S.F * S.H := by rw [hHF]
              _ = S.F * S.H - 2 * S.F := by noncomm_ring
          rw [this]
      _ = 0 := by noncomm_ring
  unfold casimir2
  calc (S.H * S.H + 2 * (S.E * S.F + S.F * S.E)) * S.H -
       S.H * (S.H * S.H + 2 * (S.E * S.F + S.F * S.E))
      = 2 * ((S.E * S.F) * S.H - S.H * (S.E * S.F)) +
        2 * ((S.F * S.E) * S.H - S.H * (S.F * S.E)) := by noncomm_ring
    _ = 2 * 0 + 2 * 0 := by rw [hEF_H, hFE_H]
    _ = 0 := by norm_num

end Sl2Triple

#print axioms parakahler_anti_isometry
#print axioms ParaKahlerTriple.biLagrangian_isotropic_plus
#print axioms ParaKahlerTriple.biLagrangian_isotropic_minus
#print axioms ParaKahlerTriple.cartanInvolution_involutive
#print axioms ParaKahlerTriple.cartan_split_and_killing_orth
#print axioms UnifiedCartanStructure.cartan_split_and_orth
#print axioms killing_field_tangent_of_sq_one
#print axioms killing_operator_preserves_metric
#print axioms noether_charge_conservation
#print axioms noether_charge_trace_deriv
#print axioms noether_charge_conserved_of_comm
#print axioms ModularState.modular_killing_fixes_state
#print axioms casimir_conserved_under_all_killing
#print axioms cyclic_trace_ad_unconditionally_skew
#print axioms hilbert_schmidt_ad_skew_formula
#print axioms hilbert_schmidt_ad_not_unconditionally_skew_witness
#print axioms ParityCharge.parity_eigenspace_split
#print axioms Sl2Triple.casimir_comm_E
#print axioms Sl2Triple.casimir_comm_H

end CartanParityCasimir

end

end InfoGeometry.Quantization.ParaKahlerSuperGrassmannianKilling
