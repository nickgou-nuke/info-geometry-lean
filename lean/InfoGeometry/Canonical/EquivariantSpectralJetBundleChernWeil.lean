/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Physics.SpectralJetScheme
import InfoGeometry.Physics.SynthesisGrassmannianBundle
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace InfoGeometry.Canonical

open Matrix

noncomputable section

section DegeneracyStrata

variable {M 𝕜 n : Type*} [CommRing 𝕜] [Fintype n] [DecidableEq n]

/-- **Family of Chiral Curvature Seeds & Nilpotent Radicals over a Base `M`:**
Models a smooth or algebraic family `(W(x), N(x))` with uniform Drazin nilpotency bound `k`. -/
structure SpectralJetFamily (M 𝕜 n : Type*) [CommRing 𝕜] [Fintype n] [DecidableEq n] where
  W : M → Matrix n n 𝕜
  N : M → Matrix n n 𝕜
  k : ℕ
  uniform_nilpotent : ∀ x : M, (N x) ^ k = 0

instance : Inhabited (SpectralJetFamily Unit ℝ (Fin 1)) where
  default :=
    { W := fun _ => 0
      N := fun _ => 0
      k := 1
      uniform_nilpotent := fun _ => by simp }

namespace SpectralJetFamily

variable (F : SpectralJetFamily M 𝕜 n)

/-- **Observable Scheme Degeneracy Stratum `Σ_r = {x ∈ M | W(x) * N(x)^r = 0}`:**
Points where the observable scheme length is at most `r`. -/
def degeneracyStratum (r : ℕ) : Set M :=
  {x : M | F.W x * (F.N x) ^ r = 0}

/-- **Ascending Stratification (`Σ_0 ⊆ Σ_1 ⊆ ... ⊆ Σ_k = M`):**
Lowering the observable scheme length defines nested degeneracy walls inside `M`. -/
theorem degeneracyStratum_mono {r s : ℕ} (hrs : r ≤ s) :
    F.degeneracyStratum r ⊆ F.degeneracyStratum s := by
  intro x hx
  simp only [degeneracyStratum, Set.mem_ofPred_eq] at hx ⊢
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hrs
  rw [pow_add, ← mul_assoc, hx, zero_mul]

/-- The top stratum `Σ_k` equals the entire base `M`. -/
theorem degeneracyStratum_top : F.degeneracyStratum F.k = Set.univ := by
  ext x
  simp [degeneracyStratum, F.uniform_nilpotent x]

/-- **Constant-Length Open Stratum `U_r = Σ_r \ Σ_{r-1}` (`r ≥ 1`):**
Points where the realized cyclic scheme has exact length `r` (`W N^r = 0` and `W N^{r-1} ≠ 0`). -/
def constantLengthStratum (r : ℕ) : Set M :=
  F.degeneracyStratum r \ F.degeneracyStratum (r - 1)

theorem constantLengthStratum_disjoint {r s : ℕ} (hrs : r < s) :
    Disjoint (F.constantLengthStratum r) (F.constantLengthStratum s) := by
  rw [Set.disjoint_left]
  intro x hxr hxs
  have hle : r ≤ s - 1 := Nat.le_sub_one_of_lt hrs
  exact hxs.2 (F.degeneracyStratum_mono hle hxr.1)

end SpectralJetFamily

end DegeneracyStrata

section ChernWeilProjectorCurvature

variable {𝕜 n : Type*} [CommRing 𝕜] [Fintype n] [DecidableEq n]

/-- **Grassmannian Projector Curvature 2-Form `F(d₁P, d₂P) = P * [d₁P, d₂P] * P`:**
Measures the non-integrability of horizontal lifts along two tangent directions `(d₁P, d₂P)`
on a constant-rank stratum `U_r`. -/
def projectorCurvatureForm (P d₁P d₂P : Matrix n n 𝕜) : Matrix n n 𝕜 :=
  P * (d₁P * d₂P - d₂P * d₁P) * P

/-- **Antisymmetry of the Chern–Weil Curvature 2-Form:**
`F(d₁P, d₂P) = -F(d₂P, d₁P)` and `F(dP, dP) = 0`. -/
theorem projectorCurvatureForm_skew (P d₁P d₂P : Matrix n n 𝕜) :
    projectorCurvatureForm P d₁P d₂P = -projectorCurvatureForm P d₂P d₁P := by
  unfold projectorCurvatureForm
  noncomm_ring

theorem projectorCurvatureForm_self (P dP : Matrix n n 𝕜) :
    projectorCurvatureForm P dP dP = 0 := by
  unfold projectorCurvatureForm
  simp

omit [DecidableEq n] in
/-- **First Chern–Weil Characteristic Trace (`c₁`):**
On any constant-rank stratum `U_r`, `Tr(F(d₁P, d₂P)) = Tr(P * [d₁P, d₂P])`. -/
theorem trace_projectorCurvatureForm_eq (P d₁P d₂P : Matrix n n 𝕜) (hP : P * P = P) :
    Matrix.trace (projectorCurvatureForm P d₁P d₂P) =
      Matrix.trace (P * (d₁P * d₂P - d₂P * d₁P)) := by
  unfold projectorCurvatureForm
  calc
    Matrix.trace (P * (d₁P * d₂P - d₂P * d₁P) * P)
        = Matrix.trace (P * (P * (d₁P * d₂P - d₂P * d₁P))) := by
            rw [Matrix.trace_mul_comm]
    _ = Matrix.trace ((P * P) * (d₁P * d₂P - d₂P * d₁P)) := by rw [mul_assoc]
    _ = Matrix.trace (P * (d₁P * d₂P - d₂P * d₁P)) := by rw [hP]

/-- **Klein–Pin Adjoint Gauge Invariance of Chern–Weil Forms:**
Even when projective Pin lifts `(U_+, U_-)` carry a central binary cocycle `z` (`z² = 1`),
the conjugated projector `U P U⁻¹` transforms the curvature 2-form covariantly
(`F(U P U⁻¹) = U F(P) U⁻¹`), leaving all Chern–Weil traces `Tr(F^m)` strictly invariant
under Klein–Pin descent. -/
theorem trace_projectorCurvatureForm_gauge_invariant
    (P d₁P d₂P U U_inv : Matrix n n 𝕜) (hUU : U_inv * U = 1) :
    Matrix.trace (projectorCurvatureForm (U * P * U_inv) (U * d₁P * U_inv) (U * d₂P * U_inv)) =
      Matrix.trace (projectorCurvatureForm P d₁P d₂P) := by
  have hconj :
      projectorCurvatureForm (U * P * U_inv) (U * d₁P * U_inv) (U * d₂P * U_inv) =
        U * projectorCurvatureForm P d₁P d₂P * U_inv := by
    unfold projectorCurvatureForm
    calc
      (U * P * U_inv) * ((U * d₁P * U_inv) * (U * d₂P * U_inv) -
          (U * d₂P * U_inv) * (U * d₁P * U_inv)) * (U * P * U_inv)
          = U * P * (U_inv * U) * d₁P * (U_inv * U) * d₂P * (U_inv * U) * P * U_inv -
            U * P * (U_inv * U) * d₂P * (U_inv * U) * d₁P * (U_inv * U) * P * U_inv := by
              rw [mul_sub, sub_mul]; simp only [mul_assoc]
      _ = U * (P * (d₁P * d₂P - d₂P * d₁P) * P) * U_inv := by
            rw [hUU]; simp only [mul_one, mul_sub, sub_mul, mul_assoc]
  rw [hconj, Matrix.trace_mul_comm, ← mul_assoc, hUU, one_mul]

/-- Explicit non-commutativity witness for `2 × 2` matrices over `𝕜` with `(1 : 𝕜) ≠ 0`. -/
theorem chern_weil_matrix_noncomm_witness [Nontrivial 𝕜] :
    ∃ A B : Matrix (Fin 2) (Fin 2) 𝕜, A * B ≠ B * A := by
  refine ⟨!![1, 0; 0, 0], !![0, 1; 0, 0], ?_⟩
  intro h
  have h01 := congr_fun (congr_fun h 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h01

/-- Explicit closed non-commutativity witness for `3 × 3` matrices over `ℝ`. -/
theorem chern_weil_matrix_noncomm_witness3 :
    ∃ A B : Matrix (Fin 3) (Fin 3) ℝ, A * B ≠ B * A := by
  refine ⟨!![0, 1, 0; 0, 0, 0; 0, 0, 0], !![0, 0, 0; 0, 0, 1; 0, 0, 0], ?_⟩
  intro h
  have h02 := congr_fun (congr_fun h 0) 2
  simp [Matrix.mul_apply, Fin.sum_univ_three] at h02

end ChernWeilProjectorCurvature

section GradedSupercurvature

variable {𝕜 n : Type*} [CommRing 𝕜] [Fintype n] [DecidableEq n]

/-- **Graded Supercurvature (`Str(F) = Tr(Γ * F)`):**
Supertrace of a matrix-valued curvature 2-form with respect to a chiral grading `Γ`. -/
def gradedSupercurvature (Γ F : Matrix n n 𝕜) : 𝕜 :=
  Matrix.trace (Γ * F)

/-- **Block-Diagonal Supercurvature Splitting (`Str(F) = Tr(F₊) - Tr(F₋)`):**
On a `ℤ₂`-graded space `nP ⊕ nM` with `Γ = diag(1, -1)` and block-diagonal curvature
`F = diag(F₊, F₋)`, the graded supercurvature equals `Tr(F₊) - Tr(F₋)`. -/
theorem gradedSupercurvature_fromBlocks {nP nM : Type*}
    [Fintype nP] [DecidableEq nP] [Fintype nM] [DecidableEq nM]
    (Fp : Matrix nP nP 𝕜) (Fm : Matrix nM nM 𝕜) :
    gradedSupercurvature
        (Matrix.fromBlocks (1 : Matrix nP nP 𝕜) 0 0 (-1 : Matrix nM nM 𝕜))
        (Matrix.fromBlocks Fp (0 : Matrix nP nM 𝕜) 0 Fm) =
      Matrix.trace Fp - Matrix.trace Fm := by
  unfold gradedSupercurvature
  rw [Matrix.fromBlocks_multiply]
  simp only [one_mul, neg_mul, Matrix.trace, Matrix.diag, Fintype.sum_sum_type]
  simp [Matrix.fromBlocks, sub_eq_add_neg, Finset.sum_neg_distrib]

/-- **Klein–Pin Block-Diagonal Gauge Invariance of Graded Supercurvature:**
Under any block-diagonal gauge transformation `U = diag(U₊, U₋)` preserving the
chiral grading `Γ = diag(1, -1)`, `Str(F(U P U⁻¹)) = Str(F(P))`. -/
theorem gradedSupercurvature_gauge_invariant {nP nM : Type*}
    [Fintype nP] [DecidableEq nP] [Fintype nM] [DecidableEq nM]
    (P d₁P d₂P : Matrix (nP ⊕ nM) (nP ⊕ nM) 𝕜)
    (Up Up_inv : Matrix nP nP 𝕜) (Um Um_inv : Matrix nM nM 𝕜)
    (hUp : Up_inv * Up = 1) (hUm : Um_inv * Um = 1) :
    let Γ : Matrix (nP ⊕ nM) (nP ⊕ nM) 𝕜 :=
      Matrix.fromBlocks (1 : Matrix nP nP 𝕜) 0 0 (-1 : Matrix nM nM 𝕜)
    let U : Matrix (nP ⊕ nM) (nP ⊕ nM) 𝕜 :=
      Matrix.fromBlocks Up (0 : Matrix nP nM 𝕜) 0 Um
    let U_inv : Matrix (nP ⊕ nM) (nP ⊕ nM) 𝕜 :=
      Matrix.fromBlocks Up_inv (0 : Matrix nP nM 𝕜) 0 Um_inv
    gradedSupercurvature Γ
        (projectorCurvatureForm (U * P * U_inv) (U * d₁P * U_inv) (U * d₂P * U_inv)) =
      gradedSupercurvature Γ (projectorCurvatureForm P d₁P d₂P) := by
  intro Γ U U_inv
  have hUU : U_inv * U = 1 := by
    dsimp [U, U_inv]
    rw [Matrix.fromBlocks_multiply]
    simp [hUp, hUm, Matrix.fromBlocks_one]
  have hUΓU : U_inv * Γ * U = Γ := by
    dsimp [U, U_inv, Γ]
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp [hUp, hUm]
  have hconj :
      projectorCurvatureForm (U * P * U_inv) (U * d₁P * U_inv) (U * d₂P * U_inv) =
        U * projectorCurvatureForm P d₁P d₂P * U_inv := by
    unfold projectorCurvatureForm
    calc
      (U * P * U_inv) * ((U * d₁P * U_inv) * (U * d₂P * U_inv) -
          (U * d₂P * U_inv) * (U * d₁P * U_inv)) * (U * P * U_inv)
          = U * P * (U_inv * U) * d₁P * (U_inv * U) * d₂P * (U_inv * U) * P * U_inv -
            U * P * (U_inv * U) * d₂P * (U_inv * U) * d₁P * (U_inv * U) * P * U_inv := by
              rw [mul_sub, sub_mul]; simp only [mul_assoc]
      _ = U * (P * (d₁P * d₂P - d₂P * d₁P) * P) * U_inv := by
            rw [hUU]; simp only [mul_one, mul_sub, sub_mul, mul_assoc]
  unfold gradedSupercurvature
  rw [hconj]
  calc
    Matrix.trace (Γ * (U * projectorCurvatureForm P d₁P d₂P * U_inv))
        = Matrix.trace ((Γ * U * projectorCurvatureForm P d₁P d₂P) * U_inv) := by
            simp only [mul_assoc]
    _ = Matrix.trace (U_inv * (Γ * U * projectorCurvatureForm P d₁P d₂P)) := by
            rw [Matrix.trace_mul_comm]
    _ = Matrix.trace ((U_inv * Γ * U) * projectorCurvatureForm P d₁P d₂P) := by
            simp only [mul_assoc]
    _ = Matrix.trace (Γ * projectorCurvatureForm P d₁P d₂P) := by
            rw [hUΓU]

end GradedSupercurvature

section ProjectedBianchi

variable {𝕜 n ι : Type*} [CommRing 𝕜] [Fintype n] [DecidableEq n]

/-- **First-Order Variation of Grassmannian Projector Curvature:**
Directional derivative `∂_l F_{mr}` of `F_{mr} = P * (dP m * dP r - dP r * dP m) * P`
incorporating symmetric second-order projector variations `ddP l m`. -/
def dCurvature (P : Matrix n n 𝕜) (dP : ι → Matrix n n 𝕜) (ddP : ι → ι → Matrix n n 𝕜)
    (l m r : ι) : Matrix n n 𝕜 :=
  dP l * (dP m * dP r - dP r * dP m) * P +
    P * (ddP l m * dP r + dP m * ddP l r - ddP l r * dP m - dP r * ddP l m) * P +
    P * (dP m * dP r - dP r * dP m) * dP l

/-- **Projector Tangent Off-Diagonality (`P * dP * P = 0`):**
Differentiating `P² = P` yields `dP = dP * P + P * dP`, forcing `P * dP * P = 0`. -/
theorem proj_mul_tangent_mul_proj_eq_zero (P dP : Matrix n n 𝕜)
    (hP : P * P = P) (hdP : dP = dP * P + P * dP) :
    P * dP * P = 0 := by
  have h : P * dP * P = P * dP * P + P * dP * P := by
    calc
      P * dP * P = P * (dP * P + P * dP) * P := by nth_rw 1 [hdP]
      _ = P * dP * (P * P) + (P * P) * dP * P := by noncomm_ring
      _ = P * dP * P + P * dP * P := by rw [hP]
  have hzero : P * dP * P + 0 = P * dP * P + P * dP * P := by
    simpa [add_zero] using h
  exact (add_left_cancel hzero).symm

/-- **Triple Tangent Projection Vanishing (`P * dP_a * dP_b * dP_c * P = 0`):**
Any product of three projector tangents sandwiched by `P` vanishes identically. -/
theorem proj_mul_three_tangents_mul_proj_eq_zero (P : Matrix n n 𝕜) (dP : ι → Matrix n n 𝕜)
    (hP : P * P = P) (hdP : ∀ a, dP a = dP a * P + P * dP a) (a b c : ι) :
    P * dP a * dP b * dP c * P = 0 := by
  have hzero : ∀ x, P * dP x * P = 0 := fun x =>
    proj_mul_tangent_mul_proj_eq_zero P (dP x) hP (hdP x)
  calc
    P * dP a * dP b * dP c * P
        = P * dP a * (dP b * P + P * dP b) * dP c * P := by rw [← hdP b]
    _ = P * dP a * dP b * (P * dP c * P) + (P * dP a * P) * dP b * dP c * P := by
          noncomm_ring
    _ = 0 := by rw [hzero c, hzero a]; noncomm_ring

/-- **Exact Projected Chern–Weil Bianchi Identity:**
For any projector `P * P = P`, tangent variations `dP a = dP a * P + P * dP a`, and symmetric
second variations `ddP a b = ddP b a`, the projected cyclic sum of curvature derivatives
vanishes identically:
`P * (dCurvature P dP ddP l m r + dCurvature P dP ddP m r l + dCurvature P dP ddP r l m) * P = 0`. -/
theorem projected_chern_weil_bianchi (P : Matrix n n 𝕜) (dP : ι → Matrix n n 𝕜)
    (ddP : ι → ι → Matrix n n 𝕜) (hP : P * P = P)
    (hdP : ∀ a, dP a = dP a * P + P * dP a)
    (hddP : ∀ a b, ddP a b = ddP b a) (l m r : ι) :
    P * (dCurvature P dP ddP l m r + dCurvature P dP ddP m r l + dCurvature P dP ddP r l m) * P =
      0 := by
  have h3 : ∀ a b c, P * dP a * dP b * dP c * P = 0 :=
    proj_mul_three_tangents_mul_proj_eq_zero P dP hP hdP
  have hterm : ∀ a b c,
      P * dCurvature P dP ddP a b c * P =
        P * (ddP a b * dP c + dP b * ddP a c - ddP a c * dP b - dP c * ddP a b) * P := by
    intro a b c
    unfold dCurvature
    have hL : P * (dP a * (dP b * dP c - dP c * dP b) * P) * P = 0 := by
      calc
        P * (dP a * (dP b * dP c - dP c * dP b) * P) * P
            = (P * dP a * dP b * dP c * P) * P - (P * dP a * dP c * dP b * P) * P := by
                noncomm_ring
        _ = 0 := by rw [h3 a b c, h3 a c b]; noncomm_ring
    have hR : P * (P * (dP b * dP c - dP c * dP b) * dP a) * P = 0 := by
      calc
        P * (P * (dP b * dP c - dP c * dP b) * dP a) * P
            = P * (P * dP b * dP c * dP a * P) - P * (P * dP c * dP b * dP a * P) := by
                noncomm_ring
        _ = 0 := by rw [h3 b c a, h3 c b a]; noncomm_ring
    have hM :
        P * (P * (ddP a b * dP c + dP b * ddP a c - ddP a c * dP b - dP c * ddP a b) * P) * P =
          P * (ddP a b * dP c + dP b * ddP a c - ddP a c * dP b - dP c * ddP a b) * P := by
      calc
        P * (P * (ddP a b * dP c + dP b * ddP a c - ddP a c * dP b - dP c * ddP a b) * P) * P
            = (P * P) * (ddP a b * dP c + dP b * ddP a c - ddP a c * dP b - dP c * ddP a b) *
                (P * P) := by noncomm_ring
        _ = P * (ddP a b * dP c + dP b * ddP a c - ddP a c * dP b - dP c * ddP a b) * P := by
              rw [hP]
    rw [mul_add, mul_add, add_mul, add_mul, hL, hR, hM, zero_add, add_zero]
  calc
    P * (dCurvature P dP ddP l m r + dCurvature P dP ddP m r l + dCurvature P dP ddP r l m) * P
        = P * dCurvature P dP ddP l m r * P + P * dCurvature P dP ddP m r l * P +
            P * dCurvature P dP ddP r l m * P := by noncomm_ring
    _ = P * (ddP l m * dP r + dP m * ddP l r - ddP l r * dP m - dP r * ddP l m) * P +
          P * (ddP m r * dP l + dP r * ddP m l - ddP m l * dP r - dP l * ddP m r) * P +
          P * (ddP r l * dP m + dP l * ddP r m - ddP r m * dP l - dP m * ddP r l) * P := by
            rw [hterm l m r, hterm m r l, hterm r l m]
    _ = 0 := by
          rw [hddP m l, hddP r l, hddP r m]
          noncomm_ring

end ProjectedBianchi

section WallCrossingWitness

/-- Nilpotent `3 × 3` Jordan shift `N = E₀₁ + E₁₂` with `N³ = 0`. -/
def witnessN3 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 1, 0; 0, 0, 1; 0, 0, 0]

/-- One-parameter seed family `W(t) = t • E₂₀ + E₂₂` (`W(0) = E₂₂`). -/
def witnessW3 (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  t • !![0, 0, 0; 0, 0, 0; 1, 0, 0] + !![0, 0, 0; 0, 0, 0; 0, 0, 1]

private theorem witnessN3_sq :
    witnessN3 * witnessN3 = !![0, 0, 1; 0, 0, 0; 0, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [witnessN3, Matrix.mul_apply, Fin.sum_univ_three]

private theorem witnessN3_cube : witnessN3 ^ 3 = 0 := by
  rw [pow_three, ← mul_assoc, witnessN3_sq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [witnessN3, Matrix.mul_apply, Fin.sum_univ_three]

/-- **Explicit 1-Parameter Spectral Jet Family Crossing a Stratum Wall:**
`W(t) = t • E₂₀ + E₂₂`, `N = E₀₁ + E₁₂` (`k = 3`). At `t ≠ 0` the point lies in `U₃`
(maximal length `3`); at `t = 0` it drops across the wall into `U₁` (length `1`). -/
def witnessJetFamily : SpectralJetFamily ℝ ℝ (Fin 3) where
  W := witnessW3
  N := fun _ => witnessN3
  k := 3
  uniform_nilpotent := fun _ => witnessN3_cube

/-- At `t = 0`, `W(0) = E₂₂` annihilates `N` at order `1` (`0 ∈ U₁`). -/
theorem witnessJetFamily_at_zero_len1 :
    (0 : ℝ) ∈ witnessJetFamily.constantLengthStratum 1 := by
  refine ⟨?_, ?_⟩
  · simp only [SpectralJetFamily.degeneracyStratum, Set.mem_ofPred_eq, witnessJetFamily,
      pow_one]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [witnessW3, witnessN3, Matrix.mul_apply, Fin.sum_univ_three]
  · simp only [SpectralJetFamily.degeneracyStratum, Set.mem_ofPred_eq, witnessJetFamily,
      Nat.sub_self, pow_zero, mul_one]
    intro h0
    have h22 := congr_fun (congr_fun h0 2) 2
    simp [witnessW3] at h22

/-- For every `t ≠ 0`, `W(t) * N³ = 0` and `W(t) * N² = t E₂₂ ≠ 0` (`t ∈ U₃`). -/
theorem witnessJetFamily_nonzero_len3 (t : ℝ) (ht : t ≠ 0) :
    t ∈ witnessJetFamily.constantLengthStratum 3 := by
  refine ⟨?_, ?_⟩
  · simp [SpectralJetFamily.degeneracyStratum, witnessJetFamily, witnessN3_cube]
  · simp only [SpectralJetFamily.degeneracyStratum, Set.mem_ofPred_eq, witnessJetFamily,
      show (3 : ℕ) - 1 = 2 from rfl, pow_two]
    intro h0
    have hmul : witnessW3 t * (witnessN3 * witnessN3) =
        t • !![0, 0, 0; 0, 0, 0; 0, 0, 1] := by
      rw [witnessN3_sq]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [witnessW3, Matrix.mul_apply, Fin.sum_univ_three]
    have h22 := congr_fun (congr_fun (hmul.symm.trans h0) 2) 2
    simp at h22
    exact ht h22

end WallCrossingWitness

end

end InfoGeometry.Canonical

namespace InfoGeometry.Canonical.EquivariantSpectralJetBundleChernWeil

open Polynomial
open scoped BigOperators

noncomputable section

section CyclicJetPrerequisites

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

/-- Evaluation of a polynomial on the right of a curvature seed `W` with radical `N`. -/
def synthesis (W N : A) : Polynomial K →ₗ[K] A where
  toFun p := W * aeval N p
  map_add' p q := by rw [map_add, mul_add]
  map_smul' a p := by
    change W * aeval N (a • p) = a • (W * aeval N p)
    rw [map_smul, mul_smul_comm]

@[simp] theorem synthesis_apply (W N : A) (p : Polynomial K) :
    synthesis W N p = W * aeval N p := rfl

theorem synthesis_transport (U : A ≃ₐ[K] A) (W N : A) (p : Polynomial K) :
    synthesis (U W) (U N) p = U (synthesis W N p) := by
  simp only [synthesis_apply, aeval_algHom_apply, map_mul]

/-- Relative nilpotence order `W * N^r = 0` with `W * N^j ≠ 0` for all `j < r`. -/
def ExactOrder (W N : A) (r : ℕ) : Prop :=
  W * N ^ r = 0 ∧ ∀ j < r, W * N ^ j ≠ 0

theorem exactOrder_unique (W N : A) {r s : ℕ}
    (hr : ExactOrder W N r) (hs : ExactOrder W N s) : r = s := by
  rcases lt_trichotomy r s with h | h | h
  · exact False.elim (hs.2 r h hr.1)
  · exact h
  · exact False.elim (hr.2 s h hs.1)

theorem exactOrder_transport (U : A ≃ₐ[K] A) (W N : A) (r : ℕ)
    (hr : ExactOrder W N r) : ExactOrder (U W) (U N) r := by
  constructor
  · rw [← map_pow, ← map_mul, hr.1, map_zero]
  · intro j hj h
    apply hr.2 j hj
    apply U.injective
    rw [map_mul, map_pow, map_zero]
    exact h

theorem exactOrder_divisibility (W N : A) (r : ℕ)
    (hr : ExactOrder W N r) (p : Polynomial K) :
    synthesis (K := K) W N p = 0 ↔ (X ^ r : Polynomial K) ∣ p := by
  induction r generalizing W p with
  | zero =>
    have hw : W = 0 := by simpa using hr.1
    simp [hw]
  | succ r ih =>
    constructor
    · intro hz
      have hnext : ExactOrder (W * N) N r := by
        constructor
        · rw [mul_assoc, ← pow_succ']
          exact hr.1
        · intro j hj
          rw [mul_assoc, ← pow_succ']
          exact hr.2 (j + 1) (by omega)
      have hd : W * aeval N p =
          (W * N) * aeval N p.divX + p.coeff 0 • W := by
        calc
          W * aeval N p
              = W * aeval N (X * p.divX + C (p.coeff 0)) :=
                congrArg (fun q : Polynomial K => W * aeval N q) (X_mul_divX_add p).symm
          _ = (W * N) * aeval N p.divX + p.coeff 0 • W := by
                rw [map_add, map_mul, aeval_X, aeval_C, mul_add, ← mul_assoc,
                  Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
      have hcomm : aeval N p.divX * N ^ r = N ^ r * aeval N p.divX := by
        simpa only [map_mul, map_pow, aeval_X] using
          congrArg (fun q : Polynomial K => aeval N q) (mul_comm p.divX (X ^ r))
      have hvan : ((W * N) * aeval N p.divX) * N ^ r = 0 := by
        calc
          ((W * N) * aeval N p.divX) * N ^ r
              = W * N * (aeval N p.divX * N ^ r) := by noncomm_ring
          _ = W * N * (N ^ r * aeval N p.divX) := by rw [hcomm]
          _ = W * (N * N ^ r) * aeval N p.divX := by noncomm_ring
          _ = 0 := by rw [← pow_succ', hr.1, zero_mul]
      have hh := congrArg (fun Z : A => Z * N ^ r) hd
      change W * aeval N p = 0 at hz
      rw [hz, zero_mul, add_mul, hvan, zero_add, smul_mul_assoc] at hh
      have hc : p.coeff 0 = 0 :=
        (smul_eq_zero.mp hh.symm).resolve_right (hr.2 r (by omega))
      have he : synthesis (K := K) (W * N) N p.divX = 0 := by
        rw [hz, hc, zero_smul, add_zero] at hd
        exact hd.symm
      obtain ⟨q, hq⟩ := (ih (W * N) hnext p.divX).mp he
      refine ⟨q, ?_⟩
      calc
        p = X * p.divX + C (p.coeff 0) := (X_mul_divX_add p).symm
        _ = X ^ (r + 1) * q := by rw [hq, hc, map_zero, add_zero, pow_succ']; ring
    · rintro ⟨q, rfl⟩
      rw [synthesis_apply, map_mul, map_pow, aeval_X, ← mul_assoc, hr.1, zero_mul]

/-- Truncated polynomial ideal `(X^r)` over a field `K`. -/
def jetIdeal (K : Type*) [Field K] (r : ℕ) : Ideal (Polynomial K) :=
  Ideal.span {(X ^ r : Polynomial K)}

/-- Non-reduced local coordinate algebra `K[X] / (X^r)`. -/
abbrev JetAlgebra (K : Type*) [Field K] (r : ℕ) :=
  Polynomial K ⧸ jetIdeal K r

theorem jetAlgebra_finrank (K : Type*) [Field K] (r : ℕ) :
    Module.finrank K (JetAlgebra K r) = r := by
  change Module.finrank K (AdjoinRoot (X ^ r : Polynomial K)) = r
  rw [(AdjoinRoot.powerBasis' (monic_X_pow r : (X ^ r : Polynomial K).Monic)).finrank]
  simp

theorem synthesis_ker_eq_jetIdeal (W N : A) (r : ℕ) (hr : ExactOrder W N r) :
    (synthesis (K := K) W N).ker = (jetIdeal K r).restrictScalars K := by
  ext p
  change synthesis W N p = 0 ↔ p ∈ jetIdeal K r
  rw [jetIdeal, Ideal.mem_span_singleton]
  exact exactOrder_divisibility W N r hr p

/-- First isomorphism theorem realizing `K[X] / (X^r) ≃ₗ[K] im(synthesis W N)`. -/
def jetRealization (W N : A) (r : ℕ) (hr : ExactOrder W N r) :
    JetAlgebra K r ≃ₗ[K] LinearMap.range (synthesis (K := K) W N) :=
  ((Submodule.Quotient.restrictScalarsEquiv K (jetIdeal K r)).symm).trans
    ((Submodule.quotEquivOfEq _ _ (synthesis_ker_eq_jetIdeal W N r hr).symm).trans
      (synthesis W N).quotKerEquivRange)

theorem cyclicRange_finrank (W N : A) (r : ℕ) (hr : ExactOrder W N r) :
    Module.finrank K (LinearMap.range (synthesis (K := K) W N)) = r := by
  rw [← (jetRealization W N r hr).finrank_eq, jetAlgebra_finrank]

/-- Fixed-dimensional subspace carrier reusing `SynthesisGrassmannianBundle.Grassmannian`. -/
def GrassmannPoint (K A : Type*) [Field K] [Ring A] [Algebra K A] (r : ℕ) : Type _ :=
  InfoGeometry.Physics.SynthesisGrassmannianBundle.Grassmannian K A r

def grassmannPoint (W N : A) (r : ℕ) (hr : ExactOrder W N r) :
    GrassmannPoint K A r :=
  ⟨LinearMap.range (synthesis (K := K) W N), cyclicRange_finrank W N r hr⟩

end CyclicJetPrerequisites

section Strata

variable {M A : Type*} [Ring A]

/-- Algebra-valued spectral jet family `(W(x), N(x))` with uniform nilpotency bound `k`. -/
structure SpectralJetFamily (M A : Type*) [Ring A] where
  W : M → A
  N : M → A
  k : ℕ
  nilpotent : ∀ x, N x ^ k = 0

instance : Inhabited (SpectralJetFamily Unit ℝ) where
  default :=
    { W := fun _ => 0
      N := fun _ => 0
      k := 1
      nilpotent := fun _ => by simp }

namespace SpectralJetFamily

variable (F : SpectralJetFamily M A)

def degeneracy (r : ℕ) : Set M := {x | F.W x * F.N x ^ r = 0}

theorem degeneracy_mono {r s : ℕ} (hrs : r ≤ s) :
    F.degeneracy r ⊆ F.degeneracy s := by
  intro x hx
  change F.W x * F.N x ^ r = 0 at hx
  change F.W x * F.N x ^ s = 0
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hrs
  rw [pow_add, ← mul_assoc, hx, zero_mul]

theorem degeneracy_top : F.degeneracy F.k = Set.univ := by
  ext x
  simp [degeneracy, F.nilpotent]

def length (x : M) : ℕ := by
  classical
  exact @Nat.find (fun r => F.W x * F.N x ^ r = 0) (Classical.decPred _)
    ⟨F.k, by rw [F.nilpotent, mul_zero]⟩

theorem length_exact (x : M) : ExactOrder (F.W x) (F.N x) (F.length x) := by
  classical
  unfold length
  constructor
  · exact @Nat.find_spec (fun r => F.W x * F.N x ^ r = 0) (Classical.decPred _) _
  · intro j hj hz
    exact (not_le_of_gt hj)
      (@Nat.find_min' (fun r => F.W x * F.N x ^ r = 0) (Classical.decPred _) _ j hz)

theorem length_le_iff (x : M) (r : ℕ) :
    F.length x ≤ r ↔ x ∈ F.degeneracy r := by
  constructor
  · intro h
    exact F.degeneracy_mono h (F.length_exact x).1
  · intro h
    by_contra hn
    exact (F.length_exact x).2 r (lt_of_not_ge hn) h

theorem length_le_bound (x : M) : F.length x ≤ F.k := by
  apply (F.length_le_iff x F.k).mpr
  rw [degeneracy_top]
  exact Set.mem_univ _

/-- Zero length is included, rather than incorrectly taking `Σ₀ \ Σ₀`. -/
def stratum (r : ℕ) : Set M := {x | F.length x = r}

theorem stratum_zero : F.stratum 0 = F.degeneracy 0 := by
  ext x
  change F.length x = 0 ↔ x ∈ F.degeneracy 0
  rw [← F.length_le_iff]
  omega

theorem stratum_succ (r : ℕ) :
    F.stratum (r + 1) = F.degeneracy (r + 1) \ F.degeneracy r := by
  ext x
  change F.length x = r + 1 ↔ x ∈ F.degeneracy (r + 1) ∧ x ∉ F.degeneracy r
  rw [← F.length_le_iff, ← F.length_le_iff]
  omega

theorem strata_disjoint {r s : ℕ} (h : r ≠ s) :
    Disjoint (F.stratum r) (F.stratum s) := by
  rw [Set.disjoint_left]
  intro x hx hy
  exact h ((show F.length x = r from hx).symm.trans hy)

theorem stratum_cover : ⋃ r : ℕ, F.stratum r = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  exact ⟨F.length x, rfl⟩

theorem exact_at_stratum {r : ℕ} (x : F.stratum r) :
    ExactOrder (F.W x.val) (F.N x.val) r := by
  have h : F.length x.val = r := x.property
  have hx := F.length_exact x.val
  rwa [h] at hx

variable {K : Type*} [Field K] [Algebra K A]

theorem rank_at_stratum {r : ℕ} (x : F.stratum r) :
    Module.finrank K (LinearMap.range (synthesis (K := K) (F.W x.val) (F.N x.val))) = r :=
  cyclicRange_finrank _ _ _ (F.exact_at_stratum x)

def frameAt {r : ℕ} (x : F.stratum r) :
    JetAlgebra K r ≃ₗ[K] LinearMap.range (synthesis (K := K) (F.W x.val) (F.N x.val)) :=
  jetRealization _ _ _ (F.exact_at_stratum x)

def grassmannAt {r : ℕ} (x : F.stratum r) :
    GrassmannPoint K A r :=
  grassmannPoint (K := K) _ _ _ (F.exact_at_stratum x)

/-- Family equivariance at two points under an explicit algebra automorphism `U : A ≃ₐ[K] A`. -/
theorem length_transport (x y : M) (U : A ≃ₐ[K] A)
    (hW : F.W y = U (F.W x)) (hN : F.N y = U (F.N x)) :
    F.length y = F.length x := by
  apply exactOrder_unique (F.W y) (F.N y) (F.length_exact y)
  rw [hW, hN]
  exact exactOrder_transport U _ _ _ (F.length_exact x)

end SpectralJetFamily

end Strata

section Topology

variable {M A : Type*} [Ring A] [TopologicalSpace M] [TopologicalSpace A]
  [T2Space A] [ContinuousMul A]
variable (F : SpectralJetFamily M A)

/-- Actual closed degeneracy locus; length is lower semicontinuous in
the precise sense that every strict superlevel set is open. -/
theorem degeneracy_closed (hW : Continuous F.W) (hN : Continuous F.N) (r : ℕ) :
    IsClosed (F.degeneracy r) :=
  isClosed_eq (hW.mul (hN.pow r)) continuous_const

theorem length_superlevel_open (hW : Continuous F.W) (hN : Continuous F.N) (r : ℕ) :
    IsOpen {x | r < F.length x} := by
  have hset : {x | r < F.length x} = (F.degeneracy r)ᶜ := by
    ext x
    change r < F.length x ↔ x ∉ F.degeneracy r
    rw [← F.length_le_iff]
    omega
  rw [hset]
  exact (degeneracy_closed F hW hN r).isOpen_compl

theorem successor_stratum_locally_closed (hW : Continuous F.W)
    (hN : Continuous F.N) (r : ℕ) :
    ∃ C O : Set M, IsClosed C ∧ IsOpen O ∧ F.stratum (r + 1) = C ∩ O := by
  refine ⟨F.degeneracy (r + 1), (F.degeneracy r)ᶜ,
    degeneracy_closed F hW hN _, (degeneracy_closed F hW hN _).isOpen_compl, ?_⟩
  rw [F.stratum_succ]; rfl

end Topology

section Trivialization

variable {X C E : Type*} [TopologicalSpace X] [TopologicalSpace C] [TopologicalSpace E]

/-- A continuous frame and a continuous certified coordinate recovery.
For a cyclic family, the source is the fixed jet space on one stratum.
This interface does not silently assume existence of a continuous inverse. -/
structure ContinuousJetFrame (X C E : Type*) [TopologicalSpace X]
    [TopologicalSpace C] [TopologicalSpace E] where
  frame : X × C → E
  recover : X × E → C
  continuous_frame : Continuous frame
  continuous_recover : Continuous recover
  left_inverse : ∀ x c, recover (x, frame (x, c)) = c

instance : Inhabited (ContinuousJetFrame Unit Unit Unit) where
  default :=
    { frame := fun _ => ()
      recover := fun _ => ()
      continuous_frame := continuous_const
      continuous_recover := continuous_const
      left_inverse := fun _ _ => rfl }

namespace ContinuousJetFrame

variable (F : ContinuousJetFrame X C E)

abbrev totalImage := {p : X × E // ∃ c : C, F.frame (p.1, c) = p.2}

/-- A genuine homeomorphism of the image total space over the base,
conditional only on the explicit continuous frame/recovery certificate. -/
def trivialization : X × C ≃ₜ F.totalImage where
  toFun p := ⟨(p.1, F.frame p), ⟨p.2, rfl⟩⟩
  invFun p := (p.val.1, F.recover p.val)
  left_inv p := by
    apply Prod.ext
    · rfl
    · exact F.left_inverse p.1 p.2
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · obtain ⟨c, hc⟩ := p.property
      change F.frame (p.val.1, F.recover p.val) = p.val.2
      have hh : F.recover p.val = c := by
        calc
          F.recover p.val = F.recover (p.val.1, F.frame (p.val.1, c)) := by rw [hc]
          _ = c := F.left_inverse _ _
      rw [hh, hc]
  continuous_toFun := (continuous_fst.prodMk F.continuous_frame).subtype_mk _
  continuous_invFun := (continuous_fst.prodMk F.continuous_recover).comp continuous_subtype_val

theorem trivialization_over_base (p : X × C) :
    (F.trivialization p).val.1 = p.1 := rfl

end ContinuousJetFrame

end Trivialization

end

end InfoGeometry.Canonical.EquivariantSpectralJetBundleChernWeil
