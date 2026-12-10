/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib
import InfoGeometry.Canonical.FiniteFisherRaoSquareRoot
import InfoGeometry.Canonical.SouriauHellingerSquareRootBridge
import InfoGeometry.Architecture.MatrixSymmetricConeFisherRao
import InfoGeometry.Canonical.MadelungFisherRaoSynthesisBridge

/-!
# Khesin–Misiołek–Modin Information Geometry Bridge (`arXiv:2411.03265v1`)

Constructive finite-dimensional and algebraic formalization of four core pillars
from Khesin, Misiołek, and Modin, *Information geometry of diffeomorphism groups*
(`arXiv:2411.03265v1`, Nov 2024), linked directly onto existing repository owners:

1. **Proposition 4.8 & Proposition 6.16 (`GL(n, R) → SPD_n` Descent):**
   Purely algebraic, choice-free (`[CommRing R]`) proofs of `so(n)`-orthogonality
   and `ad_{so(n)}`-invariance of `g_I(u, v) = Tr((u + uᵀ)(v + vᵀ))`, exact
   right-congruence invariance of `h_M(U, V) = Tr(M⁻¹ U M⁻¹ V)` under
   `M ↦ Aᵀ M A`, an explicit `2 × 2` noncommutativity witness, and the scaling
   link to `InfoGeometry.Architecture.MatrixSymmetricCone.fisherRaoMetric`.
2. **Theorem 5.5, Theorem 6.8, Corollaries 6.11–6.12 (Square-Root Isometry &
   Bhattacharyya / Spherical Hellinger Distance):**
   Over `StrictProbability ι` (`FiniteFisherRaoSquareRoot`), defines
   `bhattacharyyaCoeff`, relates `finiteHellingerSq = 2 - 2 * BC` to
   `SouriauHellinger.hellingerDistanceSq`, proves `0 ≤ BC ≤ 1`, defines
   `fisherRaoDist := Real.arccos BC`, proves `d_H² = 2 (1 - cos d_FR)`, and
   proves the `HasDerivAt` square-root pullback isometry to `(1/4) * fisherPair`.
3. **Theorem 6.27, Theorem 6.29, Equations (6.22)–(6.26) (Finite Madelung Kähler
   Isometry):**
   Explicit `HasDerivAt` complex differentiation of
   `ψᵢ = √(ρᵢ) * exp(i c θᵢ)` for arbitrary phase constant `c : ℝ`, exact
   Kähler/Fubini–Study pullback identity under `∑ ρ̇ᵢ = 0` and `∑ θ̇ᵢ ρᵢ = 0`,
   exact match to the Sasaki–Fisher–Rao metric (eq. 6.25) at `c = 1/2`, and a
   kernel-checked countermodel separating the `c = 1` (eq. 6.22) phase weight
   from `c = 1/2` (eq. 6.25) by a factor of `4`.
4. **Theorem 7.1, Proposition 7.5, Theorem 7.7 (`α`-Divergences, Relative-Entropy
   `∇^{(-1)}`-Hessian, & Hölder Conjugacy):**
   Proves `Real.HolderConjugate (2/(1-α)) (2/(1+α))` for `α ∈ (-1, 1)`, symmetry
   `D^{(α)}(p, q) = D^{(-α)}(q, p)` and nonnegativity `0 ≤ D^{(α)}(p, q)` via
   weighted AM–GM, and proves Proposition 7.5 unconditionally in finite
   dimension via two-stage `HasDerivAt` differentiation along `∇^{(-1)}`-geodesics
   `ρ(t) = P + t v`: `(d²/dt²) D_KL(ρ(t) ‖ μ)|_{t=0} = P.fisherPair v v`.
-/

namespace InfoGeometry.Canonical.KhesinMisiolekModinInfoGeometryBridge

open Finset Matrix
open scoped BigOperators

/-! ## Section 1: Proposition 4.8 & Proposition 6.16 (`GL(n, R) → SPD_n` Descent)
All definitions and proofs in Section 1 live outside `noncomputable section`
over an arbitrary commutative ring `R`, using zero `Classical.choice`. -/

section MatrixDescent

variable {n : Type*} [Fintype n] {R : Type*} [CommRing R]

/-- KMM eq. `(6.16)` symmetrized trace form on `Mat_n(R)`:
    `g_I(u, v) = Tr((u + uᵀ)(v + vᵀ))`. -/
def symmTraceForm (u v : Matrix n n R) : R :=
  Matrix.trace ((u + uᵀ) * (v + vᵀ))

/-- Matrix Lie commutator `[a, b] = a * b - b * a`. -/
def matBracket (a b : Matrix n n R) : Matrix n n R :=
  a * b - b * a

theorem symmTraceForm_symm (u v : Matrix n n R) :
    symmTraceForm u v = symmTraceForm v u := by
  dsimp [symmTraceForm]
  exact Matrix.trace_mul_comm (u + uᵀ) (v + vᵀ)

/-- Elements of `so(n)` (`ξᵀ = -ξ`) are left-orthogonal to every `v` under
    `symmTraceForm` (KMM §6.3: `so(n) ⊂ ker g_I`). -/
theorem symmTraceForm_eq_zero_of_skew_left (ξ v : Matrix n n R) (hξ : ξᵀ = -ξ) :
    symmTraceForm ξ v = 0 := by
  dsimp [symmTraceForm]
  rw [hξ, add_neg_cancel, Matrix.zero_mul, Matrix.trace_zero]

/-- Elements of `so(n)` (`ξᵀ = -ξ`) are right-orthogonal to every `u` under
    `symmTraceForm`. -/
theorem symmTraceForm_eq_zero_of_skew_right (u ξ : Matrix n n R) (hξ : ξᵀ = -ξ) :
    symmTraceForm u ξ = 0 := by
  rw [symmTraceForm_symm]
  exact symmTraceForm_eq_zero_of_skew_left ξ u hξ

/-- If `ξᵀ = -ξ`, then `[ξ, u]ᵀ = [ξ, uᵀ]`. -/
theorem matBracket_skew_transpose (ξ u : Matrix n n R) (hξ : ξᵀ = -ξ) :
    (matBracket ξ u)ᵀ = matBracket ξ uᵀ := by
  dsimp [matBracket]
  rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, hξ]
  simp only [Matrix.neg_mul, Matrix.mul_neg, neg_sub_neg]

/-- **KMM Proposition 6.16 (via Proposition 4.8):** For any skew `ξ` (`ξᵀ = -ξ`)
    and any `u, v : Mat_n(R)` (in particular on `upp(n) = so(n)⊥`),
    `g_I([ξ, u], v) + g_I(u, [ξ, v]) = 0`. -/
theorem symmTraceForm_skew_ad_invariant (ξ u v : Matrix n n R) (hξ : ξᵀ = -ξ) :
    symmTraceForm (matBracket ξ u) v + symmTraceForm u (matBracket ξ v) = 0 := by
  dsimp [symmTraceForm]
  have hL : matBracket ξ u + (matBracket ξ u)ᵀ = matBracket ξ (u + uᵀ) := by
    rw [matBracket_skew_transpose ξ u hξ]
    dsimp [matBracket]
    simp only [Matrix.mul_add, Matrix.add_mul]
    abel
  have hR : matBracket ξ v + (matBracket ξ v)ᵀ = matBracket ξ (v + vᵀ) := by
    rw [matBracket_skew_transpose ξ v hξ]
    dsimp [matBracket]
    simp only [Matrix.mul_add, Matrix.add_mul]
    abel
  rw [hL, hR]
  dsimp [matBracket]
  set A := u + uᵀ
  set B := v + vᵀ
  have h1 : (ξ * A - A * ξ) * B + A * (ξ * B - B * ξ) = ξ * (A * B) - (A * B) * ξ := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    abel
  rw [← Matrix.trace_add, h1, Matrix.trace_sub, Matrix.trace_mul_comm ξ (A * B), sub_self]

/-- KMM eq. `(6.14)` right-congruence action `A •_R M = Aᵀ * M * A`. -/
def glRightCongruence (A M : Matrix n n R) : Matrix n n R :=
  Aᵀ * M * A

theorem glRightCongruence_one_eq_iff_orth [DecidableEq n] (A : Matrix n n R) :
    glRightCongruence A 1 = 1 ↔ Aᵀ * A = 1 := by
  dsimp [glRightCongruence]
  rw [Matrix.mul_one]

theorem glRightCongruence_preserves_symm (A M : Matrix n n R) (hM : Mᵀ = M) :
    (glRightCongruence A M)ᵀ = glRightCongruence A M := by
  dsimp [glRightCongruence]
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hM, Matrix.mul_assoc]

/-- KMM eq. `(6.15)` invariant metric on symmetric positive matrices:
    `h_M(U, V) = Tr(M⁻¹ U M⁻¹ V)`. -/
def spdRightMetric (M_inv U V : Matrix n n R) : R :=
  Matrix.trace (M_inv * U * M_inv * V)

theorem spdRightMetric_symm (M_inv U V : Matrix n n R) :
    spdRightMetric M_inv U V = spdRightMetric M_inv V U := by
  dsimp [spdRightMetric]
  have h := Matrix.trace_mul_comm (M_inv * U) (M_inv * V)
  simp only [Matrix.mul_assoc] at h ⊢
  exact h

/-- **KMM eq. `(6.15)` Right-Congruence Invariance:**
    Under `M ↦ Aᵀ M A` with `M⁻¹ ↦ A⁻¹ M⁻¹ (Aᵀ)⁻¹` (`A * A_inv = 1`),
    `h_{Aᵀ M A}(Aᵀ U A, Aᵀ V A) = h_M(U, V)`. -/
theorem spdRightMetric_congruence_invariant [DecidableEq n]
    (A A_inv M_inv U V : Matrix n n R) (hA_right : A * A_inv = 1) :
    spdRightMetric (A_inv * M_inv * A_invᵀ)
      (glRightCongruence A U) (glRightCongruence A V) =
      spdRightMetric M_inv U V := by
  dsimp [spdRightMetric, glRightCongruence]
  have hAT : A_invᵀ * Aᵀ = (1 : Matrix n n R) := by
    rw [← Matrix.transpose_mul, hA_right, Matrix.transpose_one]
  have h_inner :
      (A_inv * M_inv * A_invᵀ) * (Aᵀ * U * A) *
        (A_inv * M_inv * A_invᵀ) * (Aᵀ * V * A) =
      A_inv * (M_inv * U * M_inv * V) * A := by
    calc
      (A_inv * M_inv * A_invᵀ) * (Aᵀ * U * A) *
          (A_inv * M_inv * A_invᵀ) * (Aᵀ * V * A)
          = A_inv * M_inv * (A_invᵀ * Aᵀ) * U * (A * A_inv) * M_inv *
              (A_invᵀ * Aᵀ) * V * A := by
            simp only [Matrix.mul_assoc]
      _ = A_inv * M_inv * 1 * U * 1 * M_inv * 1 * V * A := by
            rw [hAT, hA_right]
      _ = A_inv * (M_inv * U * M_inv * V) * A := by
            simp only [Matrix.mul_one, Matrix.mul_assoc]
  rw [h_inner, Matrix.trace_mul_comm]
  have h_id : A * (A_inv * (M_inv * U * M_inv * V)) = M_inv * U * M_inv * V := by
    rw [← Matrix.mul_assoc, hA_right, Matrix.one_mul]
  rw [h_id]

/-- Explicit `2 × 2` skew generator `J ∈ so(2, ℤ)` showing genuinely non-abelian
    adjoint action in `symmTraceForm_skew_ad_invariant`. -/
def skewJ2 : Matrix (Fin 2) (Fin 2) ℤ :=
  !![0, 1; -1, 0]

/-- Explicit `2 × 2` symmetric diagonal matrix `E₁₁`. -/
def diagE11 : Matrix (Fin 2) (Fin 2) ℤ :=
  !![1, 0; 0, 0]

theorem skewJ2_is_skew : skewJ2ᵀ = -skewJ2 := by
  decide

theorem skewJ2_diagE11_noncomm : matBracket skewJ2 diagE11 ≠ 0 := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  revert h01
  decide

end MatrixDescent

noncomputable section

section MatrixBridge

variable {n : Type*} [Fintype n]

/-- Link between right congruence `Aᵀ * M * A` and `MatrixSymmetricCone.congruenceAction`. -/
theorem glRightCongruence_eq_congruenceAction_transpose [DecidableEq n] (A M : Matrix n n ℝ) :
    glRightCongruence A M =
      InfoGeometry.Architecture.MatrixSymmetricCone.congruenceAction Aᵀ M := by
  dsimp [glRightCongruence, InfoGeometry.Architecture.MatrixSymmetricCone.congruenceAction]
  rw [Matrix.transpose_transpose]

/-- Link between KMM `spdRightMetric` (`Tr(M⁻¹ U M⁻¹ V)`) and
    `MatrixSymmetricCone.fisherRaoMetric` (`(1/2) Tr(S⁻¹ X S⁻¹ Y)`). -/
theorem spdRightMetric_eq_two_fisherRaoMetric (M_inv U V : Matrix n n ℝ) :
    spdRightMetric M_inv U V =
      2 * InfoGeometry.Architecture.MatrixSymmetricCone.fisherRaoMetric M_inv U V := by
  dsimp [spdRightMetric, InfoGeometry.Architecture.MatrixSymmetricCone.fisherRaoMetric]
  rw [← mul_assoc]
  norm_num

/-- At `M = I`, symmetric elements `U, V` satisfy
    `symmTraceForm U V = 8 * MatrixSymmetricCone.fisherRaoMetric 1 U V`. -/
theorem symmTraceForm_eq_eight_fisherRaoMetric_at_id [DecidableEq n]
    (U V : Matrix n n ℝ) (hU : Uᵀ = U) (hV : Vᵀ = V) :
    symmTraceForm U V =
      8 * InfoGeometry.Architecture.MatrixSymmetricCone.fisherRaoMetric 1 U V := by
  dsimp [symmTraceForm]
  rw [hU, hV, InfoGeometry.Architecture.MatrixSymmetricCone.fisherRaoMetric_at_identity]
  have hadd : (U + U) * (V + V) = (4 : ℝ) • (U * V) := by
    have h2u : U + U = (2 : ℝ) • U := by rw [two_smul]
    have h2v : V + V = (2 : ℝ) • V := by rw [two_smul]
    rw [h2u, h2v, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
    norm_num
  rw [hadd, Matrix.trace_smul, smul_eq_mul, ← mul_assoc]
  norm_num

end MatrixBridge

/-! ## Section 2: Theorem 5.5, Theorem 6.8 & Corollaries 6.11–6.12
Finite-space square-root isometry, Bhattacharyya coefficient, and the
Fisher–Rao geodesic distance vs. Hellinger chordal distance. -/

section FiniteSquareRootIsometry

open InfoGeometry.Canonical.FiniteFisherRaoSquareRoot

variable {ι : Type*} [Fintype ι]

/-- Bhattacharyya / Hellinger inner product `BC(P, Q) = ∑ᵢ √(Pᵢ) √(Qᵢ)`. -/
def bhattacharyyaCoeff (P Q : StrictProbability ι) : ℝ :=
  ∑ i : ι, Real.sqrt (P.probability i) * Real.sqrt (Q.probability i)

/-- Finite Hellinger squared chordal distance `d_H²(P, Q) = ∑ᵢ (√(Pᵢ) - √(Qᵢ))²`. -/
def finiteHellingerSq (P Q : StrictProbability ι) : ℝ :=
  ∑ i : ι, (Real.sqrt (P.probability i) - Real.sqrt (Q.probability i)) ^ 2

theorem finiteHellingerSq_eq_souriau {m : ℕ} (P Q : StrictProbability (Fin m)) :
    finiteHellingerSq P Q =
      SouriauHellinger.hellingerDistanceSq P.probability Q.probability :=
  rfl

theorem bhattacharyyaCoeff_symm (P Q : StrictProbability ι) :
    bhattacharyyaCoeff P Q = bhattacharyyaCoeff Q P := by
  dsimp [bhattacharyyaCoeff]
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem bhattacharyyaCoeff_self (P : StrictProbability ι) :
    bhattacharyyaCoeff P P = 1 := by
  dsimp [bhattacharyyaCoeff]
  have hterm : (fun i => Real.sqrt (P.probability i) * Real.sqrt (P.probability i)) =
      P.probability := by
    ext i
    exact Real.mul_self_sqrt (P.probability_pos i).le
  rw [hterm, P.sum_probability]

theorem bhattacharyyaCoeff_nonneg (P Q : StrictProbability ι) :
    0 ≤ bhattacharyyaCoeff P Q := by
  dsimp [bhattacharyyaCoeff]
  exact Finset.sum_nonneg fun i _ =>
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

theorem finiteHellingerSq_nonneg (P Q : StrictProbability ι) :
    0 ≤ finiteHellingerSq P Q := by
  dsimp [finiteHellingerSq]
  exact Finset.sum_nonneg fun i _ => sq_nonneg _

/-- Exact identity `d_H²(P, Q) = 2 - 2 · BC(P, Q)` on the unit sphere. -/
theorem finiteHellingerSq_eq_two_sub_two_bhattacharyya (P Q : StrictProbability ι) :
    finiteHellingerSq P Q = 2 - 2 * bhattacharyyaCoeff P Q := by
  have hexpand : finiteHellingerSq P Q =
      ∑ i : ι, (P.probability i + Q.probability i -
        2 * (Real.sqrt (P.probability i) * Real.sqrt (Q.probability i))) := by
    dsimp [finiteHellingerSq]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hp : (Real.sqrt (P.probability i)) ^ 2 = P.probability i :=
      Real.sq_sqrt (P.probability_pos i).le
    have hq : (Real.sqrt (Q.probability i)) ^ 2 = Q.probability i :=
      Real.sq_sqrt (Q.probability_pos i).le
    calc
      (Real.sqrt (P.probability i) - Real.sqrt (Q.probability i)) ^ 2
          = (Real.sqrt (P.probability i)) ^ 2 + (Real.sqrt (Q.probability i)) ^ 2 -
              2 * (Real.sqrt (P.probability i) * Real.sqrt (Q.probability i)) := by ring
      _ = P.probability i + Q.probability i -
              2 * (Real.sqrt (P.probability i) * Real.sqrt (Q.probability i)) := by rw [hp, hq]
  rw [hexpand, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    P.sum_probability, Q.sum_probability]
  dsimp [bhattacharyyaCoeff]
  ring

theorem bhattacharyyaCoeff_le_one (P Q : StrictProbability ι) :
    bhattacharyyaCoeff P Q ≤ 1 := by
  have h1 := finiteHellingerSq_nonneg P Q
  rw [finiteHellingerSq_eq_two_sub_two_bhattacharyya] at h1
  linarith

/-- **KMM Theorem 6.8 (Spherical Fisher–Rao Geodesic Distance):**
    `d_FR(P, Q) = arccos(∑ᵢ √(Pᵢ) √(Qᵢ))`. -/
def fisherRaoDist (P Q : StrictProbability ι) : ℝ :=
  Real.arccos (bhattacharyyaCoeff P Q)

theorem fisherRaoDist_nonneg (P Q : StrictProbability ι) :
    0 ≤ fisherRaoDist P Q :=
  Real.arccos_nonneg _

theorem fisherRaoDist_le_pi_div_two (P Q : StrictProbability ι) :
    fisherRaoDist P Q ≤ Real.pi / 2 := by
  dsimp [fisherRaoDist]
  exact Real.arccos_le_pi_div_two.2 (bhattacharyyaCoeff_nonneg P Q)

theorem fisherRaoDist_self (P : StrictProbability ι) :
    fisherRaoDist P P = 0 := by
  dsimp [fisherRaoDist]
  rw [bhattacharyyaCoeff_self, Real.arccos_one]

theorem fisherRaoDist_symm (P Q : StrictProbability ι) :
    fisherRaoDist P Q = fisherRaoDist Q P := by
  dsimp [fisherRaoDist]
  rw [bhattacharyyaCoeff_symm]

theorem cos_fisherRaoDist (P Q : StrictProbability ι) :
    Real.cos (fisherRaoDist P Q) = bhattacharyyaCoeff P Q := by
  dsimp [fisherRaoDist]
  exact Real.cos_arccos
    (le_trans (by norm_num) (bhattacharyyaCoeff_nonneg P Q))
    (bhattacharyyaCoeff_le_one P Q)

/-- **KMM Corollary 6.12 (Spherical Law of Chords):**
    `d_H²(P, Q) = 2 (1 - cos d_FR(P, Q))`. -/
theorem finiteHellingerSq_eq_two_sub_two_cos_fisherRaoDist (P Q : StrictProbability ι) :
    finiteHellingerSq P Q = 2 - 2 * Real.cos (fisherRaoDist P Q) := by
  rw [cos_fisherRaoDist]
  exact finiteHellingerSq_eq_two_sub_two_bhattacharyya P Q

/-- Coordinate `HasDerivAt` of `t ↦ √(p t i)` at `t₀` where `p t₀ i = P.probability i`. -/
theorem hasDerivAt_sqrt_coord
    (P : StrictProbability ι) (p : ℝ → ι → ℝ) (p' : ι → ℝ) (t₀ : ℝ)
    (hp0 : ∀ i, p t₀ i = P.probability i)
    (hp : ∀ i, HasDerivAt (fun t => p t i) (p' i) t₀) (i : ι) :
    HasDerivAt (fun t => Real.sqrt (p t i))
      (p' i / (2 * Real.sqrt (P.probability i))) t₀ := by
  have hne : p t₀ i ≠ 0 := by
    rw [hp0 i]
    exact ne_of_gt (P.probability_pos i)
  have hsqrt := (Real.hasDerivAt_sqrt hne).comp t₀ (hp i)
  have hval : (1 / (2 * Real.sqrt (p t₀ i))) * p' i =
      p' i / (2 * Real.sqrt (P.probability i)) := by
    rw [hp0 i]
    ring
  simpa only [Function.comp_def, hval] using hsqrt

/-- **KMM Theorem 5.5 (Finite-Space Square-Root Pullback Isometry):**
    The Euclidean inner product of derivatives `(d/dt √pᵢ)` equals `(1/4)` of
    the Fisher–Rao pairing `P.fisherPair p' q'`, matching `P.twoSqrtDifferential`. -/
theorem sqrt_pullback_inner_eq_quarter_fisherPair
    (P : StrictProbability ι) (p' q' : ι → ℝ) :
    (∑ i : ι, (p' i / (2 * Real.sqrt (P.probability i))) *
        (q' i / (2 * Real.sqrt (P.probability i)))) =
      (1 / 4 : ℝ) * P.fisherPair p' q' := by
  dsimp [StrictProbability.fisherPair]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hsq : Real.sqrt (P.probability i) * Real.sqrt (P.probability i) = P.probability i :=
    Real.mul_self_sqrt (P.probability_pos i).le
  calc
    (p' i / (2 * Real.sqrt (P.probability i))) *
        (q' i / (2 * Real.sqrt (P.probability i)))
        = (p' i * q' i) /
            (4 * (Real.sqrt (P.probability i) * Real.sqrt (P.probability i))) := by ring
    _ = (p' i * q' i) / (4 * P.probability i) := by rw [hsq]
    _ = (1 / 4 : ℝ) * (p' i * q' i / P.probability i) := by ring

theorem twoSqrt_pullback_eq_finiteFisherRao (P : StrictProbability ι) (p' q' : ι → ℝ) :
    4 * (∑ i : ι, (p' i / (2 * Real.sqrt (P.probability i))) *
        (q' i / (2 * Real.sqrt (P.probability i)))) =
      P.euclideanPair (P.twoSqrtDifferential p') (P.twoSqrtDifferential q') := by
  rw [sqrt_pullback_inner_eq_quarter_fisherPair,
    StrictProbability.euclideanPair_twoSqrtDifferential]
  ring

end FiniteSquareRootIsometry

/-! ## Section 3: Theorem 6.27, Theorem 6.29 & Equations (6.22)–(6.26)
Finite-space Madelung Kähler isometry between the Sasaki–Fisher–Rao metric
on `T* Dens_+(ι)` and the Fubini–Study metric on `P(ℂ^ι)`. -/

section MadelungKahlerIsometry

open InfoGeometry.Canonical.FiniteFisherRaoSquareRoot

section PointwiseWaveDeriv

variable {ι : Type*}

/-- Parametric Madelung transform `Φ_c(ρ, θ)ᵢ = √(ρᵢ) * exp(i c θᵢ)`.
    - `c = 1/2` gives the exact `1/4`-normalized Sasaki–Fisher–Rao pullback (eq. 6.25).
    - `c = 1` is the literal formula in eq. (6.22). -/
def madelungWave (c : ℝ) (ρ θ : ι → ℝ) : ι → ℂ :=
  fun i => (Real.sqrt (ρ i) : ℂ) * Complex.exp (Complex.I * ((c * θ i : ℝ) : ℂ))

/-- Explicit complex tangent vector along `t ↦ madelungWave c (ρ t) (θ t)`. -/
def madelungWaveDeriv (c : ℝ) (ρ ρ' θ θ' : ι → ℝ) : ι → ℂ :=
  fun i =>
    (((ρ' i / (2 * Real.sqrt (ρ i)) : ℝ) : ℂ) +
        Complex.I * ((c * θ' i * Real.sqrt (ρ i) : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((c * θ i : ℝ) : ℂ))

private lemma hasDerivAt_ofReal_comp {f : ℝ → ℝ} {f' t₀ : ℝ}
    (hf : HasDerivAt f f' t₀) :
    HasDerivAt (fun t => (f t : ℂ)) (f' : ℂ) t₀ := by
  have h := Complex.ofRealCLM.hasDerivAt.scomp t₀ hf
  simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.real_smul, mul_one,
    Complex.ofReal_one] using h

/-- Explicit `HasDerivAt` for the complex Madelung wave `t ↦ √(ρ t i) * exp(I * c * θ t i)`. -/
theorem hasDerivAt_madelungWave
    (c : ℝ) (ρ ρ' θ θ' : ℝ → ι → ℝ) (t₀ : ℝ)
    (hρ_pos : ∀ i, 0 < ρ t₀ i)
    (hρ_deriv : ∀ i, HasDerivAt (fun t => ρ t i) (ρ' t₀ i) t₀)
    (hθ_deriv : ∀ i, HasDerivAt (fun t => θ t i) (θ' t₀ i) t₀) (i : ι) :
    HasDerivAt (fun t => madelungWave c (ρ t) (θ t) i)
      (madelungWaveDeriv c (ρ t₀) (ρ' t₀) (θ t₀) (θ' t₀) i) t₀ := by
  have hsqrt : HasDerivAt (fun t => Real.sqrt (ρ t i))
      (ρ' t₀ i / (2 * Real.sqrt (ρ t₀ i))) t₀ := by
    have h0 := (Real.hasDerivAt_sqrt (ne_of_gt (hρ_pos i))).comp t₀ (hρ_deriv i)
    have hval : (1 / (2 * Real.sqrt (ρ t₀ i))) * ρ' t₀ i =
        ρ' t₀ i / (2 * Real.sqrt (ρ t₀ i)) := by ring
    simpa only [Function.comp_def, hval] using h0
  have hsqrtC := hasDerivAt_ofReal_comp hsqrt
  have hphaseR : HasDerivAt (fun t => c * θ t i) (c * θ' t₀ i) t₀ :=
    (hθ_deriv i).const_mul c
  have hphaseC := hasDerivAt_ofReal_comp hphaseR
  have hiθ : HasDerivAt (fun t => Complex.I * ((c * θ t i : ℝ) : ℂ))
      (Complex.I * ((c * θ' t₀ i : ℝ) : ℂ)) t₀ :=
    hphaseC.const_mul Complex.I
  have hexp : HasDerivAt (fun t => Complex.exp (Complex.I * ((c * θ t i : ℝ) : ℂ)))
      (Complex.exp (Complex.I * ((c * θ t₀ i : ℝ) : ℂ)) *
        (Complex.I * ((c * θ' t₀ i : ℝ) : ℂ))) t₀ :=
    hiθ.cexp
  have hmul := hsqrtC.mul hexp
  dsimp [madelungWave, madelungWaveDeriv]
  convert hmul using 1
  push_cast
  ring

end PointwiseWaveDeriv

variable {ι : Type*} [Fintype ι]

/-- Complex Hermitian inner product `⟨ψ, φ⟩ = ∑ᵢ conj(ψᵢ) * φᵢ`. -/
def complexInner (ψ φ : ι → ℂ) : ℂ :=
  ∑ i : ι, starRingEnd ℂ (ψ i) * φ i

/-- Squared Euclidean norm on `ℂ^ι`: `‖ψ‖² = ∑ᵢ normSq(ψᵢ)`. -/
def complexNormSq (ψ : ι → ℂ) : ℝ :=
  ∑ i : ι, Complex.normSq (ψ i)

/-- Fubini–Study quadratic form at `ψ ≠ 0`:
    `FS_ψ(v, v) = ‖v‖² / ‖ψ‖² - |⟨ψ, v⟩|² / ‖ψ‖⁴`. -/
def fubiniStudyQuad (ψ v : ι → ℂ) : ℝ :=
  complexNormSq v / complexNormSq ψ -
    Complex.normSq (complexInner ψ v) / (complexNormSq ψ) ^ 2

/-- KMM eq. `(6.25)` Sasaki–Fisher–Rao metric on `(ρ', θ')` at `P`:
    `(1/4) ∑ᵢ ((ρ'ᵢ / Pᵢ)² + θ'ᵢ²) Pᵢ`. -/
def sasakiFisherRaoQuad (P : StrictProbability ι) (ρ' θ' : ι → ℝ) : ℝ :=
  (1 / 4 : ℝ) * ∑ i : ι, ((ρ' i / P.probability i) ^ 2 + (θ' i) ^ 2) * P.probability i

private lemma normSq_exp_I_ofReal (x : ℝ) :
    Complex.normSq (Complex.exp (Complex.I * (x : ℂ))) = 1 := by
  rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_I_mul_ofReal, one_pow]

private lemma conj_mul_exp_I_ofReal (x : ℝ) :
    starRingEnd ℂ (Complex.exp (Complex.I * (x : ℂ))) *
      Complex.exp (Complex.I * (x : ℂ)) = 1 := by
  rw [← Complex.normSq_eq_conj_mul_self, normSq_exp_I_ofReal]
  norm_num

theorem madelungWave_normSq_eq_one (c : ℝ) (P : StrictProbability ι) (θ : ι → ℝ) :
    complexNormSq (madelungWave c P.probability θ) = 1 := by
  dsimp [complexNormSq, madelungWave]
  have hterm : (fun i : ι =>
      Complex.normSq ((Real.sqrt (P.probability i) : ℂ) *
        Complex.exp (Complex.I * ((c * θ i : ℝ) : ℂ)))) = P.probability := by
    ext i
    rw [Complex.normSq_mul, Complex.normSq_ofReal, Real.mul_self_sqrt (P.probability_pos i).le,
      normSq_exp_I_ofReal (c * θ i), mul_one]
  rw [hterm, P.sum_probability]

theorem madelungWave_inner_deriv_eq (c : ℝ) (P : StrictProbability ι) (ρ' θ θ' : ι → ℝ) :
    complexInner (madelungWave c P.probability θ)
        (madelungWaveDeriv c P.probability ρ' θ θ') =
      (((1 / 2 : ℝ) * ∑ i : ι, ρ' i : ℝ) : ℂ) +
        Complex.I * ((c * ∑ i : ι, θ' i * P.probability i : ℝ) : ℂ) := by
  dsimp [complexInner, madelungWave, madelungWaveDeriv]
  have hterm : ∀ i : ι,
      starRingEnd ℂ ((Real.sqrt (P.probability i) : ℂ) *
          Complex.exp (Complex.I * ((c * θ i : ℝ) : ℂ))) *
        ((((ρ' i / (2 * Real.sqrt (P.probability i)) : ℝ) : ℂ) +
            Complex.I * ((c * θ' i * Real.sqrt (P.probability i) : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((c * θ i : ℝ) : ℂ))) =
        ((1 / 2 : ℝ) * ρ' i : ℂ) + Complex.I * ((c * (θ' i * P.probability i) : ℝ) : ℂ) := by
    intro i
    have hsqrt_ne : Real.sqrt (P.probability i) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.2 (P.probability_pos i))
    have hsq : Real.sqrt (P.probability i) * Real.sqrt (P.probability i) = P.probability i :=
      Real.mul_self_sqrt (P.probability_pos i).le
    rw [map_mul, Complex.conj_ofReal]
    have hunit : starRingEnd ℂ (Complex.exp (Complex.I * ((c * θ i : ℝ) : ℂ))) *
        Complex.exp (Complex.I * ((c * θ i : ℝ) : ℂ)) = 1 :=
      conj_mul_exp_I_ofReal (c * θ i)
    calc
      (Real.sqrt (P.probability i) : ℂ) *
          starRingEnd ℂ (Complex.exp (Complex.I * ((c * θ i : ℝ) : ℂ))) *
          ((((ρ' i / (2 * Real.sqrt (P.probability i)) : ℝ) : ℂ) +
              Complex.I * ((c * θ' i * Real.sqrt (P.probability i) : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((c * θ i : ℝ) : ℂ)))
          = (Real.sqrt (P.probability i) : ℂ) *
              (((ρ' i / (2 * Real.sqrt (P.probability i)) : ℝ) : ℂ) +
                Complex.I * ((c * θ' i * Real.sqrt (P.probability i) : ℝ) : ℂ)) *
              (starRingEnd ℂ (Complex.exp (Complex.I * ((c * θ i : ℝ) : ℂ))) *
                Complex.exp (Complex.I * ((c * θ i : ℝ) : ℂ))) := by ring
      _ = ((Real.sqrt (P.probability i) * (ρ' i / (2 * Real.sqrt (P.probability i))) : ℝ) : ℂ) +
            Complex.I * ((c * θ' i * (Real.sqrt (P.probability i) *
              Real.sqrt (P.probability i)) : ℝ) : ℂ) := by
            rw [hunit, mul_one]
            push_cast
            ring
      _ = ((1 / 2 : ℝ) * ρ' i : ℂ) +
            Complex.I * ((c * (θ' i * P.probability i) : ℝ) : ℂ) := by
            congr 1
            · have hr : Real.sqrt (P.probability i) *
                  (ρ' i / (2 * Real.sqrt (P.probability i))) = (1 / 2 : ℝ) * ρ' i := by
                field_simp [hsqrt_ne]
              rw [hr]
              push_cast
              ring
            · rw [hsq]
              push_cast
              ring
  simp_rw [hterm, Finset.sum_add_distrib]
  push_cast
  simp only [← Finset.mul_sum]

/-- Under the probability tangent condition `∑ᵢ ρ'ᵢ = 0` and horizontal gauge
    `∑ᵢ θ'ᵢ Pᵢ = 0` (KMM eq. 6.24), `madelungWaveDeriv` is Hermitian-orthogonal
    to `madelungWave`. -/
theorem madelungWave_inner_deriv_eq_zero (c : ℝ) (P : StrictProbability ι)
    (ρ' θ θ' : ι → ℝ) (hρ' : ∑ i : ι, ρ' i = 0)
    (hθ' : ∑ i : ι, θ' i * P.probability i = 0) :
    complexInner (madelungWave c P.probability θ)
      (madelungWaveDeriv c P.probability ρ' θ θ') = 0 := by
  rw [madelungWave_inner_deriv_eq, hρ', hθ']
  simp

theorem madelungWaveDeriv_normSq_eq (c : ℝ) (P : StrictProbability ι) (ρ' θ θ' : ι → ℝ) :
    complexNormSq (madelungWaveDeriv c P.probability ρ' θ θ') =
      (1 / 4 : ℝ) * P.fisherPair ρ' ρ' + c ^ 2 * ∑ i : ι, (θ' i) ^ 2 * P.probability i := by
  dsimp [complexNormSq, madelungWaveDeriv, StrictProbability.fisherPair]
  have hterm : ∀ i : ι,
      Complex.normSq
          ((((ρ' i / (2 * Real.sqrt (P.probability i)) : ℝ) : ℂ) +
              Complex.I * ((c * θ' i * Real.sqrt (P.probability i) : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((c * θ i : ℝ) : ℂ))) =
        (1 / 4 : ℝ) * (ρ' i * ρ' i / P.probability i) + c ^ 2 * ((θ' i) ^ 2 * P.probability i) := by
    intro i
    have hsq : Real.sqrt (P.probability i) * Real.sqrt (P.probability i) = P.probability i :=
      Real.mul_self_sqrt (P.probability_pos i).le
    rw [Complex.normSq_mul, normSq_exp_I_ofReal (c * θ i), mul_one]
    have hre_im : ((ρ' i / (2 * Real.sqrt (P.probability i)) : ℝ) : ℂ) +
          Complex.I * ((c * θ' i * Real.sqrt (P.probability i) : ℝ) : ℂ) =
        (ρ' i / (2 * Real.sqrt (P.probability i)) : ℝ) +
          (c * θ' i * Real.sqrt (P.probability i) : ℝ) * Complex.I := by
      rw [mul_comm Complex.I]
    rw [hre_im, Complex.normSq_add_mul_I]
    have hfirst : (ρ' i / (2 * Real.sqrt (P.probability i))) ^ 2 =
        (1 / 4 : ℝ) * (ρ' i * ρ' i / P.probability i) := by
      calc
        (ρ' i / (2 * Real.sqrt (P.probability i))) ^ 2
            = (ρ' i * ρ' i) / (4 * (Real.sqrt (P.probability i) * Real.sqrt (P.probability i))) := by
              ring
        _ = (ρ' i * ρ' i) / (4 * P.probability i) := by rw [hsq]
        _ = (1 / 4 : ℝ) * (ρ' i * ρ' i / P.probability i) := by ring
    have hsecond : (c * θ' i * Real.sqrt (P.probability i)) ^ 2 =
        c ^ 2 * ((θ' i) ^ 2 * P.probability i) := by
      calc
        (c * θ' i * Real.sqrt (P.probability i)) ^ 2
            = c ^ 2 * ((θ' i) ^ 2 * (Real.sqrt (P.probability i) * Real.sqrt (P.probability i))) := by
              ring
        _ = c ^ 2 * ((θ' i) ^ 2 * P.probability i) := by rw [hsq]
    rw [hfirst, hsecond]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- **General Finite-Space Madelung Fubini–Study Pullback (for any phase constant `c : ℝ`):**
    Under `∑ᵢ ρ'ᵢ = 0` and `∑ᵢ θ'ᵢ Pᵢ = 0`,
    `FS(Φ_c(P, θ), dΦ_c(ρ', θ')) = (1/4) FR_P(ρ', ρ') + c² ∑ᵢ θ'ᵢ² Pᵢ`. -/
theorem fubiniStudy_madelung_general (c : ℝ) (P : StrictProbability ι)
    (ρ' θ θ' : ι → ℝ) (hρ' : ∑ i : ι, ρ' i = 0)
    (hθ' : ∑ i : ι, θ' i * P.probability i = 0) :
    fubiniStudyQuad (madelungWave c P.probability θ)
        (madelungWaveDeriv c P.probability ρ' θ θ') =
      (1 / 4 : ℝ) * P.fisherPair ρ' ρ' + c ^ 2 * ∑ i : ι, (θ' i) ^ 2 * P.probability i := by
  dsimp [fubiniStudyQuad]
  rw [madelungWave_normSq_eq_one, madelungWave_inner_deriv_eq_zero c P ρ' θ θ' hρ' hθ',
    Complex.normSq_zero, madelungWaveDeriv_normSq_eq]
  ring

/-- **KMM Theorem 6.27 / eq. (6.25) Exact Finite-Space Madelung Kähler Isometry:**
    With phase factor `c = 1/2` (`ψᵢ = √(Pᵢ) exp(i θᵢ / 2)`), the Fubini–Study pullback
    equals the Sasaki–Fisher–Rao metric `(1/4) ∑ᵢ ((ρ'ᵢ/Pᵢ)² + θ'ᵢ²) Pᵢ` identically. -/
theorem fubiniStudy_madelung_half_eq_sasakiFisherRao (P : StrictProbability ι)
    (ρ' θ θ' : ι → ℝ) (hρ' : ∑ i : ι, ρ' i = 0)
    (hθ' : ∑ i : ι, θ' i * P.probability i = 0) :
    fubiniStudyQuad (madelungWave (1 / 2) P.probability θ)
        (madelungWaveDeriv (1 / 2) P.probability ρ' θ θ') =
      sasakiFisherRaoQuad P ρ' θ' := by
  rw [fubiniStudy_madelung_general (1 / 2) P ρ' θ θ' hρ' hθ']
  dsimp [sasakiFisherRaoQuad, StrictProbability.fisherPair]
  have hterm : ∀ i : ι,
      ((ρ' i / P.probability i) ^ 2 + (θ' i) ^ 2) * P.probability i =
        ρ' i * ρ' i / P.probability i + (θ' i) ^ 2 * P.probability i := by
    intro i
    have hpos : P.probability i ≠ 0 := ne_of_gt (P.probability_pos i)
    field_simp [hpos]
  simp_rw [hterm, Finset.sum_add_distrib]
  ring

/-- With literal `c = 1` from KMM eq. `(6.22)` (`ψᵢ = √(Pᵢ) exp(i θᵢ)`),
    the Fubini–Study pullback gives weight `1` on the phase term `∑ᵢ θ'ᵢ² Pᵢ`
    vs `1/4` in `sasakiFisherRaoQuad`. -/
theorem fubiniStudy_madelung_unit_phase (P : StrictProbability ι)
    (ρ' θ θ' : ι → ℝ) (hρ' : ∑ i : ι, ρ' i = 0)
    (hθ' : ∑ i : ι, θ' i * P.probability i = 0) :
    fubiniStudyQuad (madelungWave 1 P.probability θ)
        (madelungWaveDeriv 1 P.probability ρ' θ θ') =
      sasakiFisherRaoQuad P ρ' θ' + (3 / 4 : ℝ) * ∑ i : ι, (θ' i) ^ 2 * P.probability i := by
  rw [fubiniStudy_madelung_general 1 P ρ' θ θ' hρ' hθ']
  dsimp [sasakiFisherRaoQuad, StrictProbability.fisherPair]
  have hterm : ∀ i : ι,
      ((ρ' i / P.probability i) ^ 2 + (θ' i) ^ 2) * P.probability i =
        ρ' i * ρ' i / P.probability i + (θ' i) ^ 2 * P.probability i := by
    intro i
    have hpos : P.probability i ≠ 0 := ne_of_gt (P.probability_pos i)
    field_simp [hpos]
  simp_rw [hterm, Finset.sum_add_distrib]
  ring

/-- **Kernel-checked Countermodel (`[countermodel_found]`):**
    Literal KMM eq. `(6.22)` (`c = 1`) does NOT pull back to KMM eq. `(6.25)` (`1/4` phase
    coefficient) without either rescaling `θ ↦ θ / 2` or scaling the Fubini–Study metric
    by a phase-relative factor of `4`. Demonstrated on the uniform `Fin 2` distribution with
    `ρ' = 0` and `θ' = (1, -1)`: `FS(Φ₁) = 1 ≠ 1/4 = sasakiFisherRaoQuad`. -/
theorem fubiniStudy_madelung_unit_phase_counterexample_ne_sasaki :
    let P : StrictProbability (Fin 2) :=
      { probability := fun _ => 1 / 2
        probability_pos := fun _ => by norm_num
        sum_probability := by norm_num }
    let ρ' : Fin 2 → ℝ := fun _ => 0
    let θ : Fin 2 → ℝ := fun _ => 0
    let θ' : Fin 2 → ℝ := fun i => if i = 0 then 1 else -1
    fubiniStudyQuad (madelungWave 1 P.probability θ)
        (madelungWaveDeriv 1 P.probability ρ' θ θ') = 1 ∧
      sasakiFisherRaoQuad P ρ' θ' = 1 / 4 ∧
      fubiniStudyQuad (madelungWave 1 P.probability θ)
          (madelungWaveDeriv 1 P.probability ρ' θ θ') ≠
        sasakiFisherRaoQuad P ρ' θ' := by
  intro P ρ' θ θ'
  have hρ' : ∑ i : Fin 2, ρ' i = 0 := by norm_num [ρ']
  have hθ' : ∑ i : Fin 2, θ' i * P.probability i = 0 := by
    norm_num [Fin.sum_univ_two, θ', P]
  have hfs := fubiniStudy_madelung_unit_phase P ρ' θ θ' hρ' hθ'
  have hsfr : sasakiFisherRaoQuad P ρ' θ' = 1 / 4 := by
    norm_num [sasakiFisherRaoQuad, Fin.sum_univ_two, P, ρ', θ']
  have hsumθ : ∑ i : Fin 2, (θ' i) ^ 2 * P.probability i = 1 := by
    norm_num [Fin.sum_univ_two, P, θ']
  have h1 : fubiniStudyQuad (madelungWave 1 P.probability θ)
      (madelungWaveDeriv 1 P.probability ρ' θ θ') = 1 := by
    rw [hfs, hsfr, hsumθ]
    norm_num
  refine ⟨h1, hsfr, ?_⟩
  rw [h1, hsfr]
  norm_num

/-- Zero-phase restriction (`θ' = 0`) connects `madelungWaveDeriv` back to
    `MadelungFisherRaoSynthesisBridge.madelung_fisher_rao_line_element`. -/
theorem madelung_zero_phase_bridges_synthesis
    (P : StrictProbability ι) (ρ' θ : ι → ℝ)
    (hρ' : ∑ i : ι, ρ' i = 0) :
    4 * fubiniStudyQuad (madelungWave (1 / 2) P.probability θ)
        (madelungWaveDeriv (1 / 2) P.probability ρ' θ (fun _ => 0)) =
      P.fisherPair ρ' ρ' ∧
    ∀ i, ρ' i * ρ' i / (Real.sqrt (P.probability i) * Real.sqrt (P.probability i)) =
      4 * ((ρ' i / (2 * Real.sqrt (P.probability i))) *
        (ρ' i / (2 * Real.sqrt (P.probability i)))) := by
  have hθ0 : ∑ i : ι, (0 : ℝ) * P.probability i = 0 := by simp
  constructor
  · rw [fubiniStudy_madelung_half_eq_sasakiFisherRao P ρ' θ (fun _ => 0) hρ' hθ0]
    dsimp [sasakiFisherRaoQuad, StrictProbability.fisherPair]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    have hterm : ∀ i : ι, (ρ' i / P.probability i) ^ 2 * P.probability i =
        ρ' i * ρ' i / P.probability i := by
      intro i
      have hpos : P.probability i ≠ 0 := ne_of_gt (P.probability_pos i)
      field_simp [hpos]
    simp_rw [hterm]
    ring
  · intro i
    exact InfoGeometry.Canonical.MadelungFisherRaoSynthesisBridge.madelung_fisher_rao_line_element
      (Real.sqrt (P.probability i)) (ρ' i / (2 * Real.sqrt (P.probability i))) (ρ' i)
      (Real.sqrt_pos.2 (P.probability_pos i))
      (by
        have hs : Real.sqrt (P.probability i) ≠ 0 :=
          ne_of_gt (Real.sqrt_pos.2 (P.probability_pos i))
        field_simp [hs])

end MadelungKahlerIsometry

/-! ## Section 4: Theorem 7.1, Proposition 7.5 & Theorem 7.7
`α`-Divergences, `L^p/L^q` Hölder duality, and the `∇^{(-1)}`-Hessian of
relative entropy recovering the Fisher–Rao metric. -/

section AlphaDivergenceAndRelativeEntropyHessian

open InfoGeometry.Canonical.FiniteFisherRaoSquareRoot

variable {ι : Type*} [Fintype ι]

/-- Conjugate Lebesgue exponent `p(α) = 2 / (1 - α)` (KMM Theorem 7.7). -/
def holderP (α : ℝ) : ℝ := 2 / (1 - α)

/-- Dual conjugate exponent `q(α) = 2 / (1 + α) = p(-α)`. -/
def holderQ (α : ℝ) : ℝ := 2 / (1 + α)

theorem holderP_neg_eq_holderQ (α : ℝ) : holderP (-α) = holderQ α := by
  dsimp [holderP, holderQ]
  ring

theorem holderQ_neg_eq_holderP (α : ℝ) : holderQ (-α) = holderP α := by
  dsimp [holderP, holderQ]
  ring

/-- **KMM Theorem 7.7 Exponent Duality:**
    For `-1 < α < 1`, `(p(α), q(α))` form a Mathlib `Real.HolderConjugate` pair
    (`1/p + 1/q = 1`, `0 < p`, `0 < q`). -/
theorem alpha_holderConjugate (α : ℝ) (h1 : -1 < α) (h2 : α < 1) :
    Real.HolderConjugate (holderP α) (holderQ α) where
  inv_add_inv_eq_inv := by
    dsimp [holderP, holderQ]
    have h1m : 1 - α ≠ 0 := by linarith [h2]
    have h1p : 1 + α ≠ 0 := by linarith [h1]
    field_simp [h1m, h1p]
    ring
  left_pos := by
    dsimp [holderP]
    exact div_pos (by norm_num) (by linarith [h2])
  right_pos := by
    dsimp [holderQ]
    exact div_pos (by norm_num) (by linarith [h1])

/-- Finite-space KMM eq. `(7.1)` Amari–Chentsov `α`-divergence:
    `D^{(α)}(P, Q) = (1 - α²)⁻¹ * (1 - ∑ᵢ Pᵢ^((1-α)/2) * Qᵢ^((1+α)/2))`. -/
def alphaDivergence (α : ℝ) (P Q : StrictProbability ι) : ℝ :=
  (1 - ∑ i : ι, (P.probability i) ^ ((1 - α) / 2) *
      (Q.probability i) ^ ((1 + α) / 2)) / (1 - α ^ 2)

theorem alphaDivergence_self (α : ℝ) (P : StrictProbability ι) :
    alphaDivergence α P P = 0 := by
  dsimp [alphaDivergence]
  have hterm : ∀ i : ι,
      (P.probability i) ^ ((1 - α) / 2) * (P.probability i) ^ ((1 + α) / 2) =
        P.probability i := by
    intro i
    rw [← Real.rpow_add (P.probability_pos i)]
    have hexp : (1 - α) / 2 + (1 + α) / 2 = (1 : ℝ) := by ring
    rw [hexp, Real.rpow_one]
  simp_rw [hterm, P.sum_probability, sub_self, zero_div]

theorem alphaDivergence_duality (α : ℝ) (P Q : StrictProbability ι) :
    alphaDivergence α P Q = alphaDivergence (-α) Q P := by
  dsimp [alphaDivergence]
  have hdenom : 1 - (-α) ^ 2 = 1 - α ^ 2 := by ring
  have hsum : ∑ i : ι, (P.probability i) ^ ((1 - α) / 2) * (Q.probability i) ^ ((1 + α) / 2) =
      ∑ i : ι, (Q.probability i) ^ ((1 - -α) / 2) * (P.probability i) ^ ((1 + -α) / 2) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have ha : (1 - -α) / 2 = (1 + α) / 2 := by ring
    have hb : (1 + -α) / 2 = (1 - α) / 2 := by ring
    rw [ha, hb, mul_comm]
  rw [hdenom, hsum]

/-- **KMM eq. `(7.1)` Nonnegativity:**
    For `-1 < α < 1`, `0 ≤ D^{(α)}(P, Q)` proved via weighted AM–GM
    (`Real.geom_mean_le_arith_mean2_weighted`). -/
theorem alphaDivergence_nonneg (α : ℝ) (h1 : -1 < α) (h2 : α < 1)
    (P Q : StrictProbability ι) :
    0 ≤ alphaDivergence α P Q := by
  dsimp [alphaDivergence]
  have hdenom : 0 < 1 - α ^ 2 := by nlinarith [h1, h2]
  have hw1 : 0 ≤ (1 - α) / 2 := by linarith [h2]
  have hw2 : 0 ≤ (1 + α) / 2 := by linarith [h1]
  have hwsum : (1 - α) / 2 + (1 + α) / 2 = 1 := by ring
  have hbound : ∑ i : ι, (P.probability i) ^ ((1 - α) / 2) * (Q.probability i) ^ ((1 + α) / 2) ≤ 1 := by
    calc
      ∑ i : ι, (P.probability i) ^ ((1 - α) / 2) * (Q.probability i) ^ ((1 + α) / 2)
          ≤ ∑ i : ι, ((1 - α) / 2 * P.probability i + (1 + α) / 2 * Q.probability i) := by
            refine Finset.sum_le_sum fun i _ =>
              Real.geom_mean_le_arith_mean2_weighted hw1 hw2
                (P.probability_pos i).le (Q.probability_pos i).le hwsum
      _ = (1 - α) / 2 * (∑ i : ι, P.probability i) +
            (1 + α) / 2 * (∑ i : ι, Q.probability i) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = 1 := by
            rw [P.sum_probability, Q.sum_probability]
            ring
  exact div_nonneg (sub_nonneg.2 hbound) hdenom.le

/-- At `α = 0`, KMM eq. `(7.1)` specializes to `1 - BC(P, Q) = (1/2) d_H²(P, Q)`. -/
theorem alphaDivergence_zero_eq_half_hellinger (P Q : StrictProbability ι) :
    alphaDivergence 0 P Q = (1 / 2 : ℝ) * finiteHellingerSq P Q := by
  dsimp [alphaDivergence]
  have hhalf : ∀ i : ι,
      (P.probability i) ^ ((1 - (0 : ℝ)) / 2) * (Q.probability i) ^ ((1 + (0 : ℝ)) / 2) =
        Real.sqrt (P.probability i) * Real.sqrt (Q.probability i) := by
    intro i
    have hexp : (1 - (0 : ℝ)) / 2 = 1 / 2 := by norm_num
    have hexp2 : (1 + (0 : ℝ)) / 2 = 1 / 2 := by norm_num
    rw [hexp, hexp2, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  simp_rw [hhalf]
  rw [finiteHellingerSq_eq_two_sub_two_bhattacharyya]
  dsimp [bhattacharyyaCoeff]
  ring

/-- Relative entropy (KL divergence, `D_KL(ρ ‖ μ) = -S_μ^{KMM}(ρ)`):
    `∑ᵢ ρᵢ log(ρᵢ / μᵢ)`. -/
def relativeEntropy (μ ρ : ι → ℝ) : ℝ :=
  ∑ i : ι, ρ i * Real.log (ρ i / μ i)

private lemma hasDerivAt_rho_mul_log_div (μi : ℝ) (hμ : 0 < μi)
    {ρ : ℝ → ℝ} {ρ' t₀ : ℝ} (hρ0 : 0 < ρ t₀) (hρ : HasDerivAt ρ ρ' t₀) :
    HasDerivAt (fun t => ρ t * Real.log (ρ t / μi))
      (ρ' * (Real.log (ρ t₀ / μi) + 1)) t₀ := by
  have hdiv : HasDerivAt (fun t => ρ t / μi) (ρ' / μi) t₀ :=
    hρ.div_const μi
  have hne : ρ t₀ / μi ≠ 0 := ne_of_gt (div_pos hρ0 hμ)
  have hlog : HasDerivAt (fun t => Real.log (ρ t / μi)) ((ρ' / μi) / (ρ t₀ / μi)) t₀ :=
    hdiv.log hne
  have hmul := hρ.mul hlog
  have hsimp : ρ' * Real.log (ρ t₀ / μi) + ρ t₀ * ((ρ' / μi) / (ρ t₀ / μi)) =
      ρ' * (Real.log (ρ t₀ / μi) + 1) := by
    have hρne : ρ t₀ ≠ 0 := ne_of_gt hρ0
    have hμne : μi ≠ 0 := ne_of_gt hμ
    field_simp [hρne, hμne]
  exact hsimp ▸ hmul

/-- First time-derivative of `relativeEntropy μ (ρ t)` at `t₀`. -/
theorem hasDerivAt_relativeEntropy_first
    (μ : ι → ℝ) (ρ : ℝ → ι → ℝ) (ρ' : ι → ℝ) (t₀ : ℝ)
    (hμ : ∀ i, 0 < μ i) (hρ0 : ∀ i, 0 < ρ t₀ i)
    (hρ : ∀ i, HasDerivAt (fun t => ρ t i) (ρ' i) t₀) :
    HasDerivAt (fun t => relativeEntropy μ (ρ t))
      (∑ i : ι, ρ' i * (Real.log (ρ t₀ i / μ i) + 1)) t₀ := by
  dsimp [relativeEntropy]
  exact HasDerivAt.fun_sum fun i _ =>
    hasDerivAt_rho_mul_log_div (μ i) (hμ i) (hρ0 i) (hρ i)

/-- Second time-derivative identity for general `ρ(t)` (KMM Prop. 7.5 proof):
    `(d/dt) ∑ᵢ ρ'ᵢ(t) (log(ρᵢ(t)/μᵢ) + 1) = ∑ᵢ (ρ''ᵢ (log(ρᵢ/μᵢ) + 1) + ρ'ᵢ² / ρᵢ)`. -/
theorem hasDerivAt_relativeEntropy_firstDeriv_general
    (μ : ι → ℝ) (ρ ρ' : ℝ → ι → ℝ) (ρ'' : ι → ℝ) (t₀ : ℝ)
    (hμ : ∀ i, 0 < μ i) (hρ0 : ∀ i, 0 < ρ t₀ i)
    (hρ : ∀ i, HasDerivAt (fun t => ρ t i) (ρ' t₀ i) t₀)
    (hρ' : ∀ i, HasDerivAt (fun t => ρ' t i) (ρ'' i) t₀) :
    HasDerivAt (fun t => ∑ i : ι, ρ' t i * (Real.log (ρ t i / μ i) + 1))
      (∑ i : ι, (ρ'' i * (Real.log (ρ t₀ i / μ i) + 1) + (ρ' t₀ i) ^ 2 / ρ t₀ i)) t₀ := by
  refine HasDerivAt.fun_sum fun i _ => ?_
  have hdiv : HasDerivAt (fun t => ρ t i / μ i) (ρ' t₀ i / μ i) t₀ :=
    (hρ i).div_const (μ i)
  have hne : ρ t₀ i / μ i ≠ 0 := ne_of_gt (div_pos (hρ0 i) (hμ i))
  have hlog : HasDerivAt (fun t => Real.log (ρ t i / μ i) + 1)
      ((ρ' t₀ i / μ i) / (ρ t₀ i / μ i)) t₀ :=
    (hdiv.log hne).add_const 1
  have hmul := (hρ' i).mul hlog
  have hsimp : ρ'' i * (Real.log (ρ t₀ i / μ i) + 1) +
      ρ' t₀ i * ((ρ' t₀ i / μ i) / (ρ t₀ i / μ i)) =
      ρ'' i * (Real.log (ρ t₀ i / μ i) + 1) + (ρ' t₀ i) ^ 2 / ρ t₀ i := by
    have hρne : ρ t₀ i ≠ 0 := ne_of_gt (hρ0 i)
    have hμne : μ i ≠ 0 := ne_of_gt (hμ i)
    field_simp [hρne, hμne]
  exact hsimp ▸ hmul

/-- Finite-space `∇^{(-1)}`-geodesic (mixture geodesic) starting at `P` in direction `v`:
    `γ(t) = P + t v` (`γ''(t) = 0`). -/
def mGeodesic (P : StrictProbability ι) (v : ι → ℝ) (t : ℝ) (i : ι) : ℝ :=
  P.probability i + t * v i

theorem mGeodesic_eventually_pos (P : StrictProbability ι) (v : ι → ℝ) :
    ∀ᶠ t in nhds (0 : ℝ), ∀ i : ι, 0 < mGeodesic P v t i := by
  rw [Filter.eventually_all]
  intro i
  have hcont : ContinuousAt (fun t : ℝ => P.probability i + t * v i) 0 :=
    continuousAt_const.add (continuousAt_id.mul continuousAt_const)
  have hval : P.probability i + (0 : ℝ) * v i > 0 := by
    simpa using P.probability_pos i
  exact hcont.eventually (lt_mem_nhds hval)

theorem hasDerivAt_mGeodesic (P : StrictProbability ι) (v : ι → ℝ) (t : ℝ) (i : ι) :
    HasDerivAt (fun s => mGeodesic P v s i) (v i) t := by
  dsimp [mGeodesic]
  have hid : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id t
  have hmul : HasDerivAt (fun s : ℝ => s * v i) (1 * v i) t := hid.mul_const (v i)
  simpa using hmul.const_add (P.probability i)

/-- **KMM Proposition 7.5 (`HasDerivAt` Form):**
    Along a `∇^{(-1)}`-geodesic `ρ(t) = P + t v` (`∀ i, ρ''ᵢ = 0`), the derivative
    of `(d/dt) relativeEntropy μ (ρ t)` at `t = 0` equals `P.fisherPair v v`. -/
theorem hasDerivAt_deriv_relativeEntropy_mGeodesic
    (P : StrictProbability ι) (μ v : ι → ℝ) (hμ : ∀ i, 0 < μ i) :
    HasDerivAt (deriv (fun t => relativeEntropy μ (mGeodesic P v t)))
      (P.fisherPair v v) 0 := by
  have hev_pos := mGeodesic_eventually_pos P v
  have hev_deriv : deriv (fun t => relativeEntropy μ (mGeodesic P v t)) =ᶠ[nhds (0 : ℝ)]
      fun t => ∑ i : ι, v i * (Real.log (mGeodesic P v t i / μ i) + 1) := by
    refine hev_pos.mono fun t ht => ?_
    exact (hasDerivAt_relativeEntropy_first μ (mGeodesic P v) v t hμ ht
      (fun i => hasDerivAt_mGeodesic P v t i)).deriv
  have h2 := hasDerivAt_relativeEntropy_firstDeriv_general
    μ (mGeodesic P v) (fun _ => v) (fun _ => 0) 0 hμ
    (fun i => by simpa [mGeodesic] using P.probability_pos i)
    (fun i => hasDerivAt_mGeodesic P v 0 i)
    (fun i => hasDerivAt_const 0 (v i))
  have hsum_eq :
      (∑ i : ι, ((0 : ℝ) * (Real.log (mGeodesic P v 0 i / μ i) + 1) +
        (v i) ^ 2 / mGeodesic P v 0 i)) = P.fisherPair v v := by
    dsimp [StrictProbability.fisherPair, mGeodesic]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [sq]
  rw [hsum_eq] at h2
  exact h2.congr_of_eventuallyEq hev_deriv

/-- **KMM Proposition 7.5 (Exact Second Derivative of Relative Entropy):**
    Along any `∇^{(-1)}`-geodesic `P + t v`,
    `(d²/dt²) D_KL(P + t v ‖ μ)|_{t=0} = P.fisherPair v v`. -/
theorem second_deriv_relativeEntropy_mGeodesic_eq_fisherPair
    (P : StrictProbability ι) (μ v : ι → ℝ) (hμ : ∀ i, 0 < μ i) :
    deriv (deriv (fun t => relativeEntropy μ (mGeodesic P v t))) 0 = P.fisherPair v v :=
  (hasDerivAt_deriv_relativeEntropy_mGeodesic P μ v hμ).deriv

end AlphaDivergenceAndRelativeEntropyHessian

/-! ## Section 5: Madelung `ψ̈ + E ψ = 0` Geodesics, Angular Momentum Conservation, & KMM eq. `(6.7)`
Real and imaginary bracket decomposition of `ψ̈ + E ψ = 0` for `ψ(t) = r(t) exp(i c θ(t))`
(`ρ = r²`), proving automatic Hopf horizontality preservation along sphere geodesics,
exact equivalence to KMM eq. `(6.7)` (`u̇ + ½ u² - 2 c² θ̇² = -2 E`), flat-cone kinetic-energy
conservation (`E = 0`), and unit-sphere Lagrange multiplier evaluation (`E = ∑ |ψ̇|²`). -/

section MadelungGeodesics

/-- Parametric polar wave `ψ = r * exp(i c θ)` (amplitude `r = √ρ`). -/
def polarWave (c r θ : ℝ) : ℂ :=
  (r : ℂ) * Complex.exp (Complex.I * ((c * θ : ℝ) : ℂ))

/-- Parametric first derivative `ψ̇ = (r' + i c r θ') * exp(i c θ)`. -/
def polarWaveVel (c r r' θ θ' : ℝ) : ℂ :=
  ((r' : ℂ) + Complex.I * ((c * r * θ' : ℝ) : ℂ)) *
    Complex.exp (Complex.I * ((c * θ : ℝ) : ℂ))

/-- Parametric second derivative `ψ̈ = ((r'' - c² r θ'²) + i c (2 r' θ' + r θ'')) * exp(i c θ)`. -/
def polarWaveAccel (c r r' r'' θ θ' θ'' : ℝ) : ℂ :=
  (((r'' - c ^ 2 * r * θ' ^ 2 : ℝ) : ℂ) +
      Complex.I * ((c * (2 * r' * θ' + r * θ'') : ℝ) : ℂ)) *
    Complex.exp (Complex.I * ((c * θ : ℝ) : ℂ))

private lemma hasDerivAt_ofReal_geod {f : ℝ → ℝ} {f' t₀ : ℝ}
    (hf : HasDerivAt f f' t₀) :
    HasDerivAt (fun t => (f t : ℂ)) (f' : ℂ) t₀ := by
  have h := Complex.ofRealCLM.hasDerivAt.scomp t₀ hf
  simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.real_smul, mul_one,
    Complex.ofReal_one] using h

/-- First-order `HasDerivAt` for `t ↦ polarWave c (r t) (θ t)`. -/
theorem hasDerivAt_polarWave
    (c : ℝ) (r θ : ℝ → ℝ) (r' θ' t₀ : ℝ)
    (hr : HasDerivAt r r' t₀) (hθ : HasDerivAt θ θ' t₀) :
    HasDerivAt (fun t => polarWave c (r t) (θ t))
      (polarWaveVel c (r t₀) r' (θ t₀) θ') t₀ := by
  have hrC := hasDerivAt_ofReal_geod hr
  have hphaseC := hasDerivAt_ofReal_geod (hθ.const_mul c)
  have hiθ : HasDerivAt (fun t => Complex.I * ((c * θ t : ℝ) : ℂ))
      (Complex.I * ((c * θ' : ℝ) : ℂ)) t₀ :=
    hphaseC.const_mul Complex.I
  have hexp := hiθ.cexp
  have hmul := hrC.mul hexp
  dsimp [polarWave, polarWaveVel]
  convert hmul using 1
  push_cast
  ring

/-- Second-order `HasDerivAt` for `t ↦ polarWaveVel c (r t) (r'f t) (θ t) (θ'f t)`. -/
theorem hasDerivAt_polarWaveVel
    (c : ℝ) (r r'f θ θ'f : ℝ → ℝ) (r' r'' θ' θ'' t₀ : ℝ)
    (hr : HasDerivAt r r' t₀)
    (hr' : HasDerivAt r'f r'' t₀) (hr'0 : r'f t₀ = r')
    (hθ : HasDerivAt θ θ' t₀)
    (hθ' : HasDerivAt θ'f θ'' t₀) (hθ'0 : θ'f t₀ = θ') :
    HasDerivAt (fun t => polarWaveVel c (r t) (r'f t) (θ t) (θ'f t))
      (polarWaveAccel c (r t₀) r' r'' (θ t₀) θ' θ'') t₀ := by
  have hrC := hasDerivAt_ofReal_geod hr'
  have hrθ_real : HasDerivAt (fun t => c * r t * θ'f t)
      (c * (r' * θ' + r t₀ * θ'')) t₀ := by
    have hprod := hr.mul hθ'
    have hscaled := hprod.const_mul c
    convert hscaled using 1
    · funext t
      simp [Pi.mul_apply, mul_assoc]
    · rw [hθ'0]
  have him := (hasDerivAt_ofReal_geod hrθ_real).const_mul Complex.I
  have hamp := hrC.add him
  have hiθ : HasDerivAt (fun t => Complex.I * ((c * θ t : ℝ) : ℂ))
      (Complex.I * ((c * θ' : ℝ) : ℂ)) t₀ :=
    (hasDerivAt_ofReal_geod (hθ.const_mul c)).const_mul Complex.I
  have hexp := hiθ.cexp
  have hmul := hamp.mul hexp
  dsimp [polarWaveVel, polarWaveAccel]
  convert hmul using 1
  dsimp only [Pi.add_apply]
  rw [hr'0, hθ'0]
  push_cast
  calc
    (↑r'' - ↑c ^ 2 * ↑(r t₀) * ↑θ' ^ 2 + Complex.I * (↑c * (2 * ↑r' * ↑θ' + ↑(r t₀) * ↑θ''))) *
        Complex.exp (Complex.I * (↑c * ↑(θ t₀)))
        = (↑r'' + Complex.I * (↑c * (↑r' * ↑θ' + ↑(r t₀) * ↑θ''))) *
            Complex.exp (Complex.I * (↑c * ↑(θ t₀))) +
          (↑r' + Complex.I * (↑c * ↑(r t₀) * ↑θ')) *
            (Complex.exp (Complex.I * (↑c * ↑(θ t₀))) * (Complex.I * (↑c * ↑θ'))) := by
          have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
          linear_combination (-↑c ^ 2 * ↑(r t₀) * ↑θ' ^ 2 * Complex.exp (Complex.I * (↑c * ↑(θ t₀)))) * hI2
    _ = _ := by ring

/-- Exact decomposition of `ψ̈ + E ψ` into real and imaginary brackets times `exp(i c θ)`. -/
theorem polarWaveAccel_add_mul_eq_bracket
    (c E r r' r'' θ θ' θ'' : ℝ) :
    polarWaveAccel c r r' r'' θ θ' θ'' + (E : ℂ) * polarWave c r θ =
      (((r'' - c ^ 2 * r * θ' ^ 2 + E * r : ℝ) : ℂ) +
        Complex.I * ((c * (2 * r' * θ' + r * θ'') : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((c * θ : ℝ) : ℂ)) := by
  dsimp [polarWaveAccel, polarWave]
  push_cast
  ring

/-- Equivalent real/imaginary ODE system for `ψ̈ + E ψ = 0`:
    `r'' - c² r θ'² + E r = 0` and `c (2 r' θ' + r θ'') = 0`. -/
theorem polarWave_geodesic_iff_brackets
    (c E r r' r'' θ θ' θ'' : ℝ) :
    polarWaveAccel c r r' r'' θ θ' θ'' + (E : ℂ) * polarWave c r θ = 0 ↔
      (r'' - c ^ 2 * r * θ' ^ 2 + E * r = 0) ∧
        (c * (2 * r' * θ' + r * θ'') = 0) := by
  rw [polarWaveAccel_add_mul_eq_bracket]
  have hexp : Complex.exp (Complex.I * ((c * θ : ℝ) : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  rw [mul_eq_zero, or_iff_left hexp]
  have hsplit : (((r'' - c ^ 2 * r * θ' ^ 2 + E * r : ℝ) : ℂ) +
      Complex.I * ((c * (2 * r' * θ' + r * θ'') : ℝ) : ℂ)) = 0 ↔
      (r'' - c ^ 2 * r * θ' ^ 2 + E * r = 0) ∧
        (c * (2 * r' * θ' + r * θ'') = 0) := by
    rw [Complex.ext_iff]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.zero_re, Complex.zero_im]
    norm_num
  exact hsplit

/-- `HasDerivAt` of componentwise angular momentum `ρ(t) θ'(t) = r(t)² θ'(t)`. -/
theorem hasDerivAt_angular_momentum
    (r θ'f : ℝ → ℝ) (r' θ' θ'' t₀ : ℝ)
    (hr : HasDerivAt r r' t₀) (hθ' : HasDerivAt θ'f θ'' t₀) (hθ'0 : θ'f t₀ = θ') :
    HasDerivAt (fun t => (r t) ^ 2 * θ'f t)
      (2 * r t₀ * r' * θ' + (r t₀) ^ 2 * θ'') t₀ := by
  have hr2 : HasDerivAt (fun t => (r t) ^ 2) (2 * r t₀ * r') t₀ := by
    have hpow := hr.pow 2
    convert hpow using 1
    ring
  have hmul := hr2.mul hθ'
  convert hmul using 1
  rw [hθ'0]

/-- **Componentwise Angular Momentum Conservation & Hopf Horizontality Preservation:**
    If the imaginary geodesic bracket vanishes (`2 r' θ' + r θ'' = 0`), then
    `(d/dt)(r(t)² θ'(t)) = 0`, so summing over `k` preserves the Hopf gauge
    `∑_k ρ_k θ'_k = 0` (`eq. (6.24)`) along the geodesic. -/
theorem imag_bracket_zero_implies_angular_momentum_deriv_zero
    (r θ'f : ℝ → ℝ) (r' θ' θ'' t₀ : ℝ)
    (hr : HasDerivAt r r' t₀) (hθ' : HasDerivAt θ'f θ'' t₀) (hθ'0 : θ'f t₀ = θ')
    (himag : 2 * r' * θ' + r t₀ * θ'' = 0) :
    HasDerivAt (fun t => (r t) ^ 2 * θ'f t) 0 t₀ := by
  have hd := hasDerivAt_angular_momentum r θ'f r' θ' θ'' t₀ hr hθ' hθ'0
  have hzero : 2 * r t₀ * r' * θ' + (r t₀) ^ 2 * θ'' = r t₀ * (2 * r' * θ' + r t₀ * θ'') := by
    ring
  rw [hzero, himag, mul_zero] at hd
  exact hd

/-- Global Hopf horizontality `∑_k r_k(t)² θ'_k(t)` has zero time-derivative
    when each coordinate imaginary bracket vanishes. -/
theorem sum_angular_momentum_deriv_zero {ι : Type*} [Fintype ι]
    (r θ'f : ℝ → ι → ℝ) (r' θ' θ'' : ι → ℝ) (t₀ : ℝ)
    (hr : ∀ k, HasDerivAt (fun t => r t k) (r' k) t₀)
    (hθ' : ∀ k, HasDerivAt (fun t => θ'f t k) (θ'' k) t₀)
    (hθ'0 : ∀ k, θ'f t₀ k = θ' k)
    (himag : ∀ k, 2 * r' k * θ' k + r t₀ k * θ'' k = 0) :
    HasDerivAt (fun t => ∑ k : ι, (r t k) ^ 2 * θ'f t k) 0 t₀ := by
  have hs : HasDerivAt (fun t => ∑ k ∈ Finset.univ, (r t k) ^ 2 * θ'f t k)
      (∑ k ∈ Finset.univ, (0 : ℝ)) t₀ :=
    HasDerivAt.fun_sum fun k _ =>
      imag_bracket_zero_implies_angular_momentum_deriv_zero
        (fun t => r t k) (fun t => θ'f t k) (r' k) (θ' k) (θ'' k) t₀
        (hr k) (hθ' k) (hθ'0 k) (himag k)
  simpa using hs

/-- `HasDerivAt` of the log-density velocity `u(t) = ρ'(t) / ρ(t) = 2 r'(t) / r(t)`. -/
theorem hasDerivAt_logDensityVel
    (r r'f : ℝ → ℝ) (r' r'' t₀ : ℝ)
    (hr0 : r t₀ ≠ 0) (hr : HasDerivAt r r' t₀)
    (hr' : HasDerivAt r'f r'' t₀) (hr'0 : r'f t₀ = r') :
    HasDerivAt (fun t => 2 * r'f t / r t)
      (2 * (r'' * r t₀ - r' ^ 2) / (r t₀) ^ 2) t₀ := by
  have hnum := hr'.const_mul 2
  have hdiv := hnum.div hr hr0
  convert hdiv using 1
  rw [hr'0]
  field_simp [hr0]

/-- Fundamental radial-to-log-density acceleration identity:
    `r'' / r = (1/2) u' + (1/4) u²` for `u = 2 r' / r`. -/
theorem r_accel_div_r_eq_logDensityVel (r r' r'' : ℝ) (hr : 0 < r) :
    r'' / r = (1 / 2 : ℝ) * (2 * (r'' * r - r' ^ 2) / r ^ 2) +
      (1 / 4 : ℝ) * (2 * r' / r) ^ 2 := by
  have hr_ne : r ≠ 0 := ne_of_gt hr
  field_simp [hr_ne]
  ring

/-- **Real Bracket ↔ KMM eq. `(6.7)` Log-Density Acceleration:**
    `r'' - c² r θ'² + E r = 0` holds iff `u' + ½ u² - 2 c² θ'² = -2 E`. -/
theorem real_bracket_iff_kmm_eq_6_7
    (c E r r' r'' θ' : ℝ) (hr : 0 < r) :
    (r'' - c ^ 2 * r * θ' ^ 2 + E * r = 0) ↔
      (2 * (r'' * r - r' ^ 2) / r ^ 2 + (1 / 2 : ℝ) * (2 * r' / r) ^ 2 -
        2 * c ^ 2 * θ' ^ 2 = -2 * E) := by
  have hr_ne : r ≠ 0 := ne_of_gt hr
  have hscale : 2 * (r'' * r - r' ^ 2) / r ^ 2 + (1 / 2 : ℝ) * (2 * r' / r) ^ 2 -
      2 * c ^ 2 * θ' ^ 2 + 2 * E =
      (2 / r) * (r'' - c ^ 2 * r * θ' ^ 2 + E * r) := by
    field_simp [hr_ne]
    ring
  constructor
  · intro h
    rw [h, mul_zero] at hscale
    linarith [hscale]
  · intro h
    have h0 : (2 / r) * (r'' - c ^ 2 * r * θ' ^ 2 + E * r) = 0 := by linarith [hscale, h]
    have h2r : (2 / r) ≠ 0 := div_ne_zero (by norm_num) hr_ne
    exact (mul_eq_zero.mp h0).resolve_left h2r

/-- Exact KMM eq. `(6.7)` at zero phase velocity (`θ' = 0`): `u' + ½ u² = -2 E`. -/
theorem real_bracket_zero_phase_kmm_eq_6_7
    (c E r r' r'' : ℝ) (hr : 0 < r) :
    (r'' + E * r = 0) ↔
      (2 * (r'' * r - r' ^ 2) / r ^ 2 + (1 / 2 : ℝ) * (2 * r' / r) ^ 2 = -2 * E) := by
  simpa using real_bracket_iff_kmm_eq_6_7 c E r r' r'' 0 hr

/-- Squared modulus of the polar velocity: `|ψ̇|² = r'² + c² r² θ'²`. -/
theorem polarWaveVel_normSq (c r r' θ θ' : ℝ) :
    Complex.normSq (polarWaveVel c r r' θ θ') = r' ^ 2 + c ^ 2 * r ^ 2 * θ' ^ 2 := by
  dsimp [polarWaveVel]
  rw [Complex.normSq_mul, show Complex.normSq (Complex.exp (Complex.I * ((c * θ : ℝ) : ℂ))) = 1 from by
    rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_I_mul_ofReal, one_pow], mul_one]
  have hre_im : ((r' : ℂ) + Complex.I * ((c * r * θ' : ℝ) : ℂ)) =
      (r' : ℝ) + (c * r * θ' : ℝ) * Complex.I := by
    rw [mul_comm Complex.I]
  rw [hre_im, Complex.normSq_add_mul_I]
  ring

/-- **Flat Euclidean Cone Conservation (`E = 0`, unnormalized `Vol`):**
    Straight cone lines `ψ̈ = 0` (`r'' = c² r θ'²` and `2 r' θ' + r θ'' = 0`)
    automatically conserve kinetic energy `∑_k |ψ̇_k|²` with zero Lagrange multiplier. -/
theorem flat_cone_kinetic_energy_conserved {ι : Type*} [Fintype ι]
    (c : ℝ) (r r'f θ θ'f : ℝ → ι → ℝ) (r' r'' θ' θ'' : ι → ℝ) (t₀ : ℝ)
    (hr : ∀ k, HasDerivAt (fun t => r t k) (r' k) t₀)
    (hr' : ∀ k, HasDerivAt (fun t => r'f t k) (r'' k) t₀) (hr'0 : ∀ k, r'f t₀ k = r' k)
    (hθ' : ∀ k, HasDerivAt (fun t => θ'f t k) (θ'' k) t₀) (hθ'0 : ∀ k, θ'f t₀ k = θ' k)
    (hreal : ∀ k, r'' k - c ^ 2 * r t₀ k * (θ' k) ^ 2 = 0)
    (himag : ∀ k, 2 * r' k * θ' k + r t₀ k * θ'' k = 0) :
    HasDerivAt
      (fun t => ∑ k : ι,
        Complex.normSq (polarWaveVel c (r t k) (r'f t k) (θ t k) (θ'f t k))) 0 t₀ := by
  have heq : (fun t => ∑ k : ι,
      Complex.normSq (polarWaveVel c (r t k) (r'f t k) (θ t k) (θ'f t k))) =
      fun t => ∑ k : ι, ((r'f t k) ^ 2 + c ^ 2 * (r t k) ^ 2 * (θ'f t k) ^ 2) := by
    funext t
    refine Finset.sum_congr rfl fun k _ => polarWaveVel_normSq c _ _ _ _
  rw [heq]
  have hsum : HasDerivAt
      (fun t => ∑ k : ι, ((r'f t k) ^ 2 + c ^ 2 * (r t k) ^ 2 * (θ'f t k) ^ 2))
      (∑ k : ι, (0 : ℝ)) t₀ := by
    refine HasDerivAt.fun_sum fun k _ => ?_
    have hd1 : HasDerivAt (fun t => (r'f t k) ^ 2) (2 * r' k * r'' k) t₀ := by
      have h0 := (hr' k).pow 2
      convert h0 using 1
      rw [hr'0 k]
      ring
    have hd2 : HasDerivAt (fun t => c ^ 2 * (r t k) ^ 2 * (θ'f t k) ^ 2)
        (c ^ 2 * ((2 * r t₀ k * r' k) * (θ' k) ^ 2 + (r t₀ k) ^ 2 * (2 * θ' k * θ'' k))) t₀ := by
      have hr2 : HasDerivAt (fun t => (r t k) ^ 2) (2 * r t₀ k * r' k) t₀ := by
        have h0 := (hr k).pow 2
        convert h0 using 1
        ring
      have hθ2 : HasDerivAt (fun t => (θ'f t k) ^ 2) (2 * θ' k * θ'' k) t₀ := by
        have h0 := (hθ' k).pow 2
        convert h0 using 1
        rw [hθ'0 k]
        ring
      have hprod := hr2.mul hθ2
      have hscaled := hprod.const_mul (c ^ 2)
      convert hscaled using 1
      · simp [Pi.mul_apply, mul_assoc]
      · rw [hθ'0 k]
    have hadd := hd1.add hd2
    have hzero : 2 * r' k * r'' k +
        c ^ 2 * (2 * r t₀ k * r' k * (θ' k) ^ 2 + (r t₀ k) ^ 2 * (2 * θ' k * θ'' k)) =
        2 * r' k * (r'' k - c ^ 2 * r t₀ k * (θ' k) ^ 2) +
          2 * c ^ 2 * r t₀ k * θ' k * (2 * r' k * θ' k + r t₀ k * θ'' k) := by
      ring
    rw [hzero, hreal k, himag k, mul_zero, mul_zero, add_zero] at hadd
    exact hadd
  simpa using hsum

/-- **Unit-Sphere Lagrange Multiplier Identity (`∑ ρ_k = 1`, normalized `Dens`):**
    If `∑_k r_k² = 1`, `∑_k (2 r'_k² + 2 r_k r''_k) = 0`, and every coordinate satisfies
    `r''_k - c² r_k θ'_k² + E r_k = 0`, then `E = ∑_k |ψ̇_k|²`. -/
theorem unit_sphere_lagrange_multiplier_eq_kinetic_energy {ι : Type*} [Fintype ι]
    (c E : ℝ) (r r' r'' θ θ' : ι → ℝ)
    (hsphere : ∑ k : ι, (r k) ^ 2 = 1)
    (hsphere_dd : ∑ k : ι, (2 * (r' k) ^ 2 + 2 * r k * r'' k) = 0)
    (hreal : ∀ k, r'' k - c ^ 2 * r k * (θ' k) ^ 2 + E * r k = 0) :
    E = ∑ k : ι, Complex.normSq (polarWaveVel c (r k) (r' k) (θ k) (θ' k)) := by
  have hpoint : ∀ k : ι,
      (r' k) ^ 2 + r k * r'' k =
        Complex.normSq (polarWaveVel c (r k) (r' k) (θ k) (θ' k)) - E * (r k) ^ 2 := by
    intro k
    rw [polarWaveVel_normSq]
    have hk := congrArg (fun x => r k * x) (hreal k)
    linarith [hk]
  have hsum_dd : ∑ k : ι, ((r' k) ^ 2 + r k * r'' k) = 0 := by
    have h2 : 2 * ∑ k : ι, ((r' k) ^ 2 + r k * r'' k) = 0 := by
      rw [Finset.mul_sum]
      convert hsphere_dd using 2 with k _
      ring
    linarith
  have hsum_rhs :
      ∑ k : ι, ((r' k) ^ 2 + r k * r'' k) =
        (∑ k : ι, Complex.normSq (polarWaveVel c (r k) (r' k) (θ k) (θ' k))) -
          E * ∑ k : ι, (r k) ^ 2 := by
    simp_rw [hpoint, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hsum_dd, hsphere, mul_one] at hsum_rhs
  linarith

end MadelungGeodesics

/-! ## Section 6: Bures–Wasserstein / Otto Frobenius Submersion on `GL(n, R) → SPD_n`
Algebraic counterpart to Section 1 (`KMM Prop. 6.16`): uses the right-`O(n)`
projection `Π(A) = A Aᵀ`, Frobenius metric `⟨X, Y⟩_F = Tr(Xᵀ Y)`, vertical space
`A · so(n)`, and symmetric-multiplication horizontal space `Sym(n) · A`. -/

section BuresWassersteinFrobeniusSubmersion

variable {n : Type*} [Fintype n] {R : Type*} [CommRing R]

/-- Flat Frobenius inner product on `Mat_n(R)`: `⟨X, Y⟩_F = Tr(Xᵀ Y)`. -/
def frobeniusInner (X Y : Matrix n n R) : R :=
  Matrix.trace (Xᵀ * Y)

/-- Bures–Wasserstein / Otto right-`O(n)` quotient projection `Π(A) = A Aᵀ`. -/
def bwProj (A : Matrix n n R) : Matrix n n R :=
  A * Aᵀ

/-- Differential `dΠ_A(X) = X Aᵀ + A Xᵀ` of `Π(A) = A Aᵀ`. -/
def bwPushforward (A X : Matrix n n R) : Matrix n n R :=
  X * Aᵀ + A * Xᵀ

/-- Right `O(n)`-invariance of `Π(A) = A Aᵀ`: `Π(A Q) = Π(A)` for `Q Qᵀ = 1`. -/
theorem bwProj_right_orth_invariant [DecidableEq n]
    (A Q : Matrix n n R) (hQ : Q * Qᵀ = 1) :
    bwProj (A * Q) = bwProj A := by
  dsimp [bwProj]
  rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q Qᵀ Aᵀ, hQ,
    Matrix.one_mul]

/-- **Right `O(n)` Killing Condition for Frobenius Metric:**
    For skew `Ω` (`Ωᵀ = -Ω`), `⟨X Ω, Y⟩_F + ⟨X, Y Ω⟩_F = 0`. -/
theorem frobeniusInner_right_skew_killing
    (X Y Ω : Matrix n n R) (hΩ : Ωᵀ = -Ω) :
    frobeniusInner (X * Ω) Y + frobeniusInner X (Y * Ω) = 0 := by
  dsimp [frobeniusInner]
  rw [Matrix.transpose_mul, hΩ, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_assoc Ω Xᵀ Y,
    Matrix.trace_neg, Matrix.trace_mul_comm Ω (Xᵀ * Y), ← Matrix.mul_assoc Xᵀ Y Ω,
    neg_add_cancel]

/-- Doubled skew-symmetric matrix trace identity over any commutative ring `R`:
    if `Mᵀ = M` and `Ωᵀ = -Ω`, then `Tr(M Ω) + Tr(M Ω) = 0`. -/
theorem two_mul_trace_symm_mul_skew_eq_zero
    (M Ω : Matrix n n R) (hM : Mᵀ = M) (hΩ : Ωᵀ = -Ω) :
    Matrix.trace (M * Ω) + Matrix.trace (M * Ω) = 0 := by
  have htr : Matrix.trace (M * Ω) = -Matrix.trace (M * Ω) := by
    calc
      Matrix.trace (M * Ω) = Matrix.trace ((M * Ω)ᵀ) := (Matrix.trace_transpose (M * Ω)).symm
      _ = Matrix.trace (Ωᵀ * Mᵀ) := by rw [Matrix.transpose_mul]
      _ = Matrix.trace ((-Ω) * M) := by rw [hΩ, hM]
      _ = -Matrix.trace (Ω * M) := by rw [Matrix.neg_mul, Matrix.trace_neg]
      _ = -Matrix.trace (M * Ω) := by rw [Matrix.trace_mul_comm]
  nth_rw 1 [htr]
  exact neg_add_cancel _

/-- Real symmetric–skew trace orthogonality: `Tr(M Ω) = 0` for `Mᵀ = M`, `Ωᵀ = -Ω`. -/
theorem trace_symm_mul_skew_eq_zero_real
    (M Ω : Matrix n n ℝ) (hM : Mᵀ = M) (hΩ : Ωᵀ = -Ω) :
    Matrix.trace (M * Ω) = 0 := by
  have h2 := two_mul_trace_symm_mul_skew_eq_zero M Ω hM hΩ
  linarith

/-- **Horizontal–Vertical Orthogonality (`H_A ⊥ V_A`):**
    For `Sᵀ = S` (`S A ∈ Sym(n) · A`) and `Ωᵀ = -Ω` (`A Ω ∈ A · so(n)`),
    `⟨S A, A Ω⟩_F = Tr((Aᵀ S A) Ω) = 0`. -/
theorem frobeniusInner_horizontal_vertical_orth
    (A S Ω : Matrix n n ℝ) (hS : Sᵀ = S) (hΩ : Ωᵀ = -Ω) :
    frobeniusInner (S * A) (A * Ω) = 0 := by
  dsimp [frobeniusInner]
  have hsym : (Aᵀ * S * A)ᵀ = Aᵀ * S * A := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hS,
      Matrix.mul_assoc]
  have hassoc : (S * A)ᵀ * (A * Ω) = (Aᵀ * S * A) * Ω := by
    rw [Matrix.transpose_mul, hS]
    simp only [Matrix.mul_assoc]
  rw [hassoc]
  exact trace_symm_mul_skew_eq_zero_real (Aᵀ * S * A) Ω hsym hΩ

/-- Vertical subspace `A · so(n)` lies in `ker(dΠ_A)`. -/
theorem bwPushforward_vertical_eq_zero
    (A Ω : Matrix n n R) (hΩ : Ωᵀ = -Ω) :
    bwPushforward A (A * Ω) = 0 := by
  dsimp [bwPushforward]
  rw [Matrix.transpose_mul, hΩ, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc,
    add_neg_cancel]

/-- Horizontal pushforward `dΠ_A(S A) = S Π(A) + Π(A) S` (Lyapunov equation `S M + M S = U`). -/
theorem bwPushforward_horizontal_lyapunov
    (A S : Matrix n n R) (hS : Sᵀ = S) :
    bwPushforward A (S * A) = S * bwProj A + bwProj A * S := by
  dsimp [bwPushforward, bwProj]
  rw [Matrix.transpose_mul, hS, Matrix.mul_assoc, Matrix.mul_assoc]

/-- Descended Bures–Wasserstein pairing on horizontal vectors `S_U A, S_V A`:
    `⟨S_U A, S_V A⟩_F = Tr(S_U S_V Π(A))`. -/
theorem frobeniusInner_horizontal_eq_buresWasserstein
    (A S_U S_V : Matrix n n R) (hU : S_Uᵀ = S_U) :
    frobeniusInner (S_U * A) (S_V * A) = Matrix.trace (S_U * S_V * bwProj A) := by
  dsimp [frobeniusInner, bwProj]
  rw [Matrix.transpose_mul, hU]
  have h1 : Aᵀ * S_U * (S_V * A) = Aᵀ * (S_U * S_V * A) := by
    simp only [Matrix.mul_assoc]
  rw [h1, Matrix.trace_mul_comm Aᵀ (S_U * S_V * A)]
  simp only [Matrix.mul_assoc]

end BuresWassersteinFrobeniusSubmersion

end

end InfoGeometry.Canonical.KhesinMisiolekModinInfoGeometryBridge
