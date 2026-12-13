/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Canonical.NoncommutativeOperatorErlangenGrothendieckBridge
import InfoGeometry.Architecture.MatrixSymmetricConeFisherRao
import InfoGeometry.Canonical.FiniteFisherRaoSquareRoot
import InfoGeometry.Algebra.BhattacharyyaFisherRaoBridge
import InfoGeometry.Physics.FiniteFisherRaoBhattacharyya
import InfoGeometry.Modular.AmariChentsovDualConnections
import InfoGeometry.Thermo.BuresWassersteinKMSCost
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

set_option autoImplicit false

/-!
# Khesin–Misiołek–Modin (`arXiv:2411.03265v1`) Information Geometry Bridge

A constructive finite-dimensional and algebraic bridge linking
Khesin–Misiołek–Modin (*Information geometry of diffeomorphism groups*, 2024)
to existing repository owners without axiomatizing infinite-dimensional Fréchet/Sobolev
exponential maps (which Ex. 3.8 and Ex. A.2 of the monograph show fail smooth/invertible
Lie-group behavior):

1. **Prop. 4.8 & Prop. 6.16 (`GL⁺(n, ℝ) → SPD_n` Descent ↔ `IsOperatorialKillingField`,
   algebraic over arbitrary `[CommRing R]`)**:
   - Right congruence invariance of the Gaussian Fisher–Rao metric `h_M(U, V) = tr(M⁻¹ U M⁻¹ V)`
     reconciled with `MatrixSymmetricCone.fisherRaoMetric`.
   - Exact quotient descent identity `g_I([ξ, u], v) + g_I(u, [ξ, v]) = 0` for skew `ξᵀ = -ξ`,
     showing `innerDeriv ξ ∈ operatorialKillingLieSubalgebra traceLinearMap kmmDescentMetric`.
2. **Thm 5.5, Thm 6.8 & Cor. 6.11–6.12 (Square-Root Isometry & Spherical Hellinger)**:
   - Unit-sphere pullback identity matching KMM eq. (5.8) (`(1/4) ∑ hᵢ kᵢ / pᵢ`) to Euclidean
     pairings of `h ↦ h / (2 √p)`, squared Hellinger distance `2 (1 - BC)`, spherical cosine
     identity `2 (1 - cos θ) = 4 sin²(θ / 2)`, and exact `2 ×` normalization relation to
     `AmariSurprisalIwasawa.fisherRaoDistance`.
3. **Thm 6.27 & Thm 6.29 (Finite Complex Madelung Kähler Isometry: Sasaki–Fisher–Rao ↔
   Fubini–Study & Canonical Symplectic Form)**:
   - Proves `⟨ψ, ψ⟩ = 1`, `⟨ψ, dψ⟩ = 0` under `∑ dρ = 0` and `∑ dθ ρ = 0` (eq. 6.24),
     exact equality `fubiniStudyNormSq ψ dψ = sasakiFisherRaoNormSq ρ dρ dθ` (Thm 6.29),
     and exact pullback of the Fubini–Study symplectic 2-form (Thm 6.27).
4. **Thm 7.1, Prop. 7.5 & Thm 7.7 ($\alpha$-Divergence, Finite $\nabla^{(-1)}$-Entropy
   Hessian, & $L^p/L^q$ Hölder Duality)**:
   - Proves `Real.HolderConjugate (2/(1-α)) (2/(1+α))` for `α ∈ (-1, 1)`, skew-duality
     `D^{(-α)}(p, q) = D^{(α)}(q, p)`, nonnegativity and strict definiteness on the open interval,
     `D^{(0)} = (1/2) dist_H²`, and the explicit second-derivative recovery of Fisher–Rao from
     negative Shannon entropy along finite curves with zero acceleration at the evaluation point.
-/

namespace InfoGeometry.Canonical.KhesinMisiolekModinBridge

open scoped BigOperators
open scoped Topology

-- ============================================================================
-- SECTION 1: KMM Prop. 4.8 & Prop. 6.16 (Choice-Free Algebraic Quotient Descent)
-- ============================================================================

section QuotientDescentProp616

open Matrix InfoGeometry.Canonical.NoncommutativeOperatorBridge

variable {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]

/-- Right matrix congruence action `M · A = Aᵀ * M * A` (KMM §6.3, eq. 6.14). -/
def rightCongruenceAction (A M : Matrix n n R) : Matrix n n R :=
  Aᵀ * M * A

/-- Unscaled trace-Fisher–Rao metric `h_M(U, V) = tr(M⁻¹ * U * M⁻¹ * V)` (KMM eq. 6.15). -/
def kmmSPDMetric (M_inv U V : Matrix n n R) : R :=
  Matrix.trace (M_inv * U * M_inv * V)

/-- The first off-diagonal matrix unit in the concrete `2 × 2` real matrix carrier. -/
def kmmMatrixUnitI : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]

/-- The opposite off-diagonal matrix unit in the concrete `2 × 2` real matrix carrier. -/
def kmmMatrixUnitJ : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 1, 0]

/-- The matrix carrier used for the finite-dimensional metric formulas is genuinely
noncommutative: these two off-diagonal matrix units have distinct ordered products. -/
theorem finTwo_matrix_units_do_not_commute :
    kmmMatrixUnitI * kmmMatrixUnitJ ≠ kmmMatrixUnitJ * kmmMatrixUnitI := by
  change (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) *
      (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) ≠
    (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) *
      (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ)
  intro h
  have h₀₀ := congrFun (congrFun h 0) 0
  norm_num [Matrix.mul_apply] at h₀₀

theorem kmmSPDMetric_eq_two_mul_fisherRaoMetric
    {n' : Type*} [Fintype n'] [DecidableEq n']
    (S_inv X Y : Matrix n' n' ℝ) :
    kmmSPDMetric S_inv X Y =
      2 * InfoGeometry.Architecture.MatrixSymmetricCone.fisherRaoMetric S_inv X Y := by
  change Matrix.trace (S_inv * X * S_inv * Y) =
    2 * ((1 / 2 : ℝ) * Matrix.trace (S_inv * X * S_inv * Y))
  rw [← mul_assoc, mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0), one_mul]

/-- Right congruence invariance of KMM eq. (6.15) over any `[CommRing R]`. -/
theorem kmmSPDMetric_rightCongruence_invariant
    (A M_inv U V A_inv : Matrix n n R)
    (hA_right : A * A_inv = 1) :
    kmmSPDMetric (A_inv * M_inv * A_invᵀ)
        (rightCongruenceAction A U) (rightCongruenceAction A V) =
      kmmSPDMetric M_inv U V := by
  dsimp [kmmSPDMetric, rightCongruenceAction]
  have hAT_right : A_invᵀ * Aᵀ = (1 : Matrix n n R) := by
    rw [← Matrix.transpose_mul, hA_right, Matrix.transpose_one]
  have h_inner :
      (A_inv * M_inv * A_invᵀ) * (Aᵀ * U * A) * (A_inv * M_inv * A_invᵀ) * (Aᵀ * V * A) =
        A_inv * (M_inv * U * M_inv * V) * A := by
    calc (A_inv * M_inv * A_invᵀ) * (Aᵀ * U * A) * (A_inv * M_inv * A_invᵀ) * (Aᵀ * V * A)
        = A_inv * M_inv * (A_invᵀ * Aᵀ) * U * (A * A_inv) * M_inv * (A_invᵀ * Aᵀ) * V * A := by
          simp only [Matrix.mul_assoc]
      _ = A_inv * M_inv * 1 * U * 1 * M_inv * 1 * V * A := by
          rw [hAT_right, hA_right]
      _ = A_inv * (M_inv * U * M_inv * V) * A := by
          simp only [Matrix.mul_one, Matrix.mul_assoc]
  rw [h_inner, Matrix.trace_mul_comm (A_inv * (M_inv * U * M_inv * V)) A]
  rw [← Matrix.mul_assoc, hA_right, Matrix.one_mul]

/-- Identity-point bilinear form `g_I(u, v) = tr((u + uᵀ)(v + vᵀ))`,
    used in the right-invariant metric construction (KMM p. 57). -/
def kmmDescentMetric : Matrix n n R →ₗ[R] Matrix n n R →ₗ[R] R :=
  LinearMap.mk₂ R (fun u v => Matrix.trace ((u + uᵀ) * (v + vᵀ)))
    (fun u₁ u₂ v => by
      have h : (u₁ + u₂ + (u₁ + u₂)ᵀ) * (v + vᵀ) =
          (u₁ + u₁ᵀ) * (v + vᵀ) + (u₂ + u₂ᵀ) * (v + vᵀ) := by
        rw [Matrix.transpose_add, add_assoc u₁ u₂, add_left_comm u₂ u₁ᵀ, ← add_assoc u₁ u₁ᵀ, add_mul]
      rw [h, Matrix.trace_add])
    (fun r u v => by
      have h : (r • u + (r • u)ᵀ) * (v + vᵀ) = r • ((u + uᵀ) * (v + vᵀ)) := by
        rw [Matrix.transpose_smul, ← smul_add, Algebra.smul_mul_assoc]
      rw [h, Matrix.trace_smul, smul_eq_mul])
    (fun u v₁ v₂ => by
      have h : (u + uᵀ) * (v₁ + v₂ + (v₁ + v₂)ᵀ) =
          (u + uᵀ) * (v₁ + v₁ᵀ) + (u + uᵀ) * (v₂ + v₂ᵀ) := by
        rw [Matrix.transpose_add, add_assoc v₁ v₂, add_left_comm v₂ v₁ᵀ, ← add_assoc v₁ v₁ᵀ, mul_add]
      rw [h, Matrix.trace_add])
    (fun r u v => by
      have h : (u + uᵀ) * (r • v + (r • v)ᵀ) = r • ((u + uᵀ) * (v + vᵀ)) := by
        rw [Matrix.transpose_smul, ← smul_add, Algebra.mul_smul_comm]
      rw [h, Matrix.trace_smul, smul_eq_mul])

/-- In the concrete `2 × 2` real carrier, the bilinear expression associated
with the proposed right-skew infinitesimal invariance test has value `-8`.
This is an algebraic witness; it does not by itself assert a global group-action
or Killing-field statement. -/
theorem kmmDescentMetric_rightSkew_defect_eq_neg_eight :
    let J : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]
    kmmDescentMetric (J * J) (1 : Matrix (Fin 2) (Fin 2) ℝ) +
      kmmDescentMetric J ((1 : Matrix (Fin 2) (Fin 2) ℝ) * J) = -8 := by
  norm_num [kmmDescentMetric, Matrix.mul_apply, Matrix.transpose_apply, Matrix.trace]

/-- Right multiplication by the displayed nonzero skew matrix cannot be an
algebra derivation: the Leibniz rule already fails on `1 * 1`. This is a
separate obstruction from the bilinear `-8` defect above. -/
theorem rightSkew_multiplication_not_derivation :
    ¬ ∃ D : InfoGeometry.Canonical.NoncommutativeOperatorBridge.NoncommDerivation ℝ
        (Matrix (Fin 2) (Fin 2) ℝ),
        ∀ A, D A = A * (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) := by
  rintro ⟨D, hform⟩
  have h := D.leibniz (1 : Matrix (Fin 2) (Fin 2) ℝ) 1
  rw [one_mul, hform] at h
  norm_num [Matrix.mul_apply] at h

/-- Every `n × n` matrix belongs to `stateCentralizer` of `Matrix.traceLinearMap n R R`. -/
theorem traceLinearMap_stateCentralizer_eq_top :
    stateCentralizer R (Matrix n n R) (Matrix.traceLinearMap n R R) = ⊤ := by
  rw [eq_top_iff]
  intro A _ B
  change Matrix.trace (A * B) = Matrix.trace (B * A)
  exact Matrix.trace_mul_comm A B

/-- **KMM Prop. 4.8 & Prop. 6.16 (Descent Identity)**: for every skew matrix `ξᵀ = -ξ`
    in `so(n)` and arbitrary `u, v ∈ gl(n)`, `g_I([ξ, u], v) + g_I(u, [ξ, v]) = 0`. -/
theorem kmmProp616_skew_descent (ξ u v : Matrix n n R) (hξ : ξᵀ = -ξ) :
    kmmDescentMetric (R := R) (n := n) (ξ * u - u * ξ) v +
      kmmDescentMetric (R := R) (n := n) u (ξ * v - v * ξ) = 0 := by
  change Matrix.trace (((ξ * u - u * ξ) + (ξ * u - u * ξ)ᵀ) * (v + vᵀ)) +
      Matrix.trace ((u + uᵀ) * ((ξ * v - v * ξ) + (ξ * v - v * ξ)ᵀ)) = 0
  have hcomm : ∀ x : Matrix n n R,
      (ξ * x - x * ξ) + (ξ * x - x * ξ)ᵀ = ξ * (x + xᵀ) - (x + xᵀ) * ξ := by
    intro x
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, hξ, neg_mul, mul_neg]
    rw [mul_add, add_mul]
    abel
  rw [hcomm u, hcomm v]
  let S := u + uᵀ
  let T := v + vᵀ
  have h1 : (ξ * S - S * ξ) * T = ξ * (S * T) - S * (ξ * T) := by
    rw [sub_mul, Matrix.mul_assoc, Matrix.mul_assoc]
  have h2 : S * (ξ * T - T * ξ) = S * (ξ * T) - (S * T) * ξ := by
    rw [mul_sub, Matrix.mul_assoc]
  change Matrix.trace ((ξ * S - S * ξ) * T) + Matrix.trace (S * (ξ * T - T * ξ)) = 0
  rw [h1, h2, ← Matrix.trace_add]
  have hsum : (ξ * (S * T) - S * (ξ * T)) + (S * (ξ * T) - (S * T) * ξ) =
      ξ * (S * T) - (S * T) * ξ := by
    abel
  rw [hsum, sub_eq_add_neg, Matrix.trace_add, Matrix.trace_neg,
    Matrix.trace_mul_comm ξ (S * T), add_neg_cancel]

/-- **KMM Prop. 6.16 ↔ `operatorialKillingLieSubalgebra`**: every skew generator `ξ ∈ so(n)`
    induces a genuine inner derivation inside `operatorialKillingLieSubalgebra` for `(tr, g_I)`. -/
theorem kmmProp616_innerDeriv_mem_operatorialKilling (ξ : Matrix n n R) (hξ : ξᵀ = -ξ) :
    NoncommDerivation.innerDeriv (R := R) ξ ∈
      operatorialKillingLieSubalgebra R (Matrix n n R)
        (Matrix.traceLinearMap n R R) (kmmDescentMetric (R := R) (n := n)) := by
  refine ⟨fun a => ?_, fun u v => ?_⟩
  · change Matrix.trace (ξ * a - a * ξ) = 0
    rw [sub_eq_add_neg, Matrix.trace_add, Matrix.trace_neg,
      Matrix.trace_mul_comm ξ a, add_neg_cancel]
  · exact kmmProp616_skew_descent ξ u v hξ

end QuotientDescentProp616

noncomputable section RealGeometry

-- ============================================================================
-- SECTION 2: KMM Thm 5.5, Thm 6.8 & Cor. 6.11–6.12 (Square-Root Isometry & Hellinger)
-- ============================================================================

section SquareRootAndHellinger

open Finset
open InfoGeometry.Canonical.FiniteFisherRaoSquareRoot
open InfoGeometry.Algebra.BhattacharyyaFisherRaoBridge

variable {ι : Type*} [Fintype ι]

/-- KMM eq. (5.8) `1/4`-scaled Fisher–Rao bilinear form on finite probability densities. -/
def kmmFisherRaoPair (P : StrictProbability ι) (h k : ι → ℝ) : ℝ :=
  (1 / 4 : ℝ) * P.fisherPair h k

/-- Differential of the unit-sphere square-root map `p ↦ √p`: `h ↦ h / (2 √p)` (KMM Thm 5.5). -/
def unitSqrtDifferential (P : StrictProbability ι) : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun h := fun i => h i / (2 * Real.sqrt (P.probability i))
  map_add' h k := by
    funext i
    simp [add_div]
  map_smul' r h := by
    funext i
    simp [smul_eq_mul, mul_div_assoc]

@[simp] theorem unitSqrtDifferential_apply (P : StrictProbability ι) (h : ι → ℝ) (i : ι) :
    unitSqrtDifferential P h i = h i / (2 * Real.sqrt (P.probability i)) := rfl

/-- **KMM Thm 5.5 (Finite Space Square-Root Isometry)**: `p ↦ √p` pulls back the standard
    Euclidean `L²` inner product on the unit sphere to `kmmFisherRaoPair`. -/
theorem kmm_sqrt_isometry (P : StrictProbability ι) (h k : ι → ℝ) :
    P.euclideanPair (unitSqrtDifferential P h) (unitSqrtDifferential P k) =
      kmmFisherRaoPair P h k := by
  have hscale : ∀ u : ι → ℝ,
      unitSqrtDifferential P u = (1 / 2 : ℝ) • P.twoSqrtDifferential u := by
    intro u
    funext i
    simp [unitSqrtDifferential, StrictProbability.twoSqrtDifferential]
    ring
  rw [hscale h, hscale k]
  have hpair :
      P.euclideanPair ((1 / 2 : ℝ) • P.twoSqrtDifferential h)
          ((1 / 2 : ℝ) • P.twoSqrtDifferential k) =
        (1 / 4 : ℝ) * P.euclideanPair (P.twoSqrtDifferential h) (P.twoSqrtDifferential k) := by
    unfold StrictProbability.euclideanPair
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hpair, StrictProbability.euclideanPair_twoSqrtDifferential]
  rfl

/-- Squared Hellinger distance between discrete nonnegative vectors `∑ (√pᵢ - √qᵢ)²`. -/
def hellingerDistSq (p q : ι → ℝ) : ℝ :=
  ∑ i : ι, (Real.sqrt (p i) - Real.sqrt (q i)) ^ 2

/-- Hellinger squared distance identity: `dist_H²(p, q) = 2 (1 - BC(p, q))`. -/
theorem hellingerDistSq_eq_two_mul_one_sub_bc {n : ℕ}
    (P Q : StrictProbability (Fin n)) :
    hellingerDistSq P.probability Q.probability =
      2 * (1 - bhattacharyyaCoeff P.probability Q.probability) := by
  unfold hellingerDistSq bhattacharyyaCoeff
  have hterm : ∀ i : Fin n,
      (Real.sqrt (P.probability i) - Real.sqrt (Q.probability i)) ^ 2 =
        P.probability i + Q.probability i - 2 * Real.sqrt (P.probability i * Q.probability i) := by
    intro i
    have hp := (P.probability_pos i).le
    have hq := (Q.probability_pos i).le
    rw [sub_sq, Real.sq_sqrt hp, Real.sq_sqrt hq, Real.sqrt_mul hp]
    ring
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    P.sum_probability, Q.sum_probability]
  ring

theorem bhattacharyyaCoeff_nonneg {n : ℕ} (P Q : StrictProbability (Fin n)) :
    0 ≤ bhattacharyyaCoeff P.probability Q.probability := by
  unfold bhattacharyyaCoeff
  exact Finset.sum_nonneg fun i _ =>
    Real.sqrt_nonneg (P.probability i * Q.probability i)

theorem bhattacharyyaCoeff_le_one {n : ℕ} (P Q : StrictProbability (Fin n)) :
    bhattacharyyaCoeff P.probability Q.probability ≤ 1 := by
  unfold bhattacharyyaCoeff
  have hle : ∀ i : Fin n,
      Real.sqrt (P.probability i * Q.probability i) ≤
        (P.probability i + Q.probability i) / 2 := by
    intro i
    have hp := (P.probability_pos i).le
    have hq := (Q.probability_pos i).le
    have hs := sq_nonneg (Real.sqrt (P.probability i) - Real.sqrt (Q.probability i))
    have hps := Real.sq_sqrt hp
    have hqs := Real.sq_sqrt hq
    have hm := Real.sqrt_mul hp (Q.probability i)
    rw [hm]
    nlinarith
  calc ∑ i : Fin n, Real.sqrt (P.probability i * Q.probability i)
      ≤ ∑ i : Fin n, (P.probability i + Q.probability i) / 2 :=
        Finset.sum_le_sum fun i _ => hle i
    _ = 1 := by
        simp_rw [add_div]
        rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div,
          P.sum_probability, Q.sum_probability]
        norm_num

/-- KMM Thm 6.8 unit-sphere geodesic distance `dist_FR(p, q) = arccos(BC(p, q))`. -/
def kmmUnitSphereFisherRaoDist {n : ℕ} (P Q : StrictProbability (Fin n)) : ℝ :=
  Real.arccos (bhattacharyyaCoeff P.probability Q.probability)

/-- **KMM Thm 6.8 & Cor. 6.11–6.12**: chordal squared Hellinger distance equals
    `2 (1 - cos(dist_FR)) = 4 sin²(dist_FR / 2)`. -/
theorem hellingerDistSq_eq_spherical {n : ℕ} (P Q : StrictProbability (Fin n)) :
    hellingerDistSq P.probability Q.probability =
        2 * (1 - Real.cos (kmmUnitSphereFisherRaoDist P Q)) ∧
      hellingerDistSq P.probability Q.probability =
        4 * (Real.sin (kmmUnitSphereFisherRaoDist P Q / 2)) ^ 2 := by
  have h0 : 0 ≤ bhattacharyyaCoeff P.probability Q.probability := bhattacharyyaCoeff_nonneg P Q
  have h1 : bhattacharyyaCoeff P.probability Q.probability ≤ 1 := bhattacharyyaCoeff_le_one P Q
  have hcos : Real.cos (kmmUnitSphereFisherRaoDist P Q) =
      bhattacharyyaCoeff P.probability Q.probability := by
    unfold kmmUnitSphereFisherRaoDist
    exact Real.cos_arccos (by linarith) h1
  have hhel := hellingerDistSq_eq_two_mul_one_sub_bc P Q
  have htrig : 1 - Real.cos (kmmUnitSphereFisherRaoDist P Q) =
      2 * (Real.sin (kmmUnitSphereFisherRaoDist P Q / 2)) ^ 2 := by
    have hdbl := Real.cos_two_mul (kmmUnitSphereFisherRaoDist P Q / 2)
    have hpyth := Real.sin_sq_add_cos_sq (kmmUnitSphereFisherRaoDist P Q / 2)
    have harg : 2 * (kmmUnitSphereFisherRaoDist P Q / 2) = kmmUnitSphereFisherRaoDist P Q := by
      ring
    rw [harg] at hdbl
    linarith
  refine ⟨?_, ?_⟩
  · rw [hhel, hcos]
  · rw [hhel, ← hcos, htrig]
    ring

/-- Normalization bridge: `AmariSurprisalIwasawa.fisherRaoDistance` uses the radius-2 sphere
    (`2 * arccos(BC)`), equal to `2 * kmmUnitSphereFisherRaoDist`. -/
theorem positiveDist_fisherRaoDistance_eq_two_mul_kmmDist {D : ℕ}
    (P Q : InfoGeometry.Physics.AmariSurprisalIwasawa.PositiveDist D) :
    InfoGeometry.Physics.AmariSurprisalIwasawa.fisherRaoDistance P Q =
      2 * Real.arccos (bhattacharyyaCoeff P.p Q.p) := by
  rfl

end SquareRootAndHellinger

-- ============================================================================
-- SECTION 3: KMM Thm 6.27 & Thm 6.29 (Finite Madelung Kähler Isometry)
-- ============================================================================

section MadelungKahlerIsometry

open Finset
open InfoGeometry.Canonical.FiniteFisherRaoSquareRoot

variable {ι : Type*} [Fintype ι]

/-- Complex Madelung wavefunction `ψᵢ(ρ, θ) = √(ρᵢ) * exp(i θᵢ / 2)` matching KMM (6.25)–(6.26). -/
def madelungWave (ρ θ : ι → ℝ) (i : ι) : ℂ :=
  ((Real.sqrt (ρ i) : ℝ) : ℂ) * Complex.exp (Complex.I * ((θ i / 2 : ℝ) : ℂ))

/-- Tangent variation `(dρᵢ / (2 ρᵢ) + i dθᵢ / 2) * ψᵢ` of `madelungWave`. -/
def madelungTangent (ρ θ dρ dθ : ι → ℝ) (i : ι) : ℂ :=
  (((dρ i / (2 * ρ i) : ℝ) : ℂ) + Complex.I * ((dθ i / 2 : ℝ) : ℂ)) * madelungWave ρ θ i

/-- Hermitian inner product `⟨u, v⟩ = ∑ᵢ star(uᵢ) * vᵢ` on `ι → ℂ`. -/
def complexInner (u v : ι → ℂ) : ℂ :=
  ∑ i : ι, star (u i) * v i

/-- Projective Fubini–Study quadratic form (KMM eq. 6.26). -/
def fubiniStudyNormSq (ψ dψ : ι → ℂ) : ℝ :=
  (complexInner dψ dψ).re / (complexInner ψ ψ).re -
    Complex.normSq (complexInner ψ dψ) / ((complexInner ψ ψ).re) ^ 2

/-- Sasaki–Fisher–Rao quadratic form on `T* Dens` (KMM eq. 6.25). -/
def sasakiFisherRaoNormSq (ρ dρ dθ : ι → ℝ) : ℝ :=
  (1 / 4 : ℝ) * ∑ i : ι, ((dρ i / ρ i) ^ 2 + (dθ i) ^ 2) * ρ i

private theorem exp_imag_unit_norm (t : ℝ) :
    star (Complex.exp (Complex.I * (t : ℂ))) * Complex.exp (Complex.I * (t : ℂ)) = 1 := by
  have hconj : star (Complex.exp (Complex.I * (t : ℂ))) = Complex.exp (-(Complex.I * (t : ℂ))) := by
    rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
    congr 1
    ring
  rw [hconj, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]

private theorem madelungWave_norm_sq_term {ρ : ι → ℝ} (θ : ι → ℝ)
    (hpos : ∀ i, 0 < ρ i) (i : ι) :
    star (madelungWave ρ θ i) * madelungWave ρ θ i = ((ρ i : ℝ) : ℂ) := by
  unfold madelungWave
  rw [star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
  calc (star (Complex.exp (Complex.I * ((θ i / 2 : ℝ) : ℂ))) *
          ((Real.sqrt (ρ i) : ℝ) : ℂ)) *
          (((Real.sqrt (ρ i) : ℝ) : ℂ) * Complex.exp (Complex.I * ((θ i / 2 : ℝ) : ℂ)))
      = (((Real.sqrt (ρ i) * Real.sqrt (ρ i) : ℝ) : ℂ)) *
          (star (Complex.exp (Complex.I * ((θ i / 2 : ℝ) : ℂ))) *
            Complex.exp (Complex.I * ((θ i / 2 : ℝ) : ℂ))) := by
          push_cast; ring
    _ = ((ρ i : ℝ) : ℂ) * 1 := by
          rw [Real.mul_self_sqrt (hpos i).le, exp_imag_unit_norm]
    _ = ((ρ i : ℝ) : ℂ) := mul_one _

/-- Unit normalization `⟨ψ, ψ⟩ = 1` for every `P : StrictProbability ι`. -/
theorem madelungWave_normSq_eq_one (P : StrictProbability ι) (θ : ι → ℝ) :
    complexInner (madelungWave P.probability θ) (madelungWave P.probability θ) = 1 := by
  unfold complexInner
  simp_rw [madelungWave_norm_sq_term θ P.probability_pos]
  rw [← Complex.ofReal_sum, P.sum_probability, Complex.ofReal_one]

/-- Horizontal orthogonality `⟨ψ, dψ⟩ = 0` under KMM constraint (6.24):
    `∑ dρᵢ = 0` and `∑ dθᵢ ρᵢ = 0`. -/
theorem madelungWave_inner_tangent_eq_zero
    (P : StrictProbability ι) (θ dρ dθ : ι → ℝ)
    (hdρ : ∑ i : ι, dρ i = 0)
    (hdθ : ∑ i : ι, dθ i * P.probability i = 0) :
    complexInner (madelungWave P.probability θ) (madelungTangent P.probability θ dρ dθ) = 0 := by
  unfold complexInner madelungTangent
  have hterm : ∀ i : ι,
      star (madelungWave P.probability θ i) *
        ((((dρ i / (2 * P.probability i) : ℝ) : ℂ) + Complex.I * ((dθ i / 2 : ℝ) : ℂ)) *
          madelungWave P.probability θ i) =
      (((dρ i / 2 : ℝ) : ℂ) + Complex.I * (((dθ i * P.probability i / 2 : ℝ) : ℂ))) := by
    intro i
    have hmul : star (madelungWave P.probability θ i) *
        ((((dρ i / (2 * P.probability i) : ℝ) : ℂ) + Complex.I * ((dθ i / 2 : ℝ) : ℂ)) *
          madelungWave P.probability θ i) =
        (((dρ i / (2 * P.probability i) : ℝ) : ℂ) + Complex.I * ((dθ i / 2 : ℝ) : ℂ)) *
          (star (madelungWave P.probability θ i) * madelungWave P.probability θ i) := by
      ring
    rw [hmul, madelungWave_norm_sq_term θ P.probability_pos i]
    have hne : P.probability i ≠ 0 := (P.probability_pos i).ne'
    have hr : (dρ i / (2 * P.probability i)) * P.probability i = dρ i / 2 := by
      field_simp [hne]
    calc (((dρ i / (2 * P.probability i) : ℝ) : ℂ) + Complex.I * ((dθ i / 2 : ℝ) : ℂ)) *
            ((P.probability i : ℝ) : ℂ)
        = ((((dρ i / (2 * P.probability i)) * P.probability i : ℝ) : ℂ)) +
            Complex.I * ((((dθ i * P.probability i / 2 : ℝ) : ℂ))) := by
          push_cast
          ring
      _ = ((dρ i / 2 : ℝ) : ℂ) + Complex.I * (((dθ i * P.probability i / 2 : ℝ) : ℂ)) := by
          rw [hr]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1 : (∑ i : ι, ((dρ i / 2 : ℝ) : ℂ)) = 0 := by
    rw [← Complex.ofReal_sum]
    have hs : ∑ i : ι, dρ i / 2 = (∑ i : ι, dρ i) / 2 := by rw [← Finset.sum_div]
    rw [hs, hdρ, zero_div, Complex.ofReal_zero]
  have h2 : Complex.I * ∑ i : ι, ((dθ i * P.probability i / 2 : ℝ) : ℂ) = 0 := by
    rw [← Complex.ofReal_sum]
    have hs : ∑ i : ι, dθ i * P.probability i / 2 = (∑ i : ι, dθ i * P.probability i) / 2 := by
      rw [← Finset.sum_div]
    rw [hs, hdθ, zero_div, Complex.ofReal_zero, mul_zero]
  rw [h1, h2, add_zero]

private theorem complexInner_madelungTangent
    (P : StrictProbability ι) (θ dρ₁ dθ₁ dρ₂ dθ₂ : ι → ℝ) :
    complexInner (madelungTangent P.probability θ dρ₁ dθ₁)
        (madelungTangent P.probability θ dρ₂ dθ₂) =
      ∑ i : ι,
        (((((dρ₁ i / (2 * P.probability i)) * (dρ₂ i / (2 * P.probability i)) +
            (dθ₁ i / 2) * (dθ₂ i / 2)) * P.probability i : ℝ) : ℂ) +
        Complex.I *
          ((((dρ₁ i / (2 * P.probability i)) * (dθ₂ i / 2) -
            (dθ₁ i / 2) * (dρ₂ i / (2 * P.probability i))) * P.probability i : ℝ) : ℂ)) := by
  unfold complexInner madelungTangent
  refine Finset.sum_congr rfl fun i _ => ?_
  set a₁ : ℝ := dρ₁ i / (2 * P.probability i)
  set b₁ : ℝ := dθ₁ i / 2
  set a₂ : ℝ := dρ₂ i / (2 * P.probability i)
  set b₂ : ℝ := dθ₂ i / 2
  set c₁ : ℂ := (a₁ : ℂ) + Complex.I * (b₁ : ℂ)
  set c₂ : ℂ := (a₂ : ℂ) + Complex.I * (b₂ : ℂ)
  have hstar_c₁ : star c₁ = (a₁ : ℂ) - Complex.I * (b₁ : ℂ) := by
    dsimp only [c₁]
    rw [star_add, star_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal,
      ← Complex.star_def, Complex.star_def, Complex.conj_I]
    ring
  calc star (c₁ * madelungWave P.probability θ i) * (c₂ * madelungWave P.probability θ i)
      = (star c₁ * c₂) * (star (madelungWave P.probability θ i) * madelungWave P.probability θ i) := by
        rw [star_mul]; ring
    _ = (star c₁ * c₂) * ((P.probability i : ℝ) : ℂ) := by
        rw [madelungWave_norm_sq_term θ P.probability_pos i]
    _ = ((((a₁ * a₂ + b₁ * b₂) * P.probability i : ℝ) : ℂ) +
        Complex.I * (((a₁ * b₂ - b₁ * a₂) * P.probability i : ℝ) : ℂ)) := by
        rw [hstar_c₁]
        dsimp only [c₂]
        push_cast
        linear_combination
          (-((b₁ : ℂ) * (b₂ : ℂ) * (P.probability i : ℂ))) * Complex.I_mul_I

/-- **KMM Thm 6.29 (Finite Madelung Riemannian Isometry)**: under KMM constraint (6.24),
    the Fubini–Study norm squared equals the Sasaki–Fisher–Rao norm squared identically. -/
theorem madelung_fubiniStudy_eq_sasakiFisherRao
    (P : StrictProbability ι) (θ dρ dθ : ι → ℝ)
    (hdρ : ∑ i : ι, dρ i = 0)
    (hdθ : ∑ i : ι, dθ i * P.probability i = 0) :
    fubiniStudyNormSq (madelungWave P.probability θ)
        (madelungTangent P.probability θ dρ dθ) =
      sasakiFisherRaoNormSq P.probability dρ dθ := by
  unfold fubiniStudyNormSq sasakiFisherRaoNormSq
  rw [madelungWave_normSq_eq_one P θ,
    madelungWave_inner_tangent_eq_zero P θ dρ dθ hdρ hdθ,
    Complex.one_re, Complex.normSq_zero, div_one, zero_div, sub_zero]
  rw [complexInner_madelungTangent, Complex.re_sum]
  have hre : ∀ i : ι,
      (((((dρ i / (2 * P.probability i)) * (dρ i / (2 * P.probability i)) +
          (dθ i / 2) * (dθ i / 2)) * P.probability i : ℝ) : ℂ) +
        Complex.I *
          ((((dρ i / (2 * P.probability i)) * (dθ i / 2) -
            (dθ i / 2) * (dρ i / (2 * P.probability i))) * P.probability i : ℝ) : ℂ)).re =
      (1 / 4 : ℝ) * (((dρ i / P.probability i) ^ 2 + (dθ i) ^ 2) * P.probability i) := by
    intro i
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, zero_mul]
    ring
  simp_rw [hre, ← Finset.mul_sum]

/-- **KMM Thm 6.27 (Finite Symplectic Pullback)**: the Fubini–Study symplectic 2-form
    pulls back under the Madelung transform to the canonical cotangent symplectic pairing. -/
theorem madelung_symplectic_pullback
    (P : StrictProbability ι) (θ dρ₁ dθ₁ dρ₂ dθ₂ : ι → ℝ) :
    2 * (complexInner (madelungTangent P.probability θ dρ₁ dθ₁)
        (madelungTangent P.probability θ dρ₂ dθ₂)).im =
      (1 / 2 : ℝ) * ∑ i : ι, (dρ₁ i * dθ₂ i - dθ₁ i * dρ₂ i) := by
  rw [complexInner_madelungTangent, Complex.im_sum]
  have him : ∀ i : ι,
      (((((dρ₁ i / (2 * P.probability i)) * (dρ₂ i / (2 * P.probability i)) +
          (dθ₁ i / 2) * (dθ₂ i / 2)) * P.probability i : ℝ) : ℂ) +
        Complex.I *
          ((((dρ₁ i / (2 * P.probability i)) * (dθ₂ i / 2) -
            (dθ₁ i / 2) * (dρ₂ i / (2 * P.probability i))) * P.probability i : ℝ) : ℂ)).im =
      (1 / 4 : ℝ) * (dρ₁ i * dθ₂ i - dθ₁ i * dρ₂ i) := by
    intro i
    have hne : P.probability i ≠ 0 := (P.probability_pos i).ne'
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, zero_mul, one_mul, zero_add]
    field_simp [hne]
    ring
  simp_rw [him, ← Finset.mul_sum]
  ring

/-- Cotangent-bundle almost-complex structure on `T* Dens` matching multiplication by `i` on
    `madelungTangent` (equals `-J` relative to KMM 2018 `arXiv:1807.07172v2` Cor. 3.4, eq. 17
    under the opposite sign convention `J_2018(ρ̇, θ̇) = (θ̇ ρ, -ρ̇ / ρ)`). -/
def madelungJ_rho (ρ dθ : ι → ℝ) (i : ι) : ℝ :=
  -(ρ i * dθ i)

/-- Phase component of the almost-complex structure `J(dρ, dθ) = (-ρ dθ, dρ / ρ)`. -/
def madelungJ_theta (ρ dρ : ι → ℝ) (i : ι) : ℝ :=
  dρ i / ρ i

/-- Polarized bilinear form of the Sasaki–Fisher–Rao metric (KMM 2018 eq. 15). -/
def sasakiFisherRaoBilinear (ρ dρ₁ dθ₁ dρ₂ dθ₂ : ι → ℝ) : ℝ :=
  (1 / 4 : ℝ) * ∑ i : ι, ((dρ₁ i / ρ i) * (dρ₂ i / ρ i) + dθ₁ i * dθ₂ i) * ρ i

/-- `madelungJ² = -id` pointwise on positive probability densities. -/
theorem madelungJ_sq (P : StrictProbability ι) (dρ dθ : ι → ℝ) (i : ι) :
    madelungJ_rho P.probability (madelungJ_theta P.probability dρ) i = -dρ i ∧
      madelungJ_theta P.probability (madelungJ_rho P.probability dθ) i = -dθ i := by
  have hne : P.probability i ≠ 0 := (P.probability_pos i).ne'
  unfold madelungJ_rho madelungJ_theta
  constructor <;> field_simp [hne]

/-- `madelungJ` preserves the horizontal distribution `∑ dρ = 0`, `∑ dθ ρ = 0` (KMM eq. 6.24). -/
theorem madelungJ_preserves_horizontal (P : StrictProbability ι) (dρ dθ : ι → ℝ)
    (hdρ : ∑ i : ι, dρ i = 0)
    (hdθ : ∑ i : ι, dθ i * P.probability i = 0) :
    (∑ i : ι, madelungJ_rho P.probability dθ i = 0) ∧
      (∑ i : ι, madelungJ_theta P.probability dρ i * P.probability i = 0) := by
  unfold madelungJ_rho madelungJ_theta
  constructor
  · rw [Finset.sum_neg_distrib]
    have hcomm : ∑ i : ι, P.probability i * dθ i = ∑ i : ι, dθ i * P.probability i :=
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hcomm, hdθ, neg_zero]
  · have hdiv : ∀ i : ι, (dρ i / P.probability i) * P.probability i = dρ i :=
      fun i => div_mul_cancel₀ _ (P.probability_pos i).ne'
    simp_rw [hdiv]
    exact hdρ

/-- Infinitesimal equivariance: `dΦ(J(dρ, dθ)) = i * dΦ(dρ, dθ)`. -/
theorem madelungTangent_madelungJ (P : StrictProbability ι) (θ dρ dθ : ι → ℝ) (i : ι) :
    madelungTangent P.probability θ
        (madelungJ_rho P.probability dθ) (madelungJ_theta P.probability dρ) i =
      Complex.I * madelungTangent P.probability θ dρ dθ i := by
  have hne : P.probability i ≠ 0 := (P.probability_pos i).ne'
  unfold madelungTangent madelungJ_rho madelungJ_theta
  have hre : -(P.probability i * dθ i) / (2 * P.probability i) = -(dθ i / 2) := by
    field_simp [hne]
  have him : (dρ i / P.probability i) / 2 = dρ i / (2 * P.probability i) := by
    field_simp [hne]
  rw [hre, him, ← mul_assoc]
  congr 1
  rw [mul_add, ← mul_assoc Complex.I Complex.I, Complex.I_mul_I, neg_one_mul,
    Complex.ofReal_neg, add_comm]

/-- `J`-invariance of the Sasaki–Fisher–Rao metric: `g_SFR(Jv, Jv) = g_SFR(v, v)`. -/
theorem sasakiFisherRao_madelungJ_invariant (P : StrictProbability ι) (dρ dθ : ι → ℝ) :
    sasakiFisherRaoNormSq P.probability
        (madelungJ_rho P.probability dθ) (madelungJ_theta P.probability dρ) =
      sasakiFisherRaoNormSq P.probability dρ dθ := by
  unfold sasakiFisherRaoNormSq madelungJ_rho madelungJ_theta
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hne : P.probability i ≠ 0 := (P.probability_pos i).ne'
  field_simp [hne]
  ring

/-- Kähler compatibility between Sasaki–Fisher–Rao, `madelungJ`, and the pulled-back symplectic
    2-form `Im ⟨dΦ v₁, dΦ v₂⟩` (KMM 2018 Cor. 3.4 & KMM 2024 Thm 6.27–6.29). -/
theorem madelung_kahler_compatibility (P : StrictProbability ι) (θ dρ₁ dθ₁ dρ₂ dθ₂ : ι → ℝ) :
    sasakiFisherRaoBilinear P.probability
        (madelungJ_rho P.probability dθ₁) (madelungJ_theta P.probability dρ₁) dρ₂ dθ₂ =
      (complexInner (madelungTangent P.probability θ dρ₁ dθ₁)
        (madelungTangent P.probability θ dρ₂ dθ₂)).im := by
  have hsymp := madelung_symplectic_pullback P θ dρ₁ dθ₁ dρ₂ dθ₂
  have him :
      (complexInner (madelungTangent P.probability θ dρ₁ dθ₁)
          (madelungTangent P.probability θ dρ₂ dθ₂)).im =
        (1 / 4 : ℝ) * ∑ i : ι, (dρ₁ i * dθ₂ i - dθ₁ i * dρ₂ i) := by
    linarith
  unfold sasakiFisherRaoBilinear madelungJ_rho madelungJ_theta
  have hterm : ∀ i : ι,
      ((-(P.probability i * dθ₁ i) / P.probability i) * (dρ₂ i / P.probability i) +
        (dρ₁ i / P.probability i) * dθ₂ i) * P.probability i =
      dρ₁ i * dθ₂ i - dθ₁ i * dρ₂ i := by
    intro i
    have hne : P.probability i ≠ 0 := (P.probability_pos i).ne'
    field_simp [hne]
    ring
  simp_rw [hterm]
  rw [him]

end MadelungKahlerIsometry

-- ============================================================================
-- SECTION 4: KMM Thm 7.1, Prop. 7.5 & Thm 7.7 (α-Divergences, Entropy Hessian, & L^p/L^q)
-- ============================================================================

section AlphaDivergenceHolderAndHessian

open Finset
open InfoGeometry.Canonical.FiniteFisherRaoSquareRoot

variable {ι : Type*} [Fintype ι]

/-- Exponent `p(α) = 2 / (1 - α)` (KMM Thm 7.7). -/
def holderP (α : ℝ) : ℝ := 2 / (1 - α)

/-- Dual exponent `q(α) = 2 / (1 + α) = holderP(-α)` (KMM Thm 7.7). -/
def holderQ (α : ℝ) : ℝ := 2 / (1 + α)

theorem holderP_neg_eq_holderQ (α : ℝ) : holderP (-α) = holderQ α := by
  unfold holderP holderQ
  rw [sub_neg_eq_add]

theorem holderP_zero_eq_two : holderP 0 = 2 := by
  unfold holderP
  rw [sub_zero, div_one]

theorem holderP_gt_one {α : ℝ} (hlo : -1 < α) (hhi : α < 1) : 1 < holderP α := by
  unfold holderP
  have h1 : 0 < 1 - α := sub_pos.mpr hhi
  have h2 : 1 - α < 2 := by
    calc 1 - α < 1 - (-1) := sub_lt_sub_left hlo 1
      _ = 2 := by norm_num
  rw [one_lt_div h1]
  exact h2

theorem holderQ_gt_one {α : ℝ} (hlo : -1 < α) (hhi : α < 1) : 1 < holderQ α := by
  unfold holderQ
  have h1 : 0 < 1 + α := by
    calc (0 : ℝ) = -1 + 1 := by norm_num
      _ < α + 1 := add_lt_add_left hlo 1
      _ = 1 + α := add_comm α 1
  have h2 : 1 + α < 2 := by
    calc 1 + α = α + 1 := add_comm 1 α
      _ < 1 + 1 := add_lt_add_left hhi 1
      _ = 2 := by norm_num
  rw [one_lt_div h1]
  exact h2

/-- **KMM Thm 7.7 ($L^p/L^q$ Hölder Conjugacy)**: for `α ∈ (-1, 1)`, `p(α) = 2/(1-α)` and
    `q(α) = 2/(1+α)` are exact Mathlib `Real.HolderConjugate` exponents. -/
theorem holderConjugate_holderP_holderQ {α : ℝ} (hlo : -1 < α) (hhi : α < 1) :
    Real.HolderConjugate (holderP α) (holderQ α) where
  inv_add_inv_eq_inv := by
    unfold holderP holderQ
    rw [inv_div, inv_div, inv_one]
    ring
  left_pos := lt_trans zero_lt_one (holderP_gt_one hlo hhi)
  right_pos := lt_trans zero_lt_one (holderQ_gt_one hlo hhi)

/-- KMM eq. (7.1) finite `α`-divergence on discrete densities:
    `D^{(α)}(p, q) = (1 / (1 - α²)) (1 - ∑ᵢ pᵢ^{(1-α)/2} qᵢ^{(1+α)/2})`. -/
def kmmAlphaDiv (α : ℝ) (p q : ι → ℝ) : ℝ :=
  (1 / (1 - α ^ 2)) * (1 - ∑ i : ι, (p i) ^ ((1 - α) / 2) * (q i) ^ ((1 + α) / 2))

/-- The finite KMM `α`-divergence is nonnegative for strictly positive
probability vectors when `-1 < α < 1`. The pointwise estimate is the
weighted AM-GM inequality with the conjugate Hölder weights. -/
theorem kmmAlphaDiv_nonneg (α : ℝ) (P Q : StrictProbability ι)
    (hlo : -1 < α) (hhi : α < 1) :
    0 ≤ kmmAlphaDiv α P.probability Q.probability := by
  have hconj := holderConjugate_holderP_holderQ hlo hhi
  have hw₁ : 0 ≤ (1 - α) / 2 :=
    div_nonneg (sub_nonneg.mpr hhi.le) (by norm_num)
  have hw₂ : 0 ≤ (1 + α) / 2 :=
    div_nonneg (by linarith) (by norm_num)
  have hweights : (1 - α) / 2 + (1 + α) / 2 = 1 := by
    simpa [holderP, holderQ, inv_div, inv_one] using hconj.inv_add_inv_eq_inv
  have hterm (i : ι) :
      P.probability i ^ ((1 - α) / 2) * Q.probability i ^ ((1 + α) / 2) ≤
        ((1 - α) / 2) * P.probability i + ((1 + α) / 2) * Q.probability i :=
    Real.geom_mean_le_arith_mean2_weighted hw₁ hw₂
      (P.probability_pos i).le (Q.probability_pos i).le hweights
  have hsum_le :
      (∑ i : ι, P.probability i ^ ((1 - α) / 2) *
        Q.probability i ^ ((1 + α) / 2)) ≤ 1 := by
    calc
      _ ≤ ∑ i : ι,
          (((1 - α) / 2) * P.probability i +
            ((1 + α) / 2) * Q.probability i) :=
        Finset.sum_le_sum fun i _ => hterm i
      _ = ((1 - α) / 2) * 1 + ((1 + α) / 2) * 1 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          P.sum_probability, Q.sum_probability]
      _ = 1 := by rw [mul_one, mul_one]; linarith
  have hleft : 0 < 1 - α := sub_pos.mpr hhi
  have hright : 0 < 1 + α := by linarith
  have hden : 0 < 1 - α ^ 2 := by
    have hprod := mul_pos hleft hright
    nlinarith
  unfold kmmAlphaDiv
  exact mul_nonneg (div_nonneg (by norm_num) hden.le)
    (sub_nonneg.mpr hsum_le)

/-- Contrast skew-symmetry `D^{(-α)}(p, q) = D^{(α)}(q, p)` (KMM eq. 7.1). -/
theorem kmmAlphaDiv_neg_eq_swap (α : ℝ) (p q : ι → ℝ) :
    kmmAlphaDiv (-α) p q = kmmAlphaDiv α q p := by
  unfold kmmAlphaDiv
  have hsq : (-α) ^ 2 = α ^ 2 := by ring
  rw [hsq, sub_neg_eq_add, ← sub_eq_add_neg 1 α]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm]

theorem kmmAlphaDiv_self (α : ℝ) (P : StrictProbability ι) :
    kmmAlphaDiv α P.probability P.probability = 0 := by
  unfold kmmAlphaDiv
  have hsum : ∑ i : ι,
      P.probability i ^ ((1 - α) / 2) * P.probability i ^ ((1 + α) / 2) = 1 := by
    have hterm : ∀ i : ι,
        P.probability i ^ ((1 - α) / 2) * P.probability i ^ ((1 + α) / 2) =
          P.probability i := by
      intro i
      rw [← Real.rpow_add (P.probability_pos i)]
      have hexp : (1 - α) / 2 + (1 + α) / 2 = 1 := by ring
      rw [hexp, Real.rpow_one]
    simp_rw [hterm]
    exact P.sum_probability
  rw [hsum, sub_self, mul_zero]

/-- Exact dilation formula when the second positive vector is `c • P`. It
isolates the normalization dependence of the finite `α`-divergence: unless
`c = 1`, the dilated vector is outside the probability simplex. -/
theorem kmmAlphaDiv_dilated_probability (α c : ℝ) (P : StrictProbability ι)
    (hc : 0 < c) :
    kmmAlphaDiv α P.probability (fun i => c * P.probability i) =
      (1 / (1 - α ^ 2)) * (1 - c ^ ((1 + α) / 2)) := by
  let a : ℝ := (1 - α) / 2
  let b : ℝ := (1 + α) / 2
  have hab : a + b = 1 := by dsimp [a, b]; ring
  have hterm (i : ι) :
      P.probability i ^ a * (c * P.probability i) ^ b =
        c ^ b * P.probability i := by
    calc
      P.probability i ^ a * (c * P.probability i) ^ b =
          P.probability i ^ a * (c ^ b * P.probability i ^ b) := by
            rw [Real.mul_rpow hc.le (P.probability_pos i).le]
      _ = c ^ b * (P.probability i ^ a * P.probability i ^ b) := by ring
      _ = c ^ b * P.probability i ^ (a + b) := by
            rw [← Real.rpow_add (P.probability_pos i)]
      _ = c ^ b * P.probability i := by rw [hab, Real.rpow_one]
  have hsum :
      (∑ i : ι, P.probability i ^ a *
        (c * P.probability i) ^ b) = c ^ b := by
    calc
      _ = ∑ i : ι, c ^ b * P.probability i := by
        apply Finset.sum_congr rfl
        intro i _
        exact hterm i
      _ = c ^ b * ∑ i : ι, P.probability i := by rw [← Finset.mul_sum]
      _ = c ^ b := by rw [P.sum_probability, mul_one]
  unfold kmmAlphaDiv
  simp [a, b, hsum]

/-- Dilating a strict probability vector by a factor above one makes the
finite `α`-divergence negative on the stated open parameter interval. This is
an off-simplex statement, not a counterexample to simplex nonnegativity. -/
theorem kmmAlphaDiv_dilated_probability_neg (α c : ℝ) (P : StrictProbability ι)
    (hα₀ : -1 < α) (hα₁ : α < 1) (hc : 1 < c) :
    kmmAlphaDiv α P.probability (fun i => c * P.probability i) < 0 := by
  rw [kmmAlphaDiv_dilated_probability α c P (lt_trans zero_lt_one hc)]
  have hleft : 0 < 1 - α := sub_pos.mpr hα₁
  have hright : 0 < 1 + α := by linarith [hα₀]
  have hden : 0 < 1 - α ^ 2 := by nlinarith [hleft, hright]
  have hb : 0 < (1 + α) / 2 := by linarith
  have hpow : 1 < c ^ ((1 + α) / 2) := Real.one_lt_rpow hc hb
  exact mul_neg_of_pos_of_neg (one_div_pos.mpr hden) (sub_neg.mpr hpow)

/-- On the open interval `-1 < α < 1`, the finite `α`-divergence vanishes exactly
when its two strictly positive probability vectors agree. The proof uses strictness in
the weighted arithmetic-geometric mean inequality coordinatewise. -/
theorem kmmAlphaDiv_eq_zero_iff (α : ℝ) (P Q : StrictProbability ι)
    (hlo : -1 < α) (hhi : α < 1) :
    kmmAlphaDiv α P.probability Q.probability = 0 ↔ P = Q := by
  constructor
  · intro hdiv
    have hw₁ : 0 < (1 - α) / 2 := div_pos (sub_pos.mpr hhi) (by norm_num)
    have hw₂ : 0 < (1 + α) / 2 := div_pos (by linarith [hlo]) (by norm_num)
    have hweights : (1 - α) / 2 + (1 + α) / 2 = 1 := by ring
    have hden : 0 < 1 - α ^ 2 := by nlinarith
    have hcoef : (1 / (1 - α ^ 2) : ℝ) ≠ 0 := (div_pos one_pos hden).ne'
    have hsum :
        ∑ i : ι, P.probability i ^ ((1 - α) / 2) * Q.probability i ^ ((1 + α) / 2) = 1 := by
      have hmul := mul_eq_zero.mp (by simpa only [kmmAlphaDiv] using hdiv)
      have hzero :
          1 - ∑ i : ι,
              P.probability i ^ ((1 - α) / 2) * Q.probability i ^ ((1 + α) / 2) = 0 :=
        Or.resolve_left hmul hcoef
      exact (sub_eq_zero.mp hzero).symm
    have hgeom_le (i : ι) :
        P.probability i ^ ((1 - α) / 2) * Q.probability i ^ ((1 + α) / 2) ≤
          ((1 - α) / 2) * P.probability i + ((1 + α) / 2) * Q.probability i :=
      Real.geom_mean_le_arith_mean2_weighted hw₁.le hw₂.le
        (P.probability_pos i).le (Q.probability_pos i).le hweights
    have hlinear :
        ∑ i : ι, (((1 - α) / 2) * P.probability i + ((1 + α) / 2) * Q.probability i) = 1 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        P.sum_probability, Q.sum_probability]
      simp only [mul_one]
      linarith
    have hgap_nonneg (i : ι) :
        0 ≤ ((1 - α) / 2) * P.probability i + ((1 + α) / 2) * Q.probability i -
          P.probability i ^ ((1 - α) / 2) * Q.probability i ^ ((1 + α) / 2) :=
      sub_nonneg.mpr (hgeom_le i)
    have hgap_sum :
        ∑ i : ι,
          (((1 - α) / 2) * P.probability i + ((1 + α) / 2) * Q.probability i -
            P.probability i ^ ((1 - α) / 2) * Q.probability i ^ ((1 + α) / 2)) = 0 := by
      rw [Finset.sum_sub_distrib, hlinear, hsum, sub_self]
    have hcoord (i : ι) :
        P.probability i ^ ((1 - α) / 2) * Q.probability i ^ ((1 + α) / 2) =
          ((1 - α) / 2) * P.probability i + ((1 + α) / 2) * Q.probability i := by
      have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hgap_nonneg j).mp hgap_sum i
        (Finset.mem_univ i)
      exact (sub_eq_zero.mp hi).symm
    have hprob : P.probability = Q.probability := by
      funext i
      exact (Real.geom_mean_eq_arith_mean2_weighted_iff_of_pos hw₁ hw₂
        (P.probability_pos i).le (Q.probability_pos i).le hweights).mp (hcoord i)
    cases P with
    | mk p hp hps =>
      cases Q with
      | mk q hq hqs =>
        simp_all
  · rintro rfl
    exact kmmAlphaDiv_self α P

/-- At the literal endpoints, the algebraic formula is zero because its denominator
`1 - α^2` is zero and real division is totalized. This theorem records those values only;
it does not identify the analytic one-sided limits at the endpoints. -/
theorem kmmAlphaDiv_endpoint_eq_zero (P Q : StrictProbability ι) :
    kmmAlphaDiv 1 P.probability Q.probability = 0 ∧
      kmmAlphaDiv (-1) P.probability Q.probability = 0 := by
  constructor <;> simp [kmmAlphaDiv]

/-- Affine path through `P` with velocity `h` at time `t₀`. Positivity is only
needed locally at `t₀` for the derivative theorem below. -/
def kmmAlphaDivAffinePath (P : StrictProbability ι) (h : ι → ℝ) (t₀ t : ℝ) : ι → ℝ :=
  fun i => P.probability i + (t - t₀) * h i

/-- The first-variation expression for `kmmAlphaDiv` along an affine path. -/
def kmmAlphaDivAffineFirstVariation (α : ℝ) (P : StrictProbability ι)
    (h : ι → ℝ) (t₀ t : ℝ) : ℝ :=
  -(1 / (1 - α ^ 2)) * ∑ i : ι,
    P.probability i ^ ((1 - α) / 2) *
      (((1 + α) / 2) * (kmmAlphaDivAffinePath P h t₀ t i) ^ (((1 + α) / 2) - 1) * h i)

/-- On any point where the affine path is coordinatewise positive, the displayed
first-variation formula is the actual derivative of the finite KMM divergence. -/
theorem kmmAlphaDiv_affinePath_hasDerivAt (α : ℝ) (P : StrictProbability ι)
    (h : ι → ℝ) (t₀ t : ℝ)
    (hpos : ∀ i, 0 < kmmAlphaDivAffinePath P h t₀ t i) :
    HasDerivAt
      (fun s => kmmAlphaDiv α P.probability (kmmAlphaDivAffinePath P h t₀ s))
      (kmmAlphaDivAffineFirstVariation α P h t₀ t) t := by
  let a : ℝ := (1 - α) / 2
  let b : ℝ := (1 + α) / 2
  let c : ℝ := 1 / (1 - α ^ 2)
  have hpath (i : ι) :
      HasDerivAt (fun s => kmmAlphaDivAffinePath P h t₀ s i) (h i) t := by
    dsimp [kmmAlphaDivAffinePath]
    convert (((hasDerivAt_id t).sub_const t₀).mul_const (h i)).add_const
      (P.probability i) using 1
    · ext s
      simp only [id_eq]
      ring
    · ring
  have hpow (i : ι) :
      HasDerivAt (fun s => (kmmAlphaDivAffinePath P h t₀ s i) ^ b)
        (b * (kmmAlphaDivAffinePath P h t₀ t i) ^ (b - 1) * h i) t := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      (hpath i).rpow_const (p := b) (Or.inl (hpos i).ne')
  have hterm (i : ι) :
      HasDerivAt (fun s => P.probability i ^ a *
          (kmmAlphaDivAffinePath P h t₀ s i) ^ b)
        (P.probability i ^ a *
          (b * (kmmAlphaDivAffinePath P h t₀ t i) ^ (b - 1) * h i)) t :=
    (hpow i).const_mul (P.probability i ^ a)
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hterm i)
  have hD :
      HasDerivAt
        (fun s => kmmAlphaDiv α P.probability (kmmAlphaDivAffinePath P h t₀ s))
        (-(c * ∑ i : ι, P.probability i ^ a *
          (b * (kmmAlphaDivAffinePath P h t₀ t i) ^ (b - 1) * h i))) t := by
    have houter := ((hasDerivAt_const t 1).sub hsum).const_mul c
    convert houter using 1 <;>
      simp [kmmAlphaDiv, a, b, c, Finset.mul_sum,
        kmmAlphaDivAffinePath, mul_assoc]
  convert hD using 1
  · simp [kmmAlphaDivAffineFirstVariation, a, b, c, mul_assoc]

/-- The derivative of the affine-path first-variation expression at its base
point is the Fisher–Rao quadratic form for every velocity. Unlike the
vanishing first-variation statement above, this second-order identity does not
require the velocity to be tangent to the probability simplex. -/
theorem kmmAlphaDiv_affinePath_firstVariation_deriv_fisherRao (α : ℝ)
    (P : StrictProbability ι) (h : ι → ℝ) (t₀ : ℝ)
    (hden : 1 - α ^ 2 ≠ 0) :
    HasDerivAt (kmmAlphaDivAffineFirstVariation α P h t₀)
      (kmmFisherRaoPair P h h) t₀ := by
  let a : ℝ := (1 - α) / 2
  let b : ℝ := (1 + α) / 2
  let c : ℝ := 1 / (1 - α ^ 2)
  have hab : a + b = 1 := by dsimp [a, b]; ring
  have hpath (i : ι) :
      HasDerivAt (fun t => kmmAlphaDivAffinePath P h t₀ t i) (h i) t₀ := by
    dsimp [kmmAlphaDivAffinePath]
    convert (((hasDerivAt_id t₀).sub_const t₀).mul_const (h i)).add_const
      (P.probability i) using 1
    · ext t
      simp only [id_eq]
      ring
    · ring
  have hpath_at (i : ι) : kmmAlphaDivAffinePath P h t₀ t₀ i = P.probability i := by
    simp [kmmAlphaDivAffinePath]
  have hpow2 (i : ι) :
      HasDerivAt (fun t => (kmmAlphaDivAffinePath P h t₀ t i) ^ (b - 1))
        ((b - 1) * (P.probability i) ^ (b - 2) * h i) t₀ := by
    have hpow2 := (hpath i).rpow_const (p := b - 1) (Or.inl (by
      rw [hpath_at]
      exact (P.probability_pos i).ne'))
    convert hpow2 using 1
    · rw [hpath_at]
      ring
  have hterm2 (i : ι) :
      HasDerivAt (fun t => (P.probability i) ^ a *
          (b * (kmmAlphaDivAffinePath P h t₀ t i) ^ (b - 1) * h i))
        ((P.probability i) ^ a *
          (b * ((b - 1) * (P.probability i) ^ (b - 2) * h i) * h i)) t₀ := by
    convert (hpow2 i).const_mul (b * h i * (P.probability i) ^ a) using 1
    · ext t
      ring
    · ring
  have hsum2 := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hterm2 i)
  have hsecond : HasDerivAt (kmmAlphaDivAffineFirstVariation α P h t₀)
      (-(c * ∑ i : ι, (P.probability i) ^ a *
        (b * ((b - 1) * (P.probability i) ^ (b - 2) * h i) * h i))) t₀ := by
    change HasDerivAt (fun t => -c * ∑ i : ι, (P.probability i) ^ a *
      (b * (kmmAlphaDivAffinePath P h t₀ t i) ^ (b - 1) * h i)) _ t₀
    have hscaled := hsum2.const_mul (-c)
    simpa only [neg_mul] using hscaled
  have hcoord2 (i : ι) : (P.probability i) ^ a *
      (P.probability i) ^ (b - 2) = 1 / P.probability i := by
    rw [← Real.rpow_add (P.probability_pos i), show a + (b - 2) = -1 by linarith [hab],
      Real.rpow_neg_one]
    simp [one_div]
  have hcoeff : -(c * (b * (b - 1))) = (1 / 4 : ℝ) := by
    dsimp [b, c]
    field_simp [hden]
    ring
  have hsum_second :
      ∑ i : ι, (P.probability i) ^ a *
          (b * ((b - 1) * (P.probability i) ^ (b - 2) * h i) * h i) =
        (b * (b - 1)) * ∑ i : ι, h i ^ 2 / P.probability i := by
    calc
      _ = ∑ i : ι, (b * (b - 1)) * (h i ^ 2 / P.probability i) := by
        apply Finset.sum_congr rfl
        intro i _
        calc
          (P.probability i) ^ a *
              (b * ((b - 1) * (P.probability i) ^ (b - 2) * h i) * h i) =
              (b * (b - 1)) *
                ((P.probability i) ^ a * (P.probability i) ^ (b - 2)) * h i ^ 2 := by ring
          _ = (b * (b - 1)) * (h i ^ 2 / P.probability i) := by
            rw [hcoord2 i, div_eq_mul_inv]
            ring
      _ = (b * (b - 1)) * ∑ i : ι, h i ^ 2 / P.probability i := by
        rw [← Finset.mul_sum]
  have hsecond_value :
      -(c * ∑ i : ι, (P.probability i) ^ a *
        (b * ((b - 1) * (P.probability i) ^ (b - 2) * h i) * h i)) =
        kmmFisherRaoPair P h h := by
    rw [hsum_second]
    calc
      -(c * (b * (b - 1) * ∑ i : ι, h i ^ 2 / P.probability i)) =
          (-(c * (b * (b - 1)))) * ∑ i : ι, h i ^ 2 / P.probability i := by ring
      _ = (1 / 4) * ∑ i : ι, h i ^ 2 / P.probability i := by rw [hcoeff]
      _ = kmmFisherRaoPair P h h := by
        unfold kmmFisherRaoPair
        unfold InfoGeometry.Canonical.FiniteFisherRaoSquareRoot.StrictProbability.fisherPair
        simp only [div_eq_mul_inv]
        ring
  simpa [hsecond_value] using hsecond

/-- At a base probability `P`, the first derivative of the affine-path
`α`-divergence vanishes under the simplex tangent condition `∑ h = 0`. The
second component differentiates the displayed first-variation expression at
the base point and gives `kmmFisherRaoPair P h h`. This pointwise result does
not assert that the expression is the derivative on a neighborhood of `t₀`. -/
theorem kmmAlphaDiv_affinePath_firstVariation_fisherRao (α : ℝ) (P : StrictProbability ι)
    (h : ι → ℝ) (t₀ : ℝ) (hden : 1 - α ^ 2 ≠ 0)
    (htangent : ∑ i : ι, h i = 0) :
    HasDerivAt (fun t => kmmAlphaDiv α P.probability (kmmAlphaDivAffinePath P h t₀ t))
      0 t₀ ∧
    HasDerivAt (kmmAlphaDivAffineFirstVariation α P h t₀)
      (kmmFisherRaoPair P h h) t₀ := by
  let a : ℝ := (1 - α) / 2
  let b : ℝ := (1 + α) / 2
  let c : ℝ := 1 / (1 - α ^ 2)
  have hab : a + b = 1 := by dsimp [a, b]; ring
  have hpath (i : ι) :
      HasDerivAt (fun t => kmmAlphaDivAffinePath P h t₀ t i) (h i) t₀ := by
    dsimp [kmmAlphaDivAffinePath]
    convert (((hasDerivAt_id t₀).sub_const t₀).mul_const (h i)).add_const
      (P.probability i) using 1
    · ext t
      simp only [id_eq]
      ring
    · ring
  have hpath_at (i : ι) : kmmAlphaDivAffinePath P h t₀ t₀ i = P.probability i := by
    simp [kmmAlphaDivAffinePath]
  have hpow (i : ι) :
      HasDerivAt (fun t => (kmmAlphaDivAffinePath P h t₀ t i) ^ b)
        (b * (P.probability i) ^ (b - 1) * h i) t₀ := by
    have hpow := (hpath i).rpow_const (p := b) (Or.inl (by
      rw [hpath_at]
      exact (P.probability_pos i).ne'))
    convert hpow using 1
    · rw [hpath_at]
      ring
  have hterm (i : ι) :
      HasDerivAt (fun t => (P.probability i) ^ a *
          (kmmAlphaDivAffinePath P h t₀ t i) ^ b)
        ((P.probability i) ^ a * (b * (P.probability i) ^ (b - 1) * h i)) t₀ := by
    convert (hpow i).const_mul ((P.probability i) ^ a) using 1
  have hsum_deriv := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hterm i)
  have hD : HasDerivAt
      (fun t => kmmAlphaDiv α P.probability (kmmAlphaDivAffinePath P h t₀ t))
      (-(c * ∑ i : ι, (P.probability i) ^ a *
        (b * (P.probability i) ^ (b - 1) * h i))) t₀ := by
    have houter := ((hasDerivAt_const t₀ 1).sub hsum_deriv).const_mul c
    convert houter using 1 <;> simp [kmmAlphaDiv, a, b, c, Finset.mul_sum,
      kmmAlphaDivAffinePath, mul_assoc]
  have hcoord (i : ι) : (P.probability i) ^ a * (P.probability i) ^ (b - 1) = 1 := by
    rw [← Real.rpow_add (P.probability_pos i), show a + (b - 1) = 0 by linarith,
      Real.rpow_zero]
  have hfirst_sum :
      ∑ i : ι, (P.probability i) ^ a *
        (b * (P.probability i) ^ (b - 1) * h i) = b * ∑ i : ι, h i := by
    calc
      _ = ∑ i : ι, b * h i := by
        apply Finset.sum_congr rfl
        intro i _
        calc
          (P.probability i) ^ a * (b * (P.probability i) ^ (b - 1) * h i) =
              b * ((P.probability i) ^ a * (P.probability i) ^ (b - 1)) * h i := by ring
          _ = b * h i := by rw [hcoord]; ring
      _ = b * ∑ i : ι, h i := by rw [← Finset.mul_sum]
  have hfirst :
      -(c * ∑ i : ι, (P.probability i) ^ a *
        (b * (P.probability i) ^ (b - 1) * h i)) = 0 := by
    rw [hfirst_sum, htangent]
    simp
  exact ⟨by simpa [hfirst] using hD,
    kmmAlphaDiv_affinePath_firstVariation_deriv_fisherRao α P h t₀ hden⟩

/-- The actual second derivative of the finite KMM divergence along an affine
positive path through `P` is the Fisher–Rao quadratic form, independent of `α`.
The local positivity neighborhood is derived from strict positivity of `P`; the
path has zero acceleration because it is affine. -/
theorem kmmAlphaDiv_affinePath_secondDeriv_fisherRao (α : ℝ)
    (P : StrictProbability ι) (h : ι → ℝ) (t₀ : ℝ)
    (hden : 1 - α ^ 2 ≠ 0) :
    HasDerivAt
      (fun t => deriv
        (fun s => kmmAlphaDiv α P.probability (kmmAlphaDivAffinePath P h t₀ s)) t)
      (kmmFisherRaoPair P h h) t₀ := by
  let positiveTimes : Set ℝ :=
    ⋂ i : ι, {t | 0 < kmmAlphaDivAffinePath P h t₀ t i}
  have hcontinuous (i : ι) :
      Continuous (fun t : ℝ => kmmAlphaDivAffinePath P h t₀ t i) := by
    change Continuous (fun t : ℝ =>
      P.probability i + (t - t₀) * h i)
    exact continuous_const.add
      ((continuous_id.sub continuous_const).mul_const (h i))
  have hopen : IsOpen positiveTimes :=
    isOpen_iInter_of_finite (fun i =>
      isOpen_lt continuous_const (hcontinuous i))
  have hbase : t₀ ∈ positiveTimes := by
    apply Set.mem_iInter.mpr
    intro i
    change 0 < kmmAlphaDivAffinePath P h t₀ t₀ i
    simpa [kmmAlphaDivAffinePath] using P.probability_pos i
  have hpositive :
      Filter.Eventually (fun t => ∀ i, 0 < kmmAlphaDivAffinePath P h t₀ t i)
        (𝓝 t₀) := by
    filter_upwards [hopen.mem_nhds hbase] with t ht
    exact Set.mem_iInter.mp ht
  let divergence := fun t : ℝ =>
    kmmAlphaDiv α P.probability (kmmAlphaDivAffinePath P h t₀ t)
  have hderiv_eq :
      Filter.Eventually (fun t => deriv divergence t =
        kmmAlphaDivAffineFirstVariation α P h t₀ t) (𝓝 t₀) := by
    filter_upwards [hpositive] with t ht
    exact (kmmAlphaDiv_affinePath_hasDerivAt α P h t₀ t ht).deriv
  have hvariation :=
    kmmAlphaDiv_affinePath_firstVariation_deriv_fisherRao
      α P h t₀ hden
  exact hvariation.congr_of_eventuallyEq hderiv_eq

/-- At `α = 0`, KMM `α`-divergence equals `(1/2) * hellingerDistSq`. -/
theorem kmmAlphaDiv_zero_eq_half_hellingerDistSq {n : ℕ}
    (P Q : StrictProbability (Fin n)) :
    kmmAlphaDiv 0 P.probability Q.probability =
      (1 / 2 : ℝ) * hellingerDistSq P.probability Q.probability := by
  rw [hellingerDistSq_eq_two_mul_one_sub_bc P Q]
  unfold kmmAlphaDiv InfoGeometry.Algebra.BhattacharyyaFisherRaoBridge.bhattacharyyaCoeff
  have hterm : ∀ i : Fin n,
      P.probability i ^ ((1 - (0 : ℝ)) / 2) * Q.probability i ^ ((1 + (0 : ℝ)) / 2) =
        Real.sqrt (P.probability i * Q.probability i) := by
    intro i
    have hexp1 : (1 - (0 : ℝ)) / 2 = 1 / 2 := by norm_num
    have hexp2 : (1 + (0 : ℝ)) / 2 = 1 / 2 := by norm_num
    rw [hexp1, hexp2, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
      Real.sqrt_mul (P.probability_pos i).le]
  simp_rw [hterm]
  ring

/-- **KMM Prop. 7.5 (`∇^{(-1)}`-Hessian of Relative/Shannon Entropy)**:
    Along any positive curve `ρ : ℝ → ι → ℝ` with velocity `dρ s` and zero
    mixture acceleration (`HasDerivAt (fun t => dρ t i) 0 t₀`), the first derivative of negative
    entropy `-S(ρ) = ∑ ρᵢ log ρᵢ` is `∑ dρᵢ (log ρᵢ + 1)` and its second derivative at `t₀`
    recovers the Fisher–Rao metric `P.fisherPair (dρ t₀) (dρ t₀) = 4 * kmmFisherRaoPair P (dρ t₀) (dρ t₀)`. -/
theorem negEntropy_secondDeriv_eq_fisherRao_along_mixture_geodesic
    (ρ dρ : ℝ → ι → ℝ) (t₀ : ℝ)
    (hpos : ∀ s i, 0 < ρ s i)
    (hsum : ∑ i : ι, ρ t₀ i = 1)
    (hderiv : ∀ s i, HasDerivAt (fun t => ρ t i) (dρ s i) s)
    (haccel : ∀ i, HasDerivAt (fun t => dρ t i) 0 t₀) :
    let P₀ : StrictProbability ι := ⟨ρ t₀, hpos t₀, hsum⟩
    (∀ s, HasDerivAt (fun t => ∑ i : ι, ρ t i * Real.log (ρ t i))
        (∑ i : ι, dρ s i * (Real.log (ρ s i) + 1)) s) ∧
      HasDerivAt (fun t => ∑ i : ι, dρ t i * (Real.log (ρ t i) + 1))
        (P₀.fisherPair (dρ t₀) (dρ t₀)) t₀ ∧
      HasDerivAt (fun t => ∑ i : ι, dρ t i * (Real.log (ρ t i) + 1))
        (4 * kmmFisherRaoPair P₀ (dρ t₀) (dρ t₀)) t₀ := by
  intro P₀
  have hfirst : ∀ s, HasDerivAt (fun t => ∑ i : ι, ρ t i * Real.log (ρ t i))
      (∑ i : ι, dρ s i * (Real.log (ρ s i) + 1)) s := by
    intro s
    have hterm : ∀ i : ι,
        HasDerivAt (fun t => ρ t i * Real.log (ρ t i))
          (dρ s i * (Real.log (ρ s i) + 1)) s := by
      intro i
      have hne : ρ s i ≠ 0 := (hpos s i).ne'
      have hmul := (hderiv s i).mul ((hderiv s i).log hne)
      have hval : dρ s i * Real.log (ρ s i) + ρ s i * (dρ s i / ρ s i) =
          dρ s i * (Real.log (ρ s i) + 1) := by
        field_simp [hne]
      rw [hval] at hmul
      exact hmul
    exact HasDerivAt.fun_sum fun i _ => hterm i
  have hsecond :
      HasDerivAt (fun t => ∑ i : ι, dρ t i * (Real.log (ρ t i) + 1))
        (P₀.fisherPair (dρ t₀) (dρ t₀)) t₀ := by
    have hterm : ∀ i : ι,
        HasDerivAt (fun t => dρ t i * (Real.log (ρ t i) + 1))
          (dρ t₀ i * dρ t₀ i / ρ t₀ i) t₀ := by
      intro i
      have hne : ρ t₀ i ≠ 0 := (hpos t₀ i).ne'
      have hlog1 : HasDerivAt (fun t => Real.log (ρ t i) + 1) (dρ t₀ i / ρ t₀ i) t₀ :=
        ((hderiv t₀ i).log hne).add_const 1
      have hmul := (haccel i).mul hlog1
      have hval : 0 * (Real.log (ρ t₀ i) + 1) + dρ t₀ i * (dρ t₀ i / ρ t₀ i) =
          dρ t₀ i * dρ t₀ i / ρ t₀ i := by
        ring
      rw [hval] at hmul
      exact hmul
    change HasDerivAt (fun t => ∑ i : ι, dρ t i * (Real.log (ρ t i) + 1))
      (∑ i : ι, dρ t₀ i * dρ t₀ i / ρ t₀ i) t₀
    exact HasDerivAt.fun_sum fun i _ => hterm i
  have hfour : P₀.fisherPair (dρ t₀) (dρ t₀) = 4 * kmmFisherRaoPair P₀ (dρ t₀) (dρ t₀) := by
    unfold kmmFisherRaoPair
    ring
  refine ⟨hfirst, hsecond, ?_⟩
  rwa [← hfour]

end AlphaDivergenceHolderAndHessian

-- ============================================================================
-- SECTION 5A: KMM 2018 Prop. 3.5 & KMM 2024 §6.5 (Sasaki–Fisher–Rao Geodesics)
-- ============================================================================

section SasakiGeodesics

open Finset

/-- Time derivative of the Madelung curve `t ↦ ψ(ρ(t), θ(t))` equals `madelungTangent`. -/
theorem hasDerivAt_madelungWave {ι : Type*}
    (ρ θ dρ dθ : ℝ → ι → ℝ) (t₀ : ℝ) (i : ι)
    (hpos : 0 < ρ t₀ i)
    (hρ : HasDerivAt (fun t => ρ t i) (dρ t₀ i) t₀)
    (hθ : HasDerivAt (fun t => θ t i) (dθ t₀ i) t₀) :
    HasDerivAt (fun t => madelungWave (ρ t) (θ t) i)
      (madelungTangent (ρ t₀) (θ t₀) (dρ t₀) (dθ t₀) i) t₀ := by
  have hsqrt : HasDerivAt (fun t => ((Real.sqrt (ρ t i) : ℝ) : ℂ))
      (((dρ t₀ i / (2 * Real.sqrt (ρ t₀ i)) : ℝ) : ℂ)) t₀ :=
    (hρ.sqrt hpos.ne').ofReal_comp
  have hexp_arg : HasDerivAt (fun t => Complex.I * ((θ t i / 2 : ℝ) : ℂ))
      (Complex.I * ((dθ t₀ i / 2 : ℝ) : ℂ)) t₀ :=
    ((hθ.div_const 2).ofReal_comp).const_mul Complex.I
  have hexp := hexp_arg.cexp
  have hprod := hsqrt.mul hexp
  have hsqrt_pos : 0 < Real.sqrt (ρ t₀ i) := Real.sqrt_pos.mpr hpos
  have hsq : Real.sqrt (ρ t₀ i) * Real.sqrt (ρ t₀ i) = ρ t₀ i := Real.mul_self_sqrt hpos.le
  have hden : 2 * ρ t₀ i = 2 * Real.sqrt (ρ t₀ i) * Real.sqrt (ρ t₀ i) := by
    rw [mul_assoc, hsq]
  have hcoef : (dρ t₀ i / (2 * ρ t₀ i)) * Real.sqrt (ρ t₀ i) =
      dρ t₀ i / (2 * Real.sqrt (ρ t₀ i)) := by
    rw [hden]
    field_simp [hsqrt_pos.ne']
  convert hprod using 1
  · funext t
    rfl
  · unfold madelungTangent madelungWave
    push_cast
    rw [add_mul]
    congr 1
    · rw [← mul_assoc]
      congr 1
      have hcoefC := congrArg Complex.ofReal hcoef
      push_cast at hcoefC
      exact hcoefC
    · ring

/-- Second-order time derivative of `madelungTangent` along `ρ, θ` using logarithmic density
    velocity `u = dρ / ρ`. -/
theorem hasDerivAt_madelungTangent {ι : Type*}
    (ρ θ dρ dθ : ℝ → ι → ℝ) (t₀ du dv : ℝ) (i : ι)
    (hpos : 0 < ρ t₀ i)
    (hρ : HasDerivAt (fun t => ρ t i) (dρ t₀ i) t₀)
    (hθ : HasDerivAt (fun t => θ t i) (dθ t₀ i) t₀)
    (hu : HasDerivAt (fun t => dρ t i / ρ t i) du t₀)
    (hv : HasDerivAt (fun t => dθ t i) dv t₀) :
    HasDerivAt (fun t => madelungTangent (ρ t) (θ t) (dρ t) (dθ t) i)
      ((((du / 2 + (dρ t₀ i / ρ t₀ i) ^ 2 / 4 - (dθ t₀ i) ^ 2 / 4 : ℝ) : ℂ) +
          Complex.I * (((dv / 2 + (dρ t₀ i / ρ t₀ i) * dθ t₀ i / 2 : ℝ) : ℂ))) *
        madelungWave (ρ t₀) (θ t₀) i) t₀ := by
  have hu2 : HasDerivAt (fun t => dρ t i / (2 * ρ t i)) (du / 2) t₀ := by
    convert hu.div_const 2 using 1
    funext t
    rw [mul_comm (2 : ℝ), div_mul_eq_div_div]
  have hfac : HasDerivAt
      (fun t => ((dρ t i / (2 * ρ t i) : ℝ) : ℂ) + Complex.I * ((dθ t i / 2 : ℝ) : ℂ))
      (((du / 2 : ℝ) : ℂ) + Complex.I * ((dv / 2 : ℝ) : ℂ)) t₀ :=
    hu2.ofReal_comp.add (((hv.div_const 2).ofReal_comp).const_mul Complex.I)
  have hwave := hasDerivAt_madelungWave ρ θ dρ dθ t₀ i hpos hρ hθ
  have hprod := hfac.mul hwave
  convert hprod using 1
  · funext t
    rfl
  · unfold madelungTangent
    have hdiv : dρ t₀ i / (2 * ρ t₀ i) = (dρ t₀ i / ρ t₀ i) / 2 := by
      rw [mul_comm (2 : ℝ), div_mul_eq_div_div]
    rw [hdiv]
    have hsqI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    push_cast
    linear_combination
      -(((dθ t₀ i : ℂ) / 2) * ((dθ t₀ i : ℂ) / 2) * madelungWave (ρ t₀) (θ t₀) i) * hsqI

/-- Unit-sphere great-circle equation `d²ψ/dt² = -κ ψ` is equivalent to the finite
    Sasaki–Fisher–Rao geodesic system (KMM 2018 Prop. 3.5 at `κ = 0`, unit-sphere great
    circle at `κ = sasakiFisherRaoNormSq`). -/
theorem madelung_greatCircle_iff_sasakiFisherRao_geodesic
    (ρ₀ dρ₀ dθ₀ du dv κ : ℝ) (hpos : 0 < ρ₀) :
    ((((du / 2 + (dρ₀ / ρ₀) ^ 2 / 4 - dθ₀ ^ 2 / 4 : ℝ) : ℂ) +
        Complex.I * (((dv / 2 + (dρ₀ / ρ₀) * dθ₀ / 2 : ℝ) : ℂ))) = ((-κ : ℝ) : ℂ)) ↔
      (du = -(1 / 2 : ℝ) * (dρ₀ / ρ₀) ^ 2 + (1 / 2 : ℝ) * dθ₀ ^ 2 - 2 * κ ∧
        dv * ρ₀ + dθ₀ * dρ₀ = 0) := by
  have hne : ρ₀ ≠ 0 := hpos.ne'
  constructor
  · intro h
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, zero_mul, Complex.add_im, Complex.mul_im,
      one_mul, zero_add] at hre him
    refine ⟨by linarith [hre], ?_⟩
    have him_mul : (dv / 2 + dρ₀ / ρ₀ * dθ₀ / 2) * (2 * ρ₀) = 0 := by
      rw [him, zero_mul]
    have hident : (dv / 2 + dρ₀ / ρ₀ * dθ₀ / 2) * (2 * ρ₀) = dv * ρ₀ + dθ₀ * dρ₀ := by
      field_simp [hne]
    linarith [him_mul, hident]
  · rintro ⟨hdu, hdv⟩
    apply Complex.ext
    · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, zero_mul]
      linarith [hdu]
    · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, one_mul, zero_mul, zero_add]
      have him : dv / 2 + dρ₀ / ρ₀ * dθ₀ / 2 = (dv * ρ₀ + dθ₀ * dρ₀) / (2 * ρ₀) := by
        field_simp [hne]
      rw [him, hdv, zero_div]

/-- The coefficient-level Madelung great-circle criterion is also the actual
    second-derivative equation for the time-dependent wave.  Positivity of the
    density makes the wave nonzero, so equality of tangent derivatives can be
    cancelled without introducing a scalar multiplier or a proxy wave. -/
theorem madelung_wave_acceleration_iff_sasakiFisherRao_geodesic
    {ι : Type*} (ρ θ dρ dθ : ℝ → ι → ℝ) (t₀ du dv κ : ℝ) (i : ι)
    (hpos : 0 < ρ t₀ i)
    (hρ : HasDerivAt (fun t => ρ t i) (dρ t₀ i) t₀)
    (hθ : HasDerivAt (fun t => θ t i) (dθ t₀ i) t₀)
    (hu : HasDerivAt (fun t => dρ t i / ρ t i) du t₀)
    (hv : HasDerivAt (fun t => dθ t i) dv t₀) :
    HasDerivAt
        (fun t => madelungTangent (ρ t) (θ t) (dρ t) (dθ t) i)
        ((-κ : ℂ) * madelungWave (ρ t₀) (θ t₀) i) t₀ ↔
      (du = -(1 / 2 : ℝ) * (dρ t₀ i / ρ t₀ i) ^ 2 +
          (1 / 2 : ℝ) * (dθ t₀ i) ^ 2 - 2 * κ ∧
        dv * ρ t₀ i + dθ t₀ i * dρ t₀ i = 0) := by
  have hacc := hasDerivAt_madelungTangent ρ θ dρ dθ t₀ du dv i hpos hρ hθ hu hv
  have hwave : madelungWave (ρ t₀) (θ t₀) i ≠ 0 := by
    unfold madelungWave
    exact mul_ne_zero
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos).ne')
      (Complex.exp_ne_zero _)
  constructor
  · intro htarget
    have hcoeff := hacc.unique htarget
    have hcoeff' :
        (((du / 2 + (dρ t₀ i / ρ t₀ i) ^ 2 / 4 - (dθ t₀ i) ^ 2 / 4 : ℝ) : ℂ) +
          Complex.I * (((dv / 2 + (dρ t₀ i / ρ t₀ i) * dθ t₀ i / 2 : ℝ) : ℂ))) =
          ((-κ : ℝ) : ℂ) := by
      have hcancel := mul_right_cancel₀ hwave hcoeff
      simpa [Complex.ofReal_neg] using hcancel
    exact (madelung_greatCircle_iff_sasakiFisherRao_geodesic
      (ρ t₀ i) (dρ t₀ i) (dθ t₀ i) du dv κ hpos).mp hcoeff'
  · intro hgeo
    have hcoeff' := (madelung_greatCircle_iff_sasakiFisherRao_geodesic
      (ρ t₀ i) (dρ t₀ i) (dθ t₀ i) du dv κ hpos).mpr hgeo
    have hcoeff :
        (((du / 2 + (dρ t₀ i / ρ t₀ i) ^ 2 / 4 - (dθ t₀ i) ^ 2 / 4 : ℝ) : ℂ) +
          Complex.I * (((dv / 2 + (dρ t₀ i / ρ t₀ i) * dθ t₀ i / 2 : ℝ) : ℂ))) *
          madelungWave (ρ t₀) (θ t₀) i =
        (-κ : ℂ) * madelungWave (ρ t₀) (θ t₀) i := by
      have hscaled := congrArg (fun z : ℂ => z * madelungWave (ρ t₀) (θ t₀) i) hcoeff'
      simpa [Complex.ofReal_neg] using hscaled
    exact hacc.congr_deriv hcoeff

/-- Conservation of Sasaki–Fisher–Rao kinetic energy along solutions of the Madelung /
    Sasaki geodesic ODE (`κ = 0` unconditionally, or any `κ` when mass is conserved `∑ dρ = 0`). -/
theorem sasakiFisherRao_geodesic_conserves_energy {ι : Type*} [Fintype ι]
    (ρ dρ dθ : ℝ → ι → ℝ) (du dv : ι → ℝ) (t₀ κ : ℝ)
    (hpos : ∀ i, 0 < ρ t₀ i)
    (hρ : ∀ i, HasDerivAt (fun t => ρ t i) (dρ t₀ i) t₀)
    (hu : ∀ i, HasDerivAt (fun t => dρ t i / ρ t i) (du i) t₀)
    (hv : ∀ i, HasDerivAt (fun t => dθ t i) (dv i) t₀)
    (hgeod_u : ∀ i, du i =
      -(1 / 2 : ℝ) * (dρ t₀ i / ρ t₀ i) ^ 2 + (1 / 2 : ℝ) * (dθ t₀ i) ^ 2 - 2 * κ)
    (hgeod_v : ∀ i, dv i * ρ t₀ i + dθ t₀ i * dρ t₀ i = 0)
    (hmass : κ = 0 ∨ ∑ i : ι, dρ t₀ i = 0) :
    HasDerivAt (fun t => sasakiFisherRaoNormSq (ρ t) (dρ t) (dθ t)) 0 t₀ := by
  have hterm : ∀ i : ι,
      HasDerivAt (fun t => ((dρ t i / ρ t i) ^ 2 + (dθ t i) ^ 2) * ρ t i)
        (-4 * κ * dρ t₀ i) t₀ := by
    intro i
    have hne : ρ t₀ i ≠ 0 := (hpos i).ne'
    have hsq := ((hu i).pow 2).add ((hv i).pow 2)
    have hmul := hsq.mul (hρ i)
    convert hmul using 1
    have hdv : dv i = -(dθ t₀ i * dρ t₀ i) / ρ t₀ i := by
      field_simp [hne]
      linarith [hgeod_v i]
    dsimp only [Pi.add_apply, Pi.pow_apply]
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    rw [hgeod_u i, hdv]
    field_simp [hne]
    ring
  have hsum : HasDerivAt
      (fun t => ∑ i : ι, ((dρ t i / ρ t i) ^ 2 + (dθ t i) ^ 2) * ρ t i)
      (∑ i : ι, (-4 * κ * dρ t₀ i)) t₀ :=
    HasDerivAt.fun_sum fun i _ => hterm i
  have hscaled := hsum.const_mul (1 / 4 : ℝ)
  convert hscaled using 1
  · funext t
    rfl
  · rw [← Finset.mul_sum]
    rcases hmass with rfl | hzero
    · simp
    · rw [hzero, mul_zero, mul_zero]

/-- Global finite-path conservation of the Sasaki–Fisher–Rao kinetic energy.
    The pointwise geodesic equations imply zero energy derivative at every
    time; hence the energy has equal values at any two times. In particular,
    the flat-cone case `κ = 0` needs no normalization or Lagrange multiplier. -/
theorem sasakiFisherRao_geodesic_energy_conserved {ι : Type*} [Fintype ι]
    (ρ dρ dθ : ℝ → ι → ℝ) (du dv : ι → ℝ → ℝ) (κ s t : ℝ)
    (hpos : ∀ t i, 0 < ρ t i)
    (hρ : ∀ t i, HasDerivAt (fun u => ρ u i) (dρ t i) t)
    (hu : ∀ t i, HasDerivAt (fun u => dρ u i / ρ u i) (du i t) t)
    (hv : ∀ t i, HasDerivAt (fun u => dθ u i) (dv i t) t)
    (hgeod_u : ∀ t i, du i t =
      -(1 / 2 : ℝ) * (dρ t i / ρ t i) ^ 2 + (1 / 2 : ℝ) * (dθ t i) ^ 2 - 2 * κ)
    (hgeod_v : ∀ t i, dv i t * ρ t i + dθ t i * dρ t i = 0)
    (hmass : ∀ t, κ = 0 ∨ ∑ i : ι, dρ t i = 0) :
    sasakiFisherRaoNormSq (ρ s) (dρ s) (dθ s) =
      sasakiFisherRaoNormSq (ρ t) (dρ t) (dθ t) := by
  let energy : ℝ → ℝ := fun u => sasakiFisherRaoNormSq (ρ u) (dρ u) (dθ u)
  have hderiv : ∀ u, HasDerivAt energy 0 u := by
    intro u
    change HasDerivAt (fun v => sasakiFisherRaoNormSq (ρ v) (dρ v) (dθ v)) 0 u
    exact sasakiFisherRao_geodesic_conserves_energy ρ dρ dθ
      (fun i => du i u) (fun i => dv i u) u κ
      (fun i => hpos u i) (fun i => hρ u i) (fun i => hu u i)
      (fun i => hv u i) (fun i => hgeod_u u i) (fun i => hgeod_v u i) (hmass u)
  have hdifferentiable : Differentiable ℝ energy := fun u => (hderiv u).differentiableAt
  have hderiv_zero : ∀ u, deriv energy u = 0 := fun u => (hderiv u).deriv
  exact is_const_of_deriv_eq_zero hdifferentiable hderiv_zero s t

/-- On a probability simplex (`∑ ρ = 1`), choosing the curvature constant `κ = sasakiFisherRaoNormSq`
    forces zero total-mass acceleration `d/dt (∑ dρ) = 0`, preserving tangency to the simplex. -/
theorem sasakiFisherRao_geodesic_mass_accel_zero {ι : Type*} [Fintype ι]
    (ρ dρ dθ : ℝ → ι → ℝ) (du : ι → ℝ) (t₀ : ℝ)
    (hpos : ∀ i, 0 < ρ t₀ i)
    (hsum : ∑ i : ι, ρ t₀ i = 1)
    (hρ : ∀ i, HasDerivAt (fun t => ρ t i) (dρ t₀ i) t₀)
    (hu : ∀ i, HasDerivAt (fun t => dρ t i / ρ t i) (du i) t₀)
    (hgeod_u : ∀ i, du i =
      -(1 / 2 : ℝ) * (dρ t₀ i / ρ t₀ i) ^ 2 + (1 / 2 : ℝ) * (dθ t₀ i) ^ 2 -
        2 * sasakiFisherRaoNormSq (ρ t₀) (dρ t₀) (dθ t₀)) :
    HasDerivAt (fun t => ∑ i : ι, (dρ t i / ρ t i) * ρ t i) 0 t₀ := by
  have hterm : ∀ i : ι,
      HasDerivAt (fun t => (dρ t i / ρ t i) * ρ t i)
        ((1 / 2 : ℝ) * (((dρ t₀ i / ρ t₀ i) ^ 2 + (dθ t₀ i) ^ 2) * ρ t₀ i) -
          2 * sasakiFisherRaoNormSq (ρ t₀) (dρ t₀) (dθ t₀) * ρ t₀ i) t₀ := by
    intro i
    have hne : ρ t₀ i ≠ 0 := (hpos i).ne'
    have hmul := (hu i).mul (hρ i)
    convert hmul using 1
    rw [hgeod_u i]
    field_simp [hne]
    ring
  have hsum_deriv : HasDerivAt
      (fun t => ∑ i : ι, (dρ t i / ρ t i) * ρ t i)
      (∑ i : ι, ((1 / 2 : ℝ) * (((dρ t₀ i / ρ t₀ i) ^ 2 + (dθ t₀ i) ^ 2) * ρ t₀ i) -
        2 * sasakiFisherRaoNormSq (ρ t₀) (dρ t₀) (dθ t₀) * ρ t₀ i)) t₀ :=
    HasDerivAt.fun_sum fun i _ => hterm i
  convert hsum_deriv using 1
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum]
  unfold sasakiFisherRaoNormSq
  ring

/-- Along the finite Sasaki–Fisher–Rao geodesic system, each phase momentum
    `ρᵢ θ̇ᵢ` has zero derivative.  This is the componentwise angular-momentum
    law in the half-phase convention `ψᵢ = √ρᵢ exp(i θᵢ / 2)` used above. -/
theorem sasakiFisherRao_geodesic_component_phase_momentum_deriv_zero
    {ι : Type*} (ρ dρ dθ : ℝ → ι → ℝ) (dv : ι → ℝ) (t₀ : ℝ)
    (hρ : ∀ i, HasDerivAt (fun t => ρ t i) (dρ t₀ i) t₀)
    (hv : ∀ i, HasDerivAt (fun t => dθ t i) (dv i) t₀)
    (hgeod_v : ∀ i, dv i * ρ t₀ i + dθ t₀ i * dρ t₀ i = 0) (i : ι) :
    HasDerivAt (fun t => ρ t i * dθ t i) 0 t₀ := by
  have hprod := (hρ i).mul (hv i)
  have hderiv : dρ t₀ i * dθ t₀ i + ρ t₀ i * dv i = 0 := by
    calc
      dρ t₀ i * dθ t₀ i + ρ t₀ i * dv i =
          dv i * ρ t₀ i + dθ t₀ i * dρ t₀ i := by ring
      _ = 0 := hgeod_v i
  rw [hderiv] at hprod
  exact hprod

/-- The total Hopf momentum `∑ᵢ ρᵢ θ̇ᵢ` is infinitesimally conserved along
    every finite Sasaki–Fisher–Rao geodesic satisfying its phase equation.
    Thus the horizontal constraint, when true at a time, has zero derivative. -/
theorem sasakiFisherRao_geodesic_total_phase_momentum_deriv_zero
    {ι : Type*} [Fintype ι] (ρ dρ dθ : ℝ → ι → ℝ) (dv : ι → ℝ) (t₀ : ℝ)
    (hρ : ∀ i, HasDerivAt (fun t => ρ t i) (dρ t₀ i) t₀)
    (hv : ∀ i, HasDerivAt (fun t => dθ t i) (dv i) t₀)
    (hgeod_v : ∀ i, dv i * ρ t₀ i + dθ t₀ i * dρ t₀ i = 0) :
    HasDerivAt (fun t => ∑ i : ι, ρ t i * dθ t i) 0 t₀ := by
  have hsum : HasDerivAt (fun t => ∑ i : ι, ρ t i * dθ t i) (∑ i : ι, (0 : ℝ)) t₀ :=
    HasDerivAt.fun_sum (fun i _ =>
    sasakiFisherRao_geodesic_component_phase_momentum_deriv_zero
      ρ dρ dθ dv t₀ hρ hv hgeod_v i)
  simpa using hsum

/-- If the componentwise Sasaki–Fisher–Rao phase equation holds at every time,
    then total Hopf phase momentum is constant along the whole finite path.
    This global conservation law follows from the pointwise derivative theorem
    and the real mean value theorem; it does not assume horizontality. -/
theorem sasakiFisherRao_geodesic_total_phase_momentum_conserved
    {ι : Type*} [Fintype ι] (ρ dρ dθ : ℝ → ι → ℝ) (dv : ι → ℝ → ℝ)
    (hρ : ∀ t i, HasDerivAt (fun s => ρ s i) (dρ t i) t)
    (hv : ∀ t i, HasDerivAt (fun s => dθ s i) (dv i t) t)
    (hgeod_v : ∀ t i, dv i t * ρ t i + dθ t i * dρ t i = 0)
    (s t : ℝ) :
    (∑ i : ι, ρ s i * dθ s i) = ∑ i : ι, ρ t i * dθ t i := by
  let momentum : ℝ → ℝ := fun u => ∑ i : ι, ρ u i * dθ u i
  have hderiv : ∀ u, HasDerivAt momentum 0 u := by
    intro u
    change HasDerivAt (fun v => ∑ i : ι, ρ v i * dθ v i) 0 u
    exact sasakiFisherRao_geodesic_total_phase_momentum_deriv_zero
      ρ dρ dθ (fun i => dv i u) u (hρ u) (hv u) (hgeod_v u)
  have hdifferentiable : Differentiable ℝ momentum := fun u =>
    (hderiv u).differentiableAt
  have hderiv_zero : ∀ u, deriv momentum u = 0 := fun u => (hderiv u).deriv
  have hconstant := is_const_of_deriv_eq_zero hdifferentiable hderiv_zero s t
  exact hconstant

/-- A horizontally initialized finite Sasaki–Fisher–Rao geodesic remains
    horizontal: zero total phase momentum at one time implies zero momentum at
    every time, by conservation of the Hopf momentum. -/
theorem sasakiFisherRao_geodesic_preserves_horizontality
    {ι : Type*} [Fintype ι] (ρ dρ dθ : ℝ → ι → ℝ) (dv : ι → ℝ → ℝ)
    (hρ : ∀ t i, HasDerivAt (fun s => ρ s i) (dρ t i) t)
    (hv : ∀ t i, HasDerivAt (fun s => dθ s i) (dv i t) t)
    (hgeod_v : ∀ t i, dv i t * ρ t i + dθ t i * dρ t i = 0)
    (s t : ℝ) (hhorizontal : ∑ i : ι, ρ s i * dθ s i = 0) :
    ∑ i : ι, ρ t i * dθ t i = 0 := by
  have hconserved := sasakiFisherRao_geodesic_total_phase_momentum_conserved
    ρ dρ dθ dv hρ hv hgeod_v s t
  rw [hhorizontal] at hconserved
  exact hconserved.symm

/-- A differentiable radial path that stays on the unit sphere has zero second
    variation of total mass.  The derivatives of the radial coordinates are
    represented by `r'`, and `rdd` records their derivatives at `t`. -/
theorem unitSphere_second_mass_variation_eq_zero
    {ι : Type*} [Fintype ι]
    (r r' : ι → ℝ → ℝ) (rdd : ι → ℝ) (t : ℝ)
    (hsphere : ∀ s, ∑ k : ι, (r k s) ^ 2 = 1)
    (hr : ∀ s k, HasDerivAt (r k) (r' k s) s)
    (hr' : ∀ k, HasDerivAt (r' k) (rdd k) t) :
    2 * ∑ k : ι, ((r' k t) ^ 2 + r k t * rdd k) = 0 := by
  have hmassVelocity_zero : ∀ s, ∑ k : ι, 2 * r k s * r' k s = 0 := by
    intro s
    have hmass_const : HasDerivAt (fun u => ∑ k : ι, (r k u) ^ 2) 0 s := by
      have hfun : (fun u => ∑ k : ι, (r k u) ^ 2) = fun _ => (1 : ℝ) := by
        funext u
        exact hsphere u
      rw [hfun]
      exact hasDerivAt_const s 1
    have hmass_formula : HasDerivAt (fun u => ∑ k : ι, (r k u) ^ 2)
        (∑ k : ι, 2 * r k s * r' k s) s := by
      refine HasDerivAt.fun_sum (u := (Finset.univ : Finset ι)) ?_
      intro k hk
      have hsquare := (hr s k).pow 2
      convert hsquare using 1; ring
    have hderiv_eq := hmass_formula.unique hmass_const
    simpa using hderiv_eq
  have hmass_velocity_fun : (fun s => ∑ k : ι, 2 * r k s * r' k s) = fun _ => (0 : ℝ) := by
    funext s
    exact hmassVelocity_zero s
  have hmass_velocity_deriv :
      HasDerivAt (fun s => ∑ k : ι, 2 * r k s * r' k s)
        (2 * ∑ k : ι, ((r' k t) ^ 2 + r k t * rdd k)) t := by
    have hterm : ∀ k : ι,
        HasDerivAt (fun s => 2 * r k s * r' k s)
          (2 * ((r' k t) ^ 2 + r k t * rdd k)) t := by
      intro k
      have h2r : HasDerivAt (fun s => 2 * r k s) (2 * r' k t) t :=
        (hr t k).const_mul 2
      have hprod := h2r.mul (hr' k)
      have hvalue : 2 * r' k t * r' k t + 2 * r k t * rdd k =
          2 * ((r' k t) ^ 2 + r k t * rdd k) := by ring
      rw [hvalue] at hprod
      exact hprod
    have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset ι))
      (fun k _ => hterm k)
    simpa only [← Finset.mul_sum] using hsum
  rw [hmass_velocity_fun] at hmass_velocity_deriv
  have hderiv_eq := (hasDerivAt_const t (0 : ℝ)).unique hmass_velocity_deriv
  linarith

/-- On a unit-sphere radial path satisfying the real Madelung geodesic
    equation, the Lagrange multiplier is exactly the squared wave speed
    `∑ (r'² + r² φ'²)`.  The second mass variation is derived from the
    path normalization by `unitSphere_second_mass_variation_eq_zero`. -/
theorem unitSphere_madelung_multiplier_eq_kinetic_energy
    {ι : Type*} [Fintype ι]
    (r r' : ι → ℝ → ℝ) (rdd φd : ι → ℝ) (E t : ℝ)
    (hsphere : ∀ s, ∑ k : ι, (r k s) ^ 2 = 1)
    (hr : ∀ s k, HasDerivAt (r k) (r' k s) s)
    (hr' : ∀ k, HasDerivAt (r' k) (rdd k) t)
    (hreal : ∀ k, rdd k - r k t * (φd k) ^ 2 + E * r k t = 0) :
    E = ∑ k : ι, ((r' k t) ^ 2 + (r k t) ^ 2 * (φd k) ^ 2) := by
  have hmass2 := unitSphere_second_mass_variation_eq_zero r r' rdd t hsphere hr hr'
  have hsum_zero : ∑ k : ι, ((r' k t) ^ 2 + r k t * rdd k) = 0 := by
    linarith
  have hrdd : ∀ k, rdd k = r k t * (φd k) ^ 2 - E * r k t := by
    intro k
    linarith [hreal k]
  have hrewrite :
      ∑ k : ι, ((r' k t) ^ 2 + r k t * rdd k) =
        (∑ k : ι, ((r' k t) ^ 2 + (r k t) ^ 2 * (φd k) ^ 2)) -
          E * ∑ k : ι, (r k t) ^ 2 := by
    calc
      ∑ k : ι, ((r' k t) ^ 2 + r k t * rdd k) =
          ∑ k : ι, (((r' k t) ^ 2 + (r k t) ^ 2 * (φd k) ^ 2) -
            E * (r k t) ^ 2) := by
              refine Finset.sum_congr rfl ?_
              intro k hk
              rw [hrdd k]
              ring
      _ = (∑ k : ι, ((r' k t) ^ 2 + (r k t) ^ 2 * (φd k) ^ 2)) -
            E * ∑ k : ι, (r k t) ^ 2 := by
              rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hrewrite, hsphere t, mul_one] at hsum_zero
  linarith

end SasakiGeodesics

end RealGeometry

-- ============================================================================
-- SECTION 5B: KMM Ch. 3.3, 4.3, 6.2–6.3 (Otto–Bures–Wasserstein vs Fisher–Rao)
-- ============================================================================

section OttoBuresWassersteinBridge

open Matrix InfoGeometry.Canonical.NoncommutativeOperatorBridge

/-- Matrix Frobenius inner product `tr(Uᵀ V)` corresponding to the finite Otto /
    $L^2(\mathrm{Diff})$ ambient Euclidean metric prior to orthogonal polar quotient. -/
def frobeniusMetric {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n] :
    Matrix n n R →ₗ[R] Matrix n n R →ₗ[R] R :=
  LinearMap.mk₂ R (fun U V => Matrix.trace (Uᵀ * V))
    (fun U₁ U₂ V => by
      have h : (U₁ + U₂)ᵀ * V = U₁ᵀ * V + U₂ᵀ * V := by
        rw [Matrix.transpose_add, add_mul]
      rw [h, Matrix.trace_add])
    (fun r U V => by
      have h : (r • U)ᵀ * V = r • (Uᵀ * V) := by
        rw [Matrix.transpose_smul, Algebra.smul_mul_assoc]
      rw [h, Matrix.trace_smul, smul_eq_mul])
    (fun U V₁ V₂ => by
      have h : Uᵀ * (V₁ + V₂) = Uᵀ * V₁ + Uᵀ * V₂ := by
        rw [mul_add]
      rw [h, Matrix.trace_add])
    (fun r U V => by
      have h : Uᵀ * (r • V) = r • (Uᵀ * V) := by
        rw [Algebra.mul_smul_comm]
      rw [h, Matrix.trace_smul, smul_eq_mul])

/-- Right invariance of `frobeniusMetric` under the orthogonal fiber `Q * Qᵀ = 1`
    (finite-dimensional analogue of $L^2(\mathrm{Diff})$ right-invariance under
    volume-preserving diffeomorphisms). -/
theorem frobeniusMetric_rightOrthogonal_invariant
    {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]
    (U V Q : Matrix n n R) (hQ : Q * Qᵀ = 1) :
    frobeniusMetric (U * Q) (V * Q) = frobeniusMetric U V := by
  change Matrix.trace ((U * Q)ᵀ * (V * Q)) = Matrix.trace (Uᵀ * V)
  rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ V Q,
    Matrix.trace_mul_comm Qᵀ ((Uᵀ * V) * Q), Matrix.mul_assoc (Uᵀ * V) Q Qᵀ, hQ, Matrix.mul_one]

/-- Skew-adjointness of `so(n)` commutators for `frobeniusMetric`:
    `tr([ξ, U]ᵀ V) + tr(Uᵀ [ξ, V]) = 0` for `ξᵀ = -ξ`. -/
theorem frobeniusMetric_skew_descent
    {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]
    (ξ U V : Matrix n n R) (hξ : ξᵀ = -ξ) :
    frobeniusMetric (ξ * U - U * ξ) V + frobeniusMetric U (ξ * V - V * ξ) = 0 := by
  change Matrix.trace ((ξ * U - U * ξ)ᵀ * V) + Matrix.trace (Uᵀ * (ξ * V - V * ξ)) = 0
  have h1 : (ξ * U - U * ξ)ᵀ * V = (Uᵀ * (-ξ) - (-ξ) * Uᵀ) * V := by
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, hξ]
  have h2 : (Uᵀ * (-ξ) - (-ξ) * Uᵀ) * V = -(Uᵀ * (ξ * V)) + ξ * (Uᵀ * V) := by
    rw [mul_neg, neg_mul, sub_neg_eq_add, add_mul, neg_mul, Matrix.mul_assoc, Matrix.mul_assoc]
  have h3 : Uᵀ * (ξ * V - V * ξ) = Uᵀ * (ξ * V) - (Uᵀ * V) * ξ := by
    rw [mul_sub, Matrix.mul_assoc]
  rw [h1, h2, h3, ← Matrix.trace_add]
  have hsum : (-(Uᵀ * (ξ * V)) + ξ * (Uᵀ * V)) + (Uᵀ * (ξ * V) - (Uᵀ * V) * ξ) =
      ξ * (Uᵀ * V) - (Uᵀ * V) * ξ := by
    abel
  rw [hsum, sub_eq_add_neg, Matrix.trace_add, Matrix.trace_neg,
    Matrix.trace_mul_comm ξ (Uᵀ * V), add_neg_cancel]

/-- Every skew generator `ξᵀ = -ξ` induces an operatorial Killing field for both
    `Matrix.traceLinearMap` and `frobeniusMetric`. -/
theorem frobeniusMetric_innerDeriv_mem_operatorialKilling
    {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]
    (ξ : Matrix n n R) (hξ : ξᵀ = -ξ) :
    NoncommDerivation.innerDeriv (R := R) ξ ∈
      operatorialKillingLieSubalgebra R (Matrix n n R)
        (Matrix.traceLinearMap n R R) (frobeniusMetric (R := R) (n := n)) := by
  refine ⟨fun a => ?_, fun u v => ?_⟩
  · change Matrix.trace (ξ * a - a * ξ) = 0
    rw [sub_eq_add_neg, Matrix.trace_add, Matrix.trace_neg,
      Matrix.trace_mul_comm ξ a, add_neg_cancel]
  · exact frobeniusMetric_skew_descent ξ u v hξ

/-- Polar orthogonal decomposition orthogonality: symmetric horizontal tangents `Sᵀ = S`
    are `frobeniusMetric`-orthogonal to skew vertical tangents `ξᵀ = -ξ`. -/
theorem frobeniusMetric_symm_skew_orthogonal {n : Type*} [Fintype n] [DecidableEq n]
    (S ξ : Matrix n n ℝ) (hS : Sᵀ = S) (hξ : ξᵀ = -ξ) :
    frobeniusMetric S ξ = 0 := by
  change Matrix.trace (Sᵀ * ξ) = 0
  rw [hS]
  have htr : Matrix.trace (S * ξ) = -Matrix.trace (S * ξ) := by
    calc Matrix.trace (S * ξ)
        = Matrix.trace ((S * ξ)ᵀ) := (Matrix.trace_transpose (S * ξ)).symm
      _ = Matrix.trace (ξᵀ * Sᵀ) := by rw [Matrix.transpose_mul]
      _ = Matrix.trace ((-ξ) * S) := by rw [hξ, hS]
      _ = -Matrix.trace (ξ * S) := by rw [neg_mul, Matrix.trace_neg]
      _ = -Matrix.trace (S * ξ) := by rw [Matrix.trace_mul_comm ξ S]
  have hzero : Matrix.trace (S * ξ) + Matrix.trace (S * ξ) = 0 :=
    add_eq_zero_iff_eq_neg.mpr htr
  rw [← two_mul] at hzero
  exact (mul_eq_zero.mp hzero).resolve_left two_ne_zero

/-- The infinitesimal right-orthogonal action is Killing for the ambient
    Frobenius metric: its two differentiated slots cancel by trace cyclicity.
    This is the vertical-action identity for `A ↦ A Q`, distinct from the
    commutator action handled by `frobeniusMetric_skew_descent`. -/
theorem frobeniusMetric_rightSkew_action_isKilling
    {n : Type*} [Fintype n] [DecidableEq n]
    (U V Ω : Matrix n n ℝ) (hΩ : Ωᵀ = -Ω) :
    frobeniusMetric (U * Ω) V + frobeniusMetric U (V * Ω) = 0 := by
  change Matrix.trace ((U * Ω)ᵀ * V) + Matrix.trace (Uᵀ * (V * Ω)) = 0
  have hfirst : (U * Ω)ᵀ * V = -(Ω * (Uᵀ * V)) := by
    rw [Matrix.transpose_mul, hΩ]
    simp only [Matrix.neg_mul, Matrix.mul_assoc]
  have hsecond : Uᵀ * (V * Ω) = (Uᵀ * V) * Ω := by
    rw [Matrix.mul_assoc]
  rw [hfirst, hsecond, Matrix.trace_neg,
    Matrix.trace_mul_comm Ω (Uᵀ * V)]
  exact neg_add_cancel (Matrix.trace ((Uᵀ * V) * Ω))

/-- A horizontal tangent `S A`, with `S` symmetric, is Frobenius-orthogonal
    to the vertical tangent `A Ω` of the right orthogonal action, with `Ω`
    skew-symmetric. -/
theorem frobeniusMetric_rightHorizontal_vertical_orthogonal
    {n : Type*} [Fintype n] [DecidableEq n]
    (S A Ω : Matrix n n ℝ) (hS : Sᵀ = S) (hΩ : Ωᵀ = -Ω) :
    frobeniusMetric (S * A) (A * Ω) = 0 := by
  have hSA : (Aᵀ * S * A)ᵀ = Aᵀ * S * A := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hS]
    simp only [Matrix.mul_assoc]
  change Matrix.trace ((S * A)ᵀ * (A * Ω)) = 0
  rw [Matrix.transpose_mul, hS]
  simp only [Matrix.mul_assoc]
  calc
    Matrix.trace (Aᵀ * (S * (A * Ω))) = Matrix.trace ((Aᵀ * S * A) * Ω) := by
      simp only [Matrix.mul_assoc]
    _ = 0 := by
      have horth := frobeniusMetric_symm_skew_orthogonal (Aᵀ * S * A) Ω hSA hΩ
      change Matrix.trace ((Aᵀ * S * A)ᵀ * Ω) = 0 at horth
      rw [hSA] at horth
      exact horth

/-- Bures–Wasserstein right-orthogonal quotient map on finite real matrices:
    `A ↦ A Aᵀ`. -/
def bwProj {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) : Matrix n n ℝ := A * Aᵀ

/-- The finite-matrix linear map assigned to tangent vectors for the
    Bures–Wasserstein projection formula: `X Aᵀ + A Xᵀ`. -/
def bwPushforward {n : Type*} [Fintype n] [DecidableEq n]
    (A X : Matrix n n ℝ) : Matrix n n ℝ := X * Aᵀ + A * Xᵀ

section BuresProjectionDifferential

noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Directional derivative of the finite Bures projection along an affine
    matrix line. This verifies that `bwPushforward` is the actual derivative
    coefficient under Mathlib's product topology on `Matrix n n ℝ`. -/
theorem hasDerivAt_bwProj (A X : Matrix n n ℝ) :
    HasDerivAt (fun t : ℝ => bwProj (A + t • X)) (bwPushforward A X) 0 := by
  have hexpand : ∀ t : ℝ, bwProj (A + t • X) =
      bwProj A + t • bwPushforward A X + (t * t) • bwProj X := by
    intro t
    unfold bwProj bwPushforward
    simp only [Matrix.transpose_add, Matrix.transpose_smul, add_mul, mul_add,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, smul_add]
    abel
  simp_rw [hexpand]
  refine hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => ?_
  dsimp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have h1 : HasDerivAt (fun t : ℝ => t * bwPushforward A X i j) (bwPushforward A X i j) 0 := by
    have h := (hasDerivAt_id (0 : ℝ)).mul_const (bwPushforward A X i j)
    rw [one_mul] at h
    exact h
  have h2 : HasDerivAt (fun t : ℝ => (t * t) * bwProj X i j) 0 0 := by
    have hsq := ((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_id (0 : ℝ))).mul_const (bwProj X i j)
    simp only [id_eq, one_mul, zero_mul, add_zero] at hsq
    exact hsq
  have hall := ((hasDerivAt_const (0 : ℝ) (bwProj A i j)).add h1).add h2
  rw [zero_add, add_zero] at hall
  exact hall

end

end BuresProjectionDifferential

/-- The Bures–Wasserstein projection is constant on right orthogonal fibers. -/
theorem bwProj_right_orthogonal_invariant
    {n : Type*} [Fintype n] [DecidableEq n]
    (A Q : Matrix n n ℝ) (hQ : Q * Qᵀ = 1) :
    bwProj (A * Q) = bwProj A := by
  dsimp [bwProj]
  rw [Matrix.transpose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc Q Qᵀ Aᵀ, hQ, Matrix.one_mul]

/-- The defined Bures tangent map annihilates vertical vectors `A Ω` for
    skew-symmetric `Ω`. -/
theorem bwPushforward_vertical_eq_zero
    {n : Type*} [Fintype n] [DecidableEq n]
    (A Ω : Matrix n n ℝ) (hΩ : Ωᵀ = -Ω) :
    bwPushforward A (A * Ω) = 0 := by
  dsimp [bwPushforward]
  rw [Matrix.transpose_mul, hΩ, Matrix.neg_mul, Matrix.mul_neg,
    Matrix.mul_assoc, add_neg_cancel]

/-- The defined Bures tangent map sends symmetric vectors `S A` to the
    Lyapunov expression `S Π(A) + Π(A) S`. -/
theorem bwPushforward_horizontal_lyapunov
    {n : Type*} [Fintype n] [DecidableEq n]
    (A S : Matrix n n ℝ) (hS : Sᵀ = S) :
    bwPushforward A (S * A) = S * bwProj A + bwProj A * S := by
  dsimp [bwPushforward, bwProj]
  rw [Matrix.transpose_mul, hS, Matrix.mul_assoc, Matrix.mul_assoc]

/-- Frobenius pairing of horizontal lifts descends to the Bures–Wasserstein
    Lyapunov pairing on the covariance `Π(A) = A Aᵀ`. -/
theorem frobeniusMetric_horizontal_eq_buresWasserstein
    {n : Type*} [Fintype n] [DecidableEq n]
    (A S_U S_V : Matrix n n ℝ) (hU : S_Uᵀ = S_U) :
    frobeniusMetric (S_U * A) (S_V * A) =
      Matrix.trace (S_U * S_V * bwProj A) := by
  change Matrix.trace ((S_U * A)ᵀ * (S_V * A)) =
    Matrix.trace (S_U * S_V * (A * Aᵀ))
  rw [Matrix.transpose_mul, hU]
  have h1 : Aᵀ * S_U * (S_V * A) = Aᵀ * (S_U * S_V * A) := by
    simp only [Matrix.mul_assoc]
  rw [h1, Matrix.trace_mul_comm Aᵀ (S_U * S_V * A)]
  simp only [Matrix.mul_assoc]

/-- Finite Gaussian Bures–Wasserstein / Otto metric in Lyapunov tangent coordinates
    `Ṁ = M S + S M` (KMM §6.3, dual Lyapunov pairing `tr(Sᵀ M T)`). -/
def buresWassersteinLyapunovMetric {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]
    (M S T : Matrix n n R) : R :=
  Matrix.trace (Sᵀ * M * T)

/-- At identity `M = 1`, where tangent variations satisfy `Ṁ = 2 S`, the Fisher–Rao SPD
    metric and the Bures–Wasserstein Lyapunov metric agree up to the factor `4`. -/
theorem kmmSPDMetric_at_one_eq_four_mul_buresWasserstein
    {n : Type*} [Fintype n] [DecidableEq n]
    (S T : Matrix n n ℝ) (hS : Sᵀ = S) :
    kmmSPDMetric (1 : Matrix n n ℝ) ((2 : ℝ) • S) ((2 : ℝ) • T) =
      4 * buresWassersteinLyapunovMetric (1 : Matrix n n ℝ) S T := by
  unfold kmmSPDMetric buresWassersteinLyapunovMetric
  rw [Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, hS]
  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, Matrix.trace_smul, smul_eq_mul]
  norm_num

/-- **Scaling Separation (Fisher–Rao vs. Otto–Bures–Wasserstein)**:
    Fisher–Rao (`kmmSPDMetric`) is dilation-invariant (homogeneous of degree `0`), whereas
    Bures–Wasserstein (`buresWassersteinLyapunovMetric`) is homogeneous of degree `1` in `M`
    (reflecting KMM Ch. 4.3 affine invariance vs Wasserstein scaling). -/
theorem buresWasserstein_vs_fisherRao_scaling
    {n : Type*} [Fintype n] [DecidableEq n]
    (X Y S T : Matrix n n ℝ) (c : ℝ) (hc : c ≠ 0) :
    kmmSPDMetric (c⁻¹ • (1 : Matrix n n ℝ)) (c • X) (c • Y) = kmmSPDMetric 1 X Y ∧
      buresWassersteinLyapunovMetric (c • (1 : Matrix n n ℝ)) S T =
        c * buresWassersteinLyapunovMetric 1 S T := by
  constructor
  · unfold kmmSPDMetric
    have hL : ∀ Z : Matrix n n ℝ,
        (c⁻¹ • (1 : Matrix n n ℝ)) * (c • Z) = Z := by
      intro Z
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, inv_mul_cancel₀ hc,
        one_smul, Matrix.one_mul]
    rw [Matrix.mul_assoc ((c⁻¹ • (1 : Matrix n n ℝ)) * (c • X)) (c⁻¹ • (1 : Matrix n n ℝ)) (c • Y),
      hL X, hL Y, Matrix.one_mul, Matrix.mul_one]
  · unfold buresWassersteinLyapunovMetric
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, Matrix.trace_smul, smul_eq_mul,
      Matrix.mul_one]

/-- Ambient total-space Frobenius cost data on `Matrix n n ℝ`, using
    `√(tr((A - B)ᵀ (A - B)))`. This instantiates the abstract cost interface;
    it is not the quotient Bures–Wasserstein distance and proves no invariance
    under the right-orthogonal fibers of `bwProj`. -/
noncomputable def matrixFrobeniusBuresDatum (n : Type*) [Fintype n] [DecidableEq n] :
    InfoGeometry.Thermo.BuresWassersteinKMSCost.BuresWassersteinDatum
      (Matrix n n ℝ) ⟨Set.univ⟩ where
  dist A B := Real.sqrt (Matrix.trace ((A.val - B.val)ᵀ * (A.val - B.val)))
  squaredDist A B := Matrix.trace ((A.val - B.val)ᵀ * (A.val - B.val))
  dist_nonneg A B := Real.sqrt_nonneg _
  squaredDist_nonneg A B := by
    change 0 ≤ ∑ i : n, ((A.val - B.val)ᵀ * (A.val - B.val)) i i
    refine Finset.sum_nonneg fun i _ => ?_
    rw [Matrix.mul_apply]
    refine Finset.sum_nonneg fun j _ => ?_
    rw [Matrix.transpose_apply]
    exact mul_self_nonneg ((A.val - B.val) j i)
  dist_self A := by
    rw [sub_self, Matrix.transpose_zero, Matrix.zero_mul, Matrix.trace_zero, Real.sqrt_zero]
  squaredDist_self A := by
    rw [sub_self, Matrix.transpose_zero, Matrix.zero_mul, Matrix.trace_zero]

/-- The ambient Frobenius cost above does not descend along `bwProj`: the
identity and its right-orthogonal translate `-I₂` have the same image but
strictly positive squared Frobenius separation. -/
theorem matrixFrobeniusBuresDatum_not_bwProj_fiber_invariant :
    let I₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Q₂ : Matrix (Fin 2) (Fin 2) ℝ := -1
    let p : InfoGeometry.Thermo.BuresWassersteinKMSCost.PositiveState
        (⟨Set.univ⟩ : InfoGeometry.Thermo.BuresWassersteinKMSCost.PositiveStateDomain
          (Matrix (Fin 2) (Fin 2) ℝ)) := ⟨I₂, Set.mem_univ _⟩
    let q : InfoGeometry.Thermo.BuresWassersteinKMSCost.PositiveState
        (⟨Set.univ⟩ : InfoGeometry.Thermo.BuresWassersteinKMSCost.PositiveStateDomain
          (Matrix (Fin 2) (Fin 2) ℝ)) := ⟨Q₂, Set.mem_univ _⟩
    (matrixFrobeniusBuresDatum (Fin 2)).squaredDist p q = 8 ∧
      bwProj (I₂ * Q₂) = bwProj I₂ := by
  dsimp
  constructor
  · norm_num [matrixFrobeniusBuresDatum, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.trace, Fin.sum_univ_two]
  · simp [bwProj, Matrix.transpose_neg]

end OttoBuresWassersteinBridge

end InfoGeometry.Canonical.KhesinMisiolekModinBridge
