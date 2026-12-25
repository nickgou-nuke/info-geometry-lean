/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

-- Archetype 1 owners
import InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare
import InfoGeometry.Synthesis.Tripotent5FrameTangentDrazin
import InfoGeometry.Clifford.Cl55Matrix32SpinLieEquiv

-- Archetype 2 owners
import InfoGeometry.Synthesis.CayleyBergmanSouriauLegendreBridge
import InfoGeometry.Synthesis.UnifiedKahlerParaKahlerCayleyBridge
import InfoGeometry.Potential.Thermo
import InfoGeometry.Canonical.KoszulVinbergOnsagerCompatibility
import InfoGeometry.Probability.GaussianTraceLogdet

-- Archetype 3 owners
import InfoGeometry.Analysis.LogDetSelfConcordantBarrier
import InfoGeometry.Canonical.OperatorLogDetDikinGeometry
import InfoGeometry.Physics.HilbertApollonianProjectiveBridge
import InfoGeometry.Erlangen.BirkhoffHilbertConeMetric
import InfoGeometry.Synthesis.BirkhoffDikinLandauerCarnotBridge

-- Archetype 4 owners
import InfoGeometry.Algebraic.ThoulessValatinStaticSoftMode
import InfoGeometry.Canonical.Drazin
import InfoGeometry.Algebraic.GoldstoneThoulessValatinDrazin
import InfoGeometry.Algebraic.DrazinMoorePenrosePartitionBridge
import InfoGeometry.Algebraic.DrazinSchurSylvester

-- Archetype 5 owners
import InfoGeometry.Algebraic.OperatorModularForms
import InfoGeometry.QuantumGeometry.HacklBianchiKahlerGaussianBridge
import InfoGeometry.Algebraic.FiniteAbelianFourierTransform

-- Archetype 6 owners
import InfoGeometry.Canonical.IndexedArnoldKZComplex
import InfoGeometry.Canonical.MajoranaGaudinArnoldBridge
import InfoGeometry.Synthesis.KZGaudinRichardsonMajoranaBridge
import InfoGeometry.Canonical.MajoranaSpinCoherentVietaBridge

-- Archetype 7 owners
import InfoGeometry.Topology.KleinRealOperatorDescent
import InfoGeometry.Canonical.KleinPlabicBipartiteCPTTwistUnification
import InfoGeometry.Algebraic.GeneralizedNarainLattice

-- Archetype 8 owners
import InfoGeometry.Canonical.OzakiISliceExactness
import InfoGeometry.Canonical.OzakiIICRTExactness
import InfoGeometry.Singular.OzakiCrtDotProductExact
import InfoGeometry.Algebraic.OzakiHyperpowerDrazin

-- Order-3 Hessian / Jordan Curvature canonical owner
import InfoGeometry.PureMath.HessianCurvatureJordan

-- Four-Faces Galois / Drazin / Picard-Vessiot synthesis owner
import InfoGeometry.Synthesis.GaloisDrazinPicardVessiot

/-!
# Canonical Pure-Mathematics Archetype Index (`MathArchetypes`)

Domain-independent canonical index exposing Archetypes 1–8a/8b/8c together with
Lie-cocycle Hessian geometry, metriplectic / `su(1,1)` systems, modular
CRT matrix multiplication, and Order-3 SPD Hessian curvature (`HessianCurvatureJordan`)
under purely mathematical names.
-/

set_option autoImplicit false

namespace MathArchetypes

/-!
## Archetype 1: Split Clifford–Krein Algebras & 5-Graded Tripotent Orbits
-/
namespace Archetype1

open scoped Matrix
open InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare
open InfoGeometry.Tripotent5FrameDynamics
open InfoGeometry.Clifford.Cl55Matrix32SpinLieEquiv

/-- Tripotent orthogonal idempotent frame `(Pp, Pm)` generating `J = Pp - Pm`. -/
abbrev TripotentFrame := InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare.TripotentFrame

/-- Adjoint commutator `ad T X = T * X - X * T`. -/
abbrev ad := @InfoGeometry.Tripotent5FrameDynamics.ad

/-- Integer-scaled group inverse `4 (ad_T)^D`. -/
abbrev adDrazin4 := @InfoGeometry.Tripotent5FrameDynamics.adDrazin4

/-- Integer-scaled tangent projector `4 Π_tan`. -/
abbrev tanProj4 := @InfoGeometry.Tripotent5FrameDynamics.tanProj4

/-- Direct sandwich projector onto the `±1` grades: `Π_{±1}(X) = T² X + X T² - 2 T² X T²`. -/
abbrev sandwichProj1 := @InfoGeometry.Tripotent5FrameDynamics.sandwichProj1

/-- Direct sandwich projector onto the `±2` grades: `Π_{±2}(X) = (1/2) (T² X T² - T X T)`. -/
abbrev sandwichProj2 := @InfoGeometry.Tripotent5FrameDynamics.sandwichProj2

/-- Cubic contraction `ad_T³(X) = ad_T(X) - 3 T ad_T(X) T` for a tripotent `T³ = T`. -/
theorem ad_cube_identity {R : Type*} [Ring R] (T X : R) (hT : T * T * T = T) :
    ad T (ad T (ad T X)) = ad T X - 3 * (T * ad T X * T) :=
  ad_cube_eq T X hT

/-- Exact 5-grading minimal polynomial `ad_T⁵ - 5 ad_T³ + 4 ad_T = 0` for `T³ = T`. -/
theorem ad_five_grading_poly {R : Type*} [Ring R] (T X : R) (hT : T * T * T = T) :
    ad T (ad T (ad T (ad T (ad T X)))) - 5 * ad T (ad T (ad T X)) + 4 * ad T X = 0 :=
  InfoGeometry.Tripotent5FrameDynamics.ad_five_grading_poly T X hT

/-- Right group-inverse law (scaled by 4): `ad_T (D₄ (ad_T X)) = 4 ad_T X`. -/
theorem ad_group_inv4_right {R : Type*} [Ring R] (T X : R) (hT : T * T * T = T) :
    ad T (adDrazin4 T (ad T X)) = 4 * ad T X :=
  ad_adDrazin4_ad T X hT

/-- Left group-inverse law (scaled by 16): `D₄ (ad_T (D₄ X)) = 4 D₄ X`. -/
theorem ad_group_inv4_left {R : Type*} [Ring R] (T X : R) (hT : T * T * T = T) :
    adDrazin4 T (ad T (adDrazin4 T X)) = 4 * adDrazin4 T X :=
  adDrazin4_ad_adDrazin4 T X hT

/-- `ad_T (D₄ X)` equals the tangent projector `tanProj4 T X`. -/
theorem ad_group_inv4_eq_tan_proj4 {R : Type*} [Ring R] (T X : R) (hT : T * T * T = T) :
    ad T (adDrazin4 T X) = tanProj4 T X :=
  ad_adDrazin4_eq_tanProj4 T X hT

/-- Every orbit velocity `V = [T, W]` satisfies `T² V + T V T + V T² = V`. -/
theorem tangent_of_ad {R : Type*} [Ring R] (T W : R) (hT : T * T * T = T) :
    let V := ad T W
    T * T * V + T * V * T + V * T * T = V :=
  InfoGeometry.Tripotent5FrameDynamics.tangent_of_ad T W hT

/-- Every linearized tripotent tangent vector is fixed by `tanProj4` (scaled by 4). -/
theorem tan_proj4_eq_of_tangent {R : Type*} [Ring R] (T V : R) (hT : T * T * T = T)
    (hV : T * T * V + T * V * T + V * T * T = V) :
    tanProj4 T V = 4 * V :=
  tanProj4_eq_of_tangent T V hT hV

/-- Complete idempotence, mutual orthogonality, and completeness for tripotent Peirce projectors. -/
theorem tripotent_peirce_relations {A : Type*} [Ring A] [Algebra ℝ A] {T : A}
    (hT : T * T * T = T) :
    peircePlus T * peircePlus T = peircePlus T ∧
    peirceMinus T * peirceMinus T = peirceMinus T ∧
    peirceZero T * peirceZero T = peirceZero T ∧
    peircePlus T * peirceMinus T = 0 ∧
    peirceMinus T * peircePlus T = 0 ∧
    peircePlus T * peirceZero T = 0 ∧
    peirceZero T * peircePlus T = 0 ∧
    peirceMinus T * peirceZero T = 0 ∧
    peirceZero T * peirceMinus T = 0 ∧
    peircePlus T + peirceZero T + peirceMinus T = 1 ∧
    peircePlus T - peirceMinus T = T ∧
    peircePlus T + peirceMinus T = T * T :=
  peirce_relations_of_tripotent hT

/-- Five-graded Lie bracket closure `[g_i, g_j] ≤ g_{i + j}`. -/
theorem tripotent_five_grade_lie_closure {A : Type*} [Ring A] [Algebra ℝ A]
    (F : TripotentFrame A) (i j : ℤ) {X Y : A}
    (hX : X ∈ gradeSubmodule F i) (hY : Y ∈ gradeSubmodule F j) :
    X * Y - Y * X ∈ gradeSubmodule F (i + j) :=
  InfoGeometry.Tripotent5FrameDynamics.tripotent_five_grade_lie_closure F i j hX hY

/-- `Π_{±2}` is idempotent, orthogonal to `Π_{±1}`, and agrees with `gradeP2 + gradeM2`. -/
theorem sandwich_proj_even2 {R : Type*} [Ring R] [Invertible (2 : R)]
    (F : TripotentFrame R) (X : R) :
    sandwichProj2 F.J (sandwichProj2 F.J X) = sandwichProj2 F.J X ∧
    sandwichProj2 F.J (sandwichProj1 F.J X) = 0 ∧
    sandwichProj2 F.J X = F.gradeP2 X + F.gradeM2 X :=
  ⟨sandwichProj2_idemp F.J X F.tripotent_cube,
   sandwichProj2_sandwichProj1 F.J X F.tripotent_cube,
   sandwichProj2_eq_gradeP2_add_gradeM2 F X⟩

/-- `Π_{±1}` is idempotent, orthogonal to `Π_{±2}`, and agrees with `gradeP1 + gradeM1`. -/
theorem sandwich_proj_odd1 {R : Type*} [Ring R] [Invertible (2 : R)]
    (F : TripotentFrame R) (X : R) :
    sandwichProj1 F.J (sandwichProj1 F.J X) = sandwichProj1 F.J X ∧
    sandwichProj1 F.J (sandwichProj2 F.J X) = 0 ∧
    sandwichProj1 F.J X = F.gradeP1 X + F.gradeM1 X :=
  ⟨sandwichProj1_idemp F.J X F.tripotent_cube,
   sandwichProj1_sandwichProj2 F.J X F.tripotent_cube,
   sandwichProj1_eq_gradeP1_add_gradeM1 F X⟩

/-- `4 (Π_{±2}(X) + Π_{±1}(X)) = tanProj4 T X`. -/
theorem sandwich_proj_sum_eq_tan_proj {R : Type*} [Ring R] [Invertible (2 : R)]
    (T X : R) :
    4 * (sandwichProj2 T X + sandwichProj1 T X) = tanProj4 T X :=
  sandwichProj2_add_sandwichProj1_eq_tanProj4 T X

/-- Orbit tangent characterization: `V ∈ range (ad T) ↔ T² V + T V T + V T² = V`
and `V ∈ range (ad T) ↔ Π_{±2}(V) + Π_{±1}(V) = V`. -/
theorem mem_range_ad_iff_tangent_eq {R : Type*} [Ring R] [Invertible (2 : R)]
    (T V : R) (hT : T * T * T = T) :
    (V ∈ Set.range (ad T) ↔ T * T * V + T * V * T + V * T * T = V) ∧
    (V ∈ Set.range (ad T) ↔ sandwichProj2 T V + sandwichProj1 T V = V) :=
  ⟨InfoGeometry.Tripotent5FrameDynamics.mem_range_ad_iff_tangent_eq T V hT,
   mem_range_ad_iff_sandwichProj_sum_eq T V hT⟩

/-- Real algebra isomorphism `Cl(5,5) ≃ₐ[ℝ] M₃₂(ℝ)`. -/
noncomputable def cl55_equiv_mat32 :=
  InfoGeometry.Clifford.Cl55Matrix32SpinLieEquiv.cl55EquivMat32

/-- Real algebra isomorphism `ClPQ 5 5 ≃ₐ[ℝ] M₃₂(ℝ)`. -/
noncomputable def cl_split55_equiv_mat32 :=
  InfoGeometry.Clifford.Cl55Matrix32SpinLieEquiv.clPQ55EquivMat32

/-- Lie isomorphism between the bivector Lie algebra of `Q55` and the spin subalgebra in `Cl(5,5)`. -/
noncomputable def clifford_bivector_equiv_spin_lie :=
  InfoGeometry.Clifford.Cl55Matrix32SpinLieEquiv.bivectorLieEquivSpinSubalgebra

/-- Lie isomorphism between the spin Lie algebra and `so(5,5)`. -/
noncomputable def spin_55_lie_equiv_so55 :=
  InfoGeometry.Clifford.Cl55Matrix32SpinLieEquiv.spinLieEquivSo

/-- Krein adjoint `X♯ = γ Xᴴ γ` relative to an indefinite Hermitian involution `γ`. -/
def krein_adjoint {n : ℕ} (γ X : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  γ * Xᴴ * γ

/-- **Krein–Cayley Chart Identity:**
For `S = (1 - B) * V` with `(1 + B) * V = 1`:
`γ - Sᴴ * γ * S = 2 • (Vᴴ * (Bᴴ * γ + γ * B) * V)`. -/
theorem krein_cayley_chart_identity {n : ℕ} (γ B V : Matrix (Fin n) (Fin n) ℂ)
    (hV : (1 + B) * V = 1) :
    let S := (1 - B) * V
    γ - Sᴴ * γ * S = (2 : ℂ) • (Vᴴ * (Bᴴ * γ + γ * B) * V) := by
  intro S
  have hVct : Vᴴ * (1 + Bᴴ) = 1 := by
    have h := congrArg Matrix.conjTranspose hV
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_add, Matrix.conjTranspose_one] at h
    exact h
  have hSct : Sᴴ = Vᴴ * (1 - Bᴴ) := by
    dsimp [S]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one]
  have hmid :
      (1 + Bᴴ) * γ * (1 + B) - (1 - Bᴴ) * γ * (1 - B) =
        (2 : ℂ) • (Bᴴ * γ + γ * B) := by
    rw [two_smul]
    noncomm_ring
  calc
    γ - Sᴴ * γ * S
        = (Vᴴ * (1 + Bᴴ)) * γ * ((1 + B) * V) - (Vᴴ * (1 - Bᴴ)) * γ * ((1 - B) * V) := by
            rw [hVct, hV, one_mul, mul_one, hSct]
    _ = Vᴴ * ((1 + Bᴴ) * γ * (1 + B) - (1 - Bᴴ) * γ * (1 - B)) * V := by noncomm_ring
    _ = Vᴴ * ((2 : ℂ) • (Bᴴ * γ + γ * B)) * V := by rw [hmid]
    _ = (2 : ℂ) • (Vᴴ * (Bᴴ * γ + γ * B) * V) := by
          rw [Matrix.mul_smul, Matrix.smul_mul]

/-- Non-isotropic Krein Householder reflection `R_u = I - (2 / (uᴴ γ u)) u uᴴ γ`. -/
noncomputable def krein_householder_reflection {n : ℕ}
    (γ : Matrix (Fin n) (Fin n) ℂ) (u : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  let α : ℂ := dotProduct (star u) (γ *ᵥ u)
  (1 : Matrix (Fin n) (Fin n) ℂ) - (2 / α) • (Matrix.vecMulVec u (star u) * γ)

private lemma star_vecMulVec_self {n : ℕ} (u : Fin n → ℂ) :
    (Matrix.vecMulVec u (star u))ᴴ = Matrix.vecMulVec u (star u) := by
  ext i j
  simp [Matrix.vecMulVec, Matrix.conjTranspose_apply, mul_comm]

private lemma vecMulVec_mul_gamma_mul_vecMulVec {n : ℕ}
    (γ : Matrix (Fin n) (Fin n) ℂ) (u : Fin n → ℂ) :
    Matrix.vecMulVec u (star u) * γ * Matrix.vecMulVec u (star u) =
      (dotProduct (star u) (γ *ᵥ u)) • Matrix.vecMulVec u (star u) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul,
    dotProduct, Matrix.mulVec]
  calc
    ∑ k : Fin n, (∑ l : Fin n, u i * star u l * γ l k) * (u k * star u j)
        = ∑ k : Fin n, ∑ l : Fin n, (u i * star u j) * (star u l * (γ l k * u k)) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun l _ => by ring
    _ = (u i * star u j) * ∑ k : Fin n, ∑ l : Fin n, star u l * (γ l k * u k) := by
            simp_rw [← Finset.mul_sum]
    _ = (u i * star u j) * ∑ l : Fin n, star u l * ∑ k : Fin n, γ l k * u k := by
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ => by rw [Finset.mul_sum]
    _ = (∑ l : Fin n, star u l * ∑ k : Fin n, γ l k * u k) * (u i * star u j) := by
            rw [mul_comm]

private lemma star_quad_hermitian {n : ℕ} (γ : Matrix (Fin n) (Fin n) ℂ)
    (hγ : γᴴ = γ) (u : Fin n → ℂ) :
    star (dotProduct (star u) (γ *ᵥ u)) = dotProduct (star u) (γ *ᵥ u) := by
  simp only [dotProduct, Matrix.mulVec, star_sum, star_mul, Pi.star_apply,
    star_star, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hji : star (γ j i) = γ i j := by
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i j) hγ
    simpa [Matrix.conjTranspose_apply] using h
  rw [hji]
  ring

/-- **Krein Householder Reflection Isometry:**
When `γᴴ = γ` and `uᴴ γ u ≠ 0`, the Krein Householder reflection `R_u` is involutive
(`R_u * R_u = 1`) and `γ`-isometric (`R_uᴴ * γ * R_u = γ`). -/
theorem krein_householder_reflection_isometry {n : ℕ}
    (γ : Matrix (Fin n) (Fin n) ℂ) (hγ : γᴴ = γ) (u : Fin n → ℂ)
    (hα : dotProduct (star u) (γ *ᵥ u) ≠ 0) :
    let R := krein_householder_reflection γ u
    R * R = 1 ∧ Rᴴ * γ * R = γ := by
  intro R
  set α : ℂ := dotProduct (star u) (γ *ᵥ u)
  set P : Matrix (Fin n) (Fin n) ℂ := Matrix.vecMulVec u (star u)
  have hP_herm : Pᴴ = P := star_vecMulVec_self u
  have hPγP : P * γ * P = α • P := vecMulVec_mul_gamma_mul_vecMulVec γ u
  have hα_star : star α = α := star_quad_hermitian γ hγ u
  have hcoeff_star : star (2 / α) = 2 / α := by
    simp only [star_div₀]
    rw [hα_star]
    norm_num
  have hcoeff : (2 / α) + (2 / α) - (2 / α) * (2 / α) * α = 0 := by
    field_simp [hα]
    ring
  have hR_def : R = 1 - (2 / α) • (P * γ) := rfl
  have hRct : Rᴴ = 1 - (2 / α) • (γ * P) := by
    rw [hR_def, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_mul, hP_herm, hγ, hcoeff_star]
  constructor
  · rw [hR_def]
    calc
      (1 - (2 / α) • (P * γ)) * (1 - (2 / α) • (P * γ))
          = 1 - (2 / α) • (P * γ) - (2 / α) • (P * γ) +
              ((2 / α) * (2 / α)) • ((P * γ * P) * γ) := by
            simp only [sub_mul, mul_sub, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul,
              smul_smul, Matrix.mul_assoc]
            abel
      _ = 1 - ((2 / α) + (2 / α) - (2 / α) * (2 / α) * α) • (P * γ) := by
            rw [hPγP, Matrix.smul_mul, smul_smul]
            have hscalar : ∀ (a b : ℂ) (M : Matrix (Fin n) (Fin n) ℂ),
                (1 : Matrix (Fin n) (Fin n) ℂ) - a • M - a • M + b • M =
                  1 - (a + a - b) • M := by
              intro a b M
              ext i j
              simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
              ring
            exact hscalar (2 / α) (2 / α * (2 / α) * α) (P * γ)
      _ = 1 := by rw [hcoeff, zero_smul, sub_zero]
  · rw [hRct, hR_def]
    calc
      (1 - (2 / α) • (γ * P)) * γ * (1 - (2 / α) • (P * γ))
          = γ - (2 / α) • (γ * P * γ) - (2 / α) • (γ * P * γ) +
              ((2 / α) * (2 / α)) • (γ * (P * γ * P) * γ) := by
            simp only [sub_mul, mul_sub, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul,
              smul_smul, Matrix.mul_assoc]
            abel
      _ = γ - ((2 / α) + (2 / α) - (2 / α) * (2 / α) * α) • (γ * P * γ) := by
            rw [hPγP, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
            have hscalar : ∀ (a b : ℂ) (M : Matrix (Fin n) (Fin n) ℂ),
                γ - a • M - a • M + b • M = γ - (a + a - b) • M := by
              intro a b M
              ext i j
              simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
              ring
            exact hscalar (2 / α) (2 / α * (2 / α) * α) (γ * P * γ)
      _ = γ := by rw [hcoeff, zero_smul, sub_zero]

/-- **Pin Reflection Atlas Reduction for `-1 ∈ σ(S)`:**
Given a Krein isometry `S` (`Sᴴ * γ * S = γ`) with `γᴴ = γ` and a non-isotropic
`(-1)`-eigenvector `S *ᵥ u = -u` (`uᴴ γ u ≠ 0`), left-multiplying by the Krein
reflection `R_u` preserves Krein isometry, flips the `-1` eigenvector `u` to `+1`
(`(R_u * S) *ᵥ u = u`), and acts as `S` on the `γ`-orthogonal complement of `u`. -/
theorem pin_reflection_atlas_reduces_neg_one {n : ℕ}
    (γ S : Matrix (Fin n) (Fin n) ℂ) (hγ : γᴴ = γ)
    (hS : Sᴴ * γ * S = γ)
    (u : Fin n → ℂ) (hu_eig : S *ᵥ u = -u)
    (hα : dotProduct (star u) (γ *ᵥ u) ≠ 0) :
    let R := krein_householder_reflection γ u
    (R * S)ᴴ * γ * (R * S) = γ ∧
    (R * S) *ᵥ u = u ∧
    ∀ w : Fin n → ℂ, dotProduct (star u) (γ *ᵥ w) = 0 → (R *ᵥ w = w) := by
  intro R
  have hR_iso := (krein_householder_reflection_isometry γ hγ u hα).2
  have hRS_iso : (R * S)ᴴ * γ * (R * S) = γ := by
    rw [Matrix.conjTranspose_mul]
    calc
      Sᴴ * Rᴴ * γ * (R * S) = Sᴴ * (Rᴴ * γ * R) * S := by noncomm_ring
      _ = Sᴴ * γ * S := by rw [hR_iso]
      _ = γ := hS
  have hR_apply : ∀ v : Fin n → ℂ,
      R *ᵥ v = v - (2 * dotProduct (star u) (γ *ᵥ v) / dotProduct (star u) (γ *ᵥ u)) • u := by
    intro v
    dsimp [R, krein_householder_reflection]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
    have hPmul : Matrix.vecMulVec u (star u) *ᵥ (γ *ᵥ v) =
        (dotProduct (star u) (γ *ᵥ v)) • u := by
      ext i
      simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Pi.smul_apply, smul_eq_mul,
        mul_assoc, ← Finset.mul_sum]
      rw [mul_comm (u i)]
    rw [hPmul, smul_smul, div_mul_eq_mul_div]
  have hRu : R *ᵥ u = -u := by
    rw [hR_apply u]
    have h2' : (2 * dotProduct (star u) (γ *ᵥ u) / dotProduct (star u) (γ *ᵥ u)) = 2 := by
      field_simp [hα]
    rw [h2', two_smul]
    abel
  refine ⟨hRS_iso, ?_, ?_⟩
  · rw [← Matrix.mulVec_mulVec, hu_eig, Matrix.mulVec_neg, hRu, neg_neg]
  · intro w hw
    rw [hR_apply w, hw, mul_zero, zero_div, zero_smul, sub_zero]

/-- Explicit non-commutativity witness on `M₂(ℂ)`. -/
theorem mat2_complex_noncomm :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A := by
  refine ⟨!![0, 1; 1, 0], !![1, 0; 0, -1], ?_⟩
  intro h
  have h01 := congr_fun (congr_fun h 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h01
  norm_num at h01

end Archetype1

/-!
## Archetype 2: Symmetric Cones, Unified ε-Cayley Domains, & Legendre–Bregman Duality
-/
namespace Archetype2

open scoped Matrix
open InfoGeometry.Synthesis.CayleyBergmanSouriauLegendreBridge
open InfoGeometry.Synthesis.UnifiedKahlerParaKahlerCayleyBridge
open InfoGeometry.LogPotential
open InfoGeometry.Probability

/-- Exact Cayley–Bergman defect identity on `Z = X + i • β`:
`1 - Wᴴ W = 4 • (Vᴴ β V)`. -/
theorem cayley_bergman_identity {n : ℕ} (X β V : Matrix (Fin n) (Fin n) ℂ)
    (hX : Xᴴ = X) (hβ : βᴴ = β)
    (hV : ((X + Complex.I • β) + Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) * V = 1) :
    let Z := X + Complex.I • β
    let W := InfoGeometry.Synthesis.CayleyFutureTubeBergmanBridge.cayleyW Z V
    (1 : Matrix (Fin n) (Fin n) ℂ) - Wᴴ * W = (4 : ℂ) • (Vᴴ * β * V) :=
  InfoGeometry.Synthesis.CayleyBergmanSouriauLegendreBridge.cayley_bergman_identity X β V hX hβ hV

/-- Determinant identity `det(1 - Wᴴ W) = 16 |det V|² det β` on `M₂(ℂ)`. -/
theorem cayley_bergman_det_identity (X β V : Matrix (Fin 2) (Fin 2) ℂ)
    (hX : Xᴴ = X) (hβ : βᴴ = β)
    (hV : ((X + Complex.I • β) + Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * V = 1) :
    Matrix.det (1 - (InfoGeometry.Synthesis.CayleyFutureTubeBergmanBridge.cayleyW (X + Complex.I • β) V)ᴴ *
        InfoGeometry.Synthesis.CayleyFutureTubeBergmanBridge.cayleyW (X + Complex.I • β) V) =
      (16 : ℂ) * (Complex.normSq (Matrix.det V) : ℂ) * Matrix.det β :=
  InfoGeometry.Synthesis.CayleyBergmanSouriauLegendreBridge.cayley_bergman_det_identity X β V hX hβ hV

/-- Equilibrium difference `S_ν(Q) - Ψ_ν(β) = 2ν` at Legendre equilibrium `β = ν Q⁻¹`. -/
theorem legendre_logdet_equilibrium_matrix (ν dβ dQ : ℝ) (hν : 0 < ν)
    (β Q : Matrix (Fin 2) (Fin 2) ℂ) (hβ : β = (ν : ℂ) • Q⁻¹)
    (hβdet : Matrix.det β = (dβ : ℂ)) (hQdet : Matrix.det Q = (dQ : ℂ)) (hdQ : 0 < dQ) :
    (ν * Real.log dQ + 2 * ν * (1 - Real.log ν)) - (-(ν * Real.log dβ)) = 2 * ν :=
  souriau_legendre_equilibrium_matrix ν dβ dQ hν β Q hβ hβdet hQdet hdQ

/-- Hessian metric duality under the Legendre inversion `Q⁻¹ = ν⁻¹ β`. -/
theorem legendre_hessian_metric_duality {n : ℕ} (ν : ℝ) (hν : ν ≠ 0)
    (β β_inv δβ₁ δβ₂ : Matrix (Fin n) (Fin n) ℝ) (hR : β * β_inv = 1) :
    let Q_inv := ν⁻¹ • β
    let δQ₁ := (-ν) • (β_inv * δβ₁ * β_inv)
    let δQ₂ := (-ν) • (β_inv * δβ₂ * β_inv)
    ν * Matrix.trace (Q_inv * δQ₁ * Q_inv * δQ₂) =
      ν * Matrix.trace (β_inv * δβ₁ * β_inv * δβ₂) :=
  souriau_legendre_metric_duality ν hν β β_inv δβ₁ δβ₂ hR

/-- Mirror-descent linearization: Riccati vector field `Q̇ = Q - ν⁻¹ Q β₀ Q` maps to `β₀ - β`. -/
theorem riccati_to_linear_cone_flow {n : ℕ} (ν : ℝ) (hν : ν ≠ 0)
    (Q Q_inv β₀ : Matrix (Fin n) (Fin n) ℝ)
    (hL : Q_inv * Q = 1) (hR : Q * Q_inv = 1) :
    let β := ν • Q_inv
    let Qdot := Q - ν⁻¹ • (Q * β₀ * Q)
    (-ν) • (Q_inv * Qdot * Q_inv) = β₀ - β :=
  souriau_riccati_eq_linear_beta_flow ν hν Q Q_inv β₀ hL hR

/-- Conformal equivariance of the unit-ball defect under `SU(n, n)`. -/
theorem sunn_conformal_defect_equivariance {n : ℕ}
    (A B C D W R : Matrix (Fin n) (Fin n) ℂ)
    (h11 : Aᴴ * A - Cᴴ * C = 1) (h12 : Aᴴ * B - Cᴴ * D = 0)
    (h22 : Dᴴ * D - Bᴴ * B = 1) (hR : (C * W + D) * R = 1) :
    let W' := (A * W + B) * R
    (1 : Matrix (Fin n) (Fin n) ℂ) - W'ᴴ * W' =
      Rᴴ * ((1 : Matrix (Fin n) (Fin n) ℂ) - Wᴴ * W) * R :=
  su_nn_conformal_defect_equivariance A B C D W R h11 h12 h22 hR

/-- Unified `ε`-Cayley identity over any involutive `ℝ`-algebra (`ι² = ε • 1`). -/
theorem unified_eps_cayley_identity {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A] [StarModule ℝ A]
    (ι X β V : A) (ε : ℝ)
    (hι_sq : ι * ι = ε • (1 : A)) (hι_star : star ι = -ι)
    (hι_comm : ∀ a : A, ι * a = a * ι)
    (hX : star X = X) (hβ : star β = β) (hV : ((X + ι * β) + ι) * V = 1) :
    let Z := X + ι * β
    let W := (Z - ι) * V
    1 - star W * W = (-4 * ε) • (star V * β * V) :=
  unified_cayley_defect_identity ι X β V ε hι_sq hι_star hι_comm hX hβ hV

/-- Kähler (`ε = -1`) specialization of the unified Cayley identity. -/
theorem kahler_cayley_identity {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A] [StarModule ℝ A]
    (ι X β V : A) (hι_sq : ι * ι = (-1 : ℝ) • (1 : A)) (hι_star : star ι = -ι)
    (hι_comm : ∀ a : A, ι * a = a * ι)
    (hX : star X = X) (hβ : star β = β) (hV : ((X + ι * β) + ι) * V = 1) :
    let W := ((X + ι * β) - ι) * V
    1 - star W * W = (4 : ℝ) • (star V * β * V) :=
  unified_cayley_kahler_case ι X β V hι_sq hι_star hι_comm hX hβ hV

/-- Para-Kähler (`ε = +1`) specialization of the unified Cayley identity. -/
theorem parakahler_cayley_identity {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A] [StarModule ℝ A]
    (ι X β V : A) (hι_sq : ι * ι = (1 : ℝ) • (1 : A)) (hι_star : star ι = -ι)
    (hι_comm : ∀ a : A, ι * a = a * ι)
    (hX : star X = X) (hβ : star β = β) (hV : ((X + ι * β) + ι) * V = 1) :
    let W := ((X + ι * β) - ι) * V
    star W * W - 1 = (4 : ℝ) • (star V * β * V) :=
  unified_cayley_parakahler_case ι X β V hι_sq hι_star hι_comm hX hβ hV

/-- Split-complex Peirce null idempotent relations (`e₊, e₋`). -/
theorem split_complex_peirce_idempotents :
    SplitComplex.ePlus * SplitComplex.ePlus = SplitComplex.ePlus ∧
    SplitComplex.eMinus * SplitComplex.eMinus = SplitComplex.eMinus ∧
    SplitComplex.ePlus * SplitComplex.eMinus = 0 ∧
    SplitComplex.ePlus + SplitComplex.eMinus = 1 ∧
    SplitComplex.ePlus - SplitComplex.eMinus = SplitComplex.jUnit :=
  SplitComplex.peirce_idempotents

/-- Null-coordinate split `X + j β = (X + β) e₊ + (X - β) e₋`. -/
theorem split_complex_null_coordinates (X β : ℝ) :
    (⟨X, 0⟩ : SplitComplex) + SplitComplex.jUnit * ⟨β, 0⟩ =
      (X + β) • SplitComplex.ePlus + (X - β) • SplitComplex.eMinus :=
  SplitComplex.null_coordinate_split X β

/-- Graph of a symmetric Hessian is Lagrangian with respect to the flat para-symplectic form. -/
theorem legendre_graph_lagrangian {V : Type*} (H : V → V → ℝ)
    (hSymm : ∀ a b, H a b = H b a) (δβ₁ δβ₂ : V) :
    H δβ₂ δβ₁ - H δβ₁ δβ₂ = 0 :=
  InfoGeometry.Synthesis.UnifiedKahlerParaKahlerCayleyBridge.legendre_graph_lagrangian H hSymm δβ₁ δβ₂

/-- Pulling back the flat para-Kähler metric to the Legendre graph gives `-2 H`. -/
theorem legendre_graph_metric_pullback {V : Type*} (H : V → V → ℝ)
    (hSymm : ∀ a b, H a b = H b a) (δβ₁ δβ₂ : V) :
    (-(H δβ₁ δβ₂)) + (-(H δβ₂ δβ₁)) = -2 * H δβ₁ δβ₂ :=
  legendre_graph_metric_eq_neg_two_fisher H hSymm δβ₁ δβ₂

/-- Abstract scalar Legendre–Fenchel duality model. -/
abbrev LegendreModel := InfoGeometry.LogPotential.LegendreModel

/-- Primal Bregman divergence equals the Fenchel gap at the dual coordinate. -/
theorem primal_bregman_eq_fenchel_gap (M : LegendreModel) (θ θ₀ : ℝ)
    (hgrad : M.grad θ₀ = deriv M.L.ψ θ₀) :
    M.primalBregman θ θ₀ = M.fenchelGap θ (M.dualCoord θ₀) :=
  M.primalBregman_eq_fenchelGap_at_dualCoord_of_grad_eq_deriv θ θ₀ hgrad

/-- Nonnegativity of the Fenchel gap. -/
theorem fenchel_gap_nonneg (M : LegendreModel) (θ η : ℝ) :
    0 ≤ M.fenchelGap θ η :=
  M.fenchelGap_nonneg θ η

/-- Nonnegativity of the primal Bregman divergence at a differentiable basepoint. -/
theorem primal_bregman_nonneg (M : LegendreModel) (θ θ₀ : ℝ)
    (hgrad : M.grad θ₀ = deriv M.L.ψ θ₀) :
    0 ≤ M.primalBregman θ θ₀ :=
  M.primalBregman_nonneg_of_grad_eq_deriv θ θ₀ hgrad

/-- The inverse of a real symmetric positive-definite matrix is positive definite. -/
theorem inverse_hessian_pos_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : M.PosDef) : (M⁻¹).PosDef :=
  hM.inv

/-- **Trace–Logdet Positivity:**
For every real SPD matrix `C`, `Tr(C) - ln det(C) - d ≥ 0`. -/
theorem posdef_trace_log_ineq {d : ℕ} (C : Matrix (Fin d) (Fin d) ℝ)
    (hC : C.PosDef) :
    0 ≤ C.trace - Real.log C.det - d :=
  posDef_trace_logdet_nonneg C hC

/-- **Matrix Log-Det Bregman Divergence Nonnegativity:**
For `ν ≥ 0` and real SPD matrices `X, X₀`,
`D_{Ψ_ν}(X ‖ X₀) = ν (ln det X₀ - ln det X + Tr(X₀⁻¹ X) - d) ≥ 0`. -/
theorem matrix_logdet_bregman_nonneg {d : ℕ} (ν : ℝ) (hν : 0 ≤ ν)
    (X X₀ : Matrix (Fin d) (Fin d) ℝ) (hX : X.PosDef) (hX₀ : X₀.PosDef) :
    0 ≤ ν * (Real.log X₀.det - Real.log X.det + (X₀⁻¹ * X).trace - d) :=
  mul_nonneg hν (relative_covariance_trace_logdet_nonneg X X₀ hX hX₀)

/-- Explicit non-commutativity witness on `M₂(ℝ)`. -/
theorem mat2_real_noncomm :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A := by
  refine ⟨!![0, 1; 1, 0], !![1, 0; 0, -1], ?_⟩
  intro h
  have h01 := congr_fun (congr_fun h 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h01
  norm_num at h01

end Archetype2

/-!
## Archetype 3: Self-Concordant Barriers, Dikin Ellipsoids, & Hilbert–Birkhoff Cone Contractions
-/
namespace Archetype3

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator
open Filter
open InfoGeometry.Analysis.SelfConcordant
open InfoGeometry.Canonical.OperatorLogDetDikinGeometry
open InfoGeometry.Physics.HilbertApollonianProjectiveBridge
open InfoGeometry.Erlangen.BirkhoffHilbertConeMetric
open InfoGeometry.Synthesis.BirkhoffDikinLandauerCarnotBridge
open InfoGeometry.Algebraic.GoldstoneThoulessValatinDrazin

/-- Open cone of real symmetric positive-definite matrices. -/
abbrev SymmetricPosDefCone := InfoGeometry.Analysis.SelfConcordant.PosDefCone

/-- Log-determinant barrier `-log det(A)`. -/
noncomputable abbrev logdet_barrier {n : ℕ} := @InfoGeometry.Analysis.SelfConcordant.phi n

/-- Directional gradient `-Tr(A⁻¹ H)` of the log-determinant barrier. -/
noncomputable abbrev logdet_grad {n : ℕ} := @InfoGeometry.Analysis.SelfConcordant.gradPhi n

/-- Hessian bilinear form `Tr(A⁻¹ H A⁻¹ K)` of the log-determinant barrier. -/
noncomputable abbrev logdet_hessian {n : ℕ} := @InfoGeometry.Analysis.SelfConcordant.hessianPhi n

/-- Hessian quadratic form `Tr((A⁻¹ H)²)`. -/
noncomputable abbrev logdet_hessian_quad {n : ℕ} := @InfoGeometry.Analysis.SelfConcordant.hessianQuad n

/-- Third directional derivative `-2 Tr((A⁻¹ H)³)`. -/
noncomputable abbrev logdet_third_deriv {n : ℕ} := @InfoGeometry.Analysis.SelfConcordant.thirdDerivPhi n

/-- Symmetry of the log-determinant Hessian bilinear form. -/
theorem logdet_hessian_symm {n : ℕ} (A_inv H K : Matrix (Fin n) (Fin n) ℝ) :
    logdet_hessian A_inv H K = logdet_hessian A_inv K H :=
  hessianPhi_symm A_inv H K

/-- Strict positivity of `Tr(B²)` on nonzero symmetric matrices. -/
theorem hessian_pos_def_on_symm {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (hB : B.IsSymm) (hB_ne : B ≠ 0) :
    0 < Matrix.trace (B * B) :=
  trace_sq_pos B hB hB_ne

/-- Nesterov–Nemirovski 3rd-order self-concordance inequality in spectral coordinates. -/
theorem logdet_self_concordant_ineq {n : ℕ} (ev : Fin n → ℝ) :
    |-2 * ∑ i : Fin n, (ev i) ^ 3| ≤ 2 * (∑ i : Fin n, (ev i) ^ 2) ^ (3 / 2 : ℝ) :=
  nesterov_nemirovski_barrier_inequality ev

/-- Damped Newton step factor `λ / (1 + λ) < 1` for `0 ≤ λ`. -/
theorem damped_step_lt_one {lam : ℝ} (hlam : 0 ≤ lam) :
    dikinDampedStep lam < 1 :=
  dikin_damped_step_lt_one hlam

/-- Nonnegativity of Nesterov's auxiliary function `ω(λ) = λ - log(1 + λ)`. -/
theorem nesterov_aux_nonneg {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ nesterovOmega t :=
  nesterovOmega_nonneg ht

/-- Interval double-barrier self-concordance inequality on `(0, 1)`. -/
theorem interval_double_barrier_self_concordant {r : ℝ} (h0 : 0 < r) (h1 : r < 1) :
    (paraKahlerBarrierThird r) ^ 2 ≤ 4 * (paraKahlerBarrierHess r) ^ 3 :=
  paraKahler_barrier_self_concordant_sq h0 h1

/-- Native Fréchet 3rd-derivative self-concordance on complex Hermitian SPD matrices. -/
theorem native_logdet_self_concordance {n : Type*} [Fintype n] [DecidableEq n]
    {P H : Matrix n n ℂ}
    (hP : IsStrictlyPositive P)
    (hH : IsSelfAdjoint H) :
    |deriv (deriv (deriv (fun t : ℝ => InfoGeometry.Analysis.ComplexMatrixLogDetCalculus.negLogDet (P + t • H)))) 0| ≤
      2 * (InfoGeometry.Geometry.LegendreDifferential.hessianMap
        InfoGeometry.Analysis.ComplexMatrixLogDetCalculus.negLogDet P H H) ^ (3 / 2 : ℝ) :=
  native_logDet_selfConcordance hP hH

/-- Native gradient bound `|∇F(P)[H]| ≤ √n √(∇²F(P)[H, H])`. -/
theorem native_logdet_gradient_bound {n : Type*} [Fintype n] [DecidableEq n]
    {P H : Matrix n n ℂ}
    (hP : IsStrictlyPositive P)
    (hH : IsSelfAdjoint H) :
    |fderiv ℝ InfoGeometry.Analysis.ComplexMatrixLogDetCalculus.negLogDet P H| ≤
      Real.sqrt (Fintype.card n : ℝ) *
        Real.sqrt (InfoGeometry.Geometry.LegendreDifferential.hessianMap
          InfoGeometry.Analysis.ComplexMatrixLogDetCalculus.negLogDet P H H) :=
  native_logDet_gradient_bound hP hH

/-- Dikin ellipsoid cone containment and two-sided Löwner order bounds. -/
theorem dikin_ellipsoid_cone_containment {n : Type*} [Fintype n] [DecidableEq n]
    {P H : Matrix n n ℂ}
    (hP : IsStrictlyPositive P)
    (hH : IsSelfAdjoint H)
    (hsmall : InfoGeometry.Geometry.LegendreDifferential.hessianMap
      InfoGeometry.Analysis.ComplexMatrixLogDetCalculus.negLogDet P H H < 1) :
    IsStrictlyPositive (P + H) ∧
    (1 - Real.sqrt (InfoGeometry.Geometry.LegendreDifferential.hessianMap
      InfoGeometry.Analysis.ComplexMatrixLogDetCalculus.negLogDet P H H)) • P ≤ P + H :=
  ⟨native_logDet_dikin_containment hP hH hsmall, (native_logDet_dikin_order_bounds hP hH).1⟩

/-- Symplectic index-2 operator alias. -/
abbrev SymplecticIndex2Operator := SymplecticIndex2Drazin

/-- Dikin ellipsoid associated with an index-2 symplectic operator. -/
def bilinear_dikin_ellipsoid {V : Type*} [AddCommGroup V] [Module ℝ V]
    (S : SymplecticIndex2Operator ℝ V) (x₀ : V) (r : ℝ) : Set V :=
  SymplecticIndex2Drazin.dikinEllipsoid S x₀ r

/-- The Dikin ellipsoid is flat along kernel directions of `S.M`. -/
theorem dikin_flat_along_kernel {V : Type*} [AddCommGroup V] [Module ℝ V]
    (S : SymplecticIndex2Operator ℝ V) (x₀ x q : V) (c r : ℝ) (hq : S.M q = 0) :
    x ∈ bilinear_dikin_ellipsoid S x₀ r ↔ x + c • q ∈ bilinear_dikin_ellipsoid S x₀ r := by
  constructor
  · exact (SymplecticIndex2Drazin.dikin_flat_along_radical S x₀ x q c r hq).2
  · intro hx
    have hback := (SymplecticIndex2Drazin.dikin_flat_along_radical S x₀ (x + c • q) q (-c) r hq).2 hx
    change x + c • q + (-c) • q ∈ bilinear_dikin_ellipsoid S x₀ r at hback
    rwa [neg_smul, add_neg_cancel_right] at hback

/-- 2D Hilbert projective distance on positive pairs. -/
noncomputable abbrev hilbert_dist_2d := InfoGeometry.Physics.HilbertApollonianProjectiveBridge.hilbertDist

/-- Nonnegativity of 2D Hilbert projective distance on strictly positive pairs. -/
theorem hilbert_dist_2d_nonneg {x y : ℝ × ℝ}
    (hx₁ : 0 < x.1) (hx₂ : 0 < x.2) (hy₁ : 0 < y.1) (hy₂ : 0 < y.2) :
    0 ≤ hilbert_dist_2d x y :=
  hilbertDist_nonneg_of_pos hx₁ hx₂ hy₁ hy₂

/-- Ray scale invariance of 2D Hilbert projective distance. -/
theorem hilbert_dist_2d_scale_invariant (x y : ℝ × ℝ) (c₁ c₂ : ℝ)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    hilbert_dist_2d (c₁ * x.1, c₁ * x.2) (c₂ * y.1, c₂ * y.2) = hilbert_dist_2d x y :=
  hilbert_scale_invariant x y c₁ c₂ hc₁ hc₂

/-- Apollonian cross-ratio metric on the open unit interval. -/
noncomputable abbrev apollonian_metric := InfoGeometry.Physics.HilbertApollonianProjectiveBridge.apollonianMetric

/-- Identification of 2D Hilbert projective distance on `(p, 1 - p)` with the Apollonian metric. -/
theorem hilbert_eq_apollonian {p q : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hq₀ : 0 < q) (hq₁ : q < 1) (hpq : q ≤ p) :
    hilbert_dist_2d (p, 1 - p) (q, 1 - q) = apollonian_metric p q :=
  hilbert_dist_eq_apollonian_of_ge hp₀ hp₁ hq₀ hq₁ hpq

/-- Birkhoff–Hilbert projective metric on a proper cone `(1/2) log (M / m)`. -/
noncomputable abbrev hilbert_projective_metric {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  @InfoGeometry.Erlangen.BirkhoffHilbertConeMetric.birkhoffHilbertMetric E _ _

/-- Birkhoff contraction theorem for positive linear maps sending `C₁ \ {0}` into `interior C₂`. -/
theorem birkhoff_contraction
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (C₁ : ProperCone ℝ E₁) (C₂ : ProperCone ℝ E₂)
    (hC₁ : C₁.toPointedCone.toConvexCone.Salient)
    (hC₂ : C₂.toPointedCone.toConvexCone.Salient)
    [Nontrivial E₁] [Nontrivial E₂]
    (T : E₁ →ₗ[ℝ] E₂)
    (hT_int : ∀ w : E₁, w ∈ C₁ → w ≠ 0 → T w ∈ interior (C₂ : Set E₂))
    {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hdiam : ∀ u v : E₁, u ∈ C₁ → u ≠ 0 → v ∈ C₁ → v ≠ 0 →
      hilbert_projective_metric C₂ (T u) (T v) ≤ Δ)
    {x y : E₁} (hx : x ∈ interior (C₁ : Set E₁)) (hy : y ∈ interior (C₁ : Set E₁)) :
    hilbert_projective_metric C₂ (T x) (T y) ≤
      Real.tanh (Δ / 2) * hilbert_projective_metric C₁ x y :=
  birkhoff_contraction_theorem C₁ C₂ hC₁ hC₂ T hT_int hΔ hdiam hx hy

/-- Iterated Birkhoff cone contraction `d_H(T^k x, T^k y) ≤ (tanh (Δ / 2))^k d_H(x, y)`. -/
theorem birkhoff_iterated_contraction
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : ProperCone ℝ E)
    (hC : C.toPointedCone.toConvexCone.Salient)
    [Nontrivial E]
    (T : E →ₗ[ℝ] E)
    (hT_int : ∀ w : E, w ∈ C → w ≠ 0 → T w ∈ interior (C : Set E))
    {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hdiam : ∀ u v : E, u ∈ C → u ≠ 0 → v ∈ C → v ≠ 0 →
      hilbert_projective_metric C (T u) (T v) ≤ Δ)
    {x y : E} (hx : x ∈ interior (C : Set E)) (hy : y ∈ interior (C : Set E)) :
    ∀ k : ℕ,
      hilbert_projective_metric C ((T ^ k) x) ((T ^ k) y) ≤
        (Real.tanh (Δ / 2)) ^ k * hilbert_projective_metric C x y :=
  InfoGeometry.Synthesis.BirkhoffDikinLandauerCarnotBridge.birkhoff_iterated_contraction
    C hC T hT_int hΔ hdiam hx hy

/-- **Denjoy–Wolff Boundary / Ray Convergence:**
For any projective contraction bound `Δ ≥ 0`, `Real.tanh (Δ / 2) < 1`, so
`d_H(T^k x, T^k y) → 0` as `k → ∞`. -/
theorem birkhoff_contraction_tendsto_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : ProperCone ℝ E)
    (hC : C.toPointedCone.toConvexCone.Salient)
    [Nontrivial E]
    (T : E →ₗ[ℝ] E)
    (hT_int : ∀ w : E, w ∈ C → w ≠ 0 → T w ∈ interior (C : Set E))
    {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hdiam : ∀ u v : E, u ∈ C → u ≠ 0 → v ∈ C → v ≠ 0 →
      hilbert_projective_metric C (T u) (T v) ≤ Δ)
    {x y : E} (hx : x ∈ interior (C : Set E)) (hy : y ∈ interior (C : Set E)) :
    Tendsto (fun k : ℕ => hilbert_projective_metric C ((T ^ k) x) ((T ^ k) y))
      atTop (nhds 0) := by
  have htanh_nonneg : 0 ≤ Real.tanh (Δ / 2) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.mpr (by positivity)) (Real.cosh_pos (Δ / 2)).le
  have htanh_lt_one : Real.tanh (Δ / 2) < 1 := by
    rw [Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos (Δ / 2))]
    rw [Real.sinh_eq, Real.cosh_eq]
    have hexp_pos : 0 < Real.exp (-(Δ / 2)) := Real.exp_pos _
    linarith
  have hpow : Tendsto (fun k : ℕ => (Real.tanh (Δ / 2)) ^ k) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one htanh_nonneg htanh_lt_one
  have hmul : Tendsto (fun k : ℕ => (Real.tanh (Δ / 2)) ^ k * hilbert_projective_metric C x y)
      atTop (nhds 0) := by
    simpa [zero_mul] using hpow.mul_const (hilbert_projective_metric C x y)
  have hstep_int : ∀ z : E, z ∈ interior (C : Set E) → ∀ k : ℕ, (T ^ k) z ∈ interior (C : Set E) := by
    intro z hz k
    induction k with
    | zero => simpa using hz
    | succ k ihk =>
      have hkC : (T ^ k) z ∈ C := interior_subset ihk
      have hk_ne : (T ^ k) z ≠ 0 := by
        intro hzero
        rw [hzero] at ihk
        obtain ⟨U, hU_sub, hU_open, h0U⟩ := mem_interior.mp ihk
        obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hU_open 0 h0U
        obtain ⟨v, hv⟩ := exists_ne (0 : E)
        have hpos_v : 0 < r / (2 * ‖v‖) := div_pos hr (mul_pos two_pos (norm_pos_iff.mpr hv))
        have hvC : v ∈ C := by
          have hmem : (r / (2 * ‖v‖)) • v ∈ C := by
            apply hU_sub
            apply hrU
            rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hpos_v.le,
              div_mul_eq_mul_div, div_lt_iff₀ (mul_pos two_pos (norm_pos_iff.mpr hv))]
            nlinarith [norm_pos_iff.mpr hv]
          have hsmul := C.smul_mem hmem (inv_pos.mpr hpos_v).le
          rwa [smul_smul, inv_mul_cancel₀ hpos_v.ne', one_smul] at hsmul
        have hnegvC : -v ∈ C := by
          have hmem : (r / (2 * ‖v‖)) • (-v) ∈ C := by
            apply hU_sub
            apply hrU
            rw [mem_ball_zero_iff, norm_smul, norm_neg, Real.norm_of_nonneg hpos_v.le,
              div_mul_eq_mul_div, div_lt_iff₀ (mul_pos two_pos (norm_pos_iff.mpr hv))]
            nlinarith [norm_pos_iff.mpr hv]
          have hsmul := C.smul_mem hmem (inv_pos.mpr hpos_v).le
          rwa [smul_smul, inv_mul_cancel₀ hpos_v.ne', one_smul] at hsmul
        exact hC v hvC hv hnegvC
      simpa [pow_succ'] using hT_int ((T ^ k) z) hkC hk_ne
  refine squeeze_zero (fun k => ?_) (fun k => ?_) hmul
  · exact birkhoffHilbertMetric_nonneg C hC (hstep_int x hx k) (hstep_int y hy k)
  · exact InfoGeometry.Synthesis.BirkhoffDikinLandauerCarnotBridge.birkhoff_iterated_contraction
      C hC T hT_int hΔ hdiam hx hy k

/-- Affine invariance of the Dikin ellipsoid under linear equivalences. -/
theorem dikin_ellipsoid_affine_invariant {V W : Type*}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (T : V ≃ₗ[ℝ] W) (H : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (x y : V) :
    inDikinEllipsoid (pushHessian T H) (T x) (T y) ↔ inDikinEllipsoid H x y :=
  InfoGeometry.Synthesis.BirkhoffDikinLandauerCarnotBridge.inDikinEllipsoid_affine_invariant T H x y

/-- **Dyadic Partition Function Duality:**
Evaluating the exponential partition sum at inverse scale `β = ln 2` gives the exact
dyadic Kraft–McMillan sum `∑_{x ∈ S} e^{-(ln 2) ℓ(x)} = ∑_{x ∈ S} 2^{-ℓ(x)}`. -/
theorem dyadic_partition_duality {α : Type*} (S : Finset α) (ℓ : α → ℕ) :
    (∑ x ∈ S, Real.exp (-(Real.log 2) * (ℓ x : ℝ))) =
      ∑ x ∈ S, (2 : ℝ) ^ (-(ℓ x : ℤ)) := by
  refine Finset.sum_congr rfl fun x _ => ?_
  have h2 : (0 : ℝ) < 2 := by norm_num
  rw [show -(Real.log 2) * (ℓ x : ℝ) = Real.log 2 * (-(ℓ x : ℤ) : ℝ) by
    push_cast; ring]
  rw [← Real.rpow_def_of_pos h2]
  exact Real.rpow_intCast (2 : ℝ) (-(ℓ x : ℤ))

/-- **Binary Minimum Work Lower Bound:**
For `T > 0` and `ΔS ≥ 1`, `T ln 2 ≤ T (ln 2) ΔS`. -/
theorem binary_min_work_lower_bound (T ΔS : ℝ) (hT : 0 < T) (hΔS : 1 ≤ ΔS) :
    T * Real.log 2 ≤ T * Real.log 2 * ΔS := by
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  exact le_mul_of_one_le_right (mul_nonneg hT.le hlog2) hΔS

/-- **Positive Efficiency of Two-Scale Information Cycles:**
For `0 < T_low < T_high` and `ΔS > 0`, the ratio `1 - T_low / T_high` and the extracted
cycle excess `(1 - T_low / T_high) * (T_high * ln 2 * ΔS)` are strictly positive. -/
theorem information_cycle_efficiency_pos (T_low T_high ΔS : ℝ)
    (hlow : 0 < T_low) (hord : T_low < T_high) (hΔS : 0 < ΔS) :
    0 < 1 - T_low / T_high ∧
    0 < (1 - T_low / T_high) * (T_high * Real.log 2 * ΔS) := by
  have hhigh : 0 < T_high := hlow.trans hord
  have heff : 0 < 1 - T_low / T_high := by
    rw [sub_pos, div_lt_one hhigh]
    exact hord
  have hlog2 : 0 < Real.log 2 := by
    rw [Real.log_pos_iff (by norm_num)]
    norm_num
  have hQ : 0 < T_high * Real.log 2 * ΔS := mul_pos (mul_pos hhigh hlog2) hΔS
  exact ⟨heff, mul_pos heff hQ⟩

end Archetype3

/-!
## Archetype 4: Singular Symmetric Response, Index-2 Drazin Splitting, & Symplectic Jordan Chains
-/
namespace Archetype4

open scoped Matrix
open InfoGeometry.Algebraic.ThoulessValatinStaticSoftMode
open InfoGeometry.Canonical.Drazin
open InfoGeometry.Algebraic.GoldstoneThoulessValatinDrazin
open InfoGeometry.PartitionBridge
open InfoGeometry.Algebraic.DrazinSchurSylvester

/-- Source-contracted linear response pairing `b ⬝ᵥ x`. -/
abbrev paired_response {n : Type*} [Fintype n] := @responseValue n _

/-- Linear residual `b - S *ᵥ x`. -/
abbrev linear_residual {n : Type*} [Fintype n] := @residual n _

/-- Consistent right-hand side is orthogonal to the kernel of a symmetric matrix. -/
theorem consistent_rhs_perp_kernel {n : Type*} [Fintype n] {S : Matrix n n ℝ}
    (hS : S.IsSymm) {b x z : n → ℝ} (hx : S *ᵥ x = b) (hz : S *ᵥ z = 0) :
    b ⬝ᵥ z = 0 :=
  source_orthogonal_kernel hS hx hz

/-- Adding a kernel vector leaves the contracted response invariant. -/
theorem response_kernel_gauge_invariant {n : Type*} [Fintype n] {S : Matrix n n ℝ}
    (hS : S.IsSymm) {b x z : n → ℝ} (hx : S *ᵥ x = b) (hz : S *ᵥ z = 0) :
    paired_response b (x + z) = paired_response b x :=
  response_gauge_invariant hS hx hz

/-- Uniqueness of the contracted scalar response across all exact solutions. -/
theorem response_solution_unique {n : Type*} [Fintype n] {S : Matrix n n ℝ}
    (hS : S.IsSymm) {b x y : n → ℝ} (hx : S *ᵥ x = b) (hy : S *ᵥ y = b) :
    paired_response b x = paired_response b y :=
  response_unique hS hx hy

/-- Symmetry / reciprocity of the source-contracted response pairing. -/
theorem symmetric_response_reciprocity {n : Type*} [Fintype n] {S : Matrix n n ℝ}
    (hS : S.IsSymm) {b c x y : n → ℝ} (hx : S *ᵥ x = b) (hy : S *ᵥ y = c) :
    paired_response b y = paired_response c x :=
  response_reciprocity hS hx hy

/-- Symmetry of the response matrix formed by families of consistent solutions. -/
theorem response_tensor_is_symm {n ι : Type*} [Fintype n] {S : Matrix n n ℝ}
    (hS : S.IsSymm) {b x : ι → n → ℝ} (hx : ∀ i, S *ᵥ x i = b i) :
    (responseTensor b x).IsSymm :=
  responseTensor_isSymm hS hx

/-- Any active inverse `S G = P` solves `S (G b) = b` for compatible `P b = b`. -/
theorem projected_inverse_solution {n : Type*} [Fintype n]
    {S G P : Matrix n n ℝ} {b : n → ℝ} (hSG : S * G = P) (hb : P *ᵥ b = b) :
    S *ᵥ (G *ᵥ b) = b :=
  projected_solution hSG hb

/-- Projected inverse solutions match the unique scalar response. -/
theorem projected_response_unique {n : Type*} [Fintype n] {S G P : Matrix n n ℝ}
    (hS : S.IsSymm) {b x : n → ℝ} (hSG : S * G = P) (hb : P *ᵥ b = b)
    (hx : S *ᵥ x = b) :
    paired_response b (G *ᵥ b) = paired_response b x :=
  InfoGeometry.Algebraic.ThoulessValatinStaticSoftMode.projected_response_unique hS hSG hb hx

/-- Exact a posteriori response error identity `b ⬝ᵥ x - b ⬝ᵥ y = x ⬝ᵥ (b - S *ᵥ y)`. -/
theorem posteriori_response_error_identity {n : Type*} [Fintype n] {S : Matrix n n ℝ}
    (hS : S.IsSymm) {b x y : n → ℝ} (hx : S *ᵥ x = b) :
    paired_response b x - paired_response b y = x ⬝ᵥ linear_residual S b y :=
  response_error_identity hS hx

/-- Positive semidefinite matrices yield nonnegative static responses. -/
theorem psd_response_nonneg {n : Type*} [Fintype n] {S : Matrix n n ℝ}
    (hS : S.PosSemidef) {b x : n → ℝ} (hx : S *ᵥ x = b) :
    0 ≤ paired_response b x :=
  response_nonnegative hS hx

/-- Completion of the square for the sourced quadratic energy functional. -/
theorem quadratic_energy_completion {n : Type*} [Fintype n] {S : Matrix n n ℝ}
    (hS : S.IsSymm) {b x : n → ℝ} (hx : S *ᵥ x = b) (ω : ℝ) (v : n → ℝ) :
    quadraticEnergy S b ω v + (ω ^ 2 / 2) * paired_response b x =
      (1 / 2 : ℝ) * ((v - ω • x) ⬝ᵥ (S *ᵥ (v - ω • x))) :=
  quadraticEnergy_completion hS hx ω v

/-- Lower bound for the sourced PSD quadratic energy functional. -/
theorem quadratic_energy_lower_bound {n : Type*} [Fintype n] {S : Matrix n n ℝ}
    (hS : S.IsSymm) (hSpsd : S.PosSemidef) {b x : n → ℝ} (hx : S *ᵥ x = b)
    (ω : ℝ) (v : n → ℝ) :
    -((ω ^ 2 / 2) * paired_response b x) ≤ quadraticEnergy S b ω v :=
  quadraticEnergy_lower_bound hS hSpsd hx ω v

/-- Global minimality of the scaled static solution `ω • x`. -/
theorem quadratic_energy_minimal {n : Type*} [Fintype n] {S : Matrix n n ℝ}
    (hS : S.IsSymm) (hSpsd : S.PosSemidef) {b x : n → ℝ} (hx : S *ᵥ x = b)
    (ω : ℝ) (v : n → ℝ) :
    quadraticEnergy S b ω (ω • x) ≤ quadraticEnergy S b ω v :=
  quadraticEnergy_minimal hS hSpsd hx ω v

/-- Canonical Drazin inverse predicate. -/
abbrev IsDrazinInverse := @InfoGeometry.Canonical.Drazin.IsDrazinInverse

/-- Index-2 Drazin endomorphism package. -/
abbrev Index2Drazin := InfoGeometry.Algebraic.GoldstoneThoulessValatinDrazin.Index2Drazin

/-- Symplectic index-2 Drazin operator package. -/
abbrev SymplecticIndex2Operator := SymplecticIndex2Drazin

/-- Static-to-Jordan chain bridge for `M = J * H` (`J² = -1, Jᵀ = -J`). -/
theorem static_response_to_jordan_chain {n : Type*} [Fintype n] [DecidableEq n]
    (D : SymplecticIndex2Operator ℝ (n → ℝ))
    (J H : Matrix n n ℝ) (v z : n → ℝ)
    (hv : v ≠ 0) (hJ : J * J = -1) (hJt : J.transpose = -J)
    (hSv : H *ᵥ v = 0) (hSz : H *ᵥ z = -(J *ᵥ v))
    (hM : D.M = Matrix.mulVecLin (J * H))
    (hω : ∀ x y, D.ω x y = dotProduct x (J *ᵥ y)) :
    D.M v = 0 ∧ D.M z = v ∧ D.M z ≠ 0 ∧
      D.Qrad v = v ∧ D.Pcore v = 0 ∧
      D.Qrad z = z ∧ D.Pcore z = 0 ∧ D.Nrad z = v ∧
      paired_response (-(J *ᵥ v)) z = D.ω v z :=
  static_solution_to_drazin_chain D J H v z hv hJ hJt hSv hSz hM hω

/-- Core projector `P_core = M ∘ M^D`. -/
def core_projector {𝕜 : Type*} [CommRing 𝕜] {V : Type*} [AddCommGroup V] [Module 𝕜 V]
    (D : Index2Drazin 𝕜 V) : V →ₗ[𝕜] V :=
  D.Pcore

/-- Radical projector `Q_rad = I - P_core`. -/
def radical_projector {𝕜 : Type*} [CommRing 𝕜] {V : Type*} [AddCommGroup V] [Module 𝕜 V]
    (D : Index2Drazin 𝕜 V) : V →ₗ[𝕜] V :=
  D.Qrad

/-- Exact index-2 nilpotency of the radical operator `N_rad = M ∘ Q_rad`. -/
theorem radical_sq_zero {𝕜 : Type*} [CommRing 𝕜] {V : Type*} [AddCommGroup V] [Module 𝕜 V]
    (D : Index2Drazin 𝕜 V) : D.Nrad.comp D.Nrad = 0 :=
  D.Nrad_sq_eq_zero

/-- Symplectic orthogonality between the core and radical subspaces. -/
theorem symplectic_core_radical_orthogonal {𝕜 : Type*} [CommRing 𝕜] {V : Type*}
    [AddCommGroup V] [Module 𝕜 V] (S : SymplecticIndex2Operator 𝕜 V) (x y : V) :
    S.ω (S.Pcore x) (S.Qrad y) = 0 :=
  S.ω_Pcore_Qrad x y

/-- Parabolic unipotent 1-parameter group `Φ(t) = I + t • N` for `N² = 0`. -/
def parabolic_unipotent_flow {𝕜 : Type*} [CommRing 𝕜] {V : Type*} [AddCommGroup V] [Module 𝕜 V]
    (N : Module.End 𝕜 V) (t : 𝕜) : Module.End 𝕜 V :=
  squareZeroLinearFlow N t

/-- Abstract commuting core-radical partition. -/
abbrev CoreRadicalPartition := InfoGeometry.PartitionBridge.CoreRadicalPartition

/-- Moore–Penrose projection `J J⁺` is Hermitian and idempotent, yet fails to commute
with a non-normal `2 × 2` Jordan block `J` (`μ ≠ 0`). -/
theorem moore_penrose_jordan2_obstruction (μ : ℝ) (hμ : μ ≠ 0) :
    let J := jordan2 μ
    let P_mp := jordan2 μ * jordan2MP μ
    P_mp * P_mp = P_mp ∧ P_mpᴴ = P_mp ∧ J * P_mp ≠ P_mp * J :=
  moorePenrose_partition_failure μ hμ

/-- Any nonzero radical vector `q` (`Q_rad q = q`) is annihilated by `M^D`. -/
theorem drazin_inv_annihilates_nonzero_radical {V : Type*} [AddCommGroup V] [Module ℝ V]
    (D : Index2Drazin ℝ V) {q : V} (hq : D.Qrad q = q) (hq_ne : q ≠ 0) :
    D.M (D.MD q) ≠ q :=
  drazin_MD_fails_on_nonzero_radical D hq hq_ne

/-- Block Schur–Sylvester realization of an index-2 Drazin inverse from `A X - X C = B`
with invertible `A` and `C² = 0`. -/
theorem block_schur_sylvester_drazin {R m n : Type*} [Ring R]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m m R) (B : Matrix m n R) (C : Matrix n n R)
    (X : Matrix m n R) (Ainv : Matrix m m R)
    (hSyl : A * X - X * C = B) (hAinv : Ainv * A = 1) (hAAinv : A * Ainv = 1)
    (hC2 : C * C = 0) :
    IsDrazinInverse (transition A B C) (drazinBlock Ainv X) 2 :=
  drazinBlock_isDrazinInverse A B C X Ainv hSyl hAinv hAAinv hC2

/-- **Fitting Direct-Sum Splitting for `Index2Drazin`:**
`V = range (M²) ⊕ ker (M²)`. -/
theorem index2_fitting_isCompl {𝕜 : Type*} [CommRing 𝕜] {V : Type*}
    [AddCommGroup V] [Module 𝕜 V] (D : Index2Drazin 𝕜 V) :
    IsCompl (LinearMap.range (D.M ^ 2)) (LinearMap.ker (D.M ^ 2)) := by
  simpa only [pow_two, Module.End.mul_eq_comp] using D.isCompl_range_M_sq_ker_M_sq

/-- **Core Range Identification:**
`range P_core = range (M²)`. -/
theorem index2_core_range_eq_sq {𝕜 : Type*} [CommRing 𝕜] {V : Type*}
    [AddCommGroup V] [Module 𝕜 V] (D : Index2Drazin 𝕜 V) :
    LinearMap.range D.Pcore = LinearMap.range (D.M ^ 2) := by
  simpa only [pow_two, Module.End.mul_eq_comp] using D.range_M_sq_eq_range_Pcore.symm

/-- **Radical Range Identification:**
`range Q_rad = ker (M²)`. -/
theorem index2_radical_range_eq_ker_sq {𝕜 : Type*} [CommRing 𝕜] {V : Type*}
    [AddCommGroup V] [Module 𝕜 V] (D : Index2Drazin 𝕜 V) :
    LinearMap.range D.Qrad = LinearMap.ker (D.M ^ 2) := by
  simpa only [pow_two, Module.End.mul_eq_comp] using D.ker_M_sq_eq_range_Qrad.symm

end Archetype4

/-!
## Archetype 5: Noncommutative Sp₂(A) Cocycle Actions & Harmonic / Double-Bracket Algebra
-/
namespace Archetype5

open scoped Matrix
open InfoGeometry.Algebraic.OperatorModularForms
open InfoGeometry.QuantumGeometry.HacklBianchiKahlerGaussianBridge
open InfoGeometry.Algebraic.FiniteAbelianFourier

/-- Two-sided noncommutative symplectic group `Sp₂(A)` over a `StarRing A`. -/
abbrev NoncommSp2 := InfoGeometry.Algebraic.OperatorModularForms.Sp2

/-- Noncommutative 1-cocycle law `j(g₁ g₂, Z) = j(g₁, g₂ • Z) * j(g₂, Z)`. -/
theorem sp2_automorphy_cocycle_mul {A : Type*} [Ring A] [StarRing A]
    (g₁ g₂ : NoncommSp2 A) (Z : A) (u₂ u₁ : Aˣ)
    (hu₂ : Sp2.j g₂ Z = u₂) (hu₁ : Sp2.j g₁ (Sp2.mobius g₂ Z u₂) = u₁) :
    Sp2.j (g₁ * g₂) Z = (u₁ * u₂ : Aˣ) :=
  Sp2.automorphyCocycle_mul g₁ g₂ Z u₂ u₁ hu₂ hu₁

/-- Associativity of the noncommutative Möbius action of `Sp₂(A)`. -/
theorem sp2_mobius_mul {A : Type*} [Ring A] [StarRing A]
    (g₁ g₂ : NoncommSp2 A) (Z : A) (u₂ u₁ : Aˣ) (hu₂ : Sp2.j g₂ Z = u₂) :
    Sp2.mobius g₁ (Sp2.mobius g₂ Z u₂) u₁ = Sp2.mobius (g₁ * g₂) Z (u₁ * u₂) :=
  Sp2.mobius_mul g₁ g₂ Z u₂ u₁ hu₂

/-- Polarized difference law under `Sp₂(A)` fractional-linear action. -/
theorem sp2_polarized_diff_mobius {A : Type*} [Ring A] [StarRing A]
    (g : NoncommSp2 A) (Z₁ Z₂ : A) (u₁ u₂ : Aˣ)
    (hu₁ : Sp2.j g Z₁ = u₁) (hu₂ : Sp2.j g Z₂ = u₂) :
    Sp2.mobius g Z₁ u₁ - star (Sp2.mobius g Z₂ u₂) =
      star (↑u₂⁻¹ : A) * (Z₁ - star Z₂) * (↑u₁⁻¹ : A) :=
  Sp2.polarized_diff_mobius_eq g Z₁ Z₂ u₁ u₂ hu₁ hu₂

/-- Automorphy transformation of the polarized operator kernel `(Z₁ - Z₂*) / (2i)`. -/
theorem sp2_kernel_mobius {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    (g : NoncommSp2 A) (Z₁ Z₂ : A) (u₁ u₂ : Aˣ)
    (hu₁ : Sp2.j g Z₁ = u₁) (hu₂ : Sp2.j g Z₂ = u₂) :
    opKernel (Sp2.mobius g Z₁ u₁) (Sp2.mobius g Z₂ u₂) =
      star (↑u₂⁻¹ : A) * opKernel Z₁ Z₂ * (↑u₁⁻¹ : A) :=
  opKernel_mobius_eq g Z₁ Z₂ u₁ u₂ hu₁ hu₂

/-- Finite Weil `S² = P` involution law on `G → ℂ`. -/
theorem weil_S_sq {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [Nonempty G]
    (ι : G ≃+ AddChar G ℂ) (hSymm : ∀ x y : G, ι x y = ι y x) (f : G → ℂ) (x : G) :
    weilS ι (weilS ι f) x = weilP f x :=
  weilS_sq ι hSymm f x

/-- Finite projective `SL(2, ℤ)` braiding `(S T_q)³ = γ(q) P` on `G → ℂ`. -/
theorem weil_ST_cubed {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [Nonempty G]
    (ι : G ≃+ AddChar G ℂ) (hSymm : ∀ x y : G, ι x y = ι y x)
    (q : G → ℂ) (hqUnim : ∀ x : G, star (q x) * q x = 1)
    (hqEven : ∀ x : G, q (-x) = q x)
    (hqQuad : ∀ x y : G, q (x + y) = q x * q y * ι x y)
    (f : G → ℂ) (x : G) :
    weilS ι (weilT q (weilS ι (weilT q (weilS ι (weilT q f))))) x =
      weilGaussSum q * weilP f x :=
  weilST_cubed ι hSymm q hqUnim hqEven hqQuad f x

/-- Brockett double-commutator trace identity `Tr(H [R, [R, H]]) = -Tr([R, H]²)`. -/
theorem brockett_double_bracket_trace {n : ℕ} {F : Type*} [Field F]
    (H R : Matrix (Fin n) (Fin n) F) :
    Matrix.trace (H * (R * (R * H - H * R) - (R * H - H * R) * R)) =
      -(Matrix.trace ((R * H - H * R) * (R * H - H * R))) :=
  brockett_double_comm_trace H R

/-- Unified `ε = ±1` Cartan involution `θ(X) = ε • (I₀ * X * I₀)` is involutive whenever
`ε² = 1` and `I₀² = ε • 1`. -/
theorem unified_cartan_involution {n : ℕ} (ε : ℝ) (hε : ε ^ 2 = 1)
    (I₀ : Matrix (Fin n) (Fin n) ℝ) (hI₀ : I₀ * I₀ = ε • (1 : Matrix (Fin n) (Fin n) ℝ))
    (X : Matrix (Fin n) (Fin n) ℝ) :
    let θ := fun Y : Matrix (Fin n) (Fin n) ℝ => ε • (I₀ * Y * I₀)
    θ (θ X) = X := by
  intro θ
  dsimp [θ]
  calc
    ε • (I₀ * (ε • (I₀ * X * I₀)) * I₀)
        = (ε * ε) • ((I₀ * I₀) * X * (I₀ * I₀)) := by
            simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
            congr 1
            noncomm_ring
    _ = (ε ^ 2) • ((ε • (1 : Matrix (Fin n) (Fin n) ℝ)) * X * (ε • 1)) := by
            rw [← pow_two, hI₀]
    _ = ((ε ^ 2) * (ε ^ 2)) • X := by
            simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul]
            rw [← pow_two]
    _ = X := by rw [hε, one_mul, one_smul]

/-- Spectral barrier quadratic identity: for `R = (1 / 2) • (1 + i J)`,
`R * (1 - R) = (1 / 4) • (1 + toComplex (J * J))`. -/
theorem spectral_barrier_quadratic_identity {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) :
    projMinus J * (1 - projMinus J) = (1 / 4 : ℂ) • (1 + toComplex (J * J)) :=
  pauli_barrier_eq_hackl_bianchi_tableIV J

/-- Finite abelian Fourier transform on `G → ℂ`. -/
noncomputable abbrev finite_abelian_fourier {G : Type*} [AddCommGroup G] [Fintype G] :=
  @fourierTransform G _ _

/-- Inverse finite abelian Fourier transform. -/
noncomputable abbrev finite_abelian_inv_fourier {G : Type*} [AddCommGroup G] [Fintype G] :=
  @invFourierTransform G _ _

/-- Character orthogonality on a finite abelian group `G`. -/
theorem character_orthogonality {G : Type*} [AddCommGroup G] [Fintype G]
    (ψ₁ ψ₂ : AddChar G ℂ) [Decidable (ψ₁ = ψ₂)] :
    ∑ g : G, star (ψ₁ g) * ψ₂ g = if ψ₁ = ψ₂ then (Fintype.card G : ℂ) else 0 :=
  char_orthogonality ψ₁ ψ₂

/-- Dual character orthogonality via Pontryagin duality. -/
theorem dual_character_orthogonality {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (g h : G) :
    ∑ ψ : AddChar G ℂ, star (ψ g) * ψ h = if g = h then (Fintype.card G : ℂ) else 0 :=
  dual_orthogonality g h

/-- Exact Fourier inversion theorem on any finite abelian group `G`. -/
theorem fourier_inversion {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [Nonempty G]
    (f : G → ℂ) (g : G) :
    finite_abelian_inv_fourier (finite_abelian_fourier f) g = f g :=
  InfoGeometry.Algebraic.FiniteAbelianFourier.fourier_inversion f g

/-- Plancherel inner product identity on finite abelian groups. -/
theorem plancherel_inner {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [Nonempty G]
    (f h : G → ℂ) :
    ∑ ψ : AddChar G ℂ, star (finite_abelian_fourier f ψ) * finite_abelian_fourier h ψ =
      (Fintype.card G : ℂ) * l2Inner f h :=
  InfoGeometry.Algebraic.FiniteAbelianFourier.plancherel_inner f h

/-- Parseval norm-squared identity on finite abelian groups. -/
theorem parseval_norm_sq {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [Nonempty G]
    (f : G → ℂ) :
    ∑ ψ : AddChar G ℂ, ‖finite_abelian_fourier f ψ‖ ^ 2 =
      (Fintype.card G : ℝ) * ∑ g : G, ‖f g‖ ^ 2 :=
  InfoGeometry.Algebraic.FiniteAbelianFourier.parseval_norm_sq f

/-- Fourier transform turns additive convolution into pointwise product. -/
theorem fourier_convolution {G : Type*} [AddCommGroup G] [Fintype G]
    (f h : G → ℂ) (ψ : AddChar G ℂ) :
    finite_abelian_fourier (addConvolution f h) ψ =
      finite_abelian_fourier f ψ * finite_abelian_fourier h ψ :=
  fourierTransform_addConvolution f h ψ

/-- Linear equivalence `(G → ℂ) ≃ₗ[ℂ] (AddChar G ℂ → ℂ)`. -/
noncomputable def finite_abelian_fourier_equiv (G : Type*) [AddCommGroup G] [Fintype G]
    [DecidableEq G] [Nonempty G] :
    (G → ℂ) ≃ₗ[ℂ] (AddChar G ℂ → ℂ) :=
  fourierEquiv (G := G)

end Archetype5

/-!
## Follow-up 1: Lie-Cocycle Hessian Geometry (`MathArchetypes.LieCocycleHessian`)

Note on convex barycenter vs. Koszul potential identities:
In the literature, Eq. (19)–(23) claiming "barycenter of Koszul entropy equals
Koszul entropy of barycenter" is FALSE in general. On the 1D cone `Ω = (0, ∞)`
with exponential density, Eq. (19) fails by integral divergence and Eq. (21)–(22)
fail by the Euler–Mascheroni constant `γ`. Only Jensen's inequality
`E[Φ*(ξ)] ≤ Φ*(E[ξ])` and the Lie-cocycle Hessian identities Eq. (35)–(40)
formalized below are mathematically valid.
-/
namespace LieCocycleHessian

open InfoGeometry.Algebraic.GoldstoneThoulessValatinDrazin

/-- A bilinear alternating 2-cocycle `f : L × L → 𝕜` on a Lie algebra `L`. -/
structure LieTwoCocycle (𝕜 : Type*) [CommRing 𝕜] (L : Type*) [LieRing L] [LieAlgebra 𝕜 L] where
  toFun : L →ₗ[𝕜] L →ₗ[𝕜] 𝕜
  alt : ∀ x : L, toFun x x = 0
  cocycle : ∀ x y z : L, toFun x ⁅y, z⁆ + toFun y ⁅z, x⁆ + toFun z ⁅x, y⁆ = 0

instance {𝕜 : Type*} [CommRing 𝕜] {L : Type*} [LieRing L] [LieAlgebra 𝕜 L] :
    Inhabited (LieTwoCocycle 𝕜 L) where
  default :=
    { toFun := 0
      alt := fun _ => rfl
      cocycle := fun _ _ _ => by simp }

section TrivialLieCocycleWitness

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-- Constructive `ℝ`-valued witness for `LieTwoCocycle` (on `ℝ` with commutator bracket). -/
noncomputable def trivialRealLieTwoCocycle : LieTwoCocycle ℝ ℝ where
  toFun := 0
  alt := fun _ => rfl
  cocycle := fun _ _ _ => by simp

end TrivialLieCocycleWitness

namespace LieTwoCocycle

section CocycleAlgebra

variable {𝕜 : Type*} [CommRing 𝕜] {L : Type*} [LieRing L] [LieAlgebra 𝕜 L]

/-- Skew-symmetry `f(x, y) = -f(y, x)` derived from `alt`. -/
theorem skew (f : LieTwoCocycle 𝕜 L) (x y : L) :
    f.toFun x y = -f.toFun y x := by
  have h : f.toFun (x + y) (x + y) = 0 := f.alt (x + y)
  simp only [map_add, LinearMap.add_apply, f.alt, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

/-- Affine coadjoint shift `f_Q(x, y) = f(x, y) + Q ⁅x, y⁆` by a linear functional `Q : L →ₗ[𝕜] 𝕜`. -/
def shiftByLinear (f : LieTwoCocycle 𝕜 L) (Q : L →ₗ[𝕜] 𝕜) : LieTwoCocycle 𝕜 L where
  toFun :=
    { toFun := fun x =>
        { toFun := fun y => f.toFun x y + Q ⁅x, y⁆
          map_add' := fun y₁ y₂ => by
            simp only [map_add, lie_add]
            ring
          map_smul' := fun c y => by
            simp only [map_smul, lie_smul, smul_eq_mul, RingHom.id_apply]
            ring }
      map_add' := fun x₁ x₂ => by
        ext y
        simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add, LinearMap.add_apply, add_lie]
        ring
      map_smul' := fun c x => by
        ext y
        simp only [LinearMap.coe_mk, AddHom.coe_mk, map_smul, LinearMap.smul_apply, smul_lie,
          smul_eq_mul, RingHom.id_apply]
        ring }
  alt := fun x => by
    simp [f.alt]
  cocycle := fun x y z => by
    have hjac : ⁅x, ⁅y, z⁆⁆ + ⁅y, ⁅z, x⁆⁆ + ⁅z, ⁅x, y⁆⁆ = 0 := lie_jacobi x y z
    have hQ : Q ⁅x, ⁅y, z⁆⁆ + Q ⁅y, ⁅z, x⁆⁆ + Q ⁅z, ⁅x, y⁆⁆ = 0 := by
      rw [← map_add, ← map_add, hjac, map_zero]
    have hf := f.cocycle x y z
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    calc
      (f.toFun x ⁅y, z⁆ + Q ⁅x, ⁅y, z⁆⁆) +
          (f.toFun y ⁅z, x⁆ + Q ⁅y, ⁅z, x⁆⁆) +
          (f.toFun z ⁅x, y⁆ + Q ⁅z, ⁅x, y⁆⁆)
          = (f.toFun x ⁅y, z⁆ + f.toFun y ⁅z, x⁆ + f.toFun z ⁅x, y⁆) +
              (Q ⁅x, ⁅y, z⁆⁆ + Q ⁅y, ⁅z, x⁆⁆ + Q ⁅z, ⁅x, y⁆⁆) := by ring
      _ = 0 + 0 := by rw [hf, hQ]
      _ = 0 := add_zero 0

/-- **Symmetry of the Induced Cocycle Bilinear Form (Eq. 35–40):**
Whenever `β ∈ ker(f)`, the induced form `(Z₁, Z₂) ↦ f(Z₁, [β, Z₂])` is symmetric. -/
theorem inducedForm_symm (f : LieTwoCocycle 𝕜 L) (β : L)
    (hβ : ∀ x : L, f.toFun β x = 0) (Z₁ Z₂ : L) :
    f.toFun Z₁ ⁅β, Z₂⁆ = f.toFun Z₂ ⁅β, Z₁⁆ := by
  have hc := f.cocycle β Z₁ Z₂
  rw [hβ ⁅Z₁, Z₂⁆, zero_add, ← lie_skew Z₂ β, map_neg] at hc
  exact eq_of_neg_add_eq_zero hc

/-- **Well-Definedness on Adjoint Quotients:**
Any element `Z₁` centralizing `β` (`[β, Z₁] = 0`) is in the left/right radical of the induced form. -/
theorem inducedForm_wellDefined (f : LieTwoCocycle 𝕜 L) (β Z₁ Z₂ : L)
    (hZ₁ : ⁅β, Z₁⁆ = 0) (hβ : ∀ x : L, f.toFun β x = 0) :
    f.toFun Z₁ ⁅β, Z₂⁆ = 0 := by
  rw [inducedForm_symm f β hβ Z₁ Z₂, hZ₁, map_zero]

end CocycleAlgebra

end LieTwoCocycle

/-- **Affine-Cocycle Invariance of the Legendre Dual:**
When an affine transformation `A` shifts both the quadratic pairing `Q(A β, A β)` and
the primal potential `Φ(A β)` by the same cocycle correction `Δ(β)`, the Legendre dual
`Q(β, β) - Φ(β)` is strictly invariant. -/
theorem legendre_dual_invariant_under_affine_cocycle
    {V : Type*} (Q : V → V → ℝ) (Φ : V → ℝ) (A : V → V) (Δ : V → ℝ) (β : V)
    (hQ : Q (A β) (A β) = Q β β + Δ β)
    (hΦ : Φ (A β) = Φ β + Δ β) :
    Q (A β) (A β) - Φ (A β) = Q β β - Φ β := by
  rw [hQ, hΦ]
  ring

/-- **Index-2 Drazin Bridge for the Lie-Cocycle Hessian:**
When `ad_β` carries an index-2 Drazin splitting `D` over a field `𝕜` and `β ∈ ker(f_Q)`,
the shifted cocycle `f_Q = f.shiftByLinear Q` induces a symmetric bilinear form on `im(ad_β²)`
(which equals `range D.Pcore`) and vanishes identically on `ker(ad_β)`. -/
theorem drazin_inducedForm_symm_and_ker_vanish
    {𝕜 : Type*} [Field 𝕜] {L : Type*} [LieRing L] [LieAlgebra 𝕜 L]
    (D : Index2Drazin 𝕜 L) (β : L)
    (f : LieTwoCocycle 𝕜 L) (Q : L →ₗ[𝕜] 𝕜)
    (hM : D.M = LieAlgebra.ad 𝕜 L β)
    (hβ : ∀ x : L, (f.shiftByLinear Q).toFun β x = 0) :
    (∀ Z₁ Z₂ : L,
      (f.shiftByLinear Q).toFun Z₁ (D.M Z₂) = (f.shiftByLinear Q).toFun Z₂ (D.M Z₁)) ∧
    (∀ Z₁ Z₂ : L, Z₁ ∈ LinearMap.range (D.M ^ 2) → Z₂ ∈ LinearMap.range (D.M ^ 2) →
      (f.shiftByLinear Q).toFun Z₁ (D.M Z₂) = (f.shiftByLinear Q).toFun Z₂ (D.M Z₁)) ∧
    (∀ Z₁ Z₂ : L, Z₁ ∈ LinearMap.ker D.M →
      (f.shiftByLinear Q).toFun Z₁ (D.M Z₂) = 0) := by
  have had : ∀ x : L, D.M x = ⁅β, x⁆ := fun x => by
    rw [hM]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · intro Z₁ Z₂
    rw [had Z₂, had Z₁]
    exact (f.shiftByLinear Q).inducedForm_symm β hβ Z₁ Z₂
  · intro Z₁ Z₂ _ _
    rw [had Z₂, had Z₁]
    exact (f.shiftByLinear Q).inducedForm_symm β hβ Z₁ Z₂
  · intro Z₁ Z₂ hker
    have hZ₁ : ⁅β, Z₁⁆ = 0 := by
      rw [← had Z₁]
      exact hker
    rw [had Z₂]
    exact (f.shiftByLinear Q).inducedForm_wellDefined β Z₁ Z₂ hZ₁ hβ

end LieCocycleHessian

/-!
## Follow-up 3: Metriplectic Double-Bracket Systems & `su(1,1)` Hyperboloid (`MathArchetypes.MetriplecticAndSU11`)

Documented errata in the underlying 2025 source formulation:
1. Eq. (62)–(63): `Θ_β(∂H/∂Q, β) = 0` identically for skew `Θ_β` when `β ∈ ker(Θ_β)`.
2. Convergence cone (p. 37): the elliptic convergence cone is `r² - |η|² > 0` (not `|η|² - r² > 0`).
3. Fig. 17: typographical swap in `(f, S)` labeling.
-/
namespace MetriplecticAndSU11

open scoped Matrix

/-- Abstract metriplectic system coupling a skew Poisson bracket and a symmetric PSD
metric bracket with compatibility degeneracies `poisson S · = 0` and `metric H · = 0` (Eq. 72–76). -/
structure MetriplecticSystem (V : Type*) where
  poisson : (V → ℝ) → (V → ℝ) → ℝ
  metric : (V → ℝ) → (V → ℝ) → ℝ
  H : V → ℝ
  S : V → ℝ
  poisson_skew : ∀ f g, poisson f g = -poisson g f
  poisson_sub_right : ∀ f g₁ g₂, poisson f (fun x => g₁ x - g₂ x) = poisson f g₁ - poisson f g₂
  metric_symm : ∀ f g, metric f g = metric g f
  metric_sub_right : ∀ f g₁ g₂, metric f (fun x => g₁ x - g₂ x) = metric f g₁ - metric f g₂
  metric_psd : ∀ f, 0 ≤ metric f f
  poisson_casimir_S : ∀ f, poisson S f = 0
  metric_degenerate_H : ∀ f, metric H f = 0

instance : Inhabited (MetriplecticSystem ℝ) where
  default :=
    { poisson := fun _ _ => 0
      metric := fun _ _ => 0
      H := fun _ => 0
      S := id
      poisson_skew := fun _ _ => by norm_num
      poisson_sub_right := fun _ _ _ => by norm_num
      metric_symm := fun _ _ => rfl
      metric_sub_right := fun _ _ _ => by norm_num
      metric_psd := fun _ => le_refl 0
      poisson_casimir_S := fun _ => rfl
      metric_degenerate_H := fun _ => rfl }

namespace MetriplecticSystem

/-- Total metriplectic generator pairing `bracket f = {f, H} + [f, S]`. -/
def bracket {V : Type*} (sys : MetriplecticSystem V) (f : V → ℝ) : ℝ :=
  sys.poisson f sys.H + sys.metric f sys.S

/-- Free-energy representation `F = H - S`:
`{f, H} + [f, S] = {f, H - S} - [f, H - S]`. -/
theorem bracket_free_eq {V : Type*} (sys : MetriplecticSystem V) (f : V → ℝ) :
    sys.bracket f =
      sys.poisson f (fun x => sys.H x - sys.S x) -
        sys.metric f (fun x => sys.H x - sys.S x) := by
  have hfS : sys.poisson f sys.S = 0 := by
    rw [sys.poisson_skew f sys.S, sys.poisson_casimir_S f, neg_zero]
  have hfH : sys.metric f sys.H = 0 := by
    rw [sys.metric_symm f sys.H, sys.metric_degenerate_H f]
  unfold bracket
  rw [sys.poisson_sub_right, sys.metric_sub_right, hfS, hfH, sub_zero, zero_sub, sub_neg_eq_add]

/-- Exact conservation of `H`: `{H, H} + [H, S] = 0`. -/
theorem conserves_H {V : Type*} (sys : MetriplecticSystem V) :
    sys.bracket sys.H = 0 := by
  have hHH : sys.poisson sys.H sys.H = 0 := by
    have hs := sys.poisson_skew sys.H sys.H
    linarith
  unfold bracket
  rw [hHH, sys.metric_degenerate_H sys.S, zero_add]

/-- Exact entropy production identity: `{S, H} + [S, S] = [S, S]`. -/
theorem evol_S_eq {V : Type*} (sys : MetriplecticSystem V) :
    sys.bracket sys.S = sys.metric sys.S sys.S := by
  unfold bracket
  rw [sys.poisson_casimir_S sys.H, zero_add]

/-- Monotonicity law: `0 ≤ {S, H} + [S, S]`. -/
theorem monotone_S {V : Type*} (sys : MetriplecticSystem V) :
    0 ≤ sys.bracket sys.S := by
  rw [sys.evol_S_eq]
  exact sys.metric_psd sys.S

end MetriplecticSystem

/-- Canonical `su(1,1)` Lie algebra element `[[i r, η], [η̄, -i r]]` for `(r, η) ∈ ℝ × ℂ`. -/
def su11Elem (r : ℝ) (η : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(r : ℂ) * Complex.I, η; star η, -((r : ℂ) * Complex.I)]

/-- **Exact `su(1,1)` Square Law:**
`su11Elem r η * su11Elem r η = (|η|² - r²) I₂`. -/
theorem su11Elem_sq (r : ℝ) (η : ℂ) :
    su11Elem r η * su11Elem r η =
      ((Complex.normSq η - r ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hη : η * starRingEnd ℂ η = (Complex.normSq η : ℂ) := Complex.mul_conj η
  have hη' : starRingEnd ℂ η * η = (Complex.normSq η : ℂ) := by
    rw [mul_comm, hη]
  have hr : ((r : ℂ) * Complex.I) * ((r : ℂ) * Complex.I) = -((r ^ 2 : ℝ) : ℂ) := by
    calc
      ((r : ℂ) * Complex.I) * ((r : ℂ) * Complex.I)
          = ((r : ℂ) * (r : ℂ)) * (Complex.I * Complex.I) := by
              rw [mul_assoc, ← mul_assoc Complex.I (r : ℂ) Complex.I,
                mul_comm Complex.I (r : ℂ), mul_assoc, ← mul_assoc]
      _ = ((r : ℂ) * (r : ℂ)) * (-1) := by rw [Complex.I_mul_I]
      _ = -((r ^ 2 : ℝ) : ℂ) := by push_cast; rw [sq, mul_neg, mul_one]
  ext i j
  fin_cases i <;> fin_cases j
  · simp [su11Elem, Matrix.mul_apply, Fin.sum_univ_two, hr]
    rw [hη]
    ring
  · simp [su11Elem, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · simp [su11Elem, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · simp [su11Elem, Matrix.mul_apply, Fin.sum_univ_two, hr]
    rw [hη']
    ring

/-- On the null boundary `|η|² = r²`, `su11Elem r η` is square-zero (index-2 nilpotent),
connecting directly to parabolic unipotent flows. -/
theorem su11Elem_sq_zero_of_null (r : ℝ) (η : ℂ) (hnull : Complex.normSq η = r ^ 2) :
    su11Elem r η * su11Elem r η = 0 := by
  rw [su11Elem_sq, hnull, sub_self, Complex.ofReal_zero, zero_smul]

/-- **Moment Hyperboloid Identity (Eq. 87–88):**
With `J₁ = r`, `J₂ = η.re`, `J₃ = η.im`, the condition `r² - |η|² = ρ²` yields
`J₁² - J₂² - J₃² = ρ²`. -/
theorem su11_moment_hyperboloid (r ρ : ℝ) (η : ℂ)
    (hcone : r ^ 2 - Complex.normSq η = ρ ^ 2) :
    r ^ 2 - η.re ^ 2 - η.im ^ 2 = ρ ^ 2 := by
  have hns : Complex.normSq η = η.re ^ 2 + η.im ^ 2 := by
    rw [Complex.normSq_apply, pow_two, pow_two]
  linarith [hcone, hns]

/-- Explicit non-commutativity witness in `su(1,1) ⊂ M₂(ℂ)`. -/
theorem su11Elem_noncomm :
    su11Elem 1 0 * su11Elem 0 1 ≠ su11Elem 0 1 * su11Elem 1 0 := by
  intro h
  have h01 := congr_fun (congr_fun h 0) 1
  simp [su11Elem, Matrix.mul_apply, Fin.sum_univ_two] at h01
  have him := congrArg Complex.im h01
  norm_num at him

end MetriplecticAndSU11

/-!
## Archetype 6: Binary Forms on CP¹, Configuration Moduli M₀,ₙ, & Confluent KZ / Gaudin Systems
-/
namespace Archetype6

open scoped Matrix Kronecker
open InfoGeometry.Canonical.KZLogarithmicConnection
open InfoGeometry.Canonical.ArnoldKZFlatnessBridge
open InfoGeometry.Canonical.MajoranaGaudinArnoldBridge
open InfoGeometry.Synthesis.KZGaudinRichardsonMajoranaBridge
open InfoGeometry.Canonical.MajoranaSpinCoherentVietaBridge
open InfoGeometry.Synthesis.UnifiedKahlerParaKahlerCayleyBridge

/-- Logarithmic differential coefficient `1 / (zᵢ - zⱼ)` on `Conf n K`. -/
noncomputable abbrev dlog_coefficient {n : ℕ} {K : Type*} [DivisionRing K] :=
  @InfoGeometry.Canonical.IndexedArnoldKZComplex.dlogCoefficient n K _

/-- Arnold partial-fraction identity `(za - zc)⁻¹ (zb - zc)⁻¹ = (za - zb)⁻¹ ((zb - zc)⁻¹ - (za - zc)⁻¹)`. -/
theorem arnold_partial_fraction {za zb zc : ℂ}
    (hab : za ≠ zb) (hac : za ≠ zc) (hbc : zb ≠ zc) :
    (za - zc)⁻¹ * (zb - zc)⁻¹ = (za - zb)⁻¹ * ((zb - zc)⁻¹ - (za - zc)⁻¹) :=
  partial_fraction_arnold hab hac hbc

/-- Algebraic Arnold 2-form relation on `Conf n K`. -/
theorem arnold_exterior_relation {n : ℕ} {K : Type*} [Field K]
    {M : Type*} [AddCommGroup M] [Module K M]
    (alg : InfoGeometry.Canonical.ArnoldCohenBCFWBridge.ExteriorFormAlgebra (R := K) M)
    (z : InfoGeometry.Canonical.IndexedArnoldKZComplex.Conf n K) (dz : Fin n → M)
    {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    alg.wedge (InfoGeometry.Canonical.IndexedArnoldKZComplex.dlogCoefficient z i j • (dz i - dz j))
        (InfoGeometry.Canonical.IndexedArnoldKZComplex.dlogCoefficient z j k • (dz j - dz k)) +
      alg.wedge (InfoGeometry.Canonical.IndexedArnoldKZComplex.dlogCoefficient z j k • (dz j - dz k))
        (InfoGeometry.Canonical.IndexedArnoldKZComplex.dlogCoefficient z k i • (dz k - dz i)) +
      alg.wedge (InfoGeometry.Canonical.IndexedArnoldKZComplex.dlogCoefficient z k i • (dz k - dz i))
        (InfoGeometry.Canonical.IndexedArnoldKZComplex.dlogCoefficient z i j • (dz i - dz j)) = 0 :=
  InfoGeometry.Canonical.IndexedArnoldKZComplex.dlog_arnold_relation alg z dz hij hjk hik

/-- Infinitesimal braid residues structure `R_{ab}`. -/
abbrev InfinitesimalBraidResidues :=
  InfoGeometry.Canonical.ArnoldKZFlatnessBridge.InfinitesimalBraidResidues

/-- Gaudin commuting operator `H_a = ∑_{b ≠ a} (z_a - z_b)⁻¹ R_{ab}`. -/
noncomputable abbrev gaudin_operator {n : ℕ} {A : Type*} [Ring A] [Algebra ℂ A] :=
  @gaudinHamiltonian n A _ _

/-- Pairwise commutativity of Gaudin operators `[H_a, H_b] = 0` from infinitesimal braid relations. -/
theorem gaudin_operators_commute {n : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]
    (z : Fin n → ℂ) (hz : Function.Injective z)
    (R : InfinitesimalBraidResidues n A) (a b : Fin n) :
    bracket (gaudin_operator z R a) (gaudin_operator z R b) = 0 :=
  gaudinHamiltonian_commute z hz R a b

/-- Confluent rational-exponential root factor
`exp((2 / G) x) * ∏_i (x - poles i)^(-(degen i : ℤ)) * ∏_{j ≠ a} (x - roots j)^2`. -/
noncomputable def confluentRootFactor {n m : ℕ} (G : ℂ) (poles : Fin n → ℂ)
    (degen : Fin n → ℕ) (roots : Fin m → ℂ) (a : Fin m) (x : ℂ) : ℂ :=
  richardsonRootFactor G poles degen roots a x

/-- Confluent rational Bethe residual
`1 / G - ∑_i (degen i / 2) / (x - poles i) + ∑_{j ≠ a} 1 / (x - roots j)`. -/
noncomputable def confluentBetheResidual {n m : ℕ} (G : ℂ) (poles : Fin n → ℂ)
    (degen : Fin n → ℕ) (roots : Fin m → ℂ) (a : Fin m) (x : ℂ) : ℂ :=
  richardsonBetheResidual G poles degen roots a x

/-- Logarithmic derivative of a confluent Bethe root factor matches the rational residual. -/
theorem confluent_root_factor_log_deriv {n : ℕ} (G : ℂ) (poles : Fin n → ℂ)
    (degen : Fin n → ℕ) {m : ℕ} (roots : Fin m → ℂ) (a : Fin m)
    (hAvoid : ∀ i : Fin n, roots a ≠ poles i)
    (hDistinct : ∀ b : Fin m, b ≠ a → roots a ≠ roots b) :
    logDeriv (confluentRootFactor G poles degen roots a) (roots a) =
      2 * confluentBetheResidual G poles degen roots a (roots a) :=
  richardsonRootFactor_logDeriv G poles degen roots a (roots a) hAvoid hDistinct

/-- Cayley 1st transvectant `(p₁, p₂)¹ = p₁' p₂ - p₁ p₂'` on binary forms. -/
noncomputable abbrev binary_first_transvectant := @cayleyFirstTransvectant

/-- Antisymmetry of the Cayley 1st transvectant. -/
theorem binary_first_transvectant_antisymm (p₁ p₂ : Polynomial ℂ) :
    binary_first_transvectant p₁ p₂ = -binary_first_transvectant p₂ p₁ :=
  cayleyFirstTransvectant_antisymm p₂ p₁

/-- Polarized `log (w - z)` identity `log (1 + z (-1 / w)) = log (w - z) - log w`. -/
theorem polarized_log_difference_identity {z w : ℝ} (hw : 0 < w) (hwz : z < w) :
    Real.log (1 + z * (-1 / w)) = Real.log (w - z) - Real.log w :=
  polarized_fubini_study_log hw hwz

/-- Stereographic Euclidean barycenter of an `m`-tuple of roots in `ℂ`. -/
noncomputable def binaryFormStarBarycenter {m : ℕ} (roots : Fin m → ℂ) : ℝ × ℝ × ℝ :=
  ((∑ i : Fin m, (stereoS2 (roots i)).1) / m,
   (∑ i : Fin m, (stereoS2 (roots i)).2.1) / m,
   (∑ i : Fin m, (stereoS2 (roots i)).2.2) / m)

/-- Projective diagonal moment of a nonzero `(m + 1)`-component symmetric tensor vector `ψ`. -/
noncomputable def diagonalSymmetricMoment {m : ℕ} (ψ : Fin (m + 1) → ℂ) : ℝ :=
  (∑ k : Fin (m + 1), ((m : ℝ) / 2 - k.val) * Complex.normSq (ψ k)) /
    ∑ k : Fin (m + 1), Complex.normSq (ψ k)

/-- Associated degree-`m` binary root polynomial `P_ψ(z) = ∑_k (-1)^k √(C(m, k)) ψ_k z^{m-k}`. -/
noncomputable def binaryRootPolynomial (m : ℕ) (ψ : Fin (m + 1) → ℂ) (z : ℂ) : ℂ :=
  ∑ k : Fin (m + 1),
    (-1 : ℂ) ^ k.val * (Real.sqrt (Nat.choose m k.val) : ℂ) * ψ k * z ^ (m - k.val)

/-- Existence of a nonzero degree-5 binary root vector `ψ : Fin 6 → ℂ` whose
root polynomial factors over `roots : Fin 5 → ℂ` with zero stereographic
Euclidean star barycenter (`binaryFormStarBarycenter roots = (0, 0, 0)`), yet
nonzero diagonal projective moment (`diagonalSymmetricMoment ψ ≠ 0`). -/
theorem binary_form_barycenter_vs_moment_separation :
    ∃ (ψ : Fin 6 → ℂ) (roots : Fin 5 → ℂ),
      (∑ k : Fin 6, Complex.normSq (ψ k) ≠ 0) ∧
      (∀ z : ℂ, binaryRootPolynomial 5 ψ z = ∏ i : Fin 5, (z - roots i)) ∧
      binaryFormStarBarycenter roots = (0, 0, 0) ∧
      diagonalSymmetricMoment ψ ≠ 0 := by
  refine ⟨j52DickeKet, j52Stars, ?_, ?_, ?_, ?_⟩
  · rw [j52DickeKet_normSq]
    norm_num
  · intro z
    exact j52MajoranaPolynomial_factorization z
  · exact j52_star_average_does_not_determine_jz_moment.1
  · simpa [diagonalSymmetricMoment, j52JzMoment, j52DickeWeight] using
      j52_star_average_does_not_determine_jz_moment.2

/-- Hopf spinor map on `S²` coincides with stereographic projection `β / α`. -/
theorem hopf_stereographic_equivalence {α β : ℂ}
    (hnorm : Complex.normSq α + Complex.normSq β = 1) (hα : α ≠ 0) :
    blochVec α β = stereoS2 (β / α) :=
  blochVec_eq_stereoS2_ratio hnorm hα

/-- Two-sided inverse property of stereographic projection `ℂ ↔ S² \ {(0, 0, -1)}`. -/
theorem stereographic_roundtrip (z : ℂ) {x y w : ℝ}
    (hsph : x ^ 2 + y ^ 2 + w ^ 2 = 1) (hw : 1 + w ≠ 0) :
    (let p := stereoS2 z; invStereo p.1 p.2.1 p.2.2 = z) ∧
    stereoS2 (invStereo x y w) = (x, y, w) :=
  ⟨invStereo_stereoS2 z, stereoS2_invStereo hsph hw⟩

section Concrete3SiteIBR

private def su2Gen1 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
private def su2Gen2 : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]
private def su2Gen3 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

private lemma su2_bracket_12 :
    bracket su2Gen1 su2Gen2 = (2 * Complex.I) • su2Gen3 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [bracket, su2Gen1, su2Gen2, su2Gen3] <;> ring

private lemma su2_bracket_23 :
    bracket su2Gen2 su2Gen3 = (2 * Complex.I) • su2Gen1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [bracket, su2Gen1, su2Gen2, su2Gen3] <;> ring

private lemma su2_bracket_31 :
    bracket su2Gen3 su2Gen1 = (2 * Complex.I) • su2Gen2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [bracket, su2Gen1, su2Gen2, su2Gen3, Complex.ext_iff] <;> norm_num

private lemma su2_bracket_21 :
    bracket su2Gen2 su2Gen1 = -(2 * Complex.I) • su2Gen3 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [bracket, su2Gen1, su2Gen2, su2Gen3] <;> ring

private lemma su2_bracket_32 :
    bracket su2Gen3 su2Gen2 = -(2 * Complex.I) • su2Gen1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [bracket, su2Gen1, su2Gen2, su2Gen3] <;> ring

private lemma su2_bracket_13 :
    bracket su2Gen1 su2Gen3 = -(2 * Complex.I) • su2Gen2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [bracket, su2Gen1, su2Gen2, su2Gen3, Complex.ext_iff] <;> norm_num

private lemma su2_bracket_self (X : Matrix (Fin 2) (Fin 2) ℂ) : bracket X X = 0 := by
  unfold bracket; exact sub_self _

/-- Explicit non-commutativity witness for `2 × 2` complex `su(2)` generators. -/
theorem su2_generators_noncomm : su2Gen1 * su2Gen2 ≠ su2Gen2 * su2Gen1 := by
  intro h
  have h00 := congr_fun (congr_fun h 0) 0
  simp [su2Gen1, su2Gen2, Matrix.mul_apply, Fin.sum_univ_two] at h00
  have him := congrArg Complex.im h00
  norm_num at him

private abbrev Mat2C := Matrix (Fin 2) (Fin 2) ℂ
private abbrev Tensor3Idx := Fin 2 × (Fin 2 × Fin 2)
private abbrev MatTensor3 := Matrix Tensor3Idx Tensor3Idx ℂ

private def t3 (A B C : Mat2C) : MatTensor3 :=
  A ⊗ₖ (B ⊗ₖ C)

private lemma t3_mul (A₁ B₁ C₁ A₂ B₂ C₂ : Mat2C) :
    t3 A₁ B₁ C₁ * t3 A₂ B₂ C₂ = t3 (A₁ * A₂) (B₁ * B₂) (C₁ * C₂) := by
  unfold t3
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]

private lemma t3_smul_left (c : ℂ) (A B C : Mat2C) :
    t3 (c • A) B C = c • t3 A B C := by
  unfold t3
  rw [Matrix.smul_kronecker]

private lemma t3_smul_mid (c : ℂ) (A B C : Mat2C) :
    t3 A (c • B) C = c • t3 A B C := by
  unfold t3
  rw [Matrix.smul_kronecker, Matrix.kronecker_smul]

private lemma t3_smul_right (c : ℂ) (A B C : Mat2C) :
    t3 A B (c • C) = c • t3 A B C := by
  unfold t3
  rw [Matrix.kronecker_smul, Matrix.kronecker_smul]

private lemma t3_zero_left (B C : Mat2C) : t3 0 B C = 0 := by
  unfold t3; simp

private lemma t3_zero_mid (A C : Mat2C) : t3 A 0 C = 0 := by
  unfold t3; simp

private lemma t3_zero_right (A B : Mat2C) : t3 A B 0 = 0 := by
  unfold t3; simp

private lemma t3_neg_left (A B C : Mat2C) : t3 (-A) B C = -t3 A B C := by
  ext i j; simp [t3, Matrix.kroneckerMap_apply]

private lemma t3_neg_mid (A B C : Mat2C) : t3 A (-B) C = -t3 A B C := by
  ext i j; simp [t3, Matrix.kroneckerMap_apply]

private lemma t3_neg_right (A B C : Mat2C) : t3 A B (-C) = -t3 A B C := by
  ext i j; simp [t3, Matrix.kroneckerMap_apply]

private lemma bracket_t3_12_23 (A B : Mat2C) :
    bracket (t3 A A 1) (t3 1 B B) = t3 A (bracket A B) B := by
  unfold bracket
  rw [t3_mul, t3_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
  ext i j
  simp [t3, Matrix.kroneckerMap_apply]
  ring

private lemma bracket_t3_23_31 (A B : Mat2C) :
    bracket (t3 1 A A) (t3 B 1 B) = t3 B A (bracket A B) := by
  unfold bracket
  rw [t3_mul, t3_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, Matrix.one_mul]
  ext i j
  simp [t3, Matrix.kroneckerMap_apply]
  ring

private lemma bracket_t3_31_12 (A B : Mat2C) :
    bracket (t3 A 1 A) (t3 B B 1) = t3 (bracket A B) B A := by
  unfold bracket
  rw [t3_mul, t3_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, Matrix.one_mul]
  ext i j
  simp [t3, Matrix.kroneckerMap_apply]
  ring

private def casimir12Tensor : MatTensor3 :=
  t3 su2Gen1 su2Gen1 1 + t3 su2Gen2 su2Gen2 1 + t3 su2Gen3 su2Gen3 1

private def casimir23Tensor : MatTensor3 :=
  t3 1 su2Gen1 su2Gen1 + t3 1 su2Gen2 su2Gen2 + t3 1 su2Gen3 su2Gen3

private def casimir31Tensor : MatTensor3 :=
  t3 su2Gen1 1 su2Gen1 + t3 su2Gen2 1 su2Gen2 + t3 su2Gen3 1 su2Gen3

private lemma bracket_add_left' {R : Type*} [Ring R] (x y z : R) :
    bracket (x + y) z = bracket x z + bracket y z := by
  unfold bracket; noncomm_ring

private lemma bracket_add_right' {R : Type*} [Ring R] (x y z : R) :
    bracket x (y + z) = bracket x y + bracket x z := by
  unfold bracket; noncomm_ring

private lemma bracket_antisymm' {R : Type*} [Ring R] (x y : R) :
    bracket x y = -bracket y x := by
  unfold bracket; noncomm_ring

private def cyclic3Triple : MatTensor3 :=
  (2 * Complex.I) •
    (t3 su2Gen1 su2Gen3 su2Gen2 - t3 su2Gen2 su2Gen3 su2Gen1 +
     t3 su2Gen2 su2Gen1 su2Gen3 - t3 su2Gen3 su2Gen1 su2Gen2 +
     t3 su2Gen3 su2Gen2 su2Gen1 - t3 su2Gen1 su2Gen2 su2Gen3)

private lemma bracket_casimir12_23 :
    bracket casimir12Tensor casimir23Tensor = cyclic3Triple := by
  unfold casimir12Tensor casimir23Tensor cyclic3Triple
  simp only [bracket_add_left', bracket_add_right', bracket_t3_12_23]
  rw [su2_bracket_self, su2_bracket_self, su2_bracket_self,
    su2_bracket_12, su2_bracket_13, su2_bracket_21, su2_bracket_23,
    su2_bracket_31, su2_bracket_32]
  simp only [t3_zero_mid, add_zero, zero_add, neg_smul, t3_smul_mid, t3_neg_mid,
    smul_add, smul_sub]
  abel

private lemma bracket_casimir23_31 :
    bracket casimir23Tensor casimir31Tensor = cyclic3Triple := by
  unfold casimir23Tensor casimir31Tensor cyclic3Triple
  simp only [bracket_add_left', bracket_add_right', bracket_t3_23_31]
  rw [su2_bracket_self, su2_bracket_self, su2_bracket_self,
    su2_bracket_12, su2_bracket_13, su2_bracket_21, su2_bracket_23,
    su2_bracket_31, su2_bracket_32]
  simp only [t3_zero_right, add_zero, zero_add, neg_smul, t3_smul_right, t3_neg_right,
    smul_add, smul_sub]
  abel

private lemma bracket_casimir31_12 :
    bracket casimir31Tensor casimir12Tensor = cyclic3Triple := by
  unfold casimir31Tensor casimir12Tensor cyclic3Triple
  simp only [bracket_add_left', bracket_add_right', bracket_t3_31_12]
  rw [su2_bracket_self, su2_bracket_self, su2_bracket_self,
    su2_bracket_12, su2_bracket_13, su2_bracket_21, su2_bracket_23,
    su2_bracket_31, su2_bracket_32]
  simp only [t3_zero_left, add_zero, zero_add, neg_smul, t3_smul_left, t3_neg_left,
    smul_add, smul_sub]
  abel

private def tensor3EquivFin8 : Tensor3Idx ≃ Fin 8 :=
  (Equiv.prodCongr (Equiv.refl (Fin 2)) finProdFinEquiv).trans
    (finProdFinEquiv.trans (finCongr (by norm_num : 2 * (2 * 2) = 8)))

private def matTensor3ToMat8 : MatTensor3 ≃ₐ[ℂ] Matrix (Fin 8) (Fin 8) ℂ :=
  Matrix.reindexAlgEquiv ℂ ℂ tensor3EquivFin8

private lemma matTensor3ToMat8_bracket (X Y : MatTensor3) :
    bracket (matTensor3ToMat8 X) (matTensor3ToMat8 Y) = matTensor3ToMat8 (bracket X Y) := by
  unfold bracket
  simp only [map_sub, map_mul]

private def su2CasimirTensor (a b : Fin 3) : MatTensor3 :=
  if a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 0 then casimir12Tensor
  else if a = 1 ∧ b = 2 ∨ a = 2 ∧ b = 1 then casimir23Tensor
  else if a = 2 ∧ b = 0 ∨ a = 0 ∧ b = 2 then casimir31Tensor
  else 0

private lemma su2CasimirTensor_symm (a b : Fin 3) :
    su2CasimirTensor a b = su2CasimirTensor b a := by
  fin_cases a <;> fin_cases b <;> rfl

private lemma su2CasimirTensor_shared (a b c : Fin 3)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    bracket (su2CasimirTensor a b) (su2CasimirTensor a c + su2CasimirTensor b c) = 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases c
  · exact absurd rfl hab
  · exact absurd rfl hab
  · exact absurd rfl hab
  · exact absurd rfl hac
  · exact absurd rfl hbc
  · simp [su2CasimirTensor]
    rw [bracket_add_right', bracket_antisymm' casimir12Tensor casimir31Tensor,
      bracket_casimir31_12, bracket_casimir12_23, neg_add_cancel]
  · exact absurd rfl hac
  · simp [su2CasimirTensor]
    rw [bracket_add_right', bracket_casimir31_12,
      bracket_antisymm' casimir31Tensor casimir23Tensor, bracket_casimir23_31, add_neg_cancel]
  · exact absurd rfl hbc
  · exact absurd rfl hbc
  · exact absurd rfl hac
  · simp [su2CasimirTensor]
    rw [bracket_add_right', bracket_casimir12_23,
      bracket_antisymm' casimir12Tensor casimir31Tensor, bracket_casimir31_12, add_neg_cancel]
  · exact absurd rfl hab
  · exact absurd rfl hab
  · exact absurd rfl hab
  · simp [su2CasimirTensor]
    rw [bracket_add_right', bracket_antisymm' casimir23Tensor casimir12Tensor,
      bracket_casimir12_23, bracket_casimir23_31, neg_add_cancel]
  · exact absurd rfl hac
  · exact absurd rfl hbc
  · exact absurd rfl hbc
  · simp [su2CasimirTensor]
    rw [bracket_add_right', bracket_antisymm' casimir31Tensor casimir23Tensor,
      bracket_casimir23_31, bracket_casimir31_12, neg_add_cancel]
  · exact absurd rfl hac
  · simp [su2CasimirTensor]
    rw [bracket_add_right', bracket_casimir23_31,
      bracket_antisymm' casimir23Tensor casimir12Tensor, bracket_casimir12_23, add_neg_cancel]
  · exact absurd rfl hbc
  · exact absurd rfl hac
  · exact absurd rfl hab
  · exact absurd rfl hab
  · exact absurd rfl hab

/-- **Concrete 3-Site `su(2)` Tensor Casimir `InfinitesimalBraidResidues` Witness (GAP 6A):**
Constructed algebraically on `M₈(ℂ)` via Kronecker tensor products without `native_decide`. -/
def concrete_3site_ibr : InfinitesimalBraidResidues 3 (Matrix (Fin 8) (Fin 8) ℂ) where
  residue i j := matTensor3ToMat8 (su2CasimirTensor i j)
  symmetric i j := by rw [su2CasimirTensor_symm i j]
  disjoint_commute i j k l hij hkl hik hil hjk hjl := by omega
  shared_commute i j k hij hik hjk := by
    rw [← map_add, matTensor3ToMat8_bracket, su2CasimirTensor_shared i j k hij hik hjk, map_zero]

/-- **Concrete 3-Site Gaudin Commutativity (GAP 6A):**
For any distinct complex punctures `z : Fin 3 → ℂ`, the 3-site `su(2)` Gaudin operators
on `M₈(ℂ)` commute pairwise. -/
theorem concrete_3site_gaudin_commute (z : Fin 3 → ℂ) (hz : Function.Injective z) (a b : Fin 3) :
    bracket (gaudin_operator z concrete_3site_ibr a)
      (gaudin_operator z concrete_3site_ibr b) = 0 :=
  gaudin_operators_commute z hz concrete_3site_ibr a b

/-- Explicit non-commutativity witness on `M₈(ℂ)`. -/
theorem mat8_complex_noncomm :
    ∃ A B : Matrix (Fin 8) (Fin 8) ℂ, A * B ≠ B * A := by
  refine ⟨concrete_3site_ibr.residue 0 1, concrete_3site_ibr.residue 1 2, ?_⟩
  intro hcomm
  have hbr : bracket (concrete_3site_ibr.residue 0 1) (concrete_3site_ibr.residue 1 2) = 0 := by
    unfold bracket
    exact sub_eq_zero.mpr hcomm
  change bracket (matTensor3ToMat8 casimir12Tensor) (matTensor3ToMat8 casimir23Tensor) = 0 at hbr
  rw [matTensor3ToMat8_bracket, bracket_casimir12_23] at hbr
  have h0 : cyclic3Triple = 0 := matTensor3ToMat8.injective (by simpa using hbr)
  have hent := congr_fun (congr_fun h0 (0, (0, 1))) (0, (1, 0))
  simp [cyclic3Triple, t3, Matrix.kroneckerMap_apply, su2Gen1, su2Gen2, su2Gen3] at hent

end Concrete3SiteIBR

end Archetype6

/-!
## Archetype 7: Involutive Z₂ Quotient Descent, Twisted Commutants, & Split Unimodular Lattices
-/
namespace Archetype7

open scoped Matrix
open InfoGeometry.Canonical.KleinPlabicBipartiteCPTTwistUnification
open InfoGeometry.Algebra.KleinBottleTwistedCommutantBridge

section InvolutiveZ2QuotientDescent

/-- Equivalence relation generated by an involution `σ : X → X` (`σ (σ x) = x`). -/
def involutiveQuotientSetoid {X : Type*} (σ : X → X) (hσ : ∀ x, σ (σ x) = x) : Setoid X where
  r x y := x = y ∨ y = σ x
  iseqv :=
    { refl := fun _ => Or.inl rfl
      symm := by
        intro x y h
        rcases h with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (hσ x).symm
      trans := by
        intro x y z hxy hyz
        rcases hxy with rfl | rfl <;> rcases hyz with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact Or.inr rfl
        · exact Or.inl (hσ x).symm }

/-- Quotient space `X / ⟨σ⟩` of an involutive space. -/
abbrev InvolutiveQuotient {X : Type*} (σ : X → X) (hσ : ∀ x, σ (σ x) = x) :=
  Quotient (involutiveQuotientSetoid σ hσ)

/-- Quotient projection `X → X / ⟨σ⟩`. -/
def involutiveQuotientMap {X : Type*} (σ : X → X) (hσ : ∀ x, σ (σ x) = x) :
    X → InvolutiveQuotient σ hσ :=
  Quotient.mk (involutiveQuotientSetoid σ hσ)

theorem involutiveQuotientMap_continuous {X : Type*} [TopologicalSpace X]
    (σ : X → X) (hσ : ∀ x, σ (σ x) = x) :
    Continuous (involutiveQuotientMap σ hσ) :=
  continuous_quotient_mk'

theorem involutiveQuotientMap_involution {X : Type*} (σ : X → X) (hσ : ∀ x, σ (σ x) = x)
    (x : X) :
    involutiveQuotientMap σ hσ (σ x) = involutiveQuotientMap σ hσ x :=
  Quotient.sound (Or.inr (hσ x).symm)

/-- Subring of continuous `M`-valued maps on `X` that take values in the fixed subring
of an involution `τ : M ≃+* M` and are `σ`-invariant. -/
def involution_invariant_continuous_subring {X M : Type*}
    [TopologicalSpace X] [Ring M] [TopologicalSpace M] [IsTopologicalRing M]
    (σ : X → X) (τ : M ≃+* M) :
    Subring C(X, M) where
  carrier := {f | (∀ x, τ (f x) = f x) ∧ ∀ x, f (σ x) = f x}
  zero_mem' := ⟨fun _ => map_zero τ, fun _ => rfl⟩
  one_mem' := ⟨fun _ => map_one τ, fun _ => rfl⟩
  add_mem' := fun {f g} hf hg =>
    ⟨fun x => by simp [map_add, hf.1 x, hg.1 x], fun x => by simp [hf.2 x, hg.2 x]⟩
  neg_mem' := fun {f} hf =>
    ⟨fun x => by simp [map_neg, hf.1 x], fun x => by simp [hf.2 x]⟩
  mul_mem' := fun {f g} hf hg =>
    ⟨fun x => by simp [map_mul, hf.1 x, hg.1 x], fun x => by simp [hf.2 x, hg.2 x]⟩

/-- Subring of continuous `M`-valued maps on `X / ⟨σ⟩` taking values in the fixed subring of `τ`. -/
def quotient_continuous_subring {X M : Type*}
    [TopologicalSpace X] [Ring M] [TopologicalSpace M] [IsTopologicalRing M]
    (σ : X → X) (hσ : ∀ x, σ (σ x) = x) (τ : M ≃+* M) :
    Subring C(InvolutiveQuotient σ hσ, M) where
  carrier := {f | ∀ q, τ (f q) = f q}
  zero_mem' := fun _ => map_zero τ
  one_mem' := fun _ => map_one τ
  add_mem' := fun {f g} hf hg q => by simp [map_add, hf q, hg q]
  neg_mem' := fun {f} hf q => by simp [map_neg, hf q]
  mul_mem' := fun {f g} hf hg q => by simp [map_mul, hf q, hg q]

/-- Pullback ring homomorphism from the `ℤ₂`-quotient continuous subring to the `σ`-invariant subring. -/
def quotient_pullback_ring_hom {X M : Type*}
    [TopologicalSpace X] [Ring M] [TopologicalSpace M] [IsTopologicalRing M]
    (σ : X → X) (hσ : ∀ x, σ (σ x) = x) (τ : M ≃+* M) :
    quotient_continuous_subring σ hσ τ →+* involution_invariant_continuous_subring σ τ where
  toFun f := ⟨f.1.comp ⟨involutiveQuotientMap σ hσ, involutiveQuotientMap_continuous σ hσ⟩,
    ⟨fun x => f.2 (involutiveQuotientMap σ hσ x),
     fun x => congrArg f.1 (involutiveQuotientMap_involution σ hσ x)⟩⟩
  map_one' := by ext x; rfl
  map_mul' f g := by ext x; rfl
  map_zero' := by ext x; rfl
  map_add' f g := by ext x; rfl

/-- Linear submodule of `σ`-invariant `V`-valued fields on `X`. -/
def z2_invariant_fields {X V : Type*} [AddCommGroup V] [Module ℝ V] (σ : X → X) :
    Submodule ℝ (X → V) where
  carrier := {f | ∀ x, f (σ x) = f x}
  zero_mem' := fun _ => rfl
  add_mem' := fun hf hg x => congrArg₂ (· + ·) (hf x) (hg x)
  smul_mem' := fun c _ hf x => congrArg (c • ·) (hf x)

/-- Linear equivalence `(X / ⟨σ⟩ → V) ≃ₗ[ℝ] z2_invariant_fields σ`. -/
def z2_invariant_fields_equiv {X V : Type*} [AddCommGroup V] [Module ℝ V]
    (σ : X → X) (hσ : ∀ x, σ (σ x) = x) :
    (InvolutiveQuotient σ hσ → V) ≃ₗ[ℝ] z2_invariant_fields (V := V) σ where
  toFun f := ⟨fun x => f (involutiveQuotientMap σ hσ x),
    fun x => congrArg f (involutiveQuotientMap_involution σ hσ x)⟩
  invFun f := Quotient.lift (f : X → V) (by
    intro x y h
    rcases h with rfl | rfl
    · rfl
    · exact (f.property x).symm)
  left_inv f := by
    funext q
    refine Quotient.inductionOn q fun _ => rfl
  right_inv f := by
    apply Subtype.ext
    rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Descent of a `σ`-invariant-preserving linear endomorphism on `X → V` to `X / ⟨σ⟩ → V`. -/
def z2_quotient_operator {X V : Type*} [AddCommGroup V] [Module ℝ V]
    (σ : X → X) (hσ : ∀ x, σ (σ x) = x)
    (T : Module.End ℝ (X → V))
    (hpres : ∀ f : z2_invariant_fields (V := V) σ, T f ∈ z2_invariant_fields σ) :
    Module.End ℝ (InvolutiveQuotient σ hσ → V) :=
  (z2_invariant_fields_equiv σ hσ).symm.conjAlgEquiv ℝ
    (T.restrict (fun f hf => hpres ⟨f, hf⟩))

/-- Uniqueness of the descended `ℤ₂`-quotient operator. -/
theorem z2_quotient_operator_unique {X V : Type*} [AddCommGroup V] [Module ℝ V]
    (σ : X → X) (hσ : ∀ x, σ (σ x) = x)
    (T : Module.End ℝ (X → V))
    (hpres : ∀ f : z2_invariant_fields (V := V) σ, T f ∈ z2_invariant_fields σ)
    (cand : Module.End ℝ (InvolutiveQuotient σ hσ → V))
    (heval : ∀ f x, cand f (involutiveQuotientMap σ hσ x) =
      T (fun y => f (involutiveQuotientMap σ hσ y)) x) :
    cand = z2_quotient_operator σ hσ T hpres := by
  ext f q
  refine Quotient.inductionOn q fun x => ?_
  exact heval f x

/-- Nilpotency `T² = 0` descends to `(z2_quotient_operator T)² = 0`. -/
theorem z2_quotient_operator_sq_zero {X V : Type*} [AddCommGroup V] [Module ℝ V]
    (σ : X → X) (hσ : ∀ x, σ (σ x) = x)
    (T : Module.End ℝ (X → V))
    (hpres : ∀ f : z2_invariant_fields (V := V) σ, T f ∈ z2_invariant_fields σ)
    (hsq : T * T = 0) :
    z2_quotient_operator σ hσ T hpres * z2_quotient_operator σ hσ T hpres = 0 := by
  unfold z2_quotient_operator
  rw [← map_mul]
  have hres : T.restrict (fun f hf => hpres ⟨f, hf⟩) *
      T.restrict (fun f hf => hpres ⟨f, hf⟩) = 0 := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    exact LinearMap.congr_fun hsq (f : X → V)
  rw [hres, map_zero]

end InvolutiveZ2QuotientDescent

section TwistedCommutants

/-- Product of two `α`-twisted commutant elements lies in the ordinary commutant. -/
theorem twisted_mul_twisted_mem_ordinary {R : Type*} [Ring R]
    (S : Set R) (α : R ≃+* R)
    (hα : ∀ a, α (α a) = a) (hS : ∀ a ∈ S, α a ∈ S)
    {x y : R} (hx : x ∈ twistedCommutant S α) (hy : y ∈ twistedCommutant S α) :
    x * y ∈ ordinaryCommutant S :=
  InfoGeometry.Canonical.KleinPlabicBipartiteCPTTwistUnification.twisted_mul_twisted_mem_ordinary
    S α hα hS hx hy

/-- Left multiplication by an ordinary-commutant element preserves the `α`-twisted commutant. -/
theorem ordinary_mul_twisted_mem_twisted {R : Type*} [Ring R]
    (S : Set R) (α : R ≃+* R) (hS : ∀ a ∈ S, α a ∈ S)
    {x y : R} (hx : x ∈ ordinaryCommutant S) (hy : y ∈ twistedCommutant S α) :
    x * y ∈ twistedCommutant S α :=
  InfoGeometry.Canonical.KleinPlabicBipartiteCPTTwistUnification.ordinary_mul_twisted_mem_twisted
    S α hS hx hy

/-- Right multiplication by an ordinary-commutant element preserves the `α`-twisted commutant. -/
theorem twisted_mul_ordinary_mem_twisted {R : Type*} [Ring R]
    (S : Set R) (α : R ≃+* R)
    {x y : R} (hx : x ∈ twistedCommutant S α) (hy : y ∈ ordinaryCommutant S) :
    x * y ∈ twistedCommutant S α :=
  InfoGeometry.Canonical.KleinPlabicBipartiteCPTTwistUnification.twisted_mul_ordinary_mem_twisted
    S α hx hy

/-- Conjugation ring automorphism by an involutive element `U * U = 1`. -/
def involution_conj_aut {R : Type*} [Ring R] (U : R) (hU : U * U = 1) : R ≃+* R :=
  involutionConjAut U hU

/-- Signed `4 × 4` bipartite Kasteleyn adjacency matrix on the 4-cycle. -/
noncomputable def bipartite_signed_adjacency_mat : Matrix (Fin 4) (Fin 4) ℝ :=
  kasteleynDiracMat

/-- Pure-math `ℤ₂`-twisted bipartite operator unification on the signed 4-cycle. -/
theorem z2_twisted_bipartite_unification :
    bipartiteChiralityMat * bipartiteChiralityMat = 1 ∧
    bipartiteChiralityMat * bipartite_signed_adjacency_mat +
      bipartite_signed_adjacency_mat * bipartiteChiralityMat = 0 ∧
    bipartite_signed_adjacency_mat * bipartite_signed_adjacency_mat =
      (2 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) ∧
    bipartite_signed_adjacency_mat ∈ twistedCommutant ({bipartiteChiralityMat} : Set _) kleinSeamConjAut ∧
    (bipartite_signed_adjacency_mat * bipartite_signed_adjacency_mat) ∈
      ordinaryCommutant ({bipartiteChiralityMat} : Set _) := by
  refine ⟨bipartiteChiralityMat_sq, add_eq_zero_iff_eq_neg.mpr kasteleynDirac_anticommutes_chirality,
    kasteleynDirac_sq_eq_two_one, kasteleynDirac_mem_klein_twistedCommutant,
    kasteleynDirac_sq_mem_ordinaryCommutant⟩

end TwistedCommutants

section SplitUnimodularLattices

open InfoGeometry.Algebraic.GeneralizedNarainLattice

/-- Pure-math predicate for symmetric nondegenerate integer Gram matrices. -/
def IsSymmetricNondegenerateIntGram {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  Gᵀ = G ∧ G.det ≠ 0

/-- Pure-math predicate for even unimodular symmetric integer Gram matrices. -/
def IsEvenUnimodularIntGram {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  Gᵀ = G ∧ (G.det = 1 ∨ G.det = -1) ∧ ∀ i : Fin n, (2 : ℤ) ∣ G i i

/-- Any symmetric integer Gram matrix with even diagonal has an even integer quadratic form. -/
theorem even_quad_form_of_symm_even_diag {n : ℕ} {G : Matrix (Fin n) (Fin n) ℤ}
    (hG : IsEvenUnimodularIntGram G) (x : Fin n → ℤ) :
    (2 : ℤ) ∣ dotProduct x (G *ᵥ x) :=
  even_quadForm_of_evenDiag ⟨hG.1, hG.2.1, hG.2.2⟩ x

/-- Balanced `2r`-dimensional split chamber Gram matrix `rank2rSuperGram r choices`. -/
def balanced_split_gram (r : ℕ) (choices : Fin r → Fin 6) :
    Matrix (Fin (r * 2)) (Fin (r * 2)) ℤ :=
  rank2rSuperGram r choices

/-- Every balanced split chamber Gram matrix is even unimodular. -/
theorem balanced_split_gram_even_unimodular (r : ℕ) (choices : Fin r → Fin 6) :
    IsEvenUnimodularIntGram (balanced_split_gram r choices) := by
  have h := rank2rSuperGram_isEvenUnimodular r choices
  exact ⟨h.1, h.2.1, h.2.2⟩

/-- Unbalanced `3r`-dimensional split chamber Gram matrix `rank3rSuperGram r s`. -/
def unbalanced_split_gram (r : ℕ) (s : Fin r → Bool × Fin 3) :
    Matrix (Fin (r * 3)) (Fin (r * 3)) ℤ :=
  rank3rSuperGram r s

/-- Every unbalanced split chamber Gram matrix has `|det| = 1` (odd unimodular). -/
theorem unbalanced_split_gram_det_abs_one (r : ℕ) (s : Fin r → Bool × Fin 3) :
    ((unbalanced_split_gram r s).det = 1 ∨ (unbalanced_split_gram r s).det = -1) ∧
    Int.natAbs (unbalanced_split_gram r s).det = 1 :=
  rank3rSuperGram_det_abs_one r s

/-- Explicit non-commutativity witness on `M₂(ℤ)` (T16). -/
theorem mat2_int_noncomm :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℤ, A * B ≠ B * A := by
  simpa using matrix2rZ_mul_noncomm (r := 1) (by decide)

end SplitUnimodularLattices

end Archetype7

/-!
## Archetype 8b (New): Modular CRT Matrix Multiplication (`MathArchetypes.OzakiIIModularGEMM`)
-/
namespace OzakiIIModularGEMM

open scoped BigOperators Matrix
open InfoGeometry.Canonical.OzakiIICRTExactness
open InfoGeometry.Canonical.OzakiISliceExactness

/-- Symmetric modular reduction `smod a m ∈ (-m/2, m/2]` for `m > 0`. -/
def smod (a : ℤ) (m : ℕ) : ℤ :=
  if m = 0 then a
  else symmetricCenter m (a % (m : ℤ))

/-- `smod a m ≡ a [ZMOD m]` for `0 < m`. -/
theorem smod_modEq (a : ℤ) {m : ℕ} (hm : 0 < m) :
    smod a m ≡ a [ZMOD (m : ℤ)] := by
  have hm0 : m ≠ 0 := Nat.ne_of_gt hm
  simp only [smod, hm0, ↓reduceIte]
  exact (symmetricCenter_modEq m (a % (m : ℤ))).trans (Int.mod_modEq a (m : ℤ))

/-- Symmetric interval bounds `-(m : ℤ) < 2 * smod a m ≤ (m : ℤ)` for `0 < m`. -/
theorem smod_bounds (a : ℤ) {m : ℕ} (hm : 0 < m) :
    -(m : ℤ) < 2 * smod a m ∧ 2 * smod a m ≤ (m : ℤ) := by
  have hm0 : m ≠ 0 := Nat.ne_of_gt hm
  have hmZ : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  simp only [smod, hm0, ↓reduceIte]
  exact symmetricCenter_range (Int.emod_nonneg a hmZ.ne') (Int.emod_lt_of_pos a hmZ)

/-- Unique symmetric CRT recovery (Eq. 14–15):
if `C ∈ (-m/2, m/2]` and `a ≡ C [ZMOD m]`, then `smod a m = C`. -/
theorem smod_eq_of_modEq (C : ℤ) {m : ℕ} (hm : 0 < m)
    (hC : -(m : ℤ) < 2 * C ∧ 2 * C ≤ (m : ℤ)) (a : ℤ) (ha : a ≡ C [ZMOD (m : ℤ)]) :
    smod a m = C := by
  have hmZ : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  have hs := smod_bounds a hm
  have hcongr : smod a m ≡ C [ZMOD (m : ℤ)] := (smod_modEq a hm).trans ha
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hcongr.symm
  have hdiff_lt : |smod a m - C| < (m : ℤ) := by
    rw [abs_lt]
    constructor <;> linarith [hs.1, hs.2, hC.1, hC.2]
  have hk0 : k = 0 := by
    by_contra hne
    have habs : 1 ≤ |k| := Int.one_le_abs hne
    have hge : (m : ℤ) ≤ |smod a m - C| := by
      rw [hk, abs_mul, abs_of_pos hmZ]
      nlinarith
    linarith
  rw [hk0, mul_zero] at hk
  linarith

/-- Signed `INT8` (`[-127, 127]`) dot products of length `q < 2¹⁷` never overflow `INT32`. -/
theorem int8_dotProduct_no_int32_overflow (q : ℕ) (hq : q < 2 ^ 17)
    (a b : Fin q → ℤ) (ha : ∀ i, |a i| ≤ 127) (hb : ∀ i, |b i| ≤ 127) :
    |∑ i : Fin q, a i * b i| < 2 ^ 31 :=
  ozaki1_int8_sym127_no_overflow q (Nat.le_of_lt hq) a b ha hb

/-- Per-modulus CRT matrix-product congruence (Eq. 9 & 13):
reducing matrix entries modulo `M` preserves every entry of `A * B` modulo `M`. -/
theorem crt_matrix_entry_modEq {m_dim k_dim n_dim : ℕ} (M : ℕ)
    (A : Matrix (Fin m_dim) (Fin k_dim) ℤ)
    (B : Matrix (Fin k_dim) (Fin n_dim) ℤ)
    (A_mod : Matrix (Fin m_dim) (Fin k_dim) ℤ)
    (B_mod : Matrix (Fin k_dim) (Fin n_dim) ℤ)
    (hA : ∀ i t, A_mod i t ≡ A i t [ZMOD (M : ℤ)])
    (hB : ∀ t j, B_mod t j ≡ B t j [ZMOD (M : ℤ)])
    (i : Fin m_dim) (j : Fin n_dim) :
    (A_mod * B_mod) i j ≡ (A * B) i j [ZMOD (M : ℤ)] := by
  simp only [Matrix.mul_apply]
  apply Int.ModEq.sum
  intro t _
  exact (hA i t).mul (hB t j)

end OzakiIIModularGEMM

/-!
## Archetype 8: Exact Radix/CRT Arithmetic (8a vs 8b) & Hyperpower Matrix-Polynomial Identities (8c)
-/
namespace Archetype8

open scoped BigOperators Matrix
open InfoGeometry.Canonical.OzakiISliceExactness
open InfoGeometry.Canonical.OzakiIICRTExactness
open InfoGeometry.Singular.OzakiCrtDotProductExact
open InfoGeometry.Algebraic.GoldstoneThoulessValatinDrazin
open InfoGeometry.Algebraic.OzakiHyperpowerDrazin
open InfoGeometry.Algebraic.ThoulessValatinStaticSoftMode

section SubLane8a_DyadicRadixSplitting

/-- Signed integer dot-product bound `|∑ a_i b_i| ≤ K * B²`. -/
theorem radix_slice_dot_product_bound (K : ℕ) (B : ℤ) (hB : 0 ≤ B)
    (a b : Fin K → ℤ) (ha : ∀ i, |a i| ≤ B) (hb : ∀ i, |b i| ≤ B) :
    |∑ i : Fin K, a i * b i| ≤ (K : ℤ) * B ^ 2 :=
  ozaki1_dot_product_bound K B hB a b ha hb

/-- Exact bit-width accumulation criterion `K ≤ 2^r`, `2b + r ≤ p_acc`. -/
theorem radix_bitwidth_exact_accumulation (K r b p_acc : ℕ)
    (hK : K ≤ 2 ^ r) (hw : 2 * b + r ≤ p_acc)
    (a b_s : Fin K → ℤ)
    (ha : ∀ i, |a i| ≤ (2 : ℤ) ^ b) (hb : ∀ i, |b_s i| ≤ (2 : ℤ) ^ b) :
    |∑ i : Fin K, a i * b_s i| ≤ (2 : ℤ) ^ p_acc :=
  ozaki1_bitwidth_exact_accumulation K r b p_acc hK hw a b_s ha hb

/-- Exact bilinear expansion over `S` radix slices. -/
theorem radix_slice_dot_product_exact (K S b : ℕ) (a b_s : Fin S → Fin K → ℤ) :
    (∑ i : Fin K,
      (∑ p : Fin S, (a p i : ℝ) * (2 : ℝ) ^ (-((b * p.val : ℕ) : ℤ))) *
      (∑ q : Fin S, (b_s q i : ℝ) * (2 : ℝ) ^ (-((b * q.val : ℕ) : ℤ)))) =
      ∑ p : Fin S, ∑ q : Fin S,
        (2 : ℝ) ^ (-((b * (p.val + q.val) : ℕ) : ℤ)) *
          ((∑ i : Fin K, a p i * b_s q i : ℤ) : ℝ) :=
  ozaki1_slice_dot_product_exact K S b a b_s

/-- Quadratic triangular pair count `count * 2 = S * (S + 1)` for `p + q < S`. -/
theorem radix_triangular_pair_count (S : ℕ) :
    ((Finset.univ.filter fun pq : Fin S × Fin S => pq.1.val + pq.2.val < S).card) * 2 =
      S * (S + 1) :=
  ozaki1_triangular_pair_count S

/-- Upper-triangle tail truncation error bound `S² K B² 2^{-(b S)}`. -/
theorem radix_triangular_truncation_error (K S b : ℕ) (B : ℤ) (hB : 0 ≤ B)
    (a b_s : Fin S → Fin K → ℤ)
    (ha : ∀ p i, |a p i| ≤ B) (hb : ∀ q i, |b_s q i| ≤ B) :
    |∑ p : Fin S, ∑ q : Fin S,
      if S ≤ p.val + q.val then
        (2 : ℝ) ^ (-((b * (p.val + q.val) : ℕ) : ℤ)) *
          ((∑ i : Fin K, a p i * b_s q i : ℤ) : ℝ)
      else 0| ≤
      (S : ℝ) ^ 2 * ((K : ℝ) * (B : ℝ) ^ 2 * (2 : ℝ) ^ (-((b * S : ℕ) : ℤ))) :=
  ozaki1_triangular_truncation_error K S b B hB a b_s ha hb

/-- Validity of the 16-modulus pairwise-coprime CRT table (`2¹²⁵ < ∏ m_r < 2¹²⁸`). -/
theorem crt_moduli_table16_valid :
    (∀ m ∈ gb10Moduli16, 0 < m) ∧
    gb10Moduli16.Pairwise Nat.Coprime ∧
    (2 ^ 125 : ℤ) < (gb10Moduli16.prod : ℤ) ∧
    (gb10Moduli16.prod : ℤ) < 2 ^ 128 :=
  ⟨gb10Moduli16_pos, gb10Moduli16_pairwise_coprime,
   gb10Moduli16_prod_gt_two_pow_125, gb10Moduli16_prod_lt_two_pow_128⟩

end SubLane8a_DyadicRadixSplitting

section SubLane8b_SingleScalingCRT

/-- `INT32` accumulator bound `|∑ a_i b_i| ≤ 64 * 128²` for `K ≤ 64`. -/
theorem int32_dot_product_no_overflow (K : ℕ) (hK : K ≤ 64)
    (a b : Fin K → ℤ) (ha : ∀ i, |a i| ≤ 128) (hb : ∀ i, |b i| ≤ 128) :
    |∑ i : Fin K, a i * b i| ≤ 64 * 128 ^ 2 :=
  InfoGeometry.Canonical.OzakiIICRTExactness.int32_dot_product_no_overflow K hK a b ha hb

/-- Strict `INT32` non-overflow `< 2³¹` for `K ≤ 64` signed 8-bit operands. -/
theorem int32_dot_product_lt_two_pow_31 (K : ℕ) (hK : K ≤ 64)
    (a b : Fin K → ℤ) (ha : ∀ i, |a i| ≤ 128) (hb : ∀ i, |b i| ≤ 128) :
    |∑ i : Fin K, a i * b i| < 2 ^ 31 :=
  InfoGeometry.Canonical.OzakiIICRTExactness.int32_dot_product_lt_two_pow_31 K hK a b ha hb

/-- Symmetric-residue uniqueness `C_hat = C` when `2 |C| < M` and `C_hat ∈ (-M/2, M/2]`. -/
theorem crt_symmetric_exact_recovery (C C_hat M : ℤ) (hM : 0 < M)
    (h_bound : 2 * |C| < M) (h_range : -M < 2 * C_hat ∧ 2 * C_hat ≤ M)
    (h_congr : C_hat ≡ C [ZMOD M]) :
    C_hat = C :=
  ozaki_ii_crt_exact_recovery C C_hat M hM h_bound h_range h_congr

/-- Constructive Garner mixed-radix CRT reconstruction. -/
abbrev garner_reconstruct := @garnerReconstruct

/-- Exact Garner CRT recovery for any pairwise-coprime positive moduli list `ms`. -/
theorem garner_exact_recovery (ms : List ℕ)
    (hms_pos : ∀ m ∈ ms, 0 < m) (hms_cop : ms.Pairwise Nat.Coprime)
    (C : ℤ) (h_bound : 2 * |C| < (ms.prod : ℤ)) :
    symmetricCenter ms.prod (garner_reconstruct ms (ms.map fun m => C % (m : ℤ))) = C :=
  ozaki_ii_garner_exact_recovery ms hms_pos hms_cop C h_bound

/-- Validity of the 15-modulus pairwise-coprime CRT table (`2¹¹⁴ < ∏ m_r`). -/
theorem crt_moduli_table15_valid :
    (∀ m ∈ gb10Moduli15, 0 < m) ∧
    gb10Moduli15.Pairwise Nat.Coprime ∧
    (2 ^ 114 : ℤ) < (gb10Moduli15.prod : ℤ) :=
  ⟨gb10Moduli15_pos, gb10Moduli15_pairwise_coprime, gb10Moduli15_prod_gt_two_pow_114⟩

/-- CRT symmetric-interval uniqueness for `X, Y ∈ [-B, B]` with `2 B < M`. -/
theorem crt_interval_uniqueness (X Y M B : ℤ)
    (hX_lower : -B ≤ X) (hX_upper : X ≤ B)
    (hY_lower : -B ≤ Y) (hY_upper : Y ≤ B)
    (hM_capacity : 2 * B < M) (hcrt : X ≡ Y [ZMOD M]) :
    X = Y :=
  crt_exact_integer_recovery X Y M B hX_lower hX_upper hY_lower hY_upper hM_capacity hcrt

/-- Finite integer dot-product bound `|∑ a_t b_t| ≤ |s| * A_max * B_max`. -/
theorem finite_dot_product_abs_bound {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (a b : ι → ℤ) (A_max B_max : ℤ) (hA0 : 0 ≤ A_max) (hB0 : 0 ≤ B_max)
    (ha : ∀ t ∈ s, |a t| ≤ A_max) (hb : ∀ t ∈ s, |b t| ≤ B_max) :
    |∑ t ∈ s, a t * b t| ≤ (s.card : ℤ) * A_max * B_max :=
  abs_sum_mul_le s a b A_max B_max hA0 hB0 ha hb

/-- Per-modulus dot-product congruence under factor reduction `mod m`. -/
theorem dot_product_mod_congruence {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (a b : ι → ℤ) (m : ℤ) :
    (∑ t ∈ s, (a t % m) * (b t % m)) ≡ (∑ t ∈ s, a t * b t) [ZMOD m] :=
  sum_mul_modEq_mod s a b m

/-- Exact CRT dot-product recovery from per-modulus reduced inner products. -/
theorem crt_dot_product_exact {ι : Type*} [DecidableEq ι]
    (K : ℕ) (I : Finset ι) (m : ι → ℤ) (a b : Fin K → ℤ) (Y A_max B_max : ℤ)
    (hA0 : 0 ≤ A_max) (hB0 : 0 ≤ B_max)
    (ha : ∀ t : Fin K, |a t| ≤ A_max) (hb : ∀ t : Fin K, |b t| ≤ B_max)
    (hpair : (I : Set ι).Pairwise (fun i j => IsCoprime (m i) (m j)))
    (hY : |Y| ≤ (K : ℤ) * A_max * B_max)
    (hM : 2 * ((K : ℤ) * A_max * B_max) < ∏ i ∈ I, m i)
    (hmod : ∀ i ∈ I, (∑ t : Fin K, (a t % m i) * (b t % m i)) ≡ Y [ZMOD m i]) :
    ∑ t : Fin K, a t * b t = Y :=
  ozaki_crt_dot_product_exact K I m a b Y A_max B_max hA0 hB0 ha hb hpair hY hM hmod

/-- Exact Garner dot-product recovery from per-modulus reduced inner products. -/
theorem garner_dot_product_exact (K : ℕ) (ms : List ℕ) (a b : Fin K → ℤ) (A_max B_max : ℤ)
    (hms_pos : ∀ m ∈ ms, 0 < m) (hms_cop : ms.Pairwise Nat.Coprime)
    (hA0 : 0 ≤ A_max) (hB0 : 0 ≤ B_max)
    (ha : ∀ t : Fin K, |a t| ≤ A_max) (hb : ∀ t : Fin K, |b t| ≤ B_max)
    (hM : 2 * ((K : ℤ) * A_max * B_max) < (ms.prod : ℤ)) :
    symmetricCenter ms.prod
        (garner_reconstruct ms
          (ms.map fun (m : ℕ) => (∑ t : Fin K, (a t % (m : ℤ)) * (b t % (m : ℤ))) % (m : ℤ))) =
      ∑ t : Fin K, a t * b t :=
  ozaki_ii_dot_product_garner_exact K ms a b A_max B_max hms_pos hms_cop hA0 hB0 ha hb hM

end SubLane8b_SingleScalingCRT

section SubLane8c_HyperpowerIdentities

/-- Single `p`-th order hyperpower step `X * ∑_{j < p} (1 - M * X)^j`. -/
abbrev hyperpower_step {R : Type*} [Ring R] := @hyperpowerStep R _

/-- `m`-fold `p`-th order hyperpower iteration. -/
abbrev hyperpower_iter {R : Type*} [Ring R] := @hyperpowerIter R _

/-- Order-2 hyperpower step coincides with Newton–Schulz `X (2 - a X)`. -/
theorem hyperpower_step_order2 {R : Type*} [Ring R] (a x : R) :
    hyperpower_step 2 a x =
      InfoGeometry.OperatorAlgebra.NewtonSchulzClineDrazinBridge.nsStep a x :=
  hyperpowerStep_two_eq_nsStep a x

/-- Order-3 hyperpower step coincides with cubic hyperpower `hyperpower3Step`. -/
theorem hyperpower_step_order3 {R : Type*} [Ring R] (a x : R) :
    hyperpower_step 3 a x =
      InfoGeometry.Singular.SchulzMoorePenroseDrazin.hyperpower3Step a x :=
  hyperpowerStep_three_eq_hyperpower3Step a x

/-- Left residual decays as the `p`-th power under one hyperpower step. -/
theorem hyperpower_step_left_residual_pow {R : Type*} [Ring R] (p : ℕ) (a x : R) :
    1 - hyperpower_step p a x * a = (1 - x * a) ^ p :=
  hyperpowerStep_left_residual_pow p a x

/-- Right residual decays as `(p ^ m)` after `m` hyperpower steps. -/
theorem hyperpower_iter_right_residual_pow {R : Type*} [Ring R] (p : ℕ) (a x₀ : R) (m : ℕ) :
    1 - a * hyperpower_iter p a x₀ m = (1 - a * x₀) ^ (p ^ m) :=
  InfoGeometry.Algebraic.OzakiHyperpowerDrazin.hyperpowerIter_residual_pow p a x₀ m

/-- Left residual decays as `(p ^ m)` after `m` hyperpower steps. -/
theorem hyperpower_iter_left_residual_pow {R : Type*} [Ring R] (p : ℕ) (a x₀ : R) (m : ℕ) :
    1 - hyperpower_iter p a x₀ m * a = (1 - x₀ * a) ^ (p ^ m) :=
  hyperpowerIter_left_residual_pow p a x₀ m

/-- Right annihilator invariance `x₀ q = 0 → hyperpower_iter p a x₀ m * q = 0`. -/
theorem hyperpower_iter_right_annihilator {R : Type*} [Ring R] (p : ℕ) (a x₀ q : R)
    (hxq : x₀ * q = 0) (m : ℕ) :
    hyperpower_iter p a x₀ m * q = 0 :=
  InfoGeometry.Algebraic.OzakiHyperpowerDrazin.hyperpowerIter_right_annihilator p a x₀ q hxq m

/-- Left annihilator invariance `q x₀ = 0 → q * hyperpower_iter p a x₀ m = 0`. -/
theorem hyperpower_iter_left_annihilator {R : Type*} [Ring R] (p : ℕ) (a x₀ q : R)
    (hqx : q * x₀ = 0) (m : ℕ) :
    q * hyperpower_iter p a x₀ m = 0 :=
  InfoGeometry.Algebraic.OzakiHyperpowerDrazin.hyperpowerIter_left_annihilator p a x₀ q hqx m

/-- Core-projected residual decay `P - a * X_m = (P - a * X_0)^(p^m)`. -/
theorem hyperpower_iter_core_residual_pow {R : Type*} [Ring R] (p : ℕ) (hp : 1 ≤ p)
    {a x₀ P : R} (hP_idem : P * P = P) (hPA : P * a = a * P)
    (hPX : P * x₀ = x₀) (hXP : x₀ * P = x₀) (m : ℕ) :
    P - a * hyperpower_iter p a x₀ m = (P - a * x₀) ^ (p ^ m) :=
  InfoGeometry.Algebraic.OzakiHyperpowerDrazin.hyperpowerIter_core_residual_pow
    p hp hP_idem hPA hPX hXP m

/-- Hyperpower iteration annihilates the Drazin radical projector `Q_rad`. -/
theorem hyperpower_iter_annihilates_radical {𝕜 : Type*} [CommRing 𝕜] {V : Type*}
    [AddCommGroup V] [Module 𝕜 V] (D : Index2Drazin 𝕜 V) (p : ℕ)
    {X₀ : Module.End 𝕜 V} (hX₀ : X₀.comp D.Qrad = 0) (m : ℕ) :
    (hyperpower_iter p D.M X₀ m).comp D.Qrad = 0 :=
  hyperpowerIter_comp_Qrad_eq_zero D p hX₀ m

/-- Hyperpower iteration preserves the Drazin core projector `P_core`. -/
theorem hyperpower_iter_preserves_core {𝕜 : Type*} [CommRing 𝕜] {V : Type*}
    [AddCommGroup V] [Module 𝕜 V] (D : Index2Drazin 𝕜 V) (p : ℕ)
    {X₀ : Module.End 𝕜 V} (hX₀ : X₀.comp D.Qrad = 0) (m : ℕ) :
    (hyperpower_iter p D.M X₀ m).comp D.Pcore = hyperpower_iter p D.M X₀ m :=
  hyperpowerIter_comp_Pcore_eq_self D p hX₀ m

end SubLane8c_HyperpowerIdentities

end Archetype8

/-!
## Order-3 Hessian Curvature & Jordan Triple Geometry (`MathArchetypes.HessianCurvatureJordan`)
-/
namespace HessianCurvatureJordan

export InfoGeometry.PureMath.HessianCurvatureJordan
  ( skewnessTensorRaw
    skewnessTensor
    skewness_tensor_def
    skewness_tensor_symm_12
    skewness_tensor_symm_23
    skewness_tensor_symm_13
    skewness_tensor_totally_symmetric
    skewness_tensor_add_left
    skewness_tensor_smul_left
    skewness_tensor_add_mid
    skewness_tensor_smul_mid
    skewness_tensor_add_right
    skewness_tensor_smul_right
    skewness_tensor_self_eq_third_deriv_phi
    skewnessCLM
    skewness_clm_apply
    has_fderiv_at_dikin_metric
    has_deriv_at_dikin_metric
    has_deriv_at_dikin_metric_spd
    spdInvSymm
    spd_inv_symm_val
    tTensorMat
    tTensor
    t_tensor_val
    t_tensor_comm
    t_tensor_add_left
    t_tensor_add_right
    t_tensor_smul_left
    t_tensor_smul_right
    t_tensor_at_one_eq_neg_two_jordan
    dikin_metric_t_tensor_eq_skewness
    spdDualConnectionManifold
    spd_dual_conn_nabla_e
    spd_dual_conn_nabla_m
    spd_dual_conn_alpha
    spd_dual_conn_levi_civita
    spd_dual_conn_amari_cubic_form
    tTensorEnd
    t_tensor_end_apply
    tTensorLinear
    t_tensor_linear_apply
    tTensorInvDerivCLM
    t_tensor_inv_deriv_clm_apply
    has_fderiv_at_t_tensor_inv
    gammaAlphaMat
    gammaAlphaDerivMat
    gamma_alpha_deriv_mat_eq
    gammaAlphaDeriv
    twistedCommMat
    cartanTripleMat
    cartanTriple
    cartan_triple_val
    end_comm_t_tensor_eq_cartan_triple
    symmMatLieTripleSystem
    alphaRiemannCurvatureApply
    alpha_riemann_curvature_apply_eq
    alphaRiemannCurvature
    alpha_riemann_curvature_apply
    alpha_riemann_curvature_eq
    nabla_plus_one_flat
    nabla_minus_one_flat
    levi_civita_curvature_eq_shima_koszul
    spdCurvaturePacket
    spd_curvature_packet_dual_flat
    spd_curvature_packet_difference_eq_dual_manifold
    spd_curvature_packet_shima_koszul_bridge
    riemannCurvature
    riemann_curvature_eq_cartan_triple
    riemann_curvature_skew
    first_bianchi_identity
    glCongrSymm
    gl_congr_symm_val
    glCongrSPD
    gl_congr_spd_mat
    gl_congr_spd_inv
    skewness_tensor_gl_congr_invariant
    t_tensor_gl_congr_equivariant
    cartan_triple_gl_congr_equivariant
    riemann_curvature_gl_congr_equivariant
    dikin_metric_gl_congr_invariant
    frobeniusNormSq
    frobenius_norm_sq_eq_trace_transpose_mul
    frobenius_norm_sq_nonneg
    frobenius_norm_sq_eq_zero_iff
    sectional_curvature_at_identity_trace
    sectional_curvature_at_identity_frobenius
    sectional_curvature_at_identity_nonpos
    sectional_curvature_spd_nonpos
    sectional_curvature_strict_neg_witness_mat2
    mat2_real_noncomm_witness
    matrix_n_real_noncomm_witness )

section ErlangenCompatibilityAliases

open InfoGeometry.Jordan
open InfoGeometry.PureMath.SymmetricConeCayleyLegendre
open InfoGeometry.PureMath.HessianCurvatureJordan

/-- Negated Jordan / Amari `(1, 2)` difference tensor `T_X(U, V) = -(U X⁻¹ V + V X⁻¹ U)`
on `SymmMat n` at `X : SPD n`.
- Bucket 1/2: finite-dimensional algebraic/Jordan identity on `SymmMat n` and `SPD n`.
- Bucket 3 quarantine: no infinite-dimensional manifold or analytic limit is asserted. -/
noncomputable def jordanNeg {n : ℕ} (X : SPD n) (U V : SymmMat n) : SymmMat n :=
  tTensor (spdInvSymm X) U V

/-- Matrix Lie bracket `[A, B] = A B - B A` on `Matrix (Fin n) (Fin n) ℝ`. -/
noncomputable def lieBracket {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  A * B - B * A

/-- Shima–Koszul commutator of `jordanNeg X` coincides with the Cartan Lie triple product
`[[U, V]_{X⁻¹}, W]_{X⁻¹}` on `SymmMat n`. -/
theorem shima_commutator_eq_lieTriple {n : ℕ} (X : SPD n) (U V W : SymmMat n) :
    jordanNeg X U (jordanNeg X V W) - jordanNeg X V (jordanNeg X U W) =
      cartanTriple (spdInvSymm X) U V W :=
  end_comm_t_tensor_eq_cartan_triple (spdInvSymm X) U V W

/-- First Bianchi identity for the Shima–Koszul Riemann curvature tensor on `SPD n`. -/
theorem shima_first_bianchi {n : ℕ} (X : SPD n) (U V W : SymmMat n) :
    riemannCurvature X U V W + riemannCurvature X V W U + riemannCurvature X W U V = 0 :=
  first_bianchi_identity X U V W

/-- `GL(n, ℝ)`-congruence equivariance of `jordanNeg`:
`T_{g X gᵀ}(g U gᵀ, g V gᵀ) = g T_X(U, V) gᵀ`. -/
theorem jordanNeg_congruence {n : ℕ} (g : GL (Fin n) ℝ) (X : SPD n) (U V : SymmMat n) :
    jordanNeg (glCongrSPD g X) (glCongrSymm g U) (glCongrSymm g V) =
      glCongrSymm g (jordanNeg X U V) :=
  t_tensor_gl_congr_equivariant g X U V

/-- `GL(n, ℝ)`-congruence equivariance of the Shima–Koszul Riemann curvature tensor:
`R_{g X gᵀ}(g U gᵀ, g V gᵀ)(g W gᵀ) = g R_X(U, V)W gᵀ`. -/
theorem shima_curvature_congruence {n : ℕ} (g : GL (Fin n) ℝ) (X : SPD n)
    (U V W : SymmMat n) :
    riemannCurvature (glCongrSPD g X)
        (glCongrSymm g U) (glCongrSymm g V) (glCongrSymm g W) =
      glCongrSymm g (riemannCurvature X U V W) :=
  riemann_curvature_gl_congr_equivariant g X U V W

/-- At the identity `I : SPD n`, the sectional curvature inner product equals
`-(1/4) ‖[U, V]‖_F²` and is non-positive for all symmetric tangents `U, V : SymmMat n`. -/
theorem sym_sectional_curvature_eq_and_nonpos {n : ℕ} (U V : SymmMat n) :
    coneHessianMetric 1 (SPD.identity n)
        (riemannCurvature (SPD.identity n) U V V).1 U.1 =
      -(1 / 4 : ℝ) * frobeniusNormSq (lieBracket U.1 V.1) ∧
    coneHessianMetric 1 (SPD.identity n)
        (riemannCurvature (SPD.identity n) U V V).1 U.1 ≤ 0 :=
  ⟨sectional_curvature_at_identity_frobenius U V,
    sectional_curvature_at_identity_nonpos U V⟩

end ErlangenCompatibilityAliases

end HessianCurvatureJordan

end MathArchetypes

