/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.CStarAlgebra.CompletelyPositiveMap
import Mathlib.Analysis.CStarAlgebra.Projection
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Tactic.NoncommRing
import InfoGeometry.Algebraic.PeirceSplitVonNeumannQuotient

/-!
# C*-Algebraic Peirce Conditional Expectation and Hilbert-Space Bicommutant Theorem

This file lifts the purely algebraic Peirce decomposition and centralizer/quotient structure of
`InfoGeometry.Algebraic.SouriauCharacterPeirceCentralizer` and
`InfoGeometry.Algebraic.PeirceSplitVonNeumannQuotient` to genuine operator-algebraic and
Hilbert-space theorems in native Mathlib `v4.36.0`:

1. **Complete positivity of Kraus maps and Peirce conditional expectation (`A →CP A`)**:
   In any ordered C*-algebra `A`, every single-Kraus conjugation `X ↦ V⋆ X V` and finite Kraus sum
   `X ↦ ∑ i ∈ s, Vᵢ⋆ X Vᵢ` is proved completely positive at arbitrary matrix order `k : ℕ`
   (`krausConjugationCP`, `krausSumCP`), yielding `peirceP2CP`, `peirceP0CP`, and the unital
   completely positive conditional expectation `peirceExpCP P hP : A →CP A`.
2. **Cartan reflection unitary, contraction, Tomiyama bimodule law, Kadison–Schwarz, and
   multiplicative-domain characterization**:
   In any C*-algebra `A`, `cartanUnitary P hP : unitary A` realizes `E_P(X) = ½(X + U X U)`,
   giving the exact norm-1 bound `‖E_P(X)‖ ≤ ‖X‖`, the Tomiyama bimodule property
   `E_P(Y X Z) = Y E_P(X) Z` for `Y, Z ∈ {P}'`, the Pythagorean identity
   `E_P(X⋆ X) = E_P(X)⋆ E_P(X) + P₁(X)⋆ P₁(X)`, Kadison–Schwarz `E_P(X)⋆ E_P(X) ≤ E_P(X⋆ X)`,
   and the exact multiplicative-domain equivalence `E_P(X⋆ X) = E_P(X)⋆ E_P(X) ↔ X ∈ {P}'`.
3. **Infinite-dimensional `VonNeumannAlgebra H` and the double commutant `{P}''`**:
   On any complex Hilbert space `H` and orthogonal projection `P : H →L[ℂ] H`,
   `peirceVonNeumann P hP : VonNeumannAlgebra H` realizes `{P}'`, and
   `mem_peirceBicommutant_iff` proves `{P}'' = ℂ·P + ℂ·(1 - P)` using rank-one corner
   operators `ContinuousLinearMap.rankOne`, together with `peirceVonNeumann_center_eq_bicommutant`
   and the factor dichotomy `peirceVonNeumann_isFactor_iff`.
-/

namespace InfoGeometry.Algebraic.CStarPeirceVN

open scoped CStarAlgebra
open InfoGeometry.Core.PeirceDecomposition InfoGeometry.Algebraic.SouriauPeirce

/-! ### 1. Complete Positivity of Kraus Conjugations & Peirce Projectors in Any `CStarAlgebra A` -/

section CompletelyPositive

/-- Complement of a star projection `1 - P` is again a star projection in any `StarRing`. -/
theorem isStarProjection_complement {R : Type*} [Ring R] [StarRing R] {P : R}
    (hP : IsStarProjection P) : IsStarProjection (complementIdempotent P) := by
  simpa [complementIdempotent] using hP.one_sub

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

omit [PartialOrder A] [StarOrderedRing A] in
private theorem map_kraus_eq_star_diag_mul {k : ℕ} (M : CStarMatrix (Fin k) (Fin k) A)
    (V : A) :
    M.map (fun X => star V * X * V) =
      star (CStarMatrix.ofMatrix (Matrix.diagonal fun _ => V)) * M *
        CStarMatrix.ofMatrix (Matrix.diagonal fun _ => V) := by
  let D : CStarMatrix (Fin k) (Fin k) A := CStarMatrix.ofMatrix (Matrix.diagonal fun _ => V)
  change M.map (fun X => star V * X * V) = star D * M * D
  apply CStarMatrix.ext
  intro i j
  rw [CStarMatrix.map_apply, CStarMatrix.mul_apply]
  have hD_apply : ∀ a b : Fin k, D a b = if a = b then V else 0 := fun a b => rfl
  have hLeft : ∀ a : Fin k, (star D * M) i a = star V * M i a := by
    intro a
    rw [CStarMatrix.mul_apply]
    simp only [CStarMatrix.star_apply, hD_apply, apply_ite star, star_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp_rw [hLeft]
  simp only [hD_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    mul_assoc]

/-- Single-Kraus conjugation `X ↦ star V * X * V` as a genuine completely positive map
`A →CP A` over any ordered C*-algebra `A`. -/
def krausConjugationCP (V : A) : A →CP A where
  toFun X := star V * X * V
  map_add' X Y := by
    change star V * (X + Y) * V = star V * X * V + star V * Y * V
    noncomm_ring
  map_smul' c X := by
    change star V * (c • X) * V = c • (star V * X * V)
    simp
  map_cstarMatrix_nonneg' k M hM := by
    let D : CStarMatrix (Fin k) (Fin k) A := CStarMatrix.ofMatrix (Matrix.diagonal fun _ => V)
    change 0 ≤ M.map (fun X => star V * X * V)
    rw [map_kraus_eq_star_diag_mul M V]
    exact star_left_conjugate_nonneg hM D

@[simp]
theorem krausConjugationCP_apply (V X : A) :
    krausConjugationCP V X = star V * X * V :=
  rfl

private theorem map_krausSum_eq_sum {ι : Type*} (s : Finset ι) (V : ι → A)
    {k : ℕ} (M : CStarMatrix (Fin k) (Fin k) A) :
    M.map (fun X => ∑ i ∈ s, star (V i) * X * V i) =
      ∑ i ∈ s, M.map (fun X => star (V i) * X * V i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext i j
    simp [CStarMatrix.map_apply, CStarMatrix.zero_apply]
  | insert a s ha ih =>
    ext i j
    simp only [CStarMatrix.map_apply, Finset.sum_insert ha, CStarMatrix.add_apply]
    have hij := congrFun (congrFun ih i) j
    simpa [CStarMatrix.map_apply] using hij

/-- Arbitrary finite Kraus sum `X ↦ ∑ i ∈ s, star (V i) * X * V i` as a completely positive
map `A →CP A`. -/
def krausSumCP {ι : Type*} (s : Finset ι) (V : ι → A) : A →CP A where
  toFun X := ∑ i ∈ s, star (V i) * X * V i
  map_add' X Y := by
    change (∑ i ∈ s, star (V i) * (X + Y) * V i) =
      (∑ i ∈ s, star (V i) * X * V i) + ∑ i ∈ s, star (V i) * Y * V i
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    noncomm_ring
  map_smul' c X := by
    change (∑ i ∈ s, star (V i) * (c • X) * V i) = c • ∑ i ∈ s, star (V i) * X * V i
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  map_cstarMatrix_nonneg' k M hM := by
    change 0 ≤ M.map (fun X => ∑ i ∈ s, star (V i) * X * V i)
    rw [map_krausSum_eq_sum s V M]
    exact Finset.sum_nonneg fun i _ =>
      (krausConjugationCP (V i)).map_cstarMatrix_nonneg' k M hM

@[simp]
theorem krausSumCP_apply {ι : Type*} (s : Finset ι) (V : ι → A) (X : A) :
    krausSumCP s V X = ∑ i ∈ s, star (V i) * X * V i :=
  rfl

/-- Corner compression `P₂(X) = P X P` as a completely positive map `A →CP A` for any
star projection `P`. -/
def peirceP2CP (P : A) (hP : IsStarProjection P) : A →CP A where
  toFun := peirceP2 P
  map_add' X Y := by
    change peirceP2 P (X + Y) = peirceP2 P X + peirceP2 P Y
    unfold peirceP2
    noncomm_ring
  map_smul' c X := by
    change peirceP2 P (c • X) = c • peirceP2 P X
    simp [peirceP2]
  map_cstarMatrix_nonneg' k M hM := by
    have hFun : (peirceP2 P : A → A) = fun X => star P * X * P := by
      funext X
      simp [peirceP2, hP.isSelfAdjoint.star_eq]
    change 0 ≤ M.map (peirceP2 P)
    rw [hFun]
    exact (krausConjugationCP P).map_cstarMatrix_nonneg' k M hM

@[simp]
theorem peirceP2CP_apply (P : A) (hP : IsStarProjection P) (X : A) :
    peirceP2CP P hP X = peirceP2 P X :=
  rfl

/-- Complementary corner compression `P₀(X) = (1 - P) X (1 - P)` as a completely positive
map `A →CP A` for any star projection `P`. -/
def peirceP0CP (P : A) (hP : IsStarProjection P) : A →CP A where
  toFun := peirceP0 P
  map_add' X Y := by
    change peirceP0 P (X + Y) = peirceP0 P X + peirceP0 P Y
    unfold peirceP0
    noncomm_ring
  map_smul' c X := by
    change peirceP0 P (c • X) = c • peirceP0 P X
    simp [peirceP0]
  map_cstarMatrix_nonneg' k M hM := by
    have hQ := isStarProjection_complement hP
    have hFun : (peirceP0 P : A → A) =
        fun X => star (complementIdempotent P) * X * complementIdempotent P := by
      funext X
      simp [peirceP0, hQ.isSelfAdjoint.star_eq]
    change 0 ≤ M.map (peirceP0 P)
    rw [hFun]
    exact (krausConjugationCP (complementIdempotent P)).map_cstarMatrix_nonneg' k M hM

@[simp]
theorem peirceP0CP_apply (P : A) (hP : IsStarProjection P) (X : A) :
    peirceP0CP P hP X = peirceP0 P X :=
  rfl

/-- Peirce conditional expectation `E_P(X) = P X P + (1 - P) X (1 - P)` packaged as a
completely positive map `A →CP A`. -/
def peirceExpCP (P : A) (hP : IsStarProjection P) : A →CP A where
  toFun := peirceConditionalExpectation P
  map_add' X Y := by
    change peirceConditionalExpectation P (X + Y) =
      peirceConditionalExpectation P X + peirceConditionalExpectation P Y
    unfold peirceConditionalExpectation peirceP2 peirceP0
    noncomm_ring
  map_smul' c X := by
    change peirceConditionalExpectation P (c • X) = c • peirceConditionalExpectation P X
    simp [peirceConditionalExpectation, peirceP2, peirceP0, smul_add]
  map_cstarMatrix_nonneg' k M hM := by
    have hQ := isStarProjection_complement hP
    have hFun : (peirceConditionalExpectation P : A → A) =
        fun X => ∑ b : Bool, star (cond b P (complementIdempotent P)) * X *
          cond b P (complementIdempotent P) := by
      funext X
      simp [peirceConditionalExpectation, peirceP2, peirceP0, hP.isSelfAdjoint.star_eq,
        hQ.isSelfAdjoint.star_eq]
    change 0 ≤ M.map (peirceConditionalExpectation P)
    rw [hFun]
    exact (krausSumCP Finset.univ (fun b => cond b P (complementIdempotent P))).map_cstarMatrix_nonneg' k M hM

@[simp]
theorem peirceExpCP_apply (P : A) (hP : IsStarProjection P) (X : A) :
    peirceExpCP P hP X = peirceConditionalExpectation P X :=
  rfl

theorem peirceExpCP_map_one (P : A) (hP : IsStarProjection P) :
    peirceExpCP P hP 1 = 1 := by
  have h1 : (1 : A) ∈ peirceCentralizer P := (peirceCentralizer P).one_mem
  have hEq := (mem_peirceCentralizer_iff_eq_P2_add_P0 P hP.isIdempotentElem.eq 1).mp h1
  simpa [peirceExpCP_apply, peirceConditionalExpectation] using hEq.symm

end CompletelyPositive

/-! ### 2. Unitary Symmetry, Norm-1 Contraction, Tomiyama Bimodule Law & Kadison–Schwarz -/

section CStarProperties

variable {A : Type*} [CStarAlgebra A]

/-- The Cartan reflection `K_P = 2P - 1` of a star projection `P` is a genuine unitary in `A`. -/
def cartanUnitary (P : A) (hP : IsStarProjection P) : unitary A :=
  ⟨cartanInvolution P, by
    have hIdem : P * P = P := hP.isIdempotentElem.eq
    have hStar : star (cartanInvolution P) = cartanInvolution P := by
      unfold cartanInvolution complementIdempotent
      simp [hP.isSelfAdjoint.star_eq]
    have hSq : cartanInvolution P * cartanInvolution P = 1 := by
      unfold cartanInvolution complementIdempotent
      calc
        (P - (1 - P)) * (P - (1 - P)) = 4 * (P * P) - 4 * P + 1 := by noncomm_ring
        _ = 4 * P - 4 * P + 1 := by rw [hIdem]
        _ = 1 := by noncomm_ring
    constructor
    · rw [hStar, hSq]
    · rw [hStar, hSq]⟩

@[simp]
theorem coe_cartanUnitary (P : A) (hP : IsStarProjection P) :
    (cartanUnitary P hP : A) = cartanInvolution P :=
  rfl

theorem peirceExp_eq_half_unitary_avg (P : A) (hP : IsStarProjection P) (X : A) :
    peirceConditionalExpectation P X =
      (2 : ℂ)⁻¹ • (X + (cartanUnitary P hP : A) * X * (cartanUnitary P hP : A)) := by
  have hInv : X + (cartanUnitary P hP : A) * X * (cartanUnitary P hP : A) =
      (2 : ℂ) • peirceConditionalExpectation P X := by
    rw [coe_cartanUnitary, two_smul]
    unfold cartanInvolution peirceConditionalExpectation peirceP2 peirceP0 complementIdempotent
    noncomm_ring
  rw [hInv, smul_smul, inv_mul_cancel₀ (two_ne_zero), one_smul]

/-- Exact norm-1 contractivity `‖E_P(X)‖ ≤ ‖X‖` in an arbitrary C*-algebra `A`. -/
theorem norm_peirceExp_le (P : A) (hP : IsStarProjection P) (X : A) :
    ‖peirceConditionalExpectation P X‖ ≤ ‖X‖ := by
  let U : unitary A := cartanUnitary P hP
  have hNormConj : ‖(U : A) * X * (U : A)‖ = ‖X‖ := by
    rw [mul_assoc, CStarRing.norm_coe_unitary_mul U, CStarRing.norm_mul_coe_unitary X U]
  rw [peirceExp_eq_half_unitary_avg P hP X, norm_smul]
  have hHalf : ‖(2 : ℂ)⁻¹‖ = (1 / 2 : ℝ) := by norm_num
  calc
    ‖(2 : ℂ)⁻¹‖ * ‖X + (U : A) * X * (U : A)‖
        ≤ ‖(2 : ℂ)⁻¹‖ * (‖X‖ + ‖(U : A) * X * (U : A)‖) := by
          gcongr
          exact norm_add_le _ _
    _ = (1 / 2 : ℝ) * (‖X‖ + ‖X‖) := by rw [hNormConj, hHalf]
    _ = ‖X‖ := by linarith

theorem peirceExp_star (P : A) (hP : IsStarProjection P) (X : A) :
    peirceConditionalExpectation P (star X) = star (peirceConditionalExpectation P X) := by
  have hQ := isStarProjection_complement hP
  unfold peirceConditionalExpectation peirceP2 peirceP0
  simp only [star_add, star_mul, hP.isSelfAdjoint.star_eq, hQ.isSelfAdjoint.star_eq, mul_assoc]

/-- Tomiyama bimodule conditional-expectation law `E_P(Y * X * Z) = Y * E_P(X) * Z` for
elements `Y, Z` of the commutant `{P}'` in any associative ring `A` (without even requiring `P² = P`). -/
theorem peirceExp_bimodule {R : Type*} [Ring R] (P : R)
    {Y Z : R} (hY : Y ∈ peirceCentralizer P) (hZ : Z ∈ peirceCentralizer P) (X : R) :
    peirceConditionalExpectation P (Y * X * Z) = Y * peirceConditionalExpectation P X * Z := by
  have hPY : P * Y = Y * P := hY
  have hPZ : P * Z = Z * P := hZ
  have hQY : complementIdempotent P * Y = Y * complementIdempotent P := by
    unfold complementIdempotent
    calc
      (1 - P) * Y = Y - P * Y := by noncomm_ring
      _ = Y - Y * P := by rw [hPY]
      _ = Y * (1 - P) := by noncomm_ring
  have hQZ : complementIdempotent P * Z = Z * complementIdempotent P := by
    unfold complementIdempotent
    calc
      (1 - P) * Z = Z - P * Z := by noncomm_ring
      _ = Z - Z * P := by rw [hPZ]
      _ = Z * (1 - P) := by noncomm_ring
  unfold peirceConditionalExpectation peirceP2 peirceP0
  calc
    P * (Y * X * Z) * P + complementIdempotent P * (Y * X * Z) * complementIdempotent P
        = (P * Y) * X * (Z * P) +
            (complementIdempotent P * Y) * X * (Z * complementIdempotent P) := by
          simp only [mul_assoc]
    _ = (Y * P) * X * (P * Z) +
          (Y * complementIdempotent P) * X * (complementIdempotent P * Z) := by
          rw [hPY, ← hPZ, hQY, ← hQZ]
    _ = Y * (P * X * P + complementIdempotent P * X * complementIdempotent P) * Z := by
          noncomm_ring

/-- Exact Peirce Pythagorean identity for `E_P(X⋆ X)` in any C*-algebra `A`. -/
theorem peirceExp_kadison_schwarz_identity (P : A) (hP : IsStarProjection P) (X : A) :
    peirceConditionalExpectation P (star X * X) =
      star (peirceConditionalExpectation P X) * peirceConditionalExpectation P X +
        star (peirceP1 P X) * peirceP1 P X := by
  have hIdem : P * P = P := hP.isIdempotentElem.eq
  have hQIdem : complementIdempotent P * complementIdempotent P = complementIdempotent P :=
    complementIdempotent_sq P hIdem
  have hPQ : P * complementIdempotent P = 0 := idempotent_mul_complement P hIdem
  have hQP : complementIdempotent P * P = 0 := complement_mul_idempotent P hIdem
  have hPStar : star P = P := hP.isSelfAdjoint.star_eq
  have hQStar : star (complementIdempotent P) = complementIdempotent P :=
    (isStarProjection_complement hP).isSelfAdjoint.star_eq
  unfold peirceConditionalExpectation peirceP2 peirceP0 peirceP1
  simp only [star_add, star_mul, hPStar, hQStar]
  calc
    P * (star X * X) * P + complementIdempotent P * (star X * X) * complementIdempotent P
        = P * (star X * 1 * X) * P +
            complementIdempotent P * (star X * 1 * X) * complementIdempotent P := by
          simp only [mul_one]
    _ = P * (star X * (P + complementIdempotent P) * X) * P +
            complementIdempotent P * (star X * (P + complementIdempotent P) * X) *
              complementIdempotent P := by
          have hSum : P + complementIdempotent P = (1 : A) := by
            unfold complementIdempotent; noncomm_ring
          rw [hSum]
    _ = (P * star X * (P * P) * X * P +
            complementIdempotent P * star X * (complementIdempotent P * complementIdempotent P) *
              X * complementIdempotent P) +
          (complementIdempotent P * star X * (P * P) * X * complementIdempotent P +
            P * star X * (complementIdempotent P * complementIdempotent P) * X * P) := by
          rw [hIdem, hQIdem]
          noncomm_ring
    _ = (P * star X * P + complementIdempotent P * star X * complementIdempotent P) *
            (P * X * P + complementIdempotent P * X * complementIdempotent P) +
          (complementIdempotent P * star X * P + P * star X * complementIdempotent P) *
            (P * X * complementIdempotent P + complementIdempotent P * X * P) := by
          calc
            (P * star X * (P * P) * X * P +
                complementIdempotent P * star X * (complementIdempotent P * complementIdempotent P) *
                  X * complementIdempotent P) +
              (complementIdempotent P * star X * (P * P) * X * complementIdempotent P +
                P * star X * (complementIdempotent P * complementIdempotent P) * X * P)
                = P * star X * (P * P) * X * P +
                    P * star X * (P * complementIdempotent P) * X * complementIdempotent P +
                    complementIdempotent P * star X * (complementIdempotent P * P) * X * P +
                    complementIdempotent P * star X *
                      (complementIdempotent P * complementIdempotent P) * X * complementIdempotent P +
                  (complementIdempotent P * star X * (P * P) * X * complementIdempotent P +
                    complementIdempotent P * star X * (P * complementIdempotent P) * X * P +
                    P * star X * (complementIdempotent P * P) * X * complementIdempotent P +
                    P * star X * (complementIdempotent P * complementIdempotent P) * X * P) := by
                      rw [hPQ, hQP]
                      noncomm_ring
            _ = (P * star X * P + complementIdempotent P * star X * complementIdempotent P) *
                    (P * X * P + complementIdempotent P * X * complementIdempotent P) +
                  (complementIdempotent P * star X * P + P * star X * complementIdempotent P) *
                    (P * X * complementIdempotent P + complementIdempotent P * X * P) := by
                      noncomm_ring
  simp only [mul_assoc]

/-- Operator Kadison–Schwarz inequality `E_P(X)⋆ E_P(X) ≤ E_P(X⋆ X)` in any ordered
C*-algebra `A`. -/
theorem peirceExp_kadison_schwarz [PartialOrder A] [StarOrderedRing A]
    (P : A) (hP : IsStarProjection P) (X : A) :
    star (peirceConditionalExpectation P X) * peirceConditionalExpectation P X ≤
      peirceConditionalExpectation P (star X * X) := by
  rw [peirceExp_kadison_schwarz_identity P hP X]
  exact le_add_of_nonneg_right (star_mul_self_nonneg (peirceP1 P X))

/-- Exact multiplicative-domain theorem: `E_P(X⋆ X) = E_P(X)⋆ E_P(X)` holds in a C*-algebra `A`
if and only if `X` lies in the commutant `{P}'`. -/
theorem peirceExp_multiplicative_domain_iff (P : A) (hP : IsStarProjection P) (X : A) :
    peirceConditionalExpectation P (star X * X) =
        star (peirceConditionalExpectation P X) * peirceConditionalExpectation P X ↔
      X ∈ peirceCentralizer P := by
  rw [peirceExp_kadison_schwarz_identity P hP X]
  have hAdd :
      star (peirceConditionalExpectation P X) * peirceConditionalExpectation P X +
          star (peirceP1 P X) * peirceP1 P X =
        star (peirceConditionalExpectation P X) * peirceConditionalExpectation P X ↔
      star (peirceP1 P X) * peirceP1 P X = 0 := by
    nth_rw 2 [← add_zero (star (peirceConditionalExpectation P X) * peirceConditionalExpectation P X)]
    exact add_left_cancel_iff
  rw [hAdd, star_mul_self_eq_zero]
  exact (mem_peirceCentralizer_iff_ker_peirceP1 P hP.isIdempotentElem.eq X).symm

end CStarProperties

/-! ### 3. Infinite-Dimensional `VonNeumannAlgebra H` & Double Commutant `{P}''` -/

section HilbertVonNeumann

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Concrete commutant von Neumann algebra `{P}'` inside `B(H)` for any star projection
`P : H →L[ℂ] H` on an arbitrary complex Hilbert space `H`. -/
noncomputable def peirceVonNeumann (P : H →L[ℂ] H) (_hP : IsStarProjection P) :
    VonNeumannAlgebra H where
  toStarSubalgebra := StarSubalgebra.centralizer ℂ ({P} : Set (H →L[ℂ] H))
  centralizer_centralizer' := by
    change Set.centralizer (Set.centralizer
      ((StarSubalgebra.centralizer ℂ ({P} : Set (H →L[ℂ] H)) : StarSubalgebra ℂ (H →L[ℂ] H)) :
        Set (H →L[ℂ] H))) = _
    rw [StarSubalgebra.coe_centralizer]
    exact Set.centralizer_centralizer_centralizer _

theorem mem_peirceVonNeumann_iff (P : H →L[ℂ] H) (hP : IsStarProjection P) (T : H →L[ℂ] H) :
    T ∈ peirceVonNeumann P hP ↔ P * T = T * P := by
  change T ∈ StarSubalgebra.centralizer ℂ ({P} : Set (H →L[ℂ] H)) ↔ P * T = T * P
  rw [StarSubalgebra.mem_centralizer_iff]
  simp [hP.isSelfAdjoint.star_eq]

/-- Bicommutant von Neumann algebra `{P}''` inside `B(H)`. -/
noncomputable def peirceBicommutant (P : H →L[ℂ] H) (hP : IsStarProjection P) :
    VonNeumannAlgebra H :=
  (peirceVonNeumann P hP).commutant

theorem mem_peirceBicommutant_iff_commutes (P : H →L[ℂ] H) (hP : IsStarProjection P)
    (A : H →L[ℂ] H) :
    A ∈ peirceBicommutant P hP ↔ ∀ T : H →L[ℂ] H, P * T = T * P → T * A = A * T := by
  simp [peirceBicommutant, VonNeumannAlgebra.mem_commutant_iff, mem_peirceVonNeumann_iff]

/-- Key Hilbert-space Schur/corner lemma: if `A` commutes with `P` and with every corner operator
`P S P` (using rank-one operators `ContinuousLinearMap.rankOne`), then `P A P` is a scalar
multiple `a • P` on `H`. -/
theorem corner_commutant_eq_smul_on_range (P A : H →L[ℂ] H) (hP : IsStarProjection P)
    (hAP : P * A = A * P) (hComm : ∀ S : H →L[ℂ] H, A * (P * S * P) = (P * S * P) * A) :
    ∃ a : ℂ, P * A * P = a • P := by
  have hIdem : P * P = P := hP.isIdempotentElem.eq
  have hPx : ∀ x : H, P (P x) = P x := fun x => by
    simpa [ContinuousLinearMap.mul_def] using congrFun (congrArg DFunLike.coe hIdem) x
  by_cases hZero : ∃ v : H, P v ≠ 0
  · rcases hZero with ⟨v, hv⟩
    let u : H := P v
    have hu : u ≠ 0 := hv
    have hPu : P u = u := hPx v
    let cNorm : ℂ := inner ℂ u u
    have hcNorm_ne : cNorm ≠ 0 := by
      have hc : cNorm = (‖u‖ : ℂ) ^ 2 := by
        simp [cNorm, inner_self_eq_norm_sq_to_K]
      rw [hc]
      exact pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hu))
    let a : ℂ := cNorm⁻¹ * inner ℂ u (A u)
    refine ⟨a, ?_⟩
    ext x
    let w : H := P x
    have hPw : P w = w := hPx x
    let S : H →L[ℂ] H := InnerProductSpace.rankOne ℂ w u
    have hS : A * (P * S * P) = (P * S * P) * A := hComm S
    have hSu := congrFun (congrArg DFunLike.coe hS) u
    have hLHS : (A * (P * S * P)) u = cNorm • A w := by
      simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hPu]
      rw [show S u = cNorm • w from InnerProductSpace.rankOne_apply w u u]
      rw [map_smul, hPw, map_smul]
    have hRHS : ((P * S * P) * A) u = inner ℂ u (A u) • w := by
      have hPAu : P (A u) = A u := by
        have hEq := congrFun (congrArg DFunLike.coe hAP) u
        change (P * A) u = (A * P) u at hEq
        simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hPu] at hEq
        exact hEq
      simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hPAu]
      change P (S (A u)) = inner ℂ u (A u) • w
      rw [show S (A u) = inner ℂ u (A u) • w from InnerProductSpace.rankOne_apply w u (A u)]
      rw [map_smul, hPw]
    have hEqVec : cNorm • A w = inner ℂ u (A u) • w := by
      rw [← hLHS, ← hRHS, hSu]
    have hAw : A w = a • w := by
      calc
        A w = cNorm⁻¹ • (cNorm • A w) := (inv_smul_smul₀ hcNorm_ne (A w)).symm
        _ = cNorm⁻¹ • (inner ℂ u (A u) • w) := by rw [hEqVec]
        _ = (cNorm⁻¹ * inner ℂ u (A u)) • w := smul_smul _ _ _
    change P (A (P x)) = (a • P) x
    change P (A w) = a • w
    rw [hAw, map_smul, hPw]
  · push Not at hZero
    have hPZero : P = 0 := by
      ext x
      exact hZero x
    refine ⟨0, ?_⟩
    simp [hPZero]

/-- Infinite-dimensional double commutant theorem for a single projection `P ∈ B(H)`:
the bicommutant `{P}''` equals the two-dimensional abelian von Neumann subalgebra
`ℂ · P + ℂ · (1 - P)` on any complex Hilbert space `H`. -/
theorem mem_peirceBicommutant_iff (P : H →L[ℂ] H) (hP : IsStarProjection P)
    (A : H →L[ℂ] H) :
    A ∈ peirceBicommutant P hP ↔ ∃ a b : ℂ, A = a • P + b • complementIdempotent P := by
  constructor
  · intro hA
    rw [mem_peirceBicommutant_iff_commutes] at hA
    have hPIdem : P * P = P := hP.isIdempotentElem.eq
    have hQ : IsStarProjection (complementIdempotent P) := isStarProjection_complement hP
    have hQIdem : complementIdempotent P * complementIdempotent P = complementIdempotent P :=
      complementIdempotent_sq P hPIdem
    have hPA : P * A = A * P := hA P rfl
    have hQA : complementIdempotent P * A = A * complementIdempotent P := by
      unfold complementIdempotent
      calc
        (1 - P) * A = A - P * A := by noncomm_ring
        _ = A - A * P := by rw [hPA]
        _ = A * (1 - P) := by noncomm_ring
    have hCommP : ∀ S : H →L[ℂ] H, A * (P * S * P) = (P * S * P) * A := by
      intro S
      refine (hA (P * S * P) ?_).symm
      calc
        P * (P * S * P) = (P * P) * S * P := by simp only [mul_assoc]
        _ = P * S * (P * P) := by rw [hPIdem]
        _ = (P * S * P) * P := by simp only [mul_assoc]
    have hCommQ : ∀ S : H →L[ℂ] H,
        A * (complementIdempotent P * S * complementIdempotent P) =
          (complementIdempotent P * S * complementIdempotent P) * A := by
      intro S
      refine (hA (complementIdempotent P * S * complementIdempotent P) ?_).symm
      have hPQ : P * complementIdempotent P = 0 := idempotent_mul_complement P hPIdem
      have hQP : complementIdempotent P * P = 0 := complement_mul_idempotent P hPIdem
      calc
        P * (complementIdempotent P * S * complementIdempotent P)
            = (P * complementIdempotent P) * S * complementIdempotent P := by
              simp only [mul_assoc]
        _ = 0 := by rw [hPQ, zero_mul, zero_mul]
        _ = complementIdempotent P * S * (complementIdempotent P * P) := by
              rw [hQP, mul_zero]
        _ = (complementIdempotent P * S * complementIdempotent P) * P := by
              simp only [mul_assoc]
    rcases corner_commutant_eq_smul_on_range P A hP hPA hCommP with ⟨a, ha⟩
    rcases corner_commutant_eq_smul_on_range (complementIdempotent P) A hQ hQA hCommQ with ⟨b, hb⟩
    refine ⟨a, b, ?_⟩
    have hAMem : A ∈ peirceCentralizer P := hPA
    have hDecomp := ((mem_peirceCentralizer_iff_eq_P2_add_P0 P hPIdem A).mp hAMem)
    change A = P * A * P + complementIdempotent P * A * complementIdempotent P at hDecomp
    rw [hDecomp, ha, hb]
  · rintro ⟨a, b, rfl⟩
    rw [mem_peirceBicommutant_iff_commutes]
    intro T hT
    have hQT : complementIdempotent P * T = T * complementIdempotent P := by
      unfold complementIdempotent
      calc
        (1 - P) * T = T - P * T := by noncomm_ring
        _ = T - T * P := by rw [hT]
        _ = T * (1 - P) := by noncomm_ring
    calc
      T * (a • P + b • complementIdempotent P)
          = a • (T * P) + b • (T * complementIdempotent P) := by
            simp only [mul_add, mul_smul_comm]
      _ = a • (P * T) + b • (complementIdempotent P * T) := by rw [← hT, ← hQT]
      _ = (a • P + b • complementIdempotent P) * T := by
            simp only [add_mul, smul_mul_assoc]

/-- The bicommutant `{P}''` coincides with the center `{P}' ∩ {P}''` of `{P}'`. -/
theorem peirceVonNeumann_center_eq_bicommutant (P : H →L[ℂ] H) (hP : IsStarProjection P)
    (A : H →L[ℂ] H) :
    (A ∈ peirceVonNeumann P hP ∧ A ∈ peirceBicommutant P hP) ↔ A ∈ peirceBicommutant P hP := by
  constructor
  · exact fun h => h.2
  · intro hA
    refine ⟨?_, hA⟩
    rw [mem_peirceVonNeumann_iff]
    rw [mem_peirceBicommutant_iff_commutes] at hA
    exact hA P rfl

/-- Factor dichotomy for the Peirce commutant `{P}'` on any complex Hilbert space `H`:
its center `{P}''` is trivial (`ℂ · 1`) if and only if `P = 0` or `P = 1`. -/
theorem peirceVonNeumann_isFactor_iff (P : H →L[ℂ] H) (hP : IsStarProjection P) :
    (∀ A ∈ peirceBicommutant P hP, ∃ c : ℂ, A = c • (1 : H →L[ℂ] H)) ↔ P = 0 ∨ P = 1 := by
  constructor
  · intro hFactor
    have hPMem : P ∈ peirceBicommutant P hP := by
      rw [mem_peirceBicommutant_iff]
      exact ⟨1, 0, by simp⟩
    rcases hFactor P hPMem with ⟨c, hcP⟩
    by_cases hNontriv : Nontrivial H
    · have hIdem : P * P = P := hP.isIdempotentElem.eq
      have hMul : (c * c - c) • (1 : H →L[ℂ] H) = 0 := by
        calc
          (c * c - c) • (1 : H →L[ℂ] H)
              = (c • (1 : H →L[ℂ] H)) * (c • (1 : H →L[ℂ] H)) - c • (1 : H →L[ℂ] H) := by
                simp [sub_smul, smul_smul]
          _ = P * P - P := by rw [← hcP]
          _ = 0 := by rw [hIdem, sub_self]
      rcases exists_ne (0 : H) with ⟨v, hv⟩
      have hv0 := congrFun (congrArg DFunLike.coe hMul) v
      have hScal : (c * c - c) • v = 0 := by
        simpa using hv0
      have hc0 : c * c - c = 0 := (smul_eq_zero.mp hScal).resolve_right hv
      have hc01 : c = 0 ∨ c = 1 := by
        have hfac : c * (c - 1) = 0 := by
          calc
            c * (c - 1) = c * c - c := by rw [mul_sub, mul_one]
            _ = 0 := hc0
        rcases mul_eq_zero.mp hfac with hc | hc1
        · exact Or.inl hc
        · exact Or.inr (sub_eq_zero.mp hc1)
      rcases hc01 with rfl | rfl
      · exact Or.inl (by rw [hcP]; simp)
      · exact Or.inr (by rw [hcP]; simp)
    · rw [not_nontrivial_iff_subsingleton] at hNontriv
      left
      ext x
      exact Subsingleton.elim _ _
  · rintro (rfl | rfl) A hA
    · rw [mem_peirceBicommutant_iff] at hA
      rcases hA with ⟨a, b, rfl⟩
      refine ⟨b, ?_⟩
      simp [complementIdempotent]
    · rw [mem_peirceBicommutant_iff] at hA
      rcases hA with ⟨a, b, rfl⟩
      refine ⟨a, ?_⟩
      simp [complementIdempotent]

end HilbertVonNeumann

/-! ### 4. Finite Orthogonal Star-Projection Partitions, UCP Conditional Expectation & `B(H)` Bicommutant -/

section MultiProjectionPartition

/-- A finite orthogonal partition of unity `{Pᵢ}_{i ∈ ι}` by star projections in a `*`-ring `A`. -/
structure StarProjectionPartition (ι : Type*) [Fintype ι] (A : Type*) [Ring A] [StarRing A] where
  proj : ι → A
  isStarProj : ∀ i, IsStarProjection (proj i)
  orth : ∀ i j, i ≠ j → proj i * proj j = 0
  sum_eq_one : ∑ i : ι, proj i = 1

section PartitionRingLaws

variable {ι : Type*} [Fintype ι] {A : Type*} [Ring A] [StarRing A]

theorem StarProjectionPartition.proj_mul_proj [DecidableEq ι] (P : StarProjectionPartition ι A)
    (i j : ι) :
    P.proj i * P.proj j = if i = j then P.proj i else 0 := by
  split_ifs with h
  · subst h
    exact (P.isStarProj i).isIdempotentElem.eq
  · exact P.orth i j h

theorem StarProjectionPartition.proj_mul_comm (P : StarProjectionPartition ι A) (i j : ι) :
    P.proj i * P.proj j = P.proj j * P.proj i := by
  by_cases h : i = j
  · subst h; rfl
  · rw [P.orth i j h, P.orth j i (Ne.symm h)]

theorem StarProjectionPartition.proj_mul_sandwich (P : StarProjectionPartition ι A) (i j : ι)
    (S : A) :
    P.proj j * (P.proj i * S * P.proj i) = (P.proj i * S * P.proj i) * P.proj j := by
  by_cases h : j = i
  · subst h
    calc
      P.proj j * (P.proj j * S * P.proj j)
          = (P.proj j * P.proj j) * S * P.proj j := by simp only [mul_assoc]
      _ = P.proj j * S * (P.proj j * P.proj j) := by
            rw [(P.isStarProj j).isIdempotentElem.eq]
      _ = (P.proj j * S * P.proj j) * P.proj j := by simp only [mul_assoc]
  · calc
      P.proj j * (P.proj i * S * P.proj i)
          = (P.proj j * P.proj i) * S * P.proj i := by simp only [mul_assoc]
      _ = 0 := by rw [P.orth j i h, zero_mul, zero_mul]
      _ = P.proj i * S * (P.proj i * P.proj j) := by rw [P.orth i j (Ne.symm h), mul_zero]
      _ = (P.proj i * S * P.proj i) * P.proj j := by simp only [mul_assoc]

/-- Commutant subring `⋂ i, {Pᵢ}'` of a finite star-projection partition. -/
def partitionCentralizer (P : StarProjectionPartition ι A) : Subring A where
  carrier := {X : A | ∀ i : ι, P.proj i * X = X * P.proj i}
  mul_mem' {X Y} hX hY i := by
    calc
      P.proj i * (X * Y) = (P.proj i * X) * Y := by simp only [mul_assoc]
      _ = (X * P.proj i) * Y := by rw [hX i]
      _ = X * (P.proj i * Y) := by simp only [mul_assoc]
      _ = X * (Y * P.proj i) := by rw [hY i]
      _ = (X * Y) * P.proj i := by simp only [mul_assoc]
  one_mem' i := by simp
  add_mem' {X Y} hX hY i := by rw [mul_add, add_mul, hX i, hY i]
  zero_mem' i := by simp
  neg_mem' {X} hX i := by rw [mul_neg, neg_mul, hX i]

@[simp]
theorem mem_partitionCentralizer (P : StarProjectionPartition ι A) (X : A) :
    X ∈ partitionCentralizer P ↔ ∀ i : ι, P.proj i * X = X * P.proj i :=
  Iff.rfl

/-- Multi-projection Peirce conditional expectation `E_𝒫(X) = ∑ i, Pᵢ X Pᵢ`. -/
def partitionExp (P : StarProjectionPartition ι A) (X : A) : A :=
  ∑ i : ι, P.proj i * X * P.proj i

theorem partitionExp_eq_of_mem_centralizer (P : StarProjectionPartition ι A) {X : A}
    (hX : X ∈ partitionCentralizer P) :
    partitionExp P X = X := by
  unfold partitionExp
  have hTerm : ∀ i : ι, P.proj i * X * P.proj i = X * P.proj i := fun i => by
    calc
      P.proj i * X * P.proj i = X * (P.proj i * P.proj i) := by
            rw [hX i, mul_assoc]
      _ = X * P.proj i := by rw [(P.isStarProj i).isIdempotentElem.eq]
  simp_rw [hTerm, ← Finset.mul_sum, P.sum_eq_one, mul_one]

theorem partitionExp_one (P : StarProjectionPartition ι A) :
    partitionExp P 1 = 1 := by
  unfold partitionExp
  have hTerm : ∀ i : ι, P.proj i * 1 * P.proj i = P.proj i := fun i => by
    rw [mul_one, (P.isStarProj i).isIdempotentElem.eq]
  simp_rw [hTerm, P.sum_eq_one]

theorem partitionExp_mem_centralizer (P : StarProjectionPartition ι A) (X : A) :
    partitionExp P X ∈ partitionCentralizer P := by
  rw [mem_partitionCentralizer]
  intro j
  unfold partitionExp
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact P.proj_mul_sandwich i j X

theorem partitionExp_idempotent (P : StarProjectionPartition ι A) (X : A) :
    partitionExp P (partitionExp P X) = partitionExp P X :=
  partitionExp_eq_of_mem_centralizer P (partitionExp_mem_centralizer P X)

theorem partitionExp_star (P : StarProjectionPartition ι A) (X : A) :
    partitionExp P (star X) = star (partitionExp P X) := by
  unfold partitionExp
  rw [star_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hStar := (P.isStarProj i).isSelfAdjoint.star_eq
  simp only [star_mul, hStar, mul_assoc]

theorem partitionExp_bimodule (P : StarProjectionPartition ι A)
    {Y Z : A} (hY : Y ∈ partitionCentralizer P) (hZ : Z ∈ partitionCentralizer P) (X : A) :
    partitionExp P (Y * X * Z) = Y * partitionExp P X * Z := by
  unfold partitionExp
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  calc
    P.proj i * (Y * X * Z) * P.proj i
        = (P.proj i * Y) * X * (Z * P.proj i) := by simp only [mul_assoc]
    _ = (Y * P.proj i) * X * (P.proj i * Z) := by rw [hY i, ← hZ i]
    _ = Y * (P.proj i * X * P.proj i) * Z := by simp only [mul_assoc]

end PartitionRingLaws

section PartitionCStar

variable {ι : Type*} [Fintype ι] {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Multi-projection conditional expectation `E_𝒫(X) = ∑ i, Pᵢ X Pᵢ` as a genuine
completely positive map `A →CP A`. -/
def partitionExpCP (P : StarProjectionPartition ι A) : A →CP A where
  toFun := partitionExp P
  map_add' X Y := by
    change partitionExp P (X + Y) = partitionExp P X + partitionExp P Y
    unfold partitionExp
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    noncomm_ring
  map_smul' c X := by
    change partitionExp P (c • X) = c • partitionExp P X
    unfold partitionExp
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  map_cstarMatrix_nonneg' k M hM := by
    have hFun : (partitionExp P : A → A) =
        fun X => ∑ i : ι, star (P.proj i) * X * P.proj i := by
      funext X
      unfold partitionExp
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [(P.isStarProj i).isSelfAdjoint.star_eq]
    change 0 ≤ M.map (partitionExp P)
    rw [hFun]
    exact (krausSumCP Finset.univ P.proj).map_cstarMatrix_nonneg' k M hM

@[simp]
theorem partitionExpCP_apply (P : StarProjectionPartition ι A) (X : A) :
    partitionExpCP P X = partitionExp P X :=
  rfl

omit [PartialOrder A] [StarOrderedRing A] in
/-- Exact multi-projection Pythagorean identity for `E_𝒫(X⋆ X)` in any C*-algebra `A`. -/
theorem partitionExp_kadison_schwarz_identity (P : StarProjectionPartition ι A) (X : A) :
    partitionExp P (star X * X) =
      star (partitionExp P X) * partitionExp P X +
        ∑ i : ι, star ((1 - P.proj i) * X * P.proj i) * ((1 - P.proj i) * X * P.proj i) := by
  classical
  have hDiag :
      star (partitionExp P X) * partitionExp P X =
        ∑ i : ι, P.proj i * star X * P.proj i * X * P.proj i := by
    rw [← partitionExp_star P X]
    unfold partitionExp
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    have hTerm : ∀ j : ι,
        (P.proj i * star X * P.proj i) * (P.proj j * X * P.proj j) =
          if i = j then P.proj i * star X * P.proj i * X * P.proj i else 0 := fun j => by
      calc
        (P.proj i * star X * P.proj i) * (P.proj j * X * P.proj j)
            = P.proj i * star X * (P.proj i * P.proj j) * X * P.proj j := by
              simp only [mul_assoc]
        _ = if i = j then P.proj i * star X * P.proj i * X * P.proj i else 0 := by
              rw [P.proj_mul_proj i j]
              split_ifs with h
              · subst h; simp only [mul_assoc]
              · simp
    simp_rw [hTerm]
    simp
  have hDefect :
      ∀ i : ι,
        star ((1 - P.proj i) * X * P.proj i) * ((1 - P.proj i) * X * P.proj i) =
          P.proj i * star X * X * P.proj i - P.proj i * star X * P.proj i * X * P.proj i := by
    intro i
    have hPStar : star (P.proj i) = P.proj i := (P.isStarProj i).isSelfAdjoint.star_eq
    have hQIdem : (1 - P.proj i) * (1 - P.proj i) = 1 - P.proj i :=
      (P.isStarProj i).one_sub.isIdempotentElem.eq
    calc
      star ((1 - P.proj i) * X * P.proj i) * ((1 - P.proj i) * X * P.proj i)
          = (P.proj i * star X * (1 - P.proj i)) * ((1 - P.proj i) * X * P.proj i) := by
            simp only [star_mul, star_sub, star_one, hPStar, mul_assoc]
      _ = P.proj i * star X * ((1 - P.proj i) * (1 - P.proj i)) * X * P.proj i := by
            simp only [mul_assoc]
      _ = P.proj i * star X * (1 - P.proj i) * X * P.proj i := by rw [hQIdem]
      _ = P.proj i * star X * X * P.proj i - P.proj i * star X * P.proj i * X * P.proj i := by
            noncomm_ring
  rw [hDiag]
  simp_rw [hDefect, ← Finset.sum_add_distrib, add_sub_cancel]
  unfold partitionExp
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mul_assoc]

/-- Multi-projection operator Kadison–Schwarz inequality `E_𝒫(X)⋆ E_𝒫(X) ≤ E_𝒫(X⋆ X)`. -/
theorem partitionExp_kadison_schwarz (P : StarProjectionPartition ι A) (X : A) :
    star (partitionExp P X) * partitionExp P X ≤ partitionExp P (star X * X) := by
  rw [partitionExp_kadison_schwarz_identity P X]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => star_mul_self_nonneg _)

/-- Exact multi-projection multiplicative-domain characterization:
`E_𝒫(X⋆ X) = E_𝒫(X)⋆ E_𝒫(X)` holds if and only if `X` commutes with every `Pᵢ`. -/
theorem partitionExp_multiplicative_domain_iff (P : StarProjectionPartition ι A) (X : A) :
    partitionExp P (star X * X) = star (partitionExp P X) * partitionExp P X ↔
      X ∈ partitionCentralizer P := by
  classical
  rw [partitionExp_kadison_schwarz_identity P X]
  have hAdd :
      star (partitionExp P X) * partitionExp P X +
          ∑ i : ι, star ((1 - P.proj i) * X * P.proj i) * ((1 - P.proj i) * X * P.proj i) =
        star (partitionExp P X) * partitionExp P X ↔
      ∑ i : ι, star ((1 - P.proj i) * X * P.proj i) * ((1 - P.proj i) * X * P.proj i) = 0 := by
    nth_rw 2 [← add_zero (star (partitionExp P X) * partitionExp P X)]
    exact add_left_cancel_iff
  rw [hAdd]
  constructor
  · intro hSumZero
    have hOff : ∀ i : ι, (1 - P.proj i) * X * P.proj i = 0 := by
      intro i
      have hNonneg : 0 ≤ star ((1 - P.proj i) * X * P.proj i) * ((1 - P.proj i) * X * P.proj i) :=
        star_mul_self_nonneg _
      have hLeSum :
          star ((1 - P.proj i) * X * P.proj i) * ((1 - P.proj i) * X * P.proj i) ≤
            ∑ j : ι, star ((1 - P.proj j) * X * P.proj j) * ((1 - P.proj j) * X * P.proj j) :=
        Finset.single_le_sum (fun j _ => star_mul_self_nonneg ((1 - P.proj j) * X * P.proj j))
          (Finset.mem_univ i)
      rw [hSumZero] at hLeSum
      exact star_mul_self_eq_zero.mp (le_antisymm hLeSum hNonneg)
    have hXP : ∀ i : ι, X * P.proj i = P.proj i * X * P.proj i := by
      intro i
      have hi := hOff i
      calc
        X * P.proj i = (1 - P.proj i) * X * P.proj i + P.proj i * X * P.proj i := by
              noncomm_ring
        _ = P.proj i * X * P.proj i := by rw [hi, zero_add]
    rw [mem_partitionCentralizer]
    intro j
    calc
      P.proj j * X = P.proj j * X * 1 := (mul_one _).symm
      _ = P.proj j * X * ∑ i : ι, P.proj i := by rw [P.sum_eq_one]
      _ = ∑ i : ι, P.proj j * X * P.proj i := by
            rw [Finset.mul_sum]
      _ = ∑ i : ι, if j = i then P.proj j * X * P.proj j else 0 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            split_ifs with h
            · subst h; rfl
            · calc
                P.proj j * X * P.proj i = P.proj j * (X * P.proj i) := by simp only [mul_assoc]
                _ = P.proj j * (P.proj i * X * P.proj i) := by rw [hXP i]
                _ = (P.proj j * P.proj i) * X * P.proj i := by simp only [mul_assoc]
                _ = 0 := by rw [P.orth j i h, zero_mul, zero_mul]
      _ = P.proj j * X * P.proj j := by simp
      _ = X * P.proj j := (hXP j).symm
  · intro hX
    rw [mem_partitionCentralizer] at hX
    refine Finset.sum_eq_zero fun i _ => ?_
    have hZero : (1 - P.proj i) * X * P.proj i = 0 := by
      calc
        (1 - P.proj i) * X * P.proj i = X * P.proj i - P.proj i * X * P.proj i := by
              noncomm_ring
        _ = X * P.proj i - X * P.proj i * P.proj i := by rw [hX i]
        _ = X * P.proj i - X * (P.proj i * P.proj i) := by simp only [mul_assoc]
        _ = 0 := by rw [(P.isStarProj i).isIdempotentElem.eq, sub_self]
    rw [hZero, mul_zero]

end PartitionCStar

section PartitionHilbertVonNeumann

variable {ι : Type*} [Fintype ι]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Concrete commutant von Neumann algebra `⋂ i, {Pᵢ}'` inside `B(H)` for any finite
orthogonal star-projection partition `P` on a complex Hilbert space `H`. -/
noncomputable def partitionVonNeumann (P : StarProjectionPartition ι (H →L[ℂ] H)) :
    VonNeumannAlgebra H where
  toStarSubalgebra := StarSubalgebra.centralizer ℂ (Set.range P.proj)
  centralizer_centralizer' := by
    change Set.centralizer (Set.centralizer
      ((StarSubalgebra.centralizer ℂ (Set.range P.proj) : StarSubalgebra ℂ (H →L[ℂ] H)) :
        Set (H →L[ℂ] H))) = _
    rw [StarSubalgebra.coe_centralizer]
    exact Set.centralizer_centralizer_centralizer _

theorem mem_partitionVonNeumann_iff (P : StarProjectionPartition ι (H →L[ℂ] H))
    (T : H →L[ℂ] H) :
    T ∈ partitionVonNeumann P ↔ ∀ i : ι, P.proj i * T = T * P.proj i := by
  change T ∈ StarSubalgebra.centralizer ℂ (Set.range P.proj) ↔ _
  rw [StarSubalgebra.mem_centralizer_iff]
  constructor
  · intro h i
    exact (h (P.proj i) ⟨i, rfl⟩).1
  · rintro h g ⟨i, rfl⟩
    exact ⟨h i, by simpa [(P.isStarProj i).isSelfAdjoint.star_eq] using h i⟩

/-- Bicommutant von Neumann algebra `{Pᵢ : i ∈ ι}''` inside `B(H)`. -/
noncomputable def partitionBicommutant (P : StarProjectionPartition ι (H →L[ℂ] H)) :
    VonNeumannAlgebra H :=
  (partitionVonNeumann P).commutant

theorem mem_partitionBicommutant_iff_commutes (P : StarProjectionPartition ι (H →L[ℂ] H))
    (A : H →L[ℂ] H) :
    A ∈ partitionBicommutant P ↔
      ∀ T : H →L[ℂ] H, (∀ i : ι, P.proj i * T = T * P.proj i) → T * A = A * T := by
  simp [partitionBicommutant, VonNeumannAlgebra.mem_commutant_iff, mem_partitionVonNeumann_iff]

/-- Infinite-dimensional double commutant theorem for an arbitrary finite orthogonal
star-projection partition `{Pᵢ}_{i ∈ ι}` on any complex Hilbert space `H`:
`{Pᵢ}'' = span_ℂ {Pᵢ}`. -/
theorem mem_partitionBicommutant_iff (P : StarProjectionPartition ι (H →L[ℂ] H))
    (A : H →L[ℂ] H) :
    A ∈ partitionBicommutant P ↔ ∃ c : ι → ℂ, A = ∑ i : ι, c i • P.proj i := by
  classical
  constructor
  · intro hA
    rw [mem_partitionBicommutant_iff_commutes] at hA
    have hProjMem : ∀ j : ι, P.proj j ∈ partitionVonNeumann P := by
      intro j
      rw [mem_partitionVonNeumann_iff]
      intro i
      exact P.proj_mul_comm i j
    have hPA : ∀ j : ι, P.proj j * A = A * P.proj j := by
      intro j
      exact hA (P.proj j) ((mem_partitionVonNeumann_iff P (P.proj j)).mp (hProjMem j))
    have hCorner : ∀ i : ι, ∀ S : H →L[ℂ] H,
        A * (P.proj i * S * P.proj i) = (P.proj i * S * P.proj i) * A := by
      intro i S
      refine (hA (P.proj i * S * P.proj i) ?_).symm
      intro j
      exact P.proj_mul_sandwich i j S
    have hScalar : ∀ i : ι, ∃ a : ℂ, P.proj i * A * P.proj i = a • P.proj i :=
      fun i => corner_commutant_eq_smul_on_range (P.proj i) A (P.isStarProj i) (hPA i) (hCorner i)
    let c : ι → ℂ := fun i => (hScalar i).choose
    refine ⟨c, ?_⟩
    have hAMem : A ∈ partitionCentralizer P := (mem_partitionCentralizer P A).mpr hPA
    calc
      A = partitionExp P A := (partitionExp_eq_of_mem_centralizer P hAMem).symm
      _ = ∑ i : ι, c i • P.proj i := by
            unfold partitionExp
            refine Finset.sum_congr rfl fun i _ => ?_
            exact (hScalar i).choose_spec
  · rintro ⟨c, rfl⟩
    rw [mem_partitionBicommutant_iff_commutes]
    intro T hT
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [mul_smul_comm, smul_mul_assoc, hT i]

/-- The bicommutant `{Pᵢ}''` coincides with the center `(⋂ i, {Pᵢ}') ∩ {Pᵢ}''`. -/
theorem partitionVonNeumann_center_eq_bicommutant (P : StarProjectionPartition ι (H →L[ℂ] H))
    (A : H →L[ℂ] H) :
    (A ∈ partitionVonNeumann P ∧ A ∈ partitionBicommutant P) ↔ A ∈ partitionBicommutant P := by
  constructor
  · exact fun h => h.2
  · intro hA
    refine ⟨?_, hA⟩
    rw [mem_partitionVonNeumann_iff]
    rw [mem_partitionBicommutant_iff] at hA
    rcases hA with ⟨c, rfl⟩
    intro i
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [mul_smul_comm, smul_mul_assoc]
    rw [P.proj_mul_comm i j]

end PartitionHilbertVonNeumann

end MultiProjectionPartition

end InfoGeometry.Algebraic.CStarPeirceVN
