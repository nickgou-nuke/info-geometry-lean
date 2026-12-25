/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.Projection
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open scoped Matrix Topology

set_option autoImplicit false

/-!
# Krein Space Spectral Decomposition Bridge

Formalizes Hilbert-majorized Krein spaces `(H, J)` (`IsSelfAdjoint J`, `J * J = 1`) over `ℂ`
using Mathlib's operator C⋆-algebra `H →L[ℂ] H` and continuous functional calculus `cfc`:

1. **Indefinite Krein Form & Hilbert Majorant (`T13`)**:
   - `kreinInner J x y := ⟪J x, y⟫_ℂ` is kept strictly distinct from the Hilbert majorant
     `⟪x, y⟫_ℂ`, satisfies Hermitian sesquilinearity, `J`-invariance, and the majorant bound
     `‖kreinInner J x y‖ ≤ ‖x‖ * ‖y‖`.
2. **Fundamental Symmetry Projectors `P₊`, `P₋`**:
   - `P_plus J = (1 + J)/2` and `P_minus J = (1 - J)/2` are mutually orthogonal star projections
     summing to `1` with `P_plus J - P_minus J = J`, `kreinInner J x y = ⟪P₊ x, P₊ y⟫ - ⟪P₋ x, P₋ y⟫`,
     and strict positive/negative definiteness of `kreinInner J` on `range (P_plus J)` and
     `range (P_minus J)`.
3. **Krein Adjoint & Krein Self-Adjointness**:
   - `IsKreinSelfAdjoint J A ↔ kreinAdjoint J A = A ↔ IsSelfAdjoint (J * A)`.
4. **Krein Spectral Decomposition via `cfc` in Two Regimes**:
   - **Strict `J`-positivity (`∃ c > 0, c ‖x‖² ≤ Re (kreinInner J (A x) x)`)**:
     Using `S = CFC.sqrt (J * A)` and the Hermitian similarity `A_tilde = S * J * S`
     (`0 ∉ spectrum ℝ A_tilde`, `A = S⁻¹ * A_tilde * S`), defines `kreinCFC J A f` and constructs
     the Krein-self-adjoint spectral projectors `kreinPosProj J A` and `kreinNegProj J A`
     commuting with `A`, summing to `1`, orthogonal, and `J`-nonnegative / `J`-nonpositive.
   - **`J`-commuting Krein-self-adjointness (`J * A = A * J`)**:
     Shows `A` is Hilbert-self-adjoint and `cfc f A` commutes with both `A` and `J`, producing
     orthogonal Krein-self-adjoint spectral projections for `{0, 1}`-valued cuts.
5. **Concrete `Matrix (Fin 2) (Fin 2) ℂ` Indefinite & Non-Commuting Witness (`T16`)**:
   - Explicit `J₂ = diag(1, -1)` and `A₂ = !![2, 1; -1, -2]` witnessing indefinite signature,
     strict `J`-positivity with `[J₂, A₂] ≠ 0`, and `Matrix (Fin 2) (Fin 2) ℂ` non-commutativity.
-/

noncomputable section

namespace InfoGeometry.Krein.KreinSpectralDecompositionBridge

open scoped ComplexOrder InnerProductSpace CStarAlgebra

/-! ## Section 1: Hilbert-Majorized Krein Inner Product & Fundamental Projectors -/

section KreinInnerAndProjectors

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Indefinite Krein inner product `⟪J x, y⟫_ℂ` on a Hilbert-majorized Krein space `(H, J)`. -/
def kreinInner (J : H →L[ℂ] H) (x y : H) : ℂ :=
  ⟪J x, y⟫_ℂ

/-- Fundamental symmetry positive projector `P₊ = ½ (1 + J)`. -/
def P_plus (J : H →L[ℂ] H) : H →L[ℂ] H :=
  (2⁻¹ : ℝ) • ((1 : H →L[ℂ] H) + J)

/-- Fundamental symmetry negative projector `P₋ = ½ (1 - J)`. -/
def P_minus (J : H →L[ℂ] H) : H →L[ℂ] H :=
  (2⁻¹ : ℝ) • ((1 : H →L[ℂ] H) - J)

omit [CompleteSpace H] in
theorem P_plus_apply (J : H →L[ℂ] H) (x : H) :
    P_plus J x = (2⁻¹ : ℝ) • (x + J x) :=
  rfl

omit [CompleteSpace H] in
theorem P_minus_apply (J : H →L[ℂ] H) (x : H) :
    P_minus J x = (2⁻¹ : ℝ) • (x - J x) :=
  rfl

theorem kreinInner_conj_symm {J : H →L[ℂ] H} (hJ_sa : IsSelfAdjoint J) (x y : H) :
    star (kreinInner J x y) = kreinInner J y x := by
  have hAdj : ContinuousLinearMap.adjoint J = J := by
    rw [← ContinuousLinearMap.star_eq_adjoint]
    exact hJ_sa.star_eq
  calc
    star (kreinInner J x y) = ⟪y, J x⟫_ℂ := inner_conj_symm y (J x)
    _ = ⟪ContinuousLinearMap.adjoint J y, x⟫_ℂ :=
        (ContinuousLinearMap.adjoint_inner_left J _ _).symm
    _ = ⟪J y, x⟫_ℂ := by rw [hAdj]
    _ = kreinInner J y x := rfl

theorem kreinInner_J_invariant (J : H →L[ℂ] H) (hJ_sa : IsSelfAdjoint J) (hJ_sq : J * J = 1)
    (x y : H) :
    kreinInner J (J x) (J y) = kreinInner J x y := by
  have hAdj : ContinuousLinearMap.adjoint J = J := by
    rw [← ContinuousLinearMap.star_eq_adjoint]
    exact hJ_sa.star_eq
  have hJJ : J (J x) = x := by
    have h := congrArg (fun T : H →L[ℂ] H => T x) hJ_sq
    simpa using h
  calc
    kreinInner J (J x) (J y) = ⟪J (J x), J y⟫_ℂ := rfl
    _ = ⟪x, J y⟫_ℂ := by rw [hJJ]
    _ = ⟪ContinuousLinearMap.adjoint J x, y⟫_ℂ :=
        (ContinuousLinearMap.adjoint_inner_left J _ _).symm
    _ = ⟪J x, y⟫_ℂ := by rw [hAdj]
    _ = kreinInner J x y := rfl

theorem norm_J_le_one {J : H →L[ℂ] H} (hJ_sa : IsSelfAdjoint J) (hJ_sq : J * J = 1) :
    ‖J‖ ≤ 1 := by
  have hsq : ‖J‖ ^ 2 ≤ 1 := by
    calc
      ‖J‖ ^ 2 = ‖star J * J‖ := by rw [CStarRing.norm_star_mul_self, sq]
      _ = ‖J * J‖ := by rw [hJ_sa.star_eq]
      _ = ‖(1 : H →L[ℂ] H)‖ := by rw [hJ_sq]
      _ ≤ 1 := ContinuousLinearMap.norm_id_le
  nlinarith [norm_nonneg J]

theorem kreinInner_cauchy_schwarz_majorant {J : H →L[ℂ] H}
    (hJ_sa : IsSelfAdjoint J) (hJ_sq : J * J = 1) (x y : H) :
    ‖kreinInner J x y‖ ≤ ‖x‖ * ‖y‖ := by
  have hnorm : ‖J‖ ≤ 1 := norm_J_le_one hJ_sa hJ_sq
  calc
    ‖kreinInner J x y‖ = ‖⟪J x, y⟫_ℂ‖ := rfl
    _ ≤ ‖J x‖ * ‖y‖ := norm_inner_le_norm (J x) y
    _ ≤ (‖J‖ * ‖x‖) * ‖y‖ := mul_le_mul_of_nonneg_right (J.le_opNorm x) (norm_nonneg y)
    _ ≤ (1 * ‖x‖) * ‖y‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg y)
        exact mul_le_mul_of_nonneg_right hnorm (norm_nonneg x)
    _ = ‖x‖ * ‖y‖ := by ring

theorem P_plus_isStarProjection {J : H →L[ℂ] H} (hJ_sa : IsSelfAdjoint J) (hJ_sq : J * J = 1) :
    IsStarProjection (P_plus J) := by
  refine ⟨?_, ?_⟩
  · rw [IsIdempotentElem]
    ext x
    have hJJ : J (J x) = x := congrArg (fun T : H →L[ℂ] H => T x) hJ_sq
    change (2⁻¹ : ℝ) • ((2⁻¹ : ℝ) • (x + J x) + J ((2⁻¹ : ℝ) • (x + J x))) =
      (2⁻¹ : ℝ) • (x + J x)
    rw [← algebraMap_smul ℂ (2⁻¹ : ℝ) (x + J x), map_smul, map_add, hJJ, algebraMap_smul]
    have h4 : (2⁻¹ : ℝ) * (2⁻¹ : ℝ) = (4⁻¹ : ℝ) := by norm_num
    simp only [smul_add, smul_smul, h4]
    module
  · unfold P_plus
    rw [IsSelfAdjoint, star_smul, star_trivial, star_add, star_one, hJ_sa.star_eq]

theorem P_minus_isStarProjection {J : H →L[ℂ] H} (hJ_sa : IsSelfAdjoint J) (hJ_sq : J * J = 1) :
    IsStarProjection (P_minus J) := by
  refine ⟨?_, ?_⟩
  · rw [IsIdempotentElem]
    ext x
    have hJJ : J (J x) = x := congrArg (fun T : H →L[ℂ] H => T x) hJ_sq
    change (2⁻¹ : ℝ) • ((2⁻¹ : ℝ) • (x - J x) - J ((2⁻¹ : ℝ) • (x - J x))) =
      (2⁻¹ : ℝ) • (x - J x)
    rw [← algebraMap_smul ℂ (2⁻¹ : ℝ) (x - J x), map_smul, map_sub, hJJ, algebraMap_smul]
    have h4 : (2⁻¹ : ℝ) * (2⁻¹ : ℝ) = (4⁻¹ : ℝ) := by norm_num
    simp only [smul_sub, smul_smul, h4]
    module
  · unfold P_minus
    rw [IsSelfAdjoint, star_smul, star_trivial, star_sub, star_one, hJ_sa.star_eq]

omit [CompleteSpace H] in
theorem P_plus_mul_P_minus {J : H →L[ℂ] H} (hJ_sq : J * J = 1) :
    P_plus J * P_minus J = 0 ∧ P_minus J * P_plus J = 0 := by
  have hJJ : ∀ x : H, J (J x) = x := fun x => congrArg (fun T : H →L[ℂ] H => T x) hJ_sq
  have h4 : (2⁻¹ : ℝ) * (2⁻¹ : ℝ) = (4⁻¹ : ℝ) := by norm_num
  constructor <;> ext x
  · change (2⁻¹ : ℝ) • ((2⁻¹ : ℝ) • (x - J x) + J ((2⁻¹ : ℝ) • (x - J x))) = 0
    rw [← algebraMap_smul ℂ (2⁻¹ : ℝ) (x - J x), map_smul, map_sub, hJJ, algebraMap_smul]
    simp only [smul_sub]
    module
  · change (2⁻¹ : ℝ) • ((2⁻¹ : ℝ) • (x + J x) - J ((2⁻¹ : ℝ) • (x + J x))) = 0
    rw [← algebraMap_smul ℂ (2⁻¹ : ℝ) (x + J x), map_smul, map_add, hJJ, algebraMap_smul]
    simp only [smul_add]
    module

omit [CompleteSpace H] in
theorem P_plus_add_P_minus (J : H →L[ℂ] H) : P_plus J + P_minus J = 1 := by
  ext x
  change (2⁻¹ : ℝ) • (x + J x) + (2⁻¹ : ℝ) • (x - J x) = x
  simp only [smul_add, smul_sub]
  module

omit [CompleteSpace H] in
theorem P_plus_sub_P_minus (J : H →L[ℂ] H) : P_plus J - P_minus J = J := by
  ext x
  change (2⁻¹ : ℝ) • (x + J x) - (2⁻¹ : ℝ) • (x - J x) = J x
  module

/-- Decomposition of the Krein inner product along the fundamental symmetry `J = P₊ - P₋`:
`kreinInner J x y = ⟪P₊ x, P₊ y⟫_ℂ - ⟪P₋ x, P₋ y⟫_ℂ`. -/
theorem kreinInner_eq_inner_PPlus_sub_PMinus {J : H →L[ℂ] H}
    (hJ_sa : IsSelfAdjoint J) (hJ_sq : J * J = 1) (x y : H) :
    kreinInner J x y = ⟪P_plus J x, P_plus J y⟫_ℂ - ⟪P_minus J x, P_minus J y⟫_ℂ := by
  have hp := P_plus_isStarProjection hJ_sa hJ_sq
  have hm := P_minus_isStarProjection hJ_sa hJ_sq
  have hAdjP : ContinuousLinearMap.adjoint (P_plus J) = P_plus J := by
    rw [← ContinuousLinearMap.star_eq_adjoint]
    exact hp.isSelfAdjoint.star_eq
  have hAdjM : ContinuousLinearMap.adjoint (P_minus J) = P_minus J := by
    rw [← ContinuousLinearMap.star_eq_adjoint]
    exact hm.isSelfAdjoint.star_eq
  have hPP : P_plus J * P_plus J = P_plus J := hp.isIdempotentElem.eq
  have hMM : P_minus J * P_minus J = P_minus J := hm.isIdempotentElem.eq
  have h1 : ⟪P_plus J x, P_plus J y⟫_ℂ = ⟪P_plus J x, y⟫_ℂ := by
    calc
      ⟪P_plus J x, P_plus J y⟫_ℂ
          = ⟪ContinuousLinearMap.adjoint (P_plus J) (P_plus J x), y⟫_ℂ :=
            (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
      _ = ⟪(P_plus J * P_plus J) x, y⟫_ℂ := by rw [hAdjP]; rfl
      _ = ⟪P_plus J x, y⟫_ℂ := by rw [hPP]
  have h2 : ⟪P_minus J x, P_minus J y⟫_ℂ = ⟪P_minus J x, y⟫_ℂ := by
    calc
      ⟪P_minus J x, P_minus J y⟫_ℂ
          = ⟪ContinuousLinearMap.adjoint (P_minus J) (P_minus J x), y⟫_ℂ :=
            (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
      _ = ⟪(P_minus J * P_minus J) x, y⟫_ℂ := by rw [hAdjM]; rfl
      _ = ⟪P_minus J x, y⟫_ℂ := by rw [hMM]
  rw [h1, h2, ← inner_sub_left]
  change ⟪J x, y⟫_ℂ = ⟪(P_plus J - P_minus J) x, y⟫_ℂ
  rw [P_plus_sub_P_minus]

/-- Strict positivity of `kreinInner J` on `range (P_plus J)` and strict negativity on
`range (P_minus J)`. -/
theorem kreinInner_strict_definiteness_on_fundamental_ranges {J : H →L[ℂ] H}
    (hJ_sa : IsSelfAdjoint J) (hJ_sq : J * J = 1) :
    (∀ x : H, P_plus J x = x → x ≠ 0 → 0 < (kreinInner J x x).re) ∧
      (∀ x : H, P_minus J x = x → x ≠ 0 → (kreinInner J x x).re < 0) := by
  have hortho := P_plus_mul_P_minus hJ_sq
  constructor
  · intro x hx hne
    have hm0 : P_minus J x = 0 := by
      calc
        P_minus J x = P_minus J (P_plus J x) := by rw [hx]
        _ = (P_minus J * P_plus J) x := rfl
        _ = 0 := by rw [hortho.2]; rfl
    rw [kreinInner_eq_inner_PPlus_sub_PMinus hJ_sa hJ_sq, hx, hm0, inner_zero_left, sub_zero]
    have hnorm : ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]
      simp
    rw [hnorm, Complex.ofReal_re]
    exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hne)
  · intro x hx hne
    have hp0 : P_plus J x = 0 := by
      calc
        P_plus J x = P_plus J (P_minus J x) := by rw [hx]
        _ = (P_plus J * P_minus J) x := rfl
        _ = 0 := by rw [hortho.1]; rfl
    rw [kreinInner_eq_inner_PPlus_sub_PMinus hJ_sa hJ_sq, hx, hp0, inner_zero_left, zero_sub]
    have hnorm : ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]
      simp
    rw [Complex.neg_re, hnorm, Complex.ofReal_re]
    linarith [sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hne)]

end KreinInnerAndProjectors

/-! ## Section 2: Krein Adjoint and Krein Self-Adjointness -/

section KreinAdjoint

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Krein adjoint `A^{[*]} = J A^* J`. -/
def kreinAdjoint (J A : H →L[ℂ] H) : H →L[ℂ] H :=
  J * ContinuousLinearMap.adjoint A * J

theorem kreinInner_apply_left {J : H →L[ℂ] H} (hJ_sa : IsSelfAdjoint J) (hJ_sq : J * J = 1)
    (A : H →L[ℂ] H) (x y : H) :
    kreinInner J (A x) y = kreinInner J x (kreinAdjoint J A y) := by
  have hAdjJ : ContinuousLinearMap.adjoint J = J := by
    rw [← ContinuousLinearMap.star_eq_adjoint]
    exact hJ_sa.star_eq
  have hJJ : ∀ z : H, J (J z) = z := fun z => congrArg (fun T : H →L[ℂ] H => T z) hJ_sq
  calc
    kreinInner J (A x) y = ⟪J (A x), y⟫_ℂ := rfl
    _ = ⟪A x, ContinuousLinearMap.adjoint J y⟫_ℂ :=
        (ContinuousLinearMap.adjoint_inner_right J (A x) y).symm
    _ = ⟪A x, J y⟫_ℂ := by rw [hAdjJ]
    _ = ⟪x, ContinuousLinearMap.adjoint A (J y)⟫_ℂ :=
        (ContinuousLinearMap.adjoint_inner_right A x (J y)).symm
    _ = ⟪J (J x), ContinuousLinearMap.adjoint A (J y)⟫_ℂ := by rw [hJJ x]
    _ = ⟪J x, ContinuousLinearMap.adjoint J (ContinuousLinearMap.adjoint A (J y))⟫_ℂ :=
        (ContinuousLinearMap.adjoint_inner_right J (J x) _).symm
    _ = ⟪J x, (J * ContinuousLinearMap.adjoint A * J) y⟫_ℂ := by
        rw [hAdjJ]
        rfl

/-- Krein self-adjointness: `[A x, y]_J = [x, A y]_J` for all `x, y : H`. -/
def IsKreinSelfAdjoint (J A : H →L[ℂ] H) : Prop :=
  ∀ x y : H, kreinInner J (A x) y = kreinInner J x (A y)

theorem isKreinSelfAdjoint_iff_kreinAdjoint_eq {J : H →L[ℂ] H}
    (hJ_sa : IsSelfAdjoint J) (hJ_sq : J * J = 1) (A : H →L[ℂ] H) :
    IsKreinSelfAdjoint J A ↔ kreinAdjoint J A = A := by
  have hJJ : ∀ z : H, J (J z) = z := fun z => congrArg (fun T : H →L[ℂ] H => T z) hJ_sq
  constructor
  · intro hKSA
    ext y
    apply ext_inner_left ℂ
    intro x
    have h1 := kreinInner_apply_left hJ_sa hJ_sq A (J x) y
    have h2 := hKSA (J x) y
    have hEq : kreinInner J (J x) (kreinAdjoint J A y) = kreinInner J (J x) (A y) :=
      h1.symm.trans h2
    change ⟪J (J x), kreinAdjoint J A y⟫_ℂ = ⟪J (J x), A y⟫_ℂ at hEq
    rwa [hJJ x] at hEq
  · intro hEq x y
    rw [kreinInner_apply_left hJ_sa hJ_sq A x y, hEq]

/-- Fundamental equivalence: `A` is Krein-self-adjoint iff `J.comp A` (`J * A`) is
Hilbert-self-adjoint. -/
theorem isKreinSelfAdjoint_iff_isSelfAdjoint_comp {J : H →L[ℂ] H}
    (hJ_sa : IsSelfAdjoint J) (hJ_sq : J * J = 1) (A : H →L[ℂ] H) :
    IsKreinSelfAdjoint J A ↔ IsSelfAdjoint (J.comp A) := by
  change IsKreinSelfAdjoint J A ↔ IsSelfAdjoint (J * A)
  rw [isKreinSelfAdjoint_iff_kreinAdjoint_eq hJ_sa hJ_sq]
  have hAdjJ : ContinuousLinearMap.adjoint J = J := by
    rw [← ContinuousLinearMap.star_eq_adjoint]
    exact hJ_sa.star_eq
  constructor
  · intro hKA
    rw [IsSelfAdjoint, star_mul, ContinuousLinearMap.star_eq_adjoint, hJ_sa.star_eq]
    calc
      ContinuousLinearMap.adjoint A * J
          = (J * J) * (ContinuousLinearMap.adjoint A * J) := by rw [hJ_sq, one_mul]
      _ = J * kreinAdjoint J A := by simp only [kreinAdjoint, mul_assoc]
      _ = J * A := by rw [hKA]
  · intro hSA
    have hStar : ContinuousLinearMap.adjoint A * J = J * A := by
      have h := hSA.star_eq
      rw [star_mul, ContinuousLinearMap.star_eq_adjoint, hJ_sa.star_eq] at h
      exact h
    calc
      kreinAdjoint J A = J * (ContinuousLinearMap.adjoint A * J) := by
        simp only [kreinAdjoint, mul_assoc]
      _ = J * (J * A) := by rw [hStar]
      _ = (J * J) * A := by simp only [mul_assoc]
      _ = A := by rw [hJ_sq, one_mul]

end KreinAdjoint

/-! ## Section 3: Krein Spectral Decomposition via `cfc` -/

section KreinSpectralDecomposition

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma algebraMap_le_of_strict_pos {T : H →L[ℂ] H} (hT_sa : IsSelfAdjoint T)
    {c : ℝ} (hPos : ∀ x : H, c * ‖x‖ ^ 2 ≤ (⟪T x, x⟫_ℂ).re) :
    algebraMap ℝ (H →L[ℂ] H) c ≤ T := by
  rw [← sub_nonneg, ContinuousLinearMap.nonneg_iff_isPositive,
    ContinuousLinearMap.isPositive_iff_complex]
  intro x
  have hEq : ⟪(T - algebraMap ℝ (H →L[ℂ] H) c) x, x⟫_ℂ = ⟪T x, x⟫_ℂ - (c : ℂ) * ⟪x, x⟫_ℂ := by
    rw [Algebra.algebraMap_eq_smul_one]
    change ⟪T x - (c : ℂ) • x, x⟫_ℂ = ⟪T x, x⟫_ℂ - (c : ℂ) * ⟪x, x⟫_ℂ
    rw [inner_sub_left, inner_smul_left, Complex.conj_ofReal]
  have hnorm : ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]
    simp
  rw [hEq, hnorm]
  constructor
  · have hconj : star ⟪T x, x⟫_ℂ = ⟪T x, x⟫_ℂ := by
      rw [RCLike.star_def, inner_conj_symm]
      calc ⟪x, T x⟫_ℂ = ⟪ContinuousLinearMap.adjoint T x, x⟫_ℂ :=
            (ContinuousLinearMap.adjoint_inner_left T x x).symm
        _ = ⟪T x, x⟫_ℂ := by rw [← ContinuousLinearMap.star_eq_adjoint, hT_sa.star_eq]
    have himT : (⟪T x, x⟫_ℂ).im = 0 := Complex.conj_eq_iff_im.mp hconj
    refine Complex.ext (by simp) ?_
    simp [himT]
    right
    rw [← Complex.ofReal_pow, Complex.ofReal_im]
  · change 0 ≤ (⟪T x, x⟫_ℂ - (c : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ)).re
    rw [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.ofReal_re]
    linarith [hPos x]

/-- Similarity square-root operator `S = (J * A)^{1/2}` for strictly `J`-positive `A`. -/
def kreinSqrt (J A : H →L[ℂ] H) : H →L[ℂ] H :=
  CFC.sqrt (J * A)

/-- Inverse square-root operator `S⁻¹ = cfc r^{-1/2} (J * A)`. -/
def kreinSqrtInv (J A : H →L[ℂ] H) : H →L[ℂ] H :=
  cfc (fun r : ℝ => (Real.sqrt r)⁻¹) (J * A)

/-- Similar Hilbert-self-adjoint operator `A_tilde = S * J * S`. -/
def kreinSimilarOp (J A : H →L[ℂ] H) : H →L[ℂ] H :=
  kreinSqrt J A * J * kreinSqrt J A

/-- Krein continuous functional calculus `f(A) = S⁻¹ * cfc f (S * J * S) * S` for strictly
`J`-positive Krein-self-adjoint operators. -/
def kreinCFC (J A : H →L[ℂ] H) (f : ℝ → ℝ) : H →L[ℂ] H :=
  kreinSqrtInv J A * cfc f (kreinSimilarOp J A) * kreinSqrt J A

/-- Positive Krein spectral projector `E₊` onto the positive-spectrum sector of `A`. -/
def kreinPosProj (J A : H →L[ℂ] H) : H →L[ℂ] H :=
  kreinCFC J A (fun t : ℝ => if 0 ≤ t then 1 else 0)

/-- Negative Krein spectral projector `E₋` onto the negative-spectrum sector of `A`. -/
def kreinNegProj (J A : H →L[ℂ] H) : H →L[ℂ] H :=
  kreinCFC J A (fun t : ℝ => if t ≤ 0 then 1 else 0)

section StrictJPositiveRegime

private theorem kreinSqrt_props {J A : H →L[ℂ] H}
    (hJ_sa : IsSelfAdjoint J) (hJ_sq : J * J = 1) (hKSA : IsKreinSelfAdjoint J A)
    {c : ℝ} (hc : 0 < c) (hPos : ∀ x : H, c * ‖x‖ ^ 2 ≤ (kreinInner J (A x) x).re) :
    let T := J * A
    let S := kreinSqrt J A
    let S_inv := kreinSqrtInv J A
    let A_tilde := kreinSimilarOp J A
    IsSelfAdjoint T ∧
      0 ≤ T ∧
      S * S = T ∧
      IsSelfAdjoint S ∧
      IsSelfAdjoint S_inv ∧
      S_inv * S = 1 ∧
      S * S_inv = 1 ∧
      IsSelfAdjoint A_tilde ∧
      A_tilde * (S_inv * J * S_inv) = 1 ∧
      (S_inv * J * S_inv) * A_tilde = 1 ∧
      (0 : ℝ) ∉ spectrum ℝ A_tilde ∧
      A = S_inv * A_tilde * S := by
  intro T S S_inv A_tilde
  have hT_sa : IsSelfAdjoint T := (isKreinSelfAdjoint_iff_isSelfAdjoint_comp hJ_sa hJ_sq A).mp hKSA
  have hPos' : ∀ x : H, c * ‖x‖ ^ 2 ≤ (⟪T x, x⟫_ℂ).re := by
    intro x
    simpa [T, kreinInner] using hPos x
  have hc_le : algebraMap ℝ (H →L[ℂ] H) c ≤ T := algebraMap_le_of_strict_pos hT_sa hPos'
  have hT_nn : 0 ≤ T := by
    refine le_trans ?_ hc_le
    rw [Algebra.algebraMap_eq_smul_one]
    exact smul_nonneg hc.le zero_le_one
  have hspecT : ∀ r ∈ spectrum ℝ T, c ≤ r := (algebraMap_le_iff_le_spectrum hT_sa).mp hc_le
  have hSS : S * S = T := CFC.sqrt_mul_sqrt_self T hT_nn
  have hS_sa : IsSelfAdjoint S := (CFC.sqrt_nonneg T).isSelfAdjoint
  have hSinv_sa : IsSelfAdjoint S_inv := cfc_predicate (fun r : ℝ => (Real.sqrt r)⁻¹) T
  have hC_sqrt : ContinuousOn Real.sqrt (spectrum ℝ T) := Real.continuous_sqrt.continuousOn
  have hC_inv : ContinuousOn (fun r : ℝ => (Real.sqrt r)⁻¹) (spectrum ℝ T) := by
    refine hC_sqrt.inv₀ fun r hr => ?_
    exact ne_of_gt (Real.sqrt_pos.mpr (lt_of_lt_of_le hc (hspecT r hr)))
  have hS_eq : S = cfc Real.sqrt T := by
    refine (CFC.sqrt_eq_iff T (cfc Real.sqrt T) hT_nn (cfc_nonneg fun _ _ => Real.sqrt_nonneg _)).mpr ?_
    rw [← cfc_mul Real.sqrt Real.sqrt T hC_sqrt hC_sqrt]
    exact (cfc_congr fun r hr => Real.mul_self_sqrt (spectrum_nonneg_of_nonneg hT_nn hr)).trans
      (cfc_id' ℝ T)
  have hSinvS : S_inv * S = 1 := by
    calc
      S_inv * S = cfc (fun r : ℝ => (Real.sqrt r)⁻¹) T * cfc Real.sqrt T := by
        rw [← hS_eq]
        rfl
      _ = cfc (fun r : ℝ => (Real.sqrt r)⁻¹ * Real.sqrt r) T :=
        (cfc_mul _ _ T hC_inv hC_sqrt).symm
      _ = cfc (fun _ : ℝ => (1 : ℝ)) T := by
        refine cfc_congr fun r hr => ?_
        exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (lt_of_lt_of_le hc (hspecT r hr))).ne'
      _ = 1 := cfc_const_one ℝ T
  have hSSinv : S * S_inv = 1 := by
    calc
      S * S_inv = cfc Real.sqrt T * cfc (fun r : ℝ => (Real.sqrt r)⁻¹) T := by
        rw [← hS_eq]
        rfl
      _ = cfc (fun r : ℝ => Real.sqrt r * (Real.sqrt r)⁻¹) T :=
        (cfc_mul _ _ T hC_sqrt hC_inv).symm
      _ = cfc (fun _ : ℝ => (1 : ℝ)) T := by
        refine cfc_congr fun r hr => ?_
        exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (lt_of_lt_of_le hc (hspecT r hr))).ne'
      _ = 1 := cfc_const_one ℝ T
  have hAtilde_sa : IsSelfAdjoint A_tilde := by
    rw [IsSelfAdjoint, show A_tilde = S * J * S from rfl, star_mul, star_mul,
      hS_sa.star_eq, hJ_sa.star_eq, mul_assoc]
  have hAinvR : A_tilde * (S_inv * J * S_inv) = 1 := by
    calc
      (S * J * S) * (S_inv * J * S_inv)
          = S * J * (S * S_inv) * J * S_inv := by noncomm_ring
      _ = S * (J * J) * S_inv := by rw [hSSinv]; noncomm_ring
      _ = S * S_inv := by rw [hJ_sq, mul_one]
      _ = 1 := hSSinv
  have hAinvL : (S_inv * J * S_inv) * A_tilde = 1 := by
    calc
      (S_inv * J * S_inv) * (S * J * S)
          = S_inv * J * (S_inv * S) * J * S := by noncomm_ring
      _ = S_inv * (J * J) * S := by rw [hSinvS]; noncomm_ring
      _ = S_inv * S := by rw [hJ_sq, mul_one]
      _ = 1 := hSinvS
  have h0_not_mem : (0 : ℝ) ∉ spectrum ℝ A_tilde := by
    intro h0
    rw [spectrum.mem_iff] at h0
    apply h0
    have hEq : algebraMap ℝ (H →L[ℂ] H) 0 - A_tilde = -A_tilde := by simp
    rw [hEq]
    refine IsUnit.neg ⟨⟨A_tilde, S_inv * J * S_inv, hAinvR, hAinvL⟩, rfl⟩
  have hA_eq : A = S_inv * A_tilde * S := by
    calc
      A = (J * J) * A := by rw [hJ_sq, one_mul]
      _ = J * (J * A) := by noncomm_ring
      _ = (S_inv * S) * J * (S * S) := by rw [hSinvS, hSS, one_mul]
      _ = S_inv * (S * J * S) * S := by noncomm_ring
      _ = S_inv * A_tilde * S := rfl
  exact ⟨hT_sa, hT_nn, hSS, hS_sa, hSinv_sa, hSinvS, hSSinv, hAtilde_sa, hAinvR, hAinvL,
    h0_not_mem, hA_eq⟩

/-- **Krein Spectral Functional Calculus & Projector Decomposition (Strict `J`-Positivity)**:
If `A` is Krein-self-adjoint and strictly `J`-positive (`∃ c > 0, ∀ x, c ‖x‖² ≤ Re [A x, x]_J`),
then:
1. `kreinCFC J A` maps `id ↦ A`, `1 ↦ 1`, products to products, sums to sums, always commutes
   with `A`, and preserves Krein self-adjointness.
2. `E₊ = kreinPosProj J A` and `E₋ = kreinNegProj J A` form a complete orthogonal pair of
   Krein-self-adjoint idempotents commuting with `A`, with `J`-nonnegative `E₊` and
   `J`-nonpositive `E₋`. -/
theorem krein_spectral_decomposition_of_strict_pos {J A : H →L[ℂ] H}
    (hJ_sa : IsSelfAdjoint J) (hJ_sq : J * J = 1) (hKSA : IsKreinSelfAdjoint J A)
    {c : ℝ} (hc : 0 < c) (hPos : ∀ x : H, c * ‖x‖ ^ 2 ≤ (kreinInner J (A x) x).re) :
    kreinCFC J A id = A ∧
      kreinCFC J A (fun _ : ℝ => (1 : ℝ)) = 1 ∧
      (∀ f : ℝ → ℝ, kreinCFC J A f * A = A * kreinCFC J A f) ∧
      (∀ f : ℝ → ℝ, ContinuousOn f (spectrum ℝ (kreinSimilarOp J A)) →
        IsKreinSelfAdjoint J (kreinCFC J A f)) ∧
      (kreinPosProj J A * kreinPosProj J A = kreinPosProj J A ∧
        kreinNegProj J A * kreinNegProj J A = kreinNegProj J A ∧
        kreinPosProj J A * kreinNegProj J A = 0 ∧
        kreinNegProj J A * kreinPosProj J A = 0 ∧
        kreinPosProj J A + kreinNegProj J A = 1 ∧
        kreinPosProj J A * A = A * kreinPosProj J A ∧
        kreinNegProj J A * A = A * kreinNegProj J A ∧
        IsKreinSelfAdjoint J (kreinPosProj J A) ∧
        IsKreinSelfAdjoint J (kreinNegProj J A) ∧
        0 ≤ J * kreinPosProj J A ∧
        J * kreinNegProj J A ≤ 0) := by
  obtain ⟨_, _, _, hS_sa, _, hSinvS, hSSinv, hAtilde_sa, _, _, h0_not_mem, hA_eq⟩ :=
    kreinSqrt_props hJ_sa hJ_sq hKSA hc hPos
  let S := kreinSqrt J A
  let S_inv := kreinSqrtInv J A
  let A_tilde := kreinSimilarOp J A
  have hCFC_id : kreinCFC J A id = A := by
    unfold kreinCFC
    change S_inv * cfc (fun t : ℝ => t) A_tilde * S = A
    rw [cfc_id' ℝ A_tilde, ← hA_eq]
  have hCFC_one : kreinCFC J A (fun _ : ℝ => (1 : ℝ)) = 1 := by
    unfold kreinCFC
    change S_inv * cfc (fun _ : ℝ => (1 : ℝ)) A_tilde * S = 1
    rw [cfc_const_one ℝ A_tilde, mul_one, hSinvS]
  have hCFC_comm : ∀ f : ℝ → ℝ, kreinCFC J A f * A = A * kreinCFC J A f := by
    intro f
    have hComm : Commute (cfc f A_tilde) A_tilde :=
      Commute.cfc_real (Commute.refl A_tilde) f
    unfold kreinCFC
    change (S_inv * cfc f A_tilde * S) * A = A * (S_inv * cfc f A_tilde * S)
    conv_lhs => rhs; rw [hA_eq]
    conv_rhs => lhs; rw [hA_eq]
    calc
      (S_inv * cfc f A_tilde * S) * (S_inv * A_tilde * S)
          = S_inv * cfc f A_tilde * (S * S_inv) * A_tilde * S := by noncomm_ring
      _ = S_inv * (cfc f A_tilde * A_tilde) * S := by rw [hSSinv]; noncomm_ring
      _ = S_inv * (A_tilde * cfc f A_tilde) * S := by rw [hComm.eq]
      _ = S_inv * A_tilde * (S * S_inv) * cfc f A_tilde * S := by rw [hSSinv]; noncomm_ring
      _ = (S_inv * A_tilde * S) * (S_inv * cfc f A_tilde * S) := by noncomm_ring
  have hCFC_ksa : ∀ f : ℝ → ℝ, ContinuousOn f (spectrum ℝ A_tilde) →
      IsKreinSelfAdjoint J (kreinCFC J A f) := by
    intro f hf
    rw [isKreinSelfAdjoint_iff_isSelfAdjoint_comp hJ_sa hJ_sq]
    have hgCont : ContinuousOn (fun t : ℝ => f t * t⁻¹) (spectrum ℝ A_tilde) :=
      hf.mul (continuousOn_inv₀.mono fun t ht h0 => h0_not_mem (h0 ▸ ht))
    have hFactor : cfc f A_tilde = A_tilde * cfc (fun t : ℝ => f t * t⁻¹) A_tilde := by
      have hCId : ContinuousOn (fun t : ℝ => t) (spectrum ℝ A_tilde) := continuous_id.continuousOn
      calc
        cfc f A_tilde = cfc (fun t : ℝ => t * (f t * t⁻¹)) A_tilde := by
          refine cfc_congr fun t ht => ?_
          have hne : t ≠ 0 := fun h0 => h0_not_mem (h0 ▸ ht)
          field_simp
        _ = cfc (fun t : ℝ => t) A_tilde * cfc (fun t : ℝ => f t * t⁻¹) A_tilde :=
          cfc_mul _ _ A_tilde hCId hgCont
        _ = A_tilde * cfc (fun t : ℝ => f t * t⁻¹) A_tilde := by rw [cfc_id' ℝ A_tilde]
    have hJE_eq : J.comp (kreinCFC J A f) = S * cfc (fun t : ℝ => f t * t⁻¹) A_tilde * S := by
      change J * (S_inv * cfc f A_tilde * S) = S * cfc (fun t : ℝ => f t * t⁻¹) A_tilde * S
      rw [hFactor]
      calc
        J * (S_inv * (A_tilde * cfc (fun t : ℝ => f t * t⁻¹) A_tilde) * S)
            = J * S_inv * (S * J * S) * cfc (fun t : ℝ => f t * t⁻¹) A_tilde * S := by
              change J * (S_inv * ((S * J * S) * cfc (fun t : ℝ => f t * t⁻¹) A_tilde) * S) = _
              noncomm_ring
        _ = (J * (S_inv * S) * J) * S * cfc (fun t : ℝ => f t * t⁻¹) A_tilde * S := by
            noncomm_ring
        _ = (J * J) * S * cfc (fun t : ℝ => f t * t⁻¹) A_tilde * S := by
            rw [hSinvS, mul_one]
        _ = S * cfc (fun t : ℝ => f t * t⁻¹) A_tilde * S := by rw [hJ_sq, one_mul]
    rw [hJE_eq]
    have hG_sa : IsSelfAdjoint (cfc (fun t : ℝ => f t * t⁻¹) A_tilde) :=
      cfc_predicate _ A_tilde
    rw [IsSelfAdjoint, star_mul, star_mul, hS_sa.star_eq, hG_sa.star_eq, mul_assoc]
  have hCFC_mul : ∀ f g : ℝ → ℝ,
      ContinuousOn f (spectrum ℝ A_tilde) → ContinuousOn g (spectrum ℝ A_tilde) →
      kreinCFC J A (fun t => f t * g t) = kreinCFC J A f * kreinCFC J A g := by
    intro f g hf hg
    unfold kreinCFC
    change S_inv * cfc (fun t => f t * g t) A_tilde * S =
      (S_inv * cfc f A_tilde * S) * (S_inv * cfc g A_tilde * S)
    rw [cfc_mul f g A_tilde hf hg]
    calc
      S_inv * (cfc f A_tilde * cfc g A_tilde) * S
          = S_inv * cfc f A_tilde * (S * S_inv) * cfc g A_tilde * S := by
            rw [hSSinv]; noncomm_ring
      _ = (S_inv * cfc f A_tilde * S) * (S_inv * cfc g A_tilde * S) := by noncomm_ring
  have hCFC_add : ∀ f g : ℝ → ℝ,
      ContinuousOn f (spectrum ℝ A_tilde) → ContinuousOn g (spectrum ℝ A_tilde) →
      kreinCFC J A (fun t => f t + g t) = kreinCFC J A f + kreinCFC J A g := by
    intro f g hf hg
    unfold kreinCFC
    change S_inv * cfc (fun t => f t + g t) A_tilde * S =
      S_inv * cfc f A_tilde * S + S_inv * cfc g A_tilde * S
    rw [cfc_add (a := A_tilde) (f := f) (g := g)]
    noncomm_ring
  have hChiPos_cont : ContinuousOn (fun t : ℝ => if 0 ≤ t then (1 : ℝ) else 0) (spectrum ℝ A_tilde) := by
    intro t ht
    have hne : t ≠ 0 := fun h0 => h0_not_mem (h0 ▸ ht)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hEv : ∀ᶠ s in 𝓝 t, (if 0 ≤ s then (1 : ℝ) else 0) = 0 := by
        filter_upwards [eventually_lt_nhds hlt] with s hs
        simp [not_le.mpr hs]
      exact (continuousWithinAt_const.congr_of_eventuallyEq (hEv.filter_mono nhdsWithin_le_nhds)
        (by simp [not_le.mpr hlt]))
    · have hEv : ∀ᶠ s in 𝓝 t, (if 0 ≤ s then (1 : ℝ) else 0) = 1 := by
        filter_upwards [eventually_gt_nhds hgt] with s hs
        simp [le_of_lt hs]
      exact (continuousWithinAt_const.congr_of_eventuallyEq (hEv.filter_mono nhdsWithin_le_nhds)
        (by simp [le_of_lt hgt]))
  have hChiNeg_cont : ContinuousOn (fun t : ℝ => if t ≤ 0 then (1 : ℝ) else 0) (spectrum ℝ A_tilde) := by
    intro t ht
    have hne : t ≠ 0 := fun h0 => h0_not_mem (h0 ▸ ht)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hEv : ∀ᶠ s in 𝓝 t, (if s ≤ 0 then (1 : ℝ) else 0) = 1 := by
        filter_upwards [eventually_lt_nhds hlt] with s hs
        simp [le_of_lt hs]
      exact (continuousWithinAt_const.congr_of_eventuallyEq (hEv.filter_mono nhdsWithin_le_nhds)
        (by simp [le_of_lt hlt]))
    · have hEv : ∀ᶠ s in 𝓝 t, (if s ≤ 0 then (1 : ℝ) else 0) = 0 := by
        filter_upwards [eventually_gt_nhds hgt] with s hs
        simp [not_le.mpr hs]
      exact (continuousWithinAt_const.congr_of_eventuallyEq (hEv.filter_mono nhdsWithin_le_nhds)
        (by simp [not_le.mpr hgt]))
  refine ⟨hCFC_id, hCFC_one, hCFC_comm, hCFC_ksa, ?_, ?_, ?_, ?_, ?_,
    hCFC_comm _, hCFC_comm _,
    hCFC_ksa _ hChiPos_cont, hCFC_ksa _ hChiNeg_cont, ?_, ?_⟩
  · unfold kreinPosProj
    rw [← hCFC_mul _ _ hChiPos_cont hChiPos_cont]
    congr 1
    ext t
    split_ifs <;> norm_num
  · unfold kreinNegProj
    rw [← hCFC_mul _ _ hChiNeg_cont hChiNeg_cont]
    congr 1
    ext t
    split_ifs <;> norm_num
  · unfold kreinPosProj kreinNegProj
    rw [← hCFC_mul _ _ hChiPos_cont hChiNeg_cont]
    have hZero : kreinCFC J A (fun t : ℝ => (if 0 ≤ t then (1 : ℝ) else 0) *
        (if t ≤ 0 then (1 : ℝ) else 0)) = kreinCFC J A (fun _ : ℝ => (0 : ℝ)) := by
      unfold kreinCFC
      congr 2
      refine cfc_congr fun t ht => ?_
      have hne : t ≠ 0 := fun h0 => h0_not_mem (h0 ▸ ht)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · simp [not_le.mpr hlt]
      · simp [not_le.mpr hgt]
    rw [hZero]
    unfold kreinCFC
    rw [cfc_const_zero ℝ A_tilde]
    simp
  · unfold kreinPosProj kreinNegProj
    rw [← hCFC_mul _ _ hChiNeg_cont hChiPos_cont]
    have hZero : kreinCFC J A (fun t : ℝ => (if t ≤ 0 then (1 : ℝ) else 0) *
        (if 0 ≤ t then (1 : ℝ) else 0)) = kreinCFC J A (fun _ : ℝ => (0 : ℝ)) := by
      unfold kreinCFC
      congr 2
      refine cfc_congr fun t ht => ?_
      have hne : t ≠ 0 := fun h0 => h0_not_mem (h0 ▸ ht)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · simp [not_le.mpr hlt]
      · simp [not_le.mpr hgt]
    rw [hZero]
    unfold kreinCFC
    rw [cfc_const_zero ℝ A_tilde]
    simp
  · unfold kreinPosProj kreinNegProj
    rw [← hCFC_add _ _ hChiPos_cont hChiNeg_cont]
    have hOne : kreinCFC J A (fun t : ℝ => (if 0 ≤ t then (1 : ℝ) else 0) +
        (if t ≤ 0 then (1 : ℝ) else 0)) = kreinCFC J A (fun _ : ℝ => (1 : ℝ)) := by
      unfold kreinCFC
      congr 2
      refine cfc_congr fun t ht => ?_
      have hne : t ≠ 0 := fun h0 => h0_not_mem (h0 ▸ ht)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · simp [not_le.mpr hlt, le_of_lt hlt]
      · simp [le_of_lt hgt, not_le.mpr hgt]
    rw [hOne, hCFC_one]
  · -- `0 ≤ J * E₊`: `J * E₊ = S * cfc (chiPos / id) A_tilde * S` and `chiPos t / t ≥ 0`.
    have hgCont : ContinuousOn (fun t : ℝ => (if 0 ≤ t then (1 : ℝ) else 0) * t⁻¹)
        (spectrum ℝ A_tilde) :=
      hChiPos_cont.mul (continuousOn_inv₀.mono fun t ht h0 => h0_not_mem (h0 ▸ ht))
    have hFactor : cfc (fun t : ℝ => if 0 ≤ t then (1 : ℝ) else 0) A_tilde =
        A_tilde * cfc (fun t : ℝ => (if 0 ≤ t then (1 : ℝ) else 0) * t⁻¹) A_tilde := by
      have hCId : ContinuousOn (fun t : ℝ => t) (spectrum ℝ A_tilde) := continuous_id.continuousOn
      calc
        cfc (fun t : ℝ => if 0 ≤ t then (1 : ℝ) else 0) A_tilde
            = cfc (fun t : ℝ => t * ((if 0 ≤ t then (1 : ℝ) else 0) * t⁻¹)) A_tilde := by
              refine cfc_congr fun t ht => ?_
              have hne : t ≠ 0 := fun h0 => h0_not_mem (h0 ▸ ht)
              field_simp
        _ = cfc (fun t : ℝ => t) A_tilde *
              cfc (fun t : ℝ => (if 0 ≤ t then (1 : ℝ) else 0) * t⁻¹) A_tilde :=
          cfc_mul _ _ A_tilde hCId hgCont
        _ = A_tilde * cfc (fun t : ℝ => (if 0 ≤ t then (1 : ℝ) else 0) * t⁻¹) A_tilde := by
          rw [cfc_id' ℝ A_tilde]
    have hJE_eq : J * kreinPosProj J A =
        S * cfc (fun t : ℝ => (if 0 ≤ t then (1 : ℝ) else 0) * t⁻¹) A_tilde * S := by
      unfold kreinPosProj kreinCFC
      change J * (S_inv * cfc (fun t : ℝ => if 0 ≤ t then (1 : ℝ) else 0) A_tilde * S) = _
      rw [hFactor]
      calc
        J * (S_inv * (A_tilde * cfc (fun t : ℝ => (if 0 ≤ t then (1 : ℝ) else 0) * t⁻¹) A_tilde) * S)
            = (J * (S_inv * S) * J) * S *
                cfc (fun t : ℝ => (if 0 ≤ t then (1 : ℝ) else 0) * t⁻¹) A_tilde * S := by
              change J * (S_inv * ((S * J * S) *
                cfc (fun t : ℝ => (if 0 ≤ t then (1 : ℝ) else 0) * t⁻¹) A_tilde) * S) = _
              noncomm_ring
        _ = (J * J) * S * cfc (fun t : ℝ => (if 0 ≤ t then (1 : ℝ) else 0) * t⁻¹) A_tilde * S := by
            rw [hSinvS, mul_one]
        _ = S * cfc (fun t : ℝ => (if 0 ≤ t then (1 : ℝ) else 0) * t⁻¹) A_tilde * S := by
            rw [hJ_sq, one_mul]
    rw [hJE_eq]
    have hG_nn : 0 ≤ cfc (fun t : ℝ => (if 0 ≤ t then (1 : ℝ) else 0) * t⁻¹) A_tilde := by
      refine cfc_nonneg fun t _ => ?_
      split_ifs with ht
      · simpa using inv_nonneg.mpr ht
      · simp
    have htmp := star_left_conjugate_nonneg hG_nn S
    rw [hS_sa.star_eq] at htmp
    exact htmp
  · -- `J * E₋ ≤ 0`: `-(J * E₋) = S * cfc (-chiNeg / id) A_tilde * S ≥ 0`.
    have hgCont : ContinuousOn (fun t : ℝ => -((if t ≤ 0 then (1 : ℝ) else 0) * t⁻¹))
        (spectrum ℝ A_tilde) :=
      (hChiNeg_cont.mul (continuousOn_inv₀.mono fun t ht h0 => h0_not_mem (h0 ▸ ht))).neg
    have hFactor : -(cfc (fun t : ℝ => if t ≤ 0 then (1 : ℝ) else 0) A_tilde) =
        A_tilde * cfc (fun t : ℝ => -((if t ≤ 0 then (1 : ℝ) else 0) * t⁻¹)) A_tilde := by
      have hCId : ContinuousOn (fun t : ℝ => t) (spectrum ℝ A_tilde) := continuous_id.continuousOn
      calc
        -(cfc (fun t : ℝ => if t ≤ 0 then (1 : ℝ) else 0) A_tilde)
            = cfc (fun t : ℝ => -(if t ≤ 0 then (1 : ℝ) else 0)) A_tilde :=
              (cfc_neg _ A_tilde).symm
        _ = cfc (fun t : ℝ => t * -((if t ≤ 0 then (1 : ℝ) else 0) * t⁻¹)) A_tilde := by
              refine cfc_congr fun t ht => ?_
              have hne : t ≠ 0 := fun h0 => h0_not_mem (h0 ▸ ht)
              field_simp
        _ = cfc (fun t : ℝ => t) A_tilde *
              cfc (fun t : ℝ => -((if t ≤ 0 then (1 : ℝ) else 0) * t⁻¹)) A_tilde :=
          cfc_mul _ _ A_tilde hCId hgCont
        _ = A_tilde * cfc (fun t : ℝ => -((if t ≤ 0 then (1 : ℝ) else 0) * t⁻¹)) A_tilde := by
          rw [cfc_id' ℝ A_tilde]
    have hJE_eq : -(J * kreinNegProj J A) =
        S * cfc (fun t : ℝ => -((if t ≤ 0 then (1 : ℝ) else 0) * t⁻¹)) A_tilde * S := by
      unfold kreinNegProj kreinCFC
      change -(J * (S_inv * cfc (fun t : ℝ => if t ≤ 0 then (1 : ℝ) else 0) A_tilde * S)) = _
      calc
        -(J * (S_inv * cfc (fun t : ℝ => if t ≤ 0 then (1 : ℝ) else 0) A_tilde * S))
            = J * (S_inv * (-(cfc (fun t : ℝ => if t ≤ 0 then (1 : ℝ) else 0) A_tilde)) * S) := by
              noncomm_ring
        _ = J * (S_inv * (A_tilde *
              cfc (fun t : ℝ => -((if t ≤ 0 then (1 : ℝ) else 0) * t⁻¹)) A_tilde) * S) := by
            rw [hFactor]
        _ = (J * (S_inv * S) * J) * S *
              cfc (fun t : ℝ => -((if t ≤ 0 then (1 : ℝ) else 0) * t⁻¹)) A_tilde * S := by
            change J * (S_inv * ((S * J * S) *
              cfc (fun t : ℝ => -((if t ≤ 0 then (1 : ℝ) else 0) * t⁻¹)) A_tilde) * S) = _
            noncomm_ring
        _ = (J * J) * S *
              cfc (fun t : ℝ => -((if t ≤ 0 then (1 : ℝ) else 0) * t⁻¹)) A_tilde * S := by
            rw [hSinvS, mul_one]
        _ = S * cfc (fun t : ℝ => -((if t ≤ 0 then (1 : ℝ) else 0) * t⁻¹)) A_tilde * S := by
            rw [hJ_sq, one_mul]
    rw [← neg_nonneg, hJE_eq]
    have hG_nn : 0 ≤ cfc (fun t : ℝ => -((if t ≤ 0 then (1 : ℝ) else 0) * t⁻¹)) A_tilde := by
      refine cfc_nonneg fun t _ => ?_
      split_ifs with ht
      · simpa using neg_nonneg.mpr (inv_nonpos.mpr ht)
      · simp
    have htmp := star_left_conjugate_nonneg hG_nn S
    rw [hS_sa.star_eq] at htmp
    exact htmp

end StrictJPositiveRegime

section JCommutingRegime

/-- **Krein Spectral Projector Decomposition (`J`-Commuting Regime)**:
If `A` is Krein-self-adjoint and commutes with `J` (`J * A = A * J`), then `A` is
Hilbert-self-adjoint, and for every `{0, 1}`-valued function `f : ℝ → ℝ` continuous on
`spectrum ℝ A`, `cfc f A` is an orthogonal star projection commuting with both `A` and `J` and
is Krein-self-adjoint. -/
theorem krein_spectral_projection_of_comm_J {J A : H →L[ℂ] H}
    (hJ_sa : IsSelfAdjoint J) (hJ_sq : J * J = 1)
    (hKSA : IsKreinSelfAdjoint J A) (hComm : J * A = A * J) :
    IsSelfAdjoint A ∧
      ∀ (f : ℝ → ℝ), ContinuousOn f (spectrum ℝ A) →
        (∀ r ∈ spectrum ℝ A, f r = 0 ∨ f r = 1) →
        IsStarProjection (cfc f A) ∧
          cfc f A * A = A * cfc f A ∧
          J * cfc f A = cfc f A * J ∧
          IsKreinSelfAdjoint J (cfc f A) := by
  have hJA_sa : IsSelfAdjoint (J * A) :=
    (isKreinSelfAdjoint_iff_isSelfAdjoint_comp hJ_sa hJ_sq A).mp hKSA
  have hAdjJ : ContinuousLinearMap.adjoint J = J := by
    rw [← ContinuousLinearMap.star_eq_adjoint]
    exact hJ_sa.star_eq
  have hA_sa : IsSelfAdjoint A := by
    have h1 : star A * J = J * A := by
      have h := hJA_sa.star_eq
      rw [star_mul, hJ_sa.star_eq] at h
      exact h
    calc
      star A = star A * (J * J) := by rw [hJ_sq, mul_one]
      _ = (star A * J) * J := by noncomm_ring
      _ = (J * A) * J := by rw [h1]
      _ = (A * J) * J := by rw [hComm]
      _ = A * (J * J) := by noncomm_ring
      _ = A := by rw [hJ_sq, mul_one]
  refine ⟨hA_sa, fun f hf h01 => ?_⟩
  have hP_sa : IsSelfAdjoint (cfc f A) := cfc_predicate f A
  have hP_idem : IsIdempotentElem (cfc f A) := by
    rw [IsIdempotentElem, ← cfc_mul f f A hf hf]
    refine (cfc_congr fun r hr => ?_).trans (by rfl)
    rcases h01 r hr with h_eq | h_eq <;> simp [h_eq]
  have hCommA : cfc f A * A = A * cfc f A :=
    (Commute.cfc_real (Commute.refl A) f).eq
  have hCommJ : J * cfc f A = cfc f A * J :=
    (Commute.cfc_real hComm.symm f).eq.symm
  have hP_ksa : IsKreinSelfAdjoint J (cfc f A) := by
    rw [isKreinSelfAdjoint_iff_isSelfAdjoint_comp hJ_sa hJ_sq]
    change IsSelfAdjoint (J * cfc f A)
    rw [IsSelfAdjoint, star_mul, hP_sa.star_eq, hJ_sa.star_eq, hCommJ]
  exact ⟨⟨hP_idem, hP_sa⟩, hCommA, hCommJ, hP_ksa⟩

end JCommutingRegime

end KreinSpectralDecomposition

/-! ## Section 4: Concrete `Matrix (Fin 2) (Fin 2) ℂ` Indefinite & Non-Commutativity Witness (`T16`) -/

section ConcreteMatrixWitness

/-- Concrete fundamental symmetry `J₂ = diag(1, -1)` on `ℂ²`. -/
def J2Mat : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 0; 0, -1]

/-- Concrete strictly `J`-positive Krein-self-adjoint matrix `A₂ = !![2, 1; -1, -2]` on `ℂ²`
with `[J₂, A₂] ≠ 0`. -/
def A2Mat : Matrix (Fin 2) (Fin 2) ℂ :=
  !![2, 1; -1, -2]

/-- Bounded operator lift of `J2Mat` on `EuclideanSpace ℂ (Fin 2)`. -/
def J2Op : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  J2Mat.toEuclideanLin.toContinuousLinearMap

/-- Bounded operator lift of `A2Mat` on `EuclideanSpace ℂ (Fin 2)`. -/
def A2Op : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  A2Mat.toEuclideanLin.toContinuousLinearMap

theorem J2Mat_sq : J2Mat * J2Mat = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J2Mat, Matrix.mul_apply, Fin.sum_univ_two]

theorem J2Mat_hermitian : J2Matᴴ = J2Mat := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J2Mat, Matrix.conjTranspose_apply]

theorem J2Mat_A2Mat_hermitian : (J2Mat * A2Mat)ᴴ = J2Mat * A2Mat := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [J2Mat, A2Mat, Matrix.conjTranspose_apply, Matrix.mul_apply, Fin.sum_univ_two]

/-- Explicit `T16` non-commutativity witness in `Matrix (Fin 2) (Fin 2) ℂ` showing that `J₂` and
strictly `J`-positive `A₂` do not commute (`J₂ * A₂ ≠ A₂ * J₂`). -/
theorem matrix2_krein_noncomm_witness :
    J2Mat * A2Mat ≠ A2Mat * J2Mat := by
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h
  simp [J2Mat, A2Mat, Matrix.mul_apply, Fin.sum_univ_two] at h01
  norm_num at h01

theorem J2Op_isSelfAdjoint : IsSelfAdjoint J2Op := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
  ext x i
  have hAdj := congrArg (fun T : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) => (T x).ofLp i)
    (Matrix.toEuclideanLin_conjTranspose_eq_adjoint J2Mat)
  rw [J2Mat_hermitian] at hAdj
  exact hAdj.symm

theorem J2Op_sq : J2Op * J2Op = 1 := by
  ext x i
  change (J2Mat.toEuclideanLin (J2Mat.toEuclideanLin x)).ofLp i = x.ofLp i
  fin_cases i <;>
    simp [J2Mat, Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]

/-- Concrete `T13` indefinite signature witness: `e₀` has `kreinInner J2Op e₀ e₀ = 1` (`> 0`)
and `e₁` has `kreinInner J2Op e₁ e₁ = -1` (`< 0`), distinct from the Hilbert norm squared. -/
theorem J2Op_indefinite_witness :
    let e0 : EuclideanSpace ℂ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℂ).symm ![1, 0]
    let e1 : EuclideanSpace ℂ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℂ).symm ![0, 1]
    (kreinInner J2Op e0 e0).re = 1 ∧
      (kreinInner J2Op e1 e1).re = -1 ∧
      (⟪e0, e0⟫_ℂ).re = 1 ∧
      (⟪e1, e1⟫_ℂ).re = 1 := by
  intro e0 e1
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [kreinInner, J2Op, J2Mat, e0, PiLp.inner_apply, Matrix.toEuclideanLin, Fin.sum_univ_two]
  · simp [kreinInner, J2Op, J2Mat, e1, PiLp.inner_apply, Matrix.toEuclideanLin, Fin.sum_univ_two]
  · rw [PiLp.inner_apply]; simp [e0, Fin.sum_univ_two]
  · rw [PiLp.inner_apply]; simp [e1, Fin.sum_univ_two]

end ConcreteMatrixWitness

end InfoGeometry.Krein.KreinSpectralDecompositionBridge
