/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Covariant iso(3,1) Souriau Pairing

Production formalization of the covariant Poincaré Lie-algebra temperature pairing
`⟨ζ, Q⟩ + α_p Z + α_n N` over Minkowski spacetime `(+, -, -, -)`:

1. **Minkowski Metric & Lorentz Transformations**:
   `eta4 = diag(1, -1, -1, -1)`, `IsLorentzMatrix Λ`, `IsProperOrthochronousLorentz Λ`,
   and `IsFutureTimelike β`.
2. **Poincaré Temperature & Charge Carriers**:
   `PoincareLieTemp` (`β^μ`, skew-symmetric thermal vorticity `Ω^{μν}`, scalar nuclear
   fugacities `α_p, α_n`) and `PoincareCharge` (`P^μ`, skew-symmetric angular-momentum
   bivector `M^{μν}`, scalar nuclear charges `Z, N`).
3. **Lorentz Invariance & Future-Timelike Preservation**:
   `lorentzActTemp_preserves_futureTimelike` (including `minkDot4 (Λ *ᵥ β) (Λ *ᵥ β) = minkDot4 β β`)
   and `covariantSouriauPairing_lorentz_invariant`.
4. **Rest-Frame Grand Potential & Massieu Free-Energy Reduction**:
   `covariantSouriauPairing_rest_with_boost_term`,
   `covariantSouriauPairing_rest_eq_grand_potential`, and
   `covariantSouriau_massieu_free_energy`.
-/

set_option autoImplicit false

namespace InfoGeometry.Physics.CovariantSouriauPoincarePairing

open scoped BigOperators Matrix

-- ============================================================================
-- Section 1: Minkowski Inner Product, Metric, and Non-Commutativity Witness
-- ============================================================================

def dot3 (u v : Fin 3 → ℝ) : ℝ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

def minkDot4 (a b : Fin 4 → ℝ) : ℝ :=
  a 0 * b 0 - a 1 * b 1 - a 2 * b 2 - a 3 * b 3

def mat4RE01 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0

def mat4RE10 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => if i = 1 ∧ j = 0 then 1 else 0

/-- Non-commutativity witness for `Matrix (Fin 4) (Fin 4) ℝ` (Trap T16). -/
theorem matrix4R_noncommute : mat4RE01 * mat4RE10 ≠ mat4RE10 * mat4RE01 := by
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 0 0) h
  simp [mat4RE01, mat4RE10, Matrix.mul_apply] at h00

def eta4 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![1, -1, -1, -1]

theorem eta4_transpose : eta4ᵀ = eta4 := by
  unfold eta4
  simp

theorem eta4_mul_eta4 : eta4 * eta4 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [eta4, Matrix.mul_apply, Fin.sum_univ_four]

theorem minkDot4_eq_dotProduct_eta4_mulVec (a b : Fin 4 → ℝ) :
    minkDot4 a b = dotProduct a (eta4 *ᵥ b) := by
  unfold minkDot4 eta4 dotProduct Matrix.mulVec
  simp [Fin.sum_univ_four]
  ring

def IsLorentzMatrix (Λ : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  Λᵀ * eta4 * Λ = eta4

def IsProperOrthochronousLorentz (Λ : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  IsLorentzMatrix Λ ∧ Λ.det = 1 ∧ 0 < Λ 0 0

def IsFutureTimelike (β : Fin 4 → ℝ) : Prop :=
  0 < minkDot4 β β ∧ 0 < β 0

theorem isLorentzMatrix_mul_eta4_mul_transpose {Λ : Matrix (Fin 4) (Fin 4) ℝ}
    (hΛ : IsLorentzMatrix Λ) : Λ * eta4 * Λᵀ = eta4 := by
  have hleft : (eta4 * Λᵀ * eta4) * Λ = 1 := by
    calc (eta4 * Λᵀ * eta4) * Λ = eta4 * (Λᵀ * eta4 * Λ) := by simp [Matrix.mul_assoc]
      _ = eta4 * eta4 := by rw [hΛ]
      _ = 1 := eta4_mul_eta4
  have hright : Λ * (eta4 * Λᵀ * eta4) = 1 := mul_eq_one_comm.mp hleft
  calc Λ * eta4 * Λᵀ = (Λ * (eta4 * Λᵀ * eta4)) * eta4 := by
        simp [Matrix.mul_assoc, eta4_mul_eta4]
    _ = 1 * eta4 := by rw [hright]
    _ = eta4 := Matrix.one_mul eta4

theorem minkDot4_lorentz_invariant {Λ : Matrix (Fin 4) (Fin 4) ℝ}
    (hΛ : IsLorentzMatrix Λ) (a b : Fin 4 → ℝ) :
    minkDot4 (Λ *ᵥ a) (Λ *ᵥ b) = minkDot4 a b := by
  rw [minkDot4_eq_dotProduct_eta4_mulVec, minkDot4_eq_dotProduct_eta4_mulVec]
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, hΛ]

-- ============================================================================
-- Section 2: Poincaré Temperature & Charge Structures and Covariant Pairing
-- ============================================================================

structure PoincareLieTemp where
  beta : Fin 4 → ℝ
  omega : Matrix (Fin 4) (Fin 4) ℝ
  omega_skew : omegaᵀ = -omega
  alphaP : ℝ
  alphaN : ℝ

instance : Inhabited PoincareLieTemp where
  default :=
    { beta := ![1, 0, 0, 0]
      omega := 0
      omega_skew := by simp
      alphaP := 0
      alphaN := 0 }

structure PoincareCharge where
  P : Fin 4 → ℝ
  M : Matrix (Fin 4) (Fin 4) ℝ
  M_skew : Mᵀ = -M
  Z : ℝ
  N : ℝ

instance : Inhabited PoincareCharge where
  default :=
    { P := ![1, 0, 0, 0]
      M := 0
      M_skew := by simp
      Z := 0
      N := 0 }

noncomputable def covariantSouriauPairing (ζ : PoincareLieTemp) (Q : PoincareCharge) : ℝ :=
  minkDot4 ζ.beta Q.P +
    (1 / 2 : ℝ) * ∑ μ : Fin 4, ∑ ν : Fin 4, (eta4 μ μ * eta4 ν ν * ζ.omega μ ν) * Q.M μ ν +
    ζ.alphaP * Q.Z + ζ.alphaN * Q.N

private lemma bivector_contraction_eq_neg_trace
    (Ω M : Matrix (Fin 4) (Fin 4) ℝ) (hM : Mᵀ = -M) :
    ∑ μ : Fin 4, ∑ ν : Fin 4, (eta4 μ μ * eta4 ν ν * Ω μ ν) * M μ ν =
      -Matrix.trace ((eta4 * Ω * eta4) * M) := by
  have hM_entry : ∀ μ ν : Fin 4, M μ ν = -M ν μ := by
    intro μ ν
    have h := congrArg (fun X : Matrix (Fin 4) (Fin 4) ℝ => X ν μ) hM
    simpa [Matrix.transpose_apply, neg_eq_iff_eq_neg] using h
  have hlower : ∀ μ ν : Fin 4, (eta4 * Ω * eta4) μ ν = eta4 μ μ * eta4 ν ν * Ω μ ν := by
    intro μ ν
    fin_cases μ <;> fin_cases ν <;>
      simp [eta4, Matrix.mul_apply, Fin.sum_univ_four]
  trans -∑ μ : Fin 4, ((eta4 * Ω * eta4) * M) μ μ
  swap
  · rfl
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Matrix.mul_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [hlower μ ν, hM_entry μ ν]
  ring

-- ============================================================================
-- Section 3: Rest-Frame Constructors & Lorentz Group Actions
-- ============================================================================

def bivectorMat (v_rot v_boost : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, v_boost 0, v_boost 1, v_boost 2;
     -v_boost 0, 0, v_rot 2, -v_rot 1;
     -v_boost 1, -v_rot 2, 0, v_rot 0;
     -v_boost 2, v_rot 1, -v_rot 0, 0]

theorem bivectorMat_skew (v_rot v_boost : Fin 3 → ℝ) :
    (bivectorMat v_rot v_boost)ᵀ = -bivectorMat v_rot v_boost := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [bivectorMat]

noncomputable def restFrameSouriauTemp (T : ℝ) (ω a : Fin 3 → ℝ) (μp μn : ℝ) :
    PoincareLieTemp where
  beta := ![1 / T, 0, 0, 0]
  omega := bivectorMat (fun i => -ω i / T) (fun i => a i / T)
  omega_skew := bivectorMat_skew _ _
  alphaP := -μp / T
  alphaN := -μn / T

def restFramePoincareCharge (E : ℝ) (P3 J K : Fin 3 → ℝ) (Z N : ℝ) :
    PoincareCharge where
  P := ![E, P3 0, P3 1, P3 2]
  M := bivectorMat J K
  M_skew := bivectorMat_skew J K
  Z := Z
  N := N

theorem restFrameSouriauTemp_isFutureTimelike {T : ℝ} (hT : 0 < T)
    (ω a : Fin 3 → ℝ) (μp μn : ℝ) :
    IsFutureTimelike (restFrameSouriauTemp T ω a μp μn).beta ∧
      minkDot4 (restFrameSouriauTemp T ω a μp μn).beta
        (restFrameSouriauTemp T ω a μp μn).beta = 1 / T ^ 2 := by
  have hTinv : 0 < 1 / T := div_pos one_pos hT
  have hsq : minkDot4 (restFrameSouriauTemp T ω a μp μn).beta
      (restFrameSouriauTemp T ω a μp μn).beta = 1 / T ^ 2 := by
    simp [minkDot4, restFrameSouriauTemp]
    ring
  refine ⟨⟨?_, ?_⟩, hsq⟩
  · rw [hsq]
    exact div_pos one_pos (sq_pos_of_pos hT)
  · simpa [restFrameSouriauTemp] using hTinv

private lemma skew_conj_transpose (Λ X : Matrix (Fin 4) (Fin 4) ℝ) (hX : Xᵀ = -X) :
    (Λ * X * Λᵀ)ᵀ = -(Λ * X * Λᵀ) := by
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hX]
  simp [Matrix.mul_assoc]

def lorentzActTemp (Λ : Matrix (Fin 4) (Fin 4) ℝ) (ζ : PoincareLieTemp) :
    PoincareLieTemp where
  beta := Λ *ᵥ ζ.beta
  omega := Λ * ζ.omega * Λᵀ
  omega_skew := skew_conj_transpose Λ ζ.omega ζ.omega_skew
  alphaP := ζ.alphaP
  alphaN := ζ.alphaN

def lorentzActCharge (Λ : Matrix (Fin 4) (Fin 4) ℝ) (Q : PoincareCharge) :
    PoincareCharge where
  P := Λ *ᵥ Q.P
  M := Λ * Q.M * Λᵀ
  M_skew := skew_conj_transpose Λ Q.M Q.M_skew
  Z := Q.Z
  N := Q.N

-- ============================================================================
-- Section 4: Main Covariant Invariance & Rest-Frame Equivalence Theorems
-- ============================================================================

private lemma timelike_zero_component_pos
    {a0 a1 a2 a3 b0 b1 b2 b3 : ℝ}
    (ha0 : 0 < a0) (hb0 : 0 < b0)
    (ha_hyp : a0 ^ 2 - (a1 ^ 2 + a2 ^ 2 + a3 ^ 2) = 1)
    (hb_time : b1 ^ 2 + b2 ^ 2 + b3 ^ 2 < b0 ^ 2) :
    0 < a0 * b0 + a1 * b1 + a2 * b2 + a3 * b3 := by
  have hcs : (a1 * b1 + a2 * b2 + a3 * b3) ^ 2 ≤
      (a1 ^ 2 + a2 ^ 2 + a3 ^ 2) * (b1 ^ 2 + b2 ^ 2 + b3 ^ 2) := by
    nlinarith [sq_nonneg (a1 * b2 - a2 * b1),
      sq_nonneg (a1 * b3 - a3 * b1),
      sq_nonneg (a2 * b3 - a3 * b2)]
  have ha_nonneg : 0 ≤ a1 ^ 2 + a2 ^ 2 + a3 ^ 2 := by positivity
  have ha_lt : a1 ^ 2 + a2 ^ 2 + a3 ^ 2 < a0 ^ 2 := by linarith [ha_hyp]
  have hprod_lt : (a1 * b1 + a2 * b2 + a3 * b3) ^ 2 < (a0 * b0) ^ 2 := by
    calc (a1 * b1 + a2 * b2 + a3 * b3) ^ 2
        ≤ (a1 ^ 2 + a2 ^ 2 + a3 ^ 2) * (b1 ^ 2 + b2 ^ 2 + b3 ^ 2) := hcs
      _ ≤ (a1 ^ 2 + a2 ^ 2 + a3 ^ 2) * b0 ^ 2 :=
            mul_le_mul_of_nonneg_left (le_of_lt hb_time) ha_nonneg
      _ < a0 ^ 2 * b0 ^ 2 :=
            mul_lt_mul_of_pos_right ha_lt (sq_pos_of_pos hb0)
      _ = (a0 * b0) ^ 2 := by ring
  have h_pos_prod : 0 < a0 * b0 := mul_pos ha0 hb0
  nlinarith

theorem lorentzActTemp_preserves_futureTimelike
    {Λ : Matrix (Fin 4) (Fin 4) ℝ} (hΛ : IsProperOrthochronousLorentz Λ)
    {ζ : PoincareLieTemp} (hβ : IsFutureTimelike ζ.beta) :
    IsFutureTimelike (lorentzActTemp Λ ζ).beta ∧
      minkDot4 (lorentzActTemp Λ ζ).beta (lorentzActTemp Λ ζ).beta =
        minkDot4 ζ.beta ζ.beta := by
  rcases hΛ with ⟨hL, _, h00⟩
  rcases hβ with ⟨hβ_sq, hβ0⟩
  have hmink : minkDot4 (lorentzActTemp Λ ζ).beta (lorentzActTemp Λ ζ).beta =
      minkDot4 ζ.beta ζ.beta := minkDot4_lorentz_invariant hL ζ.beta ζ.beta
  have hR : Λ * eta4 * Λᵀ = eta4 := isLorentzMatrix_mul_eta4_mul_transpose hL
  have hR00 : (Λ * eta4 * Λᵀ) 0 0 = eta4 0 0 := congrArg (fun M => M 0 0) hR
  have hrow0 : Λ 0 0 ^ 2 - (Λ 0 1 ^ 2 + Λ 0 2 ^ 2 + Λ 0 3 ^ 2) = 1 := by
    simp [eta4, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four] at hR00
    linarith
  have hβ_bound : ζ.beta 1 ^ 2 + ζ.beta 2 ^ 2 + ζ.beta 3 ^ 2 < ζ.beta 0 ^ 2 := by
    unfold minkDot4 at hβ_sq
    linarith
  have h_zero_lt : 0 < (lorentzActTemp Λ ζ).beta 0 := by
    change 0 < (Λ *ᵥ ζ.beta) 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    exact timelike_zero_component_pos h00 hβ0 hrow0 hβ_bound
  refine ⟨⟨?_, h_zero_lt⟩, hmink⟩
  rw [hmink]
  exact hβ_sq

theorem covariantSouriauPairing_lorentz_invariant
    {Λ : Matrix (Fin 4) (Fin 4) ℝ} (hΛ : IsLorentzMatrix Λ)
    (ζ : PoincareLieTemp) (Q : PoincareCharge) :
    covariantSouriauPairing (lorentzActTemp Λ ζ) (lorentzActCharge Λ Q) =
      covariantSouriauPairing ζ Q := by
  unfold covariantSouriauPairing
  have h1 : minkDot4 (lorentzActTemp Λ ζ).beta (lorentzActCharge Λ Q).P =
      minkDot4 ζ.beta Q.P := minkDot4_lorentz_invariant hΛ ζ.beta Q.P
  have h2 : ∑ μ : Fin 4, ∑ ν : Fin 4,
        (eta4 μ μ * eta4 ν ν * (lorentzActTemp Λ ζ).omega μ ν) *
          (lorentzActCharge Λ Q).M μ ν =
      ∑ μ : Fin 4, ∑ ν : Fin 4, (eta4 μ μ * eta4 ν ν * ζ.omega μ ν) * Q.M μ ν := by
    refine Eq.trans
      (bivector_contraction_eq_neg_trace (lorentzActTemp Λ ζ).omega
        (lorentzActCharge Λ Q).M (lorentzActCharge Λ Q).M_skew)
      (Eq.trans ?_ (bivector_contraction_eq_neg_trace ζ.omega Q.M Q.M_skew).symm)
    apply congrArg Neg.neg
    change Matrix.trace ((eta4 * (Λ * ζ.omega * Λᵀ) * eta4) * (Λ * Q.M * Λᵀ)) =
      Matrix.trace ((eta4 * ζ.omega * eta4) * Q.M)
    have hL : Λᵀ * eta4 * Λ = eta4 := hΛ
    have hassoc1 : (eta4 * (Λ * ζ.omega * Λᵀ) * eta4) * (Λ * Q.M * Λᵀ) =
        ((eta4 * (Λ * ζ.omega * Λᵀ) * eta4) * (Λ * Q.M)) * Λᵀ := by
      simp only [Matrix.mul_assoc]
    have hassoc2 : Λᵀ * ((eta4 * (Λ * ζ.omega * Λᵀ) * eta4) * (Λ * Q.M)) =
        (Λᵀ * eta4 * Λ) * ζ.omega * (Λᵀ * eta4 * Λ) * Q.M := by
      simp only [Matrix.mul_assoc]
    rw [hassoc1, Matrix.trace_mul_comm _ Λᵀ, hassoc2, hL]
  rw [h1, h2]
  rfl

theorem covariantSouriauPairing_rest_with_boost_term
    (T : ℝ) (ω a P3 J K : Fin 3 → ℝ) (E μp μn Z N : ℝ) :
    covariantSouriauPairing (restFrameSouriauTemp T ω a μp μn)
      (restFramePoincareCharge E P3 J K Z N) =
      (E - dot3 ω J - dot3 a K - μp * Z - μn * N) / T := by
  unfold covariantSouriauPairing restFrameSouriauTemp restFramePoincareCharge
    minkDot4 dot3 bivectorMat eta4
  simp [Fin.sum_univ_four]
  ring

theorem covariantSouriauPairing_rest_eq_grand_potential
    (T : ℝ) (ω P3 J K : Fin 3 → ℝ) (E μp μn Z N : ℝ) :
    covariantSouriauPairing (restFrameSouriauTemp T ω 0 μp μn)
      (restFramePoincareCharge E P3 J K Z N) =
      (E - dot3 ω J - μp * Z - μn * N) / T := by
  rw [covariantSouriauPairing_rest_with_boost_term]
  simp [dot3]

theorem covariantSouriau_massieu_free_energy
    (T S : ℝ) (hT : T ≠ 0) (ω P3 J K : Fin 3 → ℝ) (E μp μn Z N : ℝ) :
    T * (covariantSouriauPairing (restFrameSouriauTemp T ω 0 μp μn)
      (restFramePoincareCharge E P3 J K Z N) - S) =
      E - T * S - dot3 ω J - μp * Z - μn * N := by
  rw [covariantSouriauPairing_rest_eq_grand_potential]
  field_simp [hT]
  ring

theorem covariantSouriau_massieu_free_energy_lorentz
    {Λ : Matrix (Fin 4) (Fin 4) ℝ} (hΛ : IsLorentzMatrix Λ)
    (T S : ℝ) (hT : T ≠ 0) (ω P3 J K : Fin 3 → ℝ) (E μp μn Z N : ℝ) :
    T * (covariantSouriauPairing (lorentzActTemp Λ (restFrameSouriauTemp T ω 0 μp μn))
      (lorentzActCharge Λ (restFramePoincareCharge E P3 J K Z N)) - S) =
      E - T * S - dot3 ω J - μp * Z - μn * N := by
  rw [covariantSouriauPairing_lorentz_invariant hΛ]
  exact covariantSouriau_massieu_free_energy T S hT ω P3 J K E μp μn Z N

-- ============================================================================
-- Section 5: Concrete SO⁺(3,1) Boost Witness
-- ============================================================================

def lorentzBoostX (c s : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![c, -s, 0, 0;
     -s, c, 0, 0;
     0, 0, 1, 0;
     0, 0, 0, 1]

theorem lorentzBoostX_isProperOrthochronous {c s : ℝ}
    (hcs : c ^ 2 - s ^ 2 = 1) (hc : 0 < c) :
    IsProperOrthochronousLorentz (lorentzBoostX c s) := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [lorentzBoostX, eta4, Matrix.mul_apply, Fin.sum_univ_four] <;>
      nlinarith [hcs]
  · rw [Matrix.det_succ_row_zero]
    simp [lorentzBoostX, Fin.sum_univ_four, Matrix.det_fin_three]
    have h12 : Fin.succAbove (1 : Fin 4) 2 = 3 := by decide
    rw [h12]
    simp
    nlinarith [hcs]
  · simpa [lorentzBoostX] using hc

#print axioms matrix4R_noncommute
#print axioms lorentzActTemp_preserves_futureTimelike
#print axioms covariantSouriauPairing_lorentz_invariant
#print axioms covariantSouriauPairing_rest_with_boost_term
#print axioms covariantSouriauPairing_rest_eq_grand_potential
#print axioms covariantSouriau_massieu_free_energy
#print axioms covariantSouriau_massieu_free_energy_lorentz
#print axioms lorentzBoostX_isProperOrthochronous

end InfoGeometry.Physics.CovariantSouriauPoincarePairing
