/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.UnifiedCausalPosetSynthesis
import InfoGeometry.Nuclear.SuperGrassmannianKreinCayleyBridge
import InfoGeometry.Physics.MajoranaKreinPfaffianCarrier
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NoncommRing

set_option autoImplicit false

namespace InfoGeometry.Twistor.ThoulessPureSpinorBruhatLift

open InfoGeometry.Canonical.UnifiedCausalPosetSynthesis
open InfoGeometry.Nuclear.SuperGrassmannianKreinCayleyBridge
open InfoGeometry.Physics.MajoranaKreinPfaffianCarrier

section NoncommutativeBRST

/-- Over `[Ring A] [Invertible (2 : A)]`, `Q * Q + Q * Q = 0` implies `Q * Q = 0`. -/
theorem brst_sq_zero_of_invertibleTwo
    {A ι κ : Type*} [Ring A] [Invertible (2 : A)] [Fintype ι] [Fintype κ]
    (lam d : ι → A) (γ : κ → ι → ι → A) (Pi : κ → A)
    (h_lam_d : ∀ α β, d α * lam β = lam β * d α)
    (h_lam_lam : ∀ α β, lam α * lam β = lam β * lam α)
    (h_lam_γ : ∀ m α β γ_idx, lam γ_idx * γ m α β = γ m α β * lam γ_idx)
    (h_ope : ∀ α β, d α * d β + d β * d α = ∑ m : κ, γ m α β * Pi m)
    (h_pure : ∀ m : κ, (∑ α : ι, ∑ β : ι, lam α * γ m α β * lam β) = 0) :
    let Q := ∑ α : ι, lam α * d α
    Q * Q = 0 := by
  intro Q
  have h2QQ : Q * Q + Q * Q = 0 :=
    brst_nilpotent_of_pure_spinor lam d γ Pi h_lam_d h_lam_lam h_lam_γ h_ope h_pure
  calc Q * Q = 1 * (Q * Q) := (one_mul _).symm
    _ = (⅟(2 : A) * (2 : A)) * (Q * Q) := by rw [invOf_mul_self]
    _ = ⅟(2 : A) * (Q * Q + Q * Q) := by noncomm_ring
    _ = 0 := by rw [h2QQ, mul_zero]

/-- Explicit `16`-component `OG(5, 10)^+` pure-spinor BRST nilpotency `Q * Q = 0` over `[Ring A]`. -/
theorem og510_explicit_brst_sq_zero_of_invertibleTwo
    {R A : Type*} [CommRing R] [Ring A] [Algebra R A] [Invertible (2 : A)]
    (v : Fin 10 → R) (d : Spinor16Idx → A) (Pi : Fin 5 ⊕ Fin 5 → A)
    (h_d_ope : ∀ α β,
      d α * d β + d β * d α = ∑ m : Fin 5 ⊕ Fin 5, ((gammaSL5Int m α β : ℤ) : A) * Pi m) :
    let lam : Spinor16Idx → A := fun α => algebraMap R A (spinor16OfOpenBruhat v α)
    let Q := ∑ α : Spinor16Idx, lam α * d α
    Q * Q = 0 := by
  intro lam Q
  have h2QQ : Q * Q + Q * Q = 0 := og510_explicit_brst_nilpotent v d Pi h_d_ope
  calc Q * Q = 1 * (Q * Q) := (one_mul _).symm
    _ = (⅟(2 : A) * (2 : A)) * (Q * Q) := by rw [invOf_mul_self]
    _ = ⅟(2 : A) * (Q * Q + Q * Q) := by noncomm_ring
    _ = 0 := by rw [h2QQ, mul_zero]

end NoncommutativeBRST

section ThoulessPureSpinorLift

/-- Embeds a `5 × 5` Thouless pairing matrix into `Spinor16SL5 R` via `og510OpenBruhatSpinor`. -/
def thouless5MatrixToSpinor16 {R : Type*} [CommRing R] (Z : Matrix (Fin 5) (Fin 5) R) :
    Spinor16SL5 R :=
  og510OpenBruhatSpinor (fun i j => Z i j)

/-- Skew-symmetry `Zᵀ = -Z` with invertible `2` forces vanishing diagonal and entrywise skew. -/
theorem thouless5Matrix_skew_diag_and_anti {R : Type*} [CommRing R] [Invertible (2 : R)]
    (Z : Matrix (Fin 5) (Fin 5) R) (h_skew : Z.transpose = -Z) :
    (∀ i : Fin 5, Z i i = 0) ∧ (∀ i j : Fin 5, Z j i = -Z i j) := by
  have h_anti : ∀ i j : Fin 5, Z j i = -Z i j := by
    intro i j
    have hij := congrArg (fun M : Matrix (Fin 5) (Fin 5) R => M i j) h_skew
    simpa [Matrix.transpose_apply] using hij
  refine ⟨?_, h_anti⟩
  intro i
  have hii : Z i i = -Z i i := h_anti i i
  have h2 : (2 : R) * Z i i = 0 := by
    calc (2 : R) * Z i i = Z i i + Z i i := by ring
      _ = Z i i + (-Z i i) := by rw [← hii]
      _ = 0 := add_neg_cancel _
  calc Z i i = (⅟(2 : R) * 2) * Z i i := by rw [invOf_mul_self, one_mul]
    _ = ⅟(2 : R) * ((2 : R) * Z i i) := by ring
    _ = 0 := by rw [h2, mul_zero]

/-- Any skew `5 × 5` Thouless matrix lifts to a pure spinor satisfying all 10 `OG⁺(5,5)` equations. -/
theorem thouless5MatrixToSpinor16_pure_spinor {R : Type*} [CommRing R] [Invertible (2 : R)]
    (Z : Matrix (Fin 5) (Fin 5) R) (h_skew : Z.transpose = -Z) :
    ∀ a : Fin 5,
      pureSpinorPlusEq (thouless5MatrixToSpinor16 Z) a = 0 ∧
      pureSpinorMinusEq (thouless5MatrixToSpinor16 Z) a = 0 := by
  have h := thouless5Matrix_skew_diag_and_anti Z h_skew
  exact og510_open_bruhat_satisfies_all_ten_pure_spinor_eqs (fun i j => Z i j) h.1 h.2

/-- Characteristic-free variant when zero diagonal is supplied explicitly. -/
theorem thouless5MatrixToSpinor16_pure_spinor_of_diag_zero {R : Type*} [CommRing R]
    (Z : Matrix (Fin 5) (Fin 5) R)
    (h_diag : ∀ i : Fin 5, Z i i = 0)
    (h_skew : Z.transpose = -Z) :
    ∀ a : Fin 5,
      pureSpinorPlusEq (thouless5MatrixToSpinor16 Z) a = 0 ∧
      pureSpinorMinusEq (thouless5MatrixToSpinor16 Z) a = 0 := by
  have h_anti : ∀ i j : Fin 5, Z j i = -Z i j := by
    intro i j
    have hij := congrArg (fun M : Matrix (Fin 5) (Fin 5) R => M i j) h_skew
    simpa [Matrix.transpose_apply] using hij
  exact og510_open_bruhat_satisfies_all_ten_pure_spinor_eqs (fun i j => Z i j) h_diag h_anti

end ThoulessPureSpinorLift

section KatoBruhatHorizonAndInfinitesimal

private def horizonFamilyMat {R : Type*} [CommRing R] (s : R) : Fin 5 → Fin 5 → R
  | 0, 1 => 1
  | 1, 0 => -1
  | 3, 4 => s
  | 4, 3 => -s
  | _, _ => 0

private def horizonWitnessVec {R : Type*} [CommRing R] : Fin 5 → R
  | 2 => 1
  | _ => 0

private lemma horizonFamilyMat_diag {R : Type*} [CommRing R] (s : R) (i : Fin 5) :
    horizonFamilyMat s i i = 0 := by
  fin_cases i <;> rfl

private lemma horizonFamilyMat_skew {R : Type*} [CommRing R] (s : R) (i j : Fin 5) :
    horizonFamilyMat s j i = -horizonFamilyMat s i j := by
  fin_cases i <;> fin_cases j <;> simp [horizonFamilyMat]

private lemma horizonFamily_pfVec {R : Type*} [CommRing R] (s : R) (a : Fin 5) :
    s * horizonWitnessVec (R := R) a = pfVec (horizonFamilyMat s) a := by
  fin_cases a <;> simp [horizonWitnessVec, pfVec, pf4, horizonFamilyMat]

/-- Homogeneous Kato-Bruhat horizon crossing stays pure, with an explicit nonzero `s = 0` witness. -/
theorem bruhat_horizon_crossing_stays_pure {R : Type*} [CommRing R] [Nontrivial R] :
    (∀ (s : R) (M : Fin 5 → Fin 5 → R) (v : Fin 5 → R),
      (∀ i, M i i = 0) → (∀ i j, M j i = -M i j) → (∀ a, s * v a = pfVec M a) →
      ∀ a : Fin 5, pureSpinorPlusEq ⟨s, M, v⟩ a = 0 ∧ s * pureSpinorMinusEq ⟨s, M, v⟩ a = 0) ∧
    (∀ s : R, ∀ a : Fin 5,
      pureSpinorPlusEq ⟨s, horizonFamilyMat s, horizonWitnessVec⟩ a = 0 ∧
      pureSpinorMinusEq ⟨s, horizonFamilyMat s, horizonWitnessVec⟩ a = 0) ∧
    (let S0 : Spinor16SL5 R := ⟨0, horizonFamilyMat 0, horizonWitnessVec⟩
     S0.lam0 = 0 ∧ S0.lam2 0 1 ≠ 0 ∧ S0.lam4 2 ≠ 0 ∧
     ∀ a : Fin 5, pureSpinorPlusEq S0 a = 0 ∧ pureSpinorMinusEq S0 a = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s M v h_diag h_skew h_plus
    exact og510_homogeneous_pure_spinor s M v h_diag h_skew h_plus
  · intro s a
    have h := og510_homogeneous_pure_spinor s (horizonFamilyMat s) horizonWitnessVec
      (horizonFamilyMat_diag s) (horizonFamilyMat_skew s) (horizonFamily_pfVec s) a
    refine ⟨h.1, ?_⟩
    fin_cases a <;>
      simp [pureSpinorMinusEq, sum5, horizonFamilyMat, horizonWitnessVec]
  · refine ⟨rfl, ?_, ?_, ?_⟩
    · simp [horizonFamilyMat]
    · simp [horizonWitnessVec]
    · intro a
      have h := og510_homogeneous_pure_spinor (0 : R) (horizonFamilyMat (0 : R)) horizonWitnessVec
        (horizonFamilyMat_diag 0) (horizonFamilyMat_skew 0) (horizonFamily_pfVec 0) a
      refine ⟨h.1, ?_⟩
      fin_cases a <;>
        simp [pureSpinorMinusEq, sum5, horizonFamilyMat, horizonWitnessVec]

/-- Directional derivative of `pf4` at `M` along `δM`. -/
def pf4Deriv {R : Type*} [CommRing R] (M δM : Fin 5 → Fin 5 → R) (a b c d : Fin 5) : R :=
  (δM a b * M c d + M a b * δM c d) -
  (δM a c * M b d + M a c * δM b d) +
  (δM a d * M b c + M a d * δM b c)

/-- Directional derivative of `pfVec` at `M` along `δM`. -/
def pfVecDeriv {R : Type*} [CommRing R] (M δM : Fin 5 → Fin 5 → R) : Fin 5 → R
  | 0 => pf4Deriv M δM 1 2 3 4
  | 1 => -pf4Deriv M δM 0 2 3 4
  | 2 => pf4Deriv M δM 0 1 3 4
  | 3 => -pf4Deriv M δM 0 1 2 4
  | 4 => pf4Deriv M δM 0 1 2 3

private lemma pf4_perturb {R : Type*} [CommRing R]
    (M δM : Fin 5 → Fin 5 → R) (ε : R) (a b c d : Fin 5) :
    pf4 (fun i j => M i j + ε * δM i j) a b c d =
      pf4 M a b c d + ε * pf4Deriv M δM a b c d + ε ^ 2 * pf4 δM a b c d := by
  unfold pf4 pf4Deriv
  ring

private lemma pfVec_perturb {R : Type*} [CommRing R]
    (M δM : Fin 5 → Fin 5 → R) (ε : R) (a : Fin 5) :
    pfVec (fun i j => M i j + ε * δM i j) a =
      pfVec M a + ε * pfVecDeriv M δM a + ε ^ 2 * pfVec δM a := by
  fin_cases a <;> simp [pfVec, pfVecDeriv, pf4_perturb] <;> ring

/-- Infinitesimal `so(5,5)` tangent perturbations preserve both `pureSpinorPlusEq` and `pureSpinorMinusEq`. -/
theorem so55_infinitesimal_preserves_pure_spinor {R : Type*} [CommRing R]
    (s δs : R) (M δM : Fin 5 → Fin 5 → R) (v δv : Fin 5 → R) (ε : R) :
    (pureSpinorPlusEq ⟨s + ε * δs, fun i j => M i j + ε * δM i j, fun a => v a + ε * δv a⟩ =
      fun a => pureSpinorPlusEq ⟨s, M, v⟩ a +
        ε * (s * δv a + δs * v a - pfVecDeriv M δM a) +
        ε ^ 2 * (δs * δv a - pfVec δM a)) ∧
    ((∀ i, M i i = 0) → (∀ i j, M j i = -M i j) →
     (∀ i, δM i i = 0) → (∀ i j, δM j i = -δM i j) →
     ∀ a : Fin 5,
       sum5 (fun b => δM a b * pfVec M b + M a b * pfVecDeriv M δM b) = 0 ∧
       pureSpinorPlusEq (og510OpenBruhatSpinor (fun i j => M i j + ε * δM i j)) a = 0 ∧
       pureSpinorMinusEq (og510OpenBruhatSpinor (fun i j => M i j + ε * δM i j)) a = 0) := by
  refine ⟨?_, ?_⟩
  · funext a
    dsimp [pureSpinorPlusEq]
    rw [pfVec_perturb]
    ring
  · intro hMd hMs hδd hδs a
    have hpert := og510_open_bruhat_satisfies_all_ten_pure_spinor_eqs
      (fun i j => M i j + ε * δM i j)
      (fun i => by simp [hMd i, hδd i])
      (fun i j => by simp [hMs i j, hδs i j]; ring) a
    refine ⟨?_, hpert.1, hpert.2⟩
    have h00 := hMd 0; have h11 := hMd 1; have h22 := hMd 2; have h33 := hMd 3; have h44 := hMd 4
    have h10 := hMs 0 1; have h20 := hMs 0 2; have h21 := hMs 1 2
    have h30 := hMs 0 3; have h31 := hMs 1 3; have h32 := hMs 2 3
    have h40 := hMs 0 4; have h41 := hMs 1 4; have h42 := hMs 2 4; have h43 := hMs 3 4
    have d00 := hδd 0; have d11 := hδd 1; have d22 := hδd 2; have d33 := hδd 3; have d44 := hδd 4
    have d10 := hδs 0 1; have d20 := hδs 0 2; have d21 := hδs 1 2
    have d30 := hδs 0 3; have d31 := hδs 1 3; have d32 := hδs 2 3
    have d40 := hδs 0 4; have d41 := hδs 1 4; have d42 := hδs 2 4; have d43 := hδs 3 4
    fin_cases a <;>
    · dsimp [sum5, pfVec, pf4, pfVecDeriv, pf4Deriv]
      simp only [h00, h11, h22, h33, h44, h10, h20, h21, h30, h31, h32, h40, h41, h42, h43,
        d00, d11, d22, d33, d44, d10, d20, d21, d30, d31, d32, d40, d41, d42, d43]
      ring

end KatoBruhatHorizonAndInfinitesimal

section IsotropicAnnihilatorFrame

/-- Polynomial `O(N^3)` maximal isotropic annihilator frame for `OG(N, 2N)` over `neutralKreinMetric`. -/
def IsIsotropicAnnihilatorFrame {N : ℕ} (W : Matrix (Fin N ⊕ Fin N) (Fin N) ℝ) : Prop :=
  W.transpose * neutralKreinMetric (R := ℝ) (α := Fin N) * W = 0

/-- Block `fromRows U V` is isotropic iff `Uᵀ V + Vᵀ U = 0`; in particular `fromRows 1 Z` for skew `Z`. -/
theorem thouless_frame_is_isotropic {N : ℕ} :
    (∀ (U V : Matrix (Fin N) (Fin N) ℝ),
      IsIsotropicAnnihilatorFrame (Matrix.fromRows U V) ↔
        U.transpose * V + V.transpose * U = 0) ∧
    (∀ (Z : Matrix (Fin N) (Fin N) ℝ), Z.transpose = -Z →
      IsIsotropicAnnihilatorFrame (Matrix.fromRows (1 : Matrix (Fin N) (Fin N) ℝ) Z)) := by
  have h_iff : ∀ (U V : Matrix (Fin N) (Fin N) ℝ),
      IsIsotropicAnnihilatorFrame (Matrix.fromRows U V) ↔
        U.transpose * V + V.transpose * U = 0 := by
    intro U V
    unfold IsIsotropicAnnihilatorFrame
    have hmul :
        (Matrix.fromRows U V).transpose *
          neutralKreinMetric (R := ℝ) (α := Fin N) *
          Matrix.fromRows U V =
        U.transpose * V + V.transpose * U := by
      unfold neutralKreinMetric
      ext i j
      simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.transpose_apply,
        Fintype.sum_sum_type, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.zero_apply, Matrix.one_apply]
      have s1 : ∀ k : Fin N,
          ((∑ x : Fin N, U x i * 0) + ∑ x : Fin N, V x i * (if x = k then (1 : ℝ) else 0)) =
            V k i := by
        intro k
        simp [Finset.sum_ite_eq']
      have s2 : ∀ k : Fin N,
          ((∑ x : Fin N, U x i * (if x = k then (1 : ℝ) else 0)) + ∑ x : Fin N, V x i * 0) =
            U k i := by
        intro k
        simp [Finset.sum_ite_eq']
      simp_rw [s1, s2]
      rw [add_comm]
    rw [hmul]
  refine ⟨h_iff, ?_⟩
  intro Z hZ
  rw [h_iff 1 Z]
  simp [Matrix.transpose_one, hZ]

/-- Krein-Cayley retraction preserves `IsIsotropicAnnihilatorFrame` via `krein_cayley_preserves_metric`. -/
theorem cayley_preserves_isotropic_frame {N : ℕ}
    (Ω inv1pΩ : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ)
    (W : Matrix (Fin N ⊕ Fin N) (Fin N) ℝ)
    (h_skew : neutralKreinMetric (R := ℝ) (α := Fin N) * Ω +
      Ω.transpose * neutralKreinMetric (R := ℝ) (α := Fin N) = 0)
    (hR : (1 + Ω) * inv1pΩ = 1)
    (hW : IsIsotropicAnnihilatorFrame W) :
    IsIsotropicAnnihilatorFrame (cayley Ω inv1pΩ * W) := by
  have hC :
      (cayley Ω inv1pΩ).transpose * neutralKreinMetric (R := ℝ) (α := Fin N) *
        cayley Ω inv1pΩ =
      neutralKreinMetric (R := ℝ) (α := Fin N) :=
    krein_cayley_preserves_metric (G := neutralKreinMetric (R := ℝ) (α := Fin N)) h_skew hR
  unfold IsIsotropicAnnihilatorFrame at hW ⊢
  calc (cayley Ω inv1pΩ * W).transpose * neutralKreinMetric (R := ℝ) (α := Fin N) *
        (cayley Ω inv1pΩ * W)
      = W.transpose * ((cayley Ω inv1pΩ).transpose * neutralKreinMetric (R := ℝ) (α := Fin N) *
          cayley Ω inv1pΩ) * W := by
          rw [Matrix.transpose_mul]
          simp only [Matrix.mul_assoc]
    _ = W.transpose * neutralKreinMetric (R := ℝ) (α := Fin N) * W := by rw [hC]
    _ = 0 := hW

end IsotropicAnnihilatorFrame

end InfoGeometry.Twistor.ThoulessPureSpinorBruhatLift
