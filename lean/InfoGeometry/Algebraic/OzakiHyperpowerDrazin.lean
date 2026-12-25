/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Star.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import InfoGeometry.Canonical.OzakiIIFP4FP6FP8CRTEmulation
import InfoGeometry.Algebraic.GoldstoneThoulessValatinDrazin
import InfoGeometry.OperatorAlgebra.NewtonSchulzClineDrazinBridge
import InfoGeometry.Singular.SchulzMoorePenroseDrazin

set_option autoImplicit false

/-!
# Ozaki-II Hyperpower Drazin Invariants & Symplectic Dikin Flatness Extensions

Extends the hyperpower and symplectic index-2 Drazin infrastructure in
`InfoGeometry.Algebraic.GoldstoneThoulessValatinDrazin` (reusing `hyperpowerStep`,
`hyperpowerIter`, `Index2Drazin`, and `SymplecticIndex2Drazin` without duplication):

1. **Hyperpower Step Bridges & Inductive Residual Polynomials:**
   - `hyperpowerStep_two_eq_nsStep` and `hyperpowerStep_three_eq_hyperpower3Step`
     connecting `hyperpowerStep` (`p = 2, 3`) to `NewtonSchulzClineDrazinBridge.nsStep`
     and `SchulzMoorePenroseDrazin.hyperpower3Step`.
   - `hyperpowerStep_left_residual_pow`, `hyperpowerIter_residual_pow`,
     `hyperpowerIter_left_residual_pow`, and explicit `p = 2, 3` (`2 ^ m`, `3 ^ m`)
     residual polynomial laws.
2. **One-Sided Annihilator Induction, `P_core` Preservation, & `M²` / `(M²)ᵀ M²` Seeds:**
   - Ring-level `hyperpowerIter_right_annihilator`, `hyperpowerIter_left_annihilator`,
     and `hyperpowerIter_core_residual_pow`.
   - `Index2Drazin` level: `seedM2`, `seedM2_comp_Qrad_eq_zero`,
     `hyperpowerIter_comp_Qrad_eq_zero`, `hyperpowerIter_comp_Pcore_eq_self`,
     `Pcore_comp_hyperpowerIter_eq_self`, `hyperpowerIter_seedM2_preserves_Pcore`,
     and `hyperpowerIter_index2_core_residual_pow`.
   - Matrix & `StarRing` level for `X₀ = α • M²` and `X₀ = α • ((M²)ᵀ * M²)` /
     `α • (star (M²) * M²)`, proving exact step-0 and inductive right-annihilation of
     `Q_rad` and right-preservation of `P_core` even when `Q_rad` is oblique.
3. **Dikin Ellipsoid Flatness Extensions:**
   - Bilinear kernel-shift invariance `stab_add_ker_left`, `stab_add_ker_right`,
     origin-centered radical flatness `dikin_flat_along_radical_zero`, and radical
     image invariance `dikin_flat_along_Nrad` (reusing `SymplecticIndex2Drazin.dikinEllipsoid`
     and `SymplecticIndex2Drazin.dikin_flat_along_radical`).
-/

namespace InfoGeometry.Algebraic.OzakiHyperpowerDrazin

open scoped BigOperators
open InfoGeometry.Algebraic.GoldstoneThoulessValatinDrazin

section BridgesAndResiduals

variable {R : Type*} [Ring R]

/-- `p = 2` hyperpower step equals the Newton–Schulz step `nsStep`. -/
theorem hyperpowerStep_two_eq_nsStep (a x : R) :
    hyperpowerStep 2 a x =
      InfoGeometry.OperatorAlgebra.NewtonSchulzClineDrazinBridge.nsStep a x := by
  unfold hyperpowerStep
    InfoGeometry.OperatorAlgebra.NewtonSchulzClineDrazinBridge.nsStep
  rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one,
    ← one_add_one_eq_two]
  noncomm_ring

/-- `p = 3` hyperpower step equals the cubic `hyperpower3Step`. -/
theorem hyperpowerStep_three_eq_hyperpower3Step (a x : R) :
    hyperpowerStep 3 a x =
      InfoGeometry.Singular.SchulzMoorePenroseDrazin.hyperpower3Step a x := by
  unfold hyperpowerStep
    InfoGeometry.Singular.SchulzMoorePenroseDrazin.hyperpower3Step
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    pow_zero, pow_one, pow_two]
  noncomm_ring

/-- `m`-fold `p = 2` hyperpower iteration equals `nsIter`. -/
theorem hyperpowerIter_two_eq_nsIter (a x₀ : R) (m : ℕ) :
    hyperpowerIter 2 a x₀ m =
      InfoGeometry.OperatorAlgebra.NewtonSchulzClineDrazinBridge.nsIter a x₀ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [hyperpowerIter_succ, ih,
      InfoGeometry.OperatorAlgebra.NewtonSchulzClineDrazinBridge.nsIter,
      hyperpowerStep_two_eq_nsStep]

private lemma shift_pow_left (a x : R) :
    ∀ j : ℕ, x * (1 - a * x) ^ j = (1 - x * a) ^ j * x
  | 0 => by simp
  | j + 1 => by
    calc
      x * (1 - a * x) ^ (j + 1)
          = (x * (1 - a * x) ^ j) * (1 - a * x) := by rw [pow_succ, mul_assoc]
      _ = ((1 - x * a) ^ j * x) * (1 - a * x) := by rw [shift_pow_left a x j]
      _ = (1 - x * a) ^ j * (x * (1 - a * x)) := by rw [mul_assoc]
      _ = (1 - x * a) ^ j * ((1 - x * a) * x) := by
            congr 1
            noncomm_ring
      _ = ((1 - x * a) ^ j * (1 - x * a)) * x := by rw [mul_assoc]
      _ = (1 - x * a) ^ (j + 1) * x := by rw [← pow_succ]

/-- Left-form factorization of a single `p`-th order hyperpower step. -/
theorem hyperpowerStep_eq_left_sum (p : ℕ) (a x : R) :
    hyperpowerStep p a x = (∑ j ∈ Finset.range p, (1 - x * a) ^ j) * x := by
  unfold hyperpowerStep
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => shift_pow_left a x j

/-- Left residual decays as the `p`-th power under one hyperpower step:
`1 - hyperpowerStep p a x * a = (1 - x * a) ^ p`. -/
theorem hyperpowerStep_left_residual_pow (p : ℕ) (a x : R) :
    1 - hyperpowerStep p a x * a = (1 - x * a) ^ p := by
  induction p with
  | zero =>
    simp [hyperpowerStep]
  | succ p ih =>
    rw [hyperpowerStep_eq_left_sum] at ih ⊢
    rw [Finset.sum_range_succ, add_mul, add_mul]
    have hsplit :
        1 - (((∑ j ∈ Finset.range p, (1 - x * a) ^ j) * x) * a +
              ((1 - x * a) ^ p * x) * a) =
          (1 - ((∑ j ∈ Finset.range p, (1 - x * a) ^ j) * x) * a) -
            (1 - x * a) ^ p * (x * a) := by
      noncomm_ring
    rw [hsplit, ih]
    calc
      (1 - x * a) ^ p - (1 - x * a) ^ p * (x * a)
          = (1 - x * a) ^ p * (1 - x * a) := by noncomm_ring
      _ = (1 - x * a) ^ (p + 1) := by rw [← pow_succ]

/-- Right residual decays as `(p ^ m)` after `m` hyperpower steps:
`1 - a * hyperpowerIter p a x₀ m = (1 - a * x₀) ^ (p ^ m)`. -/
theorem hyperpowerIter_residual_pow (p : ℕ) (a x₀ : R) (m : ℕ) :
    1 - a * hyperpowerIter p a x₀ m = (1 - a * x₀) ^ (p ^ m) := by
  induction m with
  | zero =>
    simp [hyperpowerIter_zero]
  | succ m ih =>
    rw [hyperpowerIter_succ, hyperpowerStep_residual_pow, ih, ← pow_mul, pow_succ]

/-- Left residual decays as `(p ^ m)` after `m` hyperpower steps:
`1 - hyperpowerIter p a x₀ m * a = (1 - x₀ * a) ^ (p ^ m)`. -/
theorem hyperpowerIter_left_residual_pow (p : ℕ) (a x₀ : R) (m : ℕ) :
    1 - hyperpowerIter p a x₀ m * a = (1 - x₀ * a) ^ (p ^ m) := by
  induction m with
  | zero =>
    simp [hyperpowerIter_zero]
  | succ m ih =>
    rw [hyperpowerIter_succ, hyperpowerStep_left_residual_pow, ih, ← pow_mul, pow_succ]

/-- Explicit `p = 2` right-residual contraction:
`1 - a * hyperpowerIter 2 a x₀ m = (1 - a * x₀) ^ (2 ^ m)`. -/
theorem hyperpowerIter_two_residual_pow (a x₀ : R) (m : ℕ) :
    1 - a * hyperpowerIter 2 a x₀ m = (1 - a * x₀) ^ (2 ^ m) :=
  hyperpowerIter_residual_pow 2 a x₀ m

/-- Explicit `p = 2` left-residual contraction:
`1 - hyperpowerIter 2 a x₀ m * a = (1 - x₀ * a) ^ (2 ^ m)`. -/
theorem hyperpowerIter_two_left_residual_pow (a x₀ : R) (m : ℕ) :
    1 - hyperpowerIter 2 a x₀ m * a = (1 - x₀ * a) ^ (2 ^ m) :=
  hyperpowerIter_left_residual_pow 2 a x₀ m

/-- Explicit `p = 3` right-residual contraction:
`1 - a * hyperpowerIter 3 a x₀ m = (1 - a * x₀) ^ (3 ^ m)`. -/
theorem hyperpowerIter_three_residual_pow (a x₀ : R) (m : ℕ) :
    1 - a * hyperpowerIter 3 a x₀ m = (1 - a * x₀) ^ (3 ^ m) :=
  hyperpowerIter_residual_pow 3 a x₀ m

/-- Explicit `p = 3` left-residual contraction:
`1 - hyperpowerIter 3 a x₀ m * a = (1 - x₀ * a) ^ (3 ^ m)`. -/
theorem hyperpowerIter_three_left_residual_pow (a x₀ : R) (m : ℕ) :
    1 - hyperpowerIter 3 a x₀ m * a = (1 - x₀ * a) ^ (3 ^ m) :=
  hyperpowerIter_left_residual_pow 3 a x₀ m

end BridgesAndResiduals

section CRTBackedNewtonSchulz

open InfoGeometry.Canonical.OzakiIIFP4FP6FP8CRTEmulation

variable {n : ℕ}

local notation "Mat" => Matrix (Fin n) (Fin n) ℤ

/-- One Newton–Schulz step with both products computed by finite CRT/Garner
matrix GEMMs. The second certificate is indexed by the first reconstructed
product, so the data describes the actual products in `X * (2I - A * X)`. -/
structure GarnerNewtonSchulzStepCertificate (ms : List ℕ) (A X : Mat) where
  first : GarnerMatrixGemmCertificate ms A X
  second : GarnerMatrixGemmCertificate ms X
    ((2 : Mat) - garnerMatrixGemm first)

/-- One Newton–Schulz step computed by two certified CRT/Garner GEMMs. -/
def garnerNewtonSchulzStep {ms : List ℕ} {A X : Mat}
    (cert : GarnerNewtonSchulzStepCertificate ms A X) : Mat :=
  garnerMatrixGemm cert.second

/-- The two exact CRT/Garner products in one step reduce to the usual
Newton–Schulz polynomial. -/
theorem garnerNewtonSchulzStep_eq_hyperpowerStep {ms : List ℕ} {A X : Mat}
    (cert : GarnerNewtonSchulzStepCertificate ms A X) :
    garnerNewtonSchulzStep cert = hyperpowerStep 2 A X := by
  calc
    garnerNewtonSchulzStep cert
        = X * ((2 : Mat) - garnerMatrixGemm cert.first) :=
          garnerMatrixGemm_eq_mul cert.second
    _ = X * ((2 : Mat) - A * X) := by rw [garnerMatrixGemm_eq_mul cert.first]
    _ = hyperpowerStep 2 A X := by
      rw [hyperpowerStep_two_eq_nsStep]
      rfl

/-- A finite recurrence in which each step carries per-modulus residues and
range proofs for both matrix products. -/
def garnerNewtonSchulzIter (ms : List ℕ) (A X₀ : Mat)
    (cert : ∀ X, GarnerNewtonSchulzStepCertificate ms A X) : ℕ → Mat
  | 0 => X₀
  | m + 1 => garnerNewtonSchulzStep (cert (garnerNewtonSchulzIter ms A X₀ cert m))

/-- Every finite stage of the certified CRT/Garner recurrence equals the
abstract integer-matrix Newton–Schulz iterate. -/
theorem garnerNewtonSchulzIter_eq_hyperpowerIter (ms : List ℕ) (A X₀ : Mat)
    (cert : ∀ X, GarnerNewtonSchulzStepCertificate ms A X) (m : ℕ) :
    garnerNewtonSchulzIter ms A X₀ cert m = hyperpowerIter 2 A X₀ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
      change garnerNewtonSchulzStep
          (cert (garnerNewtonSchulzIter ms A X₀ cert m)) =
        hyperpowerStep 2 A (hyperpowerIter 2 A X₀ m)
      rw [garnerNewtonSchulzStep_eq_hyperpowerStep, ih]

/-- The finite CRT/Garner recurrence obeys the exact squared-residual identity
`1 - A Xₘ = (1 - A X₀)^(2^m)` under its per-stage certificates. -/
theorem garnerNewtonSchulzIter_residual_pow (ms : List ℕ) (A X₀ : Mat)
    (cert : ∀ X, GarnerNewtonSchulzStepCertificate ms A X) (m : ℕ) :
    1 - A * garnerNewtonSchulzIter ms A X₀ cert m = (1 - A * X₀) ^ (2 ^ m) := by
  rw [garnerNewtonSchulzIter_eq_hyperpowerIter]
  exact hyperpowerIter_two_residual_pow A X₀ m

end CRTBackedNewtonSchulz

section AnnihilatorAndCorePreservation

section RingLevel

variable {R : Type*} [Ring R]

/-- One-sided right annihilator induction:
`x₀ * q = 0 → hyperpowerIter p a x₀ m * q = 0`, without requiring `q * x₀ = 0` or
`a * x₀ = x₀ * a` (essential for the oblique seed `X₀ = α (M²)ᵀ M²`). -/
theorem hyperpowerIter_right_annihilator (p : ℕ) (a x₀ q : R)
    (hxq : x₀ * q = 0) (m : ℕ) :
    hyperpowerIter p a x₀ m * q = 0 := by
  induction m with
  | zero => exact hxq
  | succ m ih =>
    rw [hyperpowerIter_succ]
    exact hyperpowerStep_mul_eq_zero p ih

/-- One-sided left annihilator induction:
`q * x₀ = 0 → q * hyperpowerIter p a x₀ m = 0`. -/
theorem hyperpowerIter_left_annihilator (p : ℕ) (a x₀ q : R)
    (hqx : q * x₀ = 0) (m : ℕ) :
    q * hyperpowerIter p a x₀ m = 0 := by
  induction m with
  | zero => exact hqx
  | succ m ih =>
    rw [hyperpowerIter_succ]
    exact mul_hyperpowerStep_eq_zero p ih

private lemma left_projector_hyperpowerStep (p : ℕ) {a x P : R} (hPx : P * x = x) :
    P * hyperpowerStep p a x = hyperpowerStep p a x := by
  unfold hyperpowerStep
  rw [← mul_assoc, hPx]

private lemma left_projector_hyperpowerIter (p : ℕ) {a x₀ P : R} (hPx : P * x₀ = x₀) :
    ∀ m : ℕ, P * hyperpowerIter p a x₀ m = hyperpowerIter p a x₀ m
  | 0 => hPx
  | m + 1 => by
    rw [hyperpowerIter_succ]
    exact left_projector_hyperpowerStep p (left_projector_hyperpowerIter p hPx m)

private lemma idem_pow_eq_self {P : R} (hP : P * P = P) :
    ∀ k : ℕ, 1 ≤ k → P ^ k = P
  | 0, hk => by omega
  | 1, _ => pow_one P
  | k + 2, _ => by
    rw [pow_succ, idem_pow_eq_self hP (k + 1) (by omega), hP]

/-- Core-projected residual polynomial identity in an arbitrary ring:
for an idempotent projector `P` commuting with `a` and fixing `x₀` on both sides,
`P - a * hyperpowerIter p a x₀ m = (P - a * x₀) ^ (p ^ m)` whenever `1 ≤ p`. -/
theorem hyperpowerIter_core_residual_pow (p : ℕ) (hp : 1 ≤ p) {a x₀ P : R}
    (hP_idem : P * P = P) (hPA : P * a = a * P)
    (hPX : P * x₀ = x₀) (hXP : x₀ * P = x₀) (m : ℕ) :
    P - a * hyperpowerIter p a x₀ m = (P - a * x₀) ^ (p ^ m) := by
  have hP_iter : P * hyperpowerIter p a x₀ m = hyperpowerIter p a x₀ m :=
    left_projector_hyperpowerIter p hPX m
  have hLHS : P - a * hyperpowerIter p a x₀ m = P * (1 - a * hyperpowerIter p a x₀ m) := by
    calc
      P - a * hyperpowerIter p a x₀ m
          = P - a * (P * hyperpowerIter p a x₀ m) := by rw [hP_iter]
      _ = P - (P * a) * hyperpowerIter p a x₀ m := by rw [← mul_assoc, ← hPA, mul_assoc]
      _ = P - P * (a * hyperpowerIter p a x₀ m) := by rw [mul_assoc]
      _ = P * (1 - a * hyperpowerIter p a x₀ m) := by noncomm_ring
  have hcomm : Commute P (1 - a * x₀) := by
    change P * (1 - a * x₀) = (1 - a * x₀) * P
    calc
      P * (1 - a * x₀) = P - (P * a) * x₀ := by noncomm_ring
      _ = P - (a * P) * x₀ := by rw [hPA]
      _ = P - a * (P * x₀) := by rw [mul_assoc]
      _ = P - a * x₀ := by rw [hPX]
      _ = P - a * (x₀ * P) := by rw [hXP]
      _ = (1 - a * x₀) * P := by noncomm_ring
  have hP_sub : P * (1 - a * x₀) = P - a * x₀ := by
    calc
      P * (1 - a * x₀) = P - (P * a) * x₀ := by noncomm_ring
      _ = P - (a * P) * x₀ := by rw [hPA]
      _ = P - a * (P * x₀) := by rw [mul_assoc]
      _ = P - a * x₀ := by rw [hPX]
  have hpow_ge : 1 ≤ p ^ m := Nat.one_le_pow m p hp
  rw [hLHS, hyperpowerIter_residual_pow, ← hP_sub, hcomm.mul_pow,
    idem_pow_eq_self hP_idem (p ^ m) hpow_ge]

end RingLevel

section Index2DrazinLevel

variable {𝕜 : Type*} [CommRing 𝕜] {V : Type*} [AddCommGroup V] [Module 𝕜 V]

/-- Canonical `M²` hyperpower seed `X₀ = α • M²` for an `Index2Drazin` operator. -/
def seedM2 (D : Index2Drazin 𝕜 V) (α : 𝕜) : Module.End 𝕜 V :=
  α • D.M ^ 2

private lemma index2_M_sq_comp_Qrad (D : Index2Drazin 𝕜 V) :
    (D.M ^ 2).comp D.Qrad = 0 := by
  simpa only [pow_two, Module.End.mul_eq_comp, Index2Drazin.Qrad, Index2Drazin.Pcore] using
    D.index2

private lemma index2_Qrad_comp_M_sq (D : Index2Drazin 𝕜 V) :
    D.Qrad.comp (D.M ^ 2) = 0 := by
  have hQM : D.Qrad.comp D.M = D.M.comp D.Qrad := D.Qrad_comp_M
  have hMQ2 : (D.M ^ 2).comp D.Qrad = 0 := index2_M_sq_comp_Qrad D
  change D.Qrad * D.M ^ 2 = 0
  have hQM' : D.Qrad * D.M = D.M * D.Qrad := hQM
  calc
    D.Qrad * D.M ^ 2 = (D.Qrad * D.M) * D.M := by rw [pow_two, mul_assoc]
    _ = (D.M * D.Qrad) * D.M := by rw [hQM']
    _ = D.M * (D.Qrad * D.M) := by rw [mul_assoc]
    _ = D.M * (D.M * D.Qrad) := by rw [hQM']
    _ = (D.M ^ 2).comp D.Qrad := by rw [← mul_assoc, ← pow_two]; rfl
    _ = 0 := hMQ2

/-- Step-0 right annihilation: `seedM2 D α ∘ Q_rad = 0`. -/
theorem seedM2_comp_Qrad_eq_zero (D : Index2Drazin 𝕜 V) (α : 𝕜) :
    (seedM2 D α).comp D.Qrad = 0 := by
  unfold seedM2
  change (α • D.M ^ 2) * D.Qrad = 0
  rw [smul_mul_assoc]
  change α • ((D.M ^ 2).comp D.Qrad) = 0
  rw [index2_M_sq_comp_Qrad D, smul_zero]

/-- Step-0 left annihilation: `Q_rad ∘ seedM2 D α = 0`. -/
theorem Qrad_comp_seedM2_eq_zero (D : Index2Drazin 𝕜 V) (α : 𝕜) :
    D.Qrad.comp (seedM2 D α) = 0 := by
  unfold seedM2
  change D.Qrad * (α • D.M ^ 2) = 0
  rw [mul_smul_comm]
  change α • (D.Qrad.comp (D.M ^ 2)) = 0
  rw [index2_Qrad_comp_M_sq D, smul_zero]

/-- Inductive right annihilation on `Index2Drazin`:
`X₀ ∘ Q_rad = 0 → hyperpowerIter p M X₀ m ∘ Q_rad = 0`. -/
theorem hyperpowerIter_comp_Qrad_eq_zero (D : Index2Drazin 𝕜 V) (p : ℕ)
    {X₀ : Module.End 𝕜 V} (hX₀ : X₀.comp D.Qrad = 0) (m : ℕ) :
    (hyperpowerIter p D.M X₀ m).comp D.Qrad = 0 :=
  hyperpowerIter_right_annihilator p D.M X₀ D.Qrad hX₀ m

/-- Inductive left annihilation on `Index2Drazin`:
`Q_rad ∘ X₀ = 0 → Q_rad ∘ hyperpowerIter p M X₀ m = 0`. -/
theorem Qrad_comp_hyperpowerIter_eq_zero (D : Index2Drazin 𝕜 V) (p : ℕ)
    {X₀ : Module.End 𝕜 V} (hX₀ : D.Qrad.comp X₀ = 0) (m : ℕ) :
    D.Qrad.comp (hyperpowerIter p D.M X₀ m) = 0 :=
  hyperpowerIter_left_annihilator p D.M X₀ D.Qrad hX₀ m

/-- Right `P_core` preservation from right `Q_rad` annihilation:
`(hyperpowerIter p M X₀ m) ∘ P_core = hyperpowerIter p M X₀ m`. -/
theorem hyperpowerIter_comp_Pcore_eq_self (D : Index2Drazin 𝕜 V) (p : ℕ)
    {X₀ : Module.End 𝕜 V} (hX₀ : X₀.comp D.Qrad = 0) (m : ℕ) :
    (hyperpowerIter p D.M X₀ m).comp D.Pcore = hyperpowerIter p D.M X₀ m := by
  have hQ : (hyperpowerIter p D.M X₀ m).comp D.Qrad = 0 :=
    hyperpowerIter_comp_Qrad_eq_zero D p hX₀ m
  calc
    (hyperpowerIter p D.M X₀ m).comp D.Pcore
        = (hyperpowerIter p D.M X₀ m).comp D.Pcore +
            (hyperpowerIter p D.M X₀ m).comp D.Qrad := by rw [hQ, add_zero]
    _ = (hyperpowerIter p D.M X₀ m).comp (D.Pcore + D.Qrad) :=
          (LinearMap.comp_add _ _ _).symm
    _ = (hyperpowerIter p D.M X₀ m).comp LinearMap.id := by rw [D.Pcore_add_Qrad]
    _ = hyperpowerIter p D.M X₀ m := LinearMap.comp_id _

/-- Left `P_core` preservation from left `Q_rad` annihilation:
`P_core ∘ (hyperpowerIter p M X₀ m) = hyperpowerIter p M X₀ m`. -/
theorem Pcore_comp_hyperpowerIter_eq_self (D : Index2Drazin 𝕜 V) (p : ℕ)
    {X₀ : Module.End 𝕜 V} (hX₀ : D.Qrad.comp X₀ = 0) (m : ℕ) :
    D.Pcore.comp (hyperpowerIter p D.M X₀ m) = hyperpowerIter p D.M X₀ m := by
  have hQ : D.Qrad.comp (hyperpowerIter p D.M X₀ m) = 0 :=
    Qrad_comp_hyperpowerIter_eq_zero D p hX₀ m
  calc
    D.Pcore.comp (hyperpowerIter p D.M X₀ m)
        = D.Pcore.comp (hyperpowerIter p D.M X₀ m) +
            D.Qrad.comp (hyperpowerIter p D.M X₀ m) := by rw [hQ, add_zero]
    _ = (D.Pcore + D.Qrad).comp (hyperpowerIter p D.M X₀ m) :=
          (LinearMap.add_comp _ _ _).symm
    _ = LinearMap.id.comp (hyperpowerIter p D.M X₀ m) := by rw [D.Pcore_add_Qrad]
    _ = hyperpowerIter p D.M X₀ m := LinearMap.id_comp _

/-- Both-sided `P_core` preservation along hyperpower iterations seeded by `X₀ = α • M²`. -/
theorem hyperpowerIter_seedM2_preserves_Pcore (D : Index2Drazin 𝕜 V)
    (p : ℕ) (α : 𝕜) (m : ℕ) :
    (hyperpowerIter p D.M (seedM2 D α) m).comp D.Pcore =
        hyperpowerIter p D.M (seedM2 D α) m ∧
      D.Pcore.comp (hyperpowerIter p D.M (seedM2 D α) m) =
        hyperpowerIter p D.M (seedM2 D α) m :=
  ⟨hyperpowerIter_comp_Pcore_eq_self D p (seedM2_comp_Qrad_eq_zero D α) m,
   Pcore_comp_hyperpowerIter_eq_self D p (Qrad_comp_seedM2_eq_zero D α) m⟩

/-- Core residual polynomial identity for an `Index2Drazin` operator:
when `Q_rad ∘ X₀ = 0` and `X₀ ∘ Q_rad = 0`,
`P_core - M ∘ hyperpowerIter p M X₀ m = (P_core - M ∘ X₀) ^ (p ^ m)`. -/
theorem hyperpowerIter_index2_core_residual_pow (D : Index2Drazin 𝕜 V)
    (p : ℕ) (hp : 1 ≤ p) {X₀ : Module.End 𝕜 V}
    (hLeft : D.Qrad.comp X₀ = 0) (hRight : X₀.comp D.Qrad = 0) (m : ℕ) :
    D.Pcore - D.M.comp (hyperpowerIter p D.M X₀ m) =
      (D.Pcore - D.M.comp X₀) ^ (p ^ m) := by
  have hPX₀ : D.Pcore * X₀ = X₀ := by
    simpa only [Module.End.mul_eq_comp, hyperpowerIter_zero] using
      Pcore_comp_hyperpowerIter_eq_self D p hLeft 0
  have hX₀P : X₀ * D.Pcore = X₀ := by
    simpa only [Module.End.mul_eq_comp, hyperpowerIter_zero] using
      hyperpowerIter_comp_Pcore_eq_self D p hRight 0
  exact hyperpowerIter_core_residual_pow p hp D.Pcore_idem D.Pcore_comp_M hPX₀ hX₀P m

end Index2DrazinLevel

section MatrixAndStarSeeds

section MatrixSeeds

open scoped Matrix

variable {𝕜 : Type*} [CommRing 𝕜] {n : Type*} [Fintype n] [DecidableEq n]

/-- Matrix hyperpower seed `X₀ = α • M²`. -/
def matrixSeedM2 (M : Matrix n n 𝕜) (α : 𝕜) : Matrix n n 𝕜 :=
  α • (M ^ 2)

/-- Matrix hyperpower seed `X₀ = α • ((M²)ᵀ * M²)`. -/
def matrixSeedM2TM2 (M : Matrix n n 𝕜) (α : 𝕜) : Matrix n n 𝕜 :=
  α • ((M ^ 2)ᵀ * (M ^ 2))

/-- Step-0 right annihilation for `X₀ = α • M²`: `M * M * Q = 0 → matrixSeedM2 M α * Q = 0`. -/
theorem matrixSeedM2_mul_Qrad_eq_zero {M Q : Matrix n n 𝕜}
    (hMQ : M * M * Q = 0) (α : 𝕜) :
    matrixSeedM2 M α * Q = 0 := by
  unfold matrixSeedM2
  rw [pow_two, smul_mul_assoc, hMQ, smul_zero]

/-- Step-0 right annihilation for `X₀ = α • ((M²)ᵀ * M²)`:
`M * M * Q = 0 → matrixSeedM2TM2 M α * Q = 0`, even when `Q` is oblique. -/
theorem matrixSeedM2TM2_mul_Qrad_eq_zero {M Q : Matrix n n 𝕜}
    (hMQ : M * M * Q = 0) (α : 𝕜) :
    matrixSeedM2TM2 M α * Q = 0 := by
  unfold matrixSeedM2TM2
  rw [pow_two, smul_mul_assoc, mul_assoc ((M * M)ᵀ), hMQ, mul_zero, smul_zero]

/-- Inductive right annihilation for `X₀ = α • ((M²)ᵀ * M²)`:
`hyperpowerIter p M (matrixSeedM2TM2 M α) m * Q = 0` for all `m`. -/
theorem matrix_hyperpowerIter_seedM2TM2_mul_Qrad_eq_zero (p : ℕ)
    {M Q : Matrix n n 𝕜} (hMQ : M * M * Q = 0) (α : 𝕜) (m : ℕ) :
    hyperpowerIter p M (matrixSeedM2TM2 M α) m * Q = 0 :=
  hyperpowerIter_right_annihilator p M (matrixSeedM2TM2 M α) Q
    (matrixSeedM2TM2_mul_Qrad_eq_zero hMQ α) m

/-- Inductive right `P_core` preservation for `X₀ = α • ((M²)ᵀ * M²)` when `P + Q = 1`
and `M * M * Q = 0`. -/
theorem matrix_hyperpowerIter_seedM2TM2_mul_Pcore_eq_self (p : ℕ)
    {M P Q : Matrix n n 𝕜} (hPQ : P + Q = 1) (hMQ : M * M * Q = 0)
    (α : 𝕜) (m : ℕ) :
    hyperpowerIter p M (matrixSeedM2TM2 M α) m * P =
      hyperpowerIter p M (matrixSeedM2TM2 M α) m := by
  have hQ : hyperpowerIter p M (matrixSeedM2TM2 M α) m * Q = 0 :=
    matrix_hyperpowerIter_seedM2TM2_mul_Qrad_eq_zero p hMQ α m
  calc
    hyperpowerIter p M (matrixSeedM2TM2 M α) m * P
        = hyperpowerIter p M (matrixSeedM2TM2 M α) m * P +
            hyperpowerIter p M (matrixSeedM2TM2 M α) m * Q := by rw [hQ, add_zero]
    _ = hyperpowerIter p M (matrixSeedM2TM2 M α) m * (P + Q) := (mul_add _ _ _).symm
    _ = hyperpowerIter p M (matrixSeedM2TM2 M α) m * 1 := by rw [hPQ]
    _ = hyperpowerIter p M (matrixSeedM2TM2 M α) m := mul_one _

end MatrixSeeds

section StarRingSeeds

/-- `StarRing` generalization of step-0 right annihilation for `X₀ = α • (star (M²) * M²)`. -/
theorem starRing_seedM2StarM2_mul_Q_eq_zero
    {𝕜 R : Type*} [CommRing 𝕜] [Ring R] [StarRing R] [Algebra 𝕜 R]
    {M Q : R} (hMQ : M * M * Q = 0) (α : 𝕜) :
    (α • (star (M ^ 2) * M ^ 2)) * Q = 0 := by
  rw [smul_mul_assoc, pow_two, mul_assoc, hMQ, mul_zero, smul_zero]

/-- `StarRing` inductive right annihilation for `X₀ = α • (star (M²) * M²)`. -/
theorem starRing_hyperpowerIter_seedM2StarM2_mul_Q_eq_zero
    {𝕜 R : Type*} [CommRing 𝕜] [Ring R] [StarRing R] [Algebra 𝕜 R]
    (p : ℕ) {M Q : R} (hMQ : M * M * Q = 0) (α : 𝕜) (m : ℕ) :
    hyperpowerIter p M (α • (star (M ^ 2) * M ^ 2)) m * Q = 0 :=
  hyperpowerIter_right_annihilator p M (α • (star (M ^ 2) * M ^ 2)) Q
    (starRing_seedM2StarM2_mul_Q_eq_zero hMQ α) m

end StarRingSeeds

end MatrixAndStarSeeds

end AnnihilatorAndCorePreservation

section DikinEllipsoidExtensions

/-- Left bilinear shift invariance of `S.stab` along any Goldstone zero mode `q` (`S.M q = 0`). -/
theorem stab_add_ker_left {𝕜 : Type*} [CommRing 𝕜] {V : Type*} [AddCommGroup V] [Module 𝕜 V]
    (S : SymplecticIndex2Drazin 𝕜 V) {x q y : V} (hq : S.M q = 0) (c : 𝕜) :
    S.stab (x + c • q) y = S.stab x y := by
  dsimp [SymplecticIndex2Drazin.stab]
  rw [map_add, map_smul, hq, smul_zero, add_zero]

/-- Right bilinear shift invariance of `S.stab` along any Goldstone zero mode `q` (`S.M q = 0`). -/
theorem stab_add_ker_right {𝕜 : Type*} [CommRing 𝕜] {V : Type*} [AddCommGroup V] [Module 𝕜 V]
    (S : SymplecticIndex2Drazin 𝕜 V) {x y q : V} (hq : S.M q = 0) (c : 𝕜) :
    S.stab x (y + c • q) = S.stab x y := by
  have hω : S.ω (S.M x) q = 0 := by
    rw [S.ω_M_left x q, hq, map_zero, neg_zero]
  dsimp [SymplecticIndex2Drazin.stab]
  rw [map_add, map_smul, hω, smul_zero, add_zero]

/-- Origin-centered Dikin ellipsoid flatness along any Goldstone zero mode `q` (`S.M q = 0`),
reusing `SymplecticIndex2Drazin.dikinEllipsoid` and `SymplecticIndex2Drazin.dikin_flat_along_radical`. -/
theorem dikin_flat_along_radical_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    (S : SymplecticIndex2Drazin ℝ V) {x q : V} (hq : S.M q = 0) (c r : ℝ)
    (hx : x ∈ S.dikinEllipsoid 0 r) :
    x + c • q ∈ S.dikinEllipsoid 0 r :=
  (S.dikin_flat_along_radical 0 x q c r hq).2 hx

/-- Dikin ellipsoid flatness along the image of the nilpotent radical operator `S.Nrad z`,
since `S.M (S.Nrad z) = 0` follows from the index-2 condition `S.index2`. -/
theorem dikin_flat_along_Nrad {V : Type*} [AddCommGroup V] [Module ℝ V]
    (S : SymplecticIndex2Drazin ℝ V) (x₀ x z : V) (c r : ℝ)
    (hx : x ∈ S.dikinEllipsoid x₀ r) :
    x + c • S.Nrad z ∈ S.dikinEllipsoid x₀ r := by
  have hMNrad : S.M (S.Nrad z) = 0 := by
    have h := congrArg (fun f : Module.End ℝ V => f z) S.index2
    simpa only [LinearMap.comp_apply, LinearMap.zero_apply, Index2Drazin.Nrad,
      Index2Drazin.Qrad, Index2Drazin.Pcore] using h
  exact (S.dikin_flat_along_radical x₀ x (S.Nrad z) c r hMNrad).2 hx

end DikinEllipsoidExtensions

#print axioms hyperpowerStep_two_eq_nsStep
#print axioms hyperpowerStep_three_eq_hyperpower3Step
#print axioms hyperpowerStep_left_residual_pow
#print axioms hyperpowerIter_residual_pow
#print axioms hyperpowerIter_left_residual_pow
#print axioms hyperpowerIter_two_residual_pow
#print axioms hyperpowerIter_three_residual_pow
#print axioms hyperpowerIter_right_annihilator
#print axioms hyperpowerIter_left_annihilator
#print axioms hyperpowerIter_core_residual_pow
#print axioms seedM2_comp_Qrad_eq_zero
#print axioms hyperpowerIter_comp_Qrad_eq_zero
#print axioms hyperpowerIter_comp_Pcore_eq_self
#print axioms Pcore_comp_hyperpowerIter_eq_self
#print axioms hyperpowerIter_seedM2_preserves_Pcore
#print axioms hyperpowerIter_index2_core_residual_pow
#print axioms matrixSeedM2_mul_Qrad_eq_zero
#print axioms matrixSeedM2TM2_mul_Qrad_eq_zero
#print axioms matrix_hyperpowerIter_seedM2TM2_mul_Qrad_eq_zero
#print axioms matrix_hyperpowerIter_seedM2TM2_mul_Pcore_eq_self
#print axioms starRing_seedM2StarM2_mul_Q_eq_zero
#print axioms starRing_hyperpowerIter_seedM2StarM2_mul_Q_eq_zero
#print axioms stab_add_ker_left
#print axioms stab_add_ker_right
#print axioms dikin_flat_along_radical_zero
#print axioms dikin_flat_along_Nrad

end InfoGeometry.Algebraic.OzakiHyperpowerDrazin
