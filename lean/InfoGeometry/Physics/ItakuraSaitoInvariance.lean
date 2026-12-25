/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import InfoGeometry.Algebra.CuntzFibonacciBraidInclusion

/-!
# Itakura-Saito Operator Conjugation Invariance

Closes the operator-bridge open problem documented in
`docs/itakura_operator_bridge_open_problem.md`:
1. `operatorItakuraSaito`: noncommutative operator Itakura--Saito divergence
   `log (tr X) - log (tr Y) - tr (invOfImage Y * (X - Y))` over any `[Ring A]`.
2. `inv_pair_conj_ring`: under invertible operator conjugation `k * X * k_inv`
   (`k_inv * k = 1`, `k * k_inv = 1`), trace-conjugation invariance and
   inversion equivariance `invOfImage (k * Y * k_inv) = k * invOfImage Y * k_inv`
   preserve the pairing term `tr (invOfImage Y * (X - Y))`.
3. `operatorItakuraSaito_conj_invariant`: full Itakura--Saito divergence
   invariance under invertible commuting conjugation, plus concrete matrix-to-Cuntz
   instantiation `matrixToCuntz_itakuraSaito_conj_invariant`.
-/

namespace InfoGeometry.Physics.ItakuraSaitoInvariance

open CuntzFibonacciBraidInclusion
open InfoGeometry.Algebra.CuntzTensorQuotient

/-- Noncommutative operator Itakura--Saito divergence over a ring `A`
    equipped with a scalar readout `tr : A → ℝ` and inverse map `invOfImage : A → A`. -/
noncomputable def operatorItakuraSaito {A : Type*} [Ring A]
    (tr : A → ℝ) (invOfImage : A → A) (X Y : A) : ℝ :=
  Real.log (tr X) - Real.log (tr Y) - tr (invOfImage Y * (X - Y))

/-- **Lemma 1 (Log-Potential Conjugation):** Conjugation preserves `Real.log (tr X)`. -/
theorem log_potential_conj_preserved {A : Type*} [Ring A]
    (tr : A → ℝ) (k k_inv X : A)
    (h_tr : tr (k * X * k_inv) = tr X) :
    Real.log (tr (k * X * k_inv)) = Real.log (tr X) := by
  rw [h_tr]

/-- **Lemma 3 (Inversion-Pairing Conjugation over `[Ring A]`):**
    Under `k_inv * k = 1`, `invOfImage (k * Y * k_inv) = k * invOfImage Y * k_inv`,
    and `tr (k * (invOfImage Y * (X - Y)) * k_inv) = tr (invOfImage Y * (X - Y))`,
    the noncommutative pairing term is strictly invariant. -/
theorem inv_pair_conj_ring {A : Type*} [Ring A]
    (tr : A → ℝ) (invOfImage : A → A) (k k_inv X Y : A)
    (hk_inv : k_inv * k = 1)
    (h_inv_conj : invOfImage (k * Y * k_inv) = k * invOfImage Y * k_inv)
    (h_tr_pair : tr (k * (invOfImage Y * (X - Y)) * k_inv) = tr (invOfImage Y * (X - Y))) :
    tr (invOfImage (k * Y * k_inv) * (k * X * k_inv - k * Y * k_inv)) =
      tr (invOfImage Y * (X - Y)) := by
  have h_diff : k * X * k_inv - k * Y * k_inv = k * (X - Y) * k_inv := by
    noncomm_ring
  rw [h_diff, h_inv_conj]
  have h_prod :
      (k * invOfImage Y * k_inv) * (k * (X - Y) * k_inv) =
        k * (invOfImage Y * (X - Y)) * k_inv := by
    calc (k * invOfImage Y * k_inv) * (k * (X - Y) * k_inv)
        = k * invOfImage Y * (k_inv * k) * (X - Y) * k_inv := by noncomm_ring
      _ = k * invOfImage Y * 1 * (X - Y) * k_inv := by rw [hk_inv]
      _ = k * (invOfImage Y * (X - Y)) * k_inv := by noncomm_ring
  rw [h_prod, h_tr_pair]

/-- **Lemma 4 (Full Operator Itakura--Saito Conjugation Invariance):**
    Composes Lemmas 1–3 into exact invariance of `operatorItakuraSaito` under
    invertible conjugation `X ↦ k * X * k_inv`, `Y ↦ k * Y * k_inv`. -/
theorem operatorItakuraSaito_conj_invariant {A : Type*} [Ring A]
    (tr : A → ℝ) (invOfImage : A → A) (k k_inv X Y : A)
    (hk_inv : k_inv * k = 1)
    (h_trX : tr (k * X * k_inv) = tr X)
    (h_trY : tr (k * Y * k_inv) = tr Y)
    (h_inv_conj : invOfImage (k * Y * k_inv) = k * invOfImage Y * k_inv)
    (h_tr_pair : tr (k * (invOfImage Y * (X - Y)) * k_inv) = tr (invOfImage Y * (X - Y))) :
    operatorItakuraSaito tr invOfImage (k * X * k_inv) (k * Y * k_inv) =
      operatorItakuraSaito tr invOfImage X Y := by
  unfold operatorItakuraSaito
  rw [log_potential_conj_preserved tr k k_inv X h_trX,
      log_potential_conj_preserved tr k k_inv Y h_trY,
      inv_pair_conj_ring tr invOfImage k k_inv X Y hk_inv h_inv_conj h_tr_pair]

/-- Concrete instantiation for `matrixToCuntz n M`, `matrixToCuntz n N` in `CuntzAlg n`. -/
theorem matrixToCuntz_itakuraSaito_conj_invariant
    (n : ℕ) (tr : CuntzAlg n → ℝ) (invOfImage : CuntzAlg n → CuntzAlg n)
    (k k_inv : CuntzAlg n) (M N : Matrix (Fin n) (Fin n) ℂ)
    (hk_inv : k_inv * k = 1)
    (h_trM : tr (k * matrixToCuntz n M * k_inv) = tr (matrixToCuntz n M))
    (h_trN : tr (k * matrixToCuntz n N * k_inv) = tr (matrixToCuntz n N))
    (h_inv_conj :
      invOfImage (k * matrixToCuntz n N * k_inv) =
        k * invOfImage (matrixToCuntz n N) * k_inv)
    (h_tr_pair :
      tr (k * (invOfImage (matrixToCuntz n N) *
          (matrixToCuntz n M - matrixToCuntz n N)) * k_inv) =
        tr (invOfImage (matrixToCuntz n N) *
          (matrixToCuntz n M - matrixToCuntz n N))) :
    operatorItakuraSaito tr invOfImage
      (k * matrixToCuntz n M * k_inv) (k * matrixToCuntz n N * k_inv) =
    operatorItakuraSaito tr invOfImage (matrixToCuntz n M) (matrixToCuntz n N) :=
  operatorItakuraSaito_conj_invariant tr invOfImage k k_inv
    (matrixToCuntz n M) (matrixToCuntz n N) hk_inv h_trM h_trN h_inv_conj h_tr_pair

/-- **Count-to-Unity Modular Ratio Invariance:**
    For any Cuntz isometry `S` (`star S * S = 1`), conjugating `P` and `Q_inv` by `S`
    preserves the modular ratio `P * Q_inv` under `star S * (·) * S`. -/
theorem cuntz_isometry_preserves_modular_ratio {A : Type*} [Ring A] [StarRing A]
    (S P Q_inv : A) (hS : star S * S = 1) :
    let P_renorm := S * P * star S
    let Q_renorm_inv := S * Q_inv * star S
    star S * (P_renorm * Q_renorm_inv) * S = P * Q_inv := by
  intro P_renorm Q_renorm_inv
  calc star S * ((S * P * star S) * (S * Q_inv * star S)) * S
      = star S * (S * P * (star S * S) * Q_inv * star S) * S := by noncomm_ring
    _ = star S * (S * P * 1 * Q_inv * star S) * S := by rw [hS]
    _ = (star S * S) * (P * Q_inv) * (star S * S) := by noncomm_ring
    _ = 1 * (P * Q_inv) * 1 := by rw [hS]
    _ = P * Q_inv := by noncomm_ring

end InfoGeometry.Physics.ItakuraSaitoInvariance
