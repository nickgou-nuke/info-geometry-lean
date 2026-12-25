/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Star.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.NoncommRing

set_option autoImplicit false

namespace InfoGeometry.Synthesis.KreinCantorCRTShilovStack

open scoped BigOperators

/-!
# Three-Layer Epistemic Stack:
1. **Top (`KreinMetriplecticRotor`)**: Doubled-real Krein boost-to-rotor parity flip,
   `J`-commutant Dirac-sea protection, and two-sided Krein-unitary Cayley preservation
   of `R² = R`, `R# = R`, and `[R, J] = 0`.
2. **Middle (`CantorCRTPeirceGEMM`)**: Orthogonal CRT Peirce idempotent decomposition
   eliminating cross-channel GEMMs (`O(K)` parallel channels vs. `O(K²)` Ozaki-I bands).
3. **Bottom/Boundary (`SiegelCayleyDikinShilov`)**: Exact identity linking the `T > 0`
   Siegel–Cayley Dikin interior barrier `1 - (2R - 1)²` to the `T = 0` Shilov boundary
   idempotency defect `4(R - R²)`, plus the universal Cayley defect formula.
-/

-- ============================================================================
-- Layer 1: Krein Boost-to-Rotor Flip, J-Commutant Guard & Cayley Unitarity
-- ============================================================================

section KreinMetriplecticRotor

variable {A : Type*} [Ring A] [StarRing A]

/-- Indefinite Krein adjoint `X# = J X⋆ J`. -/
def kreinAdj (J X : A) : A := J * star X * J

lemma kreinAdj_involutive (J X : A) (hJ_sq : J * J = 1) (hJ_star : star J = J) :
    kreinAdj J (kreinAdj J X) = X := by
  unfold kreinAdj
  calc J * star (J * star X * J) * J
      = J * (star J * (star (star X) * star J)) * J := by rw [star_mul, star_mul]
    _ = J * (J * (X * J)) * J := by rw [star_star, hJ_star]
    _ = (J * J) * X * (J * J) := by noncomm_ring
    _ = 1 * X * 1 := by rw [hJ_sq]
    _ = X := by noncomm_ring

lemma kreinAdj_mul (J X Y : A) (hJ_sq : J * J = 1) :
    kreinAdj J (X * Y) = kreinAdj J Y * kreinAdj J X := by
  unfold kreinAdj
  calc J * star (X * Y) * J
      = J * (star Y * star X) * J := by rw [star_mul]
    _ = J * star Y * (1 * star X) * J := by noncomm_ring
    _ = (J * star Y * J) * (J * star X * J) := by
          have h1 : 1 * star X = (J * J) * star X := by rw [hJ_sq]
          rw [h1]; noncomm_ring

lemma kreinAdj_add (J X Y : A) :
    kreinAdj J (X + Y) = kreinAdj J X + kreinAdj J Y := by
  unfold kreinAdj; rw [star_add]; noncomm_ring

lemma kreinAdj_sub (J X Y : A) :
    kreinAdj J (X - Y) = kreinAdj J X - kreinAdj J Y := by
  unfold kreinAdj; rw [star_sub]; noncomm_ring

lemma kreinAdj_one (J : A) (hJ_sq : J * J = 1) :
    kreinAdj J 1 = 1 := by
  unfold kreinAdj; rw [star_one, mul_one, hJ_sq]

/--
**Boost-to-Rotor Parity Flip:**
Commuting a Krein-self-adjoint projector `R# = R` with a Krein-symmetric boost `H# = H`
produces a Krein-skew rotor generator `Ω = [R, H]` (`Ω# = -Ω`).
-/
theorem krein_boost_commutator_skew
    (J R H : A) (hJ_sq : J * J = 1)
    (hR : kreinAdj J R = R) (hH : kreinAdj J H = H) :
    let Ω := R * H - H * R
    kreinAdj J Ω = -Ω := by
  intro Ω
  dsimp [Ω]
  rw [kreinAdj_sub, kreinAdj_mul J R H hJ_sq, kreinAdj_mul J H R hJ_sq, hR, hH]
  noncomm_ring

/--
**Dirac-Sea `J`-Commutant Guard:**
Symmetrizing `H_even = H + J H J` ensures `Ω = [R, H_even]` is simultaneously Krein-skew,
Euclidean skew-Hermitian (`star Ω = -Ω`), and strictly `J`-commuting (`[Ω, J] = 0`).
-/
theorem krein_jEven_commutator_sea_safe
    (J R H : A) (hJ_sq : J * J = 1) (hJ_star : star J = J)
    (hR_adj : kreinAdj J R = R) (hR_comm : R * J = J * R)
    (hH_adj : kreinAdj J H = H) :
    let H_even := H + J * H * J
    let Ω := R * H_even - H_even * R
    kreinAdj J Ω = -Ω ∧ Ω * J = J * Ω ∧ star Ω = -Ω := by
  intro H_even Ω
  have hHe_comm : H_even * J = J * H_even := by
    dsimp [H_even]
    calc (H + J * H * J) * J
        = 1 * H * J + J * H * (J * J) := by noncomm_ring
      _ = (J * J) * H * J + J * H * 1 := by rw [hJ_sq]
      _ = J * (H + J * H * J) := by noncomm_ring
  have hJHJ_adj : kreinAdj J (J * H * J) = J * H * J := by
    calc kreinAdj J (J * H * J)
        = J * (star J * (star H * star J)) * J := by
            unfold kreinAdj; rw [star_mul, star_mul]
      _ = J * (J * star H * J) * J := by rw [hJ_star]; noncomm_ring
      _ = J * kreinAdj J H * J := rfl
      _ = J * H * J := by rw [hH_adj]
  have hHe_adj : kreinAdj J H_even = H_even := by
    dsimp [H_even]; rw [kreinAdj_add, hH_adj, hJHJ_adj]
  have hΩ_adj : kreinAdj J Ω = -Ω :=
    krein_boost_commutator_skew J R H_even hJ_sq hR_adj hHe_adj
  have hΩ_comm : Ω * J = J * Ω := by
    dsimp [Ω]
    calc (R * H_even - H_even * R) * J
        = R * (H_even * J) - H_even * (R * J) := by noncomm_ring
      _ = R * (J * H_even) - H_even * (J * R) := by rw [hHe_comm, hR_comm]
      _ = (R * J) * H_even - (H_even * J) * R := by noncomm_ring
      _ = (J * R) * H_even - (J * H_even) * R := by rw [hR_comm, hHe_comm]
      _ = J * (R * H_even - H_even * R) := by noncomm_ring
  have hΩ_star : star Ω = -Ω := by
    have hΩ_adj' : J * star Ω * J = -Ω := hΩ_adj
    calc star Ω = 1 * star Ω * 1 := by noncomm_ring
      _ = (J * J) * star Ω * (J * J) := by rw [hJ_sq]
      _ = J * (J * star Ω * J) * J := by noncomm_ring
      _ = J * (-Ω) * J := by rw [hΩ_adj']
      _ = -(J * (Ω * J)) := by noncomm_ring
      _ = -(J * (J * Ω)) := by rw [hΩ_comm]
      _ = -((J * J) * Ω) := by noncomm_ring
      _ = -(1 * Ω) := by rw [hJ_sq]
      _ = -Ω := by noncomm_ring
  exact ⟨hΩ_adj, hΩ_comm, hΩ_star⟩

/--
**Universal Cayley Defect & Krein-Unitary Rotor Theorem:**
For `C = (1 - G) * (1 + G)⁻¹`, `1 - C# C = P_inv# (2(G + G#)) P_inv`.
When `G# = -G` and `G J = J G`, `C` is two-sided Krein-unitary (`C# C = C C# = 1`)
and `R' = C R C#` preserves `R'² = R'`, `R'# = R'`, and `R' J = J R'`.
-/
theorem cayley_defect_identity
    (J G P_inv : A) (hJ_sq : J * J = 1)
    (hR_inv : (1 + G) * P_inv = 1) :
    let C := (1 - G) * P_inv
    1 - kreinAdj J C * C =
      kreinAdj J P_inv * (2 * (G + kreinAdj J G)) * P_inv := by
  intro C
  have hR_adj : kreinAdj J P_inv * (1 + kreinAdj J G) = 1 := by
    calc kreinAdj J P_inv * (1 + kreinAdj J G)
        = kreinAdj J P_inv * kreinAdj J (1 + G) := by
            rw [kreinAdj_add, kreinAdj_one J hJ_sq]
      _ = kreinAdj J ((1 + G) * P_inv) := (kreinAdj_mul J (1 + G) P_inv hJ_sq).symm
      _ = kreinAdj J 1 := by rw [hR_inv]
      _ = 1 := kreinAdj_one J hJ_sq
  have h1_expand :
      (kreinAdj J P_inv * (1 + kreinAdj J G)) * ((1 + G) * P_inv) = 1 := by
    rw [hR_adj, hR_inv, mul_one]
  have hC_adj : kreinAdj J C = kreinAdj J P_inv * (1 - kreinAdj J G) := by
    dsimp [C]
    rw [kreinAdj_mul J (1 - G) P_inv hJ_sq, kreinAdj_sub, kreinAdj_one J hJ_sq]
  calc 1 - kreinAdj J C * C
      = (kreinAdj J P_inv * (1 + kreinAdj J G)) * ((1 + G) * P_inv) -
        (kreinAdj J P_inv * (1 - kreinAdj J G)) * ((1 - G) * P_inv) := by
          dsimp [C]; rw [hC_adj, h1_expand]
    _ = kreinAdj J P_inv * (2 * (G + kreinAdj J G)) * P_inv := by rw [two_mul]; noncomm_ring

theorem krein_cayley_rotor_preserves_manifold
    (J G P_inv R : A) (hJ_sq : J * J = 1) (hJ_star : star J = J)
    (hL_inv : P_inv * (1 + G) = 1) (hR_inv : (1 + G) * P_inv = 1)
    (hG_skew : kreinAdj J G = -G) (hG_comm : G * J = J * G)
    (hR_idem : R * R = R) (hR_adj : kreinAdj J R = R) (hR_comm : R * J = J * R) :
    let C := (1 - G) * P_inv
    let R' := C * R * kreinAdj J C
    (kreinAdj J C * C = 1) ∧
    (C * kreinAdj J C = 1) ∧
    (R' * R' = R') ∧
    (kreinAdj J R' = R') ∧
    (R' * J = J * R') := by
  intro C R'
  have h_def := cayley_defect_identity J G P_inv hJ_sq hR_inv
  dsimp only at h_def
  have hCC1 : kreinAdj J C * C = 1 := by
    have hz : 1 - kreinAdj J C * C = 0 := by
      calc 1 - kreinAdj J C * C
          = kreinAdj J P_inv * (2 * (G + kreinAdj J G)) * P_inv := h_def
        _ = kreinAdj J P_inv * (2 * (G + -G)) * P_inv := by rw [hG_skew]
        _ = 0 := by rw [add_neg_cancel, mul_zero, mul_zero, zero_mul]
    calc kreinAdj J C * C = 1 - (1 - kreinAdj J C * C) := by noncomm_ring
      _ = 1 := by rw [hz]; noncomm_ring
  have h_comm_MP : (1 - G) * P_inv = P_inv * (1 - G) := by
    calc (1 - G) * P_inv = (P_inv * (1 + G)) * ((1 - G) * P_inv) := by rw [hL_inv, one_mul]
      _ = P_inv * ((1 - G) * ((1 + G) * P_inv)) := by noncomm_ring
      _ = P_inv * (1 - G) := by rw [hR_inv, mul_one]
  have hL_adj : (1 - G) * kreinAdj J P_inv = 1 := by
    have h1 : (1 + kreinAdj J G) * kreinAdj J P_inv = 1 := by
      calc (1 + kreinAdj J G) * kreinAdj J P_inv
          = kreinAdj J (1 + G) * kreinAdj J P_inv := by
              rw [kreinAdj_add, kreinAdj_one J hJ_sq]
        _ = kreinAdj J (P_inv * (1 + G)) := (kreinAdj_mul J P_inv (1 + G) hJ_sq).symm
        _ = 1 := by rw [hL_inv, kreinAdj_one J hJ_sq]
    rw [hG_skew] at h1
    calc (1 - G) * kreinAdj J P_inv = (1 + -G) * kreinAdj J P_inv := by noncomm_ring
      _ = 1 := h1
  have hCC2 : C * kreinAdj J C = 1 := by
    have hC_adj : kreinAdj J C = kreinAdj J P_inv * (1 + G) := by
      dsimp [C]
      rw [kreinAdj_mul J (1 - G) P_inv hJ_sq, kreinAdj_sub,
          kreinAdj_one J hJ_sq, hG_skew]
      noncomm_ring
    calc C * kreinAdj J C
        = (P_inv * (1 - G)) * (kreinAdj J P_inv * (1 + G)) := by
            rw [hC_adj]; dsimp [C]; rw [h_comm_MP]
      _ = P_inv * ((1 - G) * kreinAdj J P_inv) * (1 + G) := by noncomm_ring
      _ = P_inv * (1 + G) := by rw [hL_adj]; noncomm_ring
      _ = 1 := hL_inv
  have hP_comm : P_inv * J = J * P_inv := by
    calc P_inv * J = P_inv * J * ((1 + G) * P_inv) := by rw [hR_inv, mul_one]
      _ = P_inv * (J + J * G) * P_inv := by noncomm_ring
      _ = P_inv * (J + G * J) * P_inv := by rw [← hG_comm]
      _ = (P_inv * (1 + G)) * J * P_inv := by noncomm_ring
      _ = J * P_inv := by rw [hL_inv, one_mul]
  have hC_comm : C * J = J * C := by
    dsimp [C]
    calc (1 - G) * P_inv * J = (1 - G) * (P_inv * J) := by noncomm_ring
      _ = (1 - G) * (J * P_inv) := by rw [hP_comm]
      _ = (J - G * J) * P_inv := by noncomm_ring
      _ = (J - J * G) * P_inv := by rw [hG_comm]
      _ = J * ((1 - G) * P_inv) := by noncomm_ring
  have hCadj_comm : kreinAdj J C * J = J * kreinAdj J C := by
    calc kreinAdj J C * J = kreinAdj J C * (J * (C * kreinAdj J C)) := by rw [hCC2, mul_one]
      _ = kreinAdj J C * (J * C * kreinAdj J C) := by noncomm_ring
      _ = kreinAdj J C * (C * J * kreinAdj J C) := by rw [hC_comm]
      _ = (kreinAdj J C * C) * (J * kreinAdj J C) := by noncomm_ring
      _ = J * kreinAdj J C := by rw [hCC1, one_mul]
  have hR'_idem : R' * R' = R' := by
    dsimp [R']
    calc (C * R * kreinAdj J C) * (C * R * kreinAdj J C)
        = C * R * (kreinAdj J C * C) * R * kreinAdj J C := by noncomm_ring
      _ = C * (R * R) * kreinAdj J C := by rw [hCC1]; noncomm_ring
      _ = C * R * kreinAdj J C := by rw [hR_idem]
  have hR'_adj : kreinAdj J R' = R' := by
    dsimp [R']
    rw [kreinAdj_mul J (C * R) (kreinAdj J C) hJ_sq,
        kreinAdj_mul J C R hJ_sq,
        kreinAdj_involutive J C hJ_sq hJ_star, hR_adj]
    noncomm_ring
  have hR'_comm : R' * J = J * R' := by
    dsimp [R']
    calc C * R * kreinAdj J C * J
        = C * R * (kreinAdj J C * J) := by noncomm_ring
      _ = C * (R * J) * kreinAdj J C := by rw [hCadj_comm]; noncomm_ring
      _ = (C * J) * R * kreinAdj J C := by rw [hR_comm]; noncomm_ring
      _ = J * (C * R * kreinAdj J C) := by rw [hC_comm]; noncomm_ring
  exact ⟨hCC1, hCC2, hR'_idem, hR'_adj, hR'_comm⟩

end KreinMetriplecticRotor

-- ============================================================================
-- Layer 2: Profinite Cantor CRT Peirce Parallel GEMM vs. Ozaki-I Bands
-- ============================================================================

section CantorCRTPeirceGEMM

/--
**Ozaki-II Cantor CRT Parallel GEMM Decomposition:**
Central orthogonal CRT Peirce idempotents `∑ eⱼ = 1`, `eⱼ eₖ = δⱼₖ eⱼ` kill all `j ≠ k`
cross-channel matrix products and reconstruct `X * Y` from `|ι|` independent channel GEMMs.
-/
theorem crt_peirce_cross_channel_zero
    {B ι : Type*} [Ring B] [DecidableEq ι]
    (e : ι → B) (X Y : B) {j k : ι} (hjk : j ≠ k)
    (h_orth : ∀ a b : ι, e a * e b = if a = b then e a else 0)
    (h_comm : ∀ a : ι, ∀ Z : B, e a * Z = Z * e a) :
    (e j * X) * (e k * Y) = 0 := by
  calc (e j * X) * (e k * Y)
      = e j * (X * e k) * Y := by noncomm_ring
    _ = e j * (e k * X) * Y := by rw [← h_comm k X]
    _ = (e j * e k) * X * Y := by noncomm_ring
    _ = 0 := by rw [h_orth j k, if_neg hjk]; simp

theorem crt_peirce_parallel_gemm
    {B ι : Type*} [Ring B] [Fintype ι] [DecidableEq ι]
    (e : ι → B) (X Y : B)
    (h_sum : (∑ j : ι, e j) = 1)
    (h_orth : ∀ a b : ι, e a * e b = if a = b then e a else 0)
    (h_comm : ∀ a : ι, ∀ Z : B, e a * Z = Z * e a) :
    (∑ j : ι, e j * ((e j * X) * (e j * Y))) = X * Y := by
  have h_diag : ∀ j : ι, e j * ((e j * X) * (e j * Y)) = e j * (X * Y) := by
    intro j
    calc e j * ((e j * X) * (e j * Y))
        = e j * (e j * (X * e j) * Y) := by noncomm_ring
      _ = e j * (e j * (e j * X) * Y) := by rw [← h_comm j X]
      _ = (e j * e j) * e j * (X * Y) := by noncomm_ring
      _ = e j * (X * Y) := by
            have hidem : e j * e j = e j := by simpa using h_orth j j
            rw [hidem, hidem]
  calc (∑ j : ι, e j * ((e j * X) * (e j * Y)))
      = ∑ j : ι, e j * (X * Y) := by
          apply Finset.sum_congr rfl
          intro j _
          exact h_diag j
    _ = (∑ j : ι, e j) * (X * Y) := by rw [← Finset.sum_mul]
    _ = 1 * (X * Y) := by rw [h_sum]
    _ = X * Y := one_mul (X * Y)

/-- **Ozaki-I Radix Band Expansion:** requires `|α| × |β|` cross-band products. -/
theorem ozaki1_cantor_band_gemm
    {B α β : Type*} [Ring B] [Fintype α] [Fintype β]
    (X_band : α → B) (Y_band : β → B) :
    (∑ a : α, X_band a) * (∑ b : β, Y_band b) =
    ∑ a : α, ∑ b : β, X_band a * Y_band b := by
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]

end CantorCRTPeirceGEMM

-- ============================================================================
-- Layer 3: Siegel–Cayley Dikin Interior (T > 0) vs. Shilov Boundary (T = 0)
-- ============================================================================

section SiegelCayleyDikinShilov

/--
**Siegel–Cayley Dikin-Interior to Shilov-Boundary Identity:**
With `W = 2R - 1`, the Dikin interior barrier `1 - W²` equals `4(R - R²)`:
strictly positive for `T > 0` KMS thermal states `0 < R < 1`, and vanishing identically
on the `T = 0` pure-state Shilov boundary `R² = R`.
-/
theorem shilov_dikin_defect_identity {B : Type*} [Ring B] (R : B) :
    1 - (2 * R - 1) * (2 * R - 1) = 4 * (R - R * R) := by
  have h2R : (2 : B) * R = R + R := two_mul R
  have h4X : (4 : B) * (R - R * R) = (R - R * R) + (R - R * R) + (R - R * R) + (R - R * R) := by
    rw [show (4 : B) = 1 + 1 + 1 + 1 by norm_num, add_mul, add_mul, add_mul, one_mul]
  rw [h2R, h4X]
  noncomm_ring

end SiegelCayleyDikinShilov

end InfoGeometry.Synthesis.KreinCantorCRTShilovStack
