/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Core.PeirceDoubleCommutator
import InfoGeometry.Core.JordanAssociator
import InfoGeometry.Dynamics.MatrixZetaSpectralDisk
import InfoGeometry.Physics.CubicNLSAKNSLaxPair
import InfoGeometry.Twistor.TwistorJonesCayleyCoherencyBridge
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Logic.Relation
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic

/-!
# Observable-Transport Obstructions and Acyclic Causal Synthesis

Formalizes the genuinely new theorems across observable projections, holonomy/covariance,
aporia/quantifier obstructions, and the acyclic causal poset `(𝒫, ≺)`, while importing and
reusing without duplication:
- `InfoGeometry.Core.PeirceDoubleCommutator` (Peirce cut & double commutator),
- `InfoGeometry.Core.JordanAssociator` (Jordan-Lie associator law),
- `InfoGeometry.Dynamics.MatrixZetaSpectralDisk` (`trace_radius_counterexample`),
- `InfoGeometry.Physics.CubicNLSAKNSLaxPair` (AKNS nilpotent commutator & NLS curvature),
- `InfoGeometry.Twistor.TwistorJonesCayleyCoherencyBridge` (projective para-Kähler `(0,0)`-homogeneity).

## Implemented Theorems
1. **Logistic KZ Commutator & Maurer-Cartan Split** (`kzMixture_commutator`, `maurerCartan_left_sub_right`).
2. **Twisted Group Return** (`twisted_group_return_iff`).
3. **Inner-Gauge Covariance of Non-Commutative Cross-Ratio** (`mobius_sub_mobius`,
   `ncCrossRatio_mobius_covariance`).
4. **Contragredient Pencil-Twistor Equivalence** (`contragredient_pencil_inv_mul`, `det_pencil_factor`,
   `contragredient_incidence_equiv`).
5. **Clifford Non-Commutative Doubling Sign** (`wordProd_mul_reverse`, `wordProd_sq`).
6. **Law-Relativity of Aporia & Shifted `q`-Commutator** (`qInt_mul`, `qOpT_comp`,
   `qOpT_aporia_eval_one`, `qOpU_eval_one`, `qOpU_commutator`, `qOpU_commutator_two_three_eval_two`).
7. **Cyclotomic Tangency Quantifier Inversion** (`cyclotomic_tangency_finite_exists`,
   `cyclotomic_tangency_all_primes_eq_zero`).
8. **Fiberwise-Leibniz `q`-Wronskian No-Go** (`fiberwise_leibniz_wronskian_identity`,
   `fiberwise_leibniz_wronskian_nogo`).
9. **Acyclic Causal Poset `(𝒫, ≺)`** (`causalLevel_lt_of_lt`, `causalLt_irrefl`, `causalLt_asymm`,
    `causalLt_trans`).
   *(Note: `trace_radius_counterexample` is owned and imported via `InfoGeometry.Dynamics.MatrixZetaSpectralDisk`.)*
-/

noncomputable section

namespace InfoGeometry.Canonical.ObservableTransportObstructionBridge

open scoped BigOperators Matrix Polynomial

/-! ## Section 1 (Thm 2.2): Logistic KZ Commutator & Maurer-Cartan Split -/

/-- Probability-weighted KZ transport generator `H(p) = (1 - p) A + p B`. -/
def kzMixture {R : Type*} [Ring R] [Algebra ℝ R] (p : ℝ) (A B : R) : R :=
  (1 - p) • A + p • B

/-- Non-commutativity of the logistic KZ connection at distinct times:
`[H(p), H(q)] = (q - p) • [A, B]`. -/
theorem kzMixture_commutator {R : Type*} [Ring R] [Algebra ℝ R] (p q : ℝ) (A B : R) :
    kzMixture p A B * kzMixture q A B - kzMixture q A B * kzMixture p A B =
      (q - p) • (A * B - B * A) := by
  have h1 : ∀ r : ℝ, kzMixture r A B = A + r • (B - A) := by
    intro r
    rw [kzMixture, sub_smul, one_smul, smul_sub]
    abel
  rw [h1 p, h1 q]
  simp only [add_mul, mul_add, smul_add, smul_mul_assoc, mul_smul_comm, smul_smul]
  have hpq : p * q = q * p := mul_comm p q
  rw [hpq]
  have hcalc :
      (A * A + p • ((B - A) * A) + (q • (A * (B - A)) + (q * p) • ((B - A) * (B - A)))) -
        (A * A + q • ((B - A) * A) + (p • (A * (B - A)) + (q * p) • ((B - A) * (B - A)))) =
        (q - p) • (A * (B - A) - (B - A) * A) := by
    calc (A * A + p • ((B - A) * A) + (q • (A * (B - A)) + (q * p) • ((B - A) * (B - A)))) -
          (A * A + q • ((B - A) * A) + (p • (A * (B - A)) + (q * p) • ((B - A) * (B - A))))
        = (q • (A * (B - A)) - p • (A * (B - A))) - (q • ((B - A) * A) - p • ((B - A) * A)) := by
          abel
      _ = (q - p) • (A * (B - A)) - (q - p) • ((B - A) * A) := by
          rw [← sub_smul, ← sub_smul]
      _ = (q - p) • (A * (B - A) - (B - A) * A) := (smul_sub _ _ _).symm
  have hAB : A * (B - A) - (B - A) * A = A * B - B * A := by noncomm_ring
  rw [hcalc, hAB]

/-- Difference between left and right Maurer-Cartan discrepancies:
`(dX - U⁻¹ dU) - (dX - dU U⁻¹) = [dU, U⁻¹]`. -/
theorem maurerCartan_left_sub_right {R : Type*} [Ring R] (dX dU Uinv : R) :
    (dX - Uinv * dU) - (dX - dU * Uinv) = dU * Uinv - Uinv * dU := by
  abel

/-! ## Section 2 (Thm 2.3): Twisted Group Return -/

/-- Recursive prefix product `P_A(0) = 1`, `P_A(i + 1) = A i * P_A(i)`. -/
def prefixProd {G : Type*} [Group G] (A : ℕ → G) : ℕ → G
  | 0 => 1
  | i + 1 => A i * prefixProd A i

/-- Intertwining trajectory `B_i h_i = h_{i+1} A_i` from `x` to `σ x` exists iff the endpoints
satisfy twisted return `P_B(n) = σ(x) P_A(n) x⁻¹`. -/
theorem twisted_group_return_iff {G : Type*} [Group G]
    (A B : ℕ → G) (x : G) (σ : G → G) (n : ℕ) :
    (∃ h : ℕ → G, h 0 = x ∧ h n = σ x ∧ ∀ i < n, B i * h i = h (i + 1) * A i) ↔
      prefixProd B n = σ x * prefixProd A n * x⁻¹ := by
  constructor
  · rintro ⟨h, h0, hn, hstep⟩
    have hinv : ∀ i ≤ n, h i = prefixProd B i * x * (prefixProd A i)⁻¹ := by
      intro i
      induction i with
      | zero =>
        intro _
        simp [prefixProd, h0]
      | succ k ih =>
        intro hk
        have hk' : k ≤ n := Nat.le_of_succ_le hk
        have hlt : k < n := hk
        have hstep_k := hstep k hlt
        have h_next : h (k + 1) = B k * h k * (A k)⁻¹ := by
          calc h (k + 1) = (h (k + 1) * A k) * (A k)⁻¹ := by simp [mul_assoc]
            _ = (B k * h k) * (A k)⁻¹ := by rw [hstep_k]
        rw [h_next, ih hk', prefixProd, prefixProd, mul_inv_rev]
        group
    have hn_eq := hinv n le_rfl
    rw [hn] at hn_eq
    calc prefixProd B n
        = (prefixProd B n * x * (prefixProd A n)⁻¹) * prefixProd A n * x⁻¹ := by group
      _ = σ x * prefixProd A n * x⁻¹ := by rw [← hn_eq]
  · intro hret
    refine ⟨fun i => prefixProd B i * x * (prefixProd A i)⁻¹, ?_, ?_, ?_⟩
    · simp [prefixProd]
    · dsimp only
      rw [hret]
      group
    · intro i _
      dsimp only
      rw [prefixProd, prefixProd, mul_inv_rev]
      group

/-! ## Section 3 (Thm 2.4(2)): Inner-Gauge Covariance of Non-Commutative Cross-Ratio -/

/-- Non-commutative Möbius fractional-linear transformation `(A Z + B)(C Z + D)⁻¹`. -/
def mobius {R : Type*} [Ring R] (A B C D Z : R) (h : IsUnit (C * Z + D)) : R :=
  (A * Z + B) * (h.unit⁻¹ : Rˣ).val

/-- Non-commutative derivative/gauge multiplier `W(Z) = A - (M · Z) C`. -/
def gaugeW {R : Type*} [Ring R] (A B C D Z : R) (h : IsUnit (C * Z + D)) : R :=
  A - mobius A B C D Z h * C

private lemma mobius_mul_denom {R : Type*} [Ring R] (A B C D Z : R) (h : IsUnit (C * Z + D)) :
    mobius A B C D Z h * (C * Z + D) = A * Z + B := by
  rw [mobius, mul_assoc]
  have hinv : (h.unit⁻¹ : Rˣ).val * (C * Z + D) = 1 := by
    change (h.unit⁻¹ : Rˣ).val * (h.unit : Rˣ).val = 1
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  rw [hinv, mul_one]

/-- Exact Möbius difference identity:
`M·Z₁ - M·Z₂ = W(Z₁) (Z₁ - Z₂) (C Z₂ + D)⁻¹`. -/
theorem mobius_sub_mobius {R : Type*} [Ring R] (A B C D Z₁ Z₂ : R)
    (h₁ : IsUnit (C * Z₁ + D)) (h₂ : IsUnit (C * Z₂ + D)) :
    mobius A B C D Z₁ h₁ - mobius A B C D Z₂ h₂ =
      gaugeW A B C D Z₁ h₁ * (Z₁ - Z₂) * (h₂.unit⁻¹ : Rˣ).val := by
  have hm1 := mobius_mul_denom A B C D Z₁ h₁
  have hm2 := mobius_mul_denom A B C D Z₂ h₂
  have hmid :
      gaugeW A B C D Z₁ h₁ * (Z₁ - Z₂) =
        mobius A B C D Z₁ h₁ * (C * Z₂ + D) - (A * Z₂ + B) := by
    rw [gaugeW]
    have hD1 : mobius A B C D Z₁ h₁ * C * Z₁ + mobius A B C D Z₁ h₁ * D = A * Z₁ + B := by
      calc mobius A B C D Z₁ h₁ * C * Z₁ + mobius A B C D Z₁ h₁ * D
          = mobius A B C D Z₁ h₁ * (C * Z₁ + D) := by noncomm_ring
        _ = A * Z₁ + B := hm1
    calc (A - mobius A B C D Z₁ h₁ * C) * (Z₁ - Z₂)
        = (A * Z₁ + B) - (mobius A B C D Z₁ h₁ * C * Z₁ + mobius A B C D Z₁ h₁ * D) +
            (mobius A B C D Z₁ h₁ * (C * Z₂ + D) - (A * Z₂ + B)) := by noncomm_ring
      _ = mobius A B C D Z₁ h₁ * (C * Z₂ + D) - (A * Z₂ + B) := by
          rw [hD1, sub_self, zero_add]
  rw [hmid, sub_mul, ← hm2]
  have hinv2 : (C * Z₂ + D) * (h₂.unit⁻¹ : Rˣ).val = 1 := by
    change (h₂.unit : Rˣ).val * (h₂.unit⁻¹ : Rˣ).val = 1
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  rw [mul_assoc, hinv2, mul_one, mul_assoc, hinv2, mul_one]

/-- Non-commutative cross-ratio `(Z₁ - Z₃)(Z₂ - Z₃)⁻¹(Z₂ - Z₄)(Z₁ - Z₄)⁻¹` on `ℙ¹(R)`. -/
def ncCrossRatio {R : Type*} [Ring R] (Z₁ Z₂ Z₃ Z₄ : R)
    (h₂₃ : IsUnit (Z₂ - Z₃)) (h₁₄ : IsUnit (Z₁ - Z₄)) : R :=
  (Z₁ - Z₃) * (h₂₃.unit⁻¹ : Rˣ).val * (Z₂ - Z₄) * (h₁₄.unit⁻¹ : Rˣ).val

private lemma unit_inv_eq_of_eq_triple {R : Type*} [Ring R]
    {x a b c : R} (hx : IsUnit x) (ha : IsUnit a) (hb : IsUnit b) (hc : IsUnit c)
    (heq : x = a * b * c) :
    (hx.unit⁻¹ : Rˣ).val = (hc.unit⁻¹ : Rˣ).val * (hb.unit⁻¹ : Rˣ).val * (ha.unit⁻¹ : Rˣ).val := by
  have hu : hx.unit = ha.unit * hb.unit * hc.unit := by
    apply Units.ext
    simpa [Units.val_mul] using heq
  rw [hu, mul_inv_rev, mul_inv_rev]
  simp only [Units.val_mul, mul_assoc]

/-- Inner-gauge covariance of the non-commutative cross-ratio under Möbius action:
`R(M·Z₁, M·Z₂; M·Z₃, M·Z₄) = W(Z₁) R(Z₁, Z₂; Z₃, Z₄) W(Z₁)⁻¹`. -/
theorem ncCrossRatio_mobius_covariance {R : Type*} [Ring R]
    (A B C D Z₁ Z₂ Z₃ Z₄ : R)
    (h₁ : IsUnit (C * Z₁ + D)) (h₂ : IsUnit (C * Z₂ + D))
    (h₃ : IsUnit (C * Z₃ + D)) (h₄ : IsUnit (C * Z₄ + D))
    (hW₁ : IsUnit (gaugeW A B C D Z₁ h₁)) (hW₂ : IsUnit (gaugeW A B C D Z₂ h₂))
    (h₂₃ : IsUnit (Z₂ - Z₃)) (h₁₄ : IsUnit (Z₁ - Z₄))
    (hM₂₃ : IsUnit (mobius A B C D Z₂ h₂ - mobius A B C D Z₃ h₃))
    (hM₁₄ : IsUnit (mobius A B C D Z₁ h₁ - mobius A B C D Z₄ h₄)) :
    ncCrossRatio (mobius A B C D Z₁ h₁) (mobius A B C D Z₂ h₂)
      (mobius A B C D Z₃ h₃) (mobius A B C D Z₄ h₄) hM₂₃ hM₁₄ =
      gaugeW A B C D Z₁ h₁ * ncCrossRatio Z₁ Z₂ Z₃ Z₄ h₂₃ h₁₄ * (hW₁.unit⁻¹ : Rˣ).val := by
  have h13 := mobius_sub_mobius A B C D Z₁ Z₃ h₁ h₃
  have h23 := mobius_sub_mobius A B C D Z₂ Z₃ h₂ h₃
  have h24 := mobius_sub_mobius A B C D Z₂ Z₄ h₂ h₄
  have h14 := mobius_sub_mobius A B C D Z₁ Z₄ h₁ h₄
  have h3inv : IsUnit (h₃.unit⁻¹ : Rˣ).val := h₃.unit⁻¹.isUnit
  have h4inv : IsUnit (h₄.unit⁻¹ : Rˣ).val := h₄.unit⁻¹.isUnit
  have h3_cancel : (h₃.unit⁻¹ : Rˣ).val * (h₃.unit : Rˣ).val = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have h4_cancel : (h₄.unit⁻¹ : Rˣ).val * (h₄.unit : Rˣ).val = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hM23_clean :
      (hM₂₃.unit⁻¹ : Rˣ).val = (h₃.unit : Rˣ).val * (h₂₃.unit⁻¹ : Rˣ).val * (hW₂.unit⁻¹ : Rˣ).val := by
    have hv := unit_inv_eq_of_eq_triple hM₂₃ hW₂ h₂₃ h3inv h23
    have hinv_inv : (h3inv.unit⁻¹ : Rˣ).val = (h₃.unit : Rˣ).val := by
      calc (h3inv.unit⁻¹ : Rˣ).val
          = (h3inv.unit⁻¹ : Rˣ).val * ((h₃.unit⁻¹ : Rˣ).val * (h₃.unit : Rˣ).val) := by
            rw [h3_cancel, mul_one]
        _ = ((h3inv.unit⁻¹ : Rˣ).val * (h3inv.unit : Rˣ).val) * (h₃.unit : Rˣ).val := by
            rw [mul_assoc]; rfl
        _ = 1 * (h₃.unit : Rˣ).val := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
        _ = (h₃.unit : Rˣ).val := one_mul _
    rw [hinv_inv] at hv
    exact hv
  have hM14_clean :
      (hM₁₄.unit⁻¹ : Rˣ).val = (h₄.unit : Rˣ).val * (h₁₄.unit⁻¹ : Rˣ).val * (hW₁.unit⁻¹ : Rˣ).val := by
    have hv := unit_inv_eq_of_eq_triple hM₁₄ hW₁ h₁₄ h4inv h14
    have hinv_inv : (h4inv.unit⁻¹ : Rˣ).val = (h₄.unit : Rˣ).val := by
      calc (h4inv.unit⁻¹ : Rˣ).val
          = (h4inv.unit⁻¹ : Rˣ).val * ((h₄.unit⁻¹ : Rˣ).val * (h₄.unit : Rˣ).val) := by
            rw [h4_cancel, mul_one]
        _ = ((h4inv.unit⁻¹ : Rˣ).val * (h4inv.unit : Rˣ).val) * (h₄.unit : Rˣ).val := by
            rw [mul_assoc]; rfl
        _ = 1 * (h₄.unit : Rˣ).val := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
        _ = (h₄.unit : Rˣ).val := one_mul _
    rw [hinv_inv] at hv
    exact hv
  have hW2_cancel : (hW₂.unit⁻¹ : Rˣ).val * gaugeW A B C D Z₂ h₂ = 1 := by
    change (hW₂.unit⁻¹ : Rˣ).val * (hW₂.unit : Rˣ).val = 1
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  rw [ncCrossRatio, h13, h24, hM23_clean, hM14_clean, ncCrossRatio]
  calc (gaugeW A B C D Z₁ h₁ * (Z₁ - Z₃) * (h₃.unit⁻¹ : Rˣ).val) *
        ((h₃.unit : Rˣ).val * (h₂₃.unit⁻¹ : Rˣ).val * (hW₂.unit⁻¹ : Rˣ).val) *
        (gaugeW A B C D Z₂ h₂ * (Z₂ - Z₄) * (h₄.unit⁻¹ : Rˣ).val) *
        ((h₄.unit : Rˣ).val * (h₁₄.unit⁻¹ : Rˣ).val * (hW₁.unit⁻¹ : Rˣ).val)
      = gaugeW A B C D Z₁ h₁ * (Z₁ - Z₃) * ((h₃.unit⁻¹ : Rˣ).val * (h₃.unit : Rˣ).val) *
          (h₂₃.unit⁻¹ : Rˣ).val * ((hW₂.unit⁻¹ : Rˣ).val * gaugeW A B C D Z₂ h₂) *
          (Z₂ - Z₄) * ((h₄.unit⁻¹ : Rˣ).val * (h₄.unit : Rˣ).val) * (h₁₄.unit⁻¹ : Rˣ).val *
          (hW₁.unit⁻¹ : Rˣ).val := by noncomm_ring
    _ = gaugeW A B C D Z₁ h₁ * ((Z₁ - Z₃) * (h₂₃.unit⁻¹ : Rˣ).val * (Z₂ - Z₄) * (h₁₄.unit⁻¹ : Rˣ).val) *
          (hW₁.unit⁻¹ : Rˣ).val := by
          rw [h3_cancel, h4_cancel, hW2_cancel, mul_one, mul_one, mul_one]; noncomm_ring

/-! ## Section 4 (Thm 2.5): Contragredient Pencil-Twistor Equivalence -/

/-- Operator contragredient congruence: `(C P C*)⁻¹ (C H C*) = (C*)⁻¹ (P⁻¹ H) C*`. -/
theorem contragredient_pencil_inv_mul {R : Type*} [Ring R]
    (P H C Cstar : R) (hP : IsUnit P) (hC : IsUnit C) (hCs : IsUnit Cstar) :
    ((hCs.unit⁻¹ : Rˣ).val * (hP.unit⁻¹ : Rˣ).val * (hC.unit⁻¹ : Rˣ).val) * (C * H * Cstar) =
      (hCs.unit⁻¹ : Rˣ).val * ((hP.unit⁻¹ : Rˣ).val * H) * Cstar := by
  have hCc : (hC.unit⁻¹ : Rˣ).val * C = 1 := by
    change (hC.unit⁻¹ : Rˣ).val * (hC.unit : Rˣ).val = 1
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  calc ((hCs.unit⁻¹ : Rˣ).val * (hP.unit⁻¹ : Rˣ).val * (hC.unit⁻¹ : Rˣ).val) * (C * H * Cstar)
      = (hCs.unit⁻¹ : Rˣ).val * (hP.unit⁻¹ : Rˣ).val * ((hC.unit⁻¹ : Rˣ).val * C) * H * Cstar := by
        noncomm_ring
    _ = (hCs.unit⁻¹ : Rˣ).val * ((hP.unit⁻¹ : Rˣ).val * H) * Cstar := by
        rw [hCc, mul_one]; noncomm_ring

/-- Matrix pencil factorization `det(P - z • H) = det P * det(1 - z • P⁻¹ H)`. -/
theorem det_pencil_factor {n : ℕ} {K : Type*} [CommRing K]
    (P H : Matrix (Fin n) (Fin n) K) (z : K) (hP : IsUnit P) :
    (P - z • H).det = P.det * (1 - z • ((hP.unit⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ).val * H)).det := by
  have hPinv : P * (hP.unit⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ).val = 1 := by
    change (hP.unit : (Matrix (Fin n) (Fin n) K)ˣ).val * (hP.unit⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ).val = 1
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hmat : P - z • H = P * (1 - z • ((hP.unit⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ).val * H)) := by
    rw [mul_sub, mul_one, Matrix.mul_smul, ← Matrix.mul_assoc, hPinv, Matrix.one_mul]
  rw [hmat, Matrix.det_mul]

/-- Twistor incidence pairing `(i X π, π)` transforms contragrediently under `T_C (ω, π) = (C ω, (C*)⁻¹ π)`:
`T_C (Inc_X π) = Inc_{C X C*} ((C*)⁻¹ π)`. -/
theorem contragredient_incidence_equiv {n : ℕ}
    (X C Cstar CstarInv : Matrix (Fin n) (Fin n) ℂ) (π : Fin n → ℂ)
    (hinv : Cstar * CstarInv = 1) :
    (C.mulVec (Complex.I • X.mulVec π), CstarInv.mulVec π) =
      (Complex.I • (C * X * Cstar).mulVec (CstarInv.mulVec π), CstarInv.mulVec π) := by
  ext1
  · simp only [Matrix.mulVec_smul]
    congr 1
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
      hinv, Matrix.mul_one, ← Matrix.mulVec_mulVec]
  · rfl

/-! ## Section 5 (Thm 3.1): Clifford Non-Commutative Doubling Sign -/

/-- Ordered product `e_{i₁} ⋯ e_{i_k}` along a list of generator indices. -/
def wordProd {R ι : Type*} [Ring R] (e : ι → R) (l : List ι) : R :=
  (l.map e).prod

private lemma neg_one_pow_comm {R : Type*} [Ring R] (k : ℕ) (x : R) :
    (-1 : R) ^ k * x = x * (-1 : R) ^ k := by
  induction k with
  | zero => simp
  | succ m ih =>
    calc (-1 : R) ^ (m + 1) * x
        = ((-1 : R) ^ m * (-1 : R)) * x := by rw [pow_succ]
      _ = (-1 : R) ^ m * ((-1 : R) * x) := mul_assoc _ _ _
      _ = (-1 : R) ^ m * (x * (-1 : R)) := by rw [neg_one_mul, mul_neg_one]
      _ = ((-1 : R) ^ m * x) * (-1 : R) := (mul_assoc _ _ _).symm
      _ = (x * (-1 : R) ^ m) * (-1 : R) := by rw [ih]
      _ = x * (-1 : R) ^ (m + 1) := by rw [mul_assoc, ← pow_succ]

private lemma neg_one_pow_comm_left {R : Type*} [Ring R] (k : ℕ) (x : R) :
    x * (-1 : R) ^ k = (-1 : R) ^ k * x :=
  (neg_one_pow_comm k x).symm

private lemma wordProd_comm_tail {R ι : Type*} [Ring R] (e : ι → R)
    (hanti : ∀ i j, i ≠ j → e i * e j = -(e j * e i))
    (a : ι) (t : List ι) (ha : a ∉ t) :
    e a * wordProd e t = (-1 : R) ^ t.length * wordProd e t * e a := by
  induction t with
  | nil =>
    simp [wordProd]
  | cons b bs ih =>
    have hab : a ≠ b := fun h => ha (h ▸ List.mem_cons_self)
    have habs : a ∉ bs := fun h => ha (List.mem_cons_of_mem b h)
    simp only [wordProd, List.map_cons, List.prod_cons, List.length_cons, pow_succ']
    calc e a * (e b * (bs.map e).prod)
        = (e a * e b) * (bs.map e).prod := (mul_assoc _ _ _).symm
      _ = (-(e b * e a)) * (bs.map e).prod := by rw [hanti a b hab]
      _ = -(e b * (e a * wordProd e bs)) := by simp [wordProd, mul_assoc]
      _ = -(e b * (((-1 : R) ^ bs.length * wordProd e bs) * e a)) := by rw [ih habs]
      _ = -((e b * (-1 : R) ^ bs.length) * (wordProd e bs * e a)) := by simp [mul_assoc]
      _ = -(((-1 : R) ^ bs.length * e b) * (wordProd e bs * e a)) := by
          rw [neg_one_pow_comm_left bs.length (e b)]
      _ = ((-1 : R) * (-1 : R) ^ bs.length) * (e b * (bs.map e).prod) * e a := by
          simp only [wordProd, neg_mul, one_mul, mul_assoc]

/-- Reversal cancellation for distinct generators (`e_i² = 1`, `e_i e_j = - e_j e_i`):
`w * w^{rev} = 1`. -/
theorem wordProd_mul_reverse {R ι : Type*} [Ring R] (e : ι → R)
    (hsq : ∀ i, e i * e i = 1)
    (l : List ι) :
    wordProd e l * wordProd e l.reverse = 1 := by
  induction l with
  | nil => simp [wordProd]
  | cons a t ih =>
    simp only [wordProd, List.map_cons, List.reverse_cons, List.map_append, List.prod_cons,
      List.prod_append, List.map_nil, List.prod_nil, mul_one]
    calc e a * (t.map e).prod * ((t.reverse.map e).prod * e a)
        = e a * ((t.map e).prod * (t.reverse.map e).prod) * e a := by noncomm_ring
      _ = e a * (wordProd e t * wordProd e t.reverse) * e a := rfl
      _ = e a * 1 * e a := by rw [ih]
      _ = e a * e a := by rw [mul_one]
      _ = 1 := hsq a

/-- Exact sign identity for squaring an ordered Clifford word of length `k`:
`w² = (-1)^{k(k-1)/2} · 1`. -/
theorem wordProd_sq {R ι : Type*} [Ring R] (e : ι → R)
    (hsq : ∀ i, e i * e i = 1) (hanti : ∀ i j, i ≠ j → e i * e j = -(e j * e i))
    (l : List ι) (hl : l.Nodup) :
    wordProd e l * wordProd e l = (-1 : R) ^ (l.length * (l.length - 1) / 2) := by
  have hrev :
      wordProd e l = (-1 : R) ^ (l.length * (l.length - 1) / 2) * wordProd e l.reverse := by
    induction l with
    | nil => simp [wordProd]
    | cons a t ih =>
      rw [List.nodup_cons] at hl
      have ih' := ih hl.2
      simp only [wordProd, List.map_cons, List.prod_cons, List.length_cons,
        Nat.add_one_sub_one, List.reverse_cons, List.map_append, List.prod_append,
        List.map_nil, List.prod_nil, mul_one]
      have ha_rev : a ∉ t.reverse := by simpa [List.mem_reverse] using hl.1
      have hcomm := wordProd_comm_tail e hanti a t.reverse ha_rev
      rw [List.length_reverse] at hcomm
      have hsum :
          t.length + t.length * (t.length - 1) / 2 =
            (t.length + 1) * t.length / 2 := by
        cases ht : t.length with
        | zero => simp
        | succ m =>
          have h1 : (m + 1) * m + (m + 1) * 2 = (m + 2) * (m + 1) := by ring
          calc (m + 1) + (m + 1) * m / 2
              = (m + 1) * m / 2 + (m + 1) := Nat.add_comm _ _
            _ = ((m + 1) * m + (m + 1) * 2) / 2 := (Nat.add_mul_div_right _ _ (by norm_num)).symm
            _ = (m + 2) * (m + 1) / 2 := by rw [h1]
      calc e a * wordProd e t
          = e a * ((-1 : R) ^ (t.length * (t.length - 1) / 2) * wordProd e t.reverse) := by
            rw [← ih']
        _ = (e a * (-1 : R) ^ (t.length * (t.length - 1) / 2)) * wordProd e t.reverse :=
            (mul_assoc _ _ _).symm
        _ = ((-1 : R) ^ (t.length * (t.length - 1) / 2) * e a) * wordProd e t.reverse := by
            rw [neg_one_pow_comm_left]
        _ = (-1 : R) ^ (t.length * (t.length - 1) / 2) * (e a * wordProd e t.reverse) :=
            mul_assoc _ _ _
        _ = (-1 : R) ^ (t.length * (t.length - 1) / 2) *
              ((-1 : R) ^ t.length * wordProd e t.reverse * e a) := by rw [hcomm]
        _ = ((-1 : R) ^ (t.length * (t.length - 1) / 2) * (-1 : R) ^ t.length) *
              (wordProd e t.reverse * e a) := by simp [mul_assoc]
        _ = (-1 : R) ^ (t.length * (t.length - 1) / 2 + t.length) *
              (wordProd e t.reverse * e a) := by rw [← pow_add]
        _ = (-1 : R) ^ (t.length + t.length * (t.length - 1) / 2) *
              (wordProd e t.reverse * e a) := by rw [Nat.add_comm]
        _ = (-1 : R) ^ ((t.length + 1) * t.length / 2) * (wordProd e t.reverse * e a) := by
            rw [hsum]
  calc wordProd e l * wordProd e l
      = wordProd e l * ((-1 : R) ^ (l.length * (l.length - 1) / 2) * wordProd e l.reverse) := by
        conv_rhs => rw [← hrev]
    _ = (wordProd e l * (-1 : R) ^ (l.length * (l.length - 1) / 2)) * wordProd e l.reverse :=
        (mul_assoc _ _ _).symm
    _ = ((-1 : R) ^ (l.length * (l.length - 1) / 2) * wordProd e l) * wordProd e l.reverse := by
        rw [neg_one_pow_comm_left]
    _ = (-1 : R) ^ (l.length * (l.length - 1) / 2) * (wordProd e l * wordProd e l.reverse) :=
        mul_assoc _ _ _
    _ = (-1 : R) ^ (l.length * (l.length - 1) / 2) := by
        rw [wordProd_mul_reverse e hsq l, mul_one]

/-! ## Section 6 (Thm 3.2): Law-Relativity of Aporia & Shifted `q`-Commutator -/

/-- Quantum integer polynomial `[n]_q = ∑_{j=0}^{n-1} q^j` in `ℤ[q]`. -/
def qInt (n : ℕ) : Polynomial ℤ :=
  ∑ j ∈ Finset.range n, Polynomial.X ^ j

/-- Frobenius dilation `φ_n(f)(q) = f(q^n)`. -/
def qFrob (n : ℕ) (f : Polynomial ℤ) : Polynomial ℤ :=
  f.comp (Polynomial.X ^ n)

/-- Multiplicative operator `T_n(f) = [n]_q f(q^n)`. -/
def qOpT (n : ℕ) (f : Polynomial ℤ) : Polynomial ℤ :=
  qInt n * qFrob n f

/-- Shifted operator `U_n(f) = q [n]_q f(q^n)`. -/
def qOpU (n : ℕ) (f : Polynomial ℤ) : Polynomial ℤ :=
  Polynomial.X * qInt n * qFrob n f

private lemma qInt_eval_one (n : ℕ) : (qInt n).eval 1 = n := by
  simp [qInt]

private lemma qInt_mul_X_sub_one (n : ℕ) :
    (Polynomial.X - 1) * qInt n = Polynomial.X ^ n - 1 := by
  rw [qInt, mul_comm, geom_sum_mul]

private lemma qFrob_mul (n : ℕ) (f g : Polynomial ℤ) :
    qFrob n (f * g) = qFrob n f * qFrob n g :=
  Polynomial.mul_comp f g (Polynomial.X ^ n)

private lemma qFrob_comp (m n : ℕ) (f : Polynomial ℤ) :
    qFrob m (qFrob n f) = qFrob (m * n) f := by
  simp only [qFrob, Polynomial.comp_assoc, Polynomial.X_pow_comp]
  rw [← pow_mul, mul_comm]

/-- Multiplicative `q`-integer identity `[mn]_q = [m]_q [n]_{q^m}`. -/
theorem qInt_mul (m n : ℕ) : qInt (m * n) = qInt m * qFrob m (qInt n) := by
  have hne : (Polynomial.X - 1 : Polynomial ℤ) ≠ 0 := by
    intro h
    have he := congrArg (fun p : Polynomial ℤ => p.eval 2) h
    norm_num at he
  apply mul_left_cancel₀ hne
  calc (Polynomial.X - 1) * qInt (m * n)
      = Polynomial.X ^ (m * n) - 1 := qInt_mul_X_sub_one (m * n)
    _ = (Polynomial.X ^ m) ^ n - 1 := by rw [pow_mul]
    _ = (Polynomial.X ^ m - 1) * ((qInt n).comp (Polynomial.X ^ m)) := by
        have hcomp := congrArg (fun p : Polynomial ℤ => p.comp (Polynomial.X ^ m))
          (qInt_mul_X_sub_one n)
        simpa [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.X_comp,
          Polynomial.one_comp, Polynomial.X_pow_comp] using hcomp.symm
    _ = ((Polynomial.X - 1) * qInt m) * qFrob m (qInt n) := by
        rw [qInt_mul_X_sub_one m]; rfl
    _ = (Polynomial.X - 1) * (qInt m * qFrob m (qInt n)) := by ring

/-- Semigroup law `T_m (T_n f) = T_{mn} f`. -/
theorem qOpT_comp (m n : ℕ) (f : Polynomial ℤ) :
    qOpT m (qOpT n f) = qOpT (m * n) f := by
  simp only [qOpT, qFrob_mul, qFrob_comp]
  rw [← mul_assoc, ← qInt_mul]

/-- Aporia `𝒜_n = T_n² - T_n` vanishes at `q = 1` with curvature `(T_n² f - T_n f)(1) = n(n - 1) f(1)`. -/
theorem qOpT_aporia_eval_one (n : ℕ) (f : Polynomial ℤ) :
    (qOpT n (qOpT n f) - qOpT n f).eval 1 = ((n : ℤ) * ((n : ℤ) - 1)) * f.eval 1 := by
  rw [qOpT_comp, Polynomial.eval_sub, qOpT, qOpT]
  simp only [Polynomial.eval_mul, qInt_eval_one, qFrob, Polynomial.eval_comp, Polynomial.eval_X_pow,
    one_pow]
  push_cast
  ring

/-- Shifted operators agree with `T_n` at `q = 1`: `(U_n f)(1) = (T_n f)(1)`. -/
theorem qOpU_eval_one (n : ℕ) (f : Polynomial ℤ) :
    (qOpU n f).eval 1 = (qOpT n f).eval 1 := by
  simp [qOpU, qOpT, Polynomial.eval_mul]

/-- Shifted commutator identity `[U_m, U_n] f = q (q^m - q^n) T_{mn} f`. -/
theorem qOpU_commutator (m n : ℕ) (f : Polynomial ℤ) :
    qOpU m (qOpU n f) - qOpU n (qOpU m f) =
      Polynomial.X * (Polynomial.X ^ m - Polynomial.X ^ n) * qOpT (m * n) f := by
  have hcomp : ∀ a b : ℕ,
      qOpU a (qOpU b f) = Polynomial.X ^ (a + 1) * qOpT (a * b) f := by
    intro a b
    simp only [qOpU, qOpT, qFrob_mul, qFrob_comp]
    have hx : qFrob a Polynomial.X = Polynomial.X ^ a := by
      simp [qFrob]
    rw [hx, qInt_mul a b]
    ring
  rw [hcomp m n, hcomp n m, mul_comm n m]
  ring

/-- Concrete witness at `(m, n, f, q) = (2, 3, 1, 2)`: `[U_2, U_3](1)|_{q=2} = -504`. -/
theorem qOpU_commutator_two_three_eval_two :
    (qOpU 2 (qOpU 3 1) - qOpU 3 (qOpU 2 1)).eval 2 = -504 := by
  rw [qOpU_commutator, qOpT]
  simp only [qFrob, Polynomial.one_comp, mul_one, qInt, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_X_pow]
  norm_num

/-! ## Section 7 (Thm 3.3): Cyclotomic Tangency Quantifier Inversion -/

/-- Canonical polynomial derivative as a `ℤ`-derivation on `ℤ[X]`. -/
def polyDeriv : Derivation ℤ (Polynomial ℤ) (Polynomial ℤ) where
  toLinearMap := Polynomial.derivative
  map_one_eq_zero' := Polynomial.derivative_one
  leibniz' a b := by
    simp only [Polynomial.derivative_mul, smul_eq_mul]
    ring

private lemma derivation_eq_derivative_mul_X
    (D : Derivation ℤ (Polynomial ℤ) (Polynomial ℤ)) (f : Polynomial ℤ) :
    D f = Polynomial.derivative f * D Polynomial.X := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, Polynomial.derivative_add, add_mul, hp, hq]
  | monomial n a =>
    induction n with
    | zero =>
      simp only [Polynomial.monomial_zero_left]
      have ha : Polynomial.C a = algebraMap ℤ (Polynomial ℤ) a := rfl
      rw [Polynomial.derivative_C, zero_mul, ha, D.map_algebraMap]
    | succ k ih =>
      have hsplit : Polynomial.monomial (k + 1) a = Polynomial.X * Polynomial.monomial k a := by
        rw [Polynomial.X_mul_monomial, add_comm]
      rw [hsplit, D.leibniz, Polynomial.derivative_mul, Polynomial.derivative_X, one_mul,
        smul_eq_mul, smul_eq_mul, ih]
      ring

/-- Finite-set existence: for every finite set of primes `S`, there exists a nonzero `ℤ`-derivation
`D_S` satisfying `Φ_{p²} ∣ D_S(Φ_{p²})` for all `p ∈ S`. -/
theorem cyclotomic_tangency_finite_exists (S : Finset Nat.Primes) :
    ∃ D : Derivation ℤ (Polynomial ℤ) (Polynomial ℤ),
      D ≠ 0 ∧ ∀ p ∈ S, Polynomial.cyclotomic (p.1 ^ 2) ℤ ∣ D (Polynomial.cyclotomic (p.1 ^ 2) ℤ) := by
  let g : Polynomial ℤ := ∏ p ∈ S, Polynomial.cyclotomic (p.1 ^ 2) ℤ
  refine ⟨g • polyDeriv, ?_, ?_⟩
  · intro h0
    have hX := congrArg (fun D : Derivation ℤ (Polynomial ℤ) (Polynomial ℤ) => D Polynomial.X) h0
    change g * polyDeriv Polynomial.X = 0 at hX
    have hderivX : polyDeriv Polynomial.X = 1 := Polynomial.derivative_X
    rw [hderivX, mul_one] at hX
    have hne : g ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p _ => Polynomial.cyclotomic_ne_zero (p.1 ^ 2) ℤ
    exact hne hX
  · intro p hp
    change Polynomial.cyclotomic (p.1 ^ 2) ℤ ∣ g * polyDeriv (Polynomial.cyclotomic (p.1 ^ 2) ℤ)
    have hdvd : Polynomial.cyclotomic (p.1 ^ 2) ℤ ∣ g :=
      Finset.dvd_prod_of_mem (fun q : Nat.Primes => Polynomial.cyclotomic (q.1 ^ 2) ℤ) hp
    exact dvd_mul_of_dvd_left hdvd _

/-- Universal quantifier collapse: any `ℤ`-derivation on `ℤ[X]` satisfying `Φ_{p²} ∣ D(Φ_{p²})`
for *all* primes `p` is identically zero. -/
theorem cyclotomic_tangency_all_primes_eq_zero
    (D : Derivation ℤ (Polynomial ℤ) (Polynomial ℤ))
    (hall : ∀ p : ℕ, p.Prime →
      Polynomial.cyclotomic (p ^ 2) ℤ ∣ D (Polynomial.cyclotomic (p ^ 2) ℤ)) :
    D = 0 := by
  have hDX : D Polynomial.X = 0 := by
    by_contra hne
    let m : ℕ := (D Polynomial.X).natDegree + 2
    obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes m
    have hp_pos : 0 < p := hp_prime.pos
    have hp2_pos : 0 < p ^ 2 := pow_pos hp_pos 2
    have : NeZero ((p ^ 2 : ℕ) : ℚ) := ⟨by exact_mod_cast hp2_pos.ne'⟩
    have hdvd_int := hall p hp_prime
    rw [derivation_eq_derivative_mul_X] at hdvd_int
    let iQ : Polynomial ℤ →+* Polynomial ℚ := Polynomial.mapRingHom (Int.castRingHom ℚ)
    have hdvd_rat : Polynomial.cyclotomic (p ^ 2) ℚ ∣
        Polynomial.derivative (Polynomial.cyclotomic (p ^ 2) ℚ) * iQ (D Polynomial.X) := by
      have hm := map_dvd iQ hdvd_int
      rw [map_mul] at hm
      have hc : iQ (Polynomial.cyclotomic (p ^ 2) ℤ) = Polynomial.cyclotomic (p ^ 2) ℚ :=
        Polynomial.map_cyclotomic (p ^ 2) (Int.castRingHom ℚ)
      have hd : iQ (Polynomial.derivative (Polynomial.cyclotomic (p ^ 2) ℤ)) =
          Polynomial.derivative (Polynomial.cyclotomic (p ^ 2) ℚ) := by
        dsimp [iQ]
        rw [← Polynomial.derivative_map, Polynomial.map_cyclotomic]
      rwa [hc, hd] at hm
    have hsep : (Polynomial.cyclotomic (p ^ 2) ℚ).Separable :=
      Polynomial.separable_cyclotomic (p ^ 2) ℚ
    have hcop : IsCoprime (Polynomial.cyclotomic (p ^ 2) ℚ)
        (Polynomial.derivative (Polynomial.cyclotomic (p ^ 2) ℚ)) := by
      rw [Polynomial.separable_def] at hsep
      exact hsep
    have hdvd_DX : Polynomial.cyclotomic (p ^ 2) ℚ ∣ iQ (D Polynomial.X) :=
      hcop.dvd_of_dvd_mul_left hdvd_rat
    have hiQ_ne : iQ (D Polynomial.X) ≠ 0 := by
      intro h0
      have hinj : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
      have hm0 : Polynomial.map (Int.castRingHom ℚ) (D Polynomial.X) = 0 := h0
      rw [← Polynomial.map_zero (Int.castRingHom ℚ)] at hm0
      exact hne (Polynomial.map_injective (Int.castRingHom ℚ) hinj hm0)
    have hdeg_le : (Polynomial.cyclotomic (p ^ 2) ℚ).natDegree ≤ (iQ (D Polynomial.X)).natDegree :=
      Polynomial.natDegree_le_of_dvd hdvd_DX hiQ_ne
    have hdeg_cyc : (Polynomial.cyclotomic (p ^ 2) ℚ).natDegree = p * (p - 1) := by
      rw [Polynomial.natDegree_cyclotomic, Nat.totient_prime_pow hp_prime (by norm_num : 0 < 2)]
      simp
    have hdeg_iQ : (iQ (D Polynomial.X)).natDegree ≤ (D Polynomial.X).natDegree :=
      Polynomial.natDegree_map_le
    have h_ge_p : m ≤ p := hp_ge
    have hp2 : 2 ≤ p := hp_prime.two_le
    have hge_p2 : p ≤ p * (p - 1) := Nat.le_mul_of_pos_right p (by omega)
    omega
  apply Derivation.ext
  intro f
  rw [derivation_eq_derivative_mul_X D f, hDX, mul_zero]
  rfl

/-! ## Section 8 (Thm 3.4): Fiberwise-Leibniz `q`-Wronskian No-Go -/

private lemma leibniz_at_one_one (d : Polynomial ℤ →+ ℤ)
    (hleib : ∀ f g : Polynomial ℤ, d (f * g) = f.eval 1 * d g + g.eval 1 * d f) :
    d 1 = 0 := by
  have h := hleib 1 1
  simp only [one_mul, Polynomial.eval_one] at h
  linarith

private lemma leibniz_at_one_X_pow (d : Polynomial ℤ →+ ℤ)
    (hleib : ∀ f g : Polynomial ℤ, d (f * g) = f.eval 1 * d g + g.eval 1 * d f) (k : ℕ) :
    d (Polynomial.X ^ k) = (k : ℤ) * d Polynomial.X := by
  induction k with
  | zero =>
    simp [leibniz_at_one_one d hleib]
  | succ m ih =>
    rw [pow_succ, hleib (Polynomial.X ^ m) Polynomial.X]
    simp only [Polynomial.eval_X_pow, one_pow, Polynomial.eval_X, one_mul, ih]
    push_cast
    ring

private lemma leibniz_at_one_qInt (d : Polynomial ℤ →+ ℤ)
    (hleib : ∀ f g : Polynomial ℤ, d (f * g) = f.eval 1 * d g + g.eval 1 * d f) (n : ℕ) :
    2 * d (qInt n) = (n : ℤ) * ((n : ℤ) - 1) * d Polynomial.X := by
  induction n with
  | zero => simp [qInt]
  | succ k ih =>
    have hq : qInt (k + 1) = qInt k + Polynomial.X ^ k := by
      rw [qInt, Finset.sum_range_succ]; rfl
    rw [hq, map_add, mul_add, ih, leibniz_at_one_X_pow d hleib k]
    push_cast
    ring

/-- Exact fiberwise-Leibniz Wronskian identity: `2 W = a b (a + b) d(q)`. -/
theorem fiberwise_leibniz_wronskian_identity (d : Polynomial ℤ →+ ℤ)
    (hleib : ∀ f g : Polynomial ℤ, d (f * g) = f.eval 1 * d g + g.eval 1 * d f)
    (a b : ℕ) :
    2 * ((qInt a).eval 1 * d (Polynomial.X ^ a * qInt b) -
        (Polynomial.X ^ a * qInt b).eval 1 * d (qInt a)) =
      (a : ℤ) * (b : ℤ) * ((a + b : ℕ) : ℤ) * d Polynomial.X := by
  have hB : d (Polynomial.X ^ a * qInt b) =
      d (qInt b) + (b : ℤ) * ((a : ℤ) * d Polynomial.X) := by
    rw [hleib, Polynomial.eval_X_pow, one_pow, one_mul, qInt_eval_one,
      leibniz_at_one_X_pow d hleib a]
  rw [qInt_eval_one, Polynomial.eval_mul, Polynomial.eval_X_pow, one_pow, one_mul,
    qInt_eval_one, hB]
  have ha := leibniz_at_one_qInt d hleib a
  have hb := leibniz_at_one_qInt d hleib b
  calc 2 * ((a : ℤ) * (d (qInt b) + (b : ℤ) * ((a : ℤ) * d Polynomial.X)) -
        (b : ℤ) * d (qInt a))
      = (a : ℤ) * (2 * d (qInt b)) - (b : ℤ) * (2 * d (qInt a)) +
          2 * (a : ℤ) * (b : ℤ) * (a : ℤ) * d Polynomial.X := by ring
    _ = (a : ℤ) * ((b : ℤ) * ((b : ℤ) - 1) * d Polynomial.X) -
          (b : ℤ) * ((a : ℤ) * ((a : ℤ) - 1) * d Polynomial.X) +
          2 * (a : ℤ) * (b : ℤ) * (a : ℤ) * d Polynomial.X := by rw [ha, hb]
    _ = (a : ℤ) * (b : ℤ) * ((a + b : ℕ) : ℤ) * d Polynomial.X := by push_cast; ring

/-- No-go theorem: for every `K > 0` and exponent `ε < 1`, there exist coprime `a, b > 0`
violating `|W| ≤ K a b (a + b)^ε` uniformly for every fiberwise-Leibniz functional with `W ≠ 0`. -/
theorem fiberwise_leibniz_wronskian_nogo {K ε : ℝ} (hε : ε < 1) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ Nat.Coprime a b ∧
      ∀ d : Polynomial ℤ →+ ℤ,
        (∀ f g : Polynomial ℤ, d (f * g) = f.eval 1 * d g + g.eval 1 * d f) →
        let W := (qInt a).eval 1 * d (Polynomial.X ^ a * qInt b) -
          (Polynomial.X ^ a * qInt b).eval 1 * d (qInt a)
        W ≠ 0 → (|W| : ℝ) > K * (a : ℝ) * (b : ℝ) * ((a + b : ℕ) : ℝ) ^ ε := by
  have hexp_pos : 0 < 1 - ε := sub_pos.mpr hε
  have hbase_gt : 1 < (2 : ℝ) ^ (1 - ε) := Real.one_lt_rpow (by norm_num) hexp_pos
  obtain ⟨m₀, hm₀⟩ := pow_unbounded_of_one_lt (max (2 * K) 2) hbase_gt
  have hm₀_pos : 0 < m₀ := by
    by_contra hm
    have hz : m₀ = 0 := Nat.eq_zero_of_not_pos hm
    rw [hz, pow_zero] at hm₀
    linarith [le_max_right (2 * K) 2]
  let a : ℕ := 1
  let b : ℕ := 2 ^ m₀ - 1
  have h2m_ge : 2 ≤ 2 ^ m₀ :=
    show 2 ^ 1 ≤ 2 ^ m₀ from Nat.pow_le_pow_right (by norm_num) hm₀_pos
  have hb_pos : 0 < b := by dsimp [b]; omega
  have hc_eq : a + b = 2 ^ m₀ := by dsimp [a, b]; omega
  refine ⟨a, b, Nat.one_pos, hb_pos, Nat.coprime_one_left b, ?_⟩
  intro d hleib W hWne
  have hid := fiberwise_leibniz_wronskian_identity d hleib a b
  change 2 * W = (a : ℤ) * (b : ℤ) * ((a + b : ℕ) : ℤ) * d Polynomial.X at hid
  have hdX_ne : d Polynomial.X ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hid
    exact hWne (mul_eq_zero.mp hid |>.resolve_left (by norm_num))
  have hdX_abs : (1 : ℤ) ≤ |d Polynomial.X| := Int.one_le_abs hdX_ne
  have hab_nonneg : (0 : ℤ) ≤ (a : ℤ) * (b : ℤ) * ((a + b : ℕ) : ℤ) := by positivity
  have hW_abs_int : (a : ℤ) * (b : ℤ) * ((a + b : ℕ) : ℤ) ≤ 2 * |W| := by
    have h1 : (2 : ℤ) * |W| = |(a : ℤ) * (b : ℤ) * ((a + b : ℕ) : ℤ) * d Polynomial.X| := by
      rw [← hid, abs_mul, show |(2 : ℤ)| = 2 by norm_num]
    rw [h1, abs_mul, abs_of_nonneg hab_nonneg]
    exact le_mul_of_one_le_right hab_nonneg hdX_abs
  have hW_abs_real : (a : ℝ) * (b : ℝ) * ((a + b : ℕ) : ℝ) ≤ 2 * (|W| : ℝ) := by
    exact_mod_cast hW_abs_int
  have hsplit : ((a + b : ℕ) : ℝ) = ((a + b : ℕ) : ℝ) ^ (1 - ε) * ((a + b : ℕ) : ℝ) ^ ε := by
    have hpos : (0 : ℝ) < ((a + b : ℕ) : ℝ) := by positivity
    rw [← Real.rpow_add hpos, sub_add_cancel, Real.rpow_one]
  have hc_pow : 2 * K < ((a + b : ℕ) : ℝ) ^ (1 - ε) := by
    rw [hc_eq]
    push_cast
    rw [← Real.rpow_natCast (2 : ℝ) m₀, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      mul_comm (m₀ : ℝ) (1 - ε), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_natCast]
    exact lt_of_le_of_lt (le_max_left (2 * K) 2) hm₀
  have h_prod_pos : 0 < (a : ℝ) * (b : ℝ) * ((a + b : ℕ) : ℝ) ^ ε := by positivity
  have hK_lt : 2 * K * ((a : ℝ) * (b : ℝ) * ((a + b : ℕ) : ℝ) ^ ε) <
      (a : ℝ) * (b : ℝ) * ((a + b : ℕ) : ℝ) := by
    calc 2 * K * ((a : ℝ) * (b : ℝ) * ((a + b : ℕ) : ℝ) ^ ε)
        < ((a + b : ℕ) : ℝ) ^ (1 - ε) * ((a : ℝ) * (b : ℝ) * ((a + b : ℕ) : ℝ) ^ ε) :=
          mul_lt_mul_of_pos_right hc_pow h_prod_pos
      _ = (a : ℝ) * (b : ℝ) * (((a + b : ℕ) : ℝ) ^ (1 - ε) * ((a + b : ℕ) : ℝ) ^ ε) := by ring
      _ = (a : ℝ) * (b : ℝ) * ((a + b : ℕ) : ℝ) := by rw [← hsplit]
  linarith

/-! ## Section 9 (Prop 4.2): Acyclic Causal Poset `(𝒫, ≺)` -/

/-- The 14-node causal poset `𝒫` from the Epistemic Compilation architecture. -/
inductive CausalNode
  | alpha0
  | alpha1 | alpha2
  | beta1 | beta2 | beta3 | beta4
  | gamma1 | gamma2 | gamma3
  | delta1 | delta2 | delta3
  | omega
  deriving DecidableEq

/-- Monotone level function `ℓ : 𝒫 → {0, …, 5}`. -/
def causalLevel : CausalNode → ℕ
  | .alpha0 => 0
  | .alpha1 | .alpha2 => 1
  | .beta1 | .beta2 | .beta3 | .beta4 => 2
  | .gamma1 | .gamma2 | .gamma3 => 3
  | .delta1 | .delta2 | .delta3 => 4
  | .omega => 5

/-- Covering relation `≺₁` generating `(𝒫, ≺)`. -/
inductive CausalCover : CausalNode → CausalNode → Prop
  | a0_a1 : CausalCover .alpha0 .alpha1
  | a0_a2 : CausalCover .alpha0 .alpha2
  | a1_b1 : CausalCover .alpha1 .beta1
  | a1_b2 : CausalCover .alpha1 .beta2
  | a1_b3 : CausalCover .alpha1 .beta3
  | a2_b2 : CausalCover .alpha2 .beta2
  | a2_b3 : CausalCover .alpha2 .beta3
  | a2_b4 : CausalCover .alpha2 .beta4
  | b1_g1 : CausalCover .beta1 .gamma1
  | b1_g3 : CausalCover .beta1 .gamma3
  | b2_g1 : CausalCover .beta2 .gamma1
  | b2_g2 : CausalCover .beta2 .gamma2
  | b3_g2 : CausalCover .beta3 .gamma2
  | b3_g3 : CausalCover .beta3 .gamma3
  | b4_g2 : CausalCover .beta4 .gamma2
  | b4_d3 : CausalCover .beta4 .delta3
  | g1_d1 : CausalCover .gamma1 .delta1
  | g2_d1 : CausalCover .gamma2 .delta1
  | g2_d2 : CausalCover .gamma2 .delta2
  | g3_d2 : CausalCover .gamma3 .delta2
  | g3_d3 : CausalCover .gamma3 .delta3
  | d1_om : CausalCover .delta1 .omega
  | d2_om : CausalCover .delta2 .omega
  | d3_om : CausalCover .delta3 .omega

/-- Strict causal order `≺ := TransGen CausalCover`. -/
def CausalLt : CausalNode → CausalNode → Prop :=
  Relation.TransGen CausalCover

private lemma causalLevel_lt_of_cover {u v : CausalNode} (h : CausalCover u v) :
    causalLevel u < causalLevel v := by
  cases h <;> decide

/-- Level strict monotonicity along `≺`. -/
theorem causalLevel_lt_of_lt {u v : CausalNode} (h : CausalLt u v) :
    causalLevel u < causalLevel v := by
  induction h with
  | single hc => exact causalLevel_lt_of_cover hc
  | tail _ hc ih => exact lt_trans ih (causalLevel_lt_of_cover hc)

/-- Strict acyclicity (irreflexivity) of `(𝒫, ≺)`. -/
theorem causalLt_irrefl (u : CausalNode) : ¬ CausalLt u u := fun h =>
  Nat.lt_irrefl (causalLevel u) (causalLevel_lt_of_lt h)

/-- Asymmetry of `(𝒫, ≺)`. -/
theorem causalLt_asymm {u v : CausalNode} (huv : CausalLt u v) (hvu : CausalLt v u) : False :=
  Nat.lt_asymm (causalLevel_lt_of_lt huv) (causalLevel_lt_of_lt hvu)

/-- Transitivity of `(𝒫, ≺)`. -/
theorem causalLt_trans {u v w : CausalNode} (huv : CausalLt u v) (hvw : CausalLt v w) :
    CausalLt u w :=
  Relation.TransGen.trans huv hvw

end InfoGeometry.Canonical.ObservableTransportObstructionBridge
