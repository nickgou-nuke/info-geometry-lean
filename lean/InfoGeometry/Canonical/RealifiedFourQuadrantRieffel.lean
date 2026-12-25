/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
module

public import Mathlib.Algebra.Star.Basic
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Real.Star
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Realified Four-Quadrant Algebra, Rieffel–van Daele Pairs, and Longo–Kato Real Commutant

Formalizes the realified `ℤ/2 × ℤ/2` four-quadrant decomposition on a unital `*`-ring `E`
modeling `End_ℝ(H)` with complex structure `I` (`I^2 = -1`, `I⋆ = -I`):

1. **Four-quadrant parities & `ε`-twisted multiplication (`BareRing`, `BareStarRing`):**
   `IsAlpha s X` (`star X = s • X`), `IsBeta I t X` (`-(I * X * I) = t • X`), and
   characteristic-free `IsPeirceOdd P X` (`P * X + X * P = X`, forcing `P * X * P = 0` even
   in characteristic `2`), together with `twisted_quadrant_mul`, `kramers_quaternionic`,
   `witt_peirce_kramers_inhabitation`, and `superoperator_kaehler_preserves`.
2. **Rieffel–van Daele real-projection pair (`rieffel_vanDaele_pair`, `rieffel_circle_sq`):**
   For `P^2 = P = P⋆` and `Q = -(I * P * I)`, proves `Q^2 = Q = Q⋆`, quadrant parities of
   `A = P + Q - 1` and `B = P - Q`, `B = 0 ↔ I * P = P * I`, `A^2 + B^2 = 1`,
   `A * B + B * A = 0`, modular commutation `(I * A) * B = B * (I * A)`, separating–cyclic
   factorization `B^2 = (1 - A) * (1 + A)`, and central-scalar circle scaling
   `(c • A + s • B)^2 = (c * c) • A^2 + (s * s) • B^2` over `[CommRing R] [Algebra R E]`.
3. **Longo–Rieffel real-commutant & GNS vacuum kernel (`LongoKatoRealCommutant`):**
   Over bare `[Ring E]`, proves `longo_commute_complex_iff`
   (`I * (P * Υinv * Q) = (P * Υinv * Q) * I ↔ I * P = P * I`) and
   `katoUpsilon_annihilates_vacuum` over `[AddCommMonoid M] [Module E M]`.
4. **Concrete `Matrix (Fin 4) (Fin 4) ℝ` Kramers witness (`ConcreteMatrixWitness`):**
   Exhibits explicit `4 × 4` real matrices `I₄, S₀, G₀, J₀` satisfying all hypotheses of
   `witt_peirce_kramers_inhabitation`, proving non-vacuity (`j * j = -1`).
-/

namespace InfoGeometry.Canonical.RealifiedFourQuadrantRieffel

section BareRing

variable {E : Type*} [Ring E]

/-- Characteristic-free Peirce-odd tangent predicate (`P * X + X * P = X`). -/
def IsPeirceOdd (P X : E) : Prop := P * X + X * P = X

/-- `IsPeirceOdd` forces `P * X * P = 0` in every ring, including characteristic `2`. -/
theorem peirceOdd_diag_zero {P X : E} (hP : P * P = P) (hX : IsPeirceOdd P X) :
    P * X * P = 0 := by
  have h1 : P * (P * X + X * P) = P * X := by rw [hX]
  have h2 : P * X + P * X * P = P * X := by
    calc
      P * X + P * X * P = (P * P) * X + P * X * P := by rw [hP]
      _ = P * (P * X + X * P) := by noncomm_ring
      _ = P * X := h1
  exact add_left_cancel (h2.trans (add_zero (P * X)).symm)

/-- Any `IsPeirceOdd` element anticommutes with `P + P - 1`. -/
theorem peirceOdd_anticomm_cartan {P X : E} (hX : IsPeirceOdd P X) :
    (P + P - 1) * X = -(X * (P + P - 1)) := by
  have hPX : P * X + X * P = X := hX
  calc
    (P + P - 1) * X = P * X + P * X - X := by noncomm_ring
    _ = P * X + P * X - (P * X + X * P) := by nth_rw 3 [← hPX]
    _ = -(X * P + X * P - (P * X + X * P)) := by abel
    _ = -(X * P + X * P - X) := by rw [hPX]
    _ = -(X * (P + P - 1)) := by noncomm_ring

end BareRing

section BareStarRing

variable {E : Type*} [Ring E] [StarRing E]

/-- Adjoint parity `α(X) : star X = s • X` (`s ∈ {±1}` encoded in `ℤ`). -/
def IsAlpha (s : ℤ) (X : E) : Prop := star X = s • X

/-- Complex-structure parity `β_I(X) : -(I * X * I) = t • X` (`t ∈ {±1}` encoded in `ℤ`). -/
def IsBeta (I : E) (t : ℤ) (X : E) : Prop := -(I * X * I) = t • X

/-- `ε`-Twisted four-quadrant product law: `star` reversal introduces `ε` when `Y * X = ε • (X * Y)`. -/
theorem twisted_quadrant_mul {I X Y : E} (hI_sq : I * I = -1)
    {s₁ t₁ s₂ t₂ ε : ℤ}
    (hα₁ : IsAlpha s₁ X) (hβ₁ : IsBeta I t₁ X)
    (hα₂ : IsAlpha s₂ Y) (hβ₂ : IsBeta I t₂ Y)
    (hswap : Y * X = ε • (X * Y)) :
    IsAlpha (s₂ * s₁ * ε) (X * Y) ∧ IsBeta I (t₁ * t₂) (X * Y) := by
  constructor
  · unfold IsAlpha at *
    calc
      star (X * Y) = star Y * star X := star_mul X Y
      _ = (s₂ • Y) * (s₁ • X) := by rw [hα₂, hα₁]
      _ = (s₂ * s₁) • (Y * X) := by rw [smul_mul_assoc, mul_smul_comm, smul_smul]
      _ = (s₂ * s₁ * ε) • (X * Y) := by rw [hswap, smul_smul]
  · unfold IsBeta at *
    have hmid : (-(I * X * I)) * (-(I * Y * I)) = -(I * (X * Y) * I) := by
      calc
        (-(I * X * I)) * (-(I * Y * I)) = I * X * (I * I) * Y * I := by noncomm_ring
        _ = I * X * (-1) * Y * I := by rw [hI_sq]
        _ = -(I * (X * Y) * I) := by noncomm_ring
    calc
      -(I * (X * Y) * I) = (-(I * X * I)) * (-(I * Y * I)) := hmid.symm
      _ = (t₁ • X) * (t₂ • Y) := by rw [hβ₁, hβ₂]
      _ = (t₁ * t₂) • (X * Y) := by rw [smul_mul_assoc, mul_smul_comm, smul_smul]

/-- Kramers quaternionic `(-, -)` theorem: `j = S * J` satisfies `j^2 = -1`. -/
theorem kramers_quaternionic {I S J : E} (hI_sq : I * I = -1)
    (hS_sq : S * S = 1) (hJ_sq : J * J = 1)
    (hSα : IsAlpha 1 S) (hSβ : IsBeta I 1 S)
    (hJα : IsAlpha 1 J) (hJβ : IsBeta I (-1) J)
    (hanti : J * S = (-1 : ℤ) • (S * J)) :
    IsAlpha (-1) (S * J) ∧ IsBeta I (-1) (S * J) ∧ (S * J) * (S * J) = -1 := by
  obtain ⟨hα, hβ⟩ := twisted_quadrant_mul hI_sq hSα hSβ hJα hJβ hanti
  have hα' : IsAlpha (-1) (S * J) := by
    unfold IsAlpha at hα ⊢
    simpa only [mul_one, one_mul] using hα
  have hβ' : IsBeta I (-1) (S * J) := by
    unfold IsBeta at hβ ⊢
    simpa only [one_mul] using hβ
  refine ⟨hα', hβ', ?_⟩
  have hJS : J * S = -(S * J) := by
    calc
      J * S = (-1 : ℤ) • (S * J) := hanti
      _ = -(S * J) := neg_one_zsmul (S * J)
  calc
    (S * J) * (S * J) = S * (J * S) * J := by noncomm_ring
    _ = S * (-(S * J)) * J := by rw [hJS]
    _ = -((S * S) * (J * J)) := by noncomm_ring
    _ = -(1 * 1) := by rw [hS_sq, hJ_sq]
    _ = -1 := by noncomm_ring

/-- Constructive Witt–Peirce inhabitation of Kramers `(-, -)` via `j = S₀ * (G₀ * J₀)`. -/
theorem witt_peirce_kramers_inhabitation {I S₀ G₀ J₀ : E} (hI_sq : I * I = -1)
    (hS₀_sq : S₀ * S₀ = 1) (hG₀_sq : G₀ * G₀ = 1) (hJ₀_sq : J₀ * J₀ = 1)
    (hS₀α : IsAlpha 1 S₀) (hS₀β : IsBeta I 1 S₀)
    (hG₀α : IsAlpha 1 G₀) (hG₀β : IsBeta I 1 G₀)
    (hJ₀α : IsAlpha 1 J₀) (hJ₀β : IsBeta I (-1) J₀)
    (hSG : G₀ * S₀ = (-1 : ℤ) • (S₀ * G₀))
    (hJS : J₀ * S₀ = S₀ * J₀) (hJG : J₀ * G₀ = G₀ * J₀) :
    let j := S₀ * (G₀ * J₀)
    IsAlpha (-1) j ∧ IsBeta I (-1) j ∧ j * j = -1 := by
  intro j
  have hJG_one : J₀ * G₀ = (1 : ℤ) • (G₀ * J₀) := by
    rw [one_zsmul]
    exact hJG
  obtain ⟨hJα, hJβ⟩ := twisted_quadrant_mul hI_sq hG₀α hG₀β hJ₀α hJ₀β hJG_one
  have hJα' : IsAlpha 1 (G₀ * J₀) := by
    unfold IsAlpha at hJα ⊢
    simpa only [mul_one] using hJα
  have hJβ' : IsBeta I (-1) (G₀ * J₀) := by
    unfold IsBeta at hJβ ⊢
    simpa only [one_mul] using hJβ
  have hJ_sq : (G₀ * J₀) * (G₀ * J₀) = 1 := by
    calc
      (G₀ * J₀) * (G₀ * J₀) = G₀ * (J₀ * G₀) * J₀ := by noncomm_ring
      _ = G₀ * (G₀ * J₀) * J₀ := by rw [hJG]
      _ = (G₀ * G₀) * (J₀ * J₀) := by noncomm_ring
      _ = 1 * 1 := by rw [hG₀_sq, hJ₀_sq]
      _ = 1 := one_mul 1
  have hanti : (G₀ * J₀) * S₀ = (-1 : ℤ) • (S₀ * (G₀ * J₀)) := by
    have hGS : G₀ * S₀ = -(S₀ * G₀) := by
      calc
        G₀ * S₀ = (-1 : ℤ) • (S₀ * G₀) := hSG
        _ = -(S₀ * G₀) := neg_one_zsmul (S₀ * G₀)
    rw [neg_one_zsmul]
    calc
      (G₀ * J₀) * S₀ = G₀ * (J₀ * S₀) := by noncomm_ring
      _ = G₀ * (S₀ * J₀) := by rw [hJS]
      _ = (G₀ * S₀) * J₀ := by noncomm_ring
      _ = (-(S₀ * G₀)) * J₀ := by rw [hGS]
      _ = -(S₀ * (G₀ * J₀)) := by noncomm_ring
  exact kramers_quaternionic hI_sq hS₀_sq hJ_sq hS₀α hS₀β hJα' hJβ' hanti

/-- Characteristic-free superoperator Kähler preservation on `T_P^sa ⊂ (+, +)`. -/
theorem superoperator_kaehler_preserves {I P X : E}
    (hI_sq : I * I = -1) (hI_star : star I = -I)
    (hP_sq : P * P = P) (hP_star : star P = P) (hIP : I * P = P * I)
    (hX_star : star X = X) (hIX : I * X = X * I) (hX_odd : IsPeirceOdd P X) :
    let S := P + P - 1
    let Y := (I * S) * X
    IsAlpha (-1) (I * S) ∧ IsBeta I 1 (I * S) ∧
    star Y = Y ∧ I * Y = Y * I ∧ IsPeirceOdd P Y ∧ (I * S) * Y = -X := by
  intro S Y
  have hSX : S * X = P * X - X * P := by
    dsimp [S]
    calc
      (P + P - 1) * X = P * X + P * X - X := by noncomm_ring
      _ = P * X + P * X - (P * X + X * P) := by nth_rw 3 [← hX_odd]
      _ = P * X - X * P := by abel
  have hXS : X * S = -(S * X) := by
    dsimp [S]
    rw [hSX]
    calc
      X * (P + P - 1) = X * P + X * P - X := by noncomm_ring
      _ = X * P + X * P - (P * X + X * P) := by nth_rw 3 [← hX_odd]
      _ = -(P * X - X * P) := by abel
  have hS_star : star S = S := by
    dsimp [S]
    rw [star_sub, star_add, hP_star, star_one]
  have hIS : I * S = S * I := by
    dsimp [S]
    calc
      I * (P + P - 1) = I * P + I * P - I := by noncomm_ring
      _ = P * I + P * I - I := by rw [hIP]
      _ = (P + P - 1) * I := by noncomm_ring
  have hS_sq : S * S = 1 := by
    dsimp [S]
    calc
      (P + P - 1) * (P + P - 1)
          = (P * P - P) + (P * P - P) + (P * P - P) + (P * P - P) + 1 := by noncomm_ring
      _ = 1 := by
        rw [hP_sq, sub_self]
        abel
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold IsAlpha
    rw [neg_one_zsmul, star_mul, hS_star, hI_star]
    calc
      S * (-I) = -(S * I) := by noncomm_ring
      _ = -(I * S) := by rw [← hIS]
  · unfold IsBeta
    rw [one_zsmul]
    calc
      -(I * (I * S) * I) = -((I * I) * (S * I)) := by noncomm_ring
      _ = -((-1) * (I * S)) := by rw [hI_sq, ← hIS]
      _ = I * S := by noncomm_ring
  · dsimp [Y]
    calc
      star ((I * S) * X) = star X * (star S * star I) := by rw [star_mul, star_mul]
      _ = X * (S * (-I)) := by rw [hX_star, hS_star, hI_star]
      _ = (X * S) * (-I) := by noncomm_ring
      _ = (-(S * X)) * (-I) := by rw [hXS]
      _ = S * (X * I) := by noncomm_ring
      _ = S * (I * X) := by rw [← hIX]
      _ = (S * I) * X := by noncomm_ring
      _ = (I * S) * X := by rw [← hIS]
  · dsimp [Y]
    calc
      I * ((I * S) * X) = I * ((S * I) * X) := by rw [hIS]
      _ = (I * S) * (I * X) := by noncomm_ring
      _ = (I * S) * (X * I) := by rw [hIX]
      _ = ((I * S) * X) * I := by noncomm_ring
  · unfold IsPeirceOdd
    dsimp [Y]
    have hPSX : P * (S * X) + (S * X) * P = S * X := by
      rw [hSX]
      calc
        P * (P * X - X * P) + (P * X - X * P) * P
            = (P * P) * X - P * X * P + P * X * P - X * (P * P) := by noncomm_ring
        _ = P * X - X * P := by
          rw [hP_sq]
          abel
    have hP1 : P * ((I * S) * X) = I * (P * (S * X)) := by
      calc
        P * ((I * S) * X) = (P * I) * (S * X) := by noncomm_ring
        _ = (I * P) * (S * X) := by rw [← hIP]
        _ = I * (P * (S * X)) := by noncomm_ring
    calc
      P * ((I * S) * X) + ((I * S) * X) * P
          = I * (P * (S * X)) + ((I * S) * X) * P := by rw [hP1]
      _ = I * (P * (S * X) + (S * X) * P) := by noncomm_ring
      _ = I * (S * X) := by rw [hPSX]
      _ = (I * S) * X := by noncomm_ring
  · dsimp [Y]
    calc
      (I * S) * ((I * S) * X) = (I * (S * I) * S) * X := by noncomm_ring
      _ = (I * (I * S) * S) * X := by rw [← hIS]
      _ = ((I * I) * (S * S)) * X := by noncomm_ring
      _ = ((-1) * 1) * X := by rw [hI_sq, hS_sq]
      _ = -X := by noncomm_ring

/-- Rieffel–van Daele real-projection pair (`Q = -I * P * I`, `A = P + Q - 1`, `B = P - Q`). -/
theorem rieffel_vanDaele_pair {I P : E}
    (hI_sq : I * I = -1) (hI_star : star I = -I)
    (hP_sq : P * P = P) (hP_star : star P = P) :
    let Q := -(I * P * I)
    let A := P + Q - 1
    let B := P - Q
    Q * Q = Q ∧ star Q = Q ∧ -(I * Q * I) = P ∧
    IsAlpha 1 A ∧ IsBeta I 1 A ∧
    IsAlpha 1 B ∧ IsBeta I (-1) B ∧
    (B = 0 ↔ I * P = P * I) ∧
    A * A + B * B = 1 ∧ A * B + B * A = 0 ∧
    (I * A) * B = B * (I * A) ∧
    B * B = (1 - A) * (1 + A) := by
  intro Q A B
  have hQ_sq : Q * Q = Q := by
    dsimp [Q]
    calc
      (-(I * P * I)) * (-(I * P * I)) = I * P * (I * I) * P * I := by noncomm_ring
      _ = I * P * (-1) * P * I := by rw [hI_sq]
      _ = -(I * (P * P) * I) := by noncomm_ring
      _ = -(I * P * I) := by rw [hP_sq]
  have hQ_star : star Q = Q := by
    dsimp [Q]
    calc
      star (-(I * P * I)) = -((star I * star P) * star I) := by
        rw [star_neg, star_mul, star_mul]
        noncomm_ring
      _ = -(((-I) * P) * (-I)) := by rw [hI_star, hP_star]
      _ = -(I * P * I) := by noncomm_ring
  have hIQI : -(I * Q * I) = P := by
    dsimp [Q]
    calc
      -(I * (-(I * P * I)) * I) = (I * I) * P * (I * I) := by noncomm_ring
      _ = (-1) * P * (-1) := by rw [hI_sq]
      _ = P := by noncomm_ring
  have hAβ : -(I * A * I) = A := by
    dsimp [A]
    calc
      -(I * (P + Q - 1) * I) = (-(I * P * I)) + (-(I * Q * I)) + (I * I) := by noncomm_ring
      _ = Q + P + (-1) := by rw [hIQI, hI_sq]
      _ = P + Q - 1 := by abel
  have hBβ : -(I * B * I) = -B := by
    dsimp [B]
    calc
      -(I * (P - Q) * I) = (-(I * P * I)) - (-(I * Q * I)) := by noncomm_ring
      _ = Q - P := by rw [hIQI]
      _ = -(P - Q) := by abel
  have hPyth : A * A + B * B = 1 := by
    dsimp [A, B]
    calc
      (P + Q - 1) * (P + Q - 1) + (P - Q) * (P - Q)
          = (P * P - P) + (P * P - P) + (Q * Q - Q) + (Q * Q - Q) + 1 := by noncomm_ring
      _ = 1 := by rw [hP_sq, hQ_sq, sub_self, sub_self]; abel
  have hAnti : A * B + B * A = 0 := by
    dsimp [A, B]
    calc
      (P + Q - 1) * (P - Q) + (P - Q) * (P + Q - 1)
          = (P * P - P) + (P * P - P) - (Q * Q - Q) - (Q * Q - Q) := by noncomm_ring
      _ = 0 := by rw [hP_sq, hQ_sq, sub_self, sub_self]; abel
  have hIB : B * I = -(I * B) := by
    calc
      B * I = (-(-(I * B * I))) * I := by rw [hBβ, neg_neg]
      _ = I * B * (I * I) := by noncomm_ring
      _ = I * B * (-1) := by rw [hI_sq]
      _ = -(I * B) := by noncomm_ring
  refine ⟨hQ_sq, hQ_star, hIQI, ?_, ?_, ?_, ?_, ?_, hPyth, hAnti, ?_, ?_⟩
  · unfold IsAlpha
    dsimp [A]
    rw [one_zsmul, star_sub, star_add, hP_star, hQ_star, star_one]
  · unfold IsBeta
    rw [one_zsmul]
    exact hAβ
  · unfold IsAlpha
    dsimp [B]
    rw [one_zsmul, star_sub, hP_star, hQ_star]
  · unfold IsBeta
    rw [neg_one_zsmul]
    exact hBβ
  · constructor
    · intro hB0
      dsimp [B] at hB0
      have hPQ : P = Q := by
        calc
          P = (P - Q) + Q := by abel
          _ = 0 + Q := by rw [hB0]
          _ = Q := zero_add Q
      calc
        I * P = -(I * P * (-1)) := by noncomm_ring
        _ = -(I * P * (I * I)) := by rw [hI_sq]
        _ = (-(I * P * I)) * I := by noncomm_ring
        _ = Q * I := rfl
        _ = P * I := by rw [← hPQ]
    · intro hIP
      have hQP : Q = P := by
        dsimp [Q]
        calc
          -(I * P * I) = -((I * P) * I) := by noncomm_ring
          _ = -((P * I) * I) := by rw [hIP]
          _ = -(P * (I * I)) := by noncomm_ring
          _ = -(P * (-1)) := by rw [hI_sq]
          _ = P := by noncomm_ring
      dsimp [B]
      rw [hQP, sub_self]
  · have hdiff : (I * A) * B - B * (I * A) = 0 := by
      calc
        (I * A) * B - B * (I * A) = I * (A * B) - (B * I) * A := by noncomm_ring
        _ = I * (A * B) - (-(I * B)) * A := by rw [hIB]
        _ = I * (A * B + B * A) := by noncomm_ring
        _ = I * 0 := by rw [hAnti]
        _ = 0 := mul_zero I
    calc
      (I * A) * B = ((I * A) * B - B * (I * A)) + B * (I * A) := by noncomm_ring
      _ = 0 + B * (I * A) := by rw [hdiff]
      _ = B * (I * A) := zero_add _
  · calc
      B * B = (A * A + B * B) - A * A := by noncomm_ring
      _ = 1 - A * A := by rw [hPyth]
      _ = (1 - A) * (1 + A) := by noncomm_ring

end BareStarRing

section CentralCircleScaling

variable {R E : Type*} [CommRing R] [Ring E] [Algebra R E]

/-- Central-scalar elliptic-contraction circle identity `(c • A + s • B)^2 = c^2 • A^2 + s^2 • B^2`. -/
theorem rieffel_circle_sq {A B : E} (hAnti : A * B + B * A = 0) (c s : R) :
    (c • A + s • B) * (c • A + s • B) = (c * c) • (A * A) + (s * s) • (B * B) := by
  calc
    (c • A + s • B) * (c • A + s • B)
        = (c * c) • (A * A) + (c * s) • (A * B + B * A) + (s * s) • (B * B) := by
          simp only [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
            smul_smul, mul_comm s c, smul_add, add_assoc]
          abel
    _ = (c * c) • (A * A) + (s * s) • (B * B) := by rw [hAnti, smul_zero, add_zero]

end CentralCircleScaling

section LongoKatoRealCommutant

/-- Kato's transition operator `Υ = P * Q + (1 - Q) * (1 - P)` in any ring. -/
def katoUpsilon {E : Type*} [Ring E] (P Q : E) : E := P * Q + (1 - Q) * (1 - P)

/-- Halmos's symmetric operator `A_H = P + Q - 1` in any ring. -/
def halmosA {E : Type*} [Ring E] (P Q : E) : E := P + Q - 1

section BareRingLongo

variable {E : Type*} [Ring E]

lemma katoUpsilon_eq_halmosA_sq {P Q : E} (hP : P * P = P) (hQ : Q * Q = Q) :
    katoUpsilon P Q = halmosA P Q * halmosA P Q := by
  unfold katoUpsilon halmosA
  calc
    P * Q + (1 - Q) * (1 - P) = 1 - P - Q + P * Q + Q * P := by noncomm_ring
    _ = (P * P - P) + (Q * Q - Q) + 1 - P - Q + P * Q + Q * P := by rw [hP, hQ, sub_self]; abel
    _ = (P + Q - 1) * (P + Q - 1) := by noncomm_ring

lemma comm_P_katoUpsilon {P Q : E} (hP : P * P = P) :
    P * katoUpsilon P Q = katoUpsilon P Q * P := by
  unfold katoUpsilon
  have hL : P * (P * Q + (1 - Q) * (1 - P)) = P * Q * P := by
    calc
      P * (P * Q + (1 - Q) * (1 - P))
          = (P * P) * Q + (P - P * P) - P * Q + P * Q * P := by noncomm_ring
      _ = P * Q * P := by rw [hP, sub_self]; noncomm_ring
  have hR : (P * Q + (1 - Q) * (1 - P)) * P = P * Q * P := by
    calc
      (P * Q + (1 - Q) * (1 - P)) * P
          = P * Q * P + (1 - Q) * (P - P * P) := by noncomm_ring
      _ = P * Q * P := by rw [hP, sub_self]; noncomm_ring
  exact hL.trans hR.symm

lemma comm_inv_of_comm {X Y Yinv : E} (hcomm : X * Y = Y * X)
    (hL : Yinv * Y = 1) (hR : Y * Yinv = 1) : X * Yinv = Yinv * X := by
  calc
    X * Yinv = (Yinv * Y) * X * Yinv := by rw [hL, one_mul]
    _ = Yinv * (Y * X) * Yinv := by noncomm_ring
    _ = Yinv * (X * Y) * Yinv := by rw [← hcomm]
    _ = Yinv * X * (Y * Yinv) := by noncomm_ring
    _ = Yinv * X := by rw [hR, mul_one]

/-- Complex-linearity of Longo's modular cutting projection `Π_L = P * Υinv * Q` collapses
the Tomita–Takesaki cut (`I * P = P * I`), proved over bare `[Ring E]`. -/
theorem longo_commute_complex_iff {I P Υinv : E}
    (hI_sq : I * I = -1) (hP : P * P = P)
    (hL : Υinv * katoUpsilon P (-(I * P * I)) = 1)
    (hR : katoUpsilon P (-(I * P * I)) * Υinv = 1) :
    let Q := -(I * P * I)
    I * (P * Υinv * Q) = (P * Υinv * Q) * I ↔ I * P = P * I := by
  intro Q
  have hQ_sq : Q * Q = Q := by
    dsimp [Q]
    calc
      (-(I * P * I)) * (-(I * P * I)) = I * P * (I * I) * P * I := by noncomm_ring
      _ = I * P * (-1) * P * I := by rw [hI_sq]
      _ = -(I * (P * P) * I) := by noncomm_ring
      _ = -(I * P * I) := by rw [hP]
  have hIQ : I * Q = P * I := by
    dsimp [Q]
    calc
      I * (-(I * P * I)) = -((I * I) * P * I) := by noncomm_ring
      _ = -((-1) * P * I) := by rw [hI_sq]
      _ = P * I := by noncomm_ring
  have hPiQ : (P * Υinv * Q) * Q = P * Υinv * Q := by
    calc
      (P * Υinv * Q) * Q = P * Υinv * (Q * Q) := by noncomm_ring
      _ = P * Υinv * Q := by rw [hQ_sq]
  have hP_Υinv : P * Υinv = Υinv * P :=
    comm_inv_of_comm (comm_P_katoUpsilon hP) hL hR
  have hΥP : katoUpsilon P Q * P = P * Q * P := by
    unfold katoUpsilon
    calc
      (P * Q + (1 - Q) * (1 - P)) * P
          = P * Q * P + (1 - Q) * (P - P * P) := by noncomm_ring
      _ = P * Q * P := by rw [hP, sub_self]; noncomm_ring
  have hPiP : (P * Υinv * Q) * P = P := by
    calc
      (P * Υinv * Q) * P = (Υinv * P) * Q * P := by rw [← hP_Υinv]
      _ = Υinv * (P * Q * P) := by noncomm_ring
      _ = Υinv * (katoUpsilon P Q * P) := by rw [← hΥP]
      _ = (Υinv * katoUpsilon P Q) * P := by noncomm_ring
      _ = 1 * P := by rw [hL]
      _ = P := one_mul P
  constructor
  · intro hcomm
    have hPiI : (P * Υinv * Q) * I = P * I := by
      calc
        (P * Υinv * Q) * I = I * (P * Υinv * Q) := hcomm.symm
        _ = I * ((P * Υinv * Q) * Q) := by rw [hPiQ]
        _ = (I * (P * Υinv * Q)) * Q := by noncomm_ring
        _ = ((P * Υinv * Q) * I) * Q := by rw [hcomm]
        _ = (P * Υinv * Q) * (I * Q) := by noncomm_ring
        _ = (P * Υinv * Q) * (P * I) := by rw [hIQ]
        _ = ((P * Υinv * Q) * P) * I := by noncomm_ring
        _ = P * I := by rw [hPiP]
    have hPieqP : P * Υinv * Q = P := by
      calc
        P * Υinv * Q = -((P * Υinv * Q) * (-1)) := by noncomm_ring
        _ = -((P * Υinv * Q) * (I * I)) := by rw [hI_sq]
        _ = -(((P * Υinv * Q) * I) * I) := by noncomm_ring
        _ = -((P * I) * I) := by rw [hPiI]
        _ = -(P * (I * I)) := by noncomm_ring
        _ = -(P * (-1)) := by rw [hI_sq]
        _ = P := by noncomm_ring
    calc
      I * P = I * (P * Υinv * Q) := by rw [hPieqP]
      _ = (P * Υinv * Q) * I := hcomm
      _ = P * I := by rw [hPieqP]
  · intro hIP
    have hQP : Q = P := by
      dsimp [Q]
      calc
        -(I * P * I) = -((I * P) * I) := by noncomm_ring
        _ = -((P * I) * I) := by rw [hIP]
        _ = -(P * (I * I)) := by noncomm_ring
        _ = -(P * (-1)) := by rw [hI_sq]
        _ = P := by noncomm_ring
    have hΥ1 : katoUpsilon P Q = 1 := by
      rw [hQP]
      unfold katoUpsilon
      calc
        P * P + (1 - P) * (1 - P) = (P * P - P) + (P * P - P) + 1 := by noncomm_ring
        _ = 1 := by rw [hP, sub_self]; abel
    have hΥinv1 : Υinv = 1 := by
      calc
        Υinv = Υinv * 1 := (mul_one Υinv).symm
        _ = Υinv * katoUpsilon P Q := by rw [hΥ1]
        _ = 1 := hL
    have hPieqP : P * Υinv * Q = P := by
      rw [hΥinv1, hQP, mul_one, hP]
    rw [hPieqP, hIP]

end BareRingLongo

/-- GNS vacuum kernel law: any vector annihilated by `P + Q - 1` is annihilated by
`katoUpsilon P Q = P * Q + (1 - Q) * (1 - P)` over any `[Ring E]` and `[Module E M]`. -/
theorem katoUpsilon_annihilates_vacuum {E M : Type*} [Ring E] [AddCommMonoid M] [Module E M]
    {P Q : E} (hP : P * P = P) (hQ : Q * Q = Q) {ω : M}
    (hω : (P + Q - 1) • ω = 0) :
    katoUpsilon P Q • ω = 0 := by
  have hsq : katoUpsilon P Q = (P + Q - 1) * (P + Q - 1) :=
    katoUpsilon_eq_halmosA_sq hP hQ
  rw [hsq, mul_smul, hω, smul_zero]

end LongoKatoRealCommutant

section ConcreteMatrixWitness

/-- Realified complex structure `I₄ = i₂ ⊗ I₂` on `ℝ⁴` (`I₄² = -1`, `I₄ᵀ = -I₄`). -/
def I₄ : Matrix (Fin 4) (Fin 4) ℝ :=
  !![ 0, -1,  0,  0;
      1,  0,  0,  0;
      0,  0,  0, -1;
      0,  0,  1,  0]

/-- Chiral grading `S₀ = I₂ ⊗ Z` in `(+, +)` (`S₀² = 1`, `S₀ᵀ = S₀`, `[I₄, S₀] = 0`). -/
def S₀ : Matrix (Fin 4) (Fin 4) ℝ :=
  !![ 1,  0,  0,  0;
      0,  1,  0,  0;
      0,  0, -1,  0;
      0,  0,  0, -1]

/-- Swapping involution `G₀ = I₂ ⊗ X` in `(+, +)` (`G₀² = 1`, `G₀ᵀ = G₀`, `G₀ S₀ = -S₀ G₀`). -/
def G₀ : Matrix (Fin 4) (Fin 4) ℝ :=
  !![ 0,  0,  1,  0;
      0,  0,  0,  1;
      1,  0,  0,  0;
      0,  1,  0,  0]

/-- Real conjugation `J₀ = c₂ ⊗ I₂` in `(+, -)` (`J₀² = 1`, `J₀ᵀ = J₀`, `I₄ J₀ = -J₀ I₄`). -/
def J₀ : Matrix (Fin 4) (Fin 4) ℝ :=
  !![ 1,  0,  0,  0;
      0, -1,  0,  0;
      0,  0,  1,  0;
      0,  0,  0, -1]

theorem I₄_sq : I₄ * I₄ = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [I₄, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_four]

theorem I₄_star : star I₄ = -I₄ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [I₄, Matrix.star_apply]

theorem S₀_sq : S₀ * S₀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [S₀, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_four]

theorem G₀_sq : G₀ * G₀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [G₀, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_four]

theorem J₀_sq : J₀ * J₀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [J₀, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_four]

theorem S₀_alpha : IsAlpha 1 S₀ := by
  unfold IsAlpha
  rw [one_zsmul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [S₀, Matrix.star_apply]

theorem S₀_beta : IsBeta I₄ 1 S₀ := by
  unfold IsBeta
  rw [one_zsmul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [I₄, S₀, Matrix.mul_apply, Fin.sum_univ_four]

theorem G₀_alpha : IsAlpha 1 G₀ := by
  unfold IsAlpha
  rw [one_zsmul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [G₀, Matrix.star_apply]

theorem G₀_beta : IsBeta I₄ 1 G₀ := by
  unfold IsBeta
  rw [one_zsmul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [I₄, G₀, Matrix.mul_apply, Fin.sum_univ_four]

theorem J₀_alpha : IsAlpha 1 J₀ := by
  unfold IsAlpha
  rw [one_zsmul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [J₀, Matrix.star_apply]

theorem J₀_beta : IsBeta I₄ (-1) J₀ := by
  unfold IsBeta
  rw [neg_one_zsmul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [I₄, J₀, Matrix.mul_apply, Fin.sum_univ_four]

theorem G₀_S₀_anticomm : G₀ * S₀ = (-1 : ℤ) • (S₀ * G₀) := by
  rw [neg_one_zsmul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [G₀, S₀, Matrix.mul_apply, Fin.sum_univ_four]

theorem J₀_S₀_comm : J₀ * S₀ = S₀ * J₀ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [J₀, S₀, Matrix.mul_apply, Fin.sum_univ_four]

theorem J₀_G₀_comm : J₀ * G₀ = G₀ * J₀ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [J₀, G₀, Matrix.mul_apply, Fin.sum_univ_four]

/-- Non-vacuity witness in `Matrix (Fin 4) (Fin 4) ℝ`: `j = S₀ * (G₀ * J₀)` inhabits
quadrant `(-, -)` with `j * j = -1`. -/
theorem kramers_matrix4_witness :
    let j := S₀ * (G₀ * J₀)
    IsAlpha (-1) j ∧ IsBeta I₄ (-1) j ∧ j * j = -1 :=
  witt_peirce_kramers_inhabitation I₄_sq S₀_sq G₀_sq J₀_sq
    S₀_alpha S₀_beta G₀_alpha G₀_beta J₀_alpha J₀_beta
    G₀_S₀_anticomm J₀_S₀_comm J₀_G₀_comm

end ConcreteMatrixWitness

end InfoGeometry.Canonical.RealifiedFourQuadrantRieffel
