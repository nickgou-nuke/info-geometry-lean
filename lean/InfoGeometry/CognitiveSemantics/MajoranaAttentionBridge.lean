/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Star.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Basic.Real.Star
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing

namespace InfoGeometry.CognitiveSemantics.MajoranaAttentionBridge

/-!
# Semantic Attention as a Real-Majorana Spinor Bilinear
# 1. Dirac to Paired Real-Majorana Splitting (ψ = η₁ + I η₂)
# 2. Rotary Positional Encoding (RoPE) as a U(1) Bivector Gauge Connection
# 3. Attention Kernel Q K⋆ as a Gauge-Covariant Real Spinor Bilinear
# 4. Softmax / Logit Entropy Gap Identity: 1 - (2P - 1)² = 4 P (1 - P)
# 5. Concrete Matrix (Fin 2) (Fin 2) ℝ Real-Clifford Complex Witness
-/

section DiracMajoranaSplit

variable {A : Type*} [Ring A] [StarRing A]

/--
Emergent complex structure `I` (`I² = -1`, `I⋆ = -I`) in a real Clifford algebra.
-/
structure RealCliffordComplex (A : Type*) [Ring A] [StarRing A] where
  I : A
  hI_sq : I * I = -1
  hI_star : star I = -I

namespace RealCliffordComplex

variable (C : RealCliffordComplex A)

/--
**Majorana Decomposition Theorem:**
Any Dirac semantic state `ψ = η₁ + I * η₂` with self-adjoint `η₁, η₂` commuting with `I`
satisfies `ψ⋆ ψ = (η₁² + η₂²) + I (η₁ η₂ - η₂ η₁)`.
-/
theorem dirac_majorana_real_decomposition (ψ η₁ η₂ : A)
    (h_eta1_star : star η₁ = η₁)
    (h_eta2_star : star η₂ = η₂)
    (h_comm1 : η₁ * C.I = C.I * η₁)
    (h_comm2 : η₂ * C.I = C.I * η₂)
    (h_split : ψ = η₁ + C.I * η₂) :
    star ψ * ψ = (η₁ * η₁ + η₂ * η₂) + C.I * (η₁ * η₂ - η₂ * η₁) := by
  have h_star_psi : star ψ = η₁ - C.I * η₂ := by
    rw [h_split, star_add, star_mul, h_eta1_star, h_eta2_star, C.hI_star]
    calc η₁ + η₂ * (-C.I) = η₁ - η₂ * C.I := by noncomm_ring
      _ = η₁ - C.I * η₂ := by rw [h_comm2]
  calc star ψ * ψ
      = (η₁ - C.I * η₂) * (η₁ + C.I * η₂) := by rw [h_star_psi, h_split]
    _ = η₁ * η₁ + (η₁ * C.I) * η₂ - C.I * (η₂ * η₁) - C.I * (η₂ * C.I) * η₂ := by
        noncomm_ring
    _ = η₁ * η₁ + (C.I * η₁) * η₂ - C.I * (η₂ * η₁) - C.I * (C.I * η₂) * η₂ := by
        rw [h_comm1, h_comm2]
    _ = η₁ * η₁ + C.I * (η₁ * η₂) - C.I * (η₂ * η₁) - (C.I * C.I) * (η₂ * η₂) := by
        noncomm_ring
    _ = (η₁ * η₁ + η₂ * η₂) + C.I * (η₁ * η₂ - η₂ * η₁) := by
        rw [C.hI_sq]
        noncomm_ring

end RealCliffordComplex

end DiracMajoranaSplit

section RotaryPositionalGauge

variable {R A : Type*} [CommRing R] [StarRing R] [TrivialStar R] [Ring A] [StarRing A] [Algebra R A] [StarModule R A]

/--
Rotary Positional Encoding (RoPE) unitary rotator:
`R(m, θ) = cos(m θ) · 1 + sin(m θ) · I`.
-/
def ropeRotator (I : A) (c s : R) : A :=
  c • (1 : A) + s • I

theorem rope_rotator_unitary (I : A) (hI_sq : I * I = -1) (hI_star : star I = -I)
    (c s : R) (h_trig : c * c + s * s = 1) :
    let R_m := ropeRotator I c s
    star R_m * R_m = 1 ∧ R_m * star R_m = 1 := by
  intro R_m
  have hstar : star R_m = c • (1 : A) - s • I := by
    unfold R_m ropeRotator
    rw [star_add, star_smul, star_smul, star_one, hI_star, star_trivial, star_trivial,
      smul_neg, sub_eq_add_neg]
  have h_cross : (algebraMap R A s * I) * algebraMap R A c =
      algebraMap R A c * (algebraMap R A s * I) := by
    rw [mul_assoc, ← Algebra.commutes c I, ← mul_assoc, ← map_mul, mul_comm s c, map_mul, mul_assoc]
  have h_sqI : (algebraMap R A s * I) * (algebraMap R A s * I) =
      algebraMap R A (s * s) * (I * I) := by
    rw [map_mul, mul_assoc (algebraMap R A s) I (algebraMap R A s * I),
        ← mul_assoc I (algebraMap R A s) I, ← Algebra.commutes s I]
    noncomm_ring
  refine ⟨?_, ?_⟩
  · dsimp [R_m]
    rw [hstar]
    unfold ropeRotator
    simp only [Algebra.smul_def, mul_one]
    calc (algebraMap R A c - algebraMap R A s * I) * (algebraMap R A c + algebraMap R A s * I)
        = algebraMap R A c * algebraMap R A c + algebraMap R A c * (algebraMap R A s * I) -
            (algebraMap R A s * I) * algebraMap R A c -
            (algebraMap R A s * I) * (algebraMap R A s * I) := by noncomm_ring
      _ = algebraMap R A (c * c) - algebraMap R A (s * s) * (I * I) := by
          rw [h_cross, h_sqI, ← map_mul (algebraMap R A) c c]; noncomm_ring
      _ = algebraMap R A (c * c + s * s) := by
          rw [hI_sq, map_add]; noncomm_ring
      _ = 1 := by rw [h_trig, map_one]
  · dsimp [R_m]
    rw [hstar]
    unfold ropeRotator
    simp only [Algebra.smul_def, mul_one]
    calc (algebraMap R A c + algebraMap R A s * I) * (algebraMap R A c - algebraMap R A s * I)
        = algebraMap R A c * algebraMap R A c - algebraMap R A c * (algebraMap R A s * I) +
            (algebraMap R A s * I) * algebraMap R A c -
            (algebraMap R A s * I) * (algebraMap R A s * I) := by noncomm_ring
      _ = algebraMap R A (c * c) - algebraMap R A (s * s) * (I * I) := by
          rw [h_cross, h_sqI, ← map_mul (algebraMap R A) c c]; noncomm_ring
      _ = algebraMap R A (c * c + s * s) := by
          rw [hI_sq, map_add]; noncomm_ring
      _ = 1 := by rw [h_trig, map_one]

end RotaryPositionalGauge

section SemanticAttentionBilinear

variable {A : Type*} [Ring A] [StarRing A]

/--
**Attention Bilinear Shift Invariance Theorem:**
Under local U(1) RoPE phase rotations `Q' = Q * R_m` and `K' = K * R_n`,
the semantic attention dot product `Q' * star K'` preserves the relative distance `m - n`.
-/
theorem attention_rope_relative_covariance (Q K R_m R_n R_rel : A)
    (h_rel : R_m * star R_n = R_rel) :
    (Q * R_m) * star (K * R_n) = Q * R_rel * star K := by
  calc (Q * R_m) * star (K * R_n)
      = Q * R_m * (star R_n * star K) := by rw [star_mul]
    _ = Q * (R_m * star R_n) * star K := by noncomm_ring
    _ = Q * R_rel * star K := by rw [h_rel]

/--
**Attention Parity Split Theorem:**
Every attention matrix element `Q * star K` decomposes into a symmetric
Jordan metric part and an antisymmetric Lie part: `2 (Q K⋆) = {Q, K⋆}₊ + [Q, K⋆]`.
-/
theorem attention_jordan_lie_split (Q K : A) :
    2 * (Q * star K) = (Q * star K + star K * Q) + (Q * star K - star K * Q) := by
  noncomm_ring

end SemanticAttentionBilinear

section SoftmaxLogitHorizon

variable {A : Type*} [Ring A]

/--
The modular operator `B = 2 P - 1` maps the attention probability `P`
into a bounded Cayley contraction: `1 - B² = 4 P (1 - P)`.
The boundary `1 - B² = 0` is the sharp deterministic attention limit (`P² = P`),
while `B = 0` is the maximal-entropy uniform attention horizon (`2 P = 1`).
-/
theorem attention_entropy_gap_identity (P : A) :
    let B := 2 * P - 1
    1 - B * B = 4 * (P * (1 - P)) := by
  intro B
  dsimp [B]
  calc 1 - (2 * P - 1) * (2 * P - 1)
      = 1 - (4 * (P * P) - 4 * P + 1) := by noncomm_ring
    _ = 4 * (P - P * P) := by noncomm_ring
    _ = 4 * (P * (1 - P)) := by noncomm_ring

end SoftmaxLogitHorizon

section ConcreteMatrixWitness

/-- Standard `2 × 2` real complex-structure generator `I = [[0, -1], [1, 0]]`. -/
def matI2 : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]

/-- Standard `2 × 2` real rank-1 projector `E₀₀ = [[1, 0], [0, 0]]`. -/
def matE00 : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]

instance : Inhabited (RealCliffordComplex (Matrix (Fin 2) (Fin 2) ℝ)) where
  default :=
    { I := matI2
      hI_sq := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [matI2, Matrix.mul_apply, Fin.sum_univ_two]
      hI_star := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [matI2] }

theorem matI2_noncomm_witness : matI2 * matE00 ≠ matE00 * matI2 := by
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) h
  simp [matI2, matE00, Matrix.mul_apply, Fin.sum_univ_two] at h01

end ConcreteMatrixWitness

end InfoGeometry.CognitiveSemantics.MajoranaAttentionBridge
