/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace MathArchetypes.SingularBruhatDikinCones

section PauliDikinLightconeCrossing

/-- Exact Gröbner equivalence matching Singular `std(detR, detIR)` over any field `𝕜`
    with `2 ≠ 0` (covering `ℚ` and `ℝ`):
    `det(R) = 0 ∧ det(I - R) = 0  ↔  2 r₀ - 1 = 0 ∧ 4(r₁² + r₂² + r₃²) - 1 = 0`. -/
theorem pauli_lightcone_grobner_equiv {𝕜 : Type*} [Field 𝕜] (h2 : (2 : 𝕜) ≠ 0)
    (r₀ r₁ r₂ r₃ : 𝕜) :
    (r₀ ^ 2 - (r₁ ^ 2 + r₂ ^ 2 + r₃ ^ 2) = 0 ∧
      (1 - r₀) ^ 2 - (r₁ ^ 2 + r₂ ^ 2 + r₃ ^ 2) = 0) ↔
    (2 * r₀ - 1 = 0 ∧ 4 * (r₁ ^ 2 + r₂ ^ 2 + r₃ ^ 2) - 1 = 0) := by
  constructor
  · rintro ⟨hA, hB⟩
    have hdiff : 2 * r₀ - 1 = 0 := by
      calc 2 * r₀ - 1 = (r₀ ^ 2 - (r₁ ^ 2 + r₂ ^ 2 + r₃ ^ 2)) -
            ((1 - r₀) ^ 2 - (r₁ ^ 2 + r₂ ^ 2 + r₃ ^ 2)) := by ring
        _ = 0 := by rw [hA, hB, sub_self]
    have hquad : 4 * (r₁ ^ 2 + r₂ ^ 2 + r₃ ^ 2) - 1 = 0 := by
      calc 4 * (r₁ ^ 2 + r₂ ^ 2 + r₃ ^ 2) - 1
          = -4 * (r₀ ^ 2 - (r₁ ^ 2 + r₂ ^ 2 + r₃ ^ 2)) +
            (2 * r₀ - 1) * (2 * r₀ + 1) := by ring
        _ = 0 := by rw [hA, hdiff]; ring
    exact ⟨hdiff, hquad⟩
  · rintro ⟨h1, h2'⟩
    have h4 : (4 : 𝕜) ≠ 0 := by
      rw [show (4 : 𝕜) = 2 * 2 by norm_num]
      exact mul_ne_zero h2 h2
    have hA4 : 4 * (r₀ ^ 2 - (r₁ ^ 2 + r₂ ^ 2 + r₃ ^ 2)) = 0 := by
      calc 4 * (r₀ ^ 2 - (r₁ ^ 2 + r₂ ^ 2 + r₃ ^ 2))
          = (2 * r₀ - 1) * (2 * r₀ + 1) - (4 * (r₁ ^ 2 + r₂ ^ 2 + r₃ ^ 2) - 1) := by ring
        _ = 0 := by rw [h1, h2']; ring
    have hB4 : 4 * ((1 - r₀) ^ 2 - (r₁ ^ 2 + r₂ ^ 2 + r₃ ^ 2)) = 0 := by
      calc 4 * ((1 - r₀) ^ 2 - (r₁ ^ 2 + r₂ ^ 2 + r₃ ^ 2))
          = -(2 * r₀ - 1) * (3 - 2 * r₀) - (4 * (r₁ ^ 2 + r₂ ^ 2 + r₃ ^ 2) - 1) := by ring
        _ = 0 := by rw [h1, h2']; ring
    exact ⟨(mul_eq_zero.mp hA4).resolve_left h4, (mul_eq_zero.mp hB4).resolve_left h4⟩

/-- Explicit 2×2 Hermitian Pauli matrix `R(r₀, r₁, r₂, r₃) = r₀ I + r₁ σ₁ + r₂ σ₂ + r₃ σ₃`. -/
def pauliMat (r₀ r₁ r₂ r₃ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(r₀ + r₃ : ℂ), (r₁ - Complex.I * r₂ : ℂ);
     (r₁ + Complex.I * r₂ : ℂ), (r₀ - r₃ : ℂ)]

/-- Nontrivial pure-state projector locus: for `R ∉ {0, I}`, `R² = R` iff `(r₀, r₁, r₂, r₃)`
    lies on the celestial sphere `S²` (`2 r₀ - 1 = 0 ∧ 4(r₁² + r₂² + r₃²) - 1 = 0`),
    identifying the Singular lightcone crossing with the rank-1 Pauli projectors. -/
theorem pauliMat_idem_iff_celestial_sphere (r₀ r₁ r₂ r₃ : ℝ)
    (h0 : pauliMat r₀ r₁ r₂ r₃ ≠ 0) (h1 : pauliMat r₀ r₁ r₂ r₃ ≠ 1) :
    pauliMat r₀ r₁ r₂ r₃ * pauliMat r₀ r₁ r₂ r₃ = pauliMat r₀ r₁ r₂ r₃ ↔
      (2 * r₀ - 1 = 0 ∧ 4 * (r₁ ^ 2 + r₂ ^ 2 + r₃ ^ 2) - 1 = 0) := by
  have hsq : pauliMat r₀ r₁ r₂ r₃ * pauliMat r₀ r₁ r₂ r₃ = pauliMat r₀ r₁ r₂ r₃ ↔
      (r₀ ^ 2 + r₁ ^ 2 + r₂ ^ 2 + r₃ ^ 2 = r₀ ∧
        2 * r₀ * r₁ = r₁ ∧ 2 * r₀ * r₂ = r₂ ∧ 2 * r₀ * r₃ = r₃) := by
    constructor
    · intro hid
      have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 0 0).re) hid
      have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 1 1).re) hid
      have h10re := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 1 0).re) hid
      have h10im := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 1 0).im) hid
      simp [pauliMat, Matrix.mul_apply, Fin.sum_univ_two] at h00 h11 h10re h10im
      refine ⟨by linarith, by linarith, by linarith, by linarith⟩
    · rintro ⟨hs, hx, hy, hz⟩
      ext i j
      fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
        simp [pauliMat, Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith
  rw [hsq]
  constructor
  · rintro ⟨hs, hx, hy, hz⟩
    by_cases hr : r₁ = 0 ∧ r₂ = 0 ∧ r₃ = 0
    · obtain ⟨hr1, hr2, hr3⟩ := hr
      rw [hr1, hr2, hr3] at hs
      have hquad : r₀ = 0 ∨ r₀ = 1 := by
        have hfac : r₀ * (r₀ - 1) = 0 := by linarith
        rcases mul_eq_zero.mp hfac with hz0 | hz1
        · exact Or.inl hz0
        · exact Or.inr (sub_eq_zero.mp hz1)
      rcases hquad with rfl | rfl
      · exfalso; apply h0
        ext i j; fin_cases i <;> fin_cases j <;> simp [pauliMat, hr1, hr2, hr3]
      · exfalso; apply h1
        ext i j; fin_cases i <;> fin_cases j <;> simp [pauliMat, hr1, hr2, hr3]
    · have hr0 : 2 * r₀ - 1 = 0 := by
        by_contra hne
        apply hr
        have hf1 : (2 * r₀ - 1) * r₁ = 0 := by linarith
        have hf2 : (2 * r₀ - 1) * r₂ = 0 := by linarith
        have hf3 : (2 * r₀ - 1) * r₃ = 0 := by linarith
        exact ⟨(mul_eq_zero.mp hf1).resolve_left hne,
               (mul_eq_zero.mp hf2).resolve_left hne,
               (mul_eq_zero.mp hf3).resolve_left hne⟩
      refine ⟨hr0, by nlinarith⟩
  · rintro ⟨hr0, hsph⟩
    have hr0_half : r₀ = 1 / 2 := by linarith
    subst hr0_half
    refine ⟨by linarith, by ring, by ring, by ring⟩

end PauliDikinLightconeCrossing

section BruhatAndDoubledQuadrics

/-- Exact Jacobian / singular-locus characterization of the Bruhat infinity lightcone
    `B_inf = p₀₃ p₁₂ - p₀₂ p₁₃` on `p₂₃ = 0`:
    all partial derivatives vanish with `p₂₃ = 0` iff the point lies at `[1 : 0 : 0 : 0 : 0 : 0]`. -/
theorem bruhat_inf_slocus_iff {𝕜 : Type*} [Ring 𝕜]
    (p₀₂ p₀₃ p₁₂ p₁₃ p₂₃ : 𝕜) :
    (-p₁₃ = 0 ∧ p₁₂ = 0 ∧ p₀₃ = 0 ∧ -p₀₂ = 0 ∧ p₂₃ = 0) ↔
      (p₂₃ = 0 ∧ p₁₃ = 0 ∧ p₁₂ = 0 ∧ p₀₃ = 0 ∧ p₀₂ = 0) := by
  simp only [neg_eq_zero]
  tauto

/-- Minkowski quadratic form `η(x) = x₀² - x₁² - x₂² - x₃²` and bilinear pairing `η(x, y)`. -/
def minkQuad {𝕜 : Type*} [CommRing 𝕜] (x : Fin 4 → 𝕜) : 𝕜 :=
  x 0 ^ 2 - x 1 ^ 2 - x 2 ^ 2 - x 3 ^ 2

def minkBilin {𝕜 : Type*} [CommRing 𝕜] (x y : Fin 4 → 𝕜) : 𝕜 :=
  x 0 * y 0 - x 1 * y 1 - x 2 * y 2 - x 3 * y 3

/-- Para-complex doubled quadric `Q_dbl(x, y) = η(x) - η(y)`:
    vanishes identically on the diagonal crossing `y = ±x` and reduces to `η(x)` on `y = 0`. -/
theorem paraComplex_doubled_quadric_crossings {𝕜 : Type*} [CommRing 𝕜] (x : Fin 4 → 𝕜) :
    (minkQuad x - minkQuad x = 0) ∧
    (minkQuad x - minkQuad (-x) = 0) ∧
    (minkQuad x - minkQuad (0 : Fin 4 → 𝕜) = minkQuad x) := by
  have hneg : minkQuad (-x) = minkQuad x := by
    dsimp [minkQuad]; simp
  have h0 : minkQuad (0 : Fin 4 → 𝕜) = 0 := by
    dsimp [minkQuad]; simp
  rw [hneg, h0, sub_self, sub_zero]
  exact ⟨rfl, rfl, rfl⟩

/-- Complexified doubled null quadric (`η(x) - η(y) = 0 ∧ 2 η(x, y) = 0`)
    collapses to the real Minkowski lightcone `η(x) = 0` at `y = 0`. -/
theorem complexified_doubled_null_real_crossing {𝕜 : Type*} [CommRing 𝕜] (x : Fin 4 → 𝕜) :
    (minkQuad x - minkQuad (0 : Fin 4 → 𝕜) = 0 ∧ 2 * minkBilin x (0 : Fin 4 → 𝕜) = 0) ↔
      minkQuad x = 0 := by
  have h0 : minkQuad (0 : Fin 4 → 𝕜) = 0 := by dsimp [minkQuad]; simp
  have hb : minkBilin x (0 : Fin 4 → 𝕜) = 0 := by dsimp [minkBilin]; simp
  rw [h0, hb, sub_zero, mul_zero]
  simp

end BruhatAndDoubledQuadrics

/-- Closed T16 non-commutativity witness for `Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem pauliMat_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A := by
  refine ⟨pauliMat 0 1 0 0, pauliMat 0 0 1 0, ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h
  simp [pauliMat, Matrix.mul_apply, Fin.sum_univ_two] at h00
  have him := congrArg Complex.im h00
  norm_num at him

end MathArchetypes.SingularBruhatDikinCones
