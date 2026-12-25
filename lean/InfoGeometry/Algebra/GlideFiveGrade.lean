/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

set_option autoImplicit false

noncomputable section

namespace ChiralDiracHodgePlabicBridge

open Matrix

section GlideKleinCrosscapAndFiveGradedSuperPoincare

def rightMoverKreinFlip {d : ℕ} (p : (Fin d → ℝ) × (Fin d → ℝ)) :
    (Fin d → ℝ) × (Fin d → ℝ) :=
  (p.1, -p.2)

def glideReflect {d : ℕ} (δL δR : Fin d → ℝ)
    (p : (Fin d → ℝ) × (Fin d → ℝ)) : (Fin d → ℝ) × (Fin d → ℝ) :=
  (p.1 + δL, -p.2 + δR)

def narainSplitNorm {d : ℕ} (p : (Fin d → ℝ) × (Fin d → ℝ)) : ℝ :=
  (∑ i : Fin d, p.1 i ^ 2) - (∑ i : Fin d, p.2 i ^ 2)

theorem glideReflect_kleinBottle_and_narain_invariance {d : ℕ}
    (δL δR : Fin d → ℝ) (p : (Fin d → ℝ) × (Fin d → ℝ)) :
    narainSplitNorm (rightMoverKreinFlip p) = narainSplitNorm p ∧
      glideReflect δL δR (glideReflect δL δR p) = (p.1 + ((2 : ℝ) • δL), p.2) := by
  refine ⟨?_, ?_⟩
  · unfold narainSplitNorm rightMoverKreinFlip
    simp
  · unfold glideReflect
    ext i
    · simp [two_smul, add_assoc]
    · simp

def peircePlus {n : ℕ} (J : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (1 / 2 : ℂ) • (J * J + J)

def peirceZero {n : ℕ} (J : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  1 - J * J

def peirceMinus {n : ℕ} (J : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (1 / 2 : ℂ) • (J * J - J)

def tripotentFiveGrade {n : ℕ} (J X : Matrix (Fin n) (Fin n) ℂ) :
    ℤ → Matrix (Fin n) (Fin n) ℂ
  | 2 => peircePlus J * X * peirceMinus J
  | 1 => peircePlus J * X * peirceZero J + peirceZero J * X * peirceMinus J
  | 0 => peircePlus J * X * peircePlus J + peirceZero J * X * peirceZero J +
      peirceMinus J * X * peirceMinus J
  | -1 => peirceZero J * X * peircePlus J + peirceMinus J * X * peirceZero J
  | -2 => peirceMinus J * X * peircePlus J
  | _ => 0

theorem tripotent_fiveGraded_peirce_decomposition {n : ℕ}
    {J : Matrix (Fin n) (Fin n) ℂ} (hJ : J * J * J = J)
    (X : Matrix (Fin n) (Fin n) ℂ) :
    X = tripotentFiveGrade J X (-2) + tripotentFiveGrade J X (-1) +
        tripotentFiveGrade J X 0 + tripotentFiveGrade J X 1 +
        tripotentFiveGrade J X 2 ∧
      (∀ m ∈ ({-2, -1, 0, 1, 2} : Finset ℤ),
        J * tripotentFiveGrade J X m - tripotentFiveGrade J X m * J =
          (m : ℂ) • tripotentFiveGrade J X m) := by
  have hsumP : peircePlus J + peirceZero J + peirceMinus J = 1 := by
    unfold peircePlus peirceZero peirceMinus
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hJPp : J * peircePlus J = peircePlus J ∧ peircePlus J * J = peircePlus J := by
    unfold peircePlus
    refine ⟨?_, ?_⟩
    · rw [Matrix.mul_smul, Matrix.mul_add, ← Matrix.mul_assoc, hJ, add_comm]
    · rw [Matrix.smul_mul, Matrix.add_mul, hJ, add_comm]
  have hJP0 : J * peirceZero J = 0 ∧ peirceZero J * J = 0 := by
    unfold peirceZero
    refine ⟨?_, ?_⟩
    · rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hJ, sub_self]
    · rw [Matrix.sub_mul, Matrix.one_mul, hJ, sub_self]
  have hJPm : J * peirceMinus J = -peirceMinus J ∧ peirceMinus J * J = -peirceMinus J := by
    unfold peirceMinus
    refine ⟨?_, ?_⟩
    · rw [Matrix.mul_smul, Matrix.mul_sub, ← Matrix.mul_assoc, hJ, ← smul_neg, neg_sub]
    · rw [Matrix.smul_mul, Matrix.sub_mul, hJ, ← smul_neg, neg_sub]
  refine ⟨?_, ?_⟩
  · have hX : X = (peircePlus J + peirceZero J + peirceMinus J) * X *
        (peircePlus J + peirceZero J + peirceMinus J) := by
      rw [hsumP, Matrix.one_mul, Matrix.mul_one]
    conv_lhs => rw [hX]
    simp only [tripotentFiveGrade, Matrix.add_mul, Matrix.mul_add]
    abel
  · have sandwich (A B : Matrix (Fin n) (Fin n) ℂ) (a b : ℂ)
        (ha : J * A = a • A) (hb : B * J = b • B) :
        J * (A * X * B) - (A * X * B) * J = (a - b) • (A * X * B) := by
      calc
        _ = (J * A) * X * B - A * X * (B * J) := by noncomm_ring
        _ = _ := by
          rw [ha, hb]
          simp only [Matrix.smul_mul, Matrix.mul_smul, sub_smul]
    have hp : J * peircePlus J = (1 : ℂ) • peircePlus J := by simpa using hJPp.1
    have hp' : peircePlus J * J = (1 : ℂ) • peircePlus J := by simpa using hJPp.2
    have hz : J * peirceZero J = (0 : ℂ) • peirceZero J := by simpa using hJP0.1
    have hz' : peirceZero J * J = (0 : ℂ) • peirceZero J := by simpa using hJP0.2
    have hn : J * peirceMinus J = (-1 : ℂ) • peirceMinus J := by simpa using hJPm.1
    have hn' : peirceMinus J * J = (-1 : ℂ) • peirceMinus J := by simpa using hJPm.2
    intro m hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl
    · convert sandwich (peirceMinus J) (peircePlus J) (-1) 1 hn hp' using 1 <;>
        norm_num [tripotentFiveGrade, sub_eq_add_neg, add_smul]
    · have h1 := sandwich (peirceZero J) (peircePlus J) 0 1 hz hp'
      have h2 := sandwich (peirceMinus J) (peirceZero J) (-1) 0 hn hz'
      simp only [tripotentFiveGrade]
      rw [Matrix.mul_add, Matrix.add_mul]
      rw [show ∀ (a b c d : Matrix (Fin n) (Fin n) ℂ),
        a + b - (c + d) = (a - c) + (b - d) from fun _ _ _ _ => by abel,
        h1, h2]
      simp only [Int.cast_neg, Int.cast_one, smul_add]
      norm_num
    · have h1 := sandwich (peircePlus J) (peircePlus J) 1 1 hp hp'
      have h2 := sandwich (peirceZero J) (peirceZero J) 0 0 hz hz'
      have h3 := sandwich (peirceMinus J) (peirceMinus J) (-1) (-1) hn hn'
      simp only [tripotentFiveGrade, Matrix.mul_add, Matrix.add_mul]
      rw [show ∀ (a b c d e f : Matrix (Fin n) (Fin n) ℂ),
        a + b + c - (d + e + f) = (a-d)+(b-e)+(c-f) from fun _ _ _ _ _ _ => by abel,
        h1, h2, h3]
      norm_num
    · have h1 := sandwich (peircePlus J) (peirceZero J) 1 0 hp hz'
      have h2 := sandwich (peirceZero J) (peirceMinus J) 0 (-1) hz hn'
      simp only [tripotentFiveGrade, Matrix.mul_add, Matrix.add_mul]
      rw [show ∀ (a b c d : Matrix (Fin n) (Fin n) ℂ),
        a + b - (c + d) = (a - c) + (b - d) from fun _ _ _ _ => by abel, h1, h2]
      norm_num
    · convert sandwich (peircePlus J) (peirceMinus J) 1 (-1) hp hn' using 1 <;>
        norm_num [tripotentFiveGrade, sub_eq_add_neg, add_smul]

def superPoincareMomentum {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  (1 / 2 : ℂ) • (Q * Qᴴ + Qᴴ * Q)

def vecNormSq {n : ℕ} (ψ : Fin n → ℂ) : ℝ :=
  ∑ i : Fin n, Complex.normSq (ψ i)

theorem superPoincare_lightcone_positivity {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℂ) (ψ : Fin n → ℂ) :
    let P := superPoincareMomentum Q
    Q * Qᴴ + Qᴴ * Q = (2 : ℂ) • P ∧
      Pᴴ = P ∧
      (star ψ ⬝ᵥ (((2 : ℂ) • P) *ᵥ ψ)).re = vecNormSq (Qᴴ *ᵥ ψ) + vecNormSq (Q *ᵥ ψ) ∧
      0 ≤ (star ψ ⬝ᵥ (((2 : ℂ) • P) *ᵥ ψ)).re ∧
      ((star ψ ⬝ᵥ (((2 : ℂ) • P) *ᵥ ψ)).re = 0 ↔ Q *ᵥ ψ = 0 ∧ Qᴴ *ᵥ ψ = 0) ∧
      (Q * Q = 0 → (Q + Qᴴ) * (Q + Qᴴ) = (2 : ℂ) • P) := by
  intro P
  have h2P : Q * Qᴴ + Qᴴ * Q = (2 : ℂ) • P := by
    dsimp [P, superPoincareMomentum]
    rw [smul_smul]; norm_num
  have hHerm : Pᴴ = P := by
    dsimp [P, superPoincareMomentum]
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, add_comm]
    norm_num
  have hdot_norm : ∀ u : Fin n → ℂ, (star u ⬝ᵥ u).re = vecNormSq u := fun u => by
    unfold vecNormSq
    simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.ofReal_re]
  have hexp : (star ψ ⬝ᵥ (((2 : ℂ) • P) *ᵥ ψ)).re =
      vecNormSq (Qᴴ *ᵥ ψ) + vecNormSq (Q *ᵥ ψ) := by
    have hnorm (A : Matrix (Fin n) (Fin n) ℂ) :
        (star ψ ⬝ᵥ ((Aᴴ * A) *ᵥ ψ)).re = vecNormSq (A *ᵥ ψ) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec, hdot_norm]
    rw [← h2P, Matrix.add_mulVec, dotProduct_add, Complex.add_re]
    have h1 : (star ψ ⬝ᵥ ((Q * Qᴴ) *ᵥ ψ)).re = vecNormSq (Qᴴ *ᵥ ψ) := by
      simpa only [Matrix.conjTranspose_conjTranspose] using hnorm Qᴴ
    rw [h1, hnorm Q]

  have hnn1 : 0 ≤ vecNormSq (Qᴴ *ᵥ ψ) :=
    Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _
  have hnn2 : 0 ≤ vecNormSq (Q *ᵥ ψ) :=
    Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _
  have hbps : (star ψ ⬝ᵥ (((2 : ℂ) • P) *ᵥ ψ)).re = 0 ↔ Q *ᵥ ψ = 0 ∧ Qᴴ *ᵥ ψ = 0 := by
    rw [hexp]
    constructor
    · intro h0
      have h1 : vecNormSq (Q *ᵥ ψ) = 0 := by linarith
      have h2 : vecNormSq (Qᴴ *ᵥ ψ) = 0 := by linarith
      refine ⟨?_, ?_⟩
      · ext i
        have hi : Complex.normSq ((Q *ᵥ ψ) i) ≤ vecNormSq (Q *ᵥ ψ) :=
          Finset.single_le_sum (fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ i)
        exact Complex.normSq_eq_zero.mp (le_antisymm (h1 ▸ hi) (Complex.normSq_nonneg _))
      · ext i
        have hi : Complex.normSq ((Qᴴ *ᵥ ψ) i) ≤ vecNormSq (Qᴴ *ᵥ ψ) :=
          Finset.single_le_sum (fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ i)
        exact Complex.normSq_eq_zero.mp (le_antisymm (h2 ▸ hi) (Complex.normSq_nonneg _))
    · rintro ⟨hq1, hq2⟩
      simp [vecNormSq, hq1, hq2]
  have hnilp : Q * Q = 0 → (Q + Qᴴ) * (Q + Qᴴ) = (2 : ℂ) • P := by
    intro hQ2
    have hQH2 : Qᴴ * Qᴴ = 0 := by
      rw [← Matrix.conjTranspose_mul, hQ2, Matrix.conjTranspose_zero]
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hQ2, hQH2, zero_add, add_zero, h2P]
  exact ⟨h2P, hHerm, hexp, by linarith, hbps, hnilp⟩

end GlideKleinCrosscapAndFiveGradedSuperPoincare

end ChiralDiracHodgePlabicBridge
