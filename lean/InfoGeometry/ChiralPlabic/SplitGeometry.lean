/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

/-! # Split norms and finite supersymmetric momentum -/
noncomputable section
open Matrix
namespace InfoGeometry.ChiralPlabic.SplitGeometry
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


theorem glide_origin_norm {d : ℕ} (δL δR : Fin d → ℝ) :
    narainSplitNorm (glideReflect δL δR (0, 0)) =
      (∑ i, δL i ^ 2) - (∑ i, δR i ^ 2) := by
  simp [narainSplitNorm, glideReflect]

theorem glide_need_not_preserve : ∃ (δL δR : Fin 1 → ℝ)
    (p : (Fin 1 → ℝ) × (Fin 1 → ℝ)),
    narainSplitNorm (glideReflect δL δR p) ≠ narainSplitNorm p := by
  refine ⟨fun _ => 1, 0, (0, 0), ?_⟩
  norm_num [narainSplitNorm, glideReflect, Fin.sum_univ_one]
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
  have hgram (A : Matrix (Fin n) (Fin n) ℂ) :
      (star ψ ⬝ᵥ ((Aᴴ * A) *ᵥ ψ)).re = vecNormSq (A *ᵥ ψ) := by
    calc
      _ = (star (A *ᵥ ψ) ⬝ᵥ (A *ᵥ ψ)).re := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.star_mulVec]
      _ = _ := hdot_norm _
  have hexp : (star ψ ⬝ᵥ (((2 : ℂ) • P) *ᵥ ψ)).re =
      vecNormSq (Qᴴ *ᵥ ψ) + vecNormSq (Q *ᵥ ψ) := by
    have h := hgram Qᴴ
    rw [Matrix.conjTranspose_conjTranspose] at h
    rw [← h2P, Matrix.add_mulVec, dotProduct_add, Complex.add_re, h, hgram Q]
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

end InfoGeometry.ChiralPlabic.SplitGeometry
