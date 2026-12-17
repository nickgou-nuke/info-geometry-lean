/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic
import InfoGeometry.Physics.HfbOrthogonalGrassmannian

set_option autoImplicit false

/-!
# Noncommutative Super-Metriplectic Structure on HFB Nambu Space

This module formalizes the noncommutative Morrison–Kaufman / GENERIC metriplectic laws
directly on the real Nambu block-matrix algebra `Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ`,
linking to `InfoGeometry.Physics.HfbOrthogonalGrassmannian` (`routhian H Jx ω`):

1. **Frobenius Inner Product (`frobInner`)**:
   - Symmetry `frobInner_comm` and positive semi-definiteness `frobInner_self_nonneg`.

2. **Lie–Poisson Reversible Bracket (`liePoisson`)**:
   - Skew-symmetry `liePoisson_antisymm` and **First GENERIC Degeneracy (Casimir)**
     `liePoisson_eq_zero_of_comm_left`: whenever `[R, A] = 0`, `{A, B}_R = 0`.

3. **Pure-State Spectral Commutator Obstruction (`pure_hfb_commutator_entropy_obstruction`)**:
   - Whenever `[R, gradS] = 0` (which holds automatically for any functional calculus matrix
     `gradS = f(R)` on pure or mixed density matrices `R`), the double commutator
     `[R, [R, gradS]]` vanishes identically. Consequently, irreversible entropy production
     must use a non-commuting symmetric positive-semidefinite metric operator `G`
     (such as Bures–Fisher / Kubo–Mori or Morrison-projected Frobenius metric), not `[R, [R, ∇S]]`.

4. **Division-Free Morrison–Kaufman Projected Metric (`morrisonMetric`)**:
   - Given any symmetric PSD super-metric `M : SymmetricPsdMetric n` (`M.G`),
     `morrisonMetric M H A B := ⟨A, G B⟩ ⟨H, G H⟩ - ⟨A, G H⟩ ⟨H, G B⟩`
     satisfies symmetry (`morrisonMetric_symm`), **Second GENERIC Degeneracy**
     (`morrisonMetric_degeneracy_left : morrisonMetric M H H B = 0`), and Cauchy–Schwarz
     positive semi-definiteness (`morrisonMetric_psd : 0 ≤ morrisonMetric M H A A`).

5. **Noncommutative Thermodynamic & Open-System Decay Laws**:
   - `matrix_metriplectic_routhian_conservation`: `dH'/dt = 0` for `H' = routhian H Jx ω`.
   - `matrix_metriplectic_entropy_production_nonneg`: `0 ≤ dS/dt` when `[R, gradS] = 0`.
   - `matrix_open_metriplectic_dissipation`: `dH'/dt - Γ_open ≤ 0` for radiative/tunneling loss
     `0 ≤ Γ_open`.
-/

namespace InfoGeometry.SuperGrassmannian

open Matrix
open InfoGeometry.Physics.HfbOrthogonalGrassmannian

/-- Real `2n × 2n` Nambu block-matrix space `Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ`. -/
abbrev NambuMat (n : ℕ) :=
  Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ

/-- Frobenius inner product `⟨A, B⟩_F = Tr(Aᵀ B)` on Nambu matrices. -/
def frobInner {n : ℕ} (A B : NambuMat n) : ℝ :=
  (Aᵀ * B).trace

theorem frobInner_comm {n : ℕ} (A B : NambuMat n) :
    frobInner A B = frobInner B A := by
  unfold frobInner
  rw [← Matrix.trace_transpose (Aᵀ * B), Matrix.transpose_mul, Matrix.transpose_transpose]

theorem frobInner_self_nonneg {n : ℕ} (A : NambuMat n) :
    0 ≤ frobInner A A := by
  unfold frobInner Matrix.trace Matrix.diag
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  exact mul_self_nonneg (A j i)

theorem frobInner_add_left {n : ℕ} (A₁ A₂ B : NambuMat n) :
    frobInner (A₁ + A₂) B = frobInner A₁ B + frobInner A₂ B := by
  unfold frobInner
  rw [Matrix.transpose_add, Matrix.add_mul, Matrix.trace_add]

theorem frobInner_smul_left {n : ℕ} (c : ℝ) (A B : NambuMat n) :
    frobInner (c • A) B = c * frobInner A B := by
  unfold frobInner
  rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

theorem frobInner_add_right {n : ℕ} (A B₁ B₂ : NambuMat n) :
    frobInner A (B₁ + B₂) = frobInner A B₁ + frobInner A B₂ := by
  unfold frobInner
  rw [Matrix.mul_add, Matrix.trace_add]

theorem frobInner_smul_right {n : ℕ} (c : ℝ) (A B : NambuMat n) :
    frobInner A (c • B) = c * frobInner A B := by
  unfold frobInner
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

/-- Kirillov–Kostant–Souriau / Lie–Poisson reversible bracket `{A, B}_R := Tr(R * [A, B])`
on Nambu matrices. -/
def liePoisson {n : ℕ} (R A B : NambuMat n) : ℝ :=
  (R * (A * B - B * A)).trace

theorem liePoisson_antisymm {n : ℕ} (R A B : NambuMat n) :
    liePoisson R A B = -liePoisson R B A := by
  unfold liePoisson
  have hneg : A * B - B * A = -(B * A - A * B) := by abel
  rw [hneg, Matrix.mul_neg, Matrix.trace_neg]

theorem liePoisson_self_eq_zero {n : ℕ} (R A : NambuMat n) :
    liePoisson R A A = 0 := by
  simp [liePoisson]

/-- **First GENERIC Degeneracy (Casimir Law)**: If `[R, A] = 0`, then `{A, B}_R = 0` for
every generator `B`. -/
theorem liePoisson_eq_zero_of_comm_left {n : ℕ} {R A : NambuMat n}
    (hcomm : R * A = A * R) (B : NambuMat n) :
    liePoisson R A B = 0 := by
  unfold liePoisson
  have hswap : (R * (B * A)).trace = (R * (A * B)).trace := by
    calc
      (R * (B * A)).trace = ((R * B) * A).trace := by rw [← Matrix.mul_assoc]
      _ = (A * (R * B)).trace := Matrix.trace_mul_comm (R * B) A
      _ = ((A * R) * B).trace := by rw [← Matrix.mul_assoc]
      _ = ((R * A) * B).trace := by rw [hcomm]
      _ = (R * (A * B)).trace := by rw [Matrix.mul_assoc]
  rw [Matrix.mul_sub, Matrix.trace_sub, hswap, sub_self]

theorem liePoisson_eq_zero_of_comm_right {n : ℕ} {R B : NambuMat n}
    (hcomm : R * B = B * R) (A : NambuMat n) :
    liePoisson R A B = 0 := by
  rw [liePoisson_antisymm, liePoisson_eq_zero_of_comm_left hcomm A, neg_zero]

/-- **Pure-State / Spectral Commutator Obstruction**: Any functional-calculus gradient `gradS`
satisfying `R * gradS = gradS * R` (including `gradS = -log R + log (I - R)`) has vanishing
Grassmannian double commutator `[R, [R, gradS]] = 0`. -/
theorem pure_hfb_commutator_entropy_obstruction {n : ℕ} {R gradS : NambuMat n}
    (hcomm : R * gradS = gradS * R) :
    R * (R * gradS - gradS * R) - (R * gradS - gradS * R) * R = 0 := by
  have h0 : R * gradS - gradS * R = 0 := sub_eq_zero.mpr hcomm
  rw [h0, Matrix.mul_zero, Matrix.zero_mul, sub_self]

/-- Symmetric positive-semidefinite linear super-metric operator on Nambu matrices. -/
structure SymmetricPsdMetric (n : ℕ) where
  G : NambuMat n → NambuMat n
  map_add : ∀ A B : NambuMat n, G (A + B) = G A + G B
  map_smul : ∀ (c : ℝ) (A : NambuMat n), G (c • A) = c • G A
  symm : ∀ A B : NambuMat n, frobInner A (G B) = frobInner B (G A)
  psd : ∀ A : NambuMat n, 0 ≤ frobInner A (G A)

/-- Canonical Frobenius super-metric `G := id` on Nambu matrices. -/
def frobeniusMetric (n : ℕ) : SymmetricPsdMetric n where
  G := id
  map_add _ _ := rfl
  map_smul _ _ := rfl
  symm A B := frobInner_comm A B
  psd A := frobInner_self_nonneg A

/-- Division-free Morrison–Kaufman projected metric bracket:
`morrisonMetric M H A B := ⟨A, G B⟩ ⟨H, G H⟩ - ⟨A, G H⟩ ⟨H, G B⟩`.
It projects onto the `G`-orthogonal complement of `H` without dividing by `⟨H, G H⟩`. -/
def morrisonMetric {n : ℕ} (M : SymmetricPsdMetric n) (H A B : NambuMat n) : ℝ :=
  frobInner A (M.G B) * frobInner H (M.G H) -
    frobInner A (M.G H) * frobInner H (M.G B)

theorem morrisonMetric_symm {n : ℕ} (M : SymmetricPsdMetric n) (H A B : NambuMat n) :
    morrisonMetric M H A B = morrisonMetric M H B A := by
  unfold morrisonMetric
  rw [M.symm A B, M.symm H A, M.symm B H, mul_comm (frobInner H (M.G B)) (frobInner A (M.G H))]

/-- **Second GENERIC Degeneracy (Energy Conservation Under Metric Flow)**:
The projected Morrison–Kaufman metric annihilates the Hamiltonian `H`. -/
theorem morrisonMetric_degeneracy_left {n : ℕ} (M : SymmetricPsdMetric n) (H B : NambuMat n) :
    morrisonMetric M H H B = 0 := by
  unfold morrisonMetric
  rw [mul_comm (frobInner H (M.G H)) (frobInner H (M.G B)), sub_self]

theorem morrisonMetric_degeneracy_right {n : ℕ} (M : SymmetricPsdMetric n) (H A : NambuMat n) :
    morrisonMetric M H A H = 0 := by
  unfold morrisonMetric
  rw [mul_comm (frobInner A (M.G H)) (frobInner H (M.G H)), sub_self]

/-- **Positive Semi-Definiteness (Cauchy–Schwarz)** of the Morrison–Kaufman metric bracket. -/
theorem morrisonMetric_psd {n : ℕ} (M : SymmetricPsdMetric n) (H A : NambuMat n) :
    0 ≤ morrisonMetric M H A A := by
  unfold morrisonMetric
  set a : ℝ := frobInner A (M.G A)
  set b : ℝ := frobInner A (M.G H)
  set c : ℝ := frobInner H (M.G H)
  have hquad : ∀ t : ℝ, 0 ≤ a + 2 * b * t + c * (t * t) := by
    intro t
    have hpsd := M.psd (A + t • H)
    have hexp :
        frobInner (A + t • H) (M.G (A + t • H)) =
          a + 2 * b * t + c * (t * t) := by
      rw [M.map_add, M.map_smul]
      rw [frobInner_add_left, frobInner_add_right, frobInner_add_right]
      rw [frobInner_smul_left, frobInner_smul_left, frobInner_smul_right, frobInner_smul_right]
      have hsym : frobInner H (M.G A) = b := (M.symm H A).trans rfl
      rw [hsym]
      ring
    linarith [hpsd, hexp]
  have hc_nonneg : 0 ≤ c := M.psd H
  by_cases hc : c = 0
  · have hb : b = 0 := by
      by_contra hb0
      have hneg := hquad (-(a + 1) / (2 * b))
      have hcalc : a + 2 * b * (-(a + 1) / (2 * b)) + c * ((-(a + 1) / (2 * b)) * (-(a + 1) / (2 * b))) = -1 := by
        rw [hc]
        field_simp [hb0]
        ring
      have h1 : (0 : ℝ) ≤ -1 := hcalc ▸ hneg
      norm_num at h1
    rw [hc, hb]
    norm_num
  · have hmin := hquad (-b / c)
    have hnum : (a + 2 * b * (-b / c) + c * ((-b / c) * (-b / c))) * c = a * c - b * b := by
      field_simp [hc]
      ring
    have hprod : 0 ≤ (a + 2 * b * (-b / c) + c * ((-b / c) * (-b / c))) * c :=
      mul_nonneg hmin hc_nonneg
    have hprod2 : 0 ≤ a * c - b * b := hnum ▸ hprod
    have hsym : frobInner H (M.G A) = b := M.symm H A
    rw [hsym]
    exact hprod2

/-- Total noncommutative super-metriplectic time derivative
`dF/dt = {F, H}_R + (F, S)_{M, H}` on Nambu matrices. -/
def matrixMetriplecticDeriv {n : ℕ} (R : NambuMat n) (M : SymmetricPsdMetric n)
    (H gradS gradF : NambuMat n) : ℝ :=
  liePoisson R gradF H + morrisonMetric M H gradF gradS

/-- **First Law (Cranked Routhian Conservation)**: For `H' = routhian H Jx ω`,
the closed metriplectic evolution strictly conserves `H'` (`dH'/dt = 0`). -/
theorem matrix_metriplectic_routhian_conservation {n : ℕ}
    (R : NambuMat n) (M : SymmetricPsdMetric n)
    (H_mat : NambuMat n) (Jx : Matrix (Fin n) (Fin n) ℝ) (ω : ℝ) (gradS : NambuMat n) :
    matrixMetriplecticDeriv R M (routhian H_mat Jx ω) gradS (routhian H_mat Jx ω) = 0 := by
  unfold matrixMetriplecticDeriv
  rw [liePoisson_self_eq_zero, morrisonMetric_degeneracy_left, add_zero]

/-- **Second Law (H-Theorem / Non-Negative Entropy Production)**: When `gradS` commutes
with `R` (`[R, gradS] = 0`, Casimir condition), entropy production is non-negative
(`0 ≤ dS/dt`) under cranked Routhian evolution. -/
theorem matrix_metriplectic_entropy_production_nonneg {n : ℕ}
    {R gradS : NambuMat n} (M : SymmetricPsdMetric n)
    (H_mat : NambuMat n) (Jx : Matrix (Fin n) (Fin n) ℝ) (ω : ℝ)
    (hcomm : R * gradS = gradS * R) :
    0 ≤ matrixMetriplecticDeriv R M (routhian H_mat Jx ω) gradS gradS := by
  unfold matrixMetriplecticDeriv
  rw [liePoisson_eq_zero_of_comm_left hcomm (routhian H_mat Jx ω), zero_add]
  exact morrisonMetric_psd M (routhian H_mat Jx ω) gradS

/-- **Open-System Radiative / Tunneling Decay Law**: Adding an external loss width
`0 ≤ Γ_open` yields monotonic Routhian dissipation `dH'/dt - Γ_open ≤ 0`. -/
theorem matrix_open_metriplectic_dissipation {n : ℕ}
    (R : NambuMat n) (M : SymmetricPsdMetric n)
    (H_mat : NambuMat n) (Jx : Matrix (Fin n) (Fin n) ℝ) (ω : ℝ) (gradS : NambuMat n)
    (Γ_open : ℝ) (hΓ : 0 ≤ Γ_open) :
    matrixMetriplecticDeriv R M (routhian H_mat Jx ω) gradS (routhian H_mat Jx ω) - Γ_open ≤ 0 := by
  rw [matrix_metriplectic_routhian_conservation, zero_sub]
  exact neg_nonpos.mpr hΓ

/-- Concrete instantiation of the First Law on the Frobenius super-metric. -/
theorem frobenius_metriplectic_routhian_conservation {n : ℕ}
    (R H_mat gradS : NambuMat n) (Jx : Matrix (Fin n) (Fin n) ℝ) (ω : ℝ) :
    matrixMetriplecticDeriv R (frobeniusMetric n) (routhian H_mat Jx ω) gradS
      (routhian H_mat Jx ω) = 0 :=
  matrix_metriplectic_routhian_conservation R (frobeniusMetric n) H_mat Jx ω gradS

/-- Concrete instantiation of the Second Law on the Frobenius super-metric. -/
theorem frobenius_metriplectic_entropy_nonneg {n : ℕ}
    {R gradS : NambuMat n} (H_mat : NambuMat n) (Jx : Matrix (Fin n) (Fin n) ℝ) (ω : ℝ)
    (hcomm : R * gradS = gradS * R) :
    0 ≤ matrixMetriplecticDeriv R (frobeniusMetric n) (routhian H_mat Jx ω) gradS gradS :=
  matrix_metriplectic_entropy_production_nonneg (frobeniusMetric n) H_mat Jx ω hcomm

end InfoGeometry.SuperGrassmannian
