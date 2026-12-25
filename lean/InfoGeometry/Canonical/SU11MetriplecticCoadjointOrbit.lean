/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Matrix.Basic
import InfoGeometry.Algebra.FiniteSpinAlgebra
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Complex.Basic

set_option linter.unusedSectionVars false

open Complex Matrix

namespace InfoGeometry.Canonical.SU11MetriplecticCoadjointOrbit

/-- 1. Matrix basis for su*(1,1) dual Lie algebra over M₂(ℂ) -/
def u1_star : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
def u2_star : Matrix (Fin 2) (Fin 2) ℂ := !![0, I; I, 0]
def u3_star : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]

/-- Component functions of the moment map in the basis `(u1_star,u2_star,u3_star)`.
The signs and order are fixed by the matrix formula in Equation (88). -/
noncomputable def J1 (rho : ℝ) (z : ℂ) : ℂ :=
  (rho : ℂ) * (1 + (normSq z : ℂ)) / (1 - (normSq z : ℂ))

noncomputable def J2 (rho : ℝ) (z : ℂ) : ℂ :=
  I * (rho : ℂ) * (star z - z) / (1 - (normSq z : ℂ))

noncomputable def J3 (rho : ℝ) (z : ℂ) : ℂ :=
  - (rho : ℂ) * (z + star z) / (1 - (normSq z : ℂ))

/-- Matrix representative of the moment map as the linear combination of the
stated dual basis, rather than a matrix whose off-diagonal entries are mistaken
for the real basis coordinates. -/
noncomputable def momentMap (rho : ℝ) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  J1 rho z • u1_star + J2 rho z • u2_star + J3 rho z • u3_star

/-- Explicit entries of the dual-basis moment map (Barbaresco 2025, Eq. 88). -/
theorem momentMap_matrix_formula (rho : ℝ) (z : ℂ) :
    momentMap rho z =
      !![J1 rho z, -2 * (rho : ℂ) * star z / (1 - (normSq z : ℂ));
        2 * (rho : ℂ) * z / (1 - (normSq z : ℂ)), -J1 rho z] := by
  have hIterm :
      I * (rho : ℂ) * ((starRingEnd ℂ) z - z) / (1 - (normSq z : ℂ)) * I =
        -(rho : ℂ) * ((starRingEnd ℂ) z - z) / (1 - (normSq z : ℂ)) := by
    calc
      I * (rho : ℂ) * ((starRingEnd ℂ) z - z) / (1 - (normSq z : ℂ)) * I
          = I ^ 2 * ((rho : ℂ) * ((starRingEnd ℂ) z - z) / (1 - (normSq z : ℂ)) ) := by ring
      _ = -(rho : ℂ) * ((starRingEnd ℂ) z - z) / (1 - (normSq z : ℂ)) := by
        rw [I_sq]
        ring
  ext i j
  fin_cases i <;> fin_cases j
  · simp [momentMap, J1, J2, J3, u1_star, u2_star, u3_star]
  · simp [momentMap, J1, J2, J3, u1_star, u2_star, u3_star]
    rw [hIterm]
    ring
  · simp [momentMap, J1, J2, J3, u1_star, u2_star, u3_star]
    rw [hIterm]
    ring
  · simp [momentMap, J1, J2, J3, u1_star, u2_star, u3_star]

/-! ## Quadratic identity for the trace-zero matrix family -/

/-- The trace-zero complex `2 × 2` matrix family parameterized by a real scalar and a
complex scalar.  Its entries satisfy the defining linear pattern used in the paper's
finite-dimensional matrix calculation. -/
def su11Generator (r : ℝ) (η : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![I * (r : ℂ), η; star η, -(I * (r : ℂ))]

/-- The square of `su11Generator` is scalar, with scalar equal to the associated quadratic
form `Complex.normSq η - r²`. -/
theorem su11Generator_sq (r : ℝ) (η : ℂ) :
    su11Generator r η * su11Generator r η =
      ((Complex.normSq η - r ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hnorm : star η * η = (Complex.normSq η : ℂ) :=
    Complex.normSq_eq_conj_mul_self.symm
  have hnorm' : η * star η = (Complex.normSq η : ℂ) := by
    rw [mul_comm, hnorm]
  have hIprod : I * (r : ℂ) * (I * (r : ℂ)) = -((r : ℂ) ^ 2) := by
    calc I * (r : ℂ) * (I * (r : ℂ)) = I ^ 2 * (r : ℂ) ^ 2 := by ring
      _ = -((r : ℂ) ^ 2) := by rw [Complex.I_sq]; ring
  ext i j
  fin_cases i <;> fin_cases j
  · simp [su11Generator, Matrix.mul_apply, Fin.sum_univ_two]
    change I * (r : ℂ) * (I * (r : ℂ)) + η * star η = _
    rw [hIprod, hnorm']
    ring
  · simp [su11Generator, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · simp [su11Generator, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · simp [su11Generator, Matrix.mul_apply, Fin.sum_univ_two]
    change star η * η + I * (r : ℂ) * (I * (r : ℂ)) = _
    rw [hnorm, hIprod]
    ring

/-- On the null locus of the quadratic form, the matrix family is square-zero. -/
theorem su11Generator_sq_eq_zero_of_null (r : ℝ) (η : ℂ)
    (h : Complex.normSq η = r ^ 2) :
    su11Generator r η * su11Generator r η = 0 := by
  rw [su11Generator_sq, h, sub_self, Complex.ofReal_zero, zero_smul]

/-- The quadratic null equation is equivalent to square-zero for this matrix family.
The converse follows by reading the `(0,0)` entry of the scalar-matrix identity. -/
theorem su11Generator_sq_eq_zero_iff (r : ℝ) (η : ℂ) :
    su11Generator r η * su11Generator r η = 0 ↔ Complex.normSq η = r ^ 2 := by
  rw [su11Generator_sq]
  constructor
  · intro h
    have h00 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 0 0) h
    have hscalar : ((Complex.normSq η - r ^ 2 : ℝ) : ℂ) = 0 := by
      simpa [Matrix.smul_apply] using h00
    exact sub_eq_zero.mp (Complex.ofReal_eq_zero.mp hscalar)
  · intro h
    rw [h, sub_self, Complex.ofReal_zero, zero_smul]

/-- Nonzero parameters give a nonzero member of the null-square cone. -/
theorem su11Generator_ne_zero_of_parameters_ne_zero (r : ℝ) (η : ℂ)
    (h : r ≠ 0 ∨ η ≠ 0) : su11Generator r η ≠ 0 := by
  intro hzero
  rcases h with hr | hη
  · have h00 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 0 0) hzero
    have hentry : Complex.I * (r : ℂ) = 0 := by simpa [su11Generator] using h00
    have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
    exact hrC ((mul_eq_zero.mp hentry).resolve_left Complex.I_ne_zero)
  · have h01 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 0 1) hzero
    have hentry : η = 0 := by simpa [su11Generator] using h01
    exact hη hentry

/-- Exact order-two nilpotence on the nonzero null cone: the square vanishes,
while the matrix itself does not. The origin is excluded explicitly. -/
theorem su11Generator_nilpotency_order_two_of_null (r : ℝ) (η : ℂ)
    (hnull : Complex.normSq η = r ^ 2) (hne : r ≠ 0 ∨ η ≠ 0) :
    su11Generator r η * su11Generator r η = 0 ∧ su11Generator r η ≠ 0 :=
  ⟨su11Generator_sq_eq_zero_of_null r η hnull,
    su11Generator_ne_zero_of_parameters_ne_zero r η hne⟩

/-- The open region where the off-diagonal norm dominates the real parameter. -/
def su11SpacelikeRegion : Set (ℝ × ℂ) :=
  {p | 0 < Complex.normSq p.2 - p.1 ^ 2}

/-- The positive region of `normSq η - r²` is not convex: the two points `(0,1)` and
`(0,-1)` lie in it, while their midpoint does not. -/
theorem su11SpacelikeRegion_not_convex : ¬ Convex ℝ su11SpacelikeRegion := by
  intro hconv
  have hp : (0, (1 : ℂ)) ∈ su11SpacelikeRegion := by
    norm_num [su11SpacelikeRegion, Complex.normSq]
  have hq : (0, (-1 : ℂ)) ∈ su11SpacelikeRegion := by
    norm_num [su11SpacelikeRegion, Complex.normSq]
  have hmid : midpoint ℝ (0, (1 : ℂ)) (0, (-1 : ℂ)) ∈ su11SpacelikeRegion :=
    hconv.midpoint_mem hp hq
  norm_num [midpoint, AffineMap.lineMap, su11SpacelikeRegion, Complex.normSq] at hmid

/-- The open quadratic region `r² > |η|²` is equivalently the Lorentz cone
`‖η‖ < r`; this is the convex component containing positive `r`. -/
def su11EllipticRegion : Set (ℝ × ℂ) :=
  {p | ‖p.2‖ < p.1}

/-- Convexity of the positive component of the quadratic cone.  This proves the
convexity claim for the corrected algebraic region; it does not assert convergence
of any improper integral. -/
theorem su11EllipticRegion_convex : Convex ℝ su11EllipticRegion := by
  intro p hp q hq a b ha hb hab
  change ‖a • p.2 + b • q.2‖ < a * p.1 + b * q.1
  have hnorm : ‖a • p.2 + b • q.2‖ ≤ a * ‖p.2‖ + b * ‖q.2‖ := by
    calc
      ‖a • p.2 + b • q.2‖ ≤ ‖a • p.2‖ + ‖b • q.2‖ := norm_add_le _ _
      _ = a * ‖p.2‖ + b * ‖q.2‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha,
          norm_smul, Real.norm_eq_abs, abs_of_nonneg hb]
  have hp' : ‖p.2‖ < p.1 := hp
  have hq' : ‖q.2‖ < q.1 := hq
  have hweighted : a * ‖p.2‖ + b * ‖q.2‖ < a * p.1 + b * q.1 := by
    by_cases ha0 : a = 0
    · subst a
      have hb1 : b = 1 := by linarith
      simpa [hb1] using mul_lt_mul_of_pos_left hq' (by linarith : 0 < b)
    · have haPos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have hfirst : a * ‖p.2‖ < a * p.1 := mul_lt_mul_of_pos_left hp' haPos
      have hsecond : b * ‖q.2‖ ≤ b * q.1 := mul_le_mul_of_nonneg_left hq'.le hb
      linarith
  exact lt_of_le_of_lt hnorm hweighted

/-- 🏆 THEOREM 1: Casimir Invariant Hyperboloid Relation J₁² - J₂² - J₃² = ρ²
    Proves that the moment map images lie on the SU(1,1) hyperboloid of coadjoint orbits. -/
theorem casimir_hyperboloid_identity (rho : ℝ) (z : ℂ) (hz : normSq z ≠ 1) :
    (J1 rho z)^2 - (J2 rho z)^2 - (J3 rho z)^2 = (rho : ℂ)^2 := by
  dsimp [J1, J2, J3]
  have h_denom : 1 - (normSq z : ℂ) ≠ 0 := by
    intro h
    have h_eq : (normSq z : ℂ) = 1 := by
      calc (normSq z : ℂ) = 1 - (1 - (normSq z : ℂ)) := by ring
        _ = 1 - 0 := by rw [h]
        _ = 1 := by ring
    have h_real : normSq z = 1 := by exact_mod_cast h_eq
    exact hz h_real
  have h_mul : z * (starRingEnd ℂ) z = (normSq z : ℂ) := by
    rw [mul_comm]
    exact normSq_eq_conj_mul_self.symm
  have h_sub : (z + (starRingEnd ℂ) z)^2 - (z - (starRingEnd ℂ) z)^2 = 4 * (normSq z : ℂ) := by
    calc (z + (starRingEnd ℂ) z)^2 - (z - (starRingEnd ℂ) z)^2
      _ = 4 * (z * (starRingEnd ℂ) z) := by ring
      _ = 4 * (normSq z : ℂ) := by rw [h_mul]
  have h_num : (1 + (normSq z : ℂ))^2 + (z - (starRingEnd ℂ) z)^2 - (z + (starRingEnd ℂ) z)^2 = (1 - (normSq z : ℂ))^2 := by
    calc (1 + (normSq z : ℂ))^2 + (z - (starRingEnd ℂ) z)^2 - (z + (starRingEnd ℂ) z)^2
      _ = (1 + (normSq z : ℂ))^2 - ((z + (starRingEnd ℂ) z)^2 - (z - (starRingEnd ℂ) z)^2) := by ring
      _ = (1 + (normSq z : ℂ))^2 - 4 * (normSq z : ℂ) := by rw [h_sub]
      _ = (1 - (normSq z : ℂ))^2 := by ring
  have h_num' : (1 + (normSq z : ℂ))^2 - (-1) * ((starRingEnd ℂ) z - z)^2 -
      (z + (starRingEnd ℂ) z)^2 = (1 - (normSq z : ℂ))^2 := by
    calc
      (1 + (normSq z : ℂ))^2 - (-1) * ((starRingEnd ℂ) z - z)^2 -
          (z + (starRingEnd ℂ) z)^2
        = (1 + (normSq z : ℂ))^2 + (z - (starRingEnd ℂ) z)^2 -
            (z + (starRingEnd ℂ) z)^2 := by ring
      _ = (1 - (normSq z : ℂ))^2 := h_num
  field_simp [h_denom]
  rw [I_sq, h_num']

/-! ## Real coordinates of the disk moment map -/

/-- The three real coordinates of the disk moment map, in the order used by
`casimir_hyperboloid_identity`. The open-disk hypothesis is supplied to the
theorems below so the denominator is proved nonzero where it is used. -/
noncomputable def realMomentCoordinate (rho : ℝ) (z : ℂ) : Fin 3 → ℝ := fun i =>
  if i.val = 0 then rho * (1 + normSq z) / (1 - normSq z)
  else if i.val = 1 then 2 * rho * z.im / (1 - normSq z)
  else -(2 * rho * z.re) / (1 - normSq z)

/-- The zeroth real moment coordinate is strictly positive on the open unit disk
when the scale parameter is positive. -/
theorem realMomentCoordinate_zero_pos (rho : ℝ) (z : ℂ)
    (hrho : 0 < rho) (hz : normSq z < 1) :
    realMomentCoordinate rho z 0 > 0 := by
  have hnorm : 0 ≤ normSq z := Complex.normSq_nonneg z
  have hden : 0 < 1 - normSq z := by linarith
  simpa [realMomentCoordinate] using
    (div_pos (mul_pos hrho (by linarith : 0 < 1 + normSq z)) hden)

/-- The first real moment coordinate has lower bound `rho` on the open disk. -/
theorem realMomentCoordinate_zero_ge_scale (rho : ℝ) (z : ℂ)
    (hrho : 0 < rho) (hz : normSq z < 1) :
    rho ≤ realMomentCoordinate rho z 0 := by
  have hnorm : 0 ≤ normSq z := Complex.normSq_nonneg z
  have hden : 0 < 1 - normSq z := by linarith
  have hdiff :
      rho * (1 + normSq z) / (1 - normSq z) - rho =
        (2 * rho * normSq z) / (1 - normSq z) := by
    field_simp [hden.ne']
    ring
  have hnonneg : 0 ≤ (2 * rho * normSq z) / (1 - normSq z) :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hrho.le) hnorm) hden.le
  simpa [realMomentCoordinate] using (sub_nonneg.mp (by rw [hdiff]; exact hnonneg))

/-- The real-coordinate moment map lies on its quadratic hyperboloid. -/
theorem realMomentCoordinate_hyperboloid (rho : ℝ) (z : ℂ)
    (hz : normSq z ≠ 1) :
    (realMomentCoordinate rho z 0) ^ 2 -
      (realMomentCoordinate rho z 1) ^ 2 -
      (realMomentCoordinate rho z 2) ^ 2 = rho ^ 2 := by
  have hden : 1 - normSq z ≠ 0 := by
    intro h
    apply hz
    linarith
  have hcoords : normSq z = z.re ^ 2 + z.im ^ 2 := by
    simp [Complex.normSq]
    ring
  have hden' : 1 - (z.re ^ 2 + z.im ^ 2) ≠ 0 := by
    rw [← hcoords]
    exact hden
  simp only [realMomentCoordinate]
  split_ifs <;> norm_num at *
  rw [hcoords]
  field_simp [hden']
  ring

/-- On the open unit disk, positive scale selects the positive sheet of the
quadratic surface, stated directly in real coordinates. -/
theorem realMomentCoordinate_positive_sheet (rho : ℝ) (z : ℂ)
    (hrho : 0 < rho) (hz : normSq z < 1) :
    0 < realMomentCoordinate rho z 0 ∧
      rho ≤ realMomentCoordinate rho z 0 ∧
      (realMomentCoordinate rho z 0) ^ 2 -
        (realMomentCoordinate rho z 1) ^ 2 -
        (realMomentCoordinate rho z 2) ^ 2 = rho ^ 2 := by
  exact ⟨realMomentCoordinate_zero_pos rho z hrho hz,
    realMomentCoordinate_zero_ge_scale rho z hrho hz,
    realMomentCoordinate_hyperboloid rho z (ne_of_lt hz)⟩

/-- 4. Poincaré Disk Poisson Bracket {f, H} on Symplectic Leaves -/
noncomputable def poincarePoissonBracket (rho : ℝ) (df_dz df_dzc dH_dz dH_dzc : ℂ) : ℂ :=
  (1 / (2 * I * (rho : ℂ))) * (df_dz * dH_dzc - df_dzc * dH_dz)

/-- 🏆 THEOREM 2: Skew-Symmetry of the Poincaré Poisson Bracket
    {f, H} = - {H, f} along the symplectic leaves of invariant entropy. -/
theorem poincarePoissonBracket_skew (rho : ℝ) (df_dz df_dzc dH_dz dH_dzc : ℂ) :
    poincarePoissonBracket rho df_dz df_dzc dH_dz dH_dzc =
    - poincarePoissonBracket rho dH_dz dH_dzc df_dz df_dzc := by
  dsimp [poincarePoissonBracket]
  ring

/-- 🏆 THEOREM 3: Vanishing Self-Poisson Bracket {f, f} = 0 -/
theorem poincarePoissonBracket_self (rho : ℝ) (df_dz df_dzc : ℂ) :
    poincarePoissonBracket rho df_dz df_dzc df_dz df_dzc = 0 := by
  dsimp [poincarePoissonBracket]
  ring

end InfoGeometry.Canonical.SU11MetriplecticCoadjointOrbit
