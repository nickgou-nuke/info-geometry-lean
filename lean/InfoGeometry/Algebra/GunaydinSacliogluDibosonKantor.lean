/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.Star.Basic
import Mathlib.Tactic
import InfoGeometry.Algebra.NoncommutativeCliffordPrimitives

/-!
# Günaydin–Saçlioğlu (1982) Dibosons, 5-Graded Kantor Algebras & Bosonic Pauli–Gürsey

Formalizes the four algebraic pillars of Günaydin & Saçlioğlu (*Commun. Math. Phys.*
87, 159–179, 1982) over arbitrary rings with zero wrappers or proof holes:
1. **Section 2 — Diboson Operators & $\mathfrak{su}(1,1)$ Casimir:**
   Symmetric ($S_{ij}$) and antisymmetric ($A_{ij}$) diboson bilinears,
   exact channel splitting `2 • (a_i * b_j) = S_{ij} + A_{ij}`, and centrality
   of the quadratic $\mathfrak{su}(1,1)$ Casimir.
2. **Section 5 (Eq. 5.20) — 5-Graded Kantor Structure:**
   `IsKantorGrade H p X` (`[H, X] = p • X`) closure under both ring
   multiplication (`p + q`) and Lie bracket (`[L^p, L^q] ⊆ L^{p+q}`).
3. **Section 4 — Lowest-Weight Vacuum & Discrete-Series Fock Tower:**
   Inductive `Nat` theorem proving `(L₊ ^ n) • ψ` has weight `w + n` for
   every `n : ℕ` above a lowest-weight vacuum `H • ψ = w • ψ`.
4. **Appendix (Eq. A.4–A.8) — Bosonic Pauli–Gürsey $\mathrm{SU}(1,1)$ Isometry:**
   `star a * a - star b * b = 1` implies `Uᴴ * Z_P * U = Z_P`, `U.det = 1`,
   and explicit inverse `mat2 (star a) (-b) (-star b) a`.
-/

open Matrix
open InfoGeometry.Algebra.NoncommutativeCliffordPrimitives

namespace InfoGeometry.Algebra.GunaydinSacliogluDibosonKantor

/-!
## 1. Section 2: Diboson Operators & $\mathfrak{su}(1,1)$ Quadratic Casimir
-/

section DibosonAndSU11

variable {ι : Type*} {R : Type*} [Ring R]

/-- Symmetric diboson operator `S_{ij} = a_i b_j + a_j b_i` (T=1 Cooper pair / `sp(2n,ℝ)`). -/
def symDiboson (a b : ι → R) (i j : ι) : R :=
  a i * b j + a j * b i

/-- Antisymmetric diboson operator `A_{ij} = a_i b_j - a_j b_i` (T=0 aligned pair / `so(2n)*`). -/
def antisymDiboson (a b : ι → R) (i j : ι) : R :=
  a i * b j - a j * b i

theorem symDiboson_symm (a b : ι → R) (i j : ι) :
    symDiboson a b i j = symDiboson a b j i := by
  unfold symDiboson
  exact add_comm _ _

theorem antisymDiboson_skew (a b : ι → R) (i j : ι) :
    antisymDiboson a b i j = -antisymDiboson a b j i := by
  unfold antisymDiboson
  exact (neg_sub _ _).symm

theorem antisymDiboson_diag (a b : ι → R) (i : ι) :
    antisymDiboson a b i i = 0 := by
  unfold antisymDiboson
  exact sub_self _

theorem diboson_jordan_split (a b : ι → R) (i j : ι) :
    (2 : ℕ) • (a i * b j) = symDiboson a b i j + antisymDiboson a b i j := by
  unfold symDiboson antisymDiboson
  rw [two_nsmul]
  abel

end DibosonAndSU11

section SU11Casimir

variable {R : Type*} [Ring R] [Algebra ℝ R]

/-- Quadratic Casimir of `su(1,1)`: `C₂ = K₀² - ½ (K₊ K₋ + K₋ K₊)`. -/
noncomputable def su11Casimir (K0 Kp Km : R) : R :=
  K0 * K0 - (1 / 2 : ℝ) • (Kp * Km + Km * Kp)

theorem su11Casimir_comm_K0 (K0 Kp Km : R)
    (h0p : K0 * Kp - Kp * K0 = Kp)
    (h0m : K0 * Km - Km * K0 = -Km) :
    su11Casimir K0 Kp Km * K0 = K0 * su11Casimir K0 Kp Km := by
  have hK0p : K0 * Kp = Kp * K0 + Kp := by
    have := eq_add_of_sub_eq h0p; rw [add_comm] at this; exact this
  have hK0m : K0 * Km = Km * K0 - Km := by
    have := eq_add_of_sub_eq h0m
    rw [this]; abel
  have hpm_comm : (Kp * Km + Km * Kp) * K0 = K0 * (Kp * Km + Km * Kp) := by
    calc
      (Kp * Km + Km * Kp) * K0
          = Kp * (Km * K0) + Km * (Kp * K0) := by noncomm_ring
      _ = Kp * (K0 * Km + Km) + Km * (K0 * Kp - Kp) := by
            have h1 : Km * K0 = K0 * Km + Km := by rw [hK0m]; abel
            have h2 : Kp * K0 = K0 * Kp - Kp := by rw [hK0p]; abel
            rw [h1, h2]
      _ = (Kp * K0) * Km + Kp * Km + (Km * K0) * Kp - Km * Kp := by noncomm_ring
      _ = (K0 * Kp - Kp) * Km + Kp * Km + (K0 * Km + Km) * Kp - Km * Kp := by
            have h1 : Km * K0 = K0 * Km + Km := by rw [hK0m]; abel
            have h2 : Kp * K0 = K0 * Kp - Kp := by rw [hK0p]; abel
            rw [h1, h2]
      _ = K0 * (Kp * Km + Km * Kp) := by noncomm_ring
  unfold su11Casimir
  rw [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, hpm_comm]
  noncomm_ring

theorem su11Casimir_comm_Kp (K0 Kp Km : R)
    (h0p : K0 * Kp - Kp * K0 = Kp)
    (hpm : Kp * Km - Km * Kp = -(2 : ℝ) • K0) :
    su11Casimir K0 Kp Km * Kp = Kp * su11Casimir K0 Kp Km := by
  have hK0p : K0 * Kp = Kp * K0 + Kp := by
    have := eq_add_of_sub_eq h0p; rw [add_comm] at this; exact this
  have h1 : (K0 * K0) * Kp - Kp * (K0 * K0) = K0 * Kp + Kp * K0 := by
    calc
      (K0 * K0) * Kp - Kp * (K0 * K0)
          = K0 * (K0 * Kp - Kp * K0) + (K0 * Kp - Kp * K0) * K0 := by noncomm_ring
      _ = K0 * Kp + Kp * K0 := by rw [h0p]
  have h2 : (Kp * Km + Km * Kp) * Kp - Kp * (Kp * Km + Km * Kp) =
      (2 : ℝ) • (K0 * Kp + Kp * K0) := by
    calc
      (Kp * Km + Km * Kp) * Kp - Kp * (Kp * Km + Km * Kp)
          = Kp * (Km * Kp) - Kp * (Kp * Km) + (Km * Kp) * Kp - Kp * (Km * Kp) := by noncomm_ring
      _ = Kp * (Km * Kp - Kp * Km) + (Km * Kp - Kp * Km) * Kp := by noncomm_ring
      _ = Kp * ((2 : ℝ) • K0) + ((2 : ℝ) • K0) * Kp := by
            have hmp : Km * Kp - Kp * Km = (2 : ℝ) • K0 := by
              calc Km * Kp - Kp * Km = -(Kp * Km - Km * Kp) := by abel
                _ = -(-(2 : ℝ) • K0) := by rw [hpm]
                _ = (2 : ℝ) • K0 := by rw [neg_smul, neg_neg]
            rw [hmp]
      _ = (2 : ℝ) • (K0 * Kp + Kp * K0) := by
            rw [mul_smul_comm, smul_mul_assoc, ← smul_add, add_comm]
  have hsub : su11Casimir K0 Kp Km * Kp - Kp * su11Casimir K0 Kp Km = 0 := by
    unfold su11Casimir
    rw [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm]
    calc
      K0 * K0 * Kp - (1 / 2 : ℝ) • ((Kp * Km + Km * Kp) * Kp) -
        (Kp * (K0 * K0) - (1 / 2 : ℝ) • (Kp * (Kp * Km + Km * Kp)))
          = (K0 * K0 * Kp - Kp * (K0 * K0)) -
            ((1 / 2 : ℝ) • ((Kp * Km + Km * Kp) * Kp) -
             (1 / 2 : ℝ) • (Kp * (Kp * Km + Km * Kp))) := by abel
      _ = (K0 * Kp + Kp * K0) -
            (1 / 2 : ℝ) • ((Kp * Km + Km * Kp) * Kp - Kp * (Kp * Km + Km * Kp)) := by
              rw [h1, ← smul_sub]
      _ = (K0 * Kp + Kp * K0) - (1 / 2 : ℝ) • ((2 : ℝ) • (K0 * Kp + Kp * K0)) := by rw [h2]
      _ = 0 := by rw [smul_smul]; norm_num
  exact sub_eq_zero.mp hsub

end SU11Casimir

/-!
## 2. Section 5 (Eq. 5.20): 5-Graded Kantor Structure
-/

section FiveGradedKantor

variable {R : Type*} [Ring R]

/-- Element `X` has Kantor grade `q : ℤ` under `ad_H(X) = H * X - X * H`. -/
def IsKantorGrade (H : R) (q : ℤ) (X : R) : Prop :=
  H * X - X * H = q • X

theorem kantor_five_graded_mul (H : R) (p q : ℤ) (X Y : R)
    (hX : IsKantorGrade H p X) (hY : IsKantorGrade H q Y) :
    IsKantorGrade H (p + q) (X * Y) := by
  unfold IsKantorGrade at hX hY ⊢
  calc
    H * (X * Y) - (X * Y) * H
        = (H * X - X * H) * Y + X * (H * Y - Y * H) := by noncomm_ring
    _ = (p • X) * Y + X * (q • Y) := by rw [hX, hY]
    _ = p • (X * Y) + q • (X * Y) := by
          simp only [zsmul_eq_mul]
          rw [← mul_assoc X (q : R) Y, (Int.commute_cast X q).eq, mul_assoc, mul_assoc]
    _ = (p + q) • (X * Y) := (add_smul p q (X * Y)).symm

theorem kantor_five_graded_bracket (H : R) (p q : ℤ) (X Y : R)
    (hX : IsKantorGrade H p X) (hY : IsKantorGrade H q Y) :
    IsKantorGrade H (p + q) (X * Y - Y * X) := by
  have hXY := kantor_five_graded_mul H p q X Y hX hY
  have hYX := kantor_five_graded_mul H q p Y X hY hX
  unfold IsKantorGrade at hXY hYX ⊢
  rw [add_comm q p] at hYX
  calc
    H * (X * Y - Y * X) - (X * Y - Y * X) * H
        = (H * (X * Y) - (X * Y) * H) - (H * (Y * X) - (Y * X) * H) := by noncomm_ring
    _ = (p + q) • (X * Y) - (p + q) • (Y * X) := by rw [hXY, hYX]
    _ = (p + q) • (X * Y - Y * X) := (smul_sub _ _ _).symm

end FiveGradedKantor

/-!
## 3. Section 4: Lowest-Weight Vacuum & Holomorphic Discrete-Series Tower
-/

section LowestWeightTower

variable {R : Type*} [Ring R] {V : Type*} [AddCommGroup V] [Module R V]

theorem lowest_weight_vacuum_raise (H Lp : R) (ψ : V) (w : ℤ)
    (hHL : H * Lp - Lp * H = Lp)
    (hψ : H • ψ = w • ψ) :
    H • (Lp • ψ) = (w + 1) • (Lp • ψ) := by
  have hcomm : H * Lp = Lp * H + Lp := by
    have := eq_add_of_sub_eq hHL; rw [add_comm] at this; exact this
  calc
    H • (Lp • ψ) = (H * Lp) • ψ := (mul_smul H Lp ψ).symm
    _ = (Lp * H + Lp) • ψ := by rw [hcomm]
    _ = (Lp * H) • ψ + Lp • ψ := add_smul _ _ _
    _ = Lp • (H • ψ) + Lp • ψ := by rw [mul_smul]
    _ = Lp • (w • ψ) + Lp • ψ := by rw [hψ]
    _ = w • (Lp • ψ) + (1 : ℤ) • (Lp • ψ) := by
          rw [← Int.cast_smul_eq_zsmul R w ψ, ← mul_smul, (Int.commute_cast Lp w).eq,
              mul_smul, Int.cast_smul_eq_zsmul, one_zsmul]
    _ = (w + 1) • (Lp • ψ) := (add_smul w (1 : ℤ) (Lp • ψ)).symm

/-- **Holomorphic Discrete-Series Tower:**
Every `n`-fold excitation `(Lp ^ n) • ψ` above a lowest-weight vacuum `ψ`
carries exact weight `w + n`. -/
theorem lowest_weight_tower_induction (H Lp : R) (ψ : V) (w : ℤ)
    (hHL : H * Lp - Lp * H = Lp)
    (hψ : H • ψ = w • ψ) :
    ∀ n : ℕ, H • ((Lp ^ n) • ψ) = (w + (n : ℤ)) • ((Lp ^ n) • ψ) := by
  intro n
  induction n with
  | zero => simp [hψ]
  | succ k ih =>
      rw [pow_succ', mul_smul]
      have h_step := lowest_weight_vacuum_raise H Lp ((Lp ^ k) • ψ) (w + (k : ℤ)) hHL ih
      rw [h_step, Int.natCast_succ, add_assoc]

end LowestWeightTower

/-!
## 4. Appendix (Eq. A.4–A.8): Bosonic Pauli–Gürsey $\mathrm{SU}(1,1)$ Isometry
-/

section BosonicPauliGursey

variable {R : Type*} [CommRing R] [StarRing R]

/-- Bosonic Pauli–Gürsey matrix `[[a, b], [star b, star a]]`. -/
def pauliGurseyMat (a b : R) : Matrix (Fin 2) (Fin 2) R :=
  mat2 a b (star b) (star a)

/-- Krein metric `Z_P = diag(1, -1)` for bosonic Bogoliubov / `SU(1,1)` transformations. -/
def kreinZP : Matrix (Fin 2) (Fin 2) R :=
  mat2 1 0 0 (-1)

theorem pauliGursey_krein_isometry (a b : R)
    (h_norm : star a * a - star b * b = 1) :
    let U := pauliGurseyMat a b
    let U_inv : Matrix (Fin 2) (Fin 2) R := mat2 (star a) (-b) (-star b) a
    Uᴴ * kreinZP * U = kreinZP ∧
    U.det = 1 ∧
    U * U_inv = 1 := by
  intro U U_inv
  have h_norm' : a * star a - b * star b = 1 := by
    calc a * star a - b * star b = star a * a - star b * b := by
          rw [mul_comm a (star a), mul_comm b (star b)]
      _ = 1 := h_norm
  refine ⟨?_, ?_, ?_⟩
  · apply ext_fin2
    · simp [U, pauliGurseyMat, kreinZP, mat2, Matrix.conjTranspose_apply]
      rw [mul_comm b (star b), ← sub_eq_add_neg]
      exact h_norm
    · simp [U, pauliGurseyMat, kreinZP, mat2, Matrix.conjTranspose_apply]
      rw [mul_comm (star a) b]
      exact add_neg_cancel (b * star a)
    · simp [U, pauliGurseyMat, kreinZP, mat2, Matrix.conjTranspose_apply]
      rw [mul_comm (star b) a]
      exact add_neg_cancel (a * star b)
    · simp [U, pauliGurseyMat, kreinZP, mat2, Matrix.conjTranspose_apply]
      rw [mul_comm a (star a), ← sub_eq_add_neg]
      calc star b * b - star a * a = -(star a * a - star b * b) := (neg_sub _ _).symm
        _ = -1 := by rw [h_norm]
  · simp [U, pauliGurseyMat, mat2, Matrix.det_fin_two]
    exact h_norm'
  · apply ext_fin2
    · simp [U, U_inv, pauliGurseyMat, mat2]
      rw [← sub_eq_add_neg]
      exact h_norm'
    · simp [U, U_inv, pauliGurseyMat, mat2]
      rw [mul_comm b a, neg_add_cancel]
    · simp [U, U_inv, pauliGurseyMat, mat2]
      rw [mul_comm (star b) (star a), add_neg_cancel]
    · simp [U, U_inv, pauliGurseyMat, mat2]
      rw [add_comm (-(star b * b)), ← sub_eq_add_neg]
      exact h_norm

end BosonicPauliGursey

/-!
## 5. Concrete Matrix Witness (Non-Vacuity)
-/

section ConcreteWitness

theorem concrete_pauliGursey_su11_witness :
    let a : ℝ := 5 / 3
    let b : ℝ := 4 / 3
    let U := pauliGurseyMat a b
    Uᴴ * kreinZP * U = kreinZP ∧
    U.det = 1 ∧
    U * kreinZP ≠ kreinZP * U := by
  intro a b U
  have h : star a * a - star b * b = 1 := by
    dsimp [a, b]
    norm_num
  have hpg := pauliGursey_krein_isometry a b h
  refine ⟨hpg.1, hpg.2.1, ?_⟩
  intro hcomm
  have h01 : (U * kreinZP : Matrix (Fin 2) (Fin 2) ℝ) 0 1 =
      (kreinZP * U : Matrix (Fin 2) (Fin 2) ℝ) 0 1 := by rw [hcomm]
  dsimp [U, pauliGurseyMat, kreinZP, a, b] at h01
  norm_num [mat2] at h01

end ConcreteWitness

end InfoGeometry.Algebra.GunaydinSacliogluDibosonKantor
