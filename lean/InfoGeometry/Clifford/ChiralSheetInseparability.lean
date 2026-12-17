/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Contributors
-/
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Chiral Sheet Inseparability, Lorentzian Doubling, & `M = 2` vs `Z_3` Clock Distinction

Formalizes three foundational obstructions in Lorentzian vs. Split Krein Clifford geometry:

1. **Lorentzian Real Chiral-Projector Obstruction (`LorentzianRealObstruction`):**
   When the pseudoscalar satisfies `I² = -1` (as in real 4D Lorentzian `Cl(1, 3)` and Majorana
   `Cl(3, 1)`), no nontrivial real linear combination `a • 1 + b • I` (`b ≠ 0`) can be idempotent.
   Real chiral projectors `P_± = ½ (1 ± J * I)` emerge iff one doubles/complexifies by adding a
   commuting complex structure `J² = -1` (`doubled_chiral_idempotents`).
2. **Dirac Krein-Adjoint Chiral Sheet Swap & Strict Isotropy (`DiracKreinChiralSheets`):**
   Over `Matrix (n ⊕ n) (n ⊕ n) ℝ`, the Dirac Krein metric `γ⁰ = !![0, 1; 1, 0]` swaps the
   left and right chiral projectors under Krein adjoint (`P_L^# = P_R`, `P_R^# = P_L`), rendering
   each chiral sheet strictly Krein-isotropic (`P_Lᵀ γ⁰ P_L = 0`, `P_Rᵀ γ⁰ P_R = 0`) so the
   entire Krein inner product lives in the cross-sheet pairing.
3. **Majorana (`M = 2`) vs. Parafermion (`M ≥ 3`) Distinction:**
   A genuine `Z_3` clock generator (`ω³ = 1`, `ω ≠ 1`) cannot satisfy `ω² = 1`.
-/

set_option autoImplicit false

namespace InfoGeometry.Clifford.ChiralSheetInseparability

section LorentzianRealObstruction

/-- Over `ℝ`, no complex scalar `a + b i` with `b ≠ 0` is idempotent. -/
theorem real_complex_idempotent_eq_zero {a b : ℝ}
    (h1 : a ^ 2 - b ^ 2 = a) (h2 : 2 * a * b = b) : b = 0 := by
  by_contra hb
  have ha2 : 2 * a = 1 := by
    apply mul_right_cancel₀ hb
    linarith
  have ha : a = 1 / 2 := by linarith
  rw [ha] at h1
  linarith [sq_nonneg b]

/-- Algebraic expansion `(a • 1 + b • I)²` when `I * I = -1`. -/
theorem real_complex_sq_coeff {A : Type*} [Ring A] [Algebra ℝ A] {I : A}
    (hI : I * I = -1) (a b : ℝ) :
    (a • (1 : A) + b • I) * (a • (1 : A) + b • I) =
      (a ^ 2 - b ^ 2) • (1 : A) + (2 * a * b) • I := by
  have hsq : b • I * (b • I) = -(b ^ 2 • (1 : A)) := by
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, hI, smul_neg, smul_neg, smul_smul, ← sq]
  have hmid : a • (1 : A) * (b • I) + b • I * (a • (1 : A)) = (2 * a * b) • I := by
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, one_mul,
        Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one,
        smul_smul, smul_smul, ← add_smul]
    congr 1
    ring
  calc
    (a • (1 : A) + b • I) * (a • (1 : A) + b • I)
        = (a • (1 : A) * (a • (1 : A)) + b • I * (b • I)) +
            (a • (1 : A) * (b • I) + b • I * (a • (1 : A))) := by
              rw [add_mul, mul_add, mul_add]; abel
    _ = ((a ^ 2) • (1 : A) + -(b ^ 2 • (1 : A))) + (2 * a * b) • I := by
          rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one, smul_smul, ← sq, hsq, hmid]
    _ = (a ^ 2 - b ^ 2) • (1 : A) + (2 * a * b) • I := by
          rw [sub_smul]; abel

/-- **Lorentzian Real Chiral-Projector Obstruction**:
In any real algebra where `1` and `I` (`I² = -1`) are `ℝ`-linearly independent, every
idempotent `a • 1 + b • I` must be purely scalar (`b = 0`, `a ∈ {0, 1}`). -/
theorem no_nontrivial_real_chiral_idempotent {A : Type*} [Ring A] [Algebra ℝ A] {I : A}
    (hI : I * I = -1)
    (hlin : ∀ u v : ℝ, u • (1 : A) + v • I = 0 → u = 0 ∧ v = 0)
    {a b : ℝ} (hidem : (a • (1 : A) + b • I) * (a • (1 : A) + b • I) = a • (1 : A) + b • I) :
    b = 0 ∧ (a = 0 ∨ a = 1) := by
  rw [real_complex_sq_coeff hI a b] at hidem
  have hzero : (a ^ 2 - b ^ 2 - a) • (1 : A) + (2 * a * b - b) • I = 0 := by
    rw [sub_smul, sub_smul, sub_smul]
    have hsub := sub_eq_zero.mpr hidem
    calc
      a ^ 2 • (1 : A) - b ^ 2 • (1 : A) - a • (1 : A) + ((2 * a * b) • I - b • I)
          = ((a ^ 2 - b ^ 2) • (1 : A) + (2 * a * b) • I) - (a • (1 : A) + b • I) := by
              rw [sub_smul]; abel
      _ = 0 := hsub
  obtain ⟨h1, h2⟩ := hlin _ _ hzero
  have hb0 := real_complex_idempotent_eq_zero (sub_eq_zero.mp h1) (sub_eq_zero.mp h2)
  refine ⟨hb0, ?_⟩
  rw [hb0] at h1
  have ha : a * (a - 1) = 0 := by linarith
  rcases mul_eq_zero.mp ha with ha0 | ha1
  · exact Or.inl ha0
  · exact Or.inr (sub_eq_zero.mp ha1)

/-- **Doubled Chiral Idempotents**: introducing a commuting complex structure `J` (`J² = -1`,
`J * I = I * J`) splits `A` via `P_± = ½ (1 ± J * I)`. -/
theorem doubled_chiral_idempotents {A : Type*} [Ring A] [Algebra ℝ A] (I J : A)
    (hI : I * I = -1) (hJ : J * J = -1) (hcomm : J * I = I * J) :
    let X := J * I
    let P_plus : A := (1 / 2 : ℝ) • (1 + X)
    let P_minus : A := (1 / 2 : ℝ) • (1 - X)
    X * X = 1 ∧ P_plus * P_plus = P_plus ∧ P_minus * P_minus = P_minus ∧
      P_plus * P_minus = 0 ∧ P_plus + P_minus = 1 := by
  intro X P_plus P_minus
  have hX2 : X * X = 1 := by
    dsimp only [X]
    calc
      (J * I) * (J * I) = J * (I * J) * I := by noncomm_ring
      _ = J * (J * I) * I := by rw [hcomm]
      _ = (J * J) * (I * I) := by noncomm_ring
      _ = (-1) * (-1) := by rw [hJ, hI]
      _ = 1 := by noncomm_ring
  refine ⟨hX2, ?_, ?_, ?_, ?_⟩
  · dsimp only [P_plus]
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul]
    have hsq : (1 + X) * (1 + X) = (2 : ℝ) • (1 + X) := by
      calc
        (1 + X) * (1 + X) = 1 + X + X + X * X := by noncomm_ring
        _ = 1 + X + X + 1 := by rw [hX2]
        _ = (1 + X) + (1 + X) := by abel
        _ = (2 : ℝ) • (1 + X) := (two_smul ℝ _).symm
    rw [hsq, smul_smul]
    congr 1
    norm_num
  · dsimp only [P_minus]
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul]
    have hsq : (1 - X) * (1 - X) = (2 : ℝ) • (1 - X) := by
      calc
        (1 - X) * (1 - X) = 1 - X - X + X * X := by noncomm_ring
        _ = 1 - X - X + 1 := by rw [hX2]
        _ = (1 - X) + (1 - X) := by abel
        _ = (2 : ℝ) • (1 - X) := (two_smul ℝ _).symm
    rw [hsq, smul_smul]
    congr 1
    norm_num
  · dsimp only [P_plus, P_minus]
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul]
    have hmul : (1 + X) * (1 - X) = 0 := by
      calc
        (1 + X) * (1 - X) = 1 - X * X := by noncomm_ring
        _ = 1 - 1 := by rw [hX2]
        _ = 0 := sub_self 1
    rw [hmul, smul_zero]
  · dsimp only [P_plus, P_minus]
    rw [← smul_add]
    have hadd : (1 + X) + (1 - X) = (2 : ℝ) • (1 : A) := by
      rw [two_smul]
      noncomm_ring
    rw [hadd, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]

end LorentzianRealObstruction

section DiracKreinChiralSheets

open Matrix

variable (n : Type*) [DecidableEq n]

/-- Weyl-basis Dirac Krein metric `γ⁰ = !![0, I; I, 0]` on `Matrix (n ⊕ n) (n ⊕ n) ℝ`. -/
def gamma0 : Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  Matrix.fromBlocks (0 : Matrix n n ℝ) 1 1 0

/-- Left-handed chiral projector `P_L = !![I, 0; 0, 0]`. -/
def P_L : Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  Matrix.fromBlocks (1 : Matrix n n ℝ) 0 0 0

/-- Right-handed chiral projector `P_R = !![0, 0; 0, I]`. -/
def P_R : Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  Matrix.fromBlocks (0 : Matrix n n ℝ) 0 0 1

@[simp] theorem gamma0_transpose : (gamma0 n)ᵀ = gamma0 n := by
  dsimp only [gamma0]
  rw [Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.transpose_one]

@[simp] theorem gamma0_sq [Fintype n] : gamma0 n * gamma0 n = 1 := by
  dsimp only [gamma0]
  rw [Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.mul_one, add_zero, zero_add]
  exact Matrix.fromBlocks_one

/-- **Krein-Adjoint Chiral Sheet Swap**: `P_L^# = γ⁰ P_Lᵀ γ⁰ = P_R`. -/
theorem kreinAdj_P_L [Fintype n] :
    gamma0 n * (P_L n)ᵀ * gamma0 n = P_R n := by
  dsimp only [gamma0, P_L, P_R]
  rw [Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_zero,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.mul_one, add_zero]

/-- **Krein-Adjoint Chiral Sheet Swap**: `P_R^# = γ⁰ P_Rᵀ γ⁰ = P_L`. -/
theorem kreinAdj_P_R [Fintype n] :
    gamma0 n * (P_R n)ᵀ * gamma0 n = P_L n := by
  dsimp only [gamma0, P_L, P_R]
  rw [Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_zero,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.mul_one, add_zero, zero_add]

/-- **Strict Krein Isotropy of `P_L`**: `P_Lᵀ γ⁰ P_L = 0` (`ψ̄_L ψ_L = 0`). -/
theorem P_L_krein_isotropic [Fintype n] :
    (P_L n)ᵀ * gamma0 n * P_L n = 0 := by
  dsimp only [gamma0, P_L]
  rw [Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_zero,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.mul_one, add_zero]
  exact Matrix.fromBlocks_zero

/-- **Strict Krein Isotropy of `P_R`**: `P_Rᵀ γ⁰ P_R = 0` (`ψ̄_R ψ_R = 0`). -/
theorem P_R_krein_isotropic [Fintype n] :
    (P_R n)ᵀ * gamma0 n * P_R n = 0 := by
  dsimp only [gamma0, P_R]
  rw [Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_zero,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.mul_one, add_zero, zero_add]
  exact Matrix.fromBlocks_zero

/-- **Dirac Krein Metric Is Purely Cross-Sheet**: `γ⁰ = P_Lᵀ γ⁰ P_R + P_Rᵀ γ⁰ P_L`. -/
theorem dirac_krein_purely_cross_sheet [Fintype n] :
    gamma0 n = (P_L n)ᵀ * gamma0 n * P_R n + (P_R n)ᵀ * gamma0 n * P_L n := by
  dsimp only [gamma0, P_L, P_R]
  simp only [Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_zero,
      Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.mul_one, add_zero, zero_add,
      Matrix.fromBlocks_add]

end DiracKreinChiralSheets

section MajoranaVsParafermionClock

/-- Separating `M = 2` Majorana involutions from `M ≥ 3` clock parafermions: any nontrivial
cube root of unity (`ω³ = 1`, `ω ≠ 1`) cannot square to `1`. -/
theorem clock3_not_involution {A : Type*} [Ring A] {ω : A}
    (h3 : ω * ω * ω = 1) (hneq : ω ≠ 1) : ω * ω ≠ 1 := by
  intro h2
  apply hneq
  calc
    ω = 1 * ω := (one_mul ω).symm
    _ = (ω * ω) * ω := by rw [h2]
    _ = 1 := h3

end MajoranaVsParafermionClock

end InfoGeometry.Clifford.ChiralSheetInseparability
