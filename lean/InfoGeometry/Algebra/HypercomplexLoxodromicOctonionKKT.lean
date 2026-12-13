/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Complex.Circle
import InfoGeometry.Physics.HestenesKreinOperatorCalculus
import InfoGeometry.Clifford.RealDiracMassExtensions
import InfoGeometry.Core.JordanAssociator
import InfoGeometry.Arithmetic.ApollonianBipolarCayleyV4Dilation
import InfoGeometry.Algebra.FiniteSingleModeCAR
import InfoGeometry.Algebra.Zorn.AssociatorObstruction
import InfoGeometry.Algebra.KingdonSplitOctonion
import InfoGeometry.Algebra.Zorn.FirstQuantizedLeftRegular
import InfoGeometry.Algebra.BaezG2AlternativeDerivations
import InfoGeometry.Exceptional.AlbertAlgebraSplitJordan
import InfoGeometry.Canonical.H3ZornTKKLieAlgebra
import InfoGeometry.Algebra.H3ZornOperatorNoncommutativity
import InfoGeometry.Lie.KreinCl44SplitG2DerivationPosetSynthesis

/-!
# Hypercomplex Loxodromic Threshold, Jordan–Lie, Wintner–Wielandt/Weyl, Split Octonions & KKT Bridge

This module formalizes the mathematically tractable core of Block 2 (Hypercomplex Loxodromic
Modes, Jordan–Lie–Clifford–CAR–CCR Hierarchy, Split Octonions `𝕆_s`, and KKT `𝔈₇(7)`),
reusing existing verified repository owners and classifying every claim explicitly:

1. **Section 1 — Real `2×2` Loxodromic Obstruction & `4×4` Realization**:
   - `mat2R_commuting_involution_complex_trivial` (`[countermodel_found]` / `[kernel_verified]`):
     in `M₂(ℝ)`, any commuting pair `(K, J)` with `K² = 1`, `J² = -1` forces `K = 1 ∨ K = -1`.
   - `loxK4 := sigmaZ ⊗ₖ 1`, `loxJ4 := 1 ⊗ₖ massJ` in `M₄(ℝ)` (`[kernel_verified]`):
     non-trivial commuting involution and complex structure (`K₄ ≠ ±1`, `[K₄, J₄] = 0`) with
     exact exponential factorization `exp(t • (η • K₄ + θ • J₄))` via
     `HestenesKreinOperatorCalculus`.

2. **Section 2 — Special Jordan–Lie Associator & Non-Associativity Witness**:
   - `jordan_associator_mat2R_witness` (`[kernel_verified]` / `[countermodel_found]`):
     specializes `Core.JordanAssociator.jordan_associator_eq_double_commutator` to `Mat2R` and
     proves non-associativity on `(sigmaZ, sigmaZ, sigmaX)` (`(σ_z ∘ σ_z) ∘ σ_x = σ_x ≠ 0 = σ_z ∘ (σ_z ∘ σ_x)`),
     noting alongside `jordan_associator_sigmaZ_sigmaX_sigmaZ_zero` that equal outer arguments
     `(sigmaZ, sigmaX, sigmaZ)` vanish identically by `jordan_associator_eq_zero_of_commute`.

3. **Section 3 — Finite-Dim & Banach Wintner–Wielandt Obstructions vs. Bounded Weyl Cocycle**:
   - `matrix_ccr_trace_obstruction` (`[kernel_verified]` / `[countermodel_found]`):
     generalizes `mat2C_ccr_trace_obstruction` to all finite dimensions `n ≥ 1` (`[NeZero n]`).
   - `banach_wintner_wielandt` (`[kernel_verified]`):
     full Wielandt (1949) norm-growth proof in any `[NormedRing A] [NormedAlgebra ℂ A] [Nontrivial A]`
     showing `P * Q - Q * P = c • 1` is impossible for `c ≠ 0`.
   - `WeylHeisenbergElem` (`[kernel_verified]` / `[accepted_limited_scope]`):
     explicit `Group` structure on `(ℝ × ℝ) × Circle` with `SMul Circle WeylHeisenbergElem`,
     Weyl cocycle `weylW u * weylW v = Circle.exp (-(ω u v) / 2) • weylW (u + v)`, and
     `Circle.coe_exp` complex readout, contrasted with `FiniteSingleModeCAR.ann_nilpotent`.
     (Unbounded self-adjoint domain theory on `L²(ℝ)` remains `[bucket_3_open_debt]`.)

4. **Section 4 — Split-Octonion Left-Multiplication Envelope & KKT Dimension Ladder**:
   - `leftMul_associator_defect` (`[kernel_verified]`):
     general associator defect `(x * y) * z - x * (y * z) = leftMulAdd (x * y) z - leftMulAdd x (leftMulAdd y z)`
     over `[NonUnitalNonAssocRing A]`, instantiated on `ZornMatrix` (`KingdonSplitOctonion`),
     paired with `FirstQuantizedLeftRegular.leftMul_comp_defect_eq_associator` on `ZornVectorMatrix ℝ`,
     Baez derivation formula `BaezG2AlternativeDerivations.stanDerMap_apply_baez_formula`, and
     concrete integer `leftMulZornCell` non-homomorphism witness on `ZornCell ℤ` via
     `Zorn.AssociatorObstruction.associator_e11_u1_u2_eq_v3`.
   - `split_octonion_kkt_dimension_ladder` (`[kernel_verified]`):
     connects `finrank ℝ g2LieSubalgebra = 14`, `albert_algebra_dimension = 27`,
     `finrank_H3ZornTKKLie = 133`, and `h3Zorn_offDiagonal_operator_products_ne`.
     (Albert's 1934 non-embeddability via Glennie's degree-8 `s`-identity remains `[bucket_3_open_debt]`.)
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Algebra.HypercomplexLoxodromicOctonionKKT

open Matrix
open scoped Kronecker
open InfoGeometry.Clifford.RealDiracMassExtensions
open InfoGeometry.Physics.HestenesKreinOperatorCalculus
open InfoGeometry.Core.JordanPeirceDecomposition
open InfoGeometry.Core.JordanAssociator

/-! ## Section 1: Real 2×2 Loxodromic Obstruction & 4×4 Realization -/

section LoxodromicThreshold

/-- `[countermodel_found]` `[kernel_verified]` **Real `2×2` Loxodromic Obstruction**:
In `M₂(ℝ)`, any involution `K` (`K² = 1`) commuting with a complex structure `J` (`J² = -1`)
must be trivial (`K = 1 ∨ K = -1`). Thus `M₂(ℝ)` admits no nontrivial commuting `(K, J)`
hypercomplex loxodromic pair. -/
theorem mat2R_commuting_involution_complex_trivial
    (K J : Mat2R) (hK : K * K = 1) (hJ : J * J = -1) (hKJ : K * J = J * K) :
    K = 1 ∨ K = -1 := by
  let a := K 0 0
  let b := K 0 1
  let c := K 1 0
  let d := K 1 1
  let p := J 0 0
  let q := J 0 1
  let r := J 1 0
  let s := J 1 1
  have hK00 : a * a + b * c = 1 := by
    have h := congrArg (fun M : Mat2R => M 0 0) hK
    simpa [a, b, c, Matrix.mul_apply, Fin.sum_univ_two] using h
  have hK01 : (a + d) * b = 0 := by
    have h := congrArg (fun M : Mat2R => M 0 1) hK
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)] at h
    dsimp [a, b, d]
    linarith
  have hK10 : (a + d) * c = 0 := by
    have h := congrArg (fun M : Mat2R => M 1 0) hK
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)] at h
    dsimp [a, c, d]
    linarith
  have hK11 : b * c + d * d = 1 := by
    have h := congrArg (fun M : Mat2R => M 1 1) hK
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq] at h
    dsimp [b, c, d]
    linarith
  have hJ00 : p * p + q * r = -1 := by
    have h := congrArg (fun M : Mat2R => M 0 0) hJ
    simpa [p, q, r, Matrix.mul_apply, Fin.sum_univ_two] using h
  have hJ01 : q * (p + s) = 0 := by
    have h := congrArg (fun M : Mat2R => M 0 1) hJ
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.neg_apply,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1), neg_zero] at h
    dsimp [p, q, s]
    linarith
  have hq_ne : q ≠ 0 := by
    intro hq0
    rw [hq0, zero_mul, add_zero] at hJ00
    nlinarith [sq_nonneg p]
  have hps : s = -p := by
    rcases mul_eq_zero.mp hJ01 with hq | hsum
    · exact absurd hq hq_ne
    · linarith
  have hKJ00 : b * r = q * c := by
    have h := congrArg (fun M : Mat2R => M 0 0) hKJ
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at h
    dsimp [b, c, q, r]
    linarith
  have hKJ01 : (a - d) * q = 2 * p * b := by
    have h := congrArg (fun M : Mat2R => M 0 1) hKJ
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at h
    change a * q + b * s = p * b + q * d at h
    rw [hps] at h
    linarith
  have hKJ10 : (a - d) * r = 2 * p * c := by
    have h := congrArg (fun M : Mat2R => M 1 0) hKJ
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at h
    change c * p + d * r = r * a + s * c at h
    rw [hps] at h
    linarith
  by_cases had : a + d = 0
  · exfalso
    have hd : d = -a := by linarith
    have haq : a * q = p * b := by
      rw [hd] at hKJ01
      linarith
    have har : a * r = p * c := by
      rw [hd] at hKJ10
      linarith
    have hkey : a ^ 2 * (q * r) = p ^ 2 * (b * c) := by
      calc
        a ^ 2 * (q * r) = (a * q) * (a * r) := by ring
        _ = (p * b) * (p * c) := by rw [haq, har]
        _ = p ^ 2 * (b * c) := by ring
    have hqr : q * r = -1 - p ^ 2 := by linarith
    have hbc : b * c = 1 - a ^ 2 := by linarith
    rw [hqr, hbc] at hkey
    have hap : a = 0 ∧ p = 0 := by
      have hsum : a ^ 2 + p ^ 2 = 0 := by linarith
      constructor
      · nlinarith [sq_nonneg a, sq_nonneg p]
      · nlinarith [sq_nonneg a, sq_nonneg p]
    rcases hap with ⟨ha0, hp0⟩
    have hbc' : b * c = 1 := by rw [hbc, ha0]; norm_num
    have hqr' : q * r = -1 := by rw [hqr, hp0]; norm_num
    have hsq_neg : (b * r) ^ 2 = -1 := by
      calc
        (b * r) ^ 2 = b * r * (b * r) := by ring
        _ = b * r * (q * c) := by rw [hKJ00]
        _ = (b * c) * (q * r) := by ring
        _ = 1 * (-1) := by rw [hbc', hqr']
        _ = -1 := by ring
    nlinarith [sq_nonneg (b * r)]
  · have hb : b = 0 := (mul_eq_zero.mp hK01).resolve_left had
    have hc : c = 0 := (mul_eq_zero.mp hK10).resolve_left had
    rw [hb, zero_mul, add_zero] at hK00
    rw [hb, zero_mul, zero_add] at hK11
    have ha_cases : a = 1 ∨ a = -1 := by
      have hsq : (a - 1) * (a + 1) = 0 := by linarith
      rcases mul_eq_zero.mp hsq with h1 | h2
      · left; linarith
      · right; linarith
    have hd_cases : d = 1 ∨ d = -1 := by
      have hsq : (d - 1) * (d + 1) = 0 := by linarith
      rcases mul_eq_zero.mp hsq with h1 | h2
      · left; linarith
      · right; linarith
    rcases ha_cases with ha1 | ha1 <;> rcases hd_cases with hd1 | hd1
    · left
      ext i j
      fin_cases i <;> fin_cases j <;> simp [a, b, c, d, hb, hc, ha1, hd1]
    · exfalso; apply had; linarith
    · exfalso; apply had; linarith
    · right
      ext i j
      fin_cases i <;> fin_cases j <;> simp [a, b, c, d, hb, hc, ha1, hd1]

/-- Real `4×4` hyperbolic involution `K₄ := σ_z ⊗ 1`. -/
def loxK4 : Mat4R := sigmaZ ⊗ₖ (1 : Mat2R)

/-- Real `4×4` commuting complex structure `J₄ := 1 ⊗ J`. -/
def loxJ4 : Mat4R := (1 : Mat2R) ⊗ₖ massJ

/-- `[kernel_verified]` `loxK4` squares to the `4×4` identity matrix. -/
theorem loxK4_sq : loxK4 * loxK4 = (1 : Mat4R) := by
  dsimp [loxK4]
  rw [← Matrix.mul_kronecker_mul, pauli_real_relations.2.2.2.1, Matrix.one_mul]
  exact Matrix.one_kronecker_one

/-- `[kernel_verified]` `loxK4` is not the identity matrix. -/
theorem loxK4_ne_one : loxK4 ≠ (1 : Mat4R) := by
  intro h
  have h11 := congrArg (fun M : Mat4R => M ((1 : Fin 2), (0 : Fin 2)) ((1 : Fin 2), (0 : Fin 2))) h
  norm_num [loxK4, Matrix.kroneckerMap_apply, sigmaZ] at h11

/-- `[kernel_verified]` `loxK4` is not the negative identity matrix. -/
theorem loxK4_ne_neg_one : loxK4 ≠ -(1 : Mat4R) := by
  intro h
  have h00 := congrArg (fun M : Mat4R => M ((0 : Fin 2), (0 : Fin 2)) ((0 : Fin 2), (0 : Fin 2))) h
  norm_num [loxK4, Matrix.kroneckerMap_apply, sigmaZ] at h00

/-- `[kernel_verified]` `loxJ4` squares to `-1` in `M₄(ℝ)`. -/
theorem loxJ4_sq : loxJ4 * loxJ4 = -(1 : Mat4R) := by
  dsimp [loxJ4]
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, pauli_real_relations.2.2.2.2.2.1]
  ext ⟨i, a⟩ ⟨j, b⟩
  fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;>
    simp [Matrix.kroneckerMap_apply]

/-- `[kernel_verified]` `loxK4` and `loxJ4` commute in `M₄(ℝ)`. -/
theorem loxK4_comm_loxJ4 : loxK4 * loxJ4 = loxJ4 * loxK4 := by
  dsimp [loxK4, loxJ4]
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]

section Exponential
open scoped Matrix.Norms.Operator

set_option backward.isDefEq.respectTransparency false in
/-- `[kernel_verified]` **Real `4×4` Loxodromic Exponential Factorization**:
`exp(t • (η • K₄ + θ • J₄)) = (cosh(tη) • I + sinh(tη) • K₄) * (cos(tθ) • I + sin(tθ) • J₄)`
via `InfoGeometry.Physics.HestenesKreinOperatorCalculus`. -/
theorem loxodromic_exp_factorization (η θ t : ℝ) :
    NormedSpace.exp (t • (η • loxK4 + θ • loxJ4)) =
      (Real.cosh (t * η) • (1 : Mat4R) + Real.sinh (t * η) • loxK4) *
        (Real.cos (t * θ) • (1 : Mat4R) + Real.sin (t * θ) • loxJ4) := by
  have hsplit : t • (η • loxK4 + θ • loxJ4) = (t * θ) • loxJ4 + (t * η) • loxK4 := by
    rw [smul_add, smul_smul, smul_smul, add_comm]
  have hK_sq : loxK4 ^ 2 = (1 : Mat4R) := by
    rw [sq]
    exact loxK4_sq
  have hJ_sq : loxJ4 ^ 2 = -(1 : Mat4R) := by
    rw [sq]
    exact loxJ4_sq
  rw [hsplit, exp_add_of_commute loxJ4 loxK4 loxK4_comm_loxJ4.symm (t * θ) (t * η),
    exp_of_sq_eq_neg_one loxJ4 hJ_sq (t * θ),
    exp_of_sq_eq_one loxK4 hK_sq (t * η)]
  have hcomm_factors :
      (Real.cos (t * θ) • (1 : Mat4R) + Real.sin (t * θ) • loxJ4) *
        (Real.cosh (t * η) • (1 : Mat4R) + Real.sinh (t * η) • loxK4) =
      (Real.cosh (t * η) • (1 : Mat4R) + Real.sinh (t * η) • loxK4) *
        (Real.cos (t * θ) • (1 : Mat4R) + Real.sin (t * θ) • loxJ4) := by
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul,
      one_mul, mul_one, loxK4_comm_loxJ4]
    simp only [mul_comm (Real.cos (t * θ)), mul_comm (Real.sin (t * θ))]
    abel
  exact hcomm_factors

end Exponential

end LoxodromicThreshold

/-! ## Section 2: Special Jordan–Lie Associator & Non-Associativity Witness -/

section JordanLieAssociator

/-- `[kernel_verified]` Remark clarifying why `(sigmaZ, sigmaX, sigmaZ)` has zero Jordan
associator: outer arguments coincide (`sigmaZ * sigmaZ = sigmaZ * sigmaZ`), so
`Core.JordanAssociator.jordan_associator_eq_zero_of_commute` forces equality to zero. -/
theorem jordan_associator_sigmaZ_sigmaX_sigmaZ_zero :
    jordanMul (jordanMul sigmaZ sigmaX) sigmaZ =
      jordanMul sigmaZ (jordanMul sigmaX sigmaZ) :=
  jordan_associator_eq_zero_of_commute sigmaZ sigmaX sigmaZ rfl

/-- `[countermodel_found]` `[kernel_verified]` **Special Jordan Associator Witness in `M₂(ℝ)`**:
Specializes `Core.JordanAssociator.jordan_associator_eq_double_commutator` to `Mat2R` and exhibits
an explicit non-associativity triple `(sigmaZ, sigmaZ, sigmaX)`:
`[sigmaZ, sigmaX] = 2 • massJ`, `[sigmaZ, 2 • massJ] = 4 • sigmaX`, so
`(sigmaZ ∘ sigmaZ) ∘ sigmaX - sigmaZ ∘ (sigmaZ ∘ sigmaX) = sigmaX ≠ 0`. -/
theorem jordan_associator_mat2R_witness :
    jordanMul (jordanMul sigmaZ sigmaZ) sigmaX - jordanMul sigmaZ (jordanMul sigmaZ sigmaX) =
      (1 / 4 : ℝ) •
        _root_.InfoGeometry.Core.JordanAssociator.commutator sigmaZ
          (_root_.InfoGeometry.Core.JordanAssociator.commutator sigmaZ sigmaX) ∧
    jordanMul (jordanMul sigmaZ sigmaZ) sigmaX = sigmaX ∧
    jordanMul sigmaZ (jordanMul sigmaZ sigmaX) = 0 ∧
    jordanMul (jordanMul sigmaZ sigmaZ) sigmaX ≠ jordanMul sigmaZ (jordanMul sigmaZ sigmaX) := by
  have hdouble :=
    _root_.InfoGeometry.Core.JordanAssociator.jordan_associator_eq_double_commutator
      sigmaZ sigmaZ sigmaX
  have h1 : jordanMul sigmaZ sigmaZ = (1 : Mat2R) := by
    simp only [jordanMul, pauli_real_relations.2.2.2.1]
    rw [← two_smul ℝ (1 : Mat2R), smul_smul]
    norm_num
  have h2 : jordanMul (1 : Mat2R) sigmaX = sigmaX := by
    simp only [jordanMul, one_mul, mul_one]
    rw [← two_smul ℝ sigmaX, smul_smul]
    norm_num
  have h3 : jordanMul sigmaZ sigmaX = 0 := by
    simp only [jordanMul, pauli_real_relations.2.2.2.2.2.2.1, smul_zero]
  have hlhs : jordanMul (jordanMul sigmaZ sigmaZ) sigmaX = sigmaX := by
    rw [h1, h2]
  have hrhs : jordanMul sigmaZ (jordanMul sigmaZ sigmaX) = 0 := by
    rw [h3]
    simp [jordanMul]
  have hne : jordanMul (jordanMul sigmaZ sigmaZ) sigmaX ≠
      jordanMul sigmaZ (jordanMul sigmaZ sigmaX) := by
    rw [hlhs, hrhs]
    intro h
    have h01 := congrArg (fun M : Mat2R => M 0 1) h
    norm_num [sigmaX] at h01
  exact ⟨hdouble, hlhs, hrhs, hne⟩

end JordanLieAssociator

/-! ## Section 3: Wintner–Wielandt Obstructions vs. Bounded Weyl Cocycle -/

section WintnerWielandtAndWeyl

/-- `[countermodel_found]` `[kernel_verified]` **Finite-Dimensional CCR Trace Obstruction**:
For every positive integer `n ≥ 1` (`[NeZero n]`) and any nonzero scalar `c : ℂ`, no pair of
`n × n` complex matrices can satisfy `[P, Q] = c • 1`. Generalizes
`ApollonianBipolarCayleyV4Dilation.mat2C_ccr_trace_obstruction`. -/
theorem matrix_ccr_trace_obstruction {n : ℕ} [NeZero n]
    (P Q : Matrix (Fin n) (Fin n) ℂ) {c : ℂ} (hc : c ≠ 0) :
    P * Q - Q * P ≠ c • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  intro h
  have ht := congrArg Matrix.trace h
  rw [Matrix.trace_sub, Matrix.trace_mul_comm P Q, sub_self,
    Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul] at ht
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  exact mul_ne_zero hc hn ht.symm

/-- `[kernel_verified]` **Banach-Algebra Wintner–Wielandt Theorem (1949)**:
In any nontrivial complex normed ring `[NormedRing A] [NormedAlgebra ℂ A] [Nontrivial A]`,
the canonical commutation relation `P * Q - Q * P = c • 1` is impossible for `c ≠ 0`.
Proved via Wielandt's norm-growth induction `P * Q^(k+1) - Q^(k+1) * P = ((k+1) * c) • Q^k`. -/
theorem banach_wintner_wielandt {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [Nontrivial A]
    (P Q : A) {c : ℂ} (hc : c ≠ 0) :
    P * Q - Q * P ≠ c • (1 : A) := by
  intro hccr
  have hpow : ∀ k : ℕ, P * Q ^ (k + 1) - Q ^ (k + 1) * P = (((k + 1 : ℕ) : ℂ) * c) • Q ^ k := by
    intro k
    induction k with
    | zero =>
      simpa using hccr
    | succ k ih =>
      have hdecomp : P * Q ^ (k + 2) - Q ^ (k + 2) * P =
          (P * Q ^ (k + 1) - Q ^ (k + 1) * P) * Q + Q ^ (k + 1) * (P * Q - Q * P) := by
        calc
          P * Q ^ (k + 2) - Q ^ (k + 2) * P
              = P * (Q ^ (k + 1) * Q) - (Q ^ (k + 1) * Q) * P := by rw [pow_succ Q (k + 1)]
          _ = (P * Q ^ (k + 1) - Q ^ (k + 1) * P) * Q + Q ^ (k + 1) * (P * Q - Q * P) := by
            noncomm_ring
      rw [hdecomp, ih, hccr, smul_mul_assoc, ← pow_succ Q k, mul_smul_comm, mul_one, ← add_smul]
      congr 1
      push_cast
      ring
  have hQ_ne : ∀ k : ℕ, Q ^ k ≠ 0 := by
    intro k
    induction k with
    | zero =>
      rw [pow_zero]
      exact one_ne_zero
    | succ k ih =>
      intro hzero
      have hk := hpow k
      rw [hzero, mul_zero, zero_mul, sub_self] at hk
      have hscalar : ((k + 1 : ℕ) : ℂ) * c ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)) hc
      have hQk : Q ^ k = 0 := by
        calc
          Q ^ k = (((k + 1 : ℕ) : ℂ) * c)⁻¹ • ((((k + 1 : ℕ) : ℂ) * c) • Q ^ k) := by
            rw [inv_smul_smul₀ hscalar]
          _ = (((k + 1 : ℕ) : ℂ) * c)⁻¹ • (0 : A) := by rw [← hk]
          _ = 0 := smul_zero _
      exact ih hQk
  have hbound : ∀ k : ℕ, ((k : ℝ) + 1) * ‖c‖ ≤ 2 * ‖P‖ * ‖Q‖ := by
    intro k
    have hnorm_pos : 0 < ‖Q ^ k‖ := norm_pos_iff.mpr (hQ_ne k)
    have hlhs : ‖P * Q ^ (k + 1) - Q ^ (k + 1) * P‖ = (((k : ℝ) + 1) * ‖c‖) * ‖Q ^ k‖ := by
      rw [hpow k, norm_smul, norm_mul]
      have hnat : ‖((k + 1 : ℕ) : ℂ)‖ = (k : ℝ) + 1 := by
        rw [Complex.norm_natCast]
        push_cast
        rfl
      rw [hnat]
    have hrhs : ‖P * Q ^ (k + 1) - Q ^ (k + 1) * P‖ ≤ (2 * ‖P‖ * ‖Q‖) * ‖Q ^ k‖ := by
      calc
        ‖P * Q ^ (k + 1) - Q ^ (k + 1) * P‖
            ≤ ‖P * Q ^ (k + 1)‖ + ‖Q ^ (k + 1) * P‖ := norm_sub_le _ _
        _ ≤ ‖P‖ * ‖Q ^ (k + 1)‖ + ‖Q ^ (k + 1)‖ * ‖P‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
        _ ≤ ‖P‖ * (‖Q ^ k‖ * ‖Q‖) + (‖Q ^ k‖ * ‖Q‖) * ‖P‖ := by
          rw [pow_succ]
          exact add_le_add
            (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg P))
            (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg P))
        _ = (2 * ‖P‖ * ‖Q‖) * ‖Q ^ k‖ := by ring
    have hmul : (((k : ℝ) + 1) * ‖c‖) * ‖Q ^ k‖ ≤ (2 * ‖P‖ * ‖Q‖) * ‖Q ^ k‖ := by
      linarith
    exact le_of_mul_le_mul_right hmul hnorm_pos
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  obtain ⟨k, hk⟩ := exists_nat_gt ((2 * ‖P‖ * ‖Q‖) / ‖c‖)
  have hk_bound := hbound k
  have hk' : 2 * ‖P‖ * ‖Q‖ < (k : ℝ) * ‖c‖ := (div_lt_iff₀ hc_pos).mp hk
  nlinarith

/-- Symplectic form on the 2-dimensional phase space `ℝ × ℝ`. -/
def symplecticForm (u v : ℝ × ℝ) : ℝ :=
  u.1 * v.2 - u.2 * v.1

@[simp] theorem symplecticForm_self (u : ℝ × ℝ) : symplecticForm u u = 0 := by
  dsimp [symplecticForm]
  ring

@[simp] theorem symplecticForm_zero_left (u : ℝ × ℝ) : symplecticForm 0 u = 0 := by
  dsimp [symplecticForm]
  ring

@[simp] theorem symplecticForm_zero_right (u : ℝ × ℝ) : symplecticForm u 0 = 0 := by
  dsimp [symplecticForm]
  ring

@[simp] theorem symplecticForm_neg_left (u : ℝ × ℝ) : symplecticForm (-u) u = 0 := by
  dsimp [symplecticForm]
  ring

theorem symplecticForm_skew (u v : ℝ × ℝ) : symplecticForm u v = -symplecticForm v u := by
  dsimp [symplecticForm]
  ring

theorem symplecticForm_cocycle (a b c : ℝ × ℝ) :
    symplecticForm a b + symplecticForm (a + b) c =
      symplecticForm b c + symplecticForm a (b + c) := by
  dsimp [symplecticForm]
  ring

/-- Central `U(1)`-extended Heisenberg–Weyl group element on `(ℝ × ℝ) × Circle`. -/
@[ext]
structure WeylHeisenbergElem where
  vec : ℝ × ℝ
  phase : Circle

/-- Canonical equivalence `WeylHeisenbergElem ≃ (ℝ × ℝ) × Circle`. -/
def weylHeisenbergEquiv : WeylHeisenbergElem ≃ (ℝ × ℝ) × Circle where
  toFun x := (x.vec, x.phase)
  invFun p := ⟨p.1, p.2⟩
  left_inv x := by cases x; rfl
  right_inv p := by cases p; rfl

instance : One WeylHeisenbergElem := ⟨⟨0, 1⟩⟩

instance : Mul WeylHeisenbergElem :=
  ⟨fun a b => ⟨a.vec + b.vec, a.phase * b.phase * Circle.exp (-(symplecticForm a.vec b.vec) / 2)⟩⟩

instance : Inv WeylHeisenbergElem := ⟨fun a => ⟨-a.vec, a.phase⁻¹⟩⟩

instance : SMul Circle WeylHeisenbergElem := ⟨fun ζ a => ⟨a.vec, ζ * a.phase⟩⟩

@[simp] theorem weyl_one_vec : (1 : WeylHeisenbergElem).vec = 0 := rfl
@[simp] theorem weyl_one_phase : (1 : WeylHeisenbergElem).phase = 1 := rfl
@[simp] theorem weyl_mul_vec (a b : WeylHeisenbergElem) : (a * b).vec = a.vec + b.vec := rfl
@[simp] theorem weyl_mul_phase (a b : WeylHeisenbergElem) :
    (a * b).phase = a.phase * b.phase * Circle.exp (-(symplecticForm a.vec b.vec) / 2) := rfl
@[simp] theorem weyl_inv_vec (a : WeylHeisenbergElem) : a⁻¹.vec = -a.vec := rfl
@[simp] theorem weyl_inv_phase (a : WeylHeisenbergElem) : a⁻¹.phase = a.phase⁻¹ := rfl
@[simp] theorem weyl_smul_vec (ζ : Circle) (a : WeylHeisenbergElem) : (ζ • a).vec = a.vec := rfl
@[simp] theorem weyl_smul_phase (ζ : Circle) (a : WeylHeisenbergElem) :
    (ζ • a).phase = ζ * a.phase := rfl

/-- `[kernel_verified]` `[accepted_limited_scope]` `WeylHeisenbergElem` forms a group under the
symplectic Weyl cocycle multiplication on `(ℝ × ℝ) × Circle`. -/
instance : Group WeylHeisenbergElem where
  mul_assoc a b c := by
    apply WeylHeisenbergElem.ext
    · simp [add_assoc]
    · simp only [weyl_mul_phase, weyl_mul_vec]
      have hcoc :
          -(symplecticForm a.vec b.vec) / 2 + -(symplecticForm (a.vec + b.vec) c.vec) / 2 =
            -(symplecticForm b.vec c.vec) / 2 + -(symplecticForm a.vec (b.vec + c.vec)) / 2 := by
        have h := symplecticForm_cocycle a.vec b.vec c.vec
        linarith
      calc
        a.phase * b.phase * Circle.exp (-(symplecticForm a.vec b.vec) / 2) * c.phase *
            Circle.exp (-(symplecticForm (a.vec + b.vec) c.vec) / 2)
            = a.phase * b.phase * c.phase *
                (Circle.exp (-(symplecticForm a.vec b.vec) / 2) *
                  Circle.exp (-(symplecticForm (a.vec + b.vec) c.vec) / 2)) := by
              ac_rfl
        _ = a.phase * b.phase * c.phase *
              Circle.exp (-(symplecticForm a.vec b.vec) / 2 +
                -(symplecticForm (a.vec + b.vec) c.vec) / 2) := by
              rw [← Circle.exp_add]
        _ = a.phase * b.phase * c.phase *
              Circle.exp (-(symplecticForm b.vec c.vec) / 2 +
                -(symplecticForm a.vec (b.vec + c.vec)) / 2) := by rw [hcoc]
        _ = a.phase * (b.phase * c.phase * Circle.exp (-(symplecticForm b.vec c.vec) / 2)) *
              Circle.exp (-(symplecticForm a.vec (b.vec + c.vec)) / 2) := by
              rw [Circle.exp_add]
              ac_rfl
  one_mul a := by
    apply WeylHeisenbergElem.ext
    · simp
    · simp [Circle.exp_zero]
  mul_one a := by
    apply WeylHeisenbergElem.ext
    · simp
    · simp [Circle.exp_zero]
  inv_mul_cancel a := by
    apply WeylHeisenbergElem.ext
    · simp
    · simp [Circle.exp_zero]

/-- Phase-zero Weyl displacement section `W(u) = (u, 1)`. -/
def weylW (u : ℝ × ℝ) : WeylHeisenbergElem := ⟨u, 1⟩

@[simp] theorem weylW_vec (u : ℝ × ℝ) : (weylW u).vec = u := rfl
@[simp] theorem weylW_phase (u : ℝ × ℝ) : (weylW u).phase = 1 := rfl

/-- `[kernel_verified]` `[accepted_limited_scope]` **Exact Weyl Cocycle Law**:
`W(u) * W(v) = Circle.exp (-ω(u, v) / 2) • W(u + v)` with `ℂ`-valued `Circle.coe_exp` readout,
contrasted with the unbounded CCR obstruction (`banach_wintner_wielandt`) and bounded fermionic
nilpotency (`FiniteSingleModeCAR.ann_nilpotent`, `ann_cre_anticommutator`). -/
theorem weylW_cocycle_and_car_contrast (u v : ℝ × ℝ) :
    weylW u * weylW v = Circle.exp (-(symplecticForm u v) / 2) • weylW (u + v) ∧
    (((weylW u * weylW v).phase : ℂ) =
      Complex.exp (((-(symplecticForm u v) / 2 : ℝ) : ℂ) * Complex.I)) ∧
    weylW u * weylW v = Circle.exp (-(symplecticForm u v)) • (weylW v * weylW u) ∧
    (FiniteSingleModeCAR.opComp FiniteSingleModeCAR.ann FiniteSingleModeCAR.ann = fun _ => 0) ∧
    (FiniteSingleModeCAR.opAdd
      (FiniteSingleModeCAR.opComp FiniteSingleModeCAR.ann FiniteSingleModeCAR.cre)
      (FiniteSingleModeCAR.opComp FiniteSingleModeCAR.cre FiniteSingleModeCAR.ann) =
      FiniteSingleModeCAR.idOp) := by
  have hcoc : weylW u * weylW v =
      Circle.exp (-(symplecticForm u v) / 2) • weylW (u + v) := by
    apply WeylHeisenbergElem.ext
    · rfl
    · simp [weylW]
  have hcoe : (((weylW u * weylW v).phase : ℂ) =
      Complex.exp (((-(symplecticForm u v) / 2 : ℝ) : ℂ) * Complex.I)) := by
    rw [hcoc, weyl_smul_phase, weylW_phase, mul_one, Circle.coe_exp]
  have hcomm : weylW u * weylW v =
      Circle.exp (-(symplecticForm u v)) • (weylW v * weylW u) := by
    apply WeylHeisenbergElem.ext
    · simp [add_comm]
    · simp only [weyl_mul_phase, weyl_smul_phase, weylW_vec, weylW_phase, one_mul]
      rw [← Circle.exp_add, symplecticForm_skew v u]
      congr 1
      ring
  exact ⟨hcoc, hcoe, hcomm, FiniteSingleModeCAR.ann_nilpotent,
    FiniteSingleModeCAR.ann_cre_anticommutator⟩

/-- Non-commuting `weylW` witness at `e₁ = (1, 0), e₂ = (0, 1)`:
`W(1, 0) * W(0, 1) ≠ W(0, 1) * W(1, 0)` while every `W(u)` is invertible (`W(u) * (W(u))⁻¹ = 1`). -/
theorem weylW_noncomm_and_invertible :
    weylW (1, 0) * weylW (0, 1) ≠ weylW (0, 1) * weylW (1, 0) ∧
    ∀ u : ℝ × ℝ, weylW u * (weylW u)⁻¹ = 1 := by
  refine ⟨?_, fun u => mul_inv_cancel (weylW u)⟩
  intro h
  have hphase := congrArg (fun x : WeylHeisenbergElem => (x.phase : ℂ)) h
  simp only [weyl_mul_phase, weylW_vec, weylW_phase, one_mul, Circle.coe_exp] at hphase
  have hω1 : symplecticForm (1, 0) (0, 1) = 1 := by norm_num [symplecticForm]
  have hω2 : symplecticForm (0, 1) (1, 0) = -1 := by norm_num [symplecticForm]
  rw [hω1, hω2] at hphase
  have hval1 : Complex.exp (((-(1 : ℝ) / 2 : ℝ) : ℂ) * Complex.I) ≠
      Complex.exp (((-(-1 : ℝ) / 2 : ℝ) : ℂ) * Complex.I) := by
    intro heq
    have hdiv := Complex.exp_eq_exp_iff_exists_int.mp heq
    rcases hdiv with ⟨k, hk⟩
    have him := congrArg Complex.im hk
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im] at him
    have hk_eq : (k : ℝ) * (2 * Real.pi) = -1 := by
      norm_num at him
      linarith
    by_cases hk0 : 0 ≤ k
    · have hk0_real : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk0
      have hnonneg : (0 : ℝ) ≤ (k : ℝ) * (2 * Real.pi) :=
        mul_nonneg hk0_real (by positivity)
      linarith
    · have hk_neg : k ≤ -1 := by omega
      have hk_neg_real : (k : ℝ) ≤ -1 := by exact_mod_cast hk_neg
      nlinarith [Real.pi_gt_three]
  apply hval1
  simpa using hphase

end WintnerWielandtAndWeyl

/-! ## Section 4: Split-Octonion Left-Multiplication Envelope & KKT Dimension Ladder -/

section SplitOctonionAndKKT

open InfoGeometry.Algebra
open InfoGeometry.Algebra.Zorn.ConcreteComposition
open InfoGeometry.Algebra.Zorn.ConcreteComposition.ZornCell
open InfoGeometry.Algebra.Zorn.ConcreteComposition.ZornCell.Basis8
open InfoGeometry.Canonical.ZornVectorMatrixExplicit.KingdonSplitOctonion
open InfoGeometry.Algebra.Zorn.FirstQuantizedLeftRegular
open InfoGeometry.Exceptional.AlbertAlgebra
open InfoGeometry.Canonical.H3ZornTKKLieAlgebra
open InfoGeometry.Lie.KreinCl44SplitG2DerivationPosetSynthesis

/-- Additive left-multiplication endomorphism `L_x(z) = x * z` in any `[NonUnitalNonAssocRing A]`. -/
def leftMulAdd {A : Type*} [NonUnitalNonAssocRing A] (x : A) : A →+ A where
  toFun z := x * z
  map_zero' := mul_zero x
  map_add' y z := mul_add x y z

@[simp] theorem leftMulAdd_apply {A : Type*} [NonUnitalNonAssocRing A] (x z : A) :
    leftMulAdd x z = x * z := rfl

/-- `[kernel_verified]` **Left-Multiplication Associator Defect** over `[NonUnitalNonAssocRing A]`:
`(x * y) * z - x * (y * z) = L_{x * y}(z) - (L_x ∘ L_y)(z)`.
Instantiates directly on `ZornMatrix` (`KingdonSplitOctonion`). -/
theorem leftMul_associator_defect {A : Type*} [NonUnitalNonAssocRing A] (x y z : A) :
    (x * y) * z - x * (y * z) = leftMulAdd (x * y) z - leftMulAdd x (leftMulAdd y z) :=
  rfl

/-- `[kernel_verified]` On the alternative split-octonion ring `ZornMatrix`, squaring commutes
with left multiplication (`L_{X*X} = L_X ∘ L_X`), whereas general triples retain the associator
defect (`leftMul_associator_defect (A := ZornMatrix)`). -/
theorem zornMatrix_leftMul_alternative_and_defect
    (X Y Z : InfoGeometry.Physics.ZornMatrixSU3.ZornMatrix) :
    leftMulAdd (X * X) Y = leftMulAdd X (leftMulAdd X Y) ∧
    (X * Y) * Z - X * (Y * Z) = leftMulAdd (X * Y) Z - leftMulAdd X (leftMulAdd Y Z) :=
  ⟨_root_.InfoGeometry.Canonical.ZornVectorMatrixExplicit.KingdonSplitOctonion.zorn_left_alternative
      X Y,
    leftMul_associator_defect X Y Z⟩

/-- Left-multiplication operator on concrete integer Zorn cells `ZornCell ℤ` (defined directly
without installing or assuming `[NonUnitalNonAssocRing (ZornCell ℤ)]`). -/
def leftMulZornCell (X : ZornCell ℤ) : ZornCell ℤ → ZornCell ℤ :=
  fun Z => X * Z

@[simp] theorem leftMulZornCell_apply (X Z : ZornCell ℤ) :
    leftMulZornCell X Z = X * Z := rfl

/-- `[countermodel_found]` `[kernel_verified]` **Concrete Split-Octonion Left-Regular Defect**:
Reuses `FirstQuantizedLeftRegular.leftMul_comp_defect_eq_associator` on `ZornVectorMatrix ℝ` and
`Zorn.AssociatorObstruction.associator_e11_u1_u2_eq_v3` on `ZornCell ℤ` to prove
`leftMulZornCell (cell e11 * cell u1) ≠ leftMulZornCell (cell e11) ∘ leftMulZornCell (cell u1)`
(and connects to `BaezG2AlternativeDerivations.baezSplitDerivation_apply`). -/
theorem split_octonion_leftMul_associator_bridge :
    (∀ x y z : ZornVectorMatrix ℝ,
      leftMulDefect x y z =
        ZornVectorMatrix.mul x (ZornVectorMatrix.mul y z) -
          ZornVectorMatrix.mul (ZornVectorMatrix.mul x y) z) ∧
    (associatorZ (cell e11) (cell u1) (cell u2) = cell v3) ∧
    (leftMulZornCell (cell e11 * cell u1) ≠
      leftMulZornCell (cell e11) ∘ leftMulZornCell (cell u1)) ∧
    (∀ x y z : AbstractKingdon,
      baezSplitDerivation x y z =
        (x * y - y * x) * z - z * (x * y - y * x) -
          (3 : ℕ) • _root_.associator x y z) := by
  refine ⟨leftMul_comp_defect_eq_associator, associator_e11_u1_u2_eq_v3, ?_,
    baezSplitDerivation_apply⟩
  intro h
  have hval := congrArg (fun f : ZornCell ℤ → ZornCell ℤ => f (cell u2)) h
  dsimp [leftMulZornCell, Function.comp] at hval
  rw [associator_witness_left_product, associator_witness_right_product] at hval
  have hne : cell v3 ≠ SignedBasis.cell SignedBasis.zero := by
    rw [← associator_e11_u1_u2_eq_v3]
    exact associator_e11_u1_u2_ne_zero
  exact hne hval

/-- `[kernel_verified]` **Split-Octonion `g₂(2)` → Albert `J₃(𝕆_s)` → KKT `𝔈₇(7)` Dimension Ladder**:
Connects the verified dimensions `14`, `27`, `133`, the Freudenthal adjoint involution
`(X#)# = det₃(X) • X`, and the genuine non-commutativity of off-diagonal Albert multiplication
operators in `End_ℝ(H₃(𝕆_s))`.

Scope note (`[bucket_3_open_debt]`): Albert's 1934 theorem that `J₃(𝕆_s)` admits zero faithful
special-Jordan embeddings into any associative algebra (via Glennie's degree-8 `s`-identity) is not
yet formalized here. -/
theorem split_octonion_kkt_dimension_ladder :
    Module.finrank ℝ g2LieSubalgebra = 14 ∧
    Module.finrank ℝ (AlbertElement ℝ) = 27 ∧
    Module.finrank ℝ H3ZornTKKLie = 133 ∧
    (∀ X : AlbertElement ℝ,
      freudenthalAdjoint (freudenthalAdjoint X) = freudenthalDet X • X) ∧
    jordanLmul (R := ℝ) (InfoGeometry.Algebra.h3_off₁₂ 1) *
        jordanLmul (R := ℝ) (InfoGeometry.Algebra.h3_off₂₃ 2) ≠
      jordanLmul (R := ℝ) (InfoGeometry.Algebra.h3_off₂₃ 2) *
        jordanLmul (R := ℝ) (InfoGeometry.Algebra.h3_off₁₂ 1) :=
  ⟨finrank_g2LieSubalgebra,
   albert_algebra_dimension,
   finrank_H3ZornTKKLie,
   fun X => master_adjoint_involution X,
   h3Zorn_offDiagonal_operator_products_ne⟩

end SplitOctonionAndKKT

end InfoGeometry.Algebra.HypercomplexLoxodromicOctonionKKT
