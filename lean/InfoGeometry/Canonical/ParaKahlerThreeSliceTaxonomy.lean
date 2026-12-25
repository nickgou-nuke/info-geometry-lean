/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
module

public import InfoGeometry.ModularForms.OperatorSiegelModularForms
public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Algebra.Star.Basic
public import Mathlib.Basic.Real.Star
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Three-Slice Para-Kähler Taxonomy on `B × B`

Formalizes the three-slice taxonomy on the noncommutative ball/half-plane para-Kähler carrier
`B × B` (`[Ring B] [StarRing B]`):
1. Characteristic-free Peirce-odd Cartan reflection law `[P, X] = (2P - 1) X` without `1 / 2`.
2. Ball-chart Hessian `ballHessian`, split metric `ballMetric`, and symplectic 2-form `ballSymp`,
   bridged directly to `InfoGeometry.ModularForms.OperatorSiegel.paraHessian`.
3. **Slice 1 (Lagrangian / Fisher–Rao symmetric graph, `δd = H δc H`):** `i⋆ ω = 0` and
   `i⋆ g` doubles the symmetric Hessian pairing under cyclic `τ`.
4. **Slice 2 (Noncompact hyperbolic Krein–Bergman slice, `d = +c⋆`):** `1 - c d = 1 - c c⋆`,
   and `i⋆ ω ≠ 0` via the explicit witness `ballSymp τ 1 1 (1, 1⋆) (I, I⋆) = -(2 : ℤ) • τ I`
   for skew-adjoint `I⋆ = -I`.
5. **Slice 3 (Compact elliptic Fubini–Study / Quillen slice, `d = -c⋆`):** `1 - c d = 1 + c c⋆`,
   negating both `ballMetric` and `ballSymp` relative to Slice 2.
6. Explicit `Matrix (Fin 2) (Fin 2) ℝ` witness demonstrating non-vacuity of Slice 2 separation
   alongside Slice 1 vanishing on `Matrix.traceAddMonoidHom`.
-/

namespace InfoGeometry.Canonical.ParaKahlerThreeSliceTaxonomy

section ThreeSliceCore

variable {B : Type*} [Ring B]
variable {R : Type*} [AddCommGroup R]

/-- Characteristic-free Cartan reflection identity on the Peirce-odd sector `P * X + X * P = X`:
`[P, X] = (2P - 1) * X` over any ring `B` (zero `1 / 2` division). -/
theorem peirceOdd_comm_eq_cartan_mul {P X : B} (hodd : P * X + X * P = X) :
    P * X - X * P = (P + P - 1) * X := by
  calc P * X - X * P = P * X + P * X - (P * X + X * P) := by abel
    _ = P * X + P * X - X := by rw [hodd]
    _ = (P + P - 1) * X := by noncomm_ring

/-- Two-block ball-chart para-Kähler Hessian `τ (A₁ * δc * A₂ * δd)`
(`A₁ = (1 - c d)⁻¹`, `A₂ = (1 - d c)⁻¹`). -/
def ballHessian (τ : B →+ R) (A₁ A₂ δc δd : B) : R :=
  τ (A₁ * δc * A₂ * δd)

/-- Neutral para-Kähler split metric induced by `ballHessian`. -/
def ballMetric (τ : B →+ R) (A₁ A₂ : B) (v₁ v₂ : B × B) : R :=
  ballHessian τ A₁ A₂ v₁.1 v₂.2 + ballHessian τ A₁ A₂ v₂.1 v₁.2

/-- Para-Kähler symplectic 2-form induced by `ballHessian`. -/
def ballSymp (τ : B →+ R) (A₁ A₂ : B) (v₁ v₂ : B × B) : R :=
  ballHessian τ A₁ A₂ v₁.1 v₂.2 - ballHessian τ A₁ A₂ v₂.1 v₁.2

/-- Diagonal specialization `A₁ = A₂ = U` recovers `OperatorSiegel.paraHessian`. -/
theorem ballHessian_diag_eq_paraHessian (τ : B →+ R) (U δX δY : B) :
    ballHessian τ U U δX δY =
      InfoGeometry.ModularForms.OperatorSiegel.paraHessian τ U δX δY :=
  rfl

/-- Diagonal specialization `A₁ = A₂ = U` recovers `OperatorSiegel.paraMetric`. -/
theorem ballMetric_diag_eq_paraMetric (τ : B →+ R) (U : B) (v₁ v₂ : B × B) :
    ballMetric τ U U v₁ v₂ =
      InfoGeometry.ModularForms.OperatorSiegel.paraMetric τ U v₁ v₂ :=
  rfl

/-- Diagonal specialization `A₁ = A₂ = U` recovers `OperatorSiegel.paraSymp`. -/
theorem ballSymp_diag_eq_paraSymp (τ : B →+ R) (U : B) (v₁ v₂ : B × B) :
    ballSymp τ U U v₁ v₂ =
      InfoGeometry.ModularForms.OperatorSiegel.paraSymp τ U v₁ v₂ :=
  rfl

/-- **Slice 1 (Lagrangian / Fisher–Rao graph `δd = H * δc * H` at `A₁ = A₂ = 1`):**
Pulling back onto a symmetric operator graph kills `ballSymp` identically under cyclic `τ`. -/
theorem slice1_legendre_symp_zero (τ : B →+ R) (hcyc : ∀ x y : B, τ (x * y) = τ (y * x))
    (H δc₁ δc₂ : B) :
    ballSymp τ 1 1 (δc₁, H * δc₁ * H) (δc₂, H * δc₂ * H) = 0 := by
  unfold ballSymp ballHessian
  simp only [one_mul, mul_one]
  have hsym : τ (δc₁ * (H * δc₂ * H)) = τ (δc₂ * (H * δc₁ * H)) := by
    calc τ (δc₁ * (H * δc₂ * H)) = τ ((δc₁ * H) * (δc₂ * H)) := by noncomm_ring
      _ = τ ((δc₂ * H) * (δc₁ * H)) := hcyc _ _
      _ = τ (δc₂ * (H * δc₁ * H)) := by noncomm_ring
  rw [hsym, sub_self]

/-- **Slice 1 (Lagrangian / Fisher–Rao graph `δd = H * δc * H` at `A₁ = A₂ = 1`):**
Pulling back onto a symmetric operator graph doubles the symmetric Hessian pairing. -/
theorem slice1_legendre_metric_double (τ : B →+ R) (hcyc : ∀ x y : B, τ (x * y) = τ (y * x))
    (H δc₁ δc₂ : B) :
    ballMetric τ 1 1 (δc₁, H * δc₁ * H) (δc₂, H * δc₂ * H) =
      τ (δc₁ * (H * δc₂ * H)) + τ (δc₁ * (H * δc₂ * H)) := by
  unfold ballMetric ballHessian
  simp only [one_mul, mul_one]
  have hsym : τ (δc₂ * (H * δc₁ * H)) = τ (δc₁ * (H * δc₂ * H)) := by
    calc τ (δc₂ * (H * δc₁ * H)) = τ ((δc₂ * H) * (δc₁ * H)) := by noncomm_ring
      _ = τ ((δc₁ * H) * (δc₂ * H)) := hcyc _ _
      _ = τ (δc₁ * (H * δc₂ * H)) := by noncomm_ring
  rw [hsym]

end ThreeSliceCore

section ConjugateSlices

variable {B : Type*} [Ring B] [StarRing B]
variable {R : Type*} [AddCommGroup R]

/-- **Slice 2 (Hyperbolic Krein–Bergman `d = +c⋆`):**
On `v₁ = (1, 1⋆)` and `v₂ = (I, I⋆)` with `I⋆ = -I`, `ballSymp` evaluates to `-(2 : ℤ) • τ I`,
proving `i⋆ ω ≠ 0` whenever `(2 : ℤ) • τ I ≠ 0`. -/
theorem slice2_bergman_symp_witness (τ : B →+ R) {I : B} (hI : star I = -I) :
    ballSymp τ 1 1 (1, star (1 : B)) (I, star I) = -((2 : ℤ) • τ I) := by
  unfold ballSymp ballHessian
  rw [star_one, hI]
  simp only [one_mul, mul_one, mul_neg, map_neg, two_zsmul]
  abel

/-- **Slice 3 (Elliptic Fubini–Study / Quillen `d = -c⋆`):**
Substituting `d = -star c` flips the potential denominator `1 - c * d` to `1 + c * star c`. -/
theorem slice3_quillen_denominator (c : B) :
    1 - c * (-star c) = 1 + c * star c ∧ 1 - (-star c) * c = 1 + star c * c := by
  constructor <;> noncomm_ring

/-- **Slice 3 vs. Slice 2 Sign Flip:**
Replacing `d = +c⋆` by `d = -c⋆` negates both `ballMetric` and `ballSymp`. -/
theorem slice3_quillen_negates_slice2 (τ : B →+ R) (A₁ A₂ u v : B) :
    ballMetric τ A₁ A₂ (u, -star u) (v, -star v) =
      -ballMetric τ A₁ A₂ (u, star u) (v, star v) ∧
    ballSymp τ A₁ A₂ (u, -star u) (v, -star v) =
      -ballSymp τ A₁ A₂ (u, star u) (v, star v) := by
  unfold ballMetric ballSymp ballHessian
  simp only [mul_neg, map_neg]
  constructor <;> abel

end ConjugateSlices

section MatrixWitness

/-- Skew-adjoint 2×2 real complex-structure matrix `I_mat = !![0, -1; 1, 0]`. -/
def I_mat : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]

lemma I_mat_star : star I_mat = -I_mat := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [I_mat, Matrix.star_apply]

/-- Skew-trace additive functional `M ↦ M 0 1 - M 1 0` on `M₂(ℝ)` separating `I_mat`. -/
def tauAntiDiag : Matrix (Fin 2) (Fin 2) ℝ →+ ℝ where
  toFun M := M 0 1 - M 1 0
  map_zero' := by simp
  map_add' A B := by simp only [Matrix.add_apply]; abel

lemma tauAntiDiag_I_mat : tauAntiDiag I_mat = -2 := by
  simp [tauAntiDiag, I_mat]
  norm_num

lemma neg_two_smul_tauAntiDiag_I_mat_ne_zero : -((2 : ℤ) • tauAntiDiag I_mat) ≠ 0 := by
  rw [tauAntiDiag_I_mat]
  norm_num

/-- Non-vacuity witness for Slice 2 on `Matrix (Fin 2) (Fin 2) ℝ`:
`ballSymp tauAntiDiag 1 1 (1, star 1) (I_mat, star I_mat) = 4 ≠ 0`. -/
theorem slice2_matrix_symp_ne_zero :
    ballSymp tauAntiDiag 1 1 (1, star (1 : Matrix (Fin 2) (Fin 2) ℝ)) (I_mat, star I_mat) ≠ 0 := by
  rw [slice2_bergman_symp_witness tauAntiDiag I_mat_star]
  exact neg_two_smul_tauAntiDiag_I_mat_ne_zero

/-- Slice 1 vanishing on `Matrix (Fin 2) (Fin 2) ℝ` with the standard cyclic matrix trace. -/
theorem slice1_matrix_trace_symp_zero (H δc₁ δc₂ : Matrix (Fin 2) (Fin 2) ℝ) :
    ballSymp (Matrix.traceAddMonoidHom (Fin 2) ℝ) 1 1
      (δc₁, H * δc₁ * H) (δc₂, H * δc₂ * H) = 0 :=
  slice1_legendre_symp_zero (Matrix.traceAddMonoidHom (Fin 2) ℝ)
    (fun x y => Matrix.trace_mul_comm x y) H δc₁ δc₂

end MatrixWitness

end InfoGeometry.Canonical.ParaKahlerThreeSliceTaxonomy

end
