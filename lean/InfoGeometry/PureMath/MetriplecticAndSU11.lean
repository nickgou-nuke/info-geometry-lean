/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Abstract Metriplectic Bracket Systems and `su(1,1)` Quadratic Trichotomy

Pure mathematical formalization of:
1. Abstract metriplectic bracket systems `(A, pois, metr, H, S)` with skew-symmetric
   bracket `pois` (`S` in its kernel) and symmetric positive-semidefinite bracket
   `metr` (`H` in its kernel), establishing `conserves_H`, `evol_S_eq`, and `monotone_S`.
2. Explicit `su(1,1)` matrix elements `su11Elem r η = [[i r, η], [η*, -i r]]`, their
   quadratic identity `β² = (|η|² - r²) I₂`, strict negativity on the elliptic cone
   `|η|² < r²`, square-zero nilpotency on the boundary `|η|² = r²`, and the
   hyperboloid invariant `J₁² - J₂² - J₃² = ρ²` on the open unit disk.
3. Explicit non-commutativity witness in `su(1,1)`.
-/

set_option autoImplicit false

namespace InfoGeometry.PureMath.MetriplecticAndSU11

section AbstractMetriplectic

variable {A : Type*} [AddCommGroup A] [Preorder A]

/-- Pure algebraic metriplectic bracket system: a skew-symmetric bracket `pois`
    with distinguished invariant `S`, and a symmetric positive-semidefinite
    bracket `metr` with distinguished invariant `H`. -/
structure MetriplecticSystem (A : Type*) [AddCommGroup A] [Preorder A] where
  pois : A → A → A
  metr : A → A → A
  H : A
  S : A
  pois_add_right : ∀ f g₁ g₂, pois f (g₁ + g₂) = pois f g₁ + pois f g₂
  metr_add_right : ∀ f g₁ g₂, metr f (g₁ + g₂) = metr f g₁ + metr f g₂
  pois_self : ∀ f, pois f f = 0
  pois_skew : ∀ f g, pois f g = -pois g f
  metr_symm : ∀ f g, metr f g = metr g f
  metr_nonneg : ∀ f, 0 ≤ metr f f
  S_casimir_pois : ∀ f, pois f S = 0
  H_casimir_metr : ∀ f, metr f H = 0

namespace MetriplecticSystem

variable (M : MetriplecticSystem A)

/-- Combined bracket `{{f, g}} = {f, g} + (f, g)`. -/
def bracket (f g : A) : A := M.pois f g + M.metr f g

/-- Decomposition `{{f, H + S}} = {f, H} + (f, S)`. -/
theorem bracket_free_eq (f : A) :
    M.bracket f (M.H + M.S) = M.pois f M.H + M.metr f M.S := by
  dsimp [bracket]
  rw [M.pois_add_right, M.metr_add_right, M.S_casimir_pois, M.H_casimir_metr,
      add_zero, zero_add]

/-- Exact conservation `{{H, H + S}} = 0`. -/
theorem conserves_h : M.bracket M.H (M.H + M.S) = 0 := by
  rw [M.bracket_free_eq, M.pois_self, M.metr_symm, M.H_casimir_metr, add_zero]

/-- Exact monotone evolution identity `{{S, H + S}} = (S, S)`. -/
theorem evol_s_eq : M.bracket M.S (M.H + M.S) = M.metr M.S M.S := by
  have hSH : M.pois M.S M.H = 0 := by
    rw [M.pois_skew, M.S_casimir_pois, neg_zero]
  rw [M.bracket_free_eq, hSH, zero_add]

theorem monotone_s : 0 ≤ M.bracket M.S (M.H + M.S) := by
  rw [M.evol_s_eq]
  exact M.metr_nonneg M.S

/-- Concrete non-vacuous witness on `ℝ` with `H = 0`, `S = 1`, `pois = 0`, `metr f g = f * g`. -/
def canonicalReal : MetriplecticSystem ℝ where
  pois := fun _ _ => 0
  metr := fun f g => f * g
  H := 0
  S := 1
  pois_add_right := by intros; simp
  metr_add_right := by intros; ring
  pois_self := by intros; rfl
  pois_skew := by intros; simp
  metr_symm := by intros; ring
  metr_nonneg := fun f => mul_self_nonneg f
  S_casimir_pois := by intros; rfl
  H_casimir_metr := by intros; ring

theorem canonical_real_strict_monotone_s :
    0 < canonicalReal.bracket canonicalReal.S (canonicalReal.H + canonicalReal.S) := by
  rw [canonicalReal.evol_s_eq]
  norm_num [canonicalReal]

end MetriplecticSystem

instance : Inhabited (MetriplecticSystem ℝ) := ⟨MetriplecticSystem.canonicalReal⟩

end AbstractMetriplectic

section SU11Archetype

/-- Element `β(r, η) = [[i r, η], [η*, -i r]]` in `su(1, 1)`. -/
def su11Elem (r : ℝ) (η : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 0 => Complex.I * (r : ℂ)
    | 0, 1 => η
    | 1, 0 => starRingEnd ℂ η
    | 1, 1 => -(Complex.I * (r : ℂ))

/-- Exact quadratic identity `β² = (|η|² - r²) I₂`. -/
theorem su11_elem_sq (r : ℝ) (η : ℂ) :
    su11Elem r η * su11Elem r η =
      (((Complex.normSq η - r ^ 2 : ℝ) : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (apply Complex.ext <;>
      simp [su11Elem, Matrix.mul_apply, Fin.sum_univ_two, Complex.normSq_apply, pow_two] <;>
      ring)

/-- Boundary characterization: on `|η|² = r²`, `su11Elem r η` is square-zero. -/
theorem su11_elem_sq_zero_of_null (r : ℝ) (η : ℂ) (h : Complex.normSq η = r ^ 2) :
    su11Elem r η * su11Elem r η = 0 := by
  rw [su11_elem_sq, h, sub_self, Complex.ofReal_zero, zero_smul]

/-- Elliptic cone characterization: for `|η|² < r²`, the scalar factor in `β² = c I₂`
    is strictly negative (`c = |η|² - r² < 0`). -/
theorem su11_elem_elliptic_neg_eigen (r : ℝ) (η : ℂ) (h : Complex.normSq η < r ^ 2) :
    Complex.normSq η - r ^ 2 < 0 ∧
      su11Elem r η * su11Elem r η =
        (((Complex.normSq η - r ^ 2 : ℝ) : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
  ⟨sub_neg.mpr h, su11_elem_sq r η⟩

/-- Exact hyperboloid invariant `J₁² - J₂² - J₃² = ρ²` on the open unit disk `x² + y² < 1`. -/
theorem su11_moment_hyperboloid (ρ x y : ℝ) (h : 1 - (x ^ 2 + y ^ 2) ≠ 0) :
    let d := 1 - (x ^ 2 + y ^ 2)
    let J1 := ρ * (1 + (x ^ 2 + y ^ 2)) / d
    let J2 := ρ * (2 * y) / d
    let J3 := -(ρ * (2 * x)) / d
    J1 ^ 2 - J2 ^ 2 - J3 ^ 2 = ρ ^ 2 := by
  intro d J1 J2 J3
  dsimp [J1, J2, J3, d]
  field_simp [h]
  ring

/-- Non-commutativity witness in `su(1, 1)`. -/
theorem su11_noncomm_witness :
    su11Elem 1 0 * su11Elem 0 1 ≠ su11Elem 0 1 * su11Elem 1 0 := by
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 0 1).im) h
  simp [su11Elem, Matrix.mul_apply, Fin.sum_univ_two] at h01
  linarith

/-- Explicit existential non-commutativity witness on `Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem mat2_complex_noncomm :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A :=
  ⟨su11Elem 1 0, su11Elem 0 1, su11_noncomm_witness⟩

end SU11Archetype

#print axioms MetriplecticSystem.bracket_free_eq
#print axioms MetriplecticSystem.conserves_h
#print axioms MetriplecticSystem.evol_s_eq
#print axioms MetriplecticSystem.monotone_s
#print axioms MetriplecticSystem.canonical_real_strict_monotone_s
#print axioms su11_elem_sq
#print axioms su11_elem_sq_zero_of_null
#print axioms su11_elem_elliptic_neg_eigen
#print axioms su11_moment_hyperboloid
#print axioms su11_noncomm_witness
#print axioms mat2_complex_noncomm

end InfoGeometry.PureMath.MetriplecticAndSU11
