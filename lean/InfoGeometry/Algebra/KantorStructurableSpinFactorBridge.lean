/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Algebra.KantorTripleFiveGrading
import InfoGeometry.Algebra.FreudenthalKantorTripleSystem
import InfoGeometry.Algebra.ChakravalaGA
import InfoGeometry.Architecture.SpinFactor
import InfoGeometry.OperatorAlgebra.PeirceSpine.Kantor5GradedJacobiAudit
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Star.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Structurable Algebras, Para-Kähler Spin Factors, and Koszul-Graded Kantor Realizations

Formalizes:
1. Allison's structurable algebra `(A, inv)` and induced `KantorTripleSystem`, plus trace-form
   associator symmetry (`structurable_trace_form_associator_symm`).
2. Para-Kähler symmetric spin factor `SpinFactorAlgebra` with `jmul_comm`, `jmul_one`,
   `jmul_jordan_identity`, and split-complex extension bridging to `SpinFactor.spinFactor_poly_identity`.
3. Koszul-signed graded tensor product using `ChakravalaGA.Parity` and `koszulSign`,
   `koszul_graded_assoc`, and 5-graded Kantor realizations on `J ⊗ S` contrasted with
   `Kantor5GradedJacobiAudit.jacobi_failure`.
-/

set_option autoImplicit false

open InfoGeometry.Algebra.KantorTripleFiveGrading
open InfoGeometry.Algebra
open _root_.ChakravalaGA

namespace InfoGeometry.Algebra.KantorStructurableSpinFactorBridge

section Structurable

/-- Nonassociative associator `[x, y, z] = (x * y) * z - x * (y * z)`. -/
def nonAssocAssociator {A : Type*} [NonAssocRing A] (x y z : A) : A :=
  (x * y) * z - x * (y * z)

/-- Teichmüller 4-cocycle identity in any nonassociative ring. -/
theorem teichmuller_identity {A : Type*} [NonAssocRing A] (x y z w : A) :
    nonAssocAssociator (x * y) z w - nonAssocAssociator x (y * z) w +
        nonAssocAssociator x y (z * w) =
      x * nonAssocAssociator y z w + nonAssocAssociator x y z * w := by
  dsimp [nonAssocAssociator]
  rw [mul_sub, sub_mul]
  abel

/-- Structurable triple product `V(x, y, z) = (x * inv y) * z + (z * inv y) * x - (z * inv x) * y`. -/
def structurableV {R A : Type*} [CommRing R] [NonAssocRing A] [Module R A]
    (inv : A →ₗ[R] A) (x y z : A) : A :=
  (x * inv y) * z + (z * inv y) * x - (z * inv x) * y

/-- Allison's structurable algebra `(A, inv)` over a commutative ring `R`. -/
class StructurableAlgebra (R A : Type*) [CommRing R] [NonAssocRing A] [Module R A] where
  inv : A →ₗ[R] A
  inv_involutive :
    ∀ x : A, inv (inv x) = x
  inv_mul :
    ∀ x y : A, inv (x * y) = inv y * inv x
  inv_one :
    inv (1 : A) = 1
  smul_mul_left :
    ∀ (r : R) (x y : A), (r • x) * y = r • (x * y)
  mul_smul_right :
    ∀ (r : R) (x y : A), x * (r • y) = r • (x * y)
  structurable_deriv :
    ∀ u v x y z : A,
      structurableV inv u v (structurableV inv x y z) -
          structurableV inv x y (structurableV inv u v z) =
        structurableV inv (structurableV inv u v x) y z -
          structurableV inv x (structurableV inv v u y) z
  structurable_skew_second :
    ∀ u v x y z : A,
      let s := u * inv v - v * inv u
      structurableV inv (s * x) z y - structurableV inv y z (s * x) =
        structurableV inv y x (s * z) + s * structurableV inv x y z

section StructurableToKantor

variable {R A : Type*} [CommRing R] [NonAssocRing A] [Module R A] [S : StructurableAlgebra R A]

theorem structurableV_add_left (x₁ x₂ y z : A) :
    structurableV S.inv (x₁ + x₂) y z =
      structurableV S.inv x₁ y z + structurableV S.inv x₂ y z := by
  dsimp [structurableV]
  rw [add_mul, add_mul, mul_add, map_add, mul_add, add_mul]
  abel

theorem structurableV_smul_left (r : R) (x y z : A) :
    structurableV S.inv (r • x) y z = r • structurableV S.inv x y z := by
  dsimp [structurableV]
  rw [S.smul_mul_left, S.smul_mul_left, S.mul_smul_right, map_smul, S.mul_smul_right,
    S.smul_mul_left, smul_sub, smul_add]

theorem structurableV_add_middle (x y₁ y₂ z : A) :
    structurableV S.inv x (y₁ + y₂) z =
      structurableV S.inv x y₁ z + structurableV S.inv x y₂ z := by
  dsimp [structurableV]
  rw [map_add, mul_add, mul_add, add_mul, add_mul, mul_add]
  abel

theorem structurableV_smul_middle (r : R) (x y z : A) :
    structurableV S.inv x (r • y) z = r • structurableV S.inv x y z := by
  dsimp [structurableV]
  rw [map_smul, S.mul_smul_right, S.smul_mul_left, S.mul_smul_right, S.smul_mul_left,
    S.mul_smul_right, smul_sub, smul_add]

theorem structurableV_add_right (x y z₁ z₂ : A) :
    structurableV S.inv x y (z₁ + z₂) =
      structurableV S.inv x y z₁ + structurableV S.inv x y z₂ := by
  dsimp [structurableV]
  rw [mul_add, add_mul, add_mul, add_mul, add_mul]
  abel

theorem structurableV_smul_right (r : R) (x y z : A) :
    structurableV S.inv x y (r • z) = r • structurableV S.inv x y z := by
  dsimp [structurableV]
  rw [S.mul_smul_right, S.smul_mul_left, S.smul_mul_left, S.smul_mul_left, S.smul_mul_left,
    smul_sub, smul_add]

/-- The skew-antisymmetrizer `V(u, z, v) - V(v, z, u)` collapses to left multiplication by `u * v̄ - v * ū`. -/
theorem structurableV_skew_collapse (u v z : A) :
    structurableV S.inv u z v - structurableV S.inv v z u =
      (u * S.inv v - v * S.inv u) * z := by
  dsimp [structurableV]
  rw [sub_mul]
  abel

/-- Every structurable algebra induces a 5-graded `KantorTripleSystem` via `V(x, y, z)`. -/
def structurable_induces_kantorTriple : KantorTripleSystem R A where
  triple := structurableV S.inv
  triple_add_left := structurableV_add_left
  triple_smul_left := structurableV_smul_left
  triple_add_middle := structurableV_add_middle
  triple_smul_middle := structurableV_smul_middle
  triple_add_right := structurableV_add_right
  triple_smul_right := structurableV_smul_right
  first_identity := S.structurable_deriv
  second_identity := fun u v x y z => by
    rw [structurableV_skew_collapse u v x, structurableV_skew_collapse u v z,
      structurableV_skew_collapse u v (structurableV S.inv x y z)]
    exact S.structurable_skew_second u v x y z

/-- Trace pairing `τ(x * inv y)` on a structurable algebra. -/
def structurableTraceForm (τ : A →ₗ[R] R) (x y : A) : R :=
  τ (x * S.inv y)

/-- Symmetry of the structurable trace form when `τ` is involution- and commutator-invariant. -/
theorem structurableTraceForm_symm (τ : A →ₗ[R] R)
    (h_inv : ∀ a : A, τ (S.inv a) = τ a)
    (x y : A) :
    structurableTraceForm τ x y = structurableTraceForm τ y x := by
  dsimp [structurableTraceForm]
  calc
    τ (x * S.inv y) = τ (S.inv (x * S.inv y)) := (h_inv (x * S.inv y)).symm
    _ = τ (S.inv (S.inv y) * S.inv x) := by rw [S.inv_mul]
    _ = τ (y * S.inv x) := by rw [S.inv_involutive]

/-- Associator trace symmetry and adjoint symmetry of `V(x, y, ·)` under an associative trace `τ`. -/
theorem structurable_trace_form_associator_symm (τ : A →ₗ[R] R)
    (h_cyc : ∀ a b : A, τ (a * b) = τ (b * a))
    (h_assoc : ∀ a b c : A, τ (nonAssocAssociator a b c) = 0)
    (x y z w : A) :
    τ (nonAssocAssociator x y z * w) = -τ (x * nonAssocAssociator y z w) ∧
      structurableTraceForm τ (structurableV S.inv x y z) w =
        structurableTraceForm τ z (structurableV S.inv y x w) := by
  have h_assoc_eq : ∀ a b c : A, τ ((a * b) * c) = τ (a * (b * c)) := fun a b c => by
    have h0 := h_assoc a b c
    dsimp [nonAssocAssociator] at h0
    rw [map_sub] at h0
    exact sub_eq_zero.mp h0
  constructor
  · have ht := congrArg τ (teichmuller_identity x y z w)
    rw [map_add, map_sub, map_add, h_assoc (x * y) z w, h_assoc x (y * z) w,
      h_assoc x y (z * w), sub_zero, zero_add] at ht
    exact eq_neg_of_add_eq_zero_right ht.symm
  · dsimp [structurableTraceForm, structurableV]
    rw [sub_mul, add_mul, map_sub, map_add]
    have h_inv_triple :
        S.inv ((y * S.inv x) * w + (w * S.inv x) * y - (w * S.inv y) * x) =
          S.inv w * (x * S.inv y) + S.inv y * (x * S.inv w) - S.inv x * (y * S.inv w) := by
      rw [map_sub, map_add, S.inv_mul, S.inv_mul, S.inv_mul, S.inv_mul, S.inv_mul, S.inv_mul,
        S.inv_involutive, S.inv_involutive]
    rw [h_inv_triple, mul_sub, mul_add, map_sub, map_add]
    have t1 : τ (((x * S.inv y) * z) * S.inv w) = τ (z * (S.inv w * (x * S.inv y))) := by
      rw [h_assoc_eq, h_cyc (x * S.inv y) (z * S.inv w), h_assoc_eq]
    have t2 : τ (((z * S.inv y) * x) * S.inv w) = τ (z * (S.inv y * (x * S.inv w))) := by
      rw [h_assoc_eq, h_assoc_eq]
    have t3 : τ (((z * S.inv x) * y) * S.inv w) = τ (z * (S.inv x * (y * S.inv w))) := by
      rw [h_assoc_eq, h_assoc_eq]
    rw [t1, t2, t3]

end StructurableToKantor

/-- Every associative `*`-algebra `[Ring A] [StarRing A]` with linear `star` is structurable. -/
@[instance_reducible]
def starRingToStructurable (R A : Type*) [CommRing R] [Ring A] [Algebra R A] [StarRing A]
    (h_star_smul : ∀ (r : R) (x : A), star (r • x) = r • star x) :
    StructurableAlgebra R A where
  inv :=
    { toFun := star
      map_add' := star_add
      map_smul' := h_star_smul }
  inv_involutive := star_star
  inv_mul := star_mul
  inv_one := star_one A
  smul_mul_left := fun r x y => smul_mul_assoc r x y
  mul_smul_right := fun r x y => mul_smul_comm r x y
  structurable_deriv := fun u v x y z => by
    dsimp [structurableV]
    simp only [star_add, star_sub, star_mul, star_star]
    noncomm_ring
  structurable_skew_second := fun u v x y z => by
    dsimp [structurableV]
    simp only [star_sub, star_mul, star_star]
    noncomm_ring

/-- Concrete noncommutative inhabitant: `Matrix (Fin 2) (Fin 2) ℝ` with transpose involution. -/
noncomputable instance instStructurableMat2R :
    StructurableAlgebra ℝ (Matrix (Fin 2) (Fin 2) ℝ) :=
  starRingToStructurable ℝ (Matrix (Fin 2) (Fin 2) ℝ) (fun r M => by
    ext i j
    simp [Matrix.star_apply])

private def mat2E01 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
private def mat2E10 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 1, 0]

/-- Non-commutativity witness for `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem mat2R_noncomm_witness :
    mat2E01 * mat2E10 ≠ mat2E10 * mat2E01 := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp [mat2E01, mat2E10, Matrix.mul_apply, Fin.sum_univ_two] at h00

/-- Non-triviality witness for the `KantorTripleSystem` induced on `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem mat2R_structurable_K_nonzero :
    (structurable_induces_kantorTriple (R := ℝ) (A := Matrix (Fin 2) (Fin 2) ℝ)).K
        !![0, 1; 0, 0] (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 ≠ 0 := by
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) h
  have hinv_u : StructurableAlgebra.inv (R := ℝ) !![(0 : ℝ), 1; 0, 0] = !![0, 0; 1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [StructurableAlgebra.inv, Matrix.star_apply]
  have hinv_1 : StructurableAlgebra.inv (R := ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 :=
    StructurableAlgebra.inv_one
  have hK :
      (structurable_induces_kantorTriple (R := ℝ) (A := Matrix (Fin 2) (Fin 2) ℝ)).K
          !![0, 1; 0, 0] (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 =
        !![(0 : ℝ), 1; -1, 0] := by
    rw [KantorTripleSystem.K_apply]
    change structurableV (StructurableAlgebra.inv (R := ℝ) (A := Matrix (Fin 2) (Fin 2) ℝ))
        !![0, 1; 0, 0] 1 1 -
      structurableV (StructurableAlgebra.inv (R := ℝ) (A := Matrix (Fin 2) (Fin 2) ℝ))
        1 1 !![0, 1; 0, 0] = !![(0 : ℝ), 1; -1, 0]
    rw [structurableV_skew_collapse, hinv_u, hinv_1]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [hK] at h01
  norm_num at h01

end Structurable

section SpinFactorSection

/-- Symmetric spin factor Jordan algebra `J(V, B)` with unit `e` and symmetric form `B`. -/
structure SpinFactorAlgebra (V : Type*) [AddCommGroup V] [Module ℝ V] where
  e : V
  B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ
  B_symm :
    ∀ x y : V, B x y = B y x
  B_unit :
    B e e = 1

namespace SpinFactorAlgebra

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (S : SpinFactorAlgebra V)

/-- Spin factor Jordan product `x ∘ y = B(x, e) y + B(y, e) x - B(x, y) e`. -/
def jmul (x y : V) : V :=
  S.B x S.e • y + S.B y S.e • x - S.B x y • S.e

theorem jmul_comm (x y : V) : S.jmul x y = S.jmul y x := by
  dsimp [jmul]
  rw [S.B_symm x y, add_comm (S.B x S.e • y) (S.B y S.e • x)]

theorem jmul_one (x : V) : S.jmul x S.e = x := by
  dsimp [jmul]
  rw [S.B_unit, one_smul]
  abel

theorem one_jmul (x : V) : S.jmul S.e x = x := by
  rw [S.jmul_comm, S.jmul_one]

theorem jmul_add_left (x₁ x₂ y : V) :
    S.jmul (x₁ + x₂) y = S.jmul x₁ y + S.jmul x₂ y := by
  dsimp [jmul]
  simp only [map_add, LinearMap.add_apply, add_smul, smul_add]
  abel

theorem jmul_smul_left (r : ℝ) (x y : V) :
    S.jmul (r • x) y = r • S.jmul x y := by
  dsimp [jmul]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, smul_sub, smul_add, smul_smul]
  rw [mul_comm r (S.B y S.e)]

theorem jmul_add_right (x y₁ y₂ : V) :
    S.jmul x (y₁ + y₂) = S.jmul x y₁ + S.jmul x y₂ := by
  rw [S.jmul_comm x (y₁ + y₂), S.jmul_add_left, S.jmul_comm y₁ x, S.jmul_comm y₂ x]

theorem jmul_smul_right (r : ℝ) (x y : V) :
    S.jmul x (r • y) = r • S.jmul x y := by
  rw [S.jmul_comm x (r • y), S.jmul_smul_left, S.jmul_comm y x]

theorem jmul_self_eq (x : V) :
    S.jmul x x = (2 * S.B x S.e) • x - S.B x x • S.e := by
  dsimp [jmul]
  rw [two_mul, add_smul]

/-- Fundamental Jordan identity `(x² ∘ y) ∘ x = x² ∘ (y ∘ x)` in any spin factor. -/
theorem jmul_jordan_identity (x y : V) :
    S.jmul (S.jmul (S.jmul x x) y) x = S.jmul (S.jmul x x) (S.jmul y x) := by
  rw [S.jmul_self_eq x]
  have hL :
      S.jmul (S.jmul ((2 * S.B x S.e) • x - S.B x x • S.e) y) x =
        (2 * S.B x S.e) • S.jmul (S.jmul x y) x - S.B x x • S.jmul y x := by
    rw [sub_eq_add_neg, S.jmul_add_left, S.jmul_smul_left, ← neg_smul, S.jmul_smul_left,
      S.one_jmul, S.jmul_add_left, S.jmul_smul_left, S.jmul_smul_left, neg_smul]
    abel
  have hR :
      S.jmul ((2 * S.B x S.e) • x - S.B x x • S.e) (S.jmul y x) =
        (2 * S.B x S.e) • S.jmul x (S.jmul y x) - S.B x x • S.jmul y x := by
    rw [sub_eq_add_neg, S.jmul_add_left, S.jmul_smul_left, ← neg_smul, S.jmul_smul_left,
      S.one_jmul, neg_smul]
    abel
  rw [hL, hR, S.jmul_comm (S.jmul x y) x, S.jmul_comm x y]

/-- Split-complex numbers `ℝ ⊕ jℝ` with `j² = 1` and conjugation `j̄ = -j`. -/
def splitComplexMul (z w : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 * w.1 + z.2 * w.2, z.1 * w.2 + z.2 * w.1)

def splitComplexConj (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1, -z.2)

theorem splitComplex_j_sq : splitComplexMul (0, 1) (0, 1) = (1, 0) := by
  dsimp [splitComplexMul]
  ext <;> ring

/-- Split-complex norm-determinant extension of the spin factor and bridge to
`InfoGeometry.Architecture.SpinFactor.spinFactor_poly_identity`. -/
theorem spinFactor_splitComplex_extension
    {E : Type*} [NormedAddCommGroup E] (x : E) (z : ℝ × ℝ) :
    (1 - 2 * ‖x‖ ^ 2 + ‖x‖ ^ 4) * (splitComplexMul z (splitComplexConj z)).1 =
      ((1 - ‖x‖ ^ 2) * z.1) ^ 2 - ((1 - ‖x‖ ^ 2) * z.2) ^ 2 := by
  have hpoly := InfoGeometry.Architecture.SpinFactor.spinFactor_poly_identity x
  dsimp [splitComplexMul, splitComplexConj]
  rw [hpoly]
  ring

end SpinFactorAlgebra

/-- Concrete 1+1D Minkowski spin factor on `ℝ × ℝ` with `e = (1, 0)` and `B((x₀, x₁), (y₀, y₁)) = x₀y₀ - x₁y₁`. -/
def minkowski2SpinFactor : SpinFactorAlgebra (ℝ × ℝ) where
  e := (1, 0)
  B :=
    { toFun := fun x =>
        { toFun := fun y => x.1 * y.1 - x.2 * y.2
          map_add' := fun y₁ y₂ => by dsimp; ring
          map_smul' := fun r y => by dsimp; ring }
      map_add' := fun x₁ x₂ => by
        apply LinearMap.ext; intro y
        dsimp; ring
      map_smul' := fun r x => by
        apply LinearMap.ext; intro y
        dsimp; ring }
  B_symm := fun x y => by dsimp; ring
  B_unit := by norm_num

end SpinFactorSection

section KoszulGradedTensor

/-- A `ℤ₂`-graded associative algebra over `R` split explicitly into `Parity` sectors. -/
structure Z2GradedAlgebra (R A₀ A₁ : Type*) [CommRing R]
    [AddCommGroup A₀] [Module R A₀] [AddCommGroup A₁] [Module R A₁] where
  mulEE : A₀ →ₗ[R] A₀ →ₗ[R] A₀
  mulEO : A₀ →ₗ[R] A₁ →ₗ[R] A₁
  mulOE : A₁ →ₗ[R] A₀ →ₗ[R] A₁
  mulOO : A₁ →ₗ[R] A₁ →ₗ[R] A₀
  oneE : A₀
  assocEEE :
    ∀ a b c : A₀, mulEE (mulEE a b) c = mulEE a (mulEE b c)
  assocEEO :
    ∀ (a b : A₀) (c : A₁), mulEO (mulEE a b) c = mulEO a (mulEO b c)
  assocEOE :
    ∀ (a : A₀) (b : A₁) (c : A₀), mulOE (mulEO a b) c = mulEO a (mulOE b c)
  assocEOO :
    ∀ (a : A₀) (b c : A₁), mulOO (mulEO a b) c = mulEE a (mulOO b c)
  assocOEE :
    ∀ (a : A₁) (b c : A₀), mulOE (mulOE a b) c = mulOE a (mulEE b c)
  assocOEO :
    ∀ (a : A₁) (b : A₀) (c : A₁), mulOO (mulOE a b) c = mulOO a (mulEO b c)
  assocOOE :
    ∀ (a b : A₁) (c : A₀), mulEE (mulOO a b) c = mulOO a (mulOE b c)
  assocOOO :
    ∀ a b c : A₁, mulEO (mulOO a b) c = mulOE a (mulOO b c)

/-- Homogeneous graded element in the graded tensor product `A ⊗̂ B`. -/
inductive GradedPureTensor (A₀ A₁ B₀ B₁ : Type*) where
  | ee : A₀ → B₀ → GradedPureTensor A₀ A₁ B₀ B₁
  | eo : A₀ → B₁ → GradedPureTensor A₀ A₁ B₀ B₁
  | oe : A₁ → B₀ → GradedPureTensor A₀ A₁ B₀ B₁
  | oo : A₁ → B₁ → GradedPureTensor A₀ A₁ B₀ B₁

/-- Koszul-signed graded multiplication on pure tensors `(a₁ ⊗̂ b₁) * (a₂ ⊗̂ b₂)`. -/
def gradedPureMul {R A₀ A₁ B₀ B₁ : Type*} [CommRing R]
    [AddCommGroup A₀] [Module R A₀] [AddCommGroup A₁] [Module R A₁]
    [AddCommGroup B₀] [Module R B₀] [AddCommGroup B₁] [Module R B₁]
    (GA : Z2GradedAlgebra R A₀ A₁) (GB : Z2GradedAlgebra R B₀ B₁) :
    GradedPureTensor A₀ A₁ B₀ B₁ → GradedPureTensor A₀ A₁ B₀ B₁ →
      GradedPureTensor A₀ A₁ B₀ B₁
  | .ee a₁ b₁, .ee a₂ b₂ =>
      .ee (GA.mulEE a₁ a₂) (koszulSign (R := R) .even .even • GB.mulEE b₁ b₂)
  | .ee a₁ b₁, .eo a₂ b₂ =>
      .eo (GA.mulEE a₁ a₂) (koszulSign (R := R) .even .even • GB.mulEO b₁ b₂)
  | .ee a₁ b₁, .oe a₂ b₂ =>
      .oe (GA.mulEO a₁ a₂) (koszulSign (R := R) .even .odd • GB.mulEE b₁ b₂)
  | .ee a₁ b₁, .oo a₂ b₂ =>
      .oo (GA.mulEO a₁ a₂) (koszulSign (R := R) .even .odd • GB.mulEO b₁ b₂)
  | .eo a₁ b₁, .ee a₂ b₂ =>
      .eo (GA.mulEE a₁ a₂) (koszulSign (R := R) .odd .even • GB.mulOE b₁ b₂)
  | .eo a₁ b₁, .eo a₂ b₂ =>
      .ee (GA.mulEE a₁ a₂) (koszulSign (R := R) .odd .even • GB.mulOO b₁ b₂)
  | .eo a₁ b₁, .oe a₂ b₂ =>
      .oo (GA.mulEO a₁ a₂) (koszulSign (R := R) .odd .odd • GB.mulOE b₁ b₂)
  | .eo a₁ b₁, .oo a₂ b₂ =>
      .oe (GA.mulEO a₁ a₂) (koszulSign (R := R) .odd .odd • GB.mulOO b₁ b₂)
  | .oe a₁ b₁, .ee a₂ b₂ =>
      .oe (GA.mulOE a₁ a₂) (koszulSign (R := R) .even .even • GB.mulEE b₁ b₂)
  | .oe a₁ b₁, .eo a₂ b₂ =>
      .oo (GA.mulOE a₁ a₂) (koszulSign (R := R) .even .even • GB.mulEO b₁ b₂)
  | .oe a₁ b₁, .oe a₂ b₂ =>
      .ee (GA.mulOO a₁ a₂) (koszulSign (R := R) .even .odd • GB.mulEE b₁ b₂)
  | .oe a₁ b₁, .oo a₂ b₂ =>
      .eo (GA.mulOO a₁ a₂) (koszulSign (R := R) .even .odd • GB.mulEO b₁ b₂)
  | .oo a₁ b₁, .ee a₂ b₂ =>
      .oo (GA.mulOE a₁ a₂) (koszulSign (R := R) .odd .even • GB.mulOE b₁ b₂)
  | .oo a₁ b₁, .eo a₂ b₂ =>
      .oe (GA.mulOE a₁ a₂) (koszulSign (R := R) .odd .even • GB.mulOO b₁ b₂)
  | .oo a₁ b₁, .oe a₂ b₂ =>
      .eo (GA.mulOO a₁ a₂) (koszulSign (R := R) .odd .odd • GB.mulOE b₁ b₂)
  | .oo a₁ b₁, .oo a₂ b₂ =>
      .ee (GA.mulOO a₁ a₂) (koszulSign (R := R) .odd .odd • GB.mulOO b₁ b₂)

/-- Koszul sign cocycle identity powering graded tensor associativity. -/
theorem koszul_cocycle_sign {R : Type*} [CommRing R] (q₁ p₂ q₂ p₃ : Parity) :
    koszulSign (R := R) q₁ p₂ * koszulSign (R := R) (q₁ + q₂) p₃ =
      koszulSign (R := R) q₂ p₃ * koszulSign (R := R) q₁ (p₂ + p₃) := by
  rw [koszulSign_add_left, koszulSign_add_right]
  ring

/-- Associativity of the Koszul-signed graded tensor product on all homogeneous grades. -/
theorem koszul_graded_assoc {R A₀ A₁ B₀ B₁ : Type*} [CommRing R]
    [AddCommGroup A₀] [Module R A₀] [AddCommGroup A₁] [Module R A₁]
    [AddCommGroup B₀] [Module R B₀] [AddCommGroup B₁] [Module R B₁]
    (GA : Z2GradedAlgebra R A₀ A₁) (GB : Z2GradedAlgebra R B₀ B₁)
    (x y z : GradedPureTensor A₀ A₁ B₀ B₁) :
    gradedPureMul GA GB (gradedPureMul GA GB x y) z =
      gradedPureMul GA GB x (gradedPureMul GA GB y z) := by
  cases x <;> cases y <;> cases z <;>
    simp only [gradedPureMul, koszulSign_even_left, koszulSign_even_right, koszulSign_odd_odd,
      one_smul, neg_one_smul, map_neg, LinearMap.neg_apply, neg_neg,
      GA.assocEEE, GA.assocEEO, GA.assocEOE, GA.assocEOO,
      GA.assocOEE, GA.assocOEO, GA.assocOOE, GA.assocOOO,
      GB.assocEEE, GB.assocEEO, GB.assocEOE, GB.assocEOO,
      GB.assocOEE, GB.assocOEO, GB.assocOOE, GB.assocOOO]

/-- Split-complex `Z2GradedAlgebra` `ℝ ⊕ jℝ` with `j² = 1`. -/
def splitComplexZ2Graded : Z2GradedAlgebra ℝ ℝ ℝ where
  mulEE := LinearMap.mul ℝ ℝ
  mulEO := LinearMap.mul ℝ ℝ
  mulOE := LinearMap.mul ℝ ℝ
  mulOO := LinearMap.mul ℝ ℝ
  oneE := 1
  assocEEE := fun a b c => mul_assoc a b c
  assocEEO := fun a b c => mul_assoc a b c
  assocEOE := fun a b c => mul_assoc a b c
  assocEOO := fun a b c => mul_assoc a b c
  assocOEE := fun a b c => mul_assoc a b c
  assocOEO := fun a b c => mul_assoc a b c
  assocOOE := fun a b c => mul_assoc a b c
  assocOOO := fun a b c => mul_assoc a b c

/-- Symplectic twistor pairing `ω((x₁, x₂), (y₁, y₂)) = B x₁ y₂ - B x₂ y₁` on `J ⊗ S ≅ V × V`. -/
def spinTwistorForm {V : Type*} [AddCommGroup V] [Module ℝ V]
    (S : SpinFactorAlgebra V) : (V × V) →ₗ[ℝ] (V × V) →ₗ[ℝ] ℝ where
  toFun a :=
    { toFun := fun b => S.B a.1 b.2 - S.B a.2 b.1
      map_add' := fun b₁ b₂ => by
        dsimp
        rw [map_add, map_add]
        ring
      map_smul' := fun r b => by
        dsimp
        rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        ring }
  map_add' := fun a₁ a₂ => by
    apply LinearMap.ext; intro b
    dsimp
    rw [map_add, LinearMap.add_apply, map_add, LinearMap.add_apply]
    ring
  map_smul' := fun r a => by
    apply LinearMap.ext; intro b
    dsimp
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring

theorem spinTwistorForm_skew {V : Type*} [AddCommGroup V] [Module ℝ V]
    (S : SpinFactorAlgebra V) (a b : V × V) :
    spinTwistorForm S a b = -spinTwistorForm S b a := by
  dsimp [spinTwistorForm]
  rw [S.B_symm a.1 b.2, S.B_symm a.2 b.1]
  ring

/-- Trilinear Freudenthal–Kantor triple map on `V × V` induced by `spinTwistorForm`. -/
def spinTwistorTriple {V : Type*} [AddCommGroup V] [Module ℝ V]
    (S : SpinFactorAlgebra V) : (V × V) →ₗ[ℝ] (V × V) →ₗ[ℝ] (V × V) →ₗ[ℝ] (V × V) where
  toFun a :=
    { toFun := fun b =>
        { toFun := fun c =>
            spinTwistorForm S a b • c + spinTwistorForm S c b • a - spinTwistorForm S a c • b
          map_add' := fun c₁ c₂ => by
            simp only [map_add, LinearMap.add_apply, smul_add, add_smul]
            abel
          map_smul' := fun r c => by
            simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply]
            module }
      map_add' := fun b₁ b₂ => by
        apply LinearMap.ext; intro c
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add, add_smul]
        module
      map_smul' := fun r b => by
        apply LinearMap.ext; intro c
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul, smul_eq_mul,
          RingHom.id_apply]
        module }
  map_add' := fun a₁ a₂ => by
    apply LinearMap.ext; intro b
    apply LinearMap.ext; intro c
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add, add_smul]
    module
  map_smul' := fun r a => by
    apply LinearMap.ext; intro b
    apply LinearMap.ext; intro c
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul, smul_eq_mul,
      RingHom.id_apply]
    module

/-- Genuine 5-graded Freudenthal–Kantor realization on `J ⊗ S ≅ V × V` with `(ε = 1, δ = 1)`. -/
def spinFactorSymplecticToFKTS {V : Type*} [AddCommGroup V] [Module ℝ V]
    (S : SpinFactorAlgebra V) : FreudenthalKantorTripleSystem (R := ℝ) (U := V × V) where
  epsilon := 1
  delta := 1
  triple := spinTwistorTriple S
  left_identity := fun u v x y z => by
    have hsk : ∀ p q : V × V, spinTwistorForm S p q = -spinTwistorForm S q p :=
      spinTwistorForm_skew S
    dsimp [spinTwistorTriple]
    simp only [one_smul, map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, smul_eq_mul]
    repeat'
      (first
        | rw [hsk v u] | rw [hsk x u] | rw [hsk x v] | rw [hsk y u]
        | rw [hsk y v] | rw [hsk z u] | rw [hsk z v]
        | rw [hsk z y])
    module
  k_identity := fun x y z w u => by
    have hsk : ∀ p q : V × V, spinTwistorForm S p q = -spinTwistorForm S q p :=
      spinTwistorForm_skew S
    dsimp [fktsK, spinTwistorTriple]
    simp only [one_smul, map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, smul_eq_mul]
    repeat'
      (first
        | rw [hsk y x] | rw [hsk z x] | rw [hsk z y] | rw [hsk w x]
        | rw [hsk w y] | rw [hsk w z])
    module

/-- Non-vanishing Heisenberg central cocycle `K(a, b, c) = -2 ω(a, b) • c` in `J ⊗ S`. -/
theorem spinFactorSymplecticToFKTS_K_eq {V : Type*} [AddCommGroup V] [Module ℝ V]
    (S : SpinFactorAlgebra V) (a b c : V × V) :
    (spinFactorSymplecticToFKTS S).K a b c = (-2 * spinTwistorForm S a b) • c := by
  dsimp [FreudenthalKantorTripleSystem.K, fktsK, spinFactorSymplecticToFKTS, spinTwistorTriple]
  rw [one_smul, spinTwistorForm_skew S b a, spinTwistorForm_skew S b c,
    spinTwistorForm_skew S a c]
  module

/-- Concrete contrast: `spinFactorSymplecticToFKTS minkowski2SpinFactor` satisfies both FKTS
identities with nonzero `K`, whereas `Kantor5GradedJacobiAudit.jacobi_failure` exhibits Jacobi
failure on the noncommutative matrix bracket of `ZornNambuDeRhamDiracKahlerPoset`. -/
theorem kantor_realization_vs_jacobi_audit :
    ((spinFactorSymplecticToFKTS minkowski2SpinFactor).K ((1, 0), (0, 0)) ((0, 0), (1, 0))
        ((1, 0), (0, 0)) = (-2 : ℝ) • ((1, 0), (0, 0))) ∧
      (InfoGeometry.OperatorAlgebra.PeirceSpine.ZornNambuDeRhamDiracKahlerPoset.Kantor5Graded.kantorBracket
          InfoGeometry.OperatorAlgebra.PeirceSpine.Kantor5GradedJacobiAudit.X
          (InfoGeometry.OperatorAlgebra.PeirceSpine.ZornNambuDeRhamDiracKahlerPoset.Kantor5Graded.kantorBracket
            InfoGeometry.OperatorAlgebra.PeirceSpine.Kantor5GradedJacobiAudit.Y
            InfoGeometry.OperatorAlgebra.PeirceSpine.Kantor5GradedJacobiAudit.Z) ≠
        InfoGeometry.OperatorAlgebra.PeirceSpine.ZornNambuDeRhamDiracKahlerPoset.Kantor5Graded.kantorBracket
          (InfoGeometry.OperatorAlgebra.PeirceSpine.ZornNambuDeRhamDiracKahlerPoset.Kantor5Graded.kantorBracket
            InfoGeometry.OperatorAlgebra.PeirceSpine.Kantor5GradedJacobiAudit.X
            InfoGeometry.OperatorAlgebra.PeirceSpine.Kantor5GradedJacobiAudit.Y)
          InfoGeometry.OperatorAlgebra.PeirceSpine.Kantor5GradedJacobiAudit.Z +
          InfoGeometry.OperatorAlgebra.PeirceSpine.ZornNambuDeRhamDiracKahlerPoset.Kantor5Graded.kantorBracket
            InfoGeometry.OperatorAlgebra.PeirceSpine.Kantor5GradedJacobiAudit.Y
            (InfoGeometry.OperatorAlgebra.PeirceSpine.ZornNambuDeRhamDiracKahlerPoset.Kantor5Graded.kantorBracket
              InfoGeometry.OperatorAlgebra.PeirceSpine.Kantor5GradedJacobiAudit.X
              InfoGeometry.OperatorAlgebra.PeirceSpine.Kantor5GradedJacobiAudit.Z)) := by
  refine ⟨?_, InfoGeometry.OperatorAlgebra.PeirceSpine.Kantor5GradedJacobiAudit.jacobi_failure⟩
  rw [spinFactorSymplecticToFKTS_K_eq]
  have hω : spinTwistorForm minkowski2SpinFactor ((1, 0), (0, 0)) ((0, 0), (1, 0)) = 1 := by
    norm_num [spinTwistorForm, minkowski2SpinFactor]
  rw [hω, mul_one]

end KoszulGradedTensor

end InfoGeometry.Algebra.KantorStructurableSpinFactorBridge
