/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.LinearAlgebra.CliffordAlgebra.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic
import InfoGeometry.Algebra.CuntzMatrixUnitRepresentation
import InfoGeometry.Clifford.Cl11Matrix

/-!
# The real split Clifford representation induced by Cuntz matrix units

The existing real `Cl(1,1)` atom supplies `u`, `v`, and `w`. Four explicit
blocks satisfy signature `(2,2)` and induce a native `CliffordAlgebra.lift`.
The matrix-unit algebra map transports this representation to every real
algebra with the existing two-generator algebraic Cuntz presentation.

The fundamental symmetry below is a real linear matrix. It is not a
Tomita--Takesaki antiunitary. No topology or evolution law follows from this
finite algebraic representation alone.
-/

noncomputable section

namespace InfoGeometry.Clifford.CuntzSplitClifford22

open Matrix
open InfoGeometry.Algebra.Cuntz

abbrev Atom := Matrix (Fin 2) (Fin 2) ℝ

def _witness_a : Atom := Matrix.single 0 1 1
def _witness_b : Atom := Matrix.single 1 0 1

theorem _witness_noncommute : _witness_a * _witness_b ≠ _witness_b * _witness_a := by
  intro h
  have h₁ : _witness_a * _witness_b = Matrix.single 0 0 (1 : ℝ) := by
    simp [_witness_a, _witness_b, Matrix.single_mul_single_same]
  have h₂ : _witness_b * _witness_a = Matrix.single 1 1 (1 : ℝ) := by
    simp [_witness_a, _witness_b, Matrix.single_mul_single_same]
  rw [h₁, h₂] at h
  have h₃ := congrFun (congrFun h 0) 0
  norm_num at h₃

abbrev Block := Matrix (Fin 2) (Fin 2) (Atom)
abbrev Vector22 := ℝ × ℝ × ℝ × ℝ

abbrev u : Atom := Cl11Matrix.J1
abbrev v : Atom := Cl11Matrix.Eplus
abbrev w : Atom := Cl11Matrix.Eminus

/-- The real `Cl(1,1)` generators are noncommuting operators on the atom. -/
theorem atom_generators_noncommute :
    (u : Atom) * (w : Atom) ≠ (w : Atom) * (u : Atom) := by
  intro h
  have h00 := congrArg (fun M : Atom => M 0 0) h
  norm_num [u, w, Cl11Matrix.J1, Cl11Matrix.Eminus,
    Matrix.mul_apply, Fin.sum_univ_two] at h00

def gamma0 : Block := !![0, 1; 1, 0]
def gamma1 : Block := !![0, w; -w, 0]
def gamma2 : Block := !![0, u; -u, 0]
def gamma3 : Block := !![0, v; -v, 0]
def gamma : Fin 4 → Block := ![gamma0, gamma1, gamma2, gamma3]
def signature : Fin 4 → ℝ := ![1, 1, -1, -1]

@[simp] theorem gamma_zero : gamma 0 = gamma0 := rfl
@[simp] theorem gamma_one : gamma 1 = gamma1 := rfl
@[simp] theorem gamma_two : gamma 2 = gamma2 := rfl
@[simp] theorem gamma_three : gamma 3 = gamma3 := rfl

/-- The volume element of the explicit real `(2,2)` Clifford frame. -/
def volumeElement : Block := gamma0 * gamma1 * gamma2 * gamma3

/-- In signature `(2,2)`, the volume element squares to `+1`; no imaginary
scalar extension is needed for the chiral split. -/
theorem volumeElement_sq : volumeElement * volumeElement = 1 := by
  ext i j k l
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [volumeElement, gamma0, gamma1, gamma2, gamma3, u, v, w,
      Cl11Matrix.J1, Cl11Matrix.Eplus, Cl11Matrix.Eminus,
      Matrix.mul_apply, Fin.sum_univ_two]

/-- The two real chiral projectors associated to the split volume element. -/
def chiralPlus : Block := (1 / 2 : ℝ) • (1 + volumeElement)
def chiralMinus : Block := (1 / 2 : ℝ) • (1 - volumeElement)

/-- The positive chirality operator is an idempotent. -/
theorem chiralPlus_idempotent : chiralPlus * chiralPlus = chiralPlus := by
  ext i j k l
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [chiralPlus, volumeElement, gamma0, gamma1, gamma2, gamma3,
      u, v, w, Cl11Matrix.J1, Cl11Matrix.Eplus, Cl11Matrix.Eminus,
      Matrix.mul_apply, Fin.sum_univ_two]

/-- The negative chirality operator is an idempotent. -/
theorem chiralMinus_idempotent : chiralMinus * chiralMinus = chiralMinus := by
  ext i j k l
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [chiralMinus, volumeElement, gamma0, gamma1, gamma2, gamma3,
      u, v, w, Cl11Matrix.J1, Cl11Matrix.Eplus, Cl11Matrix.Eminus,
      Matrix.mul_apply, Fin.sum_univ_two]

/-- The real chiral projectors are orthogonal and sum to the identity. -/
theorem chiral_projectors_orthogonal_sum :
    chiralPlus * chiralMinus = 0 ∧
    chiralMinus * chiralPlus = 0 ∧
    chiralPlus + chiralMinus = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j k l
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      norm_num [chiralPlus, chiralMinus, volumeElement, gamma0, gamma1, gamma2, gamma3,
        u, v, w, Cl11Matrix.J1, Cl11Matrix.Eplus, Cl11Matrix.Eminus,
        Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j k l
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      norm_num [chiralPlus, chiralMinus, volumeElement, gamma0, gamma1, gamma2, gamma3,
        u, v, w, Cl11Matrix.J1, Cl11Matrix.Eplus, Cl11Matrix.Eminus,
        Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j k l
    simp only [chiralPlus, chiralMinus, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
      smul_eq_mul]
    ring

/-- The represented Clifford generators witness genuine noncommutativity of
the explicit `(2,2)` operator algebra. -/
theorem gamma0_gamma1_noncommute :
    (gamma0 : Block) * (gamma1 : Block) ≠
      (gamma1 : Block) * (gamma0 : Block) := by
  intro h
  have hOuter := congrArg (fun M : Block => M 0 0) h
  have hInner := congrArg (fun M : Atom => M 0 1) hOuter
  norm_num [gamma0, gamma1, w, Cl11Matrix.Eminus,
    Matrix.mul_apply, Fin.sum_univ_two] at hInner

/-- Explicit existential noncommutativity witness for nested `2 × 2` block matrices. -/
theorem block_noncommute :
    ∃ matI matJ : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) ℝ),
      matI * matJ ≠ matJ * matI :=
  ⟨gamma0, gamma1, gamma0_gamma1_noncommute⟩

def q22 : QuadraticForm ℝ Vector22 :=
  QuadraticMap.sq.prod
    (QuadraticMap.sq.prod ((-QuadraticMap.sq).prod (-QuadraticMap.sq)))

@[simp] theorem q22_apply (t x y z : ℝ) :
    q22 (t, x, y, z) = t ^ 2 + x ^ 2 - y ^ 2 - z ^ 2 := by
  simp [q22]
  ring

def generator : Vector22 →ₗ[ℝ] Block where
  toFun x := x.1 • gamma0 + x.2.1 • gamma1 +
    x.2.2.1 • gamma2 + x.2.2.2 • gamma3
  map_add' x y := by simp [add_smul]; abel
  map_smul' r x := by simp [smul_add, smul_smul]

theorem generator_sq (x : Vector22) :
    generator x * generator x = q22 x • (1 : Block) := by
  rcases x with ⟨t, x, y, z⟩
  ext i j k l
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [generator, q22_apply, gamma0, gamma1, gamma2, gamma3,
      u, v, w, Cl11Matrix.J1, Cl11Matrix.Eplus, Cl11Matrix.Eminus,
      Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- The four coordinate vectors used to read the represented generators back
from the linear map `generator`. -/
def basisVector22 : Fin 4 → Vector22
  | 0 => (1, 0, 0, 0)
  | 1 => (0, 1, 0, 0)
  | 2 => (0, 0, 1, 0)
  | 3 => (0, 0, 0, 1)

/-- The coordinate generator agrees with the corresponding explicit block. -/
theorem generator_basis (a : Fin 4) : generator (basisVector22 a) = gamma a := by
  fin_cases a <;> simp [basisVector22, generator, gamma]

private theorem q22_basis_polarization (a b : Fin 4) :
    q22 (basisVector22 a + basisVector22 b) - q22 (basisVector22 a) -
        q22 (basisVector22 b) =
      if a = b then 2 * signature a else 0 := by
  fin_cases a <;> fin_cases b <;>
    norm_num [basisVector22, q22_apply, signature]

/-- All sixteen Clifford anticommutators follow by polarizing the quadratic
identity for `generator`; no matrix-entry expansion is needed. -/
theorem gamma_anticommutator (a b : Fin 4) :
    gamma a * gamma b + gamma b * gamma a =
      if a = b then (2 * signature a) • (1 : Block) else 0 := by
  rw [← generator_basis a, ← generator_basis b]
  have hsum :
      (generator (basisVector22 a) + generator (basisVector22 b)) *
          (generator (basisVector22 a) + generator (basisVector22 b)) =
        q22 (basisVector22 a + basisVector22 b) • (1 : Block) := by
    simpa only [map_add] using generator_sq (basisVector22 a + basisVector22 b)
  calc
    generator (basisVector22 a) * generator (basisVector22 b) +
        generator (basisVector22 b) * generator (basisVector22 a) =
        generator (basisVector22 a + basisVector22 b) *
            generator (basisVector22 a + basisVector22 b) -
          generator (basisVector22 a) * generator (basisVector22 a) -
          generator (basisVector22 b) * generator (basisVector22 b) := by
      simp only [map_add]
      noncomm_ring
    _ = (q22 (basisVector22 a + basisVector22 b) -
          q22 (basisVector22 a) - q22 (basisVector22 b)) • (1 : Block) := by
      rw [map_add, hsum, generator_sq, generator_sq]
      rw [sub_smul, sub_smul]
    _ = if a = b then (2 * signature a) • (1 : Block) else 0 := by
      rw [q22_basis_polarization]
      split_ifs <;> simp

/-- Generator squares read directly from the quadratic form on the coordinate
basis. -/
theorem gamma_square (a : Fin 4) : gamma a * gamma a = signature a • (1 : Block) := by
  rw [← generator_basis a, generator_sq, q22_apply]
  fin_cases a <;> simp [basisVector22, signature]

private theorem gamma_anticommute_of_ne {a b : Fin 4} (h : a ≠ b) :
    gamma a * gamma b = -(gamma b * gamma a) := by
  have hsum : gamma a * gamma b + gamma b * gamma a = 0 := by
    simpa [h] using gamma_anticommutator a b
  calc
    gamma a * gamma b =
        (gamma a * gamma b + gamma b * gamma a) - gamma b * gamma a := by abel
    _ = 0 - gamma b * gamma a := by rw [hsum]
    _ = -(gamma b * gamma a) := by simp

private theorem move_across_three {A : Type*} [Ring A]
    (x b c d : A)
    (hxb : x * b = -(b * x)) (hxc : x * c = -(c * x))
    (hxd : x * d = -(d * x)) :
    x * (b * c * d) = -((b * c * d) * x) := by
  calc
    x * (b * c * d) = (x * b) * c * d := by noncomm_ring
    _ = (-(b * x)) * c * d := by rw [hxb]
    _ = -(b * (x * c) * d) := by noncomm_ring
    _ = -(b * (-(c * x)) * d) := by rw [hxc]
    _ = b * c * x * d := by noncomm_ring
    _ = b * c * (x * d) := by noncomm_ring
    _ = b * c * (-(d * x)) := by rw [hxd]
    _ = -((b * c * d) * x) := by noncomm_ring

private theorem volume_anticommutes_of_clifford4 {A : Type*} [Ring A]
    (g0 g1 g2 g3 : A)
    (h01 : g0 * g1 = -(g1 * g0)) (h02 : g0 * g2 = -(g2 * g0))
    (h03 : g0 * g3 = -(g3 * g0)) (h12 : g1 * g2 = -(g2 * g1))
    (h13 : g1 * g3 = -(g3 * g1)) (h23 : g2 * g3 = -(g3 * g2)) :
    g0 * (g0 * g1 * g2 * g3) = -((g0 * g1 * g2 * g3) * g0) ∧
    g1 * (g0 * g1 * g2 * g3) = -((g0 * g1 * g2 * g3) * g1) ∧
    g2 * (g0 * g1 * g2 * g3) = -((g0 * g1 * g2 * g3) * g2) ∧
    g3 * (g0 * g1 * g2 * g3) = -((g0 * g1 * g2 * g3) * g3) := by
  have h10 : g1 * g0 = -(g0 * g1) := by
    simpa using (congrArg (fun z : A => -z) h01).symm
  have h20 : g2 * g0 = -(g0 * g2) := by
    simpa using (congrArg (fun z : A => -z) h02).symm
  have h30 : g3 * g0 = -(g0 * g3) := by
    simpa using (congrArg (fun z : A => -z) h03).symm
  have h21 : g2 * g1 = -(g1 * g2) := by
    simpa using (congrArg (fun z : A => -z) h12).symm
  have h31 : g3 * g1 = -(g1 * g3) := by
    simpa using (congrArg (fun z : A => -z) h13).symm
  have h32 : g3 * g2 = -(g2 * g3) := by
    simpa using (congrArg (fun z : A => -z) h23).symm
  constructor
  · have hmove := move_across_three g0 g1 g2 g3 h01 h02 h03
    calc
      g0 * (g0 * g1 * g2 * g3) = g0 * (g0 * (g1 * g2 * g3)) := by noncomm_ring
      _ = -(g0 * ((g1 * g2 * g3) * g0)) := by rw [hmove]; simp
      _ = -((g0 * g1 * g2 * g3) * g0) := by noncomm_ring
  constructor
  · calc
      g1 * (g0 * g1 * g2 * g3) = (g1 * g0) * g1 * g2 * g3 := by noncomm_ring
      _ = (-(g0 * g1)) * g1 * g2 * g3 := by rw [h10]
      _ = -(g0 * g1 * g1 * g2 * g3) := by noncomm_ring
      _ = -((g0 * g1 * g2 * g3) * g1) := by
        have hr : (g0 * g1 * g2 * g3) * g1 = g0 * g1 * g1 * g2 * g3 := by
          calc
            _ = g0 * g1 * g2 * (g3 * g1) := by noncomm_ring
            _ = g0 * g1 * g2 * (-(g1 * g3)) := by rw [h31]
            _ = -(g0 * g1 * g2 * g1 * g3) := by noncomm_ring
            _ = -(g0 * g1 * (g2 * g1) * g3) := by noncomm_ring
            _ = -(g0 * g1 * (-(g1 * g2)) * g3) := by rw [h21]
            _ = g0 * g1 * g1 * g2 * g3 := by noncomm_ring
        rw [hr]
  constructor
  · calc
      g2 * (g0 * g1 * g2 * g3) = g2 * g0 * g1 * g2 * g3 := by noncomm_ring
      _ = (-(g0 * g2)) * g1 * g2 * g3 := by rw [h20]
      _ = -(g0 * (g2 * g1) * g2 * g3) := by noncomm_ring
      _ = -(g0 * (-(g1 * g2)) * g2 * g3) := by rw [h21]
      _ = g0 * g1 * g2 * g2 * g3 := by noncomm_ring
      _ = -((g0 * g1 * g2 * g3) * g2) := by
        have hr : (g0 * g1 * g2 * g3) * g2 = -(g0 * g1 * g2 * g2 * g3) := by
          calc
            _ = g0 * g1 * g2 * (g3 * g2) := by noncomm_ring
            _ = g0 * g1 * g2 * (-(g2 * g3)) := by rw [h32]
            _ = -(g0 * g1 * g2 * g2 * g3) := by noncomm_ring
        rw [hr]
        simp
  · calc
      g3 * (g0 * g1 * g2 * g3) = g3 * g0 * g1 * g2 * g3 := by noncomm_ring
      _ = (-(g0 * g3)) * g1 * g2 * g3 := by rw [h30]
      _ = -(g0 * (g3 * g1) * g2 * g3) := by noncomm_ring
      _ = -(g0 * (-(g1 * g3)) * g2 * g3) := by rw [h31]
      _ = g0 * g1 * g3 * g2 * g3 := by noncomm_ring
      _ = g0 * g1 * (g3 * g2) * g3 := by noncomm_ring
      _ = g0 * g1 * (-(g2 * g3)) * g3 := by rw [h32]
      _ = -(g0 * g1 * g2 * g3 * g3) := by noncomm_ring
      _ = -((g0 * g1 * g2 * g3) * g3) := by noncomm_ring

/-- Every represented vector generator anticommutes with the volume element.
This is the grading law that exchanges the two real chiral sectors. -/
theorem gamma_volumeElement_anticommute (a : Fin 4) :
    gamma a * volumeElement = -(volumeElement * gamma a) := by
  have h01 : gamma0 * gamma1 = -(gamma1 * gamma0) := by
    simpa using (gamma_anticommute_of_ne (a := 0) (b := 1) (by decide))
  have h02 : gamma0 * gamma2 = -(gamma2 * gamma0) := by
    simpa using (gamma_anticommute_of_ne (a := 0) (b := 2) (by decide))
  have h03 : gamma0 * gamma3 = -(gamma3 * gamma0) := by
    simpa using (gamma_anticommute_of_ne (a := 0) (b := 3) (by decide))
  have h12 : gamma1 * gamma2 = -(gamma2 * gamma1) := by
    simpa using (gamma_anticommute_of_ne (a := 1) (b := 2) (by decide))
  have h13 : gamma1 * gamma3 = -(gamma3 * gamma1) := by
    simpa using (gamma_anticommute_of_ne (a := 1) (b := 3) (by decide))
  have h23 : gamma2 * gamma3 = -(gamma3 * gamma2) := by
    simpa using (gamma_anticommute_of_ne (a := 2) (b := 3) (by decide))
  have hvol := volume_anticommutes_of_clifford4 gamma0 gamma1 gamma2 gamma3
    h01 h02 h03 h12 h13 h23
  fin_cases a
  · simpa [volumeElement] using hvol.1
  · simpa [volumeElement] using hvol.2.1
  · simpa [volumeElement] using hvol.2.2.1
  · simpa [volumeElement] using hvol.2.2.2

/-- A genuine universal Clifford algebra representation over the real numbers. -/
def matrixRepresentation : CliffordAlgebra q22 →ₐ[ℝ] Block :=
  CliffordAlgebra.lift q22 ⟨generator, fun x => by
    simpa [Algebra.algebraMap_eq_smul_one] using generator_sq x⟩

@[simp] theorem matrixRepresentation_iota (x : Vector22) :
    matrixRepresentation (CliffordAlgebra.ι q22 x) = generator x := by
  exact CliffordAlgebra.lift_ι_apply _ _ x

section Transport

variable {A : Type*} [Ring A] [Algebra ℝ A]
variable (P : AlgebraicCuntzNPresentation ℝ 2 A)

/-- Apply the derived matrix-unit algebra homomorphism to each outer block. -/
def blockHom : Block →ₐ[ℝ] Matrix (Fin 2) (Fin 2) A where
  toFun M i j := P.matrixTwoHom (M i j)
  map_zero' := by
    ext i j
    exact map_zero P.matrixTwoHom
  map_one' := by
    ext i j
    simp only [Matrix.one_apply, apply_ite, map_one, map_zero]
    by_cases h : i = j <;> simp [h]
  map_add' M K := by
    ext i j
    exact map_add P.matrixTwoHom (M i j) (K i j)
  map_mul' M K := by
    ext i j
    change P.matrixTwoHom (∑ k, M i k * K k j) =
      ∑ k, P.matrixTwoHom (M i k) * P.matrixTwoHom (K k j)
    simp only [map_sum, map_mul]
  commutes' r := by
    ext i j
    simp only [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply,
      Matrix.one_apply, map_smul, apply_ite, map_one, map_zero]
    by_cases h : i = j <;> simp [h]

def cuntzGamma (a : Fin 4) : Matrix (Fin 2) (Fin 2) A :=
  blockHom P (gamma a)

def cuntzRepresentation :
    CliffordAlgebra q22 →ₐ[ℝ] Matrix (Fin 2) (Fin 2) A :=
  (blockHom P).comp matrixRepresentation

@[simp] theorem cuntzRepresentation_iota (x : Vector22) :
    cuntzRepresentation P (CliffordAlgebra.ι q22 x) = blockHom P (generator x) := by
  simp [cuntzRepresentation]

theorem cuntzGamma_anticommutator (a b : Fin 4) :
    cuntzGamma P a * cuntzGamma P b + cuntzGamma P b * cuntzGamma P a =
      if a = b then (2 * signature a) • (1 : Matrix (Fin 2) (Fin 2) A) else 0 := by
  have h := congrArg (blockHom P) (gamma_anticommutator a b)
  simpa [cuntzGamma, apply_ite] using h

/-- Readback of the off-diagonal involution as the sum of Cuntz matrix units. -/
theorem matrixTwoHom_u :
    P.matrixTwoHom u = P.matrixUnit 0 1 + P.matrixUnit 1 0 := by
  simp [u, Cl11Matrix.J1]

theorem matrixTwoHom_v :
    P.matrixTwoHom v = P.matrixUnit 0 0 - P.matrixUnit 1 1 := by
  simp [v, Cl11Matrix.Eplus, sub_eq_add_neg]

theorem matrixTwoHom_w :
    P.matrixTwoHom w = P.matrixUnit 0 1 - P.matrixUnit 1 0 := by
  simp [w, Cl11Matrix.Eminus, sub_eq_add_neg]

end Transport

/-- The algebraic real Cuntz quotient supplies a concrete instantiation. -/
def quotientRepresentation : CliffordAlgebra q22 →ₐ[ℝ]
    Matrix (Fin 2) (Fin 2) (CuntzTensorQuotient ℝ 2) :=
  cuntzRepresentation (cuntzTensorQuotientPresentation ℝ 2)

private def seqZeroShift : Module.End ℝ (ℕ → ℝ) where
  toFun f n := if n % 2 = 0 then f (n / 2) else 0
  map_add' f g := by funext n; by_cases h : n % 2 = 0 <;> simp [h]
  map_smul' r f := by funext n; by_cases h : n % 2 = 0 <;> simp [h]

private def seqOneShift : Module.End ℝ (ℕ → ℝ) where
  toFun f n := if n % 2 = 1 then f (n / 2) else 0
  map_add' f g := by funext n; by_cases h : n % 2 = 1 <;> simp [h]
  map_smul' r f := by funext n; by_cases h : n % 2 = 1 <;> simp [h]

private def seqZeroAdj : Module.End ℝ (ℕ → ℝ) where
  toFun f k := f (2 * k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def seqOneAdj : Module.End ℝ (ℕ → ℝ) where
  toFun f k := f (2 * k + 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def seqCuntzPresentation :
    AlgebraicCuntzNPresentation ℝ 2 (Module.End ℝ (ℕ → ℝ)) where
  S i := if i = 0 then seqZeroShift else seqOneShift
  T i := if i = 0 then seqZeroAdj else seqOneAdj
  isometry i j := by
    fin_cases i <;> fin_cases j <;> ext f k
    · change seqZeroShift f (2 * k) = f k
      simp [seqZeroShift]
    · change seqOneShift f (2 * k) = 0
      simp [seqOneShift]
    · change seqZeroShift f (2 * k + 1) = 0
      simp [seqZeroShift]
    · change seqOneShift f (2 * k + 1) = f k
      have hk1 : (2 * k + 1) % 2 = 1 := by omega
      have hk2 : (2 * k + 1) / 2 = k := by omega
      simp [seqOneShift, hk1, hk2]
  range_sum := by
    rw [Fin.sum_univ_two]
    ext f n
    change seqZeroShift (seqZeroAdj f) n + seqOneShift (seqOneAdj f) n = f n
    by_cases h : n % 2 = 0
    · have hdiv : 2 * (n / 2) = n := by omega
      simp [seqZeroShift, seqZeroAdj, seqOneShift, seqOneAdj, h, hdiv]
    · have h1 : n % 2 = 1 := by omega
      have hdiv : 2 * (n / 2) + 1 = n := by omega
      simp [seqZeroShift, seqZeroAdj, seqOneShift, seqOneAdj, h1, hdiv]

theorem cuntzTensorQuotient2_nontrivial :
    Nontrivial (CuntzTensorQuotient ℝ 2) := by
  refine ⟨⟨1, 0, fun h => ?_⟩⟩
  have hmap := congrArg seqCuntzPresentation.lift h
  rw [map_one, map_zero] at hmap
  have hval := congrFun (LinearMap.congr_fun hmap (fun _ => (1 : ℝ))) 0
  simp at hval

theorem cuntzQuotient_matrix_noncommute :
    ∃ matI matJ : Matrix (Fin 2) (Fin 2) (CuntzTensorQuotient ℝ 2),
      matI * matJ ≠ matJ * matI := by
  have : Nontrivial (CuntzTensorQuotient ℝ 2) := cuntzTensorQuotient2_nontrivial
  refine ⟨!![(0 : CuntzTensorQuotient ℝ 2), 1; 0, 0], !![0, 0; 1, 0], ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (CuntzTensorQuotient ℝ 2) => M 0 0) h
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00

@[simp] theorem gamma0_sq : gamma0 * gamma0 = 1 := by
  simpa [signature] using gamma_square 0

@[simp] theorem gamma0_star : star gamma0 = gamma0 := by
  ext i j k l
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [gamma0, Matrix.star_apply]

/-- The adjoint defined by the additional fundamental symmetry. -/
def kreinAdjoint (T : Block) : Block := gamma0 * star T * gamma0

theorem kreinAdjoint_involutive (T : Block) :
    kreinAdjoint (kreinAdjoint T) = T := by
  simp only [kreinAdjoint, star_mul, gamma0_star, star_star]
  calc
    _ = (gamma0 * gamma0) * T * (gamma0 * gamma0) := by noncomm_ring
    _ = T := by simp

theorem kreinAdjoint_mul (T U : Block) :
    kreinAdjoint (T * U) = kreinAdjoint U * kreinAdjoint T := by
  simp only [kreinAdjoint, star_mul]
  calc
    gamma0 * (star U * star T) * gamma0 =
        gamma0 * star U * (gamma0 * gamma0) * star T * gamma0 := by
      rw [gamma0_sq]
      noncomm_ring
    _ = (gamma0 * star U * gamma0) * (gamma0 * star T * gamma0) := by noncomm_ring

end InfoGeometry.Clifford.CuntzSplitClifford22
