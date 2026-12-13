/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import InfoGeometry.Physics.LorentzBoostMinkowski

/-!
# Real chiral cone units and bivector phase rotor

This finite algebra models two directed cone generators, their left/right
idempotent corners, and a real-plane bivector `J` satisfying `J^2 = -1`.
The rotor `cos θ + sin θ J` realizes complex phase without introducing a
primitive complex unit.

Scope is intentionally limited: `M₂(ℝ)` is not the full Pauli Hermitian
four-vector carrier. A faithful real encoding of complex Pauli matrices
requires `M₂(span{1,J})`, hence a 4-by-4 real matrix carrier. The names
forward/backward and left/right below describe this finite corner algebra;
they do not assert analytic tube domains or a physical Weyl-spinor action.
-/

set_option autoImplicit false

namespace InfoGeometry.Physics.RelativisticFMDChiralTubeRotor

open InfoGeometry.Physics.LorentzBoostMinkowski

noncomputable section

local notation "M2" => Matrix (Fin 2) (Fin 2) ℝ

/-- Longitudinal boost along the third spatial axis, expressed in the
`(+---)` four-vector owner. -/
def longitudinalBoostZ (η : ℝ) (p : FourVector) : FourVector where
  t := Real.cosh η * p.t + Real.sinh η * p.z
  x := p.x
  y := p.y
  z := Real.sinh η * p.t + Real.cosh η * p.z

/-- Transverse circular polarization rotation about the longitudinal axis. -/
def transverseRotor (θ : ℝ) (p : FourVector) : FourVector where
  t := p.t
  x := Real.cos θ * p.x - Real.sin θ * p.y
  y := Real.sin θ * p.x + Real.cos θ * p.y
  z := p.z

/-- The oriented real-plane bivector used as the complex structure. -/
def bivectorI : M2 := !![0, -1; 1, 0]

/-- Pauli-like real symmetric off-diagonal generator. -/
def sigmaX : M2 := !![0, 1; 1, 0]

/-- Diagonal chiral grading generator. -/
def sigmaZ : M2 := !![1, 0; 0, -1]

/-- Right and left idempotent corners. -/
def rightCorner : M2 := !![1, 0; 0, 0]
def leftCorner : M2 := !![0, 0; 0, 1]

/-- Directed forward and backward nilpotent cone generators. -/
def forwardCone : M2 := !![0, 1; 0, 0]
def backwardCone : M2 := !![0, 0; 1, 0]

/-- Bivector rotor encoding a phase rotation in the real carrier. -/
def phaseRotor (θ : ℝ) : M2 :=
  Real.cos θ • (1 : M2) + Real.sin θ • bivectorI

/-- Ordinary matrix commutator. -/
def comm (A B : M2) : M2 := A * B - B * A

/-- The real 2-by-2 matrix representing the complex number `a + i b`, with
`bivectorI` in place of the scalar imaginary unit. -/
def planeComplex (a b : ℝ) : M2 := a • (1 : M2) + b • bivectorI

/-- A Pauli four-vector as a 2-by-2 matrix over the real complex plane
`span{1,bivectorI}`. As a real linear operator this is a 4-by-4 matrix. -/
def pauliRealFourVector (t x y z : ℝ) : Matrix (Fin 2) (Fin 2) M2 :=
  !![(t + z) • (1 : M2), planeComplex x (-y);
    planeComplex x y, (t - z) • (1 : M2)]

/-- The realified transverse spin complex structure on the four-dimensional
Pauli carrier, acting by the same bivector in both longitudinal blocks. -/
def pauliSpinComplexStructure : Matrix (Fin 2) (Fin 2) M2 :=
  !![bivectorI, 0; 0, bivectorI]

/-- The same Pauli carrier with its two-by-two real blocks flattened to an
actual four-by-four real matrix. -/
def pauliRealFourVectorMatrix4 (t x y z : ℝ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  fun i j => pauliRealFourVector t x y z i.1 j.1 i.2 j.2

/-- The flattened realification is symmetric, as required for the
real form of a Hermitian Pauli four-vector. -/
theorem pauliRealFourVectorMatrix4_symmetric (t x y z : ℝ) :
    Matrix.transpose (pauliRealFourVectorMatrix4 t x y z) =
      pauliRealFourVectorMatrix4 t x y z := by
  ext i j
  rcases i with ⟨i₁, i₂⟩
  rcases j with ⟨j₁, j₂⟩
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
    simp [pauliRealFourVectorMatrix4, pauliRealFourVector, planeComplex,
      bivectorI, Matrix.transpose_apply] <;> ring

/-- The scalar determinant polynomial of the Hermitian Pauli representative. -/
def pauliMinkowskiSquare (t x y z : ℝ) : ℝ :=
  (t + z) * (t - z) - (x ^ 2 + y ^ 2)

theorem planeComplex_mul (a b c d : ℝ) :
    planeComplex a b * planeComplex c d =
      planeComplex (a * c - b * d) (a * d + b * c) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [planeComplex, bivectorI, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem pauliOffDiagonal_product (x y : ℝ) :
    planeComplex x y * planeComplex x (-y) = (x ^ 2 + y ^ 2) • (1 : M2) := by
  rw [planeComplex_mul]
  have hre : x * x - y * -y = x ^ 2 + y ^ 2 := by ring
  have him : x * -y + y * x = 0 := by ring
  rw [hre, him]
  simp [planeComplex]

theorem planeComplex_commutes_bivectorI (a b : ℝ) :
    planeComplex a b * bivectorI = bivectorI * planeComplex a b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [planeComplex, bivectorI, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem pauliRealFourVector_commutes_spinComplexStructure (t x y z : ℝ) :
    pauliRealFourVector t x y z * pauliSpinComplexStructure =
      pauliSpinComplexStructure * pauliRealFourVector t x y z := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    simp [pauliRealFourVector, pauliSpinComplexStructure, Matrix.mul_apply,
      Fin.sum_univ_two, planeComplex_commutes_bivectorI, Matrix.smul_mul, Matrix.mul_smul]

theorem pauliMinkowskiSquare_eq (t x y z : ℝ) :
    pauliMinkowskiSquare t x y z = t ^ 2 - x ^ 2 - y ^ 2 - z ^ 2 := by
  simp [pauliMinkowskiSquare]
  ring

/-- The Pauli realification carries the same scalar quadratic as the existing
`(+---)` four-vector owner. -/
theorem pauliMinkowskiSquare_eq_fourVector (p : FourVector) :
    pauliMinkowskiSquare p.t p.x p.y p.z = minkowskiSq p := by
  simp [pauliMinkowskiSquare, minkowskiSq, minkowskiPair]
  ring

/-- The lightcone longitudinal boost preserves the Lorentz quadratic. -/
theorem longitudinalBoostZ_preserves_minkowskiSq (η : ℝ) (p : FourVector) :
    minkowskiSq (longitudinalBoostZ η p) = minkowskiSq p := by
  rcases p with ⟨t, x, y, z⟩
  simp [minkowskiSq, minkowskiPair, longitudinalBoostZ]
  have h := Real.cosh_sq_sub_sinh_sq η
  calc
    (Real.cosh η * t + Real.sinh η * z) *
        (Real.cosh η * t + Real.sinh η * z) - x * x - y * y -
        (Real.sinh η * t + Real.cosh η * z) *
        (Real.sinh η * t + Real.cosh η * z) =
        (Real.cosh η ^ 2 - Real.sinh η ^ 2) * (t * t - z * z) - x * x - y * y := by ring
    _ = t * t - x * x - y * y - z * z := by rw [h]; ring

/-- The transverse circular rotor preserves the Lorentz quadratic. -/
theorem transverseRotor_preserves_minkowskiSq (θ : ℝ) (p : FourVector) :
    minkowskiSq (transverseRotor θ p) = minkowskiSq p := by
  rcases p with ⟨t, x, y, z⟩
  simp [minkowskiSq, minkowskiPair, transverseRotor]
  have hrot :
      (Real.cos θ * x - Real.sin θ * y) * (Real.cos θ * x - Real.sin θ * y) +
        (Real.sin θ * x + Real.cos θ * y) * (Real.sin θ * x + Real.cos θ * y) =
        x * x + y * y := by
    calc
      _ = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * (x * x + y * y) := by ring
      _ = x * x + y * y := by rw [Real.cos_sq_add_sin_sq]; ring
  calc
    t * t - (Real.cos θ * x - Real.sin θ * y) * (Real.cos θ * x - Real.sin θ * y) -
        (Real.sin θ * x + Real.cos θ * y) * (Real.sin θ * x + Real.cos θ * y) =
        t * t - (x * x + y * y) := by nlinarith [hrot]
    _ = t * t - x * x - y * y := by ring

/-- The longitudinal boost and transverse circular rotor commute, since they
act on disjoint coordinate planes. -/
theorem longitudinalBoostZ_transverseRotor_commute (η θ : ℝ) (p : FourVector) :
    transverseRotor θ (longitudinalBoostZ η p) =
      longitudinalBoostZ η (transverseRotor θ p) := by
  cases p
  simp [transverseRotor, longitudinalBoostZ]

/-- The realified Pauli quadratic is invariant under the existing x-boost. -/
theorem pauliMinkowskiSquare_boostX (φ : ℝ) (p : FourVector) :
    pauliMinkowskiSquare (boostX φ p).t (boostX φ p).x
        (boostX φ p).y (boostX φ p).z =
      pauliMinkowskiSquare p.t p.x p.y p.z := by
  rw [pauliMinkowskiSquare_eq_fourVector, pauliMinkowskiSquare_eq_fourVector,
    boostX_preserves_minkowskiSq]

theorem bivectorI_sq : bivectorI * bivectorI = -(1 : M2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [bivectorI, Matrix.mul_apply, Fin.sum_univ_two]

theorem rightCorner_idempotent : rightCorner * rightCorner = rightCorner := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [rightCorner, Matrix.mul_apply, Fin.sum_univ_two]

theorem leftCorner_idempotent : leftCorner * leftCorner = leftCorner := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [leftCorner, Matrix.mul_apply, Fin.sum_univ_two]

theorem right_left_corners_orthogonal :
    rightCorner * leftCorner = 0 ∧ leftCorner * rightCorner = 0 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [rightCorner, leftCorner, Matrix.mul_apply, Fin.sum_univ_two]

theorem corners_sum_one : rightCorner + leftCorner = (1 : M2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [rightCorner, leftCorner]

theorem forwardCone_square : forwardCone * forwardCone = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [forwardCone, Matrix.mul_apply, Fin.sum_univ_two]

theorem backwardCone_square : backwardCone * backwardCone = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [backwardCone, Matrix.mul_apply, Fin.sum_univ_two]

theorem forward_backward_products :
    forwardCone * backwardCone = rightCorner ∧
      backwardCone * forwardCone = leftCorner := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [forwardCone, backwardCone, rightCorner, leftCorner,
      Matrix.mul_apply, Fin.sum_univ_two]

/-- The two directed cone generators generate the grading element by their
commutator. -/
theorem forward_backward_comm_generates_sigmaZ :
    comm forwardCone backwardCone = sigmaZ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [comm, forwardCone, backwardCone, sigmaZ,
      Matrix.mul_apply, Fin.sum_univ_two]

/-- The grading commutator acts on each directed cone generator in its own
root sector, with opposite weights. -/
theorem sigmaZ_comm_forwardCone :
    comm sigmaZ forwardCone = (2 : ℝ) • forwardCone := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [comm, sigmaZ, forwardCone, Matrix.mul_apply, Fin.sum_univ_two]

theorem sigmaZ_comm_backwardCone :
    comm sigmaZ backwardCone = (-2 : ℝ) • backwardCone := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [comm, sigmaZ, backwardCone, Matrix.mul_apply, Fin.sum_univ_two]

/-- The real bivector rotates the diagonal grading into the symmetric
polarization generator. -/
theorem bivectorI_comm_sigmaZ : comm bivectorI sigmaZ = (2 : ℝ) • sigmaX := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [comm, bivectorI, sigmaZ, sigmaX, Matrix.mul_apply, Fin.sum_univ_two]

theorem bivectorI_comm_sigmaX : comm bivectorI sigmaX = (-2 : ℝ) • sigmaZ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [comm, bivectorI, sigmaZ, sigmaX, Matrix.mul_apply, Fin.sum_univ_two]

/-- The phase rotor composes additively, retaining the noncommuting bivector
content through its square-minus-one law. -/
theorem phaseRotor_add (α β : ℝ) :
    phaseRotor (α + β) = phaseRotor α * phaseRotor β := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [phaseRotor, bivectorI, Matrix.mul_apply, Fin.sum_univ_two,
      Real.cos_add, Real.sin_add] <;> ring

/-- Left multiplication by the bivector rotor acts as the ordinary
clockwise/counterclockwise rotation of circular transverse coordinates. -/
theorem phaseRotor_mul_planeComplex (θ a b : ℝ) :
    phaseRotor θ * planeComplex a b =
      planeComplex (Real.cos θ * a - Real.sin θ * b)
        (Real.cos θ * b + Real.sin θ * a) := by
  change planeComplex (Real.cos θ) (Real.sin θ) * planeComplex a b = _
  rw [planeComplex_mul]

/-- Opposite phase orientations are inverse rotors (clockwise/anticlockwise
as algebraic inverse actions). -/
theorem phaseRotor_neg_mul (θ : ℝ) :
    phaseRotor (-θ) * phaseRotor θ = (1 : M2) := by
  rw [← phaseRotor_add]
  simp [phaseRotor]

theorem phaseRotor_mul_neg (θ : ℝ) :
    phaseRotor θ * phaseRotor (-θ) = (1 : M2) := by
  rw [← phaseRotor_add]
  simp [phaseRotor]

/-- Explicit `2 × 2` real matrix non-commutativity witness between `bivectorI` and `sigmaX`. -/
theorem bivectorI_sigmaX_noncomm :
    bivectorI * sigmaX ≠ sigmaX * bivectorI := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  norm_num [bivectorI, sigmaX, Matrix.mul_apply, Fin.sum_univ_two] at h00

theorem matrix2_M2_noncomm :
    ∃ A B : Matrix (Fin 2) (Fin 2) M2, A * B ≠ B * A := by
  refine ⟨!![(1 : M2), 0; 0, -(1 : M2)], !![0, (1 : M2); (1 : M2), 0], ?_⟩
  intro h
  have h01 := congrFun (congrFun h 0) 1
  have h01_00 := congrFun (congrFun h01 0) 0
  norm_num [Matrix.mul_apply, Fin.sum_univ_two] at h01_00

end

end InfoGeometry.Physics.RelativisticFMDChiralTubeRotor
