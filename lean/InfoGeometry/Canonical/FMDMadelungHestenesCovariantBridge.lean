/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.FMDHestenesPolarizedSlaterBridge
import InfoGeometry.Canonical.BohmMadelungFisher
import InfoGeometry.Physics.NuclearFMDGaussianCoordinates
import Mathlib.Algebra.Quaternion
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.Tactic
set_option autoImplicit false

/-!
# Covariant Real-Rotor FMD, Phase-Preserving Determinant, Galilean Kinematics & Pauli--Bures Lift

This module formalizes the exact five algebraic and analytic laws reconciling
real Hestenes--Krein geometric algebra (`Cl⁺(3,0) ≅ ℍ`), Fermionic Molecular
Dynamics (`FMD`), and Pauli--Madelung information geometry:

1. **Right-Action `Spin(3)` Covariance & Balanced `8D` Tensor Carrier:**
   Left spatial rotors `Λ ∈ Spin(3)` commute with *right* phase action
   `ψ ↦ ψ * e₂₁`, whereas left phase action `e₁₂ * ψ` fails to commute with
   `Λ₂₃(θ)`. Moreover, balancing the right phase action between spin and isospin
   via `ℍ ⊗_{ℝ[J]} ℍ` gives exact real dimension `8` (matching `ℂ⁴`), whereas
   the unquotiented `ℝ[J] ⊗_ℝ ℍ ⊗_ℝ ℍ` carries `32 = 8 + 24` spurious real
   dimensions.
2. **Phase-Preserving `det_{ℝ[J]}` vs. Phase-Erasing `det_ℝ ∘ realify`,
   Sinkhorn Diagonal Equilibration, and Hadamard Non-Multiplicativity:**
   Relates `FMDHestenesPolarizedSlaterBridge.det_interleavedRealify` to the
   norm-squared `det_ℝ(realify M) = normSq(det_{ℝ[J]} M)` (which collapses
   `100%` of `det_{ℝ[J]}` phase angles on unitary overlaps), proves two-sided
   diagonal scaling invariance over `ℝ[J]`, and constructs an explicit `3×3`
   Bargmann 3-cycle counterexample showing `det(W ⊙ U) ≠ det(W) * det(U)`.
3. **Galilean-Covariant FMD Gaussian Kinematics (`a_eff` & Centered Chirp):**
   Evaluates the complex Gaussian exponent `-∑ (r_i - b_i)² / (2 a)` at
   `complexCentre a r_k k_k` (`a_R > 0`), isolating the centered chirp
   `‖r - r_k‖²`, effective Fisher width `a_eff = (a_R² + a_I²) / a_R`,
   Galilean-invariant velocity field with breathing divergence
   `∇·v_k = 3 ℏ a_I / (m (a_R² + a_I²))`, and Fisher information `6 / a_eff`.
4. **Pauli--Bures Spin-Stiffness Extension of `BohmMadelungFisher` & Mermin--Ho Vorticity:**
   Extends `bohm_expectation_eq_one_eighth_fisher` with non-negative spin
   stiffness `ρ ∑ ‖∂_a s‖²`, proves the exact Mermin--Ho vorticity identity
   `∂_i v_j - ∂_j v_i = -(ℏ / (2 m)) * (s · (∂_i s × ∂_j s))`, and exhibits a
   non-irrotational equatorial spin texture.
-/

noncomputable section

namespace InfoGeometry.Canonical.FMDMadelungHestenesCovariantBridge

open scoped BigOperators TensorProduct

/-! ## 1. Commutative Real Phase Plane `ℝ[J]` (`J² = -1`) -/

/-- Commutative real phase subalgebra `ℝ ⊕ ℝ J` with `J² = -1`. -/
@[ext]
structure RealPhasePlane : Type where
  re : ℝ
  im : ℝ

namespace RealPhasePlane

/-- Real-phase imaginary generator `J` (`J² = -1`). -/
def J : RealPhasePlane := ⟨0, 1⟩

/-- Squared Euclidean modulus `z.re² + z.im²`. -/
def normSq (z : RealPhasePlane) : ℝ := z.re ^ 2 + z.im ^ 2

/-- Real planar unit rotor `cos θ + J sin θ`. -/
def rotor (θ : ℝ) : RealPhasePlane := ⟨Real.cos θ, Real.sin θ⟩

instance : Zero RealPhasePlane := ⟨⟨0, 0⟩⟩
instance : One RealPhasePlane := ⟨⟨1, 0⟩⟩
instance : Add RealPhasePlane := ⟨fun a b => ⟨a.re + b.re, a.im + b.im⟩⟩
instance : Neg RealPhasePlane := ⟨fun a => ⟨-a.re, -a.im⟩⟩
instance : Sub RealPhasePlane := ⟨fun a b => ⟨a.re - b.re, a.im - b.im⟩⟩
instance : Mul RealPhasePlane :=
  ⟨fun a b => ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩⟩
instance : SMul ℝ RealPhasePlane := ⟨fun r a => ⟨r * a.re, r * a.im⟩⟩
instance : NatCast RealPhasePlane := ⟨fun n => ⟨(n : ℝ), 0⟩⟩
instance : IntCast RealPhasePlane := ⟨fun n => ⟨(n : ℝ), 0⟩⟩

@[simp] theorem zero_re : (0 : RealPhasePlane).re = 0 := rfl
@[simp] theorem zero_im : (0 : RealPhasePlane).im = 0 := rfl
@[simp] theorem one_re : (1 : RealPhasePlane).re = 1 := rfl
@[simp] theorem one_im : (1 : RealPhasePlane).im = 0 := rfl
@[simp] theorem add_re (a b : RealPhasePlane) : (a + b).re = a.re + b.re := rfl
@[simp] theorem add_im (a b : RealPhasePlane) : (a + b).im = a.im + b.im := rfl
@[simp] theorem neg_re (a : RealPhasePlane) : (-a).re = -a.re := rfl
@[simp] theorem neg_im (a : RealPhasePlane) : (-a).im = -a.im := rfl
@[simp] theorem sub_re (a b : RealPhasePlane) : (a - b).re = a.re - b.re := rfl
@[simp] theorem sub_im (a b : RealPhasePlane) : (a - b).im = a.im - b.im := rfl
@[simp] theorem mul_re (a b : RealPhasePlane) :
    (a * b).re = a.re * b.re - a.im * b.im := rfl
@[simp] theorem mul_im (a b : RealPhasePlane) :
    (a * b).im = a.re * b.im + a.im * b.re := rfl
@[simp] theorem smul_re (r : ℝ) (a : RealPhasePlane) : (r • a).re = r * a.re := rfl
@[simp] theorem smul_im (r : ℝ) (a : RealPhasePlane) : (r • a).im = r * a.im := rfl
@[simp] theorem natCast_re (n : ℕ) : ((n : RealPhasePlane)).re = (n : ℝ) := rfl
@[simp] theorem natCast_im (n : ℕ) : ((n : RealPhasePlane)).im = 0 := rfl
@[simp] theorem ofNat_re (n : ℕ) [n.AtLeastTwo] :
    (OfNat.ofNat n : RealPhasePlane).re = (n : ℝ) := rfl
@[simp] theorem ofNat_im (n : ℕ) [n.AtLeastTwo] :
    (OfNat.ofNat n : RealPhasePlane).im = 0 := rfl
@[simp] theorem intCast_re (n : ℤ) : ((n : RealPhasePlane)).re = (n : ℝ) := rfl
@[simp] theorem intCast_im (n : ℤ) : ((n : RealPhasePlane)).im = 0 := rfl

instance : CommRing RealPhasePlane where
  add_assoc a b c := by ext <;> simp <;> ring
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  add_comm a b := by ext <;> simp <;> ring
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_assoc a b c := by ext <;> simp <;> ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  mul_comm a b := by ext <;> simp <;> ring
  natCast_zero := by ext <;> simp
  natCast_succ n := by ext <;> simp
  intCast_ofNat n := by ext <;> simp
  intCast_negSucc n := by ext <;> simp

instance : Nontrivial RealPhasePlane where
  exists_pair_ne := ⟨0, 1, fun h => by have := congrArg RealPhasePlane.re h; norm_num at this⟩

instance : Module ℝ RealPhasePlane where
  one_smul a := by ext <;> simp
  mul_smul r s a := by ext <;> simp [mul_assoc]
  smul_zero r := by ext <;> simp
  smul_add r a b := by ext <;> simp [mul_add]
  add_smul r s a := by ext <;> simp [add_mul]
  zero_smul a := by ext <;> simp

instance : Algebra ℝ RealPhasePlane :=
  Algebra.ofModule (by intro r a b; ext <;> simp <;> ring)
    (by intro r a b; ext <;> simp <;> ring)

@[simp] theorem algebraMap_re (r : ℝ) : (algebraMap ℝ RealPhasePlane r).re = r := by
  simp [Algebra.algebraMap_eq_smul_one]

@[simp] theorem algebraMap_im (r : ℝ) : (algebraMap ℝ RealPhasePlane r).im = 0 := by
  simp [Algebra.algebraMap_eq_smul_one]

@[simp] theorem J_sq : J * J = (-1 : RealPhasePlane) := by
  ext <;> simp [J]

@[simp] theorem rotor_normSq (θ : ℝ) : (rotor θ).normSq = 1 := by
  simp [rotor, normSq, Real.cos_sq_add_sin_sq]

/-- Ring-algebra equivalence `ℝ[J] ≃ₐ[ℝ] ℂ`. -/
def toComplex : RealPhasePlane ≃ₐ[ℝ] ℂ where
  toFun z := ⟨z.re, z.im⟩
  invFun w := ⟨w.re, w.im⟩
  left_inv z := by ext <;> rfl
  right_inv w := Complex.ext rfl rfl
  map_mul' a b := Complex.ext (by simp) (by simp)
  map_add' a b := Complex.ext rfl rfl
  commutes' r := Complex.ext (by simp) (by simp)

@[simp] theorem toComplex_normSq (z : RealPhasePlane) :
    Complex.normSq (toComplex z) = z.normSq := by
  simp [toComplex, Complex.normSq_apply, normSq, sq]

/-- Explicit `ℝ`-linear isomorphism `RealPhasePlane ≃ₗ[ℝ] (Fin 2 → ℝ)`. -/
def realLinearEquiv : RealPhasePlane ≃ₗ[ℝ] (Fin 2 → ℝ) where
  toFun z := ![z.re, z.im]
  invFun f := ⟨f 0, f 1⟩
  left_inv z := by ext <;> rfl
  right_inv f := by ext i; fin_cases i <;> rfl
  map_add' a b := by ext i; fin_cases i <;> rfl
  map_smul' r a := by ext i; fin_cases i <;> rfl

/-- Explicit `ℝ`-basis `![1, J]` of `RealPhasePlane`, proving `finrank ℝ RealPhasePlane = 2`. -/
def realBasis : Module.Basis (Fin 2) ℝ RealPhasePlane :=
  (Pi.basisFun ℝ (Fin 2)).map realLinearEquiv.symm

theorem finrank_realPhasePlane : Module.finrank ℝ RealPhasePlane = 2 := by
  rw [Module.finrank_eq_card_basis realBasis, Fintype.card_fin]

end RealPhasePlane

/-! ## 2. Right-Action `Spin(3)` Covariance & Balanced `8D` Tensor Product -/

section RightActionSpinAndBalancedTensor

/-- Quaternion unit `i` (`qI² = -1`), generating spatial `23`-plane rotations. -/
def qI : Quaternion ℝ := ⟨0, 1, 0, 0⟩

/-- Quaternion unit `j` (`qJ² = -1`). -/
def qJ : Quaternion ℝ := ⟨0, 0, 1, 0⟩

/-- Quaternion unit `k` (`qK² = -1`), representing the Hestenes Pauli phase bivector `e₂₁`. -/
def qK : Quaternion ℝ := ⟨0, 0, 0, 1⟩

/-- Left spatial rotor action `Λ * ψ` on a Pauli spinor `ψ ∈ Cl⁺(3,0) ≅ ℍ`. -/
def leftRot (Λ ψ : Quaternion ℝ) : Quaternion ℝ := Λ * ψ

/-- Right quantum phase action `ψ * p`. -/
def rightPhase (p ψ : Quaternion ℝ) : Quaternion ℝ := ψ * p

/-- Left quantum phase action `p * ψ`. -/
def leftPhase (p ψ : Quaternion ℝ) : Quaternion ℝ := p * ψ

/-- Spatial `Spin(3)` rotations on the left always commute with right phase action. -/
theorem leftRot_commutes_rightPhase (Λ p ψ : Quaternion ℝ) :
    leftRot Λ (rightPhase p ψ) = rightPhase p (leftRot Λ ψ) := by
  simp [leftRot, rightPhase, mul_assoc]

/-- Left phase multiplication fails to commute with spatial `qI`: `[qI, qK] = -2 qJ ≠ 0`. -/
theorem leftRot_qI_not_commutes_leftPhase_qK :
    leftRot qI (leftPhase qK 1) - leftPhase qK (leftRot qI 1) = (-2 : ℝ) • qJ ∧
      leftRot qI (leftPhase qK 1) ≠ leftPhase qK (leftRot qI 1) := by
  have hdiff : leftRot qI (leftPhase qK 1) - leftPhase qK (leftRot qI 1) = (-2 : ℝ) • qJ := by
    ext <;> (simp [leftRot, leftPhase, qI, qJ, qK]; try norm_num)
  refine ⟨hdiff, ?_⟩
  intro heq
  rw [heq, sub_self] at hdiff
  have hj := congrArg QuaternionAlgebra.imJ hdiff
  simp [qJ] at hj

/-- For any rotation angle `θ`, the spatial rotor `Λ(θ) = cos(θ/2) + sin(θ/2) qI`
fails to commute with left phase `qK` whenever `sin(θ/2) ≠ 0`. -/
theorem leftRot_rotor_leftPhase_commutator (θ : ℝ) (ψ : Quaternion ℝ) :
    let Λ : Quaternion ℝ := (Real.cos (θ / 2) : ℝ) • (1 : Quaternion ℝ) +
        (Real.sin (θ / 2) : ℝ) • qI
    leftRot Λ (leftPhase qK ψ) - leftPhase qK (leftRot Λ ψ) =
      ((-2 * Real.sin (θ / 2)) • qJ) * ψ := by
  intro Λ
  have hcomm : Λ * qK - qK * Λ = (-2 * Real.sin (θ / 2)) • qJ := by
    ext <;> (simp [Λ, qI, qJ, qK]; try ring)
  calc
    leftRot Λ (leftPhase qK ψ) - leftPhase qK (leftRot Λ ψ)
        = (Λ * qK - qK * Λ) * ψ := by simp [leftRot, leftPhase, sub_mul, mul_assoc]
    _ = ((-2 * Real.sin (θ / 2)) • qJ) * ψ := by rw [hcomm]

/-- Right `U(1)` phase gauge `u = cos α + sin α qK` leaves the spin polarization vector
`(R * u) * qK * star (R * u) = R * qK * star R` strictly invariant. -/
theorem rightPhase_preserves_spinVector (R : Quaternion ℝ) (α : ℝ) :
    let u : Quaternion ℝ := (Real.cos α : ℝ) • (1 : Quaternion ℝ) + (Real.sin α : ℝ) • qK
    (R * u) * qK * star (R * u) = R * qK * star R := by
  intro u
  have hu : u * qK * star u = qK := by
    ext <;> simp [u, qK]
    · ring
    · calc Real.sin α * Real.sin α + Real.cos α * Real.cos α
          = Real.sin α ^ 2 + Real.cos α ^ 2 := by ring
      _ = 1 := Real.sin_sq_add_cos_sq α
  have hlin : (R * u) * qK * star (R * u) = R * (u * qK * star u) * star R := by
    rw [star_mul]
    simp only [mul_assoc]
  rw [hlin, hu]

/-- Wrapper carrier for `Quaternion ℝ` equipped with right `RealPhasePlane` action
`z • q = q * (z.re + z.im qK)`, keeping `Algebra ℝ` scalar tower exact and free of
global instance diamonds. -/
@[ext]
structure BalancedHQuaternion : Type where
  q : Quaternion ℝ

namespace BalancedHQuaternion

instance : Zero BalancedHQuaternion := ⟨⟨0⟩⟩
instance : Add BalancedHQuaternion := ⟨fun a b => ⟨a.q + b.q⟩⟩
instance : Neg BalancedHQuaternion := ⟨fun a => ⟨-a.q⟩⟩

@[simp] theorem zero_q : (0 : BalancedHQuaternion).q = 0 := rfl
@[simp] theorem add_q (a b : BalancedHQuaternion) : (a + b).q = a.q + b.q := rfl
@[simp] theorem neg_q (a : BalancedHQuaternion) : (-a).q = -a.q := rfl

instance : AddCommGroup BalancedHQuaternion where
  add_assoc a b c := BalancedHQuaternion.ext (add_assoc a.q b.q c.q)
  zero_add a := BalancedHQuaternion.ext (zero_add a.q)
  add_zero a := BalancedHQuaternion.ext (add_zero a.q)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := BalancedHQuaternion.ext (neg_add_cancel a.q)
  add_comm a b := BalancedHQuaternion.ext (add_comm a.q b.q)

private def embedPhase (z : RealPhasePlane) : Quaternion ℝ := ⟨z.re, 0, 0, z.im⟩

private theorem embedPhase_add (a b : RealPhasePlane) :
    embedPhase (a + b) = embedPhase a + embedPhase b := by
  ext <;> simp [embedPhase]

private theorem embedPhase_mul (a b : RealPhasePlane) :
    embedPhase (a * b) = embedPhase a * embedPhase b := by
  ext <;> simp [embedPhase]

private theorem embedPhase_comm (a b : RealPhasePlane) :
    embedPhase a * embedPhase b = embedPhase b * embedPhase a := by
  rw [← embedPhase_mul, mul_comm, embedPhase_mul]

private theorem embedPhase_one : embedPhase 1 = 1 := by
  ext <;> simp [embedPhase]

private theorem embedPhase_zero : embedPhase 0 = 0 := by
  ext <;> simp [embedPhase]

private theorem embedPhase_J : embedPhase RealPhasePlane.J = qK := by
  ext <;> simp [embedPhase, RealPhasePlane.J, qK]

instance : SMul RealPhasePlane BalancedHQuaternion := ⟨fun z x => ⟨x.q * embedPhase z⟩⟩

@[simp] theorem smul_phase_q (z : RealPhasePlane) (x : BalancedHQuaternion) :
    (z • x).q = x.q * embedPhase z := rfl

instance : Module RealPhasePlane BalancedHQuaternion where
  one_smul x := BalancedHQuaternion.ext (by simp [embedPhase_one])
  mul_smul a b x := BalancedHQuaternion.ext (by
    simp only [smul_phase_q, embedPhase_mul]
    rw [embedPhase_comm a b, mul_assoc])
  smul_zero a := BalancedHQuaternion.ext (by simp)
  smul_add a x y := BalancedHQuaternion.ext (by simp [add_mul])
  add_smul a b x := BalancedHQuaternion.ext (by simp [embedPhase_add, mul_add])
  zero_smul x := BalancedHQuaternion.ext (by simp [embedPhase_zero])

instance : SMul ℝ BalancedHQuaternion := ⟨fun r x => ⟨r • x.q⟩⟩

@[simp] theorem smul_real_q (r : ℝ) (x : BalancedHQuaternion) :
    (r • x).q = r • x.q := rfl

instance : Module ℝ BalancedHQuaternion where
  one_smul x := BalancedHQuaternion.ext (one_smul ℝ x.q)
  mul_smul r s x := BalancedHQuaternion.ext (mul_smul r s x.q)
  smul_zero r := BalancedHQuaternion.ext (smul_zero r)
  smul_add r x y := BalancedHQuaternion.ext (smul_add r x.q y.q)
  add_smul r s x := BalancedHQuaternion.ext (add_smul r s x.q)
  zero_smul x := BalancedHQuaternion.ext (zero_smul ℝ x.q)

instance : IsScalarTower ℝ RealPhasePlane BalancedHQuaternion where
  smul_assoc r z x := BalancedHQuaternion.ext (by
    change x.q * embedPhase (r • z) = r • (x.q * embedPhase z)
    ext <;> simp [embedPhase] <;> ring)

/-- Explicit `ℝ[J]`-linear equivalence `BalancedHQuaternion ≃ₗ[ℝ[J]] (Fin 2 → ℝ[J])`. -/
def phaseLinearEquiv : BalancedHQuaternion ≃ₗ[RealPhasePlane] (Fin 2 → RealPhasePlane) where
  toFun x := ![⟨x.q.re, x.q.imK⟩, ⟨x.q.imI, -x.q.imJ⟩]
  invFun f := ⟨⟨(f 0).re, (f 1).re, -(f 1).im, (f 0).im⟩⟩
  left_inv x := BalancedHQuaternion.ext (by ext <;> simp)
  right_inv f := funext fun i => by
    fin_cases i <;> exact RealPhasePlane.ext (by simp) (by simp)
  map_add' a b := funext fun i => by
    fin_cases i <;> exact RealPhasePlane.ext (by simp) (by simp [add_comm])
  map_smul' z a := funext fun i => by
    fin_cases i <;> exact RealPhasePlane.ext (by simp [embedPhase]; ring) (by simp [embedPhase]; ring)

/-- Explicit 2-element basis `![1, qI]` of `BalancedHQuaternion` over `RealPhasePlane`. -/
def phaseBasis : Module.Basis (Fin 2) RealPhasePlane BalancedHQuaternion :=
  (Pi.basisFun RealPhasePlane (Fin 2)).map phaseLinearEquiv.symm

/-- Explicit `ℝ`-linear equivalence `BalancedHQuaternion ≃ₗ[ℝ] (Fin 4 → ℝ)`. -/
def realLinearEquiv : BalancedHQuaternion ≃ₗ[ℝ] (Fin 4 → ℝ) where
  toFun x := ![x.q.re, x.q.imI, x.q.imJ, x.q.imK]
  invFun f := ⟨⟨f 0, f 1, f 2, f 3⟩⟩
  left_inv x := BalancedHQuaternion.ext (by ext <;> rfl)
  right_inv f := by ext i; fin_cases i <;> rfl
  map_add' a b := by ext i; fin_cases i <;> rfl
  map_smul' r a := by ext i; fin_cases i <;> rfl

/-- Explicit 4-element `ℝ`-basis of `BalancedHQuaternion`. -/
def realBasis : Module.Basis (Fin 4) ℝ BalancedHQuaternion :=
  (Pi.basisFun ℝ (Fin 4)).map realLinearEquiv.symm

instance : Module.Free RealPhasePlane BalancedHQuaternion :=
  Module.Free.of_basis phaseBasis

instance : Module.Free ℝ BalancedHQuaternion :=
  Module.Free.of_basis realBasis

theorem finrank_over_phase : Module.finrank RealPhasePlane BalancedHQuaternion = 2 := by
  rw [Module.finrank_eq_card_basis phaseBasis, Fintype.card_fin]

theorem finrank_over_real : Module.finrank ℝ BalancedHQuaternion = 4 := by
  rw [Module.finrank_eq_card_basis realBasis, Fintype.card_fin]

end BalancedHQuaternion

/-- Balanced spin--isospin nucleon carrier `ℍ_spin ⊗_{ℝ[J]} ℍ_iso`. -/
@[reducible] def BalancedSpinIsospin :=
  BalancedHQuaternion ⊗[RealPhasePlane] BalancedHQuaternion

/-- Naive unquotiented real tensor carrier `ℝ[J] ⊗_ℝ ℍ_spin ⊗_ℝ ℍ_iso`. -/
@[reducible] def UnquotientedRealTensor :=
  RealPhasePlane ⊗[ℝ] (BalancedHQuaternion ⊗[ℝ] BalancedHQuaternion)

/-- In `BalancedSpinIsospin`, right phase rotation on the spin factor equals right
phase rotation on the isospin factor: `(R * qK) ⊗ T = R ⊗ (T * qK)`. -/
theorem balanced_spin_isospin_right_phase_eq (R T : Quaternion ℝ) :
    (⟨R * qK⟩ : BalancedHQuaternion) ⊗ₜ[RealPhasePlane] (⟨T⟩ : BalancedHQuaternion) =
      (⟨R⟩ : BalancedHQuaternion) ⊗ₜ[RealPhasePlane] (⟨T * qK⟩ : BalancedHQuaternion) := by
  have h1 : (⟨R * qK⟩ : BalancedHQuaternion) = RealPhasePlane.J • ⟨R⟩ := by
    apply BalancedHQuaternion.ext
    simp [BalancedHQuaternion.embedPhase_J]
  have h2 : (⟨T * qK⟩ : BalancedHQuaternion) = RealPhasePlane.J • ⟨T⟩ := by
    apply BalancedHQuaternion.ext
    simp [BalancedHQuaternion.embedPhase_J]
  rw [h1, h2, TensorProduct.smul_tmul]

theorem finrank_balanced_spin_isospin_over_phase :
    Module.finrank RealPhasePlane BalancedSpinIsospin = 4 := by
  rw [Module.finrank_tensorProduct, BalancedHQuaternion.finrank_over_phase]

/-- The balanced `ℝ[J]`-tensor product has exact real dimension `8` (matching `ℂ⁴`). -/
theorem finrank_balanced_spin_isospin_eq_eight :
    Module.finrank ℝ BalancedSpinIsospin = 8 := by
  have hmul := Module.finrank_mul_finrank ℝ RealPhasePlane BalancedSpinIsospin
  rw [RealPhasePlane.finrank_realPhasePlane, finrank_balanced_spin_isospin_over_phase] at hmul
  exact hmul.symm

/-- The balanced carrier is explicitly coordinatized by four complex entries.
The coordinates come from the tensor-product basis induced by the two
right-phase quaternion bases, followed by `RealPhasePlane.toComplex`; this is
stronger than the equality of real dimensions alone. -/
noncomputable def balancedSpinIsospinComplexFourEquiv :
    BalancedSpinIsospin ≃ₗ[ℝ] (Fin 4 → ℂ) := by
  let b : Module.Basis (Fin 2 × Fin 2) RealPhasePlane BalancedSpinIsospin :=
    Module.Basis.tensorProduct BalancedHQuaternion.phaseBasis
      BalancedHQuaternion.phaseBasis
  exact b.equivFun.restrictScalars ℝ ≪≫ₗ
    LinearEquiv.piCongrRight (fun _ : Fin 2 × Fin 2 =>
      RealPhasePlane.toComplex.toLinearEquiv) ≪≫ₗ
    LinearEquiv.piCongrLeft ℝ (fun _ : Fin 4 => ℂ) finProdFinEquiv

/-- The unquotiented `ℝ`-tensor product has real dimension `32`, introducing
`32 - 8 = 24` spurious mirror degrees of freedom. -/
theorem finrank_unquotiented_real_tensor_eq_thirtyTwo :
    Module.finrank ℝ UnquotientedRealTensor = 32 ∧
      Module.finrank ℝ UnquotientedRealTensor - Module.finrank ℝ BalancedSpinIsospin = 24 := by
  have h1 : Module.finrank ℝ (BalancedHQuaternion ⊗[ℝ] BalancedHQuaternion) = 16 := by
    rw [Module.finrank_tensorProduct, BalancedHQuaternion.finrank_over_real]
  have h2 : Module.finrank ℝ UnquotientedRealTensor = 32 := by
    rw [Module.finrank_tensorProduct, RealPhasePlane.finrank_realPhasePlane, h1]
  exact ⟨h2, by rw [h2, finrank_balanced_spin_isospin_eq_eight]⟩

end RightActionSpinAndBalancedTensor

/-! ## 3. Phase Erasure of `det_ℝ ∘ realify` vs. Exact `det_{ℝ[J]}` & Hadamard Obstruction -/

section DeterminantPhaseAndHadamard

open InfoGeometry.Canonical.HestenesCartanPhaseTransport
open InfoGeometry.Canonical.BipolarCartanCl3PhaseBridge
open InfoGeometry.Canonical.HestenesPauliEvenClifford
open InfoGeometry.Canonical.FMDHestenesPolarizedSlaterBridge

/-- Standard `2×2` real block matrix representation of `z ∈ ℝ[J]`. -/
def realPhaseMat2x2 (z : RealPhasePlane) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![z.re, -z.im; z.im, z.re]

/-- Determinant of the real `2×2` block matrix equals `z.normSq = z.re² + z.im²`. -/
theorem det_realPhaseMat2x2_eq_normSq (z : RealPhasePlane) :
    (realPhaseMat2x2 z).det = z.normSq := by
  simp [realPhaseMat2x2, Matrix.det_fin_two, RealPhasePlane.normSq, sq]

/-- Unit phase rotors `e^{J θ}` have `det_ℝ(realify) = 1` identically, erasing all `θ`-phase
information preserved by `det_{ℝ[J]}`. -/
theorem realify_det_phase_erasure_unit (θ : ℝ) (hθ : Real.cos θ ≠ 1 ∨ Real.sin θ ≠ 0) :
    (realPhaseMat2x2 (RealPhasePlane.rotor θ)).det = 1 ∧
      (!![RealPhasePlane.rotor θ] : Matrix (Fin 1) (Fin 1) RealPhasePlane).det ≠ 1 := by
  refine ⟨by rw [det_realPhaseMat2x2_eq_normSq, RealPhasePlane.rotor_normSq], ?_⟩
  intro h1
  simp only [Matrix.det_fin_one, Matrix.of_apply, Matrix.cons_val_fin_one] at h1
  rcases hθ with hcos | hsin
  · exact hcos (congrArg RealPhasePlane.re h1)
  · exact hsin (congrArg RealPhasePlane.im h1)

/-- Entrywise lifting of a `2×2` matrix over `RealPhasePlane` to `M2C`. -/
def mat2PhaseToComplex (B : Matrix (Fin 2) (Fin 2) RealPhasePlane) : M2C :=
  B.map RealPhasePlane.toComplex

theorem toComplex_det_mat2 (B : Matrix (Fin 2) (Fin 2) RealPhasePlane) :
    RealPhasePlane.toComplex B.det = (mat2PhaseToComplex B).det := by
  simpa [mat2PhaseToComplex] using RealPhasePlane.toComplex.toRingHom.map_det B

/-- Determinants over the real phase plane preserve their phase in every finite
dimension: applying the algebra equivalence `ℝ[J] ≃ ℝ ℂ` after taking the
determinant agrees with taking the determinant after entrywise conversion. -/
theorem toComplex_det_general {n : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix n n RealPhasePlane) :
    RealPhasePlane.toComplex B.det = (B.map RealPhasePlane.toComplex).det := by
  exact RealPhasePlane.toComplex.toRingHom.map_det B

/-- Restricting scalars of a finite-dimensional complex-linear endomorphism to
`ℝ` changes its determinant to the algebraic norm of the original determinant.
This is the basis-independent core of the coordinate formula
`det_ℝ(realify A) = |det_ℂ A|²`. Identifying a chosen realification matrix with
this restriction-of-scalars map is a separate representation lemma. -/
theorem restrictScalars_det_eq_complex_algebraNorm
    {V : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V]
    [IsScalarTower ℝ ℂ V] [Module.Free ℂ V] [Module.Finite ℂ V]
    (f : V →ₗ[ℂ] V) :
    (f.restrictScalars ℝ).det = Algebra.norm ℝ (f.det) := by
  rw [LinearMap.det_restrictScalars]

/-- The real coordinate matrix of a complex matrix acting on `n → ℂ`, using
the basis obtained by refining the real phase-plane basis with the standard
token basis. The explicit coordinate order is `Fin 2 × n`. -/
noncomputable def complexMatrixRealificationBasis (n : Type*) [Fintype n]
    [DecidableEq n] : Module.Basis (Fin 2 × n) ℝ (n → ℂ) :=
  (RealPhasePlane.realBasis.map RealPhasePlane.toComplex.toLinearEquiv).smulTower
    (Pi.basisFun ℂ n)

/-- Concrete real matrix for the restriction of scalars of `A : M_n(ℂ)`, in
the tensor-product basis `Fin 2 × n` (phase coordinate first). -/
noncomputable def complexMatrixRealification {n : Type*} [Fintype n]
    [DecidableEq n] (A : Matrix n n ℂ) :
    Matrix (Fin 2 × n) (Fin 2 × n) ℝ :=
  ((Matrix.toLin' A).restrictScalars ℝ).toMatrix
    (complexMatrixRealificationBasis n) (complexMatrixRealificationBasis n)

/-- Determinant of the actual finite real coordinate matrix of a complex
matrix's restriction of scalars. This arbitrary-dimensional statement does
not use the special `2 × 2` carrier from the existing Clifford realification. -/
theorem complexMatrixRealification_det {n : Type*} [Fintype n]
    [DecidableEq n] (A : Matrix n n ℂ) :
    (complexMatrixRealification A).det = Complex.normSq A.det := by
  calc
    (complexMatrixRealification A).det =
        ((Matrix.toLin' A).restrictScalars ℝ).det := by
      rw [complexMatrixRealification, LinearMap.det_toMatrix]
    _ = Algebra.norm ℝ ((Matrix.toLin' A).det) := LinearMap.det_restrictScalars
    _ = Complex.normSq A.det := by
      rw [Algebra.norm_complex_apply]
      congr 1
      exact (LinearMap.det_toMatrix' (Matrix.toLin' A)).symm.trans
        (by simp)

/-- The conventional interleaved index order `n × Fin 2`, obtained by
permuting the phase-first realification coordinates. -/
noncomputable def complexMatrixInterleavedRealification {n : Type*} [Fintype n]
    [DecidableEq n] (A : Matrix n n ℂ) :
    Matrix (n × Fin 2) (n × Fin 2) ℝ :=
  (complexMatrixRealification A).reindex (Equiv.prodComm (Fin 2) n)
    (Equiv.prodComm (Fin 2) n)

/-- The arbitrary-dimensional determinant formula is independent of whether
realification coordinates are phase-first or token-interleaved. -/
theorem complexMatrixInterleavedRealification_det {n : Type*} [Fintype n]
    [DecidableEq n] (A : Matrix n n ℂ) :
    (complexMatrixInterleavedRealification A).det = Complex.normSq A.det := by
  rw [complexMatrixInterleavedRealification, Matrix.det_reindex_self,
    complexMatrixRealification_det]

/-- Linking `FMDHestenesPolarizedSlaterBridge.det_interleavedRealify`: the real `4×4`
interleaved determinant equals `normSq (det_{ℝ[J]} B)`, erasing the `ℝ[J]` phase rotor. -/
theorem interleavedRealify_det_eq_realPhaseDet_normSq (B : Matrix (Fin 2) (Fin 2) RealPhasePlane) :
    (interleavedRealify (mat2PhaseToComplex B)).det = B.det.normSq := by
  rw [det_interleavedRealify, ← toComplex_det_mat2, RealPhasePlane.toComplex_normSq]

/-- Explicit `2×2` diagonal unitary witness `diag(rotor θ, 1)`: its `4×4` `interleavedRealify`
real determinant is identically `1`, while its `ℝ[J]`-valued determinant is `rotor θ`. -/
theorem interleavedRealify_twoByTwo_unitary_phase_erasure (θ : ℝ)
    (hθ : Real.cos θ ≠ 1 ∨ Real.sin θ ≠ 0) :
    let B : Matrix (Fin 2) (Fin 2) RealPhasePlane :=
      Matrix.diagonal ![RealPhasePlane.rotor θ, 1]
    (interleavedRealify (mat2PhaseToComplex B)).det = 1 ∧ B.det ≠ 1 := by
  intro B
  have hdetB : B.det = RealPhasePlane.rotor θ := by
    simp [B, Matrix.det_diagonal]
  refine ⟨?_, ?_⟩
  · rw [interleavedRealify_det_eq_realPhaseDet_normSq, hdetB, RealPhasePlane.rotor_normSq]
  · rw [hdetB]
    intro h1
    rcases hθ with hcos | hsin
    · exact hcos (congrArg RealPhasePlane.re h1)
    · exact hsin (congrArg RealPhasePlane.im h1)

/-- Two-sided diagonal scaling `D_1 B D_2` scales `det_{ℝ[J]}` by the product of its diagonal
entries. Phase preservation for Bargmann cycles requires positive-real diagonal factors and is
proved separately below. -/
theorem det_realPhase_twoSidedDiagonal {n : Type*} [Fintype n] [DecidableEq n]
    (u v : n → RealPhasePlane) (B : Matrix n n RealPhasePlane) :
    (Matrix.diagonal u * B * Matrix.diagonal v).det =
      (∏ i : n, u i) * (∏ j : n, v j) * B.det := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
  ring

/-- Entrywise Hadamard product of matrices over `ℝ[J]`. -/
def hadamardProd {m n α : Type*} [Mul α] (A B : Matrix m n α) : Matrix m n α :=
  Matrix.of fun i j => A i j * B i j

/-- Ordered Bargmann product around the three-cycle `i → j → k → i`. -/
def bargmannCycle {n : Type*} [DecidableEq n]
    (B : Matrix n n RealPhasePlane) (i j k : n) : RealPhasePlane :=
  B i j * B j k * B k i

/-- Positive-real left and right diagonal rescalings multiply an ordered Bargmann cycle by a
positive real scalar. Thus its phase is unchanged wherever the original cycle is nonzero. -/
theorem bargmannCycle_positiveRealDiagonalScaling {n : Type*} [Fintype n] [DecidableEq n]
    (u v : n → ℝ) (B : Matrix n n RealPhasePlane) (i j k : n)
    (hu : ∀ a, 0 < u a) (hv : ∀ a, 0 < v a) :
    let B' := Matrix.diagonal (fun a => algebraMap ℝ RealPhasePlane (u a)) * B *
      Matrix.diagonal (fun a => algebraMap ℝ RealPhasePlane (v a))
    bargmannCycle B' i j k =
        algebraMap ℝ RealPhasePlane (u i * u j * u k * v i * v j * v k) *
          bargmannCycle B i j k ∧
      0 < u i * u j * u k * v i * v j * v k := by
  let B' := Matrix.diagonal (fun a => algebraMap ℝ RealPhasePlane (u a)) * B *
    Matrix.diagonal (fun a => algebraMap ℝ RealPhasePlane (v a))
  have hentry (a b : n) :
      B' a b = algebraMap ℝ RealPhasePlane (u a) * B a b *
        algebraMap ℝ RealPhasePlane (v b) := by
    simp [B', Matrix.diagonal_mul, Matrix.mul_diagonal]
  have hfactor :
      algebraMap ℝ RealPhasePlane (u i * u j * u k * v i * v j * v k) =
        algebraMap ℝ RealPhasePlane (u i) * algebraMap ℝ RealPhasePlane (u j) *
          algebraMap ℝ RealPhasePlane (u k) * algebraMap ℝ RealPhasePlane (v i) *
          algebraMap ℝ RealPhasePlane (v j) * algebraMap ℝ RealPhasePlane (v k) := by
    simp only [map_mul]
  constructor
  · change B' i j * B' j k * B' k i =
      algebraMap ℝ RealPhasePlane (u i * u j * u k * v i * v j * v k) *
        (B i j * B j k * B k i)
    rw [hentry, hentry, hentry, hfactor]
    ring
  · exact mul_pos
      (mul_pos
        (mul_pos
          (mul_pos
            (mul_pos (hu i) (hu j)) (hu k))
          (hv i))
        (hv j))
      (hv k)

/-- Explicit `3×3` Bargmann 3-cycle counterexample showing Hadamard entrywise factorization
is NOT multiplicative under determinant: `U_{01} U_{12} U_{20} = J * J * 1 = -1` gives
non-trivial Berry curvature where `det(W ⊙ U) ≠ det(W) * det(U)`. -/
theorem hadamard_det_not_multiplicative_witness :
    let J := RealPhasePlane.J
    let W : Matrix (Fin 3) (Fin 3) RealPhasePlane :=
      !![2, 1, 1; 1, 2, 1; 1, 1, 2]
    let U : Matrix (Fin 3) (Fin 3) RealPhasePlane :=
      !![1, J, 1; -J, 1, J; 1, -J, 1]
    U 0 1 * U 1 2 * U 2 0 = -1 ∧ (hadamardProd W U).det ≠ W.det * U.det := by
  intro J W U
  have hcycle : U 0 1 * U 1 2 * U 2 0 = -1 := by
    ext <;> simp [U, J, RealPhasePlane.J]
  refine ⟨hcycle, ?_⟩
  intro heq
  have htwo : (2 : RealPhasePlane) = ⟨2, 0⟩ := by
    rw [← one_add_one_eq_two]
    exact RealPhasePlane.ext (by simp; norm_num) (by simp)
  have h1 : (hadamardProd W U).det = 0 := by
    apply RealPhasePlane.ext
    all_goals simp [hadamardProd, W, U, Matrix.det_fin_three, J, RealPhasePlane.J, htwo]
    all_goals norm_num
  have h2 : W.det * U.det = ⟨-16, 0⟩ := by
    have hW : W.det = ⟨4, 0⟩ := by
      apply RealPhasePlane.ext
      all_goals simp [W, Matrix.det_fin_three, htwo]
      all_goals norm_num
    have hU : U.det = ⟨-4, 0⟩ := by
      apply RealPhasePlane.ext
      all_goals simp [U, Matrix.det_fin_three, J, RealPhasePlane.J]
      all_goals norm_num
    rw [hW, hU]
    exact RealPhasePlane.ext (by simp; norm_num) (by simp)
  rw [h1, h2] at heq
  have hre := congrArg RealPhasePlane.re heq
  norm_num at hre

end DeterminantPhaseAndHadamard

/-! ## 4. Galilean-Covariant FMD Gaussian Kinematics (`a_eff` & Centered Chirp) -/

section GalileanFMDKinematics

open InfoGeometry.Physics.NuclearFMDGaussianCoordinates

/-- Effective Gaussian Fisher width `a_eff = (a_R² + a_I²) / a_R` of a complex FMD packet. -/
def fmdEffWidth (a : ℂ) : ℝ := (a.re ^ 2 + a.im ^ 2) / a.re

theorem fmdEffWidth_pos {a : ℂ} (ha : 0 < a.re) : 0 < fmdEffWidth a :=
  div_pos (by positivity) ha

/-- Complex Gaussian exponent `- ∑ i, (r_i - b_i)² / (2 a)` evaluated at `b = r_k + i a k_k`. -/
def fmdComplexExponent (a : ℂ) (r r_k k_k : Fin 3 → ℝ) : ℂ :=
  -(∑ i : Fin 3, ((r i : ℂ) - complexCentre a r_k k_k i) ^ 2) / (2 * a)

/-- Exact real part of the FMD complex exponent up to the `k_k`-dependent normalization offset
`(a_R / 2) ‖k_k‖²`: the quadratic spatial envelope is `- ‖r - r_k‖² / (2 a_eff)`. -/
theorem fmdComplexExponent_re (a : ℂ) (ha : 0 < a.re) (r r_k k_k : Fin 3 → ℝ) :
    (fmdComplexExponent a r r_k k_k).re =
      -(∑ i : Fin 3, (r i - r_k i) ^ 2) / (2 * fmdEffWidth a) +
        (a.re / 2) * (∑ i : Fin 3, k_k i ^ 2) := by
  have hnorm_pos : 0 < a.re ^ 2 + a.im ^ 2 := by positivity
  have hnorm_ne : a.re ^ 2 + a.im ^ 2 ≠ 0 := hnorm_pos.ne'
  have hare_ne : a.re ≠ 0 := ha.ne'
  have hterm : ∀ i : Fin 3,
      ((((r i : ℂ) - complexCentre a r_k k_k i) ^ 2) / (2 * a)).re =
        (r i - r_k i) ^ 2 / (2 * fmdEffWidth a) - (a.re / 2) * k_k i ^ 2 := by
    intro i
    simp [Complex.div_re, complexCentre, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
      sq, fmdEffWidth]
    field_simp [hnorm_ne, hare_ne]
    ring
  simp only [fmdComplexExponent, neg_div, Complex.neg_re, Finset.sum_div,
    Complex.re_sum, hterm, Finset.sum_sub_distrib]
  simp [Finset.mul_sum]
  ring

/-- Exact imaginary part (quantum phase `S / ℏ`) of the FMD complex exponent:
centered chirp `(a_I / (2 |a|²)) ‖r - r_k‖²` plus Galilean boost `k_k · (r - r_k)`
(plus the `(a_I / 2) ‖k_k‖²` offset). -/
theorem fmdComplexExponent_im (a : ℂ) (ha : 0 < a.re) (r r_k k_k : Fin 3 → ℝ) :
    (fmdComplexExponent a r r_k k_k).im =
      (∑ i : Fin 3, k_k i * (r i - r_k i)) +
        (a.im / (2 * (a.re ^ 2 + a.im ^ 2))) * (∑ i : Fin 3, (r i - r_k i) ^ 2) +
        (a.im / 2) * (∑ i : Fin 3, k_k i ^ 2) := by
  have hnorm_pos : 0 < a.re ^ 2 + a.im ^ 2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos ha) (sq_nonneg a.im)
  have hnorm_ne : a.re ^ 2 + a.im ^ 2 ≠ 0 := hnorm_pos.ne'
  have hterm : ∀ i : Fin 3,
      (-((((r i : ℂ) - complexCentre a r_k k_k i) ^ 2) / (2 * a))).im =
        k_k i * (r i - r_k i) +
          (a.im / (2 * (a.re ^ 2 + a.im ^ 2))) * (r i - r_k i) ^ 2 +
          (a.im / 2) * k_k i ^ 2 := by
    intro i
    simp [Complex.neg_im, Complex.div_im, complexCentre, Complex.normSq_apply, Complex.mul_re,
      Complex.mul_im, sq]
    field_simp [hnorm_ne]
    ring
  calc
    (fmdComplexExponent a r r_k k_k).im
        = -(∑ i : Fin 3, (((r i : ℂ) - complexCentre a r_k k_k i) ^ 2 / (2 * a))).im := by
            simp [fmdComplexExponent, neg_div, Finset.sum_div]
    _ = ∑ i : Fin 3, (-((((r i : ℂ) - complexCentre a r_k k_k i) ^ 2) / (2 * a))).im := by
            simp [Complex.im_sum]
    _ = _ := by
            simp only [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Galilean-covariant Madelung velocity of an FMD Gaussian wavepacket. -/
def fmdGaussianVelocity (ℏ m : ℝ) (a : ℂ) (r r_k k_k : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  (ℏ / m) * (k_k i + (a.im / (a.re ^ 2 + a.im ^ 2)) * (r i - r_k i))

/-- Exact Galilean translation equivariance: translating both `r` and `r_k` by `δ` leaves
the velocity field unchanged. -/
theorem fmdGaussianVelocity_galilean_translation (ℏ m : ℝ) (a : ℂ) (r r_k k_k δ : Fin 3 → ℝ)
    (i : Fin 3) :
    fmdGaussianVelocity ℏ m a (r + δ) (r_k + δ) k_k i =
      fmdGaussianVelocity ℏ m a r r_k k_k i := by
  simp [fmdGaussianVelocity]

/-- Breathing divergence of the FMD velocity field via `HasDerivAt`:
`∇·v_k = 3 ℏ a_I / (m (a_R² + a_I²))`, showing `a_I` generates radial expansion/contraction. -/
theorem fmdGaussianVelocity_divergence (ℏ m : ℝ) (a : ℂ) (r r_k k_k : Fin 3 → ℝ) :
    let dv : Fin 3 → ℝ := fun _ => (ℏ / m) * (a.im / (a.re ^ 2 + a.im ^ 2))
    (∀ i : Fin 3,
      HasDerivAt (fun t : ℝ =>
        fmdGaussianVelocity ℏ m a (Function.update r i t) r_k k_k i) (dv i) (r i)) ∧
      (∑ i : Fin 3, dv i) = (3 * ℏ * a.im) / (m * (a.re ^ 2 + a.im ^ 2)) := by
  intro dv
  refine ⟨fun i => ?_, ?_⟩
  · have hlin :
        HasDerivAt (fun t : ℝ =>
          (ℏ / m) * (k_k i + (a.im / (a.re ^ 2 + a.im ^ 2)) * (t - r_k i)))
          (dv i) (r i) := by
      have h1 := (hasDerivAt_id (r i)).sub_const (r_k i)
      have h2 := h1.const_mul (a.im / (a.re ^ 2 + a.im ^ 2))
      have h3 := h2.const_add (k_k i)
      have h4 := h3.const_mul (ℏ / m)
      simpa [dv] using h4
    simpa [fmdGaussianVelocity] using hlin
  · dsimp [dv]
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, div_eq_mul_inv, mul_inv]
    ring

/-- Pointwise squared log-density gradient `‖∇ log ρ‖² = (4 / a_eff²) ‖r - r_k‖²`
of the FMD Gaussian density `log ρ = const - ‖r - r_k‖² / a_eff`. -/
def fmdGaussianLogGradNormSq (a : ℂ) (r r_k : Fin 3 → ℝ) : ℝ :=
  (4 / (fmdEffWidth a) ^ 2) * ∑ i : Fin 3, (r i - r_k i) ^ 2

/-- For any normalized linear expectation functional satisfying the Gaussian second-moment
law `𝔼[(r_i - r_k,i)²] = a_eff / 2`, the 3D Fisher information equals
`I[ρ_k] = 6 / a_eff = 6 a_R / (a_R² + a_I²)`. -/
theorem fmdGaussian_3d_fisher_info (a : ℂ) (ha : 0 < a.re) (r_k : Fin 3 → ℝ)
    (expect : ((Fin 3 → ℝ) → ℝ) →ₗ[ℝ] ℝ)
    (hvar : ∀ i : Fin 3, expect (fun r => (r i - r_k i) ^ 2) = fmdEffWidth a / 2) :
    expect (fun r => fmdGaussianLogGradNormSq a r r_k) = 6 / fmdEffWidth a ∧
      6 / fmdEffWidth a = (6 * a.re) / (a.re ^ 2 + a.im ^ 2) := by
  have heff_ne : fmdEffWidth a ≠ 0 := (fmdEffWidth_pos ha).ne'
  have heq :
      (fun r : Fin 3 → ℝ => fmdGaussianLogGradNormSq a r r_k) =
        (4 / (fmdEffWidth a) ^ 2) • ∑ _i : Fin 3, (fun r : Fin 3 → ℝ => (r _i - r_k _i) ^ 2) := by
    ext r
    simp [fmdGaussianLogGradNormSq, Finset.sum_apply]
  have hI : expect (fun r => fmdGaussianLogGradNormSq a r r_k) = 6 / fmdEffWidth a := by
    rw [heq, map_smul, map_sum]
    simp only [hvar, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, smul_eq_mul]
    field_simp [heff_ne]
    ring
  refine ⟨hI, ?_⟩
  dsimp [fmdEffWidth]
  field_simp [ha.ne']

end GalileanFMDKinematics

/-! ## 5. Pauli--Bures Spin-Stiffness Extension of `BohmMadelungFisher` & Mermin--Ho Vorticity -/

section PauliBuresVorticity

open InfoGeometry.Canonical.BohmMadelungFisher

variable {E : Type*} [NormedAddCommGroup E]

/-- Pointwise Pauli--Bures Fisher density extending `BohmMadelungFisher.FisherDensity` by the
non-negative spin-direction stiffness `ρ ∑_{a=1}^3 ‖∇ s_a‖²`. Thus the same `1/8` scale
multiplies the scalar Fisher and spin-gradient contributions. -/
def pauliFisherDensity (dρ : E → E) (ds : E → Fin 3 → E) (ρ : E → ℝ) (x : E) : ℝ :=
  FisherDensity dρ ρ x + ρ x * ∑ a : Fin 3, ‖ds x a‖ ^ 2

/-- Extending `BohmMadelungFisher.bohm_expectation_eq_one_eighth_fisher`: under the scalar
IBP identity, the `1/8`-scaled Pauli--Bures functional decomposes cleanly into Bohm
quantum potential expectation plus spin-direction stiffness. -/
theorem pauli_bures_energy_eq_bohm_plus_spin_stiffness [InnerProductSpace ℝ E]
    (ρ f : E → ℝ) (df dρ : E → E) (d2f : E → ℝ) (ds : E → Fin 3 → E)
    (h_pos : ∀ x, 0 < f x)
    (h_rho : ∀ x, ρ x = f x ^ 2)
    (h_dρ : ∀ x, dρ x = (2 * f x) • df x)
    (integral : (E → ℝ) →ₗ[ℝ] ℝ)
    (ibp : integral (fun x => f x * d2f x) = - integral (fun x => ‖df x‖ ^ 2)) :
    (1 / 8) * integral (fun x => pauliFisherDensity dρ ds ρ x) =
      integral (fun x => expectationDensity ρ d2f f x) +
        (1 / 8) * integral (fun x => ρ x * ∑ a : Fin 3, ‖ds x a‖ ^ 2) := by
  have hfun :
      (fun x => pauliFisherDensity dρ ds ρ x) =
        (fun x => FisherDensity dρ ρ x) +
          (fun x => ρ x * ∑ a : Fin 3, ‖ds x a‖ ^ 2) := by
    ext x
    simp [pauliFisherDensity]
  rw [hfun, map_add, mul_add, bohm_expectation_eq_one_eighth_fisher ρ f df dρ d2f
    h_pos h_rho h_dρ integral ibp]

/-- The Pauli--Bures Fisher density dominates the spinless Madelung--Bohm Fisher density
pointwise (`pauliFisherDensity ≥ FisherDensity`). -/
theorem pauli_bures_ge_scalar_bohm (dρ : E → E) (ds : E → Fin 3 → E) (ρ : E → ℝ) (x : E)
    (hρ : 0 ≤ ρ x) :
    FisherDensity dρ ρ x ≤ pauliFisherDensity dρ ds ρ x := by
  dsimp [pauliFisherDensity]
  have hstiff : 0 ≤ ρ x * ∑ a : Fin 3, ‖ds x a‖ ^ 2 := by
    refine mul_nonneg hρ ?_
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

/-- At positive density, the Pauli--Bures Fisher density equals its scalar
Madelung--Bohm part exactly when the spin direction has zero derivative in
every coordinate. This identifies the equality case of the spin-stiffness
bound, rather than only asserting nonnegativity. -/
theorem pauli_bures_eq_scalar_iff_spin_derivatives_eq_zero
    (dρ : E → E) (ds : E → Fin 3 → E) (ρ : E → ℝ) (x : E)
    (hρ : 0 < ρ x) :
    pauliFisherDensity dρ ds ρ x = FisherDensity dρ ρ x ↔
      ∀ a : Fin 3, ds x a = 0 := by
  rw [pauliFisherDensity]
  constructor
  · intro h a
    have hsum : ∑ a : Fin 3, ‖ds x a‖ ^ 2 = 0 := by
      have hmul : ρ x * (∑ a : Fin 3, ‖ds x a‖ ^ 2) = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left (ne_of_gt hρ)
    have hterm : ‖ds x a‖ ^ 2 = 0 := by
      apply (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => sq_nonneg (‖ds x b‖)) ).mp hsum a
      simp
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hterm)
  · intro h
    simp [h]

/-- Euclidean inner product on `ℝ³` (`Fin 3 → ℝ`). -/
def dot3 (u v : Fin 3 → ℝ) : ℝ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

/-- Euclidean cross product on `ℝ³` (`Fin 3 → ℝ`). -/
def cross3 (u v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

/-- Spherical unit spin direction vector `s(θ, φ) = (sin θ cos φ, sin θ sin φ, cos θ)`. -/
def unitSpin (θ φ : ℝ) : Fin 3 → ℝ :=
  ![Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ]

/-- The spherical spin polarization vector has unit norm `‖s‖² = 1`. -/
theorem unitSpin_norm_sq (θ φ : ℝ) :
    dot3 (unitSpin θ φ) (unitSpin θ φ) = 1 := by
  dsimp [dot3, unitSpin]
  calc
    Real.sin θ * Real.cos φ * (Real.sin θ * Real.cos φ) +
        Real.sin θ * Real.sin φ * (Real.sin θ * Real.sin φ) +
        Real.cos θ * Real.cos θ
        = Real.sin θ ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) + Real.cos θ ^ 2 := by ring
    _ = Real.sin θ ^ 2 * 1 + Real.cos θ ^ 2 := by rw [Real.cos_sq_add_sin_sq]
    _ = 1 := by rw [mul_one, Real.sin_sq_add_cos_sq]

/-- Normalized two-component Pauli spinor in spherical coordinates. -/
def sphericalPauliSpinor (θ φ : ℝ) : Fin 2 → ℂ :=
  ![⟨Real.cos (θ / 2), 0⟩,
    ⟨Real.sin (θ / 2) * Real.cos φ, Real.sin (θ / 2) * Real.sin φ⟩]

/-- Bloch direction read from a normalized two-component spinor, with the
`σ_y` sign fixed by the convention `s_y = 2 Im(conj ψ₀ ψ₁)`. -/
def pauliBlochDirection (ψ : Fin 2 → ℂ) : Fin 3 → ℝ :=
  ![2 * (star (ψ 0) * ψ 1).re,
    2 * (star (ψ 0) * ψ 1).im,
    Complex.normSq (ψ 0) - Complex.normSq (ψ 1)]

/-- The spherical Pauli spinor has unit norm. -/
theorem sphericalPauliSpinor_norm_sq (θ φ : ℝ) :
    Complex.normSq (sphericalPauliSpinor θ φ 0) +
      Complex.normSq (sphericalPauliSpinor θ φ 1) = 1 := by
  simp [sphericalPauliSpinor, Complex.normSq_apply]
  nlinarith [Real.sin_sq_add_cos_sq (θ / 2), Real.sin_sq_add_cos_sq φ]

/-- The normalized spinor's three Pauli expectations recover the unit spin
direction. This fixes the spinor-to-Bloch convention used by the vorticity
calculation below. -/
theorem sphericalPauliSpinor_bloch_eq_unitSpin (θ φ : ℝ) :
    pauliBlochDirection (sphericalPauliSpinor θ φ) = unitSpin θ φ := by
  have hθ : 2 * (θ / 2) = θ := by ring
  funext i
  fin_cases i
  · simp [pauliBlochDirection, sphericalPauliSpinor, unitSpin,
      Complex.conj_re, Complex.conj_im, Complex.mul_re, Complex.mul_im]
    rw [← hθ, Real.sin_two_mul]
    ring
  · simp [pauliBlochDirection, sphericalPauliSpinor, unitSpin,
      Complex.conj_re, Complex.conj_im, Complex.mul_re, Complex.mul_im]
    rw [← hθ, Real.sin_two_mul]
    ring
  · simp [pauliBlochDirection, sphericalPauliSpinor, unitSpin,
      Complex.normSq_apply]
    rw [← hθ, Real.cos_two_mul]
    have hφ := Real.cos_sq_add_sin_sq φ
    have hφmul : Real.sin (θ / 2) ^ 2 *
        (Real.cos φ ^ 2 + Real.sin φ ^ 2) = Real.sin (θ / 2) ^ 2 := by
      rw [hφ, mul_one]
    ring_nf
    ring_nf at hφmul
    nlinarith [Real.sin_sq_add_cos_sq (θ * (1 / 2)), hφmul]

/-- Spherical Hestenes quaternion rotor, as a polar-axis rotation followed by
an azimuthal rotation about the spin axis. -/
def sphericalQuaternionRotor (θ φ : ℝ) : Quaternion ℝ :=
  ((Real.cos (φ / 2) : ℝ) • (1 : Quaternion ℝ) +
      (Real.sin (φ / 2) : ℝ) • qK) *
    ((Real.cos (θ / 2) : ℝ) • (1 : Quaternion ℝ) +
      (Real.sin (θ / 2) : ℝ) • qJ)

/-- The adjoint action of the spherical quaternion rotor on the Pauli phase
axis is exactly the existing unit-spin field. This proves the rotor-to-Bloch
direction identity, not a full rotor-gradient energy equivalence. -/
theorem sphericalQuaternionRotor_spinVector (θ φ : ℝ) :
    sphericalQuaternionRotor θ φ * qK * star (sphericalQuaternionRotor θ φ) =
      (unitSpin θ φ 0) • qI + (unitSpin θ φ 1) • qJ +
        (unitSpin θ φ 2) • qK := by
  have hθ : 2 * (θ / 2) = θ := by ring
  have hφ : 2 * (φ / 2) = φ := by ring
  have hθsin : Real.sin θ =
      2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    simpa [hθ] using Real.sin_two_mul (θ / 2)
  have hθcos : Real.cos θ =
      Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
    simpa [hθ] using Real.cos_two_mul' (θ / 2)
  have hφsin : Real.sin φ =
      2 * Real.sin (φ / 2) * Real.cos (φ / 2) := by
    simpa [hφ] using Real.sin_two_mul (φ / 2)
  have hφcos : Real.cos φ =
      Real.cos (φ / 2) ^ 2 - Real.sin (φ / 2) ^ 2 := by
    simpa [hφ] using Real.cos_two_mul' (φ / 2)
  have hφhalf :
      Real.sin (φ * (1 / 2 : ℝ)) ^ 2 + Real.cos (φ * (1 / 2 : ℝ)) ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq (φ * (1 / 2 : ℝ))
  ext <;>
    simp [sphericalQuaternionRotor, qI, qJ, qK, unitSpin,
      hθsin, hθcos, hφsin, hφcos]
  all_goals try ring
  all_goals
    linear_combination
      (Real.cos (θ * (1 / 2 : ℝ)) ^ 2 -
        Real.sin (θ * (1 / 2 : ℝ)) ^ 2) * hφhalf

/-- Directional derivative of the normalized spherical Pauli spinor. The second
component uses the phase `cos φ + i sin φ`; the resulting vector is tangent to
the unit sphere of spinors, up to its physically irrelevant phase direction. -/
def sphericalPauliSpinorTangent (θ φ θ' φ' : ℝ) : Fin 2 → ℂ :=
  ![⟨-(θ' / 2) * Real.sin (θ / 2), 0⟩,
    ⟨(θ' / 2) * Real.cos (θ / 2) * Real.cos φ -
        φ' * Real.sin (θ / 2) * Real.sin φ,
      (θ' / 2) * Real.cos (θ / 2) * Real.sin φ +
        φ' * Real.sin (θ / 2) * Real.cos φ⟩]

/-- The horizontal Fubini--Study quadratic form on a normalized spinor and a
directional tangent: remove the component parallel to the state before taking
the squared Hilbert norm. -/
def pauliSpinorProjectiveMetric (ψ ψ' : Fin 2 → ℂ) : ℝ :=
  (∑ i : Fin 2, Complex.normSq (ψ' i)) -
    Complex.normSq (∑ i : Fin 2, star (ψ i) * ψ' i)

/-- Directional partial derivative of `unitSpin θ φ` given partial derivatives `θ', φ'`. -/
def dUnitSpin (θ φ θ' φ' : ℝ) : Fin 3 → ℝ :=
  ![θ' * Real.cos θ * Real.cos φ - φ' * Real.sin θ * Real.sin φ,
    θ' * Real.cos θ * Real.sin φ + φ' * Real.sin θ * Real.cos φ,
    -θ' * Real.sin θ]

/-- The spherical-coordinate tangent vector `dUnitSpin` has the round-sphere
metric: its squared Euclidean norm is `θ'² + sin²(θ) φ'²`. This is the local
spin-gradient contribution used by `pauliFisherDensity`. -/
theorem dUnitSpin_norm_sq (θ φ θ' φ' : ℝ) :
    dot3 (dUnitSpin θ φ θ' φ') (dUnitSpin θ φ θ' φ') =
      θ' ^ 2 + (Real.sin θ) ^ 2 * φ' ^ 2 := by
  dsimp [dot3, dUnitSpin]
  have hexpand :
      (θ' * Real.cos θ * Real.cos φ - φ' * Real.sin θ * Real.sin φ) *
          (θ' * Real.cos θ * Real.cos φ - φ' * Real.sin θ * Real.sin φ) +
        (θ' * Real.cos θ * Real.sin φ + φ' * Real.sin θ * Real.cos φ) *
          (θ' * Real.cos θ * Real.sin φ + φ' * Real.sin θ * Real.cos φ) +
        (-θ' * Real.sin θ) * (-θ' * Real.sin θ) =
        θ' ^ 2 * (Real.cos θ ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) +
          Real.sin θ ^ 2) +
          φ' ^ 2 * Real.sin θ ^ 2 * (Real.sin φ ^ 2 + Real.cos φ ^ 2) := by ring
  rw [hexpand]
  simp only [Real.cos_sq_add_sin_sq, Real.sin_sq_add_cos_sq, mul_one]
  ring

/-- For the normalized spherical Pauli spinor, the projective Hilbert metric is
one quarter of the round metric on its Bloch sphere. This is the concrete
spinor-level identity needed to derive the spin-stiffness term from the
projective quantum metric rather than defining that term independently. -/
theorem sphericalPauliSpinor_projectiveMetric_eq_blochMetric
    (θ φ θ' φ' : ℝ) :
    pauliSpinorProjectiveMetric (sphericalPauliSpinor θ φ)
        (sphericalPauliSpinorTangent θ φ θ' φ') =
      (1 / 4 : ℝ) * dot3 (dUnitSpin θ φ θ' φ') (dUnitSpin θ φ θ' φ') := by
  rw [dUnitSpin_norm_sq]
  simp [pauliSpinorProjectiveMetric, sphericalPauliSpinor,
    sphericalPauliSpinorTangent, Complex.normSq_apply, Complex.conj_re,
    Complex.conj_im, Complex.mul_re, Complex.mul_im]
  have hφ := Real.cos_sq_add_sin_sq φ
  have hhalf := Real.sin_sq_add_cos_sq (θ / 2)
  have hφ4 : Real.cos φ ^ 4 + 2 * Real.cos φ ^ 2 * Real.sin φ ^ 2 +
      Real.sin φ ^ 4 = 1 := by
    calc
      Real.cos φ ^ 4 + 2 * Real.cos φ ^ 2 * Real.sin φ ^ 2 +
          Real.sin φ ^ 4 = (Real.cos φ ^ 2 + Real.sin φ ^ 2) ^ 2 := by ring
      _ = 1 := by rw [hφ]; norm_num
  have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    simpa [show (2 : ℝ) * (θ / 2) = θ by ring] using Real.sin_two_mul (θ / 2)
  rw [hsin]
  linear_combination
    (θ' ^ 2 * (Real.sin (θ / 2) ^ 2 * Real.cos (θ / 2) ^ 2 / 2 +
      Real.cos (θ / 2) ^ 2 / 4)) * hφ +
    (-(θ' ^ 2 * Real.sin (θ / 2) ^ 2 * Real.cos (θ / 2) ^ 2 / 4) -
      φ' ^ 2 * Real.sin (θ / 2) ^ 4) * hφ4 +
    (θ' ^ 2 / 4) * hhalf +
    (φ' ^ 2 * Real.sin (θ / 2) ^ 2) * hφ -
    (φ' ^ 2 * Real.sin (θ / 2) ^ 2) * hhalf

/-- Summing the Pauli projective metric over spatial directions recovers one
quarter of the full Bloch-vector gradient norm. Combined with
`unitSpin_spatial_gradient_norm_sq`, this identifies the spin-stiffness term
with the pullback of the pure-spinor projective metric. -/
theorem sphericalPauliSpinor_spatialMetric_eq_blochGradient
    (θ φ : ℝ) (dθ dφ : Fin 3 → ℝ) :
    (∑ j : Fin 3,
      dot3 (dUnitSpin θ φ (dθ j) (dφ j))
        (dUnitSpin θ φ (dθ j) (dφ j))) =
      4 * ∑ j : Fin 3,
        pauliSpinorProjectiveMetric (sphericalPauliSpinor θ φ)
          (sphericalPauliSpinorTangent θ φ (dθ j) (dφ j)) := by
  simp_rw [sphericalPauliSpinor_projectiveMetric_eq_blochMetric]
  simp_rw [Finset.mul_sum]
  ring

/-- Chain rule for a unit-spin field written in spherical coordinates: if the
polar and azimuthal angles have derivatives `θ'` and `φ'`, then each Cartesian
spin component has derivative given by `dUnitSpin`. -/
theorem unitSpin_coordinate_hasDerivAt
    (θ φ : ℝ → ℝ) (θ' φ' t : ℝ)
    (hθ : HasDerivAt θ θ' t) (hφ : HasDerivAt φ φ' t) :
    ∀ i : Fin 3,
      HasDerivAt (fun s : ℝ => unitSpin (θ s) (φ s) i)
        (dUnitSpin (θ t) (φ t) θ' φ' i) t := by
  intro i
  fin_cases i
  · convert hθ.sin.mul hφ.cos using 1
    · ext s
      rfl
    · dsimp [dUnitSpin]
      ring
  · convert hθ.sin.mul hφ.sin using 1
    · ext s
      rfl
    · dsimp [dUnitSpin]
      ring
  · convert hθ.cos using 1
    · rfl
    · dsimp [dUnitSpin]
      ring

/-- The spatial derivative of a spherical unit-spin field has the standard
round-sphere metric. This connects the local spin stiffness to angle-field
derivatives instead of treating `dUnitSpin` as an unrelated formal vector. -/
theorem unitSpin_coordinate_derivative_norm_sq
    (θ φ : ℝ → ℝ) (θ' φ' t : ℝ)
    (hθ : HasDerivAt θ θ' t) (hφ : HasDerivAt φ φ' t) :
    (∑ i : Fin 3,
      (deriv (fun s : ℝ => unitSpin (θ s) (φ s) i) t) ^ 2) =
      θ' ^ 2 + (Real.sin (θ t)) ^ 2 * φ' ^ 2 := by
  simp_rw [(unitSpin_coordinate_hasDerivAt θ φ θ' φ' t hθ hφ _).deriv]
  calc
    (∑ i : Fin 3, dUnitSpin (θ t) (φ t) θ' φ' i ^ 2) =
        dot3 (dUnitSpin (θ t) (φ t) θ' φ')
          (dUnitSpin (θ t) (φ t) θ' φ') := by
            simp [dot3, Fin.sum_univ_succ, pow_two] <;> ring
    _ = θ' ^ 2 + (Real.sin (θ t)) ^ 2 * φ' ^ 2 :=
      dUnitSpin_norm_sq (θ t) (φ t) θ' φ'

/-- In three spatial coordinates, the full Jacobian norm of a spherical
unit-spin field splits into polar-angle stiffness and the azimuthal stiffness
weighted by `sin² θ`. The hypotheses give the actual coordinate derivatives
of the angle fields at `x`. -/
theorem unitSpin_spatial_gradient_norm_sq
    (θ φ : (Fin 3 → ℝ) → ℝ) (x dθ dφ : Fin 3 → ℝ)
    (hθ : ∀ j : Fin 3,
      HasDerivAt (fun t : ℝ => θ (Function.update x j t)) (dθ j) (x j))
    (hφ : ∀ j : Fin 3,
      HasDerivAt (fun t : ℝ => φ (Function.update x j t)) (dφ j) (x j)) :
    (∑ j : Fin 3, ∑ i : Fin 3,
      (deriv (fun t : ℝ =>
        unitSpin (θ (Function.update x j t)) (φ (Function.update x j t)) i)
        (x j)) ^ 2) =
      (∑ j : Fin 3, (dθ j) ^ 2) +
        (Real.sin (θ x)) ^ 2 * ∑ j : Fin 3, (dφ j) ^ 2 := by
  have hpoint (j : Fin 3) :
      (∑ i : Fin 3,
        (deriv (fun t : ℝ =>
          unitSpin (θ (Function.update x j t))
            (φ (Function.update x j t)) i) (x j)) ^ 2) =
        (dθ j) ^ 2 + (Real.sin (θ x)) ^ 2 * (dφ j) ^ 2 := by
    simpa using unitSpin_coordinate_derivative_norm_sq
      (fun t : ℝ => θ (Function.update x j t))
      (fun t : ℝ => φ (Function.update x j t)) (dθ j) (dφ j) (x j)
      (hθ j) (hφ j)
  calc
    (∑ j : Fin 3, ∑ i : Fin 3,
      (deriv (fun t : ℝ =>
        unitSpin (θ (Function.update x j t)) (φ (Function.update x j t)) i)
        (x j)) ^ 2) =
        ∑ j : Fin 3, ((dθ j) ^ 2 + (Real.sin (θ x)) ^ 2 * (dφ j) ^ 2) := by
          apply Finset.sum_congr rfl
          intro j hj
          exact hpoint j
    _ = (∑ j : Fin 3, (dθ j) ^ 2) +
        (Real.sin (θ x)) ^ 2 * ∑ j : Fin 3, (dφ j) ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Pulling back the unit-sphere area form along two angular tangent vectors
gives the spherical-coordinate Jacobian `sin θ (θᵢ φⱼ - θⱼ φᵢ)`. -/
theorem unitSpin_areaForm_eq_jacobian (θ φ θi θj φi φj : ℝ) :
    dot3 (unitSpin θ φ) (cross3 (dUnitSpin θ φ θi φi) (dUnitSpin θ φ θj φj)) =
      Real.sin θ * (θi * φj - θj * φi) := by
  dsimp [dot3, cross3, unitSpin, dUnitSpin]
  have hsimp :
      Real.sin θ * Real.cos φ *
          ((θi * Real.cos θ * Real.sin φ + φi * Real.sin θ * Real.cos φ) * (-θj * Real.sin θ) -
            -θi * Real.sin θ * (θj * Real.cos θ * Real.sin φ + φj * Real.sin θ * Real.cos φ)) +
        Real.sin θ * Real.sin φ *
          ((-θi * Real.sin θ) * (θj * Real.cos θ * Real.cos φ - φj * Real.sin θ * Real.sin φ) -
            (θi * Real.cos θ * Real.cos φ - φi * Real.sin θ * Real.sin φ) * (-θj * Real.sin θ)) +
        Real.cos θ *
          ((θi * Real.cos θ * Real.cos φ - φi * Real.sin θ * Real.sin φ) *
              (θj * Real.cos θ * Real.sin φ + φj * Real.sin θ * Real.cos φ) -
            (θi * Real.cos θ * Real.sin φ + φi * Real.sin θ * Real.cos φ) *
              (θj * Real.cos θ * Real.cos φ - φj * Real.sin θ * Real.sin φ)) =
        Real.sin θ * (θi * φj - θj * φi) *
          ((Real.cos φ ^ 2 + Real.sin φ ^ 2) * (Real.sin θ ^ 2 + Real.cos θ ^ 2)) := by
    ring
  rw [hsimp, Real.cos_sq_add_sin_sq, Real.sin_sq_add_cos_sq]
  ring

/-- **Mermin--Ho Topological Spin Vorticity Identity**:
Given velocity components `v_i = (ℏ / (2 m)) (χ_i + cos θ · φ_i)` with commuting mixed
partials (`χ_ij = χ_ji`, `φ_ij = φ_ji`), the fluid vorticity `∂_i v_j - ∂_j v_i` equals the
exact Skyrmion topological charge density `-(ℏ / (2 m)) s · (∂_i s × ∂_j s)`. -/
theorem mermin_ho_curl_eq_skyrmion_density
    (ℏ m θ φ θi θj φi φj χij φij : ℝ) :
    let dv_ij : ℝ := (ℏ / (2 * m)) * (χij + (-Real.sin θ * θi) * φj + Real.cos θ * φij)
    let dv_ji : ℝ := (ℏ / (2 * m)) * (χij + (-Real.sin θ * θj) * φi + Real.cos θ * φij)
    dv_ij - dv_ji =
      -(ℏ / (2 * m)) *
        dot3 (unitSpin θ φ) (cross3 (dUnitSpin θ φ θi φi) (dUnitSpin θ φ θj φj)) := by
  intro dv_ij dv_ji
  have hsky := unitSpin_areaForm_eq_jacobian θ φ θi θj φi φj
  rw [hsky]
  ring

/-- The local spherical-coordinate Madelung velocity
`v_i = (ℏ / (2m)) (χ_i + cos(θ) φ_i)`, where `phaseGrad` and `azimuthGrad`
are the coordinate-gradient fields of the scalar phases. -/
def sphericalPhaseVelocity (ℏ m : ℝ) (θ : (Fin 3 → ℝ) → ℝ)
    (phaseGrad azimuthGrad : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (x : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  (ℏ / (2 * m)) * (phaseGrad x i + Real.cos (θ x) * azimuthGrad x i)

/-- Coordinate derivative of the actual spherical velocity field. This exposes
the product-rule term `-sin(θ) ∂ᵢθ φⱼ` and the mixed azimuthal derivative. -/
theorem sphericalPhaseVelocity_hasDerivAt
    (ℏ m : ℝ) (θ : (Fin 3 → ℝ) → ℝ)
    (phaseGrad azimuthGrad : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (x : Fin 3 → ℝ) (i j : Fin 3) (θi χij φji : ℝ)
    (hθ : HasDerivAt (fun t : ℝ => θ (Function.update x i t)) θi (x i))
    (hχ : HasDerivAt
      (fun t : ℝ => phaseGrad (Function.update x i t) j) χij (x i))
    (hφ : HasDerivAt
      (fun t : ℝ => azimuthGrad (Function.update x i t) j) φji (x i)) :
    HasDerivAt
      (fun t : ℝ => sphericalPhaseVelocity ℏ m θ phaseGrad azimuthGrad
        (Function.update x i t) j)
      ((ℏ / (2 * m)) *
        (χij + (-Real.sin (θ x) * θi) * azimuthGrad x j +
          Real.cos (θ x) * φji)) (x i) := by
  have hcos : HasDerivAt
      (fun t : ℝ => Real.cos (θ (Function.update x i t)))
      (-Real.sin (θ x) * θi) (x i) := by
    simpa [Function.update_self] using hθ.cos
  have hprod := hcos.mul hφ
  have hsum := hχ.add hprod
  have hscaled := hsum.const_mul (ℏ / (2 * m))
  simpa [sphericalPhaseVelocity, Function.update_self, add_assoc] using hscaled

/-- Coordinate-level Mermin--Ho identity for the spherical velocity field.
The hypotheses give the coordinate derivatives of the phase gradients and
the polar angle at the point. Equality of the two mixed phase derivatives
removes their curl contributions; the remaining vorticity is the pullback of
the unit-sphere area form. -/
theorem sphericalPhaseVelocity_curl_eq_skyrmion_density
    (ℏ m : ℝ) (θ φ : (Fin 3 → ℝ) → ℝ)
    (phaseGrad azimuthGrad : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (x : Fin 3 → ℝ) (i j : Fin 3)
    (θi θj φi φj χij φij : ℝ)
    (hθi : HasDerivAt (fun t : ℝ => θ (Function.update x i t)) θi (x i))
    (hθj : HasDerivAt (fun t : ℝ => θ (Function.update x j t)) θj (x j))
    (hχij : HasDerivAt
      (fun t : ℝ => phaseGrad (Function.update x i t) j) χij (x i))
    (hχji : HasDerivAt
      (fun t : ℝ => phaseGrad (Function.update x j t) i) χij (x j))
    (hφij : HasDerivAt
      (fun t : ℝ => azimuthGrad (Function.update x i t) j) φij (x i))
    (hφji : HasDerivAt
      (fun t : ℝ => azimuthGrad (Function.update x j t) i) φij (x j))
    (hφi : azimuthGrad x i = φi) (hφj : azimuthGrad x j = φj) :
    deriv (fun t : ℝ => sphericalPhaseVelocity ℏ m θ phaseGrad azimuthGrad
      (Function.update x i t) j) (x i) -
      deriv (fun t : ℝ => sphericalPhaseVelocity ℏ m θ phaseGrad azimuthGrad
        (Function.update x j t) i) (x j) =
      -(ℏ / (2 * m)) * dot3 (unitSpin (θ x) (φ x))
        (cross3 (dUnitSpin (θ x) (φ x) θi φi)
          (dUnitSpin (θ x) (φ x) θj φj)) := by
  have hVij := sphericalPhaseVelocity_hasDerivAt ℏ m θ phaseGrad azimuthGrad
    x i j θi χij φij hθi hχij hφij
  have hVji := sphericalPhaseVelocity_hasDerivAt ℏ m θ phaseGrad azimuthGrad
    x j i θj χij φij hθj hχji hφji
  rw [hVij.deriv, hVji.deriv, hφi, hφj]
  exact mermin_ho_curl_eq_skyrmion_density ℏ m (θ x) (φ x)
    θi θj φi φj χij φij

/-- Non-irrotational witness (`∇×v ≠ 0`) on the equatorial spin texture `θ = π/2`,
`θ_i = 1, φ_j = 1, θ_j = 0, φ_i = 0`. -/
theorem mermin_ho_vorticity_nonzero_witness {ℏ m : ℝ} (hℏ : ℏ ≠ 0) (hm : m ≠ 0) :
    -(ℏ / (2 * m)) *
        dot3 (unitSpin (Real.pi / 2) 0)
          (cross3 (dUnitSpin (Real.pi / 2) 0 1 0) (dUnitSpin (Real.pi / 2) 0 0 1)) ≠ 0 := by
  have hval :
      -(ℏ / (2 * m)) *
          dot3 (unitSpin (Real.pi / 2) 0)
            (cross3 (dUnitSpin (Real.pi / 2) 0 1 0) (dUnitSpin (Real.pi / 2) 0 0 1)) =
        -(ℏ / (2 * m)) := by
    simp [dot3, cross3, unitSpin, dUnitSpin, Real.sin_pi_div_two, Real.cos_pi_div_two]
  rw [hval]
  intro hzero
  have hdiv : ℏ / (2 * m) = 0 := neg_eq_zero.mp hzero
  rcases div_eq_zero_iff.mp hdiv with h1 | h2
  · exact hℏ h1
  · exact hm (by linarith)

end PauliBuresVorticity

/-! ## 6. Complex Rapidity for Souriau Metriplectic Twin Thermal Waves -/

section SouriauComplexRapidityTwinThermalWaves

/-- Complex Souriau rapidity combining a real dissipative/thermal exponent `η` with a
symplectic oscillatory phase `φ`: `z = η + i φ`. -/
def complexRapidity (η φ : ℝ) : ℂ :=
  (η : ℂ) + (φ : ℂ) * Complex.I

/-- Polar factorization of a complex-rapidity wave `exp(η + i φ)` into exponential thermal
growth/decay `exp η` times the symplectic unit phase `cos φ + i sin φ`. -/
theorem twinThermalWave_factorization (η φ : ℝ) :
    Complex.exp (complexRapidity η φ) =
      (Real.exp η : ℂ) * ((Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.I) := by
  rw [complexRapidity, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I,
    Complex.ofReal_cos, Complex.ofReal_sin]

/-- Squared modulus of `exp(η + i φ)` isolates pure thermal growth `exp(2 η)` and
exponential decay `exp(-2 η)` under `η ↦ -η`. -/
theorem twinThermalWave_normSq_growth_decay (η φ : ℝ) :
    Complex.normSq (Complex.exp (complexRapidity η φ)) = Real.exp (2 * η) ∧
      Complex.normSq (Complex.exp (complexRapidity (-η) φ)) = Real.exp (-2 * η) := by
  have hsingle : ∀ r θ : ℝ,
      Complex.normSq (Complex.exp (complexRapidity r θ)) = Real.exp (2 * r) := by
    intro r θ
    rw [twinThermalWave_factorization r θ, Complex.normSq_mul, Complex.normSq_ofReal]
    have hunit : Complex.normSq ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) = 1 := by
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        mul_zero, mul_one, sub_zero, add_zero, zero_add]
      calc Real.cos θ * Real.cos θ + Real.sin θ * Real.sin θ
          = Real.cos θ ^ 2 + Real.sin θ ^ 2 := by ring
      _ = 1 := Real.cos_sq_add_sin_sq θ
    rw [hunit, mul_one, ← Real.exp_add, two_mul]
  exact ⟨hsingle η φ, by simpa using hsingle (-η) φ⟩

/-- Conjugate-symplectic twin thermal waves `exp(η + i φ)` and `exp(-η - i φ)` cancel
strictly to `1`, preserving the combined twin-wave invariant under opposite growth/decay. -/
theorem twinThermalWave_symplectic_product_one (η φ ψ : ℝ) :
    Complex.exp (complexRapidity η φ) * Complex.exp (complexRapidity (-η) (-φ)) = 1 ∧
      Complex.normSq (Complex.exp (complexRapidity η φ)) *
        Complex.normSq (Complex.exp (complexRapidity (-η) ψ)) = 1 := by
  refine ⟨?_, ?_⟩
  · rw [← Complex.exp_add]
    have hzero : complexRapidity η φ + complexRapidity (-η) (-φ) = 0 := by
      simp [complexRapidity]
      ring
    rw [hzero, Complex.exp_zero]
  · rw [(twinThermalWave_normSq_growth_decay η φ).1,
      (twinThermalWave_normSq_growth_decay η ψ).2, ← Real.exp_add]
    simp

end SouriauComplexRapidityTwinThermalWaves

end InfoGeometry.Canonical.FMDMadelungHestenesCovariantBridge
