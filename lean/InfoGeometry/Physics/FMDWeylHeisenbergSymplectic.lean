/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# FMD Weyl–Heisenberg 3D Group, Symplectic Cocycle, and Orbital Symmetry Generators

This module formalizes the continuous orbital symmetry group of Fermionic Molecular Dynamics
(FMD) Gaussian wavepackets over phase space `(r, p) ∈ (Fin 3 → ℝ) × (Fin 3 → ℝ)` with central
phase `θ ∈ ℝ`:

1. **Standard 3D Symplectic Pairing (`symplecticOmega`)**:
   Skew-symmetry, vanishing diagonal, biadditivity, and sign-flip identities on `Fin 3 → ℝ`.
2. **Continuous 3D Weyl–Heisenberg Group (`WeylHeisenberg3D`)**:
   Group law `whMul` with cocycle `(1 / 2) * symplecticOmega`, exact associativity, left/right
   identities and inverses, centrality of pure phase elements, and the exact
   Baker–Campbell–Hausdorff group commutator
   `x * y * x⁻¹ * y⁻¹ = ⟨0, 0, ω(x, y)⟩`.
3. **FMD Orbital Symmetry Generators (`Gaussian.c` analogues)**:
   - Parity inversion `whParity` (`r ↦ -r, p ↦ -p`): involutive group automorphism.
   - Time reversal `whTimeRev` (`p ↦ -p, θ ↦ -θ`): involutive group automorphism negating `ω`.
   - Width squeezing / dilatation `whSqueeze lam` (`r ↦ exp(lam) r, p ↦ exp(-lam) p`):
     one-parameter subgroup preserving `symplecticOmega` identically and acting on the FMD
     complex center `fmdComplexCenter a r p = r + i a p` by `(r, p, a) ↦ (e^λ r, e^{-λ} p, e^{2λ} a)`.
-/

set_option autoImplicit false

namespace InfoGeometry.Physics.FMDWeylHeisenbergSymplectic

open scoped BigOperators

noncomputable section

/-- Standard canonical symplectic 2-form `ω((r₁, p₁), (r₂, p₂)) = ∑ᵢ (r₁ᵢ p₂ᵢ - p₁ᵢ r₂ᵢ)`
    on 3D phase space `Fin 3 → ℝ`. -/
def symplecticOmega (r₁ p₁ r₂ p₂ : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, (r₁ i * p₂ i - p₁ i * r₂ i)

@[simp]
theorem symplecticOmega_zero_left (r₂ p₂ : Fin 3 → ℝ) :
    symplecticOmega 0 0 r₂ p₂ = 0 := by
  simp [symplecticOmega]

@[simp]
theorem symplecticOmega_zero_right (r₁ p₁ : Fin 3 → ℝ) :
    symplecticOmega r₁ p₁ 0 0 = 0 := by
  simp [symplecticOmega]

theorem symplecticOmega_skew (r₁ p₁ r₂ p₂ : Fin 3 → ℝ) :
    symplecticOmega r₁ p₁ r₂ p₂ = -symplecticOmega r₂ p₂ r₁ p₁ := by
  unfold symplecticOmega
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

@[simp]
theorem symplecticOmega_self (r p : Fin 3 → ℝ) :
    symplecticOmega r p r p = 0 := by
  unfold symplecticOmega
  exact Finset.sum_eq_zero fun i _ => by ring

theorem symplecticOmega_add_left (r₁ p₁ r₂ p₂ r₃ p₃ : Fin 3 → ℝ) :
    symplecticOmega (r₁ + r₂) (p₁ + p₂) r₃ p₃ =
      symplecticOmega r₁ p₁ r₃ p₃ + symplecticOmega r₂ p₂ r₃ p₃ := by
  unfold symplecticOmega
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by
    simp only [Pi.add_apply]
    ring

theorem symplecticOmega_add_right (r₁ p₁ r₂ p₂ r₃ p₃ : Fin 3 → ℝ) :
    symplecticOmega r₁ p₁ (r₂ + r₃) (p₂ + p₃) =
      symplecticOmega r₁ p₁ r₂ p₂ + symplecticOmega r₁ p₁ r₃ p₃ := by
  unfold symplecticOmega
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by
    simp only [Pi.add_apply]
    ring

theorem symplecticOmega_neg_left (r₁ p₁ r₂ p₂ : Fin 3 → ℝ) :
    symplecticOmega (-r₁) (-p₁) r₂ p₂ = -symplecticOmega r₁ p₁ r₂ p₂ := by
  unfold symplecticOmega
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => by
    simp only [Pi.neg_apply]
    ring

theorem symplecticOmega_neg_right (r₁ p₁ r₂ p₂ : Fin 3 → ℝ) :
    symplecticOmega r₁ p₁ (-r₂) (-p₂) = -symplecticOmega r₁ p₁ r₂ p₂ := by
  unfold symplecticOmega
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => by
    simp only [Pi.neg_apply]
    ring

theorem symplecticOmega_neg_neg (r₁ p₁ r₂ p₂ : Fin 3 → ℝ) :
    symplecticOmega (-r₁) (-p₁) (-r₂) (-p₂) = symplecticOmega r₁ p₁ r₂ p₂ := by
  rw [symplecticOmega_neg_left, symplecticOmega_neg_right, neg_neg]

theorem symplecticOmega_add_neg_pair (r₁ p₁ r₂ p₂ : Fin 3 → ℝ) :
    symplecticOmega (r₁ + r₂) (p₁ + p₂) (-r₁ + -r₂) (-p₁ + -p₂) = 0 := by
  unfold symplecticOmega
  exact Finset.sum_eq_zero fun i _ => by
    simp only [Pi.add_apply, Pi.neg_apply]
    ring

/-- Continuous 3D Weyl–Heisenberg group element `⟨r, p, θ⟩` representing the displacement
    operator `exp(i (θ Z + p · Q - r · P))`. -/
@[ext]
structure WeylHeisenberg3D where
  r : Fin 3 → ℝ
  p : Fin 3 → ℝ
  θ : ℝ

/-- Identity element of `WeylHeisenberg3D`. -/
def whOne : WeylHeisenberg3D :=
  ⟨0, 0, 0⟩

/-- Weyl–Heisenberg group product with exact symplectic cocycle `(1 / 2) * ω`. -/
def whMul (x y : WeylHeisenberg3D) : WeylHeisenberg3D :=
  ⟨x.r + y.r, x.p + y.p, x.θ + y.θ + (1 / 2 : ℝ) * symplecticOmega x.r x.p y.r y.p⟩

/-- Group inverse in `WeylHeisenberg3D`. -/
def whInv (x : WeylHeisenberg3D) : WeylHeisenberg3D :=
  ⟨-x.r, -x.p, -x.θ⟩

/-- Pure central phase element `⟨0, 0, θ⟩`. -/
def whPhase (θ : ℝ) : WeylHeisenberg3D :=
  ⟨0, 0, θ⟩

/-- Group commutator `x * y * x⁻¹ * y⁻¹`. -/
def whComm (x y : WeylHeisenberg3D) : WeylHeisenberg3D :=
  whMul (whMul x y) (whMul (whInv x) (whInv y))

theorem whMul_assoc (x y z : WeylHeisenberg3D) :
    whMul (whMul x y) z = whMul x (whMul y z) := by
  refine WeylHeisenberg3D.ext ?_ ?_ ?_
  · exact add_assoc x.r y.r z.r
  · exact add_assoc x.p y.p z.p
  · dsimp [whMul]
    rw [symplecticOmega_add_left, symplecticOmega_add_right]
    ring

@[simp]
theorem whOne_mul (x : WeylHeisenberg3D) : whMul whOne x = x := by
  refine WeylHeisenberg3D.ext ?_ ?_ ?_
  · simp [whMul, whOne]
  · simp [whMul, whOne]
  · simp [whMul, whOne]

@[simp]
theorem whMul_one (x : WeylHeisenberg3D) : whMul x whOne = x := by
  refine WeylHeisenberg3D.ext ?_ ?_ ?_
  · simp [whMul, whOne]
  · simp [whMul, whOne]
  · simp [whMul, whOne]

@[simp]
theorem whInv_mul (x : WeylHeisenberg3D) : whMul (whInv x) x = whOne := by
  refine WeylHeisenberg3D.ext ?_ ?_ ?_
  · simp [whMul, whInv, whOne]
  · simp [whMul, whInv, whOne]
  · simp [whMul, whInv, whOne, symplecticOmega_neg_left]

@[simp]
theorem whMul_inv (x : WeylHeisenberg3D) : whMul x (whInv x) = whOne := by
  refine WeylHeisenberg3D.ext ?_ ?_ ?_
  · simp [whMul, whInv, whOne]
  · simp [whMul, whInv, whOne]
  · simp [whMul, whInv, whOne, symplecticOmega_neg_right]

theorem whPhase_central (θ : ℝ) (x : WeylHeisenberg3D) :
    whMul (whPhase θ) x = whMul x (whPhase θ) := by
  refine WeylHeisenberg3D.ext ?_ ?_ ?_
  · simp [whMul, whPhase]
  · simp [whMul, whPhase]
  · dsimp [whMul, whPhase]
    rw [symplecticOmega_zero_left, symplecticOmega_zero_right]
    ring

/-- **Exact Baker–Campbell–Hausdorff group commutator**:
    `x * y * x⁻¹ * y⁻¹ = ⟨0, 0, ω((x.r, x.p), (y.r, y.p))⟩`. -/
theorem whComm_eq (x y : WeylHeisenberg3D) :
    whComm x y = whPhase (symplecticOmega x.r x.p y.r y.p) := by
  refine WeylHeisenberg3D.ext ?_ ?_ ?_
  · dsimp [whComm, whMul, whInv, whPhase]
    abel
  · dsimp [whComm, whMul, whInv, whPhase]
    abel
  · dsimp [whComm, whMul, whInv, whPhase]
    rw [symplecticOmega_neg_neg, symplecticOmega_add_neg_pair]
    ring

/-- Spatial parity inversion `(r, p, θ) ↦ (-r, -p, θ)` (`invertGaussian`). -/
def whParity (x : WeylHeisenberg3D) : WeylHeisenberg3D :=
  ⟨-x.r, -x.p, x.θ⟩

@[simp]
theorem whParity_involutive (x : WeylHeisenberg3D) : whParity (whParity x) = x := by
  refine WeylHeisenberg3D.ext ?_ ?_ rfl <;> simp [whParity]

theorem symplecticOmega_parity (r₁ p₁ r₂ p₂ : Fin 3 → ℝ) :
    symplecticOmega (-r₁) (-p₁) (-r₂) (-p₂) = symplecticOmega r₁ p₁ r₂ p₂ :=
  symplecticOmega_neg_neg r₁ p₁ r₂ p₂

theorem whParity_mul (x y : WeylHeisenberg3D) :
    whParity (whMul x y) = whMul (whParity x) (whParity y) := by
  refine WeylHeisenberg3D.ext ?_ ?_ ?_
  · dsimp [whParity, whMul]
    exact neg_add x.r y.r
  · dsimp [whParity, whMul]
    exact neg_add x.p y.p
  · dsimp [whParity, whMul]
    rw [symplecticOmega_parity]

/-- Time-reversal automorphism `(r, p, θ) ↦ (r, -p, -θ)` (`timerevertGaussian`). -/
def whTimeRev (x : WeylHeisenberg3D) : WeylHeisenberg3D :=
  ⟨x.r, -x.p, -x.θ⟩

@[simp]
theorem whTimeRev_involutive (x : WeylHeisenberg3D) : whTimeRev (whTimeRev x) = x := by
  refine WeylHeisenberg3D.ext rfl ?_ ?_ <;> simp [whTimeRev]

theorem symplecticOmega_timeRev (r₁ p₁ r₂ p₂ : Fin 3 → ℝ) :
    symplecticOmega r₁ (-p₁) r₂ (-p₂) = -symplecticOmega r₁ p₁ r₂ p₂ := by
  unfold symplecticOmega
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => by
    simp only [Pi.neg_apply]
    ring

theorem whTimeRev_mul (x y : WeylHeisenberg3D) :
    whTimeRev (whMul x y) = whMul (whTimeRev x) (whTimeRev y) := by
  refine WeylHeisenberg3D.ext rfl ?_ ?_
  · dsimp [whTimeRev, whMul]
    exact neg_add x.p y.p
  · dsimp [whTimeRev, whMul]
    rw [symplecticOmega_timeRev]
    ring

/-- Dilatation / Gaussian-width squeezing automorphism `(r, p, θ) ↦ (e^λ r, e^{-λ} p, θ)`
    corresponding to `scaleGaussian`. -/
def whSqueeze (lam : ℝ) (x : WeylHeisenberg3D) : WeylHeisenberg3D :=
  ⟨fun i => Real.exp lam * x.r i, fun i => Real.exp (-lam) * x.p i, x.θ⟩

@[simp]
theorem whSqueeze_zero (x : WeylHeisenberg3D) : whSqueeze 0 x = x := by
  refine WeylHeisenberg3D.ext ?_ ?_ rfl <;> funext i <;> simp [whSqueeze]

theorem whSqueeze_add (lam₁ lam₂ : ℝ) (x : WeylHeisenberg3D) :
    whSqueeze lam₁ (whSqueeze lam₂ x) = whSqueeze (lam₁ + lam₂) x := by
  refine WeylHeisenberg3D.ext ?_ ?_ rfl
  · funext i
    dsimp [whSqueeze]
    rw [← mul_assoc, ← Real.exp_add]
  · funext i
    dsimp [whSqueeze]
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    ring

theorem symplecticOmega_squeeze (lam : ℝ) (r₁ p₁ r₂ p₂ : Fin 3 → ℝ) :
    symplecticOmega (fun i => Real.exp lam * r₁ i) (fun i => Real.exp (-lam) * p₁ i)
      (fun i => Real.exp lam * r₂ i) (fun i => Real.exp (-lam) * p₂ i) =
      symplecticOmega r₁ p₁ r₂ p₂ := by
  have hExp : Real.exp lam * Real.exp (-lam) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  unfold symplecticOmega
  refine Finset.sum_congr rfl fun i _ => ?_
  calc
    Real.exp lam * r₁ i * (Real.exp (-lam) * p₂ i) -
        Real.exp (-lam) * p₁ i * (Real.exp lam * r₂ i)
      = (Real.exp lam * Real.exp (-lam)) * (r₁ i * p₂ i - p₁ i * r₂ i) := by ring
    _ = r₁ i * p₂ i - p₁ i * r₂ i := by rw [hExp, one_mul]

theorem whSqueeze_mul (lam : ℝ) (x y : WeylHeisenberg3D) :
    whSqueeze lam (whMul x y) = whMul (whSqueeze lam x) (whSqueeze lam y) := by
  refine WeylHeisenberg3D.ext ?_ ?_ ?_
  · funext i
    dsimp [whSqueeze, whMul]
    exact mul_add (Real.exp lam) (x.r i) (y.r i)
  · funext i
    dsimp [whSqueeze, whMul]
    exact mul_add (Real.exp (-lam)) (x.p i) (y.p i)
  · dsimp [whSqueeze, whMul]
    rw [symplecticOmega_squeeze]

/-- FMD complexified Gaussian centroid `b = r + i a p`. -/
def fmdComplexCenter (a : ℂ) (r p : Fin 3 → ℝ) : Fin 3 → ℂ :=
  fun i => (r i : ℂ) + Complex.I * a * (p i : ℂ)

/-- Covariance of the FMD complex centroid under position translation (`moveGaussian`). -/
theorem fmdComplexCenter_translate (a : ℂ) (r δr p : Fin 3 → ℝ) :
    fmdComplexCenter a (r + δr) p = fun i => fmdComplexCenter a r p i + (δr i : ℂ) := by
  funext i
  dsimp [fmdComplexCenter]
  simp only [Complex.ofReal_add]
  ring

/-- Covariance of the FMD complex centroid under momentum boost (`boostGaussian`). -/
theorem fmdComplexCenter_boost (a : ℂ) (r p δp : Fin 3 → ℝ) :
    fmdComplexCenter a r (p + δp) =
      fun i => fmdComplexCenter a r p i + Complex.I * a * (δp i : ℂ) := by
  funext i
  dsimp [fmdComplexCenter]
  simp only [Complex.ofReal_add]
  ring

/-- Parity inversion of the FMD complex centroid (`invertGaussian`). -/
theorem fmdComplexCenter_parity (a : ℂ) (r p : Fin 3 → ℝ) :
    fmdComplexCenter a (-r) (-p) = fun i => -fmdComplexCenter a r p i := by
  funext i
  dsimp [fmdComplexCenter]
  simp only [Complex.ofReal_neg]
  ring

/-- Dilatation covariance (`scaleGaussian`): scaling width `a ↦ e^{2λ} a` together with
    symplectic squeezing `(r, p) ↦ (e^λ r, e^{-λ} p)` scales the complex centroid homogeneously
    by `e^λ`. -/
theorem fmdComplexCenter_squeeze (lam : ℝ) (a : ℂ) (r p : Fin 3 → ℝ) :
    fmdComplexCenter ((Real.exp (2 * lam) : ℂ) * a)
      (fun i => Real.exp lam * r i) (fun i => Real.exp (-lam) * p i) =
      fun i => (Real.exp lam : ℂ) * fmdComplexCenter a r p i := by
  have hExp : Real.exp (2 * lam) * Real.exp (-lam) = Real.exp lam := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hExpC : (Real.exp (2 * lam) : ℂ) * (Real.exp (-lam) : ℂ) = (Real.exp lam : ℂ) := by
    exact_mod_cast hExp
  funext i
  dsimp [fmdComplexCenter]
  rw [Complex.ofReal_mul, Complex.ofReal_mul]
  rw [show Complex.I * ((Real.exp (2 * lam) : ℂ) * a) * ((Real.exp (-lam) : ℂ) * (p i : ℂ)) =
      ((Real.exp (2 * lam) : ℂ) * (Real.exp (-lam) : ℂ)) * (Complex.I * a * (p i : ℂ)) by ring]
  rw [hExpC, mul_add]

end

end InfoGeometry.Physics.FMDWeylHeisenbergSymplectic
