/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.Drazin
import InfoGeometry.PureMath.DrazinExponentialIntertwining
import InfoGeometry.PureMath.BicomplexLoxodromicKreinBlock
import InfoGeometry.PureMath.DrazinCoreCartanBridge
import InfoGeometry.Nuclear.EmergentCollectiveGeometry
import InfoGeometry.Nuclear.ChiralDrazin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Picard–Vessiot Matrix-Exponential Homomorphisms for Krein–Langer Modes & Drazin Splitting

Formalizes in native Mathlib v4.36.0:
1. General Picard–Vessiot 1-parameter matrix-exponential group homomorphism
   `expHom : Multiplicative ℝ →* (Matrix (Fin n) (Fin n) ℝ)ˣ` together with the linear ODE
   derivative `HasDerivAt (fun t : ℝ => NormedSpace.exp (t • A)) (A * NormedSpace.exp (t • A)) t`.
2. All four Krein–Langer dynamical modes:
   - **Mode 1 (Parabolic unipotent `𝔾_a`)**: `parabolicNilp2`, `exp (t • N) = 1 + t • N`,
     additive group homomorphism, `det = 1`, and abstract Banach-algebra `N_rad ^ 2 = 0`.
   - **Mode 2 (Elliptic `U(1) ⊂ 𝔾_m`)**: `ellipticGen2`, `ellipticRot2`,
     `exp (θ • ellipticGen2) = cos θ • 1 + sin θ • ellipticGen2`, orthogonality & `det = 1`,
     group homomorphism, and `2π`-periodicity.
   - **Mode 3 (Hyperbolic `𝔾_m`)**: `hyperbolicGen2`,
     `exp (γ • hyperbolicGen2) = Matrix.diagonal ![Real.exp γ, Real.exp (-γ)]`,
     `cosh`/`sinh` formula, and `det = 1`.
   - **Mode 4 (Loxodromic `𝔾_m × U(1)` on `M₄(ℝ)`)**: `loxodromic_exp_factorization`,
     `loxodromic_exp_closed_form`, and Krein-form preservation `loxodromic_exp_preserves_krein`
     with respect to the indefinite split `(2, 2)` form `eta4`.
3. Drazin core–radical / Jordan–Chevalley splitting `A_dyn = A_core + N_rad` in complete normed
   algebras (`drazinCorePart`, `drazinRadPart`, `drazin_jordan_chevalley_split`,
   `drazin_index2_rad_sq_zero`, `drazin_picard_vessiot_exp_splitting`), instantiated on
   `DrazinCoreCartanBridge.mat4WitnessM`, `Nuclear.EmergentCollectiveGeometry.DrazinRadicalData`,
   and `Nuclear.ChiralDrazin.chiralRotMat6` / `ellipticCoreMat2`.
-/

set_option autoImplicit false

namespace InfoGeometry.PureMath.PicardVessiotKreinDrazin

open InfoGeometry.Canonical.Drazin
open InfoGeometry.PureMath.DrazinExponentialIntertwining
open InfoGeometry.PureMath.BicomplexLoxodromicKreinBlock
open InfoGeometry.PureMath.DrazinCoreCartanBridge
open InfoGeometry.Nuclear.EmergentCollectiveGeometry
open InfoGeometry.Nuclear.ChiralDrazin
open scoped Matrix

noncomputable section

section NonCommutativityWitnesses

/-- Explicit Trap T16 non-commutativity witness on `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem pv_mat2_real_noncomm :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A := by
  refine ⟨!![0, 1; 0, 0], !![0, 0; 1, 0], ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
  norm_num [Matrix.mul_apply, Fin.sum_univ_two] at h00

/-- Explicit Trap T16 non-commutativity witness on `Matrix (Fin 4) (Fin 4) ℝ`. -/
theorem pv_mat4_real_noncomm :
    ∃ A B : Matrix (Fin 4) (Fin 4) ℝ, A * B ≠ B * A :=
  BicomplexLoxodromicKreinBlock.mat4_real_noncomm

/-- Explicit Trap T16 non-commutativity witness on `Matrix (Fin 6) (Fin 6) ℝ`. -/
theorem pv_mat6_real_noncomm :
    ∃ A B : Matrix (Fin 6) (Fin 6) ℝ, A * B ≠ B * A := by
  let e01 : Matrix (Fin 6) (Fin 6) ℝ := Matrix.single 0 1 1
  let e10 : Matrix (Fin 6) (Fin 6) ℝ := Matrix.single 1 0 1
  refine ⟨e01, e10, ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℝ => M 0 0) h
  have hL : (e01 * e10) 0 0 = 1 := by simp [e01, e10, Matrix.mul_apply, Matrix.single]
  have hR : (e10 * e01) 0 0 = 0 := by simp [e01, e10, Matrix.mul_apply, Matrix.single]
  rw [hL, hR] at h00
  exact one_ne_zero h00

/-- Explicit Trap T16 non-commutativity witness on `Matrix (Fin n) (Fin n) ℝ` for `2 ≤ n`. -/
theorem pv_mat_n_real_noncomm {n : ℕ} (hn : 2 ≤ n) :
    ∃ A B : Matrix (Fin n) (Fin n) ℝ, A * B ≠ B * A :=
  DrazinCoreCartanBridge.matrix_n_real_noncommutative hn

end NonCommutativityWitnesses

section GeneralPicardVessiot

open scoped Matrix.Norms.Operator

/-- Invertible unit element `exp A` in `(Matrix (Fin n) (Fin n) ℝ)ˣ` with inverse `exp (-A)`. -/
def expUnit {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : (Matrix (Fin n) (Fin n) ℝ)ˣ where
  val := NormedSpace.exp A
  inv := NormedSpace.exp (-A)
  val_inv := by
    have hcomm : Commute A (-A) := (Commute.refl A).neg_right
    rw [← Matrix.exp_add_of_commute A (-A) hcomm, add_neg_cancel, NormedSpace.exp_zero]
  inv_val := by
    have hcomm : Commute (-A) A := (Commute.refl A).neg_left
    rw [← Matrix.exp_add_of_commute (-A) A hcomm, neg_add_cancel, NormedSpace.exp_zero]

/-- General Picard–Vessiot 1-parameter matrix-exponential group homomorphism
`Multiplicative ℝ →* (Matrix (Fin n) (Fin n) ℝ)ˣ`. -/
def expHom {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Multiplicative ℝ →* (Matrix (Fin n) (Fin n) ℝ)ˣ where
  toFun t := expUnit (Multiplicative.toAdd t • A)
  map_one' := by
    apply Units.ext
    dsimp [expUnit]
    rw [zero_smul, NormedSpace.exp_zero]
  map_mul' t s := by
    apply Units.ext
    dsimp [expUnit]
    have hcomm : Commute (Multiplicative.toAdd t • A) (Multiplicative.toAdd s • A) :=
      ((Commute.refl A).smul_left _).smul_right _
    change NormedSpace.exp ((Multiplicative.toAdd t + Multiplicative.toAdd s) • A) =
      NormedSpace.exp (Multiplicative.toAdd t • A) *
        NormedSpace.exp (Multiplicative.toAdd s • A)
    rw [add_smul, Matrix.exp_add_of_commute _ _ hcomm]

/-- Alias for `expHom` exposing the 1-parameter group homomorphism by descriptive name. -/
abbrev expOneParamGroupHom {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Multiplicative ℝ →* (Matrix (Fin n) (Fin n) ℝ)ˣ :=
  expHom A

/-- Value of `expHom A` at `Multiplicative.ofAdd t` is `NormedSpace.exp (t • A)`. -/
theorem exp_hom_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    ((expHom A (Multiplicative.ofAdd t) : (Matrix (Fin n) (Fin n) ℝ)ˣ) :
      Matrix (Fin n) (Fin n) ℝ) = NormedSpace.exp (t • A) := rfl

/-- Fundamental matrix-exponential ODE (left generator form):
`d/dt exp(t A) = A * exp(t A)`. -/
theorem picard_vessiot_exp_has_deriv_at {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    HasDerivAt (fun u : ℝ => NormedSpace.exp (u • A)) (A * NormedSpace.exp (t • A)) t :=
  hasDerivAt_exp_smul_const' A t

/-- Fundamental matrix-exponential ODE (right generator form):
`d/dt exp(t A) = exp(t A) * A`. -/
theorem picard_vessiot_exp_has_deriv_at_right {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    HasDerivAt (fun u : ℝ => NormedSpace.exp (u • A)) (NormedSpace.exp (t • A) * A) t :=
  hasDerivAt_exp_smul_const A t

end GeneralPicardVessiot

section ParabolicMode

open scoped Matrix.Norms.Operator

/-- Canonical `2 × 2` parabolic nilpotent generator `[[0, 1], [0, 0]]`. -/
def parabolicNilp2 : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 1; 0, 0]

/-- `parabolicNilp2` is square-zero. -/
theorem parabolic_nilp2_sq : parabolicNilp2 ^ 2 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [parabolicNilp2, pow_two, Matrix.mul_apply, Fin.sum_univ_two]

/-- Mode 1 (Parabolic unipotent `𝔾_a`): `exp(t • N) = 1 + t • N`. -/
theorem parabolic_unipotent_exp_eq (t : ℝ) :
    NormedSpace.exp (t • parabolicNilp2) = 1 + t • parabolicNilp2 :=
  exp_smul_of_sq_zero parabolicNilp2 t parabolic_nilp2_sq

/-- Mode 1 additive group homomorphism law `exp((t + s) • N) = exp(t • N) * exp(s • N)`. -/
theorem parabolic_unipotent_add_hom (t s : ℝ) :
    NormedSpace.exp ((t + s) • parabolicNilp2) =
      NormedSpace.exp (t • parabolicNilp2) * NormedSpace.exp (s • parabolicNilp2) := by
  have hcomm : Commute (t • parabolicNilp2) (s • parabolicNilp2) :=
    ((Commute.refl parabolicNilp2).smul_left t).smul_right s
  rw [add_smul, Matrix.exp_add_of_commute _ _ hcomm]

/-- Mode 1 unipotent determinant identity: `det(exp(t • N)) = 1`. -/
theorem parabolic_unipotent_det (t : ℝ) :
    Matrix.det (NormedSpace.exp (t • parabolicNilp2)) = 1 := by
  rw [parabolic_unipotent_exp_eq t]
  have hmat : (1 + t • parabolicNilp2 : Matrix (Fin 2) (Fin 2) ℝ) = !![1, t; 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [parabolicNilp2]
  rw [hmat, Matrix.det_fin_two]
  norm_num

private lemma exp_add_of_commute_real {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] {x y : A} (hxy : Commute x y) :
    NormedSpace.exp (x + y) = NormedSpace.exp x * NormedSpace.exp y :=
  NormedSpace.exp_add_of_commute_of_mem_ball hxy
    ((NormedSpace.expSeries_radius_eq_top ℝ A).symm ▸ edist_lt_top _ _)
    ((NormedSpace.expSeries_radius_eq_top ℝ A).symm ▸ edist_lt_top _ _)

/-- Abstract Banach-algebra Mode 1 (`𝔾_a` unipotent flow) for any square-zero radical `N_rad`:
linearizes `exp(t • N_rad) = 1 + t • N_rad` and realizes the additive group homomorphism. -/
theorem abstract_parabolic_unipotent_exp {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] (nRad : A) (hn : nRad ^ 2 = 0) (t s : ℝ) :
    NormedSpace.exp (t • nRad) = 1 + t • nRad ∧
      NormedSpace.exp ((t + s) • nRad) = NormedSpace.exp (t • nRad) * NormedSpace.exp (s • nRad) ∧
      NormedSpace.exp ((-t) • nRad) * NormedSpace.exp (t • nRad) = 1 := by
  have hts : Commute (t • nRad) (s • nRad) := ((Commute.refl nRad).smul_left t).smul_right s
  have hnt : Commute ((-t) • nRad) (t • nRad) := ((Commute.refl nRad).smul_left (-t)).smul_right t
  refine ⟨exp_smul_of_sq_zero nRad t hn, ?_, ?_⟩
  · rw [add_smul, exp_add_of_commute_real hts]
  · rw [← exp_add_of_commute_real hnt, ← add_smul, neg_add_cancel, zero_smul,
      NormedSpace.exp_zero]

end ParabolicMode

section EllipticMode

open scoped Matrix.Norms.Operator

/-- Canonical `2 × 2` elliptic rotation generator `[[0, -1], [1, 0]]`. -/
def ellipticGen2 : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, -1; 1, 0]

/-- `ellipticGen2 ^ 2 = -1`. -/
theorem elliptic_gen2_sq : ellipticGen2 ^ 2 = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [ellipticGen2, pow_two, Matrix.mul_apply, Fin.sum_univ_two]

/-- `2 × 2` planar rotation matrix `[[cos θ, -sin θ], [sin θ, cos θ]]`. -/
def ellipticRot2 (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ]

/-- Linear combination form `ellipticRot2 θ = cos θ • 1 + sin θ • ellipticGen2`. -/
theorem elliptic_rot2_eq_cos_sin (θ : ℝ) :
    ellipticRot2 θ = Real.cos θ • 1 + Real.sin θ • ellipticGen2 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ellipticRot2, ellipticGen2]

/-- Rotation addition identity `ellipticRot2 (θ₁ + θ₂) = ellipticRot2 θ₁ * ellipticRot2 θ₂`. -/
theorem elliptic_rot2_add (θ₁ θ₂ : ℝ) :
    ellipticRot2 (θ₁ + θ₂) = ellipticRot2 θ₁ * ellipticRot2 θ₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ellipticRot2, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;>
    ring

/-- Zero angle identity `ellipticRot2 0 = 1`. -/
theorem elliptic_rot2_zero : ellipticRot2 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ellipticRot2]

private def trigRot {A : Type*} [Ring A] [Algebra ℝ A] (J : A) (t : ℝ) : A :=
  Real.cos t • (1 : A) + Real.sin t • J

private lemma trig_rot_add {A : Type*} [Ring A] [Algebra ℝ A] (J : A) (hJ : J * J = -1)
    (t₁ t₂ : ℝ) : trigRot J (t₁ + t₂) = trigRot J t₁ * trigRot J t₂ := by
  have h11 : (Real.cos t₁ • (1 : A)) * (Real.cos t₂ • (1 : A)) =
      (Real.cos t₁ * Real.cos t₂) • (1 : A) := by
    rw [smul_mul_smul_comm, mul_one]
  have h12 : (Real.cos t₁ • (1 : A)) * (Real.sin t₂ • J) =
      (Real.cos t₁ * Real.sin t₂) • J := by
    rw [smul_mul_smul_comm, one_mul]
  have h21 : (Real.sin t₁ • J) * (Real.cos t₂ • (1 : A)) =
      (Real.sin t₁ * Real.cos t₂) • J := by
    rw [smul_mul_smul_comm, mul_one]
  have h22 : (Real.sin t₁ • J) * (Real.sin t₂ • J) =
      -(Real.sin t₁ * Real.sin t₂) • (1 : A) := by
    rw [smul_mul_smul_comm, hJ, smul_neg, neg_smul]
  dsimp [trigRot]
  rw [Real.cos_add, Real.sin_add, add_mul, mul_add, mul_add, h11, h12, h21, h22,
    sub_eq_add_neg, add_smul, add_smul, neg_smul]
  abel

private lemma trig_rot_has_deriv_at {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (J : A) (hJ : J * J = -1) (t : ℝ) :
    HasDerivAt (trigRot J) (trigRot J t * J) t := by
  have hcos : HasDerivAt Real.cos (-Real.sin t) t := Real.hasDerivAt_cos t
  have hsin : HasDerivAt Real.sin (Real.cos t) t := Real.hasDerivAt_sin t
  have hsum : HasDerivAt (trigRot J) ((-Real.sin t) • (1 : A) + Real.cos t • J) t :=
    (hcos.smul_const (1 : A)).add (hsin.smul_const J)
  have hder : (-Real.sin t) • (1 : A) + Real.cos t • J = trigRot J t * J := by
    dsimp [trigRot]
    rw [add_mul, smul_mul_assoc, one_mul, smul_mul_assoc, hJ, smul_neg, neg_smul, add_comm]
  rw [hder] at hsum
  exact hsum

private lemma exp_smul_of_sq_neg_one {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] (J : A) (hJ : J * J = -1) (θ : ℝ) :
    NormedSpace.exp (θ • J) = Real.cos θ • (1 : A) + Real.sin θ • J := by
  have hrot0 : trigRot J 0 = 1 := by simp [trigRot]
  let f : ℝ → A := fun t => trigRot J (-t)
  let g : ℝ → A := fun t => NormedSpace.exp (t • J)
  let F : ℝ → A := fun t => f t * g t
  have hF_deriv : ∀ t : ℝ, HasDerivAt F 0 t := by
    intro t
    have hcomp : HasDerivAt f ((-1 : ℝ) • (trigRot J (-t) * J)) t :=
      (trig_rot_has_deriv_at J hJ (-t)).scomp t (hasDerivAt_neg t)
    have hf : HasDerivAt f (-(trigRot J (-t) * J)) t := by
      simpa [neg_smul, one_smul] using hcomp
    have hg : HasDerivAt g (J * g t) t := hasDerivAt_exp_smul_const' J t
    have hmul := hf.mul hg
    have hzero : -(trigRot J (-t) * J) * g t + trigRot J (-t) * (J * g t) = 0 := by noncomm_ring
    rw [hzero] at hmul
    exact hmul
  have hF_diff : Differentiable ℝ F := fun t => (hF_deriv t).differentiableAt
  have hF_deriv_zero : ∀ t : ℝ, deriv F t = 0 := fun t => (hF_deriv t).deriv
  have hconst : F θ = F 0 := is_const_of_deriv_eq_zero hF_diff hF_deriv_zero θ 0
  have hF0 : F 0 = 1 := by
    simp [F, f, g, hrot0, zero_smul, NormedSpace.exp_zero]
  have hprod : trigRot J (-θ) * NormedSpace.exp (θ • J) = 1 := by
    simpa [F, f, g, hF0] using hconst
  calc NormedSpace.exp (θ • J)
      = 1 * NormedSpace.exp (θ • J) := (one_mul _).symm
    _ = (trigRot J θ * trigRot J (-θ)) * NormedSpace.exp (θ • J) := by
        rw [← trig_rot_add J hJ, add_neg_cancel, hrot0]
    _ = trigRot J θ * (trigRot J (-θ) * NormedSpace.exp (θ • J)) := by rw [mul_assoc]
    _ = trigRot J θ * 1 := by rw [hprod]
    _ = trigRot J θ := mul_one _
    _ = Real.cos θ • (1 : A) + Real.sin θ • J := rfl

/-- Mode 2 (Elliptic `U(1) ⊂ 𝔾_m`): `exp(θ • ellipticGen2) = cos θ • 1 + sin θ • ellipticGen2`. -/
theorem elliptic_exp_eq (θ : ℝ) :
    NormedSpace.exp (θ • ellipticGen2) = Real.cos θ • 1 + Real.sin θ • ellipticGen2 :=
  exp_smul_of_sq_neg_one ellipticGen2 (by simpa [pow_two] using elliptic_gen2_sq) θ

/-- `ellipticRot2 θ` is special orthogonal: `(ellipticRot2 θ)ᵀ * ellipticRot2 θ = 1` and
`det(ellipticRot2 θ) = 1`. -/
theorem elliptic_rot2_orthogonal_det (θ : ℝ) :
    (ellipticRot2 θ)ᵀ * ellipticRot2 θ = 1 ∧ Matrix.det (ellipticRot2 θ) = 1 := by
  have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ellipticRot2, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination hcs
    · ring
    · ring
    · linear_combination hcs
  · simp [ellipticRot2, Matrix.det_fin_two]
    linear_combination hcs

/-- Mode 2 group homomorphism law `exp((θ₁ + θ₂) • ellipticGen2) = exp(θ₁ • ellipticGen2) * exp(θ₂ • ellipticGen2)`. -/
theorem elliptic_exp_group_hom (θ₁ θ₂ : ℝ) :
    NormedSpace.exp ((θ₁ + θ₂) • ellipticGen2) =
      NormedSpace.exp (θ₁ • ellipticGen2) * NormedSpace.exp (θ₂ • ellipticGen2) := by
  have hcomm : Commute (θ₁ • ellipticGen2) (θ₂ • ellipticGen2) :=
    ((Commute.refl ellipticGen2).smul_left θ₁).smul_right θ₂
  rw [add_smul, Matrix.exp_add_of_commute _ _ hcomm]

/-- Mode 2 `2π`-periodicity of `ellipticRot2`. -/
theorem elliptic_rot2_periodic (θ : ℝ) :
    ellipticRot2 (θ + 2 * Real.pi) = ellipticRot2 θ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ellipticRot2, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Mode 2 `2π`-periodicity of `NormedSpace.exp (θ • ellipticGen2)`. -/
theorem elliptic_exp_periodic (θ : ℝ) :
    NormedSpace.exp ((θ + 2 * Real.pi) • ellipticGen2) =
      NormedSpace.exp (θ • ellipticGen2) := by
  rw [elliptic_exp_eq, elliptic_exp_eq, Real.cos_add_two_pi, Real.sin_add_two_pi]

end EllipticMode

section HyperbolicMode

open scoped Matrix.Norms.Operator

/-- Canonical `2 × 2` hyperbolic split generator `diag(1, -1)`. -/
def hyperbolicGen2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![1, -1]

/-- `hyperbolicGen2 ^ 2 = 1`. -/
theorem hyperbolic_gen2_sq : hyperbolicGen2 ^ 2 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [hyperbolicGen2, pow_two, Matrix.mul_apply, Fin.sum_univ_two]

/-- Mode 3 (Hyperbolic `𝔾_m`): `exp(γ • hyperbolicGen2) = Matrix.diagonal ![Real.exp γ, Real.exp (-γ)]`. -/
theorem hyperbolic_exp_eq_diagonal (γ : ℝ) :
    NormedSpace.exp (γ • hyperbolicGen2) = Matrix.diagonal ![Real.exp γ, Real.exp (-γ)] := by
  have hsmul : γ • hyperbolicGen2 = Matrix.diagonal ![γ, -γ] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hyperbolicGen2]
  rw [hsmul, Matrix.exp_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Real.exp_eq_exp_ℝ]

/-- Mode 3 hyperbolic `cosh`/`sinh` formula:
`exp(γ • hyperbolicGen2) = cosh γ • 1 + sinh γ • hyperbolicGen2`. -/
theorem hyperbolic_exp_eq_cosh_sinh (γ : ℝ) :
    NormedSpace.exp (γ • hyperbolicGen2) =
      Real.cosh γ • 1 + Real.sinh γ • hyperbolicGen2 := by
  rw [hyperbolic_exp_eq_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hyperbolicGen2, Real.cosh_eq, Real.sinh_eq] <;>
    ring

/-- Mode 3 determinant identity: `det(exp(γ • hyperbolicGen2)) = 1`. -/
theorem hyperbolic_exp_det (γ : ℝ) :
    Matrix.det (NormedSpace.exp (γ • hyperbolicGen2)) = 1 := by
  rw [hyperbolic_exp_eq_diagonal, Matrix.det_diagonal, Fin.prod_univ_two]
  simp [← Real.exp_add]

end HyperbolicMode

section LoxodromicMode

open scoped Matrix.Norms.Operator

/-- Mode 4 (Loxodromic `𝔾_m × U(1)` on `M₄(ℝ)`): exact commuting factorization
`exp(t • aLox γ ω) = exp((t * γ) • jPara) * exp((t * ω) • iOsc)`. -/
theorem loxodromic_exp_factorization (γ ω t : ℝ) :
    NormedSpace.exp (t • aLox γ ω) =
      NormedSpace.exp ((t * γ) • jPara) * NormedSpace.exp ((t * ω) • iOsc) := by
  have hdecomp : t • aLox γ ω = (t * γ) • jPara + (t * ω) • iOsc := by
    dsimp [aLox]
    rw [smul_add, smul_smul, smul_smul]
  have hcomm : Commute ((t * γ) • jPara) ((t * ω) • iOsc) :=
    ((show Commute jPara iOsc from j_para_comm_i_osc).smul_left (t * γ)).smul_right (t * ω)
  rw [hdecomp, Matrix.exp_add_of_commute _ _ hcomm]

/-- Closed hyperbolic `cosh`/`sinh` formula for `exp(u • jPara)` on `M₄(ℝ)`. -/
theorem j_para_exp_closed_form (u : ℝ) :
    NormedSpace.exp (u • jPara) = Real.cosh u • (1 : M4) + Real.sinh u • jPara := by
  have hjdiag : u • jPara = Matrix.diagonal ![u, u, -u, -u] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [jPara]
  rw [hjdiag, Matrix.exp_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [jPara, Real.exp_eq_exp_ℝ, Real.cosh_eq, Real.sinh_eq] <;>
    ring

/-- Closed trigonometric `cos`/`sin` formula for `exp(v • iOsc)` on `M₄(ℝ)`. -/
theorem i_osc_exp_closed_form (v : ℝ) :
    NormedSpace.exp (v • iOsc) = Real.cos v • (1 : M4) + Real.sin v • iOsc :=
  exp_smul_of_sq_neg_one iOsc i_osc_sq v

/-- Mode 4 (Loxodromic `𝔾_m × U(1)`): closed-form 1-parameter flow in `M₄(ℝ)`. -/
theorem loxodromic_exp_closed_form (γ ω t : ℝ) :
    NormedSpace.exp (t • aLox γ ω) =
      (Real.cosh (t * γ) • (1 : M4) + Real.sinh (t * γ) • jPara) *
        (Real.cos (t * ω) • (1 : M4) + Real.sin (t * ω) • iOsc) := by
  rw [loxodromic_exp_factorization γ ω t, j_para_exp_closed_form (t * γ),
    i_osc_exp_closed_form (t * ω)]

/-- `eta4` as a unit in `M4ˣ` (witnessing `eta4 * eta4 = 1`). -/
def eta4Unit : M4ˣ where
  val := eta4
  inv := eta4
  val_inv := eta4_symm_involution.2
  inv_val := eta4_symm_involution.2

/-- Mode 4 (Krein-unitarity): the loxodromic flow `exp(t • aLox γ ω)` preserves the
indefinite split `(2, 2)` Krein form `eta4` for all `γ, ω, t : ℝ`.
Note (T13): `eta4` is an indefinite `(2, 2)` Krein form, distinct from any positive-definite
inner product. -/
theorem loxodromic_exp_preserves_krein (γ ω t : ℝ) :
    (NormedSpace.exp (t • aLox γ ω))ᵀ * eta4 * NormedSpace.exp (t • aLox γ ω) = eta4 := by
  have hskew : eta4 * (t • aLox γ ω)ᵀ * eta4 = -(t • aLox γ ω) := by
    rw [Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul, a_lox_krein_skew γ ω, smul_neg]
  have hconjT : (t • aLox γ ω)ᵀ =
      (eta4Unit : M4) * (-(t • aLox γ ω)) * ((eta4Unit⁻¹ : M4ˣ) : M4) := by
    change (t • aLox γ ω)ᵀ = eta4 * (-(t • aLox γ ω)) * eta4
    rw [← hskew]
    calc (t • aLox γ ω)ᵀ
        = 1 * (t • aLox γ ω)ᵀ * 1 := by rw [one_mul, mul_one]
      _ = (eta4 * eta4) * (t • aLox γ ω)ᵀ * (eta4 * eta4) := by rw [eta4_symm_involution.2]
      _ = eta4 * (eta4 * (t • aLox γ ω)ᵀ * eta4) * eta4 := by noncomm_ring
  have hexpT : (NormedSpace.exp (t • aLox γ ω))ᵀ =
      eta4 * NormedSpace.exp (-(t • aLox γ ω)) * eta4 := by
    calc (NormedSpace.exp (t • aLox γ ω))ᵀ
        = NormedSpace.exp ((t • aLox γ ω)ᵀ) := (Matrix.exp_transpose _).symm
      _ = NormedSpace.exp ((eta4Unit : M4) * (-(t • aLox γ ω)) * ((eta4Unit⁻¹ : M4ˣ) : M4)) := by
          rw [hconjT]
      _ = (eta4Unit : M4) * NormedSpace.exp (-(t • aLox γ ω)) * ((eta4Unit⁻¹ : M4ˣ) : M4) :=
          Matrix.exp_units_conj eta4Unit (-(t • aLox γ ω))
      _ = eta4 * NormedSpace.exp (-(t • aLox γ ω)) * eta4 := rfl
  have hcomm : Commute (-(t • aLox γ ω)) (t • aLox γ ω) :=
    (Commute.refl (t • aLox γ ω)).neg_left
  calc (NormedSpace.exp (t • aLox γ ω))ᵀ * eta4 * NormedSpace.exp (t • aLox γ ω)
      = (eta4 * NormedSpace.exp (-(t • aLox γ ω)) * eta4) * eta4 *
          NormedSpace.exp (t • aLox γ ω) := by rw [hexpT]
    _ = eta4 * NormedSpace.exp (-(t • aLox γ ω)) * (eta4 * eta4) *
          NormedSpace.exp (t • aLox γ ω) := by noncomm_ring
    _ = eta4 * (NormedSpace.exp (-(t • aLox γ ω)) * NormedSpace.exp (t • aLox γ ω)) := by
        rw [eta4_symm_involution.2, mul_one, mul_assoc]
    _ = eta4 * NormedSpace.exp (-(t • aLox γ ω) + t • aLox γ ω) := by
        rw [← Matrix.exp_add_of_commute _ _ hcomm]
    _ = eta4 := by rw [neg_add_cancel, NormedSpace.exp_zero, mul_one]

end LoxodromicMode

section DrazinSplitting

section AbstractRing

variable {A : Type*} [Ring A]

/-- Drazin regular core part `A_core = A_dyn * P_core = A_dyn * (A_dyn * A_D)`. -/
def drazinCorePart (aDyn aD : A) : A :=
  aDyn * IsDrazinInverse.projection aDyn aD

/-- Drazin radical nilpotent part `N_rad = A_dyn * Q_rad = A_dyn * (1 - A_dyn * A_D)`. -/
def drazinRadPart (aDyn aD : A) : A :=
  aDyn * IsDrazinInverse.complementaryProjection aDyn aD

/-- Jordan–Chevalley / Drazin core–radical splitting:
`A_dyn = A_core + N_rad`, with `A_core` and `N_rad` commuting and mutually orthogonal
(`A_core * N_rad = 0` and `N_rad * A_core = 0`). -/
theorem drazin_jordan_chevalley_split {aDyn aD : A} {k : ℕ}
    (hD : IsDrazinInverse aDyn aD k) :
    aDyn = drazinCorePart aDyn aD + drazinRadPart aDyn aD ∧
      Commute (drazinCorePart aDyn aD) (drazinRadPart aDyn aD) ∧
      drazinCorePart aDyn aD * drazinRadPart aDyn aD = 0 ∧
      drazinRadPart aDyn aD * drazinCorePart aDyn aD = 0 := by
  have hPcomm : IsDrazinInverse.projection aDyn aD * aDyn =
      aDyn * IsDrazinInverse.projection aDyn aD :=
    IsDrazinInverse.projection_comm_self hD
  have hQcomm : IsDrazinInverse.complementaryProjection aDyn aD * aDyn =
      aDyn * IsDrazinInverse.complementaryProjection aDyn aD :=
    IsDrazinInverse.complementaryProjection_comm_self hD
  have hPQ : IsDrazinInverse.projection aDyn aD *
      IsDrazinInverse.complementaryProjection aDyn aD = 0 :=
    IsDrazinInverse.projection_mul_complementaryProjection hD
  have hQP : IsDrazinInverse.complementaryProjection aDyn aD *
      IsDrazinInverse.projection aDyn aD = 0 :=
    IsDrazinInverse.complementaryProjection_mul_projection hD
  have hCN : drazinCorePart aDyn aD * drazinRadPart aDyn aD = 0 := by
    dsimp [drazinCorePart, drazinRadPart]
    calc aDyn * IsDrazinInverse.projection aDyn aD *
          (aDyn * IsDrazinInverse.complementaryProjection aDyn aD)
        = aDyn * (IsDrazinInverse.projection aDyn aD * aDyn) *
            IsDrazinInverse.complementaryProjection aDyn aD := by noncomm_ring
      _ = aDyn * (aDyn * IsDrazinInverse.projection aDyn aD) *
            IsDrazinInverse.complementaryProjection aDyn aD := by rw [hPcomm]
      _ = (aDyn * aDyn) * (IsDrazinInverse.projection aDyn aD *
            IsDrazinInverse.complementaryProjection aDyn aD) := by noncomm_ring
      _ = 0 := by rw [hPQ, mul_zero]
  have hNC : drazinRadPart aDyn aD * drazinCorePart aDyn aD = 0 := by
    dsimp [drazinCorePart, drazinRadPart]
    calc aDyn * IsDrazinInverse.complementaryProjection aDyn aD *
          (aDyn * IsDrazinInverse.projection aDyn aD)
        = aDyn * (IsDrazinInverse.complementaryProjection aDyn aD * aDyn) *
            IsDrazinInverse.projection aDyn aD := by noncomm_ring
      _ = aDyn * (aDyn * IsDrazinInverse.complementaryProjection aDyn aD) *
            IsDrazinInverse.projection aDyn aD := by rw [hQcomm]
      _ = (aDyn * aDyn) * (IsDrazinInverse.complementaryProjection aDyn aD *
            IsDrazinInverse.projection aDyn aD) := by noncomm_ring
      _ = 0 := by rw [hQP, mul_zero]
  have hsplit : aDyn = drazinCorePart aDyn aD + drazinRadPart aDyn aD := by
    dsimp [drazinCorePart, drazinRadPart]
    rw [← mul_add, IsDrazinInverse.projection_add_complementaryProjection, mul_one]
  exact ⟨hsplit, hCN.trans hNC.symm, hCN, hNC⟩

/-- At Drazin index `2`, the radical part is square-zero: `N_rad ^ 2 = 0`. -/
theorem drazin_index2_rad_sq_zero {aDyn aD : A} (hD : IsDrazinInverse aDyn aD 2) :
    drazinRadPart aDyn aD ^ 2 = 0 := by
  let q : A := IsDrazinInverse.complementaryProjection aDyn aD
  have hcommQ : Commute aDyn q :=
    (IsDrazinInverse.complementaryProjection_comm_self hD).symm
  have hQ2 : q ^ 2 = q := by
    rw [pow_two]
    exact IsDrazinInverse.complementaryProjection_is_idempotent hD
  have hM2Q : aDyn ^ 2 * q = 0 :=
    IsDrazinInverse.power_mul_complementaryProjection_eq_zero hD
  change (aDyn * q) ^ 2 = 0
  rw [hcommQ.mul_pow 2, hQ2, hM2Q]

end AbstractRing

section AbstractBanach

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

/-- **Picard–Vessiot Drazin Exponential Splitting** at index `2`:
`exp(t • A_dyn) = exp(t • A_core) * (1 + t • N_rad)`. -/
theorem drazin_picard_vessiot_exp_splitting {aDyn aD : A}
    (hD : IsDrazinInverse aDyn aD 2) (t : ℝ) :
    NormedSpace.exp (t • aDyn) =
      NormedSpace.exp (t • drazinCorePart aDyn aD) * (1 + t • drazinRadPart aDyn aD) := by
  obtain ⟨hsplit, hcomm, -, -⟩ := drazin_jordan_chevalley_split hD
  have hsmul_comm : Commute (t • drazinCorePart aDyn aD) (t • drazinRadPart aDyn aD) :=
    (hcomm.smul_left t).smul_right t
  calc NormedSpace.exp (t • aDyn)
      = NormedSpace.exp (t • drazinCorePart aDyn aD + t • drazinRadPart aDyn aD) := by
        conv_lhs => rw [hsplit, smul_add]
    _ = NormedSpace.exp (t • drazinCorePart aDyn aD) *
          NormedSpace.exp (t • drazinRadPart aDyn aD) :=
        exp_add_of_commute_real hsmul_comm
    _ = NormedSpace.exp (t • drazinCorePart aDyn aD) * (1 + t • drazinRadPart aDyn aD) := by
        rw [exp_smul_of_sq_zero _ t (drazin_index2_rad_sq_zero hD)]

end AbstractBanach

section ConcreteWitnesses

open scoped Matrix.Norms.Operator

/-- Explicit core part of `mat4WitnessM` is `mat4WitnessMD = diag(I₂, 0₂)`. -/
theorem mat4_witness_core_part_eq :
    drazinCorePart mat4WitnessM mat4WitnessMD = mat4WitnessMD := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [drazinCorePart, IsDrazinInverse.projection, mat4WitnessM, mat4WitnessMD,
      Matrix.mul_apply, Fin.sum_univ_four]

/-- Explicit radical part of `mat4WitnessM` is the `2 × 2` nilpotent block `0₂ ⊕ [[0, 1], [0, 0]]`. -/
theorem mat4_witness_rad_part_eq :
    drazinRadPart mat4WitnessM mat4WitnessMD =
      !![0, 0, 0, 0;
         0, 0, 0, 0;
         0, 0, 0, 1;
         0, 0, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [drazinRadPart, IsDrazinInverse.complementaryProjection,
      IsDrazinInverse.projection, mat4WitnessM, mat4WitnessMD,
      Matrix.mul_apply, Fin.sum_univ_four]

/-- Instantiation of `drazin_picard_vessiot_exp_splitting` on `DrazinCoreCartanBridge.mat4WitnessM`:
`exp(t • mat4WitnessM) = exp(t • A_core) * (1 + t • N_rad)` with `(N_rad)^2 = 0`. -/
theorem mat4_witness_drazin_exp_splitting (t : ℝ) :
    NormedSpace.exp (t • mat4WitnessM) =
      NormedSpace.exp (t • drazinCorePart mat4WitnessM mat4WitnessMD) *
        (1 + t • drazinRadPart mat4WitnessM mat4WitnessMD) ∧
      drazinRadPart mat4WitnessM mat4WitnessMD ^ 2 = 0 :=
  ⟨drazin_picard_vessiot_exp_splitting mat4_witness_is_drazin t,
   drazin_index2_rad_sq_zero mat4_witness_is_drazin⟩

/-- Algebraic Jordan–Chevalley / Drazin splitting on `Nuclear.EmergentCollectiveGeometry.DrazinRadicalData`:
`opM = opM ∘ coreProj + radNilp`, with commuting orthogonal core and square-zero radical parts. -/
theorem nuclear_drazin_radical_splitting {R V : Type*} [Field R] [AddCommGroup V] [Module R V]
    (D : DrazinRadicalData R V) :
    D.opM = D.opM.comp D.coreProj + D.radNilp ∧
      (D.opM.comp D.coreProj).comp D.radNilp = 0 ∧
      D.radNilp.comp (D.opM.comp D.coreProj) = 0 ∧
      D.radNilp.comp D.radNilp = 0 := by
  have hsplit : D.opM = D.opM.comp D.coreProj + D.radNilp := by
    ext v
    simp [DrazinRadicalData.radNilp, DrazinRadicalData.radProj, LinearMap.comp_apply, map_sub]
  have hcomm_core : D.coreProj.comp D.opM = D.opM.comp D.coreProj := by
    ext v
    have h1 : D.opM (D.opMD v) = D.opMD (D.opM v) :=
      congrFun (congrArg DFunLike.coe D.hComm) v
    have h2 : D.opM (D.opMD (D.opM v)) = D.opMD (D.opM (D.opM v)) :=
      congrFun (congrArg DFunLike.coe D.hComm) (D.opM v)
    change D.opM (D.opMD (D.opM v)) = D.opM (D.opM (D.opMD v))
    rw [h1, h2]
  have hcore_rad_proj : D.coreProj.comp D.radProj = 0 := by
    ext v
    have hidem := congrFun (congrArg DFunLike.coe D.core_proj_idem) v
    change D.coreProj (v - D.coreProj v) = 0
    rw [map_sub]
    change D.coreProj v - (D.coreProj.comp D.coreProj) v = 0
    rw [hidem, sub_self]
  have hrad_core_proj : D.radProj.comp D.coreProj = 0 := by
    ext v
    have hidem := congrFun (congrArg DFunLike.coe D.core_proj_idem) v
    change D.coreProj v - (D.coreProj.comp D.coreProj) v = 0
    rw [hidem, sub_self]
  have hcr : (D.opM.comp D.coreProj).comp D.radNilp = 0 := by
    ext v
    have hcomm_rad : D.coreProj (D.opM (D.radProj v)) = D.opM (D.coreProj (D.radProj v)) :=
      congrFun (congrArg DFunLike.coe hcomm_core) (D.radProj v)
    have hzero : D.coreProj (D.radProj v) = 0 :=
      congrFun (congrArg DFunLike.coe hcore_rad_proj) v
    change D.opM (D.coreProj (D.opM (D.radProj v))) = 0
    rw [hcomm_rad, hzero, map_zero, map_zero]
  have hrc : D.radNilp.comp (D.opM.comp D.coreProj) = 0 := by
    ext v
    have hcomm_rad : D.radProj (D.opM (D.coreProj v)) = D.opM (D.radProj (D.coreProj v)) := by
      have h1 := congrFun (congrArg DFunLike.coe hcomm_core) (D.coreProj v)
      change D.opM (D.coreProj v) - D.coreProj (D.opM (D.coreProj v)) =
        D.opM (D.coreProj v - D.coreProj (D.coreProj v))
      rw [map_sub]
      congr 1
    have hzero : D.radProj (D.coreProj v) = 0 :=
      congrFun (congrArg DFunLike.coe hrad_core_proj) v
    change D.opM (D.radProj (D.opM (D.coreProj v))) = 0
    rw [hcomm_rad, hzero, map_zero, map_zero]
  exact ⟨hsplit, hcr, hrc, D.rad_nilp_sq_zero⟩

/-- Real lift of `Nuclear.ChiralDrazin.ellipticCoreMat2 Δ` (`Δ ≠ 0`) is an index-1 invertible
elliptic core block with `drazinRadPart = 0` and exact `exp` splitting. -/
noncomputable def ellipticCoreMat2Real (Δ : ℚ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (ellipticCoreMat2 Δ).map (algebraMap ℚ ℝ)

/-- Real lift of `Nuclear.ChiralDrazin.ellipticCoreInvMat2 Δ`. -/
noncomputable def ellipticCoreInvMat2Real (Δ : ℚ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (ellipticCoreInvMat2 Δ).map (algebraMap ℚ ℝ)

/-- `ellipticCoreInvMat2Real Δ` is an index-1 (and hence index-2) Drazin inverse of
`ellipticCoreMat2Real Δ` when `Δ ≠ 0`, with `drazinRadPart = 0`. -/
theorem elliptic_core_mat2_real_drazin (Δ : ℚ) (hΔ : Δ ≠ 0) :
    IsDrazinInverse (ellipticCoreMat2Real Δ) (ellipticCoreInvMat2Real Δ) 1 ∧
      drazinRadPart (ellipticCoreMat2Real Δ) (ellipticCoreInvMat2Real Δ) = 0 := by
  have hΔR : (Δ : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hΔ
  have hcomm : ellipticCoreMat2Real Δ * ellipticCoreInvMat2Real Δ =
      ellipticCoreInvMat2Real Δ * ellipticCoreMat2Real Δ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ellipticCoreMat2Real, ellipticCoreInvMat2Real, ellipticCoreMat2,
        ellipticCoreInvMat2, Matrix.mul_apply, Fin.sum_univ_two, hΔR]
  have hidem : ellipticCoreInvMat2Real Δ * ellipticCoreMat2Real Δ *
      ellipticCoreInvMat2Real Δ = ellipticCoreInvMat2Real Δ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ellipticCoreMat2Real, ellipticCoreInvMat2Real, ellipticCoreMat2,
        ellipticCoreInvMat2, Matrix.mul_apply, Fin.sum_univ_two, hΔR]
  have hpow : ellipticCoreMat2Real Δ ^ (1 + 1) * ellipticCoreInvMat2Real Δ =
      ellipticCoreMat2Real Δ ^ 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ellipticCoreMat2Real, ellipticCoreInvMat2Real, ellipticCoreMat2,
        ellipticCoreInvMat2, pow_two, pow_one, Matrix.mul_apply, Fin.sum_univ_two, hΔR]
  have hrad : drazinRadPart (ellipticCoreMat2Real Δ) (ellipticCoreInvMat2Real Δ) = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [drazinRadPart, IsDrazinInverse.complementaryProjection,
        IsDrazinInverse.projection, ellipticCoreMat2Real, ellipticCoreInvMat2Real,
        ellipticCoreMat2, ellipticCoreInvMat2, Matrix.mul_apply, Fin.sum_univ_two, hΔR]
  exact ⟨IsDrazinInverse.mk hcomm hidem hpow, hrad⟩

/-- Real lift of `Nuclear.ChiralDrazin.chiralRotMat6` (6D 3-axis rotational Jordan radical). -/
noncomputable def chiralRotMat6Real : Matrix (Fin 6) (Fin 6) ℝ :=
  chiralRotMat6.map (algebraMap ℚ ℝ)

/-- `0` is an index-2 Drazin inverse of `chiralRotMat6Real`, so its core part vanishes and
`exp(t • chiralRotMat6Real) = 1 + t • chiralRotMat6Real`. -/
theorem chiral_rot_mat6_real_drazin_exp (t : ℝ) :
    IsDrazinInverse chiralRotMat6Real 0 2 ∧
      drazinCorePart chiralRotMat6Real 0 = 0 ∧
      drazinRadPart chiralRotMat6Real 0 = chiralRotMat6Real ∧
      NormedSpace.exp (t • chiralRotMat6Real) = 1 + t • chiralRotMat6Real := by
  have hD : IsDrazinInverse chiralRotMat6Real 0 2 := by
    refine IsDrazinInverse.mk (by simp) (by simp) ?_
    rw [mul_zero]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [chiralRotMat6Real, chiralRotMat6, pow_two, Matrix.mul_apply, Fin.sum_univ_six]
  have hsplit := drazin_picard_vessiot_exp_splitting hD t
  have hcore : drazinCorePart chiralRotMat6Real 0 = 0 := by
    simp [drazinCorePart, IsDrazinInverse.projection]
  have hrad : drazinRadPart chiralRotMat6Real 0 = chiralRotMat6Real := by
    simp [drazinRadPart, IsDrazinInverse.complementaryProjection, IsDrazinInverse.projection]
  rw [hcore, hrad, smul_zero, NormedSpace.exp_zero, one_mul] at hsplit
  exact ⟨hD, hcore, hrad, hsplit⟩

end ConcreteWitnesses

end DrazinSplitting

end

#print axioms expHom
#print axioms picard_vessiot_exp_has_deriv_at
#print axioms parabolic_unipotent_exp_eq
#print axioms parabolic_unipotent_det
#print axioms abstract_parabolic_unipotent_exp
#print axioms elliptic_exp_eq
#print axioms elliptic_rot2_orthogonal_det
#print axioms elliptic_exp_periodic
#print axioms hyperbolic_exp_eq_diagonal
#print axioms hyperbolic_exp_eq_cosh_sinh
#print axioms hyperbolic_exp_det
#print axioms loxodromic_exp_factorization
#print axioms loxodromic_exp_closed_form
#print axioms loxodromic_exp_preserves_krein
#print axioms drazin_jordan_chevalley_split
#print axioms drazin_index2_rad_sq_zero
#print axioms drazin_picard_vessiot_exp_splitting
#print axioms mat4_witness_drazin_exp_splitting
#print axioms nuclear_drazin_radical_splitting
#print axioms elliptic_core_mat2_real_drazin
#print axioms chiral_rot_mat6_real_drazin_exp

end InfoGeometry.PureMath.PicardVessiotKreinDrazin
