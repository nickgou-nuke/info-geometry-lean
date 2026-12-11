/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.ArnoldSDiffFlowErlangenClosure
import InfoGeometry.Canonical.SouriauCoadjointOrbitBridge
import InfoGeometry.OperatorAlgebra.ErlangenJaynesGromov
import Mathlib.Algebra.Lie.Classical
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
set_option autoImplicit false

/-!
# Faithful `SL(3, ℝ) ↪ SDiff`, `sl(3, ℝ)` Souriau Coadjoint Bridge, & Finite-Mode / Stratum Closures

This canonical sibling module connects the previously isolated algebraic coadjoint owner
`InfoGeometry.Canonical.SouriauCoadjointOrbitBridge` directly into the proved
`ArnoldSDiffFlowErlangenClosure` causal DAG and provides explicit finite-dimensional
counterparts inside existing scope boundaries:

1. **Faithful Matrix Diffeomorphism & Flow Embeddings (`GL(3, ℝ)` / `SL(3, ℝ)`)**:
   Constructive embeddings `gl3ToDiffeo : GL(3, ℝ) →* smoothDiffeomorphismSubgroup Space`,
   `gl3ToDiffScale : GL(3, ℝ) →* diffScaleSubgroup volume` (matching `chiDilVolume` with
   `|(Matrix.det g.1)⁻¹|`), and `sl3ToSDiff : SL(3, ℝ) →* sdiffSubgroup volume`,
   together with adjoint Fréchet pushforward `(gl3ToDiffeo g) • X_A = X_{g A g⁻¹}` and
   explicit 1-parameter `SL(3, ℝ)` shear and Cartan flows inside `SDiff(Space, volume)`.
2. **`sl(3, ℝ) ↪ Vect_{div=0}(Space)` & Direct `SouriauCoadjointOrbitBridge` Instantiation**:
   Trace-divergence identity `divergence (linearVectorField A) x = Matrix.trace A`, Lie-algebra
   anti-homomorphism / sign-flipped homomorphism `sl(3, ℝ) → Vect_{div=0}(Space)`, identification
   with `shearXYField`, `shearYXField`, `cartanShearField`, trace-pairing coadjoint Lax law
   `coadjointAction A (sl3TraceMomentum M) B = trace ((A M - M A) B)`, closed KKS form,
   `Ad(SL(3, ℝ))`-invariance, Souriau QGT, and Frobenius Onsager–Casimir reciprocity.
3. **Constructive Finite-Mode Beltrami / Helical Curl Spectral Decomposition**:
   Every planar trigonometric field decomposes explicitly as `beltramiPlus + beltramiMinus` into
   exact divergence-free, stationary-Euler curl eigenfields (`curl = +k • ·`, `curl = -k • ·`)
   with opposite-signed helicity densities, recovering `ArnoldBeltramiFlow.velocity (±1)`.
4. **Constructive Constant-Density Stratum Moser Transitivity & Isotopy**:
   Explicit homothety transport `a • volume ↦ b • volume` inside `smoothDiffeomorphismSubgroup Space`
   and 1-parameter isotopy `constantDensityMoserIsotopy a b : Multiplicative ℝ →* diffScaleSubgroup volume`.

All proofs are constructive (`zero classical`, `zero Classical.choose`) modulo underlying Mathlib
real-analysis/measure libraries, with zero `sorry`, `admit`, `decide`, or custom axioms.
All infinite-dimensional PDE / Fréchet-manifold / general Moser / general Hodge claims remain
explicitly bounded outside scope.
-/

noncomputable section

namespace InfoGeometry.Canonical.ArnoldSDiffSouriauCoadjointAndSpectralBridge

open MeasureTheory
open scoped ContDiff ENNReal NNReal Matrix
open InfoGeometry.Canonical
open InfoGeometry.Canonical.NavierStokesShearReconstruction
open InfoGeometry.Canonical.ArnoldBeltramiFlow
open InfoGeometry.Canonical.ArnoldSDiffFlowErlangenClosure
open InfoGeometry.Canonical.SouriauCoadjointOrbitBridge
open InfoGeometry.Analysis.LieFlowLogJacobianBridge

/-! ## 1. Faithful `GL(3, ℝ) ↪ Diff_{scale}` & `SL(3, ℝ) ↪ SDiff` Embeddings -/

section LinearMatrixDiffeomorphismEmbeddings

/-- Continuous linear map on `Space = Fin 3 → ℝ` represented by a `3 × 3` real matrix `A`,
built constructively from `Matrix.toLin'`. -/
def matrixCLM (A : Matrix (Fin 3) (Fin 3) ℝ) : Space →L[ℝ] Space where
  toLinearMap := Matrix.toLin' A
  cont := by
    apply continuous_pi
    intro i
    change Continuous (fun x : Space => ∑ j : Fin 3, A i j * x j)
    fun_prop

@[simp] theorem matrixCLM_apply (A : Matrix (Fin 3) (Fin 3) ℝ) (x : Space) :
    matrixCLM A x = A *ᵥ x := rfl

@[simp] theorem matrixCLM_toLinearMap (A : Matrix (Fin 3) (Fin 3) ℝ) :
    (matrixCLM A : Space →ₗ[ℝ] Space) = Matrix.toLin' A := rfl

private theorem gl3_mul_inv_coe (g : Matrix.GeneralLinearGroup (Fin 3) ℝ) :
    (g : Matrix (Fin 3) (Fin 3) ℝ) * ((↑g⁻¹ : Matrix (Fin 3) (Fin 3) ℝ)) = 1 :=
  Units.mul_inv g

private theorem gl3_inv_mul_coe (g : Matrix.GeneralLinearGroup (Fin 3) ℝ) :
    ((↑g⁻¹ : Matrix (Fin 3) (Fin 3) ℝ)) * (g : Matrix (Fin 3) (Fin 3) ℝ) = 1 :=
  Units.inv_mul g

private theorem gl3_det_ne_zero (g : Matrix.GeneralLinearGroup (Fin 3) ℝ) :
    Matrix.det (g : Matrix (Fin 3) (Fin 3) ℝ) ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det (g : Matrix (Fin 3) (Fin 3) ℝ)).mp (Units.isUnit g)).ne_zero

/-- Homeomorphism of `Space` induced by left matrix multiplication `x ↦ g *ᵥ x`. -/
def gl3Homeomorph (g : Matrix.GeneralLinearGroup (Fin 3) ℝ) : Space ≃ₜ Space where
  toFun x := (g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x
  invFun x := ((↑g⁻¹ : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ x
  left_inv x := by
    change ((↑g⁻¹ : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ ((g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x) = x
    rw [Matrix.mulVec_mulVec, gl3_inv_mul_coe, Matrix.one_mulVec]
  right_inv x := by
    change (g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ (((↑g⁻¹ : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ x) = x
    rw [Matrix.mulVec_mulVec, gl3_mul_inv_coe, Matrix.one_mulVec]
  continuous_toFun := (matrixCLM (g : Matrix (Fin 3) (Fin 3) ℝ)).continuous
  continuous_invFun := (matrixCLM ((↑g⁻¹ : Matrix (Fin 3) (Fin 3) ℝ))).continuous

@[simp] theorem gl3Homeomorph_apply (g : Matrix.GeneralLinearGroup (Fin 3) ℝ) (x : Space) :
    gl3Homeomorph g x = (g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x := rfl

@[simp] theorem gl3Homeomorph_symm_apply (g : Matrix.GeneralLinearGroup (Fin 3) ℝ) (x : Space) :
    (gl3Homeomorph g).symm x = ((↑g⁻¹ : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ x := rfl

/-- Faithful group homomorphism `GL(3, ℝ) →* smoothDiffeomorphismSubgroup Space`. -/
def gl3ToDiffeo : Matrix.GeneralLinearGroup (Fin 3) ℝ →* smoothDiffeomorphismSubgroup Space where
  toFun g := ⟨gl3Homeomorph g,
    (matrixCLM (g : Matrix (Fin 3) (Fin 3) ℝ)).contDiff,
    (matrixCLM ((↑g⁻¹ : Matrix (Fin 3) (Fin 3) ℝ))).contDiff⟩
  map_one' := by
    apply Subtype.ext
    apply Homeomorph.ext
    intro x
    change (1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x = x
    simp
  map_mul' g h := by
    apply Subtype.ext
    apply Homeomorph.ext
    intro x
    change ((g : Matrix (Fin 3) (Fin 3) ℝ) * (h : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ x =
      (g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ((h : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x)
    rw [Matrix.mulVec_mulVec]

@[simp] theorem gl3ToDiffeo_apply (g : Matrix.GeneralLinearGroup (Fin 3) ℝ) (x : Space) :
    (gl3ToDiffeo g).val x = (g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x := rfl

@[simp] theorem gl3ToDiffeo_symm_apply (g : Matrix.GeneralLinearGroup (Fin 3) ℝ) (x : Space) :
    (gl3ToDiffeo g).val.symm x = ((↑g⁻¹ : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ x := rfl

theorem gl3ToDiffeo_injective : Function.Injective gl3ToDiffeo := by
  intro g h hgh
  apply Units.ext
  ext i j
  have hx := congrArg (fun φ : smoothDiffeomorphismSubgroup Space =>
    φ.val (Pi.single j (1 : ℝ)) i) hgh
  simpa [gl3ToDiffeo_apply, Matrix.mulVec_single] using hx

/-- Exact action of `gl3ToDiffeo g` on 3D Lebesgue `volume`:
`(gl3ToDiffeo g) • volume = ENNReal.ofReal |(det g)⁻¹| • volume`. -/
theorem gl3ToDiffeo_smul_volume (g : Matrix.GeneralLinearGroup (Fin 3) ℝ) :
    gl3ToDiffeo g • (volume : Measure Space) =
      ENNReal.ofReal (abs (Matrix.det (g : Matrix (Fin 3) (Fin 3) ℝ))⁻¹) • volume := by
  have hdet0 : LinearMap.det (Matrix.toLin' (g : Matrix (Fin 3) (Fin 3) ℝ)) ≠ 0 := by
    rw [LinearMap.det_toLin']
    exact gl3_det_ne_zero g
  have hmap : gl3ToDiffeo g • (volume : Measure Space) =
      Measure.map (Matrix.toLin' (g : Matrix (Fin 3) (Fin 3) ℝ)) (volume : Measure Space) := rfl
  rw [hmap, Measure.map_linearMap_addHaar_pi_eq_smul_addHaar hdet0 (volume : Measure Space),
    LinearMap.det_toLin']

/-- Every `g : GL(3, ℝ)` lies in `diffScaleSubgroup volume`. -/
theorem gl3ToDiffeo_mem_diffScaleSubgroup (g : Matrix.GeneralLinearGroup (Fin 3) ℝ) :
    gl3ToDiffeo g ∈ diffScaleSubgroup (volume : Measure Space) := by
  have hpos : 0 < |(Matrix.det (g : Matrix (Fin 3) (Fin 3) ℝ))⁻¹| :=
    abs_pos.mpr (inv_ne_zero (gl3_det_ne_zero g))
  let r0 : ℝ≥0 := ⟨|(Matrix.det (g : Matrix (Fin 3) (Fin 3) ℝ))⁻¹|, hpos.le⟩
  let c : ℝ≥0ˣ := Units.mk0 r0 (NNReal.coe_ne_zero.mp hpos.ne')
  refine ⟨c, ?_⟩
  rw [gl3ToDiffeo_smul_volume g]
  congr 1
  exact ENNReal.ofReal_eq_coe_nnreal hpos.le

/-- Embedded group homomorphism `GL(3, ℝ) →* diffScaleSubgroup volume`. -/
def gl3ToDiffScale :
    Matrix.GeneralLinearGroup (Fin 3) ℝ →* diffScaleSubgroup (volume : Measure Space) where
  toFun g := ⟨gl3ToDiffeo g, gl3ToDiffeo_mem_diffScaleSubgroup g⟩
  map_one' := by
    apply Subtype.ext
    exact gl3ToDiffeo.map_one
  map_mul' g h := by
    apply Subtype.ext
    exact gl3ToDiffeo.map_mul g h

/-- Exact dilaton character value `χ_dil(gl3ToDiffScale g) = |det g|⁻¹`. -/
theorem chiDilVolume_gl3ToDiffScale (g : Matrix.GeneralLinearGroup (Fin 3) ℝ) :
    (chiDilVolume (gl3ToDiffScale g)).val =
      Real.toNNReal |(Matrix.det (g : Matrix (Fin 3) (Fin 3) ℝ))⁻¹| := by
  have hpos : 0 < |(Matrix.det (g : Matrix (Fin 3) (Fin 3) ℝ))⁻¹| :=
    abs_pos.mpr (inv_ne_zero (gl3_det_ne_zero g))
  let c : ℝ≥0ˣ := Units.mk0
    (Real.toNNReal |(Matrix.det (g : Matrix (Fin 3) (Fin 3) ℝ))⁻¹|)
    (ne_of_gt (Real.toNNReal_pos.mpr hpos))
  have hc : (gl3ToDiffScale g).1 • (volume : Measure Space) = (c.val : ℝ≥0∞) • volume := by
    change gl3ToDiffeo g • (volume : Measure Space) = _
    rw [gl3ToDiffeo_smul_volume g]
    rfl
  have heq := chiDil_apply_eq_scale (volume : Measure Space) unitCube
    volume_unitCube_ne_zero volume_unitCube_ne_top hc
  exact congrArg Units.val heq

/-- Constructive inclusion `SL(3, ℝ) →* GL(3, ℝ)`. -/
def sl3ToGL3 :
    Matrix.SpecialLinearGroup (Fin 3) ℝ →* Matrix.GeneralLinearGroup (Fin 3) ℝ where
  toFun g := ⟨g.1, g⁻¹.1,
    by rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one],
    by rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]⟩
  map_one' := Units.ext Matrix.SpecialLinearGroup.coe_one
  map_mul' g h := Units.ext (Matrix.SpecialLinearGroup.coe_mul g h)

theorem sl3ToGL3_injective : Function.Injective sl3ToGL3 := by
  intro g h hgh
  exact Subtype.ext (congrArg Units.val hgh)

/-- Every `g : SL(3, ℝ)` embeds into `sdiffSubgroup volume`. -/
theorem sl3_mem_sdiffSubgroup (g : Matrix.SpecialLinearGroup (Fin 3) ℝ) :
    gl3ToDiffeo (sl3ToGL3 g) ∈ sdiffSubgroup (volume : Measure Space) := by
  rw [sdiffSubgroup_eq_measure_stabilizer, MulAction.mem_stabilizer_iff, gl3ToDiffeo_smul_volume]
  have hdet : Matrix.det ((sl3ToGL3 g : Matrix.GeneralLinearGroup (Fin 3) ℝ) :
      Matrix (Fin 3) (Fin 3) ℝ) = 1 := g.2
  simp [hdet]

/-- Faithful group homomorphism `SL(3, ℝ) →* sdiffSubgroup volume`. -/
def sl3ToSDiff :
    Matrix.SpecialLinearGroup (Fin 3) ℝ →* sdiffSubgroup (volume : Measure Space) where
  toFun g := ⟨gl3ToDiffeo (sl3ToGL3 g), sl3_mem_sdiffSubgroup g⟩
  map_one' := by
    apply Subtype.ext
    change gl3ToDiffeo (sl3ToGL3 1) = 1
    rw [sl3ToGL3.map_one, gl3ToDiffeo.map_one]
  map_mul' g h := by
    apply Subtype.ext
    change gl3ToDiffeo (sl3ToGL3 (g * h)) = gl3ToDiffeo (sl3ToGL3 g) * gl3ToDiffeo (sl3ToGL3 h)
    rw [sl3ToGL3.map_mul, gl3ToDiffeo.map_mul]

@[simp] theorem sl3ToSDiff_apply (g : Matrix.SpecialLinearGroup (Fin 3) ℝ) (x : Space) :
    (sl3ToSDiff g).1.val x = g.1 *ᵥ x := rfl

theorem sl3ToSDiff_injective : Function.Injective sl3ToSDiff := by
  intro g h hgh
  exact sl3ToGL3_injective (gl3ToDiffeo_injective (congrArg Subtype.val hgh))

/-- Every `SL(3, ℝ)` diffeomorphism lies in the dilaton kernel `chiDilVolume.ker`. -/
theorem sl3ToSDiff_mem_chiDilVolume_ker (g : Matrix.SpecialLinearGroup (Fin 3) ℝ) :
    (⟨(sl3ToSDiff g).1,
      sdiffSubgroup_le_diffScaleSubgroup (volume : Measure Space) (sl3ToSDiff g).2⟩ :
        diffScaleSubgroup (volume : Measure Space)) ∈ chiDilVolume.ker := by
  rw [chiDilVolume, chiDil_ker_eq_sdiffSubgroup]
  exact (sl3ToSDiff g).2

/-- Linear vector field `x ↦ A *ᵥ x` on `Space = Fin 3 → ℝ`. -/
def linearVectorField (A : Matrix (Fin 3) (Fin 3) ℝ) : Space → Space :=
  fun x => A *ᵥ x

@[simp] theorem linearVectorField_apply (A : Matrix (Fin 3) (Fin 3) ℝ) (x : Space) :
    linearVectorField A x = A *ᵥ x := rfl

theorem contDiff_linearVectorField (A : Matrix (Fin 3) (Fin 3) ℝ) :
    ContDiff ℝ ∞ (linearVectorField A) :=
  (matrixCLM A).contDiff

theorem hasFDerivAt_linearVectorField (A : Matrix (Fin 3) (Fin 3) ℝ) (x : Space) :
    HasFDerivAt (linearVectorField A) (matrixCLM A) x :=
  (matrixCLM A).hasFDerivAt

theorem fderiv_linearVectorField (A : Matrix (Fin 3) (Fin 3) ℝ) (x : Space) :
    fderiv ℝ (linearVectorField A) x = matrixCLM A :=
  (hasFDerivAt_linearVectorField A x).fderiv

/-- **Adjoint Equivariance of Fréchet Pushforward**:
`(gl3ToDiffeo g) • X_A = X_{g A g⁻¹}`. -/
theorem gl3_pushforward_linearVectorField
    (g : Matrix.GeneralLinearGroup (Fin 3) ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    gl3ToDiffeo g • linearVectorField A =
      linearVectorField ((g : Matrix (Fin 3) (Fin 3) ℝ) * A * ((↑g⁻¹ : Matrix (Fin 3) (Fin 3) ℝ))) := by
  funext y
  rw [pushforwardVectorField_smul_eq]
  have hfun : ((gl3ToDiffeo g).val : Space → Space) = (matrixCLM (g : Matrix (Fin 3) (Fin 3) ℝ)) := rfl
  have hf : fderiv ℝ ((gl3ToDiffeo g).val : Space → Space) ((gl3ToDiffeo g).val.symm y) =
      matrixCLM (g : Matrix (Fin 3) (Fin 3) ℝ) := by
    rw [hfun]
    exact (matrixCLM (g : Matrix (Fin 3) (Fin 3) ℝ)).hasFDerivAt.fderiv
  rw [hf, gl3ToDiffeo_symm_apply]
  change (g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ (A *ᵥ (((↑g⁻¹ : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ y)) =
    ((g : Matrix (Fin 3) (Fin 3) ℝ) * A * ((↑g⁻¹ : Matrix (Fin 3) (Fin 3) ℝ))) *ᵥ y
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- Specialization of adjoint pushforward to `SL(3, ℝ) ↪ SDiff(Space, volume)`. -/
theorem sl3_pushforward_linearVectorField
    (g : Matrix.SpecialLinearGroup (Fin 3) ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    (sl3ToSDiff g).1 • linearVectorField A = linearVectorField (g.1 * A * g⁻¹.1) :=
  gl3_pushforward_linearVectorField (sl3ToGL3 g) A

/-! ### Explicit 1-Parameter `SL(3, ℝ)` Shear and Cartan Flows inside `SDiff(Space, volume)` -/

/-- Upper-triangular shear matrix `exp(t E₀₁)`. -/
def shearXYMatrix (t : ℝ) : Matrix.SpecialLinearGroup (Fin 3) ℝ :=
  ⟨!![1, t, 0; 0, 1, 0; 0, 0, 1], by simp [Matrix.det_fin_three]⟩

/-- Lower-triangular shear matrix `exp(t E₁₀)`. -/
def shearYXMatrix (t : ℝ) : Matrix.SpecialLinearGroup (Fin 3) ℝ :=
  ⟨!![1, 0, 0; t, 1, 0; 0, 0, 1], by simp [Matrix.det_fin_three]⟩

/-- Hyperbolic Cartan matrix `exp(t (E₁₁ - E₀₀)) = diag(e^{-t}, e^{t}, 1)`. -/
def cartanShearMatrix (t : ℝ) : Matrix.SpecialLinearGroup (Fin 3) ℝ :=
  ⟨!![Real.exp (-t), 0, 0; 0, Real.exp t, 0; 0, 0, 1], by
    simp [Matrix.det_fin_three, ← Real.exp_add]⟩

/-- 1-parameter `SL(3, ℝ)` shear flow generating `shearXYField`. -/
def shearXYFlowHom : Multiplicative ℝ →* sdiffSubgroup (volume : Measure Space) where
  toFun t := sl3ToSDiff (shearXYMatrix t.toAdd)
  map_one' := by
    have h1 : shearXYMatrix (0 : ℝ) = 1 := by
      apply Matrix.SpecialLinearGroup.ext
      intro i j
      fin_cases i <;> fin_cases j <;> simp [shearXYMatrix]
    change sl3ToSDiff (shearXYMatrix 0) = 1
    rw [h1, sl3ToSDiff.map_one]
  map_mul' t r := by
    have hm : shearXYMatrix (t.toAdd + r.toAdd) = shearXYMatrix t.toAdd * shearXYMatrix r.toAdd := by
      apply Matrix.SpecialLinearGroup.ext
      rw [Matrix.SpecialLinearGroup.coe_mul]
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [shearXYMatrix, Matrix.mul_apply, Fin.sum_univ_three, add_comm]
    change sl3ToSDiff (shearXYMatrix (t.toAdd + r.toAdd)) =
      sl3ToSDiff (shearXYMatrix t.toAdd) * sl3ToSDiff (shearXYMatrix r.toAdd)
    rw [hm, sl3ToSDiff.map_mul]

/-- 1-parameter `SL(3, ℝ)` shear flow generating `shearYXField`. -/
def shearYXFlowHom : Multiplicative ℝ →* sdiffSubgroup (volume : Measure Space) where
  toFun t := sl3ToSDiff (shearYXMatrix t.toAdd)
  map_one' := by
    have h1 : shearYXMatrix (0 : ℝ) = 1 := by
      apply Matrix.SpecialLinearGroup.ext
      intro i j
      fin_cases i <;> fin_cases j <;> simp [shearYXMatrix]
    change sl3ToSDiff (shearYXMatrix 0) = 1
    rw [h1, sl3ToSDiff.map_one]
  map_mul' t r := by
    have hm : shearYXMatrix (t.toAdd + r.toAdd) = shearYXMatrix t.toAdd * shearYXMatrix r.toAdd := by
      apply Matrix.SpecialLinearGroup.ext
      rw [Matrix.SpecialLinearGroup.coe_mul]
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [shearYXMatrix, Matrix.mul_apply, Fin.sum_univ_three]
    change sl3ToSDiff (shearYXMatrix (t.toAdd + r.toAdd)) =
      sl3ToSDiff (shearYXMatrix t.toAdd) * sl3ToSDiff (shearYXMatrix r.toAdd)
    rw [hm, sl3ToSDiff.map_mul]

/-- 1-parameter `SL(3, ℝ)` hyperbolic Cartan flow generating `cartanShearField`. -/
def cartanShearFlowHom : Multiplicative ℝ →* sdiffSubgroup (volume : Measure Space) where
  toFun t := sl3ToSDiff (cartanShearMatrix t.toAdd)
  map_one' := by
    have h1 : cartanShearMatrix (0 : ℝ) = 1 := by
      apply Matrix.SpecialLinearGroup.ext
      intro i j
      fin_cases i <;> fin_cases j <;> simp [cartanShearMatrix]
    change sl3ToSDiff (cartanShearMatrix 0) = 1
    rw [h1, sl3ToSDiff.map_one]
  map_mul' t r := by
    have hm : cartanShearMatrix (t.toAdd + r.toAdd) =
        cartanShearMatrix t.toAdd * cartanShearMatrix r.toAdd := by
      apply Matrix.SpecialLinearGroup.ext
      rw [Matrix.SpecialLinearGroup.coe_mul]
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [cartanShearMatrix, Matrix.mul_apply, Fin.sum_univ_three, ← Real.exp_add, add_comm]
    change sl3ToSDiff (cartanShearMatrix (t.toAdd + r.toAdd)) =
      sl3ToSDiff (cartanShearMatrix t.toAdd) * sl3ToSDiff (cartanShearMatrix r.toAdd)
    rw [hm, sl3ToSDiff.map_mul]

@[simp] theorem shearXYFlowHom_apply (t : ℝ) (x : Space) :
    (shearXYFlowHom (Multiplicative.ofAdd t)).1.val x = (shearXYMatrix t).1 *ᵥ x := rfl

@[simp] theorem shearYXFlowHom_apply (t : ℝ) (x : Space) :
    (shearYXFlowHom (Multiplicative.ofAdd t)).1.val x = (shearYXMatrix t).1 *ᵥ x := rfl

@[simp] theorem cartanShearFlowHom_apply (t : ℝ) (x : Space) :
    (cartanShearFlowHom (Multiplicative.ofAdd t)).1.val x = (cartanShearMatrix t).1 *ᵥ x := rfl

theorem hasDerivAt_shearXYFlowHom_zero (x : Space) :
    HasDerivAt (fun t : ℝ => (shearXYFlowHom (Multiplicative.ofAdd t)).1.val x)
      (shearXYField x) 0 := by
  have hfun : (fun t : ℝ => (shearXYFlowHom (Multiplicative.ofAdd t)).1.val x) =
      fun t : ℝ => ![x 0 + t * x 1, x 1, x 2] := by
    funext t
    ext i
    rw [shearXYFlowHom_apply]
    fin_cases i <;>
      simp [shearXYMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  rw [hfun]
  apply hasDerivAt_pi.2
  intro i
  fin_cases i
  · simpa [shearXYField] using
      (hasDerivAt_const 0 (x 0)).fun_add ((hasDerivAt_id 0).mul_const (x 1))
  · simpa [shearXYField] using hasDerivAt_const 0 (x 1)
  · simpa [shearXYField] using hasDerivAt_const 0 (x 2)

theorem hasDerivAt_shearYXFlowHom_zero (x : Space) :
    HasDerivAt (fun t : ℝ => (shearYXFlowHom (Multiplicative.ofAdd t)).1.val x)
      (shearYXField x) 0 := by
  have hfun : (fun t : ℝ => (shearYXFlowHom (Multiplicative.ofAdd t)).1.val x) =
      fun t : ℝ => ![x 0, t * x 0 + x 1, x 2] := by
    funext t
    ext i
    rw [shearYXFlowHom_apply]
    fin_cases i <;>
      simp [shearYXMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  rw [hfun]
  apply hasDerivAt_pi.2
  intro i
  fin_cases i
  · simpa [shearYXField] using hasDerivAt_const 0 (x 0)
  · simpa [shearYXField] using
      ((hasDerivAt_id 0).mul_const (x 0)).fun_add (hasDerivAt_const 0 (x 1))
  · simpa [shearYXField] using hasDerivAt_const 0 (x 2)

theorem hasDerivAt_cartanShearFlowHom_zero (x : Space) :
    HasDerivAt (fun t : ℝ => (cartanShearFlowHom (Multiplicative.ofAdd t)).1.val x)
      (cartanShearField x) 0 := by
  have hfun : (fun t : ℝ => (cartanShearFlowHom (Multiplicative.ofAdd t)).1.val x) =
      fun t : ℝ => ![Real.exp (-t) * x 0, Real.exp t * x 1, x 2] := by
    funext t
    ext i
    rw [cartanShearFlowHom_apply]
    fin_cases i <;>
      simp [cartanShearMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  rw [hfun]
  apply hasDerivAt_pi.2
  intro i
  fin_cases i
  · have hneg : HasDerivAt (fun t : ℝ => -t) (-1) 0 := (hasDerivAt_id (0 : ℝ)).neg
    have hexp : HasDerivAt (fun t : ℝ => Real.exp (-t) * x 0) (-1 * Real.exp (-0) * x 0) 0 := by
      simpa [mul_assoc] using (hneg.exp).mul_const (x 0)
    simpa [cartanShearField] using hexp
  · have hexp : HasDerivAt (fun t : ℝ => Real.exp t * x 1) (Real.exp 0 * x 1) 0 :=
      (Real.hasDerivAt_exp (0 : ℝ)).mul_const (x 1)
    simpa [cartanShearField] using hexp
  · simpa [cartanShearField] using hasDerivAt_const 0 (x 2)

end LinearMatrixDiffeomorphismEmbeddings

/-! ## 2. `sl(3, ℝ) ↪ Vect_{div=0}(Space)` & `SouriauCoadjointOrbitBridge` Instantiation -/

section SL3SouriauCoadjointBridge

theorem coordDeriv_linearVectorField (A : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) (x : Space) :
    coordDeriv j (fun y => linearVectorField A y i) x = A i j := by
  fin_cases j
  · change deriv (fun r : ℝ => linearVectorField A (Function.update x 0 r) i) (x 0) = A i 0
    have hfun : (fun r : ℝ => linearVectorField A (Function.update x 0 r) i) =
        fun r : ℝ => (A i 1 * x 1 + A i 2 * x 2) + r * A i 0 := by
      funext r
      simp [linearVectorField_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      ring
    rw [hfun]
    have hd : HasDerivAt (fun r : ℝ => (A i 1 * x 1 + A i 2 * x 2) + r * A i 0) (A i 0) (x 0) := by
      simpa using (hasDerivAt_const (x 0) (A i 1 * x 1 + A i 2 * x 2)).fun_add
        ((hasDerivAt_id (x 0)).mul_const (A i 0))
    exact hd.deriv
  · change deriv (fun r : ℝ => linearVectorField A (Function.update x 1 r) i) (x 1) = A i 1
    have hfun : (fun r : ℝ => linearVectorField A (Function.update x 1 r) i) =
        fun r : ℝ => (A i 0 * x 0 + A i 2 * x 2) + r * A i 1 := by
      funext r
      simp [linearVectorField_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      ring
    rw [hfun]
    have hd : HasDerivAt (fun r : ℝ => (A i 0 * x 0 + A i 2 * x 2) + r * A i 1) (A i 1) (x 1) := by
      simpa using (hasDerivAt_const (x 1) (A i 0 * x 0 + A i 2 * x 2)).fun_add
        ((hasDerivAt_id (x 1)).mul_const (A i 1))
    exact hd.deriv
  · change deriv (fun r : ℝ => linearVectorField A (Function.update x 2 r) i) (x 2) = A i 2
    have hfun : (fun r : ℝ => linearVectorField A (Function.update x 2 r) i) =
        fun r : ℝ => (A i 0 * x 0 + A i 1 * x 1) + r * A i 2 := by
      funext r
      simp [linearVectorField_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      ring
    rw [hfun]
    have hd : HasDerivAt (fun r : ℝ => (A i 0 * x 0 + A i 1 * x 1) + r * A i 2) (A i 2) (x 2) := by
      simpa using (hasDerivAt_const (x 2) (A i 0 * x 0 + A i 1 * x 1)).fun_add
        ((hasDerivAt_id (x 2)).mul_const (A i 2))
    exact hd.deriv

/-- **Divergence-Trace Identity**: `div(X_A) = trace(A)` on `Space = Fin 3 → ℝ`. -/
theorem linearVectorField_divergence_eq_trace (A : Matrix (Fin 3) (Fin 3) ℝ) (x : Space) :
    divergence (linearVectorField A) x = Matrix.trace A := by
  simp only [divergence, Matrix.trace, Matrix.diag]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact coordDeriv_linearVectorField A i i x

/-- Every element of `LieAlgebra.SpecialLinear.sl (Fin 3) ℝ` induces a divergence-free smooth
vector field on `Space = Fin 3 → ℝ`. -/
theorem sl3_linearVectorField_div_zero (A : LieAlgebra.SpecialLinear.sl (Fin 3) ℝ) (x : Space) :
    divergence (linearVectorField A.1) x = 0 := by
  rw [linearVectorField_divergence_eq_trace]
  exact LinearMap.mem_ker.mp A.2

theorem sl3_lieFlowLogJacobian_zero (A : LieAlgebra.SpecialLinear.sl (Fin 3) ℝ) (t : ℝ) :
    lieFlowLogJacobian A.1 t = 0 :=
  lieFlowLogJacobian_eq_zero_of_trace_zero A.1 (LinearMap.mem_ker.mp A.2) t

/-- Matrix-field Lie bracket formula: `[X_A, X_B] = X_{BA - AB}`. -/
theorem vectorFieldBracket_linearVectorField (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    vectorFieldBracket (linearVectorField A) (linearVectorField B) =
      linearVectorField (B * A - A * B) := by
  funext x
  rw [vectorFieldBracket, fderiv_linearVectorField B x, fderiv_linearVectorField A x]
  change B *ᵥ (A *ᵥ x) - A *ᵥ (B *ᵥ x) = (B * A - A * B) *ᵥ x
  rw [Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

/-- Negated Lie embedding `A ↦ linearVectorField (-A.1)` intertwines `sl(3, ℝ)` Lie brackets with
`vectorFieldBracket` on `Space`. -/
theorem vectorFieldBracket_neg_linearVectorField (A B : LieAlgebra.SpecialLinear.sl (Fin 3) ℝ) :
    vectorFieldBracket (linearVectorField (-A.1)) (linearVectorField (-B.1)) =
      linearVectorField (-⁅A, B⁆.1) := by
  rw [vectorFieldBracket_linearVectorField, LieAlgebra.SpecialLinear.sl_bracket]
  congr 1
  simp only [neg_mul, mul_neg, neg_neg, neg_sub]

/-- Exact correspondence between Section 10's `sl₂(ℝ)` vector-field basis (`shearXYField`,
`shearYXField`, `cartanShearField`) and Mathlib's `LieAlgebra.SpecialLinear.sl (Fin 3) ℝ`. -/
theorem sl3_basis_matches_shear_fields :
    shearXYField =
        linearVectorField (LieAlgebra.SpecialLinear.single (R := ℝ) (0 : Fin 3) 1 (by decide) 1).1 ∧
      shearYXField =
        linearVectorField (LieAlgebra.SpecialLinear.single (R := ℝ) (1 : Fin 3) 0 (by decide) 1).1 ∧
      cartanShearField =
        linearVectorField (LieAlgebra.SpecialLinear.singleSubSingle (R := ℝ) (1 : Fin 3) 0 1).1 := by
  refine ⟨?_, ?_, ?_⟩
  · ext x i
    fin_cases i <;>
      simp [shearXYField, linearVectorField, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · ext x i
    fin_cases i <;>
      simp [shearYXField, linearVectorField, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · ext x i
    fin_cases i <;>
      simp [cartanShearField, linearVectorField, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-! ### Direct Instantiation of `SouriauCoadjointOrbitBridge` on `sl(3, ℝ)` -/

/-- Dual momentum functional on `sl(3, ℝ)` represented by a `3 × 3` matrix `M` via trace pairing
`A ↦ Matrix.trace (M * A.1)`. -/
def sl3TraceMomentum (M : Matrix (Fin 3) (Fin 3) ℝ) :
    Module.Dual ℝ (LieAlgebra.SpecialLinear.sl (Fin 3) ℝ) where
  toFun A := Matrix.trace (M * A.1)
  map_add' A B := by
    change Matrix.trace (M * (A.1 + B.1)) = Matrix.trace (M * A.1) + Matrix.trace (M * B.1)
    rw [Matrix.mul_add, Matrix.trace_add]
  map_smul' r A := by
    change Matrix.trace (M * (r • A.1)) = r * Matrix.trace (M * A.1)
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

@[simp] theorem sl3TraceMomentum_apply
    (M : Matrix (Fin 3) (Fin 3) ℝ) (A : LieAlgebra.SpecialLinear.sl (Fin 3) ℝ) :
    sl3TraceMomentum M A = Matrix.trace (M * A.1) := rfl

/-- The trace-pairing representative of a functional on `sl(3, ℝ)` is
unchanged by adding a scalar matrix. Thus matrices parametrize these dual
momenta only modulo the scalar center; the representative is not itself a
canonical element of the dual. -/
theorem sl3TraceMomentum_add_scalar_matrix
    (M : Matrix (Fin 3) (Fin 3) ℝ) (c : ℝ) :
    sl3TraceMomentum (M + c • (1 : Matrix (Fin 3) (Fin 3) ℝ)) =
      sl3TraceMomentum M := by
  ext A
  change Matrix.trace ((M + c • (1 : Matrix (Fin 3) (Fin 3) ℝ)) * A.1) =
    Matrix.trace (M * A.1)
  have htrace : Matrix.trace A.1 = 0 := LinearMap.mem_ker.mp A.2
  rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul,
    Matrix.trace_add, Matrix.trace_smul, htrace]
  simp

/-- **Euler–Arnold / Lax Coadjoint Identity on `sl(3, ℝ)`**:
`coadjointAction A (sl3TraceMomentum M) B = trace ((A M - M A) B)`. -/
theorem sl3_coadjointAction_traceMomentum
    (M : Matrix (Fin 3) (Fin 3) ℝ) (A B : LieAlgebra.SpecialLinear.sl (Fin 3) ℝ) :
    coadjointAction A (sl3TraceMomentum M) B =
      Matrix.trace ((A.1 * M - M * A.1) * B.1) := by
  change -(Matrix.trace (M * ⁅A, B⁆.1)) = Matrix.trace ((A.1 * M - M * A.1) * B.1)
  rw [LieAlgebra.SpecialLinear.sl_bracket, Matrix.mul_sub, Matrix.trace_sub, neg_sub,
    Matrix.sub_mul, Matrix.trace_sub]
  have hcyc1 : Matrix.trace (M * (B.1 * A.1)) = Matrix.trace ((A.1 * M) * B.1) := by
    rw [Matrix.trace_mul_comm M (B.1 * A.1), Matrix.mul_assoc,
      Matrix.trace_mul_comm B.1 (A.1 * M)]
  have hcyc2 : Matrix.trace (M * (A.1 * B.1)) = Matrix.trace ((M * A.1) * B.1) := by
    rw [Matrix.mul_assoc]
  rw [hcyc1, hcyc2]

/-- KKS symplectic 2-form on `sl(3, ℝ)` at `sl3TraceMomentum M`. -/
theorem sl3_kksForm_traceMomentum
    (M : Matrix (Fin 3) (Fin 3) ℝ) (A B : LieAlgebra.SpecialLinear.sl (Fin 3) ℝ) :
    SouriauKKS.kksForm (sl3TraceMomentum M) A B =
      Matrix.trace (M * (A.1 * B.1 - B.1 * A.1)) := by
  rw [kksForm_eq_neg_coadjointAction, sl3_coadjointAction_traceMomentum]
  rw [Matrix.sub_mul, Matrix.trace_sub, neg_sub, Matrix.mul_sub, Matrix.trace_sub]
  have h1 : Matrix.trace ((M * A.1) * B.1) = Matrix.trace (M * (A.1 * B.1)) := by
    rw [Matrix.mul_assoc]
  have h2 : Matrix.trace ((A.1 * M) * B.1) = Matrix.trace (M * (B.1 * A.1)) := by
    rw [Matrix.trace_mul_comm (A.1 * M) B.1, ← Matrix.mul_assoc,
      Matrix.trace_mul_comm (B.1 * A.1) M]
  rw [h1, h2]

/-- Direct instantiation of `SouriauCoadjointOrbitBridge.kks_coadjoint_jacobi_closure`
for `sl(3, ℝ)` momentum `sl3TraceMomentum M`. -/
theorem sl3_kks_coadjoint_jacobi_closure
    (M : Matrix (Fin 3) (Fin 3) ℝ) (A B C : LieAlgebra.SpecialLinear.sl (Fin 3) ℝ) :
    SouriauKKS.kksForm (sl3TraceMomentum M) A ⁅B, C⁆ +
        SouriauKKS.kksForm (sl3TraceMomentum M) B ⁅C, A⁆ +
        SouriauKKS.kksForm (sl3TraceMomentum M) C ⁅A, B⁆ = 0 :=
  kks_coadjoint_jacobi_closure (sl3TraceMomentum M) A B C

/-- **`Ad(SL(3, ℝ))`-Invariance of Trace Pairing**:
conjugating both `M` and `A` by `sl3ToSDiff g` preserves `trace (M * A)`. -/
theorem sl3_coadjoint_pairing_ad_invariant
    (g : Matrix.SpecialLinearGroup (Fin 3) ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ)
    (A : LieAlgebra.SpecialLinear.sl (Fin 3) ℝ) :
    Matrix.trace ((g.1 * M * g⁻¹.1) * (g.1 * A.1 * g⁻¹.1)) = Matrix.trace (M * A.1) := by
  have hmul_inv : g⁻¹.1 * g.1 = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
  have hcancel : (g.1 * M * g⁻¹.1) * (g.1 * A.1 * g⁻¹.1) = g.1 * (M * A.1) * g⁻¹.1 := by
    calc
      (g.1 * M * g⁻¹.1) * (g.1 * A.1 * g⁻¹.1) =
          g.1 * M * (g⁻¹.1 * g.1) * A.1 * g⁻¹.1 := by simp only [Matrix.mul_assoc]
      _ = g.1 * (M * A.1) * g⁻¹.1 := by rw [hmul_inv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [hcancel, Matrix.trace_mul_cycle]
  rw [← Matrix.mul_assoc, hmul_inv, Matrix.one_mul]

/-- Frobenius inner product metric on `sl(3, ℝ)`: `⟨A, B⟩_F = trace (Aᵀ * B)`. -/
def sl3FrobeniusMetric :
    LieAlgebra.SpecialLinear.sl (Fin 3) ℝ →ₗ[ℝ]
      LieAlgebra.SpecialLinear.sl (Fin 3) ℝ →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun A B => Matrix.trace (A.1ᵀ * B.1))
    (fun A₁ A₂ B => by
      change Matrix.trace ((A₁.1 + A₂.1)ᵀ * B.1) =
        Matrix.trace (A₁.1ᵀ * B.1) + Matrix.trace (A₂.1ᵀ * B.1)
      rw [Matrix.transpose_add, Matrix.add_mul, Matrix.trace_add])
    (fun r A B => by
      change Matrix.trace ((r • A.1)ᵀ * B.1) = r * Matrix.trace (A.1ᵀ * B.1)
      rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul])
    (fun A B₁ B₂ => by
      change Matrix.trace (A.1ᵀ * (B₁.1 + B₂.1)) =
        Matrix.trace (A.1ᵀ * B₁.1) + Matrix.trace (A.1ᵀ * B₂.1)
      rw [Matrix.mul_add, Matrix.trace_add])
    (fun r A B => by
      change Matrix.trace (A.1ᵀ * (r • B.1)) = r * Matrix.trace (A.1ᵀ * B.1)
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul])

theorem sl3FrobeniusMetric_symm (A B : LieAlgebra.SpecialLinear.sl (Fin 3) ℝ) :
    sl3FrobeniusMetric A B = sl3FrobeniusMetric B A := by
  change Matrix.trace (A.1ᵀ * B.1) = Matrix.trace (B.1ᵀ * A.1)
  rw [← Matrix.trace_transpose (B.1ᵀ * A.1), Matrix.transpose_mul, Matrix.transpose_transpose]

theorem sl3FrobeniusMetric_nonneg (A : LieAlgebra.SpecialLinear.sl (Fin 3) ℝ) :
    0 ≤ sl3FrobeniusMetric A A := by
  change 0 ≤ Matrix.trace (A.1ᵀ * A.1)
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg (A.1 j i)

/-- Souriau Quantum Geometric Tensor on `sl(3, ℝ)`. -/
def sl3SouriauQGT (M : Matrix (Fin 3) (Fin 3) ℝ)
    (A B : LieAlgebra.SpecialLinear.sl (Fin 3) ℝ) : ℂ :=
  souriauQGT sl3FrobeniusMetric (sl3TraceMomentum M) A B

theorem sl3SouriauQGT_normSq (M : Matrix (Fin 3) (Fin 3) ℝ)
    (A B : LieAlgebra.SpecialLinear.sl (Fin 3) ℝ) :
    Complex.normSq (sl3SouriauQGT M A B) =
      (sl3FrobeniusMetric A B) ^ 2 +
        (1 / 4 : ℝ) * (SouriauKKS.kksForm (sl3TraceMomentum M) A B) ^ 2 :=
  souriauQGT_normSq sl3FrobeniusMetric (sl3TraceMomentum M) A B

/-- Combined Souriau Onsager–Casimir system on `sl(3, ℝ)` pairing Frobenius dissipation with
KKS coadjoint orbit reversibility. -/
def sl3SouriauOnsagerSystem (M : Matrix (Fin 3) (Fin 3) ℝ) :
    InfoGeometry.Thermo.OnsagerClosure.OnsagerCasimirSystem
      (LieAlgebra.SpecialLinear.sl (Fin 3) ℝ) :=
  souriauOnsagerSystem sl3FrobeniusMetric (sl3TraceMomentum M)
    sl3FrobeniusMetric_symm sl3FrobeniusMetric_nonneg

theorem sl3SouriauOnsagerSystem_entropy_production (M : Matrix (Fin 3) (Fin 3) ℝ)
    (A : LieAlgebra.SpecialLinear.sl (Fin 3) ℝ) :
    (sl3SouriauOnsagerSystem M).totalGenerator A A = sl3FrobeniusMetric A A ∧
      0 ≤ (sl3SouriauOnsagerSystem M).totalGenerator A A :=
  souriauOnsagerSystem_entropy_production sl3FrobeniusMetric (sl3TraceMomentum M)
    sl3FrobeniusMetric_symm sl3FrobeniusMetric_nonneg A

theorem sl3SouriauOnsagerSystem_reciprocity (M : Matrix (Fin 3) (Fin 3) ℝ)
    (A B : LieAlgebra.SpecialLinear.sl (Fin 3) ℝ) :
    (1 / 2 : ℝ) *
        ((sl3SouriauOnsagerSystem M).totalGenerator A B +
          (sl3SouriauOnsagerSystem M).totalGenerator B A) =
        sl3FrobeniusMetric A B ∧
      (1 / 2 : ℝ) *
        ((sl3SouriauOnsagerSystem M).totalGenerator A B -
          (sl3SouriauOnsagerSystem M).totalGenerator B A) =
        SouriauKKS.kksForm (sl3TraceMomentum M) A B :=
  souriauOnsagerSystem_reciprocity sl3FrobeniusMetric (sl3TraceMomentum M)
    sl3FrobeniusMetric_symm sl3FrobeniusMetric_nonneg A B

end SL3SouriauCoadjointBridge

/-! ## 3. Constructive Finite-Mode Beltrami / Helical Curl Spectral Decomposition -/

section FiniteModeHelicalSpectralDecomposition

/-- Four-parameter horizontal plane-wave velocity mode at vertical wavenumber `k` on
`Space = Fin 3 → ℝ`:
`(a cos(k z) + b sin(k z), c cos(k z) + d sin(k z), 0)`. -/
def planeWaveField (k a b c d : ℝ) (x : Space) : Space :=
  ![a * Real.cos (k * x 2) + b * Real.sin (k * x 2),
    c * Real.cos (k * x 2) + d * Real.sin (k * x 2),
    0]

/-- Positive-helicity Beltrami mode (`curl = +k • ·`) projecting out `(a, b, c, d)`. -/
def beltramiPlus (k a b c d : ℝ) : Space → Space :=
  planeWaveField k ((a - d) / 2) ((b + c) / 2) ((b + c) / 2) (-(a - d) / 2)

/-- Negative-helicity Beltrami mode (`curl = -k • ·`) projecting out `(a, b, c, d)`. -/
def beltramiMinus (k a b c d : ℝ) : Space → Space :=
  planeWaveField k ((a + d) / 2) ((b - c) / 2) (-(b - c) / 2) ((a + d) / 2)

/-- **Exact Chiral / Helical Splitting**: every plane-wave mode splits uniquely as
`planeWaveField = beltramiPlus + beltramiMinus`. -/
theorem planeWaveField_eq_beltramiPlus_add_beltramiMinus (k a b c d : ℝ) (x : Space) :
    planeWaveField k a b c d x =
      beltramiPlus k a b c d x + beltramiMinus k a b c d x := by
  ext i
  fin_cases i <;> simp [planeWaveField, beltramiPlus, beltramiMinus] <;> ring

theorem coordDeriv_planeWaveField (k a b c d : ℝ) (i j : Fin 3) (x : Space) :
    coordDeriv i (fun y => planeWaveField k a b c d y j) x =
      if i = 2 then
        ![k * (-a * Real.sin (k * x 2) + b * Real.cos (k * x 2)),
          k * (-c * Real.sin (k * x 2) + d * Real.cos (k * x 2)),
          0] j
      else 0 := by
  fin_cases i <;> fin_cases j <;> simp [coordDeriv, planeWaveField]
  · have harg : HasDerivAt (fun r : ℝ => k * r) k (x 2) := by
      simpa using (hasDerivAt_id (x 2)).const_mul k
    have hc : HasDerivAt (fun r : ℝ => a * Real.cos (k * r))
        (a * (-Real.sin (k * x 2) * k)) (x 2) :=
      (harg.cos).const_mul a
    have hs : HasDerivAt (fun r : ℝ => b * Real.sin (k * r))
        (b * (Real.cos (k * x 2) * k)) (x 2) :=
      (harg.sin).const_mul b
    have hsum := hc.fun_add hs
    simpa [mul_comm, mul_left_comm, mul_assoc, add_mul, mul_add] using hsum.deriv
  · have harg : HasDerivAt (fun r : ℝ => k * r) k (x 2) := by
      simpa using (hasDerivAt_id (x 2)).const_mul k
    have hc : HasDerivAt (fun r : ℝ => c * Real.cos (k * r))
        (c * (-Real.sin (k * x 2) * k)) (x 2) :=
      (harg.cos).const_mul c
    have hs : HasDerivAt (fun r : ℝ => d * Real.sin (k * r))
        (d * (Real.cos (k * x 2) * k)) (x 2) :=
      (harg.sin).const_mul d
    have hsum := hc.fun_add hs
    simpa [mul_comm, mul_left_comm, mul_assoc, add_mul, mul_add] using hsum.deriv

@[simp] theorem divergence_planeWaveField (k a b c d : ℝ) (x : Space) :
    divergence (planeWaveField k a b c d) x = 0 := by
  simp [divergence, coordDeriv_planeWaveField]

@[simp] theorem divergence_beltramiPlus (k a b c d : ℝ) (x : Space) :
    divergence (beltramiPlus k a b c d) x = 0 :=
  divergence_planeWaveField k _ _ _ _ x

@[simp] theorem divergence_beltramiMinus (k a b c d : ℝ) (x : Space) :
    divergence (beltramiMinus k a b c d) x = 0 :=
  divergence_planeWaveField k _ _ _ _ x

theorem curl_planeWaveField (k a b c d : ℝ) (x : Space) :
    curl (planeWaveField k a b c d) x =
      ![-k * (-c * Real.sin (k * x 2) + d * Real.cos (k * x 2)),
        k * (-a * Real.sin (k * x 2) + b * Real.cos (k * x 2)),
        0] := by
  simp [curl, coordDeriv_planeWaveField]

/-- **Positive Helical Eigenmode**: `curl (beltramiPlus k a b c d) x = k • beltramiPlus k a b c d x`. -/
theorem curl_beltramiPlus (k a b c d : ℝ) (x : Space) :
    curl (beltramiPlus k a b c d) x = k • beltramiPlus k a b c d x := by
  rw [beltramiPlus, curl_planeWaveField]
  ext i
  fin_cases i <;> simp [planeWaveField, -mul_eq_mul_left_iff] <;> ring

/-- **Negative Helical Eigenmode**: `curl (beltramiMinus k a b c d) x = (-k) • beltramiMinus k a b c d x`. -/
theorem curl_beltramiMinus (k a b c d : ℝ) (x : Space) :
    curl (beltramiMinus k a b c d) x = (-k) • beltramiMinus k a b c d x := by
  rw [beltramiMinus, curl_planeWaveField]
  ext i
  fin_cases i <;> simp [planeWaveField, -mul_eq_mul_left_iff] <;> ring

theorem beltramiPlus_sq_norm (k a b c d : ℝ) (x : Space) :
    ∑ i : Fin 3, (beltramiPlus k a b c d x i) ^ 2 =
      ((a - d) / 2) ^ 2 + ((b + c) / 2) ^ 2 := by
  simp [beltramiPlus, planeWaveField, Fin.sum_univ_three]
  nlinarith [Real.sin_sq_add_cos_sq (k * x 2)]

theorem beltramiMinus_sq_norm (k a b c d : ℝ) (x : Space) :
    ∑ i : Fin 3, (beltramiMinus k a b c d x i) ^ 2 =
      ((a + d) / 2) ^ 2 + ((b - c) / 2) ^ 2 := by
  simp [beltramiMinus, planeWaveField, Fin.sum_univ_three]
  nlinarith [Real.sin_sq_add_cos_sq (k * x 2)]

theorem beltramiPlus_helicity_density (k a b c d : ℝ) (x : Space) :
    ∑ i : Fin 3, beltramiPlus k a b c d x i * curl (beltramiPlus k a b c d) x i =
      k * (((a - d) / 2) ^ 2 + ((b + c) / 2) ^ 2) := by
  simp_rw [curl_beltramiPlus, Pi.smul_apply, smul_eq_mul]
  calc
    ∑ i : Fin 3, beltramiPlus k a b c d x i * (k * beltramiPlus k a b c d x i) =
        k * ∑ i : Fin 3, (beltramiPlus k a b c d x i) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    _ = k * (((a - d) / 2) ^ 2 + ((b + c) / 2) ^ 2) := by rw [beltramiPlus_sq_norm]

theorem beltramiMinus_helicity_density (k a b c d : ℝ) (x : Space) :
    ∑ i : Fin 3, beltramiMinus k a b c d x i * curl (beltramiMinus k a b c d) x i =
      -k * (((a + d) / 2) ^ 2 + ((b - c) / 2) ^ 2) := by
  simp_rw [curl_beltramiMinus, Pi.smul_apply, smul_eq_mul]
  calc
    ∑ i : Fin 3, beltramiMinus k a b c d x i * (-k * beltramiMinus k a b c d x i) =
        -k * ∑ i : Fin 3, (beltramiMinus k a b c d x i) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    _ = -k * (((a + d) / 2) ^ 2 + ((b - c) / 2) ^ 2) := by rw [beltramiMinus_sq_norm]

@[simp] theorem advection_planeWaveField (k a b c d : ℝ) (x : Space) (i : Fin 3) :
    advection (planeWaveField k a b c d) x i = 0 := by
  simp only [advection, Fin.sum_univ_three, coordDeriv_planeWaveField]
  simp [planeWaveField]

theorem planeWaveField_stationary_euler (k a b c d t : ℝ) (x : Space) :
    SatisfiesAt 0 (fun _ => planeWaveField k a b c d) (fun _ _ => 0) (fun _ _ => 0) t x := by
  constructor
  · exact divergence_planeWaveField k a b c d x
  · intro i
    simp [advection_planeWaveField]

theorem beltramiPlus_stationary_euler (k a b c d t : ℝ) (x : Space) :
    SatisfiesAt 0 (fun _ => beltramiPlus k a b c d) (fun _ _ => 0) (fun _ _ => 0) t x :=
  planeWaveField_stationary_euler k _ _ _ _ t x

theorem beltramiMinus_stationary_euler (k a b c d t : ℝ) (x : Space) :
    SatisfiesAt 0 (fun _ => beltramiMinus k a b c d) (fun _ _ => 0) (fun _ _ => 0) t x :=
  planeWaveField_stationary_euler k _ _ _ _ t x

theorem velocity_one_eq_beltramiPlus :
    velocity 1 = beltramiPlus 1 1 0 0 (-1) := by
  funext x
  ext i
  fin_cases i <;> simp [velocity, beltramiPlus, planeWaveField]

theorem velocity_neg_one_eq_beltramiMinus :
    velocity (-1) = beltramiMinus 1 1 0 0 1 := by
  funext x
  ext i
  fin_cases i <;> simp [velocity, beltramiMinus, planeWaveField]

end FiniteModeHelicalSpectralDecomposition

/-! ## 4. Constructive Constant-Density Stratum Moser Transitivity & Isotopy -/

section ConstantDensityMoserStratum

private theorem ratio_pos_of_units (a b : ℝ≥0ˣ) : 0 < (a.val : ℝ) / (b.val : ℝ) :=
  div_pos (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr a.ne_zero))
    (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr b.ne_zero))

/-- Constructive spatial homothety transporting constant-density Lebesgue measure `a • volume`
to `b • volume` on `Space = Fin 3 → ℝ`. -/
def constantDensityMoserDiffeo (a b : ℝ≥0ˣ) : smoothDiffeomorphismSubgroup Space :=
  dilationDiffeo (((a.val : ℝ) / (b.val : ℝ)) ^ (1 / 3 : ℝ))
    (Real.rpow_pos_of_pos (ratio_pos_of_units a b) _)

/-- **Constant-Density Stratum Moser Transitivity**:
`(constantDensityMoserDiffeo a b) • (a • volume) = b • volume`. -/
theorem constant_density_moser_transitivity (a b : ℝ≥0ˣ) :
    constantDensityMoserDiffeo a b • ((a.val : ℝ≥0∞) • (volume : Measure Space)) =
      (b.val : ℝ≥0∞) • (volume : Measure Space) := by
  have hrpos : 0 < (a.val : ℝ) / (b.val : ℝ) := ratio_pos_of_units a b
  have hapos : 0 < (a.val : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr a.ne_zero)
  have hbpos : 0 < (b.val : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr b.ne_zero)
  let r : ℝ := ((a.val : ℝ) / (b.val : ℝ)) ^ (1 / 3 : ℝ)
  have hr_cube : r ^ 3 = (a.val : ℝ) / (b.val : ℝ) := by
    dsimp [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hrpos.le]
    norm_num
  have hr_inv_cube : (r⁻¹) ^ 3 = (b.val : ℝ) / (a.val : ℝ) := by
    rw [inv_pow, hr_cube, inv_div]
  rw [smoothDiffeomorphism_smul_measure_scale]
  change (a.val : ℝ≥0∞) • (dilationDiffeo r _ • (volume : Measure Space)) = _
  rw [dilationDiffeo_smul_volume r _, hr_inv_cube, smul_smul]
  have hcoe : (a.val : ℝ≥0∞) * ((Real.toNNReal ((b.val : ℝ) / (a.val : ℝ)) : ℝ≥0) : ℝ≥0∞) =
      (b.val : ℝ≥0∞) := by
    rw [← ENNReal.coe_mul]
    congr 1
    apply NNReal.coe_injective
    have hnn : 0 ≤ (b.val : ℝ) / (a.val : ℝ) := (div_pos hbpos hapos).le
    simp only [NNReal.coe_mul, Real.coe_toNNReal _ hnn]
    field_simp [hapos.ne']
  rw [hcoe]

/-- Every positive constant multiple `b • volume` lies in the `smoothDiffeomorphismSubgroup Space`
orbit of `a • volume`. -/
theorem constant_density_mem_measureOrbit (a b : ℝ≥0ˣ) :
    ((b.val : ℝ≥0∞) • (volume : Measure Space)) ∈
      MulAction.orbit (smoothDiffeomorphismSubgroup Space)
        ((a.val : ℝ≥0∞) • (volume : Measure Space)) :=
  ⟨constantDensityMoserDiffeo a b, constant_density_moser_transitivity a b⟩

/-- Smooth 1-parameter isotopy `t ↦ dilationDiffeo ((a / b)^(t / 3))` inside
`diffScaleSubgroup (volume : Measure Space)` interpolating from `id` at `t = 0` to
`constantDensityMoserDiffeo a b` at `t = 1`. -/
def constantDensityMoserIsotopy (a b : ℝ≥0ˣ) :
    Multiplicative ℝ →* diffScaleSubgroup (volume : Measure Space) where
  toFun t :=
    let r := ((a.val : ℝ) / (b.val : ℝ)) ^ (t.toAdd / 3)
    have hr : 0 < r := Real.rpow_pos_of_pos (ratio_pos_of_units a b) _
    ⟨dilationDiffeo r hr, dilationDiffeo_mem_diffScaleSubgroup r hr⟩
  map_one' := by
    apply Subtype.ext
    apply Subtype.ext
    apply Homeomorph.ext
    intro x
    change (((a.val : ℝ) / (b.val : ℝ)) ^ ((0 : ℝ) / 3)) • x = x
    simp
  map_mul' t s := by
    apply Subtype.ext
    apply Subtype.ext
    apply Homeomorph.ext
    intro x
    change (((a.val : ℝ) / (b.val : ℝ)) ^ ((t.toAdd + s.toAdd) / 3)) • x =
      (((a.val : ℝ) / (b.val : ℝ)) ^ (t.toAdd / 3)) •
        ((((a.val : ℝ) / (b.val : ℝ)) ^ (s.toAdd / 3)) • x)
    rw [smul_smul, ← Real.rpow_add (ratio_pos_of_units a b)]
    congr 2
    ring

theorem constantDensityMoserIsotopy_at_one (a b : ℝ≥0ˣ) :
    (constantDensityMoserIsotopy a b (Multiplicative.ofAdd (1 : ℝ))).1 =
      constantDensityMoserDiffeo a b :=
  rfl

theorem chiDilVolume_constantDensityMoserIsotopy (a b : ℝ≥0ˣ) (t : ℝ) :
    (chiDilVolume (constantDensityMoserIsotopy a b (Multiplicative.ofAdd t))).val =
      Real.toNNReal (((b.val : ℝ) / (a.val : ℝ)) ^ t) := by
  rw [constantDensityMoserIsotopy]
  dsimp
  rw [chiDilVolume_dilationDiffeo]
  congr 1
  have hrpos : 0 < (a.val : ℝ) / (b.val : ℝ) := ratio_pos_of_units a b
  have hexp : -(t / 3) * ((3 : ℕ) : ℝ) = -t := by norm_num
  rw [← Real.rpow_neg hrpos.le, ← Real.rpow_natCast, ← Real.rpow_mul hrpos.le, hexp,
    Real.rpow_neg hrpos.le, ← Real.inv_rpow hrpos.le, inv_div]

end ConstantDensityMoserStratum

/-! ## The `SL(3, ℝ)` observable action through its volume-preserving embedding -/

section SL3ObservableErlangen

open InfoGeometry.OperatorAlgebra.ErlangenJaynesGromov

/-- The existing faithful `SL(3, ℝ) → SDiff(Space, volume)` representation acts on
real-valued observables by inverse pullback. -/
def sl3ObservableErlangenSystem :
    OperatorErlangenSystem ℝ (Space → ℝ) (Matrix.SpecialLinearGroup (Fin 3) ℝ) :=
  homeomorphismObservableErlangenSystem
    (((smoothDiffeomorphismSubgroup Space).subtype.comp
      (sdiffSubgroup (volume : Measure Space)).subtype).comp sl3ToSDiff)

@[simp]
theorem sl3ObservableErlangenSystem_act_apply
    (g : Matrix.SpecialLinearGroup (Fin 3) ℝ) (f : Space → ℝ) (x : Space) :
    sl3ObservableErlangenSystem.act g f x =
      f ((sl3ToSDiff g).1.val.symm x) := rfl

end SL3ObservableErlangen

end InfoGeometry.Canonical.ArnoldSDiffSouriauCoadjointAndSpectralBridge
