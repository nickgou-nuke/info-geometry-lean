/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.OneillMetricReduction
import InfoGeometry.Canonical.ProjectorChernWeilBianchi
import InfoGeometry.Canonical.SynthesisProjectorCurvature

/-!
# O'Neill Peirce Curvature

Relates O'Neill horizontal sectional curvature reduction to the Grassmannian Peirce projector
curvature and Maurer-Cartan compression defect.
-/

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Canonical.OneillPeirceCurvature
open InfoGeometry.Canonical.CoarseGrainedOrbitFibration InfoGeometry.Canonical.OneillMetricReduction
open InfoGeometry.Canonical.SynthesisProjectorCurvature

variable {E : Type*} [LieRing E] [Module ℝ E] [LieAlgebra ℝ E]
variable {B : LinearMap.BilinForm ℝ E} {C : OrthogonalCoarseGraining B}
variable (R : Reduction B C)
include R

/-- The native endomorphism-algebra Grassmannian curvature for the
connection generators and the synthesis/compression projector. -/
def grassmannCurvature (x y : E) : Module.End ℝ E :=
  projectorCurvature C.P (R.D x) (R.D y)

theorem projection_idempotent : C.P*C.P=C.P := by
  ext u
  exact C.idempotent u

/-- Operator block (Q D_x P): the A-tensor on horizontal inputs. -/
def secondFundamental (x : E) : Module.End ℝ E :=
  (1-C.P)*R.D x*C.P

theorem secondFundamental_apply (x u : E) :
    secondFundamental R x u=R.A x (C.P u) := rfl

theorem grassmann_action (x y u : E) :
    grassmannCurvature R x y u =
      C.P (R.D y (R.A x (C.P u)))-
      C.P (R.D x (R.A y (C.P u))) := by
  unfold grassmannCurvature
  rw [projector_curvature_peirce _ _ _ (projection_idempotent (R := R))]
  rfl

/-- Metric skew-adjointness converts Peirce curvature to the alternating
Gram form of the second fundamental blocks. -/
theorem grassmann_pair (x y u v : E) (hu : C.P u=u) (hv : C.P v=v) :
    B (grassmannCurvature R x y u) v =
    B (R.A y u) (R.A x v)-B (R.A x u) (R.A y v) := by
  rw [grassmann_action R x y u,hu,map_sub,LinearMap.sub_apply,
    R.pair_horizontal _ _ hv,R.pair_horizontal _ _ hv]
  have h1 := R.metric y (R.A x u) v
  have h2 := R.metric x (R.A y u) v
  rw [← R.vertical_pair (R.A x u) (R.D y v) (R.A_vertical x u)] at h1
  rw [← R.vertical_pair (R.A y u) (R.D x v) (R.A_vertical y u)] at h2
  change B (R.D y (R.A x u)) v+B (R.A x u) (R.A y v)=0 at h1
  change B (R.D x (R.A y u)) v+B (R.A y u) (R.A x v)=0 at h2
  rw [eq_neg_of_add_eq_zero_left h2, eq_neg_of_add_eq_zero_left h1]
  abel

theorem grassmann_sectional (x y : E) (hx : C.P x=x) (hy : C.P y=y) :
    B (grassmannCurvature R x y y) x=B (R.A x y) (R.A x y) := by
  rw [grassmann_pair R x y y x hy hx,R.A_self y hy,R.A_self x hx,
    R.A_skew x y hx hy,map_neg]
  simp

/-- Exact factor-three comparison, not an identification of all bundle
curvature components with all Riemannian curvature components. -/
theorem oneill_peirce_reduction_correspondence (x y : E)
    (hx : C.P x=x) (hy : C.P y=y) :
    B (R.horizontalCurvature x y y) x =
      B (R.fullCurvature x y y) x+3*B (grassmannCurvature R x y y) x := by
  rw [grassmann_sectional R x y hx hy,R.oneill_sectional x y hx hy]

theorem grassmann_sectional_nonneg (x y : E) (hx : C.P x=x) (hy : C.P y=y) :
    0 ≤ B (grassmannCurvature R x y y) x := by
  rw [grassmann_sectional R x y hx hy]
  by_cases h : R.A x y=0
  · simp [h]
  · exact (R.positive _ h).le

/-- The projected Maurer--Cartan compression defect for actual
connection generators. The full connection need not be flat. -/
theorem grassmann_compression_defect (x y : E) :
    grassmannCurvature R x y =
      comm (C.P*R.D x*C.P) (C.P*R.D y*C.P) -
        C.P*comm (R.D x) (R.D y)*C.P :=
  curvature_is_compression_defect C.P (R.D x) (R.D y) (projection_idempotent (R := R))

/-! ### Section 2: Vertical Peirce Blocks and Full Gauss-Codazzi-Ricci Correspondence -/

omit R in
theorem vertical_projection_idempotent :
    (1 - C.P : Module.End ℝ E) * (1 - C.P) = 1 - C.P := by
  have hP : C.P * C.P = C.P := by
    ext u
    exact C.idempotent u
  calc
    (1 - C.P) * (1 - C.P) = 1 - C.P - C.P + C.P * C.P := by noncomm_ring
    _ = 1 - C.P := by
      rw [hP]
      abel

/-- Vertical second fundamental operator block `P D_u (1 - P)`: agrees with `R.T u v`
on vertical inputs `u, v`. -/
def verticalSecondFundamental (u : E) : Module.End ℝ E :=
  C.P * R.D u * (1 - C.P)

theorem verticalSecondFundamental_apply (u v : E)
    (hu : C.P u = 0) (hv : C.P v = 0) :
    verticalSecondFundamental R u v = R.T u v := by
  have h1 : (1 - C.P : Module.End ℝ E) v = v := by
    simp [hv]
  change C.P (R.D u ((1 - C.P : Module.End ℝ E) v)) = R.T u v
  rw [h1, (R.T_horizontal_of_vertical u v hu hv).1]

/-- Full Peirce shape operator `P D_{Vu} (1 - P) + (1 - P) D_{Vu} P` realizing `R.T u`
on all of `E`. -/
def verticalShapeOperator (u : E) : Module.End ℝ E :=
  C.P * R.D (C.vertical u) * (1 - C.P) + (1 - C.P) * R.D (C.vertical u) * C.P

theorem verticalShapeOperator_apply (u v : E) :
    verticalShapeOperator R u v = R.T u v := by
  rfl

/-- Full Peirce integrability operator `(1 - P) D_{Pu} P + P D_{Pu} (1 - P)` realizing
`R.A_op x` on all of `E`. -/
def fullATensorOp (x : E) : Module.End ℝ E :=
  (1 - C.P) * R.D (C.P x) * C.P + C.P * R.D (C.P x) * (1 - C.P)

theorem fullATensorOp_apply (x y : E) :
    fullATensorOp R x y = R.A_op x y := by
  rfl

/-- Vertical-complement Grassmannian curvature `projectorCurvature (1 - C.P) (D u) (D v)`
for the complementary projection `1 - C.P`. -/
def verticalGrassmannCurvature (u v : E) : Module.End ℝ E :=
  projectorCurvature (1 - C.P) (R.D u) (R.D v)

theorem verticalGrassmann_action (u v w : E) :
    verticalGrassmannCurvature R u v w =
      C.vertical (R.D v (C.P (R.D u (C.vertical w)))) -
        C.vertical (R.D u (C.P (R.D v (C.vertical w)))) := by
  unfold verticalGrassmannCurvature
  rw [projector_curvature_peirce _ _ _ (vertical_projection_idempotent (C := C))]
  have hQ : (1 - (1 - C.P) : Module.End ℝ E) = C.P := sub_sub_cancel 1 C.P
  rw [hQ]
  rfl

theorem verticalGrassmann_pair (u v w z : E)
    (hu : C.P u = 0) (hv : C.P v = 0) (hw : C.P w = 0) (hz : C.P z = 0) :
    B (verticalGrassmannCurvature R u v w) z =
      B (R.T v w) (R.T u z) - B (R.T u w) (R.T v z) := by
  have hvw : C.vertical w = w := by simp [OrthogonalCoarseGraining.vertical, hw]
  have hTuw : C.P (R.D u w) = R.T u w := (R.T_horizontal_of_vertical u w hu hw).1.symm
  have hTvw : C.P (R.D v w) = R.T v w := (R.T_horizontal_of_vertical v w hv hw).1.symm
  rw [verticalGrassmann_action R u v w, hvw, hTuw, hTvw, map_sub, LinearMap.sub_apply,
    R.pair_vertical _ z hz, R.pair_vertical _ z hz]
  have h1 := R.metric v (R.T u w) z
  have h2 := R.metric u (R.T v w) z
  have hTuz : B (R.T u w) (R.D v z) = B (R.T u w) (R.T v z) := by
    calc
      B (R.T u w) (R.D v z)
          = B (C.P (R.T u w)) (R.D v z) := by
            rw [(R.T_horizontal_of_vertical u w hu hw).2]
      _ = B (R.T u w) (C.P (R.D v z)) := C.selfAdjoint _ _
      _ = B (R.T u w) (R.T v z) := by
            rw [(R.T_horizontal_of_vertical v z hv hz).1]
  have hTvz : B (R.T v w) (R.D u z) = B (R.T v w) (R.T u z) := by
    calc
      B (R.T v w) (R.D u z)
          = B (C.P (R.T v w)) (R.D u z) := by
            rw [(R.T_horizontal_of_vertical v w hv hw).2]
      _ = B (R.T v w) (C.P (R.D u z)) := C.selfAdjoint _ _
      _ = B (R.T v w) (R.T u z) := by
            rw [(R.T_horizontal_of_vertical u z hu hz).1]
  rw [hTuz] at h1
  rw [hTvz] at h2
  rw [eq_neg_of_add_eq_zero_left h1, eq_neg_of_add_eq_zero_left h2]
  abel

theorem oneill_peirce_gauss_vertical_full (u v w z : E)
    (hu : C.P u = 0) (hv : C.P v = 0) (hw : C.P w = 0) (hz : C.P z = 0) :
    B (R.verticalCurvature u v w) z =
      B (R.fullCurvature u v w) z + B (verticalGrassmannCurvature R u v w) z := by
  rw [R.oneill_gauss_vertical_full u v w z hu hv hw hz,
    verticalGrassmann_pair R u v w z hu hv hw hz]
  abel

theorem oneill_peirce_gauss_vertical (u v : E) (hu : C.P u = 0) (hv : C.P v = 0) :
    B (R.verticalCurvature u v v) u =
      B (R.fullCurvature u v v) u + B (verticalGrassmannCurvature R u v v) u :=
  oneill_peirce_gauss_vertical_full R u v v u hu hv hv hu

theorem oneill_peirce_gauss_horizontal_full (x y z w : E)
    (hx : C.P x = x) (hy : C.P y = y) (hz : C.P z = z) (hw : C.P w = w) :
    B (R.horizontalCurvature x y z) w =
      B (R.fullCurvature x y z) w -
        2 * B (secondFundamental R x y) (secondFundamental R z w) +
        B (grassmannCurvature R x y z) w := by
  rw [R.oneill_gauss_horizontal_full x y z w hx hy hz hw,
    grassmann_pair R x y z w hz hw,
    secondFundamental_apply, secondFundamental_apply, hy, hw]
  abel

theorem oneill_peirce_codazzi_vertical (u v w x : E)
    (hu : C.P u = 0) (hv : C.P v = 0) (hw : C.P w = 0) (hx : C.P x = x) :
    B (R.fullCurvature u v w) x =
      B (R.covDeriv u (fun a b => verticalShapeOperator R a b) v w -
        R.covDeriv v (fun a b => verticalShapeOperator R a b) u w) x := by
  have hT : (fun a b => verticalShapeOperator R a b) = R.T := by
    funext a b
    exact verticalShapeOperator_apply R a b
  rw [hT]
  exact R.oneill_codazzi_vertical u v w x hu hv hw hx

theorem oneill_peirce_codazzi_horizontal (x y z u : E)
    (hx : C.P x = x) (hy : C.P y = y) (hz : C.P z = z) (hu : C.P u = 0) :
    B (R.fullCurvature x y z) u =
      -B (R.covDeriv z (fun a b => fullATensorOp R a b) x y) u -
        B (secondFundamental R x y) (verticalShapeOperator R u z) +
        B (secondFundamental R y z) (verticalShapeOperator R u x) +
        B (secondFundamental R z x) (verticalShapeOperator R u y) := by
  have hA : (fun a b => fullATensorOp R a b) = R.A_op := by
    funext a b
    exact fullATensorOp_apply R a b
  rw [hA, secondFundamental_apply, secondFundamental_apply, secondFundamental_apply,
    hy, hz, hx, verticalShapeOperator_apply, verticalShapeOperator_apply,
    verticalShapeOperator_apply]
  exact R.oneill_codazzi_horizontal x y z u hx hy hz hu

theorem oneill_peirce_ricci (x y u v : E)
    (hx : C.P x = x) (hy : C.P y = y) (hu : C.P u = 0) (hv : C.P v = 0) :
    B (R.fullCurvature x u y) v =
      B (R.covDeriv x (fun a b => verticalShapeOperator R a b) u y -
        R.covDeriv u (fun a b => fullATensorOp R a b) x y) v -
        B (fullATensorOp R x u) (fullATensorOp R y v) +
        B (verticalShapeOperator R u x) (verticalShapeOperator R v y) := by
  have hT : (fun a b => verticalShapeOperator R a b) = R.T := by
    funext a b
    exact verticalShapeOperator_apply R a b
  have hA : (fun a b => fullATensorOp R a b) = R.A_op := by
    funext a b
    exact fullATensorOp_apply R a b
  rw [hT, hA, fullATensorOp_apply, fullATensorOp_apply,
    verticalShapeOperator_apply, verticalShapeOperator_apply]
  exact R.oneill_ricci x y u v hx hy hu hv

end InfoGeometry.Canonical.OneillPeirceCurvature

namespace InfoGeometry.Canonical.OneillPeirceCurvature
open InfoGeometry.Canonical.CoarseGrainedOrbitFibration InfoGeometry.Canonical.OneillMetricReduction

/-- Concrete Peirce-block witness on `solvableReduction` (`SolvableFiberLie`). -/
theorem solvableFiber_peirce_witness :
    verticalShapeOperator solvableReduction SolvableFiberLie.e2 SolvableFiberLie.e2 =
      SolvableFiberLie.e0 ∧
    verticalShapeOperator solvableReduction SolvableFiberLie.e2 SolvableFiberLie.e0 =
      -SolvableFiberLie.e2 ∧
    solvableBilin
        (solvableReduction.verticalCurvature SolvableFiberLie.e1 SolvableFiberLie.e2
          SolvableFiberLie.e2) SolvableFiberLie.e1 =
      solvableBilin
          (solvableReduction.fullCurvature SolvableFiberLie.e1 SolvableFiberLie.e2
            SolvableFiberLie.e2) SolvableFiberLie.e1 +
        solvableBilin
          (verticalGrassmannCurvature solvableReduction SolvableFiberLie.e1
            SolvableFiberLie.e2 SolvableFiberLie.e2) SolvableFiberLie.e1 ∧
    solvableBilin
        (verticalGrassmannCurvature solvableReduction SolvableFiberLie.e1
          SolvableFiberLie.e2 SolvableFiberLie.e2) SolvableFiberLie.e1 = 0 ∧
    solvableBilin
        (solvableReduction.verticalCurvature SolvableFiberLie.e1 SolvableFiberLie.e2
          SolvableFiberLie.e2) SolvableFiberLie.e1 = -1 := by
  have hw := solvableFiber_nonflat_witness
  have he1 : solvableCoarseGraining.P SolvableFiberLie.e1 = 0 := by
    ext i
    fin_cases i <;> rfl
  have he2 : solvableCoarseGraining.P SolvableFiberLie.e2 = 0 := by
    ext i
    fin_cases i <;> rfl
  have hgauss := oneill_peirce_gauss_vertical solvableReduction
    SolvableFiberLie.e1 SolvableFiberLie.e2 he1 he2
  have hvg : solvableBilin
      (verticalGrassmannCurvature solvableReduction SolvableFiberLie.e1
        SolvableFiberLie.e2 SolvableFiberLie.e2) SolvableFiberLie.e1 = 0 := by
    rw [verticalGrassmann_pair solvableReduction _ _ _ _ he1 he2 he2 he1]
    have hT12 : solvableReduction.T SolvableFiberLie.e1 SolvableFiberLie.e2 = 0 := by
      ext i
      fin_cases i <;>
        simp [Reduction.T, solvableReduction, solvableConnection, solvableCoarseGraining,
          OrthogonalCoarseGraining.vertical]
    have hT11 : solvableReduction.T SolvableFiberLie.e1 SolvableFiberLie.e1 = 0 := by
      ext i
      fin_cases i <;>
        simp [Reduction.T, solvableReduction, solvableConnection, solvableCoarseGraining,
          OrthogonalCoarseGraining.vertical]
    rw [hT12, hT11]
    simp
  refine ⟨?_, ?_, hgauss, hvg, hw.2.2.2.2.2.1⟩
  · rw [verticalShapeOperator_apply]
    exact hw.1
  · rw [verticalShapeOperator_apply]
    exact hw.2.2.1

end InfoGeometry.Canonical.OneillPeirceCurvature
