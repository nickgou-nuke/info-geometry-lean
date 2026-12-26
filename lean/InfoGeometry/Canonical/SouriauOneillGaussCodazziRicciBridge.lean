/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.SouriauBKMPeirceReduction
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Souriau–O'Neill–Peirce Gauss–Codazzi–Ricci Bridge

Extends the abstract O'Neill–Peirce curvature reduction and Souriau BKM susceptibility
pullback with:
1. Full algebraic symmetries of the ambient curvature tensor (`fullCurvature_skew_12`,
   `fullCurvature_skew_34`, `fullCurvature_pair_symm`) and mixed vertical-horizontal
   Codazzi/Ricci relations (`oneill_codazzi_mixed_vert_horiz`).
2. Complementary vertical Peirce compression defect (`verticalGrassmann_compression_defect`).
3. Full Souriau–Kubo–Mori pullback Gauss, Codazzi, and Ricci equations.
4. A constructive `Fin 6` BKM-susceptibility realization of `SolvableFiberLie` (`T ≠ 0`)
   where Gauss, Codazzi, and Ricci evaluate non-trivially.
-/

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Canonical.SouriauOneillGaussCodazziRicciBridge
open KuboMoriBogoliubov
open InfoGeometry.Canonical.CoarseGrainedOrbitFibration
open InfoGeometry.Canonical.OneillMetricReduction
open InfoGeometry.Canonical.OneillPeirceCurvature
open InfoGeometry.Canonical.SouriauBKMPeirceReduction
open InfoGeometry.Canonical.SynthesisProjectorCurvature
open InfoGeometry.Canonical.SynthesisQuotientGeometry

private lemma scalar_pair_symm_elim
    (ab_cd bc_da ac_db bd_ac ab_cd' bd_ac' : ℝ)
    (h1 : ab_cd - bc_da + ac_db = 0)
    (h2 : bc_da - ab_cd' + bd_ac = 0)
    (h3 : ab_cd' - bd_ac' + ac_db = 0)
    (h4 : bd_ac' - ab_cd + bd_ac = 0) :
    ab_cd = ab_cd' := by
  linarith [h1, h2, h3, h4]

section AlgebraicSymmetries

variable {E : Type*} [LieRing E] [LieAlgebra ℝ E]
variable {B : LinearMap.BilinForm ℝ E} {C : OrthogonalCoarseGraining B}
variable (R : Reduction B C)
include R

/-- First-pair antisymmetry of ambient Riemann curvature `R(a, b)c = -R(b, a)c`. -/
theorem fullCurvature_skew_12 (a b c : E) :
    R.fullCurvature a b c = -R.fullCurvature b a c := by
  simp only [Reduction.fullCurvature, ← lie_skew a b, map_neg, LinearMap.neg_apply]
  abel

private lemma metric_swap_right (x u v : E) :
    B (R.D x u) v = -B (R.D x v) u := by
  have hm := R.metric x u v
  rw [R.symmetric u (R.D x v)] at hm
  exact eq_neg_of_add_eq_zero_left hm

/-- Second-pair antisymmetry of ambient Riemann curvature `⟨R(a, b)c, d⟩ = -⟨R(a, b)d, c⟩`. -/
theorem fullCurvature_skew_34 (a b c d : E) :
    B (R.fullCurvature a b c) d = -B (R.fullCurvature a b d) c := by
  have h1 : B (R.D a (R.D b c)) d = B (R.D b (R.D a d)) c := by
    rw [metric_swap_right R a (R.D b c) d, R.symmetric (R.D a d) (R.D b c),
      metric_swap_right R b c (R.D a d), R.symmetric (R.D b (R.D a d)) c, neg_neg]
  have h2 : B (R.D b (R.D a c)) d = B (R.D a (R.D b d)) c := by
    rw [metric_swap_right R b (R.D a c) d, R.symmetric (R.D b d) (R.D a c),
      metric_swap_right R a c (R.D b d), R.symmetric (R.D a (R.D b d)) c, neg_neg]
  have h3 : B (R.D ⁅a, b⁆ c) d = -B (R.D ⁅a, b⁆ d) c :=
    metric_swap_right R ⁅a, b⁆ c d
  simp only [Reduction.fullCurvature, map_sub, LinearMap.sub_apply]
  rw [h1, h2, h3]
  abel

/-- Pair-exchange symmetry of ambient Riemann curvature `⟨R(a, b)c, d⟩ = ⟨R(c, d)a, b⟩`,
proved from `fullCurvature_skew_12`, `fullCurvature_skew_34`, and `R.first_bianchi`. -/
theorem fullCurvature_pair_symm (a b c d : E) :
    B (R.fullCurvature a b c) d = B (R.fullCurvature c d a) b := by
  have h1 : B (R.fullCurvature a b c) d + B (R.fullCurvature b c a) d +
      B (R.fullCurvature c a b) d = 0 := by
    have hb := congrArg (fun u : E => B u d) (R.first_bianchi a b c)
    simpa [map_add, LinearMap.add_apply, map_zero, LinearMap.zero_apply] using hb
  have h2 : B (R.fullCurvature b c d) a + B (R.fullCurvature c d b) a +
      B (R.fullCurvature d b c) a = 0 := by
    have hb := congrArg (fun u : E => B u a) (R.first_bianchi b c d)
    simpa [map_add, LinearMap.add_apply, map_zero, LinearMap.zero_apply] using hb
  have h3 : B (R.fullCurvature c d a) b + B (R.fullCurvature d a c) b +
      B (R.fullCurvature a c d) b = 0 := by
    have hb := congrArg (fun u : E => B u b) (R.first_bianchi c d a)
    simpa [map_add, LinearMap.add_apply, map_zero, LinearMap.zero_apply] using hb
  have h4 : B (R.fullCurvature d a b) c + B (R.fullCurvature a b d) c +
      B (R.fullCurvature b d a) c = 0 := by
    have hb := congrArg (fun u : E => B u c) (R.first_bianchi d a b)
    simpa [map_add, LinearMap.add_apply, map_zero, LinearMap.zero_apply] using hb
  have s_bca_d : B (R.fullCurvature b c a) d = -B (R.fullCurvature b c d) a :=
    fullCurvature_skew_34 R b c a d
  have s_cab_d : B (R.fullCurvature c a b) d = B (R.fullCurvature a c d) b := by
    rw [fullCurvature_skew_12 R c a b, map_neg, LinearMap.neg_apply,
      fullCurvature_skew_34 R a c b d, neg_neg]
  have s_cdb_a : B (R.fullCurvature c d b) a = -B (R.fullCurvature c d a) b :=
    fullCurvature_skew_34 R c d b a
  have s_dbc_a : B (R.fullCurvature d b c) a = B (R.fullCurvature b d a) c := by
    rw [fullCurvature_skew_12 R d b c, map_neg, LinearMap.neg_apply,
      fullCurvature_skew_34 R b d c a, neg_neg]
  have s_dac_b : B (R.fullCurvature d a c) b = -B (R.fullCurvature d a b) c :=
    fullCurvature_skew_34 R d a c b
  have s_abd_c : B (R.fullCurvature a b d) c = -B (R.fullCurvature a b c) d :=
    fullCurvature_skew_34 R a b d c
  rw [s_bca_d, s_cab_d] at h1
  rw [s_cdb_a, s_dbc_a] at h2
  rw [s_dac_b] at h3
  rw [s_abd_c] at h4
  exact scalar_pair_symm_elim
    (B (R.fullCurvature a b c) d)
    (B (R.fullCurvature b c d) a)
    (B (R.fullCurvature a c d) b)
    (B (R.fullCurvature b d a) c)
    (B (R.fullCurvature c d a) b)
    (B (R.fullCurvature d a b) c)
    (by rw [← h1]; abel)
    (by rw [← h2]; abel)
    (by rw [← h3]; abel)
    (by rw [← h4]; abel)

/-- Mixed Codazzi pairing for one vertical and three horizontal vectors, deduced from
`fullCurvature_pair_symm`, `fullCurvature_skew_34`, and `oneill_codazzi_horizontal`. -/
theorem oneill_codazzi_mixed_horiz_vert (u x y z : E)
    (hu : C.P u = 0) (hx : C.P x = x) (hy : C.P y = y) (hz : C.P z = z) :
    B (R.fullCurvature u x y) z =
      B (R.covDeriv x R.A_op y z) u + B (R.A y z) (R.T u x) -
        B (R.A z x) (R.T u y) - B (R.A x y) (R.T u z) := by
  rw [fullCurvature_pair_symm R u x y z, fullCurvature_skew_34 R y z u x,
    R.oneill_codazzi_horizontal y z x u hy hz hx hu]
  abel

/-- Mixed vertical-horizontal curvature pairing `⟨R(u, v)x, y⟩` for vertical `u, v` and
horizontal `x, y`, expressed via `T`, `A_op`, and `covDeriv` using `fullCurvature_pair_symm`,
`R.first_bianchi`, `fullCurvature_skew_12`, and `R.oneill_ricci`. -/
theorem oneill_codazzi_mixed_vert_horiz (u v x y : E)
    (hu : C.P u = 0) (hv : C.P v = 0) (hx : C.P x = x) (hy : C.P y = y) :
    B (R.fullCurvature u v x) y =
      B (R.covDeriv x R.T u y - R.covDeriv u R.A_op x y) v -
        B (R.covDeriv y R.T u x - R.covDeriv u R.A_op y x) v -
        B (R.A_op x u) (R.A_op y v) + B (R.A_op y u) (R.A_op x v) +
        B (R.T u x) (R.T v y) - B (R.T u y) (R.T v x) := by
  have hsym : B (R.fullCurvature u v x) y = B (R.fullCurvature x y u) v :=
    fullCurvature_pair_symm R u v x y
  have hb : R.fullCurvature x y u =
      R.fullCurvature x u y - R.fullCurvature y u x := by
    have hbi := R.first_bianchi x y u
    have h1 : R.fullCurvature y u x = -R.fullCurvature u y x :=
      fullCurvature_skew_12 R y u x
    have h2 : R.fullCurvature u x y = -R.fullCurvature x u y :=
      fullCurvature_skew_12 R u x y
    calc
      R.fullCurvature x y u
          = -(R.fullCurvature y u x + R.fullCurvature u x y) := by
            exact eq_neg_of_add_eq_zero_left (by rw [← add_assoc]; exact hbi)
      _ = R.fullCurvature x u y - R.fullCurvature y u x := by
            rw [h2]; abel
  rw [hsym, hb, map_sub, LinearMap.sub_apply,
    R.oneill_ricci x y u v hx hy hu hv,
    R.oneill_ricci y x u v hy hx hu hv]
  abel

/-- Complementary vertical Peirce curvature equals the Maurer–Cartan compression defect
for the complementary projection `1 - C.P`. -/
theorem verticalGrassmann_compression_defect (u v : E) :
    verticalGrassmannCurvature R u v =
      comm ((1 - C.P) * R.D u * (1 - C.P)) ((1 - C.P) * R.D v * (1 - C.P)) -
        (1 - C.P) * comm (R.D u) (R.D v) * (1 - C.P) :=
  curvature_is_compression_defect (1 - C.P) (R.D u) (R.D v)
    (vertical_projection_idempotent (C := C))

end AlgebraicSymmetries

section SouriauBKMGCR

variable {E : Type*} [LieRing E] [LieAlgebra ℝ E]
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Souriau BKM Horizontal Gauss Equation**: pullback of the BKM susceptibility along
`S : E →ₗ[ℝ] Matrix n n ℝ` relates ambient, horizontal, second-fundamental, and Peirce
Grassmannian curvatures. -/
theorem souriau_bkm_gauss_horizontal_full
    (rho : FaithfulDensityState n) (S : E →ₗ[ℝ] Matrix n n ℝ)
    (C : OrthogonalCoarseGraining (pullback (susceptibility rho) S))
    (R : Reduction (pullback (susceptibility rho) S) C)
    (x y z w : E) (hx : C.P x = x) (hy : C.P y = y) (hz : C.P z = z) (hw : C.P w = w) :
    susceptibility rho (S (R.horizontalCurvature x y z)) (S w) =
      susceptibility rho (S (R.fullCurvature x y z)) (S w) -
        2 * susceptibility rho (S (secondFundamental R x y)) (S (secondFundamental R z w)) +
        susceptibility rho (S (grassmannCurvature R x y z)) (S w) :=
  oneill_peirce_gauss_horizontal_full R x y z w hx hy hz hw

/-- **Souriau BKM Vertical Gauss Equation (Full Tensor)**: BKM susceptibility pairing of
vertical-fiber curvature equals ambient curvature plus complementary Peirce Grassmannian
curvature. -/
theorem souriau_bkm_gauss_vertical_full
    (rho : FaithfulDensityState n) (S : E →ₗ[ℝ] Matrix n n ℝ)
    (C : OrthogonalCoarseGraining (pullback (susceptibility rho) S))
    (R : Reduction (pullback (susceptibility rho) S) C)
    (u v w z : E) (hu : C.P u = 0) (hv : C.P v = 0) (hw : C.P w = 0) (hz : C.P z = 0) :
    susceptibility rho (S (R.verticalCurvature u v w)) (S z) =
      susceptibility rho (S (R.fullCurvature u v w)) (S z) +
        susceptibility rho (S (verticalGrassmannCurvature R u v w)) (S z) :=
  oneill_peirce_gauss_vertical_full R u v w z hu hv hw hz

/-- **Souriau BKM Vertical Sectional Gauss Equation**. -/
theorem souriau_bkm_gauss_vertical_sectional
    (rho : FaithfulDensityState n) (S : E →ₗ[ℝ] Matrix n n ℝ)
    (C : OrthogonalCoarseGraining (pullback (susceptibility rho) S))
    (R : Reduction (pullback (susceptibility rho) S) C)
    (u v : E) (hu : C.P u = 0) (hv : C.P v = 0) :
    susceptibility rho (S (R.verticalCurvature u v v)) (S u) =
      susceptibility rho (S (R.fullCurvature u v v)) (S u) +
        susceptibility rho (S (verticalGrassmannCurvature R u v v)) (S u) :=
  oneill_peirce_gauss_vertical R u v hu hv

/-- **Souriau BKM Vertical Codazzi Equation**: ambient curvature pairing with one horizontal
slot equals the alternating covariant derivative of `verticalShapeOperator`. -/
theorem souriau_bkm_codazzi_vertical
    (rho : FaithfulDensityState n) (S : E →ₗ[ℝ] Matrix n n ℝ)
    (C : OrthogonalCoarseGraining (pullback (susceptibility rho) S))
    (R : Reduction (pullback (susceptibility rho) S) C)
    (u v w x : E) (hu : C.P u = 0) (hv : C.P v = 0) (hw : C.P w = 0) (hx : C.P x = x) :
    susceptibility rho (S (R.fullCurvature u v w)) (S x) =
      susceptibility rho
        (S (R.covDeriv u (fun a b => verticalShapeOperator R a b) v w -
          R.covDeriv v (fun a b => verticalShapeOperator R a b) u w)) (S x) :=
  oneill_peirce_codazzi_vertical R u v w x hu hv hw hx

/-- **Souriau BKM Horizontal Codazzi Equation**. -/
theorem souriau_bkm_codazzi_horizontal
    (rho : FaithfulDensityState n) (S : E →ₗ[ℝ] Matrix n n ℝ)
    (C : OrthogonalCoarseGraining (pullback (susceptibility rho) S))
    (R : Reduction (pullback (susceptibility rho) S) C)
    (x y z u : E) (hx : C.P x = x) (hy : C.P y = y) (hz : C.P z = z) (hu : C.P u = 0) :
    susceptibility rho (S (R.fullCurvature x y z)) (S u) =
      -susceptibility rho (S (R.covDeriv z (fun a b => fullATensorOp R a b) x y)) (S u) -
        susceptibility rho (S (secondFundamental R x y)) (S (verticalShapeOperator R u z)) +
        susceptibility rho (S (secondFundamental R y z)) (S (verticalShapeOperator R u x)) +
        susceptibility rho (S (secondFundamental R z x)) (S (verticalShapeOperator R u y)) :=
  oneill_peirce_codazzi_horizontal R x y z u hx hy hz hu

/-- **Souriau BKM Mixed Ricci Equation**. -/
theorem souriau_bkm_ricci
    (rho : FaithfulDensityState n) (S : E →ₗ[ℝ] Matrix n n ℝ)
    (C : OrthogonalCoarseGraining (pullback (susceptibility rho) S))
    (R : Reduction (pullback (susceptibility rho) S) C)
    (x y u v : E) (hx : C.P x = x) (hy : C.P y = y) (hu : C.P u = 0) (hv : C.P v = 0) :
    susceptibility rho (S (R.fullCurvature x u y)) (S v) =
      susceptibility rho
        (S (R.covDeriv x (fun a b => verticalShapeOperator R a b) u y -
          R.covDeriv u (fun a b => fullATensorOp R a b) x y)) (S v) -
        susceptibility rho (S (fullATensorOp R x u)) (S (fullATensorOp R y v)) +
        susceptibility rho (S (verticalShapeOperator R u x)) (S (verticalShapeOperator R v y)) :=
  oneill_peirce_ricci R x y u v hx hy hu hv

end SouriauBKMGCR

section ConstructiveBKMRealization

/-- Uniform faithful 6-state density matrix `ρ = (1/6) I₆`. -/
def uniformRho6 : FaithfulDensityState (Fin 6) where
  eigenvalues _ := (1 / 6 : ℝ)
  p_pos _ := by norm_num
  p_sum := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num

/-- Centered BKM-score realization `SolvableFiberLie →ₗ[ℝ] Matrix (Fin 6) (Fin 6) ℝ`
sending `(x₀, x₁, x₂)` to `√3 · diag(x₀, -x₀, x₁, -x₁, x₂, -x₂)`. -/
def solvableBKMScore : SolvableFiberLie →ₗ[ℝ] Matrix (Fin 6) (Fin 6) ℝ where
  toFun x := Real.sqrt 3 • Matrix.diagonal
    ![x.coords 0, -x.coords 0, x.coords 1, -x.coords 1, x.coords 2, -x.coords 2]
  map_add' x y := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [mul_add, add_comm]
  map_smul' r x := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [mul_left_comm]

private lemma scalar_six_cancel (x0 x1 x2 : ℝ) :
    (1 / 6 : ℝ) * (Real.sqrt 3 * x0) + (1 / 6 : ℝ) * (Real.sqrt 3 * -x0) +
      ((1 / 6 : ℝ) * (Real.sqrt 3 * x1) + (1 / 6 : ℝ) * (Real.sqrt 3 * -x1)) +
      ((1 / 6 : ℝ) * (Real.sqrt 3 * x2) + (1 / 6 : ℝ) * (Real.sqrt 3 * -x2)) = 0 := by
  ring

/-- Every score matrix in the range of `solvableBKMScore` is strictly centered (`meanScore = 0`)
at `uniformRho6`. -/
theorem meanScore_solvableBKMScore (x : SolvableFiberLie) :
    meanScore uniformRho6 (solvableBKMScore x) = 0 := by
  unfold meanScore
  rw [uniformRho6.bkmBilinForm_one_left]
  simp only [Fin.sum_univ_six, solvableBKMScore, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.smul_apply, Matrix.diagonal_apply, ↓reduceIte, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, uniformRho6]
  have h := scalar_six_cancel (x.coords 0) (x.coords 1) (x.coords 2)
  rw [← h]
  simp only [add_assoc]

private lemma uniformRho6_bkmWeight (i j : Fin 6) :
    uniformRho6.bkmWeight i j = (1 / 6 : ℝ) := by
  simp [FaithfulDensityState.bkmWeight, uniformRho6]

private lemma scalar_bkm_pair (x0 y0 x1 y1 x2 y2 : ℝ) :
    Real.sqrt 3 * x0 * (Real.sqrt 3 * y0) * (1 / 6 : ℝ) +
      Real.sqrt 3 * -x0 * (Real.sqrt 3 * -y0) * (1 / 6 : ℝ) +
      Real.sqrt 3 * x1 * (Real.sqrt 3 * y1) * (1 / 6 : ℝ) +
      Real.sqrt 3 * -x1 * (Real.sqrt 3 * -y1) * (1 / 6 : ℝ) +
      Real.sqrt 3 * x2 * (Real.sqrt 3 * y2) * (1 / 6 : ℝ) +
      Real.sqrt 3 * -x2 * (Real.sqrt 3 * -y2) * (1 / 6 : ℝ) =
    x0 * y0 + x1 * y1 + x2 * y2 := by
  have hs : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  calc
    Real.sqrt 3 * x0 * (Real.sqrt 3 * y0) * (1 / 6 : ℝ) +
        Real.sqrt 3 * -x0 * (Real.sqrt 3 * -y0) * (1 / 6 : ℝ) +
        Real.sqrt 3 * x1 * (Real.sqrt 3 * y1) * (1 / 6 : ℝ) +
        Real.sqrt 3 * -x1 * (Real.sqrt 3 * -y1) * (1 / 6 : ℝ) +
        Real.sqrt 3 * x2 * (Real.sqrt 3 * y2) * (1 / 6 : ℝ) +
        Real.sqrt 3 * -x2 * (Real.sqrt 3 * -y2) * (1 / 6 : ℝ)
      = (Real.sqrt 3 * Real.sqrt 3) * (x0 * y0 + x1 * y1 + x2 * y2) * (1 / 3 : ℝ) := by ring
    _ = 3 * (x0 * y0 + x1 * y1 + x2 * y2) * (1 / 3 : ℝ) := by rw [hs]
    _ = x0 * y0 + x1 * y1 + x2 * y2 := by ring

/-- Exact isometric pullback identity: the BKM susceptibility on `uniformRho6` pulled back
along `solvableBKMScore` equals `solvableBilin` on `SolvableFiberLie`. -/
theorem pullback_susceptibility_solvableBKMScore :
    pullback (susceptibility uniformRho6) solvableBKMScore = solvableBilin := by
  ext x y
  rw [pullback_apply, susceptibility_identity, meanScore_solvableBKMScore,
    meanScore_solvableBKMScore, mul_zero, sub_zero,
    FaithfulDensityState.bkmBilinForm_apply]
  unfold FaithfulDensityState.bkmInnerProduct
  simp only [uniformRho6_bkmWeight]
  have hdiag (i : Fin 6) :
      (∑ j : Fin 6, (solvableBKMScore x) j i * (solvableBKMScore y) j i * (1 / 6 : ℝ)) =
        (solvableBKMScore x) i i * (solvableBKMScore y) i i * (1 / 6 : ℝ) := by
    rw [Finset.sum_eq_single i]
    · intro j _ hji
      simp [solvableBKMScore, hji]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  simp_rw [hdiag]
  simp only [Fin.sum_univ_six, solvableBKMScore, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.smul_apply, Matrix.diagonal_apply, ↓reduceIte, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    solvableBilin, LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_three]
  exact scalar_bkm_pair (x.coords 0) (y.coords 0) (x.coords 1) (y.coords 1)
    (x.coords 2) (y.coords 2)

/-- Orthogonal coarse-graining on the genuine BKM pullback metric of `SolvableFiberLie`. -/
def solvableBKMCoarseGraining :
    OrthogonalCoarseGraining (pullback (susceptibility uniformRho6) solvableBKMScore) where
  P := solvableCoarseGraining.P
  idempotent := solvableCoarseGraining.idempotent
  selfAdjoint x y := by
    rw [pullback_susceptibility_solvableBKMScore]
    exact solvableCoarseGraining.selfAdjoint x y

/-- Genuine Souriau BKM `Reduction` on `SolvableFiberLie` with `T ≠ 0`. -/
def solvableBKMReduction :
    Reduction (pullback (susceptibility uniformRho6) solvableBKMScore)
      solvableBKMCoarseGraining where
  D := solvableReduction.D
  symmetric x y := by
    rw [pullback_susceptibility_solvableBKMScore]
    exact solvableReduction.symmetric x y
  positive x hx := by
    rw [pullback_susceptibility_solvableBKMScore]
    exact solvableReduction.positive x hx
  metric x y z := by
    rw [pullback_susceptibility_solvableBKMScore]
    exact solvableReduction.metric x y z
  torsion := solvableReduction.torsion
  projectable := solvableReduction.projectable
  vertical_closed := solvableReduction.vertical_closed

private lemma solvableBKMReduction_T_eq :
    solvableBKMReduction.T = solvableReduction.T := by
  funext u v
  rfl

private lemma solvableBKMReduction_verticalCurvature_eq :
    solvableBKMReduction.verticalCurvature = solvableReduction.verticalCurvature := by
  funext u v w
  rfl

private lemma solvableBKMReduction_fullCurvature_eq :
    solvableBKMReduction.fullCurvature = solvableReduction.fullCurvature := by
  funext u v w
  rfl

/-- `solvableBKMReduction` has strictly non-zero vertical `T`-tensor (`R.T ≠ 0`). -/
theorem solvableBKMReduction_T_ne_zero : solvableBKMReduction.T ≠ 0 := by
  intro h
  have h22 : solvableBKMReduction.T SolvableFiberLie.e2 SolvableFiberLie.e2 = 0 := by
    simpa using congrArg (fun f : SolvableFiberLie → SolvableFiberLie → SolvableFiberLie =>
      f SolvableFiberLie.e2 SolvableFiberLie.e2) h
  rw [solvableBKMReduction_T_eq] at h22
  exact solvableFiber_nonflat_witness.2.1 h22

/-- Non-trivial evaluation of `solvableBKMReduction` (`T ≠ 0`) through the BKM pullback
Gauss, Codazzi, and Ricci theorems. -/
theorem solvableBKMReduction_gcr_witness :
    solvableBKMReduction.T SolvableFiberLie.e2 SolvableFiberLie.e2 = SolvableFiberLie.e0 ∧
    solvableBKMReduction.T SolvableFiberLie.e2 SolvableFiberLie.e2 ≠ 0 ∧
    susceptibility uniformRho6
      (solvableBKMScore (solvableBKMReduction.verticalCurvature SolvableFiberLie.e1
        SolvableFiberLie.e2 SolvableFiberLie.e2))
      (solvableBKMScore SolvableFiberLie.e1) = -1 ∧
    susceptibility uniformRho6
      (solvableBKMScore (solvableBKMReduction.fullCurvature SolvableFiberLie.e1
        SolvableFiberLie.e2 SolvableFiberLie.e2))
      (solvableBKMScore SolvableFiberLie.e1) +
      susceptibility uniformRho6
        (solvableBKMScore (verticalGrassmannCurvature solvableBKMReduction SolvableFiberLie.e1
          SolvableFiberLie.e2 SolvableFiberLie.e2))
        (solvableBKMScore SolvableFiberLie.e1) = -1 ∧
    susceptibility uniformRho6
      (solvableBKMScore (solvableBKMReduction.covDeriv SolvableFiberLie.e1
        (fun a b => verticalShapeOperator solvableBKMReduction a b)
        SolvableFiberLie.e2 SolvableFiberLie.e2 -
        solvableBKMReduction.covDeriv SolvableFiberLie.e2
          (fun a b => verticalShapeOperator solvableBKMReduction a b)
          SolvableFiberLie.e1 SolvableFiberLie.e2))
      (solvableBKMScore SolvableFiberLie.e0) = -1 ∧
    susceptibility uniformRho6
      (solvableBKMScore (solvableBKMReduction.covDeriv SolvableFiberLie.e0
        (fun a b => verticalShapeOperator solvableBKMReduction a b)
        SolvableFiberLie.e2 SolvableFiberLie.e0 -
        solvableBKMReduction.covDeriv SolvableFiberLie.e2
          (fun a b => fullATensorOp solvableBKMReduction a b)
          SolvableFiberLie.e0 SolvableFiberLie.e0))
      (solvableBKMScore SolvableFiberLie.e2) -
      susceptibility uniformRho6
        (solvableBKMScore (fullATensorOp solvableBKMReduction SolvableFiberLie.e0
          SolvableFiberLie.e2))
        (solvableBKMScore (fullATensorOp solvableBKMReduction SolvableFiberLie.e0
          SolvableFiberLie.e2)) +
      susceptibility uniformRho6
        (solvableBKMScore (verticalShapeOperator solvableBKMReduction SolvableFiberLie.e2
          SolvableFiberLie.e0))
        (solvableBKMScore (verticalShapeOperator solvableBKMReduction SolvableFiberLie.e2
          SolvableFiberLie.e0)) = 1 := by
  have hw := solvableFiber_nonflat_witness
  have he0 : solvableBKMCoarseGraining.P SolvableFiberLie.e0 = SolvableFiberLie.e0 := by
    ext i; fin_cases i <;> rfl
  have he1 : solvableBKMCoarseGraining.P SolvableFiberLie.e1 = 0 := by
    ext i; fin_cases i <;> rfl
  have he2 : solvableBKMCoarseGraining.P SolvableFiberLie.e2 = 0 := by
    ext i; fin_cases i <;> rfl
  have hcod := souriau_bkm_codazzi_vertical uniformRho6 solvableBKMScore
    solvableBKMCoarseGraining solvableBKMReduction
    SolvableFiberLie.e1 SolvableFiberLie.e2 SolvableFiberLie.e2 SolvableFiberLie.e0
    he1 he2 he2 he0
  have hgauss := souriau_bkm_gauss_vertical_sectional uniformRho6 solvableBKMScore
    solvableBKMCoarseGraining solvableBKMReduction
    SolvableFiberLie.e1 SolvableFiberLie.e2 he1 he2
  have hric := souriau_bkm_ricci uniformRho6 solvableBKMScore
    solvableBKMCoarseGraining solvableBKMReduction
    SolvableFiberLie.e0 SolvableFiberLie.e0 SolvableFiberLie.e2 SolvableFiberLie.e2
    he0 he0 he2 he2
  have hpb (a b : SolvableFiberLie) :
      susceptibility uniformRho6 (solvableBKMScore a) (solvableBKMScore b) =
        solvableBilin a b := by
    have h := congrArg (fun f : LinearMap.BilinForm ℝ SolvableFiberLie => f a b)
      pullback_susceptibility_solvableBKMScore
    exact h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [solvableBKMReduction_T_eq]
    exact hw.1
  · rw [solvableBKMReduction_T_eq]
    exact hw.2.1
  · rw [hpb, solvableBKMReduction_verticalCurvature_eq]
    exact hw.2.2.2.2.2.1
  · rw [← hgauss, hpb, solvableBKMReduction_verticalCurvature_eq]
    exact hw.2.2.2.2.2.1
  · rw [← hcod, hpb, solvableBKMReduction_fullCurvature_eq]
    exact hw.2.2.2.2.2.2.1
  · rw [← hric, hpb, solvableBKMReduction_fullCurvature_eq]
    exact hw.2.2.2.2.2.2.2

end ConstructiveBKMRealization

section NoncommutativityWitness

/-- Closed `2 × 2` real matrix non-commutativity witness (Trap T16). -/
theorem souriauOneill_matrix2_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A := by
  refine ⟨!![0, 1; 1, 0], !![1, 1; 1, 0], ?_⟩
  intro h
  have h01 := congr_fun (congr_fun h 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h01

end NoncommutativityWitness

end InfoGeometry.Canonical.SouriauOneillGaussCodazziRicciBridge
