/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.CoarseGrainedOrbitFibration

/-!
# O'Neill Metric Reduction

Abstract Lie-algebraic O'Neill submersion metric reduction, horizontal/vertical curvature
splitting, and vertical-fiber Gauss equation for orthogonal coarse-graining projections.
-/

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Canonical.OneillMetricReduction
open CoarseGrainedOrbitFibration

section AbstractReduction

variable {E : Type*} [LieRing E] [Module ℝ E] [LieAlgebra ℝ E]

/-- Left-invariant metric connection data in a fixed Lie algebra frame.
The metric condition is appropriate for constant metric coefficients in this
frame, not an arbitrary coordinate expression on a manifold. -/
structure Reduction (B : LinearMap.BilinForm ℝ E)
    (C : OrthogonalCoarseGraining B) where
  D : E →ₗ[ℝ] E →ₗ[ℝ] E
  symmetric : ∀ x y, B x y = B y x
  positive : ∀ x, x ≠ 0 → 0 < B x x
  metric : ∀ x y z, B (D x y) z + B y (D x z) = 0
  torsion : ∀ x y, D x y - D y x = ⁅x,y⁆
  projectable : ∀ x z, C.P x = x → C.P z = 0 → C.P ⁅x,z⁆ = 0
  vertical_closed : ∀ z w, C.P z = 0 → C.P w = 0 → C.P ⁅z,w⁆ = 0

namespace Reduction
variable {B : LinearMap.BilinForm ℝ E} {C : OrthogonalCoarseGraining B}
variable (R : Reduction B C)
include R

def A (x y : E) : E := C.vertical (R.D x y)

theorem A_vertical (x y : E) : C.P (R.A x y) = 0 :=
  C.vertical_killed _

theorem pair_horizontal (u x : E) (hx : C.P x=x) :
    B (C.P u) x=B u x := by rw [C.selfAdjoint,hx]

theorem pair_vertical (u z : E) (hz : C.P z=0) :
    B (C.vertical u) z=B u z := by
  simp only [OrthogonalCoarseGraining.vertical,map_sub,LinearMap.sub_apply,
    C.selfAdjoint,hz,map_zero,sub_zero]

theorem vertical_pair (z u : E) (hz : C.P z=0) :
    B z (C.vertical u)=B z u := by
  rw [R.symmetric z (C.vertical u), R.pair_vertical _ _ hz, R.symmetric u z]

theorem horizontal_orthogonal (x z : E) (hx : C.P x=x) (hz : C.P z=0) :
    B x z=0 := by
  calc
    _ = B (C.P x) z := by rw [hx]
    _ = B x (C.P z) := C.selfAdjoint _ _
    _ = 0 := by rw [hz,map_zero]

/-- The projectability condition kills the horizontal pairing of mixed
torsion. This is the basic-field identity used in O'Neill's proof. -/
theorem mixed_connection (x y z : E) (hx : C.P x=x)
    (hy : C.P y=y) (hz : C.P z=0) :
    B y (R.D x z)=B y (R.D z x) := by
  have h := congrArg (fun w : E => B y w) (R.torsion x z)
  change B y (R.D x z-R.D z x)=B y ⁅x,z⁆ at h
  rw [map_sub,R.horizontal_orthogonal y _ hy (R.projectable x z hx hz)] at h
  exact sub_eq_zero.mp h

/-- Vertical component of the sum of the two connection directions
is zero. Proved from metric compatibility and projectability, not assumed. -/
theorem A_skew_sum (x y : E) (hx : C.P x=x) (hy : C.P y=y) :
    R.A x y + R.A y x=0 := by
  let z := R.A x y+R.A y x
  have hz : C.P z=0 := by
    dsimp [z]
    rw [map_add,R.A_vertical,R.A_vertical,add_zero]
  have h1 := R.metric x y z
  have h2 := R.metric y x z
  have h3 := R.metric z x y
  rw [R.mixed_connection x y z hx hy hz] at h1
  rw [R.mixed_connection y x z hy hx hz] at h2
  rw [R.symmetric (R.D z x) y] at h3
  have hzz : B z z=0 := by
    change B (R.A x y+R.A y x) z=0
    simp only [map_add,LinearMap.add_apply,A,R.pair_vertical _ _ hz]
    linarith
  by_contra hn
  exact (ne_of_gt (R.positive z hn)) hzz

theorem A_skew (x y : E) (hx : C.P x=x) (hy : C.P y=y) :
    R.A y x= -R.A x y := by
  have h := R.A_skew_sum x y hx hy
  calc
    _ = (R.A x y+R.A y x)-R.A x y := by abel
    _ = _ := by rw [h,zero_sub]

theorem A_self (x : E) (hx : C.P x=x) : R.A x x=0 := by
  have h := congrArg (fun u : E => B (R.A x x) u) (R.A_skew_sum x x hx hx)
  change B (R.A x x) (R.A x x+R.A x x)=B (R.A x x) 0 at h
  rw [map_add,map_zero] at h
  by_contra hn
  have hp := R.positive _ hn
  linarith

theorem vertical_bracket (x y : E) (hx : C.P x=x) (hy : C.P y=y) :
    C.vertical ⁅x,y⁆ = R.A x y+R.A x y := by
  rw [← R.torsion x y]
  change C.vertical (R.D x y-R.D y x)=_
  have h : C.vertical (R.D x y-R.D y x) = R.A x y-R.A y x := by
    simp only [A,OrthogonalCoarseGraining.vertical,map_sub]
    abel
  rw [h,R.A_skew x y hx hy,sub_neg_eq_add]

/-- Curvature in the convention R(x,y)z = D_x D_y z - D_y D_x z - D_[x,y] z. -/
def fullCurvature (x y z : E) : E :=
  R.D x (R.D y z)-R.D y (R.D x z)-R.D ⁅x,y⁆ z

/-- Horizontal curvature in the projected Lie-algebra model. Identifying
it with the base curvature of a smooth submersion requires a geometric
realization of this model. -/
def horizontalCurvature (x y z : E) : E :=
  C.P (R.D x (C.P (R.D y z)))-C.P (R.D y (C.P (R.D x z)))-
    C.P (R.D (C.P ⁅x,y⁆) z)

theorem curvature_difference (x y z : E) :
    R.horizontalCurvature x y z-C.P (R.fullCurvature x y z) =
    -C.P (R.D x (R.A y z))+C.P (R.D y (R.A x z))+
      C.P (R.D (C.vertical ⁅x,y⁆) z) := by
  simp only [horizontalCurvature,fullCurvature,A,
    OrthogonalCoarseGraining.vertical,map_sub,LinearMap.sub_apply]
  abel

theorem mixed_A_energy (x y : E) (hx : C.P x=x) (hy : C.P y=y) :
    B (R.D y (R.A x y)) x=B (R.A x y) (R.A x y) := by
  have hm := R.metric y (R.A x y) x
  rw [← R.vertical_pair (R.A x y) (R.D y x) (R.A_vertical x y)] at hm
  change B (R.D y (R.A x y)) x+B (R.A x y) (R.A y x)=0 at hm
  rw [R.A_skew x y hx hy,map_neg] at hm
  exact eq_of_sub_eq_zero hm

theorem vertical_bracket_energy (x y : E) (hx : C.P x=x) (hy : C.P y=y) :
    B (R.D (C.vertical ⁅x,y⁆) y) x=2*B (R.A x y) (R.A x y) := by
  rw [R.vertical_bracket x y hx hy,map_add,LinearMap.add_apply,map_add,
    LinearMap.add_apply]
  have hm := R.mixed_connection y x (R.A x y) hy hx (R.A_vertical x y)
  rw [R.symmetric x (R.D y (R.A x y)),R.symmetric x (R.D (R.A x y) y)] at hm
  rw [← hm,R.mixed_A_energy x y hx hy, two_mul]

/-- O'Neill's unnormalized horizontal sectional numerator identity, proved
with factor three. Unit orthogonal x,y give the sectional curvature formula. -/
theorem oneill_sectional (x y : E) (hx : C.P x=x) (hy : C.P y=y) :
    B (R.horizontalCurvature x y y) x =
      B (R.fullCurvature x y y) x+3*B (R.A x y) (R.A x y) := by
  have h := congrArg (fun u : E => B u x) (R.curvature_difference x y y)
  simp only [map_sub,map_add,map_neg,LinearMap.sub_apply,LinearMap.add_apply,
    LinearMap.neg_apply,LinearMap.zero_apply,R.pair_horizontal _ _ hx,R.A_self y hy,
    map_zero,zero_add,neg_zero] at h
  rw [R.mixed_A_energy x y hx hy,R.vertical_bracket_energy x y hx hy] at h
  have h3 : (3 : ℝ) * B (R.A x y) (R.A x y) =
      B (R.A x y) (R.A x y) + 2 * B (R.A x y) (R.A x y) := by
    have h12 : (3 : ℝ) = 1 + 2 := by norm_num
    rw [h12, add_mul, one_mul]
  rw [h3, ← h]
  abel

theorem oneill_nonnegative_correction (x y : E) (hx : C.P x=x) (hy : C.P y=y) :
    B (R.fullCurvature x y y) x ≤ B (R.horizontalCurvature x y y) x := by
  rw [R.oneill_sectional x y hx hy]
  by_cases h : R.A x y=0
  · simp [h]
  · exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (le_of_lt (R.positive _ h)))

theorem oneill_equality_iff (x y : E) (hx : C.P x=x) (hy : C.P y=y) :
    B (R.fullCurvature x y y) x=B (R.horizontalCurvature x y y) x ↔
      C.vertical ⁅x,y⁆=0 := by
  rw [R.oneill_sectional x y hx hy,R.vertical_bracket x y hx hy]
  constructor
  · intro h
    by_cases hz : R.A x y=0
    · simp [hz]
    · exfalso
      have h3 : 0 < 3 * B (R.A x y) (R.A x y) := mul_pos (by norm_num) (R.positive _ hz)
      exact (ne_of_lt (lt_add_of_pos_right (B (R.fullCurvature x y y) x) h3)) h
  · intro h
    have hh := congrArg (fun u : E => B (R.A x y) u) h
    change B (R.A x y) (R.A x y+R.A x y)=B (R.A x y) 0 at hh
    rw [map_add,map_zero,← two_mul] at hh
    have h0 : B (R.A x y) (R.A x y) = 0 := (mul_eq_zero.mp hh).resolve_left (by norm_num)
    simp [h0]

/-! ### Section 10: O'Neill T-Tensor and Vertical-Fiber Gauss Equation -/

/-- O'Neill's vertical shape operator `T(u, v) = P(D_{V u} V v) + V(D_{V u} P v)`
for the orthogonal coarse-graining projection `C.P` and vertical projection `C.vertical`. -/
def T (u v : E) : E :=
  C.P (R.D (C.vertical u) (C.vertical v)) + C.vertical (R.D (C.vertical u) (C.P v))

private lemma vertical_eq_self {u : E} (hu : C.P u = 0) : C.vertical u = u := by
  simp [OrthogonalCoarseGraining.vertical, hu]

private lemma vertical_eq_zero {x : E} (hx : C.P x = x) : C.vertical x = 0 := by
  simp [OrthogonalCoarseGraining.vertical, hx]

theorem T_horizontal_of_vertical (u v : E) (hu : C.P u = 0) (hv : C.P v = 0) :
    R.T u v = C.P (R.D u v) ∧ C.P (R.T u v) = R.T u v := by
  have huv : C.vertical u = u := R.vertical_eq_self hu
  have hvv : C.vertical v = v := R.vertical_eq_self hv
  have hT : R.T u v = C.P (R.D u v) := by
    rw [T, huv, hvv, hv, map_zero]
    simp [OrthogonalCoarseGraining.vertical]
  exact ⟨hT, by rw [hT, C.idempotent]⟩

theorem T_vertical_of_horiz (u x : E) (hu : C.P u = 0) (hx : C.P x = x) :
    R.T u x = C.vertical (R.D u x) ∧ C.P (R.T u x) = 0 := by
  have huv : C.vertical u = u := R.vertical_eq_self hu
  have hxv : C.vertical x = 0 := R.vertical_eq_zero hx
  have hT : R.T u x = C.vertical (R.D u x) := by
    rw [T, huv, hxv, hx, map_zero, map_zero, zero_add]
  exact ⟨hT, by rw [hT, C.vertical_killed]⟩

theorem T_symm (u v : E) (hu : C.P u = 0) (hv : C.P v = 0) :
    R.T u v = R.T v u := by
  rw [(R.T_horizontal_of_vertical u v hu hv).1,
    (R.T_horizontal_of_vertical v u hv hu).1]
  apply sub_eq_zero.mp
  rw [← map_sub, R.torsion u v, R.vertical_closed u v hu hv]

theorem T_skew (u y z : E) (hu : C.P u = 0) :
    B (R.T u y) z + B y (R.T u z) = 0 := by
  have huv : C.vertical u = u := R.vertical_eq_self hu
  have hpair_v : ∀ a b : E, B (C.vertical a) b = B a (C.vertical b) := by
    intro a b
    simp only [OrthogonalCoarseGraining.vertical, map_sub, LinearMap.sub_apply,
      C.selfAdjoint]
  have hTy : B (R.T u y) z =
      B (R.D u (C.vertical y)) (C.P z) + B (R.D u (C.P y)) (C.vertical z) := by
    simp only [T, huv, map_add, LinearMap.add_apply]
    rw [C.selfAdjoint, hpair_v]
  have hTz : B y (R.T u z) =
      B (R.D u (C.vertical z)) (C.P y) + B (R.D u (C.P z)) (C.vertical y) := by
    rw [R.symmetric y (R.T u z)]
    simp only [T, huv, map_add, LinearMap.add_apply]
    rw [C.selfAdjoint, hpair_v]
  have hm1 := R.metric u (C.vertical y) (C.P z)
  have hm2 := R.metric u (C.P y) (C.vertical z)
  rw [R.symmetric (C.vertical y) (R.D u (C.P z))] at hm1
  rw [R.symmetric (C.P y) (R.D u (C.vertical z))] at hm2
  rw [hTy, hTz]
  calc
    (B (R.D u (C.vertical y)) (C.P z) + B (R.D u (C.P y)) (C.vertical z)) +
        (B (R.D u (C.vertical z)) (C.P y) + B (R.D u (C.P z)) (C.vertical y))
      = (B (R.D u (C.vertical y)) (C.P z) + B (R.D u (C.P z)) (C.vertical y)) +
          (B (R.D u (C.P y)) (C.vertical z) + B (R.D u (C.vertical z)) (C.P y)) := by abel
    _ = 0 + 0 := by rw [hm1, hm2]
    _ = 0 := add_zero 0

theorem T_mixed_adjoint (u v x : E) (hu : C.P u = 0) (hv : C.P v = 0) (hx : C.P x = x) :
    B (R.T u v) x = -B (R.D u x) v := by
  rw [(R.T_horizontal_of_vertical u v hu hv).1, R.pair_horizontal _ _ hx]
  have hm := R.metric u v x
  rw [R.symmetric v (R.D u x)] at hm
  exact eq_neg_of_add_eq_zero_left hm

/-- Induced vertical-fiber curvature
`R^V(u, v)w = V(D_u V(D_v w)) - V(D_v V(D_u w)) - V(D_{V[u,v]} w)`. -/
def verticalCurvature (u v w : E) : E :=
  C.vertical (R.D u (C.vertical (R.D v w))) -
    C.vertical (R.D v (C.vertical (R.D u w))) -
    C.vertical (R.D (C.vertical ⁅u, v⁆) w)

private lemma fullCurvature_term_decomp (a b c d : E)
    (ha : C.P a = 0) (hb : C.P b = 0) (hc : C.P c = 0) (hd : C.P d = 0) :
    B (R.D a (R.D b c)) d =
      B (C.vertical (R.D a (C.vertical (R.D b c)))) d - B (R.T b c) (R.T a d) := by
  have hbc : R.D b c = R.T b c + C.vertical (R.D b c) := by
    calc
      R.D b c = C.P (R.D b c) + C.vertical (R.D b c) := (C.decomposition (R.D b c)).symm
      _ = R.T b c + C.vertical (R.D b c) := by rw [(R.T_horizontal_of_vertical b c hb hc).1]
  have hm := R.metric a (R.T b c) d
  have hTad : B (R.T b c) (R.D a d) = B (R.T b c) (R.T a d) := by
    calc
      B (R.T b c) (R.D a d)
          = B (C.P (R.T b c)) (R.D a d) := by rw [(R.T_horizontal_of_vertical b c hb hc).2]
      _ = B (R.T b c) (C.P (R.D a d)) := C.selfAdjoint _ _
      _ = B (R.T b c) (R.T a d) := by rw [(R.T_horizontal_of_vertical a d ha hd).1]
  rw [hTad] at hm
  have hfirst : B (R.D a (R.T b c)) d = -B (R.T b c) (R.T a d) :=
    eq_neg_of_add_eq_zero_left hm
  have hsecond :
      B (R.D a (C.vertical (R.D b c))) d =
        B (C.vertical (R.D a (C.vertical (R.D b c)))) d :=
    (R.pair_vertical _ d hd).symm
  calc
    B (R.D a (R.D b c)) d
        = B (R.D a (R.T b c + C.vertical (R.D b c))) d := by
          conv_lhs => rw [hbc]
    _ = B (R.D a (R.T b c)) d + B (R.D a (C.vertical (R.D b c))) d := by
          simp only [map_add, LinearMap.add_apply]
    _ = -B (R.T b c) (R.T a d) + B (C.vertical (R.D a (C.vertical (R.D b c)))) d := by
          rw [hfirst, hsecond]
    _ = B (C.vertical (R.D a (C.vertical (R.D b c)))) d - B (R.T b c) (R.T a d) := by
          abel

theorem oneill_gauss_vertical_full (u v w z : E)
    (hu : C.P u = 0) (hv : C.P v = 0) (hw : C.P w = 0) (hz : C.P z = 0) :
    B (R.fullCurvature u v w) z =
      B (R.verticalCurvature u v w) z - B (R.T v w) (R.T u z) + B (R.T u w) (R.T v z) := by
  have h1 := R.fullCurvature_term_decomp u v w z hu hv hw hz
  have h2 := R.fullCurvature_term_decomp v u w z hv hu hw hz
  have hbr : C.vertical ⁅u, v⁆ = ⁅u, v⁆ :=
    R.vertical_eq_self (R.vertical_closed u v hu hv)
  have h3 : B (R.D ⁅u, v⁆ w) z = B (C.vertical (R.D (C.vertical ⁅u, v⁆) w)) z := by
    rw [hbr, R.pair_vertical _ z hz]
  simp only [fullCurvature, verticalCurvature, map_sub, LinearMap.sub_apply]
  rw [h1, h2, h3]
  abel

theorem oneill_gauss_vertical (u v : E) (hu : C.P u = 0) (hv : C.P v = 0) :
    B (R.fullCurvature u v v) u =
      B (R.verticalCurvature u v v) u + B (R.T u v) (R.T u v) - B (R.T u u) (R.T v v) := by
  have h := R.oneill_gauss_vertical_full u v v u hu hv hv hu
  rw [R.T_symm v u hv hu, R.symmetric (R.T v v) (R.T u u)] at h
  rw [h]
  abel

/-! ### Section 11: Full A-Tensor, Bianchi Identity, and Gauss-Codazzi-Ricci Equations -/

/-- Full O'Neill integrability tensor `A_op` on `E × E`, extending `A` on
horizontal-horizontal pairs and sending `(x, u)` with `x` horizontal and `u`
vertical to `P(D_x u)`. -/
def A_op (e f : E) : E :=
  C.vertical (R.D (C.P e) (C.P f)) + C.P (R.D (C.P e) (C.vertical f))

theorem A_op_eq_A_of_horiz (x y : E) (hx : C.P x = x) (hy : C.P y = y) :
    R.A_op x y = R.A x y := by
  have hy0 : C.vertical y = 0 := R.vertical_eq_zero hy
  simp [A_op, A, hx, hy, hy0]

theorem A_op_horiz_of_vert (x u : E) (hx : C.P x = x) (hu : C.P u = 0) :
    R.A_op x u = C.P (R.D x u) ∧ C.P (R.A_op x u) = R.A_op x u := by
  have huv : C.vertical u = u := R.vertical_eq_self hu
  have hA : R.A_op x u = C.P (R.D x u) := by
    rw [A_op, hx, hu, huv, map_zero]
    simp [OrthogonalCoarseGraining.vertical]
  exact ⟨hA, by rw [hA, C.idempotent]⟩

theorem A_op_zero_of_vert_left (u f : E) (hu : C.P u = 0) :
    R.A_op u f = 0 := by
  rw [A_op, hu, map_zero]
  simp [OrthogonalCoarseGraining.vertical]

theorem A_op_skew (x y z : E) (hx : C.P x = x) :
    B (R.A_op x y) z + B y (R.A_op x z) = 0 := by
  have hpair_v : ∀ a b : E, B (C.vertical a) b = B a (C.vertical b) := by
    intro a b
    simp only [OrthogonalCoarseGraining.vertical, map_sub, LinearMap.sub_apply,
      C.selfAdjoint]
  have hAy : B (R.A_op x y) z =
      B (R.D x (C.P y)) (C.vertical z) + B (R.D x (C.vertical y)) (C.P z) := by
    simp only [A_op, hx, map_add, LinearMap.add_apply]
    rw [hpair_v, C.selfAdjoint]
  have hAz : B y (R.A_op x z) =
      B (R.D x (C.P z)) (C.vertical y) + B (R.D x (C.vertical z)) (C.P y) := by
    rw [R.symmetric y (R.A_op x z)]
    simp only [A_op, hx, map_add, LinearMap.add_apply]
    rw [hpair_v, C.selfAdjoint]
  have hm1 := R.metric x (C.P y) (C.vertical z)
  have hm2 := R.metric x (C.vertical y) (C.P z)
  rw [R.symmetric (C.P y) (R.D x (C.vertical z))] at hm1
  rw [R.symmetric (C.vertical y) (R.D x (C.P z))] at hm2
  rw [hAy, hAz]
  calc
    (B (R.D x (C.P y)) (C.vertical z) + B (R.D x (C.vertical y)) (C.P z)) +
        (B (R.D x (C.P z)) (C.vertical y) + B (R.D x (C.vertical z)) (C.P y))
      = (B (R.D x (C.P y)) (C.vertical z) + B (R.D x (C.vertical z)) (C.P y)) +
          (B (R.D x (C.vertical y)) (C.P z) + B (R.D x (C.P z)) (C.vertical y)) := by abel
    _ = 0 + 0 := by rw [hm1, hm2]
    _ = 0 := add_zero 0

theorem T_zero_of_horiz_left (x v : E) (hx : C.P x = x) :
    R.T x v = 0 := by
  have hxv : C.vertical x = 0 := R.vertical_eq_zero hx
  rw [T, hxv, map_zero]
  simp [OrthogonalCoarseGraining.vertical]

/-- Left-invariant covariant derivative of a bilinear operator `S : E → E → E`
along `a : E`: `(∇_a S)(b, c) = D_a (S b c) - S (D_a b) c - S b (D_a c)`. -/
def covDeriv (a : E) (S : E → E → E) (b c : E) : E :=
  R.D a (S b c) - S (R.D a b) c - S b (R.D a c)

theorem first_bianchi (a b c : E) :
    R.fullCurvature a b c + R.fullCurvature b c a + R.fullCurvature c a b = 0 := by
  have h1 : R.D a (R.D b c - R.D c b) = R.D a ⁅b, c⁆ := by rw [R.torsion b c]
  have h2 : R.D b (R.D c a - R.D a c) = R.D b ⁅c, a⁆ := by rw [R.torsion c a]
  have h3 : R.D c (R.D a b - R.D b a) = R.D c ⁅a, b⁆ := by rw [R.torsion a b]
  have hsum :
      R.fullCurvature a b c + R.fullCurvature b c a + R.fullCurvature c a b =
        (R.D a ⁅b, c⁆ - R.D ⁅b, c⁆ a) +
        (R.D b ⁅c, a⁆ - R.D ⁅c, a⁆ b) +
        (R.D c ⁅a, b⁆ - R.D ⁅a, b⁆ c) := by
    simp only [fullCurvature, map_sub] at h1 h2 h3 ⊢
    rw [← h1, ← h2, ← h3]
    abel
  rw [hsum, R.torsion a ⁅b, c⁆, R.torsion b ⁅c, a⁆, R.torsion c ⁅a, b⁆]
  have hj := leibniz_lie a b c
  have hca : ⁅c, ⁅a, b⁆⁆ = -⁅⁅a, b⁆, c⁆ := (lie_skew _ _).symm
  have hbc : ⁅b, ⁅c, a⁆⁆ = -⁅b, ⁅a, c⁆⁆ := by rw [← lie_skew c a, lie_neg]
  rw [hj, hca, hbc]
  abel

private lemma pair_D_vert_horiz (v z w : E)
    (hv : C.P v = 0) (hz : C.P z = z) (hw : C.P w = w) :
    B (R.D v z) w = -B v (R.A z w) := by
  have hm := R.mixed_connection z w v hz hw hv
  rw [R.symmetric w (R.D z v), R.symmetric w (R.D v z)] at hm
  rw [← hm]
  have hmet := R.metric z v w
  rw [← R.vertical_pair v (R.D z w) hv] at hmet
  exact eq_neg_of_add_eq_zero_left hmet

theorem oneill_gauss_horizontal_full (x y z w : E)
    (hx : C.P x = x) (hy : C.P y = y) (hz : C.P z = z) (hw : C.P w = w) :
    B (R.horizontalCurvature x y z) w =
      B (R.fullCurvature x y z) w - 2 * B (R.A x y) (R.A z w) +
        B (R.A y z) (R.A x w) - B (R.A x z) (R.A y w) := by
  have hdiff := congrArg (fun u : E => B u w) (R.curvature_difference x y z)
  simp only [map_sub, map_add, map_neg, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.neg_apply, R.pair_horizontal _ _ hw] at hdiff
  have h1 : B (R.D x (R.A y z)) w = -B (R.A y z) (R.A x w) := by
    have hmet := R.metric x (R.A y z) w
    rw [← R.vertical_pair (R.A y z) (R.D x w) (R.A_vertical y z)] at hmet
    exact eq_neg_of_add_eq_zero_left hmet
  have h2 : B (R.D y (R.A x z)) w = -B (R.A x z) (R.A y w) := by
    have hmet := R.metric y (R.A x z) w
    rw [← R.vertical_pair (R.A x z) (R.D y w) (R.A_vertical x z)] at hmet
    exact eq_neg_of_add_eq_zero_left hmet
  have h3 : B (R.D (C.vertical ⁅x, y⁆) z) w = -2 * B (R.A x y) (R.A z w) := by
    rw [R.vertical_bracket x y hx hy, map_add, LinearMap.add_apply, map_add,
      LinearMap.add_apply, R.pair_D_vert_horiz (R.A x y) z w (R.A_vertical x y) hz hw,
      ← two_mul, neg_mul, mul_neg]
  rw [h1, h2, h3] at hdiff
  calc
    B (R.horizontalCurvature x y z) w
        = (B (R.horizontalCurvature x y z) w - B (R.fullCurvature x y z) w) +
            B (R.fullCurvature x y z) w := by abel
    _ = (-(-B (R.A y z) (R.A x w)) + -B (R.A x z) (R.A y w) +
            -2 * B (R.A x y) (R.A z w)) + B (R.fullCurvature x y z) w := by rw [hdiff]
    _ = B (R.fullCurvature x y z) w - 2 * B (R.A x y) (R.A z w) +
            B (R.A y z) (R.A x w) - B (R.A x z) (R.A y w) := by
          rw [neg_neg, neg_mul]; abel

private lemma T_add_left (a b c : E) : R.T (a + b) c = R.T a c + R.T b c := by
  simp only [T, OrthogonalCoarseGraining.vertical, map_add, map_sub,
    LinearMap.add_apply, LinearMap.sub_apply]
  abel

private lemma T_sub_left (a b c : E) : R.T (a - b) c = R.T a c - R.T b c := by
  simp only [T, OrthogonalCoarseGraining.vertical, map_sub, LinearMap.sub_apply]
  abel

private lemma T_add_right (a b c : E) : R.T a (b + c) = R.T a b + R.T a c := by
  simp only [T, OrthogonalCoarseGraining.vertical, map_add, map_sub,
    LinearMap.add_apply, LinearMap.sub_apply]
  abel

private lemma T_left_vertical (a c : E) : R.T (C.vertical a) c = R.T a c := by
  have hv : C.vertical (C.vertical a) = C.vertical a :=
    R.vertical_eq_self (C.vertical_killed a)
  simp only [T, hv]

private lemma A_op_add_right (a b c : E) :
    R.A_op a (b + c) = R.A_op a b + R.A_op a c := by
  simp only [A_op, OrthogonalCoarseGraining.vertical, map_add, map_sub,
    LinearMap.add_apply, LinearMap.sub_apply]
  abel

private lemma codazzi_vert_covDeriv_pair (u v w x : E)
    (hu : C.P u = 0) (hv : C.P v = 0) (hw : C.P w = 0) (hx : C.P x = x) :
    B (R.covDeriv u R.T v w) x =
      B (R.D u (R.D v w)) x - B (R.D u (C.vertical (R.D v w))) x -
        B (R.T (R.D u v) w) x - B (R.D v (C.vertical (R.D u w))) x := by
  have hTvw : R.T v w = R.D v w - C.vertical (R.D v w) := by
    rw [(R.T_horizontal_of_vertical v w hv hw).1]
    simp [OrthogonalCoarseGraining.vertical]
  have hDuw : R.D u w = R.T u w + C.vertical (R.D u w) := by
    rw [(R.T_horizontal_of_vertical u w hu hw).1]
    exact (C.decomposition (R.D u w)).symm
  have hTv_vert : C.P (R.T v (R.T u w)) = 0 :=
    (R.T_vertical_of_horiz v (R.T u w) hv (R.T_horizontal_of_vertical u w hu hw).2).2
  have hTv_hor : R.T v (C.vertical (R.D u w)) = C.P (R.D v (C.vertical (R.D u w))) :=
    (R.T_horizontal_of_vertical v (C.vertical (R.D u w)) hv (C.vertical_killed _)).1
  have hTvDuw : B (R.T v (R.D u w)) x = B (R.D v (C.vertical (R.D u w))) x := by
    conv_lhs => rw [hDuw]
    rw [R.T_add_right, map_add, LinearMap.add_apply,
      R.symmetric (R.T v (R.T u w)) x, R.horizontal_orthogonal x _ hx hTv_vert,
      zero_add, hTv_hor, R.pair_horizontal _ x hx]
  simp only [covDeriv, hTvw, map_sub, LinearMap.sub_apply, hTvDuw]

theorem oneill_codazzi_vertical (u v w x : E)
    (hu : C.P u = 0) (hv : C.P v = 0) (hw : C.P w = 0) (hx : C.P x = x) :
    B (R.fullCurvature u v w) x =
      B (R.covDeriv u R.T v w - R.covDeriv v R.T u w) x := by
  have hc1 := R.codazzi_vert_covDeriv_pair u v w x hu hv hw hx
  have hc2 := R.codazzi_vert_covDeriv_pair v u w x hv hu hw hx
  have hTbr : R.T (R.D u v) w - R.T (R.D v u) w = R.T ⁅u, v⁆ w := by
    rw [← R.T_sub_left, R.torsion u v]
  have hbr_vert : C.P ⁅u, v⁆ = 0 := R.vertical_closed u v hu hv
  have hTbr_pair : B (R.T ⁅u, v⁆ w) x = B (R.D ⁅u, v⁆ w) x := by
    rw [(R.T_horizontal_of_vertical ⁅u, v⁆ w hbr_vert hw).1, R.pair_horizontal _ x hx]
  simp only [fullCurvature, map_sub, LinearMap.sub_apply] at hc1 hc2 ⊢
  rw [hc1, hc2]
  have hsub : B (R.T (R.D u v) w) x - B (R.T (R.D v u) w) x = B (R.D ⁅u, v⁆ w) x := by
    rw [← LinearMap.sub_apply, ← map_sub, hTbr, hTbr_pair]
  rw [← hsub]
  abel

private lemma codazzi_horiz_covDeriv_pair (x y z u : E)
    (hy : C.P y = y) (hz : C.P z = z) (hu : C.P u = 0) :
    B (R.covDeriv x R.A_op y z) u =
      B (R.D x (R.D y z)) u - B (R.D x (C.P (R.D y z))) u -
        B (R.D (C.P (R.D x y)) z) u - B (R.D y (C.P (R.D x z))) u := by
  have hAyz : R.A_op y z = R.D y z - C.P (R.D y z) := by
    rw [R.A_op_eq_A_of_horiz y z hy hz, A]
    rfl
  have hADxy : R.A_op (R.D x y) z = C.vertical (R.D (C.P (R.D x y)) z) := by
    simp [A_op, hz, R.vertical_eq_zero hz]
  have hDxz : R.D x z = C.P (R.D x z) + C.vertical (R.D x z) :=
    (C.decomposition (R.D x z)).symm
  have hAyDxz : B (R.A_op y (R.D x z)) u = B (R.D y (C.P (R.D x z))) u := by
    conv_lhs => rw [hDxz]
    rw [R.A_op_add_right, R.A_op_eq_A_of_horiz y (C.P (R.D x z)) hy (C.idempotent _),
      (R.A_op_horiz_of_vert y (C.vertical (R.D x z)) hy (C.vertical_killed _)).1,
      map_add, LinearMap.add_apply,
      R.horizontal_orthogonal _ u (C.idempotent _) hu, add_zero, A, R.pair_vertical _ u hu]
  simp only [covDeriv, hAyz, map_sub, LinearMap.sub_apply, hADxy, R.pair_vertical _ u hu,
    hAyDxz]

private lemma pair_D_vert_horiz_T (v z u : E)
    (hv : C.P v = 0) (hz : C.P z = z) (hu : C.P u = 0) :
    B (R.D v z) u = B v (R.T u z) := by
  calc
    B (R.D v z) u = B (C.vertical (R.D v z)) u := (R.pair_vertical _ u hu).symm
    _ = B (R.T v z) u := by rw [(R.T_vertical_of_horiz v z hv hz).1]
    _ = -B z (R.T v u) := eq_neg_of_add_eq_zero_left (R.T_skew v z u hv)
    _ = -B (R.T u v) z := by rw [R.symmetric z (R.T v u), R.T_symm v u hv hu]
    _ = B v (R.T u z) := (eq_neg_of_add_eq_zero_right (R.T_skew u v z hu)).symm

theorem oneill_codazzi_horizontal_diff (x y z u : E)
    (hx : C.P x = x) (hy : C.P y = y) (hz : C.P z = z) (hu : C.P u = 0) :
    B (R.fullCurvature x y z) u =
      B (R.covDeriv x R.A_op y z - R.covDeriv y R.A_op x z) u -
        2 * B (R.A x y) (R.T u z) := by
  have hc1 := R.codazzi_horiz_covDeriv_pair x y z u hy hz hu
  have hc2 := R.codazzi_horiz_covDeriv_pair y x z u hx hz hu
  have hPbr : B (R.D (C.P (R.D x y)) z) u - B (R.D (C.P (R.D y x)) z) u =
      B (R.D (C.P ⁅x, y⁆) z) u := by
    have heq : R.D (C.P (R.D x y)) z - R.D (C.P (R.D y x)) z = R.D (C.P ⁅x, y⁆) z := by
      rw [← R.torsion x y, map_sub, map_sub, LinearMap.sub_apply]
    rw [← LinearMap.sub_apply, ← map_sub, heq]
  have hVbr : B (R.D (C.vertical ⁅x, y⁆) z) u = 2 * B (R.A x y) (R.T u z) := by
    rw [R.vertical_bracket x y hx hy, map_add, LinearMap.add_apply, map_add,
      LinearMap.add_apply, R.pair_D_vert_horiz_T (R.A x y) z u (R.A_vertical x y) hz hu,
      two_mul]
  have hfull :
      B (R.fullCurvature x y z) u =
        B (R.D x (R.D y z)) u - B (R.D y (R.D x z)) u -
          B (R.D (C.P ⁅x, y⁆) z) u - B (R.D (C.vertical ⁅x, y⁆) z) u := by
    have hsplit : ⁅x, y⁆ = C.P ⁅x, y⁆ + C.vertical ⁅x, y⁆ := (C.decomposition ⁅x, y⁆).symm
    simp only [fullCurvature, map_sub, LinearMap.sub_apply]
    conv_lhs => rw [hsplit, map_add, LinearMap.add_apply, map_add, LinearMap.add_apply]
    abel
  simp only [map_sub, LinearMap.sub_apply] at hc1 hc2 ⊢
  rw [hc1, hc2, hfull, hVbr, ← hPbr]
  abel

private lemma covDeriv_A_op_skew (z x y u : E)
    (hx : C.P x = x) (hy : C.P y = y) (hu : C.P u = 0) :
    B (R.covDeriv z R.A_op x y) u + B (R.covDeriv z R.A_op y x) u = 0 := by
  have hAxy : R.A_op x y + R.A_op y x = 0 := by
    rw [R.A_op_eq_A_of_horiz x y hx hy, R.A_op_eq_A_of_horiz y x hy hx]
    exact R.A_skew_sum x y hx hy
  have hpair_sym : ∀ a b : E, C.P b = b →
      B (R.A_op a b) u + B (R.A_op b a) u = 0 := by
    intro a b hb
    have ha1 : R.A_op a b = R.A (C.P a) b := by
      simp [A_op, A, hb, R.vertical_eq_zero hb]
    have ha : a = C.P a + C.vertical a := (C.decomposition a).symm
    have ha2 : B (R.A_op b a) u = B (R.A b (C.P a)) u := by
      conv_lhs => rw [ha]
      rw [R.A_op_add_right, R.A_op_eq_A_of_horiz b (C.P a) hb (C.idempotent _),
        (R.A_op_horiz_of_vert b (C.vertical a) hb (C.vertical_killed _)).1,
        map_add, LinearMap.add_apply,
        R.horizontal_orthogonal _ u (C.idempotent _) hu, add_zero]
    rw [ha1, ha2, ← LinearMap.add_apply, ← map_add,
      R.A_skew_sum (C.P a) b (C.idempotent _) hb, map_zero, LinearMap.zero_apply]
  have hp1 := hpair_sym (R.D z x) y hy
  have hp2 := hpair_sym (R.D z y) x hx
  simp only [covDeriv, map_sub, LinearMap.sub_apply]
  have hD : B (R.D z (R.A_op x y)) u + B (R.D z (R.A_op y x)) u = 0 := by
    rw [← LinearMap.add_apply, ← map_add, ← map_add, hAxy, map_zero, map_zero,
      LinearMap.zero_apply]
  calc
    (B (R.D z (R.A_op x y)) u - B (R.A_op (R.D z x) y) u - B (R.A_op x (R.D z y)) u) +
        (B (R.D z (R.A_op y x)) u - B (R.A_op (R.D z y) x) u - B (R.A_op y (R.D z x)) u)
      = (B (R.D z (R.A_op x y)) u + B (R.D z (R.A_op y x)) u) -
          (B (R.A_op (R.D z x) y) u + B (R.A_op y (R.D z x)) u) -
          (B (R.A_op (R.D z y) x) u + B (R.A_op x (R.D z y)) u) := by abel
    _ = 0 - 0 - 0 := by rw [hD, hp1, hp2]
    _ = 0 := by rw [sub_zero, sub_zero]

theorem oneill_codazzi_horizontal (x y z u : E)
    (hx : C.P x = x) (hy : C.P y = y) (hz : C.P z = z) (hu : C.P u = 0) :
    B (R.fullCurvature x y z) u =
      -B (R.covDeriv z R.A_op x y) u - B (R.A x y) (R.T u z) +
        B (R.A y z) (R.T u x) + B (R.A z x) (R.T u y) := by
  have h1 := R.oneill_codazzi_horizontal_diff x y z u hx hy hz hu
  have h2 := R.oneill_codazzi_horizontal_diff y z x u hy hz hx hu
  have h3 := R.oneill_codazzi_horizontal_diff z x y u hz hx hy hu
  have hbi := congrArg (fun v : E => B v u) (R.first_bianchi x y z)
  simp only [map_add, LinearMap.add_apply, map_zero, LinearMap.zero_apply] at hbi
  have hsx := R.covDeriv_A_op_skew x z y u hz hy hu
  have hsy := R.covDeriv_A_op_skew y x z u hx hz hu
  have hsz := R.covDeriv_A_op_skew z y x u hy hx hu
  simp only [map_sub, LinearMap.sub_apply] at h1 h2 h3
  have h2B :
      2 * B (R.fullCurvature x y z) u =
        2 * (-B (R.covDeriv z R.A_op x y) u - B (R.A x y) (R.T u z) +
          B (R.A y z) (R.T u x) + B (R.A z x) (R.T u y)) := by
    have h123 :
        B (R.fullCurvature x y z) u - B (R.fullCurvature y z x) u -
          B (R.fullCurvature z x y) u =
        2 * B (R.fullCurvature x y z) u := by
      have hsum : B (R.fullCurvature y z x) u + B (R.fullCurvature z x y) u =
          -B (R.fullCurvature x y z) u := by
        rw [add_assoc] at hbi
        exact eq_neg_of_add_eq_zero_right hbi
      rw [sub_sub, hsum, sub_neg_eq_add, two_mul]
    have hsx' : B (R.covDeriv x R.A_op y z) u + B (R.covDeriv x R.A_op z y) u = 0 := by
      rw [add_comm]
      exact hsx
    have hsz' : B (R.covDeriv z R.A_op y x) u = -B (R.covDeriv z R.A_op x y) u :=
      eq_neg_of_add_eq_zero_left hsz
    have hrhs :
        (B (R.covDeriv x R.A_op y z) u - B (R.covDeriv y R.A_op x z) u -
            2 * B (R.A x y) (R.T u z)) -
          (B (R.covDeriv y R.A_op z x) u - B (R.covDeriv z R.A_op y x) u -
            2 * B (R.A y z) (R.T u x)) -
          (B (R.covDeriv z R.A_op x y) u - B (R.covDeriv x R.A_op z y) u -
            2 * B (R.A z x) (R.T u y)) =
        2 * (-B (R.covDeriv z R.A_op x y) u - B (R.A x y) (R.T u z) +
          B (R.A y z) (R.T u x) + B (R.A z x) (R.T u y)) := by
      rw [hsz', two_mul (B (R.A x y) (R.T u z)), two_mul (B (R.A y z) (R.T u x)),
        two_mul (B (R.A z x) (R.T u y)), two_mul]
      calc
        (B (R.covDeriv x R.A_op y z) u - B (R.covDeriv y R.A_op x z) u -
            (B (R.A x y) (R.T u z) + B (R.A x y) (R.T u z))) -
          (B (R.covDeriv y R.A_op z x) u - -B (R.covDeriv z R.A_op x y) u -
            (B (R.A y z) (R.T u x) + B (R.A y z) (R.T u x))) -
          (B (R.covDeriv z R.A_op x y) u - B (R.covDeriv x R.A_op z y) u -
            (B (R.A z x) (R.T u y) + B (R.A z x) (R.T u y)))
          = (B (R.covDeriv x R.A_op y z) u + B (R.covDeriv x R.A_op z y) u) -
              (B (R.covDeriv y R.A_op x z) u + B (R.covDeriv y R.A_op z x) u) +
              ((-B (R.covDeriv z R.A_op x y) u - B (R.A x y) (R.T u z) +
                  B (R.A y z) (R.T u x) + B (R.A z x) (R.T u y)) +
                (-B (R.covDeriv z R.A_op x y) u - B (R.A x y) (R.T u z) +
                  B (R.A y z) (R.T u x) + B (R.A z x) (R.T u y))) := by abel
        _ = 0 - 0 + _ := by rw [hsx', hsy]
        _ = _ := by rw [sub_zero, zero_add]
    calc
      2 * B (R.fullCurvature x y z) u
          = B (R.fullCurvature x y z) u - B (R.fullCurvature y z x) u -
              B (R.fullCurvature z x y) u := h123.symm
      _ = _ := by rw [h1, h2, h3]; exact hrhs
  exact mul_left_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0) h2B

theorem oneill_ricci (x y u v : E)
    (hx : C.P x = x) (hy : C.P y = y) (hu : C.P u = 0) (hv : C.P v = 0) :
    B (R.fullCurvature x u y) v =
      B (R.covDeriv x R.T u y - R.covDeriv u R.A_op x y) v -
        B (R.A_op x u) (R.A_op y v) + B (R.T u x) (R.T v y) := by
  have hTuy : R.T u y = R.D u y - C.P (R.D u y) := by
    rw [(R.T_vertical_of_horiz u y hu hy).1]
    rfl
  have hDxTuy : B (R.D x (R.T u y)) v =
      B (R.D x (R.D u y)) v - B (R.D x (C.P (R.D u y))) v := by
    simp only [hTuy, map_sub, LinearMap.sub_apply]
  have hbr_vert : C.P ⁅x, u⁆ = 0 := R.projectable x u hx hu
  have hDxu_vert : C.vertical (R.D x u) = ⁅x, u⁆ + R.T u x := by
    have ht := R.torsion x u
    have hDux : C.vertical (R.D u x) = R.T u x := (R.T_vertical_of_horiz u x hu hx).1.symm
    have h1 : C.vertical (R.D x u) - C.vertical (R.D u x) = C.vertical ⁅x, u⁆ := by
      simp only [← ht, OrthogonalCoarseGraining.vertical, map_sub]
      abel
    rw [R.vertical_eq_self hbr_vert, hDux] at h1
    exact eq_add_of_sub_eq h1
  have hTTux : B (R.D (R.T u x) y) v = B (R.T u x) (R.T v y) := by
    have hTux_v : C.P (R.T u x) = 0 := (R.T_vertical_of_horiz u x hu hx).2
    have hmet := R.metric (R.T u x) y v
    have hTv : B (R.D (R.T u x) v) y = B (R.T (R.T u x) v) y := by
      rw [(R.T_horizontal_of_vertical (R.T u x) v hTux_v hv).1, R.pair_horizontal _ y hy]
    have hsym : B (R.T (R.T u x) v) y = B (R.T v (R.T u x)) y := by
      rw [R.T_symm (R.T u x) v hTux_v hv]
    have hsk := R.T_skew v (R.T u x) y hv
    rw [R.symmetric y (R.D (R.T u x) v), hTv, hsym] at hmet
    have h1 : B (R.D (R.T u x) y) v = -B (R.T v (R.T u x)) y :=
      eq_neg_of_add_eq_zero_left hmet
    have h2 : B (R.T v (R.T u x)) y = -B (R.T u x) (R.T v y) :=
      eq_neg_of_add_eq_zero_left hsk
    rw [h1, h2, neg_neg]
  have hTDxu : B (R.T (R.D x u) y) v = B (R.D ⁅x, u⁆ y) v + B (R.T u x) (R.T v y) := by
    have hTux_v : C.P (R.T u x) = 0 := (R.T_vertical_of_horiz u x hu hx).2
    rw [← R.T_left_vertical (R.D x u) y, hDxu_vert, R.T_add_left, map_add,
      LinearMap.add_apply, (R.T_vertical_of_horiz ⁅x, u⁆ y hbr_vert hy).1,
      (R.T_vertical_of_horiz (R.T u x) y hTux_v hy).1,
      R.pair_vertical _ v hv, R.pair_vertical _ v hv, hTTux]
  have hDxy : R.D x y = C.P (R.D x y) + R.A x y := (C.decomposition (R.D x y)).symm
  have hTuDxy : B (R.T u (R.D x y)) v = B (R.D u (C.P (R.D x y))) v := by
    have hhor : C.P (R.T u (R.A x y)) = R.T u (R.A x y) :=
      (R.T_horizontal_of_vertical u (R.A x y) hu (R.A_vertical x y)).2
    conv_lhs => rw [hDxy]
    rw [R.T_add_right, map_add, LinearMap.add_apply,
      (R.T_vertical_of_horiz u (C.P (R.D x y)) hu (C.idempotent _)).1,
      R.pair_vertical _ v hv, R.horizontal_orthogonal _ v hhor hv, add_zero]
  have hDuAxy : B (R.D u (R.A_op x y)) v =
      B (R.D u (R.D x y)) v - B (R.D u (C.P (R.D x y))) v := by
    rw [R.A_op_eq_A_of_horiz x y hx hy]
    change B (R.D u (R.D x y - C.P (R.D x y))) v = _
    simp only [map_sub, LinearMap.sub_apply]
  have hADux : B (R.A_op (R.D u x) y) v = B (R.A_op x u) (R.A_op y v) := by
    have hPeq : C.P (R.D u x) = R.A_op x u := by
      have h1 : C.P (R.D x u) - C.P (R.D u x) = C.P ⁅x, u⁆ := by
        rw [← R.torsion x u, map_sub]
      rw [hbr_vert, sub_eq_zero] at h1
      rw [← h1, (R.A_op_horiz_of_vert x u hx hu).1]
    have hAxu_h : C.P (R.A_op x u) = R.A_op x u := (R.A_op_horiz_of_vert x u hx hu).2
    have hA_eq : R.A_op (R.D u x) y = R.A (R.A_op x u) y := by
      simp [A_op, A, hy, R.vertical_eq_zero hy, hPeq]
    have hmet := R.metric y (R.A_op x u) v
    have hAyv : R.A_op y v = C.P (R.D y v) := (R.A_op_horiz_of_vert y v hy hv).1
    rw [R.symmetric (R.A_op x u) (R.D y v), ← R.pair_horizontal (R.D y v) (R.A_op x u) hAxu_h,
      R.symmetric (C.P (R.D y v)) (R.A_op x u), ← hAyv] at hmet
    rw [hA_eq, R.A_skew y (R.A_op x u) hy hAxu_h, map_neg, LinearMap.neg_apply,
      A, R.pair_vertical _ v hv, eq_neg_of_add_eq_zero_left hmet, neg_neg]
  have hAxDuy : B (R.A_op x (R.D u y)) v = B (R.D x (C.P (R.D u y))) v := by
    have hDuy : R.D u y = C.P (R.D u y) + C.vertical (R.D u y) :=
      (C.decomposition (R.D u y)).symm
    conv_lhs => rw [hDuy]
    rw [R.A_op_add_right, R.A_op_eq_A_of_horiz x (C.P (R.D u y)) hx (C.idempotent _),
      (R.A_op_horiz_of_vert x (C.vertical (R.D u y)) hx (C.vertical_killed _)).1,
      map_add, LinearMap.add_apply,
      R.horizontal_orthogonal _ v (C.idempotent _) hv, add_zero, A, R.pair_vertical _ v hv]
  simp only [covDeriv, fullCurvature, map_sub, LinearMap.sub_apply]
  rw [hDxTuy, hTDxu, hTuDxy, hDuAxy, hADux, hAxDuy]
  abel

end Reduction

end AbstractReduction

/-! ### Constructive Inhabitant Witness (Trap T17) -/

/-- Dedicated 1D abelian Lie-algebra carrier on `ℝ` avoiding typeclass diamonds
with any ambient `LieRing ℝ` instance. -/
@[ext]
structure AbelianLieReal where
  val : ℝ

instance : Inhabited AbelianLieReal := ⟨⟨0⟩⟩

instance : AddCommGroup AbelianLieReal where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n * x.val⟩
  zsmul n x := ⟨n * x.val⟩
  add_assoc x y z := by ext; exact add_assoc _ _ _
  zero_add x := by ext; exact zero_add _
  add_zero x := by ext; exact add_zero _
  nsmul_zero x := by ext; change ((0 : ℕ) : ℝ) * x.val = 0; simp
  nsmul_succ n x := by
    ext
    change ((n + 1 : ℕ) : ℝ) * x.val = (n : ℝ) * x.val + x.val
    push_cast
    ring
  zsmul_zero' x := by ext; change ((0 : ℤ) : ℝ) * x.val = 0; simp
  zsmul_succ' n x := by
    ext
    change ((Int.ofNat n.succ : ℤ) : ℝ) * x.val = ((n : ℤ) : ℝ) * x.val + x.val
    rw [Int.ofNat_eq_natCast]
    push_cast
    ring
  zsmul_neg' n x := by
    ext
    change ((Int.negSucc n : ℤ) : ℝ) * x.val = -(((n.succ : ℤ) : ℝ) * x.val)
    push_cast
    ring
  sub_eq_add_neg x y := by ext; exact sub_eq_add_neg _ _
  neg_add_cancel x := by ext; exact neg_add_cancel _
  add_comm x y := by ext; exact add_comm _ _

instance : Module ℝ AbelianLieReal where
  smul r x := ⟨r * x.val⟩
  one_smul x := by ext; change (1 : ℝ) * x.val = x.val; exact one_mul _
  mul_smul r s x := by ext; change (r * s) * x.val = r * (s * x.val); exact mul_assoc _ _ _
  smul_zero r := by ext; change r * 0 = 0; exact mul_zero _
  smul_add r x y := by ext; change r * (x.val + y.val) = r * x.val + r * y.val; exact mul_add _ _ _
  add_smul r s x := by ext; change (r + s) * x.val = r * x.val + s * x.val; exact add_mul _ _ _
  zero_smul x := by ext; change (0 : ℝ) * x.val = 0; exact zero_mul _

instance : LieRing AbelianLieReal where
  bracket _ _ := ⟨0⟩
  add_lie _ _ _ := by ext; change (0 : ℝ) = 0 + 0; ring
  lie_add _ _ _ := by ext; change (0 : ℝ) = 0 + 0; ring
  lie_self _ := by ext; rfl
  leibniz_lie _ _ _ := by ext; change (0 : ℝ) = 0 + 0; ring

instance : LieAlgebra ℝ AbelianLieReal where
  lie_smul r _ _ := by ext; change (0 : ℝ) = r * 0; ring

/-- Symmetric positive-definite bilinear form on `AbelianLieReal`. -/
def abelianLieBilin : LinearMap.BilinForm ℝ AbelianLieReal where
  toFun x :=
    { toFun := fun y => x.val * y.val
      map_add' := fun y z => by
        show x.val * (y.val + z.val) = x.val * y.val + x.val * z.val
        exact mul_add _ _ _
      map_smul' := fun r y => by
        show x.val * (r * y.val) = r * (x.val * y.val)
        exact mul_left_comm _ _ _ }
  map_add' x y := by
    ext z
    show (x.val + y.val) * z.val = x.val * z.val + y.val * z.val
    exact add_mul _ _ _
  map_smul' r x := by
    ext z
    show (r * x.val) * z.val = r * (x.val * z.val)
    exact mul_assoc _ _ _

/-- Identity orthogonal coarse-graining on `AbelianLieReal`. -/
def abelianLieCoarseGraining : OrthogonalCoarseGraining abelianLieBilin where
  P := LinearMap.id
  idempotent _ := rfl
  selfAdjoint _ _ := rfl

/-- Constructive `Inhabited` instance for `Reduction` (Trap T17). -/
instance : Inhabited (Reduction abelianLieBilin abelianLieCoarseGraining) where
  default :=
    { D := 0
      symmetric := fun x y => by show x.val * y.val = y.val * x.val; ring
      positive := fun x hx => by
        have hval : x.val ≠ 0 := fun h => hx (by ext; exact h)
        show 0 < x.val * x.val
        exact mul_self_pos.mpr hval
      metric := fun _ _ _ => by simp
      torsion := fun _ _ => by ext; change (0 - 0 : ℝ) = 0; ring
      projectable := fun _ _ _ _ => by ext; rfl
      vertical_closed := fun _ _ _ _ => by ext; rfl }

/-! ### Non-Flat Solvable Vertical-Fiber Witness (`SolvableFiberLie`) -/

/-- Dedicated 3D solvable Lie-algebra carrier `ℝ e₀ ⋉ aff(1)` on `Fin 3 → ℝ`,
avoiding typeclass diamonds with any ambient `LieRing (Fin 3 → ℝ)` instance.
Basis `e₀` is horizontal (`P = diag(1, 0, 0)`) and `e₁, e₂` span a non-flat
vertical fiber (`[e₀, e₂] = e₂`, `[e₁, e₂] = e₂`, `[e₀, e₁] = 0`). -/
@[ext]
structure SolvableFiberLie where
  coords : Fin 3 → ℝ

namespace SolvableFiberLie

instance : Inhabited SolvableFiberLie := ⟨⟨0⟩⟩

instance : AddCommGroup SolvableFiberLie where
  add x y := ⟨x.coords + y.coords⟩
  zero := ⟨0⟩
  neg x := ⟨-x.coords⟩
  sub x y := ⟨x.coords - y.coords⟩
  nsmul n x := ⟨fun i => (n : ℝ) * x.coords i⟩
  zsmul n x := ⟨fun i => (n : ℝ) * x.coords i⟩
  add_assoc x y z := by ext i; exact add_assoc _ _ _
  zero_add x := by ext i; exact zero_add _
  add_zero x := by ext i; exact add_zero _
  nsmul_zero x := by ext i; change ((0 : ℕ) : ℝ) * x.coords i = 0; simp
  nsmul_succ n x := by
    ext i
    change ((n + 1 : ℕ) : ℝ) * x.coords i = (n : ℝ) * x.coords i + x.coords i
    push_cast
    ring
  zsmul_zero' x := by ext i; change ((0 : ℤ) : ℝ) * x.coords i = 0; simp
  zsmul_succ' n x := by
    ext i
    change ((Int.ofNat n.succ : ℤ) : ℝ) * x.coords i = ((n : ℤ) : ℝ) * x.coords i + x.coords i
    rw [Int.ofNat_eq_natCast]
    push_cast
    ring
  zsmul_neg' n x := by
    ext i
    change ((Int.negSucc n : ℤ) : ℝ) * x.coords i = -(((n.succ : ℤ) : ℝ) * x.coords i)
    push_cast
    ring
  sub_eq_add_neg x y := by ext i; exact sub_eq_add_neg _ _
  neg_add_cancel x := by ext i; exact neg_add_cancel _
  add_comm x y := by ext i; exact add_comm _ _

instance : Module ℝ SolvableFiberLie where
  smul r x := ⟨fun i => r * x.coords i⟩
  one_smul x := by ext i; exact one_mul _
  mul_smul r s x := by ext i; exact mul_assoc _ _ _
  smul_zero r := by ext i; exact mul_zero _
  smul_add r x y := by ext i; exact mul_add _ _ _
  add_smul r s x := by ext i; exact add_mul _ _ _
  zero_smul x := by ext i; exact zero_mul _

@[simp] theorem add_coords (x y : SolvableFiberLie) (i : Fin 3) :
    (x + y).coords i = x.coords i + y.coords i := rfl
@[simp] theorem zero_coords (i : Fin 3) : (0 : SolvableFiberLie).coords i = 0 := rfl
@[simp] theorem neg_coords (x : SolvableFiberLie) (i : Fin 3) :
    (-x).coords i = -x.coords i := rfl
@[simp] theorem sub_coords (x y : SolvableFiberLie) (i : Fin 3) :
    (x - y).coords i = x.coords i - y.coords i := rfl
@[simp] theorem smul_coords (r : ℝ) (x : SolvableFiberLie) (i : Fin 3) :
    (r • x).coords i = r * x.coords i := rfl

instance : LieRing SolvableFiberLie where
  bracket x y := ⟨![0, 0, (x.coords 0 + x.coords 1) * y.coords 2 -
    (y.coords 0 + y.coords 1) * x.coords 2]⟩
  add_lie x y z := by
    ext i
    fin_cases i; simp; simp; (simp; ring)
  lie_add x y z := by
    ext i
    fin_cases i; simp; simp; (simp; ring)
  lie_self x := by
    ext i
    fin_cases i; simp; simp; simp
  leibniz_lie x y z := by
    ext i
    fin_cases i; simp; simp; (simp; ring)

@[simp] theorem bracket_coords (x y : SolvableFiberLie) (i : Fin 3) :
    ⁅x, y⁆.coords i = (![0, 0, (x.coords 0 + x.coords 1) * y.coords 2 -
      (y.coords 0 + y.coords 1) * x.coords 2] : Fin 3 → ℝ) i := rfl

instance : LieAlgebra ℝ SolvableFiberLie where
  lie_smul r x y := by
    ext i
    fin_cases i; simp; simp; (simp; ring)

def e0 : SolvableFiberLie := ⟨![1, 0, 0]⟩
def e1 : SolvableFiberLie := ⟨![0, 1, 0]⟩
def e2 : SolvableFiberLie := ⟨![0, 0, 1]⟩

@[simp] theorem e0_coords (i : Fin 3) : e0.coords i = (![1, 0, 0] : Fin 3 → ℝ) i := rfl
@[simp] theorem e1_coords (i : Fin 3) : e1.coords i = (![0, 1, 0] : Fin 3 → ℝ) i := rfl
@[simp] theorem e2_coords (i : Fin 3) : e2.coords i = (![0, 0, 1] : Fin 3 → ℝ) i := rfl

end SolvableFiberLie

/-- Euclidean inner product bilinear form on `SolvableFiberLie`. -/
def solvableBilin : LinearMap.BilinForm ℝ SolvableFiberLie where
  toFun x :=
    { toFun := fun y => ∑ i : Fin 3, x.coords i * y.coords i
      map_add' := fun y z => by
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        show x.coords i * (y.coords i + z.coords i) =
          x.coords i * y.coords i + x.coords i * z.coords i
        exact mul_add _ _ _
      map_smul' := fun r y => by
        simp only [smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        show x.coords i * (r * y.coords i) = r * (x.coords i * y.coords i)
        exact mul_left_comm _ _ _ }
  map_add' x y := by
    ext z
    simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    show (x.coords i + y.coords i) * z.coords i =
      x.coords i * z.coords i + y.coords i * z.coords i
    exact add_mul _ _ _
  map_smul' r x := by
    ext z
    simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul,
      Finset.mul_sum, RingHom.id_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    show (r * x.coords i) * z.coords i = r * (x.coords i * z.coords i)
    exact mul_assoc _ _ _

/-- Rank-1 orthogonal projector `P = diag(1, 0, 0)` on `SolvableFiberLie`. -/
def solvableCoarseGraining : OrthogonalCoarseGraining solvableBilin where
  P :=
    { toFun := fun x => ⟨![x.coords 0, 0, 0]⟩
      map_add' := fun x y => by
        ext i
        fin_cases i <;> simp
      map_smul' := fun r x => by
        ext i
        fin_cases i <;> simp }
  idempotent x := by
    ext i
    fin_cases i; rfl; rfl; rfl
  selfAdjoint x y := by
    show ∑ i : Fin 3, (![x.coords 0, 0, 0] : Fin 3 → ℝ) i * y.coords i =
      ∑ i : Fin 3, x.coords i * (![y.coords 0, 0, 0] : Fin 3 → ℝ) i
    simp [Fin.sum_univ_three]

/-- Levi-Civita connection `D` for the Euclidean metric on `SolvableFiberLie`:
`D x y = ![x₂ y₂, x₂ y₂, -x₂ (y₀ + y₁)]`. -/
def solvableConnection : SolvableFiberLie →ₗ[ℝ] SolvableFiberLie →ₗ[ℝ] SolvableFiberLie where
  toFun x :=
    { toFun := fun y =>
        ⟨![x.coords 2 * y.coords 2, x.coords 2 * y.coords 2,
          -x.coords 2 * (y.coords 0 + y.coords 1)]⟩
      map_add' := fun y z => by
        ext i
        fin_cases i <;> simp <;> ring
      map_smul' := fun r y => by
        ext i
        fin_cases i <;> simp <;> ring }
  map_add' x y := by
    ext z i
    fin_cases i <;> simp <;> ring
  map_smul' r x := by
    ext z i
    fin_cases i <;> simp <;> ring

/-- Certified O'Neill metric reduction on `SolvableFiberLie` with non-zero `T`
and intrinsically non-flat vertical fiber. -/
def solvableReduction : Reduction solvableBilin solvableCoarseGraining where
  D := solvableConnection
  symmetric x y := by
    show ∑ i : Fin 3, x.coords i * y.coords i = ∑ i : Fin 3, y.coords i * x.coords i
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  positive x hx := by
    have hcoords : x.coords ≠ 0 := fun h => hx (SolvableFiberLie.ext h)
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hcoords
    have hsq : 0 ≤ ∑ j : Fin 3, x.coords j * x.coords j :=
      Finset.sum_nonneg fun j _ => mul_self_nonneg (x.coords j)
    have hpos : 0 < x.coords i * x.coords i := mul_self_pos.mpr hi
    have hle : x.coords i * x.coords i ≤ ∑ j : Fin 3, x.coords j * x.coords j :=
      Finset.single_le_sum (fun j _ => mul_self_nonneg (x.coords j)) (Finset.mem_univ i)
    exact lt_of_lt_of_le hpos hle
  metric x y z := by
    show (∑ i : Fin 3, (solvableConnection x y).coords i * z.coords i) +
      (∑ i : Fin 3, y.coords i * (solvableConnection x z).coords i) = 0
    simp only [solvableConnection, LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  torsion x y := by
    ext i
    fin_cases i <;>
      simp [solvableConnection] <;>
      ring
  projectable x z hx hz := by
    ext i
    fin_cases i <;> rfl
  vertical_closed z w hz hw := by
    ext i
    fin_cases i <;> rfl

/-- Concrete non-flat vertical-fiber witness on `solvableReduction`:
1. non-zero extrinsic bending `T e₂ e₂ = e₀ ≠ 0` and `T e₂ e₀ = -e₂`,
2. intrinsically non-flat fiber `verticalCurvature e₁ e₂ e₂ = -e₁ ≠ 0` with
   sectional pairing `-1 ≠ 0`,
3. non-trivial Vertical Codazzi pairing `B (fullCurvature e₁ e₂ e₂) e₀ = -1 ≠ 0`,
4. non-trivial Mixed Ricci pairing `B (fullCurvature e₀ e₂ e₀) e₂ = 1 ≠ 0`. -/
theorem solvableFiber_nonflat_witness :
    solvableReduction.T SolvableFiberLie.e2 SolvableFiberLie.e2 = SolvableFiberLie.e0 ∧
    solvableReduction.T SolvableFiberLie.e2 SolvableFiberLie.e2 ≠ 0 ∧
    solvableReduction.T SolvableFiberLie.e2 SolvableFiberLie.e0 = -SolvableFiberLie.e2 ∧
    solvableReduction.verticalCurvature SolvableFiberLie.e1 SolvableFiberLie.e2
        SolvableFiberLie.e2 = -SolvableFiberLie.e1 ∧
    solvableReduction.verticalCurvature SolvableFiberLie.e1 SolvableFiberLie.e2
        SolvableFiberLie.e2 ≠ 0 ∧
    solvableBilin
        (solvableReduction.verticalCurvature SolvableFiberLie.e1 SolvableFiberLie.e2
          SolvableFiberLie.e2) SolvableFiberLie.e1 = -1 ∧
    solvableBilin
        (solvableReduction.fullCurvature SolvableFiberLie.e1 SolvableFiberLie.e2
          SolvableFiberLie.e2) SolvableFiberLie.e0 = -1 ∧
    solvableBilin
        (solvableReduction.fullCurvature SolvableFiberLie.e0 SolvableFiberLie.e2
          SolvableFiberLie.e0) SolvableFiberLie.e2 = 1 := by
  have hT22 : solvableReduction.T SolvableFiberLie.e2 SolvableFiberLie.e2 =
      SolvableFiberLie.e0 := by
    ext i
    fin_cases i <;>
      simp [Reduction.T, solvableReduction, solvableConnection, solvableCoarseGraining,
        OrthogonalCoarseGraining.vertical]
  have hT22_ne : solvableReduction.T SolvableFiberLie.e2 SolvableFiberLie.e2 ≠ 0 := by
    rw [hT22]
    intro h
    have h0 := congrArg (fun x : SolvableFiberLie => x.coords 0) h
    simp at h0
  have hT20 : solvableReduction.T SolvableFiberLie.e2 SolvableFiberLie.e0 =
      -SolvableFiberLie.e2 := by
    ext i
    fin_cases i <;>
      simp [Reduction.T, solvableReduction, solvableConnection, solvableCoarseGraining,
        OrthogonalCoarseGraining.vertical]
  have hRv : solvableReduction.verticalCurvature SolvableFiberLie.e1 SolvableFiberLie.e2
      SolvableFiberLie.e2 = -SolvableFiberLie.e1 := by
    ext i
    fin_cases i <;>
      simp [Reduction.verticalCurvature, solvableReduction, solvableConnection,
        solvableCoarseGraining, OrthogonalCoarseGraining.vertical]
  have hRv_ne : solvableReduction.verticalCurvature SolvableFiberLie.e1 SolvableFiberLie.e2
      SolvableFiberLie.e2 ≠ 0 := by
    rw [hRv]
    intro h
    have h1 := congrArg (fun x : SolvableFiberLie => x.coords 1) h
    simp at h1
  have hRv_pair : solvableBilin
      (solvableReduction.verticalCurvature SolvableFiberLie.e1 SolvableFiberLie.e2
        SolvableFiberLie.e2) SolvableFiberLie.e1 = -1 := by
    rw [hRv]
    show ∑ i : Fin 3, (-SolvableFiberLie.e1).coords i * SolvableFiberLie.e1.coords i = -1
    simp [Fin.sum_univ_three]
  have hCod : solvableBilin
      (solvableReduction.fullCurvature SolvableFiberLie.e1 SolvableFiberLie.e2
        SolvableFiberLie.e2) SolvableFiberLie.e0 = -1 := by
    show ∑ i : Fin 3, (solvableReduction.fullCurvature SolvableFiberLie.e1
      SolvableFiberLie.e2 SolvableFiberLie.e2).coords i * SolvableFiberLie.e0.coords i = -1
    simp [Reduction.fullCurvature, solvableReduction, solvableConnection, Fin.sum_univ_three]
  have hRic : solvableBilin
      (solvableReduction.fullCurvature SolvableFiberLie.e0 SolvableFiberLie.e2
        SolvableFiberLie.e0) SolvableFiberLie.e2 = 1 := by
    show ∑ i : Fin 3, (solvableReduction.fullCurvature SolvableFiberLie.e0
      SolvableFiberLie.e2 SolvableFiberLie.e0).coords i * SolvableFiberLie.e2.coords i = 1
    simp [Reduction.fullCurvature, solvableReduction, solvableConnection, Fin.sum_univ_three]
  exact ⟨hT22, hT22_ne, hT20, hRv, hRv_ne, hRv_pair, hCod, hRic⟩

end InfoGeometry.Canonical.OneillMetricReduction
