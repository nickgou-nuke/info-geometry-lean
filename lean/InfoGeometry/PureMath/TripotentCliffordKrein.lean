/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Synthesis.Tripotent5FrameTangentDrazin
import InfoGeometry.SuperGrassmannian.TripotentFrameHomogeneousOrbit
import InfoGeometry.Clifford.Cl55Matrix32SpinLieEquiv
import InfoGeometry.Clifford.Cl11SplitTowerMatrixEquiv
import InfoGeometry.Clifford.RealLipschitzPin
import InfoGeometry.Clifford.RealQuadraticReflectionCartanDieudonne
import InfoGeometry.Synthesis.TripotentDrazinMetriplectic
import InfoGeometry.Algebra.BrauerWallPeriodicity
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Split Clifford–Krein Algebras and 5-Graded Tripotent Orbits

Pure-mathematics formalization of:
1. Explicit rational polynomial spectral projectors `Π_{+2}, Π_{+1}, Π_0, Π_{-1}, Π_{-2}`
   in the adjoint derivation `ad_T(X) = [T, X]` for any tripotent `T^3 = T` in an `ℝ`-algebra,
   matching the Peirce 5-grading of `tripotentFrameOfTripotent`, mutual orthogonality,
   idempotence, completeness, and the closed-form group inverse `(ad_T)^D`.
2. Biconditional orbit tangent characterization `T^2 V + T V T + V T^2 = V ↔ ∃ W, V = [T, W]`
   over any ring with `Invertible (2 : R)` and spectral characterization `adProj0 T V = 0`.
3. Krein involution `kreinAdjoint γ X = γ * star X * γ`, anti-homomorphism and involution laws,
   unitarity equivalence `kreinAdjoint γ S * S = 1 ↔ star S * γ * S = γ`, and Krein–Cayley
   defect chart identity.
4. General split Clifford–matrix algebra isomorphism `ClPQ p p ≃ₐ[ℝ] Matrix (Fin (2 ^ p)) (Fin (2 ^ p)) ℝ`
   for all `p : ℕ`, explicit reflection-word lifting into `mixedPinGroup`, and Cartan–Dieudonné
   surjectivity of `mixedPinToIsometryHom (realQuad p p)` onto `O(p, p)`.
5. Non-commutativity witnesses for `Matrix (Fin 2) (Fin 2) ℝ`, `Matrix (Fin 32) (Fin 32) ℝ`,
   and `ClPQ 1 1`.
-/

set_option autoImplicit false

namespace InfoGeometry.PureMath.TripotentCliffordKrein

open InfoGeometry.Tripotent5FrameDynamics
open InfoGeometry.CliffordTower
open InfoGeometry.Clifford.Cl11SplitTowerMatrixEquiv
open InfoGeometry.Clifford.Cl55Matrix32SpinLieEquiv
open InfoGeometry.Clifford.RealLipschitzPin
open InfoGeometry.Algebra.BrauerWallPeriodicity

section SpectralFiveGradingProjectors

variable {A : Type*} [Ring A] [Algebra ℝ A]

/-- Linear adjoint endomorphism `adOp T X = T * X - X * T`. -/
def adOp (T : A) : A →ₗ[ℝ] A where
  toFun X := ad T X
  map_add' X Y := by dsimp [ad]; noncomm_ring
  map_smul' c X := by
    dsimp [ad]
    simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_sub]

@[simp]
lemma ad_op_apply (T X : A) : adOp T X = ad T X := rfl

/-- Iterated adjoint power `(ad_T)^k(X)`. -/
def adPow (T : A) (k : ℕ) (X : A) : A :=
  (adOp T ^ k) X

@[simp] lemma ad_pow_zero (T X : A) : adPow T 0 X = X := rfl
@[simp] lemma ad_pow_one (T X : A) : adPow T 1 X = ad T X := rfl

lemma ad_pow_succ (T : A) (k : ℕ) (X : A) :
    adPow T (k + 1) X = ad T (adPow T k X) := by
  simp only [adPow, pow_succ', mul_apply_eq_comp, ad_op_apply]

lemma ad_pow_add (T : A) (n : ℕ) (X Y : A) :
    adPow T n (X + Y) = adPow T n X + adPow T n Y := by
  simp only [adPow, map_add]

lemma ad_pow_smul (T : A) (n : ℕ) (c : ℝ) (X : A) :
    adPow T n (c • X) = c • adPow T n X := by
  simp only [adPow, map_smul]

/-- Polynomial spectral projector onto the `+2` grade:
    `Π_{+2}(X) = (1 / 24) ad_T (ad_T + 2)(ad_T^2 - 1)(X)`. -/
noncomputable def adProjP2 (T X : A) : A :=
  (1 / 24 : ℝ) • (adPow T 4 X + (2 : ℝ) • adPow T 3 X - adPow T 2 X - (2 : ℝ) • ad T X)

/-- Polynomial spectral projector onto the `-2` grade:
    `Π_{-2}(X) = (1 / 24) ad_T (ad_T - 2)(ad_T^2 - 1)(X)`. -/
noncomputable def adProjM2 (T X : A) : A :=
  (1 / 24 : ℝ) • (adPow T 4 X - (2 : ℝ) • adPow T 3 X - adPow T 2 X + (2 : ℝ) • ad T X)

/-- Polynomial spectral projector onto the `+1` grade:
    `Π_{+1}(X) = -(1 / 6) ad_T (ad_T + 1)(ad_T^2 - 4)(X)`. -/
noncomputable def adProjP1 (T X : A) : A :=
  (-(1 / 6 : ℝ)) • (adPow T 4 X + adPow T 3 X - (4 : ℝ) • adPow T 2 X - (4 : ℝ) • ad T X)

/-- Polynomial spectral projector onto the `-1` grade:
    `Π_{-1}(X) = -(1 / 6) ad_T (ad_T - 1)(ad_T^2 - 4)(X)`. -/
noncomputable def adProjM1 (T X : A) : A :=
  (-(1 / 6 : ℝ)) • (adPow T 4 X - adPow T 3 X - (4 : ℝ) • adPow T 2 X + (4 : ℝ) • ad T X)

/-- Polynomial spectral projector onto the `0` grade:
    `Π_0(X) = X - (1 / 4) ad_T (adDrazin4 T X)`. -/
noncomputable def adProj0 (T X : A) : A :=
  X - (1 / 4 : ℝ) • ad T (adDrazin4 T X)

/-- Closed-form group inverse `(ad_T)^D(X) = [T, X] + (3 / 4) T [T, X] T = (1 / 4) D_4(X)`. -/
noncomputable def adGroupInv (T X : A) : A :=
  (1 / 4 : ℝ) • adDrazin4 T X

private lemma nat_cast_mul_eq_smul (n : ℕ) (Z : A) :
    ((n : ℕ) : A) * Z = ((n : ℝ)) • Z := by
  rw [Algebra.smul_def, map_natCast]

lemma ad_group_inv_eq_expanded (T X : A) :
    adGroupInv T X = ad T X + (3 / 4 : ℝ) • (T * ad T X * T) := by
  unfold adGroupInv adDrazin4
  rw [smul_add]
  have h4 : (4 : A) * ad T X = (4 : ℝ) • ad T X := by
    simpa using nat_cast_mul_eq_smul 4 (ad T X)
  have h3 : (3 : A) * (T * ad T X * T) = (3 : ℝ) • (T * ad T X * T) := by
    simpa using nat_cast_mul_eq_smul 3 (T * ad T X * T)
  rw [h4, h3, smul_smul, smul_smul]
  norm_num

private lemma ad_pow_of_eigen {T Y : A} {c : ℝ} (hY : ad T Y = c • Y) :
    ∀ k : ℕ, adPow T k Y = (c ^ k) • Y
  | 0 => by simp
  | k + 1 => by
      rw [ad_pow_succ, ad_pow_of_eigen hY k]
      change adOp T ((c ^ k) • Y) = (c ^ (k + 1)) • Y
      rw [map_smul, ad_op_apply, hY, smul_smul, ← pow_succ]

private lemma ad_add (T X Y : A) : ad T (X + Y) = ad T X + ad T Y :=
  (adOp T).map_add X Y

private lemma ad_smul (T : A) (c : ℝ) (X : A) : ad T (c • X) = c • ad T X :=
  (adOp T).map_smul c X

private lemma ad_proj_p2_add (T X Y : A) : adProjP2 T (X + Y) = adProjP2 T X + adProjP2 T Y := by
  unfold adProjP2
  simp only [ad_pow_add, ad_add, smul_add, smul_sub]
  abel

private lemma ad_proj_m2_add (T X Y : A) : adProjM2 T (X + Y) = adProjM2 T X + adProjM2 T Y := by
  unfold adProjM2
  simp only [ad_pow_add, ad_add, smul_add, smul_sub]
  abel

private lemma ad_proj_p1_add (T X Y : A) : adProjP1 T (X + Y) = adProjP1 T X + adProjP1 T Y := by
  unfold adProjP1
  simp only [ad_pow_add, ad_add, smul_add, smul_sub]
  abel

private lemma ad_proj_m1_add (T X Y : A) : adProjM1 T (X + Y) = adProjM1 T X + adProjM1 T Y := by
  unfold adProjM1
  simp only [ad_pow_add, ad_add, smul_add, smul_sub]
  abel

private lemma ad_proj_p2_of_eigen {T Y : A} {c : ℝ} (hY : ad T Y = c • Y) :
    adProjP2 T Y = ((1 / 24 : ℝ) * (c ^ 4 + 2 * c ^ 3 - c ^ 2 - 2 * c)) • Y := by
  unfold adProjP2
  rw [ad_pow_of_eigen hY 4, ad_pow_of_eigen hY 3, ad_pow_of_eigen hY 2, hY,
      smul_smul, smul_smul, ← add_smul, ← sub_smul, ← sub_smul, smul_smul]

private lemma ad_proj_m2_of_eigen {T Y : A} {c : ℝ} (hY : ad T Y = c • Y) :
    adProjM2 T Y = ((1 / 24 : ℝ) * (c ^ 4 - 2 * c ^ 3 - c ^ 2 + 2 * c)) • Y := by
  unfold adProjM2
  rw [ad_pow_of_eigen hY 4, ad_pow_of_eigen hY 3, ad_pow_of_eigen hY 2, hY,
      smul_smul, smul_smul, ← sub_smul, ← sub_smul, ← add_smul, smul_smul]

private lemma ad_proj_p1_of_eigen {T Y : A} {c : ℝ} (hY : ad T Y = c • Y) :
    adProjP1 T Y = (-(1 / 6 : ℝ) * (c ^ 4 + c ^ 3 - 4 * c ^ 2 - 4 * c)) • Y := by
  unfold adProjP1
  rw [ad_pow_of_eigen hY 4, ad_pow_of_eigen hY 3, ad_pow_of_eigen hY 2, hY,
      smul_smul, smul_smul, ← add_smul, ← sub_smul, ← sub_smul, smul_smul]

private lemma ad_proj_m1_of_eigen {T Y : A} {c : ℝ} (hY : ad T Y = c • Y) :
    adProjM1 T Y = (-(1 / 6 : ℝ) * (c ^ 4 - c ^ 3 - 4 * c ^ 2 + 4 * c)) • Y := by
  unfold adProjM1
  rw [ad_pow_of_eigen hY 4, ad_pow_of_eigen hY 3, ad_pow_of_eigen hY 2, hY,
      smul_smul, smul_smul, ← sub_smul, ← sub_smul, ← add_smul, smul_smul]

private lemma frame_ad_eigen {T : A} (hT : T * T * T = T) (X : A) :
    let F := tripotentFrameOfTripotent hT
    ad T (F.gradeP2 X) = (2 : ℝ) • F.gradeP2 X ∧
    ad T (F.gradeP1 X) = (1 : ℝ) • F.gradeP1 X ∧
    ad T (F.grade0 X) = (0 : ℝ) • F.grade0 X ∧
    ad T (F.gradeM1 X) = (-1 : ℝ) • F.gradeM1 X ∧
    ad T (F.gradeM2 X) = (-2 : ℝ) • F.gradeM2 X := by
  intro F
  have heig := F.adJ_eigenvalues X
  have hJ : F.J = T := tripotentFrameOfTripotent_J hT
  have h2 : (2 : A) * F.gradeP2 X = (2 : ℝ) • F.gradeP2 X := by
    simpa using nat_cast_mul_eq_smul 2 (F.gradeP2 X)
  have hm2 : -(2 * F.gradeM2 X) = (-2 : ℝ) • F.gradeM2 X := by
    rw [show (2 : A) * F.gradeM2 X = (2 : ℝ) • F.gradeM2 X from
      by simpa using nat_cast_mul_eq_smul 2 (F.gradeM2 X), ← neg_smul]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp [ad]; rw [← hJ, heig.1, h2]
  · dsimp [ad]; rw [← hJ, heig.2.1, one_smul]
  · dsimp [ad]; rw [← hJ, heig.2.2.1, zero_smul]
  · dsimp [ad]; rw [← hJ, heig.2.2.2.1, neg_one_smul]
  · dsimp [ad]; rw [← hJ, heig.2.2.2.2, hm2]

@[instance_reducible]
private noncomputable def invertibleTwoInAlgebra : Invertible (2 : A) where
  invOf := algebraMap ℝ A (1 / 2 : ℝ)
  invOf_mul_self := by
    rw [show (2 : A) = algebraMap ℝ A (2 : ℝ) by rw [map_ofNat], ← map_mul]
    norm_num
  mul_invOf_self := by
    rw [show (2 : A) = algebraMap ℝ A (2 : ℝ) by rw [map_ofNat], ← map_mul]
    norm_num

/-- The polynomial projector `adProjP2 T` equals `(tripotentFrameOfTripotent hT).gradeP2`. -/
theorem ad_proj_p2_eq_grade_p2 {T : A} (hT : T * T * T = T) (X : A) :
    adProjP2 T X = (tripotentFrameOfTripotent hT).gradeP2 X := by
  set F := tripotentFrameOfTripotent hT
  have hres := F.five_grade_resolution X
  have he := frame_ad_eigen hT X
  conv_lhs => rw [hres]
  simp only [ad_proj_p2_add]
  rw [ad_proj_p2_of_eigen he.1, ad_proj_p2_of_eigen he.2.1, ad_proj_p2_of_eigen he.2.2.1,
      ad_proj_p2_of_eigen he.2.2.2.1, ad_proj_p2_of_eigen he.2.2.2.2]
  norm_num
  rfl

/-- The polynomial projector `adProjM2 T` equals `(tripotentFrameOfTripotent hT).gradeM2`. -/
theorem ad_proj_m2_eq_grade_m2 {T : A} (hT : T * T * T = T) (X : A) :
    adProjM2 T X = (tripotentFrameOfTripotent hT).gradeM2 X := by
  set F := tripotentFrameOfTripotent hT
  have hres := F.five_grade_resolution X
  have he := frame_ad_eigen hT X
  conv_lhs => rw [hres]
  simp only [ad_proj_m2_add]
  rw [ad_proj_m2_of_eigen he.1, ad_proj_m2_of_eigen he.2.1, ad_proj_m2_of_eigen he.2.2.1,
      ad_proj_m2_of_eigen he.2.2.2.1, ad_proj_m2_of_eigen he.2.2.2.2]
  norm_num
  rfl

/-- The polynomial projector `adProjP1 T` equals `(tripotentFrameOfTripotent hT).gradeP1`. -/
theorem ad_proj_p1_eq_grade_p1 {T : A} (hT : T * T * T = T) (X : A) :
    adProjP1 T X = (tripotentFrameOfTripotent hT).gradeP1 X := by
  set F := tripotentFrameOfTripotent hT
  have hres := F.five_grade_resolution X
  have he := frame_ad_eigen hT X
  conv_lhs => rw [hres]
  simp only [ad_proj_p1_add]
  rw [ad_proj_p1_of_eigen he.1, ad_proj_p1_of_eigen he.2.1, ad_proj_p1_of_eigen he.2.2.1,
      ad_proj_p1_of_eigen he.2.2.2.1, ad_proj_p1_of_eigen he.2.2.2.2]
  norm_num
  rfl

/-- The polynomial projector `adProjM1 T` equals `(tripotentFrameOfTripotent hT).gradeM1`. -/
theorem ad_proj_m1_eq_grade_m1 {T : A} (hT : T * T * T = T) (X : A) :
    adProjM1 T X = (tripotentFrameOfTripotent hT).gradeM1 X := by
  set F := tripotentFrameOfTripotent hT
  have hres := F.five_grade_resolution X
  have he := frame_ad_eigen hT X
  conv_lhs => rw [hres]
  simp only [ad_proj_m1_add]
  rw [ad_proj_m1_of_eigen he.1, ad_proj_m1_of_eigen he.2.1, ad_proj_m1_of_eigen he.2.2.1,
      ad_proj_m1_of_eigen he.2.2.2.1, ad_proj_m1_of_eigen he.2.2.2.2]
  norm_num
  rfl

/-- The projector `adProj0 T` equals `(tripotentFrameOfTripotent hT).grade0`. -/
theorem ad_proj_zero_eq_grade_zero {T : A} (hT : T * T * T = T) (X : A) :
    adProj0 T X = (tripotentFrameOfTripotent hT).grade0 X := by
  set F := tripotentFrameOfTripotent hT
  have htan : (1 / 4 : ℝ) • ad T (adDrazin4 T X) =
      (F.gradeP2 X + F.gradeM2 X) + (F.gradeP1 X + F.gradeM1 X) := by
    rw [ad_adDrazin4_eq_tanProj4 T X hT,
        ← @sandwichProj2_add_sandwichProj1_eq_tanProj4 A _ invertibleTwoInAlgebra T X]
    have h4 : (4 : A) * (@sandwichProj2 A _ invertibleTwoInAlgebra T X + sandwichProj1 T X) =
        (4 : ℝ) • (@sandwichProj2 A _ invertibleTwoInAlgebra T X + sandwichProj1 T X) := by
      simpa using nat_cast_mul_eq_smul 4
        (@sandwichProj2 A _ invertibleTwoInAlgebra T X + sandwichProj1 T X)
    rw [h4, smul_smul, show (1 / 4 : ℝ) * 4 = 1 by norm_num, one_smul,
        @sandwichProj2_eq_smul_half A _ _ invertibleTwoInAlgebra T X,
        ← tripotentFrameOfTripotent_gradeP2_add_gradeM2 hT X,
        ← tripotentFrameOfTripotent_gradeP1_add_gradeM1 hT X]
  unfold adProj0
  rw [htan]
  have hres := F.five_grade_resolution X
  calc X - ((F.gradeP2 X + F.gradeM2 X) + (F.gradeP1 X + F.gradeM1 X))
      = (F.gradeP2 X + F.gradeP1 X + F.grade0 X + F.gradeM1 X + F.gradeM2 X) -
          ((F.gradeP2 X + F.gradeM2 X) + (F.gradeP1 X + F.gradeM1 X)) := by
          conv_lhs => lhs; rw [hres]
    _ = F.grade0 X := by abel

/-- Spectral eigenvalue property: `ad_T` acts on `Π_k(X)` as scalar multiplication by `k`. -/
theorem ad_proj_eigenvalues {T : A} (hT : T * T * T = T) (X : A) :
    ad T (adProjP2 T X) = (2 : ℝ) • adProjP2 T X ∧
    ad T (adProjP1 T X) = adProjP1 T X ∧
    ad T (adProj0 T X) = 0 ∧
    ad T (adProjM1 T X) = -adProjM1 T X ∧
    ad T (adProjM2 T X) = (-2 : ℝ) • adProjM2 T X := by
  rw [ad_proj_p2_eq_grade_p2 hT, ad_proj_p1_eq_grade_p1 hT, ad_proj_zero_eq_grade_zero hT,
      ad_proj_m1_eq_grade_m1 hT, ad_proj_m2_eq_grade_m2 hT]
  have he := frame_ad_eigen hT X
  refine ⟨he.1, ?_, ?_, ?_, he.2.2.2.2⟩
  · simpa using he.2.1
  · simpa using he.2.2.1
  · simpa using he.2.2.2.1

/-- Complete resolution of identity into the 5 polynomial spectral projectors. -/
theorem ad_proj_sum_eq_self {T : A} (hT : T * T * T = T) (X : A) :
    adProjP2 T X + adProjP1 T X + adProj0 T X + adProjM1 T X + adProjM2 T X = X := by
  rw [ad_proj_p2_eq_grade_p2 hT, ad_proj_p1_eq_grade_p1 hT, ad_proj_zero_eq_grade_zero hT,
      ad_proj_m1_eq_grade_m1 hT, ad_proj_m2_eq_grade_m2 hT]
  exact ((tripotentFrameOfTripotent hT).five_grade_resolution X).symm

private lemma ad_proj_zero_of_eigen_p2 {T Y : A} (hT : T * T * T = T) (hY : ad T Y = (2 : ℝ) • Y) :
    adProj0 T Y = 0 := by
  have hsum := ad_proj_sum_eq_self hT Y
  rw [ad_proj_p2_of_eigen hY, ad_proj_p1_of_eigen hY, ad_proj_m1_of_eigen hY,
      ad_proj_m2_of_eigen hY] at hsum
  norm_num at hsum
  exact hsum

private lemma ad_proj_zero_of_eigen_p1 {T Y : A} (hT : T * T * T = T) (hY : ad T Y = (1 : ℝ) • Y) :
    adProj0 T Y = 0 := by
  have hsum := ad_proj_sum_eq_self hT Y
  rw [ad_proj_p2_of_eigen hY, ad_proj_p1_of_eigen hY, ad_proj_m1_of_eigen hY,
      ad_proj_m2_of_eigen hY] at hsum
  norm_num at hsum
  exact hsum

private lemma ad_proj_zero_of_eigen_zero {T Y : A} (hT : T * T * T = T) (hY : ad T Y = (0 : ℝ) • Y) :
    adProj0 T Y = Y := by
  have hsum := ad_proj_sum_eq_self hT Y
  rw [ad_proj_p2_of_eigen hY, ad_proj_p1_of_eigen hY, ad_proj_m1_of_eigen hY,
      ad_proj_m2_of_eigen hY] at hsum
  norm_num at hsum
  exact hsum

private lemma ad_proj_zero_of_eigen_m1 {T Y : A} (hT : T * T * T = T) (hY : ad T Y = (-1 : ℝ) • Y) :
    adProj0 T Y = 0 := by
  have hsum := ad_proj_sum_eq_self hT Y
  rw [ad_proj_p2_of_eigen hY, ad_proj_p1_of_eigen hY, ad_proj_m1_of_eigen hY,
      ad_proj_m2_of_eigen hY] at hsum
  norm_num at hsum
  exact hsum

private lemma ad_proj_zero_of_eigen_m2 {T Y : A} (hT : T * T * T = T) (hY : ad T Y = (-2 : ℝ) • Y) :
    adProj0 T Y = 0 := by
  have hsum := ad_proj_sum_eq_self hT Y
  rw [ad_proj_p2_of_eigen hY, ad_proj_p1_of_eigen hY, ad_proj_m1_of_eigen hY,
      ad_proj_m2_of_eigen hY] at hsum
  norm_num at hsum
  exact hsum

/-- Idempotence and mutual orthogonality of all five spectral projectors. -/
theorem ad_proj_idemp_and_orthogonal {T : A} (hT : T * T * T = T) (X : A) :
    adProjP2 T (adProjP2 T X) = adProjP2 T X ∧
    adProjP1 T (adProjP1 T X) = adProjP1 T X ∧
    adProj0 T (adProj0 T X) = adProj0 T X ∧
    adProjM1 T (adProjM1 T X) = adProjM1 T X ∧
    adProjM2 T (adProjM2 T X) = adProjM2 T X ∧
    adProjP2 T (adProjP1 T X) = 0 ∧
    adProjP2 T (adProj0 T X) = 0 ∧
    adProjP2 T (adProjM1 T X) = 0 ∧
    adProjP2 T (adProjM2 T X) = 0 ∧
    adProjP1 T (adProjP2 T X) = 0 ∧
    adProjP1 T (adProj0 T X) = 0 ∧
    adProjP1 T (adProjM1 T X) = 0 ∧
    adProjP1 T (adProjM2 T X) = 0 ∧
    adProjM1 T (adProjP2 T X) = 0 ∧
    adProjM1 T (adProjP1 T X) = 0 ∧
    adProjM1 T (adProj0 T X) = 0 ∧
    adProjM1 T (adProjM2 T X) = 0 ∧
    adProjM2 T (adProjP2 T X) = 0 ∧
    adProjM2 T (adProjP1 T X) = 0 ∧
    adProjM2 T (adProj0 T X) = 0 ∧
    adProjM2 T (adProjM1 T X) = 0 ∧
    adProj0 T (adProjP2 T X) = 0 ∧
    adProj0 T (adProjP1 T X) = 0 ∧
    adProj0 T (adProjM1 T X) = 0 ∧
    adProj0 T (adProjM2 T X) = 0 := by
  have heig := ad_proj_eigenvalues hT X
  have hp2 : ad T (adProjP2 T X) = (2 : ℝ) • adProjP2 T X := heig.1
  have hp1 : ad T (adProjP1 T X) = (1 : ℝ) • adProjP1 T X := by simpa using heig.2.1
  have h0 : ad T (adProj0 T X) = (0 : ℝ) • adProj0 T X := by simpa using heig.2.2.1
  have hm1 : ad T (adProjM1 T X) = (-1 : ℝ) • adProjM1 T X := by simpa using heig.2.2.2.1
  have hm2 : ad T (adProjM2 T X) = (-2 : ℝ) • adProjM2 T X := heig.2.2.2.2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ad_proj_p2_of_eigen hp2]; norm_num
  · rw [ad_proj_p1_of_eigen hp1]; norm_num
  · exact ad_proj_zero_of_eigen_zero hT h0
  · rw [ad_proj_m1_of_eigen hm1]; norm_num
  · rw [ad_proj_m2_of_eigen hm2]; norm_num
  · rw [ad_proj_p2_of_eigen hp1]; norm_num
  · rw [ad_proj_p2_of_eigen h0]; norm_num
  · rw [ad_proj_p2_of_eigen hm1]; norm_num
  · rw [ad_proj_p2_of_eigen hm2]; norm_num
  · rw [ad_proj_p1_of_eigen hp2]; norm_num
  · rw [ad_proj_p1_of_eigen h0]; norm_num
  · rw [ad_proj_p1_of_eigen hm1]; norm_num
  · rw [ad_proj_p1_of_eigen hm2]; norm_num
  · rw [ad_proj_m1_of_eigen hp2]; norm_num
  · rw [ad_proj_m1_of_eigen hp1]; norm_num
  · rw [ad_proj_m1_of_eigen h0]; norm_num
  · rw [ad_proj_m1_of_eigen hm2]; norm_num
  · rw [ad_proj_m2_of_eigen hp2]; norm_num
  · rw [ad_proj_m2_of_eigen hp1]; norm_num
  · rw [ad_proj_m2_of_eigen h0]; norm_num
  · rw [ad_proj_m2_of_eigen hm1]; norm_num
  · exact ad_proj_zero_of_eigen_p2 hT hp2
  · exact ad_proj_zero_of_eigen_p1 hT hp1
  · exact ad_proj_zero_of_eigen_m1 hT hm1
  · exact ad_proj_zero_of_eigen_m2 hT hm2

/-- Spectral expansion of the group inverse `(ad_T)^D`:
    `(ad_T)^D(X) = (1/2) (Π_{+2}(X) - Π_{-2}(X)) + (Π_{+1}(X) - Π_{-1}(X))`. -/
theorem ad_group_inv_eq_spectral_sum {T : A} (hT : T * T * T = T) (X : A) :
    adGroupInv T X =
      (1 / 2 : ℝ) • (adProjP2 T X - adProjM2 T X) + (adProjP1 T X - adProjM1 T X) := by
  set F := tripotentFrameOfTripotent hT
  have hres := F.five_grade_resolution X
  have hJ : F.J = T := tripotentFrameOfTripotent_J hT
  have he := frame_ad_eigen hT X
  have hadd : ∀ U V : A, adGroupInv T (U + V) = adGroupInv T U + adGroupInv T V := fun U V => by
    rw [ad_group_inv_eq_expanded, ad_group_inv_eq_expanded, ad_group_inv_eq_expanded,
        ad_add, mul_add, add_mul, smul_add]
    abel
  have hP2_sand : T * (F.gradeP2 X) * T = -F.gradeP2 X := by
    rw [← hJ]
    calc F.J * (F.Pp * X * F.Pm) * F.J
        = (F.J * F.Pp) * X * (F.Pm * F.J) := by noncomm_ring
      _ = F.Pp * X * (-F.Pm) := by rw [F.J_Pp, F.Pm_J]
      _ = -(F.Pp * X * F.Pm) := by noncomm_ring
  have hM2_sand : T * (F.gradeM2 X) * T = -F.gradeM2 X := by
    rw [← hJ]
    calc F.J * (F.Pm * X * F.Pp) * F.J
        = (F.J * F.Pm) * X * (F.Pp * F.J) := by noncomm_ring
      _ = (-F.Pm) * X * F.Pp := by rw [F.J_Pm, F.Pp_J]
      _ = -(F.Pm * X * F.Pp) := by noncomm_ring
  have hP1_sand : T * (F.gradeP1 X) * T = 0 := by
    rw [← hJ]
    change F.J * (F.Pp * X * F.P0 + F.P0 * X * F.Pm) * F.J = 0
    calc F.J * (F.Pp * X * F.P0 + F.P0 * X * F.Pm) * F.J
        = (F.J * F.Pp) * X * (F.P0 * F.J) + (F.J * F.P0) * X * (F.Pm * F.J) := by noncomm_ring
      _ = 0 := by rw [F.P0_J, F.J_P0]; noncomm_ring
  have hM1_sand : T * (F.gradeM1 X) * T = 0 := by
    rw [← hJ]
    change F.J * (F.P0 * X * F.Pp + F.Pm * X * F.P0) * F.J = 0
    calc F.J * (F.P0 * X * F.Pp + F.Pm * X * F.P0) * F.J
        = (F.J * F.P0) * X * (F.Pp * F.J) + (F.J * F.Pm) * X * (F.P0 * F.J) := by noncomm_ring
      _ = 0 := by rw [F.J_P0, F.P0_J]; noncomm_ring
  have gP2 : adGroupInv T (F.gradeP2 X) = (1 / 2 : ℝ) • F.gradeP2 X := by
    have h2 : ad T (F.gradeP2 X) = (2 : ℝ) • F.gradeP2 X := he.1
    rw [ad_group_inv_eq_expanded, h2, mul_smul_comm, smul_mul_assoc, hP2_sand]
    simp only [smul_neg, smul_smul, ← sub_eq_add_neg, ← sub_smul]
    norm_num
  have gP1 : adGroupInv T (F.gradeP1 X) = F.gradeP1 X := by
    have h1 : ad T (F.gradeP1 X) = (1 : ℝ) • F.gradeP1 X := he.2.1
    rw [ad_group_inv_eq_expanded, h1, one_smul, hP1_sand, smul_zero, add_zero]
  have g0 : adGroupInv T (F.grade0 X) = 0 := by
    have h0 : ad T (F.grade0 X) = (0 : ℝ) • F.grade0 X := he.2.2.1
    rw [ad_group_inv_eq_expanded, h0, zero_smul, mul_zero, zero_mul, smul_zero, add_zero]
  have gM1 : adGroupInv T (F.gradeM1 X) = -F.gradeM1 X := by
    have hm1 : ad T (F.gradeM1 X) = (-1 : ℝ) • F.gradeM1 X := he.2.2.2.1
    rw [ad_group_inv_eq_expanded, hm1, neg_one_smul, mul_neg, neg_mul, hM1_sand,
        smul_neg, smul_zero, neg_zero, add_zero]
  have gM2 : adGroupInv T (F.gradeM2 X) = -(1 / 2 : ℝ) • F.gradeM2 X := by
    have hm2 : ad T (F.gradeM2 X) = (-2 : ℝ) • F.gradeM2 X := he.2.2.2.2
    rw [ad_group_inv_eq_expanded, hm2, mul_smul_comm, smul_mul_assoc, hM2_sand]
    simp only [smul_neg, smul_smul, ← neg_smul, ← add_smul]
    congr 1; norm_num
  conv_lhs => rw [hres]
  simp only [hadd]
  rw [gP2, gP1, g0, gM1, gM2, ad_proj_p2_eq_grade_p2 hT, ad_proj_m2_eq_grade_m2 hT,
      ad_proj_p1_eq_grade_p1 hT, ad_proj_m1_eq_grade_m1 hT, smul_sub, neg_smul]
  abel

private lemma ad_drazin4_smul (T : A) (c : ℝ) (Z : A) :
    adDrazin4 T (c • Z) = c • adDrazin4 T Z := by
  dsimp [adDrazin4]
  rw [ad_smul, mul_smul_comm c T (ad T Z), smul_mul_assoc c (T * ad T Z) T,
      mul_smul_comm c (4 : A) (ad T Z), mul_smul_comm c (3 : A) (T * ad T Z * T),
      ← smul_add]

/-- Group inverse defining equations for `adGroupInv T` (`(ad_T)^D`):
    `ad_T ((ad_T)^D (ad_T X)) = ad_T X`, `(ad_T)^D (ad_T ((ad_T)^D X)) = (ad_T)^D X`,
    `ad_T ((ad_T)^D X) = (ad_T)^D (ad_T X)`, and
    `ad_T ((ad_T)^D X) = Π_{+2}(X) + Π_{+1}(X) + Π_{-1}(X) + Π_{-2}(X)`. -/
theorem ad_group_inv_laws {T : A} (hT : T * T * T = T) (X : A) :
    ad T (adGroupInv T (ad T X)) = ad T X ∧
    adGroupInv T (ad T (adGroupInv T X)) = adGroupInv T X ∧
    ad T (adGroupInv T X) = adGroupInv T (ad T X) ∧
    ad T (adGroupInv T X) =
      adProjP2 T X + adProjP1 T X + adProjM1 T X + adProjM2 T X := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold adGroupInv
    rw [ad_smul, ad_adDrazin4_ad T X hT]
    have h4 : (4 : A) * ad T X = (4 : ℝ) • ad T X := by
      simpa using nat_cast_mul_eq_smul 4 (ad T X)
    rw [h4, smul_smul]; norm_num
  · unfold adGroupInv
    rw [ad_smul, ad_drazin4_smul, adDrazin4_ad_adDrazin4 T X hT]
    have h4 : (4 : A) * adDrazin4 T X = (4 : ℝ) • adDrazin4 T X := by
      simpa using nat_cast_mul_eq_smul 4 (adDrazin4 T X)
    rw [h4, smul_smul, smul_smul]; norm_num
  · unfold adGroupInv
    rw [ad_smul, ad_comm_adDrazin4]
  · have hsum := ad_proj_sum_eq_self hT X
    unfold adProj0 at hsum
    unfold adGroupInv
    rw [ad_smul]
    calc (1 / 4 : ℝ) • ad T (adDrazin4 T X)
        = X - (X - (1 / 4 : ℝ) • ad T (adDrazin4 T X)) := by abel
      _ = (adProjP2 T X + adProjP1 T X + (X - (1 / 4 : ℝ) • ad T (adDrazin4 T X)) +
            adProjM1 T X + adProjM2 T X) - (X - (1 / 4 : ℝ) • ad T (adDrazin4 T X)) := by
          rw [hsum]
      _ = adProjP2 T X + adProjP1 T X + adProjM1 T X + adProjM2 T X := by abel

end SpectralFiveGradingProjectors

section OrbitTangentCharacterization

/-- Biconditional orbit tangent characterization over any ring with `Invertible (2 : R)`:
    `T^2 V + T V T + V T^2 = V ↔ ∃ W : R, V = [T, W]`. -/
theorem tangent_eq_iff_exists_ad {R : Type*} [Ring R] [Invertible (2 : R)]
    (T V : R) (hT : T * T * T = T) :
    T * T * V + T * V * T + V * T * T = V ↔ ∃ W : R, V = ad T W := by
  rw [← mem_range_ad_iff_tangent_eq T V hT]
  exact ⟨fun ⟨W, hW⟩ => ⟨W, hW.symm⟩, fun ⟨W, hW⟩ => ⟨W, hW.symm⟩⟩

/-- Spectral characterization of tripotent orbit tangents in any `ℝ`-algebra:
    `T^2 V + T V T + V T^2 = V ↔ Π_0(V) = 0`. -/
theorem tangent_eq_iff_ad_proj_zero_eq_zero {A : Type*} [Ring A] [Algebra ℝ A]
    (T V : A) (hT : T * T * T = T) :
    T * T * V + T * V * T + V * T * T = V ↔ adProj0 T V = 0 := by
  rw [← @mem_range_ad_iff_tangent_eq A _ invertibleTwoInAlgebra T V hT]
  constructor
  · rintro ⟨W, rfl⟩
    unfold adProj0
    have hd : (1 / 4 : ℝ) • ad T (adDrazin4 T (ad T W)) = ad T W := by
      rw [ad_adDrazin4_ad T W hT]
      have h4 : (4 : A) * ad T W = (4 : ℝ) • ad T W := by
        simpa using nat_cast_mul_eq_smul 4 (ad T W)
      rw [h4, smul_smul]; norm_num
    rw [hd, sub_self]
  · intro h0
    refine ⟨adGroupInv T V, ?_⟩
    unfold adGroupInv
    rw [ad_smul]
    have hsub : V - (1 / 4 : ℝ) • ad T (adDrazin4 T V) = 0 := h0
    exact (sub_eq_zero.mp hsub).symm

end OrbitTangentCharacterization

section KreinInvolutionAndCayley

variable {A : Type*} [Ring A] [StarRing A]

/-- Krein involution `X^♯ = γ X^* γ` associated to a self-adjoint involution `γ^2 = 1, γ^* = γ`. -/
def kreinAdjoint (γ X : A) : A :=
  γ * star X * γ

@[simp]
lemma krein_adjoint_add (γ X Y : A) :
    kreinAdjoint γ (X + Y) = kreinAdjoint γ X + kreinAdjoint γ Y := by
  unfold kreinAdjoint
  rw [star_add]
  noncomm_ring

@[simp]
lemma krein_adjoint_one (γ : A) (hsq : γ * γ = 1) :
    kreinAdjoint γ 1 = 1 := by
  unfold kreinAdjoint
  rw [star_one, mul_one, hsq]

lemma krein_adjoint_self (γ : A) (hsq : γ * γ = 1) (hsa : star γ = γ) :
    kreinAdjoint γ γ = γ := by
  unfold kreinAdjoint
  rw [hsa, hsq, one_mul]

/-- The Krein adjoint is an involution when `γ^2 = 1` and `star γ = γ`. -/
theorem krein_adjoint_involutive {γ : A} (hsq : γ * γ = 1) (hsa : star γ = γ) (X : A) :
    kreinAdjoint γ (kreinAdjoint γ X) = X := by
  unfold kreinAdjoint
  simp only [star_mul, star_star, hsa]
  calc γ * (γ * (X * γ)) * γ
      = (γ * γ) * X * (γ * γ) := by noncomm_ring
    _ = 1 * X * 1 := by rw [hsq]
    _ = X := by noncomm_ring

/-- The Krein adjoint is an anti-homomorphism of multiplication when `γ^2 = 1`. -/
theorem krein_adjoint_mul {γ : A} (hsq : γ * γ = 1) (X Y : A) :
    kreinAdjoint γ (X * Y) = kreinAdjoint γ Y * kreinAdjoint γ X := by
  unfold kreinAdjoint
  simp only [star_mul]
  calc γ * (star Y * star X) * γ
      = γ * star Y * (γ * γ) * star X * γ := by rw [hsq]; noncomm_ring
    _ = (γ * star Y * γ) * (γ * star X * γ) := by noncomm_ring

/-- Krein unitarity equivalence: `X^♯ X = 1 ↔ X^* γ X = γ`. -/
theorem krein_adjoint_is_unitary_iff {γ : A} (hsq : γ * γ = 1) (X : A) :
    kreinAdjoint γ X * X = 1 ↔ star X * γ * X = γ := by
  unfold kreinAdjoint
  constructor
  · intro h
    calc star X * γ * X
        = (γ * γ) * (star X * γ * X) := by rw [hsq, one_mul]
      _ = γ * ((γ * star X * γ) * X) := by noncomm_ring
      _ = γ * 1 := by rw [h]
      _ = γ := by noncomm_ring
  · intro h
    calc (γ * star X * γ) * X
        = γ * (star X * γ * X) := by noncomm_ring
      _ = γ * γ := by rw [h]
      _ = 1 := hsq

/-- Krein–Cayley defect and unitarity identity connecting `kreinAdjoint` to
    `TripotentDrazinMetriplectic.dirac_krein_cayley_defect_identity`. -/
theorem krein_adjoint_cayley [Algebra ℝ A] {γ B V : A}
    (hsq : γ * γ = 1) (hR : (1 + B) * V = 1) (hL : V * (1 + B) = 1) :
    let S := (1 - B) * V
    γ - star S * γ * S = (2 : ℝ) • (star V * (star B * γ + γ * B) * V) ∧
    (star B * γ + γ * B = 0 → kreinAdjoint γ S * S = 1) := by
  intro S
  have hid := InfoGeometry.Synthesis.TripotentDrazinMetriplectic.dirac_krein_cayley_defect_identity
    γ B V hR hL
  refine ⟨hid, fun hskew => ?_⟩
  have hunit := InfoGeometry.Synthesis.TripotentDrazinMetriplectic.dirac_krein_cayley_unitary_of_skew
    hskew hR hL
  exact (krein_adjoint_is_unitary_iff hsq S).mpr hunit.1

end KreinInvolutionAndCayley

section SplitCliffordMatrixAndPinAtlas

private noncomputable def splitSpaceEquivProd (p : ℕ) :
    ((Fin p → ℝ) × (Fin p → ℝ)) ≃ₗ[ℝ] SplitSpace p :=
  Nat.rec
    (motive := fun n => ((Fin n → ℝ) × (Fin n → ℝ)) ≃ₗ[ℝ] SplitSpace n)
    (LinearEquiv.ofSubsingleton _ _)
    (fun n prev =>
      { toFun := fun v => ((v.1 0, v.2 0), prev (Fin.tail v.1, Fin.tail v.2))
        invFun := fun w =>
          let t := prev.symm w.2
          (Fin.cons w.1.1 t.1, Fin.cons w.1.2 t.2)
        left_inv := fun v => by
          ext i
          · refine Fin.cases rfl (fun j => ?_) i
            simp only [Fin.cons_succ]
            have hp := prev.left_inv (Fin.tail v.1, Fin.tail v.2)
            exact congrFun (congrArg Prod.fst hp) j
          · refine Fin.cases rfl (fun j => ?_) i
            simp only [Fin.cons_succ]
            have hp := prev.left_inv (Fin.tail v.1, Fin.tail v.2)
            exact congrFun (congrArg Prod.snd hp) j
        right_inv := fun w => by
          rcases w with ⟨a, xs⟩
          simp only [Fin.cons_zero, Fin.tail_cons, Prod.mk.eta, LinearEquiv.apply_symm_apply]
        map_add' := fun u v => by
          have ht : (Fin.tail (u.1 + v.1), Fin.tail (u.2 + v.2)) =
              (Fin.tail u.1, Fin.tail u.2) + (Fin.tail v.1, Fin.tail v.2) := by
            ext i <;> rfl
          change ((u.1 0 + v.1 0, u.2 0 + v.2 0), prev (Fin.tail (u.1 + v.1), Fin.tail (u.2 + v.2))) =
            ((u.1 0, u.2 0), prev (Fin.tail u.1, Fin.tail u.2)) +
              ((v.1 0, v.2 0), prev (Fin.tail v.1, Fin.tail v.2))
          rw [ht, prev.map_add]
          rfl
        map_smul' := fun r v => by
          have ht : (Fin.tail (r • v.1), Fin.tail (r • v.2)) =
              r • (Fin.tail v.1, Fin.tail v.2) := by
            ext i <;> rfl
          change ((r * v.1 0, r * v.2 0), prev (Fin.tail (r • v.1), Fin.tail (r • v.2))) =
            r • ((v.1 0, v.2 0), prev (Fin.tail v.1, Fin.tail v.2))
          rw [ht, prev.map_smul]
          rfl })
    p

private lemma split_space_equiv_prod_quad (p : ℕ) (v : (Fin p → ℝ) × (Fin p → ℝ)) :
    Qsplit p (splitSpaceEquivProd p v) = realQuad p p v := by
  induction p with
  | zero => simp [realQuad, posQuad, Qsplit]
  | succ n ih =>
      change Qsplit (n + 1) ((v.1 0, v.2 0), splitSpaceEquivProd n (Fin.tail v.1, Fin.tail v.2)) =
        realQuad (n + 1) (n + 1) v
      rw [Qsplit_succ_apply, InfoGeometry.CliffordTower.Q11_apply, ih (Fin.tail v.1, Fin.tail v.2)]
      simp only [realQuad, QuadraticMap.prod_apply, neg_apply, posQuad,
        QuadraticMap.pi_apply, QuadraticMap.sq_apply, Fin.sum_univ_succ, Fin.tail]
      ring

private noncomputable def realQuadIsoQsplit (p : ℕ) : (realQuad p p).IsometryEquiv (Qsplit p) where
  toLinearEquiv := splitSpaceEquivProd p
  map_app' := split_space_equiv_prod_quad p

/-- General split Clifford algebra isomorphism `Cl(p, p) ≃ₐ[ℝ] M_{2^p}(ℝ)` for every `p : ℕ`. -/
noncomputable def clPQPPEquivMat2Pow (p : ℕ) :
    ClPQ p p ≃ₐ[ℝ] Matrix (Fin (2 ^ p)) (Fin (2 ^ p)) ℝ :=
  (CliffordAlgebra.equivOfIsometry (realQuadIsoQsplit p)).trans (splitTowerEquivMatrix p)

/-- Lifting any finite list of anisotropic reflection vectors in `(M, Q)` into a single
    `mixedPinGroup Q` element realizing their composed orthogonal reflections. -/
noncomputable def pinWordOfList {M : Type*} [AddCommGroup M] [Module ℝ M]
    (Q : QuadraticForm ℝ M) : List {v : M // Q v ≠ 0} → mixedPinGroup Q
  | [] => 1
  | v :: vs =>
      let w := normalizeReflectionVector Q v.1
      have hw : Q w = 1 ∨ Q w = -1 := normalizeReflectionVector_quadratic Q v.1 v.2
      have hw0 : Q w ≠ 0 := by rcases hw with h | h <;> rw [h] <;> norm_num
      letI : Invertible (Q w) := invertibleOfNonzero hw0
      unitNormVector Q w hw * pinWordOfList Q vs

/-- The `mixedPinGroup Q` word `pinWordOfList Q vs` acts as the exact product of the
    elementary reflections `realQuadraticReflectionIsometry Q v.1 v.2`. -/
theorem pin_word_of_list_action {M : Type*} [AddCommGroup M] [Module ℝ M]
    (Q : QuadraticForm ℝ M) (vs : List {v : M // Q v ≠ 0}) :
    mixedPinToIsometryHom Q (pinWordOfList Q vs) =
      (vs.map (fun v => InfoGeometry.Clifford.realQuadraticReflectionIsometry Q v.1 v.2)).prod := by
  induction vs with
  | nil =>
      simp [pinWordOfList, map_one]
  | cons v vs ih =>
      simp only [pinWordOfList, List.map_cons, List.prod_cons, map_mul, ih]
      congr 1
      let w := normalizeReflectionVector Q v.1
      have hw : Q w = 1 ∨ Q w = -1 := normalizeReflectionVector_quadratic Q v.1 v.2
      have hw0 : Q w ≠ 0 := by rcases hw with h | h <;> rw [h] <;> norm_num
      have hc : (Real.sqrt |Q v.1|)⁻¹ ≠ 0 :=
        inv_ne_zero (ne_of_gt (Real.sqrt_pos.2 (abs_pos.mpr v.2)))
      have href : InfoGeometry.Clifford.realQuadraticReflection Q w
            (by rcases hw with h | h <;> rw [h] <;> norm_num) =
          InfoGeometry.Clifford.realQuadraticReflection Q v.1 v.2 := by
        simpa [w, normalizeReflectionVector] using
          InfoGeometry.Clifford.LipschitzVectorAction.realQuadraticReflection_smul
            Q (Real.sqrt |Q v.1|)⁻¹ v.1 v.2 hc
      apply DFunLike.ext
      intro x
      change mixedPinToIsometryHom Q (@unitNormVector _ _ _ Q w hw (invertibleOfNonzero hw0)) x =
        InfoGeometry.Clifford.realQuadraticReflection Q v.1 v.2 x
      rw [@unitNormVector_action _ _ _ Q w hw (invertibleOfNonzero hw0), href]

/-- Explicit orthogonal anisotropic basis of `ℝ^{p,p}` indexed by `Fin p ⊕ Fin p`. -/
def splitOrthonormalBasis (p : ℕ) : Fin p ⊕ Fin p → (Fin p → ℝ) × (Fin p → ℝ)
  | Sum.inl i => (Pi.single i 1, 0)
  | Sum.inr j => (0, Pi.single j 1)

private lemma split_orthonormal_basis_span (p : ℕ) :
    Submodule.span ℝ (Set.range (splitOrthonormalBasis p)) = ⊤ := by
  rw [eq_top_iff]
  intro v _
  have hv : v = (∑ i : Fin p, v.1 i • splitOrthonormalBasis p (Sum.inl i)) +
      (∑ j : Fin p, v.2 j • splitOrthonormalBasis p (Sum.inr j)) := by
    have h1 : (∑ i : Fin p, v.1 i • splitOrthonormalBasis p (Sum.inl i)) = (v.1, 0) := by
      apply Prod.ext
      · ext k
        have hfst : (∑ i : Fin p, v.1 i • splitOrthonormalBasis p (Sum.inl i)).1 k =
            ∑ i : Fin p, (v.1 i • splitOrthonormalBasis p (Sum.inl i)).1 k := by
          simpa only [LinearMap.fst_apply, Finset.sum_apply] using congrFun (map_sum
            (LinearMap.fst ℝ (Fin p → ℝ) (Fin p → ℝ))
            (fun i => v.1 i • splitOrthonormalBasis p (Sum.inl i)) Finset.univ) k
        rw [hfst]
        simp [splitOrthonormalBasis, Pi.single_apply]
      · ext k
        have hsnd : (∑ i : Fin p, v.1 i • splitOrthonormalBasis p (Sum.inl i)).2 k =
            ∑ i : Fin p, (v.1 i • splitOrthonormalBasis p (Sum.inl i)).2 k := by
          simpa only [LinearMap.snd_apply, Finset.sum_apply] using congrFun (map_sum
            (LinearMap.snd ℝ (Fin p → ℝ) (Fin p → ℝ))
            (fun i => v.1 i • splitOrthonormalBasis p (Sum.inl i)) Finset.univ) k
        rw [hsnd]
        simp [splitOrthonormalBasis]
    have h2 : (∑ j : Fin p, v.2 j • splitOrthonormalBasis p (Sum.inr j)) = (0, v.2) := by
      apply Prod.ext
      · ext k
        have hfst : (∑ j : Fin p, v.2 j • splitOrthonormalBasis p (Sum.inr j)).1 k =
            ∑ j : Fin p, (v.2 j • splitOrthonormalBasis p (Sum.inr j)).1 k := by
          simpa only [LinearMap.fst_apply, Finset.sum_apply] using congrFun (map_sum
            (LinearMap.fst ℝ (Fin p → ℝ) (Fin p → ℝ))
            (fun j => v.2 j • splitOrthonormalBasis p (Sum.inr j)) Finset.univ) k
        rw [hfst]
        simp [splitOrthonormalBasis]
      · ext k
        have hsnd : (∑ j : Fin p, v.2 j • splitOrthonormalBasis p (Sum.inr j)).2 k =
            ∑ j : Fin p, (v.2 j • splitOrthonormalBasis p (Sum.inr j)).2 k := by
          simpa only [LinearMap.snd_apply, Finset.sum_apply] using congrFun (map_sum
            (LinearMap.snd ℝ (Fin p → ℝ) (Fin p → ℝ))
            (fun j => v.2 j • splitOrthonormalBasis p (Sum.inr j)) Finset.univ) k
        rw [hsnd]
        simp [splitOrthonormalBasis, Pi.single_apply]
    rw [h1, h2]
    ext k <;> simp
  rw [hv]
  refine Submodule.add_mem _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_)
    (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_)
  · exact Submodule.subset_span ⟨Sum.inl i, rfl⟩
  · exact Submodule.subset_span ⟨Sum.inr j, rfl⟩

private lemma split_orthonormal_basis_anisotropic (p : ℕ) (a : Fin p ⊕ Fin p) :
    realQuad p p (splitOrthonormalBasis p a) ≠ 0 := by
  rcases a with i | j
  · have hq : realQuad p p (splitOrthonormalBasis p (Sum.inl i)) = 1 := by
      simp [realQuad, posQuad, splitOrthonormalBasis, QuadraticMap.sq_apply, Pi.single_apply]
    rw [hq]; norm_num
  · have hq : realQuad p p (splitOrthonormalBasis p (Sum.inr j)) = -1 := by
      simp [realQuad, posQuad, splitOrthonormalBasis, QuadraticMap.sq_apply, Pi.single_apply]
    rw [hq]; norm_num

private lemma split_orthonormal_basis_orthogonal (p : ℕ) {a b : Fin p ⊕ Fin p} (hab : a ≠ b) :
    QuadraticMap.polar (⇑(realQuad p p))
      (splitOrthonormalBasis p a) (splitOrthonormalBasis p b) = 0 := by
  rcases a with i | i <;> rcases b with j | j
  · have hij : i ≠ j := fun h => hab (congrArg Sum.inl h)
    simp only [QuadraticMap.polar, realQuad, QuadraticMap.prod_apply, neg_apply, posQuad,
      QuadraticMap.pi_apply, QuadraticMap.sq_apply, splitOrthonormalBasis, Prod.fst_add,
      Prod.snd_add, add_zero, Pi.add_apply, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
    have hs : ∀ x : Fin p,
        ((Pi.single i (1 : ℝ) : Fin p → ℝ) x + (Pi.single j (1 : ℝ) : Fin p → ℝ) x) *
          ((Pi.single i (1 : ℝ) : Fin p → ℝ) x + (Pi.single j (1 : ℝ) : Fin p → ℝ) x) =
        (Pi.single i (1 : ℝ) : Fin p → ℝ) x * (Pi.single i (1 : ℝ) : Fin p → ℝ) x +
          (Pi.single j (1 : ℝ) : Fin p → ℝ) x * (Pi.single j (1 : ℝ) : Fin p → ℝ) x := by
      intro x
      by_cases h1 : x = i <;> by_cases h2 : x = j
      · exact absurd (h1.symm.trans h2) hij
      · simp [h1, hij]
      · simp [h2, hij.symm]
      · simp [h1, h2]
    simp_rw [hs, Finset.sum_add_distrib]
    abel
  · simp [QuadraticMap.polar, realQuad, posQuad, splitOrthonormalBasis, QuadraticMap.sq_apply]
  · simp [QuadraticMap.polar, realQuad, posQuad, splitOrthonormalBasis, QuadraticMap.sq_apply]
  · have hij : i ≠ j := fun h => hab (congrArg Sum.inr h)
    simp only [QuadraticMap.polar, realQuad, QuadraticMap.prod_apply, neg_apply, posQuad,
      QuadraticMap.pi_apply, QuadraticMap.sq_apply, splitOrthonormalBasis, Prod.fst_add,
      Prod.snd_add, add_zero, Pi.add_apply, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
    have hs : ∀ x : Fin p,
        ((Pi.single i (1 : ℝ) : Fin p → ℝ) x + (Pi.single j (1 : ℝ) : Fin p → ℝ) x) *
          ((Pi.single i (1 : ℝ) : Fin p → ℝ) x + (Pi.single j (1 : ℝ) : Fin p → ℝ) x) =
        (Pi.single i (1 : ℝ) : Fin p → ℝ) x * (Pi.single i (1 : ℝ) : Fin p → ℝ) x +
          (Pi.single j (1 : ℝ) : Fin p → ℝ) x * (Pi.single j (1 : ℝ) : Fin p → ℝ) x := by
      intro x
      by_cases h1 : x = i <;> by_cases h2 : x = j
      · exact absurd (h1.symm.trans h2) hij
      · simp [h1, hij]
      · simp [h2, hij.symm]
      · simp [h1, h2]
    simp_rw [hs, Finset.sum_add_distrib]
    abel

/-- Every element of the split indefinite orthogonal group `O(p, p)` lifts into
    `mixedPinGroup (realQuad p p)`. -/
theorem mixed_pin_split_surjective (p : ℕ) :
    Function.Surjective (mixedPinToIsometryHom (realQuad p p)) :=
  InfoGeometry.Clifford.RealLipschitzPin.mixedPinToIsometryHom_surjective_of_orthogonal_spanning
    (realQuad p p) (splitOrthonormalBasis p) (split_orthonormal_basis_span p)
    (split_orthonormal_basis_anisotropic p) (fun {_ _} h => split_orthonormal_basis_orthogonal p h)

end SplitCliffordMatrixAndPinAtlas

section NoncommutativityWitnesses

/-- Explicit Trap T16 non-commutativity witness on `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem matrix2_real_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A := by
  refine ⟨!![0, 1; 0, 0], !![0, 0; 1, 0], ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00

/-- Explicit Trap T16 non-commutativity witness on `ClPQ 1 1`. -/
theorem cl11_noncomm_witness :
    ∃ x y : ClPQ 1 1, x * y ≠ y * x := by
  refine ⟨CliffordAlgebra.ι (realQuad 1 1) (fun _ => 1, 0),
          CliffordAlgebra.ι (realQuad 1 1) (0, fun _ => 1), ?_⟩
  intro h
  have horth : (realQuad 1 1).IsOrtho (fun _ => 1, 0) (0, fun _ => 1) := by
    simp [QuadraticMap.isOrtho_def, realQuad, posQuad, QuadraticMap.sq_apply]
  have hanti := CliffordAlgebra.ι_mul_ι_comm_of_isOrtho horth
  rw [← h] at hanti
  have hzero : (2 : ℝ) • (CliffordAlgebra.ι (realQuad 1 1) (fun _ => 1, 0) *
      CliffordAlgebra.ι (realQuad 1 1) (0, fun _ => 1)) = 0 := by
    rw [two_smul]
    calc CliffordAlgebra.ι (realQuad 1 1) (fun _ => 1, 0) *
            CliffordAlgebra.ι (realQuad 1 1) (0, fun _ => 1) +
          CliffordAlgebra.ι (realQuad 1 1) (fun _ => 1, 0) *
            CliffordAlgebra.ι (realQuad 1 1) (0, fun _ => 1)
        = CliffordAlgebra.ι (realQuad 1 1) (fun _ => 1, 0) *
            CliffordAlgebra.ι (realQuad 1 1) (0, fun _ => 1) +
          -(CliffordAlgebra.ι (realQuad 1 1) (fun _ => 1, 0) *
            CliffordAlgebra.ι (realQuad 1 1) (0, fun _ => 1)) := by
            conv_rhs => rhs; rw [← hanti]
      _ = 0 := add_neg_cancel _
  have hprod0 : CliffordAlgebra.ι (realQuad 1 1) (fun _ => 1, 0) *
      CliffordAlgebra.ι (realQuad 1 1) (0, fun _ => 1) = 0 := by
    have := congrArg ((1 / 2 : ℝ) • ·) hzero
    rw [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul, smul_zero] at this
    exact this
  have hsq1 : CliffordAlgebra.ι (realQuad 1 1) (fun _ => (1 : ℝ), (0 : Fin 1 → ℝ)) *
      CliffordAlgebra.ι (realQuad 1 1) (fun _ => 1, 0) = 1 := by
    rw [CliffordAlgebra.ι_sq_scalar]
    simp [realQuad, posQuad, QuadraticMap.sq_apply]
  have hsq2 : CliffordAlgebra.ι (realQuad 1 1) ((0 : Fin 1 → ℝ), fun _ => (1 : ℝ)) *
      CliffordAlgebra.ι (realQuad 1 1) (0, fun _ => 1) = -1 := by
    rw [CliffordAlgebra.ι_sq_scalar]
    simp [realQuad, posQuad, QuadraticMap.sq_apply]
  have hone : (1 : ClPQ 1 1) = 0 := by
    calc (1 : ClPQ 1 1) = (1 : ClPQ 1 1) * -(-1 : ClPQ 1 1) := by norm_num
      _ = -((CliffordAlgebra.ι (realQuad 1 1) (fun _ => 1, 0) *
              CliffordAlgebra.ι (realQuad 1 1) (fun _ => 1, 0)) *
            (CliffordAlgebra.ι (realQuad 1 1) (0, fun _ => 1) *
              CliffordAlgebra.ι (realQuad 1 1) (0, fun _ => 1))) := by
            rw [hsq1, hsq2]; norm_num
      _ = -(CliffordAlgebra.ι (realQuad 1 1) (fun _ => 1, 0) *
            (CliffordAlgebra.ι (realQuad 1 1) (fun _ => 1, 0) *
              CliffordAlgebra.ι (realQuad 1 1) (0, fun _ => 1)) *
            CliffordAlgebra.ι (realQuad 1 1) (0, fun _ => 1)) := by noncomm_ring
      _ = 0 := by rw [hprod0, mul_zero, zero_mul, neg_zero]
  exact one_ne_zero hone

/-- Explicit Trap T16 non-commutativity witness on `Matrix (Fin 32) (Fin 32) ℝ`. -/
theorem matrix32_real_noncomm_witness :
    ∃ A B : Matrix (Fin 32) (Fin 32) ℝ, A * B ≠ B * A :=
  ⟨cl55EquivMat32 (InfoGeometry.Clifford.Clifford55.ι55 (InfoGeometry.Clifford.Clifford55.e_pos 0)),
   cl55EquivMat32 (InfoGeometry.Clifford.Clifford55.ι55 (InfoGeometry.Clifford.Clifford55.e_pos 1)),
   mat32_noncomm_witness⟩

end NoncommutativityWitnesses

end InfoGeometry.PureMath.TripotentCliffordKrein
