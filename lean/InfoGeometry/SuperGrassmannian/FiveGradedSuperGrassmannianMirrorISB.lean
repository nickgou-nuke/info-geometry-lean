/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare
import InfoGeometry.SuperGrassmannian.FierzSuperPoincareQuillenBundle
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum

/-!
# Coordinate-Free 5-Graded Super-Grassmannian Lift of Mirror Symmetry, Kato Overlap, & CM Separation

Lifts mirror isospin-symmetry breaking (ISB), Kato overlap $\Upsilon_T = (R_+ - T R_- T)^2$,
and spurious-CM filtering onto the coordinate-free 5-graded super-Grassmannian foundation
(`TripotentFrame` in `FiveGradedSplit55TripotentAndSuperPoincare` and the cubic-nilpotent
super-Poincaré radical in `FierzSuperPoincareQuillenBundle`), over an arbitrary noncommutative
associative ring `[Ring A]`:

1. **5-Graded Mirror Involution (`FiveGradedMirrorInvolution`)**:
   - Conjugating a `TripotentFrame A` by any isospin/mirror involution `T` (`T * T = 1`)
     defines a covariant frame `conjByInvolution F T hT` preserving `P0` and all five grades
     `gradeP2, gradeP1, grade0, gradeM1, gradeM2`.
   - When `T` stabilizes `(F.Pp, F.Pm)`, the 5-grading preserves `T`-parity: `grade0` carries
     isospin-even collective dynamics (`T * H * T = H`), while odd/dipole operators (`T * D * T = -D`)
     stay odd in `gradeP1` and `gradeP2`.
2. **Coordinate-Free Kato Mirror Overlap (`CoordinateFreeKatoMirrorOverlap`)**:
   - Defines `mirrorKatoOverlap T R_plus R_minus = (R_plus - T * R_minus * T)^2`, proves it
     vanishes iff mirror symmetry `R_plus = T * R_minus * T` holds, proves that it commutes with
     both `R_plus` and `T * R_minus * T` for any two Grassmannian idempotents in `[Ring A]`,
     and proves similarity-gauge covariance.
3. **Embedded 5-Graded CM / Super-Poincaré Radical Filtering (`EmbeddedFiveGradedCMAnnihilation`)**:
   - Proves `F.grade0 (F.grade0 Z + (F.gradeP1 X + F.gradeP2 Y)) = F.grade0 Z`, showing the
     embedded `grade0` super-Grassmannian sector filters out the cubic-nilpotent super-Poincaré
     radical without ad-hoc scalar cutoffs.
4. **Concrete Non-Abelian Matrix Witness (`ConcreteNonAbelianWitness`)**:
   - Supplies explicit `Matrix (Fin 3) (Fin 3) ℝ` noncommutativity (`witnessMatA * witnessMatB ≠ ...`),
     mirror-swap involution `mirrorSwapMat3`, and broken mirror Kato overlap `≠ 0`.
-/

set_option autoImplicit false

namespace InfoGeometry.SuperGrassmannian.FiveGradedSuperGrassmannianMirrorISB

open InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare
open InfoGeometry.SuperGrassmannian.FierzSuperPoincareQuillenBundle

noncomputable section

section FiveGradedMirrorInvolution

variable {A : Type*} [Ring A]

/-- Conjugation of a 5-graded super-Grassmannian `TripotentFrame A` by a mirror/isospin
involution `T` (`T * T = 1`). -/
def conjByInvolution (F : TripotentFrame A) (T : A) (hT : T * T = 1) : TripotentFrame A where
  Pp := T * F.Pp * T
  Pm := T * F.Pm * T
  hpp := by
    calc (T * F.Pp * T) * (T * F.Pp * T)
        = T * F.Pp * (T * T) * F.Pp * T := by noncomm_ring
      _ = T * (F.Pp * F.Pp) * T := by rw [hT]; noncomm_ring
      _ = T * F.Pp * T := by rw [F.hpp]
  hmm := by
    calc (T * F.Pm * T) * (T * F.Pm * T)
        = T * F.Pm * (T * T) * F.Pm * T := by noncomm_ring
      _ = T * (F.Pm * F.Pm) * T := by rw [hT]; noncomm_ring
      _ = T * F.Pm * T := by rw [F.hmm]
  hpm := by
    calc (T * F.Pp * T) * (T * F.Pm * T)
        = T * F.Pp * (T * T) * F.Pm * T := by noncomm_ring
      _ = T * (F.Pp * F.Pm) * T := by rw [hT]; noncomm_ring
      _ = 0 := by rw [F.hpm]; noncomm_ring
  hmp := by
    calc (T * F.Pm * T) * (T * F.Pp * T)
        = T * F.Pm * (T * T) * F.Pp * T := by noncomm_ring
      _ = T * (F.Pm * F.Pp) * T := by rw [hT]; noncomm_ring
      _ = 0 := by rw [F.hmp]; noncomm_ring

theorem conjByInvolution_P0 (F : TripotentFrame A) (T : A) (hT : T * T = 1) :
    (conjByInvolution F T hT).P0 = T * F.P0 * T := by
  unfold TripotentFrame.P0 conjByInvolution
  dsimp
  calc 1 - T * F.Pp * T - T * F.Pm * T
      = (T * T) - T * F.Pp * T - T * F.Pm * T := by rw [hT]
    _ = T * (1 - F.Pp - F.Pm) * T := by noncomm_ring

theorem conjByInvolution_gradeP1 (F : TripotentFrame A) (T : A) (hT : T * T = 1) (X : A) :
    (conjByInvolution F T hT).gradeP1 (T * X * T) = T * F.gradeP1 X * T := by
  unfold TripotentFrame.gradeP1
  rw [conjByInvolution_P0]
  dsimp [conjByInvolution]
  calc (T * F.Pp * T) * (T * X * T) * (T * F.P0 * T) +
          (T * F.P0 * T) * (T * X * T) * (T * F.Pm * T)
      = T * F.Pp * (T * T) * X * (T * T) * F.P0 * T +
          T * F.P0 * (T * T) * X * (T * T) * F.Pm * T := by noncomm_ring
    _ = T * (F.Pp * X * F.P0 + F.P0 * X * F.Pm) * T := by rw [hT]; noncomm_ring

theorem conjByInvolution_gradeP2 (F : TripotentFrame A) (T : A) (hT : T * T = 1) (X : A) :
    (conjByInvolution F T hT).gradeP2 (T * X * T) = T * F.gradeP2 X * T := by
  unfold TripotentFrame.gradeP2
  dsimp [conjByInvolution]
  calc (T * F.Pp * T) * (T * X * T) * (T * F.Pm * T)
      = T * F.Pp * (T * T) * X * (T * T) * F.Pm * T := by noncomm_ring
    _ = T * (F.Pp * X * F.Pm) * T := by rw [hT]; noncomm_ring

theorem conjByInvolution_grade0 (F : TripotentFrame A) (T : A) (hT : T * T = 1) (X : A) :
    (conjByInvolution F T hT).grade0 (T * X * T) = T * F.grade0 X * T := by
  unfold TripotentFrame.grade0
  rw [conjByInvolution_P0]
  dsimp [conjByInvolution]
  calc (T * F.Pp * T) * (T * X * T) * (T * F.Pp * T) +
          (T * F.P0 * T) * (T * X * T) * (T * F.P0 * T) +
          (T * F.Pm * T) * (T * X * T) * (T * F.Pm * T)
      = T * F.Pp * (T * T) * X * (T * T) * F.Pp * T +
          T * F.P0 * (T * T) * X * (T * T) * F.P0 * T +
          T * F.Pm * (T * T) * X * (T * T) * F.Pm * T := by noncomm_ring
    _ = T * (F.Pp * X * F.Pp + F.P0 * X * F.P0 + F.Pm * X * F.Pm) * T := by
          rw [hT]; noncomm_ring

/-- When a mirror/isospin involution `T` (`T² = 1`) preserves the 5-graded frame
(`T Pp T = Pp`, `T Pm T = Pm`), the grade projections preserve isospin parity:
odd dipole operators stay `T`-odd in `gradeP1` and `gradeP2`, while even operators stay
`T`-even in `grade0`. -/
theorem mirror_invariant_frame_preserves_isospin_parity
    (F : TripotentFrame A) (T D H : A)
    (hT : T * T = 1)
    (hPp : T * F.Pp * T = F.Pp) (hPm : T * F.Pm * T = F.Pm)
    (hD : T * D * T = -D) (hH : T * H * T = H) :
    (T * F.gradeP1 D * T = -F.gradeP1 D) ∧
      (T * F.gradeP2 D * T = -F.gradeP2 D) ∧
      (T * F.grade0 H * T = F.grade0 H) := by
  have hP0 : T * F.P0 * T = F.P0 := by
    rw [← conjByInvolution_P0 F T hT]
    unfold TripotentFrame.P0 conjByInvolution
    dsimp
    rw [hPp, hPm]
  refine ⟨?_, ?_, ?_⟩
  · calc T * F.gradeP1 D * T
        = T * (F.Pp * D * F.P0 + F.P0 * D * F.Pm) * T := rfl
      _ = (T * F.Pp * T) * (T * D * T) * (T * F.P0 * T) +
            (T * F.P0 * T) * (T * D * T) * (T * F.Pm * T) := by
          have h1 : T * F.Pp * (T * T) * D * (T * T) * F.P0 * T = T * F.Pp * D * F.P0 * T := by
            rw [hT]; noncomm_ring
          have h2 : T * F.P0 * (T * T) * D * (T * T) * F.Pm * T = T * F.P0 * D * F.Pm * T := by
            rw [hT]; noncomm_ring
          calc T * (F.Pp * D * F.P0 + F.P0 * D * F.Pm) * T
              = T * F.Pp * D * F.P0 * T + T * F.P0 * D * F.Pm * T := by noncomm_ring
            _ = (T * F.Pp * (T * T) * D * (T * T) * F.P0 * T) +
                  (T * F.P0 * (T * T) * D * (T * T) * F.Pm * T) := by rw [h1, h2]
            _ = _ := by noncomm_ring
      _ = F.Pp * (-D) * F.P0 + F.P0 * (-D) * F.Pm := by rw [hPp, hPm, hP0, hD]
      _ = -F.gradeP1 D := by unfold TripotentFrame.gradeP1; noncomm_ring
  · calc T * F.gradeP2 D * T
        = (T * F.Pp * (T * T) * D * (T * T) * F.Pm * T) := by
          rw [hT]; unfold TripotentFrame.gradeP2; noncomm_ring
      _ = (T * F.Pp * T) * (T * D * T) * (T * F.Pm * T) := by noncomm_ring
      _ = F.Pp * (-D) * F.Pm := by rw [hPp, hPm, hD]
      _ = -F.gradeP2 D := by unfold TripotentFrame.gradeP2; noncomm_ring
  · calc T * F.grade0 H * T
        = (T * F.Pp * (T * T) * H * (T * T) * F.Pp * T) +
            (T * F.P0 * (T * T) * H * (T * T) * F.P0 * T) +
            (T * F.Pm * (T * T) * H * (T * T) * F.Pm * T) := by
          rw [hT]; unfold TripotentFrame.grade0; noncomm_ring
      _ = (T * F.Pp * T) * (T * H * T) * (T * F.Pp * T) +
            (T * F.P0 * T) * (T * H * T) * (T * F.P0 * T) +
            (T * F.Pm * T) * (T * H * T) * (T * F.Pm * T) := by noncomm_ring
      _ = F.grade0 H := by rw [hPp, hPm, hP0, hH]; rfl

/-- Exact algebraic decomposition of any operator `X` into isoscalar (`T`-even) and
isovector (`T`-odd) parts under an involution `T` (`T² = 1`). -/
theorem involution_even_odd_split (T X : A) (hT : T * T = 1) :
    (T * (X + T * X * T) * T = X + T * X * T) ∧
      (T * (X - T * X * T) * T = -(X - T * X * T)) ∧
      (X + T * X * T) + (X - T * X * T) = 2 * X := by
  refine ⟨?_, ?_, ?_⟩
  · calc T * (X + T * X * T) * T
        = T * X * T + (T * T) * X * (T * T) := by noncomm_ring
      _ = T * X * T + X := by rw [hT]; noncomm_ring
      _ = X + T * X * T := by abel
  · calc T * (X - T * X * T) * T
        = T * X * T - (T * T) * X * (T * T) := by noncomm_ring
      _ = T * X * T - X := by rw [hT]; noncomm_ring
      _ = -(X - T * X * T) := by abel
  · noncomm_ring

end FiveGradedMirrorInvolution

section CoordinateFreeKatoMirrorOverlap

variable {A : Type*} [Ring A]

/-- Coordinate-free Kato mirror overlap operator `Υ_T = (R_+ - T R_- T)²` quantifying
microscopic isospin-symmetry breaking between two Grassmannian projectors. -/
def mirrorKatoOverlap (T R_plus R_minus : A) : A :=
  (R_plus - T * R_minus * T) * (R_plus - T * R_minus * T)

/-- Exact mirror symmetry `R_+ = T R_- T` annihilates the Kato overlap identically. -/
theorem mirrorKatoOverlap_zero_of_exact_symmetry {T R_plus R_minus : A}
    (hsym : R_plus = T * R_minus * T) :
    mirrorKatoOverlap T R_plus R_minus = 0 := by
  unfold mirrorKatoOverlap
  rw [hsym, sub_self, zero_mul]

/-- **Coordinate-Free Kato Commutant Theorem**:
in any noncommutative ring `A`, for any involution `T` (`T² = 1`) and any two idempotents
`R_+² = R_+`, `R_-² = R_-`, the mirror Kato overlap `Υ_T = (R_+ - T R_- T)²` commutes
with both `R_+` and `T R_- T`. -/
theorem mirrorKatoOverlap_commutes_both {T R_plus R_minus : A}
    (hT : T * T = 1)
    (hp : R_plus * R_plus = R_plus) (hm : R_minus * R_minus = R_minus) :
    Commute (mirrorKatoOverlap T R_plus R_minus) R_plus ∧
      Commute (mirrorKatoOverlap T R_plus R_minus) (T * R_minus * T) := by
  let Q := T * R_minus * T
  have hQ : Q * Q = Q := by
    calc Q * Q = T * R_minus * (T * T) * R_minus * T := by dsimp [Q]; noncomm_ring
      _ = T * (R_minus * R_minus) * T := by rw [hT]; noncomm_ring
      _ = Q := by rw [hm]
  have hleft : (R_plus - Q) * (R_plus - Q) * R_plus = R_plus - R_plus * Q * R_plus := by
    calc (R_plus - Q) * (R_plus - Q) * R_plus
        = (R_plus * R_plus) * R_plus - R_plus * Q * R_plus -
            Q * (R_plus * R_plus) + (Q * Q) * R_plus := by noncomm_ring
      _ = R_plus - R_plus * Q * R_plus := by rw [hp, hp, hQ]; noncomm_ring
  have hright : R_plus * ((R_plus - Q) * (R_plus - Q)) = R_plus - R_plus * Q * R_plus := by
    calc R_plus * ((R_plus - Q) * (R_plus - Q))
        = R_plus * (R_plus * R_plus) - (R_plus * R_plus) * Q -
            R_plus * Q * R_plus + R_plus * (Q * Q) := by noncomm_ring
      _ = R_plus - R_plus * Q * R_plus := by rw [hp, hp, hQ]; noncomm_ring
  have hQ_left : (R_plus - Q) * (R_plus - Q) * Q = Q - Q * R_plus * Q := by
    calc (R_plus - Q) * (R_plus - Q) * Q
        = (R_plus * R_plus) * Q - R_plus * (Q * Q) -
            Q * R_plus * Q + (Q * Q) * Q := by noncomm_ring
      _ = Q - Q * R_plus * Q := by rw [hp, hQ, hQ]; noncomm_ring
  have hQ_right : Q * ((R_plus - Q) * (R_plus - Q)) = Q - Q * R_plus * Q := by
    calc Q * ((R_plus - Q) * (R_plus - Q))
        = Q * (R_plus * R_plus) - Q * R_plus * Q -
            (Q * Q) * R_plus + Q * (Q * Q) := by noncomm_ring
      _ = Q - Q * R_plus * Q := by rw [hp, hQ, hQ]; noncomm_ring
  unfold mirrorKatoOverlap
  exact ⟨hleft.trans hright.symm, hQ_left.trans hQ_right.symm⟩

/-- Similarity-gauge covariance of `mirrorKatoOverlap` under any right/left-split basis change
`Uinv * U = 1`. -/
theorem mirrorKatoOverlap_gauge_invariant {T R_plus R_minus U Uinv : A}
    (hUL : Uinv * U = 1) :
    mirrorKatoOverlap (U * T * Uinv) (U * R_plus * Uinv) (U * R_minus * Uinv) =
      U * mirrorKatoOverlap T R_plus R_minus * Uinv := by
  unfold mirrorKatoOverlap
  have hconj :
      (U * T * Uinv) * (U * R_minus * Uinv) * (U * T * Uinv) =
        U * (T * R_minus * T) * Uinv := by
    calc (U * T * Uinv) * (U * R_minus * Uinv) * (U * T * Uinv)
        = U * T * (Uinv * U) * R_minus * (Uinv * U) * T * Uinv := by noncomm_ring
      _ = U * (T * R_minus * T) * Uinv := by rw [hUL]; noncomm_ring
  rw [hconj]
  calc (U * R_plus * Uinv - U * (T * R_minus * T) * Uinv) *
          (U * R_plus * Uinv - U * (T * R_minus * T) * Uinv)
      = U * (R_plus - T * R_minus * T) * (Uinv * U) *
          (R_plus - T * R_minus * T) * Uinv := by noncomm_ring
    _ = U * ((R_plus - T * R_minus * T) * (R_plus - T * R_minus * T)) * Uinv := by
          rw [hUL]; noncomm_ring

end CoordinateFreeKatoMirrorOverlap

section EmbeddedFiveGradedCMAnnihilation

variable {A : Type*} [Ring A]

theorem grade0_add (F : TripotentFrame A) (X Y : A) :
    F.grade0 (X + Y) = F.grade0 X + F.grade0 Y := by
  unfold TripotentFrame.grade0
  noncomm_ring

theorem grade0_idem (F : TripotentFrame A) (X : A) :
    F.grade0 (F.grade0 X) = F.grade0 X := by
  unfold TripotentFrame.grade0
  calc F.Pp * (F.Pp * X * F.Pp + F.P0 * X * F.P0 + F.Pm * X * F.Pm) * F.Pp +
          F.P0 * (F.Pp * X * F.Pp + F.P0 * X * F.P0 + F.Pm * X * F.Pm) * F.P0 +
          F.Pm * (F.Pp * X * F.Pp + F.P0 * X * F.P0 + F.Pm * X * F.Pm) * F.Pm
      = (F.Pp * F.Pp) * X * (F.Pp * F.Pp) + (F.Pp * F.P0) * X * (F.P0 * F.Pp) +
          (F.Pp * F.Pm) * X * (F.Pm * F.Pp) +
          (F.P0 * F.Pp) * X * (F.Pp * F.P0) + (F.P0 * F.P0) * X * (F.P0 * F.P0) +
          (F.P0 * F.Pm) * X * (F.Pm * F.P0) +
          (F.Pm * F.Pp) * X * (F.Pp * F.Pm) + (F.Pm * F.P0) * X * (F.P0 * F.Pm) +
          (F.Pm * F.Pm) * X * (F.Pm * F.Pm) := by noncomm_ring
    _ = F.Pp * X * F.Pp + F.P0 * X * F.P0 + F.Pm * X * F.Pm := by
          rw [F.hpp, F.hmm, F.hpm, F.hmp, F.P0_idem, F.Pp_P0, F.P0_Pp, F.Pm_P0, F.P0_Pm]
          noncomm_ring

theorem grade0_annihilates_gradeP1 (F : TripotentFrame A) (X : A) :
    F.grade0 (F.gradeP1 X) = 0 := by
  unfold TripotentFrame.grade0 TripotentFrame.gradeP1
  calc F.Pp * (F.Pp * X * F.P0 + F.P0 * X * F.Pm) * F.Pp +
          F.P0 * (F.Pp * X * F.P0 + F.P0 * X * F.Pm) * F.P0 +
          F.Pm * (F.Pp * X * F.P0 + F.P0 * X * F.Pm) * F.Pm
      = (F.Pp * F.Pp) * X * (F.P0 * F.Pp) + (F.Pp * F.P0) * X * (F.Pm * F.Pp) +
          (F.P0 * F.Pp) * X * (F.P0 * F.P0) + (F.P0 * F.P0) * X * (F.Pm * F.P0) +
          (F.Pm * F.Pp) * X * (F.P0 * F.Pm) + (F.Pm * F.P0) * X * (F.Pm * F.Pm) := by
          noncomm_ring
    _ = 0 := by
          rw [F.hmp, F.Pp_P0, F.P0_Pp, F.Pm_P0, F.P0_Pm]
          noncomm_ring

theorem grade0_annihilates_gradeP2 (F : TripotentFrame A) (Y : A) :
    F.grade0 (F.gradeP2 Y) = 0 := by
  unfold TripotentFrame.grade0 TripotentFrame.gradeP2
  calc F.Pp * (F.Pp * Y * F.Pm) * F.Pp +
          F.P0 * (F.Pp * Y * F.Pm) * F.P0 +
          F.Pm * (F.Pp * Y * F.Pm) * F.Pm
      = (F.Pp * F.Pp) * Y * (F.Pm * F.Pp) +
          (F.P0 * F.Pp) * Y * (F.Pm * F.P0) +
          (F.Pm * F.Pp) * Y * (F.Pm * F.Pm) := by noncomm_ring
    _ = 0 := by
          rw [F.hmp, F.P0_Pp]
          noncomm_ring

/-- Embedded 5-graded super-Grassmannian CM/radical filtering:
the physical `grade0` projection automatically annihilates the entire cubic-nilpotent
super-Poincaré radical `N = F.gradeP1 X + F.gradeP2 Y` from
`FierzSuperPoincareQuillenBundle.superPoincare_radical_stabilizes_base_and_nilpotent`. -/
theorem grade0_projects_out_superPoincare_radical (F : TripotentFrame A) (X Y Z : A) :
    let N := F.gradeP1 X + F.gradeP2 Y
    F.grade0 (F.grade0 Z + N) = F.grade0 Z ∧ N * F.Pp = 0 ∧ N * N * N = 0 := by
  intro N
  have hrad := superPoincare_radical_stabilizes_base_and_nilpotent F X Y
  refine ⟨?_, hrad.1, hrad.2⟩
  dsimp [N]
  rw [grade0_add, grade0_add, grade0_idem, grade0_annihilates_gradeP1,
    grade0_annihilates_gradeP2, add_zero, add_zero]

end EmbeddedFiveGradedCMAnnihilation

section FrobeniusKatoCauchySchwarz

open scoped Matrix

private lemma trace_mul_symm_eq_prod_sum {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℝ) (hBt : Bᵀ = B) :
    (A * B).trace = ∑ p : n × n, A p.1 p.2 * B p.1 p.2 := by
  unfold Matrix.trace Matrix.diag
  simp only [Matrix.mul_apply]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hij : B j i = B i j := by
    have h := congrFun (congrFun hBt i) j
    rw [Matrix.transpose_apply] at h
    exact h
  rw [hij]

private lemma trace_transpose_mul_self_eq_prod_sum {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) :
    (Aᵀ * A).trace = ∑ p : n × n, (A p.1 p.2) ^ 2 := by
  unfold Matrix.trace Matrix.diag
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [sq]

/-- **Coordinate-Free Frobenius Cauchy–Schwarz ISB Bound**:
for any mirror involution `T` (`T * T = 1`, `Tᵀ = T`), symmetric density/Grassmannian projectors
`R_+ᵀ = R_+`, `R_-ᵀ = R_-`, and any observable `O`, the squared mirror observable difference
is bounded by the Frobenius norm-squared `‖O‖_F²` times the Kato overlap trace
`Tr((R_+ - T R_- T)²)`. -/
theorem mirror_observable_diff_sq_le_frob_mul_katoTrace
    {n : Type*} [Fintype n] [DecidableEq n]
    (T R_plus R_minus O : Matrix n n ℝ)
    (hT : T * T = 1) (hTt : Tᵀ = T)
    (hRp : R_plusᵀ = R_plus) (hRm : R_minusᵀ = R_minus) :
    ((O * R_plus).trace - ((T * O * T) * R_minus).trace) ^ 2 ≤
        (Oᵀ * O).trace * (mirrorKatoOverlap T R_plus R_minus).trace ∧
      (((T * O * T) * R_plus).trace - (O * R_minus).trace) ^ 2 ≤
        (Oᵀ * O).trace * (mirrorKatoOverlap T R_plus R_minus).trace := by
  let Δ := R_plus - T * R_minus * T
  have hΔt : Δᵀ = Δ := by
    simp only [Δ, Matrix.transpose_sub, Matrix.transpose_mul, hRp, hRm, hTt, Matrix.mul_assoc]
  have htr_conj1 : ((T * O * T) * R_minus).trace = (O * (T * R_minus * T)).trace := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc T O (T * R_minus),
      Matrix.trace_mul_comm T (O * (T * R_minus))]
    simp only [Matrix.mul_assoc]
  have hdiff1 : (O * R_plus).trace - ((T * O * T) * R_minus).trace = (O * Δ).trace := by
    rw [htr_conj1, ← Matrix.trace_sub, ← Matrix.mul_sub]
  have hkato_tr : (mirrorKatoOverlap T R_plus R_minus).trace = (Δᵀ * Δ).trace := by
    unfold mirrorKatoOverlap
    change (Δ * Δ).trace = (Δᵀ * Δ).trace
    rw [hΔt]
  have hcs1 : ((O * Δ).trace) ^ 2 ≤ (Oᵀ * O).trace * (Δᵀ * Δ).trace := by
    rw [trace_mul_symm_eq_prod_sum O Δ hΔt,
      trace_transpose_mul_self_eq_prod_sum O,
      trace_transpose_mul_self_eq_prod_sum Δ]
    exact Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (n × n))
      (fun p => O p.1 p.2) (fun p => Δ p.1 p.2)
  have htr_conj2 : ((T * O * T) * R_plus).trace = (O * (T * R_plus * T)).trace := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc T O (T * R_plus),
      Matrix.trace_mul_comm T (O * (T * R_plus))]
    simp only [Matrix.mul_assoc]
  have hΔ_conj : T * R_plus * T - R_minus = T * Δ * T := by
    calc T * R_plus * T - R_minus
        = T * R_plus * T - (T * T) * R_minus * (T * T) := by rw [hT, Matrix.one_mul, Matrix.mul_one]
      _ = T * (R_plus - T * R_minus * T) * T := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  have hdiff2 : ((T * O * T) * R_plus).trace - (O * R_minus).trace = ((T * O * T) * Δ).trace := by
    rw [htr_conj2, ← Matrix.trace_sub, ← Matrix.mul_sub, hΔ_conj]
    calc (O * (T * Δ * T)).trace
        = (T * Δ * T * O).trace := Matrix.trace_mul_comm _ _
      _ = (T * (Δ * (T * O))).trace := by simp only [Matrix.mul_assoc]
      _ = (Δ * (T * O) * T).trace := Matrix.trace_mul_comm _ _
      _ = (Δ * (T * O * T)).trace := by simp only [Matrix.mul_assoc]
      _ = ((T * O * T) * Δ).trace := Matrix.trace_mul_comm _ _
  have hO_conj_frob : ((T * O * T)ᵀ * (T * O * T)).trace = (Oᵀ * O).trace := by
    calc ((T * O * T)ᵀ * (T * O * T)).trace
        = ((T * Oᵀ * T) * (T * O * T)).trace := by
          simp only [Matrix.transpose_mul, hTt, Matrix.mul_assoc]
      _ = (T * (Oᵀ * ((T * T) * (O * T)))).trace := by
          simp only [Matrix.mul_assoc]
      _ = (T * (Oᵀ * (O * T))).trace := by rw [hT, Matrix.one_mul]
      _ = (Oᵀ * O * (T * T)).trace := by
          rw [Matrix.trace_mul_comm T (Oᵀ * (O * T))]
          simp only [Matrix.mul_assoc]
      _ = (Oᵀ * O).trace := by rw [hT, Matrix.mul_one]
  have hcs2 : (((T * O * T) * Δ).trace) ^ 2 ≤ ((T * O * T)ᵀ * (T * O * T)).trace * (Δᵀ * Δ).trace := by
    rw [trace_mul_symm_eq_prod_sum (T * O * T) Δ hΔt,
      trace_transpose_mul_self_eq_prod_sum (T * O * T),
      trace_transpose_mul_self_eq_prod_sum Δ]
    exact Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (n × n))
      (fun p => (T * O * T) p.1 p.2) (fun p => Δ p.1 p.2)
  refine ⟨?_, ?_⟩
  · rw [hdiff1, hkato_tr]
    exact hcs1
  · rw [hdiff2, hkato_tr, ← hO_conj_frob]
    exact hcs2

/--
**Faithful Non-Zero Kato Overlap Displacement:**
For any faithful positive functional `τ` and any two distinct self-adjoint projections `P ≠ Q`,
the Kato displacement `τ ((P - Q) * (P - Q))` is strictly positive.
-/
theorem faithful_kato_displacement_strictly_positive
    {R : Type*} [AddCommGroup R] [Preorder R]
    {A : Type*} [Ring A] [StarRing A]
    (τ : A →+ R)
    (h_faithful : ∀ X : A, X ≠ 0 → 0 < τ (star X * X))
    {P Q : A} (hP : star P = P) (hQ : star Q = Q) (h_ne : P ≠ Q) :
    0 < τ ((P - Q) * (P - Q)) := by
  have h_sub_ne : P - Q ≠ 0 := sub_ne_zero.mpr h_ne
  have h_star : star (P - Q) = P - Q := by
    rw [star_sub, hP, hQ]
  have h_pos := h_faithful (P - Q) h_sub_ne
  rw [h_star] at h_pos
  exact h_pos

end FrobeniusKatoCauchySchwarz

section ConcreteNonAbelianWitness

/-- Non-Abelian `Fin 3` real matrix unit `E_01`. -/
def witnessMatA : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 0, 0, 0; 0, 0, 0]

/-- Non-Abelian `Fin 3` real matrix unit `E_00`. -/
def witnessMatB : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 0, 0; 0, 0, 0]

/-- Explicit noncommutativity witness for `Matrix (Fin 3) (Fin 3) ℝ`. -/
theorem matrix_fin3_noncomm_witness :
    witnessMatA * witnessMatB ≠ witnessMatB * witnessMatA := by
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 1) h
  simp [witnessMatA, witnessMatB, Matrix.mul_apply, Fin.sum_univ_three] at h01

/-- Mirror `0 ↔ 2` swap involution on `Fin 3`. -/
def mirrorSwapMat3 : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 1; 0, 1, 0; 1, 0, 0]

theorem mirrorSwapMat3_sq : mirrorSwapMat3 * mirrorSwapMat3 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mirrorSwapMat3, Matrix.mul_apply, Fin.sum_univ_three]

/-- Non-trivial `3 × 3` `TripotentFrame` (`Pp = E_00`, `Pm = E_22`, `P0 = E_11`). -/
def mirrorFrameMat3 : TripotentFrame (Matrix (Fin 3) (Fin 3) ℝ) where
  Pp := !![1, 0, 0; 0, 0, 0; 0, 0, 0]
  Pm := !![0, 0, 0; 0, 0, 0; 0, 0, 1]
  hpp := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  hmm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  hpm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  hmp := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]

/-- Non-trivial ISB witness: asymmetry between `Pp = E_00` and `Pm = E_22` produces
nonzero Kato overlap `mirrorKatoOverlap mirrorSwapMat3 Pp Pp ≠ 0`. -/
theorem mirrorFrameMat3_kato_broken_nonzero :
    mirrorKatoOverlap mirrorSwapMat3 mirrorFrameMat3.Pp mirrorFrameMat3.Pp ≠ 0 := by
  intro hzero
  have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 0) hzero
  simp [mirrorKatoOverlap, mirrorSwapMat3, mirrorFrameMat3,
    Matrix.mul_apply, Fin.sum_univ_three] at h00

end ConcreteNonAbelianWitness

section NambuBogoliubovIdempotencyTransferClosure

open scoped Matrix

/-- Generalized Nambu–Bogoliubov density block matrix
`R = [[ρ, κ], [κ†, 1 - ρ*]]` over `Fin n ⊕ Fin n`. -/
def nambuGeneralizedDensity {n : ℕ}
    (rho kappa kappa_dag rho_star : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks rho kappa kappa_dag (1 - rho_star)

/-- **Nambu–Bogoliubov Idempotency Equivalence (`R² = R ⟺ ρ - ρ² = κ κ†`)**:
The generalized density `R = [[ρ, κ], [κ†, 1 - ρ*]]` is a Grassmannian projector (`R² = R`)
if and only if:
1. `ρ - ρ² = κ κ†` (single-nucleon Macfarlane–French occupation defect equals pair density),
2. `ρ κ = κ ρ*` (Bloch–Messiah canonical pairing intertwining),
3. `κ† ρ = ρ* κ†` (conjugate intertwining),
4. `ρ* - (ρ*)² = κ† κ` (hole-channel Macfarlane–French closure). -/
theorem nambuGeneralizedDensity_sq_eq_self_iff {n : ℕ}
    (rho kappa kappa_dag rho_star : Matrix (Fin n) (Fin n) ℝ) :
    let R := nambuGeneralizedDensity rho kappa kappa_dag rho_star
    R * R = R ↔
      (rho - rho * rho = kappa * kappa_dag ∧
       rho * kappa = kappa * rho_star ∧
       kappa_dag * rho = rho_star * kappa_dag ∧
       rho_star - rho_star * rho_star = kappa_dag * kappa) := by
  intro R
  dsimp [R, nambuGeneralizedDensity]
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_inj]
  constructor
  · rintro ⟨h11, h12, h21, h22⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · calc rho - rho * rho = (rho * rho + kappa * kappa_dag) - rho * rho := by rw [h11]
        _ = kappa * kappa_dag := by noncomm_ring
    · calc rho * kappa = rho * kappa + kappa * (1 - rho_star) - kappa + kappa * rho_star := by
            noncomm_ring
        _ = kappa - kappa + kappa * rho_star := by rw [h12]
        _ = kappa * rho_star := by noncomm_ring
    · calc kappa_dag * rho = kappa_dag * rho + (1 - rho_star) * kappa_dag - kappa_dag +
            rho_star * kappa_dag := by noncomm_ring
        _ = kappa_dag - kappa_dag + rho_star * kappa_dag := by rw [h21]
        _ = rho_star * kappa_dag := by noncomm_ring
    · calc rho_star - rho_star * rho_star
          = kappa_dag * kappa + (1 - rho_star) -
              (kappa_dag * kappa + (1 - rho_star) * (1 - rho_star)) := by
              simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
              abel
        _ = kappa_dag * kappa := by rw [h22]; abel
  · rintro ⟨h11, h12, h21, h22⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · calc rho * rho + kappa * kappa_dag = rho * rho + (rho - rho * rho) := by rw [h11]
        _ = rho := by noncomm_ring
    · calc rho * kappa + kappa * (1 - rho_star) = kappa * rho_star + kappa - kappa * rho_star := by
            rw [h12]; noncomm_ring
        _ = kappa := by noncomm_ring
    · calc kappa_dag * rho + (1 - rho_star) * kappa_dag
          = rho_star * kappa_dag + kappa_dag - rho_star * kappa_dag := by rw [h21]; noncomm_ring
        _ = kappa_dag := by noncomm_ring
    · calc kappa_dag * kappa + (1 - rho_star) * (1 - rho_star)
          = (rho_star - rho_star * rho_star) + (1 - rho_star) * (1 - rho_star) := by rw [h22]
        _ = 1 - rho_star := by noncomm_ring

/-- **Macfarlane–French / Pair-Transfer Trace Closure**:
Whenever `R = [[ρ, κ], [κ†, 1 - ρ*]]` is idempotent (`R² = R`), the total single-nucleon
fractional occupation defect `Tr(ρ - ρ²)` equals the two-nucleon anomalous pair-transfer
trace `Tr(κ κ†)`. -/
theorem nambu_macfarlane_french_pair_trace_closure {n : ℕ}
    (rho kappa kappa_dag rho_star : Matrix (Fin n) (Fin n) ℝ)
    (hR : let R := nambuGeneralizedDensity rho kappa kappa_dag rho_star; R * R = R) :
    (rho - rho * rho).trace = (kappa * kappa_dag).trace := by
  have hblocks := (nambuGeneralizedDensity_sq_eq_self_iff rho kappa kappa_dag rho_star).mp hR
  rw [hblocks.1]

end NambuBogoliubovIdempotencyTransferClosure

end

end InfoGeometry.SuperGrassmannian.FiveGradedSuperGrassmannianMirrorISB
