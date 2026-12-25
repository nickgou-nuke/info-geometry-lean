/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare
import InfoGeometry.SuperGrassmannian.TripotentFrameHomogeneousOrbit
import InfoGeometry.Quantum.DoubleCopyBridge
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# 5-Graded `[g_{+1}, g_{+1}] → g_{+2}` Bracket and Double-Copy Algebraic Map

Pure-mathematics bridge connecting the 5-graded Peirce algebra of
`InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare.TripotentFrame`,
its unit-group conjugacy orbit `InfoGeometry.SuperGrassmannian.TripotentFrameHomogeneousOrbit`,
and the doubled-space operator `InfoGeometry.Quantum.DoubleCopyBridge.doubleCopyGravityOp`:

1. **5-graded Lie bracket & symmetric double-copy map on `g_{+1}`**:
   For any `F : TripotentFrame A` over `[Ring A]`, define
   * `gradeP1LieBracket F X Y := F.gradeP1 X * F.gradeP1 Y - F.gradeP1 Y * F.gradeP1 X`,
   * `gradeP1DoubleCopy F X Y := F.gradeP1 X * F.gradeP1 Y + F.gradeP1 Y * F.gradeP1 X`.
   Both land in `g_{+2}` (`F.gradeP2`), have `ad_J`-eigenvalue `+2`, annihilate `g_{+1}` and `g_{+2}`,
   and satisfy the exact channel decomposition
   `2 * (F.gradeP1 X * F.gradeP1 Y) = gradeP1DoubleCopy F X Y + gradeP1LieBracket F X Y`.
2. **`Aˣ`-conjugation equivariance**: Under `TripotentFrameHomogeneousOrbit.conjugateFrame g F`,
   both `gradeP1LieBracket` and `gradeP1DoubleCopy` are equivariant for the inner unit action.
3. **`DoubledSpace E` realization**: Construct an explicit nontrivial
   `TripotentFrame (DoubledSpace E →L[ℝ] DoubledSpace E)` (`doubledTripotentFrame`) from any
   idempotent `e : E →L[ℝ] E`, and prove the exact `P0`/`modular_j` alignment theorem under which
   `DoubleCopyBridge.doubleCopyGravityOp A1 A2` equals `s • gradeP1DoubleCopy F A1.field A2.field`
   and lies in `g_{+2}`.
4. **Non-commuting `3 × 3` matrix witness** (`Pp = E_{00}`, `Pm = E_{22}`, `P0 = E_{11}`).

## Scope Firewall (BCJ / Quantum Gravity Boundary)
This module establishes **finite-dimensional / operator-algebraic** identities for the
5-graded Jordan–Lie bracket `[g_{+1}, g_{+1}] ⊆ g_{+2}`, the symmetric square/double-copy product
`{g_{+1}, g_{+1}} ⊆ g_{+2}`, and the doubled-space operator `doubleCopyGravityOp`.
It does **NOT** prove all-loop Bern–Carrasco–Johansson (BCJ) kinematic numerator identities,
color–kinematics duality for scattering amplitudes, or continuum 4D quantum gravity.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.PureMath.FiveGradedDoubleCopyBracketBridge

open InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare
open InfoGeometry.SuperGrassmannian.TripotentFrameHomogeneousOrbit
open InfoGeometry.Quantum.DoubleCopyBridge
open InfoGeometry.Krein

section AbstractFiveGradedDoubleCopy

variable {A : Type*} [Ring A] (F : TripotentFrame A)

/-- Antisymmetric 5-graded Lie bracket `[g_{+1}(X), g_{+1}(Y)]`. -/
def gradeP1LieBracket (X Y : A) : A :=
  F.gradeP1 X * F.gradeP1 Y - F.gradeP1 Y * F.gradeP1 X

/-- Symmetric 5-graded double-copy product `{g_{+1}(X), g_{+1}(Y)}`. -/
def gradeP1DoubleCopy (X Y : A) : A :=
  F.gradeP1 X * F.gradeP1 Y + F.gradeP1 Y * F.gradeP1 X

theorem gradeP1LieBracket_eq_gradeP2 (X Y : A) :
    gradeP1LieBracket F X Y = F.gradeP2 (X * F.P0 * Y - Y * F.P0 * X) := by
  unfold gradeP1LieBracket
  rw [(F.five_grade_multiplication_laws X Y).1, (F.five_grade_multiplication_laws Y X).1,
    F.gradeP2_sub]

theorem gradeP1DoubleCopy_eq_gradeP2 (X Y : A) :
    gradeP1DoubleCopy F X Y = F.gradeP2 (X * F.P0 * Y + Y * F.P0 * X) := by
  unfold gradeP1DoubleCopy
  rw [(F.five_grade_multiplication_laws X Y).1, (F.five_grade_multiplication_laws Y X).1,
    F.gradeP2_add]

theorem gradeP1LieBracket_antisymm (X Y : A) :
    gradeP1LieBracket F X Y = -gradeP1LieBracket F Y X := by
  unfold gradeP1LieBracket
  noncomm_ring

theorem gradeP1LieBracket_self (X : A) :
    gradeP1LieBracket F X X = 0 := by
  unfold gradeP1LieBracket
  exact sub_self _

theorem gradeP1DoubleCopy_symm (X Y : A) :
    gradeP1DoubleCopy F X Y = gradeP1DoubleCopy F Y X := by
  unfold gradeP1DoubleCopy
  exact add_comm _ _

/-- Channel decomposition `2 * (g_{+1}(X) * g_{+1}(Y)) = {g_{+1}(X), g_{+1}(Y)} + [g_{+1}(X), g_{+1}(Y)]`. -/
theorem gradeP1_channel_identity (X Y : A) :
    2 * (F.gradeP1 X * F.gradeP1 Y) =
      gradeP1DoubleCopy F X Y + gradeP1LieBracket F X Y := by
  unfold gradeP1DoubleCopy gradeP1LieBracket
  noncomm_ring

/-- Squaring a grade-`+1` element lands in `g_{+2}` via the diagonal double copy. -/
theorem gradeP1DoubleCopy_self (X : A) :
    gradeP1DoubleCopy F X X = 2 * (F.gradeP1 X * F.gradeP1 X) ∧
    gradeP1DoubleCopy F X X = 2 * F.gradeP2 (X * F.P0 * X) := by
  refine ⟨?_, ?_⟩
  · unfold gradeP1DoubleCopy; noncomm_ring
  · rw [gradeP1DoubleCopy_eq_gradeP2, F.gradeP2_add]
    noncomm_ring

/-- `ad_J`-eigenvalue `+2` for both `gradeP1LieBracket` and `gradeP1DoubleCopy`. -/
theorem gradeP1_brackets_adJ_eigenvalue (X Y : A) :
    (F.J * gradeP1LieBracket F X Y - gradeP1LieBracket F X Y * F.J =
      2 * gradeP1LieBracket F X Y) ∧
    (F.J * gradeP1DoubleCopy F X Y - gradeP1DoubleCopy F X Y * F.J =
      2 * gradeP1DoubleCopy F X Y) := by
  refine ⟨?_, ?_⟩
  · rw [gradeP1LieBracket_eq_gradeP2]
    exact (F.adJ_eigenvalues (X * F.P0 * Y - Y * F.P0 * X)).1
  · rw [gradeP1DoubleCopy_eq_gradeP2]
    exact (F.adJ_eigenvalues (X * F.P0 * Y + Y * F.P0 * X)).1

/-- Grade-`+2` outputs of `gradeP1LieBracket` and `gradeP1DoubleCopy` are preserved by `F.gradeP2`
and annihilate all `g_{+1}` and `g_{+2}` elements on both sides. -/
theorem gradeP1_brackets_closure_and_nilpotency (X Y Z : A) :
    F.gradeP2 (gradeP1LieBracket F X Y) = gradeP1LieBracket F X Y ∧
    F.gradeP2 (gradeP1DoubleCopy F X Y) = gradeP1DoubleCopy F X Y ∧
    gradeP1LieBracket F X Y * F.gradeP1 Z = 0 ∧
    F.gradeP1 Z * gradeP1LieBracket F X Y = 0 ∧
    gradeP1LieBracket F X Y * F.gradeP2 Z = 0 ∧
    F.gradeP2 Z * gradeP1LieBracket F X Y = 0 ∧
    gradeP1DoubleCopy F X Y * F.gradeP1 Z = 0 ∧
    F.gradeP1 Z * gradeP1DoubleCopy F X Y = 0 ∧
    gradeP1DoubleCopy F X Y * F.gradeP2 Z = 0 ∧
    F.gradeP2 Z * gradeP1DoubleCopy F X Y = 0 := by
  have hP2_idem : ∀ W : A, F.gradeP2 (F.gradeP2 W) = F.gradeP2 W := by
    intro W
    unfold TripotentFrame.gradeP2
    calc
      F.Pp * (F.Pp * W * F.Pm) * F.Pm = (F.Pp * F.Pp) * W * (F.Pm * F.Pm) := by noncomm_ring
      _ = F.Pp * W * F.Pm := by rw [F.hpp, F.hmm]
  rw [gradeP1LieBracket_eq_gradeP2, gradeP1DoubleCopy_eq_gradeP2]
  refine ⟨hP2_idem _, hP2_idem _,
    (F.five_grade_multiplication_laws _ Z).2.2.1, ?_,
    (F.five_grade_multiplication_laws _ Z).2.2.2,
    (F.five_grade_multiplication_laws Z _).2.2.2,
    (F.five_grade_multiplication_laws _ Z).2.2.1, ?_,
    (F.five_grade_multiplication_laws _ Z).2.2.2,
    (F.five_grade_multiplication_laws Z _).2.2.2⟩
  · exact F.gradeP1_mul_gradeP2 Z _
  · exact F.gradeP1_mul_gradeP2 Z _

end AbstractFiveGradedDoubleCopy

section ConjugationEquivariance

variable {A : Type*} [Ring A]

local instance unitAction : MulAction Aˣ A :=
  InfoGeometry.Canonical.IdempotentOrbitContracts.unitConjugation
local instance unitActionSMul : SMul Aˣ A := unitAction.toSMul

/-- `Aˣ`-conjugation equivariance of `gradeP1LieBracket` along `conjugateFrame`. -/
theorem gradeP1LieBracket_conjugateFrame (g : Aˣ) (F : TripotentFrame A) (X Y : A) :
    gradeP1LieBracket (conjugateFrame g F) (g • X) (g • Y) =
      g • gradeP1LieBracket F X Y := by
  unfold gradeP1LieBracket
  rw [conjugateFrame_gradeP1, conjugateFrame_gradeP1, ← unitConjugation_mul,
    ← unitConjugation_mul, ← unitConjugation_sub]

/-- `Aˣ`-conjugation equivariance of `gradeP1DoubleCopy` along `conjugateFrame`. -/
theorem gradeP1DoubleCopy_conjugateFrame (g : Aˣ) (F : TripotentFrame A) (X Y : A) :
    gradeP1DoubleCopy (conjugateFrame g F) (g • X) (g • Y) =
      g • gradeP1DoubleCopy F X Y := by
  unfold gradeP1DoubleCopy
  rw [conjugateFrame_gradeP1, conjugateFrame_gradeP1, ← unitConjugation_mul,
    ← unitConjugation_mul, ← unitConjugation_add]

end ConjugationEquivariance

section DoubledSpaceRealization

variable {E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Diagonal lift `(x, ξ) ↦ (T x, T ξ)` of an operator `T : E →L[ℝ] E` onto `DoubledSpace E`. -/
def doubledDiagOp (T : E →L[ℝ] E) : DoubledSpace E →L[ℝ] DoubledSpace E where
  toFun u := WithLp.toLp (2 : ENNReal) (T (WithLp.fst u), T (WithLp.snd u))
  map_add' u v := by
    simpa [WithLp.add_fst, WithLp.add_snd, map_add] using
      (WithLp.toLp_add (p := (2 : ENNReal))
        (x := (T (WithLp.fst u), T (WithLp.snd u)))
        (y := (T (WithLp.fst v), T (WithLp.snd v))))
  map_smul' c u := by
    simpa [WithLp.smul_fst, WithLp.smul_snd, map_smul] using
      (WithLp.toLp_smul (p := (2 : ENNReal)) (c := c)
        (x := (T (WithLp.fst u), T (WithLp.snd u))))
  cont :=
    (WithLp.prod_continuous_toLp (p := (2 : ENNReal)) (α := E) (β := E)).comp
      ((T.continuous.comp (WithLp.continuous_fst (p := (2 : ENNReal)) (α := E) (β := E))).prodMk
       (T.continuous.comp (WithLp.continuous_snd (p := (2 : ENNReal)) (α := E) (β := E))))

omit [CompleteSpace E] in
@[simp]
theorem doubledDiagOp_apply (T : E →L[ℝ] E) (u : DoubledSpace E) :
    doubledDiagOp T u = WithLp.toLp (2 : ENNReal) (T (WithLp.fst u), T (WithLp.snd u)) := rfl

omit [CompleteSpace E] in
theorem doubledDiagOp_id :
    doubledDiagOp (ContinuousLinearMap.id ℝ E) = ContinuousLinearMap.id ℝ (DoubledSpace E) := by
  apply ContinuousLinearMap.ext; intro u
  apply DoubledSpace.ext <;> simp

omit [CompleteSpace E] in
theorem doubledDiagOp_comp (T₁ T₂ : E →L[ℝ] E) :
    doubledDiagOp (T₁.comp T₂) = (doubledDiagOp T₁).comp (doubledDiagOp T₂) := by
  apply ContinuousLinearMap.ext; intro u
  apply DoubledSpace.ext <;> simp

omit [CompleteSpace E] in
theorem doubledDiagOp_add (T₁ T₂ : E →L[ℝ] E) :
    doubledDiagOp (T₁ + T₂) = doubledDiagOp T₁ + doubledDiagOp T₂ := by
  apply ContinuousLinearMap.ext; intro u
  apply DoubledSpace.ext <;> simp

omit [CompleteSpace E] in
theorem doubledDiagOp_sub (T₁ T₂ : E →L[ℝ] E) :
    doubledDiagOp (T₁ - T₂) = doubledDiagOp T₁ - doubledDiagOp T₂ := by
  apply ContinuousLinearMap.ext; intro u
  apply DoubledSpace.ext <;> simp

omit [CompleteSpace E] in
theorem doubledDiagOp_comm_modular_j (T : E →L[ℝ] E) :
    (doubledDiagOp T).comp (modular_j (E := E)) =
      (modular_j (E := E)).comp (doubledDiagOp T) := by
  apply ContinuousLinearMap.ext; intro u
  apply DoubledSpace.ext <;> simp

/-- Symmetric projector `P_sym = (1/2) • (id + modular_j)` onto `{(x, x)}` in `DoubledSpace E`. -/
def modularSymProj : DoubledSpace E →L[ℝ] DoubledSpace E :=
  (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ (DoubledSpace E) + modular_j (E := E))

/-- Antisymmetric projector `P_asym = (1/2) • (id - modular_j)` onto `{(x, -x)}` in `DoubledSpace E`. -/
def modularAsymProj : DoubledSpace E →L[ℝ] DoubledSpace E :=
  (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ (DoubledSpace E) - modular_j (E := E))

omit [CompleteSpace E] in
theorem modularSymProj_add_asymProj :
    modularSymProj (E := E) + modularAsymProj (E := E) =
      ContinuousLinearMap.id ℝ (DoubledSpace E) := by
  apply ContinuousLinearMap.ext; intro u
  apply DoubledSpace.ext <;> simp [modularSymProj, modularAsymProj] <;> module

theorem modularAsymProj_comp_self :
    (modularAsymProj (E := E)).comp modularAsymProj = modularAsymProj := by
  apply ContinuousLinearMap.ext; intro u
  apply DoubledSpace.ext <;> simp [modularAsymProj] <;> module

theorem modular_j_comp_modularSymProj :
    (modular_j (E := E)).comp modularSymProj = modularSymProj := by
  apply ContinuousLinearMap.ext; intro u
  apply DoubledSpace.ext <;> simp [modularSymProj, add_comm]

omit [CompleteSpace E] in
theorem modularAsymProj_comm_doubledDiagOp (T : E →L[ℝ] E) :
    (modularAsymProj (E := E)).comp (doubledDiagOp T) =
      (doubledDiagOp T).comp (modularAsymProj (E := E)) := by
  apply ContinuousLinearMap.ext; intro u
  apply DoubledSpace.ext <;> simp [modularAsymProj]

omit [CompleteSpace E] in
private theorem doubledDiagOp_zero :
    doubledDiagOp (0 : E →L[ℝ] E) = 0 := by
  apply ContinuousLinearMap.ext; intro u
  apply DoubledSpace.ext <;> simp [doubledDiagOp]

/-- Canonical `TripotentFrame` on `DoubledSpace E →L[ℝ] DoubledSpace E` induced by any
idempotent `e : E →L[ℝ] E`, placing `P_0 = modularSymProj` (exact `+1`-eigenspace of `modular_j`)
and splitting `modularAsymProj` via `e` and `id - e`. -/
def doubledTripotentFrame (e : E →L[ℝ] E) (he : e.comp e = e) :
    TripotentFrame (DoubledSpace E →L[ℝ] DoubledSpace E) where
  Pp := (modularAsymProj (E := E)).comp (doubledDiagOp e)
  Pm := (modularAsymProj (E := E)).comp (doubledDiagOp (ContinuousLinearMap.id ℝ E - e))
  hpp := by
    calc
      (modularAsymProj.comp (doubledDiagOp e)).comp (modularAsymProj.comp (doubledDiagOp e))
          = (modularAsymProj.comp ((doubledDiagOp e).comp modularAsymProj)).comp (doubledDiagOp e) := by
            simp only [ContinuousLinearMap.comp_assoc]
      _ = (modularAsymProj.comp modularAsymProj).comp ((doubledDiagOp e).comp (doubledDiagOp e)) := by
            rw [← modularAsymProj_comm_doubledDiagOp e]
            simp only [ContinuousLinearMap.comp_assoc]
      _ = modularAsymProj.comp (doubledDiagOp e) := by
            rw [modularAsymProj_comp_self, ← doubledDiagOp_comp, he]
  hmm := by
    have he1 : (ContinuousLinearMap.id ℝ E - e).comp (ContinuousLinearMap.id ℝ E - e) =
        ContinuousLinearMap.id ℝ E - e := by
      calc
        (ContinuousLinearMap.id ℝ E - e).comp (ContinuousLinearMap.id ℝ E - e)
            = ContinuousLinearMap.id ℝ E - e - e + e.comp e := by
              simp [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]
              abel
        _ = ContinuousLinearMap.id ℝ E - e := by rw [he]; abel
    have hc := (modularAsymProj_comm_doubledDiagOp (ContinuousLinearMap.id ℝ E - e)).symm
    calc
      (modularAsymProj.comp (doubledDiagOp (ContinuousLinearMap.id ℝ E - e))).comp
          (modularAsymProj.comp (doubledDiagOp (ContinuousLinearMap.id ℝ E - e)))
          = (modularAsymProj.comp
              ((doubledDiagOp (ContinuousLinearMap.id ℝ E - e)).comp modularAsymProj)).comp
              (doubledDiagOp (ContinuousLinearMap.id ℝ E - e)) := by
            simp only [ContinuousLinearMap.comp_assoc]
      _ = (modularAsymProj.comp
            (modularAsymProj.comp (doubledDiagOp (ContinuousLinearMap.id ℝ E - e)))).comp
            (doubledDiagOp (ContinuousLinearMap.id ℝ E - e)) := by rw [← hc]
      _ = (modularAsymProj.comp modularAsymProj).comp
            ((doubledDiagOp (ContinuousLinearMap.id ℝ E - e)).comp
              (doubledDiagOp (ContinuousLinearMap.id ℝ E - e))) := by
            simp only [ContinuousLinearMap.comp_assoc]
      _ = modularAsymProj.comp (doubledDiagOp (ContinuousLinearMap.id ℝ E - e)) := by
            rw [modularAsymProj_comp_self, ← doubledDiagOp_comp, he1]
  hpm := by
    have h0 : e.comp (ContinuousLinearMap.id ℝ E - e) = 0 := by
      simp [ContinuousLinearMap.comp_sub, he]
    have hc := (modularAsymProj_comm_doubledDiagOp e).symm
    calc
      (modularAsymProj.comp (doubledDiagOp e)).comp
          (modularAsymProj.comp (doubledDiagOp (ContinuousLinearMap.id ℝ E - e)))
          = (modularAsymProj.comp ((doubledDiagOp e).comp modularAsymProj)).comp
              (doubledDiagOp (ContinuousLinearMap.id ℝ E - e)) := by
            simp only [ContinuousLinearMap.comp_assoc]
      _ = (modularAsymProj.comp
            (modularAsymProj.comp (doubledDiagOp e))).comp
            (doubledDiagOp (ContinuousLinearMap.id ℝ E - e)) := by rw [hc]
      _ = (modularAsymProj.comp modularAsymProj).comp
            ((doubledDiagOp e).comp (doubledDiagOp (ContinuousLinearMap.id ℝ E - e))) := by
            simp only [ContinuousLinearMap.comp_assoc]
      _ = 0 := by rw [← doubledDiagOp_comp, h0, doubledDiagOp_zero, ContinuousLinearMap.comp_zero]
  hmp := by
    have h0 : (ContinuousLinearMap.id ℝ E - e).comp e = 0 := by
      simp [ContinuousLinearMap.sub_comp, he]
    have hc := (modularAsymProj_comm_doubledDiagOp (ContinuousLinearMap.id ℝ E - e)).symm
    calc
      (modularAsymProj.comp (doubledDiagOp (ContinuousLinearMap.id ℝ E - e))).comp
          (modularAsymProj.comp (doubledDiagOp e))
          = (modularAsymProj.comp
              ((doubledDiagOp (ContinuousLinearMap.id ℝ E - e)).comp modularAsymProj)).comp
              (doubledDiagOp e) := by
            simp only [ContinuousLinearMap.comp_assoc]
      _ = (modularAsymProj.comp
            (modularAsymProj.comp (doubledDiagOp (ContinuousLinearMap.id ℝ E - e)))).comp
            (doubledDiagOp e) := by rw [hc]
      _ = (modularAsymProj.comp modularAsymProj).comp
            ((doubledDiagOp (ContinuousLinearMap.id ℝ E - e)).comp (doubledDiagOp e)) := by
            simp only [ContinuousLinearMap.comp_assoc]
      _ = 0 := by rw [← doubledDiagOp_comp, h0, doubledDiagOp_zero, ContinuousLinearMap.comp_zero]

theorem doubledTripotentFrame_P0 (e : E →L[ℝ] E) (he : e.comp e = e) :
    (doubledTripotentFrame e he).P0 = modularSymProj (E := E) := by
  unfold TripotentFrame.P0 doubledTripotentFrame
  change ContinuousLinearMap.id ℝ (DoubledSpace E) -
      modularAsymProj.comp (doubledDiagOp e) -
      modularAsymProj.comp (doubledDiagOp (ContinuousLinearMap.id ℝ E - e)) =
    modularSymProj
  have hsum :
      modularAsymProj.comp (doubledDiagOp e) +
        modularAsymProj.comp (doubledDiagOp (ContinuousLinearMap.id ℝ E - e)) =
      modularAsymProj := by
    rw [← ContinuousLinearMap.comp_add, ← doubledDiagOp_add, add_sub_cancel, doubledDiagOp_id,
      ContinuousLinearMap.comp_id]
  have hsym := modularSymProj_add_asymProj (E := E)
  calc
    ContinuousLinearMap.id ℝ (DoubledSpace E) -
        modularAsymProj.comp (doubledDiagOp e) -
        modularAsymProj.comp (doubledDiagOp (ContinuousLinearMap.id ℝ E - e))
        = ContinuousLinearMap.id ℝ (DoubledSpace E) -
            (modularAsymProj.comp (doubledDiagOp e) +
              modularAsymProj.comp (doubledDiagOp (ContinuousLinearMap.id ℝ E - e))) := by
          abel
    _ = ContinuousLinearMap.id ℝ (DoubledSpace E) - modularAsymProj := by rw [hsum]
    _ = modularSymProj := by rw [← hsym]; abel

theorem doubledTripotentFrame_aligned (e : E →L[ℝ] E) (he : e.comp e = e) :
    (modular_j (E := E)).comp (doubledTripotentFrame e he).Pp =
      (doubledTripotentFrame e he).Pp.comp (modular_j (E := E)) ∧
    (modular_j (E := E)).comp (doubledTripotentFrame e he).Pm =
      (doubledTripotentFrame e he).Pm.comp (modular_j (E := E)) ∧
    (modular_j (E := E)).comp (doubledTripotentFrame e he).P0 =
      (1 : ℝ) • (doubledTripotentFrame e he).P0 := by
  have hmj_asym : (modular_j (E := E)).comp modularAsymProj =
      modularAsymProj.comp (modular_j (E := E)) := by
    apply ContinuousLinearMap.ext; intro u
    apply DoubledSpace.ext <;> simp [modularAsymProj]
  refine ⟨?_, ?_, ?_⟩
  · change (modular_j (E := E)).comp (modularAsymProj.comp (doubledDiagOp e)) =
      (modularAsymProj.comp (doubledDiagOp e)).comp (modular_j (E := E))
    rw [← ContinuousLinearMap.comp_assoc, hmj_asym, ContinuousLinearMap.comp_assoc,
      ← doubledDiagOp_comm_modular_j, ← ContinuousLinearMap.comp_assoc]
  · change (modular_j (E := E)).comp
        (modularAsymProj.comp (doubledDiagOp (ContinuousLinearMap.id ℝ E - e))) =
      (modularAsymProj.comp (doubledDiagOp (ContinuousLinearMap.id ℝ E - e))).comp
        (modular_j (E := E))
    rw [← ContinuousLinearMap.comp_assoc, hmj_asym, ContinuousLinearMap.comp_assoc,
      ← doubledDiagOp_comm_modular_j, ← ContinuousLinearMap.comp_assoc]
  · rw [doubledTripotentFrame_P0, one_smul]
    exact modular_j_comp_modularSymProj

/-- **Exact `P0`/`modular_j` Alignment Theorem for `doubleCopyGravityOp`**:
Whenever a `TripotentFrame` on `DoubledSpace E →L[ℝ] DoubledSpace E` aligns with `modular_j` via
the four minimal cross-channel conditions (`P0 ∘ J ∘ Pp = 0`, `Pm ∘ J ∘ Pp = 0`,
`Pm ∘ J ∘ P0 = 0`, `P0 ∘ J ∘ P0 = s • P0`), any two grade-`+1` `GaugeField` operators satisfy
`doubleCopyGravityOp A1 A2 = s • gradeP1DoubleCopy F A1.field A2.field`, landing in `g_{+2}`. -/
theorem doubleCopyGravityOp_eq_gradeP1DoubleCopy_of_aligned
    [FiniteDimensional ℝ E]
    (F : TripotentFrame (DoubledSpace E →L[ℝ] DoubledSpace E))
    (s : ℝ)
    (h0p : F.P0.comp ((modular_j (E := E)).comp F.Pp) = 0)
    (hmp : F.Pm.comp ((modular_j (E := E)).comp F.Pp) = 0)
    (hm0 : F.Pm.comp ((modular_j (E := E)).comp F.P0) = 0)
    (h00 : F.P0.comp ((modular_j (E := E)).comp F.P0) = s • F.P0)
    (A1 A2 : GaugeField E)
    (hA1 : F.gradeP1 A1.field = A1.field)
    (hA2 : F.gradeP1 A2.field = A2.field) :
    doubleCopyGravityOp A1 A2 = s • gradeP1DoubleCopy F A1.field A2.field ∧
    F.gradeP2 (doubleCopyGravityOp A1 A2) = doubleCopyGravityOp A1 A2 := by
  have hterm : ∀ X Y : DoubledSpace E →L[ℝ] DoubledSpace E,
      (F.gradeP1 X) * (modular_j (E := E)) * (F.gradeP1 Y) =
        s • (F.gradeP1 X * F.gradeP1 Y) := by
    intro X Y
    rw [(F.five_grade_multiplication_laws X Y).1]
    unfold TripotentFrame.gradeP1 TripotentFrame.gradeP2
    change (F.Pp * X * F.P0 + F.P0 * X * F.Pm) * modular_j *
        (F.Pp * Y * F.P0 + F.P0 * Y * F.Pm) = s • (F.Pp * (X * F.P0 * Y) * F.Pm)
    have h0p' : F.P0 * modular_j * F.Pp = 0 := by rw [mul_assoc]; exact h0p
    have hmp' : F.Pm * modular_j * F.Pp = 0 := by rw [mul_assoc]; exact hmp
    have hm0' : F.Pm * modular_j * F.P0 = 0 := by rw [mul_assoc]; exact hm0
    have h00' : F.P0 * modular_j * F.P0 = s • F.P0 := by rw [mul_assoc]; exact h00
    calc
      (F.Pp * X * F.P0 + F.P0 * X * F.Pm) * modular_j *
          (F.Pp * Y * F.P0 + F.P0 * Y * F.Pm)
          = F.Pp * X * (F.P0 * modular_j * F.Pp) * Y * F.P0 +
            F.Pp * X * (F.P0 * modular_j * F.P0) * Y * F.Pm +
            F.P0 * X * (F.Pm * modular_j * F.Pp) * Y * F.P0 +
            F.P0 * X * (F.Pm * modular_j * F.P0) * Y * F.Pm := by noncomm_ring
      _ = F.Pp.comp (X.comp ((s • F.P0).comp (Y.comp F.Pm))) := by
            rw [h0p', hmp', hm0', h00']
            noncomm_ring
      _ = s • (F.Pp * (X * F.P0 * Y) * F.Pm) := by
            change F.Pp.comp (X.comp ((s • F.P0).comp (Y.comp F.Pm))) =
              s • (F.Pp.comp ((X.comp (F.P0.comp Y)).comp F.Pm))
            simp only [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
              ContinuousLinearMap.comp_assoc]
  have h12 : A1.field.comp ((modular_j (E := E)).comp A2.field) =
      s • (F.gradeP1 A1.field * F.gradeP1 A2.field) := by
    conv_lhs => rw [← hA1, ← hA2]
    exact hterm A1.field A2.field
  have h21 : A2.field.comp ((modular_j (E := E)).comp A1.field) =
      s • (F.gradeP1 A2.field * F.gradeP1 A1.field) := by
    conv_lhs => rw [← hA1, ← hA2]
    exact hterm A2.field A1.field
  have hdc : doubleCopyGravityOp A1 A2 = s • gradeP1DoubleCopy F A1.field A2.field := by
    unfold doubleCopyGravityOp gradeP1DoubleCopy
    rw [h12, h21]
    exact (smul_add s _ _).symm
  refine ⟨hdc, ?_⟩
  rw [hdc]
  have hP2_smul : F.gradeP2 (s • gradeP1DoubleCopy F A1.field A2.field) =
      s • F.gradeP2 (gradeP1DoubleCopy F A1.field A2.field) := by
    unfold TripotentFrame.gradeP2
    change (F.Pp.comp (s • gradeP1DoubleCopy F A1.field A2.field)).comp F.Pm =
      s • ((F.Pp.comp (gradeP1DoubleCopy F A1.field A2.field)).comp F.Pm)
    simp only [ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp]
  rw [hP2_smul, (gradeP1_brackets_closure_and_nilpotency F A1.field A2.field 0).2.1]

/-- Corollary when `modular_j` commutes with `F.Pp, F.Pm` and acts as `s • F.P0` on `F.P0`
(including `doubledTripotentFrame e he` with `s = 1`). -/
theorem doubleCopyGravityOp_eq_gradeP1DoubleCopy_of_comm
    [FiniteDimensional ℝ E]
    (F : TripotentFrame (DoubledSpace E →L[ℝ] DoubledSpace E))
    (s : ℝ)
    (hPp : (modular_j (E := E)).comp F.Pp = F.Pp.comp (modular_j (E := E)))
    (hPm : (modular_j (E := E)).comp F.Pm = F.Pm.comp (modular_j (E := E)))
    (hP0 : (modular_j (E := E)).comp F.P0 = s • F.P0)
    (A1 A2 : GaugeField E)
    (hA1 : F.gradeP1 A1.field = A1.field)
    (hA2 : F.gradeP1 A2.field = A2.field) :
    doubleCopyGravityOp A1 A2 = s • gradeP1DoubleCopy F A1.field A2.field ∧
    F.gradeP2 (doubleCopyGravityOp A1 A2) = doubleCopyGravityOp A1 A2 := by
  refine doubleCopyGravityOp_eq_gradeP1DoubleCopy_of_aligned F s ?_ ?_ ?_ ?_ A1 A2 hA1 hA2
  · calc
      F.P0.comp ((modular_j (E := E)).comp F.Pp)
          = (F.P0 * F.Pp) * modular_j := by
            rw [hPp]; rfl
      _ = 0 := by
            rw [F.P0_Pp, zero_mul]
  · calc
      F.Pm.comp ((modular_j (E := E)).comp F.Pp)
          = (F.Pm * F.Pp) * modular_j := by
            rw [hPp]; rfl
      _ = 0 := by
            rw [F.hmp, zero_mul]
  · calc
      F.Pm.comp ((modular_j (E := E)).comp F.P0)
          = (F.Pm * F.P0) * modular_j := by
            have h0 : F.P0 * modular_j = modular_j * F.P0 := by
              unfold TripotentFrame.P0
              rw [sub_mul, sub_mul, mul_sub, mul_sub, one_mul, mul_one]
              have hPp' : modular_j * F.Pp = F.Pp * modular_j := hPp
              have hPm' : modular_j * F.Pm = F.Pm * modular_j := hPm
              rw [hPp', hPm']
            change F.Pm * (modular_j * F.P0) = (F.Pm * F.P0) * modular_j
            rw [← h0, mul_assoc]
      _ = 0 := by
            rw [F.Pm_P0, zero_mul]
  · rw [hP0, ContinuousLinearMap.comp_smul]
    change s • (F.P0 * F.P0) = s • F.P0
    rw [F.P0_idem]

/-- Unconditional doubled-space realization for `doubledTripotentFrame e he`. -/
theorem doubledTripotentFrame_doubleCopyGravityOp
    [FiniteDimensional ℝ E]
    (e : E →L[ℝ] E) (he : e.comp e = e)
    (A1 A2 : GaugeField E)
    (hA1 : (doubledTripotentFrame e he).gradeP1 A1.field = A1.field)
    (hA2 : (doubledTripotentFrame e he).gradeP1 A2.field = A2.field) :
    doubleCopyGravityOp A1 A2 =
      gradeP1DoubleCopy (doubledTripotentFrame e he) A1.field A2.field ∧
    (doubledTripotentFrame e he).gradeP2 (doubleCopyGravityOp A1 A2) =
      doubleCopyGravityOp A1 A2 := by
  have ha := doubledTripotentFrame_aligned e he
  have h := doubleCopyGravityOp_eq_gradeP1DoubleCopy_of_comm
    (doubledTripotentFrame e he) 1 ha.1 ha.2.1 ha.2.2 A1 A2 hA1 hA2
  rw [one_smul] at h
  exact h

end DoubledSpaceRealization

section ConcreteMatrixWitness

abbrev M3R := Matrix (Fin 3) (Fin 3) ℝ

/-- Diagonal rank-1 projectors `Pp = E_{0,0}` and `Pm = E_{2,2}` (`P0 = E_{1,1}`) in `M_3(ℝ)`. -/
def mat3Pp : M3R := !![1, 0, 0; 0, 0, 0; 0, 0, 0]
def mat3Pm : M3R := !![0, 0, 0; 0, 0, 0; 0, 0, 1]

def mat3Frame : TripotentFrame M3R where
  Pp := mat3Pp
  Pm := mat3Pm
  hpp := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [mat3Pp, Matrix.mul_apply, Fin.sum_univ_three]
  hmm := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [mat3Pm, Matrix.mul_apply, Fin.sum_univ_three]
  hpm := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [mat3Pp, mat3Pm, Matrix.mul_apply, Fin.sum_univ_three]
  hmp := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [mat3Pp, mat3Pm, Matrix.mul_apply, Fin.sum_univ_three]

/-- Grade `+1` witnesses `X = E_{0,1} + E_{1,2}` and `Y = E_{0,1} + 2 E_{1,2}` in `M_3(ℝ)`. -/
def mat3X : M3R := !![0, 1, 0; 0, 0, 1; 0, 0, 0]
def mat3Y2 : M3R := !![0, 1, 0; 0, 0, 2; 0, 0, 0]

theorem mat3_P0_eq :
    mat3Frame.P0 = !![0, 0, 0; 0, 1, 0; 0, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [TripotentFrame.P0, mat3Frame, mat3Pp, mat3Pm]

theorem mat3_X_Y2_gradeP1 :
    mat3Frame.gradeP1 mat3X = mat3X ∧ mat3Frame.gradeP1 mat3Y2 = mat3Y2 := by
  constructor <;>
  · rw [TripotentFrame.gradeP1, mat3_P0_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [mat3Frame, mat3Pp, mat3Pm, mat3X, mat3Y2]

/-- Non-commutativity `X * Y ≠ Y * X`, nonzero Lie bracket `[X, Y] = E_{0,2} ≠ 0`,
and nonzero symmetric double copy `{X, Y} = 3 E_{0,2} ≠ 0` in `M_3(ℝ)`. -/
theorem mat3_noncomm_and_nonzero_brackets :
    mat3X * mat3Y2 ≠ mat3Y2 * mat3X ∧
    gradeP1LieBracket mat3Frame mat3X mat3Y2 = !![0, 0, 1; 0, 0, 0; 0, 0, 0] ∧
    gradeP1LieBracket mat3Frame mat3X mat3Y2 ≠ 0 ∧
    gradeP1DoubleCopy mat3Frame mat3X mat3Y2 = !![0, 0, 3; 0, 0, 0; 0, 0, 0] ∧
    gradeP1DoubleCopy mat3Frame mat3X mat3Y2 ≠ 0 := by
  have hXY : mat3X * mat3Y2 = !![0, 0, 2; 0, 0, 0; 0, 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [mat3X, mat3Y2, Matrix.mul_apply, Fin.sum_univ_three]
  have hYX : mat3Y2 * mat3X = !![0, 0, 1; 0, 0, 0; 0, 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [mat3X, mat3Y2, Matrix.mul_apply, Fin.sum_univ_three]
  have hbr : gradeP1LieBracket mat3Frame mat3X mat3Y2 = !![0, 0, 1; 0, 0, 0; 0, 0, 0] := by
    unfold gradeP1LieBracket
    rw [mat3_X_Y2_gradeP1.1, mat3_X_Y2_gradeP1.2, hXY, hYX]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num
  have hdc : gradeP1DoubleCopy mat3Frame mat3X mat3Y2 = !![0, 0, 3; 0, 0, 0; 0, 0, 0] := by
    unfold gradeP1DoubleCopy
    rw [mat3_X_Y2_gradeP1.1, mat3_X_Y2_gradeP1.2, hXY, hYX]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num
  refine ⟨?_, hbr, ?_, hdc, ?_⟩
  · intro h
    have h02 := congrArg (fun M : M3R => M 0 2) h
    rw [hXY, hYX] at h02
    norm_num at h02
  · intro h
    have h02 := congrArg (fun M : M3R => M 0 2) h
    rw [hbr] at h02
    norm_num at h02
  · intro h
    have h02 := congrArg (fun M : M3R => M 0 2) h
    rw [hdc] at h02
    norm_num at h02

/-- Explicit T16 non-commutativity witness for `Matrix (Fin 3) (Fin 3) ℝ`. -/
theorem mat3_real_noncomm :
    ∃ A B : Matrix (Fin 3) (Fin 3) ℝ, A * B ≠ B * A :=
  ⟨mat3X, mat3Y2, mat3_noncomm_and_nonzero_brackets.1⟩

end ConcreteMatrixWitness

#print axioms gradeP1LieBracket_eq_gradeP2
#print axioms gradeP1DoubleCopy_eq_gradeP2
#print axioms gradeP1_channel_identity
#print axioms gradeP1DoubleCopy_self
#print axioms gradeP1_brackets_adJ_eigenvalue
#print axioms gradeP1_brackets_closure_and_nilpotency
#print axioms gradeP1LieBracket_conjugateFrame
#print axioms gradeP1DoubleCopy_conjugateFrame
#print axioms doubledTripotentFrame
#print axioms doubleCopyGravityOp_eq_gradeP1DoubleCopy_of_aligned
#print axioms doubleCopyGravityOp_eq_gradeP1DoubleCopy_of_comm
#print axioms doubledTripotentFrame_doubleCopyGravityOp
#print axioms mat3_noncomm_and_nonzero_brackets

end InfoGeometry.PureMath.FiveGradedDoubleCopyBracketBridge
