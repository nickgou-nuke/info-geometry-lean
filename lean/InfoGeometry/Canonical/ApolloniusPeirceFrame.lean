/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.PeirceTangentParaHermitian
import InfoGeometry.Canonical.PeirceAitchisonAction
import InfoGeometry.ParaKahler.ApolloniusCylinder
import InfoGeometry.Physics.AitchisonRapidityApollonian

/-!
# A real Apollonius coordinate frame in the native Peirce tangent

The map `(ξ,θ) ↦ [[0,ξ+θ],[ξ−θ,0]]` is a real-linear injection into the existing
complex idempotent tangent at the native matrix unit `E₀₀`. Its pullbacks of
the PR 532 real trace forms are twice the existing cylinder metric and
two-form. The Peirce involution becomes the coordinate swap.

This supplies the correct pointwise compatibility for those two cylinder
forms without identifying their historical diagonal involution with the
Peirce involution. The image is a real plane inside the full complex tangent.
No global manifold, integrability, or closedness claim is made.
-/

noncomputable section

namespace InfoGeometry.Canonical.ApolloniusPeirceFrame

open MatrixPeirceZorn.MatrixGeometry
open MatrixPeirceZorn.PeirceTangentParaHermitian
open InfoGeometry.ParaKahler.ApolloniusCylinder
  (evalMetric evalSymplectic paraMetric)
open InfoGeometry.Physics.AitchisonRapidityApollonian
open InfoGeometry.Canonical.PeirceAitchisonAction
open scoped Matrix

local notation "P₀" => (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ))

private theorem projection_idempotent : P₀ * P₀ = P₀ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.single_apply, Matrix.mul_apply, Fin.sum_univ_two]

/-- A real coordinate plane in the actual native complex matrix tangent. -/
def cylinderFrame : (Fin 2 → ℝ) →ₗ[ℝ] tangentSpace P₀ where
  toFun v := ⟨!![0, ((v 0 + v 1 : ℝ) : ℂ);
      ((v 0 - v 1 : ℝ) : ℂ), 0], by
    rw [mem_tangentSpace]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.single_apply, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]⟩
  map_add' v w := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Pi.add_apply, Complex.ofReal_add, Complex.ofReal_sub] <;> ring
  map_smul' c v := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Pi.smul_apply, Matrix.smul_apply, smul_eq_mul,
        RCLike.real_smul_eq_coe_mul, Complex.ofReal_mul,
        Complex.ofReal_add, Complex.ofReal_sub] <;> ring

@[simp] theorem cylinderFrame_val (v : Fin 2 → ℝ) :
    (cylinderFrame v).val =
      !![0, ((v 0 + v 1 : ℝ) : ℂ); ((v 0 - v 1 : ℝ) : ℂ), 0] := rfl

theorem cylinderFrame_injective : Function.Injective cylinderFrame := by
  intro v w h
  have hp := congrArg (fun x : tangentSpace P₀ => (x.val 0 1).re) h
  have hm := congrArg (fun x : tangentSpace P₀ => (x.val 1 0).re) h
  change v 0 + v 1 = w 0 + w 1 at hp
  change v 0 - v 1 = w 0 - w 1 at hm
  funext i
  fin_cases i <;> simp <;> linarith

/-- The native Peirce involution is the swap of the two real coordinates. -/
theorem cylinderFrame_paraMap (v : Fin 2 → ℝ) :
    paraMap P₀ projection_idempotent (cylinderFrame v) =
      cylinderFrame ![v 1, v 0] := by
  apply Subtype.ext
  rw [paraMap_val, cylinderFrame_val, cylinderFrame_val]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.single_apply, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      Complex.ofReal_add, Complex.ofReal_sub] <;> ring

/-- The unnormalized trace supplies twice the historical neutral metric. -/
theorem cylinderFrame_traceForm (v w : Fin 2 → ℝ) :
    realTraceForm P₀ (cylinderFrame v) (cylinderFrame w) =
      2 * evalMetric v w := by
  rw [realTraceForm_apply, cylinderFrame_val, cylinderFrame_val]
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
    evalMetric, paraMetric, Matrix.mulVec, dotProduct, Complex.mul_re] <;> ring

/-- The left-`K` trace convention supplies twice the historical two-form,
including its orientation. -/
theorem cylinderFrame_symplecticForm (v w : Fin 2 → ℝ) :
    realSymplecticForm P₀ projection_idempotent (cylinderFrame v) (cylinderFrame w) =
      2 * evalSymplectic v w := by
  rw [realSymplecticForm_apply, cylinderFrame_paraMap, cylinderFrame_traceForm]
  simp [evalMetric, evalSymplectic, paraMetric,
    InfoGeometry.ParaKahler.ApolloniusCylinder.symplecticForm,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- Anti-isometry of the correct coordinate swap is transported from the
actual native tangent theorem. -/
theorem coordinateSwap_metric_anti_isometry (v w : Fin 2 → ℝ) :
    evalMetric ![v 1, v 0] ![w 1, w 0] = -evalMetric v w := by
  have h := realTraceForm_para_anti_isometry P₀ projection_idempotent
    (cylinderFrame v) (cylinderFrame w)
  rw [cylinderFrame_paraMap, cylinderFrame_paraMap,
    cylinderFrame_traceForm, cylinderFrame_traceForm] at h
  linarith

/-- The same coordinate swap relates the metric and two-form. -/
theorem coordinateSwap_metric_symplectic (v w : Fin 2 → ℝ) :
    evalMetric ![v 1, v 0] w = evalSymplectic v w := by
  have h := cylinderFrame_symplecticForm v w
  rw [realSymplecticForm_apply, cylinderFrame_paraMap, cylinderFrame_traceForm] at h
  linarith

/-- The chosen positive radial line carries exactly the existing binary
Aitchison squared distance in rapidity coordinates. -/
theorem radial_trace_eq_aitchisonDistanceSq (P Q : BinarySimplexPoint) :
    realTraceForm P₀
      (cylinderFrame ![P.rapidity - Q.rapidity, 0])
      (cylinderFrame ![P.rapidity - Q.rapidity, 0]) =
      aitchisonDistanceSq P Q := by
  rw [cylinderFrame_traceForm, aitchison_distance_rapidity_sq]
  simp [evalMetric, paraMetric, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- Reciprocal odds scaling on the two Peirce corners transports to the
explicit boost on the real frame, with boost parameter `logit = 2 * rapidity`. -/
theorem tangentAction_cylinderFrame (q : BinarySimplexPoint) (v : Fin 2 → ℝ) :
    let a := (q.odds + q.odds⁻¹) / 2
    let b := (q.odds - q.odds⁻¹) / 2
    tangentAction P₀ projection_idempotent q (cylinderFrame v) =
      cylinderFrame ![a * v 0 + b * v 1, b * v 0 + a * v 1] := by
  dsimp only
  calc
    _ = ((q.odds + q.odds⁻¹) / 2) • cylinderFrame v +
        ((q.odds - q.odds⁻¹) / 2) • cylinderFrame ![v 1, v 0] := by
      rw [tangentAction_closedForm, cylinderFrame_paraMap]
    _ = cylinderFrame (((q.odds + q.odds⁻¹) / 2) • v +
        ((q.odds - q.odds⁻¹) / 2) • ![v 1, v 0]) := by
      simp only [map_add, map_smul]
    _ = _ := by
      apply congrArg cylinderFrame
      funext i
      fin_cases i <;> simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring

end InfoGeometry.Canonical.ApolloniusPeirceFrame
