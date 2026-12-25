/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.ChiralPlabic.Exterior16

/-! # Chiral blocks of the finite Dirac operator -/
noncomputable section
namespace InfoGeometry.ChiralPlabic.Exterior16
set_option maxHeartbeats 400000

theorem projector_plus_idem :
    chiralProjectorPlus.comp chiralProjectorPlus = chiralProjectorPlus := by
  apply LinearMap.ext
  intro ω
  funext b
  rcases b with ⟨b0, b1, b2, b3⟩
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
    simp [chiralProjectorPlus, chiralityEnd] <;> ring

theorem projector_minus_idem :
    chiralProjectorMinus.comp chiralProjectorMinus = chiralProjectorMinus := by
  apply LinearMap.ext
  intro ω
  funext b
  rcases b with ⟨b0, b1, b2, b3⟩
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
    simp [chiralProjectorMinus, chiralityEnd] <;> ring

theorem dirac_blocks_sum (k : Fin 4 → ℝ) :
    chiralDiracPlus k + chiralDiracMinus k = chiralDirac k := by
  apply LinearMap.ext
  intro ω
  funext b
  have h := congrFun (LinearMap.congr_fun (dirac_anticommute k) ω) b
  have h' := congrFun (LinearMap.congr_fun (dirac_anticommute k) (chiralityEnd ω)) b
  have hsq := LinearMap.congr_fun chirality_sq ω
  simp only [LinearMap.comp_apply, LinearMap.neg_apply, Pi.neg_apply] at h h'
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at hsq
  rw [hsq] at h'
  simp only [chiralDiracPlus, chiralDiracMinus, chiralProjectorPlus,
    chiralProjectorMinus, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.smul_apply, LinearMap.id_apply, LinearMap.sub_apply,
    map_add, map_sub, map_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul] 
  rw [h, h']
  ring

end InfoGeometry.ChiralPlabic.Exterior16
