import InfoGeometry.Topology.WallpaperToWeylBridge
import InfoGeometry.Algebra.FiniteSpinAlgebra
import InfoGeometry.LLM.MirrorPhaseCuntzAttention

/-!
# Wallpaper glide to Mirror Phase attention bridge

This module connects the finite `pg` wallpaper glide relation to the finite
Mirror Phase attention projector (`MirrorPhaseCuntzAttention`):

* the `pg` glide satisfies `G (T_y p) = T_y⁻¹ (G p)` and its square `G²`
  commutes with `T_y`;
* orientation reversal is invariant under the `ZMod 2` Weyl total-charge readout;
* exact dyadic Mirror Phase attention is idempotent, preserves total branch mass,
  kills the two-branch anomaly, and fixes a `TwoBranchVector` iff its branch
  anomaly vanishes.
-/

noncomputable section

namespace InfoGeometry.LLM.WallpaperMirrorAttentionBridge

open InfoGeometry.Topology.Wallpaper
open InfoGeometry.CondensedMatter.NonOrientableWeylSemimetal
open InfoGeometry.LLM.MirrorPhaseCuntzAttention

/--
The wallpaper glide relation and the Mirror Phase branch-anomaly annihilation
hold simultaneously in the finite bridge.
-/
theorem pg_glide_and_mirror_attention_kill_branch_anomaly
    (pg : WallpaperGroupPG) (p : Lattice2D) (v : TwoBranchVector) :
    pg.G (pg.T_y p) = pg.T_y.symm (pg.G p) ∧
      branchAnomaly (applyMirrorAttention v) = 0 := by
  exact ⟨pg_generates_klein_bottle_relation pg p,
    mirrorAttention_kills_branchAnomaly v⟩

/--
Full finite packet: the same `pg` orientation-reversing glide supports both
the mod-two Weyl charge invariance and the real Mirror Phase anomaly projection.
-/
theorem pg_glide_charge_and_attention_anomaly_packet
    (pg : WallpaperGroupPG) (p : Lattice2D)
    {ι : Type} [Fintype ι] (charge : ι → ℤ)
    (v : TwoBranchVector) :
    pg.G (pg.T_y p) = pg.T_y.symm (pg.G p) ∧
      totalChargeModTwo (fun i => -charge i) = totalChargeModTwo charge ∧
        branchAnomaly (applyMirrorAttention v) = 0 := by
  exact ⟨pg_generates_klein_bottle_relation pg p,
    totalChargeModTwo_orientation_reversal_invariant charge,
    mirrorAttention_kills_branchAnomaly v⟩

/-- Squaring the `pg` orientation-reversing glide restores commutation with `T_y`,
while Mirror Phase attention acts as a mass-preserving idempotent projector whose
fixed points are exactly the zero-anomaly balanced vectors. -/
theorem pg_glide_square_commutes_and_mirror_projector_laws
    (pg : WallpaperGroupPG) (p : Lattice2D) (v : TwoBranchVector) :
    pg.G (pg.G (pg.T_y p)) = pg.T_y (pg.G (pg.G p)) ∧
      applyMirrorAttention (applyMirrorAttention v) = applyMirrorAttention v ∧
      (∑ i : Fin 2, applyMirrorAttention v i) = (∑ i : Fin 2, v i) ∧
      (applyMirrorAttention v = v ↔ branchAnomaly v = 0) := by
  have hsq : pg.G (pg.G (pg.T_y p)) = pg.T_y (pg.G (pg.G p)) := by
    have h2 := congrArg pg.T_y (pg.h_commutation (pg.T_y.symm (pg.G p)))
    simp only [Equiv.apply_symm_apply] at h2
    rw [pg.h_commutation p]
    exact h2.symm
  exact ⟨hsq,
    applyMirrorAttention_idempotent v,
    applyMirrorAttention_preserves_total v,
    applyMirrorAttention_eq_self_iff_branchAnomaly_eq_zero v⟩

/-- Orthogonal splitting of any `TwoBranchVector` into a mirror-invariant average
part plus a signed branch-anomaly fluctuation. -/
theorem twoBranchVector_mirror_anomaly_decomposition (v : TwoBranchVector) :
    v 0 = applyMirrorAttention v 0 - (1 / 2 : ℝ) * branchAnomaly v ∧
      v 1 = applyMirrorAttention v 1 + (1 / 2 : ℝ) * branchAnomaly v := by
  rw [applyMirrorAttention_eq_average v 0, applyMirrorAttention_eq_average v 1]
  unfold branchAnomaly
  constructor <;> ring

end InfoGeometry.LLM.WallpaperMirrorAttentionBridge

end noncomputable section
