/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.ToLin
import InfoGeometry.Erlangen.GrassmannPluckerKleinCrossPillarBridges
import InfoGeometry.Projective.ExteriorKleinTwoPlaneEquiv
import InfoGeometry.SuperGrassmannian.TripotentFrameHomogeneousOrbit

/-!
# The rank-two forgetful map from tripotent frames to the Klein quadric

For a frame of idempotents in M₄(ℝ), the range of Pp is a point of the
set-level Grassmannian Gr(2,4) when it has dimension two. The existing
Plücker/Klein equivalence then sends that plane to the projective Klein locus.
Conjugation by GL₄(ℝ) transports the range by the defining linear action. The
existing GL₄ actions on real two-planes and the Klein locus make this map
equivariant.

This map forgets Pm and P0. It is not an equivalence from tripotent frames
or their full homogeneous orbit to the Klein locus. Conversely, a Klein point
determines a two-plane, but a projection onto that plane requires a chosen
complement. This owner does not identify the Plücker exterior carrier with a
Clifford algebra: the existing cliffordExteriorEquiv is a linear equivalence
on a specified vector-space carrier, and a further carrier map is needed to
connect it to this ℝ⁴ Plücker construction.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.SuperGrassmannian.TripotentFramePluckerKleinBridge

open InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare
open InfoGeometry.SuperGrassmannian.TripotentFrameHomogeneousOrbit
open InfoGeometry.Projective.ExteriorKleinTwoPlaneEquiv
open InfoGeometry.Erlangen.GrassmannPluckerKleinCrossPillarBridges

abbrev Vec4Coordinates := Fin 4 → ℝ
abbrev Mat4 := Matrix (Fin 4) (Fin 4) ℝ
abbrev GL4 := Matrix.GeneralLinearGroup (Fin 4) ℝ
abbrev RealTwoPlane := InfoGeometry.Projective.ExteriorKleinTwoPlaneQuotient.RealTwoPlane
abbrev KleinLocus := InfoGeometry.Projective.ExteriorKleinProjective.KleinLocus

/-- The image of the positive idempotent in the defining four-dimensional
representation. -/
def framePpRange (F : TripotentFrame Mat4) : Submodule ℝ Vec4Coordinates :=
  LinearMap.range (Matrix.toLin' F.Pp)

/-- A frame whose positive Peirce sector has dimension two determines a real
two-plane. The rank hypothesis is data, not inferred from idempotence. -/
def framePpPlane (F : TripotentFrame Mat4)
    (hPp : Module.finrank ℝ (framePpRange F) = 2) : RealTwoPlane :=
  ⟨(framePpRange F).map vec4EquivFin4.symm.toLinearMap, by
    rw [LinearEquiv.finrank_map_eq]
    exact hPp⟩

/-- The projective Klein point obtained by forgetting the other two Peirce
sectors and applying the existing set-level Gr(2,4)/Klein equivalence. -/
def framePpKleinPoint (F : TripotentFrame Mat4)
    (hPp : Module.finrank ℝ (framePpRange F) = 2) : KleinLocus :=
  realTwoPlaneEquivKleinLocus (framePpPlane F hPp)

/-- For any linear equivalence, the range of a conjugated endomorphism is the
transport of its original range. -/
theorem range_conjugateLinearMap {V : Type*} [AddCommGroup V] [Module ℝ V]
    (e : V ≃ₗ[ℝ] V) (T : V →ₗ[ℝ] V) :
    LinearMap.range (e.toLinearMap.comp (T.comp e.symm.toLinearMap)) =
      (LinearMap.range T).map e.toLinearMap := by
  apply Submodule.ext
  intro x
  constructor
  · rintro ⟨v, hv⟩
    apply Submodule.mem_map.mpr
    refine ⟨T (e.symm v), ⟨e.symm v, rfl⟩, ?_⟩
    exact hv
  · intro hx
    rcases Submodule.mem_map.mp hx with ⟨y, hy, hxy⟩
    rcases hy with ⟨v, rfl⟩
    refine ⟨e v, ?_⟩
    simpa using hxy

/-- The existing `Fin 4` action is the linear map associated to the matrix. -/
theorem gl4Fin4Equiv_toLin (g : GL4) :
    (gl4Fin4Equiv g).toLinearMap = Matrix.toLin' (g : Mat4) := by
  apply LinearMap.ext
  intro v
  funext i
  rfl

/-- The inverse of the existing `Fin 4` action is represented by the inverse
matrix. -/
theorem gl4Fin4Equiv_symm_toLin (g : GL4) :
    (gl4Fin4Equiv g).symm.toLinearMap = Matrix.toLin' ((g⁻¹ : GL4) : Mat4) := by
  apply LinearMap.ext
  intro v
  funext i
  rfl

/-- Matrix conjugation acts on endomorphisms by the corresponding linear
conjugation on ℝ⁴. -/
theorem toLin_matrix_conjugate (g : GL4) (P : Mat4) :
    Matrix.toLin' ((g : Mat4) * P * ((g⁻¹ : GL4) : Mat4)) =
      (gl4Fin4Equiv g).toLinearMap.comp
        ((Matrix.toLin' P).comp (gl4Fin4Equiv g).symm.toLinearMap) := by
  calc
    Matrix.toLin' ((g : Mat4) * P * ((g⁻¹ : GL4) : Mat4)) =
        ((Matrix.toLin' (g : Mat4)).comp (Matrix.toLin' P)).comp
          (Matrix.toLin' ((g⁻¹ : GL4) : Mat4)) := by
            simp only [Matrix.toLin'_mul]
    _ = (Matrix.toLin' (g : Mat4)).comp
          ((Matrix.toLin' P).comp (Matrix.toLin' ((g⁻¹ : GL4) : Mat4))) := by
            rw [LinearMap.comp_assoc]
    _ = (gl4Fin4Equiv g).toLinearMap.comp
          ((Matrix.toLin' P).comp (gl4Fin4Equiv g).symm.toLinearMap) := by
            rw [← gl4Fin4Equiv_toLin, ← gl4Fin4Equiv_symm_toLin]

/-- The Pp range of the conjugated frame is exactly the transported plane. -/
theorem framePpRange_conjugate (g : GL4) (F : TripotentFrame Mat4) :
    framePpRange (conjugateFrame g F) =
      (framePpRange F).map (gl4Fin4Equiv g).toLinearMap := by
  unfold framePpRange
  rw [conjugateFrame_Pp, toLin_matrix_conjugate]
  exact range_conjugateLinearMap (gl4Fin4Equiv g) (Matrix.toLin' F.Pp)

/-- Conjugation preserves the rank-two condition on the positive Peirce range. -/
theorem framePpRange_finrank_conjugate (g : GL4) (F : TripotentFrame Mat4)
    (hPp : Module.finrank ℝ (framePpRange F) = 2) :
    Module.finrank ℝ (framePpRange (conjugateFrame g F)) = 2 := by
  rw [framePpRange_conjugate]
  rw [(gl4Fin4Equiv g).finrank_map_eq]
  exact hPp

/- The rank-two range map respects the existing GL₄ action on the native
set-level Grassmannian. -/
theorem framePpPlane_conjugate (g : GL4) (F : TripotentFrame Mat4)
    (hPp : Module.finrank ℝ (framePpRange F) = 2) :
    framePpPlane (conjugateFrame g F)
        (framePpRange_finrank_conjugate g F hPp) =
      g • framePpPlane F hPp := by
  apply Subtype.ext
  change (framePpRange (conjugateFrame g F)).map vec4EquivFin4.symm.toLinearMap =
    ((framePpRange F).map vec4EquivFin4.symm.toLinearMap).map
      (gl4Vec4Equiv g).toLinearMap
  rw [framePpRange_conjugate, ← Submodule.map_comp, ← Submodule.map_comp]
  congr 1

/-- The rank-two frame-to-Klein map intertwines inner conjugation with the
induced transport on the Klein locus. -/
theorem framePpKleinPoint_conjugate (g : GL4) (F : TripotentFrame Mat4)
    (hPp : Module.finrank ℝ (framePpRange F) = 2) :
    framePpKleinPoint (conjugateFrame g F) (framePpRange_finrank_conjugate g F hPp) =
      g • framePpKleinPoint F hPp := by
  change realTwoPlaneEquivKleinLocus
      (framePpPlane (conjugateFrame g F)
        (framePpRange_finrank_conjugate g F hPp)) =
    g • realTwoPlaneEquivKleinLocus (framePpPlane F hPp)
  rw [framePpPlane_conjugate]
  exact realTwoPlaneEquivKleinLocus_gl4_equivariant g (framePpPlane F hPp)

section FrameOrbitProjection

attribute [local instance] conjugationAction

/-- Every point in the conjugacy orbit retains the rank-two positive sector. -/
theorem framePpRange_finrank_of_orbit (F : TripotentFrame Mat4)
    (hPp : Module.finrank ℝ (framePpRange F) = 2)
    (x : MulAction.orbit GL4 F) :
    Module.finrank ℝ (framePpRange x.1) = 2 := by
  obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp x.2
  rw [← hg]
  change Module.finrank ℝ (framePpRange (conjugateFrame g F)) = 2
  exact framePpRange_finrank_conjugate g F hPp

/-- The positive-sector Plücker map on the homogeneous frame orbit.
It retains the orbit point's positive range and forgets the chosen complementary
Peirce sectors. -/
noncomputable def frameOrbitPpKleinPoint (F : TripotentFrame Mat4)
    (hPp : Module.finrank ℝ (framePpRange F) = 2) :
    MulAction.orbit GL4 F → KleinLocus := fun x =>
      framePpKleinPoint x.1 (framePpRange_finrank_of_orbit F hPp x)

/-- The orbit projection is equivariant under the induced action on its orbit
and on the projective Klein locus. -/
theorem frameOrbitPpKleinPoint_smul (F : TripotentFrame Mat4)
    (hPp : Module.finrank ℝ (framePpRange F) = 2)
    (g : GL4) (x : MulAction.orbit GL4 F) :
    frameOrbitPpKleinPoint F hPp
        ⟨conjugateFrame g x.1, MulAction.mem_orbit_of_mem_orbit g x.2⟩ =
      g • frameOrbitPpKleinPoint F hPp x := by
  have hx := framePpRange_finrank_of_orbit F hPp x
  change framePpKleinPoint (conjugateFrame g x.1)
      (framePpRange_finrank_conjugate g x.1 hx) =
    g • framePpKleinPoint x.1 hx
  exact framePpKleinPoint_conjugate g x.1 hx

/-- The stabilizer of the complete frame is contained in the stabilizer of
its positive two-plane. This is the isotropy inclusion underlying the
orbit-to-plane map. -/
theorem frameStabilizer_le_framePpPlaneStabilizer (F : TripotentFrame Mat4)
    (hPp : Module.finrank ℝ (framePpRange F) = 2) :
    MulAction.stabilizer GL4 F ≤
      MulAction.stabilizer GL4 (framePpPlane F hPp) := by
  intro g hg
  change g • framePpPlane F hPp = framePpPlane F hPp
  have hF : conjugateFrame g F = F := by
    change conjugateFrame g F = F at hg
    exact hg
  have hrank := framePpRange_finrank_conjugate g F hPp
  have hplane : framePpPlane (conjugateFrame g F) hrank = framePpPlane F hPp := by
    apply Subtype.ext
    exact congrArg (fun T : TripotentFrame Mat4 =>
      (framePpRange T).map vec4EquivFin4.symm.toLinearMap) hF
  calc
    g • framePpPlane F hPp = framePpPlane (conjugateFrame g F) hrank :=
      (framePpPlane_conjugate g F hPp).symm
    _ = framePpPlane F hPp := hplane

/-- The frame stabilizer also fixes its Plücker/Klein point. -/
theorem frameStabilizer_le_framePpKleinStabilizer (F : TripotentFrame Mat4)
    (hPp : Module.finrank ℝ (framePpRange F) = 2) :
    MulAction.stabilizer GL4 F ≤
      MulAction.stabilizer GL4 (framePpKleinPoint F hPp) := by
  intro g hg
  change g • framePpKleinPoint F hPp = framePpKleinPoint F hPp
  have hF : conjugateFrame g F = F := by
    change conjugateFrame g F = F at hg
    exact hg
  have hrank := framePpRange_finrank_conjugate g F hPp
  have hklein : framePpKleinPoint (conjugateFrame g F) hrank = framePpKleinPoint F hPp := by
    change realTwoPlaneEquivKleinLocus
        (framePpPlane (conjugateFrame g F) hrank) =
      realTwoPlaneEquivKleinLocus (framePpPlane F hPp)
    apply congrArg realTwoPlaneEquivKleinLocus
    apply Subtype.ext
    exact congrArg (fun T : TripotentFrame Mat4 =>
      (framePpRange T).map vec4EquivFin4.symm.toLinearMap) hF
  calc
    g • framePpKleinPoint F hPp = framePpKleinPoint (conjugateFrame g F) hrank :=
      (framePpKleinPoint_conjugate g F hPp).symm
    _ = framePpKleinPoint F hPp := hklein

/-- The induced map from the homogeneous frame orbit to the projective Klein
locus, obtained by composing the existing orbit/quotient equivalence with the
positive-sector projection. -/
noncomputable def frameHomogeneousPpKleinMap (F : TripotentFrame Mat4)
    (hPp : Module.finrank ℝ (framePpRange F) = 2) :=
  frameOrbitPpKleinPoint F hPp ∘ homogeneousQuotientEquivOrbit F

end FrameOrbitProjection

/-- The forward map depends on Pp and its range; the remaining frame data
is intentionally forgotten. -/
theorem framePpKleinPoint_eq_of_Pp_eq
    (F G : TripotentFrame Mat4)
    (hPp : F.Pp = G.Pp)
    (hF : Module.finrank ℝ (framePpRange F) = 2)
    (hG : Module.finrank ℝ (framePpRange G) = 2) :
    framePpKleinPoint F hF = framePpKleinPoint G hG := by
  apply congrArg realTwoPlaneEquivKleinLocus
  apply Subtype.ext
  change (LinearMap.range (Matrix.toLin' F.Pp)).map
      vec4EquivFin4.symm.toLinearMap =
    (LinearMap.range (Matrix.toLin' G.Pp)).map vec4EquivFin4.symm.toLinearMap
  rw [hPp]

end InfoGeometry.SuperGrassmannian.TripotentFramePluckerKleinBridge

end
