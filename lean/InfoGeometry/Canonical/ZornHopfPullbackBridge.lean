/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.ZornCompactCartanHopf

/-!
# The north-pole Hopf tangent map and the contact curvature

Reconstructed on 2026-12-15. The area cochain is half the oriented area
pairing on the horizontal coordinate plane. Its pullback along `x ↦ [x,e₂]`
is exactly the existing scalar CE differential of the connection coframe.
The quaternion owner constructed next identifies this map as the linear
term of the actual quadratic Hopf map.
-/

noncomputable section

namespace InfoGeometry.Canonical.ZornCompact

open InfoGeometry.Algebra
open InfoGeometry.Lie.CompactZorn
open LieModule.Cohomology

/-- Pull back a native alternating two-cochain along an actual linear map. -/
def pullbackTwo (F : Compact →ₗ[ℝ] Compact) (q : TwoCochain) : TwoCochain :=
  ⟨{ toFun x := (q (F x)).comp F
     map_add' x y := by
       ext z
       simp
     map_smul' r x := by
       ext y
       simp [smul_eq_mul] },
   by
     intro x
     exact twoCochain_alt q (F x)⟩

@[simp] theorem pullbackTwo_apply (F : Compact →ₗ[ℝ] Compact) (q : TwoCochain)
    (x y : Compact) : pullbackTwo F q x y = q (F x) (F y) := rfl

/-- The oriented half-area pairing at the north pole. Its ambient extension
annihilates the vertical coordinate direction. -/
def northAreaForm : TwoCochain :=
  ⟨{ toFun x :=
       { toFun y := (x 0 * y 1 - x 1 * y 0) / 2
         map_add' y z := by simp; ring
         map_smul' r y := by simp [smul_eq_mul]; ring }
     map_add' x y := by ext z; simp; ring
     map_smul' r x := by ext y; simp [smul_eq_mul]; ring },
   by
     intro x
     change (x 0 * x 1 - x 1 * x 0) / 2 = 0
     ring⟩

@[simp] theorem northAreaForm_apply (x y : Compact) :
    northAreaForm x y = (x 0 * y 1 - x 1 * y 0) / 2 := rfl

/-- The infinitesimal orbit map of the third imaginary quaternion axis. -/
def hopfTangent : Module.End ℝ Compact :=
  -(LieAlgebra.ad ℝ Compact (basis 2))

@[simp] theorem hopfTangent_apply (x : Compact) :
    hopfTangent x = ⁅x, basis 2⁆ := by
  change -⁅basis 2, x⁆ = ⁅x, basis 2⁆
  exact lie_skew x (basis 2)

theorem hopfTangent_coordinates (x : Compact) :
    hopfTangent x = coordinates.symm ![-2 * x 1, 2 * x 0, 0] := by
  rw [hopfTangent_apply]
  funext i
  fin_cases i <;> simp [bracket_apply, ZornVec3.cross]

/-- The pointwise identity includes the factor two in the native bracket. -/
theorem northAreaForm_hopfTangent (x y : Compact) :
    northAreaForm (hopfTangent x) (hopfTangent y) =
      differential1 (coframe 2) x y := by
  simp only [hopfTangent_coordinates, coordinates_symm_apply,
    differential1_coframe_two]
  change ((-2 * x 1) * (2 * y 0) - (2 * x 0) * (-2 * y 1)) / 2 =
    2 * (x 0 * y 1 - x 1 * y 0)
  ring

/-- Equality of native two-cochains, not just a scalar label for curvature. -/
theorem northAreaForm_pullback :
    pullbackTwo hopfTangent northAreaForm = differential1 (coframe 2) := by
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  exact northAreaForm_hopfTangent x y

theorem hopfTangent_kernel (x : Compact) :
    hopfTangent x = 0 ↔ x = x 2 • basis 2 := by
  constructor
  · intro h
    rw [hopfTangent_coordinates] at h
    have h0 : 2 * x 0 = 0 := congrArg (fun v : Compact => v 1) h
    have h1 : -2 * x 1 = 0 := congrArg (fun v : Compact => v 0) h
    have hx0 : x 0 = 0 := by linarith
    have hx1 : x 1 = 0 := by linarith
    funext i
    fin_cases i <;> simp [hx0, hx1]
  · intro h
    rw [h, map_smul]
    simp [hopfTangent, LieAlgebra.ad_apply]

/-- The map reaches exactly the horizontal plane. The inverse witness is
constructed from the two horizontal coordinates. -/
theorem hopfTangent_range :
    LinearMap.range hopfTangent = LinearMap.ker (coframe 2) := by
  ext v
  constructor
  · rintro ⟨x, rfl⟩
    change coframe 2 (hopfTangent x) = 0
    rw [hopfTangent_coordinates]
    rfl
  · intro h
    have hv : v 2 = 0 := h
    refine ⟨coordinates.symm ![v 1 / 2, -v 0 / 2, 0], ?_⟩
    rw [hopfTangent_coordinates]
    funext i
    fin_cases i <;> simp [hv] <;> ring

/-- The normalized three-form factors through the actual pulled-back area. -/
theorem normalizedCartan_hopf_pullback :
    normalizedCartan = (1 / 2 : ℝ) •
      wedge12 (coframe 2) (pullbackTwo hopfTangent northAreaForm) := by
  rw [northAreaForm_pullback]
  exact normalizedCartan_eq_half_contact

end InfoGeometry.Canonical.ZornCompact
