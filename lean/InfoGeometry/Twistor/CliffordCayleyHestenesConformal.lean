/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.LinearAlgebra.CliffordAlgebra.Basic
import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.CliffordAlgebra.Equivs
import Mathlib.LinearAlgebra.CliffordAlgebra.SpinGroup
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Instances.Matrix
import InfoGeometry.Clifford.Clifford55
import InfoGeometry.Clifford.CoordinateLessCliffordInvariance
import InfoGeometry.Clifford.LipschitzVectorAction
import InfoGeometry.Clifford.LipschitzWittRieszPrimary
import InfoGeometry.Canonical.SouriauLipschitzKosmannBKM
import InfoGeometry.Canonical.SouriauKosmannLipschitzBridge
import InfoGeometry.Algebra.BrauerWallPeriodicity
import InfoGeometry.Twistor.NullProjective
import InfoGeometry.Twistor.Cl55MinkowskiCelestialSlice
import InfoGeometry.Twistor.CayleyPenroseUnitaryHopf
import InfoGeometry.Twistor.CayleyPenroseCompactification
import InfoGeometry.Twistor.SplitSignatureConformalChart

/-!
# Cayley–Hestenes Rotor, `dim ≥ 4` vs `dim ≥ 6` Spin vs `SO₀` Obstruction, Conformal Compactification, and Bruhat Horizon

This module formalizes four coupled pillars of conformal and spinorial geometry using native
Mathlib `CliffordAlgebra Q`, `QuadraticForm`, `Projectivization`, and `Matrix` types:

1. **Cayley–Hestenes Rotor `R(B) = (1 - B) * (1 + B)⁻¹` in `CliffordAlgebra Q`**:
   For any bivector `B ∈ BivectorSubmodule Q` with `IsUnit (1 + B)`, proves `reverse B = -B`,
   `reverse (cayleyRotor B) = cayleyRotor (-B) = (cayleyRotor B)⁻¹`, unit Clifford norm
   `cayleyRotor B * reverse (cayleyRotor B) = 1`, even parity `cayleyRotor B ∈ CliffordAlgebra.even Q`,
   self-reversibility `reverse (R(B) * ι v * R(-B)) = R(B) * ι v * R(-B)` (killing grades ≡ 2,3 mod 4),
   and the exact characterization `cayleyRotor B ∈ spinGroup Q ↔ cayleyRotorUnit ∈ lipschitzGroup Q`.
2. **Lipschitz Compatibility & Simple Bivector Matrix Cayley Intertwining**:
   When `cayleyRotorUnit ∈ lipschitzGroup Q`, conjugation preserves `Q` via `lipschitzGroupToIsometryHom`.
   For simple orthogonal bivectors `B = t • (ι a * ι b)` (`B² = c • 1`), proves `cayleyRotor B ∈ spinGroup Q`,
   `1 - B` matches the matrix Cayley transform `(I - A)(I + A)⁻¹` on `A = t • bivectorAction Q a b`
   (where `A³ = c A`), and `cayleyRotor B` matches both `((I - A)(I + A)⁻¹)²` and `(I - Ã)(I + Ã)⁻¹` for
   `Ã = (2 / (1 + c)) • A`.
3. **Exact `dim ≥ 4` vs `dim ≥ 6` (`Cl(5,5)`) Obstruction (`Spin₀` vs `SO₀`)**:
   - In `ClPQ 4 0` (`dim = 4`), `B₄ = ι e₀ * ι e₁ + ι e₂ * ι e₃` has `IsUnit (1 + B₄)` while
     `(1 + B₄)` acquires a grade-3 vector conjugation defect (`∉ lipschitzGroup`), and `cayleyRotor B₄`
     acquires the nonzero grade-4 component `(4/5) e₀ e₁ e₂ e₃`, YET in `dim = 4` `cayleyRotor B₄`
     factors as `(1/5) • (1 - 2 ι e₀ * ι e₁) * (1 - 2 ι e₂ * ι e₃) ∈ spinGroup` with
     `R(B₄) * ι e₀ * R(-B₄) = (-3/5) ι e₀ + (4/5) ι e₁ ∈ Set.range ι`.
   - In `ClPQ 6 0` (`dim = 6`) and `Cl55` (`dim = 10`), the 3-plane bivector
     `B = ι e₀ * ι e₁ + ι e₂ * ι e₃ + ι e₄ * ι e₅` (and `ι55 (e_pos 0) * ι55 (e_pos 1) +
     ι55 (e_pos 2) * ι55 (e_pos 3) + ι55 (f_neg 0) * ι55 (f_neg 1)`) has `IsUnit (1 + B)`,
     `cayleyRotor B ∈ CliffordAlgebra.even`, and `cayleyRotor B * reverse (cayleyRotor B) = 1`,
     **yet** `cayleyRotor B * ι e₀ * cayleyRotor (-B) ∉ Set.range ι` (nonzero grade-5 component),
     so `cayleyRotor B ∉ lipschitzGroup` and `cayleyRotor B ∉ spinGroup`, while the matrix Cayley
     transform `(I - A)(I + A)⁻¹` IS well-defined and path-connected to `1` in `SO(Q)` (`SO₀(Q)`).
4. **Conformal Compactification `ℝ^{p,q} ↪ Q^{p,q} ⊂ ℙ(ℝ^{p+1,q+1})` & Bruhat Horizon**:
   Constructs `extQuad p q` (`Q_{p,q}(x) + u * w`) isometric to `realQuad (p + 1) (q + 1)`, proves
   `κ(x) = (x, 1, -Q_{p,q}(x))` embeds `ℝ^{p,q}` injectively into `TwistorSpace (extQuad p q)` with
   complement the infinity divisor `{u = 0}`, bridges to `Cl55MinkowskiCelestialSlice`,
   `SplitSignatureConformalChart`, `CayleyPenroseUnitaryHopf`, and `CayleyPenroseCompactification`,
   and characterizes the Bruhat/Cayley horizon `{det(I + U) = 0}` (`-1` eigenspace) vs the open
   Cayley big cell `det(I + A) ≠ 0 ↔ det(I + U) ≠ 0`.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Twistor.CliffordCayleyHestenesConformal

open scoped BigOperators Matrix LinearAlgebra.Projectivization
open Matrix
open InfoGeometry.Clifford.Clifford55
open InfoGeometry.Clifford.CoordinateLessCliffordInvariance
open InfoGeometry.Clifford.GradedGraceContraction
open InfoGeometry.Clifford.LipschitzWittRieszPrimary
open InfoGeometry.Canonical.SouriauLipschitzKosmannBKM
open InfoGeometry.Canonical.SouriauKosmannLipschitzBridge
open InfoGeometry.Algebra.BrauerWallPeriodicity
open InfoGeometry.Twistor

private local instance : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)

private lemma polar_eq_zero_of_isOrtho
    {M : Type*} [AddCommGroup M] [Module ℝ M] (Q : QuadraticForm ℝ M)
    {a b : M} (h : Q.IsOrtho a b) : QuadraticMap.polar Q a b = 0 := by
  rw [QuadraticMap.polar, QuadraticMap.isOrtho_def.mp h]
  ring

/-! ## Section 1: Cayley–Hestenes Rotor in `CliffordAlgebra Q` -/

section CayleyHestenesRotor

variable {M : Type*} [AddCommGroup M] [Module ℝ M] (Q : QuadraticForm ℝ M)

/-- The Cayley–Hestenes transform `R(B) = (1 - B) * (1 + B)⁻¹` in `CliffordAlgebra Q`. -/
def cayleyRotor (B : CliffordAlgebra Q) : CliffordAlgebra Q :=
  (1 - B) * Ring.inverse (1 + B)

/-- Every bivector generator `bivectorBasisElem Q a b` has odd-parity involution `+1`,
hence lies in `CliffordAlgebra.even Q`. -/
lemma bivectorBasisElem_involute (a b : M) :
    CliffordAlgebra.involute (bivectorBasisElem Q a b) = bivectorBasisElem Q a b := by
  simp [bivectorBasisElem, map_smul, map_sub, map_mul, CliffordAlgebra.involute_ι]

lemma bivectorBasisElem_mem_even (a b : M) :
    bivectorBasisElem Q a b ∈ CliffordAlgebra.even Q := by
  change bivectorBasisElem Q a b ∈ CliffordAlgebra.evenOdd Q 0
  rw [← involute_eq_self_iff_mem_even]
  exact bivectorBasisElem_involute Q a b

theorem involute_eq_self_of_mem_bivectorSubmodule {B : CliffordAlgebra Q}
    (hB : B ∈ BivectorSubmodule Q) :
    CliffordAlgebra.involute B = B := by
  induction hB using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨a, b, rfl⟩
    exact bivectorBasisElem_involute Q a b
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | smul r x _ hx => rw [map_smul, hx]

theorem bivectorSubmodule_mem_even {B : CliffordAlgebra Q}
    (hB : B ∈ BivectorSubmodule Q) :
    B ∈ CliffordAlgebra.even Q := by
  change B ∈ CliffordAlgebra.evenOdd Q 0
  rw [← involute_eq_self_iff_mem_even]
  exact involute_eq_self_of_mem_bivectorSubmodule Q hB

lemma reverse_bivectorBasisElem (a b : M) :
    CliffordAlgebra.reverse (bivectorBasisElem Q a b) = -bivectorBasisElem Q a b := by
  simp only [bivectorBasisElem, map_smul, map_sub, CliffordAlgebra.reverse.map_mul,
    CliffordAlgebra.reverse_ι]
  rw [← smul_neg, neg_sub]

/-- Every grade-2 bivector `B ∈ BivectorSubmodule Q` reverses sign under `CliffordAlgebra.reverse`. -/
theorem reverse_eq_neg_of_mem_bivectorSubmodule {B : CliffordAlgebra Q}
    (hB : B ∈ BivectorSubmodule Q) :
    CliffordAlgebra.reverse B = -B := by
  induction hB using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨a, b, rfl⟩
    exact reverse_bivectorBasisElem Q a b
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add, hx, hy, neg_add]
  | smul r x _ hx =>
    rw [map_smul, hx, smul_neg]

lemma one_add_comm_one_sub (B : CliffordAlgebra Q) :
    (1 + B) * (1 - B) = (1 - B) * (1 + B) := by
  noncomm_ring

lemma one_sub_comm_inverse_one_add {B : CliffordAlgebra Q} (hunit : IsUnit (1 + B)) :
    (1 - B) * Ring.inverse (1 + B) = Ring.inverse (1 + B) * (1 - B) := by
  have h1 : Ring.inverse (1 + B) * (1 + B) = 1 := Ring.inverse_mul_cancel _ hunit
  have h2 : (1 + B) * Ring.inverse (1 + B) = 1 := Ring.mul_inverse_cancel _ hunit
  calc
    (1 - B) * Ring.inverse (1 + B)
        = (Ring.inverse (1 + B) * (1 + B)) * ((1 - B) * Ring.inverse (1 + B)) := by
            rw [h1, one_mul]
    _ = Ring.inverse (1 + B) * ((1 + B) * (1 - B)) * Ring.inverse (1 + B) := by
            noncomm_ring
    _ = Ring.inverse (1 + B) * ((1 - B) * (1 + B)) * Ring.inverse (1 + B) := by
            rw [one_add_comm_one_sub]
    _ = Ring.inverse (1 + B) * (1 - B) * ((1 + B) * Ring.inverse (1 + B)) := by
            noncomm_ring
    _ = Ring.inverse (1 + B) * (1 - B) := by
            rw [h2, mul_one]

/-- Alternative left-inverse form `R(B) = (1 + B)⁻¹ * (1 - B)`. -/
theorem cayleyRotor_eq_inverse_mul_sub {B : CliffordAlgebra Q} (hunit : IsUnit (1 + B)) :
    cayleyRotor Q B = Ring.inverse (1 + B) * (1 - B) :=
  one_sub_comm_inverse_one_add Q hunit

/-- If `1 + B` is a unit for a bivector `B`, then `1 - B = reverse (1 + B)` is also a unit
with inverse `reverse (Ring.inverse (1 + B))`. -/
theorem isUnit_one_sub_of_isUnit_one_add {B : CliffordAlgebra Q}
    (hB : B ∈ BivectorSubmodule Q) (hunit : IsUnit (1 + B)) :
    IsUnit (1 - B) := by
  have hrev_add : CliffordAlgebra.reverse (1 + B) = 1 - B := by
    rw [map_add, CliffordAlgebra.reverse.map_one, reverse_eq_neg_of_mem_bivectorSubmodule Q hB,
      sub_eq_add_neg]
  have hl : CliffordAlgebra.reverse (Ring.inverse (1 + B)) * (1 - B) = 1 := by
    rw [← hrev_add, ← CliffordAlgebra.reverse.map_mul, Ring.mul_inverse_cancel _ hunit,
      CliffordAlgebra.reverse.map_one]
  have hr : (1 - B) * CliffordAlgebra.reverse (Ring.inverse (1 + B)) = 1 := by
    rw [← hrev_add, ← CliffordAlgebra.reverse.map_mul, Ring.inverse_mul_cancel _ hunit,
      CliffordAlgebra.reverse.map_one]
  exact ⟨⟨1 - B, CliffordAlgebra.reverse (Ring.inverse (1 + B)), hr, hl⟩, rfl⟩

lemma reverse_inverse_one_add {B : CliffordAlgebra Q}
    (hB : B ∈ BivectorSubmodule Q) (hunit : IsUnit (1 + B)) :
    CliffordAlgebra.reverse (Ring.inverse (1 + B)) = Ring.inverse (1 - B) := by
  have hsub : IsUnit (1 - B) := isUnit_one_sub_of_isUnit_one_add Q hB hunit
  have hrev_add : CliffordAlgebra.reverse (1 + B) = 1 - B := by
    rw [map_add, CliffordAlgebra.reverse.map_one, reverse_eq_neg_of_mem_bivectorSubmodule Q hB,
      sub_eq_add_neg]
  have hr : (1 - B) * CliffordAlgebra.reverse (Ring.inverse (1 + B)) = 1 := by
    rw [← hrev_add, ← CliffordAlgebra.reverse.map_mul, Ring.inverse_mul_cancel _ hunit,
      CliffordAlgebra.reverse.map_one]
  calc
    CliffordAlgebra.reverse (Ring.inverse (1 + B))
        = (Ring.inverse (1 - B) * (1 - B)) * CliffordAlgebra.reverse (Ring.inverse (1 + B)) := by
            rw [Ring.inverse_mul_cancel _ hsub, one_mul]
    _ = Ring.inverse (1 - B) * ((1 - B) * CliffordAlgebra.reverse (Ring.inverse (1 + B))) := by
            noncomm_ring
    _ = Ring.inverse (1 - B) := by rw [hr, mul_one]

/-- `reverse (cayleyRotor B) = cayleyRotor (-B)`. -/
theorem reverse_cayleyRotor {B : CliffordAlgebra Q}
    (hB : B ∈ BivectorSubmodule Q) (hunit : IsUnit (1 + B)) :
    CliffordAlgebra.reverse (cayleyRotor Q B) = cayleyRotor Q (-B) := by
  have hsub : IsUnit (1 - B) := isUnit_one_sub_of_isUnit_one_add Q hB hunit
  have hsub' : IsUnit (1 + (-B)) := by simpa [sub_eq_add_neg] using hsub
  rw [cayleyRotor, CliffordAlgebra.reverse.map_mul, reverse_inverse_one_add Q hB hunit]
  have hrev_sub : CliffordAlgebra.reverse (1 - B) = 1 + B := by
    rw [map_sub, CliffordAlgebra.reverse.map_one, reverse_eq_neg_of_mem_bivectorSubmodule Q hB,
      sub_neg_eq_add]
  rw [hrev_sub]
  have hleft := cayleyRotor_eq_inverse_mul_sub Q hsub'
  simpa [sub_eq_add_neg] using hleft.symm

/-- Unit Clifford norm: `R(B) * reverse (R(B)) = 1`. -/
theorem cayleyRotor_mul_reverse {B : CliffordAlgebra Q}
    (hB : B ∈ BivectorSubmodule Q) (hunit : IsUnit (1 + B)) :
    cayleyRotor Q B * CliffordAlgebra.reverse (cayleyRotor Q B) = 1 := by
  have hsub : IsUnit (1 - B) := isUnit_one_sub_of_isUnit_one_add Q hB hunit
  rw [reverse_cayleyRotor Q hB hunit, cayleyRotor, cayleyRotor]
  simp only [sub_neg_eq_add, ← sub_eq_add_neg]
  calc
    (1 - B) * Ring.inverse (1 + B) * ((1 + B) * Ring.inverse (1 - B))
        = (1 - B) * (Ring.inverse (1 + B) * (1 + B)) * Ring.inverse (1 - B) := by
            noncomm_ring
    _ = (1 - B) * Ring.inverse (1 - B) := by
            rw [Ring.inverse_mul_cancel _ hunit, mul_one]
    _ = 1 := Ring.mul_inverse_cancel _ hsub

/-- Unit Clifford norm on the left: `reverse (R(B)) * R(B) = 1`. -/
theorem reverse_mul_cayleyRotor {B : CliffordAlgebra Q}
    (hB : B ∈ BivectorSubmodule Q) (hunit : IsUnit (1 + B)) :
    CliffordAlgebra.reverse (cayleyRotor Q B) * cayleyRotor Q B = 1 := by
  have hsub : IsUnit (1 - B) := isUnit_one_sub_of_isUnit_one_add Q hB hunit
  rw [reverse_cayleyRotor Q hB hunit, cayleyRotor, cayleyRotor]
  simp only [sub_neg_eq_add, ← sub_eq_add_neg]
  have hneg_comm : (1 + B) * Ring.inverse (1 - B) = Ring.inverse (1 - B) * (1 + B) := by
    have h := one_sub_comm_inverse_one_add Q (B := -B) (by simpa [sub_eq_add_neg] using hsub)
    simpa [sub_eq_add_neg, neg_neg] using h
  rw [hneg_comm]
  calc
    Ring.inverse (1 - B) * (1 + B) * ((1 - B) * Ring.inverse (1 + B))
        = Ring.inverse (1 - B) * ((1 + B) * (1 - B)) * Ring.inverse (1 + B) := by
            noncomm_ring
    _ = Ring.inverse (1 - B) * ((1 - B) * (1 + B)) * Ring.inverse (1 + B) := by
            rw [one_add_comm_one_sub]
    _ = (Ring.inverse (1 - B) * (1 - B)) * ((1 + B) * Ring.inverse (1 + B)) := by
            noncomm_ring
    _ = 1 := by
            rw [Ring.inverse_mul_cancel _ hsub, Ring.mul_inverse_cancel _ hunit, one_mul]

/-- The Cayley–Hestenes rotor sandwich `R(B) * ι v * R(-B)` is always fixed by `reverse`,
which automatically kills all grade-3 (and grade ≡ 2,3 mod 4) components so any Lipschitz
obstruction of `R(B)` first appears via grade 5 at `dim ≥ 6`. -/
theorem reverse_cayleyRotor_conj_ι {B : CliffordAlgebra Q}
    (hB : B ∈ BivectorSubmodule Q) (hunit : IsUnit (1 + B)) (v : M) :
    CliffordAlgebra.reverse (cayleyRotor Q B * CliffordAlgebra.ι Q v * cayleyRotor Q (-B)) =
      cayleyRotor Q B * CliffordAlgebra.ι Q v * cayleyRotor Q (-B) := by
  rw [CliffordAlgebra.reverse.map_mul, CliffordAlgebra.reverse.map_mul, CliffordAlgebra.reverse_ι,
    reverse_cayleyRotor Q hB hunit]
  have hrev_neg : CliffordAlgebra.reverse (cayleyRotor Q (-B)) = cayleyRotor Q B := by
    rw [← reverse_cayleyRotor Q hB hunit, CliffordAlgebra.reverse_reverse]
  rw [hrev_neg, mul_assoc]

/-- The Cayley–Hestenes rotor lies in the even subalgebra `CliffordAlgebra.even Q`. -/
theorem cayleyRotor_mem_even {B : CliffordAlgebra Q}
    (hB : B ∈ BivectorSubmodule Q) (hunit : IsUnit (1 + B)) :
    cayleyRotor Q B ∈ CliffordAlgebra.even Q := by
  change cayleyRotor Q B ∈ CliffordAlgebra.evenOdd Q 0
  rw [← involute_eq_self_iff_mem_even]
  have hinvB : CliffordAlgebra.involute B = B := involute_eq_self_of_mem_bivectorSubmodule Q hB
  have hinv_add : CliffordAlgebra.involute (1 + B) = 1 + B := by
    rw [map_add, map_one, hinvB]
  have hinv_sub : CliffordAlgebra.involute (1 - B) = 1 - B := by
    rw [map_sub, map_one, hinvB]
  have hinv_inv : CliffordAlgebra.involute (Ring.inverse (1 + B)) = Ring.inverse (1 + B) := by
    calc
      CliffordAlgebra.involute (Ring.inverse (1 + B))
          = (Ring.inverse (1 + B) * (1 + B)) *
              CliffordAlgebra.involute (Ring.inverse (1 + B)) := by
              rw [Ring.inverse_mul_cancel _ hunit, one_mul]
      _ = Ring.inverse (1 + B) *
            (CliffordAlgebra.involute (1 + B) *
              CliffordAlgebra.involute (Ring.inverse (1 + B))) := by
              rw [hinv_add]; noncomm_ring
      _ = Ring.inverse (1 + B) *
            CliffordAlgebra.involute ((1 + B) * Ring.inverse (1 + B)) := by
              rw [← map_mul]
      _ = Ring.inverse (1 + B) := by
              rw [Ring.mul_inverse_cancel _ hunit, map_one, mul_one]
  rw [cayleyRotor, map_mul, hinv_sub, hinv_inv]

/-- Unit wrapper for `cayleyRotor Q B` with inverse `cayleyRotor Q (-B) = reverse (cayleyRotor Q B)`. -/
def cayleyRotorUnit {B : CliffordAlgebra Q}
    (hB : B ∈ BivectorSubmodule Q) (hunit : IsUnit (1 + B)) :
    (CliffordAlgebra Q)ˣ where
  val := cayleyRotor Q B
  inv := CliffordAlgebra.reverse (cayleyRotor Q B)
  val_inv := cayleyRotor_mul_reverse Q hB hunit
  inv_val := reverse_mul_cayleyRotor Q hB hunit

@[simp] theorem cayleyRotorUnit_val {B : CliffordAlgebra Q}
    (hB : B ∈ BivectorSubmodule Q) (hunit : IsUnit (1 + B)) :
    (cayleyRotorUnit Q hB hunit : CliffordAlgebra Q) = cayleyRotor Q B := rfl

@[simp] theorem cayleyRotorUnit_inv_val {B : CliffordAlgebra Q}
    (hB : B ∈ BivectorSubmodule Q) (hunit : IsUnit (1 + B)) :
    (↑((cayleyRotorUnit Q hB hunit)⁻¹) : CliffordAlgebra Q) = cayleyRotor Q (-B) :=
  reverse_cayleyRotor Q hB hunit

/-- Because `cayleyRotor B` is already even and Clifford-unit-norm (`R * reverse R = 1`),
it lies in `spinGroup Q` if and only if `cayleyRotorUnit` lies in `lipschitzGroup Q`. -/
theorem cayleyRotorUnit_mem_spinGroup_iff_mem_lipschitzGroup {B : CliffordAlgebra Q}
    (hB : B ∈ BivectorSubmodule Q) (hunit : IsUnit (1 + B)) :
    cayleyRotor Q B ∈ spinGroup Q ↔ cayleyRotorUnit Q hB hunit ∈ lipschitzGroup Q := by
  have heven : cayleyRotor Q B ∈ CliffordAlgebra.even Q := cayleyRotor_mem_even Q hB hunit
  have hinvol : CliffordAlgebra.involute (cayleyRotor Q B) = cayleyRotor Q B :=
    (involute_eq_self_iff_mem_even Q _).mpr heven
  have hstar : star (cayleyRotor Q B) = CliffordAlgebra.reverse (cayleyRotor Q B) := by
    rw [CliffordAlgebra.star_def, hinvol]
  have hunitary : cayleyRotor Q B ∈ unitary (CliffordAlgebra Q) := by
    rw [Unitary.mem_iff, hstar]
    exact ⟨reverse_mul_cayleyRotor Q hB hunit, cayleyRotor_mul_reverse Q hB hunit⟩
  constructor
  · intro hspin
    have hpin : cayleyRotor Q B ∈ pinGroup Q := spinGroup.mem_pin hspin
    have hlip_pin : pinGroup.toUnits ⟨cayleyRotor Q B, hpin⟩ ∈ lipschitzGroup Q :=
      pinGroup.units_mem_lipschitzGroup hpin
    have hu : pinGroup.toUnits ⟨cayleyRotor Q B, hpin⟩ = cayleyRotorUnit Q hB hunit :=
      Units.ext rfl
    rwa [← hu]
  · intro hlip
    refine ⟨pinGroup.mem_iff.mpr ⟨(Submonoid.mem_map).mpr ⟨cayleyRotorUnit Q hB hunit, hlip, rfl⟩,
      hunitary⟩, heven⟩

/-- Helper: `e_pos i` and `e_pos j` are `Q55`-orthogonal for `i ≠ j`. -/
private lemma Q55_e_pos_isOrtho {i j : Fin 5} (hij : i ≠ j) :
    Q55.IsOrtho (e_pos i) (e_pos j) := by
  rw [QuadraticMap.isOrtho_def]
  simp only [Q55_apply, e_pos, Prod.fst_add, Prod.snd_add, Pi.zero_apply, zero_add,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero, sub_zero]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hi : k = i
  · subst hi; simp [hij]
  · simp [hi]

end CayleyHestenesRotor

/-- Explicit non-commutativity witness for `cayleyRotor` in `Cl55` (`T16`). -/
theorem cayleyRotor_noncommutative_witness :
    let B₁ : Cl55 := ι55 (e_pos 0) * ι55 (e_pos 1)
    let B₂ : Cl55 := ι55 (e_pos 1) * ι55 (e_pos 2)
    let R1 : Cl55 := cayleyRotor Q55 B₁
    let R2 : Cl55 := cayleyRotor Q55 B₂
    R1 * R2 ≠ R2 * R1 := by
  intro B₁ B₂ R1 R2
  change cayleyRotor Q55 B₁ * cayleyRotor Q55 B₂ ≠ cayleyRotor Q55 B₂ * cayleyRotor Q55 B₁
  have hc01 : ι55 (e_pos 1) * ι55 (e_pos 0) = -(ι55 (e_pos 0) * ι55 (e_pos 1)) :=
    CliffordAlgebra.ι_mul_ι_comm_of_isOrtho (Q55_e_pos_isOrtho (by decide))
  have hc12 : ι55 (e_pos 2) * ι55 (e_pos 1) = -(ι55 (e_pos 1) * ι55 (e_pos 2)) :=
    CliffordAlgebra.ι_mul_ι_comm_of_isOrtho (Q55_e_pos_isOrtho (by decide))
  have hc02 : ι55 (e_pos 2) * ι55 (e_pos 0) = -(ι55 (e_pos 0) * ι55 (e_pos 2)) :=
    CliffordAlgebra.ι_mul_ι_comm_of_isOrtho (Q55_e_pos_isOrtho (by decide))
  have hB₁sq : B₁ * B₁ = -1 := by
    dsimp [B₁]
    calc
      (ι55 (e_pos 0) * ι55 (e_pos 1)) * (ι55 (e_pos 0) * ι55 (e_pos 1))
          = ι55 (e_pos 0) * (ι55 (e_pos 1) * ι55 (e_pos 0)) * ι55 (e_pos 1) := by noncomm_ring
      _ = -(ι55 (e_pos 0) * ι55 (e_pos 0) * (ι55 (e_pos 1) * ι55 (e_pos 1))) := by
            rw [hc01]; noncomm_ring
      _ = -1 := by rw [e_pos_mul_self, e_pos_mul_self, mul_one]
  have hB₂sq : B₂ * B₂ = -1 := by
    dsimp [B₂]
    calc
      (ι55 (e_pos 1) * ι55 (e_pos 2)) * (ι55 (e_pos 1) * ι55 (e_pos 2))
          = ι55 (e_pos 1) * (ι55 (e_pos 2) * ι55 (e_pos 1)) * ι55 (e_pos 2) := by noncomm_ring
      _ = -(ι55 (e_pos 1) * ι55 (e_pos 1) * (ι55 (e_pos 2) * ι55 (e_pos 2))) := by
            rw [hc12]; noncomm_ring
      _ = -1 := by rw [e_pos_mul_self, e_pos_mul_self, mul_one]
  have hinv1 : (1 + B₁) * ((1 / 2 : ℝ) • (1 - B₁)) = 1 ∧
      ((1 / 2 : ℝ) • (1 - B₁)) * (1 + B₁) = 1 := by
    have hp : (1 + B₁) * (1 - B₁) = 2 := by
      calc (1 + B₁) * (1 - B₁) = 1 - B₁ * B₁ := by noncomm_ring
      _ = 2 := by rw [hB₁sq]; norm_num
    have hp' : (1 - B₁) * (1 + B₁) = 2 := by rw [← one_add_comm_one_sub]; exact hp
    constructor
    · rw [mul_smul_comm, hp, show (2 : Cl55) = algebraMap ℝ Cl55 2 from (map_ofNat _ 2).symm,
        Algebra.smul_def, ← map_mul]
      norm_num
    · rw [smul_mul_assoc, hp', show (2 : Cl55) = algebraMap ℝ Cl55 2 from (map_ofNat _ 2).symm,
        Algebra.smul_def, ← map_mul]
      norm_num
  have hinv2 : (1 + B₂) * ((1 / 2 : ℝ) • (1 - B₂)) = 1 ∧
      ((1 / 2 : ℝ) • (1 - B₂)) * (1 + B₂) = 1 := by
    have hp : (1 + B₂) * (1 - B₂) = 2 := by
      calc (1 + B₂) * (1 - B₂) = 1 - B₂ * B₂ := by noncomm_ring
      _ = 2 := by rw [hB₂sq]; norm_num
    have hp' : (1 - B₂) * (1 + B₂) = 2 := by rw [← one_add_comm_one_sub]; exact hp
    constructor
    · rw [mul_smul_comm, hp, show (2 : Cl55) = algebraMap ℝ Cl55 2 from (map_ofNat _ 2).symm,
        Algebra.smul_def, ← map_mul]
      norm_num
    · rw [smul_mul_assoc, hp', show (2 : Cl55) = algebraMap ℝ Cl55 2 from (map_ofNat _ 2).symm,
        Algebra.smul_def, ← map_mul]
      norm_num
  have hR1 : cayleyRotor Q55 B₁ = -B₁ := by
    have hu1 : IsUnit (1 + B₁) := ⟨⟨1 + B₁, (1 / 2 : ℝ) • (1 - B₁), hinv1.1, hinv1.2⟩, rfl⟩
    have hi : Ring.inverse (1 + B₁) = (1 / 2 : ℝ) • (1 - B₁) := by
      calc
        Ring.inverse (1 + B₁)
            = (((1 / 2 : ℝ) • (1 - B₁)) * (1 + B₁)) * Ring.inverse (1 + B₁) := by
                rw [hinv1.2, one_mul]
        _ = ((1 / 2 : ℝ) • (1 - B₁)) * ((1 + B₁) * Ring.inverse (1 + B₁)) := by noncomm_ring
        _ = (1 / 2 : ℝ) • (1 - B₁) := by rw [Ring.mul_inverse_cancel _ hu1, mul_one]
    rw [cayleyRotor, hi, mul_smul_comm]
    have hsq : (1 - B₁) * (1 - B₁) = (-2 : ℝ) • B₁ := by
      calc
        (1 - B₁) * (1 - B₁) = 1 - B₁ - B₁ + B₁ * B₁ := by noncomm_ring
        _ = -B₁ - B₁ := by rw [hB₁sq]; noncomm_ring
        _ = (-2 : ℝ) • B₁ := by rw [neg_smul, two_smul]; abel
    rw [hsq, smul_smul]; norm_num
  have hR2 : cayleyRotor Q55 B₂ = -B₂ := by
    have hu2 : IsUnit (1 + B₂) := ⟨⟨1 + B₂, (1 / 2 : ℝ) • (1 - B₂), hinv2.1, hinv2.2⟩, rfl⟩
    have hi : Ring.inverse (1 + B₂) = (1 / 2 : ℝ) • (1 - B₂) := by
      calc
        Ring.inverse (1 + B₂)
            = (((1 / 2 : ℝ) • (1 - B₂)) * (1 + B₂)) * Ring.inverse (1 + B₂) := by
                rw [hinv2.2, one_mul]
        _ = ((1 / 2 : ℝ) • (1 - B₂)) * ((1 + B₂) * Ring.inverse (1 + B₂)) := by noncomm_ring
        _ = (1 / 2 : ℝ) • (1 - B₂) := by rw [Ring.mul_inverse_cancel _ hu2, mul_one]
    rw [cayleyRotor, hi, mul_smul_comm]
    have hsq : (1 - B₂) * (1 - B₂) = (-2 : ℝ) • B₂ := by
      calc
        (1 - B₂) * (1 - B₂) = 1 - B₂ - B₂ + B₂ * B₂ := by noncomm_ring
        _ = -B₂ - B₂ := by rw [hB₂sq]; noncomm_ring
        _ = (-2 : ℝ) • B₂ := by rw [neg_smul, two_smul]; abel
    rw [hsq, smul_smul]; norm_num
  intro hcomm
  rw [hR1, hR2, neg_mul_neg, neg_mul_neg] at hcomm
  have h12_eq : B₁ * B₂ = ι55 (e_pos 0) * ι55 (e_pos 2) := by
    dsimp [B₁, B₂]
    calc
      (ι55 (e_pos 0) * ι55 (e_pos 1)) * (ι55 (e_pos 1) * ι55 (e_pos 2))
          = ι55 (e_pos 0) * (ι55 (e_pos 1) * ι55 (e_pos 1)) * ι55 (e_pos 2) := by noncomm_ring
      _ = ι55 (e_pos 0) * ι55 (e_pos 2) := by rw [e_pos_mul_self, mul_one]
  have h21_eq : B₂ * B₁ = -(ι55 (e_pos 0) * ι55 (e_pos 2)) := by
    dsimp [B₁, B₂]
    calc
      (ι55 (e_pos 1) * ι55 (e_pos 2)) * (ι55 (e_pos 0) * ι55 (e_pos 1))
          = ι55 (e_pos 1) * (ι55 (e_pos 2) * ι55 (e_pos 0)) * ι55 (e_pos 1) := by noncomm_ring
      _ = -(ι55 (e_pos 1) * (ι55 (e_pos 0) * ι55 (e_pos 2)) * ι55 (e_pos 1)) := by
            rw [hc02]; noncomm_ring
      _ = -(ι55 (e_pos 1) * ι55 (e_pos 0) * (ι55 (e_pos 2) * ι55 (e_pos 1))) := by noncomm_ring
      _ = -((-(ι55 (e_pos 0) * ι55 (e_pos 1))) * (-(ι55 (e_pos 1) * ι55 (e_pos 2)))) := by
            rw [hc01, hc12]
      _ = -(ι55 (e_pos 0) * (ι55 (e_pos 1) * ι55 (e_pos 1)) * ι55 (e_pos 2)) := by noncomm_ring
      _ = -(ι55 (e_pos 0) * ι55 (e_pos 2)) := by rw [e_pos_mul_self, mul_one]
  rw [h12_eq, h21_eq] at hcomm
  have h2 : (2 : ℝ) • (ι55 (e_pos 0) * ι55 (e_pos 2)) = 0 := by
    rw [two_smul]
    have hsub := sub_eq_zero.mpr hcomm
    rwa [sub_neg_eq_add] at hsub
  have h0 : ι55 (e_pos 0) * ι55 (e_pos 2) = 0 := by
    have hmul := congrArg (fun x : Cl55 => (1 / 2 : ℝ) • x) h2
    simpa [smul_smul] using hmul
  have h1 : (ι55 (e_pos 0) * ι55 (e_pos 2)) * (ι55 (e_pos 2) * ι55 (e_pos 0)) = 1 := by
    calc
      (ι55 (e_pos 0) * ι55 (e_pos 2)) * (ι55 (e_pos 2) * ι55 (e_pos 0))
          = ι55 (e_pos 0) * (ι55 (e_pos 2) * ι55 (e_pos 2)) * ι55 (e_pos 0) := by noncomm_ring
      _ = 1 := by rw [e_pos_mul_self, mul_one, e_pos_mul_self]
  rw [h0, zero_mul] at h1
  exact zero_ne_one h1

/-! ## Section 2: Lipschitz Compatibility & Simple Bivector Matrix Cayley Intertwining -/

section SimpleBivectorAndLipschitz

variable {M : Type*} [AddCommGroup M] [Module ℝ M] (Q : QuadraticForm ℝ M)

/-- Whenever `cayleyRotorUnit Q hB hunit ∈ lipschitzGroup Q`, conjugation by `cayleyRotor Q B`
preserves `Set.range (CliffordAlgebra.ι Q)` and `Q` via `lipschitzGroupToIsometryHom`. -/
theorem cayleyRotor_lipschitz_preserves_Q {B : CliffordAlgebra Q}
    (hB : B ∈ BivectorSubmodule Q) (hunit : IsUnit (1 + B))
    (hlip : cayleyRotorUnit Q hB hunit ∈ lipschitzGroup Q) :
    let U : Q.IsometryEquiv Q :=
      lipschitzGroupToIsometryHom Q ⟨cayleyRotorUnit Q hB hunit, hlip⟩
    (∀ v : M, cayleyRotor Q B * CliffordAlgebra.ι Q v * cayleyRotor Q (-B) =
      CliffordAlgebra.ι Q (U v)) ∧
    (∀ v : M, Q (U v) = Q v) := by
  intro U
  have heven := cayleyRotor_mem_even Q hB hunit
  have hinvol : CliffordAlgebra.involute (cayleyRotor Q B) = cayleyRotor Q B :=
    (involute_eq_self_iff_mem_even Q _).mpr heven
  refine ⟨fun v => ?_, fun v => U.map_app v⟩
  have h := (ι_lipschitzGroupToIsometryHom Q ⟨cayleyRotorUnit Q hB hunit, hlip⟩ v).symm
  change CliffordAlgebra.involute (cayleyRotor Q B) * CliffordAlgebra.ι Q v *
      (↑((cayleyRotorUnit Q hB hunit)⁻¹) : CliffordAlgebra Q) = CliffordAlgebra.ι Q (U v) at h
  rwa [hinvol, cayleyRotorUnit_inv_val] at h

/-- Scalar square identity for a simple orthogonal bivector `B = t • (ι a * ι b)` with
`Q.IsOrtho a b`: `B * B = (- t² * Q a * Q b) • 1`. -/
theorem simple_ortho_bivector_sq (a b : M) (horth : Q.IsOrtho a b) (t : ℝ) :
    (t • (CliffordAlgebra.ι Q a * CliffordAlgebra.ι Q b)) *
        (t • (CliffordAlgebra.ι Q a * CliffordAlgebra.ι Q b)) =
      algebraMap ℝ (CliffordAlgebra Q) (-(t ^ 2 * Q a * Q b)) := by
  have hc : CliffordAlgebra.ι Q b * CliffordAlgebra.ι Q a =
      -(CliffordAlgebra.ι Q a * CliffordAlgebra.ι Q b) :=
    CliffordAlgebra.ι_mul_ι_comm_of_isOrtho horth.symm
  have hsq_unit : (CliffordAlgebra.ι Q a * CliffordAlgebra.ι Q b) *
      (CliffordAlgebra.ι Q a * CliffordAlgebra.ι Q b) =
      algebraMap ℝ (CliffordAlgebra Q) (-(Q a * Q b)) := by
    calc
      (CliffordAlgebra.ι Q a * CliffordAlgebra.ι Q b) *
          (CliffordAlgebra.ι Q a * CliffordAlgebra.ι Q b)
          = CliffordAlgebra.ι Q a * (CliffordAlgebra.ι Q b * CliffordAlgebra.ι Q a) *
              CliffordAlgebra.ι Q b := by noncomm_ring
      _ = -(CliffordAlgebra.ι Q a * (CliffordAlgebra.ι Q a * CliffordAlgebra.ι Q b) *
              CliffordAlgebra.ι Q b) := by rw [hc]; noncomm_ring
      _ = -((CliffordAlgebra.ι Q a * CliffordAlgebra.ι Q a) *
              (CliffordAlgebra.ι Q b * CliffordAlgebra.ι Q b)) := by noncomm_ring
      _ = -(algebraMap ℝ (CliffordAlgebra Q) (Q a) *
              algebraMap ℝ (CliffordAlgebra Q) (Q b)) := by
            rw [CliffordAlgebra.ι_sq_scalar, CliffordAlgebra.ι_sq_scalar]
      _ = algebraMap ℝ (CliffordAlgebra Q) (-(Q a * Q b)) := by
            rw [← map_mul, ← map_neg]
  rw [smul_mul_smul_comm, hsq_unit, Algebra.smul_def, ← map_mul]
  congr 1
  rw [mul_neg, ← mul_assoc, ← sq]

/-- For an orthogonal pair `(a, b)`, `t • (ι a * ι b)` belongs to `BivectorSubmodule Q`. -/
lemma simple_ortho_bivector_mem (a b : M) (horth : Q.IsOrtho a b) (t : ℝ) :
    t • (CliffordAlgebra.ι Q a * CliffordAlgebra.ι Q b) ∈ BivectorSubmodule Q := by
  have hpol : QuadraticMap.polar Q a b = 0 := polar_eq_zero_of_isOrtho Q horth
  have heq : bivectorBasisElem Q a b = CliffordAlgebra.ι Q a * CliffordAlgebra.ι Q b := by
    have h := bivectorBasisElem_add_polar Q a b
    rw [hpol, map_zero, smul_zero, add_zero] at h
    exact h
  rw [← heq]
  exact Submodule.smul_mem _ t (Submodule.subset_span ⟨a, b, rfl⟩)

/-- For any bivector `B` with `B * B = algebraMap ℝ _ c` and `1 - c ≠ 0`, `1 + B` is a unit
with explicit inverse `(1 - c)⁻¹ • (1 - B)`. -/
theorem isUnit_one_add_of_sq_scalar {B : CliffordAlgebra Q} {c : ℝ}
    (hsq : B * B = algebraMap ℝ (CliffordAlgebra Q) c) (hc : 1 - c ≠ 0) :
    IsUnit (1 + B) := by
  let invB : CliffordAlgebra Q := (1 - c)⁻¹ • (1 - B)
  have hprod : (1 + B) * (1 - B) = algebraMap ℝ (CliffordAlgebra Q) (1 - c) := by
    calc
      (1 + B) * (1 - B) = 1 - B * B := by noncomm_ring
      _ = algebraMap ℝ (CliffordAlgebra Q) 1 - algebraMap ℝ (CliffordAlgebra Q) c := by
            rw [hsq, map_one]
      _ = algebraMap ℝ (CliffordAlgebra Q) (1 - c) := by rw [map_sub]
  have hr : (1 + B) * invB = 1 := by
    dsimp [invB]
    rw [mul_smul_comm, hprod, Algebra.smul_def, ← map_mul, inv_mul_cancel₀ hc, map_one]
  have hl : invB * (1 + B) = 1 := by
    dsimp [invB]
    rw [smul_mul_assoc, ← one_add_comm_one_sub, hprod, Algebra.smul_def, ← map_mul,
      inv_mul_cancel₀ hc, map_one]
  exact ⟨⟨1 + B, invB, hr, hl⟩, rfl⟩

/-- Closed-form rotor formula when `B * B = algebraMap ℝ _ c` and `1 - c ≠ 0`:
`cayleyRotor Q B = (1 - c)⁻¹ • ((1 + c) • 1 - (2 : ℝ) • B)`. -/
theorem cayleyRotor_of_sq_scalar {B : CliffordAlgebra Q} {c : ℝ}
    (hsq : B * B = algebraMap ℝ (CliffordAlgebra Q) c) (hc : 1 - c ≠ 0) :
    cayleyRotor Q B = (1 - c)⁻¹ • ((1 + c) • (1 : CliffordAlgebra Q) - (2 : ℝ) • B) := by
  have hunit := isUnit_one_add_of_sq_scalar Q hsq hc
  have hinv_eq : Ring.inverse (1 + B) = (1 - c)⁻¹ • (1 - B) := by
    have hprod : (1 + B) * (1 - B) = algebraMap ℝ (CliffordAlgebra Q) (1 - c) := by
      calc
        (1 + B) * (1 - B) = 1 - B * B := by noncomm_ring
        _ = algebraMap ℝ (CliffordAlgebra Q) (1 - c) := by rw [hsq, map_sub, map_one]
    have hl : (1 - c)⁻¹ • (1 - B) * (1 + B) = 1 := by
      rw [smul_mul_assoc, ← one_add_comm_one_sub, hprod, Algebra.smul_def, ← map_mul,
        inv_mul_cancel₀ hc, map_one]
    calc
      Ring.inverse (1 + B) = ((1 - c)⁻¹ • (1 - B) * (1 + B)) * Ring.inverse (1 + B) := by
        rw [hl, one_mul]
      _ = ((1 - c)⁻¹ • (1 - B)) * ((1 + B) * Ring.inverse (1 + B)) := by noncomm_ring
      _ = (1 - c)⁻¹ • (1 - B) := by rw [Ring.mul_inverse_cancel _ hunit, mul_one]
  rw [cayleyRotor, hinv_eq, mul_smul_comm]
  congr 1
  calc
    (1 - B) * (1 - B) = 1 - (2 : ℝ) • B + B * B := by
      rw [two_smul]; noncomm_ring
    _ = 1 - (2 : ℝ) • B + algebraMap ℝ (CliffordAlgebra Q) c := by rw [hsq]
    _ = (1 + c) • (1 : CliffordAlgebra Q) - (2 : ℝ) • B := by
      rw [Algebra.algebraMap_eq_smul_one, add_smul, one_smul]
      abel

/-- For any simple orthogonal bivector `B = t • (ι a * ι b)` with invertible `Q a`
and `1 + t² * Q a * Q b ≠ 0`, `cayleyRotor Q B` lies in `lipschitzGroup Q` and `spinGroup Q`. -/
theorem simple_ortho_cayleyRotor_mem_spinGroup (a b : M) (horth : Q.IsOrtho a b)
    (hQa : IsUnit (Q a)) (t : ℝ)
    (ht : 1 + t ^ 2 * Q a * Q b ≠ 0) :
    let B := t • (CliffordAlgebra.ι Q a * CliffordAlgebra.ι Q b)
    have hB : B ∈ BivectorSubmodule Q := simple_ortho_bivector_mem Q a b horth t
    have hsq : B * B = algebraMap ℝ (CliffordAlgebra Q) (-(t ^ 2 * Q a * Q b)) :=
      simple_ortho_bivector_sq Q a b horth t
    have hunit : IsUnit (1 + B) :=
      isUnit_one_add_of_sq_scalar Q hsq (by simpa [sub_neg_eq_add] using ht)
    cayleyRotorUnit Q hB hunit ∈ lipschitzGroup Q ∧ cayleyRotor Q B ∈ spinGroup Q := by
  intro B hB hsq hunit
  have hQa0 : Q a ≠ 0 := hQa.ne_zero
  have factor_mem_lipschitz : ∀ s : ℝ, 1 + s ^ 2 * Q a * Q b ≠ 0 →
      ∃ u : (CliffordAlgebra Q)ˣ,
        (u : CliffordAlgebra Q) = 1 - s • (CliffordAlgebra.ι Q a * CliffordAlgebra.ι Q b) ∧
        u ∈ lipschitzGroup Q := by
    intro s hs
    let w : M := (Q a)⁻¹ • a - s • b
    have hQw : Q w = (Q a)⁻¹ * (1 + s ^ 2 * Q a * Q b) := by
      have hpol0 : QuadraticMap.polar Q a b = 0 := polar_eq_zero_of_isOrtho Q horth
      have hpol_w : Q w = (Q a)⁻¹ ^ 2 * Q a + s ^ 2 * Q b -
          (Q a)⁻¹ * s * QuadraticMap.polar Q a b := by
        dsimp [w]
        rw [sub_eq_add_neg, QuadraticMap.map_add Q, QuadraticMap.map_neg Q,
          QuadraticMap.map_smul Q, QuadraticMap.map_smul Q,
          QuadraticMap.polar_neg_right, QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right,
          smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
        ring
      rw [hpol_w, hpol0, mul_zero, sub_zero]
      field_simp [hQa0]
    have hQw_ne : Q w ≠ 0 := by rw [hQw]; exact mul_ne_zero (inv_ne_zero hQa0) hs
    have hQu_w : IsUnit (Q w) := isUnit_iff_ne_zero.mpr hQw_ne
    let ua := (CliffordAlgebra.isUnit_ι_of_isUnit Q hQa).unit
    let uw := (CliffordAlgebra.isUnit_ι_of_isUnit Q hQu_w).unit
    have hua_lip : ua ∈ lipschitzGroup Q := Subgroup.subset_closure ⟨a, rfl⟩
    have huw_lip : uw ∈ lipschitzGroup Q := Subgroup.subset_closure ⟨w, rfl⟩
    have hmul : ((ua * uw : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) =
        1 - s • (CliffordAlgebra.ι Q a * CliffordAlgebra.ι Q b) := by
      change CliffordAlgebra.ι Q a * CliffordAlgebra.ι Q w = _
      dsimp [w]
      rw [map_sub, map_smul, map_smul, mul_sub, mul_smul_comm, mul_smul_comm,
        CliffordAlgebra.ι_sq_scalar, Algebra.algebraMap_eq_smul_one, smul_smul,
        inv_mul_cancel₀ hQa0, one_smul]
    exact ⟨ua * uw, hmul, Subgroup.mul_mem _ hua_lip huw_lip⟩
  rcases factor_mem_lipschitz t ht with ⟨uSub, huSub_val, huSub_lip⟩
  rcases factor_mem_lipschitz (-t) (by simpa using ht) with ⟨uAdd, huAdd_val, huAdd_lip⟩
  have huAdd_eq : (uAdd : CliffordAlgebra Q) = 1 + B := by
    rw [huAdd_val]
    simp [B, neg_smul, sub_neg_eq_add]
  have huSub_eq : (uSub : CliffordAlgebra Q) = 1 - B := huSub_val
  have hunit_eq : cayleyRotorUnit Q hB hunit = uSub * uAdd⁻¹ := by
    apply Units.ext
    change cayleyRotor Q B =
      (uSub : CliffordAlgebra Q) * (↑(uAdd⁻¹) : CliffordAlgebra Q)
    have hinv : (↑(uAdd⁻¹) : CliffordAlgebra Q) = Ring.inverse (1 + B) := by
      have h1 : (1 + B) * (↑(uAdd⁻¹) : CliffordAlgebra Q) = 1 := by
        rw [← huAdd_eq, ← Units.val_mul, mul_inv_cancel, Units.val_one]
      calc
        (↑(uAdd⁻¹) : CliffordAlgebra Q)
            = (Ring.inverse (1 + B) * (1 + B)) * (↑(uAdd⁻¹) : CliffordAlgebra Q) := by
                rw [Ring.inverse_mul_cancel _ hunit, one_mul]
        _ = Ring.inverse (1 + B) * ((1 + B) * (↑(uAdd⁻¹) : CliffordAlgebra Q)) := by
              noncomm_ring
        _ = Ring.inverse (1 + B) := by rw [h1, mul_one]
    rw [cayleyRotor, huSub_eq, hinv]
  have hlip : cayleyRotorUnit Q hB hunit ∈ lipschitzGroup Q := by
    rw [hunit_eq]
    exact Subgroup.mul_mem _ huSub_lip (Subgroup.inv_mem _ huAdd_lip)
  exact ⟨hlip, (cayleyRotorUnit_mem_spinGroup_iff_mem_lipschitzGroup Q hB hunit).mpr hlip⟩

/-- Exact vector-space Cayley intertwining for a simple orthogonal bivector `B = t • (ι a * ι b)`:
with `A = t • bivectorAction Q a b` (satisfying `A³ = c • A`), `(I + A)` is invertible with exact
inverse `I - (1 - c)⁻¹ • (A - A²)`, and:
1. Conjugation by `(1 - B)` matches `U = (I - A)(I + A)⁻¹ = I + (1 - c)⁻¹ • (2 A² - 2 A)` on all `v : M`,
2. Conjugation by `cayleyRotor Q B = (1 - B)(1 + B)⁻¹` matches `U (U v)` (`U²`), AND
3. When `1 + c ≠ 0`, conjugation by `cayleyRotor Q B` matches `(I - Ã)(I + Ã)⁻¹`
   where `Ã = (2 / (1 + c)) • A` is the vector action of `B̃ = (2 / (1 + c)) • B`. -/
theorem simple_ortho_cayleyRotor_matches_matrixCayley
    (a b : M) (horth : Q.IsOrtho a b) (t : ℝ)
    (ht : 1 + t ^ 2 * Q a * Q b ≠ 0) :
    let c : ℝ := -(t ^ 2 * Q a * Q b)
    let B : CliffordAlgebra Q := t • (CliffordAlgebra.ι Q a * CliffordAlgebra.ι Q b)
    let A : M →ₗ[ℝ] M := t • bivectorAction Q a b
    let invOnePlusA : M →ₗ[ℝ] M := LinearMap.id - (1 - c)⁻¹ • (A - A.comp A)
    let U : M →ₗ[ℝ] M := (LinearMap.id - A).comp invOnePlusA
    (LinearMap.id + A).comp invOnePlusA = LinearMap.id ∧
    invOnePlusA.comp (LinearMap.id + A) = LinearMap.id ∧
    (∀ v : M, (1 - B) * CliffordAlgebra.ι Q v * Ring.inverse (1 - B) =
      CliffordAlgebra.ι Q (U v)) ∧
    (∀ v : M, cayleyRotor Q B * CliffordAlgebra.ι Q v * cayleyRotor Q (-B) =
      CliffordAlgebra.ι Q (U (U v))) ∧
    (1 + c ≠ 0 →
      let t' : ℝ := (2 * t) / (1 + c)
      let A' : M →ₗ[ℝ] M := t' • bivectorAction Q a b
      let c' : ℝ := -(t' ^ 2 * Q a * Q b)
      let invOnePlusA' : M →ₗ[ℝ] M := LinearMap.id - (1 - c')⁻¹ • (A' - A'.comp A')
      let U' : M →ₗ[ℝ] M := (LinearMap.id - A').comp invOnePlusA'
      1 - c' ≠ 0 ∧ ∀ v : M, cayleyRotor Q B * CliffordAlgebra.ι Q v * cayleyRotor Q (-B) =
        CliffordAlgebra.ι Q (U' v)) := by
  intro c B A invOnePlusA U
  have hc1 : 1 - c ≠ 0 := by simpa [c, sub_neg_eq_add] using ht
  have hB_mem : B ∈ BivectorSubmodule Q := simple_ortho_bivector_mem Q a b horth t
  have hsq : B * B = algebraMap ℝ (CliffordAlgebra Q) c :=
    simple_ortho_bivector_sq Q a b horth t
  have hunit_add : IsUnit (1 + B) := isUnit_one_add_of_sq_scalar Q hsq hc1
  have hunit_sub : IsUnit (1 - B) := isUnit_one_sub_of_isUnit_one_add Q hB_mem hunit_add
  have hpol_ab : QuadraticMap.polar Q a b = 0 := polar_eq_zero_of_isOrtho Q horth
  have hpol_ba : QuadraticMap.polar Q b a = 0 := by
    rw [QuadraticMap.polar_comm]; exact hpol_ab
  have hpol_aa : QuadraticMap.polar Q a a = 2 * Q a := by
    rw [QuadraticMap.polar_self]; ring
  have hpol_bb : QuadraticMap.polar Q b b = 2 * Q b := by
    rw [QuadraticMap.polar_self]; ring
  have h_biv_a : bivectorAction Q a b a = (-Q a) • b := by
    dsimp [bivectorAction]
    rw [hpol_ba, hpol_aa, zero_smul, zero_sub, ← neg_smul, smul_smul]
    congr 1; ring
  have h_biv_b : bivectorAction Q a b b = (Q b) • a := by
    dsimp [bivectorAction]
    rw [hpol_ab, hpol_bb, zero_smul, sub_zero, smul_smul]
    congr 1; ring
  have h_biv3 : ∀ w : M,
      bivectorAction Q a b (bivectorAction Q a b (bivectorAction Q a b w)) =
        (-(Q a * Q b)) • bivectorAction Q a b w := by
    intro w
    have hbiv_apply : ∀ x : M, bivectorAction Q a b x =
        (1 / 2 : ℝ) • (QuadraticMap.polar Q b x • a - QuadraticMap.polar Q a x • b) :=
      fun _ => rfl
    rw [hbiv_apply w]
    simp only [map_smul, map_sub, h_biv_a, h_biv_b]
    module
  have hA3 : ∀ v : M, A (A (A v)) = c • A v := by
    intro v
    dsimp [A]
    simp only [map_smul, h_biv3 v, smul_smul]
    congr 1
    ring
  have hleft_A : (LinearMap.id + A).comp invOnePlusA = LinearMap.id := by
    ext v
    dsimp only [invOnePlusA, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.id_apply, LinearMap.smul_apply]
    rw [A.map_sub, A.map_smul, A.map_sub, hA3 v]
    have hcoeff : (1 - c)⁻¹ * (1 - c) = 1 := inv_mul_cancel₀ hc1
    calc
      v - (1 - c)⁻¹ • (A v - A (A v)) +
          (A v - (1 - c)⁻¹ • (A (A v) - c • A v))
          = v + (1 - ((1 - c)⁻¹ * (1 - c))) • A v := by module
      _ = v := by rw [hcoeff, sub_self, zero_smul, add_zero]
  have hright_A : invOnePlusA.comp (LinearMap.id + A) = LinearMap.id := by
    ext v
    dsimp only [invOnePlusA, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.id_apply, LinearMap.smul_apply]
    rw [A.map_add, A.map_add, hA3 v]
    have hcoeff : (1 - c)⁻¹ * (1 - c) = 1 := inv_mul_cancel₀ hc1
    calc
      v + A v - (1 - c)⁻¹ • (A v + A (A v) - (A (A v) + c • A v))
          = v + (1 - ((1 - c)⁻¹ * (1 - c))) • A v := by module
      _ = v := by rw [hcoeff, sub_self, zero_smul, add_zero]
  have conj_simple : ∀ (s : ℝ) (hs : 1 + s ^ 2 * Q a * Q b ≠ 0) (v : M),
      let Bs := s • (CliffordAlgebra.ι Q a * CliffordAlgebra.ι Q b)
      let cs := -(s ^ 2 * Q a * Q b)
      let As := s • bivectorAction Q a b
      let invS := LinearMap.id - (1 - cs)⁻¹ • (As - As.comp As)
      let Us := (LinearMap.id - As).comp invS
      (1 - Bs) * CliffordAlgebra.ι Q v * Ring.inverse (1 - Bs) =
        CliffordAlgebra.ι Q (Us v) := by
    intro s hs v Bs cs As invS Us
    have hcs1 : 1 - cs ≠ 0 := by simpa [cs, sub_neg_eq_add] using hs
    have hsq_s : Bs * Bs = algebraMap ℝ (CliffordAlgebra Q) cs :=
      simple_ortho_bivector_sq Q a b horth s
    have hinv_s : Ring.inverse (1 - Bs) = (1 - cs)⁻¹ • (1 + Bs) := by
      have hprod : (1 - Bs) * (1 + Bs) = algebraMap ℝ (CliffordAlgebra Q) (1 - cs) := by
        calc
          (1 - Bs) * (1 + Bs) = 1 - Bs * Bs := by noncomm_ring
          _ = algebraMap ℝ (CliffordAlgebra Q) (1 - cs) := by rw [hsq_s, map_sub, map_one]
      have hunit_Bs_sub : IsUnit (1 - Bs) := by
        have hr : (1 - Bs) * ((1 - cs)⁻¹ • (1 + Bs)) = 1 := by
          rw [mul_smul_comm, hprod, Algebra.smul_def, ← map_mul, inv_mul_cancel₀ hcs1, map_one]
        have hl : ((1 - cs)⁻¹ • (1 + Bs)) * (1 - Bs) = 1 := by
          rw [smul_mul_assoc, one_add_comm_one_sub, hprod, Algebra.smul_def, ← map_mul,
            inv_mul_cancel₀ hcs1, map_one]
        exact ⟨⟨1 - Bs, (1 - cs)⁻¹ • (1 + Bs), hr, hl⟩, rfl⟩
      calc
        Ring.inverse (1 - Bs)
            = (((1 - cs)⁻¹ • (1 + Bs)) * (1 - Bs)) * Ring.inverse (1 - Bs) := by
                rw [smul_mul_assoc, one_add_comm_one_sub, hprod, Algebra.smul_def, ← map_mul,
                  inv_mul_cancel₀ hcs1, map_one, one_mul]
        _ = ((1 - cs)⁻¹ • (1 + Bs)) * ((1 - Bs) * Ring.inverse (1 - Bs)) := by noncomm_ring
        _ = (1 - cs)⁻¹ • (1 + Bs) := by
              rw [Ring.mul_inverse_cancel _ hunit_Bs_sub, mul_one]
    have hcomm_fn : ∀ w : M, Bs * CliffordAlgebra.ι Q w - CliffordAlgebra.ι Q w * Bs =
        (2 : ℝ) • CliffordAlgebra.ι Q (As w) := by
      intro w
      change (s • (CliffordAlgebra.ι Q a * CliffordAlgebra.ι Q b)) * CliffordAlgebra.ι Q w -
          CliffordAlgebra.ι Q w * (s • (CliffordAlgebra.ι Q a * CliffordAlgebra.ι Q b)) =
        (2 : ℝ) • CliffordAlgebra.ι Q (s • bivectorAction Q a b w)
      rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, mul_assoc (CliffordAlgebra.ι Q a),
        map_smul, smul_smul, mul_comm (2 : ℝ) s, ← smul_smul]
      congr 1
      rw [ι_bivectorAction Q a b w, smul_smul]
      norm_num
    have hcomm_v := hcomm_fn v
    have hB_Av : Bs * CliffordAlgebra.ι Q (As v) = - (CliffordAlgebra.ι Q (As v) * Bs) := by
      have hab_a : (CliffordAlgebra.ι Q a * CliffordAlgebra.ι Q b) * CliffordAlgebra.ι Q a =
          -(CliffordAlgebra.ι Q a * (CliffordAlgebra.ι Q a * CliffordAlgebra.ι Q b)) := by
        have hba := CliffordAlgebra.ι_mul_ι_comm_of_isOrtho horth.symm
        calc
          CliffordAlgebra.ι Q a * CliffordAlgebra.ι Q b * CliffordAlgebra.ι Q a
              = CliffordAlgebra.ι Q a * (CliffordAlgebra.ι Q b * CliffordAlgebra.ι Q a) := by
                  noncomm_ring
          _ = CliffordAlgebra.ι Q a * (-(CliffordAlgebra.ι Q a * CliffordAlgebra.ι Q b)) := by
                rw [hba]
          _ = -(CliffordAlgebra.ι Q a * (CliffordAlgebra.ι Q a * CliffordAlgebra.ι Q b)) := by
                noncomm_ring
      have hab_b : (CliffordAlgebra.ι Q a * CliffordAlgebra.ι Q b) * CliffordAlgebra.ι Q b =
          -(CliffordAlgebra.ι Q b * (CliffordAlgebra.ι Q a * CliffordAlgebra.ι Q b)) := by
        have hab := CliffordAlgebra.ι_mul_ι_comm_of_isOrtho horth
        calc
          CliffordAlgebra.ι Q a * CliffordAlgebra.ι Q b * CliffordAlgebra.ι Q b
              = (-(CliffordAlgebra.ι Q b * CliffordAlgebra.ι Q a)) * CliffordAlgebra.ι Q b := by
                  rw [hab]
          _ = -(CliffordAlgebra.ι Q b * (CliffordAlgebra.ι Q a * CliffordAlgebra.ι Q b)) := by
                noncomm_ring
      have hba_a : CliffordAlgebra.ι Q a * (CliffordAlgebra.ι Q a * CliffordAlgebra.ι Q b) =
          -((CliffordAlgebra.ι Q a * CliffordAlgebra.ι Q b) * CliffordAlgebra.ι Q a) := by
        rw [hab_a, neg_neg]
      have hba_b : CliffordAlgebra.ι Q b * (CliffordAlgebra.ι Q a * CliffordAlgebra.ι Q b) =
          -((CliffordAlgebra.ι Q a * CliffordAlgebra.ι Q b) * CliffordAlgebra.ι Q b) := by
        rw [hab_b, neg_neg]
      change (s • (CliffordAlgebra.ι Q a * CliffordAlgebra.ι Q b)) *
          CliffordAlgebra.ι Q (s • bivectorAction Q a b v) =
        -(CliffordAlgebra.ι Q (s • bivectorAction Q a b v) *
          (s • (CliffordAlgebra.ι Q a * CliffordAlgebra.ι Q b)))
      dsimp [bivectorAction]
      simp only [map_smul, map_sub, smul_mul_assoc, mul_smul_comm]
      rw [mul_sub, sub_mul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm,
        hab_a, hab_b, hba_a, hba_b]
      simp only [neg_neg, smul_neg]
      module
    have hBs_Av : Bs * CliffordAlgebra.ι Q (As v) = CliffordAlgebra.ι Q (As (As v)) := by
      have h2 := hcomm_fn (As v)
      rw [hB_Av] at h2
      have h2' : (-2 : ℝ) • (CliffordAlgebra.ι Q (As v) * Bs) =
          (2 : ℝ) • CliffordAlgebra.ι Q (As (As v)) := by
        rw [neg_smul, two_smul]
        calc
          -(CliffordAlgebra.ι Q (As v) * Bs + CliffordAlgebra.ι Q (As v) * Bs)
              = -(CliffordAlgebra.ι Q (As v) * Bs) - CliffordAlgebra.ι Q (As v) * Bs := by
                  noncomm_ring
          _ = (2 : ℝ) • CliffordAlgebra.ι Q (As (As v)) := h2
      have h3 := congrArg (fun x : CliffordAlgebra Q => (1 / 2 : ℝ) • x) h2'
      rw [smul_smul, smul_smul] at h3
      norm_num at h3
      rw [hB_Av]
      exact h3
    have hBs_v_Bs : Bs * CliffordAlgebra.ι Q v * Bs =
        cs • CliffordAlgebra.ι Q v - (2 : ℝ) • CliffordAlgebra.ι Q (As (As v)) := by
      have hvBs : CliffordAlgebra.ι Q v * Bs = Bs * CliffordAlgebra.ι Q v -
          (2 : ℝ) • CliffordAlgebra.ι Q (As v) := by
        rw [← hcomm_v]; noncomm_ring
      calc
        Bs * CliffordAlgebra.ι Q v * Bs
            = Bs * (CliffordAlgebra.ι Q v * Bs) := by noncomm_ring
        _ = Bs * (Bs * CliffordAlgebra.ι Q v - (2 : ℝ) • CliffordAlgebra.ι Q (As v)) := by rw [hvBs]
        _ = (Bs * Bs) * CliffordAlgebra.ι Q v - (2 : ℝ) • (Bs * CliffordAlgebra.ι Q (As v)) := by
              rw [mul_sub, mul_smul_comm, mul_assoc]
        _ = cs • CliffordAlgebra.ι Q v - (2 : ℝ) • CliffordAlgebra.ι Q (As (As v)) := by
              rw [hsq_s, ← Algebra.smul_def, hBs_Av]
    have hprod_v : (1 - Bs) * CliffordAlgebra.ι Q v * (1 + Bs) =
        (1 - cs) • CliffordAlgebra.ι Q v +
          (2 : ℝ) • CliffordAlgebra.ι Q (As (As v)) - (2 : ℝ) • CliffordAlgebra.ι Q (As v) := by
      calc
        (1 - Bs) * CliffordAlgebra.ι Q v * (1 + Bs)
            = CliffordAlgebra.ι Q v - (Bs * CliffordAlgebra.ι Q v - CliffordAlgebra.ι Q v * Bs) -
                Bs * CliffordAlgebra.ι Q v * Bs := by noncomm_ring
        _ = CliffordAlgebra.ι Q v - (2 : ℝ) • CliffordAlgebra.ι Q (As v) -
              (cs • CliffordAlgebra.ι Q v - (2 : ℝ) • CliffordAlgebra.ι Q (As (As v))) := by
                rw [hcomm_v, hBs_v_Bs]
        _ = (1 - cs) • CliffordAlgebra.ι Q v +
              (2 : ℝ) • CliffordAlgebra.ι Q (As (As v)) - (2 : ℝ) • CliffordAlgebra.ι Q (As v) := by
                rw [sub_smul, one_smul]; abel
    have hAs3 : ∀ w : M, As (As (As w)) = cs • As w := by
      intro w
      dsimp only [As]
      simp only [LinearMap.smul_apply, map_smul, h_biv3 w, smul_smul]
      congr 1; dsimp [cs]; ring
    have hUs_eq : Us v = v + (1 - cs)⁻¹ • ((2 : ℝ) • As (As v) - (2 : ℝ) • As v) := by
      dsimp only [Us, invS, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
        LinearMap.smul_apply]
      rw [As.map_sub, As.map_smul, As.map_sub, hAs3 v]
      have h2 : 1 + (1 - cs)⁻¹ * (1 + cs) = (1 - cs)⁻¹ * 2 := by
        field_simp [hcs1]; ring
      calc
        v - (1 - cs)⁻¹ • (As v - As (As v)) -
            (As v - (1 - cs)⁻¹ • (As (As v) - cs • As v))
            = v + (1 - cs)⁻¹ • ((2 : ℝ) • As (As v)) -
                (1 + (1 - cs)⁻¹ * (1 + cs)) • As v := by
                rw [two_smul]; module
        _ = v + (1 - cs)⁻¹ • ((2 : ℝ) • As (As v) - (2 : ℝ) • As v) := by
              rw [h2, smul_sub, ← smul_smul]; module
    rw [hinv_s, mul_smul_comm, hprod_v, hUs_eq, map_add, map_smul, map_sub, map_smul, map_smul,
      smul_sub, smul_add, smul_smul, inv_mul_cancel₀ hcs1, one_smul]
    module
  refine ⟨hleft_A, hright_A, ?_, ?_, ?_⟩
  · intro v
    exact conj_simple t ht v
  · intro v
    have hR : cayleyRotor Q B = (1 - c)⁻¹ • ((1 - B) * (1 - B)) := by
      have h1 : Ring.inverse (1 + B) = (1 - c)⁻¹ • (1 - B) := by
        have hprod : (1 + B) * (1 - B) = algebraMap ℝ (CliffordAlgebra Q) (1 - c) := by
          calc
            (1 + B) * (1 - B) = 1 - B * B := by noncomm_ring
            _ = algebraMap ℝ (CliffordAlgebra Q) (1 - c) := by rw [hsq, map_sub, map_one]
        have hl : (1 - c)⁻¹ • (1 - B) * (1 + B) = 1 := by
          rw [smul_mul_assoc, ← one_add_comm_one_sub, hprod, Algebra.smul_def, ← map_mul,
            inv_mul_cancel₀ hc1, map_one]
        calc
          Ring.inverse (1 + B) = ((1 - c)⁻¹ • (1 - B) * (1 + B)) * Ring.inverse (1 + B) := by
            rw [hl, one_mul]
          _ = ((1 - c)⁻¹ • (1 - B)) * ((1 + B) * Ring.inverse (1 + B)) := by noncomm_ring
          _ = (1 - c)⁻¹ • (1 - B) := by rw [Ring.mul_inverse_cancel _ hunit_add, mul_one]
      rw [cayleyRotor, h1, mul_smul_comm]
    have hRinv : cayleyRotor Q (-B) = (1 - c) • (Ring.inverse (1 - B) * Ring.inverse (1 - B)) := by
      have hprod : (1 - B) * (1 + B) = algebraMap ℝ (CliffordAlgebra Q) (1 - c) := by
        calc
          (1 - B) * (1 + B) = 1 - B * B := by noncomm_ring
          _ = algebraMap ℝ (CliffordAlgebra Q) (1 - c) := by rw [hsq, map_sub, map_one]
      have h1B : (1 + B) = (1 - c) • Ring.inverse (1 - B) := by
        calc
          1 + B = (1 + B) * ((1 - B) * Ring.inverse (1 - B)) := by
            rw [Ring.mul_inverse_cancel _ hunit_sub, mul_one]
          _ = ((1 + B) * (1 - B)) * Ring.inverse (1 - B) := by noncomm_ring
          _ = ((1 - B) * (1 + B)) * Ring.inverse (1 - B) := by rw [one_add_comm_one_sub]
          _ = (1 - c) • Ring.inverse (1 - B) := by rw [hprod, Algebra.smul_def]
      have h1m : (1 : CliffordAlgebra Q) - (-B) = 1 + B := sub_neg_eq_add 1 B
      have h1p : (1 : CliffordAlgebra Q) + (-B) = 1 - B := (sub_eq_add_neg 1 B).symm
      rw [cayleyRotor, h1m, h1p, h1B, smul_mul_assoc]
    have hstep1 := conj_simple t ht v
    have hstep2 := conj_simple t ht (U v)
    dsimp only at hstep1 hstep2
    calc
      cayleyRotor Q B * CliffordAlgebra.ι Q v * cayleyRotor Q (-B)
          = ((1 - c)⁻¹ • ((1 - B) * (1 - B))) * CliffordAlgebra.ι Q v *
              ((1 - c) • (Ring.inverse (1 - B) * Ring.inverse (1 - B))) := by
                rw [hR, hRinv]
      _ = ((1 - c)⁻¹ * (1 - c)) •
            ((1 - B) * ((1 - B) * CliffordAlgebra.ι Q v * Ring.inverse (1 - B)) *
              Ring.inverse (1 - B)) := by
            rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul]
            congr 1
            noncomm_ring
      _ = (1 - B) * CliffordAlgebra.ι Q (U v) * Ring.inverse (1 - B) := by
            rw [inv_mul_cancel₀ hc1, one_smul, hstep1]
      _ = CliffordAlgebra.ι Q (U (U v)) := hstep2
  · intro hc_ne t' A' c' invOnePlusA' U'
    have ht' : 1 + t' ^ 2 * Q a * Q b ≠ 0 := by
      have hcalc : 1 + t' ^ 2 * Q a * Q b = (1 - c) ^ 2 / (1 + c) ^ 2 := by
        dsimp only [c] at hc_ne
        dsimp only [t', c]
        field_simp [hc_ne]
        ring
      rw [hcalc]
      exact div_ne_zero (pow_ne_zero 2 hc1) (pow_ne_zero 2 hc_ne)
    refine ⟨by simpa [c', sub_neg_eq_add] using ht', fun v => ?_⟩
    have hconj := conj_simple t' ht' v
    let B' := t' • (CliffordAlgebra.ι Q a * CliffordAlgebra.ι Q b)
    have hR_scale : cayleyRotor Q B = ((1 + c) / (1 - c)) • (1 - B') := by
      rw [cayleyRotor_of_sq_scalar Q hsq hc1, smul_sub, smul_sub, smul_smul, smul_smul]
      dsimp only [B', t', B]
      rw [smul_smul]
      have h1 : (1 - c)⁻¹ * (1 + c) = (1 + c) / (1 - c) := by ring
      have h2 : (1 - c)⁻¹ * 2 * t = (1 + c) / (1 - c) * (2 * t / (1 + c)) := by
        field_simp [hc1, hc_ne]
      rw [h1, h2, ← smul_smul]
    have hB'_mem : B' ∈ BivectorSubmodule Q := simple_ortho_bivector_mem Q a b horth t'
    have hsq' : B' * B' = algebraMap ℝ (CliffordAlgebra Q) c' :=
      simple_ortho_bivector_sq Q a b horth t'
    have hunit_sub' : IsUnit (1 - B') := by
      have hsq_neg' : (-B') * (-B') = algebraMap ℝ (CliffordAlgebra Q) c' := by
        rw [neg_mul_neg]; exact hsq'
      have hu := isUnit_one_add_of_sq_scalar Q hsq_neg' (by simpa [c', sub_neg_eq_add] using ht')
      rwa [← sub_eq_add_neg] at hu
    have hRinv_scale : cayleyRotor Q (-B) = ((1 - c) / (1 + c)) • Ring.inverse (1 - B') := by
      have hmul1 : cayleyRotor Q B * (((1 - c) / (1 + c)) • Ring.inverse (1 - B')) = 1 := by
        rw [hR_scale, smul_mul_assoc, mul_smul_comm, smul_smul,
          Ring.mul_inverse_cancel _ hunit_sub']
        have hs : ((1 + c) / (1 - c)) * ((1 - c) / (1 + c)) = 1 := by
          field_simp [hc1, hc_ne]
        rw [hs, one_smul]
      have hrev_mul : cayleyRotor Q (-B) * cayleyRotor Q B = 1 := by
        rw [← reverse_cayleyRotor Q hB_mem hunit_add]
        exact reverse_mul_cayleyRotor Q hB_mem hunit_add
      calc
        cayleyRotor Q (-B)
            = cayleyRotor Q (-B) * 1 := (mul_one _).symm
        _ = cayleyRotor Q (-B) *
              (cayleyRotor Q B * (((1 - c) / (1 + c)) • Ring.inverse (1 - B'))) := by
              rw [hmul1]
        _ = (cayleyRotor Q (-B) * cayleyRotor Q B) *
              (((1 - c) / (1 + c)) • Ring.inverse (1 - B')) := (mul_assoc _ _ _).symm
        _ = ((1 - c) / (1 + c)) • Ring.inverse (1 - B') := by
              rw [hrev_mul, one_mul]
    calc
      cayleyRotor Q B * CliffordAlgebra.ι Q v * cayleyRotor Q (-B)
          = (((1 + c) / (1 - c)) • (1 - B')) * CliffordAlgebra.ι Q v *
              (((1 - c) / (1 + c)) • Ring.inverse (1 - B')) := by
                rw [hR_scale, hRinv_scale]
      _ = (((1 + c) / (1 - c)) * ((1 - c) / (1 + c))) •
            ((1 - B') * CliffordAlgebra.ι Q v * Ring.inverse (1 - B')) := by
            rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul]
      _ = (1 - B') * CliffordAlgebra.ι Q v * Ring.inverse (1 - B') := by
            have hs : ((1 + c) / (1 - c)) * ((1 - c) / (1 + c)) = 1 := by
              field_simp [hc1, hc_ne]
            rw [hs, one_smul]
      _ = CliffordAlgebra.ι Q (U' v) := hconj

end SimpleBivectorAndLipschitz

/-! ## Section 3: Matrix Cayley Transform, Bruhat Big Cell, and Horizon Characterization -/

section MatrixCayleyBruhat

/-- Skew-symmetry with respect to a metric matrix `J`: `Aᵀ * J + J * A = 0` (`so(J)`). -/
def IsSkewMetric {n : ℕ} (J A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  Aᵀ * J + J * A = 0

/-- Orthogonality with respect to a metric matrix `J`: `Uᵀ * J * U = J` (`O(J)`). -/
def IsOrthogonalMetric {n : ℕ} (J U : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  Uᵀ * J * U = J

/-- Special orthogonality with respect to `J`: `Uᵀ * J * U = J ∧ det U = 1` (`SO(J)`). -/
def IsSpecialOrthogonalMetric {n : ℕ} (J U : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsOrthogonalMetric J U ∧ U.det = 1

/-- Matrix Cayley transform `matCayley A = (1 - A) * (1 + A)⁻¹`. -/
def matCayley {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 - A) * (1 + A)⁻¹

lemma one_add_comm_one_sub_mat {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (1 + A) * (1 - A) = (1 - A) * (1 + A) := by
  noncomm_ring

lemma one_sub_comm_inv_one_add_mat {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hdet : (1 + A).det ≠ 0) :
    (1 - A) * (1 + A)⁻¹ = (1 + A)⁻¹ * (1 - A) := by
  have hunit : IsUnit (1 + A).det := isUnit_iff_ne_zero.mpr hdet
  calc
    (1 - A) * (1 + A)⁻¹
        = ((1 + A)⁻¹ * (1 + A)) * ((1 - A) * (1 + A)⁻¹) := by
            rw [Matrix.nonsing_inv_mul _ hunit, one_mul]
    _ = (1 + A)⁻¹ * ((1 + A) * (1 - A)) * (1 + A)⁻¹ := by noncomm_ring
    _ = (1 + A)⁻¹ * ((1 - A) * (1 + A)) * (1 + A)⁻¹ := by rw [one_add_comm_one_sub_mat]
    _ = (1 + A)⁻¹ * (1 - A) * ((1 + A) * (1 + A)⁻¹) := by noncomm_ring
    _ = (1 + A)⁻¹ * (1 - A) := by rw [Matrix.mul_nonsing_inv _ hunit, mul_one]

/-- Domain characterization: `IsUnit (1 + A) ↔ (1 + A).det ≠ 0`. -/
theorem matCayley_defined_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    IsUnit (1 + A) ↔ (1 + A).det ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

/-- `1 + matCayley A = (2 : ℝ) • (1 + A)⁻¹` when `det (1 + A) ≠ 0`. -/
theorem one_add_matCayley_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hdet : (1 + A).det ≠ 0) :
    1 + matCayley A = (2 : ℝ) • (1 + A)⁻¹ := by
  have hunit : IsUnit (1 + A).det := isUnit_iff_ne_zero.mpr hdet
  calc
    1 + (1 - A) * (1 + A)⁻¹
        = (1 + A) * (1 + A)⁻¹ + (1 - A) * (1 + A)⁻¹ := by
            rw [Matrix.mul_nonsing_inv _ hunit]
    _ = ((1 + A) + (1 - A)) * (1 + A)⁻¹ := by rw [← add_mul]
    _ = ((2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) * (1 + A)⁻¹ := by
          congr 1; rw [two_smul]; abel
    _ = (2 : ℝ) • (1 + A)⁻¹ := by rw [smul_mul_assoc, one_mul]

/-- `1 - matCayley A = (2 : ℝ) • (A * (1 + A)⁻¹)` when `det (1 + A) ≠ 0`. -/
theorem one_sub_matCayley_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hdet : (1 + A).det ≠ 0) :
    1 - matCayley A = (2 : ℝ) • (A * (1 + A)⁻¹) := by
  have hunit : IsUnit (1 + A).det := isUnit_iff_ne_zero.mpr hdet
  calc
    1 - (1 - A) * (1 + A)⁻¹
        = (1 + A) * (1 + A)⁻¹ - (1 - A) * (1 + A)⁻¹ := by
            rw [Matrix.mul_nonsing_inv _ hunit]
    _ = ((1 + A) - (1 - A)) * (1 + A)⁻¹ := by rw [← sub_mul]
    _ = ((2 : ℝ) • A) * (1 + A)⁻¹ := by
          congr 1; rw [two_smul]; abel
    _ = (2 : ℝ) • (A * (1 + A)⁻¹) := by rw [smul_mul_assoc]

/-- For `A ∈ so(J)` (`Aᵀ J + J A = 0`) with `det (1 + A) ≠ 0`, `matCayley A ∈ SO(J)` and
`det (1 + matCayley A) ≠ 0`. -/
theorem matCayley_mem_SO {n : ℕ} {J A : Matrix (Fin n) (Fin n) ℝ}
    (hJdet : J.det ≠ 0) (hA : IsSkewMetric J A) (hdet : (1 + A).det ≠ 0) :
    IsSpecialOrthogonalMetric J (matCayley A) ∧ (1 + matCayley A).det ≠ 0 := by
  have hunit : IsUnit (1 + A).det := isUnit_iff_ne_zero.mpr hdet
  have hAJ : Aᵀ * J = -(J * A) := eq_neg_of_add_eq_zero_left hA
  have h_intertwine : (1 - A)ᵀ * J = J * (1 + A) := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, sub_mul, one_mul, hAJ, mul_add, mul_one,
      sub_eq_add_neg, neg_neg]
  have h_intertwine_plus : (1 + A)ᵀ * J = J * (1 - A) := by
    rw [Matrix.transpose_add, Matrix.transpose_one, add_mul, one_mul, hAJ, mul_sub, mul_one,
      sub_eq_add_neg]
  have hU_mul : matCayley A * (1 + A) = 1 - A := by
    rw [matCayley, mul_assoc, Matrix.nonsing_inv_mul _ hunit, mul_one]
  have h_orth : IsOrthogonalMetric J (matCayley A) := by
    have hconj : (1 + A)ᵀ * ((matCayley A)ᵀ * J * matCayley A) * (1 + A) =
        (1 + A)ᵀ * J * (1 + A) := by
      calc
        (1 + A)ᵀ * ((matCayley A)ᵀ * J * matCayley A) * (1 + A)
            = (matCayley A * (1 + A))ᵀ * J * (matCayley A * (1 + A)) := by
                rw [Matrix.transpose_mul]; noncomm_ring
        _ = (1 - A)ᵀ * J * (1 - A) := by rw [hU_mul]
        _ = J * ((1 + A) * (1 - A)) := by rw [h_intertwine, mul_assoc]
        _ = (J * (1 - A)) * (1 + A) := by rw [one_add_comm_one_sub_mat]; noncomm_ring
        _ = (1 + A)ᵀ * J * (1 + A) := by rw [← h_intertwine_plus]
    have hunit_t : IsUnit (1 + A)ᵀ.det := by
      rw [Matrix.det_transpose]; exact hunit
    calc
      (matCayley A)ᵀ * J * matCayley A
          = ((1 + A)ᵀ⁻¹ * (1 + A)ᵀ) * ((matCayley A)ᵀ * J * matCayley A) *
              ((1 + A) * (1 + A)⁻¹) := by
              rw [Matrix.nonsing_inv_mul _ hunit_t, Matrix.mul_nonsing_inv _ hunit, one_mul, mul_one]
      _ = (1 + A)ᵀ⁻¹ * ((1 + A)ᵀ * ((matCayley A)ᵀ * J * matCayley A) * (1 + A)) *
            (1 + A)⁻¹ := by noncomm_ring
      _ = (1 + A)ᵀ⁻¹ * ((1 + A)ᵀ * J * (1 + A)) * (1 + A)⁻¹ := by rw [hconj]
      _ = ((1 + A)ᵀ⁻¹ * (1 + A)ᵀ) * J * ((1 + A) * (1 + A)⁻¹) := by noncomm_ring
      _ = J := by
            rw [Matrix.nonsing_inv_mul _ hunit_t, Matrix.mul_nonsing_inv _ hunit, one_mul, mul_one]
  have hdet_eq : (1 - A).det = (1 + A).det := by
    have hd := congrArg Matrix.det h_intertwine
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_mul, mul_comm J.det] at hd
    exact mul_right_cancel₀ hJdet hd
  have hU_det : (matCayley A).det = 1 := by
    rw [matCayley, Matrix.det_mul, hdet_eq, Matrix.det_nonsing_inv, Ring.inverse_eq_inv,
      mul_inv_cancel₀ hdet]
  have h1pU_det : (1 + matCayley A).det ≠ 0 := by
    rw [one_add_matCayley_eq hdet, Matrix.det_smul, Fintype.card_fin, Matrix.det_nonsing_inv,
      Ring.inverse_eq_inv]
    exact mul_ne_zero (pow_ne_zero n (by norm_num)) (inv_ne_zero hdet)
  exact ⟨⟨h_orth, hU_det⟩, h1pU_det⟩

/-- Converse Cayley bijection on the Bruhat big cell `{U ∈ O(J) | det(1 + U) ≠ 0}`:
`A := matCayley U` lies in `so(J)`, has `det(1 + A) ≠ 0`, `matCayley A = U`, and forces
`U.det = 1` (`U ∈ SO(J)`). -/
theorem inv_matCayley_mem_so_and_bijective {n : ℕ} {J U : Matrix (Fin n) (Fin n) ℝ}
    (hJdet : J.det ≠ 0) (hU : IsOrthogonalMetric J U) (hdet : (1 + U).det ≠ 0) :
    let A := matCayley U
    IsSkewMetric J A ∧ (1 + A).det ≠ 0 ∧ matCayley A = U ∧ U.det = 1 := by
  intro A
  have hunit : IsUnit (1 + U).det := isUnit_iff_ne_zero.mpr hdet
  have hunit_t : IsUnit (1 + U)ᵀ.det := by
    rw [Matrix.det_transpose]; exact hunit
  have hA_mul : A * (1 + U) = 1 - U := by
    dsimp [A]
    rw [matCayley, mul_assoc, Matrix.nonsing_inv_mul _ hunit, mul_one]
  have h_skew_conj : (1 + U)ᵀ * (Aᵀ * J + J * A) * (1 + U) = 0 := by
    calc
      (1 + U)ᵀ * (Aᵀ * J + J * A) * (1 + U)
          = (A * (1 + U))ᵀ * J * (1 + U) + (1 + U)ᵀ * J * (A * (1 + U)) := by
              rw [Matrix.transpose_mul]; noncomm_ring
      _ = (1 - U)ᵀ * J * (1 + U) + (1 + U)ᵀ * J * (1 - U) := by rw [hA_mul]
      _ = (2 : ℝ) • J - (2 : ℝ) • (Uᵀ * J * U) := by
            rw [Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_one, two_smul,
              two_smul]
            noncomm_ring
      _ = 0 := by rw [hU, sub_self]
  have h_skew : IsSkewMetric J A := by
    calc
      Aᵀ * J + J * A
          = ((1 + U)ᵀ⁻¹ * (1 + U)ᵀ) * (Aᵀ * J + J * A) * ((1 + U) * (1 + U)⁻¹) := by
              rw [Matrix.nonsing_inv_mul _ hunit_t, Matrix.mul_nonsing_inv _ hunit, one_mul, mul_one]
      _ = (1 + U)ᵀ⁻¹ * ((1 + U)ᵀ * (Aᵀ * J + J * A) * (1 + U)) * (1 + U)⁻¹ := by
            noncomm_ring
      _ = 0 := by rw [h_skew_conj, mul_zero, zero_mul]
  have h1pA_det : (1 + A).det ≠ 0 := by
    rw [show 1 + A = (2 : ℝ) • (1 + U)⁻¹ from one_add_matCayley_eq hdet]
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
    exact mul_ne_zero (pow_ne_zero n (by norm_num)) (inv_ne_zero hdet)
  have h_involution : matCayley A = U := by
    have h1pA_eq : 1 + A = (2 : ℝ) • (1 + U)⁻¹ := one_add_matCayley_eq hdet
    have h1mA_eq : 1 - A = (2 : ℝ) • (U * (1 + U)⁻¹) := one_sub_matCayley_eq hdet
    have h_inv_1pA : (1 + A)⁻¹ = (1 / 2 : ℝ) • (1 + U) := by
      apply Matrix.inv_eq_right_inv
      rw [h1pA_eq, smul_mul_assoc, mul_smul_comm, smul_smul, Matrix.nonsing_inv_mul _ hunit]
      norm_num
    rw [matCayley, h1mA_eq, h_inv_1pA, smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [mul_assoc, Matrix.nonsing_inv_mul _ hunit, mul_one]
    norm_num
  have hU_det : U.det = 1 := by
    rw [← h_involution]
    exact (matCayley_mem_SO hJdet h_skew h1pA_det).1.2
  exact ⟨h_skew, h1pA_det, h_involution, hU_det⟩

/-- Exact Bruhat/Cayley horizon characterization: `det (1 + U) = 0` iff `U` has a `-1`
eigenvector `U *ᵥ v = -v` (`v ≠ 0`). -/
theorem bruhat_horizon_det_eq_zero_iff {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) :
    (1 + U).det = 0 ↔ ∃ v : Fin n → ℝ, v ≠ 0 ∧ U *ᵥ v = -v := by
  rw [Matrix.exists_mulVec_eq_zero_iff.symm]
  constructor
  · rintro ⟨v, hv0, hv⟩
    refine ⟨v, hv0, ?_⟩
    have hadd : v + U *ᵥ v = 0 := by
      simpa [Matrix.add_mulVec, Matrix.one_mulVec] using hv
    exact eq_neg_of_add_eq_zero_right hadd
  · rintro ⟨v, hv0, hv⟩
    refine ⟨v, hv0, ?_⟩
    have hadd : v + U *ᵥ v = 0 := by
      rw [hv, add_neg_cancel]
    simpa [Matrix.add_mulVec, Matrix.one_mulVec] using hadd

/-- Non-commutativity witness for `matCayley` (`T16`). -/
theorem matCayley_noncommutative_witness :
    let E01 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.single 0 1 1 - Matrix.single 1 0 1
    let E12 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.single 1 2 1 - Matrix.single 2 1 1
    let U1 : Matrix (Fin 3) (Fin 3) ℝ := matCayley E01
    let U2 : Matrix (Fin 3) (Fin 3) ℝ := matCayley E12
    U1 * U2 ≠ U2 * U1 := by
  intro E01 E12 U1 U2 hcomm
  dsimp only [U1, U2] at hcomm
  let inv1 : Matrix (Fin 3) (Fin 3) ℝ :=
    1 - (1 / 2 : ℝ) • E01 - (1 / 2 : ℝ) • (Matrix.single 0 0 1 + Matrix.single 1 1 1)
  let inv2 : Matrix (Fin 3) (Fin 3) ℝ :=
    1 - (1 / 2 : ℝ) • E12 - (1 / 2 : ℝ) • (Matrix.single 1 1 1 + Matrix.single 2 2 1)
  have hinv1 : (1 + E01) * inv1 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [E01, inv1, Matrix.mul_apply, Fin.sum_univ_three, Matrix.single_apply, Matrix.one_apply] <;>
      norm_num
  have hinv2 : (1 + E12) * inv2 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [E12, inv2, Matrix.mul_apply, Fin.sum_univ_three, Matrix.single_apply, Matrix.one_apply] <;>
      norm_num
  have hi1 : (1 + E01)⁻¹ = inv1 := Matrix.inv_eq_right_inv hinv1
  have hi2 : (1 + E12)⁻¹ = inv2 := Matrix.inv_eq_right_inv hinv2
  have h02 := congrFun (congrFun hcomm 0) 2
  simp only [matCayley, hi1, hi2] at h02
  revert h02
  simp [E01, E12, inv1, inv2, Matrix.mul_apply, Fin.sum_univ_three, Matrix.single_apply,
    Matrix.one_apply]
  norm_num

/-- Existential `Matrix (Fin 3) (Fin 3) ℝ` non-commutativity witness from `matCayley` (`T16`). -/
theorem mat3_cayley_noncommutative_exists :
    ∃ A B : Matrix (Fin 3) (Fin 3) ℝ, A * B ≠ B * A :=
  ⟨_, _, matCayley_noncommutative_witness⟩

end MatrixCayleyBruhat

/-! ## Section 4: Exact `dim ≥ 4` vs `dim ≥ 6` (`Cl55`) Spin vs `SO₀` Obstruction -/

section DimFourAndSixObstruction

/-- Helper: contracting an element of `Set.range (CliffordAlgebra.ι Q)` twice in `ExteriorAlgebra`
yields zero. -/
private lemma contractLeft_twice_equivExterior_eq_zero_of_mem_range_ι
    {M : Type*} [AddCommGroup M] [Module ℝ M] (Q : QuadraticForm ℝ M)
    (f g : M →ₗ[ℝ] ℝ) {z : CliffordAlgebra Q}
    (hz : z ∈ Set.range (CliffordAlgebra.ι Q)) :
    CliffordAlgebra.contractLeft g
      (CliffordAlgebra.contractLeft f (CliffordAlgebra.equivExterior Q z)) = 0 := by
  rcases hz with ⟨v, rfl⟩
  change CliffordAlgebra.contractLeft g
      (CliffordAlgebra.contractLeft f
        (CliffordAlgebra.changeForm CliffordAlgebra.changeForm.associated_neg_proof
          (CliffordAlgebra.ι Q v))) = 0
  rw [CliffordAlgebra.changeForm_ι, CliffordAlgebra.contractLeft_ι,
    CliffordAlgebra.contractLeft_algebraMap]

/-- Helper: `equivExterior Q (ι Q x * w)` equals `ExteriorAlgebra.ι ℝ x * equivExterior Q w`
when `x` is orthogonal to every generator appearing in `w`. -/
private lemma equivExterior_ι_mul_of_contract_zero
    {M : Type*} [AddCommGroup M] [Module ℝ M] (Q : QuadraticForm ℝ M)
    (x : M) (w : CliffordAlgebra Q)
    (hc : CliffordAlgebra.contractLeft (QuadraticMap.associated (R := ℝ) (-Q) x)
      (CliffordAlgebra.equivExterior Q w) = 0) :
    CliffordAlgebra.equivExterior Q (CliffordAlgebra.ι Q x * w) =
      ExteriorAlgebra.ι ℝ x * CliffordAlgebra.equivExterior Q w := by
  change CliffordAlgebra.changeForm CliffordAlgebra.changeForm.associated_neg_proof
      (CliffordAlgebra.ι Q x * w) = _
  rw [CliffordAlgebra.changeForm_ι_mul]
  change ExteriorAlgebra.ι ℝ x * CliffordAlgebra.equivExterior Q w -
    CliffordAlgebra.contractLeft (QuadraticMap.associated (R := ℝ) (-Q) x)
      (CliffordAlgebra.equivExterior Q w) = _
  rw [hc, sub_zero]

private lemma associated_neg_eq_zero_of_isOrtho
    {M : Type*} [AddCommGroup M] [Module ℝ M] (Q : QuadraticForm ℝ M)
    {x y : M} (hxy : Q.IsOrtho x y) :
    QuadraticMap.associated (R := ℝ) (-Q) x y = 0 := by
  rw [QuadraticMap.associated_apply]
  have hq := QuadraticMap.isOrtho_def.mp hxy
  simp [hq]

private lemma equivExterior_ι_mul_ι_of_isOrtho
    {M : Type*} [AddCommGroup M] [Module ℝ M] (Q : QuadraticForm ℝ M)
    {x y : M} (hxy : Q.IsOrtho x y) :
    CliffordAlgebra.equivExterior Q (CliffordAlgebra.ι Q x * CliffordAlgebra.ι Q y) =
      ExteriorAlgebra.ι ℝ x * ExteriorAlgebra.ι ℝ y := by
  rw [equivExterior_ι_mul_of_contract_zero Q x (CliffordAlgebra.ι Q y)]
  · congr 1
    change CliffordAlgebra.changeForm CliffordAlgebra.changeForm.associated_neg_proof
      (CliffordAlgebra.ι Q y) = _
    exact CliffordAlgebra.changeForm_ι _ y
  · change CliffordAlgebra.contractLeft (QuadraticMap.associated (R := ℝ) (-Q) x)
      (CliffordAlgebra.changeForm CliffordAlgebra.changeForm.associated_neg_proof
        (CliffordAlgebra.ι Q y)) = 0
    rw [CliffordAlgebra.changeForm_ι, CliffordAlgebra.contractLeft_ι,
      associated_neg_eq_zero_of_isOrtho Q hxy, map_zero]

private lemma equivExterior_ι_mul_prod_of_isOrtho
    {M : Type*} [AddCommGroup M] [Module ℝ M] (Q : QuadraticForm ℝ M)
    {x : M} {w : CliffordAlgebra Q} {we : ExteriorAlgebra ℝ M}
    (hw : CliffordAlgebra.equivExterior Q w = we)
    (hc : CliffordAlgebra.contractLeft (QuadraticMap.associated (R := ℝ) (-Q) x) we = 0) :
    CliffordAlgebra.equivExterior Q (CliffordAlgebra.ι Q x * w) =
      ExteriorAlgebra.ι ℝ x * we := by
  rw [equivExterior_ι_mul_of_contract_zero Q x w (by rw [hw]; exact hc), hw]

private lemma ortho_bivector_comm
    {M : Type*} [AddCommGroup M] [Module ℝ M] (Q : QuadraticForm ℝ M)
    {a₁ a₂ b₁ b₂ : M}
    (h11 : Q.IsOrtho a₁ b₁) (h12 : Q.IsOrtho a₁ b₂)
    (h21 : Q.IsOrtho a₂ b₁) (h22 : Q.IsOrtho a₂ b₂) :
    (CliffordAlgebra.ι Q a₁ * CliffordAlgebra.ι Q a₂) *
      (CliffordAlgebra.ι Q b₁ * CliffordAlgebra.ι Q b₂) =
    (CliffordAlgebra.ι Q b₁ * CliffordAlgebra.ι Q b₂) *
      (CliffordAlgebra.ι Q a₁ * CliffordAlgebra.ι Q a₂) := by
  have c11 := CliffordAlgebra.ι_mul_ι_comm_of_isOrtho h11
  have c12 := CliffordAlgebra.ι_mul_ι_comm_of_isOrtho h12
  have c21 := CliffordAlgebra.ι_mul_ι_comm_of_isOrtho h21
  have c22 := CliffordAlgebra.ι_mul_ι_comm_of_isOrtho h22
  calc
    (CliffordAlgebra.ι Q a₁ * CliffordAlgebra.ι Q a₂) *
        (CliffordAlgebra.ι Q b₁ * CliffordAlgebra.ι Q b₂)
        = CliffordAlgebra.ι Q a₁ * (CliffordAlgebra.ι Q a₂ * CliffordAlgebra.ι Q b₁) *
            CliffordAlgebra.ι Q b₂ := by noncomm_ring
    _ = -(CliffordAlgebra.ι Q a₁ * CliffordAlgebra.ι Q b₁ *
            (CliffordAlgebra.ι Q a₂ * CliffordAlgebra.ι Q b₂)) := by
          rw [c21]; noncomm_ring
    _ = -((-(CliffordAlgebra.ι Q b₁ * CliffordAlgebra.ι Q a₁)) *
            (-(CliffordAlgebra.ι Q b₂ * CliffordAlgebra.ι Q a₂))) := by
          rw [c11, c22]
    _ = -(CliffordAlgebra.ι Q b₁ * (CliffordAlgebra.ι Q a₁ * CliffordAlgebra.ι Q b₂) *
            CliffordAlgebra.ι Q a₂) := by noncomm_ring
    _ = (CliffordAlgebra.ι Q b₁ * CliffordAlgebra.ι Q b₂) *
          (CliffordAlgebra.ι Q a₁ * CliffordAlgebra.ι Q a₂) := by
          rw [c12]; noncomm_ring

private lemma ortho_bivector_comm_third
    {M : Type*} [AddCommGroup M] [Module ℝ M] (Q : QuadraticForm ℝ M)
    {c a b : M} (hca : Q.IsOrtho c a) (hcb : Q.IsOrtho c b) :
    CliffordAlgebra.ι Q c * (CliffordAlgebra.ι Q a * CliffordAlgebra.ι Q b) =
      (CliffordAlgebra.ι Q a * CliffordAlgebra.ι Q b) * CliffordAlgebra.ι Q c := by
  have cca := CliffordAlgebra.ι_mul_ι_comm_of_isOrtho hca
  have ccb := CliffordAlgebra.ι_mul_ι_comm_of_isOrtho hcb
  calc
    CliffordAlgebra.ι Q c * (CliffordAlgebra.ι Q a * CliffordAlgebra.ι Q b)
        = (CliffordAlgebra.ι Q c * CliffordAlgebra.ι Q a) * CliffordAlgebra.ι Q b := by
            noncomm_ring
    _ = -(CliffordAlgebra.ι Q a * (CliffordAlgebra.ι Q c * CliffordAlgebra.ι Q b)) := by
          rw [cca]; noncomm_ring
    _ = (CliffordAlgebra.ι Q a * CliffordAlgebra.ι Q b) * CliffordAlgebra.ι Q c := by
          rw [ccb]; noncomm_ring

private lemma ortho_bivector_mul_first
    {M : Type*} [AddCommGroup M] [Module ℝ M] (Q : QuadraticForm ℝ M)
    {a b : M} (hab : Q.IsOrtho a b) (ha : Q a = 1) :
    (CliffordAlgebra.ι Q a * CliffordAlgebra.ι Q b) * CliffordAlgebra.ι Q a =
      -CliffordAlgebra.ι Q b ∧
    CliffordAlgebra.ι Q a * (CliffordAlgebra.ι Q a * CliffordAlgebra.ι Q b) =
      -((CliffordAlgebra.ι Q a * CliffordAlgebra.ι Q b) * CliffordAlgebra.ι Q a) := by
  have ha_sq : CliffordAlgebra.ι Q a * CliffordAlgebra.ι Q a = 1 := by
    rw [CliffordAlgebra.ι_sq_scalar, ha, map_one]
  have cba := CliffordAlgebra.ι_mul_ι_comm_of_isOrtho hab.symm
  have h1 : (CliffordAlgebra.ι Q a * CliffordAlgebra.ι Q b) * CliffordAlgebra.ι Q a =
      -CliffordAlgebra.ι Q b := by
    calc
      (CliffordAlgebra.ι Q a * CliffordAlgebra.ι Q b) * CliffordAlgebra.ι Q a
          = CliffordAlgebra.ι Q a * (CliffordAlgebra.ι Q b * CliffordAlgebra.ι Q a) := by
              noncomm_ring
      _ = -(CliffordAlgebra.ι Q a * CliffordAlgebra.ι Q a * CliffordAlgebra.ι Q b) := by
            rw [cba]; noncomm_ring
      _ = -CliffordAlgebra.ι Q b := by rw [ha_sq, one_mul]
  have h2 : CliffordAlgebra.ι Q a * (CliffordAlgebra.ι Q a * CliffordAlgebra.ι Q b) =
      -((CliffordAlgebra.ι Q a * CliffordAlgebra.ι Q b) * CliffordAlgebra.ι Q a) := by
    rw [h1, neg_neg, ← mul_assoc, ha_sq, one_mul]
  exact ⟨h1, h2⟩

private lemma realQuad_basis_sq {p : ℕ} (i : Fin p) :
    realQuad p 0 (Pi.single i (1 : ℝ), Fin.elim0) = 1 := by
  dsimp only [realQuad, posQuad]
  simp only [QuadraticMap.prod_apply, neg_apply, QuadraticMap.pi_apply, QuadraticMap.sq_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hk; simp [hk]
  · intro h; exact absurd (Finset.mem_univ i) h

private lemma realQuad_basis_isOrtho {p : ℕ} {i j : Fin p} (hij : i ≠ j) :
    (realQuad p 0).IsOrtho (Pi.single i (1 : ℝ), Fin.elim0) (Pi.single j (1 : ℝ), Fin.elim0) := by
  rw [QuadraticMap.isOrtho_def]
  dsimp only [realQuad, posQuad]
  simp only [QuadraticMap.prod_apply, neg_apply, QuadraticMap.pi_apply, QuadraticMap.sq_apply,
    Prod.fst_add, Pi.add_apply, Finset.univ_eq_empty, Finset.sum_empty, neg_zero, add_zero]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hi : k = i
  · subst hi; simp [hij]
  · simp [hi]

private lemma contractLeft_ι_eq_zero {M : Type*} [AddCommGroup M] [Module ℝ M]
    (f : M →ₗ[ℝ] ℝ) {a : M} (ha : f a = 0) :
    CliffordAlgebra.contractLeft f (ExteriorAlgebra.ι ℝ a) = 0 := by
  rw [CliffordAlgebra.contractLeft_ι, ha, map_zero]

private lemma contractLeft_ι_mul_of_eq_zero {M : Type*} [AddCommGroup M] [Module ℝ M]
    (f : M →ₗ[ℝ] ℝ) {a : M} (ha : f a = 0) (x : ExteriorAlgebra ℝ M) :
    CliffordAlgebra.contractLeft f (ExteriorAlgebra.ι ℝ a * x) =
      -(ExteriorAlgebra.ι ℝ a * CliffordAlgebra.contractLeft f x) := by
  rw [CliffordAlgebra.contractLeft_ι_mul, ha, zero_smul, zero_sub]

private lemma contractLeft_ι_mul_of_eq_one {M : Type*} [AddCommGroup M] [Module ℝ M]
    (f : M →ₗ[ℝ] ℝ) {a : M} (ha : f a = 1) (x : ExteriorAlgebra ℝ M) :
    CliffordAlgebra.contractLeft f (ExteriorAlgebra.ι ℝ a * x) =
      x - ExteriorAlgebra.ι ℝ a * CliffordAlgebra.contractLeft f x := by
  rw [CliffordAlgebra.contractLeft_ι_mul, ha, one_smul]

/-- **Dimension 4 (`ClPQ 4 0`) Non-Simple Bivector Resolution**:
For `B₄ = ι e₀ * ι e₁ + ι e₂ * ι e₃` in `ClPQ 4 0`:
1. `B₄ ∈ BivectorSubmodule (realQuad 4 0)` and `IsUnit (1 + B₄)`.
2. `(1 + B₄)` itself is **NOT** in `lipschitzGroup (realQuad 4 0)` because
   `(1 + B₄) * ι e₀ * (1 + B₄)⁻¹ ∉ Set.range ι` (nonzero grade-3 component), so
   `1 + B₄ ∉ lipschitzGroup (realQuad 4 0)`.
3. The Cayley–Hestenes rotor `cayleyRotor (realQuad 4 0) B₄` acquires a nonzero grade-4
   component `(4/5) • (u * v)`, YET factors as `(1/5) • (1 - 2 ι e₀ * ι e₁) * (1 - 2 ι e₂ * ι e₃)`,
   so in `dim = 4`, `cayleyRotor B₄ ∈ spinGroup (realQuad 4 0)` and
   `cayleyRotor B₄ * ι e₀ * cayleyRotor (-B₄) = (-3/5) • ι e₀ + (4/5) • ι e₁ ∈ Set.range ι`. -/
theorem dim4_nonSimple_bivector_vs_cayleyRotor :
    let Q4 := realQuad 4 0
    let e : Fin 4 → (Fin 4 → ℝ) × (Fin 0 → ℝ) :=
      fun i => (Pi.single i (1 : ℝ), Fin.elim0)
    let u : ClPQ 4 0 := CliffordAlgebra.ι Q4 (e 0) * CliffordAlgebra.ι Q4 (e 1)
    let v : ClPQ 4 0 := CliffordAlgebra.ι Q4 (e 2) * CliffordAlgebra.ι Q4 (e 3)
    let B4 : ClPQ 4 0 := u + v
    B4 ∈ BivectorSubmodule Q4 ∧
    IsUnit (1 + B4) ∧
    (∀ inv4 : ClPQ 4 0, (1 + B4) * inv4 = 1 →
      (1 + B4) * CliffordAlgebra.ι Q4 (e 0) * inv4 ∉ Set.range (CliffordAlgebra.ι Q4)) ∧
    cayleyRotor Q4 B4 = (1 / 5 : ℝ) • ((1 - (2 : ℝ) • u) * (1 - (2 : ℝ) • v)) ∧
    cayleyRotor Q4 B4 ∈ spinGroup Q4 ∧
    cayleyRotor Q4 B4 * CliffordAlgebra.ι Q4 (e 0) * cayleyRotor Q4 (-B4) =
      (-3 / 5 : ℝ) • CliffordAlgebra.ι Q4 (e 0) + (4 / 5 : ℝ) • CliffordAlgebra.ι Q4 (e 1) := by
  intro Q4 e u v B4
  have h2_eq : ∀ x : ClPQ 4 0, (2 : ℝ) • x = 2 * x := fun x => by rw [Algebra.smul_def, map_ofNat]
  have h3_eq : ∀ x : ClPQ 4 0, (3 : ℝ) • x = 3 * x := fun x => by rw [Algebra.smul_def, map_ofNat]
  have h4_eq : ∀ x : ClPQ 4 0, (4 : ℝ) • x = 4 * x := fun x => by rw [Algebra.smul_def, map_ofNat]
  have h6_eq : ∀ x : ClPQ 4 0, (6 : ℝ) • x = 6 * x := fun x => by rw [Algebra.smul_def, map_ofNat]
  have hQ_e : ∀ i : Fin 4, Q4 (e i) = 1 := fun i => realQuad_basis_sq i
  have he_sq : ∀ i : Fin 4, CliffordAlgebra.ι Q4 (e i) * CliffordAlgebra.ι Q4 (e i) = 1 := by
    intro i
    rw [CliffordAlgebra.ι_sq_scalar, hQ_e i, map_one]
  have h_ortho : ∀ i j : Fin 4, i ≠ j → Q4.IsOrtho (e i) (e j) :=
    fun i j hij => realQuad_basis_isOrtho hij
  have hu_mem : u ∈ BivectorSubmodule Q4 := by
    simpa using simple_ortho_bivector_mem Q4 (e 0) (e 1) (h_ortho 0 1 (by decide)) 1
  have hv_mem : v ∈ BivectorSubmodule Q4 := by
    simpa using simple_ortho_bivector_mem Q4 (e 2) (e 3) (h_ortho 2 3 (by decide)) 1
  have hB4_mem : B4 ∈ BivectorSubmodule Q4 := Submodule.add_mem _ hu_mem hv_mem
  have hu_sq : u * u = -1 := by
    have hs := simple_ortho_bivector_sq Q4 (e 0) (e 1) (h_ortho 0 1 (by decide)) 1
    simp only [one_smul, hQ_e, one_pow, mul_one, map_neg, map_one] at hs
    exact hs
  have hv_sq : v * v = -1 := by
    have hs := simple_ortho_bivector_sq Q4 (e 2) (e 3) (h_ortho 2 3 (by decide)) 1
    simp only [one_smul, hQ_e, one_pow, mul_one, map_neg, map_one] at hs
    exact hs
  have huv_comm : u * v = v * u :=
    ortho_bivector_comm Q4 (h_ortho 0 2 (by decide)) (h_ortho 0 3 (by decide))
      (h_ortho 1 2 (by decide)) (h_ortho 1 3 (by decide))
  let invB4 : ClPQ 4 0 := (1 / 5 : ℝ) • (3 - u - v + (2 : ℝ) • (u * v))
  have hm1_4 : (-1 : ClPQ 4 0) = (-1 : ℝ) • (1 : ClPQ 4 0) := (neg_one_smul ℝ 1).symm
  have h3_def : (3 : ClPQ 4 0) = (3 : ℝ) • (1 : ClPQ 4 0) := by
    rw [Algebra.smul_def, mul_one, map_ofNat]
  have h5_def : (5 : ClPQ 4 0) = (5 : ℝ) • (1 : ClPQ 4 0) := by
    rw [Algebra.smul_def, mul_one, map_ofNat]
  have hvuv : v * (u * v) = -u := by
    rw [← mul_assoc, ← huv_comm, mul_assoc, hv_sq, mul_neg, mul_one]
  have huuv : u * (u * v) = -v := by
    rw [← mul_assoc, hu_sq, neg_mul, one_mul]
  have h1pB4_mul_core : (1 + (u + v)) * (3 - u - v + (2 : ℝ) • (u * v)) = 5 := by
    rw [h3_def, h5_def]
    simp only [add_mul, mul_add, mul_sub, one_mul, mul_one,
      mul_smul_comm, smul_add, hu_sq, hv_sq, ← huv_comm, huuv, hvuv, hm1_4]
    module
  have hprod_B4 : (1 + B4) * invB4 = 1 := by
    dsimp [B4, invB4]
    rw [mul_smul_comm, h1pB4_mul_core,
      show (5 : ClPQ 4 0) = algebraMap ℝ _ 5 from (map_ofNat _ 5).symm,
      Algebra.smul_def, ← map_mul]
    norm_num
  have h1pB4_mul_core' : (3 - u - v + (2 : ℝ) • (u * v)) * (1 + (u + v)) = 5 := by
    have uvw : (u * v) * u = -v := by
      rw [mul_assoc, ← huv_comm, ← mul_assoc, hu_sq, neg_mul, one_mul]
    have uvv : (u * v) * v = -u := by
      rw [mul_assoc, hv_sq, mul_neg, mul_one]
    have hvu_comm : v * u = u * v := huv_comm.symm
    rw [h3_def, h5_def]
    simp only [add_mul, mul_add, sub_mul, one_mul, mul_one,
      smul_mul_assoc, uvw, uvv, hu_sq, hv_sq, hvu_comm, hm1_4]
    module
  have hprod_B4' : invB4 * (1 + B4) = 1 := by
    dsimp [B4, invB4]
    rw [smul_mul_assoc, h1pB4_mul_core',
      show (5 : ClPQ 4 0) = algebraMap ℝ _ 5 from (map_ofNat _ 5).symm,
      Algebra.smul_def, ← map_mul]
    norm_num
  have hunitB4 : IsUnit (1 + B4) := ⟨⟨1 + B4, invB4, hprod_B4, hprod_B4'⟩, rfl⟩
  have hinv_eq : ∀ inv4 : ClPQ 4 0, (1 + B4) * inv4 = 1 → inv4 = invB4 := by
    intro inv4 h
    calc
      inv4 = (invB4 * (1 + B4)) * inv4 := by rw [hprod_B4', one_mul]
      _ = invB4 * ((1 + B4) * inv4) := mul_assoc _ _ _
      _ = invB4 := by rw [h, mul_one]
  obtain ⟨hue0, hu_e0⟩ := ortho_bivector_mul_first Q4 (h_ortho 0 1 (by decide)) (hQ_e 0)
  have hv_e0 : CliffordAlgebra.ι Q4 (e 0) * v = v * CliffordAlgebra.ι Q4 (e 0) :=
    ortho_bivector_comm_third Q4 (h_ortho 0 2 (by decide)) (h_ortho 0 3 (by decide))
  have hR_factor : cayleyRotor Q4 B4 = (1 / 5 : ℝ) • ((1 - (2 : ℝ) • u) * (1 - (2 : ℝ) • v)) := by
    have hinv_val : Ring.inverse (1 + B4) = invB4 := by
      calc
        Ring.inverse (1 + B4) = (invB4 * (1 + B4)) * Ring.inverse (1 + B4) := by
          rw [hprod_B4', one_mul]
        _ = invB4 * ((1 + B4) * Ring.inverse (1 + B4)) := mul_assoc _ _ _
        _ = invB4 := by rw [Ring.mul_inverse_cancel _ hunitB4, mul_one]
    rw [cayleyRotor, hinv_val]
    dsimp [invB4]
    rw [mul_smul_comm]
    congr 1
    dsimp [B4]
    rw [h3_def]
    simp only [sub_mul, mul_sub, add_mul, mul_add, one_mul, mul_one,
      smul_mul_assoc, mul_smul_comm, smul_add, smul_sub, hu_sq, hv_sq, ← huv_comm, huuv, hvuv, hm1_4]
    module
  refine ⟨hB4_mem, hunitB4, ?_, hR_factor, ?_, ?_⟩
  · intro inv4 hinv4 hrng
    rw [hinv_eq inv4 hinv4] at hrng
    have huv_e0 : CliffordAlgebra.ι Q4 (e 0) * (u * v) = -((u * v) * CliffordAlgebra.ι Q4 (e 0)) := by
      rw [← mul_assoc, hu_e0, neg_mul, mul_assoc, hv_e0, ← mul_assoc]
    have hcomm_inv : CliffordAlgebra.ι Q4 (e 0) * (3 - u - v + (2 : ℝ) • (u * v)) =
        (3 + u - v - (2 : ℝ) • (u * v)) * CliffordAlgebra.ι Q4 (e 0) := by
      change CliffordAlgebra.ι Q4 (e 0) * u = -(u * CliffordAlgebra.ι Q4 (e 0)) at hu_e0
      rw [h3_def]
      simp only [mul_add, mul_sub, add_mul, sub_mul, mul_smul_comm, smul_mul_assoc,
        one_mul, mul_one, hu_e0, hv_e0, huv_e0]
      module
    have hprod_left : (1 + (u + v)) * (3 + u - v - (2 : ℝ) • (u * v)) =
        3 + (6 : ℝ) • u + (4 : ℝ) • v - (2 : ℝ) • (u * v) := by
      rw [h3_def]
      simp only [add_mul, mul_add, mul_sub, one_mul, mul_one,
        mul_smul_comm, smul_add, hu_sq, hv_sq, ← huv_comm, huuv, hvuv, hm1_4]
      module
    have hexpand : (1 + B4) * CliffordAlgebra.ι Q4 (e 0) * invB4 =
        (1 / 5 : ℝ) • ((3 : ℝ) • CliffordAlgebra.ι Q4 (e 0) -
          (6 : ℝ) • CliffordAlgebra.ι Q4 (e 1) +
          (4 : ℝ) • (CliffordAlgebra.ι Q4 (e 2) * CliffordAlgebra.ι Q4 (e 3) *
            CliffordAlgebra.ι Q4 (e 0)) +
          (2 : ℝ) • (CliffordAlgebra.ι Q4 (e 1) * CliffordAlgebra.ι Q4 (e 2) *
            CliffordAlgebra.ι Q4 (e 3))) := by
      dsimp [B4, invB4]
      rw [mul_smul_comm, mul_assoc, hcomm_inv, ← mul_assoc, hprod_left]
      have huve0 : (u * v) * CliffordAlgebra.ι Q4 (e 0) =
          -(CliffordAlgebra.ι Q4 (e 1) * CliffordAlgebra.ι Q4 (e 2) * CliffordAlgebra.ι Q4 (e 3)) := by
        calc
          (u * v) * CliffordAlgebra.ι Q4 (e 0) = (u * CliffordAlgebra.ι Q4 (e 0)) * v := by
            rw [mul_assoc, ← hv_e0, ← mul_assoc]
          _ = -(CliffordAlgebra.ι Q4 (e 1) * CliffordAlgebra.ι Q4 (e 2) * CliffordAlgebra.ι Q4 (e 3)) := by
                rw [hue0]; dsimp [v]; rw [neg_mul, mul_assoc]
      have hu_e0_mul : u * CliffordAlgebra.ι Q4 (e 0) = -CliffordAlgebra.ι Q4 (e 1) := hue0
      congr 1
      rw [h3_def]
      simp only [sub_mul, add_mul, smul_mul_assoc, one_mul, huve0, hu_e0_mul, smul_neg]
      dsimp only [v]
      module
    let f0 : ((Fin 4 → ℝ) × (Fin 0 → ℝ)) →ₗ[ℝ] ℝ :=
      { toFun := fun x => x.1 0, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    let f2 : ((Fin 4 → ℝ) × (Fin 0 → ℝ)) →ₗ[ℝ] ℝ :=
      { toFun := fun x => x.1 2, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    let f3 : ((Fin 4 → ℝ) × (Fin 0 → ℝ)) →ₗ[ℝ] ℝ :=
      { toFun := fun x => x.1 3, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have hc_zero := contractLeft_twice_equivExterior_eq_zero_of_mem_range_ι Q4 f2 f3 hrng
    have h_ext230 : CliffordAlgebra.equivExterior Q4
        (CliffordAlgebra.ι Q4 (e 2) * CliffordAlgebra.ι Q4 (e 3) * CliffordAlgebra.ι Q4 (e 0)) =
        ExteriorAlgebra.ι ℝ (e 2) * (ExteriorAlgebra.ι ℝ (e 3) * ExteriorAlgebra.ι ℝ (e 0)) := by
      rw [mul_assoc, equivExterior_ι_mul_of_contract_zero Q4 (e 2)]
      · rw [equivExterior_ι_mul_ι_of_isOrtho Q4 (h_ortho 3 0 (by decide))]
      · rw [equivExterior_ι_mul_ι_of_isOrtho Q4 (h_ortho 3 0 (by decide)),
          CliffordAlgebra.contractLeft_ι_mul,
          associated_neg_eq_zero_of_isOrtho Q4 (h_ortho 2 3 (by decide)), zero_smul, zero_sub,
          CliffordAlgebra.contractLeft_ι,
          associated_neg_eq_zero_of_isOrtho Q4 (h_ortho 2 0 (by decide)), map_zero, mul_zero,
          neg_zero]
    have h_ext123 : CliffordAlgebra.equivExterior Q4
        (CliffordAlgebra.ι Q4 (e 1) * CliffordAlgebra.ι Q4 (e 2) * CliffordAlgebra.ι Q4 (e 3)) =
        ExteriorAlgebra.ι ℝ (e 1) * (ExteriorAlgebra.ι ℝ (e 2) * ExteriorAlgebra.ι ℝ (e 3)) := by
      rw [mul_assoc, equivExterior_ι_mul_of_contract_zero Q4 (e 1)]
      · rw [equivExterior_ι_mul_ι_of_isOrtho Q4 (h_ortho 2 3 (by decide))]
      · rw [equivExterior_ι_mul_ι_of_isOrtho Q4 (h_ortho 2 3 (by decide)),
          CliffordAlgebra.contractLeft_ι_mul,
          associated_neg_eq_zero_of_isOrtho Q4 (h_ortho 1 2 (by decide)), zero_smul, zero_sub,
          CliffordAlgebra.contractLeft_ι,
          associated_neg_eq_zero_of_isOrtho Q4 (h_ortho 1 3 (by decide)), map_zero, mul_zero,
          neg_zero]
    have h_ι_ext : ∀ x, CliffordAlgebra.equivExterior Q4 (CliffordAlgebra.ι Q4 x) =
        ExteriorAlgebra.ι ℝ x := fun x => by
      change CliffordAlgebra.changeForm CliffordAlgebra.changeForm.associated_neg_proof
        (CliffordAlgebra.ι Q4 x) = _
      exact CliffordAlgebra.changeForm_ι _ x
    have hf0 : f0 (e 0) = 1 ∧ f0 (e 1) = 0 ∧ f0 (e 2) = 0 ∧ f0 (e 3) = 0 := by
      simp [f0, e]
    have hf2 : f2 (e 0) = 0 ∧ f2 (e 1) = 0 ∧ f2 (e 2) = 1 ∧ f2 (e 3) = 0 := by
      simp [f2, e]
    have hf3 : f3 (e 0) = 0 ∧ f3 (e 1) = 0 ∧ f3 (e 2) = 0 ∧ f3 (e 3) = 1 := by
      simp [f3, e]
    have hc2_30 : CliffordAlgebra.contractLeft f2
        (ExteriorAlgebra.ι ℝ (e 3) * ExteriorAlgebra.ι ℝ (e 0)) = 0 := by
      rw [contractLeft_ι_mul_of_eq_zero f2 hf2.2.2.2, contractLeft_ι_eq_zero f2 hf2.1,
        mul_zero, neg_zero]
    have hc2_230 : CliffordAlgebra.contractLeft f2
        (ExteriorAlgebra.ι ℝ (e 2) * (ExteriorAlgebra.ι ℝ (e 3) * ExteriorAlgebra.ι ℝ (e 0))) =
        ExteriorAlgebra.ι ℝ (e 3) * ExteriorAlgebra.ι ℝ (e 0) := by
      rw [contractLeft_ι_mul_of_eq_one f2 hf2.2.2.1, hc2_30, mul_zero, sub_zero]
    have hc2_23 : CliffordAlgebra.contractLeft f2
        (ExteriorAlgebra.ι ℝ (e 2) * ExteriorAlgebra.ι ℝ (e 3)) =
        ExteriorAlgebra.ι ℝ (e 3) := by
      rw [contractLeft_ι_mul_of_eq_one f2 hf2.2.2.1, contractLeft_ι_eq_zero f2 hf2.2.2.2,
        mul_zero, sub_zero]
    have hc2_123 : CliffordAlgebra.contractLeft f2
        (ExteriorAlgebra.ι ℝ (e 1) * (ExteriorAlgebra.ι ℝ (e 2) * ExteriorAlgebra.ι ℝ (e 3))) =
        -(ExteriorAlgebra.ι ℝ (e 1) * ExteriorAlgebra.ι ℝ (e 3)) := by
      rw [contractLeft_ι_mul_of_eq_zero f2 hf2.2.1, hc2_23]
    have hc3_30 : CliffordAlgebra.contractLeft f3
        (ExteriorAlgebra.ι ℝ (e 3) * ExteriorAlgebra.ι ℝ (e 0)) = ExteriorAlgebra.ι ℝ (e 0) := by
      rw [contractLeft_ι_mul_of_eq_one f3 hf3.2.2.2, contractLeft_ι_eq_zero f3 hf3.1,
        mul_zero, sub_zero]
    have hc3_13 : CliffordAlgebra.contractLeft f3
        (ExteriorAlgebra.ι ℝ (e 1) * ExteriorAlgebra.ι ℝ (e 3)) = -ExteriorAlgebra.ι ℝ (e 1) := by
      rw [contractLeft_ι_mul_of_eq_zero f3 hf3.2.1,
        CliffordAlgebra.contractLeft_ι, hf3.2.2.2, map_one, mul_one]
    rw [hexpand] at hc_zero
    simp only [map_smul, map_add, map_sub, h_ι_ext, h_ext230, h_ext123] at hc_zero
    rw [contractLeft_ι_eq_zero f2 hf2.1, contractLeft_ι_eq_zero f2 hf2.2.1,
      hc2_230, hc2_123] at hc_zero
    simp only [smul_zero, sub_self, zero_add, map_neg, map_zero,
      hc3_30, hc3_13, neg_neg] at hc_zero
    have hc_scalar := congrArg (CliffordAlgebra.contractLeft f0) hc_zero
    simp only [map_zero, map_smul, map_add, CliffordAlgebra.contractLeft_ι, hf0.1, hf0.2.1,
      smul_zero, add_zero] at hc_scalar
    have hval := congrArg (ExteriorAlgebra.algebraMapInv : ExteriorAlgebra ℝ _ →ₐ[ℝ] ℝ) hc_scalar
    simp only [map_zero, map_smul, AlgHom.commutes, smul_eq_mul] at hval
    norm_num at hval
  · have hR_eq : cayleyRotor Q4 B4 =
        ((1 / 5 : ℝ) • (1 - (2 : ℝ) • u)) * (1 - (2 : ℝ) • v) := by
      rw [hR_factor, smul_mul_assoc]
    have hQa0 : IsUnit (Q4 (e 0)) := by rw [hQ_e 0]; exact isUnit_one
    have hQa2 : IsUnit (Q4 (e 2)) := by rw [hQ_e 2]; exact isUnit_one
    have hQw1 : IsUnit (Q4 (e 0 - (2 : ℝ) • e 1)) := by
      have hpol0 : QuadraticMap.polar Q4 (e 0) (e 1) = 0 :=
        polar_eq_zero_of_isOrtho Q4 (h_ortho 0 1 (by decide))
      have hq : Q4 (e 0 - (2 : ℝ) • e 1) = 5 := by
        rw [sub_eq_add_neg, QuadraticMap.map_add Q4, QuadraticMap.map_neg Q4,
          QuadraticMap.map_smul Q4, hQ_e 0, hQ_e 1,
          QuadraticMap.polar_neg_right, QuadraticMap.polar_smul_right, smul_eq_mul, hpol0]
        norm_num
      rw [hq]; norm_num
    have hQw3 : IsUnit (Q4 (e 2 - (2 : ℝ) • e 3)) := by
      have hpol0 : QuadraticMap.polar Q4 (e 2) (e 3) = 0 :=
        polar_eq_zero_of_isOrtho Q4 (h_ortho 2 3 (by decide))
      have hq : Q4 (e 2 - (2 : ℝ) • e 3) = 5 := by
        rw [sub_eq_add_neg, QuadraticMap.map_add Q4, QuadraticMap.map_neg Q4,
          QuadraticMap.map_smul Q4, hQ_e 2, hQ_e 3,
          QuadraticMap.polar_neg_right, QuadraticMap.polar_smul_right, smul_eq_mul, hpol0]
        norm_num
      rw [hq]; norm_num
    let u0 := (CliffordAlgebra.isUnit_ι_of_isUnit Q4 hQa0).unit
    let u1 := (CliffordAlgebra.isUnit_ι_of_isUnit Q4 hQw1).unit
    let u2 := (CliffordAlgebra.isUnit_ι_of_isUnit Q4 hQa2).unit
    let u3 := (CliffordAlgebra.isUnit_ι_of_isUnit Q4 hQw3).unit
    let sc := lipschitzScalarUnit Q4 (Units.mk0 (1 / 5 : ℝ) (by norm_num))
    have hsc_lip : sc ∈ lipschitzGroup Q4 :=
      lipschitzScalarUnit_mem_lipschitzGroup Q4 ⟨e 0, hQa0⟩ _
    have hu01_val : ((u0 * u1 : (CliffordAlgebra Q4)ˣ) : ClPQ 4 0) = 1 - (2 : ℝ) • u := by
      change CliffordAlgebra.ι Q4 (e 0) * CliffordAlgebra.ι Q4 (e 0 - (2 : ℝ) • e 1) = _
      rw [map_sub, map_smul, mul_sub, mul_smul_comm, he_sq 0]
    have hu23_val : ((u2 * u3 : (CliffordAlgebra Q4)ˣ) : ClPQ 4 0) = 1 - (2 : ℝ) • v := by
      change CliffordAlgebra.ι Q4 (e 2) * CliffordAlgebra.ι Q4 (e 2 - (2 : ℝ) • e 3) = _
      rw [map_sub, map_smul, mul_sub, mul_smul_comm, he_sq 2]
    have hunit_eq : cayleyRotorUnit Q4 hB4_mem hunitB4 = sc * (u0 * u1) * (u2 * u3) := by
      apply Units.ext
      change cayleyRotor Q4 B4 = (sc : ClPQ 4 0) * ((u0 * u1 : _) : ClPQ 4 0) * ((u2 * u3 : _) : ClPQ 4 0)
      rw [hu01_val, hu23_val, hR_eq]
      change _ = algebraMap ℝ (ClPQ 4 0) (1 / 5 : ℝ) * (1 - (2 : ℝ) • u) * (1 - (2 : ℝ) • v)
      rw [← Algebra.smul_def]
    have hlip : cayleyRotorUnit Q4 hB4_mem hunitB4 ∈ lipschitzGroup Q4 := by
      rw [hunit_eq]
      exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hsc_lip
        (Subgroup.mul_mem _ (Subgroup.subset_closure ⟨e 0, rfl⟩)
          (Subgroup.subset_closure ⟨e 0 - (2 : ℝ) • e 1, rfl⟩)))
        (Subgroup.mul_mem _ (Subgroup.subset_closure ⟨e 2, rfl⟩)
          (Subgroup.subset_closure ⟨e 2 - (2 : ℝ) • e 3, rfl⟩))
    exact (cayleyRotorUnit_mem_spinGroup_iff_mem_lipschitzGroup Q4 hB4_mem hunitB4).mpr hlip
  · -- Verify `cayleyRotor Q4 B4 * ι Q4 (e 0) * cayleyRotor Q4 (-B4) = (-3/5) • ι(e₀) + (4/5) • ι(e₁)`
    have hRinv_factor : cayleyRotor Q4 (-B4) =
        (1 / 5 : ℝ) • ((1 + (2 : ℝ) • v) * (1 + (2 : ℝ) • u)) := by
      rw [← reverse_cayleyRotor Q4 hB4_mem hunitB4, hR_factor]
      simp only [map_smul, CliffordAlgebra.reverse.map_mul, map_sub, CliffordAlgebra.reverse.map_one,
        reverse_eq_neg_of_mem_bivectorSubmodule Q4 hu_mem,
        reverse_eq_neg_of_mem_bivectorSubmodule Q4 hv_mem, smul_neg, sub_neg_eq_add]
    have h12v_comm : (1 - (2 : ℝ) • v) * CliffordAlgebra.ι Q4 (e 0) =
        CliffordAlgebra.ι Q4 (e 0) * (1 - (2 : ℝ) • v) := by
      rw [h2_eq]
      calc
        (1 - 2 * v) * CliffordAlgebra.ι Q4 (e 0)
            = CliffordAlgebra.ι Q4 (e 0) - 2 * (v * CliffordAlgebra.ι Q4 (e 0)) := by noncomm_ring
        _ = CliffordAlgebra.ι Q4 (e 0) - 2 * (CliffordAlgebra.ι Q4 (e 0) * v) := by rw [hv_e0]
        _ = CliffordAlgebra.ι Q4 (e 0) * (1 - 2 * v) := by noncomm_ring
    have h12v_prod : (1 - (2 : ℝ) • v) * (1 + (2 : ℝ) • v) = 5 := by
      rw [h2_eq]
      calc (1 - 2 * v) * (1 + 2 * v) = 1 - 4 * (v * v) := by noncomm_ring
      _ = 5 := by rw [hv_sq]; norm_num
    have h12u_e0 : CliffordAlgebra.ι Q4 (e 0) * (1 + (2 : ℝ) • u) =
        (1 - (2 : ℝ) • u) * CliffordAlgebra.ι Q4 (e 0) := by
      rw [h2_eq]
      calc
        CliffordAlgebra.ι Q4 (e 0) * (1 + 2 * u)
            = CliffordAlgebra.ι Q4 (e 0) + 2 * (CliffordAlgebra.ι Q4 (e 0) * u) := by noncomm_ring
        _ = CliffordAlgebra.ι Q4 (e 0) + 2 * (-(u * CliffordAlgebra.ι Q4 (e 0))) := by rw [hu_e0]
        _ = (1 - 2 * u) * CliffordAlgebra.ι Q4 (e 0) := by noncomm_ring
    rw [hR_factor, hRinv_factor, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_smul,
      show (1 / 5 : ℝ) * (1 / 5) = 1 / 25 by norm_num]
    calc
      (1 / 25 : ℝ) • (((1 - (2 : ℝ) • u) * (1 - (2 : ℝ) • v)) * CliffordAlgebra.ι Q4 (e 0) *
          ((1 + (2 : ℝ) • v) * (1 + (2 : ℝ) • u)))
          = (1 / 25 : ℝ) • ((1 - (2 : ℝ) • u) *
              (((1 - (2 : ℝ) • v) * CliffordAlgebra.ι Q4 (e 0)) * (1 + (2 : ℝ) • v)) *
              (1 + (2 : ℝ) • u)) := by congr 1; noncomm_ring
      _ = (1 / 25 : ℝ) • ((1 - (2 : ℝ) • u) *
            (CliffordAlgebra.ι Q4 (e 0) * ((1 - (2 : ℝ) • v) * (1 + (2 : ℝ) • v))) *
            (1 + (2 : ℝ) • u)) := by rw [h12v_comm]; congr 1; noncomm_ring
      _ = (1 / 5 : ℝ) • (((1 - (2 : ℝ) • u) * CliffordAlgebra.ι Q4 (e 0)) * (1 + (2 : ℝ) • u)) := by
            rw [h12v_prod]
            have h5_mul : ∀ x : ClPQ 4 0, x * 5 = (5 : ℝ) • x := fun x => by
              rw [Algebra.smul_def, map_ofNat]; noncomm_ring
            have h5_mul' : ((1 - (2 : ℝ) • u) * (CliffordAlgebra.ι Q4 (e 0) * 5)) * (1 + (2 : ℝ) • u) =
                (5 : ℝ) • (((1 - (2 : ℝ) • u) * CliffordAlgebra.ι Q4 (e 0)) * (1 + (2 : ℝ) • u)) := by
              rw [h5_mul, mul_smul_comm, smul_mul_assoc]
            rw [h5_mul', smul_smul]; norm_num
      _ = (1 / 5 : ℝ) • (((1 - (2 : ℝ) • u) * (1 - (2 : ℝ) • u)) * CliffordAlgebra.ι Q4 (e 0)) := by
            rw [mul_assoc, h12u_e0, ← mul_assoc]
      _ = (-3 / 5 : ℝ) • CliffordAlgebra.ι Q4 (e 0) + (4 / 5 : ℝ) • CliffordAlgebra.ι Q4 (e 1) := by
            have hsq_u : (1 - (2 : ℝ) • u) * (1 - (2 : ℝ) • u) =
                (-3 : ℝ) • (1 : ClPQ 4 0) - (4 : ℝ) • u := by
              simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_smul_comm, hu_sq,
                show (-1 : ClPQ 4 0) = (-1 : ℝ) • (1 : ClPQ 4 0) from (neg_one_smul ℝ 1).symm]
              module
            rw [hsq_u, sub_mul, smul_mul_assoc, smul_mul_assoc, one_mul, hue0]
            module

/-- General 6-axis theorem: for any quadratic space `(M, Q)` with 6 pairwise orthogonal vectors
`e : Fin 6 → M` and dual functionals `f : Fin 6 → (M →ₗ[ℝ] ℝ)` such that
`(ι (e 0) * ι (e 1))² = -1`, `(ι (e 2) * ι (e 3))² = -1`, `(ι (e 4) * ι (e 5))² = -1`, and
`Q (e 0) = 1`:
the 3-plane bivector `B = ι (e 0) * ι (e 1) + ι (e 2) * ι (e 3) + ι (e 4) * ι (e 5)` satisfies
`B ∈ BivectorSubmodule Q`, `IsUnit (1 + B)`, `cayleyRotor Q B ∈ even Q`,
`cayleyRotor Q B * reverse (cayleyRotor Q B) = 1`, **AND YET**
`cayleyRotor Q B * ι (e 0) * (cayleyRotor Q B)⁻¹ ∉ Set.range (ι Q)`, hence
`cayleyRotorUnit ∉ lipschitzGroup Q` and `cayleyRotor Q B ∉ spinGroup Q`! -/
theorem sixPlane_cayleyRotor_not_mem_spinGroup
    {M : Type*} [AddCommGroup M] [Module ℝ M] (Q : QuadraticForm ℝ M)
    (e : Fin 6 → M) (f : Fin 6 → (M →ₗ[ℝ] ℝ))
    (h_ortho : ∀ i j : Fin 6, i ≠ j → Q.IsOrtho (e i) (e j))
    (hf : ∀ i j : Fin 6, f i (e j) = if i = j then 1 else 0)
    (hQ0 : Q (e 0) = 1)
    (hQ1 : Q (e 1) = 1)
    (hQ23 : Q (e 2) * Q (e 3) = 1)
    (hQ45 : Q (e 4) * Q (e 5) = 1) :
    let u : CliffordAlgebra Q := CliffordAlgebra.ι Q (e 0) * CliffordAlgebra.ι Q (e 1)
    let v : CliffordAlgebra Q := CliffordAlgebra.ι Q (e 2) * CliffordAlgebra.ι Q (e 3)
    let w : CliffordAlgebra Q := CliffordAlgebra.ι Q (e 4) * CliffordAlgebra.ι Q (e 5)
    let B : CliffordAlgebra Q := u + v + w
    ∃ (hB : B ∈ BivectorSubmodule Q) (hunit : IsUnit (1 + B)),
      cayleyRotor Q B ∈ CliffordAlgebra.even Q ∧
      cayleyRotor Q B * CliffordAlgebra.reverse (cayleyRotor Q B) = 1 ∧
      cayleyRotor Q B * CliffordAlgebra.ι Q (e 0) * cayleyRotor Q (-B) ∉
        Set.range (CliffordAlgebra.ι Q) ∧
      cayleyRotorUnit Q hB hunit ∉ lipschitzGroup Q ∧
      cayleyRotor Q B ∉ spinGroup Q := by
  intro u v w B
  have h2_eq : ∀ x : CliffordAlgebra Q, (2 : ℝ) • x = 2 * x := fun x => by rw [Algebra.smul_def, map_ofNat]
  have h3_eq : ∀ x : CliffordAlgebra Q, (3 : ℝ) • x = 3 * x := fun x => by rw [Algebra.smul_def, map_ofNat]
  have h5_eq : ∀ x : CliffordAlgebra Q, (5 : ℝ) • x = 5 * x := fun x => by rw [Algebra.smul_def, map_ofNat]
  have h10_eq : ∀ x : CliffordAlgebra Q, (10 : ℝ) • x = 10 * x := fun x => by rw [Algebra.smul_def, map_ofNat]
  have h20_eq : ∀ x : CliffordAlgebra Q, (20 : ℝ) • x = 20 * x := fun x => by rw [Algebra.smul_def, map_ofNat]
  have hu_mem : u ∈ BivectorSubmodule Q := by
    simpa using simple_ortho_bivector_mem Q (e 0) (e 1) (h_ortho 0 1 (by decide)) 1
  have hv_mem : v ∈ BivectorSubmodule Q := by
    simpa using simple_ortho_bivector_mem Q (e 2) (e 3) (h_ortho 2 3 (by decide)) 1
  have hw_mem : w ∈ BivectorSubmodule Q := by
    simpa using simple_ortho_bivector_mem Q (e 4) (e 5) (h_ortho 4 5 (by decide)) 1
  have hB : B ∈ BivectorSubmodule Q :=
    Submodule.add_mem _ (Submodule.add_mem _ hu_mem hv_mem) hw_mem
  have hu_sq : u * u = -1 := by
    have hs := simple_ortho_bivector_sq Q (e 0) (e 1) (h_ortho 0 1 (by decide)) 1
    simp only [one_smul, hQ0, hQ1, one_pow, mul_one, map_neg, map_one] at hs
    exact hs
  have hv_sq : v * v = -1 := by
    have hs := simple_ortho_bivector_sq Q (e 2) (e 3) (h_ortho 2 3 (by decide)) 1
    simp only [one_smul, one_pow, one_mul] at hs
    rw [hQ23] at hs
    simpa [map_neg, map_one] using hs
  have hw_sq : w * w = -1 := by
    have hs := simple_ortho_bivector_sq Q (e 4) (e 5) (h_ortho 4 5 (by decide)) 1
    simp only [one_smul, one_pow, one_mul] at hs
    rw [hQ45] at hs
    simpa [map_neg, map_one] using hs
  have huv : u * v = v * u :=
    ortho_bivector_comm Q (h_ortho 0 2 (by decide)) (h_ortho 0 3 (by decide))
      (h_ortho 1 2 (by decide)) (h_ortho 1 3 (by decide))
  have huw : u * w = w * u :=
    ortho_bivector_comm Q (h_ortho 0 4 (by decide)) (h_ortho 0 5 (by decide))
      (h_ortho 1 4 (by decide)) (h_ortho 1 5 (by decide))
  have hvw : v * w = w * v :=
    ortho_bivector_comm Q (h_ortho 2 4 (by decide)) (h_ortho 2 5 (by decide))
      (h_ortho 3 4 (by decide)) (h_ortho 3 5 (by decide))
  have hv_uv : v * (u * v) = -u := by
    rw [← mul_assoc, ← huv, mul_assoc, hv_sq]; noncomm_ring
  have hw_uw : w * (u * w) = -u := by
    rw [← mul_assoc, ← huw, mul_assoc, hw_sq]; noncomm_ring
  have hw_vw : w * (v * w) = -v := by
    rw [← mul_assoc, ← hvw, mul_assoc, hw_sq]; noncomm_ring
  have hu_uv : u * (u * v) = -v := by rw [← mul_assoc, hu_sq]; noncomm_ring
  have hu_uw : u * (u * w) = -w := by rw [← mul_assoc, hu_sq]; noncomm_ring
  have hv_vw : v * (v * w) = -w := by rw [← mul_assoc, hv_sq]; noncomm_ring
  have hu_uvw : u * (u * (v * w)) = -(v * w) := by rw [← mul_assoc, hu_sq]; noncomm_ring
  have hv_uvw : v * (u * (v * w)) = -(u * w) := by
    calc v * (u * (v * w)) = (v * (u * v)) * w := by simp only [mul_assoc]
    _ = (-u) * w := by rw [hv_uv]
    _ = -(u * w) := neg_mul u w
  have hw_uvw : w * (u * (v * w)) = -(u * v) := by
    calc w * (u * (v * w)) = (w * u) * (v * w) := (mul_assoc _ _ _).symm
    _ = (u * w) * (w * v) := by rw [huw, hvw]
    _ = u * (w * w) * v := by simp only [mul_assoc]
    _ = -(u * v) := by rw [hw_sq, mul_neg, mul_one, neg_mul]
  have hv_uw : v * (u * w) = u * (v * w) := by
    rw [← mul_assoc, ← huv, mul_assoc]
  have hw_uv : w * (u * v) = u * (v * w) := by
    calc w * (u * v) = (w * u) * v := (mul_assoc _ _ _).symm
    _ = (u * w) * v := by rw [← huw]
    _ = u * (w * v) := mul_assoc _ _ _
    _ = u * (v * w) := by rw [← hvw]
  let S1 : CliffordAlgebra Q := u + v + w
  let S2 : CliffordAlgebra Q := u * v + u * w + v * w
  let S3 : CliffordAlgebra Q := u * (v * w)
  have hS1_sq : S1 * S1 = (-3 : ℝ) • (1 : CliffordAlgebra Q) + (2 : ℝ) • S2 := by
    dsimp [S1, S2]
    have hm1 : (-1 : CliffordAlgebra Q) = (-1 : ℝ) • (1 : CliffordAlgebra Q) := (neg_one_smul ℝ 1).symm
    simp only [add_mul, mul_add, hu_sq, hv_sq, hw_sq, ← huv, ← huw, ← hvw, hm1]
    module
  have hS1_S2 : S1 * S2 = (-2 : ℝ) • S1 + (3 : ℝ) • S3 := by
    dsimp [S1, S2, S3]
    simp only [add_mul, mul_add, hu_uv, hu_uw, hv_uv, hv_uw, hv_vw, hw_uv, hw_uw, hw_vw]
    module
  have hS1_S3 : S1 * S3 = -S2 := by
    dsimp [S1, S2, S3]
    simp only [add_mul, hu_uvw, hv_uvw, hw_uvw]
    module
  have h_u_vw : u * (v * w) = (v * w) * u := by
    calc u * (v * w) = (u * v) * w := (mul_assoc _ _ _).symm
    _ = (v * u) * w := by rw [huv]
    _ = v * (u * w) := mul_assoc _ _ _
    _ = v * (w * u) := by rw [huw]
    _ = (v * w) * u := (mul_assoc _ _ _).symm
  have hS1_S2_comm : S1 * S2 = S2 * S1 := by
    have h_v_uw : v * (u * w) = (u * w) * v := by
      calc v * (u * w) = (v * u) * w := (mul_assoc _ _ _).symm
      _ = (u * v) * w := by rw [← huv]
      _ = u * (v * w) := mul_assoc _ _ _
      _ = u * (w * v) := by rw [hvw]
      _ = (u * w) * v := (mul_assoc _ _ _).symm
    have h_w_uv : w * (u * v) = (u * v) * w := by
      calc w * (u * v) = (w * u) * v := (mul_assoc _ _ _).symm
      _ = (u * w) * v := by rw [← huw]
      _ = u * (w * v) := mul_assoc _ _ _
      _ = u * (v * w) := by rw [← hvw]
      _ = (u * v) * w := (mul_assoc _ _ _).symm
    have h_u_uv : u * (u * v) = (u * v) * u := by
      calc u * (u * v) = u * (v * u) := by rw [huv]
      _ = (u * v) * u := (mul_assoc _ _ _).symm
    have h_u_uw : u * (u * w) = (u * w) * u := by
      calc u * (u * w) = u * (w * u) := by rw [huw]
      _ = (u * w) * u := (mul_assoc _ _ _).symm
    have h_v_uv : v * (u * v) = (u * v) * v := by rw [← mul_assoc, ← huv, mul_assoc]
    have h_v_vw : v * (v * w) = (v * w) * v := by
      calc v * (v * w) = v * (w * v) := by rw [hvw]
      _ = (v * w) * v := (mul_assoc _ _ _).symm
    have h_w_uw : w * (u * w) = (u * w) * w := by rw [← mul_assoc, ← huw, mul_assoc]
    have h_w_vw : w * (v * w) = (v * w) * w := by rw [← mul_assoc, ← hvw, mul_assoc]
    dsimp [S1, S2]
    simp only [add_mul, mul_add, h_u_uv, h_u_uw, h_u_vw, h_v_uv, h_v_uw, h_v_vw,
      h_w_uv, h_w_uw, h_w_vw]
    abel
  have hS1_S3_comm : S1 * S3 = S3 * S1 := by
    have hcomm_x : ∀ x : CliffordAlgebra Q, x = u ∨ x = v ∨ x = w → x * S3 = S3 * x := by
      have h_v_vw : v * (v * w) = (v * w) * v := by
        calc v * (v * w) = v * (w * v) := by rw [hvw]
        _ = (v * w) * v := (mul_assoc _ _ _).symm
      have h_w_vw : w * (v * w) = (v * w) * w := by rw [← mul_assoc, ← hvw, mul_assoc]
      rintro x (rfl | rfl | rfl) <;> dsimp [S3]
      · calc u * (u * (v * w)) = u * ((v * w) * u) := by rw [h_u_vw]
        _ = (u * (v * w)) * u := (mul_assoc _ _ _).symm
      · calc v * (u * (v * w)) = (v * u) * (v * w) := (mul_assoc _ _ _).symm
        _ = (u * v) * (v * w) := by rw [← huv]
        _ = u * (v * (v * w)) := mul_assoc _ _ _
        _ = u * ((v * w) * v) := by rw [h_v_vw]
        _ = (u * (v * w)) * v := (mul_assoc _ _ _).symm
      · calc w * (u * (v * w)) = (w * u) * (v * w) := (mul_assoc _ _ _).symm
        _ = (u * w) * (v * w) := by rw [← huw]
        _ = u * (w * (v * w)) := mul_assoc _ _ _
        _ = u * ((v * w) * w) := by rw [h_w_vw]
        _ = (u * (v * w)) * w := (mul_assoc _ _ _).symm
    dsimp [S1]
    rw [add_mul, add_mul, mul_add, mul_add, hcomm_x u (Or.inl rfl),
      hcomm_x v (Or.inr (Or.inl rfl)), hcomm_x w (Or.inr (Or.inr rfl))]
  let invB : CliffordAlgebra Q := (1 / 10 : ℝ) • (4 - (2 : ℝ) • S1 + S2 - (3 : ℝ) • S3)
  have hB_S1 : B = S1 := rfl
  have h4_eq : (4 : CliffordAlgebra Q) = (4 : ℝ) • (1 : CliffordAlgebra Q) := by
    rw [Algebra.smul_def, mul_one, map_ofNat]
  have h_inv_prod : (1 + B) * invB = 1 := by
    dsimp [invB]
    rw [hB_S1, mul_smul_comm, h4_eq]
    have hcore : (1 + S1) * ((4 : ℝ) • (1 : CliffordAlgebra Q) - (2 : ℝ) • S1 + S2 - (3 : ℝ) • S3) =
        (10 : ℝ) • (1 : CliffordAlgebra Q) := by
      simp only [add_mul, mul_add, mul_sub, one_mul, mul_one,
        mul_smul_comm, hS1_sq, hS1_S2, hS1_S3]
      module
    rw [hcore, smul_smul]
    norm_num
  have h_inv_prod' : invB * (1 + B) = 1 := by
    have hcomm_all : (1 + B) * invB = invB * (1 + B) := by
      dsimp [invB]
      rw [hB_S1, mul_smul_comm, smul_mul_assoc, h4_eq]
      congr 1
      simp only [add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one,
        smul_mul_assoc, mul_smul_comm, smul_add, hS1_S2_comm, hS1_S3_comm]
      module
    rw [← hcomm_all, h_inv_prod]
  have hunit : IsUnit (1 + B) := ⟨⟨1 + B, invB, h_inv_prod, h_inv_prod'⟩, rfl⟩
  have h_not_rng :
      cayleyRotor Q B * CliffordAlgebra.ι Q (e 0) * cayleyRotor Q (-B) ∉
        Set.range (CliffordAlgebra.ι Q) := by
    have hinv_val : Ring.inverse (1 + B) = invB := by
      calc
        Ring.inverse (1 + B) = (invB * (1 + B)) * Ring.inverse (1 + B) := by
          rw [h_inv_prod', one_mul]
        _ = invB * ((1 + B) * Ring.inverse (1 + B)) := mul_assoc _ _ _
        _ = invB := by rw [Ring.mul_inverse_cancel _ hunit, mul_one]
    have hR_form : cayleyRotor Q B = (1 / 5 : ℝ) • (-1 - (2 : ℝ) • S1 + S2 - (3 : ℝ) • S3) := by
      rw [cayleyRotor, hinv_val]
      dsimp [invB]
      rw [hB_S1, mul_smul_comm, h4_eq]
      have hmul : (1 - S1) * ((4 : ℝ) • (1 : CliffordAlgebra Q) - (2 : ℝ) • S1 + S2 - (3 : ℝ) • S3) =
          (2 : ℝ) • ((-1 : ℝ) • (1 : CliffordAlgebra Q) - (2 : ℝ) • S1 + S2 - (3 : ℝ) • S3) := by
        simp only [sub_mul, mul_sub, mul_add, one_mul, mul_one,
          mul_smul_comm, hS1_sq, hS1_S2, hS1_S3]
        module
      rw [hmul, smul_smul, neg_one_smul]
      norm_num
    have hRinv_form : cayleyRotor Q (-B) =
        (1 / 5 : ℝ) • (-1 + (2 : ℝ) • S1 + S2 + (3 : ℝ) • S3) := by
      rw [← reverse_cayleyRotor Q hB hunit, hR_form]
      dsimp only [S1, S2, S3]
      simp only [map_smul, map_sub, map_add, map_neg, CliffordAlgebra.reverse.map_one,
        CliffordAlgebra.reverse.map_mul, reverse_eq_neg_of_mem_bivectorSubmodule Q hu_mem,
        reverse_eq_neg_of_mem_bivectorSubmodule Q hv_mem,
        reverse_eq_neg_of_mem_bivectorSubmodule Q hw_mem]
      congr 1
      have h_vu : (-v) * (-u) = u * v := by rw [neg_mul_neg, huv]
      have h_wu : (-w) * (-u) = u * w := by rw [neg_mul_neg, huw]
      have h_wv : (-w) * (-v) = v * w := by rw [neg_mul_neg, hvw]
      have h3 : ((-w) * (-v)) * (-u) = -(u * (v * w)) := by
        rw [h_wv, mul_neg, ← h_u_vw]
      rw [h_vu, h_wu]
      rw [h3]
      rw [h_wv]
      simp only [smul_neg, sub_neg_eq_add]
      module
    obtain ⟨hue0, hu_e0⟩ := ortho_bivector_mul_first Q (h_ortho 0 1 (by decide)) hQ0
    have hv_e0 : CliffordAlgebra.ι Q (e 0) * v = v * CliffordAlgebra.ι Q (e 0) :=
      ortho_bivector_comm_third Q (h_ortho 0 2 (by decide)) (h_ortho 0 3 (by decide))
    have hw_e0 : CliffordAlgebra.ι Q (e 0) * w = w * CliffordAlgebra.ι Q (e 0) :=
      ortho_bivector_comm_third Q (h_ortho 0 4 (by decide)) (h_ortho 0 5 (by decide))
    have hRinv_e0 : CliffordAlgebra.ι Q (e 0) *
        (-1 + (2 : ℝ) • S1 + S2 + (3 : ℝ) • S3) =
        (-1 - (2 : ℝ) • u + (2 : ℝ) • (v + w) - u * v - u * w + v * w - (3 : ℝ) • S3) *
          CliffordAlgebra.ι Q (e 0) := by
      change CliffordAlgebra.ι Q (e 0) * u = -(u * CliffordAlgebra.ι Q (e 0)) at hu_e0
      have huv_e0 : CliffordAlgebra.ι Q (e 0) * (u * v) = -((u * v) * CliffordAlgebra.ι Q (e 0)) := by
        rw [← mul_assoc, hu_e0, neg_mul, mul_assoc, hv_e0, ← mul_assoc]
      have huw_e0 : CliffordAlgebra.ι Q (e 0) * (u * w) = -((u * w) * CliffordAlgebra.ι Q (e 0)) := by
        rw [← mul_assoc, hu_e0, neg_mul, mul_assoc, hw_e0, ← mul_assoc]
      have hvw_e0 : CliffordAlgebra.ι Q (e 0) * (v * w) = (v * w) * CliffordAlgebra.ι Q (e 0) := by
        rw [← mul_assoc, hv_e0, mul_assoc, hw_e0, ← mul_assoc]
      have huvw_e0 : CliffordAlgebra.ι Q (e 0) * S3 = -(S3 * CliffordAlgebra.ι Q (e 0)) := by
        dsimp [S3]
        rw [← mul_assoc, hu_e0, neg_mul, mul_assoc, hvw_e0, ← mul_assoc]
      dsimp only [S1, S2]
      simp only [mul_add, add_mul, sub_mul, mul_smul_comm, smul_mul_assoc,
        mul_neg, neg_mul, one_mul, mul_one, hu_e0, hv_e0, hw_e0, huv_e0, huw_e0, hvw_e0, huvw_e0]
      module
    have hPQ : (-1 - (2 : ℝ) • S1 + S2 - (3 : ℝ) • S3) *
        (-1 - (2 : ℝ) • u + (2 : ℝ) • (v + w) - u * v - u * w + v * w - (3 : ℝ) • S3) =
        -5 - (10 : ℝ) • u - (20 : ℝ) • (v * w) + (10 : ℝ) • S3 := by
      have hm1 : (-1 : CliffordAlgebra Q) = (-1 : ℝ) • (1 : CliffordAlgebra Q) := (neg_one_smul ℝ 1).symm
      let A0 : CliffordAlgebra Q := (-1 : ℝ) • (1 : CliffordAlgebra Q) - (2 : ℝ) • u
      let A1 : CliffordAlgebra Q := (1 : ℝ) • (1 : CliffordAlgebra Q) - (3 : ℝ) • u
      let P : CliffordAlgebra Q := A0 + A1 * (v * w)
      let B0 : CliffordAlgebra Q := (-2 : ℝ) • (1 : CliffordAlgebra Q) + u
      let Qp : CliffordAlgebra Q := B0 * (v + w)
      have h_u_vpw : u * (v + w) = (v + w) * u := by rw [mul_add, add_mul, huv, huw]
      have h_vw_vpw : (v * w) * (v + w) = (v + w) * (v * w) := by
        have h_vw_v : (v * w) * v = v * (v * w) := by
          calc (v * w) * v = w * (v * v) := by rw [hvw, mul_assoc]
          _ = -w := by rw [hv_sq, mul_neg, mul_one]
          _ = (v * v) * w := by rw [hv_sq, neg_mul, one_mul]
          _ = v * (v * w) := mul_assoc _ _ _
        have h_vw_w : (v * w) * w = w * (v * w) := by
          calc (v * w) * w = v * (w * w) := mul_assoc _ _ _
          _ = -v := by rw [hw_sq, mul_neg, mul_one]
          _ = (w * w) * v := by rw [hw_sq, neg_mul, one_mul]
          _ = w * (w * v) := mul_assoc _ _ _
          _ = w * (v * w) := by rw [← hvw]
        rw [mul_add, add_mul, h_vw_v, h_vw_w]
      have hP_comm : P * Qp = Qp * P := by
        dsimp [P, Qp]
        have h1 : A0 * B0 = B0 * A0 := by
          dsimp [A0, B0]
          simp only [sub_mul, mul_sub, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
            one_mul, mul_one, hu_sq]
          module
        have h2 : (v * w) * B0 = B0 * (v * w) := by
          dsimp [B0]
          simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, h_u_vw]
        have h3 : A1 * B0 = B0 * A1 := by
          dsimp [A1, B0]
          simp only [sub_mul, mul_sub, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
            one_mul, mul_one, hu_sq]
          module
        have h4 : A1 * (v + w) = (v + w) * A1 := by
          dsimp [A1]
          simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, h_u_vpw]
        have h5 : A0 * (v + w) = (v + w) * A0 := by
          dsimp [A0]
          simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, h_u_vpw]
        calc
          (A0 + A1 * (v * w)) * (B0 * (v + w))
              = A0 * B0 * (v + w) + A1 * ((v * w * B0) * (v + w)) := by
                  rw [add_mul, mul_assoc A0 B0, mul_assoc A1 (v * w), mul_assoc (v * w) B0]
          _ = (B0 * A0) * (v + w) + (A1 * B0) * ((v * w) * (v + w)) := by
                rw [h1, h2]
                simp only [mul_assoc]
          _ = B0 * (A0 * (v + w)) + B0 * ((A1 * (v + w)) * (v * w)) := by
                rw [h3, h_vw_vpw]
                simp only [mul_assoc]
          _ = B0 * ((v + w) * A0) + B0 * ((v + w) * (A1 * (v * w))) := by
                rw [h4, h5]
                simp only [mul_assoc]
          _ = (B0 * (v + w)) * (A0 + A1 * (v * w)) := by
                simp only [mul_add, add_mul, mul_assoc]
      have hvw2 : (v * w) * (v * w) = 1 := by
        calc (v * w) * (v * w) = v * (w * v) * w := by simp only [mul_assoc]
        _ = v * (v * w) * w := by rw [← hvw]
        _ = (v * v) * (w * w) := by simp only [mul_assoc]
        _ = 1 := by rw [hv_sq, hw_sq, neg_mul_neg, one_mul]
      have hP2 : P * P =
          (-11 : ℝ) • (1 : CliffordAlgebra Q) - (2 : ℝ) • u - (14 : ℝ) • (v * w) + (2 : ℝ) • S3 := by
        have hc0 : (v * w) * A0 = A0 * (v * w) := by
          dsimp [A0]
          simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, one_mul, mul_one, h_u_vw]
        have hc1 : (v * w) * A1 = A1 * (v * w) := by
          dsimp [A1]
          simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, one_mul, mul_one, h_u_vw]
        have hP_exp : P * P = A0 * A0 + (A0 * A1 + A1 * A0) * (v * w) + (A1 * A1) * ((v * w) * (v * w)) := by
          dsimp [P]
          simp only [add_mul, mul_add]
          rw [← mul_assoc A0 A1, mul_assoc A1 (v * w) A0, hc0, ← mul_assoc A1 A0,
            mul_assoc A1 (v * w) (A1 * (v * w)), ← mul_assoc (v * w) A1 (v * w), hc1,
            mul_assoc A1 (v * w), ← mul_assoc A1 A1]
          module
        rw [hP_exp, hvw2, mul_one]
        dsimp [A0, A1, S3]
        simp only [sub_mul, mul_sub, add_mul, smul_mul_assoc, mul_smul_comm,
          one_mul, mul_one, hu_sq, hm1]
        module
      have hQ2 : Qp * Qp =
          (-6 : ℝ) • (1 : CliffordAlgebra Q) + (8 : ℝ) • u + (6 : ℝ) • (v * w) - (8 : ℝ) • S3 := by
        have hvw_sq : (v + w) * (v + w) = (-2 : ℝ) • (1 : CliffordAlgebra Q) + (2 : ℝ) • (v * w) := by
          simp only [add_mul, mul_add, hv_sq, hw_sq, ← hvw, hm1]
          module
        have hcB : (v + w) * B0 = B0 * (v + w) := by
          dsimp [B0]
          simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, one_mul, mul_one, huv, huw]
          module
        have hQ_exp : Qp * Qp = (B0 * B0) * ((v + w) * (v + w)) := by
          dsimp [Qp]
          rw [mul_assoc B0 (v + w), ← mul_assoc (v + w) B0, hcB, mul_assoc B0, ← mul_assoc B0 B0]
        rw [hQ_exp, hvw_sq]
        dsimp [B0, S3]
        simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
          one_mul, mul_one, hu_sq, hm1]
        module
      have h5_def : (5 : CliffordAlgebra Q) = (5 : ℝ) • (1 : CliffordAlgebra Q) := by
        rw [Algebra.smul_def, mul_one, map_ofNat]
      have hplus : P + Qp =
          (-1 : ℝ) • (1 : CliffordAlgebra Q) - (2 : ℝ) • S1 + S2 - (3 : ℝ) • S3 := by
        dsimp [P, Qp, A0, A1, B0, S1, S2, S3]
        simp only [sub_mul, add_mul, mul_add, smul_mul_assoc, one_mul]
        module
      have hminus : P - Qp =
          (-1 : ℝ) • (1 : CliffordAlgebra Q) - (2 : ℝ) • u + (2 : ℝ) • (v + w) - u * v - u * w + v * w - (3 : ℝ) • S3 := by
        dsimp [P, Qp, A0, A1, B0, S3]
        simp only [sub_mul, add_mul, mul_add, smul_mul_assoc, one_mul]
        module
      rw [show (-1 : CliffordAlgebra Q) = (-1 : ℝ) • (1 : CliffordAlgebra Q) by simp, h5_def,
        ← hplus, ← hminus]
      calc
        (P + Qp) * (P - Qp) = P * P - P * Qp + (Qp * P - Qp * Qp) := by
            rw [add_mul, mul_sub, mul_sub]
        _ = P * P - Qp * Qp := by rw [hP_comm]; abel
        _ = -((5 : ℝ) • (1 : CliffordAlgebra Q)) - (10 : ℝ) • u - (20 : ℝ) • (v * w) + (10 : ℝ) • S3 := by
              rw [hP2, hQ2]; module
    have hexpand : cayleyRotor Q B * CliffordAlgebra.ι Q (e 0) * cayleyRotor Q (-B) =
        (1 / 25 : ℝ) • ((-5 : ℝ) • CliffordAlgebra.ι Q (e 0) +
          (10 : ℝ) • CliffordAlgebra.ι Q (e 1) -
          (20 : ℝ) • (v * w * CliffordAlgebra.ι Q (e 0)) +
          (10 : ℝ) • (S3 * CliffordAlgebra.ι Q (e 0))) := by
      have h125 : (1 / 5 : ℝ) * (1 / 5) = 1 / 25 := by norm_num
      rw [hR_form, hRinv_form, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_smul, mul_assoc,
        hRinv_e0, ← mul_assoc, hPQ, h125]
      congr 1
      rw [show (-5 : CliffordAlgebra Q) = (-5 : ℝ) • (1 : CliffordAlgebra Q) by
        rw [Algebra.smul_def, mul_one, map_neg, map_ofNat]]
      simp only [add_mul, sub_mul, smul_mul_assoc, one_mul]
      rw [hue0]
      module
    intro hrng
    have hc_zero := contractLeft_twice_equivExterior_eq_zero_of_mem_range_ι Q (f 2) (f 3) hrng
    have h_ext_vw0 : CliffordAlgebra.equivExterior Q (v * w * CliffordAlgebra.ι Q (e 0)) =
        ExteriorAlgebra.ι ℝ (e 2) * (ExteriorAlgebra.ι ℝ (e 3) *
          (ExteriorAlgebra.ι ℝ (e 4) * (ExteriorAlgebra.ι ℝ (e 5) * ExteriorAlgebra.ι ℝ (e 0)))) := by
      have ha : ∀ {i j : Fin 6}, i ≠ j →
          QuadraticMap.associated (R := ℝ) (-Q) (e i) (e j) = 0 :=
        fun hij => associated_neg_eq_zero_of_isOrtho Q (h_ortho _ _ hij)
      have h50 : CliffordAlgebra.equivExterior Q (CliffordAlgebra.ι Q (e 5) * CliffordAlgebra.ι Q (e 0)) =
          ExteriorAlgebra.ι ℝ (e 5) * ExteriorAlgebra.ι ℝ (e 0) :=
        equivExterior_ι_mul_ι_of_isOrtho Q (h_ortho 5 0 (by decide))
      have h450 : CliffordAlgebra.equivExterior Q
          (CliffordAlgebra.ι Q (e 4) * (CliffordAlgebra.ι Q (e 5) * CliffordAlgebra.ι Q (e 0))) =
          ExteriorAlgebra.ι ℝ (e 4) * (ExteriorAlgebra.ι ℝ (e 5) * ExteriorAlgebra.ι ℝ (e 0)) := by
        apply equivExterior_ι_mul_prod_of_isOrtho Q h50
        rw [contractLeft_ι_mul_of_eq_zero _ (ha (by decide)),
          contractLeft_ι_eq_zero _ (ha (by decide)), mul_zero, neg_zero]
      have h3450 : CliffordAlgebra.equivExterior Q
          (CliffordAlgebra.ι Q (e 3) * (CliffordAlgebra.ι Q (e 4) *
            (CliffordAlgebra.ι Q (e 5) * CliffordAlgebra.ι Q (e 0)))) =
          ExteriorAlgebra.ι ℝ (e 3) * (ExteriorAlgebra.ι ℝ (e 4) *
            (ExteriorAlgebra.ι ℝ (e 5) * ExteriorAlgebra.ι ℝ (e 0))) := by
        apply equivExterior_ι_mul_prod_of_isOrtho Q h450
        rw [contractLeft_ι_mul_of_eq_zero _ (ha (by decide)),
          contractLeft_ι_mul_of_eq_zero _ (ha (by decide)),
          contractLeft_ι_eq_zero _ (ha (by decide)), mul_zero, neg_zero, mul_zero, neg_zero]
      have h23450 : CliffordAlgebra.equivExterior Q
          (CliffordAlgebra.ι Q (e 2) * (CliffordAlgebra.ι Q (e 3) * (CliffordAlgebra.ι Q (e 4) *
            (CliffordAlgebra.ι Q (e 5) * CliffordAlgebra.ι Q (e 0))))) =
          ExteriorAlgebra.ι ℝ (e 2) * (ExteriorAlgebra.ι ℝ (e 3) * (ExteriorAlgebra.ι ℝ (e 4) *
            (ExteriorAlgebra.ι ℝ (e 5) * ExteriorAlgebra.ι ℝ (e 0)))) := by
        apply equivExterior_ι_mul_prod_of_isOrtho Q h3450
        rw [contractLeft_ι_mul_of_eq_zero _ (ha (by decide)),
          contractLeft_ι_mul_of_eq_zero _ (ha (by decide)),
          contractLeft_ι_mul_of_eq_zero _ (ha (by decide)),
          contractLeft_ι_eq_zero _ (ha (by decide)), mul_zero, neg_zero, mul_zero, neg_zero,
          mul_zero, neg_zero]
      rw [← h23450]
      dsimp [v, w]
      simp only [mul_assoc]
    have h_ext_uvw0 : CliffordAlgebra.equivExterior Q (S3 * CliffordAlgebra.ι Q (e 0)) =
        -(ExteriorAlgebra.ι ℝ (e 1) * (ExteriorAlgebra.ι ℝ (e 2) *
          (ExteriorAlgebra.ι ℝ (e 3) * (ExteriorAlgebra.ι ℝ (e 4) * ExteriorAlgebra.ι ℝ (e 5))))) := by
      have h1 : S3 * CliffordAlgebra.ι Q (e 0) =
          -(CliffordAlgebra.ι Q (e 1) * (v * w)) := by
        dsimp [S3]
        rw [mul_assoc u (v * w) (CliffordAlgebra.ι Q (e 0)),
          mul_assoc v w (CliffordAlgebra.ι Q (e 0)), ← hw_e0,
          ← mul_assoc v (CliffordAlgebra.ι Q (e 0)) w, ← hv_e0,
          mul_assoc (CliffordAlgebra.ι Q (e 0)) v w,
          ← mul_assoc u (CliffordAlgebra.ι Q (e 0)) (v * w), hue0, neg_mul]
      rw [h1, map_neg]
      apply congrArg Neg.neg
      have ha : ∀ {i j : Fin 6}, i ≠ j →
          QuadraticMap.associated (R := ℝ) (-Q) (e i) (e j) = 0 :=
        fun hij => associated_neg_eq_zero_of_isOrtho Q (h_ortho _ _ hij)
      have h45 : CliffordAlgebra.equivExterior Q (CliffordAlgebra.ι Q (e 4) * CliffordAlgebra.ι Q (e 5)) =
          ExteriorAlgebra.ι ℝ (e 4) * ExteriorAlgebra.ι ℝ (e 5) :=
        equivExterior_ι_mul_ι_of_isOrtho Q (h_ortho 4 5 (by decide))
      have h345 : CliffordAlgebra.equivExterior Q
          (CliffordAlgebra.ι Q (e 3) * (CliffordAlgebra.ι Q (e 4) * CliffordAlgebra.ι Q (e 5))) =
          ExteriorAlgebra.ι ℝ (e 3) * (ExteriorAlgebra.ι ℝ (e 4) * ExteriorAlgebra.ι ℝ (e 5)) := by
        apply equivExterior_ι_mul_prod_of_isOrtho Q h45
        rw [contractLeft_ι_mul_of_eq_zero _ (ha (by decide)),
          contractLeft_ι_eq_zero _ (ha (by decide)), mul_zero, neg_zero]
      have h2345 : CliffordAlgebra.equivExterior Q
          (CliffordAlgebra.ι Q (e 2) * (CliffordAlgebra.ι Q (e 3) *
            (CliffordAlgebra.ι Q (e 4) * CliffordAlgebra.ι Q (e 5)))) =
          ExteriorAlgebra.ι ℝ (e 2) * (ExteriorAlgebra.ι ℝ (e 3) *
            (ExteriorAlgebra.ι ℝ (e 4) * ExteriorAlgebra.ι ℝ (e 5))) := by
        apply equivExterior_ι_mul_prod_of_isOrtho Q h345
        rw [contractLeft_ι_mul_of_eq_zero _ (ha (by decide)),
          contractLeft_ι_mul_of_eq_zero _ (ha (by decide)),
          contractLeft_ι_eq_zero _ (ha (by decide)), mul_zero, neg_zero, mul_zero, neg_zero]
      have h12345 : CliffordAlgebra.equivExterior Q
          (CliffordAlgebra.ι Q (e 1) * (CliffordAlgebra.ι Q (e 2) * (CliffordAlgebra.ι Q (e 3) *
            (CliffordAlgebra.ι Q (e 4) * CliffordAlgebra.ι Q (e 5))))) =
          ExteriorAlgebra.ι ℝ (e 1) * (ExteriorAlgebra.ι ℝ (e 2) * (ExteriorAlgebra.ι ℝ (e 3) *
            (ExteriorAlgebra.ι ℝ (e 4) * ExteriorAlgebra.ι ℝ (e 5)))) := by
        apply equivExterior_ι_mul_prod_of_isOrtho Q h2345
        rw [contractLeft_ι_mul_of_eq_zero _ (ha (by decide)),
          contractLeft_ι_mul_of_eq_zero _ (ha (by decide)),
          contractLeft_ι_mul_of_eq_zero _ (ha (by decide)),
          contractLeft_ι_eq_zero _ (ha (by decide)), mul_zero, neg_zero, mul_zero, neg_zero,
          mul_zero, neg_zero]
      rw [← h12345]
      dsimp [v, w]
      simp only [mul_assoc]
    have h_ι_ext : ∀ x, CliffordAlgebra.equivExterior Q (CliffordAlgebra.ι Q x) =
        ExteriorAlgebra.ι ℝ x := fun x => by
      change CliffordAlgebra.changeForm CliffordAlgebra.changeForm.associated_neg_proof
        (CliffordAlgebra.ι Q x) = _
      exact CliffordAlgebra.changeForm_ι _ x
    -- Contraction of `f 2` step-by-step (no combinatorial expansion)
    have hf2_0 : f 2 (e 0) = 0 := by simpa using hf 2 0
    have hf2_1 : f 2 (e 1) = 0 := by simpa using hf 2 1
    have hf2_2 : f 2 (e 2) = 1 := by simpa using hf 2 2
    have hf2_3 : f 2 (e 3) = 0 := by simpa using hf 2 3
    have hf2_4 : f 2 (e 4) = 0 := by simpa using hf 2 4
    have hf2_5 : f 2 (e 5) = 0 := by simpa using hf 2 5
    have hc2_vw0 : CliffordAlgebra.contractLeft (f 2)
        (ExteriorAlgebra.ι ℝ (e 2) * (ExteriorAlgebra.ι ℝ (e 3) *
          (ExteriorAlgebra.ι ℝ (e 4) * (ExteriorAlgebra.ι ℝ (e 5) * ExteriorAlgebra.ι ℝ (e 0))))) =
        ExteriorAlgebra.ι ℝ (e 3) * (ExteriorAlgebra.ι ℝ (e 4) *
          (ExteriorAlgebra.ι ℝ (e 5) * ExteriorAlgebra.ι ℝ (e 0))) := by
      have h0 := contractLeft_ι_eq_zero (f 2) hf2_0
      have h50 : CliffordAlgebra.contractLeft (f 2)
          (ExteriorAlgebra.ι ℝ (e 5) * ExteriorAlgebra.ι ℝ (e 0)) = 0 := by
        rw [contractLeft_ι_mul_of_eq_zero (f 2) hf2_5, h0, mul_zero, neg_zero]
      have h450 : CliffordAlgebra.contractLeft (f 2)
          (ExteriorAlgebra.ι ℝ (e 4) * (ExteriorAlgebra.ι ℝ (e 5) * ExteriorAlgebra.ι ℝ (e 0))) = 0 := by
        rw [contractLeft_ι_mul_of_eq_zero (f 2) hf2_4, h50, mul_zero, neg_zero]
      have h3450 : CliffordAlgebra.contractLeft (f 2)
          (ExteriorAlgebra.ι ℝ (e 3) * (ExteriorAlgebra.ι ℝ (e 4) *
            (ExteriorAlgebra.ι ℝ (e 5) * ExteriorAlgebra.ι ℝ (e 0)))) = 0 := by
        rw [contractLeft_ι_mul_of_eq_zero (f 2) hf2_3, h450, mul_zero, neg_zero]
      rw [contractLeft_ι_mul_of_eq_one (f 2) hf2_2, h3450, mul_zero, sub_zero]
    have hc2_uvw0 : CliffordAlgebra.contractLeft (f 2)
        (ExteriorAlgebra.ι ℝ (e 1) * (ExteriorAlgebra.ι ℝ (e 2) *
          (ExteriorAlgebra.ι ℝ (e 3) * (ExteriorAlgebra.ι ℝ (e 4) * ExteriorAlgebra.ι ℝ (e 5))))) =
        -(ExteriorAlgebra.ι ℝ (e 1) * (ExteriorAlgebra.ι ℝ (e 3) *
          (ExteriorAlgebra.ι ℝ (e 4) * ExteriorAlgebra.ι ℝ (e 5)))) := by
      have h5 := contractLeft_ι_eq_zero (f 2) hf2_5
      have h45 : CliffordAlgebra.contractLeft (f 2)
          (ExteriorAlgebra.ι ℝ (e 4) * ExteriorAlgebra.ι ℝ (e 5)) = 0 := by
        rw [contractLeft_ι_mul_of_eq_zero (f 2) hf2_4, h5, mul_zero, neg_zero]
      have h345 : CliffordAlgebra.contractLeft (f 2)
          (ExteriorAlgebra.ι ℝ (e 3) * (ExteriorAlgebra.ι ℝ (e 4) * ExteriorAlgebra.ι ℝ (e 5))) = 0 := by
        rw [contractLeft_ι_mul_of_eq_zero (f 2) hf2_3, h45, mul_zero, neg_zero]
      have h2345 : CliffordAlgebra.contractLeft (f 2)
          (ExteriorAlgebra.ι ℝ (e 2) * (ExteriorAlgebra.ι ℝ (e 3) *
            (ExteriorAlgebra.ι ℝ (e 4) * ExteriorAlgebra.ι ℝ (e 5)))) =
          ExteriorAlgebra.ι ℝ (e 3) * (ExteriorAlgebra.ι ℝ (e 4) * ExteriorAlgebra.ι ℝ (e 5)) := by
        rw [contractLeft_ι_mul_of_eq_one (f 2) hf2_2, h345, mul_zero, sub_zero]
      rw [contractLeft_ι_mul_of_eq_zero (f 2) hf2_1, h2345]
    -- Contraction of `f 3` step-by-step
    have hf3_0 : f 3 (e 0) = 0 := by simpa using hf 3 0
    have hf3_1 : f 3 (e 1) = 0 := by simpa using hf 3 1
    have hf3_3 : f 3 (e 3) = 1 := by simpa using hf 3 3
    have hf3_4 : f 3 (e 4) = 0 := by simpa using hf 3 4
    have hf3_5 : f 3 (e 5) = 0 := by simpa using hf 3 5
    have hc3_vw0 : CliffordAlgebra.contractLeft (f 3)
        (ExteriorAlgebra.ι ℝ (e 3) * (ExteriorAlgebra.ι ℝ (e 4) *
          (ExteriorAlgebra.ι ℝ (e 5) * ExteriorAlgebra.ι ℝ (e 0)))) =
        ExteriorAlgebra.ι ℝ (e 4) * (ExteriorAlgebra.ι ℝ (e 5) * ExteriorAlgebra.ι ℝ (e 0)) := by
      have h0 := contractLeft_ι_eq_zero (f 3) hf3_0
      have h50 : CliffordAlgebra.contractLeft (f 3)
          (ExteriorAlgebra.ι ℝ (e 5) * ExteriorAlgebra.ι ℝ (e 0)) = 0 := by
        rw [contractLeft_ι_mul_of_eq_zero (f 3) hf3_5, h0, mul_zero, neg_zero]
      have h450 : CliffordAlgebra.contractLeft (f 3)
          (ExteriorAlgebra.ι ℝ (e 4) * (ExteriorAlgebra.ι ℝ (e 5) * ExteriorAlgebra.ι ℝ (e 0))) = 0 := by
        rw [contractLeft_ι_mul_of_eq_zero (f 3) hf3_4, h50, mul_zero, neg_zero]
      rw [contractLeft_ι_mul_of_eq_one (f 3) hf3_3, h450, mul_zero, sub_zero]
    have hc3_uvw0 : CliffordAlgebra.contractLeft (f 3)
        (ExteriorAlgebra.ι ℝ (e 1) * (ExteriorAlgebra.ι ℝ (e 3) *
          (ExteriorAlgebra.ι ℝ (e 4) * ExteriorAlgebra.ι ℝ (e 5)))) =
        -(ExteriorAlgebra.ι ℝ (e 1) * (ExteriorAlgebra.ι ℝ (e 4) * ExteriorAlgebra.ι ℝ (e 5))) := by
      have h5 := contractLeft_ι_eq_zero (f 3) hf3_5
      have h45 : CliffordAlgebra.contractLeft (f 3)
          (ExteriorAlgebra.ι ℝ (e 4) * ExteriorAlgebra.ι ℝ (e 5)) = 0 := by
        rw [contractLeft_ι_mul_of_eq_zero (f 3) hf3_4, h5, mul_zero, neg_zero]
      have h345 : CliffordAlgebra.contractLeft (f 3)
          (ExteriorAlgebra.ι ℝ (e 3) * (ExteriorAlgebra.ι ℝ (e 4) * ExteriorAlgebra.ι ℝ (e 5))) =
          ExteriorAlgebra.ι ℝ (e 4) * ExteriorAlgebra.ι ℝ (e 5) := by
        rw [contractLeft_ι_mul_of_eq_one (f 3) hf3_3, h45, mul_zero, sub_zero]
      rw [contractLeft_ι_mul_of_eq_zero (f 3) hf3_1, h345]
    rw [hexpand] at hc_zero
    simp only [map_smul, map_add, map_sub, h_ι_ext, h_ext_vw0, h_ext_uvw0] at hc_zero
    rw [contractLeft_ι_eq_zero (f 2) hf2_0, contractLeft_ι_eq_zero (f 2) hf2_1,
      hc2_vw0, map_neg, hc2_uvw0] at hc_zero
    simp only [smul_zero, zero_add, smul_neg, map_zero,
      hc3_vw0, hc3_uvw0, neg_neg] at hc_zero
    -- Contraction of `f 4`, `f 5`, `f 0` step-by-step
    have hf4_0 : f 4 (e 0) = 0 := by simpa using hf 4 0
    have hf4_1 : f 4 (e 1) = 0 := by simpa using hf 4 1
    have hf4_4 : f 4 (e 4) = 1 := by simpa using hf 4 4
    have hf4_5 : f 4 (e 5) = 0 := by simpa using hf 4 5
    have hc4_vw0 : CliffordAlgebra.contractLeft (f 4)
        (ExteriorAlgebra.ι ℝ (e 4) * (ExteriorAlgebra.ι ℝ (e 5) * ExteriorAlgebra.ι ℝ (e 0))) =
        ExteriorAlgebra.ι ℝ (e 5) * ExteriorAlgebra.ι ℝ (e 0) := by
      have h0 := contractLeft_ι_eq_zero (f 4) hf4_0
      have h50 : CliffordAlgebra.contractLeft (f 4) (ExteriorAlgebra.ι ℝ (e 5) * ExteriorAlgebra.ι ℝ (e 0)) = 0 := by
        rw [contractLeft_ι_mul_of_eq_zero (f 4) hf4_5, h0, mul_zero, neg_zero]
      rw [contractLeft_ι_mul_of_eq_one (f 4) hf4_4, h50, mul_zero, sub_zero]
    have hc4_uvw0 : CliffordAlgebra.contractLeft (f 4)
        (ExteriorAlgebra.ι ℝ (e 1) * (ExteriorAlgebra.ι ℝ (e 4) * ExteriorAlgebra.ι ℝ (e 5))) =
        -(ExteriorAlgebra.ι ℝ (e 1) * ExteriorAlgebra.ι ℝ (e 5)) := by
      have h5 := contractLeft_ι_eq_zero (f 4) hf4_5
      have h45 : CliffordAlgebra.contractLeft (f 4) (ExteriorAlgebra.ι ℝ (e 4) * ExteriorAlgebra.ι ℝ (e 5)) =
          ExteriorAlgebra.ι ℝ (e 5) := by
        rw [contractLeft_ι_mul_of_eq_one (f 4) hf4_4, h5, mul_zero, sub_zero]
      rw [contractLeft_ι_mul_of_eq_zero (f 4) hf4_1, h45]
    have h4 := congrArg (CliffordAlgebra.contractLeft (f 4)) hc_zero
    simp only [map_zero, map_neg, map_smul, map_add, map_sub, hc4_vw0, hc4_uvw0,
      smul_neg] at h4
    have hf5_0 : f 5 (e 0) = 0 := by simpa using hf 5 0
    have hf5_1 : f 5 (e 1) = 0 := by simpa using hf 5 1
    have hf5_5 : f 5 (e 5) = 1 := by simpa using hf 5 5
    have hc5_50 : CliffordAlgebra.contractLeft (f 5)
        (ExteriorAlgebra.ι ℝ (e 5) * ExteriorAlgebra.ι ℝ (e 0)) = ExteriorAlgebra.ι ℝ (e 0) := by
      rw [contractLeft_ι_mul_of_eq_one (f 5) hf5_5, contractLeft_ι_eq_zero (f 5) hf5_0,
        mul_zero, sub_zero]
    have hc5_15 : CliffordAlgebra.contractLeft (f 5)
        (ExteriorAlgebra.ι ℝ (e 1) * ExteriorAlgebra.ι ℝ (e 5)) = -ExteriorAlgebra.ι ℝ (e 1) := by
      rw [contractLeft_ι_mul_of_eq_zero (f 5) hf5_1, CliffordAlgebra.contractLeft_ι, hf5_5,
        map_one, mul_one]
    have h5 := congrArg (CliffordAlgebra.contractLeft (f 5)) h4
    simp only [map_zero, map_neg, map_smul, map_add, map_sub, hc5_50, hc5_15, smul_neg] at h5
    have hf0_0 : f 0 (e 0) = 1 := by simpa using hf 0 0
    have hf0_1 : f 0 (e 1) = 0 := by simpa using hf 0 1
    have h0 := congrArg (CliffordAlgebra.contractLeft (f 0)) h5
    simp only [map_zero, map_smul, map_add, map_sub, map_neg, CliffordAlgebra.contractLeft_ι,
      hf0_0, hf0_1, smul_zero] at h0
    have hval := congrArg (ExteriorAlgebra.algebraMapInv : ExteriorAlgebra ℝ _ →ₐ[ℝ] ℝ) h0
    simp only [map_zero, map_smul, map_add, map_sub, map_neg, AlgHom.commutes,
      smul_eq_mul] at hval
    norm_num at hval
  have h_not_lip : cayleyRotorUnit Q hB hunit ∉ lipschitzGroup Q := by
    intro hlip
    have hconj := (cayleyRotor_lipschitz_preserves_Q Q hB hunit hlip).1 (e 0)
    exact h_not_rng ⟨_, hconj.symm⟩
  have h_not_spin : cayleyRotor Q B ∉ spinGroup Q := by
    intro hspin
    rw [cayleyRotorUnit_mem_spinGroup_iff_mem_lipschitzGroup Q hB hunit] at hspin
    exact h_not_lip hspin
  exact ⟨hB, hunit, cayleyRotor_mem_even Q hB hunit, cayleyRotor_mul_reverse Q hB hunit,
    h_not_rng, h_not_lip, h_not_spin⟩

/-- Specialization to `ClPQ 6 0` (`dim = 6`). -/
theorem dim6_cayleyRotor_not_mem_spinGroup :
    let Q6 := realQuad 6 0
    let e : Fin 6 → (Fin 6 → ℝ) × (Fin 0 → ℝ) := fun i => (Pi.single i (1 : ℝ), Fin.elim0)
    let B6 : ClPQ 6 0 :=
      CliffordAlgebra.ι Q6 (e 0) * CliffordAlgebra.ι Q6 (e 1) +
      CliffordAlgebra.ι Q6 (e 2) * CliffordAlgebra.ι Q6 (e 3) +
      CliffordAlgebra.ι Q6 (e 4) * CliffordAlgebra.ι Q6 (e 5)
    ∃ (hB : B6 ∈ BivectorSubmodule Q6) (hunit : IsUnit (1 + B6)),
      cayleyRotor Q6 B6 ∈ CliffordAlgebra.even Q6 ∧
      cayleyRotor Q6 B6 * CliffordAlgebra.reverse (cayleyRotor Q6 B6) = 1 ∧
      cayleyRotor Q6 B6 * CliffordAlgebra.ι Q6 (e 0) * cayleyRotor Q6 (-B6) ∉
        Set.range (CliffordAlgebra.ι Q6) ∧
      cayleyRotorUnit Q6 hB hunit ∉ lipschitzGroup Q6 ∧
      cayleyRotor Q6 B6 ∉ spinGroup Q6 := by
  intro Q6 e B6
  let f : Fin 6 → (((Fin 6 → ℝ) × (Fin 0 → ℝ)) →ₗ[ℝ] ℝ) := fun i =>
    { toFun := fun x => x.1 i, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  apply sixPlane_cayleyRotor_not_mem_spinGroup Q6 e f
  · intro i j hij
    exact realQuad_basis_isOrtho hij
  · intro i j
    simp [f, e, Pi.single_apply]
  · exact realQuad_basis_sq 0
  · exact realQuad_basis_sq 1
  · dsimp only [e]; rw [realQuad_basis_sq 2, realQuad_basis_sq 3, mul_one]
  · dsimp only [e]; rw [realQuad_basis_sq 4, realQuad_basis_sq 5, mul_one]

/-- Fast matrix single-entry helper avoiding `fin_cases` on `Fin 10`. -/
private lemma single_mul_single_eq {n : ℕ} (a b c d : Fin n) (r s : ℝ) :
    Matrix.single a b r * Matrix.single c d s =
      if b = c then Matrix.single a d (r * s) else 0 := by
  ext i j
  simp only [Matrix.mul_apply]
  split_ifs with hbc
  · subst hbc
    rw [Finset.sum_eq_single b]
    · simp only [Matrix.single_apply]
      by_cases hi : a = i <;> by_cases hj : d = j <;> simp [hi, hj]
    · intro k _ hk
      simp only [Matrix.single_apply]
      by_cases hbk : b = k
      · exact absurd hbk.symm hk
      · simp [hbk]
    · intro h; exact absurd (Finset.mem_univ b) h
  · simp only [Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    simp only [Matrix.single_apply]
    by_cases hk1 : b = k
    · subst hk1; simp [Ne.symm hbc]
    · simp [hk1]

private lemma diagonal_mul_single_eq {n : ℕ} (d : Fin n → ℝ) (a b : Fin n) (r : ℝ) :
    Matrix.diagonal d * Matrix.single a b r = Matrix.single a b (d a * r) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single a]
  · by_cases hi : a = i
    · subst hi
      by_cases hj : b = j <;> simp [hj]
    · simp [hi, Ne.symm hi]
  · intro k _ hk; simp [hk.symm]
  · intro h; exact absurd (Finset.mem_univ a) h

private lemma single_mul_diagonal_eq {n : ℕ} (d : Fin n → ℝ) (a b : Fin n) (r : ℝ) :
    Matrix.single a b r * Matrix.diagonal d = Matrix.single a b (r * d b) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single b]
  · by_cases hi : a = i <;> by_cases hj : b = j <;> simp [hi, hj]
  · intro k _ hk; simp [hk.symm]
  · intro h; exact absurd (Finset.mem_univ b) h

/-- **Exact `Cl55` (`dim = 10`) Spin₀ vs SO₀ Obstruction**:
For `B₅₅ = ι55 (e_pos 0) * ι55 (e_pos 1) + ι55 (e_pos 2) * ι55 (e_pos 3) + ι55 (f_neg 0) * ι55 (f_neg 1)`:
1. `B₅₅ ∈ BivectorSubmodule Q55`, `IsUnit (1 + B₅₅)`, `cayleyRotor Q55 B₅₅ ∈ CliffordAlgebra.even Q55`,
   and `cayleyRotor Q55 B₅₅ * reverse (cayleyRotor Q55 B₅₅) = 1`.
2. **Yet** `cayleyRotor Q55 B₅₅ * ι55 (e_pos 0) * cayleyRotor Q55 (-B₅₅) ∉ Set.range ι55`,
   so `cayleyRotorUnit ∉ lipschitzGroup Q55` and `cayleyRotor Q55 B₅₅ ∉ spinGroup Q55` (`∉ Spin₀(5,5)`).
3. Meanwhile, its matrix vector-action generator `A₅₅ ∈ so(J55)` satisfies `(1 + t • A₅₅).det ≠ 0`
   for ALL `t : ℝ`, and `t ↦ matCayley (t • A₅₅)` is a continuous path from `1` to `matCayley A₅₅`
   inside `SO(J55)`, proving `matCayley A₅₅ ∈ SO₀(5,5)`! -/
theorem cl55_cayleyRotor_obstruction_vs_SO0 :
    let B55 : Cl55 :=
      ι55 (e_pos 0) * ι55 (e_pos 1) +
      ι55 (e_pos 2) * ι55 (e_pos 3) +
      ι55 (f_neg 0) * ι55 (f_neg 1)
    let J55 : Matrix (Fin 10) (Fin 10) ℝ :=
      Matrix.diagonal (fun i : Fin 10 => if i.val < 5 then (1 : ℝ) else -1)
    let A55 : Matrix (Fin 10) (Fin 10) ℝ :=
      (Matrix.single 1 0 1 - Matrix.single 0 1 1) +
      (Matrix.single 3 2 1 - Matrix.single 2 3 1) +
      (Matrix.single 5 6 1 - Matrix.single 6 5 1)
    (∃ (hB : B55 ∈ BivectorSubmodule Q55) (hunit : IsUnit (1 + B55)),
      cayleyRotor Q55 B55 ∈ CliffordAlgebra.even Q55 ∧
      cayleyRotor Q55 B55 * CliffordAlgebra.reverse (cayleyRotor Q55 B55) = 1 ∧
      cayleyRotor Q55 B55 * ι55 (e_pos 0) * cayleyRotor Q55 (-B55) ∉ Set.range ι55 ∧
      cayleyRotorUnit Q55 hB hunit ∉ lipschitzGroup Q55 ∧
      cayleyRotor Q55 B55 ∉ spinGroup Q55) ∧
    (IsSkewMetric J55 A55 ∧
      (∀ t : ℝ, (1 + t • A55).det ≠ 0) ∧
      (∀ t : ℝ, IsSpecialOrthogonalMetric J55 (matCayley (t • A55))) ∧
      Continuous (fun t : ℝ => matCayley (t • A55)) ∧
      matCayley ((0 : ℝ) • A55) = 1) := by
  intro B55 J55 A55
  let e6 : Fin 6 → V55 :=
    ![e_pos 0, e_pos 1, e_pos 2, e_pos 3, f_neg 0, f_neg 1]
  let f6 : Fin 6 → (V55 →ₗ[ℝ] ℝ) :=
    ![{ toFun := fun v => v.1 0, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl },
      { toFun := fun v => v.1 1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl },
      { toFun := fun v => v.1 2, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl },
      { toFun := fun v => v.1 3, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl },
      { toFun := fun v => v.2 0, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl },
      { toFun := fun v => v.2 1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }]
  have hf_ortho : ∀ i j : Fin 5, i ≠ j → Q55.IsOrtho (f_neg i) (f_neg j) := by
    intro i j hij
    rw [QuadraticMap.isOrtho_def]
    simp only [Q55_apply, f_neg, Prod.fst_add, Prod.snd_add, Pi.zero_apply, zero_add,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero, zero_sub]
    have hsum : ∑ k : Fin 5,
        ((if k = i then (1 : ℝ) else 0) + (if k = j then 1 else 0)) ^ 2 =
        (∑ k : Fin 5, (if k = i then (1 : ℝ) else 0) ^ 2) +
        (∑ k : Fin 5, (if k = j then (1 : ℝ) else 0) ^ 2) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hi : k = i
      · subst hi; simp [hij]
      · simp [hi]
    change -(∑ k : Fin 5, ((if k = i then (1 : ℝ) else 0) + (if k = j then 1 else 0)) ^ 2) =
      -(∑ k : Fin 5, (if k = i then (1 : ℝ) else 0) ^ 2) +
      -(∑ k : Fin 5, (if k = j then (1 : ℝ) else 0) ^ 2)
    rw [hsum]; ring
  have hQp : ∀ i : Fin 5, Q55 (e_pos i) = 1 := by
    intro i
    dsimp only [e_pos]
    simp only [Q55_apply, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, sub_zero]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hQn : ∀ i : Fin 5, Q55 (f_neg i) = -1 := by
    intro i
    dsimp only [f_neg]
    simp only [Q55_apply, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, zero_sub, neg_inj]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hCl : ∃ (hB : B55 ∈ BivectorSubmodule Q55) (hunit : IsUnit (1 + B55)),
      cayleyRotor Q55 B55 ∈ CliffordAlgebra.even Q55 ∧
      cayleyRotor Q55 B55 * CliffordAlgebra.reverse (cayleyRotor Q55 B55) = 1 ∧
      cayleyRotor Q55 B55 * ι55 (e_pos 0) * cayleyRotor Q55 (-B55) ∉ Set.range ι55 ∧
      cayleyRotorUnit Q55 hB hunit ∉ lipschitzGroup Q55 ∧
      cayleyRotor Q55 B55 ∉ spinGroup Q55 := by
    have he6_pos : ∀ (k : Fin 6) (hk : k.val < 4), e6 k = e_pos ⟨k.val, by omega⟩ := by
      intro k hk
      match k with
      | 0 | 1 | 2 | 3 => rfl
      | 4 | 5 => exact absurd hk (by decide)
    have he6_neg : ∀ (k : Fin 6) (hk : ¬ k.val < 4), e6 k = f_neg ⟨k.val - 4, by omega⟩ := by
      intro k hk
      match k with
      | 0 | 1 | 2 | 3 => exact absurd (by decide) hk
      | 4 | 5 => rfl
    have hf6_pos : ∀ (k : Fin 6) (hk : k.val < 4) (v : V55),
        f6 k v = v.1 ⟨k.val, by omega⟩ := by
      intro k hk v
      match k with
      | 0 | 1 | 2 | 3 => rfl
      | 4 | 5 => exact absurd hk (by decide)
    have hf6_neg : ∀ (k : Fin 6) (hk : ¬ k.val < 4) (v : V55),
        f6 k v = v.2 ⟨k.val - 4, by omega⟩ := by
      intro k hk v
      match k with
      | 0 | 1 | 2 | 3 => exact absurd (by decide) hk
      | 4 | 5 => rfl
    apply sixPlane_cayleyRotor_not_mem_spinGroup Q55 e6 f6
    · intro i j hij
      by_cases hi : i.val < 4 <;> by_cases hj : j.val < 4
      · rw [he6_pos i hi, he6_pos j hj]
        exact Q55_e_pos_isOrtho (fun h => hij (Fin.ext (by simpa using congrArg Fin.val h)))
      · rw [he6_pos i hi, he6_neg j hj]
        exact e_pos_ortho_f_neg _ _
      · rw [he6_neg i hi, he6_pos j hj]
        exact (e_pos_ortho_f_neg _ _).symm
      · rw [he6_neg i hi, he6_neg j hj]
        exact hf_ortho _ _ (fun h =>
          hij (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
    · intro i j
      by_cases hi : i.val < 4 <;> by_cases hj : j.val < 4
      · rw [hf6_pos i hi, he6_pos j hj]
        dsimp only [e_pos]
        simp only [show ((⟨i.val, by omega⟩ : Fin 5) = ⟨j.val, by omega⟩) ↔ i = j from
          by simp [Fin.ext_iff]]
      · rw [hf6_pos i hi, he6_neg j hj]
        simp [f_neg, ite_eq_right (fun h : i = j => absurd (h ▸ hi) hj)]
      · rw [hf6_neg i hi, he6_pos j hj]
        simp [e_pos, ite_eq_right (fun h : i = j => absurd (h ▸ hj) hi)]
      · rw [hf6_neg i hi, he6_neg j hj]
        dsimp only [f_neg]
        simp only [show ((⟨i.val - 4, by omega⟩ : Fin 5) = ⟨j.val - 4, by omega⟩) ↔
          i = j from by simp [Fin.ext_iff]; omega]
    · simp [e6, hQp]
    · simp [e6, hQp]
    · simp [e6, hQp]
    · simp [e6, hQn]
  refine ⟨hCl, ?_⟩
  have hJdet : J55.det ≠ 0 := by
    dsimp [J55]
    rw [Matrix.det_diagonal, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ,
      Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ,
      Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_one]
    norm_num
  have hSkew : IsSkewMetric J55 A55 := by
    dsimp [IsSkewMetric, A55, J55]
    simp only [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_single,
      add_mul, sub_mul, mul_add, mul_sub, single_mul_diagonal_eq, diagonal_mul_single_eq]
    have h0 : ((0 : Fin 10).val < 5) = true := by decide
    have h1 : ((1 : Fin 10).val < 5) = true := by decide
    have h2 : ((2 : Fin 10).val < 5) = true := by decide
    have h3 : ((3 : Fin 10).val < 5) = true := by decide
    have h5 : ((5 : Fin 10).val < 5) = false := by decide
    have h6 : ((6 : Fin 10).val < 5) = false := by decide
    simp only [h0, h1, h2, h3, h5, h6, ↓reduceIte, mul_one]
    norm_num
    abel
  let d_fixed : Fin 10 → ℝ := fun i =>
    if i = 4 ∨ i = 7 ∨ i = 8 ∨ i = 9 then 1 else 0
  let P_fixed : Matrix (Fin 10) (Fin 10) ℝ := Matrix.diagonal d_fixed
  let invT (t : ℝ) : Matrix (Fin 10) (Fin 10) ℝ :=
    (1 + t ^ 2)⁻¹ • (1 - t • A55 + (t ^ 2) • P_fixed)
  have hA55_sq : A55 * A55 = P_fixed - 1 := by
    dsimp [A55]
    simp only [add_mul, sub_mul, mul_add, mul_sub, single_mul_single_eq]
    norm_num
    ext i j
    simp only [P_fixed, d_fixed, Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply,
      Matrix.one_apply, Matrix.diagonal_apply, Matrix.single_apply]
    by_cases hij : i = j
    · subst hij
      fin_cases i <;> simp
    · have hs0 : ∀ a : Fin 10, ∀ r : ℝ, (if a = i ∧ a = j then r else 0) = 0 :=
        fun a r => ite_eq_right (fun ⟨h1, h2⟩ => absurd (h1.symm.trans h2) hij)
      simp only [hs0, ite_eq_right hij]
      ring
  have hA55_P : A55 * P_fixed = 0 := by
    dsimp [A55, P_fixed]
    simp only [add_mul, sub_mul, single_mul_diagonal_eq]
    simp [d_fixed]
  have hinvT : ∀ t : ℝ, (1 + t • A55) * invT t = 1 := by
    intro t
    have hpos : 1 + t ^ 2 ≠ 0 := by positivity
    have h1a : (1 + t • A55) * (1 - t • A55) = 1 - (t ^ 2) • (A55 * A55) := by
      rw [add_mul, mul_sub, mul_sub, one_mul, mul_one, mul_smul_comm, one_mul,
        smul_mul_smul_comm, ← sq]
      abel
    have h1b : (1 + t • A55) * ((t ^ 2) • P_fixed) = (t ^ 2) • P_fixed := by
      rw [add_mul, one_mul, smul_mul_assoc, mul_smul_comm, hA55_P, smul_zero, smul_zero, add_zero]
    have h1 : (1 + t • A55) * (1 - t • A55 + (t ^ 2) • P_fixed) =
        (1 + t ^ 2) • (1 : Matrix (Fin 10) (Fin 10) ℝ) := by
      rw [mul_add (1 + t • A55), h1a, h1b, hA55_sq, smul_sub, add_smul, one_smul]
      abel
    dsimp [invT]
    rw [mul_smul_comm, h1, smul_smul, inv_mul_cancel₀ hpos, one_smul]
  have hdet_t : ∀ t : ℝ, (1 + t • A55).det ≠ 0 := by
    intro t h0
    have h1 := congrArg Matrix.det (hinvT t)
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
    exact zero_ne_one h1
  have hSkew_t : ∀ t : ℝ, IsSkewMetric J55 (t • A55) := by
    intro t
    change (t • A55)ᵀ * J55 + J55 * (t • A55) = 0
    rw [Matrix.transpose_smul, smul_mul_assoc, mul_smul_comm, ← smul_add, hSkew, smul_zero]
  have hSO_t : ∀ t : ℝ, IsSpecialOrthogonalMetric J55 (matCayley (t • A55)) :=
    fun t => (matCayley_mem_SO hJdet (hSkew_t t) (hdet_t t)).1
  have hmatCayley_eq : ∀ t : ℝ, matCayley (t • A55) = (1 - t • A55) * invT t := by
    intro t
    have hi : (1 + t • A55)⁻¹ = invT t := Matrix.inv_eq_right_inv (hinvT t)
    rw [matCayley, hi]
  have hcont : Continuous (fun t : ℝ => matCayley (t • A55)) := by
    simp_rw [hmatCayley_eq]
    have hcont_denom : Continuous (fun t : ℝ => (1 + t ^ 2)⁻¹) :=
      Continuous.inv₀ (continuous_const.add (continuous_pow 2)) fun t => by
        have hpos : 0 < 1 + t ^ 2 := by positivity
        exact hpos.ne'
    have hcont_left : Continuous (fun t : ℝ => (1 : Matrix (Fin 10) (Fin 10) ℝ) - t • A55) :=
      continuous_const.sub (continuous_id.smul continuous_const)
    have hcont_right : Continuous invT :=
      hcont_denom.smul ((continuous_const.sub (continuous_id.smul continuous_const)).add
        ((continuous_pow 2).smul continuous_const))
    exact hcont_left.mul hcont_right
  have h0 : matCayley ((0 : ℝ) • A55) = 1 := by
    simp [matCayley]
  exact ⟨hSkew, hdet_t, hSO_t, hcont, h0⟩

end DimFourAndSixObstruction

/-! ## Section 5: Conformal Compactification `ℝ^{p,q} ↪ Q^{p,q} ⊂ ℙ(ℝ^{p+1,q+1})` & Bridges -/

section ConformalCompactification

/-- Real pseudo-Euclidean carrier `ℝ^{p,q} = (Fin p → ℝ) × (Fin q → ℝ)`. -/
abbrev PQVec (p q : ℕ) := (Fin p → ℝ) × (Fin q → ℝ)

/-- Extended conformal carrier `ℝ^{p,q} × ℝ × ℝ` with `(x, u, w)` coordinates. -/
abbrev ExtCarrier (p q : ℕ) := PQVec p q × ℝ × ℝ

/-- Hyperbolic plane quadratic form `u * w` on `ℝ × ℝ`. -/
def hypPlaneQuad : QuadraticForm ℝ (ℝ × ℝ) :=
  QuadraticMap.linMulLin (LinearMap.fst ℝ ℝ ℝ) (LinearMap.snd ℝ ℝ ℝ)

@[simp] theorem hypPlaneQuad_apply (p : ℝ × ℝ) : hypPlaneQuad p = p.1 * p.2 := rfl

/-- Extended conformal quadratic form `Q_ext(x, u, w) = Q_{p,q}(x) + u * w`. -/
def extQuad (p q : ℕ) : QuadraticForm ℝ (ExtCarrier p q) :=
  (realQuad p q).comp (LinearMap.fst ℝ (PQVec p q) (ℝ × ℝ)) +
    hypPlaneQuad.comp (LinearMap.snd ℝ (PQVec p q) (ℝ × ℝ))

@[simp] theorem extQuad_apply (p q : ℕ) (z : ExtCarrier p q) :
    extQuad p q z = realQuad p q z.1 + z.2.1 * z.2.2 := rfl

/-- Explicit quadratic isometry identifying `(ExtCarrier p q, extQuad p q)` with
`((Fin (p + 1) → ℝ) × (Fin (q + 1) → ℝ), realQuad (p + 1) (q + 1))`. -/
def extQuadIsometry (p q : ℕ) :
    (extQuad p q).IsometryEquiv (realQuad (p + 1) (q + 1)) where
  toFun z := (Fin.cons ((z.2.1 + z.2.2) / 2) z.1.1, Fin.cons ((z.2.1 - z.2.2) / 2) z.1.2)
  invFun y := ((Fin.tail y.1, Fin.tail y.2), (y.1 0 + y.2 0, y.1 0 - y.2 0))
  left_inv z := by
    rcases z with ⟨⟨x1, x2⟩, ⟨u, w⟩⟩
    ext i
    · simp [Fin.tail_cons]
    · simp [Fin.tail_cons]
    · simp; ring
    · simp; ring
  right_inv y := by
    rcases y with ⟨y1, y2⟩
    apply Prod.ext <;> funext i <;>
      refine Fin.cases (by simp) (fun j => by simp [Fin.tail]) i
  map_add' z₁ z₂ := by
    apply Prod.ext <;> funext i <;>
      refine Fin.cases (by simp; ring) (fun j => by simp) i
  map_smul' c z := by
    apply Prod.ext <;> funext i <;>
      refine Fin.cases (by simp; ring) (fun j => by simp) i
  map_app' z := by
    rcases z with ⟨⟨x1, x2⟩, ⟨u, w⟩⟩
    simp only [extQuad_apply, realQuad, QuadraticMap.prod_apply, neg_apply, posQuad,
      QuadraticMap.pi_apply, QuadraticMap.sq_apply, Fin.sum_univ_succ, Fin.cons_zero,
      Fin.cons_succ]
    ring

/-- Conformal null lift `κ(x) = (x, 1, -Q_{p,q}(x))` in `ExtCarrier p q`. -/
def conformalLift (p q : ℕ) (x : PQVec p q) : ExtCarrier p q :=
  (x, 1, -realQuad p q x)

@[simp] theorem extQuad_conformalLift (p q : ℕ) (x : PQVec p q) :
    extQuad p q (conformalLift p q x) = 0 := by
  simp [conformalLift, extQuad_apply]

theorem conformalLift_ne_zero (p q : ℕ) (x : PQVec p q) :
    conformalLift p q x ≠ 0 := by
  intro h
  have hu := congrArg (fun z : ExtCarrier p q => z.2.1) h
  norm_num [conformalLift] at hu

/-- Induced point of the projective null quadric `Q^{p,q} = TwistorSpace (extQuad p q)`. -/
def conformalCompactPoint (p q : ℕ) (x : PQVec p q) : TwistorSpace (extQuad p q) :=
  twistorMk (extQuad p q) (conformalLift p q x)
    (conformalLift_ne_zero p q x) (extQuad_conformalLift p q x)

/-- Transported point of `TwistorSpace (realQuad (p + 1) (q + 1))`. -/
def conformalCompactPointPQ (p q : ℕ) (x : PQVec p q) :
    TwistorSpace (realQuad (p + 1) (q + 1)) :=
  twistorMk (realQuad (p + 1) (q + 1))
    (extQuadIsometry p q (conformalLift p q x))
    (fun h => conformalLift_ne_zero p q x ((extQuadIsometry p q).injective (by simpa using h)))
    (by rw [(extQuadIsometry p q).map_app, extQuad_conformalLift])

/-- Injectivity of the conformal compactification `ℝ^{p,q} ↪ Q^{p,q}`. -/
theorem conformalCompactPoint_injective (p q : ℕ) :
    Function.Injective (conformalCompactPoint p q) := by
  intro x y hxy
  have hproj :
      Projectivization.mk ℝ (conformalLift p q x) (conformalLift_ne_zero p q x) =
        Projectivization.mk ℝ (conformalLift p q y) (conformalLift_ne_zero p q y) :=
    congrArg Subtype.val hxy
  rcases (Projectivization.mk_eq_mk_iff ℝ (conformalLift p q x) (conformalLift p q y)
      (conformalLift_ne_zero p q x) (conformalLift_ne_zero p q y)).1 hproj with
    ⟨c, hc⟩
  rw [Units.smul_def] at hc
  have hu := congrArg (fun z : ExtCarrier p q => z.2.1) hc
  have hc1 : (c : ℝ) = 1 := by simpa [conformalLift] using hu
  have hv : conformalLift p q x = conformalLift p q y := by
    have : conformalLift p q y = conformalLift p q x := by simpa [hc1] using hc
    exact this.symm
  exact congrArg Prod.fst hv

theorem conformalCompactPointPQ_injective (p q : ℕ) :
    Function.Injective (conformalCompactPointPQ p q) := by
  intro x y hxy
  have hproj :
      Projectivization.mk ℝ (extQuadIsometry p q (conformalLift p q x))
        (fun h => conformalLift_ne_zero p q x ((extQuadIsometry p q).injective (by simpa using h))) =
      Projectivization.mk ℝ (extQuadIsometry p q (conformalLift p q y))
        (fun h => conformalLift_ne_zero p q y ((extQuadIsometry p q).injective (by simpa using h))) :=
    congrArg Subtype.val hxy
  rcases (Projectivization.mk_eq_mk_iff ℝ _ _ _ _).1 hproj with ⟨c, hc⟩
  rw [Units.smul_def, ← map_smul (extQuadIsometry p q)] at hc
  have hlift := (extQuadIsometry p q).injective hc
  have hu := congrArg (fun z : ExtCarrier p q => z.2.1) hlift
  have hc1 : (c : ℝ) = 1 := by simpa [conformalLift] using hu
  have hv : conformalLift p q x = conformalLift p q y := by
    have : conformalLift p q y = conformalLift p q x := by simpa [hc1] using hlift
    exact this.symm
  exact congrArg Prod.fst hv

/-- Projective infinity / horizon divisor `{u = 0}` on `Q^{p,q} = TwistorSpace (extQuad p q)`. -/
def IsHorizonDivisor (p q : ℕ) (P : TwistorSpace (extQuad p q)) : Prop :=
  Projectivization.lift
    (f := fun z : { z : ExtCarrier p q // z ≠ 0 } => z.1.2.1 = 0)
    (hf := by
      intro a b t ht
      apply propext
      have ht0 : t ≠ 0 := by
        intro hz
        have : (a : ExtCarrier p q) = 0 := by simpa [hz] using ht
        exact a.2 this
      have hu : a.1.2.1 = t * b.1.2.1 := by
        have := congrArg (fun z : ExtCarrier p q => z.2.1) ht
        simpa [smul_eq_mul] using this
      rw [hu, mul_eq_zero, or_iff_right_of_imp (fun h => absurd h ht0)])
    P.1

@[simp] theorem isHorizonDivisor_mk_iff (p q : ℕ) (z : ExtCarrier p q) (hz : z ≠ 0)
    (hnull : extQuad p q z = 0) :
    IsHorizonDivisor p q (twistorMk (extQuad p q) z hz hnull) ↔ z.2.1 = 0 := by
  simp [IsHorizonDivisor, twistorMk, Projectivization.lift_mk]

/-- Bruhat cell dichotomy on `Q^{p,q}`: every point of `TwistorSpace (extQuad p q)` lies
either in the boundary/horizon divisor `{u = 0}` or in the image of `conformalCompactPoint p q`
(`{u ≠ 0}`), and the two sets are disjoint. -/
theorem twistorSpace_extQuad_bruhat_dichotomy (p q : ℕ)
    (P : TwistorSpace (extQuad p q)) :
    (IsHorizonDivisor p q P ∨ ∃ x : PQVec p q, conformalCompactPoint p q x = P) ∧
    (∀ x : PQVec p q, ¬ IsHorizonDivisor p q (conformalCompactPoint p q x)) := by
  refine ⟨?_, ?_⟩
  · rcases P with ⟨p0, hp0⟩
    induction p0 using Projectivization.ind with | h z hz =>
    have hnull : extQuad p q z = 0 := (isNull_mk_iff (extQuad p q) z hz).mp hp0
    by_cases hu : z.2.1 = 0
    · left
      exact (isHorizonDivisor_mk_iff p q z hz hnull).mpr hu
    · right
      refine ⟨z.2.1⁻¹ • z.1, Subtype.ext ?_⟩
      change Projectivization.mk ℝ (conformalLift p q (z.2.1⁻¹ • z.1)) _ =
        Projectivization.mk ℝ z hz
      rw [Projectivization.mk_eq_mk_iff]
      refine ⟨(Units.mk0 z.2.1 hu)⁻¹, ?_⟩
      have hw : z.2.2 = - (z.2.1⁻¹ * realQuad p q z.1) := by
        have heq : realQuad p q z.1 + z.2.1 * z.2.2 = 0 := hnull
        field_simp [hu]
        linarith
      rcases z with ⟨⟨x1, x2⟩, u, w⟩
      have hq_smul : realQuad p q (u⁻¹ • (x1, x2)) = (u⁻¹) ^ 2 * realQuad p q (x1, x2) := by
        rw [QuadraticMap.map_smul, smul_eq_mul, ← sq]
      have hcinv : (↑((Units.mk0 u hu)⁻¹) : ℝ) = u⁻¹ := rfl
      simp only [Units.smul_def, conformalLift, Prod.smul_mk, smul_eq_mul] at hw ⊢
      rw [hcinv]
      apply Prod.ext
      · rfl
      · apply Prod.ext
        · exact inv_mul_cancel₀ hu
        · dsimp only
          rw [← Prod.smul_mk u⁻¹ x1 x2, hq_smul, hw]
          ring
  · intro x hhor
    rw [conformalCompactPoint, isHorizonDivisor_mk_iff] at hhor
    norm_num [conformalLift] at hhor

/-- Conformal inversion `(x, u, w) ↦ (x, w, u)` as an isometry of `extQuad p q`. -/
def conformalInversion (p q : ℕ) : (extQuad p q).IsometryEquiv (extQuad p q) where
  toFun z := (z.1, z.2.2, z.2.1)
  invFun z := (z.1, z.2.2, z.2.1)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_app' z := by simp [extQuad_apply, mul_comm]

/-- Action of `conformalInversion` on `TwistorSpace (extQuad p q)`. -/
def conformalInversionTwistor (p q : ℕ) (P : TwistorSpace (extQuad p q)) :
    TwistorSpace (extQuad p q) :=
  ⟨Projectivization.map (conformalInversion p q).toLinearEquiv.toLinearMap
      (LinearEquiv.injective (conformalInversion p q).toLinearEquiv) P.1, by
    rcases P with ⟨p0, hp0⟩
    induction p0 using Projectivization.ind with | h z hz =>
    have hnull : extQuad p q z = 0 := (isNull_mk_iff (extQuad p q) z hz).mp hp0
    rw [Projectivization.map_mk, isNull_mk_iff]
    change extQuad p q (conformalInversion p q z) = 0
    rw [(conformalInversion p q).map_app, hnull]⟩

/-- Conformal inversion maps `conformalCompactPoint p q x` onto the infinity divisor `{u = 0}`
if and only if `x` lies on the lightcone `realQuad p q x = 0`. -/
theorem conformalInversion_hits_horizon_iff (p q : ℕ) (x : PQVec p q) :
    IsHorizonDivisor p q (conformalInversionTwistor p q (conformalCompactPoint p q x)) ↔
      realQuad p q x = 0 := by
  have hmk : conformalInversionTwistor p q (conformalCompactPoint p q x) =
      twistorMk (extQuad p q) ((conformalInversion p q).toLinearEquiv (conformalLift p q x))
        (fun h => conformalLift_ne_zero p q x
          ((conformalInversion p q).toLinearEquiv.injective (by simpa using h)))
        (by
          change extQuad p q (conformalInversion p q (conformalLift p q x)) = 0
          rw [(conformalInversion p q).map_app, extQuad_conformalLift]) := by
    apply Subtype.ext
    exact Projectivization.map_mk
      (conformalInversion p q).toLinearEquiv.toLinearMap
      (LinearEquiv.injective (conformalInversion p q).toLinearEquiv)
      (conformalLift p q x) (conformalLift_ne_zero p q x)
  rw [hmk, isHorizonDivisor_mk_iff]
  change -realQuad p q x = 0 ↔ realQuad p q x = 0
  exact neg_eq_zero

/-! ### Bridges to `Cl55MinkowskiCelestialSlice`, `SplitSignatureConformalChart`, and `CayleyPenrose` -/

/-- Embed `(Fin 1 → ℝ) × (Fin 3 → ℝ) × ℝ × ℝ` (`ℝ^{2,4}`) isometrically into `V55` (`ℝ^{5,5}`)
via `extQuadIsometry 1 3` followed by coordinate inclusion `(2,4) ↪ (5,5)`. -/
def embedExt13ToV55 : ExtCarrier 1 3 →ₗ[ℝ] V55 where
  toFun z :=
    let y := extQuadIsometry 1 3 z
    (![y.1 0, y.1 1, 0, 0, 0], ![y.2 0, y.2 1, y.2 2, y.2 3, 0])
  map_add' z₁ z₂ := by
    rw [map_add (extQuadIsometry 1 3)]
    apply Prod.ext <;> funext i <;> fin_cases i <;> simp
  map_smul' c z := by
    rw [map_smul (extQuadIsometry 1 3)]
    apply Prod.ext <;> funext i <;> fin_cases i <;> simp

theorem Q55_embedExt13ToV55 (z : ExtCarrier 1 3) :
    Q55 (embedExt13ToV55 z) = extQuad 1 3 z := by
  have hiso : realQuad 2 4 (extQuadIsometry 1 3 z) = extQuad 1 3 z :=
    (extQuadIsometry 1 3).map_app z
  dsimp only [realQuad, posQuad] at hiso
  simp only [QuadraticMap.prod_apply, neg_apply, QuadraticMap.pi_apply, QuadraticMap.sq_apply,
    Fin.sum_univ_two, Fin.sum_univ_four] at hiso
  dsimp only [embedExt13ToV55, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [Q55_apply, Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  rw [← hiso]
  ring

theorem embedExt13ToV55_injective : Function.Injective embedExt13ToV55 := by
  intro z₁ z₂ h
  apply (extQuadIsometry 1 3).injective
  ext i
  · fin_cases i
    · exact congrFun (congrArg Prod.fst h) 0
    · exact congrFun (congrArg Prod.fst h) 1
  · fin_cases i
    · exact congrFun (congrArg Prod.snd h) 0
    · exact congrFun (congrArg Prod.snd h) 1
    · exact congrFun (congrArg Prod.snd h) 2
    · exact congrFun (congrArg Prod.snd h) 3

/-- Bridge to `Cl55MinkowskiCelestialSlice`: embedding `(1,3)` Minkowski spacetime into
`TwistorSpace Q55` via `conformalLift 1 3`, plus matching the `{u = 0}` null celestial vectors. -/
def conformalLift13ToTwistor55 (x : Cl55MinkowskiCelestialSlice.Minkowski13) :
    TwistorSpace Q55 :=
  let xp : PQVec 1 3 := (fun _ => x.1, x.2)
  twistorMk Q55 (embedExt13ToV55 (conformalLift 1 3 xp))
    (fun h => conformalLift_ne_zero 1 3 xp (embedExt13ToV55_injective (by simpa using h)))
    (by rw [Q55_embedExt13ToV55, extQuad_conformalLift])

theorem celestialNullPoint_matches_horizon_u_zero (x : Cl55MinkowskiCelestialSlice.CelestialSphere) :
    let xp : PQVec 1 3 := (fun _ => 1, x.1)
    Q55 (embedExt13ToV55 (xp, 0, 0)) = 0 ∧
      Q55 (Cl55MinkowskiCelestialSlice.celestialVector x) = 0 := by
  intro xp
  refine ⟨?_, Cl55MinkowskiCelestialSlice.Q55_celestialVector x⟩
  rw [Q55_embedExt13ToV55, extQuad_apply]
  have hq : realQuad 1 3 xp = 0 := by
    dsimp only [xp, realQuad, posQuad]
    simp only [QuadraticMap.prod_apply, neg_apply, QuadraticMap.pi_apply, QuadraticMap.sq_apply,
      Fin.sum_univ_one, Fin.sum_univ_three]
    have hx : (x.1 0) ^ 2 + (x.1 1) ^ 2 + (x.1 2) ^ 2 = 1 := by
      simpa [Fin.sum_univ_three] using x.2
    linarith
  rw [hq, mul_zero, add_zero]

/-- Bridge to `SplitSignatureConformalChart`: linear equivalence `Spacetime22 ≃ₗ[ℝ] PQVec 2 2`. -/
def spacetime22EquivPQ22 :
    SplitSignatureConformalChart.Spacetime22 ≃ₗ[ℝ] PQVec 2 2 where
  toFun x := (![(x 0 0 + x 1 1) / 2, (x 0 1 - x 1 0) / 2],
              ![(x 0 0 - x 1 1) / 2, (x 0 1 + x 1 0) / 2])
  invFun p := ![![p.1 0 + p.2 0, p.1 1 + p.2 1],
                ![p.2 1 - p.1 1, p.1 0 - p.2 0]]
  left_inv x := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  right_inv p := by
    rcases p with ⟨p1, p2⟩
    ext i <;> fin_cases i <;> simp <;> ring
  map_add' x y := by ext i <;> fin_cases i <;> simp <;> ring
  map_smul' c x := by ext i <;> fin_cases i <;> simp <;> ring

theorem realQuad22_spacetime22 (x : SplitSignatureConformalChart.Spacetime22) :
    realQuad 2 2 (spacetime22EquivPQ22 x) =
      SplitSignatureConformalChart.spacetimeQuadratic x := by
  change realQuad 2 2 (![(x 0 0 + x 1 1) / 2, (x 0 1 - x 1 0) / 2],
      ![(x 0 0 - x 1 1) / 2, (x 0 1 + x 1 0) / 2]) =
    SplitSignatureConformalChart.spacetimeQuadratic x
  dsimp only [realQuad, posQuad]
  simp [QuadraticMap.prod_apply, neg_apply, QuadraticMap.pi_apply, QuadraticMap.sq_apply,
    SplitSignatureConformalChart.spacetimeQuadratic, Fin.sum_univ_two]
  ring

/-- Quadratic isometry between `extQuad 2 2` and `SplitSignatureConformalChart.splitQuadratic`
intertwining `conformalLift 2 2` with `SplitSignatureConformalChart.conformalChart`. -/
def extQuad22EquivSplit63 :
    (extQuad 2 2).IsometryEquiv SplitSignatureConformalChart.splitQuadratic where
  toFun z :=
    let x := spacetime22EquivPQ22.symm z.1
    ![x 0 0, x 1 1, x 0 1, x 1 0, (z.2.1 + z.2.2) / 2, (z.2.1 - z.2.2) / 2]
  invFun X :=
    (spacetime22EquivPQ22 (SplitSignatureConformalChart.spacetimeFromSplit X),
     X 4 + X 5, X 4 - X 5)
  left_inv z := by
    rcases z with ⟨p, u, w⟩
    have hp := spacetime22EquivPQ22.apply_symm_apply p
    have hst : SplitSignatureConformalChart.spacetimeFromSplit
        ![(spacetime22EquivPQ22.symm p) 0 0, (spacetime22EquivPQ22.symm p) 1 1,
          (spacetime22EquivPQ22.symm p) 0 1, (spacetime22EquivPQ22.symm p) 1 0,
          (u + w) / 2, (u - w) / 2] = spacetime22EquivPQ22.symm p := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [SplitSignatureConformalChart.spacetimeFromSplit]
    apply Prod.ext
    · exact (congrArg spacetime22EquivPQ22 hst).trans hp
    · apply Prod.ext <;> (dsimp; ring)
  right_inv X := by
    dsimp only
    have hsp : (spacetime22EquivPQ22.symm
        (spacetime22EquivPQ22 (SplitSignatureConformalChart.spacetimeFromSplit X))) =
        SplitSignatureConformalChart.spacetimeFromSplit X :=
      spacetime22EquivPQ22.symm_apply_apply _
    rw [hsp]
    ext i
    fin_cases i <;> simp [SplitSignatureConformalChart.spacetimeFromSplit]
  map_add' z₁ z₂ := by
    ext i
    fin_cases i <;> first | (simp; done) | (simp; ring)
  map_smul' c z := by
    ext i
    fin_cases i <;> first | (simp; done) | (simp; ring)
  map_app' z := by
    have hq : realQuad 2 2 z.1 =
        SplitSignatureConformalChart.spacetimeQuadratic (spacetime22EquivPQ22.symm z.1) := by
      rw [← realQuad22_spacetime22, spacetime22EquivPQ22.apply_symm_apply]
    dsimp only
    simp only [extQuad_apply, SplitSignatureConformalChart.splitQuadratic_apply,
      SplitSignatureConformalChart.splitQuadraticFun, hq,
      SplitSignatureConformalChart.spacetimeQuadratic]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring

theorem extQuad22EquivSplit63_conformalLift
    (x : SplitSignatureConformalChart.Spacetime22) :
    extQuad22EquivSplit63 (conformalLift 2 2 (spacetime22EquivPQ22 x)) =
      SplitSignatureConformalChart.conformalChart x := by
  change (let y := spacetime22EquivPQ22.symm (conformalLift 2 2 (spacetime22EquivPQ22 x)).1
    ![y 0 0, y 1 1, y 0 1, y 1 0,
      ((conformalLift 2 2 (spacetime22EquivPQ22 x)).2.1 +
        (conformalLift 2 2 (spacetime22EquivPQ22 x)).2.2) / 2,
      ((conformalLift 2 2 (spacetime22EquivPQ22 x)).2.1 -
        (conformalLift 2 2 (spacetime22EquivPQ22 x)).2.2) / 2]) =
    SplitSignatureConformalChart.conformalChart x
  simp only [conformalLift, LinearEquiv.symm_apply_apply, realQuad22_spacetime22,
    SplitSignatureConformalChart.conformalChart]
  ext i
  fin_cases i <;> first | (simp; done) | (simp; ring)

/-- Bridge to `CayleyPenroseUnitaryHopf` and `CayleyPenroseCompactification`: the two
`cayleyPenrose` definitions agree identically on `ComplexSpacetime`, satisfy the Cayley big-cell
condition `(1 - U).det ≠ 0`, and its infinity horizon `(1 - U).det = 0` is the `+1`
eigenspace of `U` (equivalently `-1` eigenspace of `-U`). -/
theorem cayleyPenrose_bridge_and_horizon
    (X : InfoGeometry.Twistor.PenroseIncidence.ComplexSpacetime)
    (hX : X.IsHermitian) :
    CayleyPenroseUnitaryHopf.cayleyPenrose X =
      CayleyPenroseCompactification.cayleyPenrose X ∧
    ((1 : InfoGeometry.Twistor.PenroseIncidence.ComplexSpacetime) -
      CayleyPenroseCompactification.cayleyPenrose X).det ≠ 0 ∧
    (∀ U : InfoGeometry.Twistor.PenroseIncidence.ComplexSpacetime,
      ((1 : InfoGeometry.Twistor.PenroseIncidence.ComplexSpacetime) - U).det = 0 ↔
        ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ (-U) *ᵥ v = -v) := by
  refine ⟨rfl, CayleyPenroseCompactification.one_sub_cayleyPenrose_det_ne_zero hX, ?_⟩
  intro U
  have hsub : (1 : InfoGeometry.Twistor.PenroseIncidence.ComplexSpacetime) - U = 1 + (-U) := by
    rw [sub_eq_add_neg]
  rw [hsub, Matrix.exists_mulVec_eq_zero_iff.symm]
  constructor
  · rintro ⟨v, hv0, hv⟩
    refine ⟨v, hv0, ?_⟩
    have hadd : v + (-U) *ᵥ v = 0 := by
      simpa [Matrix.add_mulVec, Matrix.one_mulVec] using hv
    exact eq_neg_of_add_eq_zero_right hadd
  · rintro ⟨v, hv0, hv⟩
    refine ⟨v, hv0, ?_⟩
    have hadd : v + (-U) *ᵥ v = 0 := by
      rw [hv, add_neg_cancel]
    simpa [Matrix.add_mulVec, Matrix.one_mulVec] using hadd

end ConformalCompactification

end InfoGeometry.Twistor.CliffordCayleyHestenesConformal
