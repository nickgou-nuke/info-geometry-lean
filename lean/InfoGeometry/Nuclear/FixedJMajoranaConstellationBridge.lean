/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import InfoGeometry.Canonical.MajoranaSpinCoherentVietaBridge
import InfoGeometry.Nuclear.MajoranaConstellationMultipoles
import InfoGeometry.Physics.NeutronStabilizationPauliBridge
import InfoGeometry.Physics.NuclearSymmetrySectors
import InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge
import InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge

/-!
# Fixed-j Spin Sectors and Majorana Stellar Constellations on S² ≃ ℂℙ¹

Formalizes Milestone M2: attaching Majorana stellar constellations (`2j` stars on `S² ≃ ℂℙ¹`)
to individual fixed-`j` spin sectors of a multi-sector many-body Hilbert space rather than
collapsing multi-sector many-body states into a single constellation.

1. **Fixed-`j` Spin Sector Carrier & Casimir (`FixedJSpinSector`)**:
   - `SpinSector twoJ := Fin (twoJ + 1) → ℂ` and `spinCasimirValue twoJ = j(j+1)` (reusing
     `NuclearSymmetrySectors.spinCasimir`), matching `ErlangenNuclearSpacetimeBridge.effectiveSpin`.
   - `MultiSpinSectorSpace Jset mult`, sector projectors `spinSectorProjector`, Casimir operator
     `spinSectorCasimirOp`, and linear embedding into the uniform ambient carrier of
     `NuclearSymmetrySectors.sectorProjector` / `sectorSymmetry`.
2. **Per-Sector Majorana Constellations (`MajoranaConstellationAttachment`)**:
   - Homogenized Majorana polynomial `homogMajoranaPoly` supporting arbitrary root multiplicity and
     `∞` (`none`) stars at the South Pole `(0, 0, -1)`.
   - `FixedJMajoranaConstellation twoJ` bundling a nonzero `SpinSector twoJ` state, affine/South-Pole
     `Fin twoJ → Option ℂ` stars, unit `S²` vectors, and exact homogeneous Vieta factorization.
   - Constructors via `vietaKet`, `spinCoherentUnnorm`, `spin1VietaKet`, stars at `∞`, and exact
     spin-2 (`twoJ = 4`) multipole signatures matching `MajoranaConstellationMultipoles`
     (`axialK0`, `triaxialSquare`, `tetrahedron`).
3. **`SU(2) → SO(3)` Double-Cover & Time-Reversal Covariance (`SU2AndTimeReversalCovariance`)**:
   - `su2ActAffine` chordal overlap preservation via `mobiusSU2_preserves_chordal_overlap`.
   - Exact `su2AdjointVec` ↔ `stereoS2` equivariance via Pauli spinor conjugation, `SU(2)` sign
     invariance (`g ↦ -g`), and `timeRev2` antipodal star inversion.
4. **Multi-Sector Non-Collapse (`MultiSectorNonCollapse`)**:
   - Proves `mixed_spin_sectors_not_casimir_eigenstate`: a state supported on two distinct spin
     sectors `j₁ ≠ j₂` cannot be an eigenvector of `spinSectorCasimirOp`, so it cannot collapse
     to a single fixed-`j` Majorana constellation.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Nuclear.FixedJMajoranaConstellationBridge

open scoped BigOperators Matrix
open InfoGeometry.Canonical.MajoranaSpinCoherentVietaBridge
open InfoGeometry.Nuclear.MajoranaConstellationMultipoles
open InfoGeometry.Physics.NeutronStabilizationPauliBridge
open InfoGeometry.Physics.NuclearSymmetrySectors
open InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge
open InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge

-- ============================================================================
-- Section 1: Fixed-j Spin Sector Carrier, Casimir, and Multi-Sector Space
-- ============================================================================

section FixedJSpinSector

/-- Dicke spin-`j` carrier of dimension `2j + 1` indexed by `twoJ = 2j : ℕ`. -/
abbrev SpinSector (twoJ : ℕ) := Fin (twoJ + 1) → ℂ

/-- Spin Casimir eigenvalue `j(j + 1)` for `j = twoJ / 2`, reusing `NuclearSymmetrySectors`. -/
def spinCasimirValue (twoJ : ℕ) : ℝ :=
  InfoGeometry.Physics.NuclearSymmetrySectors.spinCasimir twoJ

theorem spinCasimirValue_eq (twoJ : ℕ) :
    spinCasimirValue twoJ = ((twoJ : ℝ) / 2) * ((twoJ : ℝ) / 2 + 1) := rfl

theorem spinCasimirValue_nonneg (twoJ : ℕ) : 0 ≤ spinCasimirValue twoJ := by
  unfold spinCasimirValue InfoGeometry.Physics.NuclearSymmetrySectors.spinCasimir
  positivity

theorem spinCasimirValue_injective : Function.Injective spinCasimirValue :=
  InfoGeometry.Physics.NuclearSymmetrySectors.spinCasimir_injective

/-- Inverting `spinCasimirValue twoJ` via `ErlangenNuclearSpacetimeBridge.effectiveSpin`
recovers the exact spin `j = twoJ / 2`. -/
theorem effectiveSpin_of_spinCasimirValue (twoJ : ℕ) :
    effectiveSpin (spinCasimirValue twoJ) = (twoJ : ℝ) / 2 := by
  have hspec := effectiveSpin_spec (spinCasimirValue_nonneg twoJ)
  have hnonneg : (0 : ℝ) ≤ (twoJ : ℝ) / 2 := by positivity
  have heq : ((twoJ : ℝ) / 2) * ((twoJ : ℝ) / 2 + 1) = spinCasimirValue twoJ := rfl
  exact (hspec.2.2 ((twoJ : ℝ) / 2) hnonneg heq).symm

/-- Direct sum of fixed-`j` spin sectors over `Jset : Finset ℕ` with per-sector
configuration multiplicity `mult twoJ`. -/
abbrev MultiSpinSectorSpace (Jset : Finset ℕ) (mult : ℕ → ℕ) :=
  (twoJ : Jset) → (Fin (mult twoJ.1) → SpinSector twoJ.1)

/-- Sector projector onto a single fixed-`j` subspace `s : Jset`, retaining its full
configuration multiplicity `Fin (mult s.1)`. -/
def spinSectorProjector (Jset : Finset ℕ) (mult : ℕ → ℕ) (s : Jset) :
    Module.End ℂ (MultiSpinSectorSpace Jset mult) :=
  (LinearMap.single ℂ (fun twoJ : Jset => Fin (mult twoJ.1) → SpinSector twoJ.1) s).comp
    (LinearMap.proj s)

@[simp] theorem spinSectorProjector_apply (Jset : Finset ℕ) (mult : ℕ → ℕ)
    (s : Jset) (Ψ : MultiSpinSectorSpace Jset mult) :
    spinSectorProjector Jset mult s Ψ = Pi.single s (Ψ s) := rfl

theorem spinSectorProjector_idempotent (Jset : Finset ℕ) (mult : ℕ → ℕ) (s : Jset) :
    spinSectorProjector Jset mult s * spinSectorProjector Jset mult s =
      spinSectorProjector Jset mult s := by
  apply LinearMap.ext
  intro Ψ
  simp

theorem spinSectorProjector_mul_eq_zero (Jset : Finset ℕ) (mult : ℕ → ℕ)
    {s t : Jset} (hst : s ≠ t) :
    spinSectorProjector Jset mult s * spinSectorProjector Jset mult t = 0 := by
  apply LinearMap.ext
  intro Ψ
  simp [hst]

theorem sum_spinSectorProjector (Jset : Finset ℕ) (mult : ℕ → ℕ) :
    (∑ s : Jset, spinSectorProjector Jset mult s) = 1 := by
  apply LinearMap.ext
  intro Ψ
  simp only [LinearMap.sum_apply, spinSectorProjector_apply, one_apply_eq_self]
  exact LinearMap.sum_single_apply
    (fun twoJ : Jset => Fin (mult twoJ.1) → SpinSector twoJ.1) Ψ

/-- Spin Casimir operator `J²` acting by `spinCasimirValue twoJ` on each fixed-`j` sector. -/
def spinSectorCasimirOp (Jset : Finset ℕ) (mult : ℕ → ℕ) :
    Module.End ℂ (MultiSpinSectorSpace Jset mult) :=
  LinearMap.pi fun twoJ => (spinCasimirValue twoJ.1 : ℂ) • LinearMap.proj twoJ

@[simp] theorem spinSectorCasimirOp_apply (Jset : Finset ℕ) (mult : ℕ → ℕ)
    (Ψ : MultiSpinSectorSpace Jset mult) (twoJ : Jset) :
    spinSectorCasimirOp Jset mult Ψ twoJ = (spinCasimirValue twoJ.1 : ℂ) • Ψ twoJ := rfl

theorem spinSectorCasimirOp_mul_projector (Jset : Finset ℕ) (mult : ℕ → ℕ) (s : Jset) :
    spinSectorCasimirOp Jset mult * spinSectorProjector Jset mult s =
      (spinCasimirValue s.1 : ℂ) • spinSectorProjector Jset mult s := by
  apply LinearMap.ext
  intro Ψ
  funext t
  by_cases h : t = s
  · subst t
    simp
  · simp [Pi.single_eq_of_ne h]

theorem spinSectorProjector_mem_casimir_eigenspace (Jset : Finset ℕ) (mult : ℕ → ℕ)
    (s : Jset) (Ψ : MultiSpinSectorSpace Jset mult) :
    spinSectorProjector Jset mult s Ψ ∈
      (spinSectorCasimirOp Jset mult).eigenspace (spinCasimirValue s.1 : ℂ) := by
  apply Module.End.mem_eigenspace_iff.mpr
  exact congrArg (fun T : Module.End ℂ (MultiSpinSectorSpace Jset mult) => T Ψ)
    (spinSectorCasimirOp_mul_projector Jset mult s)

/-- Uniform ambient carrier of fixed shape across `Jset`, allowing direct application of
`NuclearSymmetrySectors.sectorProjector` and `NuclearSymmetrySectors.sectorSymmetry`. -/
abbrev UniformSpinSectorAmbient (Jset : Finset ℕ) (mult : ℕ → ℕ) :=
  Jset → (Fin (Jset.sup mult) → SpinSector (Jset.sup id))

/-- Canonical `ℂ`-linear embedding of `MultiSpinSectorSpace` into `UniformSpinSectorAmbient`. -/
def embedMultiSpinSector (Jset : Finset ℕ) (mult : ℕ → ℕ) :
    MultiSpinSectorSpace Jset mult →ₗ[ℂ] UniformSpinSectorAmbient Jset mult where
  toFun Ψ twoJ r m :=
    if hr : r.val < mult twoJ.1 then
      if hm : m.val < twoJ.1 + 1 then Ψ twoJ ⟨r.val, hr⟩ ⟨m.val, hm⟩ else 0
    else 0
  map_add' Ψ Φ := by
    funext twoJ r m
    by_cases hr : r.val < mult twoJ.1 <;> by_cases hm : m.val < twoJ.1 + 1
    · simp only [hr, hm, ↓reduceDIte, Pi.add_apply]
    · simp only [hr, hm, ↓reduceDIte, Pi.add_apply, add_zero]
    · simp only [hr, ↓reduceDIte, Pi.add_apply, add_zero]
    · simp only [hr, ↓reduceDIte, Pi.add_apply, add_zero]
  map_smul' c Ψ := by
    funext twoJ r m
    by_cases hr : r.val < mult twoJ.1 <;> by_cases hm : m.val < twoJ.1 + 1
    · simp only [hr, hm, ↓reduceDIte, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    · simp only [hr, hm, ↓reduceDIte, Pi.smul_apply, smul_eq_mul, mul_zero, RingHom.id_apply]
    · simp only [hr, ↓reduceDIte, Pi.smul_apply, smul_eq_mul, mul_zero, RingHom.id_apply]
    · simp only [hr, ↓reduceDIte, Pi.smul_apply, smul_eq_mul, mul_zero, RingHom.id_apply]

theorem embedMultiSpinSector_injective (Jset : Finset ℕ) (mult : ℕ → ℕ) :
    Function.Injective (embedMultiSpinSector Jset mult) := by
  intro Ψ Φ h
  funext twoJ r m
  have hr_le : mult twoJ.1 ≤ Jset.sup mult := Finset.le_sup twoJ.2
  have hm_le : twoJ.1 ≤ Jset.sup id := Finset.le_sup (f := id) twoJ.2
  have hr : r.val < Jset.sup mult := lt_of_lt_of_le r.isLt hr_le
  have hm : m.val < Jset.sup id + 1 :=
    Nat.lt_succ_of_le (le_trans (Nat.lt_succ_iff.mp m.isLt) hm_le)
  have heq := congrFun (congrFun (congrFun h twoJ) ⟨r.val, hr⟩) ⟨m.val, hm⟩
  simp only [embedMultiSpinSector, LinearMap.coe_mk, AddHom.coe_mk, r.isLt, m.isLt,
    ↓reduceDIte] at heq
  exact heq

theorem embedMultiSpinSector_comp_projector (Jset : Finset ℕ) (mult : ℕ → ℕ) (s : Jset) :
    (sectorProjector (K := ℂ) (V := Fin (Jset.sup mult) → SpinSector (Jset.sup id)) s).comp
        (embedMultiSpinSector Jset mult) =
      (embedMultiSpinSector Jset mult).comp (spinSectorProjector Jset mult s) := by
  apply LinearMap.ext
  intro Ψ
  funext twoJ r m
  by_cases h : twoJ = s
  · subst h
    simp [embedMultiSpinSector]
  · simp [embedMultiSpinSector, Pi.single_eq_of_ne h]

theorem embedMultiSpinSector_comp_casimir (Jset : Finset ℕ) (mult : ℕ → ℕ) :
    (sectorSymmetry (K := ℂ) (V := Fin (Jset.sup mult) → SpinSector (Jset.sup id))
          (fun twoJ : Jset => (spinCasimirValue twoJ.1 : ℂ))).comp
        (embedMultiSpinSector Jset mult) =
      (embedMultiSpinSector Jset mult).comp (spinSectorCasimirOp Jset mult) := by
  apply LinearMap.ext
  intro Ψ
  funext twoJ r m
  simp only [LinearMap.comp_apply, sectorSymmetry_apply, spinSectorCasimirOp_apply,
    embedMultiSpinSector, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul]
  by_cases hr : r.val < mult twoJ.1 <;> by_cases hm : m.val < twoJ.1 + 1
  · simp only [hr, hm, ↓reduceDIte]
  · simp only [hr, hm, ↓reduceDIte, mul_zero]
  · simp only [hr, ↓reduceDIte, mul_zero]
  · simp only [hr, ↓reduceDIte, mul_zero]

end FixedJSpinSector

-- ============================================================================
-- Section 2: Per-Sector Majorana Constellations (With Multiplicity & ∞ Stars)
-- ============================================================================

section MajoranaConstellationAttachment

/-- Adapter from `ℝ × ℝ × ℝ` to `Fin 3 → ℝ`. -/
def vec3OfProd (p : ℝ × ℝ × ℝ) : Fin 3 → ℝ
  | 0 => p.1
  | 1 => p.2.1
  | 2 => p.2.2

/-- Adapter from `Fin 3 → ℝ` to `ℝ × ℝ × ℝ`. -/
def prodOfVec3 (v : Fin 3 → ℝ) : ℝ × ℝ × ℝ :=
  (v 0, v 1, v 2)

@[simp] theorem prodOfVec3_vec3OfProd (p : ℝ × ℝ × ℝ) :
    prodOfVec3 (vec3OfProd p) = p := by
  rcases p with ⟨x, y, z⟩
  rfl

@[simp] theorem vec3OfProd_prodOfVec3 (v : Fin 3 → ℝ) :
    vec3OfProd (prodOfVec3 v) = v := by
  funext i
  fin_cases i <;> rfl

/-- `MajoranaConstellationMultipoles.stereoS2` agrees componentwise with
`MajoranaSpinCoherentVietaBridge.stereoS2`. -/
theorem stereoS2_multipoles_eq_vec3OfProd (z : ℂ) :
    MajoranaConstellationMultipoles.stereoS2 z =
      vec3OfProd (_root_.InfoGeometry.Canonical.MajoranaSpinCoherentVietaBridge.stereoS2 z) := by
  funext i
  fin_cases i <;> rfl

theorem stereoS2_bridge_eq_prodOfVec3 (z : ℂ) :
    _root_.InfoGeometry.Canonical.MajoranaSpinCoherentVietaBridge.stereoS2 z =
      prodOfVec3 (MajoranaConstellationMultipoles.stereoS2 z) := by
  rw [stereoS2_multipoles_eq_vec3OfProd, prodOfVec3_vec3OfProd]

theorem dot3_vec3OfProd_self (p : ℝ × ℝ × ℝ) :
    MajoranaConstellationMultipoles.dot3 (vec3OfProd p) (vec3OfProd p) =
      p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 := by
  unfold MajoranaConstellationMultipoles.dot3 vec3OfProd
  ring

/-- Homogenized Majorana polynomial of degree `twoJ` in homogeneous spinor coordinates `(u, v)`.
At `u = 1, v = z`, this equals `majoranaPoly twoJ ψ z`; at `u = 0, v = 1`, it evaluates `ψ 0`. -/
def homogMajoranaPoly (twoJ : ℕ) (ψ : SpinSector twoJ) (u v : ℂ) : ℂ :=
  ∑ k : Fin (twoJ + 1),
    (-1 : ℂ) ^ k.val * (Real.sqrt (Nat.choose twoJ k.val) : ℂ) *
      ψ k * u ^ k.val * v ^ (twoJ - k.val)

theorem homogMajoranaPoly_one_left (twoJ : ℕ) (ψ : SpinSector twoJ) (z : ℂ) :
    homogMajoranaPoly twoJ ψ 1 z = majoranaPoly twoJ ψ z := by
  unfold homogMajoranaPoly majoranaPoly
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [one_pow, mul_one]

theorem homogMajoranaPoly_zero_one (twoJ : ℕ) (ψ : SpinSector twoJ) :
    homogMajoranaPoly twoJ ψ 0 1 = ψ 0 := by
  unfold homogMajoranaPoly
  rw [Fin.sum_univ_succ]
  have hhead : (-1 : ℂ) ^ (0 : Fin (twoJ + 1)).val *
      (Real.sqrt (Nat.choose twoJ (0 : Fin (twoJ + 1)).val) : ℂ) *
      ψ 0 * (0 : ℂ) ^ (0 : Fin (twoJ + 1)).val * (1 : ℂ) ^ (twoJ - (0 : Fin (twoJ + 1)).val) =
      ψ 0 := by
    simp
  have htail : ∑ k : Fin twoJ,
      (-1 : ℂ) ^ k.succ.val * (Real.sqrt (Nat.choose twoJ k.succ.val) : ℂ) *
        ψ k.succ * (0 : ℂ) ^ k.succ.val * (1 : ℂ) ^ (twoJ - k.succ.val) = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    have h0 : (0 : ℂ) ^ k.succ.val = 0 := zero_pow (Nat.succ_ne_zero k.val)
    rw [h0]
    ring
  rw [hhead, htail, add_zero]

theorem homogMajoranaPoly_smul_coords (twoJ : ℕ) (ψ : SpinSector twoJ) (c u v : ℂ) :
    homogMajoranaPoly twoJ ψ (c * u) (c * v) = c ^ twoJ * homogMajoranaPoly twoJ ψ u v := by
  unfold homogMajoranaPoly
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hpow : (c * u) ^ k.val * (c * v) ^ (twoJ - k.val) =
      c ^ twoJ * (u ^ k.val * v ^ (twoJ - k.val)) := by
    have hsum : k.val + (twoJ - k.val) = twoJ := Nat.add_sub_of_le (Nat.le_of_lt_succ k.isLt)
    calc (c * u) ^ k.val * (c * v) ^ (twoJ - k.val)
        = (c ^ k.val * c ^ (twoJ - k.val)) * (u ^ k.val * v ^ (twoJ - k.val)) := by
            rw [mul_pow, mul_pow]; ring
      _ = c ^ (k.val + (twoJ - k.val)) * (u ^ k.val * v ^ (twoJ - k.val)) := by rw [pow_add]
      _ = c ^ twoJ * (u ^ k.val * v ^ (twoJ - k.val)) := by rw [hsum]
  calc (-1 : ℂ) ^ k.val * (Real.sqrt (Nat.choose twoJ k.val) : ℂ) * ψ k *
        (c * u) ^ k.val * (c * v) ^ (twoJ - k.val)
      = (-1 : ℂ) ^ k.val * (Real.sqrt (Nat.choose twoJ k.val) : ℂ) * ψ k *
          ((c * u) ^ k.val * (c * v) ^ (twoJ - k.val)) := by ring
    _ = (-1 : ℂ) ^ k.val * (Real.sqrt (Nat.choose twoJ k.val) : ℂ) * ψ k *
          (c ^ twoJ * (u ^ k.val * v ^ (twoJ - k.val))) := by rw [hpow]
    _ = c ^ twoJ * ((-1 : ℂ) ^ k.val * (Real.sqrt (Nat.choose twoJ k.val) : ℂ) *
          ψ k * u ^ k.val * v ^ (twoJ - k.val)) := by ring

theorem homogMajoranaPoly_vietaKet (twoJ : ℕ) (r : Fin twoJ → ℂ) (u v : ℂ) :
    homogMajoranaPoly twoJ (vietaKet twoJ r) u v = ∏ i : Fin twoJ, (v - r i * u) := by
  by_cases hu : u = 0
  · subst hu
    have hsimp : (∏ i : Fin twoJ, (v - r i * 0)) = v ^ twoJ := by
      simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hsimp]
    unfold homogMajoranaPoly
    rw [Fin.sum_univ_succ]
    have hhead : (-1 : ℂ) ^ (0 : Fin (twoJ + 1)).val *
        (Real.sqrt (Nat.choose twoJ (0 : Fin (twoJ + 1)).val) : ℂ) *
        vietaKet twoJ r 0 * (0 : ℂ) ^ (0 : Fin (twoJ + 1)).val *
        v ^ (twoJ - (0 : Fin (twoJ + 1)).val) = v ^ twoJ := by
      simp [vietaKet]
    have htail : ∑ k : Fin twoJ,
        (-1 : ℂ) ^ k.succ.val * (Real.sqrt (Nat.choose twoJ k.succ.val) : ℂ) *
          vietaKet twoJ r k.succ * (0 : ℂ) ^ k.succ.val * v ^ (twoJ - k.succ.val) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      have h0 : (0 : ℂ) ^ k.succ.val = 0 := zero_pow (Nat.succ_ne_zero k.val)
      rw [h0]
      ring
    rw [hhead, htail, add_zero]
  · have hhom : homogMajoranaPoly twoJ (vietaKet twoJ r) u v =
        u ^ twoJ * majoranaPoly twoJ (vietaKet twoJ r) (v / u) := by
      calc homogMajoranaPoly twoJ (vietaKet twoJ r) u v
          = homogMajoranaPoly twoJ (vietaKet twoJ r) (u * 1) (u * (v / u)) := by
              rw [mul_one, mul_div_cancel₀ v hu]
        _ = u ^ twoJ * homogMajoranaPoly twoJ (vietaKet twoJ r) 1 (v / u) :=
              homogMajoranaPoly_smul_coords twoJ (vietaKet twoJ r) u 1 (v / u)
        _ = u ^ twoJ * majoranaPoly twoJ (vietaKet twoJ r) (v / u) := by
              rw [homogMajoranaPoly_one_left]
    rw [hhom, majoranaPoly_vietaKet]
    have hrhs : u ^ twoJ * ∏ i : Fin twoJ, (v / u - r i) =
        ∏ i : Fin twoJ, (u * (v / u - r i)) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hrhs]
    refine Finset.prod_congr rfl fun i _ => ?_
    field_simp [hu]

/-- Majorana stellar constellation attached to a fixed-`j` spin sector (`twoJ = 2j`).
Stars are encoded on `ℂℙ¹ ≃ ℂ ∪ {∞}` via `Option ℂ`, where `some z` maps to `stereoS2 z`
and `none` represents a star at `∞` (the South Pole `![0, 0, -1]`). -/
structure FixedJMajoranaConstellation (twoJ : ℕ) where
  state : SpinSector twoJ
  scale : ℂ
  scale_ne_zero : scale ≠ 0
  starsAffine : Fin twoJ → Option ℂ
  starsS2 : Fin twoJ → (Fin 3 → ℝ)
  stars_match_stereo : ∀ k, starsS2 k =
    match starsAffine k with
    | some z => MajoranaConstellationMultipoles.stereoS2 z
    | none => ![0, 0, -1]
  stars_unit_norm : ∀ k,
    MajoranaConstellationMultipoles.dot3 (starsS2 k) (starsS2 k) = 1
  homog_factorization : ∀ u v : ℂ,
    homogMajoranaPoly twoJ state u v =
      scale * ∏ k : Fin twoJ,
        match starsAffine k with
        | some z => v - z * u
        | none => u

/-- Every `FixedJMajoranaConstellation` carries a nonzero state in `SpinSector twoJ`. -/
theorem FixedJMajoranaConstellation.state_ne_zero {twoJ : ℕ}
    (C : FixedJMajoranaConstellation twoJ) : C.state ≠ 0 := by
  intro hzero
  let R : ℝ := 1 + ∑ k : Fin twoJ,
    match C.starsAffine k with
    | some z => |z.re|
    | none => 0
  have hterm_ne : ∀ k : Fin twoJ,
      (match C.starsAffine k with | some z => (R : ℂ) - z * 1 | none => (1 : ℂ)) ≠ 0 := by
    intro k
    cases h : C.starsAffine k with
    | none => norm_num
    | some z =>
      have hsingle : |z.re| ≤ ∑ j : Fin twoJ,
          match C.starsAffine j with | some w => |w.re| | none => 0 := by
        have hle := Finset.single_le_sum (f := fun j : Fin twoJ =>
            match C.starsAffine j with | some w => |w.re| | none => (0 : ℝ))
          (fun j _ => by cases C.starsAffine j <;> [exact le_rfl; exact abs_nonneg _])
          (Finset.mem_univ k)
        simpa [h] using hle
      have hR : z.re < R := by
        have hz : z.re ≤ |z.re| := le_abs_self z.re
        dsimp [R]
        linarith
      intro hsub
      have hre := congrArg Complex.re hsub
      simp only [Complex.sub_re, Complex.ofReal_re, mul_one, Complex.zero_re] at hre
      linarith
  have hprod_ne : (∏ k : Fin twoJ,
      match C.starsAffine k with
      | some z => (R : ℂ) - z * 1
      | none => (1 : ℂ)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => hterm_ne k
  have hfac := C.homog_factorization 1 (R : ℂ)
  have hpoly_zero : homogMajoranaPoly twoJ C.state 1 (R : ℂ) = 0 := by
    rw [hzero]
    simp [homogMajoranaPoly]
  rw [hpoly_zero] at hfac
  exact mul_ne_zero C.scale_ne_zero hprod_ne hfac.symm

/-- Any star at `∞` (`none`) forces the highest-weight Dicke amplitude `ψ 0` to vanish. -/
theorem FixedJMajoranaConstellation.state_zero_eq_zero_of_star_none {twoJ : ℕ}
    (C : FixedJMajoranaConstellation twoJ) {k : Fin twoJ} (hk : C.starsAffine k = none) :
    C.state 0 = 0 := by
  have hfac := C.homog_factorization 0 1
  rw [homogMajoranaPoly_zero_one] at hfac
  have hterm : (match C.starsAffine k with | some z => (1 : ℂ) - z * 0 | none => (0 : ℂ)) = 0 := by
    rw [hk]
  have hprod : (∏ i : Fin twoJ,
      match C.starsAffine i with
      | some z => (1 : ℂ) - z * 0
      | none => (0 : ℂ)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ k) hterm
  rw [hfac, hprod, mul_zero]

/-- Unit norm of `stereoS2 z` with respect to `dot3`. -/
theorem dot3_stereoS2_self (z : ℂ) :
    MajoranaConstellationMultipoles.dot3
      (MajoranaConstellationMultipoles.stereoS2 z)
      (MajoranaConstellationMultipoles.stereoS2 z) = 1 := by
  unfold MajoranaConstellationMultipoles.dot3
  have h := MajoranaConstellationMultipoles.stereoS2_unit_norm z
  nlinarith [h]

/-- Exact finite-star Majorana constellation built from `twoJ` roots `r : Fin twoJ → ℂ`
via `vietaKet twoJ r`. -/
def vietaConstellation (twoJ : ℕ) (r : Fin twoJ → ℂ) :
    FixedJMajoranaConstellation twoJ where
  state := vietaKet twoJ r
  scale := 1
  scale_ne_zero := one_ne_zero
  starsAffine := fun k => some (r k)
  starsS2 := fun k => MajoranaConstellationMultipoles.stereoS2 (r k)
  stars_match_stereo := fun _ => rfl
  stars_unit_norm := fun k => dot3_stereoS2_self (r k)
  homog_factorization := fun u v => by
    rw [homogMajoranaPoly_vietaKet, one_mul]

/-- Root permutation invariance of `vietaConstellation`. -/
theorem vietaConstellation_state_perm (twoJ : ℕ) (σ : Equiv.Perm (Fin twoJ))
    (r : Fin twoJ → ℂ) :
    (vietaConstellation twoJ (r ∘ σ)).state = (vietaConstellation twoJ r).state :=
  vietaKet_perm twoJ σ r

/-- Spin-`j` coherent Majorana constellation with all `2j` stars coalesced at `α ∈ ℂ`. -/
def spinCoherentConstellation (twoJ : ℕ) (α : ℂ) :
    FixedJMajoranaConstellation twoJ :=
  vietaConstellation twoJ (fun _ => α)

theorem spinCoherentConstellation_state (twoJ : ℕ) (α : ℂ) :
    (spinCoherentConstellation twoJ α).state = spinCoherentUnnorm twoJ α :=
  vietaKet_const twoJ α

theorem spinCoherentConstellation_poly (twoJ : ℕ) (α z : ℂ) :
    majoranaPoly twoJ (spinCoherentConstellation twoJ α).state z = (z - α) ^ twoJ := by
  rw [spinCoherentConstellation_state, majoranaPoly_spinCoherent_eq_pow]

/-- Spin-1 (`twoJ = 2`) constellation built directly from `spin1VietaKet r₁ r₂`. -/
def spin1VietaConstellation (r₁ r₂ : ℂ) : FixedJMajoranaConstellation 2 where
  state := spin1VietaKet r₁ r₂
  scale := 1
  scale_ne_zero := one_ne_zero
  starsAffine := ![some r₁, some r₂]
  starsS2 := fun k =>
    match ![some r₁, some r₂] k with
    | some z => MajoranaConstellationMultipoles.stereoS2 z
    | none => ![0, 0, -1]
  stars_match_stereo := fun _ => rfl
  stars_unit_norm := fun k => by
    fin_cases k <;> exact dot3_stereoS2_self _
  homog_factorization := fun u v => by
    rw [one_mul, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    by_cases hu : u = 0
    · subst hu
      rw [homogMajoranaPoly, Fin.sum_univ_three]
      simp [spin1VietaKet]
      ring
    · have hhom : homogMajoranaPoly 2 (spin1VietaKet r₁ r₂) u v =
          u ^ 2 * majoranaPoly 2 (spin1VietaKet r₁ r₂) (v / u) := by
        calc homogMajoranaPoly 2 (spin1VietaKet r₁ r₂) u v
            = homogMajoranaPoly 2 (spin1VietaKet r₁ r₂) (u * 1) (u * (v / u)) := by
                rw [mul_one, mul_div_cancel₀ v hu]
          _ = u ^ 2 * homogMajoranaPoly 2 (spin1VietaKet r₁ r₂) 1 (v / u) :=
                homogMajoranaPoly_smul_coords 2 (spin1VietaKet r₁ r₂) u 1 (v / u)
          _ = u ^ 2 * majoranaPoly 2 (spin1VietaKet r₁ r₂) (v / u) := by
                rw [homogMajoranaPoly_one_left]
      rw [hhom, majoranaPoly_spin1_vieta]
      field_simp [hu]

/-- Shifted Vieta Dicke ket placing `nInf` Majorana stars at `∞` (`none`) and `m` finite stars
at `r : Fin m → ℂ`, on `SpinSector (nInf + m)`. -/
def shiftedVietaKet (nInf m : ℕ) (r : Fin m → ℂ) (k : Fin (nInf + m + 1)) : ℂ :=
  if _hk : k.val < nInf then 0
  else
    (-1 : ℂ) ^ nInf * elemSym m (k.val - nInf) r /
      (Real.sqrt (Nat.choose (nInf + m) k.val) : ℂ)

private lemma prod_starsAffineInf (nInf m : ℕ) (r : Fin m → ℂ) (u v : ℂ) :
    (∏ k : Fin (nInf + m),
        match (if hk : k.val < nInf then none else some (r ⟨k.val - nInf, by omega⟩)) with
        | some z => v - z * u
        | none => u) =
      u ^ nInf * ∏ i : Fin m, (v - r i * u) := by
  rw [Fin.prod_univ_add (a := nInf) (b := m)]
  have hL : (∏ k : Fin nInf,
      match (if hk : (Fin.castAdd m k).val < nInf then none
          else some (r ⟨(Fin.castAdd m k).val - nInf, by omega⟩)) with
      | some z => v - z * u
      | none => u) = u ^ nInf := by
    have hterm : ∀ k : Fin nInf,
        (match (if hk : (Fin.castAdd m k).val < nInf then none
            else some (r ⟨(Fin.castAdd m k).val - nInf, by omega⟩)) with
        | some z => v - z * u
        | none => u) = u := by
      intro k
      have hk : (Fin.castAdd m k).val < nInf := k.isLt
      simp only [hk, ↓reduceDIte]
    simp_rw [hterm]
    simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hR : (∏ i : Fin m,
      match (if hk : (Fin.natAdd nInf i).val < nInf then none
          else some (r ⟨(Fin.natAdd nInf i).val - nInf, by omega⟩)) with
      | some z => v - z * u
      | none => u) = ∏ i : Fin m, (v - r i * u) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    have hnot : ¬ (Fin.natAdd nInf i).val < nInf := by simp [Fin.natAdd]
    have hsub : (Fin.natAdd nInf i).val - nInf = i.val := by simp [Fin.natAdd]
    have hidx : (⟨(Fin.natAdd nInf i).val - nInf, by omega⟩ : Fin m) = i := Fin.ext hsub
    simp only [hnot, ↓reduceDIte, hidx]
  rw [hL, hR]

private lemma homogMajoranaPoly_shiftedVietaKet (nInf m : ℕ) (r : Fin m → ℂ) (u v : ℂ) :
    homogMajoranaPoly (nInf + m) (shiftedVietaKet nInf m r) u v =
      u ^ nInf * homogMajoranaPoly m (vietaKet m r) u v := by
  let f : ℕ → ℂ := fun k =>
    (-1 : ℂ) ^ k * (Real.sqrt (Nat.choose (nInf + m) k) : ℂ) *
      (if _hk : k < nInf then (0 : ℂ)
       else (-1 : ℂ) ^ nInf * elemSym m (k - nInf) r /
         (Real.sqrt (Nat.choose (nInf + m) k) : ℂ)) *
      u ^ k * v ^ (nInf + m - k)
  have hL : homogMajoranaPoly (nInf + m) (shiftedVietaKet nInf m r) u v =
      ∑ k ∈ Finset.range (nInf + (m + 1)), f k := by
    unfold homogMajoranaPoly shiftedVietaKet
    rw [Fin.sum_univ_eq_sum_range (fun k => f k)]
    rw [Nat.add_assoc]
  have hsplit : ∑ k ∈ Finset.range (nInf + (m + 1)), f k =
      (∑ k ∈ Finset.range nInf, f k) + ∑ j ∈ Finset.range (m + 1), f (nInf + j) :=
    Finset.sum_range_add f nInf (m + 1)
  have hzero : ∑ k ∈ Finset.range nInf, f k = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Finset.mem_range] at hk
    simp only [f, hk, ↓reduceDIte, mul_zero, zero_mul]
  have hR : u ^ nInf * homogMajoranaPoly m (vietaKet m r) u v =
      ∑ j ∈ Finset.range (m + 1),
        u ^ nInf * ((-1 : ℂ) ^ j * (Real.sqrt (Nat.choose m j) : ℂ) *
          (elemSym m j r / (Real.sqrt (Nat.choose m j) : ℂ)) * u ^ j * v ^ (m - j)) := by
    unfold homogMajoranaPoly vietaKet
    rw [Fin.sum_univ_eq_sum_range (fun j =>
      (-1 : ℂ) ^ j * (Real.sqrt (Nat.choose m j) : ℂ) *
        (elemSym m j r / (Real.sqrt (Nat.choose m j) : ℂ)) * u ^ j * v ^ (m - j))]
    rw [Finset.mul_sum]
  rw [hL, hsplit, hzero, zero_add, hR]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  have hnot : ¬ (nInf + j < nInf) := by omega
  have hsub1 : nInf + j - nInf = j := by omega
  have hsub2 : nInf + m - (nInf + j) = m - j := by omega
  have hpos_m : 0 < Nat.choose m j := Nat.choose_pos (Nat.le_of_lt_succ hj)
  have hsqrt_m : (Real.sqrt (Nat.choose m j) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hpos_m)).ne'
  have hpos_nm : 0 < Nat.choose (nInf + m) (nInf + j) :=
    Nat.choose_pos (by omega)
  have hsqrt_nm : (Real.sqrt (Nat.choose (nInf + m) (nInf + j)) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hpos_nm)).ne'
  dsimp only [f]
  simp only [hnot, ↓reduceDIte]
  rw [hsub1, hsub2]
  have hsign : (-1 : ℂ) ^ (nInf + j) * (-1 : ℂ) ^ nInf = (-1 : ℂ) ^ j := by
    rw [pow_add]
    calc (-1 : ℂ) ^ nInf * (-1 : ℂ) ^ j * (-1 : ℂ) ^ nInf
        = ((-1 : ℂ) ^ nInf * (-1 : ℂ) ^ nInf) * (-1 : ℂ) ^ j := by ring
      _ = ((-1 : ℂ) * (-1 : ℂ)) ^ nInf * (-1 : ℂ) ^ j := by rw [← mul_pow]
      _ = (-1 : ℂ) ^ j := by norm_num
  have hpow_u : u ^ (nInf + j) = u ^ nInf * u ^ j := pow_add u nInf j
  rw [hpow_u]
  calc (-1 : ℂ) ^ (nInf + j) * (Real.sqrt (Nat.choose (nInf + m) (nInf + j)) : ℂ) *
        ((-1 : ℂ) ^ nInf * elemSym m j r /
          (Real.sqrt (Nat.choose (nInf + m) (nInf + j)) : ℂ)) *
        (u ^ nInf * u ^ j) * v ^ (m - j)
      = ((-1 : ℂ) ^ (nInf + j) * (-1 : ℂ) ^ nInf) *
          ((Real.sqrt (Nat.choose (nInf + m) (nInf + j)) : ℂ) /
            (Real.sqrt (Nat.choose (nInf + m) (nInf + j)) : ℂ)) *
          elemSym m j r * (u ^ nInf * u ^ j) * v ^ (m - j) := by ring
    _ = (-1 : ℂ) ^ j * 1 * elemSym m j r * (u ^ nInf * u ^ j) * v ^ (m - j) := by
          rw [hsign, div_self hsqrt_nm]
    _ = u ^ nInf * ((-1 : ℂ) ^ j * (Real.sqrt (Nat.choose m j) : ℂ) *
          (elemSym m j r / (Real.sqrt (Nat.choose m j) : ℂ)) * u ^ j * v ^ (m - j)) := by
          field_simp [hsqrt_m]

/-- General Majorana constellation with `nInf` stars at `∞` (South Pole) and `m` finite stars
`r : Fin m → ℂ`. -/
def constellationWithInf (nInf m : ℕ) (r : Fin m → ℂ) :
    FixedJMajoranaConstellation (nInf + m) where
  state := shiftedVietaKet nInf m r
  scale := 1
  scale_ne_zero := one_ne_zero
  starsAffine := fun k =>
    if hk : k.val < nInf then none
    else some (r ⟨k.val - nInf, by omega⟩)
  starsS2 := fun k =>
    match (if hk : k.val < nInf then none else some (r ⟨k.val - nInf, by omega⟩)) with
    | some z => MajoranaConstellationMultipoles.stereoS2 z
    | none => ![0, 0, -1]
  stars_match_stereo := fun _ => rfl
  stars_unit_norm := fun k => by
    split_ifs
    · unfold MajoranaConstellationMultipoles.dot3; norm_num
    · exact dot3_stereoS2_self _
  homog_factorization := fun u v => by
    rw [one_mul, prod_starsAffineInf, ← homogMajoranaPoly_vietaKet m r u v]
    exact homogMajoranaPoly_shiftedVietaKet nInf m r u v

/-- Concrete spin-`1/2` South Pole constellation (`1` star at `∞`, `state 0 = 0`). -/
theorem constellationWithInf_spinHalf_southPole :
    let C := constellationWithInf 1 0 Fin.elim0
    C.starsAffine 0 = none ∧
    C.starsS2 0 = ![0, 0, -1] ∧
    C.state 0 = 0 ∧
    C.state 1 = -1 := by
  intro C
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [C, constellationWithInf]
  · simp [C, constellationWithInf]
  · exact C.state_zero_eq_zero_of_star_none (k := 0) (by simp [C, constellationWithInf])
  · simp [C, constellationWithInf, shiftedVietaKet, elemSym]

/-- `SO(3)`-invariant Legendre multipole signature `(T₁, T₂, T₃, T₄)` of a Majorana constellation. -/
def multipoleSignature {twoJ : ℕ} (C : FixedJMajoranaConstellation twoJ) :
    ℝ × ℝ × ℝ × ℝ :=
  (multipoleT legendreP1 C.starsS2,
   multipoleT legendreP2 C.starsS2,
   multipoleT legendreP3 C.starsS2,
   multipoleT legendreP4 C.starsS2)

/-- Axial `K = 0` spin-2 (`twoJ = 4`) Majorana constellation: two stars at the North Pole `0`
and two stars at the South Pole `∞`, with Dicke vector `|2, 0⟩ = ![0, 0, 1, 0, 0]`. -/
def axialK0Constellation : FixedJMajoranaConstellation 4 where
  state := ![0, 0, 1, 0, 0]
  scale := (Real.sqrt 6 : ℂ)
  scale_ne_zero := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 6)).ne'
  starsAffine := ![some 0, some 0, none, none]
  starsS2 := fun k =>
    match ![some 0, some 0, none, none] k with
    | some z => MajoranaConstellationMultipoles.stereoS2 z
    | none => ![0, 0, -1]
  stars_match_stereo := fun _ => rfl
  stars_unit_norm := fun k => by
    fin_cases k
    · exact dot3_stereoS2_self 0
    · exact dot3_stereoS2_self 0
    · unfold MajoranaConstellationMultipoles.dot3; norm_num
    · unfold MajoranaConstellationMultipoles.dot3; norm_num
  homog_factorization := fun u v => by
    rw [homogMajoranaPoly, Fin.sum_univ_five, Fin.prod_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four, Fin.val_zero, Fin.val_one, Fin.val_two]
    norm_num [Nat.choose]
    ring

theorem axialK0Constellation_multipoles :
    multipoleSignature axialK0Constellation = (0, 1, 0, 1) := by
  have hstars : axialK0Constellation.starsS2 =
      ![ ![0, 0, 1], ![0, 0, 1], ![0, 0, -1], ![0, 0, -1] ] := by
    ext k i
    fin_cases k <;> fin_cases i <;>
      simp [axialK0Constellation, MajoranaConstellationMultipoles.stereoS2]
  unfold multipoleSignature
  rw [hstars]
  simp only [multipoleT, legendreP1, legendreP2, legendreP3, legendreP4,
    MajoranaConstellationMultipoles.dot3, Fin.sum_univ_four,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three]
  norm_num

theorem axialK0Constellation_singletA00 :
    spin2SingletA00
      (axialK0Constellation.state 4) (axialK0Constellation.state 3)
      (axialK0Constellation.state 2) (axialK0Constellation.state 1)
      (axialK0Constellation.state 0) = 1 := by
  simp [axialK0Constellation, spin2SingletA00]

/-- Triaxial equatorial square spin-2 (`twoJ = 4`) Majorana constellation `{1, -1, i, -i}`,
corresponding to the Dicke vector `![1, 0, 0, 0, -1]` (`v⁴ - u⁴`). -/
def triaxialSquareConstellation : FixedJMajoranaConstellation 4 where
  state := ![1, 0, 0, 0, -1]
  scale := 1
  scale_ne_zero := one_ne_zero
  starsAffine := ![some 1, some (-1), some Complex.I, some (-Complex.I)]
  starsS2 := fun k =>
    match ![some 1, some (-1), some Complex.I, some (-Complex.I)] k with
    | some z => MajoranaConstellationMultipoles.stereoS2 z
    | none => ![0, 0, -1]
  stars_match_stereo := fun _ => rfl
  stars_unit_norm := fun k => by
    fin_cases k <;> exact dot3_stereoS2_self _
  homog_factorization := fun u v => by
    rw [homogMajoranaPoly, Fin.sum_univ_five, Fin.prod_univ_four, one_mul]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four, Fin.val_zero, Fin.val_one, Fin.val_two]
    norm_num [Nat.choose]
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    calc v ^ 4 + -u ^ 4 = (v ^ 2 - u ^ 2) * (v ^ 2 + u ^ 2) := by ring
      _ = (v - u) * (v + u) * (v ^ 2 - Complex.I ^ 2 * u ^ 2) := by rw [hI]; ring
      _ = (v - u) * (v + u) * (v - Complex.I * u) * (v + Complex.I * u) := by ring

theorem triaxialSquareConstellation_multipoles :
    multipoleSignature triaxialSquareConstellation = (0, 1 / 4, 0, 11 / 16) := by
  have hstars : triaxialSquareConstellation.starsS2 =
      ![ ![1, 0, 0], ![-1, 0, 0], ![0, 1, 0], ![0, -1, 0] ] := by
    ext k i
    fin_cases k <;> fin_cases i <;>
      simp [triaxialSquareConstellation, MajoranaConstellationMultipoles.stereoS2] <;>
      norm_num
  unfold multipoleSignature
  rw [hstars]
  simp only [multipoleT, legendreP1, legendreP2, legendreP3, legendreP4,
    MajoranaConstellationMultipoles.dot3, Fin.sum_univ_four,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three]
  norm_num

/-- Stereographic affine roots of the regular tetrahedron `tetrahedronStars (√3)`. -/
def tetrahedronRoots : Fin 4 → ℂ
  | 0 => invStereo (1 / Real.sqrt 3) (1 / Real.sqrt 3) (1 / Real.sqrt 3)
  | 1 => invStereo (1 / Real.sqrt 3) (-1 / Real.sqrt 3) (-1 / Real.sqrt 3)
  | 2 => invStereo (-1 / Real.sqrt 3) (1 / Real.sqrt 3) (-1 / Real.sqrt 3)
  | 3 => invStereo (-1 / Real.sqrt 3) (-1 / Real.sqrt 3) (1 / Real.sqrt 3)

/-- Regular tetrahedral spin-2 (`twoJ = 4`) Majorana constellation built via `vietaConstellation`. -/
def tetrahedronConstellation : FixedJMajoranaConstellation 4 :=
  vietaConstellation 4 tetrahedronRoots

theorem tetrahedronConstellation_multipoles :
    multipoleSignature tetrahedronConstellation = (0, 0, 5 / 9, 7 / 27) := by
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_ne : Real.sqrt 3 ≠ 0 := hs3_pos.ne'
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_gt1 : 1 < Real.sqrt 3 := by
    nlinarith [hs3_pos, hs3_sq]
  have h1p : 1 + 1 / Real.sqrt 3 ≠ 0 := by positivity
  have h1m : 1 + (-1 / Real.sqrt 3) ≠ 0 := by
    have hlt : 1 / Real.sqrt 3 < 1 := (div_lt_one hs3_pos).mpr hs3_gt1
    rw [neg_div]
    linarith
  have hsph_pp : (1 / Real.sqrt 3) ^ 2 + (1 / Real.sqrt 3) ^ 2 + (1 / Real.sqrt 3) ^ 2 = 1 := by
    field_simp [hs3_ne]; rw [hs3_sq]; norm_num
  have hsph_pm : (1 / Real.sqrt 3) ^ 2 + (-1 / Real.sqrt 3) ^ 2 + (-1 / Real.sqrt 3) ^ 2 = 1 := by
    field_simp [hs3_ne]; rw [hs3_sq]; norm_num
  have hsph_mp : (-1 / Real.sqrt 3) ^ 2 + (1 / Real.sqrt 3) ^ 2 + (-1 / Real.sqrt 3) ^ 2 = 1 := by
    field_simp [hs3_ne]; rw [hs3_sq]; norm_num
  have hsph_mm : (-1 / Real.sqrt 3) ^ 2 + (-1 / Real.sqrt 3) ^ 2 + (1 / Real.sqrt 3) ^ 2 = 1 := by
    field_simp [hs3_ne]; rw [hs3_sq]; norm_num
  have hs0 : tetrahedronConstellation.starsS2 0 = ![1 / Real.sqrt 3, 1 / Real.sqrt 3, 1 / Real.sqrt 3] := by
    change MajoranaConstellationMultipoles.stereoS2 (tetrahedronRoots 0) = _
    rw [stereoS2_multipoles_eq_vec3OfProd]
    dsimp [tetrahedronRoots]
    rw [stereoS2_invStereo hsph_pp h1p]
    ext i; fin_cases i <;> rfl
  have hs1 : tetrahedronConstellation.starsS2 1 = ![1 / Real.sqrt 3, -1 / Real.sqrt 3, -1 / Real.sqrt 3] := by
    change MajoranaConstellationMultipoles.stereoS2 (tetrahedronRoots 1) = _
    rw [stereoS2_multipoles_eq_vec3OfProd]
    dsimp [tetrahedronRoots]
    rw [stereoS2_invStereo hsph_pm h1m]
    ext i; fin_cases i <;> rfl
  have hs2 : tetrahedronConstellation.starsS2 2 = ![-1 / Real.sqrt 3, 1 / Real.sqrt 3, -1 / Real.sqrt 3] := by
    change MajoranaConstellationMultipoles.stereoS2 (tetrahedronRoots 2) = _
    rw [stereoS2_multipoles_eq_vec3OfProd]
    dsimp [tetrahedronRoots]
    rw [stereoS2_invStereo hsph_mp h1m]
    ext i; fin_cases i <;> rfl
  have hs3 : tetrahedronConstellation.starsS2 3 = ![-1 / Real.sqrt 3, -1 / Real.sqrt 3, 1 / Real.sqrt 3] := by
    change MajoranaConstellationMultipoles.stereoS2 (tetrahedronRoots 3) = _
    rw [stereoS2_multipoles_eq_vec3OfProd]
    dsimp [tetrahedronRoots]
    rw [stereoS2_invStereo hsph_mm h1p]
    ext i; fin_cases i <;> rfl
  have hdot : ∀ a b : Fin 4,
      MajoranaConstellationMultipoles.dot3
        (tetrahedronConstellation.starsS2 a) (tetrahedronConstellation.starsS2 b) =
        if a = b then 1 else -1 / 3 := by
    intro a b
    fin_cases a <;> fin_cases b <;>
      simp [hs0, hs1, hs2, hs3, MajoranaConstellationMultipoles.dot3] <;>
      · field_simp [hs3_ne]; rw [hs3_sq]; norm_num
  unfold multipoleSignature
  simp only [multipoleT, hdot, legendreP1, legendreP2, legendreP3, legendreP4, Fin.sum_univ_four]
  norm_num

end MajoranaConstellationAttachment

-- ============================================================================
-- Section 3: SU(2) → SO(3) Double-Cover & Time-Reversal Covariance on Stars
-- ============================================================================

section SU2AndTimeReversalCovariance

/-- Fractional-linear `SU(2)` Möbius action on the affine chart `ℂ` using top-row entries
`(g 0 0, g 0 1)`. -/
def su2ActAffine (g : Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ) : ℂ :=
  mobiusSU2 (g 0 0) (g 0 1) z

/-- `SU(2)` Möbius action preserves the normalized Fubini–Study / chordal Bloch overlap on `S²`. -/
theorem su2ActAffine_preserves_chordal {g : Matrix (Fin 2) (Fin 2) ℂ}
    (hg : IsSU2 g) {w z : ℂ}
    (hw : -star (g 0 1) * w + star (g 0 0) ≠ 0)
    (hz : -star (g 0 1) * z + star (g 0 0) ≠ 0) :
    let w' := su2ActAffine g w
    let z' := su2ActAffine g z
    Complex.normSq (1 + star w' * z') / ((1 + Complex.normSq w') * (1 + Complex.normSq z')) =
      Complex.normSq (1 + star w * z) / ((1 + Complex.normSq w) * (1 + Complex.normSq z)) :=
  mobiusSU2_preserves_chordal_overlap (su2_entries_form hg).2.2 hw hz

private lemma spinorVec_smul (c : ℂ) (u : Spinor) :
    spinorVec (c • u) = Complex.normSq c • spinorVec u := by
  have hinner : ∀ M : Matrix (Fin 2) (Fin 2) ℂ,
      spinorInner (c • u) (M *ᵥ (c • u)) =
        (Complex.normSq c : ℂ) * spinorInner u (M *ᵥ u) := by
    intro M
    rw [Matrix.mulVec_smul]
    simp only [spinorInner, Pi.smul_apply, smul_eq_mul, star_mul]
    have hc : star c * c = (Complex.normSq c : ℂ) := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj]
    calc (star u 0 * star c) * (c * (M *ᵥ u) 0) + (star u 1 * star c) * (c * (M *ᵥ u) 1)
        = (star c * c) * (star u 0 * (M *ᵥ u) 0 + star u 1 * (M *ᵥ u) 1) := by ring
      _ = (Complex.normSq c : ℂ) * spinorInner u (M *ᵥ u) := by rw [hc]; rfl
  funext a
  fin_cases a <;>
  · simp only [spinorVec, Pi.smul_apply, smul_eq_mul, hinner, Complex.re_ofReal_mul]
    ring

private lemma spinorVec_one_pair (z : ℂ) :
    spinorVec ![1, z] =
      ((1 + Complex.normSq z) / 2) • MajoranaConstellationMultipoles.stereoS2 z := by
  have h0 : (spinorInner ![1, z] (sigma1 *ᵥ ![1, z])).re / 2 = z.re := by
    simp [spinorInner, sigma1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h1 : (spinorInner ![1, z] (sigma2 *ᵥ ![1, z])).re / 2 = z.im := by
    simp [spinorInner, sigma2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h2 : (spinorInner ![1, z] (sigma3 *ᵥ ![1, z])).re / 2 = (1 - Complex.normSq z) / 2 := by
    simp [spinorInner, sigma3, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Complex.normSq_apply]
    ring
  have hden : 1 + Complex.normSq z ≠ 0 :=
    (MajoranaConstellationMultipoles.one_add_normSq_pos z).ne'
  funext i
  fin_cases i
  · change (spinorInner ![1, z] (sigma1 *ᵥ ![1, z])).re / 2 =
      ((1 + Complex.normSq z) / 2) * (2 * z.re / (1 + Complex.normSq z))
    rw [h0]
    field_simp [hden]
  · change (spinorInner ![1, z] (sigma2 *ᵥ ![1, z])).re / 2 =
      ((1 + Complex.normSq z) / 2) * (2 * z.im / (1 + Complex.normSq z))
    rw [h1]
    field_simp [hden]
  · change (spinorInner ![1, z] (sigma3 *ᵥ ![1, z])).re / 2 =
      ((1 + Complex.normSq z) / 2) * ((1 - Complex.normSq z) / (1 + Complex.normSq z))
    rw [h2]
    field_simp [hden]

private lemma spinorNormSq_one_pair (z : ℂ) :
    spinorNormSq ![1, z] = 1 + Complex.normSq z := by
  simp [spinorNormSq]

/-- Exact `SU(2) → SO(3)` stereographic equivariance for the spinor action `g *ᵥ ![1, z]`:
`su2AdjointVec g (stereoS2 z) = stereoS2 (mobiusSU2 (g 1 1) (g 1 0) z)`. -/
theorem su2AdjointVec_stereoS2_eq_mobius {g : Matrix (Fin 2) (Fin 2) ℂ}
    (hg : IsSU2 g) {z : ℂ} (hden : g 0 1 * z + g 0 0 ≠ 0) :
    su2AdjointVec g (MajoranaConstellationMultipoles.stereoS2 z) =
      MajoranaConstellationMultipoles.stereoS2 (mobiusSU2 (g 1 1) (g 1 0) z) := by
  have hent := su2_entries_form hg
  have hden' : -(starRingEnd ℂ) (g 1 0) * z + (starRingEnd ℂ) (g 1 1) = g 0 1 * z + g 0 0 := by
    rw [hent.1, hent.2.1]
    simp
  set c : ℂ := g 0 1 * z + g 0 0
  set w : ℂ := mobiusSU2 (g 1 1) (g 1 0) z
  have hw_eq : c * w = g 1 1 * z + g 1 0 := by
    dsimp [w, mobiusSU2]
    rw [hden']
    exact mul_div_cancel₀ (g 1 1 * z + g 1 0) hden
  have hvec : g *ᵥ ![1, z] = c • ![1, w] := by
    ext i
    fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, c, add_comm]
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hw_eq, add_comm]
  have hnorm_vec : spinorNormSq (g *ᵥ ![1, z]) = spinorNormSq ![1, z] := by
    have hket := congrArg Matrix.trace (mul_ketBra g ![1, z] ![1, z])
    rw [Matrix.trace_mul_cycle, hg.1, Matrix.one_mul, trace_ketBra, trace_ketBra,
      spinorInner_self, spinorInner_self] at hket
    exact Complex.ofReal_inj.mp hket.symm
  have hnorm_scale : Complex.normSq c * (1 + Complex.normSq w) = 1 + Complex.normSq z := by
    have hsmul : spinorNormSq (c • ![1, w]) = Complex.normSq c * (1 + Complex.normSq w) := by
      simp [spinorNormSq, Complex.normSq_mul, mul_add]
    rw [← hsmul, ← hvec, hnorm_vec, spinorNormSq_one_pair]
  have hspinor := spinorVec_su2_equivariant hg ![1, z]
  rw [hvec, spinorVec_smul, spinorVec_one_pair, spinorVec_one_pair, su2AdjointVec_smul,
    smul_smul] at hspinor
  have hcoeff : Complex.normSq c * ((1 + Complex.normSq w) / 2) = (1 + Complex.normSq z) / 2 := by
    linarith [hnorm_scale]
  rw [hcoeff] at hspinor
  have hpos : (1 + Complex.normSq z) / 2 ≠ 0 := by
    have h := MajoranaConstellationMultipoles.one_add_normSq_pos z
    linarith
  exact smul_right_injective (Fin 3 → ℝ) hpos hspinor.symm

/-- Conjugating `g ∈ SU(2)` by `sigma1` stays in `SU(2)` and intertwines `su2AdjointVec`
directly with `su2ActAffine g z = mobiusSU2 (g 0 0) (g 0 1) z`. -/
theorem su2AdjointVec_stereoS2_equivariant {g : Matrix (Fin 2) (Fin 2) ℂ}
    (hg : IsSU2 g) {z : ℂ} (hz : -star (g 0 1) * z + star (g 0 0) ≠ 0) :
    su2AdjointVec (sigma1 * g * sigma1) (MajoranaConstellationMultipoles.stereoS2 z) =
      MajoranaConstellationMultipoles.stereoS2 (su2ActAffine g z) := by
  have hs1_sq : sigma1 * sigma1 = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [sigma1, Matrix.mul_apply, Fin.sum_univ_two]
  have hs1_herm : sigma1ᴴ = sigma1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [sigma1, Matrix.conjTranspose_apply]
  have hs1_det : Matrix.det sigma1 = (-1 : ℂ) := by
    rw [Matrix.det_fin_two]; simp [sigma1]
  have hg' : IsSU2 (sigma1 * g * sigma1) := by
    refine ⟨?_, ?_⟩
    · calc (sigma1 * g * sigma1)ᴴ * (sigma1 * g * sigma1)
          = sigma1 * (gᴴ * (sigma1 * sigma1) * g) * sigma1 := by
              simp only [Matrix.conjTranspose_mul, hs1_herm, Matrix.mul_assoc]
        _ = sigma1 * (gᴴ * g) * sigma1 := by
              rw [hs1_sq, Matrix.mul_one]
        _ = sigma1 * sigma1 := by rw [hg.1, Matrix.mul_one]
        _ = 1 := hs1_sq
    · rw [Matrix.det_mul, Matrix.det_mul, hs1_det, hg.2]
      ring
  have h00 : (sigma1 * g * sigma1) 0 0 = g 1 1 := by
    simp [sigma1, Matrix.mul_apply, Fin.sum_univ_two]
  have h01 : (sigma1 * g * sigma1) 0 1 = g 1 0 := by
    simp [sigma1, Matrix.mul_apply, Fin.sum_univ_two]
  have h10 : (sigma1 * g * sigma1) 1 0 = g 0 1 := by
    simp [sigma1, Matrix.mul_apply, Fin.sum_univ_two]
  have h11 : (sigma1 * g * sigma1) 1 1 = g 0 0 := by
    simp [sigma1, Matrix.mul_apply, Fin.sum_univ_two]
  have hent := su2_entries_form hg
  have hden : (sigma1 * g * sigma1) 0 1 * z + (sigma1 * g * sigma1) 0 0 ≠ 0 := by
    rw [h01, h00, hent.2.1, hent.1]
    exact hz
  have heq := su2AdjointVec_stereoS2_eq_mobius hg' hden
  rw [h11, h10] at heq
  exact heq

private lemma mobiusSU2_neg (a b z : ℂ) :
    mobiusSU2 (-a) (-b) z = mobiusSU2 a b z := by
  unfold mobiusSU2
  have hnum : -a * z + -b = -(a * z + b) := by ring
  have hden : -star (-b) * z + star (-a) = -(-star b * z + star a) := by
    rw [star_neg, star_neg]
    ring
  rw [hnum, hden, neg_div_neg_eq]

/-- `SU(2) → SO(3)` double-cover invariance: `g` and `-g` induce the exact same Möbius map,
adjoint `SO(3)` rotation, and Bloch vector. -/
theorem su2_double_cover_trivial_on_constellation (g : Matrix (Fin 2) (Fin 2) ℂ)
    (z α β : ℂ) (v : Fin 3 → ℝ) :
    su2ActAffine (-g) z = su2ActAffine g z ∧
    su2AdjointVec (-g) v = su2AdjointVec g v ∧
    blochVec (-α) (-β) = blochVec α β := by
  refine ⟨?_, ?_, blochVec_neg_invariant α β⟩
  · exact mobiusSU2_neg (g 0 0) (g 0 1) z
  · funext a
    simp [su2AdjointVec]

/-- Spin-`1/2` time reversal `timeRev2` sends each nonzero finite Majorana star `z`
to its antipode `-stereoS2 z` via `timeRev2_affineChart_antipodal` and
`stereoS2_antipodal_inversion`. -/
theorem timeRev2_antipodal_on_star {z : ℂ} (hz : z ≠ 0) :
    spinorAffineCoordinate (timeRev2 ![1, z]) = -(star z)⁻¹ ∧
    MajoranaConstellationMultipoles.stereoS2 (spinorAffineCoordinate (timeRev2 ![1, z])) =
      -MajoranaConstellationMultipoles.stereoS2 z := by
  have h0 : (![1, z] : Fin 2 → ℂ) 0 ≠ 0 := by simp
  have h1 : (![1, z] : Fin 2 → ℂ) 1 ≠ 0 := by simp [hz]
  have hchart := timeRev2_affineChart_antipodal h0 h1
  have hcoord : spinorAffineCoordinate ![1, z] = z := by
    simp [spinorAffineCoordinate]
  rw [hcoord] at hchart
  have hanti : majoranaAntipodalChart z = -(star z)⁻¹ := by
    unfold majoranaAntipodalChart
    ring
  rw [hanti] at hchart
  refine ⟨hchart, ?_⟩
  rw [hchart]
  ext i
  exact MajoranaConstellationMultipoles.stereoS2_antipodal_inversion z hz i

end SU2AndTimeReversalCovariance

-- ============================================================================
-- Section 4: Multi-Sector Non-Collapse (Constellation ≠ Whole Many-Body State)
-- ============================================================================

section MultiSectorNonCollapse

/-- **Multi-Sector Non-Collapse Theorem**:
A many-body state `Ψ : MultiSpinSectorSpace Jset mult` supported on at least two distinct
spin sectors `j₁ ≠ j₂` (`Ψ ⟨j₁, hj₁⟩ ≠ 0` and `Ψ ⟨j₂, hj₂⟩ ≠ 0`) cannot be an eigenvector
of `spinSectorCasimirOp Jset mult` for any eigenvalue `λ : ℂ`, and therefore cannot be
collapsed into a single fixed-`j` Majorana constellation. -/
theorem mixed_spin_sectors_not_casimir_eigenstate
    (Jset : Finset ℕ) (mult : ℕ → ℕ)
    {j₁ j₂ : ℕ} (hj₁ : j₁ ∈ Jset) (hj₂ : j₂ ∈ Jset) (hne : j₁ ≠ j₂)
    (Ψ : MultiSpinSectorSpace Jset mult)
    (hsupp₁ : Ψ ⟨j₁, hj₁⟩ ≠ 0) (hsupp₂ : Ψ ⟨j₂, hj₂⟩ ≠ 0) :
    ∀ lam : ℂ, spinSectorCasimirOp Jset mult Ψ ≠ lam • Ψ := by
  intro lam heig
  have h1 : ((spinCasimirValue j₁ : ℂ) - lam) • Ψ ⟨j₁, hj₁⟩ = 0 := by
    have hrow := congrFun heig ⟨j₁, hj₁⟩
    simp only [spinSectorCasimirOp_apply, Pi.smul_apply] at hrow
    rw [sub_smul, hrow, sub_self]
  have h2 : ((spinCasimirValue j₂ : ℂ) - lam) • Ψ ⟨j₂, hj₂⟩ = 0 := by
    have hrow := congrFun heig ⟨j₂, hj₂⟩
    simp only [spinSectorCasimirOp_apply, Pi.smul_apply] at hrow
    rw [sub_smul, hrow, sub_self]
  have hlam₁ : (spinCasimirValue j₁ : ℂ) = lam :=
    sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_right hsupp₁)
  have hlam₂ : (spinCasimirValue j₂ : ℂ) = lam :=
    sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right hsupp₂)
  have hcasC : (spinCasimirValue j₁ : ℂ) = (spinCasimirValue j₂ : ℂ) := hlam₁.trans hlam₂.symm
  have hcasR : spinCasimirValue j₁ = spinCasimirValue j₂ := Complex.ofReal_inj.mp hcasC
  exact hne (spinCasimirValue_injective hcasR)

/-- Concrete inhabited multi-sector witness mixing a spin-`0` singlet (`twoJ = 0`)
and a spin-`1` triplet (`twoJ = 2`), demonstrating both per-sector Majorana constellation
attachment and multi-sector non-collapse. -/
theorem singlet_triplet_mixed_state_not_single_constellation :
    let Jset : Finset ℕ := {0, 2}
    let mult : ℕ → ℕ := fun _ => 1
    let c0 : FixedJMajoranaConstellation 0 := spinCoherentConstellation 0 0
    let c2 : FixedJMajoranaConstellation 2 := spin1VietaConstellation 1 (-1)
    let Ψ : MultiSpinSectorSpace Jset mult := fun twoJ _ =>
      if h : twoJ.1 = 0 then h ▸ c0.state
      else if h2 : twoJ.1 = 2 then h2 ▸ c2.state
      else 0
    (∀ lam : ℂ, spinSectorCasimirOp Jset mult Ψ ≠ lam • Ψ) ∧
    c2.starsS2 = ![ ![1, 0, 0], ![-1, 0, 0] ] := by
  intro Jset mult c0 c2 Ψ
  have hj0 : (0 : ℕ) ∈ Jset := by simp [Jset]
  have hj2 : (2 : ℕ) ∈ Jset := by simp [Jset]
  have hsupp0 : Ψ ⟨0, hj0⟩ ≠ 0 := by
    intro hzero
    have h0 : Ψ ⟨0, hj0⟩ 0 = 0 := congrFun hzero 0
    dsimp only [Ψ] at h0
    simp only [↓reduceDIte] at h0
    exact c0.state_ne_zero h0
  have hsupp2 : Ψ ⟨2, hj2⟩ ≠ 0 := by
    intro hzero
    have h0 : Ψ ⟨2, hj2⟩ 0 = 0 := congrFun hzero 0
    dsimp only [Ψ] at h0
    have h20 : ¬ (2 : ℕ) = 0 := by norm_num
    simp only [h20, ↓reduceDIte] at h0
    exact c2.state_ne_zero h0
  refine ⟨mixed_spin_sectors_not_casimir_eigenstate Jset mult hj0 hj2 (by norm_num) Ψ hsupp0 hsupp2, ?_⟩
  ext k i
  fin_cases k <;> fin_cases i <;>
    simp [c2, spin1VietaConstellation, MajoranaConstellationMultipoles.stereoS2] <;>
    norm_num

end MultiSectorNonCollapse

#print axioms effectiveSpin_of_spinCasimirValue
#print axioms embedMultiSpinSector_comp_casimir
#print axioms homogMajoranaPoly_vietaKet
#print axioms FixedJMajoranaConstellation.state_ne_zero
#print axioms FixedJMajoranaConstellation.state_zero_eq_zero_of_star_none
#print axioms axialK0Constellation_multipoles
#print axioms triaxialSquareConstellation_multipoles
#print axioms tetrahedronConstellation_multipoles
#print axioms su2ActAffine_preserves_chordal
#print axioms su2AdjointVec_stereoS2_eq_mobius
#print axioms su2AdjointVec_stereoS2_equivariant
#print axioms su2_double_cover_trivial_on_constellation
#print axioms timeRev2_antipodal_on_star
#print axioms mixed_spin_sectors_not_casimir_eigenstate
#print axioms singlet_triplet_mixed_state_not_single_constellation

end InfoGeometry.Nuclear.FixedJMajoranaConstellationBridge
