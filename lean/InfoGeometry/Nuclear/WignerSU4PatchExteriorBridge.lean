/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Nuclear.CoreClusterPatchMultiplet
import Mathlib.Algebra.Star.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

namespace InfoGeometry.Nuclear.WignerSU4PatchExteriorBridge

open InfoGeometry.Nuclear.CoreClusterPatchMultiplet

/-!
# 5-Graded Wigner SU(4) Exterior Algebra & 3×3 Core-Cluster Patch Bridge
# 1. Exterior Dimensions `C(4, k) = (1, 4, 6, 4, 1)` (total `2⁴ = 16`) & Klein `6 = 3 ⊕ 3`
# 2. Hodge Particle–Hole Complement `hodgeComplement (z, n) = (2 - z, 2 - n)` on the 3×3 Patch
# 3. 4-Tile `δV_pn` Telescope for the `α`-Quartet Correlation Energy
# 4. Noncommutative Peirce Complement Pauli Blocking `Q_val = 1 - R_core`
-/

-- ============================================================================
-- Section 1: 5-Graded Wigner SU(4) Exterior Dimensions
-- ============================================================================

section ExteriorDimensions

def wignerExteriorDim (k : ℕ) : ℕ := Nat.choose 4 k

def patchGrade (k : ℕ) : ℤ := (k : ℤ) - 2

theorem wignerExterior_values :
    wignerExteriorDim 0 = 1 ∧ wignerExteriorDim 1 = 4 ∧
    wignerExteriorDim 2 = 6 ∧ wignerExteriorDim 3 = 4 ∧
    wignerExteriorDim 4 = 1 := by
  unfold wignerExteriorDim
  decide

theorem wignerExterior_sum_eq_sixteen :
    wignerExteriorDim 0 + wignerExteriorDim 1 + wignerExteriorDim 2 +
    wignerExteriorDim 3 + wignerExteriorDim 4 = 16 := by
  unfold wignerExteriorDim
  decide

theorem wignerExterior_hodge_symm (k : ℕ) (hk : k ≤ 4) :
    wignerExteriorDim (4 - k) = wignerExteriorDim k := by
  unfold wignerExteriorDim
  exact Nat.choose_symm hk

theorem klein_quadric_six_split : wignerExteriorDim 2 = 3 + 3 := by
  unfold wignerExteriorDim
  decide

theorem patchGrade_symm (k : ℕ) (hk : k ≤ 4) :
    patchGrade (4 - k) = - patchGrade k := by
  unfold patchGrade
  rw [Int.ofNat_sub hk]
  ring

end ExteriorDimensions

-- ============================================================================
-- Section 2: Hodge Particle–Hole Duality on the 3×3 Patch
-- ============================================================================

section PatchHodgeDuality

/-- Hodge particle–hole complement inside the `(2, 2)` α-valence shell: `(z, n) ↦ (2 - z, 2 - n)`. -/
def hodgeComplement (c : ClusterTuple) : ClusterTuple :=
  ⟨2 - c.z, 2 - c.n⟩

theorem hodgeComplement_involutive (c : ClusterTuple) (hz : c.z ≤ 2) (hn : c.n ≤ 2) :
    hodgeComplement (hodgeComplement c) = c := by
  cases c with
  | mk z n =>
    simp only [hodgeComplement, Nat.sub_sub_self hz, Nat.sub_sub_self hn]

theorem hodgeComplement_massNumber (c : ClusterTuple) (hz : c.z ≤ 2) (hn : c.n ≤ 2) :
    ClusterTuple.massNumber (hodgeComplement c) = 4 - ClusterTuple.massNumber c := by
  cases c with
  | mk z n =>
    simp only [hodgeComplement, ClusterTuple.massNumber]
    apply Nat.eq_sub_of_add_eq
    calc (2 - z) + (2 - n) + (z + n)
        = ((2 - z) + z) + ((2 - n) + n) := by omega
      _ = 2 + 2 := by rw [Nat.sub_add_cancel hz, Nat.sub_add_cancel hn]
      _ = 4 := rfl

theorem hodgeComplement_grade_neg (c : ClusterTuple) (hz : c.z ≤ 2) (hn : c.n ≤ 2) :
    patchGrade (ClusterTuple.massNumber (hodgeComplement c)) =
      - patchGrade (ClusterTuple.massNumber c) := by
  rw [hodgeComplement_massNumber c hz hn]
  apply patchGrade_symm
  cases c
  exact Nat.add_le_add hz hn

theorem hodgeComplement_isospin2Tz_neg (c : ClusterTuple) (hz : c.z ≤ 2) (hn : c.n ≤ 2) :
    ClusterTuple.isospin2Tz (hodgeComplement c) = - ClusterTuple.isospin2Tz c := by
  cases c with
  | mk z n =>
    simp only [hodgeComplement, ClusterTuple.isospin2Tz, Int.ofNat_sub hz, Int.ofNat_sub hn]
    ring

theorem hodgeComplement_core_eq_alpha : hodgeComplement ClusterTuple.core = ClusterTuple.alpha := rfl
theorem hodgeComplement_proton_eq_tritium : hodgeComplement ClusterTuple.proton = ClusterTuple.tritium := rfl
theorem hodgeComplement_neutron_eq_he3 : hodgeComplement ClusterTuple.neutron = ClusterTuple.he3 := rfl
theorem hodgeComplement_deuteron_eq_deuteron : hodgeComplement ClusterTuple.deuteron = ClusterTuple.deuteron := rfl

end PatchHodgeDuality

-- ============================================================================
-- Section 3: 4-Tile δV_pn Telescope for the α-Quartet Correlation Energy
-- ============================================================================

section QuartetDoubleDifference

variable {R : Type*} [CommRing R]

def deltaVpn2x2 (E : ℕ → ℕ → R) (dz dn : ℕ) : R :=
  (E (dz + 1) (dn + 1) - E (dz + 1) dn) - (E dz (dn + 1) - E dz dn)

def alphaQuartetCorrelation (E : ℕ → ℕ → R) : R :=
  E 2 2 - E 2 0 - E 0 2 + E 0 0

/--
**4-Tile `δV_pn` Telescope Theorem:**
The α-quartet double difference across the `(0,0) → (2,2)` patch equals the exact
sum of the four elementary `1×1` `δV_pn` cells over any commutative ring `R`.
-/
theorem alphaQuartet_eq_four_tile_deltaVpn_sum (E : ℕ → ℕ → R) :
    alphaQuartetCorrelation E =
      deltaVpn2x2 E 0 0 + deltaVpn2x2 E 1 0 + deltaVpn2x2 E 0 1 + deltaVpn2x2 E 1 1 := by
  unfold alphaQuartetCorrelation deltaVpn2x2
  ring

theorem deltaVpn2x2_affine_zero (E0 a b : R) (dz dn : ℕ) :
    deltaVpn2x2 (fun i j => E0 + (i : R) * a + (j : R) * b) dz dn = 0 := by
  unfold deltaVpn2x2
  push_cast
  ring

theorem alphaQuartet_affine_zero (E0 a b : R) :
    alphaQuartetCorrelation (fun i j => E0 + (i : R) * a + (j : R) * b) = 0 := by
  rw [alphaQuartet_eq_four_tile_deltaVpn_sum]
  simp [deltaVpn2x2_affine_zero]

end QuartetDoubleDifference

-- ============================================================================
-- Section 4: Peirce Complement Pauli Blocking Q_val = 1 - R_core
-- ============================================================================

section PeircePauliBlocking

variable {A : Type*} [Ring A]

structure CorePeirceProjector (A : Type*) [Ring A] where
  R_core : A
  h_idem : R_core * R_core = R_core

namespace CorePeirceProjector

def zero (A : Type*) [Ring A] : CorePeirceProjector A where
  R_core := 0
  h_idem := by simp

instance (A : Type*) [Ring A] : Inhabited (CorePeirceProjector A) where
  default := zero A

variable (P : CorePeirceProjector A)

def Q_val : A := 1 - P.R_core

theorem Q_val_idem : P.Q_val * P.Q_val = P.Q_val := by
  unfold Q_val
  calc (1 - P.R_core) * (1 - P.R_core)
      = 1 - 2 * P.R_core + P.R_core * P.R_core := by noncomm_ring
    _ = 1 - P.R_core := by rw [P.h_idem]; noncomm_ring

theorem R_core_mul_Q_val : P.R_core * P.Q_val = 0 := by
  unfold Q_val
  calc P.R_core * (1 - P.R_core)
      = P.R_core - P.R_core * P.R_core := by noncomm_ring
    _ = 0 := by rw [P.h_idem]; noncomm_ring

theorem Q_val_mul_R_core : P.Q_val * P.R_core = 0 := by
  unfold Q_val
  calc (1 - P.R_core) * P.R_core
      = P.R_core - P.R_core * P.R_core := by noncomm_ring
    _ = 0 := by rw [P.h_idem]; noncomm_ring

theorem core_polarization_peirce_split (H : A) :
    H = P.R_core * H * P.R_core + P.R_core * H * P.Q_val +
        P.Q_val * H * P.R_core + P.Q_val * H * P.Q_val := by
  unfold Q_val
  noncomm_ring

end CorePeirceProjector

end PeircePauliBlocking

-- ============================================================================
-- Section 5: Orthogonal Mixing Sum-Rule & Faithful Kato Overlap Positivity
-- ============================================================================

section MixingSumRuleAndKatoPositivity

variable {A : Type*} [Ring A] [StarRing A]

/--
**Exact QPM / Configuration-Mixing Sum-Rule Conservation Theorem:**
Under any cyclic additive trace `τ` and right-unitary mixing `U * star U = 1`,
the total transition strength `τ (star U * S * U) = τ S` is strictly conserved.
-/
theorem orthogonal_mixing_sum_rule_conserved
    {R : Type*} [AddCommGroup R]
    (τ : A →+ R) (hcyc : ∀ a b : A, τ (a * b) = τ (b * a))
    (S U : A) (hU_right : U * star U = 1) :
    τ (star U * S * U) = τ S := by
  calc τ (star U * S * U)
      = τ (star U * (S * U)) := by rw [mul_assoc]
    _ = τ ((S * U) * star U) := hcyc _ _
    _ = τ (S * (U * star U)) := by rw [mul_assoc]
    _ = τ (S * 1) := by rw [hU_right]
    _ = τ S := by rw [mul_one]

/--
**Faithful Kato Cluster-Overlap Positivity Theorem:**
For any distinct self-adjoint cluster/mirror projectors `Pp ≠ Qp`, the Kato
displacement trace `τ ((Pp - Qp) * (Pp - Qp))` is strictly positive under any
faithful positive trace `τ`.
-/
theorem kato_cluster_overlap_trace_positivity
    {R : Type*} [AddCommGroup R] [PartialOrder R]
    (τ : A →+ R)
    (h_pos : ∀ X : A, X ≠ 0 → 0 < τ (star X * X))
    (Pp Qp : A) (hP_star : star Pp = Pp) (hQ_star : star Qp = Qp)
    (h_ne : Pp - Qp ≠ 0) :
    0 < τ ((Pp - Qp) * (Pp - Qp)) := by
  have h_star : star (Pp - Qp) = Pp - Qp := by
    rw [star_sub, hP_star, hQ_star]
  calc (0 : R) < τ (star (Pp - Qp) * (Pp - Qp)) := h_pos (Pp - Qp) h_ne
    _ = τ ((Pp - Qp) * (Pp - Qp)) := by rw [h_star]

end MixingSumRuleAndKatoPositivity

end InfoGeometry.Nuclear.WignerSU4PatchExteriorBridge
