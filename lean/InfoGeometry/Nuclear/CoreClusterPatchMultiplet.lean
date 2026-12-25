/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Ring.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace InfoGeometry.Nuclear.CoreClusterPatchMultiplet

/-!
# Core + Cluster Isotope Patch Multiplet
1. **Cluster Tuple Classification:** `(n, p, np/d, t, ³He, α)` around core `(Z₀, N₀)`.
2. **Wildermuth Pauli Exclusion Quanta Threshold:** `2 n_rad + L ≥ Q₀`.
3. **Core–Cluster Energy Additivity & Isoscalar/Isovector Split:** mirror cluster sums & diffs.
4. **Isotope Patch Addition Algebra:** `p + n = d`, `d + d = α`, `p + 2n = t`, `2p + n = ³He`.
-/

section ClusterTupleClassification

structure ClusterTuple where
  z : ℕ
  n : ℕ
  deriving DecidableEq, Repr

namespace ClusterTuple

def core     : ClusterTuple := ⟨0, 0⟩
def neutron  : ClusterTuple := ⟨0, 1⟩
def proton   : ClusterTuple := ⟨1, 0⟩
def deuteron : ClusterTuple := ⟨1, 1⟩
def tritium  : ClusterTuple := ⟨1, 2⟩
def he3      : ClusterTuple := ⟨2, 1⟩
def alpha    : ClusterTuple := ⟨2, 2⟩

def massNumber (c : ClusterTuple) : ℕ := c.z + c.n

/-- Isospin 3-component `2 T_z = Z - N`. -/
def isospin2Tz (c : ClusterTuple) : ℤ := (c.z : ℤ) - (c.n : ℤ)

theorem alpha_mass_number : massNumber alpha = 4 := rfl
theorem tritium_mass_number : massNumber tritium = 3 := rfl
theorem he3_mass_number : massNumber he3 = 3 := rfl
theorem deuteron_mass_number : massNumber deuteron = 2 := rfl

theorem tritium_he3_mirror_isospin :
    isospin2Tz tritium = - isospin2Tz he3 := rfl

theorem alpha_isospin_zero : isospin2Tz alpha = 0 := rfl
theorem deuteron_isospin_zero : isospin2Tz deuteron = 0 := rfl

end ClusterTuple

end ClusterTupleClassification

section WildermuthCondition

/-- Total harmonic oscillator quanta of relative core-cluster motion: `Q = 2 n_rad + L`. -/
def relativeQuanta (n_rad L : ℕ) : ℕ := 2 * n_rad + L

/-- Wildermuth quanta exclusion threshold `Q₀ ≤ 2 n_rad + L`. -/
theorem wildermuth_exclusion_satisfied (n_rad L Q₀ : ℕ)
    (h_pauli : Q₀ ≤ 2 * n_rad + L) :
    Q₀ ≤ relativeQuanta n_rad L := h_pauli

/-- For an `α`-cluster orbiting `¹⁶O` (`Q₀ = 8`), `2 n_rad + L = 8` spans `L = 0, 2, 4, 6, 8`. -/
theorem alpha_o16_wildermuth_threshold :
    relativeQuanta 4 0 = 8 ∧ relativeQuanta 3 2 = 8 ∧
    relativeQuanta 2 4 = 8 ∧ relativeQuanta 1 6 = 8 ∧
    relativeQuanta 0 8 = 8 := by
  unfold relativeQuanta
  decide

end WildermuthCondition

section PatchEnergyDecomposition

variable {R : Type*} [CommRing R]

/-- Total binding energy `E(Z₀+z, N₀+n) = E_core + E_cluster + V_int(z, n)`. -/
def patchEnergy (E_core E_cluster V_int : R) : R :=
  E_core + E_cluster + V_int

theorem patch_interaction_energy_extraction (E_core E_cluster V_int : R) :
    patchEnergy E_core E_cluster V_int - (E_core + E_cluster) = V_int := by
  unfold patchEnergy
  ring

/-- Isoscalar–isovector + Coulomb decomposition `V_int(z, n) = V₀ + tz * V₁ + V_c`. -/
def clusterPotential (V₀ V₁ V_c : R) (tz : ℤ) : R :=
  V₀ + (tz : R) * V₁ + V_c

/-- Mirror cluster sum (`t` vs `³He`) cancels the isovector interaction `V₁` identically. -/
theorem mirror_cluster_potential_sum (V₀ V₁ V_ct V_che3 : R) :
    clusterPotential V₀ V₁ V_ct (-1) + clusterPotential V₀ V₁ V_che3 1 =
      2 * V₀ + V_ct + V_che3 := by
  unfold clusterPotential
  push_cast
  ring

/-- Mirror cluster difference (`³He` vs `t`) isolates `2 V₁ + (V_c(³He) - V_c(t))`. -/
theorem mirror_cluster_potential_diff (V₀ V₁ V_ct V_che3 : R) :
    clusterPotential V₀ V₁ V_che3 1 - clusterPotential V₀ V₁ V_ct (-1) =
      2 * V₁ + (V_che3 - V_ct) := by
  unfold clusterPotential
  push_cast
  ring

end PatchEnergyDecomposition

section IsotopePatchAlgebra

def addCluster (c1 c2 : ClusterTuple) : ClusterTuple :=
  ⟨c1.z + c2.z, c1.n + c2.n⟩

instance : Add ClusterTuple := ⟨addCluster⟩

theorem addCluster_massNumber (c1 c2 : ClusterTuple) :
    ClusterTuple.massNumber (c1 + c2) =
      ClusterTuple.massNumber c1 + ClusterTuple.massNumber c2 := by
  change (c1.z + c2.z) + (c1.n + c2.n) = (c1.z + c1.n) + (c2.z + c2.n)
  omega

theorem addCluster_isospin2Tz (c1 c2 : ClusterTuple) :
    ClusterTuple.isospin2Tz (c1 + c2) =
      ClusterTuple.isospin2Tz c1 + ClusterTuple.isospin2Tz c2 := by
  change ((c1.z + c2.z : ℕ) : ℤ) - ((c1.n + c2.n : ℕ) : ℤ) =
    ((c1.z : ℤ) - (c1.n : ℤ)) + ((c2.z : ℤ) - (c2.n : ℤ))
  push_cast
  omega

theorem two_deuterons_eq_alpha :
    ClusterTuple.deuteron + ClusterTuple.deuteron = ClusterTuple.alpha := rfl

theorem proton_plus_neutron_eq_deuteron :
    ClusterTuple.proton + ClusterTuple.neutron = ClusterTuple.deuteron := rfl

theorem proton_plus_two_neutrons_eq_tritium :
    ClusterTuple.proton + ClusterTuple.neutron + ClusterTuple.neutron = ClusterTuple.tritium := rfl

theorem two_protons_plus_neutron_eq_he3 :
    ClusterTuple.proton + ClusterTuple.proton + ClusterTuple.neutron = ClusterTuple.he3 := rfl

end IsotopePatchAlgebra

section FiveGradedWignerSU4Patch

/-- 5-graded degree on the `3 × 3` core-plus-cluster tile: `k - 2 ∈ {-2, -1, 0, +1, +2}`. -/
def patchGrade (c : ClusterTuple) : ℤ :=
  (ClusterTuple.massNumber c : ℤ) - 2

theorem patchGrade_bounds (c : ClusterTuple) (hz : c.z ≤ 2) (hn : c.n ≤ 2) :
    -2 ≤ patchGrade c ∧ patchGrade c ≤ 2 := by
  unfold patchGrade ClusterTuple.massNumber
  have hz' : (c.z : ℤ) ≤ 2 := Int.ofNat_le.mpr hz
  have hn' : (c.n : ℤ) ≤ 2 := Int.ofNat_le.mpr hn
  omega

/-- Grassmann Hodge duality `Λ^k(ℂ⁴) ↔ Λ^(4-k)(ℂ⁴)` on the `3 × 3` patch: `(z, n) ↦ (2 - z, 2 - n)`. -/
def hodgeDualCluster (c : ClusterTuple) : ClusterTuple :=
  ⟨2 - c.z, 2 - c.n⟩

theorem hodgeDual_involutive (c : ClusterTuple) (hz : c.z ≤ 2) (hn : c.n ≤ 2) :
    hodgeDualCluster (hodgeDualCluster c) = c := by
  rcases c with ⟨z, n⟩
  dsimp at hz hn
  simp only [hodgeDualCluster, ClusterTuple.mk.injEq]
  omega

theorem hodgeDual_grade_neg (c : ClusterTuple) (hz : c.z ≤ 2) (hn : c.n ≤ 2) :
    patchGrade (hodgeDualCluster c) = - patchGrade c := by
  unfold patchGrade hodgeDualCluster ClusterTuple.massNumber
  dsimp
  have hz' : (c.z : ℤ) ≤ 2 := Int.ofNat_le.mpr hz
  have hn' : (c.n : ℤ) ≤ 2 := Int.ofNat_le.mpr hn
  omega

theorem hodgeDual_alpha_core : hodgeDualCluster ClusterTuple.alpha = ClusterTuple.core := rfl
theorem hodgeDual_tritium_proton : hodgeDualCluster ClusterTuple.proton = ClusterTuple.tritium := rfl
theorem hodgeDual_he3_neutron : hodgeDualCluster ClusterTuple.neutron = ClusterTuple.he3 := rfl

section QuartetDoubleDifference

variable {R : Type*} [CommRing R]

/-- `2 × 2` double difference isolating `np` pairing / quartet correlation `(E₁₁ - E₁₀) - (E₀₁ - E₀₀)`. -/
def quartetDoubleDiff (E00 E10 E01 E11 : R) : R :=
  (E11 - E10) - (E01 - E00)

theorem quartetDoubleDiff_symmetric (E00 E10 E01 E11 : R) :
    quartetDoubleDiff E00 E10 E01 E11 = (E11 - E01) - (E10 - E00) := by
  unfold quartetDoubleDiff
  ring

/-- The four `2 × 2` `δV_pn` tiles across the `3 × 3` patch telescope onto the outer `α`-corners. -/
theorem alpha_patch_quartet_sum (E00 E10 E20 E01 E11 E21 E02 E12 E22 : R) :
    quartetDoubleDiff E00 E10 E01 E11 + quartetDoubleDiff E10 E20 E11 E21 +
      quartetDoubleDiff E01 E11 E02 E12 + quartetDoubleDiff E11 E21 E12 E22 =
      (E22 - E20) - (E02 - E00) := by
  unfold quartetDoubleDiff
  ring

end QuartetDoubleDifference

end FiveGradedWignerSU4Patch

end InfoGeometry.Nuclear.CoreClusterPatchMultiplet
