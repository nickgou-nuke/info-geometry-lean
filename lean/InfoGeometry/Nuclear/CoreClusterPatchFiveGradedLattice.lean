/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Data.Fin.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# 5-Graded `3 × 3` Core + Cluster Isotope Patch (`Λ^k(ℂ⁴)` & `ℤ²` Separation Cocycles)

Formalizes the algebraic geometry of a `3 × 3` isotope-chart patch `(Z₀ + ΔZ, N₀ + ΔN)`
(`ΔZ, ΔN ∈ {0, 1, 2}`) around a fixed core `(Z₀, N₀)` orbited by
`{n, p, np(d), 2n, 2p, t(³H), ³He, α}`:

1. **`FiveGradedCoreClusterSU4Patch`**:
   - Five exterior-algebra grades `k ∈ {0, 1, 2, 3, 4}` (`1, 4, 6, 4, 1`, sum `16`),
     Hodge duality `dim(k) = dim(4 - k)`, and fermion-parity `ℤ₂` grading,
   - Coordinate-free Peirce core–valence exclusion (`Q_val = 1 - R_core` for `R_core² = R_core`)
     and off-diagonal core-polarization block annihilation,
   - Concrete non-abelian `2 × 2` matrix witness.

2. **`IsotopePatchClusterCocycles`**:
   - Exact `ℤ²` cluster-step separation cocycle `clusterSep_add`,
   - Zhang–Casten–Brenner residual interaction `deltaVpn` via `S_p + S_n - S_d = δV_pn`,
   - Exact `α`-quartet path equivalence (`core + t + p ↔ core + ³He + n`) and
     mirror-cluster `³He ↔ t` core-energy cancellation around `N = Z` cores.
-/

namespace InfoGeometry.Nuclear.CoreClusterPatchFiveGradedLattice

section FiveGradedCoreClusterSU4Patch

/-- Spin–isospin exterior-algebra dimensions `(1, 4, 6, 4, 1)` for `k = 0..4` nucleons
around a fixed core `(Z₀, N₀)`. -/
def exteriorDim : Fin 5 → ℕ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 4
  | ⟨2, _⟩ => 6
  | ⟨3, _⟩ => 4
  | ⟨4, _⟩ => 1

/-- Total `2⁴ = 16`-state dimension across the 5-graded core-plus-cluster patch. -/
theorem exteriorDim_sum :
    exteriorDim 0 + exteriorDim 1 + exteriorDim 2 + exteriorDim 3 + exteriorDim 4 = 16 := by
  decide

/-- Grassmann Hodge duality `dim Λ^k(ℂ⁴) = dim Λ^{4-k}(ℂ⁴)` pairing `core ↔ α` and
`p/n ↔ ³He/t`. -/
theorem exteriorDim_hodge_dual (k : Fin 5) :
    exteriorDim k = exteriorDim ⟨4 - k.val, by omega⟩ := by
  fin_cases k <;> rfl

/-- `ℤ₂` fermion-parity grading across the 5-graded patch (`true` for odd `{n, p, t, ³He}`,
`false` for even `{core, np, 2n, 2p, α}`). -/
def patchFermionParity (z n : ℕ) : Bool :=
  (z + n) % 2 = 1

/-- Mirror cluster exchange `(z, n) ↦ (n, z)` preserves fermion parity. -/
theorem patchFermionParity_mirror (z n : ℕ) :
    patchFermionParity n z = patchFermionParity z n := by
  unfold patchFermionParity
  rw [Nat.add_comm]

section PeirceCoreValenceBlocking

variable {A : Type*} [Ring A]

/-- Valence Peirce complement `Q_val = 1 - R_core` enforcing Pauli/Wildermuth blocking
outside an idempotent core projector `R_core * R_core = R_core`. -/
def valencePeirce (R_core : A) : A :=
  1 - R_core

/-- Orthogonality and idempotence of the core–valence Peirce split `(R_core, Q_val)`. -/
theorem core_valence_peirce_idem_orth {R_core : A} (hR : R_core * R_core = R_core) :
    valencePeirce R_core * valencePeirce R_core = valencePeirce R_core ∧
      R_core * valencePeirce R_core = 0 ∧
      valencePeirce R_core * R_core = 0 := by
  unfold valencePeirce
  refine ⟨?_, ?_, ?_⟩
  · calc
      (1 - R_core) * (1 - R_core) = 1 - 2 * R_core + R_core * R_core := by noncomm_ring
      _ = 1 - R_core := by rw [hR]; noncomm_ring
  · calc
      R_core * (1 - R_core) = R_core - R_core * R_core := by noncomm_ring
      _ = 0 := by rw [hR]; noncomm_ring
  · calc
      (1 - R_core) * R_core = R_core - R_core * R_core := by noncomm_ring
      _ = 0 := by rw [hR]; noncomm_ring

/-- Off-diagonal core-polarization operator `H_pol = R_core H Q_val + Q_val H R_core` has
vanishing diagonal core and valence blocks. -/
theorem core_polarization_diagonal_blocks_zero {R_core H : A} (hR : R_core * R_core = R_core) :
    let Q := valencePeirce R_core
    let H_pol := R_core * H * Q + Q * H * R_core
    R_core * H_pol * R_core = 0 ∧ Q * H_pol * Q = 0 := by
  intro Q H_pol
  rcases core_valence_peirce_idem_orth hR with ⟨_, hRQ, hQR⟩
  refine ⟨?_, ?_⟩
  · calc
      R_core * (R_core * H * Q + Q * H * R_core) * R_core
          = R_core * R_core * H * (Q * R_core) + (R_core * Q) * H * (R_core * R_core) := by
            noncomm_ring
      _ = 0 := by rw [hQR, hRQ]; noncomm_ring
  · calc
      Q * (R_core * H * Q + Q * H * R_core) * Q
          = (Q * R_core) * H * (Q * Q) + Q * Q * H * (R_core * Q) := by noncomm_ring
      _ = 0 := by rw [hQR, hRQ]; noncomm_ring

end PeirceCoreValenceBlocking

section MatrixWitness

def coreProjMat2 : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
def corePolMat2 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]

theorem coreProjMat2_idem : coreProjMat2 * coreProjMat2 = coreProjMat2 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [coreProjMat2, Matrix.mul_apply, Fin.sum_univ_two]

theorem coreProj_pol_noncomm : coreProjMat2 * corePolMat2 ≠ corePolMat2 * coreProjMat2 := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  norm_num [coreProjMat2, corePolMat2, Matrix.mul_apply, Fin.sum_univ_two] at h01

end MatrixWitness

end FiveGradedCoreClusterSU4Patch

section IsotopePatchClusterCocycles

/-- Cluster separation energy `S_{ΔZ, ΔN}(Z, N) = E(Z, N) - E(Z - ΔZ, N - ΔN)` on a `ℤ²`
isotope-chart patch. -/
def clusterSep (E : ℤ → ℤ → ℝ) (ΔZ ΔN Z N : ℤ) : ℝ :=
  E Z N - E (Z - ΔZ) (N - ΔN)

/-- Exact two-step `ℤ²` cluster-addition cocycle on the isotope patch. -/
theorem clusterSep_add (E : ℤ → ℤ → ℝ) (ΔZ₁ ΔN₁ ΔZ₂ ΔN₂ Z N : ℤ) :
    clusterSep E (ΔZ₁ + ΔZ₂) (ΔN₁ + ΔN₂) Z N =
      clusterSep E ΔZ₁ ΔN₁ Z N + clusterSep E ΔZ₂ ΔN₂ (Z - ΔZ₁) (N - ΔN₁) := by
  unfold clusterSep
  have hz : Z - (ΔZ₁ + ΔZ₂) = Z - ΔZ₁ - ΔZ₂ := by ring
  have hn : N - (ΔN₁ + ΔN₂) = N - ΔN₁ - ΔN₂ := by ring
  rw [hz, hn]
  ring

/-- Zhang–Casten–Brenner residual proton–neutron interaction `δV_pn(Z, N)`. -/
def deltaVpn (E : ℤ → ℤ → ℝ) (Z N : ℤ) : ℝ :=
  (E Z N - E (Z - 1) N) - (E Z (N - 1) - E (Z - 1) (N - 1))

/-- Exact identity relating proton, neutron, and deuteron (`np`) separation energies to
the residual `np` interaction `δV_pn`. -/
theorem deltaVpn_eq_sep_excess (E : ℤ → ℤ → ℝ) (Z N : ℤ) :
    clusterSep E 1 0 Z N + clusterSep E 0 1 Z N - clusterSep E 1 1 Z N = deltaVpn E Z N := by
  unfold clusterSep deltaVpn
  ring

/-- Exact `α`-quartet path equivalence around core `(Z₀, N₀)`: adding `t + p` (`(1,2) + (1,0)`)
and adding `³He + n` (`(2,1) + (0,1)`) both reconstruct `clusterSep E 2 2 (Z₀ + 2) (N₀ + 2)`. -/
theorem alpha_quartet_path_equivalence (E : ℤ → ℤ → ℝ) (Z₀ N₀ : ℤ) :
    clusterSep E 1 0 (Z₀ + 2) (N₀ + 2) + clusterSep E 1 2 (Z₀ + 1) (N₀ + 2) =
        clusterSep E 2 2 (Z₀ + 2) (N₀ + 2) ∧
      clusterSep E 0 1 (Z₀ + 2) (N₀ + 2) + clusterSep E 2 1 (Z₀ + 2) (N₀ + 1) =
        clusterSep E 2 2 (Z₀ + 2) (N₀ + 2) := by
  have h1 := clusterSep_add E 1 0 1 2 (Z₀ + 2) (N₀ + 2)
  have h2 := clusterSep_add E 0 1 2 1 (Z₀ + 2) (N₀ + 2)
  refine ⟨?_, ?_⟩
  · have hsum1 : (1 + 1 : ℤ) = 2 := by norm_num
    have hsum2 : (0 + 2 : ℤ) = 2 := by norm_num
    have hz1 : Z₀ + 2 - 1 = Z₀ + 1 := by ring
    have hn1 : N₀ + 2 - 0 = N₀ + 2 := by ring
    rw [hsum1, hsum2, hz1, hn1] at h1
    exact h1.symm
  · have hsum1 : (0 + 2 : ℤ) = 2 := by norm_num
    have hsum2 : (1 + 1 : ℤ) = 2 := by norm_num
    have hz2 : Z₀ + 2 - 0 = Z₀ + 2 := by ring
    have hn2 : N₀ + 2 - 1 = N₀ + 1 := by ring
    rw [hsum1, hsum2, hz2, hn2] at h2
    exact h2.symm

/-- Around any self-conjugate `N = Z` core `(Z₀, Z₀)`, the difference between `³He` (`(2,1)`)
and triton `t` (`(1,2)`) separation energies cancels the core energy identically and reduces to
the mirror Coulomb displacement energy `E(Z₀ + 2, Z₀ + 1) - E(Z₀ + 1, Z₀ + 2)`. -/
theorem mirror_tritium_he3_core_reduction (E : ℤ → ℤ → ℝ) (Z₀ : ℤ) :
    clusterSep E 2 1 (Z₀ + 2) (Z₀ + 1) - clusterSep E 1 2 (Z₀ + 1) (Z₀ + 2) =
      E (Z₀ + 2) (Z₀ + 1) - E (Z₀ + 1) (Z₀ + 2) := by
  unfold clusterSep
  have hz1 : Z₀ + 2 - 2 = Z₀ := by ring
  have hn1 : Z₀ + 1 - 1 = Z₀ := by ring
  have hz2 : Z₀ + 1 - 1 = Z₀ := by ring
  have hn2 : Z₀ + 2 - 2 = Z₀ := by ring
  simp only [hz1, hn1, hz2, hn2]
  ring

end IsotopePatchClusterCocycles

end InfoGeometry.Nuclear.CoreClusterPatchFiveGradedLattice
