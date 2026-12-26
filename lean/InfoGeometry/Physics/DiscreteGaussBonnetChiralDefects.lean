/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.DiscreteGaussBonnetKleinBridge
import InfoGeometry.Physics.DrazinCyclicModule
import InfoGeometry.Physics.KleinPinPolarizedWeilDescent
import InfoGeometry.Physics.ChiralHodgeDrazinBerezinianJetExample
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Physics.DiscreteGaussBonnetChiralDefects

open InfoGeometry.Canonical
open InfoGeometry.Canonical.FiniteTomitaKuboMori
open InfoGeometry.Canonical.KleinBerezinianCocycle
open InfoGeometry.Canonical.KleinGlobalBerezinianDescent
open InfoGeometry.Canonical.KleinPinMultiplierComparison
open InfoGeometry.Canonical.KleinPresentedGroup
open InfoGeometry.Physics.ChiralHodgeDiracDrazinBerezinianBridge
open InfoGeometry.Physics.ChiralHodgeDrazinBerezinianJetExample
open InfoGeometry.Physics.ChiralHodgeDrazinBerezinianLocalIndex
open InfoGeometry.Physics.DrazinCyclicModule
open InfoGeometry.Physics.KleinPinPolarizedWeilDescent
open InfoGeometry.Physics.PolarizedChiralCurvatureGram
open scoped BigOperators

/-! ## Trivalent Graph Discrete Gauss–Bonnet Theorem -/

/-- A finite trivalent cell decomposition (`3 * V = 2 * E`) with face counts `F_n`
supported on `faceSupport`. -/
structure TrivalentDefectGraph where
  V : ℕ
  E : ℕ
  F : ℕ
  faceCount : ℕ → ℕ
  faceSupport : Finset ℕ
  trivalent : 3 * V = 2 * E
  faceEdgeSum : ∑ n ∈ faceSupport, n * faceCount n = 2 * E
  totalFaces : ∑ n ∈ faceSupport, faceCount n = F
  support_complete : ∀ n, n ∉ faceSupport → faceCount n = 0

/-- Constructive tetrahedron witness (`V = 4`, `E = 6`, `F = 4`, `F_3 = 4`, `χ = 2`). -/
def tetrahedron : TrivalentDefectGraph where
  V := 4
  E := 6
  F := 4
  faceCount := fun n => if n = 3 then 4 else 0
  faceSupport := {3}
  trivalent := rfl
  faceEdgeSum := by simp
  totalFaces := by simp
  support_complete := by
    intro n hn
    simp only [Finset.mem_singleton] at hn
    simp [hn]

instance : Inhabited TrivalentDefectGraph := ⟨tetrahedron⟩

/-- Constructive minimal hexagonal torus (`V = 2`, `E = 3`, `F = 1`, `F_6 = 1`, `χ = 0`). -/
def hexagonalTorus : TrivalentDefectGraph where
  V := 2
  E := 3
  F := 1
  faceCount := fun n => if n = 6 then 1 else 0
  faceSupport := {6}
  trivalent := rfl
  faceEdgeSum := by simp
  totalFaces := by simp
  support_complete := by
    intro n hn
    simp only [Finset.mem_singleton] at hn
    simp [hn]

/-- Constructive buckminsterfullerene `C60` witness (`V = 60`, `E = 90`, `F = 32`, `F_5 = 12`, `F_6 = 20`). -/
def fullereneC60 : TrivalentDefectGraph where
  V := 60
  E := 90
  F := 32
  faceCount := fun n => if n = 5 then 12 else if n = 6 then 20 else 0
  faceSupport := {5, 6}
  trivalent := rfl
  faceEdgeSum := by
    rw [Finset.sum_pair (by decide)]
    norm_num
  totalFaces := by
    rw [Finset.sum_pair (by decide)]
    norm_num
  support_complete := by
    intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    simp [hn.1, hn.2]

/-- Total discrete Gaussian curvature defect `∑ (6 - n) F_n`. -/
def totalCurvatureDefect (G : TrivalentDefectGraph) : ℤ :=
  ∑ n ∈ G.faceSupport, (6 - (n : ℤ)) * (G.faceCount n : ℤ)

/-- **Trivalent Discrete Gauss–Bonnet Theorem**:
`∑ (6 - n) F_n = 6 (V - E + F)`. -/
theorem trivalent_discrete_gauss_bonnet (G : TrivalentDefectGraph) :
    totalCurvatureDefect G = 6 * ((G.V : ℤ) - (G.E : ℤ) + (G.F : ℤ)) := by
  have h1 : (∑ n ∈ G.faceSupport, (6 : ℤ) * (G.faceCount n : ℤ)) = 6 * (G.F : ℤ) := by
    rw [← Finset.mul_sum]
    have hF : (∑ n ∈ G.faceSupport, (G.faceCount n : ℤ)) = (G.F : ℤ) := by
      exact_mod_cast G.totalFaces
    rw [hF]
  have h2 : (∑ n ∈ G.faceSupport, (n : ℤ) * (G.faceCount n : ℤ)) = 2 * (G.E : ℤ) := by
    exact_mod_cast G.faceEdgeSum
  have h3 : 3 * (G.V : ℤ) = 2 * (G.E : ℤ) := by
    exact_mod_cast G.trivalent
  calc
    totalCurvatureDefect G
      = ∑ n ∈ G.faceSupport,
          ((6 : ℤ) * (G.faceCount n : ℤ) - (n : ℤ) * (G.faceCount n : ℤ)) := by
        unfold totalCurvatureDefect
        apply Finset.sum_congr rfl
        intro n _
        ring
    _ = (∑ n ∈ G.faceSupport, (6 : ℤ) * (G.faceCount n : ℤ)) -
          (∑ n ∈ G.faceSupport, (n : ℤ) * (G.faceCount n : ℤ)) := by
        rw [Finset.sum_sub_distrib]
    _ = 6 * (G.F : ℤ) - 2 * (G.E : ℤ) := by rw [h1, h2]
    _ = 6 * ((G.V : ℤ) - (G.E : ℤ) + (G.F : ℤ)) := by linarith

/-! ## Celestial Sphere (`χ = 2`) Pentagon Excess and Fullerene Theorem -/

theorem totalCurvatureDefect_567 (G : TrivalentDefectGraph)
    (h567 : G.faceSupport ⊆ {5, 6, 7}) :
    totalCurvatureDefect G = (G.faceCount 5 : ℤ) - (G.faceCount 7 : ℤ) := by
  have hsub :
      totalCurvatureDefect G =
        ∑ n ∈ ({5, 6, 7} : Finset ℕ), (6 - (n : ℤ)) * (G.faceCount n : ℤ) := by
    unfold totalCurvatureDefect
    apply Finset.sum_subset h567
    intro n _ hn
    rw [G.support_complete n hn]
    simp
  rw [hsub]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

/-- On a trivalent `(5, 6, 7)`-graph of Euler characteristic `χ = 2`,
the pentagon-heptagon excess is forced to be `F_5 - F_7 = 12`. -/
theorem sphere_567_pentagon_excess (G : TrivalentDefectGraph)
    (h567 : G.faceSupport ⊆ {5, 6, 7})
    (hS2 : (G.V : ℤ) - (G.E : ℤ) + (G.F : ℤ) = 2) :
    (G.faceCount 5 : ℤ) - (G.faceCount 7 : ℤ) = 12 := by
  rw [← totalCurvatureDefect_567 G h567, trivalent_discrete_gauss_bonnet G, hS2]
  norm_num

/-- Any `(5, 6)`-fullerene (`F_7 = 0`) on the 2-sphere has exactly `12` pentagons. -/
theorem fullerene_twelve_pentagons (G : TrivalentDefectGraph)
    (h567 : G.faceSupport ⊆ {5, 6, 7})
    (hS2 : (G.V : ℤ) - (G.E : ℤ) + (G.F : ℤ) = 2)
    (h7 : G.faceCount 7 = 0) :
    G.faceCount 5 = 12 := by
  have hex := sphere_567_pentagon_excess G h567 hS2
  rw [h7] at hex
  simp only [Nat.cast_zero, sub_zero] at hex
  exact Int.ofNat.inj hex

/-! ## Stone–Wales `(5, 7)` Dipole Invariance and Klein-Bottle Bridge -/

/-- Stone–Wales `(5, 7)` particle-hole dipole creation `(F_5, F_7) ↦ (F_5 + 1, F_7 + 1)`. -/
def stoneWalesDipoleShift (F5 F7 : ℕ) : ℕ × ℕ :=
  (F5 + 1, F7 + 1)

/-- Net `(5, 7)` curvature defect `(1 : ℤ) * F_5 + (-1 : ℤ) * F_7`. -/
def stoneWalesPairCurvature (F5 F7 : ℕ) : ℤ :=
  (1 : ℤ) * (F5 : ℤ) + (-1 : ℤ) * (F7 : ℤ)

theorem stone_wales_curvature_invariant (F5 F7 : ℕ) :
    stoneWalesPairCurvature (stoneWalesDipoleShift F5 F7).1
      (stoneWalesDipoleShift F5 F7).2 = stoneWalesPairCurvature F5 F7 := by
  unfold stoneWalesPairCurvature stoneWalesDipoleShift
  push_cast
  ring

/-- Stone–Wales dipole shift on `DiscreteGaussBonnetKleinBridge.HexagonalLatticeWithDefects`. -/
def stoneWalesLatticeShift
    (L : DiscreteGaussBonnetKleinBridge.HexagonalLatticeWithDefects) :
    DiscreteGaussBonnetKleinBridge.HexagonalLatticeWithDefects where
  N5 := L.N5 + 1
  N6 := L.N6
  N7 := L.N7 + 1

theorem stone_wales_lattice_curvature_invariant
    (L : DiscreteGaussBonnetKleinBridge.HexagonalLatticeWithDefects) :
    (stoneWalesLatticeShift L).totalDiscreteCurvature = L.totalDiscreteCurvature := by
  unfold DiscreteGaussBonnetKleinBridge.HexagonalLatticeWithDefects.totalDiscreteCurvature
    stoneWalesLatticeShift
  push_cast
  ring

/-- Project a `(5, 6, 7)` trivalent graph onto `HexagonalLatticeWithDefects`. -/
def toHexagonalLattice (G : TrivalentDefectGraph) :
    DiscreteGaussBonnetKleinBridge.HexagonalLatticeWithDefects where
  N5 := G.faceCount 5
  N6 := G.faceCount 6
  N7 := G.faceCount 7

theorem totalCurvatureDefect_eq_hexagonalLattice (G : TrivalentDefectGraph)
    (h567 : G.faceSupport ⊆ {5, 6, 7}) :
    totalCurvatureDefect G = (toHexagonalLattice G).totalDiscreteCurvature := by
  rw [totalCurvatureDefect_567 G h567]
  unfold toHexagonalLattice
    DiscreteGaussBonnetKleinBridge.HexagonalLatticeWithDefects.totalDiscreteCurvature
  ring

/-- Bridge to `DiscreteGaussBonnetKleinBridge`: on a Klein bottle (`χ = 0`),
discrete Gauss–Bonnet forces `(5, 7)` dipole pairing `F_5 = F_7`. -/
theorem klein_bottle_trivalent_5_7_dipole_pairing (G : TrivalentDefectGraph)
    (h567 : G.faceSupport ⊆ {5, 6, 7})
    (hK2 : (G.V : ℤ) - (G.E : ℤ) + (G.F : ℤ) =
      DiscreteGaussBonnetKleinBridge.HexagonalLatticeWithDefects.eulerCharacteristicKleinBottle) :
    G.faceCount 5 = G.faceCount 7 := by
  have hgb :
      (toHexagonalLattice G).totalDiscreteCurvature =
        6 * DiscreteGaussBonnetKleinBridge.HexagonalLatticeWithDefects.eulerCharacteristicKleinBottle := by
    rw [← totalCurvatureDefect_eq_hexagonalLattice G h567,
      trivalent_discrete_gauss_bonnet G, hK2]
  exact DiscreteGaussBonnetKleinBridge.HexagonalLatticeWithDefects.klein_bottle_forces_5_7_dipole_pairing
    (toHexagonalLattice G) hgb

/-- A Stone–Wales shift on a Klein-bottle defect configuration preserves the `N_5 = N_7` pairing. -/
theorem stone_wales_klein_dipole_pairing
    (L : DiscreteGaussBonnetKleinBridge.HexagonalLatticeWithDefects)
    (hgb : L.totalDiscreteCurvature =
      6 * DiscreteGaussBonnetKleinBridge.HexagonalLatticeWithDefects.eulerCharacteristicKleinBottle) :
    L.N5 = L.N7 ∧ (stoneWalesLatticeShift L).N5 = (stoneWalesLatticeShift L).N7 := by
  refine ⟨DiscreteGaussBonnetKleinBridge.HexagonalLatticeWithDefects.klein_bottle_forces_5_7_dipole_pairing
    L hgb, ?_⟩
  apply DiscreteGaussBonnetKleinBridge.HexagonalLatticeWithDefects.klein_bottle_forces_5_7_dipole_pairing
  rw [stone_wales_lattice_curvature_invariant]
  exact hgb

/-! ## Odd-Cycle `ℤ₂` Frustration and Klein-Pin Binary Defect Obstruction -/

/-- Around an odd cycle (`Odd n`, `n ≥ 1`), no bipartite `ZMod 2` coloring
`c (i + 1) = c i + 1` exists. -/
theorem odd_cycle_z2_frustration (n : ℕ) [NeZero n] (hodd : Odd n) :
    ¬ ∃ c : Fin n → ZMod 2, ∀ i : Fin n, c (i + 1) = c i + 1 := by
  rintro ⟨c, hc⟩
  have hsum_shift : (∑ i : Fin n, c (i + 1)) = ∑ i : Fin n, c i :=
    Equiv.sum_comp (Equiv.addRight (1 : Fin n)) c
  have hsum_step : (∑ i : Fin n, c (i + 1)) = (∑ i : Fin n, c i) + (n : ZMod 2) := by
    calc
      (∑ i : Fin n, c (i + 1))
        = ∑ i : Fin n, (c i + (1 : ZMod 2)) := by
          apply Finset.sum_congr rfl
          intro i _
          exact hc i
      _ = (∑ i : Fin n, c i) + ∑ _i : Fin n, (1 : ZMod 2) := Finset.sum_add_distrib
      _ = (∑ i : Fin n, c i) + (n : ZMod 2) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  have hn0 : (n : ZMod 2) = 0 :=
    add_eq_left.mp (hsum_step.symm.trans hsum_shift)
  have hdvd : 2 ∣ n := (ZMod.natCast_eq_zero_iff n 2).mp hn0
  obtain ⟨k, rfl⟩ := hodd
  omega

/-- Equivalent binary-sign formulation in `KleinBerezinianCocycle.F₂` (`sign : F₂ → ℝ`):
no `F₂`-valued cocycle reverses sign on every step of an odd cycle. -/
theorem odd_cycle_sign_frustration (n : ℕ) [NeZero n] (hodd : Odd n) :
    ¬ ∃ c : Fin n → F₂, ∀ i : Fin n, sign (c (i + 1)) = -sign (c i) := by
  rintro ⟨c, hc⟩
  apply odd_cycle_z2_frustration n hodd
  refine ⟨c, fun i => ?_⟩
  have hci := hc i
  have hsign : sign (c i + 1) = -sign (c i) := by
    rw [sign_add, show sign (1 : F₂) = -1 by simp [sign, show (1 : F₂) ≠ 0 by decide]]
    ring
  exact sign_injective (hci.trans hsign.symm)

/-- Both pentagons (`n = 5`) and heptagons (`n = 7`) in a `(5, 7)` dipole induce `ZMod 2` frustration. -/
theorem pentagon_heptagon_z2_frustration :
    (¬ ∃ c : Fin 5 → ZMod 2, ∀ i : Fin 5, c (i + 1) = c i + 1) ∧
    (¬ ∃ c : Fin 7 → ZMod 2, ∀ i : Fin 7, c (i + 1) = c i + 1) :=
  ⟨odd_cycle_z2_frustration 5 (by decide), odd_cycle_z2_frustration 7 (by decide)⟩

/-- Connection to `KleinPinPolarizedWeilDescent`: when a `PolarizedPinFamily` has odd index parity
(`indexParity = 1 : F₂`) and nontrivial Klein-Pin multiplier defect (`defect = 1 : F₂`),
the binary Berezinian descent obstruction `indexParity * defect ≠ 0` persists. -/
theorem klein_pin_binary_defect_obstruction
    {X α β : Type*} [MulAction KleinGroup X]
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (F : PolarizedPinFamily X α β)
    (hpar : indexParity (α := α) (β := β) = 1)
    (hdef : defect F.E.multiplier = 1) :
    indexParity (α := α) (β := β) * defect F.E.multiplier ≠ 0 := by
  rw [hpar, hdef, mul_one]
  exact one_ne_zero

/-! ## Concrete Chiral Defect Witness (`ChiralHodgeDrazinBerezinianJetExample.triple`) -/

/-- Exact chiral zero-mode index `(Γ * Q).trace = Γ.trace = 1` on `triple`. -/
theorem triple_chiral_index_eq_one :
    (triple.Γ * triple.Q).trace = 1 ∧ triple.Γ.trace = 1 := by
  have hQ : (triple.Γ * triple.Q).trace = 1 := by
    rw [triple_Q]
    change (ChiralHodgeDrazinBerezinianJetExample.Γ *
      ChiralHodgeDrazinBerezinianJetExample.Q).trace = 1
    norm_num [ChiralHodgeDrazinBerezinianJetExample.Γ,
      ChiralHodgeDrazinBerezinianJetExample.Q,
      Matrix.trace, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.vecMul_diagonal, Fin.sum_univ_succ]
  refine ⟨hQ, ?_⟩
  rw [triple.index_localization, hQ]

/-- **Chiral Defect Witness**: on `ChiralHodgeDrazinBerezinianJetExample.triple`,
Peirce curvature `Ω_Q(A, B)` is nonzero, the order-2 chiral feature `Γ Ω_Q(A, B) N^2 Q` is nonzero,
and the localized chiral zero-mode index `(Γ Q).trace = 1 ≠ 0`. -/
theorem defect_nonzero_peirce_and_chiral_index :
    triple.peirceCurvature ChiralHodgeDrazinBerezinianJetExample.A
        ChiralHodgeDrazinBerezinianJetExample.B ≠ 0 ∧
      chiralFeature triple ChiralHodgeDrazinBerezinianJetExample.A
        ChiralHodgeDrazinBerezinianJetExample.B 2 ≠ 0 ∧
      (triple.Γ * triple.Q).trace = 1 ∧
      (triple.Γ * triple.Q).trace ≠ 0 := by
  have hpeirce :
      triple.peirceCurvature ChiralHodgeDrazinBerezinianJetExample.A
        ChiralHodgeDrazinBerezinianJetExample.B ≠ 0 := by
    intro h0
    rw [curvature_W] at h0
    have h20 := congrFun (congrFun h0 2) 0
    norm_num [ChiralHodgeDrazinBerezinianJetExample.W] at h20
  have hfeat :
      chiralFeature triple ChiralHodgeDrazinBerezinianJetExample.A
        ChiralHodgeDrazinBerezinianJetExample.B 2 ≠ 0 := by
    intro h0
    have hm := graded_second_nonzero
    rw [← feature_trace, h0, Matrix.trace_zero] at hm
    norm_num at hm
  obtain ⟨hidx, _⟩ := triple_chiral_index_eq_one
  refine ⟨hpeirce, hfeat, hidx, ?_⟩
  rw [hidx]
  norm_num

/-- Bridge combining the simplicial 3-tensor witness (`DrazinCyclicModule`) and
BKM Gram positivity (`KleinPinPolarizedWeilDescent`) for the chiral defect `triple`. -/
theorem defect_chiral_three_tensor_and_bkm_detected (p : Fin 5 → ℝ) (hp : ∀ i, 0 < p i) :
    simplicialThreeTensor triple 2
        ![ChiralHodgeDrazinBerezinianJetExample.A,
          ChiralHodgeDrazinBerezinianJetExample.B, 1] ≠ 0 ∧
      0 < kuboPair p
        (chiralFeature triple ChiralHodgeDrazinBerezinianJetExample.A
          ChiralHodgeDrazinBerezinianJetExample.B 2)
        (chiralFeature triple ChiralHodgeDrazinBerezinianJetExample.A
          ChiralHodgeDrazinBerezinianJetExample.B 2) :=
  ⟨simplicialThreeTensor_witness5_nonzero, jordan_second_gram_positive p hp⟩

end InfoGeometry.Physics.DiscreteGaussBonnetChiralDefects
