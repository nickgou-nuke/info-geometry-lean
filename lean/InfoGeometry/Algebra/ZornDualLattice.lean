/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Algebra.IntegralZornAndSO4
import InfoGeometry.Algebra.MaximalSplitOrder
import InfoGeometry.Algebra.ZornDerivationBridge
import Mathlib.Data.Rat.Lemmas
import Mathlib.GroupTheory.Finiteness
import Mathlib.LinearAlgebra.SesquilinearForm.Basic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith

namespace InfoGeometry.Algebra.ZornVectorMatrix

open scoped BigOperators

def polar (X Y : ZornVectorMatrix ℚ) : ℚ :=
  X.a * Y.b + Y.a * X.b -
    (X.v 0 * Y.w 0 + X.v 1 * Y.w 1 + X.v 2 * Y.w 2 +
      Y.v 0 * X.w 0 + Y.v 1 * X.w 1 + Y.v 2 * X.w 2)

lemma polar_self (X : ZornVectorMatrix ℚ) :
    polar X X = 2 * norm X := by
  simp only [polar, norm]
  rw [ZornVec3.dot_eq_sum_coords]
  ring

lemma polar_symm (X Y : ZornVectorMatrix ℚ) :
    polar X Y = polar Y X := by
  simp only [polar]
  ring

lemma polar_add_left (X Y Z : ZornVectorMatrix ℚ) :
    polar (X + Y) Z = polar X Z + polar Y Z := by
  change polar (ZornVectorMatrix.add X Y) Z = polar X Z + polar Y Z
  simp only [polar, ZornVectorMatrix.add]
  ring

lemma polar_neg_left (X Y : ZornVectorMatrix ℚ) :
    polar (-X) Y = -polar X Y := by
  change polar (ZornVectorMatrix.neg X) Y = -polar X Y
  simp only [polar, ZornVectorMatrix.neg]
  ring

lemma polar_add_right (X Y Z : ZornVectorMatrix ℚ) :
    polar X (Y + Z) = polar X Y + polar X Z := by
  change polar X (ZornVectorMatrix.add Y Z) = polar X Y + polar X Z
  simp only [polar, ZornVectorMatrix.add]
  ring

lemma polar_smul_left (r : ℚ) (X Y : ZornVectorMatrix ℚ) :
    polar (r • X) Y = r * polar X Y := by
  change polar (ZornVectorMatrix.smul r X) Y = r * polar X Y
  simp only [polar, ZornVectorMatrix.smul]
  ring

lemma polar_smul_right (r : ℚ) (X Y : ZornVectorMatrix ℚ) :
    polar X (r • Y) = r * polar X Y := by
  change polar X (ZornVectorMatrix.smul r Y) = r * polar X Y
  simp only [polar, ZornVectorMatrix.smul]
  ring

def polarBilinear :
    ZornVectorMatrix ℚ →ₗ[ℚ] ZornVectorMatrix ℚ →ₗ[ℚ] ℚ :=
  { toFun := fun X =>
      { toFun := fun Y => polar X Y
        map_add' := fun Y Z => polar_add_right X Y Z
        map_smul' := fun r Y => by
          simpa [smul_eq_mul] using polar_smul_right r X Y }
    map_add' := fun X Y => by
      apply LinearMap.ext
      intro Z
      exact polar_add_left X Y Z
    map_smul' := fun r X => by
      apply LinearMap.ext
      intro Y
      simpa [smul_eq_mul] using polar_smul_left r X Y }

lemma polarBilinear_symm (X Y : ZornVectorMatrix ℚ) :
    polarBilinear X Y = polarBilinear Y X := by
  exact polar_symm X Y

theorem polarBilinear_isSymm : LinearMap.IsSymm polarBilinear :=
  ⟨polarBilinear_symm⟩

def dualLattice (L : AddSubgroup (ZornVectorMatrix ℚ)) :
    AddSubgroup (ZornVectorMatrix ℚ) where
  carrier := {X | ∀ Y ∈ L, ∃ n : ℤ, polar X Y = (n : ℚ)}
  zero_mem' := by
    intro Y hY
    refine ⟨0, ?_⟩
    change polar (ZornVectorMatrix.zero : ZornVectorMatrix ℚ) Y = (0 : ℚ)
    simp [polar, ZornVectorMatrix.zero]
  add_mem' := by
    intro X X' hX hX' Y hY
    rcases hX Y hY with ⟨m, hm⟩
    rcases hX' Y hY with ⟨n, hn⟩
    refine ⟨m + n, ?_⟩
    rw [polar_add_left, hm, hn]
    norm_num
  neg_mem' := by
    intro X hX Y hY
    rcases hX Y hY with ⟨n, hn⟩
    refine ⟨-n, ?_⟩
    rw [polar_neg_left, hn]
    norm_num

def IsIntegralLattice (L : AddSubgroup (ZornVectorMatrix ℚ)) : Prop :=
  L ≤ dualLattice L

def integralLattice : AddSubgroup (ZornVectorMatrix ℚ) where
  carrier := {X | isMaximalSplitOrder X}
  zero_mem' := zero_isMaximalSplitOrder
  add_mem' := add_isMaximalSplitOrder
  neg_mem' := by
    intro X hX
    rcases hX with ⟨hhalf, ⟨t, ht⟩, ⟨n, hn⟩, hbilin⟩
    rcases hhalf with ⟨a, b, v, w, ha, hb, hv, hw⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine ⟨-a, -b, (fun i => -v i), (fun i => -w i), ?_, ?_, ?_, ?_⟩
      · change -X.a = (-a : ℚ) / 2
        rw [ha]
        ring
      · change -X.b = (-b : ℚ) / 2
        rw [hb]
        ring
      · intro i
        change -X.v i = (-(v i) : ℚ) / 2
        rw [hv i]
        ring
      · intro i
        change -X.w i = (-(w i) : ℚ) / 2
        rw [hw i]
        ring
    · refine ⟨-t, ?_⟩
      change -X.a + -X.b = (-t : ℚ)
      rw [← neg_add]
      rw [ht]
    · refine ⟨n, ?_⟩
      change (-X.a) * (-X.b) -
        ((-X.v 0) * (-X.w 0) + (-X.v 1) * (-X.w 1) + (-X.v 2) * (-X.w 2)) = (n : ℚ)
      calc
        (-X.a) * (-X.b) -
            ((-X.v 0) * (-X.w 0) + (-X.v 1) * (-X.w 1) + (-X.v 2) * (-X.w 2)) =
            X.a * X.b - (X.v 0 * X.w 0 + X.v 1 * X.w 1 + X.v 2 * X.w 2) := by ring
        _ = (n : ℚ) := hn
    · intro Y hYhalf hYtrace hYnorm
      rcases hbilin Y hYhalf hYtrace hYnorm with ⟨m, hm⟩
      refine ⟨-m, ?_⟩
      have hm' : polar X Y = (m : ℚ) := by
        simpa [polar, mul_comm] using hm
      calc
        (-X).a * Y.b + (-X).b * Y.a -
            ((-X).v 0 * Y.w 0 + (-X).v 1 * Y.w 1 + (-X).v 2 * Y.w 2 +
              Y.v 0 * (-X).w 0 + Y.v 1 * (-X).w 1 + Y.v 2 * (-X).w 2) =
            -polar X Y := by
              simp [polar, ZornVectorMatrix.neg]
              ring
        _ = ((-m : ℤ) : ℚ) := by
          rw [hm']
          norm_num

lemma integralLattice_is_integral : IsIntegralLattice integralLattice := by
  intro X hX Y hY
  rcases hX with ⟨_, _, _, hXbilin⟩
  rcases hXbilin Y hY.1 hY.2.1 hY.2.2.1 with ⟨m, hm⟩
  refine ⟨m, ?_⟩
  simpa [polar, mul_comm] using hm

/-! ## Standard integral coordinates in the rational Zorn algebra -/

/-- The image of all eight integer coordinates under the native additive map.
This is distinct from the legacy half-coordinate test above. -/
def standardLattice : AddSubgroup (ZornVectorMatrix ℚ) :=
  (ZornIntegerMatrix.cast ℚ).range

theorem standardLattice_mul {X Y : ZornVectorMatrix ℚ}
    (hX : X ∈ standardLattice) (hY : Y ∈ standardLattice) :
    mul X Y ∈ standardLattice := by
  obtain ⟨x, rfl⟩ := hX
  obtain ⟨y, rfl⟩ := hY
  exact ⟨mul x y, ZornIntegerMatrix.cast_mul ℚ x y⟩

theorem standardLattice_norm {X : ZornVectorMatrix ℚ} (hX : X ∈ standardLattice) :
    ∃ n : ℤ, norm X = (n : ℚ) := by
  obtain ⟨x, rfl⟩ := hX
  exact ⟨norm x, ZornIntegerMatrix.cast_norm ℚ x⟩

theorem standardLattice_even {X : ZornVectorMatrix ℚ} (hX : X ∈ standardLattice) :
    ∃ n : ℤ, polar X X = 2 * (n : ℚ) := by
  obtain ⟨n, hn⟩ := standardLattice_norm hX
  exact ⟨n, by rw [polar_self, hn]⟩

/-- Every integral-norm additive subgroup has integral polarization. -/
theorem isIntegralLattice_of_norm (L : AddSubgroup (ZornVectorMatrix ℚ))
    (h : ∀ X ∈ L, ∃ n : ℤ, norm X = (n : ℚ)) : IsIntegralLattice L := by
  intro X hX Y hY
  obtain ⟨m, hm⟩ := h X hX
  obtain ⟨n, hn⟩ := h Y hY
  obtain ⟨k, hk⟩ := h (X + Y) (L.add_mem hX hY)
  refine ⟨k - m - n, ?_⟩
  push_cast
  rw [← hk, ← hm, ← hn, zvm_add_def, norm_add]
  simp only [polar, ZornVec3.dot_eq_sum_coords]
  ring

/-- The eight coordinate tests recover the two diagonal entries and the
negatives of the six off-diagonal entries. No division by two is needed. -/
theorem dual_standardLattice : dualLattice standardLattice = standardLattice := by
  apply le_antisymm
  · intro X hX
    have test (Y : ZornIntegerMatrix) : ∃ n : ℤ,
        polar X (ZornIntegerMatrix.cast ℚ Y) = (n : ℚ) :=
      hX _ ⟨Y, rfl⟩
    obtain ⟨a, ha⟩ := test E22
    obtain ⟨b, hb⟩ := test E11
    have hv (i : Fin 3) : ∃ n : ℤ, X.v i = (n : ℚ) := by
      obtain ⟨n, hn⟩ := test (V i)
      refine ⟨-n, ?_⟩
      rw [Int.cast_neg, ← hn]
      fin_cases i <;> simp [polar, ZornIntegerMatrix.cast, V, ZornVec3.basis]
    have hw (i : Fin 3) : ∃ n : ℤ, X.w i = (n : ℚ) := by
      obtain ⟨n, hn⟩ := test (U i)
      refine ⟨-n, ?_⟩
      rw [Int.cast_neg, ← hn]
      fin_cases i <;> simp [polar, ZornIntegerMatrix.cast, U, ZornVec3.basis]
    choose v hv using hv
    choose w hw using hw
    refine ⟨⟨a, v, w, b⟩, ?_⟩
    ext i
    · simpa [polar, ZornIntegerMatrix.cast, E22] using ha.symm
    · exact (hv i).symm
    · exact (hw i).symm
    · simpa [polar, ZornIntegerMatrix.cast, E11] using hb.symm
  · exact isIntegralLattice_of_norm standardLattice fun _ h => standardLattice_norm h

/-- There is no strictly larger additive subgroup on which the Zorn norm
is integral. This does not postulate norm integrality of arbitrary orders. -/
theorem standardLattice_maximal_of_norm (L : AddSubgroup (ZornVectorMatrix ℚ))
    (hL : standardLattice ≤ L) (h : ∀ X ∈ L, ∃ n : ℤ, norm X = (n : ℚ)) :
    L = standardLattice := by
  refine le_antisymm ?_ hL
  intro X hX
  rw [← dual_standardLattice]
  exact fun Y hY => isIntegralLattice_of_norm L h hX Y (hL hY)

/-- Finite generation comes from the eight integer coordinates, before casting. -/
theorem standardLattice_fg : standardLattice.FG := by
  have : AddGroup.FG ZornIntegerMatrix :=
    AddGroup.fg_of_surjective (f := ZornIntegerMatrix.coordAddEquiv.symm.toAddMonoidHom)
      ZornIntegerMatrix.coordAddEquiv.symm.surjective
  exact (AddGroup.fg_iff_addSubgroup_fg _).mp
    (AddGroup.fg_of_surjective (ZornIntegerMatrix.cast ℚ).rangeRestrict_surjective)

/-- It suffices to clear the denominators of the upper left coordinates of
a finite additive generating set. -/
private theorem bounded_a_den {L : AddSubgroup (ZornVectorMatrix ℚ)} (hfg : L.FG) :
    ∃ N : ℕ, 0 < N ∧ ∀ X ∈ L, X.a.den ∣ N := by
  classical
  obtain ⟨S, rfl, hfin⟩ := (AddSubgroup.fg_iff L).mp hfg
  let s : Finset (ZornVectorMatrix ℚ) := hfin.toFinset
  let N := ∏ X ∈ s, X.a.den
  refine ⟨N, Finset.prod_pos (fun X _ => Nat.pos_of_ne_zero X.a.den_nz), ?_⟩
  intro X hX
  rw [← hfin.coe_toFinset] at hX
  refine AddSubgroup.closure_induction (p := fun Y _ => Y.a.den ∣ N) ?_ ?_ ?_ ?_ hX
  · intro Y hY
    exact Finset.dvd_prod_of_mem (fun W : ZornVectorMatrix ℚ => W.a.den) hY
  · change (0 : ℚ).den ∣ N
    simp
  · intro A B _ _ ha hb
    change (A.a + B.a).den ∣ N
    exact (Rat.add_den_dvd_lcm _ _).trans (Nat.lcm_dvd ha hb)
  · intro Y _ h
    change (-Y.a).den ∣ N
    simpa using h

/-- No finitely generated multiplicatively closed additive subgroup can
strictly enlarge the standard lattice. The bracketing in the power argument
is explicit: the ambient product need not be associative. -/
theorem standardLattice_maximal (L : AddSubgroup (ZornVectorMatrix ℚ))
    (hL : standardLattice ≤ L) (hfg : L.FG)
    (hmul : ∀ X ∈ L, ∀ Y ∈ L, mul X Y ∈ L) : L = standardLattice := by
  obtain ⟨N, hN, hbound⟩ := bounded_a_den hfg
  have hE : E11 ∈ L := hL ⟨E11, by ext i <;> simp [ZornIntegerMatrix.cast, E11]⟩
  have hU (i : Fin 3) : U i ∈ L := hL ⟨U i, by
    ext j <;> simp [ZornIntegerMatrix.cast, U, ZornVec3.basis]⟩
  have hV (i : Fin 3) : V i ∈ L := hL ⟨V i, by
    ext j <;> simp [ZornIntegerMatrix.cast, V, ZornVec3.basis]⟩
  have ha (Y : ZornVectorMatrix ℚ) (hY : Y ∈ L) : Y.a.den = 1 := by
    have powmem (n : ℕ) : ∃ W ∈ L, W.a = Y.a ^ n := by
      induction n with
      | zero => exact ⟨E11, hE, by simp [E11]⟩
      | succ n ih =>
        obtain ⟨W, hW, hw⟩ := ih
        refine ⟨mul W (mul E11 Y), hmul W hW _ (hmul E11 hE Y hY), ?_⟩
        simp [mul, E11, ZornVec3.dot_eq_sum_coords, ZornVec3.cross, hw, pow_succ]
    obtain ⟨W, hW, hw⟩ := powmem N
    have hden := Nat.le_of_dvd hN (hbound W hW)
    rw [hw, Rat.den_pow] at hden
    have hpos := Y.a.den_nz
    by_contra bad
    have htwo : 2 ≤ Y.a.den := by omega
    exact (Nat.lt_two_pow_self (n := N)).not_ge ((Nat.pow_le_pow_left htwo N).trans hden)
  refine le_antisymm ?_ hL
  intro X hX
  have hv (i : Fin 3) : (X.v i).den = 1 := by
    simpa [mul, V] using ha (mul X (V i)) (hmul _ hX _ (hV i))
  have hw (i : Fin 3) : (X.w i).den = 1 := by
    simpa [mul, U] using ha (mul (U i) X) (hmul _ (hU i) _ hX)
  have hb : X.b.den = 1 := by
    simpa [mul, U, V, ZornVec3.dot_eq_sum_coords, ZornVec3.cross, ZornVec3.basis] using
      ha (mul (U 0) (mul X (V 0))) (hmul _ (hU 0) _ (hmul _ hX _ (hV 0)))
  refine ⟨⟨X.a.num, fun i => (X.v i).num, fun i => (X.w i).num, X.b.num⟩, ?_⟩
  ext i
  · exact Rat.coe_int_num_of_den_eq_one (ha X hX)
  · exact Rat.coe_int_num_of_den_eq_one (hv i)
  · exact Rat.coe_int_num_of_den_eq_one (hw i)
  · exact Rat.coe_int_num_of_den_eq_one hb

/-- The historical test includes half of a lower basis vector. Its pairing
with the opposing upper unit is −1/2, excluding that integer point. -/
theorem upper_zero_standard_not_legacy :
    U 0 ∈ standardLattice ∧ U 0 ∉ integralLattice := by
  constructor
  · refine ⟨U 0, ?_⟩
    ext i <;> simp [ZornIntegerMatrix.cast, U, ZornVec3.basis]
  · intro h
    let Y : ZornVectorMatrix ℚ := ⟨0, 0, ![1 / 2, 0, 0], 0⟩
    have htest := h.2.2.2 Y
    obtain ⟨m, hm⟩ := htest
      ⟨0, 0, 0, ![1, 0, 0], by norm_num [Y], by norm_num [Y],
        by intro i; norm_num [Y], by intro i; fin_cases i <;> norm_num [Y]⟩
      ⟨0, by norm_num [Y]⟩ ⟨0, by norm_num [Y]⟩
    norm_num [Y, U, ZornVec3.basis] at hm
    have he : (2 : ℚ) * (m : ℚ) = -1 := by linarith
    have : 2 * m = -1 := by exact_mod_cast he
    omega

/-- One integral representative transports the rational coordinate swap and
the real unit-pair action simultaneously. Uniqueness uses the rational cast. -/
theorem standardLattice_cartan_lift (X : ZornIntegerMatrix) :
    ∃! Y : ZornIntegerMatrix,
      ZornIntegerMatrix.cast ℚ Y =
        (let A := ZornIntegerMatrix.cast ℚ X
        (⟨A.b, -A.w, -A.v, A.a⟩ : ZornVectorMatrix ℚ)) ∧
      ZornIntegerMatrix.cast ℝ Y =
        IntegralZornAndSO4.unitPairAction 1 (-1) (ZornIntegerMatrix.cast ℝ X) := by
  let Y : ZornIntegerMatrix := ⟨X.b, -X.w, -X.v, X.a⟩
  have hrat : ZornIntegerMatrix.cast ℚ Y =
      let A := ZornIntegerMatrix.cast ℚ X
      (⟨A.b, -A.w, -A.v, A.a⟩ : ZornVectorMatrix ℚ) := by
    ext i <;> simp [Y, ZornIntegerMatrix.cast]
  refine ⟨Y, ⟨hrat, (IntegralZornAndSO4.cartan_preserves_integer_points X).symm⟩, ?_⟩
  intro W hW
  exact ZornIntegerMatrix.cast_injective ℚ (hW.1.trans hrat.symm)

end InfoGeometry.Algebra.ZornVectorMatrix
