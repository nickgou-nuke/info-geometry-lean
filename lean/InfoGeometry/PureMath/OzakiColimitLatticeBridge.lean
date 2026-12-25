/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.PureMath.DyadicColimitProfiniteLimit
import InfoGeometry.PureMath.CantorBitwordLattice
import InfoGeometry.PureMath.NarainBitwordLattice
import InfoGeometry.PureMath.GolayLeechNarain
import InfoGeometry.PureMath.OzakiNarainLeechCRT
import InfoGeometry.PureMath.OrthogonalGrassmannianNarainCRT
import InfoGeometry.PureMath.ProfiniteDyadicNarainCantorBridge
import Mathlib.Tactic

/-!
# Ozaki Colimit–Lattice Bridge

Pure-mathematics formalization connecting finite-stage integer lattices $\Lambda \subset \mathbb{Z}^D$
(Morton bitword packing, split orthogonal $\Gamma^{d,d}$, extended Golay / Leech $\Lambda_{24}$,
and signature-$(25, 1)$ $\mathbb{Z}^{26}$) to both the dyadic inductive colimit tower
$M_k := 2^{-kB}\mathbb{Z} \subset \mathbb{Q}$ and the profinite inverse limit
$\widehat{\mathbb{Z}} = \varprojlim_m \mathbb{Z}/m\mathbb{Z}$.

Main components:
1. **Dyadic Stage Vectors & Colimit Invariance:**
   * `DyadicStage D k`, transition inclusions `dyadicInclusion B h`, rational evaluation
     `dyadicValue B k`, forward-colimit invariance `dyadic_value_inclusion_invariant`,
     scaled Witt quadratic form `dyadicWittQuad B k`, `dyadic_witt_quad_inclusion_invariant`,
     and alternating `B`-shear invariance `dyadic_witt_quad_b_shear`.
2. **Bitword, Split Orthogonal, Golay/Leech, & Signature-(25, 1) Bridges:**
   * Morton lane unpacking `mortonToDyadicStage`, compatibility with `dilated_hop_forward`
     (`morton_dilated_hop_dyadic_compat`), and SWAR torus addition (`morton_swar_torus_add_dyadic_compat`).
   * Split orthogonal action `splitOrthogonalDyadicAction` lifting `SplitOrthogonalZ d` through
     `DyadicRing B` (`embedZToDyadic d B`) and preserving the hyperbolic pairing
     (`dyadic_split_orthogonal_preserves_pairing`).
   * `dyadicLeechQuad` and `dyadicLorentzMetric26` inclusion invariance, including nullity of
     Conway's vector (`conway_null_lorentz_inclusion_invariant`) and Construction A norm
     divisibility (`dyadic_golay_construction_a_norm`).
3. **CRT Projections & Index-2 Nilpotents in the Profinite Inverse Limit:**
   * Vector and matrix CRT projections `crtProjection` and `crtMatrixProjection` with
     divisibility compatibility `crt_projection_compat`.
   * Inverse-limit descent of square-zero matrices (`drazin_nilpotent_in_inverse_limit`),
     instantiated on the Narain shear radical `narainShearMatrix` and Conway's rank-1
     null-shear matrix `conwayNullMatrix`.
4. **Explicit Non-Commutativity Witnesses** for matrix multiplication carriers.

Naming mapping to `ORIGINAL_REQUEST.md` (R2):
* `dyadic_value_inclusion_invariant` ↔ R2 `dyadicValue_inclusion_invariant` (`snake_case` theorem convention)
* `dyadic_witt_quad_inclusion_invariant` ↔ R2 `dyadicWittQuad_inclusion_invariant` (`snake_case` theorem convention)
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.PureMath.OzakiColimitLatticeBridge

open scoped BigOperators
open Matrix
open InfoGeometry.Algebraic.GeneralizedNarainLattice
open InfoGeometry.PureMath.InvolutiveDescentUnimodularLattice
open InfoGeometry.PureMath.DyadicColimitProfiniteLimit
open InfoGeometry.PureMath.CantorBitwordLattice
open InfoGeometry.PureMath.NarainBitwordLattice
open InfoGeometry.PureMath.GolayLeechNarain
open InfoGeometry.PureMath.OzakiNarainLeechCRT
open InfoGeometry.PureMath.OrthogonalGrassmannianNarainCRT
open InfoGeometry.PureMath.ProfiniteDyadicNarainCantorBridge

/-! ## 1. Dyadic Stage Vectors & Colimit Invariance -/

section DyadicStageVectors

/-- Finite-stage integral lattice carrier at dyadic colimit stage `k` in dimension `D`. -/
abbrev DyadicStage (D _k : ℕ) : Type := Fin D → ℤ

/-- Canonical zero vector in `DyadicStage D k`. -/
def zeroDyadicStage (D k : ℕ) : DyadicStage D k := 0

/-- Forward transition inclusion `DyadicStage D k₁ →+ DyadicStage D k₂` scaling by `2 ^ ((k₂ - k₁) * B)`. -/
def dyadicInclusion (B : ℕ) {D k₁ k₂ : ℕ} (_h : k₁ ≤ k₂) :
    DyadicStage D k₁ →+ DyadicStage D k₂ where
  toFun v i := ((2 ^ B : ℕ) : ℤ) ^ (k₂ - k₁) * v i
  map_zero' := by
    ext i
    simp
  map_add' u v := by
    ext i
    simp [mul_add]

@[simp]
theorem dyadic_inclusion_apply (B : ℕ) {D k₁ k₂ : ℕ} (h : k₁ ≤ k₂)
    (v : DyadicStage D k₁) (i : Fin D) :
    dyadicInclusion B h v i = ((2 ^ B : ℕ) : ℤ) ^ (k₂ - k₁) * v i := rfl

theorem dyadic_inclusion_injective (B : ℕ) {D k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    Function.Injective (dyadicInclusion B (D := D) h) := by
  intro u v huv
  ext i
  have hi := congrFun huv i
  simp only [dyadic_inclusion_apply] at hi
  have hpow : ((2 ^ B : ℕ) : ℤ) ^ (k₂ - k₁) ≠ 0 := by positivity
  exact mul_left_cancel₀ hpow hi

theorem dyadic_inclusion_refl (B D k : ℕ) (v : DyadicStage D k) :
    dyadicInclusion B (le_refl k) v = v := by
  ext i
  simp

theorem dyadic_inclusion_comp (B : ℕ) {D k₁ k₂ k₃ : ℕ} (h₁₂ : k₁ ≤ k₂) (h₂₃ : k₂ ≤ k₃)
    (v : DyadicStage D k₁) :
    dyadicInclusion B h₂₃ (dyadicInclusion B h₁₂ v) =
      dyadicInclusion B (le_trans h₁₂ h₂₃) v := by
  ext i
  simp only [dyadic_inclusion_apply]
  have hexp : k₃ - k₁ = (k₃ - k₂) + (k₂ - k₁) := by omega
  rw [hexp, pow_add, mul_assoc]

/-- Rational value `(v_i / 2^(k * B))` associated to a stage-`k` lattice vector. -/
def dyadicValue (B : ℕ) {D : ℕ} (k : ℕ) (v : DyadicStage D k) : Fin D → ℚ :=
  fun i => (v i : ℚ) / (2 : ℚ) ^ (k * B)

theorem dyadic_value_mem_stage (B : ℕ) {D : ℕ} (k : ℕ) (v : DyadicStage D k) (i : Fin D) :
    dyadicValue B k v i ∈ dyadicStage B k :=
  ⟨v i, rfl⟩

/-- Forward-colimit invariance of `dyadicValue` under `dyadicInclusion`. -/
theorem dyadic_value_inclusion_invariant (B : ℕ) {D k₁ k₂ : ℕ} (h : k₁ ≤ k₂)
    (v : DyadicStage D k₁) :
    dyadicValue B k₂ (dyadicInclusion B h v) = dyadicValue B k₁ v := by
  ext i
  unfold dyadicValue
  rw [dyadic_inclusion_apply]
  have hexp : k₂ * B = k₁ * B + (k₂ - k₁) * B := by
    rw [← Nat.add_mul, Nat.add_sub_cancel' h]
  have hmul : ((((2 ^ B : ℕ) : ℤ) ^ (k₂ - k₁) : ℤ) : ℚ) = (2 : ℚ) ^ ((k₂ - k₁) * B) := by
    push_cast
    rw [← pow_mul]
    congr 1
    ring
  have hpow : (2 : ℚ) ^ ((k₂ - k₁) * B) ≠ 0 := by positivity
  rw [Int.cast_mul, hmul, hexp, pow_add]
  field_simp [hpow]

/-- Stage-`k` Witt quadratic form `wittQuad (dyadicValue B k n) (dyadicValue B k w)` over `ℚ`. -/
def dyadicWittQuad (B : ℕ) {d : ℕ} (k : ℕ) (n w : DyadicStage d k) : ℚ :=
  wittQuad (dyadicValue B k n) (dyadicValue B k w)

theorem dyadic_witt_quad_eq_scaled (B : ℕ) {d : ℕ} (k : ℕ) (n w : DyadicStage d k) :
    dyadicWittQuad B k n w = ((wittQuad n w : ℤ) : ℚ) / (2 : ℚ) ^ (2 * (k * B)) := by
  unfold dyadicWittQuad wittQuad dyadicValue
  have hsum : (∑ r : Fin d, ((n r : ℚ) / (2 : ℚ) ^ (k * B)) * ((w r : ℚ) / (2 : ℚ) ^ (k * B))) =
      (∑ r : Fin d, ((n r * w r : ℤ) : ℚ)) / ((2 : ℚ) ^ (k * B) * (2 : ℚ) ^ (k * B)) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun r _ => ?_
    push_cast
    ring
  rw [hsum, ← pow_add, ← two_mul]
  push_cast
  rfl

/-- Forward-colimit invariance of `dyadicWittQuad` under `dyadicInclusion`. -/
theorem dyadic_witt_quad_inclusion_invariant (B : ℕ) {d k₁ k₂ : ℕ} (h : k₁ ≤ k₂)
    (n w : DyadicStage d k₁) :
    dyadicWittQuad B k₂ (dyadicInclusion B h n) (dyadicInclusion B h w) =
      dyadicWittQuad B k₁ n w := by
  unfold dyadicWittQuad
  rw [dyadic_value_inclusion_invariant B h n, dyadic_value_inclusion_invariant B h w]

/-- Skew-symmetric integer `B`-shear invariance for `dyadicWittQuad` at every stage `k`. -/
theorem dyadic_witt_quad_b_shear (B : ℕ) {d : ℕ} (k : ℕ) (S : Matrix (Fin d) (Fin d) ℤ)
    (hS : ∀ i j, S j i = -S i j) (n w : DyadicStage d k) :
    dyadicWittQuad B k (n + S.mulVec w) w = dyadicWittQuad B k n w := by
  rw [dyadic_witt_quad_eq_scaled, dyadic_witt_quad_eq_scaled, witt_quad_b_shear_int S hS n w]

end DyadicStageVectors

/-! ## 2. Bridges to Morton Bitword, Split Orthogonal $\Gamma^{d,d}$, and Golay/Leech $\Lambda_{24}$ -/

section LatticeConnections

/-- Unpack `b` dilated bits of lane `r` from a stride-`d` Morton-interleaved word `w`. -/
def mortonUnpackLane (d : ℕ) : ℕ → ℕ → Fin d → ℕ
  | 0, _, _ => 0
  | b + 1, w, r => ((w / 2 ^ r.val) % 2) + 2 * mortonUnpackLane d b (w / 2 ^ d) r

/-- Unpack all `d` lanes of depth `b` from a Morton-interleaved word `w` into `DyadicStage d 0`. -/
def mortonToDyadicStage (d b : ℕ) (w : ℕ) : DyadicStage d 0 :=
  fun r => (mortonUnpackLane d b w r : ℤ)

private lemma morton_unpack_dilate_lane (d : ℕ) (hd : 1 ≤ d) :
    ∀ b x (r : Fin d), mortonUnpackLane d b (dilateLane d b r.val x) r = x % 2 ^ b
  | 0, _, _ => by simp [mortonUnpackLane, Nat.mod_one]
  | b + 1, x, r => by
      have h2r : 0 < 2 ^ r.val := Nat.pow_pos (by omega : 0 < 2)
      have hr_lt : r.val < d := r.isLt
      have h2dr : 2 ≤ 2 ^ (d - r.val) := by
        calc 2 = 2 ^ 1 := by simp
          _ ≤ 2 ^ (d - r.val) := Nat.pow_le_pow_right (by omega) (by omega)
      have hpow_d : 2 ^ d = 2 ^ r.val * 2 ^ (d - r.val) := by
        rw [← Nat.pow_add]
        congr 1
        omega
      have hdiv_r : dilateLane d (b + 1) r.val x / 2 ^ r.val = dilate d (b + 1) x := by
        unfold dilateLane
        rw [Nat.mul_div_right _ h2r]
      have hmod2 : dilate d (b + 1) x % 2 = x % 2 := by
        dsimp [dilate]
        have h2d_even : 2 ∣ 2 ^ d := dvd_pow_self 2 (by omega)
        rcases h2d_even with ⟨t, ht⟩
        rw [ht, mul_assoc, Nat.add_mul_mod_self_left, Nat.mod_mod]
      have hdiv_d : dilateLane d (b + 1) r.val x / 2 ^ d = dilateLane d b r.val (x / 2) := by
        unfold dilateLane
        dsimp [dilate]
        rw [hpow_d, ← Nat.div_div_eq_div_mul, Nat.mul_div_right _ h2r]
        have hsplit : x % 2 + 2 ^ r.val * 2 ^ (d - r.val) * dilate d b (x / 2) =
            x % 2 + 2 ^ (d - r.val) * (2 ^ r.val * dilate d b (x / 2)) := by ring
        rw [hsplit, Nat.add_mul_div_left _ _ (by omega : 0 < 2 ^ (d - r.val)),
            Nat.div_eq_of_lt (by omega : x % 2 < 2 ^ (d - r.val)), zero_add]
      dsimp [mortonUnpackLane]
      rw [hdiv_r, hmod2, hdiv_d, morton_unpack_dilate_lane d hd b (x / 2) r]
      have hpow_b : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [Nat.pow_succ, Nat.mul_comm]
      have hrem : x % 2 ^ (b + 1) = x % 2 + 2 * ((x / 2) % 2 ^ b) := by
        have hx1 := Nat.div_add_mod x 2
        have hx2 := Nat.div_add_mod (x / 2) (2 ^ b)
        have hlt : x % 2 + 2 * ((x / 2) % 2 ^ b) < 2 * 2 ^ b := by
          have := Nat.mod_lt (x / 2) (Nat.pow_pos (n := b) (by omega : 0 < 2))
          omega
        have hx_split : x = (2 * 2 ^ b) * ((x / 2) / 2 ^ b) + (x % 2 + 2 * ((x / 2) % 2 ^ b)) := by
          linarith
        rw [hpow_b]
        conv_lhs => rw [hx_split]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
      rw [hrem]

/-- Exact compatibility between dilated forward hopping (`dilated_hop_forward`) and `dyadicValue`
at any colimit stage `k`. -/
theorem morton_dilated_hop_dyadic_compat (B d b k : ℕ) (hd : 1 ≤ d) (x : ℕ) :
    dyadicValue B k
      (dyadicInclusion B (Nat.zero_le k)
        (mortonToDyadicStage d b ((dilate d b x + compMask d b + 1) &&& laneMask d b)))
      ⟨0, hd⟩ = (((x + 1) % 2 ^ b : ℕ) : ℚ) := by
  rw [dyadic_value_inclusion_invariant]
  rw [dilated_hop_forward d hd b x]
  unfold dyadicValue mortonToDyadicStage
  simp only [Nat.zero_mul, pow_zero, div_one]
  have h0 : dilate d b (x + 1) = dilateLane d b (⟨0, hd⟩ : Fin d).val (x + 1) := by
    simp [dilateLane]
  rw [h0, morton_unpack_dilate_lane d hd b (x + 1) ⟨0, hd⟩]
  norm_cast

/-- Unpack `d` contiguous `b`-bit SWAR lanes from a packed word `w`. -/
def swarUnpack (b d : ℕ) (w : ℕ) : Fin d → ℕ :=
  fun r => (w / 2 ^ (b * r.val)) % 2 ^ b

/-- Convert unpacked SWAR lanes to `DyadicStage d 0`. -/
def swarToDyadicStage (b d : ℕ) (w : ℕ) : DyadicStage d 0 :=
  fun r => (swarUnpack b d w r : ℤ)

private lemma swar_unpack_pack (b : ℕ) :
    ∀ d (x : Fin d → ℕ) (r : Fin d), swarUnpack b d (swarPack b d x) r = x r % 2 ^ b
  | 0, _, r => Fin.elim0 r
  | d + 1, x, r => by
      refine Fin.cases ?_ ?_ r
      · unfold swarUnpack swarPack
        simp only [Fin.val_zero, mul_zero, pow_zero, Nat.div_one]
        rw [Nat.add_mul_mod_self_left, Nat.mod_mod]
      · intro r'
        unfold swarUnpack swarPack
        simp only [Fin.val_succ, Nat.mul_add, Nat.mul_one]
        rw [Nat.add_comm (b * r'.val) b, pow_add, ← Nat.div_div_eq_div_mul]
        have hx0 : x 0 % 2 ^ b < 2 ^ b := Nat.mod_lt _ (Nat.pow_pos (by omega : 0 < 2))
        rw [Nat.add_mul_div_left _ _ (Nat.pow_pos (by omega : 0 < 2)),
            Nat.div_eq_of_lt hx0, zero_add]
        exact swar_unpack_pack b d (fun j => x j.succ) r'

/-- Exact compatibility between SWAR torus addition (`swar_torus_add`) and `dyadicValue`
at any colimit stage `k`. -/
theorem morton_swar_torus_add_dyadic_compat (B b d k : ℕ) (hb : 1 ≤ b) (x y : Fin d → ℕ)
    (r : Fin d) :
    dyadicValue B k
      (dyadicInclusion B (Nat.zero_le k)
        (swarToDyadicStage b d
          (swarTorusAdd (swarLoMask b d) (swarHiMask b d) (swarPack b d x) (swarPack b d y))))
      r = (((x r + y r) % 2 ^ b : ℕ) : ℚ) := by
  rw [dyadic_value_inclusion_invariant]
  unfold swarTorusAdd
  rw [swar_torus_add b hb d x y]
  unfold dyadicValue swarToDyadicStage
  simp only [Nat.zero_mul, pow_zero, div_one]
  rw [swar_unpack_pack b d (fun i => (x i + y i) % 2 ^ b) r, Nat.mod_mod]
  norm_cast

/-- Canonical ring homomorphism `DyadicRing B →+* ℚ`. -/
def dyadicRingToRat (B : ℕ) : DyadicRing B →+* ℚ :=
  IsLocalization.Away.lift (g := Int.castRingHom ℚ) ((2 ^ B : ℕ) : ℤ)
    (isUnit_iff_ne_zero.mpr (by
      change (((2 ^ B : ℕ) : ℤ) : ℚ) ≠ 0
      positivity))

@[simp]
theorem dyadic_ring_to_rat_int_cast (B : ℕ) (z : ℤ) :
    dyadicRingToRat B (z : DyadicRing B) = (z : ℚ) :=
  map_intCast (dyadicRingToRat B) z

theorem dyadic_ring_to_rat_inv_self (B : ℕ) :
    dyadicRingToRat B (IsLocalization.Away.invSelf ((2 ^ B : ℕ) : ℤ) : DyadicRing B) =
      1 / (2 : ℚ) ^ B := by
  have hspec0 : algebraMap ℤ (DyadicRing B) ((2 ^ B : ℕ) : ℤ) *
      (IsLocalization.Away.invSelf ((2 ^ B : ℕ) : ℤ) : DyadicRing B) = 1 :=
    IsLocalization.Away.mul_invSelf ((2 ^ B : ℕ) : ℤ)
  have hspec : (IsLocalization.Away.invSelf ((2 ^ B : ℕ) : ℤ) : DyadicRing B) *
      algebraMap ℤ (DyadicRing B) ((2 ^ B : ℕ) : ℤ) = 1 := by
    rw [mul_comm]
    exact hspec0
  have hmap := congrArg (dyadicRingToRat B) hspec
  rw [map_mul, map_one] at hmap
  have halg : dyadicRingToRat B (algebraMap ℤ (DyadicRing B) ((2 ^ B : ℕ) : ℤ)) =
      (2 : ℚ) ^ B := by
    rw [eq_intCast, dyadic_ring_to_rat_int_cast]
    push_cast
    rfl
  rw [halg] at hmap
  have hpow : (2 : ℚ) ^ B ≠ 0 := by positivity
  exact eq_div_of_mul_eq hpow hmap

/-- Lift of a stage-`k` vector into `Fin D → DyadicRing B`. -/
def dyadicValueRing (B : ℕ) {D : ℕ} (k : ℕ) (v : DyadicStage D k) : Fin D → DyadicRing B :=
  fun i => (v i : DyadicRing B) * (IsLocalization.Away.invSelf ((2 ^ B : ℕ) : ℤ) : DyadicRing B) ^ k

theorem dyadic_ring_to_rat_value_ring (B : ℕ) {D : ℕ} (k : ℕ) (v : DyadicStage D k) (i : Fin D) :
    dyadicRingToRat B (dyadicValueRing B k v i) = dyadicValue B k v i := by
  unfold dyadicValueRing dyadicValue
  rw [map_mul, map_pow, dyadic_ring_to_rat_int_cast, dyadic_ring_to_rat_inv_self]
  rw [one_div, inv_pow, ← pow_mul, mul_comm B k, div_eq_mul_inv]

/-- Action of `SplitOrthogonalZ d` on `DyadicStage (d * 2) k`. -/
def splitOrthogonalDyadicAction {d : ℕ} (_B k : ℕ) (g : SplitOrthogonalZ d)
    (v : DyadicStage (d * 2) k) : DyadicStage (d * 2) k :=
  g.1.mulVec v

theorem split_orthogonal_dyadic_action_compat {d : ℕ} (B : ℕ) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂)
    (g : SplitOrthogonalZ d) (v : DyadicStage (d * 2) k₁) :
    splitOrthogonalDyadicAction B k₂ g (dyadicInclusion B h v) =
      dyadicInclusion B h (splitOrthogonalDyadicAction B k₁ g v) := by
  ext i
  unfold splitOrthogonalDyadicAction
  simp only [dyadic_inclusion_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem dyadic_value_ring_split_orthogonal_action {d : ℕ} (B k : ℕ) (g : SplitOrthogonalZ d)
    (v : DyadicStage (d * 2) k) :
    (embedZToDyadic d B g).1.mulVec (dyadicValueRing B k v) =
      dyadicValueRing B k (splitOrthogonalDyadicAction B k g v) := by
  ext i
  unfold splitOrthogonalDyadicAction dyadicValueRing
  change ∑ j : Fin (d * 2),
      ((g.1 i j : ℤ) : DyadicRing B) *
        ((v j : DyadicRing B) * (IsLocalization.Away.invSelf ((2 ^ B : ℕ) : ℤ)) ^ k) =
    ((∑ j : Fin (d * 2), g.1 i j * v j : ℤ) : DyadicRing B) *
      (IsLocalization.Away.invSelf ((2 ^ B : ℕ) : ℤ)) ^ k
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Stage-`k` hyperbolic bilinear pairing on `DyadicStage (d * 2) k` over `ℚ`. -/
def dyadicHyperbolicPairing (B : ℕ) {d : ℕ} (k : ℕ) (u v : DyadicStage (d * 2) k) : ℚ :=
  dotProduct (dyadicValue B k u)
    ((standardHyperbolicGram d).map (Int.castRingHom ℚ) *ᵥ dyadicValue B k v)

theorem dyadic_hyperbolic_pairing_inclusion_invariant (B : ℕ) {d k₁ k₂ : ℕ} (h : k₁ ≤ k₂)
    (u v : DyadicStage (d * 2) k₁) :
    dyadicHyperbolicPairing B k₂ (dyadicInclusion B h u) (dyadicInclusion B h v) =
      dyadicHyperbolicPairing B k₁ u v := by
  unfold dyadicHyperbolicPairing
  rw [dyadic_value_inclusion_invariant B h u, dyadic_value_inclusion_invariant B h v]

/-- `SplitOrthogonalZ d` preserves the dyadic hyperbolic pairing at every stage `k`. -/
theorem dyadic_split_orthogonal_preserves_pairing {d : ℕ} (B k : ℕ) (g : SplitOrthogonalZ d)
    (u v : DyadicStage (d * 2) k) :
    dyadicHyperbolicPairing B k (splitOrthogonalDyadicAction B k g u)
        (splitOrthogonalDyadicAction B k g v) =
      dyadicHyperbolicPairing B k u v := by
  unfold dyadicHyperbolicPairing splitOrthogonalDyadicAction
  have hscale : ∀ x y : DyadicStage (d * 2) k,
      dotProduct (dyadicValue B k x)
        ((standardHyperbolicGram d).map (Int.castRingHom ℚ) *ᵥ dyadicValue B k y) =
      ((dotProduct x (standardHyperbolicGram d *ᵥ y) : ℤ) : ℚ) / (2 : ℚ) ^ (2 * (k * B)) := by
    intro x y
    have hcast_entry : ∀ a b : Fin (d * 2),
        Int.castRingHom ℚ (standardHyperbolicGram d a b) =
          ((standardHyperbolicGram d a b : ℤ) : ℚ) := fun _ _ => rfl
    simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, hcast_entry, dyadicValue]
    have hterm : ∀ i : Fin (d * 2),
        ((x i : ℚ) / (2 : ℚ) ^ (k * B)) *
          ∑ j : Fin (d * 2), ((standardHyperbolicGram d i j : ℤ) : ℚ) *
            ((y j : ℚ) / (2 : ℚ) ^ (k * B)) =
        ((x i * ∑ j : Fin (d * 2), standardHyperbolicGram d i j * y j : ℤ) : ℚ) /
          ((2 : ℚ) ^ (k * B) * (2 : ℚ) ^ (k * B)) := by
      intro i
      rw [Finset.mul_sum]
      have hsub : ∑ j : Fin (d * 2), ((x i : ℚ) / (2 : ℚ) ^ (k * B)) *
            (((standardHyperbolicGram d i j : ℤ) : ℚ) * ((y j : ℚ) / (2 : ℚ) ^ (k * B))) =
          ∑ j : Fin (d * 2),
            ((x i * (standardHyperbolicGram d i j * y j) : ℤ) : ℚ) /
              ((2 : ℚ) ^ (k * B) * (2 : ℚ) ^ (k * B)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        push_cast
        ring
      rw [hsub, ← Finset.sum_div]
      congr 1
      push_cast
      rw [Finset.mul_sum]
    simp_rw [hterm, ← Finset.sum_div, ← pow_add, ← two_mul]
    push_cast
    rfl
  rw [hscale, hscale, split_orthogonal_z_preserves_pairing d g u v]

/-- Over `DyadicRing B`, lifting through `embedZToDyadic d B` preserves the hyperbolic pairing. -/
theorem dyadic_split_orthogonal_ring_preserves_pairing {d : ℕ} (B k : ℕ) (g : SplitOrthogonalZ d)
    (u v : DyadicStage (d * 2) k) :
    dotProduct (dyadicValueRing B k (splitOrthogonalDyadicAction B k g u))
        (standardHyperbolicGramDyadic d B *ᵥ
          dyadicValueRing B k (splitOrthogonalDyadicAction B k g v)) =
      dotProduct (dyadicValueRing B k u)
        (standardHyperbolicGramDyadic d B *ᵥ dyadicValueRing B k v) := by
  rw [← dyadic_value_ring_split_orthogonal_action B k g u,
      ← dyadic_value_ring_split_orthogonal_action B k g v]
  let M := (embedZToDyadic d B g).1
  calc
    dotProduct (M *ᵥ dyadicValueRing B k u)
        (standardHyperbolicGramDyadic d B *ᵥ (M *ᵥ dyadicValueRing B k v))
        = dotProduct (dyadicValueRing B k u ᵥ* Mᵀ)
            (standardHyperbolicGramDyadic d B *ᵥ (M *ᵥ dyadicValueRing B k v)) := by
          rw [Matrix.vecMul_transpose]
    _ = dotProduct (dyadicValueRing B k u)
          (Mᵀ *ᵥ (standardHyperbolicGramDyadic d B *ᵥ (M *ᵥ dyadicValueRing B k v))) :=
          (Matrix.dotProduct_mulVec _ Mᵀ _).symm
    _ = dotProduct (dyadicValueRing B k u)
          ((Mᵀ * standardHyperbolicGramDyadic d B * M) *ᵥ dyadicValueRing B k v) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = dotProduct (dyadicValueRing B k u)
          (standardHyperbolicGramDyadic d B *ᵥ dyadicValueRing B k v) := by
          rw [(embedZToDyadic d B g).2]

/-- Stage-`k` 24-dimensional Leech Witt quadratic form over `ℚ`. -/
def dyadicLeechQuad (B : ℕ) (k : ℕ) (n w : DyadicStage 24 k) : ℚ :=
  wittQuad (dyadicValue B k n) (dyadicValue B k w)

/-- Forward-colimit invariance of `dyadicLeechQuad`. -/
theorem dyadic_leech_quad_inclusion_invariant (B : ℕ) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂)
    (n w : DyadicStage 24 k₁) :
    dyadicLeechQuad B k₂ (dyadicInclusion B h n) (dyadicInclusion B h w) =
      dyadicLeechQuad B k₁ n w :=
  dyadic_witt_quad_inclusion_invariant B h n w

/-- Construction A norm divisibility combined with dyadic Leech pairing invariance. -/
theorem dyadic_golay_construction_a_norm (B k : ℕ) (v : DyadicStage 24 0)
    (hcode : (∑ r : Fin 24, v r % 2) ≡ 0 [ZMOD 4]) :
    (∑ r : Fin 24, v r ^ 2) ≡ 0 [ZMOD 4] ∧
      dyadicLeechQuad B k (dyadicInclusion B (Nat.zero_le k) v)
          (dyadicInclusion B (Nat.zero_le k) v) =
        (leechNarainQuad v v : ℚ) := by
  refine ⟨construction_a_norm_div_four v hcode, ?_⟩
  rw [dyadic_leech_quad_inclusion_invariant]
  unfold dyadicLeechQuad dyadicValue wittQuad leechNarainQuad
  simp only [Nat.zero_mul, pow_zero, div_one, Int.cast_sum, Int.cast_mul]

/-- Stage-`k` signature-`(25, 1)` bilinear pairing on `DyadicStage 26 k` over `ℚ`. -/
def dyadicLorentzMetric26 (B : ℕ) (k : ℕ) (x y : DyadicStage 26 k) : ℚ :=
  (∑ i : Fin 25,
    dyadicValue B k x (Fin.castLE (by decide) i) *
      dyadicValue B k y (Fin.castLE (by decide) i)) -
  dyadicValue B k x (Fin.last 25) * dyadicValue B k y (Fin.last 25)

theorem dyadic_lorentz26_inclusion_invariant (B : ℕ) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂)
    (x y : DyadicStage 26 k₁) :
    dyadicLorentzMetric26 B k₂ (dyadicInclusion B h x) (dyadicInclusion B h y) =
      dyadicLorentzMetric26 B k₁ x y := by
  unfold dyadicLorentzMetric26
  rw [dyadic_value_inclusion_invariant B h x, dyadic_value_inclusion_invariant B h y]

/-- Conway's vector `w = (0, 1, …, 24; 70)` remains strictly null under every dyadic colimit inclusion. -/
theorem conway_null_lorentz_inclusion_invariant (B : ℕ) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    dyadicLorentzMetric26 B k₂ (dyadicInclusion B h conwayWeylVector)
      (dyadicInclusion B h conwayWeylVector) = 0 := by
  rw [dyadic_lorentz26_inclusion_invariant]
  have hscaled : dyadicLorentzMetric26 B k₁ conwayWeylVector conwayWeylVector =
      (lorentzMetric26 conwayWeylVector conwayWeylVector : ℚ) / (2 : ℚ) ^ (2 * (k₁ * B)) := by
    unfold dyadicLorentzMetric26 lorentzMetric26 dyadicValue
    have hsum :
        (∑ i : Fin 25,
          ((conwayWeylVector (Fin.castLE (by decide) i) : ℚ) / (2 : ℚ) ^ (k₁ * B)) *
            ((conwayWeylVector (Fin.castLE (by decide) i) : ℚ) / (2 : ℚ) ^ (k₁ * B))) =
        (∑ i : Fin 25,
          ((conwayWeylVector (Fin.castLE (by decide) i) *
            conwayWeylVector (Fin.castLE (by decide) i) : ℤ) : ℚ)) /
          ((2 : ℚ) ^ (k₁ * B) * (2 : ℚ) ^ (k₁ * B)) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      push_cast
      ring
    rw [hsum, ← pow_add, ← two_mul]
    push_cast
    ring
  rw [hscaled, conway_weyl_vector_is_null, Int.cast_zero, zero_div]

end LatticeConnections

/-! ## 3. CRT Projections & Index-2 Nilpotents in the Profinite Inverse Limit -/

section ProfiniteCRTAndNilpotents

/-- Stage-`m` CRT projection on profinite lattice vectors `(Fin D → ProfiniteIntegers) →+ (Fin D → ZMod m)`. -/
def crtProjection (m : ℕ+) {D : ℕ} : (Fin D → ProfiniteIntegers) →+ (Fin D → ZMod m) where
  toFun x i := profiniteProj m (x i)
  map_zero' := by ext i; simp
  map_add' x y := by ext i; simp

@[simp]
theorem crt_projection_apply (m : ℕ+) {D : ℕ} (x : Fin D → ProfiniteIntegers) (i : Fin D) :
    crtProjection m x i = profiniteProj m (x i) := rfl

/-- Stage-`m` CRT projection on profinite matrices. -/
def crtMatrixProjection (m : ℕ+) {D : ℕ} :
    Matrix (Fin D) (Fin D) ProfiniteIntegers →+* Matrix (Fin D) (Fin D) (ZMod m) where
  toFun M := M.map (profiniteProj m)
  map_one' := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  map_mul' M₁ M₂ := Matrix.map_mul
  map_zero' := by
    ext i j
    simp
  map_add' M₁ M₂ := by
    ext i j
    simp

@[simp]
theorem crt_matrix_projection_apply (m : ℕ+) {D : ℕ}
    (M : Matrix (Fin D) (Fin D) ProfiniteIntegers) (i j : Fin D) :
    crtMatrixProjection m M i j = profiniteProj m (M i j) := rfl

/-- Divisibility compatibility of `crtProjection` along `m₁ ∣ m₂`. -/
theorem crt_projection_compat {m₁ m₂ : ℕ+} (h : (m₁ : ℕ) ∣ (m₂ : ℕ)) {D : ℕ}
    (x : Fin D → ProfiniteIntegers) :
    (fun i => ZMod.castHom h (ZMod m₁) (crtProjection m₂ x i)) = crtProjection m₁ x := by
  ext i
  exact profinite_proj_compat h (x i)

/-- Divisibility compatibility of `crtMatrixProjection` along `m₁ ∣ m₂`. -/
theorem crt_matrix_projection_compat {m₁ m₂ : ℕ+} (h : (m₁ : ℕ) ∣ (m₂ : ℕ)) {D : ℕ}
    (M : Matrix (Fin D) (Fin D) ProfiniteIntegers) :
    (crtMatrixProjection m₂ M).map (ZMod.castHom h (ZMod m₁)) = crtMatrixProjection m₁ M := by
  ext i j
  exact profinite_proj_compat h (M i j)

/-- Any square-zero integer matrix (`N * N = 0`) remains square-zero in `ProfiniteIntegers`
and in every finite CRT stage `ZMod m`. -/
theorem drazin_nilpotent_in_inverse_limit {D : ℕ} (N : Matrix (Fin D) (Fin D) ℤ)
    (hN : N * N = 0) :
    (N.map intToProfinite) * (N.map intToProfinite) = 0 ∧
      ∀ m : ℕ+, crtMatrixProjection m (N.map intToProfinite) *
        crtMatrixProjection m (N.map intToProfinite) = 0 := by
  have hprof : (N.map intToProfinite) * (N.map intToProfinite) = 0 := by
    rw [← Matrix.map_mul (f := intToProfinite), hN]
    ext i j
    simp
  refine ⟨hprof, fun m => ?_⟩
  rw [← map_mul, hprof, map_zero]

/-- Narain `B`-shear radical matrix on `Fin (d * 2)` ordered via `blockFinEquiv d 2`. -/
def narainShearMatrix {d : ℕ} (B : Matrix (Fin d) (Fin d) ℤ) :
    Matrix (Fin (d * 2)) (Fin (d * 2)) ℤ :=
  Matrix.of fun r c =>
    let pr := (blockFinEquiv d 2).symm r
    let pc := (blockFinEquiv d 2).symm c
    if pr.1 = 0 ∧ pc.1 = 1 then B pr.2 pc.2 else 0

/-- Every Narain `B`-shear radical matrix is square-zero (`N² = 0`). -/
theorem narain_shear_matrix_sq_zero {d : ℕ} (B : Matrix (Fin d) (Fin d) ℤ) :
    narainShearMatrix B * narainShearMatrix B = 0 := by
  ext r c
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  unfold narainShearMatrix
  simp only [Matrix.of_apply]
  by_cases h1 : ((blockFinEquiv d 2).symm r).1 = 0 ∧ ((blockFinEquiv d 2).symm k).1 = 1
  · have h2 : ¬ (((blockFinEquiv d 2).symm k).1 = 0 ∧ ((blockFinEquiv d 2).symm c).1 = 1) := by
      intro hc
      have h01 : (1 : Fin 2) = 0 := h1.2.symm.trans hc.1
      exact absurd h01 (by decide)
    simp [h1]
  · simp [h1]

/-- For a skew-symmetric matrix `B`, `1 + narainShearMatrix B` belongs to `SplitOrthogonalZ d`. -/
def narainShearSplitOrthogonal {d : ℕ} (B : Matrix (Fin d) (Fin d) ℤ)
    (hB : ∀ i j, B j i = -B i j) : SplitOrthogonalZ d :=
  ⟨1 + narainShearMatrix B, by
    set N := narainShearMatrix B
    set J := standardHyperbolicGram d
    have hNJ : Nᵀ * J + J * N = 0 := by
      ext r c
      simp only [Matrix.add_apply, Matrix.zero_apply, Matrix.mul_apply, Matrix.transpose_apply]
      obtain ⟨⟨ar, ir⟩, rfl⟩ := (blockFinEquiv d 2).surjective r
      obtain ⟨⟨ac, ic⟩, rfl⟩ := (blockFinEquiv d 2).surjective c
      have hJ_val : ∀ (a b : Fin 2) (i j : Fin d),
          J (blockFinEquiv d 2 (a, i)) (blockFinEquiv d 2 (b, j)) =
            if i = j then if a ≠ b then 1 else 0 else 0 := by
        intro a b i j
        unfold J standardHyperbolicGram rank2rSuperGram assembleBlockDiag
        rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
            Equiv.symm_apply_apply]
        by_cases hij : i = j
        · subst hij
          rw [Matrix.blockDiagonal_apply_eq]
          fin_cases a <;> fin_cases b <;>
            simp [InfoGeometry.Algebraic.SaidiSuperNarainOddReflectionBridge.sl21OddGram,
              InfoGeometry.Algebraic.SaidiSuperNarainOddReflectionBridge.gramC2]
        · rw [Matrix.blockDiagonal_apply_ne _ _ _ hij]
          simp [hij]
      have hN_val : ∀ (a b : Fin 2) (i j : Fin d),
          N (blockFinEquiv d 2 (a, i)) (blockFinEquiv d 2 (b, j)) =
            if a = 0 ∧ b = 1 then B i j else 0 := by
        intro a b i j
        unfold N narainShearMatrix
        simp [Matrix.of_apply, Equiv.symm_apply_apply]
      have hfin2 : ∀ t : Fin 2, t = 0 ∨ t = 1 := by decide
      have h01_eq : ((0 : Fin 2) = (1 : Fin 2)) = False := by decide
      have h10_eq : ((1 : Fin 2) = (0 : Fin 2)) = False := by decide
      have h01_ne : ((0 : Fin 2) ≠ (1 : Fin 2)) = True := by decide
      have h10_ne : ((1 : Fin 2) ≠ (0 : Fin 2)) = True := by decide
      have h00_ne : ((0 : Fin 2) ≠ (0 : Fin 2)) = False := by decide
      have h11_ne : ((1 : Fin 2) ≠ (1 : Fin 2)) = False := by decide
      have hL : (∑ k : Fin (d * 2), N k (blockFinEquiv d 2 (ar, ir)) *
            J k (blockFinEquiv d 2 (ac, ic))) =
          if ar = 1 ∧ ac = 1 then B ic ir else 0 := by
        rw [← Equiv.sum_comp (blockFinEquiv d 2) fun k =>
          N k (blockFinEquiv d 2 (ar, ir)) * J k (blockFinEquiv d 2 (ac, ic))]
        rw [Fintype.sum_prod_type, Fin.sum_univ_two]
        simp_rw [hN_val, hJ_val]
        rcases hfin2 ar with rfl | rfl <;> rcases hfin2 ac with rfl | rfl <;>
          simp only [h01_eq, h10_eq, h01_ne, h10_ne, h00_ne, h11_ne,
            and_true, and_false, ↓reduceIte, zero_mul, mul_zero,
            ite_self, Finset.sum_const_zero, add_zero]
        rw [Finset.sum_eq_single ic]
        · simp
        · intro x _ hx; simp [hx]
        · intro hm; exact absurd (Finset.mem_univ ic) hm
      have hR : (∑ k : Fin (d * 2), J (blockFinEquiv d 2 (ar, ir)) k *
            N k (blockFinEquiv d 2 (ac, ic))) =
          if ar = 1 ∧ ac = 1 then B ir ic else 0 := by
        rw [← Equiv.sum_comp (blockFinEquiv d 2) fun k =>
          J (blockFinEquiv d 2 (ar, ir)) k * N k (blockFinEquiv d 2 (ac, ic))]
        rw [Fintype.sum_prod_type, Fin.sum_univ_two]
        simp_rw [hJ_val, hN_val]
        rcases hfin2 ar with rfl | rfl <;> rcases hfin2 ac with rfl | rfl <;>
          simp only [h01_eq, h10_eq, h01_ne, h10_ne, h00_ne, h11_ne,
            and_true, and_false, ↓reduceIte, zero_mul, mul_zero,
            ite_self, Finset.sum_const_zero, add_zero]
        rw [Finset.sum_eq_single ir]
        · simp
        · intro x _ hx; simp [Ne.symm hx]
        · intro hm; exact absurd (Finset.mem_univ ir) hm
      rw [hL, hR]
      by_cases h11 : ar = 1 ∧ ac = 1
      · simp [h11, hB ir ic]
      · simp [h11]
    have hNJN : Nᵀ * J * N = 0 := by
      have hNJ_eq : Nᵀ * J = -(J * N) := eq_neg_of_add_eq_zero_left hNJ
      rw [hNJ_eq, Matrix.neg_mul, Matrix.mul_assoc, narain_shear_matrix_sq_zero B,
          Matrix.mul_zero, neg_zero]
    rw [Matrix.transpose_add, Matrix.transpose_one]
    calc
      (1 + Nᵀ) * J * (1 + N)
          = J + (Nᵀ * J + J * N) + Nᵀ * J * N := by noncomm_ring
      _ = J := by rw [hNJ, hNJN, add_zero, add_zero]⟩

/-- Narain `B`-shear radical square-zero descent to the profinite inverse limit. -/
theorem narain_shear_in_inverse_limit {d : ℕ} (B : Matrix (Fin d) (Fin d) ℤ) :
    ((narainShearMatrix B).map intToProfinite) * ((narainShearMatrix B).map intToProfinite) = 0 ∧
      ∀ m : ℕ+, crtMatrixProjection m ((narainShearMatrix B).map intToProfinite) *
        crtMatrixProjection m ((narainShearMatrix B).map intToProfinite) = 0 :=
  drazin_nilpotent_in_inverse_limit (narainShearMatrix B) (narain_shear_matrix_sq_zero B)

/-- Explicit `26 × 26` integer matrix representation of Conway's rank-1 null-shear operator. -/
def conwayNullMatrix : Matrix (Fin 26) (Fin 26) ℤ :=
  Matrix.of fun i j =>
    conwayWeylVector i * (if j.val < 25 then conwayWeylVector j else -conwayWeylVector j)

/-- `conwayNullMatrix.mulVec v = nullShearOperator v` for every `v : Fin 26 → ℤ`. -/
theorem conway_null_matrix_mul_vec (v : Fin 26 → ℤ) :
    conwayNullMatrix.mulVec v = nullShearOperator v := by
  ext i
  unfold Matrix.mulVec dotProduct conwayNullMatrix nullShearOperator lorentzMetric26
  simp only [Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
  rw [Fin.sum_univ_castSucc]
  have h25 : ∀ j : Fin 25,
      conwayWeylVector i *
          (if (j.castSucc : Fin 26).val < 25 then conwayWeylVector j.castSucc
            else -conwayWeylVector j.castSucc) * v j.castSucc =
        conwayWeylVector i * (conwayWeylVector (Fin.castLE (by decide) j) *
          v (Fin.castLE (by decide) j)) := by
    intro j
    have hj : (j.castSucc : Fin 26).val < 25 := j.isLt
    simp only [hj, ↓reduceIte]
    have hcast : j.castSucc = Fin.castLE (by decide) j := rfl
    rw [hcast]
    ring
  have hlast :
      conwayWeylVector i *
          (if (Fin.last 25 : Fin 26).val < 25 then conwayWeylVector (Fin.last 25)
            else -conwayWeylVector (Fin.last 25)) * v (Fin.last 25) =
        -(conwayWeylVector i * (conwayWeylVector (Fin.last 25) * v (Fin.last 25))) := by
    have hnot : ¬ (Fin.last 25 : Fin 26).val < 25 := by decide
    simp only [hnot, ↓reduceIte]
    ring
  simp_rw [h25, hlast, ← Finset.mul_sum]
  ring

/-- Conway's null-shear matrix is square-zero (`conwayNullMatrix² = 0`). -/
theorem conway_null_matrix_sq_zero :
    conwayNullMatrix * conwayNullMatrix = 0 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  unfold conwayNullMatrix
  simp only [Matrix.of_apply]
  have hfactor :
      (∑ k : Fin 26,
        (conwayWeylVector i *
          (if k.val < 25 then conwayWeylVector k else -conwayWeylVector k)) *
        (conwayWeylVector k *
          (if j.val < 25 then conwayWeylVector j else -conwayWeylVector j))) =
      conwayWeylVector i *
        (if j.val < 25 then conwayWeylVector j else -conwayWeylVector j) *
        lorentzMetric26 conwayWeylVector conwayWeylVector := by
    rw [Fin.sum_univ_castSucc]
    have h25 : ∀ k : Fin 25,
        (conwayWeylVector i *
          (if (k.castSucc : Fin 26).val < 25 then conwayWeylVector k.castSucc
            else -conwayWeylVector k.castSucc)) *
        (conwayWeylVector k.castSucc *
          (if j.val < 25 then conwayWeylVector j else -conwayWeylVector j)) =
        (conwayWeylVector i *
          (if j.val < 25 then conwayWeylVector j else -conwayWeylVector j)) *
        (conwayWeylVector (Fin.castLE (by decide) k) *
          conwayWeylVector (Fin.castLE (by decide) k)) := by
      intro k
      have hk : (k.castSucc : Fin 26).val < 25 := k.isLt
      simp only [hk, ↓reduceIte]
      have hcast : k.castSucc = Fin.castLE (by decide) k := rfl
      rw [hcast]
      ring
    have hlast :
        (conwayWeylVector i *
          (if (Fin.last 25 : Fin 26).val < 25 then conwayWeylVector (Fin.last 25)
            else -conwayWeylVector (Fin.last 25))) *
        (conwayWeylVector (Fin.last 25) *
          (if j.val < 25 then conwayWeylVector j else -conwayWeylVector j)) =
        -((conwayWeylVector i *
          (if j.val < 25 then conwayWeylVector j else -conwayWeylVector j)) *
          (conwayWeylVector (Fin.last 25) * conwayWeylVector (Fin.last 25))) := by
      have hnot : ¬ (Fin.last 25 : Fin 26).val < 25 := by decide
      simp only [hnot, ↓reduceIte]
      ring
    simp_rw [h25, hlast, ← Finset.mul_sum]
    unfold lorentzMetric26
    ring
  rw [hfactor, conway_weyl_vector_is_null, mul_zero]

/-- Conway's rank-1 null-shear matrix descends to a square-zero operator in `ProfiniteIntegers`
and every CRT stage `ZMod m`. -/
theorem conway_null_matrix_drazin_inverse_limit :
    (conwayNullMatrix.map intToProfinite) * (conwayNullMatrix.map intToProfinite) = 0 ∧
      ∀ m : ℕ+, crtMatrixProjection m (conwayNullMatrix.map intToProfinite) *
        crtMatrixProjection m (conwayNullMatrix.map intToProfinite) = 0 :=
  drazin_nilpotent_in_inverse_limit conwayNullMatrix conway_null_matrix_sq_zero

end ProfiniteCRTAndNilpotents

/-! ## 4. Non-Commutativity Witnesses -/

section NoncommutativityWitnesses

/-- Non-commutativity witness for `Matrix (Fin 26) (Fin 26) ℤ`. -/
theorem mat26_int_noncomm_witness :
    ∃ A B : Matrix (Fin 26) (Fin 26) ℤ, A * B ≠ B * A := by
  refine ⟨Matrix.of fun i j => if i = 0 ∧ j = 0 then 1 else 0,
          Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0, ?_⟩
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 26) (Fin 26) ℤ => M 0 1) h
  simp [Matrix.mul_apply] at h01

/-- Non-commutativity witness for `Matrix (Fin 26) (Fin 26) ProfiniteIntegers`. -/
theorem mat26_profinite_noncomm_witness :
    ∃ A B : Matrix (Fin 26) (Fin 26) ProfiniteIntegers, A * B ≠ B * A := by
  let A : Matrix (Fin 26) (Fin 26) ProfiniteIntegers :=
    Matrix.of fun i j => if i = 0 ∧ j = 0 then 1 else 0
  let B : Matrix (Fin 26) (Fin 26) ProfiniteIntegers :=
    Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0
  refine ⟨A, B, ?_⟩
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 26) (Fin 26) ProfiniteIntegers =>
    profiniteProj ⟨2, by decide⟩ (M 0 1)) h
  have hL : (A * B) 0 1 = 1 := by simp [A, B, Matrix.mul_apply]
  have hR : (B * A) 0 1 = 0 := by simp [A, B, Matrix.mul_apply]
  rw [hL, hR, map_one, map_zero] at h01
  have h10 : (1 : ZMod (⟨2, by decide⟩ : ℕ+)) ≠ 0 := by decide
  exact h10 h01

/-- Non-commutativity witness for `Matrix (Fin 26) (Fin 26) (ZMod m)` (`1 < m`). -/
theorem mat26_zmod_noncomm_witness (m : ℕ) [Fact (1 < m)] :
    ∃ A B : Matrix (Fin 26) (Fin 26) (ZMod m), A * B ≠ B * A := by
  refine ⟨Matrix.of fun i j => if i = 0 ∧ j = 0 then 1 else 0,
          Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0, ?_⟩
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 26) (Fin 26) (ZMod m) => M 0 1) h
  simp [Matrix.mul_apply] at h01

/-- Non-commutativity witness for `Matrix (Fin 24) (Fin 24) ProfiniteIntegers`. -/
theorem mat24_profinite_noncomm_witness :
    ∃ A B : Matrix (Fin 24) (Fin 24) ProfiniteIntegers, A * B ≠ B * A := by
  let A : Matrix (Fin 24) (Fin 24) ProfiniteIntegers :=
    Matrix.of fun i j => if i = 0 ∧ j = 0 then 1 else 0
  let B : Matrix (Fin 24) (Fin 24) ProfiniteIntegers :=
    Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0
  refine ⟨A, B, ?_⟩
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 24) (Fin 24) ProfiniteIntegers =>
    profiniteProj ⟨2, by decide⟩ (M 0 1)) h
  have hL : (A * B) 0 1 = 1 := by simp [A, B, Matrix.mul_apply]
  have hR : (B * A) 0 1 = 0 := by simp [A, B, Matrix.mul_apply]
  rw [hL, hR, map_one, map_zero] at h01
  have h10 : (1 : ZMod (⟨2, by decide⟩ : ℕ+)) ≠ 0 := by decide
  exact h10 h01

/-- Non-commutativity witness for `Matrix (Fin 24) (Fin 24) (ZMod m)` (`1 < m`). -/
theorem mat24_zmod_noncomm_witness (m : ℕ) [Fact (1 < m)] :
    ∃ A B : Matrix (Fin 24) (Fin 24) (ZMod m), A * B ≠ B * A := by
  refine ⟨Matrix.of fun i j => if i = 0 ∧ j = 0 then 1 else 0,
          Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0, ?_⟩
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 24) (Fin 24) (ZMod m) => M 0 1) h
  simp [Matrix.mul_apply] at h01

/-- Non-commutativity witness for `Matrix (Fin 2) (Fin 2) ℚ`. -/
theorem mat2_rat_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℚ, A * B ≠ B * A := by
  refine ⟨!![0, 1; 0, 0], !![0, 0; 1, 0], ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ => M 0 0) h
  norm_num [Matrix.mul_apply, Fin.sum_univ_two] at h00

/-- Non-commutativity witness for `Matrix (Fin 2) (Fin 2) ProfiniteIntegers`. -/
theorem mat2_profinite_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ProfiniteIntegers, A * B ≠ B * A := by
  let A : Matrix (Fin 2) (Fin 2) ProfiniteIntegers := !![0, 1; 0, 0]
  let B : Matrix (Fin 2) (Fin 2) ProfiniteIntegers := !![0, 0; 1, 0]
  refine ⟨A, B, ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ProfiniteIntegers =>
    profiniteProj ⟨2, by decide⟩ (M 0 0)) h
  have hL : (A * B) 0 0 = 1 := by simp [A, B, Matrix.mul_apply, Fin.sum_univ_two]
  have hR : (B * A) 0 0 = 0 := by simp [A, B, Matrix.mul_apply, Fin.sum_univ_two]
  rw [hL, hR, map_one, map_zero] at h00
  have h10 : (1 : ZMod (⟨2, by decide⟩ : ℕ+)) ≠ 0 := by decide
  exact h10 h00

/-- Non-commutativity witness for `Matrix (Fin D) (Fin D) ℤ` whenever `2 ≤ D`. -/
theorem mat_dim_int_noncomm_witness (D : ℕ) (hD : 2 ≤ D) :
    ∃ A B : Matrix (Fin D) (Fin D) ℤ, A * B ≠ B * A := by
  let i0 : Fin D := ⟨0, Nat.lt_of_lt_of_le (by decide) hD⟩
  let i1 : Fin D := ⟨1, hD⟩
  let A : Matrix (Fin D) (Fin D) ℤ := Matrix.of fun i j => if i = i0 ∧ j = i0 then 1 else 0
  let B : Matrix (Fin D) (Fin D) ℤ := Matrix.of fun i j => if i = i0 ∧ j = i1 then 1 else 0
  refine ⟨A, B, ?_⟩
  intro h
  have hne : i0 ≠ i1 := Fin.ne_of_val_ne (by simp [i0, i1])
  have h01 := congrArg (fun M : Matrix (Fin D) (Fin D) ℤ => M i0 i1) h
  have hL : (A * B) i0 i1 = 1 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single i0]
    · simp [A, B]
    · intro k _ hk; simp [A, hk]
    · intro hm; exact absurd (Finset.mem_univ i0) hm
  have hR : (B * A) i0 i1 = 0 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    simp [A, hne.symm]
  rw [hL, hR] at h01
  exact one_ne_zero h01

/-- Non-commutativity witness for `Matrix (Fin D) (Fin D) ProfiniteIntegers` whenever `2 ≤ D`. -/
theorem mat_dim_profinite_noncomm_witness (D : ℕ) (hD : 2 ≤ D) :
    ∃ A B : Matrix (Fin D) (Fin D) ProfiniteIntegers, A * B ≠ B * A := by
  let i0 : Fin D := ⟨0, Nat.lt_of_lt_of_le (by decide) hD⟩
  let i1 : Fin D := ⟨1, hD⟩
  let A : Matrix (Fin D) (Fin D) ProfiniteIntegers :=
    Matrix.of fun i j => if i = i0 ∧ j = i0 then 1 else 0
  let B : Matrix (Fin D) (Fin D) ProfiniteIntegers :=
    Matrix.of fun i j => if i = i0 ∧ j = i1 then 1 else 0
  refine ⟨A, B, ?_⟩
  intro h
  have hne : i0 ≠ i1 := Fin.ne_of_val_ne (by simp [i0, i1])
  have h01 := congrArg (fun M : Matrix (Fin D) (Fin D) ProfiniteIntegers =>
    profiniteProj ⟨2, by decide⟩ (M i0 i1)) h
  have hL : (A * B) i0 i1 = 1 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single i0]
    · simp [A, B]
    · intro k _ hk; simp [A, hk]
    · intro hm; exact absurd (Finset.mem_univ i0) hm
  have hR : (B * A) i0 i1 = 0 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    simp [A, hne.symm]
  rw [hL, hR, map_one, map_zero] at h01
  have h10 : (1 : ZMod (⟨2, by decide⟩ : ℕ+)) ≠ 0 := by decide
  exact h10 h01

/-- Non-commutativity witness for `Matrix (Fin D) (Fin D) (ZMod m)` (`2 ≤ D`, `1 < m`). -/
theorem mat_dim_zmod_noncomm_witness (D m : ℕ) (hD : 2 ≤ D) [Fact (1 < m)] :
    ∃ A B : Matrix (Fin D) (Fin D) (ZMod m), A * B ≠ B * A := by
  let i0 : Fin D := ⟨0, Nat.lt_of_lt_of_le (by decide) hD⟩
  let i1 : Fin D := ⟨1, hD⟩
  let A : Matrix (Fin D) (Fin D) (ZMod m) :=
    Matrix.of fun i j => if i = i0 ∧ j = i0 then 1 else 0
  let B : Matrix (Fin D) (Fin D) (ZMod m) :=
    Matrix.of fun i j => if i = i0 ∧ j = i1 then 1 else 0
  refine ⟨A, B, ?_⟩
  intro h
  have hne : i0 ≠ i1 := Fin.ne_of_val_ne (by simp [i0, i1])
  have h01 := congrArg (fun M : Matrix (Fin D) (Fin D) (ZMod m) => M i0 i1) h
  have hL : (A * B) i0 i1 = 1 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single i0]
    · simp [A, B]
    · intro k _ hk; simp [A, hk]
    · intro hm; exact absurd (Finset.mem_univ i0) hm
  have hR : (B * A) i0 i1 = 0 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    simp [A, hne.symm]
  rw [hL, hR] at h01
  exact one_ne_zero h01

end NoncommutativityWitnesses

end InfoGeometry.PureMath.OzakiColimitLatticeBridge

/-! ## Axiom Verification -/

#print axioms InfoGeometry.PureMath.OzakiColimitLatticeBridge.dyadic_inclusion_injective
#print axioms InfoGeometry.PureMath.OzakiColimitLatticeBridge.dyadic_value_inclusion_invariant
#print axioms InfoGeometry.PureMath.OzakiColimitLatticeBridge.dyadic_witt_quad_inclusion_invariant
#print axioms InfoGeometry.PureMath.OzakiColimitLatticeBridge.dyadic_witt_quad_b_shear
#print axioms InfoGeometry.PureMath.OzakiColimitLatticeBridge.morton_dilated_hop_dyadic_compat
#print axioms InfoGeometry.PureMath.OzakiColimitLatticeBridge.morton_swar_torus_add_dyadic_compat
#print axioms InfoGeometry.PureMath.OzakiColimitLatticeBridge.dyadic_split_orthogonal_preserves_pairing
#print axioms InfoGeometry.PureMath.OzakiColimitLatticeBridge.dyadic_split_orthogonal_ring_preserves_pairing
#print axioms InfoGeometry.PureMath.OzakiColimitLatticeBridge.dyadic_leech_quad_inclusion_invariant
#print axioms InfoGeometry.PureMath.OzakiColimitLatticeBridge.dyadic_golay_construction_a_norm
#print axioms InfoGeometry.PureMath.OzakiColimitLatticeBridge.conway_null_lorentz_inclusion_invariant
#print axioms InfoGeometry.PureMath.OzakiColimitLatticeBridge.crt_projection_compat
#print axioms InfoGeometry.PureMath.OzakiColimitLatticeBridge.drazin_nilpotent_in_inverse_limit
#print axioms InfoGeometry.PureMath.OzakiColimitLatticeBridge.narain_shear_matrix_sq_zero
#print axioms InfoGeometry.PureMath.OzakiColimitLatticeBridge.narain_shear_in_inverse_limit
#print axioms InfoGeometry.PureMath.OzakiColimitLatticeBridge.conway_null_matrix_mul_vec
#print axioms InfoGeometry.PureMath.OzakiColimitLatticeBridge.conway_null_matrix_sq_zero
#print axioms InfoGeometry.PureMath.OzakiColimitLatticeBridge.conway_null_matrix_drazin_inverse_limit
#print axioms InfoGeometry.PureMath.OzakiColimitLatticeBridge.mat26_int_noncomm_witness
#print axioms InfoGeometry.PureMath.OzakiColimitLatticeBridge.mat26_profinite_noncomm_witness
#print axioms InfoGeometry.PureMath.OzakiColimitLatticeBridge.mat26_zmod_noncomm_witness
#print axioms InfoGeometry.PureMath.OzakiColimitLatticeBridge.mat24_profinite_noncomm_witness
#print axioms InfoGeometry.PureMath.OzakiColimitLatticeBridge.mat24_zmod_noncomm_witness
#print axioms InfoGeometry.PureMath.OzakiColimitLatticeBridge.mat2_rat_noncomm_witness
#print axioms InfoGeometry.PureMath.OzakiColimitLatticeBridge.mat2_profinite_noncomm_witness
