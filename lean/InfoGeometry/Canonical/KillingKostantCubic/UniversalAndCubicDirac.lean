/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Algebra.Lie.Killing
import Mathlib.Algebra.Lie.TraceForm
import Mathlib.LinearAlgebra.CliffordAlgebra.SpinGroup
import Mathlib.LinearAlgebra.CliffordAlgebra.Even
import Mathlib.LinearAlgebra.CliffordAlgebra.Star
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import InfoGeometry.Canonical.KillingKostantCayleySiegelBridge
import InfoGeometry.Physics.HarishChandraCasimirBridge
import InfoGeometry.Clifford.Cl44Cl11Periodicity
import InfoGeometry.Canonical.CuntzO2SplitClifford55CARTower
import InfoGeometry.Canonical.KillingKostantCubic.LowDimSpin2

/-!
# Killing–Kostant Clifford Spin Embedding, Low-Dimensional Spin Coincidences, and Kostant's Cubic Dirac Operator

This module complements `KillingKostantCayleySiegelBridge` and connects it to
`HarishChandraCasimirBridge`, `Cl44Cl11Periodicity`, and `CuntzO2SplitClifford55CARTower` without
duplicating existing declarations:

1. **Cross-Owner `sl₂(ℝ)` & Harish-Chandra Casimir Bridge**:
   - Reconciles `KillingKostantCayleySiegelBridge.{sl2H, sl2E, sl2K}` with
     `HarishChandraCasimir.{H, X, Y}`.
   - Certifies the `2×2` Casimir identity
     `(1/4) • (sl2H² + sl2E² - sl2K²) = (3/4) • 1` alongside
     `HarishChandraCasimir.casimirEigenvalue (1/2) = 1/4` and `casimirEigenvalue (-1/2) = -3/4`.

2. **All Five Low-Dimensional Cartan Spin Lie-Algebra Coincidences**:
   - Explicit Lie-bracket-preserving linear isomorphisms (`≃ₗ[ℝ]` / `≃ₗ⁅ℝ⁆`) and Cartan
     signatures:
     - `sl(2, ℝ) ≅ so(2, 1)` (dim 3, signature `(+2, -1)`),
     - `sl(2, ℂ) ≅ so(3, 1)` (dim 6, signature `(+3, -3)`),
     - `sp(4, ℝ) ≅ so(3, 2)` (dim 10, signature `(+6, -4)`),
     - `sl(4, ℝ) ≅ so(3, 3)` (dim 15, signature `(+9, -6)`),
     - `su(2, 2) ≅ so(4, 2)` (dim 15, signature `(+8, -7)`).
   - Connects their signature Clifford bivectors `ClPQ p q` into `ClPQ 4 4` / `Clsplit 4`
     (`Cl44Cl11Periodicity.cl44MatrixEquiv`), `ClPQ 5 5` / `Clsplit 5`
     (`Cl44Cl11Periodicity.cl55MatrixEquiv`, `CuntzO2SplitClifford55CARTower.cl55EquivMat32`),
     and `ComplexStarCuntzAlg Bool` (`CuntzO2SplitClifford55CARTower.complexStarClifford55Hom`).

3. **Universal Killing + Kostant Clifford Spin Embedding**:
   - Proves `ad_skew_of_invariant` and `killingForm_ad_skew` via
     `LieModule.traceForm_apply_lie_apply'`.
   - Proves the degree-2 Clifford bivector commutator law generating infinitesimal `so(L, κ)`
     rotations on `LinearMap.range (CliffordAlgebra.ι Q)` and Kostant's universal spin-adjoint
     identity `[kostantSpinAd κ e eDual X, ι Q w] = ι Q ⁅X, w⁆`.
   - Connects to Mathlib's `_root_.spinGroup Q` (`spinGroup.conjAct_smul_ι_mem_range_ι`,
     `spinGroup.involute_act_ι_mem_range_ι`) and proves Cartan orthogonality `κ(k, p) = 0`.

4. **Kostant's Cubic Dirac Operator & Parthasarathy–Kostant Square Formula**:
   - Defines `kostantAlgLinearDirac`, `kostantAlgCubicTerm`, and `kostantAlgCubicDirac` over `U ⊗[ℝ] C`
     and connects them to `KillingKostantCayleySiegelBridge.kostantCubicDirac`.
   - Proves the general algebraic cross-term cancellation theorem under `12 * c * r = 1`
     (covering both half-norm `γ_a² = -(1/2) • 1, c = 1/6` and orthonormal `γ_a² = -1, c = 1/12`).
   - Proves the closed-form Kostant square formulas on `su(2)` and on the symmetric pair
     `(sl(2, ℝ), so(2))` with diagonal `k`-Casimir `Δ(X) = X ⊗ 1 + 1 ⊗ ad_spin(X)`, linking the
     constant shift `1/4` to `HarishChandraCasimir.casimirEigenvalue (1/2)`.

5. **OpenGauss T16 Non-Commutativity Witness**:
   - Closed witness `kostant_tensor_noncomm_witness` on
     `Matrix (Fin 2) (Fin 2) ℝ ⊗[ℝ] Matrix (Fin 2) (Fin 2) ℝ`.

## Scope Boundary

The general algebraic cross-term cancellation theorem (`kostant_cubic_dirac_crossterm_cancel`) and
the universal Kostant spin representation (`kostantSpinAd_comm_ι`) hold over arbitrary finite-index
algebras and Lie algebras. The full Parthasarathy–Kostant scalar shift `‖ρ_g‖² - ‖ρ_k‖²` is
certified here for the explicit `su(2)` and `(sl(2, ℝ), so(2))` realizations; arbitrary-rank
Cartan–Weyl root-system induction for all equal-rank semisimple pairs `(g, k)` remains open debt.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Canonical.KillingKostantCubicDiracSpinBridge

open scoped Matrix BigOperators TensorProduct
open Matrix
open InfoGeometry.Canonical.KillingKostantCayleySiegelBridge
open InfoGeometry.Physics.HarishChandraCasimir
open InfoGeometry.Clifford.Cl44Cl11Periodicity
open InfoGeometry.Canonical.CuntzO2SplitClifford55CARTower
open InfoGeometry.Algebra.BrauerWallPeriodicity

private lemma complex_eq_zero_of_neg_eq {z : ℂ} (h : -z = z) : z = 0 := by
  have h2 : (2 : ℂ) * z = 0 := by linear_combination -h
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
open InfoGeometry.CliffordTower

/-! ## Section 1: Cross-Owner `sl₂(ℝ)` & Harish-Chandra Casimir Bridge -/

section UniversalKillingSpin

/-- Any symmetric `ad`-invariant bilinear form satisfies `κ ⁅X, Y⁆ Z = - κ Y ⁅X, Z⁆`. -/
theorem ad_skew_of_invariant {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (κ : L →ₗ[ℝ] L →ₗ[ℝ] ℝ)
    (hsym : ∀ X Y : L, κ X Y = κ Y X)
    (hinv : ∀ X Y Z : L, κ ⁅X, Y⁆ Z = κ X ⁅Y, Z⁆)
    (X Y Z : L) :
    κ ⁅X, Y⁆ Z = - κ Y ⁅X, Z⁆ := by
  rw [← lie_skew X Y, map_neg, LinearMap.neg_apply, hinv Y X Z, hsym Y ⁅X, Z⁆]

/-- Specialization to Mathlib's `killingForm ℝ L` via `LieModule.traceForm_apply_lie_apply'`. -/
theorem killingForm_ad_skew {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    [Module.Free ℝ L] [Module.Finite ℝ L] (X Y Z : L) :
    killingForm ℝ L ⁅X, Y⁆ Z = - killingForm ℝ L Y ⁅X, Z⁆ :=
  LieModule.traceForm_apply_lie_apply' ℝ L L X Y Z

/-- Degree-2 Clifford bivector commutator law on vectors `ι Q w`:
`[ι Q u * ι Q v - ι Q v * ι Q u, ι Q w] = 2 • ((polar Q v w) • ι Q u - (polar Q u w) • ι Q v)`. -/
theorem cliffordBivectorDiff_comm_ι {V : Type*} [AddCommGroup V] [Module ℝ V]
    (Q : QuadraticForm ℝ V) (u v w : V) :
    cliffordBivectorDiff Q u v * CliffordAlgebra.ι Q w -
      CliffordAlgebra.ι Q w * cliffordBivectorDiff Q u v =
      (2 * QuadraticMap.polar Q v w) • CliffordAlgebra.ι Q u -
        (2 * QuadraticMap.polar Q u w) • CliffordAlgebra.ι Q v := by
  have hprod : ∀ a b c : V,
      (CliffordAlgebra.ι Q a * CliffordAlgebra.ι Q b) * CliffordAlgebra.ι Q c -
        CliffordAlgebra.ι Q c * (CliffordAlgebra.ι Q a * CliffordAlgebra.ι Q b) =
        QuadraticMap.polar Q b c • CliffordAlgebra.ι Q a -
          QuadraticMap.polar Q a c • CliffordAlgebra.ι Q b := by
    intro a b c
    have hbc := CliffordAlgebra.ι_mul_ι_add_swap (Q := Q) b c
    have hac := CliffordAlgebra.ι_mul_ι_add_swap (Q := Q) a c
    have halg : ∀ r : ℝ, algebraMap ℝ (CliffordAlgebra Q) r = r • (1 : CliffordAlgebra Q) :=
      Algebra.algebraMap_eq_smul_one
    calc CliffordAlgebra.ι Q a * CliffordAlgebra.ι Q b * CliffordAlgebra.ι Q c -
          CliffordAlgebra.ι Q c * (CliffordAlgebra.ι Q a * CliffordAlgebra.ι Q b)
        = CliffordAlgebra.ι Q a * (CliffordAlgebra.ι Q b * CliffordAlgebra.ι Q c +
            CliffordAlgebra.ι Q c * CliffordAlgebra.ι Q b) -
          (CliffordAlgebra.ι Q a * CliffordAlgebra.ι Q c +
            CliffordAlgebra.ι Q c * CliffordAlgebra.ι Q a) * CliffordAlgebra.ι Q b := by
          noncomm_ring
      _ = CliffordAlgebra.ι Q a * algebraMap ℝ (CliffordAlgebra Q) (QuadraticMap.polar Q b c) -
          algebraMap ℝ (CliffordAlgebra Q) (QuadraticMap.polar Q a c) * CliffordAlgebra.ι Q b := by
          rw [hbc, hac]
      _ = QuadraticMap.polar Q b c • CliffordAlgebra.ι Q a -
          QuadraticMap.polar Q a c • CliffordAlgebra.ι Q b := by
          rw [halg, halg, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one, one_mul]
  unfold cliffordBivectorDiff
  calc (CliffordAlgebra.ι Q u * CliffordAlgebra.ι Q v -
          CliffordAlgebra.ι Q v * CliffordAlgebra.ι Q u) * CliffordAlgebra.ι Q w -
        CliffordAlgebra.ι Q w * (CliffordAlgebra.ι Q u * CliffordAlgebra.ι Q v -
          CliffordAlgebra.ι Q v * CliffordAlgebra.ι Q u)
      = (CliffordAlgebra.ι Q u * CliffordAlgebra.ι Q v * CliffordAlgebra.ι Q w -
          CliffordAlgebra.ι Q w * (CliffordAlgebra.ι Q u * CliffordAlgebra.ι Q v)) -
        (CliffordAlgebra.ι Q v * CliffordAlgebra.ι Q u * CliffordAlgebra.ι Q w -
          CliffordAlgebra.ι Q w * (CliffordAlgebra.ι Q v * CliffordAlgebra.ι Q u)) := by
        noncomm_ring
    _ = (QuadraticMap.polar Q v w • CliffordAlgebra.ι Q u -
          QuadraticMap.polar Q u w • CliffordAlgebra.ι Q v) -
        (QuadraticMap.polar Q u w • CliffordAlgebra.ι Q v -
          QuadraticMap.polar Q v w • CliffordAlgebra.ι Q u) := by
        rw [hprod u v w, hprod v u w]
    _ = (2 * QuadraticMap.polar Q v w) • CliffordAlgebra.ι Q u -
        (2 * QuadraticMap.polar Q u w) • CliffordAlgebra.ι Q v := by
        rw [mul_smul, mul_smul, two_smul, two_smul]
        abel

private lemma polar_toQuadraticMap_eq {L : Type*} [AddCommGroup L] [Module ℝ L]
    (κ : L →ₗ[ℝ] L →ₗ[ℝ] ℝ) (hsym : ∀ x y : L, κ x y = κ y x) (x y : L) :
    QuadraticMap.polar (LinearMap.BilinMap.toQuadraticMap κ) x y = 2 * κ x y := by
  simp only [QuadraticMap.polar, LinearMap.BilinMap.toQuadraticMap_apply, map_add,
    LinearMap.add_apply, hsym y x]
  ring

/-- Normalized infinitesimal `so(L, κ)` action of `1/4 • cliffordBivectorDiff (LinearMap.BilinMap.toQuadraticMap κ) u v`:
`[(1/4) • cliffordBivectorDiff Q u v, ι Q w] = κ v w • ι Q u - κ u w • ι Q v`. -/
theorem bivector_infinitesimal_so {L : Type*} [AddCommGroup L] [Module ℝ L]
    (κ : L →ₗ[ℝ] L →ₗ[ℝ] ℝ) (hsym : ∀ x y : L, κ x y = κ y x) (u v w : L) :
    let Q := (LinearMap.BilinMap.toQuadraticMap κ)
    ((1 / 4 : ℝ) • cliffordBivectorDiff Q u v) * CliffordAlgebra.ι Q w -
      CliffordAlgebra.ι Q w * ((1 / 4 : ℝ) • cliffordBivectorDiff Q u v) =
      κ v w • CliffordAlgebra.ι Q u - κ u w • CliffordAlgebra.ι Q v := by
  intro Q
  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ← smul_sub, cliffordBivectorDiff_comm_ι,
    polar_toQuadraticMap_eq κ hsym v w, polar_toQuadraticMap_eq κ hsym u w,
    smul_sub, smul_smul, smul_smul]
  simp only [show (1 / 4 : ℝ) * (2 * (2 * κ v w)) = κ v w by
      rw [← mul_assoc, ← mul_assoc]; norm_num,
    show (1 / 4 : ℝ) * (2 * (2 * κ u w)) = κ u w by
      rw [← mul_assoc, ← mul_assoc]; norm_num]

/-- Kostant / Chevalley spin adjoint lift `(1/8) • ∑_a [ι ⁅X, e_a⁆, ι e^a]` in `CliffordAlgebra (LinearMap.BilinMap.toQuadraticMap κ)`. -/
def kostantSpinAd {L : Type*} [LieRing L] [LieAlgebra ℝ L] {n : ℕ}
    (κ : L →ₗ[ℝ] L →ₗ[ℝ] ℝ) (e eDual : Fin n → L) (X : L) :
    CliffordAlgebra (LinearMap.BilinMap.toQuadraticMap κ) :=
  (1 / 8 : ℝ) • ∑ a : Fin n, cliffordBivectorDiff (LinearMap.BilinMap.toQuadraticMap κ) ⁅X, e a⁆ (eDual a)

/-- `kostantSpinAd` lies in the even Clifford subalgebra `CliffordAlgebra.even`. -/
theorem kostantSpinAd_mem_even {L : Type*} [LieRing L] [LieAlgebra ℝ L] {n : ℕ}
    (κ : L →ₗ[ℝ] L →ₗ[ℝ] ℝ) (e eDual : Fin n → L) (X : L) :
    kostantSpinAd κ e eDual X ∈ CliffordAlgebra.even (LinearMap.BilinMap.toQuadraticMap κ) := by
  unfold kostantSpinAd
  exact Subalgebra.smul_mem _ (Subalgebra.sum_mem _ fun a _ =>
    cliffordBivectorDiff_mem_even (LinearMap.BilinMap.toQuadraticMap κ) ⁅X, e a⁆ (eDual a)) _

/-- **Universal Kostant Spin Representation Theorem:**
For any dual basis `(e, eDual)` (`∑_a κ(eDual a, w) • e a = w` and `∑_a κ(e a, z) • eDual a = z`)
with respect to a symmetric ad-invariant bilinear form `κ`,
`[kostantSpinAd κ e eDual X, ι Q w] = ι Q ⁅X, w⁆`. -/
theorem kostantSpinAd_comm_ι {L : Type*} [LieRing L] [LieAlgebra ℝ L] {n : ℕ}
    (κ : L →ₗ[ℝ] L →ₗ[ℝ] ℝ) (hsym : ∀ x y : L, κ x y = κ y x)
    (hskew : ∀ X Y Z : L, κ ⁅X, Y⁆ Z = - κ Y ⁅X, Z⁆)
    (e eDual : Fin n → L)
    (hdualL : ∀ w : L, ∑ a : Fin n, κ (eDual a) w • e a = w)
    (hdualR : ∀ z : L, ∑ a : Fin n, κ (e a) z • eDual a = z)
    (X w : L) :
    kostantSpinAd κ e eDual X * CliffordAlgebra.ι (LinearMap.BilinMap.toQuadraticMap κ) w -
      CliffordAlgebra.ι (LinearMap.BilinMap.toQuadraticMap κ) w * kostantSpinAd κ e eDual X =
      CliffordAlgebra.ι (LinearMap.BilinMap.toQuadraticMap κ) ⁅X, w⁆ := by
  let Q := (LinearMap.BilinMap.toQuadraticMap κ)
  have hhalf : (1 / 8 : ℝ) • ∑ a : Fin n, cliffordBivectorDiff Q ⁅X, e a⁆ (eDual a) =
      (1 / 2 : ℝ) • ∑ a : Fin n, (1 / 4 : ℝ) • cliffordBivectorDiff Q ⁅X, e a⁆ (eDual a) := by
    rw [← Finset.smul_sum, smul_smul]; norm_num
  change ((1 / 8 : ℝ) • ∑ a : Fin n, cliffordBivectorDiff Q ⁅X, e a⁆ (eDual a)) *
      CliffordAlgebra.ι Q w -
    CliffordAlgebra.ι Q w *
      ((1 / 8 : ℝ) • ∑ a : Fin n, cliffordBivectorDiff Q ⁅X, e a⁆ (eDual a)) =
    CliffordAlgebra.ι Q ⁅X, w⁆
  rw [hhalf, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ← smul_sub,
    Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hterm : ∀ a : Fin n,
      ((1 / 4 : ℝ) • cliffordBivectorDiff Q ⁅X, e a⁆ (eDual a)) * CliffordAlgebra.ι Q w -
        CliffordAlgebra.ι Q w * ((1 / 4 : ℝ) • cliffordBivectorDiff Q ⁅X, e a⁆ (eDual a)) =
        κ (eDual a) w • CliffordAlgebra.ι Q ⁅X, e a⁆ +
          κ (e a) ⁅X, w⁆ • CliffordAlgebra.ι Q (eDual a) := by
    intro a
    rw [bivector_infinitesimal_so κ hsym ⁅X, e a⁆ (eDual a) w, hskew X (e a) w, neg_smul, sub_neg_eq_add]
  simp_rw [hterm, Finset.sum_add_distrib]
  have hS1 : (∑ a : Fin n, κ (eDual a) w • CliffordAlgebra.ι Q ⁅X, e a⁆) =
      CliffordAlgebra.ι Q ⁅X, w⁆ := by
    have hl : (∑ a : Fin n, κ (eDual a) w • CliffordAlgebra.ι Q ⁅X, e a⁆) =
        CliffordAlgebra.ι Q ⁅X, ∑ a : Fin n, κ (eDual a) w • e a⁆ := by
      simp only [lie_sum, lie_smul, map_sum, map_smul]
    rw [hl, hdualL w]
  have hS2 : (∑ a : Fin n, κ (e a) ⁅X, w⁆ • CliffordAlgebra.ι Q (eDual a)) =
      CliffordAlgebra.ι Q ⁅X, w⁆ := by
    have hr : (∑ a : Fin n, κ (e a) ⁅X, w⁆ • CliffordAlgebra.ι Q (eDual a)) =
        CliffordAlgebra.ι Q (∑ a : Fin n, κ (e a) ⁅X, w⁆ • eDual a) := by
      simp only [map_sum, map_smul]
    rw [hr, hdualR ⁅X, w⁆]
  rw [hS1, hS2, ← two_smul ℝ, smul_smul]
  norm_num

/-- Mathlib `_root_.spinGroup Q` conjugation action preserves vectors `LinearMap.range (ι Q)`. -/
theorem spinGroup_conjAct_preserves_range_ι {V : Type*} [AddCommGroup V] [Module ℝ V]
    (Q : QuadraticForm ℝ V) {g : (CliffordAlgebra Q)ˣ}
    (hg : (g : CliffordAlgebra Q) ∈ _root_.spinGroup Q) (m : V) :
    ConjAct.toConjAct g • CliffordAlgebra.ι Q m ∈ LinearMap.range (CliffordAlgebra.ι Q) :=
  _root_.spinGroup.conjAct_smul_ι_mem_range_ι hg m

/-- Mathlib `_root_.spinGroup Q` twisted conjugation preserves `LinearMap.range (ι Q)` and
coincides with untwisted conjugation because `spinGroup` elements are even. -/
theorem spinGroup_involute_preserves_range_ι {V : Type*} [AddCommGroup V] [Module ℝ V]
    (Q : QuadraticForm ℝ V) {g : (CliffordAlgebra Q)ˣ}
    (hg : (g : CliffordAlgebra Q) ∈ _root_.spinGroup Q) (m : V) :
    CliffordAlgebra.involute (Q := Q) (g : CliffordAlgebra Q) * CliffordAlgebra.ι Q m *
        (g⁻¹ : (CliffordAlgebra Q)ˣ) ∈ LinearMap.range (CliffordAlgebra.ι Q) ∧
      CliffordAlgebra.involute (Q := Q) (g : CliffordAlgebra Q) * CliffordAlgebra.ι Q m *
        (g⁻¹ : (CliffordAlgebra Q)ˣ) = ConjAct.toConjAct g • CliffordAlgebra.ι Q m :=
  ⟨_root_.spinGroup.involute_act_ι_mem_range_ι hg m,
   _root_.spinGroup.units_involute_act_eq_conjAct hg m⟩

/-- Cartan orthogonality `κ(k, p) = 0` for any `θ`-invariant bilinear form `κ`
(complementing `KillingKostantCayleySiegelBridge.cartan_killing_kp_orthogonal`). -/
theorem kostantSpin_kp_orthogonal {L : Type*} [AddCommGroup L] [Module ℝ L]
    (κ : L →ₗ[ℝ] L →ₗ[ℝ] ℝ) (θ : L → L)
    (hκ_inv : ∀ u v : L, κ (θ u) (θ v) = κ u v)
    {X Y : L} (hX : θ X = X) (hY : θ Y = -Y) :
    κ X Y = 0 := by
  have h1 : κ X Y = κ (θ X) (θ Y) := (hκ_inv X Y).symm
  rw [hX, hY, map_neg] at h1
  linarith

/-- Cartan projection orthogonality `κ(cartanK θ X, cartanP θ Y) = 0`. -/
theorem cartan_killing_cartanK_cartanP_orthogonal {A : Type*} [Ring A] [Algebra ℝ A]
    (κ : A →ₗ[ℝ] A →ₗ[ℝ] ℝ) (θ : A → A)
    (hθ_idem : ∀ u : A, θ (θ u) = u)
    (hθ_add : ∀ u v : A, θ (u + v) = θ u + θ v)
    (hθ_neg : ∀ u : A, θ (-u) = -θ u)
    (hθ_smul : ∀ (r : ℝ) (u : A), θ (r • u) = r • θ u)
    (hκ_inv : ∀ u v : A, κ (θ u) (θ v) = κ u v) (X Y : A) :
    κ (cartanK θ X) (cartanP θ Y) = 0 := by
  apply kostantSpin_kp_orthogonal κ θ hκ_inv
  · unfold cartanK
    rw [hθ_smul, hθ_add, hθ_idem, add_comm]
  · unfold cartanP
    rw [hθ_smul, sub_eq_add_neg, hθ_add, hθ_neg, hθ_idem, ← smul_neg]
    congr 2
    abel

end UniversalKillingSpin

/-! ## Section 4: Kostant's Cubic Dirac Operator & Parthasarathy–Kostant Square Formula -/

section KostantCubicDirac

/-- Linear Dirac operator `D₀ = ∑_a e_a ⊗ γ_a` over `U ⊗[ℝ] C`
(complementing `KillingKostantCayleySiegelBridge.kostantLinearDirac`). -/
def kostantAlgLinearDirac {U C : Type*} [Ring U] [Ring C] [Algebra ℝ U] [Algebra ℝ C]
    {n : ℕ} (e : Fin n → U) (γ : Fin n → C) : U ⊗[ℝ] C :=
  ∑ a : Fin n, e a ⊗ₜ[ℝ] γ a

/-- Kostant's cubic torsion term `Φ = c • ∑_{a,b,d} f_{abd} (1 ⊗ γ_a γ_b γ_d)`
(complementing `KillingKostantCayleySiegelBridge.kostantCubicTerm`). -/
def kostantAlgCubicTerm {U C : Type*} [Ring U] [Ring C] [Algebra ℝ U] [Algebra ℝ C]
    {n : ℕ} (c : ℝ) (f : Fin n → Fin n → Fin n → ℝ) (γ : Fin n → C) : U ⊗[ℝ] C :=
  c • ∑ a : Fin n, ∑ b : Fin n, ∑ d : Fin n,
    f a b d • ((1 : U) ⊗ₜ[ℝ] (γ a * γ b * γ d))

/-- Kostant's cubic Dirac operator `D_Kostant = D₀ + Φ`
(complementing `KillingKostantCayleySiegelBridge.kostantCubicDirac`). -/
def kostantAlgCubicDirac {U C : Type*} [Ring U] [Ring C] [Algebra ℝ U] [Algebra ℝ C]
    {n : ℕ} (e : Fin n → U) (γ : Fin n → C)
    (c : ℝ) (f : Fin n → Fin n → Fin n → ℝ) : U ⊗[ℝ] C :=
  kostantAlgLinearDirac e γ + kostantAlgCubicTerm c f γ

/-- Exact bridge between `KillingKostantCayleySiegelBridge.kostantCubicDirac` (`-(1/12)` with `γUp`)
and `kostantAlgCubicDirac`: at `η = fun _ => 1`, they coincide at `c = -(1/12)`; at `η = fun _ => -1`
and `e ↦ -e`, they coincide at `c = +(1/12)`. -/
theorem kostantAlgCubicDirac_eq_kkcsb {U C : Type*} [Ring U] [Ring C]
    [Algebra ℝ U] [Algebra ℝ C] {n : ℕ} (e : Fin n → U) (γ : Fin n → C)
    (f : Fin n → Fin n → Fin n → ℝ) :
    InfoGeometry.Canonical.KillingKostantCayleySiegelBridge.kostantCubicDirac
        e γ (fun _ => (1 : ℝ)) f =
      kostantAlgCubicDirac e γ (-(1 / 12 : ℝ)) f ∧
    InfoGeometry.Canonical.KillingKostantCayleySiegelBridge.kostantCubicDirac
        (fun a => -e a) γ (fun _ => (-1 : ℝ)) f =
      kostantAlgCubicDirac e γ (1 / 12 : ℝ) f := by
  refine ⟨?_, ?_⟩
  · simp [InfoGeometry.Canonical.KillingKostantCayleySiegelBridge.kostantCubicDirac,
      InfoGeometry.Canonical.KillingKostantCayleySiegelBridge.kostantLinearDirac,
      InfoGeometry.Canonical.KillingKostantCayleySiegelBridge.kostantCubicTerm,
      InfoGeometry.Canonical.KillingKostantCayleySiegelBridge.γUp,
      kostantAlgCubicDirac, kostantAlgLinearDirac, kostantAlgCubicTerm]
  · unfold InfoGeometry.Canonical.KillingKostantCayleySiegelBridge.kostantCubicDirac
      InfoGeometry.Canonical.KillingKostantCayleySiegelBridge.kostantLinearDirac
      InfoGeometry.Canonical.KillingKostantCayleySiegelBridge.kostantCubicTerm
      InfoGeometry.Canonical.KillingKostantCayleySiegelBridge.γUp
      kostantAlgCubicDirac kostantAlgLinearDirac kostantAlgCubicTerm
    congr 1
    · refine Finset.sum_congr rfl fun a _ => ?_
      simp [inv_neg, TensorProduct.neg_tmul, TensorProduct.tmul_neg]
    · simp only [inv_neg, neg_smul, one_smul, neg_mul, mul_neg, neg_neg,
        TensorProduct.tmul_neg, smul_neg, Finset.sum_neg_distrib]
      simp [inv_one, one_smul]

private lemma tmul_smul_mid {U C : Type*} [Ring U] [Ring C] [Algebra ℝ U] [Algebra ℝ C]
    (u : U) (r : ℝ) (c : C) : u ⊗ₜ[ℝ] (r • c) = r • (u ⊗ₜ[ℝ] c) :=
  TensorProduct.tmul_smul r u c

private lemma tmul_smul_left_eq {U C : Type*} [Ring U] [Ring C] [Algebra ℝ U] [Algebra ℝ C]
    (r : ℝ) (u : U) (c : C) : (r • u) ⊗ₜ[ℝ] c = r • (u ⊗ₜ[ℝ] c) :=
  TensorProduct.smul_tmul' r u c

/-- Square of the linear Dirac operator:
`D₀² = (1/2) ∑_{a,b,d} f_{abd} e_d ⊗ γ_a γ_b - r • ∑_a e_a² ⊗ 1`
under `[e_a, e_b] = ∑_d f_{abd} e_d` and `{γ_a, γ_b} = -(2r) δ_{ab} • 1`. -/
theorem kostantAlgLinearDirac_sq {U C : Type*} [Ring U] [Ring C] [Algebra ℝ U] [Algebra ℝ C]
    {n : ℕ} (e : Fin n → U) (γ : Fin n → C)
    (r : ℝ) (f : Fin n → Fin n → Fin n → ℝ)
    (hCl : ∀ a b : Fin n, γ a * γ b + γ b * γ a = -(2 * r) • (if a = b then (1 : C) else 0))
    (hLie : ∀ a b : Fin n, e a * e b - e b * e a = ∑ d : Fin n, f a b d • e d) :
    kostantAlgLinearDirac e γ * kostantAlgLinearDirac e γ =
      ((1 / 2 : ℝ) • ∑ a : Fin n, ∑ b : Fin n, ∑ d : Fin n,
          f a b d • (e d ⊗ₜ[ℝ] (γ a * γ b))) -
        r • ∑ a : Fin n, (e a * e a) ⊗ₜ[ℝ] (1 : C) := by
  have hsq_expand : kostantAlgLinearDirac e γ * kostantAlgLinearDirac e γ =
      ∑ a : Fin n, ∑ b : Fin n, (e a * e b) ⊗ₜ[ℝ] (γ a * γ b) := by
    unfold kostantAlgLinearDirac
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => Algebra.TensorProduct.tmul_mul_tmul _ _ _ _
  have hsym_swap : (∑ a : Fin n, ∑ b : Fin n, (e a * e b) ⊗ₜ[ℝ] (γ a * γ b)) =
      ∑ a : Fin n, ∑ b : Fin n, (e b * e a) ⊗ₜ[ℝ] (γ b * γ a) :=
    Finset.sum_comm
  have htwo : (2 : ℝ) • (kostantAlgLinearDirac e γ * kostantAlgLinearDirac e γ) =
      (∑ a : Fin n, ∑ b : Fin n,
        ((e a * e b) ⊗ₜ[ℝ] (γ a * γ b) + (e b * e a) ⊗ₜ[ℝ] (γ b * γ a))) := by
    rw [two_smul]
    conv_lhs => lhs; rw [hsq_expand]
    conv_lhs => rhs; rw [hsq_expand, hsym_swap]
    simp only [← Finset.sum_add_distrib]
  have hpair : ∀ a b : Fin n,
      (e a * e b) ⊗ₜ[ℝ] (γ a * γ b) + (e b * e a) ⊗ₜ[ℝ] (γ b * γ a) =
        (∑ d : Fin n, f a b d • (e d ⊗ₜ[ℝ] (γ a * γ b))) -
          (2 * r) • (if a = b then (e b * e a) ⊗ₜ[ℝ] (1 : C) else 0) := by
    intro a b
    have hgb : γ b * γ a = -(2 * r) • (if a = b then (1 : C) else 0) - γ a * γ b :=
      eq_sub_of_add_eq' (hCl a b)
    rw [hgb, TensorProduct.tmul_sub, tmul_smul_mid, sub_eq_add_neg, add_left_comm,
      ← TensorProduct.neg_tmul, ← TensorProduct.add_tmul, ← sub_eq_add_neg, hLie a b,
      TensorProduct.sum_tmul, add_comm, neg_smul, ← sub_eq_add_neg]
    have hif : (e b * e a) ⊗ₜ[ℝ] (if a = b then (1 : C) else 0) =
        if a = b then (e b * e a) ⊗ₜ[ℝ] (1 : C) else 0 := by
      split_ifs <;> simp
    rw [hif]
    have hsum : (∑ d : Fin n, (f a b d • e d) ⊗ₜ[ℝ] (γ a * γ b)) =
        ∑ d : Fin n, f a b d • (e d ⊗ₜ[ℝ] (γ a * γ b)) := by
      refine Finset.sum_congr rfl ?_
      intro d _
      exact tmul_smul_left_eq (f a b d) (e d) (γ a * γ b)
    rw [hsum]
  rw [hsq_expand] at htwo
  have hsum_pair :
      (∑ a : Fin n, ∑ b : Fin n,
        ((e a * e b) ⊗ₜ[ℝ] (γ a * γ b) + (e b * e a) ⊗ₜ[ℝ] (γ b * γ a))) =
      (∑ a : Fin n, ∑ b : Fin n, ∑ d : Fin n, f a b d • (e d ⊗ₜ[ℝ] (γ a * γ b))) -
        (2 * r) • ∑ a : Fin n, (e a * e a) ⊗ₜ[ℝ] (1 : C) := by
    simp_rw [hpair, Finset.sum_sub_distrib]
    congr 1
    simp only [← Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [Finset.sum_ite_eq, Finset.mem_univ]
  rw [hsum_pair] at htwo
  have hhalf := congrArg (fun z : U ⊗[ℝ] C => (1 / 2 : ℝ) • z) htwo
  rw [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul, smul_sub, smul_smul,
    show (1 / 2 : ℝ) * (2 * r) = r by ring, ← hsq_expand] at hhalf
  exact hhalf

/-- Helper: Clifford triple-vector anticommutator `{γ_x, γ_a γ_b γ_d}` when `f_{abd}` is totally
antisymmetric. -/
private lemma clifford_triple_anticomm_eq {C : Type*} [Ring C] [Algebra ℝ C] {n : ℕ}
    (γ : Fin n → C) (r : ℝ)
    (hCl : ∀ a b : Fin n, γ a * γ b + γ b * γ a = -(2 * r) • (if a = b then (1 : C) else 0))
    (x a b d : Fin n) (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) :
    γ x * (γ a * γ b * γ d) + (γ a * γ b * γ d) * γ x =
      (if x = a then -(2 * r) • (γ b * γ d) else 0) +
      (if x = b then -(2 * r) • (γ d * γ a) else 0) +
      (if x = d then -(2 * r) • (γ a * γ b) else 0) := by
  have hanti : ∀ p q : Fin n, p ≠ q → γ p * γ q = - (γ q * γ p) := fun p q hpq =>
    eq_neg_of_add_eq_zero_left (by simpa [hpq] using hCl p q)
  have hsq : ∀ p : Fin n, γ p * γ p = (-r) • (1 : C) := fun p => by
    have hp := hCl p p
    simp only [↓reduceIte, ← two_smul ℝ] at hp
    have h1 := congrArg (fun z : C => (1 / 2 : ℝ) • z) hp
    rw [smul_smul, smul_smul] at h1
    simpa [show (1 / 2 : ℝ) * 2 = 1 by norm_num,
      show (1 / 2 : ℝ) * -(2 * r) = -r by ring] using h1
  by_cases hxa : x = a
  · subst hxa
    have h1 : (γ x * γ b * γ d) * γ x = γ x * γ x * (γ b * γ d) := by
      calc (γ x * γ b * γ d) * γ x
          = γ x * γ b * (γ d * γ x) := by noncomm_ring
        _ = γ x * γ b * (-(γ x * γ d)) := by rw [hanti d x had.symm]
        _ = -(γ x * (γ b * γ x) * γ d) := by noncomm_ring
        _ = -(γ x * (-(γ x * γ b)) * γ d) := by rw [hanti b x hab.symm]
        _ = (γ x * γ x) * (γ b * γ d) := by noncomm_ring
    rw [show γ x * (γ x * γ b * γ d) = (γ x * γ x) * (γ b * γ d) by noncomm_ring, h1, hsq x,
      Algebra.smul_mul_assoc, one_mul, ← two_smul ℝ, smul_smul]
    simp [hab, had, show (2 : ℝ) * (-r) = -(2 * r) by ring]
  · by_cases hxb : x = b
    · subst hxb
      have h1 : γ x * (γ a * γ x * γ d) = -(γ x * γ x * (γ a * γ d)) := by
        calc γ x * (γ a * γ x * γ d)
            = (γ x * γ a) * γ x * γ d := by noncomm_ring
          _ = (-(γ a * γ x)) * γ x * γ d := by rw [hanti x a hxa]
          _ = -(γ a * (γ x * γ x) * γ d) := by noncomm_ring
          _ = -((γ x * γ x) * (γ a * γ d)) := by
                simp [hsq x, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
      have h2 : (γ a * γ x * γ d) * γ x = -(γ x * γ x * (γ a * γ d)) := by
        calc (γ a * γ x * γ d) * γ x
            = γ a * γ x * (γ d * γ x) := by noncomm_ring
          _ = γ a * γ x * (-(γ x * γ d)) := by rw [hanti d x hbd.symm]
          _ = -(γ a * (γ x * γ x) * γ d) := by noncomm_ring
          _ = -((γ x * γ x) * (γ a * γ d)) := by
                simp [hsq x, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
      rw [h1, h2, hanti d a had.symm, hsq x, Algebra.smul_mul_assoc, one_mul,
        neg_smul, neg_neg, ← two_smul ℝ, smul_smul]
      simp [hxa, hbd, show (2 : ℝ) * (-r) = -(2 * r) by ring]
    · by_cases hxd : x = d
      · subst hxd
        have h1 : γ x * (γ a * γ b * γ x) = (γ x * γ x) * (γ a * γ b) := by
          calc γ x * (γ a * γ b * γ x)
              = (γ x * γ a) * γ b * γ x := by noncomm_ring
            _ = (-(γ a * γ x)) * γ b * γ x := by rw [hanti x a hxa]
            _ = -(γ a * (γ x * γ b) * γ x) := by noncomm_ring
            _ = -(γ a * (-(γ b * γ x)) * γ x) := by rw [hanti x b hxb]
            _ = γ a * γ b * (γ x * γ x) := by noncomm_ring
            _ = (γ x * γ x) * (γ a * γ b) := by
                  rw [hsq x, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one, one_mul]
        have h2 : (γ a * γ b * γ x) * γ x = (γ x * γ x) * (γ a * γ b) := by
          rw [mul_assoc, hsq x, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one, one_mul]
        rw [h1, h2, hsq x, Algebra.smul_mul_assoc, one_mul, ← two_smul ℝ, smul_smul]
        simp [hxa, hxb, show (2 : ℝ) * (-r) = -(2 * r) by ring]
      · have hcomm : γ x * (γ a * γ b * γ d) = -(γ a * γ b * γ d * γ x) := by
          calc γ x * (γ a * γ b * γ d)
              = (γ x * γ a) * γ b * γ d := by noncomm_ring
            _ = (-(γ a * γ x)) * γ b * γ d := by rw [hanti x a hxa]
            _ = -(γ a * (γ x * γ b) * γ d) := by noncomm_ring
            _ = -(γ a * (-(γ b * γ x)) * γ d) := by rw [hanti x b hxb]
            _ = γ a * γ b * (γ x * γ d) := by noncomm_ring
            _ = γ a * γ b * (-(γ d * γ x)) := by rw [hanti x d hxd]
            _ = -(γ a * γ b * γ d * γ x) := by noncomm_ring
        rw [hcomm, neg_add_cancel]
        simp [hxa, hxb, hxd]

/-- **General Algebraic Cross-Term Anticommutation:**
For totally antisymmetric structure constants `f`,
`{D₀, Φ} = -(6 * c * r) • ∑_{a,b,d} f_{abd} e_d ⊗ γ_a γ_b`. -/
theorem kostantAlg_linear_cubic_anticomm {U C : Type*} [Ring U] [Ring C] [Algebra ℝ U] [Algebra ℝ C]
    {n : ℕ} (e : Fin n → U) (γ : Fin n → C)
    (c r : ℝ) (f : Fin n → Fin n → Fin n → ℝ)
    (hCl : ∀ a b : Fin n, γ a * γ b + γ b * γ a = -(2 * r) • (if a = b then (1 : C) else 0))
    (hf12 : ∀ a b d : Fin n, f b a d = - f a b d)
    (hf23 : ∀ a b d : Fin n, f a d b = - f a b d) :
    kostantAlgLinearDirac e γ * kostantAlgCubicTerm c f γ +
      kostantAlgCubicTerm c f γ * kostantAlgLinearDirac e γ =
      (-(6 * c * r)) • ∑ a : Fin n, ∑ b : Fin n, ∑ d : Fin n,
        f a b d • (e d ⊗ₜ[ℝ] (γ a * γ b)) := by
  have hf11 : ∀ a d : Fin n, f a a d = 0 := fun a d => by
    have h := hf12 a a d; linarith
  have hf22 : ∀ a b : Fin n, f a b b = 0 := fun a b => by
    have h := hf23 a b b; linarith
  have hf13 : ∀ a b : Fin n, f a b a = 0 := fun a b => by
    linarith [hf12 a b a, hf23 b a a]
  have hfcyc1 : ∀ x b d : Fin n, f b d x = f x b d := fun x b d => by
    linarith [hf23 b d x, hf23 b x d, hf12 b x d, hf12 x b d]
  have hfcyc2 : ∀ x a d : Fin n, f a x d = f x d a := fun x a d => by
    linarith [hf12 a x d, hf12 x a d, hf23 x a d, hf23 x d a]
  have hexpand : kostantAlgLinearDirac e γ * kostantAlgCubicTerm c f γ +
      kostantAlgCubicTerm c f γ * kostantAlgLinearDirac e γ =
      c • ∑ x : Fin n, ∑ a : Fin n, ∑ b : Fin n, ∑ d : Fin n,
        f a b d • (e x ⊗ₜ[ℝ] (γ x * (γ a * γ b * γ d) + (γ a * γ b * γ d) * γ x)) := by
    unfold kostantAlgLinearDirac kostantAlgCubicTerm
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_add]
    congr 1
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_add]
    congr 1
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      mul_one, one_mul, TensorProduct.tmul_add]
  have hterm_zero_or_distinct : ∀ x a b d : Fin n,
      f a b d • (e x ⊗ₜ[ℝ] (γ x * (γ a * γ b * γ d) + (γ a * γ b * γ d) * γ x)) =
      f a b d • (e x ⊗ₜ[ℝ]
        ((if x = a then -(2 * r) • (γ b * γ d) else 0) +
         (if x = b then -(2 * r) • (γ d * γ a) else 0) +
         (if x = d then -(2 * r) • (γ a * γ b) else 0))) := by
    intro x a b d
    by_cases hab : a = b
    · subst hab; simp [hf11]
    · by_cases had : a = d
      · subst had; simp [hf13]
      · by_cases hbd : b = d
        · subst hbd; simp [hf22]
        · rw [clifford_triple_anticomm_eq γ r hCl x a b d hab had hbd]
  rw [hexpand]
  simp_rw [hterm_zero_or_distinct]
  have hsplit : ∀ x a b d : Fin n,
      f a b d • (e x ⊗ₜ[ℝ]
        ((if x = a then -(2 * r) • (γ b * γ d) else 0) +
         (if x = b then -(2 * r) • (γ d * γ a) else 0) +
         (if x = d then -(2 * r) • (γ a * γ b) else 0))) =
      (if x = a then (-(2 * r)) • (f a b d • (e x ⊗ₜ[ℝ] (γ b * γ d))) else 0) +
      (if x = b then (-(2 * r)) • (f a b d • (e x ⊗ₜ[ℝ] (γ d * γ a))) else 0) +
      (if x = d then (-(2 * r)) • (f a b d • (e x ⊗ₜ[ℝ] (γ a * γ b))) else 0) := by
    intro x a b d
    simp only [TensorProduct.tmul_add, smul_add]
    have hmove (q : ℝ) (v : C) :
        f a b d • (e x ⊗ₜ[ℝ] (-(q • v))) =
          -(q • (f a b d • (e x ⊗ₜ[ℝ] v))) := by
      rw [TensorProduct.tmul_neg, smul_neg, tmul_smul_mid]
      exact congrArg Neg.neg (smul_comm _ _ _)
    have hA : f a b d • (e x ⊗ₜ[ℝ] (if x = a then -(2 * r) • (γ b * γ d) else 0)) =
        if x = a then (-(2 * r)) • (f a b d • (e x ⊗ₜ[ℝ] (γ b * γ d))) else 0 := by
      split_ifs
      · simp only [neg_smul]
        exact hmove (2 * r) (γ b * γ d)
      · simp
    have hB : f a b d • (e x ⊗ₜ[ℝ] (if x = b then -(2 * r) • (γ d * γ a) else 0)) =
        if x = b then (-(2 * r)) • (f a b d • (e x ⊗ₜ[ℝ] (γ d * γ a))) else 0 := by
      split_ifs
      · simp only [neg_smul]
        exact hmove (2 * r) (γ d * γ a)
      · simp
    have hD : f a b d • (e x ⊗ₜ[ℝ] (if x = d then -(2 * r) • (γ a * γ b) else 0)) =
        if x = d then (-(2 * r)) • (f a b d • (e x ⊗ₜ[ℝ] (γ a * γ b))) else 0 := by
      split_ifs
      · simp only [neg_smul]
        exact hmove (2 * r) (γ a * γ b)
      · simp
    rw [hA, hB, hD]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hS1 : (∑ x : Fin n, ∑ a : Fin n, ∑ b : Fin n, ∑ d : Fin n,
      (if x = a then (-(2 * r)) • (f a b d • (e x ⊗ₜ[ℝ] (γ b * γ d))) else 0)) =
      (-(2 * r)) • ∑ b : Fin n, ∑ d : Fin n, ∑ x : Fin n, f b d x • (e x ⊗ₜ[ℝ] (γ b * γ d)) := by
    have hs : ∀ x : Fin n, (∑ a : Fin n, ∑ b : Fin n, ∑ d : Fin n,
        (if x = a then (-(2 * r)) • (f a b d • (e x ⊗ₜ[ℝ] (γ b * γ d))) else 0)) =
        ∑ b : Fin n, ∑ d : Fin n, (-(2 * r)) • (f x b d • (e x ⊗ₜ[ℝ] (γ b * γ d))) := by
      intro x
      have hite : ∀ a : Fin n, (∑ b : Fin n, ∑ d : Fin n,
          (if x = a then (-(2 * r)) • (f a b d • (e x ⊗ₜ[ℝ] (γ b * γ d))) else 0)) =
          if x = a then ∑ b : Fin n, ∑ d : Fin n,
            (-(2 * r)) • (f a b d • (e x ⊗ₜ[ℝ] (γ b * γ d))) else 0 := fun a => by
        by_cases h : x = a <;> simp [h]
      simp_rw [hite]
      simp
    simp_rw [hs]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
    simp only [← Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ =>
      Finset.sum_congr rfl fun x _ => by rw [← hfcyc1]
  have hS2 : (∑ x : Fin n, ∑ a : Fin n, ∑ b : Fin n, ∑ d : Fin n,
      (if x = b then (-(2 * r)) • (f a b d • (e x ⊗ₜ[ℝ] (γ d * γ a))) else 0)) =
      (-(2 * r)) • ∑ d : Fin n, ∑ a : Fin n, ∑ x : Fin n, f d a x • (e x ⊗ₜ[ℝ] (γ d * γ a)) := by
    have hs : ∀ x a : Fin n, (∑ b : Fin n, ∑ d : Fin n,
        (if x = b then (-(2 * r)) • (f a b d • (e x ⊗ₜ[ℝ] (γ d * γ a))) else 0)) =
        ∑ d : Fin n, (-(2 * r)) • (f a x d • (e x ⊗ₜ[ℝ] (γ d * γ a))) := by
      intro x a
      have hite : ∀ b : Fin n, (∑ d : Fin n,
          (if x = b then (-(2 * r)) • (f a b d • (e x ⊗ₜ[ℝ] (γ d * γ a))) else 0)) =
          if x = b then ∑ d : Fin n,
            (-(2 * r)) • (f a b d • (e x ⊗ₜ[ℝ] (γ d * γ a))) else 0 := fun b => by
        by_cases h : x = b <;> simp [h]
      simp_rw [hite]
      simp
    simp_rw [hs]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    simp only [← Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun x _ => by rw [hfcyc2, ← hfcyc1]
  have hS3 : (∑ x : Fin n, ∑ a : Fin n, ∑ b : Fin n, ∑ d : Fin n,
      (if x = d then (-(2 * r)) • (f a b d • (e x ⊗ₜ[ℝ] (γ a * γ b))) else 0)) =
      (-(2 * r)) • ∑ a : Fin n, ∑ b : Fin n, ∑ x : Fin n, f a b x • (e x ⊗ₜ[ℝ] (γ a * γ b)) := by
    have hs : ∀ x a b : Fin n, (∑ d : Fin n,
        (if x = d then (-(2 * r)) • (f a b d • (e x ⊗ₜ[ℝ] (γ a * γ b))) else 0)) =
        (-(2 * r)) • (f a b x • (e x ⊗ₜ[ℝ] (γ a * γ b))) := by
      intro x a b; simp
    simp_rw [hs]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
    simp only [← Finset.smul_sum]
  have h3sum : ∀ z : U ⊗[ℝ] C, z + z + z = (3 : ℝ) • z := fun z => by
    rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul]
  rw [hS1, hS2, hS3, ← smul_add, ← smul_add, h3sum, smul_smul, smul_smul]
  congr 1
  ring

/-- **Kostant Cubic Dirac Cross-Term Cancellation Theorem:**
Whenever `12 * c * r = 1` (covering both half-norm `r = 1/2, c = 1/6` and orthonormal `r = 1, c = 1/12`),
`(kostantAlgCubicDirac e γ c f)^2` has zero linear-cubic cross-term:
`D_Kostant² = -(r • ∑_a e_a² ⊗ 1) + Φ²`. -/
theorem kostant_cubic_dirac_crossterm_cancel {U C : Type*} [Ring U] [Ring C]
    [Algebra ℝ U] [Algebra ℝ C] {n : ℕ} (e : Fin n → U) (γ : Fin n → C)
    (c r : ℝ) (f : Fin n → Fin n → Fin n → ℝ)
    (hcr : 12 * c * r = 1)
    (hCl : ∀ a b : Fin n, γ a * γ b + γ b * γ a = -(2 * r) • (if a = b then (1 : C) else 0))
    (hLie : ∀ a b : Fin n, e a * e b - e b * e a = ∑ d : Fin n, f a b d • e d)
    (hf12 : ∀ a b d : Fin n, f b a d = - f a b d)
    (hf23 : ∀ a b d : Fin n, f a d b = - f a b d) :
    kostantAlgCubicDirac e γ c f * kostantAlgCubicDirac e γ c f =
      -(r • ∑ a : Fin n, (e a * e a) ⊗ₜ[ℝ] (1 : C)) +
        kostantAlgCubicTerm c f γ * kostantAlgCubicTerm c f γ := by
  unfold kostantAlgCubicDirac
  rw [add_mul, mul_add, mul_add]
  have hsq := kostantAlgLinearDirac_sq e γ r f hCl hLie
  have hant := kostantAlg_linear_cubic_anticomm e γ c r f hCl hf12 hf23
  have hcoeff : (1 / 2 : ℝ) + (-(6 * c * r)) = 0 := by
    linear_combination -(1 / 2 : ℝ) * hcr
  calc (kostantAlgLinearDirac e γ * kostantAlgLinearDirac e γ +
          kostantAlgLinearDirac e γ * kostantAlgCubicTerm c f γ) +
        (kostantAlgCubicTerm c f γ * kostantAlgLinearDirac e γ +
          kostantAlgCubicTerm c f γ * kostantAlgCubicTerm c f γ)
      = kostantAlgLinearDirac e γ * kostantAlgLinearDirac e γ +
          (kostantAlgLinearDirac e γ * kostantAlgCubicTerm c f γ +
            kostantAlgCubicTerm c f γ * kostantAlgLinearDirac e γ) +
          kostantAlgCubicTerm c f γ * kostantAlgCubicTerm c f γ := by abel
    _ = ((1 / 2 : ℝ) • ∑ a : Fin n, ∑ b : Fin n, ∑ d : Fin n,
            f a b d • (e d ⊗ₜ[ℝ] (γ a * γ b)) -
          r • ∑ a : Fin n, (e a * e a) ⊗ₜ[ℝ] (1 : C)) +
        (-(6 * c * r)) • ∑ a : Fin n, ∑ b : Fin n, ∑ d : Fin n,
            f a b d • (e d ⊗ₜ[ℝ] (γ a * γ b)) +
        kostantAlgCubicTerm c f γ * kostantAlgCubicTerm c f γ := by rw [hsq, hant]
    _ = ((1 / 2 : ℝ) + -(6 * c * r)) •
          (∑ a : Fin n, ∑ b : Fin n, ∑ d : Fin n, f a b d • (e d ⊗ₜ[ℝ] (γ a * γ b))) -
          r • ∑ a : Fin n, (e a * e a) ⊗ₜ[ℝ] (1 : C) +
        kostantAlgCubicTerm c f γ * kostantAlgCubicTerm c f γ := by
        rw [add_smul]; abel
    _ = -(r • ∑ a : Fin n, (e a * e a) ⊗ₜ[ℝ] (1 : C)) +
          kostantAlgCubicTerm c f γ * kostantAlgCubicTerm c f γ := by
        rw [hcoeff, zero_smul, zero_sub]

/-- Specialization to the half-norm Killing Clifford convention
(`{γ_a, γ_b} = -δ_{ab} • 1`, `c = 1/6`, matching `ORIGINAL_REQUEST.md`). -/
theorem kostant_cubic_dirac_half_norm {U C : Type*} [Ring U] [Ring C]
    [Algebra ℝ U] [Algebra ℝ C] {n : ℕ} (e : Fin n → U) (γ : Fin n → C)
    (f : Fin n → Fin n → Fin n → ℝ)
    (hCl : ∀ a b : Fin n, γ a * γ b + γ b * γ a = -(1 : ℝ) • (if a = b then (1 : C) else 0))
    (hLie : ∀ a b : Fin n, e a * e b - e b * e a = ∑ d : Fin n, f a b d • e d)
    (hf12 : ∀ a b d : Fin n, f b a d = - f a b d)
    (hf23 : ∀ a b d : Fin n, f a d b = - f a b d) :
    kostantAlgCubicDirac e γ (1 / 6 : ℝ) f * kostantAlgCubicDirac e γ (1 / 6 : ℝ) f =
      -((1 / 2 : ℝ) • ∑ a : Fin n, (e a * e a) ⊗ₜ[ℝ] (1 : C)) +
        kostantAlgCubicTerm (1 / 6 : ℝ) f γ * kostantAlgCubicTerm (1 / 6 : ℝ) f γ := by
  apply kostant_cubic_dirac_crossterm_cancel e γ (1 / 6) (1 / 2) f (by norm_num) _ hLie hf12 hf23
  intro a b
  simpa [show (2 : ℝ) * (1 / 2) = 1 by norm_num] using hCl a b

/-- Specialization to the orthonormal Clifford convention (`{γ_a, γ_b} = -2 δ_{ab} • 1`, `c = 1/12`). -/
theorem kostant_cubic_dirac_orthonormal {U C : Type*} [Ring U] [Ring C]
    [Algebra ℝ U] [Algebra ℝ C] {n : ℕ} (e : Fin n → U) (γ : Fin n → C)
    (f : Fin n → Fin n → Fin n → ℝ)
    (hCl : ∀ a b : Fin n, γ a * γ b + γ b * γ a = -(2 : ℝ) • (if a = b then (1 : C) else 0))
    (hLie : ∀ a b : Fin n, e a * e b - e b * e a = ∑ d : Fin n, f a b d • e d)
    (hf12 : ∀ a b d : Fin n, f b a d = - f a b d)
    (hf23 : ∀ a b d : Fin n, f a d b = - f a b d) :
    kostantAlgCubicDirac e γ (1 / 12 : ℝ) f * kostantAlgCubicDirac e γ (1 / 12 : ℝ) f =
      -(∑ a : Fin n, (e a * e a) ⊗ₜ[ℝ] (1 : C)) +
        kostantAlgCubicTerm (1 / 12 : ℝ) f γ * kostantAlgCubicTerm (1 / 12 : ℝ) f γ := by
  simpa [one_smul] using
    kostant_cubic_dirac_crossterm_cancel e γ (1 / 12) 1 f (by norm_num)
      (by simpa using hCl) hLie hf12 hf23

/-- Levi-Civita totally antisymmetric tensor `ε_{abc}` on `Fin 3`. -/
def eps3 (a b d : Fin 3) : ℝ :=
  if (a = 0 ∧ b = 1 ∧ d = 2) ∨ (a = 1 ∧ b = 2 ∧ d = 0) ∨ (a = 2 ∧ b = 0 ∧ d = 1) then 1
  else if (a = 1 ∧ b = 0 ∧ d = 2) ∨ (a = 0 ∧ b = 2 ∧ d = 1) ∨ (a = 2 ∧ b = 1 ∧ d = 0) then -1
  else 0

theorem eps3_antisymm12 (a b d : Fin 3) : eps3 b a d = - eps3 a b d := by
  fin_cases a <;> fin_cases b <;> fin_cases d <;> simp [eps3]

theorem eps3_antisymm23 (a b d : Fin 3) : eps3 a d b = - eps3 a b d := by
  fin_cases a <;> fin_cases b <;> fin_cases d <;> simp [eps3]

private lemma su2_cubic_term_sq {U C : Type*} [Ring U] [Ring C] [Algebra ℝ U] [Algebra ℝ C]
    (γ : Fin 3 → C) (c r : ℝ)
    (hCl : ∀ a b : Fin 3, γ a * γ b + γ b * γ a = -(2 * r) • (if a = b then (1 : C) else 0)) :
    kostantAlgCubicTerm (U := U) c eps3 γ * kostantAlgCubicTerm (U := U) c eps3 γ =
      ((36 * c ^ 2 * r ^ 3) : ℝ) • ((1 : U) ⊗ₜ[ℝ] (1 : C)) := by
  have hanti : ∀ p q : Fin 3, p ≠ q → γ p * γ q = -(γ q * γ p) := fun p q hpq =>
    eq_neg_of_add_eq_zero_left (by simpa [hpq] using hCl p q)
  have hsq : ∀ p : Fin 3, γ p * γ p = (-r) • (1 : C) := fun p => by
    have hp := hCl p p
    simp only [↓reduceIte, ← two_smul ℝ] at hp
    have h1 := congrArg (fun z : C => (1 / 2 : ℝ) • z) hp
    rw [smul_smul, smul_smul] at h1
    simpa [show (1 / 2 : ℝ) * 2 = 1 by norm_num,
      show (1 / 2 : ℝ) * -(2 * r) = -r by ring] using h1
  have hsum6 : (∑ a : Fin 3, ∑ b : Fin 3, ∑ d : Fin 3,
      eps3 a b d • ((1 : U) ⊗ₜ[ℝ] (γ a * γ b * γ d))) =
      (6 : ℝ) • ((1 : U) ⊗ₜ[ℝ] (γ 0 * γ 1 * γ 2)) := by
    simp only [Fin.sum_univ_three, eps3]
    norm_num
    have h120 : γ 1 * γ 2 * γ 0 = γ 0 * γ 1 * γ 2 := by
      calc γ 1 * γ 2 * γ 0 = γ 1 * (γ 2 * γ 0) := by noncomm_ring
        _ = γ 1 * (-(γ 0 * γ 2)) := by rw [hanti 2 0 (by decide)]
        _ = -((γ 1 * γ 0) * γ 2) := by noncomm_ring
        _ = -((-(γ 0 * γ 1)) * γ 2) := by rw [hanti 1 0 (by decide)]
        _ = γ 0 * γ 1 * γ 2 := by noncomm_ring
    have h201 : γ 2 * γ 0 * γ 1 = γ 0 * γ 1 * γ 2 := by
      calc γ 2 * γ 0 * γ 1 = (γ 2 * γ 0) * γ 1 := rfl
        _ = -(γ 0 * γ 2) * γ 1 := by rw [hanti 2 0 (by decide)]
        _ = -(γ 0 * (γ 2 * γ 1)) := by noncomm_ring
        _ = -(γ 0 * (-(γ 1 * γ 2))) := by rw [hanti 2 1 (by decide)]
        _ = γ 0 * γ 1 * γ 2 := by noncomm_ring
    have h021 : γ 0 * γ 2 * γ 1 = -(γ 0 * γ 1 * γ 2) := by
      rw [mul_assoc, hanti 2 1 (by decide)]; noncomm_ring
    have h102 : γ 1 * γ 0 * γ 2 = -(γ 0 * γ 1 * γ 2) := by
      rw [hanti 1 0 (by decide)]; noncomm_ring
    have h210 : γ 2 * γ 1 * γ 0 = -(γ 0 * γ 1 * γ 2) := by
      calc γ 2 * γ 1 * γ 0 = -(γ 1 * γ 2) * γ 0 := by rw [hanti 2 1 (by decide)]
        _ = -(γ 1 * γ 2 * γ 0) := by noncomm_ring
        _ = -(γ 0 * γ 1 * γ 2) := by rw [h120]
    rw [h120, h201, h021, h102, h210]
    simp only [TensorProduct.tmul_neg, neg_neg]
    have h6 : ∀ z : U ⊗[ℝ] C,
        z + z + (z + z) + (z + z) = (6 : ℝ) • z := fun z => by
      module
    exact h6 _
  have hvol_sq : (γ 0 * γ 1 * γ 2) * (γ 0 * γ 1 * γ 2) = (r ^ 3) • (1 : C) := by
    calc (γ 0 * γ 1 * γ 2) * (γ 0 * γ 1 * γ 2)
        = γ 0 * γ 1 * (γ 2 * γ 0) * γ 1 * γ 2 := by noncomm_ring
      _ = γ 0 * γ 1 * (-(γ 0 * γ 2)) * γ 1 * γ 2 := by rw [hanti 2 0 (by decide)]
      _ = -(γ 0 * (γ 1 * γ 0) * (γ 2 * γ 1) * γ 2) := by noncomm_ring
      _ = -(γ 0 * (-(γ 0 * γ 1)) * (-(γ 1 * γ 2)) * γ 2) := by
          rw [hanti 1 0 (by decide), hanti 2 1 (by decide)]
      _ = -((γ 0 * γ 0) * (γ 1 * γ 1) * (γ 2 * γ 2)) := by noncomm_ring
      _ = -(((-r) • (1 : C)) * ((-r) • (1 : C)) * ((-r) • (1 : C))) := by
          rw [hsq 0, hsq 1, hsq 2]
      _ = (r ^ 3) • (1 : C) := by
          simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, mul_one, smul_smul, ← neg_smul]
          congr 1; ring
  unfold kostantAlgCubicTerm
  rw [hsum6, smul_smul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, hvol_sq, tmul_smul_mid, smul_smul, smul_smul]
  congr 1
  ring

/-- **Closed-form Kostant Square on `su(2)` (orthonormal `γ_a² = -1`, `c = 1/12`):**
`D_Kostant² = (- ∑ e_a² + 1/4) ⊗ 1` (yielding `(j + 1/2)²` in spin-`j`). -/
theorem kostant_su2_orthonormal_sq {U C : Type*} [Ring U] [Ring C] [Algebra ℝ U] [Algebra ℝ C]
    (e : Fin 3 → U) (γ : Fin 3 → C)
    (hCl : ∀ a b : Fin 3, γ a * γ b + γ b * γ a = -(2 : ℝ) • (if a = b then (1 : C) else 0))
    (hLie : ∀ a b : Fin 3, e a * e b - e b * e a = ∑ d : Fin 3, eps3 a b d • e d) :
    kostantAlgCubicDirac e γ (1 / 12 : ℝ) eps3 * kostantAlgCubicDirac e γ (1 / 12 : ℝ) eps3 =
      (-(∑ a : Fin 3, e a * e a) + (1 / 4 : ℝ) • (1 : U)) ⊗ₜ[ℝ] (1 : C) := by
  rw [kostant_cubic_dirac_orthonormal e γ eps3 hCl hLie eps3_antisymm12 eps3_antisymm23,
    su2_cubic_term_sq γ (1 / 12) 1 (by simpa using hCl)]
  rw [TensorProduct.add_tmul, TensorProduct.neg_tmul, TensorProduct.sum_tmul, tmul_smul_left_eq]
  congr 2
  norm_num

/-- **Closed-form Kostant Square on `su(2)` (half-norm `γ_a² = -(1/2) • 1`, `c = 1/6`):**
`D_Kostant² = (-(1/2) ∑ e_a² + 1/8) ⊗ 1`. -/
theorem kostant_su2_halfnorm_sq {U C : Type*} [Ring U] [Ring C] [Algebra ℝ U] [Algebra ℝ C]
    (e : Fin 3 → U) (γ : Fin 3 → C)
    (hCl : ∀ a b : Fin 3, γ a * γ b + γ b * γ a = -(1 : ℝ) • (if a = b then (1 : C) else 0))
    (hLie : ∀ a b : Fin 3, e a * e b - e b * e a = ∑ d : Fin 3, eps3 a b d • e d) :
    kostantAlgCubicDirac e γ (1 / 6 : ℝ) eps3 * kostantAlgCubicDirac e γ (1 / 6 : ℝ) eps3 =
      (-((1 / 2 : ℝ) • ∑ a : Fin 3, e a * e a) + (1 / 8 : ℝ) • (1 : U)) ⊗ₜ[ℝ] (1 : C) := by
  rw [kostant_cubic_dirac_half_norm e γ eps3 hCl hLie eps3_antisymm12 eps3_antisymm23,
    su2_cubic_term_sq γ (1 / 6) (1 / 2) (by
      intro a b; simpa [show (2 : ℝ) * (1 / 2) = 1 by norm_num] using hCl a b)]
  rw [TensorProduct.add_tmul, TensorProduct.neg_tmul, tmul_smul_left_eq, TensorProduct.sum_tmul,
    tmul_smul_left_eq]
  congr 2
  norm_num

/-- **Closed-form Parthasarathy–Kostant Square for the Symmetric Pair `(sl(2, ℝ), so(2))`:**
With `e₁, e₂ ∈ p` satisfying `[e₁, e₂] = e_K`, Clifford generators `γ₁² = γ₂² = 1, {γ₁, γ₂} = 0`
(split `+` signature on `p`), spin-adjoint generator `σ_K = (1/2) • (γ₁ γ₂)` satisfying
`[σ_K, γ₁] = -γ₂`, `[σ_K, γ₂] = γ₁`, and diagonal `k`-Casimir `Δ(C_k) = -(e_K ⊗ 1 + 1 ⊗ σ_K)²`:
`D_p² = C_g ⊗ 1 - Δ(C_k) + (1/4) • (1 ⊗ 1)`, where `1/4 = (casimirEigenvalue (1/2)).re`. -/
theorem sl2_symmetric_pair_kostant_sq {U C : Type*} [Ring U] [Ring C] [Algebra ℝ U] [Algebra ℝ C]
    (e1 e2 eK : U) (γ1 γ2 : C)
    (hLie : e1 * e2 - e2 * e1 = eK)
    (hγ1 : γ1 * γ1 = 1) (hγ2 : γ2 * γ2 = 1) (hγ12 : γ1 * γ2 + γ2 * γ1 = 0) :
    let Dp : U ⊗[ℝ] C := e1 ⊗ₜ[ℝ] γ1 + e2 ⊗ₜ[ℝ] γ2
    let σK : C := (1 / 2 : ℝ) • (γ1 * γ2)
    let diagEK : U ⊗[ℝ] C := eK ⊗ₜ[ℝ] (1 : C) + (1 : U) ⊗ₜ[ℝ] σK
    let casimirG : U := e1 * e1 + e2 * e2 - eK * eK
    let diagCasimirK : U ⊗[ℝ] C := -(diagEK * diagEK)
    (σK * γ1 - γ1 * σK = -γ2) ∧
    (σK * γ2 - γ2 * σK = γ1) ∧
    Dp * Dp = casimirG ⊗ₜ[ℝ] (1 : C) - diagCasimirK +
      ((InfoGeometry.Physics.HarishChandraCasimir.casimirEigenvalue (1 / 2 : ℂ)).re) •
        ((1 : U) ⊗ₜ[ℝ] (1 : C)) := by
  intro Dp σK diagEK casimirG diagCasimirK
  have hanti : γ2 * γ1 = -(γ1 * γ2) := eq_neg_of_add_eq_zero_right hγ12
  have hσ1 : σK * γ1 - γ1 * σK = -γ2 := by
    dsimp [σK]
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ← smul_sub]
    have hcomm : (γ1 * γ2) * γ1 - γ1 * (γ1 * γ2) = -(2 : ℝ) • γ2 := by
      calc γ1 * γ2 * γ1 - γ1 * (γ1 * γ2)
          = γ1 * (-(γ1 * γ2)) - (γ1 * γ1) * γ2 := by rw [← mul_assoc, mul_assoc γ1, hanti]
        _ = -((γ1 * γ1) * γ2) - (γ1 * γ1) * γ2 := by noncomm_ring
        _ = -(2 : ℝ) • γ2 := by
            rw [hγ1, one_mul, neg_smul, two_smul]; abel
    rw [hcomm, smul_smul]
    norm_num
  have hσ2 : σK * γ2 - γ2 * σK = γ1 := by
    dsimp [σK]
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ← smul_sub]
    have hcomm : (γ1 * γ2) * γ2 - γ2 * (γ1 * γ2) = (2 : ℝ) • γ1 := by
      calc γ1 * γ2 * γ2 - γ2 * (γ1 * γ2)
          = γ1 * (γ2 * γ2) - (-(γ1 * γ2)) * γ2 := by rw [mul_assoc, ← mul_assoc γ2, hanti]
        _ = γ1 * (γ2 * γ2) + γ1 * (γ2 * γ2) := by noncomm_ring
        _ = (2 : ℝ) • γ1 := by rw [hγ2, mul_one, two_smul]
    rw [hcomm, smul_smul]
    norm_num
  refine ⟨hσ1, hσ2, ?_⟩
  have hσ_sq : σK * σK = -(1 / 4 : ℝ) • (1 : C) := by
    dsimp [σK]
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
    have h12sq : (γ1 * γ2) * (γ1 * γ2) = -1 := by
      calc γ1 * γ2 * (γ1 * γ2) = γ1 * (γ2 * γ1) * γ2 := by noncomm_ring
        _ = γ1 * (-(γ1 * γ2)) * γ2 := by rw [hanti]
        _ = -((γ1 * γ1) * (γ2 * γ2)) := by noncomm_ring
        _ = -1 := by rw [hγ1, hγ2, one_mul]
    rw [h12sq, smul_neg, ← neg_smul]
    congr 1; norm_num
  have hDp_sq : Dp * Dp =
      (e1 * e1 + e2 * e2) ⊗ₜ[ℝ] (1 : C) + (2 : ℝ) • (eK ⊗ₜ[ℝ] σK) := by
    dsimp [Dp]
    rw [add_mul, mul_add, mul_add,
      Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      hγ1, hγ2, hanti]
    have hcross : (e1 * e2) ⊗ₜ[ℝ] (γ1 * γ2) + -((e2 * e1) ⊗ₜ[ℝ] (γ1 * γ2)) =
        (2 : ℝ) • (eK ⊗ₜ[ℝ] σK) := by
      rw [← sub_eq_add_neg, ← TensorProduct.sub_tmul, hLie]
      dsimp [σK]
      rw [tmul_smul_mid, smul_smul]
      norm_num
    rw [TensorProduct.add_tmul, ← hcross]
    have hneg : (e2 * e1) ⊗ₜ[ℝ] (-(γ1 * γ2)) =
        -((e2 * e1) ⊗ₜ[ℝ] (γ1 * γ2)) := by
      rw [TensorProduct.tmul_neg]
    rw [hneg]
    abel
  have hdiag_sq : diagCasimirK =
      -(eK * eK) ⊗ₜ[ℝ] (1 : C) - (2 : ℝ) • (eK ⊗ₜ[ℝ] σK) +
        (1 / 4 : ℝ) • ((1 : U) ⊗ₜ[ℝ] (1 : C)) := by
    dsimp [diagCasimirK, diagEK]
    rw [add_mul, mul_add, mul_add,
      Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul]
    simp only [mul_one, one_mul, hσ_sq, tmul_smul_mid]
    have h2 : eK ⊗ₜ[ℝ] σK + eK ⊗ₜ[ℝ] σK = (2 : ℝ) • (eK ⊗ₜ[ℝ] σK) := (two_smul ℝ _).symm
    calc -((eK * eK) ⊗ₜ[ℝ] 1 + eK ⊗ₜ[ℝ] σK +
            (eK ⊗ₜ[ℝ] σK + (-(1 / 4 : ℝ)) • ((1 : U) ⊗ₜ[ℝ] (1 : C))))
        = -(eK * eK) ⊗ₜ[ℝ] 1 - (eK ⊗ₜ[ℝ] σK + eK ⊗ₜ[ℝ] σK) +
            (1 / 4 : ℝ) • ((1 : U) ⊗ₜ[ℝ] (1 : C)) := by
          simp only [neg_add, neg_smul, neg_neg]
          abel
      _ = -(eK * eK) ⊗ₜ[ℝ] (1 : C) - (2 : ℝ) • (eK ⊗ₜ[ℝ] σK) +
            (1 / 4 : ℝ) • ((1 : U) ⊗ₜ[ℝ] (1 : C)) := by rw [h2]
  have hcas : ((InfoGeometry.Physics.HarishChandraCasimir.casimirEigenvalue (1 / 2 : ℂ)).re) =
      (1 / 4 : ℝ) := by
    simp [InfoGeometry.Physics.HarishChandraCasimir.casimirEigenvalue]; norm_num
  rw [hDp_sq, hdiag_sq, hcas]
  dsimp [casimirG]
  simp only [sub_eq_add_neg, TensorProduct.add_tmul, TensorProduct.neg_tmul]
  abel

/-- Concrete matrix realization of the `(sl(2, ℝ), so(2))` symmetric-pair Kostant identity
with `e₁ = (1/2) sl2H`, `e₂ = (1/2) sl2E`, `e_K = (1/2) sl2K`, `γ₁ = sl2H`, `γ₂ = sl2E`:
`C_g = (3/4) • 1` (`sl2_casimir_matrix_eq`), `D_p² = 1 ⊗ 1 - Δ(C_k)`, and omitting `σ_K`
from `Δ(C_k)` leaves a non-zero cross-term `2 (e_K ⊗ σ_K) - (1/4) (1 ⊗ 1) ≠ 0`. -/
theorem sl2_symmetric_pair_concrete_bridge :
    let e1 : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • sl2H
    let e2 : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • sl2E
    let eK : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • sl2K
    let Dp : Matrix (Fin 2) (Fin 2) ℝ ⊗[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
      e1 ⊗ₜ[ℝ] sl2H + e2 ⊗ₜ[ℝ] sl2E
    let σK : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • (sl2H * sl2E)
    let diagCasimirK := -((eK ⊗ₜ[ℝ] (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        (1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₜ[ℝ] σK) *
      (eK ⊗ₜ[ℝ] (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        (1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₜ[ℝ] σK))
    let bareCasimirK := -(eK * eK) ⊗ₜ[ℝ] (1 : Matrix (Fin 2) (Fin 2) ℝ)
    (e1 * e2 - e2 * e1 = eK) ∧
    (Dp * Dp = (1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₜ[ℝ] (1 : Matrix (Fin 2) (Fin 2) ℝ) -
      diagCasimirK) ∧
    (Dp * Dp ≠ (e1 * e1 + e2 * e2 - eK * eK) ⊗ₜ[ℝ] (1 : Matrix (Fin 2) (Fin 2) ℝ) -
      bareCasimirK + (1 / 4 : ℝ) • ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₜ[ℝ]
        (1 : Matrix (Fin 2) (Fin 2) ℝ))) := by
  intro e1 e2 eK Dp σK diagCasimirK bareCasimirK
  have hLie : e1 * e2 - e2 * e1 = eK := by
    dsimp [e1, e2, eK]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [sl2H, sl2E, sl2K, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hγ1 : sl2H * sl2H = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [sl2H, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hγ2 : sl2E * sl2E = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [sl2E, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hγ12 : sl2H * sl2E + sl2E * sl2H = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [sl2H, sl2E, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hCas : e1 * e1 + e2 * e2 - eK * eK =
      (3 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    dsimp [e1, e2, eK]
    have hsm : (1 / 2 : ℝ) • sl2H * ((1 / 2 : ℝ) • sl2H) +
        (1 / 2 : ℝ) • sl2E * ((1 / 2 : ℝ) • sl2E) -
        (1 / 2 : ℝ) • sl2K * ((1 / 2 : ℝ) • sl2K) =
        (1 / 4 : ℝ) • (sl2H * sl2H + sl2E * sl2E - sl2K * sl2K) := by
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_add, smul_sub]
      norm_num
    rw [hsm]
    exact (sl2_casimir_matrix_eq).1
  have hsq := (sl2_symmetric_pair_kostant_sq e1 e2 eK sl2H sl2E hLie hγ1 hγ2 hγ12).2.2
  have hcas_re : (InfoGeometry.Physics.HarishChandraCasimir.casimirEigenvalue (1 / 2 : ℂ)).re =
      (1 / 4 : ℝ) := by
    simp [InfoGeometry.Physics.HarishChandraCasimir.casimirEigenvalue]; norm_num
  rw [hcas_re, hCas] at hsq
  refine ⟨hLie, ?_, ?_⟩
  · have h1 : (3 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₜ[ℝ]
        (1 : Matrix (Fin 2) (Fin 2) ℝ) - diagCasimirK +
        (1 / 4 : ℝ) • ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₜ[ℝ]
          (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
        (1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₜ[ℝ] (1 : Matrix (Fin 2) (Fin 2) ℝ) - diagCasimirK := by
      have hadd : (3 / 4 : ℝ) • ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₜ[ℝ]
            (1 : Matrix (Fin 2) (Fin 2) ℝ)) +
          (1 / 4 : ℝ) • ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₜ[ℝ]
            (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
          (1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₜ[ℝ] (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        rw [← add_smul]; norm_num
      calc (3 / 4 : ℝ) • ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₜ[ℝ]
              (1 : Matrix (Fin 2) (Fin 2) ℝ)) - diagCasimirK +
            (1 / 4 : ℝ) • ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₜ[ℝ]
              (1 : Matrix (Fin 2) (Fin 2) ℝ))
          = ((3 / 4 : ℝ) • ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₜ[ℝ]
              (1 : Matrix (Fin 2) (Fin 2) ℝ)) +
            (1 / 4 : ℝ) • ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₜ[ℝ]
              (1 : Matrix (Fin 2) (Fin 2) ℝ))) - diagCasimirK := by abel
        _ = (1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₜ[ℝ] (1 : Matrix (Fin 2) (Fin 2) ℝ) - diagCasimirK := by
            rw [hadd]
    exact hsq.trans h1
  · intro hbad
    rw [hCas] at hbad
    have hdiff := hsq.symm.trans hbad
    let f : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] ℝ :=
      { toFun := fun A =>
          { toFun := fun B => A 0 1 * B 0 1
            map_add' := fun B₁ B₂ => by simp [mul_add]
            map_smul' := fun r B => by simp; ring }
        map_add' := fun A₁ A₂ => by ext B; simp [add_mul]
        map_smul' := fun r A => by ext B; simp; ring }
    have heval := congrArg (TensorProduct.lift f) hdiff
    have heK01 : eK 0 1 = 1 / 2 := by simp [eK, sl2K]
    have hσ01 : σK 0 1 = 1 / 2 := by
      simp [σK, sl2H, sl2E, Matrix.mul_apply, Fin.sum_univ_two]
    have heK2 : eK * eK = -(1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      dsimp [eK]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [sl2K, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    have hone01 : (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 := rfl
    have hL : TensorProduct.lift f
        ((3 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₜ[ℝ]
          (1 : Matrix (Fin 2) (Fin 2) ℝ) - diagCasimirK +
          (1 / 4 : ℝ) • ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₜ[ℝ]
            (1 : Matrix (Fin 2) (Fin 2) ℝ))) = 1 / 2 := by
      dsimp [diagCasimirK]
      simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
        map_add, map_sub, map_neg, map_smul, TensorProduct.lift.tmul, f, LinearMap.coe_mk,
        AddHom.coe_mk, hone01, zero_mul, mul_zero, smul_eq_mul, heK01, hσ01]
      <;> norm_num
    have hR : TensorProduct.lift f
        ((3 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₜ[ℝ]
          (1 : Matrix (Fin 2) (Fin 2) ℝ) - bareCasimirK +
          (1 / 4 : ℝ) • ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₜ[ℝ]
            (1 : Matrix (Fin 2) (Fin 2) ℝ))) = 0 := by
      dsimp [bareCasimirK]
      rw [heK2]
      simp only [map_add, map_sub, map_neg, map_smul, TensorProduct.lift.tmul, f, LinearMap.coe_mk,
        AddHom.coe_mk, hone01, zero_mul, mul_zero, smul_eq_mul]
      norm_num
    rw [tmul_smul_left_eq, hL, hR] at heval
    norm_num at heval

end KostantCubicDirac

/-! ## Section 5: OpenGauss T16 Closed Non-Commutativity Witness -/

section NonCommWitness

private def m2RA : Matrix (Fin 2) (Fin 2) ℝ := sl2H
private def m2RB : Matrix (Fin 2) (Fin 2) ℝ := sl2E
private def m3RA : Matrix (Fin 3) (Fin 3) ℝ := sl2ToSo21 sl2H
private def m3RB : Matrix (Fin 3) (Fin 3) ℝ := sl2ToSo21 sl2E
private def m4RA : Matrix (Fin 4) (Fin 4) ℝ := Matrix.single 0 1 1
private def m4RB : Matrix (Fin 4) (Fin 4) ℝ := Matrix.single 1 0 1
private def m6RA : Matrix (Fin 6) (Fin 6) ℝ := Matrix.single 0 1 1
private def m6RB : Matrix (Fin 6) (Fin 6) ℝ := Matrix.single 1 0 1
private def m2CA : Matrix (Fin 2) (Fin 2) ℂ := sl2CGen 0
private def m2CB : Matrix (Fin 2) (Fin 2) ℂ := sl2CGen 1
private def m4CA : Matrix (Fin 4) (Fin 4) ℂ := Matrix.single 0 1 1
private def m4CB : Matrix (Fin 4) (Fin 4) ℂ := Matrix.single 1 0 1

/-- **OpenGauss T16 Closed Non-Commutativity Witness on `Mat₂(ℝ) ⊗[ℝ] Mat₂(ℝ)`:**
`(sl2H ⊗ₜ 1) * (sl2E ⊗ₜ 1) ≠ (sl2E ⊗ₜ 1) * (sl2H ⊗ₜ 1)`. -/
theorem kostant_tensor_noncomm_witness :
    ((sl2H ⊗ₜ[ℝ] (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
      (sl2E ⊗ₜ[ℝ] (1 : Matrix (Fin 2) (Fin 2) ℝ))) ≠
    ((sl2E ⊗ₜ[ℝ] (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
      (sl2H ⊗ₜ[ℝ] (1 : Matrix (Fin 2) (Fin 2) ℝ))) := by
  intro h
  let f : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun A =>
        { toFun := fun B => A 0 1 * B 0 0
          map_add' := fun B₁ B₂ => by simp [mul_add]
          map_smul' := fun r B => by simp [mul_left_comm] }
      map_add' := fun A₁ A₂ => by ext B; simp [add_mul]
      map_smul' := fun r A => by ext B; simp [mul_assoc] }
  have heval := congrArg (TensorProduct.lift f) h
  rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
    TensorProduct.lift.tmul, TensorProduct.lift.tmul] at heval
  simp [f, sl2H, sl2E, Matrix.mul_apply, Fin.sum_univ_two] at heval
  norm_num at heval

/-- Closed T16 witness on `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem mat2R_noncomm_witness : m2RA * m2RB ≠ m2RB * m2RA :=
  sl2_noncomm_witness

/-- Closed T16 witness on `Matrix (Fin 3) (Fin 3) ℝ` (`so(2, 1)`). -/
theorem m3R_noncomm_witness : m3RA * m3RB ≠ m3RB * m3RA := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [m3RA, m3RB, sl2ToSo21, sl2H, sl2E, Matrix.mul_apply, Fin.sum_univ_three] at h01

/-- Closed T16 witness on `Matrix (Fin 4) (Fin 4) ℝ` (`sp(4, ℝ)` / `sl(4, ℝ)`). -/
theorem m4R_noncomm_witness : m4RA * m4RB ≠ m4RB * m4RA := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp [m4RA, m4RB, Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_four] at h00

/-- Closed T16 witness on `Matrix (Fin 6) (Fin 6) ℝ` (`so(3, 3)` / `so(4, 2)`). -/
theorem mat6R_noncomm_witness : m6RA * m6RB ≠ m6RB * m6RA := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp [m6RA, m6RB, Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_six] at h00

/-- Closed T16 witness on `Matrix (Fin 2) (Fin 2) ℂ` (`sl(2, ℂ)`). -/
theorem mat2C_noncomm_witness : m2CA * m2CB ≠ m2CB * m2CA := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp [m2CA, m2CB, sl2CGen, Matrix.mul_apply, Fin.sum_univ_two] at h00
  have him := congrArg Complex.im h00
  simp at him
  norm_num at him

/-- Closed T16 witness on `Matrix (Fin 4) (Fin 4) ℂ` (`su(2, 2)`). -/
theorem m4C_noncomm_witness : m4CA * m4CB ≠ m4CB * m4CA := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp [m4CA, m4CB, Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_four] at h00

end NonCommWitness

end InfoGeometry.Canonical.KillingKostantCubicDiracSpinBridge
