/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Tactic
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.ExteriorPower.WedgePairing
import InfoGeometry.Algebra.CuntzN
import InfoGeometry.Topology.CuntzCantorSpectralTriple
import InfoGeometry.Algebra
import InfoGeometry.Algebra.CuntzComplexStarBinaryGaugeDegreeZero
import InfoGeometry.Algebra.CuntzComplexStarBinaryCoreMatrixUnits
import InfoGeometry.OperatorAlgebra.CantorBernoulliComplexStarFiniteStageBridge
import InfoGeometry.OperatorAlgebra.CantorBernoulliBitWordStarInductiveSystemBridge
import InfoGeometry.OperatorAlgebra.CantorBernoulliFiniteMatrixStageTransportBridge
import InfoGeometry.OperatorAlgebra.CuntzComplexStarFiniteStageHom
import InfoGeometry.OperatorAlgebra.CuntzComplexStarFiniteStageCompatibility
import InfoGeometry.OperatorAlgebra.CuntzComplexStarColimitEmbedding
import InfoGeometry.Algebra.DirectLimitSuperClosureLemmas
import InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare
import InfoGeometry.Canonical.UnifiedCausalPosetSynthesis
import InfoGeometry.Algebra.BrauerWallPeriodicity
import InfoGeometry.Clifford.SplitClifford55ExteriorSpinor
import InfoGeometry.Clifford.SplitClifford55ProjectivePureSpinor
import InfoGeometry.Clifford.SplitClifford55PureSpinorGrassmannianBridge

/-!
# Constructive Split Clifford / CAR Tower in $\mathcal{O}_2$ & Bott Mod-8 / Hurwitz–Bott Intersection at $\mathrm{Cl}(5,5)$

This module formalizes Construction 3 together with the Bott mod-8 / Hurwitz–Bott /
$n \equiv 1 \pmod 4$ para-Kähler spinor-slot bridge:

1. **$\mathcal{O}_2$ Base Pair & Shifts $\Phi, \Psi$**:
   Reuses `CuntzO2Carrier`, `kawamuraRho`, `kawamuraZeta`, and `kawamuraCARSequence`, proving
   `eMinus_succ`, `kawamuraRho_mul`, `kawamuraRho_star`, `kawamuraRhoRingHom`,
   `kawamuraZeta_mul_rho`, `kawamuraRho_mul_zeta`, `kawamuraZeta_one_sq`, and
   `kawamuraZeta_one_anticomm_base`.
2. **Full Infinite CAR Tower**:
   Proves `ePlus_sq_zero`, `eMinus_sq_zero`, `ePlus_eMinus_anticomm_self`,
   `ePlus_ePlus_anticomm_ne`, `eMinus_eMinus_anticomm_ne`, and `ePlus_eMinus_anticomm_ne`
   for all $j \neq k$.
3. **Explicit `LightconeCAR5` Inhabitant & Split $\mathrm{Cl}(5,5)$ Generators**:
   Constructs `complexStarCuntzO2Carrier : CuntzO2Carrier (ComplexStarCuntzAlg Bool)`,
   proves `Nontrivial (ComplexStarCuntzAlg Bool)`, builds `cuntzLightconeCAR5` for both
   `fun _ => 1` and `splitLightconeSign` (plus `toModeTripotentFrame`), constructs
   `gammaPlus`/`gammaMinus` and `ClPQ 5 5 →ₐ[ℝ] Op`, and provides closed non-commutativity
   witnesses for `ClPQ 5 5` and `ComplexStarCuntzAlg Bool`.
4. **Filtered Colimit UHF/CAR Tower ($\mathcal{O}_2^{\mathbb{T}} \cong \varinjlim_n M_{2^n}$)**:
   Packages the `StarAlgHom` stage embeddings, proves compatibility with
   `bitWordDyadicStarEmbedding` and `GenuineMatrixStageMorphism.bondStarAlgHom`, lifts along the
   inductive system via `DirectLimitSuperClosureLemmas.directLimitLift`, and proves every
   `ePlus C k` and `eMinus C k` lies in finite stage `k + 1` with gauge degree `0`.
5. **Bott Mod-8 Periodicity along $\mathrm{Cl}(n,n)$, Para-Kähler $n \equiv 1 \pmod 4$ Slot, & Hurwitz–Bott Intersection**:
   - `cl55GradedEquivCl44KoszulCl11`, `cl55_graded_equiv_superMat16_16`, `cl55EquivMat32`,
     `clNN_bw_zero`, and the bitstream Cycle 1 (`k = 0..3`, `Cl(4,4)`) vs Cycle 2 (`k = 4`,
     `Cl(5,5)`) transition marker;
   - `paraKahler_sym2_split_n5` (`136 = 10 + 126` and `OG^+(5,10)` dimension `10`) together with
     an explicit symmetric non-vanishing bilinear map
     `evenSpinorSymmetricGamma : EvenSpinor →ₗ[ℝ] EvenSpinor →ₗ[ℝ] NeutralSpace` on the
     16-dimensional even sector;
   - `hurwitz_bott_intersection_unique` separating Hurwitz dimension `d_H` from target dimension `D`.

## Wheeler "It from Bit" Scope Boundary

The Cuntz algebra $\mathcal{O}_2$ algebraically derives the kinematical algebra: the infinite CAR
tower, the neutral split Clifford tower $\mathrm{Cl}(n,n)$, $\mathrm{Spin}(5,5)$ chirality, and
depth-2 `TripotentFrame`s (`ItFromBitKinematics`). Depth selection ($n = 5$), metric/representation
choice, and dynamics/action remain physical inputs outside the purely algebraic derivation.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Canonical.CuntzO2SplitClifford55CARTower

open scoped Matrix DirectSum BigOperators TensorProduct LinearAlgebra.Projectivization
open InfoGeometry.Clifford
open InfoGeometry.Topology
open InfoGeometry.Algebra
open InfoGeometry.Algebra.Z2GradedKoszulTensor
open InfoGeometry.Algebra.BrauerWallPeriodicity
open InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare
open InfoGeometry.Canonical.UnifiedCausalPosetSynthesis
open InfoGeometry.Physics.ComplexStarCuntzRedesign
open InfoGeometry.Algebra.CuntzIntegerGrading
open InfoGeometry.Algebra.CuntzComplexStarBinaryGaugeDegreeZero
open InfoGeometry.Algebra.CuntzComplexStarBinaryCoreMatrixUnits
open InfoGeometry.Algebra.CuntzComplexStarBinaryWordPairMultiplicationBridge
open InfoGeometry.OperatorAlgebra.CantorBernoulliTensorQuotientPrefixMeasureBridge
open InfoGeometry.OperatorAlgebra.CantorBernoulliCuntzStarRepresentationBridge
open InfoGeometry.OperatorAlgebra.CantorBernoulliFiniteMatrixUnitBridge
open InfoGeometry.OperatorAlgebra.CantorBernoulliComplexStarFiniteStageBridge
open InfoGeometry.OperatorAlgebra.CantorBernoulliBitWordStarInductiveSystemBridge
open InfoGeometry.OperatorAlgebra.CantorBernoulliFiniteMatrixStageTransportBridge
open InfoGeometry.OperatorAlgebra.CuntzComplexStarFiniteStageHom
open InfoGeometry.OperatorAlgebra.CuntzComplexStarColimitEmbedding
open InfoGeometry.Algebra.DirectLimitSuperClosureLemmas
open InfoGeometry.Canonical.UHFInductiveColimitBoundary
open InfoGeometry.Clifford.SplitClifford55ExteriorSpinor
open InfoGeometry.Clifford.SplitClifford55ProjectivePureSpinor
open InfoGeometry.Clifford.SplitClifford55PureSpinorGrassmannianBridge

/-! ## Section 1: $\mathcal{O}_2$ Base Pair & Shifts $\Phi, \Psi$ -/

section BasePairAndShifts

variable {Op : Type*} [Ring Op] [StarRing Op]

/-- Canonical CAR annihilation sequence `ePlus C k = a_k` in an $\mathcal{O}_2$ carrier. -/
def ePlus (C : CuntzO2Carrier Op) (k : ℕ) : Op :=
  kawamuraCARSequence C k

/-- Canonical CAR creation sequence `eMinus C k = a_k^*` in an $\mathcal{O}_2$ carrier. -/
def eMinus (C : CuntzO2Carrier Op) (k : ℕ) : Op :=
  star (kawamuraCARSequence C k)

@[simp] theorem ePlus_zero (C : CuntzO2Carrier Op) :
    ePlus C 0 = C.S_left * star C.S_right :=
  rfl

@[simp] theorem ePlus_succ (C : CuntzO2Carrier Op) (k : ℕ) :
    ePlus C (k + 1) = kawamuraZeta C (ePlus C k) :=
  rfl

@[simp] theorem eMinus_zero (C : CuntzO2Carrier Op) :
    eMinus C 0 = C.S_right * star C.S_left := by
  simp [eMinus, kawamuraCARSequence, star_mul]

@[simp] theorem eMinus_succ (C : CuntzO2Carrier Op) (k : ℕ) :
    eMinus C (k + 1) = kawamuraZeta C (eMinus C k) := by
  simp only [eMinus, kawamuraCARSequence]
  exact kawamuraZeta_star C (kawamuraCARSequence C k)

@[simp] theorem star_ePlus (C : CuntzO2Carrier Op) (k : ℕ) :
    star (ePlus C k) = eMinus C k :=
  rfl

@[simp] theorem star_eMinus (C : CuntzO2Carrier Op) (k : ℕ) :
    star (eMinus C k) = ePlus C k := by
  simp [eMinus, ePlus]

private theorem left_branch_mul (C : CuntzO2Carrier Op) (x y : Op) :
    (C.S_left * x * star C.S_left) * (C.S_left * y * star C.S_left) =
      C.S_left * (x * y) * star C.S_left := by
  calc
    (C.S_left * x * star C.S_left) * (C.S_left * y * star C.S_left)
        = C.S_left * x * (star C.S_left * C.S_left) * y * star C.S_left := by noncomm_ring
    _ = C.S_left * x * 1 * y * star C.S_left := by rw [C.left_isometry]
    _ = C.S_left * (x * y) * star C.S_left := by noncomm_ring

private theorem right_branch_mul (C : CuntzO2Carrier Op) (x y : Op) :
    (C.S_right * x * star C.S_right) * (C.S_right * y * star C.S_right) =
      C.S_right * (x * y) * star C.S_right := by
  calc
    (C.S_right * x * star C.S_right) * (C.S_right * y * star C.S_right)
        = C.S_right * x * (star C.S_right * C.S_right) * y * star C.S_right := by noncomm_ring
    _ = C.S_right * x * 1 * y * star C.S_right := by rw [C.right_isometry]
    _ = C.S_right * (x * y) * star C.S_right := by noncomm_ring

private theorem left_right_branch_mul (C : CuntzO2Carrier Op) (x y : Op) :
    (C.S_left * x * star C.S_left) * (C.S_right * y * star C.S_right) = 0 := by
  calc
    (C.S_left * x * star C.S_left) * (C.S_right * y * star C.S_right)
        = C.S_left * x * (star C.S_left * C.S_right) * y * star C.S_right := by noncomm_ring
    _ = C.S_left * x * 0 * y * star C.S_right := by rw [C.orthogonal_ranges.1]
    _ = 0 := by simp

private theorem right_left_branch_mul (C : CuntzO2Carrier Op) (x y : Op) :
    (C.S_right * x * star C.S_right) * (C.S_left * y * star C.S_left) = 0 := by
  calc
    (C.S_right * x * star C.S_right) * (C.S_left * y * star C.S_left)
        = C.S_right * x * (star C.S_right * C.S_left) * y * star C.S_left := by noncomm_ring
    _ = C.S_right * x * 0 * y * star C.S_left := by rw [C.orthogonal_ranges.2]
    _ = 0 := by simp

/-- The canonical $\mathcal{O}_2$ endomorphism `kawamuraRho` preserves multiplication. -/
theorem kawamuraRho_mul (C : CuntzO2Carrier Op) (x y : Op) :
    kawamuraRho C (x * y) = kawamuraRho C x * kawamuraRho C y := by
  dsimp [kawamuraRho]
  rw [mul_add, add_mul, add_mul,
    left_branch_mul, right_left_branch_mul, left_right_branch_mul, right_branch_mul]
  simp

/-- The canonical $\mathcal{O}_2$ endomorphism `kawamuraRho` preserves `star`. -/
@[simp] theorem kawamuraRho_star (C : CuntzO2Carrier Op) (x : Op) :
    star (kawamuraRho C x) = kawamuraRho C (star x) := by
  dsimp [kawamuraRho]
  simp [_root_.mul_assoc]

/-- The canonical $\mathcal{O}_2$ endomorphism `kawamuraRho` bundled as a `RingHom`. -/
def kawamuraRhoRingHom (C : CuntzO2Carrier Op) : Op →+* Op where
  toFun := kawamuraRho C
  map_one' := kawamuraRho_one C
  map_mul' := kawamuraRho_mul C
  map_zero' := kawamuraRho_zero C
  map_add' := kawamuraRho_add C

@[simp] theorem kawamuraRhoRingHom_apply (C : CuntzO2Carrier Op) (x : Op) :
    kawamuraRhoRingHom C x = kawamuraRho C x := rfl

/-- Right-multiplication of the signed shift `ζ` by the unsigned shift `ρ`. -/
theorem kawamuraZeta_mul_rho (C : CuntzO2Carrier Op) (x y : Op) :
    kawamuraZeta C x * kawamuraRho C y = kawamuraZeta C (x * y) := by
  dsimp [kawamuraZeta, kawamuraRho]
  rw [mul_add, sub_mul, sub_mul,
    left_branch_mul, right_left_branch_mul, left_right_branch_mul, right_branch_mul]
  simp [sub_eq_add_neg]

/-- Left-multiplication of the unsigned shift `ρ` by the signed shift `ζ`. -/
theorem kawamuraRho_mul_zeta (C : CuntzO2Carrier Op) (x y : Op) :
    kawamuraRho C x * kawamuraZeta C y = kawamuraZeta C (x * y) := by
  dsimp [kawamuraZeta, kawamuraRho]
  rw [mul_sub, add_mul, add_mul,
    left_branch_mul, right_left_branch_mul, left_right_branch_mul, right_branch_mul]
  simp [sub_eq_add_neg]

/-- The parity symmetry `ζ(1) = S₁ S₁* - S₂ S₂*` squares to `1`. -/
theorem kawamuraZeta_one_sq (C : CuntzO2Carrier Op) :
    kawamuraZeta C 1 * kawamuraZeta C 1 = 1 := by
  rw [kawamuraZeta_mul_zeta, _root_.mul_one, kawamuraRho_one]

/-- `ζ(1)` anticommutes with the base CAR annihilation generator `ePlus C 0`. -/
theorem kawamuraZeta_one_anticomm_base (C : CuntzO2Carrier Op) :
    kawamuraZeta C 1 * ePlus C 0 + ePlus C 0 * kawamuraZeta C 1 = 0 := by
  have h1 : kawamuraZeta C 1 * ePlus C 0 = ePlus C 0 := by
    dsimp [kawamuraZeta, ePlus, kawamuraCARSequence]
    rw [_root_.mul_one, _root_.mul_one, sub_mul]
    have hl : C.S_left * star C.S_left * (C.S_left * star C.S_right) =
        C.S_left * star C.S_right := by
      calc C.S_left * star C.S_left * (C.S_left * star C.S_right)
          = C.S_left * (star C.S_left * C.S_left) * star C.S_right := by noncomm_ring
        _ = C.S_left * 1 * star C.S_right := by rw [C.left_isometry]
        _ = C.S_left * star C.S_right := by simp
    have hr : C.S_right * star C.S_right * (C.S_left * star C.S_right) = 0 := by
      calc C.S_right * star C.S_right * (C.S_left * star C.S_right)
          = C.S_right * (star C.S_right * C.S_left) * star C.S_right := by noncomm_ring
        _ = C.S_right * 0 * star C.S_right := by rw [C.orthogonal_ranges.2]
        _ = 0 := by simp
    rw [hl, hr, sub_zero]
  have h2 : ePlus C 0 * kawamuraZeta C 1 = -ePlus C 0 := by
    dsimp [kawamuraZeta, ePlus, kawamuraCARSequence]
    rw [_root_.mul_one, _root_.mul_one, mul_sub]
    have hl : C.S_left * star C.S_right * (C.S_left * star C.S_left) = 0 := by
      calc C.S_left * star C.S_right * (C.S_left * star C.S_left)
          = C.S_left * (star C.S_right * C.S_left) * star C.S_left := by noncomm_ring
        _ = C.S_left * 0 * star C.S_left := by rw [C.orthogonal_ranges.2]
        _ = 0 := by simp
    have hr : C.S_left * star C.S_right * (C.S_right * star C.S_right) =
        C.S_left * star C.S_right := by
      calc C.S_left * star C.S_right * (C.S_right * star C.S_right)
          = C.S_left * (star C.S_right * C.S_right) * star C.S_right := by noncomm_ring
        _ = C.S_left * 1 * star C.S_right := by rw [C.right_isometry]
        _ = C.S_left * star C.S_right := by simp
    rw [hl, hr, zero_sub]
  rw [h1, h2, add_neg_cancel]

/-- `ζ(1)` anticommutes with the base CAR creation generator `eMinus C 0`. -/
theorem kawamuraZeta_one_anticomm_base_star (C : CuntzO2Carrier Op) :
    kawamuraZeta C 1 * eMinus C 0 + eMinus C 0 * kawamuraZeta C 1 = 0 := by
  have h := congrArg star (kawamuraZeta_one_anticomm_base C)
  have hz : star (kawamuraZeta C 1) = kawamuraZeta C 1 := by
    rw [kawamuraZeta_star, star_one]
  rw [add_comm]
  simpa [star_add, star_mul, hz, star_ePlus] using h

end BasePairAndShifts

/-! ## Section 2: Full Infinite CAR Tower Relations -/

section InfiniteCARTower

variable {Op : Type*} [Ring Op] [StarRing Op]

/-- Every annihilation generator `ePlus C k` squares to zero (no division by `2` needed). -/
theorem ePlus_sq_zero (C : CuntzO2Carrier Op) (k : ℕ) :
    ePlus C k * ePlus C k = 0 := by
  induction k with
  | zero =>
      calc ePlus C 0 * ePlus C 0
          = C.S_left * (star C.S_right * C.S_left) * star C.S_right := by
              dsimp [ePlus, kawamuraCARSequence]; noncomm_ring
        _ = C.S_left * 0 * star C.S_right := by rw [C.orthogonal_ranges.2]
        _ = 0 := by simp
  | succ k ih =>
      rw [ePlus_succ, kawamuraZeta_mul_zeta, ih, kawamuraRho_zero]

/-- Every creation generator `eMinus C k` squares to zero. -/
theorem eMinus_sq_zero (C : CuntzO2Carrier Op) (k : ℕ) :
    eMinus C k * eMinus C k = 0 := by
  have h := congrArg star (ePlus_sq_zero C k)
  simpa [star_mul, star_ePlus] using h

/-- Diagonal CAR anticommutation: `{ePlus C k, eMinus C k} = 1`. -/
theorem ePlus_eMinus_anticomm_self (C : CuntzO2Carrier Op) (k : ℕ) :
    ePlus C k * eMinus C k + eMinus C k * ePlus C k = 1 :=
  kawamuraCAR_anticomm C k

private theorem kawamuraZeta_anticomm_of_anticomm (C : CuntzO2Carrier Op) {x y : Op}
    (h : x * y + y * x = 0) :
    kawamuraZeta C x * kawamuraZeta C y + kawamuraZeta C y * kawamuraZeta C x = 0 := by
  rw [kawamuraZeta_mul_zeta, kawamuraZeta_mul_zeta, ← kawamuraRho_add, h, kawamuraRho_zero]

private theorem ePlus_zero_mul_zeta (C : CuntzO2Carrier Op) (x : Op) :
    ePlus C 0 * kawamuraZeta C x = -(C.S_left * x * star C.S_right) := by
  dsimp [ePlus, kawamuraCARSequence, kawamuraZeta]
  rw [mul_sub]
  have h1 : (C.S_left * star C.S_right) * (C.S_left * x * star C.S_left) = 0 := by
    calc (C.S_left * star C.S_right) * (C.S_left * x * star C.S_left)
        = C.S_left * (star C.S_right * C.S_left) * x * star C.S_left := by noncomm_ring
      _ = C.S_left * 0 * x * star C.S_left := by rw [C.orthogonal_ranges.2]
      _ = 0 := by simp
  have h2 : (C.S_left * star C.S_right) * (C.S_right * x * star C.S_right) =
      C.S_left * x * star C.S_right := by
    calc (C.S_left * star C.S_right) * (C.S_right * x * star C.S_right)
        = C.S_left * (star C.S_right * C.S_right) * x * star C.S_right := by noncomm_ring
      _ = C.S_left * 1 * x * star C.S_right := by rw [C.right_isometry]
      _ = C.S_left * x * star C.S_right := by simp
  rw [h1, h2, zero_sub]

private theorem zeta_mul_ePlus_zero (C : CuntzO2Carrier Op) (x : Op) :
    kawamuraZeta C x * ePlus C 0 = C.S_left * x * star C.S_right := by
  dsimp [ePlus, kawamuraCARSequence, kawamuraZeta]
  rw [sub_mul]
  have h1 : (C.S_left * x * star C.S_left) * (C.S_left * star C.S_right) =
      C.S_left * x * star C.S_right := by
    calc (C.S_left * x * star C.S_left) * (C.S_left * star C.S_right)
        = C.S_left * x * (star C.S_left * C.S_left) * star C.S_right := by noncomm_ring
      _ = C.S_left * x * 1 * star C.S_right := by rw [C.left_isometry]
      _ = C.S_left * x * star C.S_right := by simp
  have h2 : (C.S_right * x * star C.S_right) * (C.S_left * star C.S_right) = 0 := by
    calc (C.S_right * x * star C.S_right) * (C.S_left * star C.S_right)
        = C.S_right * x * (star C.S_right * C.S_left) * star C.S_right := by noncomm_ring
      _ = C.S_right * x * 0 * star C.S_right := by rw [C.orthogonal_ranges.2]
      _ = 0 := by simp
  rw [h1, h2, sub_zero]

private theorem ePlus_zero_anticomm_zeta (C : CuntzO2Carrier Op) (x : Op) :
    ePlus C 0 * kawamuraZeta C x + kawamuraZeta C x * ePlus C 0 = 0 := by
  rw [ePlus_zero_mul_zeta, zeta_mul_ePlus_zero, neg_add_cancel]

private theorem eMinus_zero_anticomm_zeta (C : CuntzO2Carrier Op) (x : Op) :
    eMinus C 0 * kawamuraZeta C x + kawamuraZeta C x * eMinus C 0 = 0 := by
  have h := congrArg star (ePlus_zero_anticomm_zeta C (star x))
  have hz : star (kawamuraZeta C (star x)) = kawamuraZeta C x := by
    rw [kawamuraZeta_star, star_star]
  have hs : eMinus C 0 * kawamuraZeta C x + kawamuraZeta C x * eMinus C 0 =
      kawamuraZeta C x * eMinus C 0 + eMinus C 0 * kawamuraZeta C x := add_comm _ _
  rw [hs]
  simpa [star_add, star_mul, hz, star_ePlus] using h

/-- Distinct annihilation generators anticommute: `ePlus C j * ePlus C k + ePlus C k * ePlus C j = 0`. -/
theorem ePlus_ePlus_anticomm_ne (C : CuntzO2Carrier Op) {j k : ℕ} (hjk : j ≠ k) :
    ePlus C j * ePlus C k + ePlus C k * ePlus C j = 0 := by
  induction j generalizing k with
  | zero =>
      cases k with
      | zero => exact absurd rfl hjk
      | succ k' =>
          rw [ePlus_succ]
          exact ePlus_zero_anticomm_zeta C (ePlus C k')
  | succ j' ih =>
      cases k with
      | zero =>
          rw [add_comm, ePlus_succ]
          exact ePlus_zero_anticomm_zeta C (ePlus C j')
      | succ k' =>
          have hne : j' ≠ k' := fun h => hjk (congrArg Nat.succ h)
          rw [ePlus_succ, ePlus_succ]
          exact kawamuraZeta_anticomm_of_anticomm C (ih hne)

/-- Distinct creation generators anticommute: `eMinus C j * eMinus C k + eMinus C k * eMinus C j = 0`. -/
theorem eMinus_eMinus_anticomm_ne (C : CuntzO2Carrier Op) {j k : ℕ} (hjk : j ≠ k) :
    eMinus C j * eMinus C k + eMinus C k * eMinus C j = 0 := by
  have h := congrArg star (ePlus_ePlus_anticomm_ne C hjk)
  simpa [star_add, star_mul, star_ePlus, add_comm] using h

/-- Distinct mixed creation/annihilation generators anticommute: `ePlus C j * eMinus C k + eMinus C k * ePlus C j = 0`. -/
theorem ePlus_eMinus_anticomm_ne (C : CuntzO2Carrier Op) {j k : ℕ} (hjk : j ≠ k) :
    ePlus C j * eMinus C k + eMinus C k * ePlus C j = 0 := by
  induction j generalizing k with
  | zero =>
      cases k with
      | zero => exact absurd rfl hjk
      | succ k' =>
          rw [eMinus_succ]
          exact ePlus_zero_anticomm_zeta C (eMinus C k')
  | succ j' ih =>
      cases k with
      | zero =>
          rw [add_comm, ePlus_succ]
          exact eMinus_zero_anticomm_zeta C (ePlus C j')
      | succ k' =>
          have hne : j' ≠ k' := fun h => hjk (congrArg Nat.succ h)
          rw [ePlus_succ, eMinus_succ]
          exact kawamuraZeta_anticomm_of_anticomm C (ih hne)

end InfiniteCARTower

/-! ## Section 3: Explicit `ComplexStarCuntzAlg Bool` Carrier, `LightconeCAR5`, & `ClPQ 5 5` Lift -/

section LightconeAndClifford55

private def fin2ToBool : Fin 2 → Bool
  | ⟨0, _⟩ => false
  | ⟨1, _⟩ => true

@[simp] private lemma fin2ToBool_zero : fin2ToBool 0 = false := rfl

@[simp] private lemma fin2ToBool_one : fin2ToBool 1 = true := rfl

private lemma fin2ToBool_injective : Function.Injective fin2ToBool := by
  rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
  rcases Nat.eq_zero_or_pos a with rfl | ha0 <;> rcases Nat.eq_zero_or_pos b with rfl | hb0
  · rfl
  · have hb1 : b = 1 := by omega
    subst hb1; cases hab
  · have ha1 : a = 1 := by omega
    subst ha1; cases hab
  · have ha1 : a = 1 := by omega
    have hb1 : b = 1 := by omega
    subst ha1; subst hb1; rfl

/-- Explicit $\mathcal{O}_2$ carrier on the complexified Cuntz star algebra `ComplexStarCuntzAlg Bool`:
`0 ↦ Sℂ false`, `1 ↦ Sℂ true`. -/
def complexStarCuntzO2Carrier : CuntzO2Carrier (ComplexStarCuntzAlg Bool) where
  S i := Sℂ (fin2ToBool i)
  isometry i j := by
    have hS : ∀ b : Bool, Sℂ b = complexStarWord [b] := fun b => by
      simp [complexStarWord]
    have h := word_cancel_equal_length [fin2ToBool i] [fin2ToBool j] rfl
    simpa [hS, fin2ToBool_injective.eq_iff] using h
  range_sum := by
    rw [Fin.sum_univ_two]
    simp only [fin2ToBool_zero, fin2ToBool_one, star_Sℂ]
    simpa [Fintype.sum_bool, add_comm] using
      (InfoGeometry.Algebra.CuntzComplexification.complexified_partition (ι := Bool))

/-- `ComplexStarCuntzAlg Bool` is nontrivial, certified via the concrete Bernoulli boundary
representation `cantorBernoulliComplexStarLift`. -/
instance instNontrivialComplexStarCuntzAlgBool : Nontrivial (ComplexStarCuntzAlg Bool) where
  exists_pair_ne := by
    refine ⟨1, 0, fun h => ?_⟩
    have h1 := congrArg
      (fun x : ComplexStarCuntzAlg Bool =>
        InfoGeometry.OperatorAlgebra.CantorBernoulliSpatialNativeStateBridge.spatialState.functional
          (cantorBernoulliComplexStarLift x)) h
    rw [_root_.map_one, _root_.map_zero,
      InfoGeometry.OperatorAlgebra.CantorBernoulliSpatialNativeStateBridge.spatialState.normalized,
      _root_.map_zero] at h1
    exact one_ne_zero h1

/-- Explicit `LightconeCAR5 Op sign` extracted from any `CuntzO2Carrier Op` and any sign vector
`sign : Fin 5 → ℤ` with `sign μ * sign μ = 1`. -/
def cuntzLightconeCAR5 {Op : Type*} [Ring Op] [StarRing Op]
    (C : CuntzO2Carrier Op) (sign : Fin 5 → ℤ) (hsign : ∀ μ, sign μ * sign μ = 1) :
    LightconeCAR5 Op sign where
  plusGen μ := (sign μ : Op) * ePlus C μ.val
  minusGen μ := eMinus C μ.val
  sign_sq := hsign
  plus_sq_zero μ := by
    have hcomm : ePlus C μ.val * (sign μ : Op) = (sign μ : Op) * ePlus C μ.val :=
      (Int.cast_comm (sign μ) (ePlus C μ.val)).symm
    calc ((sign μ : Op) * ePlus C μ.val) * ((sign μ : Op) * ePlus C μ.val)
        = (sign μ : Op) * (ePlus C μ.val * (sign μ : Op)) * ePlus C μ.val := by noncomm_ring
      _ = ((sign μ : Op) * (sign μ : Op)) * (ePlus C μ.val * ePlus C μ.val) := by
            rw [hcomm]; noncomm_ring
      _ = 0 := by rw [ePlus_sq_zero C μ.val, mul_zero]
  minus_sq_zero μ := eMinus_sq_zero C μ.val
  plus_anticomm μ ν := by
    by_cases h : μ = ν
    · subst h
      have hcomm : ePlus C μ.val * (sign μ : Op) = (sign μ : Op) * ePlus C μ.val :=
        (Int.cast_comm (sign μ) (ePlus C μ.val)).symm
      have hsq : ((sign μ : Op) * ePlus C μ.val) * ((sign μ : Op) * ePlus C μ.val) = 0 := by
        calc ((sign μ : Op) * ePlus C μ.val) * ((sign μ : Op) * ePlus C μ.val)
            = (sign μ : Op) * (ePlus C μ.val * (sign μ : Op)) * ePlus C μ.val := by noncomm_ring
          _ = ((sign μ : Op) * (sign μ : Op)) * (ePlus C μ.val * ePlus C μ.val) := by
                rw [hcomm]; noncomm_ring
          _ = 0 := by rw [ePlus_sq_zero C μ.val, mul_zero]
      rw [hsq, add_zero]
    · have hval : μ.val ≠ ν.val := Fin.val_ne_of_ne h
      have hc1 : ePlus C μ.val * (sign ν : Op) = (sign ν : Op) * ePlus C μ.val :=
        (Int.cast_comm (sign ν) (ePlus C μ.val)).symm
      have hc2 : ePlus C ν.val * (sign μ : Op) = (sign μ : Op) * ePlus C ν.val :=
        (Int.cast_comm (sign μ) (ePlus C ν.val)).symm
      have hsc : (sign ν : Op) * (sign μ : Op) = (sign μ : Op) * (sign ν : Op) := by
        rw [← Int.cast_mul, ← Int.cast_mul, mul_comm]
      have hL : ((sign μ : Op) * ePlus C μ.val) * ((sign ν : Op) * ePlus C ν.val) =
          ((sign μ : Op) * (sign ν : Op)) * (ePlus C μ.val * ePlus C ν.val) := by
        calc ((sign μ : Op) * ePlus C μ.val) * ((sign ν : Op) * ePlus C ν.val)
            = (sign μ : Op) * (ePlus C μ.val * (sign ν : Op)) * ePlus C ν.val := by noncomm_ring
          _ = (sign μ : Op) * ((sign ν : Op) * ePlus C μ.val) * ePlus C ν.val := by rw [hc1]
          _ = ((sign μ : Op) * (sign ν : Op)) * (ePlus C μ.val * ePlus C ν.val) := by noncomm_ring
      have hR : ((sign ν : Op) * ePlus C ν.val) * ((sign μ : Op) * ePlus C μ.val) =
          ((sign μ : Op) * (sign ν : Op)) * (ePlus C ν.val * ePlus C μ.val) := by
        calc ((sign ν : Op) * ePlus C ν.val) * ((sign μ : Op) * ePlus C μ.val)
            = (sign ν : Op) * (ePlus C ν.val * (sign μ : Op)) * ePlus C μ.val := by noncomm_ring
          _ = (sign ν : Op) * ((sign μ : Op) * ePlus C ν.val) * ePlus C μ.val := by rw [hc2]
          _ = ((sign ν : Op) * (sign μ : Op)) * (ePlus C ν.val * ePlus C μ.val) := by noncomm_ring
          _ = ((sign μ : Op) * (sign ν : Op)) * (ePlus C ν.val * ePlus C μ.val) := by rw [hsc]
      rw [hL, hR, ← mul_add, ePlus_ePlus_anticomm_ne C hval, mul_zero]
  minus_anticomm μ ν := by
    by_cases h : μ = ν
    · subst h
      rw [eMinus_sq_zero C μ.val, add_zero]
    · exact eMinus_eMinus_anticomm_ne C (Fin.val_ne_of_ne h)
  plus_minus_anticomm μ ν := by
    have hc : eMinus C ν.val * (sign μ : Op) = (sign μ : Op) * eMinus C ν.val :=
      (Int.cast_comm (sign μ) (eMinus C ν.val)).symm
    have hsum : ((sign μ : Op) * ePlus C μ.val) * eMinus C ν.val +
          eMinus C ν.val * ((sign μ : Op) * ePlus C μ.val) =
        (sign μ : Op) * (ePlus C μ.val * eMinus C ν.val + eMinus C ν.val * ePlus C μ.val) := by
      rw [← mul_assoc (eMinus C ν.val), hc]
      noncomm_ring
    rw [hsum]
    by_cases h : μ = ν
    · subst h
      simp only [↓reduceIte]
      rw [ePlus_eMinus_anticomm_self C μ.val, _root_.mul_one]
    · simp only [h, ↓reduceIte]
      rw [ePlus_eMinus_anticomm_ne C (Fin.val_ne_of_ne h), mul_zero]

/-- Unit-signature `LightconeCAR5` specialization (`sign ≡ 1`). -/
def cuntzLightconeCAR5_unit {Op : Type*} [Ring Op] [StarRing Op] (C : CuntzO2Carrier Op) :
    LightconeCAR5 Op (fun _ => 1) :=
  cuntzLightconeCAR5 C (fun _ => 1) (fun _ => mul_one 1)

/-- Split `(+, +, -, -, +)` lightcone `LightconeCAR5` specialization (`splitLightconeSign`). -/
def cuntzLightconeCAR5_split {Op : Type*} [Ring Op] [StarRing Op] (C : CuntzO2Carrier Op) :
    LightconeCAR5 Op splitLightconeSign :=
  cuntzLightconeCAR5 C splitLightconeSign splitLightconeSign_sq

/-- Concrete `LightconeCAR5` inhabitant in `ComplexStarCuntzAlg Bool` (unit signature). -/
def complexStarLightconeCAR5_unit : LightconeCAR5 (ComplexStarCuntzAlg Bool) (fun _ => 1) :=
  cuntzLightconeCAR5_unit complexStarCuntzO2Carrier

/-- Concrete `LightconeCAR5` inhabitant in `ComplexStarCuntzAlg Bool` (split `(+,+,-,-,+)` signature). -/
def complexStarLightconeCAR5_split :
    LightconeCAR5 (ComplexStarCuntzAlg Bool) splitLightconeSign :=
  cuntzLightconeCAR5_split complexStarCuntzO2Carrier

/-- Depth-2 `TripotentFrame` inside `ComplexStarCuntzAlg Bool` extracted from modes `μ, ν`. -/
def complexStarModeTripotentFrame (μ ν : Fin 5) : TripotentFrame (ComplexStarCuntzAlg Bool) :=
  complexStarLightconeCAR5_split.toModeTripotentFrame μ ν

/-- Positive-signature real split Clifford generator `γ_k^+ = e_k^+ + e_k^-`. -/
def gammaPlus {Op : Type*} [Ring Op] [StarRing Op] (C : CuntzO2Carrier Op) (k : ℕ) : Op :=
  ePlus C k + eMinus C k

/-- Negative-signature real split Clifford generator `γ_k^- = e_k^+ - e_k^-`. -/
def gammaMinus {Op : Type*} [Ring Op] [StarRing Op] (C : CuntzO2Carrier Op) (k : ℕ) : Op :=
  ePlus C k - eMinus C k

section SplitCliffordRelations

variable {Op : Type*} [Ring Op] [StarRing Op] (C : CuntzO2Carrier Op)

theorem gammaPlus_sq (k : ℕ) : gammaPlus C k * gammaPlus C k = 1 := by
  unfold gammaPlus
  calc (ePlus C k + eMinus C k) * (ePlus C k + eMinus C k)
      = ePlus C k * ePlus C k + (ePlus C k * eMinus C k + eMinus C k * ePlus C k) +
          eMinus C k * eMinus C k := by noncomm_ring
    _ = 0 + 1 + 0 := by rw [ePlus_sq_zero, ePlus_eMinus_anticomm_self, eMinus_sq_zero]
    _ = 1 := by simp

theorem gammaMinus_sq (k : ℕ) : gammaMinus C k * gammaMinus C k = -1 := by
  unfold gammaMinus
  calc (ePlus C k - eMinus C k) * (ePlus C k - eMinus C k)
      = ePlus C k * ePlus C k - (ePlus C k * eMinus C k + eMinus C k * ePlus C k) +
          eMinus C k * eMinus C k := by noncomm_ring
    _ = 0 - 1 + 0 := by rw [ePlus_sq_zero, ePlus_eMinus_anticomm_self, eMinus_sq_zero]
    _ = -1 := by simp

theorem gammaPlus_anticomm_ne {j k : ℕ} (hjk : j ≠ k) :
    gammaPlus C j * gammaPlus C k + gammaPlus C k * gammaPlus C j = 0 := by
  unfold gammaPlus
  calc (ePlus C j + eMinus C j) * (ePlus C k + eMinus C k) +
       (ePlus C k + eMinus C k) * (ePlus C j + eMinus C j)
      = (ePlus C j * ePlus C k + ePlus C k * ePlus C j) +
        (ePlus C j * eMinus C k + eMinus C k * ePlus C j) +
        (ePlus C k * eMinus C j + eMinus C j * ePlus C k) +
        (eMinus C j * eMinus C k + eMinus C k * eMinus C j) := by noncomm_ring
    _ = 0 := by
        rw [ePlus_ePlus_anticomm_ne C hjk, ePlus_eMinus_anticomm_ne C hjk,
          ePlus_eMinus_anticomm_ne C hjk.symm, eMinus_eMinus_anticomm_ne C hjk]
        simp

theorem gammaMinus_anticomm_ne {j k : ℕ} (hjk : j ≠ k) :
    gammaMinus C j * gammaMinus C k + gammaMinus C k * gammaMinus C j = 0 := by
  unfold gammaMinus
  calc (ePlus C j - eMinus C j) * (ePlus C k - eMinus C k) +
       (ePlus C k - eMinus C k) * (ePlus C j - eMinus C j)
      = (ePlus C j * ePlus C k + ePlus C k * ePlus C j) -
        (ePlus C j * eMinus C k + eMinus C k * ePlus C j) -
        (ePlus C k * eMinus C j + eMinus C j * ePlus C k) +
        (eMinus C j * eMinus C k + eMinus C k * eMinus C j) := by noncomm_ring
    _ = 0 := by
        rw [ePlus_ePlus_anticomm_ne C hjk, ePlus_eMinus_anticomm_ne C hjk,
          ePlus_eMinus_anticomm_ne C hjk.symm, eMinus_eMinus_anticomm_ne C hjk]
        simp

theorem gammaPlus_gammaMinus_anticomm (j k : ℕ) :
    gammaPlus C j * gammaMinus C k + gammaMinus C k * gammaPlus C j = 0 := by
  unfold gammaPlus gammaMinus
  by_cases hjk : j = k
  · subst hjk
    calc (ePlus C j + eMinus C j) * (ePlus C j - eMinus C j) +
         (ePlus C j - eMinus C j) * (ePlus C j + eMinus C j)
        = 2 * (ePlus C j * ePlus C j) - 2 * (eMinus C j * eMinus C j) := by noncomm_ring
      _ = 0 := by rw [ePlus_sq_zero, eMinus_sq_zero]; simp
  · calc (ePlus C j + eMinus C j) * (ePlus C k - eMinus C k) +
         (ePlus C k - eMinus C k) * (ePlus C j + eMinus C j)
        = (ePlus C j * ePlus C k + ePlus C k * ePlus C j) -
          (ePlus C j * eMinus C k + eMinus C k * ePlus C j) +
          (ePlus C k * eMinus C j + eMinus C j * ePlus C k) -
          (eMinus C j * eMinus C k + eMinus C k * eMinus C j) := by noncomm_ring
      _ = 0 := by
          rw [ePlus_ePlus_anticomm_ne C hjk, ePlus_eMinus_anticomm_ne C hjk,
            ePlus_eMinus_anticomm_ne C (Ne.symm hjk), eMinus_eMinus_anticomm_ne C hjk]
          simp

end SplitCliffordRelations

/-- Universal real algebra homomorphism `ClPQ 5 5 →ₐ[ℝ] Op` realized by the first 5 modes
`k = 0..4` of any `CuntzO2Carrier Op` carrying an `[Algebra ℝ Op]`. -/
def cuntzClifford55Hom {Op : Type*} [Ring Op] [StarRing Op] [Algebra ℝ Op]
    (C : CuntzO2Carrier Op) : ClPQ 5 5 →ₐ[ℝ] Op :=
  cliffordPQLift
    (fun i : Fin 5 => gammaPlus C i.val)
    (fun j : Fin 5 => gammaMinus C j.val)
    (fun i => gammaPlus_sq C i.val)
    (fun j => gammaMinus_sq C j.val)
    (fun _ _ h => gammaPlus_anticomm_ne C (Fin.val_ne_of_ne h))
    (fun _ _ h => gammaMinus_anticomm_ne C (Fin.val_ne_of_ne h))
    (fun i j => gammaPlus_gammaMinus_anticomm C i.val j.val)

/-- Concrete `ClPQ 5 5 →ₐ[ℝ] ComplexStarCuntzAlg Bool` realization inside `ComplexStarCuntzAlg Bool`. -/
def complexStarClifford55Hom : ClPQ 5 5 →ₐ[ℝ] ComplexStarCuntzAlg Bool :=
  cuntzClifford55Hom complexStarCuntzO2Carrier

private lemma realQuad55_pos_sq (i : Fin 5) :
    let e : ClPQ 5 5 := CliffordAlgebra.ι (realQuad 5 5) (Pi.single i (1 : ℝ), (0 : Fin 5 → ℝ))
    e * e = 1 := by
  intro e
  have h : realQuad 5 5 (Pi.single i (1 : ℝ), (0 : Fin 5 → ℝ)) = 1 := by
    simp [realQuad, posQuad, QuadraticMap.sq_apply, Pi.single_apply]
  dsimp [e]
  rw [CliffordAlgebra.ι_sq_scalar, h, _root_.map_one]

private lemma realQuad55_pos_anti {i₁ i₂ : Fin 5} (h : i₁ ≠ i₂) :
    let e₁ : ClPQ 5 5 := CliffordAlgebra.ι (realQuad 5 5) (Pi.single i₁ (1 : ℝ), (0 : Fin 5 → ℝ))
    let e₂ : ClPQ 5 5 := CliffordAlgebra.ι (realQuad 5 5) (Pi.single i₂ (1 : ℝ), (0 : Fin 5 → ℝ))
    e₁ * e₂ + e₂ * e₁ = 0 := by
  intro e₁ e₂
  have hp : QuadraticMap.polar (realQuad 5 5)
      (Pi.single i₁ (1 : ℝ), (0 : Fin 5 → ℝ))
      (Pi.single i₂ (1 : ℝ), (0 : Fin 5 → ℝ)) = 0 := by
    have hsum :
        (∑ x : Fin 5,
          ((Pi.single i₁ (1 : ℝ) : Fin 5 → ℝ) x + (Pi.single i₂ (1 : ℝ) : Fin 5 → ℝ) x) *
          ((Pi.single i₁ (1 : ℝ) : Fin 5 → ℝ) x + (Pi.single i₂ (1 : ℝ) : Fin 5 → ℝ) x)) =
        (∑ x : Fin 5, (Pi.single i₁ (1 : ℝ) : Fin 5 → ℝ) x * (Pi.single i₁ (1 : ℝ) : Fin 5 → ℝ) x) +
        (∑ x : Fin 5, (Pi.single i₂ (1 : ℝ) : Fin 5 → ℝ) x * (Pi.single i₂ (1 : ℝ) : Fin 5 → ℝ) x) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases h1 : x = i₁ <;> by_cases h2 : x = i₂ <;> simp [h1, h2, h]
    simp only [QuadraticMap.polar, realQuad, QuadraticMap.prod_apply, neg_apply,
      posQuad, QuadraticMap.pi_apply, QuadraticMap.sq_apply,
      Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.zero_apply, zero_mul,
      Finset.sum_const_zero, add_zero]
    rw [hsum]
    abel
  dsimp [e₁, e₂]
  rw [CliffordAlgebra.ι_mul_ι_add_swap, hp, _root_.map_zero]

private def cl55Pos0 : ClPQ 5 5 :=
  CliffordAlgebra.ι (realQuad 5 5) (Pi.single (0 : Fin 5) (1 : ℝ), (0 : Fin 5 → ℝ))

private def cl55Pos1 : ClPQ 5 5 :=
  CliffordAlgebra.ι (realQuad 5 5) (Pi.single (1 : Fin 5) (1 : ℝ), (0 : Fin 5 → ℝ))

/-- **OpenGauss T16 Closed Non-Commutativity Witness for `ClPQ 5 5`:**
The positive Clifford generators `cl55Pos0, cl55Pos1 ∈ ClPQ 5 5` satisfy `cl55Pos0 * cl55Pos1 ≠ cl55Pos1 * cl55Pos0`. -/
theorem cl55_noncomm_witness :
    cl55Pos0 * cl55Pos1 ≠ cl55Pos1 * cl55Pos0 := by
  intro h
  have ha : cl55Pos0 * cl55Pos1 + cl55Pos1 * cl55Pos0 = 0 :=
    realQuad55_pos_anti (by decide : (0 : Fin 5) ≠ 1)
  rw [h, ← two_smul ℝ] at ha
  have hzero : cl55Pos1 * cl55Pos0 = 0 := by
    have hinv : (⅟(2 : ℝ)) • ((2 : ℝ) • (cl55Pos1 * cl55Pos0)) = 0 := by
      rw [ha, smul_zero]
    rwa [smul_smul, invOf_mul_self, one_smul] at hinv
  have hsq := congrArg (fun x : ClPQ 5 5 => cl55Pos1 * x * cl55Pos0) hzero
  have h1 : cl55Pos1 * cl55Pos1 = 1 := realQuad55_pos_sq 1
  have h0 : cl55Pos0 * cl55Pos0 = 1 := realQuad55_pos_sq 0
  rw [show cl55Pos1 * (cl55Pos1 * cl55Pos0) * cl55Pos0 =
      (cl55Pos1 * cl55Pos1) * (cl55Pos0 * cl55Pos0) by noncomm_ring, h1, h0] at hsq
  simp at hsq

private def csEPlus0 : ComplexStarCuntzAlg Bool :=
  ePlus complexStarCuntzO2Carrier 0

private def csEMinus0 : ComplexStarCuntzAlg Bool :=
  eMinus complexStarCuntzO2Carrier 0

/-- **OpenGauss T16 Closed Non-Commutativity Witness for `ComplexStarCuntzAlg Bool`:**
`csEPlus0 * csEMinus0 ≠ csEMinus0 * csEPlus0`. -/
theorem complexStarCuntz_noncomm_witness :
    csEPlus0 * csEMinus0 ≠ csEMinus0 * csEPlus0 := by
  intro h
  have hl : csEPlus0 * csEMinus0 =
      complexStarCuntzO2Carrier.leftRangeProjection := by
    calc csEPlus0 * csEMinus0
        = (complexStarCuntzO2Carrier.S_left * star complexStarCuntzO2Carrier.S_right) *
          (complexStarCuntzO2Carrier.S_right * star complexStarCuntzO2Carrier.S_left) := by
            simp only [csEPlus0, csEMinus0, ePlus_zero, eMinus_zero]
      _ = complexStarCuntzO2Carrier.S_left *
            (star complexStarCuntzO2Carrier.S_right * complexStarCuntzO2Carrier.S_right) *
            star complexStarCuntzO2Carrier.S_left := by noncomm_ring
      _ = complexStarCuntzO2Carrier.leftRangeProjection := by
            rw [complexStarCuntzO2Carrier.right_isometry, _root_.mul_one]; rfl
  have hr : csEMinus0 * csEPlus0 =
      complexStarCuntzO2Carrier.rightRangeProjection := by
    calc csEMinus0 * csEPlus0
        = (complexStarCuntzO2Carrier.S_right * star complexStarCuntzO2Carrier.S_left) *
          (complexStarCuntzO2Carrier.S_left * star complexStarCuntzO2Carrier.S_right) := by
            simp only [csEPlus0, csEMinus0, ePlus_zero, eMinus_zero]
      _ = complexStarCuntzO2Carrier.S_right *
            (star complexStarCuntzO2Carrier.S_left * complexStarCuntzO2Carrier.S_left) *
            star complexStarCuntzO2Carrier.S_right := by noncomm_ring
      _ = complexStarCuntzO2Carrier.rightRangeProjection := by
            rw [complexStarCuntzO2Carrier.left_isometry, _root_.mul_one]; rfl
  rw [hl, hr] at h
  have hzero := congrArg
    (fun x : ComplexStarCuntzAlg Bool =>
      star complexStarCuntzO2Carrier.S_left * x * complexStarCuntzO2Carrier.S_left) h
  have hL :
      star complexStarCuntzO2Carrier.S_left *
        complexStarCuntzO2Carrier.leftRangeProjection *
        complexStarCuntzO2Carrier.S_left = 1 := by
    dsimp [CuntzO2Carrier.leftRangeProjection]
    calc star complexStarCuntzO2Carrier.S_left *
          (complexStarCuntzO2Carrier.S_left * star complexStarCuntzO2Carrier.S_left) *
          complexStarCuntzO2Carrier.S_left
        = (star complexStarCuntzO2Carrier.S_left * complexStarCuntzO2Carrier.S_left) *
          (star complexStarCuntzO2Carrier.S_left * complexStarCuntzO2Carrier.S_left) := by
            noncomm_ring
      _ = 1 := by rw [complexStarCuntzO2Carrier.left_isometry, _root_.one_mul]
  have hR :
      star complexStarCuntzO2Carrier.S_left *
        complexStarCuntzO2Carrier.rightRangeProjection *
        complexStarCuntzO2Carrier.S_left = 0 := by
    dsimp [CuntzO2Carrier.rightRangeProjection]
    calc star complexStarCuntzO2Carrier.S_left *
          (complexStarCuntzO2Carrier.S_right * star complexStarCuntzO2Carrier.S_right) *
          complexStarCuntzO2Carrier.S_left
        = (star complexStarCuntzO2Carrier.S_left * complexStarCuntzO2Carrier.S_right) *
          (star complexStarCuntzO2Carrier.S_right * complexStarCuntzO2Carrier.S_left) := by
            noncomm_ring
      _ = 0 := by rw [complexStarCuntzO2Carrier.orthogonal_ranges.1, zero_mul]
  rw [hL, hR] at hzero
  exact one_ne_zero hzero

end LightconeAndClifford55

/-! ## Section 4: Filtered Colimit UHF/CAR Tower ($\mathcal{O}_2^{\mathbb{T}} \cong \varinjlim_n M_{2^n}$) -/

section FilteredColimitUHFTower

/-- The finite-stage matrix embedding `complexStarFiniteStageElement n` packaged as a genuine
`StarAlgHom` `Stage n →⋆ₐ[ℂ] ComplexStarCuntzAlg Bool` (reusing `CuntzComplexStarFiniteStageHom.stageHom`). -/
abbrev complexStarFiniteStageHom (n : ℕ) :
    Stage n →⋆ₐ[ℂ] ComplexStarCuntzAlg Bool :=
  stageHom n

theorem complexStarFiniteStageHom_apply (n : ℕ) (A : Stage n) :
    complexStarFiniteStageHom n A = complexStarFiniteStageElement n A :=
  rfl

/-- Compatibility of `complexStarFiniteStageHom` with the coherent right-extension bond
`GenuineMatrixStageMorphism.bondStarAlgHom`. -/
theorem complexStarFiniteStageHom_bond_compatible (n : ℕ) (A : Stage n) :
    complexStarFiniteStageHom (n + 1)
        (InfoGeometry.Canonical.GenuineMatrixStageMorphism.bondStarAlgHom n A) =
      complexStarFiniteStageHom n A :=
  stageHom_bond n A

/-- Direct-limit lift out of the coherent `BitWord` matrix inductive system into
`ComplexStarCuntzAlg Bool` via `DirectLimitSuperClosureLemmas.directLimitLift`. -/
def complexStarCoherentColimitLift :
    DirectLimitSuperClosure
        (fun n =>
          (InfoGeometry.Canonical.GenuineMatrixStageMorphism.bondStarAlgHom n).toRingHom) →+*
      ComplexStarCuntzAlg Bool :=
  directLimitLift
    (fun n => (InfoGeometry.Canonical.GenuineMatrixStageMorphism.bondStarAlgHom n).toRingHom)
    (fun n => (complexStarFiniteStageHom n).toRingHom)
    (fun n A => complexStarFiniteStageHom_bond_compatible n A)

theorem complexStarCoherentColimitLift_of (n : ℕ) (A : Stage n) :
    complexStarCoherentColimitLift
        (directLimitOf
          (fun m =>
            (InfoGeometry.Canonical.GenuineMatrixStageMorphism.bondStarAlgHom m).toRingHom)
          n A) =
      complexStarFiniteStageElement n A :=
  rfl

/-- `StarAlgHom` out of `Stage n` into `ComplexStarCuntzAlg Bool` compatible with
`bitWordDyadicStarEmbedding`, obtained by transporting `CuntzComplexStarColimitEmbedding.finiteHom`
across `bitWordStageStarAlgEquiv`. -/
def bitWordDyadicStageHom (n : ℕ) :
    Stage n →⋆ₐ[ℂ] ComplexStarCuntzAlg Bool :=
  (finiteHom n).comp (bitWordStageStarAlgEquiv n).toStarAlgHom

/-- Exact compatibility of `bitWordDyadicStageHom` with `bitWordDyadicStarEmbedding`. -/
theorem bitWordDyadicStageHom_compatible (n : ℕ) (A : Stage n) :
    bitWordDyadicStageHom (n + 1) (bitWordDyadicStarEmbedding n A) =
      bitWordDyadicStageHom n A := by
  dsimp [bitWordDyadicStageHom]
  rw [bitWordDyadicStarEmbedding_apply]
  change finiteHom (n + 1)
      (bitWordStageStarAlgEquiv (n + 1)
        ((bitWordStageStarAlgEquiv (n + 1)).symm
          (InfoGeometry.Canonical.CuntzMatrixTraceTower.concreteStep n
            (bitWordStageStarAlgEquiv n A)))) =
    finiteHom n (bitWordStageStarAlgEquiv n A)
  rw [StarAlgEquiv.apply_symm_apply, finiteHom_step]

/-- Compatibility with arbitrary iterated `bitWordStarMap` transitions `i ≤ j`. -/
theorem bitWordDyadicStageHom_starMap {i j : ℕ} (hij : i ≤ j) (A : Stage i) :
    bitWordDyadicStageHom j (bitWordStarMap bitWordDyadicStarData hij A) =
      bitWordDyadicStageHom i A := by
  induction hij with
  | refl =>
      rw [bitWordStarMap_id]
      rfl
  | step hjm ih =>
      rw [bitWordStarMap_succ _ hjm]
      exact (bitWordDyadicStageHom_compatible _ _).trans ih

/-- Direct-limit lift along `bitWordDyadicStarEmbedding` into `ComplexStarCuntzAlg Bool` via
`DirectLimitSuperClosureLemmas.directLimitLift`. -/
def bitWordDyadicColimitLift :
    DirectLimitSuperClosure (fun n => (bitWordDyadicStarEmbedding n).toRingHom) →+*
      ComplexStarCuntzAlg Bool :=
  directLimitLift
    (fun n => (bitWordDyadicStarEmbedding n).toRingHom)
    (fun n => (bitWordDyadicStageHom n).toRingHom)
    (fun n A => bitWordDyadicStageHom_compatible n A)

theorem bitWordDyadicColimitLift_of (n : ℕ) (A : Stage n) :
    bitWordDyadicColimitLift
        (directLimitOf (fun m => (bitWordDyadicStarEmbedding m).toRingHom) n A) =
      bitWordDyadicStageHom n A :=
  rfl

/-- `bitWordDyadicStageHom n` agrees with `complexStarFiniteStageElement n` up to the canonical
finite index permutation between `bitWordIndexEquiv n` and `bitWordFinPowTwoEquiv n`. -/
theorem bitWordDyadicStageHom_eq_finiteStageElement_reindex (n : ℕ) (A : Stage n) :
    bitWordDyadicStageHom n A =
      complexStarFiniteStageElement n
        ((InfoGeometry.Canonical.BitWordComplexCStarTowerNaturalityBridge.stageStarAlgEquiv n).symm
          (bitWordStageStarAlgEquiv n A)) :=
  rfl

/-- All elements in the image of `bitWordDyadicStageHom n` have gauge degree `0`. -/
theorem degreeZero_delta_bitWordDyadicStageHom (n : ℕ) (A : Stage n) :
    degreeZero (delta (bitWordDyadicStageHom n A)) = bitWordDyadicStageHom n A := by
  rw [bitWordDyadicStageHom_eq_finiteStageElement_reindex]
  exact degreeZero_delta_finiteStageElement n _

/-- Prepending a Boolean bit on `BitWord n` to obtain `BitWord (n + 1)`. -/
def prependBitWord {n : ℕ} (b : Bool) (u : BitWord n) : BitWord (n + 1) :=
  Fin.cons b u

private lemma list_ofFn_prependBitWord {n : ℕ} (b : Bool) (u : BitWord n) :
    List.ofFn (prependBitWord b u) = b :: List.ofFn u := by
  simp [prependBitWord, List.ofFn_succ]

/-- Matrix representation of the Kawamura shift `ζ` from `Stage n` to `Stage (n + 1)`. -/
def zetaStageMatrix (n : ℕ) (A : Stage n) : Stage (n + 1) :=
  ∑ u : BitWord n, ∑ v : BitWord n,
    A u v •
      (Matrix.single (prependBitWord false u) (prependBitWord false v) (1 : ℂ) -
        Matrix.single (prependBitWord true u) (prependBitWord true v) (1 : ℂ))

private theorem kawamuraZeta_finiteStageElement (n : ℕ) (A : Stage n) :
    kawamuraZeta complexStarCuntzO2Carrier (complexStarFiniteStageElement n A) =
      complexStarFiniteStageElement (n + 1) (zetaStageMatrix n A) := by
  have hS0 : complexStarCuntzO2Carrier.S_left = Sℂ false := by
    simp [CuntzO2Carrier.S_left, complexStarCuntzO2Carrier]
  have hS1 : complexStarCuntzO2Carrier.S_right = Sℂ true := by
    simp [CuntzO2Carrier.S_right, complexStarCuntzO2Carrier]
  have hbranch : ∀ (b : Bool) (u v : BitWord n),
      Sℂ b * (complexStarWord (List.ofFn u) * star (complexStarWord (List.ofFn v))) * star (Sℂ b) =
        complexStarWord (List.ofFn (prependBitWord b u)) *
          star (complexStarWord (List.ofFn (prependBitWord b v))) := by
    intro b u v
    rw [list_ofFn_prependBitWord, list_ofFn_prependBitWord]
    simp only [complexStarWord, StarMul.star_mul]
    noncomm_ring
  calc kawamuraZeta complexStarCuntzO2Carrier (complexStarFiniteStageElement n A)
      = Sℂ false * complexStarFiniteStageElement n A * star (Sℂ false) -
          Sℂ true * complexStarFiniteStageElement n A * star (Sℂ true) := by
          dsimp [kawamuraZeta]; rw [hS0, hS1]
    _ = ∑ u : BitWord n, ∑ v : BitWord n,
          A u v •
            (complexStarWord (List.ofFn (prependBitWord false u)) *
              star (complexStarWord (List.ofFn (prependBitWord false v))) -
             complexStarWord (List.ofFn (prependBitWord true u)) *
              star (complexStarWord (List.ofFn (prependBitWord true v)))) := by
          unfold complexStarFiniteStageElement
          simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro u _
          apply Finset.sum_congr rfl; intro v _
          have hterm : ∀ c : ℂ,
              Sℂ false * (c • (complexStarWord (List.ofFn u) *
                star (complexStarWord (List.ofFn v)))) * star (Sℂ false) -
              Sℂ true * (c • (complexStarWord (List.ofFn u) *
                star (complexStarWord (List.ofFn v)))) * star (Sℂ true) =
              c • (complexStarWord (List.ofFn (prependBitWord false u)) *
                  star (complexStarWord (List.ofFn (prependBitWord false v))) -
                complexStarWord (List.ofFn (prependBitWord true u)) *
                  star (complexStarWord (List.ofFn (prependBitWord true v)))) := by
            intro c
            simp only [_root_.mul_smul_comm, _root_.smul_mul_assoc,
              hbranch false u v, hbranch true u v, ← smul_sub]
          exact hterm (A u v)
    _ = complexStarFiniteStageElement (n + 1) (zetaStageMatrix n A) := by
          unfold zetaStageMatrix
          change _ = stageMap (n + 1) _
          simp only [map_sum, map_smul, map_sub]
          apply Finset.sum_congr rfl; intro u _
          apply Finset.sum_congr rfl; intro v _
          congr 1
          change _ =
            complexStarFiniteStageElement (n + 1)
              (Matrix.single (prependBitWord false u) (prependBitWord false v) (1 : ℂ)) -
            complexStarFiniteStageElement (n + 1)
              (Matrix.single (prependBitWord true u) (prependBitWord true v) (1 : ℂ))
          rw [complexStarFiniteStageElement_matrixUnit, complexStarFiniteStageElement_matrixUnit]

/-- Explicit matrix in `Stage (k + 1)` realizing `ePlus complexStarCuntzO2Carrier k`. -/
def ePlusStageMatrix : ∀ k : ℕ, Stage (k + 1)
  | 0 => Matrix.single (fun _ : Fin 1 => false) (fun _ : Fin 1 => true) (1 : ℂ)
  | k + 1 => zetaStageMatrix (k + 1) (ePlusStageMatrix k)

/-- Every CAR annihilation generator `ePlus complexStarCuntzO2Carrier k` lies in finite UHF stage
`k + 1`. -/
theorem ePlus_mem_finiteStage (k : ℕ) :
    ePlus complexStarCuntzO2Carrier k =
      complexStarFiniteStageElement (k + 1) (ePlusStageMatrix k) := by
  induction k with
  | zero =>
      rw [ePlus_zero, ePlusStageMatrix, complexStarFiniteStageElement_matrixUnit]
      have h0 : List.ofFn (fun _ : Fin 1 => false) = [false] := by simp
      have h1 : List.ofFn (fun _ : Fin 1 => true) = [true] := by simp
      rw [h0, h1]
      simp [CuntzO2Carrier.S_left, CuntzO2Carrier.S_right, complexStarCuntzO2Carrier,
        complexStarWord]
  | succ k ih =>
      rw [ePlus_succ, ih, ePlusStageMatrix, kawamuraZeta_finiteStageElement]

/-- Every CAR creation generator `eMinus complexStarCuntzO2Carrier k` lies in finite UHF stage
`k + 1`. -/
theorem eMinus_mem_finiteStage (k : ℕ) :
    eMinus complexStarCuntzO2Carrier k =
      complexStarFiniteStageElement (k + 1) (star (ePlusStageMatrix k)) := by
  rw [← star_ePlus, ePlus_mem_finiteStage k]
  change star (stageHom (k + 1) (ePlusStageMatrix k)) = stageHom (k + 1) (star (ePlusStageMatrix k))
  exact (map_star (stageHom (k + 1)) (ePlusStageMatrix k)).symm

/-- Every CAR generator `ePlus` and `eMinus` lies in the gauge-invariant degree-`0` subalgebra
`degreeZero (delta x) = x` and in the `directLimitLift` image of stage `k + 1`. -/
theorem ePlus_eMinus_gaugeDegreeZero_and_colimit (k : ℕ) :
    degreeZero (delta (ePlus complexStarCuntzO2Carrier k)) = ePlus complexStarCuntzO2Carrier k ∧
    degreeZero (delta (eMinus complexStarCuntzO2Carrier k)) = eMinus complexStarCuntzO2Carrier k ∧
    ePlus complexStarCuntzO2Carrier k =
      complexStarCoherentColimitLift
        (directLimitOf
          (fun m =>
            (InfoGeometry.Canonical.GenuineMatrixStageMorphism.bondStarAlgHom m).toRingHom)
          (k + 1) (ePlusStageMatrix k)) ∧
    eMinus complexStarCuntzO2Carrier k =
      complexStarCoherentColimitLift
        (directLimitOf
          (fun m =>
            (InfoGeometry.Canonical.GenuineMatrixStageMorphism.bondStarAlgHom m).toRingHom)
          (k + 1) (star (ePlusStageMatrix k))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ePlus_mem_finiteStage k]
    exact degreeZero_delta_finiteStageElement (k + 1) (ePlusStageMatrix k)
  · rw [eMinus_mem_finiteStage k]
    exact degreeZero_delta_finiteStageElement (k + 1) (star (ePlusStageMatrix k))
  · rw [ePlus_mem_finiteStage k, complexStarCoherentColimitLift_of]
  · rw [eMinus_mem_finiteStage k, complexStarCoherentColimitLift_of]

end FilteredColimitUHFTower

/-! ## Section 5: Bott Mod-8 Periodicity, Para-Kähler $n \equiv 1 \pmod 4$ Slot, & Hurwitz–Bott Intersection -/

section BottAndHurwitzSection

private def liftGradedAlgEquivKoszul {X₁ X₂ Y₁ Y₂ : Z2GradedAlgebra.{0, 0} ℝ}
    (eX : GradedAlgEquiv X₁ X₂) (eY : GradedAlgEquiv Y₁ Y₂) :
    GradedAlgEquiv (X₁.koszulTensor Y₁) (X₂.koszulTensor Y₂) :=
  ⟨gradedTensorCongr eX.1 eY.1 eX.2.1 eY.2.1 eX.2.2 eY.2.2,
    fun k _ h => gradedTensorCongr_mem_totalGrading eX.1 eY.1 eX.2.1 eY.2.1 eX.2.2 eY.2.2 k h,
    fun k _ h => by
      have h' :
          ((gradedTensorCongr eX.1 eY.1 eX.2.1 eY.2.1 eX.2.2 eY.2.2).symm
            : (X₂.koszulTensor Y₂).Carrier → (X₁.koszulTensor Y₁).Carrier) =
            gradedTensorCongr eX.1.symm eY.1.symm eX.2.2 eY.2.2 eX.2.1 eY.2.1 := by
        ext z
        rfl
      change (gradedTensorCongr eX.1 eY.1 eX.2.1 eY.2.1 eX.2.2 eY.2.2).symm _ ∈ _
      rw [h']
      exact gradedTensorCongr_mem_totalGrading eX.1.symm eY.1.symm eX.2.2 eY.2.2 eX.2.1 eY.2.1 k h⟩

/-- Neutral split factorization of `Cl(5,5)` across the Bott mod-8 period boundary:
$\mathrm{Cl}(5,5) \cong_{\mathrm{gr}} \mathrm{Cl}(4,4) \hat{\otimes} \mathrm{Cl}(1,1)$. -/
def cl55GradedEquivCl44KoszulCl11 :
    GradedAlgEquiv (clPQGraded 5 5) ((clPQGraded 4 4).koszulTensor (clPQGraded 1 1)) :=
  clPQ_add_graded 4 1 4 1

/-- Graded supermatrix equivalence $\mathrm{Cl}(5,5) \cong_{\mathrm{gr}} M_{16|16}(\mathbb{R})$. -/
def cl55_graded_equiv_superMat16_16 :
    GradedAlgEquiv (clPQGraded 5 5) (superMatAlg 16 16) :=
  (clPQ_succ_succ_graded 4 4).trans
    ((liftGradedAlgEquivKoszul (GradedAlgEquiv.refl (superMatAlg 1 1)) cl44GradedEquivMat88).trans
      (Classical.choice (superMatAlg_koszulTensor_equiv 1 1 8 8)))

/-- Ungraded `ℝ`-algebra isomorphism `ClPQ 5 5 ≃ₐ[ℝ] Matrix (Fin 32) (Fin 32) ℝ`. -/
def cl55EquivMat32 : ClPQ 5 5 ≃ₐ[ℝ] Matrix (Fin 32) (Fin 32) ℝ :=
  cl55_graded_equiv_superMat16_16.1

private def mat32E01 : Matrix (Fin 32) (Fin 32) ℝ :=
  Matrix.single (0 : Fin 32) (1 : Fin 32) (1 : ℝ)

private def mat32E10 : Matrix (Fin 32) (Fin 32) ℝ :=
  Matrix.single (1 : Fin 32) (0 : Fin 32) (1 : ℝ)

/-- **OpenGauss T16 Closed Non-Commutativity Witness for `Matrix (Fin 32) (Fin 32) ℝ`:**
`mat32E01 * mat32E10 ≠ mat32E10 * mat32E01`. -/
theorem mat32_noncomm_witness :
    mat32E01 * mat32E10 ≠ mat32E10 * mat32E01 := by
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 32) (Fin 32) ℝ => M 0 0) h
  simp [mat32E01, mat32E10, Matrix.mul_apply, Matrix.single_apply] at h00

/-- Every neutral split Clifford algebra `Cl(n,n)` has trivial real Brauer-Wall class
in `ZMod 8`. -/
theorem clNN_bw_zero (n : ℕ) :
    cliffordBWEquivZMod8 (⟦(n, n)⟧ : CliffordBWReal) = 0 := by
  change (n : ZMod 8) - (n : ZMod 8) = 0
  exact sub_self (n : ZMod 8)

/-- Bitstream Bott-period transition marker:
`k ∈ {0, 1, 2, 3}` fills the 1st Bott period `ClPQ 4 4` (`finrank = 256`, spinor `16`,
`superMatAlg 8 8`), while `k = 4` crosses into Cycle 2 `ClPQ 5 5` (`finrank = 1024`,
spinor `32 = 16 + 16`, `superMatAlg 16 16`, and depth-2 `TripotentFrame` inside
`LightconeCAR5`). -/
theorem bott_bitstream_cycle1_vs_cycle2 :
    Module.finrank ℝ (ClPQ 4 4) = 256 ∧
    Module.finrank ℝ (ClPQ 5 5) = 1024 ∧
    (2 ^ 4 = 16 ∧ 2 ^ 5 = 32 ∧ 16 + 16 = 32) ∧
    Nonempty (GradedAlgEquiv (clPQGraded 4 4) (superMatAlg 8 8)) ∧
    Nonempty (GradedAlgEquiv (clPQGraded 5 5) (superMatAlg 16 16)) ∧
    (cliffordBWEquivZMod8 (⟦(4, 4)⟧ : CliffordBWReal) = 0 ∧
      cliffordBWEquivZMod8 (⟦(5, 5)⟧ : CliffordBWReal) = 0) ∧
    ((complexStarModeTripotentFrame 0 1).J *
      (complexStarModeTripotentFrame 0 1).J *
      (complexStarModeTripotentFrame 0 1).J =
      (complexStarModeTripotentFrame 0 1).J) ∧
    ((complexStarModeTripotentFrame 0 1).Pp * (complexStarModeTripotentFrame 0 1).Pp =
      (complexStarModeTripotentFrame 0 1).Pp) := by
  refine ⟨?_, ?_, ?_, ⟨cl44GradedEquivMat88⟩, ⟨cl55_graded_equiv_superMat16_16⟩,
    ⟨clNN_bw_zero 4, clNN_bw_zero 5⟩,
    (complexStarModeTripotentFrame 0 1).tripotent_cube,
    (complexStarModeTripotentFrame 0 1).hpp⟩
  · simpa using (clPQ_finrank 4 4).2
  · simpa using (clPQ_finrank 5 5).2
  · norm_num

/-! ### Para-Kähler $n \equiv 1 \pmod 4$ Slot, 16-Dim `EvenSpinor`, & Symmetric Bilinear `γ` -/

/-- Even spinor sector $\Lambda^{\mathrm{even}}(V_5) \le \Lambda^*(V_5) = \mathrm{Spinor}$. -/
abbrev EvenSpinor : Submodule ℝ Spinor :=
  CliffordAlgebra.evenOdd (0 : QuadraticForm ℝ V5) 0

/-- Odd spinor sector $\Lambda^{\mathrm{odd}}(V_5) \le \Lambda^*(V_5) = \mathrm{Spinor}$. -/
abbrev OddSpinor : Submodule ℝ Spinor :=
  CliffordAlgebra.evenOdd (0 : QuadraticForm ℝ V5) 1

private def b5 : Module.Basis (Fin 5) ℝ V5 :=
  Pi.basisFun ℝ (Fin 5)

private def bExt : Module.Basis (Finset (Fin 5)) ℝ Spinor :=
  b5.ExteriorAlgebra

private lemma exteriorPower_le_evenOdd (k : ℕ) :
    (⋀[ℝ]^k V5) ≤ CliffordAlgebra.evenOdd (0 : QuadraticForm ℝ V5) (k : ZMod 2) := by
  change LinearMap.range (ExteriorAlgebra.ι ℝ : V5 →ₗ[ℝ] Spinor) ^ k ≤
    ⨆ j : { n : ℕ // (n : ZMod 2) = (k : ZMod 2) },
      LinearMap.range (CliffordAlgebra.ι (0 : QuadraticForm ℝ V5)) ^ (j : ℕ)
  exact le_iSup (fun j : { n : ℕ // (n : ZMod 2) = (k : ZMod 2) } =>
    LinearMap.range (CliffordAlgebra.ι (0 : QuadraticForm ℝ V5)) ^ (j : ℕ)) ⟨k, rfl⟩

private lemma bExt_mem_exteriorPower (s : Finset (Fin 5)) :
    bExt s ∈ (⋀[ℝ]^s.card V5) := by
  rw [bExt, ExteriorAlgebra.basis_apply]
  exact ExteriorAlgebra.ιMulti_range ℝ s.card (Set.mem_range_self _)

private lemma bExt_mem_evenSpinor {s : Finset (Fin 5)} (hs : Even s.card) :
    bExt s ∈ EvenSpinor := by
  have hcast : (s.card : ZMod 2) = 0 :=
    (ZMod.natCast_eq_zero_iff s.card 2).mpr (even_iff_two_dvd.mp hs)
  have hmem := exteriorPower_le_evenOdd s.card (bExt_mem_exteriorPower s)
  rwa [hcast] at hmem

private lemma bExt_mem_oddSpinor {s : Finset (Fin 5)} (hs : Odd s.card) :
    bExt s ∈ OddSpinor := by
  rcases hs with ⟨m, hm⟩
  have hcast : (s.card : ZMod 2) = 1 := by
    rw [hm, two_mul, Nat.cast_add, ← two_mul]
    simp [show (2 : ZMod 2) = 0 by decide]
  have hmem := exteriorPower_le_evenOdd s.card (bExt_mem_exteriorPower s)
  rwa [hcast] at hmem

/-- The total `Spinor` space has real dimension `32`. -/
theorem spinor_finrank : Module.finrank ℝ Spinor = 32 := by
  rw [Module.finrank_eq_card_basis bExt, Fintype.card_finset, Fintype.card_fin]
  norm_num

/-- The even spinor sector `EvenSpinor` has real dimension `16`. -/
theorem evenSpinor_finrank : Module.finrank ℝ EvenSpinor = 16 := by
  have : FiniteDimensional ℝ Spinor := Module.Finite.of_basis bExt
  have hcompl : IsCompl EvenSpinor OddSpinor :=
    CliffordAlgebra.evenOdd_isCompl (0 : QuadraticForm ℝ V5)
  have hsum : Module.finrank ℝ EvenSpinor + Module.finrank ℝ OddSpinor = 32 := by
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq EvenSpinor OddSpinor
    rw [hcompl.sup_eq_top, hcompl.inf_eq_bot, finrank_top, finrank_bot, add_zero,
      spinor_finrank] at hsup
    exact hsup.symm
  have hevenCard : Fintype.card { s : Finset (Fin 5) // Even s.card } = 16 := by decide
  have hoddCard : Fintype.card { s : Finset (Fin 5) // Odd s.card } = 16 := by decide
  let famE : { s : Finset (Fin 5) // Even s.card } → EvenSpinor :=
    fun s => ⟨bExt s.1, bExt_mem_evenSpinor s.2⟩
  let famO : { s : Finset (Fin 5) // Odd s.card } → OddSpinor :=
    fun s => ⟨bExt s.1, bExt_mem_oddSpinor s.2⟩
  have hliE : LinearIndependent ℝ famE := by
    have h1 : LinearIndependent ℝ (fun s : { s : Finset (Fin 5) // Even s.card } => bExt s.1) :=
      bExt.linearIndependent.comp Subtype.val Subtype.val_injective
    exact h1.of_comp EvenSpinor.subtype
  have hliO : LinearIndependent ℝ famO := by
    have h1 : LinearIndependent ℝ (fun s : { s : Finset (Fin 5) // Odd s.card } => bExt s.1) :=
      bExt.linearIndependent.comp Subtype.val Subtype.val_injective
    exact h1.of_comp OddSpinor.subtype
  have hgeE : 16 ≤ Module.finrank ℝ EvenSpinor := by
    simpa [hevenCard] using hliE.fintype_card_le_finrank
  have hgeO : 16 ≤ Module.finrank ℝ OddSpinor := by
    simpa [hoddCard] using hliO.fintype_card_le_finrank
  omega

private lemma evenSpinor_eq_span_bExt :
    (⊤ : Submodule ℝ EvenSpinor) =
      Submodule.span ℝ
        (Set.range fun s : { s : Finset (Fin 5) // Even s.card } =>
          (⟨bExt s.1, bExt_mem_evenSpinor s.2⟩ : EvenSpinor)) := by
  have : FiniteDimensional ℝ Spinor := Module.Finite.of_basis bExt
  let famE : { s : Finset (Fin 5) // Even s.card } → EvenSpinor :=
    fun s => ⟨bExt s.1, bExt_mem_evenSpinor s.2⟩
  have hliE : LinearIndependent ℝ famE :=
    (bExt.linearIndependent.comp Subtype.val Subtype.val_injective).of_comp EvenSpinor.subtype
  have hevenCard : Fintype.card { s : Finset (Fin 5) // Even s.card } = 16 := by decide
  have hfr : Module.finrank ℝ (Submodule.span ℝ (Set.range famE)) =
      Module.finrank ℝ (⊤ : Submodule ℝ EvenSpinor) := by
    rw [finrank_span_eq_card hliE, hevenCard, finrank_top, evenSpinor_finrank]
  exact (Submodule.eq_of_le_of_finrank_eq le_top hfr).symm

/-- Arithmetic & Grassmannian slot identity at `n = 5 ≡ 1 (mod 4)`:
`Sym²(16_+) = 10_v ⊕ 126_{5+}` (`136 = 10 + 126`) and `dim OG^+(5,10) = 10`. -/
theorem paraKahler_sym2_split_n5 (p : { p : ℙ ℝ Spinor // p ∈ ProjectivePureSpinor }) :
    5 % 4 = 1 ∧
    Module.finrank ℝ EvenSpinor = 2 ^ (5 - 1) ∧
    Nat.choose (2 ^ (5 - 1) + 1) 2 = 136 ∧
    136 = 2 * 5 + (Nat.choose (2 * 5) 5) / 2 ∧
    5 * (5 - 1) / 2 = 10 ∧
    Module.finrank ℝ NeutralSpace = 2 * 5 ∧
    Module.finrank ℝ (projectivePureSpinorGrassmannianPoint p).1 = 5 ∧
    BudinichSpinorsNullVectors.IsTotallyNull neutralPairing
      (projectivePureSpinorGrassmannianPoint p).1 := by
  refine ⟨by norm_num, ?_, by decide, by decide, by norm_num, ?_,
    projectivePureSpinorGrassmannianPoint_finrank p,
    projectivePureSpinorGrassmannianPoint_totallyNull p⟩
  · simpa using evenSpinor_finrank
  · exact neutralSpace_finrank

/-- Top-degree (`Λ^5`) volume coefficient functional on `Spinor = ExteriorAlgebra ℝ V5`. -/
def topCoeff : Spinor →ₗ[ℝ] ℝ :=
  (Finsupp.lapply Finset.univ).comp bExt.repr.toLinearMap

@[simp] theorem topCoeff_bExt (s : Finset (Fin 5)) :
    topCoeff (bExt s) = if s = Finset.univ then 1 else 0 := by
  simp [topCoeff, bExt, Finsupp.single_apply]

private lemma topCoeff_of_mem_exteriorPower {k : ℕ} (hk : k ≠ 5) {x : Spinor}
    (hx : x ∈ (⋀[ℝ]^k V5)) : topCoeff x = 0 := by
  let : DirectSum.Decomposition (fun i : ℕ => ⋀[ℝ]^i V5) :=
    GradedRing.toDecomposition (self := ExteriorAlgebra.gradedAlgebra ℝ V5)
  have hdec : DirectSum.decompose (fun i : ℕ => ⋀[ℝ]^i V5) x 5 = 0 := by
    rw [DirectSum.decompose_of_mem _ hx, DirectSum.of_eq_of_ne]
    exact hk.symm
  have hsum : x = ∑ s : Finset (Fin 5), bExt.repr x s • bExt s :=
    (bExt.sum_repr x).symm
  have hcard5 : (Finset.univ : Finset (Fin 5)).card = 5 := by decide
  have hpow : (⋀[ℝ]^((Finset.univ : Finset (Fin 5)).card) V5) = (⋀[ℝ]^5 V5) := by
    rw [hcard5]
  have hmem_univ : bExt Finset.univ ∈ (⋀[ℝ]^5 V5) :=
    hpow ▸ bExt_mem_exteriorPower Finset.univ
  have hmem : bExt.repr x Finset.univ • bExt Finset.univ ∈ (⋀[ℝ]^5 V5) :=
    Submodule.smul_mem _ _ hmem_univ
  have hdec_sum : DirectSum.decompose (fun i : ℕ => ⋀[ℝ]^i V5) x 5 =
      ⟨bExt.repr x Finset.univ • bExt Finset.univ, hmem⟩ := by
    conv_lhs => rw [hsum]
    have hmap_sum :
        DirectSum.decompose (fun i : ℕ => ⋀[ℝ]^i V5)
          (∑ s : Finset (Fin 5), bExt.repr x s • bExt s) =
        ∑ s : Finset (Fin 5),
          DirectSum.decompose (fun i : ℕ => ⋀[ℝ]^i V5) (bExt.repr x s • bExt s) :=
      map_sum (DirectSum.decomposeAddEquiv (fun i : ℕ => ⋀[ℝ]^i V5)) _ Finset.univ
    rw [hmap_sum, DirectSum.sum_apply, Finset.sum_eq_single Finset.univ]
    · rw [DirectSum.decompose_of_mem _ hmem]
      ext
      simp
    · intro s _ hs
      have hs5 : s.card ≠ 5 := by
        intro hc
        apply hs
        exact Finset.eq_univ_of_card s (by simpa using hc)
      have hmems : bExt.repr x s • bExt s ∈ (⋀[ℝ]^s.card V5) :=
        Submodule.smul_mem _ _ (bExt_mem_exteriorPower s)
      rw [DirectSum.decompose_of_mem _ hmems]
      ext
      simp [DirectSum.of_apply, hs5]
    · intro h
      exact absurd (Finset.mem_univ Finset.univ) h
  rw [hdec_sum] at hdec
  have hcoe := congrArg Subtype.val hdec
  change bExt.repr x Finset.univ • bExt Finset.univ = 0 at hcoe
  rcases smul_eq_zero.mp hcoe with h0 | h0
  · exact h0
  · exact absurd h0 (bExt.ne_zero Finset.univ)

private lemma exteriorPower_gt_five_eq_bot {k : ℕ} (hk : 5 < k) :
    (⋀[ℝ]^k V5) = ⊥ := by
  have hempty : IsEmpty (Set.powersetCard (Fin 5) k) := by
    refine ⟨fun s => ?_⟩
    have hle : s.val.card ≤ 5 := by
      simpa using s.val.card_le_univ
    have hcard : s.val.card = k := s.2
    exact absurd (hk.trans_le (hcard ▸ hle)) (lt_irrefl _)
  have hfr : Module.finrank ℝ (⋀[ℝ]^k V5) = 0 := by
    rw [Module.finrank_eq_card_basis (b5.exteriorPower k)]
    exact Fintype.card_eq_zero
  exact Submodule.finrank_eq_zero.mp hfr

private lemma reverse_list_prod_ι (l : List V5) :
    CliffordAlgebra.reverse ((l.map (ExteriorAlgebra.ι ℝ)).prod) =
      (l.reverse.map (ExteriorAlgebra.ι ℝ)).prod := by
  induction l with
  | nil => simp
  | cons v l ih =>
      simp only [List.map_cons, List.prod_cons, List.reverse_cons, List.map_append,
        List.prod_append, List.map_nil, List.prod_nil]
      rw [CliffordAlgebra.reverse.map_mul, CliffordAlgebra.reverse_ι, ih]
      change (List.map (ExteriorAlgebra.ι ℝ) l.reverse).prod * ExteriorAlgebra.ι ℝ v =
        (List.map (ExteriorAlgebra.ι ℝ) l.reverse).prod * (ExteriorAlgebra.ι ℝ v * 1)
      rw [_root_.mul_one]

private lemma reverse_ιMulti {k : ℕ} (f : Fin k → V5) :
    CliffordAlgebra.reverse (ExteriorAlgebra.ιMulti ℝ k f) =
      ExteriorAlgebra.ιMulti ℝ k (f ∘ Fin.rev) := by
  have hl1 : (List.ofFn fun i => ExteriorAlgebra.ι ℝ (f i)) =
      (List.ofFn f).map (ExteriorAlgebra.ι ℝ) :=
    List.map_ofFn.symm
  have hl2 : (List.ofFn fun i => ExteriorAlgebra.ι ℝ ((f ∘ Fin.rev) i)) =
      (List.ofFn (f ∘ Fin.rev)).map (ExteriorAlgebra.ι ℝ) :=
    List.map_ofFn.symm
  have hrev : (List.ofFn f).reverse = List.ofFn (f ∘ Fin.rev) := by
    refine List.ext_getElem (by simp) (fun i h1 h2 => ?_)
    simp only [List.getElem_reverse, List.getElem_ofFn, List.length_ofFn, Function.comp_apply]
    congr 1
    ext
    simp only [Fin.val_rev]
    omega
  rw [ExteriorAlgebra.ιMulti_apply, ExteriorAlgebra.ιMulti_apply, hl1, hl2,
    reverse_list_prod_ι, hrev]

private def finRevPerm (k : ℕ) : Equiv.Perm (Fin k) where
  toFun := Fin.rev
  invFun := Fin.rev
  left_inv := Fin.rev_rev
  right_inv := Fin.rev_rev

private lemma bExt_reverse (s : Finset (Fin 5)) :
    CliffordAlgebra.reverse (bExt s) =
      (Equiv.Perm.sign (finRevPerm s.card)) • bExt s := by
  rw [bExt, ExteriorAlgebra.basis_apply]
  let p := (Set.powersetCard.prodEquiv.symm s).2
  change CliffordAlgebra.reverse (ExteriorAlgebra.ιMulti ℝ s.card
    (b5 ∘ Set.powersetCard.ofFinEmbEquiv.symm p)) =
    (Equiv.Perm.sign (finRevPerm s.card)) •
      ExteriorAlgebra.ιMulti ℝ s.card (b5 ∘ Set.powersetCard.ofFinEmbEquiv.symm p)
  rw [reverse_ιMulti]
  have hperm := AlternatingMap.map_perm (ExteriorAlgebra.ιMulti ℝ s.card (M := V5))
    (b5 ∘ Set.powersetCard.ofFinEmbEquiv.symm p) (finRevPerm s.card)
  simpa [finRevPerm, Function.comp_assoc] using hperm

/-- `topCoeff` is invariant under Clifford reversion `CliffordAlgebra.reverse` because
$5 \cdot 4 / 2 = 10$ is even (`Equiv.Perm.sign (finRevPerm 5) = 1`). -/
theorem topCoeff_reverse (x : Spinor) :
    topCoeff (CliffordAlgebra.reverse x) = topCoeff x := by
  have hsum : x = ∑ s : Finset (Fin 5), bExt.repr x s • bExt s :=
    (bExt.sum_repr x).symm
  conv_lhs => rw [hsum]
  conv_rhs => rw [hsum]
  simp only [map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro s _
  simp only [bExt_reverse]
  by_cases hs : s = Finset.univ
  · subst hs
    have hsign : Equiv.Perm.sign (finRevPerm (Finset.univ : Finset (Fin 5)).card) = 1 := by
      decide
    rw [hsign]
    simp
  · simp [hs]

private lemma topCoeff_reverse_wedge_symm (v : V5) (x y : Spinor) :
    topCoeff (CliffordAlgebra.reverse x * (wedge v y)) =
      topCoeff (CliffordAlgebra.reverse y * (wedge v x)) := by
  rw [← topCoeff_reverse (CliffordAlgebra.reverse x * (wedge v y))]
  simp only [wedge_apply, CliffordAlgebra.reverse.map_mul, CliffordAlgebra.reverse_ι]
  change topCoeff (CliffordAlgebra.reverse y * ExteriorAlgebra.ι ℝ v *
    CliffordAlgebra.reverse (CliffordAlgebra.reverse x)) =
    topCoeff (CliffordAlgebra.reverse y * (ExteriorAlgebra.ι ℝ v * x))
  rw [CliffordAlgebra.reverse_involutive x, _root_.mul_assoc]

private lemma contract_ιMulti_mem (α : Module.Dual ℝ V5) :
    ∀ (k : ℕ) (v : Fin k → V5),
      contract α (ExteriorAlgebra.ιMulti ℝ k v) ∈ (⋀[ℝ]^(k - 1) V5)
  | 0, _ => by
      simp [ExteriorAlgebra.ιMulti_apply, contract]
  | k + 1, v => by
      rw [ExteriorAlgebra.ιMulti_succ_apply]
      change contract α (wedge (v 0) (ExteriorAlgebra.ιMulti ℝ k (Matrix.vecTail v))) ∈ (⋀[ℝ]^k V5)
      rw [contract_wedge]
      refine Submodule.sub_mem _ ?_ ?_
      · exact Submodule.smul_mem _ _ (ExteriorAlgebra.ιMulti_range ℝ k (Set.mem_range_self _))
      · cases k with
        | zero =>
            simp [ExteriorAlgebra.ιMulti_apply, contract]
        | succ m =>
            have ih := contract_ιMulti_mem α (m + 1) (Matrix.vecTail v)
            change ExteriorAlgebra.ι ℝ (v 0) *
                contract α (ExteriorAlgebra.ιMulti ℝ (m + 1) (Matrix.vecTail v)) ∈
              (⋀[ℝ]^(m + 1) V5)
            have h1 : ExteriorAlgebra.ι ℝ (v 0) ∈ (⋀[ℝ]^1 V5) := by
              rw [ExteriorAlgebra.exteriorPower, pow_one]
              exact LinearMap.mem_range_self _ _
            have hmul : ExteriorAlgebra.ι ℝ (v 0) *
                contract α (ExteriorAlgebra.ιMulti ℝ (m + 1) (Matrix.vecTail v)) ∈
                (⋀[ℝ]^(1 + m) V5) :=
              SetLike.GradedMul.mul_mem h1 ih
            rwa [Nat.add_comm 1 m] at hmul

private lemma contract_bExt_mem (α : Module.Dual ℝ V5) (s : Finset (Fin 5)) :
    contract α (bExt s) ∈ (⋀[ℝ]^(s.card - 1) V5) := by
  rw [bExt, ExteriorAlgebra.basis_apply]
  exact contract_ιMulti_mem α s.card _

private lemma contract_mul_of_even (α : Module.Dual ℝ V5) {x : Spinor} (hx : x ∈ EvenSpinor) :
    ∀ y : Spinor, contract α (x * y) = contract α x * y + x * contract α y := by
  refine CliffordAlgebra.even_induction (Q := (0 : QuadraticForm ℝ V5))
    (motive := fun x _ => ∀ y : Spinor, contract α (x * y) = contract α x * y + x * contract α y)
    ?_ ?_ ?_ x hx
  · intro r y
    have hc : contract α (algebraMap ℝ Spinor r) = 0 := by
      rw [Algebra.algebraMap_eq_smul_one, map_smul]
      simp [contract]
    rw [hc, zero_mul, zero_add]
    change contract α (algebraMap ℝ Spinor r * y) = algebraMap ℝ Spinor r * contract α y
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, _root_.one_mul, map_smul,
      smul_mul_assoc, _root_.one_mul]
  · intro a b _ _ iha ihb y
    rw [add_mul, map_add, map_add, add_mul, add_mul, iha y, ihb y]
    abel
  · intro m₁ m₂ z _ ih y
    have hpair : ∀ w : Spinor,
        contract α (ExteriorAlgebra.ι ℝ m₁ * ExteriorAlgebra.ι ℝ m₂ * w) =
          contract α (ExteriorAlgebra.ι ℝ m₁ * ExteriorAlgebra.ι ℝ m₂) * w +
            (ExteriorAlgebra.ι ℝ m₁ * ExteriorAlgebra.ι ℝ m₂) * contract α w := by
      intro w
      rw [_root_.mul_assoc]
      change contract α (wedge m₁ (wedge m₂ w)) =
        contract α (wedge m₁ (ExteriorAlgebra.ι ℝ m₂)) * w +
          (ExteriorAlgebra.ι ℝ m₁ * ExteriorAlgebra.ι ℝ m₂) * contract α w
      have h1 : contract α (1 : Spinor) = 0 := by simp [contract]
      have hm2 : contract α (ExteriorAlgebra.ι ℝ m₂) = α m₂ • (1 : Spinor) := by
        rw [← _root_.mul_one (ExteriorAlgebra.ι ℝ m₂), ← wedge_apply, contract_wedge, h1,
          wedge_apply, mul_zero, sub_zero]
      change contract α (wedge m₁ (wedge m₂ w)) =
        contract α (wedge m₁ (ExteriorAlgebra.ι ℝ m₂)) * w +
          (ExteriorAlgebra.ι ℝ m₁ * ExteriorAlgebra.ι ℝ m₂) * contract α w
      rw [contract_wedge, contract_wedge, contract_wedge]
      simp only [wedge_apply]
      rw [hm2, sub_mul, smul_mul_assoc, mul_smul_comm, _root_.mul_one, smul_mul_assoc,
        mul_sub, mul_smul_comm]
      noncomm_ring
    rw [_root_.mul_assoc, hpair (z * y), ih y, hpair z, mul_add, add_mul]
    noncomm_ring

private lemma evenSpinor_comm {x : Spinor} (hx : x ∈ EvenSpinor) (y : Spinor) :
    x * y = y * x := by
  have himul : ∀ m₁ m₂ : V5, ∀ z : Spinor,
      (ExteriorAlgebra.ι ℝ m₁ * ExteriorAlgebra.ι ℝ m₂) * z =
        z * (ExteriorAlgebra.ι ℝ m₁ * ExteriorAlgebra.ι ℝ m₂) := by
    intro m₁ m₂ z
    induction z using CliffordAlgebra.induction with
    | algebraMap r =>
        change (ExteriorAlgebra.ι ℝ m₁ * ExteriorAlgebra.ι ℝ m₂) * algebraMap ℝ Spinor r =
          algebraMap ℝ Spinor r * (ExteriorAlgebra.ι ℝ m₁ * ExteriorAlgebra.ι ℝ m₂)
        exact (Algebra.commutes r _).symm
    | ι v =>
        have h1 : ExteriorAlgebra.ι ℝ m₂ * ExteriorAlgebra.ι ℝ v =
            -(ExteriorAlgebra.ι ℝ v * ExteriorAlgebra.ι ℝ m₂) :=
          eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap m₂ v)
        have h2 : ExteriorAlgebra.ι ℝ m₁ * ExteriorAlgebra.ι ℝ v =
            -(ExteriorAlgebra.ι ℝ v * ExteriorAlgebra.ι ℝ m₁) :=
          eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap m₁ v)
        change (ExteriorAlgebra.ι ℝ m₁ * ExteriorAlgebra.ι ℝ m₂) * ExteriorAlgebra.ι ℝ v =
          ExteriorAlgebra.ι ℝ v * (ExteriorAlgebra.ι ℝ m₁ * ExteriorAlgebra.ι ℝ m₂)
        rw [_root_.mul_assoc, h1, mul_neg, ← _root_.mul_assoc, h2, neg_mul, neg_neg,
          _root_.mul_assoc]
    | add a b iha ihb => rw [mul_add, add_mul, iha, ihb]
    | mul a b iha ihb => rw [← _root_.mul_assoc, iha, _root_.mul_assoc, ihb, ← _root_.mul_assoc]
  refine CliffordAlgebra.even_induction (Q := (0 : QuadraticForm ℝ V5))
    (motive := fun x _ => x * y = y * x) ?_ ?_ ?_ x hx
  · intro r
    change algebraMap ℝ Spinor r * y = y * algebraMap ℝ Spinor r
    exact Algebra.commutes r y
  · intro a b _ _ iha ihb
    rw [add_mul, mul_add, iha, ihb]
  · intro m₁ m₂ z _ ih
    calc (ExteriorAlgebra.ι ℝ m₁ * ExteriorAlgebra.ι ℝ m₂ * z) * y
        = (ExteriorAlgebra.ι ℝ m₁ * ExteriorAlgebra.ι ℝ m₂) * (z * y) := by rw [_root_.mul_assoc]
      _ = (z * y) * (ExteriorAlgebra.ι ℝ m₁ * ExteriorAlgebra.ι ℝ m₂) := himul m₁ m₂ (z * y)
      _ = (y * z) * (ExteriorAlgebra.ι ℝ m₁ * ExteriorAlgebra.ι ℝ m₂) := by rw [ih]
      _ = y * (z * (ExteriorAlgebra.ι ℝ m₁ * ExteriorAlgebra.ι ℝ m₂)) := by rw [_root_.mul_assoc]
      _ = y * ((ExteriorAlgebra.ι ℝ m₁ * ExteriorAlgebra.ι ℝ m₂) * z) := by
            rw [← himul m₁ m₂ z]

private lemma topCoeff_reverse_contract_bExt_symm (α : Module.Dual ℝ V5)
    {s t : Finset (Fin 5)} (hs : Even s.card) (ht : Even t.card) :
    topCoeff (CliffordAlgebra.reverse (bExt s) * contract α (bExt t)) =
      topCoeff (CliffordAlgebra.reverse (bExt t) * contract α (bExt s)) := by
  have hs_le : s.card ≤ 5 := by simpa using s.card_le_univ
  have ht_le : t.card ≤ 5 := by simpa using t.card_le_univ
  rcases hs with ⟨a, ha⟩
  rcases ht with ⟨b, hb⟩
  have ha_cases : a = 0 ∨ a = 1 ∨ a = 2 := by omega
  have hb_cases : b = 0 ∨ b = 1 ∨ b = 2 := by omega
  have hrev2 : Equiv.Perm.sign (finRevPerm 2) = -1 := by decide
  have hrev4 : Equiv.Perm.sign (finRevPerm 4) = 1 := by decide
  have hc0 : ∀ {u : Finset (Fin 5)}, u.card = 0 → contract α (bExt u) = 0 := by
    intro u hu
    have hu0 : u = ∅ := Finset.card_eq_zero.mp hu
    subst hu0
    have h1 : bExt ∅ = 1 := by
      rw [bExt, ExteriorAlgebra.basis_apply]
      simp [ExteriorAlgebra.ιMulti_apply]
    rw [h1]
    simp [contract]
  have hdeg_ne5 : ∀ {u v : Finset (Fin 5)},
      u.card + (v.card - 1) ≠ 5 →
      topCoeff (CliffordAlgebra.reverse (bExt u) * contract α (bExt v)) = 0 := by
    intro u v hne
    rw [bExt_reverse, smul_mul_assoc, LinearMap.map_smul_of_tower]
    have hmem : bExt u * contract α (bExt v) ∈ (⋀[ℝ]^(u.card + (v.card - 1)) V5) :=
      SetLike.GradedMul.mul_mem (bExt_mem_exteriorPower u) (contract_bExt_mem α v)
    by_cases hgt : 5 < u.card + (v.card - 1)
    · have hbot := exteriorPower_gt_five_eq_bot hgt
      rw [hbot, Submodule.mem_bot] at hmem
      rw [hmem, _root_.map_zero, smul_zero]
    · rw [topCoeff_of_mem_exteriorPower hne hmem, smul_zero]
  have h24 : ∀ {u v : Finset (Fin 5)}, u.card = 2 → v.card = 4 →
      CliffordAlgebra.reverse (bExt u) * contract α (bExt v) =
        CliffordAlgebra.reverse (bExt v) * contract α (bExt u) := by
    intro u v hu hv
    have huv_mem : bExt u * bExt v ∈ (⋀[ℝ]^6 V5) := by
      rw [show (6 : ℕ) = 2 + 4 by norm_num, ← hu, ← hv]
      exact SetLike.GradedMul.mul_mem (bExt_mem_exteriorPower u) (bExt_mem_exteriorPower v)
    rw [exteriorPower_gt_five_eq_bot (by norm_num : 5 < 6), Submodule.mem_bot] at huv_mem
    have hu_even : Even u.card := ⟨1, by omega⟩
    have hcon := contract_mul_of_even α (bExt_mem_evenSpinor hu_even) (bExt v)
    rw [huv_mem, _root_.map_zero] at hcon
    have hcomm : contract α (bExt u) * bExt v = bExt v * contract α (bExt u) :=
      (evenSpinor_comm (bExt_mem_evenSpinor ⟨2, by omega⟩) (contract α (bExt u))).symm
    rw [bExt_reverse, hu, hrev2, bExt_reverse, hv, hrev4]
    have heq : -(bExt u * contract α (bExt v)) = bExt v * contract α (bExt u) := by
      rw [← hcomm]
      exact (eq_neg_of_add_eq_zero_left hcon.symm).symm
    simpa [neg_smul, one_smul] using heq
  rcases ha_cases with rfl | rfl | rfl <;> rcases hb_cases with rfl | rfl | rfl
  · rw [hc0 (u := s) (by omega), hc0 (u := t) (by omega), mul_zero, mul_zero]
  · rw [hc0 (u := s) (by omega), mul_zero, _root_.map_zero,
      hdeg_ne5 (u := s) (v := t) (by omega)]
  · rw [hc0 (u := s) (by omega), mul_zero, _root_.map_zero,
      hdeg_ne5 (u := s) (v := t) (by omega)]
  · rw [hc0 (u := t) (by omega), mul_zero, _root_.map_zero,
      hdeg_ne5 (u := t) (v := s) (by omega)]
  · rw [hdeg_ne5 (u := s) (v := t) (by omega),
      hdeg_ne5 (u := t) (v := s) (by omega)]
  · exact congrArg topCoeff (h24 (u := s) (v := t) (by omega) (by omega))
  · rw [hc0 (u := t) (by omega), mul_zero, _root_.map_zero,
      hdeg_ne5 (u := t) (v := s) (by omega)]
  · exact (congrArg topCoeff (h24 (u := t) (v := s) (by omega) (by omega))).symm
  · rw [hdeg_ne5 (u := s) (v := t) (by omega),
      hdeg_ne5 (u := t) (v := s) (by omega)]

private lemma topCoeff_reverse_contract_even_symm (α : Module.Dual ℝ V5)
    (ψ φ : EvenSpinor) :
    topCoeff (CliffordAlgebra.reverse ψ.1 * contract α φ.1) =
      topCoeff (CliffordAlgebra.reverse φ.1 * contract α ψ.1) := by
  have hmem_span : ∀ ξ : EvenSpinor,
      ξ ∈ Submodule.span ℝ
        (Set.range fun s : { s : Finset (Fin 5) // Even s.card } =>
          (⟨bExt s.1, bExt_mem_evenSpinor s.2⟩ : EvenSpinor)) := by
    intro ξ
    rw [← evenSpinor_eq_span_bExt]
    exact Submodule.mem_top
  have hstep1 : ∀ (s : { u : Finset (Fin 5) // Even u.card }) (ξ : EvenSpinor),
      topCoeff (CliffordAlgebra.reverse (bExt s.1) * contract α ξ.1) =
        topCoeff (CliffordAlgebra.reverse ξ.1 * contract α (bExt s.1)) := by
    intro s ξ
    have hξ := hmem_span ξ
    induction hξ using Submodule.span_induction with
    | mem _ hmem =>
        rcases hmem with ⟨t, rfl⟩
        exact topCoeff_reverse_contract_bExt_symm α s.2 t.2
    | zero => simp
    | add x y _ _ hx hy =>
        simp only [Submodule.coe_add, _root_.map_add, mul_add, add_mul, hx, hy]
    | smul r x _ hx =>
        simp only [SetLike.val_smul, _root_.map_smul, Algebra.mul_smul_comm,
          Algebra.smul_mul_assoc, hx]
  have hψ := hmem_span ψ
  induction hψ using Submodule.span_induction with
  | mem _ hmem =>
      rcases hmem with ⟨s, rfl⟩
      exact hstep1 s φ
  | zero => simp
  | add x y _ _ hx hy =>
      simp only [Submodule.coe_add, _root_.map_add, add_mul, mul_add, hx, hy]
  | smul r x _ hx =>
      simp only [SetLike.val_smul, _root_.map_smul, Algebra.smul_mul_assoc,
        Algebra.mul_smul_comm, hx]

private def dualToNeutral : Module.Dual ℝ NeutralSpace →ₗ[ℝ] NeutralSpace where
  toFun F :=
    (fun i => F (0, dualBasisVector i),
      F.comp (LinearMap.inl ℝ V5 (Module.Dual ℝ V5)))
  map_add' F G := by
    ext i <;> simp
  map_smul' r F := by
    ext i <;> simp

/-- **Explicit Symmetric Spinor-to-Vector Map on the 16-Dimensional Even Sector (`n = 5 ≡ 1 mod 4`):**
Realizes the $\mathrm{Sym}^2(16_+) \to 10_v$ bilinear channel `γ(ψ, φ)` via Clifford reversion,
`neutralAction`, and the $\Lambda^5$ volume form `topCoeff`, satisfying both symmetry and
non-vanishing (`∃ ψ, γ ψ ψ ≠ 0`). -/
def evenSpinorSymmetricGamma : EvenSpinor →ₗ[ℝ] EvenSpinor →ₗ[ℝ] NeutralSpace where
  toFun ψ :=
    { toFun := fun φ =>
        dualToNeutral
          { toFun := fun w => topCoeff (CliffordAlgebra.reverse ψ.1 * neutralAction w φ.1)
            map_add' := fun w₁ w₂ => by
              rw [show neutralAction (w₁ + w₂) φ.1 = neutralAction w₁ φ.1 + neutralAction w₂ φ.1
                from LinearMap.congr_fun (neutralActionMap.map_add w₁ w₂) φ.1,
                mul_add, map_add]
            map_smul' := fun r w => by
              rw [show neutralAction (r • w) φ.1 = r • neutralAction w φ.1
                from LinearMap.congr_fun (neutralActionMap.map_smul r w) φ.1,
                Algebra.mul_smul_comm, map_smul]
              rfl }
      map_add' := fun φ₁ φ₂ => by
        rw [← map_add dualToNeutral]
        congr 1
        refine LinearMap.ext fun w => ?_
        change topCoeff (CliffordAlgebra.reverse ψ.1 * neutralAction w (φ₁.1 + φ₂.1)) =
          topCoeff (CliffordAlgebra.reverse ψ.1 * neutralAction w φ₁.1) +
            topCoeff (CliffordAlgebra.reverse ψ.1 * neutralAction w φ₂.1)
        rw [(neutralAction w).map_add, mul_add, _root_.map_add]
      map_smul' := fun r φ => by
        rw [← map_smul dualToNeutral]
        congr 1
        refine LinearMap.ext fun w => ?_
        change topCoeff (CliffordAlgebra.reverse ψ.1 * neutralAction w (r • φ.1)) =
          r * topCoeff (CliffordAlgebra.reverse ψ.1 * neutralAction w φ.1)
        rw [(neutralAction w).map_smul, Algebra.mul_smul_comm, _root_.map_smul]
        rfl }
  map_add' ψ₁ ψ₂ := by
    ext φ
    · change (topCoeff (CliffordAlgebra.reverse (ψ₁.1 + ψ₂.1) *
          neutralAction (0, dualBasisVector _) φ.1)) =
        topCoeff (CliffordAlgebra.reverse ψ₁.1 * neutralAction (0, dualBasisVector _) φ.1) +
        topCoeff (CliffordAlgebra.reverse ψ₂.1 * neutralAction (0, dualBasisVector _) φ.1)
      simp [map_add, add_mul]
    · change (topCoeff (CliffordAlgebra.reverse (ψ₁.1 + ψ₂.1) *
          neutralAction (Pi.single _ 1, 0) φ.1)) =
        topCoeff (CliffordAlgebra.reverse ψ₁.1 * neutralAction (Pi.single _ 1, 0) φ.1) +
        topCoeff (CliffordAlgebra.reverse ψ₂.1 * neutralAction (Pi.single _ 1, 0) φ.1)
      simp [map_add, add_mul]
  map_smul' r ψ := by
    ext φ
    · change (topCoeff (CliffordAlgebra.reverse (r • ψ.1) *
          neutralAction (0, dualBasisVector _) φ.1)) =
        r * topCoeff (CliffordAlgebra.reverse ψ.1 * neutralAction (0, dualBasisVector _) φ.1)
      simp [map_smul, Algebra.smul_mul_assoc]
    · change (topCoeff (CliffordAlgebra.reverse (r • ψ.1) *
          neutralAction (Pi.single _ 1, 0) φ.1)) =
        r * topCoeff (CliffordAlgebra.reverse ψ.1 * neutralAction (Pi.single _ 1, 0) φ.1)
      simp [map_smul, Algebra.smul_mul_assoc]

/-- Symmetry of the `16_+ × 16_+ → 10_v` bilinear channel `evenSpinorSymmetricGamma`. -/
theorem evenSpinorSymmetricGamma_symm (ψ φ : EvenSpinor) :
    evenSpinorSymmetricGamma ψ φ = evenSpinorSymmetricGamma φ ψ := by
  have hscalar : ∀ w : NeutralSpace,
      topCoeff (CliffordAlgebra.reverse ψ.1 * neutralAction w φ.1) =
        topCoeff (CliffordAlgebra.reverse φ.1 * neutralAction w ψ.1) := by
    intro w
    change topCoeff (CliffordAlgebra.reverse ψ.1 * (wedge w.1 φ.1 + contract w.2 φ.1)) =
      topCoeff (CliffordAlgebra.reverse φ.1 * (wedge w.1 ψ.1 + contract w.2 ψ.1))
    rw [mul_add, map_add, mul_add, map_add,
      topCoeff_reverse_wedge_symm w.1 ψ.1 φ.1,
      topCoeff_reverse_contract_even_symm w.2 ψ φ]
  ext i
  · exact hscalar (0, dualBasisVector i)
  · exact hscalar (Pi.single i 1, 0)

/-- Non-vanishing of `evenSpinorSymmetricGamma`, ruling out any vacuous zero map for the
`n = 5 ≡ 1 (mod 4)` `Sym²(S_+) → V` channel. -/
theorem evenSpinorSymmetricGamma_nonvanishing :
    ∃ ψ : EvenSpinor, evenSpinorSymmetricGamma ψ ψ ≠ 0 := by
  let s0 : Finset (Fin 5) := ∅
  let s4 : Finset (Fin 5) := {0, 1, 2, 3}
  let s1 : Finset (Fin 5) := {4}
  have hs0 : Even s0.card := by decide
  have hs4 : Even s4.card := by decide
  let ψ : EvenSpinor :=
    ⟨bExt s0 + bExt s4, Submodule.add_mem _ (bExt_mem_evenSpinor hs0) (bExt_mem_evenSpinor hs4)⟩
  refine ⟨ψ, fun h => ?_⟩
  have hcomp := congrArg (fun z : NeutralSpace => z.2 (basisVector 4)) h
  change topCoeff (CliffordAlgebra.reverse ψ.1 * neutralAction (basisVector 4, 0) ψ.1) = 0 at hcomp
  have hrev0 : CliffordAlgebra.reverse (bExt s0) = bExt s0 := by
    rw [bExt_reverse]
    have hsign : Equiv.Perm.sign (finRevPerm s0.card) = 1 := by decide
    rw [hsign]
    simp
  have hrev4 : CliffordAlgebra.reverse (bExt s4) = bExt s4 := by
    rw [bExt_reverse]
    have hsign : Equiv.Perm.sign (finRevPerm s4.card) = 1 := by decide
    rw [hsign]
    simp
  have hrevψ : CliffordAlgebra.reverse ψ.1 = ψ.1 := by
    change CliffordAlgebra.reverse (bExt s0 + bExt s4) = bExt s0 + bExt s4
    rw [map_add, hrev0, hrev4]
  have hb0_eq : bExt s0 = 1 := by
    rw [bExt, ExteriorAlgebra.basis_apply]
    simp [s0, ExteriorAlgebra.ιMulti_apply]
  have hcard1 : s1.card = 1 := by decide
  have hcard4 : s4.card = 4 := by decide
  let I1 : Set.powersetCard (Fin 5) 1 := ⟨s1, hcard1⟩
  let I4 : Set.powersetCard (Fin 5) 4 := ⟨s4, hcard4⟩
  have hb1_eq_aux : ∀ (k : ℕ) (hk : k = 1) (I : Set.powersetCard (Fin 5) k),
      I.1 = s1 → ExteriorAlgebra.ιMulti_family ℝ k b5 I = ExteriorAlgebra.ι ℝ (basisVector 4) := by
    intro k hk I hI
    subst hk
    have hmem : (Set.powersetCard.ofFinEmbEquiv.symm I) (0 : Fin 1) ∈ s1 := by
      rw [← hI]
      exact Finset.orderEmbOfFin_mem I.1 I.2 0
    have hidx4 : (Set.powersetCard.ofFinEmbEquiv.symm I) (0 : Fin 1) = 4 :=
      Finset.mem_singleton.mp hmem
    have hf : (b5 ∘ Set.powersetCard.ofFinEmbEquiv.symm I) = fun _ : Fin 1 => basisVector 4 := by
      funext i
      fin_cases i
      change b5 ((Set.powersetCard.ofFinEmbEquiv.symm I) 0) = basisVector 4
      rw [hidx4, b5, Pi.basisFun_apply]
      rfl
    change ExteriorAlgebra.ιMulti ℝ 1 (b5 ∘ Set.powersetCard.ofFinEmbEquiv.symm I) =
      ExteriorAlgebra.ι ℝ (basisVector 4)
    rw [hf, ExteriorAlgebra.ιMulti_apply]
    simp [_root_.mul_one]
  have hb1_eq : bExt s1 = ExteriorAlgebra.ι ℝ (basisVector 4) := by
    rw [bExt, ExteriorAlgebra.basis_apply]
    exact hb1_eq_aux s1.card hcard1 (Set.powersetCard.prodEquiv.symm s1).2
      (Set.powersetCard.prodEquiv.apply_symm_apply s1)
  have hdisj_s : Disjoint s4 s1 := by decide
  have hdisj : Disjoint I4.val I1.val := hdisj_s
  have hmul_raw := ExteriorAlgebra.basis_mul_of_disjoint b5 I4 I1 hdisj
  have hunion_s : s4 ∪ s1 = Finset.univ := by decide
  have hunion : I4.val ∪ I1.val = Finset.univ := hunion_s
  let ε : ℤˣ := (Set.powersetCard.permOfDisjoint hdisj).sign
  have hmul41 : bExt s4 * bExt s1 = ε • bExt Finset.univ := by
    change b5.ExteriorAlgebra I4.val * b5.ExteriorAlgebra I1.val = _
    rw [hmul_raw]
    congr 2
  have hcomm41 : bExt s1 * bExt s4 = bExt s4 * bExt s1 :=
    (evenSpinor_comm (bExt_mem_evenSpinor hs4) (bExt s1)).symm
  have hact0 : neutralAction (basisVector 4, (0 : Module.Dual ℝ V5)) (bExt s0) = bExt s1 := by
    simp [neutralAction, wedge, contract, hb0_eq, hb1_eq]
  have hact4 : neutralAction (basisVector 4, (0 : Module.Dual ℝ V5)) (bExt s4) =
      ε • bExt Finset.univ := by
    change ExteriorAlgebra.ι ℝ (basisVector 4) * bExt s4 +
        contract (0 : Module.Dual ℝ V5) (bExt s4) = _
    simp only [contract, _root_.map_zero, LinearMap.zero_apply, add_zero, ← hb1_eq, hcomm41, hmul41]
  have hb4_univ : bExt s4 * bExt Finset.univ = 0 := by
    have hcard5 : (Finset.univ : Finset (Fin 5)).card = 5 := by decide
    let I5 : Set.powersetCard (Fin 5) 5 := ⟨Finset.univ, hcard5⟩
    have hnd_s : ¬Disjoint s4 Finset.univ := by decide
    have hnd : ¬Disjoint I4.val I5.val := hnd_s
    exact ExteriorAlgebra.basis_mul_of_not_disjoint b5 I4 I5 hnd
  rw [hrevψ] at hcomp
  have hna : neutralAction (basisVector 4, (0 : Module.Dual ℝ V5)) ψ.1 =
      bExt s1 + ε • bExt Finset.univ := by
    change neutralAction (basisVector 4, (0 : Module.Dual ℝ V5)) (bExt s0 + bExt s4) = _
    rw [show neutralAction (basisVector 4, (0 : Module.Dual ℝ V5)) (bExt s0 + bExt s4) =
        neutralAction (basisVector 4, 0) (bExt s0) + neutralAction (basisVector 4, 0) (bExt s4)
      from LinearMap.map_add _ _ _, hact0, hact4]
  rw [hna] at hcomp
  change topCoeff ((bExt s0 + bExt s4) * (bExt s1 + ε • bExt Finset.univ)) = 0 at hcomp
  have hb0_mul : bExt s0 * bExt s1 = bExt s1 := by rw [hb0_eq, _root_.one_mul]
  have hb0_univ : bExt s0 * (ε • bExt Finset.univ) = ε • bExt Finset.univ := by
    rw [hb0_eq, _root_.one_mul]
  have hb4_univ_smul : bExt s4 * (ε • bExt Finset.univ) = 0 := by
    rw [mul_smul_comm, hb4_univ, smul_zero]
  rw [add_mul, mul_add, mul_add, hb0_mul, hb0_univ, hmul41, hb4_univ_smul, add_zero,
    map_add, map_add, topCoeff_bExt, LinearMap.map_smul_of_tower, topCoeff_bExt] at hcomp
  have hne1 : s1 ≠ Finset.univ := by decide
  simp only [hne1, ↓reduceIte, zero_add] at hcomp
  rcases Int.units_eq_one_or ε with h1 | h1
  · simp [h1] at hcomp
  · simp [h1] at hcomp

/-! ### Hurwitz–Bott Intersection Uniqueness & Wheeler "It from Bit" Scope Boundary -/

/-- **Hurwitz–Bott Intersection Uniqueness (`8_{𝕆_s} + 2_{(1,1)} = 10`):**
Separates the Hurwitz composition-algebra dimension `d_H ∈ {1, 2, 4, 8}` from the target
spacetime dimension `D = p + q = 2n` (`1 ≤ n`), certifying that Hurwitz extension
`d_H + 2 = D`, superstring anomaly cancellation `3 * D - 30 = 0`, Krein balance `p = q`, and
pure-spinor `OG^+(n, 2n)` anomaly cancellation hold simultaneously **iff**
`d_H = 8 ∧ D = 10 ∧ p = 5 ∧ q = 5 ∧ n = 5 ∧ n % 4 = 1`.
Complements `pureSpinor_centralCharge_zero_iff_five` and
`split55_unique_of_anomaly_cancellation` without duplicating their proofs. -/
theorem hurwitz_bott_intersection_unique
    (d_H D p q n : ℕ) (hn : 1 ≤ n)
    (hdH : d_H = 1 ∨ d_H = 2 ∨ d_H = 4 ∨ d_H = 8) :
    (d_H + 2 = D ∧
      p + q = D ∧
      D = 2 * n ∧
      3 * (D : ℤ) - 30 = 0 ∧
      kreinSignatureAnomaly p q = 0 ∧
      (2 * (n : ℤ) - (2 : ℤ) ^ n + 2 + (n : ℤ) * ((n : ℤ) - 1) = 0)) ↔
    (d_H = 8 ∧ D = 10 ∧ p = 5 ∧ q = 5 ∧ n = 5 ∧ n % 4 = 1) := by
  constructor
  · rintro ⟨hdD, hpq, hDn, h3D, hkrein, hps⟩
    have hn5 : n = 5 := (pureSpinor_centralCharge_zero_iff_five n hn).mp hps
    have hD10 : D = 10 := by omega
    have hd8 : d_H = 8 := by
      rcases hdH with rfl | rfl | rfl | rfl <;> omega
    have hpq5 : p = 5 ∧ q = 5 := by
      refine (split55_unique_of_anomaly_cancellation p q).mp ⟨?_, hkrein⟩
      unfold superstringCentralChargeDoubled
      omega
    exact ⟨hd8, hD10, hpq5.1, hpq5.2, hn5, by omega⟩
  · rintro ⟨rfl, rfl, rfl, rfl, rfl, _⟩
    refine ⟨rfl, rfl, rfl, by norm_num, ?_, ?_⟩
    · exact ((split55_unique_of_anomaly_cancellation 5 5).mpr ⟨rfl, rfl⟩).2
    · exact (pureSpinor_centralCharge_zero_iff_five 5 (by decide)).mpr rfl

/-- **Wheeler "It from Bit" Kinematical Package (`ItFromBitKinematics`):**
Packages the purely algebraic structures derived from an $\mathcal{O}_2$ carrier
(`CAR` tower, `LightconeCAR5`, `ClPQ 5 5 →ₐ[ℝ] Op`, and depth-2 `TripotentFrame`).
As required by the Wheeler scope boundary, depth selection ($n = 5$), metric/representation
choice, and dynamics/action remain external physical inputs rather than derivations from
$\mathcal{O}_2$ alone. -/
structure ItFromBitKinematics (Op : Type*) [Ring Op] [StarRing Op] [Algebra ℝ Op] where
  carrier : CuntzO2Carrier Op
  lightcone : LightconeCAR5 Op splitLightconeSign
  clifford55 : ClPQ 5 5 →ₐ[ℝ] Op
  depth2Tripotent : TripotentFrame Op

/-- Canonical inhabitant of `ItFromBitKinematics` on `ComplexStarCuntzAlg Bool`. -/
def complexStarItFromBitKinematics : ItFromBitKinematics (ComplexStarCuntzAlg Bool) where
  carrier := complexStarCuntzO2Carrier
  lightcone := complexStarLightconeCAR5_split
  clifford55 := complexStarClifford55Hom
  depth2Tripotent := complexStarModeTripotentFrame 0 1

end BottAndHurwitzSection

end InfoGeometry.Canonical.CuntzO2SplitClifford55CARTower
