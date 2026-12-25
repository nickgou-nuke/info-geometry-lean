/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Clifford.Clifford55
import InfoGeometry.Algebra.BrauerWallPeriodicity
import InfoGeometry.Lie.CayleyTransformBridge
import InfoGeometry.Nuclear.SuperGrassmannianKreinCayleyBridge
import InfoGeometry.Orthogonal.O55SubgroupsAndComplexObstruction
import InfoGeometry.Canonical.OrthogonalGroup55
import InfoGeometry.Orthogonal.O55RelativisticSubalgebras
import InfoGeometry.Canonical.Orthogonal55FourComponents
import InfoGeometry.Orthogonal.O55CartanClassification

/-!
# Generalized Cayley–Hestenes Bivector Rotor Transform in `Cl(p, q)` and `Cl(5, 5)`

Formalizes the purely rational Cayley–Hestenes rotor transform
`cayleyRotor Q B = (1 - B) * Ring.inverse (1 + B)` over an arbitrary real quadratic space `(V, Q)`,
and specializes it to `Cl(5, 5)` and `SO₀(5, 5)`:

1. **Universal Clifford / Krein-Unitary Theorems** (for all `B ∈ bivectorSubmodule Q` with `IsUnit (1 + B)`):
   - `reverse B = -B`, `B ∈ evenOdd Q 0`, `involute B = B`, `star B = -B`.
   - `cayleyRotor Q B * reverse (cayleyRotor Q B) = 1`, `reverse (cayleyRotor Q B) * cayleyRotor Q B = 1`,
     `cayleyRotor Q B ∈ evenOdd Q 0`, and `cayleyRotor Q B ∈ unitary (CliffordAlgebra Q)`.
   - `B * ι Q v - ι Q v * B ∈ Set.range (ι Q)` induces the `Q`-skew endomorphism `adBivector Q B`
     (and `adHalfBivector Q B = (1 / 2) • adBivector Q B`), whose Cayley transform
     `cayleyOrthogonal` lies in `O(V, Q) = Q.IsometryEquiv Q`.
2. **Simple / Scalar-Square `Spin(V, Q)` Theorems** (`B * B = c • 1`, `IsScalarSquareBivector Q B`):
   - `cayleyRotor Q B * ι Q v * reverse (cayleyRotor Q B) ∈ Set.range (ι Q)` preserves `Q`,
     equals `ι Q ((cayleyOrthogonal (adHalfBivector Q B) ^ 2) v)` unconditionally whenever `1 - c ≠ 0`,
     and equals `ι Q (cayleyOrthogonal ((1 / (1 + c)) • adBivector Q B) v)` when `1 + c ≠ 0`.
   - For any simple plane `B = a • (ι Q u * ι Q w)` with `Q.IsOrtho u w`, `Q u ≠ 0`, and `IsUnit (1 + B)`,
     `cayleyRotor Q B ∈ spinGroup Q`, and ordered finite products of simple-plane Cayley rotors
     remain in `spinGroup Q` and induce the corresponding composition of Cayley orthogonals.
3. **`Cl(5, 5)` & `SO₀(5, 5)` Correspondence**:
   - Unconditional `cayleyMat55 X = (1 - X) * (1 + X)⁻¹ ∈ OrthogonalGroup55` with `det = 1`
     for all `X ∈ so55KreinLieSubalgebra` with `(1 + X).det ≠ 0`, and `∈ SO0_55` when
     `(1 + t • X).det ≠ 0` along `t ∈ [0, 1]`.
   - Simple-plane equivariance relating `cayleyRotor Q55 (bivector55 X)` on `V55` to `cayleyMat55`.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Clifford.CliffordPQCayleyRotor

open scoped BigOperators Matrix
open Matrix
open InfoGeometry.Clifford.Clifford55
open InfoGeometry.Algebra.BrauerWallPeriodicity
open InfoGeometry.Lie.CayleyTransform
open InfoGeometry.Nuclear.SuperGrassmannianKreinCayleyBridge
open InfoGeometry.Canonical.O55Representation
open InfoGeometry.Canonical.Orthogonal55FourComponents
open InfoGeometry.Lie.Pin55NondegenerateKreinBridge
open InfoGeometry.Orthogonal.O55RelativisticSubalgebras
open InfoGeometry.Clifford.O55SymmetricBlockGrading
open InfoGeometry.Orthogonal.O55CartanClassification

section GenericCliffordCayley

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (Q : QuadraticForm ℝ V)

/-- Rational Cayley–Hestenes rotor transform `(1 - B) * Ring.inverse (1 + B)` in `CliffordAlgebra Q`. -/
def cayleyRotor (B : CliffordAlgebra Q) : CliffordAlgebra Q :=
  (1 - B) * Ring.inverse (1 + B)

theorem cayleyRotor_eq_cayleyWithInv (B : CliffordAlgebra Q) :
    cayleyRotor Q B = cayleyWithInv B (Ring.inverse (1 + B)) := rfl

theorem cayleyRotor_eq_cayley (B : CliffordAlgebra Q) :
    cayleyRotor Q B = cayley B (Ring.inverse (1 + B)) := rfl

/-- Submodule of grade-2 Clifford bivectors spanned by commutators `[ι Q u, ι Q v]`. -/
def bivectorSubmodule : Submodule ℝ (CliffordAlgebra Q) :=
  Submodule.span ℝ {b | ∃ u v : V,
    b = CliffordAlgebra.ι Q u * CliffordAlgebra.ι Q v -
        CliffordAlgebra.ι Q v * CliffordAlgebra.ι Q u}

theorem commutator_ι_mem_bivectorSubmodule (u v : V) :
    CliffordAlgebra.ι Q u * CliffordAlgebra.ι Q v -
      CliffordAlgebra.ι Q v * CliffordAlgebra.ι Q u ∈ bivectorSubmodule Q :=
  Submodule.subset_span ⟨u, v, rfl⟩

theorem ortho_mul_mem_bivectorSubmodule {u v : V} (huv : Q.IsOrtho u v) :
    CliffordAlgebra.ι Q u * CliffordAlgebra.ι Q v ∈ bivectorSubmodule Q := by
  have hanti : CliffordAlgebra.ι Q v * CliffordAlgebra.ι Q u =
      -(CliffordAlgebra.ι Q u * CliffordAlgebra.ι Q v) :=
    CliffordAlgebra.ι_mul_ι_comm_of_isOrtho (Q := Q) huv.symm
  have hEq : CliffordAlgebra.ι Q u * CliffordAlgebra.ι Q v =
      (1 / 2 : ℝ) • (CliffordAlgebra.ι Q u * CliffordAlgebra.ι Q v -
        CliffordAlgebra.ι Q v * CliffordAlgebra.ι Q u) := by
    rw [hanti, sub_neg_eq_add, ← two_smul ℝ, smul_smul]
    norm_num
  rw [hEq]
  exact Submodule.smul_mem _ _ (commutator_ι_mem_bivectorSubmodule Q u v)

/-- Grade reversal negates every bivector: `reverse B = -B`. -/
theorem reverse_bivector_eq_neg {B : CliffordAlgebra Q}
    (hB : B ∈ bivectorSubmodule Q) :
    CliffordAlgebra.reverse B = -B := by
  induction hB using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨u, v, rfl⟩
    simp only [map_sub, CliffordAlgebra.reverse.map_mul, CliffordAlgebra.reverse_ι]
    abel
  | zero => simp
  | add x y _ _ hx hy => simp [map_add, hx, hy, add_comm]
  | smul r x _ hx => simp [map_smul, hx]

/-- Every bivector lies in the even Clifford subalgebra `evenOdd Q 0`. -/
theorem even_of_bivector {B : CliffordAlgebra Q}
    (hB : B ∈ bivectorSubmodule Q) :
    B ∈ CliffordAlgebra.evenOdd Q 0 := by
  induction hB using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨u, v, rfl⟩
    exact Submodule.sub_mem _
      (CliffordAlgebra.ι_mul_ι_mem_evenOdd_zero Q u v)
      (CliffordAlgebra.ι_mul_ι_mem_evenOdd_zero Q v u)
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul r _ _ hx => exact Submodule.smul_mem _ r hx

theorem involute_bivector_eq_self {B : CliffordAlgebra Q}
    (hB : B ∈ bivectorSubmodule Q) :
    CliffordAlgebra.involute B = B :=
  CliffordAlgebra.involute_eq_of_mem_even (even_of_bivector Q hB)

theorem star_bivector_eq_neg {B : CliffordAlgebra Q}
    (hB : B ∈ bivectorSubmodule Q) :
    star B = -B := by
  rw [CliffordAlgebra.star_def, involute_bivector_eq_self Q hB, reverse_bivector_eq_neg Q hB]

private lemma algebraMap_injective : Function.Injective (algebraMap ℝ (CliffordAlgebra Q)) := by
  have : Nontrivial (CliffordAlgebra Q) :=
    (CliffordAlgebra.equivExterior Q).symm.injective.nontrivial
  exact RingHom.injective (algebraMap ℝ (CliffordAlgebra Q))

private lemma mem_evenOdd_zero_of_involute_eq {x : CliffordAlgebra Q}
    (hx : CliffordAlgebra.involute x = x) :
    x ∈ CliffordAlgebra.evenOdd Q 0 := by
  have hcod : CliffordAlgebra.evenOdd Q 0 ⊔ CliffordAlgebra.evenOdd Q 1 = ⊤ :=
    (CliffordAlgebra.evenOdd_isCompl Q).codisjoint.eq_top
  have hxtop : x ∈ CliffordAlgebra.evenOdd Q 0 ⊔ CliffordAlgebra.evenOdd Q 1 := by
    rw [hcod]; exact Submodule.mem_top
  rcases Submodule.mem_sup.mp hxtop with ⟨x0, hx0, x1, hx1, rfl⟩
  have h0 : CliffordAlgebra.involute x0 = x0 := CliffordAlgebra.involute_eq_of_mem_even hx0
  have h1 : CliffordAlgebra.involute x1 = -x1 := CliffordAlgebra.involute_eq_of_mem_odd hx1
  rw [map_add, h0, h1] at hx
  have hx1_zero : (2 : ℝ) • x1 = 0 := by
    have hsub : x0 + (-x1) - (x0 + x1) = 0 := sub_eq_zero.mpr hx
    have hneg : -(x1 + x1) = 0 := by
      calc
        -(x1 + x1) = x0 + (-x1) - (x0 + x1) := by abel
        _ = 0 := hsub
    rw [two_smul]
    exact neg_eq_zero.mp hneg
  have hx1_eq : x1 = 0 := by
    have h := congrArg (fun z : CliffordAlgebra Q => (1 / 2 : ℝ) • z) hx1_zero
    rw [smul_smul, smul_zero] at h
    norm_num at h
    exact h
  rw [hx1_eq, add_zero]
  exact hx0

theorem isUnit_one_sub_of_isUnit_one_add {B : CliffordAlgebra Q}
    (hB : B ∈ bivectorSubmodule Q) (hU : IsUnit (1 + B)) :
    IsUnit (1 - B) := by
  rcases hU with ⟨u, hu⟩
  have hL : (u⁻¹ : (CliffordAlgebra Q)ˣ) * (1 + B) = 1 := by
    rw [← hu, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hR : (1 + B) * (u⁻¹ : (CliffordAlgebra Q)ˣ) = 1 := by
    rw [← hu, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hrev1 : CliffordAlgebra.reverse (1 + B) = 1 - B := by
    rw [map_add, CliffordAlgebra.reverse.map_one, reverse_bivector_eq_neg Q hB, sub_eq_add_neg]
  have hrevL := congrArg CliffordAlgebra.reverse hL
  have hrevR := congrArg CliffordAlgebra.reverse hR
  rw [CliffordAlgebra.reverse.map_mul, hrev1, CliffordAlgebra.reverse.map_one] at hrevL hrevR
  exact ⟨⟨1 - B, CliffordAlgebra.reverse (u⁻¹ : (CliffordAlgebra Q)ˣ), hrevL, hrevR⟩, rfl⟩

theorem cayleyRotor_comm_inv {B : CliffordAlgebra Q} (hU : IsUnit (1 + B)) :
    cayleyRotor Q B = Ring.inverse (1 + B) * (1 - B) :=
  krein_cayley_comm_inv
    (Ring.inverse_mul_cancel (1 + B) hU) (Ring.mul_inverse_cancel (1 + B) hU)

theorem reverse_cayleyRotor {B : CliffordAlgebra Q}
    (hB : B ∈ bivectorSubmodule Q) (hU : IsUnit (1 + B)) :
    CliffordAlgebra.reverse (cayleyRotor Q B) = (1 + B) * Ring.inverse (1 - B) := by
  have hUsub : IsUnit (1 - B) := isUnit_one_sub_of_isUnit_one_add Q hB hU
  have hrev_inv : CliffordAlgebra.reverse (Ring.inverse (1 + B)) = Ring.inverse (1 - B) := by
    apply (IsUnit.mul_left_inj hUsub).mp
    calc
      CliffordAlgebra.reverse (Ring.inverse (1 + B)) * (1 - B)
          = CliffordAlgebra.reverse ((1 + B) * Ring.inverse (1 + B)) := by
              rw [CliffordAlgebra.reverse.map_mul, map_add, CliffordAlgebra.reverse.map_one,
                reverse_bivector_eq_neg Q hB, sub_eq_add_neg]
      _ = 1 := by rw [Ring.mul_inverse_cancel (1 + B) hU, CliffordAlgebra.reverse.map_one]
      _ = Ring.inverse (1 - B) * (1 - B) := (Ring.inverse_mul_cancel (1 - B) hUsub).symm
  have hcomm_sub : (1 + B) * Ring.inverse (1 - B) = Ring.inverse (1 - B) * (1 + B) := by
    have h1 : Ring.inverse (1 - B) * (1 - B) = 1 := Ring.inverse_mul_cancel (1 - B) hUsub
    have h2 : (1 - B) * Ring.inverse (1 - B) = 1 := Ring.mul_inverse_cancel (1 - B) hUsub
    have hcomm : (1 - B) * (1 + B) = (1 + B) * (1 - B) := by noncomm_ring
    calc
      (1 + B) * Ring.inverse (1 - B)
          = (Ring.inverse (1 - B) * (1 - B)) * ((1 + B) * Ring.inverse (1 - B)) := by
              rw [h1, one_mul]
      _ = Ring.inverse (1 - B) * ((1 - B) * (1 + B)) * Ring.inverse (1 - B) := by noncomm_ring
      _ = Ring.inverse (1 - B) * ((1 + B) * (1 - B)) * Ring.inverse (1 - B) := by rw [hcomm]
      _ = Ring.inverse (1 - B) * (1 + B) * ((1 - B) * Ring.inverse (1 - B)) := by noncomm_ring
      _ = Ring.inverse (1 - B) * (1 + B) := by rw [h2, mul_one]
  unfold cayleyRotor
  rw [CliffordAlgebra.reverse.map_mul, hrev_inv, map_sub, CliffordAlgebra.reverse.map_one,
    reverse_bivector_eq_neg Q hB, sub_neg_eq_add, hcomm_sub]

/-- Universal Clifford / Krein-unitary identity: `R * reverse R = 1` for every bivector `B`
with `1 + B` invertible. -/
theorem cayleyRotor_mul_reverse {B : CliffordAlgebra Q}
    (hB : B ∈ bivectorSubmodule Q) (hU : IsUnit (1 + B)) :
    cayleyRotor Q B * CliffordAlgebra.reverse (cayleyRotor Q B) = 1 := by
  have hUsub : IsUnit (1 - B) := isUnit_one_sub_of_isUnit_one_add Q hB hU
  rw [reverse_cayleyRotor Q hB hU, cayleyRotor_comm_inv Q hU]
  calc
    (Ring.inverse (1 + B) * (1 - B)) * ((1 + B) * Ring.inverse (1 - B))
        = Ring.inverse (1 + B) * ((1 - B) * (1 + B)) * Ring.inverse (1 - B) := by noncomm_ring
    _ = Ring.inverse (1 + B) * ((1 + B) * (1 - B)) * Ring.inverse (1 - B) := by
          rw [show (1 - B) * (1 + B) = (1 + B) * (1 - B) by noncomm_ring]
    _ = (Ring.inverse (1 + B) * (1 + B)) * ((1 - B) * Ring.inverse (1 - B)) := by noncomm_ring
    _ = 1 := by
          rw [Ring.inverse_mul_cancel (1 + B) hU, Ring.mul_inverse_cancel (1 - B) hUsub, one_mul]

/-- Universal Clifford / Krein-unitary identity: `reverse R * R = 1` for every bivector `B`
with `1 + B` invertible. -/
theorem reverse_mul_cayleyRotor {B : CliffordAlgebra Q}
    (hB : B ∈ bivectorSubmodule Q) (hU : IsUnit (1 + B)) :
    CliffordAlgebra.reverse (cayleyRotor Q B) * cayleyRotor Q B = 1 := by
  have hUsub : IsUnit (1 - B) := isUnit_one_sub_of_isUnit_one_add Q hB hU
  rw [reverse_cayleyRotor Q hB hU, cayleyRotor]
  calc
    ((1 + B) * Ring.inverse (1 - B)) * ((1 - B) * Ring.inverse (1 + B))
        = (1 + B) * (Ring.inverse (1 - B) * (1 - B)) * Ring.inverse (1 + B) := by noncomm_ring
    _ = (1 + B) * Ring.inverse (1 + B) := by
          rw [Ring.inverse_mul_cancel (1 - B) hUsub, mul_one]
    _ = 1 := Ring.mul_inverse_cancel (1 + B) hU

/-- Every Cayley–Hestenes bivector rotor lies in the even subalgebra `evenOdd Q 0`. -/
theorem cayleyRotor_mem_even {B : CliffordAlgebra Q}
    (hB : B ∈ bivectorSubmodule Q) (hU : IsUnit (1 + B)) :
    cayleyRotor Q B ∈ CliffordAlgebra.evenOdd Q 0 := by
  apply mem_evenOdd_zero_of_involute_eq
  have h1pB : CliffordAlgebra.involute (1 + B) = 1 + B := by
    rw [map_add, map_one, involute_bivector_eq_self Q hB]
  have h1mB : CliffordAlgebra.involute (1 - B) = 1 - B := by
    rw [map_sub, map_one, involute_bivector_eq_self Q hB]
  have hinv : CliffordAlgebra.involute (Ring.inverse (1 + B)) = Ring.inverse (1 + B) := by
    apply (IsUnit.mul_left_inj hU).mp
    calc
      CliffordAlgebra.involute (Ring.inverse (1 + B)) * (1 + B)
          = CliffordAlgebra.involute (Ring.inverse (1 + B) * (1 + B)) := by
              rw [map_mul, h1pB]
      _ = 1 := by rw [Ring.inverse_mul_cancel (1 + B) hU, map_one]
      _ = Ring.inverse (1 + B) * (1 + B) := (Ring.inverse_mul_cancel (1 + B) hU).symm
  rw [cayleyRotor, map_mul, h1mB, hinv]

/-- Every Cayley–Hestenes bivector rotor lies in `unitary (CliffordAlgebra Q)`. -/
theorem cayleyRotor_mem_unitary {B : CliffordAlgebra Q}
    (hB : B ∈ bivectorSubmodule Q) (hU : IsUnit (1 + B)) :
    cayleyRotor Q B ∈ unitary (CliffordAlgebra Q) := by
  have heven : cayleyRotor Q B ∈ CliffordAlgebra.evenOdd Q 0 :=
    cayleyRotor_mem_even Q hB hU
  have hstar : star (cayleyRotor Q B) = CliffordAlgebra.reverse (cayleyRotor Q B) := by
    rw [CliffordAlgebra.star_def, CliffordAlgebra.involute_eq_of_mem_even heven]
  rw [Unitary.mem_iff, hstar]
  exact ⟨reverse_mul_cayleyRotor Q hB hU, cayleyRotor_mul_reverse Q hB hU⟩

theorem ι_injective : Function.Injective (CliffordAlgebra.ι Q) := by
  intro x y h
  have hh := congrArg (CliffordAlgebra.equivExterior Q) h
  exact (ExteriorAlgebra.ι_inj ℝ x y).mp (by
    simpa [CliffordAlgebra.equivExterior, CliffordAlgebra.changeForm_ι] using hh)

private lemma ι_commutator_elem (a b v : V) :
    (CliffordAlgebra.ι Q a * CliffordAlgebra.ι Q b -
      CliffordAlgebra.ι Q b * CliffordAlgebra.ι Q a) * CliffordAlgebra.ι Q v -
      CliffordAlgebra.ι Q v * (CliffordAlgebra.ι Q a * CliffordAlgebra.ι Q b -
      CliffordAlgebra.ι Q b * CliffordAlgebra.ι Q a) =
      CliffordAlgebra.ι Q ((2 : ℝ) •
        (QuadraticMap.polar Q b v • a - QuadraticMap.polar Q a v • b)) := by
  have h1 : (CliffordAlgebra.ι Q a * CliffordAlgebra.ι Q b) * CliffordAlgebra.ι Q v -
      CliffordAlgebra.ι Q v * (CliffordAlgebra.ι Q a * CliffordAlgebra.ι Q b) =
      QuadraticMap.polar Q b v • CliffordAlgebra.ι Q a -
        QuadraticMap.polar Q a v • CliffordAlgebra.ι Q b := by
    have hcalc : (CliffordAlgebra.ι Q a * CliffordAlgebra.ι Q b) * CliffordAlgebra.ι Q v -
        CliffordAlgebra.ι Q v * (CliffordAlgebra.ι Q a * CliffordAlgebra.ι Q b) =
        CliffordAlgebra.ι Q a * (CliffordAlgebra.ι Q b * CliffordAlgebra.ι Q v +
          CliffordAlgebra.ι Q v * CliffordAlgebra.ι Q b) -
        (CliffordAlgebra.ι Q a * CliffordAlgebra.ι Q v +
          CliffordAlgebra.ι Q v * CliffordAlgebra.ι Q a) * CliffordAlgebra.ι Q b := by
      noncomm_ring
    rw [hcalc, CliffordAlgebra.ι_mul_ι_add_swap, CliffordAlgebra.ι_mul_ι_add_swap]
    rw [← Algebra.commutes (QuadraticMap.polar Q b v) (CliffordAlgebra.ι Q a)]
    simp only [Algebra.smul_def]
  have h2 : (CliffordAlgebra.ι Q b * CliffordAlgebra.ι Q a) * CliffordAlgebra.ι Q v -
      CliffordAlgebra.ι Q v * (CliffordAlgebra.ι Q b * CliffordAlgebra.ι Q a) =
      QuadraticMap.polar Q a v • CliffordAlgebra.ι Q b -
        QuadraticMap.polar Q b v • CliffordAlgebra.ι Q a := by
    have hcalc : (CliffordAlgebra.ι Q b * CliffordAlgebra.ι Q a) * CliffordAlgebra.ι Q v -
        CliffordAlgebra.ι Q v * (CliffordAlgebra.ι Q b * CliffordAlgebra.ι Q a) =
        CliffordAlgebra.ι Q b * (CliffordAlgebra.ι Q a * CliffordAlgebra.ι Q v +
          CliffordAlgebra.ι Q v * CliffordAlgebra.ι Q a) -
        (CliffordAlgebra.ι Q b * CliffordAlgebra.ι Q v +
          CliffordAlgebra.ι Q v * CliffordAlgebra.ι Q b) * CliffordAlgebra.ι Q a := by
      noncomm_ring
    rw [hcalc, CliffordAlgebra.ι_mul_ι_add_swap, CliffordAlgebra.ι_mul_ι_add_swap]
    rw [← Algebra.commutes (QuadraticMap.polar Q a v) (CliffordAlgebra.ι Q b)]
    simp only [Algebra.smul_def]
  rw [show (CliffordAlgebra.ι Q a * CliffordAlgebra.ι Q b -
        CliffordAlgebra.ι Q b * CliffordAlgebra.ι Q a) * CliffordAlgebra.ι Q v -
      CliffordAlgebra.ι Q v * (CliffordAlgebra.ι Q a * CliffordAlgebra.ι Q b -
        CliffordAlgebra.ι Q b * CliffordAlgebra.ι Q a) =
      ((CliffordAlgebra.ι Q a * CliffordAlgebra.ι Q b) * CliffordAlgebra.ι Q v -
        CliffordAlgebra.ι Q v * (CliffordAlgebra.ι Q a * CliffordAlgebra.ι Q b)) -
      ((CliffordAlgebra.ι Q b * CliffordAlgebra.ι Q a) * CliffordAlgebra.ι Q v -
        CliffordAlgebra.ι Q v * (CliffordAlgebra.ι Q b * CliffordAlgebra.ι Q a)) by noncomm_ring]
  rw [h1, h2]
  rw [map_smul, map_sub, map_smul, map_smul, smul_sub, smul_smul, smul_smul,
    two_mul (QuadraticMap.polar Q b v), two_mul (QuadraticMap.polar Q a v),
    add_smul, add_smul]
  abel

/-- Every bivector commutator `[B, ι Q v]` lies in `Set.range (ι Q)`. -/
theorem ad_bivector_mem_range_iota {B : CliffordAlgebra Q}
    (hB : B ∈ bivectorSubmodule Q) (v : V) :
    B * CliffordAlgebra.ι Q v - CliffordAlgebra.ι Q v * B ∈ Set.range (CliffordAlgebra.ι Q) := by
  induction hB using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨a, b, rfl⟩
    exact ⟨_, (ι_commutator_elem Q a b v).symm⟩
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    rcases hx with ⟨vx, hvx⟩
    rcases hy with ⟨vy, hvy⟩
    refine ⟨vx + vy, ?_⟩
    rw [map_add, hvx, hvy]
    noncomm_ring
  | smul r x _ hx =>
    rcases hx with ⟨vx, hvx⟩
    refine ⟨r • vx, ?_⟩
    rw [map_smul, hvx, smul_mul_assoc, mul_smul_comm, ← smul_sub]

/-- Linear endomorphism `adBivector Q B` on `V` satisfying `ι Q (adBivector Q B hB v) = [B, ι Q v]`. -/
def adBivector (B : CliffordAlgebra Q) (hB : B ∈ bivectorSubmodule Q) : V →ₗ[ℝ] V where
  toFun v := Classical.choose (ad_bivector_mem_range_iota Q hB v)
  map_add' u v := by
    apply ι_injective Q
    have hu := Classical.choose_spec (ad_bivector_mem_range_iota Q hB u)
    have hv := Classical.choose_spec (ad_bivector_mem_range_iota Q hB v)
    have huv := Classical.choose_spec (ad_bivector_mem_range_iota Q hB (u + v))
    have hsum :
        CliffordAlgebra.ι Q (Classical.choose (ad_bivector_mem_range_iota Q hB u) +
          Classical.choose (ad_bivector_mem_range_iota Q hB v)) =
        B * CliffordAlgebra.ι Q (u + v) - CliffordAlgebra.ι Q (u + v) * B := by
      rw [map_add, hu, hv, map_add]
      noncomm_ring
    exact huv.trans hsum.symm
  map_smul' r v := by
    apply ι_injective Q
    have hv := Classical.choose_spec (ad_bivector_mem_range_iota Q hB v)
    have hrv := Classical.choose_spec (ad_bivector_mem_range_iota Q hB (r • v))
    have hsm :
        CliffordAlgebra.ι Q (r • Classical.choose (ad_bivector_mem_range_iota Q hB v)) =
        B * CliffordAlgebra.ι Q (r • v) - CliffordAlgebra.ι Q (r • v) * B := by
      rw [map_smul, hv, map_smul, mul_smul_comm, smul_mul_assoc, ← smul_sub]
    exact hrv.trans hsm.symm

@[simp] theorem ι_adBivector {B : CliffordAlgebra Q}
    (hB : B ∈ bivectorSubmodule Q) (v : V) :
    CliffordAlgebra.ι Q (adBivector Q B hB v) =
      B * CliffordAlgebra.ι Q v - CliffordAlgebra.ι Q v * B :=
  Classical.choose_spec (ad_bivector_mem_range_iota Q hB v)

/-- Half-normalized bivector adjoint `adHalfBivector Q B = (1 / 2) • adBivector Q B`,
satisfying `ι Q (adHalfBivector Q B hB v) = (1 / 2) • [B, ι Q v]`. -/
def adHalfBivector (B : CliffordAlgebra Q) (hB : B ∈ bivectorSubmodule Q) : V →ₗ[ℝ] V :=
  (1 / 2 : ℝ) • adBivector Q B hB

@[simp] theorem ι_adHalfBivector {B : CliffordAlgebra Q}
    (hB : B ∈ bivectorSubmodule Q) (v : V) :
    CliffordAlgebra.ι Q (adHalfBivector Q B hB v) =
      (1 / 2 : ℝ) • (B * CliffordAlgebra.ι Q v - CliffordAlgebra.ι Q v * B) := by
  simp [adHalfBivector, ι_adBivector]

/-- `adBivector Q B` is `Q`-skew-adjoint with respect to `QuadraticMap.polar Q`. -/
theorem adBivector_skew {B : CliffordAlgebra Q}
    (hB : B ∈ bivectorSubmodule Q) (u v : V) :
    QuadraticMap.polar Q (adBivector Q B hB u) v +
      QuadraticMap.polar Q u (adBivector Q B hB v) = 0 := by
  have hcl :
      (B * CliffordAlgebra.ι Q u - CliffordAlgebra.ι Q u * B) * CliffordAlgebra.ι Q v +
      CliffordAlgebra.ι Q v * (B * CliffordAlgebra.ι Q u - CliffordAlgebra.ι Q u * B) +
      CliffordAlgebra.ι Q u * (B * CliffordAlgebra.ι Q v - CliffordAlgebra.ι Q v * B) +
      (B * CliffordAlgebra.ι Q v - CliffordAlgebra.ι Q v * B) * CliffordAlgebra.ι Q u =
      B * (CliffordAlgebra.ι Q u * CliffordAlgebra.ι Q v +
        CliffordAlgebra.ι Q v * CliffordAlgebra.ι Q u) -
      (CliffordAlgebra.ι Q u * CliffordAlgebra.ι Q v +
        CliffordAlgebra.ι Q v * CliffordAlgebra.ι Q u) * B := by
    noncomm_ring
  have hrhs :
      B * (CliffordAlgebra.ι Q u * CliffordAlgebra.ι Q v +
        CliffordAlgebra.ι Q v * CliffordAlgebra.ι Q u) -
      (CliffordAlgebra.ι Q u * CliffordAlgebra.ι Q v +
        CliffordAlgebra.ι Q v * CliffordAlgebra.ι Q u) * B = 0 := by
    rw [CliffordAlgebra.ι_mul_ι_add_swap, ← Algebra.commutes, sub_self]
  rw [hrhs, ← ι_adBivector Q hB u, ← ι_adBivector Q hB v] at hcl
  have h0 :
      (CliffordAlgebra.ι Q (adBivector Q B hB u) * CliffordAlgebra.ι Q v +
        CliffordAlgebra.ι Q v * CliffordAlgebra.ι Q (adBivector Q B hB u)) +
      (CliffordAlgebra.ι Q u * CliffordAlgebra.ι Q (adBivector Q B hB v) +
        CliffordAlgebra.ι Q (adBivector Q B hB v) * CliffordAlgebra.ι Q u) = 0 := by
    rw [← hcl]; abel
  rw [CliffordAlgebra.ι_mul_ι_add_swap, CliffordAlgebra.ι_mul_ι_add_swap, ← map_add] at h0
  exact algebraMap_injective Q (by simpa using h0)

theorem adHalfBivector_skew {B : CliffordAlgebra Q}
    (hB : B ∈ bivectorSubmodule Q) (u v : V) :
    QuadraticMap.polar Q (adHalfBivector Q B hB u) v +
      QuadraticMap.polar Q u (adHalfBivector Q B hB v) = 0 := by
  simp only [adHalfBivector, LinearMap.smul_apply, QuadraticMap.polar_smul_left,
    QuadraticMap.polar_smul_right, smul_eq_mul]
  have h := adBivector_skew Q hB u v
  rw [← mul_add, h, mul_zero]

/-- Any `Q`-skew endomorphism `A : V →ₗ[ℝ] V` preserves the quadratic form infinitesimally:
`polar Q (A v) v = 0`. -/
theorem polar_self_of_skew {A : V →ₗ[ℝ] V}
    (hA : ∀ u v : V, QuadraticMap.polar Q (A u) v + QuadraticMap.polar Q u (A v) = 0)
    (v : V) :
    QuadraticMap.polar Q (A v) v = 0 := by
  have h := hA v v
  rw [QuadraticMap.polar_comm Q v (A v)] at h
  linarith

/-- Vector-space Cayley orthogonal endomorphism `(1 - A) ∘ₗ (1 + A)⁻¹` in `Module.End ℝ V`. -/
def cayleyEnd (A : Module.End ℝ V) : Module.End ℝ V :=
  (1 - A).comp (Ring.inverse (1 + A))

theorem cayleyEnd_preserves_Q {A : Module.End ℝ V}
    (hA : ∀ u v : V, QuadraticMap.polar Q (A u) v + QuadraticMap.polar Q u (A v) = 0)
    (hU : IsUnit (1 + A)) (v : V) :
    Q (cayleyEnd A v) = Q v := by
  let w : V := Ring.inverse (1 + A) v
  have hw_add : (1 + A) w = v := by
    change ((1 + A) * Ring.inverse (1 + A)) v = v
    rw [Ring.mul_inverse_cancel (1 + A) hU]
    rfl
  have hv_eq : v = w + A w := by
    simpa [LinearMap.add_apply] using hw_add.symm
  have hcw_eq : cayleyEnd A v = w - A w := rfl
  have hpol : QuadraticMap.polar Q w (A w) = 0 := by
    rw [QuadraticMap.polar_comm]
    exact polar_self_of_skew Q hA w
  rw [hcw_eq, hv_eq, sub_eq_add_neg, QuadraticMap.map_add Q, QuadraticMap.map_neg Q,
    QuadraticMap.polar_neg_right, hpol, neg_zero, add_zero, QuadraticMap.map_add Q, hpol, add_zero]

theorem isUnit_one_sub_of_isUnit_one_add_skew_finite [FiniteDimensional ℝ V]
    (hND : Q.associated.Nondegenerate) {A : Module.End ℝ V}
    (hA : ∀ u v : V, QuadraticMap.polar Q (A u) v + QuadraticMap.polar Q u (A v) = 0)
    (hU : IsUnit ((1 : Module.End ℝ V) + A)) :
    IsUnit ((1 : Module.End ℝ V) - A) := by
  have hinj : Function.Injective ((1 : Module.End ℝ V) - A) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hv' : v - A v = 0 := hv
    have hAv : A v = v := (sub_eq_zero.mp hv').symm
    apply hND.1
    intro u
    have hsurj : Function.Surjective ((1 : Module.End ℝ V) + A) := by
      intro y
      refine ⟨Ring.inverse ((1 : Module.End ℝ V) + A) y, ?_⟩
      change (((1 : Module.End ℝ V) + A) * Ring.inverse ((1 : Module.End ℝ V) + A)) y = y
      rw [Ring.mul_inverse_cancel ((1 : Module.End ℝ V) + A) hU]
      rfl
    obtain ⟨w, rfl⟩ := hsurj u
    have hpol : Q (v + ((1 : Module.End ℝ V) + A) w) - Q v - Q (((1 : Module.End ℝ V) + A) w) = 0 := by
      change QuadraticMap.polar Q v (((1 : Module.End ℝ V) + A) w) = 0
      have hw : ((1 : Module.End ℝ V) + A) w = w + A w := rfl
      rw [hw, QuadraticMap.polar_add_right]
      have hsk := hA v w
      rw [hAv] at hsk
      exact hsk
    rw [QuadraticMap.associated_apply, hpol, smul_zero]
  rw [Module.End.isUnit_iff]
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- Induced orthogonal isometry `cayleyOrthogonal Q hA hU hUsub ∈ O(V, Q)` (`Q.IsometryEquiv Q`)
for any `Q`-skew `A` with `1 + A` and `1 - A` invertible. -/
def cayleyOrthogonal {A : Module.End ℝ V}
    (hA : ∀ u v : V, QuadraticMap.polar Q (A u) v + QuadraticMap.polar Q u (A v) = 0)
    (hU : IsUnit (1 + A)) (hUsub : IsUnit (1 - A)) : Q.IsometryEquiv Q where
  toLinearEquiv :=
    { toLinearMap := cayleyEnd A
      invFun := (1 + A).comp (Ring.inverse (1 - A))
      left_inv := fun v => by
        change ((1 + A) * Ring.inverse (1 - A) * ((1 - A) * Ring.inverse (1 + A))) v = v
        calc
          ((1 + A) * Ring.inverse (1 - A) * ((1 - A) * Ring.inverse (1 + A))) v
              = ((1 + A) * (Ring.inverse (1 - A) * (1 - A)) * Ring.inverse (1 + A)) v := by
                  simp only [mul_assoc]
          _ = ((1 + A) * Ring.inverse (1 + A)) v := by
                  rw [Ring.inverse_mul_cancel (1 - A) hUsub, mul_one]
          _ = v := by rw [Ring.mul_inverse_cancel (1 + A) hU]; rfl
      right_inv := fun v => by
        change ((1 - A) * Ring.inverse (1 + A) * ((1 + A) * Ring.inverse (1 - A))) v = v
        calc
          ((1 - A) * Ring.inverse (1 + A) * ((1 + A) * Ring.inverse (1 - A))) v
              = ((1 - A) * (Ring.inverse (1 + A) * (1 + A)) * Ring.inverse (1 - A)) v := by
                  simp only [mul_assoc]
          _ = ((1 - A) * Ring.inverse (1 - A)) v := by
                  rw [Ring.inverse_mul_cancel (1 + A) hU, mul_one]
          _ = v := by rw [Ring.mul_inverse_cancel (1 - A) hUsub]; rfl }
  map_app' := cayleyEnd_preserves_Q Q hA hU

/-- Finite-dimensional nondegenerate specialization of `cayleyOrthogonal` requiring only `IsUnit (1 + A)`. -/
def cayleyOrthogonalFinite [FiniteDimensional ℝ V] (hND : Q.associated.Nondegenerate)
    {A : Module.End ℝ V}
    (hA : ∀ u v : V, QuadraticMap.polar Q (A u) v + QuadraticMap.polar Q u (A v) = 0)
    (hU : IsUnit (1 + A)) : Q.IsometryEquiv Q :=
  cayleyOrthogonal Q hA hU (isUnit_one_sub_of_isUnit_one_add_skew_finite Q hND hA hU)

/-! ### Scalar-Square / Simple Bivector Theory and `Spin(V, Q)` -/

/-- A bivector has scalar square if `B ∈ bivectorSubmodule Q` and `B * B = c • 1`.
Every simple bivector `ι Q u * ι Q w` with `Q.IsOrtho u w` satisfies this property. -/
def IsScalarSquareBivector (B : CliffordAlgebra Q) : Prop :=
  B ∈ bivectorSubmodule Q ∧ ∃ c : ℝ, B * B = c • (1 : CliffordAlgebra Q)

private lemma end_cayley_comm_inv {T : Module.End ℝ V} (hU : IsUnit (1 + T)) :
    (1 - T) * Ring.inverse (1 + T) = Ring.inverse (1 + T) * (1 - T) := by
  have h1 : Ring.inverse (1 + T) * (1 + T) = 1 := Ring.inverse_mul_cancel (1 + T) hU
  have h2 : (1 + T) * Ring.inverse (1 + T) = 1 := Ring.mul_inverse_cancel (1 + T) hU
  have hcomm : (1 + T) * (1 - T) = (1 - T) * (1 + T) := by noncomm_ring
  calc
    (1 - T) * Ring.inverse (1 + T)
        = (Ring.inverse (1 + T) * (1 + T)) * ((1 - T) * Ring.inverse (1 + T)) := by
            rw [h1, one_mul]
    _ = Ring.inverse (1 + T) * ((1 + T) * (1 - T)) * Ring.inverse (1 + T) := by noncomm_ring
    _ = Ring.inverse (1 + T) * ((1 - T) * (1 + T)) * Ring.inverse (1 + T) := by rw [hcomm]
    _ = Ring.inverse (1 + T) * (1 - T) * ((1 + T) * Ring.inverse (1 + T)) := by noncomm_ring
    _ = Ring.inverse (1 + T) * (1 - T) := by rw [h2, mul_one]

private lemma end_quad_mul {T : Module.End ℝ V} {c : ℝ}
    (hcube : T * T * T = c • T) (r s a b d : ℝ) :
    ((1 : Module.End ℝ V) + r • T + s • (T * T)) * (a • 1 + b • T + d • (T * T)) =
      a • 1 + (b + r * a + (r * d + s * b) * c) • T +
        (d + r * b + s * a + s * d * c) • (T * T) := by
  have hT3 : T * (T * T) = c • T := by
    rw [← mul_assoc, hcube]
  calc
    ((1 : Module.End ℝ V) + r • T + s • (T * T)) * (a • 1 + b • T + d • (T * T))
        = (a • (1 : Module.End ℝ V) + b • T + d • (T * T)) +
            ((r * a) • T + (r * b) • (T * T) + (r * d * c) • T) +
            ((s * a) • (T * T) + (s * b * c) • T + (s * d * c) • (T * T)) := by
          simp only [add_mul, mul_add, one_mul, mul_one, mul_smul_comm, smul_mul_assoc,
            smul_add, mul_assoc]
          rw [hT3, mul_smul_comm]
          simp only [smul_smul]
          rw [mul_comm a r, mul_comm a s, mul_comm b r, mul_left_comm b s c,
            mul_left_comm d r c, mul_left_comm d s c]
          abel
      _ = a • 1 + (b • T + (r * a) • T + (r * d * c) • T + (s * b * c) • T) +
            (d • (T * T) + (r * b) • (T * T) + (s * a) • (T * T) + (s * d * c) • (T * T)) := by
          abel
      _ = a • 1 + (b + r * a + (r * d + s * b) * c) • T +
            (d + r * b + s * a + s * d * c) • (T * T) := by
          have hc1 : b + r * a + r * d * c + s * b * c = b + r * a + (r * d + s * b) * c := by ring
          rw [← add_smul, ← add_smul, ← add_smul, hc1, ← add_smul, ← add_smul, ← add_smul]

theorem simple_bivector_isScalarSquare {u w : V} (huw : Q.IsOrtho u w) (a : ℝ) :
    IsScalarSquareBivector Q (a • (CliffordAlgebra.ι Q u * CliffordAlgebra.ι Q w)) := by
  refine ⟨Submodule.smul_mem _ a (ortho_mul_mem_bivectorSubmodule Q huw),
    -(a ^ 2 * Q u * Q w), ?_⟩
  have hanti : CliffordAlgebra.ι Q w * CliffordAlgebra.ι Q u =
      -(CliffordAlgebra.ι Q u * CliffordAlgebra.ι Q w) :=
    CliffordAlgebra.ι_mul_ι_comm_of_isOrtho (Q := Q) huw.symm
  calc
    (a • (CliffordAlgebra.ι Q u * CliffordAlgebra.ι Q w)) *
        (a • (CliffordAlgebra.ι Q u * CliffordAlgebra.ι Q w))
        = (a * a) • (CliffordAlgebra.ι Q u * (CliffordAlgebra.ι Q w * CliffordAlgebra.ι Q u) *
            CliffordAlgebra.ι Q w) := by
          rw [smul_mul_smul_comm]; congr 1; noncomm_ring
    _ = (a * a) • (-(CliffordAlgebra.ι Q u * CliffordAlgebra.ι Q u *
            (CliffordAlgebra.ι Q w * CliffordAlgebra.ι Q w))) := by
          rw [hanti]; congr 1; noncomm_ring
    _ = -(a ^ 2 * Q u * Q w) • (1 : CliffordAlgebra Q) := by
          have hsc : -(a * a * (Q u * Q w)) = -(a ^ 2 * Q u * Q w) := by ring
          rw [CliffordAlgebra.ι_sq_scalar, CliffordAlgebra.ι_sq_scalar,
            Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
            smul_mul_smul_comm, mul_one, smul_neg, smul_smul, ← neg_smul, hsc]

theorem isUnit_one_add_iff_ne_of_sq_scalar {B : CliffordAlgebra Q}
    (hB : B ∈ bivectorSubmodule Q) {c : ℝ} (hc : B * B = c • (1 : CliffordAlgebra Q)) :
    IsUnit (1 + B) ↔ 1 - c ≠ 0 := by
  have hprod : (1 + B) * (1 - B) = (1 - c) • (1 : CliffordAlgebra Q) := by
    calc
      (1 + B) * (1 - B) = 1 - B * B := by noncomm_ring
      _ = 1 - c • (1 : CliffordAlgebra Q) := by rw [hc]
      _ = (1 - c) • (1 : CliffordAlgebra Q) := by rw [sub_smul, one_smul]
  have hprod' : (1 - B) * (1 + B) = (1 - c) • (1 : CliffordAlgebra Q) := by
    calc
      (1 - B) * (1 + B) = 1 - B * B := by noncomm_ring
      _ = (1 - c) • (1 : CliffordAlgebra Q) := by rw [hc, sub_smul, one_smul]
  constructor
  · intro hU hzero
    rw [hzero, zero_smul] at hprod
    have h1m : 1 - B = 0 := (IsUnit.mul_right_eq_zero hU).mp hprod
    have hB1 : B = 1 := (sub_eq_zero.mp h1m).symm
    have hrev : CliffordAlgebra.reverse B = -B := reverse_bivector_eq_neg Q hB
    rw [hB1, CliffordAlgebra.reverse.map_one] at hrev
    have h2 : algebraMap ℝ (CliffordAlgebra Q) 2 = algebraMap ℝ (CliffordAlgebra Q) 0 := by
      have hsub := congrArg (fun z : CliffordAlgebra Q => 1 - z) hrev
      rw [sub_self, sub_neg_eq_add] at hsub
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, zero_smul,
        two_smul ℝ (1 : CliffordAlgebra Q)]
      exact hsub.symm
    have h20 : (2 : ℝ) = 0 := algebraMap_injective Q h2
    norm_num at h20
  · intro hne
    refine ⟨⟨1 + B, (1 - c)⁻¹ • (1 - B), ?_, ?_⟩, rfl⟩
    · rw [mul_smul_comm, hprod, smul_smul, inv_mul_cancel₀ hne, one_smul]
    · rw [smul_mul_assoc, hprod', smul_smul, inv_mul_cancel₀ hne, one_smul]

theorem ringInverse_one_add_of_sq_scalar {B : CliffordAlgebra Q}
    {c : ℝ} (hc : B * B = c • (1 : CliffordAlgebra Q)) (hne : 1 - c ≠ 0) :
    Ring.inverse (1 + B) = (1 - c)⁻¹ • (1 - B) := by
  have hprod : (1 + B) * ((1 - c)⁻¹ • (1 - B)) = 1 := by
    rw [mul_smul_comm, show (1 + B) * (1 - B) = (1 - c) • (1 : CliffordAlgebra Q) by
      calc (1 + B) * (1 - B) = 1 - B * B := by noncomm_ring
        _ = (1 - c) • (1 : CliffordAlgebra Q) := by rw [hc, sub_smul, one_smul],
      smul_smul, inv_mul_cancel₀ hne, one_smul]
  have hprod' : ((1 - c)⁻¹ • (1 - B)) * (1 + B) = 1 := by
    rw [smul_mul_assoc, show (1 - B) * (1 + B) = (1 - c) • (1 : CliffordAlgebra Q) by
      calc (1 - B) * (1 + B) = 1 - B * B := by noncomm_ring
        _ = (1 - c) • (1 : CliffordAlgebra Q) := by rw [hc, sub_smul, one_smul],
      smul_smul, inv_mul_cancel₀ hne, one_smul]
  have hU : IsUnit (1 + B) := ⟨⟨1 + B, (1 - c)⁻¹ • (1 - B), hprod, hprod'⟩, rfl⟩
  apply (IsUnit.mul_left_inj hU).mp
  rw [Ring.inverse_mul_cancel (1 + B) hU, hprod']

/-- For any scalar-square bivector (`B * B = c • 1`), `T = adHalfBivector Q B hB`
satisfies the cubic identity `T ^ 3 = c • T`. -/
theorem adHalfBivector_cube_of_sq_scalar {B : CliffordAlgebra Q}
    (hB : B ∈ bivectorSubmodule Q) {c : ℝ} (hc : B * B = c • (1 : CliffordAlgebra Q)) :
    (adHalfBivector Q B hB) ^ 3 = c • adHalfBivector Q B hB := by
  ext v
  apply ι_injective Q
  let T := adHalfBivector Q B hB
  have hT1 : CliffordAlgebra.ι Q (T v) =
      (1 / 2 : ℝ) • (B * CliffordAlgebra.ι Q v - CliffordAlgebra.ι Q v * B) :=
    ι_adHalfBivector Q hB v
  have hT2 : CliffordAlgebra.ι Q (T (T v)) =
      (1 / 2 : ℝ) • (c • CliffordAlgebra.ι Q v - B * CliffordAlgebra.ι Q v * B) := by
    rw [ι_adHalfBivector Q hB (T v), hT1, mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_smul]
    have hcalc : B * (B * CliffordAlgebra.ι Q v - CliffordAlgebra.ι Q v * B) -
        (B * CliffordAlgebra.ι Q v - CliffordAlgebra.ι Q v * B) * B =
        (B * B) * CliffordAlgebra.ι Q v - (2 : ℝ) • (B * CliffordAlgebra.ι Q v * B) +
          CliffordAlgebra.ι Q v * (B * B) := by
      rw [two_smul ℝ]; noncomm_ring
    rw [hcalc, hc, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      show c • CliffordAlgebra.ι Q v - (2 : ℝ) • (B * CliffordAlgebra.ι Q v * B) +
          c • CliffordAlgebra.ι Q v =
        (2 : ℝ) • (c • CliffordAlgebra.ι Q v - B * CliffordAlgebra.ι Q v * B) by
        rw [two_smul ℝ, two_smul ℝ]; abel,
      smul_smul]
    have hsc : (1 / 2 : ℝ) * (1 / 2) * 2 = 1 / 2 := by ring
    rw [hsc]
  have hT3 : CliffordAlgebra.ι Q (T (T (T v))) =
      c • CliffordAlgebra.ι Q (T v) := by
    rw [ι_adHalfBivector Q hB (T (T v)), hT2, mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_smul]
    have hcalc : B * (c • CliffordAlgebra.ι Q v - B * CliffordAlgebra.ι Q v * B) -
        (c • CliffordAlgebra.ι Q v - B * CliffordAlgebra.ι Q v * B) * B =
        c • (B * CliffordAlgebra.ι Q v - CliffordAlgebra.ι Q v * B) -
          ((B * B) * CliffordAlgebra.ι Q v * B - B * CliffordAlgebra.ι Q v * (B * B)) := by
      rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub]
      noncomm_ring
    have hinner :
        (c • (1 : CliffordAlgebra Q)) * CliffordAlgebra.ι Q v * B -
          B * CliffordAlgebra.ι Q v * (c • (1 : CliffordAlgebra Q)) =
          -(c • (B * CliffordAlgebra.ι Q v - CliffordAlgebra.ι Q v * B)) := by
      rw [smul_mul_assoc, smul_mul_assoc, one_mul, mul_smul_comm, mul_one, ← smul_sub,
        ← smul_neg, neg_sub]
    rw [hcalc, hc, hinner, sub_neg_eq_add, ← two_smul ℝ, smul_smul, smul_smul, hT1, smul_smul]
    have hsc : (1 / 2 : ℝ) * (1 / 2) * 2 * c = c * (1 / 2) := by ring
    rw [hsc]
  change CliffordAlgebra.ι Q ((T ^ 3) v) = CliffordAlgebra.ι Q ((c • T) v)
  rw [show (T ^ 3) v = T (T (T v)) by rfl, hT3, LinearMap.smul_apply, map_smul]

theorem isUnit_one_add_adHalfBivector_of_sq_scalar {B : CliffordAlgebra Q}
    (hB : B ∈ bivectorSubmodule Q) {c : ℝ} (hc : B * B = c • (1 : CliffordAlgebra Q))
    (hne : 1 - c ≠ 0) :
    IsUnit (1 + adHalfBivector Q B hB) := by
  let T := adHalfBivector Q B hB
  have hcube : T * T * T = c • T := by
    simpa [pow_three, mul_assoc] using adHalfBivector_cube_of_sq_scalar Q hB hc
  let invT : Module.End ℝ V := (1 - c)⁻¹ • ((1 - c) • (1 : Module.End ℝ V) - T + T * T)
  have hR : (1 + T) * invT = 1 := by
    dsimp [invT]
    rw [mul_smul_comm]
    have hpoly : (1 + T) * ((1 - c) • (1 : Module.End ℝ V) - T + T * T) =
        (1 - c) • (1 : Module.End ℝ V) := by
      have hsubT : (1 - c) • T = T - c • T := by rw [sub_smul, one_smul]
      simp only [add_mul, mul_add, mul_sub, one_mul, mul_one, mul_smul_comm, smul_add,
        ← mul_assoc, hcube]
      rw [hsubT]
      abel
    rw [hpoly, smul_smul, inv_mul_cancel₀ hne, one_smul]
  have hL : invT * (1 + T) = 1 := by
    dsimp [invT]
    rw [smul_mul_assoc]
    have hpoly : ((1 - c) • (1 : Module.End ℝ V) - T + T * T) * (1 + T) =
        (1 - c) • (1 : Module.End ℝ V) := by
      have hsubT : (1 - c) • T = T - c • T := by rw [sub_smul, one_smul]
      simp only [mul_add, add_mul, sub_mul, mul_one, one_mul, smul_mul_assoc, hcube]
      rw [hsubT]
      abel
    rw [hpoly, smul_smul, inv_mul_cancel₀ hne, one_smul]
  exact ⟨⟨1 + T, invT, hR, hL⟩, rfl⟩

theorem isUnit_one_sub_adHalfBivector_of_sq_scalar {B : CliffordAlgebra Q}
    (hB : B ∈ bivectorSubmodule Q) {c : ℝ} (hc : B * B = c • (1 : CliffordAlgebra Q))
    (hne : 1 - c ≠ 0) :
    IsUnit (1 - adHalfBivector Q B hB) := by
  let T := adHalfBivector Q B hB
  have hcube : T * T * T = c • T := by
    simpa [pow_three, mul_assoc] using adHalfBivector_cube_of_sq_scalar Q hB hc
  let invT : Module.End ℝ V := (1 - c)⁻¹ • ((1 - c) • (1 : Module.End ℝ V) + T + T * T)
  have hR : (1 - T) * invT = 1 := by
    dsimp [invT]
    rw [mul_smul_comm]
    have hpoly : (1 - T) * ((1 - c) • (1 : Module.End ℝ V) + T + T * T) =
        (1 - c) • (1 : Module.End ℝ V) := by
      have hsubT : (1 - c) • T = T - c • T := by rw [sub_smul, one_smul]
      simp only [sub_mul, mul_add, one_mul, mul_one, mul_smul_comm, smul_sub,
        ← mul_assoc, hcube]
      rw [hsubT]
      abel
    rw [hpoly, smul_smul, inv_mul_cancel₀ hne, one_smul]
  have hL : invT * (1 - T) = 1 := by
    dsimp [invT]
    rw [smul_mul_assoc]
    have hpoly : ((1 - c) • (1 : Module.End ℝ V) + T + T * T) * (1 - T) =
        (1 - c) • (1 : Module.End ℝ V) := by
      have hsubT : (1 - c) • T = T - c • T := by rw [sub_smul, one_smul]
      simp only [mul_sub, add_mul, mul_one, one_mul, smul_mul_assoc, hcube]
      rw [hsubT]
      abel
    rw [hpoly, smul_smul, inv_mul_cancel₀ hne, one_smul]
  exact ⟨⟨1 - T, invT, hR, hL⟩, rfl⟩

/-- Exact vector-sandwich formula for any scalar-square bivector `B` (`B * B = c • 1`)
with `IsUnit (1 + B)`: the Cayley rotor sandwich maps `ι Q v` to `ι Q ((cayleyEnd T ^ 2) v)`
where `T = adHalfBivector Q B hB`. -/
theorem cayleyRotor_simple_sandwich_eq_sq {B : CliffordAlgebra Q}
    (hB : B ∈ bivectorSubmodule Q) {c : ℝ} (hc : B * B = c • (1 : CliffordAlgebra Q))
    (hU : IsUnit (1 + B)) (v : V) :
    cayleyRotor Q B * CliffordAlgebra.ι Q v * CliffordAlgebra.reverse (cayleyRotor Q B) =
      CliffordAlgebra.ι Q ((cayleyEnd (adHalfBivector Q B hB) ^ 2) v) := by
  have hne : 1 - c ≠ 0 := (isUnit_one_add_iff_ne_of_sq_scalar Q hB hc).mp hU
  let T := adHalfBivector Q B hB
  have hUT : IsUnit (1 + T) := isUnit_one_add_adHalfBivector_of_sq_scalar Q hB hc hne
  have hR_eq : cayleyRotor Q B = (1 - c)⁻¹ • ((1 + c) • (1 : CliffordAlgebra Q) - (2 : ℝ) • B) := by
    rw [cayleyRotor, ringInverse_one_add_of_sq_scalar Q hc hne, mul_smul_comm]
    congr 1
    calc
      (1 - B) * (1 - B) = 1 - (2 : ℝ) • B + B * B := by
        rw [two_smul ℝ]; noncomm_ring
      _ = 1 - (2 : ℝ) • B + c • (1 : CliffordAlgebra Q) := by rw [hc]
      _ = (1 + c) • (1 : CliffordAlgebra Q) - (2 : ℝ) • B := by
        rw [add_smul, one_smul]; abel
  have hRrev_eq : CliffordAlgebra.reverse (cayleyRotor Q B) =
      (1 - c)⁻¹ • ((1 + c) • (1 : CliffordAlgebra Q) + (2 : ℝ) • B) := by
    rw [hR_eq, map_smul, map_sub, map_smul, CliffordAlgebra.reverse.map_one, map_smul,
      reverse_bivector_eq_neg Q hB, smul_neg, sub_neg_eq_add]
  have hT1 : CliffordAlgebra.ι Q v * B - B * CliffordAlgebra.ι Q v =
      -(2 : ℝ) • CliffordAlgebra.ι Q (T v) := by
    have h := ι_adHalfBivector Q hB v
    have h2 : (2 : ℝ) • CliffordAlgebra.ι Q (T v) =
        B * CliffordAlgebra.ι Q v - CliffordAlgebra.ι Q v * B := by
      rw [h, smul_smul]; norm_num
    rw [neg_smul, h2]
    noncomm_ring
  have hT2 : B * CliffordAlgebra.ι Q v * B =
      c • CliffordAlgebra.ι Q v - (2 : ℝ) • CliffordAlgebra.ι Q (T (T v)) := by
    have h := ι_adHalfBivector Q hB (T v)
    rw [ι_adHalfBivector Q hB v, mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_smul] at h
    have hcalc : B * (B * CliffordAlgebra.ι Q v - CliffordAlgebra.ι Q v * B) -
        (B * CliffordAlgebra.ι Q v - CliffordAlgebra.ι Q v * B) * B =
        (B * B) * CliffordAlgebra.ι Q v - (2 : ℝ) • (B * CliffordAlgebra.ι Q v * B) +
          CliffordAlgebra.ι Q v * (B * B) := by
      rw [two_smul ℝ]; noncomm_ring
    rw [hcalc, hc, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      show c • CliffordAlgebra.ι Q v - (2 : ℝ) • (B * CliffordAlgebra.ι Q v * B) +
          c • CliffordAlgebra.ι Q v =
        (2 : ℝ) • (c • CliffordAlgebra.ι Q v - B * CliffordAlgebra.ι Q v * B) by
        rw [two_smul ℝ, two_smul ℝ]; abel,
      smul_smul] at h
    have hhalf : (1 / 2 : ℝ) * (1 / 2) * 2 = (1 / 2 : ℝ) := by norm_num
    rw [hhalf] at h
    have h4 : (2 : ℝ) • CliffordAlgebra.ι Q (T (T v)) =
        c • CliffordAlgebra.ι Q v - B * CliffordAlgebra.ι Q v * B := by
      rw [h, smul_smul]; norm_num
    rw [h4]; abel
  have hLHS :
      cayleyRotor Q B * CliffordAlgebra.ι Q v * CliffordAlgebra.reverse (cayleyRotor Q B) =
        ((1 - c)⁻¹ * (1 - c)⁻¹) •
          (((1 - c) ^ 2) • CliffordAlgebra.ι Q v -
            (4 * (1 + c)) • CliffordAlgebra.ι Q (T v) +
            (8 : ℝ) • CliffordAlgebra.ι Q (T (T v))) := by
    rw [hRrev_eq, hR_eq, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_smul]
    congr 1
    calc
      ((1 + c) • (1 : CliffordAlgebra Q) - (2 : ℝ) • B) * CliffordAlgebra.ι Q v *
          ((1 + c) • (1 : CliffordAlgebra Q) + (2 : ℝ) • B)
          = ((1 + c) ^ 2) • CliffordAlgebra.ι Q v +
              (2 * (1 + c)) • (CliffordAlgebra.ι Q v * B - B * CliffordAlgebra.ι Q v) -
              (4 : ℝ) • (B * CliffordAlgebra.ι Q v * B) := by
            simp only [sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
              smul_sub, smul_smul]
            have h1c : 1 + c + (1 + c) * c = (1 + c) ^ 2 := by ring
            have h2c : (1 + c) * 2 = 2 * (1 + c) := by ring
            have h2c' : 2 + 2 * c = 2 * (1 + c) := by rw [mul_add, mul_one]
            have h4 : (2 : ℝ) * 2 = 4 := by norm_num
            rw [h1c, h2c, h2c', h4]
            abel
      _ = ((1 + c) ^ 2) • CliffordAlgebra.ι Q v +
            (2 * (1 + c)) • (-(2 : ℝ) • CliffordAlgebra.ι Q (T v)) -
            (4 : ℝ) • (c • CliffordAlgebra.ι Q v - (2 : ℝ) • CliffordAlgebra.ι Q (T (T v))) := by
          rw [hT1, hT2]
      _ = ((1 - c) ^ 2) • CliffordAlgebra.ι Q v -
            (4 * (1 + c)) • CliffordAlgebra.ι Q (T v) +
            (8 : ℝ) • CliffordAlgebra.ι Q (T (T v)) := by
          simp only [smul_sub, smul_smul]
          have h1 : (1 + c) ^ 2 - 4 * c = (1 - c) ^ 2 := by ring
          have h2 : 2 * (1 + c) * (-2) = -(4 * (1 + c)) := by ring
          have h3 : (4 : ℝ) * 2 = 8 := by norm_num
          rw [h2, h3, neg_smul]
          calc
            ((1 + c) ^ 2) • CliffordAlgebra.ι Q v + -((4 * (1 + c)) • CliffordAlgebra.ι Q (T v)) -
                ((4 * c) • CliffordAlgebra.ι Q v - (8 : ℝ) • CliffordAlgebra.ι Q (T (T v)))
                = (((1 + c) ^ 2) • CliffordAlgebra.ι Q v - (4 * c) • CliffordAlgebra.ι Q v) -
                    (4 * (1 + c)) • CliffordAlgebra.ι Q (T v) +
                    (8 : ℝ) • CliffordAlgebra.ι Q (T (T v)) := by abel
            _ = ((1 - c) ^ 2) • CliffordAlgebra.ι Q v -
                  (4 * (1 + c)) • CliffordAlgebra.ι Q (T v) +
                  (8 : ℝ) • CliffordAlgebra.ι Q (T (T v)) := by rw [← sub_smul, h1]
  let W : Module.End ℝ V :=
    ((1 - c)⁻¹ * (1 - c)⁻¹) •
      (((1 - c) ^ 2) • (1 : Module.End ℝ V) - (4 * (1 + c)) • T + (8 : ℝ) • (T * T))
  have hcube : T * T * T = c • T := by
    simpa [pow_three, mul_assoc] using adHalfBivector_cube_of_sq_scalar Q hB hc
  have hW_eq : (1 + T) * (1 + T) * W = ((1 - T) * (1 - T)) := by
    have h12 : (1 + T) * (1 + T) = (1 : Module.End ℝ V) + (2 : ℝ) • T + T * T := by
      rw [two_smul ℝ]; noncomm_ring
    have hm2 : (1 - T) * (1 - T) = (1 : Module.End ℝ V) - (2 : ℝ) • T + T * T := by
      rw [two_smul ℝ]; noncomm_ring
    dsimp [W]
    rw [mul_smul_comm, h12]
    have hpoly :
        ((1 : Module.End ℝ V) + (2 : ℝ) • T + T * T) *
          (((1 - c) ^ 2) • (1 : Module.End ℝ V) - (4 * (1 + c)) • T + (8 : ℝ) • (T * T)) =
        ((1 - c) ^ 2) • ((1 : Module.End ℝ V) - (2 : ℝ) • T + T * T) := by
      have hsub1 :
          ((1 - c) ^ 2) • (1 : Module.End ℝ V) - (4 * (1 + c)) • T + (8 : ℝ) • (T * T) =
            ((1 - c) ^ 2) • (1 : Module.End ℝ V) + (-(4 * (1 + c))) • T + (8 : ℝ) • (T * T) := by
        rw [sub_eq_add_neg, neg_smul]
      have h_one : (1 : Module.End ℝ V) + (2 : ℝ) • T + T * T =
          (1 : Module.End ℝ V) + (2 : ℝ) • T + (1 : ℝ) • (T * T) := by rw [one_smul]
      rw [h_one, hsub1, end_quad_mul hcube]
      have ha : -(4 * (1 + c)) + 2 * (1 - c) ^ 2 + (2 * 8 + 1 * -(4 * (1 + c))) * c =
          -((1 - c) ^ 2 * 2) := by ring
      have hb : 8 + 2 * -(4 * (1 + c)) + 1 * (1 - c) ^ 2 + 1 * 8 * c = (1 - c) ^ 2 := by ring
      rw [ha, hb, smul_add, smul_sub, smul_smul, neg_smul, ← sub_eq_add_neg]
    rw [hpoly, hm2, smul_smul]
    have hinv : ((1 - c)⁻¹ * (1 - c)⁻¹) * (1 - c) ^ 2 = 1 := by
      field_simp [hne]
    rw [hinv, one_smul]
  have hC_eq : cayleyEnd T ^ 2 = W := by
    have hcomm : (1 - T) * Ring.inverse (1 + T) = Ring.inverse (1 + T) * (1 - T) :=
      end_cayley_comm_inv hUT
    have hsq : cayleyEnd T ^ 2 = ((1 - T) * (1 - T)) * (Ring.inverse (1 + T) * Ring.inverse (1 + T)) := by
      calc
        cayleyEnd T ^ 2 = ((1 - T) * Ring.inverse (1 + T)) * ((1 - T) * Ring.inverse (1 + T)) := by
          rw [sq]; rfl
        _ = (1 - T) * (Ring.inverse (1 + T) * (1 - T)) * Ring.inverse (1 + T) := by noncomm_ring
        _ = (1 - T) * ((1 - T) * Ring.inverse (1 + T)) * Ring.inverse (1 + T) := by rw [← hcomm]
        _ = ((1 - T) * (1 - T)) * (Ring.inverse (1 + T) * Ring.inverse (1 + T)) := by noncomm_ring
    have hTW : T * W = W * T := by
      dsimp [W]
      rw [mul_smul_comm, smul_mul_assoc]
      congr 1
      simp only [mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one,
        mul_smul_comm, smul_mul_assoc]
      noncomm_ring
    have hinvW : Ring.inverse (1 + T) * W = W * Ring.inverse (1 + T) := by
      have h1pTW : (1 + T) * W = W * (1 + T) := by
        rw [add_mul, mul_add, one_mul, mul_one, hTW]
      calc
        Ring.inverse (1 + T) * W
            = Ring.inverse (1 + T) * W * ((1 + T) * Ring.inverse (1 + T)) := by
                rw [Ring.mul_inverse_cancel (1 + T) hUT, mul_one]
        _ = Ring.inverse (1 + T) * (W * (1 + T)) * Ring.inverse (1 + T) := by noncomm_ring
        _ = Ring.inverse (1 + T) * ((1 + T) * W) * Ring.inverse (1 + T) := by rw [h1pTW]
        _ = (Ring.inverse (1 + T) * (1 + T)) * W * Ring.inverse (1 + T) := by noncomm_ring
        _ = W * Ring.inverse (1 + T) := by rw [Ring.inverse_mul_cancel (1 + T) hUT, one_mul]
    have hinv2W : W * (Ring.inverse (1 + T) * Ring.inverse (1 + T)) =
        (Ring.inverse (1 + T) * Ring.inverse (1 + T)) * W := by
      calc
        W * (Ring.inverse (1 + T) * Ring.inverse (1 + T))
            = (W * Ring.inverse (1 + T)) * Ring.inverse (1 + T) := by noncomm_ring
        _ = (Ring.inverse (1 + T) * W) * Ring.inverse (1 + T) := by rw [← hinvW]
        _ = Ring.inverse (1 + T) * (W * Ring.inverse (1 + T)) := by noncomm_ring
        _ = (Ring.inverse (1 + T) * Ring.inverse (1 + T)) * W := by rw [← hinvW, mul_assoc]
    have hinv2_mul :
        ((1 + T) * (1 + T)) * (Ring.inverse (1 + T) * Ring.inverse (1 + T)) = 1 := by
      calc
        ((1 + T) * (1 + T)) * (Ring.inverse (1 + T) * Ring.inverse (1 + T))
            = (1 + T) * ((1 + T) * Ring.inverse (1 + T)) * Ring.inverse (1 + T) := by noncomm_ring
        _ = (1 + T) * Ring.inverse (1 + T) := by
            conv_lhs => rw [Ring.mul_inverse_cancel (1 + T) hUT, mul_one]
        _ = 1 := Ring.mul_inverse_cancel (1 + T) hUT
    calc
      cayleyEnd T ^ 2
          = ((1 - T) * (1 - T)) * (Ring.inverse (1 + T) * Ring.inverse (1 + T)) := hsq
      _ = ((1 + T) * (1 + T) * W) * (Ring.inverse (1 + T) * Ring.inverse (1 + T)) := by
            rw [hW_eq]
      _ = ((1 + T) * (1 + T)) * (W * (Ring.inverse (1 + T) * Ring.inverse (1 + T))) := by
            rw [mul_assoc]
      _ = (((1 + T) * (1 + T)) * (Ring.inverse (1 + T) * Ring.inverse (1 + T))) * W := by
            rw [hinv2W, ← mul_assoc]
      _ = W := by rw [hinv2_mul, one_mul]
  rw [hLHS, hC_eq]
  dsimp [W]
  simp only [one_apply_eq_self, mul_apply_eq_comp, map_smul, map_add, map_sub]

theorem cayleyRotor_simple_sandwich_mem_range_iota {B : CliffordAlgebra Q}
    (hB : B ∈ bivectorSubmodule Q) {c : ℝ} (hc : B * B = c • (1 : CliffordAlgebra Q))
    (hU : IsUnit (1 + B)) (v : V) :
    cayleyRotor Q B * CliffordAlgebra.ι Q v * CliffordAlgebra.reverse (cayleyRotor Q B) ∈
      Set.range (CliffordAlgebra.ι Q) :=
  ⟨(cayleyEnd (adHalfBivector Q B hB) ^ 2) v,
    (cayleyRotor_simple_sandwich_eq_sq Q hB hc hU v).symm⟩

theorem cayleyRotor_simple_sandwich_preserves_Q {B : CliffordAlgebra Q}
    (hB : B ∈ bivectorSubmodule Q) {c : ℝ} (hc : B * B = c • (1 : CliffordAlgebra Q))
    (hU : IsUnit (1 + B)) (v : V) :
    Q ((cayleyEnd (adHalfBivector Q B hB) ^ 2) v) = Q v := by
  have hne : 1 - c ≠ 0 := (isUnit_one_add_iff_ne_of_sq_scalar Q hB hc).mp hU
  have hUT : IsUnit (1 + adHalfBivector Q B hB) :=
    isUnit_one_add_adHalfBivector_of_sq_scalar Q hB hc hne
  change Q (cayleyEnd (adHalfBivector Q B hB) (cayleyEnd (adHalfBivector Q B hB) v)) = Q v
  rw [cayleyEnd_preserves_Q Q (adHalfBivector_skew Q hB) hUT,
    cayleyEnd_preserves_Q Q (adHalfBivector_skew Q hB) hUT]

/-- When `1 + c ≠ 0`, the simple Cayley rotor sandwich equals a single vector Cayley orthogonal
map `cayleyEnd ((1 / (1 + c)) • adBivector Q B hB)`. -/
theorem cayleyRotor_simple_sandwich_eq_cayleyEnd {B : CliffordAlgebra Q}
    (hB : B ∈ bivectorSubmodule Q) {c : ℝ} (hc : B * B = c • (1 : CliffordAlgebra Q))
    (hU : IsUnit (1 + B)) (h1pc : 1 + c ≠ 0) (v : V) :
    let S : Module.End ℝ V := (1 / (1 + c)) • adBivector Q B hB
    IsUnit (1 + S) ∧
    cayleyRotor Q B * CliffordAlgebra.ι Q v * CliffordAlgebra.reverse (cayleyRotor Q B) =
      CliffordAlgebra.ι Q (cayleyEnd S v) := by
  intro S
  have hne : 1 - c ≠ 0 := (isUnit_one_add_iff_ne_of_sq_scalar Q hB hc).mp hU
  let T := adHalfBivector Q B hB
  have hST : S = (2 / (1 + c)) • T := by
    dsimp [S, T, adHalfBivector]
    rw [smul_smul]
    congr 1
    ring
  have hcube : T * T * T = c • T := by
    simpa [pow_three, mul_assoc] using adHalfBivector_cube_of_sq_scalar Q hB hc
  let W : Module.End ℝ V :=
    ((1 - c)⁻¹ * (1 - c)⁻¹) •
      (((1 - c) ^ 2) • (1 : Module.End ℝ V) - (4 * (1 + c)) • T + (8 : ℝ) • (T * T))
  have hinvS : IsUnit (1 + S) := by
    let invS : Module.End ℝ V :=
      ((1 - c)⁻¹ * (1 - c)⁻¹) •
        (((1 - c) ^ 2) • (1 : Module.End ℝ V) - (2 * (1 + c)) • T + (4 : ℝ) • (T * T))
    have hR : (1 + S) * invS = 1 := by
      dsimp [invS]
      rw [mul_smul_comm, hST]
      have hpoly :
          ((1 : Module.End ℝ V) + (2 / (1 + c)) • T) *
            (((1 - c) ^ 2) • (1 : Module.End ℝ V) - (2 * (1 + c)) • T + (4 : ℝ) • (T * T)) =
          ((1 - c) ^ 2) • (1 : Module.End ℝ V) := by
        have h0 :
            ((1 : Module.End ℝ V) + (2 / (1 + c)) • T) *
              (((1 - c) ^ 2) • (1 : Module.End ℝ V) - (2 * (1 + c)) • T + (4 : ℝ) • (T * T)) =
            ((1 : Module.End ℝ V) + (2 / (1 + c)) • T + (0 : ℝ) • (T * T)) *
              (((1 - c) ^ 2) • (1 : Module.End ℝ V) + (-(2 * (1 + c))) • T + (4 : ℝ) • (T * T)) := by
          rw [zero_smul, add_zero, sub_eq_add_neg, neg_smul]
        rw [h0, end_quad_mul hcube]
        have ha : -(2 * (1 + c)) + (2 / (1 + c)) * (1 - c) ^ 2 +
            (2 / (1 + c) * 4 + 0 * -(2 * (1 + c))) * c = 0 := by
          field_simp [h1pc]; ring
        have hb : 4 + (2 / (1 + c)) * -(2 * (1 + c)) + 0 * (1 - c) ^ 2 + 0 * 4 * c = 0 := by
          field_simp [h1pc]; ring
        rw [ha, hb, zero_smul, zero_smul, add_zero, add_zero]
      rw [hpoly, smul_smul]
      have hsc : ((1 - c)⁻¹ * (1 - c)⁻¹) * (1 - c) ^ 2 = 1 := by field_simp [hne]
      rw [hsc, one_smul]
    have hL : invS * (1 + S) = 1 := by
      have hcommS : (1 + S) * invS = invS * (1 + S) := by
        dsimp [invS]
        rw [mul_smul_comm, smul_mul_assoc]
        congr 1
        have hTX : T * (((1 - c) ^ 2) • (1 : Module.End ℝ V) - (2 * (1 + c)) • T + (4 : ℝ) • (T * T)) =
            (((1 - c) ^ 2) • (1 : Module.End ℝ V) - (2 * (1 + c)) • T + (4 : ℝ) • (T * T)) * T := by
          simp only [mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one,
            mul_smul_comm, smul_mul_assoc, mul_assoc]
        calc
          ((1 : Module.End ℝ V) + S) *
              (((1 - c) ^ 2) • (1 : Module.End ℝ V) - (2 * (1 + c)) • T + (4 : ℝ) • (T * T))
              = (((1 - c) ^ 2) • (1 : Module.End ℝ V) - (2 * (1 + c)) • T + (4 : ℝ) • (T * T)) +
                  (2 / (1 + c)) • (T * (((1 - c) ^ 2) • (1 : Module.End ℝ V) - (2 * (1 + c)) • T +
                    (4 : ℝ) • (T * T))) := by
                rw [hST, add_mul, one_mul, smul_mul_assoc]
          _ = (((1 - c) ^ 2) • (1 : Module.End ℝ V) - (2 * (1 + c)) • T + (4 : ℝ) • (T * T)) +
                (2 / (1 + c)) • ((((1 - c) ^ 2) • (1 : Module.End ℝ V) - (2 * (1 + c)) • T +
                  (4 : ℝ) • (T * T)) * T) := by rw [hTX]
          _ = (((1 - c) ^ 2) • (1 : Module.End ℝ V) - (2 * (1 + c)) • T + (4 : ℝ) • (T * T)) *
                ((1 : Module.End ℝ V) + S) := by
              rw [hST]
              rw [mul_add _ (1 : Module.End ℝ V) _, mul_one, mul_smul_comm]
      rw [← hcommS, hR]
    exact ⟨⟨1 + S, invS, hR, hL⟩, rfl⟩
  have hSW : (1 + S) * W = 1 - S := by
    dsimp [W]
    rw [mul_smul_comm, hST]
    have hpoly :
        ((1 : Module.End ℝ V) + (2 / (1 + c)) • T) *
          (((1 - c) ^ 2) • (1 : Module.End ℝ V) - (4 * (1 + c)) • T + (8 : ℝ) • (T * T)) =
        ((1 - c) ^ 2) • ((1 : Module.End ℝ V) - (2 / (1 + c)) • T) := by
      have h0 :
          ((1 : Module.End ℝ V) + (2 / (1 + c)) • T) *
            (((1 - c) ^ 2) • (1 : Module.End ℝ V) - (4 * (1 + c)) • T + (8 : ℝ) • (T * T)) =
          ((1 : Module.End ℝ V) + (2 / (1 + c)) • T + (0 : ℝ) • (T * T)) *
            (((1 - c) ^ 2) • (1 : Module.End ℝ V) + (-(4 * (1 + c))) • T + (8 : ℝ) • (T * T)) := by
        rw [zero_smul, add_zero, sub_eq_add_neg, neg_smul]
      rw [h0, end_quad_mul hcube]
      have ha : -(4 * (1 + c)) + (2 / (1 + c)) * (1 - c) ^ 2 +
          (2 / (1 + c) * 8 + 0 * -(4 * (1 + c))) * c = -(((1 - c) ^ 2) * (2 / (1 + c))) := by
        field_simp [h1pc]; ring
      have hb : 8 + (2 / (1 + c)) * -(4 * (1 + c)) + 0 * (1 - c) ^ 2 + 0 * 8 * c = 0 := by
        field_simp [h1pc]; ring
      rw [ha, hb, zero_smul, add_zero, neg_smul, ← sub_eq_add_neg, smul_sub, smul_smul]
    rw [hpoly, smul_smul]
    have hsc : ((1 - c)⁻¹ * (1 - c)⁻¹) * (1 - c) ^ 2 = 1 := by field_simp [hne]
    rw [hsc, one_smul]
  have hTW : T * W = W * T := by
    dsimp [W]
    rw [mul_smul_comm, smul_mul_assoc]
    congr 1
    simp only [mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one,
      mul_smul_comm, smul_mul_assoc, mul_assoc]
  have hW_eq_cayley : cayleyEnd S = W := by
    calc
      cayleyEnd S = (1 - S) * Ring.inverse (1 + S) := rfl
      _ = ((1 + S) * W) * Ring.inverse (1 + S) := by rw [hSW]
      _ = W * ((1 + S) * Ring.inverse (1 + S)) := by
            have hcommSW : (1 + S) * W = W * (1 + S) := by
              have hSW' : S * W = W * S := by
                calc
                  S * W = ((2 / (1 + c)) • T) * W := by rw [hST]
                  _ = (2 / (1 + c)) • (T * W) := smul_mul_assoc _ _ _
                  _ = (2 / (1 + c)) • (W * T) := by rw [hTW]
                  _ = W * ((2 / (1 + c)) • T) := (mul_smul_comm _ _ _).symm
                  _ = W * S := by rw [hST]
              rw [add_mul, mul_add, one_mul, mul_one, hSW']
            rw [hcommSW, mul_assoc]
      _ = W := by rw [Ring.mul_inverse_cancel (1 + S) hinvS, mul_one]
  refine ⟨hinvS, ?_⟩
  rw [cayleyRotor_simple_sandwich_eq_sq Q hB hc hU v, hW_eq_cayley]
  have hUT : IsUnit (1 + T) := isUnit_one_add_adHalfBivector_of_sq_scalar Q hB hc hne
  have hW_eq_sq : cayleyEnd T ^ 2 = W := by
    have hcomm : (1 - T) * Ring.inverse (1 + T) = Ring.inverse (1 + T) * (1 - T) :=
      end_cayley_comm_inv hUT
    have hW_rel : (1 + T) * (1 + T) * W = (1 - T) * (1 - T) := by
      have h12 : (1 + T) * (1 + T) = (1 : Module.End ℝ V) + (2 : ℝ) • T + T * T := by
        rw [two_smul ℝ]; noncomm_ring
      have hm2 : (1 - T) * (1 - T) = (1 : Module.End ℝ V) - (2 : ℝ) • T + T * T := by
        rw [two_smul ℝ]; noncomm_ring
      dsimp [W]
      rw [mul_smul_comm, h12]
      have h_one : (1 : Module.End ℝ V) + (2 : ℝ) • T + T * T =
          (1 : Module.End ℝ V) + (2 : ℝ) • T + (1 : ℝ) • (T * T) := by rw [one_smul]
      have hpoly :
          ((1 : Module.End ℝ V) + (2 : ℝ) • T + T * T) *
            (((1 - c) ^ 2) • (1 : Module.End ℝ V) - (4 * (1 + c)) • T + (8 : ℝ) • (T * T)) =
          ((1 - c) ^ 2) • ((1 : Module.End ℝ V) - (2 : ℝ) • T + T * T) := by
        have h0 :
            ((1 - c) ^ 2) • (1 : Module.End ℝ V) - (4 * (1 + c)) • T + (8 : ℝ) • (T * T) =
              ((1 - c) ^ 2) • (1 : Module.End ℝ V) + (-(4 * (1 + c))) • T + (8 : ℝ) • (T * T) := by
          rw [sub_eq_add_neg, neg_smul]
        rw [h_one, h0, end_quad_mul hcube]
        have ha : -(4 * (1 + c)) + 2 * (1 - c) ^ 2 + (2 * 8 + 1 * -(4 * (1 + c))) * c =
            -((1 - c) ^ 2 * 2) := by ring
        have hb : 8 + 2 * -(4 * (1 + c)) + 1 * (1 - c) ^ 2 + 1 * 8 * c = (1 - c) ^ 2 := by ring
        rw [ha, hb, smul_add, smul_sub, smul_smul, neg_smul, ← sub_eq_add_neg]
      rw [hpoly, hm2, smul_smul]
      have hsc : ((1 - c)⁻¹ * (1 - c)⁻¹) * (1 - c) ^ 2 = 1 := by field_simp [hne]
      rw [hsc, one_smul]
    have hinvW : Ring.inverse (1 + T) * W = W * Ring.inverse (1 + T) := by
      have h1pTW : (1 + T) * W = W * (1 + T) := by
        rw [add_mul, mul_add, one_mul, mul_one, hTW]
      calc
        Ring.inverse (1 + T) * W
            = Ring.inverse (1 + T) * W * ((1 + T) * Ring.inverse (1 + T)) := by
                rw [Ring.mul_inverse_cancel (1 + T) hUT, mul_one]
        _ = Ring.inverse (1 + T) * (W * (1 + T)) * Ring.inverse (1 + T) := by noncomm_ring
        _ = Ring.inverse (1 + T) * ((1 + T) * W) * Ring.inverse (1 + T) := by rw [h1pTW]
        _ = (Ring.inverse (1 + T) * (1 + T)) * W * Ring.inverse (1 + T) := by noncomm_ring
        _ = W * Ring.inverse (1 + T) := by
            rw [Ring.inverse_mul_cancel (1 + T) hUT, one_mul]
    have hsq : cayleyEnd T ^ 2 =
        ((1 - T) * (1 - T)) * (Ring.inverse (1 + T) * Ring.inverse (1 + T)) := by
      calc
        cayleyEnd T ^ 2 = ((1 - T) * Ring.inverse (1 + T)) * ((1 - T) * Ring.inverse (1 + T)) := by
          rw [sq]; rfl
        _ = (1 - T) * (Ring.inverse (1 + T) * (1 - T)) * Ring.inverse (1 + T) := by noncomm_ring
        _ = (1 - T) * ((1 - T) * Ring.inverse (1 + T)) * Ring.inverse (1 + T) := by rw [← hcomm]
        _ = ((1 - T) * (1 - T)) * (Ring.inverse (1 + T) * Ring.inverse (1 + T)) := by noncomm_ring
    have hinv2_mul : ((1 + T) * (1 + T)) * (Ring.inverse (1 + T) * Ring.inverse (1 + T)) = 1 := by
      calc
        ((1 + T) * (1 + T)) * (Ring.inverse (1 + T) * Ring.inverse (1 + T))
            = (1 + T) * ((1 + T) * Ring.inverse (1 + T)) * Ring.inverse (1 + T) := by noncomm_ring
        _ = (1 + T) * Ring.inverse (1 + T) := by
            conv_lhs => rw [Ring.mul_inverse_cancel (1 + T) hUT, mul_one]
        _ = 1 := Ring.mul_inverse_cancel (1 + T) hUT
    have hinv2W : W * (Ring.inverse (1 + T) * Ring.inverse (1 + T)) =
        (Ring.inverse (1 + T) * Ring.inverse (1 + T)) * W := by
      calc
        W * (Ring.inverse (1 + T) * Ring.inverse (1 + T))
            = (W * Ring.inverse (1 + T)) * Ring.inverse (1 + T) := by rw [← mul_assoc]
        _ = (Ring.inverse (1 + T) * W) * Ring.inverse (1 + T) := by rw [← hinvW]
        _ = Ring.inverse (1 + T) * (W * Ring.inverse (1 + T)) := by rw [mul_assoc]
        _ = (Ring.inverse (1 + T) * Ring.inverse (1 + T)) * W := by rw [← hinvW, mul_assoc]
    calc
      cayleyEnd T ^ 2
          = ((1 - T) * (1 - T)) * (Ring.inverse (1 + T) * Ring.inverse (1 + T)) := hsq
      _ = ((1 + T) * (1 + T) * W) * (Ring.inverse (1 + T) * Ring.inverse (1 + T)) := by
            rw [hW_rel]
      _ = ((1 + T) * (1 + T)) * (W * (Ring.inverse (1 + T) * Ring.inverse (1 + T))) := by
            rw [mul_assoc]
      _ = (((1 + T) * (1 + T)) * (Ring.inverse (1 + T) * Ring.inverse (1 + T))) * W := by
            rw [hinv2W, ← mul_assoc]
      _ = W := by rw [hinv2_mul, one_mul]
  rw [hW_eq_sq]

/-- Every simple-plane Cayley–Hestenes rotor `cayleyRotor Q (a • (ι Q u * ι Q w))`
with `u ⊥ w`, `Q u ≠ 0`, and `IsUnit (1 + B)` factors into four invertible vector reflections
and therefore belongs to Mathlib's `spinGroup Q`. -/
theorem cayleyRotor_simple_mem_spinGroup {u w : V}
    (huw : Q.IsOrtho u w) (hu : Q u ≠ 0) (a : ℝ)
    (hU : IsUnit (1 + a • (CliffordAlgebra.ι Q u * CliffordAlgebra.ι Q w))) :
    cayleyRotor Q (a • (CliffordAlgebra.ι Q u * CliffordAlgebra.ι Q w)) ∈ spinGroup Q := by
  let B := a • (CliffordAlgebra.ι Q u * CliffordAlgebra.ι Q w)
  let c : ℝ := -(a ^ 2 * Q u * Q w)
  have hsq : IsScalarSquareBivector Q B := simple_bivector_isScalarSquare Q huw a
  have hB : B ∈ bivectorSubmodule Q := hsq.1
  have hc : B * B = c • (1 : CliffordAlgebra Q) := by
    have hanti : CliffordAlgebra.ι Q w * CliffordAlgebra.ι Q u =
        -(CliffordAlgebra.ι Q u * CliffordAlgebra.ι Q w) :=
      CliffordAlgebra.ι_mul_ι_comm_of_isOrtho (Q := Q) huw.symm
    calc
      B * B = (a * a) • (CliffordAlgebra.ι Q u * (CliffordAlgebra.ι Q w * CliffordAlgebra.ι Q u) *
          CliffordAlgebra.ι Q w) := by
        dsimp [B]; rw [smul_mul_smul_comm]; congr 1; noncomm_ring
      _ = (a * a) • (-(CliffordAlgebra.ι Q u * CliffordAlgebra.ι Q u *
          (CliffordAlgebra.ι Q w * CliffordAlgebra.ι Q w))) := by
        rw [hanti]; congr 1; noncomm_ring
      _ = c • (1 : CliffordAlgebra Q) := by
        have hsc : -(a * a * (Q u * Q w)) = c := by dsimp [c]; ring
        rw [CliffordAlgebra.ι_sq_scalar, CliffordAlgebra.ι_sq_scalar,
          Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
          smul_mul_smul_comm, mul_one, smul_neg, smul_smul, ← neg_smul, hsc]
  have hne : 1 - c ≠ 0 := (isUnit_one_add_iff_ne_of_sq_scalar Q hB hc).mp hU
  let v₁ : V := (Q u)⁻¹ • u
  let v₂ : V := u - (a * Q u) • w
  have hv₁_Q : Q v₁ ≠ 0 := by
    dsimp [v₁]
    rw [QuadraticMap.map_smul, smul_eq_mul]
    have hinv : (Q u)⁻¹ ≠ 0 := inv_ne_zero hu
    calc
      ((Q u)⁻¹ * (Q u)⁻¹) * Q u = (Q u)⁻¹ := by field_simp [hu]
      _ ≠ 0 := hinv
  have hv₂_Q : Q v₂ ≠ 0 := by
    dsimp [v₂]
    have hortho : QuadraticMap.polar Q u w = 0 := by
      have ho := huw
      rw [QuadraticMap.isOrtho_def] at ho
      simp [QuadraticMap.polar, ho]
    have hpol : QuadraticMap.polar Q u ((a * Q u) • w) = 0 := by
      rw [QuadraticMap.polar_smul_right, hortho, smul_zero]
    have hsub : Q (u - (a * Q u) • w) = Q u + Q ((a * Q u) • w) := by
      rw [sub_eq_add_neg, QuadraticMap.map_add Q, QuadraticMap.map_neg Q,
        QuadraticMap.polar_neg_right, hpol, neg_zero, add_zero]
    rw [hsub, QuadraticMap.map_smul, smul_eq_mul]
    have hval : Q u + (a * Q u * (a * Q u)) * Q w = Q u * (1 - c) := by
      dsimp [c]; ring
    rw [hval]
    exact mul_ne_zero hu hne
  have hv₃_Q : Q ((1 - c)⁻¹ • v₁) ≠ 0 := by
    rw [QuadraticMap.map_smul, smul_eq_mul]
    exact mul_ne_zero (mul_ne_zero (inv_ne_zero hne) (inv_ne_zero hne)) hv₁_Q
  have h1mB : 1 - B = CliffordAlgebra.ι Q v₁ * CliffordAlgebra.ι Q v₂ := by
    dsimp [B, v₁, v₂]
    rw [map_smul, map_sub, map_smul, mul_sub, smul_mul_assoc, smul_mul_assoc,
      mul_smul_comm, CliffordAlgebra.ι_sq_scalar, Algebra.algebraMap_eq_smul_one,
      smul_smul, inv_mul_cancel₀ hu, one_smul, smul_smul, mul_comm (Q u)⁻¹ (a * Q u),
      mul_assoc, mul_inv_cancel₀ hu, mul_one]
  have hR_fac :
      cayleyRotor Q B =
        CliffordAlgebra.ι Q ((1 - c)⁻¹ • v₁) * CliffordAlgebra.ι Q v₂ *
          CliffordAlgebra.ι Q v₁ * CliffordAlgebra.ι Q v₂ := by
    rw [cayleyRotor, ringInverse_one_add_of_sq_scalar Q hc hne, mul_smul_comm, h1mB]
    conv_rhs => rw [map_smul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc]
    noncomm_ring
  let u₁ : (CliffordAlgebra Q)ˣ :=
    (CliffordAlgebra.isUnit_ι_of_isUnit Q (isUnit_iff_ne_zero.mpr hv₁_Q)).unit
  let u₂ : (CliffordAlgebra Q)ˣ :=
    (CliffordAlgebra.isUnit_ι_of_isUnit Q (isUnit_iff_ne_zero.mpr hv₂_Q)).unit
  let u₃ : (CliffordAlgebra Q)ˣ :=
    (CliffordAlgebra.isUnit_ι_of_isUnit Q (isUnit_iff_ne_zero.mpr hv₃_Q)).unit
  have hu₁ : (u₁ : CliffordAlgebra Q) = CliffordAlgebra.ι Q v₁ :=
    (CliffordAlgebra.isUnit_ι_of_isUnit Q (isUnit_iff_ne_zero.mpr hv₁_Q)).unit_spec
  have hu₂ : (u₂ : CliffordAlgebra Q) = CliffordAlgebra.ι Q v₂ :=
    (CliffordAlgebra.isUnit_ι_of_isUnit Q (isUnit_iff_ne_zero.mpr hv₂_Q)).unit_spec
  have hu₃ : (u₃ : CliffordAlgebra Q) = CliffordAlgebra.ι Q ((1 - c)⁻¹ • v₁) :=
    (CliffordAlgebra.isUnit_ι_of_isUnit Q (isUnit_iff_ne_zero.mpr hv₃_Q)).unit_spec
  let uR : (CliffordAlgebra Q)ˣ := u₃ * u₂ * u₁ * u₂
  have huR_val : (uR : CliffordAlgebra Q) = cayleyRotor Q B := by
    simp only [uR, Units.val_mul, hu₃, hu₂, hu₁, hR_fac]
  have huR_lip : uR ∈ lipschitzGroup Q := by
    refine Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ ?_ ?_) ?_) ?_
    · exact Subgroup.subset_closure ⟨(1 - c)⁻¹ • v₁, hu₃⟩
    · exact Subgroup.subset_closure ⟨v₂, hu₂⟩
    · exact Subgroup.subset_closure ⟨v₁, hu₁⟩
    · exact Subgroup.subset_closure ⟨v₂, hu₂⟩
  have hmem_lip : cayleyRotor Q B ∈
      (lipschitzGroup Q).toSubmonoid.map (Units.coeHom (CliffordAlgebra Q)) := by
    rw [← huR_val]
    exact lipschitzGroup.coe_mem_iff_mem.mpr huR_lip
  have hmem_unitary : cayleyRotor Q B ∈ unitary (CliffordAlgebra Q) :=
    cayleyRotor_mem_unitary Q hB hU
  have hmem_even : cayleyRotor Q B ∈ (CliffordAlgebra.even Q).toSubring.toSubmonoid :=
    cayleyRotor_mem_even Q hB hU
  exact ⟨⟨hmem_lip, hmem_unitary⟩, hmem_even⟩

/-- Ordered finite products of simple-plane Cayley rotors remain in `spinGroup Q`
and compose their orthogonal vector actions. -/
theorem cayleyRotor_list_prod_mem_spinGroup
    (rs : List (CliffordAlgebra Q))
    (hrs : ∀ R ∈ rs, R ∈ spinGroup Q) :
    rs.prod ∈ spinGroup Q :=
  Submonoid.list_prod_mem (spinGroup Q) hrs

theorem cayleyRotor_list_prod_sandwich
    (pairs : List (CliffordAlgebra Q × (Q.IsometryEquiv Q)))
    (hp : ∀ p ∈ pairs, ∀ v : V,
      p.1 * CliffordAlgebra.ι Q v * CliffordAlgebra.reverse p.1 =
        CliffordAlgebra.ι Q (p.2 v))
    (v : V) :
    (pairs.map Prod.fst).prod * CliffordAlgebra.ι Q v *
        CliffordAlgebra.reverse (pairs.map Prod.fst).prod =
      CliffordAlgebra.ι Q
        (((pairs.map (fun p => p.2.toLinearMap)).foldr (fun f acc => f ∘ₗ acc) LinearMap.id) v) := by
  induction pairs with
  | nil => simp
  | cons p ps ih =>
    have hp_head : ∀ w : V,
        p.1 * CliffordAlgebra.ι Q w * CliffordAlgebra.reverse p.1 = CliffordAlgebra.ι Q (p.2 w) :=
      hp p (by simp)
    have hp_tail : ∀ q ∈ ps, ∀ w : V,
        q.1 * CliffordAlgebra.ι Q w * CliffordAlgebra.reverse q.1 = CliffordAlgebra.ι Q (q.2 w) :=
      fun q hq => hp q (by simp [hq])
    simp only [List.map_cons, List.prod_cons, List.foldr_cons, CliffordAlgebra.reverse.map_mul,
      LinearMap.comp_apply]
    calc
      (p.1 * (ps.map Prod.fst).prod) * CliffordAlgebra.ι Q v *
          (CliffordAlgebra.reverse (ps.map Prod.fst).prod * CliffordAlgebra.reverse p.1)
          = p.1 * ((ps.map Prod.fst).prod * CliffordAlgebra.ι Q v *
              CliffordAlgebra.reverse (ps.map Prod.fst).prod) * CliffordAlgebra.reverse p.1 := by
            noncomm_ring
      _ = p.1 * CliffordAlgebra.ι Q
            (((ps.map (fun p => p.2.toLinearMap)).foldr (fun f acc => f ∘ₗ acc) LinearMap.id) v) *
            CliffordAlgebra.reverse p.1 := by
            rw [ih hp_tail]
      _ = CliffordAlgebra.ι Q
            (p.2 (((ps.map (fun p => p.2.toLinearMap)).foldr (fun f acc => f ∘ₗ acc) LinearMap.id) v)) :=
            hp_head _

end GenericCliffordCayley

/-! ## `Cl(5, 5)` and `SO₀(5, 5)` Matrix & Spinor Cayley Correspondence -/

section Cl55Cayley

/-- Rational matrix Cayley transform `(1 - X) * (1 + X)⁻¹` on `M₁₀(ℝ)`. -/
def cayleyMat55 (X : Matrix (Fin 10) (Fin 10) ℝ) : Matrix (Fin 10) (Fin 10) ℝ :=
  (1 - X) * (1 + X)⁻¹

theorem det_one_sub_eq_det_one_add_of_so55 {X : Matrix (Fin 10) (Fin 10) ℝ}
    (hX : X ∈ so55KreinLieSubalgebra) :
    (1 - X).det = (1 + X).det := by
  have hskew : Xᵀ * J55 + J55 * X = 0 := hX
  have hrel : (1 + X)ᵀ * J55 = J55 * (1 - X) := by
    rw [Matrix.transpose_add, Matrix.transpose_one, add_mul, one_mul, Matrix.mul_sub,
      Matrix.mul_one]
    have h1 : Xᵀ * J55 = -(J55 * X) := eq_neg_of_add_eq_zero_left hskew
    rw [h1, sub_eq_add_neg]
  have hdet := congrArg Matrix.det hrel
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hdet
  have hJdet : J55.det ≠ 0 := by
    intro hz
    have h1 : (J55 * J55).det = 0 := by rw [Matrix.det_mul, hz, zero_mul]
    rw [J55_mul_self, Matrix.det_one] at h1
    norm_num at h1
  exact (mul_left_cancel₀ hJdet (by linarith [hdet])).symm

theorem cayleyMat55_det_one {X : Matrix (Fin 10) (Fin 10) ℝ}
    (hX : X ∈ so55KreinLieSubalgebra) (hDet : (1 + X).det ≠ 0) :
    (cayleyMat55 X).det = 1 := by
  unfold cayleyMat55
  rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv,
    det_one_sub_eq_det_one_add_of_so55 hX, mul_inv_cancel₀ hDet]

theorem cayleyMat55_det_ne_zero {X : Matrix (Fin 10) (Fin 10) ℝ}
    (hX : X ∈ so55KreinLieSubalgebra) (hDet : (1 + X).det ≠ 0) :
    (cayleyMat55 X).det ≠ 0 := by
  rw [cayleyMat55_det_one hX hDet]
  exact one_ne_zero

/-- Lift `cayleyMat55 X` into `GL₁₀(ℝ)` whenever `X ∈ so55KreinLieSubalgebra` and `(1 + X).det ≠ 0`. -/
def cayleyMat55GL {X : Matrix (Fin 10) (Fin 10) ℝ}
    (hX : X ∈ so55KreinLieSubalgebra) (hDet : (1 + X).det ≠ 0) : GL10 :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (cayleyMat55 X) (cayleyMat55_det_ne_zero hX hDet)

theorem cayleyMat55GL_val {X : Matrix (Fin 10) (Fin 10) ℝ}
    (hX : X ∈ so55KreinLieSubalgebra) (hDet : (1 + X).det ≠ 0) :
    ((cayleyMat55GL hX hDet : GL10) : O55Matrix) = cayleyMat55 X := rfl

/-- Unconditional `O(5, 5)` membership of `cayleyMat55 X` for every `X ∈ so55KreinLieSubalgebra`
with `(1 + X).det ≠ 0`. -/
theorem cayleyMat55_mem_O55 {X : Matrix (Fin 10) (Fin 10) ℝ}
    (hX : X ∈ so55KreinLieSubalgebra) (hDet : (1 + X).det ≠ 0) :
    cayleyMat55GL hX hDet ∈ OrthogonalGroup55 := by
  change ((cayleyMat55GL hX hDet : GL10) : O55Matrix)ᵀ * O55Form *
    ((cayleyMat55GL hX hDet : GL10) : O55Matrix) = O55Form
  rw [cayleyMat55GL_val]
  have hunit : IsUnit (1 + X).det := isUnit_iff_ne_zero.mpr hDet
  have hR : (1 + X) * (1 + X)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hunit
  have h_skew : O55Form * X + star X * O55Form = 0 := by
    have hX' : Xᵀ * J55 + J55 * X = 0 := hX
    change J55 * X + Xᵀ * J55 = 0
    rw [add_comm]
    exact hX'
  have h_res := krein_cayley_preserves_metric h_skew hR
  rw [cayley, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h_res
  exact h_res

private lemma orthogonal55Det_val (g : OrthogonalGroup55) :
    ((orthogonal55Det g : ℝˣ) : ℝ) = ((g : GL10) : O55Matrix).det := by
  simp [orthogonal55Det, Matrix.GeneralLinearGroup.det]

/-- Unconditional `SO(5, 5)` membership (`det = 1`) of `cayleyMat55 X`. -/
theorem cayleyMat55_mem_SO55 {X : Matrix (Fin 10) (Fin 10) ℝ}
    (hX : X ∈ so55KreinLieSubalgebra) (hDet : (1 + X).det ≠ 0) :
    ⟨cayleyMat55GL hX hDet, cayleyMat55_mem_O55 hX hDet⟩ ∈ specialOrthogonal55 := by
  rw [specialOrthogonal55, MonoidHom.mem_ker]
  apply Units.ext
  rw [orthogonal55Det_val, cayleyMat55GL_val, Units.val_one]
  exact cayleyMat55_det_one hX hDet

private lemma block11_eq (g : OrthogonalGroup55) :
    block11 g = (mat55EquivO55Matrix.symm ((g : GL10) : O55Matrix)).toBlocks₁₁ := rfl

private lemma block22_eq (g : OrthogonalGroup55) :
    block22 g = (mat55EquivO55Matrix.symm ((g : GL10) : O55Matrix)).toBlocks₂₂ := rfl

private def extract11 (A : Matrix (Fin 10) (Fin 10) ℝ) : ℝ :=
  (mat55EquivO55Matrix.symm A).toBlocks₁₁.det

private lemma extract11_def (A : Matrix (Fin 10) (Fin 10) ℝ) :
    extract11 A = (mat55EquivO55Matrix.symm A).toBlocks₁₁.det := rfl

private def extract22 (A : Matrix (Fin 10) (Fin 10) ℝ) : ℝ :=
  (mat55EquivO55Matrix.symm A).toBlocks₂₂.det

private lemma extract22_def (A : Matrix (Fin 10) (Fin 10) ℝ) :
    extract22 A = (mat55EquivO55Matrix.symm A).toBlocks₂₂.det := rfl

private def cayleyPathMat (X : Matrix (Fin 10) (Fin 10) ℝ) (t : ℝ) :
    Matrix (Fin 10) (Fin 10) ℝ :=
  ((1 + t • X).det)⁻¹ • ((1 - t • X) * (1 + t • X).adjugate)

private lemma extract11_cayleyMat55_ne_zero {Y : Matrix (Fin 10) (Fin 10) ℝ}
    (hY : Y ∈ so55KreinLieSubalgebra) (hDet : (1 + Y).det ≠ 0) :
    extract11 (cayleyMat55 Y) ≠ 0 := by
  have hne := block11_det_ne_zero ⟨cayleyMat55GL hY hDet, cayleyMat55_mem_O55 hY hDet⟩
  rw [block11_eq, cayleyMat55GL_val] at hne
  exact hne

private lemma extract22_cayleyMat55_ne_zero {Y : Matrix (Fin 10) (Fin 10) ℝ}
    (hY : Y ∈ so55KreinLieSubalgebra) (hDet : (1 + Y).det ≠ 0) :
    extract22 (cayleyMat55 Y) ≠ 0 := by
  have hne := block22_det_ne_zero ⟨cayleyMat55GL hY hDet, cayleyMat55_mem_O55 hY hDet⟩
  rw [block22_eq, cayleyMat55GL_val] at hne
  exact hne

private lemma matrix_cayley_formula {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℝ) :
    (A.det)⁻¹ • (B * A.adjugate) = B * A⁻¹ := by
  have hinv : A⁻¹ = (A.det)⁻¹ • A.adjugate := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv]
  rw [hinv, Matrix.mul_smul]

private lemma cayleyPathMat_eq {X : Matrix (Fin 10) (Fin 10) ℝ} {t : ℝ} :
    cayleyPathMat X t = cayleyMat55 (t • X) :=
  matrix_cayley_formula (1 + t • X) (1 - t • X)

private lemma matrix_cayleyPath_continuousOn {n : Type*} [Fintype n] [DecidableEq n]
    (X : Matrix n n ℝ) (hPath : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 + t • X).det ≠ 0) :
    ContinuousOn (fun t : ℝ => ((1 + t • X).det)⁻¹ • ((1 - t • X) * (1 + t • X).adjugate))
      (Set.Icc (0 : ℝ) 1) := by
  have h_aff : Continuous (fun t : ℝ => 1 + t • X) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have h_sub : Continuous (fun t : ℝ => 1 - t • X) :=
    continuous_const.sub (continuous_id.smul continuous_const)
  have h_det : Continuous (fun t : ℝ => (1 + t • X).det) :=
    Continuous.matrix_det h_aff
  have h_adj : Continuous (fun t : ℝ => (1 + t • X).adjugate) :=
    Continuous.matrix_adjugate h_aff
  have h_inv_det : Continuous (fun t : Set.Icc (0 : ℝ) 1 => ((1 + (t : ℝ) • X).det)⁻¹) :=
    (h_det.comp continuous_subtype_val).inv₀ (fun t => hPath t.1 t.2)
  have h_mul : Continuous (fun t : Set.Icc (0 : ℝ) 1 =>
      (1 - (t : ℝ) • X) * (1 + (t : ℝ) • X).adjugate) :=
    (h_sub.mul h_adj).comp continuous_subtype_val
  have hM_sub : Continuous (Set.domRestrict (Set.Icc (0 : ℝ) 1)
      (fun t : ℝ => ((1 + t • X).det)⁻¹ • ((1 - t • X) * (1 + t • X).adjugate))) := by
    apply continuous_matrix
    intro i j
    have h2 : Continuous (fun t : Set.Icc (0 : ℝ) 1 =>
        ((1 - (t : ℝ) • X) * (1 + (t : ℝ) • X).adjugate) i j) :=
      (continuous_apply_apply i j).comp h_mul
    simpa [Set.domRestrict, Matrix.smul_apply, smul_eq_mul, Pi.mul_def] using
      h_inv_det.mul h2
  exact continuousOn_iff_continuous_domRestrict.mpr hM_sub

private lemma cayleyPathMat_continuousOn (X : Matrix (Fin 10) (Fin 10) ℝ)
    (hPath : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 + t • X).det ≠ 0) :
    ContinuousOn (cayleyPathMat X) (Set.Icc (0 : ℝ) 1) :=
  matrix_cayleyPath_continuousOn X hPath

private lemma extract11_continuous : Continuous extract11 := by
  refine Continuous.matrix_det ?_
  apply continuous_matrix
  intro i j
  simp only [Matrix.toBlocks₁₁, Matrix.of_apply, mat55EquivO55Matrix_symm_apply]
  exact continuous_apply_apply _ _

private lemma extract22_continuous : Continuous extract22 := by
  refine Continuous.matrix_det ?_
  apply continuous_matrix
  intro i j
  simp only [Matrix.toBlocks₂₂, Matrix.of_apply, mat55EquivO55Matrix_symm_apply]
  exact continuous_apply_apply _ _

private lemma extract11_one : extract11 1 = 1 := by
  change (mat55EquivO55Matrix.symm (1 : Matrix (Fin 10) (Fin 10) ℝ)).toBlocks₁₁.det = 1
  rw [map_one]
  have hblk : (1 : Matrix (Fin 5 ⊕ Fin 5) (Fin 5 ⊕ Fin 5) ℝ).toBlocks₁₁ = 1 := by
    ext i j; simp [Matrix.toBlocks₁₁, Matrix.one_apply]
  rw [hblk, Matrix.det_one]

private lemma extract22_one : extract22 1 = 1 := by
  change (mat55EquivO55Matrix.symm (1 : Matrix (Fin 10) (Fin 10) ℝ)).toBlocks₂₂.det = 1
  rw [map_one]
  have hblk : (1 : Matrix (Fin 5 ⊕ Fin 5) (Fin 5 ⊕ Fin 5) ℝ).toBlocks₂₂ = 1 := by
    ext i j; simp [Matrix.toBlocks₂₂, Matrix.one_apply]
  rw [hblk, Matrix.det_one]

private def pathDet11 (X : Matrix (Fin 10) (Fin 10) ℝ) (t : ℝ) : ℝ :=
  extract11 (cayleyPathMat X t)

private lemma pathDet11_def (X : Matrix (Fin 10) (Fin 10) ℝ) (t : ℝ) :
    pathDet11 X t = extract11 (cayleyPathMat X t) := rfl

private def pathDet22 (X : Matrix (Fin 10) (Fin 10) ℝ) (t : ℝ) : ℝ :=
  extract22 (cayleyPathMat X t)

private lemma pathDet22_def (X : Matrix (Fin 10) (Fin 10) ℝ) (t : ℝ) :
    pathDet22 X t = extract22 (cayleyPathMat X t) := rfl

attribute [irreducible] extract11 extract22 cayleyPathMat pathDet11 pathDet22

private lemma smul_so55Krein {X : Matrix (Fin 10) (Fin 10) ℝ}
    (hX : X ∈ so55KreinLieSubalgebra) (t : ℝ) : t • X ∈ so55KreinLieSubalgebra := by
  change (t • X)ᵀ * J55 + J55 * (t • X) = 0
  rw [Matrix.transpose_smul, smul_mul_assoc, mul_smul_comm, ← smul_add]
  have hX0 : Xᵀ * J55 + J55 * X = 0 := hX
  rw [hX0, smul_zero]

private lemma extract11_cayleyMat55_pos (X : Matrix (Fin 10) (Fin 10) ℝ)
    (hX : X ∈ so55KreinLieSubalgebra)
    (hPath : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 + t • X).det ≠ 0) :
    0 < extract11 (cayleyMat55 X) := by
  have hd1_cont : ContinuousOn (pathDet11 X) (Set.Icc (0 : ℝ) 1) := by
    have hfn : pathDet11 X = fun t => extract11 (cayleyPathMat X t) := funext (pathDet11_def X)
    rw [hfn]
    exact extract11_continuous.comp_continuousOn (cayleyPathMat_continuousOn X hPath)
  have hd1_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, pathDet11 X t ≠ 0 := by
    intro t ht
    rw [pathDet11_def, cayleyPathMat_eq]
    exact extract11_cayleyMat55_ne_zero (smul_so55Krein hX t) (hPath t ht)
  have hc0 : cayleyMat55 ((0 : ℝ) • X) = 1 := by simp [cayleyMat55]
  have hd1_0 : pathDet11 X 0 = 1 := by
    rw [pathDet11_def, cayleyPathMat_eq, hc0, extract11_one]
  have hd1_1 : 0 < pathDet11 X 1 := by
    by_contra hle
    push Not at hle
    have hd1_0_ge : (0 : ℝ) ≤ pathDet11 X 0 := by rw [hd1_0]; norm_num
    have hmem : (0 : ℝ) ∈ Set.Icc (pathDet11 X 1) (pathDet11 X 0) := ⟨hle, hd1_0_ge⟩
    obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hd1_cont hmem
    exact hd1_ne t ht hft
  have hd1_end : pathDet11 X 1 = extract11 (cayleyMat55 X) := by
    rw [pathDet11_def, cayleyPathMat_eq, one_smul]
  rwa [hd1_end] at hd1_1

private lemma extract22_cayleyMat55_pos (X : Matrix (Fin 10) (Fin 10) ℝ)
    (hX : X ∈ so55KreinLieSubalgebra)
    (hPath : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 + t • X).det ≠ 0) :
    0 < extract22 (cayleyMat55 X) := by
  have hd2_cont : ContinuousOn (pathDet22 X) (Set.Icc (0 : ℝ) 1) := by
    have hfn : pathDet22 X = fun t => extract22 (cayleyPathMat X t) := funext (pathDet22_def X)
    rw [hfn]
    exact extract22_continuous.comp_continuousOn (cayleyPathMat_continuousOn X hPath)
  have hd2_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, pathDet22 X t ≠ 0 := by
    intro t ht
    rw [pathDet22_def, cayleyPathMat_eq]
    exact extract22_cayleyMat55_ne_zero (smul_so55Krein hX t) (hPath t ht)
  have hc0 : cayleyMat55 ((0 : ℝ) • X) = 1 := by simp [cayleyMat55]
  have hd2_0 : pathDet22 X 0 = 1 := by
    rw [pathDet22_def, cayleyPathMat_eq, hc0, extract22_one]
  have hd2_1 : 0 < pathDet22 X 1 := by
    by_contra hle
    push Not at hle
    have hd2_0_ge : (0 : ℝ) ≤ pathDet22 X 0 := by rw [hd2_0]; norm_num
    have hmem : (0 : ℝ) ∈ Set.Icc (pathDet22 X 1) (pathDet22 X 0) := ⟨hle, hd2_0_ge⟩
    obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hd2_cont hmem
    exact hd2_ne t ht hft
  have hd2_end : pathDet22 X 1 = extract22 (cayleyMat55 X) := by
    rw [pathDet22_def, cayleyPathMat_eq, one_smul]
  rwa [hd2_end] at hd2_1

private lemma cayleyPath_pos (X : Matrix (Fin 10) (Fin 10) ℝ)
    (hX : X ∈ so55KreinLieSubalgebra)
    (hPath : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 + t • X).det ≠ 0) :
    0 < extract11 (cayleyMat55 X) ∧ 0 < extract22 (cayleyMat55 X) :=
  ⟨extract11_cayleyMat55_pos X hX hPath, extract22_cayleyMat55_pos X hX hPath⟩

/-- Connected-component `SO₀(5, 5)` membership when the straight path `t ↦ 1 + t • X`
stays away from the Cayley horizon `{det(1 + Y) = 0}` for `t ∈ [0, 1]`. -/
theorem cayleyMat55_mem_SO0_55 {X : Matrix (Fin 10) (Fin 10) ℝ}
    (hX : X ∈ so55KreinLieSubalgebra)
    (hPath : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 + t • X).det ≠ 0) :
    ⟨cayleyMat55GL hX (by simpa [one_smul] using hPath 1 ⟨by norm_num, by norm_num⟩),
      cayleyMat55_mem_O55 hX (by simpa [one_smul] using hPath 1 ⟨by norm_num, by norm_num⟩)⟩ ∈ SO0_55 := by
  rw [mem_SO0_55_iff, block11_eq, block22_eq, cayleyMat55GL_val, ← extract11_def, ← extract22_def]
  exact cayleyPath_pos X hX hPath

private def splitBasisVec : SplitIndex → V55
  | .inl i => e_pos i
  | .inr i => f_neg i

private def splitBasisSign : SplitIndex → ℝ
  | .inl _ => 1
  | .inr _ => -1

private lemma splitBasisSign_mul_self (i : SplitIndex) : splitBasisSign i * splitBasisSign i = 1 := by
  cases i <;> simp [splitBasisSign]

private lemma q55_polar_splitBasisVec (i j : SplitIndex) :
    QuadraticMap.polar Q55 (splitBasisVec i) (splitBasisVec j) =
      if i = j then 2 * splitBasisSign i else 0 := by
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      by_cases hij : i = j
      · subst hij
        simp only [splitBasisVec, splitBasisSign, ↓reduceIte, mul_one]
        have hQe : Q55 (e_pos i) = 1 := by simp [Q55_apply, e_pos]
        rw [QuadraticMap.polar, ← two_smul ℝ (e_pos i), QuadraticMap.map_smul, hQe]
        norm_num
      · have hne : (Sum.inl i : SplitIndex) ≠ Sum.inl j := fun h => hij (Sum.inl.inj h)
        simp only [splitBasisVec, hne, ↓reduceIte, QuadraticMap.polar, Q55_apply,
          e_pos, Pi.add_apply, Prod.fst_add, Prod.snd_add, Pi.zero_apply,
          add_zero, sq, mul_zero, Finset.sum_const_zero, sub_zero]
        have hsum : ∑ x : Fin 5,
            ((if x = i then (1 : ℝ) else 0) + if x = j then 1 else 0) *
              ((if x = i then 1 else 0) + if x = j then 1 else 0) = 2 := by
          have h1 : ∀ x : Fin 5,
              ((if x = i then (1 : ℝ) else 0) + if x = j then 1 else 0) *
                ((if x = i then 1 else 0) + if x = j then 1 else 0) =
              (if x = i then 1 else 0) + (if x = j then 1 else 0) := by
            intro x
            by_cases hxi : x = i
            · subst hxi; simp [hij]
            · by_cases hxj : x = j
              · subst hxj; simp [Ne.symm hij]
              · simp [hxi, hxj]
          simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
          simp; norm_num
        have hi1 : ∑ x : Fin 5, (if x = i then (1 : ℝ) else 0) * (if x = i then 1 else 0) = 1 := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro k _ hk; simp [hk]
          · intro h; exact False.elim (h (Finset.mem_univ i))
        have hj1 : ∑ x : Fin 5, (if x = j then (1 : ℝ) else 0) * (if x = j then 1 else 0) = 1 := by
          rw [Finset.sum_eq_single j]
          · simp
          · intro k _ hk; simp [hk]
          · intro h; exact False.elim (h (Finset.mem_univ j))
        rw [hsum, hi1, hj1]
        norm_num
    | inr j =>
      have hne : (Sum.inl i : SplitIndex) ≠ Sum.inr j := by simp
      simp only [splitBasisVec, hne, ↓reduceIte, QuadraticMap.polar,
        QuadraticMap.isOrtho_def.mp (e_pos_ortho_f_neg i j), add_sub_cancel_left, sub_self]
  | inr i =>
    cases j with
    | inl j =>
      have hne : (Sum.inr i : SplitIndex) ≠ Sum.inl j := by simp
      simp only [splitBasisVec, hne, ↓reduceIte, QuadraticMap.polar, add_comm (f_neg i),
        QuadraticMap.isOrtho_def.mp (e_pos_ortho_f_neg j i), add_sub_cancel_right, sub_self]
    | inr j =>
      by_cases hij : i = j
      · subst hij
        simp only [splitBasisVec, splitBasisSign, ↓reduceIte]
        have hQf : Q55 (f_neg i) = -1 := by simp [Q55_apply, f_neg]
        rw [QuadraticMap.polar, ← two_smul ℝ (f_neg i), QuadraticMap.map_smul, hQf]
        norm_num
      · have hne : (Sum.inr i : SplitIndex) ≠ Sum.inr j := fun h => hij (Sum.inr.inj h)
        simp only [splitBasisVec, hne, ↓reduceIte, QuadraticMap.polar, Q55_apply,
          f_neg, Pi.add_apply, Prod.fst_add, Prod.snd_add, Pi.zero_apply,
          add_zero, sq, mul_zero, Finset.sum_const_zero, zero_sub]
        have hsum : ∑ x : Fin 5,
            ((if x = i then (1 : ℝ) else 0) + if x = j then 1 else 0) *
              ((if x = i then 1 else 0) + if x = j then 1 else 0) = 2 := by
          have h1 : ∀ x : Fin 5,
              ((if x = i then (1 : ℝ) else 0) + if x = j then 1 else 0) *
                ((if x = i then 1 else 0) + if x = j then 1 else 0) =
              (if x = i then 1 else 0) + (if x = j then 1 else 0) := by
            intro x
            by_cases hxi : x = i
            · subst hxi; simp [hij]
            · by_cases hxj : x = j
              · subst hxj; simp [Ne.symm hij]
              · simp [hxi, hxj]
          simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
          simp; norm_num
        have hi1 : ∑ x : Fin 5, (if x = i then (1 : ℝ) else 0) * (if x = i then 1 else 0) = 1 := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro k _ hk; simp [hk]
          · intro h; exact False.elim (h (Finset.mem_univ i))
        have hj1 : ∑ x : Fin 5, (if x = j then (1 : ℝ) else 0) * (if x = j then 1 else 0) = 1 := by
          rw [Finset.sum_eq_single j]
          · simp
          · intro k _ hk; simp [hk]
          · intro h; exact False.elim (h (Finset.mem_univ j))
        rw [hsum, hi1, hj1]
        norm_num

/-- Bivector lift of `X : Matrix (Fin 10) (Fin 10) ℝ` into `Cl55` calibrated so
`adHalfBivector Q55 (bivector55 X) = X` for `X ∈ so55KreinLieSubalgebra`. -/
def bivector55 (X : Matrix (Fin 10) (Fin 10) ℝ) : Cl55 :=
  let M : Mat55 := mat10ToMat55LieEquiv X
  ∑ i : SplitIndex, ∑ j : SplitIndex,
    ((1 / 4 : ℝ) * splitBasisSign j * M i j) •
      (ι55 (splitBasisVec i) * ι55 (splitBasisVec j) -
        ι55 (splitBasisVec j) * ι55 (splitBasisVec i))

theorem bivector55_mem_bivectorSubmodule (X : Matrix (Fin 10) (Fin 10) ℝ) :
    bivector55 X ∈ bivectorSubmodule Q55 := by
  dsimp [bivector55]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (commutator_ι_mem_bivectorSubmodule Q55 _ _)

private lemma v55EquivSplitVec_splitBasisVec (k : SplitIndex) :
    v55EquivSplitVec (splitBasisVec k) = Pi.single k 1 := by
  ext s
  cases k <;> cases s <;> simp [splitBasisVec, e_pos, f_neg, Pi.single_apply, eq_comm]

private lemma v55_eq_sum_splitBasisVec (v : V55) :
    v = ∑ k : SplitIndex, v55EquivSplitVec v k • splitBasisVec k := by
  apply v55EquivSplitVec.injective
  simp only [map_sum, map_smul, v55EquivSplitVec_splitBasisVec]
  ext s
  cases s with
  | inl i => simp [Pi.single_apply]
  | inr i => simp [Pi.single_apply]

private lemma quarter_mul_two_mul_two (a b c : ℝ) :
    (1 / 4 : ℝ) * a * b * 2 * (2 * c) = a * b * c := by ring

theorem adHalfBivector_bivector55 {X : Matrix (Fin 10) (Fin 10) ℝ}
    (hX : X ∈ so55KreinLieSubalgebra) (v : V55) :
    adHalfBivector Q55 (bivector55 X) (bivector55_mem_bivectorSubmodule X) v =
      v55EquivFin10.symm (X *ᵥ v55EquivFin10 v) := by
  let M : Mat55 := mat10ToMat55LieEquiv X
  have hM : IsO55Lie M := mem_so55SplitLie_of_mem_krein hX
  have hM_skew : ∀ i j : SplitIndex, splitBasisSign i * M i j + splitBasisSign j * M j i = 0 := by
    intro i j
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        have h := congrFun (congrFun hM (Sum.inl j)) (Sum.inl i)
        simpa [IsO55Lie, splitMetric, Matrix.mul_apply, Fintype.sum_sum_type,
          splitBasisSign, Matrix.one_apply] using h
      | inr j =>
        have h := congrFun (congrFun hM (Sum.inr j)) (Sum.inl i)
        simpa [IsO55Lie, splitMetric, Matrix.mul_apply, Fintype.sum_sum_type,
          splitBasisSign, Matrix.one_apply] using h
    | inr i =>
      cases j with
      | inl j =>
        have h := congrFun (congrFun hM (Sum.inl j)) (Sum.inr i)
        simpa [IsO55Lie, splitMetric, Matrix.mul_apply, Fintype.sum_sum_type,
          splitBasisSign, Matrix.one_apply] using h
      | inr j =>
        have h := congrFun (congrFun hM (Sum.inr j)) (Sum.inr i)
        simpa [IsO55Lie, splitMetric, Matrix.mul_apply, Fintype.sum_sum_type,
          splitBasisSign, Matrix.one_apply] using h
  have hbasis : ∀ k : SplitIndex,
      adHalfBivector Q55 (bivector55 X) (bivector55_mem_bivectorSubmodule X) (splitBasisVec k) =
        ∑ i : SplitIndex, M i k • splitBasisVec i := by
    intro k
    apply ι55_injective
    rw [ι_adHalfBivector]
    have hcomm : bivector55 X * ι55 (splitBasisVec k) - ι55 (splitBasisVec k) * bivector55 X =
        ∑ i : SplitIndex, ∑ j : SplitIndex,
          ((1 / 4 : ℝ) * splitBasisSign j * M i j) •
            ι55 ((2 : ℝ) •
              (QuadraticMap.polar Q55 (splitBasisVec j) (splitBasisVec k) • splitBasisVec i -
               QuadraticMap.polar Q55 (splitBasisVec i) (splitBasisVec k) • splitBasisVec j)) := by
      dsimp [bivector55]
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, ι_commutator_elem]
    rw [hcomm, map_sum]
    simp only [map_smul, map_sub, smul_smul]
    -- Simplify term-by-term with `q55_polar_splitBasisVec`
    have hterm :
        (1 / 2 : ℝ) • ∑ i : SplitIndex, ∑ j : SplitIndex,
          (((1 / 4 : ℝ) * splitBasisSign j * M i j * 2) •
            (QuadraticMap.polar Q55 (splitBasisVec j) (splitBasisVec k) • ι55 (splitBasisVec i) -
             QuadraticMap.polar Q55 (splitBasisVec i) (splitBasisVec k) • ι55 (splitBasisVec j))) =
          ∑ i : SplitIndex, M i k • ι55 (splitBasisVec i) := by
      have hsplit : ∀ i j : SplitIndex,
          ((1 / 4 : ℝ) * splitBasisSign j * M i j * 2) •
            (QuadraticMap.polar Q55 (splitBasisVec j) (splitBasisVec k) • ι55 (splitBasisVec i) -
             QuadraticMap.polar Q55 (splitBasisVec i) (splitBasisVec k) • ι55 (splitBasisVec j)) =
          ((if j = k then (M i k) else 0) • ι55 (splitBasisVec i)) -
            ((if i = k then (splitBasisSign j * M k j * splitBasisSign k) else 0) •
              ι55 (splitBasisVec j)) := by
        intro i j
        rw [q55_polar_splitBasisVec j k, q55_polar_splitBasisVec i k, smul_sub]
        congr 1
        · by_cases hjk : j = k
          · rw [hjk]
            have hs := splitBasisSign_mul_self k
            have hsc : (1 / 4 : ℝ) * splitBasisSign k * M i k * 2 * (2 * splitBasisSign k) = M i k := by
              calc (1 / 4 : ℝ) * splitBasisSign k * M i k * 2 * (2 * splitBasisSign k)
                  = (splitBasisSign k * splitBasisSign k) * M i k := by ring
                _ = M i k := by rw [hs, one_mul]
            simp only [↓reduceIte, smul_smul, hsc]
          · simp [hjk]
        · by_cases hik : i = k
          · rw [hik]
            have hsc : (1 / 4 : ℝ) * splitBasisSign j * M k j * 2 * (2 * splitBasisSign k) =
                splitBasisSign j * M k j * splitBasisSign k :=
              quarter_mul_two_mul_two _ _ _
            simp only [↓reduceIte, smul_smul]
            rw [hsc]
          · simp [hik]
      simp_rw [hsplit, Finset.sum_sub_distrib]
      have hA : ∑ i : SplitIndex, ∑ j : SplitIndex,
          (if j = k then M i k else 0) • ι55 (splitBasisVec i) =
          ∑ i : SplitIndex, M i k • ι55 (splitBasisVec i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single k]
        · simp
        · intro j _ hj; simp [hj]
        · intro hk; exact False.elim (hk (Finset.mem_univ k))
      have hB : ∑ i : SplitIndex, ∑ j : SplitIndex,
          (if i = k then splitBasisSign j * M k j * splitBasisSign k else 0) •
            ι55 (splitBasisVec j) =
          -(∑ j : SplitIndex, M j k • ι55 (splitBasisVec j)) := by
        rw [Finset.sum_eq_single k]
        · simp only [↓reduceIte, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hsk : splitBasisSign j * M k j * splitBasisSign k = -M j k := by
            have h0 := hM_skew j k
            have h1 : M j k + splitBasisSign j * splitBasisSign k * M k j = 0 := by
              calc M j k + splitBasisSign j * splitBasisSign k * M k j
                  = splitBasisSign j * (splitBasisSign j * M j k + splitBasisSign k * M k j) := by
                      rw [mul_add, ← mul_assoc, splitBasisSign_mul_self]; ring
                _ = 0 := by rw [h0, mul_zero]
            linarith
          rw [hsk, neg_smul]
        · intro i _ hi; simp [hi]
        · intro hk; exact False.elim (hk (Finset.mem_univ k))
      rw [hA, hB, sub_neg_eq_add, ← two_smul ℝ, smul_smul]
      norm_num
    simpa [smul_smul, Finset.smul_sum] using hterm
  -- Conclude on arbitrary `v : V55` by expanding `v` in `splitBasisVec`
  conv_lhs => rw [v55_eq_sum_splitBasisVec v]
  simp only [map_sum, map_smul, hbasis]
  apply v55EquivFin10.injective
  rw [v55EquivFin10.apply_symm_apply]
  ext p
  obtain ⟨s, rfl⟩ := (@finSumFinEquiv 5 5).surjective p
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    v55EquivFin10_apply, v55EquivSplitVec_splitBasisVec, Pi.single_apply]
  rw [Matrix.mulVec]
  -- Compare `M` (via `fin10Equiv`) with `X` (via `finSumFinEquiv`)!
  have hfin : ∀ a : SplitIndex, fin10Equiv a = (@finSumFinEquiv 5 5) a := by
    intro a; rcases a with i | i <;> rfl
  have hM_entry : ∀ a b : SplitIndex,
      M a b = X ((@finSumFinEquiv 5 5) a) ((@finSumFinEquiv 5 5) b) := by
    intro a b
    change (Matrix.reindex fin10Equiv.symm fin10Equiv.symm X) a b =
      X ((@finSumFinEquiv 5 5) a) ((@finSumFinEquiv 5 5) b)
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, hfin a, hfin b]
  simp_rw [hM_entry]
  calc
    ∑ k : SplitIndex, v55EquivSplitVec v k *
        ∑ i : SplitIndex, X (finSumFinEquiv i) (finSumFinEquiv k) *
          (if s = i then (1 : ℝ) else 0)
        = ∑ k : SplitIndex, v55EquivSplitVec v k *
            X (finSumFinEquiv s) (finSumFinEquiv k) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          congr 1
          rw [Finset.sum_eq_single s]
          · simp
          · intro i _ hi; simp [Ne.symm hi]
          · intro hs; exact False.elim (hs (Finset.mem_univ s))
    _ = ∑ k : SplitIndex, X (finSumFinEquiv s) (finSumFinEquiv k) *
          v55EquivFin10 v (finSumFinEquiv k) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [v55EquivFin10_apply, mul_comm]
    _ = X (finSumFinEquiv s) ⬝ᵥ v55EquivFin10 v := by
          dsimp [dotProduct]
          exact (@finSumFinEquiv 5 5).sum_comp
            (fun q => X (finSumFinEquiv s) q * v55EquivFin10 v q)

private lemma adHalfBivector_bivector55_eq_conj {X : Matrix (Fin 10) (Fin 10) ℝ}
    (hX : X ∈ so55KreinLieSubalgebra) :
    adHalfBivector Q55 (bivector55 X) (bivector55_mem_bivectorSubmodule X) =
      v55EquivFin10.symm.toLinearMap.comp
        (X.mulVecLin.comp v55EquivFin10.toLinearMap) := by
  apply LinearMap.ext
  intro v
  exact adHalfBivector_bivector55 hX v

private def endV55EquivMat10 : Module.End ℝ V55 ≃ₐ[ℝ] Matrix (Fin 10) (Fin 10) ℝ where
  toFun T := LinearMap.toMatrix'
    (v55EquivFin10.toLinearMap.comp (T.comp v55EquivFin10.symm.toLinearMap))
  invFun M := v55EquivFin10.symm.toLinearMap.comp (M.mulVecLin.comp v55EquivFin10.toLinearMap)
  left_inv T := by
    apply LinearMap.ext
    intro v
    change v55EquivFin10.symm
      (((LinearMap.toMatrix' (v55EquivFin10.toLinearMap.comp
        (T.comp v55EquivFin10.symm.toLinearMap))) *ᵥ v55EquivFin10 v)) = T v
    rw [LinearMap.toMatrix'_mulVec]
    simp
  right_inv M := by
    have hcomp : v55EquivFin10.toLinearMap.comp
        ((v55EquivFin10.symm.toLinearMap.comp (M.mulVecLin.comp v55EquivFin10.toLinearMap)).comp
          v55EquivFin10.symm.toLinearMap) = Matrix.toLin' M := by
      apply LinearMap.ext; intro x; simp [Matrix.toLin'_apply]
    change LinearMap.toMatrix' _ = M
    rw [hcomp, LinearMap.toMatrix'_toLin']
  map_mul' T₁ T₂ := by
    have hcomp : v55EquivFin10.toLinearMap.comp
        ((T₁ * T₂).comp v55EquivFin10.symm.toLinearMap) =
        (v55EquivFin10.toLinearMap.comp (T₁.comp v55EquivFin10.symm.toLinearMap)).comp
          (v55EquivFin10.toLinearMap.comp (T₂.comp v55EquivFin10.symm.toLinearMap)) := by
      apply LinearMap.ext; intro x; simp
    change LinearMap.toMatrix' _ = _
    rw [hcomp, LinearMap.toMatrix'_comp]
  map_add' T₁ T₂ := by
    have hcomp : v55EquivFin10.toLinearMap.comp
        ((T₁ + T₂).comp v55EquivFin10.symm.toLinearMap) =
        (v55EquivFin10.toLinearMap.comp (T₁.comp v55EquivFin10.symm.toLinearMap)) +
          (v55EquivFin10.toLinearMap.comp (T₂.comp v55EquivFin10.symm.toLinearMap)) := by
      apply LinearMap.ext; intro x; simp
    change LinearMap.toMatrix' _ = _
    rw [hcomp, map_add]
  commutes' r := by
    have hcomp : v55EquivFin10.toLinearMap.comp
        ((algebraMap ℝ (Module.End ℝ V55) r).comp v55EquivFin10.symm.toLinearMap) =
        r • Matrix.toLin' (1 : Matrix (Fin 10) (Fin 10) ℝ) := by
      apply LinearMap.ext; intro x; simp [Algebra.algebraMap_eq_smul_one]
    change LinearMap.toMatrix' _ = _
    rw [hcomp, map_smul, LinearMap.toMatrix'_toLin', Algebra.algebraMap_eq_smul_one]

private lemma endV55EquivMat10_symm_apply (M : Matrix (Fin 10) (Fin 10) ℝ) (w : V55) :
    (endV55EquivMat10.symm M) w = v55EquivFin10.symm (M *ᵥ v55EquivFin10 w) := rfl

/-- Simple-plane `Cl(5, 5)` rotor equivariance with `cayleyMat55`:
for any `X ∈ so55KreinLieSubalgebra` whose Clifford bivector `B = bivector55 X` has scalar square
`B * B = c • 1` with `IsUnit (1 + B)` (`1 - c ≠ 0`), `(1 + X).det ≠ 0` and:
1. The sandwich action of `cayleyRotor Q55 B` on `V55` equals `(cayleyMat55 X)^2`;
2. Whenever `1 + c ≠ 0`, setting `X_cay := (2 / (1 + c)) • X`, `(1 + X_cay).det ≠ 0` and
   the sandwich action of `cayleyRotor Q55 B` equals `cayleyMat55 X_cay`. -/
theorem cayleyRotor55_simple_equivariant_cayleyMat55
    {X : Matrix (Fin 10) (Fin 10) ℝ} (hX : X ∈ so55KreinLieSubalgebra)
    {c : ℝ} (hc : bivector55 X * bivector55 X = c • (1 : Cl55))
    (hU : IsUnit (1 + bivector55 X)) (v : V55) :
    (1 + X).det ≠ 0 ∧
    cayleyRotor Q55 (bivector55 X) * ι55 v * CliffordAlgebra.reverse (cayleyRotor Q55 (bivector55 X)) =
      ι55 (v55EquivFin10.symm ((cayleyMat55 X * cayleyMat55 X) *ᵥ v55EquivFin10 v)) ∧
    (1 + c ≠ 0 →
      let X_cay := (2 / (1 + c)) • X
      (1 + X_cay).det ≠ 0 ∧
      cayleyRotor Q55 (bivector55 X) * ι55 v * CliffordAlgebra.reverse (cayleyRotor Q55 (bivector55 X)) =
        ι55 (v55EquivFin10.symm (cayleyMat55 X_cay *ᵥ v55EquivFin10 v))) := by
  have hB : bivector55 X ∈ bivectorSubmodule Q55 := bivector55_mem_bivectorSubmodule X
  have hne : 1 - c ≠ 0 := (isUnit_one_add_iff_ne_of_sq_scalar Q55 hB hc).mp hU
  let T := adHalfBivector Q55 (bivector55 X) hB
  have hUT : IsUnit (1 + T) := isUnit_one_add_adHalfBivector_of_sq_scalar Q55 hB hc hne
  have hEndT : endV55EquivMat10 T = X := by
    have hT : T = endV55EquivMat10.symm X := adHalfBivector_bivector55_eq_conj hX
    rw [hT, AlgEquiv.apply_symm_apply]
  have hUX : IsUnit (1 + X) := by
    have h1 : endV55EquivMat10 (1 + T) = 1 + X := by rw [map_add, map_one, hEndT]
    rw [← h1]
    exact hUT.map endV55EquivMat10.toRingHom
  have hDet : (1 + X).det ≠ 0 := by
    rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det]
    exact hUX
  have hEnd_cayley : ∀ (S : Module.End ℝ V55) (Y : Matrix (Fin 10) (Fin 10) ℝ),
      endV55EquivMat10 S = Y → IsUnit (1 + S) →
      (1 + Y).det ≠ 0 ∧
      ∀ w : V55, cayleyEnd S w = v55EquivFin10.symm (cayleyMat55 Y *ᵥ v55EquivFin10 w) := by
    intro S Y hSY hUS
    have hUY : IsUnit (1 + Y) := by
      have h1 : endV55EquivMat10 (1 + S) = 1 + Y := by rw [map_add, map_one, hSY]
      rw [← h1]
      exact hUS.map endV55EquivMat10.toRingHom
    have hDetY : (1 + Y).det ≠ 0 := by
      rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det]
      exact hUY
    have hInv : endV55EquivMat10 (Ring.inverse (1 + S)) = (1 + Y)⁻¹ := by
      have h1 : endV55EquivMat10 (Ring.inverse (1 + S)) * (1 + Y) = 1 := by
        rw [← (by rw [map_add, map_one, hSY] : endV55EquivMat10 (1 + S) = 1 + Y),
          ← map_mul, Ring.inverse_mul_cancel (1 + S) hUS, map_one]
      have hunitY : IsUnit (1 + Y).det := isUnit_iff_ne_zero.mpr hDetY
      calc
        endV55EquivMat10 (Ring.inverse (1 + S))
            = endV55EquivMat10 (Ring.inverse (1 + S)) * ((1 + Y) * (1 + Y)⁻¹) := by
                rw [Matrix.mul_nonsing_inv _ hunitY, mul_one]
        _ = (endV55EquivMat10 (Ring.inverse (1 + S)) * (1 + Y)) * (1 + Y)⁻¹ := by
                rw [mul_assoc]
        _ = (1 + Y)⁻¹ := by rw [h1, one_mul]
    have hCay : endV55EquivMat10 (cayleyEnd S) = cayleyMat55 Y := by
      change endV55EquivMat10 ((1 - S) * Ring.inverse (1 + S)) = (1 - Y) * (1 + Y)⁻¹
      rw [map_mul, map_sub, map_one, hSY, hInv]
    refine ⟨hDetY, fun w => ?_⟩
    have hS_eq : cayleyEnd S = endV55EquivMat10.symm (cayleyMat55 Y) := by
      rw [← hCay, AlgEquiv.symm_apply_apply]
    rw [hS_eq, endV55EquivMat10_symm_apply]
  obtain ⟨_, hCT⟩ := hEnd_cayley T X hEndT hUT
  refine ⟨hDet, ?_, ?_⟩
  · rw [cayleyRotor_simple_sandwich_eq_sq Q55 hB hc hU v]
    apply congrArg ι55
    change cayleyEnd T (cayleyEnd T v) = _
    rw [hCT (cayleyEnd T v), hCT v, v55EquivFin10.apply_symm_apply, Matrix.mulVec_mulVec]
  · intro h1pc X_cay
    obtain ⟨hUS, hsand⟩ := cayleyRotor_simple_sandwich_eq_cayleyEnd Q55 hB hc hU h1pc v
    let S : Module.End ℝ V55 := (1 / (1 + c)) • adBivector Q55 (bivector55 X) hB
    have hST : S = (2 / (1 + c)) • T := by
      dsimp [S, T, adHalfBivector]; rw [smul_smul]; congr 1; ring
    have hEndS : endV55EquivMat10 S = X_cay := by
      rw [hST, map_smul, hEndT]
    obtain ⟨hDet_cay, hCS⟩ := hEnd_cayley S X_cay hEndS hUS
    exact ⟨hDet_cay, hsand.trans (congrArg ι55 (hCS v))⟩

end Cl55Cayley

/-! ## Closed Non-Commutativity Witnesses (OpenGauss T16) -/

/-- Closed non-commutativity witness in `ClPQ 1 1` (and `Cl55`). -/
theorem clPQ_cayley_noncommutative :
    let e0 : ClPQ 1 1 := CliffordAlgebra.ι (realQuad 1 1) (Pi.single 0 1, 0)
    let e1 : ClPQ 1 1 := CliffordAlgebra.ι (realQuad 1 1) (0, Pi.single 0 1)
    e0 * e1 ≠ e1 * e0 := by
  intro e0 e1 h
  have hanti : e0 * e1 + e1 * e0 = 0 := by
    have hortho : (realQuad 1 1).IsOrtho (Pi.single 0 1, (0 : Fin 1 → ℝ))
        ((0 : Fin 1 → ℝ), Pi.single 0 1) := by
      simp [QuadraticMap.isOrtho_def, realQuad, posQuad]
    rw [CliffordAlgebra.ι_mul_ι_comm_of_isOrtho (Q := realQuad 1 1) hortho]
    exact neg_add_cancel (e1 * e0)
  have h2 : (2 : ℝ) • (e0 * e1) = 0 := by
    calc (2 : ℝ) • (e0 * e1) = e0 * e1 + e0 * e1 := two_smul ℝ _
      _ = e0 * e1 + e1 * e0 := by rw [← h]
      _ = 0 := hanti
  have he01 : e0 * e1 = 0 := by
    have := congrArg ((1 / 2 : ℝ) • ·) h2
    simpa [smul_smul] using this
  have hsq : (e0 * e1) * (e0 * e1) = 1 := by
    have hanti' : e1 * e0 = -(e0 * e1) := eq_neg_of_add_eq_zero_right hanti
    have he0sq : e0 * e0 = 1 := by
      rw [CliffordAlgebra.ι_sq_scalar]
      simp [realQuad, posQuad]
    have he1sq : e1 * e1 = -1 := by
      rw [CliffordAlgebra.ι_sq_scalar]
      simp [realQuad, posQuad]
    calc (e0 * e1) * (e0 * e1)
        = e0 * (e1 * e0) * e1 := by noncomm_ring
      _ = -(e0 * (e0 * e1) * e1) := by rw [hanti']; noncomm_ring
      _ = -((e0 * e0) * (e1 * e1)) := by noncomm_ring
      _ = -(1 * (-1 : ClPQ 1 1)) := by rw [he0sq, he1sq]
      _ = 1 := by noncomm_ring
  rw [he01, zero_mul] at hsq
  have h10 : (1 : ClPQ 1 1) = 0 := hsq.symm
  have : Nontrivial (ClPQ 1 1) :=
    (CliffordAlgebra.equivExterior (realQuad 1 1)).symm.injective.nontrivial
  exact one_ne_zero h10

/-- Closed non-commutativity witness in `Matrix (Fin 10) (Fin 10) ℝ` (`so55KreinLieSubalgebra`). -/
theorem mat10_cayley_noncommutative :
    ∃ A B : Matrix (Fin 10) (Fin 10) ℝ, A * B ≠ B * A :=
  ⟨genX, genY, genX_genY_noncomm⟩

end InfoGeometry.Clifford.CliffordPQCayleyRotor
