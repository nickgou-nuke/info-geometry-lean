/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.OperatorAlgebra.RestrictedGlCentralExtension
import InfoGeometry.Canonical.AlgebraicSchattenSchwingerCocycle
import InfoGeometry.Canonical.PressleySegalCocycleBridge
import InfoGeometry.Analysis.RelativeFredholmDeterminant
import InfoGeometry.NoncommTopology.NoncommKTheoryIdempotentHomotopy
import InfoGeometry.Canonical.AtiyahDedekindFourierCocycle
import InfoGeometry.Canonical.FiniteDetLineCocycleBridge
import InfoGeometry.Algebraic.NoncommMoritaPeirceEquivalence
import InfoGeometry.Topology.NoncommBanachExpComponent
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Star.Unitary
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing

/-!
# Infinite-Dimensional Group-Level Central Extension (`GL_res` / `U_res`)

This module lifts the Lie-level restricted algebra `gl_res` (`RestrictedGlCentralExtension`,
`PressleySegalCocycleBridge`, `AlgebraicSchattenSchwingerCocycle`) to the infinite-dimensional
restricted general linear group `GL_res(A, P, I_HS)` and unitary group `U_res(A, P, I_HS)` over
an arbitrary noncommutative ring `[Ring A]` with idempotent `P * P = P` and abstract Schatten
ideal pair `(I_HS, I_TC)` (`I_HS · I_HS ⊆ I_TC`):

1. **Restricted Groups `GLRes` and `URes`:**
   - `inGLRes I P g := InGlRes I P (g : A) ∧ InGlRes I P ((g⁻¹ : Aˣ) : A)` (with proof that
     `InGlRes I P (g : A)` automatically implies `InGlRes I P ((g⁻¹ : Aˣ) : A)` when `P * P = P`),
   - `glResSubgroup : Subgroup Aˣ`, `GLRes` with `Group` instance, corner multiplication defect
     `P (g₁ g₂) P - (P g₁ P)(P g₂ P) = (P g₁ Q)(Q g₂ P) ∈ I_TC`, adjoint stability, and
     `uResSubgroup : Subgroup (unitary A)` embedding into `GLRes`.
2. **Relative Determinant System, Big-Cell 2-Cocycle, and Segal–Wilson Central Extension:**
   - `RelDetSystem I C`: multiplicative conjugation-invariant determinant `det₁ : TCUnit I →* C`
     satisfying Sylvester swap `det₁ (1 + u v) = det₁ (1 + v u)` for `u, v ∈ I_HS`.
   - `glResDetCocycle`: big-cell multiplicative 2-cocycle under explicit corner-invertibility
     hypotheses, with normalization and exact 2-cocycle identity.
   - `GLResZeroPair`, `GLResZero`, and `GLResCentralExt`: Segal–Wilson determinant bundle on the
     full index-0 group as a genuine `Group` central extension `1 → C → GLResCentralExt → GLResZero → 1`,
     compatible with `glResDetCocycle` on the big cell.
3. **Bridges:**
   - Equivalence across `SchattenPeirceData`, `SchattenIdealPair`, and `TraceIdealPair`; Banach
     exponential map `expUnit : gl_res → GLRes`; corner-defect formula for `omegaPS` and group
     commutator cocycle in `GLResCentralExt`.
   - Finite-matrix `RelDetSystem` (`det₁ x = x.det`) specializing `glResDetCocycle` identically to
     `FiniteDetLineCocycleBridge.kreinDetCocycle` via `RelativeFredholmDeterminant.feshbach_det_reduction`.
   - K-theoretic idempotent similarity `glRes_idemSim` and Kato intertwiner `katoZ_inGlRes`.
   - `SU11` group homomorphism into `GLRes` recovering `AtiyahDedekindFourierCocycle.atiyahU1Cocycle`
     as the `U(1)` phase normalization of `glResDetCocycle` and `kreinDetCocycle`.
-/

namespace InfoGeometry.Canonical.RestrictedGroupCentralExtension

open scoped Matrix

open InfoGeometry.OperatorAlgebra.RestrictedGlCentralExtension
  (SchattenIdealPair InGlRes peirceOdd peirceEven cartanS omegaPS)
open InfoGeometry.Algebraic.NoncommMoritaPeirce (CornerRing)

section RestrictedGroups

variable {A k : Type*} [Ring A] [AddCommGroup k]

private lemma Q_idem_of_idem {P : A} (hP : P * P = P) : (1 - P) * (1 - P) = 1 - P := by
  calc (1 - P) * (1 - P) = 1 - P - P + P * P := by noncomm_ring
    _ = 1 - P := by rw [hP]; abel

lemma peirceOdd_one {P : A} (hP : P * P = P) : peirceOdd P (1 : A) = 0 := by
  dsimp [peirceOdd]
  calc P * 1 * (1 - P) + (1 - P) * 1 * P
      = (P - P * P) + (P - P * P) := by noncomm_ring
    _ = 0 := by rw [hP]; abel

lemma inGlRes_one (I : SchattenIdealPair A k) {P : A} (hP : P * P = P) :
    InGlRes I P (1 : A) := by
  dsimp [InGlRes]
  rw [peirceOdd_one hP]
  exact I.zero_HS

lemma lieBracket_proj_eq_cartanS_mul_peirceOdd {P : A} (hP : P * P = P) (x : A) :
    P * x - x * P = cartanS P * peirceOdd P x := by
  dsimp [cartanS, peirceOdd]
  rw [two_mul]
  calc P * x - x * P
      = ((P * P) * x * (1 - P) + P * x * P - (P * P) * x * P) +
          ((P * P) * x * (1 - P) + P * x * P - (P * P) * x * P) -
          (P * x * (1 - P) + (1 - P) * x * P) := by rw [hP]; noncomm_ring
    _ = (P + P - 1) * (P * x * (1 - P) + (1 - P) * x * P) := by noncomm_ring

lemma peirceOdd_eq_cartanS_mul_comm {P : A} (hP : P * P = P) (x : A) :
    peirceOdd P x = cartanS P * (P * x - x * P) := by
  rw [lieBracket_proj_eq_cartanS_mul_peirceOdd hP x, ← mul_assoc,
    InfoGeometry.OperatorAlgebra.RestrictedGlCentralExtension.cartanS_sq hP, one_mul]

/-- If `x` lies in `gl_res(A, P, I)` and `x` is a unit `g : Aˣ`, then `g⁻¹` automatically
lies in `gl_res(A, P, I)` as well, because `[P, g⁻¹] = -g⁻¹ [P, g] g⁻¹`. -/
theorem inGlRes_inv_of_inGlRes (I : SchattenIdealPair A k) {P : A} (hP : P * P = P)
    {g : Aˣ} (hg : InGlRes I P (g : A)) :
    InGlRes I P ((g⁻¹ : Aˣ) : A) := by
  have hcomm_g : I.InHS (P * (g : A) - (g : A) * P) := by
    rw [lieBracket_proj_eq_cartanS_mul_peirceOdd hP (g : A)]
    exact I.mul_left_HS (cartanS P) hg
  have hinv_id : P * ((g⁻¹ : Aˣ) : A) - ((g⁻¹ : Aˣ) : A) * P =
      -(((g⁻¹ : Aˣ) : A) * (P * (g : A) - (g : A) * P) * ((g⁻¹ : Aˣ) : A)) := by
    have hL : ((g⁻¹ : Aˣ) : A) * (g : A) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    have hR : (g : A) * ((g⁻¹ : Aˣ) : A) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    calc P * ((g⁻¹ : Aˣ) : A) - ((g⁻¹ : Aˣ) : A) * P
        = (((g⁻¹ : Aˣ) : A) * (g : A)) * P * ((g⁻¹ : Aˣ) : A) -
            ((g⁻¹ : Aˣ) : A) * P * ((g : A) * ((g⁻¹ : Aˣ) : A)) := by rw [hL, hR]; noncomm_ring
      _ = -(((g⁻¹ : Aˣ) : A) * (P * (g : A) - (g : A) * P) * ((g⁻¹ : Aˣ) : A)) := by
            noncomm_ring
  have hcomm_inv : I.InHS (P * ((g⁻¹ : Aˣ) : A) - ((g⁻¹ : Aˣ) : A) * P) := by
    rw [hinv_id]
    exact I.neg_HS (I.mul_right_HS _ (I.mul_left_HS _ hcomm_g))
  dsimp [InGlRes]
  rw [peirceOdd_eq_cartanS_mul_comm hP]
  exact I.mul_left_HS (cartanS P) hcomm_inv

/-- Group-level restricted membership predicate on `Aˣ`: both `g` and `g⁻¹` have
Hilbert–Schmidt Peirce-odd blocks. -/
def inGLRes (I : SchattenIdealPair A k) (P : A) (g : Aˣ) : Prop :=
  InGlRes I P (g : A) ∧ InGlRes I P ((g⁻¹ : Aˣ) : A)

theorem inGLRes_iff_inGlRes (I : SchattenIdealPair A k) {P : A} (hP : P * P = P) (g : Aˣ) :
    inGLRes I P g ↔ InGlRes I P (g : A) :=
  ⟨fun h => h.1, fun h => ⟨h, inGlRes_inv_of_inGlRes I hP h⟩⟩

/-- Restricted general linear group `GL_res(A, P, I_HS)` as a subgroup of `Aˣ`. -/
def glResSubgroup (I : SchattenIdealPair A k) {P : A} (hP : P * P = P) : Subgroup Aˣ where
  carrier := {g : Aˣ | inGLRes I P g}
  one_mem' := by
    refine ⟨?_, ?_⟩
    · simpa using inGlRes_one I hP
    · simpa using inGlRes_one I hP
  mul_mem' {g₁ g₂} hg₁ hg₂ := by
    refine ⟨?_, ?_⟩
    · rw [Units.val_mul]
      exact InfoGeometry.OperatorAlgebra.RestrictedGlCentralExtension.inGlRes_mul I hP hg₁.1 hg₂.1
    · rw [mul_inv_rev, Units.val_mul]
      exact InfoGeometry.OperatorAlgebra.RestrictedGlCentralExtension.inGlRes_mul I hP hg₂.2 hg₁.2
  inv_mem' {g} hg := by
    refine ⟨hg.2, ?_⟩
    simpa using hg.1

/-- Carrier type for `GL_res(A, P, I_HS)`, inheriting a genuine `Group` instance from
`glResSubgroup`. -/
abbrev GLRes (I : SchattenIdealPair A k) {P : A} (hP : P * P = P) : Type _ :=
  glResSubgroup I hP

namespace GLRes

@[simp]
lemma coe_one (I : SchattenIdealPair A k) {P : A} (hP : P * P = P) :
    ((1 : GLRes I hP) : Aˣ) = 1 := rfl

@[simp]
lemma coe_mul (I : SchattenIdealPair A k) {P : A} (hP : P * P = P) (g₁ g₂ : GLRes I hP) :
    ((g₁ * g₂ : GLRes I hP) : Aˣ) = (g₁ : Aˣ) * (g₂ : Aˣ) := rfl

@[simp]
lemma coe_inv (I : SchattenIdealPair A k) {P : A} (hP : P * P = P) (g : GLRes I hP) :
    ((g⁻¹ : GLRes I hP) : Aˣ) = (g : Aˣ)⁻¹ := rfl

lemma val_inGlRes (I : SchattenIdealPair A k) {P : A} (hP : P * P = P) (g : GLRes I hP) :
    InGlRes I P (((g : GLRes I hP) : Aˣ) : A) := g.2.1

lemma inv_val_inGlRes (I : SchattenIdealPair A k) {P : A} (hP : P * P = P) (g : GLRes I hP) :
    InGlRes I P (((g⁻¹ : GLRes I hP) : Aˣ) : A) := g.2.2

end GLRes

lemma peirce_P_mul_Q_mem_HS (I : SchattenIdealPair A k) {P : A} (hP : P * P = P) {x : A}
    (hx : InGlRes I P x) : I.InHS (P * x * (1 - P)) := by
  have heq : P * x * (1 - P) = P * peirceOdd P x * (1 - P) := by
    dsimp [peirceOdd]
    have hPQ : P * (1 - P) = 0 := by
      calc P * (1 - P) = P - P * P := by noncomm_ring
        _ = 0 := by rw [hP, sub_self]
    have hQ := Q_idem_of_idem hP
    calc P * x * (1 - P)
        = (P * P) * x * ((1 - P) * (1 - P)) + P * ((1 - P) * x * (P * (1 - P))) := by
            rw [hP, hQ, hPQ]; noncomm_ring
      _ = P * (P * x * (1 - P) + (1 - P) * x * P) * (1 - P) := by noncomm_ring
  rw [heq]
  exact I.mul_right_HS (1 - P) (I.mul_left_HS P hx)

lemma peirce_Q_mul_P_mem_HS (I : SchattenIdealPair A k) {P : A} (hP : P * P = P) {x : A}
    (hx : InGlRes I P x) : I.InHS ((1 - P) * x * P) := by
  have heq : (1 - P) * x * P = (1 - P) * peirceOdd P x * P := by
    dsimp [peirceOdd]
    have hQP : (1 - P) * P = 0 := by
      calc (1 - P) * P = P - P * P := by noncomm_ring
        _ = 0 := by rw [hP, sub_self]
    have hQ := Q_idem_of_idem hP
    have h1 : (1 - P) * (P * x * (1 - P) + (1 - P) * x * P) * P =
        ((1 - P) * P) * x * ((1 - P) * P) + ((1 - P) * (1 - P)) * x * (P * P) := by
      noncomm_ring
    rw [h1, hQP, hQ, hP]
    noncomm_ring
  rw [heq]
  exact I.mul_right_HS P (I.mul_left_HS (1 - P) hx)

/-- Exact algebraic corner multiplication defect identity:
`P (x y) P - (P x P)(P y P) = (P x (1 - P))((1 - P) y P)`. -/
theorem corner_mul_defect_eq {P : A} (hP : P * P = P) (x y : A) :
    P * (x * y) * P - (P * x * P) * (P * y * P) =
      (P * x * (1 - P)) * ((1 - P) * y * P) := by
  have hQ := Q_idem_of_idem hP
  calc P * (x * y) * P - (P * x * P) * (P * y * P)
      = P * (x * (P + (1 - P)) * y) * P - P * x * (P * P) * y * P := by noncomm_ring
    _ = P * x * (1 - P) * y * P := by rw [hP]; noncomm_ring
    _ = P * x * ((1 - P) * (1 - P)) * y * P := by rw [hQ]
    _ = (P * x * (1 - P)) * ((1 - P) * y * P) := by noncomm_ring

/-- Corner compression of a product in `GLRes` differs from the product of corner compressions
by `(P g₁ Q)(Q g₂ P)`, which lies strictly in the trace-class ideal `I.I_TC`. -/
theorem glRes_corner_mul_defect (I : SchattenIdealPair A k) {P : A} (hP : P * P = P)
    (g₁ g₂ : GLRes I hP) :
    P * (((g₁ * g₂ : GLRes I hP) : Aˣ) : A) * P -
        (P * ((g₁ : Aˣ) : A) * P) * (P * ((g₂ : Aˣ) : A) * P) =
      (P * ((g₁ : Aˣ) : A) * (1 - P)) * ((1 - P) * ((g₂ : Aˣ) : A) * P) ∧
    I.InTC (P * (((g₁ * g₂ : GLRes I hP) : Aˣ) : A) * P -
      (P * ((g₁ : Aˣ) : A) * P) * (P * ((g₂ : Aˣ) : A) * P)) := by
  have heq : P * (((g₁ * g₂ : GLRes I hP) : Aˣ) : A) * P -
      (P * ((g₁ : Aˣ) : A) * P) * (P * ((g₂ : Aˣ) : A) * P) =
      (P * ((g₁ : Aˣ) : A) * (1 - P)) * ((1 - P) * ((g₂ : Aˣ) : A) * P) := by
    rw [GLRes.coe_mul, Units.val_mul]
    exact corner_mul_defect_eq hP ((g₁ : Aˣ) : A) ((g₂ : Aˣ) : A)
  refine ⟨heq, ?_⟩
  rw [heq]
  exact I.mul_HS_mem_TC
    (peirce_P_mul_Q_mem_HS I hP g₁.2.1)
    (peirce_Q_mul_P_mem_HS I hP g₂.2.1)

/-- The adjoint action `x ↦ g x g⁻¹` of `GLRes` preserves the restricted Lie algebra `gl_res`. -/
theorem glRes_conj_inGlRes (I : SchattenIdealPair A k) {P : A} (hP : P * P = P)
    (g : GLRes I hP) {x : A} (hx : InGlRes I P x) :
    InGlRes I P (((g : Aˣ) : A) * x * (((g⁻¹ : GLRes I hP) : Aˣ) : A)) := by
  have h1 := InfoGeometry.OperatorAlgebra.RestrictedGlCentralExtension.inGlRes_mul I hP g.2.1 hx
  exact InfoGeometry.OperatorAlgebra.RestrictedGlCentralExtension.inGlRes_mul I hP h1 g.2.2

section UnitaryRestricted

lemma star_peirceOdd {A : Type*} [Ring A] [StarRing A] {P : A} (hPstar : star P = P) (x : A) :
    star (peirceOdd P x) = peirceOdd P (star x) := by
  dsimp [peirceOdd]
  simp only [star_add, star_mul, star_sub, star_one, hPstar]
  rw [add_comm, mul_assoc, mul_assoc]

/-- Restricted unitary group `U_res(A, P, I_HS)` as a subgroup of `unitary A`, when `P` is a
self-adjoint projection and `I_HS` is `*`-invariant. -/
def uResSubgroup {A k : Type*} [Ring A] [StarRing A] [AddCommGroup k]
    (I : SchattenIdealPair A k) {P : A} (hP : P * P = P) (hPstar : star P = P)
    (hHS_star : ∀ {x : A}, I.InHS x → I.InHS (star x)) : Subgroup (unitary A) where
  carrier := {u : unitary A | InGlRes I P (u : A)}
  one_mem' := by
    change InGlRes I P ((1 : unitary A) : A)
    simpa using inGlRes_one I hP
  mul_mem' {u₁ u₂} hu₁ hu₂ := by
    change InGlRes I P ((u₁ * u₂ : unitary A) : A)
    exact InfoGeometry.OperatorAlgebra.RestrictedGlCentralExtension.inGlRes_mul I hP hu₁ hu₂
  inv_mem' {u} hu := by
    change InGlRes I P ((u⁻¹ : unitary A) : A)
    have hstar_val : ((u⁻¹ : unitary A) : A) = star (u : A) := rfl
    rw [hstar_val]
    dsimp [InGlRes] at hu ⊢
    rw [← star_peirceOdd hPstar (u : A)]
    exact hHS_star hu

/-- Carrier type for `U_res(A, P, I_HS)`. -/
abbrev URes {A k : Type*} [Ring A] [StarRing A] [AddCommGroup k]
    (I : SchattenIdealPair A k) {P : A} (hP : P * P = P) (hPstar : star P = P)
    (hHS_star : ∀ {x : A}, I.InHS x → I.InHS (star x)) : Type _ :=
  uResSubgroup I hP hPstar hHS_star

/-- Canonical embedding `U_res(A, P, I_HS) →* GL_res(A, P, I_HS)` induced by `Unitary.toUnits`. -/
def uResToGLRes {A k : Type*} [Ring A] [StarRing A] [AddCommGroup k]
    (I : SchattenIdealPair A k) {P : A} (hP : P * P = P) (hPstar : star P = P)
    (hHS_star : ∀ {x : A}, I.InHS x → I.InHS (star x)) :
    URes I hP hPstar hHS_star →* GLRes I hP where
  toFun u := ⟨Unitary.toUnits u.1, (inGLRes_iff_inGlRes I hP (Unitary.toUnits u.1)).mpr u.2⟩
  map_one' := by ext; simp
  map_mul' u v := by ext; simp

theorem uResToGLRes_injective {A k : Type*} [Ring A] [StarRing A] [AddCommGroup k]
    (I : SchattenIdealPair A k) {P : A} (hP : P * P = P) (hPstar : star P = P)
    (hHS_star : ∀ {x : A}, I.InHS x → I.InHS (star x)) :
    Function.Injective (uResToGLRes I hP hPstar hHS_star) := by
  intro u v huv
  ext
  exact congrArg (fun g : GLRes I hP => ((g : Aˣ) : A)) huv

end UnitaryRestricted

end RestrictedGroups

section RelativeDeterminantAndBigCellCocycle

variable {A k : Type*} [Ring A] [AddCommGroup k]

/-- Subgroup of trace-class perturbations of the identity `{x : Aˣ | x - 1 ∈ I_TC}`. -/
def tcUnitSubgroup (I : SchattenIdealPair A k) : Subgroup Aˣ where
  carrier := {x : Aˣ | I.InTC ((x : A) - 1)}
  one_mem' := by
    change I.InTC ((1 : A) - 1)
    rw [sub_self]
    exact I.zero_TC
  mul_mem' {x y} hx hy := by
    change I.InTC (((x * y : Aˣ) : A) - 1)
    have hsplit : ((x * y : Aˣ) : A) - 1 = ((x : A) - 1) * (y : A) + ((y : A) - 1) := by
      rw [Units.val_mul]
      noncomm_ring
    rw [hsplit]
    exact I.add_TC (I.mul_right_TC (y : A) hx) hy
  inv_mem' {x} hx := by
    change I.InTC (((x⁻¹ : Aˣ) : A) - 1)
    have hsplit : ((x⁻¹ : Aˣ) : A) - 1 = -(((x⁻¹ : Aˣ) : A) * ((x : A) - 1)) := by
      have hL : ((x⁻¹ : Aˣ) : A) * (x : A) = 1 := by
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      calc ((x⁻¹ : Aˣ) : A) - 1 = ((x⁻¹ : Aˣ) : A) - ((x⁻¹ : Aˣ) : A) * (x : A) := by rw [hL]
        _ = -(((x⁻¹ : Aˣ) : A) * ((x : A) - 1)) := by noncomm_ring
    rw [hsplit]
    exact I.neg_TC (I.mul_left_TC ((x⁻¹ : Aˣ) : A) hx)

/-- Carrier type for `1 + I_TC` inside `Aˣ`. -/
abbrev TCUnit (I : SchattenIdealPair A k) : Type _ := tcUnitSubgroup I

theorem tcUnitSubgroup_normal (I : SchattenIdealPair A k) : (tcUnitSubgroup I).Normal where
  conj_mem x hx g := by
    change I.InTC (((g * x * g⁻¹ : Aˣ) : A) - 1)
    have hconj : ((g * x * g⁻¹ : Aˣ) : A) - 1 =
        (g : A) * ((x : A) - 1) * ((g⁻¹ : Aˣ) : A) := by
      have hR : (g : A) * ((g⁻¹ : Aˣ) : A) = 1 := by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      calc ((g * x * g⁻¹ : Aˣ) : A) - 1
          = (g : A) * (x : A) * ((g⁻¹ : Aˣ) : A) - (g : A) * ((g⁻¹ : Aˣ) : A) := by
              rw [Units.val_mul, Units.val_mul, hR]
        _ = (g : A) * ((x : A) - 1) * ((g⁻¹ : Aˣ) : A) := by noncomm_ring
    rw [hconj]
    exact I.mul_right_TC _ (I.mul_left_TC _ hx)

/-- Axiomatic relative Fredholm determinant system on `tcUnitSubgroup I`:
a multiplicative group homomorphism `det₁ : 1 + I_TC →* C`, invariant under `Aˣ`-conjugation
and satisfying the Sylvester/Weinstein–Aronszajn swap `det₁ (1 + u v) = det₁ (1 + v u)` for
`u, v ∈ I_HS`. -/
structure RelDetSystem (I : SchattenIdealPair A k) (C : Type*) [CommGroup C] where
  det₁ : TCUnit I →* C
  det₁_conj : ∀ (g : Aˣ) (x : TCUnit I),
    det₁ ⟨g * x.1 * g⁻¹, (tcUnitSubgroup_normal I).conj_mem x.1 x.2 g⟩ = det₁ x
  det₁_sylvester : ∀ {u v : A}, I.InHS u → I.InHS v →
    ∀ (x y : TCUnit I), (x.1 : A) = 1 + u * v → (y.1 : A) = 1 + v * u → det₁ x = det₁ y

section CornerLift

private lemma corner_mul_Q {P : A} (hP : P * P = P) (x : CornerRing P hP) :
    (x : CornerRing P hP).val * (1 - P) = 0 := by
  calc x.val * (1 - P) = x.val - x.val * P := by noncomm_ring
    _ = 0 := by rw [x.right_idem, sub_self]

private lemma Q_mul_corner {P : A} (hP : P * P = P) (x : CornerRing P hP) :
    (1 - P) * (x : CornerRing P hP).val = 0 := by
  calc (1 - P) * x.val = x.val - P * x.val := by noncomm_ring
    _ = 0 := by rw [x.left_idem, sub_self]

/-- Canonical group homomorphism `(CornerRing P hP)ˣ →* Aˣ` lifting a corner unit `a` to
`a + (1 - P)`. -/
def cornerLiftHom {P : A} (hP : P * P = P) : (CornerRing P hP)ˣ →* Aˣ where
  toFun a :=
    { val := a.1.val + (1 - P)
      inv := (a⁻¹ : (CornerRing P hP)ˣ).1.val + (1 - P)
      val_inv := by
        have hmul : a.1.val * (a⁻¹ : (CornerRing P hP)ˣ).1.val = P := by
          change (a.1 * (a⁻¹ : (CornerRing P hP)ˣ).1).val = (1 : CornerRing P hP).val
          rw [Units.mul_inv]
        calc (a.1.val + (1 - P)) * ((a⁻¹ : (CornerRing P hP)ˣ).1.val + (1 - P))
            = a.1.val * (a⁻¹ : (CornerRing P hP)ˣ).1.val + a.1.val * (1 - P) +
                (1 - P) * (a⁻¹ : (CornerRing P hP)ˣ).1.val + (1 - P) * (1 - P) := by
                  noncomm_ring
          _ = P + 0 + 0 + (1 - P) := by
                rw [hmul, corner_mul_Q hP a.1, Q_mul_corner hP (a⁻¹ : (CornerRing P hP)ˣ).1,
                  Q_idem_of_idem hP]
          _ = 1 := by abel
      inv_val := by
        have hmul : (a⁻¹ : (CornerRing P hP)ˣ).1.val * a.1.val = P := by
          change ((a⁻¹ : (CornerRing P hP)ˣ).1 * a.1).val = (1 : CornerRing P hP).val
          rw [Units.inv_mul]
        calc ((a⁻¹ : (CornerRing P hP)ˣ).1.val + (1 - P)) * (a.1.val + (1 - P))
            = (a⁻¹ : (CornerRing P hP)ˣ).1.val * a.1.val +
                (a⁻¹ : (CornerRing P hP)ˣ).1.val * (1 - P) +
                (1 - P) * a.1.val + (1 - P) * (1 - P) := by noncomm_ring
          _ = P + 0 + 0 + (1 - P) := by
                rw [hmul, corner_mul_Q hP (a⁻¹ : (CornerRing P hP)ˣ).1, Q_mul_corner hP a.1,
                  Q_idem_of_idem hP]
          _ = 1 := by abel }
  map_one' := by
    ext
    change P + (1 - P) = 1
    abel
  map_mul' a b := by
    ext
    change (a.1.val * b.1.val) + (1 - P) = (a.1.val + (1 - P)) * (b.1.val + (1 - P))
    calc a.1.val * b.1.val + (1 - P)
        = a.1.val * b.1.val + a.1.val * (1 - P) + (1 - P) * b.1.val + (1 - P) * (1 - P) := by
            rw [corner_mul_Q hP a.1, Q_mul_corner hP b.1, Q_idem_of_idem hP]; abel
      _ = (a.1.val + (1 - P)) * (b.1.val + (1 - P)) := by noncomm_ring

@[simp]
lemma cornerLiftHom_val {P : A} (hP : P * P = P) (a : (CornerRing P hP)ˣ) :
    ((cornerLiftHom hP a : Aˣ) : A) = a.1.val + (1 - P) := rfl

lemma cornerLiftHom_sub_one_mem_TC_iff (I : SchattenIdealPair A k) {P : A} (hP : P * P = P)
    (q : (CornerRing P hP)ˣ) :
    I.InTC (((cornerLiftHom hP q : Aˣ) : A) - 1) ↔ I.InTC (q.1.val - P) := by
  have heq : ((cornerLiftHom hP q : Aˣ) : A) - 1 = q.1.val - P := by
    rw [cornerLiftHom_val]
    abel
  rw [heq]

lemma cornerLift_overlap_mem_TC (I : SchattenIdealPair A k) {P : A} (hP : P * P = P)
    {g₁ g₂ : GLRes I hP} (a₁ a₂ a₁₂ : (CornerRing P hP)ˣ)
    (ha₁ : a₁.1.val = P * ((g₁ : Aˣ) : A) * P)
    (ha₂ : a₂.1.val = P * ((g₂ : Aˣ) : A) * P)
    (ha₁₂ : a₁₂.1.val = P * (((g₁ * g₂ : GLRes I hP) : Aˣ) : A) * P) :
    cornerLiftHom hP (a₁⁻¹ * a₁₂ * a₂⁻¹) ∈ tcUnitSubgroup I := by
  change I.InTC (((cornerLiftHom hP (a₁⁻¹ * a₁₂ * a₂⁻¹) : Aˣ) : A) - 1)
  rw [cornerLiftHom_sub_one_mem_TC_iff]
  have hdiff : (a₁⁻¹ * a₁₂ * a₂⁻¹).1.val - P =
      (a₁⁻¹ : (CornerRing P hP)ˣ).1.val * (a₁₂.1.val - a₁.1.val * a₂.1.val) *
        (a₂⁻¹ : (CornerRing P hP)ˣ).1.val := by
    have h1 : (a₁⁻¹ : (CornerRing P hP)ˣ).1.val * a₁.1.val = P := by
      change ((a₁⁻¹ : (CornerRing P hP)ˣ).1 * a₁.1).val = (1 : CornerRing P hP).val
      rw [Units.inv_mul]
    have h2 : a₂.1.val * (a₂⁻¹ : (CornerRing P hP)ˣ).1.val = P := by
      change (a₂.1 * (a₂⁻¹ : (CornerRing P hP)ˣ).1).val = (1 : CornerRing P hP).val
      rw [Units.mul_inv]
    calc (a₁⁻¹ * a₁₂ * a₂⁻¹).1.val - P
        = (a₁⁻¹ : (CornerRing P hP)ˣ).1.val * a₁₂.1.val * (a₂⁻¹ : (CornerRing P hP)ˣ).1.val -
            ((a₁⁻¹ : (CornerRing P hP)ˣ).1.val * a₁.1.val) *
              (a₂.1.val * (a₂⁻¹ : (CornerRing P hP)ˣ).1.val) := by
              rw [h1, h2, hP]; rfl
      _ = (a₁⁻¹ : (CornerRing P hP)ˣ).1.val * (a₁₂.1.val - a₁.1.val * a₂.1.val) *
            (a₂⁻¹ : (CornerRing P hP)ˣ).1.val := by noncomm_ring
  rw [hdiff, ha₁, ha₂, ha₁₂]
  exact I.mul_right_TC _ (I.mul_left_TC _ (glRes_corner_mul_defect I hP g₁ g₂).2)

/-- Big-cell overlap factorization:
`cornerLiftHom hP (a₁⁻¹ * a₁₂ * a₂⁻¹) = 1 + (a₁⁻¹ * (P g₁ Q)) * ((Q g₂ P) * a₂⁻¹)`. -/
theorem cornerLift_overlap_eq (I : SchattenIdealPair A k) {P : A} (hP : P * P = P)
    {g₁ g₂ : GLRes I hP} (a₁ a₂ a₁₂ : (CornerRing P hP)ˣ)
    (ha₁ : a₁.1.val = P * ((g₁ : Aˣ) : A) * P)
    (ha₂ : a₂.1.val = P * ((g₂ : Aˣ) : A) * P)
    (ha₁₂ : a₁₂.1.val = P * (((g₁ * g₂ : GLRes I hP) : Aˣ) : A) * P) :
    ((cornerLiftHom hP (a₁⁻¹ * a₁₂ * a₂⁻¹) : Aˣ) : A) =
      1 + ((a₁⁻¹ : (CornerRing P hP)ˣ).1.val * (P * ((g₁ : Aˣ) : A) * (1 - P))) *
        (((1 - P) * ((g₂ : Aˣ) : A) * P) * (a₂⁻¹ : (CornerRing P hP)ˣ).1.val) := by
  have h1 : (a₁⁻¹ : (CornerRing P hP)ˣ).1.val * a₁.1.val = P := by
    change ((a₁⁻¹ : (CornerRing P hP)ˣ).1 * a₁.1).val = (1 : CornerRing P hP).val
    rw [Units.inv_mul]
  have h2 : a₂.1.val * (a₂⁻¹ : (CornerRing P hP)ˣ).1.val = P := by
    change (a₂.1 * (a₂⁻¹ : (CornerRing P hP)ˣ).1).val = (1 : CornerRing P hP).val
    rw [Units.mul_inv]
  have hmul_val : (a₁⁻¹ * a₁₂ * a₂⁻¹).1.val =
      (a₁⁻¹ : (CornerRing P hP)ˣ).1.val * a₁₂.1.val * (a₂⁻¹ : (CornerRing P hP)ˣ).1.val := rfl
  have hdef := (glRes_corner_mul_defect I hP g₁ g₂).1
  rw [cornerLiftHom_val, hmul_val]
  calc (a₁⁻¹ : (CornerRing P hP)ˣ).1.val * a₁₂.1.val * (a₂⁻¹ : (CornerRing P hP)ˣ).1.val + (1 - P)
      = ((a₁⁻¹ : (CornerRing P hP)ˣ).1.val * a₁.1.val) *
            (a₂.1.val * (a₂⁻¹ : (CornerRing P hP)ˣ).1.val) + (1 - P) +
          (a₁⁻¹ : (CornerRing P hP)ˣ).1.val * (a₁₂.1.val - a₁.1.val * a₂.1.val) *
            (a₂⁻¹ : (CornerRing P hP)ˣ).1.val := by noncomm_ring
    _ = (P + (1 - P)) +
          (a₁⁻¹ : (CornerRing P hP)ˣ).1.val *
            (P * (((g₁ * g₂ : GLRes I hP) : Aˣ) : A) * P -
              (P * ((g₁ : Aˣ) : A) * P) * (P * ((g₂ : Aˣ) : A) * P)) *
            (a₂⁻¹ : (CornerRing P hP)ˣ).1.val := by
          rw [h1, h2, hP, ha₁, ha₂, ha₁₂]
    _ = 1 + ((a₁⁻¹ : (CornerRing P hP)ˣ).1.val * (P * ((g₁ : Aˣ) : A) * (1 - P))) *
          (((1 - P) * ((g₂ : Aˣ) : A) * P) * (a₂⁻¹ : (CornerRing P hP)ˣ).1.val) := by
          rw [hdef]; noncomm_ring

/-- Big-cell multiplicative group 2-cocycle on `GL_res` via `RelDetSystem`:
`c(g₁, g₂) = det₁ (a₁⁻¹ * a₁₂ * a₂⁻¹ + (1 - P)) = det₁ (1 + a₁⁻¹ (P g₁ Q)(Q g₂ P) a₂⁻¹)`. -/
def glResDetCocycle (I : SchattenIdealPair A k) {P : A} (hP : P * P = P)
    {C : Type*} [CommGroup C] (D : RelDetSystem I C)
    {g₁ g₂ : GLRes I hP} (a₁ a₂ a₁₂ : (CornerRing P hP)ˣ)
    (ha₁ : a₁.1.val = P * ((g₁ : Aˣ) : A) * P)
    (ha₂ : a₂.1.val = P * ((g₂ : Aˣ) : A) * P)
    (ha₁₂ : a₁₂.1.val = P * (((g₁ * g₂ : GLRes I hP) : Aˣ) : A) * P) : C :=
  D.det₁ ⟨cornerLiftHom hP (a₁⁻¹ * a₁₂ * a₂⁻¹),
    cornerLift_overlap_mem_TC I hP a₁ a₂ a₁₂ ha₁ ha₂ ha₁₂⟩

theorem glResDetCocycle_one_left (I : SchattenIdealPair A k) {P : A} (hP : P * P = P)
    {C : Type*} [CommGroup C] (D : RelDetSystem I C)
    {g : GLRes I hP} (a₁ a₂ a₁₂ : (CornerRing P hP)ˣ)
    (ha₁ : a₁.1.val = P * (((1 : GLRes I hP) : Aˣ) : A) * P)
    (ha₂ : a₂.1.val = P * ((g : Aˣ) : A) * P)
    (ha₁₂ : a₁₂.1.val = P * (((1 * g : GLRes I hP) : Aˣ) : A) * P) :
    glResDetCocycle I hP D a₁ a₂ a₁₂ ha₁ ha₂ ha₁₂ = 1 := by
  have ha1_eq : a₁ = 1 := by
    ext
    rw [ha₁]
    simp only [GLRes.coe_one, Units.val_one, mul_one]
    exact hP
  have ha12_eq : a₁₂ = a₂ := by
    ext
    rw [ha₁₂, ha₂, one_mul]
  have hunit : cornerLiftHom hP (a₁⁻¹ * a₁₂ * a₂⁻¹) = 1 := by
    rw [ha1_eq, ha12_eq, inv_one, one_mul, mul_inv_cancel, map_one]
  dsimp [glResDetCocycle]
  have hsub : (⟨cornerLiftHom hP (a₁⁻¹ * a₁₂ * a₂⁻¹),
      cornerLift_overlap_mem_TC I hP a₁ a₂ a₁₂ ha₁ ha₂ ha₁₂⟩ : TCUnit I) = 1 :=
    Subtype.ext (by simpa using hunit)
  rw [hsub, D.det₁.map_one]

theorem glResDetCocycle_one_right (I : SchattenIdealPair A k) {P : A} (hP : P * P = P)
    {C : Type*} [CommGroup C] (D : RelDetSystem I C)
    {g : GLRes I hP} (a₁ a₂ a₁₂ : (CornerRing P hP)ˣ)
    (ha₁ : a₁.1.val = P * ((g : Aˣ) : A) * P)
    (ha₂ : a₂.1.val = P * (((1 : GLRes I hP) : Aˣ) : A) * P)
    (ha₁₂ : a₁₂.1.val = P * (((g * 1 : GLRes I hP) : Aˣ) : A) * P) :
    glResDetCocycle I hP D a₁ a₂ a₁₂ ha₁ ha₂ ha₁₂ = 1 := by
  have ha2_eq : a₂ = 1 := by
    ext
    rw [ha₂]
    simp only [GLRes.coe_one, Units.val_one, mul_one]
    exact hP
  have ha12_eq : a₁₂ = a₁ := by
    ext
    rw [ha₁₂, ha₁, mul_one]
  have hunit : cornerLiftHom hP (a₁⁻¹ * a₁₂ * a₂⁻¹) = 1 := by
    rw [ha2_eq, ha12_eq, inv_one, mul_one, inv_mul_cancel, map_one]
  dsimp [glResDetCocycle]
  have hsub : (⟨cornerLiftHom hP (a₁⁻¹ * a₁₂ * a₂⁻¹),
      cornerLift_overlap_mem_TC I hP a₁ a₂ a₁₂ ha₁ ha₂ ha₁₂⟩ : TCUnit I) = 1 :=
    Subtype.ext (by simpa using hunit)
  rw [hsub, D.det₁.map_one]

/-- **Big-Cell Multiplicative Group 2-Cocycle Identity**:
whenever `g₁, g₂, g₃, g₁ * g₂, g₂ * g₃` and `g₁ * g₂ * g₃` have invertible `P`-corners
`a₁, a₂, a₃, a₁₂, a₂₃, a₁₂₃`,
`c(g₁, g₂) * c(g₁ * g₂, g₃) = c(g₁, g₂ * g₃) * c(g₂, g₃)`. -/
theorem glResDetCocycle_two_cocycle (I : SchattenIdealPair A k) {P : A} (hP : P * P = P)
    {C : Type*} [CommGroup C] (D : RelDetSystem I C)
    {g₁ g₂ g₃ : GLRes I hP}
    (a₁ a₂ a₃ a₁₂ a₂₃ a₁₂₃ : (CornerRing P hP)ˣ)
    (ha₁ : a₁.1.val = P * ((g₁ : Aˣ) : A) * P)
    (ha₂ : a₂.1.val = P * ((g₂ : Aˣ) : A) * P)
    (ha₃ : a₃.1.val = P * ((g₃ : Aˣ) : A) * P)
    (ha₁₂ : a₁₂.1.val = P * (((g₁ * g₂ : GLRes I hP) : Aˣ) : A) * P)
    (ha₂₃ : a₂₃.1.val = P * (((g₂ * g₃ : GLRes I hP) : Aˣ) : A) * P)
    (ha₁₂₃ : a₁₂₃.1.val = P * (((g₁ * g₂ * g₃ : GLRes I hP) : Aˣ) : A) * P) :
    glResDetCocycle I hP D a₁ a₂ a₁₂ ha₁ ha₂ ha₁₂ *
      glResDetCocycle I hP D a₁₂ a₃ a₁₂₃ ha₁₂ ha₃ ha₁₂₃ =
    glResDetCocycle I hP D a₁ a₂₃ a₁₂₃ ha₁ ha₂₃
      (by simpa [mul_assoc] using ha₁₂₃) *
      glResDetCocycle I hP D a₂ a₃ a₂₃ ha₂ ha₃ ha₂₃ := by
  let x₁ : TCUnit I := ⟨cornerLiftHom hP (a₁⁻¹ * a₁₂ * a₂⁻¹),
    cornerLift_overlap_mem_TC I hP a₁ a₂ a₁₂ ha₁ ha₂ ha₁₂⟩
  let x₂ : TCUnit I := ⟨cornerLiftHom hP (a₁₂⁻¹ * a₁₂₃ * a₃⁻¹),
    cornerLift_overlap_mem_TC I hP a₁₂ a₃ a₁₂₃ ha₁₂ ha₃ ha₁₂₃⟩
  let y₁ : TCUnit I := ⟨cornerLiftHom hP (a₁⁻¹ * a₁₂₃ * a₂₃⁻¹),
    cornerLift_overlap_mem_TC I hP a₁ a₂₃ a₁₂₃ ha₁ ha₂₃ (by simpa [mul_assoc] using ha₁₂₃)⟩
  let y₂ : TCUnit I := ⟨cornerLiftHom hP (a₂⁻¹ * a₂₃ * a₃⁻¹),
    cornerLift_overlap_mem_TC I hP a₂ a₃ a₂₃ ha₂ ha₃ ha₂₃⟩
  let x₂c : TCUnit I :=
    ⟨cornerLiftHom hP a₂ * x₂.1 * (cornerLiftHom hP a₂)⁻¹,
      (tcUnitSubgroup_normal I).conj_mem x₂.1 x₂.2 (cornerLiftHom hP a₂)⟩
  let y₂c : TCUnit I :=
    ⟨cornerLiftHom hP a₂ * y₂.1 * (cornerLiftHom hP a₂)⁻¹,
      (tcUnitSubgroup_normal I).conj_mem y₂.1 y₂.2 (cornerLiftHom hP a₂)⟩
  have hx₂_conj : D.det₁ x₂ = D.det₁ x₂c := (D.det₁_conj (cornerLiftHom hP a₂) x₂).symm
  have hy₂_conj : D.det₁ y₂ = D.det₁ y₂c := (D.det₁_conj (cornerLiftHom hP a₂) y₂).symm
  have hprod_eq : x₁ * x₂c = y₁ * y₂c := by
    ext1
    change x₁.1 * (cornerLiftHom hP a₂ * x₂.1 * (cornerLiftHom hP a₂)⁻¹) =
      y₁.1 * (cornerLiftHom hP a₂ * y₂.1 * (cornerLiftHom hP a₂)⁻¹)
    dsimp only [x₁, x₂, y₁, y₂]
    simp only [← map_inv, ← map_mul]
    congr 1
    group
  change D.det₁ x₁ * D.det₁ x₂ = D.det₁ y₁ * D.det₁ y₂
  rw [hx₂_conj, hy₂_conj, ← D.det₁.map_mul, ← D.det₁.map_mul, hprod_eq]

end CornerLift

end RelativeDeterminantAndBigCellCocycle

section SegalWilsonCentralExtension

variable {A k : Type*} [Ring A] [AddCommGroup k]

/-- Segal–Wilson index-0 pair `(g, q)` where `g ∈ GL_res(A, P, I_HS)` and `q ∈ (P A P)ˣ`
approximates the corner compression `P g P` modulo the trace-class ideal `I_TC`. -/
@[ext]
structure GLResZeroPair (I : SchattenIdealPair A k) {P : A} (hP : P * P = P) where
  g : GLRes I hP
  q : (CornerRing P hP)ˣ
  mem_tc : I.InTC (P * ((g : Aˣ) : A) * P - q.1.val)

theorem glResZero_mul_mem_TC (I : SchattenIdealPair A k) {P : A} (hP : P * P = P)
    (x y : GLResZeroPair I hP) :
    I.InTC (P * (((x.g * y.g : GLRes I hP) : Aˣ) : A) * P - (x.q * y.q).1.val) := by
  have hsplit : P * (((x.g * y.g : GLRes I hP) : Aˣ) : A) * P - (x.q * y.q).1.val =
      (P * (((x.g * y.g : GLRes I hP) : Aˣ) : A) * P -
        (P * ((x.g : Aˣ) : A) * P) * (P * ((y.g : Aˣ) : A) * P)) +
      (P * ((x.g : Aˣ) : A) * P - x.q.1.val) * (P * ((y.g : Aˣ) : A) * P) +
      x.q.1.val * (P * ((y.g : Aˣ) : A) * P - y.q.1.val) := by
    have hmul : (x.q * y.q).1.val = x.q.1.val * y.q.1.val := rfl
    rw [hmul]
    noncomm_ring
  rw [hsplit]
  exact I.add_TC
    (I.add_TC (glRes_corner_mul_defect I hP x.g y.g).2
      (I.mul_right_TC _ x.mem_tc))
    (I.mul_left_TC _ y.mem_tc)

theorem glResZero_inv_mem_TC (I : SchattenIdealPair A k) {P : A} (hP : P * P = P)
    (x : GLResZeroPair I hP) :
    I.InTC (P * (((x.g⁻¹ : GLRes I hP) : Aˣ) : A) * P - (x.q⁻¹ : (CornerRing P hP)ˣ).1.val) := by
  have hdef : I.InTC (P - (P * (((x.g⁻¹ : GLRes I hP) : Aˣ) : A) * P) * (P * ((x.g : Aˣ) : A) * P)) := by
    have h1 : P * (((x.g⁻¹ * x.g : GLRes I hP) : Aˣ) : A) * P = P := by
      rw [inv_mul_cancel, GLRes.coe_one, Units.val_one, mul_one]
      exact hP
    have htc := (glRes_corner_mul_defect I hP x.g⁻¹ x.g).2
    rwa [h1] at htc
  have hqq : x.q.1.val * (x.q⁻¹ : (CornerRing P hP)ˣ).1.val = P := by
    change (x.q.1 * (x.q⁻¹ : (CornerRing P hP)ˣ).1).val = (1 : CornerRing P hP).val
    rw [Units.mul_inv]
  have hPqi : P * (x.q⁻¹ : (CornerRing P hP)ˣ).1.val = (x.q⁻¹ : (CornerRing P hP)ˣ).1.val :=
    (x.q⁻¹ : (CornerRing P hP)ˣ).1.left_idem
  have hPP : (P * (((x.g⁻¹ : GLRes I hP) : Aˣ) : A) * P) * P =
      P * (((x.g⁻¹ : GLRes I hP) : Aˣ) : A) * P := by
    rw [mul_assoc, hP]
  have hsplit : P * (((x.g⁻¹ : GLRes I hP) : Aˣ) : A) * P -
      (x.q⁻¹ : (CornerRing P hP)ˣ).1.val =
      ((P * (((x.g⁻¹ : GLRes I hP) : Aˣ) : A) * P) * (x.q.1.val - P * ((x.g : Aˣ) : A) * P) -
        (P - (P * (((x.g⁻¹ : GLRes I hP) : Aˣ) : A) * P) * (P * ((x.g : Aˣ) : A) * P))) *
      (x.q⁻¹ : (CornerRing P hP)ˣ).1.val := by
    calc P * (((x.g⁻¹ : GLRes I hP) : Aˣ) : A) * P - (x.q⁻¹ : (CornerRing P hP)ˣ).1.val
        = (P * (((x.g⁻¹ : GLRes I hP) : Aˣ) : A) * P) * P -
            P * (x.q⁻¹ : (CornerRing P hP)ˣ).1.val := by rw [hPP, hPqi]
      _ = (P * (((x.g⁻¹ : GLRes I hP) : Aˣ) : A) * P) *
              (x.q.1.val * (x.q⁻¹ : (CornerRing P hP)ˣ).1.val) -
            P * (x.q⁻¹ : (CornerRing P hP)ˣ).1.val := by rw [hqq]
      _ = ((P * (((x.g⁻¹ : GLRes I hP) : Aˣ) : A) * P) * (x.q.1.val - P * ((x.g : Aˣ) : A) * P) -
            (P - (P * (((x.g⁻¹ : GLRes I hP) : Aˣ) : A) * P) * (P * ((x.g : Aˣ) : A) * P))) *
            (x.q⁻¹ : (CornerRing P hP)ˣ).1.val := by noncomm_ring
  have hneg : I.InTC (x.q.1.val - P * ((x.g : Aˣ) : A) * P) := by
    have heq : x.q.1.val - P * ((x.g : Aˣ) : A) * P = -(P * ((x.g : Aˣ) : A) * P - x.q.1.val) := by
      noncomm_ring
    rw [heq]
    exact I.neg_TC x.mem_tc
  rw [hsplit]
  exact I.mul_right_TC _
    (InfoGeometry.OperatorAlgebra.RestrictedGlCentralExtension.sub_TC I
      (I.mul_left_TC _ hneg) hdef)

instance instGroupGLResZeroPair (I : SchattenIdealPair A k) {P : A} (hP : P * P = P) :
    Group (GLResZeroPair I hP) where
  one := ⟨1, 1, by
    change I.InTC (P * 1 * P - P)
    rw [mul_one, hP, sub_self]
    exact I.zero_TC⟩
  mul x y := ⟨x.g * y.g, x.q * y.q, glResZero_mul_mem_TC I hP x y⟩
  inv x := ⟨x.g⁻¹, x.q⁻¹, glResZero_inv_mem_TC I hP x⟩
  mul_assoc x y z := by
    apply GLResZeroPair.ext
    · exact mul_assoc x.g y.g z.g
    · exact mul_assoc x.q y.q z.q
  one_mul x := by
    apply GLResZeroPair.ext
    · exact one_mul x.g
    · exact one_mul x.q
  mul_one x := by
    apply GLResZeroPair.ext
    · exact mul_one x.g
    · exact mul_one x.q
  inv_mul_cancel x := by
    apply GLResZeroPair.ext
    · exact inv_mul_cancel x.g
    · exact inv_mul_cancel x.q

@[simp]
lemma glResZeroPair_one_g (I : SchattenIdealPair A k) {P : A} (hP : P * P = P) :
    (1 : GLResZeroPair I hP).g = 1 := rfl

@[simp]
lemma glResZeroPair_one_q (I : SchattenIdealPair A k) {P : A} (hP : P * P = P) :
    (1 : GLResZeroPair I hP).q = 1 := rfl

@[simp]
lemma glResZeroPair_mul_g (I : SchattenIdealPair A k) {P : A} (hP : P * P = P)
    (x y : GLResZeroPair I hP) : ((x * y : GLResZeroPair I hP).g : GLRes I hP) = x.g * y.g := rfl

@[simp]
lemma glResZeroPair_mul_q (I : SchattenIdealPair A k) {P : A} (hP : P * P = P)
    (x y : GLResZeroPair I hP) :
    ((x * y : GLResZeroPair I hP).q : (CornerRing P hP)ˣ) = x.q * y.q := rfl

@[simp]
lemma glResZeroPair_inv_g (I : SchattenIdealPair A k) {P : A} (hP : P * P = P)
    (x : GLResZeroPair I hP) : ((x⁻¹ : GLResZeroPair I hP).g : GLRes I hP) = x.g⁻¹ := rfl

@[simp]
lemma glResZeroPair_inv_q (I : SchattenIdealPair A k) {P : A} (hP : P * P = P)
    (x : GLResZeroPair I hP) :
    ((x⁻¹ : GLResZeroPair I hP).q : (CornerRing P hP)ˣ) = x.q⁻¹ := rfl

/-- Projection `GLResZeroPair →* GLRes` forgetting the trace-class corner approximation `q`. -/
def glResZeroPairToGLRes (I : SchattenIdealPair A k) {P : A} (hP : P * P = P) :
    GLResZeroPair I hP →* GLRes I hP where
  toFun x := x.g
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Index-0 restricted general linear group `GL_res^0(A, P, I_HS)` as the image of
`GLResZeroPair` inside `GLRes`. -/
def glResZeroSubgroup (I : SchattenIdealPair A k) {P : A} (hP : P * P = P) :
    Subgroup (GLRes I hP) :=
  (glResZeroPairToGLRes I hP).range

/-- Carrier type for `GL_res^0(A, P, I_HS)`. -/
abbrev GLResZero (I : SchattenIdealPair A k) {P : A} (hP : P * P = P) : Type _ :=
  glResZeroSubgroup I hP

/-- Normal subgroup of `GLResZeroPair I hP × C` generated by `((1, q), det₁ (q + (1 - P)))`
for `q ∈ (CornerRing P hP)ˣ` with `q - P ∈ I_TC`, defining the Segal–Wilson determinant bundle. -/
def segalWilsonNormalSubgroup (I : SchattenIdealPair A k) {P : A} (hP : P * P = P)
    {C : Type*} [CommGroup C] (D : RelDetSystem I C) :
    Subgroup (GLResZeroPair I hP × C) where
  carrier := {p | p.1.g = 1 ∧ ∃ hq : cornerLiftHom hP p.1.q ∈ tcUnitSubgroup I,
    p.2 = D.det₁ ⟨cornerLiftHom hP p.1.q, hq⟩}
  one_mem' := by
    have h1 : cornerLiftHom hP (1 : GLResZeroPair I hP × C).1.q ∈ tcUnitSubgroup I := by
      simp only [Prod.fst_one, glResZeroPair_one_q, map_one]
      exact (tcUnitSubgroup I).one_mem
    refine ⟨rfl, h1, ?_⟩
    have hsub : (⟨cornerLiftHom hP (1 : GLResZeroPair I hP × C).1.q, h1⟩ : TCUnit I) = 1 := by
      ext
      simp only [Prod.fst_one, glResZeroPair_one_q, map_one]
      rfl
    rw [hsub, D.det₁.map_one]
    rfl
  mul_mem' {u v} hu hv := by
    rcases hu with ⟨hu_g, hu_tc, hu_c⟩
    rcases hv with ⟨hv_g, hv_tc, hv_c⟩
    have huv_tc : cornerLiftHom hP (u * v).1.q ∈ tcUnitSubgroup I := by
      simp only [Prod.fst_mul, glResZeroPair_mul_q, map_mul]
      exact (tcUnitSubgroup I).mul_mem hu_tc hv_tc
    refine ⟨by simp [hu_g, hv_g], huv_tc, ?_⟩
    have hsub : (⟨cornerLiftHom hP (u * v).1.q, huv_tc⟩ : TCUnit I) =
        ⟨cornerLiftHom hP u.1.q, hu_tc⟩ * ⟨cornerLiftHom hP v.1.q, hv_tc⟩ := by
      ext
      simp only [Prod.fst_mul, glResZeroPair_mul_q, map_mul]
      rfl
    rw [Prod.snd_mul, hu_c, hv_c, hsub, D.det₁.map_mul]
  inv_mem' {u} hu := by
    rcases hu with ⟨hu_g, hu_tc, hu_c⟩
    have hinv_tc : cornerLiftHom hP u⁻¹.1.q ∈ tcUnitSubgroup I := by
      simp only [Prod.fst_inv, glResZeroPair_inv_q, map_inv]
      exact (tcUnitSubgroup I).inv_mem hu_tc
    refine ⟨by simp [hu_g], hinv_tc, ?_⟩
    have hsub : (⟨cornerLiftHom hP u⁻¹.1.q, hinv_tc⟩ : TCUnit I) =
        (⟨cornerLiftHom hP u.1.q, hu_tc⟩ : TCUnit I)⁻¹ := by
      ext
      simp only [Prod.fst_inv, glResZeroPair_inv_q, map_inv]
      rfl
    rw [Prod.snd_inv, hu_c, hsub, D.det₁.map_inv]

instance segalWilsonNormalSubgroup_normal (I : SchattenIdealPair A k) {P : A} (hP : P * P = P)
    {C : Type*} [CommGroup C] (D : RelDetSystem I C) :
    (segalWilsonNormalSubgroup I hP D).Normal where
  conj_mem n hn x := by
    rcases hn with ⟨hn_g, hn_tc, hn_c⟩
    have hq_tc : cornerLiftHom hP (x * n * x⁻¹).1.q ∈ tcUnitSubgroup I := by
      simp only [Prod.fst_mul, Prod.fst_inv, glResZeroPair_mul_q, glResZeroPair_inv_q,
        map_mul, map_inv]
      exact (tcUnitSubgroup_normal I).conj_mem _ hn_tc (cornerLiftHom hP x.1.q)
    refine ⟨by simp [hn_g], hq_tc, ?_⟩
    have hconj_eq : (⟨cornerLiftHom hP (x * n * x⁻¹).1.q, hq_tc⟩ : TCUnit I) =
        ⟨cornerLiftHom hP x.1.q * cornerLiftHom hP n.1.q * (cornerLiftHom hP x.1.q)⁻¹,
          (tcUnitSubgroup_normal I).conj_mem _ hn_tc (cornerLiftHom hP x.1.q)⟩ := by
      ext
      simp only [Prod.fst_mul, Prod.fst_inv, glResZeroPair_mul_q, glResZeroPair_inv_q,
        map_mul, map_inv]
    calc (x * n * x⁻¹).2
        = x.2 * n.2 * x.2⁻¹ := rfl
      _ = n.2 := by rw [mul_right_comm, mul_inv_cancel, one_mul]
      _ = D.det₁ ⟨cornerLiftHom hP n.1.q, hn_tc⟩ := hn_c
      _ = D.det₁ ⟨cornerLiftHom hP x.1.q * cornerLiftHom hP n.1.q * (cornerLiftHom hP x.1.q)⁻¹,
            (tcUnitSubgroup_normal I).conj_mem _ hn_tc (cornerLiftHom hP x.1.q)⟩ :=
          (D.det₁_conj (cornerLiftHom hP x.1.q) ⟨cornerLiftHom hP n.1.q, hn_tc⟩).symm
      _ = D.det₁ ⟨cornerLiftHom hP (x * n * x⁻¹).1.q, hq_tc⟩ := by
          rw [hconj_eq]

/-- **Segal–Wilson Determinant Central Extension** on the full index-0 group `GL_res^0`
without big-cell restriction:
`(GLResZeroPair I hP × C) ⧸ segalWilsonNormalSubgroup I hP D`, carrying a canonical `Group`
instance and short exact sequence `1 → C → GLResCentralExt → GLResZero → 1`. -/
abbrev GLResCentralExt (I : SchattenIdealPair A k) {P : A} (hP : P * P = P)
    {C : Type*} [CommGroup C] (D : RelDetSystem I C) : Type _ :=
  (GLResZeroPair I hP × C) ⧸ segalWilsonNormalSubgroup I hP D

/-- Central inclusion `C →* GLResCentralExt`. -/
def glResCentralIncl (I : SchattenIdealPair A k) {P : A} (hP : P * P = P)
    {C : Type*} [CommGroup C] (D : RelDetSystem I C) :
    C →* GLResCentralExt I hP D where
  toFun c := QuotientGroup.mk (1, c)
  map_one' := by
    change QuotientGroup.mk (1 : GLResZeroPair I hP × C) = (1 : GLResCentralExt I hP D)
    rw [QuotientGroup.eq_one_iff]
    exact (segalWilsonNormalSubgroup I hP D).one_mem
  map_mul' c₁ c₂ := by
    change QuotientGroup.mk ((1 : GLResZeroPair I hP), c₁ * c₂) =
      QuotientGroup.mk ((1 : GLResZeroPair I hP), c₁) *
        QuotientGroup.mk ((1 : GLResZeroPair I hP), c₂)
    rw [← QuotientGroup.mk_mul]
    congr 1
    ext <;> simp

theorem glResCentralIncl_injective (I : SchattenIdealPair A k) {P : A} (hP : P * P = P)
    {C : Type*} [CommGroup C] (D : RelDetSystem I C) :
    Function.Injective (glResCentralIncl I hP D) := by
  rw [injective_iff_map_eq_one]
  intro c hc
  change QuotientGroup.mk ((1 : GLResZeroPair I hP), c) = (1 : GLResCentralExt I hP D) at hc
  rw [QuotientGroup.eq_one_iff] at hc
  rcases hc with ⟨_, htc, hc_eq⟩
  have h1 : (⟨cornerLiftHom hP (1 : GLResZeroPair I hP).q, htc⟩ : TCUnit I) = 1 := by
    ext
    simp
  calc c = D.det₁ ⟨cornerLiftHom hP (1 : GLResZeroPair I hP).q, htc⟩ := hc_eq
    _ = D.det₁ 1 := by rw [h1]
    _ = 1 := D.det₁.map_one

theorem glResCentralIncl_central (I : SchattenIdealPair A k) {P : A} (hP : P * P = P)
    {C : Type*} [CommGroup C] (D : RelDetSystem I C) (c : C) (x : GLResCentralExt I hP D) :
    glResCentralIncl I hP D c * x = x * glResCentralIncl I hP D c := by
  obtain ⟨⟨p, c'⟩, rfl⟩ := QuotientGroup.mk_surjective x
  change QuotientGroup.mk ((1 : GLResZeroPair I hP), c) * QuotientGroup.mk (p, c') =
    QuotientGroup.mk (p, c') * QuotientGroup.mk ((1 : GLResZeroPair I hP), c)
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
  congr 1
  ext <;> simp [mul_comm]

private def glResCentralProjPair (I : SchattenIdealPair A k) {P : A} (hP : P * P = P)
    (C : Type*) [CommGroup C] :
    GLResZeroPair I hP × C →* GLResZero I hP where
  toFun p := ⟨p.1.g, ⟨p.1, rfl⟩⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Surjective projection `GLResCentralExt →* GLResZero`. -/
def glResCentralProj (I : SchattenIdealPair A k) {P : A} (hP : P * P = P)
    {C : Type*} [CommGroup C] (D : RelDetSystem I C) :
    GLResCentralExt I hP D →* GLResZero I hP :=
  QuotientGroup.lift (segalWilsonNormalSubgroup I hP D) (glResCentralProjPair I hP C)
    (fun ⟨p, _c⟩ hp => by
      rcases hp with ⟨hp_g, _⟩
      change (⟨p.g, ⟨p, rfl⟩⟩ : GLResZero I hP) = 1
      ext1
      exact hp_g)

theorem glResCentralProj_surjective (I : SchattenIdealPair A k) {P : A} (hP : P * P = P)
    {C : Type*} [CommGroup C] (D : RelDetSystem I C) :
    Function.Surjective (glResCentralProj I hP D) := by
  rintro ⟨g, p, hp⟩
  refine ⟨QuotientGroup.mk (p, (1 : C)), ?_⟩
  change glResCentralProjPair I hP C (p, (1 : C)) = ⟨g, ⟨p, hp⟩⟩
  ext1
  exact hp

/-- Exactness of `1 → C → GLResCentralExt → GLResZero → 1`:
`ker glResCentralProj = range glResCentralIncl`. -/
theorem glResCentral_exact (I : SchattenIdealPair A k) {P : A} (hP : P * P = P)
    {C : Type*} [CommGroup C] (D : RelDetSystem I C) (x : GLResCentralExt I hP D) :
    glResCentralProj I hP D x = 1 ↔ ∃ c : C, glResCentralIncl I hP D c = x := by
  constructor
  · intro hx
    obtain ⟨⟨p, c⟩, rfl⟩ := QuotientGroup.mk_surjective x
    change glResCentralProjPair I hP C (p, c) = 1 at hx
    have hg : p.g = 1 := congrArg Subtype.val hx
    have hq_tc : cornerLiftHom hP p.q ∈ tcUnitSubgroup I := by
      change I.InTC (((cornerLiftHom hP p.q : Aˣ) : A) - 1)
      rw [cornerLiftHom_sub_one_mem_TC_iff]
      have hpmem := p.mem_tc
      rw [hg, GLRes.coe_one, Units.val_one, mul_one, hP] at hpmem
      have heq : p.q.1.val - P = -(P - p.q.1.val) := by noncomm_ring
      rw [heq]
      exact I.neg_TC hpmem
    let d : C := D.det₁ ⟨cornerLiftHom hP p.q, hq_tc⟩
    refine ⟨c * d⁻¹, ?_⟩
    symm
    change QuotientGroup.mk (p, c) = QuotientGroup.mk ((1 : GLResZeroPair I hP), c * d⁻¹)
    rw [QuotientGroup.eq]
    have hinv_eq : (p, c)⁻¹ * ((1 : GLResZeroPair I hP), c * d⁻¹) = (p⁻¹, d⁻¹) := by
      rw [Prod.inv_mk, Prod.mk_mul_mk, mul_one, inv_mul_cancel_left]
    rw [hinv_eq]
    have hpinv_tc : cornerLiftHom hP p⁻¹.q ∈ tcUnitSubgroup I := by
      simp only [glResZeroPair_inv_q, map_inv]
      exact (tcUnitSubgroup I).inv_mem hq_tc
    refine ⟨by simp [hg], hpinv_tc, ?_⟩
    have hsub : (⟨cornerLiftHom hP p⁻¹.q, hpinv_tc⟩ : TCUnit I) =
        (⟨cornerLiftHom hP p.q, hq_tc⟩ : TCUnit I)⁻¹ := by
      ext
      simp only [glResZeroPair_inv_q, map_inv]
      rfl
    change d⁻¹ = D.det₁ ⟨cornerLiftHom hP p⁻¹.q, hpinv_tc⟩
    rw [hsub, D.det₁.map_inv]
  · rintro ⟨c, rfl⟩
    change glResCentralProjPair I hP C ((1 : GLResZeroPair I hP), c) = 1
    rfl

/-- Canonical big-cell section `s(g, a) := [(g, a, 1)]` into `GLResCentralExt`. -/
def glResBigCellSection (I : SchattenIdealPair A k) {P : A} (hP : P * P = P)
    {C : Type*} [CommGroup C] (D : RelDetSystem I C)
    (g : GLRes I hP) (a : (CornerRing P hP)ˣ)
    (ha : a.1.val = P * ((g : Aˣ) : A) * P) : GLResCentralExt I hP D :=
  QuotientGroup.mk (⟨g, a, by rw [ha, sub_self]; exact I.zero_TC⟩, (1 : C))

/-- The big-cell section multiplies precisely by `glResDetCocycle` inside `GLResCentralExt`:
`s(g₁, a₁) * s(g₂, a₂) = glResCentralIncl (glResDetCocycle ...) * s(g₁ * g₂, a₁₂)`. -/
theorem glResBigCellSection_mul (I : SchattenIdealPair A k) {P : A} (hP : P * P = P)
    {C : Type*} [CommGroup C] (D : RelDetSystem I C)
    {g₁ g₂ : GLRes I hP} (a₁ a₂ a₁₂ : (CornerRing P hP)ˣ)
    (ha₁ : a₁.1.val = P * ((g₁ : Aˣ) : A) * P)
    (ha₂ : a₂.1.val = P * ((g₂ : Aˣ) : A) * P)
    (ha₁₂ : a₁₂.1.val = P * (((g₁ * g₂ : GLRes I hP) : Aˣ) : A) * P) :
    glResBigCellSection I hP D g₁ a₁ ha₁ * glResBigCellSection I hP D g₂ a₂ ha₂ =
      glResCentralIncl I hP D (glResDetCocycle I hP D a₁ a₂ a₁₂ ha₁ ha₂ ha₁₂) *
        glResBigCellSection I hP D (g₁ * g₂) a₁₂ ha₁₂ := by
  let p₁ : GLResZeroPair I hP := ⟨g₁, a₁, by rw [ha₁, sub_self]; exact I.zero_TC⟩
  let p₂ : GLResZeroPair I hP := ⟨g₂, a₂, by rw [ha₂, sub_self]; exact I.zero_TC⟩
  let p₁₂ : GLResZeroPair I hP := ⟨g₁ * g₂, a₁₂, by rw [ha₁₂, sub_self]; exact I.zero_TC⟩
  let d : C := glResDetCocycle I hP D a₁ a₂ a₁₂ ha₁ ha₂ ha₁₂
  change QuotientGroup.mk (p₁, (1 : C)) * QuotientGroup.mk (p₂, (1 : C)) =
    QuotientGroup.mk ((1 : GLResZeroPair I hP), d) * QuotientGroup.mk (p₁₂, (1 : C))
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
  have hprod : ((p₁, (1 : C)) * (p₂, (1 : C)))⁻¹ * (((1 : GLResZeroPair I hP), d) * (p₁₂, (1 : C))) =
      ((⟨1, a₂⁻¹ * a₁⁻¹ * a₁₂, by
        have hp_inv := ((p₁ * p₂)⁻¹ * p₁₂).mem_tc
        simpa [p₁, p₂, p₁₂, mul_assoc] using hp_inv⟩ : GLResZeroPair I hP), d) := by
    apply Prod.ext
    · apply GLResZeroPair.ext
      · change (p₁.g * p₂.g)⁻¹ * (1 * p₁₂.g) = 1
        simp [p₁, p₂, p₁₂]
      · change (p₁.q * p₂.q)⁻¹ * (1 * p₁₂.q) = a₂⁻¹ * a₁⁻¹ * a₁₂
        simp [p₁, p₂, p₁₂, mul_inv_rev, mul_assoc]
    · change ((1 : C) * (1 : C))⁻¹ * (d * (1 : C)) = d
      simp
  rw [hprod]
  have htc_left : cornerLiftHom hP (a₁⁻¹ * a₁₂ * a₂⁻¹) ∈ tcUnitSubgroup I :=
    cornerLift_overlap_mem_TC I hP a₁ a₂ a₁₂ ha₁ ha₂ ha₁₂
  have htc_right : cornerLiftHom hP (a₂⁻¹ * a₁⁻¹ * a₁₂) ∈ tcUnitSubgroup I := by
    have heq : cornerLiftHom hP (a₂⁻¹ * a₁⁻¹ * a₁₂) =
        (cornerLiftHom hP a₂)⁻¹ * cornerLiftHom hP (a₁⁻¹ * a₁₂ * a₂⁻¹) *
          ((cornerLiftHom hP a₂)⁻¹)⁻¹ := by
      simp only [inv_inv, ← map_inv, ← map_mul]
      congr 1
      group
    rw [heq]
    exact (tcUnitSubgroup_normal I).conj_mem _ htc_left (cornerLiftHom hP a₂)⁻¹
  refine ⟨rfl, htc_right, ?_⟩
  have hconj_unit :
      (⟨cornerLiftHom hP (a₂⁻¹ * a₁⁻¹ * a₁₂), htc_right⟩ : TCUnit I) =
        ⟨(cornerLiftHom hP a₂)⁻¹ * cornerLiftHom hP (a₁⁻¹ * a₁₂ * a₂⁻¹) *
            ((cornerLiftHom hP a₂)⁻¹)⁻¹,
          (tcUnitSubgroup_normal I).conj_mem _ htc_left (cornerLiftHom hP a₂)⁻¹⟩ := by
    ext
    simp only [inv_inv, ← map_inv, ← map_mul]
    congr 1
    group
  dsimp [d, glResDetCocycle]
  rw [hconj_unit]
  exact (D.det₁_conj (cornerLiftHom hP a₂)⁻¹
    ⟨cornerLiftHom hP (a₁⁻¹ * a₁₂ * a₂⁻¹), htc_left⟩).symm

end SegalWilsonCentralExtension

section IdealEquivalenceAndBanachExpBridge

section IdealEquivalence

variable {A k : Type*} [Ring A] [AddCommGroup k]

/-- Convert `PressleySegalCocycleBridge.TraceIdealPair` to `RestrictedGlCentralExtension.SchattenIdealPair`
by extending `tr` by `0` outside `I_TC`. -/
noncomputable def schattenIdealPairOfTraceIdealPair
    (I : InfoGeometry.Canonical.PressleySegalCocycleBridge.TraceIdealPair A k) :
    SchattenIdealPair A k where
  InHS x := x ∈ I.I_HS
  InTC x := x ∈ I.I_TC
  zero_HS := I.I_HS.zero_mem
  add_HS := I.I_HS.add_mem
  neg_HS := I.I_HS.neg_mem
  mul_left_HS a {_} hx := I.hs_mul_left a hx
  mul_right_HS {_} a hx := I.hs_mul_right a hx
  zero_TC := I.I_TC.zero_mem
  add_TC := I.I_TC.add_mem
  neg_TC := I.I_TC.neg_mem
  mul_left_TC a {_} ht := I.tc_mul_left a ht
  mul_right_TC {_} a ht := I.tc_mul_right a ht
  mul_HS_mem_TC hx hy := I.mul_hs_mem_tc hx hy
  tr x :=
    letI := Classical.propDecidable
    if hx : x ∈ I.I_TC then I.tr ⟨x, hx⟩ else 0
  tr_add {x y} hx hy := by
    let _ := Classical.propDecidable
    simp only [hx, hy, I.I_TC.add_mem hx hy, ↓reduceDIte]
    exact I.tr.map_add ⟨x, hx⟩ ⟨y, hy⟩
  tr_neg {x} hx := by
    let _ := Classical.propDecidable
    simp only [hx, I.I_TC.neg_mem hx, ↓reduceDIte]
    exact I.tr.map_neg ⟨x, hx⟩
  tr_cyclic_HS {x y} hx hy := by
    let _ := Classical.propDecidable
    simp only [I.mul_hs_mem_tc hx hy, I.mul_hs_mem_tc hy hx, ↓reduceDIte]
    exact I.tr_cyclic_hs hx hy
  tr_cyclic_TC a {t} ht := by
    let _ := Classical.propDecidable
    simp only [I.tc_mul_left a ht, I.tc_mul_right a ht, ↓reduceDIte]
    exact I.tr_cyclic_left a ht

/-- Convert `RestrictedGlCentralExtension.SchattenIdealPair` to `PressleySegalCocycleBridge.TraceIdealPair`. -/
def traceIdealPairOfSchattenIdealPair (I : SchattenIdealPair A k) :
    InfoGeometry.Canonical.PressleySegalCocycleBridge.TraceIdealPair A k where
  I_HS :=
    { carrier := {x | I.InHS x}
      zero_mem' := I.zero_HS
      add_mem' := I.add_HS
      neg_mem' := I.neg_HS }
  hs_mul_left a {_} hx := I.mul_left_HS a hx
  hs_mul_right {_} a hx := I.mul_right_HS a hx
  I_TC :=
    { carrier := {x | I.InTC x}
      zero_mem' := I.zero_TC
      add_mem' := I.add_TC
      neg_mem' := I.neg_TC }
  tc_mul_left a {_} ht := I.mul_left_TC a ht
  tc_mul_right {_} a ht := I.mul_right_TC a ht
  mul_hs_mem_tc hx hy := I.mul_HS_mem_TC hx hy
  tr :=
    { toFun := fun t => I.tr t.1
      map_zero' := by
        have h0 : I.tr 0 + 0 = I.tr 0 + I.tr 0 := by
          rw [add_zero]
          conv_lhs => rw [← add_zero (0 : A)]
          exact I.tr_add I.zero_TC I.zero_TC
        exact (add_left_cancel h0).symm
      map_add' := fun x y => I.tr_add x.2 y.2 }
  tr_cyclic_hs hx hy := I.tr_cyclic_HS hx hy
  tr_cyclic_left a {_} ht := I.tr_cyclic_TC a ht

theorem omegaPS_eq_psCocycle_of_traceIdealPair
    (I : InfoGeometry.Canonical.PressleySegalCocycleBridge.TraceIdealPair A k)
    (P : A) (X Y : InfoGeometry.Canonical.PressleySegalCocycleBridge.GlRes P I) :
    omegaPS (schattenIdealPairOfTraceIdealPair I) P X.1 Y.1 =
      InfoGeometry.Canonical.PressleySegalCocycleBridge.psCocycle P I X Y := by
  dsimp [omegaPS, schattenIdealPairOfTraceIdealPair,
    InfoGeometry.Canonical.PressleySegalCocycleBridge.psCocycle,
    cartanS, peirceOdd,
    InfoGeometry.Canonical.PressleySegalCocycleBridge.cartanInvolution,
    InfoGeometry.Canonical.PressleySegalCocycleBridge.peirceOdd]
  have hmem : (2 * P - 1) * (P * X.1 * (1 - P) + (1 - P) * X.1 * P) *
      (P * Y.1 * (1 - P) + (1 - P) * Y.1 * P) ∈ I.I_TC := by
    rw [mul_assoc]
    exact I.tc_mul_left _ (I.mul_hs_mem_tc X.2 Y.2)
  simp only [hmem, ↓reduceDIte]

/-- Convert `AlgebraicSchattenSchwingerCocycle.SchattenPeirceData` to `SchattenIdealPair`
under `I₂`-cyclicity of `S.τ`. -/
def schattenIdealPairOfSchattenPeirceData
    (S : InfoGeometry.Canonical.AlgebraicSchattenSchwingerCocycle.SchattenPeirceData A k)
    (hτ2 : ∀ {u v : A}, u ∈ S.I2 → v ∈ S.I2 → S.τ (u * v) = S.τ (v * u)) :
    SchattenIdealPair A k where
  InHS x := x ∈ S.I2
  InTC x := x ∈ S.I1
  zero_HS := S.I2.zero_mem
  add_HS := S.I2.add_mem
  neg_HS := S.I2.neg_mem
  mul_left_HS a {_} hx := S.I2_mul_left a hx
  mul_right_HS {_} a hx := S.I2_mul_right a hx
  zero_TC := S.I1.zero_mem
  add_TC := S.I1.add_mem
  neg_TC := S.I1.neg_mem
  mul_left_TC a {_} ht := S.I1_mul_left a ht
  mul_right_TC {_} a ht := S.I1_mul_right a ht
  mul_HS_mem_TC hx hy := S.I2_mul_I2 hx hy
  tr := S.τ
  tr_add _ _ := S.τ.map_add _ _
  tr_neg _ := S.τ.map_neg _
  tr_cyclic_HS hx hy := hτ2 hx hy
  tr_cyclic_TC a {_} ht := S.τ_comm_I1 a ht

theorem inGlRes_iff_inGRes
    (S : InfoGeometry.Canonical.AlgebraicSchattenSchwingerCocycle.SchattenPeirceData A k)
    (hτ2 : ∀ {u v : A}, u ∈ S.I2 → v ∈ S.I2 → S.τ (u * v) = S.τ (v * u))
    (x : A) :
    InGlRes (schattenIdealPairOfSchattenPeirceData S hτ2) S.P x ↔ S.inGRes x := by
  dsimp [InGlRes, schattenIdealPairOfSchattenPeirceData,
    InfoGeometry.Canonical.AlgebraicSchattenSchwingerCocycle.SchattenPeirceData.inGRes]
  constructor
  · intro hx
    rw [lieBracket_proj_eq_cartanS_mul_peirceOdd S.idem x]
    exact S.I2_mul_left (cartanS S.P) hx
  · intro hx
    rw [peirceOdd_eq_cartanS_mul_comm S.idem x]
    exact S.I2_mul_left (cartanS S.P) hx

theorem omegaPS_eq_schwingerCocycle
    (S : InfoGeometry.Canonical.AlgebraicSchattenSchwingerCocycle.SchattenPeirceData A k)
    (hτ2 : ∀ {u v : A}, u ∈ S.I2 → v ∈ S.I2 → S.τ (u * v) = S.τ (v * u))
    {x y : A} (hx : S.inGRes x) (hy : S.inGRes y) :
    omegaPS (schattenIdealPairOfSchattenPeirceData S hτ2) S.P x y =
      S.schwingerCocycle x y := by
  rw [S.schwingerCocycle_eq_neg_Z_comm hτ2 hx hy]
  have hsign := InfoGeometry.Canonical.PressleySegalCocycleBridge.cartanInvolution_mul_comm_eq
    S.P S.idem x y
  dsimp [omegaPS, schattenIdealPairOfSchattenPeirceData]
  congr 1
  simpa [cartanS, InfoGeometry.Canonical.PressleySegalCocycleBridge.cartanInvolution,
    InfoGeometry.Canonical.PressleySegalCocycleBridge.lieBracket,
    InfoGeometry.Canonical.PressleySegalCocycleBridge.peirceOdd, peirceOdd, mul_assoc] using
    hsign.symm

/-- Express the Lie-algebra 2-cocycle `omegaPS` directly in terms of the corner-defect pairing
`(P x Q)(Q y P) - (P y Q)(Q x P)` connecting Lie and group levels. -/
theorem omegaPS_eq_cornerDefect_sub (I : SchattenIdealPair A k) {P : A} (hP : P * P = P)
    {x y : A} (hx : InGlRes I P x) (hy : InGlRes I P y) :
    omegaPS I P x y =
      I.tr ((P * x * (1 - P)) * ((1 - P) * y * P)) -
        I.tr ((P * y * (1 - P)) * ((1 - P) * x * P)) := by
  have hPQ : P * (1 - P) = 0 := by
    calc P * (1 - P) = P - P * P := by noncomm_ring
      _ = 0 := by rw [hP, sub_self]
  have hQP : (1 - P) * P = 0 := by
    calc (1 - P) * P = P - P * P := by noncomm_ring
      _ = 0 := by rw [hP, sub_self]
  have hQ := Q_idem_of_idem hP
  have hmat : cartanS P * peirceOdd P x * peirceOdd P y =
      (P * x * (1 - P)) * ((1 - P) * y * P) -
        ((1 - P) * x * P) * (P * y * (1 - P)) := by
    dsimp [cartanS, peirceOdd]
    rw [two_mul]
    have hleft : (P + P - 1) * (P * x * (1 - P) + (1 - P) * x * P) =
        P * x * (1 - P) - (1 - P) * x * P := by
      calc (P + P - 1) * (P * x * (1 - P) + (1 - P) * x * P)
          = ((P * P) * x * (1 - P) + (P * (1 - P)) * x * P) +
              ((P * P) * x * (1 - P) + (P * (1 - P)) * x * P) -
              (P * x * (1 - P) + (1 - P) * x * P) := by noncomm_ring
        _ = P * x * (1 - P) - (1 - P) * x * P := by rw [hP, hPQ]; noncomm_ring
    rw [hleft]
    calc (P * x * (1 - P) - (1 - P) * x * P) * (P * y * (1 - P) + (1 - P) * y * P)
        = P * x * ((1 - P) * P) * y * (1 - P) + P * x * ((1 - P) * (1 - P)) * y * P -
            (1 - P) * x * (P * P) * y * (1 - P) - (1 - P) * x * (P * (1 - P)) * y * P := by
              noncomm_ring
      _ = P * x * (1 - P) * y * P - (1 - P) * x * P * y * (1 - P) := by
            rw [hQP, hQ, hP, hPQ]; noncomm_ring
      _ = (P * x * (1 - P)) * ((1 - P) * y * P) -
            ((1 - P) * x * P) * (P * y * (1 - P)) := by
            calc P * x * (1 - P) * y * P - (1 - P) * x * P * y * (1 - P)
                = P * x * ((1 - P) * (1 - P)) * y * P -
                    (1 - P) * x * (P * P) * y * (1 - P) := by rw [hQ, hP]
              _ = (P * x * (1 - P)) * ((1 - P) * y * P) -
                    ((1 - P) * x * P) * (P * y * (1 - P)) := by noncomm_ring
  have hxPQ := peirce_P_mul_Q_mem_HS I hP hx
  have hxQP := peirce_Q_mul_P_mem_HS I hP hx
  have hyPQ := peirce_P_mul_Q_mem_HS I hP hy
  have hyQP := peirce_Q_mul_P_mem_HS I hP hy
  have ht1 : I.InTC ((P * x * (1 - P)) * ((1 - P) * y * P)) := I.mul_HS_mem_TC hxPQ hyQP
  have ht2 : I.InTC (((1 - P) * x * P) * (P * y * (1 - P))) := I.mul_HS_mem_TC hxQP hyPQ
  dsimp [omegaPS]
  rw [hmat, InfoGeometry.OperatorAlgebra.RestrictedGlCentralExtension.tr_sub I ht1 ht2,
    I.tr_cyclic_HS hxQP hyPQ]

/-- Group commutator in `GLResCentralExt` of commuting big-cell lifts equals the central
ratio `c(g₁, g₂) * c(g₂, g₁)⁻¹`. -/
theorem glResBigCellSection_commutator (I : SchattenIdealPair A k) {P : A} (hP : P * P = P)
    {C : Type*} [CommGroup C] (D : RelDetSystem I C)
    {g₁ g₂ : GLRes I hP} (hcomm : g₁ * g₂ = g₂ * g₁)
    (a₁ a₂ a₁₂ : (CornerRing P hP)ˣ)
    (ha₁ : a₁.1.val = P * ((g₁ : Aˣ) : A) * P)
    (ha₂ : a₂.1.val = P * ((g₂ : Aˣ) : A) * P)
    (ha₁₂ : a₁₂.1.val = P * (((g₁ * g₂ : GLRes I hP) : Aˣ) : A) * P) :
    glResBigCellSection I hP D g₁ a₁ ha₁ * glResBigCellSection I hP D g₂ a₂ ha₂ *
        (glResBigCellSection I hP D g₁ a₁ ha₁)⁻¹ *
        (glResBigCellSection I hP D g₂ a₂ ha₂)⁻¹ =
      glResCentralIncl I hP D
        (glResDetCocycle I hP D a₁ a₂ a₁₂ ha₁ ha₂ ha₁₂ *
          (glResDetCocycle I hP D a₂ a₁ a₁₂ ha₂ ha₁
            (by simpa [hcomm] using ha₁₂))⁻¹) := by
  have h12 := glResBigCellSection_mul I hP D a₁ a₂ a₁₂ ha₁ ha₂ ha₁₂
  have h21 := glResBigCellSection_mul I hP D a₂ a₁ a₁₂ ha₂ ha₁ (by simpa [hcomm] using ha₁₂)
  let s₁ := glResBigCellSection I hP D g₁ a₁ ha₁
  let s₂ := glResBigCellSection I hP D g₂ a₂ ha₂
  let s₁₂ := glResBigCellSection I hP D (g₁ * g₂) a₁₂ ha₁₂
  let s₂₁ := glResBigCellSection I hP D (g₂ * g₁) a₁₂ (by simpa [hcomm] using ha₁₂)
  have hs_eq : s₁₂ = s₂₁ := by
    dsimp [s₁₂, s₂₁, glResBigCellSection]
    congr 1
    apply Prod.ext
    · ext1
      · exact hcomm
      · rfl
    · rfl
  let c₁₂ := glResDetCocycle I hP D a₁ a₂ a₁₂ ha₁ ha₂ ha₁₂
  let c₂₁ := glResDetCocycle I hP D a₂ a₁ a₁₂ ha₂ ha₁ (by simpa [hcomm] using ha₁₂)
  change s₁ * s₂ * s₁⁻¹ * s₂⁻¹ = glResCentralIncl I hP D (c₁₂ * c₂₁⁻¹)
  have hinv : s₁⁻¹ * s₂⁻¹ = (s₂ * s₁)⁻¹ := (mul_inv_rev s₂ s₁).symm
  calc s₁ * s₂ * s₁⁻¹ * s₂⁻¹
      = (s₁ * s₂) * (s₁⁻¹ * s₂⁻¹) := by group
    _ = (s₁ * s₂) * (s₂ * s₁)⁻¹ := by rw [hinv]
    _ = (glResCentralIncl I hP D c₁₂ * s₁₂) * (glResCentralIncl I hP D c₂₁ * s₂₁)⁻¹ := by
          rw [h12, h21]
    _ = (glResCentralIncl I hP D c₁₂ * s₁₂) * (s₁₂⁻¹ * (glResCentralIncl I hP D c₂₁)⁻¹) := by
          rw [hs_eq, mul_inv_rev]
    _ = glResCentralIncl I hP D c₁₂ * (s₁₂ * s₁₂⁻¹) * (glResCentralIncl I hP D c₂₁)⁻¹ := by
          group
    _ = glResCentralIncl I hP D c₁₂ * glResCentralIncl I hP D c₂₁⁻¹ := by
          rw [mul_inv_cancel, mul_one, map_inv]
    _ = glResCentralIncl I hP D (c₁₂ * c₂₁⁻¹) := by
          rw [← map_mul]

end IdealEquivalence

section BanachExponentialBridge

variable {A k : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [AddCommGroup k]

omit [CompleteSpace A] in
lemma peirceOdd_smul {P : A} (c : ℝ) (x : A) :
    peirceOdd P (c • x) = c • peirceOdd P x := by
  dsimp [peirceOdd]
  rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
    Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_add]

omit [NormedAlgebra ℝ A] [CompleteSpace A] in
lemma inGlRes_pow (I : SchattenIdealPair A k) {P : A} (hP : P * P = P) {x : A}
    (hx : InGlRes I P x) (n : ℕ) : InGlRes I P (x ^ n) := by
  induction n with
  | zero =>
    simpa only [pow_zero] using inGlRes_one I hP
  | succ n ih =>
    rw [pow_succ]
    exact InfoGeometry.OperatorAlgebra.RestrictedGlCentralExtension.inGlRes_mul I hP ih hx

/-- Whenever `I_HS` is a norm-closed ℝ-subspace in a Banach algebra `A`, the exponential map
`expUnit` sends `gl_res(A, P, I_HS)` into `GL_res(A, P, I_HS)`. -/
theorem expUnit_mem_glRes (I : SchattenIdealPair A k) {P : A} (hP : P * P = P)
    (hHS_smul : ∀ (c : ℝ) {y : A}, I.InHS y → I.InHS (c • y))
    (hHS_closed : IsClosed {y : A | I.InHS y})
    {x : A} (hx : InGlRes I P x) :
    InfoGeometry.Topology.NoncommBanachExpComponent.expUnit x ∈ glResSubgroup I hP := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  change inGLRes I P (InfoGeometry.Topology.NoncommBanachExpComponent.expUnit x)
  rw [inGLRes_iff_inGlRes I hP]
  have hcont : Continuous (peirceOdd P) := by
    change Continuous (fun y : A => P * y * (1 - P) + (1 - P) * y * P)
    exact ((continuous_const.mul continuous_id).mul continuous_const).add
      ((continuous_const.mul continuous_id).mul continuous_const)
  have hclosed_gl : IsClosed {y : A | InGlRes I P y} := hHS_closed.preimage hcont
  have hpartial : ∀ N : ℕ,
      InGlRes I P (∑ n ∈ Finset.range N, (n.factorial : ℝ)⁻¹ • x ^ n) := by
    intro N
    induction N with
    | zero =>
      simpa using InfoGeometry.OperatorAlgebra.RestrictedGlCentralExtension.inGlRes_zero I P
    | succ N ih =>
      rw [Finset.sum_range_succ]
      refine InfoGeometry.OperatorAlgebra.RestrictedGlCentralExtension.inGlRes_add I ih ?_
      dsimp [InGlRes]
      rw [peirceOdd_smul]
      exact hHS_smul _ (inGlRes_pow I hP hx N)
  have hsum : HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ • x ^ n) (NormedSpace.exp x) := by
    rw [NormedSpace.exp_eq_tsum ℝ]
    have hball : x ∈ Metric.eball (0 : A) (NormedSpace.expSeries ℝ A).radius := by
      rw [NormedSpace.expSeries_radius_eq_top]
      exact edist_lt_top _ _
    have hs := NormedSpace.expSeries_summable_of_mem_ball' (𝕂 := ℝ) x hball
    simpa [NormedSpace.expSeries_apply_eq] using hs.hasSum
  exact hclosed_gl.mem_of_tendsto hsum.tendsto_sum_nat
    (Filter.Eventually.of_forall hpartial)

/-- Exponential map `gl_res → GL_res` as a subtype constructor. -/
noncomputable def expUnitGLRes (I : SchattenIdealPair A k) {P : A} (hP : P * P = P)
    (hHS_smul : ∀ (c : ℝ) {y : A}, I.InHS y → I.InHS (c • y))
    (hHS_closed : IsClosed {y : A | I.InHS y})
    {x : A} (hx : InGlRes I P x) : GLRes I hP :=
  ⟨InfoGeometry.Topology.NoncommBanachExpComponent.expUnit x,
    expUnit_mem_glRes I hP hHS_smul hHS_closed hx⟩

theorem expUnit_mem_uRes [StarRing A] [ContinuousStar A]
    (I : SchattenIdealPair A k) {P : A} (hP : P * P = P) (hPstar : star P = P)
    (hHS_star : ∀ {y : A}, I.InHS y → I.InHS (star y))
    (hHS_smul : ∀ (c : ℝ) {y : A}, I.InHS y → I.InHS (c • y))
    (hHS_closed : IsClosed {y : A | I.InHS y})
    {x : A} (hx : InGlRes I P x) (hx_skew : star x = -x) :
    (⟨(InfoGeometry.Topology.NoncommBanachExpComponent.expUnit x : A),
      InfoGeometry.Topology.NoncommBanachExpComponent.expUnit_mem_unitary_of_skewAdjoint
        hx_skew⟩ : unitary A) ∈ uResSubgroup I hP hPstar hHS_star := by
  have hg := expUnit_mem_glRes I hP hHS_smul hHS_closed hx
  exact hg.1

end BanachExponentialBridge

end IdealEquivalenceAndBanachExpBridge

section FiniteMatrixBridge

/-- Top-left block projection `diag(1_p, 0_q)` in `M_{p+q}(𝕜)`. -/
def matrixBlockProj (p q : ℕ) (𝕜 : Type*) [Ring 𝕜] :
    Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) 𝕜 :=
  Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) 𝕜) 0 0 0

theorem matrixBlockProj_idem (p q : ℕ) (𝕜 : Type*) [Ring 𝕜] :
    matrixBlockProj p q 𝕜 * matrixBlockProj p q 𝕜 = matrixBlockProj p q 𝕜 := by
  dsimp [matrixBlockProj]
  rw [Matrix.fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero]

/-- Finite-matrix `SchattenIdealPair` with total ideals `InHS = InTC = ⊤` and `tr = Matrix.trace`. -/
def matrixSchattenIdealPair (n k : Type*) [Fintype n] [DecidableEq n] [CommRing k] :
    SchattenIdealPair (Matrix n n k) k where
  InHS _ := True
  InTC _ := True
  zero_HS := trivial
  add_HS _ _ := trivial
  neg_HS _ := trivial
  mul_left_HS _ {_} _ := trivial
  mul_right_HS {_} _ _ := trivial
  zero_TC := trivial
  add_TC _ _ := trivial
  neg_TC _ := trivial
  mul_left_TC _ {_} _ := trivial
  mul_right_TC {_} _ _ := trivial
  mul_HS_mem_TC _ _ := trivial
  tr := Matrix.trace
  tr_add _ _ := Matrix.trace_add _ _
  tr_neg _ := Matrix.trace_neg _
  tr_cyclic_HS _ _ := Matrix.trace_mul_comm _ _
  tr_cyclic_TC a {_} _ := Matrix.trace_mul_comm a _

/-- Finite-matrix relative determinant system `det₁(x) = x.det ∈ 𝕜ˣ`, proved using
`RelativeFredholmDeterminant.sylvester_det_eq`. -/
noncomputable def matrixRelDetSystem (n : Type*) [Fintype n] [DecidableEq n]
    (𝕜 : Type*) [CommRing 𝕜] :
    RelDetSystem (matrixSchattenIdealPair n 𝕜) 𝕜ˣ where
  det₁ :=
    { toFun := fun x => ((Matrix.isUnit_iff_isUnit_det (x.1 : Matrix n n 𝕜)).mp x.1.isUnit).unit
      map_one' := by
        ext
        simp [Matrix.det_one]
      map_mul' x y := by
        ext
        simp [Matrix.det_mul] }
  det₁_conj g x := by
    ext
    have hgi : (g : Matrix n n 𝕜).det * ((g⁻¹ : (Matrix n n 𝕜)ˣ) : Matrix n n 𝕜).det = 1 := by
      rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
    change ((g : Matrix n n 𝕜) * (x.1 : Matrix n n 𝕜) *
        ((g⁻¹ : (Matrix n n 𝕜)ˣ) : Matrix n n 𝕜)).det = (x.1 : Matrix n n 𝕜).det
    rw [Matrix.det_mul, Matrix.det_mul]
    calc (g : Matrix n n 𝕜).det * (x.1 : Matrix n n 𝕜).det *
          ((g⁻¹ : (Matrix n n 𝕜)ˣ) : Matrix n n 𝕜).det
        = ((g : Matrix n n 𝕜).det * ((g⁻¹ : (Matrix n n 𝕜)ˣ) : Matrix n n 𝕜).det) *
            (x.1 : Matrix n n 𝕜).det := by ring
      _ = (x.1 : Matrix n n 𝕜).det := by rw [hgi, one_mul]
  det₁_sylvester _ _ x y hx hy := by
    ext
    change (x.1 : Matrix n n 𝕜).det = (y.1 : Matrix n n 𝕜).det
    rw [hx, hy]
    exact InfoGeometry.Analysis.RelativeFredholmDeterminant.sylvester_det_eq _ _

/-- Ring isomorphism identifying the Peirce corner `P (M_{p+q}(𝕜)) P` with `M_p(𝕜)`. -/
def cornerRingBlockEquiv (p q : ℕ) (𝕜 : Type*) [Ring 𝕜] :
    CornerRing (matrixBlockProj p q 𝕜) (matrixBlockProj_idem p q 𝕜) ≃+*
      Matrix (Fin p) (Fin p) 𝕜 where
  toFun x := InfoGeometry.Canonical.FiniteDetLineCocycleBridge.topLeft x.val
  invFun M := ⟨Matrix.fromBlocks M 0 0 0, by
    dsimp [matrixBlockProj]
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp⟩
  left_inv x := by
    ext i j
    have hmem := x.mem
    have hval := congrArg (fun m : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) 𝕜 => m i j) hmem
    rcases i with i | i <;> rcases j with j | j
    · simp [InfoGeometry.Canonical.FiniteDetLineCocycleBridge.topLeft, matrixBlockProj,
        Matrix.mul_apply, Fintype.sum_sum_type] at hval ⊢
    · simp only [Matrix.fromBlocks_apply₁₂]
      have h0 : (matrixBlockProj p q 𝕜 * x.val * matrixBlockProj p q 𝕜)
          (Sum.inl i) (Sum.inr j) = 0 := by
        dsimp [matrixBlockProj]
        simp [Matrix.mul_apply, Fintype.sum_sum_type]
      exact (hval.symm.trans h0).symm
    · simp only [Matrix.fromBlocks_apply₂₁]
      have h0 : (matrixBlockProj p q 𝕜 * x.val * matrixBlockProj p q 𝕜)
          (Sum.inr i) (Sum.inl j) = 0 := by
        dsimp [matrixBlockProj]
        simp [Matrix.mul_apply, Fintype.sum_sum_type]
      exact (hval.symm.trans h0).symm
    · simp only [Matrix.fromBlocks_apply₂₂]
      have h0 : (matrixBlockProj p q 𝕜 * x.val * matrixBlockProj p q 𝕜)
          (Sum.inr i) (Sum.inr j) = 0 := by
        dsimp [matrixBlockProj]
        simp [Matrix.mul_apply, Fintype.sum_sum_type]
      exact (hval.symm.trans h0).symm
  right_inv M := by
    ext i j
    simp [InfoGeometry.Canonical.FiniteDetLineCocycleBridge.topLeft]
  map_mul' x y := by
    ext i j
    have hx := x.mem
    have hy := y.mem
    have hx_inr : ∀ (a : Fin p) (b : Fin q), x.val (Sum.inl a) (Sum.inr b) = 0 := by
      intro a b
      have h := congrArg (fun m : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) 𝕜 =>
        m (Sum.inl a) (Sum.inr b)) hx
      dsimp [matrixBlockProj] at h
      simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
        mul_zero, zero_mul, add_zero, Finset.sum_const_zero] at h
      exact h.symm
    change (x.val * y.val) (Sum.inl i) (Sum.inl j) =
      (InfoGeometry.Canonical.FiniteDetLineCocycleBridge.topLeft x.val *
        InfoGeometry.Canonical.FiniteDetLineCocycleBridge.topLeft y.val) i j
    simp [InfoGeometry.Canonical.FiniteDetLineCocycleBridge.topLeft, Matrix.mul_apply,
      Fintype.sum_sum_type, hx_inr]
  map_add' x y := by
    ext i j
    rfl

lemma cornerRing_block_eq {p q : ℕ} {𝕜 : Type*} [Ring 𝕜]
    (x : CornerRing (matrixBlockProj p q 𝕜) (matrixBlockProj_idem p q 𝕜)) :
    x.val = Matrix.fromBlocks (InfoGeometry.Canonical.FiniteDetLineCocycleBridge.topLeft x.val)
      0 0 0 :=
  congrArg InfoGeometry.Algebraic.NoncommMoritaPeirce.CornerRing.val
    ((cornerRingBlockEquiv p q 𝕜).left_inv x).symm

lemma cornerLiftHom_matrixBlock_det {p q : ℕ} {𝕜 : Type*} [CommRing 𝕜]
    (a : (CornerRing (matrixBlockProj p q 𝕜) (matrixBlockProj_idem p q 𝕜))ˣ) :
    ((cornerLiftHom (matrixBlockProj_idem p q 𝕜) a :
        (Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) 𝕜)ˣ) :
        Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) 𝕜).det =
      (InfoGeometry.Canonical.FiniteDetLineCocycleBridge.topLeft a.1.val).det := by
  have heq : ((cornerLiftHom (matrixBlockProj_idem p q 𝕜) a :
        (Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) 𝕜)ˣ) :
        Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) 𝕜) =
      Matrix.fromBlocks (InfoGeometry.Canonical.FiniteDetLineCocycleBridge.topLeft a.1.val)
        0 0 (1 : Matrix (Fin q) (Fin q) 𝕜) := by
    rw [cornerLiftHom_val]
    conv_lhs => rw [cornerRing_block_eq a.1]
    dsimp [matrixBlockProj]
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.fromBlocks_apply₁₁,
        Sum.inl.injEq]
      by_cases hij : i = j <;> simp [hij]
    · simp
    · simp
    · simp [Matrix.one_apply]
  rw [heq, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]

/-- Lift an invertible `topLeft g` block to a unit of `CornerRing (matrixBlockProj p q 𝕜)`. -/
noncomputable def matrixCornerUnitOfTopLeft {p q : ℕ} {𝕜 : Type*} [Field 𝕜]
    (g : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) 𝕜)
    (hg : (InfoGeometry.Canonical.FiniteDetLineCocycleBridge.topLeft g).det ≠ 0) :
    (CornerRing (matrixBlockProj p q 𝕜) (matrixBlockProj_idem p q 𝕜))ˣ :=
  Units.map (cornerRingBlockEquiv p q 𝕜).symm.toMonoidHom
    (((Matrix.isUnit_iff_isUnit_det (InfoGeometry.Canonical.FiniteDetLineCocycleBridge.topLeft g)).mpr
      (isUnit_iff_ne_zero.mpr hg)).unit)

theorem matrixCornerUnitOfTopLeft_val {p q : ℕ} {𝕜 : Type*} [Field 𝕜]
    (g : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) 𝕜)
    (hg : (InfoGeometry.Canonical.FiniteDetLineCocycleBridge.topLeft g).det ≠ 0) :
    (matrixCornerUnitOfTopLeft g hg).1.val =
      matrixBlockProj p q 𝕜 * g * matrixBlockProj p q 𝕜 := by
  have heq : (matrixCornerUnitOfTopLeft g hg).1.val =
      Matrix.fromBlocks (InfoGeometry.Canonical.FiniteDetLineCocycleBridge.topLeft g) 0 0 0 := rfl
  rw [heq]
  ext i j
  dsimp [InfoGeometry.Canonical.FiniteDetLineCocycleBridge.topLeft, matrixBlockProj]
  rcases i with i | i <;> rcases j with j | j
  · simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  · simp [Matrix.mul_apply, Fintype.sum_sum_type]
  · simp [Matrix.mul_apply, Fintype.sum_sum_type]
  · simp [Matrix.mul_apply, Fintype.sum_sum_type]

/-- **Exact Bridge to `FiniteDetLineCocycleBridge.kreinDetCocycle`**:
under the finite-matrix `matrixRelDetSystem`, `glResDetCocycle` specializes identically to
`kreinDetCocycle`. -/
theorem glResDetCocycle_eq_kreinDetCocycle {p q : ℕ} {𝕜 : Type*} [Field 𝕜]
    (g₁ g₂ : GLRes (matrixSchattenIdealPair (Fin p ⊕ Fin q) 𝕜)
      (matrixBlockProj_idem p q 𝕜))
    (h₁ : (InfoGeometry.Canonical.FiniteDetLineCocycleBridge.topLeft
      ((g₁ : (Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) 𝕜)ˣ) :
        Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) 𝕜)).det ≠ 0)
    (h₂ : (InfoGeometry.Canonical.FiniteDetLineCocycleBridge.topLeft
      ((g₂ : (Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) 𝕜)ˣ) :
        Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) 𝕜)).det ≠ 0)
    (h₁₂ : (InfoGeometry.Canonical.FiniteDetLineCocycleBridge.topLeft
      (((g₁ * g₂ : GLRes (matrixSchattenIdealPair (Fin p ⊕ Fin q) 𝕜)
        (matrixBlockProj_idem p q 𝕜)) :
        (Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) 𝕜)ˣ) :
        Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) 𝕜)).det ≠ 0) :
    ((glResDetCocycle (matrixSchattenIdealPair (Fin p ⊕ Fin q) 𝕜)
      (matrixBlockProj_idem p q 𝕜)
      (matrixRelDetSystem (Fin p ⊕ Fin q) 𝕜)
      (matrixCornerUnitOfTopLeft _ h₁)
      (matrixCornerUnitOfTopLeft _ h₂)
      (matrixCornerUnitOfTopLeft _ h₁₂)
      (matrixCornerUnitOfTopLeft_val _ h₁)
      (matrixCornerUnitOfTopLeft_val _ h₂)
      (matrixCornerUnitOfTopLeft_val _ h₁₂) : 𝕜ˣ) : 𝕜) =
      InfoGeometry.Canonical.FiniteDetLineCocycleBridge.kreinDetCocycle
        ((g₁ : (Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) 𝕜)ˣ) :
          Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) 𝕜)
        ((g₂ : (Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) 𝕜)ˣ) :
          Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) 𝕜) := by
  have hdet_sys : ∀ (x : TCUnit (matrixSchattenIdealPair (Fin p ⊕ Fin q) 𝕜)),
      (((matrixRelDetSystem (Fin p ⊕ Fin q) 𝕜).det₁ x : 𝕜ˣ) : 𝕜) =
        ((x.1 : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) 𝕜)).det :=
    fun x => rfl
  rw [glResDetCocycle, hdet_sys, cornerLiftHom_matrixBlock_det]
  let e := cornerRingBlockEquiv p q 𝕜
  let u₁ : (Matrix (Fin p) (Fin p) 𝕜)ˣ :=
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h₁)).unit
  let u₂ : (Matrix (Fin p) (Fin p) 𝕜)ˣ :=
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h₂)).unit
  let u₁₂ : (Matrix (Fin p) (Fin p) 𝕜)ˣ :=
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h₁₂)).unit
  have hmap_unit : ∀ u : (Matrix (Fin p) (Fin p) 𝕜)ˣ,
      Units.map e.toMonoidHom (Units.map e.symm.toMonoidHom u) = u := by
    intro u
    ext i j
    exact congrArg (fun m : Matrix (Fin p) (Fin p) 𝕜 => m i j) (e.right_inv u.1)
  have hprod : InfoGeometry.Canonical.FiniteDetLineCocycleBridge.topLeft
      ((matrixCornerUnitOfTopLeft _ h₁)⁻¹ *
        matrixCornerUnitOfTopLeft _ h₁₂ *
        (matrixCornerUnitOfTopLeft _ h₂)⁻¹).1.val =
      ((u₁⁻¹ * u₁₂ * u₂⁻¹ : (Matrix (Fin p) (Fin p) 𝕜)ˣ) : Matrix (Fin p) (Fin p) 𝕜) := by
    change e ((matrixCornerUnitOfTopLeft _ h₁)⁻¹ *
        matrixCornerUnitOfTopLeft _ h₁₂ *
        (matrixCornerUnitOfTopLeft _ h₂)⁻¹).1 =
      (u₁⁻¹ * u₁₂ * u₂⁻¹ : (Matrix (Fin p) (Fin p) 𝕜)ˣ).1
    have h1 : e (matrixCornerUnitOfTopLeft _ h₁)⁻¹.1 = (u₁⁻¹ : (Matrix (Fin p) (Fin p) 𝕜)ˣ).1 := by
      have hu := congrArg (·⁻¹) (hmap_unit u₁)
      rw [← map_inv] at hu
      exact congrArg (fun w : (Matrix (Fin p) (Fin p) 𝕜)ˣ => (w : Matrix (Fin p) (Fin p) 𝕜)) hu
    have h2 : e (matrixCornerUnitOfTopLeft _ h₂)⁻¹.1 = (u₂⁻¹ : (Matrix (Fin p) (Fin p) 𝕜)ˣ).1 := by
      have hu := congrArg (·⁻¹) (hmap_unit u₂)
      rw [← map_inv] at hu
      exact congrArg (fun w : (Matrix (Fin p) (Fin p) 𝕜)ˣ => (w : Matrix (Fin p) (Fin p) 𝕜)) hu
    have h12 : e (matrixCornerUnitOfTopLeft _ h₁₂).1 = (u₁₂ : (Matrix (Fin p) (Fin p) 𝕜)ˣ).1 :=
      e.right_inv u₁₂.1
    rw [Units.val_mul, Units.val_mul, e.map_mul, e.map_mul, h1, h12, h2]
    rfl
  rw [hprod, Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul]
  have hdet_inv₁ : (u₁⁻¹ : (Matrix (Fin p) (Fin p) 𝕜)ˣ).1.det =
      (InfoGeometry.Canonical.FiniteDetLineCocycleBridge.topLeft
        ((g₁ : (Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) 𝕜)ˣ) :
          Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) 𝕜)).det⁻¹ := by
    have hm : (u₁⁻¹ : (Matrix (Fin p) (Fin p) 𝕜)ˣ).1.det * u₁.1.det = 1 := by
      rw [← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one]
    exact eq_inv_of_mul_eq_one_left hm
  have hdet_inv₂ : (u₂⁻¹ : (Matrix (Fin p) (Fin p) 𝕜)ˣ).1.det =
      (InfoGeometry.Canonical.FiniteDetLineCocycleBridge.topLeft
        ((g₂ : (Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) 𝕜)ˣ) :
          Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) 𝕜)).det⁻¹ := by
    have hm : (u₂⁻¹ : (Matrix (Fin p) (Fin p) 𝕜)ˣ).1.det * u₂.1.det = 1 := by
      rw [← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one]
    exact eq_inv_of_mul_eq_one_left hm
  rw [hdet_inv₁, hdet_inv₂]
  dsimp [InfoGeometry.Canonical.FiniteDetLineCocycleBridge.kreinDetCocycle, u₁₂]
  field_simp [h₁, h₂]

/-- **Feshbach Determinant Bridge**: for block matrices `g₁, g₂` with invertible top-left
blocks `A₁, A₂` and `topLeft (g₁ g₂)`, `glResDetCocycle` equals `(1 + A₁⁻¹ B₁ C₂ A₂⁻¹).det`
via `RelativeFredholmDeterminant.feshbach_det_reduction`. -/
theorem glResDetCocycle_eq_feshbach_det {p q : ℕ} {𝕜 : Type*} [Field 𝕜]
    (g₁ g₂ : GLRes (matrixSchattenIdealPair (Fin p ⊕ Fin q) 𝕜)
      (matrixBlockProj_idem p q 𝕜))
    (A₁ : Matrix (Fin p) (Fin p) 𝕜) (B₁ : Matrix (Fin p) (Fin q) 𝕜)
    (C₁ : Matrix (Fin q) (Fin p) 𝕜) (D₁ : Matrix (Fin q) (Fin q) 𝕜)
    (A₂ : Matrix (Fin p) (Fin p) 𝕜) (B₂ : Matrix (Fin p) (Fin q) 𝕜)
    (C₂ : Matrix (Fin q) (Fin p) 𝕜) (D₂ : Matrix (Fin q) (Fin q) 𝕜)
    (hg₁ : ((g₁ : (Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) 𝕜)ˣ) :
      Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) 𝕜) = Matrix.fromBlocks A₁ B₁ C₁ D₁)
    (hg₂ : ((g₂ : (Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) 𝕜)ˣ) :
      Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) 𝕜) = Matrix.fromBlocks A₂ B₂ C₂ D₂)
    (hA₁ : A₁.det ≠ 0) (hA₂ : A₂.det ≠ 0)
    (hA₁₂ : (A₁ * A₂ + B₁ * C₂).det ≠ 0) :
    let h₁ : (InfoGeometry.Canonical.FiniteDetLineCocycleBridge.topLeft
        ((g₁ : (Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) 𝕜)ˣ) :
          Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) 𝕜)).det ≠ 0 := by
      simpa [hg₁, InfoGeometry.Canonical.FiniteDetLineCocycleBridge.topLeft_fromBlocks] using hA₁
    let h₂ : (InfoGeometry.Canonical.FiniteDetLineCocycleBridge.topLeft
        ((g₂ : (Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) 𝕜)ˣ) :
          Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) 𝕜)).det ≠ 0 := by
      simpa [hg₂, InfoGeometry.Canonical.FiniteDetLineCocycleBridge.topLeft_fromBlocks] using hA₂
    let h₁₂ : (InfoGeometry.Canonical.FiniteDetLineCocycleBridge.topLeft
        (((g₁ * g₂ : GLRes (matrixSchattenIdealPair (Fin p ⊕ Fin q) 𝕜)
          (matrixBlockProj_idem p q 𝕜)) :
          (Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) 𝕜)ˣ) :
          Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) 𝕜)).det ≠ 0 := by
      simpa [GLRes.coe_mul, Units.val_mul, hg₁, hg₂,
        InfoGeometry.Canonical.FiniteDetLineCocycleBridge.topLeft_mul_fromBlocks] using hA₁₂
    ((glResDetCocycle (matrixSchattenIdealPair (Fin p ⊕ Fin q) 𝕜)
      (matrixBlockProj_idem p q 𝕜)
      (matrixRelDetSystem (Fin p ⊕ Fin q) 𝕜)
      (matrixCornerUnitOfTopLeft _ h₁)
      (matrixCornerUnitOfTopLeft _ h₂)
      (matrixCornerUnitOfTopLeft _ h₁₂)
      (matrixCornerUnitOfTopLeft_val _ h₁)
      (matrixCornerUnitOfTopLeft_val _ h₂)
      (matrixCornerUnitOfTopLeft_val _ h₁₂) : 𝕜ˣ) : 𝕜) =
      (1 + A₁⁻¹ * B₁ * C₂ * A₂⁻¹).det ∧
    (A₁ * A₂ + B₁ * C₂).det = A₁.det * A₂.det * (1 + A₁⁻¹ * B₁ * C₂ * A₂⁻¹).det := by
  intro h₁ h₂ h₁₂
  have h1 := glResDetCocycle_eq_kreinDetCocycle g₁ g₂ h₁ h₂ h₁₂
  have hkrein : InfoGeometry.Canonical.FiniteDetLineCocycleBridge.kreinDetCocycle
      ((g₁ : (Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) 𝕜)ˣ) :
        Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) 𝕜)
      ((g₂ : (Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) 𝕜)ˣ) :
        Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) 𝕜) =
      (1 + A₁⁻¹ * B₁ * C₂ * A₂⁻¹).det := by
    rw [hg₁, hg₂]
    exact InfoGeometry.Canonical.FiniteDetLineCocycleBridge.kreinDetCocycle_eq_det_one_add
      A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ hA₁ hA₂
  refine ⟨h1.trans hkrein, ?_⟩
  have hinvA : (A₁ * A₂) * (A₂⁻¹ * A₁⁻¹) = 1 := by
    have ha1 : A₁ * A₁⁻¹ = 1 := Matrix.mul_nonsing_inv A₁ (isUnit_iff_ne_zero.mpr hA₁)
    have ha2 : A₂ * A₂⁻¹ = 1 := Matrix.mul_nonsing_inv A₂ (isUnit_iff_ne_zero.mpr hA₂)
    calc (A₁ * A₂) * (A₂⁻¹ * A₁⁻¹) = A₁ * (A₂ * A₂⁻¹) * A₁⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = A₁ * 1 * A₁⁻¹ := by rw [ha2]
      _ = 1 := by rw [Matrix.mul_one, ha1]
  have hfesh := InfoGeometry.Analysis.RelativeFredholmDeterminant.feshbach_det_reduction
    hinvA B₁ C₂
  rw [Matrix.det_mul,
    show C₂ * (A₂⁻¹ * A₁⁻¹) * B₁ = C₂ * (A₂⁻¹ * A₁⁻¹ * B₁) by simp only [Matrix.mul_assoc],
    InfoGeometry.Analysis.RelativeFredholmDeterminant.sylvester_det_eq C₂
      (A₂⁻¹ * A₁⁻¹ * B₁),
    show (A₂⁻¹ * A₁⁻¹ * B₁) * C₂ = A₂⁻¹ * (A₁⁻¹ * B₁ * C₂) by simp only [Matrix.mul_assoc],
    InfoGeometry.Analysis.RelativeFredholmDeterminant.sylvester_det_eq A₂⁻¹
      (A₁⁻¹ * B₁ * C₂)] at hfesh
  simpa [Matrix.mul_assoc] using hfesh

end FiniteMatrixBridge

section NoncommKTheoryBridge

variable {A k : Type*} [Ring A] [AddCommGroup k]

/-- Every element `g ∈ GL_res(A, P, I_HS)` conjugates `P` to a similar idempotent `g P g⁻¹`
whose difference `g P g⁻¹ - P` lies in the Hilbert–Schmidt ideal `I_HS`. -/
theorem glRes_idemSim (I : SchattenIdealPair A k) {P : A} (hP : P * P = P)
    (g : GLRes I hP) :
    InfoGeometry.NoncommTopology.NoncommKTheoryIdempotentHomotopy.IdemSim P
        (((g : Aˣ) : A) * P * (((g⁻¹ : GLRes I hP) : Aˣ) : A)) ∧
      I.InHS (((g : Aˣ) : A) * P * (((g⁻¹ : GLRes I hP) : Aˣ) : A) - P) := by
  refine ⟨⟨(g : Aˣ)⁻¹, ?_⟩, ?_⟩
  · have hL : ((g : Aˣ)⁻¹ : Aˣ).val * ((g : Aˣ) : A) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    calc (((g : Aˣ)⁻¹ : Aˣ) : A) *
          (((g : Aˣ) : A) * P * (((g⁻¹ : GLRes I hP) : Aˣ) : A)) *
          ((((g : Aˣ)⁻¹)⁻¹ : Aˣ) : A)
        = ((((g : Aˣ)⁻¹ : Aˣ) : A) * ((g : Aˣ) : A)) * P *
            ((((g : Aˣ)⁻¹ : Aˣ) : A) * ((g : Aˣ) : A)) := by
              rw [GLRes.coe_inv, inv_inv]; noncomm_ring
      _ = P := by rw [hL, one_mul, mul_one]
  · have hcomm : I.InHS (P * ((g : Aˣ) : A) - ((g : Aˣ) : A) * P) := by
      rw [lieBracket_proj_eq_cartanS_mul_peirceOdd hP ((g : Aˣ) : A)]
      exact I.mul_left_HS (cartanS P) g.2.1
    have hR : ((g : Aˣ) : A) * (((g⁻¹ : GLRes I hP) : Aˣ) : A) = 1 := by
      rw [GLRes.coe_inv, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hdiff : ((g : Aˣ) : A) * P * (((g⁻¹ : GLRes I hP) : Aˣ) : A) - P =
        -(P * ((g : Aˣ) : A) - ((g : Aˣ) : A) * P) * (((g⁻¹ : GLRes I hP) : Aˣ) : A) := by
      calc ((g : Aˣ) : A) * P * (((g⁻¹ : GLRes I hP) : Aˣ) : A) - P
          = ((g : Aˣ) : A) * P * (((g⁻¹ : GLRes I hP) : Aˣ) : A) -
              P * (((g : Aˣ) : A) * (((g⁻¹ : GLRes I hP) : Aˣ) : A)) := by rw [hR, mul_one]
        _ = -(P * ((g : Aˣ) : A) - ((g : Aˣ) : A) * P) *
              (((g⁻¹ : GLRes I hP) : Aˣ) : A) := by noncomm_ring
    rw [hdiff]
    exact I.mul_right_HS _ (I.neg_HS hcomm)

/-- Kato's intertwiner `katoZ P Q` lies in `gl_res(A, P, I_HS)` whenever `P - Q ∈ I_HS`. -/
theorem katoZ_inGlRes (I : SchattenIdealPair A k) {P Q : A} (hP : P * P = P)
    (hPQ : I.InHS (P - Q)) :
    InGlRes I P (InfoGeometry.NoncommTopology.NoncommKTheoryIdempotentHomotopy.katoZ P Q) := by
  dsimp [InGlRes, peirceOdd,
    InfoGeometry.NoncommTopology.NoncommKTheoryIdempotentHomotopy.katoZ]
  have h1 : P * (P * Q + (1 - P) * (1 - Q)) * (1 - P) = -P * (P - Q) * (1 - P) := by
    have hPQ0 : P * (1 - P) = 0 := by
      calc P * (1 - P) = P - P * P := by noncomm_ring
        _ = 0 := by rw [hP, sub_self]
    calc P * (P * Q + (1 - P) * (1 - Q)) * (1 - P)
        = (P * P) * Q * (1 - P) + (P * (1 - P)) * (1 - Q) * (1 - P) := by noncomm_ring
      _ = P * Q * (1 - P) := by rw [hP, hPQ0]; noncomm_ring
      _ = P * Q * (1 - P) - (P * P) * (1 - P) := by rw [hP, hPQ0]; noncomm_ring
      _ = -P * (P - Q) * (1 - P) := by noncomm_ring
  have h2 : (1 - P) * (P * Q + (1 - P) * (1 - Q)) * P = (1 - P) * (P - Q) * P := by
    have hQP0 : (1 - P) * P = 0 := by
      calc (1 - P) * P = P - P * P := by noncomm_ring
        _ = 0 := by rw [hP, sub_self]
    have hQ0 := Q_idem_of_idem hP
    calc (1 - P) * (P * Q + (1 - P) * (1 - Q)) * P
        = ((1 - P) * P) * Q * P + ((1 - P) * (1 - P)) * (1 - Q) * P := by noncomm_ring
      _ = (1 - P) * (1 - Q) * P := by rw [hQP0, hQ0]; noncomm_ring
      _ = (1 - P) * (1 - Q) * P - (1 - P) * (1 - P) * P := by rw [hQ0, hQP0]; noncomm_ring
      _ = (1 - P) * (P - Q) * P := by noncomm_ring
  rw [h1, h2]
  exact I.add_HS (I.mul_right_HS _ (I.mul_left_HS (-P) hPQ))
    (I.mul_right_HS _ (I.mul_left_HS (1 - P) hPQ))

/-- Whenever `P - Q ∈ I_HS` and `1 - (P - Q)²` is a unit, Kato's intertwiner `katoZ P Q` lifts
to a unit in `GL_res(A, P, I_HS)` conjugating `Q` to `P`. -/
theorem katoZ_mem_glRes (I : SchattenIdealPair A k) {P Q : A} (hP : P * P = P) (hQ : Q * Q = Q)
    (hPQ : I.InHS (P - Q)) (hu : IsUnit (1 - (P - Q) * (P - Q))) :
    ∃ g : GLRes I hP,
      ((g : Aˣ) : A) = InfoGeometry.NoncommTopology.NoncommKTheoryIdempotentHomotopy.katoZ P Q ∧
      ((g : Aˣ) : A) * Q * (((g⁻¹ : GLRes I hP) : Aˣ) : A) = P := by
  rcases hu with ⟨u, hu_eq⟩
  have hR_inv : InfoGeometry.NoncommTopology.NoncommKTheoryIdempotentHomotopy.katoZ P Q *
      (InfoGeometry.NoncommTopology.NoncommKTheoryIdempotentHomotopy.katoZ Q P *
        ((u⁻¹ : Aˣ) : A)) = 1 := by
    rw [← mul_assoc,
      InfoGeometry.NoncommTopology.NoncommKTheoryIdempotentHomotopy.katoZ_mul_rev hP hQ, ← hu_eq,
      ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hL_inv : (((u⁻¹ : Aˣ) : A) *
      InfoGeometry.NoncommTopology.NoncommKTheoryIdempotentHomotopy.katoZ Q P) *
      InfoGeometry.NoncommTopology.NoncommKTheoryIdempotentHomotopy.katoZ P Q = 1 := by
    rw [mul_assoc,
      InfoGeometry.NoncommTopology.NoncommKTheoryIdempotentHomotopy.rev_mul_katoZ hP hQ, ← hu_eq,
      ← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hrl : ((u⁻¹ : Aˣ) : A) *
      InfoGeometry.NoncommTopology.NoncommKTheoryIdempotentHomotopy.katoZ Q P =
      InfoGeometry.NoncommTopology.NoncommKTheoryIdempotentHomotopy.katoZ Q P *
        ((u⁻¹ : Aˣ) : A) := by
    calc ((u⁻¹ : Aˣ) : A) *
          InfoGeometry.NoncommTopology.NoncommKTheoryIdempotentHomotopy.katoZ Q P
        = (((u⁻¹ : Aˣ) : A) *
            InfoGeometry.NoncommTopology.NoncommKTheoryIdempotentHomotopy.katoZ Q P) *
            (InfoGeometry.NoncommTopology.NoncommKTheoryIdempotentHomotopy.katoZ P Q *
              (InfoGeometry.NoncommTopology.NoncommKTheoryIdempotentHomotopy.katoZ Q P *
                ((u⁻¹ : Aˣ) : A))) := by rw [hR_inv, mul_one]
      _ = ((((u⁻¹ : Aˣ) : A) *
            InfoGeometry.NoncommTopology.NoncommKTheoryIdempotentHomotopy.katoZ Q P) *
            InfoGeometry.NoncommTopology.NoncommKTheoryIdempotentHomotopy.katoZ P Q) *
            (InfoGeometry.NoncommTopology.NoncommKTheoryIdempotentHomotopy.katoZ Q P *
              ((u⁻¹ : Aˣ) : A)) := by noncomm_ring
      _ = InfoGeometry.NoncommTopology.NoncommKTheoryIdempotentHomotopy.katoZ Q P *
            ((u⁻¹ : Aˣ) : A) := by rw [hL_inv, one_mul]
  let g₀ : Aˣ :=
    ⟨InfoGeometry.NoncommTopology.NoncommKTheoryIdempotentHomotopy.katoZ P Q,
      InfoGeometry.NoncommTopology.NoncommKTheoryIdempotentHomotopy.katoZ Q P *
        ((u⁻¹ : Aˣ) : A),
      hR_inv, by rw [← hrl]; exact hL_inv⟩
  have hg₀_mem : g₀ ∈ glResSubgroup I hP := by
    change inGLRes I P g₀
    rw [inGLRes_iff_inGlRes I hP]
    exact katoZ_inGlRes I hP hPQ
  refine ⟨⟨g₀, hg₀_mem⟩, rfl, ?_⟩
  change InfoGeometry.NoncommTopology.NoncommKTheoryIdempotentHomotopy.katoZ P Q * Q *
      ((g₀⁻¹ : Aˣ) : A) = P
  rw [InfoGeometry.NoncommTopology.NoncommKTheoryIdempotentHomotopy.katoZ_intertwine hP hQ]
  calc P * InfoGeometry.NoncommTopology.NoncommKTheoryIdempotentHomotopy.katoZ P Q *
        ((g₀⁻¹ : Aˣ) : A)
      = P * ((g₀ : A) * ((g₀⁻¹ : Aˣ) : A)) := by noncomm_ring
    _ = P := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]

end NoncommKTheoryBridge

section AtiyahSU11Bridge

open InfoGeometry.Canonical.AtiyahDedekindFourierCocycle

/-- Embed `g ∈ SU(1, 1)` as a `2 × 2` block matrix over `Fin 1 ⊕ Fin 1`. -/
def su11ToBlockMatrix (g : SU11) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ :=
  Matrix.fromBlocks (Matrix.of ![![g.a]]) (Matrix.of ![![g.b]])
    (Matrix.of ![![starRingEnd ℂ g.b]]) (Matrix.of ![![starRingEnd ℂ g.a]])

private def su11InvBlockMatrix (g : SU11) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ :=
  Matrix.fromBlocks (Matrix.of ![![starRingEnd ℂ g.a]]) (Matrix.of ![![-g.b]])
    (Matrix.of ![![-starRingEnd ℂ g.b]]) (Matrix.of ![![g.a]])

lemma su11ToBlockMatrix_one : su11ToBlockMatrix (1 : SU11) = 1 := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    fin_cases i <;> fin_cases j <;>
    simp [su11ToBlockMatrix]

lemma su11ToBlockMatrix_mul (g₁ g₂ : SU11) :
    su11ToBlockMatrix (g₁ * g₂) = su11ToBlockMatrix g₁ * su11ToBlockMatrix g₂ := by
  dsimp [su11ToBlockMatrix]
  rw [Matrix.fromBlocks_multiply]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    fin_cases i <;> fin_cases j <;>
    simp [map_add, map_mul] <;> ring

private lemma su11_det_one_aux (g : SU11) :
    g.a * starRingEnd ℂ g.a - g.b * starRingEnd ℂ g.b = 1 := by
  have hnorm : ((‖g.a‖ ^ 2 - ‖g.b‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [g.det_eq_one, Complex.ofReal_one]
  have ha : g.a * starRingEnd ℂ g.a = (‖g.a‖ ^ 2 : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; rfl
  have hb : g.b * starRingEnd ℂ g.b = (‖g.b‖ ^ 2 : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; rfl
  rw [ha, hb]
  exact_mod_cast hnorm

/-- Lift `g ∈ SU(1, 1)` to a unit in `(Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ)ˣ`. -/
def su11ToBlockUnits (g : SU11) : (Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ)ˣ where
  val := su11ToBlockMatrix g
  inv := su11InvBlockMatrix g
  val_inv := by
    dsimp [su11ToBlockMatrix, su11InvBlockMatrix]
    rw [Matrix.fromBlocks_multiply]
    have hdet := su11_det_one_aux g
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      fin_cases i <;> fin_cases j <;>
      simp
    · exact hdet
    · ring
    · ring
    · linear_combination hdet
  inv_val := by
    dsimp [su11ToBlockMatrix, su11InvBlockMatrix]
    rw [Matrix.fromBlocks_multiply]
    have hdet := su11_det_one_aux g
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      fin_cases i <;> fin_cases j <;>
      simp
    · linear_combination hdet
    · ring
    · ring
    · linear_combination hdet

lemma su11ToBlockUnits_one : su11ToBlockUnits (1 : SU11) = 1 := by
  ext1
  exact su11ToBlockMatrix_one

lemma su11ToBlockUnits_mul (g₁ g₂ : SU11) :
    su11ToBlockUnits (g₁ * g₂) = su11ToBlockUnits g₁ * su11ToBlockUnits g₂ := by
  ext1
  exact su11ToBlockMatrix_mul g₁ g₂

/-- Embed `SU(1, 1)` into `GL_res` (preserving `1` and `*`). -/
def su11ToGLRes (g : SU11) :
    GLRes (matrixSchattenIdealPair (Fin 1 ⊕ Fin 1) ℂ) (matrixBlockProj_idem 1 1 ℂ) :=
  ⟨su11ToBlockUnits g, trivial, trivial⟩

lemma su11ToGLRes_one : su11ToGLRes (1 : SU11) = 1 := by
  ext1
  exact su11ToBlockUnits_one

lemma su11ToGLRes_mul (g₁ g₂ : SU11) :
    su11ToGLRes (g₁ * g₂) = su11ToGLRes g₁ * su11ToGLRes g₂ := by
  ext1
  exact su11ToBlockUnits_mul g₁ g₂

theorem su11_topLeft_det (g : SU11) :
    (InfoGeometry.Canonical.FiniteDetLineCocycleBridge.topLeft
      (su11ToBlockMatrix g)).det = g.a := by
  have hmat : InfoGeometry.Canonical.FiniteDetLineCocycleBridge.topLeft
      (su11ToBlockMatrix g) = Matrix.of ![![g.a]] := by
    ext i j
    fin_cases i; fin_cases j
    simp [su11ToBlockMatrix, InfoGeometry.Canonical.FiniteDetLineCocycleBridge.topLeft]
  rw [hmat, Matrix.det_fin_one]
  rfl

theorem su11_topLeft_det_ne_zero (g : SU11) :
    (InfoGeometry.Canonical.FiniteDetLineCocycleBridge.topLeft
      (su11ToBlockMatrix g)).det ≠ 0 := by
  rw [su11_topLeft_det]
  exact SU11.a_ne_zero g

/-- **Atiyah–Krein Bridge**: `atiyahU1Cocycle g₁ g₂` equals the `U(1)` phase normalization
`c / ‖c‖` of `FiniteDetLineCocycleBridge.kreinDetCocycle`. -/
theorem atiyahU1Cocycle_eq_phase_kreinDetCocycle (g₁ g₂ : SU11) :
    let c := InfoGeometry.Canonical.FiniteDetLineCocycleBridge.kreinDetCocycle
      (su11ToBlockMatrix g₁) (su11ToBlockMatrix g₂)
    atiyahU1Cocycle g₁ g₂ = c / (‖c‖ : ℂ) := by
  intro c
  have hc : c = (g₁ * g₂).a / (g₁.a * g₂.a) := by
    dsimp [c, InfoGeometry.Canonical.FiniteDetLineCocycleBridge.kreinDetCocycle]
    rw [← su11ToBlockMatrix_mul, su11_topLeft_det, su11_topLeft_det, su11_topLeft_det]
    rfl
  have ha1 : g₁.a ≠ 0 := SU11.a_ne_zero g₁
  have ha2 : g₂.a ≠ 0 := SU11.a_ne_zero g₂
  have ha12 : (g₁ * g₂).a ≠ 0 := SU11.a_ne_zero (g₁ * g₂)
  have hna1 : ‖g₁.a‖ ≠ 0 := norm_ne_zero_iff.mpr ha1
  have hna2 : ‖g₂.a‖ ≠ 0 := norm_ne_zero_iff.mpr ha2
  have hna12 : ‖(g₁ * g₂).a‖ ≠ 0 := norm_ne_zero_iff.mpr ha12
  have hnorm_c : (‖c‖ : ℂ) = (‖(g₁ * g₂).a‖ : ℂ) / ((‖g₁.a‖ : ℂ) * (‖g₂.a‖ : ℂ)) := by
    rw [hc, norm_div, norm_mul]
    push_cast
    rfl
  rw [atiyahU1Cocycle, phaseU1, phaseU1, phaseU1, hnorm_c, hc]
  have hna1C : (‖g₁.a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hna1
  have hna2C : (‖g₂.a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hna2
  have hna12C : (‖(g₁ * g₂).a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hna12
  field_simp [ha1, ha2, ha12, hna1C, hna2C, hna12C]

/-- **Atiyah–`GLRes` Determinant Cocycle Bridge**: `atiyahU1Cocycle g₁ g₂` equals the `U(1)`
phase normalization `c / ‖c‖` of `glResDetCocycle` on `su11ToGLRes g₁, su11ToGLRes g₂`. -/
theorem atiyahU1Cocycle_eq_phase_glResDetCocycle (g₁ g₂ : SU11) :
    let h₁ : (InfoGeometry.Canonical.FiniteDetLineCocycleBridge.topLeft
        ((su11ToGLRes g₁ : (Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ)ˣ) :
          Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ)).det ≠ 0 :=
      su11_topLeft_det_ne_zero g₁
    let h₂ : (InfoGeometry.Canonical.FiniteDetLineCocycleBridge.topLeft
        ((su11ToGLRes g₂ : (Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ)ˣ) :
          Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ)).det ≠ 0 :=
      su11_topLeft_det_ne_zero g₂
    let h₁₂ : (InfoGeometry.Canonical.FiniteDetLineCocycleBridge.topLeft
        (((su11ToGLRes g₁ * su11ToGLRes g₂ :
          GLRes (matrixSchattenIdealPair (Fin 1 ⊕ Fin 1) ℂ)
            (matrixBlockProj_idem 1 1 ℂ)) :
          (Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ)ˣ) :
          Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ)).det ≠ 0 := by
      rw [← su11ToGLRes_mul]
      exact su11_topLeft_det_ne_zero (g₁ * g₂)
    let c : ℂ := ((glResDetCocycle
      (matrixSchattenIdealPair (Fin 1 ⊕ Fin 1) ℂ)
      (matrixBlockProj_idem 1 1 ℂ)
      (matrixRelDetSystem (Fin 1 ⊕ Fin 1) ℂ)
      (matrixCornerUnitOfTopLeft _ h₁)
      (matrixCornerUnitOfTopLeft _ h₂)
      (matrixCornerUnitOfTopLeft _ h₁₂)
      (matrixCornerUnitOfTopLeft_val _ h₁)
      (matrixCornerUnitOfTopLeft_val _ h₂)
      (matrixCornerUnitOfTopLeft_val _ h₁₂) : ℂˣ) : ℂ)
    atiyahU1Cocycle g₁ g₂ = c / (‖c‖ : ℂ) := by
  intro h₁ h₂ h₁₂ c
  have hc_eq : c = InfoGeometry.Canonical.FiniteDetLineCocycleBridge.kreinDetCocycle
      (su11ToBlockMatrix g₁) (su11ToBlockMatrix g₂) :=
    @glResDetCocycle_eq_kreinDetCocycle 1 1 ℂ _ (su11ToGLRes g₁) (su11ToGLRes g₂) h₁ h₂ h₁₂
  rw [hc_eq]
  exact atiyahU1Cocycle_eq_phase_kreinDetCocycle g₁ g₂

end AtiyahSU11Bridge

section ConstructiveWitnesses

/-- Constructive finite-matrix `RelDetSystem` inhabitant (`T17`). -/
noncomputable def witnessRelDetSystem :
    RelDetSystem (matrixSchattenIdealPair (Fin 1 ⊕ Fin 1) ℂ) ℂˣ :=
  matrixRelDetSystem (Fin 1 ⊕ Fin 1) ℂ

/-- Constructive identity `GLResZeroPair` inhabitant (`T17`). -/
def witnessGLResZeroPair :
    GLResZeroPair (matrixSchattenIdealPair (Fin 1 ⊕ Fin 1) ℂ) (matrixBlockProj_idem 1 1 ℂ) :=
  1

/-- Non-trivial `SU(1, 1)` hyperbolic-boost `GLRes` inhabitant (`T17`). -/
noncomputable def witnessGLResBoost :
    GLRes (matrixSchattenIdealPair (Fin 1 ⊕ Fin 1) ℂ) (matrixBlockProj_idem 1 1 ℂ) :=
  su11ToGLRes (InfoGeometry.Canonical.AtiyahDedekindFourierCocycle.hyperbolicBoost 1)

/-- Non-trivial `SU(1, 1)` hyperbolic-boost `GLResZeroPair` inhabitant (`T17`). -/
noncomputable def witnessGLResZeroPairBoost :
    GLResZeroPair (matrixSchattenIdealPair (Fin 1 ⊕ Fin 1) ℂ) (matrixBlockProj_idem 1 1 ℂ) :=
  let b := InfoGeometry.Canonical.AtiyahDedekindFourierCocycle.hyperbolicBoost 1
  ⟨su11ToGLRes b, matrixCornerUnitOfTopLeft _ (su11_topLeft_det_ne_zero b), trivial⟩

/-- Constructive `GLResCentralExt` inhabitant (`T17`). -/
noncomputable def witnessGLResCentralExt :
    GLResCentralExt (matrixSchattenIdealPair (Fin 1 ⊕ Fin 1) ℂ)
      (matrixBlockProj_idem 1 1 ℂ) witnessRelDetSystem :=
  glResCentralIncl _ _ witnessRelDetSystem (1 : ℂˣ)

lemma matrixBlockProj_star (p q : ℕ) :
    star (matrixBlockProj p q ℂ) = matrixBlockProj p q ℂ := by
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · simp only [matrixBlockProj, Matrix.star_apply, Matrix.fromBlocks_apply₁₁,
      Matrix.one_apply]
    by_cases hij : i = j <;> simp [hij, eq_comm]
  · simp [matrixBlockProj, Matrix.star_apply]
  · simp [matrixBlockProj, Matrix.star_apply]
  · simp [matrixBlockProj, Matrix.star_apply]

/-- Constructive `URes` inhabitant (`T17`). -/
def witnessURes :
    URes (matrixSchattenIdealPair (Fin 1 ⊕ Fin 1) ℂ) (matrixBlockProj_idem 1 1 ℂ)
      (matrixBlockProj_star 1 1) (fun _ => trivial) :=
  1

end ConstructiveWitnesses

end InfoGeometry.Canonical.RestrictedGroupCentralExtension
