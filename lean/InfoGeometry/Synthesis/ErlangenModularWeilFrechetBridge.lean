/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.OperatorAlgebra.SymmetryInvariants
import InfoGeometry.Optics.OperatorDerivationForms
import InfoGeometry.NCG.DerivationDifferential
import InfoGeometry.Canonical.FrechetCliffordOperatorFormBridge
import InfoGeometry.Synthesis.MixedHessianParaKahlerBridge
import InfoGeometry.Algebraic.PauliNStabilizerWeilInvariance
import InfoGeometry.Canonical.Erlangen20OperatorGeometryDatum
import InfoGeometry.Clifford.CliffordPQCayleyRotor
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum

/-!
# Erlangen unitary symmetry, Pauli Weil action, and operator derivation forms

Connects the three previously separate repository spines with zero duplication:

1. **Erlangen 2.0 Symmetry Spine** (`InfoGeometry.OperatorAlgebra.SymmetryInvariants.SymmetryAction`):
   - `unitaryConjSymmetryAction A`: genuine `SymmetryAction (unitary A) A` by unitary
     conjugation `x ↦ u x u*` over any `[Ring A] [StarRing A]`.
   - `unitaryConj_fixes_projPlus_of_comm_K`: any unitary commuting with `P.K` fixes the
     bi-Lagrangian Peirce projector `P.projPlus` of any `ParaKahlerTriple`.
2. **Pauli `n`-Qubit Weil / Stabilizer Spine** (`PauliNWeilRepresentation`, `PauliNStabilizerWeilInvariance`):
   - `pauliN_erlangen_stabilizer_fixed_point`: packages the `n`-qubit all-`Z` stabilizer
     code state as a simultaneous fixed point of `weilT`, `weilS ((1/2)^n)`, and `S T`,
     together with the strict unitary `SL(2, ℤ)` relation `(S T)³ = 1` and `S² = 1`.
3. **Fréchet Operator Derivations and Chevalley–Eilenberg forms**
   (`InfoGeometry.Optics.OperatorDerivationForms.FrechetOperatorDerivation`,
    `InfoGeometry.NCG.DerivationDifferential`):
   - `frechet_derivation_unitary_conj`: exact three-term Leibniz rule for `D (R Z R*)`.
   - `frechet_derivation_conj_equivariant`: equivariance `D (R Z R*) = R (D Z) R*` whenever
     `R` and `R*` lie in `ker D`.
   - The Maurer–Cartan cochain `θ(D) = R* D(R)` and its actual CE differential
     `dθ(D,E) = D(θ(E)) - E(θ(D)) - θ([D,E])`; the second argument is part of
     the form and its alternation is proved.
4. **Finite matrix identity**: trace of an operator anticommutator, with its
   actual `M_n(ℂ)` carrier.
-/

set_option autoImplicit false

namespace InfoGeometry.Synthesis.ErlangenModularWeilFrechetBridge

open InfoGeometry.OperatorAlgebra
open InfoGeometry.Optics.OperatorDerivationForms
open InfoGeometry.Quantization.ParaKahlerSuperGrassmannianKilling
open InfoGeometry.Synthesis.MixedHessianParaKahlerBridge
open InfoGeometry.Algebraic.FiniteWeilRepresentation
open InfoGeometry.Algebraic.PauliNWeilRepresentation
open InfoGeometry.Algebraic.PauliNStabilizerWeilInvariance
open InfoGeometry.Canonical.Erlangen20OperatorGeometryDatum
open InfoGeometry.Clifford.CliffordPQCayleyRotor
open InfoGeometry.NCG.Calculus
open InfoGeometry.Thermo.SusceptibilityOnsagerStress
open FrechetCliffordOperatorFormBridge

-- ============================================================================
-- Section 1: Erlangen `SymmetryAction` of `unitary A` on `A` & Para-Kähler
-- ============================================================================

section ErlangenUnitaryAction

variable {A : Type*} [Ring A] [StarRing A]

/-- Unitary conjugation as a ring automorphism `A ≃+* A`. -/
def unitaryConjRingEquiv (u : unitary A) : A ≃+* A where
  toFun x := (u : A) * x * star (u : A)
  invFun x := star (u : A) * x * (u : A)
  left_inv x := by
    have hL : star (u : A) * (u : A) = 1 := (Unitary.mem_iff.mp u.2).1
    calc star (u : A) * ((u : A) * x * star (u : A)) * (u : A)
        = (star (u : A) * (u : A)) * x * (star (u : A) * (u : A)) := by noncomm_ring
      _ = x := by rw [hL]; noncomm_ring
  right_inv x := by
    have hR : (u : A) * star (u : A) = 1 := (Unitary.mem_iff.mp u.2).2
    calc (u : A) * (star (u : A) * x * (u : A)) * star (u : A)
        = ((u : A) * star (u : A)) * x * ((u : A) * star (u : A)) := by noncomm_ring
      _ = x := by rw [hR]; noncomm_ring
  map_mul' x y := by
    have hL : star (u : A) * (u : A) = 1 := (Unitary.mem_iff.mp u.2).1
    calc (u : A) * (x * y) * star (u : A)
        = (u : A) * x * (star (u : A) * (u : A)) * y * star (u : A) := by
            rw [hL]; noncomm_ring
      _ = ((u : A) * x * star (u : A)) * ((u : A) * y * star (u : A)) := by
            noncomm_ring
  map_add' x y := by noncomm_ring

/-- Genuine Erlangen `SymmetryAction (unitary A) A` by unitary conjugation. -/
def unitaryConjSymmetryAction (A : Type*) [Ring A] [StarRing A] :
    SymmetryAction (unitary A) A where
  act := unitaryConjRingEquiv
  act_one x := by
    change (1 : A) * x * star (1 : A) = x
    simp
  act_mul u v x := by
    change ((u : A) * (v : A)) * x * star ((u : A) * (v : A)) =
      (u : A) * ((v : A) * x * star (v : A)) * star (u : A)
    rw [star_mul]
    noncomm_ring

/-- Any unitary matrix commuting with `P.K` fixes the bi-Lagrangian Peirce projector
    `P.projPlus` under `unitaryConjSymmetryAction`. -/
theorem unitaryConj_fixes_projPlus_of_comm_K {n : ℕ}
    (P : ParaKahlerTriple n) (u : unitary (Matrix (Fin n) (Fin n) ℝ))
    (hcomm : (u : Matrix (Fin n) (Fin n) ℝ) * P.K = P.K * (u : Matrix (Fin n) (Fin n) ℝ)) :
    (unitaryConjSymmetryAction (Matrix (Fin n) (Fin n) ℝ)).act u P.projPlus = P.projPlus := by
  have hR : (u : Matrix (Fin n) (Fin n) ℝ) * star (u : Matrix (Fin n) (Fin n) ℝ) = 1 :=
    (Unitary.mem_iff.mp u.2).2
  change (u : Matrix (Fin n) (Fin n) ℝ) * ((1 / 2 : ℝ) • (1 + P.K)) *
      star (u : Matrix (Fin n) (Fin n) ℝ) = (1 / 2 : ℝ) • (1 + P.K)
  rw [Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  calc (u : Matrix (Fin n) (Fin n) ℝ) * (1 + P.K) * star (u : Matrix (Fin n) (Fin n) ℝ)
      = ((u : Matrix (Fin n) (Fin n) ℝ) + (u : Matrix (Fin n) (Fin n) ℝ) * P.K) *
          star (u : Matrix (Fin n) (Fin n) ℝ) := by noncomm_ring
    _ = ((u : Matrix (Fin n) (Fin n) ℝ) + P.K * (u : Matrix (Fin n) (Fin n) ℝ)) *
          star (u : Matrix (Fin n) (Fin n) ℝ) := by rw [hcomm]
    _ = ((u : Matrix (Fin n) (Fin n) ℝ) * star (u : Matrix (Fin n) (Fin n) ℝ)) +
          P.K * ((u : Matrix (Fin n) (Fin n) ℝ) * star (u : Matrix (Fin n) (Fin n) ℝ)) := by
            noncomm_ring
    _ = 1 + P.K := by rw [hR, mul_one]

/-- Non-triviality / non-commutativity witness (OpenGauss T16): on `flatLegendreParaKahlerTriple 1`,
    the paracomplex involution `K` and split metric `G` strictly do not commute. -/
theorem flatLegendre1_sym_action_noncomm :
    let P := flatLegendreParaKahlerTriple 1
    P.K * P.G ≠ P.G * P.K :=
  flatLegendre1_K_mul_G_ne_G_mul_K

end ErlangenUnitaryAction

-- ============================================================================
-- Section 1b: `Erlangen20Datum`, `SkewAdjointSubalgebra`, & `OperatorIntertwiner`
-- ============================================================================

section Erlangen20UnitaryDatum

local instance localModuleEndLieRing (R V : Type*) [Ring R]
    [AddCommGroup V] [Module R V] : LieRing (Module.End R V) :=
  LieRing.ofAssociativeRing

local instance localModuleEndLieAlgebra (R V : Type*) [CommRing R]
    [AddCommGroup V] [Module R V] : LieAlgebra R (Module.End R V) :=
  LieAlgebra.ofAssociativeAlgebra

/-- Real Lie subalgebra of skew-adjoint elements `X : A` (`star X = -X`) over a
    `*-algebra` `[Ring A] [StarRing A] [Algebra ℝ A] [StarModule ℝ A]`, equipped with
    the associative commutator bracket `[X, Y] = X * Y - Y * X`. -/
structure SkewAdjointSubalgebra (A : Type*)
    [Ring A] [StarRing A] [Algebra ℝ A] [StarModule ℝ A] where
  val : A
  star_val : star val = -val

namespace SkewAdjointSubalgebra

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A] [StarModule ℝ A]

@[ext] theorem ext {X Y : SkewAdjointSubalgebra A} (h : X.val = Y.val) : X = Y := by
  cases X
  cases Y
  cases h
  rfl

instance : Zero (SkewAdjointSubalgebra A) :=
  ⟨⟨0, by simp⟩⟩

instance : Inhabited (SkewAdjointSubalgebra A) := ⟨0⟩

instance : Add (SkewAdjointSubalgebra A) :=
  ⟨fun X Y => ⟨X.val + Y.val, by rw [star_add, X.star_val, Y.star_val, neg_add]⟩⟩

instance : Neg (SkewAdjointSubalgebra A) :=
  ⟨fun X => ⟨-X.val, by rw [star_neg, X.star_val]⟩⟩

instance : Sub (SkewAdjointSubalgebra A) :=
  ⟨fun X Y => ⟨X.val - Y.val, by rw [star_sub, X.star_val, Y.star_val, neg_sub_neg, neg_sub]⟩⟩

instance : SMul ℝ (SkewAdjointSubalgebra A) :=
  ⟨fun r X => ⟨r • X.val, by rw [star_smul, star_trivial, X.star_val, smul_neg]⟩⟩

@[simp] theorem zero_val : (0 : SkewAdjointSubalgebra A).val = 0 := rfl
@[simp] theorem add_val (X Y : SkewAdjointSubalgebra A) : (X + Y).val = X.val + Y.val := rfl
@[simp] theorem neg_val (X : SkewAdjointSubalgebra A) : (-X).val = -X.val := rfl
@[simp] theorem sub_val (X Y : SkewAdjointSubalgebra A) : (X - Y).val = X.val - Y.val := rfl
@[simp] theorem smul_val (r : ℝ) (X : SkewAdjointSubalgebra A) : (r • X).val = r • X.val := rfl

instance : AddCommGroup (SkewAdjointSubalgebra A) where
  add_assoc X Y Z := ext (_root_.add_assoc X.val Y.val Z.val)
  zero_add X := ext (_root_.zero_add X.val)
  add_zero X := ext (_root_.add_zero X.val)
  neg_add_cancel X := ext (_root_.neg_add_cancel X.val)
  add_comm X Y := ext (_root_.add_comm X.val Y.val)
  sub_eq_add_neg X Y := ext (_root_.sub_eq_add_neg X.val Y.val)
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Module ℝ (SkewAdjointSubalgebra A) where
  one_smul X := ext (one_smul ℝ X.val)
  mul_smul r s X := ext (mul_smul r s X.val)
  smul_zero r := ext (smul_zero r)
  smul_add r X Y := ext (smul_add r X.val Y.val)
  add_smul r s X := ext (add_smul r s X.val)
  zero_smul X := ext (zero_smul ℝ X.val)

instance : Bracket (SkewAdjointSubalgebra A) (SkewAdjointSubalgebra A) :=
  ⟨fun X Y => ⟨X.val * Y.val - Y.val * X.val, by
    rw [star_sub, star_mul, star_mul, X.star_val, Y.star_val]
    noncomm_ring⟩⟩

@[simp] theorem lie_val (X Y : SkewAdjointSubalgebra A) :
    ⁅X, Y⁆.val = X.val * Y.val - Y.val * X.val := rfl

instance : LieRing (SkewAdjointSubalgebra A) where
  add_lie X Y Z := ext (by simp only [lie_val, add_val]; noncomm_ring)
  lie_add X Y Z := ext (by simp only [lie_val, add_val]; noncomm_ring)
  lie_self X := ext (by simp only [lie_val, sub_self, zero_val])
  leibniz_lie X Y Z := ext (by simp only [lie_val, add_val]; noncomm_ring)

instance : LieAlgebra ℝ (SkewAdjointSubalgebra A) where
  lie_smul r X Y := ext (by
    simp only [lie_val, smul_val, mul_smul_comm, smul_mul_assoc, smul_sub])

end SkewAdjointSubalgebra

/-- Right-multiplication endomorphism `Z ↦ Z * a` in `Module.End ℝ A`. -/
def mulRightEnd (A : Type*) [Ring A] [Algebra ℝ A] (a : A) : Module.End ℝ A where
  toFun z := z * a
  map_add' x y := add_mul x y a
  map_smul' r x := smul_mul_assoc r x a

@[simp] theorem mulRightEnd_apply {A : Type*} [Ring A] [Algebra ℝ A] (a z : A) :
    mulRightEnd A a z = z * a := rfl

/-- Associative multiplication subalgebra of `Module.End ℝ A` generated by all left and
    right multiplications by elements of `A`. -/
noncomputable def skewAdjointOperatorAlgebra (A : Type*) [Ring A] [Algebra ℝ A] :
    Subalgebra ℝ (Module.End ℝ A) :=
  Algebra.adjoin ℝ (Set.range (fun a : A => Algebra.lmul ℝ A a) ∪ Set.range (mulRightEnd A))

/-- Inner commutator `LieHom`: `ad(X)(Z) = X.val * Z - Z * X.val`. -/
def skewAdjointAdHom (A : Type*)
    [Ring A] [StarRing A] [Algebra ℝ A] [StarModule ℝ A] :
    SkewAdjointSubalgebra A →ₗ⁅ℝ⁆ Module.End ℝ A where
  toFun X := Algebra.lmul ℝ A X.val - mulRightEnd A X.val
  map_add' X Y := by
    ext z
    change (X.val + Y.val) * z - z * (X.val + Y.val) =
      (X.val * z - z * X.val) + (Y.val * z - z * Y.val)
    noncomm_ring
  map_smul' r X := by
    ext z
    change (r • X.val) * z - z * (r • X.val) = r • (X.val * z - z * X.val)
    rw [smul_mul_assoc, mul_smul_comm, smul_sub]
  map_lie' {X Y} := by
    ext z
    change (X.val * Y.val - Y.val * X.val) * z - z * (X.val * Y.val - Y.val * X.val) =
      (X.val * (Y.val * z - z * Y.val) - (Y.val * z - z * Y.val) * X.val) -
      (Y.val * (X.val * z - z * X.val) - (X.val * z - z * X.val) * Y.val)
    noncomm_ring

@[simp] theorem skewAdjointAdHom_apply {A : Type*}
    [Ring A] [StarRing A] [Algebra ℝ A] [StarModule ℝ A]
    (X : SkewAdjointSubalgebra A) (z : A) :
    skewAdjointAdHom A X z = X.val * z - z * X.val := rfl

theorem skewAdjointAdHom_mem_operatorAlgebra {A : Type*}
    [Ring A] [StarRing A] [Algebra ℝ A] [StarModule ℝ A]
    (X : SkewAdjointSubalgebra A) :
    skewAdjointAdHom A X ∈ skewAdjointOperatorAlgebra A := by
  change Algebra.lmul ℝ A X.val - mulRightEnd A X.val ∈ skewAdjointOperatorAlgebra A
  exact (skewAdjointOperatorAlgebra A).sub_mem
    (Algebra.subset_adjoin (Or.inl ⟨X.val, rfl⟩))
    (Algebra.subset_adjoin (Or.inr ⟨X.val, rfl⟩))

/-- `unitaryConjSymmetryAction` packaged as a full `Erlangen20Datum` over `[Algebra ℝ A]
    [StarModule ℝ A]` with `SkewAdjointSubalgebra A`, `skewAdjointAdHom`, and an
    `InvariantReadout`. -/
noncomputable def unitaryConjErlangen20Datum (A α : Type*)
    [Ring A] [StarRing A] [Algebra ℝ A] [StarModule ℝ A]
    (R : InvariantReadout (unitaryConjSymmetryAction A) α) :
    Erlangen20Datum ℝ A (SkewAdjointSubalgebra A)
      (SymmetryAction (unitary A) A)
      (InvariantReadout (unitaryConjSymmetryAction A) α) where
  operatorAlgebra := skewAdjointOperatorAlgebra A
  representation := skewAdjointAdHom A
  representation_mem := skewAdjointAdHom_mem_operatorAlgebra
  symmetryData := unitaryConjSymmetryAction A
  invariantData := R

/-- Explicit invariant readout bundle pairing an `InvariantReadout` with the invariant
    subring `invariantSubring (unitaryConjSymmetryAction A)`. -/
structure UnitaryConjInvariantBundle (A α : Type*) [Ring A] [StarRing A] where
  readout : InvariantReadout (unitaryConjSymmetryAction A) α
  fixedSubring : Subring A

/-- Constructive inhabitant of `UnitaryConjInvariantBundle A A` via the trivial constant
    readout `fun _ => 0` (distinct from genuine trace readouts below). -/
def defaultUnitaryConjInvariantBundle (A : Type*) [Ring A] [StarRing A] :
    UnitaryConjInvariantBundle A A where
  readout := InvariantReadout.mk (fun _ => 0) (fun _ _ => rfl)
  fixedSubring := invariantSubring (unitaryConjSymmetryAction A)

/-- Concrete `Matrix.trace` invariant readout under `unitaryConjSymmetryAction` on `M_n(ℂ)`. -/
noncomputable def unitaryConjTraceReadout (n : ℕ) :
    InvariantReadout (unitaryConjSymmetryAction (Matrix (Fin n) (Fin n) ℂ)) ℂ :=
  InvariantReadout.mk Matrix.trace (fun u X => by
    have hL : star (u : Matrix (Fin n) (Fin n) ℂ) * (u : Matrix (Fin n) (Fin n) ℂ) = 1 :=
      (Unitary.mem_iff.mp u.2).1
    change Matrix.trace ((u : Matrix (Fin n) (Fin n) ℂ) * X *
        star (u : Matrix (Fin n) (Fin n) ℂ)) = Matrix.trace X
    rw [Matrix.trace_mul_comm ((u : Matrix (Fin n) (Fin n) ℂ) * X)
          (star (u : Matrix (Fin n) (Fin n) ℂ)),
        ← Matrix.mul_assoc, hL, one_mul])

/-- Concrete `UnitaryConjInvariantBundle` for `M_n(ℂ)` using `Matrix.trace`. -/
noncomputable def unitaryConjMatrixInvariantBundle (n : ℕ) :
    UnitaryConjInvariantBundle (Matrix (Fin n) (Fin n) ℂ) ℂ where
  readout := unitaryConjTraceReadout n
  fixedSubring := invariantSubring (unitaryConjSymmetryAction (Matrix (Fin n) (Fin n) ℂ))

/-- Concrete `Matrix (Fin n) (Fin n) ℂ` `Erlangen20Datum` instantiated with `Matrix.trace`
    as its `InvariantReadout`. -/
noncomputable def unitaryConjMatrixErlangen20Datum (n : ℕ) :
    Erlangen20Datum ℝ (Matrix (Fin n) (Fin n) ℂ)
      (SkewAdjointSubalgebra (Matrix (Fin n) (Fin n) ℂ))
      (SymmetryAction (unitary (Matrix (Fin n) (Fin n) ℂ)) (Matrix (Fin n) (Fin n) ℂ))
      (InvariantReadout (unitaryConjSymmetryAction (Matrix (Fin n) (Fin n) ℂ)) ℂ) :=
  unitaryConjErlangen20Datum (Matrix (Fin n) (Fin n) ℂ) ℂ (unitaryConjTraceReadout n)

/-- Unitary conjugation as an `ℝ`-linear equivalence `A ≃ₗ[ℝ] A`. -/
def unitaryConjLinearEquiv {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A]
    (R : unitary A) : A ≃ₗ[ℝ] A where
  toAddEquiv := (unitaryConjRingEquiv R).toAddEquiv
  map_smul' r x := by
    change (R : A) * (r • x) * star (R : A) = r • ((R : A) * x * star (R : A))
    rw [mul_smul_comm, smul_mul_assoc]

@[simp] theorem unitaryConjLinearEquiv_apply {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A]
    (R : unitary A) (x : A) :
    unitaryConjLinearEquiv R x = (R : A) * x * star (R : A) := rfl

/-- Conjugation of a skew-adjoint generator `X` by a unitary `R` remains skew-adjoint. -/
def unitaryConjSkew {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A] [StarModule ℝ A]
    (R : unitary A) (X : SkewAdjointSubalgebra A) : SkewAdjointSubalgebra A where
  val := (R : A) * X.val * star (R : A)
  star_val := by
    rw [star_mul, star_mul, star_star, X.star_val]
    noncomm_ring

/-- `OperatorIntertwiner ℝ A A` induced by `unitaryConjLinearEquiv R`, intertwining
    `ad(X)` on the source with `ad(R * X * star R)` on the target. -/
def unitaryConjIntertwiner {A : Type*}
    [Ring A] [StarRing A] [Algebra ℝ A] [StarModule ℝ A]
    (R : unitary A) (X : SkewAdjointSubalgebra A) : OperatorIntertwiner ℝ A A where
  carrierEquiv := unitaryConjLinearEquiv R
  source := skewAdjointAdHom A X
  target := skewAdjointAdHom A (unitaryConjSkew R X)
  intertwines v := by
    have hL : star (R : A) * (R : A) = 1 := (Unitary.mem_iff.mp R.2).1
    change ((R : A) * X.val * star (R : A)) * ((R : A) * v * star (R : A)) -
        ((R : A) * v * star (R : A)) * ((R : A) * X.val * star (R : A)) =
      (R : A) * (X.val * v - v * X.val) * star (R : A)
    calc
      ((R : A) * X.val * star (R : A)) * ((R : A) * v * star (R : A)) -
          ((R : A) * v * star (R : A)) * ((R : A) * X.val * star (R : A))
          = (R : A) * X.val * (star (R : A) * (R : A)) * v * star (R : A) -
            (R : A) * v * (star (R : A) * (R : A)) * X.val * star (R : A) := by
              noncomm_ring
      _ = (R : A) * (X.val * v - v * X.val) * star (R : A) := by
            rw [hL]
            noncomm_ring

/-- `OperatorIntertwiner` showing `unitaryConjLinearEquiv u` intertwines left multiplication by
    `P.projPlus` with left multiplication by `(unitaryConjSymmetryAction _).act u P.projPlus`,
    and fixes `P.projPlus` whenever `u` commutes with `P.K`. -/
noncomputable def unitaryConjProjPlusIntertwiner {n : ℕ}
    (P : ParaKahlerTriple n) (u : unitary (Matrix (Fin n) (Fin n) ℝ)) :
    OperatorIntertwiner ℝ (Matrix (Fin n) (Fin n) ℝ) (Matrix (Fin n) (Fin n) ℝ) where
  carrierEquiv := unitaryConjLinearEquiv u
  source := Algebra.lmul ℝ (Matrix (Fin n) (Fin n) ℝ) P.projPlus
  target := Algebra.lmul ℝ (Matrix (Fin n) (Fin n) ℝ)
    ((unitaryConjSymmetryAction (Matrix (Fin n) (Fin n) ℝ)).act u P.projPlus)
  intertwines Z := by
    have hL : star (u : Matrix (Fin n) (Fin n) ℝ) * (u : Matrix (Fin n) (Fin n) ℝ) = 1 :=
      (Unitary.mem_iff.mp u.2).1
    change ((u : Matrix (Fin n) (Fin n) ℝ) * P.projPlus *
          star (u : Matrix (Fin n) (Fin n) ℝ)) *
        ((u : Matrix (Fin n) (Fin n) ℝ) * Z * star (u : Matrix (Fin n) (Fin n) ℝ)) =
      (u : Matrix (Fin n) (Fin n) ℝ) * (P.projPlus * Z) *
        star (u : Matrix (Fin n) (Fin n) ℝ)
    calc
      ((u : Matrix (Fin n) (Fin n) ℝ) * P.projPlus *
            star (u : Matrix (Fin n) (Fin n) ℝ)) *
          ((u : Matrix (Fin n) (Fin n) ℝ) * Z * star (u : Matrix (Fin n) (Fin n) ℝ))
          = (u : Matrix (Fin n) (Fin n) ℝ) * P.projPlus *
              (star (u : Matrix (Fin n) (Fin n) ℝ) * (u : Matrix (Fin n) (Fin n) ℝ)) *
              Z * star (u : Matrix (Fin n) (Fin n) ℝ) := by noncomm_ring
      _ = (u : Matrix (Fin n) (Fin n) ℝ) * (P.projPlus * Z) *
            star (u : Matrix (Fin n) (Fin n) ℝ) := by rw [hL]; noncomm_ring

theorem unitaryConjProjPlusIntertwiner_target_eq_source_of_comm_K {n : ℕ}
    (P : ParaKahlerTriple n) (u : unitary (Matrix (Fin n) (Fin n) ℝ))
    (hcomm : (u : Matrix (Fin n) (Fin n) ℝ) * P.K = P.K * (u : Matrix (Fin n) (Fin n) ℝ)) :
    (unitaryConjProjPlusIntertwiner P u).target =
      (unitaryConjProjPlusIntertwiner P u).source := by
  change Algebra.lmul ℝ (Matrix (Fin n) (Fin n) ℝ)
      ((unitaryConjSymmetryAction (Matrix (Fin n) (Fin n) ℝ)).act u P.projPlus) =
    Algebra.lmul ℝ (Matrix (Fin n) (Fin n) ℝ) P.projPlus
  rw [unitaryConj_fixes_projPlus_of_comm_K P u hcomm]

/-- Non-commutativity witness for `Matrix (Fin 2) (Fin 2) ℂ` (OpenGauss T16 / T17). -/
theorem matrix2C_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A := by
  refine ⟨!![(0 : ℂ), (1 : ℂ); (-1 : ℂ), (0 : ℂ)],
    !![(Complex.I : ℂ), 0; 0, (-Complex.I : ℂ)], ?_⟩
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h
  simp at h01
  have h2 : (2 : ℂ) * Complex.I = 0 := by linear_combination -h01
  exact Complex.I_ne_zero ((mul_eq_zero.mp h2).resolve_left (by norm_num))

/-- Non-commutativity witness for `SkewAdjointSubalgebra (Matrix (Fin 2) (Fin 2) ℂ)` and
    `Matrix (Fin 2) (Fin 2) ℂ` (OpenGauss T16 / T17). -/
theorem skewAdjointMatrix2C_noncomm_witness :
    let X : SkewAdjointSubalgebra (Matrix (Fin 2) (Fin 2) ℂ) :=
      ⟨!![(0 : ℂ), (1 : ℂ); (-1 : ℂ), (0 : ℂ)], by
        ext i j
        fin_cases i <;> fin_cases j <;> simp⟩
    let Y : SkewAdjointSubalgebra (Matrix (Fin 2) (Fin 2) ℂ) :=
      ⟨!![(Complex.I : ℂ), 0; 0, (-Complex.I : ℂ)], by
        ext i j
        fin_cases i <;> fin_cases j <;> simp⟩
    ⁅X, Y⁆ ≠ 0 ∧ X.val * Y.val ≠ Y.val * X.val := by
  intro X Y
  have hXY : X.val * Y.val ≠ Y.val * X.val := by
    intro h
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h
    simp [X, Y] at h01
    have h2 : (2 : ℂ) * Complex.I = 0 := by
      linear_combination -h01
    have hI : Complex.I = 0 := (mul_eq_zero.mp h2).resolve_left (by norm_num)
    exact Complex.I_ne_zero hI
  refine ⟨?_, hXY⟩
  intro hlie
  have hval := congrArg SkewAdjointSubalgebra.val hlie
  exact hXY (sub_eq_zero.mp hval)

end Erlangen20UnitaryDatum

-- ============================================================================
-- Section 2: Pauli `n`-Qubit Weil `SL(2, ℤ)` Stabilizer Fixed-Point Package
-- ============================================================================

section PauliWeilErlangen

/-- Combined Erlangen fixed-point & strict unitary `SL(2, ℤ)` theorem for the
    `n`-qubit all-`Z` stabilizer subgroup `zStabilizerN n ≤ PauliN n`. -/
theorem pauliN_erlangen_stabilizer_fixed_point (n : ℕ) (f : PauliN n → ℂ) :
    let M := pauliNQuadraticModule n
    let c : ℂ := (1 / 2 : ℂ) ^ n
    let C := zStabilizerN n
    (M.weilS c (M.weilS c f) = f ∧
      M.weilS c (M.weilT (M.weilS c (M.weilT (M.weilS c (M.weilT f))))) = f) ∧
    (M.weilT (codeState C) = codeState C ∧
      M.weilS c (codeState C) = codeState C ∧
      M.weilS c (M.weilT (codeState C)) = codeState C) ∧
    Fintype.card C = 2 ^ n :=
  ⟨⟨pauliN_weilS_sq_eq_id n f, pauliN_weil_ST_cube_strict n f⟩,
    zStabilizerN_SL2Z_invariant n,
    card_zStabilizerN n⟩

end PauliWeilErlangen

-- ============================================================================
-- Section 3: Fréchet Operator Derivations & Finite-Matrix Trace Pairing
-- ============================================================================

section FrechetConjugationForms

/-- Exact three-term Leibniz rule for a `FrechetOperatorDerivation ℝ A` applied to
    a conjugated operator `R * Z * star R`. -/
theorem frechet_derivation_unitary_conj
    {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [StarRing A]
    (D : FrechetOperatorDerivation ℝ A) (R Z : A) :
    D (R * Z * star R) =
      D R * Z * star R + R * D Z * star R + R * Z * D (star R) := by
  rw [D.leibniz (R * Z) (star R), D.leibniz R Z]
  noncomm_ring

/-- Exact equivariance: if `R` and `star R` lie in `ker D`, then `D` commutes with
    conjugation by `R`: `D (R * Z * star R) = R * D Z * star R`. -/
theorem frechet_derivation_conj_equivariant
    {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [StarRing A]
    (D : FrechetOperatorDerivation ℝ A) (R Z : A)
    (hR : D R = 0) (hRs : D (star R) = 0) :
    D (R * Z * star R) = R * D Z * star R := by
  rw [frechet_derivation_unitary_conj D R Z, hR, hRs]
  noncomm_ring

/-- Finite-matrix trace invariance for the operator anticommutator under
    two-sided unitary conjugation. The inputs are matrices, not differential
    forms or Clifford generators. -/
theorem matrix_anticommutator_conjugation_trace {n : ℕ}
    (R X Y : Matrix (Fin n) (Fin n) ℂ)
    (hL : star R * R = 1) :
    Matrix.trace (matrixAnticommutator (R * X * star R) (R * Y * star R)) =
      2 * Matrix.trace (X * Y) := by
  rw [matrix_trace_anticommutator]
  have hmul : (R * X * star R) * (R * Y * star R) = R * (X * Y) * star R := by
    calc (R * X * star R) * (R * Y * star R)
        = (R * X) * ((star R * R) * (Y * star R)) := by simp only [Matrix.mul_assoc]
      _ = (R * X) * (Y * star R) := by rw [hL, one_mul]
      _ = R * (X * Y) * star R := by simp only [Matrix.mul_assoc]
  rw [hmul]
  congr 1
  calc
    Matrix.trace (R * (X * Y) * star R) =
        Matrix.trace (star R * (R * (X * Y))) := by
          exact Matrix.trace_mul_comm (R * (X * Y)) (star R)
    _ = Matrix.trace ((star R * R) * (X * Y)) := by congr 1; noncomm_ring
    _ = Matrix.trace (X * Y) := by rw [hL, one_mul]

end FrechetConjugationForms

-- ============================================================================
-- Section 3b: Maurer–Cartan identities and derivation-valued forms
-- ============================================================================

section MaurerCartanFlatness

-- ----------------------------------------------------------------------------
-- Layer (a): Algebraic `NCDerivation`, `ThermodynamicOperatorDerivation`, & `CliffordAlgebra Q`
-- ----------------------------------------------------------------------------

section AlgebraicLayer

/-- Every `NCDerivation A` annihilates `1`. -/
theorem ncDerivation_map_one {A : Type*} [Ring A] (D : NCDerivation A) : D 1 = 0 := by
  have h := D.leibniz (1 : A) 1
  have h' : D 1 + 0 = D 1 + D 1 := by simp
  exact (add_left_cancel h').symm

/-- Differentiating `star R * R = 1` along any `NCDerivation A` yields
    `D (star R) = -(star R * D R * star R)`. -/
theorem derivation_star_of_unitary {A : Type*} [Ring A] [StarRing A]
    (D : NCDerivation A) {R : A}
    (hL : star R * R = 1) (hR : R * star R = 1) :
    D (star R) = -(star R * D R * star R) := by
  have h0 : D (star R) * R + star R * D R = 0 := by
    calc
      D (star R) * R + star R * D R = D (star R * R) := (D.leibniz (star R) R).symm
      _ = D 1 := by rw [hL]
      _ = 0 := ncDerivation_map_one D
  have hmul := congrArg (· * star R) h0
  rw [add_mul, zero_mul, mul_assoc, hR, mul_one] at hmul
  exact eq_neg_of_add_eq_zero_left hmul

theorem ncDerivation_star_of_mem_unitary {A : Type*} [Ring A] [StarRing A]
    (D : NCDerivation A) {R : A} (hmem : R ∈ unitary A) :
    D (star R) = -(star R * D R * star R) :=
  derivation_star_of_unitary D (Unitary.mem_iff.mp hmem).1 (Unitary.mem_iff.mp hmem).2

/-- Algebraic `Form2` Maurer–Cartan flatness identity for `NCDerivation A`:
    `D (star R * D R) = D (star R) * D R + star R * D (D R)` and
    `D (star R * D R) + (star R * D R) ^ 2 = star R * D (D R)`. -/
theorem form2_maurerCartan_flatness {A : Type*} [Ring A] [StarRing A]
    (D : NCDerivation A) {R : A}
    (hL : star R * R = 1) (hR : R * star R = 1) :
    D (star R * D R) = D (star R) * D R + star R * D (D R) ∧
      D (star R * D R) = -(star R * D R * star R) * D R + star R * D (D R) ∧
      D (star R * D R) + (star R * D R) ^ 2 = star R * D (D R) := by
  have h1 : D (star R * D R) = D (star R) * D R + star R * D (D R) :=
    D.leibniz (star R) (D R)
  have hstar := derivation_star_of_unitary D hL hR
  have h2 : D (star R * D R) = -(star R * D R * star R) * D R + star R * D (D R) := by
    rw [h1, hstar]
  have h3 : D (star R * D R) + (star R * D R) ^ 2 = star R * D (D R) := by
    rw [h2, pow_two]
    noncomm_ring
  exact ⟨h1, h2, h3⟩

/-- Restrict any `ThermodynamicOperatorDerivation A` to an `NCDerivation A`. -/
def thermoDerivationToNCDerivation {A : Type*} [Ring A] [Algebra ℝ A]
    (D : ThermodynamicOperatorDerivation A) : NCDerivation A where
  toLinearMap := D.toLinearMap.restrictScalars ℤ
  leibniz' := D.map_mul_eq

@[simp] theorem thermoDerivationToNCDerivation_apply {A : Type*} [Ring A] [Algebra ℝ A]
    (D : ThermodynamicOperatorDerivation A) (a : A) :
    thermoDerivationToNCDerivation D a = D a := rfl

theorem thermoDerivation_star_of_unitary {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A]
    (D : ThermodynamicOperatorDerivation A) {R : A}
    (hL : star R * R = 1) (hR : R * star R = 1) :
    D (star R) = -(star R * D R * star R) :=
  derivation_star_of_unitary (thermoDerivationToNCDerivation D) hL hR

theorem thermoDerivation_maurerCartan_flatness {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A]
    (D : ThermodynamicOperatorDerivation A) {R : A}
    (hL : star R * R = 1) (hR : R * star R = 1) :
    D (star R * D R) = D (star R) * D R + star R * D (D R) ∧
      D (star R * D R) = -(star R * D R * star R) * D R + star R * D (D R) ∧
      D (star R * D R) + (star R * D R) ^ 2 = star R * D (D R) :=
  form2_maurerCartan_flatness (thermoDerivationToNCDerivation D) hL hR

/-- **Clifford Cayley–Hestenes Rotor `NCDerivation` Star & Maurer–Cartan Flatness**:
    Applies directly to `cayleyRotor Q B` in `CliffordAlgebra Q` via `cayleyRotor_mem_unitary`
    with NO normed instance assumed on `CliffordAlgebra Q`. -/
theorem cayleyRotor_ncDerivation_maurerCartan_flatness
    {V : Type*} [AddCommGroup V] [Module ℝ V] (Q : QuadraticForm ℝ V)
    (D : NCDerivation (CliffordAlgebra Q)) {B : CliffordAlgebra Q}
    (hB : B ∈ bivectorSubmodule Q) (hU : IsUnit (1 + B)) :
    let R := cayleyRotor Q B
    D (star R) = -(star R * D R * star R) ∧
      D (star R * D R) = D (star R) * D R + star R * D (D R) ∧
      D (star R * D R) + (star R * D R) ^ 2 = star R * D (D R) := by
  have hmem := Unitary.mem_iff.mp (cayleyRotor_mem_unitary Q hB hU)
  have hstar := derivation_star_of_unitary D hmem.1 hmem.2
  have hflat := form2_maurerCartan_flatness D hmem.1 hmem.2
  exact ⟨hstar, hflat.1, hflat.2.2⟩

/-- **Clifford Cayley–Hestenes Rotor `ThermodynamicOperatorDerivation` Star & Flatness**:
    Identical algebraic flatness for `ThermodynamicOperatorDerivation (CliffordAlgebra Q)`
    with NO normed instance on `CliffordAlgebra Q`. -/
theorem cayleyRotor_thermoDerivation_maurerCartan_flatness
    {V : Type*} [AddCommGroup V] [Module ℝ V] (Q : QuadraticForm ℝ V)
    (D : ThermodynamicOperatorDerivation (CliffordAlgebra Q)) {B : CliffordAlgebra Q}
    (hB : B ∈ bivectorSubmodule Q) (hU : IsUnit (1 + B)) :
    let R := cayleyRotor Q B
    D (star R) = -(star R * D R * star R) ∧
      D (star R * D R) = D (star R) * D R + star R * D (D R) ∧
      D (star R * D R) + (star R * D R) ^ 2 = star R * D (D R) :=
  cayleyRotor_ncDerivation_maurerCartan_flatness Q (thermoDerivationToNCDerivation D) hB hU

end AlgebraicLayer

-- ----------------------------------------------------------------------------
-- Layer (b): Normed-algebra `FrechetOperatorDerivation ℝ A`
-- ----------------------------------------------------------------------------

section FrechetLayer

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [StarRing A]

theorem frechetDerivation_star_of_unitary
    (D : FrechetOperatorDerivation ℝ A) {R : A} (hmem : R ∈ unitary A) :
    D (star R) = -(star R * D R * star R) :=
  ncDerivation_star_of_mem_unitary (FrechetOperatorDerivation.toNCDerivation D) hmem

theorem frechetDerivation_maurerCartan_flatness
    (D : FrechetOperatorDerivation ℝ A) {R : A} (hmem : R ∈ unitary A) :
    D (star R * D R) = D (star R) * D R + star R * D (D R) ∧
      D (star R * D R) = -(star R * D R * star R) * D R + star R * D (D R) ∧
      D (star R * D R) + (star R * D R) ^ 2 = star R * D (D R) :=
  form2_maurerCartan_flatness (FrechetOperatorDerivation.toNCDerivation D)
    (Unitary.mem_iff.mp hmem).1 (Unitary.mem_iff.mp hmem).2

/-- **Two-Derivation Fréchet Maurer–Cartan Flatness Identity**:
    For any two continuous Fréchet derivations `D₁, D₂ : FrechetOperatorDerivation ℝ A` and
    unitary `R ∈ unitary A`, setting `θ(D) := star R * D R`, the Cartan curvature vanishes:
    `D₁ (θ D₂) - D₂ (θ D₁) - star R * (commutator D₁ D₂ R) = -(θ D₁ * θ D₂ - θ D₂ * θ D₁)`. -/
theorem frechetDerivation_two_maurerCartan_flatness
    (D₁ D₂ : FrechetOperatorDerivation ℝ A) {R : A} (hmem : R ∈ unitary A) :
    let θ₁ : A := star R * D₁ R
    let θ₂ : A := star R * D₂ R
    D₁ θ₂ - D₂ θ₁ - star R * FrechetOperatorDerivation.commutator D₁ D₂ R =
      -(θ₁ * θ₂ - θ₂ * θ₁) := by
  intro θ₁ θ₂
  have hs₁ : D₁ (star R) = -(star R * D₁ R * star R) :=
    frechetDerivation_star_of_unitary D₁ hmem
  have hs₂ : D₂ (star R) = -(star R * D₂ R * star R) :=
    frechetDerivation_star_of_unitary D₂ hmem
  have h12 : D₁ θ₂ = -(θ₁ * θ₂) + star R * D₁ (D₂ R) := by
    change D₁ (star R * D₂ R) = -(θ₁ * θ₂) + star R * D₁ (D₂ R)
    rw [D₁.leibniz (star R) (D₂ R), hs₁]
    simp only [θ₁, θ₂]
    noncomm_ring
  have h21 : D₂ θ₁ = -(θ₂ * θ₁) + star R * D₂ (D₁ R) := by
    change D₂ (star R * D₁ R) = -(θ₂ * θ₁) + star R * D₂ (D₁ R)
    rw [D₂.leibniz (star R) (D₁ R), hs₂]
    simp only [θ₁, θ₂]
    noncomm_ring
  rw [h12, h21, FrechetOperatorDerivation.commutator_apply]
  noncomm_ring

end FrechetLayer

-- ----------------------------------------------------------------------------
-- Layer (c): Direction-valued Chevalley–Eilenberg forms on matrix derivations
-- ----------------------------------------------------------------------------

section MatrixDerivationForms

open scoped Matrix.Norms.Operator
open InfoGeometry.NCG.DerivationDifferential

private abbrev MatrixDerivations (n : ℕ) :=
  FrechetOperatorDerivation ℝ (Matrix (Fin n) (Fin n) ℂ)

private abbrev MatrixOperatorForm1 (n : ℕ) :=
  InfoGeometry.NCG.DerivationDifferential.Form1
    (MatrixDerivations n) (Matrix (Fin n) (Fin n) ℂ)

private abbrev MatrixOperatorForm2 (n : ℕ) :=
  InfoGeometry.NCG.DerivationDifferential.Form2
    (MatrixDerivations n) (Matrix (Fin n) (Fin n) ℂ)

/-- The derivation action and its commutator bracket on `Mₙ(ℂ)`. -/
private noncomputable def matrixDerivationSystem (n : ℕ) :
    InfoGeometry.NCG.DerivationDifferential.System
      (Matrix (Fin n) (Fin n) ℂ) (MatrixDerivations n) :=
  FrechetOperatorDerivation.toDerivationDifferentialSystem
    (fun D => D)
    FrechetOperatorDerivation.commutator
    (by
      intro D E a
      simp [FrechetOperatorDerivation.commutator_apply])

/-- Directional derivative of an operator-valued function, as a genuine
    function-valued 1-cochain on the Fréchet derivation Lie algebra. -/
def unitaryForm1 {n : ℕ}
    (R : Matrix (Fin n) (Fin n) ℂ) : MatrixOperatorForm1 n :=
  fun D => D R

theorem unitaryForm1_add {n : ℕ}
    (R : Matrix (Fin n) (Fin n) ℂ) (D E : MatrixDerivations n) :
    unitaryForm1 R (D + E) = unitaryForm1 R D + unitaryForm1 R E := by
  exact FrechetOperatorDerivation.add_apply D E R

theorem unitaryForm1_smul {n : ℕ}
    (R : Matrix (Fin n) (Fin n) ℂ) (c : ℝ) (D : MatrixDerivations n) :
    unitaryForm1 R (c • D) = c • unitaryForm1 R D := by
  exact FrechetOperatorDerivation.smul_apply c D R

/-- Directional derivative of the adjoint map as a 1-cochain. -/
def unitaryStarForm1 {n : ℕ}
    (R : Matrix (Fin n) (Fin n) ℂ) : MatrixOperatorForm1 n :=
  fun D => D (star R)

theorem unitaryStarForm1_add {n : ℕ}
    (R : Matrix (Fin n) (Fin n) ℂ) (D E : MatrixDerivations n) :
    unitaryStarForm1 R (D + E) = unitaryStarForm1 R D + unitaryStarForm1 R E := by
  exact FrechetOperatorDerivation.add_apply D E (star R)

theorem unitaryStarForm1_smul {n : ℕ}
    (R : Matrix (Fin n) (Fin n) ℂ) (c : ℝ) (D : MatrixDerivations n) :
    unitaryStarForm1 R (c • D) = c • unitaryStarForm1 R D := by
  exact FrechetOperatorDerivation.smul_apply c D (star R)

/-- Left Maurer–Cartan cochain `θ(D) = R* D(R)` on matrix-valued
    Fréchet derivations. -/
def maurerCartanForm1 {n : ℕ}
    (R : Matrix (Fin n) (Fin n) ℂ) : MatrixOperatorForm1 n :=
  fun D => star R * D R

@[simp] theorem maurerCartanForm1_apply {n : ℕ}
    (R : Matrix (Fin n) (Fin n) ℂ)
    (D : MatrixDerivations n) :
    maurerCartanForm1 R D = star R * D R := rfl

/-- The Maurer–Cartan 1-cochain is linear in its derivation direction over
    `ℝ`, as required for a differential 1-form. -/
theorem maurerCartanForm1_add {n : ℕ}
    (R : Matrix (Fin n) (Fin n) ℂ) (D E : MatrixDerivations n) :
    maurerCartanForm1 R (D + E) = maurerCartanForm1 R D + maurerCartanForm1 R E := by
  change star R * ((D + E) R) = star R * D R + star R * E R
  rw [FrechetOperatorDerivation.add_apply, mul_add]

theorem maurerCartanForm1_smul {n : ℕ}
    (R : Matrix (Fin n) (Fin n) ℂ) (c : ℝ) (D : MatrixDerivations n) :
    maurerCartanForm1 R (c • D) = c • maurerCartanForm1 R D := by
  simp [maurerCartanForm1, FrechetOperatorDerivation.smul_apply,
    Algebra.mul_smul_comm]

/-- Chevalley–Eilenberg differential of the Maurer–Cartan cochain. Its two
    arguments are derivations and its bracket term is their commutator. -/
noncomputable def maurerCartanFlatnessForm2 {n : ℕ}
    (R : Matrix (Fin n) (Fin n) ℂ) : MatrixOperatorForm2 n :=
  InfoGeometry.NCG.DerivationDifferential.differential1
    (matrixDerivationSystem n) (maurerCartanForm1 R)

@[simp] theorem maurerCartanFlatnessForm2_apply {n : ℕ}
    (R : Matrix (Fin n) (Fin n) ℂ) (D E : MatrixDerivations n) :
    maurerCartanFlatnessForm2 R D E =
      D (star R * E R) - E (star R * D R) -
        star R * FrechetOperatorDerivation.commutator D E R := rfl

/-- Leibniz expansion of `dθ`: the CE differential is
    `D(R*) E(R) - E(R*) D(R)` before restricting to unitary `R`. -/
theorem maurerCartanFlatnessForm2_derivation_identity {n : ℕ}
    (R : Matrix (Fin n) (Fin n) ℂ) (D E : MatrixDerivations n) :
    maurerCartanFlatnessForm2 R D E =
      D (star R) * E R - E (star R) * D R := by
  rw [maurerCartanFlatnessForm2_apply, D.leibniz, E.leibniz,
    FrechetOperatorDerivation.commutator_apply]
  noncomm_ring

/-- Additivity in the first derivation direction. -/
theorem maurerCartanFlatnessForm2_add_left {n : ℕ}
    (R : Matrix (Fin n) (Fin n) ℂ) (D F E : MatrixDerivations n) :
    maurerCartanFlatnessForm2 R (D + F) E =
      maurerCartanFlatnessForm2 R D E + maurerCartanFlatnessForm2 R F E := by
  rw [maurerCartanFlatnessForm2_derivation_identity,
    maurerCartanFlatnessForm2_derivation_identity,
    maurerCartanFlatnessForm2_derivation_identity]
  simp only [FrechetOperatorDerivation.add_apply]
  noncomm_ring

/-- Real homogeneity in the first derivation direction. -/
theorem maurerCartanFlatnessForm2_smul_left {n : ℕ}
    (R : Matrix (Fin n) (Fin n) ℂ) (c : ℝ) (D E : MatrixDerivations n) :
    maurerCartanFlatnessForm2 R (c • D) E =
      c • maurerCartanFlatnessForm2 R D E := by
  rw [maurerCartanFlatnessForm2_derivation_identity,
    maurerCartanFlatnessForm2_derivation_identity]
  simp only [FrechetOperatorDerivation.smul_apply,
    Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_sub]

/-- Additivity in the second derivation direction. -/
theorem maurerCartanFlatnessForm2_add_right {n : ℕ}
    (R : Matrix (Fin n) (Fin n) ℂ) (D E F : MatrixDerivations n) :
    maurerCartanFlatnessForm2 R D (E + F) =
      maurerCartanFlatnessForm2 R D E + maurerCartanFlatnessForm2 R D F := by
  rw [maurerCartanFlatnessForm2_derivation_identity,
    maurerCartanFlatnessForm2_derivation_identity,
    maurerCartanFlatnessForm2_derivation_identity]
  simp only [FrechetOperatorDerivation.add_apply]
  noncomm_ring

/-- Real homogeneity in the second derivation direction. -/
theorem maurerCartanFlatnessForm2_smul_right {n : ℕ}
    (R : Matrix (Fin n) (Fin n) ℂ) (c : ℝ) (D E : MatrixDerivations n) :
    maurerCartanFlatnessForm2 R D (c • E) =
      c • maurerCartanFlatnessForm2 R D E := by
  rw [maurerCartanFlatnessForm2_derivation_identity,
    maurerCartanFlatnessForm2_derivation_identity]
  simp only [FrechetOperatorDerivation.smul_apply,
    Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_sub]

/-- The CE differential vanishes on a repeated direction. -/
theorem maurerCartanFlatnessForm2_diag_zero {n : ℕ}
    (R : Matrix (Fin n) (Fin n) ℂ) (D : MatrixDerivations n) :
    maurerCartanFlatnessForm2 R D D = 0 := by
  rw [maurerCartanFlatnessForm2_derivation_identity]
  exact sub_self _

/-- The CE differential is alternating because the derivation commutator is
    skew and the Maurer–Cartan cochain is additive in its direction. -/
theorem maurerCartanFlatnessForm2_isAlternating {n : ℕ}
    (R : Matrix (Fin n) (Fin n) ℂ) :
    InfoGeometry.NCG.DerivationDifferential.IsAlternating2
      (maurerCartanFlatnessForm2 R) := by
  apply InfoGeometry.NCG.DerivationDifferential.differential1_isAlternating2
    (matrixDerivationSystem n) (maurerCartanForm1 R)
  · intro D
    change star R * ((-D) R) = -(star R * D R)
    simp [FrechetOperatorDerivation.neg_apply]
  · intro D E
    change FrechetOperatorDerivation.commutator E D =
      -FrechetOperatorDerivation.commutator D E
    apply FrechetOperatorDerivation.ext
    intro a
    simp only [FrechetOperatorDerivation.commutator_apply,
      FrechetOperatorDerivation.neg_apply]
    abel

/-- The direction-valued Maurer–Cartan 2-cochain is the negative commutator
    of its two 1-form values on the unitary locus. -/
theorem maurerCartanFlatnessForm2_eq_commutator {n : ℕ}
    (R : Matrix (Fin n) (Fin n) ℂ)
    (hmem : R ∈ unitary (Matrix (Fin n) (Fin n) ℂ))
    (D E : MatrixDerivations n) :
    maurerCartanFlatnessForm2 R D E =
      -(maurerCartanForm1 R D * maurerCartanForm1 R E -
        maurerCartanForm1 R E * maurerCartanForm1 R D) := by
  simpa [maurerCartanFlatnessForm2_apply, maurerCartanForm1] using
    (frechetDerivation_two_maurerCartan_flatness D E hmem)

/-- Finite-carrier specialization of the two-direction Maurer–Cartan
    structural equation. -/
theorem matrix_form2_maurerCartan_flatness {n : ℕ}
    (R : Matrix (Fin n) (Fin n) ℂ)
    (hmem : R ∈ unitary (Matrix (Fin n) (Fin n) ℂ))
    (D E : MatrixDerivations n) :
    maurerCartanFlatnessForm2 R D E =
      -(maurerCartanForm1 R D * maurerCartanForm1 R E -
        maurerCartanForm1 R E * maurerCartanForm1 R D) :=
  maurerCartanFlatnessForm2_eq_commutator R hmem D E

end MatrixDerivationForms

end MaurerCartanFlatness

-- ============================================================================
-- Section 4: Axiom Footprint Verification
-- ============================================================================

#print axioms unitaryConjRingEquiv
#print axioms unitaryConjSymmetryAction
#print axioms unitaryConj_fixes_projPlus_of_comm_K
#print axioms flatLegendre1_sym_action_noncomm
#print axioms SkewAdjointSubalgebra.ext
#print axioms skewAdjointAdHom
#print axioms skewAdjointAdHom_mem_operatorAlgebra
#print axioms unitaryConjErlangen20Datum
#print axioms unitaryConjTraceReadout
#print axioms unitaryConjMatrixErlangen20Datum
#print axioms unitaryConjIntertwiner
#print axioms unitaryConjProjPlusIntertwiner
#print axioms unitaryConjProjPlusIntertwiner_target_eq_source_of_comm_K
#print axioms matrix2C_noncomm_witness
#print axioms skewAdjointMatrix2C_noncomm_witness
#print axioms pauliN_erlangen_stabilizer_fixed_point
#print axioms frechet_derivation_unitary_conj
#print axioms frechet_derivation_conj_equivariant
#print axioms matrix_anticommutator_conjugation_trace
#print axioms derivation_star_of_unitary
#print axioms form2_maurerCartan_flatness
#print axioms cayleyRotor_ncDerivation_maurerCartan_flatness
#print axioms cayleyRotor_thermoDerivation_maurerCartan_flatness
#print axioms frechetDerivation_star_of_unitary
#print axioms frechetDerivation_maurerCartan_flatness
#print axioms frechetDerivation_two_maurerCartan_flatness
#print axioms matrix_form2_maurerCartan_flatness

end InfoGeometry.Synthesis.ErlangenModularWeilFrechetBridge
