/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.RingTheory.Nilpotent.Exp
import Mathlib.Algebra.Lie.Subalgebra
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic
import InfoGeometry.OperatorAlgebra.ErlangenJaynesGromov
import InfoGeometry.Modular.DualFlowLieAlgebraBridge
import InfoGeometry.Physics.MatrixTraceBimodulePairingNative

/-!
# Noncommutative Operatorial Killing Fields and Automorphism Erlangen Closure

This module establishes the noncommutative operator-algebraic core linking:
1. Associative `R`-derivations `NoncommDerivation R A` over arbitrary (possibly noncommutative)
   rings `[CommRing R] [Ring A] [Algebra R A]`, with their canonical `LieRing` / `LieAlgebra R`
   structure, embedding into `InfoGeometry.Modular.FullLieAlgebra.Der R A`, and inner derivations
   `innerNoncommDerivation` (`ad_x(a) = x * a - a * x`);
2. Operatorial Killing fields `IsOperatorialKillingField ω g D` preserving both a linear
   functional `ω : A →ₗ[R] R` and a bilinear pairing `g : A →ₗ[R] A →ₗ[R] R`, forming the
   Lie subalgebra `operatorialKillingLieSubalgebra ω g` and satisfying
   `lieSpan_le_operatorialKilling`;
3. Automorphism group actions `autStateAction` and `autMetricAction` on functionals and metrics,
   the invariant subgroup `stateMetricAutomorphismSubgroup ω g`, `OperatorErlangenSystem`
   instantiations, conjugation equivariance `conjByAut`, Erlangen closure
   `aut_erlangen_closure_of_killing_flows`, and nilpotent exponential flows
   `expNoncommDerivation` via `Module.End.exp_mul_of_derivation`;
4. A concrete noncommutative witness on `Matrix (Fin 3) (Fin 3) ℝ` separating the Killing
   Lie algebras of the trace metric (`tr(X * Y)`, full `sl(3, ℝ)`) and the Frobenius metric
   (`tr(Xᵀ * Y)`, `so(3, ℝ) < sl(3, ℝ)`) via the shear matrix `shearXY := Matrix.single 0 1 1`;
5. Specialization to Mathlib's commutative `Derivation R A A` via `Derivation.toNoncommDerivation`
   and `commOperatorialKillingLieSubalgebra`.
-/

namespace InfoGeometry.OperatorAlgebra

universe uR uA

private theorem linearMap_map_zero {R : Type*} {M : Type*} {N : Type*}
    [Semiring R] [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    (f : M →ₗ[R] N) : f 0 = 0 :=
  f.map_zero

private theorem linearMap_map_neg {R : Type*} {M : Type*} {N : Type*}
    [Semiring R] [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    (f : M →ₗ[R] N) (x : M) : f (-x) = -f x := by
  exact f.map_neg x

private theorem linearMap_map_sub {R : Type*} {M : Type*} {N : Type*}
    [Semiring R] [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    (f : M →ₗ[R] N) (x y : M) : f (x - y) = f x - f y := by
  calc
    f (x - y) = f (x + -y) := congrArg f (sub_eq_add_neg x y)
    _ = f x + f (-y) := f.map_add' x (-y)
    _ = f x - f y := by rw [linearMap_map_neg, sub_eq_add_neg]

/-! ## 1. Noncommutative Associative Derivations and Lie Algebra Structure -/

/-- An `R`-linear associative derivation on a possibly noncommutative `R`-algebra `A`. -/
structure NoncommDerivation (R : Type uR) (A : Type uA)
    [CommRing R] [Ring A] [Algebra R A] extends A →ₗ[R] A where
  protected leibniz' (a b : A) : toLinearMap (a * b) = toLinearMap a * b + a * toLinearMap b

namespace NoncommDerivation

section Basic

variable {R : Type uR} {A : Type uA} [CommRing R] [Ring A] [Algebra R A]

instance : FunLike (NoncommDerivation R A) A A where
  coe D := D.toFun
  coe_injective D₁ D₂ h := by
    cases D₁
    cases D₂
    congr
    exact DFunLike.coe_injective h

instance instLinearMapClass : LinearMapClass (NoncommDerivation R A) R A A where
  map_add D := D.toLinearMap.map_add'
  map_smulₛₗ D := D.toLinearMap.map_smul'

attribute [coe] toLinearMap

instance instCoeOutLinearMap : CoeOut (NoncommDerivation R A) (A →ₗ[R] A) where
  coe D := D.toLinearMap

/-- See Note [custom simps projection]. -/
def Simps.apply (D : NoncommDerivation R A) : A → A := D

initialize_simps_projections NoncommDerivation (toFun → apply)

@[simp]
theorem mk_coe (f : A →ₗ[R] A) (hf) : ((⟨f, hf⟩ : NoncommDerivation R A) : A → A) = f :=
  rfl

@[simp, norm_cast]
theorem coeFn_coe (D : NoncommDerivation R A) : ⇑(D : A →ₗ[R] A) = D :=
  rfl

theorem coe_injective : Function.Injective (fun D : NoncommDerivation R A => (D : A → A)) :=
  DFunLike.coe_injective

@[ext]
theorem ext {D₁ D₂ : NoncommDerivation R A} (h : ∀ a : A, D₁ a = D₂ a) : D₁ = D₂ :=
  DFunLike.ext D₁ D₂ h

@[simp]
theorem leibniz (D : NoncommDerivation R A) (a b : A) :
    D (a * b) = D a * b + a * D b :=
  D.leibniz' a b

@[simp]
theorem map_one_eq_zero (D : NoncommDerivation R A) : D (1 : A) = 0 := by
  have h : D 1 + D 1 = D 1 + 0 := by
    calc
      D 1 + D 1 = D 1 * 1 + 1 * D 1 := by rw [mul_one, one_mul]
      _ = D (1 * 1) := (D.leibniz 1 1).symm
      _ = D 1 + 0 := by rw [mul_one, add_zero]
  exact add_left_cancel h

@[simp]
theorem map_algebraMap (D : NoncommDerivation R A) (r : R) :
    D (algebraMap R A r) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one_eq_zero, smul_zero]

private theorem noncomm_map_sub (D : NoncommDerivation R A) (x y : A) :
    D (x - y) = D x - D y :=
  linearMap_map_sub D.toLinearMap x y

instance instZero : Zero (NoncommDerivation R A) where
  zero :=
    { toLinearMap := 0
      leibniz' := fun _ _ => by rw [LinearMap.zero_apply, LinearMap.zero_apply,
        LinearMap.zero_apply, zero_mul, mul_zero, add_zero] }

@[simp]
theorem coe_zero : ⇑(0 : NoncommDerivation R A) = 0 :=
  rfl

@[simp]
theorem zero_apply (a : A) : (0 : NoncommDerivation R A) a = 0 :=
  rfl

instance : Inhabited (NoncommDerivation R A) :=
  ⟨0⟩

instance instAdd : Add (NoncommDerivation R A) where
  add D₁ D₂ :=
    { toLinearMap := D₁.toLinearMap + D₂.toLinearMap
      leibniz' := fun a b => by
        simp only [LinearMap.add_apply, coeFn_coe, leibniz]
        noncomm_ring }

@[simp]
theorem coe_add (D₁ D₂ : NoncommDerivation R A) : ⇑(D₁ + D₂) = D₁ + D₂ :=
  rfl

@[simp]
theorem add_apply (D₁ D₂ : NoncommDerivation R A) (a : A) : (D₁ + D₂) a = D₁ a + D₂ a :=
  rfl

instance instNeg : Neg (NoncommDerivation R A) where
  neg D :=
    { toLinearMap := -D.toLinearMap
      leibniz' := fun a b => by
        simp only [LinearMap.neg_apply, coeFn_coe, leibniz]
        noncomm_ring }

@[simp]
theorem coe_neg (D : NoncommDerivation R A) : ⇑(-D) = -D :=
  rfl

@[simp]
theorem neg_apply (D : NoncommDerivation R A) (a : A) : (-D) a = -D a :=
  rfl

instance instSub : Sub (NoncommDerivation R A) where
  sub D₁ D₂ :=
    { toLinearMap := D₁.toLinearMap - D₂.toLinearMap
      leibniz' := fun a b => by
        simp only [LinearMap.sub_apply, coeFn_coe, leibniz]
        noncomm_ring }

@[simp]
theorem coe_sub (D₁ D₂ : NoncommDerivation R A) : ⇑(D₁ - D₂) = D₁ - D₂ :=
  rfl

@[simp]
theorem sub_apply (D₁ D₂ : NoncommDerivation R A) (a : A) : (D₁ - D₂) a = D₁ a - D₂ a :=
  rfl

instance instSMulNat : SMul ℕ (NoncommDerivation R A) where
  smul n D :=
    { toLinearMap := n • D.toLinearMap
      leibniz' := fun a b => by
        simp only [LinearMap.smul_apply, coeFn_coe, leibniz, nsmul_add, smul_mul_assoc,
          mul_smul_comm] }

@[simp]
theorem coe_nsmul (n : ℕ) (D : NoncommDerivation R A) : ⇑(n • D) = n • ⇑D :=
  rfl

instance instSMulInt : SMul ℤ (NoncommDerivation R A) where
  smul z D :=
    { toLinearMap := z • D.toLinearMap
      leibniz' := fun a b => by
        simp only [LinearMap.smul_apply, coeFn_coe, leibniz, zsmul_add, smul_mul_assoc,
          mul_smul_comm] }

@[simp]
theorem coe_zsmul (z : ℤ) (D : NoncommDerivation R A) : ⇑(z • D) = z • ⇑D :=
  rfl

instance instSMulR : SMul R (NoncommDerivation R A) where
  smul r D :=
    { toLinearMap := r • D.toLinearMap
      leibniz' := fun a b => by
        simp only [LinearMap.smul_apply, coeFn_coe, leibniz, smul_add,
          Algebra.smul_mul_assoc, Algebra.mul_smul_comm] }

@[simp]
theorem coe_smul (r : R) (D : NoncommDerivation R A) : ⇑(r • D) = r • ⇑D :=
  rfl

@[simp]
theorem smul_apply (r : R) (D : NoncommDerivation R A) (a : A) : (r • D) a = r • D a :=
  rfl

instance instAddCommGroup : AddCommGroup (NoncommDerivation R A) :=
  coe_injective.addCommGroup _ coe_zero coe_add coe_neg coe_sub
    (fun D n => coe_nsmul n D) (fun D z => coe_zsmul z D)

/-- Coercion to functions as an `AddMonoidHom`. -/
def coeFnAddMonoidHom : NoncommDerivation R A →+ A → A where
  toFun := (↑)
  map_zero' := coe_zero
  map_add' := coe_add

instance instModule : Module R (NoncommDerivation R A) :=
  Function.Injective.module R coeFnAddMonoidHom coe_injective coe_smul

instance instBracket : Bracket (NoncommDerivation R A) (NoncommDerivation R A) where
  bracket D₁ D₂ :=
    { toLinearMap := D₁.toLinearMap.comp D₂.toLinearMap - D₂.toLinearMap.comp D₁.toLinearMap
      leibniz' := fun a b => by
        simp only [LinearMap.sub_apply, LinearMap.comp_apply, coeFn_coe]
        rw [D₂.leibniz, map_add, D₁.leibniz, D₁.leibniz,
          D₁.leibniz, map_add, D₂.leibniz, D₂.leibniz]
        noncomm_ring }

@[simp]
theorem commutator_apply (D₁ D₂ : NoncommDerivation R A) (a : A) :
    ⁅D₁, D₂⁆ a = D₁ (D₂ a) - D₂ (D₁ a) :=
  rfl

instance instLieRing : LieRing (NoncommDerivation R A) where
  add_lie d e f := by
    ext a
    simp only [commutator_apply, add_apply, map_add]
    abel
  lie_add d e f := by
    ext a
    simp only [commutator_apply, add_apply, map_add]
    abel
  lie_self d := by
    ext a
    simp only [commutator_apply, zero_apply, sub_self]
  leibniz_lie d e f := by
    ext a
    simp only [commutator_apply, add_apply]
    rw [noncomm_map_sub d, noncomm_map_sub f, noncomm_map_sub e]
    abel

instance instLieAlgebra : LieAlgebra R (NoncommDerivation R A) where
  lie_smul r d e := by
    ext a
    simp only [commutator_apply, smul_apply, map_smul, smul_sub]

/-- Forget `R`-linearity to view a `NoncommDerivation` as an unbundled `RingDerivation`. -/
def toRingDerivation (D : NoncommDerivation R A) :
    InfoGeometry.Modular.LieAlgebra.RingDerivation A where
  toFun := D
  map_add' := map_add D
  leibniz' := D.leibniz

@[simp]
theorem toRingDerivation_apply (D : NoncommDerivation R A) (a : A) :
    D.toRingDerivation a = D a :=
  rfl

end Basic

end NoncommDerivation

section AssociativeLie

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 100] LieAlgebra.ofAssociativeAlgebra

variable {R : Type uR} {A : Type uA} [CommRing R] [Ring A] [Algebra R A]

/-- Canonical Lie algebra embedding of associative `NoncommDerivation R A` into
`InfoGeometry.Modular.FullLieAlgebra.Der R A` (`LieDerivation R A A`). -/
def NoncommDerivation.toLieDerivation :
    NoncommDerivation R A →ₗ⁅R⁆ InfoGeometry.Modular.FullLieAlgebra.Der R A where
  toFun D :=
    { toLinearMap := D.toLinearMap
      leibniz' := fun a b => by
        change D (a * b - b * a) = (a * D b - D b * a) - (b * D a - D a * b)
        rw [noncomm_map_sub D, D.leibniz a b, D.leibniz b a]
        abel }
  map_add' {_ _} := by ext a; rfl
  map_smul' {_ _} := by ext a; rfl
  map_lie' {_ _} := by ext a; rfl

@[simp]
theorem NoncommDerivation.toLieDerivation_apply (D : NoncommDerivation R A) (a : A) :
    D.toLieDerivation a = D a :=
  rfl

theorem NoncommDerivation.toLieDerivation_injective :
    Function.Injective (NoncommDerivation.toLieDerivation (R := R) (A := A)) := by
  intro D₁ D₂ h
  ext a
  exact DFunLike.congr_fun h a

/-- The inner derivation `ad_x(a) = x * a - a * x` as a Lie algebra homomorphism from the
associative Lie algebra `A` into `NoncommDerivation R A`. -/
def innerNoncommDerivation : A →ₗ⁅R⁆ NoncommDerivation R A where
  toFun x :=
    { toLinearMap :=
        { toFun := fun a => x * a - a * x
          map_add' := fun a b => by noncomm_ring
          map_smul' := fun r a => by
            dsimp
            rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_sub] }
      leibniz' := fun a b => by dsimp; noncomm_ring }
  map_add' {x y} := by ext a; dsimp; noncomm_ring
  map_smul' {r x} := by
    ext a
    dsimp
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_sub]
  map_lie' {x y} := by
    ext a
    change (x * y - y * x) * a - a * (x * y - y * x) =
      (x * (y * a - a * y) - (y * a - a * y) * x) -
      (y * (x * a - a * x) - (x * a - a * x) * y)
    noncomm_ring

@[simp]
theorem innerNoncommDerivation_apply (x a : A) :
    innerNoncommDerivation (R := R) x a = x * a - a * x :=
  rfl

theorem toLieDerivation_innerNoncommDerivation (x : A) :
    (innerNoncommDerivation (R := R) x).toLieDerivation = LieDerivation.ad R A x := by
  ext a
  simp [LieRing.of_associative_ring_bracket]

theorem innerNoncommDerivation_toRingDerivation (x : A) :
    (innerNoncommDerivation (R := R) x).toRingDerivation =
      InfoGeometry.Modular.LieAlgebra.modularDerivation x :=
  rfl

theorem innerNoncommDerivation_eq_zero_iff (x : A) :
    innerNoncommDerivation (R := R) x = 0 ↔ ∀ a : A, a * x = x * a := by
  constructor
  · intro h a
    have ha := DFunLike.congr_fun h a
    change x * a - a * x = 0 at ha
    exact (sub_eq_zero.mp ha).symm
  · intro h
    ext a
    change x * a - a * x = 0
    exact sub_eq_zero.mpr (h a).symm

theorem innerNoncommDerivation_eq_zero_iff_mem_center (x : A) :
    innerNoncommDerivation (R := R) x = 0 ↔ x ∈ Subalgebra.center R A := by
  rw [Subalgebra.mem_center_iff]
  constructor
  · intro h a
    have ha := DFunLike.congr_fun h a
    simp only [innerNoncommDerivation_apply, NoncommDerivation.zero_apply, sub_eq_zero] at ha
    exact ha.symm
  · intro h
    ext a
    simp only [innerNoncommDerivation_apply, NoncommDerivation.zero_apply, sub_eq_zero]
    exact (h a).symm

theorem innerDeriv_bracket (x y : A) :
    innerNoncommDerivation (R := R) ⁅x, y⁆ =
      ⁅innerNoncommDerivation (R := R) x, innerNoncommDerivation (R := R) y⁆ :=
  innerNoncommDerivation.map_lie (x := x) (y := y)

end AssociativeLie

/-! ## 2. Operatorial Killing Fields and Killing Lie Subalgebra -/

section KillingSubalgebra

variable {R : Type uR} {A : Type uA} [CommRing R] [Ring A] [Algebra R A]

/-- An associative derivation `D` is an operatorial Killing field with respect to a linear
functional `ω` and a bilinear metric `g` if `D` annihilates `ω` and acts skew-symmetrically
for `g`. -/
def IsOperatorialKillingField
    (ω : A →ₗ[R] R) (g : A →ₗ[R] A →ₗ[R] R) (D : NoncommDerivation R A) : Prop :=
  (∀ a : A, ω (D a) = 0) ∧ (∀ x y : A, g (D x) y + g x (D y) = 0)

/-- The Lie subalgebra of operatorial Killing fields preserving `(ω, g)`. -/
def operatorialKillingLieSubalgebra
    (ω : A →ₗ[R] R) (g : A →ₗ[R] A →ₗ[R] R) : LieSubalgebra R (NoncommDerivation R A) where
  carrier := {D | IsOperatorialKillingField ω g D}
  zero_mem' := ⟨fun a => by simp, fun x y => by simp⟩
  add_mem' {D₁ D₂} h₁ h₂ := by
    refine ⟨fun a => ?_, fun x y => ?_⟩
    · simp [h₁.1 a, h₂.1 a]
    · calc
        g ((D₁ + D₂) x) y + g x ((D₁ + D₂) y)
          = (g (D₁ x) y + g x (D₁ y)) + (g (D₂ x) y + g x (D₂ y)) := by
            simp only [NoncommDerivation.add_apply, map_add, LinearMap.add_apply]
            abel
        _ = 0 + 0 := by rw [h₁.2 x y, h₂.2 x y]
        _ = 0 := add_zero 0
  smul_mem' r {D} hD := by
    refine ⟨fun a => ?_, fun x y => ?_⟩
    · simp [hD.1 a]
    · calc
        g ((r • D) x) y + g x ((r • D) y)
          = r • (g (D x) y + g x (D y)) := by
            simp only [NoncommDerivation.smul_apply, map_smul, LinearMap.smul_apply, smul_add]
        _ = r • 0 := by rw [hD.2 x y]
        _ = 0 := smul_zero r
  lie_mem' {D₁ D₂} h₁ h₂ := by
    refine ⟨fun a => ?_, fun x y => ?_⟩
    · change ω (D₁ (D₂ a) - D₂ (D₁ a)) = 0
      rw [linearMap_map_sub ω, h₁.1 (D₂ a), h₂.1 (D₁ a), sub_self]
    · have ha : g (D₁ (D₂ x)) y = -g (D₂ x) (D₁ y) := eq_neg_of_add_eq_zero_left (h₁.2 (D₂ x) y)
      have hb : g (D₂ x) (D₁ y) = -g x (D₂ (D₁ y)) := eq_neg_of_add_eq_zero_left (h₂.2 x (D₁ y))
      have hc : g (D₂ (D₁ x)) y = -g (D₁ x) (D₂ y) := eq_neg_of_add_eq_zero_left (h₂.2 (D₁ x) y)
      have hd : g (D₁ x) (D₂ y) = -g x (D₁ (D₂ y)) := eq_neg_of_add_eq_zero_left (h₁.2 x (D₂ y))
      simp only [NoncommDerivation.commutator_apply]
      rw [linearMap_map_sub g, linearMap_map_sub (g x), LinearMap.sub_apply, ha, hb, hc, hd]
      abel

@[simp]
theorem mem_operatorialKillingLieSubalgebra_iff
    (ω : A →ₗ[R] R) (g : A →ₗ[R] A →ₗ[R] R) (D : NoncommDerivation R A) :
    D ∈ operatorialKillingLieSubalgebra ω g ↔ IsOperatorialKillingField ω g D :=
  Iff.rfl

/-- The Lie subalgebra generated by any family of operatorial Killing fields lies inside
`operatorialKillingLieSubalgebra ω g`. -/
theorem lieSpan_le_operatorialKilling
    (ω : A →ₗ[R] R) (g : A →ₗ[R] A →ₗ[R] R) (S : Set (NoncommDerivation R A))
    (hS : ∀ D ∈ S, IsOperatorialKillingField ω g D) :
    LieSubalgebra.lieSpan R (NoncommDerivation R A) S ≤ operatorialKillingLieSubalgebra ω g :=
  LieSubalgebra.lieSpan_le.mpr hS

/-- Choice-free elementwise version of `lieSpan_le_operatorialKilling` (avoids `LieSubalgebra`'s
`CompleteLattice.toLE` `Classical.choice` dependency). -/
theorem mem_operatorialKilling_of_mem_lieSpan
    (ω : A →ₗ[R] R) (g : A →ₗ[R] A →ₗ[R] R) (S : Set (NoncommDerivation R A))
    (hS : ∀ D ∈ S, IsOperatorialKillingField ω g D)
    {D : NoncommDerivation R A}
    (hD : D ∈ LieSubalgebra.lieSpan R (NoncommDerivation R A) S) :
    D ∈ operatorialKillingLieSubalgebra ω g :=
  Submodule.mem_sInf.mp hD (operatorialKillingLieSubalgebra ω g).toSubmodule
    ⟨operatorialKillingLieSubalgebra ω g, hS, rfl⟩

theorem innerDeriv_bracket_sub (x y : A) :
    innerNoncommDerivation (R := R) (x * y - y * x) =
      ⁅innerNoncommDerivation (R := R) x, innerNoncommDerivation (R := R) y⁆ := by
  ext a
  simp only [innerNoncommDerivation_apply, NoncommDerivation.commutator_apply]
  noncomm_ring

/-- The state centralizer subalgebra of elements `h : A` satisfying `ω (h * a) = ω (a * h)`
for all `a : A`. -/
def stateCentralizer (ω : A →ₗ[R] R) : Subalgebra R A where
  carrier := {h : A | ∀ a : A, ω (h * a) = ω (a * h)}
  one_mem' a := by rw [one_mul, mul_one]
  mul_mem' {h₁ h₂} hh₁ hh₂ a := by
    calc
      ω (h₁ * h₂ * a) = ω (h₁ * (h₂ * a)) := by rw [mul_assoc]
      _ = ω (h₂ * a * h₁) := hh₁ (h₂ * a)
      _ = ω (h₂ * (a * h₁)) := by rw [mul_assoc]
      _ = ω (a * h₁ * h₂) := hh₂ (a * h₁)
      _ = ω (a * (h₁ * h₂)) := by rw [mul_assoc]
  zero_mem' a := by rw [zero_mul, mul_zero]
  add_mem' {h₁ h₂} hh₁ hh₂ a := by
    rw [add_mul, mul_add, map_add, map_add, hh₁ a, hh₂ a]
  algebraMap_mem' r a := by
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]

@[simp]
theorem mem_stateCentralizer_iff (ω : A →ₗ[R] R) (h : A) :
    h ∈ stateCentralizer ω ↔ ∀ a : A, ω (h * a) = ω (a * h) :=
  Iff.rfl

/-- The GNS-style bilinear pairing `(x, y) ↦ ω (x * y)` induced by a linear functional `ω`. -/
def gnsBilinear (ω : A →ₗ[R] R) : A →ₗ[R] A →ₗ[R] R where
  toFun x := ω.comp (LinearMap.mul R A x)
  map_add' x₁ x₂ := by
    ext y
    simp
  map_smul' r x := by
    ext y
    simp

@[simp]
theorem gnsBilinear_apply (ω : A →ₗ[R] R) (x y : A) :
    gnsBilinear ω x y = ω (x * y) :=
  rfl

/-- Every element `h` of the state centralizer `stateCentralizer ω` generates an inner
operatorial Killing field for both `ω` and `gnsBilinear ω`. -/
theorem innerDeriv_mem_killing_of_mem_stateCentralizer
    (ω : A →ₗ[R] R) {h : A} (hh : h ∈ stateCentralizer ω) :
    innerNoncommDerivation (R := R) h ∈
      operatorialKillingLieSubalgebra ω (gnsBilinear ω) := by
  refine ⟨fun a => ?_, fun x y => ?_⟩
  · change ω (h * a - a * h) = 0
    rw [linearMap_map_sub ω, hh a, sub_self]
  · change ω ((h * x - x * h) * y) + ω (x * (h * y - y * h)) = 0
    rw [sub_mul, mul_sub, linearMap_map_sub ω, linearMap_map_sub ω]
    have hxy : ω (h * (x * y)) = ω ((x * y) * h) := hh (x * y)
    rw [← mul_assoc h x y] at hxy
    have hmid : ω (x * h * y) = ω (x * (h * y)) := by rw [mul_assoc]
    rw [hxy, hmid, mul_assoc x y h]
    abel

/-- For any associative derivation, invariance of the functional is equivalent to
skewness for the bilinear pairing it induces. No trace, positivity, or
nondegeneracy assumption on the functional is needed. -/
theorem derivation_state_invariance_iff_gns_skew
    (ω : A →ₗ[R] R) (D : NoncommDerivation R A) :
    (∀ a : A, ω (D a) = 0) ↔
      ∀ x y : A, gnsBilinear ω (D x) y + gnsBilinear ω x (D y) = 0 := by
  constructor
  · intro hω x y
    have hxy := hω (x * y)
    rw [D.leibniz] at hxy
    change ω (D x * y + x * D y) = 0 at hxy
    rw [ω.map_add] at hxy
    change ω (D x * y) + ω (x * D y) = 0
    exact hxy
  · intro hskew a
    have h := hskew 1 a
    change ω (D 1 * a) + ω (1 * D a) = 0 at h
    rw [D.map_one_eq_zero, zero_mul, linearMap_map_zero ω, zero_add, one_mul] at h
    exact h

/-- A generator is cyclic for `ω` exactly when its inner commutator is skew for
the induced pairing. This pointwise formulation avoids introducing any
additional completion, quotient, or topology on the noncommutative carrier. -/
theorem cyclic_generator_iff_commutator_gns_skew
    (ω : A →ₗ[R] R) (h : A) :
    (∀ a : A, ω (h * a) = ω (a * h)) ↔
      ∀ x y : A,
        gnsBilinear ω (h * x - x * h) y +
          gnsBilinear ω x (h * y - y * h) = 0 := by
  constructor
  · intro hh x y
    change ω ((h * x - x * h) * y) + ω (x * (h * y - y * h)) = 0
    rw [sub_mul, mul_sub, linearMap_map_sub ω, linearMap_map_sub ω]
    have hxy : ω (h * (x * y)) = ω ((x * y) * h) := hh (x * y)
    rw [← mul_assoc h x y] at hxy
    rw [hxy]
    simp only [mul_assoc]
    abel
  · intro hskew a
    have h1 := hskew 1 a
    change ω ((h * 1 - 1 * h) * a) + ω (1 * (h * a - a * h)) = 0 at h1
    rw [mul_one, one_mul, sub_self, zero_mul, linearMap_map_zero ω, zero_add, one_mul] at h1
    rw [linearMap_map_sub ω] at h1
    exact sub_eq_zero.mp h1

end KillingSubalgebra

/-! ## 3. Automorphism Group Actions, Subgroup, and Erlangen Closure -/

section AutomorphismErlangen

variable {R : Type uR} {A : Type uA} [CommRing R] [Ring A] [Algebra R A]

/-- Pull back a linear functional along the inverse of an algebra automorphism so that
`A ≃ₐ[R] A` acts from the left. -/
def pullbackAutFunctional (α : A ≃ₐ[R] A) (ω : A →ₗ[R] R) : A →ₗ[R] R :=
  ω.comp α.symm.toLinearMap

@[simp]
theorem pullbackAutFunctional_apply (α : A ≃ₐ[R] A) (ω : A →ₗ[R] R) (a : A) :
    pullbackAutFunctional α ω a = ω (α.symm a) :=
  rfl

/-- The algebraic state centralizer is transported by the inverse-pullback
functional action: `x` centralizes `ω ∘ α⁻¹` exactly when `α⁻¹ x`
centralizes `ω`. This is a purely algebraic statement about linear
functionals; it does not assert normality, positivity, or a von Neumann
modular-flow realization. -/
theorem mem_stateCentralizer_pullbackAutFunctional_iff
    (α : A ≃ₐ[R] A) (ω : A →ₗ[R] R) (x : A) :
    x ∈ stateCentralizer (pullbackAutFunctional α ω) ↔
      α.symm x ∈ stateCentralizer ω := by
  rw [mem_stateCentralizer_iff, mem_stateCentralizer_iff]
  constructor
  · intro hx a
    have h := hx (α a)
    simpa [pullbackAutFunctional_apply] using h
  · intro hx a
    have h := hx (α.symm a)
    simpa [pullbackAutFunctional_apply] using h

/-- Triviality of this algebraic state centralizer is invariant under the
automorphism action on functionals. Scalars are fixed because an algebra
equivalence commutes with the algebra map. -/
theorem stateCentralizer_is_scalar_iff_pullbackAutFunctional
    (α : A ≃ₐ[R] A) (ω : A →ₗ[R] R) :
    (∀ x : A, x ∈ stateCentralizer ω ↔ ∃ r : R, x = algebraMap R A r) ↔
    (∀ x : A, x ∈ stateCentralizer (pullbackAutFunctional α ω) ↔
      ∃ r : R, x = algebraMap R A r) := by
  constructor
  · intro h x
    rw [mem_stateCentralizer_pullbackAutFunctional_iff]
    constructor
    · intro hx
      rcases (h (α.symm x)).mp hx with ⟨r, hr⟩
      exact ⟨r, by
        calc
          x = α (α.symm x) := by simp
          _ = α (algebraMap R A r) := congrArg α hr
          _ = algebraMap R A r := α.commutes r⟩
    · rintro ⟨r, hr⟩
      apply (h (α.symm x)).mpr
      refine ⟨r, ?_⟩
      calc
        α.symm x = α.symm (algebraMap R A r) := by rw [hr]
        _ = algebraMap R A r := α.symm.commutes r
  · intro h x
    constructor
    · intro hx
      have hy : α x ∈ stateCentralizer (pullbackAutFunctional α ω) := by
        rw [mem_stateCentralizer_pullbackAutFunctional_iff]
        simpa using hx
      rcases (h (α x)).mp hy with ⟨r, hr⟩
      exact ⟨r, by
        calc
          x = α.symm (α x) := by simp
          _ = α.symm (algebraMap R A r) := congrArg α.symm hr
          _ = algebraMap R A r := α.symm.commutes r⟩
    · rintro ⟨r, rfl⟩
      exact (stateCentralizer ω).algebraMap_mem r

/-- A functional with a scalar algebraic state centralizer cannot lie in the
same inverse-pullback automorphism orbit as one with a non-scalar centralizer.
This is the algebraic orbit obstruction; no positivity, normality, topology,
or von Neumann factor hypothesis is part of this statement. -/
theorem no_pullbackAutFunctional_orbit_of_centralizer_scalar_mismatch
    (α : A ≃ₐ[R] A) (ω ψ : A →ₗ[R] R)
    (hω : ∀ x : A, x ∈ stateCentralizer ω ↔ ∃ r : R, x = algebraMap R A r)
    (hψ : ∃ x : A, x ∈ stateCentralizer ψ ∧
      ¬ ∃ r : R, x = algebraMap R A r)
    (hOrbit : ψ = pullbackAutFunctional α ω) : False := by
  have hTransport :=
    (stateCentralizer_is_scalar_iff_pullbackAutFunctional (α := α) (ω := ω)).mp hω
  rw [← hOrbit] at hTransport
  rcases hψ with ⟨x, hx, hnotScalar⟩
  exact hnotScalar ((hTransport x).mp hx)

/-- Pull back a bilinear metric along the inverse of an algebra automorphism on both slots. -/
def pullbackAutBilinear (α : A ≃ₐ[R] A) (g : A →ₗ[R] A →ₗ[R] R) : A →ₗ[R] A →ₗ[R] R where
  toFun x := (g (α.symm x)).comp α.symm.toLinearMap
  map_add' x₁ x₂ := by
    ext y
    simp
  map_smul' r x := by
    ext y
    simp

@[simp]
theorem pullbackAutBilinear_apply (α : A ≃ₐ[R] A) (g : A →ₗ[R] A →ₗ[R] R) (x y : A) :
    pullbackAutBilinear α g x y = g (α.symm x) (α.symm y) :=
  rfl

/-- Left multiplicative action of `A ≃ₐ[R] A` on linear functionals `A →ₗ[R] R`. -/
@[instance_reducible]
def autStateAction : MulAction (A ≃ₐ[R] A) (A →ₗ[R] R) where
  smul := pullbackAutFunctional
  one_smul ω := by ext a; rfl
  mul_smul α β ω := by ext a; rfl

/-- Left multiplicative action of `A ≃ₐ[R] A` on bilinear metrics `A →ₗ[R] A →ₗ[R] R`. -/
@[instance_reducible]
def autMetricAction : MulAction (A ≃ₐ[R] A) (A →ₗ[R] A →ₗ[R] R) where
  smul := pullbackAutBilinear
  one_smul g := by ext x y; rfl
  mul_smul α β g := by ext x y; rfl

/-- The subgroup of algebra automorphisms preserving both the functional `ω` and the metric `g`. -/
def stateMetricAutomorphismSubgroup
    (ω : A →ₗ[R] R) (g : A →ₗ[R] A →ₗ[R] R) : Subgroup (A ≃ₐ[R] A) where
  carrier := {α | (∀ a : A, ω (α a) = ω a) ∧ (∀ x y : A, g (α x) (α y) = g x y)}
  one_mem' := ⟨fun _ => rfl, fun _ _ => rfl⟩
  mul_mem' {α β} hα hβ :=
    ⟨fun a => by change ω (α (β a)) = ω a; rw [hα.1 (β a), hβ.1 a],
     fun x y => by change g (α (β x)) (α (β y)) = g x y; rw [hα.2 (β x) (β y), hβ.2 x y]⟩
  inv_mem' {α} hα :=
    ⟨fun a => by
       change ω (α.symm a) = ω a
       rw [← hα.1 (α.symm a), α.apply_symm_apply],
     fun x y => by
       change g (α.symm x) (α.symm y) = g x y
       rw [← hα.2 (α.symm x) (α.symm y), α.apply_symm_apply, α.apply_symm_apply]⟩

@[simp]
theorem mem_stateMetricAutomorphismSubgroup_iff
    (ω : A →ₗ[R] R) (g : A →ₗ[R] A →ₗ[R] R) (α : A ≃ₐ[R] A) :
    α ∈ stateMetricAutomorphismSubgroup ω g ↔
      (∀ a : A, ω (α a) = ω a) ∧ (∀ x y : A, g (α x) (α y) = g x y) :=
  Iff.rfl

theorem mem_stateMetricAutomorphismSubgroup_iff_smul
    (ω : A →ₗ[R] R) (g : A →ₗ[R] A →ₗ[R] R) (α : A ≃ₐ[R] A) :
    α ∈ stateMetricAutomorphismSubgroup ω g ↔
      autStateAction.smul α ω = ω ∧ autMetricAction.smul α g = g := by
  constructor
  · intro hα
    refine ⟨?_, ?_⟩
    · ext a
      change ω (α.symm a) = ω a
      rw [← hα.1 (α.symm a), α.apply_symm_apply]
    · ext x y
      change g (α.symm x) (α.symm y) = g x y
      rw [← hα.2 (α.symm x) (α.symm y), α.apply_symm_apply, α.apply_symm_apply]
  · rintro ⟨hω, hg⟩
    refine ⟨fun a => ?_, fun x y => ?_⟩
    · have ha := congrArg (fun φ : A →ₗ[R] R => φ (α a)) hω
      change ω (α.symm (α a)) = ω (α a) at ha
      rw [α.symm_apply_apply] at ha
      exact ha.symm
    · have hxy := congrArg (fun B : A →ₗ[R] A →ₗ[R] R => B (α x) (α y)) hg
      change g (α.symm (α x)) (α.symm (α y)) = g (α x) (α y) at hxy
      rw [α.symm_apply_apply, α.symm_apply_apply] at hxy
      exact hxy.symm

/-- Canonical `OperatorErlangenSystem` of the full algebra automorphism group `A ≃ₐ[R] A`. -/
def autOperatorErlangenSystem (R : Type uR) (A : Type uA)
    [CommRing R] [Ring A] [Algebra R A] :
    ErlangenJaynesGromov.OperatorErlangenSystem R A (A ≃ₐ[R] A) where
  act α := α.toAlgHom
  act_one _ := rfl
  act_mul _ _ _ := rfl

/-- Restricted `OperatorErlangenSystem` of `(ω, g)`-preserving automorphisms. -/
def stateMetricErlangenSystem
    (ω : A →ₗ[R] R) (g : A →ₗ[R] A →ₗ[R] R) :
    ErlangenJaynesGromov.OperatorErlangenSystem R A (stateMetricAutomorphismSubgroup ω g) where
  act α := (α : A ≃ₐ[R] A).toAlgHom
  act_one _ := rfl
  act_mul _ _ _ := rfl

private theorem algEquiv_map_zero {R : Type*} {A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (α : A ≃ₐ[R] A) : α 0 = 0 := by
  have h : α 0 + α 0 = α 0 + 0 := by
    rw [← map_add α 0 0, add_zero, add_zero]
  exact add_left_cancel h

private theorem algEquiv_map_neg {R : Type*} {A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (α : A ≃ₐ[R] A) (x : A) : α (-x) = -α x := by
  apply eq_neg_of_add_eq_zero_left
  rw [← map_add α (-x) x, neg_add_cancel, algEquiv_map_zero α]

private theorem algEquiv_map_sub {R : Type*} {A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (α : A ≃ₐ[R] A) (x y : A) : α (x - y) = α x - α y := by
  rw [sub_eq_add_neg, map_add α x (-y), algEquiv_map_neg α y, ← sub_eq_add_neg]

/-- Conjugation action of an algebra automorphism `α : A ≃ₐ[R] A` on `NoncommDerivation R A`
as a Lie algebra isomorphism. -/
def conjByAut (α : A ≃ₐ[R] A) :
    NoncommDerivation R A ≃ₗ⁅R⁆ NoncommDerivation R A where
  toFun D :=
    { toLinearMap := α.toLinearMap.comp (D.toLinearMap.comp α.symm.toLinearMap)
      leibniz' := fun a b => by
        simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, NoncommDerivation.coeFn_coe,
          map_mul, NoncommDerivation.leibniz, map_add, α.apply_symm_apply] }
  invFun D :=
    { toLinearMap := α.symm.toLinearMap.comp (D.toLinearMap.comp α.toLinearMap)
      leibniz' := fun a b => by
        simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, NoncommDerivation.coeFn_coe,
          map_mul, NoncommDerivation.leibniz, map_add, α.symm_apply_apply] }
  left_inv D := by
    ext a
    change α.symm (α (D (α.symm (α a)))) = D a
    rw [α.symm_apply_apply, α.symm_apply_apply]
  right_inv D := by
    ext a
    change α (α.symm (D (α (α.symm a)))) = D a
    rw [α.apply_symm_apply, α.apply_symm_apply]
  map_add' D₁ D₂ := by
    ext a
    change α ((D₁ + D₂) (α.symm a)) = α (D₁ (α.symm a)) + α (D₂ (α.symm a))
    rw [NoncommDerivation.add_apply]
    exact α.map_add _ _
  map_smul' r D := by
    ext a
    change α (r • D (α.symm a)) = r • α (D (α.symm a))
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, α.commutes]
  map_lie' {D₁ D₂} := by
    ext a
    change α (D₁ (D₂ (α.symm a)) - D₂ (D₁ (α.symm a))) =
      α (D₁ (α.symm (α (D₂ (α.symm a))))) - α (D₂ (α.symm (α (D₁ (α.symm a)))))
    rw [algEquiv_map_sub α, α.symm_apply_apply, α.symm_apply_apply]

@[simp]
theorem conjByAut_apply (α : A ≃ₐ[R] A) (D : NoncommDerivation R A) (a : A) :
    conjByAut α D a = α (D (α.symm a)) :=
  rfl

theorem conjByAut_mem_operatorialKillingLieSubalgebra
    (ω : A →ₗ[R] R) (g : A →ₗ[R] A →ₗ[R] R)
    {α : A ≃ₐ[R] A} (hα : α ∈ stateMetricAutomorphismSubgroup ω g)
    {D : NoncommDerivation R A} (hD : D ∈ operatorialKillingLieSubalgebra ω g) :
    conjByAut α D ∈ operatorialKillingLieSubalgebra ω g := by
  refine ⟨fun a => ?_, fun x y => ?_⟩
  · simp only [conjByAut_apply, hα.1 (D (α.symm a)), hD.1 (α.symm a)]
  · have hx : g (α (D (α.symm x))) y = g (D (α.symm x)) (α.symm y) := by
      conv_lhs => rw [← α.apply_symm_apply y]
      exact hα.2 (D (α.symm x)) (α.symm y)
    have hy : g x (α (D (α.symm y))) = g (α.symm x) (D (α.symm y)) := by
      conv_lhs => rw [← α.apply_symm_apply x]
      exact hα.2 (α.symm x) (D (α.symm y))
    change g (α (D (α.symm x))) y + g x (α (D (α.symm y))) = 0
    rw [hx, hy]
    exact hD.2 (α.symm x) (α.symm y)

/-- Erlangen closure: any family of `(ω, g)`-preserving automorphisms generates a subgroup
contained in `stateMetricAutomorphismSubgroup ω g`.
Note: Mathlib's `Subgroup.closure` (`sInf` in `CompleteLattice (Subgroup G)`) itself depends on
`Classical.choice`; see `evalAutWord_mem_stateMetricAutomorphismSubgroup` below for a completely
choice-free finite-word Erlangen closure theorem. -/
theorem aut_erlangen_closure_of_killing_flows
    (ω : A →ₗ[R] R) (g : A →ₗ[R] A →ₗ[R] R) (S : Set (A ≃ₐ[R] A))
    (hS : ∀ α ∈ S, (∀ a : A, ω (α a) = ω a) ∧ (∀ x y : A, g (α x) (α y) = g x y)) :
    Subgroup.closure S ≤ stateMetricAutomorphismSubgroup ω g := by
  rw [Subgroup.closure_le]
  exact hS

/-- Choice-free evaluation of a finite signed word of generators (`true` = `α`, `false` = `α⁻¹`)
in `A ≃ₐ[R] A`. -/
def evalAutWord (w : List ((A ≃ₐ[R] A) × Bool)) : A ≃ₐ[R] A :=
  w.foldr (fun p acc => cond p.2 p.1 p.1⁻¹ * acc) 1

/-- Choice-free constructive Erlangen closure: every finite signed word in `(ω, g)`-preserving
automorphisms lies in `stateMetricAutomorphismSubgroup ω g`. -/
theorem evalAutWord_mem_stateMetricAutomorphismSubgroup
    (ω : A →ₗ[R] R) (g : A →ₗ[R] A →ₗ[R] R) (S : Set (A ≃ₐ[R] A))
    (hS : ∀ α ∈ S, (∀ a : A, ω (α a) = ω a) ∧ (∀ x y : A, g (α x) (α y) = g x y))
    (w : List ((A ≃ₐ[R] A) × Bool)) (hw : ∀ p ∈ w, p.1 ∈ S) :
    evalAutWord w ∈ stateMetricAutomorphismSubgroup ω g := by
  induction w with
  | nil => exact (stateMetricAutomorphismSubgroup ω g).one_mem
  | cons p ws ih =>
    have hp : p.1 ∈ stateMetricAutomorphismSubgroup ω g :=
      hS p.1 (hw p List.mem_cons_self)
    have hws : evalAutWord ws ∈ stateMetricAutomorphismSubgroup ω g :=
      ih fun q hq => hw q (List.mem_cons_of_mem p hq)
    have hstep : cond p.2 p.1 p.1⁻¹ ∈ stateMetricAutomorphismSubgroup ω g := by
      cases p.2
      · exact (stateMetricAutomorphismSubgroup ω g).inv_mem hp
      · exact hp
    exact (stateMetricAutomorphismSubgroup ω g).mul_mem hstep hws

theorem aut_erlangen_closure_preserves_killing_subalgebra
    (ω : A →ₗ[R] R) (g : A →ₗ[R] A →ₗ[R] R) (S : Set (A ≃ₐ[R] A))
    (hS : ∀ α ∈ S, (∀ a : A, ω (α a) = ω a) ∧ (∀ x y : A, g (α x) (α y) = g x y))
    {α : A ≃ₐ[R] A} (hα : α ∈ Subgroup.closure S)
    {D : NoncommDerivation R A} (hD : D ∈ operatorialKillingLieSubalgebra ω g) :
    conjByAut α D ∈ operatorialKillingLieSubalgebra ω g :=
  conjByAut_mem_operatorialKillingLieSubalgebra ω g
    (aut_erlangen_closure_of_killing_flows ω g S hS hα) hD

theorem aut_erlangen_closure_state_invariant
    (ω : A →ₗ[R] R) (g : A →ₗ[R] A →ₗ[R] R) (hω : ω 1 = 1) :
    (stateMetricErlangenSystem ω g).IsStateInvariant ⟨ω, hω⟩ := by
  intro α
  ext a
  exact α.2.1 a

section NilpotentFlow

private theorem linearMap_pow_one_eq_zero
    (D : NoncommDerivation R A) (k : ℕ) :
    (D.toLinearMap ^ (k + 1)) (1 : A) = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, ih, map_zero]

private theorem killing_pow_adjoint
    (ω : A →ₗ[R] R) (g : A →ₗ[R] A →ₗ[R] R) (D : NoncommDerivation R A)
    (hD : IsOperatorialKillingField ω g D) (k : ℕ) (x y : A) :
    g ((D.toLinearMap ^ k) x) y = g x (((-D.toLinearMap) ^ k) y) := by
  induction k generalizing y with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply]
    have hstep : g (D ((D.toLinearMap ^ k) x)) y = -g ((D.toLinearMap ^ k) x) (D y) :=
      eq_neg_of_add_eq_zero_left (hD.2 ((D.toLinearMap ^ k) x) y)
    change g (D ((D.toLinearMap ^ k) x)) y = g x (((-D.toLinearMap) ^ (k + 1)) y)
    rw [hstep, ih (D y), pow_succ, Module.End.mul_apply, LinearMap.neg_apply, map_neg, map_neg]
    rfl

variable [Module ℚ A]

private theorem exp_noncommDerivation_one
    (D : NoncommDerivation R A) (hD : IsNilpotent D.toLinearMap) :
    IsNilpotent.exp D.toLinearMap (1 : A) = 1 := by
  have ⟨N, hN⟩ := hD
  have hN1 : D.toLinearMap ^ (N + 1) = 0 := by
    rw [pow_succ', hN, mul_zero]
  rw [IsNilpotent.exp_eq_sum hN1, Finset.sum_range_succ']
  have htail :
      ∑ x ∈ Finset.range N, ((x + 1).factorial : ℚ)⁻¹ • (D.toLinearMap ^ (x + 1)) (1 : A) = 0 :=
    Finset.sum_eq_zero fun x _ => by
      rw [linearMap_pow_one_eq_zero D x, smul_zero]
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul,
    LinearMap.add_apply, Module.End.one_apply, LinearMap.coe_sum, Finset.sum_apply,
    LinearMap.smul_apply]
  rw [htail, zero_add]

/-- Exponentiate a nilpotent associative derivation `D` into an algebra automorphism `A ≃ₐ[R] A`
using `Module.End.exp_mul_of_derivation`. -/
noncomputable def expNoncommDerivation
    (D : NoncommDerivation R A) (hD : IsNilpotent D.toLinearMap) : A ≃ₐ[R] A where
  toFun a := IsNilpotent.exp D.toLinearMap a
  invFun a := IsNilpotent.exp (-D.toLinearMap) a
  left_inv a := by
    have h := congrArg (fun f : Module.End R A => f a) (IsNilpotent.exp_neg_mul_exp_self hD)
    simpa [Module.End.mul_apply, Module.End.one_apply] using h
  right_inv a := by
    have h := congrArg (fun f : Module.End R A => f a) (IsNilpotent.exp_mul_exp_neg_self hD)
    simpa [Module.End.mul_apply, Module.End.one_apply] using h
  map_mul' x y :=
    Module.End.exp_mul_of_derivation R A D.toLinearMap
      (fun a b => by change D (a * b) = a * D b + D a * b; rw [D.leibniz, add_comm]) hD x y
  map_add' x y := map_add (IsNilpotent.exp D.toLinearMap) x y
  commutes' r := by
    change IsNilpotent.exp D.toLinearMap (algebraMap R A r) = algebraMap R A r
    rw [Algebra.algebraMap_eq_smul_one, map_smul, exp_noncommDerivation_one D hD]

@[simp]
theorem expNoncommDerivation_apply
    (D : NoncommDerivation R A) (hD : IsNilpotent D.toLinearMap) (a : A) :
    expNoncommDerivation D hD a = IsNilpotent.exp D.toLinearMap a :=
  rfl

theorem expNoncommDerivation_mem_stateMetricAutomorphismSubgroup
    [Module ℚ R]
    (ω : A →ₗ[R] R) (g : A →ₗ[R] A →ₗ[R] R)
    (D : NoncommDerivation R A) (hD : IsNilpotent D.toLinearMap)
    (hKill : D ∈ operatorialKillingLieSubalgebra ω g) :
    expNoncommDerivation D hD ∈ stateMetricAutomorphismSubgroup ω g := by
  refine ⟨fun a => ?_, fun x y => ?_⟩
  · change ω (IsNilpotent.exp D.toLinearMap a) = ω a
    obtain ⟨N, hN⟩ := hD
    have hN1 : D.toLinearMap ^ (N + 1) = 0 := by
      rw [pow_succ', hN, mul_zero]
    rw [IsNilpotent.exp_eq_sum hN1, Finset.sum_range_succ']
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul,
      LinearMap.add_apply, Module.End.one_apply, LinearMap.coe_sum, Finset.sum_apply,
      LinearMap.smul_apply, map_add, map_sum, map_rat_smul]
    have htail :
        ∑ i ∈ Finset.range N, ((i + 1).factorial : ℚ)⁻¹ • ω ((D.toLinearMap ^ (i + 1)) a) = 0 :=
      Finset.sum_eq_zero fun i _ => by
        rw [pow_succ', Module.End.mul_apply]
        change ((i + 1).factorial : ℚ)⁻¹ • ω (D ((D.toLinearMap ^ i) a)) = 0
        rw [hKill.1 ((D.toLinearMap ^ i) a), smul_zero]
    rw [htail, zero_add]
  · change g (IsNilpotent.exp D.toLinearMap x) (IsNilpotent.exp D.toLinearMap y) = g x y
    have ⟨N, hN⟩ := hD
    have hN1 : D.toLinearMap ^ (N + 1) = 0 := by
      rw [pow_succ', hN, mul_zero]
    have hNegN1 : (-D.toLinearMap) ^ (N + 1) = 0 := by
      rw [← neg_one_smul ℤ D.toLinearMap, smul_pow, hN1, smul_zero]
    have hL : IsNilpotent.exp D.toLinearMap x =
        ∑ k ∈ Finset.range (N + 1), (k.factorial : ℚ)⁻¹ • (D.toLinearMap ^ k) x := by
      rw [IsNilpotent.exp_eq_sum hN1]
      simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply]
    have hR : IsNilpotent.exp (-D.toLinearMap) (IsNilpotent.exp D.toLinearMap y) =
        ∑ k ∈ Finset.range (N + 1), (k.factorial : ℚ)⁻¹ •
          ((-D.toLinearMap) ^ k) (IsNilpotent.exp D.toLinearMap y) := by
      rw [IsNilpotent.exp_eq_sum hNegN1]
      simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply]
    have hExpAdj :
        g (IsNilpotent.exp D.toLinearMap x) (IsNilpotent.exp D.toLinearMap y) =
          g x (IsNilpotent.exp (-D.toLinearMap) (IsNilpotent.exp D.toLinearMap y)) := by
      rw [hL, hR]
      simp only [map_sum, map_rat_smul, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [killing_pow_adjoint ω g D hKill k x (IsNilpotent.exp D.toLinearMap y)]
    rw [hExpAdj]
    have hid := congrArg (fun f : Module.End R A => f y)
      (IsNilpotent.exp_neg_mul_exp_self hD)
    simpa [Module.End.mul_apply, Module.End.one_apply] using congrArg (g x) hid

end NilpotentFlow

end AutomorphismErlangen

/-! ## 4. Concrete Noncommutative Witness on `Matrix (Fin 3) (Fin 3) ℝ` -/

section MatrixWitness

open scoped Matrix

/-- Concrete noncommutative operator ring `M₃(ℝ)`. -/
abbrev Mat3R := Matrix (Fin 3) (Fin 3) ℝ

theorem mat3R_noncommutative : ∃ A B : Matrix (Fin 3) (Fin 3) ℝ, A * B ≠ B * A := by
  refine ⟨Matrix.single 0 1 (1 : ℝ), Matrix.single 1 0 (1 : ℝ), ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 0) h
  simp only [Matrix.single_mul_single_same, Matrix.single_apply] at h00
  norm_num at h00

/-- Normalized/unnormalized trace functional `A ↦ tr(A)` on `M₃(ℝ)`. -/
noncomputable def mat3TraceFunctional : Mat3R →ₗ[ℝ] ℝ :=
  Matrix.traceLinearMap (Fin 3) ℝ ℝ

@[simp]
theorem mat3TraceFunctional_apply (A : Mat3R) :
    mat3TraceFunctional A = Matrix.trace A :=
  rfl

/-- Indefinite symmetric trace metric `g_tr(X, Y) = tr(X * Y)` on `M₃(ℝ)`. -/
noncomputable def mat3TraceMetric : Mat3R →ₗ[ℝ] Mat3R →ₗ[ℝ] ℝ where
  toFun X := mat3TraceFunctional.comp (LinearMap.mul ℝ Mat3R X)
  map_add' X₁ X₂ := by
    ext Y
    simp [Matrix.trace_add]
  map_smul' r X := by
    ext Y
    simp

@[simp]
theorem mat3TraceMetric_apply (X Y : Mat3R) :
    mat3TraceMetric X Y = Matrix.trace (X * Y) :=
  rfl

/-- Positive-definite Frobenius metric `g_F(X, Y) = tr(Xᵀ * Y)` on `M₃(ℝ)`. -/
noncomputable def mat3FrobeniusMetric : Mat3R →ₗ[ℝ] Mat3R →ₗ[ℝ] ℝ where
  toFun X :=
    { toFun := fun Y => Matrix.trace (Xᵀ * Y)
      map_add' := fun Y₁ Y₂ => by simp [Matrix.mul_add, Matrix.trace_add]
      map_smul' := fun r Y => by simp [Matrix.trace_smul] }
  map_add' X₁ X₂ := by
    ext Y
    simp [Matrix.transpose_add, Matrix.add_mul, Matrix.trace_add]
  map_smul' r X := by
    ext Y
    simp [Matrix.transpose_smul, Matrix.trace_smul]

@[simp]
theorem mat3FrobeniusMetric_apply (X Y : Mat3R) :
    mat3FrobeniusMetric X Y = Matrix.trace (Xᵀ * Y) :=
  rfl

/-- Shear matrix `E₀₁` in `sl(3, ℝ)` separating `g_tr` from `g_F`. -/
noncomputable def shearXY : Mat3R :=
  Matrix.single 0 1 (1 : ℝ)

section MatrixLieWitness

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 100] LieAlgebra.ofAssociativeAlgebra

theorem mat3_innerNoncommDerivation_mem_killing_trace (X : Mat3R) :
    innerNoncommDerivation (R := ℝ) X ∈
      operatorialKillingLieSubalgebra mat3TraceFunctional mat3TraceMetric := by
  refine ⟨fun A => ?_, fun Y Z => ?_⟩
  · change Matrix.trace (X * A - A * X) = 0
    exact LieAlgebra.matrix_trace_commutator_zero (Fin 3) ℝ X A
  · change Matrix.trace ((X * Y - Y * X) * Z) + Matrix.trace (Y * (X * Z - Z * X)) = 0
    rw [InfoGeometry.Physics.matrix_trace_commutator_pairing]
    abel

/-- Canonical embedding of `sl(3, ℝ)` into the trace-metric Killing Lie subalgebra. -/
noncomputable def sl3ToKillingTrace :
    LieAlgebra.SpecialLinear.sl (Fin 3) ℝ →ₗ⁅ℝ⁆
      operatorialKillingLieSubalgebra mat3TraceFunctional mat3TraceMetric where
  toFun X := ⟨innerNoncommDerivation (R := ℝ) X.1, mat3_innerNoncommDerivation_mem_killing_trace X.1⟩
  map_add' {X Y} := by
    ext A
    simp
  map_smul' {r X} := by
    ext A
    simp
  map_lie' {X Y} :=
    Subtype.ext ((innerNoncommDerivation (R := ℝ)).map_lie (x := X.1) (y := Y.1))

private theorem mat3_center_inter_sl3_eq_zero {Z : Mat3R}
    (hZ : Z ∈ Subalgebra.center ℝ Mat3R) (htr : Matrix.trace Z = 0) : Z = 0 := by
  rw [Subalgebra.mem_center_iff] at hZ
  have hdiag : ∀ i j : Fin 3, Z i i = Z j j := by
    intro i j
    have hij := congrArg (fun M : Mat3R => M i j) (hZ (Matrix.single i j (1 : ℝ)))
    simpa [Matrix.mul_apply, Matrix.single_apply] using hij.symm
  have hoff : ∀ i j : Fin 3, i ≠ j → Z j i = 0 := by
    intro i j hne
    have hij := congrArg (fun M : Mat3R => M i i) (hZ (Matrix.single i j (1 : ℝ)))
    simpa [Matrix.mul_apply, Matrix.single_apply, hne.symm] using hij
  have h00 : Z 0 0 = 0 := by
    have hsum : Matrix.trace Z = Z 0 0 + Z 1 1 + Z 2 2 := by
      simp [Matrix.trace, Fin.sum_univ_three, add_assoc]
    rw [← hdiag 0 1, ← hdiag 0 2] at hsum
    rw [htr] at hsum
    linarith
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [← hdiag 0 i, h00]
    simp
  · exact hoff j i (Ne.symm hij)

theorem sl3ToKillingTrace_injective :
    Function.Injective sl3ToKillingTrace := by
  intro X Y hXY
  have hdiff : innerNoncommDerivation (R := ℝ) (X.1 - Y.1) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact congrArg Subtype.val hXY
  have hcent : X.1 - Y.1 ∈ Subalgebra.center ℝ Mat3R :=
    (innerNoncommDerivation_eq_zero_iff_mem_center (R := ℝ) (X.1 - Y.1)).mp hdiff
  have hX : Matrix.trace X.1 = 0 := X.2
  have hY : Matrix.trace Y.1 = 0 := Y.2
  have htr : Matrix.trace (X.1 - Y.1) = 0 := by
    rw [Matrix.trace_sub, hX, hY, sub_self]
  have hzero := mat3_center_inter_sl3_eq_zero hcent htr
  exact Subtype.ext (sub_eq_zero.mp hzero)

theorem mat3_so3_le_sl3 :
    LieAlgebra.Orthogonal.so (Fin 3) ℝ ≤ LieAlgebra.SpecialLinear.sl (Fin 3) ℝ := by
  intro K hK
  rw [LieAlgebra.Orthogonal.mem_so] at hK
  have htr : Matrix.trace K = -Matrix.trace K := by
    calc
      Matrix.trace K = Matrix.trace Kᵀ := (Matrix.trace_transpose K).symm
      _ = Matrix.trace (-K) := by rw [hK]
      _ = -Matrix.trace K := Matrix.trace_neg K
  change Matrix.trace K = 0
  linarith

theorem mat3_so3_mem_killing_frobenius (K : Mat3R)
    (hK : K ∈ LieAlgebra.Orthogonal.so (Fin 3) ℝ) :
    innerNoncommDerivation (R := ℝ) K ∈
      operatorialKillingLieSubalgebra mat3TraceFunctional mat3FrobeniusMetric := by
  rw [LieAlgebra.Orthogonal.mem_so] at hK
  refine ⟨fun A => ?_, fun X Y => ?_⟩
  · change Matrix.trace (K * A - A * K) = 0
    exact LieAlgebra.matrix_trace_commutator_zero (Fin 3) ℝ K A
  · change Matrix.trace ((K * X - X * K)ᵀ * Y) + Matrix.trace (Xᵀ * (K * Y - Y * K)) = 0
    have hT : (K * X - X * K)ᵀ = K * Xᵀ - Xᵀ * K := by
      rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, hK]
      noncomm_ring
    rw [hT, InfoGeometry.Physics.matrix_trace_commutator_pairing K Xᵀ Y]
    abel

theorem shearXY_mem_sl3 : shearXY ∈ LieAlgebra.SpecialLinear.sl (Fin 3) ℝ := by
  change Matrix.trace (Matrix.single (0 : Fin 3) 1 (1 : ℝ)) = 0
  exact Matrix.trace_single_eq_of_ne 0 1 1 (by decide)

theorem shearXY_not_mem_so3 : shearXY ∉ LieAlgebra.Orthogonal.so (Fin 3) ℝ := by
  rw [LieAlgebra.Orthogonal.mem_so]
  intro h
  have h10 := congrArg (fun M : Mat3R => M 1 0) h
  simp [shearXY] at h10

theorem shearXY_mem_killing_trace :
    innerNoncommDerivation (R := ℝ) shearXY ∈
      operatorialKillingLieSubalgebra mat3TraceFunctional mat3TraceMetric :=
  mat3_innerNoncommDerivation_mem_killing_trace shearXY

theorem shearXY_not_mem_killing_frobenius :
    innerNoncommDerivation (R := ℝ) shearXY ∉
      operatorialKillingLieSubalgebra mat3TraceFunctional mat3FrobeniusMetric := by
  intro hKill
  let X : Mat3R := Matrix.single 0 0 (1 : ℝ)
  let Y : Mat3R := Matrix.single 1 0 (1 : ℝ)
  have hXY := hKill.2 X Y
  have h1 : shearXY * X - X * shearXY = -Matrix.single 0 1 (1 : ℝ) := by
    have ha : shearXY * X = 0 := by simp [shearXY, X]
    have hb : X * shearXY = Matrix.single 0 1 (1 : ℝ) := by simp [X, shearXY]
    rw [ha, hb, zero_sub]
  have h2 : shearXY * Y - Y * shearXY = Matrix.single 0 0 (1 : ℝ) - Matrix.single 1 1 (1 : ℝ) := by
    have ha : shearXY * Y = Matrix.single 0 0 (1 : ℝ) := by simp [shearXY, Y]
    have hb : Y * shearXY = Matrix.single 1 1 (1 : ℝ) := by simp [Y, shearXY]
    rw [ha, hb]
  have hterm1 : mat3FrobeniusMetric (innerNoncommDerivation (R := ℝ) shearXY X) Y = 0 := by
    change Matrix.trace ((shearXY * X - X * shearXY)ᵀ * Y) = 0
    rw [h1, Matrix.transpose_neg, Matrix.transpose_single, Matrix.neg_mul]
    have hmul : Matrix.single (1 : Fin 3) 0 (1 : ℝ) * Y = 0 := by simp [Y]
    rw [hmul, neg_zero, Matrix.trace_zero]
  have hterm2 : mat3FrobeniusMetric X (innerNoncommDerivation (R := ℝ) shearXY Y) = 1 := by
    change Matrix.trace (Xᵀ * (shearXY * Y - Y * shearXY)) = 1
    rw [h2]
    have hXT : Xᵀ = Matrix.single 0 0 (1 : ℝ) := Matrix.transpose_single 0 0 (1 : ℝ)
    have hA : Xᵀ * Matrix.single 0 0 (1 : ℝ) = Matrix.single 0 0 (1 : ℝ) := by
      rw [hXT]
      simp
    have hB : Xᵀ * Matrix.single 1 1 (1 : ℝ) = 0 := by
      rw [hXT]
      simp
    rw [Matrix.mul_sub, hA, hB, sub_zero]
    exact Matrix.trace_single_eq_same 0 (1 : ℝ)
  change mat3FrobeniusMetric (innerNoncommDerivation (R := ℝ) shearXY X) Y +
    mat3FrobeniusMetric X (innerNoncommDerivation (R := ℝ) shearXY Y) = 0 at hXY
  rw [hterm1, hterm2, zero_add] at hXY
  exact one_ne_zero hXY

theorem mat3_so3_strict_lt_sl3 :
    LieAlgebra.Orthogonal.so (Fin 3) ℝ < LieAlgebra.SpecialLinear.sl (Fin 3) ℝ :=
  lt_of_le_of_ne mat3_so3_le_sl3 fun hEq =>
    shearXY_not_mem_so3 (hEq ▸ shearXY_mem_sl3)

theorem mat3_so3_killing_strict_lt_sl3_killing :
    (LieAlgebra.Orthogonal.so (Fin 3) ℝ).map (innerNoncommDerivation (R := ℝ)) <
      (LieAlgebra.SpecialLinear.sl (Fin 3) ℝ).map (innerNoncommDerivation (R := ℝ)) := by
  have hle : (LieAlgebra.Orthogonal.so (Fin 3) ℝ).map (innerNoncommDerivation (R := ℝ)) ≤
      (LieAlgebra.SpecialLinear.sl (Fin 3) ℝ).map (innerNoncommDerivation (R := ℝ)) := by
    rintro D ⟨K, hK, rfl⟩
    exact ⟨K, mat3_so3_le_sl3 hK, rfl⟩
  refine lt_of_le_of_ne hle fun hEq => ?_
  have hmem : innerNoncommDerivation (R := ℝ) shearXY ∈
      (LieAlgebra.Orthogonal.so (Fin 3) ℝ).map (innerNoncommDerivation (R := ℝ)) := by
    rw [hEq]
    exact ⟨shearXY, shearXY_mem_sl3, rfl⟩
  rcases hmem with ⟨K, hK, hKeq⟩
  exact shearXY_not_mem_killing_frobenius (hKeq ▸ mat3_so3_mem_killing_frobenius K hK)

theorem mat3_killing_frobenius_inter_sl3_strict_lt :
    operatorialKillingLieSubalgebra mat3TraceFunctional mat3FrobeniusMetric ⊓
        (LieAlgebra.SpecialLinear.sl (Fin 3) ℝ).map (innerNoncommDerivation (R := ℝ)) <
      (LieAlgebra.SpecialLinear.sl (Fin 3) ℝ).map (innerNoncommDerivation (R := ℝ)) := by
  refine lt_of_le_of_ne inf_le_right fun hEq => ?_
  have hmem : innerNoncommDerivation (R := ℝ) shearXY ∈
      operatorialKillingLieSubalgebra mat3TraceFunctional mat3FrobeniusMetric ⊓
        (LieAlgebra.SpecialLinear.sl (Fin 3) ℝ).map (innerNoncommDerivation (R := ℝ)) := by
    rw [hEq]
    exact ⟨shearXY, shearXY_mem_sl3, rfl⟩
  exact shearXY_not_mem_killing_frobenius hmem.1

end MatrixLieWitness

end MatrixWitness

/-! ## 5. Commutative `Derivation R A A` Specialization -/

section CommutativeSpecialization

variable {R : Type uR} {A : Type uA} [CommRing R] [CommRing A] [Algebra R A]

/-- Embed Mathlib's commutative `Derivation R A A` into `NoncommDerivation R A` as a Lie
algebra homomorphism. -/
def Derivation.toNoncommDerivation :
    Derivation R A A →ₗ⁅R⁆ NoncommDerivation R A where
  toFun d :=
    { toLinearMap := d.toLinearMap
      leibniz' := fun a b => by
        change d (a * b) = d a * b + a * d b
        rw [d.leibniz a b, smul_eq_mul, smul_eq_mul, mul_comm b (d a), add_comm] }
  map_add' {_ _} := by ext a; rfl
  map_smul' {_ _} := by ext a; rfl
  map_lie' {_ _} := by ext a; rfl

@[simp]
theorem Derivation.toNoncommDerivation_apply (d : Derivation R A A) (a : A) :
    Derivation.toNoncommDerivation d a = d a :=
  rfl

theorem Derivation.toNoncommDerivation_injective :
    Function.Injective (Derivation.toNoncommDerivation (R := R) (A := A)) := by
  intro d₁ d₂ h
  ext a
  exact DFunLike.congr_fun h a

/-- Specialization of `IsOperatorialKillingField` to commutative `Derivation R A A`. -/
def IsCommOperatorialKillingField
    (ω : A →ₗ[R] R) (g : A →ₗ[R] A →ₗ[R] R) (d : Derivation R A A) : Prop :=
  (∀ a : A, ω (d a) = 0) ∧ (∀ x y : A, g (d x) y + g x (d y) = 0)

theorem isCommOperatorialKillingField_iff
    (ω : A →ₗ[R] R) (g : A →ₗ[R] A →ₗ[R] R) (d : Derivation R A A) :
    IsCommOperatorialKillingField ω g d ↔
      IsOperatorialKillingField ω g (Derivation.toNoncommDerivation d) :=
  Iff.rfl

/-- Lie subalgebra of commutative operatorial Killing derivations on `[CommRing A]`. -/
def commOperatorialKillingLieSubalgebra
    (ω : A →ₗ[R] R) (g : A →ₗ[R] A →ₗ[R] R) : LieSubalgebra R (Derivation R A A) :=
  (operatorialKillingLieSubalgebra ω g).comap Derivation.toNoncommDerivation

@[simp]
theorem mem_commOperatorialKillingLieSubalgebra_iff
    (ω : A →ₗ[R] R) (g : A →ₗ[R] A →ₗ[R] R) (d : Derivation R A A) :
    d ∈ commOperatorialKillingLieSubalgebra ω g ↔ IsCommOperatorialKillingField ω g d :=
  Iff.rfl

theorem commOperatorialKillingLieSubalgebra_eq_comap
    (ω : A →ₗ[R] R) (g : A →ₗ[R] A →ₗ[R] R) :
    commOperatorialKillingLieSubalgebra ω g =
      (operatorialKillingLieSubalgebra ω g).comap Derivation.toNoncommDerivation :=
  rfl

theorem comm_lieSpan_le_operatorialKilling
    (ω : A →ₗ[R] R) (g : A →ₗ[R] A →ₗ[R] R) (S : Set (Derivation R A A))
    (hS : ∀ d ∈ S, IsCommOperatorialKillingField ω g d) :
    LieSubalgebra.lieSpan R (Derivation R A A) S ≤ commOperatorialKillingLieSubalgebra ω g :=
  LieSubalgebra.lieSpan_le.mpr hS

end CommutativeSpecialization

end InfoGeometry.OperatorAlgebra
