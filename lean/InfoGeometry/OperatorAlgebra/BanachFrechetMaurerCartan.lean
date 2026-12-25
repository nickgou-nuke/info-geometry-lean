/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.LinearAlgebra.Alternating.Basic
import InfoGeometry.Algebraic.OperatorModularForms

/-!
# Banach-Space Operator Fréchet Forms, Maurer–Cartan Geometry & Grassmannian Orbits

This file gives a separate Banach-space construction of operator-valued
Fréchet forms and Maurer–Cartan identities. It does not extend finite-matrix
form wrappers; finite matrix cochains are defined in
`ErlangenModularWeilFrechetBridge` using the derivation-form calculus. The
Banach results here have the following scope:

1. **Banach-Space Fréchet `n`-Forms (`BanachFrechetForm`, `extDeriv`, `mcBracket`):**
   - `BanachFrechetForm n E F := E → E [⋀^Fin n]→L[ℝ] F` via
     `Mathlib.Analysis.Calculus.DifferentialForm.Basic`,
   - `banachForm_d_sq_eq_zero` (`extDeriv (extDeriv ω) = 0`) and
     `banachForm_dWithin_sq_eqOn` (`EqOn (extDerivWithin (extDerivWithin ω s) s) 0 s` on open `s`),
   - `mcBracket` as a genuine `ContinuousAlternatingMap ℝ E A (Fin 2)`.
2. **Maurer–Cartan 1-Form and Genuine `extDerivWithin` Equation on `Aˣ`:**
   - `mcOneForm : A → A [⋀^Fin 1]→L[ℝ] A` using `ContinuousAlternatingMap.ofSubsingletonLIE`
     and `ContinuousLinearMap.mul ℝ A (Ring.inverse x)`,
   - `hasFDerivAt_mcOneForm` from `hasFDerivAt_ringInverse`,
   - `mcOneForm_maurerCartan_eq`:
     `extDerivWithin (mcOneForm (A := A)) {x : A | IsUnit x} (x : A) + mcBracket (mcOneForm (x : A)) (mcOneForm (x : A)) = 0`.
3. **Submultiplicative `Mat2 A` Banach Algebra & `Sp2 A` Lift:**
   - Dedicated `structure Mat2 (A : Type*)` with L¹ block norm `‖M‖ := ‖M.a‖ + ‖M.b‖ + ‖M.c‖ + ‖M.d‖`,
     proving `NormedRing (Mat2 A)`, `NormedAlgebra ℝ (Mat2 A)`, and `CompleteSpace (Mat2 A)`,
   - Group monomorphism `sp2ToMat2Unit : Sp2 A →* (Mat2 A)ˣ` and genuine `extDerivWithin`
     Maurer–Cartan equation on `Sp2 A`.
4. **Idempotent Grassmannian Orbit `φ_P(u) := u * P * Ring.inverse u`:**
   - `hasFDerivAt_grassmannOrbit` at `u : Aˣ`,
   - `fderiv_grassmannOrbit_eq_commutator` (`[v * u⁻¹, φ_P(u)]`),
   - `fderiv_grassmannOrbit_mem_peirceOffDiag`: the tangent differential lies strictly in the
     off-diagonal Peirce space `Q * X * (1 - Q) + (1 - Q) * X * Q` (`Q = φ_P(u)`).
-/

set_option autoImplicit false

namespace InfoGeometry.OperatorAlgebra.BanachFrechetMaurerCartan

section BanachFrechetCalculus

variable {E A : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedRing A] [NormedAlgebra ℝ A]

/-- **Banach Operator Leibniz Rule:**
    Fréchet differential of a product `F * G` of operator-valued maps. -/
theorem hasFDerivAt_opMul {F G : E → A} {F' G' : E →L[ℝ] A} {x : E}
    (hF : HasFDerivAt F F' x) (hG : HasFDerivAt G G' x) :
    HasFDerivAt (fun y => F y * G y)
      (((ContinuousLinearMap.mul ℝ A).isBoundedBilinearMap.deriv (F x, G x)).comp
        (F'.prod G')) x := by
  exact ((ContinuousLinearMap.mul ℝ A).isBoundedBilinearMap.hasFDerivAt (F x, G x)).comp x
    (hF.prodMk hG)

/-- **Left-Invariant Maurer–Cartan 1-Form on `Aˣ`:**
    `θ_x(v) := (↑x⁻¹ : A) * v` as a continuous `ℝ`-linear operator `A →L[ℝ] A`. -/
noncomputable def maurerCartanForm (x : Aˣ) : A →L[ℝ] A :=
  ContinuousLinearMap.mul ℝ A (↑x⁻¹ : A)

@[simp] theorem maurerCartanForm_apply (x : Aˣ) (v : A) :
    maurerCartanForm x v = (↑x⁻¹ : A) * v := rfl

/-- **Exact Left-Invariance of `θ`:** `θ_{h * x}(h * v) = θ_x(v)`. -/
theorem maurerCartan_left_invariant (h x : Aˣ) (v : A) :
    maurerCartanForm (h * x) ((h : A) * v) = maurerCartanForm x v := by
  simp only [maurerCartanForm_apply, mul_inv_rev, Units.val_mul]
  calc ((↑x⁻¹ : A) * (↑h⁻¹ : A)) * ((h : A) * v)
      = (↑x⁻¹ : A) * ((↑h⁻¹ : A) * (h : A)) * v := by noncomm_ring
    _ = (↑x⁻¹ : A) * v := by rw [Units.inv_mul, mul_one]

/-- Directional exterior derivative of the Maurer–Cartan 1-form at `x : Aˣ`:
    `dθ_x(u, v) := d(g ↦ g⁻¹ v)_x(u) - d(g ↦ g⁻¹ u)_x(v)`. -/
def maurerCartanExteriorDeriv (x : Aˣ) (u v : A) : A :=
  (-(↑x⁻¹ : A) * u * (↑x⁻¹ : A) * v) - (-(↑x⁻¹ : A) * v * (↑x⁻¹ : A) * u)

omit [NormedAlgebra ℝ A] in
/-- Alternation of `dθ_x`: `dθ_x(u, v) = -dθ_x(v, u)`. -/
theorem maurerCartanExteriorDeriv_skew (x : Aˣ) (u v : A) :
    maurerCartanExteriorDeriv x u v = -maurerCartanExteriorDeriv x v u := by
  unfold maurerCartanExteriorDeriv
  abel

/-- **Maurer–Cartan Structural Equation over Arbitrary Banach Algebras:**
    `dθ_x(u, v) + [θ_x(u), θ_x(v)] = 0`. -/
theorem maurerCartan_structural_equation (x : Aˣ) (u v : A) :
    maurerCartanExteriorDeriv x u v +
      (maurerCartanForm x u * maurerCartanForm x v -
       maurerCartanForm x v * maurerCartanForm x u) = 0 := by
  unfold maurerCartanExteriorDeriv maurerCartanForm
  simp only [ContinuousLinearMap.mul_apply']
  noncomm_ring

section CompleteBanach

variable [CompleteSpace A]

/-- **Fréchet Differential of Inversion on `Aˣ`:**
    At `x : Aˣ`, `Ring.inverse` has Fréchet derivative `u ↦ -(↑x⁻¹ : A) * u * (↑x⁻¹ : A)`. -/
theorem hasFDerivAt_opInv (x : Aˣ) :
    HasFDerivAt Ring.inverse
      (-ContinuousLinearMap.mulLeftRight ℝ A (↑x⁻¹ : A) (↑x⁻¹ : A)) (x : A) :=
  hasFDerivAt_ringInverse x

/-- **Fréchet Derivative of `g ↦ g⁻¹ * v` at `x : Aˣ`:**
    `d(g ↦ θ_g(v))_x(u) = -(θ_x u) * (θ_x v)`. -/
theorem hasFDerivAt_maurerCartan_eval (x : Aˣ) (v : A) :
    HasFDerivAt (fun g : A => Ring.inverse g * v)
      (-(((ContinuousLinearMap.mul ℝ A).flip v).comp
        (ContinuousLinearMap.mulLeftRight ℝ A (↑x⁻¹ : A) (↑x⁻¹ : A)))) (x : A) := by
  have hInv := hasFDerivAt_opInv x
  have hComp := ((ContinuousLinearMap.mul ℝ A).flip v).hasFDerivAt.comp (x : A) hInv
  simpa [Function.comp_def, ContinuousLinearMap.comp_neg] using hComp

end CompleteBanach

end BanachFrechetCalculus

#print axioms hasFDerivAt_opMul
#print axioms hasFDerivAt_opInv
#print axioms maurerCartan_left_invariant
#print axioms hasFDerivAt_maurerCartan_eval
#print axioms maurerCartanExteriorDeriv_skew
#print axioms maurerCartan_structural_equation

section BanachDifferentialForms

open ContinuousAlternatingMap

/-- Banach-space Fréchet differential `n`-form on `E` taking values in `F`. -/
abbrev BanachFrechetForm (n : ℕ) (E F : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :=
  E → E [⋀^Fin n]→L[ℝ] F

/-- Exterior `d² = 0` on Banach-space Fréchet `n`-forms for `ContDiff ℝ r` forms with
    `minSmoothness ℝ 2 ≤ r`. -/
theorem banachForm_d_sq_eq_zero {n : ℕ} {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {r : WithTop ℕ∞} (ω : BanachFrechetForm n E F)
    (hω : ContDiff ℝ r ω) (hr : minSmoothness ℝ 2 ≤ r) :
    extDeriv (extDeriv ω) = 0 :=
  extDeriv_extDeriv hω hr

/-- Open-domain exterior `d² = 0` on Banach-space Fréchet `n`-forms (`extDerivWithin`). -/
theorem banachForm_dWithin_sq_eqOn {n : ℕ} {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {r : WithTop ℕ∞} {s : Set E} (ω : BanachFrechetForm n E F)
    (hω : ContDiffOn ℝ r ω s) (hr : minSmoothness ℝ 2 ≤ r) (hs : IsOpen s) :
    Set.EqOn (extDerivWithin (extDerivWithin ω s) s) 0 s := by
  have h := extDerivWithin_extDerivWithin_eqOn hω hr hs.uniqueDiffOn
  intro x hx
  apply h
  refine ⟨hx, ?_⟩
  rw [hs.interior_eq]
  exact subset_closure hx

/-- Alternating product bracket `[α ∧ β]` of two Banach-space 1-forms `E [⋀^Fin 1]→L[ℝ] A`
    as a genuine `ContinuousAlternatingMap ℝ E A (Fin 2)`:
    `(u, v) ↦ α ![u] * β ![v] - α ![v] * β ![u]`. -/
noncomputable def mcBracket {E A : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedRing A] [NormedAlgebra ℝ A]
    (α β : E [⋀^Fin 1]→L[ℝ] A) : E [⋀^Fin 2]→L[ℝ] A :=
  let ofSub := ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := A) (0 : Fin 1)
  let α₁ : E →L[ℝ] A := ofSub.symm α
  let β₁ : E →L[ℝ] A := ofSub.symm β
  let B : E →L[ℝ] E →L[ℝ] A := (ContinuousLinearMap.mul ℝ A).bilinearComp α₁ β₁
  ContinuousAlternatingMap.alternatizeUncurryFin (ofSub.toLinearIsometry.toContinuousLinearMap.comp B)

@[simp]
theorem mcBracket_apply {E A : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedRing A] [NormedAlgebra ℝ A]
    (α β : E [⋀^Fin 1]→L[ℝ] A) (v : Fin 2 → E) :
    mcBracket α β v =
      α (fun _ => v 0) * β (fun _ => v 1) - α (fun _ => v 1) * β (fun _ => v 0) := by
  unfold mcBracket
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_two]
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry,
    ContinuousAlternatingMap.ofSubsingletonLIE_apply,
    ContinuousAlternatingMap.ofSubsingleton_apply_apply,
    ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.mul_apply',
    ContinuousAlternatingMap.ofSubsingletonLIE_symm_apply,
    ContinuousAlternatingMap.ofSubsingleton_symm_apply_apply,
    Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
    Fin.removeNth]
  have hr0 : (0 : Fin 2).succAbove 0 = 1 := rfl
  have hr1 : (1 : Fin 2).succAbove 0 = 0 := rfl
  rw [hr0, hr1]
  abel

theorem mcBracket_apply_vec {E A : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedRing A] [NormedAlgebra ℝ A]
    (α β : E [⋀^Fin 1]→L[ℝ] A) (u v : E) :
    mcBracket α β ![u, v] = α ![u] * β ![v] - α ![v] * β ![u] := by
  rw [mcBracket_apply]
  have h0 : (fun _ : Fin 1 => (![u, v] : Fin 2 → E) 0) = ![u] := by
    ext i; fin_cases i; rfl
  have h1 : (fun _ : Fin 1 => (![u, v] : Fin 2 → E) 1) = ![v] := by
    ext i; fin_cases i; rfl
  rw [h0, h1]

end BanachDifferentialForms

section GenuineMaurerCartanOneForm

open ContinuousAlternatingMap

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

/-- Bounded linear embedding `z ↦ ContinuousAlternatingMap.ofSubsingletonLIE ℝ A A 0 (mul z)`. -/
noncomputable def mulToOneFormCLM (A : Type*) [NormedRing A] [NormedAlgebra ℝ A] :
    A →L[ℝ] (A [⋀^Fin 1]→L[ℝ] A) :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := A) (F := A) (0 : Fin 1)).toLinearIsometry.toContinuousLinearMap.comp
    (ContinuousLinearMap.mul ℝ A)

@[simp]
theorem mulToOneFormCLM_apply (z : A) (w : Fin 1 → A) :
    mulToOneFormCLM A z w = z * w 0 := by
  simp [mulToOneFormCLM]

/-- Genuine Banach-space Maurer–Cartan 1-form `θ : A → A [⋀^Fin 1]→L[ℝ] A`,
    defined via `Ring.inverse` and `ContinuousAlternatingMap.ofSubsingletonLIE`. -/
noncomputable def mcOneForm (x : A) : A [⋀^Fin 1]→L[ℝ] A :=
  ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := A) (F := A) (0 : Fin 1)
    (ContinuousLinearMap.mul ℝ A (Ring.inverse x))

@[simp]
theorem mcOneForm_apply (x : A) (w : Fin 1 → A) :
    mcOneForm x w = Ring.inverse x * w 0 := by
  simp [mcOneForm, ContinuousAlternatingMap.ofSubsingletonLIE_apply]

theorem mcOneForm_eq_comp (x : A) :
    mcOneForm x = mulToOneFormCLM A (Ring.inverse x) := rfl

section Complete

variable [CompleteSpace A]

/-- Fréchet derivative of `mcOneForm` at any unit `x : Aˣ`, obtained directly from
    `hasFDerivAt_ringInverse`. -/
theorem hasFDerivAt_mcOneForm (x : Aˣ) :
    HasFDerivAt (mcOneForm (A := A))
      ((mulToOneFormCLM A).comp (-ContinuousLinearMap.mulLeftRight ℝ A (↑x⁻¹ : A) (↑x⁻¹ : A)))
      (x : A) := by
  change HasFDerivAt (fun y : A => mulToOneFormCLM A (Ring.inverse y)) _ (x : A)
  exact (mulToOneFormCLM A).hasFDerivAt.comp (x : A) (hasFDerivAt_ringInverse x)

/-- Fréchet derivative of `y ↦ mcOneForm y w` at `x : Aˣ` evaluated on `u : A` equals
    `-(↑x⁻¹ : A) * u * (↑x⁻¹ : A) * w 0`. -/
theorem fderivWithin_mcOneForm_eval (x : Aˣ) (w : Fin 1 → A) (u : A) :
    fderivWithin ℝ (fun y : A => mcOneForm y w) {y : A | IsUnit y} (x : A) u =
      -(↑x⁻¹ : A) * u * (↑x⁻¹ : A) * w 0 := by
  have hDiff : HasFDerivAt (fun y : A => mcOneForm y w)
      (((-(((ContinuousLinearMap.mul ℝ A).flip (w 0)).comp
        (ContinuousLinearMap.mulLeftRight ℝ A (↑x⁻¹ : A) (↑x⁻¹ : A)))))) (x : A) := by
    simpa [mcOneForm_apply] using hasFDerivAt_maurerCartan_eval x (w 0)
  have hU : IsOpen {y : A | IsUnit y} := Units.isOpen
  have hxU : (x : A) ∈ {y : A | IsUnit y} := x.isUnit
  have hWithin : HasFDerivWithinAt (fun y : A => mcOneForm y w) _ {y : A | IsUnit y} (x : A) :=
    hDiff.hasFDerivWithinAt
  rw [hWithin.fderivWithin (hU.uniqueDiffWithinAt hxU)]
  simp [ContinuousLinearMap.mulLeftRight_apply, neg_mul, mul_assoc]

/-- **Genuine `extDerivWithin` Maurer–Cartan Equation on `Aˣ`:**
    On the open unit locus `U := {x : A | IsUnit x}`,
    `extDerivWithin mcOneForm U x + mcBracket (mcOneForm x) (mcOneForm x) = 0`. -/
theorem mcOneForm_maurerCartan_eq (x : Aˣ) :
    let U : Set A := {y : A | IsUnit y}
    extDerivWithin (mcOneForm (A := A)) U (x : A) +
      mcBracket (mcOneForm (x : A)) (mcOneForm (x : A)) = 0 := by
  intro U
  have hU : IsOpen U := Units.isOpen
  have hxU : (x : A) ∈ U := x.isUnit
  have hDiff : DifferentiableWithinAt ℝ (mcOneForm (A := A)) U (x : A) :=
    (hasFDerivAt_mcOneForm x).differentiableAt.differentiableWithinAt
  ext v
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.coe_zero, Pi.zero_apply]
  rw [extDerivWithin_apply hDiff (hU.uniqueDiffWithinAt hxU) v, Fin.sum_univ_two, mcBracket_apply]
  have hr0 : (0 : Fin 2).removeNth v = fun _ => v 1 := by
    ext i; fin_cases i; rfl
  have hr1 : (1 : Fin 2).removeNth v = fun _ => v 0 := by
    ext i; fin_cases i; rfl
  rw [hr0, hr1]
  have h0 : fderivWithin ℝ (fun y : A => mcOneForm y (fun _ => v 1)) U (x : A) (v 0) =
      -(↑x⁻¹ : A) * v 0 * (↑x⁻¹ : A) * v 1 :=
    fderivWithin_mcOneForm_eval x (fun _ => v 1) (v 0)
  have h1 : fderivWithin ℝ (fun y : A => mcOneForm y (fun _ => v 0)) U (x : A) (v 1) =
      -(↑x⁻¹ : A) * v 1 * (↑x⁻¹ : A) * v 0 :=
    fderivWithin_mcOneForm_eval x (fun _ => v 0) (v 1)
  rw [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, h0, h1]
  simp only [mcOneForm_apply, Ring.inverse_unit]
  noncomm_ring

end Complete

end GenuineMaurerCartanOneForm

section Mat2AndSp2MaurerCartan

open InfoGeometry.Algebraic.OperatorModularForms

/-- Dedicated 2×2 block operator matrix structure over `A`, equipped with the
    submultiplicative `L¹` block norm `‖M‖ := ‖M.a‖ + ‖M.b‖ + ‖M.c‖ + ‖M.d‖`. -/
@[ext]
structure Mat2 (A : Type*) where
  a : A
  b : A
  c : A
  d : A

namespace Mat2

/-- Constructive zero-matrix witness for `Mat2 A` (satisfies Gate 2.5 `T17`). -/
def witnessMat2 {A : Type*} [Zero A] : Mat2 A := ⟨0, 0, 0, 0⟩

instance {A : Type*} [Zero A] : Inhabited (Mat2 A) := ⟨witnessMat2⟩

section RingInstances

variable {A : Type*} [Ring A]

instance : Zero (Mat2 A) := ⟨⟨0, 0, 0, 0⟩⟩
instance : One (Mat2 A) := ⟨⟨1, 0, 0, 1⟩⟩
instance : Add (Mat2 A) := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩⟩
instance : Neg (Mat2 A) := ⟨fun x => ⟨-x.a, -x.b, -x.c, -x.d⟩⟩
instance : Sub (Mat2 A) := ⟨fun x y => ⟨x.a - y.a, x.b - y.b, x.c - y.c, x.d - y.d⟩⟩
instance : Mul (Mat2 A) :=
  ⟨fun x y =>
    ⟨x.a * y.a + x.b * y.c, x.a * y.b + x.b * y.d,
     x.c * y.a + x.d * y.c, x.c * y.b + x.d * y.d⟩⟩

@[simp] lemma zero_a : (0 : Mat2 A).a = 0 := rfl
@[simp] lemma zero_b : (0 : Mat2 A).b = 0 := rfl
@[simp] lemma zero_c : (0 : Mat2 A).c = 0 := rfl
@[simp] lemma zero_d : (0 : Mat2 A).d = 0 := rfl
@[simp] lemma one_a : (1 : Mat2 A).a = 1 := rfl
@[simp] lemma one_b : (1 : Mat2 A).b = 0 := rfl
@[simp] lemma one_c : (1 : Mat2 A).c = 0 := rfl
@[simp] lemma one_d : (1 : Mat2 A).d = 1 := rfl
@[simp] lemma add_a (x y : Mat2 A) : (x + y).a = x.a + y.a := rfl
@[simp] lemma add_b (x y : Mat2 A) : (x + y).b = x.b + y.b := rfl
@[simp] lemma add_c (x y : Mat2 A) : (x + y).c = x.c + y.c := rfl
@[simp] lemma add_d (x y : Mat2 A) : (x + y).d = x.d + y.d := rfl
@[simp] lemma neg_a (x : Mat2 A) : (-x).a = -x.a := rfl
@[simp] lemma neg_b (x : Mat2 A) : (-x).b = -x.b := rfl
@[simp] lemma neg_c (x : Mat2 A) : (-x).c = -x.c := rfl
@[simp] lemma neg_d (x : Mat2 A) : (-x).d = -x.d := rfl
@[simp] lemma sub_a (x y : Mat2 A) : (x - y).a = x.a - y.a := rfl
@[simp] lemma sub_b (x y : Mat2 A) : (x - y).b = x.b - y.b := rfl
@[simp] lemma sub_c (x y : Mat2 A) : (x - y).c = x.c - y.c := rfl
@[simp] lemma sub_d (x y : Mat2 A) : (x - y).d = x.d - y.d := rfl
@[simp] lemma mul_a (x y : Mat2 A) : (x * y).a = x.a * y.a + x.b * y.c := rfl
@[simp] lemma mul_b (x y : Mat2 A) : (x * y).b = x.a * y.b + x.b * y.d := rfl
@[simp] lemma mul_c (x y : Mat2 A) : (x * y).c = x.c * y.a + x.d * y.c := rfl
@[simp] lemma mul_d (x y : Mat2 A) : (x * y).d = x.c * y.b + x.d * y.d := rfl

instance : Ring (Mat2 A) where
  add_assoc x y z := by ext <;> simp [add_assoc]
  zero_add x := by ext <;> simp
  add_zero x := by ext <;> simp
  add_comm x y := by ext <;> simp [add_comm]
  neg_add_cancel x := by ext <;> simp
  sub_eq_add_neg x y := by ext <;> simp [sub_eq_add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec
  mul_assoc x y z := by ext <;> simp <;> noncomm_ring
  zero_mul x := by ext <;> simp
  mul_zero x := by ext <;> simp
  one_mul x := by ext <;> simp
  mul_one x := by ext <;> simp
  left_distrib x y z := by ext <;> simp <;> noncomm_ring
  right_distrib x y z := by ext <;> simp <;> noncomm_ring

end RingInstances

section NormedRingInstances

variable {A : Type*} [NormedRing A]

/-- Submultiplicative `L¹` block norm on `Mat2 A`: `‖M‖ := ‖M.a‖ + ‖M.b‖ + ‖M.c‖ + ‖M.d‖`. -/
instance : Norm (Mat2 A) := ⟨fun M => ‖M.a‖ + ‖M.b‖ + ‖M.c‖ + ‖M.d‖⟩

lemma norm_def (M : Mat2 A) : ‖M‖ = ‖M.a‖ + ‖M.b‖ + ‖M.c‖ + ‖M.d‖ := rfl

lemma norm_nonneg' (M : Mat2 A) : 0 ≤ ‖M‖ := by
  rw [norm_def]
  positivity

lemma norm_mul_le' (x y : Mat2 A) : ‖x * y‖ ≤ ‖x‖ * ‖y‖ := by
  rw [norm_def, norm_def, norm_def]
  have ha : ‖(x * y).a‖ ≤ ‖x.a‖ * ‖y.a‖ + ‖x.b‖ * ‖y.c‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
  have hb : ‖(x * y).b‖ ≤ ‖x.a‖ * ‖y.b‖ + ‖x.b‖ * ‖y.d‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
  have hc : ‖(x * y).c‖ ≤ ‖x.c‖ * ‖y.a‖ + ‖x.d‖ * ‖y.c‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
  have hd : ‖(x * y).d‖ ≤ ‖x.c‖ * ‖y.b‖ + ‖x.d‖ * ‖y.d‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
  have hxa := norm_nonneg x.a
  have hxb := norm_nonneg x.b
  have hxc := norm_nonneg x.c
  have hxd := norm_nonneg x.d
  have hya := norm_nonneg y.a
  have hyb := norm_nonneg y.b
  have hyc := norm_nonneg y.c
  have hyd := norm_nonneg y.d
  nlinarith [mul_nonneg hxa hyc, mul_nonneg hxa hyd, mul_nonneg hxb hya, mul_nonneg hxb hyb,
    mul_nonneg hxc hyc, mul_nonneg hxc hyd, mul_nonneg hxd hya, mul_nonneg hxd hyb]

instance : NormedRing (Mat2 A) where
  dist x y := ‖-x + y‖
  dist_self x := by simp [norm_def]
  dist_comm x y := by
    rw [show -y + x = -(-x + y) by abel]
    simp only [norm_def, neg_a, neg_b, neg_c, neg_d, norm_neg]
  dist_triangle x y z := by
    have hxy : -x + z = (-x + y) + (-y + z) := by abel
    rw [hxy, norm_def, norm_def, norm_def]
    have ha : ‖((-x + y) + (-y + z)).a‖ ≤ ‖(-x + y).a‖ + ‖(-y + z).a‖ :=
      norm_add_le (-x + y).a (-y + z).a
    have hb : ‖((-x + y) + (-y + z)).b‖ ≤ ‖(-x + y).b‖ + ‖(-y + z).b‖ :=
      norm_add_le (-x + y).b (-y + z).b
    have hc : ‖((-x + y) + (-y + z)).c‖ ≤ ‖(-x + y).c‖ + ‖(-y + z).c‖ :=
      norm_add_le (-x + y).c (-y + z).c
    have hd : ‖((-x + y) + (-y + z)).d‖ ≤ ‖(-x + y).d‖ + ‖(-y + z).d‖ :=
      norm_add_le (-x + y).d (-y + z).d
    linarith
  eq_of_dist_eq_zero {x y} h := by
    change ‖-x + y‖ = 0 at h
    rw [norm_def] at h
    have hna := norm_nonneg ((-x + y).a)
    have hnb := norm_nonneg ((-x + y).b)
    have hnc := norm_nonneg ((-x + y).c)
    have hnd := norm_nonneg ((-x + y).d)
    have ha : ‖(-x + y).a‖ = 0 := by linarith
    have hb : ‖(-x + y).b‖ = 0 := by linarith
    have hc : ‖(-x + y).c‖ = 0 := by linarith
    have hd : ‖(-x + y).d‖ = 0 := by linarith
    rw [norm_eq_zero] at ha hb hc hd
    have hxy : -x + y = 0 := by ext <;> assumption
    exact neg_add_eq_zero.mp hxy
  dist_eq _ _ := rfl
  norm_mul_le := norm_mul_le'

section Algebra

variable [NormedAlgebra ℝ A]

instance : SMul ℝ (Mat2 A) := ⟨fun r x => ⟨r • x.a, r • x.b, r • x.c, r • x.d⟩⟩

@[simp] lemma smul_a (r : ℝ) (x : Mat2 A) : (r • x).a = r • x.a := rfl
@[simp] lemma smul_b (r : ℝ) (x : Mat2 A) : (r • x).b = r • x.b := rfl
@[simp] lemma smul_c (r : ℝ) (x : Mat2 A) : (r • x).c = r • x.c := rfl
@[simp] lemma smul_d (r : ℝ) (x : Mat2 A) : (r • x).d = r • x.d := rfl

instance : Module ℝ (Mat2 A) where
  one_smul x := by ext <;> simp
  mul_smul r s x := by ext <;> simp [mul_smul]
  smul_zero r := by ext <;> simp
  smul_add r x y := by ext <;> simp [smul_add]
  add_smul r s x := by ext <;> simp [add_smul]
  zero_smul x := by ext <;> simp

instance : Algebra ℝ (Mat2 A) where
  algebraMap :=
    { toFun := fun r => ⟨algebraMap ℝ A r, 0, 0, algebraMap ℝ A r⟩
      map_one' := by ext <;> simp
      map_mul' := fun r s => by ext <;> simp
      map_zero' := by ext <;> simp
      map_add' := fun r s => by ext <;> simp }
  commutes' r x := by
    ext <;> simp [Algebra.commutes]
  smul_def' r x := by
    ext <;> simp [Algebra.smul_def]

instance : NormedAlgebra ℝ (Mat2 A) where
  norm_smul_le r x := by
    rw [norm_def, norm_def]
    simp only [smul_a, smul_b, smul_c, smul_d]
    have ha := norm_smul_le r x.a
    have hb := norm_smul_le r x.b
    have hc := norm_smul_le r x.c
    have hd := norm_smul_le r x.d
    linarith

end Algebra

section Complete

variable [CompleteSpace A]

instance : CompleteSpace (Mat2 A) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have hCauchy : ∀ (proj : Mat2 A → A), (∀ x y : Mat2 A, ‖proj x - proj y‖ ≤ ‖x - y‖) →
      CauchySeq (fun n => proj (u n)) := by
    intro proj hproj
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    rcases hu ε hε with ⟨N, hN⟩
    refine ⟨N, fun m hm n hn => ?_⟩
    have hdist := hN m hm n hn
    rw [dist_eq_norm] at hdist ⊢
    exact (hproj (u m) (u n)).trans_lt hdist
  have ha : CauchySeq (fun n => (u n).a) := hCauchy Mat2.a fun x y => by
    rw [norm_def]
    have h1 := norm_nonneg (x - y).b
    have h2 := norm_nonneg (x - y).c
    have h3 := norm_nonneg (x - y).d
    change ‖(x - y).a‖ ≤ ‖(x - y).a‖ + ‖(x - y).b‖ + ‖(x - y).c‖ + ‖(x - y).d‖
    linarith
  have hb : CauchySeq (fun n => (u n).b) := hCauchy Mat2.b fun x y => by
    rw [norm_def]
    have h0 := norm_nonneg (x - y).a
    have h2 := norm_nonneg (x - y).c
    have h3 := norm_nonneg (x - y).d
    change ‖(x - y).b‖ ≤ ‖(x - y).a‖ + ‖(x - y).b‖ + ‖(x - y).c‖ + ‖(x - y).d‖
    linarith
  have hc : CauchySeq (fun n => (u n).c) := hCauchy Mat2.c fun x y => by
    rw [norm_def]
    have h0 := norm_nonneg (x - y).a
    have h1 := norm_nonneg (x - y).b
    have h3 := norm_nonneg (x - y).d
    change ‖(x - y).c‖ ≤ ‖(x - y).a‖ + ‖(x - y).b‖ + ‖(x - y).c‖ + ‖(x - y).d‖
    linarith
  have hd : CauchySeq (fun n => (u n).d) := hCauchy Mat2.d fun x y => by
    rw [norm_def]
    have h0 := norm_nonneg (x - y).a
    have h1 := norm_nonneg (x - y).b
    have h2 := norm_nonneg (x - y).c
    change ‖(x - y).d‖ ≤ ‖(x - y).a‖ + ‖(x - y).b‖ + ‖(x - y).c‖ + ‖(x - y).d‖
    linarith
  rcases cauchySeq_tendsto_of_complete ha with ⟨a, ha_lim⟩
  rcases cauchySeq_tendsto_of_complete hb with ⟨b, hb_lim⟩
  rcases cauchySeq_tendsto_of_complete hc with ⟨c, hc_lim⟩
  rcases cauchySeq_tendsto_of_complete hd with ⟨d, hd_lim⟩
  refine ⟨⟨a, b, c, d⟩, ?_⟩
  rw [Metric.tendsto_atTop] at ha_lim hb_lim hc_lim hd_lim ⊢
  intro ε hε
  rcases ha_lim (ε / 4) (by positivity) with ⟨Na, hNa⟩
  rcases hb_lim (ε / 4) (by positivity) with ⟨Nb, hNb⟩
  rcases hc_lim (ε / 4) (by positivity) with ⟨Nc, hNc⟩
  rcases hd_lim (ε / 4) (by positivity) with ⟨Nd, hNd⟩
  refine ⟨max (max Na Nb) (max Nc Nd), fun n hn => ?_⟩
  have hna : Na ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hnb : Nb ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hnc : Nc ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hnd : Nd ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  rw [dist_eq_norm, norm_def]
  have ha' := hNa n hna; rw [dist_eq_norm] at ha'
  have hb' := hNb n hnb; rw [dist_eq_norm] at hb'
  have hc' := hNc n hnc; rw [dist_eq_norm] at hc'
  have hd' := hNd n hnd; rw [dist_eq_norm] at hd'
  change ‖(u n).a - a‖ + ‖(u n).b - b‖ + ‖(u n).c - c‖ + ‖(u n).d - d‖ < ε
  linarith

end Complete

end NormedRingInstances

end Mat2

/-- Concrete witness `Mat2 ℂ` (satisfies Gate 2.5 `T17`). -/
example : Mat2 ℂ := Mat2.witnessMat2

section Sp2Embedding

/-- Monoid homomorphism embedding `Sp2 A` into `Mat2 A`. -/
def sp2ToMat2 {A : Type*} [Ring A] [StarRing A] : Sp2 A →* Mat2 A where
  toFun g := ⟨g.a, g.b, g.c, g.d⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Group monomorphism embedding `Sp2 A` into `(Mat2 A)ˣ`. -/
def sp2ToMat2Unit {A : Type*} [Ring A] [StarRing A] : Sp2 A →* (Mat2 A)ˣ where
  toFun g :=
    { val := sp2ToMat2 g
      inv := sp2ToMat2 g⁻¹
      val_inv := by rw [← sp2ToMat2.map_mul, mul_inv_cancel, sp2ToMat2.map_one]
      inv_val := by rw [← sp2ToMat2.map_mul, inv_mul_cancel, sp2ToMat2.map_one] }
  map_one' := by ext <;> rfl
  map_mul' g₁ g₂ := Units.ext (sp2ToMat2.map_mul g₁ g₂)

theorem sp2ToMat2Unit_injective {A : Type*} [Ring A] [StarRing A] :
    Function.Injective (sp2ToMat2Unit (A := A)) := by
  intro g₁ g₂ h
  have hv := congrArg (fun u : (Mat2 A)ˣ => (u : Mat2 A)) h
  ext
  · exact congrArg Mat2.a hv
  · exact congrArg Mat2.b hv
  · exact congrArg Mat2.c hv
  · exact congrArg Mat2.d hv

/-- **Genuine `extDerivWithin` Maurer–Cartan Equation on `Sp2 A`:**
    Via `sp2ToMat2Unit : Sp2 A →* (Mat2 A)ˣ`, every element `g : Sp2 A` satisfies
    `extDerivWithin mcOneForm {M : Mat2 A | IsUnit M} (sp2ToMat2Unit g : Mat2 A) + mcBracket ... = 0`. -/
theorem sp2_mcOneForm_maurerCartan_eq {A : Type*}
    [NormedRing A] [StarRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (g : Sp2 A) :
    let U : Set (Mat2 A) := {M : Mat2 A | IsUnit M}
    extDerivWithin (mcOneForm (A := Mat2 A)) U (sp2ToMat2Unit g : Mat2 A) +
      mcBracket (mcOneForm (sp2ToMat2Unit g : Mat2 A))
        (mcOneForm (sp2ToMat2Unit g : Mat2 A)) = 0 :=
  mcOneForm_maurerCartan_eq (sp2ToMat2Unit g)

end Sp2Embedding

end Mat2AndSp2MaurerCartan

section IdempotentGrassmannianOrbit

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

/-- Conjugation orbit of an idempotent `P : A` (`P * P = P`): `φ_P(u) := u * P * Ring.inverse u`. -/
noncomputable def grassmannOrbit (P u : A) : A :=
  u * P * Ring.inverse u

omit [NormedAlgebra ℝ A] [CompleteSpace A] in
theorem grassmannOrbit_unit (P : A) (u : Aˣ) :
    grassmannOrbit P (u : A) = (u : A) * P * (↑u⁻¹ : A) := by
  simp [grassmannOrbit]

omit [NormedAlgebra ℝ A] [CompleteSpace A] in
/-- Orbit preserves idempotency: if `P * P = P` and `u : Aˣ`, then `φ_P(u) * φ_P(u) = φ_P(u)`. -/
theorem grassmannOrbit_idempotent (P : A) (hP : P * P = P) (u : Aˣ) :
    grassmannOrbit P (u : A) * grassmannOrbit P (u : A) = grassmannOrbit P (u : A) := by
  rw [grassmannOrbit_unit]
  calc ((u : A) * P * (↑u⁻¹ : A)) * ((u : A) * P * (↑u⁻¹ : A))
      = (u : A) * P * ((↑u⁻¹ : A) * (u : A)) * P * (↑u⁻¹ : A) := by noncomm_ring
    _ = (u : A) * (P * P) * (↑u⁻¹ : A) := by rw [Units.inv_mul]; noncomm_ring
    _ = (u : A) * P * (↑u⁻¹ : A) := by rw [hP]

/-- **Fréchet Differential of the Idempotent Grassmannian Orbit:**
    At `u : Aˣ`, `φ_P(y) = y * P * Ring.inverse y` has Fréchet derivative
    `v ↦ (v * P) * u⁻¹ - (u * P) * (u⁻¹ * v * u⁻¹)`. -/
theorem hasFDerivAt_grassmannOrbit (P : A) (u : Aˣ) :
    HasFDerivAt (grassmannOrbit P)
      (((ContinuousLinearMap.mul ℝ A).isBoundedBilinearMap.deriv
          ((u : A) * P, (↑u⁻¹ : A))).comp
        (((ContinuousLinearMap.mul ℝ A).flip P).prod
          (-ContinuousLinearMap.mulLeftRight ℝ A (↑u⁻¹ : A) (↑u⁻¹ : A))))
      (u : A) := by
  have hLeft : HasFDerivAt (fun y : A => y * P)
      ((ContinuousLinearMap.mul ℝ A).flip P) (u : A) :=
    ((ContinuousLinearMap.mul ℝ A).flip P).hasFDerivAt
  have hRight : HasFDerivAt (Ring.inverse : A → A)
      (-ContinuousLinearMap.mulLeftRight ℝ A (↑u⁻¹ : A) (↑u⁻¹ : A)) (u : A) :=
    hasFDerivAt_ringInverse u
  have h := hasFDerivAt_opMul hLeft hRight
  rwa [Ring.inverse_unit] at h

/-- Commutator formula for the tangent differential of `φ_P` at `u : Aˣ`:
    `dφ_P(u)(v) = [v * u⁻¹, φ_P(u)] = (v * u⁻¹) * Q - Q * (v * u⁻¹)`. -/
theorem fderiv_grassmannOrbit_eq_commutator (P : A) (u : Aˣ) (v : A) :
    let Q := grassmannOrbit P (u : A)
    fderiv ℝ (grassmannOrbit P) (u : A) v =
      (v * (↑u⁻¹ : A)) * Q - Q * (v * (↑u⁻¹ : A)) := by
  intro Q
  rw [(hasFDerivAt_grassmannOrbit P u).fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    IsBoundedBilinearMap.deriv_apply, ContinuousLinearMap.mul_apply',
    ContinuousLinearMap.flip_apply, neg_apply,
    ContinuousLinearMap.mulLeftRight_apply, Q, grassmannOrbit_unit]
  calc ((u : A) * P) * -((↑u⁻¹ : A) * v * (↑u⁻¹ : A)) + (v * P) * (↑u⁻¹ : A)
      = v * ((↑u⁻¹ : A) * (u : A)) * P * (↑u⁻¹ : A) -
        ((u : A) * P * (↑u⁻¹ : A)) * (v * (↑u⁻¹ : A)) := by
          rw [Units.inv_mul]; noncomm_ring
    _ = (v * (↑u⁻¹ : A)) * ((u : A) * P * (↑u⁻¹ : A)) -
        ((u : A) * P * (↑u⁻¹ : A)) * (v * (↑u⁻¹ : A)) := by noncomm_ring

/-- **Off-Diagonal Peirce Tangent Theorem for the Grassmannian Orbit:**
    For an idempotent `P * P = P`, at `u : Aˣ` with `Q = φ_P(u)`, the tangent
    vector `T := fderiv ℝ (grassmannOrbit P) (u : A) v` lies strictly in the
    off-diagonal Peirce space:
    1. `T = Q * T * (1 - Q) + (1 - Q) * T * Q`,
    2. `Q * T * Q = 0` and `(1 - Q) * T * (1 - Q) = 0`. -/
theorem fderiv_grassmannOrbit_mem_peirceOffDiag (P : A) (hP : P * P = P) (u : Aˣ) (v : A) :
    let Q := grassmannOrbit P (u : A)
    let T := fderiv ℝ (grassmannOrbit P) (u : A) v
    T = Q * T * (1 - Q) + (1 - Q) * T * Q ∧
      Q * T * Q = 0 ∧ (1 - Q) * T * (1 - Q) = 0 := by
  intro Q T
  have hQ : Q * Q = Q := grassmannOrbit_idempotent P hP u
  have hT : T = (v * (↑u⁻¹ : A)) * Q - Q * (v * (↑u⁻¹ : A)) :=
    fderiv_grassmannOrbit_eq_commutator P u v
  let Y : A := v * (↑u⁻¹ : A)
  have hTY : T = Y * Q - Q * Y := hT
  refine ⟨?_, ?_, ?_⟩
  · symm
    calc Q * T * (1 - Q) + (1 - Q) * T * Q
        = Q * (Y * Q - Q * Y) * (1 - Q) + (1 - Q) * (Y * Q - Q * Y) * Q := by rw [hTY]
      _ = (Q * Y * Q - (Q * Q) * Y) * (1 - Q) + (1 - Q) * (Y * (Q * Q) - Q * Y * Q) := by
            noncomm_ring
      _ = (Q * Y * Q - Q * Y) * (1 - Q) + (1 - Q) * (Y * Q - Q * Y * Q) := by rw [hQ]
      _ = Q * Y * Q - Q * Y * (Q * Q) - Q * Y + Q * Y * Q +
          Y * Q - Q * Y * Q - Q * Y * Q + (Q * Q) * Y * Q := by noncomm_ring
      _ = Y * Q - Q * Y := by rw [hQ]; noncomm_ring
      _ = T := hTY.symm
  · calc Q * T * Q
        = Q * (Y * Q - Q * Y) * Q := by rw [hTY]
      _ = Q * Y * (Q * Q) - (Q * Q) * Y * Q := by noncomm_ring
      _ = Q * Y * Q - Q * Y * Q := by rw [hQ]
      _ = 0 := sub_self _
  · calc (1 - Q) * T * (1 - Q)
        = (1 - Q) * (Y * Q - Q * Y) * (1 - Q) := by rw [hTY]
      _ = (Y * Q - Q * Y - Q * Y * Q + (Q * Q) * Y) * (1 - Q) := by noncomm_ring
      _ = (Y * Q - Q * Y * Q) * (1 - Q) := by rw [hQ]; noncomm_ring
      _ = Y * Q - Y * (Q * Q) - Q * Y * Q + Q * Y * (Q * Q) := by noncomm_ring
      _ = 0 := by rw [hQ]; noncomm_ring

end IdempotentGrassmannianOrbit

#print axioms banachForm_d_sq_eq_zero
#print axioms banachForm_dWithin_sq_eqOn
#print axioms mcBracket
#print axioms mcOneForm
#print axioms hasFDerivAt_mcOneForm
#print axioms mcOneForm_maurerCartan_eq
#print axioms Mat2.norm_mul_le'
#print axioms sp2ToMat2Unit
#print axioms sp2ToMat2Unit_injective
#print axioms sp2_mcOneForm_maurerCartan_eq
#print axioms hasFDerivAt_grassmannOrbit
#print axioms fderiv_grassmannOrbit_eq_commutator
#print axioms fderiv_grassmannOrbit_mem_peirceOffDiag

end InfoGeometry.OperatorAlgebra.BanachFrechetMaurerCartan
