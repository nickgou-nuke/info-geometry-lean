/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
module

public import Mathlib.Algebra.CharP.Invertible
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.List.OfFn
public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.LinearAlgebra.TensorAlgebra.Basis

@[expose] public section

/-!
# Binary words in tensor and Clifford algebras

The two letters index an orthonormal basis of the rational plane. At depth n,
doubling each letter gives 2^n distinct tensor words. All of them map to one
under the Clifford quotient. Swapping two distinct generators still changes
the product in this same quotient.
-/

set_option autoImplicit false
noncomputable section

namespace InfoGeometry.Algebra.WordClifford

section Words

variable {R M D : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The quotient by the defining Clifford congruence. -/
def project (Q : QuadraticForm R M) : TensorAlgebra R M →ₐ[R] CliffordAlgebra Q :=
  RingCon.mkₐ R (CliffordAlgebra.ringCon Q)

theorem project_surjective (Q : QuadraticForm R M) : Function.Surjective (project Q) :=
  RingCon.mkₐ_surjective (α := R) (CliffordAlgebra.ringCon Q)

@[simp] theorem project_ι (Q : QuadraticForm R M) (x : M) :
    project Q (TensorAlgebra.ι R x) = CliffordAlgebra.ι Q x := rfl

variable (R) in
/-- Multiply generators in the indicated order. -/
def tensorWord (v : D → M) (w : List D) : TensorAlgebra R M :=
  (w.map fun i => TensorAlgebra.ι R (v i)).prod

@[simp] theorem tensorWord_nil (v : D → M) : tensorWord R v [] = 1 := rfl

@[simp] theorem tensorWord_cons (v : D → M) (i : D) (w : List D) :
    tensorWord R v (i :: w) = TensorAlgebra.ι R (v i) * tensorWord R v w := rfl

theorem project_tensorWord (Q : QuadraticForm R M) (v : D → M) (w : List D) :
    project Q (tensorWord R v w) = (w.map fun i => CliffordAlgebra.ι Q (v i)).prod := by
  induction w with
  | nil => simp
  | cons i w ih => simp only [tensorWord_cons, map_mul, project_ι, ih, List.map_cons,
      List.prod_cons]

/-- A doubled letter contracts to a scalar, leaving the suffix in its original order. -/
theorem project_pair (Q : QuadraticForm R M) (v : D → M) (i : D) (w : List D) :
    project Q (tensorWord R v (i :: i :: w)) =
      algebraMap R (CliffordAlgebra Q) (Q (v i)) * project Q (tensorWord R v w) := by
  rw [tensorWord_cons, tensorWord_cons, map_mul, map_mul, project_ι,
    ← mul_assoc, CliffordAlgebra.ι_sq_scalar]

/-- A word of basis vectors can be recovered from its tensor by evaluating
in the monoid algebra of the free monoid. -/
theorem tensorWord_linearIndependent (b : Module.Basis D R M) :
    LinearIndependent R (tensorWord R b) := by
  let read := FreeAlgebra.lift R (fun i : D => MonoidAlgebra.of R (FreeMonoid D) (.of i))
  have h (w : List D) :
      read (TensorAlgebra.equivFreeAlgebra b (tensorWord R b w)) =
        MonoidAlgebra.of R (FreeMonoid D) (.ofList w) := by
    induction w with
    | nil => rw [tensorWord_nil, map_one, map_one, FreeMonoid.ofList_nil, map_one]
    | cons i w ih =>
      rw [tensorWord_cons, map_mul, map_mul, ih, TensorAlgebra.equivFreeAlgebra_ι_apply,
        FreeMonoid.ofList_cons, map_mul]
      simp only [read, FreeAlgebra.lift_ι_apply]
  let decode := read.toLinearMap.comp (TensorAlgebra.equivFreeAlgebra b).toLinearEquiv.toLinearMap
  apply LinearIndependent.of_comp decode
  have he : decode ∘ tensorWord R b =
      (MonoidAlgebra.basis (FreeMonoid D) R) ∘ FreeMonoid.ofList := by
    funext w
    exact h w
  rw [he]
  exact (MonoidAlgebra.basis (FreeMonoid D) R).linearIndependent.comp _
    (fun _ _ e => congrArg FreeMonoid.toList e)

theorem tensorWord_injective [Nontrivial R] (b : Module.Basis D R M) :
    Function.Injective (tensorWord R b) :=
  (tensorWord_linearIndependent b).injective

/-- Replace every letter by two adjacent copies. -/
def doubled : List D → List D
  | [] => []
  | i :: w => i :: i :: doubled w

theorem doubled_injective : Function.Injective (doubled (D := D)) := by
  intro u
  induction u with
  | nil =>
    intro w h
    cases w with
    | nil => rfl
    | cons => simp [doubled] at h
  | cons i u ih =>
    intro w h
    cases w with
    | nil => simp [doubled] at h
    | cons j w =>
      change i :: i :: doubled u = j :: j :: doubled w at h
      obtain ⟨hij, ht⟩ := List.cons.inj h
      rw [hij, ih (List.cons.inj ht).2]

@[simp] theorem doubled_length (w : List D) : (doubled w).length = 2 * w.length := by
  induction w with
  | nil => rfl
  | cons i w ih => simp [doubled, ih, Nat.mul_add]

theorem project_doubled (Q : QuadraticForm R M) (v : D → M)
    (hv : ∀ i, Q (v i) = 1) (w : List D) :
    project Q (tensorWord R v (doubled w)) = 1 := by
  induction w with
  | nil => simp [doubled]
  | cons i w ih => rw [doubled, project_pair, hv, map_one, one_mul, ih]

end Words

/-- Sum of squares on the rational plane with coordinates indexed by bits. -/
def bitForm : QuadraticForm ℚ (Bool → ℚ) :=
  QuadraticMap.weightedSumSquares ℚ (fun _ : Bool => (1 : ℚ))

@[simp] theorem bitForm_basis (i : Bool) : bitForm (Pi.basisFun ℚ Bool i) = 1 := by
  cases i <;> simp [bitForm, Pi.single_apply]

theorem bitForm_ortho :
    bitForm.IsOrtho (Pi.basisFun ℚ Bool false) (Pi.basisFun ℚ Bool true) := by
  simp [QuadraticMap.isOrtho_def, bitForm, Pi.single_apply]

/-- Embed all binary addresses of depth n as tensor words of length 2n. -/
def address (n : ℕ) : (Fin n → Bool) ↪ TensorAlgebra ℚ (Bool → ℚ) where
  toFun w := tensorWord ℚ (Pi.basisFun ℚ Bool) (doubled (List.ofFn w))
  inj' := (tensorWord_injective (Pi.basisFun ℚ Bool)).comp
    (doubled_injective.comp List.ofFn_injective)

@[simp] theorem project_address {n : ℕ} (w : Fin n → Bool) :
    project bitForm (address n w) = 1 :=
  project_doubled bitForm (Pi.basisFun ℚ Bool) bitForm_basis (List.ofFn w)

/-- A finite subset of the unit fiber, with no choice of equality on the tensor algebra. -/
def stage (n : ℕ) : Finset (TensorAlgebra ℚ (Bool → ℚ)) := Finset.univ.map (address n)

@[simp] theorem stage_card (n : ℕ) : (stage n).card = 2 ^ n := by
  simp [stage]

theorem stage_in_unit_fiber {n : ℕ} {t : TensorAlgebra ℚ (Bool → ℚ)} (ht : t ∈ stage n) :
    project bitForm t = 1 := by
  obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp ht
  exact project_address w

/-- Distinct doubled words form a linearly independent family. -/
theorem address_linearIndependent (n : ℕ) : LinearIndependent ℚ (address n) :=
  (tensorWord_linearIndependent (Pi.basisFun ℚ Bool)).comp
    (fun w : Fin n → Bool => doubled (List.ofFn w))
    (doubled_injective.comp List.ofFn_injective)

/-- The finite-dimensional span of the doubled words at depth n. -/
def addressSpan (n : ℕ) : Submodule ℚ (TensorAlgebra ℚ (Bool → ℚ)) :=
  Submodule.span ℚ (Set.range (address n))

/-- Restriction of the quotient map to the span of the stage. -/
def restricted (n : ℕ) : addressSpan n →ₗ[ℚ] CliffordAlgebra bitForm :=
  (project bitForm).toLinearMap.domRestrict (addressSpan n)

theorem addressSpan_finrank (n : ℕ) : Module.finrank ℚ (addressSpan n) = 2 ^ n := by
  unfold addressSpan
  rw [finrank_span_eq_card (address_linearIndependent n)]
  simp

theorem restricted_rank (n : ℕ) :
    Module.finrank ℚ (LinearMap.range (restricted n)) = 1 := by
  have h : (project bitForm).toLinearMap '' Set.range (address n) =
      ({1} : Set (CliffordAlgebra bitForm)) := by
    ext z
    constructor
    · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
      exact project_address w
    · intro hz
      change z = 1 at hz
      subst z
      let w : Fin n → Bool := fun _ => false
      exact ⟨address n w, ⟨w, rfl⟩, project_address w⟩
  unfold restricted
  rw [LinearMap.range_domRestrict, addressSpan, Submodule.map_span, h]
  exact finrank_span_singleton (one_ne_zero : (1 : CliffordAlgebra bitForm) ≠ 0)

/-- Exact dimension lost in passing to the Clifford quotient on this span. -/
theorem restricted_nullity (n : ℕ) :
    Module.finrank ℚ (LinearMap.ker (restricted n)) = 2 ^ n - 1 := by
  let : Module.Finite ℚ (addressSpan n) :=
    Module.Finite.span_of_finite ℚ (Set.finite_range (address n))
  have h := LinearMap.finrank_range_add_finrank_ker (restricted n)
  rw [restricted_rank, addressSpan_finrank] at h
  rw [← h, Nat.add_comm 1 _, Nat.add_sub_cancel]

/-- The two Clifford generators retain information about order. -/
theorem swapped_products_ne :
    project bitForm (tensorWord ℚ (Pi.basisFun ℚ Bool) [false, true]) ≠
      project bitForm (tensorWord ℚ (Pi.basisFun ℚ Bool) [true, false]) := by
  let X := CliffordAlgebra.ι bitForm (Pi.basisFun ℚ Bool false)
  let Y := CliffordAlgebra.ι bitForm (Pi.basisFun ℚ Bool true)
  have hx : X * X = 1 := by
    unfold X
    rw [CliffordAlgebra.ι_sq_scalar, bitForm_basis, map_one]
  have hy : Y * Y = 1 := by
    unfold Y
    rw [CliffordAlgebra.ι_sq_scalar, bitForm_basis, map_one]
  have h : X * Y + Y * X = 0 := CliffordAlgebra.ι_mul_ι_add_swap_of_isOrtho bitForm_ortho
  intro he
  simp only [tensorWord_cons, tensorWord_nil, map_mul, project_ι, mul_one] at he
  change X * Y = Y * X at he
  rw [← he] at h
  have hh := congrArg (fun t => X * t * Y) h
  change X * (X * Y + X * Y) * Y = X * 0 * Y at hh
  rw [mul_add, add_mul, ← mul_assoc X X Y, hx, one_mul, hy, mul_zero, zero_mul] at hh
  apply ((isUnit_of_invertible (2 : ℚ)).map (algebraMap ℚ (CliffordAlgebra bitForm))).ne_zero
  rw [← one_add_one_eq_two, map_add, map_one]
  exact hh

end InfoGeometry.Algebra.WordClifford
