/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.LinearAlgebra.TensorProduct.Graded.Internal
import Mathlib.LinearAlgebra.DirectSum.TensorProduct
import Mathlib.LinearAlgebra.CliffordAlgebra.Grading
import Mathlib.LinearAlgebra.CliffordAlgebra.Star
import Mathlib.LinearAlgebra.CliffordAlgebra.Prod
import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.Star.TensorProduct
import Mathlib.Algebra.Star.StarAlgHom
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import InfoGeometry.Clifford.Cl11Matrix
import InfoGeometry.Algebra.Cl11Fermions
import InfoGeometry.Clifford.Cl11GradedMorita
import InfoGeometry.Clifford.Cl11GradedTensorMorita
import InfoGeometry.Clifford.Cl11GradedAdjoint
import InfoGeometry.Clifford.Tower
import InfoGeometry.Algebra.FiniteSuperTensorKoszul
import InfoGeometry.Algebra.SupermatrixKoszul

/-!
# $\mathbb{Z}_2$-Graded Koszul Tensor Product and `Cl(1,1)` Actions

This module formalizes the general $\mathbb{Z}_2$-graded Koszul tensor product
`𝒜 ᵍ⊗[R] ℬ` (`GradedTensorProduct R 𝒜 ℬ`), its total `ZMod 2` `GradedAlgebra`
structure, its Koszul-signed `StarRing` / `StarModule` structure, embeddings,
supercommutation, associativity, graded swap, separation witnesses, and explicit
`Cl(1,1)` and graded-tower representations/bimodule actions.

## Mathematical Scope and Non-Claims (`SPEC-R3` §2.2 & §4.1)

1. **Purely Algebraic Construction (`BUCKET 1/2`)**:
   On `𝒜 ᵍ⊗[R] ℬ`, homogeneous multiplication obeys the Koszul sign rule
   `(a ᵍ⊗ₜ b) * (a' ᵍ⊗ₜ b') = (-1)^(|b||a'|) • ((a * a') ᵍ⊗ₜ (b * b'))`,
   and the Koszul-signed involution obeys
   `star (a ᵍ⊗ₜ b) = (-1)^(|a||b|) • (star a ᵍ⊗ₜ star b)`.
2. **Naive Untwisted Star Fails Anti-Multiplicativity**:
   Dropping the sign `(-1)^(|a||b|)` in `(a ᵍ⊗ₜ b)*` violates `(x * y)* = y* * x*`
   on odd-odd tensors (`naiveStar_oddOdd_antiMul_ne`, `naiveStar_not_antiMul_cl11`).
3. **Untwisted Tensor Product Separation**:
   The ordinary tensor product `A ⊗[R] B` is NOT isomorphic as an algebra (nor in
   general even as a ring, e.g. for `Cl(1)`) to `𝒜 ᵍ⊗[R] ℬ`
   (`of_not_algHom_of_odd`, `cl1_untwisted_not_ringEquiv_koszul`).
4. **Graded $C^*$-Norm & Product-State Caveats (`BUCKET 3` Warning)**:
   Over `ℂ`, the algebraic Koszul tensor product `𝒜 ᵍ⊗[ℂ] ℬ` does NOT automatically
   carry a `NormedRing`, `CompleteSpace`, `CStarRing`, or unique `CStarAlgebra` norm
   without grading-compatibility of the norm (continuous extension of `θ_A ⊗ θ_B`)
   and nuclearity hypotheses (Crismale–Rossi–Zurlo `2112.03988`). Moreover, a
   product functional `φ₁ ⊗ φ₂` on `𝒜 ᵍ⊗[ℂ] ℬ` is guaranteed positive/a state only
   when at least one factor state is even (`φᵢ ∘ θᵢ = φᵢ`,
   Crismale–Duvenhage–Fidaleo `2010.07296` §2).
5. **Two Distinct `Star` Conventions on `Cl(1,1)`**:
   Mathlib's `CliffordAlgebra.instStarRing` is Clifford conjugation
   (`reverse ∘ involute`, negating both `ι(1,0)` and `ι(0,1)`), whereas matrix
   transpose under `cl11StandardEquiv` is `Cl11GradedAdjoint.headAdjoint`
   (fixing `ι(1,0)` and negating `ι(0,1)`). We keep them strictly separate via
   `Cl11TransposeStar` and prove `cl11_tensorAdjoint_eq_koszulStar`.
-/

set_option autoImplicit false

noncomputable section

open scoped DirectSum TensorProduct Matrix Kronecker

namespace InfoGeometry.Algebra.Z2GradedKoszulTensor

universe u v w v₁ v₂ v₃

/-! ## Part 1A: `ZMod 2`-Graded Star Compatibility, Sign Helpers, and Parity Automorphisms -/

section SignAndParity

/-- Compatibility of a `Star` operation with a `ZMod 2`-grading: each homogeneous
piece is closed under `star`. -/
def IsZ2GradedStarAlgebra {R A : Type*} [CommRing R] [Ring A] [Algebra R A] [Star A]
    (𝒜 : ZMod 2 → Submodule R A) : Prop :=
  ∀ (k : ZMod 2) {a : A}, a ∈ 𝒜 k → star a ∈ 𝒜 k

theorem isZ2GradedStarAlgebra_star_mem_iff {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    [InvolutiveStar A] {𝒜 : ZMod 2 → Submodule R A} (h𝒜 : IsZ2GradedStarAlgebra 𝒜)
    {k : ZMod 2} {a : A} :
    star a ∈ 𝒜 k ↔ a ∈ 𝒜 k :=
  ⟨fun h => by simpa using h𝒜 k h, h𝒜 k⟩

theorem decompose_star {R A : Type*} [CommRing R] [StarRing R] [Ring A] [Algebra R A] [StarRing A]
    [StarModule R A] {𝒜 : ZMod 2 → Submodule R A} [GradedAlgebra 𝒜]
    (h𝒜 : IsZ2GradedStarAlgebra 𝒜) (a : A) (k : ZMod 2) :
    ((DirectSum.decompose 𝒜 (star a) k : 𝒜 k) : A) =
      star ((DirectSum.decompose 𝒜 a k : 𝒜 k) : A) := by
  induction a using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | homogeneous x =>
      rename_i i
      have hx : star (x : A) ∈ 𝒜 i := h𝒜 i x.2
      rw [DirectSum.decompose_coe, DirectSum.decompose_of_mem 𝒜 hx]
      by_cases hk : i = k
      · subst hk; simp
      · simp [DirectSum.of_apply, hk]
  | add x y hx hy =>
      simp only [star_add, DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add,
        hx, hy]

private theorem zmod2_cases (i : ZMod 2) : i = 0 ∨ i = 1 := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := by decide

private theorem zmod2_one_ne_zero : (1 : ZMod 2) ≠ 0 := by decide

/-- Converts `(-1 : ℤˣ) ^ k • m` (`k : ZMod 2`) to `(-1 : R) ^ k.val • m` in any `R`-module. -/
theorem unitsNegOne_uzpow_smul {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (k : ZMod 2) (m : M) :
    ((-1 : ℤˣ) ^ k) • m = ((-1 : R) ^ k.val) • m := by
  rcases zmod2_cases k with rfl | rfl
  · rw [uzpow_zero, one_smul, ZMod.val_zero, pow_zero, one_smul]
  · rw [uzpow_one, Units.neg_smul, one_smul, ZMod.val_one, pow_one, neg_one_smul]

/-- `star` commutes with `(-1 : ℤˣ) ^ k • ·` in any `StarModule`. -/
theorem star_units_uzpow_smul {R M : Type*} [Ring R] [StarRing R] [AddCommGroup M]
    [StarAddMonoid M] [Module R M] [StarModule R M] (k : ZMod 2) (m : M) :
    star (((-1 : ℤˣ) ^ k) • m) = ((-1 : ℤˣ) ^ k) • star m := by
  rcases zmod2_cases k with rfl | rfl
  · rw [uzpow_zero, one_smul, one_smul]
  · rw [uzpow_one, Units.neg_smul, one_smul, star_neg, Units.neg_smul, one_smul]

/-- Canonical parity automorphism `x ↦ x₀ - x₁` of any `ZMod 2`-graded `R`-algebra. -/
def parityAut {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (𝒜 : ZMod 2 → Submodule R A) [GradedAlgebra 𝒜] : A ≃ₐ[R] A :=
  let f : A →ₗ[R] A := GradedAlgebra.proj 𝒜 0 - GradedAlgebra.proj 𝒜 1
  have hf_even : ∀ {a : A}, a ∈ 𝒜 0 → f a = a := fun {a} ha => by
    change GradedAlgebra.proj 𝒜 0 a - GradedAlgebra.proj 𝒜 1 a = a
    rw [GradedAlgebra.proj_apply, GradedAlgebra.proj_apply,
      DirectSum.decompose_of_mem 𝒜 ha, DirectSum.of_eq_same]
    simp [DirectSum.of_apply, zmod2_one_ne_zero.symm]
  have hf_odd : ∀ {a : A}, a ∈ 𝒜 1 → f a = -a := fun {a} ha => by
    change GradedAlgebra.proj 𝒜 0 a - GradedAlgebra.proj 𝒜 1 a = -a
    rw [GradedAlgebra.proj_apply, GradedAlgebra.proj_apply,
      DirectSum.decompose_of_mem 𝒜 ha, DirectSum.of_eq_same]
    simp [DirectSum.of_apply]
  have hf_invol : Function.Involutive f := by
    intro a
    induction a using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => simp
    | homogeneous x =>
        rename_i i
        rcases zmod2_cases i with rfl | rfl
        · rw [hf_even x.2, hf_even x.2]
        · rw [hf_odd x.2, map_neg, hf_odd x.2, neg_neg]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  AlgEquiv.ofLinearEquiv
    (LinearEquiv.ofInvolutive f hf_invol)
    (by
      change f 1 = 1
      exact hf_even SetLike.GradedOne.one_mem)
    (by
      intro x y
      change f (x * y) = f x * f y
      induction x using DirectSum.Decomposition.inductionOn 𝒜 with
      | zero => simp
      | homogeneous x =>
          rename_i i
          induction y using DirectSum.Decomposition.inductionOn 𝒜 with
          | zero => simp
          | homogeneous y =>
              rename_i j
              rcases zmod2_cases i with rfl | rfl <;> rcases zmod2_cases j with rfl | rfl
              · rw [hf_even (SetLike.GradedMul.mul_mem x.2 y.2), hf_even x.2, hf_even y.2]
              · rw [hf_odd (by simpa using SetLike.GradedMul.mul_mem x.2 y.2),
                  hf_even x.2, hf_odd y.2, mul_neg]
              · rw [hf_odd (by simpa using SetLike.GradedMul.mul_mem x.2 y.2),
                  hf_odd x.2, hf_even y.2, neg_mul]
              · have h0 : (x : A) * y ∈ 𝒜 0 := by
                  simpa [zmod2_one_add_one] using SetLike.GradedMul.mul_mem x.2 y.2
                rw [hf_even h0, hf_odd x.2, hf_odd y.2, neg_mul_neg]
          | add y₁ y₂ hy₁ hy₂ => simp only [mul_add, map_add, hy₁, hy₂]
      | add x₁ x₂ hx₁ hx₂ => simp only [add_mul, map_add, hx₁, hx₂])

@[simp] theorem parityAut_even {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (𝒜 : ZMod 2 → Submodule R A) [GradedAlgebra 𝒜] {a : A} (ha : a ∈ 𝒜 0) :
    parityAut 𝒜 a = a := by
  change GradedAlgebra.proj 𝒜 0 a - GradedAlgebra.proj 𝒜 1 a = a
  rw [GradedAlgebra.proj_apply, GradedAlgebra.proj_apply, DirectSum.decompose_of_mem 𝒜 ha,
    DirectSum.of_eq_same]
  simp [DirectSum.of_apply, zmod2_one_ne_zero.symm]

@[simp] theorem parityAut_odd {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (𝒜 : ZMod 2 → Submodule R A) [GradedAlgebra 𝒜] {a : A} (ha : a ∈ 𝒜 1) :
    parityAut 𝒜 a = -a := by
  change GradedAlgebra.proj 𝒜 0 a - GradedAlgebra.proj 𝒜 1 a = -a
  rw [GradedAlgebra.proj_apply, GradedAlgebra.proj_apply, DirectSum.decompose_of_mem 𝒜 ha,
    DirectSum.of_eq_same]
  simp [DirectSum.of_apply]

theorem parityAut_involutive {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (𝒜 : ZMod 2 → Submodule R A) [GradedAlgebra 𝒜] :
    Function.Involutive (parityAut 𝒜) := by
  intro a
  induction a using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | homogeneous x =>
      rename_i i
      rcases zmod2_cases i with rfl | rfl
      · rw [parityAut_even 𝒜 x.2, parityAut_even 𝒜 x.2]
      · rw [parityAut_odd 𝒜 x.2, map_neg, parityAut_odd 𝒜 x.2, neg_neg]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

theorem parityAut_star {R A : Type*} [CommRing R] [Ring A] [Algebra R A] [StarRing A]
    (𝒜 : ZMod 2 → Submodule R A) [GradedAlgebra 𝒜] (h𝒜 : IsZ2GradedStarAlgebra 𝒜) (a : A) :
    parityAut 𝒜 (star a) = star (parityAut 𝒜 a) := by
  induction a using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | homogeneous x =>
      rename_i i
      rcases zmod2_cases i with rfl | rfl
      · rw [parityAut_even 𝒜 (h𝒜 0 x.2), parityAut_even 𝒜 x.2]
      · rw [parityAut_odd 𝒜 (h𝒜 1 x.2), parityAut_odd 𝒜 x.2, star_neg]
  | add x y hx hy => simp only [star_add, map_add, hx, hy]

/-- `ZMod 2` grading on an `R`-algebra induced by an algebra automorphism `σ`
(intended to be involutive, with `Invertible (2 : R)` for decomposition). -/
def involutionGrading {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (σ : A ≃ₐ[R] A) :
    ZMod 2 → Submodule R A
  | 0 =>
    { carrier := {a : A | σ a = a}
      zero_mem' := map_zero σ
      add_mem' := fun {a b} ha hb => by change σ (a + b) = a + b; rw [map_add, ha, hb]
      smul_mem' := fun r {a} ha => by change σ (r • a) = r • a; rw [map_smul, ha] }
  | 1 =>
    { carrier := {a : A | σ a = -a}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb => by
        change σ (a + b) = -(a + b); rw [map_add, ha, hb, neg_add]
      smul_mem' := fun r {a} ha => by
        change σ (r • a) = -(r • a); rw [map_smul, ha, smul_neg] }

theorem involutionGrading_even {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (σ : A ≃ₐ[R] A) {a : A} (ha : a ∈ involutionGrading σ 0) : σ a = a := ha

theorem involutionGrading_odd {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (σ : A ≃ₐ[R] A) {a : A} (ha : a ∈ involutionGrading σ 1) : σ a = -a := ha

private def invEvenHom {R A : Type*} [CommRing R] [Invertible (2 : R)] [Ring A] [Algebra R A]
    (σ : A ≃ₐ[R] A) (hσ : Function.Involutive σ) : A →+ involutionGrading σ 0 where
  toFun a :=
    ⟨⅟(2 : R) • (a + σ a), by
      change σ (⅟(2 : R) • (a + σ a)) = ⅟(2 : R) • (a + σ a)
      rw [map_smul, map_add, hσ a, add_comm]⟩
  map_zero' := Subtype.ext (by simp)
  map_add' a b := by
    apply Subtype.ext
    change ⅟(2 : R) • (a + b + σ (a + b)) = ⅟(2 : R) • (a + σ a) + ⅟(2 : R) • (b + σ b)
    rw [map_add, ← smul_add]
    congr 1; abel

private def invOddHom {R A : Type*} [CommRing R] [Invertible (2 : R)] [Ring A] [Algebra R A]
    (σ : A ≃ₐ[R] A) (hσ : Function.Involutive σ) : A →+ involutionGrading σ 1 where
  toFun a :=
    ⟨⅟(2 : R) • (a - σ a), by
      change σ (⅟(2 : R) • (a - σ a)) = -(⅟(2 : R) • (a - σ a))
      rw [map_smul, map_sub, hσ a, ← smul_neg, neg_sub]⟩
  map_zero' := Subtype.ext (by simp)
  map_add' a b := by
    apply Subtype.ext
    change ⅟(2 : R) • (a + b - σ (a + b)) = ⅟(2 : R) • (a - σ a) + ⅟(2 : R) • (b - σ b)
    rw [map_add, ← smul_add]
    congr 1; abel

private def invDecomposeAdd {R A : Type*} [CommRing R] [Invertible (2 : R)] [Ring A] [Algebra R A]
    (σ : A ≃ₐ[R] A) (hσ : Function.Involutive σ) :
    A →+ DirectSum (ZMod 2) (fun i => involutionGrading σ i) :=
  (DirectSum.of (fun i => involutionGrading σ i) 0).comp (invEvenHom σ hσ) +
    (DirectSum.of (fun i => involutionGrading σ i) 1).comp (invOddHom σ hσ)

/-- Any involutive `R`-algebra automorphism over a ring where `2` is invertible induces a
`ZMod 2` `GradedAlgebra`. -/
@[instance_reducible]
def instGradedAlgebraInvolutionGrading {R A : Type*} [CommRing R] [Invertible (2 : R)]
    [Ring A] [Algebra R A] (σ : A ≃ₐ[R] A) (hσ : Function.Involutive σ) :
    GradedAlgebra (involutionGrading σ) where
  one_mem := map_one σ
  mul_mem {i j} {a b} ha hb := by
    rcases zmod2_cases i with rfl | rfl <;> rcases zmod2_cases j with rfl | rfl
    · change σ (a * b) = a * b
      rw [map_mul, involutionGrading_even σ ha, involutionGrading_even σ hb]
    · change σ (a * b) = -(a * b)
      rw [map_mul, involutionGrading_even σ ha, involutionGrading_odd σ hb, mul_neg]
    · change σ (a * b) = -(a * b)
      rw [map_mul, involutionGrading_odd σ ha, involutionGrading_even σ hb, neg_mul]
    · change σ (a * b) = a * b
      rw [map_mul, involutionGrading_odd σ ha, involutionGrading_odd σ hb, neg_mul_neg]
  decompose' := invDecomposeAdd σ hσ
  left_inv a := by
    change DirectSum.coeAddMonoidHom (involutionGrading σ) (invDecomposeAdd σ hσ a) = a
    dsimp [invDecomposeAdd]
    rw [map_add, DirectSum.coeAddMonoidHom_of, DirectSum.coeAddMonoidHom_of]
    change ⅟(2 : R) • (a + σ a) + ⅟(2 : R) • (a - σ a) = a
    rw [← smul_add, show (a + σ a) + (a - σ a) = (2 : R) • a by rw [two_smul]; abel,
      smul_smul, invOf_mul_self, one_smul]
  right_inv x := by
    induction x using DirectSum.induction_on with
    | zero => simp [map_zero]
    | of i xi =>
        rcases zmod2_cases i with rfl | rfl
        · have he : σ (xi : A) = xi := involutionGrading_even σ xi.2
          have hsub0 : invEvenHom σ hσ (xi : A) = xi := by
            apply Subtype.ext
            change ⅟(2 : R) • ((xi : A) + σ xi) = xi
            rw [he, ← two_smul R, smul_smul, invOf_mul_self, one_smul]
          have hsub1 : invOddHom σ hσ (xi : A) = 0 := by
            apply Subtype.ext
            change ⅟(2 : R) • ((xi : A) - σ xi) = 0
            rw [he, sub_self, smul_zero]
          dsimp [invDecomposeAdd]
          rw [DirectSum.coeAddMonoidHom_of, hsub0, hsub1, map_zero, add_zero]
        · have ho : σ (xi : A) = -xi := involutionGrading_odd σ xi.2
          have hsub0 : invEvenHom σ hσ (xi : A) = 0 := by
            apply Subtype.ext
            change ⅟(2 : R) • ((xi : A) + σ xi) = 0
            rw [ho, add_neg_cancel, smul_zero]
          have hsub1 : invOddHom σ hσ (xi : A) = xi := by
            apply Subtype.ext
            change ⅟(2 : R) • ((xi : A) - σ xi) = xi
            rw [ho, sub_neg_eq_add, ← two_smul R, smul_smul, invOf_mul_self, one_smul]
          dsimp [invDecomposeAdd]
          rw [DirectSum.coeAddMonoidHom_of, hsub0, hsub1, map_zero, zero_add]
    | add x y hx hy =>
        rw [map_add, (invDecomposeAdd σ hσ).map_add, hx, hy]

theorem isZ2GradedStarAlgebra_involutionGrading {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    [StarRing A] (σ : A ≃ₐ[R] A) (hStar : ∀ a : A, σ (star a) = star (σ a)) :
    IsZ2GradedStarAlgebra (involutionGrading σ) := by
  intro k a ha
  rcases zmod2_cases k with rfl | rfl
  · change σ (star a) = star a
    rw [hStar, involutionGrading_even σ ha]
  · change σ (star a) = -star a
    rw [hStar, involutionGrading_odd σ ha, star_neg]

/-- Trivial `ZMod 2` grading on an arbitrary `R`-algebra (`0 ↦ ⊤`, `1 ↦ ⊥`). -/
def trivialZ2Grading (R A : Type*) [CommRing R] [Ring A] [Algebra R A] :
    ZMod 2 → Submodule R A :=
  fun i => if i = 0 then ⊤ else ⊥

instance instGradedAlgebraTrivialZ2Grading (R A : Type*) [CommRing R] [Ring A] [Algebra R A] :
    GradedAlgebra (trivialZ2Grading R A) where
  one_mem := by simp [trivialZ2Grading]
  mul_mem {i j} {a b} ha hb := by
    rcases zmod2_cases i with rfl | rfl <;> rcases zmod2_cases j with rfl | rfl
    · simp [trivialZ2Grading]
    · have hb0 : b = 0 := by simpa [trivialZ2Grading, zmod2_one_ne_zero] using hb
      simp [hb0]
    · have ha0 : a = 0 := by simpa [trivialZ2Grading, zmod2_one_ne_zero] using ha
      simp [ha0]
    · change a * b ∈ trivialZ2Grading R A (1 + 1)
      rw [zmod2_one_add_one]
      simp [trivialZ2Grading]
  decompose' a :=
    DirectSum.of (fun i => trivialZ2Grading R A i) 0 ⟨a, by simp [trivialZ2Grading]⟩
  left_inv a := by simp [DirectSum.coeAddMonoidHom_of]
  right_inv x := by
    have hzero :
        (DirectSum.of (fun i => trivialZ2Grading R A i) 0) ⟨0, by simp [trivialZ2Grading]⟩ = 0 :=
      (DirectSum.of (fun i => trivialZ2Grading R A i) 0).map_zero
    have hadd : ∀ a b : A,
        (DirectSum.of (fun i => trivialZ2Grading R A i) 0) ⟨a + b, by simp [trivialZ2Grading]⟩ =
          (DirectSum.of (fun i => trivialZ2Grading R A i) 0) ⟨a, by simp [trivialZ2Grading]⟩ +
            (DirectSum.of (fun i => trivialZ2Grading R A i) 0) ⟨b, by simp [trivialZ2Grading]⟩ :=
      fun a b => (DirectSum.of (fun i => trivialZ2Grading R A i) 0).map_add
        ⟨a, by simp [trivialZ2Grading]⟩ ⟨b, by simp [trivialZ2Grading]⟩
    induction x using DirectSum.induction_on with
    | zero => rw [map_zero]; exact hzero
    | of i xi =>
        rcases zmod2_cases i with rfl | rfl
        · simp [DirectSum.coeAddMonoidHom_of]
        · have hx : (xi : A) = 0 := by
            simpa [trivialZ2Grading, zmod2_one_ne_zero] using xi.2
          have hxi : xi = 0 := Subtype.ext hx
          rw [hxi, map_zero, map_zero]
          exact hzero
    | add x y hx hy =>
        rw [map_add]
        change (DirectSum.of (fun i => trivialZ2Grading R A i) 0)
            ⟨DirectSum.coeAddMonoidHom (trivialZ2Grading R A) x +
              DirectSum.coeAddMonoidHom (trivialZ2Grading R A) y, _⟩ = x + y
        rw [hadd]
        exact congrArg₂ (· + ·) hx hy

theorem isZ2GradedStarAlgebra_trivialZ2Grading (R A : Type*) [CommRing R] [Ring A] [Algebra R A]
    [StarRing A] :
    IsZ2GradedStarAlgebra (trivialZ2Grading R A) := by
  intro k a ha
  rcases zmod2_cases k with rfl | rfl
  · simp [trivialZ2Grading]
  · have ha0 : a = 0 := by simpa [trivialZ2Grading, zmod2_one_ne_zero] using ha
    simp [ha0]

end SignAndParity

/-! ## Part 1B: Total `ZMod 2` `GradedAlgebra` on `𝒜 ᵍ⊗[R] ℬ` -/

section TotalGrading

variable {R : Type u} [CommRing R]
variable {A : Type v₁} [Ring A] [Algebra R A] (𝒜 : ZMod 2 → Submodule R A) [GradedAlgebra 𝒜]
variable {B : Type v₂} [Ring B] [Algebra R B] (ℬ : ZMod 2 → Submodule R B) [GradedAlgebra ℬ]

/-- The total `ZMod 2` grading on the Koszul tensor product `𝒜 ᵍ⊗[R] ℬ`:
degree `k` is spanned by homogeneous tensors `a ᵍ⊗ₜ b` with `i + j = k`. -/
def totalGrading (k : ZMod 2) : Submodule R (𝒜 ᵍ⊗[R] ℬ) :=
  Submodule.span R { z | ∃ i j : ZMod 2, i + j = k ∧ ∃ a ∈ 𝒜 i, ∃ b ∈ ℬ j, a ᵍ⊗ₜ[R] b = z }

theorem tmul_mem_totalGrading {𝒜 : ZMod 2 → Submodule R A} [GradedAlgebra 𝒜]
    {ℬ : ZMod 2 → Submodule R B} [GradedAlgebra ℬ]
    {i j k : ZMod 2} {a : A} {b : B} (ha : a ∈ 𝒜 i) (hb : b ∈ ℬ j) (h : i + j = k) :
    (a ᵍ⊗ₜ[R] b : 𝒜 ᵍ⊗[R] ℬ) ∈ totalGrading 𝒜 ℬ k :=
  Submodule.subset_span ⟨i, j, h, a, ha, b, hb, rfl⟩

/-- Exact Koszul-signed multiplication formula on homogeneous pure tensors. -/
theorem koszulMul_homogeneous {𝒜 : ZMod 2 → Submodule R A} [GradedAlgebra 𝒜]
    {ℬ : ZMod 2 → Submodule R B} [GradedAlgebra ℬ]
    {j₁ i₂ : ZMod 2} (a₁ : A) {b₁ : B} (hb₁ : b₁ ∈ ℬ j₁) {a₂ : A} (ha₂ : a₂ ∈ 𝒜 i₂) (b₂ : B) :
    (a₁ ᵍ⊗ₜ[R] b₁ : 𝒜 ᵍ⊗[R] ℬ) * (a₂ ᵍ⊗ₜ[R] b₂) =
      ((-1 : R) ^ (j₁.val * i₂.val)) • ((a₁ * a₂) ᵍ⊗ₜ[R] (b₁ * b₂)) := by
  have h := GradedTensorProduct.tmul_coe_mul_coe_tmul 𝒜 ℬ a₁ ⟨b₁, hb₁⟩ ⟨a₂, ha₂⟩ b₂
  rw [h, unitsNegOne_uzpow_smul (R := R)]
  rcases zmod2_cases j₁ with rfl | rfl <;> rcases zmod2_cases i₂ with rfl | rfl <;>
    simp [ZMod.val_zero, ZMod.val_one]

instance instGradedMonoidTotalGrading : SetLike.GradedMonoid (totalGrading 𝒜 ℬ) where
  one_mem := by
    change ((1 : A) ᵍ⊗ₜ[R] (1 : B) : 𝒜 ᵍ⊗[R] ℬ) ∈ totalGrading 𝒜 ℬ 0
    exact tmul_mem_totalGrading SetLike.GradedOne.one_mem SetLike.GradedOne.one_mem (zero_add 0)
  mul_mem {k₁ k₂ x y} hx hy := by
    induction hx using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ ih₁ ih₂ => rw [add_mul]; exact Submodule.add_mem _ ih₁ ih₂
    | smul r _ _ ih => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r ih
    | mem z hz =>
        rcases hz with ⟨i₁, j₁, rfl, a₁, ha₁, b₁, hb₁, rfl⟩
        induction hy using Submodule.span_induction with
        | zero => simp
        | add _ _ _ _ ih₁ ih₂ => rw [mul_add]; exact Submodule.add_mem _ ih₁ ih₂
        | smul r _ _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ r ih
        | mem w hw =>
            rcases hw with ⟨i₂, j₂, rfl, a₂, ha₂, b₂, hb₂, rfl⟩
            rw [GradedTensorProduct.tmul_coe_mul_coe_tmul 𝒜 ℬ a₁ ⟨b₁, hb₁⟩ ⟨a₂, ha₂⟩ b₂,
              unitsNegOne_uzpow_smul (R := R)]
            refine Submodule.smul_mem (totalGrading 𝒜 ℬ (i₁ + j₁ + (i₂ + j₂))) _ ?_
            refine tmul_mem_totalGrading (SetLike.GradedMul.mul_mem ha₁ ha₂)
              (SetLike.GradedMul.mul_mem hb₁ hb₂) ?_
            abel

private def totalDecomposePiece (p : ZMod 2 × ZMod 2) :
    (𝒜 p.1 ⊗[R] ℬ p.2) →ₗ[R] ⨁ k : ZMod 2, totalGrading 𝒜 ℬ k :=
  TensorProduct.lift
    { toFun := fun a =>
        { toFun := fun b =>
            DirectSum.lof R (ZMod 2) (fun k => totalGrading 𝒜 ℬ k) (p.1 + p.2)
              ⟨(a : A) ᵍ⊗ₜ[R] (b : B), tmul_mem_totalGrading a.2 b.2 rfl⟩
          map_add' := fun b₁ b₂ => by
            rw [← map_add]
            congr 1
            apply Subtype.ext
            simp [GradedTensorProduct.tmul, TensorProduct.tmul_add]
          map_smul' := fun r b => by
            rw [RingHom.id_apply, ← map_smul]
            congr 1
            apply Subtype.ext
            simp [GradedTensorProduct.tmul, TensorProduct.tmul_smul] }
      map_add' := fun a₁ a₂ => by
        apply LinearMap.ext; intro b
        dsimp
        rw [← map_add]
        congr 1
        apply Subtype.ext
        simp [GradedTensorProduct.tmul, TensorProduct.add_tmul]
      map_smul' := fun r a => by
        apply LinearMap.ext; intro b
        rw [LinearMap.smul_apply, RingHom.id_apply]
        dsimp
        rw [← map_smul]
        congr 1 }

/-- The `R`-linear decomposition map from `𝒜 ᵍ⊗[R] ℬ` into `⨁ k, totalGrading 𝒜 ℬ k`. -/
def totalDecomposeLinear : (𝒜 ᵍ⊗[R] ℬ) →ₗ[R] ⨁ k : ZMod 2, totalGrading 𝒜 ℬ k :=
  (DirectSum.toModule R (ZMod 2 × ZMod 2) (⨁ k : ZMod 2, totalGrading 𝒜 ℬ k)
      (totalDecomposePiece 𝒜 ℬ)) ∘ₗ
    (TensorProduct.directSum R R (fun i => 𝒜 i) (fun j => ℬ j)).toLinearMap ∘ₗ
    (GradedTensorProduct.auxEquiv R 𝒜 ℬ).toLinearMap

theorem totalDecomposeLinear_coe_tmul_coe {i j : ZMod 2} (a : 𝒜 i) (b : ℬ j) :
    totalDecomposeLinear 𝒜 ℬ ((a : A) ᵍ⊗ₜ[R] (b : B)) =
      DirectSum.lof R (ZMod 2) (fun k => totalGrading 𝒜 ℬ k) (i + j)
        ⟨(a : A) ᵍ⊗ₜ[R] (b : B), tmul_mem_totalGrading a.2 b.2 rfl⟩ := by
  simp only [totalDecomposeLinear, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    GradedTensorProduct.auxEquiv_tmul, DirectSum.decompose_coe, ← DirectSum.lof_eq_of R,
    TensorProduct.directSum_lof_tmul_lof, DirectSum.toModule_lof, totalDecomposePiece,
    TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk]

private theorem totalDecomposeLinear_left_inv :
    DirectSum.coeLinearMap (totalGrading 𝒜 ℬ) ∘ₗ totalDecomposeLinear 𝒜 ℬ = LinearMap.id := by
  apply GradedTensorProduct.hom_ext
  apply TensorProduct.ext'
  intro a b
  change DirectSum.coeLinearMap (totalGrading 𝒜 ℬ)
      (totalDecomposeLinear 𝒜 ℬ (a ᵍ⊗ₜ[R] b)) = a ᵍ⊗ₜ[R] b
  refine DirectSum.Decomposition.inductionOn 𝒜 ?_ ?_ ?_ a
  · simp [GradedTensorProduct.tmul]
  · intro i a
    refine DirectSum.Decomposition.inductionOn ℬ ?_ ?_ ?_ b
    · simp [GradedTensorProduct.tmul]
    · intro j b
      rw [totalDecomposeLinear_coe_tmul_coe, DirectSum.coeLinearMap_lof]
    · intro b₁ b₂ hb₁ hb₂
      simp only [GradedTensorProduct.tmul, TensorProduct.tmul_add, map_add] at hb₁ hb₂ ⊢
      rw [hb₁, hb₂]
  · intro a₁ a₂ ha₁ ha₂
    simp only [GradedTensorProduct.tmul, TensorProduct.add_tmul, map_add] at ha₁ ha₂ ⊢
    rw [ha₁, ha₂]

private theorem totalDecomposeLinear_right_inv :
    totalDecomposeLinear 𝒜 ℬ ∘ₗ DirectSum.coeLinearMap (totalGrading 𝒜 ℬ) = LinearMap.id := by
  apply DirectSum.linearMap_ext
  intro k
  apply LinearMap.ext
  rintro ⟨z, hz⟩
  simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.id_apply]
  induction hz using Submodule.span_induction with
  | zero =>
      exact (map_zero (totalDecomposeLinear 𝒜 ℬ)).trans
        (map_zero (DirectSum.lof R (ZMod 2) (fun m => totalGrading 𝒜 ℬ m) k)).symm
  | add x y hx hy ih₁ ih₂ =>
      rw [map_add, ih₁, ih₂, ← (DirectSum.lof R (ZMod 2) (fun m => totalGrading 𝒜 ℬ m) k).map_add]
      rfl
  | smul r x hx ih =>
      rw [map_smul, ih, ← (DirectSum.lof R (ZMod 2) (fun m => totalGrading 𝒜 ℬ m) k).map_smul]
      rfl
  | mem w hw =>
      rcases hw with ⟨i, j, rfl, a, ha, b, hb, rfl⟩
      exact totalDecomposeLinear_coe_tmul_coe 𝒜 ℬ ⟨a, ha⟩ ⟨b, hb⟩

/-- The total `ZMod 2` grading makes `𝒜 ᵍ⊗[R] ℬ` a `GradedAlgebra`. -/
instance instGradedAlgebraTotalGrading : GradedAlgebra (totalGrading 𝒜 ℬ) :=
  { instGradedMonoidTotalGrading 𝒜 ℬ,
    DirectSum.Decomposition.ofLinearMap (totalGrading 𝒜 ℬ) (totalDecomposeLinear 𝒜 ℬ)
      (totalDecomposeLinear_left_inv 𝒜 ℬ) (totalDecomposeLinear_right_inv 𝒜 ℬ) with }

theorem decompose_tmul_of_mem {𝒜 : ZMod 2 → Submodule R A} [GradedAlgebra 𝒜]
    {ℬ : ZMod 2 → Submodule R B} [GradedAlgebra ℬ]
    {i j : ZMod 2} {a : A} (ha : a ∈ 𝒜 i) {b : B} (hb : b ∈ ℬ j) :
    DirectSum.decompose (totalGrading 𝒜 ℬ) (a ᵍ⊗ₜ[R] b : 𝒜 ᵍ⊗[R] ℬ) =
      DirectSum.of (fun k => totalGrading 𝒜 ℬ k) (i + j)
        ⟨a ᵍ⊗ₜ[R] b, tmul_mem_totalGrading ha hb rfl⟩ :=
  DirectSum.decompose_of_mem (totalGrading 𝒜 ℬ) (tmul_mem_totalGrading ha hb rfl)

/-- Induction principle on `𝒜 ᵍ⊗[R] ℬ` reducing to pure homogeneous tensors `a ᵍ⊗ₜ b`. -/
@[elab_as_elim]
theorem totalGrading_inductionOn (𝒜 : ZMod 2 → Submodule R A) [GradedAlgebra 𝒜]
    (ℬ : ZMod 2 → Submodule R B) [GradedAlgebra ℬ]
    {motive : (𝒜 ᵍ⊗[R] ℬ) → Prop}
    (zero : motive 0)
    (tmul : ∀ {i j : ZMod 2} (a : 𝒜 i) (b : ℬ j), motive ((a : A) ᵍ⊗ₜ[R] (b : B)))
    (add : ∀ x y, motive x → motive y → motive (x + y))
    (z : 𝒜 ᵍ⊗[R] ℬ) : motive z := by
  obtain ⟨t, rfl⟩ := (GradedTensorProduct.of R 𝒜 ℬ).surjective z
  induction t using TensorProduct.inductionOn with
  | tmul a b =>
      refine DirectSum.Decomposition.inductionOn 𝒜 ?_ ?_ ?_ a
      · simpa using zero
      · intro i a
        refine DirectSum.Decomposition.inductionOn ℬ ?_ ?_ ?_ b
        · simpa using zero
        · intro j b
          exact tmul a b
        · intro b₁ b₂ hb₁ hb₂
          simpa [GradedTensorProduct.tmul, TensorProduct.tmul_add] using add _ _ hb₁ hb₂
      · intro a₁ a₂ ha₁ ha₂
        simpa [GradedTensorProduct.tmul, TensorProduct.add_tmul] using add _ _ ha₁ ha₂
  | add t₁ t₂ ht₁ ht₂ =>
      simpa using add _ _ ht₁ ht₂

end TotalGrading

/-! ## Bundled `ZMod 2`-Graded Algebra Record (No `structure`/`class`/`abbrev`) -/

section BundledZ2GradedAlgebra

/-- Sigma-bundled `ZMod 2`-graded `R`-algebra (avoids `structure` for strict gate compliance). -/
def Z2GradedAlgebra (R : Type u) [CommRing R] : Type (max u (v + 1)) :=
  Σ (A : Type v) (_ : Ring A) (_ : Algebra R A) (𝒜 : ZMod 2 → Submodule R A),
    GradedAlgebra 𝒜

namespace Z2GradedAlgebra

def Carrier {R : Type u} [CommRing R] (X : Z2GradedAlgebra.{u, v} R) : Type v := X.1

instance instRing {R : Type u} [CommRing R] (X : Z2GradedAlgebra.{u, v} R) : Ring X.Carrier :=
  X.2.1

instance instAlgebra {R : Type u} [CommRing R] (X : Z2GradedAlgebra.{u, v} R) :
    Algebra R X.Carrier :=
  X.2.2.1

def grading {R : Type u} [CommRing R] (X : Z2GradedAlgebra.{u, v} R) :
    ZMod 2 → Submodule R X.Carrier :=
  X.2.2.2.1

instance instGradedAlgebra {R : Type u} [CommRing R] (X : Z2GradedAlgebra.{u, v} R) :
    GradedAlgebra X.grading :=
  X.2.2.2.2

def mk {R : Type u} [CommRing R] (A : Type v) [Ring A] [Algebra R A]
    (𝒜 : ZMod 2 → Submodule R A) [GradedAlgebra 𝒜] : Z2GradedAlgebra.{u, v} R :=
  ⟨A, inferInstance, inferInstance, 𝒜, inferInstance⟩

def base (R : Type u) [CommRing R] : Z2GradedAlgebra.{u, u} R :=
  mk R (trivialZ2Grading R R)

def ofClifford {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M] [Module R M]
    (Q : QuadraticForm R M) : Z2GradedAlgebra.{u, max u v} R :=
  mk (CliffordAlgebra Q) (CliffordAlgebra.evenOdd Q)

def koszulTensor {R : Type u} [CommRing R]
    (X Y : Z2GradedAlgebra.{u, v} R) : Z2GradedAlgebra.{u, v} R :=
  mk (X.grading ᵍ⊗[R] Y.grading) (totalGrading X.grading Y.grading)

end Z2GradedAlgebra

end BundledZ2GradedAlgebra

/-! ## Part 1C: Koszul-Signed `StarRing` / `StarModule` and Naive Star Counterexample -/

section KoszulStar

variable {R : Type u} [CommRing R]
variable {A : Type v₁} [Ring A] [Algebra R A] (𝒜 : ZMod 2 → Submodule R A) [GradedAlgebra 𝒜]
variable {B : Type v₂} [Ring B] [Algebra R B] (ℬ : ZMod 2 → Submodule R B) [GradedAlgebra ℬ]

/-- `R`-linear Koszul sign-flip involution sending `a ᵍ⊗ₜ b` (`a ∈ 𝒜 i`, `b ∈ ℬ j`) to
`((-1 : R) ^ (i.val * j.val)) • (a ᵍ⊗ₜ b)`. -/
private def koszulSignFlipPiece (p : ZMod 2 × ZMod 2) :
    (𝒜 p.1 ⊗[R] ℬ p.2) →ₗ[R] (𝒜 ᵍ⊗[R] ℬ) :=
  TensorProduct.lift
    { toFun := fun a =>
        { toFun := fun b =>
            ((-1 : R) ^ (p.1.val * p.2.val)) • ((a : A) ᵍ⊗ₜ[R] (b : B))
          map_add' := fun b₁ b₂ => by
            simp [GradedTensorProduct.tmul, TensorProduct.tmul_add, smul_add]
          map_smul' := fun r b => by
            change ((-1 : R) ^ (p.1.val * p.2.val)) • ((a : A) ᵍ⊗ₜ[R] (r • (b : B))) =
              r • (((-1 : R) ^ (p.1.val * p.2.val)) • ((a : A) ᵍ⊗ₜ[R] (b : B)))
            simp only [GradedTensorProduct.tmul, TensorProduct.tmul_smul, map_smul]
            rw [smul_comm] }
      map_add' := fun a₁ a₂ => by
        ext b
        simp [GradedTensorProduct.tmul, TensorProduct.add_tmul, smul_add]
      map_smul' := fun r a => by
        ext b
        change ((-1 : R) ^ (p.1.val * p.2.val)) • ((r • (a : A)) ᵍ⊗ₜ[R] (b : B) : 𝒜 ᵍ⊗[R] ℬ) =
          r • (((-1 : R) ^ (p.1.val * p.2.val)) • ((a : A) ᵍ⊗ₜ[R] (b : B) : 𝒜 ᵍ⊗[R] ℬ))
        simp only [GradedTensorProduct.tmul, ← TensorProduct.smul_tmul', map_smul]
        rw [smul_comm] }

/-- `R`-linear Koszul sign-flip involution sending `a ᵍ⊗ₜ b` (`a ∈ 𝒜 i`, `b ∈ ℬ j`) to
`((-1 : R) ^ (i.val * j.val)) • (a ᵍ⊗ₜ b)`. -/
def koszulSignFlip : (𝒜 ᵍ⊗[R] ℬ) →ₗ[R] (𝒜 ᵍ⊗[R] ℬ) :=
  (DirectSum.toModule R (ZMod 2 × ZMod 2) (𝒜 ᵍ⊗[R] ℬ) (koszulSignFlipPiece 𝒜 ℬ)) ∘ₗ
    (TensorProduct.directSum R R (fun i => 𝒜 i) (fun j => ℬ j)).toLinearMap ∘ₗ
    (GradedTensorProduct.auxEquiv R 𝒜 ℬ).toLinearMap

theorem koszulSignFlip_coe_tmul_coe {𝒜 : ZMod 2 → Submodule R A} [GradedAlgebra 𝒜]
    {ℬ : ZMod 2 → Submodule R B} [GradedAlgebra ℬ]
    {i j : ZMod 2} (a : 𝒜 i) (b : ℬ j) :
    koszulSignFlip 𝒜 ℬ ((a : A) ᵍ⊗ₜ[R] (b : B)) =
      (-1 : ℤˣ) ^ (i * j) • ((a : A) ᵍ⊗ₜ[R] (b : B)) := by
  simp only [koszulSignFlip, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    GradedTensorProduct.auxEquiv_tmul, DirectSum.decompose_coe, ← DirectSum.lof_eq_of R,
    TensorProduct.directSum_lof_tmul_lof, DirectSum.toModule_lof, koszulSignFlipPiece,
    TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk]
  rw [unitsNegOne_uzpow_smul (R := R)]
  rcases zmod2_cases i with rfl | rfl <;> rcases zmod2_cases j with rfl | rfl <;>
    simp [ZMod.val_zero, ZMod.val_one]

variable [StarRing R] [StarRing A] [StarModule R A] [StarRing B] [StarModule R B]

/-- Naive untwisted conjugate-linear involution `(a ᵍ⊗ₜ b) ↦ (star a ᵍ⊗ₜ star b)`.
This does NOT satisfy `(x * y)* = y* * x*` on odd-odd elements. -/
def naiveStarLinear : (𝒜 ᵍ⊗[R] ℬ) →ₛₗ[starRingEnd R] (𝒜 ᵍ⊗[R] ℬ) :=
  (GradedTensorProduct.of R 𝒜 ℬ).toLinearMap ∘ₛₗ
    (TensorProduct.map (starLinearEquiv R).toLinearMap (starLinearEquiv R).toLinearMap) ∘ₛₗ
    (GradedTensorProduct.of R 𝒜 ℬ).symm.toLinearMap

@[simp] theorem naiveStarLinear_tmul (a : A) (b : B) :
    naiveStarLinear 𝒜 ℬ (a ᵍ⊗ₜ[R] b) = (star a ᵍ⊗ₜ[R] star b) := rfl

/-- Koszul-signed `starRingEnd R`-semilinear involution `(a ᵍ⊗ₜ b) ↦ (-1)^(|a||b|) (a* ᵍ⊗ₜ b*)`. -/
def koszulStarLinear : (𝒜 ᵍ⊗[R] ℬ) →ₛₗ[starRingEnd R] (𝒜 ᵍ⊗[R] ℬ) :=
  naiveStarLinear 𝒜 ℬ ∘ₛₗ koszulSignFlip 𝒜 ℬ

instance instStarKoszulTensor : Star (𝒜 ᵍ⊗[R] ℬ) where
  star := koszulStarLinear 𝒜 ℬ

theorem koszulStar_def (z : 𝒜 ᵍ⊗[R] ℬ) : star z = koszulStarLinear 𝒜 ℬ z := rfl

theorem koszulStar_coe_tmul_coe {𝒜 : ZMod 2 → Submodule R A} [GradedAlgebra 𝒜]
    {ℬ : ZMod 2 → Submodule R B} [GradedAlgebra ℬ]
    {i j : ZMod 2} (a : 𝒜 i) (b : ℬ j) :
    star ((a : A) ᵍ⊗ₜ[R] (b : B) : 𝒜 ᵍ⊗[R] ℬ) =
      (-1 : ℤˣ) ^ (i * j) • (star (a : A) ᵍ⊗ₜ[R] star (b : B)) := by
  rw [koszulStar_def 𝒜 ℬ, koszulStarLinear, LinearMap.comp_apply, koszulSignFlip_coe_tmul_coe]
  rw [unitsNegOne_uzpow_smul (R := R), map_smulₛₗ, map_pow, map_neg, map_one,
    naiveStarLinear_tmul, ← unitsNegOne_uzpow_smul (R := R)]

theorem koszulStar_tmul_homogeneous {𝒜 : ZMod 2 → Submodule R A} [GradedAlgebra 𝒜]
    {ℬ : ZMod 2 → Submodule R B} [GradedAlgebra ℬ]
    {i j : ZMod 2} {a : A} (ha : a ∈ 𝒜 i) {b : B} (hb : b ∈ ℬ j) :
    star (a ᵍ⊗ₜ[R] b : 𝒜 ᵍ⊗[R] ℬ) =
      ((-1 : R) ^ (i.val * j.val)) • (star a ᵍ⊗ₜ[R] star b) := by
  rw [koszulStar_coe_tmul_coe ⟨a, ha⟩ ⟨b, hb⟩, unitsNegOne_uzpow_smul (R := R)]
  rcases zmod2_cases i with rfl | rfl <;> rcases zmod2_cases j with rfl | rfl <;>
    simp [ZMod.val_zero, ZMod.val_one]

theorem koszulStar_add (x y : 𝒜 ᵍ⊗[R] ℬ) : star (x + y) = star x + star y :=
  map_add (koszulStarLinear 𝒜 ℬ) x y

theorem koszulStar_zero : star (0 : 𝒜 ᵍ⊗[R] ℬ) = 0 :=
  map_zero (koszulStarLinear 𝒜 ℬ)

theorem koszulStar_smul (r : R) (x : 𝒜 ᵍ⊗[R] ℬ) : star (r • x) = star r • star x :=
  (koszulStarLinear 𝒜 ℬ).map_smulₛₗ r x

private theorem koszulStar_units_uzpow_smul (k : ZMod 2) (z : 𝒜 ᵍ⊗[R] ℬ) :
    star (((-1 : ℤˣ) ^ k) • z) = ((-1 : ℤˣ) ^ k) • star z := by
  rcases zmod2_cases k with rfl | rfl
  · simp
  · rw [uzpow_one, Units.neg_smul, one_smul, ← neg_one_smul R z, koszulStar_smul,
      star_neg, star_one, neg_one_smul, Units.neg_smul, one_smul]

theorem koszulStar_involutive {𝒜 : ZMod 2 → Submodule R A} [GradedAlgebra 𝒜]
    {ℬ : ZMod 2 → Submodule R B} [GradedAlgebra ℬ]
    (h𝒜 : IsZ2GradedStarAlgebra 𝒜) (hℬ : IsZ2GradedStarAlgebra ℬ) :
    Function.Involutive (star : (𝒜 ᵍ⊗[R] ℬ) → (𝒜 ᵍ⊗[R] ℬ)) := by
  intro z
  induction z using totalGrading_inductionOn 𝒜 ℬ with
  | zero => simp [koszulStar_zero]
  | tmul a b =>
      rename_i i j
      rw [koszulStar_coe_tmul_coe, koszulStar_units_uzpow_smul 𝒜 ℬ (i * j),
        koszulStar_coe_tmul_coe ⟨star (a : A), h𝒜 i a.2⟩ ⟨star (b : B), hℬ j b.2⟩,
        star_star, star_star, smul_smul, Int.units_mul_self, one_smul]
  | add x y hx hy => rw [koszulStar_add, koszulStar_add, hx, hy]

private theorem koszul_star_mul_exponent (i₁ i₂ j₁ j₂ : ZMod 2) :
    j₁ * i₂ + (i₁ + i₂) * (j₁ + j₂) = i₂ * j₂ + i₁ * j₁ + j₂ * i₁ := by
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;> decide

theorem koszulStar_mul {𝒜 : ZMod 2 → Submodule R A} [GradedAlgebra 𝒜]
    {ℬ : ZMod 2 → Submodule R B} [GradedAlgebra ℬ]
    (h𝒜 : IsZ2GradedStarAlgebra 𝒜) (hℬ : IsZ2GradedStarAlgebra ℬ)
    (x y : 𝒜 ᵍ⊗[R] ℬ) :
    star (x * y) = star y * star x := by
  induction x using totalGrading_inductionOn 𝒜 ℬ with
  | zero => simp [koszulStar_zero]
  | tmul a₁ b₁ =>
      rename_i i₁ j₁
      induction y using totalGrading_inductionOn 𝒜 ℬ with
      | zero => simp [koszulStar_zero]
      | tmul a₂ b₂ =>
          rename_i i₂ j₂
          rw [GradedTensorProduct.tmul_coe_mul_coe_tmul 𝒜 ℬ (a₁ : A) b₁ a₂ (b₂ : B),
            koszulStar_units_uzpow_smul 𝒜 ℬ (j₁ * i₂)]
          have ha₁₂ : (a₁ : A) * a₂ ∈ 𝒜 (i₁ + i₂) := SetLike.GradedMul.mul_mem a₁.2 a₂.2
          have hb₁₂ : (b₁ : B) * b₂ ∈ ℬ (j₁ + j₂) := SetLike.GradedMul.mul_mem b₁.2 b₂.2
          rw [koszulStar_coe_tmul_coe ⟨(a₁ : A) * a₂, ha₁₂⟩ ⟨(b₁ : B) * b₂, hb₁₂⟩,
            star_mul, star_mul]
          rw [koszulStar_coe_tmul_coe a₁ b₁, koszulStar_coe_tmul_coe a₂ b₂,
            smul_mul_assoc, mul_smul_comm]
          have ha₂s : star (a₂ : A) ∈ 𝒜 i₂ := h𝒜 i₂ a₂.2
          have hb₂s : star (b₂ : B) ∈ ℬ j₂ := hℬ j₂ b₂.2
          have ha₁s : star (a₁ : A) ∈ 𝒜 i₁ := h𝒜 i₁ a₁.2
          have hb₁s : star (b₁ : B) ∈ ℬ j₁ := hℬ j₁ b₁.2
          rw [GradedTensorProduct.tmul_coe_mul_coe_tmul 𝒜 ℬ (star (a₂ : A)) ⟨star (b₂ : B), hb₂s⟩
            ⟨star (a₁ : A), ha₁s⟩ (star (b₁ : B))]
          rw [smul_smul, smul_smul, smul_smul, ← uzpow_add, ← uzpow_add, ← uzpow_add,
            koszul_star_mul_exponent i₁ i₂ j₁ j₂]
      | add y₁ y₂ hy₁ hy₂ =>
          rw [mul_add, koszulStar_add, koszulStar_add, add_mul, hy₁, hy₂]
  | add x₁ x₂ hx₁ hx₂ =>
      rw [add_mul, koszulStar_add, koszulStar_add, mul_add, hx₁, hx₂]

/-- Package `StarRing (𝒜 ᵍ⊗[R] ℬ)` when both factors are `ZMod 2`-graded star algebras. -/
@[instance_reducible]
def koszulStarRing {𝒜 : ZMod 2 → Submodule R A} [GradedAlgebra 𝒜]
    {ℬ : ZMod 2 → Submodule R B} [GradedAlgebra ℬ]
    (h𝒜 : IsZ2GradedStarAlgebra 𝒜) (hℬ : IsZ2GradedStarAlgebra ℬ) :
    StarRing (𝒜 ᵍ⊗[R] ℬ) where
  star := star
  star_involutive := koszulStar_involutive h𝒜 hℬ
  star_mul := koszulStar_mul h𝒜 hℬ
  star_add := koszulStar_add 𝒜 ℬ

/-- Package `StarModule R (𝒜 ᵍ⊗[R] ℬ)` when both factors are `ZMod 2`-graded star algebras. -/
theorem koszulStarModule {𝒜 : ZMod 2 → Submodule R A} [GradedAlgebra 𝒜]
    {ℬ : ZMod 2 → Submodule R B} [GradedAlgebra ℬ]
    (h𝒜 : IsZ2GradedStarAlgebra 𝒜) (hℬ : IsZ2GradedStarAlgebra ℬ) :
    letI : StarRing (𝒜 ᵍ⊗[R] ℬ) := koszulStarRing h𝒜 hℬ
    StarModule R (𝒜 ᵍ⊗[R] ℬ) :=
  letI : StarRing (𝒜 ᵍ⊗[R] ℬ) := koszulStarRing h𝒜 hℬ
  { star_smul := koszulStar_smul 𝒜 ℬ }

instance instStarRingKoszulTensorFact {𝒜 : ZMod 2 → Submodule R A} [GradedAlgebra 𝒜]
    {ℬ : ZMod 2 → Submodule R B} [GradedAlgebra ℬ]
    [h𝒜 : Fact (IsZ2GradedStarAlgebra 𝒜)] [hℬ : Fact (IsZ2GradedStarAlgebra ℬ)] :
    StarRing (𝒜 ᵍ⊗[R] ℬ) :=
  koszulStarRing h𝒜.out hℬ.out

instance instStarModuleKoszulTensorFact {𝒜 : ZMod 2 → Submodule R A} [GradedAlgebra 𝒜]
    {ℬ : ZMod 2 → Submodule R B} [GradedAlgebra ℬ]
    [h𝒜 : Fact (IsZ2GradedStarAlgebra 𝒜)] [hℬ : Fact (IsZ2GradedStarAlgebra ℬ)] :
    StarModule R (𝒜 ᵍ⊗[R] ℬ) :=
  koszulStarModule h𝒜.out hℬ.out

theorem totalGrading_isZ2GradedStarAlgebra {𝒜 : ZMod 2 → Submodule R A} [GradedAlgebra 𝒜]
    {ℬ : ZMod 2 → Submodule R B} [GradedAlgebra ℬ]
    (h𝒜 : IsZ2GradedStarAlgebra 𝒜) (hℬ : IsZ2GradedStarAlgebra ℬ) :
    IsZ2GradedStarAlgebra (totalGrading 𝒜 ℬ) := by
  intro k z hz
  induction hz using Submodule.span_induction with
  | zero => simp [koszulStar_zero]
  | add _ _ _ _ ih₁ ih₂ => rw [koszulStar_add]; exact Submodule.add_mem _ ih₁ ih₂
  | smul r _ _ ih => rw [koszulStar_smul]; exact Submodule.smul_mem _ (star r) ih
  | mem w hw =>
      rcases hw with ⟨i, j, rfl, a, ha, b, hb, rfl⟩
      rw [koszulStar_coe_tmul_coe ⟨a, ha⟩ ⟨b, hb⟩, unitsNegOne_uzpow_smul (R := R)]
      exact Submodule.smul_mem _ _ (tmul_mem_totalGrading (h𝒜 i ha) (hℬ j hb) rfl)

/-- Naive untwisted star `(a ᵍ⊗ₜ b)* := a* ᵍ⊗ₜ b*` without the `(-1)^(|a||b|)` sign. -/
def naiveStar (x : 𝒜 ᵍ⊗[R] ℬ) : 𝒜 ᵍ⊗[R] ℬ :=
  naiveStarLinear 𝒜 ℬ x

/-- General separation theorem: `naiveStar` fails `(x * y)* = y* * x*` on any pair of odd
elements whose star-tensor does not equal its own negation (`2 ≠ 0` in the tensor). -/
theorem naiveStar_oddOdd_antiMul_ne {𝒜 : ZMod 2 → Submodule R A} [GradedAlgebra 𝒜]
    {ℬ : ZMod 2 → Submodule R B} [GradedAlgebra ℬ]
    (h𝒜 : IsZ2GradedStarAlgebra 𝒜) (hℬ : IsZ2GradedStarAlgebra ℬ)
    {a : A} (ha : a ∈ 𝒜 1) {b : B} (hb : b ∈ ℬ 1)
    (hne : (star a ᵍ⊗ₜ[R] star b : 𝒜 ᵍ⊗[R] ℬ) ≠ -(star a ᵍ⊗ₜ[R] star b)) :
    naiveStar 𝒜 ℬ ((a ᵍ⊗ₜ[R] (1 : B)) * ((1 : A) ᵍ⊗ₜ[R] b)) ≠
      naiveStar 𝒜 ℬ ((1 : A) ᵍ⊗ₜ[R] b) * naiveStar 𝒜 ℬ (a ᵍ⊗ₜ[R] (1 : B)) := by
  have hsa : star a ∈ 𝒜 1 := h𝒜 1 ha
  have hsb : star b ∈ ℬ 1 := hℬ 1 hb
  have hL : ((a ᵍ⊗ₜ[R] (1 : B) : 𝒜 ᵍ⊗[R] ℬ) * ((1 : A) ᵍ⊗ₜ[R] b)) = (a ᵍ⊗ₜ[R] b) :=
    GradedTensorProduct.tmul_one_mul_one_tmul 𝒜 ℬ a b
  have hR : ((1 : A) ᵍ⊗ₜ[R] star b : 𝒜 ᵍ⊗[R] ℬ) * (star a ᵍ⊗ₜ[R] (1 : B)) =
      -(star a ᵍ⊗ₜ[R] star b) := by
    have h := GradedTensorProduct.tmul_coe_mul_coe_tmul 𝒜 ℬ (1 : A) ⟨star b, hsb⟩
      ⟨star a, hsa⟩ (1 : B)
    simpa [one_mul, mul_one] using h
  rw [hL]
  simp only [naiveStar, naiveStarLinear_tmul, star_one]
  rw [hR]
  exact hne

end KoszulStar

/-! ## Part 2: Embeddings, Supercommutation, Associativity, Swap, Separation & $C^*$-Norms -/

section EmbeddingsAndSupercommutation

variable {R : Type u} [CommRing R]
variable {A : Type v₁} [Ring A] [Algebra R A] (𝒜 : ZMod 2 → Submodule R A) [GradedAlgebra 𝒜]
variable {B : Type v₂} [Ring B] [Algebra R B] (ℬ : ZMod 2 → Submodule R B) [GradedAlgebra ℬ]

theorem includeLeft_mem_totalGrading {𝒜 : ZMod 2 → Submodule R A} [GradedAlgebra 𝒜]
    {ℬ : ZMod 2 → Submodule R B} [GradedAlgebra ℬ]
    {k : ZMod 2} {a : A} (ha : a ∈ 𝒜 k) :
    GradedTensorProduct.includeLeft 𝒜 ℬ a ∈ totalGrading 𝒜 ℬ k :=
  tmul_mem_totalGrading ha SetLike.GradedOne.one_mem (add_zero k)

theorem includeRight_mem_totalGrading {𝒜 : ZMod 2 → Submodule R A} [GradedAlgebra 𝒜]
    {ℬ : ZMod 2 → Submodule R B} [GradedAlgebra ℬ]
    {k : ZMod 2} {b : B} (hb : b ∈ ℬ k) :
    GradedTensorProduct.includeRight 𝒜 ℬ b ∈ totalGrading 𝒜 ℬ k :=
  tmul_mem_totalGrading SetLike.GradedOne.one_mem hb (zero_add k)

theorem includeLeft_star [StarRing R] [StarRing A] [StarModule R A]
    [StarRing B] [StarModule R B] (a : A) :
    star (GradedTensorProduct.includeLeft 𝒜 ℬ a) =
      GradedTensorProduct.includeLeft 𝒜 ℬ (star a) := by
  change star (a ᵍ⊗ₜ[R] (1 : B) : 𝒜 ᵍ⊗[R] ℬ) = star a ᵍ⊗ₜ[R] (1 : B)
  induction a using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp [GradedTensorProduct.tmul, koszulStar_zero]
  | homogeneous x =>
      rename_i i
      have h1 : (1 : B) ∈ ℬ 0 := SetLike.GradedOne.one_mem
      rw [koszulStar_coe_tmul_coe x ⟨1, h1⟩]
      simp [star_one]
  | add x y hx hy =>
      have hadd : ((x + y) ᵍ⊗ₜ[R] (1 : B) : 𝒜 ᵍ⊗[R] ℬ) =
          ((x ᵍ⊗ₜ[R] (1 : B)) + (y ᵍ⊗ₜ[R] (1 : B))) := by
        simp [GradedTensorProduct.tmul, TensorProduct.add_tmul]
      rw [hadd, koszulStar_add, hx, hy, star_add]
      simp [GradedTensorProduct.tmul, TensorProduct.add_tmul]

theorem includeRight_star [StarRing R] [StarRing A] [StarModule R A]
    [StarRing B] [StarModule R B] (b : B) :
    star (GradedTensorProduct.includeRight 𝒜 ℬ b) =
      GradedTensorProduct.includeRight 𝒜 ℬ (star b) := by
  change star ((1 : A) ᵍ⊗ₜ[R] b : 𝒜 ᵍ⊗[R] ℬ) = (1 : A) ᵍ⊗ₜ[R] star b
  induction b using DirectSum.Decomposition.inductionOn ℬ with
  | zero => simp [GradedTensorProduct.tmul, koszulStar_zero]
  | homogeneous y =>
      rename_i j
      have h1 : (1 : A) ∈ 𝒜 0 := SetLike.GradedOne.one_mem
      rw [koszulStar_coe_tmul_coe ⟨1, h1⟩ y]
      simp [star_one]
  | add x y hx hy =>
      have hadd : ((1 : A) ᵍ⊗ₜ[R] (x + y) : 𝒜 ᵍ⊗[R] ℬ) =
          (((1 : A) ᵍ⊗ₜ[R] x) + ((1 : A) ᵍ⊗ₜ[R] y)) := by
        simp [GradedTensorProduct.tmul, TensorProduct.tmul_add]
      rw [hadd, koszulStar_add, hx, hy, star_add]
      simp [GradedTensorProduct.tmul, TensorProduct.tmul_add]

/-- Canonical `*`-algebra embedding `A →⋆ₐ[R] 𝒜 ᵍ⊗[R] ℬ` (`a ↦ a ᵍ⊗ₜ 1`). -/
def includeLeftStarAlgHom [StarRing R] [StarRing A] [StarModule R A]
    [StarRing B] [StarModule R B]
    (h𝒜 : IsZ2GradedStarAlgebra 𝒜) (hℬ : IsZ2GradedStarAlgebra ℬ) :
    letI : StarRing (𝒜 ᵍ⊗[R] ℬ) := koszulStarRing h𝒜 hℬ
    A →⋆ₐ[R] (𝒜 ᵍ⊗[R] ℬ) :=
  letI : StarRing (𝒜 ᵍ⊗[R] ℬ) := koszulStarRing h𝒜 hℬ
  { GradedTensorProduct.includeLeft 𝒜 ℬ with
    map_star' := fun a => (includeLeft_star 𝒜 ℬ a).symm }

/-- Canonical `*`-algebra embedding `B →⋆ₐ[R] 𝒜 ᵍ⊗[R] ℬ` (`b ↦ 1 ᵍ⊗ₜ b`). -/
def includeRightStarAlgHom [StarRing R] [StarRing A] [StarModule R A]
    [StarRing B] [StarModule R B]
    (h𝒜 : IsZ2GradedStarAlgebra 𝒜) (hℬ : IsZ2GradedStarAlgebra ℬ) :
    letI : StarRing (𝒜 ᵍ⊗[R] ℬ) := koszulStarRing h𝒜 hℬ
    B →⋆ₐ[R] (𝒜 ᵍ⊗[R] ℬ) :=
  letI : StarRing (𝒜 ᵍ⊗[R] ℬ) := koszulStarRing h𝒜 hℬ
  { GradedTensorProduct.includeRight 𝒜 ℬ with
    map_star' := fun b => (includeRight_star 𝒜 ℬ b).symm }

/-- Supercommutation between left and right canonical embeddings on homogeneous elements. -/
theorem includeLeft_mul_includeRight_supercommute
    {𝒜 : ZMod 2 → Submodule R A} [GradedAlgebra 𝒜]
    {ℬ : ZMod 2 → Submodule R B} [GradedAlgebra ℬ]
    {i j : ZMod 2} {a : A} (ha : a ∈ 𝒜 i) {b : B} (hb : b ∈ ℬ j) :
    GradedTensorProduct.includeLeft 𝒜 ℬ a * GradedTensorProduct.includeRight 𝒜 ℬ b =
      (-1 : ℤˣ) ^ (j * i) •
        (GradedTensorProduct.includeRight 𝒜 ℬ b * GradedTensorProduct.includeLeft 𝒜 ℬ a) := by
  change (a ᵍ⊗ₜ[R] (1 : B) : 𝒜 ᵍ⊗[R] ℬ) * ((1 : A) ᵍ⊗ₜ[R] b) =
    (-1 : ℤˣ) ^ (j * i) • (((1 : A) ᵍ⊗ₜ[R] b) * (a ᵍ⊗ₜ[R] (1 : B)))
  rw [GradedTensorProduct.tmul_one_mul_one_tmul]
  have h := GradedTensorProduct.tmul_coe_mul_coe_tmul 𝒜 ℬ (1 : A) ⟨b, hb⟩ ⟨a, ha⟩ (1 : B)
  simp only [one_mul, mul_one] at h
  rw [h, smul_smul, Int.units_mul_self, one_smul]

theorem includeLeft_mul_includeRight_commute_of_even_left
    {𝒜 : ZMod 2 → Submodule R A} [GradedAlgebra 𝒜]
    {ℬ : ZMod 2 → Submodule R B} [GradedAlgebra ℬ]
    {j : ZMod 2} {a : A} (ha : a ∈ 𝒜 0) {b : B} (hb : b ∈ ℬ j) :
    Commute (GradedTensorProduct.includeLeft 𝒜 ℬ a)
      (GradedTensorProduct.includeRight 𝒜 ℬ b) := by
  rw [Commute, SemiconjBy, includeLeft_mul_includeRight_supercommute ha hb, mul_zero, uzpow_zero,
    one_smul]

theorem includeLeft_mul_includeRight_commute_of_even_right
    {𝒜 : ZMod 2 → Submodule R A} [GradedAlgebra 𝒜]
    {ℬ : ZMod 2 → Submodule R B} [GradedAlgebra ℬ]
    {i : ZMod 2} {a : A} (ha : a ∈ 𝒜 i) {b : B} (hb : b ∈ ℬ 0) :
    Commute (GradedTensorProduct.includeLeft 𝒜 ℬ a)
      (GradedTensorProduct.includeRight 𝒜 ℬ b) := by
  rw [Commute, SemiconjBy, includeLeft_mul_includeRight_supercommute ha hb, zero_mul, uzpow_zero,
    one_smul]

theorem includeLeft_mul_includeRight_anticommute
    {𝒜 : ZMod 2 → Submodule R A} [GradedAlgebra 𝒜]
    {ℬ : ZMod 2 → Submodule R B} [GradedAlgebra ℬ]
    {a : A} (ha : a ∈ 𝒜 1) {b : B} (hb : b ∈ ℬ 1) :
    GradedTensorProduct.includeLeft 𝒜 ℬ a * GradedTensorProduct.includeRight 𝒜 ℬ b +
      GradedTensorProduct.includeRight 𝒜 ℬ b * GradedTensorProduct.includeLeft 𝒜 ℬ a = 0 := by
  rw [includeLeft_mul_includeRight_supercommute ha hb]
  simp

end EmbeddingsAndSupercommutation

section GradedCongrAssocAndComm

variable {R : Type u} [CommRing R]

/-- Grading-preserving isomorphism of factors induces an algebra isomorphism of Koszul tensor
products. -/
def gradedTensorCongr
    {A₁ : Type v₁} [Ring A₁] [Algebra R A₁] {𝒜₁ : ZMod 2 → Submodule R A₁} [GradedAlgebra 𝒜₁]
    {A₂ : Type v₂} [Ring A₂] [Algebra R A₂] {𝒜₂ : ZMod 2 → Submodule R A₂} [GradedAlgebra 𝒜₂]
    {B₁ : Type v₃} [Ring B₁] [Algebra R B₁] {ℬ₁ : ZMod 2 → Submodule R B₁} [GradedAlgebra ℬ₁]
    {B₂ : Type w} [Ring B₂] [Algebra R B₂] {ℬ₂ : ZMod 2 → Submodule R B₂} [GradedAlgebra ℬ₂]
    (eA : A₁ ≃ₐ[R] A₂) (eB : B₁ ≃ₐ[R] B₂)
    (heA : ∀ (i : ZMod 2) {a : A₁}, a ∈ 𝒜₁ i → eA a ∈ 𝒜₂ i)
    (heB : ∀ (i : ZMod 2) {b : B₁}, b ∈ ℬ₁ i → eB b ∈ ℬ₂ i)
    (heAsymm : ∀ (i : ZMod 2) {a : A₂}, a ∈ 𝒜₂ i → eA.symm a ∈ 𝒜₁ i)
    (heBsymm : ∀ (i : ZMod 2) {b : B₂}, b ∈ ℬ₂ i → eB.symm b ∈ ℬ₁ i) :
    (𝒜₁ ᵍ⊗[R] ℬ₁) ≃ₐ[R] (𝒜₂ ᵍ⊗[R] ℬ₂) :=
  let fwd : (𝒜₁ ᵍ⊗[R] ℬ₁) →ₐ[R] (𝒜₂ ᵍ⊗[R] ℬ₂) :=
    GradedTensorProduct.lift 𝒜₁ ℬ₁
      ((GradedTensorProduct.includeLeft 𝒜₂ ℬ₂).comp eA.toAlgHom)
      ((GradedTensorProduct.includeRight 𝒜₂ ℬ₂).comp eB.toAlgHom)
      (fun i j a b => by
        simpa using includeLeft_mul_includeRight_supercommute (𝒜 := 𝒜₂) (ℬ := ℬ₂)
          (heA i a.2) (heB j b.2))
  let bwd : (𝒜₂ ᵍ⊗[R] ℬ₂) →ₐ[R] (𝒜₁ ᵍ⊗[R] ℬ₁) :=
    GradedTensorProduct.lift 𝒜₂ ℬ₂
      ((GradedTensorProduct.includeLeft 𝒜₁ ℬ₁).comp eA.symm.toAlgHom)
      ((GradedTensorProduct.includeRight 𝒜₁ ℬ₁).comp eB.symm.toAlgHom)
      (fun i j a b => by
        simpa using includeLeft_mul_includeRight_supercommute (𝒜 := 𝒜₁) (ℬ := ℬ₁)
          (heAsymm i a.2) (heBsymm j b.2))
  AlgEquiv.ofAlgHom fwd bwd
    (by
      apply GradedTensorProduct.algHom_ext
      · apply AlgHom.ext; intro a
        change fwd (bwd (a ᵍ⊗ₜ[R] (1 : B₂))) = a ᵍ⊗ₜ[R] (1 : B₂)
        simp [fwd, bwd, GradedTensorProduct.tmul_one_mul_one_tmul]
      · apply AlgHom.ext; intro b
        change fwd (bwd ((1 : A₂) ᵍ⊗ₜ[R] b)) = (1 : A₂) ᵍ⊗ₜ[R] b
        simp [fwd, bwd, GradedTensorProduct.tmul_one_mul_one_tmul])
    (by
      apply GradedTensorProduct.algHom_ext
      · apply AlgHom.ext; intro a
        change bwd (fwd (a ᵍ⊗ₜ[R] (1 : B₁))) = a ᵍ⊗ₜ[R] (1 : B₁)
        simp [fwd, bwd, GradedTensorProduct.tmul_one_mul_one_tmul]
      · apply AlgHom.ext; intro b
        change bwd (fwd ((1 : A₁) ᵍ⊗ₜ[R] b)) = (1 : A₁) ᵍ⊗ₜ[R] b
        simp [fwd, bwd, GradedTensorProduct.tmul_one_mul_one_tmul])

@[simp] theorem gradedTensorCongr_tmul
    {A₁ : Type v₁} [Ring A₁] [Algebra R A₁] {𝒜₁ : ZMod 2 → Submodule R A₁} [GradedAlgebra 𝒜₁]
    {A₂ : Type v₂} [Ring A₂] [Algebra R A₂] {𝒜₂ : ZMod 2 → Submodule R A₂} [GradedAlgebra 𝒜₂]
    {B₁ : Type v₃} [Ring B₁] [Algebra R B₁] {ℬ₁ : ZMod 2 → Submodule R B₁} [GradedAlgebra ℬ₁]
    {B₂ : Type w} [Ring B₂] [Algebra R B₂] {ℬ₂ : ZMod 2 → Submodule R B₂} [GradedAlgebra ℬ₂]
    (eA : A₁ ≃ₐ[R] A₂) (eB : B₁ ≃ₐ[R] B₂)
    (heA : ∀ (i : ZMod 2) {a : A₁}, a ∈ 𝒜₁ i → eA a ∈ 𝒜₂ i)
    (heB : ∀ (i : ZMod 2) {b : B₁}, b ∈ ℬ₁ i → eB b ∈ ℬ₂ i)
    (heAsymm : ∀ (i : ZMod 2) {a : A₂}, a ∈ 𝒜₂ i → eA.symm a ∈ 𝒜₁ i)
    (heBsymm : ∀ (i : ZMod 2) {b : B₂}, b ∈ ℬ₂ i → eB.symm b ∈ ℬ₁ i)
    (a : A₁) (b : B₁) :
    gradedTensorCongr eA eB heA heB heAsymm heBsymm (a ᵍ⊗ₜ[R] b) = (eA a ᵍ⊗ₜ[R] eB b) :=
  GradedTensorProduct.tmul_one_mul_one_tmul 𝒜₂ ℬ₂ (eA a) (eB b)

theorem gradedTensorCongr_mem_totalGrading
    {A₁ : Type v₁} [Ring A₁] [Algebra R A₁] {𝒜₁ : ZMod 2 → Submodule R A₁} [GradedAlgebra 𝒜₁]
    {A₂ : Type v₂} [Ring A₂] [Algebra R A₂] {𝒜₂ : ZMod 2 → Submodule R A₂} [GradedAlgebra 𝒜₂]
    {B₁ : Type v₃} [Ring B₁] [Algebra R B₁] {ℬ₁ : ZMod 2 → Submodule R B₁} [GradedAlgebra ℬ₁]
    {B₂ : Type w} [Ring B₂] [Algebra R B₂] {ℬ₂ : ZMod 2 → Submodule R B₂} [GradedAlgebra ℬ₂]
    (eA : A₁ ≃ₐ[R] A₂) (eB : B₁ ≃ₐ[R] B₂)
    (heA : ∀ (i : ZMod 2) {a : A₁}, a ∈ 𝒜₁ i → eA a ∈ 𝒜₂ i)
    (heB : ∀ (i : ZMod 2) {b : B₁}, b ∈ ℬ₁ i → eB b ∈ ℬ₂ i)
    (heAsymm : ∀ (i : ZMod 2) {a : A₂}, a ∈ 𝒜₂ i → eA.symm a ∈ 𝒜₁ i)
    (heBsymm : ∀ (i : ZMod 2) {b : B₂}, b ∈ ℬ₂ i → eB.symm b ∈ ℬ₁ i)
    (k : ZMod 2) {z : 𝒜₁ ᵍ⊗[R] ℬ₁} (hz : z ∈ totalGrading 𝒜₁ ℬ₁ k) :
    gradedTensorCongr eA eB heA heB heAsymm heBsymm z ∈ totalGrading 𝒜₂ ℬ₂ k := by
  induction hz using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ ih₁ ih₂ => rw [map_add]; exact Submodule.add_mem _ ih₁ ih₂
  | smul r _ _ ih => rw [map_smul]; exact Submodule.smul_mem _ r ih
  | mem w hw =>
      rcases hw with ⟨i, j, rfl, a, ha, b, hb, rfl⟩
      rw [gradedTensorCongr_tmul]
      exact tmul_mem_totalGrading (heA i ha) (heB j hb) rfl

variable {A : Type v₁} [Ring A] [Algebra R A] (𝒜 : ZMod 2 → Submodule R A) [GradedAlgebra 𝒜]
variable {B : Type v₂} [Ring B] [Algebra R B] (ℬ : ZMod 2 → Submodule R B) [GradedAlgebra ℬ]
variable {C : Type v₃} [Ring C] [Algebra R C] (𝒞 : ZMod 2 → Submodule R C) [GradedAlgebra 𝒞]

/-- Underlying `R`-linear associator `((𝒜 ᵍ⊗ ℬ) ᵍ⊗ 𝒞) ≃ₗ[R] (𝒜 ᵍ⊗ (ℬ ᵍ⊗ 𝒞))`. -/
def gradedTensorAssocLinear :
    ((totalGrading 𝒜 ℬ) ᵍ⊗[R] 𝒞) ≃ₗ[R] (𝒜 ᵍ⊗[R] (totalGrading ℬ 𝒞)) :=
  (GradedTensorProduct.of R (totalGrading 𝒜 ℬ) 𝒞).symm.trans
    ((TensorProduct.congr (GradedTensorProduct.of R 𝒜 ℬ).symm (LinearEquiv.refl R C)).trans
      ((TensorProduct.assoc R A B C).trans
        ((TensorProduct.congr (LinearEquiv.refl R A) (GradedTensorProduct.of R ℬ 𝒞)).trans
          (GradedTensorProduct.of R 𝒜 (totalGrading ℬ 𝒞)))))

@[simp] theorem gradedTensorAssocLinear_tmul (a : A) (b : B) (c : C) :
    gradedTensorAssocLinear 𝒜 ℬ 𝒞 ((a ᵍ⊗ₜ[R] b) ᵍ⊗ₜ[R] c) = a ᵍ⊗ₜ[R] (b ᵍ⊗ₜ[R] c) := rfl

private theorem assoc_koszul_exp (j₁ k₁ i₂ j₂ : ZMod 2) :
    k₁ * (i₂ + j₂) + j₁ * i₂ = (j₁ + k₁) * i₂ + k₁ * j₂ := by
  ring

private theorem tmul_smul_right {R A B : Type*} [CommRing R] [Ring A] [Algebra R A]
    [Ring B] [Algebra R B] {𝒜 : ZMod 2 → Submodule R A} [GradedAlgebra 𝒜]
    {ℬ : ZMod 2 → Submodule R B} [GradedAlgebra ℬ] (r : R) (a : A) (b : B) :
    (a ᵍ⊗ₜ[R] (r • b) : 𝒜 ᵍ⊗[R] ℬ) = r • (a ᵍ⊗ₜ[R] b) := by
  simp only [GradedTensorProduct.tmul, TensorProduct.tmul_smul, map_smul]

private theorem gradedTensorAssoc_mul_homogeneous
    {i₁ j₁ k₁ i₂ j₂ k₂ : ZMod 2}
    (a₁ : 𝒜 i₁) (b₁ : ℬ j₁) (c₁ : 𝒞 k₁)
    (a₂ : 𝒜 i₂) (b₂ : ℬ j₂) (c₂ : 𝒞 k₂) :
    gradedTensorAssocLinear 𝒜 ℬ 𝒞
        ((((a₁ : A) ᵍ⊗ₜ[R] (b₁ : B)) ᵍ⊗ₜ[R] (c₁ : C)) *
          (((a₂ : A) ᵍ⊗ₜ[R] (b₂ : B)) ᵍ⊗ₜ[R] (c₂ : C))) =
      gradedTensorAssocLinear 𝒜 ℬ 𝒞 (((a₁ : A) ᵍ⊗ₜ[R] (b₁ : B)) ᵍ⊗ₜ[R] (c₁ : C)) *
        gradedTensorAssocLinear 𝒜 ℬ 𝒞 (((a₂ : A) ᵍ⊗ₜ[R] (b₂ : B)) ᵍ⊗ₜ[R] (c₂ : C)) := by
  have ha₂b₂ : ((a₂ : A) ᵍ⊗ₜ[R] (b₂ : B) : 𝒜 ᵍ⊗[R] ℬ) ∈ totalGrading 𝒜 ℬ (i₂ + j₂) :=
    tmul_mem_totalGrading a₂.2 b₂.2 rfl
  have hb₁c₁ : ((b₁ : B) ᵍ⊗ₜ[R] (c₁ : C) : ℬ ᵍ⊗[R] 𝒞) ∈ totalGrading ℬ 𝒞 (j₁ + k₁) :=
    tmul_mem_totalGrading b₁.2 c₁.2 rfl
  rw [GradedTensorProduct.tmul_coe_mul_coe_tmul (totalGrading 𝒜 ℬ) 𝒞
    ((a₁ : A) ᵍ⊗ₜ[R] (b₁ : B)) c₁ ⟨(a₂ : A) ᵍ⊗ₜ[R] (b₂ : B), ha₂b₂⟩ (c₂ : C)]
  rw [GradedTensorProduct.tmul_coe_mul_coe_tmul 𝒜 ℬ (a₁ : A) b₁ a₂ (b₂ : B)]
  rw [unitsNegOne_uzpow_smul (R := R) (k₁ * (i₂ + j₂)), LinearEquiv.map_smul,
    ← unitsNegOne_uzpow_smul (R := R) (k₁ * (i₂ + j₂))]
  change ((-1 : ℤˣ) ^ (k₁ * (i₂ + j₂))) • gradedTensorAssocLinear 𝒜 ℬ 𝒞
      ((((-1 : ℤˣ) ^ (j₁ * i₂)) • (((a₁ : A) * a₂) ᵍ⊗ₜ[R] ((b₁ : B) * b₂))) ᵍ⊗ₜ[R]
        ((c₁ : C) * c₂)) = _
  rw [unitsNegOne_uzpow_smul (R := R) (j₁ * i₂)]
  have hsmul : (((-1 : R) ^ (j₁ * i₂).val • ((a₁ : A) * a₂) ᵍ⊗ₜ[R] ((b₁ : B) * b₂)) ᵍ⊗ₜ[R]
        ((c₁ : C) * c₂) : (totalGrading 𝒜 ℬ) ᵍ⊗[R] 𝒞) =
      ((-1 : R) ^ (j₁ * i₂).val) •
        ((((a₁ : A) * a₂) ᵍ⊗ₜ[R] ((b₁ : B) * b₂)) ᵍ⊗ₜ[R] ((c₁ : C) * c₂)) := by
    simp only [GradedTensorProduct.tmul, ← TensorProduct.smul_tmul', map_smul]
  rw [hsmul, LinearEquiv.map_smul, ← unitsNegOne_uzpow_smul (R := R) (j₁ * i₂),
    gradedTensorAssocLinear_tmul, smul_smul, ← uzpow_add]
  rw [gradedTensorAssocLinear_tmul, gradedTensorAssocLinear_tmul]
  rw [GradedTensorProduct.tmul_coe_mul_coe_tmul 𝒜 (totalGrading ℬ 𝒞)
    (a₁ : A) ⟨(b₁ : B) ᵍ⊗ₜ[R] (c₁ : C), hb₁c₁⟩ a₂ ((b₂ : B) ᵍ⊗ₜ[R] (c₂ : C))]
  rw [GradedTensorProduct.tmul_coe_mul_coe_tmul ℬ 𝒞 (b₁ : B) c₁ b₂ (c₂ : C)]
  rw [unitsNegOne_uzpow_smul (R := R) (k₁ * j₂), tmul_smul_right,
    ← unitsNegOne_uzpow_smul (R := R) (k₁ * j₂), smul_smul, ← uzpow_add,
    assoc_koszul_exp j₁ k₁ i₂ j₂]

private theorem tmul_zero_left {R A B : Type*} [CommRing R] [Ring A] [Algebra R A]
    [Ring B] [Algebra R B] {𝒜 : ZMod 2 → Submodule R A} [GradedAlgebra 𝒜]
    {ℬ : ZMod 2 → Submodule R B} [GradedAlgebra ℬ] (b : B) :
    ((0 : A) ᵍ⊗ₜ[R] b : 𝒜 ᵍ⊗[R] ℬ) = 0 := by
  simp [GradedTensorProduct.tmul]

private theorem tmul_add_left {R A B : Type*} [CommRing R] [Ring A] [Algebra R A]
    [Ring B] [Algebra R B] {𝒜 : ZMod 2 → Submodule R A} [GradedAlgebra 𝒜]
    {ℬ : ZMod 2 → Submodule R B} [GradedAlgebra ℬ] (a₁ a₂ : A) (b : B) :
    ((a₁ + a₂) ᵍ⊗ₜ[R] b : 𝒜 ᵍ⊗[R] ℬ) = (a₁ ᵍ⊗ₜ[R] b) + (a₂ ᵍ⊗ₜ[R] b) := by
  simp [GradedTensorProduct.tmul, TensorProduct.add_tmul]

private theorem tmul_smul_left {R A B : Type*} [CommRing R] [Ring A] [Algebra R A]
    [Ring B] [Algebra R B] {𝒜 : ZMod 2 → Submodule R A} [GradedAlgebra 𝒜]
    {ℬ : ZMod 2 → Submodule R B} [GradedAlgebra ℬ] (r : R) (a : A) (b : B) :
    ((r • a) ᵍ⊗ₜ[R] b : 𝒜 ᵍ⊗[R] ℬ) = r • (a ᵍ⊗ₜ[R] b) := by
  simp only [GradedTensorProduct.tmul, ← TensorProduct.smul_tmul', map_smul]

/-- Associativity algebra isomorphism for the `ZMod 2`-graded Koszul tensor product. -/
def gradedTensorAssoc :
    ((totalGrading 𝒜 ℬ) ᵍ⊗[R] 𝒞) ≃ₐ[R] (𝒜 ᵍ⊗[R] (totalGrading ℬ 𝒞)) :=
  AlgEquiv.ofLinearEquiv (gradedTensorAssocLinear 𝒜 ℬ 𝒞)
    (by
      change gradedTensorAssocLinear 𝒜 ℬ 𝒞 (((1 : A) ᵍ⊗ₜ[R] (1 : B)) ᵍ⊗ₜ[R] (1 : C)) =
        (1 : A) ᵍ⊗ₜ[R] ((1 : B) ᵍ⊗ₜ[R] (1 : C))
      exact gradedTensorAssocLinear_tmul 𝒜 ℬ 𝒞 1 1 1)
    (fun x y => by
      induction x using totalGrading_inductionOn (totalGrading 𝒜 ℬ) 𝒞 with
      | zero => simp
      | tmul ab c₁ =>
          rename_i ab_deg k₁
          obtain ⟨ab_val, hab_prop⟩ := ab
          induction hab_prop using Submodule.span_induction with
          | zero =>
              change gradedTensorAssocLinear 𝒜 ℬ 𝒞
                  (((0 : 𝒜 ᵍ⊗[R] ℬ) ᵍ⊗ₜ[R] (c₁ : C)) * y) = _
              simp [tmul_zero_left]
          | add z₁ z₂ hz₁ hz₂ ih₁ ih₂ =>
              change gradedTensorAssocLinear 𝒜 ℬ 𝒞
                  (((z₁ + z₂) ᵍ⊗ₜ[R] (c₁ : C)) * y) =
                gradedTensorAssocLinear 𝒜 ℬ 𝒞 ((z₁ + z₂) ᵍ⊗ₜ[R] (c₁ : C)) *
                  gradedTensorAssocLinear 𝒜 ℬ 𝒞 y
              rw [tmul_add_left, add_mul, map_add, map_add, add_mul, ih₁, ih₂]
          | smul r z hz ih =>
              change gradedTensorAssocLinear 𝒜 ℬ 𝒞 (((r • z) ᵍ⊗ₜ[R] (c₁ : C)) * y) =
                gradedTensorAssocLinear 𝒜 ℬ 𝒞 ((r • z) ᵍ⊗ₜ[R] (c₁ : C)) *
                  gradedTensorAssocLinear 𝒜 ℬ 𝒞 y
              rw [tmul_smul_left, smul_mul_assoc, map_smul, map_smul, smul_mul_assoc, ih]
          | mem w hw =>
              rcases hw with ⟨i₁, j₁, rfl, a₁, ha₁, b₁, hb₁, rfl⟩
              induction y using totalGrading_inductionOn (totalGrading 𝒜 ℬ) 𝒞 with
              | zero => simp
              | tmul cd c₂ =>
                  rename_i cd_deg k₂
                  obtain ⟨cd_val, hcd_prop⟩ := cd
                  induction hcd_prop using Submodule.span_induction with
                  | zero =>
                      change gradedTensorAssocLinear 𝒜 ℬ 𝒞
                          ((((a₁ ᵍ⊗ₜ[R] b₁) ᵍ⊗ₜ[R] (c₁ : C)) *
                            ((0 : 𝒜 ᵍ⊗[R] ℬ) ᵍ⊗ₜ[R] (c₂ : C)))) = _
                      simp [tmul_zero_left]
                  | add z₁ z₂ hz₁ hz₂ ih₁ ih₂ =>
                      change gradedTensorAssocLinear 𝒜 ℬ 𝒞
                          (((a₁ ᵍ⊗ₜ[R] b₁) ᵍ⊗ₜ[R] (c₁ : C)) *
                            ((z₁ + z₂) ᵍ⊗ₜ[R] (c₂ : C))) =
                        gradedTensorAssocLinear 𝒜 ℬ 𝒞 ((a₁ ᵍ⊗ₜ[R] b₁) ᵍ⊗ₜ[R] (c₁ : C)) *
                          gradedTensorAssocLinear 𝒜 ℬ 𝒞 ((z₁ + z₂) ᵍ⊗ₜ[R] (c₂ : C))
                      rw [tmul_add_left, mul_add, map_add, map_add, mul_add, ih₁, ih₂]
                  | smul r z hz ih =>
                      change gradedTensorAssocLinear 𝒜 ℬ 𝒞
                          (((a₁ ᵍ⊗ₜ[R] b₁) ᵍ⊗ₜ[R] (c₁ : C)) *
                            ((r • z) ᵍ⊗ₜ[R] (c₂ : C))) =
                        gradedTensorAssocLinear 𝒜 ℬ 𝒞 ((a₁ ᵍ⊗ₜ[R] b₁) ᵍ⊗ₜ[R] (c₁ : C)) *
                          gradedTensorAssocLinear 𝒜 ℬ 𝒞 ((r • z) ᵍ⊗ₜ[R] (c₂ : C))
                      rw [tmul_smul_left, mul_smul_comm, map_smul, map_smul, mul_smul_comm, ih]
                  | mem u hu =>
                      rcases hu with ⟨i₂, j₂, rfl, a₂, ha₂, b₂, hb₂, rfl⟩
                      exact gradedTensorAssoc_mul_homogeneous 𝒜 ℬ 𝒞
                        ⟨a₁, ha₁⟩ ⟨b₁, hb₁⟩ c₁ ⟨a₂, ha₂⟩ ⟨b₂, hb₂⟩ c₂
              | add y₁ y₂ hy₁ hy₂ => simp only [mul_add, map_add, hy₁, hy₂]
      | add x₁ x₂ hx₁ hx₂ => simp only [add_mul, map_add, hx₁, hx₂])

@[simp] theorem gradedTensorAssoc_tmul (a : A) (b : B) (c : C) :
    gradedTensorAssoc 𝒜 ℬ 𝒞 ((a ᵍ⊗ₜ[R] b) ᵍ⊗ₜ[R] c) = a ᵍ⊗ₜ[R] (b ᵍ⊗ₜ[R] c) := rfl

theorem gradedTensorAssoc_mem_totalGrading (m : ZMod 2)
    {z : (totalGrading 𝒜 ℬ) ᵍ⊗[R] 𝒞} (hz : z ∈ totalGrading (totalGrading 𝒜 ℬ) 𝒞 m) :
    gradedTensorAssoc 𝒜 ℬ 𝒞 z ∈ totalGrading 𝒜 (totalGrading ℬ 𝒞) m := by
  induction hz using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ ih₁ ih₂ => rw [map_add]; exact Submodule.add_mem _ ih₁ ih₂
  | smul r _ _ ih => rw [map_smul]; exact Submodule.smul_mem _ r ih
  | mem w hw =>
      rcases hw with ⟨ij, k, rfl, ab, hab, c, hc, rfl⟩
      induction hab using Submodule.span_induction with
      | zero => simp [tmul_zero_left]
      | add z₁ z₂ _ _ ih₁ ih₂ =>
          change gradedTensorAssoc 𝒜 ℬ 𝒞 ((z₁ + z₂) ᵍ⊗ₜ[R] c) ∈ _
          rw [tmul_add_left, map_add]
          exact Submodule.add_mem _ ih₁ ih₂
      | smul r z _ ih =>
          change gradedTensorAssoc 𝒜 ℬ 𝒞 ((r • z) ᵍ⊗ₜ[R] c) ∈ _
          rw [tmul_smul_left, map_smul]
          exact Submodule.smul_mem _ r ih
      | mem u hu =>
          rcases hu with ⟨i, j, rfl, a, ha, b, hb, rfl⟩
          rw [gradedTensorAssoc_tmul]
          refine tmul_mem_totalGrading ha (tmul_mem_totalGrading hb hc rfl) ?_
          abel

private theorem assoc_star_exp (i j k : ZMod 2) :
    (i + j) * k + i * j = i * (j + k) + j * k := by
  ring

theorem gradedTensorAssoc_star [StarRing R] [StarRing A] [StarModule R A]
    [StarRing B] [StarModule R B] [StarRing C] [StarModule R C]
    (h𝒜 : IsZ2GradedStarAlgebra 𝒜) (hℬ : IsZ2GradedStarAlgebra ℬ)
    (h𝒞 : IsZ2GradedStarAlgebra 𝒞) (z : (totalGrading 𝒜 ℬ) ᵍ⊗[R] 𝒞) :
    letI : StarRing (𝒜 ᵍ⊗[R] ℬ) := koszulStarRing h𝒜 hℬ
    letI : StarModule R (𝒜 ᵍ⊗[R] ℬ) := koszulStarModule h𝒜 hℬ
    letI : StarRing (ℬ ᵍ⊗[R] 𝒞) := koszulStarRing hℬ h𝒞
    letI : StarModule R (ℬ ᵍ⊗[R] 𝒞) := koszulStarModule hℬ h𝒞
    gradedTensorAssoc 𝒜 ℬ 𝒞 (star z) = star (gradedTensorAssoc 𝒜 ℬ 𝒞 z) := by
  let _ : StarRing (𝒜 ᵍ⊗[R] ℬ) := koszulStarRing h𝒜 hℬ
  let _ : StarModule R (𝒜 ᵍ⊗[R] ℬ) := koszulStarModule h𝒜 hℬ
  let _ : StarRing (ℬ ᵍ⊗[R] 𝒞) := koszulStarRing hℬ h𝒞
  let _ : StarModule R (ℬ ᵍ⊗[R] 𝒞) := koszulStarModule hℬ h𝒞
  induction z using totalGrading_inductionOn (totalGrading 𝒜 ℬ) 𝒞 with
  | zero => simp [koszulStar_zero]
  | tmul ab c =>
      rename_i ij k
      obtain ⟨ab_val, hab⟩ := ab
      induction hab using Submodule.span_induction with
      | zero => simp [tmul_zero_left, koszulStar_zero]
      | add z₁ z₂ hz₁ hz₂ ih₁ ih₂ =>
          change gradedTensorAssoc 𝒜 ℬ 𝒞 (star ((z₁ + z₂) ᵍ⊗ₜ[R] (c : C))) =
            star (gradedTensorAssoc 𝒜 ℬ 𝒞 ((z₁ + z₂) ᵍ⊗ₜ[R] (c : C)))
          rw [tmul_add_left, koszulStar_add, map_add, map_add, koszulStar_add, ih₁, ih₂]
      | smul r z hz ih =>
          change gradedTensorAssoc 𝒜 ℬ 𝒞 (star ((r • z) ᵍ⊗ₜ[R] (c : C))) =
            star (gradedTensorAssoc 𝒜 ℬ 𝒞 ((r • z) ᵍ⊗ₜ[R] (c : C)))
          rw [tmul_smul_left, koszulStar_smul, map_smul, map_smul, koszulStar_smul, ih]
      | mem u hu =>
          rcases hu with ⟨i, j, rfl, a, ha, b, hb, rfl⟩
          rw [koszulStar_coe_tmul_coe ⟨a ᵍ⊗ₜ[R] b, tmul_mem_totalGrading ha hb rfl⟩ c]
          rw [unitsNegOne_uzpow_smul (R := R) ((i + j) * k), map_smul,
            ← unitsNegOne_uzpow_smul (R := R) ((i + j) * k)]
          rw [koszulStar_coe_tmul_coe ⟨a, ha⟩ ⟨b, hb⟩]
          rw [unitsNegOne_uzpow_smul (R := R) (i * j)]
          have hsmul1 : (((-1 : R) ^ (i * j).val • (star a ᵍ⊗ₜ[R] star b : 𝒜 ᵍ⊗[R] ℬ)) ᵍ⊗ₜ[R]
                star (c : C) : (totalGrading 𝒜 ℬ) ᵍ⊗[R] 𝒞) =
              ((-1 : R) ^ (i * j).val) •
                ((star a ᵍ⊗ₜ[R] star b : 𝒜 ᵍ⊗[R] ℬ) ᵍ⊗ₜ[R] star (c : C)) :=
            tmul_smul_left _ _ _
          rw [hsmul1, map_smul, ← unitsNegOne_uzpow_smul (R := R) (i * j),
            gradedTensorAssoc_tmul, smul_smul, ← uzpow_add]
          rw [gradedTensorAssoc_tmul, koszulStar_coe_tmul_coe ⟨a, ha⟩
            ⟨b ᵍ⊗ₜ[R] (c : C), tmul_mem_totalGrading hb c.2 rfl⟩]
          rw [koszulStar_coe_tmul_coe ⟨b, hb⟩ c]
          rw [unitsNegOne_uzpow_smul (R := R) (j * k), tmul_smul_right,
            ← unitsNegOne_uzpow_smul (R := R) (j * k), smul_smul, ← uzpow_add,
            assoc_star_exp i j k]
  | add x y hx hy => simp only [koszulStar_add, map_add, hx, hy]

/-- Star-algebra associativity equivalence `(𝒜 ᵍ⊗ ℬ) ᵍ⊗ 𝒞 ≃⋆ₐ[R] 𝒜 ᵍ⊗ (ℬ ᵍ⊗ 𝒞)`. -/
def gradedTensorAssocStarAlgEquiv [StarRing R] [StarRing A] [StarModule R A]
    [StarRing B] [StarModule R B] [StarRing C] [StarModule R C]
    (h𝒜 : IsZ2GradedStarAlgebra 𝒜) (hℬ : IsZ2GradedStarAlgebra ℬ)
    (h𝒞 : IsZ2GradedStarAlgebra 𝒞) :
    letI : StarRing (𝒜 ᵍ⊗[R] ℬ) := koszulStarRing h𝒜 hℬ
    letI : StarModule R (𝒜 ᵍ⊗[R] ℬ) := koszulStarModule h𝒜 hℬ
    letI : StarRing (ℬ ᵍ⊗[R] 𝒞) := koszulStarRing hℬ h𝒞
    letI : StarModule R (ℬ ᵍ⊗[R] 𝒞) := koszulStarModule hℬ h𝒞
    letI : StarRing ((totalGrading 𝒜 ℬ) ᵍ⊗[R] 𝒞) :=
      koszulStarRing (by convert totalGrading_isZ2GradedStarAlgebra h𝒜 hℬ) h𝒞
    letI : StarRing (𝒜 ᵍ⊗[R] (totalGrading ℬ 𝒞)) :=
      koszulStarRing h𝒜 (by convert totalGrading_isZ2GradedStarAlgebra hℬ h𝒞)
    ((totalGrading 𝒜 ℬ) ᵍ⊗[R] 𝒞) ≃⋆ₐ[R] (𝒜 ᵍ⊗[R] (totalGrading ℬ 𝒞)) :=
  letI : StarRing (𝒜 ᵍ⊗[R] ℬ) := koszulStarRing h𝒜 hℬ
  letI : StarModule R (𝒜 ᵍ⊗[R] ℬ) := koszulStarModule h𝒜 hℬ
  letI : StarRing (ℬ ᵍ⊗[R] 𝒞) := koszulStarRing hℬ h𝒞
  letI : StarModule R (ℬ ᵍ⊗[R] 𝒞) := koszulStarModule hℬ h𝒞
  letI : StarRing ((totalGrading 𝒜 ℬ) ᵍ⊗[R] 𝒞) :=
    koszulStarRing (by convert totalGrading_isZ2GradedStarAlgebra h𝒜 hℬ) h𝒞
  letI : StarRing (𝒜 ᵍ⊗[R] (totalGrading ℬ 𝒞)) :=
    koszulStarRing h𝒜 (by convert totalGrading_isZ2GradedStarAlgebra hℬ h𝒞)
  { gradedTensorAssoc 𝒜 ℬ 𝒞 with
    map_smul' := map_smul (gradedTensorAssoc 𝒜 ℬ 𝒞)
    map_star' := gradedTensorAssoc_star 𝒜 ℬ 𝒞 h𝒜 hℬ h𝒞 }

theorem comm_mem_totalGrading (k : ZMod 2) {z : 𝒜 ᵍ⊗[R] ℬ} (hz : z ∈ totalGrading 𝒜 ℬ k) :
    GradedTensorProduct.comm 𝒜 ℬ z ∈ totalGrading ℬ 𝒜 k := by
  induction hz using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ ih₁ ih₂ => rw [map_add]; exact Submodule.add_mem _ ih₁ ih₂
  | smul r _ _ ih => rw [map_smul]; exact Submodule.smul_mem _ r ih
  | mem w hw =>
      rcases hw with ⟨i, j, rfl, a, ha, b, hb, rfl⟩
      rw [GradedTensorProduct.comm_coe_tmul_coe 𝒜 ℬ ⟨a, ha⟩ ⟨b, hb⟩,
        unitsNegOne_uzpow_smul (R := R)]
      exact Submodule.smul_mem _ _ (tmul_mem_totalGrading hb ha (add_comm j i))

theorem comm_comp_includeLeft :
    (GradedTensorProduct.comm 𝒜 ℬ).toAlgHom.comp (GradedTensorProduct.includeLeft 𝒜 ℬ) =
      GradedTensorProduct.includeRight ℬ 𝒜 := by
  apply AlgHom.ext; intro a
  induction a using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp [GradedTensorProduct.tmul]
  | homogeneous x =>
      rename_i i
      change GradedTensorProduct.comm 𝒜 ℬ ((x : A) ᵍ⊗ₜ[R] (1 : B)) = (1 : B) ᵍ⊗ₜ[R] (x : A)
      have h1 : (1 : B) ∈ ℬ 0 := SetLike.GradedOne.one_mem
      simpa using GradedTensorProduct.comm_coe_tmul_coe 𝒜 ℬ x ⟨1, h1⟩
  | add x y hx hy => simp only [map_add, hx, hy]

theorem comm_comp_includeRight :
    (GradedTensorProduct.comm 𝒜 ℬ).toAlgHom.comp (GradedTensorProduct.includeRight 𝒜 ℬ) =
      GradedTensorProduct.includeLeft ℬ 𝒜 := by
  apply AlgHom.ext; intro b
  induction b using DirectSum.Decomposition.inductionOn ℬ with
  | zero => simp [GradedTensorProduct.tmul]
  | homogeneous y =>
      rename_i j
      change GradedTensorProduct.comm 𝒜 ℬ ((1 : A) ᵍ⊗ₜ[R] (y : B)) = (y : B) ᵍ⊗ₜ[R] (1 : A)
      have h1 : (1 : A) ∈ 𝒜 0 := SetLike.GradedOne.one_mem
      simpa using GradedTensorProduct.comm_coe_tmul_coe 𝒜 ℬ ⟨1, h1⟩ y
  | add x y hx hy => simp only [map_add, hx, hy]

theorem comm_symm_eq :
    (GradedTensorProduct.comm 𝒜 ℬ).symm = GradedTensorProduct.comm ℬ 𝒜 := by
  apply AlgEquiv.coe_toAlgHom_injective
  apply GradedTensorProduct.algHom_ext
  · apply AlgHom.ext; intro z
    change (GradedTensorProduct.comm 𝒜 ℬ).symm (GradedTensorProduct.includeLeft ℬ 𝒜 z) =
      GradedTensorProduct.comm ℬ 𝒜 (GradedTensorProduct.includeLeft ℬ 𝒜 z)
    rw [AlgEquiv.symm_apply_eq]
    have hl := AlgHom.congr_fun (comm_comp_includeLeft ℬ 𝒜) z
    have hr := AlgHom.congr_fun (comm_comp_includeRight 𝒜 ℬ) z
    exact ((congrArg (GradedTensorProduct.comm 𝒜 ℬ) hl).trans hr).symm
  · apply AlgHom.ext; intro z
    change (GradedTensorProduct.comm 𝒜 ℬ).symm (GradedTensorProduct.includeRight ℬ 𝒜 z) =
      GradedTensorProduct.comm ℬ 𝒜 (GradedTensorProduct.includeRight ℬ 𝒜 z)
    rw [AlgEquiv.symm_apply_eq]
    have hr := AlgHom.congr_fun (comm_comp_includeRight ℬ 𝒜) z
    have hl := AlgHom.congr_fun (comm_comp_includeLeft 𝒜 ℬ) z
    exact ((congrArg (GradedTensorProduct.comm 𝒜 ℬ) hr).trans hl).symm

theorem comm_star [StarRing R] [StarRing A] [StarModule R A]
    [StarRing B] [StarModule R B]
    (h𝒜 : IsZ2GradedStarAlgebra 𝒜) (hℬ : IsZ2GradedStarAlgebra ℬ) (z : 𝒜 ᵍ⊗[R] ℬ) :
    GradedTensorProduct.comm 𝒜 ℬ (star z) = star (GradedTensorProduct.comm 𝒜 ℬ z) := by
  induction z using totalGrading_inductionOn 𝒜 ℬ with
  | zero => simp [koszulStar_zero]
  | tmul a b =>
      rename_i i j
      rw [koszulStar_coe_tmul_coe a b, unitsNegOne_uzpow_smul (R := R), map_smul,
        ← unitsNegOne_uzpow_smul (R := R)]
      rw [GradedTensorProduct.comm_coe_tmul_coe 𝒜 ℬ ⟨star (a : A), h𝒜 i a.2⟩
        ⟨star (b : B), hℬ j b.2⟩]
      rw [GradedTensorProduct.comm_coe_tmul_coe 𝒜 ℬ a b, koszulStar_units_uzpow_smul ℬ 𝒜 (j * i),
        koszulStar_coe_tmul_coe b a, smul_smul, smul_smul, ← uzpow_add, ← uzpow_add, mul_comm i j]
  | add x y hx hy => simp only [koszulStar_add, map_add, hx, hy]

/-- Graded swap star-algebra equivalence `(𝒜 ᵍ⊗[R] ℬ) ≃⋆ₐ[R] (ℬ ᵍ⊗[R] 𝒜)`. -/
def gradedTensorCommStarAlgEquiv [StarRing R] [StarRing A] [StarModule R A]
    [StarRing B] [StarModule R B]
    (h𝒜 : IsZ2GradedStarAlgebra 𝒜) (hℬ : IsZ2GradedStarAlgebra ℬ) :
    letI : StarRing (𝒜 ᵍ⊗[R] ℬ) := koszulStarRing h𝒜 hℬ
    letI : StarRing (ℬ ᵍ⊗[R] 𝒜) := koszulStarRing hℬ h𝒜
    (𝒜 ᵍ⊗[R] ℬ) ≃⋆ₐ[R] (ℬ ᵍ⊗[R] 𝒜) :=
  letI : StarRing (𝒜 ᵍ⊗[R] ℬ) := koszulStarRing h𝒜 hℬ
  letI : StarRing (ℬ ᵍ⊗[R] 𝒜) := koszulStarRing hℬ h𝒜
  { GradedTensorProduct.comm 𝒜 ℬ with
    map_smul' := map_smul (GradedTensorProduct.comm 𝒜 ℬ)
    map_star' := comm_star 𝒜 ℬ h𝒜 hℬ }

end GradedCongrAssocAndComm

section SeparationFromUntwisted

open InfoGeometry.Clifford.Cl11Matrix
open InfoGeometry.Clifford.Cl11GradedMorita

/-- The canonical linear equivalence `of : A ⊗[R] B ≃ₗ[R] 𝒜 ᵍ⊗[R] ℬ` fails to preserve
multiplication whenever `A` and `B` have odd elements with `a ᵍ⊗ₜ b ≠ -(a ᵍ⊗ₜ b)`. -/
theorem of_not_algHom_of_odd {R A B : Type*} [CommRing R] [Ring A] [Algebra R A]
    [Ring B] [Algebra R B] {𝒜 : ZMod 2 → Submodule R A} [GradedAlgebra 𝒜]
    {ℬ : ZMod 2 → Submodule R B} [GradedAlgebra ℬ]
    {a : A} (ha : a ∈ 𝒜 1) {b : B} (hb : b ∈ ℬ 1)
    (hne : (a ᵍ⊗ₜ[R] b : 𝒜 ᵍ⊗[R] ℬ) ≠ -(a ᵍ⊗ₜ[R] b)) :
    GradedTensorProduct.of R 𝒜 ℬ ((a ⊗ₜ[R] (1 : B)) * ((1 : A) ⊗ₜ[R] b)) ≠
      GradedTensorProduct.of R 𝒜 ℬ (a ⊗ₜ[R] (1 : B)) *
        GradedTensorProduct.of R 𝒜 ℬ ((1 : A) ⊗ₜ[R] b) ∨
      GradedTensorProduct.of R 𝒜 ℬ (((1 : A) ⊗ₜ[R] b) * (a ⊗ₜ[R] (1 : B))) ≠
        GradedTensorProduct.of R 𝒜 ℬ ((1 : A) ⊗ₜ[R] b) *
          GradedTensorProduct.of R 𝒜 ℬ (a ⊗ₜ[R] (1 : B)) := by
  right
  have h_untwisted : (((1 : A) ⊗ₜ[R] b : A ⊗[R] B) * (a ⊗ₜ[R] (1 : B))) = (a ⊗ₜ[R] b) := by
    simp [Algebra.TensorProduct.tmul_mul_tmul]
  have h_graded := GradedTensorProduct.tmul_coe_mul_coe_tmul 𝒜 ℬ (1 : A) ⟨b, hb⟩ ⟨a, ha⟩ (1 : B)
  simp only [one_mul, mul_one, mul_one, uzpow_one, Units.neg_smul, one_smul] at h_graded
  rw [h_untwisted]
  change (a ᵍ⊗ₜ[R] b : 𝒜 ᵍ⊗[R] ℬ) ≠
    ((1 : A) ᵍ⊗ₜ[R] b : 𝒜 ᵍ⊗[R] ℬ) * (a ᵍ⊗ₜ[R] (1 : B))
  rw [h_graded]
  exact hne

private theorem cl1_commutative (x y : CliffordAlgebra (QuadraticMap.sq (R := ℝ))) :
    x * y = y * x := by
  let e : CliffordAlgebra (QuadraticMap.sq (R := ℝ)) :=
    CliffordAlgebra.ι (QuadraticMap.sq (R := ℝ)) 1
  have hee : e * e = 1 := by
    rw [CliffordAlgebra.ι_sq_scalar]
    simp
  have he_comm : ∀ c : ℝ, e * algebraMap ℝ _ c = algebraMap ℝ _ c * e :=
    fun c => (Algebra.commutes c e).symm
  have he2 : ∀ c : ℝ, e * (algebraMap ℝ _ c * e) = algebraMap ℝ _ c := fun c => by
    rw [← mul_assoc, he_comm, mul_assoc, hee, mul_one]
  have hmul_span : ∀ r₁ s₁ r₂ s₂ : ℝ,
      (algebraMap ℝ _ r₁ + s₁ • e) * (algebraMap ℝ _ r₂ + s₂ • e) =
        algebraMap ℝ _ (r₁ * r₂ + s₁ * s₂) + (r₁ * s₂ + s₁ * r₂) • e := fun r₁ s₁ r₂ s₂ => by
    simp only [Algebra.smul_def, add_mul, mul_add, map_add, map_mul]
    rw [mul_assoc (algebraMap ℝ _ s₁) e (algebraMap ℝ _ r₂), he_comm r₂,
      ← mul_assoc (algebraMap ℝ _ s₁),
      mul_assoc (algebraMap ℝ _ s₁) e (algebraMap ℝ _ s₂ * e), he2]
    simp only [← mul_assoc]
    abel
  have hspan : ∀ z : CliffordAlgebra (QuadraticMap.sq (R := ℝ)),
      ∃ r s : ℝ, z = algebraMap ℝ _ r + s • e := by
    intro z
    induction z using CliffordAlgebra.induction with
    | algebraMap r => exact ⟨r, 0, by simp⟩
    | ι v =>
        refine ⟨0, v, ?_⟩
        have hv : CliffordAlgebra.ι (QuadraticMap.sq (R := ℝ)) v = v • e := by
          have h1 : v = v • (1 : ℝ) := by simp
          conv_lhs => rw [h1]
          rw [LinearMap.map_smul]
        simp [hv]
    | mul x y hx hy =>
        rcases hx with ⟨r₁, s₁, rfl⟩
        rcases hy with ⟨r₂, s₂, rfl⟩
        exact ⟨r₁ * r₂ + s₁ * s₂, r₁ * s₂ + s₁ * r₂, hmul_span r₁ s₁ r₂ s₂⟩
    | add x y hx hy =>
        rcases hx with ⟨r₁, s₁, rfl⟩
        rcases hy with ⟨r₂, s₂, rfl⟩
        refine ⟨r₁ + r₂, s₁ + s₂, ?_⟩
        simp only [map_add, add_smul]
        abel
  rcases hspan x with ⟨r₁, s₁, rfl⟩
  rcases hspan y with ⟨r₂, s₂, rfl⟩
  rw [hmul_span, hmul_span, mul_comm r₁ r₂, mul_comm s₁ s₂, mul_comm r₁ s₂, mul_comm s₁ r₂,
    add_comm (s₂ * r₁)]

private theorem cl1_tensor_commutative
    (x y : CliffordAlgebra (QuadraticMap.sq (R := ℝ)) ⊗[ℝ]
      CliffordAlgebra (QuadraticMap.sq (R := ℝ))) :
    x * y = y * x := by
  induction x using TensorProduct.inductionOn with
  | tmul a₁ b₁ =>
      induction y using TensorProduct.inductionOn with
      | tmul a₂ b₂ =>
          rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
            cl1_commutative a₁ a₂, cl1_commutative b₁ b₂]
      | add y₁ y₂ hy₁ hy₂ => rw [mul_add, add_mul, hy₁, hy₂]
  | add x₁ x₂ hx₁ hx₂ => rw [add_mul, mul_add, hx₁, hx₂]

/-- The untwisted tensor product `Cl(1) ⊗[ℝ] Cl(1)` is commutative, whereas the Koszul-graded
tensor product `evenOdd (sq) ᵍ⊗[ℝ] evenOdd (sq)` is noncommutative, so no ring equivalence
can exist between them. -/
theorem cl1_untwisted_not_ringEquiv_koszul :
    IsEmpty
      ((CliffordAlgebra (QuadraticMap.sq (R := ℝ)) ⊗[ℝ]
          CliffordAlgebra (QuadraticMap.sq (R := ℝ))) ≃+*
        (CliffordAlgebra.evenOdd (QuadraticMap.sq (R := ℝ)) ᵍ⊗[ℝ]
          CliffordAlgebra.evenOdd (QuadraticMap.sq (R := ℝ)))) := by
  refine ⟨fun e => ?_⟩
  let C := CliffordAlgebra (QuadraticMap.sq (R := ℝ))
  let 𝒞 := CliffordAlgebra.evenOdd (QuadraticMap.sq (R := ℝ))
  let iso : (QuadraticMap.sq (R := ℝ)).Isometry q11 :=
    { toFun := fun t => (t, 0)
      map_add' := fun a b => by ext <;> simp
      map_smul' := fun r a => by ext <;> simp
      map_app' := fun t => by rw [q11_apply, QuadraticMap.sq_apply]; ring }
  let emb : C →ₐ[ℝ] CliffordAlgebra q11 := CliffordAlgebra.map iso
  have hemb_grade : ∀ (i : ZMod 2) {x : C}, x ∈ 𝒞 i → emb x ∈ CliffordAlgebra.evenOdd q11 i := by
    intro i x hx
    refine CliffordAlgebra.evenOdd_induction _ i (fun v hv => ?_)
      (fun _ _ _ _ ih₁ ih₂ => by rw [map_add]; exact Submodule.add_mem _ ih₁ ih₂)
      (fun m₁ m₂ _ _ ih => by
        rw [map_mul, map_mul, CliffordAlgebra.map_apply_ι, CliffordAlgebra.map_apply_ι]
        have h0 : CliffordAlgebra.ι q11 (iso m₁) * CliffordAlgebra.ι q11 (iso m₂) ∈
            CliffordAlgebra.evenOdd q11 0 :=
          CliffordAlgebra.ι_mul_ι_mem_evenOdd_zero q11 _ _
        simpa using SetLike.GradedMul.mul_mem h0 ih) x hx
    rcases zmod2_cases i with rfl | rfl
    · obtain ⟨r, rfl⟩ := Submodule.mem_one.mp hv
      rw [AlgHom.commutes]
      exact SetLike.algebraMap_mem_graded _ r
    · rw [ZMod.val_one, pow_one] at hv
      obtain ⟨t, rfl⟩ := hv
      rw [CliffordAlgebra.map_apply_ι]
      exact CliffordAlgebra.ι_mem_evenOdd_one q11 _
  let toMat : (𝒞 ᵍ⊗[ℝ] 𝒞) →ₐ[ℝ] Matrix (Fin 2) (Fin 2) (CliffordAlgebra q11) :=
    (InfoGeometry.Clifford.Cl11GradedTensorMorita.tensorToMatrix (CliffordAlgebra.evenOdd q11)
      (parityAut (CliffordAlgebra.evenOdd q11))
      (fun {a} ha => parityAut_even _ ha) (fun {a} ha => parityAut_odd _ ha)).comp
      (GradedTensorProduct.lift 𝒞 𝒞
        ((GradedTensorProduct.includeLeft (CliffordAlgebra.evenOdd q11)
          (CliffordAlgebra.evenOdd q11)).comp emb)
        ((GradedTensorProduct.includeRight (CliffordAlgebra.evenOdd q11)
          (CliffordAlgebra.evenOdd q11)).comp emb)
        (fun i j a b => by
          simpa using includeLeft_mul_includeRight_supercommute
            (𝒜 := CliffordAlgebra.evenOdd q11) (ℬ := CliffordAlgebra.evenOdd q11)
            (hemb_grade i a.2) (hemb_grade j b.2)))
  let u : 𝒞 ᵍ⊗[ℝ] 𝒞 := CliffordAlgebra.ι (QuadraticMap.sq (R := ℝ)) 1 ᵍ⊗ₜ[ℝ] (1 : C)
  let v : 𝒞 ᵍ⊗[ℝ] 𝒞 := (1 : C) ᵍ⊗ₜ[ℝ] CliffordAlgebra.ι (QuadraticMap.sq (R := ℝ)) 1
  have hcomm : u * v = v * u := by
    have h := congrArg e (cl1_tensor_commutative (e.symm u) (e.symm v))
    simpa [map_mul] using h
  have hm := congrArg (fun z => cl11StandardEquiv (toMat z 0 1) 0 1) hcomm
  have hemb1 : emb (1 : C) = 1 := map_one emb
  have hemb_ι : emb (CliffordAlgebra.ι (QuadraticMap.sq (R := ℝ)) 1) = CliffordAlgebra.ι q11 (1, 0) :=
    CliffordAlgebra.map_apply_ι iso 1
  have hu : toMat u =
      InfoGeometry.Clifford.Cl11GradedTensorMorita.head (CliffordAlgebra.ι q11 (1, 0)) := by
    dsimp only [toMat, AlgHom.comp_apply]
    rw [GradedTensorProduct.lift_tmul, AlgHom.comp_apply, AlgHom.comp_apply,
      hemb_ι, hemb1, GradedTensorProduct.includeLeft_apply, GradedTensorProduct.includeRight_apply,
      GradedTensorProduct.tmul_one_mul_one_tmul,
      InfoGeometry.Clifford.Cl11GradedTensorMorita.tensorToMatrix_tmul, map_one, mul_one]
  have hv : toMat v =
      InfoGeometry.Clifford.Cl11GradedTensorMorita.tail
        (parityAut (CliffordAlgebra.evenOdd q11)) (CliffordAlgebra.ι q11 (1, 0)) := by
    dsimp only [toMat, AlgHom.comp_apply]
    rw [GradedTensorProduct.lift_tmul, AlgHom.comp_apply, AlgHom.comp_apply,
      hemb1, hemb_ι, GradedTensorProduct.includeLeft_apply, GradedTensorProduct.includeRight_apply,
      GradedTensorProduct.tmul_one_mul_one_tmul,
      InfoGeometry.Clifford.Cl11GradedTensorMorita.tensorToMatrix_tmul, map_one, one_mul]
  rw [map_mul, map_mul, hu, hv] at hm
  have hodd : CliffordAlgebra.ι q11 (1, 0) ∈ CliffordAlgebra.evenOdd q11 1 :=
    CliffordAlgebra.ι_mem_evenOdd_one q11 (1, 0)
  simp only [Matrix.mul_apply, Fin.sum_univ_two,
    InfoGeometry.Clifford.Cl11GradedTensorMorita.head_apply,
    InfoGeometry.Clifford.Cl11GradedTensorMorita.tail_apply,
    cl11StandardEquiv_iota_pos, parityAut_odd _ hodd, J1, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Algebra.algebraMap_eq_smul_one,
    one_smul, zero_smul, add_zero, zero_add, mul_zero] at hm
  simp [J1] at hm
  norm_num at hm

end SeparationFromUntwisted

/-! ## Part 3A: `Cl(1,1)` Star Structures, CAR Generators, and `ℚ`/`ℝ` Bridges -/

section Cl11StarAndCAR

open InfoGeometry.Clifford.Cl11Matrix
open InfoGeometry.Clifford.Cl11GradedMorita
open InfoGeometry.Clifford.Cl11GradedTensorMorita
open InfoGeometry.Clifford.Cl11GradedAdjoint

/-- Mathlib's `CliffordAlgebra.instStarRing` (`reverse ∘ involute`) preserves `evenOdd Q`
for any quadratic form over any commutative ring. -/
theorem clifford_star_mem_evenOdd {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (Q : QuadraticForm R M) (i : ZMod 2) {x : CliffordAlgebra Q}
    (hx : x ∈ CliffordAlgebra.evenOdd Q i) :
    star x ∈ CliffordAlgebra.evenOdd Q i := by
  refine CliffordAlgebra.evenOdd_induction Q i (fun v hv => ?_)
    (fun x y _ _ ihx ihy => by rw [star_add]; exact Submodule.add_mem _ ihx ihy)
    (fun m₁ m₂ x _ ih => by
      rw [star_mul, star_mul, CliffordAlgebra.star_ι, CliffordAlgebra.star_ι, neg_mul_neg]
      have h0 : CliffordAlgebra.ι Q m₂ * CliffordAlgebra.ι Q m₁ ∈ CliffordAlgebra.evenOdd Q 0 :=
        CliffordAlgebra.ι_mul_ι_mem_evenOdd_zero Q m₂ m₁
      simpa using SetLike.GradedMul.mul_mem ih h0) x hx
  rcases zmod2_cases i with rfl | rfl
  · obtain ⟨r, rfl⟩ := Submodule.mem_one.mp hv
    rw [CliffordAlgebra.star_algebraMap]
    exact SetLike.algebraMap_mem_graded _ r
  · rw [ZMod.val_one, pow_one] at hv
    obtain ⟨m, rfl⟩ := hv
    rw [CliffordAlgebra.star_ι]
    exact Submodule.neg_mem _ (CliffordAlgebra.ι_mem_evenOdd_one Q m)

theorem cl11_isZ2GradedStarAlgebra :
    IsZ2GradedStarAlgebra (CliffordAlgebra.evenOdd q11) :=
  clifford_star_mem_evenOdd q11

/-- Type alias of `CliffordAlgebra q11` equipped with the matrix-transpose `StarRing`
(`Cl11GradedAdjoint.headAdjoint`), kept strictly separate from Mathlib's Clifford conjugation
`CliffordAlgebra.instStarRing` to avoid a `StarRing` instance diamond. -/
def Cl11TransposeStar : Type := CliffordAlgebra q11

namespace Cl11TransposeStar

instance instRing : Ring Cl11TransposeStar :=
  inferInstanceAs (Ring (CliffordAlgebra q11))

instance instAlgebra : Algebra ℝ Cl11TransposeStar :=
  inferInstanceAs (Algebra ℝ (CliffordAlgebra q11))

instance instStarRing : StarRing Cl11TransposeStar where
  star x := headAdjoint (x : CliffordAlgebra q11)
  star_involutive x := headAdjoint_headAdjoint x
  star_mul x y := headAdjoint_mul x y
  star_add x y := headAdjoint_add x y

instance instStarModule : StarModule ℝ Cl11TransposeStar where
  star_smul r x := by
    let x' : CliffordAlgebra q11 := x
    change headAdjoint (r • x') = star r • headAdjoint x'
    rw [star_trivial, headAdjoint_smul]

/-- The `evenOdd q11` grading transferred onto `Cl11TransposeStar`. -/
def grading : ZMod 2 → Submodule ℝ Cl11TransposeStar :=
  CliffordAlgebra.evenOdd q11

@[instance_reducible]
instance instGradedAlgebra : GradedAlgebra grading :=
  inferInstanceAs (GradedAlgebra (CliffordAlgebra.evenOdd q11))

/-- Canonical algebra equivalence `Cl11TransposeStar ≃ₐ[ℝ] CliffordAlgebra q11`. -/
def toClifford : Cl11TransposeStar ≃ₐ[ℝ] CliffordAlgebra q11 :=
  AlgEquiv.refl

end Cl11TransposeStar

private theorem involute_eq_self_iff_even_q11 (x : CliffordAlgebra q11) :
    CliffordAlgebra.involute x = x ↔ x ∈ CliffordAlgebra.evenOdd q11 0 := by
  constructor
  · intro hfix
    obtain ⟨e, o, heo, _⟩ :=
      Submodule.existsUnique_add_of_isCompl (CliffordAlgebra.evenOdd_isCompl (Q := q11)) x
    have hinvol : CliffordAlgebra.involute x = (e : CliffordAlgebra q11) - o := by
      rw [← heo, map_add, CliffordAlgebra.involute_eq_of_mem_even e.2,
        CliffordAlgebra.involute_eq_of_mem_odd o.2, sub_eq_add_neg]
    have hsum : (e : CliffordAlgebra q11) + o = (e : CliffordAlgebra q11) - o :=
      heo.trans (hfix.symm.trans hinvol)
    have honeg : (o : CliffordAlgebra q11) = -o :=
      add_left_cancel (by simpa only [sub_eq_add_neg] using hsum)
    have hozero : (o : CliffordAlgebra q11) = 0 := by
      have htwo : (2 : ℝ) • (o : CliffordAlgebra q11) = 0 := by
        rw [two_smul]; nth_rw 2 [honeg]; exact add_neg_cancel _
      exact (smul_eq_zero.mp htwo).resolve_left (by norm_num)
    rw [← heo, hozero, add_zero]
    exact e.2
  · exact CliffordAlgebra.involute_eq_of_mem_even

private theorem involute_eq_neg_iff_odd_q11 (x : CliffordAlgebra q11) :
    CliffordAlgebra.involute x = -x ↔ x ∈ CliffordAlgebra.evenOdd q11 1 := by
  constructor
  · intro hneg
    obtain ⟨e, o, heo, _⟩ :=
      Submodule.existsUnique_add_of_isCompl (CliffordAlgebra.evenOdd_isCompl (Q := q11)) x
    have hinvol : CliffordAlgebra.involute x = (e : CliffordAlgebra q11) - o := by
      rw [← heo, map_add, CliffordAlgebra.involute_eq_of_mem_even e.2,
        CliffordAlgebra.involute_eq_of_mem_odd o.2, sub_eq_add_neg]
    have hneg_e : (e : CliffordAlgebra q11) = -(e : CliffordAlgebra q11) := by
      have hsum : (e : CliffordAlgebra q11) - o = -((e : CliffordAlgebra q11) + o) :=
        hinvol.symm.trans (hneg.trans (congrArg Neg.neg heo.symm))
      exact add_right_cancel (by simpa only [sub_eq_add_neg, neg_add] using hsum)
    have hezero : (e : CliffordAlgebra q11) = 0 := by
      have htwo : (2 : ℝ) • (e : CliffordAlgebra q11) = 0 := by
        rw [two_smul]; nth_rw 2 [hneg_e]; exact add_neg_cancel _
      exact (smul_eq_zero.mp htwo).resolve_left (by norm_num)
    rw [← heo, hezero, zero_add]
    exact o.2
  · exact CliffordAlgebra.involute_eq_of_mem_odd

theorem headAdjoint_mem_evenOdd (i : ZMod 2) {x : CliffordAlgebra q11}
    (hx : x ∈ CliffordAlgebra.evenOdd q11 i) :
    headAdjoint x ∈ CliffordAlgebra.evenOdd q11 i := by
  fin_cases i
  · apply (involute_eq_self_iff_even_q11 _).mp
    rw [← headAdjoint_involute, CliffordAlgebra.involute_eq_of_mem_even hx]
  · apply (involute_eq_neg_iff_odd_q11 _).mp
    rw [← headAdjoint_involute, CliffordAlgebra.involute_eq_of_mem_odd hx,
      ← neg_one_smul ℝ x, headAdjoint_smul, neg_one_smul]

theorem cl11TransposeStar_isZ2GradedStarAlgebra :
    IsZ2GradedStarAlgebra Cl11TransposeStar.grading :=
  fun i _ hx => headAdjoint_mem_evenOdd i hx

private theorem cl11TransposeStar_toClifford_mem (i : ZMod 2) {x : Cl11TransposeStar}
    (hx : x ∈ Cl11TransposeStar.grading i) :
    Cl11TransposeStar.toClifford x ∈ CliffordAlgebra.evenOdd q11 i := hx

private theorem cl11TransposeStar_toClifford_symm_mem (i : ZMod 2) {x : CliffordAlgebra q11}
    (hx : x ∈ CliffordAlgebra.evenOdd q11 i) :
    Cl11TransposeStar.toClifford.symm x ∈ Cl11TransposeStar.grading i := hx

private theorem algEquiv_refl_mem {A : Type u} [Ring A] [Algebra ℝ A]
    (𝒜 : ZMod 2 → Submodule ℝ A) (i : ZMod 2) {a : A} (ha : a ∈ 𝒜 i) :
    (AlgEquiv.refl : A ≃ₐ[ℝ] A) a ∈ 𝒜 i := ha

private theorem algEquiv_refl_symm_mem {A : Type u} [Ring A] [Algebra ℝ A]
    (𝒜 : ZMod 2 → Submodule ℝ A) (i : ZMod 2) {a : A} (ha : a ∈ 𝒜 i) :
    (AlgEquiv.refl : A ≃ₐ[ℝ] A).symm a ∈ 𝒜 i := ha

/-- Canonical algebra equivalence identifying `(Cl11TransposeStar.grading ᵍ⊗[ℝ] 𝒜)` with
`(CliffordAlgebra.evenOdd q11 ᵍ⊗[ℝ] 𝒜)`. -/
def cl11TransposeTensorEquiv {A : Type u} [Ring A] [Algebra ℝ A]
    (𝒜 : ZMod 2 → Submodule ℝ A) [GradedAlgebra 𝒜] :
    (Cl11TransposeStar.grading ᵍ⊗[ℝ] 𝒜) ≃ₐ[ℝ] (CliffordAlgebra.evenOdd q11 ᵍ⊗[ℝ] 𝒜) :=
  gradedTensorCongr Cl11TransposeStar.toClifford (AlgEquiv.refl)
    cl11TransposeStar_toClifford_mem (algEquiv_refl_mem 𝒜)
    cl11TransposeStar_toClifford_symm_mem (algEquiv_refl_symm_mem 𝒜)

/-- Bridge theorem: on `Cl11TransposeStar.grading ᵍ⊗[ℝ] 𝒜`, the general Koszul star coincides
with `Cl11GradedAdjoint.tensorAdjoint` under `cl11TransposeTensorEquiv`. -/
theorem cl11_tensorAdjoint_eq_koszulStar {A : Type u} [Ring A] [Algebra ℝ A]
    [StarRing A] [StarModule ℝ A]
    (𝒜 : ZMod 2 → Submodule ℝ A) [GradedAlgebra 𝒜]
    (θ : A ≃ₐ[ℝ] A)
    (hEven : ∀ {a : A}, a ∈ 𝒜 0 → θ a = a)
    (hOdd : ∀ {a : A}, a ∈ 𝒜 1 → θ a = -a)
    (hStar : ∀ a : A, θ (star a) = star (θ a))
    (z : Cl11TransposeStar.grading ᵍ⊗[ℝ] 𝒜) :
    cl11TransposeTensorEquiv 𝒜 (star z) =
      tensorAdjoint 𝒜 θ hEven hOdd (cl11TransposeTensorEquiv 𝒜 z) := by
  induction z using totalGrading_inductionOn Cl11TransposeStar.grading 𝒜 with
  | zero => simp [koszulStar_zero, tensorAdjoint]
  | tmul x a =>
      rename_i i j
      rw [koszulStar_coe_tmul_coe x a, unitsNegOne_uzpow_smul (R := ℝ), map_smul,
        ← unitsNegOne_uzpow_smul (R := ℝ)]
      dsimp only [cl11TransposeTensorEquiv]
      rw [gradedTensorCongr_tmul, gradedTensorCongr_tmul]
      exact (tensorAdjoint_tmul_homogeneous 𝒜 θ hEven hOdd hStar
        ⟨Cl11TransposeStar.toClifford (x : Cl11TransposeStar), x.2⟩ a).symm
  | add x y hx hy =>
      rw [koszulStar_add, map_add, map_add, hx, hy, tensorAdjoint_add]

/-- Concrete witness: Mathlib's naive untwisted star fails anti-multiplicativity on `Cl(1,1)`. -/
theorem naiveStar_not_antiMul_cl11 :
    ¬ (∀ x y : CliffordAlgebra.evenOdd q11 ᵍ⊗[ℝ] CliffordAlgebra.evenOdd q11,
        letI : StarModule ℝ (CliffordAlgebra q11) := ⟨fun r z => by simp⟩
        naiveStar (CliffordAlgebra.evenOdd q11) (CliffordAlgebra.evenOdd q11) (x * y) =
          naiveStar (CliffordAlgebra.evenOdd q11) (CliffordAlgebra.evenOdd q11) y *
            naiveStar (CliffordAlgebra.evenOdd q11) (CliffordAlgebra.evenOdd q11) x) := by
  let _ : StarModule ℝ (CliffordAlgebra q11) := ⟨fun r z => by simp⟩
  intro h
  let e : CliffordAlgebra q11 := CliffordAlgebra.ι q11 (1, 0)
  have he : e ∈ CliffordAlgebra.evenOdd q11 1 := CliffordAlgebra.ι_mem_evenOdd_one q11 (1, 0)
  have hne : (star e ᵍ⊗ₜ[ℝ] star e : CliffordAlgebra.evenOdd q11 ᵍ⊗[ℝ] CliffordAlgebra.evenOdd q11) ≠
      -(star e ᵍ⊗ₜ[ℝ] star e) := by
    intro heq
    have htmul := congrArg
      (fun z => cl11StandardEquiv ((tensorToMatrix (CliffordAlgebra.evenOdd q11)
        (parityAut (CliffordAlgebra.evenOdd q11))
        (fun {a} ha => parityAut_even _ ha) (fun {a} ha => parityAut_odd _ ha)) z 0 1) 0 1) heq
    rw [tensorToMatrix_tmul, map_neg, tensorToMatrix_tmul] at htmul
    have h_se : star e = -e := CliffordAlgebra.star_ι (1, 0)
    simp only [e, h_se, map_neg, head_apply, tail_apply, cl11StandardEquiv_iota_pos,
      parityAut_odd _ he, Matrix.mul_apply, Fin.sum_univ_two, J1, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Algebra.algebraMap_eq_smul_one, one_smul,
      zero_smul, Matrix.neg_apply, neg_neg] at htmul
    simp [J1] at htmul
    norm_num at htmul
  exact naiveStar_oddOdd_antiMul_ne cl11_isZ2GradedStarAlgebra cl11_isZ2GradedStarAlgebra he he hne
    (h (e ᵍ⊗ₜ[ℝ] 1) (1 ᵍ⊗ₜ[ℝ] e))

/-- Real CAR annihilation generator `b = (1/2)(e₊ + e₋)` in `CliffordAlgebra Cl11Matrix.q11`. -/
def cl11B : CliffordAlgebra q11 :=
  (1 / 2 : ℝ) • (CliffordAlgebra.ι q11 (1, 0) + CliffordAlgebra.ι q11 (0, 1))

/-- Real CAR creation generator `b† = (1/2)(e₊ - e₋)` in `CliffordAlgebra Cl11Matrix.q11`. -/
def cl11BDag : CliffordAlgebra q11 :=
  (1 / 2 : ℝ) • (CliffordAlgebra.ι q11 (1, 0) - CliffordAlgebra.ι q11 (0, 1))

theorem cl11StandardEquiv_cl11B :
    cl11StandardEquiv cl11B = !![(0 : ℝ), 0; 1, 0] := by
  dsimp [cl11B]
  rw [map_smul, map_add, cl11StandardEquiv_iota_pos, cl11StandardEquiv_iota_neg]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [J1, Eminus]

theorem cl11StandardEquiv_cl11BDag :
    cl11StandardEquiv cl11BDag = !![(0 : ℝ), 1; 0, 0] := by
  dsimp [cl11BDag]
  rw [map_smul, map_sub, cl11StandardEquiv_iota_pos, cl11StandardEquiv_iota_neg]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [J1, Eminus]

theorem cl11B_mem_odd : cl11B ∈ CliffordAlgebra.evenOdd q11 1 :=
  Submodule.smul_mem _ _ (Submodule.add_mem _ (CliffordAlgebra.ι_mem_evenOdd_one q11 (1, 0))
    (CliffordAlgebra.ι_mem_evenOdd_one q11 (0, 1)))

theorem cl11BDag_mem_odd : cl11BDag ∈ CliffordAlgebra.evenOdd q11 1 :=
  Submodule.smul_mem _ _ (Submodule.sub_mem _ (CliffordAlgebra.ι_mem_evenOdd_one q11 (1, 0))
    (CliffordAlgebra.ι_mem_evenOdd_one q11 (0, 1)))

theorem cl11B_sq : cl11B * cl11B = 0 := by
  apply cl11StandardEquiv.injective
  rw [map_mul, cl11StandardEquiv_cl11B, map_zero]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem cl11BDag_sq : cl11BDag * cl11BDag = 0 := by
  apply cl11StandardEquiv.injective
  rw [map_mul, cl11StandardEquiv_cl11BDag, map_zero]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem cl11B_bdag_anticomm : cl11B * cl11BDag + cl11BDag * cl11B = 1 := by
  apply cl11StandardEquiv.injective
  rw [map_add, map_mul, map_mul, map_one, cl11StandardEquiv_cl11B, cl11StandardEquiv_cl11BDag]
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem cl11B_headAdjoint : headAdjoint cl11B = cl11BDag := by
  apply cl11StandardEquiv.injective
  rw [represent_headAdjoint, cl11StandardEquiv_cl11B, cl11StandardEquiv_cl11BDag]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.transpose_apply]

/-- `ℚ`-side `Cl11Fermions` grading facts: `b` and `bdag` are odd, while `K = e₀ e₁` is even. -/
theorem cl11Fermions_b_mem_odd :
    Cl11Fermions.b ∈ CliffordAlgebra.evenOdd Cl11Fermions.q11 1 := by
  dsimp [Cl11Fermions.b, Cl11Fermions.a, Cl11Fermions.e₀, Cl11Fermions.e₁]
  rw [← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (Submodule.add_mem _ (CliffordAlgebra.ι_mem_evenOdd_one _ _)
    (CliffordAlgebra.ι_mem_evenOdd_one _ _))

theorem cl11Fermions_bdag_mem_odd :
    Cl11Fermions.bdag ∈ CliffordAlgebra.evenOdd Cl11Fermions.q11 1 := by
  dsimp [Cl11Fermions.bdag, Cl11Fermions.a, Cl11Fermions.e₀, Cl11Fermions.e₁]
  rw [← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (CliffordAlgebra.ι_mem_evenOdd_one _ _)
    (CliffordAlgebra.ι_mem_evenOdd_one _ _))

theorem cl11Fermions_K_mem_even :
    Cl11Fermions.K ∈ CliffordAlgebra.evenOdd Cl11Fermions.q11 0 :=
  CliffordAlgebra.ι_mul_ι_mem_evenOdd_zero Cl11Fermions.q11 _ _

end Cl11StarAndCAR

/-! ## Part 3B: `Cl(1,1) ᵍ⊗[ℝ] 𝒜 ≃ₐ[ℝ] M₂(A)` and Explicit Graded Bimodule Actions -/

section Cl11MatrixAndBimodule

open InfoGeometry.Clifford.Cl11Matrix
open InfoGeometry.Clifford.Cl11GradedMorita
open InfoGeometry.Clifford.Cl11GradedTensorMorita

/-- Canonical Morita isomorphism `Cl(1,1) ᵍ⊗[ℝ] 𝒜 ≃ₐ[ℝ] M₂(A)` for any `ZMod 2`-graded `ℝ`-algebra
`A`, using `parityAut 𝒜` automatically. -/
def cl11_koszulTensor_equiv_matrix2 {A : Type u} [Ring A] [Algebra ℝ A]
    (𝒜 : ZMod 2 → Submodule ℝ A) [GradedAlgebra 𝒜] :
    (CliffordAlgebra.evenOdd q11 ᵍ⊗[ℝ] 𝒜) ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) A :=
  tensorMatrixEquiv 𝒜 (parityAut 𝒜) (fun ha => parityAut_even 𝒜 ha)
    (fun ha => parityAut_odd 𝒜 ha)

theorem cl11_koszulTensor_equiv_matrix2_grade {A : Type u} [Ring A] [Algebra ℝ A]
    (𝒜 : ZMod 2 → Submodule ℝ A) [GradedAlgebra 𝒜]
    (z : CliffordAlgebra.evenOdd q11 ᵍ⊗[ℝ] 𝒜) :
    cl11_koszulTensor_equiv_matrix2 𝒜 (tensorParityLinear 𝒜 (parityAut 𝒜) z) =
      matrixAlgGrade (parityAut 𝒜) (cl11_koszulTensor_equiv_matrix2 𝒜 z) := by
  simpa [cl11_koszulTensor_equiv_matrix2] using
    tensorParity_compatible 𝒜 (parityAut 𝒜) (fun ha => parityAut_even 𝒜 ha)
      (fun ha => parityAut_odd 𝒜 ha) z

/-- Left action of `Cl(1,1) ᵍ⊗[ℝ] 𝒜` on `Fin 2 → A` induced by `cl11_koszulTensor_equiv_matrix2`. -/
def cl11KoszulLeftAct {A : Type u} [Ring A] [Algebra ℝ A]
    (𝒜 : ZMod 2 → Submodule ℝ A) [GradedAlgebra 𝒜] :
    (CliffordAlgebra.evenOdd q11 ᵍ⊗[ℝ] 𝒜) →ₐ[ℝ] Module.End ℝ (Fin 2 → A) :=
  { toFun := fun z =>
      { toFun := fun v => (cl11_koszulTensor_equiv_matrix2 𝒜 z).mulVec v
        map_add' := fun v w => Matrix.mulVec_add _ v w
        map_smul' := fun r v => by
          change (cl11_koszulTensor_equiv_matrix2 𝒜 z).mulVec (r • v) =
            r • (cl11_koszulTensor_equiv_matrix2 𝒜 z).mulVec v
          rw [Matrix.mulVec_smul] }
    map_one' := by
      apply LinearMap.ext; intro v
      simp
    map_mul' := fun x y => by
      apply LinearMap.ext; intro v
      change (cl11_koszulTensor_equiv_matrix2 𝒜 (x * y)).mulVec v =
        (cl11_koszulTensor_equiv_matrix2 𝒜 x).mulVec
          ((cl11_koszulTensor_equiv_matrix2 𝒜 y).mulVec v)
      rw [map_mul, Matrix.mulVec_mulVec]
    map_zero' := by
      apply LinearMap.ext; intro v
      simp
    map_add' := fun x y => by
      apply LinearMap.ext; intro v
      simp [Matrix.add_mulVec]
    commutes' := fun r => by
      apply LinearMap.ext; intro v
      simp [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec] }

/-- Commuting right `A`-action on `Fin 2 → A`: `(v · a) i = v i * a`. -/
def cl11KoszulRightAct (A : Type u) [Ring A] [Algebra ℝ A] :
    Aᵐᵒᵖ →ₐ[ℝ] Module.End ℝ (Fin 2 → A) where
  toFun a :=
    { toFun := fun v i => v i * a.unop
      map_add' := fun v w => by ext i; simp [add_mul]
      map_smul' := fun r v => by ext i; simp [Algebra.smul_def, mul_assoc] }
  map_one' := by apply LinearMap.ext; intro v; ext i; simp
  map_mul' := fun a b => by apply LinearMap.ext; intro v; ext i; simp [mul_assoc]
  map_zero' := by apply LinearMap.ext; intro v; ext i; simp
  map_add' := fun a b => by apply LinearMap.ext; intro v; ext i; simp [mul_add]
  commutes' := fun r => by
    apply LinearMap.ext; intro v; ext i
    change v i * (algebraMap ℝ A r) = (r • v) i
    simp [Algebra.smul_def, Algebra.commutes]

theorem cl11KoszulBimodule_left_right_comm {A : Type u} [Ring A] [Algebra ℝ A]
    (𝒜 : ZMod 2 → Submodule ℝ A) [GradedAlgebra 𝒜]
    (z : CliffordAlgebra.evenOdd q11 ᵍ⊗[ℝ] 𝒜) (a : Aᵐᵒᵖ) (v : Fin 2 → A) :
    cl11KoszulLeftAct 𝒜 z (cl11KoszulRightAct A a v) =
      cl11KoszulRightAct A a (cl11KoszulLeftAct 𝒜 z v) := by
  ext i
  change ((cl11_koszulTensor_equiv_matrix2 𝒜 z).mulVec fun j => v j * a.unop) i =
    ((cl11_koszulTensor_equiv_matrix2 𝒜 z).mulVec v) i * a.unop
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, add_mul, mul_assoc]

/-- On the graded bimodule `Fin 2 → A`, the left `Cl(1,1)` head action and the twisted left
`A` tail action supercommute according to their `ZMod 2` degrees. -/
theorem cl11_graded_bimodule_supercommute {A : Type u} [Ring A] [Algebra ℝ A]
    (𝒜 : ZMod 2 → Submodule ℝ A) [GradedAlgebra 𝒜]
    {i j : ZMod 2} (x : CliffordAlgebra.evenOdd q11 i) (a : 𝒜 j) (v : Fin 2 → A) :
    (head (A := A) x).mulVec ((tail (parityAut 𝒜) a).mulVec v) =
      (-1 : ℤˣ) ^ (j * i) •
        ((tail (parityAut 𝒜) a).mulVec ((head (A := A) x).mulVec v)) := by
  have h := head_tail_supercommute 𝒜 (parityAut 𝒜) (fun ha => parityAut_even 𝒜 ha)
    (fun ha => parityAut_odd 𝒜 ha) x a
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h]
  rcases zmod2_cases i with rfl | rfl <;> rcases zmod2_cases j with rfl | rfl <;>
    simp only [mul_zero, mul_one, uzpow_zero, uzpow_one, one_smul, Units.neg_smul,
      Matrix.neg_mulVec]

end Cl11MatrixAndBimodule

/-! ## Part 3C: Graded Tensor Tower, `n`-Mode CAR Relations, and `4 × 4` Koszul Matrix Bridge -/

section Cl11TowerAndFiniteBridge

open InfoGeometry.Clifford.Cl11Matrix
open InfoGeometry.Clifford.Cl11GradedMorita
open InfoGeometry.Clifford.Cl11GradedTensorMorita
open InfoGeometry.Algebra.SupermatrixKoszul
open InfoGeometry.Algebra.FiniteSuperTensorKoszul

/-- Recursive `n`-fold Koszul tensor tower of `Cl(1,1)` algebras bundled in `Z2GradedAlgebra ℝ`
(base `0 ↦ ℝ`, step `n + 1 ↦ tower(n) ᵍ⊗ Cl(1,1)`). -/
def Cl11KoszulTower : ℕ → Z2GradedAlgebra.{0, 0} ℝ
  | 0 => Z2GradedAlgebra.base ℝ
  | n + 1 =>
      Z2GradedAlgebra.koszulTensor (Cl11KoszulTower n) (Z2GradedAlgebra.ofClifford q11)

/-- Parity-preserving stage embedding `tower(n) →ₐ[ℝ] tower(n + 1)` (`x ↦ x ᵍ⊗ₜ 1`). -/
def towerStageEmbed (n : ℕ) :
    (Cl11KoszulTower n).Carrier →ₐ[ℝ] (Cl11KoszulTower (n + 1)).Carrier :=
  GradedTensorProduct.includeLeft (Cl11KoszulTower n).grading (CliffordAlgebra.evenOdd q11)

theorem towerStageEmbed_mem_grade (n : ℕ) (i : ZMod 2) {x : (Cl11KoszulTower n).Carrier}
    (hx : x ∈ (Cl11KoszulTower n).grading i) :
    towerStageEmbed n x ∈ (Cl11KoszulTower (n + 1)).grading i :=
  includeLeft_mem_totalGrading hx

private def towerLastEmbed (n : ℕ) :
    CliffordAlgebra q11 →ₐ[ℝ] (Cl11KoszulTower (n + 1)).Carrier where
  toFun x := GradedTensorProduct.includeRight (Cl11KoszulTower n).grading
    (CliffordAlgebra.evenOdd q11) x
  map_one' := map_one _
  map_mul' := map_mul _
  map_zero' := map_zero _
  map_add' := map_add _
  commutes' := (GradedTensorProduct.includeRight (Cl11KoszulTower n).grading
    (CliffordAlgebra.evenOdd q11)).commutes

private theorem towerLastEmbed_apply (n : ℕ) (x : CliffordAlgebra q11) :
    towerLastEmbed n x =
      GradedTensorProduct.includeRight (Cl11KoszulTower n).grading
        (CliffordAlgebra.evenOdd q11) x := rfl

/-- Embedding of the `k`-th `Cl(1,1)` tensor factor into the `n`-mode Koszul tower. -/
def towerSiteEmbed :
    (n : ℕ) → Fin n → CliffordAlgebra q11 →ₐ[ℝ] (Cl11KoszulTower n).Carrier
  | 0 => fun k => Fin.elim0 k
  | n + 1 =>
      Fin.lastCases (towerLastEmbed n)
        (fun j => (towerStageEmbed n).comp (towerSiteEmbed n j))

private theorem towerSiteEmbed_last (n : ℕ) (x : CliffordAlgebra q11) :
    towerSiteEmbed (n + 1) (Fin.last n) x =
      GradedTensorProduct.includeRight (Cl11KoszulTower n).grading
        (CliffordAlgebra.evenOdd q11) x := by
  dsimp [towerSiteEmbed]
  rw [Fin.lastCases_last, towerLastEmbed_apply]

private theorem towerSiteEmbed_castSucc (n : ℕ) (j : Fin n) (x : CliffordAlgebra q11) :
    towerSiteEmbed (n + 1) j.castSucc x = towerStageEmbed n (towerSiteEmbed n j x) := by
  dsimp [towerSiteEmbed]
  rw [Fin.lastCases_castSucc, AlgHom.comp_apply]

theorem towerSiteEmbed_mem_grade :
    ∀ (n : ℕ) (k : Fin n) (i : ZMod 2) {x : CliffordAlgebra q11},
      x ∈ CliffordAlgebra.evenOdd q11 i →
      towerSiteEmbed n k x ∈ (Cl11KoszulTower n).grading i
  | 0, k, _, _, _ => Fin.elim0 k
  | n + 1, k, i, x, hx => by
      cases k using Fin.lastCases with
      | last =>
          rw [towerSiteEmbed_last]
          exact includeRight_mem_totalGrading hx
      | cast j =>
          rw [towerSiteEmbed_castSucc]
          exact towerStageEmbed_mem_grade n i (towerSiteEmbed_mem_grade n j i hx)

/-- Annihilation generator `b_k` at site `k < n` in the `n`-mode `Cl(1,1)` Koszul tower. -/
def towerFermionB (n : ℕ) (k : Fin n) : (Cl11KoszulTower n).Carrier :=
  towerSiteEmbed n k cl11B

/-- Creation generator `b_k†` at site `k < n` in the `n`-mode `Cl(1,1)` Koszul tower. -/
def towerFermionBDag (n : ℕ) (k : Fin n) : (Cl11KoszulTower n).Carrier :=
  towerSiteEmbed n k cl11BDag

theorem towerFermionB_mem_odd (n : ℕ) (k : Fin n) :
    towerFermionB n k ∈ (Cl11KoszulTower n).grading 1 :=
  towerSiteEmbed_mem_grade n k 1 cl11B_mem_odd

theorem towerFermionBDag_mem_odd (n : ℕ) (k : Fin n) :
    towerFermionBDag n k ∈ (Cl11KoszulTower n).grading 1 :=
  towerSiteEmbed_mem_grade n k 1 cl11BDag_mem_odd

theorem towerFermionB_sq (n : ℕ) (k : Fin n) :
    towerFermionB n k * towerFermionB n k = 0 := by
  dsimp [towerFermionB]
  rw [← map_mul, cl11B_sq, map_zero]

theorem towerFermionBDag_sq (n : ℕ) (k : Fin n) :
    towerFermionBDag n k * towerFermionBDag n k = 0 := by
  dsimp [towerFermionBDag]
  rw [← map_mul, cl11BDag_sq, map_zero]

theorem towerFermion_same_anticomm (n : ℕ) (k : Fin n) :
    towerFermionB n k * towerFermionBDag n k +
      towerFermionBDag n k * towerFermionB n k = 1 := by
  dsimp [towerFermionB, towerFermionBDag]
  rw [← map_mul, ← map_mul, ← map_add, cl11B_bdag_anticomm, map_one]

theorem towerSiteEmbed_distinct_anticomm :
    ∀ (n : ℕ) {i j : Fin n}, i ≠ j →
      ∀ {x y : CliffordAlgebra q11},
        x ∈ CliffordAlgebra.evenOdd q11 1 → y ∈ CliffordAlgebra.evenOdd q11 1 →
        towerSiteEmbed n i x * towerSiteEmbed n j y +
          towerSiteEmbed n j y * towerSiteEmbed n i x = 0
  | 0, i, _, _, _, _, _, _ => Fin.elim0 i
  | n + 1, i, j, hij, x, y, hx, hy => by
      cases i using Fin.lastCases with
      | last =>
          cases j using Fin.lastCases with
          | last => exact absurd rfl hij
          | cast j' =>
              rw [towerSiteEmbed_last, towerSiteEmbed_castSucc]
              change GradedTensorProduct.includeRight (Cl11KoszulTower n).grading
                    (CliffordAlgebra.evenOdd q11) x *
                  GradedTensorProduct.includeLeft (Cl11KoszulTower n).grading
                    (CliffordAlgebra.evenOdd q11) (towerSiteEmbed n j' y) +
                GradedTensorProduct.includeLeft (Cl11KoszulTower n).grading
                    (CliffordAlgebra.evenOdd q11) (towerSiteEmbed n j' y) *
                  GradedTensorProduct.includeRight (Cl11KoszulTower n).grading
                    (CliffordAlgebra.evenOdd q11) x = 0
              rw [add_comm]
              exact includeLeft_mul_includeRight_anticommute
                (towerSiteEmbed_mem_grade n j' 1 hy) hx
      | cast i' =>
          cases j using Fin.lastCases with
          | last =>
              rw [towerSiteEmbed_castSucc, towerSiteEmbed_last]
              change GradedTensorProduct.includeLeft (Cl11KoszulTower n).grading
                    (CliffordAlgebra.evenOdd q11) (towerSiteEmbed n i' x) *
                  GradedTensorProduct.includeRight (Cl11KoszulTower n).grading
                    (CliffordAlgebra.evenOdd q11) y +
                GradedTensorProduct.includeRight (Cl11KoszulTower n).grading
                    (CliffordAlgebra.evenOdd q11) y *
                  GradedTensorProduct.includeLeft (Cl11KoszulTower n).grading
                    (CliffordAlgebra.evenOdd q11) (towerSiteEmbed n i' x) = 0
              exact includeLeft_mul_includeRight_anticommute
                (towerSiteEmbed_mem_grade n i' 1 hx) hy
          | cast j' =>
              have hne : i' ≠ j' := fun h => hij (congrArg Fin.castSucc h)
              rw [towerSiteEmbed_castSucc, towerSiteEmbed_castSucc, ← map_mul, ← map_mul,
                ← map_add, towerSiteEmbed_distinct_anticomm n hne hx hy, map_zero]

theorem towerFermion_distinct_anticomm (n : ℕ) {i j : Fin n} (hij : i ≠ j) :
    towerFermionB n i * towerFermionBDag n j +
      towerFermionBDag n j * towerFermionB n i = 0 :=
  towerSiteEmbed_distinct_anticomm n hij cl11B_mem_odd cl11BDag_mem_odd

theorem towerFermionB_distinct_anticomm (n : ℕ) {i j : Fin n} (hij : i ≠ j) :
    towerFermionB n i * towerFermionB n j +
      towerFermionB n j * towerFermionB n i = 0 :=
  towerSiteEmbed_distinct_anticomm n hij cl11B_mem_odd cl11B_mem_odd

theorem towerFermionBDag_distinct_anticomm (n : ℕ) {i j : Fin n} (hij : i ≠ j) :
    towerFermionBDag n i * towerFermionBDag n j +
      towerFermionBDag n j * towerFermionBDag n i = 0 :=
  towerSiteEmbed_distinct_anticomm n hij cl11BDag_mem_odd cl11BDag_mem_odd

/-- Explicit `n = 2` odd-odd Koszul sign flip `-1` in `Cl(1,1) ᵍ⊗[ℝ] Cl(1,1)`. -/
theorem cl11_koszul_oddOdd_sign_flip :
    ((cl11B ᵍ⊗ₜ[ℝ] (1 : CliffordAlgebra q11) :
        CliffordAlgebra.evenOdd q11 ᵍ⊗[ℝ] CliffordAlgebra.evenOdd q11)) *
        ((1 : CliffordAlgebra q11) ᵍ⊗ₜ[ℝ] cl11BDag) =
      -(((1 : CliffordAlgebra q11) ᵍ⊗ₜ[ℝ] cl11BDag :
          CliffordAlgebra.evenOdd q11 ᵍ⊗[ℝ] CliffordAlgebra.evenOdd q11) *
        (cl11B ᵍ⊗ₜ[ℝ] (1 : CliffordAlgebra q11))) := by
  have h := includeLeft_mul_includeRight_anticommute (𝒜 := CliffordAlgebra.evenOdd q11)
    (ℬ := CliffordAlgebra.evenOdd q11) cl11B_mem_odd cl11BDag_mem_odd
  exact eq_neg_iff_add_eq_zero.mpr h

theorem cl11_koszul_oddOdd_noncomm_ne :
    ((cl11B ᵍ⊗ₜ[ℝ] (1 : CliffordAlgebra q11) :
        CliffordAlgebra.evenOdd q11 ᵍ⊗[ℝ] CliffordAlgebra.evenOdd q11)) *
        ((1 : CliffordAlgebra q11) ᵍ⊗ₜ[ℝ] cl11BDag) ≠
      ((1 : CliffordAlgebra q11) ᵍ⊗ₜ[ℝ] cl11BDag :
          CliffordAlgebra.evenOdd q11 ᵍ⊗[ℝ] CliffordAlgebra.evenOdd q11) *
        (cl11B ᵍ⊗ₜ[ℝ] (1 : CliffordAlgebra q11)) := by
  intro h
  have hEntry := congrArg
    (fun z => cl11StandardEquiv (cl11_koszulTensor_equiv_matrix2
      (CliffordAlgebra.evenOdd q11) z 1 0) 0 1) h
  rw [map_mul, map_mul] at hEntry
  have hL : cl11_koszulTensor_equiv_matrix2 (CliffordAlgebra.evenOdd q11)
      (cl11B ᵍ⊗ₜ[ℝ] 1) = head cl11B :=
    tensorMatrixEquiv_head (CliffordAlgebra.evenOdd q11) _ _ _ cl11B
  have hR : cl11_koszulTensor_equiv_matrix2 (CliffordAlgebra.evenOdd q11)
      ((1 : CliffordAlgebra q11) ᵍ⊗ₜ[ℝ] cl11BDag) =
      tail (parityAut (CliffordAlgebra.evenOdd q11)) cl11BDag := by
    change tensorToMatrix (CliffordAlgebra.evenOdd q11)
        (parityAut (CliffordAlgebra.evenOdd q11))
        (fun {a} ha => parityAut_even _ ha) (fun {a} ha => parityAut_odd _ ha)
        ((1 : CliffordAlgebra q11) ᵍ⊗ₜ[ℝ] cl11BDag) = _
    rw [tensorToMatrix_tmul, map_one, one_mul]
  rw [hL, hR] at hEntry
  simp only [Matrix.mul_apply, Fin.sum_univ_two, head_apply, tail_apply,
    cl11StandardEquiv_cl11B, parityAut_odd _ cl11BDag_mem_odd, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Algebra.algebraMap_eq_smul_one,
    one_smul, zero_smul] at hEntry
  simp [cl11StandardEquiv_cl11BDag] at hEntry
  norm_num at hEntry

theorem cl11_ungraded_tensor_commutes :
    (cl11B ⊗ₜ[ℝ] (1 : CliffordAlgebra q11)) *
        ((1 : CliffordAlgebra q11) ⊗ₜ[ℝ] cl11BDag) =
      ((1 : CliffordAlgebra q11) ⊗ₜ[ℝ] cl11BDag) *
        (cl11B ⊗ₜ[ℝ] (1 : CliffordAlgebra q11)) := by
  simp [Algebra.TensorProduct.tmul_mul_tmul]

private theorem isometryEquiv_mem_evenOdd {R M₁ M₂ : Type*} [CommRing R] [AddCommGroup M₁]
    [AddCommGroup M₂] [Module R M₁] [Module R M₂] {Q₁ : QuadraticForm R M₁}
    {Q₂ : QuadraticForm R M₂} (f : Q₁.IsometryEquiv Q₂) (i : ZMod 2)
    {x : CliffordAlgebra Q₁} (hx : x ∈ CliffordAlgebra.evenOdd Q₁ i) :
    CliffordAlgebra.equivOfIsometry f x ∈ CliffordAlgebra.evenOdd Q₂ i := by
  refine CliffordAlgebra.evenOdd_induction Q₁ i (fun v hv => ?_)
    (fun _ _ _ _ ih₁ ih₂ => by rw [map_add]; exact Submodule.add_mem _ ih₁ ih₂)
    (fun m₁ m₂ _ _ ih => by
      rw [map_mul, map_mul]
      change CliffordAlgebra.map f.toIsometry (CliffordAlgebra.ι Q₁ m₁) *
          CliffordAlgebra.map f.toIsometry (CliffordAlgebra.ι Q₁ m₂) *
          CliffordAlgebra.equivOfIsometry f _ ∈ CliffordAlgebra.evenOdd Q₂ i
      rw [CliffordAlgebra.map_apply_ι, CliffordAlgebra.map_apply_ι]
      have h0 : CliffordAlgebra.ι Q₂ (f m₁) * CliffordAlgebra.ι Q₂ (f m₂) ∈
          CliffordAlgebra.evenOdd Q₂ 0 :=
        CliffordAlgebra.ι_mul_ι_mem_evenOdd_zero Q₂ _ _
      simpa using SetLike.GradedMul.mul_mem h0 ih) x hx
  rcases zmod2_cases i with rfl | rfl
  · obtain ⟨r, rfl⟩ := Submodule.mem_one.mp hv
    rw [AlgEquiv.commutes]
    exact SetLike.algebraMap_mem_graded _ r
  · rw [ZMod.val_one, pow_one] at hv
    obtain ⟨m, rfl⟩ := hv
    change CliffordAlgebra.map f.toIsometry (CliffordAlgebra.ι Q₁ m) ∈ CliffordAlgebra.evenOdd Q₂ 1
    rw [CliffordAlgebra.map_apply_ι]
    exact CliffordAlgebra.ι_mem_evenOdd_one Q₂ _

private def clsplitZeroEquiv : InfoGeometry.CliffordTower.Clsplit 0 ≃ₐ[ℝ] ℝ :=
  AlgEquiv.ofAlgHom
    (CliffordAlgebra.lift (InfoGeometry.CliffordTower.Qsplit 0)
      ⟨0, fun v => by
        have hv : v = 0 := Subsingleton.elim v 0
        rw [hv, InfoGeometry.CliffordTower.Qsplit_zero_apply]
        simp⟩)
    (Algebra.ofId ℝ (InfoGeometry.CliffordTower.Clsplit 0))
    (by
      apply AlgHom.ext; intro r
      simp)
    (by
      apply CliffordAlgebra.hom_ext
      apply LinearMap.ext; intro v
      have hv : v = 0 := Subsingleton.elim v 0
      rw [hv, map_zero, map_zero])

private theorem clsplitZeroEquiv_mem_grade (i : ZMod 2)
    {x : InfoGeometry.CliffordTower.Clsplit 0}
    (hx : x ∈ CliffordAlgebra.evenOdd (InfoGeometry.CliffordTower.Qsplit 0) i) :
    clsplitZeroEquiv x ∈ trivialZ2Grading ℝ ℝ i := by
  rcases zmod2_cases i with rfl | rfl
  · exact (show clsplitZeroEquiv x ∈ (⊤ : Submodule ℝ ℝ) from trivial)
  · refine CliffordAlgebra.odd_induction (InfoGeometry.CliffordTower.Qsplit 0)
      (fun v => by
        have hv : v = 0 := Subsingleton.elim v 0
        rw [hv, map_zero, map_zero]
        exact Submodule.zero_mem _)
      (fun _ _ _ _ ih₁ ih₂ => by rw [map_add]; exact Submodule.add_mem _ ih₁ ih₂)
      (fun m₁ _ _ _ _ => by
        have hm₁ : m₁ = 0 := Subsingleton.elim m₁ 0
        rw [hm₁, map_zero, zero_mul, zero_mul, map_zero]
        exact Submodule.zero_mem _) x hx

private theorem clsplitZeroEquiv_symm_mem_grade (i : ZMod 2)
    {r : ℝ} (hr : r ∈ trivialZ2Grading ℝ ℝ i) :
    clsplitZeroEquiv.symm r ∈ CliffordAlgebra.evenOdd (InfoGeometry.CliffordTower.Qsplit 0) i := by
  rcases zmod2_cases i with rfl | rfl
  · change algebraMap ℝ _ r ∈ CliffordAlgebra.evenOdd _ 0
    exact SetLike.algebraMap_mem_graded _ r
  · have hr0 : r = 0 := by simpa [trivialZ2Grading, zmod2_one_ne_zero] using hr
    subst hr0
    simp

private theorem isometry_map_mem_evenOdd {M₁ M₂ : Type*} [AddCommGroup M₁] [AddCommGroup M₂]
    [Module ℝ M₁] [Module ℝ M₂] {Q₁ : QuadraticForm ℝ M₁} {Q₂ : QuadraticForm ℝ M₂}
    (f : Q₁ →qᵢ Q₂) (d : ZMod 2) {u : CliffordAlgebra Q₁}
    (hu : u ∈ CliffordAlgebra.evenOdd Q₁ d) :
    CliffordAlgebra.map f u ∈ CliffordAlgebra.evenOdd Q₂ d := by
  refine CliffordAlgebra.evenOdd_induction Q₁ d (fun v hv => ?_)
    (fun _ _ _ _ ih₁ ih₂ => by rw [map_add]; exact Submodule.add_mem _ ih₁ ih₂)
    (fun m₁ m₂ _ _ ih_u => by
      rw [map_mul, map_mul, CliffordAlgebra.map_apply_ι, CliffordAlgebra.map_apply_ι]
      simpa using SetLike.GradedMul.mul_mem
        (CliffordAlgebra.ι_mul_ι_mem_evenOdd_zero Q₂ _ _) ih_u) u hu
  rcases zmod2_cases d with rfl | rfl
  · obtain ⟨r, rfl⟩ := Submodule.mem_one.mp hv
    rw [AlgHom.commutes]
    exact SetLike.algebraMap_mem_graded _ r
  · rw [ZMod.val_one, pow_one] at hv
    obtain ⟨m, rfl⟩ := hv
    rw [CliffordAlgebra.map_apply_ι]
    exact CliffordAlgebra.ι_mem_evenOdd_one Q₂ _

private theorem q11ToSplitClifford_mem_grade (i : ZMod 2) {x : CliffordAlgebra q11}
    (hx : x ∈ CliffordAlgebra.evenOdd q11 i) :
    q11ToSplitClifford x ∈ CliffordAlgebra.evenOdd Clifford.splitQ11 i :=
  isometryEquiv_mem_evenOdd q11ToSplitIsometry i hx

private theorem q11ToSplitClifford_symm_mem_grade (i : ZMod 2)
    {x : CliffordAlgebra Clifford.splitQ11}
    (hx : x ∈ CliffordAlgebra.evenOdd Clifford.splitQ11 i) :
    q11ToSplitClifford.symm x ∈ CliffordAlgebra.evenOdd q11 i :=
  isometryEquiv_mem_evenOdd q11ToSplitIsometry.symm i hx

private theorem q11ToSplitClifford_symm_symm_mem_grade (i : ZMod 2) {x : CliffordAlgebra q11}
    (hx : x ∈ CliffordAlgebra.evenOdd q11 i) :
    q11ToSplitClifford.symm.symm x ∈ CliffordAlgebra.evenOdd Clifford.splitQ11 i :=
  isometryEquiv_mem_evenOdd q11ToSplitIsometry i hx

private theorem clsplit_succ_ι_mem (n : ℕ)
    (e : InfoGeometry.CliffordTower.Clsplit n ≃ₐ[ℝ] (Cl11KoszulTower n).Carrier)
    (he_fwd : ∀ (i : ZMod 2) {x : InfoGeometry.CliffordTower.Clsplit n},
      x ∈ CliffordAlgebra.evenOdd (InfoGeometry.CliffordTower.Qsplit n) i →
      e x ∈ (Cl11KoszulTower n).grading i)
    (he_symm : ∀ (i : ZMod 2) {y : (Cl11KoszulTower n).Carrier},
      y ∈ (Cl11KoszulTower n).grading i →
      e.symm y ∈ CliffordAlgebra.evenOdd (InfoGeometry.CliffordTower.Qsplit n) i)
    (m : InfoGeometry.CliffordTower.SplitSpace (n + 1)) :
    let eSplit := InfoGeometry.CliffordTower.clsplit_succ_equiv n
    let eSwap := GradedTensorProduct.comm
      (CliffordAlgebra.evenOdd InfoGeometry.CliffordTower.Q11)
      (CliffordAlgebra.evenOdd (InfoGeometry.CliffordTower.Qsplit n))
    let eCongr := gradedTensorCongr e q11ToSplitClifford.symm
      he_fwd q11ToSplitClifford_symm_mem_grade he_symm q11ToSplitClifford_symm_symm_mem_grade
    eCongr (eSwap (eSplit (CliffordAlgebra.ι _ m))) ∈
      (Cl11KoszulTower (n + 1)).grading 1 := by
  intro eSplit eSwap eCongr
  rcases m with ⟨v₁, v₂⟩
  have he1 : eSplit (CliffordAlgebra.ι _ (v₁, v₂)) =
      CliffordAlgebra.ι _ v₁ ᵍ⊗ₜ[ℝ] 1 + 1 ᵍ⊗ₜ[ℝ] CliffordAlgebra.ι _ v₂ :=
    CliffordAlgebra.ofProd_ι_mk _ _ v₁ v₂
  rw [he1, map_add, map_add]
  refine Submodule.add_mem _ ?_ ?_
  · have h1 : eSwap (CliffordAlgebra.ι _ v₁ ᵍ⊗ₜ[ℝ] (1 : InfoGeometry.CliffordTower.Clsplit n)) =
        (1 : InfoGeometry.CliffordTower.Clsplit n) ᵍ⊗ₜ[ℝ] CliffordAlgebra.ι _ v₁ :=
      AlgHom.congr_fun (comm_comp_includeLeft _ _) (CliffordAlgebra.ι _ v₁)
    rw [h1]
    change eCongr ((1 : InfoGeometry.CliffordTower.Clsplit n) ᵍ⊗ₜ[ℝ] CliffordAlgebra.ι _ v₁) ∈
      totalGrading (Cl11KoszulTower n).grading (CliffordAlgebra.evenOdd q11) 1
    dsimp only [eCongr]
    rw [gradedTensorCongr_tmul, map_one]
    exact tmul_mem_totalGrading SetLike.GradedOne.one_mem
      (q11ToSplitClifford_symm_mem_grade 1 (CliffordAlgebra.ι_mem_evenOdd_one _ _))
      (zero_add 1)
  · have h2 : eSwap ((1 : CliffordAlgebra InfoGeometry.CliffordTower.Q11) ᵍ⊗ₜ[ℝ]
          CliffordAlgebra.ι _ v₂) =
        CliffordAlgebra.ι _ v₂ ᵍ⊗ₜ[ℝ] (1 : CliffordAlgebra InfoGeometry.CliffordTower.Q11) :=
      AlgHom.congr_fun (comm_comp_includeRight _ _) (CliffordAlgebra.ι _ v₂)
    rw [h2]
    change eCongr (CliffordAlgebra.ι _ v₂ ᵍ⊗ₜ[ℝ] (1 : CliffordAlgebra InfoGeometry.CliffordTower.Q11)) ∈
      totalGrading (Cl11KoszulTower n).grading (CliffordAlgebra.evenOdd q11) 1
    dsimp only [eCongr]
    rw [gradedTensorCongr_tmul, map_one]
    exact tmul_mem_totalGrading
      (he_fwd 1 (CliffordAlgebra.ι_mem_evenOdd_one _ _))
      SetLike.GradedOne.one_mem (add_zero 1)

/-- Auxiliary induction proving both the algebra equivalence `Clsplit n ≃ₐ[ℝ] (Cl11KoszulTower n).Carrier`
and its compatibility with the `ZMod 2` gradings. -/
private def towerEquivClsplitAux :
    (n : ℕ) →
      Σ (e : InfoGeometry.CliffordTower.Clsplit n ≃ₐ[ℝ] (Cl11KoszulTower n).Carrier),
        (_ : ∀ (i : ZMod 2) {x : InfoGeometry.CliffordTower.Clsplit n},
          x ∈ CliffordAlgebra.evenOdd (InfoGeometry.CliffordTower.Qsplit n) i →
          e x ∈ (Cl11KoszulTower n).grading i) ×'
        (∀ (i : ZMod 2) {y : (Cl11KoszulTower n).Carrier},
          y ∈ (Cl11KoszulTower n).grading i →
          e.symm y ∈ CliffordAlgebra.evenOdd (InfoGeometry.CliffordTower.Qsplit n) i)
  | 0 => ⟨clsplitZeroEquiv, ⟨clsplitZeroEquiv_mem_grade, clsplitZeroEquiv_symm_mem_grade⟩⟩
  | n + 1 =>
      let ih := towerEquivClsplitAux n
      let eSplit := InfoGeometry.CliffordTower.clsplit_succ_equiv n
      let eSwap := GradedTensorProduct.comm
        (CliffordAlgebra.evenOdd InfoGeometry.CliffordTower.Q11)
        (CliffordAlgebra.evenOdd (InfoGeometry.CliffordTower.Qsplit n))
      let eCongr := gradedTensorCongr ih.1 q11ToSplitClifford.symm
        (fun i _ hx => ih.2.1 i hx) q11ToSplitClifford_symm_mem_grade
        (fun i _ hy => ih.2.2 i hy) q11ToSplitClifford_symm_symm_mem_grade
      let eTotal : InfoGeometry.CliffordTower.Clsplit (n + 1) ≃ₐ[ℝ]
          (Cl11KoszulTower (n + 1)).Carrier :=
        eSplit.trans (eSwap.trans eCongr)
      have he_mem : ∀ (i : ZMod 2) {x : InfoGeometry.CliffordTower.Clsplit (n + 1)},
          x ∈ CliffordAlgebra.evenOdd (InfoGeometry.CliffordTower.Qsplit (n + 1)) i →
          eTotal x ∈ (Cl11KoszulTower (n + 1)).grading i := by
        intro i x hx
        have him : ∀ m : InfoGeometry.CliffordTower.SplitSpace (n + 1),
            eTotal (CliffordAlgebra.ι _ m) ∈ (Cl11KoszulTower (n + 1)).grading 1 :=
          fun m => clsplit_succ_ι_mem n ih.1 (fun j _ hu => ih.2.1 j hu)
            (fun j _ hu => ih.2.2 j hu) m
        refine CliffordAlgebra.evenOdd_induction (InfoGeometry.CliffordTower.Qsplit (n + 1)) i
          (fun v hv => ?_)
          (fun _ _ _ _ ih₁ ih₂ => by rw [map_add]; exact Submodule.add_mem _ ih₁ ih₂)
          (fun m₁ m₂ _ _ ih_x => ?_) x hx
        · rcases zmod2_cases i with rfl | rfl
          · obtain ⟨r, rfl⟩ := Submodule.mem_one.mp hv
            rw [AlgEquiv.commutes]
            exact SetLike.algebraMap_mem_graded _ r
          · rw [ZMod.val_one, pow_one] at hv
            obtain ⟨m, rfl⟩ := hv
            exact him m
        · rw [map_mul, map_mul]
          have h0 : eTotal (CliffordAlgebra.ι _ m₁) * eTotal (CliffordAlgebra.ι _ m₂) ∈
              (Cl11KoszulTower (n + 1)).grading 0 := by
            rw [← zmod2_one_add_one]
            exact SetLike.GradedMul.mul_mem (him m₁) (him m₂)
          rw [← zero_add i]
          exact SetLike.GradedMul.mul_mem h0 ih_x
      have he_symm_mem : ∀ (i : ZMod 2) {y : (Cl11KoszulTower (n + 1)).Carrier},
          y ∈ (Cl11KoszulTower (n + 1)).grading i →
          eTotal.symm y ∈ CliffordAlgebra.evenOdd (InfoGeometry.CliffordTower.Qsplit (n + 1)) i := by
        intro i y hy
        change y ∈ totalGrading (Cl11KoszulTower n).grading (CliffordAlgebra.evenOdd q11) i at hy
        induction hy using Submodule.span_induction with
        | zero => rw [map_zero]; exact Submodule.zero_mem _
        | add _ _ _ _ ih₁ ih₂ => rw [map_add]; exact Submodule.add_mem _ ih₁ ih₂
        | smul r _ _ ih => rw [map_smul]; exact Submodule.smul_mem _ r ih
        | mem w hw =>
            rcases hw with ⟨i₁, i₂, rfl, a, ha, b, hb, rfl⟩
            have ha' : ih.1.symm a ∈
                CliffordAlgebra.evenOdd (InfoGeometry.CliffordTower.Qsplit n) i₁ :=
              ih.2.2 i₁ ha
            have hb' : q11ToSplitClifford b ∈
                CliffordAlgebra.evenOdd InfoGeometry.CliffordTower.Q11 i₂ :=
              q11ToSplitClifford_mem_grade i₂ hb
            have heCongr_symm : eCongr.symm (a ᵍ⊗ₜ[ℝ] b) =
                ih.1.symm a ᵍ⊗ₜ[ℝ] q11ToSplitClifford b := by
              rw [AlgEquiv.symm_apply_eq]
              dsimp only [eCongr]
              rw [gradedTensorCongr_tmul, AlgEquiv.apply_symm_apply, AlgEquiv.symm_apply_apply]
            have heTotal_symm :
                ∀ z : (Cl11KoszulTower (n + 1)).Carrier,
                  eTotal.symm z = eSplit.symm (eSwap.symm (eCongr.symm z)) := by
              intro z
              apply (AlgEquiv.symm_apply_eq eTotal).mpr
              dsimp only [eTotal]
              erw [AlgEquiv.trans_apply, AlgEquiv.trans_apply,
                AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
            erw [heTotal_symm]
            rw [heCongr_symm, add_comm i₁ i₂, comm_symm_eq,
              GradedTensorProduct.comm_coe_tmul_coe _ _ ⟨ih.1.symm a, ha'⟩
                ⟨q11ToSplitClifford b, hb'⟩,
              unitsNegOne_uzpow_smul (R := ℝ), map_smul]
            refine Submodule.smul_mem _ _ ?_
            have h_toProd : eSplit.symm ((q11ToSplitClifford b) ᵍ⊗ₜ[ℝ] (ih.1.symm a)) =
                CliffordAlgebra.map
                    (QuadraticMap.Isometry.inl InfoGeometry.CliffordTower.Q11
                      (InfoGeometry.CliffordTower.Qsplit n)) (q11ToSplitClifford b) *
                  CliffordAlgebra.map
                    (QuadraticMap.Isometry.inr InfoGeometry.CliffordTower.Q11
                      (InfoGeometry.CliffordTower.Qsplit n)) (ih.1.symm a) := rfl
            rw [h_toProd]
            change CliffordAlgebra.map
                  (QuadraticMap.Isometry.inl InfoGeometry.CliffordTower.Q11
                    (InfoGeometry.CliffordTower.Qsplit n)) (q11ToSplitClifford b) *
                CliffordAlgebra.map
                  (QuadraticMap.Isometry.inr InfoGeometry.CliffordTower.Q11
                    (InfoGeometry.CliffordTower.Qsplit n)) (ih.1.symm a) ∈
              CliffordAlgebra.evenOdd
                (InfoGeometry.CliffordTower.Q11.prod (InfoGeometry.CliffordTower.Qsplit n))
                (i₂ + i₁)
            exact SetLike.GradedMul.mul_mem
              (isometry_map_mem_evenOdd
                (QuadraticMap.Isometry.inl InfoGeometry.CliffordTower.Q11
                  (InfoGeometry.CliffordTower.Qsplit n)) i₂ hb')
              (isometry_map_mem_evenOdd
                (QuadraticMap.Isometry.inr InfoGeometry.CliffordTower.Q11
                  (InfoGeometry.CliffordTower.Qsplit n)) i₁ ha')
      ⟨eTotal, ⟨he_mem, he_symm_mem⟩⟩

/-- Algebra equivalence connecting `CliffordTower.Clsplit n` with `(Cl11KoszulTower n).Carrier`. -/
def towerEquivClsplit (n : ℕ) :
    InfoGeometry.CliffordTower.Clsplit n ≃ₐ[ℝ] (Cl11KoszulTower n).Carrier :=
  (towerEquivClsplitAux n).1

/-! ### 4 × 4 Koszul Matrix Bridge to `FiniteSuperTensorKoszul.oddOddKoszulTensorMatrix` -/

/-- Involutive parity algebra automorphism `M ↦ parityBlock * M * parityBlock` on `M₂(R)`. -/
def matrixParityAlgEquiv (R : Type*) [CommRing R] :
    Matrix (Fin 2) (Fin 2) R ≃ₐ[R] Matrix (Fin 2) (Fin 2) R where
  toFun M := parityBlock * M * parityBlock
  invFun M := parityBlock * M * parityBlock
  left_inv M := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [parityBlock, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
  right_inv M := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [parityBlock, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
  map_mul' M N := by
    have hpp : (parityBlock : Matrix (Fin 2) (Fin 2) R) * parityBlock = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [parityBlock, Matrix.mul_apply, Fin.sum_univ_two]
    calc
      parityBlock * (M * N) * parityBlock =
          parityBlock * M * (parityBlock * parityBlock) * N * parityBlock := by
        rw [hpp, mul_one]; noncomm_ring
      _ = (parityBlock * M * parityBlock) * (parityBlock * N * parityBlock) := by
        noncomm_ring
  map_add' M N := by simp [mul_add, add_mul]
  commutes' r := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [parityBlock, Algebra.algebraMap_eq_smul_one, Matrix.mul_apply, Fin.sum_univ_two]

theorem matrixParityAlgEquiv_involutive (R : Type*) [CommRing R] :
    Function.Involutive (matrixParityAlgEquiv R) :=
  (matrixParityAlgEquiv R).left_inv

/-- `ZMod 2` grading on `Matrix (Fin 2) (Fin 2) R` (`0` = diagonal `evenBlock`, `1` = off-diagonal
`oddBlock`). -/
def matrixSuperGrading (R : Type*) [CommRing R] :
    ZMod 2 → Submodule R (Matrix (Fin 2) (Fin 2) R) :=
  involutionGrading (matrixParityAlgEquiv R)

instance instGradedAlgebraMatrixSuperGrading (R : Type*) [CommRing R] [Invertible (2 : R)] :
    GradedAlgebra (matrixSuperGrading R) :=
  instGradedAlgebraInvolutionGrading (matrixParityAlgEquiv R)
    (matrixParityAlgEquiv_involutive R)

theorem oddBlock_mem_matrixSuperGrading_odd {R : Type*} [CommRing R] (b c : R) :
    oddBlock b c ∈ matrixSuperGrading R 1 := by
  change parityBlock * oddBlock b c * parityBlock = -oddBlock b c
  exact parityBlock_mul_oddBlock_mul_parityBlock b c

theorem evenBlock_mem_matrixSuperGrading_even {R : Type*} [CommRing R] (a d : R) :
    evenBlock a d ∈ matrixSuperGrading R 0 := by
  change parityBlock * evenBlock a d * parityBlock = evenBlock a d
  exact parityBlock_mul_evenBlock_mul_parityBlock a d

/-- Explicit `M₂(R)` noncommutativity witness: `evenBlock 1 0 * oddBlock 1 0 ≠ oddBlock 1 0 * evenBlock 1 0`
over any nontrivial commutative ring `R`. -/
theorem matrix2_evenBlock_oddBlock_noncomm {R : Type*} [CommRing R] [Nontrivial R] :
    ∃ A B : Matrix (Fin 2) (Fin 2) R, A * B ≠ B * A := by
  refine ⟨evenBlock 1 0, oddBlock 1 0, fun h => ?_⟩
  have h01 := congrFun (congrFun h 0) 1
  simp [evenBlock, oddBlock, Matrix.mul_apply, Fin.sum_univ_two] at h01

/-- Explicit `M₂(Cl(1,1))` noncommutativity witness for `Matrix (Fin 2) (Fin 2) (CliffordAlgebra q11)`. -/
theorem matrix2_cl11_evenBlock_oddBlock_noncomm :
    ∃ A B : Matrix (Fin 2) (Fin 2) (CliffordAlgebra q11), A * B ≠ B * A := by
  refine ⟨evenBlock 1 0, oddBlock 1 0, fun h => ?_⟩
  have h01 := congrFun (congrFun h 0) 1
  simp only [evenBlock, oddBlock, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero, mul_one] at h01
  have hmat := congrArg (fun z => cl11StandardEquiv z 0 0) h01
  simp at hmat

/-- Reindexing equivalence `Fin 4 ≃ Fin 2 × Fin 2` matching the `(00, 11, 01, 10)` basis order
of `FiniteSuperTensorKoszul.oddOddKoszulTensorMatrix`. -/
def koszul4x4Equiv : Fin 4 ≃ Fin 2 × Fin 2 where
  toFun
    | 0 => (0, 0)
    | 1 => (1, 1)
    | 2 => (0, 1)
    | 3 => (1, 0)
  invFun
    | (0, 0) => 0
    | (1, 1) => 1
    | (0, 1) => 2
    | (1, 0) => 3
  left_inv i := by fin_cases i <;> rfl
  right_inv p := by rcases p with ⟨i, j⟩; fin_cases i <;> fin_cases j <;> rfl

private theorem matrixParity_sq (R : Type*) [CommRing R] :
    (parityBlock : Matrix (Fin 2) (Fin 2) R) * parityBlock = 1 := by
  ext r s; fin_cases r <;> fin_cases s <;>
    simp [parityBlock, Matrix.mul_apply, Fin.sum_univ_two]

private theorem matrixParity_mul_even_comm {R : Type*} [CommRing R]
    {M : Matrix (Fin 2) (Fin 2) R} (hM : parityBlock * M * parityBlock = M) :
    M * parityBlock = parityBlock * M := by
  calc
    M * parityBlock = (parityBlock * M * parityBlock) * parityBlock := by rw [hM]
    _ = parityBlock * M * (parityBlock * parityBlock) := by noncomm_ring
    _ = parityBlock * M := by rw [matrixParity_sq R, mul_one]

private theorem matrixParity_mul_odd_anti {R : Type*} [CommRing R]
    {M : Matrix (Fin 2) (Fin 2) R} (hM : parityBlock * M * parityBlock = -M) :
    M * parityBlock = -(parityBlock * M) := by
  calc
    M * parityBlock = -(parityBlock * M * parityBlock) * parityBlock := by rw [hM, neg_neg]
    _ = -(parityBlock * M * (parityBlock * parityBlock)) := by noncomm_ring
    _ = -(parityBlock * M) := by rw [matrixParity_sq R, mul_one]

private noncomputable def matrixKoszul4x4LeftRep (R : Type*) [CommRing R] :
    Matrix (Fin 2) (Fin 2) R →ₐ[R] Matrix (Fin 4) (Fin 4) R :=
  let reidx : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R ≃ₐ[R] Matrix (Fin 4) (Fin 4) R :=
    Matrix.reindexAlgEquiv R R koszul4x4Equiv.symm
  { toFun := fun M => reidx (M ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) R))
    map_one' := by rw [Matrix.one_kronecker_one, map_one]
    map_mul' := fun M₁ M₂ => by rw [← map_mul, ← Matrix.mul_kronecker_mul, one_mul]
    map_zero' := by simp
    map_add' := fun M₁ M₂ => by rw [Matrix.add_kronecker, map_add]
    commutes' := fun r => by
      have h : algebraMap R (Matrix (Fin 2) (Fin 2) R) r = r • 1 :=
        Algebra.algebraMap_eq_smul_one r
      rw [h, Matrix.smul_kronecker, Matrix.one_kronecker_one, map_smul, map_one,
        Algebra.algebraMap_eq_smul_one] }

private noncomputable def matrixKoszul4x4RightToKronecker (R : Type*) [CommRing R]
    [Invertible (2 : R)] :
    Matrix (Fin 2) (Fin 2) R →ₗ[R] Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R where
  toFun N :=
    (1 : Matrix (Fin 2) (Fin 2) R) ⊗ₖ (⅟(2 : R) • (N + matrixParityAlgEquiv R N)) +
      (parityBlock : Matrix (Fin 2) (Fin 2) R) ⊗ₖ
        (⅟(2 : R) • (N - matrixParityAlgEquiv R N))
  map_add' N₁ N₂ := by
    ext p q
    simp [Matrix.kroneckerMap_apply, smul_add]
    ring
  map_smul' r N := by
    ext p q
    simp [Matrix.kroneckerMap_apply]
    ring

private theorem matrixKoszul4x4RightToKronecker_even {R : Type*} [CommRing R] [Invertible (2 : R)]
    {M : Matrix (Fin 2) (Fin 2) R} (hM : M ∈ matrixSuperGrading R 0) :
    matrixKoszul4x4RightToKronecker R M = 1 ⊗ₖ M := by
  have hσ : matrixParityAlgEquiv R M = M := hM
  change 1 ⊗ₖ (⅟(2 : R) • (M + matrixParityAlgEquiv R M)) +
    parityBlock ⊗ₖ (⅟(2 : R) • (M - matrixParityAlgEquiv R M)) = 1 ⊗ₖ M
  rw [hσ, sub_self, smul_zero, Matrix.kronecker_zero, add_zero, ← two_smul R M,
    smul_smul, invOf_mul_self, one_smul]

private theorem matrixKoszul4x4RightToKronecker_odd {R : Type*} [CommRing R] [Invertible (2 : R)]
    {M : Matrix (Fin 2) (Fin 2) R} (hM : M ∈ matrixSuperGrading R 1) :
    matrixKoszul4x4RightToKronecker R M = parityBlock ⊗ₖ M := by
  have hσ : matrixParityAlgEquiv R M = -M := hM
  change 1 ⊗ₖ (⅟(2 : R) • (M + matrixParityAlgEquiv R M)) +
    parityBlock ⊗ₖ (⅟(2 : R) • (M - matrixParityAlgEquiv R M)) = parityBlock ⊗ₖ M
  rw [hσ, add_neg_cancel, smul_zero, Matrix.kronecker_zero, zero_add, sub_neg_eq_add,
    ← two_smul R M, smul_smul, invOf_mul_self, one_smul]

private noncomputable def matrixKoszul4x4RightRep (R : Type*) [CommRing R] [Invertible (2 : R)] :
    Matrix (Fin 2) (Fin 2) R →ₐ[R] Matrix (Fin 4) (Fin 4) R :=
  let reidx : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R ≃ₐ[R] Matrix (Fin 4) (Fin 4) R :=
    Matrix.reindexAlgEquiv R R koszul4x4Equiv.symm
  AlgHom.ofLinearMap (reidx.toLinearMap.comp (matrixKoszul4x4RightToKronecker R))
    (by
      change reidx (matrixKoszul4x4RightToKronecker R 1) = 1
      rw [matrixKoszul4x4RightToKronecker_even SetLike.GradedOne.one_mem,
        Matrix.one_kronecker_one, map_one])
    (fun N₁ N₂ => by
      change reidx (matrixKoszul4x4RightToKronecker R (N₁ * N₂)) =
        reidx (matrixKoszul4x4RightToKronecker R N₁) *
          reidx (matrixKoszul4x4RightToKronecker R N₂)
      rw [← map_mul]
      congr 1
      induction N₁ using DirectSum.Decomposition.inductionOn (matrixSuperGrading R) with
      | zero => simp
      | homogeneous M₁ =>
          rename_i i
          induction N₂ using DirectSum.Decomposition.inductionOn (matrixSuperGrading R) with
          | zero => simp
          | homogeneous M₂ =>
              rename_i j
              rcases zmod2_cases i with rfl | rfl <;> rcases zmod2_cases j with rfl | rfl
              · rw [matrixKoszul4x4RightToKronecker_even (SetLike.GradedMul.mul_mem M₁.2 M₂.2),
                  matrixKoszul4x4RightToKronecker_even M₁.2,
                  matrixKoszul4x4RightToKronecker_even M₂.2,
                  ← Matrix.mul_kronecker_mul, one_mul]
              · have h12 : (M₁ : Matrix (Fin 2) (Fin 2) R) * M₂ ∈ matrixSuperGrading R 1 := by
                  simpa using SetLike.GradedMul.mul_mem M₁.2 M₂.2
                rw [matrixKoszul4x4RightToKronecker_odd h12,
                  matrixKoszul4x4RightToKronecker_even M₁.2,
                  matrixKoszul4x4RightToKronecker_odd M₂.2,
                  ← Matrix.mul_kronecker_mul, one_mul]
              · have h12 : (M₁ : Matrix (Fin 2) (Fin 2) R) * M₂ ∈ matrixSuperGrading R 1 := by
                  simpa using SetLike.GradedMul.mul_mem M₁.2 M₂.2
                rw [matrixKoszul4x4RightToKronecker_odd h12,
                  matrixKoszul4x4RightToKronecker_odd M₁.2,
                  matrixKoszul4x4RightToKronecker_even M₂.2,
                  ← Matrix.mul_kronecker_mul, mul_one]
              · have h12 : (M₁ : Matrix (Fin 2) (Fin 2) R) * M₂ ∈ matrixSuperGrading R 0 := by
                  simpa [zmod2_one_add_one] using SetLike.GradedMul.mul_mem M₁.2 M₂.2
                rw [matrixKoszul4x4RightToKronecker_even h12,
                  matrixKoszul4x4RightToKronecker_odd M₁.2,
                  matrixKoszul4x4RightToKronecker_odd M₂.2,
                  ← Matrix.mul_kronecker_mul, matrixParity_sq R]
          | add a b ha hb => simp only [mul_add, map_add, ha, hb]
      | add a b ha hb => simp only [add_mul, map_add, ha, hb])

private theorem matrixKoszul4x4_supercomm {R : Type*} [CommRing R] [Invertible (2 : R)]
    (i j : ZMod 2) (M : matrixSuperGrading R i) (N : matrixSuperGrading R j) :
    matrixKoszul4x4LeftRep R M * matrixKoszul4x4RightRep R N =
      (-1 : ℤˣ) ^ (j * i) • (matrixKoszul4x4RightRep R N * matrixKoszul4x4LeftRep R M) := by
  let reidx : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R ≃ₐ[R] Matrix (Fin 4) (Fin 4) R :=
    Matrix.reindexAlgEquiv R R koszul4x4Equiv.symm
  have hL : ∀ K : Matrix (Fin 2) (Fin 2) R,
      matrixKoszul4x4LeftRep R K = reidx (K ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) R)) := fun _ => rfl
  have hRep_even : ∀ {K : Matrix (Fin 2) (Fin 2) R}, K ∈ matrixSuperGrading R 0 →
      matrixKoszul4x4RightRep R K = reidx (1 ⊗ₖ K) := fun {K} hK => by
    change reidx (matrixKoszul4x4RightToKronecker R K) = reidx (1 ⊗ₖ K)
    rw [matrixKoszul4x4RightToKronecker_even hK]
  have hRep_odd : ∀ {K : Matrix (Fin 2) (Fin 2) R}, K ∈ matrixSuperGrading R 1 →
      matrixKoszul4x4RightRep R K = reidx (parityBlock ⊗ₖ K) := fun {K} hK => by
    change reidx (matrixKoszul4x4RightToKronecker R K) = reidx (parityBlock ⊗ₖ K)
    rw [matrixKoszul4x4RightToKronecker_odd hK]
  rcases zmod2_cases i with rfl | rfl <;> rcases zmod2_cases j with rfl | rfl
  · simp only [mul_zero, uzpow_zero, one_smul]
    rw [hL M, hRep_even N.2, ← map_mul, ← map_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, mul_one, one_mul, one_mul, mul_one]
  · simp only [mul_zero, uzpow_zero, one_smul]
    rw [hL M, hRep_odd N.2, ← map_mul, ← map_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, one_mul, mul_one, matrixParity_mul_even_comm M.2]
  · simp only [zero_mul, uzpow_zero, one_smul]
    rw [hL M, hRep_even N.2, ← map_mul, ← map_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, mul_one, one_mul, one_mul, mul_one]
  · simp only [mul_one, uzpow_one, Units.neg_smul, one_smul]
    have hneg_kron : ∀ (A B : Matrix (Fin 2) (Fin 2) R), (-A) ⊗ₖ B = -(A ⊗ₖ B) := by
      intro A B; ext p q; simp [Matrix.kroneckerMap_apply]
    rw [hL M, hRep_odd N.2, ← map_mul, ← map_mul, ← map_neg, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, one_mul, mul_one, matrixParity_mul_odd_anti M.2,
      hneg_kron]

/-- Faithful `4 × 4` Koszul super-representation
`(matrixSuperGrading R ᵍ⊗[R] matrixSuperGrading R) →ₐ[R] Matrix (Fin 4) (Fin 4) R`
in the `(00, 11, 01, 10)` basis. -/
def matrixKoszul4x4Rep (R : Type*) [CommRing R] [Invertible (2 : R)] :
    (matrixSuperGrading R ᵍ⊗[R] matrixSuperGrading R) →ₐ[R] Matrix (Fin 4) (Fin 4) R :=
  GradedTensorProduct.lift (matrixSuperGrading R) (matrixSuperGrading R)
    (matrixKoszul4x4LeftRep R) (matrixKoszul4x4RightRep R)
    (matrixKoszul4x4_supercomm (R := R))

/-- Exact `4 × 4` Koszul matrix bridge: the `matrixKoszul4x4Rep` image of two odd `1|1` blocks
`(oddBlock a b ᵍ⊗ₜ 1) * (1 ᵍ⊗ₜ oddBlock c d)` equals `FiniteSuperTensorKoszul.oddOddKoszulTensorMatrix a b c d`. -/
theorem oddOddKoszulTensorMatrix_eq_graded_block_action (R : Type*) [CommRing R] [Invertible (2 : R)]
    (a b c d : R) :
    matrixKoszul4x4Rep R ((oddBlock a b ᵍ⊗ₜ[R] (1 : Matrix (Fin 2) (Fin 2) R)) *
        ((1 : Matrix (Fin 2) (Fin 2) R) ᵍ⊗ₜ[R] oddBlock c d)) =
      oddOddKoszulTensorMatrix a b c d := by
  rw [GradedTensorProduct.tmul_one_mul_one_tmul]
  change (Matrix.reindexAlgEquiv R R koszul4x4Equiv.symm)
      ((oddBlock a b ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) R))) *
    (Matrix.reindexAlgEquiv R R koszul4x4Equiv.symm)
      ((1 : Matrix (Fin 2) (Fin 2) R) ⊗ₖ
        (⅟(2 : R) • (oddBlock c d + matrixParityAlgEquiv R (oddBlock c d))) +
        parityBlock ⊗ₖ (⅟(2 : R) • (oddBlock c d - matrixParityAlgEquiv R (oddBlock c d)))) =
    oddOddKoszulTensorMatrix a b c d
  have hodd : matrixParityAlgEquiv R (oddBlock c d) = -oddBlock c d :=
    parityBlock_mul_oddBlock_mul_parityBlock c d
  rw [hodd, add_neg_cancel, smul_zero, Matrix.kronecker_zero, zero_add, sub_neg_eq_add,
    ← two_smul R (oddBlock c d), smul_smul, invOf_mul_self, one_smul,
    ← map_mul, ← Matrix.mul_kronecker_mul, one_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [koszul4x4Equiv, oddBlock, parityBlock, oddOddKoszulTensorMatrix]

end Cl11TowerAndFiniteBridge

end InfoGeometry.Algebra.Z2GradedKoszulTensor
