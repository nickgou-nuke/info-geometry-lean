/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.MatrixPeirceZorn.MatrixGeometry
import InfoGeometry.Core.PeirceMatrixPerfectPairing
import InfoGeometry.Canonical.LieJordanMatrixGeometry
import InfoGeometry.ModularForms.OperatorSiegelModularForms
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-!
# Nondegenerate trace geometry on the actual idempotent tangent

The carrier is the existing `MatrixGeometry.tangentSpace p`: the full complex
matrix solutions of `p * x + x * p = x`. The trace form is the restriction of
the existing ambient `LieJordanMatrixGeometry.traceBilinear`. The two chiral
submodules are pullbacks of the existing opposite Peirce corner ranges.

For `p * p = p`, the restricted commutator `K x = p * x - x * p` is an
involution, and is also left multiplication by `2 * p - 1`. The symmetric
trace form and its left-`K` alternating form are nondegenerate. Both chiral
submodules equal their own symplectic orthogonal complements. Taking real
parts gives the same conclusions on the underlying real module, without
introducing a second tangent carrier.

These are pointwise algebraic assertions for arbitrary finite full complex
matrices. There is no self-adjointness restriction on tangent vectors, and no
claim of a manifold, a closed differential form, or an integrable structure.
-/

noncomputable section

namespace InfoGeometry.Canonical.MatrixPeirceZorn.PeirceTangentParaHermitian

open Matrix
open MatrixPeirce MatrixGeometry
open InfoGeometry.Core.PeirceDecomposition

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Commutation with the idempotent, restricted to its existing tangent module. -/
def paraMap (p : Mat n) (hp : p * p = p) :
    tangentSpace p →ₗ[ℂ] tangentSpace p where
  toFun x := ⟨p * x.val - x.val * p, by
    simpa only [neg_sub] using
      (tangentSpace p).neg_mem (commutator_mem_tangentSpace p x.val hp)⟩
  map_add' x y := by
    apply Subtype.ext
    change p * (x.val + y.val) - (x.val + y.val) * p =
      (p * x.val - x.val * p) + (p * y.val - y.val * p)
    noncomm_ring
  map_smul' c x := by
    apply Subtype.ext
    simp [smul_sub]

@[simp] theorem paraMap_val (p : Mat n) (hp : p * p = p) (x : tangentSpace p) :
    (paraMap p hp x).val = p * x.val - x.val * p := rfl

/-- On the tangent, left multiplication by the grading equals the commutator. -/
theorem paraMap_val_eq_grading_mul (p : Mat n) (hp : p * p = p)
    (x : tangentSpace p) : (paraMap p hp x).val = grading p * x.val := by
  have hx := (mem_tangentSpace p x.val).mp x.property
  change p * x.val - x.val * p = (2 * p - 1) * x.val
  calc
    p * x.val - x.val * p = 2 * (p * x.val) - (p * x.val + x.val * p) := by
      noncomm_ring
    _ = 2 * (p * x.val) - x.val := by rw [hx]
    _ = (2 * p - 1) * x.val := by noncomm_ring

theorem paraMap_involutive (p : Mat n) (hp : p * p = p) :
    Function.Involutive (paraMap p hp) := by
  intro x
  apply Subtype.ext
  change p * (p * x.val - x.val * p) - (p * x.val - x.val * p) * p = x.val
  calc
    _ = (x.val * p - p * x.val) * p - p * (x.val * p - p * x.val) := by
      noncomm_ring
    _ = x.val := tangentGenerator_commutator p x.val hp x.property

/-- The para involution as a native linear equivalence on the tangent. -/
def paraEquiv (p : Mat n) (hp : p * p = p) :
    tangentSpace p ≃ₗ[ℂ] tangentSpace p where
  toLinearMap := paraMap p hp
  invFun := paraMap p hp
  left_inv := paraMap_involutive p hp
  right_inv := paraMap_involutive p hp

@[simp] theorem paraEquiv_apply (p : Mat n) (hp : p * p = p) (x : tangentSpace p) :
    paraEquiv p hp x = paraMap p hp x := rfl

/-- Restriction of the existing ambient bilinear trace form to the actual tangent. -/
def traceForm (p : Mat n) : LinearMap.BilinForm ℂ (tangentSpace p) :=
  LieJordanMatrixGeometry.traceBilinear.restrict (tangentSpace p)

@[simp] theorem traceForm_apply (p : Mat n) (x y : tangentSpace p) :
    traceForm p x y = trace (x.val * y.val) := rfl

theorem traceForm_symmetric (p : Mat n) (x y : tangentSpace p) :
    traceForm p x y = traceForm p y x := trace_mul_comm _ _

/-- The left-`K` convention: `omega x y = g (K x) y`. -/
def symplecticForm (p : Mat n) (hp : p * p = p) :
    LinearMap.BilinForm ℂ (tangentSpace p) :=
  (traceForm p).compl₁₂ (paraMap p hp) LinearMap.id

@[simp] theorem symplecticForm_apply (p : Mat n) (hp : p * p = p)
    (x y : tangentSpace p) :
    symplecticForm p hp x y = traceForm p (paraMap p hp x) y := rfl

theorem symplecticForm_eq_weighted_trace (p : Mat n) (hp : p * p = p)
    (x y : tangentSpace p) :
    symplecticForm p hp x y = trace (grading p * x.val * y.val) := by
  rw [symplecticForm_apply, traceForm_apply, paraMap_val_eq_grading_mul]

theorem traceForm_para_skew (p : Mat n) (hp : p * p = p)
    (x y : tangentSpace p) :
    traceForm p (paraMap p hp x) y + traceForm p x (paraMap p hp y) = 0 := by
  exact InfoGeometry.Core.LieJordanComposition.trace_ad_skew (R := ℂ)
    (traceAddMonoidHom n ℂ) trace_mul_comm p x.val y.val

theorem traceForm_para_anti_isometry (p : Mat n) (hp : p * p = p)
    (x y : tangentSpace p) :
    traceForm p (paraMap p hp x) (paraMap p hp y) = -traceForm p x y := by
  have h := traceForm_para_skew p hp x (paraMap p hp y)
  rw [paraMap_involutive p hp y] at h
  exact eq_neg_of_add_eq_zero_left h

theorem symplecticForm_skew (p : Mat n) (hp : p * p = p)
    (x y : tangentSpace p) :
    symplecticForm p hp x y = -symplecticForm p hp y x := by
  have h := traceForm_para_skew p hp x y
  rw [traceForm_symmetric p x (paraMap p hp y)] at h
  exact eq_neg_of_add_eq_zero_left h

theorem symplecticForm_alternating (p : Mat n) (hp : p * p = p) :
    (symplecticForm p hp).IsAlt := by
  intro x
  have h := symplecticForm_skew p hp x x
  have htwo : (2 : ℂ) * symplecticForm p hp x x = 0 := by linear_combination h
  exact (mul_eq_zero.mp htwo).resolve_left (by norm_num)

/-- The positive corner inside the tangent, using the existing corner range. -/
def positiveTangent (p : Mat n) : Submodule ℂ (tangentSpace p) :=
  (LinearMap.range (component10Linear p)).comap (tangentSpace p).subtype

/-- The negative corner inside the tangent, using the existing corner range. -/
def negativeTangent (p : Mat n) : Submodule ℂ (tangentSpace p) :=
  (LinearMap.range (component01Linear p)).comap (tangentSpace p).subtype

private theorem component10_tangent (p x : Mat n) (hp : p * p = p) :
    component10 p x ∈ tangentSpace p := by
  rw [mem_tangentSpace]
  unfold component10
  have hl : p * (p * x * complementIdempotent p) = p * x * complementIdempotent p := by
    simp only [← mul_assoc, hp]
  have hr : (p * x * complementIdempotent p) * p = 0 := by
    rw [mul_assoc, complement_mul_idempotent p hp, mul_zero]
  rw [hl, hr, add_zero]

private theorem component01_tangent (p x : Mat n) (hp : p * p = p) :
    component01 p x ∈ tangentSpace p := by
  rw [mem_tangentSpace]
  unfold component01
  have hl : p * (complementIdempotent p * x * p) = 0 := by
    simp only [← mul_assoc, idempotent_mul_complement p hp, zero_mul]
  have hr : (complementIdempotent p * x * p) * p = complementIdempotent p * x * p := by
    rw [mul_assoc, hp]
  rw [hl, hr, zero_add]

private theorem range10_tangent (p : Mat n) (hp : p * p = p)
    (u : LinearMap.range (component10Linear p)) : u.val ∈ tangentSpace p := by
  rw [← component10_fixed_of_mem_range p hp u]
  exact component10_tangent p u.val hp

private theorem range01_tangent (p : Mat n) (hp : p * p = p)
    (v : LinearMap.range (component01Linear p)) : v.val ∈ tangentSpace p := by
  rw [← component01_fixed_of_mem_range p hp v]
  exact component01_tangent p v.val hp

theorem paraMap_positive (p : Mat n) (hp : p * p = p)
    (x : tangentSpace p) (hx : x ∈ positiveTangent p) : paraMap p hp x = x := by
  have hfix := component10_fixed_of_mem_range p hp ⟨x.val, hx⟩
  apply Subtype.ext
  change p * x.val - x.val * p = x.val
  rw [← hfix]
  unfold component10
  have hl : p * (p * x.val * complementIdempotent p) =
      p * x.val * complementIdempotent p := by simp only [← mul_assoc, hp]
  have hr : (p * x.val * complementIdempotent p) * p = 0 := by
    rw [mul_assoc, complement_mul_idempotent p hp, mul_zero]
  rw [hl, hr, sub_zero]

theorem paraMap_negative (p : Mat n) (hp : p * p = p)
    (x : tangentSpace p) (hx : x ∈ negativeTangent p) : paraMap p hp x = -x := by
  have hfix := component01_fixed_of_mem_range p hp ⟨x.val, hx⟩
  apply Subtype.ext
  change p * x.val - x.val * p = -x.val
  rw [← hfix]
  unfold component01
  have hl : p * (complementIdempotent p * x.val * p) = 0 := by
    simp only [← mul_assoc, idempotent_mul_complement p hp, zero_mul]
  have hr : (complementIdempotent p * x.val * p) * p =
      complementIdempotent p * x.val * p := by rw [mul_assoc, hp]
  rw [hl, hr, zero_sub]

private theorem tangent_decomposition (p : Mat n) (hp : p * p = p)
    (x : tangentSpace p) : component10 p x.val + component01 p x.val = x.val := by
  exact ((tangent_iff_odd_decomposition p x.val hp).mp
    ((mem_tangentSpace p x.val).mp x.property)).symm

/-- Opposite-corner trace separation identifies the positive metric orthogonal exactly. -/
theorem traceForm_orthogonal_positive (p : Mat n) (hp : p * p = p) :
    (traceForm p).orthogonal (positiveTangent p) = positiveTangent p := by
  ext x
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  constructor
  · intro hx
    let v : LinearMap.range (component01Linear p) :=
      ⟨component01 p x.val, LinearMap.mem_range_self _ x.val⟩
    have hv : v = 0 := by
      apply oppositeCornerTracePairing_flip_injective p hp
      ext u
      simp only [map_zero, LinearMap.zero_apply]
      change trace (u.val * component01 p x.val) = 0
      rw [← trace_component10_mul p u.val x.val,
        component10_fixed_of_mem_range p hp u]
      exact hx ⟨u.val, range10_tangent p hp u⟩ u.property
    have hv0 : component01 p x.val = 0 := congrArg Subtype.val hv
    change x.val ∈ LinearMap.range (component10Linear p)
    refine ⟨x.val, ?_⟩
    change component10 p x.val = x.val
    simpa only [hv0, add_zero] using tangent_decomposition p hp x
  · intro hx y hy
    change trace (y.val * x.val) = 0
    rw [peirce10_mul_peirce10_eq_zero p hp
      ((mem_range_component10Linear p y.val).mp hy)
      ((mem_range_component10Linear p x.val).mp hx), trace_zero]

/-- The negative corner is also its own metric orthogonal. -/
theorem traceForm_orthogonal_negative (p : Mat n) (hp : p * p = p) :
    (traceForm p).orthogonal (negativeTangent p) = negativeTangent p := by
  ext x
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  constructor
  · intro hx
    let u : LinearMap.range (component10Linear p) :=
      ⟨component10 p x.val, LinearMap.mem_range_self _ x.val⟩
    have hu : u = 0 := by
      apply oppositeCornerTracePairing_injective p hp
      ext v
      simp only [map_zero, LinearMap.zero_apply]
      change trace (component10 p x.val * v.val) = 0
      rw [trace_component10_mul p x.val v.val,
        component01_fixed_of_mem_range p hp v, trace_mul_comm]
      exact hx ⟨v.val, range01_tangent p hp v⟩ v.property
    have hu0 : component10 p x.val = 0 := congrArg Subtype.val hu
    change x.val ∈ LinearMap.range (component01Linear p)
    refine ⟨x.val, ?_⟩
    change component01 p x.val = x.val
    simpa only [hu0, zero_add] using tangent_decomposition p hp x
  · intro hx y hy
    change trace (y.val * x.val) = 0
    rw [peirce01_mul_peirce01_eq_zero p hp
      ((mem_range_component01Linear p y.val).mp hy)
      ((mem_range_component01Linear p x.val).mp hx), trace_zero]

/-- Full matrix trace pairing makes the restricted tangent form nondegenerate. -/
theorem traceForm_nondegenerate (p : Mat n) (hp : p * p = p) :
    (traceForm p).Nondegenerate := by
  have hright : ∀ x : tangentSpace p, (∀ y, traceForm p y x = 0) → x = 0 := by
    intro x hx
    have hpos : x ∈ positiveTangent p := by
      rw [← traceForm_orthogonal_positive p hp, LinearMap.BilinForm.mem_orthogonal_iff]
      exact fun y _ => hx y
    have hneg : x ∈ negativeTangent p := by
      rw [← traceForm_orthogonal_negative p hp, LinearMap.BilinForm.mem_orthogonal_iff]
      exact fun y _ => hx y
    have he : x = -x := (paraMap_positive p hp x hpos).symm.trans
      (paraMap_negative p hp x hneg)
    have ht : (2 : ℂ) • x = 0 := by
      simpa only [two_smul] using (eq_neg_iff_add_eq_zero).mp he
    exact (smul_eq_zero.mp ht).resolve_left (by norm_num)
  constructor
  · intro x hx
    apply hright x
    intro y
    rw [traceForm_symmetric p y x]
    exact hx y
  · exact hright

theorem symplecticForm_nondegenerate (p : Mat n) (hp : p * p = p) :
    (symplecticForm p hp).Nondegenerate := by
  constructor
  · intro x hx
    have hK : paraMap p hp x = 0 := (traceForm_nondegenerate p hp).1 _ hx
    have h := congrArg (paraMap p hp) hK
    simpa only [paraMap_involutive p hp x, map_zero] using h
  · intro y hy
    apply (traceForm_nondegenerate p hp).2 y
    intro x
    have h := hy (paraMap p hp x)
    simpa only [symplecticForm_apply, paraMap_involutive p hp x] using h

/-- The positive Peirce corner is Lagrangian in the orthogonal-equality sense. -/
theorem symplecticForm_orthogonal_positive (p : Mat n) (hp : p * p = p) :
    (symplecticForm p hp).orthogonal (positiveTangent p) = positiveTangent p := by
  calc
    _ = (traceForm p).orthogonal (positiveTangent p) := by
      ext x
      simp only [LinearMap.BilinForm.mem_orthogonal_iff, symplecticForm_apply]
      constructor
      · intro h y hy
        simpa only [paraMap_positive p hp y hy] using h y hy
      · intro h y hy
        simpa only [paraMap_positive p hp y hy] using h y hy
    _ = _ := traceForm_orthogonal_positive p hp

/-- The negative Peirce corner is Lagrangian in the same precise sense. -/
theorem symplecticForm_orthogonal_negative (p : Mat n) (hp : p * p = p) :
    (symplecticForm p hp).orthogonal (negativeTangent p) = negativeTangent p := by
  calc
    _ = (traceForm p).orthogonal (negativeTangent p) := by
      ext x
      simp only [LinearMap.BilinForm.mem_orthogonal_iff, symplecticForm_apply]
      constructor
      · intro h y hy
        simpa only [paraMap_negative p hp y hy, map_neg, LinearMap.neg_apply,
          neg_eq_zero] using h y hy
      · intro h y hy
        simpa only [paraMap_negative p hp y hy, map_neg, LinearMap.neg_apply,
          neg_eq_zero] using h y hy
    _ = _ := traceForm_orthogonal_negative p hp

/-! ## Exact eigenspaces and the full tangent splitting -/

/-- The existing positive corner is exactly the `+1` eigenspace of the tangent involution. -/
theorem mem_positiveTangent_iff_paraMap_eq (p : Mat n) (hp : p * p = p)
    (x : tangentSpace p) : x ∈ positiveTangent p ↔ paraMap p hp x = x := by
  constructor
  · exact paraMap_positive p hp x
  · intro hx
    have hK : p * x.val - x.val * p = x.val := congrArg Subtype.val hx
    rw [commutator_eq_component10_sub_component01] at hK
    have hd := tangent_decomposition p hp x
    have ht : (2 : ℂ) • component01 p x.val = 0 := by
      calc
        _ = (component10 p x.val + component01 p x.val) -
            (component10 p x.val - component01 p x.val) := by
          simp only [two_smul]
          abel
        _ = x.val - x.val := by rw [hd, hK]
        _ = 0 := sub_self _
    have hz : component01 p x.val = 0 :=
      (smul_eq_zero.mp ht).resolve_left (by norm_num)
    change x.val ∈ LinearMap.range (component10Linear p)
    refine ⟨x.val, ?_⟩
    change component10 p x.val = x.val
    simpa only [hz, add_zero] using hd

/-- The existing negative corner is exactly the `-1` eigenspace of the tangent involution. -/
theorem mem_negativeTangent_iff_paraMap_eq_neg (p : Mat n) (hp : p * p = p)
    (x : tangentSpace p) : x ∈ negativeTangent p ↔ paraMap p hp x = -x := by
  constructor
  · exact paraMap_negative p hp x
  · intro hx
    have hK : p * x.val - x.val * p = -x.val := congrArg Subtype.val hx
    rw [commutator_eq_component10_sub_component01] at hK
    have hd := tangent_decomposition p hp x
    have ht : (2 : ℂ) • component10 p x.val = 0 := by
      calc
        _ = (component10 p x.val - component01 p x.val) +
            (component10 p x.val + component01 p x.val) := by
          simp only [two_smul]
          abel
        _ = -x.val + x.val := by rw [hK, hd]
        _ = 0 := neg_add_cancel _
    have hz : component10 p x.val = 0 :=
      (smul_eq_zero.mp ht).resolve_left (by norm_num)
    change x.val ∈ LinearMap.range (component01Linear p)
    refine ⟨x.val, ?_⟩
    change component01 p x.val = x.val
    simpa only [hz, zero_add] using hd

/-- The two actual chiral tangent submodules are complementary and exhaust the tangent. -/
theorem positiveTangent_negativeTangent_isCompl (p : Mat n) (hp : p * p = p) :
    IsCompl (positiveTangent p) (negativeTangent p) := by
  constructor
  · rw [Submodule.disjoint_def]
    intro x hpos hneg
    have he : x = -x := (paraMap_positive p hp x hpos).symm.trans
      (paraMap_negative p hp x hneg)
    have ht : (2 : ℂ) • x = 0 := by
      simpa only [two_smul] using (eq_neg_iff_add_eq_zero).mp he
    exact (smul_eq_zero.mp ht).resolve_left (by norm_num)
  · rw [codisjoint_iff_le_sup]
    intro x _
    let u : tangentSpace p := ⟨component10 p x.val, component10_tangent p x.val hp⟩
    let v : tangentSpace p := ⟨component01 p x.val, component01_tangent p x.val hp⟩
    have hu : u ∈ positiveTangent p := by
      change component10 p x.val ∈ LinearMap.range (component10Linear p)
      exact LinearMap.mem_range_self _ x.val
    have hv : v ∈ negativeTangent p := by
      change component01 p x.val ∈ LinearMap.range (component01Linear p)
      exact LinearMap.mem_range_self _ x.val
    have hsum : u + v = x := Subtype.ext (tangent_decomposition p hp x)
    rw [← hsum]
    exact (positiveTangent p ⊔ negativeTangent p).add_mem
      (Submodule.mem_sup_left hu) (Submodule.mem_sup_right hv)

/-! ## The underlying real tangent

Real parts of complex bilinear forms retain nondegeneracy and the exact
orthogonal complements of complex submodules: test a vector and its multiple
by `Complex.I`. These constructions use the original complex tangent's
underlying real module, and introduce no additional matrix carrier.
-/

section RealPart

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

private def realPartBilin (B : LinearMap.BilinForm ℂ V) : LinearMap.BilinForm ℝ V :=
  (B.restrictScalars₁₂ ℝ ℝ).compr₂ Complex.reLm

private theorem realPartBilin_nondegenerate (B : LinearMap.BilinForm ℂ V)
    (hB : B.Nondegenerate) : (realPartBilin B).Nondegenerate := by
  constructor
  · intro x hx
    apply hB.1 x
    intro y
    apply Complex.ext
    · exact hx y
    · have hI := hx (Complex.I • y)
      change (B x (Complex.I • y)).re = 0 at hI
      simpa only [map_smul, smul_eq_mul, Complex.I_mul_re, neg_eq_zero,
        Complex.zero_im] using hI
  · intro y hy
    apply hB.2 y
    intro x
    apply Complex.ext
    · exact hy x
    · have hI := hy (Complex.I • x)
      change (B (Complex.I • x) y).re = 0 at hI
      simpa only [map_smul, LinearMap.smul_apply, smul_eq_mul,
        Complex.I_mul_re, neg_eq_zero, Complex.zero_im] using hI

private theorem realPartBilin_orthogonal (B : LinearMap.BilinForm ℂ V)
    (U : Submodule ℂ V) :
    (realPartBilin B).orthogonal (U.restrictScalars ℝ) =
      (B.orthogonal U).restrictScalars ℝ := by
  ext x
  change (∀ y, y ∈ U → (B y x).re = 0) ↔ (∀ y, y ∈ U → B y x = 0)
  constructor
  · intro h y hy
    apply Complex.ext
    · exact h y hy
    · have hI := h (Complex.I • y) (U.smul_mem Complex.I hy)
      simpa only [map_smul, LinearMap.smul_apply, smul_eq_mul,
        Complex.I_mul_re, neg_eq_zero, Complex.zero_im] using hI
  · intro h y hy
    rw [h y hy]
    rfl

end RealPart

/-- The real neutral trace form on the existing tangent's underlying real module. -/
def realTraceForm (p : Mat n) : LinearMap.BilinForm ℝ (tangentSpace p) :=
  realPartBilin (traceForm p)

@[simp] theorem realTraceForm_apply (p : Mat n) (x y : tangentSpace p) :
    realTraceForm p x y = (trace (x.val * y.val)).re := rfl

/-- The real alternating form retains the left-`K` convention. -/
def realSymplecticForm (p : Mat n) (hp : p * p = p) :
    LinearMap.BilinForm ℝ (tangentSpace p) :=
  realPartBilin (symplecticForm p hp)

@[simp] theorem realSymplecticForm_apply (p : Mat n) (hp : p * p = p)
    (x y : tangentSpace p) :
    realSymplecticForm p hp x y = realTraceForm p (paraMap p hp x) y := rfl

theorem realSymplecticForm_eq_weighted_trace (p : Mat n) (hp : p * p = p)
    (x y : tangentSpace p) :
    realSymplecticForm p hp x y = (trace (grading p * x.val * y.val)).re :=
  congrArg Complex.re (symplecticForm_eq_weighted_trace p hp x y)

theorem realTraceForm_symmetric (p : Mat n) (x y : tangentSpace p) :
    realTraceForm p x y = realTraceForm p y x :=
  congrArg Complex.re (traceForm_symmetric p x y)

theorem realTraceForm_para_anti_isometry (p : Mat n) (hp : p * p = p)
    (x y : tangentSpace p) :
    realTraceForm p (paraMap p hp x) (paraMap p hp y) = -realTraceForm p x y := by
  simpa only [realTraceForm_apply, traceForm_apply, Complex.neg_re] using
    congrArg Complex.re (traceForm_para_anti_isometry p hp x y)

theorem realTraceForm_nondegenerate (p : Mat n) (hp : p * p = p) :
    (realTraceForm p).Nondegenerate :=
  realPartBilin_nondegenerate (traceForm p) (traceForm_nondegenerate p hp)

theorem realSymplecticForm_alternating (p : Mat n) (hp : p * p = p) :
    (realSymplecticForm p hp).IsAlt := by
  intro x
  change (symplecticForm p hp x x).re = 0
  rw [symplecticForm_alternating p hp x]
  rfl

theorem realSymplecticForm_nondegenerate (p : Mat n) (hp : p * p = p) :
    (realSymplecticForm p hp).Nondegenerate :=
  realPartBilin_nondegenerate (symplecticForm p hp) (symplecticForm_nondegenerate p hp)

/-- The positive corner is Lagrangian also for the real symplectic form. -/
theorem realSymplecticForm_orthogonal_positive (p : Mat n) (hp : p * p = p) :
    (realSymplecticForm p hp).orthogonal ((positiveTangent p).restrictScalars ℝ) =
      (positiveTangent p).restrictScalars ℝ := by
  change (realPartBilin (symplecticForm p hp)).orthogonal _ = _
  rw [realPartBilin_orthogonal, symplecticForm_orthogonal_positive p hp]

/-- The negative corner is Lagrangian also for the real symplectic form. -/
theorem realSymplecticForm_orthogonal_negative (p : Mat n) (hp : p * p = p) :
    (realSymplecticForm p hp).orthogonal ((negativeTangent p).restrictScalars ℝ) =
      (negativeTangent p).restrictScalars ℝ := by
  change (realPartBilin (symplecticForm p hp)).orthogonal _ = _
  rw [realPartBilin_orthogonal, symplecticForm_orthogonal_negative p hp]

/-! ## Noncommutative `*`-ring Peirce tangent and three-slice separation -/

section PeirceTangentNC

namespace PeirceTangentNC

open InfoGeometry.ModularForms.OperatorSiegel

section RingPeirce

variable {B : Type*} [Ring B]

/-- Additive tangent subgroup `{x : B | p * x + x * p = x}` at an idempotent `p : B`. -/
def tangentSpace (p : B) : AddSubgroup B where
  carrier := {x : B | p * x + x * p = x}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    change p * (x + y) + (x + y) * p = x + y
    calc p * (x + y) + (x + y) * p = (p * x + x * p) + (p * y + y * p) := by noncomm_ring
      _ = x + y := by rw [hx, hy]
  neg_mem' {x} hx := by
    change p * (-x) + (-x) * p = -x
    calc p * (-x) + (-x) * p = -(p * x + x * p) := by noncomm_ring
      _ = -x := by rw [hx]

@[simp] theorem mem_tangentSpace (p x : B) :
    x ∈ tangentSpace p ↔ p * x + x * p = x := Iff.rfl

private lemma idemp_tangent_diag_zero {p x : B} (hp : p * p = p) (hx : p * x + x * p = x) :
    p * x * p = 0 := by
  have hleft := congrArg (fun y => p * y) hx
  rw [mul_add, ← mul_assoc p p x, hp, ← mul_assoc p x p] at hleft
  exact add_left_cancel (hleft.trans (add_zero (p * x)).symm)

/-- Para-complex involution `K(x) = p * x - x * p` on `tangentSpace p` for `p * p = p`. -/
def paraMap (p : B) (hp : p * p = p) : tangentSpace p →+ tangentSpace p where
  toFun x := ⟨p * x.val - x.val * p, by
    change p * (p * x.val - x.val * p) + (p * x.val - x.val * p) * p = p * x.val - x.val * p
    calc p * (p * x.val - x.val * p) + (p * x.val - x.val * p) * p
        = (p * p) * x.val - x.val * (p * p) := by noncomm_ring
      _ = p * x.val - x.val * p := by rw [hp]⟩
  map_zero' := by apply Subtype.ext; simp
  map_add' x y := by
    apply Subtype.ext
    change p * (x.val + y.val) - (x.val + y.val) * p =
      (p * x.val - x.val * p) + (p * y.val - y.val * p)
    noncomm_ring

@[simp] theorem paraMap_val (p : B) (hp : p * p = p) (x : tangentSpace p) :
    (paraMap p hp x).val = p * x.val - x.val * p := rfl

theorem paraMap_val_eq_grading_mul (p : B) (hp : p * p = p) (x : tangentSpace p) :
    (paraMap p hp x).val = (2 * p - 1) * x.val := by
  have hx := (mem_tangentSpace p x.val).mp x.property
  calc (paraMap p hp x).val = p * x.val - x.val * p := rfl
    _ = 2 * (p * x.val) - (p * x.val + x.val * p) := by noncomm_ring
    _ = 2 * (p * x.val) - x.val := by rw [hx]
    _ = (2 * p - 1) * x.val := by noncomm_ring

theorem paraMap_involutive (p : B) (hp : p * p = p) :
    Function.Involutive (paraMap p hp) := by
  intro x
  have hx := (mem_tangentSpace p x.val).mp x.property
  have hpxp := idemp_tangent_diag_zero hp hx
  apply Subtype.ext
  change p * (p * x.val - x.val * p) - (p * x.val - x.val * p) * p = x.val
  calc p * (p * x.val - x.val * p) - (p * x.val - x.val * p) * p
      = (p * p) * x.val + x.val * (p * p) - (p * x.val * p + p * x.val * p) := by noncomm_ring
    _ = p * x.val + x.val * p - (0 + 0) := by rw [hp, hpxp]
    _ = x.val := by rw [hx, add_zero, sub_zero]

/-- Para involution as an additive equivalence on `tangentSpace p`. -/
def paraEquiv (p : B) (hp : p * p = p) : tangentSpace p ≃+ tangentSpace p where
  toFun := paraMap p hp
  invFun := paraMap p hp
  left_inv := paraMap_involutive p hp
  right_inv := paraMap_involutive p hp
  map_add' := (paraMap p hp).map_add

/-- Positive Peirce corner `p B (1 - p)` inside `tangentSpace p`. -/
def positiveTangent (p : B) : AddSubgroup (tangentSpace p) where
  carrier := {x : tangentSpace p | p * x.val * (1 - p) = x.val}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    change p * (x.val + y.val) * (1 - p) = x.val + y.val
    calc p * (x.val + y.val) * (1 - p) = p * x.val * (1 - p) + p * y.val * (1 - p) := by
          noncomm_ring
      _ = x.val + y.val := by rw [hx, hy]
  neg_mem' {x} hx := by
    change p * (-x.val) * (1 - p) = -x.val
    calc p * (-x.val) * (1 - p) = -(p * x.val * (1 - p)) := by noncomm_ring
      _ = -x.val := by rw [hx]

/-- Negative Peirce corner `(1 - p) B p` inside `tangentSpace p`. -/
def negativeTangent (p : B) : AddSubgroup (tangentSpace p) where
  carrier := {x : tangentSpace p | (1 - p) * x.val * p = x.val}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    change (1 - p) * (x.val + y.val) * p = x.val + y.val
    calc (1 - p) * (x.val + y.val) * p = (1 - p) * x.val * p + (1 - p) * y.val * p := by
          noncomm_ring
      _ = x.val + y.val := by rw [hx, hy]
  neg_mem' {x} hx := by
    change (1 - p) * (-x.val) * p = -x.val
    calc (1 - p) * (-x.val) * p = -((1 - p) * x.val * p) := by noncomm_ring
      _ = -x.val := by rw [hx]

@[simp] theorem mem_positiveTangent (p : B) (x : tangentSpace p) :
    x ∈ positiveTangent p ↔ p * x.val * (1 - p) = x.val := Iff.rfl

@[simp] theorem mem_negativeTangent (p : B) (x : tangentSpace p) :
    x ∈ negativeTangent p ↔ (1 - p) * x.val * p = x.val := Iff.rfl

/-- Positive Peirce corner projection into `tangentSpace p`. -/
def posPart (p : B) (hp : p * p = p) (x : B) : tangentSpace p :=
  ⟨p * x * (1 - p), by
    change p * (p * x * (1 - p)) + (p * x * (1 - p)) * p = p * x * (1 - p)
    calc p * (p * x * (1 - p)) + (p * x * (1 - p)) * p
        = (p * p) * x * (1 - p) + p * x * (p - p * p) := by noncomm_ring
      _ = p * x * (1 - p) := by rw [hp, sub_self, mul_zero, add_zero]⟩

/-- Negative Peirce corner projection into `tangentSpace p`. -/
def negPart (p : B) (hp : p * p = p) (x : B) : tangentSpace p :=
  ⟨(1 - p) * x * p, by
    change p * ((1 - p) * x * p) + ((1 - p) * x * p) * p = (1 - p) * x * p
    calc p * ((1 - p) * x * p) + ((1 - p) * x * p) * p
        = (p - p * p) * x * p + (1 - p) * x * (p * p) := by noncomm_ring
      _ = (1 - p) * x * p := by rw [hp, sub_self]; simp only [zero_mul, zero_add]⟩

theorem posPart_mem_positiveTangent (p : B) (hp : p * p = p) (x : B) :
    posPart p hp x ∈ positiveTangent p := by
  change p * (p * x * (1 - p)) * (1 - p) = p * x * (1 - p)
  calc p * (p * x * (1 - p)) * (1 - p)
      = (p * p) * x * ((1 - p) * (1 - p)) := by noncomm_ring
    _ = p * x * (1 - p) := by
        have hq : (1 - p) * (1 - p) = 1 - p := by noncomm_ring [hp]
        rw [hp, hq]

theorem negPart_mem_negativeTangent (p : B) (hp : p * p = p) (x : B) :
    negPart p hp x ∈ negativeTangent p := by
  change (1 - p) * ((1 - p) * x * p) * p = (1 - p) * x * p
  calc (1 - p) * ((1 - p) * x * p) * p
      = ((1 - p) * (1 - p)) * x * (p * p) := by noncomm_ring
    _ = (1 - p) * x * p := by
        have hq : (1 - p) * (1 - p) = 1 - p := by noncomm_ring [hp]
        rw [hp, hq]

theorem tangent_eq_posPart_add_negPart (p : B) (hp : p * p = p) (x : tangentSpace p) :
    posPart p hp x.val + negPart p hp x.val = x := by
  have hx := (mem_tangentSpace p x.val).mp x.property
  have hpxp := idemp_tangent_diag_zero hp hx
  apply Subtype.ext
  change p * x.val * (1 - p) + (1 - p) * x.val * p = x.val
  calc p * x.val * (1 - p) + (1 - p) * x.val * p
      = p * x.val + x.val * p - (p * x.val * p + p * x.val * p) := by noncomm_ring
    _ = x.val := by rw [hx, hpxp, add_zero, sub_zero]

theorem paraMap_positive (p : B) (hp : p * p = p) (x : tangentSpace p)
    (hx : x ∈ positiveTangent p) : paraMap p hp x = x := by
  have hfix : p * x.val * (1 - p) = x.val := hx
  apply Subtype.ext
  change p * x.val - x.val * p = x.val
  rw [← hfix]
  calc p * (p * x.val * (1 - p)) - (p * x.val * (1 - p)) * p
      = (p * p) * x.val * (1 - p) - p * x.val * (p - p * p) := by noncomm_ring
    _ = p * x.val * (1 - p) := by rw [hp, sub_self, mul_zero, sub_zero]

theorem paraMap_negative (p : B) (hp : p * p = p) (x : tangentSpace p)
    (hx : x ∈ negativeTangent p) : paraMap p hp x = -x := by
  have hfix : (1 - p) * x.val * p = x.val := hx
  apply Subtype.ext
  change p * x.val - x.val * p = -x.val
  rw [← hfix]
  calc p * ((1 - p) * x.val * p) - ((1 - p) * x.val * p) * p
      = (p - p * p) * x.val * p - (1 - p) * x.val * (p * p) := by noncomm_ring
    _ = -((1 - p) * x.val * p) := by rw [hp, sub_self]; simp only [zero_mul, zero_sub]

/-- Trace bilinear pairing on `tangentSpace p` over `[Ring B]`. -/
def traceForm {R : Type*} [AddCommGroup R] (τ : B →+ R) (p : B) :
    tangentSpace p →+ tangentSpace p →+ R where
  toFun x :=
    { toFun := fun y => τ (x.val * y.val)
      map_zero' := by simp
      map_add' := fun y z => by simp [mul_add, map_add] }
  map_zero' := by ext y; simp
  map_add' x y := by ext z; simp [add_mul, map_add]

@[simp] theorem traceForm_apply {R : Type*} [AddCommGroup R] (τ : B →+ R) (p : B)
    (x y : tangentSpace p) :
    traceForm τ p x y = τ (x.val * y.val) := rfl

theorem traceForm_symmetric {R : Type*} [AddCommGroup R] (τ : B →+ R)
    (hcyc : ∀ a b : B, τ (a * b) = τ (b * a)) (p : B) (x y : tangentSpace p) :
    traceForm τ p x y = traceForm τ p y x :=
  hcyc x.val y.val

/-- Left-`K` symplectic pairing `ω(x, y) = τ((p * x - x * p) * y)` on `tangentSpace p`. -/
def symplecticForm {R : Type*} [AddCommGroup R] (τ : B →+ R) (p : B) (hp : p * p = p) :
    tangentSpace p →+ tangentSpace p →+ R :=
  (traceForm τ p).comp (paraMap p hp)

@[simp] theorem symplecticForm_apply {R : Type*} [AddCommGroup R] (τ : B →+ R) (p : B)
    (hp : p * p = p) (x y : tangentSpace p) :
    symplecticForm τ p hp x y = traceForm τ p (paraMap p hp x) y := rfl

theorem traceForm_para_skew {R : Type*} [AddCommGroup R] (τ : B →+ R)
    (hcyc : ∀ a b : B, τ (a * b) = τ (b * a)) (p : B) (hp : p * p = p)
    (x y : tangentSpace p) :
    traceForm τ p (paraMap p hp x) y + traceForm τ p x (paraMap p hp y) = 0 := by
  simp only [traceForm_apply, paraMap_val, sub_mul, mul_sub, map_sub]
  have h1 : τ (x.val * (y.val * p)) = τ (p * x.val * y.val) := by
    calc τ (x.val * (y.val * p)) = τ ((x.val * y.val) * p) := by rw [mul_assoc]
      _ = τ (p * (x.val * y.val)) := hcyc _ _
      _ = τ (p * x.val * y.val) := by rw [mul_assoc]
  have h2 : τ (x.val * p * y.val) = τ (x.val * (p * y.val)) := by rw [mul_assoc]
  rw [h1, h2]
  abel

theorem traceForm_para_anti_isometry {R : Type*} [AddCommGroup R] (τ : B →+ R)
    (hcyc : ∀ a b : B, τ (a * b) = τ (b * a)) (p : B) (hp : p * p = p)
    (x y : tangentSpace p) :
    traceForm τ p (paraMap p hp x) (paraMap p hp y) = -traceForm τ p x y := by
  have h := traceForm_para_skew τ hcyc p hp x (paraMap p hp y)
  rw [paraMap_involutive p hp y] at h
  exact eq_neg_of_add_eq_zero_left h

theorem symplecticForm_skew {R : Type*} [AddCommGroup R] (τ : B →+ R)
    (hcyc : ∀ a b : B, τ (a * b) = τ (b * a)) (p : B) (hp : p * p = p)
    (x y : tangentSpace p) :
    symplecticForm τ p hp x y = -symplecticForm τ p hp y x := by
  have h := traceForm_para_skew τ hcyc p hp x y
  rw [traceForm_symmetric τ hcyc p x (paraMap p hp y)] at h
  exact eq_neg_of_add_eq_zero_left h

theorem symplecticForm_self_eq_zero {R : Type*} [AddCommGroup R] (τ : B →+ R)
    (hcyc : ∀ a b : B, τ (a * b) = τ (b * a)) (p : B) (hp : p * p = p)
    (x : tangentSpace p) :
    symplecticForm τ p hp x x = 0 := by
  simp only [symplecticForm_apply, traceForm_apply, paraMap_val, sub_mul, map_sub]
  have h : τ (x.val * p * x.val) = τ (p * x.val * x.val) := by
    calc τ (x.val * p * x.val) = τ (x.val * (p * x.val)) := by rw [mul_assoc]
      _ = τ ((p * x.val) * x.val) := hcyc _ _
      _ = τ (p * x.val * x.val) := by rw [mul_assoc]
  rw [h, sub_self]

/-- **Peirce Tangent ↔ Global Para-Kähler Bridge:**
In the positive/negative corner splitting `x = x₊ + x₋`, `traceForm` equals `paraMetric τ 1`
and `symplecticForm` equals `paraSymp τ 1`. -/
theorem traceForm_eq_paraMetric {R : Type*} [AddCommGroup R] (τ : B →+ R)
    (hcyc : ∀ a b : B, τ (a * b) = τ (b * a)) (p : B) (hp : p * p = p)
    (x y : tangentSpace p) :
    traceForm τ p x y =
      paraMetric τ 1 ((posPart p hp x.val).val, (negPart p hp x.val).val)
        ((posPart p hp y.val).val, (negPart p hp y.val).val) := by
  have hx := tangent_eq_posPart_add_negPart p hp x
  have hy := tangent_eq_posPart_add_negPart p hp y
  have hpp : (posPart p hp x.val).val * (posPart p hp y.val).val = 0 := by
    change (p * x.val * (1 - p)) * (p * y.val * (1 - p)) = 0
    calc (p * x.val * (1 - p)) * (p * y.val * (1 - p))
        = p * x.val * ((1 - p) * p) * y.val * (1 - p) := by noncomm_ring
      _ = 0 := by
          have hqp : (1 - p) * p = 0 := by noncomm_ring [hp]
          rw [hqp, mul_zero, zero_mul, zero_mul]
  have hnn : (negPart p hp x.val).val * (negPart p hp y.val).val = 0 := by
    change ((1 - p) * x.val * p) * ((1 - p) * y.val * p) = 0
    calc ((1 - p) * x.val * p) * ((1 - p) * y.val * p)
        = (1 - p) * x.val * (p * (1 - p)) * y.val * p := by noncomm_ring
      _ = 0 := by
          have hpq : p * (1 - p) = 0 := by noncomm_ring [hp]
          rw [hpq, mul_zero, zero_mul, zero_mul]
  calc traceForm τ p x y
      = traceForm τ p (posPart p hp x.val + negPart p hp x.val)
          (posPart p hp y.val + negPart p hp y.val) := by rw [hx, hy]
    _ = τ ((posPart p hp x.val).val * (posPart p hp y.val).val) +
          τ ((posPart p hp x.val).val * (negPart p hp y.val).val) +
          (τ ((negPart p hp x.val).val * (posPart p hp y.val).val) +
          τ ((negPart p hp x.val).val * (negPart p hp y.val).val)) := by
          simp only [map_add, AddMonoidHom.add_apply, traceForm_apply]
          abel
    _ = τ ((posPart p hp x.val).val * (negPart p hp y.val).val) +
          τ ((posPart p hp y.val).val * (negPart p hp x.val).val) := by
          rw [hpp, hnn, map_zero, zero_add, add_zero, hcyc (negPart p hp x.val).val _]
    _ = paraMetric τ 1 ((posPart p hp x.val).val, (negPart p hp x.val).val)
          ((posPart p hp y.val).val, (negPart p hp y.val).val) := by
          simp only [paraMetric, paraHessian, one_mul, mul_one]

theorem symplecticForm_eq_paraSymp {R : Type*} [AddCommGroup R] (τ : B →+ R)
    (hcyc : ∀ a b : B, τ (a * b) = τ (b * a)) (p : B) (hp : p * p = p)
    (x y : tangentSpace p) :
    symplecticForm τ p hp x y =
      paraSymp τ 1 ((posPart p hp x.val).val, (negPart p hp x.val).val)
        ((posPart p hp y.val).val, (negPart p hp y.val).val) := by
  have hx := tangent_eq_posPart_add_negPart p hp x
  have hy := tangent_eq_posPart_add_negPart p hp y
  have hKpos := paraMap_positive p hp (posPart p hp x.val) (posPart_mem_positiveTangent p hp x.val)
  have hKneg := paraMap_negative p hp (negPart p hp x.val) (negPart_mem_negativeTangent p hp x.val)
  have hpp : (posPart p hp x.val).val * (posPart p hp y.val).val = 0 := by
    change (p * x.val * (1 - p)) * (p * y.val * (1 - p)) = 0
    calc (p * x.val * (1 - p)) * (p * y.val * (1 - p))
        = p * x.val * ((1 - p) * p) * y.val * (1 - p) := by noncomm_ring
      _ = 0 := by
          have hqp : (1 - p) * p = 0 := by noncomm_ring [hp]
          rw [hqp, mul_zero, zero_mul, zero_mul]
  have hnn : (negPart p hp x.val).val * (negPart p hp y.val).val = 0 := by
    change ((1 - p) * x.val * p) * ((1 - p) * y.val * p) = 0
    calc ((1 - p) * x.val * p) * ((1 - p) * y.val * p)
        = (1 - p) * x.val * (p * (1 - p)) * y.val * p := by noncomm_ring
      _ = 0 := by
          have hpq : p * (1 - p) = 0 := by noncomm_ring [hp]
          rw [hpq, mul_zero, zero_mul, zero_mul]
  have hK : paraMap p hp (posPart p hp x.val + negPart p hp x.val) =
      posPart p hp x.val - negPart p hp x.val := by
    rw [map_add, hKpos, hKneg, sub_eq_add_neg]
  calc symplecticForm τ p hp x y
      = traceForm τ p (paraMap p hp (posPart p hp x.val + negPart p hp x.val))
          (posPart p hp y.val + negPart p hp y.val) := by rw [hx, hy]; rfl
    _ = traceForm τ p (posPart p hp x.val - negPart p hp x.val)
          (posPart p hp y.val + negPart p hp y.val) := by rw [hK]
    _ = τ ((posPart p hp x.val).val * (posPart p hp y.val).val) +
          τ ((posPart p hp x.val).val * (negPart p hp y.val).val) -
          (τ ((negPart p hp x.val).val * (posPart p hp y.val).val) +
          τ ((negPart p hp x.val).val * (negPart p hp y.val).val)) := by
          simp only [map_sub, map_add, AddMonoidHom.sub_apply, traceForm_apply]
          abel
    _ = τ ((posPart p hp x.val).val * (negPart p hp y.val).val) -
          τ ((posPart p hp y.val).val * (negPart p hp x.val).val) := by
          rw [hpp, hnn, map_zero, zero_add, add_zero, hcyc (negPart p hp x.val).val _]
    _ = paraSymp τ 1 ((posPart p hp x.val).val, (negPart p hp x.val).val)
          ((posPart p hp y.val).val, (negPart p hp y.val).val) := by
          simp only [paraSymp, paraHessian, one_mul, mul_one]

end RingPeirce

section StarPeirce

variable {B : Type*} [Ring B] [StarRing B]

/-- Involution `star` preserves `tangentSpace p` for any self-adjoint idempotent `star p = p`. -/
def starTangent (p : B) (hps : star p = p) : tangentSpace p →+ tangentSpace p where
  toFun x := ⟨star x.val, by
    change p * star x.val + star x.val * p = star x.val
    calc p * star x.val + star x.val * p
        = star x.val * star p + star p * star x.val := by rw [hps, add_comm]
      _ = star (p * x.val + x.val * p) := by simp only [star_add, star_mul]
      _ = star x.val := by rw [(mem_tangentSpace p x.val).mp x.property]⟩
  map_zero' := by apply Subtype.ext; simp
  map_add' x y := by apply Subtype.ext; simp

@[simp] theorem starTangent_val (p : B) (hps : star p = p) (x : tangentSpace p) :
    (starTangent p hps x).val = star x.val := rfl

theorem paraMap_starTangent (p : B) (hp : p * p = p) (hps : star p = p) (x : tangentSpace p) :
    paraMap p hp (starTangent p hps x) = -(starTangent p hps (paraMap p hp x)) := by
  apply Subtype.ext
  change p * star x.val - star x.val * p = -star (p * x.val - x.val * p)
  simp only [star_sub, star_mul, hps]
  abel

theorem starTangent_positive_iff_negative (p : B) (hps : star p = p) (x : tangentSpace p) :
    starTangent p hps x ∈ positiveTangent p ↔ x ∈ negativeTangent p := by
  simp only [mem_positiveTangent, mem_negativeTangent, starTangent_val]
  constructor
  · intro h
    have hs := congrArg star h
    simpa only [star_mul, star_sub, star_one, star_star, hps, mul_assoc] using hs
  · intro h
    have hs := congrArg star h
    simpa only [star_mul, star_sub, star_one, hps, mul_assoc] using hs

theorem selfAdjoint_negPart_eq_star_posPart (p : B) (hp : p * p = p) (hps : star p = p)
    {x : tangentSpace p} (hx : star x.val = x.val) :
    (negPart p hp x.val).val = star (posPart p hp x.val).val := by
  change (1 - p) * x.val * p = star (p * x.val * (1 - p))
  simp only [star_mul, star_sub, star_one, hps, hx, mul_assoc]

end StarPeirce

section MatrixThreeSliceWitness

open Matrix

private def p₀Mat : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
private def e₂Mat : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
private def I₂Mat : Matrix (Fin 2) (Fin 2) ℂ := Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)

private lemma e₂Mat_star : star e₂Mat = !![(0 : ℂ), 0; 1, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [e₂Mat, Matrix.star_apply]

private lemma I₂Mat_mul_e₂Mat : I₂Mat * e₂Mat = !![(0 : ℂ), Complex.I; 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [I₂Mat, e₂Mat, Matrix.mul_apply, Fin.sum_univ_two]

private lemma Ie₂Mat_star : star (I₂Mat * e₂Mat) = !![(0 : ℂ), 0; -Complex.I, 0] := by
  rw [I₂Mat_mul_e₂Mat]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.star_apply]

private lemma p₀Mat_idemp : p₀Mat * p₀Mat = p₀Mat := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [p₀Mat, Matrix.mul_apply, Fin.sum_univ_two]

private lemma p₀Mat_star : star p₀Mat = p₀Mat := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [p₀Mat, Matrix.star_apply]

private lemma one_sub_p₀Mat : (1 : Matrix (Fin 2) (Fin 2) ℂ) - p₀Mat = !![0, 0; 0, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [p₀Mat]

private lemma I₂Mat_star : star I₂Mat = -I₂Mat := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [I₂Mat, Matrix.star_apply]

private lemma e₂Mat_mem_tangent : e₂Mat + star e₂Mat ∈ tangentSpace p₀Mat := by
  rw [mem_tangentSpace, e₂Mat_star]
  ext i j; fin_cases i <;> fin_cases j <;> simp [p₀Mat, e₂Mat]

private lemma Ie₂Mat_mem_tangent :
    I₂Mat * e₂Mat + star (I₂Mat * e₂Mat) ∈ tangentSpace p₀Mat := by
  rw [mem_tangentSpace, Ie₂Mat_star, I₂Mat_mul_e₂Mat]
  ext i j; fin_cases i <;> fin_cases j <;> simp [p₀Mat]

/-- **Concrete `Matrix (Fin 2) (Fin 2) ℂ` Three-Slice Separation Witness** using the genuine
cyclic matrix trace `Matrix.traceAddMonoidHom (Fin 2) ℂ`:
1. Slice 1 (Real Fisher–Rao diagonal graph): `paraSymp = 0`.
2. Slice 2 (Kähler–Bergman Hermitian slice `d = +star c`): `paraSymp = -2 * Complex.I ≠ 0`, and
   `PeirceTangentNC.symplecticForm` on the Hermitian tangents `x₁ = e₂ + e₂⋆`, `x₂ = (I e₂) + (I e₂)⋆`
   also evaluates to `-2 * Complex.I ≠ 0`.
3. Slice 3 (Elliptic Quillen `d = -star c`): denominator flips to `1 + e₂ * star e₂` and
   `paraSymp` negates to `2 * Complex.I`. -/
theorem three_slice_matrix_separation (U δX₁ δX₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    let τ := Matrix.traceAddMonoidHom (Fin 2) ℂ
    let x₁ : tangentSpace p₀Mat := ⟨e₂Mat + star e₂Mat, e₂Mat_mem_tangent⟩
    let x₂ : tangentSpace p₀Mat := ⟨I₂Mat * e₂Mat + star (I₂Mat * e₂Mat), Ie₂Mat_mem_tangent⟩
    paraSymp τ U (δX₁, δX₁) (δX₂, δX₂) = 0 ∧
    paraSymp τ 1 (e₂Mat, star e₂Mat) (I₂Mat * e₂Mat, star (I₂Mat * e₂Mat)) = -2 * Complex.I ∧
    paraSymp τ 1 (e₂Mat, star e₂Mat) (I₂Mat * e₂Mat, star (I₂Mat * e₂Mat)) ≠ 0 ∧
    (star p₀Mat = p₀Mat ∧ star x₁.val = x₁.val ∧ star x₂.val = x₂.val) ∧
    symplecticForm τ p₀Mat p₀Mat_idemp x₁ x₂ = -2 * Complex.I ∧
    symplecticForm τ p₀Mat p₀Mat_idemp x₁ x₂ ≠ 0 ∧
    (1 - e₂Mat * (-star e₂Mat) = 1 + e₂Mat * star e₂Mat ∧
      paraSymp τ 1 (e₂Mat, -star e₂Mat) (I₂Mat * e₂Mat, -star (I₂Mat * e₂Mat)) =
        2 * Complex.I) := by
  intro τ x₁ x₂
  have hcyc : ∀ a b : Matrix (Fin 2) (Fin 2) ℂ, τ (a * b) = τ (b * a) :=
    fun a b => Matrix.trace_mul_comm a b
  have hSlice1 : paraSymp τ U (δX₁, δX₁) (δX₂, δX₂) = 0 :=
    paraSymp_diag_graph τ hcyc U δX₁ δX₂
  have htr : τ (I₂Mat * (e₂Mat * star e₂Mat)) = Complex.I := by
    rw [e₂Mat_star]
    simp [τ, I₂Mat, e₂Mat, Matrix.trace, Matrix.diag]
  have hSlice2_para :
      paraSymp τ 1 (e₂Mat, star e₂Mat) (I₂Mat * e₂Mat, star (I₂Mat * e₂Mat)) = -2 * Complex.I := by
    rw [paraSymp_conj_slice_skew_witness τ hcyc I₂Mat_star e₂Mat, htr, two_zsmul,
      ← two_mul, neg_mul]
  have hne : (-2 * Complex.I : ℂ) ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    norm_num at him
  have hx1_sa : star x₁.val = x₁.val := by
    change star (e₂Mat + star e₂Mat) = e₂Mat + star e₂Mat
    simp only [star_add, star_star, add_comm]
  have hx2_sa : star x₂.val = x₂.val := by
    change star (I₂Mat * e₂Mat + star (I₂Mat * e₂Mat)) = I₂Mat * e₂Mat + star (I₂Mat * e₂Mat)
    simp only [star_add, star_star, add_comm]
  have hpos1 : posPart p₀Mat p₀Mat_idemp x₁.val = ⟨e₂Mat, by
      rw [mem_tangentSpace]
      ext i j; fin_cases i <;> fin_cases j <;> simp [p₀Mat, e₂Mat]⟩ := by
    apply Subtype.ext
    change p₀Mat * (e₂Mat + star e₂Mat) * (1 - p₀Mat) = e₂Mat
    rw [e₂Mat_star, one_sub_p₀Mat]
    ext i j; fin_cases i <;> fin_cases j <;> simp [p₀Mat, e₂Mat]
  have hneg1 : negPart p₀Mat p₀Mat_idemp x₁.val = ⟨star e₂Mat, by
      rw [mem_tangentSpace, e₂Mat_star]
      ext i j; fin_cases i <;> fin_cases j <;> simp [p₀Mat]⟩ := by
    apply Subtype.ext
    change (1 - p₀Mat) * (e₂Mat + star e₂Mat) * p₀Mat = star e₂Mat
    rw [e₂Mat_star, one_sub_p₀Mat]
    ext i j; fin_cases i <;> fin_cases j <;> simp [p₀Mat, e₂Mat]
  have hpos2 : posPart p₀Mat p₀Mat_idemp x₂.val = ⟨I₂Mat * e₂Mat, by
      rw [mem_tangentSpace, I₂Mat_mul_e₂Mat]
      ext i j; fin_cases i <;> fin_cases j <;> simp [p₀Mat]⟩ := by
    apply Subtype.ext
    change p₀Mat * (I₂Mat * e₂Mat + star (I₂Mat * e₂Mat)) * (1 - p₀Mat) = I₂Mat * e₂Mat
    rw [Ie₂Mat_star, I₂Mat_mul_e₂Mat, one_sub_p₀Mat]
    ext i j; fin_cases i <;> fin_cases j <;> simp [p₀Mat]
  have hneg2 : negPart p₀Mat p₀Mat_idemp x₂.val = ⟨star (I₂Mat * e₂Mat), by
      rw [mem_tangentSpace, Ie₂Mat_star]
      ext i j; fin_cases i <;> fin_cases j <;> simp [p₀Mat]⟩ := by
    apply Subtype.ext
    change (1 - p₀Mat) * (I₂Mat * e₂Mat + star (I₂Mat * e₂Mat)) * p₀Mat = star (I₂Mat * e₂Mat)
    rw [Ie₂Mat_star, I₂Mat_mul_e₂Mat, one_sub_p₀Mat]
    ext i j; fin_cases i <;> fin_cases j <;> simp [p₀Mat]
  have hSlice2_symp : symplecticForm τ p₀Mat p₀Mat_idemp x₁ x₂ = -2 * Complex.I := by
    rw [symplecticForm_eq_paraSymp τ hcyc p₀Mat p₀Mat_idemp x₁ x₂,
      hpos1, hneg1, hpos2, hneg2]
    exact hSlice2_para
  have hSlice3 := cayley_quillen_sign_flip τ 1 e₂Mat e₂Mat (I₂Mat * e₂Mat)
  refine ⟨hSlice1, hSlice2_para, ?_, ⟨p₀Mat_star, hx1_sa, hx2_sa⟩, hSlice2_symp, ?_,
    hSlice3.1.1, ?_⟩
  · rw [hSlice2_para]; exact hne
  · rw [hSlice2_symp]; exact hne
  · rw [hSlice3.2.2, hSlice2_para]; ring

end MatrixThreeSliceWitness

end PeirceTangentNC

end PeirceTangentNC

end InfoGeometry.Canonical.MatrixPeirceZorn.PeirceTangentParaHermitian
