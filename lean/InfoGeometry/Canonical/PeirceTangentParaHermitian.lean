/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.MatrixPeirceZorn.MatrixGeometry
import InfoGeometry.Core.PeirceMatrixPerfectPairing
import InfoGeometry.Canonical.LieJordanMatrixGeometry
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

end InfoGeometry.Canonical.MatrixPeirceZorn.PeirceTangentParaHermitian
