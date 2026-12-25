/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Lie.CompactZornLieAndGeometry
import InfoGeometry.Projective.KleinQuadric
import Mathlib.Algebra.Lie.Cochain
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Channelwise Plücker CE Closure, Native Scalar Cohomology Quotient & Skeletal Obstruction

1. **Channelwise Plücker factorization over an arbitrary `CommRing R`**:
   - Identifies each spatial channel `(vᵢ × vⱼ)_k` of four vectors `v : Fin 4 → ZornVec3 R` with
     the existing `InfoGeometry.Projective.Plucker6 R` quadric `kleinQ`.
   - Proves `sixTermCE_vol_factorization`:
     `sixTermCE_ring (fun x y z => c * volR x y z) v = 4 * c * ∑ k : Fin 3, kleinQ (channelPlucker v k)`
     and `sixTermCE_cartan_factorization` before invoking `kleinQ_channelPlucker`.
2. **Native scalar Chevalley–Eilenberg quotient (`H³_CE(Compact; ℝ) ≃ₗ[ℝ] ℝ`)**:
   - Uses Mathlib's `LieModule.Cohomology.d₁₂` (`differential1`) and `d₂₃` (`differential2`), plus
     the six-term degree-3 alternating differential `differential3`.
   - Proves both primitive inverse laws `differential1_twoPrimitive` and
     `twoPrimitive_differential1`, and vanishing `differential2_eq_zero`, `differential3_eq_zero`.
   - Constructs `ThirdCohomology := ThreeCocycle ⧸ LinearMap.range boundaryToCycles`, proves
     `thirdCohomologyEquiv_cartanClass : thirdCohomologyEquiv cartanClass = -4`, and
     `cartanClass_ne_zero`.
3. **Fixed skeletal central Lie 2-algebra obstruction (`cartanExtension_not_equivalent_split`)**.
-/

noncomputable section

namespace InfoGeometry.Lie.CompactZornUnified

open scoped BigOperators
open InfoGeometry.Algebra
open InfoGeometry.Projective.KleinQuadric

/-! ## 1. Channelwise Plücker Factorization over Any Commutative Ring -/

/-- `[kernel_verified]`: Ring-level cross product bracket `-2 • (x × y)`. -/
def compactBracketR {R : Type*} [CommRing R] (x y : ZornVec3 R) : ZornVec3 R :=
  fun i => -2 * ZornVec3.cross x y i

/-- `[kernel_verified]`: Ring-level volume form `x · (y × z)`. -/
def volR {R : Type*} [CommRing R] (x y z : ZornVec3 R) : R :=
  ZornVec3.dot x (ZornVec3.cross y z)

/-- `[kernel_verified]`: Six-term scalar Chevalley–Eilenberg degree-3 differential expression on
`Fin 4 → ZornVec3 R`. -/
def sixTermCE_ring {R : Type*} [CommRing R]
    (h : ZornVec3 R → ZornVec3 R → ZornVec3 R → R) (v : Fin 4 → ZornVec3 R) : R :=
  -h (compactBracketR (v 0) (v 1)) (v 2) (v 3)
  + h (compactBracketR (v 0) (v 2)) (v 1) (v 3)
  - h (compactBracketR (v 0) (v 3)) (v 1) (v 2)
  - h (compactBracketR (v 1) (v 2)) (v 0) (v 3)
  + h (compactBracketR (v 1) (v 3)) (v 0) (v 2)
  - h (compactBracketR (v 2) (v 3)) (v 0) (v 1)

/-- `[kernel_verified]`: Six cross-product Plücker coordinates in spatial channel `k : Fin 3`. -/
def channelPlucker {R : Type*} [CommRing R] (v : Fin 4 → ZornVec3 R) (k : Fin 3) : Plucker6 R where
  p01 := ZornVec3.cross (v 0) (v 1) k
  p02 := ZornVec3.cross (v 0) (v 2) k
  p03 := ZornVec3.cross (v 0) (v 3) k
  p12 := ZornVec3.cross (v 1) (v 2) k
  p13 := ZornVec3.cross (v 1) (v 3) k
  p23 := ZornVec3.cross (v 2) (v 3) k

theorem channel_eq_pluckerLine {R : Type*} [CommRing R] (v : Fin 4 → ZornVec3 R) (k : Fin 3) :
    let idx₁ : Fin 3 := ⟨(k.1 + 1) % 3, Nat.mod_lt _ (by decide)⟩
    let idx₂ : Fin 3 := ⟨(k.1 + 2) % 3, Nat.mod_lt _ (by decide)⟩
    let r₁ : Fin 4 → R := fun a => v a idx₁
    let r₂ : Fin 4 → R := fun a => v a idx₂
    channelPlucker v k =
      { p01 := r₁ 0 * r₂ 1 - r₁ 1 * r₂ 0
        p02 := r₁ 0 * r₂ 2 - r₁ 2 * r₂ 0
        p03 := r₁ 0 * r₂ 3 - r₁ 3 * r₂ 0
        p12 := r₁ 1 * r₂ 2 - r₁ 2 * r₂ 1
        p13 := r₁ 1 * r₂ 3 - r₁ 3 * r₂ 1
        p23 := r₁ 2 * r₂ 3 - r₁ 3 * r₂ 2 } := by
  fin_cases k <;> ext <;> simp [channelPlucker, ZornVec3.cross] <;> ring

theorem kleinQ_channelPlucker {R : Type*} [CommRing R] (v : Fin 4 → ZornVec3 R) (k : Fin 3) :
    Plucker6.kleinQ (channelPlucker v k) = 0 := by
  fin_cases k <;> simp [Plucker6.kleinQ, channelPlucker, ZornVec3.cross] <;> ring

/-- `[kernel_verified]`: Exact factorization of the six-term CE closure of `c • volR` through
the three spatial Klein–Plücker channels BEFORE vanishing (over any commutative ring). -/
theorem sixTermCE_vol_factorization {R : Type*} [CommRing R] (c : R) (v : Fin 4 → ZornVec3 R) :
    sixTermCE_ring (fun x y z => c * volR x y z) v =
      4 * c * ∑ k : Fin 3, Plucker6.kleinQ (channelPlucker v k) := by
  simp [sixTermCE_ring, compactBracketR, volR, ZornVec3.dot, ZornVec3.cross,
    Fin.sum_univ_three, Plucker6.kleinQ, channelPlucker]
  ring

theorem sixTermCE_cartan_factorization {R : Type*} [CommRing R] (v : Fin 4 → ZornVec3 R) :
    sixTermCE_ring (fun x y z => (-4 : R) * volR x y z) v =
      -16 * ∑ k : Fin 3, Plucker6.kleinQ (channelPlucker v k) := by
  rw [sixTermCE_vol_factorization]
  ring

theorem sixTermCE_vol_eq_zero {R : Type*} [CommRing R] (c : R) (v : Fin 4 → ZornVec3 R) :
    sixTermCE_ring (fun x y z => c * volR x y z) v = 0 := by
  rw [sixTermCE_vol_factorization]
  have hsum : (∑ k : Fin 3, Plucker6.kleinQ (channelPlucker v k)) = 0 :=
    Finset.sum_eq_zero fun k _ => kleinQ_channelPlucker v k
  rw [hsum, mul_zero]

/-! ## 2. Native Scalar Chevalley–Eilenberg Quotient `H³_CE(Compact; ℝ)` -/

instance : Bracket Compact ℝ := ⟨fun _ _ => 0⟩

instance : LieRingModule Compact ℝ where
  add_lie _ _ _ := by change (0 : ℝ) = 0 + 0; ring
  lie_add _ _ _ := by change (0 : ℝ) = 0 + 0; ring
  leibniz_lie _ _ _ := by change (0 : ℝ) = 0 + 0; ring

instance : LieModule ℝ Compact ℝ where
  smul_lie _ _ _ := by change (0 : ℝ) = _ • 0; simp
  lie_smul _ _ _ := by change (0 : ℝ) = _ • 0; simp

instance : LieModule.IsTrivial Compact ℝ where
  trivial _ _ := rfl

open LieModule.Cohomology

/-- `[kernel_verified]`: Native Mathlib scalar degree-1 cochain space on `Compact`. -/
abbrev OneCochain := oneCochain ℝ Compact ℝ

/-- `[kernel_verified]`: Native Mathlib scalar degree-2 cochain space on `Compact`. -/
abbrev TwoCochain : Type := ↑(twoCochain ℝ Compact ℝ)

/-- `[kernel_verified]`: Native alternating 3-cochain space `⋀³(Compact; ℝ)`. -/
abbrev ThreeCochain := AlternatingMap ℝ Compact ℝ (Fin 3)

/-- `[kernel_verified]`: Native alternating 4-cochain space `⋀⁴(Compact; ℝ)`. -/
abbrev FourCochain := AlternatingMap ℝ Compact ℝ (Fin 4)

/-- `[kernel_verified]`: Degree-1 CE differential `d₁₂`. -/
def differential1 : OneCochain →ₗ[ℝ] TwoCochain := d₁₂ ℝ Compact ℝ

/-- `[kernel_verified]`: Explicit primitive inverse `q ↦ f_q` in degree 1. -/
def twoPrimitive : TwoCochain →ₗ[ℝ] OneCochain where
  toFun q :=
    { toFun := fun x =>
        (1 / 2 : ℝ) *
          (q (e 1) (e 2) * x 0 +
           q (e 2) (e 0) * x 1 +
           q (e 0) (e 1) * x 2)
      map_add' := fun x y => by simp only [Compact.add_apply]; ring
      map_smul' := fun r x => by simp only [Compact.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  map_add' q₁ q₂ := by
    ext x
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, add_apply_apply]
    ring
  map_smul' r q := by
    ext x
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_apply_apply,
      smul_eq_mul, RingHom.id_apply]
    ring

lemma twoCochain_basis_decomp (q : TwoCochain) (x y : Compact) :
    q x y =
      q (e 1) (e 2) * (x 1 * y 2 - x 2 * y 1) +
      q (e 2) (e 0) * (x 2 * y 0 - x 0 * y 2) +
      q (e 0) (e 1) * (x 0 * y 1 - x 1 * y 0) := by
  have hx : x = x 0 • e 0 + x 1 • e 1 + x 2 • e 2 := by
    ext i; fin_cases i <;> simp
  have hy : y = y 0 • e 0 + y 1 • e 1 + y 2 • e 2 := by
    ext i; fin_cases i <;> simp
  have h10 : q (e 1) (e 0) = -q (e 0) (e 1) := by
    have h : q.1 (e 0 + e 1) (e 0 + e 1) = 0 := q.2 (e 0 + e 1)
    have h0 : q.1 (e 0) (e 0) = 0 := q.2 (e 0)
    have h1 : q.1 (e 1) (e 1) = 0 := q.2 (e 1)
    simp only [map_add, LinearMap.add_apply] at h
    have h0' : (q : Compact →ₗ[ℝ] Compact →ₗ[ℝ] ℝ) (e 0) (e 0) = 0 := h0
    have h1' : (q : Compact →ₗ[ℝ] Compact →ₗ[ℝ] ℝ) (e 1) (e 1) = 0 := h1
    change (q : Compact →ₗ[ℝ] Compact →ₗ[ℝ] ℝ) (e 1) (e 0) =
      -((q : Compact →ₗ[ℝ] Compact →ₗ[ℝ] ℝ) (e 0) (e 1))
    linarith
  have h21 : q (e 2) (e 1) = -q (e 1) (e 2) := by
    have h : q.1 (e 1 + e 2) (e 1 + e 2) = 0 := q.2 (e 1 + e 2)
    have h1 : q.1 (e 1) (e 1) = 0 := q.2 (e 1)
    have h2 : q.1 (e 2) (e 2) = 0 := q.2 (e 2)
    simp only [map_add, LinearMap.add_apply] at h
    have h1' : (q : Compact →ₗ[ℝ] Compact →ₗ[ℝ] ℝ) (e 1) (e 1) = 0 := h1
    have h2' : (q : Compact →ₗ[ℝ] Compact →ₗ[ℝ] ℝ) (e 2) (e 2) = 0 := h2
    change (q : Compact →ₗ[ℝ] Compact →ₗ[ℝ] ℝ) (e 2) (e 1) =
      -((q : Compact →ₗ[ℝ] Compact →ₗ[ℝ] ℝ) (e 1) (e 2))
    linarith
  have h02 : q (e 0) (e 2) = -q (e 2) (e 0) := by
    have h : q.1 (e 2 + e 0) (e 2 + e 0) = 0 := q.2 (e 2 + e 0)
    have h2 : q.1 (e 2) (e 2) = 0 := q.2 (e 2)
    have h0 : q.1 (e 0) (e 0) = 0 := q.2 (e 0)
    simp only [map_add, LinearMap.add_apply] at h
    have h2' : (q : Compact →ₗ[ℝ] Compact →ₗ[ℝ] ℝ) (e 2) (e 2) = 0 := h2
    have h0' : (q : Compact →ₗ[ℝ] Compact →ₗ[ℝ] ℝ) (e 0) (e 0) = 0 := h0
    change (q : Compact →ₗ[ℝ] Compact →ₗ[ℝ] ℝ) (e 0) (e 2) =
      -((q : Compact →ₗ[ℝ] Compact →ₗ[ℝ] ℝ) (e 2) (e 0))
    linarith
  have h00 : q (e 0) (e 0) = 0 := q.2 (e 0)
  have h11 : q (e 1) (e 1) = 0 := q.2 (e 1)
  have h22 : q (e 2) (e 2) = 0 := q.2 (e 2)
  conv_lhs => rw [hx, hy]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    h00, h11, h22, h10, h21, h02]
  ring

theorem differential1_twoPrimitive (q : TwoCochain) :
    differential1 (twoPrimitive q) = q := by
  apply Subtype.ext
  ext x y
  show d₁₂ ℝ Compact ℝ (twoPrimitive q) x y = q x y
  rw [d₁₂_apply_apply_ofTrivial, twoCochain_basis_decomp q x y]
  simp [twoPrimitive, bracket_apply, crossC_zero, crossC_one, crossC_two]
  ring

theorem twoPrimitive_differential1 (f : OneCochain) :
    twoPrimitive (differential1 f) = f := by
  ext x
  have hx : x = x 0 • e 0 + x 1 • e 1 + x 2 • e 2 := by
    ext i; fin_cases i <;> simp
  have hf_exp : f x =
      x 0 * f (e 0) + x 1 * f (e 1) + x 2 * f (e 2) := by
    conv_lhs => rw [hx]
    simp only [map_add, map_smul, smul_eq_mul]
  rw [hf_exp]
  simp only [twoPrimitive, differential1, LinearMap.coe_mk, AddHom.coe_mk,
    d₁₂_apply_apply_ofTrivial]
  have hb12 : ⁅e (1 : Fin 3), e 2⁆ = (-2 : ℝ) • e 0 := by
    ext i; fin_cases i <;> simp [bracket_apply, crossC_zero, crossC_one, crossC_two, e_apply]
  have hb20 : ⁅e (2 : Fin 3), e 0⁆ = (-2 : ℝ) • e 1 := by
    ext i; fin_cases i <;> simp [bracket_apply, crossC_zero, crossC_one, crossC_two, e_apply]
  have hb01 : ⁅e (0 : Fin 3), e 1⁆ = (-2 : ℝ) • e 2 := by
    ext i; fin_cases i <;> simp [bracket_apply, crossC_zero, crossC_one, crossC_two, e_apply]
  rw [hb12, hb20, hb01]
  simp only [map_smul, smul_eq_mul]
  ring

theorem native_d23_eq_zero (q : TwoCochain) (x y z : Compact) :
    d₂₃ ℝ Compact ℝ q x y z = 0 := by
  have hcomp := congrArg (fun φ => φ (twoPrimitive q) x y z)
    (d₂₃_comp_d₁₂ (R := ℝ) (L := Compact) (M := ℝ))
  simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hcomp
  change d₂₃ ℝ Compact ℝ (differential1 (twoPrimitive q)) x y z = 0 at hcomp
  rw [differential1_twoPrimitive] at hcomp
  exact hcomp

/-- `[kernel_verified]`: Degree-2 CE differential `d₂₃` bundled as a linear map into
`ThreeCochain`. -/
def differential2 : TwoCochain →ₗ[ℝ] ThreeCochain where
  toFun q :=
    { toFun := fun v => d₂₃ ℝ Compact ℝ q (v 0) (v 1) (v 2)
      map_update_add' := fun v i x y => by
        rw [native_d23_eq_zero, native_d23_eq_zero, native_d23_eq_zero, add_zero]
      map_update_smul' := fun v i c x => by
        rw [native_d23_eq_zero, native_d23_eq_zero, smul_zero]
      map_eq_zero_of_eq' := fun v _ _ _ _ => native_d23_eq_zero q (v 0) (v 1) (v 2) }
  map_add' q₁ q₂ := by
    ext v
    change d₂₃ ℝ Compact ℝ (q₁ + q₂) (v 0) (v 1) (v 2) =
      d₂₃ ℝ Compact ℝ q₁ (v 0) (v 1) (v 2) + d₂₃ ℝ Compact ℝ q₂ (v 0) (v 1) (v 2)
    rw [native_d23_eq_zero, native_d23_eq_zero, native_d23_eq_zero, add_zero]
  map_smul' r q := by
    ext v
    change d₂₃ ℝ Compact ℝ (r • q) (v 0) (v 1) (v 2) =
      r * d₂₃ ℝ Compact ℝ q (v 0) (v 1) (v 2)
    rw [native_d23_eq_zero, native_d23_eq_zero, mul_zero]

theorem differential2_eq_native (q : TwoCochain) (v : Fin 3 → Compact) :
    differential2 q v = d₂₃ ℝ Compact ℝ q (v 0) (v 1) (v 2) := rfl

@[simp]
theorem differential2_eq_zero : differential2 = 0 := by
  ext q v
  exact native_d23_eq_zero q (v 0) (v 1) (v 2)

/-- `[kernel_verified]`: Standard Euclidean basis triple `![e₀, e₁, e₂]` on `Compact`. -/
def basisTriple : Fin 3 → Compact := ![e 0, e 1, e 2]

lemma alt_eq01 (f : ThreeCochain) (x y : Compact) : f ![x, x, y] = 0 :=
  f.map_eq_zero_of_eq (i := 0) (j := 1) ![x, x, y] rfl (by decide)

lemma alt_eq02 (f : ThreeCochain) (x y : Compact) : f ![x, y, x] = 0 :=
  f.map_eq_zero_of_eq (i := 0) (j := 2) ![x, y, x] rfl (by decide)

lemma alt_eq12 (f : ThreeCochain) (x y : Compact) : f ![x, y, y] = 0 :=
  f.map_eq_zero_of_eq (i := 1) (j := 2) ![x, y, y] rfl (by decide)

lemma threeCochain_basis_perm (f : ThreeCochain) (a b c : Fin 3) :
    f ![e a, e b, e c] =
      vol (e a) (e b) (e c) * f basisTriple := by
  have hswap01 : ∀ x y z : Compact, f ![y, x, z] = -f ![x, y, z] := fun x y z => by
    have h := f.map_swap (v := ![x, y, z]) (by decide : (0 : Fin 3) ≠ 1)
    have hfun : (![x, y, z] ∘ ⇑(Equiv.swap (0 : Fin 3) 1)) = ![y, x, z] := by
      funext i; fin_cases i <;> rfl
    rw [hfun] at h
    simpa [Units.smul_def] using h
  have hswap12 : ∀ x y z : Compact, f ![x, z, y] = -f ![x, y, z] := fun x y z => by
    have h := f.map_swap (v := ![x, y, z]) (by decide : (1 : Fin 3) ≠ 2)
    have hfun : (![x, y, z] ∘ ⇑(Equiv.swap (1 : Fin 3) 2)) = ![x, z, y] := by
      funext i; fin_cases i <;> rfl
    rw [hfun] at h
    simpa [Units.smul_def] using h
  have hswap02 : ∀ x y z : Compact, f ![z, y, x] = -f ![x, y, z] := fun x y z => by
    have h := f.map_swap (v := ![x, y, z]) (by decide : (0 : Fin 3) ≠ 2)
    have hfun : (![x, y, z] ∘ ⇑(Equiv.swap (0 : Fin 3) 2)) = ![z, y, x] := by
      funext i; fin_cases i <;> rfl
    rw [hfun] at h
    simpa [Units.smul_def] using h
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [alt_eq01, alt_eq02, alt_eq12, vol_apply, e_apply, basisTriple] <;>
    first
    | exact hswap12 _ _ _
    | exact hswap01 _ _ _
    | exact hswap02 _ _ _
    | (rw [hswap12 (e 1) (e 0) (e 2), hswap01 (e 0) (e 1) (e 2), neg_neg])
    | (rw [hswap01 (e 0) (e 2) (e 1), hswap12 (e 0) (e 1) (e 2), neg_neg])

lemma threeCochain_map_add0 (f : ThreeCochain) (x₁ x₂ y z : Compact) :
    f ![x₁ + x₂, y, z] = f ![x₁, y, z] + f ![x₂, y, z] := by
  have h := f.map_update_add ![x₁, y, z] 0 x₁ x₂
  have h0 : Function.update ![x₁, y, z] (0 : Fin 3) (x₁ + x₂) = ![x₁ + x₂, y, z] := by
    funext i; fin_cases i <;> rfl
  have h1 : Function.update ![x₁, y, z] (0 : Fin 3) x₁ = ![x₁, y, z] := by
    funext i; fin_cases i <;> rfl
  have h2 : Function.update ![x₁, y, z] (0 : Fin 3) x₂ = ![x₂, y, z] := by
    funext i; fin_cases i <;> rfl
  simpa [h0, h1, h2] using h

lemma threeCochain_map_add1 (f : ThreeCochain) (x y₁ y₂ z : Compact) :
    f ![x, y₁ + y₂, z] = f ![x, y₁, z] + f ![x, y₂, z] := by
  have h := f.map_update_add ![x, y₁, z] 1 y₁ y₂
  have h0 : Function.update ![x, y₁, z] (1 : Fin 3) (y₁ + y₂) = ![x, y₁ + y₂, z] := by
    funext i; fin_cases i <;> rfl
  have h1 : Function.update ![x, y₁, z] (1 : Fin 3) y₁ = ![x, y₁, z] := by
    funext i; fin_cases i <;> rfl
  have h2 : Function.update ![x, y₁, z] (1 : Fin 3) y₂ = ![x, y₂, z] := by
    funext i; fin_cases i <;> rfl
  simpa [h0, h1, h2] using h

lemma threeCochain_map_add2 (f : ThreeCochain) (x y z₁ z₂ : Compact) :
    f ![x, y, z₁ + z₂] = f ![x, y, z₁] + f ![x, y, z₂] := by
  have h := f.map_update_add ![x, y, z₁] 2 z₁ z₂
  have h0 : Function.update ![x, y, z₁] (2 : Fin 3) (z₁ + z₂) = ![x, y, z₁ + z₂] := by
    funext i; fin_cases i <;> rfl
  have h1 : Function.update ![x, y, z₁] (2 : Fin 3) z₁ = ![x, y, z₁] := by
    funext i; fin_cases i <;> rfl
  have h2 : Function.update ![x, y, z₁] (2 : Fin 3) z₂ = ![x, y, z₂] := by
    funext i; fin_cases i <;> rfl
  simpa [h0, h1, h2] using h

lemma threeCochain_map_smul0 (f : ThreeCochain) (c : ℝ) (x y z : Compact) :
    f ![c • x, y, z] = c * f ![x, y, z] := by
  have h := f.map_update_smul ![x, y, z] 0 c x
  have h0 : Function.update ![x, y, z] (0 : Fin 3) (c • x) = ![c • x, y, z] := by
    funext i; fin_cases i <;> rfl
  have h1 : Function.update ![x, y, z] (0 : Fin 3) x = ![x, y, z] := by
    funext i; fin_cases i <;> rfl
  simpa [h0, h1, smul_eq_mul] using h

lemma threeCochain_map_smul1 (f : ThreeCochain) (c : ℝ) (x y z : Compact) :
    f ![x, c • y, z] = c * f ![x, y, z] := by
  have h := f.map_update_smul ![x, y, z] 1 c y
  have h0 : Function.update ![x, y, z] (1 : Fin 3) (c • y) = ![x, c • y, z] := by
    funext i; fin_cases i <;> rfl
  have h1 : Function.update ![x, y, z] (1 : Fin 3) y = ![x, y, z] := by
    funext i; fin_cases i <;> rfl
  simpa [h0, h1, smul_eq_mul] using h

lemma threeCochain_map_smul2 (f : ThreeCochain) (c : ℝ) (x y z : Compact) :
    f ![x, y, c • z] = c * f ![x, y, z] := by
  have h := f.map_update_smul ![x, y, z] 2 c z
  have h0 : Function.update ![x, y, z] (2 : Fin 3) (c • z) = ![x, y, c • z] := by
    funext i; fin_cases i <;> rfl
  have h1 : Function.update ![x, y, z] (2 : Fin 3) z = ![x, y, z] := by
    funext i; fin_cases i <;> rfl
  simpa [h0, h1, smul_eq_mul] using h

theorem threeCochain_eq_smul_vol (f : ThreeCochain) (v : Fin 3 → Compact) :
    f v = f basisTriple * vol (v 0) (v 1) (v 2) := by
  have hv : v = ![v 0, v 1, v 2] := by
    ext i j; fin_cases i <;> rfl
  rw [hv]
  have hx : v 0 = v 0 0 • e 0 + v 0 1 • e 1 + v 0 2 • e 2 := by
    ext i; fin_cases i <;> simp
  have hy : v 1 = v 1 0 • e 0 + v 1 1 • e 1 + v 1 2 • e 2 := by
    ext i; fin_cases i <;> simp
  have hz : v 2 = v 2 0 • e 0 + v 2 1 • e 1 + v 2 2 • e 2 := by
    ext i; fin_cases i <;> simp
  conv_lhs => rw [hx, hy, hz]
  simp [threeCochain_map_add0, threeCochain_map_smul0,
    threeCochain_map_add1, threeCochain_map_smul1,
    threeCochain_map_add2, threeCochain_map_smul2,
    threeCochain_basis_perm, vol_apply, e_apply]
  ring

/-- `[kernel_verified]`: Degree-3 scalar CE differential `d₃` evaluated as the six-term
formula, factored through `sixTermCE_vol_eq_zero` to vanish identically on `ThreeCochain`. -/
theorem sixTermCE_threeCochain_eq_zero (f : ThreeCochain) (v : Fin 4 → Compact) :
    sixTermCE_ring (fun x y z => f ![x, y, z]) v = 0 := by
  have hce : sixTermCE_ring (fun x y z => f ![x, y, z]) v =
      sixTermCE_ring (fun x y z : ZornVec3 ℝ => f basisTriple * volR x y z) v := by
    simp only [sixTermCE_ring]
    rw [threeCochain_eq_smul_vol f ![compactBracketR (v 0) (v 1), v 2, v 3],
      threeCochain_eq_smul_vol f ![compactBracketR (v 0) (v 2), v 1, v 3],
      threeCochain_eq_smul_vol f ![compactBracketR (v 0) (v 3), v 1, v 2],
      threeCochain_eq_smul_vol f ![compactBracketR (v 1) (v 2), v 0, v 3],
      threeCochain_eq_smul_vol f ![compactBracketR (v 1) (v 3), v 0, v 2],
      threeCochain_eq_smul_vol f ![compactBracketR (v 2) (v 3), v 0, v 1]]
    simp only [Matrix.cons_val, vol, crossC, volR]
  rw [hce]
  exact sixTermCE_vol_eq_zero (f basisTriple) v

/-- `[kernel_verified]`: Bundled linear degree-3 scalar CE differential `differential3 :
ThreeCochain →ₗ[ℝ] FourCochain`. -/
def differential3 : ThreeCochain →ₗ[ℝ] FourCochain where
  toFun f :=
    { toFun := fun v => sixTermCE_ring (fun x y z => f ![x, y, z]) v
      map_update_add' := fun v i x y => by
        have h1 := sixTermCE_threeCochain_eq_zero f (Function.update v i (x + y))
        have h2 := sixTermCE_threeCochain_eq_zero f (Function.update v i x)
        have h3 := sixTermCE_threeCochain_eq_zero f (Function.update v i y)
        rw [h1, h2, h3, add_zero]
      map_update_smul' := fun v i c x => by
        have h1 := sixTermCE_threeCochain_eq_zero f (Function.update v i (c • x))
        have h2 := sixTermCE_threeCochain_eq_zero f (Function.update v i x)
        rw [h1, h2, smul_zero]
      map_eq_zero_of_eq' := fun v _ _ _ _ => sixTermCE_threeCochain_eq_zero f v }
  map_add' f₁ f₂ := by
    ext v
    change sixTermCE_ring (fun x y z => (f₁ + f₂) ![x, y, z]) v =
      sixTermCE_ring (fun x y z => f₁ ![x, y, z]) v +
        sixTermCE_ring (fun x y z => f₂ ![x, y, z]) v
    rw [sixTermCE_threeCochain_eq_zero (f₁ + f₂) v,
      sixTermCE_threeCochain_eq_zero f₁ v,
      sixTermCE_threeCochain_eq_zero f₂ v, add_zero]
  map_smul' r f := by
    ext v
    change sixTermCE_ring (fun x y z => (r • f) ![x, y, z]) v =
      r * sixTermCE_ring (fun x y z => f ![x, y, z]) v
    rw [sixTermCE_threeCochain_eq_zero (r • f) v,
      sixTermCE_threeCochain_eq_zero f v, mul_zero]

theorem differential3_eq_ce (f : ThreeCochain) (w x y z : Compact) :
    differential3 f ![w, x, y, z] =
      -f ![⁅w, x⁆, y, z] + f ![⁅w, y⁆, x, z] - f ![⁅w, z⁆, x, y]
      - f ![⁅x, y⁆, w, z] + f ![⁅x, z⁆, w, y] - f ![⁅y, z⁆, w, x] := rfl

@[simp]
theorem differential3_eq_zero : differential3 = 0 := by
  ext f v
  exact sixTermCE_threeCochain_eq_zero f v

theorem differential3_comp_differential2 (q : TwoCochain) :
    differential3 (differential2 q) = 0 := by
  simp

/-- `[kernel_verified]`: Actual cocycle kernel `ker(differential3) ≤ ThreeCochain`. -/
abbrev ThreeCocycleSubmodule : Submodule ℝ ThreeCochain := LinearMap.ker differential3

/-- `[kernel_verified]`: Carrier subtype of `ThreeCocycleSubmodule` with coherent instances. -/
def ThreeCocycle : Type := ↥ThreeCocycleSubmodule

instance : AddCommGroup ThreeCocycle :=
  inferInstanceAs (AddCommGroup ↥ThreeCocycleSubmodule)

instance : Module ℝ ThreeCocycle :=
  inferInstanceAs (Module ℝ ↥ThreeCocycleSubmodule)

def ThreeCocycle.val (x : ThreeCocycle) : ThreeCochain := Subtype.val x

def ThreeCocycle.mk (f : ThreeCochain) (hf : differential3 f = 0) : ThreeCocycle :=
  (⟨f, LinearMap.mem_ker.mpr hf⟩ : ↥ThreeCocycleSubmodule)

@[ext]
lemma ThreeCocycle.ext {x y : ThreeCocycle} (h : x.val = y.val) : x = y :=
  Subtype.ext h

@[simp] lemma ThreeCocycle.val_mk (f : ThreeCochain) (hf : differential3 f = 0) :
    (ThreeCocycle.mk f hf).val = f := rfl

@[simp] lemma ThreeCocycle.val_zero : (0 : ThreeCocycle).val = 0 := rfl

@[simp] lemma ThreeCocycle.val_add (x y : ThreeCocycle) : (x + y).val = x.val + y.val := rfl

@[simp] lemma ThreeCocycle.val_sub (x y : ThreeCocycle) : (x - y).val = x.val - y.val := rfl

@[simp] lemma ThreeCocycle.val_smul (r : ℝ) (x : ThreeCocycle) : (r • x).val = r • x.val := rfl

/-- `[kernel_verified]`: Degree-2 boundary map codomain-restricted into `ThreeCocycle`. -/
def boundaryToCycles : TwoCochain →ₗ[ℝ] ThreeCocycle where
  toFun q := ThreeCocycle.mk (differential2 q) (differential3_comp_differential2 q)
  map_add' _ _ := ThreeCocycle.ext (by simp)
  map_smul' _ _ := ThreeCocycle.ext (by simp)

@[simp]
theorem boundaryToCycles_coe (q : TwoCochain) :
    (boundaryToCycles q).val = differential2 q := rfl

/-- `[kernel_verified]`: Native cohomology quotient `H³_CE(Compact; ℝ) = ker d₃ / range d₂`. -/
abbrev ThirdCohomology :=
  ThreeCocycle ⧸ LinearMap.range boundaryToCycles

/-- `[kernel_verified]`: Embed a three-cochain into `ThreeCocycle`. -/
def threeCochainToCocycle : ThreeCochain →ₗ[ℝ] ThreeCocycle where
  toFun f := ThreeCocycle.mk f (by simp)
  map_add' _ _ := ThreeCocycle.ext (by simp)
  map_smul' _ _ := ThreeCocycle.ext (by simp)

@[simp]
lemma threeCochainToCocycle_val (f : ThreeCochain) :
    (threeCochainToCocycle f).val = f := rfl

/-- `[kernel_verified]`: Quotient cohomology class projection `[h] : ThreeCochain →ₗ[ℝ]
ThirdCohomology`. -/
def thirdClass : ThreeCochain →ₗ[ℝ] ThirdCohomology :=
  (LinearMap.range boundaryToCycles).mkQ.comp threeCochainToCocycle

theorem thirdClass_eq_iff_boundary (f g : ThreeCochain) :
    thirdClass f = thirdClass g ↔ ∃ q : TwoCochain, differential2 q = f - g := by
  rw [thirdClass, LinearMap.comp_apply, LinearMap.comp_apply, Submodule.mkQ_apply,
    Submodule.mkQ_apply, Submodule.Quotient.eq]
  rw [LinearMap.mem_range]
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨q, ?_⟩
    have hcoe := congrArg ThreeCocycle.val hq
    simpa [boundaryToCycles_coe] using hcoe
  · rintro ⟨q, hq⟩
    refine ⟨q, ThreeCocycle.ext ?_⟩
    simpa [boundaryToCycles_coe] using hq

/-- `[kernel_verified]`: Basis evaluation coordinate `h ↦ h(e₀, e₁, e₂)`. -/
def threeCochainCoefficient : ThreeCochain →ₗ[ℝ] ℝ where
  toFun f := f basisTriple
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `[kernel_verified]`: Real volume alternating 3-form `volForm`. -/
def volForm : ThreeCochain :=
  (Matrix.detRowAlternating (R := ℝ) (n := Fin 3)).compLinearMap compactEquivVec3.toLinearMap

@[simp]
lemma volForm_apply (v : Fin 3 → Compact) : volForm v = vol (v 0) (v 1) (v 2) := by
  change Matrix.det (Matrix.of fun i j => v i j) = vol (v 0) (v 1) (v 2)
  rw [Matrix.det_fin_three, vol_apply]
  simp only [Matrix.of_apply, mul_sub, mul_assoc]
  abel

lemma volForm_basisTriple : volForm basisTriple = 1 := by
  simp [volForm_apply, basisTriple, vol_apply]

/-- `[kernel_verified]`: Linear equivalence `ThreeCochain ≃ₗ[ℝ] ℝ` via evaluation on `basisTriple`. -/
def threeCochainEquiv : ThreeCochain ≃ₗ[ℝ] ℝ where
  toFun := threeCochainCoefficient
  invFun r := r • volForm
  left_inv f := by
    ext v
    change threeCochainCoefficient f * volForm v = f v
    rw [volForm_apply, threeCochain_eq_smul_vol f v]
    rfl
  right_inv r := by
    change r * volForm basisTriple = r
    rw [volForm_basisTriple, mul_one]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `[kernel_verified]`: Forgetting cocycle membership gives `ThreeCocycle ≃ₗ[ℝ] ThreeCochain`. -/
def threeCocycleEquiv : ThreeCocycle ≃ₗ[ℝ] ThreeCochain where
  toFun x := x.val
  invFun := threeCochainToCocycle
  left_inv _ := ThreeCocycle.ext rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `[kernel_verified]`: Explicit isomorphism `H³_CE(Compact; ℝ) ≃ₗ[ℝ] ℝ`. -/
def thirdCohomologyEquiv : ThirdCohomology ≃ₗ[ℝ] ℝ :=
  ((LinearMap.range boundaryToCycles).quotEquivOfEqBot (by
    rw [eq_bot_iff]
    intro x hx
    rcases LinearMap.mem_range.mp hx with ⟨q, rfl⟩
    exact ThreeCocycle.ext (by simp))).trans
    (threeCocycleEquiv.trans threeCochainEquiv)

/-- `[kernel_verified]`: The Cartan three-form `ω = -4 • volForm : ThreeCochain`. -/
def cartanForm : ThreeCochain := (-4 : ℝ) • volForm

lemma cartanForm_apply (v : Fin 3 → Compact) :
    cartanForm v = cartan (v 0) (v 1) (v 2) := by
  change (-4 : ℝ) * volForm v = cartan (v 0) (v 1) (v 2)
  rw [volForm_apply]
  exact (cartan_eq_neg_four_vol (v 0) (v 1) (v 2)).symm

/-- `[kernel_verified]`: Cohomology class `[ω] ∈ H³_CE(Compact; ℝ)` of the Cartan three-form. -/
def cartanClass : ThirdCohomology := thirdClass cartanForm

@[simp]
lemma thirdCohomologyEquiv_thirdClass (f : ThreeCochain) :
    thirdCohomologyEquiv (thirdClass f) = f basisTriple := by
  rw [thirdCohomologyEquiv, LinearEquiv.trans_apply, thirdClass, LinearMap.comp_apply,
    Submodule.mkQ_apply, Submodule.quotEquivOfEqBot_apply_mk]
  rfl

theorem thirdCohomologyEquiv_cartanClass :
    thirdCohomologyEquiv cartanClass = -4 := by
  rw [cartanClass, thirdCohomologyEquiv_thirdClass]
  change (-4 : ℝ) * volForm basisTriple = -4
  rw [volForm_basisTriple, mul_one]

theorem cartanClass_ne_zero : cartanClass ≠ 0 := by
  intro h0
  have h := congrArg thirdCohomologyEquiv h0
  rw [thirdCohomologyEquiv_cartanClass, map_zero] at h
  norm_num at h

theorem cartanClass_basis (f : ThreeCochain) :
    ∃ r : ℝ, thirdClass f = r • cartanClass := by
  refine ⟨-(f basisTriple / 4), ?_⟩
  apply thirdCohomologyEquiv.injective
  rw [map_smul, thirdCohomologyEquiv_cartanClass, thirdCohomologyEquiv_thirdClass]
  change f basisTriple = (-(f basisTriple / 4)) * (-4)
  have h4 : (4 : ℝ) ≠ 0 := by norm_num
  calc
    f basisTriple = (f basisTriple / 4) * 4 := (div_mul_cancel₀ _ h4).symm
    _ = (-(f basisTriple / 4)) * (-4) := (neg_mul_neg (f basisTriple / 4) 4).symm

/-! ## 3. Fixed Skeletal Central Lie 2-Algebra Extension Obstruction -/

/-- `[kernel_verified]`: Fixed skeletal central Lie 2-algebra extension on `ℝ → 0 → Compact`
determined by a closed alternating ternary associator `ternary : ThreeCochain`. -/
structure SkeletalCentralExtension where
  ternary : ThreeCochain
  closed : differential3 ternary = 0

/-- `[kernel_verified]`: Two skeletal extensions are equivalent fixing both linear components
iff a scalar two-cochain `q : TwoCochain` cobounds `E.ternary - F.ternary`. -/
def SkeletalCentralExtension.equivalent (E F : SkeletalCentralExtension) : Prop :=
  ∃ q : TwoCochain, differential2 q = E.ternary - F.ternary

theorem SkeletalCentralExtension.equivalent_iff_class (E F : SkeletalCentralExtension) :
    E.equivalent F ↔ thirdClass E.ternary = thirdClass F.ternary :=
  (thirdClass_eq_iff_boundary E.ternary F.ternary).symm

/-- `[kernel_verified]`: The Cartan skeletal Lie 2-algebra extension (`ternary = cartanForm`). -/
def cartanExtension : SkeletalCentralExtension where
  ternary := cartanForm
  closed := by simp

/-- `[kernel_verified]`: The split skeletal Lie 2-algebra extension (`ternary = 0`). -/
def splitExtension : SkeletalCentralExtension where
  ternary := 0
  closed := by simp

theorem cartanExtension_not_equivalent_split :
    ¬cartanExtension.equivalent splitExtension := by
  rw [SkeletalCentralExtension.equivalent_iff_class]
  change thirdClass cartanForm ≠ thirdClass 0
  rw [map_zero]
  exact cartanClass_ne_zero

/-! ## 4. Degree-2 Vanishing Quotient & Contact / Chern–Simons Normalizations -/

/-- `[kernel_verified]`: Coboundary equivalence relation on `TwoCochain`. -/
def twoCochainCoboundarySetoid : Setoid TwoCochain where
  r q₁ q₂ := ∃ f : OneCochain, ∀ x y : Compact, differential1 f x y = q₁ x y - q₂ x y
  iseqv :=
    { refl := fun _ => ⟨0, fun _ _ => by rw [map_zero]; change (0 : ℝ) = _; ring⟩
      symm := fun ⟨f, hf⟩ => ⟨(-1 : ℝ) • f, fun x y => by
        rw [map_smul]
        change (-1 : ℝ) * differential1 f x y = _
        rw [hf x y]
        ring⟩
      trans := fun ⟨f, hf⟩ ⟨g, hg⟩ => ⟨f + g, fun x y => by
        rw [map_add]
        change differential1 f x y + differential1 g x y = _
        rw [hf x y, hg x y]
        ring⟩ }

/-- `[kernel_verified]`: Degree-2 scalar CE cohomology quotient `H²_CE(Compact; ℝ)`. -/
abbrev SecondCohomology := Quotient twoCochainCoboundarySetoid

instance : Subsingleton SecondCohomology :=
  ⟨fun x y => Quotient.inductionOn₂ x y fun p q => by
    refine Quotient.sound ⟨twoPrimitive (p + (-1 : ℝ) • q), fun a b => ?_⟩
    rw [differential1_twoPrimitive]
    change p a b + (-1 : ℝ) * q a b = p a b - q a b
    ring⟩

/-- `[kernel_verified]`: Exterior product `α ∧ β ∈ ThreeCochain` via signed three-shuffles. -/
def wedge12 (α : OneCochain) (β : TwoCochain) : ThreeCochain :=
  (α (e 0) * β (e 1) (e 2) - α (e 1) * β (e 0) (e 2) + α (e 2) * β (e 0) (e 1)) • volForm

theorem wedge12_apply (α : OneCochain) (β : TwoCochain) (v : Fin 3 → Compact) :
    wedge12 α β v =
      α (v 0) * β (v 1) (v 2) - α (v 1) * β (v 0) (v 2) + α (v 2) * β (v 0) (v 1) := by
  have hv0 : v 0 = v 0 0 • e 0 + v 0 1 • e 1 + v 0 2 • e 2 := by
    ext i; fin_cases i <;> simp
  have hv1 : v 1 = v 1 0 • e 0 + v 1 1 • e 1 + v 1 2 • e 2 := by
    ext i; fin_cases i <;> simp
  have hv2 : v 2 = v 2 0 • e 0 + v 2 1 • e 1 + v 2 2 • e 2 := by
    ext i; fin_cases i <;> simp
  have hα0 : α (v 0) = v 0 0 * α (e 0) + v 0 1 * α (e 1) + v 0 2 * α (e 2) := by
    conv_lhs => rw [hv0]
    simp only [map_add, map_smul, smul_eq_mul]
  have hα1 : α (v 1) = v 1 0 * α (e 0) + v 1 1 * α (e 1) + v 1 2 * α (e 2) := by
    conv_lhs => rw [hv1]
    simp only [map_add, map_smul, smul_eq_mul]
  have hα2 : α (v 2) = v 2 0 * α (e 0) + v 2 1 * α (e 1) + v 2 2 * α (e 2) := by
    conv_lhs => rw [hv2]
    simp only [map_add, map_smul, smul_eq_mul]
  have h02 : β (e 2) (e 0) = -β (e 0) (e 2) := by
    have h := twoCochain_basis_decomp β (e 0) (e 2)
    simp [e_apply] at h
    linarith
  rw [wedge12]
  change (_ * volForm v) = _
  rw [volForm_apply, vol_apply, hα0, hα1, hα2,
    twoCochain_basis_decomp β (v 1) (v 2),
    twoCochain_basis_decomp β (v 0) (v 2),
    twoCochain_basis_decomp β (v 0) (v 1), h02]
  ring

/-- `[kernel_verified]`: Contact one-form `α(x) = x₂` on `Compact`. -/
def contactAlpha : OneCochain where
  toFun x := x 2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem wedge12_contact_eq_two_vol :
    wedge12 contactAlpha (differential1 contactAlpha) = (2 : ℝ) • volForm := by
  rw [wedge12]
  have h0 : contactAlpha (e 0) = 0 := by change e 0 2 = 0; simp [e_apply]
  have h1 : contactAlpha (e 1) = 0 := by change e 1 2 = 0; simp [e_apply]
  have h2 : contactAlpha (e 2) = 1 := by change e 2 2 = 1; simp [e_apply]
  have hd01 : differential1 contactAlpha (e 0) (e 1) = 2 := by
    change d₁₂ ℝ Compact ℝ contactAlpha (e 0) (e 1) = 2
    rw [d₁₂_apply_apply_ofTrivial]
    change -(⁅e (0 : Fin 3), e 1⁆ 2) = 2
    simp [bracket_apply, crossC_two, e_apply]
  rw [h0, h1, h2, hd01]
  ext v
  change (0 * _ - 0 * _ + 1 * 2) * volForm v = (2 : ℝ) * volForm v
  ring

theorem cartanForm_eq_neg_two_contact :
    cartanForm = (-2 : ℝ) • wedge12 contactAlpha (differential1 contactAlpha) := by
  rw [wedge12_contact_eq_two_vol]
  ext v
  change (-4 : ℝ) * volForm v = (-2 : ℝ) * ((2 : ℝ) * volForm v)
  ring

/-- `[kernel_verified]`: Paired Maurer–Cartan Chern–Simons 3-form expression
`⟨θ ∧ dθ⟩ + (1/3)⟨θ ∧ [θ, θ]⟩` using `⟨u, v⟩ = 2 g0 u v`, `dθ = -[,]` and `[θ, θ] = 2[,]`. -/
def chernSimonsValue (x y z : Compact) : ℝ :=
  (2 * g0 x (-⁅y, z⁆) - 2 * g0 y (-⁅x, z⁆) + 2 * g0 z (-⁅x, y⁆)) +
    (1 / 3 : ℝ) *
      (2 * g0 x ((2 : ℝ) • ⁅y, z⁆) - 2 * g0 y ((2 : ℝ) • ⁅x, z⁆) +
        2 * g0 z ((2 : ℝ) • ⁅x, y⁆))

theorem chernSimonsValue_eq_neg_cartan (x y z : Compact) :
    chernSimonsValue x y z = -cartan x y z := by
  simp [chernSimonsValue, cartan, g0_apply, Compact.smul_apply,
    bracket_apply, crossC, ZornVec3.cross]
  ring

end InfoGeometry.Lie.CompactZornUnified
