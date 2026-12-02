/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.ZornSpinor
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# Chiral Circular 4-Vector Zorn Operators & Cl(4,3) Hyperplane Incidence Bridge

Wires the primal/dual 4-vector Zorn decomposition directly to the canonical repository
carrier `InfoGeometry.Canonical.ZornMatrix` (`ZornSpinor.lean`):

* Chiral circular basis `(zornPlus, chiralUpperBasis)` and `(zornMinus, chiralLowerBasis)`
  yield the 7 split-octonion hypercomplex & split generators `qHyper i`, `qSplit i`, `qCut7`
  by sum and difference.
* Lifting to the associative left-multiplication operator algebra `Module.End R (ZornMatrix R)`
  recovers the inverse chiral reconstruction (`1/2`), exact real `Cl(4, 3)` anticommutation,
  visible nonassociativity (`L_{q₄} L_{q₅} ≠ L_{q₄ * q₅}`), and the exact hyperplane
  non-incidence equivalence `IsUnit (L Z(x, p)) ↔ minkPair x p ≠ 0`, plus projective
  homogeneous-rescaling invariance.

No duplicate `ZornOct` carrier is introduced; everything operates directly on `ZornMatrix R`.
-/

noncomputable section

namespace InfoGeometry.Canonical.ZornChiralCircularFourVectorOperatorsBridge

open InfoGeometry.Canonical

section Definitions

variable {R : Type*} [CommRing R]

/-- Octonionic conjugate `Z̄ = [[b, -x], [-y, a]]` on the canonical `ZornMatrix R` carrier. -/
def octConj (z : ZornMatrix R) : ZornMatrix R where
  a := z.b
  b := z.a
  x := -z.x
  y := -z.y

/-- Zorn norm `N(Z) = a * b - dot x y` (= Minkowski primal–dual pairing). -/
def octNorm (z : ZornMatrix R) : R :=
  z.a * z.b - ZornMatrix.dot z.x z.y

/-- Split-octonion chiral cut `q₇ = U₋ - U₊`. -/
def qCut7 : ZornMatrix R :=
  ZornMatrix.zornMinus - ZornMatrix.zornPlus

/-- Hypercomplex quaternion generators `qᵢ = σ₋ᵢ - σ₊ᵢ` (`i = 0, 1, 2`). -/
def qHyper (i : Fin 3) : ZornMatrix R :=
  ZornMatrix.chiralLowerBasis i - ZornMatrix.chiralUpperBasis i

/-- Split boost generators `q_{i+3} = σ₊ᵢ + σ₋ᵢ` (`i = 0, 1, 2`). -/
def qSplit (i : Fin 3) : ZornMatrix R :=
  ZornMatrix.chiralUpperBasis i + ZornMatrix.chiralLowerBasis i

/-- Primal 4-vector element `X₊(x) = x₀ U₊ + x₁ σ₊₀ + x₂ σ₊₁ + x₃ σ₊₂`. -/
def primal4 (x : Fin 4 → R) : ZornMatrix R :=
  x 0 • ZornMatrix.zornPlus +
  x 1 • ZornMatrix.chiralUpperBasis 0 +
  x 2 • ZornMatrix.chiralUpperBasis 1 +
  x 3 • ZornMatrix.chiralUpperBasis 2

/-- Dual 4-vector (hyperplane / momentum) element `P₋(p) = p₀ U₋ + p₁ σ₋₀ + p₂ σ₋₁ + p₃ σ₋₂`. -/
def dual4 (p : Fin 4 → R) : ZornMatrix R :=
  p 0 • ZornMatrix.zornMinus +
  p 1 • ZornMatrix.chiralLowerBasis 0 +
  p 2 • ZornMatrix.chiralLowerBasis 1 +
  p 3 • ZornMatrix.chiralLowerBasis 2

/-- Combined primal–dual Zorn element `Z(x, p) = X₊(x) + P₋(p)`. -/
def primalDualZorn (x p : Fin 4 → R) : ZornMatrix R :=
  primal4 x + dual4 p

/-- Minkowski primal–dual pairing `η(x, p) = x₀ p₀ - x₁ p₁ - x₂ p₂ - x₃ p₃`. -/
def minkPair (x p : Fin 4 → R) : R :=
  x 0 * p 0 - x 1 * p 1 - x 2 * p 2 - x 3 * p 3

theorem minkPair_smul (c d : R) (x p : Fin 4 → R) :
    minkPair (c • x) (d • p) = (c * d) * minkPair x p := by
  simp only [minkPair, Pi.smul_apply, smul_eq_mul]
  ring

private lemma fin3_forall {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i, P i := by
  intro i; fin_cases i <;> assumption

private lemma cross_0 (u v : Fin 3 → R) :
    ZornMatrix.cross u v 0 = u 1 * v 2 - u 2 * v 1 := rfl

private lemma cross_1 (u v : Fin 3 → R) :
    ZornMatrix.cross u v 1 = u 2 * v 0 - u 0 * v 2 := rfl

private lemma cross_2 (u v : Fin 3 → R) :
    ZornMatrix.cross u v 2 = u 0 * v 1 - u 1 * v 0 := rfl

private lemma cross_add_left (u₁ u₂ v : Fin 3 → R) :
    ZornMatrix.cross (u₁ + u₂) v = ZornMatrix.cross u₁ v + ZornMatrix.cross u₂ v := by
  funext i; fin_cases i <;> simp [cross_0, cross_1, cross_2] <;> ring

private lemma cross_add_right (u v₁ v₂ : Fin 3 → R) :
    ZornMatrix.cross u (v₁ + v₂) = ZornMatrix.cross u v₁ + ZornMatrix.cross u v₂ := by
  funext i; fin_cases i <;> simp [cross_0, cross_1, cross_2] <;> ring

private lemma cross_smul_left (c : R) (u v : Fin 3 → R) :
    ZornMatrix.cross (c • u) v = c • ZornMatrix.cross u v := by
  funext i; fin_cases i <;> simp [cross_0, cross_1, cross_2, smul_eq_mul] <;> ring

private lemma cross_smul_right (c : R) (u v : Fin 3 → R) :
    ZornMatrix.cross u (c • v) = c • ZornMatrix.cross u v := by
  funext i; fin_cases i <;> simp [cross_0, cross_1, cross_2, smul_eq_mul] <;> ring

/-- Associative left-multiplication Zorn operator `L_z ∈ Module.End R (ZornMatrix R)` (`w ↦ z * w`). -/
def zornLeftOp (z : ZornMatrix R) : Module.End R (ZornMatrix R) where
  toFun w := z * w
  map_add' w₁ w₂ := by
    apply ZornMatrix.ext
    · simp [ZornMatrix.mul_def, ZornMatrix.mul, ZornMatrix.dot]; ring
    · simp [ZornMatrix.mul_def, ZornMatrix.mul, ZornMatrix.dot]; ring
    · funext i
      simp only [ZornMatrix.mul_def, ZornMatrix.mul, ZornMatrix.add_x, ZornMatrix.add_b,
        ZornMatrix.add_y, cross_add_right, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · funext i
      simp only [ZornMatrix.mul_def, ZornMatrix.mul, ZornMatrix.add_y, ZornMatrix.add_a,
        ZornMatrix.add_x, cross_add_right, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
  map_smul' c w := by
    apply ZornMatrix.ext
    · simp [ZornMatrix.mul_def, ZornMatrix.mul, ZornMatrix.dot, smul_eq_mul]; ring
    · simp [ZornMatrix.mul_def, ZornMatrix.mul, ZornMatrix.dot, smul_eq_mul]; ring
    · funext i
      simp only [ZornMatrix.mul_def, ZornMatrix.mul, ZornMatrix.smul_x, ZornMatrix.smul_b,
        ZornMatrix.smul_y, cross_smul_right, RingHom.id_apply, Pi.smul_apply, Pi.sub_apply,
        Pi.add_apply, smul_eq_mul]
      ring
    · funext i
      simp only [ZornMatrix.mul_def, ZornMatrix.mul, ZornMatrix.smul_y, ZornMatrix.smul_a,
        ZornMatrix.smul_x, cross_smul_right, RingHom.id_apply, Pi.smul_apply, Pi.add_apply,
        smul_eq_mul]
      ring

/-- `R`-linear lift `L : ZornMatrix R →ₗ[R] Module.End R (ZornMatrix R)`. -/
def zornLeftMap : ZornMatrix R →ₗ[R] Module.End R (ZornMatrix R) where
  toFun := zornLeftOp
  map_add' z₁ z₂ := by
    apply LinearMap.ext; intro w
    apply ZornMatrix.ext
    · simp [zornLeftOp, ZornMatrix.mul_def, ZornMatrix.mul, ZornMatrix.dot]; ring
    · simp [zornLeftOp, ZornMatrix.mul_def, ZornMatrix.mul, ZornMatrix.dot]; ring
    · funext i
      simp only [LinearMap.add_apply, zornLeftOp, LinearMap.coe_mk, AddHom.coe_mk,
        ZornMatrix.mul_def, ZornMatrix.mul, ZornMatrix.add_a, ZornMatrix.add_x, ZornMatrix.add_y,
        Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, cross_add_left]
      ring
    · funext i
      simp only [LinearMap.add_apply, zornLeftOp, LinearMap.coe_mk, AddHom.coe_mk,
        ZornMatrix.mul_def, ZornMatrix.mul, ZornMatrix.add_b, ZornMatrix.add_x, ZornMatrix.add_y,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, cross_add_left]
      ring
  map_smul' c z := by
    apply LinearMap.ext; intro w
    apply ZornMatrix.ext
    · simp [zornLeftOp, ZornMatrix.mul_def, ZornMatrix.mul, ZornMatrix.dot, smul_eq_mul]; ring
    · simp [zornLeftOp, ZornMatrix.mul_def, ZornMatrix.mul, ZornMatrix.dot, smul_eq_mul]; ring
    · funext i
      simp only [LinearMap.smul_apply, zornLeftOp, LinearMap.coe_mk, AddHom.coe_mk,
        RingHom.id_apply, ZornMatrix.mul_def, ZornMatrix.mul, ZornMatrix.smul_a,
        ZornMatrix.smul_x, ZornMatrix.smul_y, Pi.smul_apply, Pi.sub_apply, Pi.add_apply,
        smul_eq_mul, cross_smul_left]
      ring
    · funext i
      simp only [LinearMap.smul_apply, zornLeftOp, LinearMap.coe_mk, AddHom.coe_mk,
        RingHom.id_apply, ZornMatrix.mul_def, ZornMatrix.mul, ZornMatrix.smul_b,
        ZornMatrix.smul_x, ZornMatrix.smul_y, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        cross_smul_left]
      ring

private lemma zorn_left_assoc_sum (a b w : ZornMatrix R) :
    a * (b * w) + b * (a * w) = (a * b + b * a) * w := by
  apply ZornMatrix.ext
  · simp only [ZornMatrix.add_a, ZornMatrix.add_x, ZornMatrix.add_y, ZornMatrix.mul_def,
      ZornMatrix.mul, ZornMatrix.dot, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      cross_0, cross_1, cross_2]
    ring
  · simp only [ZornMatrix.add_b, ZornMatrix.add_x, ZornMatrix.add_y, ZornMatrix.mul_def,
      ZornMatrix.mul, ZornMatrix.dot, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      cross_0, cross_1, cross_2]
    ring
  · refine funext (fin3_forall ?_ ?_ ?_) <;>
      · simp only [ZornMatrix.add_x, ZornMatrix.add_a, ZornMatrix.add_b, ZornMatrix.add_y,
          ZornMatrix.mul_def, ZornMatrix.mul, ZornMatrix.dot, Pi.add_apply, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul, cross_0, cross_1, cross_2]
        ring
  · refine funext (fin3_forall ?_ ?_ ?_) <;>
      · simp only [ZornMatrix.add_y, ZornMatrix.add_a, ZornMatrix.add_b, ZornMatrix.add_x,
          ZornMatrix.mul_def, ZornMatrix.mul, ZornMatrix.dot, Pi.add_apply, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul, cross_0, cross_1, cross_2]
        ring

private lemma zorn_left_alt_sq (a w : ZornMatrix R) :
    a * (a * w) = (a * a) * w := by
  apply ZornMatrix.ext
  · simp only [ZornMatrix.mul_def, ZornMatrix.mul, ZornMatrix.dot,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, cross_0, cross_1, cross_2]
    ring
  · simp only [ZornMatrix.mul_def, ZornMatrix.mul, ZornMatrix.dot,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, cross_0, cross_1, cross_2]
    ring
  · refine funext (fin3_forall ?_ ?_ ?_) <;>
      · simp only [ZornMatrix.mul_def, ZornMatrix.mul, ZornMatrix.dot,
          Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, cross_0, cross_1, cross_2]
        ring
  · refine funext (fin3_forall ?_ ?_ ?_) <;>
      · simp only [ZornMatrix.mul_def, ZornMatrix.mul, ZornMatrix.dot,
          Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, cross_0, cross_1, cross_2]
        ring

/-- **Polarized Left-Alternativity for Canonical Zorn Operators**:
In `Module.End R (ZornMatrix R)`, `L_a * L_b + L_b * L_a = L_{a * b + b * a}`
and `L_a * L_a = L_{a * a}` hold identically over any commutative ring `R`. -/
theorem zornLeftOp_polarized_alternative (a b : ZornMatrix R) :
    (zornLeftOp a * zornLeftOp b + zornLeftOp b * zornLeftOp a =
      zornLeftOp (a * b + b * a)) ∧
    (zornLeftOp a * zornLeftOp a = zornLeftOp (a * a)) := by
  refine ⟨LinearMap.ext fun w => zorn_left_assoc_sum a b w,
    LinearMap.ext fun w => zorn_left_alt_sq a w⟩

theorem zornLeftMap_polarized_alternative (a b : ZornMatrix R) :
    (zornLeftMap a * zornLeftMap b + zornLeftMap b * zornLeftMap a =
      zornLeftMap (a * b + b * a)) ∧
    (zornLeftMap a * zornLeftMap a = zornLeftMap (a * a)) :=
  zornLeftOp_polarized_alternative a b

theorem zornLeftMap_sq (a : ZornMatrix R) :
    zornLeftMap a * zornLeftMap a = zornLeftMap (a * a) :=
  (zornLeftMap_polarized_alternative a a).2

end Definitions

section RealOperators

private lemma zornLeftMap_one :
    zornLeftMap (R := ℝ) (1 : ZornMatrix ℝ) = 1 := by
  apply LinearMap.ext; intro w
  apply ZornMatrix.ext
  · simp [zornLeftMap, zornLeftOp, ZornMatrix.mul_def, ZornMatrix.mul, ZornMatrix.dot]
  · simp [zornLeftMap, zornLeftOp, ZornMatrix.mul_def, ZornMatrix.mul, ZornMatrix.dot]
  · funext i; fin_cases i <;>
      simp [zornLeftMap, zornLeftOp, ZornMatrix.mul_def, ZornMatrix.mul, cross_0, cross_1, cross_2]
  · funext i; fin_cases i <;>
      simp [zornLeftMap, zornLeftOp, ZornMatrix.mul_def, ZornMatrix.mul, cross_0, cross_1, cross_2]

private lemma qHyper_sq (i : Fin 3) :
    qHyper (R := ℝ) i * qHyper i = -(1 : ZornMatrix ℝ) := by
  fin_cases i <;> (
    apply ZornMatrix.ext
    · simp [qHyper, ZornMatrix.chiralUpperBasis, ZornMatrix.chiralLowerBasis,
        ZornMatrix.mul_def, ZornMatrix.mul, ZornMatrix.dot]
    · simp [qHyper, ZornMatrix.chiralUpperBasis, ZornMatrix.chiralLowerBasis,
        ZornMatrix.mul_def, ZornMatrix.mul, ZornMatrix.dot]
    · funext k; fin_cases k <;>
        simp [qHyper, ZornMatrix.chiralUpperBasis, ZornMatrix.chiralLowerBasis,
          ZornMatrix.mul_def, ZornMatrix.mul, cross_0, cross_1, cross_2]
    · funext k; fin_cases k <;>
        simp [qHyper, ZornMatrix.chiralUpperBasis, ZornMatrix.chiralLowerBasis,
          ZornMatrix.mul_def, ZornMatrix.mul, cross_0, cross_1, cross_2]
  )

private lemma qSplit_sq (i : Fin 3) :
    qSplit (R := ℝ) i * qSplit i = (1 : ZornMatrix ℝ) := by
  fin_cases i <;> (
    apply ZornMatrix.ext
    · simp [qSplit, ZornMatrix.chiralUpperBasis, ZornMatrix.chiralLowerBasis,
        ZornMatrix.mul_def, ZornMatrix.mul, ZornMatrix.dot]
    · simp [qSplit, ZornMatrix.chiralUpperBasis, ZornMatrix.chiralLowerBasis,
        ZornMatrix.mul_def, ZornMatrix.mul, ZornMatrix.dot]
    · funext k; fin_cases k <;>
        simp [qSplit, ZornMatrix.chiralUpperBasis, ZornMatrix.chiralLowerBasis,
          ZornMatrix.mul_def, ZornMatrix.mul, cross_0, cross_1, cross_2]
    · funext k; fin_cases k <;>
        simp [qSplit, ZornMatrix.chiralUpperBasis, ZornMatrix.chiralLowerBasis,
          ZornMatrix.mul_def, ZornMatrix.mul, cross_0, cross_1, cross_2]
  )

private lemma qCut7_sq :
    qCut7 (R := ℝ) * qCut7 = (1 : ZornMatrix ℝ) := by
  apply ZornMatrix.ext
  · simp [qCut7, ZornMatrix.zornPlus, ZornMatrix.zornMinus,
      ZornMatrix.mul_def, ZornMatrix.mul, ZornMatrix.dot]
  · simp [qCut7, ZornMatrix.zornPlus, ZornMatrix.zornMinus,
      ZornMatrix.mul_def, ZornMatrix.mul, ZornMatrix.dot]
  · funext k; fin_cases k <;>
      simp [qCut7, ZornMatrix.zornPlus, ZornMatrix.zornMinus,
        ZornMatrix.mul_def, ZornMatrix.mul, cross_0, cross_1, cross_2]
  · funext k; fin_cases k <;>
      simp [qCut7, ZornMatrix.zornPlus, ZornMatrix.zornMinus,
        ZornMatrix.mul_def, ZornMatrix.mul, cross_0, cross_1, cross_2]

private lemma qHyper_anticomm (i j : Fin 3) (hij : i ≠ j) :
    qHyper (R := ℝ) i * qHyper j + qHyper j * qHyper i = 0 := by
  fin_cases i <;> fin_cases j <;> (
    first
    | exact absurd rfl hij
    | (apply ZornMatrix.ext
       · simp [qHyper, ZornMatrix.chiralUpperBasis, ZornMatrix.chiralLowerBasis,
           ZornMatrix.mul_def, ZornMatrix.mul, ZornMatrix.dot]
       · simp [qHyper, ZornMatrix.chiralUpperBasis, ZornMatrix.chiralLowerBasis,
           ZornMatrix.mul_def, ZornMatrix.mul, ZornMatrix.dot]
       · funext k; fin_cases k <;>
           simp [qHyper, ZornMatrix.chiralUpperBasis, ZornMatrix.chiralLowerBasis,
             ZornMatrix.mul_def, ZornMatrix.mul, cross_0, cross_1, cross_2]
       · funext k; fin_cases k <;>
           simp [qHyper, ZornMatrix.chiralUpperBasis, ZornMatrix.chiralLowerBasis,
             ZornMatrix.mul_def, ZornMatrix.mul, cross_0, cross_1, cross_2])
  )

private lemma qSplit_anticomm (i j : Fin 3) (hij : i ≠ j) :
    qSplit (R := ℝ) i * qSplit j + qSplit j * qSplit i = 0 := by
  fin_cases i <;> fin_cases j <;> (
    first
    | exact absurd rfl hij
    | (apply ZornMatrix.ext
       · simp [qSplit, ZornMatrix.chiralUpperBasis, ZornMatrix.chiralLowerBasis,
           ZornMatrix.mul_def, ZornMatrix.mul, ZornMatrix.dot]
       · simp [qSplit, ZornMatrix.chiralUpperBasis, ZornMatrix.chiralLowerBasis,
           ZornMatrix.mul_def, ZornMatrix.mul, ZornMatrix.dot]
       · funext k; fin_cases k <;>
           simp [qSplit, ZornMatrix.chiralUpperBasis, ZornMatrix.chiralLowerBasis,
             ZornMatrix.mul_def, ZornMatrix.mul, cross_0, cross_1, cross_2]
       · funext k; fin_cases k <;>
           simp [qSplit, ZornMatrix.chiralUpperBasis, ZornMatrix.chiralLowerBasis,
             ZornMatrix.mul_def, ZornMatrix.mul, cross_0, cross_1, cross_2])
  )

private lemma qHyper_qSplit_anticomm (i j : Fin 3) :
    qHyper (R := ℝ) i * qSplit j + qSplit j * qHyper i = 0 := by
  fin_cases i <;> fin_cases j <;> (
    apply ZornMatrix.ext
    · simp [qHyper, qSplit, ZornMatrix.chiralUpperBasis, ZornMatrix.chiralLowerBasis,
        ZornMatrix.mul_def, ZornMatrix.mul, ZornMatrix.dot]
    · simp [qHyper, qSplit, ZornMatrix.chiralUpperBasis, ZornMatrix.chiralLowerBasis,
        ZornMatrix.mul_def, ZornMatrix.mul, ZornMatrix.dot]
    · funext k; fin_cases k <;>
        simp [qHyper, qSplit, ZornMatrix.chiralUpperBasis, ZornMatrix.chiralLowerBasis,
          ZornMatrix.mul_def, ZornMatrix.mul, cross_0, cross_1, cross_2]
    · funext k; fin_cases k <;>
        simp [qHyper, qSplit, ZornMatrix.chiralUpperBasis, ZornMatrix.chiralLowerBasis,
          ZornMatrix.mul_def, ZornMatrix.mul, cross_0, cross_1, cross_2]
  )

private lemma qHyper_qCut7_anticomm (i : Fin 3) :
    qHyper (R := ℝ) i * qCut7 + qCut7 * qHyper i = 0 := by
  fin_cases i <;> (
    apply ZornMatrix.ext
    · simp [qHyper, qCut7, ZornMatrix.zornPlus, ZornMatrix.zornMinus,
        ZornMatrix.chiralUpperBasis, ZornMatrix.chiralLowerBasis,
        ZornMatrix.mul_def, ZornMatrix.mul, ZornMatrix.dot]
    · simp [qHyper, qCut7, ZornMatrix.zornPlus, ZornMatrix.zornMinus,
        ZornMatrix.chiralUpperBasis, ZornMatrix.chiralLowerBasis,
        ZornMatrix.mul_def, ZornMatrix.mul, ZornMatrix.dot]
    · funext k; fin_cases k <;>
        simp [qHyper, qCut7, ZornMatrix.zornPlus, ZornMatrix.zornMinus,
          ZornMatrix.chiralUpperBasis, ZornMatrix.chiralLowerBasis,
          ZornMatrix.mul_def, ZornMatrix.mul, cross_0, cross_1, cross_2]
    · funext k; fin_cases k <;>
        simp [qHyper, qCut7, ZornMatrix.zornPlus, ZornMatrix.zornMinus,
          ZornMatrix.chiralUpperBasis, ZornMatrix.chiralLowerBasis,
          ZornMatrix.mul_def, ZornMatrix.mul, cross_0, cross_1, cross_2]
  )

private lemma qSplit_qCut7_anticomm (i : Fin 3) :
    qSplit (R := ℝ) i * qCut7 + qCut7 * qSplit i = 0 := by
  fin_cases i <;> (
    apply ZornMatrix.ext
    · simp [qSplit, qCut7, ZornMatrix.zornPlus, ZornMatrix.zornMinus,
        ZornMatrix.chiralUpperBasis, ZornMatrix.chiralLowerBasis,
        ZornMatrix.mul_def, ZornMatrix.mul, ZornMatrix.dot]
    · simp [qSplit, qCut7, ZornMatrix.zornPlus, ZornMatrix.zornMinus,
        ZornMatrix.chiralUpperBasis, ZornMatrix.chiralLowerBasis,
        ZornMatrix.mul_def, ZornMatrix.mul, ZornMatrix.dot]
    · funext k; fin_cases k <;>
        simp [qSplit, qCut7, ZornMatrix.zornPlus, ZornMatrix.zornMinus,
          ZornMatrix.chiralUpperBasis, ZornMatrix.chiralLowerBasis,
          ZornMatrix.mul_def, ZornMatrix.mul, cross_0, cross_1, cross_2]
    · funext k; fin_cases k <;>
        simp [qSplit, qCut7, ZornMatrix.zornPlus, ZornMatrix.zornMinus,
          ZornMatrix.chiralUpperBasis, ZornMatrix.chiralLowerBasis,
          ZornMatrix.mul_def, ZornMatrix.mul, cross_0, cross_1, cross_2]
  )

private def clGen (a : Fin 7) : ZornMatrix ℝ :=
  match a with
  | 0 => qHyper 0
  | 1 => qHyper 1
  | 2 => qHyper 2
  | 3 => qSplit 0
  | 4 => qSplit 1
  | 5 => qSplit 2
  | 6 => qCut7

private lemma clGen_anticomm (a b : Fin 7) (hab : a ≠ b) :
    clGen a * clGen b + clGen b * clGen a = 0 := by
  rcases a with ⟨va, ha⟩
  rcases b with ⟨vb, hb⟩
  have hv : va ≠ vb := fun h => hab (Fin.ext h)
  rcases (by omega :
      (va < 3 ∧ vb < 3) ∨ (va < 3 ∧ (3 ≤ vb ∧ vb < 6)) ∨ (va < 3 ∧ vb = 6) ∨
      ((3 ≤ va ∧ va < 6) ∧ vb < 3) ∨ ((3 ≤ va ∧ va < 6) ∧ (3 ≤ vb ∧ vb < 6)) ∨
      ((3 ≤ va ∧ va < 6) ∧ vb = 6) ∨ (va = 6 ∧ vb < 3) ∨
      (va = 6 ∧ (3 ≤ vb ∧ vb < 6)) ∨ (va = 6 ∧ vb = 6)) with
    ⟨ha3, hb3⟩ | ⟨ha3, hb3l, hb3u⟩ | ⟨ha3, rfl⟩ | ⟨⟨ha3l, ha3u⟩, hb3⟩ |
    ⟨⟨ha3l, ha3u⟩, hb3l, hb3u⟩ | ⟨⟨ha3l, ha3u⟩, rfl⟩ | ⟨rfl, hb3⟩ | ⟨rfl, hb3l, hb3u⟩ | ⟨rfl, rfl⟩
  · have hA : clGen ⟨va, ha⟩ = qHyper ⟨va, ha3⟩ := by rcases va with _ | _ | _ | _ <;> first | rfl | omega
    have hB : clGen ⟨vb, hb⟩ = qHyper ⟨vb, hb3⟩ := by rcases vb with _ | _ | _ | _ <;> first | rfl | omega
    rw [hA, hB]; exact qHyper_anticomm _ _ (fun h => hv (congrArg Fin.val h))
  · have hA : clGen ⟨va, ha⟩ = qHyper ⟨va, ha3⟩ := by rcases va with _ | _ | _ | _ <;> first | rfl | omega
    have hB : clGen ⟨vb, hb⟩ = qSplit ⟨vb - 3, by omega⟩ := by
      rcases vb with _ | _ | _ | _ | _ | _ | _ <;> first | rfl | omega
    rw [hA, hB]; exact qHyper_qSplit_anticomm _ _
  · have hA : clGen ⟨va, ha⟩ = qHyper ⟨va, ha3⟩ := by rcases va with _ | _ | _ | _ <;> first | rfl | omega
    rw [hA]; exact qHyper_qCut7_anticomm _
  · have hA : clGen ⟨va, ha⟩ = qSplit ⟨va - 3, by omega⟩ := by
      rcases va with _ | _ | _ | _ | _ | _ | _ <;> first | rfl | omega
    have hB : clGen ⟨vb, hb⟩ = qHyper ⟨vb, hb3⟩ := by rcases vb with _ | _ | _ | _ <;> first | rfl | omega
    rw [hA, hB, add_comm]; exact qHyper_qSplit_anticomm _ _
  · have hA : clGen ⟨va, ha⟩ = qSplit ⟨va - 3, by omega⟩ := by
      rcases va with _ | _ | _ | _ | _ | _ | _ <;> first | rfl | omega
    have hB : clGen ⟨vb, hb⟩ = qSplit ⟨vb - 3, by omega⟩ := by
      rcases vb with _ | _ | _ | _ | _ | _ | _ <;> first | rfl | omega
    rw [hA, hB]; exact qSplit_anticomm _ _ (fun h => hv (by have := congrArg Fin.val h; dsimp at this; omega))
  · have hA : clGen ⟨va, ha⟩ = qSplit ⟨va - 3, by omega⟩ := by
      rcases va with _ | _ | _ | _ | _ | _ | _ <;> first | rfl | omega
    rw [hA]; exact qSplit_qCut7_anticomm _
  · have hB : clGen ⟨vb, hb⟩ = qHyper ⟨vb, hb3⟩ := by rcases vb with _ | _ | _ | _ <;> first | rfl | omega
    rw [hB, add_comm]; exact qHyper_qCut7_anticomm _
  · have hB : clGen ⟨vb, hb⟩ = qSplit ⟨vb - 3, by omega⟩ := by
      rcases vb with _ | _ | _ | _ | _ | _ | _ <;> first | rfl | omega
    rw [hB, add_comm]; exact qSplit_qCut7_anticomm _
  · exact absurd rfl hv

/-- **Sum & Difference Recovery of the Real `Cl(4,3)` Zorn Operator Basis**:
From `zornPlus/zornMinus` and `chiralUpperBasis/chiralLowerBasis`:
1. Sum & difference relations recover `1`, `L qCut7`, `L (qSplit i)`, `L (qHyper i)`.
2. Inverse chiral circular reconstruction over `ℝ` (`1/2`).
3. Exact `Cl(4,3)` operator squares (`-1` on `qHyper`, `+1` on `qSplit` & `qCut7`) and
   pairwise anticommutation of all 7 generators in `Module.End ℝ (ZornMatrix ℝ)`.
4. Visible nonassociativity: `L (qSplit 0) * L (qSplit 1) ≠ L (qSplit 0 * qSplit 1)`. -/
theorem chiral_circular_sum_diff_recovers_cl43_zorn_operators (i : Fin 3) :
    let L := zornLeftMap (R := ℝ)
    (L ZornMatrix.zornPlus + L ZornMatrix.zornMinus = 1) ∧
    (L ZornMatrix.zornMinus - L ZornMatrix.zornPlus = L qCut7) ∧
    (L (ZornMatrix.chiralUpperBasis i) + L (ZornMatrix.chiralLowerBasis i) = L (qSplit i)) ∧
    (L (ZornMatrix.chiralLowerBasis i) - L (ZornMatrix.chiralUpperBasis i) = L (qHyper i)) ∧
    (L ZornMatrix.zornPlus = (1 / 2 : ℝ) • (1 - L qCut7)) ∧
    (L ZornMatrix.zornMinus = (1 / 2 : ℝ) • (1 + L qCut7)) ∧
    (L (ZornMatrix.chiralUpperBasis i) = (1 / 2 : ℝ) • (L (qSplit i) - L (qHyper i))) ∧
    (L (ZornMatrix.chiralLowerBasis i) = (1 / 2 : ℝ) • (L (qSplit i) + L (qHyper i))) ∧
    (L (qHyper i) * L (qHyper i) = -1) ∧
    (L (qSplit i) * L (qSplit i) = 1) ∧
    (L qCut7 * L qCut7 = 1) ∧
    (∀ a b : Fin 7, a ≠ b →
      let g : Fin 7 → ZornMatrix ℝ := ![qHyper 0, qHyper 1, qHyper 2,
        qSplit 0, qSplit 1, qSplit 2, qCut7]
      L (g a) * L (g b) + L (g b) * L (g a) = 0) ∧
    (L (qSplit 0) * L (qSplit 1) ≠ L (qSplit 0 * qSplit 1)) := by
  dsimp
  have hSumU : zornLeftMap (R := ℝ) ZornMatrix.zornPlus +
      zornLeftMap ZornMatrix.zornMinus = 1 := by
    rw [← map_add, ZornMatrix.zornPlus_add_zornMinus, zornLeftMap_one]
  have hDiffU : zornLeftMap (R := ℝ) ZornMatrix.zornMinus -
      zornLeftMap ZornMatrix.zornPlus = zornLeftMap qCut7 :=
    (map_sub _ _ _).symm
  have hSumS : zornLeftMap (R := ℝ) (ZornMatrix.chiralUpperBasis i) +
      zornLeftMap (ZornMatrix.chiralLowerBasis i) = zornLeftMap (qSplit i) :=
    (map_add _ _ _).symm
  have hDiffS : zornLeftMap (R := ℝ) (ZornMatrix.chiralLowerBasis i) -
      zornLeftMap (ZornMatrix.chiralUpperBasis i) = zornLeftMap (qHyper i) :=
    (map_sub _ _ _).symm
  refine ⟨hSumU, hDiffU, hSumS, hDiffS, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hSumU, ← hDiffU]; module
  · rw [← hSumU, ← hDiffU]; module
  · rw [← hSumS, ← hDiffS]; module
  · rw [← hSumS, ← hDiffS]; module
  · rw [zornLeftMap_sq, qHyper_sq i, map_neg, zornLeftMap_one]
  · rw [zornLeftMap_sq, qSplit_sq i, zornLeftMap_one]
  · rw [zornLeftMap_sq, qCut7_sq, zornLeftMap_one]
  · intro a b hab
    rw [(zornLeftMap_polarized_alternative _ _).1]
    have hg : ∀ k : Fin 7,
        ![qHyper (R := ℝ) 0, qHyper 1, qHyper 2, qSplit 0, qSplit 1, qSplit 2, qCut7] k =
          clGen k := by
      intro k; fin_cases k <;> rfl
    rw [hg a, hg b, clGen_anticomm a b hab, map_zero]
  · intro hEq
    have hApp := congrArg (fun f : Module.End ℝ (ZornMatrix ℝ) => (f (qSplit 2)).a) hEq
    simp [zornLeftMap, zornLeftOp, Module.End.mul_apply, qSplit,
      ZornMatrix.chiralUpperBasis, ZornMatrix.chiralLowerBasis,
      ZornMatrix.mul_def, ZornMatrix.mul, ZornMatrix.dot, cross_0, cross_1, cross_2] at hApp
    norm_num at hApp

private lemma zorn_conj_mul_right (z w : ZornMatrix ℝ) :
    z * (octConj z * w) = octNorm z • w := by
  apply ZornMatrix.ext
  · simp only [ZornMatrix.mul_def, ZornMatrix.mul, octConj, octNorm, ZornMatrix.dot,
      ZornMatrix.smul_a, Pi.neg_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      cross_0, cross_1, cross_2]
    ring
  · simp only [ZornMatrix.mul_def, ZornMatrix.mul, octConj, octNorm, ZornMatrix.dot,
      ZornMatrix.smul_b, Pi.neg_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      cross_0, cross_1, cross_2]
    ring
  · refine funext (fin3_forall ?_ ?_ ?_) <;>
      · simp only [ZornMatrix.mul_def, ZornMatrix.mul, octConj, octNorm, ZornMatrix.dot,
          ZornMatrix.smul_x, Pi.neg_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          cross_0, cross_1, cross_2]
        ring
  · refine funext (fin3_forall ?_ ?_ ?_) <;>
      · simp only [ZornMatrix.mul_def, ZornMatrix.mul, octConj, octNorm, ZornMatrix.dot,
          ZornMatrix.smul_y, Pi.neg_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          cross_0, cross_1, cross_2]
        ring

private lemma zorn_conj_mul_left (z w : ZornMatrix ℝ) :
    octConj z * (z * w) = octNorm z • w := by
  apply ZornMatrix.ext
  · simp only [ZornMatrix.mul_def, ZornMatrix.mul, octConj, octNorm, ZornMatrix.dot,
      ZornMatrix.smul_a, Pi.neg_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      cross_0, cross_1, cross_2]
    ring
  · simp only [ZornMatrix.mul_def, ZornMatrix.mul, octConj, octNorm, ZornMatrix.dot,
      ZornMatrix.smul_b, Pi.neg_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      cross_0, cross_1, cross_2]
    ring
  · refine funext (fin3_forall ?_ ?_ ?_) <;>
      · simp only [ZornMatrix.mul_def, ZornMatrix.mul, octConj, octNorm, ZornMatrix.dot,
          ZornMatrix.smul_x, Pi.neg_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          cross_0, cross_1, cross_2]
        ring
  · refine funext (fin3_forall ?_ ?_ ?_) <;>
      · simp only [ZornMatrix.mul_def, ZornMatrix.mul, octConj, octNorm, ZornMatrix.dot,
          ZornMatrix.smul_y, Pi.neg_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          cross_0, cross_1, cross_2]
        ring

/-- **Primal Point & Dual Hyperplane 4-Vector Zorn Operators, Contraction & Incidence**:
1. `octNorm (Z(x, p)) = minkPair x p`.
2. `(L_{primal4 x})² = x₀ • L_{primal4 x}` and `(L_{dual4 p})² = p₀ • L_{dual4 p}`.
3. `L_{Z} * L_{octConj Z} = L_{octConj Z} * L_{Z} = minkPair x p • 1`.
4. `IsUnit (L Z) ↔ minkPair x p ≠ 0`. -/
theorem primal_dual_four_vector_zorn_operators (x p : Fin 4 → ℝ) :
    let L := zornLeftMap (R := ℝ)
    let Z := primalDualZorn x p
    (octNorm Z = minkPair x p) ∧
    (L (primal4 x) * L (primal4 x) = x 0 • L (primal4 x)) ∧
    (L (dual4 p) * L (dual4 p) = p 0 • L (dual4 p)) ∧
    (L Z * L (octConj Z) = minkPair x p • (1 : Module.End ℝ (ZornMatrix ℝ))) ∧
    (L (octConj Z) * L Z = minkPair x p • (1 : Module.End ℝ (ZornMatrix ℝ))) ∧
    (IsUnit (L Z) ↔ minkPair x p ≠ 0) := by
  dsimp
  have hNorm : octNorm (primalDualZorn x p) = minkPair x p := by
    simp [octNorm, primalDualZorn, primal4, dual4, ZornMatrix.zornPlus, ZornMatrix.zornMinus,
      ZornMatrix.chiralUpperBasis, ZornMatrix.chiralLowerBasis, ZornMatrix.dot, minkPair,
      smul_eq_mul]
    ring
  have hXsq : primal4 x * primal4 x = x 0 • primal4 x := by
    apply ZornMatrix.ext
    · simp [primal4, ZornMatrix.zornPlus, ZornMatrix.chiralUpperBasis,
        ZornMatrix.mul_def, ZornMatrix.mul, ZornMatrix.dot, smul_eq_mul]
    · simp [primal4, ZornMatrix.zornPlus, ZornMatrix.chiralUpperBasis,
        ZornMatrix.mul_def, ZornMatrix.mul, ZornMatrix.dot, smul_eq_mul]
    · funext k; fin_cases k <;>
        simp [primal4, ZornMatrix.zornPlus, ZornMatrix.chiralUpperBasis,
          ZornMatrix.mul_def, ZornMatrix.mul, cross_0, cross_1, cross_2, smul_eq_mul]
    · funext k; fin_cases k <;>
        simp [primal4, ZornMatrix.zornPlus, ZornMatrix.chiralUpperBasis,
          ZornMatrix.mul_def, ZornMatrix.mul, cross_0, cross_1, cross_2, smul_eq_mul] <;> ring
  have hPsq : dual4 p * dual4 p = p 0 • dual4 p := by
    apply ZornMatrix.ext
    · simp [dual4, ZornMatrix.zornMinus, ZornMatrix.chiralLowerBasis,
        ZornMatrix.mul_def, ZornMatrix.mul, ZornMatrix.dot, smul_eq_mul]
    · simp [dual4, ZornMatrix.zornMinus, ZornMatrix.chiralLowerBasis,
        ZornMatrix.mul_def, ZornMatrix.mul, ZornMatrix.dot, smul_eq_mul]
    · funext k; fin_cases k <;>
        simp [dual4, ZornMatrix.zornMinus, ZornMatrix.chiralLowerBasis,
          ZornMatrix.mul_def, ZornMatrix.mul, cross_0, cross_1, cross_2, smul_eq_mul] <;> ring
    · funext k; fin_cases k <;>
        simp [dual4, ZornMatrix.zornMinus, ZornMatrix.chiralLowerBasis,
          ZornMatrix.mul_def, ZornMatrix.mul, cross_0, cross_1, cross_2, smul_eq_mul]
  have hConL : ∀ z : ZornMatrix ℝ,
      zornLeftMap z * zornLeftMap (octConj z) = octNorm z • (1 : Module.End ℝ (ZornMatrix ℝ)) :=
    fun z => LinearMap.ext fun w => zorn_conj_mul_right z w
  have hConR : ∀ z : ZornMatrix ℝ,
      zornLeftMap (octConj z) * zornLeftMap z = octNorm z • (1 : Module.End ℝ (ZornMatrix ℝ)) :=
    fun z => LinearMap.ext fun w => zorn_conj_mul_left z w
  have hZL := hConL (primalDualZorn x p)
  have hZR := hConR (primalDualZorn x p)
  rw [hNorm] at hZL hZR
  refine ⟨hNorm, ?_, ?_, hZL, hZR, ?_⟩
  · rw [zornLeftMap_sq, hXsq]
    exact map_smul zornLeftMap (x 0) (primal4 x)
  · rw [zornLeftMap_sq, hPsq]
    exact map_smul zornLeftMap (p 0) (dual4 p)
  · constructor
    · rintro ⟨u, hu⟩ hZero
      rw [hZero, zero_smul] at hZL
      have hInvZero : zornLeftMap (R := ℝ) (octConj (primalDualZorn x p)) = 0 := by
        calc zornLeftMap (R := ℝ) (octConj (primalDualZorn x p))
            = ↑u⁻¹ * ((u : Module.End ℝ (ZornMatrix ℝ)) *
                zornLeftMap (octConj (primalDualZorn x p))) := by
                rw [← mul_assoc]; simp
          _ = 0 := by rw [hu, hZL, mul_zero]
      have hConjZero : octConj (primalDualZorn x p) = 0 := by
        have hApp := congrArg (fun f : Module.End ℝ (ZornMatrix ℝ) => f (1 : ZornMatrix ℝ)) hInvZero
        have hId : octConj (primalDualZorn x p) * (1 : ZornMatrix ℝ) =
            octConj (primalDualZorn x p) := by
          apply ZornMatrix.ext
          · simp [ZornMatrix.mul_def, ZornMatrix.mul, ZornMatrix.dot]
          · simp [ZornMatrix.mul_def, ZornMatrix.mul, ZornMatrix.dot]
          · funext k; fin_cases k <;>
              simp [ZornMatrix.mul_def, ZornMatrix.mul, cross_0, cross_1, cross_2]
          · funext k; fin_cases k <;>
              simp [ZornMatrix.mul_def, ZornMatrix.mul, cross_0, cross_1, cross_2]
        exact hId.symm.trans hApp
      have hZZero : primalDualZorn x p = 0 := by
        have hCC : octConj (octConj (primalDualZorn x p)) = primalDualZorn x p := by
          apply ZornMatrix.ext <;> simp [octConj]
        rw [← hCC, hConjZero]
        apply ZornMatrix.ext <;> simp [octConj]
      have hUZero : (u : Module.End ℝ (ZornMatrix ℝ)) = 0 := by
        rw [hu, hZZero, map_zero]
      have h10 : (1 : Module.End ℝ (ZornMatrix ℝ)) = 0 := by
        calc (1 : Module.End ℝ (ZornMatrix ℝ))
            = (u : Module.End ℝ (ZornMatrix ℝ)) * ↑u⁻¹ := by simp
          _ = 0 := by rw [hUZero, zero_mul]
      have hUnit0 := congrArg (fun f : Module.End ℝ (ZornMatrix ℝ) => (f (1 : ZornMatrix ℝ)).a) h10
      simp at hUnit0
    · intro hNe
      refine ⟨⟨zornLeftMap (primalDualZorn x p),
        (minkPair x p)⁻¹ • zornLeftMap (octConj (primalDualZorn x p)), ?_, ?_⟩, rfl⟩
      · rw [mul_smul_comm, hZL, smul_smul, inv_mul_cancel₀ hNe, one_smul]
      · rw [smul_mul_assoc, hZR, smul_smul, inv_mul_cancel₀ hNe, one_smul]

/-- **Projective Homogeneous-Coordinate Incidence Invariance**:
Invertibility of `zornLeftMap (primalDualZorn x p)` is strictly invariant under independent
nonzero homogeneous rescalings `x ↦ c • x`, `p ↦ d • p`. -/
theorem isUnit_primalDualZorn_smul_iff {c d : ℝ} (hc : c ≠ 0) (hd : d ≠ 0)
    (x p : Fin 4 → ℝ) :
    IsUnit (zornLeftMap (R := ℝ) (primalDualZorn (c • x) (d • p))) ↔
      IsUnit (zornLeftMap (R := ℝ) (primalDualZorn x p)) := by
  rw [(primal_dual_four_vector_zorn_operators (c • x) (d • p)).2.2.2.2.2,
    (primal_dual_four_vector_zorn_operators x p).2.2.2.2.2,
    minkPair_smul, mul_ne_zero_iff]
  exact ⟨And.right, fun h => ⟨mul_ne_zero hc hd, h⟩⟩

end RealOperators

end InfoGeometry.Canonical.ZornChiralCircularFourVectorOperatorsBridge
