/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.CliffordAlgebra.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import InfoGeometry.Clifford.Clifford55
import InfoGeometry.Algebra.BrauerWallPeriodicity
import InfoGeometry.Lie.CayleyTransformBridge
import InfoGeometry.Nuclear.SuperGrassmannianKreinCayleyBridge
import InfoGeometry.Canonical.OrthogonalGroup55
import InfoGeometry.Canonical.Orthogonal55Components
import InfoGeometry.Canonical.Orthogonal55FourComponents
import InfoGeometry.Orthogonal.O55RelativisticSubalgebras
import InfoGeometry.Orthogonal.O55CartanClassification
import InfoGeometry.Twistor.NullProjective
import InfoGeometry.Twistor.SplitSignatureConformalChart
import InfoGeometry.Twistor.Cl55MinkowskiCelestialSlice
import InfoGeometry.Twistor.CayleyPenroseCompactification

/-!
# Conformal Compactification via `ℝ^{1,1}` and the Bruhat / Cayley Horizon

Formalizes:
1. **Generic Conformal Compactification**: Adjoining a hyperbolic plane `ℝ^{1,1}` to any
   real quadratic space `(V, Q)` (`AdjoinHyperbolic V := V × ℝ × ℝ`, `Q_conf (v, u, w) = Q v + u * w`),
   proved isometric to `realQuad (p + 1) (q + 1)` when `Q = realQuad p q`. The null lift
   `v ↦ [v, 1, -Q v]` embeds `V` injectively into `TwistorSpace (Q_conf Q)` and covers the
   entire `u ≠ 0` affine chart, while `u = 0` cuts out the projective null cone at infinity.
2. **4D Minkowski Compactification `ℝ^{4,2} → ℝ^{3,1}`**: Bridges `Minkowski13` into
   `TwistorSpace (realQuad 4 2)` and connects the affine Minkowski chart to
   `CayleyPenroseCompactification.cayleyPenrose : Hermitian₂ → U(2)` with boundary
   `{U ∈ U(2) | det(1 - U) = 0}`.
3. **Bruhat / Cayley Singularity Locus `{det(1 + X) = 0}`**: Characterizes the matrix
   Cayley horizon `{det(1 + X) = 0}` via `-1`-eigenvectors and the Clifford Cayley horizon
   `¬ IsUnit (1 + B)` via hyperbolic boost idempotents/square-one bivectors, proves that
   rational Cayley transforms `(1 - X)(1 + X)⁻¹` omit `{U | det(1 + U) = 0}`, exhibits
   concrete split-signature horizon witnesses in `so55KreinLieSubalgebra` and
   `OrthogonalGroup55` (plus a path crossing the horizon between `SO₀(5,5)` and
   `SO(5,5) \ SO₀(5,5)`), and contrasts this with compact regularity `(1 + X).det > 0`
   on all of `so(5) ⊕ so(5)`.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Twistor.CliffordPQConformalCompactification

open scoped BigOperators Matrix LinearAlgebra.Projectivization
open Matrix
open InfoGeometry.Clifford.Clifford55
open InfoGeometry.Algebra.BrauerWallPeriodicity
open InfoGeometry.Nuclear.SuperGrassmannianKreinCayleyBridge
open InfoGeometry.Canonical.O55Representation
open InfoGeometry.Canonical.Orthogonal55FourComponents
open InfoGeometry.Lie.Pin55NondegenerateKreinBridge
open InfoGeometry.Orthogonal.O55RelativisticSubalgebras
open InfoGeometry.Clifford.O55SymmetricBlockGrading
open InfoGeometry.Orthogonal.O55CartanClassification
open InfoGeometry.Twistor
open InfoGeometry.Twistor.SplitSignatureConformalChart
open InfoGeometry.Twistor.Cl55MinkowskiCelestialSlice
open InfoGeometry.Twistor.CayleyPenroseCompactification
open InfoGeometry.Twistor.PenroseIncidence

/-! ## 1. Generic Conformal Compactification via `ℝ^{1,1}` Hyperbolic Plane -/

section GenericCompactification

/-- Ambient carrier obtained by adjoining a hyperbolic plane `ℝ^{1,1}` (null coordinates `(u, w)`). -/
abbrev AdjoinHyperbolic (V : Type*) : Type _ := V × ℝ × ℝ

/-- Quadratic form `Q_conf (v, u, w) = Q v + u * w` on `AdjoinHyperbolic V`. -/
def Q_conf {V : Type*} [AddCommGroup V] [Module ℝ V] (Q : QuadraticForm ℝ V) :
    QuadraticForm ℝ (AdjoinHyperbolic V) :=
  QuadraticMap.ofPolar
    (fun z : AdjoinHyperbolic V => Q z.1 + z.2.1 * z.2.2)
    (by
      intro c z
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, QuadraticMap.map_smul]
      ring)
    (by
      intro x y z
      dsimp only [QuadraticMap.polar]
      simp only [Prod.fst_add, Prod.snd_add, QuadraticMap.map_add Q, QuadraticMap.polar_add_left]
      ring)
    (by
      intro c x y
      dsimp only [QuadraticMap.polar]
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        QuadraticMap.map_add Q, QuadraticMap.map_smul Q, QuadraticMap.polar_smul_left]
      ring)

@[simp] theorem Q_conf_apply {V : Type*} [AddCommGroup V] [Module ℝ V]
    (Q : QuadraticForm ℝ V) (v : V) (u w : ℝ) :
    Q_conf Q (v, u, w) = Q v + u * w := rfl

/-- Explicit signature isometry between `Q_conf (realQuad p q)` and `realQuad (p + 1) (q + 1)`. -/
def adjoinHyperbolic_equiv_realQuad (p q : ℕ) :
    (Q_conf (realQuad p q)).IsometryEquiv (realQuad (p + 1) (q + 1)) where
  toFun z := (Fin.cons ((z.2.1 + z.2.2) / 2) z.1.1, Fin.cons ((z.2.1 - z.2.2) / 2) z.1.2)
  invFun xy := ((Fin.tail xy.1, Fin.tail xy.2), xy.1 0 + xy.2 0, xy.1 0 - xy.2 0)
  left_inv z := by
    rcases z with ⟨⟨vp, vq⟩, u, w⟩
    apply Prod.ext
    · apply Prod.ext <;> ext i <;> rfl
    · apply Prod.ext <;> dsimp <;> simp only [Fin.cons_zero] <;> ring
  right_inv xy := by
    rcases xy with ⟨x, y⟩
    apply Prod.ext <;> ext i <;> refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero]; ring
    · simp only [Fin.cons_succ]; rfl
    · simp only [Fin.cons_zero]; ring
    · simp only [Fin.cons_succ]; rfl
  map_add' x y := by
    rcases x with ⟨⟨xp, xq⟩, xu, xw⟩
    rcases y with ⟨⟨yp, yq⟩, yu, yw⟩
    apply Prod.ext <;> ext i <;> refine Fin.cases ?_ (fun j => ?_) i <;>
      simp [Fin.cons_zero, Fin.cons_succ] <;> ring
  map_smul' c x := by
    rcases x with ⟨⟨xp, xq⟩, xu, xw⟩
    apply Prod.ext <;> ext i <;> refine Fin.cases ?_ (fun j => ?_) i <;>
      simp [Fin.cons_zero, Fin.cons_succ, smul_eq_mul] <;> ring
  map_app' z := by
    rcases z with ⟨⟨vp, vq⟩, u, w⟩
    simp only [realQuad, QuadraticMap.prod_apply, neg_apply, posQuad, QuadraticMap.pi_apply,
      QuadraticMap.sq_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Q_conf_apply]
    ring

/-- Homogeneous null representative `(v, 1, -Q v)` in `AdjoinHyperbolic V`. -/
def conformalNullVec {V : Type*} [AddCommGroup V] [Module ℝ V]
    (Q : QuadraticForm ℝ V) (v : V) : AdjoinHyperbolic V :=
  (v, 1, -Q v)

theorem conformalNullVec_ne_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    (Q : QuadraticForm ℝ V) (v : V) :
    conformalNullVec Q v ≠ 0 := by
  intro h
  have h1 := congrArg (fun z : AdjoinHyperbolic V => z.2.1) h
  norm_num [conformalNullVec] at h1

@[simp] theorem Q_conf_conformalNullVec {V : Type*} [AddCommGroup V] [Module ℝ V]
    (Q : QuadraticForm ℝ V) (v : V) :
    Q_conf Q (conformalNullVec Q v) = 0 := by
  simp [conformalNullVec, Q_conf_apply]

/-- Conformal embedding `v ↦ [v, 1, -Q v]` into the projective null quadric `TwistorSpace (Q_conf Q)`. -/
def conformalNullEmbed {V : Type*} [AddCommGroup V] [Module ℝ V]
    (Q : QuadraticForm ℝ V) (v : V) : TwistorSpace (Q_conf Q) :=
  twistorMk (Q_conf Q) (conformalNullVec Q v)
    (conformalNullVec_ne_zero Q v) (Q_conf_conformalNullVec Q v)

theorem conformalNullEmbed_injective {V : Type*} [AddCommGroup V] [Module ℝ V]
    (Q : QuadraticForm ℝ V) : Function.Injective (conformalNullEmbed Q) := by
  intro v₁ v₂ h
  have hproj :
      Projectivization.mk ℝ (conformalNullVec Q v₁) (conformalNullVec_ne_zero Q v₁) =
        Projectivization.mk ℝ (conformalNullVec Q v₂) (conformalNullVec_ne_zero Q v₂) :=
    congrArg Subtype.val h
  rcases (Projectivization.mk_eq_mk_iff ℝ
      (conformalNullVec Q v₁) (conformalNullVec Q v₂)
      (conformalNullVec_ne_zero Q v₁) (conformalNullVec_ne_zero Q v₂)).1 hproj with
    ⟨c, hc⟩
  rw [Units.smul_def] at hc
  have h2 := congrArg (fun z : AdjoinHyperbolic V => z.2.1) hc
  have hc1 : (c : ℝ) = 1 := by simpa [conformalNullVec] using h2
  have h1 := congrArg (fun z : AdjoinHyperbolic V => z.1) hc
  simpa [conformalNullVec, hc1] using h1.symm

/-- Every projective null point `[v, u, w]` with `u ≠ 0` lies in the affine chart `conformalNullEmbed`,
while `u = 0` cuts out the projective null cone at infinity (`Q v = 0`). -/
theorem conformalNullEmbed_chart_surjective {V : Type*} [AddCommGroup V] [Module ℝ V]
    (Q : QuadraticForm ℝ V) (v : V) (u w : ℝ)
    (hne : (v, u, w) ≠ (0 : AdjoinHyperbolic V))
    (hnull : Q_conf Q (v, u, w) = 0) :
    (u ≠ 0 → twistorMk (Q_conf Q) (v, u, w) hne hnull = conformalNullEmbed Q (u⁻¹ • v)) ∧
    (u = 0 → Q v = 0) := by
  constructor
  · intro hu
    apply Subtype.ext
    change Projectivization.mk ℝ (v, u, w) hne =
      Projectivization.mk ℝ (conformalNullVec Q (u⁻¹ • v)) (conformalNullVec_ne_zero Q (u⁻¹ • v))
    rw [Projectivization.mk_eq_mk_iff]
    refine ⟨Units.mk0 u hu, ?_⟩
    have hq : Q (u⁻¹ • v) = -(u⁻¹ * w) := by
      rw [Q.map_smul, smul_eq_mul]
      have h0 : Q v + u * w = 0 := by simpa [Q_conf_apply] using hnull
      have hQv : Q v = -(u * w) := eq_neg_of_add_eq_zero_left h0
      rw [hQv]
      field_simp [hu]
    rw [Units.smul_def]
    apply Prod.ext
    · dsimp [conformalNullVec]
      rw [smul_smul, mul_inv_cancel₀ hu, one_smul]
    · apply Prod.ext
      · simp [conformalNullVec]
      · dsimp [conformalNullVec]
        rw [hq, neg_neg, ← mul_assoc, mul_inv_cancel₀ hu, one_mul]
  · intro hu
    rw [Q_conf_apply, hu, zero_mul, add_zero] at hnull
    exact hnull

/-- Bridge from `SplitSignatureConformalChart` (`Fin 6 → ℝ`) to `AdjoinHyperbolic (Spacetime22)`:
the two coordinates `(X 4 + X 5, X 4 - X 5)` form the compactifying hyperbolic plane. -/
theorem splitSignatureChart_adjoin_bridge (x : Spacetime22) :
    let X := conformalChart x
    (X 4 + X 5) * (X 4 - X 5) = -spacetimeQuadratic x := by
  intro X
  have hnorm : X 4 + X 5 = 1 := conformalChart_normalized x
  have hnull := conformalChart_isNull x
  simp only [splitQuadratic_apply, splitQuadraticFun] at hnull
  have hst : spacetimeQuadratic x = X 0 * X 1 - X 2 * X 3 := rfl
  nlinarith [hnorm, hnull, hst]

end GenericCompactification

/-! ## 2. Specialization `ℝ^{4,2} → ℝ^{3,1}` (4D Minkowski Conformal Compactification) -/

section MinkowskiCompactification

/-- The `(3, 1)` Minkowski quadratic form `x₀² + x₁² + x₂² - t²` on `Minkowski13`,
matching `-Q55 (minkowskiSlice z)`. -/
def minkowski31Quad : QuadraticForm ℝ Minkowski13 :=
  -Q55.comp minkowskiSlice

@[simp] theorem minkowski31Quad_apply (z : Minkowski13) :
    minkowski31Quad z = (∑ i : Fin 3, z.2 i ^ 2) - z.1 ^ 2 := by
  simp only [minkowski31Quad, neg_apply, QuadraticMap.comp_apply, Q55_minkowskiSlice]
  ring

/-- Explicit signature isometry between `minkowski31Quad` and `realQuad 3 1`. -/
def minkowski31_equiv_realQuad31 :
    minkowski31Quad.IsometryEquiv (realQuad 3 1) where
  toFun z := (z.2, fun _ => z.1)
  invFun w := (w.2 0, w.1)
  left_inv z := by rcases z with ⟨t, x⟩; rfl
  right_inv w := by rcases w with ⟨x, t⟩; apply Prod.ext; rfl; ext i; fin_cases i; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_app' z := by
    simp [realQuad, posQuad, QuadraticMap.pi_apply, QuadraticMap.sq_apply,
      minkowski31Quad_apply, sq, ← sub_eq_add_neg]

/-- Transport `TwistorSpace (Q_conf minkowski31Quad)` to `TwistorSpace (realQuad 4 2)`. -/
def minkowskiConfToRealQuad42 :
    AdjoinHyperbolic Minkowski13 ≃ₗ[ℝ] ((Fin 4 → ℝ) × (Fin 2 → ℝ)) :=
  ((minkowski31_equiv_realQuad31.toLinearEquiv).prodCongr (LinearEquiv.refl ℝ (ℝ × ℝ))).trans
    (adjoinHyperbolic_equiv_realQuad 3 1).toLinearEquiv

theorem minkowskiConfToRealQuad42_preserves_quad (z : AdjoinHyperbolic Minkowski13) :
    realQuad 4 2 (minkowskiConfToRealQuad42 z) = Q_conf minkowski31Quad z := by
  rcases z with ⟨v, u, w⟩
  have h1 := (adjoinHyperbolic_equiv_realQuad 3 1).map_app (minkowski31_equiv_realQuad31 v, u, w)
  have h2 := minkowski31_equiv_realQuad31.map_app v
  simp [minkowskiConfToRealQuad42, Q_conf_apply]

/-- Conformal embedding of 4D Minkowski space `ℝ^{3,1}` into the `ℝ^{4,2}` projective null quadric
`TwistorSpace (realQuad 4 2)`. -/
def minkowskiConformalChart (z : Minkowski13) : TwistorSpace (realQuad 4 2) :=
  twistorMk (realQuad 4 2)
    (minkowskiConfToRealQuad42 (conformalNullVec minkowski31Quad z))
    (fun h => conformalNullVec_ne_zero minkowski31Quad z
      (minkowskiConfToRealQuad42.injective (h.trans (map_zero _).symm)))
    (by
      rw [minkowskiConfToRealQuad42_preserves_quad, Q_conf_conformalNullVec])

theorem minkowskiConformalChart_injective :
    Function.Injective minkowskiConformalChart := by
  intro z₁ z₂ h
  have hproj :
      Projectivization.mk ℝ
          (minkowskiConfToRealQuad42 (conformalNullVec minkowski31Quad z₁))
          (fun h0 => conformalNullVec_ne_zero minkowski31Quad z₁
            (minkowskiConfToRealQuad42.injective (h0.trans (map_zero _).symm))) =
        Projectivization.mk ℝ
          (minkowskiConfToRealQuad42 (conformalNullVec minkowski31Quad z₂))
          (fun h0 => conformalNullVec_ne_zero minkowski31Quad z₂
            (minkowskiConfToRealQuad42.injective (h0.trans (map_zero _).symm))) :=
    congrArg Subtype.val h
  rw [Projectivization.mk_eq_mk_iff] at hproj
  rcases hproj with ⟨c, hc⟩
  rw [Units.smul_def, ← map_smul] at hc
  have hvec := minkowskiConfToRealQuad42.injective hc
  have h2 := congrArg (fun p : AdjoinHyperbolic Minkowski13 => p.2.1) hvec
  have hc1 : (c : ℝ) = 1 := by simpa [conformalNullVec] using h2
  have h1 := congrArg (fun p : AdjoinHyperbolic Minkowski13 => p.1) hvec
  simpa [conformalNullVec, hc1] using h1.symm

/-- Any null point `(x, y) ∈ TwistorSpace (realQuad 4 2)` off the hyperplane at infinity
`x 0 + y 0 ≠ 0` lies in the image of `minkowskiConformalChart`. -/
theorem minkowskiConformalChart_surjective_affine
    (xy : (Fin 4 → ℝ) × (Fin 2 → ℝ)) (hne : xy ≠ 0) (hnull : realQuad 4 2 xy = 0)
    (hu : xy.1 0 + xy.2 0 ≠ 0) :
    ∃ z : Minkowski13,
      twistorMk (realQuad 4 2) xy hne hnull = minkowskiConformalChart z := by
  let pre := minkowskiConfToRealQuad42.symm xy
  have hpre_ne : pre ≠ 0 := fun h => hne (by
    simpa [pre] using congrArg minkowskiConfToRealQuad42 h)
  have hpre_null : Q_conf minkowski31Quad pre = 0 := by
    rw [← minkowskiConfToRealQuad42_preserves_quad pre, minkowskiConfToRealQuad42.apply_symm_apply]
    exact hnull
  let u := pre.2.1
  have hu' : u ≠ 0 := hu
  refine ⟨u⁻¹ • pre.1, ?_⟩
  have hchart := (conformalNullEmbed_chart_surjective minkowski31Quad pre.1 pre.2.1 pre.2.2
    hpre_ne hpre_null).1 hu'
  have hproj := congrArg Subtype.val hchart
  change Projectivization.mk ℝ (pre.1, pre.2.1, pre.2.2) hpre_ne =
      Projectivization.mk ℝ (conformalNullVec minkowski31Quad (u⁻¹ • pre.1))
        (conformalNullVec_ne_zero minkowski31Quad (u⁻¹ • pre.1)) at hproj
  rw [Projectivization.mk_eq_mk_iff] at hproj
  rcases hproj with ⟨c, hc⟩
  apply Subtype.ext
  change Projectivization.mk ℝ xy hne =
    Projectivization.mk ℝ (minkowskiConfToRealQuad42 (conformalNullVec minkowski31Quad (u⁻¹ • pre.1)))
      (fun h0 => conformalNullVec_ne_zero minkowski31Quad (u⁻¹ • pre.1)
        (minkowskiConfToRealQuad42.injective (h0.trans (map_zero _).symm)))
  rw [Projectivization.mk_eq_mk_iff]
  refine ⟨c, ?_⟩
  rw [Units.smul_def] at hc
  have hc' := congrArg minkowskiConfToRealQuad42 hc
  rw [map_smul, ← Units.smul_def] at hc'
  simpa [pre, u] using hc'

/-- Hermitian `2 × 2` spinor representation of `Minkowski13` (`det = t² - ‖x‖² = -minkowski31Quad z`). -/
def minkowski13ToHermitian (z : Minkowski13) : ComplexSpacetime :=
  !![(z.1 + z.2 2 : ℂ), (z.2 0 : ℂ) - (z.2 1 : ℂ) * Complex.I;
     (z.2 0 : ℂ) + (z.2 1 : ℂ) * Complex.I, (z.1 - z.2 2 : ℂ)]

theorem minkowski13ToHermitian_isHermitian (z : Minkowski13) :
    (minkowski13ToHermitian z).IsHermitian := by
  change (minkowski13ToHermitian z)ᴴ = minkowski13ToHermitian z
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [minkowski13ToHermitian, Matrix.conjTranspose_apply, sub_eq_add_neg]

theorem minkowski13ToHermitian_det (z : Minkowski13) :
    (minkowski13ToHermitian z).det = (-minkowski31Quad z : ℂ) := by
  rw [minkowski31Quad_apply]
  simp [minkowski13ToHermitian, Matrix.det_fin_two, Fin.sum_univ_three]
  have hi : Complex.I * Complex.I = -1 := Complex.I_mul_I
  calc ((z.1 : ℂ) + (z.2 2 : ℂ)) * ((z.1 : ℂ) - (z.2 2 : ℂ)) -
        ((z.2 0 : ℂ) - (z.2 1 : ℂ) * Complex.I) * ((z.2 0 : ℂ) + (z.2 1 : ℂ) * Complex.I)
      = (z.1 : ℂ) * (z.1 : ℂ) - (z.2 2 : ℂ) * (z.2 2 : ℂ) -
          ((z.2 0 : ℂ) * (z.2 0 : ℂ) - (z.2 1 : ℂ) * (z.2 1 : ℂ) * (Complex.I * Complex.I)) := by ring
    _ = -((z.2 0 : ℂ) ^ 2 + (z.2 1 : ℂ) ^ 2 + (z.2 2 : ℂ) ^ 2 - (z.1 : ℂ) ^ 2) := by
          rw [hi]; ring
    _ = (z.1 : ℂ) ^ 2 - ((z.2 0 : ℂ) ^ 2 + (z.2 1 : ℂ) ^ 2 + (z.2 2 : ℂ) ^ 2) := by ring

theorem minkowskiConformalChart_mem_range_iff
    (xy : (Fin 4 → ℝ) × (Fin 2 → ℝ)) (hne : xy ≠ 0) (hnull : realQuad 4 2 xy = 0) :
    twistorMk (realQuad 4 2) xy hne hnull ∈ Set.range minkowskiConformalChart ↔
      xy.1 0 + xy.2 0 ≠ 0 := by
  constructor
  · rintro ⟨z, hz⟩
    have hproj := congrArg Subtype.val hz
    change Projectivization.mk ℝ (minkowskiConfToRealQuad42 (conformalNullVec minkowski31Quad z))
        (fun h0 => conformalNullVec_ne_zero minkowski31Quad z
          (minkowskiConfToRealQuad42.injective (h0.trans (map_zero _).symm))) =
      Projectivization.mk ℝ xy hne at hproj
    rw [Projectivization.mk_eq_mk_iff] at hproj
    rcases hproj with ⟨c, hc⟩
    rw [Units.smul_def] at hc
    have hsym := congrArg minkowskiConfToRealQuad42.symm hc
    rw [map_smul, minkowskiConfToRealQuad42.symm_apply_apply] at hsym
    have hu := congrArg (fun p : AdjoinHyperbolic Minkowski13 => p.2.1) hsym
    have hu' : (c : ℝ) * (minkowskiConfToRealQuad42.symm xy).2.1 = 1 := by
      simpa [conformalNullVec] using hu
    have hu_eq : xy.1 0 + xy.2 0 = (minkowskiConfToRealQuad42.symm xy).2.1 := rfl
    rw [hu_eq]
    intro h0
    rw [h0, mul_zero] at hu'
    norm_num at hu'
  · intro hu
    obtain ⟨z, hz⟩ := minkowskiConformalChart_surjective_affine xy hne hnull hu
    exact ⟨z, hz.symm⟩

/-- Inverse linear recovery `ComplexSpacetime → Minkowski13` of `minkowski13ToHermitian`. -/
def hermitianToMinkowski13 (H : ComplexSpacetime) : Minkowski13 :=
  (((H 0 0).re + (H 1 1).re) / 2,
    ![(H 0 1).re, -(H 0 1).im, ((H 0 0).re - (H 1 1).re) / 2])

theorem hermitianToMinkowski13_minkowski13ToHermitian (z : Minkowski13) :
    hermitianToMinkowski13 (minkowski13ToHermitian z) = z := by
  apply Prod.ext
  · simp [hermitianToMinkowski13, minkowski13ToHermitian]
  · ext i
    fin_cases i <;> simp [hermitianToMinkowski13, minkowski13ToHermitian]

theorem minkowski13ToHermitian_hermitianToMinkowski13 {H : ComplexSpacetime}
    (hH : H.IsHermitian) :
    minkowski13ToHermitian (hermitianToMinkowski13 H) = H := by
  have h00 : (H 0 0).im = 0 := by
    have := congrArg Complex.im (congrFun (congrFun hH.eq 0) 0)
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at this
    linarith
  have h11 : (H 1 1).im = 0 := by
    have := congrArg Complex.im (congrFun (congrFun hH.eq 1) 1)
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at this
    linarith
  have h10 : star (H 0 1) = H 1 0 := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH.eq 1) 0
  have h10re : (H 1 0).re = (H 0 1).re := by
    simpa [Complex.star_def, Complex.conj_re] using congrArg Complex.re h10.symm
  have h10im : (H 1 0).im = -(H 0 1).im := by
    simpa [Complex.star_def, Complex.conj_im] using congrArg Complex.im h10.symm
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [minkowski13ToHermitian, hermitianToMinkowski13, h00, h11, h10re, h10im] <;> ring

/-- Explicit chart compatibility equivalence between the `u ≠ 0` affine Minkowski chart on
`TwistorSpace (realQuad 4 2)` and the Cayley–Penrose affine chart `{V ∈ U(2) | det(1 - V) ≠ 0}`. -/
def twistorAffineChartEquivUnitaryChart :
    { p : TwistorSpace (realQuad 4 2) // p ∈ Set.range minkowskiConformalChart } ≃
      { V : ComplexSpacetime //
        V ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧ ((1 : ComplexSpacetime) - V).det ≠ 0 } where
  toFun p :=
    let z := Classical.choose p.2
    ⟨cayleyPenrose (minkowski13ToHermitian z),
      cayleyPenrose_mem_unitaryGroup (minkowski13ToHermitian_isHermitian z),
      one_sub_cayleyPenrose_det_ne_zero (minkowski13ToHermitian_isHermitian z)⟩
  invFun V :=
    let z := hermitianToMinkowski13 (invCayleyPenrose V.1)
    ⟨minkowskiConformalChart z, ⟨z, rfl⟩⟩
  left_inv p := by
    apply Subtype.ext
    dsimp only
    let z := Classical.choose p.2
    have hz : minkowskiConformalChart z = p.1 := Classical.choose_spec p.2
    have hinv : invCayleyPenrose (cayleyPenrose (minkowski13ToHermitian z)) =
        minkowski13ToHermitian z :=
      invCayleyPenrose_cayleyPenrose (minkowski13ToHermitian_isHermitian z)
    rw [hinv, hermitianToMinkowski13_minkowski13ToHermitian, hz]
  right_inv V := by
    apply Subtype.ext
    dsimp only
    let z := hermitianToMinkowski13 (invCayleyPenrose V.1)
    have hmem := Classical.choose_spec (⟨z, rfl⟩ : minkowskiConformalChart z ∈ Set.range minkowskiConformalChart)
    have hzeq : Classical.choose (⟨z, rfl⟩ : minkowskiConformalChart z ∈ Set.range minkowskiConformalChart) = z :=
      minkowskiConformalChart_injective hmem
    rw [hzeq]
    have hH : (invCayleyPenrose V.1).IsHermitian :=
      invCayleyPenrose_isHermitian V.2.1 V.2.2
    rw [minkowski13ToHermitian_hermitianToMinkowski13 hH, cayleyPenrose_invCayleyPenrose V.2.2]

/-- Bridge between the real projective `Q^{3,1} ⊂ ℙ(ℝ^{4,2})` Minkowski chart and the
unitary Cayley–Penrose compactification `cayleyPenrose : Hermitian₂ → U(2)`.
Every `z : Minkowski13` maps injectively both to `TwistorSpace (realQuad 4 2)` and to
`{U ∈ U(2) | (1 - U).det ≠ 0}` via `twistorAffineChartEquivUnitaryChart`, identifying the
`u ≠ 0` affine chart of `TwistorSpace (realQuad 4 2)` with `{V ∈ U(2) | (1 - V).det ≠ 0}`
and matching the `u = 0` boundary at infinity (`xy.1 0 + xy.2 0 = 0`) with the unitary
eigenvalue-`1` boundary `{V ∈ U(2) | (1 - V).det = 0}`. -/
theorem minkowskiConformal_cayleyPenrose_bridge (z : Minkowski13) :
    let X := minkowski13ToHermitian z
    let U := cayleyPenrose X
    U ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
    ((1 : ComplexSpacetime) - U).det ≠ 0 ∧
    invCayleyPenrose U = X ∧
    (U = cayleyPenrose (minkowski13ToHermitian 0) → z = 0) ∧
    (twistorAffineChartEquivUnitaryChart ⟨minkowskiConformalChart z, ⟨z, rfl⟩⟩).1 = U ∧
    (∀ V : ComplexSpacetime, V ∈ Matrix.unitaryGroup (Fin 2) ℂ →
      (((1 : ComplexSpacetime) - V).det ≠ 0 ↔
        ∃ z' : Minkowski13, cayleyPenrose (minkowski13ToHermitian z') = V)) ∧
    (∀ (xy : (Fin 4 → ℝ) × (Fin 2 → ℝ)) (hne : xy ≠ 0) (hnull : realQuad 4 2 xy = 0),
      twistorMk (realQuad 4 2) xy hne hnull ∉ Set.range minkowskiConformalChart ↔
        xy.1 0 + xy.2 0 = 0) ∧
    (∀ V : ComplexSpacetime, ((1 : ComplexSpacetime) - V).det = 0 ↔
      ∃ π : Fin 2 → ℂ, π ≠ 0 ∧ V *ᵥ π = π) := by
  intro X U
  have hX : X.IsHermitian := minkowski13ToHermitian_isHermitian z
  refine ⟨cayleyPenrose_mem_unitaryGroup hX, one_sub_cayleyPenrose_det_ne_zero hX,
    invCayleyPenrose_cayleyPenrose hX, ?_, ?_, ?_, ?_, ?_⟩
  · intro hU0
    have hX0 : X = minkowski13ToHermitian 0 := by
      have hi := congrArg invCayleyPenrose hU0
      rw [invCayleyPenrose_cayleyPenrose hX,
        invCayleyPenrose_cayleyPenrose (minkowski13ToHermitian_isHermitian 0)] at hi
      exact hi
    have h00 := congrFun (congrFun hX0 0) 0
    have h11 := congrFun (congrFun hX0 1) 1
    have h01 := congrFun (congrFun hX0 0) 1
    simp only [X, minkowski13ToHermitian, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply,
      Complex.ofReal_zero, add_zero, sub_zero, zero_mul] at h00 h11 h01
    have hz1 : z.1 = 0 := by
      have hsum : (z.1 + z.2 2 : ℂ) + (z.1 - z.2 2 : ℂ) = 0 := by rw [h00, h11, add_zero]
      have hre := congrArg Complex.re hsum
      simp at hre
      linarith
    have hz22 : z.2 2 = 0 := by
      have hre := congrArg Complex.re h00
      simp [hz1] at hre
      exact hre
    have hz20 : z.2 0 = 0 := by
      have hre := congrArg Complex.re h01
      simp at hre
      exact hre
    have hz21 : z.2 1 = 0 := by
      have him := congrArg Complex.im h01
      simp at him
      exact him
    apply Prod.ext hz1
    ext i
    fin_cases i <;> [exact hz20; exact hz21; exact hz22]
  · dsimp [twistorAffineChartEquivUnitaryChart]
    have hmem := Classical.choose_spec (⟨z, rfl⟩ : minkowskiConformalChart z ∈ Set.range minkowskiConformalChart)
    have hzeq : Classical.choose (⟨z, rfl⟩ : minkowskiConformalChart z ∈ Set.range minkowskiConformalChart) = z :=
      minkowskiConformalChart_injective hmem
    rw [hzeq]
  · intro V hVU
    constructor
    · intro hdet
      refine ⟨hermitianToMinkowski13 (invCayleyPenrose V), ?_⟩
      have hH := invCayleyPenrose_isHermitian hVU hdet
      rw [minkowski13ToHermitian_hermitianToMinkowski13 hH, cayleyPenrose_invCayleyPenrose hdet]
    · rintro ⟨z', rfl⟩
      exact one_sub_cayleyPenrose_det_ne_zero (minkowski13ToHermitian_isHermitian z')
  · intro xy hne hnull
    rw [minkowskiConformalChart_mem_range_iff xy hne hnull, not_ne_iff]
  · intro V
    rw [Matrix.exists_mulVec_eq_zero_iff.symm]
    constructor
    · rintro ⟨π, hπ, hker⟩
      refine ⟨π, hπ, ?_⟩
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hker
      exact hker.symm
    · rintro ⟨π, hπ, hfix⟩
      refine ⟨π, hπ, ?_⟩
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero]
      exact hfix.symm

end MinkowskiCompactification

/-! ## 3. Singularity Locus `{det(1 + X) = 0}` (Bruhat / Cayley Horizon) vs Compact Regularity -/

section BruhatCayleyHorizon

/-- The matrix Cayley singularity locus `{X | (1 + X).det = 0}` (Bruhat / Cayley horizon). -/
def cayleySingularityLocus (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  { X | (1 + X).det = 0 }

/-- The Clifford Cayley horizon `{B | ¬ IsUnit (1 + B)}` where `1 + B` is non-invertible. -/
def cliffordCayleyHorizon {V : Type*} [AddCommGroup V] [Module ℝ V]
    (Q : QuadraticForm ℝ V) (B : CliffordAlgebra Q) : Prop :=
  ¬ IsUnit (1 + B)

theorem cayley_singularity_iff_neg_one_eigenvalue {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    X ∈ cayleySingularityLocus n ↔ ∃ v : Fin n → ℝ, v ≠ 0 ∧ X *ᵥ v = -v := by
  change (1 + X).det = 0 ↔ _
  rw [Matrix.exists_mulVec_eq_zero_iff.symm]
  constructor
  · rintro ⟨v, hv, hker⟩
    refine ⟨v, hv, ?_⟩
    rw [Matrix.add_mulVec, Matrix.one_mulVec] at hker
    exact eq_neg_of_add_eq_zero_right hker
  · rintro ⟨v, hv, heig⟩
    refine ⟨v, hv, ?_⟩
    rw [Matrix.add_mulVec, Matrix.one_mulVec, heig, add_neg_cancel]

theorem clifford_cayley_horizon_of_sq_one {V : Type*} [AddCommGroup V] [Module ℝ V]
    (Q : QuadraticForm ℝ V) {B : CliffordAlgebra Q}
    (hrev : CliffordAlgebra.reverse B = -B)
    (hB : B * B = (1 : CliffordAlgebra Q)) :
    cliffordCayleyHorizon Q B := by
  intro hU
  have hprod : (1 + B) * (1 - B) = (0 : CliffordAlgebra Q) := by
    calc (1 + B) * (1 - B) = 1 - B * B := by noncomm_ring
      _ = 1 - 1 := by rw [hB]
      _ = 0 := sub_self 1
  have h1m : 1 - B = 0 := (IsUnit.mul_right_eq_zero hU).mp hprod
  have hB1 : B = 1 := (sub_eq_zero.mp h1m).symm
  rw [hB1, CliffordAlgebra.reverse.map_one] at hrev
  have h2 : algebraMap ℝ (CliffordAlgebra Q) 2 = algebraMap ℝ (CliffordAlgebra Q) 0 := by
    have hsub := congrArg (fun z : CliffordAlgebra Q => 1 - z) hrev
    rw [sub_self, sub_neg_eq_add] at hsub
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, zero_smul,
      two_smul ℝ (1 : CliffordAlgebra Q)]
    exact hsub.symm
  have : Nontrivial (CliffordAlgebra Q) :=
    (CliffordAlgebra.equivExterior Q).symm.injective.nontrivial
  have h20 : (2 : ℝ) = 0 := RingHom.injective (algebraMap ℝ (CliffordAlgebra Q)) h2
  norm_num at h20

/-- Quadric-infinity correspondence for the Bruhat / Cayley horizon:
1. On `TwistorSpace (Q_conf Q)`, points off the affine chart `Set.range (conformalNullEmbed Q)`
   are precisely the `u = 0` boundary at infinity (`Q v = 0`), and conformal inversion
   `(v, 1, -Q v) ↦ (v, -Q v, 1)` maps `conformalNullEmbed Q v` to that infinity locus iff `Q v = 0`.
2. For any `X : Matrix (Fin n) (Fin n) ℝ` with `(1 + X).det ≠ 0`, its rational Cayley transform
   `U = (1 - X) * (1 + X)⁻¹` satisfies `1 + U = 2 • (1 + X)⁻¹`, so `U ∉ cayleySingularityLocus n`:
   the affine Cayley chart omits the horizon `{U | det(1 + U) = 0}` where Cayley inversion
   degenerates, matching the `u = 0` infinity locus on `TwistorSpace (Q_conf Q)`. -/
theorem cayley_horizon_corresponds_to_quadric_infinity
    {V : Type*} [AddCommGroup V] [Module ℝ V] (Q : QuadraticForm ℝ V) {n : ℕ}
    (X : Matrix (Fin n) (Fin n) ℝ) (hDet : (1 + X).det ≠ 0) :
    let U := (1 - X) * (1 + X)⁻¹
    1 + U = (2 : ℝ) • (1 + X)⁻¹ ∧
    U ∉ cayleySingularityLocus n ∧
    (∀ (v : V) (u w : ℝ) (hne : (v, u, w) ≠ (0 : AdjoinHyperbolic V))
        (hnull : Q_conf Q (v, u, w) = 0),
      (twistorMk (Q_conf Q) (v, u, w) hne hnull ∉ Set.range (conformalNullEmbed Q) ↔ u = 0) ∧
      (u = 0 → Q v = 0)) ∧
    (∀ v : V,
      twistorMk (Q_conf Q) (v, -Q v, 1)
          (fun h => by
            have h2 := congrArg (fun z : AdjoinHyperbolic V => z.2.2) h
            norm_num at h2)
          (by simp [Q_conf_apply, mul_comm]) ∉ Set.range (conformalNullEmbed Q) ↔ Q v = 0) := by
  intro U
  have hunit : IsUnit (1 + X).det := isUnit_iff_ne_zero.mpr hDet
  have h1pU : 1 + U = (2 : ℝ) • (1 + X)⁻¹ := by
    dsimp [U]
    calc
      1 + (1 - X) * (1 + X)⁻¹
          = (1 + X) * (1 + X)⁻¹ + (1 - X) * (1 + X)⁻¹ := by
              rw [Matrix.mul_nonsing_inv _ hunit]
      _ = ((1 + X) + (1 - X)) * (1 + X)⁻¹ := by rw [← add_mul]
      _ = ((2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) * (1 + X)⁻¹ := by
            congr 1; ext i j; simp [two_mul]
      _ = (2 : ℝ) • (1 + X)⁻¹ := by simp
  have hUnot : U ∉ cayleySingularityLocus n := by
    change (1 + U).det ≠ 0
    rw [h1pU, Matrix.det_smul, Fintype.card_fin, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
    exact mul_ne_zero (pow_ne_zero n two_ne_zero) (inv_ne_zero hDet)
  have hchart :
      ∀ (v : V) (u w : ℝ) (hne : (v, u, w) ≠ (0 : AdjoinHyperbolic V))
          (hnull : Q_conf Q (v, u, w) = 0),
        (twistorMk (Q_conf Q) (v, u, w) hne hnull ∉ Set.range (conformalNullEmbed Q) ↔ u = 0) ∧
        (u = 0 → Q v = 0) := by
    intro v u w hne hnull
    have hsurj := conformalNullEmbed_chart_surjective Q v u w hne hnull
    refine ⟨?_, hsurj.2⟩
    constructor
    · intro hnot
      by_contra hu
      exact hnot ⟨u⁻¹ • v, (hsurj.1 hu).symm⟩
    · rintro rfl ⟨v', hv'⟩
      have hproj := congrArg Subtype.val hv'
      change Projectivization.mk ℝ (conformalNullVec Q v') (conformalNullVec_ne_zero Q v') =
        Projectivization.mk ℝ (v, (0 : ℝ), w) hne at hproj
      rw [Projectivization.mk_eq_mk_iff] at hproj
      rcases hproj with ⟨c, hc⟩
      rw [Units.smul_def] at hc
      have h2 := congrArg (fun z : AdjoinHyperbolic V => z.2.1) hc
      simp only [conformalNullVec, Prod.smul_snd, Prod.smul_fst, smul_eq_mul] at h2
      norm_num at h2
  refine ⟨h1pU, hUnot, hchart, fun v => ?_⟩
  have hinv := (hchart v (-Q v) 1
    (fun h => by
      have h2 := congrArg (fun z : AdjoinHyperbolic V => z.2.2) h
      norm_num at h2)
    (by simp [Q_conf_apply, mul_comm])).1
  simpa [neg_eq_zero] using hinv

/-- Explicit hyperbolic boost generator `E₀₅ + E₅₀` in `so55KreinLieSubalgebra`
lying directly on the Bruhat / Cayley horizon `(1 + X).det = 0`. -/
def splitHorizonLieGen : Matrix (Fin 10) (Fin 10) ℝ :=
  Matrix.single 0 5 (1 : ℝ) + Matrix.single 5 0 (1 : ℝ)

theorem splitHorizonLieGen_mem_so55 :
    splitHorizonLieGen ∈ so55KreinLieSubalgebra := by
  change splitHorizonLieGenᵀ * J55 + J55 * splitHorizonLieGen = 0
  ext i j
  simp only [splitHorizonLieGen, Matrix.transpose_add, Matrix.transpose_single,
    Matrix.add_apply, Matrix.mul_apply, J55, Matrix.diagonal_apply, Matrix.single_apply,
    Matrix.zero_apply]
  fin_cases i <;> fin_cases j <;> simp

theorem splitHorizonLieGen_det_zero :
    (1 + splitHorizonLieGen).det = 0 := by
  rw [show (1 + splitHorizonLieGen).det = 0 ↔ splitHorizonLieGen ∈ cayleySingularityLocus 10 from Iff.rfl]
  rw [cayley_singularity_iff_neg_one_eigenvalue]
  refine ⟨Pi.single 0 (1 : ℝ) - Pi.single 5 (1 : ℝ), ?_, ?_⟩
  · intro h
    have h0 := congrFun h 0
    simp at h0
  · ext i
    simp only [splitHorizonLieGen, Matrix.mulVec_sub,
      Matrix.mulVec_single, Pi.sub_apply, Pi.neg_apply, Pi.single_apply]
    fin_cases i <;> simp

theorem exists_so55_cayley_horizon_witness :
    ∃ X ∈ so55KreinLieSubalgebra, (1 + X).det = 0 :=
  ⟨splitHorizonLieGen, splitHorizonLieGen_mem_so55, splitHorizonLieGen_det_zero⟩

/-- Concrete `O(5, 5)` witness on the Cayley horizon `det(1 + U) = 0` (`coordinateReflectionGL`),
and an `SO(5, 5) \ SO₀(5, 5)` witness (`coordinateReflectionElement * negCoordinateReflectionElement`). -/
theorem exists_O55_cayley_horizon_witness :
    ∃ U ∈ OrthogonalGroup55, ((U : GL10) : O55Matrix) ∈ cayleySingularityLocus 10 := by
  refine ⟨coordinateReflectionGL, coordinateReflectionGL_mem_OrthogonalGroup55, ?_⟩
  change (1 + (coordinateReflectionGL : O55Matrix)).det = 0
  rw [coordinateReflectionGL_val]
  rw [show (1 + coordinateReflection).det = 0 ↔ coordinateReflection ∈ cayleySingularityLocus 10 from Iff.rfl]
  rw [cayley_singularity_iff_neg_one_eigenvalue]
  refine ⟨Pi.single 0 (1 : ℝ), ?_, ?_⟩
  · intro h; have h0 := congrFun h 0; simp at h0
  · ext i
    simp only [coordinateReflection, Matrix.mulVec_diagonal, Pi.neg_apply, Pi.single_apply]
    fin_cases i <;> simp

private lemma single_mul_single_fin10 (i j k l : Fin 10) :
    Matrix.single i j (1 : ℝ) * Matrix.single k l (1 : ℝ) =
      if j = k then Matrix.single i l (1 : ℝ) else 0 := by
  ext a b
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · by_cases hjk : j = k
    · simp [hjk, Matrix.single_apply]
      by_cases hia : i = a <;> by_cases hlb : l = b <;> simp [hia, hlb]
    · simp [hjk, Matrix.single_apply]
      intro hkj; exact False.elim (hjk hkj.symm)
  · intro m _ hm
    simp [Matrix.single_apply, Ne.symm hm]
  · intro hj; exact False.elim (hj (Finset.mem_univ j))

private lemma orthogonal55Det_val_conformal (g : OrthogonalGroup55) :
    ((orthogonal55Det g : ℝˣ) : ℝ) = ((g : GL10) : O55Matrix).det := by
  simp [orthogonal55Det, Matrix.GeneralLinearGroup.det]

set_option maxRecDepth 2048 in
private lemma splitHorizon_g_props (g : OrthogonalGroup55) (U : O55Matrix)
    (hg_val : ((g : GL10) : O55Matrix) = U)
    (hUdet : U.det = 1)
    (hU_poly : U = 1 - (2 / 3 : ℝ) • ((4 : ℝ) •
        (Matrix.single (0 : Fin 10) 0 (1 : ℝ) + Matrix.single (5 : Fin 10) 5 (1 : ℝ))) +
      (2 / 3 : ℝ) • ((2 : ℝ) • splitHorizonLieGen)) :
    g ∈ specialOrthogonal55 ∧
    (block11 g).det = -5 / 3 ∧
    (block11 g).det < 0 ∧
    g ∉ SO0_55 := by
  have hg_SO : g ∈ specialOrthogonal55 := by
    rw [InfoGeometry.Canonical.O55Representation.specialOrthogonal55, MonoidHom.mem_ker]
    apply Units.ext
    rw [orthogonal55Det_val_conformal, hg_val, Units.val_one]
    exact hUdet
  have hblk_eq : block11 g = Matrix.diagonal (fun k : Fin 5 => if k = 0 then (-5 / 3 : ℝ) else 1) := by
    ext i j
    have hij : block11 g i j = ((g : GL10) : O55Matrix) (i.castAdd 5) (j.castAdd 5) := rfl
    rw [hij, hg_val, hU_poly]
    dsimp [splitHorizonLieGen]
    have h0i : (0 : Fin 10) = i.castAdd 5 ↔ i = 0 :=
      ⟨fun h => Fin.ext (by simpa using (congrArg Fin.val h).symm), fun h => by subst h; rfl⟩
    have h0j : (0 : Fin 10) = j.castAdd 5 ↔ j = 0 :=
      ⟨fun h => Fin.ext (by simpa using (congrArg Fin.val h).symm), fun h => by subst h; rfl⟩
    have h5i : (5 : Fin 10) ≠ i.castAdd 5 := fun h => by
      have hv := congrArg Fin.val h; simp at hv; omega
    have h5j : (5 : Fin 10) ≠ j.castAdd 5 := fun h => by
      have hv := congrArg Fin.val h; simp at hv; omega
    simp only [Matrix.one_apply, Matrix.single_apply, Matrix.diagonal_apply, Fin.castAdd_inj,
      h0i, h0j, h5i, h5j, false_and, and_false, ↓reduceIte, mul_zero, add_zero]
    by_cases hi0 : i = 0
    · subst hi0
      by_cases hj0 : j = 0
      · subst hj0; simp; norm_num
      · simp [hj0, Ne.symm hj0]
    · by_cases hij' : i = j
      · subst hij'; simp [hi0]
      · simp [hi0, hij']
  have hblk_det : (block11 g).det = -5 / 3 := by
    rw [hblk_eq, Matrix.det_diagonal]
    norm_num [Fin.prod_univ_five]
  have hblk_neg : (block11 g).det < 0 := by
    rw [hblk_det]; norm_num
  have hg_not_SO0 : g ∉ SO0_55 := by
    intro hSO0
    have hpair : componentPair55 g = 1 := MonoidHom.mem_ker.mp hSO0
    have h1 : detPlus55 g = 1 := congrArg Prod.fst hpair
    have hval : detPlus55 g = signUnit (block11 g).det := rfl
    rw [hval, hblk_det] at h1
    simp [signUnit] at h1
  exact ⟨hg_SO, hblk_det, hblk_neg, hg_not_SO0⟩

private lemma splitHorizon_two_data :
    let X : Matrix (Fin 10) (Fin 10) ℝ := (2 : ℝ) • splitHorizonLieGen
    let U : Matrix (Fin 10) (Fin 10) ℝ := (1 - X) * (1 + X)⁻¹
    X ∈ so55KreinLieSubalgebra ∧
    (1 + (1 / 2 : ℝ) • X).det = 0 ∧
    (1 + X).det ≠ 0 ∧
    U.det = 1 ∧
    U = 1 - (2 / 3 : ℝ) • ((4 : ℝ) •
        (Matrix.single (0 : Fin 10) 0 (1 : ℝ) + Matrix.single (5 : Fin 10) 5 (1 : ℝ))) +
      (2 / 3 : ℝ) • ((2 : ℝ) • splitHorizonLieGen) ∧
    Uᵀ * O55Form * U = O55Form := by
  intro X U
  have hX : X ∈ so55KreinLieSubalgebra := by
    change Xᵀ * J55 + J55 * X = 0
    dsimp [X]
    rw [smul_mul_assoc, mul_smul_comm, ← smul_add,
      show splitHorizonLieGenᵀ * J55 + J55 * splitHorizonLieGen = 0 from splitHorizonLieGen_mem_so55,
      smul_zero]
  have hhalf : (1 / 2 : ℝ) • X = splitHorizonLieGen := by
    dsimp [X]; rw [smul_smul]; norm_num
  have hdet0 : (1 + (1 / 2 : ℝ) • X).det = 0 := by
    rw [hhalf]; exact splitHorizonLieGen_det_zero
  have hX2 : X * X = (4 : ℝ) • (Matrix.single (0 : Fin 10) 0 (1 : ℝ) +
      Matrix.single (5 : Fin 10) 5 (1 : ℝ)) := by
    have hsq : splitHorizonLieGen * splitHorizonLieGen =
        Matrix.single (0 : Fin 10) 0 (1 : ℝ) + Matrix.single (5 : Fin 10) 5 (1 : ℝ) := by
      dsimp [splitHorizonLieGen]
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
        single_mul_single_fin10 0 5 0 5, single_mul_single_fin10 5 0 5 0,
        single_mul_single_fin10 0 5 5 0, single_mul_single_fin10 5 0 0 5]
      simp
    dsimp [X]
    rw [smul_mul_smul_comm, hsq]
    norm_num
  have hX3 : X * (X * X) = (4 : ℝ) • X := by
    have hcube : splitHorizonLieGen * (Matrix.single (0 : Fin 10) 0 (1 : ℝ) +
        Matrix.single (5 : Fin 10) 5 (1 : ℝ)) = splitHorizonLieGen := by
      dsimp [splitHorizonLieGen]
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_mul,
        single_mul_single_fin10 0 5 0 0, single_mul_single_fin10 0 5 5 5,
        single_mul_single_fin10 5 0 0 0, single_mul_single_fin10 5 0 5 5]
      simp [add_comm]
    rw [hX2, Matrix.mul_smul]
    dsimp [X]
    rw [Matrix.smul_mul, hcube, smul_smul]
  have hinv_right : (1 + X) * ((1 : Matrix (Fin 10) (Fin 10) ℝ) - (1 / 3 : ℝ) • (X * X) +
      (1 / 3 : ℝ) • X) = 1 := by
    have h43 : X + (1 / 3 : ℝ) • X = (4 / 3 : ℝ) • X := by
      calc
        X + (1 / 3 : ℝ) • X = (1 : ℝ) • X + (1 / 3 : ℝ) • X := by rw [one_smul]
        _ = (1 + 1 / 3 : ℝ) • X := (add_smul _ _ _).symm
        _ = (4 / 3 : ℝ) • X := by norm_num
    calc
      (1 + X) * ((1 : Matrix (Fin 10) (Fin 10) ℝ) - (1 / 3 : ℝ) • (X * X) + (1 / 3 : ℝ) • X)
          = ((1 : Matrix (Fin 10) (Fin 10) ℝ) - (1 / 3 : ℝ) • (X * X) + (1 / 3 : ℝ) • X) +
              X * ((1 : Matrix (Fin 10) (Fin 10) ℝ) - (1 / 3 : ℝ) • (X * X) + (1 / 3 : ℝ) • X) := by
            rw [add_mul, one_mul]
      _ = (1 - (1 / 3 : ℝ) • (X * X) + (1 / 3 : ℝ) • X) +
            (X - (1 / 3 : ℝ) • (X * (X * X)) + (1 / 3 : ℝ) • (X * X)) := by
            rw [mul_add, mul_sub, mul_one, mul_smul_comm (1 / 3 : ℝ) X (X * X),
              mul_smul_comm (1 / 3 : ℝ) X X]
      _ = 1 + (X + (1 / 3 : ℝ) • X) - (1 / 3 : ℝ) • (X * (X * X)) := by abel
      _ = 1 + (4 / 3 : ℝ) • X - (1 / 3 : ℝ) • ((4 : ℝ) • X) := by rw [h43, hX3]
      _ = 1 := by
            rw [smul_smul (1 / 3 : ℝ) (4 : ℝ) X]
            have hsc : (1 / 3 : ℝ) * 4 = 4 / 3 := by norm_num
            rw [hsc, add_sub_cancel_right]
  have hdet1 : (1 + X).det ≠ 0 := by
    intro hz
    have h0 := congrArg Matrix.det hinv_right
    rw [Matrix.det_mul, hz, zero_mul, Matrix.det_one] at h0
    norm_num at h0
  have hrel : (1 + X)ᵀ * J55 = J55 * (1 - X) := by
    have hskew : Xᵀ * J55 + J55 * X = 0 := hX
    rw [Matrix.transpose_add, Matrix.transpose_one, add_mul, one_mul, Matrix.mul_sub,
      Matrix.mul_one, eq_neg_of_add_eq_zero_left hskew, sub_eq_add_neg]
  have hdet_eq : (1 - X).det = (1 + X).det := by
    have hdet := congrArg Matrix.det hrel
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hdet
    have hJdet : J55.det ≠ 0 := by
      intro hz
      have h1 : (J55 * J55).det = 0 := by rw [Matrix.det_mul, hz, zero_mul]
      rw [J55_mul_self, Matrix.det_one] at h1
      norm_num at h1
    exact (mul_left_cancel₀ hJdet (by linarith [hdet])).symm
  have hUdet : U.det = 1 := by
    dsimp [U]
    rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv, hdet_eq,
      mul_inv_cancel₀ hdet1]
  have hinv_eq : (1 + X)⁻¹ = (1 : Matrix (Fin 10) (Fin 10) ℝ) -
      (1 / 3 : ℝ) • (X * X) + (1 / 3 : ℝ) • X :=
    Matrix.inv_eq_right_inv hinv_right
  have hU_poly : U = 1 - (2 / 3 : ℝ) • ((4 : ℝ) •
      (Matrix.single (0 : Fin 10) 0 (1 : ℝ) + Matrix.single (5 : Fin 10) 5 (1 : ℝ))) +
      (2 / 3 : ℝ) • ((2 : ℝ) • splitHorizonLieGen) := by
    rw [← hX2]
    dsimp [U]
    rw [hinv_eq, sub_mul, one_mul, mul_add, mul_sub, mul_one,
      mul_smul_comm (1 / 3 : ℝ) X (X * X), mul_smul_comm (1 / 3 : ℝ) X X, hX3]
    dsimp [X]
    module
  have hU_mem : Uᵀ * O55Form * U = O55Form := by
    have hunit : IsUnit (1 + X).det := isUnit_iff_ne_zero.mpr hdet1
    have hR : (1 + X) * (1 + X)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hunit
    have h_skew : O55Form * X + star X * O55Form = 0 := by
      have hX' : Xᵀ * J55 + J55 * X = 0 := hX
      change J55 * X + Xᵀ * J55 = 0
      rw [add_comm]
      exact hX'
    have h_res := krein_cayley_preserves_metric h_skew hR
    rw [cayley, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h_res
    exact h_res
  exact ⟨hX, hdet0, hdet1, hUdet, hU_poly, hU_mem⟩

private def splitHorizonG : OrthogonalGroup55 :=
  let U : O55Matrix :=
    (1 - (2 : ℝ) • splitHorizonLieGen) * (1 + (2 : ℝ) • splitHorizonLieGen)⁻¹
  ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero U
      (by rw [splitHorizon_two_data.2.2.2.1]; exact one_ne_zero),
    splitHorizon_two_data.2.2.2.2.2⟩

private lemma splitHorizonG_val :
    ((splitHorizonG : GL10) : O55Matrix) =
      (1 - (2 : ℝ) • splitHorizonLieGen) * (1 + (2 : ℝ) • splitHorizonLieGen)⁻¹ := rfl

attribute [irreducible] splitHorizonG

set_option maxRecDepth 2048 in
/-- Crossing the Bruhat/Cayley horizon along `t ↦ (1 - t X)(1 + t X)⁻¹`:
for `X = 2 • splitHorizonLieGen ∈ so55KreinLieSubalgebra`, `t = 1/2` hits the horizon
`det(1 + t X) = 0`, while at `t = 1`, `U = (1 - X)(1 + X)⁻¹` lifts to `g ∈ specialOrthogonal55`
with `(block11 g).det = -5 / 3 < 0`, hence `g ∉ SO0_55` (`g ∈ SO(5, 5) \ SO₀(5, 5)`). -/
theorem splitHorizon_path_crosses_to_other_SO_component :
    let X : Matrix (Fin 10) (Fin 10) ℝ := (2 : ℝ) • splitHorizonLieGen
    let U : Matrix (Fin 10) (Fin 10) ℝ := (1 - X) * (1 + X)⁻¹
    X ∈ so55KreinLieSubalgebra ∧
    (1 + (1 / 2 : ℝ) • X).det = 0 ∧
    (1 + X).det ≠ 0 ∧
    U.det = 1 ∧
    ∃ g : OrthogonalGroup55,
      ((g : GL10) : O55Matrix) = U ∧
      g ∈ specialOrthogonal55 ∧
      (block11 g).det = -5 / 3 ∧
      (block11 g).det < 0 ∧
      g ∉ SO0_55 := by
  have hd := splitHorizon_two_data
  obtain ⟨hg_SO, hblk_det, hblk_neg, hg_not_SO0⟩ :=
    splitHorizon_g_props splitHorizonG
      ((1 - (2 : ℝ) • splitHorizonLieGen) * (1 + (2 : ℝ) • splitHorizonLieGen)⁻¹)
      splitHorizonG_val hd.2.2.2.1 hd.2.2.2.2.1
  exact ⟨hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1,
    splitHorizonG, splitHorizonG_val, hg_SO, hblk_det, hblk_neg, hg_not_SO0⟩

/-- Contrast with the split horizon: on the entire maximal compact subalgebra
`so(5) ⊕ so(5)` (`so55SplitLie` with `IsO55Even`), `(1 + X).det > 0` unconditionally. -/
theorem compact_so5xso5_cayley_invertible {X : Mat55}
    (hX : IsO55Even X) :
    0 < (1 + X).det := by
  have hskew : Xᵀ = -X := isO55Even_transpose hX
  have hne : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 + t • X).det ≠ 0 := by
    intro t _ hdet
    obtain ⟨v, hv, hker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hdot : ((1 + t • X) *ᵥ v) ⬝ᵥ ((1 + t • X) *ᵥ v) = 0 := by
      rw [hker, dotProduct_zero]
    have htrans : (t • X)ᵀ = -(t • X) := by
      rw [Matrix.transpose_smul, hskew, smul_neg]
    have hsym : ∀ u : SplitIndex → ℝ, u ⬝ᵥ ((t • X) *ᵥ u) = 0 := by
      intro u
      have h2 : u ⬝ᵥ ((t • X) *ᵥ u) = ((t • X)ᵀ *ᵥ u) ⬝ᵥ u := by
        calc
          u ⬝ᵥ ((t • X) *ᵥ u) = (u ᵥ* (t • X)) ⬝ᵥ u := Matrix.dotProduct_mulVec _ _ _
          _ = ((t • X)ᵀ *ᵥ u) ⬝ᵥ u := by rw [Matrix.mulVec_transpose]
      rw [htrans, Matrix.neg_mulVec, neg_dotProduct] at h2
      rw [dotProduct_comm ((t • X) *ᵥ u) u] at h2
      linarith
    have hexpand : ((1 + t • X) *ᵥ v) ⬝ᵥ ((1 + t • X) *ᵥ v) =
        v ⬝ᵥ v + ((t • X) *ᵥ v) ⬝ᵥ ((t • X) *ᵥ v) := by
      rw [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add, add_dotProduct, add_dotProduct]
      have hcross1 : v ⬝ᵥ ((t • X) *ᵥ v) = 0 := hsym v
      have hcross2 : ((t • X) *ᵥ v) ⬝ᵥ v = 0 := by rw [dotProduct_comm, hcross1]
      rw [hcross1, hcross2]
      ring
    rw [hexpand] at hdot
    have hvpos : 0 < v ⬝ᵥ v := by
      have hnn : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg (fun i _ => mul_self_nonneg (v i))
      rcases eq_or_lt_of_le hnn with h0 | hpos
      · exfalso; apply hv; ext i
        have hle : v i * v i ≤ v ⬝ᵥ v :=
          Finset.single_le_sum (fun j _ => mul_self_nonneg (v j)) (Finset.mem_univ i)
        rw [← h0] at hle
        exact mul_self_eq_zero.mp (le_antisymm hle (mul_self_nonneg (v i)))
      · exact hpos
    have hXnn : 0 ≤ ((t • X) *ᵥ v) ⬝ᵥ ((t • X) *ᵥ v) :=
      Finset.sum_nonneg (fun i _ => mul_self_nonneg (((t • X) *ᵥ v) i))
    linarith
  let f : ℝ → ℝ := fun t => (1 + t • X).det
  have hf_cont : Continuous f :=
    Continuous.matrix_det (continuous_const.add (continuous_id.smul continuous_const))
  have hf0 : f 0 = 1 := by simp [f]
  have hf1_ne : f 1 ≠ 0 := hne 1 ⟨by norm_num, by norm_num⟩
  by_contra hle
  push Not at hle
  have hf1_le : f 1 ≤ 0 := by simpa [f] using hle
  have hf0_ge : (0 : ℝ) ≤ f 0 := by rw [hf0]; norm_num
  have hmem : (0 : ℝ) ∈ Set.Icc (f 1) (f 0) := ⟨hf1_le, hf0_ge⟩
  obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hf_cont.continuousOn hmem
  exact hne t ht hft

end BruhatCayleyHorizon

/-! ## 4. Closed Non-Commutativity Witnesses (OpenGauss T16) -/

theorem conformalO55_noncommutative :
    ∃ A B : Matrix (Fin 10) (Fin 10) ℝ, A * B ≠ B * A :=
  ⟨genX, genY, genX_genY_noncomm⟩

theorem complexSpacetime_noncommutative :
    ∃ A B : ComplexSpacetime, A * B ≠ B * A := by
  refine ⟨Matrix.single 0 1 1, Matrix.single 1 0 1, ?_⟩
  intro h
  have h00 := congrFun (congrFun h 0) 0
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two] at h00
  simp at h00

theorem cl55_conformal_noncommutative :
    ι55 (e_pos 0) * ι55 (f_neg 0) ≠ ι55 (f_neg 0) * ι55 (e_pos 0) := by
  intro h
  have hanti := orthogonal_anticomm 0 0
  have h2 : (2 : ℝ) • (ι55 (e_pos 0) * ι55 (f_neg 0)) = 0 := by
    calc (2 : ℝ) • (ι55 (e_pos 0) * ι55 (f_neg 0))
        = ι55 (e_pos 0) * ι55 (f_neg 0) + ι55 (e_pos 0) * ι55 (f_neg 0) := two_smul ℝ _
      _ = ι55 (e_pos 0) * ι55 (f_neg 0) + ι55 (f_neg 0) * ι55 (e_pos 0) := by rw [← h]
      _ = 0 := hanti
  have h0 : ι55 (e_pos 0) * ι55 (f_neg 0) = 0 := by
    have := congrArg ((1 / 2 : ℝ) • ·) h2
    simpa [smul_smul] using this
  have hsq : (ι55 (e_pos 0) * ι55 (f_neg 0)) * (ι55 (e_pos 0) * ι55 (f_neg 0)) = 1 := by
    have hanti' : ι55 (f_neg 0) * ι55 (e_pos 0) = -(ι55 (e_pos 0) * ι55 (f_neg 0)) :=
      eq_neg_of_add_eq_zero_right hanti
    calc (ι55 (e_pos 0) * ι55 (f_neg 0)) * (ι55 (e_pos 0) * ι55 (f_neg 0))
        = ι55 (e_pos 0) * (ι55 (f_neg 0) * ι55 (e_pos 0)) * ι55 (f_neg 0) := by noncomm_ring
      _ = -(ι55 (e_pos 0) * (ι55 (e_pos 0) * ι55 (f_neg 0)) * ι55 (f_neg 0)) := by
            rw [hanti']; noncomm_ring
      _ = -((ι55 (e_pos 0) * ι55 (e_pos 0)) * (ι55 (f_neg 0) * ι55 (f_neg 0))) := by noncomm_ring
      _ = -(1 * (-1 : Cl55)) := by rw [e_pos_mul_self 0, f_neg_mul_self 0]
      _ = 1 := by noncomm_ring
  rw [h0, zero_mul] at hsq
  have h10 : (1 : Cl55) = 0 := hsq.symm
  have : Nontrivial Cl55 :=
    (CliffordAlgebra.equivExterior Q55).symm.injective.nontrivial
  exact one_ne_zero h10

end InfoGeometry.Twistor.CliffordPQConformalCompactification
