/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Categorical.IdempotentGrassmannianActionGroupoid
import InfoGeometry.Categorical.StarProjectionUnitaryActionGroupoid
import InfoGeometry.Categorical.PartialIsometryGroupoid
import InfoGeometry.Categorical.StarProjectionPartialIsometryBridge
import InfoGeometry.OperatorAlgebra.RealProjectionMurrayVonNeumann
import InfoGeometry.Categorical.FinitePairGroupoidConvolution
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Separation of projection, partial-isometry, and Cartan groupoid layers

This module connects `StarProjectionUnitaryActionGroupoid` (`U(M) ⋉ P(M)`),
`PartialIsometryGroupoid` (`G_PI(M)`), and `MurrayVonNeumannEquivalent`, and establishes
strict separations between:
1. `U(M) ⋉ P(M)` and the algebraic idempotent groupoid `Mˣ ⋉ E(M)` (faithful, not full);
2. `U(M) ⋉ P(M)` and `PartialIsometryGroupoid` (connectedness differs on infinite Hilbert spaces);
3. Projection groupoids (`U(M₂(ℂ)) ⋉ P(M₂(ℂ))`, `G_PI(M₂(ℂ))`) and the finite pair groupoid
   `PairGroupoid (Fin 2)` modeling the Weyl groupoid of a diagonal Cartan MASA.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Categorical.GroupoidLayerSeparation

open CategoryTheory

/-! ### Matrix noncommutativity witness -/

/-- Upper-right matrix unit in `M₂(ℂ)`. -/
def m2E01 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]

/-- Lower-left matrix unit in `M₂(ℂ)`. -/
def m2E10 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]

/-- Explicit noncommutativity witness on `Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem m2_noncommutative_witness : m2E01 * m2E10 ≠ m2E10 * m2E01 := by
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h
  simp [m2E01, m2E10] at h00

/-! ### Section 1 (`G1`): Unitary Action Groupoid vs. Algebraic Idempotent Groupoid -/

/-- The object carrier of `StarProjectionUnitaryActionGroupoid` is canonically equivalent
to `PartialIsometryGroupoid.Projection`. -/
def unitaryProjectionPointEquiv (B : Type*) [Ring B] [StarRing B] :
    StarProjectionUnitaryActionGroupoid.Point B ≃ PartialIsometryGroupoid.Projection B :=
  Equiv.refl _

private def shearUnitM2C : (Matrix (Fin 2) (Fin 2) ℂ)ˣ where
  val := !![(1 : ℂ), 1; 0, 1]
  inv := !![(1 : ℂ), -1; 0, 1]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num

/-- `G1` witness: `projectionToIdempotentFunctor` is faithful on every star ring, yet fails to be
full on `Matrix (Fin 2) (Fin 2) ℂ` due to nonunitary centralizing units such as `!![1, 1; 0, 1]`. -/
theorem projectionToIdempotentFunctor_faithful_not_full_witness :
    Functor.Faithful
        (StarProjectionUnitaryActionGroupoid.projectionToIdempotentFunctor
          (Matrix (Fin 2) (Fin 2) ℂ)) ∧
      ¬ Functor.Full
        (StarProjectionUnitaryActionGroupoid.projectionToIdempotentFunctor
          (Matrix (Fin 2) (Fin 2) ℂ)) := by
  refine ⟨StarProjectionUnitaryActionGroupoid.projectionToIdempotentFunctorFaithful _, ?_⟩
  let p : StarProjectionUnitaryActionGroupoid.Point (Matrix (Fin 2) (Fin 2) ℂ) :=
    ⟨1, IsStarProjection.one _⟩
  refine StarProjectionUnitaryActionGroupoid.projectionToIdempotentFunctor_not_full_of_nonunitary_stabilizer
    (B := Matrix (Fin 2) (Fin 2) ℂ) p shearUnitM2C (by simp [p]) ?_
  intro hstar
  have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 1) hstar
  simp [shearUnitM2C, Matrix.star_eq_conjTranspose, Matrix.mul_apply] at h11

/-! ### Section 2 (`G2`): Partial-Isometry Groupoid & Murray–von Neumann Equivalence Bridge -/

/-- Any morphism in `PartialIsometryGroupoid` witnesses Murray–von Neumann equivalence
unconditionally on an arbitrary `[Ring A] [StarRing A]`. -/
theorem partialIsometryArrow_implies_murrayVonNeumannEquivalent
    {A : Type*} [Ring A] [StarRing A]
    {p q : PartialIsometryGroupoid.Projection A}
    (f : PartialIsometryGroupoid.Arrow p q) :
    InfoGeometry.OperatorAlgebra.MurrayVonNeumannEquivalent (p : A) (q : A) :=
  ⟨f.val, f.source_eq, f.range_eq⟩

/-- Under non-degeneracy (`star x * x = 0 → x = 0`), a Murray–von Neumann intertwiner between
star projections automatically satisfies the partial-isometry identity `v * star v * v = v`. -/
theorem partialIsometry_of_mvn_of_positivity
    {A : Type*} [Ring A] [StarRing A]
    (hpos : ∀ x : A, star x * x = 0 → x = 0)
    {p : PartialIsometryGroupoid.Projection A}
    {v : A} (hvp : star v * v = (p : A)) :
    v * star v * v = v := by
  have hzero : star (v - v * (p : A)) * (v - v * (p : A)) = 0 := by
    have hp_star : star (p : A) = (p : A) := p.2.isSelfAdjoint.star_eq
    have hp_idem : (p : A) * (p : A) = (p : A) := p.2.isIdempotentElem.eq
    calc
      star (v - v * (p : A)) * (v - v * (p : A))
          = (star v - star (p : A) * star v) * (v - v * (p : A)) := by
              rw [star_sub, star_mul]
      _ = (star v - (p : A) * star v) * (v - v * (p : A)) := by
              rw [hp_star]
      _ = star v * v - star v * v * (p : A) - (p : A) * (star v * v) +
            (p : A) * (star v * v) * (p : A) := by
              noncomm_ring
      _ = (p : A) - (p : A) * (p : A) - (p : A) * (p : A) +
            (p : A) * (p : A) * (p : A) := by
              rw [hvp]
      _ = 0 := by
              rw [hp_idem, hp_idem]
              abel
  have hvp_eq : v = v * (p : A) := sub_eq_zero.mp (hpos _ hzero)
  calc
    v * star v * v = v * (star v * v) := mul_assoc _ _ _
    _ = v * (p : A) := by rw [hvp]
    _ = v := hvp_eq.symm

/-- Exact equivalence between nonempty partial-isometry arrows and Murray–von Neumann
equivalence under star-ring positivity (`star x * x = 0 → x = 0`). -/
theorem nonempty_partialIsometryArrow_iff_murrayVonNeumannEquivalent
    {A : Type*} [Ring A] [StarRing A]
    (hpos : ∀ x : A, star x * x = 0 → x = 0)
    (p q : PartialIsometryGroupoid.Projection A) :
    Nonempty (PartialIsometryGroupoid.Arrow p q) ↔
      InfoGeometry.OperatorAlgebra.MurrayVonNeumannEquivalent (p : A) (q : A) := by
  constructor
  · rintro ⟨f⟩
    exact partialIsometryArrow_implies_murrayVonNeumannEquivalent f
  · rintro ⟨v, hvp, hvq⟩
    exact ⟨{
      val := v
      partial_isometry := partialIsometry_of_mvn_of_positivity hpos hvp
      source_eq := hvp
      range_eq := hvq
    }⟩

/-- Unconditional equivalence between nonempty partial-isometry arrows and Murray–von Neumann
equivalence over an arbitrary `[Ring A] [StarRing A]` (without requiring `star x * x = 0 → x = 0`),
obtained by replacing a raw intertwiner `v` with `w := (q : A) * v * (p : A)`. -/
theorem nonempty_partialIsometryArrow_iff_murrayVonNeumannEquivalent_unconditional
    {A : Type*} [Ring A] [StarRing A]
    (p q : PartialIsometryGroupoid.Projection A) :
    Nonempty (PartialIsometryGroupoid.Arrow p q) ↔
      InfoGeometry.OperatorAlgebra.MurrayVonNeumannEquivalent (p : A) (q : A) := by
  constructor
  · rintro ⟨f⟩
    exact partialIsometryArrow_implies_murrayVonNeumannEquivalent f
  · rintro ⟨v, hvp, hvq⟩
    have hp_star : star (p : A) = (p : A) := p.2.isSelfAdjoint.star_eq
    have hp_idem : (p : A) * (p : A) = (p : A) := p.2.isIdempotentElem.eq
    have hq_star : star (q : A) = (q : A) := q.2.isSelfAdjoint.star_eq
    have hq_idem : (q : A) * (q : A) = (q : A) := q.2.isIdempotentElem.eq
    let w : A := (q : A) * v * (p : A)
    have hstar_w : star w = (p : A) * star v * (q : A) := by
      simp only [w, star_mul, hp_star, hq_star, mul_assoc]
    have hsrc : star w * w = (p : A) := by
      calc
        star w * w = ((p : A) * star v * (q : A)) * ((q : A) * v * (p : A)) := by rw [hstar_w]
        _ = (p : A) * star v * ((q : A) * (q : A)) * v * (p : A) := by simp only [mul_assoc]
        _ = (p : A) * star v * (q : A) * v * (p : A) := by rw [hq_idem]
        _ = (p : A) * (star v * v) * (star v * v) * (p : A) := by
              rw [← hvq]; simp only [mul_assoc]
        _ = (p : A) * (p : A) * (p : A) * (p : A) := by rw [hvp]
        _ = (p : A) := by simp only [hp_idem]
    have hrng : w * star w = (q : A) := by
      calc
        w * star w = ((q : A) * v * (p : A)) * ((p : A) * star v * (q : A)) := by rw [hstar_w]
        _ = (q : A) * v * ((p : A) * (p : A)) * star v * (q : A) := by simp only [mul_assoc]
        _ = (q : A) * v * (p : A) * star v * (q : A) := by rw [hp_idem]
        _ = (q : A) * (v * star v) * (v * star v) * (q : A) := by
              rw [← hvp]; simp only [mul_assoc]
        _ = (q : A) * (q : A) * (q : A) * (q : A) := by rw [hvq]
        _ = (q : A) := by simp only [hq_idem]
    have hpi : w * star w * w = w := by
      calc
        w * star w * w = (q : A) * ((q : A) * v * (p : A)) := by rw [hrng]
        _ = ((q : A) * (q : A)) * v * (p : A) := by simp only [mul_assoc]
        _ = (q : A) * v * (p : A) := by rw [hq_idem]
    exact ⟨{
      val := w
      partial_isometry := hpi
      source_eq := hsrc
      range_eq := hrng
    }⟩

/-- C*-algebra specialization of `nonempty_partialIsometryArrow_iff_murrayVonNeumannEquivalent`. -/
theorem nonempty_partialIsometryArrow_iff_murrayVonNeumannEquivalent_of_cstar
    {A : Type*} [NormedRing A] [StarRing A] [CStarRing A]
    (p q : PartialIsometryGroupoid.Projection A) :
    Nonempty (PartialIsometryGroupoid.Arrow p q) ↔
      InfoGeometry.OperatorAlgebra.MurrayVonNeumannEquivalent (p : A) (q : A) :=
  nonempty_partialIsometryArrow_iff_murrayVonNeumannEquivalent
    (fun _ hx => (CStarRing.star_mul_self_eq_zero_iff _).mp hx) p q

/-- An explicit unitary conjugation `u p u* = q` yields a partial-isometry arrow `p ⟶ q`. -/
def unitaryConjugate_implies_partialIsometryArrow
    {B : Type*} [Ring B] [StarRing B]
    {p q : StarProjectionUnitaryActionGroupoid.Point B}
    (u : unitary B)
    (hu : (u : B) * (p : B) * star (u : B) = (q : B)) :
    PartialIsometryGroupoid.Arrow p q :=
  StarProjectionPartialIsometryBridge.arrowOfUnitary
    (p := StarProjectionUnitaryActionGroupoid.object B p)
    (q := StarProjectionUnitaryActionGroupoid.object B q)
    (Functor.Elements.homMk u (by
      change (StarProjectionUnitaryActionGroupoid.conjugate B u p) = q
      apply Subtype.ext
      exact hu))

/-- Connectedness in `StarProjectionUnitaryActionGroupoid` implies connectedness in
`PartialIsometryGroupoid`. -/
theorem nonempty_unitaryHom_implies_partialIsometryArrow
    {B : Type*} [Ring B] [StarRing B]
    (p q : StarProjectionUnitaryActionGroupoid.Point B) :
    Nonempty
        (StarProjectionUnitaryActionGroupoid.object B p ⟶
          StarProjectionUnitaryActionGroupoid.object B q) →
      Nonempty (PartialIsometryGroupoid.Arrow p q) := by
  rintro ⟨f⟩
  exact ⟨StarProjectionPartialIsometryBridge.arrowOfUnitary f⟩

/-- Unitary conjugacy of star projections implies Murray–von Neumann equivalence. -/
theorem unitaryConjugate_implies_murrayVonNeumannEquivalent
    {B : Type*} [Ring B] [StarRing B]
    {p q : StarProjectionUnitaryActionGroupoid.Point B}
    (u : unitary B)
    (hu : (u : B) * (p : B) * star (u : B) = (q : B)) :
    InfoGeometry.OperatorAlgebra.MurrayVonNeumannEquivalent (p : B) (q : B) :=
  partialIsometryArrow_implies_murrayVonNeumannEquivalent
    (unitaryConjugate_implies_partialIsometryArrow u hu)

/-- `unitaryActionToPartialIsometry` is NOT faithful: at `p = 0` in `ℂ`, both unitaries `1`
and `-1` stabilize `0` yet map to the zero partial isometry. -/
theorem unitaryActionToPartialIsometry_not_faithful_witness :
    ¬ Functor.Faithful
      (StarProjectionPartialIsometryBridge.unitaryActionToPartialIsometry (B := ℂ)) := by
  intro hfaith
  let p0 : StarProjectionUnitaryActionGroupoid.Point ℂ := ⟨0, IsStarProjection.zero ℂ⟩
  let f1 : StarProjectionUnitaryActionGroupoid.object ℂ p0 ⟶
      StarProjectionUnitaryActionGroupoid.object ℂ p0 :=
    Functor.Elements.homMk (1 : unitary ℂ)
      ((StarProjectionUnitaryActionGroupoid.unitary_stabilizer_iff_commutes ℂ 1 p0).mpr (by simp [p0]))
  let fneg : StarProjectionUnitaryActionGroupoid.object ℂ p0 ⟶
      StarProjectionUnitaryActionGroupoid.object ℂ p0 :=
    Functor.Elements.homMk (-1 : unitary ℂ)
      ((StarProjectionUnitaryActionGroupoid.unitary_stabilizer_iff_commutes ℂ (-1) p0).mpr
        (by simp [p0]))
  have hmap :
      (StarProjectionPartialIsometryBridge.unitaryActionToPartialIsometry (B := ℂ)).map f1 =
        (StarProjectionPartialIsometryBridge.unitaryActionToPartialIsometry (B := ℂ)).map fneg := by
    apply PartialIsometryGroupoid.Arrow.ext
    change ((1 : unitary ℂ) : ℂ) * (0 : ℂ) = ((-1 : unitary ℂ) : ℂ) * (0 : ℂ)
    simp
  have heq : f1 = fneg := hfaith.map_injective hmap
  have hhom := congrArg (fun a => ((a.hom : unitary ℂ) : ℂ)) heq
  change (1 : ℂ) = (-1 : ℂ) at hhom
  norm_num at hhom

/-! ### Section 3 (`G1` vs `G2`): Strict Separation via Unilateral Shift on `ℓ²(ℕ)` -/

private def natShiftRaw (f : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | n + 1 => f n

private lemma natShiftRaw_memℓp (f : lp (fun _ : ℕ => ℂ) 2) :
    Memℓp (natShiftRaw f) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
  have hf : Summable (fun n : ℕ => ‖f n‖ ^ (2 : ℝ)) := by
    have h := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).mp f.2
    simpa using h
  rw [← summable_nat_add_iff 1]
  simpa [natShiftRaw] using hf

private def natShiftFun (f : lp (fun _ : ℕ => ℂ) 2) : lp (fun _ : ℕ => ℂ) 2 :=
  ⟨natShiftRaw f, natShiftRaw_memℓp f⟩

@[simp]
private lemma natShiftFun_apply_zero (f : lp (fun _ : ℕ => ℂ) 2) :
    natShiftFun f 0 = 0 := rfl

@[simp]
private lemma natShiftFun_apply_succ (f : lp (fun _ : ℕ => ℂ) 2) (n : ℕ) :
    natShiftFun f (n + 1) = f n := rfl

private lemma natShiftFun_norm_eq (f : lp (fun _ : ℕ => ℂ) 2) :
    ‖natShiftFun f‖ = ‖f‖ := by
  have h2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  have h2r : (2 : ENNReal).toReal = 2 := by norm_num
  have hL : ‖natShiftFun f‖ ^ (2 : ℝ) = ∑' n : ℕ, ‖(natShiftFun f) n‖ ^ (2 : ℝ) := by
    simpa [h2r] using lp.norm_rpow_eq_tsum h2 (natShiftFun f)
  have hR : ‖f‖ ^ (2 : ℝ) = ∑' n : ℕ, ‖f n‖ ^ (2 : ℝ) := by
    simpa [h2r] using lp.norm_rpow_eq_tsum h2 f
  have hsum : Summable (fun n : ℕ => ‖(natShiftFun f) n‖ ^ (2 : ℝ)) := by
    simpa [h2r] using (memℓp_gen_iff h2).mp (natShiftFun f).2
  have htsum : ∑' n : ℕ, ‖(natShiftFun f) n‖ ^ (2 : ℝ) = ∑' n : ℕ, ‖f n‖ ^ (2 : ℝ) := by
    rw [hsum.tsum_eq_zero_add]
    simp [natShiftFun_apply_zero, natShiftFun_apply_succ]
  have hpow : ‖natShiftFun f‖ ^ (2 : ℝ) = ‖f‖ ^ (2 : ℝ) := by
    rw [hL, hR, htsum]
  exact (Real.rpow_left_inj (norm_nonneg _) (norm_nonneg _) (by norm_num : (2 : ℝ) ≠ 0)).mp hpow

private def natShiftLinear :
    lp (fun _ : ℕ => ℂ) 2 →ₗ[ℂ] lp (fun _ : ℕ => ℂ) 2 where
  toFun := natShiftFun
  map_add' f g := by
    ext n
    rw [lp.coeFn_add, Pi.add_apply]
    cases n with
    | zero => simp [natShiftFun_apply_zero]
    | succ n => simp [natShiftFun_apply_succ]
  map_smul' c f := by
    ext n
    rw [RingHom.id_apply, lp.coeFn_smul, Pi.smul_apply]
    cases n with
    | zero => simp [natShiftFun_apply_zero]
    | succ n => simp [natShiftFun_apply_succ, lp.coeFn_smul, Pi.smul_apply]

/-- The unilateral right shift operator `S` on `ℓ²(ℕ; ℂ)`. -/
def natShiftCLM :
    lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2 :=
  natShiftLinear.mkContinuous 1 (fun f => by
    simp only [one_mul, natShiftLinear, LinearMap.coe_mk, AddHom.coe_mk]
    exact (natShiftFun_norm_eq f).le)

private lemma natShiftCLM_apply (f : lp (fun _ : ℕ => ℂ) 2) :
    natShiftCLM f = natShiftFun f := rfl

private lemma natShiftCLM_inner (x y : lp (fun _ : ℕ => ℂ) 2) :
    inner ℂ (natShiftCLM x) (natShiftCLM y) = inner ℂ x y := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  have hsum : Summable (fun n : ℕ => inner ℂ ((natShiftCLM x) n) ((natShiftCLM y) n)) :=
    lp.summable_inner (natShiftCLM x) (natShiftCLM y)
  rw [hsum.tsum_eq_zero_add]
  simp [natShiftCLM_apply]

/-- The unilateral shift `S` is an isometry: `S* S = 1`. -/
theorem natShiftCLM_star_mul_self :
    star natShiftCLM * natShiftCLM = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro y
  change inner ℂ y ((star natShiftCLM * natShiftCLM) x) =
    inner ℂ y ((1 : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2) x)
  rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    natShiftCLM_inner]
  rfl

/-- The range projection `S S*` of the unilateral shift is strictly smaller than `1`. -/
theorem natShiftCLM_mul_star_ne_one :
    natShiftCLM * star natShiftCLM ≠ 1 := by
  intro h
  let e0 : lp (fun _ : ℕ => ℂ) 2 := lp.single (2 : ENNReal) 0 (1 : ℂ)
  have he0 := congrArg (fun T : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2 => (T e0) 0) h
  have hL : ((natShiftCLM * star natShiftCLM) e0) 0 = 0 := by
    change (natShiftCLM (star natShiftCLM e0)) 0 = 0
    rw [natShiftCLM_apply, natShiftFun_apply_zero]
  have hR : ((1 : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2) e0) 0 = 1 := by
    simp [e0]
  rw [hL, hR] at he0
  norm_num at he0

/-- The range projection `q = S S*` in `B(ℓ²(ℕ; ℂ))`. -/
def natShiftRangeProjection :
    PartialIsometryGroupoid.Projection
      (lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2) :=
  ⟨natShiftCLM * star natShiftCLM, by
    constructor
    · change (natShiftCLM * star natShiftCLM) * (natShiftCLM * star natShiftCLM) =
        natShiftCLM * star natShiftCLM
      calc
        (natShiftCLM * star natShiftCLM) * (natShiftCLM * star natShiftCLM)
            = natShiftCLM * (star natShiftCLM * natShiftCLM) * star natShiftCLM := by
                noncomm_ring
        _ = natShiftCLM * 1 * star natShiftCLM := by rw [natShiftCLM_star_mul_self]
        _ = natShiftCLM * star natShiftCLM := by simp
    · change star (natShiftCLM * star natShiftCLM) = natShiftCLM * star natShiftCLM
      rw [star_mul, star_star]⟩

/-- Strict separation of `G1` and `G2`: in `B(ℓ²(ℕ; ℂ))`, `p = 1` and `q = S S*` are
Murray–von Neumann equivalent (connected in `PartialIsometryGroupoid`), yet NOT unitarily
conjugate (disconnected in `StarProjectionUnitaryActionGroupoid`). -/
theorem exists_mvnEquivalent_not_unitaryConjugate :
    ∃ p q : PartialIsometryGroupoid.Projection
        (lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2),
      InfoGeometry.OperatorAlgebra.MurrayVonNeumannEquivalent (p : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2)
        (q : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2) ∧
      Nonempty (PartialIsometryGroupoid.Arrow p q) ∧
      IsEmpty
        (StarProjectionUnitaryActionGroupoid.object
            (lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2) p ⟶
          StarProjectionUnitaryActionGroupoid.object
            (lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2) q) ∧
      ¬ ∃ u : unitary (lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2),
        (u : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2) *
          (p : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2) *
          star (u : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2) =
          (q : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2) := by
  let B := lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2
  let p : PartialIsometryGroupoid.Projection B := PartialIsometryGroupoid.unitProjection
  let q : PartialIsometryGroupoid.Projection B := natShiftRangeProjection
  refine ⟨p, q, ?_, ?_, ?_, ?_⟩
  · exact ⟨natShiftCLM, natShiftCLM_star_mul_self, rfl⟩
  · refine ⟨{
      val := natShiftCLM
      partial_isometry := by
        calc
          natShiftCLM * star natShiftCLM * natShiftCLM
              = natShiftCLM * (star natShiftCLM * natShiftCLM) := mul_assoc _ _ _
          _ = natShiftCLM * 1 := by rw [natShiftCLM_star_mul_self]
          _ = natShiftCLM := mul_one _
      source_eq := natShiftCLM_star_mul_self
      range_eq := rfl
    }⟩
  · refine ⟨fun f => ?_⟩
    let u : unitary B := f.hom
    have hmap : StarProjectionUnitaryActionGroupoid.conjugate B u p = q := f.map_val
    have hval : (u : B) * (p : B) * star (u : B) = (q : B) :=
      congrArg Subtype.val hmap
    have hp1 : (p : B) = 1 := rfl
    have hunit : (u : B) * star (u : B) = 1 := Unitary.coe_mul_star_self u
    have hq1 : (q : B) = 1 := by
      calc
        (q : B) = (u : B) * (p : B) * star (u : B) := hval.symm
        _ = (u : B) * star (u : B) := by rw [hp1, mul_one]
        _ = 1 := hunit
    exact natShiftCLM_mul_star_ne_one hq1
  · rintro ⟨u, hu⟩
    have hp1 : (p : B) = 1 := rfl
    have hunit : (u : B) * star (u : B) = 1 := Unitary.coe_mul_star_self u
    have hq1 : (q : B) = 1 := by
      calc
        (q : B) = (u : B) * (p : B) * star (u : B) := hu.symm
        _ = (u : B) * star (u : B) := by rw [hp1, mul_one]
        _ = 1 := hunit
    exact natShiftCLM_mul_star_ne_one hq1

/-- `unitaryActionToPartialIsometry` is NOT full on `B(ℓ²(ℕ; ℂ))`. -/
theorem unitaryActionToPartialIsometry_not_full_witness :
    ¬ Functor.Full
      (StarProjectionPartialIsometryBridge.unitaryActionToPartialIsometry
        (B := lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2)) := by
  intro hfull
  obtain ⟨p, q, _, ⟨arr⟩, hEmpty, _⟩ := exists_mvnEquivalent_not_unitaryConjugate
  obtain ⟨f, _⟩ := hfull.map_surjective (X := StarProjectionUnitaryActionGroupoid.object _ p)
    (Y := StarProjectionUnitaryActionGroupoid.object _ q) arr
  exact hEmpty.false f

/-! ### Section 4 (`G1`/`G2` vs. Cartan/Pair Groupoid Separation) -/

/-- Continuous family of rank-1 star projections in `M₂(ℂ)` parametrized by `t : ℝ`. -/
def rankOneM2CProjection (t : ℝ) :
    PartialIsometryGroupoid.Projection (Matrix (Fin 2) (Fin 2) ℂ) :=
  ⟨((1 + (t : ℂ) ^ 2)⁻¹) • !![(1 : ℂ), (t : ℂ); (t : ℂ), (t : ℂ) ^ 2], by
    have hpos : (1 : ℂ) + (t : ℂ) ^ 2 ≠ 0 := by
      have hr : (0 : ℝ) < 1 + t ^ 2 := by positivity
      exact_mod_cast hr.ne'
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;>
        · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul,
            Fin.zero_eta, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Fin.mk_one]
          field_simp [hpos]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Complex.conj_ofReal]⟩

/-- Distinct real parameters give distinct rank-1 projections in `M₂(ℂ)`. -/
theorem rankOneM2CProjection_injective :
    Function.Injective rankOneM2CProjection := by
  intro s t hst
  have hmat : (rankOneM2CProjection s : Matrix (Fin 2) (Fin 2) ℂ) =
      (rankOneM2CProjection t : Matrix (Fin 2) (Fin 2) ℂ) := congrArg Subtype.val hst
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) hmat
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) hmat
  simp [rankOneM2CProjection] at h00 h01
  have h1t : (1 + (t : ℂ) ^ 2) ≠ 0 := by
    have hr : (0 : ℝ) < 1 + t ^ 2 := by positivity
    exact_mod_cast hr.ne'
  have hdenom : (1 + (s : ℂ) ^ 2) = (1 + (t : ℂ) ^ 2) := by rw [h00]
  rw [hdenom] at h01
  have hmul : (1 + (t : ℂ) ^ 2) * ((1 + (t : ℂ) ^ 2)⁻¹ * (s : ℂ)) =
      (1 + (t : ℂ) ^ 2) * ((1 + (t : ℂ) ^ 2)⁻¹ * (t : ℂ)) :=
    congrArg (fun z : ℂ => (1 + (t : ℂ) ^ 2) * z) h01
  have hcancel : (s : ℂ) = (t : ℂ) := by
    simpa [← mul_assoc, mul_inv_cancel₀ h1t] using hmul
  exact Complex.ofReal_injective hcancel

/-- `P(M₂(ℂ))` is infinite. -/
theorem infinite_projection_M2C :
    Infinite (PartialIsometryGroupoid.Projection (Matrix (Fin 2) (Fin 2) ℂ)) :=
  Infinite.of_injective rankOneM2CProjection rankOneM2CProjection_injective

/-- The unitary projection action groupoid `U(M₂(ℂ)) ⋉ P(M₂(ℂ))` has infinitely many objects. -/
theorem infinite_unitaryActionGroupoid_M2C :
    Infinite (StarProjectionUnitaryActionGroupoid.ActionGroupoid (Matrix (Fin 2) (Fin 2) ℂ)) :=
  Infinite.of_injective
    (fun t => StarProjectionUnitaryActionGroupoid.object _ (rankOneM2CProjection t))
    (fun _ _ h => rankOneM2CProjection_injective (congrArg ActionCategory.back h))

/-- `PairGroupoid (Fin 2)` (modeling the Weyl groupoid of the diagonal Cartan MASA in `M₂(ℂ)`)
is finite of cardinality `2`, connected, and has trivial (`Subsingleton`) isotropy. -/
theorem pairGroupoid_fin2_finite_and_connected :
    Finite (FinitePairGroupoidConvolution.PairGroupoid (Fin 2)) ∧
      Nat.card (FinitePairGroupoidConvolution.PairGroupoid (Fin 2)) = 2 ∧
      (∀ x y : FinitePairGroupoidConvolution.PairGroupoid (Fin 2), Nonempty (x ≅ y)) ∧
      (∀ x : FinitePairGroupoidConvolution.PairGroupoid (Fin 2),
        Subsingleton (CategoryTheory.End x)) := by
  have heq : FinitePairGroupoidConvolution.PairGroupoid (Fin 2) ≃ Fin 2 :=
    { toFun := fun x => x.point
      invFun := fun i => ⟨i⟩
      left_inv := fun ⟨_⟩ => rfl
      right_inv := fun _ => rfl }
  refine ⟨Finite.of_equiv (Fin 2) heq.symm, ?_, ?_, ?_⟩
  · rw [Nat.card_congr heq, Nat.card_fin]
  · intro x y
    exact ⟨{ hom := PUnit.unit, inv := PUnit.unit, hom_inv_id := rfl, inv_hom_id := rfl }⟩
  · intro x
    exact inferInstanceAs (Subsingleton PUnit)

/-- In `PartialIsometryGroupoid`, `0` and `1` have no connecting arrow whenever `A` is nontrivial. -/
theorem zero_not_iso_unit_in_partialIsometryGroupoid
    (A : Type*) [Ring A] [StarRing A] [Nontrivial A] :
    IsEmpty
      (PartialIsometryGroupoid.zeroProjection (A := A) ⟶
        PartialIsometryGroupoid.unitProjection (A := A)) := by
  refine ⟨fun f => ?_⟩
  have hf0 : f.val = 0 := f.val_eq_zero_iff_source_eq_zero.mpr rfl
  have hr : f.val * star f.val = (1 : A) := f.range_eq
  rw [hf0, zero_mul] at hr
  exact zero_ne_one hr

/-- In `PartialIsometryGroupoid (M₂(ℂ))`, `rankOneM2CProjection 0` (trace 1) and `1` (trace 2)
have no connecting arrow. -/
theorem rankOneProj_zero_not_iso_unit_M2C :
    IsEmpty
      (rankOneM2CProjection 0 ⟶
        PartialIsometryGroupoid.unitProjection (A := Matrix (Fin 2) (Fin 2) ℂ)) := by
  refine ⟨fun f => ?_⟩
  have htr : Matrix.trace (star f.val * f.val) = Matrix.trace (f.val * star f.val) :=
    Matrix.trace_mul_comm (star f.val) f.val
  have hs : star f.val * f.val = (rankOneM2CProjection 0 : Matrix (Fin 2) (Fin 2) ℂ) :=
    f.source_eq
  have hr : f.val * star f.val = (1 : Matrix (Fin 2) (Fin 2) ℂ) := f.range_eq
  rw [hs, hr] at htr
  have hL : Matrix.trace (rankOneM2CProjection 0 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
    simp [rankOneM2CProjection, Matrix.trace]
  have hR : Matrix.trace (1 : Matrix (Fin 2) (Fin 2) ℂ) = 2 := by
    simp [Matrix.trace]
  rw [hL, hR] at htr
  norm_num at htr

/-- Strict separation of `G1`/`G2` (`U(M₂(ℂ)) ⋉ P(M₂(ℂ))` and `G_PI(M₂(ℂ))`) from the
Cartan/Weyl pair groupoid `PairGroupoid (Fin 2)`:
1. Object cardinality (`Infinite` vs `Finite` of size `2`, no injective map into `PairGroupoid (Fin 2)`);
2. Connectedness (`zeroProjection` and `unitProjection` are disconnected in `G_PI(M₂(ℂ))`, whereas
   `PairGroupoid (Fin 2)` is connected), refuting any categorical equivalence;
3. Isotropy (`End (object 1)` in `U(M₂(ℂ)) ⋉ P(M₂(ℂ))` is not `Subsingleton`, refuting equivalence). -/
theorem projectionGroupoid_vs_cartanGroupoid_separation :
    Infinite (PartialIsometryGroupoid.Projection (Matrix (Fin 2) (Fin 2) ℂ)) ∧
      Infinite (StarProjectionUnitaryActionGroupoid.ActionGroupoid (Matrix (Fin 2) (Fin 2) ℂ)) ∧
      Nat.card (FinitePairGroupoidConvolution.PairGroupoid (Fin 2)) = 2 ∧
      (¬ ∃ f : PartialIsometryGroupoid.Projection (Matrix (Fin 2) (Fin 2) ℂ) →
          FinitePairGroupoidConvolution.PairGroupoid (Fin 2),
        Function.Injective f) ∧
      IsEmpty
        (StarProjectionUnitaryActionGroupoid.ActionGroupoid (Matrix (Fin 2) (Fin 2) ℂ) ≌
          FinitePairGroupoidConvolution.PairGroupoid (Fin 2)) ∧
      IsEmpty
        (PartialIsometryGroupoid.Projection (Matrix (Fin 2) (Fin 2) ℂ) ≌
          FinitePairGroupoidConvolution.PairGroupoid (Fin 2)) ∧
      ¬ Subsingleton
        (CategoryTheory.End
          (StarProjectionUnitaryActionGroupoid.object (Matrix (Fin 2) (Fin 2) ℂ)
            ⟨1, IsStarProjection.one _⟩)) := by
  have hInfP : Infinite (PartialIsometryGroupoid.Projection (Matrix (Fin 2) (Fin 2) ℂ)) :=
    infinite_projection_M2C
  have hInfU : Infinite (StarProjectionUnitaryActionGroupoid.ActionGroupoid (Matrix (Fin 2) (Fin 2) ℂ)) :=
    infinite_unitaryActionGroupoid_M2C
  have hFin : Finite (FinitePairGroupoidConvolution.PairGroupoid (Fin 2)) :=
    pairGroupoid_fin2_finite_and_connected.{0, 0}.1
  have hCard : Nat.card (FinitePairGroupoidConvolution.PairGroupoid (Fin 2)) = 2 :=
    pairGroupoid_fin2_finite_and_connected.{0, 0}.2.1
  refine ⟨hInfP, hInfU, hCard, ?_, ?_, ?_, ?_⟩
  · rintro ⟨f, hf⟩
    exact @not_finite (PartialIsometryGroupoid.Projection (Matrix (Fin 2) (Fin 2) ℂ))
      hInfP (@Finite.of_injective _ _ hFin f hf)
  · refine ⟨fun E => ?_⟩
    let p0 : StarProjectionUnitaryActionGroupoid.Point (Matrix (Fin 2) (Fin 2) ℂ) :=
      ⟨0, IsStarProjection.zero _⟩
    let p1 : StarProjectionUnitaryActionGroupoid.Point (Matrix (Fin 2) (Fin 2) ℂ) :=
      ⟨1, IsStarProjection.one _⟩
    let hpair : E.functor.obj (StarProjectionUnitaryActionGroupoid.object _ p0) ⟶
        E.functor.obj (StarProjectionUnitaryActionGroupoid.object _ p1) :=
      PUnit.unit
    let f : StarProjectionUnitaryActionGroupoid.object _ p0 ⟶
        StarProjectionUnitaryActionGroupoid.object _ p1 :=
      E.unitIso.hom.app (StarProjectionUnitaryActionGroupoid.object _ p0) ≫
        E.inverse.map hpair ≫
        E.unitIso.inv.app (StarProjectionUnitaryActionGroupoid.object _ p1)
    have harr := nonempty_unitaryHom_implies_partialIsometryArrow p0 p1 ⟨f⟩
    exact (zero_not_iso_unit_in_partialIsometryGroupoid (Matrix (Fin 2) (Fin 2) ℂ)).false
      harr.some
  · refine ⟨fun E => ?_⟩
    let hpair : E.functor.obj
        (PartialIsometryGroupoid.zeroProjection (A := Matrix (Fin 2) (Fin 2) ℂ)) ⟶
        E.functor.obj
        (PartialIsometryGroupoid.unitProjection (A := Matrix (Fin 2) (Fin 2) ℂ)) :=
      PUnit.unit
    let f : PartialIsometryGroupoid.zeroProjection (A := Matrix (Fin 2) (Fin 2) ℂ) ⟶
        PartialIsometryGroupoid.unitProjection (A := Matrix (Fin 2) (Fin 2) ℂ) :=
      E.unitIso.hom.app PartialIsometryGroupoid.zeroProjection ≫
        E.inverse.map hpair ≫
        E.unitIso.inv.app PartialIsometryGroupoid.unitProjection
    exact (zero_not_iso_unit_in_partialIsometryGroupoid (Matrix (Fin 2) (Fin 2) ℂ)).false f
  · intro hSub
    let p1 : StarProjectionUnitaryActionGroupoid.Point (Matrix (Fin 2) (Fin 2) ℂ) :=
      ⟨1, IsStarProjection.one _⟩
    let a1 : CategoryTheory.End (StarProjectionUnitaryActionGroupoid.object _ p1) :=
      Functor.Elements.homMk (1 : unitary (Matrix (Fin 2) (Fin 2) ℂ))
        ((StarProjectionUnitaryActionGroupoid.unitary_stabilizer_iff_commutes _ 1 p1).mpr
          (by simp [p1]))
    let aneg : CategoryTheory.End (StarProjectionUnitaryActionGroupoid.object _ p1) :=
      Functor.Elements.homMk (-1 : unitary (Matrix (Fin 2) (Fin 2) ℂ))
        ((StarProjectionUnitaryActionGroupoid.unitary_stabilizer_iff_commutes _ (-1) p1).mpr
          (by simp [p1]))
    have heq : a1 = aneg := hSub.elim a1 aneg
    have h00 := congrArg (fun f => ((f.hom : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
        Matrix (Fin 2) (Fin 2) ℂ) 0 0) heq
    change (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = (-1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 at h00
    simp at h00
    norm_num at h00

end InfoGeometry.Categorical.GroupoidLayerSeparation
