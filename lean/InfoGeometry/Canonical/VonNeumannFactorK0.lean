/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.LocallyConvex.WeakOperatorTopology
import Mathlib.Tactic.NoncommRing
import InfoGeometry.Algebra.Grothendieck

set_option autoImplicit false

/-!
# Native Mathlib 4 Formalization: von Neumann Bicommutant Closure,
# WOT-Closedness, Factors (Schur's Lemma on `B(H)`), Murray–von Neumann Equivalence,
# and the Repository-Owned Grothendieck Group Swindle Criterion

Zero `sorry`s. Strictly separates proved theorems from unproved analytic converses
(e.g., the converse half of von Neumann's double commutant theorem is NOT claimed here).
-/

namespace VonNeumannFactorK0

/-! ## Part 1: von Neumann Bicommutant Closure & WOT-Closedness -/

section VonNeumannClosure

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma centralizer_star_closed {S : Set (H →L[ℂ] H)} (hS : ∀ x ∈ S, star x ∈ S) :
    ∀ a ∈ Set.centralizer S, star a ∈ Set.centralizer S := by
  intro a ha x hx
  have h1 : star x * a = a * star x := ha (star x) (hS x hx)
  have h2 := congrArg star h1
  simpa [star_mul] using h2.symm

lemma centralizer_triple (S : Set (H →L[ℂ] H)) :
    Set.centralizer (Set.centralizer (Set.centralizer S)) = Set.centralizer S := by
  apply Set.Subset.antisymm
  · intro x hx y hy
    exact hx y (fun z hz => (hz y hy).symm)
  · intro x hx y hy
    exact (hy x hx).symm

/-- **von Neumann Bicommutant Closure `S''`:**
Given any `*`-closed subset `S ⊆ B(H)`, its double commutant `S''` is a genuine
native Mathlib `VonNeumannAlgebra H`. -/
def vNClosure (S : Set (H →L[ℂ] H)) (hS : ∀ x ∈ S, star x ∈ S) : VonNeumannAlgebra H where
  carrier := Set.centralizer (Set.centralizer S)
  mul_mem' {a b} ha hb x hx := by
    calc x * (a * b) = (x * a) * b := (mul_assoc _ _ _).symm
      _ = (a * x) * b := by rw [ha x hx]
      _ = a * (x * b) := mul_assoc _ _ _
      _ = a * (b * x) := by rw [hb x hx]
      _ = (a * b) * x := (mul_assoc _ _ _).symm
  one_mem' x _ := by simp
  add_mem' {a b} ha hb x hx := by rw [mul_add, add_mul, ha x hx, hb x hx]
  zero_mem' x _ := by simp
  algebraMap_mem' c x _ := Algebra.commutes c x |>.symm
  star_mem' {a} ha := centralizer_star_closed (centralizer_star_closed hS) a ha
  centralizer_centralizer' := by
    rw [centralizer_triple (Set.centralizer S)]

theorem subset_vNClosure (S : Set (H →L[ℂ] H)) (hS : ∀ x ∈ S, star x ∈ S) :
    S ⊆ (vNClosure S hS : Set (H →L[ℂ] H)) :=
  fun x hx => by
    intro y hy
    exact (hy x hx).symm

/-- `vNClosure S hS` is the smallest `VonNeumannAlgebra H` containing `S`. -/
theorem vNClosure_le_iff (S : Set (H →L[ℂ] H)) (hS : ∀ x ∈ S, star x ∈ S)
    (M : VonNeumannAlgebra H) :
    vNClosure S hS ≤ M ↔ S ⊆ (M : Set (H →L[ℂ] H)) := by
  constructor
  · exact fun h => Set.Subset.trans (subset_vNClosure S hS) h
  · intro hSM a ha
    have hM' : Set.centralizer (M : Set (H →L[ℂ] H)) ⊆ Set.centralizer S := by
      intro x hx y hy
      exact hx y (hSM hy)
    have haM : a ∈ Set.centralizer (Set.centralizer (M : Set (H →L[ℂ] H))) := by
      intro x hx
      exact ha x (hM' hx)
    change a ∈ (M : Set (H →L[ℂ] H))
    rw [← M.centralizer_centralizer]
    exact haM

theorem vNClosure_idem (S : Set (H →L[ℂ] H)) (hS : ∀ x ∈ S, star x ∈ S) :
    vNClosure (vNClosure S hS : Set (H →L[ℂ] H)) (fun _ hx => (vNClosure S hS).star_mem' hx) =
      vNClosure S hS := by
  apply le_antisymm
  · exact (vNClosure_le_iff _ _ _).mpr Set.Subset.rfl
  · exact subset_vNClosure _ _

/-- **WOT-Closedness of Every Commutant and Every `VonNeumannAlgebra H`:**
In Mathlib's `ContinuousLinearMapWOT` (`H →WOT[ℂ] H`), `Set.centralizer T` is WOT-closed;
hence every `M : VonNeumannAlgebra H` is WOT-closed (the forward half of the Double Commutant Theorem). -/
theorem centralizer_isClosed_WOT (T : Set (H →L[ℂ] H)) :
    IsClosed (ContinuousLinearMapWOT.ofCLM '' Set.centralizer T : Set (H →WOT[ℂ] H)) := by
  have hWOT : IsClosed (ContinuousLinearMapWOT.ofCLM '' Set.centralizer T : Set (H →WOT[ℂ] H)) := by
    have heq : (ContinuousLinearMapWOT.ofCLM '' Set.centralizer T : Set (H →WOT[ℂ] H)) =
        ⋂ x ∈ T, {A : H →WOT[ℂ] H |
          (ContinuousLinearMapWOT.ofCLM x).comp A =
          A.comp (ContinuousLinearMapWOT.ofCLM x)} := by
      ext A
      simp only [Set.mem_image, Set.mem_centralizer_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨B, hB, rfl⟩ x hx
        apply ContinuousLinearMapWOT.toCLM_injective
        simpa [ContinuousLinearMapWOT.toCLM_comp, ContinuousLinearMap.mul_def] using hB x hx
      · intro h
        refine ⟨A.toCLM, fun x hx => ?_, by simp⟩
        have hx' := congrArg ContinuousLinearMapWOT.toCLM (h x hx)
        simpa [ContinuousLinearMapWOT.toCLM_comp, ContinuousLinearMap.mul_def] using hx'
    rw [heq]
    refine isClosed_biInter fun x _ => isClosed_eq ?_ ?_
    · exact ContinuousLinearMapWOT.continuous_postcomp (ContinuousLinearMapWOT.ofCLM x)
    · exact ContinuousLinearMapWOT.continuous_precomp (ContinuousLinearMapWOT.ofCLM x)
  exact hWOT

theorem vonNeumannAlgebra_isClosed_WOT_set (M : VonNeumannAlgebra H) :
    IsClosed (ContinuousLinearMapWOT.ofCLM '' (M : Set (H →L[ℂ] H)) : Set (H →WOT[ℂ] H)) := by
  have heq : (ContinuousLinearMapWOT.ofCLM '' (M : Set (H →L[ℂ] H)) : Set (H →WOT[ℂ] H)) =
      ⋂ x ∈ (M.commutant : Set (H →L[ℂ] H)), {A : H →WOT[ℂ] H |
        (ContinuousLinearMapWOT.ofCLM x).comp A =
        A.comp (ContinuousLinearMapWOT.ofCLM x)} := by
    ext A
    simp only [Set.mem_image, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨B, hB, rfl⟩ x hx
      have hxM : x ∈ M.commutant := by
        exact hx
      have hx' := (VonNeumannAlgebra.mem_commutant_iff).mp hxM
      apply ContinuousLinearMapWOT.toCLM_injective
      simpa [ContinuousLinearMapWOT.toCLM_comp, ContinuousLinearMap.mul_def] using
        (hx' B hB).symm
    · intro h
      refine ⟨A.toCLM, ?_, by simp⟩
      have hA : A.toCLM ∈ Set.centralizer (Set.centralizer (M : Set (H →L[ℂ] H))) := by
        intro x hx
        have hxM : x ∈ M.commutant := by
          change x ∈ Set.centralizer (M : Set (H →L[ℂ] H)) at hx
          exact VonNeumannAlgebra.mem_commutant_iff.mpr (Set.mem_centralizer_iff.mp hx)
        have hx' := congrArg ContinuousLinearMapWOT.toCLM (h x hxM)
        simpa [ContinuousLinearMapWOT.toCLM_comp, ContinuousLinearMap.mul_def] using hx'
      rw [← M.centralizer_centralizer]
      exact hA
  rw [heq]
  refine isClosed_biInter fun x _ => isClosed_eq ?_ ?_
  · exact ContinuousLinearMapWOT.continuous_postcomp (ContinuousLinearMapWOT.ofCLM x)
  · exact ContinuousLinearMapWOT.continuous_precomp (ContinuousLinearMapWOT.ofCLM x)

/-! ## Part 2: Factors (`IsFactor`), Schur's Lemma on `B(H)`, & Non-Factor Counterexample -/

/-- A concrete von Neumann algebra `M` is a **factor** iff its center `M ∩ M'` consists
solely of complex scalar multiples of `1`. -/
def IsFactor (M : VonNeumannAlgebra H) : Prop :=
  ∀ T : H →L[ℂ] H, T ∈ M → T ∈ M.commutant → ∃ c : ℂ, T = c • (1 : H →L[ℂ] H)

/-- **Factor Commutant Duality:** `M` is a factor iff its commutant `M'` is a factor. -/
theorem isFactor_iff_commutant (M : VonNeumannAlgebra H) :
    IsFactor M ↔ IsFactor M.commutant := by
  unfold IsFactor
  rw [M.commutant_commutant]
  exact ⟨fun h T h1 h2 => h T h2 h1, fun h T h1 h2 => h T h2 h1⟩

/-- Every central idempotent in a factor on a nontrivial Hilbert space is `0` or `1`. -/
theorem central_idempotent_trivial_of_isFactor [Nontrivial H] (M : VonNeumannAlgebra H)
    (hF : IsFactor M) (p : H →L[ℂ] H) (hpM : p ∈ M) (hpC : p ∈ M.commutant) (hp2 : p * p = p) :
    p = 0 ∨ p = 1 := by
  rcases hF p hpM hpC with ⟨c, rfl⟩
  have h1 : (1 : H →L[ℂ] H) ≠ 0 := one_ne_zero
  have hcc : (c * c - c) • (1 : H →L[ℂ] H) = 0 := by
    have : (c • (1 : H →L[ℂ] H)) * (c • (1 : H →L[ℂ] H)) = (c * c) • (1 : H →L[ℂ] H) := by
      rw [smul_mul_smul_comm, mul_one]
    rw [sub_smul, ← this, hp2, sub_self]
  have hc0 : c * c - c = 0 := (smul_eq_zero.mp hcc).resolve_right h1
  rcases mul_eq_zero.mp (show c * (c - 1) = 0 by linear_combination hc0) with rfl | h
  · exact Or.inl (zero_smul _ _)
  · exact Or.inr (by rw [sub_eq_zero.mp h, one_smul])

/-- The full bounded-operator algebra on `H`, as a bundled von Neumann algebra. -/
noncomputable def fullOperatorAlgebra : VonNeumannAlgebra H where
  toStarSubalgebra := ⊤
  centralizer_centralizer' := by
    ext T
    constructor
    · intro _
      simp
    · intro _
      rw [Set.mem_centralizer_iff]
      intro x hx
      have hxC : x ∈ Set.center (H →L[ℂ] H) := by
        simpa [Set.centralizer_univ] using hx
      exact ((Set.mem_center_iff.mp hxC).comm T).eq

/-- **Schur's Lemma on Arbitrary Hilbert Spaces (`B(H)` is a Factor):**
For every complete complex Hilbert space `H`, the full bounded-operator algebra has trivial center. -/
theorem top_isFactor : IsFactor (fullOperatorAlgebra (H := H)) := by
  intro T _ hT_comm
  by_cases hH : Subsingleton H
  · refine ⟨0, ?_⟩
    ext x; exact Subsingleton.elim _ _
  · rw [not_subsingleton_iff_nontrivial] at hH
    obtain ⟨v₀, hv₀⟩ := exists_ne (0 : H)
    have hnorm : @inner ℂ H _ v₀ v₀ ≠ 0 := inner_self_ne_zero.mpr hv₀
    refine ⟨(@inner ℂ H _ v₀ v₀)⁻¹ * @inner ℂ H _ v₀ (T v₀), ?_⟩
    ext u
    let R : H →L[ℂ] H := ContinuousLinearMap.smulRight (innerSL ℂ v₀) u
    have hcomm : R * T = T * R := (VonNeumannAlgebra.mem_commutant_iff.mp hT_comm) R trivial
    have hv := congrArg (fun F : H →L[ℂ] H => F v₀) hcomm
    simp only [mul_apply_eq_comp, R, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply, map_smul] at hv
    have hmul := congrArg (fun w : H => (@inner ℂ H _ v₀ v₀)⁻¹ • w) hv.symm
    simp only [smul_smul] at hmul
    have hcoef : (@inner ℂ H _ v₀ v₀)⁻¹ * @inner ℂ H _ v₀ v₀ = 1 :=
      inv_mul_cancel₀ hnorm
    rw [hcoef, one_smul] at hmul
    simpa [smul_apply, one_apply_eq_self] using hmul

/-- The bicommutant generated by a nontrivial diagonal projection on
`EuclideanSpace ℂ (Fin 2)` is not a factor. The diagonal operator belongs to the
bicommutant and commutes with every element of it, while its actions on the two
coordinate vectors rule out scalarity. -/
def diagonalRankOneMatrix : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]

noncomputable def diagonalRankOneOperator :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  diagonalRankOneMatrix.toEuclideanLin.toContinuousLinearMap

/-- The explicit diagonal operator is idempotent on the actual Hilbert-space
carrier, not merely a matrix with the appearance of a projection. -/
theorem diagonalRankOneOperator_idempotent :
    diagonalRankOneOperator * diagonalRankOneOperator = diagonalRankOneOperator := by
  have happly (v : EuclideanSpace ℂ (Fin 2)) :
      diagonalRankOneOperator v = WithLp.toLp 2 ![v 0, 0] := by
    ext i
    fin_cases i
    · simp [diagonalRankOneOperator, diagonalRankOneMatrix, Matrix.toEuclideanLin,
        Matrix.toLpLin_apply, Matrix.vecHead]
    · simp [diagonalRankOneOperator, diagonalRankOneMatrix, Matrix.toEuclideanLin,
        Matrix.toLpLin_apply]
  apply ContinuousLinearMap.ext
  intro v
  rw [mul_apply_eq_comp, happly (diagonalRankOneOperator v), happly v]
  have hcoord : (diagonalRankOneOperator v) 0 = v 0 := by
    have h := congrArg (fun w : EuclideanSpace ℂ (Fin 2) => w 0) (happly v)
    simpa using h
  apply congrArg (WithLp.toLp 2)
  funext i
  fin_cases i
  · simpa using hcoord
  · rfl

/-- The diagonal rank-one operator is self-adjoint on the complex Hilbert space. -/
theorem diagonalRankOneOperator_selfAdjoint :
    star diagonalRankOneOperator = diagonalRankOneOperator := by
  apply ContinuousLinearMap.coe_injective
  change diagonalRankOneOperator.adjoint.toLinearMap =
    diagonalRankOneOperator.toLinearMap
  have hconj : diagonalRankOneMatrix.conjTranspose = diagonalRankOneMatrix := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diagonalRankOneMatrix]
  have hadj := diagonalRankOneMatrix.toEuclideanLin_conjTranspose_eq_adjoint
  rw [hconj] at hadj
  exact hadj.symm

theorem diagonal_generated_bicommutant_not_factor :
    let H := EuclideanSpace ℂ (Fin 2)
    ∃ M : VonNeumannAlgebra H, ¬ IsFactor M := by
  intro H
  let Pmat : Matrix (Fin 2) (Fin 2) ℂ := diagonalRankOneMatrix
  let P : H →L[ℂ] H := diagonalRankOneOperator
  have hP_apply (v : H) : P v = WithLp.toLp 2 ![v 0, 0] := by
    ext i
    fin_cases i
    · change (Matrix.toLpLin 2 2 Pmat v).ofLp 0 =
        (WithLp.toLp 2 ![v 0, 0]).ofLp 0
      rw [Matrix.toLpLin_apply]
      simp [Pmat, diagonalRankOneMatrix, Matrix.mulVec]
      rfl
    · change (Matrix.toLpLin 2 2 Pmat v).ofLp 1 =
        (WithLp.toLp 2 ![v 0, 0]).ofLp 1
      rw [Matrix.toLpLin_apply]
      simp [Pmat, diagonalRankOneMatrix, Matrix.mulVec]
  have hP_sa : star P = P := by
    change star diagonalRankOneOperator = diagonalRankOneOperator
    exact diagonalRankOneOperator_selfAdjoint
  have hS_star : ∀ x ∈ ({P} : Set (H →L[ℂ] H)),
      star x ∈ ({P} : Set (H →L[ℂ] H)) := by
    rintro x rfl
    exact hP_sa
  refine ⟨vNClosure {P} hS_star, ?_⟩
  intro hF
  have hPM : P ∈ vNClosure {P} hS_star :=
    subset_vNClosure {P} hS_star rfl
  have hPC : P ∈ (vNClosure {P} hS_star).commutant := by
    rw [VonNeumannAlgebra.mem_commutant_iff]
    intro T hT
    exact (hT P (by simp [Set.mem_centralizer_iff])).symm
  obtain ⟨c, hc⟩ := hF P hPM hPC
  let e0 : H := WithLp.toLp 2 ![1, 0]
  let e1 : H := WithLp.toLp 2 ![0, 1]
  have hPe0 : P e0 = e0 := by rw [hP_apply]; ext i; fin_cases i <;> simp [e0]
  have hPe1 : P e1 = 0 := by rw [hP_apply]; ext i; fin_cases i <;> simp [e1]
  have h0 := congrArg (fun T : H →L[ℂ] H => T e0 0) hc
  have h1 := congrArg (fun T : H →L[ℂ] H => T e1 1) hc
  simp [hPe0, hPe1, e0, e1] at h0 h1
  exact one_ne_zero (h0.trans h1.symm)

end VonNeumannClosure

/-- The diagonal rank-one matrix in `M₂(ℂ)` is not scalar. The following
operator-algebra theorem realizes it on the two-level Hilbert space and proves
that the bicommutant it generates is not a factor. -/
theorem diagonal_projection_not_scalar :
    ¬ ∃ c : ℂ, (!![(1 : ℂ), 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) = c • 1 := by
  rintro ⟨c, hc⟩
  have h00 := congrFun (congrFun hc 0) 0
  have h11 := congrFun (congrFun hc 1) 1
  norm_num [Matrix.smul_apply] at h00 h11
  exact one_ne_zero (h00.trans h11.symm)

/-! ## Part 3: Murray–von Neumann Equivalence on Concrete Projections -/

/-- Subtype of self-adjoint projections in any unital `*`-ring `R`. -/
def Proj (R : Type*) [Ring R] [StarRing R] :=
  {p : R // p * p = p ∧ star p = p}

/-- Murray–von Neumann equivalence of projections: `p ~ q ↔ ∃ v, v* v = p ∧ v v* = q`. -/
def MvNEquiv {R : Type*} [Ring R] [StarRing R] (p q : Proj R) : Prop :=
  ∃ v : R, star v * v = p.val ∧ v * star v = q.val

/-- **Murray–von Neumann Equivalence Is an Equivalence Relation** in ANY `*`-ring `R`. -/
theorem mvNEquiv_equivalence (R : Type*) [Ring R] [StarRing R] :
    Equivalence (MvNEquiv (R := R)) where
  refl p := ⟨p.val, by rw [p.property.2, p.property.1], by rw [p.property.2, p.property.1]⟩
  symm {p q} := by
    rintro ⟨v, h1, h2⟩
    exact ⟨star v, by rwa [star_star], by rwa [star_star]⟩
  trans {p q r} := by
    rintro ⟨u, hu1, hu2⟩ ⟨w, hw1, hw2⟩
    refine ⟨w * u, ?_, ?_⟩
    · rw [star_mul]
      calc star u * star w * (w * u)
          = star u * (star w * w) * u := by noncomm_ring
        _ = star u * (u * star u) * u := by rw [hw1, ← hu2]
        _ = (star u * u) * (star u * u) := by noncomm_ring
        _ = p.val := by rw [hu1, p.property.1]
    · rw [star_mul]
      calc w * u * (star u * star w)
          = w * (u * star u) * star w := by noncomm_ring
        _ = w * (star w * w) * star w := by rw [hu2, ← hw1]
        _ = (w * star w) * (w * star w) := by noncomm_ring
        _ = r.val := by rw [hw2, r.property.1]

/-! ## Part 4: Repository-Owned Grothendieck Group and the Swindle Hypothesis -/

/-- `K₀` denotes the repository's Grothendieck group of an additive monoid. -/
@[reducible] def K0 (V : Type*) [AddCommMonoid V] := Grothendieck V

/-- A monoid generator vanishes in its Grothendieck group exactly when some
monoid element absorbs it. This follows directly from the quotient relation
`(a, 0) ~ (0, 0)`. -/
theorem grothendieckMap_eq_zero_iff_absorbed {V : Type*} [AddCommMonoid V] (a : V) :
    grothendieckMap V a = 0 ↔ ∃ c : V, a + c = c := by
  constructor
  · intro h
    have hrel : GrothendieckRel (a, 0) (0, 0) := Quotient.exact h
    rcases hrel with ⟨c, hc⟩
    refine ⟨c, ?_⟩
    simpa [add_comm, add_left_comm, add_assoc] using hc
  · rintro ⟨c, hc⟩
    apply Quotient.sound
    refine ⟨c, ?_⟩
    simpa [add_comm, add_left_comm, add_assoc] using hc

/-- **Exact Grothendieck swindle criterion:** the Grothendieck group is trivial
iff every monoid generator has an absorber. The absorber may depend on the
generator; no common global absorbing element is required. -/
theorem K0_trivial_iff_each_generator_absorbed {V : Type*} [AddCommMonoid V] :
    (∀ x : K0 V, x = 0) ↔ ∀ a : V, ∃ c : V, a + c = c := by
  constructor
  · intro h a
    exact (grothendieckMap_eq_zero_iff_absorbed a).mp (h (grothendieckMap V a))
  · intro habs x
    obtain ⟨a, b, rfl⟩ := grothendieck_eq_sub x
    have ha := (grothendieckMap_eq_zero_iff_absorbed a).mpr (habs a)
    have hb := (grothendieckMap_eq_zero_iff_absorbed b).mpr (habs b)
    simp [ha, hb]

/-- An absorbing class kills the repository-owned Grothendieck group. -/
theorem K0_collapse_of_absorbing {V : Type*} [AddCommMonoid V]
    (u : V) (habs : ∀ a : V, a + u = u) :
    ∀ x : K0 V, x = 0 := by
  exact K0_trivial_iff_each_generator_absorbed.mpr (fun a => ⟨u, habs a⟩)

/-! ## A single idempotent class does not imply the swindle hypothesis. -/

@[reducible] def NatWithTop := ℕ × WithTop ℕ

theorem idempotent_alone_does_not_collapse_K0 :
    let u : NatWithTop := (0, ⊤)
    u + u = u ∧ grothendieckMap NatWithTop (1, ⊤) ≠ 0 := by
  dsimp [NatWithTop]
  refine ⟨by simp, ?_⟩
  let fstHom : (ℕ × WithTop ℕ) →+ ℤ :=
    { toFun := fun a => (a.1 : ℤ)
      map_zero' := rfl
      map_add' := fun a b => by simp }
  intro h
  have h' := congrArg (grothendieckLift fstHom) h
  have hval : grothendieckLift fstHom (grothendieckMap (ℕ × WithTop ℕ) (1, ⊤)) = 1 := by
    rw [grothendieckLift_comp]
    rfl
  rw [hval] at h'
  norm_num at h'

private def vnkMatA : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => if i = 0 ∧ j = 0 then 1 else 0

private def vnkMatB : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0

theorem vnkMat_noncomm : vnkMatA * vnkMatB ≠ vnkMatB * vnkMatA := by
  intro h
  have h01 := congr_fun (congr_fun h 0) 1
  simp only [vnkMatA, vnkMatB, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two] at h01
  simp at h01

end VonNeumannFactorK0
