/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Physics.SynthesisGrassmannianBundle
import Mathlib.Algebra.Lie.Basic
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Tactic.Abel

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Physics.ModularSynthesisSoldering

open InfoGeometry.Canonical.FiniteTomitaKuboMori
open InfoGeometry.Physics.PolarizedChiralCurvatureGram
open InfoGeometry.Physics.SynthesisUniversalQuotient
open InfoGeometry.Physics.SynthesisGrassmannianBundle
open Matrix
open scoped BigOperators Matrix

/-! ## 1. Generalized Soldering Map & BKM Pullback Metric `g = S^* K_ρ S` -/

section BKMPullback

variable {ι I : Type*} [Fintype ι] [DecidableEq ι] [Fintype I]

/-- Pullback of the Kubo–Mori–Bogoliubov susceptibility inner product along the synthesis map `S`,
yielding the generalized Riemannian metric `g = S^* K_ρ S` on the parameter/jet space `I → ℝ`. -/
def bkmPullbackMetric (p : ι → ℝ) (F : I → Matrix ι ι ℝ) :
    LinearMap.BilinForm ℝ (I → ℝ) :=
  LinearMap.mk₂ ℝ (gramForm p F)
    (fun v₁ v₂ w => by
      unfold gramForm
      have hadd : synthesis F (v₁ + v₂) = synthesis F v₁ + synthesis F v₂ :=
        (synthesisLinear F).map_add v₁ v₂
      rw [hadd, kubo_pair_symm, pair_add_right, kubo_pair_symm p (synthesis F w),
        kubo_pair_symm p (synthesis F w)])
    (fun c v w => by
      unfold gramForm
      have hsmul : synthesis F (c • v) = c • synthesis F v :=
        (synthesisLinear F).map_smul c v
      rw [hsmul, pair_smul_left, smul_eq_mul])
    (fun v w₁ w₂ => by
      unfold gramForm
      have hadd : synthesis F (w₁ + w₂) = synthesis F w₁ + synthesis F w₂ :=
        (synthesisLinear F).map_add w₁ w₂
      rw [hadd, pair_add_right])
    (fun c v w => by
      unfold gramForm
      have hsmul : synthesis F (c • w) = c • synthesis F w :=
        (synthesisLinear F).map_smul c w
      rw [hsmul, pair_smul_right, smul_eq_mul])

theorem bkmPullbackMetric_eq_matrix (p : ι → ℝ) (F : I → Matrix ι ι ℝ)
    (v w : I → ℝ) :
    bkmPullbackMetric p F v w = v ⬝ᵥ (gram p F *ᵥ w) := by
  change gramForm p F v w = v ⬝ᵥ (gram p F *ᵥ w)
  rw [gramForm_eq_matrix]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_assoc]

theorem bkmPullbackMetric_symm (p : ι → ℝ) (F : I → Matrix ι ι ℝ)
    (v w : I → ℝ) :
    bkmPullbackMetric p F v w = bkmPullbackMetric p F w v :=
  kubo_pair_symm p (synthesis F v) (synthesis F w)

theorem bkmPullbackMetric_nonneg (p : ι → ℝ) (hp : ∀ i, 0 < p i)
    (F : I → Matrix ι ι ℝ) (v : I → ℝ) :
    0 ≤ bkmPullbackMetric p F v v :=
  gram_nonnegative p hp F v

theorem bkmPullbackMetric_posDef_of_injective (p : ι → ℝ) (hp : ∀ i, 0 < p i)
    (F : I → Matrix ι ι ℝ) (hinj : Function.Injective (synthesis F))
    {v : I → ℝ} (hv : v ≠ 0) :
    0 < bkmPullbackMetric p F v v :=
  gram_strict p hp F hinj v hv

omit [DecidableEq ι] [Fintype I] in
theorem bkmPullback_eq_factor_transpose_mul (p : ι → ℝ) (hp : ∀ i, 0 < p i)
    (F : I → Matrix ι ι ℝ) :
    gram p F = (bkmWeightedFrame p F)ᵀ * bkmWeightedFrame p F :=
  (bkmWeightedFrame_gram_eq p hp F).symm

/-- Generalized soldering isomorphism `(I → ℝ) / ker S ≃ₗ[ℝ] im S` identifying the
Grothendieck quotient tangent space with the observable operator subspace. -/
def solderingQuotientMap (F : I → Matrix ι ι ℝ) :
    ((I → ℝ) ⧸ LinearMap.ker (synthesisLinear F)) ≃ₗ[ℝ]
      LinearMap.range (synthesisLinear F) :=
  synthesisQuotientEquiv F

omit [DecidableEq ι] in
/-- BKM phase-space soldering isomorphism `(v, w) ↦ (v, G w + B v)` on `(I → ℝ) × (I → ℝ)`,
certified by an explicit inverse `G_inv` of the BKM Gram matrix `G = gram p F`. -/
def bkmPhaseSoldering [DecidableEq I] (p : ι → ℝ) (F : I → Matrix ι ι ℝ)
    (B G_inv : Matrix I I ℝ)
    (hleft : G_inv * gram p F = 1)
    (hright : gram p F * G_inv = 1) :
    ((I → ℝ) × (I → ℝ)) ≃ₗ[ℝ] ((I → ℝ) × (I → ℝ)) where
  toFun vw := (vw.1, gram p F *ᵥ vw.2 + B *ᵥ vw.1)
  invFun vw := (vw.1, G_inv *ᵥ (vw.2 - B *ᵥ vw.1))
  left_inv vw := Prod.ext rfl (by
    simp only [add_sub_cancel_right, Matrix.mulVec_mulVec, hleft, Matrix.one_mulVec])
  right_inv vw := Prod.ext rfl (by
    simp only [Matrix.mulVec_mulVec, hright, Matrix.one_mulVec, sub_add_cancel])
  map_add' x y := Prod.ext rfl (by
    simp only [Prod.fst_add, Prod.snd_add, Matrix.mulVec_add]
    abel)
  map_smul' c x := Prod.ext rfl (by
    simp only [Prod.smul_fst, Prod.smul_snd, Matrix.mulVec_smul, smul_add, RingHom.id_apply])

omit [DecidableEq ι] in
@[simp]
theorem bkmPhaseSoldering_apply [DecidableEq I] (p : ι → ℝ) (F : I → Matrix ι ι ℝ)
    (B G_inv : Matrix I I ℝ)
    (hleft : G_inv * gram p F = 1)
    (hright : gram p F * G_inv = 1)
    (v w : I → ℝ) :
    bkmPhaseSoldering p F B G_inv hleft hright (v, w) =
      (v, gram p F *ᵥ w + B *ᵥ v) :=
  rfl

end BKMPullback

/-! ## 2. Lie Group Equivariance `S T_g = U_g S` -/

section Equivariance

/-- Equivariant synthesis triple `(S, T, U)` satisfying `S (T_g v) = U_g (S v)` for all `g : G`. -/
structure EquivariantSynthesis (G V E : Type*) [Group G]
    [AddCommGroup V] [Module ℝ V] [AddCommGroup E] [Module ℝ E] where
  S : V →ₗ[ℝ] E
  T : G →* (V ≃ₗ[ℝ] V)
  U : G →* (E ≃ₗ[ℝ] E)
  equivariant : ∀ g v, S (T g v) = U g (S v)

instance : Inhabited (EquivariantSynthesis Unit ℝ ℝ) where
  default :=
    { S := LinearMap.id
      T := 1
      U := 1
      equivariant := fun _ _ => rfl }

variable {G V E : Type*} [Group G]
  [AddCommGroup V] [Module ℝ V] [AddCommGroup E] [Module ℝ E]

theorem equivariant_ker_invariant (Eeq : EquivariantSynthesis G V E) (g : G) (v : V) :
    v ∈ LinearMap.ker Eeq.S ↔ Eeq.T g v ∈ LinearMap.ker Eeq.S := by
  rw [LinearMap.mem_ker, LinearMap.mem_ker, Eeq.equivariant g v]
  exact ⟨fun h => by rw [h, map_zero], fun h => (Eeq.U g).injective (by simpa using h)⟩

theorem equivariant_range_invariant (Eeq : EquivariantSynthesis G V E) (g : G) :
    (LinearMap.range Eeq.S).map (Eeq.U g).toLinearMap = LinearMap.range Eeq.S := by
  ext e
  simp only [Submodule.mem_map, LinearMap.mem_range, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
    exact ⟨Eeq.T g v, Eeq.equivariant g v⟩
  · rintro ⟨v, rfl⟩
    refine ⟨Eeq.S ((Eeq.T g)⁻¹ v), ⟨(Eeq.T g)⁻¹ v, rfl⟩, ?_⟩
    rw [← Eeq.equivariant g ((Eeq.T g)⁻¹ v)]
    change Eeq.S (((Eeq.T g) * (Eeq.T g)⁻¹) v) = Eeq.S v
    rw [mul_inv_cancel]
    rfl

theorem equivariant_bkmPullback_invariant
    {ι I : Type*} [Fintype ι] [DecidableEq ι] [Fintype I]
    (p : ι → ℝ) (F : I → Matrix ι ι ℝ)
    (Eeq : EquivariantSynthesis G (I → ℝ) (Matrix ι ι ℝ))
    (hS : Eeq.S = synthesisLinear F)
    (hiso : ∀ g X Y, kuboPair p (Eeq.U g X) (Eeq.U g Y) = kuboPair p X Y)
    (g : G) (v w : I → ℝ) :
    bkmPullbackMetric p F (Eeq.T g v) (Eeq.T g w) = bkmPullbackMetric p F v w := by
  change kuboPair p (synthesis F (Eeq.T g v)) (synthesis F (Eeq.T g w)) =
    kuboPair p (synthesis F v) (synthesis F w)
  simp only [← synthesisLinear_apply, ← hS]
  rw [Eeq.equivariant g v, Eeq.equivariant g w, hiso g (Eeq.S v) (Eeq.S w)]

/-- Transport a certified Moore–Penrose pseudoinverse across an orthogonal left action `Uᵀ U = 1`. -/
def orthogonalTransportPseudoinverse {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {A : Matrix m n ℝ}
    (U : Matrix m m ℝ) (hUTU : Uᵀ * U = 1)
    (C : CertifiedGramPseudoinverse A) :
    CertifiedGramPseudoinverse (U * A) :=
  have hgram : (U * A)ᵀ * (U * A) = Aᵀ * A := by
    calc
      (U * A)ᵀ * (U * A) = Aᵀ * Uᵀ * (U * A) := by rw [Matrix.transpose_mul]
      _ = Aᵀ * (Uᵀ * U) * A := by simp only [Matrix.mul_assoc]
      _ = Aᵀ * A := by rw [hUTU, Matrix.mul_one]
  { Gplus := C.Gplus
    symm_Gplus := C.symm_Gplus
    penrose_one := by rw [hgram]; exact C.penrose_one
    penrose_two := by rw [hgram]; exact C.penrose_two
    penrose_three := by rw [hgram]; exact C.penrose_three
    penrose_four := by rw [hgram]; exact C.penrose_four
    reproduce := by
      rw [hgram, Matrix.mul_assoc U A C.Gplus, Matrix.mul_assoc U (A * C.Gplus) (Aᵀ * A),
        C.reproduce] }

theorem observableProjector_orthogonal_transport {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {A : Matrix m n ℝ}
    (U : Matrix m m ℝ) (hUTU : Uᵀ * U = 1)
    (C : CertifiedGramPseudoinverse A) :
    (orthogonalTransportPseudoinverse U hUTU C).observableProjector =
      U * C.observableProjector * Uᵀ := by
  unfold CertifiedGramPseudoinverse.observableProjector orthogonalTransportPseudoinverse
  simp only [Matrix.transpose_mul, Matrix.mul_assoc]

end Equivariance

/-! ## 3. Lie Algebra Intertwiner `S dT(ξ) = dU(ξ) S` -/

section LieAlgebraIntertwiner

/-- Differentiate an equivariant curve `S (T_curve t v) = U_curve t (S v)` at `t = 0` to obtain
the infinitesimal Lie algebra intertwining relation `S (dT v) = dU (S v)`. -/
theorem lie_intertwiner_of_hasDerivAt
    {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : V →L[ℝ] E)
    (T_curve : ℝ → V → V) (U_curve : ℝ → E → E)
    (dT : V → V) (dU : E → E)
    (hT : ∀ v : V, HasDerivAt (fun t => T_curve t v) (dT v) 0)
    (hU : ∀ e : E, HasDerivAt (fun t => U_curve t e) (dU e) 0)
    (heq : ∀ t v, S (T_curve t v) = U_curve t (S v)) :
    ∀ v : V, S (dT v) = dU (S v) := by
  intro v
  have hlhs : HasDerivAt (fun t => S (T_curve t v)) (S (dT v)) 0 :=
    S.hasFDerivAt.comp_hasDerivAt 0 (hT v)
  have hrhs : HasDerivAt (fun t => U_curve t (S v)) (dU (S v)) 0 :=
    hU (S v)
  have hfun : (fun t => S (T_curve t v)) = (fun t => U_curve t (S v)) :=
    funext fun t => heq t v
  rw [hfun] at hlhs
  exact hlhs.unique hrhs

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Infinitesimal Lie algebra intertwiner `(S, dT, dU)` satisfying `S (dT ξ v) = dU ξ (S v)`. -/
structure LieIntertwiner (𝔤 V E : Type*) [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
    [AddCommGroup V] [Module ℝ V] [AddCommGroup E] [Module ℝ E] where
  S : V →ₗ[ℝ] E
  dT : 𝔤 →ₗ⁅ℝ⁆ Module.End ℝ V
  dU : 𝔤 →ₗ⁅ℝ⁆ Module.End ℝ E
  intertwine : ∀ ξ v, S (dT ξ v) = dU ξ (S v)

instance : Inhabited (LieIntertwiner ℝ ℝ ℝ) where
  default :=
    { S := LinearMap.id
      dT := 0
      dU := 0
      intertwine := fun _ _ => rfl }

variable {𝔤 V E : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
  [AddCommGroup V] [Module ℝ V] [AddCommGroup E] [Module ℝ E]

theorem lieIntertwiner_ker_invariant (L : LieIntertwiner 𝔤 V E) (ξ : 𝔤) {v : V}
    (hv : v ∈ LinearMap.ker L.S) : L.dT ξ v ∈ LinearMap.ker L.S := by
  rw [LinearMap.mem_ker] at hv ⊢
  rw [L.intertwine ξ v, hv, map_zero]

theorem lieIntertwiner_range_invariant (L : LieIntertwiner 𝔤 V E) (ξ : 𝔤) {e : E}
    (he : e ∈ LinearMap.range L.S) : L.dU ξ e ∈ LinearMap.range L.S := by
  rcases he with ⟨v, rfl⟩
  exact ⟨L.dT ξ v, L.intertwine ξ v⟩

theorem lieIntertwiner_bracket (L : LieIntertwiner 𝔤 V E) (ξ η : 𝔤) (v : V) :
    L.S (L.dT ⁅ξ, η⁆ v) = L.dU ξ (L.dU η (L.S v)) - L.dU η (L.dU ξ (L.S v)) := by
  rw [L.intertwine ⁅ξ, η⁆ v, L.dU.map_lie, LieRing.of_associative_ring_bracket]
  rfl

theorem lieIntertwiner_bkm_skew
    {ι I : Type*} [Fintype ι] [DecidableEq ι] [Fintype I]
    (p : ι → ℝ) (F : I → Matrix ι ι ℝ)
    (L : LieIntertwiner 𝔤 (I → ℝ) (Matrix ι ι ℝ))
    (hS : L.S = synthesisLinear F)
    (hskew : ∀ ξ X Y, kuboPair p (L.dU ξ X) Y + kuboPair p X (L.dU ξ Y) = 0)
    (ξ : 𝔤) (v w : I → ℝ) :
    bkmPullbackMetric p F (L.dT ξ v) w + bkmPullbackMetric p F v (L.dT ξ w) = 0 := by
  change kuboPair p (synthesis F (L.dT ξ v)) (synthesis F w) +
    kuboPair p (synthesis F v) (synthesis F (L.dT ξ w)) = 0
  simp only [← synthesisLinear_apply, ← hS]
  rw [L.intertwine ξ v, L.intertwine ξ w]
  exact hskew ξ (L.S v) (L.S w)

end LieAlgebraIntertwiner

/-! ## 4. Certified Projection Metric Compatibility -/

section ProjectionMetricCompatibility

theorem observableProjector_preserves_gram
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {A : Matrix m n ℝ} (C : CertifiedGramPseudoinverse A) :
    (C.observableProjector * A)ᵀ * (C.observableProjector * A) = Aᵀ * A := by
  rw [C.observableProjector_mul_self_left]

end ProjectionMetricCompatibility

end InfoGeometry.Physics.ModularSynthesisSoldering
