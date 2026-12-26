/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Physics.SynthesisUniversalQuotient
import InfoGeometry.Canonical.SynthesisGrassmannianBundle
import InfoGeometry.Canonical.ChiralHodgeDiracDrazinBridge
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.NoncommRing

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Physics.SynthesisGrassmannianBundle

open InfoGeometry.Canonical
open InfoGeometry.Canonical.ChiralHodgeDiracDrazinBridge
open InfoGeometry.Physics.PolarizedChiralCurvatureGram
open InfoGeometry.Physics.SynthesisUniversalQuotient
open Matrix
open scoped BigOperators Matrix

/-! ## 1. Grassmannian Subspace Classification & Exact Sequence `0 → ker S → M × V → im S → 0` -/

section GrassmannianClassification

/-- Real Grassmannian `Gr(r, E)` of `r`-dimensional subspaces of `E`. -/
def Grassmannian (R E : Type*) [Ring R] [AddCommGroup E] [Module R E] (r : ℕ) : Type _ :=
  { W : Submodule R E // Module.finrank R W = r }

variable {M G V E : Type*}
  [AddCommGroup V] [Module ℝ V]
  [AddCommGroup E] [Module ℝ E]

/-- Grassmannian classifying map assigning to each base point `x : M` the realized observable
subspace `im(S_x) ≤ E`. -/
def classifyingMap (S : M → (V →ₗ[ℝ] E)) (x : M) : Submodule ℝ E :=
  LinearMap.range (S x)

/-- Grothendieck quotient space `V / ker(S_x)` at each base point `x : M`. -/
abbrev quotientSpace (S : M → (V →ₗ[ℝ] E)) (x : M) : Type _ :=
  V ⧸ LinearMap.ker (S x)

/-- Fiberwise equivalence between the observable subspace and the Grothendieck quotient. -/
def classifyingEquivQuotient (S : M → (V →ₗ[ℝ] E)) (x : M) :
    (V ⧸ LinearMap.ker (S x)) ≃ₗ[ℝ] classifyingMap S x :=
  (S x).quotKerEquivRange

theorem classifying_finrank_eq_quotient_finrank (S : M → (V →ₗ[ℝ] E)) (x : M) :
    Module.finrank ℝ (classifyingMap S x) =
      Module.finrank ℝ (V ⧸ LinearMap.ker (S x)) :=
  (classifyingEquivQuotient S x).symm.finrank_eq

/-- Equivariance of synthesis under a group action `S (g • x) ∘ T g = U g ∘ S x` preserves
the invisible kernel when `U g` is injective. -/
theorem ker_equivariant_of_injective [Group G] [MulAction G M]
    (S : M → (V →ₗ[ℝ] E))
    (T : G → (V ≃ₗ[ℝ] V)) (U : G → (E ≃ₗ[ℝ] E))
    (heq : ∀ g x v, S (g • x) (T g v) = U g (S x v))
    (g : G) (x : M) (v : V) :
    v ∈ LinearMap.ker (S x) ↔ T g v ∈ LinearMap.ker (S (g • x)) := by
  change S x v = 0 ↔ S (g • x) (T g v) = 0
  rw [heq g x v]
  exact ⟨fun h => by rw [h, map_zero], fun h => (U g).injective (by simpa using h)⟩

/-- Equivariance of the Grassmannian classifying map:
`im(S (g • x)) = (U g) '' im(S x)`. -/
theorem classifyingMap_equivariant [Group G] [MulAction G M]
    (S : M → (V →ₗ[ℝ] E))
    (T : G → (V ≃ₗ[ℝ] V)) (U : G → (E ≃ₗ[ℝ] E))
    (heq : ∀ g x v, S (g • x) (T g v) = U g (S x v))
    (g : G) (x : M) :
    classifyingMap S (g • x) = (classifyingMap S x).map (U g).toLinearMap := by
  ext e
  simp only [classifyingMap, LinearMap.mem_range, Submodule.mem_map, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨S x ((T g).symm w), ⟨(T g).symm w, rfl⟩, ?_⟩
    rw [← heq g x ((T g).symm w), (T g).apply_symm_apply]
  · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
    exact ⟨T g v, heq g x v⟩

/-- Constant-rank condition across a family of synthesis maps. -/
def HasConstantRank (S : M → (V →ₗ[ℝ] E)) (r : ℕ) : Prop :=
  ∀ x : M, Module.finrank ℝ (classifyingMap S x) = r

theorem hasConstantRank_of_equivariant [Group G] [MulAction G M]
    (S : M → (V →ₗ[ℝ] E))
    (T : G → (V ≃ₗ[ℝ] V)) (U : G → (E ≃ₗ[ℝ] E))
    (heq : ∀ g x v, S (g • x) (T g v) = U g (S x v))
    (g : G) (x : M) :
    Module.finrank ℝ (classifyingMap S (g • x)) =
      Module.finrank ℝ (classifyingMap S x) := by
  rw [classifyingMap_equivariant S T U heq g x]
  exact LinearEquiv.finrank_map_eq (U g) (classifyingMap S x)

/-- Grassmannian classifying map valued in `Grassmannian ℝ E r` for a constant-rank family. -/
def grassmannClassifyingMap (S : M → (V →ₗ[ℝ] E)) {r : ℕ}
    (hconst : HasConstantRank S r) (x : M) : Grassmannian ℝ E r :=
  ⟨classifyingMap S x, hconst x⟩

theorem grassmannClassifyingMap_equivariant [Group G] [MulAction G M]
    (S : M → (V →ₗ[ℝ] E)) {r : ℕ} (hconst : HasConstantRank S r)
    (T : G → (V ≃ₗ[ℝ] V)) (U : G → (E ≃ₗ[ℝ] E))
    (heq : ∀ g x v, S (g • x) (T g v) = U g (S x v))
    (g : G) (x : M) :
    (grassmannClassifyingMap S hconst (g • x)).1 =
      (grassmannClassifyingMap S hconst x).1.map (U g).toLinearMap :=
  classifyingMap_equivariant S T U heq g x

/-- Fiberwise quotient projection `V →ₗ[ℝ] V / ker(S_x)`. -/
def locallyFreeQuotientMap (S : M → (V →ₗ[ℝ] E)) (x : M) :
    V →ₗ[ℝ] quotientSpace S x :=
  (LinearMap.ker (S x)).mkQ

theorem locallyFreeQuotientMap_surjective (S : M → (V →ₗ[ℝ] E)) (x : M) :
    Function.Surjective (locallyFreeQuotientMap S x) :=
  Submodule.mkQ_surjective _

theorem locallyFreeQuotient_finrank_eq (S : M → (V →ₗ[ℝ] E)) {r : ℕ}
    (hconst : HasConstantRank S r) (x : M) :
    Module.finrank ℝ (quotientSpace S x) = r := by
  change Module.finrank ℝ (V ⧸ LinearMap.ker (S x)) = r
  rw [← classifying_finrank_eq_quotient_finrank S x]
  exact hconst x

/-- Exactness of the fiberwise short sequence `0 → ker(S_x) → V → im(S_x) → 0`. -/
theorem fiber_short_exact (S : M → (V →ₗ[ℝ] E)) (x : M) :
    Function.Injective (LinearMap.ker (S x)).subtype ∧
      Function.Surjective (S x).rangeRestrict ∧
      LinearMap.range (LinearMap.ker (S x)).subtype =
        LinearMap.ker (S x).rangeRestrict := by
  refine ⟨Submodule.subtype_injective _, LinearMap.surjective_rangeRestrict _, ?_⟩
  ext v
  simp only [LinearMap.mem_range, Submodule.coe_subtype, Subtype.exists, LinearMap.mem_ker,
    Subtype.ext_iff, ZeroMemClass.coe_zero]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact hw
  · intro hv
    exact ⟨v, hv, rfl⟩

/-- Fiberwise rank-nullity theorem `dim(im S_x) + dim(ker S_x) = dim(V)`. -/
theorem fiber_rank_nullity [Module.Finite ℝ V] (S : M → (V →ₗ[ℝ] E)) (x : M) :
    Module.finrank ℝ (classifyingMap S x) + Module.finrank ℝ (LinearMap.ker (S x)) =
      Module.finrank ℝ V :=
  LinearMap.finrank_range_add_finrank_ker (S x)

/-- Total-space synthesis map `M × V → Σ x : M, im(S_x)`. -/
def totalSpaceSynthesis (S : M → (V →ₗ[ℝ] E)) (p : M × V) :
    Σ x : M, classifyingMap S x :=
  ⟨p.1, (S p.1).rangeRestrict p.2⟩

theorem totalSpaceSynthesis_surjective (S : M → (V →ₗ[ℝ] E)) :
    Function.Surjective (totalSpaceSynthesis S) := by
  rintro ⟨x, y, hy⟩
  rcases hy with ⟨v, rfl⟩
  exact ⟨(x, v), rfl⟩

theorem totalSpaceSynthesis_ker (S : M → (V →ₗ[ℝ] E)) (x : M) (v : V) :
    totalSpaceSynthesis S (x, v) = ⟨x, 0⟩ ↔ v ∈ LinearMap.ker (S x) := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h
    have hsub : (S x).rangeRestrict v = 0 := (Sigma.mk.inj_iff.mp h).2 |> eq_of_heq
    exact congrArg Subtype.val hsub
  · intro hv
    exact Sigma.ext rfl (heq_of_eq (Subtype.ext hv))

end GrassmannianClassification

/-! ## 2. Certified Moore–Penrose Pseudoinverse & BKM-Weighted Frame -/

section CertifiedGram

/-- Certified Moore–Penrose pseudoinverse witness for the real Gram matrix `G = Aᵀ A`,
giving the observable orthogonal projector `P_S = A G⁺ Aᵀ`. -/
structure CertifiedGramPseudoinverse {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ) where
  Gplus : Matrix n n ℝ
  symm_Gplus : Gplusᵀ = Gplus
  penrose_one : (Aᵀ * A) * Gplus * (Aᵀ * A) = Aᵀ * A
  penrose_two : Gplus * (Aᵀ * A) * Gplus = Gplus
  penrose_three : ((Aᵀ * A) * Gplus)ᵀ = (Aᵀ * A) * Gplus
  penrose_four : (Gplus * (Aᵀ * A))ᵀ = Gplus * (Aᵀ * A)
  reproduce : A * Gplus * (Aᵀ * A) = A

instance : Inhabited (CertifiedGramPseudoinverse (1 : Matrix (Fin 1) (Fin 1) ℝ)) where
  default :=
    { Gplus := 1
      symm_Gplus := by simp
      penrose_one := by simp
      penrose_two := by simp
      penrose_three := by simp
      penrose_four := by simp
      reproduce := by simp }

namespace CertifiedGramPseudoinverse

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- Construct a `CertifiedGramPseudoinverse A` from an invertible Gram matrix `Aᵀ * A`. -/
def ofInvertibleGram (A : Matrix m n ℝ) (Ginv : Matrix n n ℝ)
    (hsymm : Ginvᵀ = Ginv)
    (hleft : Ginv * (Aᵀ * A) = 1)
    (hright : (Aᵀ * A) * Ginv = 1) :
    CertifiedGramPseudoinverse A where
  Gplus := Ginv
  symm_Gplus := hsymm
  penrose_one := by rw [hright, one_mul]
  penrose_two := by rw [hleft, one_mul]
  penrose_three := by rw [hright, Matrix.transpose_one]
  penrose_four := by rw [hleft, Matrix.transpose_one]
  reproduce := by rw [Matrix.mul_assoc, hleft, Matrix.mul_one]

variable {A : Matrix m n ℝ} (C : CertifiedGramPseudoinverse A)

/-- Orthogonal projector `P_S = A G⁺ Aᵀ` onto the thermodynamically observable feature subspace. -/
def observableProjector : Matrix m m ℝ :=
  A * C.Gplus * Aᵀ

theorem observableProjector_symm : C.observableProjectorᵀ = C.observableProjector := by
  unfold observableProjector
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, C.symm_Gplus,
      Matrix.mul_assoc]

theorem observableProjector_idem :
    C.observableProjector * C.observableProjector = C.observableProjector := by
  unfold observableProjector
  calc
    (A * C.Gplus * Aᵀ) * (A * C.Gplus * Aᵀ)
      = A * C.Gplus * (Aᵀ * A) * C.Gplus * Aᵀ := by
          simp only [Matrix.mul_assoc]
    _ = A * (C.Gplus * (Aᵀ * A) * C.Gplus) * Aᵀ := by
          simp only [Matrix.mul_assoc]
    _ = A * C.Gplus * Aᵀ := by rw [C.penrose_two]

theorem observableProjector_mul_self_left :
    C.observableProjector * A = A := by
  unfold observableProjector
  calc
    (A * C.Gplus * Aᵀ) * A = A * C.Gplus * (Aᵀ * A) := by
      simp only [Matrix.mul_assoc]
    _ = A := C.reproduce

theorem observableProjector_mul_self_right :
    Aᵀ * C.observableProjector = Aᵀ := by
  have h := congrArg Matrix.transpose C.observableProjector_mul_self_left
  rw [Matrix.transpose_mul, C.observableProjector_symm] at h
  exact h

end CertifiedGramPseudoinverse

section BKMFrame

variable {ι I : Type*} [Fintype ι] [DecidableEq ι] [Fintype I]

/-- BKM susceptibility-weighted frame `A = K_ρ^{1/2} S` realizing `Aᵀ A = S* K_ρ S`. -/
def bkmWeightedFrame (p : ι → ℝ) (F : I → Matrix ι ι ℝ) : Matrix (ι × ι) I ℝ :=
  bkmFactor p F

omit [DecidableEq ι] [Fintype I] in
theorem bkmWeightedFrame_gram_eq (p : ι → ℝ) (hp : ∀ i, 0 < p i)
    (F : I → Matrix ι ι ℝ) :
    (bkmWeightedFrame p F)ᵀ * bkmWeightedFrame p F = gram p F :=
  (bkm_gram_factor p hp F).symm

end BKMFrame

end CertifiedGram

/-! ## 3. Re-export of Canonical Complex Grassmannian Projector & Maurer–Cartan Identity -/

export InfoGeometry.Canonical
  (SusceptibilitySynthesisFrame grassmann_maurer_cartan_curvature)

export InfoGeometry.Canonical.SusceptibilitySynthesisFrame
  (grassmannProj grassmannProj_idem grassmannProj_hermitian grassmannProj_mul_A
    radicalProj radicalProj_idem grassmannProj_mul_radicalProj radicalProj_mul_grassmannProj)

/-! ## 4. Concrete Projected Connection `∇ = P_S d` & Grassmannian Curvature -/

section ProjectedConnection

variable {m : Type*} [Fintype m]

/-- Concrete projected Grassmannian covariant derivative `(∇_t ψ) = P(t) (dψ/dt)` on sections
`ψ : ℝ → m → ℂ` along a projector family `P : ℝ → Matrix m m ℂ`. -/
def grassmannVecConnection (P : ℝ → Matrix m m ℂ) (ψ : ℝ → m → ℂ) (t : ℝ) : m → ℂ :=
  P t *ᵥ deriv ψ t

/-- Leibniz rule for the projected Grassmannian connection `∇ = P d` on sections satisfying
`P(s) ψ(s) = ψ(s)`. -/
theorem grassmannVecConnection_leibniz
    (P : ℝ → Matrix m m ℂ) (f : ℝ → ℂ) (ψ : ℝ → m → ℂ) (t : ℝ)
    (hf : DifferentiableAt ℝ f t) (hψ : DifferentiableAt ℝ ψ t)
    (hproj : ∀ s, P s *ᵥ ψ s = ψ s) :
    grassmannVecConnection P (fun s => f s • ψ s) t =
      deriv f t • ψ t + f t • grassmannVecConnection P ψ t := by
  unfold grassmannVecConnection
  rw [deriv_fun_smul hf hψ, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      hproj t, add_comm]

/-- Projected derivative identity: differentiating `P(s) ψ(s) = ψ(s)` yields
`P(t) dψ + dP ψ(t) = dψ`, hence `∇_t ψ = dψ - dP ψ(t)`. -/
theorem grassmannVecConnection_projected_deriv
    (P : ℝ → Matrix m m ℂ) (dP : Matrix m m ℂ)
    (ψ : ℝ → m → ℂ) (dψ : m → ℂ) (t : ℝ)
    (hproj : ∀ s, P s *ᵥ ψ s = ψ s)
    (hP : HasDerivAt P dP t)
    (hψ : HasDerivAt ψ dψ t) :
    P t *ᵥ dψ + dP *ᵥ ψ t = dψ ∧
      grassmannVecConnection P ψ t = dψ - dP *ᵥ ψ t := by
  have hP_pi : HasDerivAt (fun s => (P s : m → m → ℂ)) (dP : m → m → ℂ) t := hP
  have hP_entry : ∀ i j : m, HasDerivAt (fun s => P s i j) (dP i j) t :=
    fun i j => hasDerivAt_pi.mp (hasDerivAt_pi.mp hP_pi i) j
  have hψ_entry : ∀ j : m, HasDerivAt (fun s => ψ s j) (dψ j) t :=
    fun j => hasDerivAt_pi.mp hψ j
  have hmulVec : HasDerivAt (fun s => P s *ᵥ ψ s) (dP *ᵥ ψ t + P t *ᵥ dψ) t := by
    rw [hasDerivAt_pi]
    intro i
    have hsum : HasDerivAt (fun s => ∑ j : m, P s i j * ψ s j)
        (∑ j : m, (dP i j * ψ t j + P t i j * dψ j)) t :=
      HasDerivAt.fun_sum fun j _ => (hP_entry i j).mul (hψ_entry j)
    have heq_fun : (fun s => (P s *ᵥ ψ s) i) = (fun s => ∑ j : m, P s i j * ψ s j) := by
      funext s
      simp [Matrix.mulVec, dotProduct]
    have heq_val : (dP *ᵥ ψ t + P t *ᵥ dψ) i =
        ∑ j : m, (dP i j * ψ t j + P t i j * dψ j) := by
      simp [Matrix.mulVec, dotProduct, Finset.sum_add_distrib]
    rw [heq_fun, heq_val]
    exact hsum
  have hproj_fun : (fun s => P s *ᵥ ψ s) = ψ := funext hproj
  rw [hproj_fun] at hmulVec
  have hid : dP *ᵥ ψ t + P t *ᵥ dψ = dψ := hmulVec.unique hψ
  have hid' : P t *ᵥ dψ + dP *ᵥ ψ t = dψ := by
    rw [add_comm]
    exact hid
  refine ⟨hid', ?_⟩
  unfold grassmannVecConnection
  rw [hψ.deriv]
  exact eq_sub_of_add_eq hid'

/-- Metric compatibility of the projected Grassmannian connection `∇ = P d` when `P(t)` is
Hermitian and `ψ₁, ψ₂ ∈ im P(t)`. -/
theorem grassmannVecConnection_metric_compat
    (P : ℝ → Matrix m m ℂ) (ψ₁ ψ₂ dψ₁ dψ₂ : m → ℂ) (t : ℝ)
    (hHerm : (P t)ᴴ = P t)
    (hψ₁ : P t *ᵥ ψ₁ = ψ₁) (hψ₂ : P t *ᵥ ψ₂ = ψ₂) :
    star ψ₁ ⬝ᵥ (P t *ᵥ dψ₂) + star (P t *ᵥ dψ₁) ⬝ᵥ ψ₂ =
      star ψ₁ ⬝ᵥ dψ₂ + star dψ₁ ⬝ᵥ ψ₂ := by
  have h1 : star ψ₁ ⬝ᵥ (P t *ᵥ dψ₂) = star ψ₁ ⬝ᵥ dψ₂ := by
    calc
      star ψ₁ ⬝ᵥ (P t *ᵥ dψ₂)
          = (star ψ₁ ᵥ* P t) ⬝ᵥ dψ₂ := Matrix.dotProduct_mulVec (star ψ₁) (P t) dψ₂
      _ = (star ψ₁ ᵥ* ((P t)ᴴ)ᴴ) ⬝ᵥ dψ₂ := by rw [Matrix.conjTranspose_conjTranspose]
      _ = star ((P t)ᴴ *ᵥ ψ₁) ⬝ᵥ dψ₂ := by rw [← Matrix.star_mulVec]
      _ = star (P t *ᵥ ψ₁) ⬝ᵥ dψ₂ := by rw [hHerm]
      _ = star ψ₁ ⬝ᵥ dψ₂ := by rw [hψ₁]
  have h2 : star (P t *ᵥ dψ₁) ⬝ᵥ ψ₂ = star dψ₁ ⬝ᵥ ψ₂ := by
    calc
      star (P t *ᵥ dψ₁) ⬝ᵥ ψ₂
          = (star dψ₁ ᵥ* (P t)ᴴ) ⬝ᵥ ψ₂ := by rw [Matrix.star_mulVec]
      _ = star dψ₁ ⬝ᵥ ((P t)ᴴ *ᵥ ψ₂) := (Matrix.dotProduct_mulVec (star dψ₁) (P t)ᴴ ψ₂).symm
      _ = star dψ₁ ⬝ᵥ (P t *ᵥ ψ₂) := by rw [hHerm]
      _ = star dψ₁ ⬝ᵥ ψ₂ := by rw [hψ₂]
  rw [h1, h2]

/-- Grassmannian/Peirce curvature `F(dP₁, dP₂) = P (dP₁ dP₂ - dP₂ dP₁) P`
induced by the projected connection `∇ = P d`. -/
def grassmannianCurvature (P dP₁ dP₂ : Matrix m m ℝ) : Matrix m m ℝ :=
  P * (dP₁ * dP₂ - dP₂ * dP₁) * P

theorem grassmannianCurvature_antisymm (P dP₁ dP₂ : Matrix m m ℝ) :
    grassmannianCurvature P dP₂ dP₁ = -grassmannianCurvature P dP₁ dP₂ := by
  unfold grassmannianCurvature
  noncomm_ring

theorem grassmannianCurvature_left_proj
    {P : Matrix m m ℝ} (hP : P * P = P) (dP₁ dP₂ : Matrix m m ℝ) :
    P * grassmannianCurvature P dP₁ dP₂ = grassmannianCurvature P dP₁ dP₂ := by
  unfold grassmannianCurvature
  rw [← mul_assoc, ← mul_assoc, hP]

theorem grassmannianCurvature_right_proj
    {P : Matrix m m ℝ} (hP : P * P = P) (dP₁ dP₂ : Matrix m m ℝ) :
    grassmannianCurvature P dP₁ dP₂ * P = grassmannianCurvature P dP₁ dP₂ := by
  unfold grassmannianCurvature
  rw [mul_assoc, hP]

end ProjectedConnection

/-! ## 5. Commutator / Angle Obstruction Between `P_S` and `P_D` (Follow-up 1) -/

section ProjectorCommutatorObstruction

variable {m : Type*} [Fintype m]

/-- Commutator `[P_S, P_D] = P_S P_D - P_D P_S` between two projectors. -/
def projCommutator (P_S P_D : Matrix m m ℂ) : Matrix m m ℂ :=
  P_S * P_D - P_D * P_S

/-- Composition idempotency obstruction:
`(P_S P_D)² - P_S P_D = P_S (P_D P_S - P_S P_D) P_D = - P_S [P_S, P_D] P_D`. -/
theorem proj_comp_idem_obstruction (P_S P_D : Matrix m m ℂ)
    (hS : P_S * P_S = P_S) (hD : P_D * P_D = P_D) :
    (P_S * P_D) * (P_S * P_D) - P_S * P_D = P_S * (P_D * P_S - P_S * P_D) * P_D := by
  symm
  calc
    P_S * (P_D * P_S - P_S * P_D) * P_D
        = P_S * (P_D * P_S) * P_D - P_S * (P_S * P_D) * P_D := by noncomm_ring
    _ = (P_S * P_D) * (P_S * P_D) - (P_S * P_S) * (P_D * P_D) := by
          simp only [Matrix.mul_assoc]
    _ = (P_S * P_D) * (P_S * P_D) - P_S * P_D := by rw [hS, hD]

/-- Halmos angle–commutator identity for two idempotents:
`(P_S - P_D) (P_S + P_D - I) = [P_S, P_D]`. -/
theorem halmos_angle_commutator_identity [DecidableEq m] (P_S P_D : Matrix m m ℂ)
    (hS : P_S * P_S = P_S) (hD : P_D * P_D = P_D) :
    (P_S - P_D) * (P_S + P_D - 1) = P_S * P_D - P_D * P_S := by
  have hexp : (P_S - P_D) * (P_S + P_D - 1) =
      (P_S * P_S - P_S) - (P_D * P_D - P_D) + (P_S * P_D - P_D * P_S) := by
    noncomm_ring
  rw [hexp, hS, hD, sub_self, sub_self, sub_zero, zero_add]

/-- Block-diagonal splitting equivalence: `[P_S, P_D] = 0` iff both cross-sector blocks
`P_D P_S (I - P_D)` and `(I - P_D) P_S P_D` vanish. -/
theorem commute_proj_iff_block_offdiag_zero [DecidableEq m] (P_S P_D : Matrix m m ℂ)
    (hD : P_D * P_D = P_D) :
    P_S * P_D = P_D * P_S ↔
      (P_D * P_S * (1 - P_D) = 0 ∧ (1 - P_D) * P_S * P_D = 0) := by
  constructor
  · intro hcomm
    refine ⟨?_, ?_⟩
    · rw [mul_sub, mul_one, ← hcomm, Matrix.mul_assoc P_S P_D P_D, hD, sub_self]
    · rw [sub_mul, one_mul, sub_mul, Matrix.mul_assoc P_D P_S P_D, hcomm,
        ← Matrix.mul_assoc, hD, sub_self]
  · rintro ⟨hPQ, hQP⟩
    rw [mul_sub, mul_one, sub_eq_zero] at hPQ
    rw [sub_mul, one_mul, sub_mul, sub_eq_zero] at hQP
    exact hQP.trans hPQ.symm

/-- Bridge connecting `F.grassmannProj` (`P_S`) and `C.activeProj` (`P_D`). -/
theorem susceptibility_chiralHodge_commutator_bridge [DecidableEq m]
    {r : Type*} [Fintype r] [DecidableEq r]
    (F : SusceptibilitySynthesisFrame m r)
    (C : ChiralHodgeDrazin (Matrix m m ℂ)) :
    (F.grassmannProj * C.activeProj) * (F.grassmannProj * C.activeProj) -
        F.grassmannProj * C.activeProj =
      F.grassmannProj * (-projCommutator F.grassmannProj C.activeProj) * C.activeProj ∧
    (F.grassmannProj - C.activeProj) * (F.grassmannProj + C.activeProj - 1) =
      projCommutator F.grassmannProj C.activeProj ∧
    (F.grassmannProj * C.activeProj = C.activeProj * F.grassmannProj ↔
      C.activeProj * F.grassmannProj * C.harmonicProj = 0 ∧
      C.harmonicProj * F.grassmannProj * C.activeProj = 0) := by
  have hS := F.grassmannProj_idem
  have hD := C.activeProj_idempotent
  have h1 := proj_comp_idem_obstruction F.grassmannProj C.activeProj hS hD
  have hneg : -projCommutator F.grassmannProj C.activeProj =
      C.activeProj * F.grassmannProj - F.grassmannProj * C.activeProj := by
    unfold projCommutator
    noncomm_ring
  rw [hneg]
  refine ⟨h1, halmos_angle_commutator_identity F.grassmannProj C.activeProj hS hD, ?_⟩
  exact commute_proj_iff_block_offdiag_zero F.grassmannProj C.activeProj hD

/-- Concrete `2 × 2` complex non-commuting projector witness (`P_S * P_D ≠ P_D * P_S`),
built from an explicit `SusceptibilitySynthesisFrame (Fin 2) (Fin 1)` and `P_D = E₀₀`
(also serving as the T16 complex matrix non-commutativity witness). -/
theorem witness_PS_PD_noncommuting :
    ∃ (F : SusceptibilitySynthesisFrame (Fin 2) (Fin 1)) (P_D : Matrix (Fin 2) (Fin 2) ℂ),
      P_D * P_D = P_D ∧ P_Dᴴ = P_D ∧
      F.grassmannProj * P_D ≠ P_D * F.grassmannProj := by
  let A : Matrix (Fin 2) (Fin 1) ℂ := !![1; 1]
  let Gplus : Matrix (Fin 1) (Fin 1) ℂ := !![(2 : ℂ)⁻¹]
  have hAA : Aᴴ * A = !![(2 : ℂ)] := by
    ext i j
    fin_cases i; fin_cases j
    simp [A, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hGAA : Gplus * (Aᴴ * A) = 1 := by
    rw [hAA]
    ext i j
    fin_cases i; fin_cases j
    simp [Gplus, Matrix.mul_apply]
  let F : SusceptibilitySynthesisFrame (Fin 2) (Fin 1) :=
    { A := A
      G_plus := Gplus
      penrose_right := by
        simp only [Matrix.mul_assoc]
        rw [hGAA, Matrix.mul_one]
      penrose_inner := by rw [hGAA, Matrix.one_mul]
      G_plus_hermitian := by
        ext i j
        fin_cases i; fin_cases j
        simp [Gplus] }
  let P_D : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
  refine ⟨F, P_D, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [P_D, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [P_D]
  · intro h
    have h01 := congr_fun (congr_fun h 0) 1
    simp [F, SusceptibilitySynthesisFrame.grassmannProj, A, Gplus, P_D,
      Matrix.mul_apply, Fin.sum_univ_two] at h01
    norm_num [Matrix.vecMul, dotProduct] at h01

end ProjectorCommutatorObstruction

end InfoGeometry.Physics.SynthesisGrassmannianBundle
