/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.Abel

/-!
# Triangular extensions of three-term module complexes

The maps `incoming` and `outgoing` are the block differentials
`(u,v) ↦ (d₂ u + a v, d₃ v)` and `(x,y) ↦ (d₁ x - b y, d₂ y)`.
Their compatibility is expressed in the noncommutative algebra of linear maps.
They form a native `ShortComplex (ModuleCat R)`. Exactness is transferred from
the two explicitly assumed adjacent kernel/range equalities.

The signed equations `a = d₂ ∘ G - H ∘ d₃` and
`b = Q ∘ d₂ - d₁ ∘ H` give invertible triangular coordinate changes and a
native short-complex isomorphism to the uncoupled complex. The resulting
homology isomorphism is the one supplied by mathlib's homology functor.

This is the algebraic construction underlying Construction 2 and the shear
calculation of Appendix G in Hao Song, arXiv:2608.09913v1. The file also proves
middle exactness for a three-operator Koszul complex under the explicit
`IsRegularSeq3` hypotheses, transfers splitting through the algebraic module
dual, and composes linear shears. The dual construction is not a Hilbert-space
adjoint, and the shears are not identified here with Clifford or symplectic
operators.
-/

namespace InfoGeometry.TriangularShortComplex

open CategoryTheory CategoryTheory.Limits

universe u v

variable {R : Type u} [Ring R]
variable {K₀ K₁ K₂ K₃ : Type v}
variable [AddCommGroup K₀] [AddCommGroup K₁] [AddCommGroup K₂] [AddCommGroup K₃]
variable [Module R K₀] [Module R K₁] [Module R K₂] [Module R K₃]

/-- The incoming differential of a triangular extension. -/
def incoming (d₂ : K₂ →ₗ[R] K₁) (d₃ : K₃ →ₗ[R] K₂) (a : K₃ →ₗ[R] K₁) :
    (K₂ × K₃) →ₗ[R] (K₁ × K₂) :=
  (d₂.coprod a).prod ((0 : K₂ →ₗ[R] K₂).coprod d₃)

/-- The outgoing differential, with the sign needed over an arbitrary ring. -/
def outgoing (d₁ : K₁ →ₗ[R] K₀) (d₂ : K₂ →ₗ[R] K₁) (b : K₂ →ₗ[R] K₀) :
    (K₁ × K₂) →ₗ[R] (K₀ × K₁) :=
  (d₁.coprod (-b)).prod ((0 : K₁ →ₗ[R] K₁).coprod d₂)

@[simp]
theorem incoming_apply (d₂ : K₂ →ₗ[R] K₁) (d₃ : K₃ →ₗ[R] K₂)
    (a : K₃ →ₗ[R] K₁) (p : K₂ × K₃) :
    incoming d₂ d₃ a p = (d₂ p.1 + a p.2, d₃ p.2) := by
  simp [incoming]

@[simp]
theorem outgoing_apply (d₁ : K₁ →ₗ[R] K₀) (d₂ : K₂ →ₗ[R] K₁)
    (b : K₂ →ₗ[R] K₀) (p : K₁ × K₂) :
    outgoing d₁ d₂ b p = (d₁ p.1 - b p.2, d₂ p.2) := by
  simp [outgoing, sub_eq_add_neg]

section Complex

variable (d₁ : K₁ →ₗ[R] K₀) (d₂ : K₂ →ₗ[R] K₁) (d₃ : K₃ →ₗ[R] K₂)
variable (a : K₃ →ₗ[R] K₁) (b : K₂ →ₗ[R] K₀)
variable (h₁₂ : d₁.comp d₂ = 0) (h₂₃ : d₂.comp d₃ = 0)
variable (hab : d₁.comp a = b.comp d₃)

include h₁₂ h₂₃ hab in
/-- The coupled differentials compose to zero when their off-diagonal blocks agree. -/
theorem incoming_outgoing :
    (outgoing d₁ d₂ b).comp (incoming d₂ d₃ a) = 0 := by
  apply LinearMap.ext
  rintro ⟨u, v⟩
  have h₁₂u : d₁ (d₂ u) = 0 := by
    simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using
      congrArg (fun f : K₂ →ₗ[R] K₀ => f u) h₁₂
  have h₂₃v : d₂ (d₃ v) = 0 := by
    simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using
      congrArg (fun f : K₃ →ₗ[R] K₁ => f v) h₂₃
  have habv : d₁ (a v) = b (d₃ v) := by
    simpa only [LinearMap.comp_apply] using
      congrArg (fun f : K₃ →ₗ[R] K₀ => f v) hab
  simp only [LinearMap.comp_apply, incoming_apply, outgoing_apply, LinearMap.zero_apply]
  apply Prod.ext
  · change d₁ (d₂ u + a v) - b (d₃ v) = 0
    rw [map_add, h₁₂u, zero_add, habv, sub_self]
  · exact h₂₃v

/-- The native module-category short complex of a compatible triangular extension. -/
def complex : ShortComplex (ModuleCat R) :=
  ShortComplex.moduleCatMk (incoming d₂ d₃ a) (outgoing d₁ d₂ b)
    (incoming_outgoing d₁ d₂ d₃ a b h₁₂ h₂₃ hab)

@[simp]
theorem complex_f_hom :
    (complex d₁ d₂ d₃ a b h₁₂ h₂₃ hab).f.hom = incoming d₂ d₃ a := rfl

@[simp]
theorem complex_g_hom :
    (complex d₁ d₂ d₃ a b h₁₂ h₂₃ hab).g.hom = outgoing d₁ d₂ b := rfl

/-- Adjacent exactness supplies an explicit preimage for every coupled cycle. -/
theorem exact
    (hExact₁ : LinearMap.range d₂ = LinearMap.ker d₁)
    (hExact₂ : LinearMap.range d₃ = LinearMap.ker d₂) :
    (complex d₁ d₂ d₃ a b h₁₂ h₂₃ hab).Exact := by
  rw [ShortComplex.moduleCat_exact_iff]
  rintro ⟨x, y⟩ hxy
  change outgoing d₁ d₂ b (x, y) = 0 at hxy
  have hx : d₁ x - b y = 0 := by
    simpa using congrArg Prod.fst hxy
  have hy : d₂ y = 0 := by
    simpa using congrArg Prod.snd hxy
  have hyRange : y ∈ LinearMap.range d₃ := by
    rw [hExact₂, LinearMap.mem_ker]
    exact hy
  obtain ⟨v, hv⟩ := hyRange
  have habv : d₁ (a v) = b (d₃ v) := by
    simpa only [LinearMap.comp_apply] using
      congrArg (fun f : K₃ →ₗ[R] K₀ => f v) hab
  have hResidual : d₁ (x - a v) = 0 := by
    rw [map_sub, habv, hv]
    exact hx
  have hResidualRange : x - a v ∈ LinearMap.range d₂ := by
    rw [hExact₁, LinearMap.mem_ker]
    exact hResidual
  obtain ⟨u, hu⟩ := hResidualRange
  refine ⟨(u, v), ?_⟩
  change incoming d₂ d₃ a (u, v) = (x, y)
  simp only [incoming_apply, hu, hv, sub_add_cancel]

/-- The transferred exactness is vanishing of mathlib's native middle homology. -/
theorem homology_isZero
    (hExact₁ : LinearMap.range d₂ = LinearMap.ker d₁)
    (hExact₂ : LinearMap.range d₃ = LinearMap.ker d₂) :
    IsZero (complex d₁ d₂ d₃ a b h₁₂ h₂₃ hab).homology :=
  (ShortComplex.exact_iff_isZero_homology _).mp
    (exact d₁ d₂ d₃ a b h₁₂ h₂₃ hab hExact₁ hExact₂)

end Complex

section Shear

variable {X Y : Type v} [AddCommGroup X] [AddCommGroup Y] [Module R X] [Module R Y]

/-- An invertible upper-triangular change of coordinates on a product module. -/
def shear (f : Y →ₗ[R] X) : (X × Y) ≃ₗ[R] (X × Y) where
  toFun p := (p.1 + f p.2, p.2)
  invFun p := (p.1 - f p.2, p.2)
  left_inv p := by
    rcases p with ⟨x, y⟩
    simp
  right_inv p := by
    rcases p with ⟨x, y⟩
    simp
  map_add' p q := by
    apply Prod.ext
    · change (p.1 + q.1) + f (p.2 + q.2) = (p.1 + f p.2) + (q.1 + f q.2)
      rw [map_add]
      abel
    · rfl
  map_smul' r p := by
    apply Prod.ext
    · change r • p.1 + f (r • p.2) = r • (p.1 + f p.2)
      rw [map_smul, smul_add]
    · rfl

@[simp]
theorem shear_apply (f : Y →ₗ[R] X) (p : X × Y) :
    shear f p = (p.1 + f p.2, p.2) := rfl

@[simp]
theorem shear_symm_apply (f : Y →ₗ[R] X) (p : X × Y) :
    (shear f).symm p = (p.1 - f p.2, p.2) := rfl

/-- Negating the off-diagonal map inverts the shear. -/
theorem shear_symm (f : Y →ₗ[R] X) : (shear f).symm = shear (-f) := by
  apply LinearEquiv.ext
  intro p
  apply Prod.ext
  · change p.1 - f p.2 = p.1 + (-f) p.2
    simp only [LinearMap.neg_apply, sub_eq_add_neg]
  · rfl

end Shear

section Splitting

variable (d₁ : K₁ →ₗ[R] K₀) (d₂ : K₂ →ₗ[R] K₁) (d₃ : K₃ →ₗ[R] K₂)
variable (a : K₃ →ₗ[R] K₁) (b : K₂ →ₗ[R] K₀)
variable (h₁₂ : d₁.comp d₂ = 0) (h₂₃ : d₂.comp d₃ = 0)
variable (hab : d₁.comp a = b.comp d₃)
variable (G : K₃ →ₗ[R] K₂) (H : K₂ →ₗ[R] K₁) (Q : K₁ →ₗ[R] K₀)
variable (ha : a = d₂.comp G - H.comp d₃)
variable (hb : b = Q.comp d₂ - d₁.comp H)

include h₁₂ h₂₃ ha hb in
/-- The signed splitting equations themselves imply compatibility of the coupling. -/
theorem compatible_of_splitting : d₁.comp a = b.comp d₃ := by
  apply LinearMap.ext
  intro v
  have h₁₂Gv : d₁ (d₂ (G v)) = 0 := by
    simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using
      congrArg (fun f : K₂ →ₗ[R] K₀ => f (G v)) h₁₂
  have h₂₃v : d₂ (d₃ v) = 0 := by
    simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using
      congrArg (fun f : K₃ →ₗ[R] K₁ => f v) h₂₃
  simp only [LinearMap.comp_apply, ha, hb, LinearMap.sub_apply, map_sub]
  rw [h₁₂Gv, h₂₃v, map_zero]

include ha in
/-- The source and middle shears remove the incoming off-diagonal block. -/
theorem shear_incoming :
    (shear H).toLinearMap.comp (incoming d₂ d₃ a) =
      (incoming d₂ d₃ 0).comp (shear G).toLinearMap := by
  apply LinearMap.ext
  rintro ⟨u, v⟩
  have hav : a v = d₂ (G v) - H (d₃ v) := by
    simpa only [LinearMap.sub_apply, LinearMap.comp_apply] using
      congrArg (fun f : K₃ →ₗ[R] K₁ => f v) ha
  change shear H (incoming d₂ d₃ a (u, v)) = incoming d₂ d₃ 0 (shear G (u, v))
  simp only [incoming_apply, shear_apply]
  apply Prod.ext
  · change (d₂ u + a v) + H (d₃ v) = d₂ (u + G v) + 0
    rw [hav, map_add]
    abel
  · rfl

include hb in
/-- The middle and target shears remove the outgoing off-diagonal block. -/
theorem shear_outgoing :
    (shear Q).toLinearMap.comp (outgoing d₁ d₂ b) =
      (outgoing d₁ d₂ 0).comp (shear H).toLinearMap := by
  apply LinearMap.ext
  rintro ⟨x, y⟩
  have hby : b y = Q (d₂ y) - d₁ (H y) := by
    simpa only [LinearMap.sub_apply, LinearMap.comp_apply] using
      congrArg (fun f : K₂ →ₗ[R] K₀ => f y) hb
  change shear Q (outgoing d₁ d₂ b (x, y)) = outgoing d₁ d₂ 0 (shear H (x, y))
  simp only [outgoing_apply, shear_apply]
  apply Prod.ext
  · change (d₁ x - b y) + Q (d₂ y) = d₁ (x + H y) - 0
    rw [hby, map_add]
    abel
  · rfl

/-- The shears give an isomorphism of the coupled and uncoupled native short complexes. -/
def splittingIso :
    complex d₁ d₂ d₃ a b h₁₂ h₂₃ hab ≅
      complex d₁ d₂ d₃ 0 0 h₁₂ h₂₃ (by simp) := by
  refine ShortComplex.isoMk (shear G).toModuleIso (shear H).toModuleIso
    (shear Q).toModuleIso ?_ ?_
  · apply ModuleCat.hom_ext
    exact (shear_incoming d₂ d₃ a G H ha).symm
  · apply ModuleCat.hom_ext
    exact (shear_outgoing d₁ d₂ b H Q hb).symm

/-- The splitting induces mathlib's functorial isomorphism on middle homology. -/
noncomputable def splittingHomologyIso :
    (complex d₁ d₂ d₃ a b h₁₂ h₂₃ hab).homology ≅
      (complex d₁ d₂ d₃ 0 0 h₁₂ h₂₃ (by simp)).homology :=
  ShortComplex.homologyMapIso
    (splittingIso d₁ d₂ d₃ a b h₁₂ h₂₃ hab G H Q ha hb)

/-- The same native homology isomorphism, exposed as an equivalence of modules. -/
noncomputable def splittingHomologyLinearEquiv :
    (complex d₁ d₂ d₃ a b h₁₂ h₂₃ hab).homology ≃ₗ[R]
      (complex d₁ d₂ d₃ 0 0 h₁₂ h₂₃ (by simp)).homology :=
  (splittingHomologyIso d₁ d₂ d₃ a b h₁₂ h₂₃ hab G H Q ha hb).toLinearEquiv

end Splitting

section KoszulRegularity

/-- A three-term commuting regular sequence on an `A`-module `M`:
- `F 0` is injective,
- `F 1` is regular modulo `(F 0)`,
- `F 2` is regular modulo `(F 0, F 1)`. -/
structure IsRegularSeq3 {A : Type u} [CommRing A] {M : Type v}
    [AddCommGroup M] [Module A M] (F : Fin 3 → Module.End A M) : Prop where
  comm : ∀ i j, Commute (F i) (F j)
  reg0 : ∀ x : M, F 0 x = 0 → x = 0
  reg1 : ∀ x y : M, F 1 x = F 0 y → ∃ z : M, x = F 0 z
  reg2 : ∀ x y z : M, F 2 x = F 0 y + F 1 z → ∃ u v : M, x = F 0 u + F 1 v

variable {A : Type u} [CommRing A] {M : Type v} [AddCommGroup M] [Module A M]

/-- Canonical 3-term Koszul differential `d₃ : M → M³`, `x ↦ (F₀ x, F₁ x, F₂ x)`. -/
def koszulD3 (F : Fin 3 → Module.End A M) : M →ₗ[A] (Fin 3 → M) :=
  LinearMap.pi ![F 0, F 1, F 2]

/-- Canonical 3-term Koszul differential `d₂ : M³ → M³`,
`(y₀, y₁, y₂) ↦ (F₂ y₁ - F₁ y₂, F₀ y₂ - F₂ y₀, F₁ y₀ - F₀ y₁)`. -/
def koszulD2 (F : Fin 3 → Module.End A M) : (Fin 3 → M) →ₗ[A] (Fin 3 → M) :=
  LinearMap.pi ![
    (F 2).comp (LinearMap.proj 1) - (F 1).comp (LinearMap.proj 2),
    (F 0).comp (LinearMap.proj 2) - (F 2).comp (LinearMap.proj 0),
    (F 1).comp (LinearMap.proj 0) - (F 0).comp (LinearMap.proj 1)]

/-- Canonical 3-term Koszul differential `d₁ : M³ → M`, `(z₀, z₁, z₂) ↦ F₀ z₀ + F₁ z₁ + F₂ z₂`. -/
def koszulD1 (F : Fin 3 → Module.End A M) : (Fin 3 → M) →ₗ[A] M :=
  (F 0).comp (LinearMap.proj 0) + (F 1).comp (LinearMap.proj 1) + (F 2).comp (LinearMap.proj 2)

private lemma comm_apply (F : Fin 3 → Module.End A M)
    (hComm : ∀ i j, Commute (F i) (F j)) (i j : Fin 3) (x : M) :
    F i (F j x) = F j (F i x) :=
  LinearMap.congr_fun (hComm i j).eq x

theorem koszulD1_comp_koszulD2 (F : Fin 3 → Module.End A M)
    (hComm : ∀ i j, Commute (F i) (F j)) :
    (koszulD1 F).comp (koszulD2 F) = 0 := by
  apply LinearMap.ext
  intro y
  change F 0 (F 2 (y 1) - F 1 (y 2)) + F 1 (F 0 (y 2) - F 2 (y 0)) +
      F 2 (F 1 (y 0) - F 0 (y 1)) = 0
  simp only [map_sub]
  rw [comm_apply F hComm 0 2 (y 1), comm_apply F hComm 0 1 (y 2),
      comm_apply F hComm 1 2 (y 0)]
  abel

theorem koszulD2_comp_koszulD3 (F : Fin 3 → Module.End A M)
    (hComm : ∀ i j, Commute (F i) (F j)) :
    (koszulD2 F).comp (koszulD3 F) = 0 := by
  apply LinearMap.ext
  intro x
  funext i
  fin_cases i
  · change F 2 (F 1 x) - F 1 (F 2 x) = 0
    rw [comm_apply F hComm 2 1 x, sub_self]
  · change F 0 (F 2 x) - F 2 (F 0 x) = 0
    rw [comm_apply F hComm 0 2 x, sub_self]
  · change F 1 (F 0 x) - F 0 (F 1 x) = 0
    rw [comm_apply F hComm 1 0 x, sub_self]

/-- Regularity implies Koszul exactness in degree 1: `range d₂ = ker d₁`. -/
theorem koszul_exact_at_1 (F : Fin 3 → Module.End A M) (hReg : IsRegularSeq3 F) :
    LinearMap.range (koszulD2 F) = LinearMap.ker (koszulD1 F) := by
  apply le_antisymm
  · rintro _ ⟨y, rfl⟩
    rw [LinearMap.mem_ker]
    exact LinearMap.congr_fun (koszulD1_comp_koszulD2 F hReg.comm) y
  · intro z hz
    rw [LinearMap.mem_ker] at hz
    change F 0 (z 0) + F 1 (z 1) + F 2 (z 2) = 0 at hz
    have h2 : F 2 (-z 2) = F 0 (z 0) + F 1 (z 1) := by
      rw [map_neg, neg_eq_iff_add_eq_zero, add_comm]
      simpa [add_assoc] using hz
    obtain ⟨u, v, huv⟩ := hReg.reg2 (-z 2) (z 0) (z 1) h2
    let y0 : M := -v
    let y1 : M := u
    have hy2rel : z 2 = F 1 y0 - F 0 y1 := by
      dsimp [y0, y1]
      rw [map_neg]
      have hneg := congrArg Neg.neg huv
      rw [neg_neg] at hneg
      rw [hneg]
      abel
    have hsub1 : F 1 (z 1 + F 2 y0) = F 0 (F 2 y1 - z 0) := by
      have hz' := hz
      rw [hy2rel, map_sub, comm_apply F hReg.comm 2 1 y0, comm_apply F hReg.comm 2 0 y1] at hz'
      have hsum : F 1 (z 1 + F 2 y0) - F 0 (F 2 y1 - z 0) = 0 := by
        rw [map_add, map_sub]
        abel_nf at hz' ⊢
        exact hz'
      exact sub_eq_zero.mp hsum
    obtain ⟨y2, hy2⟩ := hReg.reg1 (z 1 + F 2 y0) (F 2 y1 - z 0) hsub1
    have hy1rel : z 1 = F 0 y2 - F 2 y0 := by
      exact eq_sub_of_add_eq hy2
    have hsub0 : F 0 (z 0 - (F 2 y1 - F 1 y2)) = 0 := by
      have hz' := hz
      rw [hy1rel, hy2rel, map_sub, map_sub,
        comm_apply F hReg.comm 1 2 y0, comm_apply F hReg.comm 2 1 y0,
        comm_apply F hReg.comm 1 0 y2, comm_apply F hReg.comm 2 0 y1] at hz'
      rw [map_sub, map_sub]
      abel_nf at hz' ⊢
      exact hz'
    have hy0rel : z 0 = F 2 y1 - F 1 y2 := sub_eq_zero.mp (hReg.reg0 _ hsub0)
    refine ⟨![y0, y1, y2], ?_⟩
    funext i
    fin_cases i
    · exact hy0rel.symm
    · exact hy1rel.symm
    · exact hy2rel.symm

/-- Regularity implies Koszul exactness in degree 2: `range d₃ = ker d₂`. -/
theorem koszul_exact_at_2 (F : Fin 3 → Module.End A M) (hReg : IsRegularSeq3 F) :
    LinearMap.range (koszulD3 F) = LinearMap.ker (koszulD2 F) := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker]
    exact LinearMap.congr_fun (koszulD2_comp_koszulD3 F hReg.comm) x
  · intro y hy
    rw [LinearMap.mem_ker] at hy
    have h0 : F 2 (y 1) - F 1 (y 2) = 0 := congrFun hy 0
    have h1 : F 0 (y 2) - F 2 (y 0) = 0 := congrFun hy 1
    have h2 : F 1 (y 0) - F 0 (y 1) = 0 := congrFun hy 2
    obtain ⟨x, hx0⟩ := hReg.reg1 (y 0) (y 1) (sub_eq_zero.mp h2)
    have hx1 : y 1 = F 1 x := by
      have hk : F 0 (y 1 - F 1 x) = 0 := by
        rw [map_sub, ← comm_apply F hReg.comm 1 0 x, ← hx0]
        exact sub_eq_zero.mpr (sub_eq_zero.mp h2).symm
      exact sub_eq_zero.mp (hReg.reg0 _ hk)
    have hx2 : y 2 = F 2 x := by
      have hk : F 0 (y 2 - F 2 x) = 0 := by
        rw [map_sub, ← comm_apply F hReg.comm 2 0 x, ← hx0]
        exact h1
      exact sub_eq_zero.mp (hReg.reg0 _ hk)
    refine ⟨x, ?_⟩
    funext i
    fin_cases i
    · exact hx0.symm
    · exact hx1.symm
    · exact hx2.symm

/-- Any regular sequence `F` automatically drives exactness of any compatible
triangular extension built over `(koszulD1 F, koszulD2 F, koszulD3 F)`. -/
theorem koszul_triangular_exact_of_regular (F : Fin 3 → Module.End A M) (hReg : IsRegularSeq3 F)
    (a : M →ₗ[A] (Fin 3 → M)) (b : (Fin 3 → M) →ₗ[A] M)
    (hab : (koszulD1 F).comp a = b.comp (koszulD3 F)) :
    (complex (koszulD1 F) (koszulD2 F) (koszulD3 F) a b
      (koszulD1_comp_koszulD2 F hReg.comm)
      (koszulD2_comp_koszulD3 F hReg.comm) hab).Exact :=
  exact (koszulD1 F) (koszulD2 F) (koszulD3 F) a b
    (koszulD1_comp_koszulD2 F hReg.comm) (koszulD2_comp_koszulD3 F hReg.comm) hab
    (koszul_exact_at_1 F hReg) (koszul_exact_at_2 F hReg)

theorem koszul_triangular_homology_isZero_of_regular (F : Fin 3 → Module.End A M)
    (hReg : IsRegularSeq3 F) (a : M →ₗ[A] (Fin 3 → M)) (b : (Fin 3 → M) →ₗ[A] M)
    (hab : (koszulD1 F).comp a = b.comp (koszulD3 F)) :
    IsZero (complex (koszulD1 F) (koszulD2 F) (koszulD3 F) a b
      (koszulD1_comp_koszulD2 F hReg.comm)
      (koszulD2_comp_koszulD3 F hReg.comm) hab).homology :=
  (ShortComplex.exact_iff_isZero_homology _).mp
    (koszul_triangular_exact_of_regular F hReg a b hab)

end KoszulRegularity

section AlgebraicDual

variable {R : Type u} [CommRing R]
variable {K₀ K₁ K₂ K₃ : Type v}
variable [AddCommGroup K₀] [AddCommGroup K₁] [AddCommGroup K₂] [AddCommGroup K₃]
variable [Module R K₀] [Module R K₁] [Module R K₂] [Module R K₃]

theorem dual_comp_zero {X Y Z : Type v}
    [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [Module R X] [Module R Y] [Module R Z]
    {f : Y →ₗ[R] Z} {g : X →ₗ[R] Y} (h : f.comp g = 0) :
    g.dualMap.comp f.dualMap = 0 := by
  ext φ x
  have hx := congrArg (fun m : X →ₗ[R] Z => m x) h
  simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hx
  simp [hx]

theorem dual_compatible
    (d₁ : K₁ →ₗ[R] K₀) (d₃ : K₃ →ₗ[R] K₂)
    (a : K₃ →ₗ[R] K₁) (b : K₂ →ₗ[R] K₀)
    (hab : d₁.comp a = b.comp d₃) :
    d₃.dualMap.comp b.dualMap = a.dualMap.comp d₁.dualMap := by
  ext φ x
  have hx := congrArg (fun m : K₃ →ₗ[R] K₀ => m x) hab
  simp only [LinearMap.comp_apply] at hx ⊢
  simp [hx]

/-- Contravariant algebraic-dual triangular complex on `Module.Dual R Kᵢ`.
This uses `LinearMap.dualMap`; no inner product or Hilbert adjoint is assumed. -/
def dualComplex (d₁ : K₁ →ₗ[R] K₀) (d₂ : K₂ →ₗ[R] K₁) (d₃ : K₃ →ₗ[R] K₂)
    (a : K₃ →ₗ[R] K₁) (b : K₂ →ₗ[R] K₀)
    (h₁₂ : d₁.comp d₂ = 0) (h₂₃ : d₂.comp d₃ = 0)
    (hab : d₁.comp a = b.comp d₃) :
    ShortComplex (ModuleCat R) :=
  complex d₃.dualMap d₂.dualMap d₁.dualMap b.dualMap a.dualMap
    (dual_comp_zero h₂₃) (dual_comp_zero h₁₂) (dual_compatible d₁ d₃ a b hab)

/-- Signed splitting equations transfer contravariantly to the algebraic-dual
complex, giving an explicit isomorphism to the uncoupled dual complex. -/
def dual_splittingIso
    (d₁ : K₁ →ₗ[R] K₀) (d₂ : K₂ →ₗ[R] K₁) (d₃ : K₃ →ₗ[R] K₂)
    (a : K₃ →ₗ[R] K₁) (b : K₂ →ₗ[R] K₀)
    (h₁₂ : d₁.comp d₂ = 0) (h₂₃ : d₂.comp d₃ = 0)
    (hab : d₁.comp a = b.comp d₃)
    (G : K₃ →ₗ[R] K₂) (H : K₂ →ₗ[R] K₁) (Q : K₁ →ₗ[R] K₀)
    (ha : a = d₂.comp G - H.comp d₃)
    (hb : b = Q.comp d₂ - d₁.comp H) :
    dualComplex d₁ d₂ d₃ a b h₁₂ h₂₃ hab ≅
      complex d₃.dualMap d₂.dualMap d₁.dualMap 0 0
        (dual_comp_zero h₂₃) (dual_comp_zero h₁₂) (by simp) := by
  have hbaDual : b.dualMap = d₂.dualMap.comp Q.dualMap - H.dualMap.comp d₁.dualMap := by
    ext φ x
    have hx := congrArg (fun m : K₂ →ₗ[R] K₀ => m x) hb
    simp only [LinearMap.sub_apply, LinearMap.comp_apply] at hx ⊢
    simp [hx, map_sub]
  have haDual : a.dualMap = G.dualMap.comp d₂.dualMap - d₃.dualMap.comp H.dualMap := by
    ext φ x
    have hx := congrArg (fun m : K₃ →ₗ[R] K₁ => m x) ha
    simp only [LinearMap.sub_apply, LinearMap.comp_apply] at hx ⊢
    simp [hx, map_sub]
  exact splittingIso d₃.dualMap d₂.dualMap d₁.dualMap b.dualMap a.dualMap
    (dual_comp_zero h₂₃) (dual_comp_zero h₁₂) (dual_compatible d₁ d₃ a b hab)
    Q.dualMap H.dualMap G.dualMap hbaDual haDual

noncomputable def dual_splittingHomologyIso
    (d₁ : K₁ →ₗ[R] K₀) (d₂ : K₂ →ₗ[R] K₁) (d₃ : K₃ →ₗ[R] K₂)
    (a : K₃ →ₗ[R] K₁) (b : K₂ →ₗ[R] K₀)
    (h₁₂ : d₁.comp d₂ = 0) (h₂₃ : d₂.comp d₃ = 0)
    (hab : d₁.comp a = b.comp d₃)
    (G : K₃ →ₗ[R] K₂) (H : K₂ →ₗ[R] K₁) (Q : K₁ →ₗ[R] K₀)
    (ha : a = d₂.comp G - H.comp d₃)
    (hb : b = Q.comp d₂ - d₁.comp H) :
    (dualComplex d₁ d₂ d₃ a b h₁₂ h₂₃ hab).homology ≅
      (complex d₃.dualMap d₂.dualMap d₁.dualMap 0 0
        (dual_comp_zero h₂₃) (dual_comp_zero h₁₂) (by simp)).homology :=
  ShortComplex.homologyMapIso
    (dual_splittingIso d₁ d₂ d₃ a b h₁₂ h₂₃ hab G H Q ha hb)

end AlgebraicDual

section ShearCircuit

variable {R : Type u} [Ring R]
variable {X Y : Type v} [AddCommGroup X] [AddCommGroup Y] [Module R X] [Module R Y]

theorem shear_zero :
    shear (0 : Y →ₗ[R] X) = LinearEquiv.refl R (X × Y) := by
  apply LinearEquiv.ext
  intro p
  simp

/-- Composition of two linear shears is the shear of the sum of their maps. -/
theorem shear_trans (f g : Y →ₗ[R] X) :
    (shear f).trans (shear g) = shear (f + g) := by
  apply LinearEquiv.ext
  intro p
  apply Prod.ext
  · change (p.1 + f p.2) + g p.2 = p.1 + (f + g) p.2
    simp only [LinearMap.add_apply, add_assoc]
  · rfl

/-- Finite list of linear shears acting on the product module. -/
def shearCircuit : List (Y →ₗ[R] X) → (X × Y) ≃ₗ[R] (X × Y)
  | [] => LinearEquiv.refl R (X × Y)
  | f :: fs => (shear f).trans (shearCircuit fs)

@[simp] theorem shearCircuit_nil :
    shearCircuit ([] : List (Y →ₗ[R] X)) = LinearEquiv.refl R (X × Y) := rfl

@[simp] theorem shearCircuit_cons (f : Y →ₗ[R] X) (fs : List (Y →ₗ[R] X)) :
    shearCircuit (f :: fs) = (shear f).trans (shearCircuit fs) := rfl

/-- A finite list of linear shears equals one shear along the sum of its maps. -/
theorem shearCircuit_eq_shear_sum (L : List (Y →ₗ[R] X)) :
    shearCircuit L = shear L.sum := by
  induction L with
  | nil => simp [shear_zero]
  | cons f fs ih =>
      simp only [shearCircuit_cons, List.sum_cons, ih, shear_trans]

theorem shearCircuit_append (L₁ L₂ : List (Y →ₗ[R] X)) :
    shearCircuit (L₁ ++ L₂) = (shearCircuit L₁).trans (shearCircuit L₂) := by
  rw [shearCircuit_eq_shear_sum, shearCircuit_eq_shear_sum, shearCircuit_eq_shear_sum,
    List.sum_append, shear_trans]

/-- Splitting isomorphism transfers exactness equivalence between coupled and uncoupled complexes. -/
theorem exact_iff_of_splittingIso
    {K₀ K₁ K₂ K₃ : Type v}
    [AddCommGroup K₀] [AddCommGroup K₁] [AddCommGroup K₂] [AddCommGroup K₃]
    [Module R K₀] [Module R K₁] [Module R K₂] [Module R K₃]
    (d₁ : K₁ →ₗ[R] K₀) (d₂ : K₂ →ₗ[R] K₁) (d₃ : K₃ →ₗ[R] K₂)
    (a : K₃ →ₗ[R] K₁) (b : K₂ →ₗ[R] K₀)
    (h₁₂ : d₁.comp d₂ = 0) (h₂₃ : d₂.comp d₃ = 0)
    (hab : d₁.comp a = b.comp d₃)
    (G : K₃ →ₗ[R] K₂) (H : K₂ →ₗ[R] K₁) (Q : K₁ →ₗ[R] K₀)
    (ha : a = d₂.comp G - H.comp d₃)
    (hb : b = Q.comp d₂ - d₁.comp H) :
    (complex d₁ d₂ d₃ a b h₁₂ h₂₃ hab).Exact ↔
      (complex d₁ d₂ d₃ 0 0 h₁₂ h₂₃ (by simp)).Exact := by
  rw [ShortComplex.exact_iff_isZero_homology, ShortComplex.exact_iff_isZero_homology]
  exact Iso.isZero_iff (splittingHomologyIso d₁ d₂ d₃ a b h₁₂ h₂₃ hab G H Q ha hb)

end ShearCircuit

end InfoGeometry.TriangularShortComplex
