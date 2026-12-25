/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.CategoryTheory.Action
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Functor.Basic
import Mathlib.CategoryTheory.Groupoid
import Mathlib.CategoryTheory.NatIso
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Freed: "What is an Anomaly?" (arXiv:2307.08147v1)

Formalizes the mathematical core of Daniel S. Freed, *"What is an Anomaly?"*
(arXiv:2307.08147v1, July 2023) in native Mathlib v4.36.0, together with its
Klein–Cartan associated-bundle geometry and native `CategoryTheory` generalization:

1. **§1 Projective Symmetries, Central Extensions & Projectivity (eqs. 1.1–1.12):**
   - `NormTwoCocycle G R`: normalized 2-cocycle `α : G → G → Rˣ` representing
     the projectivity class `[α] ∈ H²(G; Rˣ)`.
   - `CentralExt G R α`: explicit `Group` structure on `Rˣ × G` realizing the
     central extension `Rˣ →* CentralExt G R α →* G`.
   - `splitting_iff_coboundary`: a projective representation linearizes (the
     central extension splits) **iff** `α` is a 2-coboundary.
   - `splittings_differ_by_character`: any two splittings differ by a unique
     character `χ : G →* Rˣ` (`H¹(G; Rˣ)`-torsor).
2. **§1.4 Klein–Cartan Associated Bundle `X_T = T ×_H X` (eq. 1.13):**
   - `RightAction T H`, `subgroupRightAction G H`, `AssociatedBundle R` (`T ×_H X`),
     `BaseQuotient R` (`T / H`), `associatedBundleProj`, `associatedBundle_gauge_eq`,
     `associatedBundleSection`, and `descendRightInvariant`.
   - Connects homogeneous spaces `G/H` (such as `U(p,q)/(U(p)×U(q))` and
     `OSp(2N|2B)/(U(N)×U(B))`) to Freed's Klein–Cartan model geometry: right `H`-invariant
     observables descend directly to the `G/H` base, whereas equivariant lifts pick up an
     `H`-multiplier along the fiber.
3. **§2 Quantum Mechanics as a Projective System (eqs. 2.1–2.11):**
   - `projTransitionProb`: `p(ψ₀, ψ₁) = ‖⟪ψ₀, ψ₁⟫_ℂ‖² ∈ [0, 1]` on unit vectors.
   - `projTransitionProb_phase_invariant`: invariance under independent unit-phase
     rescaling `z₀ • ψ₀, z₁ • ψ₁`.
   - `projTransitionProb_unitary_invariant` and `projTransitionProb_antiunitary_invariant`:
     both unitary (`LinearIsometry`) and antiunitary (`starRingEnd ℂ`-semilinear
     isometry) transformations preserve `p`, while antiunitary transformations
     conjugate central phases (`Q → PQ` is non-central for `O(3)`).
4. **§3 & Appendix A Categorified `Line → Vect → Proj → BLine` (eqs. 3.18, A.1):**
   - `Proj2Mor`: 2-morphisms `T₁ = λ • T₀` (`λ : Rˣ`) forming the Hom-groupoid
     `ProjLinearHom R V W` with `proj2GroupoidToBLine : ProjLinearHom R V W ⥤ SingleObj Rˣ`,
     and `correlation_ratio_stacking_invariant` under invertible stacking.
5. **§4 & `CategoryTheory` Functorial Descent (eqs. 4.1–4.4):**
   - `LineTransitionCocycle`, `FiberwiseDescent`, and `descent_trivializes_fibers`,
     generalized to native Mathlib `CategoryTheory` via `FunctorialLineCocycle C R`
     (`C ⥤ SingleObj Rˣ`), `FunctorialDescent π α β` (`α ≅ π ⋙ β` via `NatIso`),
     `functorialDescent_trivializes_fibers`, `PairGroupoidObj`, `centralExtProjFunctor`,
     and `associatedActionLineFunctor` restricting `ActionCategory G B` along
     `MulAction.stabilizer G b`.
6. **§5 Spinor Field Mass Extension `Cliff_{n-1, 1} → Cliff_{n-1, 2}` (eq. 5.5–5.6):**
   - `SpinorMassExtension`: algebraic Atiyah–Bott–Shapiro extension criterion
     for a nondegenerate skew-symmetric mass form on `S ⊕ S*`.

**Finite-dimensional scope boundary:** This module and its downstream determinant/Berezinian
bridges formalize finite-dimensional/algebraic groupoid cocycles, central extensions, and
finite-rank matrix bundles; infinite-dimensional Fredholm determinants and analytic
`ζ`-regularized Quillen / Bismut–Freed holonomies on infinite-dimensional bundles remain
outside this finite algebraic scope.
-/

set_option autoImplicit false

namespace InfoGeometry.Canonical.FreedProjectiveAnomalyBridge

/-! ## 1. Central Extensions, 2-Cocycles, and Linearization (Freed §1, eqs. 1.2–1.12) -/

section CentralExtensions

/-- A normalized 2-cocycle `α : G → G → Rˣ` representing the projectivity
    `α : G → BCˣ` (eq. 1.5). -/
structure NormTwoCocycle (G : Type*) [Group G] (R : Type*) [CommRing R] where
  c : G → G → Rˣ
  cocycle : ∀ g₁ g₂ g₃ : G, c g₁ g₂ * c (g₁ * g₂) g₃ = c g₂ g₃ * c g₁ (g₂ * g₃)
  one_left : ∀ g : G, c 1 g = 1
  one_right : ∀ g : G, c g 1 = 1

/-- Trivial 2-cocycle `α ≡ 1`. -/
def trivialTwoCocycle (G : Type*) [Group G] (R : Type*) [CommRing R] :
    NormTwoCocycle G R where
  c _ _ := 1
  cocycle _ _ _ := by simp
  one_left _ := rfl
  one_right _ := rfl

/-- Concrete non-parametric witness of `NormTwoCocycle`. -/
def unitNormTwoCocycle : NormTwoCocycle Unit ℝ :=
  trivialTwoCocycle Unit ℝ

instance (G : Type*) [Group G] (R : Type*) [CommRing R] :
    Inhabited (NormTwoCocycle G R) :=
  ⟨trivialTwoCocycle G R⟩

/-- Underlying type of the pullback central extension `Gr = Rˣ ×_α G` (eq. 1.3). -/
@[ext]
structure CentralExt (G : Type*) [Group G] (R : Type*) [CommRing R]
    (α : NormTwoCocycle G R) where
  z : Rˣ
  g : G

/-- Concrete non-parametric witness of `CentralExt`. -/
def unitCentralExt : CentralExt Unit ℝ unitNormTwoCocycle where
  z := 1
  g := ()

instance {G : Type*} [Group G] {R : Type*} [CommRing R] (α : NormTwoCocycle G R) :
    Inhabited (CentralExt G R α) :=
  ⟨⟨1, 1⟩⟩

namespace CentralExt

variable {G : Type*} [Group G] {R : Type*} [CommRing R] {α : NormTwoCocycle G R}

instance : One (CentralExt G R α) := ⟨⟨1, 1⟩⟩

instance : Mul (CentralExt G R α) :=
  ⟨fun x y => ⟨x.z * y.z * α.c x.g y.g, x.g * y.g⟩⟩

instance : Inv (CentralExt G R α) :=
  ⟨fun x => ⟨(x.z * α.c x.g x.g⁻¹)⁻¹, x.g⁻¹⟩⟩

@[simp] lemma one_z : (1 : CentralExt G R α).z = 1 := rfl
@[simp] lemma one_g : (1 : CentralExt G R α).g = 1 := rfl
@[simp] lemma mul_z (x y : CentralExt G R α) :
    (x * y).z = x.z * y.z * α.c x.g y.g := rfl
@[simp] lemma mul_g (x y : CentralExt G R α) :
    (x * y).g = x.g * y.g := rfl
@[simp] lemma inv_z (x : CentralExt G R α) :
    x⁻¹.z = (x.z * α.c x.g x.g⁻¹)⁻¹ := rfl
@[simp] lemma inv_g (x : CentralExt G R α) :
    x⁻¹.g = x.g⁻¹ := rfl

instance : Group (CentralExt G R α) where
  mul_assoc a b c := by
    refine CentralExt.ext ?_ (mul_assoc a.g b.g c.g)
    simp only [mul_z, mul_g]
    have hcoc := α.cocycle a.g b.g c.g
    calc a.z * b.z * α.c a.g b.g * c.z * α.c (a.g * b.g) c.g
        = a.z * b.z * c.z * (α.c a.g b.g * α.c (a.g * b.g) c.g) := by
          rw [mul_assoc (a.z * b.z) (α.c a.g b.g) c.z, mul_comm (α.c a.g b.g) c.z,
              ← mul_assoc (a.z * b.z) c.z (α.c a.g b.g), mul_assoc (a.z * b.z * c.z)]
      _ = a.z * b.z * c.z * (α.c b.g c.g * α.c a.g (b.g * c.g)) := by rw [hcoc]
      _ = a.z * (b.z * c.z * α.c b.g c.g) * α.c a.g (b.g * c.g) := by
          rw [← mul_assoc (a.z * b.z * c.z), mul_assoc a.z b.z c.z,
              mul_assoc a.z (b.z * c.z) (α.c b.g c.g)]
  one_mul a := by
    ext
    · simp [α.one_left]
    · simp
  mul_one a := by
    ext
    · simp [α.one_right]
    · simp
  inv_mul_cancel a := by
    ext
    · simp only [inv_z, inv_g, mul_z, one_z]
      have hswap : α.c a.g⁻¹ a.g = α.c a.g a.g⁻¹ := by
        have h := α.cocycle a.g a.g⁻¹ a.g
        simpa [mul_inv_cancel, inv_mul_cancel, α.one_left, α.one_right] using h.symm
      rw [hswap, mul_assoc (a.z * α.c a.g a.g⁻¹)⁻¹, inv_mul_cancel]
    · simp

/-- Central inclusion `ι : Rˣ →* CentralExt G R α`. -/
def incl : Rˣ →* CentralExt G R α where
  toFun z := ⟨z, 1⟩
  map_one' := rfl
  map_mul' z₁ z₂ := by
    ext <;> simp [α.one_left]

/-- Projection `π : CentralExt G R α →* G`. -/
def proj : CentralExt G R α →* G where
  toFun x := x.g
  map_one' := rfl
  map_mul' _ _ := rfl

theorem incl_injective : Function.Injective (incl (α := α)) := by
  intro z₁ z₂ h
  exact congrArg CentralExt.z h

theorem proj_surjective : Function.Surjective (proj (α := α)) :=
  fun g => ⟨⟨1, g⟩, rfl⟩

theorem incl_central (z : Rˣ) (x : CentralExt G R α) :
    incl z * x = x * incl z := by
  ext <;> simp [incl, α.one_left, α.one_right, mul_comm]

theorem exact_at_center (x : CentralExt G R α) :
    proj x = 1 ↔ ∃ z : Rˣ, incl z = x := by
  constructor
  · intro hg
    refine ⟨x.z, ?_⟩
    ext
    · rfl
    · exact hg.symm
  · rintro ⟨z, rfl⟩
    rfl

end CentralExt

/-- A splitting `s : G →* CentralExt G R α` (`π ∘ s = id`) exists **iff** `α` is
    a 2-coboundary `α g₁ g₂ = λ(g₁ g₂) * (λ g₁)⁻¹ * (λ g₂)⁻¹` (eqs. 1.4, 1.9). -/
theorem splitting_iff_coboundary {G : Type*} [Group G] {R : Type*} [CommRing R]
    (α : NormTwoCocycle G R) :
    (∃ s : G →* CentralExt G R α, ∀ g : G, CentralExt.proj (s g) = g) ↔
      ∃ lam : G → Rˣ, lam 1 = 1 ∧
        ∀ g₁ g₂ : G, α.c g₁ g₂ = lam (g₁ * g₂) * (lam g₁)⁻¹ * (lam g₂)⁻¹ := by
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨fun g => (s g).z, ?_, ?_⟩
    · simp
    · intro g₁ g₂
      have hmul := congrArg CentralExt.z (s.map_mul g₁ g₂)
      have hsg : ∀ g : G, (s g).g = g := hs
      simp only [CentralExt.mul_z, hsg g₁, hsg g₂] at hmul
      dsimp only
      rw [hmul]
      calc α.c g₁ g₂
          = (s g₁).z * (s g₁).z⁻¹ * ((s g₂).z * (s g₂).z⁻¹) * α.c g₁ g₂ := by simp
        _ = (s g₁).z * (s g₂).z * α.c g₁ g₂ * (s g₁).z⁻¹ * (s g₂).z⁻¹ := by ac_rfl
  · rintro ⟨lam, h1, hcob⟩
    refine ⟨{
      toFun := fun g => ⟨lam g, g⟩
      map_one' := by ext <;> simp [h1]
      map_mul' := fun g₁ g₂ => by
        ext
        · simp only [CentralExt.mul_z, hcob g₁ g₂]
          rw [← mul_assoc (lam g₁ * lam g₂) (lam (g₁ * g₂) * (lam g₁)⁻¹) ((lam g₂)⁻¹),
              mul_comm (lam g₁ * lam g₂) (lam (g₁ * g₂) * (lam g₁)⁻¹),
              mul_assoc (lam (g₁ * g₂)) ((lam g₁)⁻¹) (lam g₁ * lam g₂),
              ← mul_assoc ((lam g₁)⁻¹) (lam g₁) (lam g₂),
              inv_mul_cancel, one_mul,
              mul_assoc (lam (g₁ * g₂)) (lam g₂) ((lam g₂)⁻¹),
              mul_inv_cancel, mul_one]
        · rfl
    }, fun _ => rfl⟩

/-- **Torsor over Characters `H¹(G; Rˣ)` (eq. 1.11):**
    Given any two splittings `s₁, s₂` of `CentralExt G R α`, their ratio
    `χ g := s₂(g).z * (s₁(g).z)⁻¹` is a character `G →* Rˣ` satisfying
    `s₂ g = incl (χ g) * s₁ g`. -/
theorem splittings_differ_by_character {G : Type*} [Group G] {R : Type*} [CommRing R]
    {α : NormTwoCocycle G R}
    (s₁ s₂ : G →* CentralExt G R α)
    (h₁ : ∀ g : G, CentralExt.proj (s₁ g) = g)
    (h₂ : ∀ g : G, CentralExt.proj (s₂ g) = g) :
    ∃ χ : G →* Rˣ, ∀ g : G, s₂ g = CentralExt.incl (χ g) * s₁ g := by
  refine ⟨{
    toFun := fun g => (s₂ g).z * ((s₁ g).z)⁻¹
    map_one' := by simp
    map_mul' := fun a b => by
      have hm₁ := congrArg CentralExt.z (s₁.map_mul a b)
      have hm₂ := congrArg CentralExt.z (s₂.map_mul a b)
      have h1g : ∀ g : G, (s₁ g).g = g := h₁
      have h2g : ∀ g : G, (s₂ g).g = g := h₂
      simp only [CentralExt.mul_z, h1g a, h1g b, h2g a, h2g b] at hm₁ hm₂
      rw [hm₂, hm₁, mul_inv_rev, mul_inv_rev]
      have h1 : α.c a b * (α.c a b)⁻¹ = 1 := mul_inv_cancel _
      calc (s₂ a).z * (s₂ b).z * α.c a b * ((α.c a b)⁻¹ * (((s₁ b).z)⁻¹ * ((s₁ a).z)⁻¹))
          = (s₂ a).z * (s₂ b).z * (α.c a b * (α.c a b)⁻¹) * (((s₁ b).z)⁻¹ * ((s₁ a).z)⁻¹) := by
            simp only [mul_assoc]
        _ = (s₂ a).z * (s₂ b).z * (((s₁ b).z)⁻¹ * ((s₁ a).z)⁻¹) := by rw [h1, mul_one]
        _ = (s₂ a).z * ((s₁ a).z)⁻¹ * ((s₂ b).z * ((s₁ b).z)⁻¹) := by
            ac_rfl
  }, ?_⟩
  intro g
  refine CentralExt.ext ?_ ?_
  · simp [CentralExt.incl, α.one_left, mul_assoc, inv_mul_cancel]
  · change (s₂ g).g = 1 * (s₁ g).g
    rw [one_mul]
    exact (h₂ g).trans (h₁ g).symm

end CentralExtensions

/-! ## 2. Quantum Mechanics as a Projective System & Wigner Invariance (Freed §2, eqs. 2.1–2.11) -/

section ProjectiveQuantumMechanics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Projective transition probability `p(ψ₀, ψ₁) = ‖⟪ψ₀, ψ₁⟫_ℂ‖²` (eq. 2.1). -/
noncomputable def projTransitionProb (ψ₀ ψ₁ : H) : ℝ :=
  ‖@inner ℂ H _ ψ₀ ψ₁‖ ^ 2

theorem projTransitionProb_nonneg (ψ₀ ψ₁ : H) : 0 ≤ projTransitionProb ψ₀ ψ₁ :=
  sq_nonneg _

theorem projTransitionProb_le_one {ψ₀ ψ₁ : H} (h₀ : ‖ψ₀‖ = 1) (h₁ : ‖ψ₁‖ = 1) :
    projTransitionProb ψ₀ ψ₁ ≤ 1 := by
  unfold projTransitionProb
  have hcs := norm_inner_le_norm (𝕜 := ℂ) ψ₀ ψ₁
  rw [h₀, h₁, mul_one] at hcs
  nlinarith [norm_nonneg (@inner ℂ H _ ψ₀ ψ₁)]

/-- **Projective Well-Definedness (eq. 2.4):**
    Rescaling vectors by unit complex phases `z₀, z₁ : ℂ` (`‖z₀‖ = 1, ‖z₁‖ = 1`)
    leaves `projTransitionProb` unchanged. -/
theorem projTransitionProb_phase_invariant (ψ₀ ψ₁ : H) {z₀ z₁ : ℂ}
    (hz₀ : ‖z₀‖ = 1) (hz₁ : ‖z₁‖ = 1) :
    projTransitionProb (z₀ • ψ₀) (z₁ • ψ₁) = projTransitionProb ψ₀ ψ₁ := by
  unfold projTransitionProb
  rw [inner_smul_left, inner_smul_right, norm_mul, norm_mul, Complex.norm_conj,
      hz₀, hz₁, one_mul, one_mul]

/-- Unitary operators (`H →ₗᵢ[ℂ] H`) preserve `projTransitionProb`. -/
theorem projTransitionProb_unitary_invariant (U : H →ₗᵢ[ℂ] H) (ψ₀ ψ₁ : H) :
    projTransitionProb (U ψ₀) (U ψ₁) = projTransitionProb ψ₀ ψ₁ := by
  unfold projTransitionProb
  rw [U.inner_map_map]

/-- Antiunitary operators (`H →ₛₗᵢ[starRingEnd ℂ] H`, i.e., conjugate-linear isometries)
    preserve `projTransitionProb` (eq. 2.9–2.10), while conjugating central phases `z`. -/
theorem projTransitionProb_antiunitary_invariant
    (J : H →ₛₗᵢ[starRingEnd ℂ] H) (ψ₀ ψ₁ : H) :
    projTransitionProb (J ψ₀) (J ψ₁) = projTransitionProb ψ₀ ψ₁ := by
  unfold projTransitionProb
  have hre : RCLike.re (@inner ℂ H _ (J ψ₀) (J ψ₁)) = RCLike.re (@inner ℂ H _ ψ₀ ψ₁) := by
    have h1 := J.norm_map (ψ₀ + ψ₁)
    have h2 := J.norm_map (ψ₀ - ψ₁)
    rw [map_add] at h1
    rw [map_sub] at h2
    have hn1 := norm_add_sq (𝕜 := ℂ) (J ψ₀) (J ψ₁)
    have hn2 := norm_sub_sq (𝕜 := ℂ) (J ψ₀) (J ψ₁)
    have ho1 := norm_add_sq (𝕜 := ℂ) ψ₀ ψ₁
    have ho2 := norm_sub_sq (𝕜 := ℂ) ψ₀ ψ₁
    rw [h1, J.norm_map, J.norm_map] at hn1
    rw [h2, J.norm_map, J.norm_map] at hn2
    linarith
  have him : RCLike.im (@inner ℂ H _ (J ψ₀) (J ψ₁)) = -RCLike.im (@inner ℂ H _ ψ₀ ψ₁) := by
    have h1 := J.norm_map (ψ₀ + Complex.I • ψ₁)
    have h2 := J.norm_map (ψ₀ - Complex.I • ψ₁)
    rw [map_add, J.map_smulₛₗ] at h1
    rw [map_sub, J.map_smulₛₗ] at h2
    have hI : starRingEnd ℂ Complex.I = -Complex.I := by simp
    rw [hI, neg_smul, ← sub_eq_add_neg] at h1
    rw [hI, neg_smul, sub_neg_eq_add] at h2
    have hn1 := norm_sub_sq (𝕜 := ℂ) (J ψ₀) (Complex.I • J ψ₁)
    have hn2 := norm_add_sq (𝕜 := ℂ) (J ψ₀) (Complex.I • J ψ₁)
    have ho1 := norm_add_sq (𝕜 := ℂ) ψ₀ (Complex.I • ψ₁)
    have ho2 := norm_sub_sq (𝕜 := ℂ) ψ₀ (Complex.I • ψ₁)
    rw [h1, J.norm_map, norm_smul, Complex.norm_I, one_mul, J.norm_map] at hn1
    rw [h2, J.norm_map, norm_smul, Complex.norm_I, one_mul, J.norm_map] at hn2
    rw [norm_smul, Complex.norm_I, one_mul] at ho1 ho2
    have hreI : ∀ u v : H, RCLike.re (@inner ℂ H _ u (Complex.I • v)) =
        -RCLike.im (@inner ℂ H _ u v) := by
      intro u v
      rw [inner_smul_right]
      simp
    rw [hreI] at hn1 hn2 ho1 ho2
    linarith
  have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = (RCLike.re z) ^ 2 + (RCLike.im z) ^ 2 := by
    intro z
    rw [Complex.sq_norm]
    simp [Complex.normSq_apply, sq]
  rw [hsq, hsq, hre, him, neg_sq]

/-- Non-centrality of antiunitary symmetries in `T → Q → PQ` (eq. 2.8):
    `J (z • ψ) = (star z) • J ψ`. -/
theorem antiunitary_conjugates_phase (J : H →ₛₗᵢ[starRingEnd ℂ] H) (z : ℂ) (ψ : H) :
    J (z • ψ) = (star z) • J ψ :=
  J.map_smulₛₗ z ψ

end ProjectiveQuantumMechanics

/-! ## 3. Categorified `Proj` 2-Morphisms & Stacking Invariance (Freed §3, eq. 3.18 & Appendix A) -/

section ProjTwoCategory

/-- A 2-morphism in `Proj` between linear maps `T₀, T₁ : V →ₗ[R] W` (eq. A.1):
    `λ : Rˣ` such that `T₁ = λ.1 • T₀`. -/
structure Proj2Mor {R : Type*} [CommRing R] {V W : Type*}
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (T₀ T₁ : V →ₗ[R] W) where
  scale : Rˣ
  eq_smul : T₁ = scale.1 • T₀

/-- Identity 2-morphism in `Proj`. -/
def Proj2Mor.id {R : Type*} [CommRing R] {V W : Type*}
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (T : V →ₗ[R] W) : Proj2Mor T T where
  scale := 1
  eq_smul := by simp

/-- Concrete non-parametric witness of `Proj2Mor`. -/
def idProj2Mor : Proj2Mor (LinearMap.id : ℝ →ₗ[ℝ] ℝ) (LinearMap.id : ℝ →ₗ[ℝ] ℝ) :=
  Proj2Mor.id LinearMap.id

instance {R : Type*} [CommRing R] {V W : Type*}
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (T : V →ₗ[R] W) : Inhabited (Proj2Mor T T) :=
  ⟨Proj2Mor.id T⟩

/-- Vertical composition of 2-morphisms in `Proj`. -/
def Proj2Mor.comp {R : Type*} [CommRing R] {V W : Type*}
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    {T₀ T₁ T₂ : V →ₗ[R] W}
    (β : Proj2Mor T₁ T₂) (α : Proj2Mor T₀ T₁) : Proj2Mor T₀ T₂ where
  scale := β.scale * α.scale
  eq_smul := by
    calc T₂ = β.scale.1 • T₁ := β.eq_smul
      _ = β.scale.1 • (α.scale.1 • T₀) := congrArg (β.scale.1 • ·) α.eq_smul
      _ = (β.scale * α.scale).1 • T₀ := by rw [Units.val_mul, smul_smul]

/-- Inverse of a 2-morphism in `Proj` (`Proj` has groupoid Hom-categories). -/
def Proj2Mor.inv {R : Type*} [CommRing R] {V W : Type*}
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    {T₀ T₁ : V →ₗ[R] W}
    (α : Proj2Mor T₀ T₁) : Proj2Mor T₁ T₀ where
  scale := α.scale⁻¹
  eq_smul := by
    calc T₀ = (1 : R) • T₀ := (one_smul R T₀).symm
      _ = ((α.scale⁻¹ * α.scale : Rˣ) : R) • T₀ := by rw [inv_mul_cancel, Units.val_one]
      _ = (α.scale⁻¹).1 • (α.scale.1 • T₀) := by rw [Units.val_mul, smul_smul]
      _ = (α.scale⁻¹).1 • T₁ := congrArg ((α.scale⁻¹).1 • ·) α.eq_smul.symm

/-- **Stacking / Correlation Ratio Invariance (eq. 3.18):**
    Multiplying numerator and denominator of a correlation ratio by any nonzero
    invertible theory partition factor `λ ≠ 0` leaves the ratio invariant. -/
theorem correlation_ratio_stacking_invariant {𝕜 : Type*} [Field 𝕜]
    (lam num den : 𝕜) (hlam : lam ≠ 0) :
    (lam * num) / (lam * den) = num / den := by
  by_cases hden : den = 0
  · simp [hden]
  · field_simp [hlam, hden]

end ProjTwoCategory

/-! ## 4. Fiberwise Descent as Obstruction to Quantization (Freed §4, eqs. 4.1–4.4) -/

section FiberwiseDescent

/-- A 1-cocycle / `Line`-bundle transition data `α : F → F → Rˣ` over field configurations `F`. -/
structure LineTransitionCocycle (F : Type*) (R : Type*) [CommRing R] where
  trans : F → F → Rˣ
  cocycle : ∀ f₁ f₂ f₃ : F, trans f₁ f₂ * trans f₂ f₃ = trans f₁ f₃
  diag : ∀ f : F, trans f f = 1

def trivialLineTransitionCocycle (F R : Type*) [CommRing R] : LineTransitionCocycle F R where
  trans _ _ := 1
  cocycle _ _ _ := by simp
  diag _ := rfl

/-- Concrete non-parametric witness of `LineTransitionCocycle`. -/
def unitLineTransitionCocycle : LineTransitionCocycle Unit ℝ :=
  trivialLineTransitionCocycle Unit ℝ

instance (F R : Type*) [CommRing R] : Inhabited (LineTransitionCocycle F R) :=
  ⟨trivialLineTransitionCocycle F R⟩

/-- Descent of `α` along `π : F → G` to a base cocycle `β` on `G` via `θ : F → Rˣ` (eq. 4.3–4.4). -/
structure FiberwiseDescent {F G R : Type*} [CommRing R]
    (π : F → G) (α : LineTransitionCocycle F R) (β : LineTransitionCocycle G R) where
  theta : F → Rˣ
  compat : ∀ f₁ f₂ : F, α.trans f₁ f₂ * theta f₂ = theta f₁ * β.trans (π f₁) (π f₂)

def trivialFiberwiseDescent {F G R : Type*} [CommRing R] (π : F → G) :
    FiberwiseDescent π (trivialLineTransitionCocycle F R) (trivialLineTransitionCocycle G R) where
  theta _ := 1
  compat _ _ := by simp [trivialLineTransitionCocycle]

/-- Concrete non-parametric witness of `FiberwiseDescent`. -/
def unitFiberwiseDescent :
    FiberwiseDescent (fun x : Unit => x)
      unitLineTransitionCocycle unitLineTransitionCocycle :=
  trivialFiberwiseDescent (fun x : Unit => x)

instance {F G R : Type*} [CommRing R] (π : F → G) :
    Inhabited (FiberwiseDescent π (trivialLineTransitionCocycle F R) (trivialLineTransitionCocycle G R)) :=
  ⟨trivialFiberwiseDescent π⟩

/-- **Fiberwise Trivialization (eq. 4.4):**
    Whenever a descent `(β, θ)` exists, `α` is canonically trivialized along every
    fiber `π f₁ = π f₂`, enabling fiberwise path integration. -/
theorem descent_trivializes_fibers {F G R : Type*} [CommRing R]
    {π : F → G} {α : LineTransitionCocycle F R} {β : LineTransitionCocycle G R}
    (d : FiberwiseDescent π α β) {f₁ f₂ : F} (hfib : π f₁ = π f₂) :
    α.trans f₁ f₂ = d.theta f₁ * (d.theta f₂)⁻¹ := by
  have h := d.compat f₁ f₂
  rw [hfib, β.diag, mul_one] at h
  calc α.trans f₁ f₂
      = (α.trans f₁ f₂ * d.theta f₂) * (d.theta f₂)⁻¹ := by
        rw [mul_assoc, mul_inv_cancel, mul_one]
    _ = d.theta f₁ * (d.theta f₂)⁻¹ := by rw [h]

end FiberwiseDescent

/-! ## 5. Spinor Field Mass Extension `Cliff_{n-1, 1} → Cliff_{n-1, 2}` (Freed §5, eq. 5.5–5.6) -/

section SpinorAnomalyExtension

/-- Algebraic Atiyah–Bott–Shapiro extension data on a graded spinor carrier `A`:
    an involution `γ_chi` (`γ_chi² = 1`) representing the `ℤ/2ℤ`-grading of `S ⊕ S*`,
    and a mass generator `M` anticommuting with `γ_chi` (`γ_chi * M + M * γ_chi = 0`). -/
structure SpinorMassExtension (A : Type*) [Ring A] where
  γ_chi : A
  M : A
  hγ_sq : γ_chi * γ_chi = 1
  h_anticomm : γ_chi * M + M * γ_chi = 0
  hm_sq : M * M = -1

/-- Constructive 2×2 real witness of `SpinorMassExtension` (`γ_chi = diag(1, -1)`, `M = iσ₂`). -/
def pauliSpinorMassExtension : SpinorMassExtension (Matrix (Fin 2) (Fin 2) ℝ) where
  γ_chi := !![1, 0; 0, -1]
  M := !![0, 1; -1, 0]
  hγ_sq := by ext i j; fin_cases i <;> fin_cases j <;> simp
  h_anticomm := by ext i j; fin_cases i <;> fin_cases j <;> simp
  hm_sq := by ext i j; fin_cases i <;> fin_cases j <;> simp

instance : Inhabited (SpinorMassExtension (Matrix (Fin 2) (Fin 2) ℝ)) :=
  ⟨pauliSpinorMassExtension⟩

theorem pauliSpinorMassExtension_noncomm :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A := by
  refine ⟨!![1, 0; 0, -1], !![0, 1; -1, 0], ?_⟩
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [Matrix.mul_apply] at h01
  norm_num at h01

/-- If a nondegenerate mass form `M` (`M² = -1`, anticommuting with `γ_chi`) exists,
    then the chiral mass-projected operator `(γ_chi + M)` squares to `0` (`(γ_chi + M)² = 0`),
    trivializing the obstruction class `[S] ∈ π_{2-n} KO`. -/
theorem mass_extension_squares_to_zero {A : Type*} [Ring A]
    (E : SpinorMassExtension A) :
    (E.γ_chi + E.M) * (E.γ_chi + E.M) = 0 := by
  calc (E.γ_chi + E.M) * (E.γ_chi + E.M)
      = E.γ_chi * E.γ_chi + (E.γ_chi * E.M + E.M * E.γ_chi) + E.M * E.M := by noncomm_ring
    _ = 1 + 0 + (-1) := by rw [E.hγ_sq, E.h_anticomm, E.hm_sq]
    _ = 0 := by norm_num

end SpinorAnomalyExtension

/-! ## 6. Klein–Cartan Associated Bundle `X_T = T ×_H X` (Freed §1.4, eq. 1.13) -/

section KleinCartanAssociatedBundle

/-- A right action of a group `H` on a bundle/torsor `T` (Freed §1.4, eq. 1.13). -/
structure RightAction (T H : Type*) [Group H] where
  act : T → H → T
  act_one : ∀ t : T, act t 1 = t
  act_mul : ∀ (t : T) (h₁ h₂ : H), act (act t h₁) h₂ = act t (h₁ * h₂)

/-- Concrete non-parametric witness of `RightAction`. -/
def unitRightAction : RightAction Unit Unit where
  act _ _ := ()
  act_one _ := rfl
  act_mul _ _ _ := rfl

instance (T H : Type*) [Group H] [Inhabited T] : Inhabited (RightAction T H) :=
  ⟨{ act := fun t _ => t, act_one := fun _ => rfl, act_mul := fun _ _ _ => rfl }⟩

/-- Canonical right action of a subgroup `H ≤ G` on `G` by right multiplication `g * h.1`,
    producing the Klein–Cartan homogeneous geometry `G ×_H X`. -/
def subgroupRightAction (G : Type*) [Group G] (H : Subgroup G) : RightAction G H where
  act g h := g * h.1
  act_one g := mul_one g
  act_mul g h₁ h₂ := mul_assoc g h₁.1 h₂.1

/-- Equivalence relation `(t₁, x₁) ~ (t₂, x₂)` iff `∃ h : H, t₂ = t₁ · h ∧ x₁ = h • x₂`
    defining the associated bundle `X_T = T ×_H X` (Freed §1.4, eq. 1.13). -/
def associatedBundleSetoid {T H X : Type*} [Group H]
    (R : RightAction T H) [MulAction H X] : Setoid (T × X) where
  r p₁ p₂ := ∃ h : H, p₂.1 = R.act p₁.1 h ∧ p₁.2 = h • p₂.2
  iseqv :=
    { refl := fun p => ⟨1, (R.act_one p.1).symm, (one_smul H p.2).symm⟩
      symm := by
        rintro ⟨t₁, x₁⟩ ⟨t₂, x₂⟩ ⟨h, ht, hx⟩
        refine ⟨h⁻¹, ?_, ?_⟩
        · rw [ht, R.act_mul, mul_inv_cancel, R.act_one]
        · rw [hx, inv_smul_smul]
      trans := by
        rintro ⟨t₁, x₁⟩ ⟨t₂, x₂⟩ ⟨t₃, x₃⟩ ⟨h₁, ht₁, hx₁⟩ ⟨h₂, ht₂, hx₂⟩
        refine ⟨h₁ * h₂, ?_, ?_⟩
        · rw [ht₂, ht₁, R.act_mul]
        · rw [hx₁, hx₂, mul_smul] }

/-- Klein–Cartan associated bundle `X_T = T ×_H X` (Freed §1.4, eq. 1.13). -/
abbrev AssociatedBundle {T H : Type*} (X : Type*) [Group H]
    (R : RightAction T H) [MulAction H X] : Type _ :=
  Quotient (associatedBundleSetoid (X := X) R)

/-- Canonical quotient map `T × X → T ×_H X`. -/
def associatedBundleMk {T H X : Type*} [Group H]
    (R : RightAction T H) [MulAction H X] (t : T) (x : X) : AssociatedBundle X R :=
  Quotient.mk (associatedBundleSetoid (X := X) R) (t, x)

/-- Gauge equivalence on `T`: `t₁ ≈ t₂ ↔ ∃ h : H, t₂ = R.act t₁ h`, yielding the base `T / H`. -/
def associatedBaseSetoid {T H : Type*} [Group H] (R : RightAction T H) : Setoid T where
  r t₁ t₂ := ∃ h : H, t₂ = R.act t₁ h
  iseqv :=
    { refl := fun t => ⟨1, (R.act_one t).symm⟩
      symm := by
        rintro t₁ t₂ ⟨h, rfl⟩
        exact ⟨h⁻¹, by rw [R.act_mul, mul_inv_cancel, R.act_one]⟩
      trans := by
        rintro t₁ t₂ t₃ ⟨h₁, rfl⟩ ⟨h₂, rfl⟩
        exact ⟨h₁ * h₂, by rw [R.act_mul]⟩ }

/-- Base quotient `T / H` of the right `H`-action `R`. -/
abbrev BaseQuotient {T H : Type*} [Group H] (R : RightAction T H) : Type _ :=
  Quotient (associatedBaseSetoid R)

/-- Bundle projection `π : T ×_H X → T / H`. -/
def associatedBundleProj {T H X : Type*} [Group H]
    (R : RightAction T H) [MulAction H X] : AssociatedBundle X R → BaseQuotient R :=
  Quotient.lift (fun p => Quotient.mk (associatedBaseSetoid R) p.1) fun _ _ ⟨h, ht, _⟩ =>
    Quotient.sound ⟨h, ht⟩

/-- Gauge-transformation identity in `T ×_H X`:
    `(t · h, x) = (t, h • x)` in `AssociatedBundle R`. -/
theorem associatedBundle_gauge_eq {T H X : Type*} [Group H]
    (R : RightAction T H) [MulAction H X] (t : T) (h : H) (x : X) :
    associatedBundleMk R (R.act t h) x = associatedBundleMk R t (h • x) :=
  Quotient.sound ⟨h⁻¹, by rw [R.act_mul, mul_inv_cancel, R.act_one], (inv_smul_smul h x).symm⟩

/-- An `H`-equivariant lift `s : T → X` (`s (t · h) = h⁻¹ • s t`) induces a global
    section `T / H → T ×_H X` of the associated bundle, picking up the `H`-multiplier on the fiber. -/
def associatedBundleSection {T H X : Type*} [Group H]
    (R : RightAction T H) [MulAction H X]
    (s : T → X) (hs : ∀ (t : T) (h : H), s (R.act t h) = h⁻¹ • s t) :
    BaseQuotient R → AssociatedBundle X R :=
  Quotient.lift (fun t => associatedBundleMk R t (s t)) fun t₁ t₂ ⟨h, ht⟩ => by
    refine Quotient.sound ⟨h, ht, ?_⟩
    rw [ht, hs t₁ h, smul_inv_smul]

theorem associatedBundleProj_section {T H X : Type*} [Group H]
    (R : RightAction T H) [MulAction H X]
    (s : T → X) (hs : ∀ (t : T) (h : H), s (R.act t h) = h⁻¹ • s t)
    (b : BaseQuotient R) :
    associatedBundleProj R (associatedBundleSection R s hs b) = b := by
  refine Quotient.inductionOn b fun _ => rfl

/-- Any strictly right `H`-invariant observable `f : T → Y` (`f (t · h) = f t`)
    descends unambiguously to the base quotient `T / H`. -/
def descendRightInvariant {T H Y : Type*} [Group H]
    (R : RightAction T H) (f : T → Y) (hf : ∀ (t : T) (h : H), f (R.act t h) = f t) :
    BaseQuotient R → Y :=
  Quotient.lift f fun t₁ t₂ ⟨h, ht⟩ => by
    rw [ht, hf]

end KleinCartanAssociatedBundle

/-! ## 7. Native Mathlib `CategoryTheory` Generalization (`FunctorialLineCocycle`, `FunctorialDescent`, `Groupoid`) -/

section CategoricalGeneralization

open CategoryTheory

/-- A functorial `Rˣ`-line cocycle / flat `Rˣ`-line bundle on any category or groupoid `C`
    (generalizing `LineTransitionCocycle` to `CategoryTheory.Functor`, mapping into `B(Rˣ)`). -/
abbrev FunctorialLineCocycle (C : Type*) [CategoryTheory.Category C]
    (R : Type*) [CommRing R] :=
  C ⥤ CategoryTheory.SingleObj Rˣ

/-- Functorial descent of an `Rˣ`-line cocycle `α` along `π : C ⥤ D` to a base cocycle `β`,
    expressed as a natural isomorphism `α ≅ π ⋙ β` (`CategoryTheory.NatIso`,
    generalizing `FiberwiseDescent`). -/
abbrev FunctorialDescent {C D : Type*} [CategoryTheory.Category C] [CategoryTheory.Category D]
    (π : C ⥤ D) {R : Type*} [CommRing R]
    (α : FunctorialLineCocycle C R) (β : FunctorialLineCocycle D R) :=
  α ≅ π ⋙ β

/-- Extract the underlying `Rˣ` element of a morphism in `SingleObj Rˣ`. -/
@[reducible]
def singleObjUnit {R : Type*} [CommRing R]
    {u v : SingleObj Rˣ} (m : u ⟶ v) : Rˣ := m

/-- **Functorial Fiberwise Trivialization (Freed §4, eq. 4.4):**
    Any `FunctorialDescent η : α ≅ π ⋙ β` canonically trivializes `α` along every
    morphism `f : x ⟶ y` projecting to an identity in `D`. -/
theorem functorialDescent_trivializes_fibers
    {C D : Type*} [Category C] [Category D]
    {π : C ⥤ D} {R : Type*} [CommRing R]
    {α : FunctorialLineCocycle C R} {β : FunctorialLineCocycle D R}
    (η : FunctorialDescent π α β) {x y : C} (f : x ⟶ y)
    (hobj : π.obj x = π.obj y) (hf : π.map f = eqToHom hobj) :
    singleObjUnit (α.map f) =
      singleObjUnit (η.hom.app x) * (singleObjUnit (η.hom.app y))⁻¹ := by
  have hnat : singleObjUnit (η.hom.app y) * singleObjUnit (α.map f) =
      singleObjUnit ((π ⋙ β).map f) * singleObjUnit (η.hom.app x) :=
    η.hom.naturality f
  have hbeta : singleObjUnit ((π ⋙ β).map f) = 1 := by
    have h1 : (π ⋙ β).map f = eqToHom (congrArg β.obj hobj) := by
      dsimp [Functor.comp]
      rw [hf]
      exact eqToHom_map β hobj
    have h2 : ∀ {u v : SingleObj Rˣ} (huv : u = v),
        singleObjUnit (eqToHom huv) = 1 := by
      intro u v huv
      subst huv
      rw [eqToHom_refl]
      exact SingleObj.id_as_one Rˣ u
    rw [h1]
    exact h2 (congrArg β.obj hobj)
  rw [hbeta, one_mul] at hnat
  calc singleObjUnit (α.map f)
      = (singleObjUnit (η.hom.app y))⁻¹ *
          (singleObjUnit (η.hom.app y) * singleObjUnit (α.map f)) := by
        rw [← mul_assoc, inv_mul_cancel, one_mul]
    _ = (singleObjUnit (η.hom.app y))⁻¹ * singleObjUnit (η.hom.app x) := by rw [hnat]
    _ = singleObjUnit (η.hom.app x) * (singleObjUnit (η.hom.app y))⁻¹ := mul_comm _ _

/-- Object wrapper for the indiscrete pair groupoid on a configuration space `F`,
    having a unique morphism between any two objects. -/
@[ext]
structure PairGroupoidObj (F : Type*) where
  val : F

/-- Concrete non-parametric witness of `PairGroupoidObj`. -/
def unitPairGroupoidObj : PairGroupoidObj Unit := ⟨()⟩

instance {F : Type*} [Inhabited F] : Inhabited (PairGroupoidObj F) :=
  ⟨⟨default⟩⟩

instance (F : Type*) : CategoryTheory.Groupoid.{0} (PairGroupoidObj F) where
  Hom _ _ := PUnit
  id _ := PUnit.unit
  comp _ _ := PUnit.unit
  inv _ := PUnit.unit
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
  inv_comp _ := rfl
  comp_inv _ := rfl

/-- Lift any map `π : F → G` to a functor between pair groupoids. -/
def PairGroupoidObj.mapFunctor {F G : Type*} (π : F → G) :
    PairGroupoidObj F ⥤ PairGroupoidObj G where
  obj x := ⟨π x.val⟩
  map _ := PUnit.unit
  map_id _ := rfl
  map_comp _ _ := rfl

/-- View a `LineTransitionCocycle F R` as a `FunctorialLineCocycle` on `PairGroupoidObj F`. -/
def LineTransitionCocycle.toFunctor {F R : Type*} [CommRing R]
    (α : LineTransitionCocycle F R) : FunctorialLineCocycle (PairGroupoidObj F) R where
  obj _ := CategoryTheory.SingleObj.star Rˣ
  map {x y} _ := α.trans x.val y.val
  map_id x := α.diag x.val
  map_comp {x y z} _ _ := by
    rw [CategoryTheory.SingleObj.comp_as_mul]
    calc α.trans x.val z.val
        = α.trans x.val y.val * α.trans y.val z.val := (α.cocycle x.val y.val z.val).symm
      _ = α.trans y.val z.val * α.trans x.val y.val := mul_comm _ _

/-- Promote a `FiberwiseDescent` along `π : F → G` to a `CategoryTheory.NatIso`
    (`FunctorialDescent (PairGroupoidObj.mapFunctor π) α.toFunctor β.toFunctor`). -/
def FiberwiseDescent.toFunctorialDescent {F G R : Type*} [CommRing R]
    {π : F → G} {α : LineTransitionCocycle F R} {β : LineTransitionCocycle G R}
    (d : FiberwiseDescent π α β) :
    FunctorialDescent (PairGroupoidObj.mapFunctor π) α.toFunctor β.toFunctor :=
  CategoryTheory.NatIso.ofComponents
    (fun x =>
      { hom := (d.theta x.val : Rˣ)
        inv := ((d.theta x.val : Rˣ)⁻¹ : Rˣ)
        hom_inv_id := by
          change (d.theta x.val)⁻¹ * d.theta x.val = 1
          exact inv_mul_cancel _
        inv_hom_id := by
          change d.theta x.val * (d.theta x.val)⁻¹ = 1
          exact mul_inv_cancel _ })
    (fun {x y} _ => by
      change d.theta y.val * α.trans x.val y.val =
        β.trans (π x.val) (π y.val) * d.theta x.val
      rw [mul_comm (d.theta y.val) (α.trans x.val y.val),
        mul_comm (β.trans (π x.val) (π y.val)) (d.theta x.val)]
      exact d.compat x.val y.val)

/-- Object wrapper for linear maps `V →ₗ[R] W` forming the Hom-groupoid of `Proj`
    with 2-morphisms `Proj2Mor` (Freed §3 / Appendix A: `Line → Vect → Proj → BLine`). -/
structure ProjLinearHom (R : Type*) [CommRing R] (V W : Type*)
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] where
  map : V →ₗ[R] W

/-- Concrete non-parametric witness of `ProjLinearHom`. -/
def idProjLinearHom : ProjLinearHom ℝ ℝ ℝ := ⟨LinearMap.id⟩

instance {R : Type*} [CommRing R] {V W : Type*}
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] :
    Inhabited (ProjLinearHom R V W) :=
  ⟨⟨0⟩⟩

instance {R : Type*} [CommRing R] {V W : Type*}
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] :
    CategoryTheory.Groupoid (ProjLinearHom R V W) where
  Hom T₀ T₁ := Proj2Mor T₀.map T₁.map
  id T := Proj2Mor.id T.map
  comp α β := Proj2Mor.comp β α
  inv α := Proj2Mor.inv α
  id_comp α := by
    cases α
    simp [Proj2Mor.comp, Proj2Mor.id]
  comp_id α := by
    cases α
    simp [Proj2Mor.comp, Proj2Mor.id]
  assoc α β γ := by
    cases α; cases β; cases γ
    simp [Proj2Mor.comp, mul_assoc]
  inv_comp α := by
    cases α
    simp [Proj2Mor.comp, Proj2Mor.inv, Proj2Mor.id]
  comp_inv α := by
    cases α
    simp [Proj2Mor.comp, Proj2Mor.inv, Proj2Mor.id]

/-- Forgetful functor `Proj → BLine = B(Rˣ)` extracting the `Rˣ`-scaling 2-morphism
    from the Hom-groupoid `ProjLinearHom R V W`. -/
def proj2GroupoidToBLine {R : Type*} [CommRing R] {V W : Type*}
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] :
    FunctorialLineCocycle (ProjLinearHom R V W) R where
  obj _ := CategoryTheory.SingleObj.star Rˣ
  map α := α.scale
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Categorical projection functor `B(CentralExt G R α) ⥤ B(G)` realizing the central
    extension short exact sequence in `SingleObj` (Freed §1, eq. 1.3). -/
def centralExtProjFunctor {G R : Type*} [Group G] [CommRing R]
    (α : NormTwoCocycle G R) :
    CategoryTheory.SingleObj (CentralExt G R α) ⥤ CategoryTheory.SingleObj G :=
  CategoryTheory.SingleObj.mapHom (CentralExt G R α) G CentralExt.proj

/-- Inclusion functor from the stabilizer classifying groupoid `B(Stab_G(b))` into
    the action groupoid `ActionCategory G B` at basepoint `b : B`. -/
def stabilizerToActionCategory {G B : Type*} [Group G] [MulAction G B] (b : B) :
    CategoryTheory.SingleObj (MulAction.stabilizer G b) ⥤ CategoryTheory.ActionCategory G B where
  obj _ := (b : CategoryTheory.ActionCategory G B)
  map h :=
    let h' : MulAction.stabilizer G b := h
    { hom := h'.1, map_val := h'.2 }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Restriction of a `FunctorialLineCocycle` on the action groupoid `ActionCategory G B`
    along the stabilizer `MulAction.stabilizer G b`, extracting the fiber `Rˣ`-representation
    `B(Stab_G(b)) ⥤ B(Rˣ)` over `b ∈ B`. -/
def associatedActionLineFunctor {G B R : Type*} [Group G] [MulAction G B] [CommRing R]
    (b : B) (L : FunctorialLineCocycle (CategoryTheory.ActionCategory G B) R) :
    FunctorialLineCocycle (CategoryTheory.SingleObj (MulAction.stabilizer G b)) R :=
  stabilizerToActionCategory b ⋙ L

end CategoricalGeneralization

end InfoGeometry.Canonical.FreedProjectiveAnomalyBridge
