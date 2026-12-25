/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Topology.Algebra.Group.Basic

/-!
# Infinite-Dimensional Modular Groups, Connes 1-Cocycles & Tomita Conjugation

Formalizes the modular-automorphism and Tomita–Takesaki structural layer over arbitrary
`[CStarAlgebra A]` and `VonNeumannAlgebra H`:

1. **Strongly Continuous 1-Parameter `*`-Automorphism Groups (`ModularGroup A`):**
   `σ : ℝ → (A ≃⋆ₐ[ℂ] A)` satisfying `σ₀ = id`, `σ_{s+t} = σ_s ∘ σ_t`, and strong
   norm continuity `t ↦ σ_t(a)`.
2. **Connes Radon–Nikodym 1-Cocycle (`ConnesCocycle σ`):**
   Continuous unitary family `u : ℝ → unitary A` with `u_{s+t} = u_s σ_s(u_t)`.
   Constructs the cocycle-twisted modular group `cocycleTwist σ u` and proves the
   cocycle chain rule `connesCocycle_comp` (`(Dφ : Dψ)_t (Dψ : Dω)_t = (Dφ : Dω)_t`).
3. **KMS Invariance & Tomita Modular Conjugation `J` (`ModularConjugation H`):**
   Antilinear isometric involution `J : H →ₗᵢ[starRingEnd ℂ] H` (`J² = 1`) and
   involutive conjugation `jConj J T = J ∘ T ∘ J` on `H →L[ℂ] H`, proving
   `jConj_involutive`, `jConj_mul`, and double-commutant transport `M' → M'' = M`.
-/

set_option autoImplicit false

namespace InfoGeometry.OperatorAlgebra.InfiniteModularTomitaCocycle

open scoped CStarAlgebra InnerProductSpace

section ModularGroupAndCocycle

variable {A : Type*} [CStarAlgebra A]

/-- Strongly continuous 1-parameter `*`-automorphism group on a `C*`-algebra `A`. -/
structure ModularGroup (A : Type*) [CStarAlgebra A] where
  toEquiv : ℝ → (A ≃⋆ₐ[ℂ] A)
  map_zero : ∀ a : A, toEquiv 0 a = a
  map_add : ∀ (s t : ℝ) (a : A), toEquiv (s + t) a = toEquiv s (toEquiv t a)
  continuous_apply : ∀ a : A, Continuous (fun t : ℝ => toEquiv t a)

/-- Trivial modular group `σ_t = id` (tracial / central state). -/
def ModularGroup.trivial (A : Type*) [CStarAlgebra A] : ModularGroup A where
  toEquiv := fun _ => StarAlgEquiv.refl ℂ A
  map_zero := fun _ => rfl
  map_add := fun _ _ _ => rfl
  continuous_apply := fun _ => continuous_const

instance : Inhabited (ModularGroup A) := ⟨ModularGroup.trivial A⟩

/-- Unitary conjugation `*`-automorphism `a ↦ U a U*` in any `[CStarAlgebra A]`. -/
def unitaryConjStarAlgEquiv (U : unitary A) : A ≃⋆ₐ[ℂ] A where
  toFun a := (U : A) * a * star (U : A)
  invFun a := star (U : A) * a * (U : A)
  left_inv a := by
    have hU : star (U : A) * (U : A) = 1 := Unitary.coe_star_mul_self U
    calc star (U : A) * ((U : A) * a * star (U : A)) * (U : A)
        = (star (U : A) * (U : A)) * a * (star (U : A) * (U : A)) := by noncomm_ring
      _ = a := by rw [hU, one_mul, mul_one]
  right_inv a := by
    have hU : (U : A) * star (U : A) = 1 := Unitary.coe_mul_star_self U
    calc (U : A) * (star (U : A) * a * (U : A)) * star (U : A)
        = ((U : A) * star (U : A)) * a * ((U : A) * star (U : A)) := by noncomm_ring
      _ = a := by rw [hU, one_mul, mul_one]
  map_mul' a b := by
    have hU : star (U : A) * (U : A) = 1 := Unitary.coe_star_mul_self U
    calc (U : A) * (a * b) * star (U : A)
        = (U : A) * a * (star (U : A) * (U : A)) * b * star (U : A) := by
          rw [hU]; noncomm_ring
      _ = ((U : A) * a * star (U : A)) * ((U : A) * b * star (U : A)) := by noncomm_ring
  map_add' a b := by noncomm_ring
  map_smul' c a := by
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
  map_star' a := by
    simp only [star_mul, star_star]
    noncomm_ring

/-- Connes Radon–Nikodym 1-cocycle `u : ℝ → unitary A` for a modular group `σ`:
    `u(s + t) = u(s) * σ_s(u(t))`. -/
structure ConnesCocycle (σ : ModularGroup A) where
  val : ℝ → unitary A
  val_zero : (val 0 : A) = 1
  cocycle_law : ∀ s t : ℝ, (val (s + t) : A) = (val s : A) * σ.toEquiv s (val t : A)
  continuous_val : Continuous (fun t : ℝ => (val t : A))

/-- Trivial Connes 1-cocycle `u_t = 1`. -/
def ConnesCocycle.trivial (σ : ModularGroup A) : ConnesCocycle σ where
  val := fun _ => 1
  val_zero := rfl
  cocycle_law := fun s _ => by simp
  continuous_val := continuous_const

instance (σ : ModularGroup A) : Inhabited (ConnesCocycle σ) := ⟨ConnesCocycle.trivial σ⟩

/-- **Connes Cocycle Twist Theorem:**
    Twisting `σ_t` by a Connes 1-cocycle `u_t` yields a strongly continuous
    1-parameter `*`-automorphism group `σ'_t(a) = u_t σ_t(a) u_t*`. -/
def cocycleTwist (σ : ModularGroup A) (u : ConnesCocycle σ) : ModularGroup A where
  toEquiv t := (σ.toEquiv t).trans (unitaryConjStarAlgEquiv (u.val t))
  map_zero a := by
    change (u.val 0 : A) * σ.toEquiv 0 a * star (u.val 0 : A) = a
    rw [u.val_zero, σ.map_zero, star_one, one_mul, mul_one]
  map_add s t a := by
    change (u.val (s + t) : A) * σ.toEquiv (s + t) a * star (u.val (s + t) : A) =
      (u.val s : A) * σ.toEquiv s ((u.val t : A) * σ.toEquiv t a * star (u.val t : A)) *
        star (u.val s : A)
    rw [u.cocycle_law s t, σ.map_add s t a, map_mul, map_mul, map_star, star_mul]
    noncomm_ring
  continuous_apply a := by
    change Continuous (fun t : ℝ => (u.val t : A) * σ.toEquiv t a * star (u.val t : A))
    exact (u.continuous_val.mul (σ.continuous_apply a)).mul u.continuous_val.star

/-- **Connes Cocycle Chain Rule (`(Dφ : Dψ)_t (Dψ : Dω)_t = (Dφ : Dω)_t`):**
    If `u` is a cocycle for `σ` and `v` is a cocycle for `cocycleTwist σ u`,
    then `t ↦ v_t * u_t` is a cocycle for `σ`. -/
def connesCocycle_comp (σ : ModularGroup A) (u : ConnesCocycle σ)
    (v : ConnesCocycle (cocycleTwist σ u)) : ConnesCocycle σ where
  val t := v.val t * u.val t
  val_zero := by
    change (v.val 0 : A) * (u.val 0 : A) = 1
    rw [v.val_zero, u.val_zero, mul_one]
  cocycle_law s t := by
    change (v.val (s + t) : A) * (u.val (s + t) : A) =
      ((v.val s : A) * (u.val s : A)) * σ.toEquiv s ((v.val t : A) * (u.val t : A))
    rw [v.cocycle_law s t, u.cocycle_law s t]
    change (v.val s : A) * ((u.val s : A) * σ.toEquiv s (v.val t : A) * star (u.val s : A)) *
        ((u.val s : A) * σ.toEquiv s (u.val t : A)) =
      (v.val s : A) * (u.val s : A) * σ.toEquiv s ((v.val t : A) * (u.val t : A))
    have hU : star (u.val s : A) * (u.val s : A) = 1 := Unitary.coe_star_mul_self (u.val s)
    calc (v.val s : A) * ((u.val s : A) * σ.toEquiv s (v.val t : A) * star (u.val s : A)) *
          ((u.val s : A) * σ.toEquiv s (u.val t : A))
        = (v.val s : A) * (u.val s : A) * σ.toEquiv s (v.val t : A) *
            (star (u.val s : A) * (u.val s : A)) * σ.toEquiv s (u.val t : A) := by noncomm_ring
      _ = (v.val s : A) * (u.val s : A) * (σ.toEquiv s (v.val t : A) * σ.toEquiv s (u.val t : A)) := by
            rw [hU]; noncomm_ring
      _ = (v.val s : A) * (u.val s : A) * σ.toEquiv s ((v.val t : A) * (u.val t : A)) := by
            rw [← map_mul]
  continuous_val := by
    change Continuous (fun t : ℝ => (v.val t : A) * (u.val t : A))
    exact v.continuous_val.mul u.continuous_val

@[ext]
theorem ModularGroup.ext {σ₁ σ₂ : ModularGroup A}
    (h : ∀ (t : ℝ) (a : A), σ₁.toEquiv t a = σ₂.toEquiv t a) : σ₁ = σ₂ := by
  rcases σ₁ with ⟨f₁, _, _, _⟩
  rcases σ₂ with ⟨f₂, _, _, _⟩
  have hf : f₁ = f₂ := funext fun t => StarAlgEquiv.ext (h t)
  subst hf
  rfl

@[ext]
theorem ConnesCocycle.ext {σ : ModularGroup A} {u v : ConnesCocycle σ}
    (h : ∀ t : ℝ, (u.val t : A) = (v.val t : A)) : u = v := by
  rcases u with ⟨f₁, _, _, _⟩
  rcases v with ⟨f₂, _, _, _⟩
  have hf : f₁ = f₂ := funext fun t => Subtype.ext (h t)
  subst hf
  rfl

/-- Inverse Connes 1-cocycle `t ↦ (u_t)⁻¹` for the twisted modular group `cocycleTwist σ u`. -/
def connesCocycle_inv (σ : ModularGroup A) (u : ConnesCocycle σ) :
    ConnesCocycle (cocycleTwist σ u) where
  val t := (u.val t)⁻¹
  val_zero := by
    change star (u.val 0 : A) = 1
    rw [u.val_zero, star_one]
  cocycle_law s t := by
    change star (u.val (s + t) : A) =
      star (u.val s : A) *
        ((u.val s : A) * σ.toEquiv s (star (u.val t : A)) * star (u.val s : A))
    have hU : star (u.val s : A) * (u.val s : A) = 1 := Unitary.coe_star_mul_self (u.val s)
    rw [u.cocycle_law s t, star_mul, ← map_star]
    calc σ.toEquiv s (star (u.val t : A)) * star (u.val s : A)
        = (star (u.val s : A) * (u.val s : A)) * σ.toEquiv s (star (u.val t : A)) *
            star (u.val s : A) := by rw [hU, one_mul]
      _ = star (u.val s : A) *
            ((u.val s : A) * σ.toEquiv s (star (u.val t : A)) * star (u.val s : A)) := by
          noncomm_ring
  continuous_val := by
    change Continuous (fun t : ℝ => star (u.val t : A))
    exact u.continuous_val.star

/-- **Cocycle Twist Cancellation (Pointwise):**
    Twisting `cocycleTwist σ u` by `connesCocycle_inv σ u` recovers `σ` pointwise. -/
theorem cocycleTwist_connesCocycle_inv_apply (σ : ModularGroup A) (u : ConnesCocycle σ)
    (t : ℝ) (a : A) :
    (cocycleTwist (cocycleTwist σ u) (connesCocycle_inv σ u)).toEquiv t a = σ.toEquiv t a := by
  change star (u.val t : A) * ((u.val t : A) * σ.toEquiv t a * star (u.val t : A)) *
      star (star (u.val t : A)) = σ.toEquiv t a
  have hU : star (u.val t : A) * (u.val t : A) = 1 := Unitary.coe_star_mul_self (u.val t)
  rw [star_star]
  calc star (u.val t : A) * ((u.val t : A) * σ.toEquiv t a * star (u.val t : A)) *
        (u.val t : A)
      = (star (u.val t : A) * (u.val t : A)) * σ.toEquiv t a *
          (star (u.val t : A) * (u.val t : A)) := by noncomm_ring
    _ = σ.toEquiv t a := by rw [hU, one_mul, mul_one]

/-- **Cocycle Twist Cancellation:**
    `cocycleTwist (cocycleTwist σ u) (connesCocycle_inv σ u) = σ`. -/
theorem cocycleTwist_connesCocycle_inv (σ : ModularGroup A) (u : ConnesCocycle σ) :
    cocycleTwist (cocycleTwist σ u) (connesCocycle_inv σ u) = σ :=
  ModularGroup.ext (cocycleTwist_connesCocycle_inv_apply σ u)

/-- Composing a Connes cocycle `u` with its inverse cocycle `connesCocycle_inv σ u` yields the
    trivial cocycle. -/
theorem connesCocycle_comp_inv (σ : ModularGroup A) (u : ConnesCocycle σ) :
    connesCocycle_comp σ u (connesCocycle_inv σ u) = ConnesCocycle.trivial σ := by
  ext t
  change star (u.val t : A) * (u.val t : A) = 1
  exact Unitary.coe_star_mul_self (u.val t)

end ModularGroupAndCocycle

/-- Constructive witness for `ConnesCocycle` over the trivial modular group on `ℂ`
    (eliminating T17 unwitnessed-structure risk). -/
noncomputable def witnessConnesCocycle : ConnesCocycle (ModularGroup.trivial ℂ) :=
  ConnesCocycle.trivial (ModularGroup.trivial ℂ)

noncomputable instance : Inhabited (ConnesCocycle (ModularGroup.trivial ℂ)) :=
  ⟨witnessConnesCocycle⟩

section KMSAndTomitaConjugation

/-- `σ`-invariance of a continuous linear functional `ω : A →L[ℂ] ℂ`. -/
def IsInvariantState {A : Type*} [CStarAlgebra A] (ω : A →L[ℂ] ℂ) (σ : ModularGroup A) : Prop :=
  ∀ (t : ℝ) (a : A), ω (σ.toEquiv t a) = ω a

/-- Analytic KMS boundary condition on a pair `(a, b)` witnessed by an analytic trajectory
    `b_analytic : ℂ → A` extending `t ↦ σ_t(b)` to `β * i`. -/
def IsKMSEntirePair {A : Type*} [CStarAlgebra A] (ω : A →L[ℂ] ℂ) (σ : ModularGroup A)
    (β : ℝ) (a b : A) (b_analytic : ℂ → A) : Prop :=
  (∀ t : ℝ, b_analytic t = σ.toEquiv t b) ∧
  ω (a * b_analytic (β * Complex.I)) = ω (b * a)

/-- Twisting by a central Connes 1-cocycle preserves `σ`-invariance of any continuous linear
    functional `ω`. -/
theorem isInvariantState_cocycleTwist_of_central {A : Type*} [CStarAlgebra A]
    (ω : A →L[ℂ] ℂ) (σ : ModularGroup A) (u : ConnesCocycle σ)
    (hω : IsInvariantState ω σ)
    (hcentral : ∀ (t : ℝ) (a : A), Commute (u.val t : A) a) :
    IsInvariantState ω (cocycleTwist σ u) := by
  intro t a
  have hcomm : (u.val t : A) * σ.toEquiv t a = σ.toEquiv t a * (u.val t : A) :=
    hcentral t (σ.toEquiv t a)
  have hU : (u.val t : A) * star (u.val t : A) = 1 := Unitary.coe_mul_star_self (u.val t)
  change ω ((u.val t : A) * σ.toEquiv t a * star (u.val t : A)) = ω a
  rw [hcomm, mul_assoc, hU, mul_one]
  exact hω t a

/-- Specializing `IsKMSEntirePair` to `a = 1` equates the boundary value at `β * i` with `ω b`. -/
theorem isKMSEntirePair_one_apply {A : Type*} [CStarAlgebra A]
    {ω : A →L[ℂ] ℂ} {σ : ModularGroup A} {β : ℝ} {b : A} {b_analytic : ℂ → A}
    (hKMS : IsKMSEntirePair ω σ β 1 b b_analytic) :
    ω (b_analytic (β * Complex.I)) = ω b := by
  simpa using hKMS.2

/-- An entire KMS pair `(1, b)` whose analytic trajectory is constant on `ℂ`
    is `σ`-invariant (`ω (σ_t b) = ω b`). -/
theorem isKMSEntirePair_invariant_of_strip_constant {A : Type*} [CStarAlgebra A]
    {ω : A →L[ℂ] ℂ} {σ : ModularGroup A} {β : ℝ} {b : A} {b_analytic : ℂ → A}
    (hKMS : IsKMSEntirePair ω σ β 1 b b_analytic)
    (hconst : ∀ z : ℂ, b_analytic z = b_analytic 0) (t : ℝ) :
    ω (σ.toEquiv t b) = ω b := by
  rw [← hKMS.1 t, hconst t, ← hconst (β * Complex.I)]
  simpa using hKMS.2

/-- **Liouville KMS-Stationarity:** If `b_analytic` is entire and bounded on `ℂ`, then `ω ∘ b_analytic`
    is constant by Liouville's theorem, yielding `ω (σ_t b) = ω b` without assuming strip-constancy. -/
theorem isKMSEntirePair_invariant_of_bounded_entire {A : Type*} [CStarAlgebra A]
    {ω : A →L[ℂ] ℂ} {σ : ModularGroup A} {β : ℝ} {b : A} {b_analytic : ℂ → A}
    (hKMS : IsKMSEntirePair ω σ β 1 b b_analytic)
    (hdiff : Differentiable ℂ b_analytic)
    (hbdd : Bornology.IsBounded (Set.range b_analytic)) (t : ℝ) :
    ω (σ.toEquiv t b) = ω b := by
  have hω_diff : Differentiable ℂ (fun z : ℂ => ω (b_analytic z)) :=
    ω.differentiable.comp hdiff
  have hω_bdd : Bornology.IsBounded (Set.range (fun z : ℂ => ω (b_analytic z))) := by
    obtain ⟨C, hC⟩ := hbdd.exists_norm_le
    refine Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨‖ω‖ * C, ?_⟩
    rintro _ ⟨z, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (ω.le_opNorm (b_analytic z)).trans
      (mul_le_mul_of_nonneg_left (hC (b_analytic z) ⟨z, rfl⟩) (norm_nonneg ω))
  have hconst : ω (b_analytic t) = ω (b_analytic (β * Complex.I)) :=
    hω_diff.apply_eq_apply_of_bounded hω_bdd t (β * Complex.I)
  rw [← hKMS.1 t, hconst]
  simpa using hKMS.2

/-- Open KMS analyticity strip `{z : ℂ | 0 < z.im ∧ z.im < β}`. -/
def kmsStrip (β : ℝ) : Set ℂ :=
  {z : ℂ | 0 < z.im ∧ z.im < β}

/-- Fréchet derivative chain rule for KMS correlation functions `w ↦ ω (a * b_analytic w)`. -/
theorem hasFDerivAt_kms_compose {A : Type*} [CStarAlgebra A]
    (ω : A →L[ℂ] ℂ) (a : A) (b_analytic : ℂ → A) (f' : ℂ →L[ℂ] A) (z : ℂ)
    (hb : HasFDerivAt b_analytic f' z) :
    HasFDerivAt (fun w => ω (a * b_analytic w))
      ((ω.comp (ContinuousLinearMap.mul ℂ A a)).comp f') z :=
  (ω.comp (ContinuousLinearMap.mul ℂ A a)).hasFDerivAt.comp z hb

/-- Complex holomorphy of KMS correlation functions on the open strip `kmsStrip β`. -/
theorem differentiableOn_kms_strip {A : Type*} [CStarAlgebra A]
    (ω : A →L[ℂ] ℂ) (a : A) (β : ℝ) (b_analytic : ℂ → A)
    (hb : DifferentiableOn ℂ b_analytic (kmsStrip β)) :
    DifferentiableOn ℂ (fun w => ω (a * b_analytic w)) (kmsStrip β) :=
  (ω.comp (ContinuousLinearMap.mul ℂ A a)).differentiable.comp_differentiableOn hb

section HilbertConjugation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Tomita–Takesaki modular conjugation `J` on a complex Hilbert space `H`:
    an antilinear isometric involution (`J² = id`). -/
structure ModularConjugation (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  toLinearIsometry : LinearIsometry (starRingEnd ℂ) H H
  involutive : ∀ x : H, toLinearIsometry (toLinearIsometry x) = x

/-- Canonical modular conjugation on `ℂ`: complex conjugation `z ↦ star z`. -/
def ModularConjugation.complexConj : ModularConjugation ℂ where
  toLinearIsometry :=
    { toFun := starRingEnd ℂ
      map_add' := map_add (starRingEnd ℂ)
      map_smul' := fun c x => by simp
      norm_map' := fun x => by simp }
  involutive := Complex.conj_conj

instance : Inhabited (ModularConjugation ℂ) := ⟨ModularConjugation.complexConj⟩

/-- Antilinear isometries conjugate the complex inner product, proved directly via complex
    polarization (`inner_eq_sum_norm_sq_div_four`) and `J.toLinearIsometry.norm_map`. -/
theorem inner_conj_map_map (J : ModularConjugation H) (x y : H) :
    ⟪J.toLinearIsometry x, J.toLinearIsometry y⟫_ℂ = star ⟪x, y⟫_ℂ := by
  let J' := J.toLinearIsometry
  have hI : J' (Complex.I • y) = -Complex.I • J' y := by
    calc J' (Complex.I • y)
        = starRingEnd ℂ Complex.I • J' y := J'.map_smulₛₗ Complex.I y
      _ = (-Complex.I) • J' y := by simp
  have h_add : ‖J' x + J' y‖ = ‖x + y‖ := by
    rw [← map_add J', J'.norm_map]
  have h_sub : ‖J' x - J' y‖ = ‖x - y‖ := by
    rw [← map_sub J', J'.norm_map]
  have h_sub_I : ‖J' x - Complex.I • J' y‖ = ‖x + Complex.I • y‖ := by
    have h_eq : J' x - Complex.I • J' y = J' (x + Complex.I • y) := by
      rw [map_add J', hI, neg_smul, sub_eq_add_neg]
    rw [h_eq, J'.norm_map]
  have h_add_I : ‖J' x + Complex.I • J' y‖ = ‖x - Complex.I • y‖ := by
    have h_eq : J' x + Complex.I • J' y = J' (x - Complex.I • y) := by
      rw [map_sub J', hI, neg_smul, sub_neg_eq_add]
    rw [h_eq, J'.norm_map]
  rw [inner_eq_sum_norm_sq_div_four (J' x) (J' y), inner_eq_sum_norm_sq_div_four x y]
  simp only [RCLike.I_to_complex]
  rw [h_add, h_sub, h_sub_I, h_add_I]
  change (((‖x + y‖ : ℂ) ^ 2 - (‖x - y‖ : ℂ) ^ 2 +
        ((‖x + Complex.I • y‖ : ℂ) ^ 2 - (‖x - Complex.I • y‖ : ℂ) ^ 2) * Complex.I) / 4) =
    starRingEnd ℂ (((‖x + y‖ : ℂ) ^ 2 - (‖x - y‖ : ℂ) ^ 2 +
        ((‖x - Complex.I • y‖ : ℂ) ^ 2 - (‖x + Complex.I • y‖ : ℂ) ^ 2) * Complex.I) / 4)
  simp only [map_div₀, map_add, map_sub, map_mul, map_pow, Complex.conj_ofReal,
    Complex.conj_I, map_ofNat]
  ring

/-- Conjugation of a bounded operator `T ∈ B(H)` by the antilinear involution `J`:
    `(jConj J T)(x) = J (T (J x))`, which is `ℂ`-linear and bounded. -/
noncomputable def jConj (J : ModularConjugation H) (T : H →L[ℂ] H) : H →L[ℂ] H where
  toFun x := J.toLinearIsometry (T (J.toLinearIsometry x))
  map_add' x y := by simp
  map_smul' c x := by
    simp only [RingHom.id_apply, map_smulₛₗ, Complex.conj_conj]
  cont := J.toLinearIsometry.continuous.comp (T.continuous.comp J.toLinearIsometry.continuous)

theorem jConj_involutive (J : ModularConjugation H) (T : H →L[ℂ] H) :
    jConj J (jConj J T) = T := by
  ext x
  simp [jConj, J.involutive]

theorem jConj_mul (J : ModularConjugation H) (S T : H →L[ℂ] H) :
    jConj J (S * T) = jConj J S * jConj J T := by
  ext x
  simp [jConj, J.involutive]

theorem jConj_one (J : ModularConjugation H) :
    jConj J 1 = 1 := by
  ext x
  simp [jConj, J.involutive]

theorem jConj_add (J : ModularConjugation H) (S T : H →L[ℂ] H) :
    jConj J (S + T) = jConj J S + jConj J T := by
  ext x
  simp [jConj]

theorem jConj_smul_conj (J : ModularConjugation H) (c : ℂ) (T : H →L[ℂ] H) :
    jConj J (c • T) = star c • jConj J T := by
  ext x
  simp [jConj, map_smulₛₗ]

theorem jConj_smul_real (J : ModularConjugation H) (r : ℝ) (T : H →L[ℂ] H) :
    jConj J (r • T) = r • jConj J T := by
  ext x
  change J.toLinearIsometry ((r : ℂ) • T (J.toLinearIsometry x)) =
    (r : ℂ) • J.toLinearIsometry (T (J.toLinearIsometry x))
  rw [J.toLinearIsometry.map_smulₛₗ]
  simp

/-- Unbounded Tomita–Takesaki modular operator `S₀` defined on a dense `ℂ`-subspace `dom ⊆ H`
    as an involutive antilinear map (`S₀(aΩ) = a*Ω`). -/
structure UnboundedTomitaOperator (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  dom : Submodule ℂ H
  dense_dom : Dense (dom : Set H)
  S₀ : dom →ₛₗ[starRingEnd ℂ] H
  S₀_mem : ∀ x : dom, S₀ x ∈ dom
  S₀_involutive : ∀ x : dom, S₀ ⟨S₀ x, S₀_mem x⟩ = (x : H)

/-- Constructive witness for `UnboundedTomitaOperator ℂ` via complex conjugation on `⊤`. -/
noncomputable def UnboundedTomitaOperator.complexConj : UnboundedTomitaOperator ℂ where
  dom := ⊤
  dense_dom := by simp [dense_iff_closure_eq]
  S₀ :=
    { toFun := fun x => star (x : ℂ)
      map_add' := fun x y => by simp
      map_smul' := fun c x => by simp }
  S₀_mem := fun _ => trivial
  S₀_involutive := fun x => Complex.conj_conj (x : ℂ)

noncomputable instance : Inhabited (UnboundedTomitaOperator ℂ) :=
  ⟨UnboundedTomitaOperator.complexConj⟩

section TomitaPolar

theorem j_apply_tomita_eq_delta_half
    {J : ModularConjugation H} {T : UnboundedTomitaOperator H} {Δ_half : T.dom →ₗ[ℂ] H}
    (hpolar : ∀ x : T.dom, T.S₀ x = J.toLinearIsometry (Δ_half x)) (x : T.dom) :
    J.toLinearIsometry (T.S₀ x) = Δ_half x := by
  rw [hpolar x, J.involutive]

theorem norm_tomita_eq_norm_delta_half
    {J : ModularConjugation H} {T : UnboundedTomitaOperator H} {Δ_half : T.dom →ₗ[ℂ] H}
    (hpolar : ∀ x : T.dom, T.S₀ x = J.toLinearIsometry (Δ_half x)) (x : T.dom) :
    ‖T.S₀ x‖ = ‖Δ_half x‖ := by
  rw [hpolar x, J.toLinearIsometry.norm_map]

/-- Fundamental Tomita–Takesaki inner-product flip:
    `⟪Δ^{1/2} x, Δ^{1/2} y⟫ = ⟪S₀ y, S₀ x⟫` from the polar decomposition `S₀ = J Δ^{1/2}`. -/
theorem inner_delta_half_eq_inner_tomita
    {J : ModularConjugation H} {T : UnboundedTomitaOperator H} {Δ_half : T.dom →ₗ[ℂ] H}
    (hpolar : ∀ x : T.dom, T.S₀ x = J.toLinearIsometry (Δ_half x)) (x y : T.dom) :
    ⟪Δ_half x, Δ_half y⟫_ℂ = ⟪T.S₀ y, T.S₀ x⟫_ℂ := by
  rw [hpolar x, hpolar y, inner_conj_map_map J]
  exact (inner_conj_symm (𝕜 := ℂ) (Δ_half x) (Δ_half y)).symm

end TomitaPolar

end HilbertConjugation

section CompleteHilbertConjugation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem jConj_star (J : ModularConjugation H) (T : H →L[ℂ] H) :
    jConj J (star T) = star (jConj J T) := by
  ext x
  apply ext_inner_right ℂ
  intro y
  have h1 : ⟪jConj J (star T) x, y⟫_ℂ =
      ⟪J.toLinearIsometry ((star T) (J.toLinearIsometry x)),
        J.toLinearIsometry (J.toLinearIsometry y)⟫_ℂ := by
    simp only [jConj, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      J.involutive]
  rw [h1, inner_conj_map_map J, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_left]
  have h2 : star ⟪J.toLinearIsometry x, T (J.toLinearIsometry y)⟫_ℂ =
      ⟪J.toLinearIsometry (J.toLinearIsometry x),
        J.toLinearIsometry (T (J.toLinearIsometry y))⟫_ℂ :=
    (inner_conj_map_map J (J.toLinearIsometry x) (T (J.toLinearIsometry y))).symm
  rw [h2, J.involutive]
  change ⟪x, jConj J T y⟫_ℂ = ⟪(star (jConj J T)) x, y⟫_ℂ
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

/-- Conjugation by Tomita's modular conjugation `J` as a `⋆`-ring automorphism of `B(H)`. -/
noncomputable def jConjStarRingEquiv (J : ModularConjugation H) :
    (H →L[ℂ] H) ≃⋆+* (H →L[ℂ] H) where
  toFun := jConj J
  invFun := jConj J
  left_inv := jConj_involutive J
  right_inv := jConj_involutive J
  map_mul' := jConj_mul J
  map_add' := jConj_add J
  map_star' := jConj_star J

/-- Conjugation by Tomita's modular conjugation `J` as a real `⋆`-algebra automorphism of `B(H)`.
    Because `J` is `ℂ`-antilinear (`jConj_smul_conj`), `jConj J` is `ℝ`-linear rather than
    `ℂ`-linear. -/
noncomputable def jConjStarAlgEquiv (J : ModularConjugation H) :
    (H →L[ℂ] H) ≃⋆ₐ[ℝ] (H →L[ℂ] H) where
  toStarRingEquiv := jConjStarRingEquiv J
  map_smul' := jConj_smul_real J

/-- Under the Tomita modular conjugation hypothesis `x ∈ M ↔ jConj J x ∈ M.commutant`,
    `jConj J` maps `M` into `M.commutant`. -/
theorem jConj_maps_into_commutant (J : ModularConjugation H) (M : VonNeumannAlgebra H)
    (hTomita : ∀ x : H →L[ℂ] H, x ∈ M ↔ jConj J x ∈ M.commutant)
    {x : H →L[ℂ] H} (hx : x ∈ M) :
    jConj J x ∈ M.commutant :=
  (hTomita x).mp hx

/-- Under the Tomita modular conjugation hypothesis `x ∈ M ↔ jConj J x ∈ M.commutant`,
    an operator lies in the commutant `M'` iff its `J`-conjugate lies in `M`. -/
theorem jConj_commutant_iff (J : ModularConjugation H) (M : VonNeumannAlgebra H)
    (hTomita : ∀ x : H →L[ℂ] H, x ∈ M ↔ jConj J x ∈ M.commutant)
    (x : H →L[ℂ] H) :
    x ∈ M.commutant ↔ jConj J x ∈ M := by
  have h := hTomita (jConj J x)
  rw [jConj_involutive] at h
  exact h.symm

/-- **Tomita Commutant–Bicommutant Transport:**
    If `J M' J ⊆ M`, then `jConj J` maps `M'` into `M'' = M`. -/
theorem jConj_mem_of_commutant (J : ModularConjugation H) (M : VonNeumannAlgebra H)
    (hJ_comm : ∀ x ∈ M.commutant, jConj J x ∈ M)
    {x : H →L[ℂ] H} (hx : x ∈ M.commutant) :
    jConj J x ∈ M.commutant.commutant := by
  rw [VonNeumannAlgebra.commutant_commutant]
  exact hJ_comm x hx

/-- Combining `jConj_commutant_iff` with `VonNeumannAlgebra.commutant_commutant`,
    `jConj J` maps `M.commutant` into `M.commutant.commutant = M`. -/
theorem jConj_commutant_mem_bicommutant (J : ModularConjugation H) (M : VonNeumannAlgebra H)
    (hTomita : ∀ x : H →L[ℂ] H, x ∈ M ↔ jConj J x ∈ M.commutant)
    {x : H →L[ℂ] H} (hx : x ∈ M.commutant) :
    jConj J x ∈ M.commutant.commutant := by
  rw [VonNeumannAlgebra.commutant_commutant]
  exact (jConj_commutant_iff J M hTomita x).mp hx

end CompleteHilbertConjugation

end KMSAndTomitaConjugation

#print axioms ModularGroup.trivial
#print axioms cocycleTwist
#print axioms connesCocycle_comp
#print axioms connesCocycle_inv
#print axioms cocycleTwist_connesCocycle_inv_apply
#print axioms cocycleTwist_connesCocycle_inv
#print axioms connesCocycle_comp_inv
#print axioms witnessConnesCocycle
#print axioms isInvariantState_cocycleTwist_of_central
#print axioms isKMSEntirePair_one_apply
#print axioms isKMSEntirePair_invariant_of_strip_constant
#print axioms isKMSEntirePair_invariant_of_bounded_entire
#print axioms hasFDerivAt_kms_compose
#print axioms differentiableOn_kms_strip
#print axioms inner_conj_map_map
#print axioms UnboundedTomitaOperator.complexConj
#print axioms j_apply_tomita_eq_delta_half
#print axioms norm_tomita_eq_norm_delta_half
#print axioms inner_delta_half_eq_inner_tomita
#print axioms jConj_involutive
#print axioms jConj_mul
#print axioms jConj_one
#print axioms jConj_star
#print axioms jConjStarRingEquiv
#print axioms jConjStarAlgEquiv
#print axioms jConj_maps_into_commutant
#print axioms jConj_commutant_iff
#print axioms jConj_mem_of_commutant
#print axioms jConj_commutant_mem_bicommutant

end InfoGeometry.OperatorAlgebra.InfiniteModularTomitaCocycle
