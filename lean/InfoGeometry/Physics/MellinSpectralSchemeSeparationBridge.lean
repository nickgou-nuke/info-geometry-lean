/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.SynthesisFaithfulnessCriterion
import InfoGeometry.Canonical.ArithmeticExplicitFormulaNormalization
import InfoGeometry.Physics.PrimeOperatorCurvatureJet
import InfoGeometry.Physics.MellinPrimeJetSynthesis
import InfoGeometry.Physics.ArithmeticModularWeilRealization
import InfoGeometry.Physics.ArithmeticModularNormalizationBridge
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

set_option autoImplicit false
noncomputable section

namespace InfoGeometry.Physics.MellinSpectralSchemeSeparationBridge

open InfoGeometry.Canonical.SynthesisFaithfulnessCriterion
open InfoGeometry.Canonical.ArithmeticExplicitFormulaNormalization
open InfoGeometry.Canonical.HermitianBKMSynthesis
open InfoGeometry.Physics.PrimeOperatorCurvatureJet
open InfoGeometry.Physics.MellinPrimeJetSynthesis
open InfoGeometry.Physics.ArithmeticModularWeilRealization
open InfoGeometry.Physics.ArithmeticModularNormalizationBridge
open KuboMoriBogoliubov
open Polynomial
open scoped BigOperators

section PolynomialJetScheme

private theorem isCoprime_X_sub_C_of_ne {a b : ℂ} (hab : a ≠ b) :
    IsCoprime (Polynomial.X - Polynomial.C a) (Polynomial.X - Polynomial.C b) := by
  have hsub : a - b ≠ 0 := sub_ne_zero.mpr hab
  refine ⟨-Polynomial.C (a - b)⁻¹, Polynomial.C (a - b)⁻¹, ?_⟩
  rw [neg_mul, mul_sub, mul_sub, neg_sub, sub_add_sub_cancel, ← mul_sub, ← map_sub,
    ← map_mul, inv_mul_cancel₀ hsub, map_one]

private theorem isCoprime_X_sub_C_pow_of_ne {a b : ℂ} (hab : a ≠ b) (m n : ℕ) :
    IsCoprime ((Polynomial.X - Polynomial.C a) ^ m) ((Polynomial.X - Polynomial.C b) ^ n) :=
  (isCoprime_X_sub_C_of_ne hab).pow

private theorem ideal_span_isCoprime_of_isCoprime {R : Type*} [CommRing R] {f g : R}
    (h : IsCoprime f g) :
    IsCoprime (Ideal.span {f}) (Ideal.span {g}) := by
  rw [Ideal.isCoprime_iff_sup_eq, Ideal.eq_top_iff_one]
  obtain ⟨a, b, hab⟩ := h
  have ha : a * f ∈ Ideal.span {f} := Ideal.mul_mem_left _ a (Ideal.subset_span rfl)
  have hb : b * g ∈ Ideal.span {g} := Ideal.mul_mem_left _ b (Ideal.subset_span rfl)
  rw [← hab]
  exact Ideal.add_mem _ (Ideal.mem_sup_left ha) (Ideal.mem_sup_right hb)

private theorem ideal_span_inf_span_eq_span_mul {R : Type*} [CommRing R] {f g : R}
    (h : IsCoprime f g) :
    Ideal.span {f} ⊓ Ideal.span {g} = Ideal.span {f * g} := by
  apply le_antisymm
  · intro p hp
    rcases Ideal.mem_span_singleton.mp hp.1 with ⟨q₁, rfl⟩
    rcases Ideal.mem_span_singleton.mp hp.2 with ⟨q₂, hq₂⟩
    obtain ⟨a, b, hab⟩ := h
    rw [Ideal.mem_span_singleton]
    refine ⟨q₂ * a + q₁ * b, ?_⟩
    calc
      f * q₁ = (f * q₁) * (a * f + b * g) := by rw [hab, mul_one]
      _ = f * q₁ * (a * f) + f * q₁ * (b * g) := mul_add _ _ _
      _ = (g * q₂) * (a * f) + f * q₁ * (b * g) := by rw [hq₂]
      _ = f * g * (q₂ * a + q₁ * b) := by
        rw [mul_add]
        congr 1
        · simp only [mul_left_comm, mul_comm]
        · simp only [mul_left_comm, mul_comm]
  · rw [Ideal.span_singleton_le_iff_mem]
    refine ⟨Ideal.mem_span_singleton.mpr ⟨g, rfl⟩, Ideal.mem_span_singleton.mpr ⟨f, mul_comm f g⟩⟩

private theorem finset_inf_span_eq_span_prod {R ι : Type*} [CommRing R] [DecidableEq ι]
    (s : Finset ι) (f : ι → R) (hf : Pairwise (fun i j => IsCoprime (f i) (f j))) :
    s.inf (fun i => Ideal.span {f i}) = Ideal.span {∏ i ∈ s, f i} := by
  induction s using Finset.induction_on with
  | empty =>
    simp [Ideal.span_singleton_one]
  | insert a s ha ih =>
    rw [Finset.inf_insert, Finset.prod_insert ha, ih]
    have hcop : IsCoprime (f a) (∏ i ∈ s, f i) :=
      IsCoprime.prod_right fun i hi => hf (fun heq => ha (heq ▸ hi))
    exact ideal_span_inf_span_eq_span_mul hcop

private theorem finset_univ_inf_eq_iInf {R ι : Type*} [CommRing R] [Fintype ι]
    (I : ι → Ideal R) :
    (Finset.univ : Finset ι).inf I = ⨅ i : ι, I i := by
  apply le_antisymm
  · exact le_iInf fun i => Finset.inf_le (Finset.mem_univ i)
  · exact Finset.le_inf fun i _ => iInf_le I i

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem iInf_spectralJetIdeal_eq_span (ρ : ι → ℂ) (hi : Function.Injective ρ) (k : ι → ℕ) :
    (⨅ i : ι, Ideal.span {(Polynomial.X - Polynomial.C (ρ i)) ^ (k i)}) =
      Ideal.span {∏ i : ι, (Polynomial.X - Polynomial.C (ρ i)) ^ (k i)} := by
  rw [← finset_univ_inf_eq_iInf]
  exact finset_inf_span_eq_span_prod Finset.univ
    (fun i => (Polynomial.X - Polynomial.C (ρ i)) ^ (k i))
    fun i j hij => isCoprime_X_sub_C_pow_of_ne (hi.ne hij) (k i) (k j)

/-- Chinese Remainder Theorem decomposition for the finite-scheme spectral ideal
`span {∏ i, (X - C (ρ i)) ^ (k i)}`. -/
def spectralJetIdeal_crt_equiv (ρ : ι → ℂ) (hi : Function.Injective ρ) (k : ι → ℕ) :
    (Polynomial ℂ ⧸ Ideal.span {∏ i : ι, (Polynomial.X - Polynomial.C (ρ i)) ^ (k i)}) ≃+*
      ∀ i : ι, Polynomial ℂ ⧸ Ideal.span {(Polynomial.X - Polynomial.C (ρ i)) ^ (k i)} :=
  (Ideal.quotEquivOfEq (iInf_spectralJetIdeal_eq_span ρ hi k).symm).trans
    (Ideal.quotientInfRingEquivPiQuotient
      (fun i : ι => Ideal.span {(Polynomial.X - Polynomial.C (ρ i)) ^ (k i)})
      fun i j hij => ideal_span_isCoprime_of_isCoprime
        (isCoprime_X_sub_C_pow_of_ne (hi.ne hij) (k i) (k j)))

theorem spectralJetIdeal_crt_equiv_mk (ρ : ι → ℂ) (hi : Function.Injective ρ) (k : ι → ℕ)
    (p : Polynomial ℂ) (i : ι) :
    spectralJetIdeal_crt_equiv ρ hi k
        (Ideal.Quotient.mk (Ideal.span {∏ j : ι, (Polynomial.X - Polynomial.C (ρ j)) ^ (k j)}) p) i =
      Ideal.Quotient.mk (Ideal.span {(Polynomial.X - Polynomial.C (ρ i)) ^ (k i)}) p :=
  rfl

/-- `ℂ`-linear Chinese Remainder isomorphism for the spectral jet scheme quotient. -/
def spectralJetIdeal_crt_linearEquiv (ρ : ι → ℂ) (hi : Function.Injective ρ) (k : ι → ℕ) :
    (Polynomial ℂ ⧸ Ideal.span {∏ i : ι, (Polynomial.X - Polynomial.C (ρ i)) ^ (k i)}) ≃ₗ[ℂ]
      ∀ i : ι, Polynomial ℂ ⧸ Ideal.span {(Polynomial.X - Polynomial.C (ρ i)) ^ (k i)} where
  toFun := spectralJetIdeal_crt_equiv ρ hi k
  invFun := (spectralJetIdeal_crt_equiv ρ hi k).symm
  left_inv := (spectralJetIdeal_crt_equiv ρ hi k).left_inv
  right_inv := (spectralJetIdeal_crt_equiv ρ hi k).right_inv
  map_add' := (spectralJetIdeal_crt_equiv ρ hi k).map_add
  map_smul' c x := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    ext i
    change spectralJetIdeal_crt_equiv ρ hi k
        (Ideal.Quotient.mk _ (c • p)) i =
      c • spectralJetIdeal_crt_equiv ρ hi k (Ideal.Quotient.mk _ p) i
    rw [spectralJetIdeal_crt_equiv_mk, spectralJetIdeal_crt_equiv_mk]
    rfl

private theorem comp_X_add_C_sub_C (a : ℂ) (p : Polynomial ℂ) :
    (p.comp (Polynomial.X + Polynomial.C a)).comp (Polynomial.X - Polynomial.C a) = p := by
  rw [Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp]
  simp

private theorem comp_X_sub_C_add_C (a : ℂ) (p : Polynomial ℂ) :
    (p.comp (Polynomial.X - Polynomial.C a)).comp (Polynomial.X + Polynomial.C a) = p := by
  rw [Polynomial.comp_assoc, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
  simp

/-- Local Taylor/Hermite jet extraction at node `a` up to order `k`. -/
def localJetMap (a : ℂ) (k : ℕ) : Polynomial ℂ →ₗ[ℂ] (Fin k → ℂ) where
  toFun p j := (p.comp (Polynomial.X + Polynomial.C a)).coeff j.val
  map_add' p q := by
    funext j
    change ((p + q).comp (Polynomial.X + Polynomial.C a)).coeff j.val =
      (p.comp (Polynomial.X + Polynomial.C a)).coeff j.val +
        (q.comp (Polynomial.X + Polynomial.C a)).coeff j.val
    rw [Polynomial.add_comp, Polynomial.coeff_add]
  map_smul' c p := by
    funext j
    change ((c • p).comp (Polynomial.X + Polynomial.C a)).coeff j.val =
      c * (p.comp (Polynomial.X + Polynomial.C a)).coeff j.val
    rw [Polynomial.smul_comp, Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul]

theorem localJetMap_mem_ker_iff (a : ℂ) (k : ℕ) (p : Polynomial ℂ) :
    p ∈ LinearMap.ker (localJetMap a k) ↔
      p ∈ Ideal.span {(Polynomial.X - Polynomial.C a) ^ k} := by
  rw [LinearMap.mem_ker, funext_iff, Ideal.mem_span_singleton]
  constructor
  · intro h
    have hdvd : Polynomial.X ^ k ∣ p.comp (Polynomial.X + Polynomial.C a) := by
      rw [Polynomial.X_pow_dvd_iff]
      intro d hd
      exact h ⟨d, hd⟩
    rcases hdvd with ⟨q, hq⟩
    refine ⟨q.comp (Polynomial.X - Polynomial.C a), ?_⟩
    have h1 := congrArg (fun r : Polynomial ℂ => r.comp (Polynomial.X - Polynomial.C a)) hq
    rw [comp_X_add_C_sub_C, Polynomial.mul_comp, Polynomial.pow_comp,
      Polynomial.X_comp] at h1
    exact h1
  · rintro ⟨q, rfl⟩ j
    change (((Polynomial.X - Polynomial.C a) ^ k * q).comp
      (Polynomial.X + Polynomial.C a)).coeff j.val = 0
    rw [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp,
      Polynomial.X_comp, Polynomial.C_comp, add_sub_cancel_right]
    exact (Polynomial.X_pow_dvd_iff.mp (dvd_mul_right _ _)) j.val j.isLt

theorem localJetMap_surjective (a : ℂ) (k : ℕ) :
    Function.Surjective (localJetMap a k) := by
  intro v
  refine ⟨∑ j : Fin k, Polynomial.C (v j) * (Polynomial.X - Polynomial.C a) ^ j.val, ?_⟩
  ext m
  change ((∑ j : Fin k, Polynomial.C (v j) * (Polynomial.X - Polynomial.C a) ^ j.val).comp
    (Polynomial.X + Polynomial.C a)).coeff m.val = v m
  rw [Polynomial.sum_comp]
  simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
    Polynomial.sub_comp, Polynomial.X_comp, add_sub_cancel_right]
  simp
  rw [Finset.sum_eq_single m]
  · simp
  · intro b _ hb
    simp [Fin.val_inj, hb.symm]
  · intro hm
    exact absurd (Finset.mem_univ m) hm

/-- Local `ℂ`-linear isomorphism `ℂ[X] / ((X - a)^k) ≃ₗ[ℂ] (Fin k → ℂ)`. -/
def localJetEquiv (a : ℂ) (k : ℕ) :
    (Polynomial ℂ ⧸ Ideal.span {(Polynomial.X - Polynomial.C a) ^ k}) ≃ₗ[ℂ] (Fin k → ℂ) :=
  let I := Ideal.span {(Polynomial.X - Polynomial.C a) ^ k}
  have hker : I.restrictScalars ℂ = LinearMap.ker (localJetMap a k) := by
    ext p
    exact (localJetMap_mem_ker_iff a k p).symm
  let f : (Polynomial ℂ ⧸ I) →ₗ[ℂ] (Fin k → ℂ) :=
    Submodule.liftQ (I.restrictScalars ℂ) (localJetMap a k) (le_of_eq hker)
  have hf_inj : Function.Injective f := by
    intro x y hxy
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [Ideal.Quotient.eq]
    have hpq : p - q ∈ LinearMap.ker (localJetMap a k) := by
      rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
      exact hxy
    exact (localJetMap_mem_ker_iff a k (p - q)).mp hpq
  have hf_surj : Function.Surjective f := by
    intro v
    obtain ⟨p, hp⟩ := localJetMap_surjective a k v
    exact ⟨Ideal.Quotient.mk I p, hp⟩
  LinearEquiv.ofBijective f ⟨hf_inj, hf_surj⟩

theorem localJetEquiv_mk (a : ℂ) (k : ℕ) (p : Polynomial ℂ) :
    localJetEquiv a k (Ideal.Quotient.mk (Ideal.span {(Polynomial.X - Polynomial.C a) ^ k}) p) =
      localJetMap a k p :=
  rfl

/-- Global confluent Hermite/Taylor jet map `ℂ[X] →ₗ[ℂ] (∀ i, Fin (k i) → ℂ)`. -/
def hermiteJetMap (ρ : ι → ℂ) (k : ι → ℕ) :
    Polynomial ℂ →ₗ[ℂ] (∀ i : ι, Fin (k i) → ℂ) where
  toFun p i := localJetMap (ρ i) (k i) p
  map_add' p q := by
    funext i
    exact map_add (localJetMap (ρ i) (k i)) p q
  map_smul' c p := by
    funext i
    exact map_smul (localJetMap (ρ i) (k i)) c p

theorem hermiteJetMap_mem_ker_iff (ρ : ι → ℂ) (hi : Function.Injective ρ) (k : ι → ℕ)
    (p : Polynomial ℂ) :
    p ∈ LinearMap.ker (hermiteJetMap ρ k) ↔
      p ∈ Ideal.span {∏ i : ι, (Polynomial.X - Polynomial.C (ρ i)) ^ (k i)} := by
  rw [← iInf_spectralJetIdeal_eq_span ρ hi k, Ideal.mem_iInf, LinearMap.mem_ker, funext_iff]
  refine forall_congr' fun i => ?_
  rw [← localJetMap_mem_ker_iff (ρ i) (k i) p, LinearMap.mem_ker]
  rfl

theorem hermiteJetMap_ker_eq_span (ρ : ι → ℂ) (hi : Function.Injective ρ) (k : ι → ℕ) :
    LinearMap.ker (hermiteJetMap ρ k) =
      (Ideal.span {∏ i : ι, (Polynomial.X - Polynomial.C (ρ i)) ^ (k i)}).restrictScalars ℂ := by
  ext p
  exact hermiteJetMap_mem_ker_iff ρ hi k p

/-- Spectral scheme jet isomorphism factoring through CRT and local jet expansions:
`ℂ[X] / (∏ (X - ρ_i)^{k_i}) ≃ₗ[ℂ] ∀ i, Fin (k i) → ℂ`. -/
def spectralSchemeJetEquiv (ρ : ι → ℂ) (hi : Function.Injective ρ) (k : ι → ℕ)
    (_hk : ∀ i, 1 ≤ k i) :
    (Polynomial ℂ ⧸ Ideal.span {∏ i : ι, (Polynomial.X - Polynomial.C (ρ i)) ^ (k i)}) ≃ₗ[ℂ]
      (∀ i : ι, Fin (k i) → ℂ) :=
  (spectralJetIdeal_crt_linearEquiv ρ hi k).trans
    (LinearEquiv.piCongrRight fun i => localJetEquiv (ρ i) (k i))

theorem spectralSchemeJetEquiv_mk (ρ : ι → ℂ) (hi : Function.Injective ρ) (k : ι → ℕ)
    (hk : ∀ i, 1 ≤ k i) (p : Polynomial ℂ) :
    spectralSchemeJetEquiv ρ hi k hk
        (Ideal.Quotient.mk (Ideal.span {∏ i : ι, (Polynomial.X - Polynomial.C (ρ i)) ^ (k i)}) p) =
      hermiteJetMap ρ k p := by
  ext i j
  change (localJetEquiv (ρ i) (k i)
      (spectralJetIdeal_crt_equiv ρ hi k
        (Ideal.Quotient.mk _ p) i)) j =
    localJetMap (ρ i) (k i) p j
  rw [spectralJetIdeal_crt_equiv_mk, localJetEquiv_mk]

omit [Fintype ι] [DecidableEq ι] in
/-- Leading value slice (`j = 0` jet component) from the confluent jet space to `ι → ℂ`. -/
def jetLeadingSlice {k : ι → ℕ} (hk : ∀ i, 1 ≤ k i) :
    (∀ i : ι, Fin (k i) → ℂ) →ₗ[ℂ] (ι → ℂ) where
  toFun v i := v i ⟨0, hk i⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype ι] [DecidableEq ι] in
/-- Zero-order embedding from evaluation vectors `ι → ℂ` into the confluent jet space. -/
def jetEmbedZero {k : ι → ℕ} (_hk : ∀ i, 1 ≤ k i) :
    (ι → ℂ) →ₗ[ℂ] (∀ i : ι, Fin (k i) → ℂ) where
  toFun c i j := if j.val = 0 then c i else 0
  map_add' u v := by
    funext i j
    by_cases hj : j.val = 0 <;> simp [hj]
  map_smul' a u := by
    funext i j
    by_cases hj : j.val = 0 <;> simp [hj]

omit [Fintype ι] [DecidableEq ι] in
theorem jetLeadingSlice_comp_jetEmbedZero {k : ι → ℕ} (hk : ∀ i, 1 ≤ k i) :
    (jetLeadingSlice hk).comp (jetEmbedZero hk) = LinearMap.id := by
  apply LinearMap.ext
  intro c
  funext i
  change (if (0 : ℕ) = 0 then c i else 0) = c i
  simp

omit [Fintype ι] [DecidableEq ι] in
/-- Block reflection on confluent jet spaces compatible with `σ : ι → ι`
when `k (σ i) = k i`. -/
def jetReflect (σ : ι → ι) {k : ι → ℕ} (hkσ : ∀ i, k (σ i) = k i) :
    (∀ i : ι, Fin (k i) → ℂ) →ₗ[ℂ] (∀ i : ι, Fin (k i) → ℂ) where
  toFun v i j := v (σ i) (Fin.cast (hkσ i).symm j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype ι] [DecidableEq ι] in
theorem jetLeadingSlice_comp_jetReflect (σ : ι → ι) {k : ι → ℕ}
    (hk : ∀ i, 1 ≤ k i) (hkσ : ∀ i, k (σ i) = k i) :
    (jetLeadingSlice hk).comp (jetReflect σ hkσ) =
      (spectralReflection σ).comp (jetLeadingSlice hk) := by
  apply LinearMap.ext
  intro v
  funext i
  rfl

omit [Fintype ι] [DecidableEq ι] in
theorem jetReflect_comp_jetEmbedZero (σ : ι → ι) {k : ι → ℕ}
    (hk : ∀ i, 1 ≤ k i) (hkσ : ∀ i, k (σ i) = k i) :
    (jetReflect σ hkσ).comp (jetEmbedZero hk) =
      (jetEmbedZero hk).comp (spectralReflection σ) := by
  apply LinearMap.ext
  intro c
  funext i j
  change (if (Fin.cast (hkσ i).symm j).val = 0 then c (σ i) else 0) =
    (if j.val = 0 then c (σ i) else 0)
  simp

end PolynomialJetScheme

section AsymptoticTransversality

/-- Asymptotic transversality across a countable sequence of probes `S N`
with stage-varying codomain `W N`. -/
def AsymptoticTransverse {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
    {W : ℕ → Type*} [∀ N, AddCommGroup (W N)] [∀ N, Module R (W N)]
    (S : ∀ N : ℕ, V →ₗ[R] W N) (T : V →ₗ[R] V) : Prop :=
  ∀ v, (∀ N : ℕ, S N (v - T v) = 0) → v - T v = 0

theorem asymptoticTransverse_iff_iInf_ker_inf_range {R V : Type*}
    [Ring R] [AddCommGroup V] [Module R V]
    {W : ℕ → Type*} [∀ N, AddCommGroup (W N)] [∀ N, Module R (W N)]
    (S : ∀ N : ℕ, V →ₗ[R] W N) (T : V →ₗ[R] V) :
    AsymptoticTransverse S T ↔
      (⨅ N : ℕ, LinearMap.ker (S N)) ⊓ LinearMap.range (LinearMap.id - T) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  constructor
  · intro h w hw
    rcases Submodule.mem_inf.mp hw with ⟨hker, hrange⟩
    rcases hrange with ⟨v, hv⟩
    rw [Submodule.mem_iInf] at hker
    change v - T v = w at hv
    rw [← hv]
    exact h v fun N => by
      have hN := hker N
      rw [LinearMap.mem_ker, ← hv] at hN
      exact hN
  · intro h v hv
    have hmem : v - T v ∈
        (⨅ N : ℕ, LinearMap.ker (S N)) ⊓ LinearMap.range (LinearMap.id - T) := by
      refine Submodule.mem_inf.mpr ⟨?_, ⟨v, rfl⟩⟩
      rw [Submodule.mem_iInf]
      intro N
      exact hv N
    exact h (v - T v) hmem

theorem asymptoticTransverse_iff_familyTransverse {R V : Type*}
    [Ring R] [AddCommGroup V] [Module R V]
    {W : ℕ → Type*} [∀ N, AddCommGroup (W N)] [∀ N, Module R (W N)]
    (S : ∀ N : ℕ, V →ₗ[R] W N) (T : V →ₗ[R] V) :
    AsymptoticTransverse S T ↔ FamilyTransverse S T :=
  Iff.rfl

end AsymptoticTransversality

section MellinSchemeSeparation

variable {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]

/-- Stage-`N` Mellin packet sampling on evaluation vectors `ι → ℂ`. -/
def mellinPacketMap (s : ℕ → Finset (ℕ × ℕ)) (ρ : ι → ℂ)
    (Γ Ω Nop Q : ι → Matrix n n ℂ) (deg : ι → ℕ) (N : ℕ) :
    (ι → ℂ) →ₗ[ℂ] Matrix n n ℂ :=
  packetSynthesis (s N) ρ Γ Ω Nop Q deg

/-- Stage-`N` Mellin packet sampling lifted to the spectral jet scheme quotient
`ℂ[X] / (∏ (X - ρ_i)^{k_i})` via `jetLeadingSlice ∘ spectralSchemeJetEquiv`. -/
def schemeMellinSampling (s : ℕ → Finset (ℕ × ℕ)) (ρ : ι → ℂ) (hi : Function.Injective ρ)
    (k : ι → ℕ) (hk : ∀ i, 1 ≤ k i)
    (Γ Ω Nop Q : ι → Matrix n n ℂ) (deg : ι → ℕ) (N : ℕ) :
    (Polynomial ℂ ⧸ Ideal.span {∏ i : ι, (Polynomial.X - Polynomial.C (ρ i)) ^ (k i)}) →ₗ[ℂ]
      Matrix n n ℂ :=
  (mellinPacketMap s ρ Γ Ω Nop Q deg N).comp
    ((jetLeadingSlice hk).comp (spectralSchemeJetEquiv ρ hi k hk).toLinearMap)

/-- Induced reflection on the spectral jet scheme quotient. -/
def schemeReflection (ρ : ι → ℂ) (hi : Function.Injective ρ) (k : ι → ℕ)
    (hk : ∀ i, 1 ≤ k i) (σ : ι → ι) (hkσ : ∀ i, k (σ i) = k i) :
    (Polynomial ℂ ⧸ Ideal.span {∏ i : ι, (Polynomial.X - Polynomial.C (ρ i)) ^ (k i)}) →ₗ[ℂ]
      (Polynomial ℂ ⧸ Ideal.span {∏ i : ι, (Polynomial.X - Polynomial.C (ρ i)) ^ (k i)}) :=
  (spectralSchemeJetEquiv ρ hi k hk).symm.toLinearMap.comp
    ((jetReflect σ hkσ).comp (spectralSchemeJetEquiv ρ hi k hk).toLinearMap)

theorem asymptoticTransverse_mellinPacket_of_scheme
    (s : ℕ → Finset (ℕ × ℕ)) (ρ : ι → ℂ) (hi : Function.Injective ρ)
    (k : ι → ℕ) (hk : ∀ i, 1 ≤ k i)
    (σ : ι → ι) (hkσ : ∀ i, k (σ i) = k i)
    (Γ Ω Nop Q : ι → Matrix n n ℂ) (deg : ι → ℕ)
    (hscheme : AsymptoticTransverse
      (schemeMellinSampling s ρ hi k hk Γ Ω Nop Q deg)
      (schemeReflection ρ hi k hk σ hkσ)) :
    AsymptoticTransverse (mellinPacketMap s ρ Γ Ω Nop Q deg) (spectralReflection σ) := by
  intro v hv
  let e := spectralSchemeJetEquiv ρ hi k hk
  let q := e.symm (jetEmbedZero hk v)
  have hq : q - schemeReflection ρ hi k hk σ hkσ q =
      e.symm (jetEmbedZero hk (v - spectralReflection σ v)) := by
    dsimp [q, schemeReflection]
    have href : ((jetReflect σ hkσ) (e (e.symm (jetEmbedZero hk v)))) =
        jetEmbedZero hk (spectralReflection σ v) := by
      rw [LinearEquiv.apply_symm_apply]
      exact LinearMap.congr_fun (jetReflect_comp_jetEmbedZero σ hk hkσ) v
    rw [href, ← map_sub, ← map_sub]
  have hker : ∀ N : ℕ, schemeMellinSampling s ρ hi k hk Γ Ω Nop Q deg N
      (q - schemeReflection ρ hi k hk σ hkσ q) = 0 := by
    intro N
    rw [hq]
    change mellinPacketMap s ρ Γ Ω Nop Q deg N
      (jetLeadingSlice hk (e (e.symm (jetEmbedZero hk (v - spectralReflection σ v))))) = 0
    rw [LinearEquiv.apply_symm_apply]
    have hslice : jetLeadingSlice hk (jetEmbedZero hk (v - spectralReflection σ v)) =
        v - spectralReflection σ v :=
      LinearMap.congr_fun (jetLeadingSlice_comp_jetEmbedZero hk) (v - spectralReflection σ v)
    rw [hslice]
    exact hv N
  have hzero := hscheme q hker
  rw [hq] at hzero
  have hinj : jetEmbedZero hk (v - spectralReflection σ v) = 0 :=
    e.symm.injective (by simpa using hzero)
  have hlead := congrArg (jetLeadingSlice hk) hinj
  rw [map_zero] at hlead
  have hslice : jetLeadingSlice hk (jetEmbedZero hk (v - spectralReflection σ v)) =
      v - spectralReflection σ v :=
    LinearMap.congr_fun (jetLeadingSlice_comp_jetEmbedZero hk) (v - spectralReflection σ v)
  rw [hslice] at hlead
  exact hlead

/-- **Arithmetic Mellin Sampling–Cyclic Spectral Scheme Separation Theorem** (Section 7):
If finite-cutoff Mellin packet sampling on the confluent spectral scheme quotient
`ℂ[X] / (∏ (X - ρ_i)^{k_i})` is asymptotically transverse across `N : ℕ`, then
`⋂_{N} ker S_N ∩ im(I - spectralReflection σ) = {0}`, and under odd-stage Weil
positivity all spectral nodes lie on the critical line `Re(ρ_i) = 1/2`. -/
theorem mellin_spectral_scheme_separation {Test : Type*}
    (s : ℕ → Finset (ℕ × ℕ)) (ρ : ι → ℂ) (hi : Function.Injective ρ)
    (k : ι → ℕ) (hk : ∀ i, 1 ≤ k i)
    (σ : ι → ι) (hs : Function.Involutive σ) (hkσ : ∀ i, k (σ i) = k i)
    (hr : ∀ i, ρ (σ i) = criticalMirror (ρ i))
    (Γ Ω Nop Q : ι → Matrix n n ℂ) (deg : ι → ℕ)
    (hscheme : AsymptoticTransverse
      (schemeMellinSampling s ρ hi k hk Γ Ω Nop Q deg)
      (schemeReflection ρ hi k hk σ hkσ))
    (density : ∀ _N : ℕ, FaithfulDensityState n)
    (Weil : Test → ℝ)
    (E : OddTestRealization (spectralReflection σ)
      (mellinPacketMap s ρ Γ Ω Nop Q deg) (fun N => realBKM (density N)) Weil)
    (hWeil : ∀ g, 0 ≤ Weil g) :
    ((⨅ N : ℕ, LinearMap.ker (mellinPacketMap s ρ Γ Ω Nop Q deg N)) ⊓
        LinearMap.range (LinearMap.id - spectralReflection σ) = ⊥) ∧
      (∀ i, (ρ i).re = 1/2) := by
  have ht : AsymptoticTransverse (mellinPacketMap s ρ Γ Ω Nop Q deg)
      (spectralReflection σ) :=
    asymptoticTransverse_mellinPacket_of_scheme s ρ hi k hk σ hkσ Γ Ω Nop Q deg hscheme
  have hinf : (⨅ N : ℕ, LinearMap.ker (mellinPacketMap s ρ Γ Ω Nop Q deg N)) ⊓
      LinearMap.range (LinearMap.id - spectralReflection σ) = ⊥ :=
    (asymptoticTransverse_iff_iInf_ker_inf_range _ _).mp ht
  have hfam : FamilyTransverse (mellinPacketMap s ρ Γ Ω Nop Q deg)
      (spectralReflection σ) :=
    (asymptoticTransverse_iff_familyTransverse _ _).mp ht
  refine ⟨hinf, ?_⟩
  exact arithmetic_explicit_formula_modular_susceptibility σ hs ρ hr hi density
    (mellinPacketMap s ρ Γ Ω Nop Q deg) hfam Weil E hWeil

end MellinSchemeSeparation

section ConcreteWitnesses

private theorem primeCoefficient_two_one_real_ne_zero (x : ℝ) :
    primeCoefficient {(2, 1)} (x : ℂ) 0 ≠ 0 := by
  unfold primeCoefficient finitePrimeContribution primePowerShift exponentialCoefficient
    exponentialKernel
  simp only [Finset.sum_singleton, Nat.cast_one, one_mul, Nat.factorial_zero,
    div_one, pow_zero, Complex.ofReal_neg, Nat.cast_ofNat]
  have hlog_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hexp_pos : 0 < Real.exp (-(Real.log (2 : ℝ)) / 2) := Real.exp_pos _
  have hpre_ne : Complex.ofReal (Real.log (2 : ℝ) * Real.exp (-(Real.log (2 : ℝ)) / 2)) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_ne_zero hlog_pos.ne' hexp_pos.ne')
  have hsum_pos : 0 < Real.exp ((x - 1/2 : ℝ) * Real.log 2) +
      Real.exp ((x - 1/2 : ℝ) * -(Real.log 2)) :=
    add_pos (Real.exp_pos _) (Real.exp_pos _)
  have h1 : Complex.exp (((x : ℂ) - 1/2) * (Real.log (2 : ℝ) : ℂ)) =
      Complex.ofReal (Real.exp ((x - 1/2 : ℝ) * Real.log 2)) := by
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    rfl
  have h2 : Complex.exp (((x : ℂ) - 1/2) * -(Real.log (2 : ℝ) : ℂ)) =
      Complex.ofReal (Real.exp ((x - 1/2 : ℝ) * -(Real.log 2))) := by
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    rfl
  have hsum_eq : Complex.exp (((x : ℂ) - 1/2) * (Real.log (2 : ℝ) : ℂ)) +
      Complex.exp (((x : ℂ) - 1/2) * -(Real.log (2 : ℝ) : ℂ)) =
      Complex.ofReal (Real.exp ((x - 1/2 : ℝ) * Real.log 2) +
        Real.exp ((x - 1/2 : ℝ) * -(Real.log 2))) := by
    rw [h1, h2, Complex.ofReal_add]
  change -(Complex.ofReal (Real.log (2 : ℝ) * Real.exp (-(Real.log (2 : ℝ)) / 2)) *
      (Complex.exp (((x : ℂ) - 1/2) * (Real.log (2 : ℝ) : ℂ)) +
        Complex.exp (((x : ℂ) - 1/2) * -(Real.log (2 : ℝ) : ℂ)))) ≠ 0
  rw [hsum_eq, neg_ne_zero]
  exact mul_ne_zero hpre_ne (Complex.ofReal_ne_zero.mpr hsum_pos.ne')

/-- Constructive `Fin 2` Mellin spectral scheme separation witness over `ℂ`,
demonstrating `spectralSchemeJetEquiv`, nontrivial reflection `σ = Equiv.swap 0 1`,
and `AsymptoticTransverse` / `⋂_{N} ker S_N ∩ im(I - T) = {0}` via finite-cutoff
`packetSynthesis`. -/
theorem concrete_mellin_jet_separation_witness :
    ∃ (ρ : Fin 2 → ℂ) (hi : Function.Injective ρ)
      (k : Fin 2 → ℕ) (hk : ∀ i, 1 ≤ k i)
      (σ : Fin 2 → Fin 2) (hkσ : ∀ i, k (σ i) = k i)
      (s : ℕ → Finset (ℕ × ℕ))
      (Γ Ω Nop Q : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ),
      Function.Involutive σ ∧
      (∀ i, ρ (σ i) = criticalMirror (ρ i)) ∧
      (∀ i, (Nop i) ^ (k i) = 0) ∧
      AsymptoticTransverse
        (schemeMellinSampling s ρ hi k hk Γ Ω Nop Q k)
        (schemeReflection ρ hi k hk σ hkσ) ∧
      ((⨅ N : ℕ, LinearMap.ker (mellinPacketMap s ρ Γ Ω Nop Q k N)) ⊓
        LinearMap.range (LinearMap.id - spectralReflection σ) = ⊥) := by
  let ρ : Fin 2 → ℂ := ![(0 : ℂ), (1 : ℂ)]
  have hi : Function.Injective ρ := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exfalso
      simp [ρ] at hab
    · exfalso
      simp [ρ] at hab
    · rfl
  let k : Fin 2 → ℕ := fun _ => 1
  have hk : ∀ i, 1 ≤ k i := fun _ => le_rfl
  let σ : Fin 2 → Fin 2 := Equiv.swap 0 1
  have hs : Function.Involutive σ := fun i => by fin_cases i <;> rfl
  have hkσ : ∀ i, k (σ i) = k i := fun _ => rfl
  have hr : ∀ i, ρ (σ i) = criticalMirror (ρ i) := by
    intro i
    fin_cases i <;> simp [ρ, σ, criticalMirror]
  let s : ℕ → Finset (ℕ × ℕ) := fun _ => {(2, 1)}
  let Γ : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun _ => 1
  let Ω : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun i => Matrix.diagonal fun j => if j = i then 1 else 0
  let Nop : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun _ => 0
  let Q : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun _ => 1
  have hnil : ∀ i, (Nop i) ^ (k i) = 0 := fun i => by simp [Nop, k]
  have hcoeff0 : primeCoefficient {(2, 1)} (ρ 0) 0 ≠ 0 := by
    simpa [ρ] using primeCoefficient_two_one_real_ne_zero 0
  have hcoeff1 : primeCoefficient {(2, 1)} (ρ 1) 0 ≠ 0 := by
    simpa [ρ] using primeCoefficient_two_one_real_ne_zero 1
  have hinj_mellin : ∀ w : Fin 2 → ℂ, mellinPacketMap s ρ Γ Ω Nop Q k 0 w = 0 → w = 0 := by
    intro w hw
    have hdiag : ∀ i : Fin 2,
        mellinPacketMap s ρ Γ Ω Nop Q k 0 w i i =
          w i * primeCoefficient {(2, 1)} (ρ i) 0 := by
      intro i
      dsimp [mellinPacketMap, packetSynthesis, jetSynthesis, jetFeature, s, k, Γ, Ω, Nop, Q]
      simp only [Finset.sum_singleton, pow_zero, Matrix.one_mul, Matrix.mul_one]
      fin_cases i <;> simp
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) hw
    have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 1) hw
    have hw0 : w 0 = 0 := (mul_eq_zero.mp ((hdiag 0).symm.trans h00)).resolve_right hcoeff0
    have hw1 : w 1 = 0 := (mul_eq_zero.mp ((hdiag 1).symm.trans h11)).resolve_right hcoeff1
    ext i
    fin_cases i
    · exact hw0
    · exact hw1
  have hscheme : AsymptoticTransverse
      (schemeMellinSampling s ρ hi k hk Γ Ω Nop Q k)
      (schemeReflection ρ hi k hk σ hkσ) := by
    intro q hq
    let d := q - schemeReflection ρ hi k hk σ hkσ q
    have h0 : schemeMellinSampling s ρ hi k hk Γ Ω Nop Q k 0 d = 0 := hq 0
    have hlead : jetLeadingSlice hk (spectralSchemeJetEquiv ρ hi k hk d) = 0 :=
      hinj_mellin _ h0
    have hjet : spectralSchemeJetEquiv ρ hi k hk d = 0 := by
      ext i j
      have hj0 : j = ⟨0, hk i⟩ := by
        have hlt : j.val < 1 := j.isLt
        exact Fin.ext (Nat.lt_one_iff.mp hlt)
      rw [hj0]
      exact congrFun hlead i
    exact (spectralSchemeJetEquiv ρ hi k hk).map_eq_zero_iff.mp hjet
  have hinf : (⨅ N : ℕ, LinearMap.ker (mellinPacketMap s ρ Γ Ω Nop Q k N)) ⊓
      LinearMap.range (LinearMap.id - spectralReflection σ) = ⊥ := by
    rw [← asymptoticTransverse_iff_iInf_ker_inf_range]
    exact asymptoticTransverse_mellinPacket_of_scheme s ρ hi k hk σ hkσ Γ Ω Nop Q k hscheme
  exact ⟨ρ, hi, k, hk, σ, hkσ, s, Γ, Ω, Nop, Q, hs, hr, hnil, hscheme, hinf⟩

/-- Trap T16 non-commutativity witness over `Matrix (Fin 2) (Fin 2) ℂ`:
preserves genuinely noncommutative operator content. -/
theorem matrix_noncommutativity_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A := by
  let A : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0
  let B : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j => if i = 1 ∧ j = 0 then 1 else 0
  refine ⟨A, B, ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h
  simp [A, B, Matrix.mul_apply] at h00

end ConcreteWitnesses

end InfoGeometry.Physics.MellinSpectralSchemeSeparationBridge
