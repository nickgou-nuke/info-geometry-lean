/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Physics.MellinSpectralSchemeSeparationBridge
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.Algebra.Equiv

set_option autoImplicit false
noncomputable section

namespace InfoGeometry.Physics.MellinArtinianSchemeFullJetBridge

open InfoGeometry.Canonical.SynthesisFaithfulnessCriterion
open InfoGeometry.Canonical.ArithmeticExplicitFormulaNormalization
open InfoGeometry.Canonical.HermitianBKMSynthesis
open InfoGeometry.Physics.PrimeOperatorCurvatureJet
open InfoGeometry.Physics.MellinPrimeJetSynthesis
open InfoGeometry.Physics.ArithmeticModularWeilRealization
open InfoGeometry.Physics.ArithmeticModularNormalizationBridge
open InfoGeometry.Physics.MellinSpectralSchemeSeparationBridge
open KuboMoriBogoliubov
open Polynomial
open scoped BigOperators

section ArtinianSchemeAlgEquiv

/-- Truncated polynomial algebra `ℂ[ε] / (ε^k)` representing the length-`k`
fat point at the origin. -/
abbrev TruncatedJetAlgebra (k : ℕ) :=
  Polynomial ℂ ⧸ Ideal.span {(Polynomial.X : Polynomial ℂ) ^ k}

private def shiftAddAlgHom (a : ℂ) : Polynomial ℂ →ₐ[ℂ] Polynomial ℂ where
  toFun p := p.comp (Polynomial.X + Polynomial.C a)
  map_one' := Polynomial.one_comp
  map_mul' p q := Polynomial.mul_comp p q _
  map_zero' := Polynomial.zero_comp
  map_add' _ _ := Polynomial.add_comp
  commutes' c := by
    change (Polynomial.C c).comp (Polynomial.X + Polynomial.C a) = Polynomial.C c
    exact Polynomial.C_comp

private def shiftSubAlgHom (a : ℂ) : Polynomial ℂ →ₐ[ℂ] Polynomial ℂ where
  toFun p := p.comp (Polynomial.X - Polynomial.C a)
  map_one' := Polynomial.one_comp
  map_mul' p q := Polynomial.mul_comp p q _
  map_zero' := Polynomial.zero_comp
  map_add' _ _ := Polynomial.add_comp
  commutes' c := by
    change (Polynomial.C c).comp (Polynomial.X - Polynomial.C a) = Polynomial.C c
    exact Polynomial.C_comp

private theorem shiftAddAlgHom_comp_sub (a : ℂ) (p : Polynomial ℂ) :
    shiftSubAlgHom a (shiftAddAlgHom a p) = p := by
  change (p.comp (Polynomial.X + Polynomial.C a)).comp (Polynomial.X - Polynomial.C a) = p
  rw [Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp]
  simp

private theorem shiftSubAlgHom_comp_add (a : ℂ) (p : Polynomial ℂ) :
    shiftAddAlgHom a (shiftSubAlgHom a p) = p := by
  change (p.comp (Polynomial.X - Polynomial.C a)).comp (Polynomial.X + Polynomial.C a) = p
  rw [Polynomial.comp_assoc, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
  simp

private def localJetForwardAlgHom (a : ℂ) (k : ℕ) :
    (Polynomial ℂ ⧸ Ideal.span {(Polynomial.X - Polynomial.C a) ^ k}) →ₐ[ℂ]
      TruncatedJetAlgebra k :=
  Ideal.Quotient.liftₐ
    (Ideal.span {(Polynomial.X - Polynomial.C a) ^ k})
    ((Ideal.Quotient.mkₐ ℂ (Ideal.span {(Polynomial.X : Polynomial ℂ) ^ k})).comp
      (shiftAddAlgHom a))
    (by
      intro p hp
      rw [Ideal.mem_span_singleton] at hp
      rcases hp with ⟨q, rfl⟩
      change Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial ℂ) ^ k})
        (((Polynomial.X - Polynomial.C a) ^ k * q).comp (Polynomial.X + Polynomial.C a)) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton,
        Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp,
        Polynomial.X_comp, Polynomial.C_comp, add_sub_cancel_right]
      exact dvd_mul_right _ _)

private def localJetBackwardAlgHom (a : ℂ) (k : ℕ) :
    TruncatedJetAlgebra k →ₐ[ℂ]
      (Polynomial ℂ ⧸ Ideal.span {(Polynomial.X - Polynomial.C a) ^ k}) :=
  Ideal.Quotient.liftₐ
    (Ideal.span {(Polynomial.X : Polynomial ℂ) ^ k})
    ((Ideal.Quotient.mkₐ ℂ (Ideal.span {(Polynomial.X - Polynomial.C a) ^ k})).comp
      (shiftSubAlgHom a))
    (by
      intro p hp
      rw [Ideal.mem_span_singleton] at hp
      rcases hp with ⟨q, rfl⟩
      change Ideal.Quotient.mk (Ideal.span {(Polynomial.X - Polynomial.C a) ^ k})
        (((Polynomial.X : Polynomial ℂ) ^ k * q).comp (Polynomial.X - Polynomial.C a)) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton,
        Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp]
      exact dvd_mul_right _ _)

/-- Local `ℂ`-algebra isomorphism
`ℂ[X] / ((X - a)^k) ≃ₐ[ℂ] ℂ[ε] / (ε^k)`. -/
def localJetAlgEquiv (a : ℂ) (k : ℕ) :
    (Polynomial ℂ ⧸ Ideal.span {(Polynomial.X - Polynomial.C a) ^ k}) ≃ₐ[ℂ]
      TruncatedJetAlgebra k :=
  AlgEquiv.ofAlgHom (localJetForwardAlgHom a k) (localJetBackwardAlgHom a k)
    (by
      ext x
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
      change Ideal.Quotient.mk _ (shiftAddAlgHom a (shiftSubAlgHom a p)) = Ideal.Quotient.mk _ p
      rw [shiftSubAlgHom_comp_add])
    (by
      ext x
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
      change Ideal.Quotient.mk _ (shiftSubAlgHom a (shiftAddAlgHom a p)) = Ideal.Quotient.mk _ p
      rw [shiftAddAlgHom_comp_sub])

theorem localJetAlgEquiv_mk (a : ℂ) (k : ℕ) (p : Polynomial ℂ) :
    localJetAlgEquiv a k
        (Ideal.Quotient.mk (Ideal.span {(Polynomial.X - Polynomial.C a) ^ k}) p) =
      Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial ℂ) ^ k})
        (p.comp (Polynomial.X + Polynomial.C a)) :=
  rfl

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `ℂ`-algebra Chinese Remainder isomorphism for the confluent spectral scheme quotient:
`ℂ[X] / (∏ (X - ρ_i)^{k_i}) ≃ₐ[ℂ] ∀ i, ℂ[X] / ((X - ρ_i)^{k_i})`. -/
def spectralJetIdeal_crt_algEquiv (ρ : ι → ℂ) (hi : Function.Injective ρ) (k : ι → ℕ) :
    (Polynomial ℂ ⧸ Ideal.span {∏ i : ι, (Polynomial.X - Polynomial.C (ρ i)) ^ (k i)}) ≃ₐ[ℂ]
      ∀ i : ι, Polynomial ℂ ⧸ Ideal.span {(Polynomial.X - Polynomial.C (ρ i)) ^ (k i)} where
  toRingEquiv := spectralJetIdeal_crt_equiv ρ hi k
  commutes' c := by
    ext i
    change spectralJetIdeal_crt_equiv ρ hi k
      (Ideal.Quotient.mk (Ideal.span {∏ j : ι, (Polynomial.X - Polynomial.C (ρ j)) ^ (k j)})
        (Polynomial.C c)) i =
      Ideal.Quotient.mk (Ideal.span {(Polynomial.X - Polynomial.C (ρ i)) ^ (k i)}) (Polynomial.C c)
    rw [spectralJetIdeal_crt_equiv_mk]

theorem spectralJetIdeal_crt_algEquiv_mk (ρ : ι → ℂ) (hi : Function.Injective ρ)
    (k : ι → ℕ) (p : Polynomial ℂ) (i : ι) :
    spectralJetIdeal_crt_algEquiv ρ hi k
        (Ideal.Quotient.mk (Ideal.span {∏ j : ι, (Polynomial.X - Polynomial.C (ρ j)) ^ (k j)}) p) i =
      Ideal.Quotient.mk (Ideal.span {(Polynomial.X - Polynomial.C (ρ i)) ^ (k i)}) p :=
  rfl

/-- Full Artinian spectral scheme `ℂ`-algebra isomorphism:
`ℂ[t] / ∏ (t - ρ_i)^{k_i} ≃ₐ[ℂ] ∀ i, ℂ[ε]/(ε^{k_i})`. -/
def artinianSpectralSchemeAlgEquiv (ρ : ι → ℂ) (hi : Function.Injective ρ) (k : ι → ℕ) :
    (Polynomial ℂ ⧸ Ideal.span {∏ i : ι, (Polynomial.X - Polynomial.C (ρ i)) ^ (k i)}) ≃ₐ[ℂ]
      ∀ i : ι, TruncatedJetAlgebra (k i) :=
  (spectralJetIdeal_crt_algEquiv ρ hi k).trans
    { toFun := fun f i => localJetAlgEquiv (ρ i) (k i) (f i)
      invFun := fun g i => (localJetAlgEquiv (ρ i) (k i)).symm (g i)
      left_inv := fun f => by
        ext i
        exact (localJetAlgEquiv (ρ i) (k i)).left_inv (f i)
      right_inv := fun g => by
        ext i
        exact (localJetAlgEquiv (ρ i) (k i)).right_inv (g i)
      map_mul' := fun f₁ f₂ => by
        ext i
        exact (localJetAlgEquiv (ρ i) (k i)).map_mul (f₁ i) (f₂ i)
      map_add' := fun f₁ f₂ => by
        ext i
        exact (localJetAlgEquiv (ρ i) (k i)).map_add (f₁ i) (f₂ i)
      commutes' := fun c => by
        ext i
        exact (localJetAlgEquiv (ρ i) (k i)).commutes c }

theorem artinianSpectralSchemeAlgEquiv_mk (ρ : ι → ℂ) (hi : Function.Injective ρ)
    (k : ι → ℕ) (p : Polynomial ℂ) (i : ι) :
    artinianSpectralSchemeAlgEquiv ρ hi k
        (Ideal.Quotient.mk (Ideal.span {∏ j : ι, (Polynomial.X - Polynomial.C (ρ j)) ^ (k j)}) p) i =
      Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial ℂ) ^ (k i)})
        (p.comp (Polynomial.X + Polynomial.C (ρ i))) :=
  rfl

private theorem span_X_pow_eq_span_X_sub_zero_pow (k : ℕ) :
    Ideal.span {(Polynomial.X : Polynomial ℂ) ^ k} =
      Ideal.span {(Polynomial.X - Polynomial.C (0 : ℂ)) ^ k} := by
  simp

/-- Coordinate extraction `ℂ[ε] / (ε^k) ≃ₗ[ℂ] (Fin k → ℂ)` reading coefficients `0 ≤ j < k`. -/
def truncatedJetCoord (k : ℕ) : TruncatedJetAlgebra k ≃ₗ[ℂ] (Fin k → ℂ) where
  toFun x := localJetEquiv 0 k
    (Ideal.quotEquivOfEq (R := Polynomial ℂ) (span_X_pow_eq_span_X_sub_zero_pow k) x)
  invFun v := (Ideal.quotEquivOfEq (R := Polynomial ℂ) (span_X_pow_eq_span_X_sub_zero_pow k)).symm
    ((localJetEquiv 0 k).symm v)
  left_inv x := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    change (Ideal.quotEquivOfEq (R := Polynomial ℂ) (span_X_pow_eq_span_X_sub_zero_pow k)).symm
      ((localJetEquiv 0 k).symm (localJetEquiv 0 k
        (Ideal.Quotient.mk (Ideal.span {(Polynomial.X - Polynomial.C (0 : ℂ)) ^ k}) p))) =
      Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial ℂ) ^ k}) p
    rw [LinearEquiv.symm_apply_apply]
    rfl
  right_inv v := by
    have hI := span_X_pow_eq_span_X_sub_zero_pow k
    change localJetEquiv 0 k (Ideal.quotEquivOfEq (R := Polynomial ℂ) hI
      ((Ideal.quotEquivOfEq (R := Polynomial ℂ) hI).symm ((localJetEquiv 0 k).symm v))) = v
    rw [RingEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  map_add' x y := by rw [map_add, map_add]
  map_smul' c x := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    change localJetMap 0 k (c • p) = c • localJetMap 0 k p
    exact map_smul (localJetMap 0 k) c p

theorem truncatedJetCoord_mk (k : ℕ) (p : Polynomial ℂ) (j : Fin k) :
    truncatedJetCoord k (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial ℂ) ^ k}) p) j =
      p.coeff j.val := by
  change localJetMap 0 k p j = p.coeff j.val
  simp [localJetMap]

/-- Coordinate compatibility between `artinianSpectralSchemeAlgEquiv` and
`spectralSchemeJetEquiv`. -/
theorem artinianSpectralSchemeAlgEquiv_coord_eq
    (ρ : ι → ℂ) (hi : Function.Injective ρ) (k : ι → ℕ) (hk : ∀ i, 1 ≤ k i)
    (q : Polynomial ℂ ⧸ Ideal.span {∏ i : ι, (Polynomial.X - Polynomial.C (ρ i)) ^ (k i)})
    (i : ι) :
    truncatedJetCoord (k i) (artinianSpectralSchemeAlgEquiv ρ hi k q i) =
      spectralSchemeJetEquiv ρ hi k hk q i := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [artinianSpectralSchemeAlgEquiv_mk, spectralSchemeJetEquiv_mk]
  ext j
  rw [truncatedJetCoord_mk]
  rfl

/-- Explicit truncated polynomial representative of `artinianSpectralSchemeAlgEquiv`
in terms of the `spectralSchemeJetEquiv` coordinates. -/
theorem artinianSpectralSchemeAlgEquiv_eq_mk_sum
    (ρ : ι → ℂ) (hi : Function.Injective ρ) (k : ι → ℕ) (hk : ∀ i, 1 ≤ k i)
    (q : Polynomial ℂ ⧸ Ideal.span {∏ i : ι, (Polynomial.X - Polynomial.C (ρ i)) ^ (k i)})
    (i : ι) :
    artinianSpectralSchemeAlgEquiv ρ hi k q i =
      Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial ℂ) ^ (k i)})
        (∑ j : Fin (k i), Polynomial.C (spectralSchemeJetEquiv ρ hi k hk q i j) * Polynomial.X ^ j.val) := by
  apply (truncatedJetCoord (k i)).injective
  rw [artinianSpectralSchemeAlgEquiv_coord_eq ρ hi k hk q i]
  ext m
  rw [truncatedJetCoord_mk]
  change (spectralSchemeJetEquiv ρ hi k hk q i m) =
    Polynomial.lcoeff ℂ m.val
      (∑ j : Fin (k i), Polynomial.C (spectralSchemeJetEquiv ρ hi k hk q i j) * Polynomial.X ^ j.val)
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single m]
  · simp
  · intro b _ hb
    have hne : m.val ≠ b.val := fun h => hb (Fin.ext h.symm)
    simp [hne]
  · intro hm
    exact absurd (Finset.mem_univ m) hm

end ArtinianSchemeAlgEquiv

section FullJetMellinSampling

/-- Cauchy-convolution coefficient `(v * a)_r = ∑_{j ≤ r} v_j * primeCoefficient s z (r - j)`
for truncated power series multiplication in `ℂ[ε] / (ε^k)`. -/
def cauchyJetCoeff (s : Finset (ℕ × ℕ)) (z : ℂ) {k : ℕ} (v : Fin k → ℂ) (r : Fin k) : ℂ :=
  ∑ j : Fin (r.val + 1),
    v ⟨j.val, Nat.lt_of_lt_of_le j.isLt r.isLt⟩ * primeCoefficient s z (r.val - j.val)

theorem cauchyJetCoeff_add (s : Finset (ℕ × ℕ)) (z : ℂ) {k : ℕ} (u v : Fin k → ℂ) (r : Fin k) :
    cauchyJetCoeff s z (u + v) r = cauchyJetCoeff s z u r + cauchyJetCoeff s z v r := by
  simp only [cauchyJetCoeff, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem cauchyJetCoeff_smul (s : Finset (ℕ × ℕ)) (z : ℂ) {k : ℕ} (a : ℂ) (v : Fin k → ℂ)
    (r : Fin k) :
    cauchyJetCoeff s z (a • v) r = a * cauchyJetCoeff s z v r := by
  simp only [cauchyJetCoeff, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

private theorem truncated_cauchy_convolution_sum {M : Type*} [AddCommMonoid M] [Module ℂ M]
    (k : ℕ) (a b : ℕ → ℂ) (f : ℕ → M) (hf : ∀ d, k ≤ d → f d = 0) :
    (∑ j : Fin k, ∑ m : Fin k, (a j.val * b m.val) • f (j.val + m.val)) =
      ∑ r : Fin k, (∑ j : Fin (r.val + 1), a j.val * b (r.val - j.val)) • f r.val := by
  have h1 : ∀ j m : Fin k,
      (a j.val * b m.val) • f (j.val + m.val) =
        ∑ r : Fin k, if j.val + m.val = r.val then (a j.val * b m.val) • f r.val else 0 := by
    intro j m
    by_cases hlt : j.val + m.val < k
    · rw [Finset.sum_eq_single ⟨j.val + m.val, hlt⟩]
      · simp
      · intro r _ hr
        have hne : j.val + m.val ≠ r.val := fun h => hr (Fin.ext h.symm)
        simp [hne]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    · have hge : k ≤ j.val + m.val := Nat.le_of_not_lt hlt
      rw [hf _ hge, smul_zero, Finset.sum_eq_zero]
      intro r _
      have hne : j.val + m.val ≠ r.val := by omega
      simp [hne]
  simp_rw [h1]
  conv_lhs =>
    arg 2; ext j
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hinner : ∀ j : Fin k,
      (∑ m : Fin k, if j.val + m.val = r.val then (a j.val * b m.val) • f r.val else 0) =
        if j.val ≤ r.val then (a j.val * b (r.val - j.val)) • f r.val else 0 := by
    intro j
    by_cases hj : j.val ≤ r.val
    · rw [ite_eq_left_iff.mpr (fun h => absurd hj h)]
      have hm_lt : r.val - j.val < k := by omega
      rw [Finset.sum_eq_single ⟨r.val - j.val, hm_lt⟩]
      · have heq : j.val + (r.val - j.val) = r.val := Nat.add_sub_of_le hj
        simp [heq]
      · intro m _ hm
        have hne : j.val + m.val ≠ r.val := by
          intro heq
          apply hm
          apply Fin.ext
          change m.val = r.val - j.val
          omega
        simp [hne]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hj), Finset.sum_eq_zero]
      intro m _
      have hne : j.val + m.val ≠ r.val := by omega
      simp [hne]
  simp_rw [hinner]
  rw [← Finset.sum_filter, Finset.sum_smul]
  symm
  refine Finset.sum_bij
    (fun j _ => (⟨j.val, Nat.lt_of_lt_of_le j.isLt r.isLt⟩ : Fin k))
    (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_lt_succ j.isLt⟩)
    (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
    (fun j hj => by
      have hle := (Finset.mem_filter.mp hj).2
      exact ⟨⟨j.val, Nat.lt_succ_of_le hle⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun _ _ => rfl)

variable {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]

/-- Full-jet Mellin packet synthesis on confluent jet vectors `(∀ i, Fin (k i) → ℂ)`:
convolves each local scheme jet `v i` with `(primeCoefficient s (ρ i) m)_{m < k i}` and
evaluates on the nilpotent Krylov features `jetFeature (Γ i) (Ω i) (Nop i) (Q i) r`. -/
def fullJetPacketSynthesis (s : Finset (ℕ × ℕ)) (ρ : ι → ℂ)
    (Γ Ω Nop Q : ι → Matrix n n ℂ) (k : ι → ℕ) :
    (∀ i : ι, Fin (k i) → ℂ) →ₗ[ℂ] Matrix n n ℂ where
  toFun v := ∑ i : ι, ∑ r : Fin (k i),
    cauchyJetCoeff s (ρ i) (v i) r • jetFeature (Γ i) (Ω i) (Nop i) (Q i) r.val
  map_add' u v := by
    simp_rw [Pi.add_apply, cauchyJetCoeff_add, add_smul, Finset.sum_add_distrib]
  map_smul' a v := by
    simp_rw [Pi.smul_apply, cauchyJetCoeff_smul, mul_smul, ← Finset.smul_sum]
    rfl

omit [DecidableEq ι] in
/-- Identification of `fullJetPacketSynthesis` with truncated matrix polynomial
multiplication in `ℂ[Nop i] / (Nop i^{k i})` when `(Nop i)^(k i) = 0`. -/
theorem fullJetPacketSynthesis_eq_mul_mellinJet
    (s : Finset (ℕ × ℕ)) (ρ : ι → ℂ) (Γ Ω Nop Q : ι → Matrix n n ℂ)
    (k : ι → ℕ) (hn : ∀ i, (Nop i) ^ (k i) = 0)
    (v : ∀ i : ι, Fin (k i) → ℂ) :
    fullJetPacketSynthesis s ρ Γ Ω Nop Q k v =
      ∑ i : ι,
        Γ i * Ω i *
          (∑ j : Fin (k i), v i j • (Nop i) ^ j.val) *
          (∑ m : Fin (k i), primeCoefficient s (ρ i) m.val • (Nop i) ^ m.val) *
          Q i := by
  change (∑ i : ι, ∑ r : Fin (k i),
      cauchyJetCoeff s (ρ i) (v i) r • jetFeature (Γ i) (Ω i) (Nop i) (Q i) r.val) =
    ∑ i : ι,
      Γ i * Ω i *
        (∑ j : Fin (k i), v i j • (Nop i) ^ j.val) *
        (∑ m : Fin (k i), primeCoefficient s (ρ i) m.val • (Nop i) ^ m.val) *
        Q i
  refine Finset.sum_congr rfl fun i _ => ?_
  have hmul :
      Γ i * Ω i *
          (∑ j : Fin (k i), v i j • (Nop i) ^ j.val) *
          (∑ m : Fin (k i), primeCoefficient s (ρ i) m.val • (Nop i) ^ m.val) *
          Q i =
        ∑ j : Fin (k i), ∑ m : Fin (k i),
          (v i j * primeCoefficient s (ρ i) m.val) •
            jetFeature (Γ i) (Ω i) (Nop i) (Q i) (j.val + m.val) := by
    rw [Matrix.mul_sum]
    simp_rw [Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [jetFeature, pow_add, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      Matrix.mul_assoc]
    rw [mul_comm (primeCoefficient s (ρ i) m.val) (v i j)]
  rw [hmul]
  let a : ℕ → ℂ := fun d => if hd : d < k i then v i ⟨d, hd⟩ else 0
  have ha_eq : ∀ j : Fin (k i), a j.val = v i j := fun j => by
    dsimp [a]
    split_ifs with hlt
    · rfl
    · exact absurd j.isLt hlt
  have ha_sub : ∀ r : Fin (k i), ∀ j : Fin (r.val + 1),
      a j.val = v i ⟨j.val, Nat.lt_of_lt_of_le j.isLt r.isLt⟩ := fun r j => by
    dsimp [a]
    split_ifs with hlt
    · rfl
    · exact absurd (Nat.lt_of_lt_of_le j.isLt r.isLt) hlt
  have htrunc : ∀ d, k i ≤ d → jetFeature (Γ i) (Ω i) (Nop i) (Q i) d = 0 := fun d hd =>
    jetFeature_truncates (Γ i) (Ω i) (Nop i) (Q i) (k i) d (hn i) hd
  have hconv := truncated_cauchy_convolution_sum (k i) a (primeCoefficient s (ρ i))
    (jetFeature (Γ i) (Ω i) (Nop i) (Q i)) htrunc
  symm
  calc
    ∑ j : Fin (k i), ∑ m : Fin (k i),
        (v i j * primeCoefficient s (ρ i) m.val) •
          jetFeature (Γ i) (Ω i) (Nop i) (Q i) (j.val + m.val)
      = ∑ j : Fin (k i), ∑ m : Fin (k i),
          (a j.val * primeCoefficient s (ρ i) m.val) •
            jetFeature (Γ i) (Ω i) (Nop i) (Q i) (j.val + m.val) := by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => ?_
        rw [ha_eq j]
    _ = ∑ r : Fin (k i),
          (∑ j : Fin (r.val + 1), a j.val * primeCoefficient s (ρ i) (r.val - j.val)) •
            jetFeature (Γ i) (Ω i) (Nop i) (Q i) r.val := hconv
    _ = ∑ r : Fin (k i),
          cauchyJetCoeff s (ρ i) (v i) r •
            jetFeature (Γ i) (Ω i) (Nop i) (Q i) r.val := by
        refine Finset.sum_congr rfl fun r _ => ?_
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [ha_sub r j]

/-- Stage-`N` full-jet Mellin packet sampling lifted to the Artinian spectral scheme quotient
`ℂ[t] / ∏ (t - ρ_i)^{k_i}` via `spectralSchemeJetEquiv`, hitting all jet orders `0 ≤ j < k_i`. -/
def fullSchemeMellinSampling (s : ℕ → Finset (ℕ × ℕ)) (ρ : ι → ℂ)
    (hi : Function.Injective ρ) (k : ι → ℕ) (hk : ∀ i, 1 ≤ k i)
    (Γ Ω Nop Q : ι → Matrix n n ℂ) (N : ℕ) :
    (Polynomial ℂ ⧸ Ideal.span {∏ i : ι, (Polynomial.X - Polynomial.C (ρ i)) ^ (k i)}) →ₗ[ℂ]
      Matrix n n ℂ :=
  (fullJetPacketSynthesis (s N) ρ Γ Ω Nop Q k).comp
    (spectralSchemeJetEquiv ρ hi k hk).toLinearMap

end FullJetMellinSampling

section UnconditionalAndConditionalSeparation

private theorem exp_two_log_two_sq (z : ℂ) :
    Complex.exp ((z - (1 / 2 : ℂ)) * (((2 : ℕ) : ℝ) * Real.log (2 : ℝ) : ℝ)) =
      Complex.exp ((z - (1 / 2 : ℂ)) * (Real.log (2 : ℝ) : ℂ)) ^ 2 := by
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private theorem exp_neg_two_log_two_sq (z : ℂ) :
    Complex.exp ((z - (1 / 2 : ℂ)) * -(((2 : ℕ) : ℝ) * Real.log (2 : ℝ) : ℝ)) =
      (Complex.exp ((z - (1 / 2 : ℂ)) * (Real.log (2 : ℝ) : ℂ)))⁻¹ ^ 2 := by
  rw [← Complex.exp_neg, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private theorem complex_inv_add_sq_identity {w : ℂ} (hw : w ≠ 0) :
    (w + w⁻¹) ^ 2 = w ^ 2 + w⁻¹ ^ 2 + 2 := by
  calc
    (w + w⁻¹) ^ 2 = w ^ 2 + w⁻¹ ^ 2 + 2 * (w * w⁻¹) := by ring
    _ = w ^ 2 + w⁻¹ ^ 2 + 2 := by rw [mul_inv_cancel₀ hw, mul_one]

/-- Unconditional 2-prime-power non-vanishing identity:
for every `z : ℂ`, either `primeCoefficient {(2, 1)} z 0 ≠ 0` or
`primeCoefficient {(2, 2)} z 0 ≠ 0` (since `w + w⁻¹ = 0 ⇒ w² + w⁻² = -2 ≠ 0`). -/
theorem primeCoefficient_two_one_or_two_ne_zero (z : ℂ) :
    primeCoefficient {(2, 1)} z 0 ≠ 0 ∨ primeCoefficient {(2, 2)} z 0 ≠ 0 := by
  by_cases h1 : primeCoefficient {(2, 1)} z 0 ≠ 0
  · exact Or.inl h1
  · right
    push Not at h1
    let w : ℂ := Complex.exp ((z - (1 / 2 : ℂ)) * (Real.log (2 : ℝ) : ℂ))
    have hw_ne : w ≠ 0 := Complex.exp_ne_zero _
    have hlog_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    have hexp1_ne :
        (Complex.ofReal (Real.log (2 : ℝ) * Real.exp (-(Real.log (2 : ℝ)) / 2))) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (mul_ne_zero hlog_pos.ne' (Real.exp_pos _).ne')
    have hexp2_ne :
        (Complex.ofReal (Real.log (2 : ℝ) * Real.exp (-((2 : ℝ) * Real.log (2 : ℝ)) / 2))) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (mul_ne_zero hlog_pos.ne' (Real.exp_pos _).ne')
    have h1_eq :
        primeCoefficient {(2, 1)} z 0 =
          -(Complex.ofReal (Real.log (2 : ℝ) * Real.exp (-(Real.log (2 : ℝ)) / 2)) *
            (w + w⁻¹)) := by
      unfold primeCoefficient finitePrimeContribution primePowerShift exponentialCoefficient
        exponentialKernel
      simp only [Finset.sum_singleton, Nat.cast_one, one_mul, Nat.factorial_zero,
        div_one, pow_zero, Complex.ofReal_neg, mul_neg]
      congr 2
      rw [← Complex.exp_neg]
      rfl
    have hw_sum : w + w⁻¹ = 0 := by
      rw [h1_eq, neg_eq_zero, mul_eq_zero] at h1
      exact h1.resolve_left hexp1_ne
    have hsq : w ^ 2 + w⁻¹ ^ 2 = -2 := by
      have hid := complex_inv_add_sq_identity hw_ne
      rw [hw_sum, zero_pow (by norm_num)] at hid
      exact eq_neg_of_add_eq_zero_left hid.symm
    have h2_eq :
        primeCoefficient {(2, 2)} z 0 =
          -(Complex.ofReal (Real.log (2 : ℝ) * Real.exp (-((2 : ℝ) * Real.log (2 : ℝ)) / 2)) *
            (w ^ 2 + w⁻¹ ^ 2)) := by
      unfold primeCoefficient finitePrimeContribution primePowerShift exponentialCoefficient
        exponentialKernel
      simp only [Finset.sum_singleton, Nat.factorial_zero, Nat.cast_one, div_one, pow_zero,
        Complex.ofReal_neg, Nat.cast_ofNat, one_mul]
      have hpre :
          -((2 : ℝ) * Real.log (2 : ℝ)) / 2 = -(2 * Real.log (2 : ℝ)) / 2 := by
        ring
      have hexp_a :
          Complex.exp ((z - (1 / 2 : ℂ)) * (((2 : ℕ) : ℝ) * Real.log (2 : ℝ) : ℝ)) = w ^ 2 :=
        exp_two_log_two_sq z
      have hexp_b :
          Complex.exp ((z - (1 / 2 : ℂ)) * -(((2 : ℕ) : ℝ) * Real.log (2 : ℝ) : ℝ)) = w⁻¹ ^ 2 :=
        exp_neg_two_log_two_sq z
      have hexp_a' : Complex.exp ((z - 1 / 2) * ↑(2 * Real.log 2)) = w ^ 2 := by
        simpa only [Nat.cast_ofNat] using hexp_a
      have hexp_b' : Complex.exp ((z - 1 / 2) * -↑(2 * Real.log 2)) = w⁻¹ ^ 2 := by
        simpa only [Nat.cast_ofNat] using hexp_b
      rw [← hpre, hexp_a', hexp_b']
    rw [h2_eq, hsq, neg_ne_zero]
    exact mul_ne_zero hexp2_ne (by norm_num)

private theorem cauchyJetCoeff_eq_zero_of_ne_zero (s : Finset (ℕ × ℕ)) (z : ℂ)
    (hz : primeCoefficient s z 0 ≠ 0) {k : ℕ} (v : Fin k → ℂ)
    (hc : ∀ r : Fin k, cauchyJetCoeff s z v r = 0) :
    v = 0 := by
  have hstrong : ∀ m : ℕ, ∀ hm : m < k, v ⟨m, hm⟩ = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      have hcr := hc ⟨m, hm⟩
      unfold cauchyJetCoeff at hcr
      rw [Fin.sum_univ_castSucc] at hcr
      have hprev :
          ∑ j : Fin m,
            v ⟨j.castSucc.val, Nat.lt_of_lt_of_le j.castSucc.isLt hm⟩ *
              primeCoefficient s z (m - j.castSucc.val) = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        have hj_lt : j.val < m := j.isLt
        have hj_k : j.val < k := Nat.lt_trans hj_lt hm
        have hvj := ih j.val hj_lt hj_k
        change v ⟨j.val, hj_k⟩ * primeCoefficient s z (m - j.val) = 0
        rw [hvj, zero_mul]
      rw [hprev, zero_add] at hcr
      change v ⟨m, hm⟩ * primeCoefficient s z (m - m) = 0 at hcr
      rw [Nat.sub_self] at hcr
      exact (mul_eq_zero.mp hcr).resolve_right hz
  ext r
  exact hstrong r.val r.isLt

private theorem fullJetPacketSynthesis_eq_zero_of_inj {ι n : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype n] [DecidableEq n]
    (s : Finset (ℕ × ℕ)) (ρ : ι → ℂ) (Γ Ω Nop Q : ι → Matrix n n ℂ) (k : ι → ℕ)
    (hlin : Function.Injective (fun c : (Σ i : ι, Fin (k i)) → ℂ =>
      ∑ i : ι, ∑ j : Fin (k i),
        c ⟨i, j⟩ • jetFeature (Γ i) (Ω i) (Nop i) (Q i) j.val))
    (v : ∀ i : ι, Fin (k i) → ℂ)
    (hv : fullJetPacketSynthesis s ρ Γ Ω Nop Q k v = 0) :
    ∀ (i : ι) (r : Fin (k i)), cauchyJetCoeff s (ρ i) (v i) r = 0 := by
  let c : (Σ i : ι, Fin (k i)) → ℂ := fun p => cauchyJetCoeff s (ρ p.1) (v p.1) p.2
  have hc_lhs :
      (∑ i : ι, ∑ j : Fin (k i),
          c ⟨i, j⟩ • jetFeature (Γ i) (Ω i) (Nop i) (Q i) j.val) = 0 := by
    have hdef :
        (∑ i : ι, ∑ j : Fin (k i),
            c ⟨i, j⟩ • jetFeature (Γ i) (Ω i) (Nop i) (Q i) j.val) =
          fullJetPacketSynthesis s ρ Γ Ω Nop Q k v :=
      rfl
    exact hdef.trans hv
  have hzero_sum :
      (∑ i : ι, ∑ j : Fin (k i),
          ((fun _ : (Σ i : ι, Fin (k i)) => (0 : ℂ)) ⟨i, j⟩) •
            jetFeature (Γ i) (Ω i) (Nop i) (Q i) j.val) = 0 :=
    Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
      zero_smul ℂ (jetFeature (Γ i) (Ω i) (Nop i) (Q i) j.val)
  have hc_zero := @hlin c (fun _ => 0) (hc_lhs.trans hzero_sum.symm)
  intro i r
  exact congrFun hc_zero ⟨i, r⟩

private theorem full_jet_separation_on_stage_pred {ι n : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype n] [DecidableEq n]
    (P : ℕ → Prop)
    (s : ℕ → Finset (ℕ × ℕ)) (ρ : ι → ℂ) (hi : Function.Injective ρ)
    (k : ι → ℕ) (hk : ∀ i, 1 ≤ k i)
    (σ : ι → ι) (hkσ : ∀ i, k (σ i) = k i)
    (Γ Ω Nop Q : ι → Matrix n n ℂ)
    (hlin : Function.Injective (fun c : (Σ i : ι, Fin (k i)) → ℂ =>
      ∑ i : ι, ∑ j : Fin (k i),
        c ⟨i, j⟩ • jetFeature (Γ i) (Ω i) (Nop i) (Q i) j.val))
    (hcov : ∀ i : ι, ∃ N : ℕ, P N ∧ primeCoefficient (s N) (ρ i) 0 ≠ 0)
    (q : Polynomial ℂ ⧸ Ideal.span {∏ i : ι, (Polynomial.X - Polynomial.C (ρ i)) ^ (k i)})
    (hq : ∀ N : ℕ, P N →
      fullSchemeMellinSampling s ρ hi k hk Γ Ω Nop Q N
        (q - schemeReflection ρ hi k hk σ hkσ q) = 0) :
    q - schemeReflection ρ hi k hk σ hkσ q = 0 := by
  let v := spectralSchemeJetEquiv ρ hi k hk (q - schemeReflection ρ hi k hk σ hkσ q)
  have hzero_coeff : ∀ N : ℕ, P N → ∀ (i : ι) (r : Fin (k i)),
      cauchyJetCoeff (s N) (ρ i) (v i) r = 0 := by
    intro N hPN
    have hN : fullJetPacketSynthesis (s N) ρ Γ Ω Nop Q k v = 0 := hq N hPN
    exact fullJetPacketSynthesis_eq_zero_of_inj (s N) ρ Γ Ω Nop Q k hlin v hN
  have hv_zero : v = 0 := by
    ext i r
    obtain ⟨N, hPN, hN_ne⟩ := hcov i
    have hvi : v i = 0 :=
      cauchyJetCoeff_eq_zero_of_ne_zero (s N) (ρ i) hN_ne (v i) (fun r' => hzero_coeff N hPN i r')
    exact congrFun hvi r
  exact (spectralSchemeJetEquiv ρ hi k hk).map_eq_zero_iff.mp hv_zero

section SeparationTheorems

variable {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]

/-- **Unconditional Block-Separated Full-Jet Separation Theorem**:
for arbitrary block multiplicities `k : ι → ℕ` (`∀ i, 1 ≤ k i`), under Krylov-jet
linear independence across `(i, j)` and non-vanishing prime coverage
(`∀ i, ∃ N, primeCoefficient (s N) (ρ i) 0 ≠ 0`), triangular back-substitution on
Cauchy convolution proves `AsymptoticTransverse` and
`(⨅ N, ker (fullSchemeMellinSampling ... N)) ⊓ range (id - schemeReflection ...) = ⊥`. -/
theorem unconditional_block_separated_full_jet_separation
    (s : ℕ → Finset (ℕ × ℕ)) (ρ : ι → ℂ) (hi : Function.Injective ρ)
    (k : ι → ℕ) (hk : ∀ i, 1 ≤ k i)
    (σ : ι → ι) (hkσ : ∀ i, k (σ i) = k i)
    (Γ Ω Nop Q : ι → Matrix n n ℂ)
    (hlin : Function.Injective (fun c : (Σ i : ι, Fin (k i)) → ℂ =>
      ∑ i : ι, ∑ j : Fin (k i),
        c ⟨i, j⟩ • jetFeature (Γ i) (Ω i) (Nop i) (Q i) j.val))
    (hcov : ∀ i : ι, ∃ N : ℕ, primeCoefficient (s N) (ρ i) 0 ≠ 0) :
    AsymptoticTransverse
      (fullSchemeMellinSampling s ρ hi k hk Γ Ω Nop Q)
      (schemeReflection ρ hi k hk σ hkσ) ∧
    ((⨅ N : ℕ, LinearMap.ker (fullSchemeMellinSampling s ρ hi k hk Γ Ω Nop Q N)) ⊓
      LinearMap.range (LinearMap.id - schemeReflection ρ hi k hk σ hkσ) = ⊥) := by
  have ht : AsymptoticTransverse
      (fullSchemeMellinSampling s ρ hi k hk Γ Ω Nop Q)
      (schemeReflection ρ hi k hk σ hkσ) := by
    intro q hq
    exact full_jet_separation_on_stage_pred (fun _ => True) s ρ hi k hk σ hkσ Γ Ω Nop Q hlin
      (fun i => let ⟨N, hN⟩ := hcov i; ⟨N, trivial, hN⟩) q (fun N _ => hq N)
  exact ⟨ht, (asymptoticTransverse_iff_iInf_ker_inf_range _ _).mp ht⟩

/-- **Finite-Stage Confluent Full-Jet Separation Theorem**:
separation holds already on any finite cutoff `Finset.range N₀` covering all nodes `ρ i`. -/
theorem finite_stage_full_jet_separation
    (N₀ : ℕ) (s : ℕ → Finset (ℕ × ℕ)) (ρ : ι → ℂ) (hi : Function.Injective ρ)
    (k : ι → ℕ) (hk : ∀ i, 1 ≤ k i)
    (σ : ι → ι) (hkσ : ∀ i, k (σ i) = k i)
    (Γ Ω Nop Q : ι → Matrix n n ℂ)
    (hlin : Function.Injective (fun c : (Σ i : ι, Fin (k i)) → ℂ =>
      ∑ i : ι, ∑ j : Fin (k i),
        c ⟨i, j⟩ • jetFeature (Γ i) (Ω i) (Nop i) (Q i) j.val))
    (hcov : ∀ i : ι, ∃ N ∈ Finset.range N₀, primeCoefficient (s N) (ρ i) 0 ≠ 0) :
    (∀ q, (∀ N ∈ Finset.range N₀,
        fullSchemeMellinSampling s ρ hi k hk Γ Ω Nop Q N
          (q - schemeReflection ρ hi k hk σ hkσ q) = 0) →
      q - schemeReflection ρ hi k hk σ hkσ q = 0) ∧
    ((⨅ N ∈ Finset.range N₀,
        LinearMap.ker (fullSchemeMellinSampling s ρ hi k hk Γ Ω Nop Q N)) ⊓
      LinearMap.range (LinearMap.id - schemeReflection ρ hi k hk σ hkσ) = ⊥) := by
  have hsep : ∀ q, (∀ N ∈ Finset.range N₀,
      fullSchemeMellinSampling s ρ hi k hk Γ Ω Nop Q N
        (q - schemeReflection ρ hi k hk σ hkσ q) = 0) →
      q - schemeReflection ρ hi k hk σ hkσ q = 0 := fun q hq =>
    full_jet_separation_on_stage_pred (fun N => N ∈ Finset.range N₀)
      s ρ hi k hk σ hkσ Γ Ω Nop Q hlin hcov q hq
  refine ⟨hsep, ?_⟩
  rw [Submodule.eq_bot_iff]
  intro w hw
  rcases Submodule.mem_inf.mp hw with ⟨hker, ⟨q, rfl⟩⟩
  rw [Submodule.mem_iInf] at hker
  refine hsep q fun N hN => ?_
  have hNker := hker N
  rw [Submodule.mem_iInf] at hNker
  exact hNker hN

omit [Fintype ι] [DecidableEq ι] in
private theorem jetReflect_involutive (σ : ι → ι) (hs : Function.Involutive σ)
    {k : ι → ℕ} (hkσ : ∀ i, k (σ i) = k i) (v : ∀ i : ι, Fin (k i) → ℂ) :
    jetReflect σ hkσ (jetReflect σ hkσ v) = v := by
  ext i j
  change v (σ (σ i)) (Fin.cast (hkσ (σ i)).symm (Fin.cast (hkσ i).symm j)) = v i j
  have h : ∀ (a : ι) (_ha : a = i) (m : Fin (k a)), m.val = j.val → v a m = v i j := by
    rintro a rfl m hm
    congr 1
    exact Fin.ext hm
  exact h (σ (σ i)) (hs i) _ rfl

private theorem schemeReflection_involutive (ρ : ι → ℂ) (hi : Function.Injective ρ)
    (k : ι → ℕ) (hk : ∀ i, 1 ≤ k i) (σ : ι → ι) (hs : Function.Involutive σ)
    (hkσ : ∀ i, k (σ i) = k i)
    (q : Polynomial ℂ ⧸ Ideal.span {∏ i : ι, (Polynomial.X - Polynomial.C (ρ i)) ^ (k i)}) :
    schemeReflection ρ hi k hk σ hkσ (schemeReflection ρ hi k hk σ hkσ q) = q := by
  dsimp [schemeReflection]
  rw [LinearEquiv.apply_symm_apply, jetReflect_involutive σ hs hkσ, LinearEquiv.symm_apply_apply]

/-- **Full-Jet Mellin–Cyclic Spectral Scheme Separation Theorem (Conditional on `OddTestRealization`)**:
under Krylov-jet linear independence, prime coverage, and `OddTestRealization` + Weil positivity
`0 ≤ Weil g`, full-jet Mellin scheme sampling enforces `(⨅ N, ker S_N) ⊓ range (I - T) = ⊥`
and forces every spectral node onto the critical line `Re(ρ i) = 1/2`. -/
theorem full_jet_mellin_spectral_scheme_separation {Test : Type*}
    (s : ℕ → Finset (ℕ × ℕ)) (ρ : ι → ℂ) (hi : Function.Injective ρ)
    (k : ι → ℕ) (hk : ∀ i, 1 ≤ k i)
    (σ : ι → ι) (hs : Function.Involutive σ) (hkσ : ∀ i, k (σ i) = k i)
    (hr : ∀ i, ρ (σ i) = criticalMirror (ρ i))
    (Γ Ω Nop Q : ι → Matrix n n ℂ)
    (hlin : Function.Injective (fun c : (Σ i : ι, Fin (k i)) → ℂ =>
      ∑ i : ι, ∑ j : Fin (k i),
        c ⟨i, j⟩ • jetFeature (Γ i) (Ω i) (Nop i) (Q i) j.val))
    (hcov : ∀ i : ι, ∃ N : ℕ, primeCoefficient (s N) (ρ i) 0 ≠ 0)
    (density : ∀ _N : ℕ, FaithfulDensityState n)
    (Weil : Test → ℝ)
    (E : OddTestRealization (schemeReflection ρ hi k hk σ hkσ)
      (fullSchemeMellinSampling s ρ hi k hk Γ Ω Nop Q)
      (fun N => realBKM (density N)) Weil)
    (hWeil : ∀ g, 0 ≤ Weil g) :
    ((⨅ N : ℕ, LinearMap.ker (fullSchemeMellinSampling s ρ hi k hk Γ Ω Nop Q N)) ⊓
      LinearMap.range (LinearMap.id - schemeReflection ρ hi k hk σ hkσ) = ⊥) ∧
    (∀ i, (ρ i).re = 1/2) := by
  obtain ⟨ht, hinf⟩ :=
    unconditional_block_separated_full_jet_separation s ρ hi k hk σ hkσ Γ Ω Nop Q hlin hcov
  have hfam : FamilyTransverse
      (fullSchemeMellinSampling s ρ hi k hk Γ Ω Nop Q)
      (schemeReflection ρ hi k hk σ hkσ) :=
    (asymptoticTransverse_iff_familyTransverse _ _).mp ht
  have href_id : schemeReflection ρ hi k hk σ hkσ = LinearMap.id :=
    weil_positivity_implies_reflection_id
      (schemeReflection ρ hi k hk σ hkσ)
      (schemeReflection_involutive ρ hi k hk σ hs hkσ)
      (fullSchemeMellinSampling s ρ hi k hk Γ Ω Nop Q)
      (fun N => realBKM (density N))
      Weil E
      (fun N => realBKM_neg_right (density N))
      (fun N => realBKM_pos (density N))
      hfam hWeil
  have hspec_id : spectralReflection σ = LinearMap.id := by
    apply LinearMap.ext
    intro c
    funext i
    let e := spectralSchemeJetEquiv ρ hi k hk
    let q := e.symm (jetEmbedZero hk c)
    have hq := LinearMap.congr_fun href_id q
    have hjet : jetReflect σ hkσ (jetEmbedZero hk c) = jetEmbedZero hk c := by
      have h1 := congrArg e hq
      dsimp [schemeReflection] at h1
      simpa [e, q] using h1
    have hlead := congrArg (jetLeadingSlice hk) hjet
    have hcomp1 := LinearMap.congr_fun (jetLeadingSlice_comp_jetReflect σ hk hkσ)
      (jetEmbedZero hk c)
    have hcomp2 := LinearMap.congr_fun (jetLeadingSlice_comp_jetEmbedZero hk) c
    dsimp only [LinearMap.comp_apply, LinearMap.id_apply] at hcomp1 hcomp2
    rw [hcomp1, hcomp2] at hlead
    exact congrFun hlead i
  exact ⟨hinf, (reflection_identity_iff_critical σ ρ hr hi).mp hspec_id⟩

private theorem real_pair_injective (x : ℝ) (hx : x ≠ 1 / 2) :
    Function.Injective ![(x : ℂ), 1 - (x : ℂ)] := by
  intro a b hab
  fin_cases a <;> fin_cases b
  · rfl
  · exfalso
    have hre := congrArg Complex.re hab
    simp at hre
    apply hx
    linarith
  · exfalso
    have hre := congrArg Complex.re hab
    simp at hre
    apply hx
    linarith
  · rfl

private theorem two_swap_k_invariant (i : Fin 2) :
    (![2, 2] : Fin 2 → ℕ) (Equiv.swap 0 1 i) = ![2, 2] i := by
  fin_cases i <;> rfl

/-- **Real Symmetric Shared-Channel Obstruction & Symmetry-Breaking Contrast**:
1. For any symmetric finite prime probe `s`, `primeCoefficient s (1 - z) 0 = primeCoefficient s z 0`
   while `primeCoefficient s (1 - z) 1 = - primeCoefficient s z 1`.
2. Consequently, on a shared (non-block-separated) operator channel `(Γ₀, Ω₀, N₀, Q₀)` at a
   real reflected pair `ρ = ![(x : ℂ), 1 - (x : ℂ)]` (`x ≠ 1/2`), the `j = 0` probe
   `schemeMellinSampling` (`deg = fun _ => 1`) annihilates every reflected difference in
   `LinearMap.range (LinearMap.id - schemeReflection ...)`, failing `AsymptoticTransverse`.
3. By contrast, at `k = ![2, 2]`, the `j = 1` component in `fullSchemeMellinSampling` picks up
   the `(-1)^1` reflection parity and evaluates to
   `(2 * primeCoefficient (s N) (x : ℂ) 1) • jetFeature Γ₀ Ω₀ N₀ Q₀ 1`, breaking the symmetry
   even in a shared channel whenever `primeCoefficient (s N) (x : ℂ) 1 ≠ 0` and
   `jetFeature Γ₀ Ω₀ N₀ Q₀ 1 ≠ 0`. -/
theorem real_symmetric_shared_channel_obstruction {m : Type*} [Fintype m] [DecidableEq m]
    (s : ℕ → Finset (ℕ × ℕ)) (x : ℝ) (hx : x ≠ 1 / 2)
    (k : Fin 2 → ℕ) (hk : ∀ i, 1 ≤ k i) (hkσ : ∀ i, k (Equiv.swap 0 1 i) = k i)
    (Γ₀ Ω₀ N₀ Q₀ : Matrix m m ℂ) :
    let ρ : Fin 2 → ℂ := ![(x : ℂ), 1 - (x : ℂ)]
    let hi : Function.Injective ρ := real_pair_injective x hx
    (∀ N, primeCoefficient (s N) (1 - (x : ℂ)) 0 = primeCoefficient (s N) (x : ℂ) 0 ∧
      primeCoefficient (s N) (1 - (x : ℂ)) 1 = - primeCoefficient (s N) (x : ℂ) 1) ∧
    (LinearMap.range (LinearMap.id - schemeReflection ρ hi k hk (Equiv.swap 0 1) hkσ) ≤
      ⨅ N : ℕ, LinearMap.ker (schemeMellinSampling s ρ hi k hk
        (fun _ => Γ₀) (fun _ => Ω₀) (fun _ => N₀) (fun _ => Q₀) (fun _ => 1) N)) ∧
    ¬ AsymptoticTransverse
      (schemeMellinSampling s ρ hi k hk
        (fun _ => Γ₀) (fun _ => Ω₀) (fun _ => N₀) (fun _ => Q₀) (fun _ => 1))
      (schemeReflection ρ hi k hk (Equiv.swap 0 1) hkσ) ∧
    (∀ N (hk2 : ∀ i, 1 ≤ (![2, 2] : Fin 2 → ℕ) i),
      let q₀ := (spectralSchemeJetEquiv ρ hi ![2, 2] hk2).symm
        (jetEmbedZero hk2 ![1, 0])
      fullSchemeMellinSampling s ρ hi ![2, 2] hk2
        (fun _ => Γ₀) (fun _ => Ω₀) (fun _ => N₀) (fun _ => Q₀) N
        (q₀ - schemeReflection ρ hi ![2, 2] hk2 (Equiv.swap 0 1) two_swap_k_invariant q₀) =
        (2 * primeCoefficient (s N) (x : ℂ) 1) • jetFeature Γ₀ Ω₀ N₀ Q₀ 1) := by
  intro ρ hi
  have hparity : ∀ N,
      primeCoefficient (s N) (1 - (x : ℂ)) 0 = primeCoefficient (s N) (x : ℂ) 0 ∧
      primeCoefficient (s N) (1 - (x : ℂ)) 1 = - primeCoefficient (s N) (x : ℂ) 1 := by
    intro N
    refine ⟨?_, ?_⟩
    · simpa using primeCoefficient_reflection (s N) (x : ℂ) 0
    · simpa using primeCoefficient_reflection (s N) (x : ℂ) 1
  have hrange :
      LinearMap.range (LinearMap.id - schemeReflection ρ hi k hk (Equiv.swap 0 1) hkσ) ≤
        ⨅ N : ℕ, LinearMap.ker (schemeMellinSampling s ρ hi k hk
          (fun _ => Γ₀) (fun _ => Ω₀) (fun _ => N₀) (fun _ => Q₀) (fun _ => 1) N) := by
    rintro w ⟨q, rfl⟩
    rw [Submodule.mem_iInf]
    intro N
    rw [LinearMap.mem_ker]
    change mellinPacketMap s ρ (fun _ => Γ₀) (fun _ => Ω₀) (fun _ => N₀) (fun _ => Q₀)
      (fun _ => 1) N (jetLeadingSlice hk (spectralSchemeJetEquiv ρ hi k hk
        (q - schemeReflection ρ hi k hk (Equiv.swap 0 1) hkσ q))) = 0
    let e := spectralSchemeJetEquiv ρ hi k hk
    let v := e q
    let a : ℂ := v 0 ⟨0, hk 0⟩ - v 1 ⟨0, hk 1⟩
    have hlead :
        jetLeadingSlice hk (e (q - schemeReflection ρ hi k hk (Equiv.swap 0 1) hkσ q)) =
          ![a, -a] := by
      ext i
      dsimp only [schemeReflection, jetLeadingSlice, jetReflect, e, LinearMap.coe_mk,
        AddHom.coe_mk, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      rw [map_sub, LinearEquiv.apply_symm_apply]
      have h0 : (e q) ((Equiv.swap 0 1) 0) (Fin.cast (hkσ 0).symm ⟨0, hk 0⟩) =
          v 1 ⟨0, hk 1⟩ := rfl
      have h1 : (e q) ((Equiv.swap 0 1) 1) (Fin.cast (hkσ 1).symm ⟨0, hk 1⟩) =
          v 0 ⟨0, hk 0⟩ := rfl
      fin_cases i
      · change v 0 ⟨0, hk 0⟩ -
          (e q) ((Equiv.swap 0 1) 0) (Fin.cast (hkσ 0).symm ⟨0, hk 0⟩) = a
        rw [h0]
      · change v 1 ⟨0, hk 1⟩ -
          (e q) ((Equiv.swap 0 1) 1) (Fin.cast (hkσ 1).symm ⟨0, hk 1⟩) = -a
        rw [h1, neg_sub]
    rw [hlead]
    change (∑ i : Fin 2, (![a, -a] i) •
      jetSynthesis Γ₀ Ω₀ N₀ Q₀ (primeCoefficient (s N) (ρ i)) 1) = 0
    rw [Fin.sum_univ_two]
    simp only [jetSynthesis, Finset.range_one, Finset.sum_singleton, ρ, Matrix.cons_val_zero,
      Matrix.cons_val_one, (hparity N).1, neg_smul, add_neg_cancel]
  have hnot : ¬ AsymptoticTransverse
      (schemeMellinSampling s ρ hi k hk
        (fun _ => Γ₀) (fun _ => Ω₀) (fun _ => N₀) (fun _ => Q₀) (fun _ => 1))
      (schemeReflection ρ hi k hk (Equiv.swap 0 1) hkσ) := by
    intro ht
    let q₁ := (spectralSchemeJetEquiv ρ hi k hk).symm (jetEmbedZero hk ![1, 0])
    have hker : ∀ N, schemeMellinSampling s ρ hi k hk
        (fun _ => Γ₀) (fun _ => Ω₀) (fun _ => N₀) (fun _ => Q₀) (fun _ => 1) N
        (q₁ - schemeReflection ρ hi k hk (Equiv.swap 0 1) hkσ q₁) = 0 := by
      intro N
      have hmem : q₁ - schemeReflection ρ hi k hk (Equiv.swap 0 1) hkσ q₁ ∈
          LinearMap.range (LinearMap.id - schemeReflection ρ hi k hk (Equiv.swap 0 1) hkσ) :=
        ⟨q₁, rfl⟩
      have hinf := hrange hmem
      rw [Submodule.mem_iInf] at hinf
      exact hinf N
    have hz := ht q₁ hker
    have hcoord := congrArg (fun q => jetLeadingSlice hk (spectralSchemeJetEquiv ρ hi k hk q) 0) hz
    rw [map_zero, map_zero] at hcoord
    dsimp only [q₁, schemeReflection, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hcoord
    rw [map_sub, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at hcoord
    change (jetEmbedZero hk ![1, 0] 0 ⟨0, hk 0⟩ -
      jetReflect (Equiv.swap 0 1) hkσ (jetEmbedZero hk ![1, 0]) 0 ⟨0, hk 0⟩) = 0 at hcoord
    have h1 : jetEmbedZero hk ![1, 0] 0 ⟨0, hk 0⟩ = 1 := rfl
    have h2 : jetReflect (Equiv.swap 0 1) hkσ (jetEmbedZero hk ![1, 0]) 0 ⟨0, hk 0⟩ = 0 := rfl
    rw [h1, h2, sub_zero] at hcoord
    exact one_ne_zero hcoord
  have hparity_break : ∀ N (hk2 : ∀ i, 1 ≤ (![2, 2] : Fin 2 → ℕ) i),
      let q₀ := (spectralSchemeJetEquiv ρ hi ![2, 2] hk2).symm
        (jetEmbedZero hk2 ![1, 0])
      fullSchemeMellinSampling s ρ hi ![2, 2] hk2
        (fun _ => Γ₀) (fun _ => Ω₀) (fun _ => N₀) (fun _ => Q₀) N
        (q₀ - schemeReflection ρ hi ![2, 2] hk2 (Equiv.swap 0 1) two_swap_k_invariant q₀) =
        (2 * primeCoefficient (s N) (x : ℂ) 1) • jetFeature Γ₀ Ω₀ N₀ Q₀ 1 := by
    intro N hk2 q₀
    let e2 := spectralSchemeJetEquiv ρ hi ![2, 2] hk2
    let d : ∀ i : Fin 2, Fin ((![2, 2] : Fin 2 → ℕ) i) → ℂ :=
      e2 (q₀ - schemeReflection ρ hi ![2, 2] hk2 (Equiv.swap 0 1) two_swap_k_invariant q₀)
    have hd_eq : d = jetEmbedZero hk2 ![1, 0] -
        jetReflect (Equiv.swap 0 1) two_swap_k_invariant (jetEmbedZero hk2 ![1, 0]) := by
      dsimp only [d, q₀, schemeReflection, e2, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      rw [map_sub, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    have hd00 : d 0 ⟨0, hk2 0⟩ = 1 := by
      rw [hd_eq]
      change jetEmbedZero hk2 ![1, 0] 0 ⟨0, hk2 0⟩ -
        jetEmbedZero hk2 ![1, 0] 1 (Fin.cast (two_swap_k_invariant 0).symm ⟨0, hk2 0⟩) = 1
      simp [jetEmbedZero]
    have hd01 : d 0 ⟨1, by decide⟩ = 0 := by
      rw [hd_eq]
      change jetEmbedZero hk2 ![1, 0] 0 ⟨1, by decide⟩ -
        jetEmbedZero hk2 ![1, 0] 1 (Fin.cast (two_swap_k_invariant 0).symm ⟨1, by decide⟩) = 0
      simp [jetEmbedZero]
    have hd10 : d 1 ⟨0, hk2 1⟩ = -1 := by
      rw [hd_eq]
      change jetEmbedZero hk2 ![1, 0] 1 ⟨0, hk2 1⟩ -
        jetEmbedZero hk2 ![1, 0] 0 (Fin.cast (two_swap_k_invariant 1).symm ⟨0, hk2 1⟩) = -1
      simp [jetEmbedZero]
    have hd11 : d 1 ⟨1, by decide⟩ = 0 := by
      rw [hd_eq]
      change jetEmbedZero hk2 ![1, 0] 1 ⟨1, by decide⟩ -
        jetEmbedZero hk2 ![1, 0] 0 (Fin.cast (two_swap_k_invariant 1).symm ⟨1, by decide⟩) = 0
      simp [jetEmbedZero]
    change (∑ i : Fin 2, ∑ r : Fin ((![2, 2] : Fin 2 → ℕ) i),
        cauchyJetCoeff (s N) (ρ i) (d i) r • jetFeature Γ₀ Ω₀ N₀ Q₀ r.val) =
      (2 * primeCoefficient (s N) (x : ℂ) 1) • jetFeature Γ₀ Ω₀ N₀ Q₀ 1
    rw [Fin.sum_univ_two]
    have hsum0 :
        (∑ r : Fin ((![2, 2] : Fin 2 → ℕ) 0),
          cauchyJetCoeff (s N) (ρ 0) (d 0) r • jetFeature Γ₀ Ω₀ N₀ Q₀ r.val) =
          primeCoefficient (s N) (x : ℂ) 0 • jetFeature Γ₀ Ω₀ N₀ Q₀ 0 +
            primeCoefficient (s N) (x : ℂ) 1 • jetFeature Γ₀ Ω₀ N₀ Q₀ 1 := by
      change (∑ r : Fin 2, cauchyJetCoeff (s N) (ρ 0) (d 0) r • jetFeature Γ₀ Ω₀ N₀ Q₀ r.val) = _
      rw [Fin.sum_univ_two]
      have c0 : cauchyJetCoeff (s N) (ρ 0) (d 0) ⟨0, hk2 0⟩ = primeCoefficient (s N) (x : ℂ) 0 := by
        unfold cauchyJetCoeff
        rw [Fin.sum_univ_one]
        change d 0 ⟨0, hk2 0⟩ * primeCoefficient (s N) (ρ 0) 0 = _
        rw [hd00, one_mul]
        rfl
      have c1 : cauchyJetCoeff (s N) (ρ 0) (d 0) ⟨1, by decide⟩ = primeCoefficient (s N) (x : ℂ) 1 := by
        unfold cauchyJetCoeff
        rw [Fin.sum_univ_two]
        change d 0 ⟨0, hk2 0⟩ * primeCoefficient (s N) (ρ 0) 1 +
          d 0 ⟨1, by decide⟩ * primeCoefficient (s N) (ρ 0) 0 = _
        rw [hd00, hd01, one_mul, zero_mul, add_zero]
        rfl
      change cauchyJetCoeff (s N) (ρ 0) (d 0) ⟨0, hk2 0⟩ • jetFeature Γ₀ Ω₀ N₀ Q₀ 0 +
        cauchyJetCoeff (s N) (ρ 0) (d 0) ⟨1, by decide⟩ • jetFeature Γ₀ Ω₀ N₀ Q₀ 1 = _
      rw [c0, c1]
    have hsum1 :
        (∑ r : Fin ((![2, 2] : Fin 2 → ℕ) 1),
          cauchyJetCoeff (s N) (ρ 1) (d 1) r • jetFeature Γ₀ Ω₀ N₀ Q₀ r.val) =
          (- primeCoefficient (s N) (x : ℂ) 0) • jetFeature Γ₀ Ω₀ N₀ Q₀ 0 +
            primeCoefficient (s N) (x : ℂ) 1 • jetFeature Γ₀ Ω₀ N₀ Q₀ 1 := by
      change (∑ r : Fin 2, cauchyJetCoeff (s N) (ρ 1) (d 1) r • jetFeature Γ₀ Ω₀ N₀ Q₀ r.val) = _
      rw [Fin.sum_univ_two]
      have c0 : cauchyJetCoeff (s N) (ρ 1) (d 1) ⟨0, hk2 1⟩ = - primeCoefficient (s N) (x : ℂ) 0 := by
        unfold cauchyJetCoeff
        rw [Fin.sum_univ_one]
        change d 1 ⟨0, hk2 1⟩ * primeCoefficient (s N) (ρ 1) 0 = _
        rw [hd10, neg_one_mul]
        change - primeCoefficient (s N) (1 - (x : ℂ)) 0 = - primeCoefficient (s N) (x : ℂ) 0
        rw [(hparity N).1]
      have c1 : cauchyJetCoeff (s N) (ρ 1) (d 1) ⟨1, by decide⟩ = primeCoefficient (s N) (x : ℂ) 1 := by
        unfold cauchyJetCoeff
        rw [Fin.sum_univ_two]
        change d 1 ⟨0, hk2 1⟩ * primeCoefficient (s N) (ρ 1) 1 +
          d 1 ⟨1, by decide⟩ * primeCoefficient (s N) (ρ 1) 0 = _
        rw [hd10, hd11, zero_mul, add_zero, neg_one_mul]
        change - primeCoefficient (s N) (1 - (x : ℂ)) 1 = primeCoefficient (s N) (x : ℂ) 1
        rw [(hparity N).2, neg_neg]
      change cauchyJetCoeff (s N) (ρ 1) (d 1) ⟨0, hk2 1⟩ • jetFeature Γ₀ Ω₀ N₀ Q₀ 0 +
        cauchyJetCoeff (s N) (ρ 1) (d 1) ⟨1, by decide⟩ • jetFeature Γ₀ Ω₀ N₀ Q₀ 1 = _
      rw [c0, c1]
    rw [hsum0, hsum1, neg_smul]
    let A := primeCoefficient (s N) (x : ℂ) 0 • jetFeature Γ₀ Ω₀ N₀ Q₀ 0
    let B := primeCoefficient (s N) (x : ℂ) 1 • jetFeature Γ₀ Ω₀ N₀ Q₀ 1
    change (A + B) + (-A + B) = (2 * primeCoefficient (s N) (x : ℂ) 1) • jetFeature Γ₀ Ω₀ N₀ Q₀ 1
    rw [add_assoc A B (-A + B), add_comm B (-A + B), add_assoc (-A) B B,
      ← add_assoc A (-A) (B + B), add_neg_cancel, zero_add]
    dsimp [B]
    rw [← add_smul, ← two_mul]
  exact ⟨hparity, hrange, hnot, hparity_break⟩

end SeparationTheorems

end UnconditionalAndConditionalSeparation

section ConcreteNilpotentWitness

private def witnessOmega4 : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ
  | 0 => Matrix.diagonal ![1, 1, 0, 0]
  | 1 => Matrix.diagonal ![0, 0, 1, 1]

private def witnessNop4 : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ
  | 0 => Matrix.of fun a b : Fin 4 => if a = 0 ∧ b = 1 then (1 : ℂ) else 0
  | 1 => Matrix.of fun a b : Fin 4 => if a = 2 ∧ b = 3 then (1 : ℂ) else 0

private theorem witnessNop4_sq_zero (i : Fin 2) : (witnessNop4 i) ^ 2 = 0 := by
  fin_cases i
  · rw [sq]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [witnessNop4, Matrix.mul_apply]
  · rw [sq]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [witnessNop4, Matrix.mul_apply]

private theorem witnessNop4_ne_zero (i : Fin 2) : witnessNop4 i ≠ 0 := by
  fin_cases i
  · intro h0
    have h01 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M 0 1) h0
    simp [witnessNop4] at h01
  · intro h0
    have h23 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M 2 3) h0
    simp [witnessNop4] at h23

private theorem witness_jet_entries :
    (jetFeature 1 (witnessOmega4 0) (witnessNop4 0) 1 0 0 0 = 1 ∧
     jetFeature 1 (witnessOmega4 0) (witnessNop4 0) 1 1 0 0 = 0 ∧
     jetFeature 1 (witnessOmega4 1) (witnessNop4 1) 1 0 0 0 = 0 ∧
     jetFeature 1 (witnessOmega4 1) (witnessNop4 1) 1 1 0 0 = 0) ∧
    (jetFeature 1 (witnessOmega4 0) (witnessNop4 0) 1 0 0 1 = 0 ∧
     jetFeature 1 (witnessOmega4 0) (witnessNop4 0) 1 1 0 1 = 1 ∧
     jetFeature 1 (witnessOmega4 1) (witnessNop4 1) 1 0 0 1 = 0 ∧
     jetFeature 1 (witnessOmega4 1) (witnessNop4 1) 1 1 0 1 = 0) ∧
    (jetFeature 1 (witnessOmega4 0) (witnessNop4 0) 1 0 2 2 = 0 ∧
     jetFeature 1 (witnessOmega4 0) (witnessNop4 0) 1 1 2 2 = 0 ∧
     jetFeature 1 (witnessOmega4 1) (witnessNop4 1) 1 0 2 2 = 1 ∧
     jetFeature 1 (witnessOmega4 1) (witnessNop4 1) 1 1 2 2 = 0) ∧
    (jetFeature 1 (witnessOmega4 0) (witnessNop4 0) 1 0 2 3 = 0 ∧
     jetFeature 1 (witnessOmega4 0) (witnessNop4 0) 1 1 2 3 = 0 ∧
     jetFeature 1 (witnessOmega4 1) (witnessNop4 1) 1 0 2 3 = 0 ∧
     jetFeature 1 (witnessOmega4 1) (witnessNop4 1) 1 1 2 3 = 1) := by
  dsimp [jetFeature, witnessOmega4, witnessNop4]
  simp only [pow_zero, pow_one, Matrix.one_mul, Matrix.mul_one, Matrix.mul_apply,
    Fin.sum_univ_four, Matrix.diagonal_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
  norm_num

private theorem fin_vec2_sum {M : Type*} [AddCommMonoid M]
    (f : ∀ i : Fin 2, Fin ((![2, 2] : Fin 2 → ℕ) i) → M) :
    (∑ i : Fin 2, ∑ j : Fin ((![2, 2] : Fin 2 → ℕ) i), f i j) =
      (f 0 ⟨0, by decide⟩ + f 0 ⟨1, by decide⟩) +
      (f 1 ⟨0, by decide⟩ + f 1 ⟨1, by decide⟩) := by
  rw [Fin.sum_univ_two]
  congr 1
  · exact Fin.sum_univ_two (f 0)
  · exact Fin.sum_univ_two (f 1)

private theorem witness_rho01_injective : Function.Injective ![(0 : ℂ), (1 : ℂ)] := by
  intro a b hab
  fin_cases a <;> fin_cases b
  · rfl
  · exfalso; simp at hab
  · exfalso; simp at hab
  · rfl

/-- **Concrete `k = ![2, 2]` Non-Trivial Nilpotent Separation Witness**:
in `Matrix (Fin 4) (Fin 4) ℂ` with `ρ = ![0, 1]`, `k = ![2, 2]`, `σ = Equiv.swap 0 1`,
nonzero nilpotent Jordan blocks `Nop i ≠ 0` (`(Nop i)^2 = 0`), and `s 0 = {(2, 1)}`,
`s 1 = {(2, 2)}`:
1. `schemeMellinSampling` (`jetLeadingSlice`, `j = 0` only) **fails** on a nonzero nilpotent
   element `w ∈ im(I - schemeReflection)`.
2. `fullSchemeMellinSampling` achieves exact transversality
   `(⨅ N, ker (fullSchemeMellinSampling ... N)) ⊓ range (I - schemeReflection ...) = ⊥`. -/
theorem concrete_k22_full_jet_separation_witness :
    ∃ (ρ : Fin 2 → ℂ) (hi : Function.Injective ρ)
      (k : Fin 2 → ℕ) (hk : ∀ i, 1 ≤ k i)
      (σ : Fin 2 → Fin 2) (hkσ : ∀ i, k (σ i) = k i)
      (s : ℕ → Finset (ℕ × ℕ))
      (Γ Ω Nop Q : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ),
      ρ = ![(0 : ℂ), (1 : ℂ)] ∧
      k = ![2, 2] ∧
      σ = Equiv.swap 0 1 ∧
      s 0 = {(2, 1)} ∧
      s 1 = {(2, 2)} ∧
      Function.Involutive σ ∧
      (∀ i, ρ (σ i) = criticalMirror (ρ i)) ∧
      (∀ i, Nop i ≠ 0 ∧ (Nop i) ^ (k i) = 0) ∧
      (∃ w ∈ LinearMap.range (LinearMap.id - schemeReflection ρ hi k hk σ hkσ),
        w ≠ 0 ∧ ∀ N : ℕ, schemeMellinSampling s ρ hi k hk Γ Ω Nop Q k N w = 0) ∧
      AsymptoticTransverse
        (fullSchemeMellinSampling s ρ hi k hk Γ Ω Nop Q)
        (schemeReflection ρ hi k hk σ hkσ) ∧
      ((⨅ N : ℕ, LinearMap.ker (fullSchemeMellinSampling s ρ hi k hk Γ Ω Nop Q N)) ⊓
        LinearMap.range (LinearMap.id - schemeReflection ρ hi k hk σ hkσ) = ⊥) := by
  let ρ : Fin 2 → ℂ := ![(0 : ℂ), (1 : ℂ)]
  have hi : Function.Injective ρ := witness_rho01_injective
  let k : Fin 2 → ℕ := ![2, 2]
  have hk : ∀ i, 1 ≤ k i := fun i => by fin_cases i <;> simp [k]
  let σ : Fin 2 → Fin 2 := Equiv.swap 0 1
  have hs : Function.Involutive σ := fun i => by fin_cases i <;> rfl
  have hkσ : ∀ i, k (σ i) = k i := two_swap_k_invariant
  have hr : ∀ i, ρ (σ i) = criticalMirror (ρ i) := fun i => by
    fin_cases i <;> simp [ρ, σ, criticalMirror]
  let s : ℕ → Finset (ℕ × ℕ) := fun N => if N = 0 then {(2, 1)} else {(2, 2)}
  let Γ : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ := fun _ => 1
  let Q : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ := fun _ => 1
  let Ω : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ := witnessOmega4
  let Nop : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ := witnessNop4
  have hnil : ∀ i, Nop i ≠ 0 ∧ (Nop i) ^ (k i) = 0 := by
    intro i
    refine ⟨witnessNop4_ne_zero i, ?_⟩
    fin_cases i <;> exact witnessNop4_sq_zero _
  have hlin : Function.Injective (fun c : (Σ i : Fin 2, Fin (k i)) → ℂ =>
      ∑ i : Fin 2, ∑ j : Fin (k i),
        c ⟨i, j⟩ • jetFeature (Γ i) (Ω i) (Nop i) (Q i) j.val) := by
    have hzero : ∀ c : (Σ i : Fin 2, Fin (k i)) → ℂ,
        (∑ i : Fin 2, ∑ j : Fin (k i),
          c ⟨i, j⟩ • jetFeature (Γ i) (Ω i) (Nop i) (Q i) j.val) = 0 → c = 0 := by
      intro c hc
      have hsplit :
          (c ⟨0, ⟨0, hk 0⟩⟩ • jetFeature 1 (witnessOmega4 0) (witnessNop4 0) 1 0 +
           c ⟨0, ⟨1, by decide⟩⟩ • jetFeature 1 (witnessOmega4 0) (witnessNop4 0) 1 1) +
          (c ⟨1, ⟨0, hk 1⟩⟩ • jetFeature 1 (witnessOmega4 1) (witnessNop4 1) 1 0 +
           c ⟨1, ⟨1, by decide⟩⟩ • jetFeature 1 (witnessOmega4 1) (witnessNop4 1) 1 1) = 0 := by
        rw [← hc]
        exact (fin_vec2_sum (fun i j =>
          c ⟨i, j⟩ • jetFeature (Γ i) (Ω i) (Nop i) (Q i) j.val)).symm
      have h00 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M 0 0) hsplit
      have h01 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M 0 1) hsplit
      have h22 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M 2 2) hsplit
      have h23 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M 2 3) hsplit
      obtain ⟨e00, e01, e22, e23⟩ := witness_jet_entries
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
        at h00 h01 h22 h23
      simp only [e00.1, e00.2.1, e00.2.2.1, e00.2.2.2, mul_one, mul_zero, add_zero] at h00
      simp only [e01.1, e01.2.1, e01.2.2.1, e01.2.2.2, mul_one, mul_zero, zero_add, add_zero] at h01
      simp only [e22.1, e22.2.1, e22.2.2.1, e22.2.2.2, mul_one, mul_zero, add_zero] at h22
      simp only [e23.1, e23.2.1, e23.2.2.1, e23.2.2.2, mul_one, mul_zero, zero_add, add_zero] at h23
      ext ⟨i, j⟩
      fin_cases i <;> fin_cases j
      · exact h00
      · convert h01; simp
      · convert h22; simp
      · convert h23; simp
    intro c₁ c₂ h
    dsimp only at h
    have hsub :
        (∑ i : Fin 2, ∑ j : Fin (k i),
          (c₁ - c₂) ⟨i, j⟩ • jetFeature (Γ i) (Ω i) (Nop i) (Q i) j.val) = 0 := by
      have hdiff :
          (∑ i : Fin 2, ∑ j : Fin (k i),
            (c₁ - c₂) ⟨i, j⟩ • jetFeature (Γ i) (Ω i) (Nop i) (Q i) j.val) =
          (∑ i : Fin 2, ∑ j : Fin (k i),
            c₁ ⟨i, j⟩ • jetFeature (Γ i) (Ω i) (Nop i) (Q i) j.val) -
          (∑ i : Fin 2, ∑ j : Fin (k i),
            c₂ ⟨i, j⟩ • jetFeature (Γ i) (Ω i) (Nop i) (Q i) j.val) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        exact sub_smul (c₁ ⟨i, j⟩) (c₂ ⟨i, j⟩) _
      rw [hdiff, h, sub_self]
    exact sub_eq_zero.mp (hzero (c₁ - c₂) hsub)
  have hcov : ∀ i : Fin 2, ∃ N : ℕ, primeCoefficient (s N) (ρ i) 0 ≠ 0 := by
    intro i
    rcases primeCoefficient_two_one_or_two_ne_zero (ρ i) with h21 | h22
    · exact ⟨0, by simpa [s] using h21⟩
    · exact ⟨1, by simpa [s] using h22⟩
  obtain ⟨ht, hinf⟩ :=
    unconditional_block_separated_full_jet_separation s ρ hi k hk σ hkσ Γ Ω Nop Q hlin hcov
  let v₀ : ∀ i : Fin 2, Fin (k i) → ℂ := fun i j =>
    if i = 0 ∧ j.val = 1 then 1 else 0
  let q₀ := (spectralSchemeJetEquiv ρ hi k hk).symm v₀
  let w := q₀ - schemeReflection ρ hi k hk σ hkσ q₀
  have hw_range : w ∈ LinearMap.range (LinearMap.id - schemeReflection ρ hi k hk σ hkσ) :=
    ⟨q₀, rfl⟩
  have hw_ne : w ≠ 0 := by
    intro hw0
    have hcoord := congrArg
      (fun q => spectralSchemeJetEquiv ρ hi k hk q 0 ⟨1, by decide⟩) hw0
    rw [map_zero] at hcoord
    dsimp only [w, q₀, schemeReflection, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      at hcoord
    rw [map_sub, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at hcoord
    change v₀ 0 ⟨1, by decide⟩ -
      v₀ (σ 0) (Fin.cast (hkσ 0).symm ⟨1, by decide⟩) = 0 at hcoord
    have hv1 : v₀ 0 ⟨1, by decide⟩ = 1 := by simp [v₀]
    have hv2 : v₀ (σ 0) (Fin.cast (hkσ 0).symm ⟨1, by decide⟩) = 0 := by
      simp [v₀, σ]
    rw [hv1, hv2, sub_zero] at hcoord
    exact one_ne_zero hcoord
  have hw_lead_fail : ∀ N : ℕ, schemeMellinSampling s ρ hi k hk Γ Ω Nop Q k N w = 0 := by
    intro N
    change mellinPacketMap s ρ Γ Ω Nop Q k N
      (jetLeadingSlice hk (spectralSchemeJetEquiv ρ hi k hk
        (q₀ - schemeReflection ρ hi k hk σ hkσ q₀))) = 0
    have hlead0 : jetLeadingSlice hk (spectralSchemeJetEquiv ρ hi k hk
        (q₀ - schemeReflection ρ hi k hk σ hkσ q₀)) = 0 := by
      ext i
      dsimp only [q₀, schemeReflection, jetLeadingSlice, jetReflect, LinearMap.coe_mk,
        AddHom.coe_mk, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      rw [map_sub, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
      change v₀ i ⟨0, hk i⟩ -
        v₀ (σ i) (Fin.cast (hkσ i).symm ⟨0, hk i⟩) = 0
      fin_cases i <;> simp [v₀, σ]
    rw [hlead0, map_zero]
  exact ⟨ρ, hi, k, hk, σ, hkσ, s, Γ, Ω, Nop, Q, rfl, rfl, rfl, rfl, rfl, hs, hr, hnil,
    ⟨w, hw_range, hw_ne, hw_lead_fail⟩, ht, hinf⟩

/-- Trap T16 non-commutativity witness over `Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem matrix2_noncommutativity_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A :=
  MellinSpectralSchemeSeparationBridge.matrix_noncommutativity_witness

/-- Trap T16 non-commutativity witness over `Matrix (Fin 4) (Fin 4) ℂ`. -/
theorem matrix4_noncommutativity_witness :
    ∃ A B : Matrix (Fin 4) (Fin 4) ℂ, A * B ≠ B * A := by
  let A : Matrix (Fin 4) (Fin 4) ℂ :=
    Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0
  let B : Matrix (Fin 4) (Fin 4) ℂ :=
    Matrix.of fun i j => if i = 1 ∧ j = 0 then 1 else 0
  refine ⟨A, B, ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M 0 0) h
  simp [A, B, Matrix.mul_apply] at h00

end ConcreteNilpotentWitness

end InfoGeometry.Physics.MellinArtinianSchemeFullJetBridge
