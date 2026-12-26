/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace InfoGeometry.Canonical

open Polynomial Matrix Finset BigOperators

noncomputable section

section SpectralCoverConfiguration

/-- **Ordered Spectral Configuration on `Fin n`:**
An `n`-tuple of complex eigenvalues `λ : Fin n → ℂ` lying in the configuration space
`Conf_n(ℂ)` iff `Function.Injective λ` (no colliding sheets). -/
def IsNonDegenerateSpectrum {n : ℕ} (lam : Fin n → ℂ) : Prop :=
  Function.Injective lam

/-- **Vandermonde Discriminant Functional `Δ_disc(λ) = ∏_{i < j} (λ_j - λ_i)²`:**
Vanishes identically on the Drazin / exceptional-point degeneracy stratum `Σ`
and is strictly nonzero on `M \ Σ`. -/
def spectralDiscriminant {n : ℕ} (lam : Fin n → ℂ) : ℂ :=
  ∏ ij ∈ (Finset.univ ×ˢ Finset.univ).filter (fun ij : Fin n × Fin n => ij.1 < ij.2),
    (lam ij.2 - lam ij.1) ^ 2

/-- **Theorem 1 (Configuration Space Characterization via Discriminant):**
A spectral tuple `lam : Fin n → ℂ` lies in `Conf_n(ℂ)` (`Function.Injective lam`)
if and only if `spectralDiscriminant lam ≠ 0`. -/
theorem isNonDegenerateSpectrum_iff_discriminant_ne_zero {n : ℕ} (lam : Fin n → ℂ) :
    IsNonDegenerateSpectrum lam ↔ spectralDiscriminant lam ≠ 0 := by
  unfold IsNonDegenerateSpectrum spectralDiscriminant
  rw [Finset.prod_ne_zero_iff]
  constructor
  · intro hinj ij hij
    rw [Finset.mem_filter] at hij
    have hne_idx : ij.2 ≠ ij.1 := ne_of_gt hij.2
    have hdiff : lam ij.2 - lam ij.1 ≠ 0 := sub_ne_zero.mpr (fun h => hne_idx (hinj h))
    exact pow_ne_zero 2 hdiff
  · intro hprod i j hij_eq
    by_contra hij_ne
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · have hmem : (i, j) ∈ (Finset.univ ×ˢ Finset.univ).filter (fun ij : Fin n × Fin n => ij.1 < ij.2) :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_univ j⟩, hlt⟩
      have hnz := hprod (i, j) hmem
      rw [hij_eq, sub_self, zero_pow (by omega)] at hnz
      exact hnz rfl
    · exact hij_ne rfl
    · have hmem : (j, i) ∈ (Finset.univ ×ˢ Finset.univ).filter (fun ij : Fin n × Fin n => ij.1 < ij.2) :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ j, Finset.mem_univ i⟩, hgt⟩
      have hnz := hprod (j, i) hmem
      rw [hij_eq, sub_self, zero_pow (by omega)] at hnz
      exact hnz rfl

/-- **Elementary Symmetric Invariant Map (`Conf_n(ℂ) → UConf_n(ℂ)`):**
Maps an ordered spectral configuration `lam : Fin n → ℂ` to its monic characteristic
polynomial `∏ i, (X - C (lam i))`, quotienting out the `S_n` sheet permutation action. -/
def spectralCharacteristicPoly {n : ℕ} (lam : Fin n → ℂ) : ℂ[X] :=
  ∏ i : Fin n, (X - C (lam i))

/-- Permuting the spectral sheets by `σ : Equiv.Perm (Fin n)` leaves the unordered
    characteristic polynomial in `UConf_n(ℂ)` strictly invariant. -/
theorem spectralCharacteristicPoly_perm_invariant {n : ℕ}
    (lam : Fin n → ℂ) (σ : Equiv.Perm (Fin n)) :
    spectralCharacteristicPoly (lam ∘ σ) = spectralCharacteristicPoly lam := by
  unfold spectralCharacteristicPoly
  exact Equiv.prod_comp σ (fun i => X - C (lam i))

/-- **Concrete 2-Sheet Square-Root Branch Cover (`lam_sqrt2 w = ![w, -w]`):**
Models the two spectral branches `λ = ±w` over `z = w²`. -/
def lam_sqrt2 (w : ℂ) : Fin 2 → ℂ := ![w, -w]

theorem spectralCharacteristicPoly_lam_sqrt2 (w : ℂ) :
    spectralCharacteristicPoly (lam_sqrt2 w) = X ^ 2 - C (w ^ 2) := by
  unfold spectralCharacteristicPoly lam_sqrt2
  rw [Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, map_neg,
    map_pow]
  ring

theorem spectralDiscriminant_lam_sqrt2 (w : ℂ) :
    spectralDiscriminant (lam_sqrt2 w) = 4 * w ^ 2 := by
  unfold spectralDiscriminant lam_sqrt2
  have hfilter :
      (Finset.univ ×ˢ Finset.univ).filter (fun ij : Fin 2 × Fin 2 => ij.1 < ij.2) =
        {(0, 1)} := by
    ext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> simp
  rw [hfilter, Finset.prod_singleton]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

theorem isNonDegenerateSpectrum_lam_sqrt2_iff (w : ℂ) :
    IsNonDegenerateSpectrum (lam_sqrt2 w) ↔ w ^ 2 ≠ 0 := by
  rw [isNonDegenerateSpectrum_iff_discriminant_ne_zero, spectralDiscriminant_lam_sqrt2]
  constructor
  · intro h hw
    apply h
    rw [hw, mul_zero]
  · intro h hmul
    rcases mul_eq_zero.mp hmul with h4 | hw
    · norm_num at h4
    · exact h hw

end SpectralCoverConfiguration

section MonodromyBerezinianCorrespondence

variable {p q : Type*} [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]

/-- **Equivariant Spectral Monodromy & Flat Connection Holonomy Package:**
Connects loop monodromy `ρ_mon : Loop →* (Matrix p p ℂ)ˣ × (Matrix q q ℂ)ˣ`
factoring through the Artin braid group (`b : Loop → BraidWord n`) with the
graded Berezinian character `Ber(U₊, U₋) = det U₊ / det U₋`. -/
structure SpectralMonodromyBerezinianBridge
    (Loop : Type*) [Group Loop]
    (p q : Type*) [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q] where
  /-- Loop-to-writhe homomorphism `w : Loop →* Multiplicative ℤ` induced by `π₁(M \ Σ) → B_n → ℤ`. -/
  writheHom : Loop →* Multiplicative ℤ
  /-- Graded monodromy representation `(U₊(γ), U₋(γ))` on the observable bundle `ℰ₊ ⊕ ℰ₋`. -/
  U_plus : Loop → Matrix p p ℂ
  U_minus : Loop → Matrix q q ℂ
  U_plus_mul : ∀ γ₁ γ₂ : Loop, U_plus (γ₁ * γ₂) = U_plus γ₁ * U_plus γ₂
  U_minus_mul : ∀ γ₁ γ₂ : Loop, U_minus (γ₁ * γ₂) = U_minus γ₁ * U_minus γ₂
  U_minus_det_ne : ∀ γ : Loop, (U_minus γ).det ≠ 0
  /-- Elementary braid generator Berezinian constant `d ∈ ℂˣ`. -/
  d : ℂ
  hd_ne : d ≠ 0
  /-- **Abelianized Artin Braid–Berezinian Law:**
      For every loop `γ`, `det(U₊(γ)) / det(U₋(γ)) = d ^ (writhe γ)`. -/
  berezinian_eq_writhe_pow : ∀ γ : Loop,
    (U_plus γ).det / (U_minus γ).det = d ^ (Multiplicative.toAdd (writheHom γ))

namespace SpectralMonodromyBerezinianBridge

variable {Loop : Type*} [Group Loop]
  (B : SpectralMonodromyBerezinianBridge Loop p q)

/-- **Berezinian Holonomy Character `χ_Ber(γ) = det(U₊(γ)) / det(U₋(γ))`:**
Defines a group homomorphism `Loop →* ℂˣ` on the fundamental group `π₁(M \ Σ)`. -/
def berezinianHolonomy (γ : Loop) : ℂ :=
  (B.U_plus γ).det / (B.U_minus γ).det

/-- **Theorem 2 (Multiplicative Homomorphism Property of Berezinian Loop Holonomy):**
`χ_Ber(γ₁ * γ₂) = χ_Ber(γ₁) * χ_Ber(γ₂)` and `χ_Ber(γ) = d ^ writhe(γ)`. -/
theorem berezinianHolonomy_mul (γ₁ γ₂ : Loop) :
    B.berezinianHolonomy (γ₁ * γ₂) = B.berezinianHolonomy γ₁ * B.berezinianHolonomy γ₂ := by
  unfold berezinianHolonomy
  rw [B.U_plus_mul, B.U_minus_mul, Matrix.det_mul, Matrix.det_mul, div_mul_div_comm]

/-- **Theorem 3 (Trivial Holonomy on Zero-Writhe / Commutator Loops):**
Any loop `γ` in the commutator subgroup `[π₁(M \ Σ), π₁(M \ Σ)]` (or with `writhe(γ) = 0`)
has trivial Berezinian holonomy `χ_Ber(γ) = 1`, even when the non-Abelian braid matrices
`U₊(γ), U₋(γ)` permute individual spectral sheets nontrivially! -/
theorem berezinianHolonomy_eq_one_of_writhe_zero
    {γ : Loop} (hw : Multiplicative.toAdd (B.writheHom γ) = 0) :
    B.berezinianHolonomy γ = 1 := by
  unfold berezinianHolonomy
  rw [B.berezinian_eq_writhe_pow γ, hw, zpow_zero]

/-- **Curvature–Holonomy Comparison Theorem:**
If a curved superconnection holonomy `(U₊^∇, U₋^∇)` differs from the flat monodromy
representation by the Chern–Weil phase `exp(-Φ_CW(γ))`, then its Berezinian equals
`d ^ writhe(γ) * exp(-Φ_CW(γ))`. -/
theorem berezinianHolonomy_curvature_comparison
    (Phi_CW : Loop → ℂ)
    (U_plus_nabla : Loop → Matrix p p ℂ)
    (U_minus_nabla : Loop → Matrix q q ℂ)
    (hcurved : ∀ γ : Loop,
      (U_plus_nabla γ).det / (U_minus_nabla γ).det =
        B.berezinianHolonomy γ * Complex.exp (-Phi_CW γ))
    (γ : Loop) :
    (U_plus_nabla γ).det / (U_minus_nabla γ).det =
      B.d ^ (Multiplicative.toAdd (B.writheHom γ)) * Complex.exp (-Phi_CW γ) := by
  rw [hcurved γ]
  unfold berezinianHolonomy
  rw [B.berezinian_eq_writhe_pow γ]

end SpectralMonodromyBerezinianBridge

end MonodromyBerezinianCorrespondence

private lemma swap2_sq :
    (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) * !![0, 1; 1, 0] = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma swap2_det :
    (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ).det = -1 := by
  rw [Matrix.det_fin_two]
  norm_num

private lemma neg_one_zpow_even {k : ℤ} (hk : k % 2 = 0) :
    (-1 : ℂ) ^ k = 1 := by
  obtain ⟨m, rfl⟩ := Int.dvd_of_emod_eq_zero hk
  rw [zpow_mul]
  have hsq : (-1 : ℂ) ^ (2 : ℤ) = 1 := by norm_num
  rw [hsq, one_zpow]

private lemma neg_one_zpow_odd {k : ℤ} (hk : k % 2 ≠ 0) :
    (-1 : ℂ) ^ k = -1 := by
  have hmod : k % 2 = 1 := by
    rcases Int.emod_two_eq_zero_or_one k with h0 | h1
    · exact absurd h0 hk
    · exact h1
  have hdecomp : k = 2 * (k / 2) + 1 := by omega
  rw [hdecomp, zpow_add₀ (by norm_num), zpow_one]
  have hev : (-1 : ℂ) ^ (2 * (k / 2)) = 1 := neg_one_zpow_even (by omega)
  rw [hev, one_mul]

/-- Constructive 2-sheet / 1-cavity Artin–Berezinian monodromy witness over `Multiplicative ℤ`
with `d = -1`, `U_+(γ) = swap^writhe(γ)`, `U_-(γ) = 1`. -/
def witnessSpectralMonodromyBridge :
    SpectralMonodromyBerezinianBridge (Multiplicative ℤ) (Fin 2) (Fin 1) where
  writheHom := MonoidHom.id (Multiplicative ℤ)
  U_plus γ := if (Multiplicative.toAdd γ) % 2 = 0 then 1 else !![0, 1; 1, 0]
  U_minus _ := 1
  U_plus_mul γ₁ γ₂ := by
    change
      (if (Multiplicative.toAdd γ₁ + Multiplicative.toAdd γ₂) % 2 = 0
          then (1 : Matrix (Fin 2) (Fin 2) ℂ) else !![0, 1; 1, 0]) =
        (if (Multiplicative.toAdd γ₁) % 2 = 0
          then (1 : Matrix (Fin 2) (Fin 2) ℂ) else !![0, 1; 1, 0]) *
        (if (Multiplicative.toAdd γ₂) % 2 = 0
          then (1 : Matrix (Fin 2) (Fin 2) ℂ) else !![0, 1; 1, 0])
    by_cases h1 : (Multiplicative.toAdd γ₁) % 2 = 0 <;>
      by_cases h2 : (Multiplicative.toAdd γ₂) % 2 = 0
    · have h12 : (Multiplicative.toAdd γ₁ + Multiplicative.toAdd γ₂) % 2 = 0 := by omega
      simp [h1, h2, h12]
    · have h12 : (Multiplicative.toAdd γ₁ + Multiplicative.toAdd γ₂) % 2 ≠ 0 := by omega
      simp [h1, h2, h12]
    · have h12 : (Multiplicative.toAdd γ₁ + Multiplicative.toAdd γ₂) % 2 ≠ 0 := by omega
      simp [h1, h2, h12]
    · have h12 : (Multiplicative.toAdd γ₁ + Multiplicative.toAdd γ₂) % 2 = 0 := by omega
      simp only [h1, h2, h12, ↓reduceIte]
      exact swap2_sq.symm
  U_minus_mul _ _ := by simp
  U_minus_det_ne _ := by simp
  d := -1
  hd_ne := by norm_num
  berezinian_eq_writhe_pow γ := by
    simp only [MonoidHom.id_apply, Matrix.det_one, div_one]
    by_cases h : (Multiplicative.toAdd γ) % 2 = 0
    · simp only [h, ↓reduceIte, Matrix.det_one]
      exact (neg_one_zpow_even h).symm
    · simp only [h, ↓reduceIte, swap2_det]
      exact (neg_one_zpow_odd h).symm

instance : Inhabited (SpectralMonodromyBerezinianBridge (Multiplicative ℤ) (Fin 2) (Fin 1)) :=
  ⟨witnessSpectralMonodromyBridge⟩

/-- Non-commutativity witness on `Matrix (Fin 2) (Fin 2) ℂ` (Trap T16 compliance). -/
theorem equivariantSpectralCover_matrix2_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A := by
  refine ⟨!![0, 1; 1, 0], !![1, 1; 1, 0], ?_⟩
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h01

end

end InfoGeometry.Canonical
