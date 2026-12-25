/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.ArnoldKZFlatnessBridge
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Majorana Polynomials, Gaudin Commutativity, and Richardson Root Equations

Builds directly on `InfoGeometry.Canonical.ArnoldKZFlatnessBridge` (`InfinitesimalBraidResidues`):

1. **Arnold Partial-Fraction Identity & Gaudin Commutativity** (`gaudinHamiltonian_commute`):
   For any `InfinitesimalBraidResidues n A` over a `ℂ`-algebra `A` and distinct punctures
   `z : Fin n → ℂ`, the Gaudin Hamiltonians
   `H_a = ∑ b ≠ a, (z a - z b)⁻¹ • R_{ab}`
   commute pairwise (`bracket (H_a) (H_b) = 0`). This is an abstract Gaudin-family
   theorem from infinitesimal braid relations. It does not identify a given
   nuclear pairing Hamiltonian with that family.
2. **Finite-coupling Richardson equations** (`richardsonRootFactor_logDeriv`):
   the logarithmic derivative of the one-root factor of the confluent master
   function is twice the finite-coupling Richardson residual, with explicit
   non-collision hypotheses.
3. **Majorana Spin Polynomials & Cayley 1st Transvectant**:
   Maximal spin coupling `p₁ * p₂` adds degrees and unions Majorana star multisets,
   while `cayleyFirstTransvectant p₁ p₂ = p₁' * p₂ - p₁ * p₂'` is skew-symmetric and
   vanishes on identical constellations.
-/

noncomputable section

namespace InfoGeometry.Canonical.MajoranaGaudinArnoldBridge

open scoped BigOperators
open InfoGeometry.Canonical.KZLogarithmicConnection
open InfoGeometry.Canonical.ArnoldKZFlatnessBridge

section GaudinIntegrability

/-- Arnold partial-fraction identity for distinct complex punctures. -/
theorem partial_fraction_arnold {za zb zc : ℂ}
    (hab : za ≠ zb) (hac : za ≠ zc) (hbc : zb ≠ zc) :
    (za - zc)⁻¹ * (zb - zc)⁻¹ = (za - zb)⁻¹ * ((zb - zc)⁻¹ - (za - zc)⁻¹) := by
  have h1 : za - zb ≠ 0 := sub_ne_zero.mpr hab
  have h2 : za - zc ≠ 0 := sub_ne_zero.mpr hac
  have h3 : zb - zc ≠ 0 := sub_ne_zero.mpr hbc
  field_simp [h1, h2, h3]
  ring

private lemma bracket_self {A : Type*} [Ring A] (x : A) : bracket x x = 0 := by
  unfold bracket
  exact sub_self _

private lemma bracket_antisymm {A : Type*} [Ring A] (x y : A) :
    bracket x y = -bracket y x := by
  unfold bracket
  noncomm_ring

private lemma bracket_add_left {A : Type*} [Ring A] (x y z : A) :
    bracket (x + y) z = bracket x z + bracket y z := by
  unfold bracket
  noncomm_ring

private lemma bracket_add_right {A : Type*} [Ring A] (x y z : A) :
    bracket x (y + z) = bracket x y + bracket x z := by
  unfold bracket
  noncomm_ring

private lemma bracket_smul_left {A : Type*} [Ring A] [Algebra ℂ A] (c : ℂ) (x y : A) :
    bracket (c • x) y = c • bracket x y := by
  unfold bracket
  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_sub]

private lemma bracket_smul_right {A : Type*} [Ring A] [Algebra ℂ A] (c : ℂ) (x y : A) :
    bracket x (c • y) = c • bracket x y := by
  unfold bracket
  rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_sub]

private lemma bracket_sum_left {ι A : Type*} [Ring A] (s : Finset ι) (f : ι → A) (y : A) :
    bracket (∑ i ∈ s, f i) y = ∑ i ∈ s, bracket (f i) y := by
  unfold bracket
  rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]

private lemma bracket_sum_right {ι A : Type*} [Ring A] (x : A) (s : Finset ι) (g : ι → A) :
    bracket x (∑ j ∈ s, g j) = ∑ j ∈ s, bracket x (g j) := by
  unfold bracket
  rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib]

/-- The Gaudin Hamiltonian at puncture `a`: `H_a = ∑ b ≠ a, (z a - z b)⁻¹ • R_{ab}`. -/
def gaudinHamiltonian {n : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]
    (z : Fin n → ℂ) (R : InfinitesimalBraidResidues n A) (a : Fin n) : A :=
  ∑ b ∈ Finset.univ.filter (fun b => b ≠ a), (z a - z b)⁻¹ • R.residue a b

/-- **Gaudin commutativity theorem:**
    For distinct punctures `z : Fin n → ℂ` and any `InfinitesimalBraidResidues n A`,
    all Hamiltonians built from those residues commute pairwise: `[H_a, H_b] = 0`.
    A concrete nuclear Richardson model still needs an explicit residue/action map. -/
theorem gaudinHamiltonian_commute {n : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]
    (z : Fin n → ℂ) (hz : Function.Injective z)
    (R : InfinitesimalBraidResidues n A) (a b : Fin n) :
    bracket (gaudinHamiltonian z R a) (gaudinHamiltonian z R b) = 0 := by
  by_cases hab : a = b
  · subst hab
    exact bracket_self _
  · have hba : b ≠ a := Ne.symm hab
    unfold gaudinHamiltonian
    rw [bracket_sum_left]
    simp_rw [bracket_sum_right, bracket_smul_left, bracket_smul_right, smul_smul]
    -- Split outer sum at `b` (`c = b` vs `c ≠ b`):
    have hb_mem : b ∈ Finset.univ.filter (fun c => c ≠ a) := by simp [hba]
    rw [← Finset.add_sum_erase _ _ hb_mem]
    -- For `c = b`: split inner sum at `a` (`d = a` vs `d ≠ a`):
    have ha_mem : a ∈ Finset.univ.filter (fun d => d ≠ b) := by simp [hab]
    have h_b_term :
        (∑ d ∈ Finset.univ.filter (fun d => d ≠ b),
          ((z a - z b)⁻¹ * (z b - z d)⁻¹) • bracket (R.residue a b) (R.residue b d)) =
        ∑ d ∈ (Finset.univ.filter (fun d => d ≠ b)).erase a,
          ((z a - z b)⁻¹ * (z b - z d)⁻¹) • bracket (R.residue a b) (R.residue b d) := by
      rw [← Finset.add_sum_erase _ _ ha_mem]
      have hsymm : bracket (R.residue a b) (R.residue b a) = 0 := by
        rw [R.symmetric b a, bracket_self]
      simp [hsymm]
    rw [h_b_term]
    -- For each `c ∈ (filter (≠ a)).erase b`, split inner sum at `a` and `c`:
    have h_other_terms :
        (∑ c ∈ (Finset.univ.filter (fun c => c ≠ a)).erase b,
          ∑ d ∈ Finset.univ.filter (fun d => d ≠ b),
            ((z a - z c)⁻¹ * (z b - z d)⁻¹) • bracket (R.residue a c) (R.residue b d)) =
        ∑ c ∈ (Finset.univ.filter (fun c => c ≠ a)).erase b,
          (((z a - z c)⁻¹ * (z b - z a)⁻¹) • bracket (R.residue a c) (R.residue b a) +
           ((z a - z c)⁻¹ * (z b - z c)⁻¹) • bracket (R.residue a c) (R.residue b c)) := by
      apply Finset.sum_congr rfl
      intro c hc
      have hca : c ≠ a := (Finset.mem_filter.mp (Finset.mem_erase.mp hc).2).2
      have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
      have ha_in : a ∈ Finset.univ.filter (fun d => d ≠ b) := by simp [hab]
      have hc_in : c ∈ (Finset.univ.filter (fun d => d ≠ b)).erase a := by
        simp [hca, hcb]
      rw [← Finset.add_sum_erase _ _ ha_in, ← Finset.add_sum_erase _ _ hc_in]
      have hrest :
          (∑ d ∈ ((Finset.univ.filter (fun d => d ≠ b)).erase a).erase c,
            ((z a - z c)⁻¹ * (z b - z d)⁻¹) • bracket (R.residue a c) (R.residue b d)) = 0 := by
        apply Finset.sum_eq_zero
        intro d hd
        have hdc : d ≠ c := (Finset.mem_erase.mp hd).1
        have hd1 := Finset.mem_erase.mp hd
        have hda : d ≠ a := (Finset.mem_erase.mp hd1.2).1
        have hdb : d ≠ b := (Finset.mem_filter.mp (Finset.mem_erase.mp hd1.2).2).2
        have hdisj := R.disjoint_commute a c b d
          hca.symm hdb.symm hab hda.symm hcb hdc.symm
        rw [hdisj, smul_zero]
      rw [hrest, add_zero]
    rw [h_other_terms]
    have hset_eq :
        (Finset.univ.filter (fun d => d ≠ b)).erase a =
          (Finset.univ.filter (fun c => c ≠ a)).erase b := by
      ext c
      simp [and_comm]
    rw [hset_eq, ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro c hc
    have hca : c ≠ a := (Finset.mem_filter.mp (Finset.mem_erase.mp hc).2).2
    have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
    have hza_zb : z a ≠ z b := fun h => hab (hz h)
    have hza_zc : z a ≠ z c := fun h => hca.symm (hz h)
    have hzb_zc : z b ≠ z c := fun h => hcb.symm (hz h)
    have hpf := partial_fraction_arnold hza_zb hza_zc hzb_zc
    have h_ab_bc : bracket (R.residue a b) (R.residue b c) =
        -bracket (R.residue a b) (R.residue a c) := by
      have hs := R.shared_commute a b c hab hca.symm hcb.symm
      rw [bracket_add_right] at hs
      exact eq_neg_of_add_eq_zero_right hs
    have h_ac_bc : bracket (R.residue a c) (R.residue b c) =
        bracket (R.residue a b) (R.residue a c) := by
      have hs := R.shared_commute c a b hca hcb hab
      rw [R.symmetric c a, R.symmetric c b, bracket_add_right] at hs
      have h1 : bracket (R.residue a c) (R.residue b c) =
          -bracket (R.residue a c) (R.residue a b) := eq_neg_of_add_eq_zero_left hs
      rw [h1, bracket_antisymm (R.residue a c) (R.residue a b), neg_neg]
    have h_ac_ba : bracket (R.residue a c) (R.residue b a) =
        -bracket (R.residue a b) (R.residue a c) := by
      rw [R.symmetric b a, bracket_antisymm (R.residue a c) (R.residue a b)]
    have h_zba : (z b - z a)⁻¹ = -(z a - z b)⁻¹ := by
      rw [← inv_neg, neg_sub]
    rw [h_ab_bc, h_ac_bc, h_ac_ba, h_zba]
    have hcoeff :
        -((z a - z b)⁻¹ * (z b - z c)⁻¹) +
          ((z a - z b)⁻¹ * (z a - z c)⁻¹ + (z a - z c)⁻¹ * (z b - z c)⁻¹) = 0 := by
      rw [hpf]
      ring
    simp only [smul_neg, mul_neg, neg_smul, neg_neg,
      mul_comm (z a - z c)⁻¹ (z a - z b)⁻¹]
    rw [← neg_smul, ← add_smul, ← add_smul, hcoeff, zero_smul]

/-- A commuting Cartan-field shift of the abstract Gaudin family.

This is an algebraic commutativity result under the displayed covariance
hypotheses. It does not identify these operators with a finite-coupling
nuclear pairing Hamiltonian or establish a Bethe ansatz for that Hamiltonian. -/
theorem richardsonHamiltonian_commute {n : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]
    (z : Fin n → ℂ) (hz : Function.Injective z)
    (R : InfinitesimalBraidResidues n A) (Jz : Fin n → A) (c : ℂ)
    (hJz_comm : ∀ a b, bracket (Jz a) (Jz b) = 0)
    (hJz_disj : ∀ a b d, a ≠ b → a ≠ d → bracket (Jz a) (R.residue b d) = 0)
    (hJz_pair : ∀ a b, a ≠ b → bracket (Jz a + Jz b) (R.residue a b) = 0)
    (a b : Fin n) :
    bracket (gaudinHamiltonian z R a + c • Jz a)
            (gaudinHamiltonian z R b + c • Jz b) = 0 := by
  by_cases hab : a = b
  · subst hab
    exact bracket_self _
  · have h_G : bracket (gaudinHamiltonian z R a) (gaudinHamiltonian z R b) = 0 :=
      gaudinHamiltonian_commute z hz R a b
    have h_cross :
        bracket (gaudinHamiltonian z R a) (Jz b) +
          bracket (Jz a) (gaudinHamiltonian z R b) = 0 := by
      unfold gaudinHamiltonian
      rw [bracket_sum_left, bracket_sum_right]
      have hb_mem : b ∈ Finset.univ.filter (fun d => d ≠ a) := by simp [Ne.symm hab]
      have ha_mem : a ∈ Finset.univ.filter (fun d => d ≠ b) := by simp [hab]
      rw [← Finset.add_sum_erase _ _ hb_mem, ← Finset.add_sum_erase _ _ ha_mem]
      have h1 :
          (∑ d ∈ (Finset.univ.filter (fun d => d ≠ a)).erase b,
            bracket ((z a - z d)⁻¹ • R.residue a d) (Jz b)) = 0 := by
        apply Finset.sum_eq_zero
        intro d hd
        have hda : d ≠ a := (Finset.mem_filter.mp (Finset.mem_erase.mp hd).2).2
        have hdb : d ≠ b := (Finset.mem_erase.mp hd).1
        rw [bracket_smul_left, bracket_antisymm, hJz_disj b a d (Ne.symm hab) hdb.symm,
          neg_zero, smul_zero]
      have h2 :
          (∑ d ∈ (Finset.univ.filter (fun d => d ≠ b)).erase a,
            bracket (Jz a) ((z b - z d)⁻¹ • R.residue b d)) = 0 := by
        apply Finset.sum_eq_zero
        intro d hd
        have hdb : d ≠ b := (Finset.mem_filter.mp (Finset.mem_erase.mp hd).2).2
        have hda : d ≠ a := (Finset.mem_erase.mp hd).1
        rw [bracket_smul_right, hJz_disj a b d hab hda.symm, smul_zero]
      rw [h1, h2, add_zero, add_zero, bracket_smul_left, bracket_smul_right]
      have h_zba : (z b - z a)⁻¹ = -(z a - z b)⁻¹ := by rw [← inv_neg, neg_sub]
      rw [h_zba, R.symmetric b a, bracket_antisymm (R.residue a b) (Jz b)]
      have hsum_j : bracket (Jz a) (R.residue a b) + bracket (Jz b) (R.residue a b) = 0 := by
        rw [← sub_zero (bracket (Jz a) (R.residue a b) + bracket (Jz b) (R.residue a b))]
        have hp := hJz_pair a b hab
        unfold bracket at hp ⊢
        calc (Jz a * R.residue a b - R.residue a b * Jz a) +
              (Jz b * R.residue a b - R.residue a b * Jz b) - 0
            = (Jz a + Jz b) * R.residue a b - R.residue a b * (Jz a + Jz b) := by noncomm_ring
          _ = 0 := hp
      calc (z a - z b)⁻¹ • (-bracket (Jz b) (R.residue a b)) +
            (-(z a - z b)⁻¹) • bracket (Jz a) (R.residue a b)
          = (-(z a - z b)⁻¹) • (bracket (Jz b) (R.residue a b) +
              bracket (Jz a) (R.residue a b)) := by
            rw [smul_neg, neg_smul, neg_smul, smul_add, neg_add]
        _ = 0 := by rw [add_comm, hsum_j, smul_zero]
    calc bracket (gaudinHamiltonian z R a + c • Jz a)
            (gaudinHamiltonian z R b + c • Jz b)
        = bracket (gaudinHamiltonian z R a) (gaudinHamiltonian z R b) +
            c • (bracket (gaudinHamiltonian z R a) (Jz b) +
                 bracket (Jz a) (gaudinHamiltonian z R b)) +
            (c * c) • bracket (Jz a) (Jz b) := by
          calc
            bracket (gaudinHamiltonian z R a + c • Jz a)
                (gaudinHamiltonian z R b + c • Jz b)
                = bracket (gaudinHamiltonian z R a) (gaudinHamiltonian z R b) +
                    bracket (gaudinHamiltonian z R a) (c • Jz b) +
                    bracket (c • Jz a) (gaudinHamiltonian z R b) +
                    bracket (c • Jz a) (c • Jz b) := by
                      rw [bracket_add_left, bracket_add_right, bracket_add_right, ← add_assoc]
            _ = bracket (gaudinHamiltonian z R a) (gaudinHamiltonian z R b) +
                  c • (bracket (gaudinHamiltonian z R a) (Jz b) +
                    bracket (Jz a) (gaudinHamiltonian z R b)) +
                  (c * c) • bracket (Jz a) (Jz b) := by
                    rw [bracket_smul_right, bracket_smul_left, bracket_smul_left,
                      bracket_smul_right, smul_smul, smul_add]
                    abel
      _ = 0 := by simp only [h_G, h_cross, hJz_comm a b, smul_zero, add_zero]

end GaudinIntegrability

section FiniteCouplingRichardsonRoots

/-- Shell-energy factors in the confluent Richardson master function. -/
def richardsonEnergyFactor {r : ℕ} (energies : Fin r → ℂ)
    (degeneracies : Fin r → ℕ) (x : ℂ) : ℂ :=
  ∏ a : Fin r, (x - energies a) ^ (-(degeneracies a : ℤ))

/-- Pair-root factors in the one-variable slice of the confluent master function. -/
def richardsonPairFactor {m : ℕ} (roots : Fin m → ℂ) (i : Fin m) (x : ℂ) : ℂ :=
  ∏ j ∈ Finset.univ.filter (fun j : Fin m => j ≠ i), (x - roots j) ^ (2 : ℕ)

/-- The one-root factor of the confluent Richardson master function, with all
terms independent of the selected root omitted.  The spectral parameter is
`x`; `roots j` for `j ≠ i` and the shell energies are held fixed. -/
def richardsonRootFactor {m r : ℕ} (G : ℂ) (energies : Fin r → ℂ)
    (degeneracies : Fin r → ℕ) (roots : Fin m → ℂ) (i : Fin m) (x : ℂ) : ℂ :=
  Complex.exp ((2 / G) * x) *
    richardsonEnergyFactor energies degeneracies x * richardsonPairFactor roots i x

/-- Finite-coupling Richardson residual in the convention
`1/G - Σ_a (Ω_a/2)/(x-ε_a) + Σ_{j≠i} 1/(x-t_j)`. -/
def richardsonBetheResidual {m r : ℕ} (G : ℂ) (energies : Fin r → ℂ)
    (degeneracies : Fin r → ℕ) (roots : Fin m → ℂ) (i : Fin m) (x : ℂ) : ℂ :=
  1 / G -
    ∑ a : Fin r, (((degeneracies a : ℂ) / 2) / (x - energies a)) +
    ∑ j ∈ Finset.univ.filter (fun j : Fin m => j ≠ i), 1 / (x - roots j)

private lemma logDeriv_shift_zpow (c x : ℂ) (n : ℤ) :
    logDeriv (fun y : ℂ => (y - c) ^ n) x = (n : ℂ) / (x - c) := by
  rw [logDeriv_fun_zpow (by fun_prop) n]
  simp [logDeriv_apply, div_eq_mul_inv]

private lemma richardsonEnergyFactor_ne_zero {r : ℕ} (energies : Fin r → ℂ)
    (degeneracies : Fin r → ℕ) (x : ℂ)
    (hx : ∀ a, x ≠ energies a) :
    richardsonEnergyFactor energies degeneracies x ≠ 0 := by
  unfold richardsonEnergyFactor
  apply Finset.prod_ne_zero_iff.mpr
  intro a ha
  exact zpow_ne_zero _ (sub_ne_zero.mpr (hx a))

private lemma richardsonEnergyFactor_differentiable {r : ℕ} (energies : Fin r → ℂ)
    (degeneracies : Fin r → ℕ) (x : ℂ)
    (hx : ∀ a, x ≠ energies a) :
    DifferentiableAt ℂ (fun y : ℂ => richardsonEnergyFactor energies degeneracies y) x := by
  unfold richardsonEnergyFactor
  have hfn :
      (fun y : ℂ => ∏ a : Fin r, (y - energies a) ^ (-(degeneracies a : ℤ))) =
        ∏ a : Fin r, fun y : ℂ => (y - energies a) ^ (-(degeneracies a : ℤ)) := by
    funext y
    simp only [Finset.prod_apply]
  rw [hfn]
  exact DifferentiableAt.finsetProd fun a _ =>
    have hlin : DifferentiableAt ℂ (fun y : ℂ => y - energies a) x := by fun_prop
    have hpow : DifferentiableAt ℂ (fun y : ℂ => y ^ (-(degeneracies a : ℤ)))
        (x - energies a) :=
      differentiableAt_zpow.mpr (Or.inl (sub_ne_zero.mpr (hx a)))
    by simpa only [Function.comp_def] using hpow.comp x hlin

private lemma richardsonEnergyFactor_logDeriv {r : ℕ} (energies : Fin r → ℂ)
    (degeneracies : Fin r → ℕ) (x : ℂ)
    (hx : ∀ a, x ≠ energies a) :
    logDeriv (fun y : ℂ =>
      ∏ a : Fin r, (y - energies a) ^ (-(degeneracies a : ℤ))) x =
        ∑ a : Fin r, ((-(degeneracies a : ℤ) : ℂ) / (x - energies a)) := by
  have hfn :
      (fun y : ℂ => ∏ a : Fin r, (y - energies a) ^ (-(degeneracies a : ℤ))) =
        ∏ a : Fin r, (fun y : ℂ => (y - energies a) ^ (-(degeneracies a : ℤ))) := by
    funext y
    simp only [Finset.prod_apply]
  rw [hfn, logDeriv_prod
    (hf := by
      intro a ha
      exact zpow_ne_zero _ (sub_ne_zero.mpr (hx a)))
    (hd := by
      intro a ha
      have hlin : DifferentiableAt ℂ (fun y : ℂ => y - energies a) x := by fun_prop
      have hpow : DifferentiableAt ℂ (fun y : ℂ => y ^ (-(degeneracies a : ℤ)))
          (x - energies a) :=
        differentiableAt_zpow.mpr (Or.inl (sub_ne_zero.mpr (hx a)))
      simpa only [Function.comp_def] using hpow.comp x hlin)]
  apply Finset.sum_congr rfl
  intro a ha
  exact logDeriv_shift_zpow (energies a) x (-(degeneracies a : ℤ))

private lemma richardsonPairFactor_ne_zero {m : ℕ} (roots : Fin m → ℂ)
    (i : Fin m) (x : ℂ) (hx : ∀ j, j ≠ i → x ≠ roots j) :
    richardsonPairFactor roots i x ≠ 0 := by
  unfold richardsonPairFactor
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  exact pow_ne_zero _ (sub_ne_zero.mpr (hx j (Finset.mem_filter.mp hj).2))

private lemma richardsonPairFactor_differentiable {m : ℕ} (roots : Fin m → ℂ)
    (i : Fin m) (x : ℂ) :
    DifferentiableAt ℂ (fun y : ℂ => richardsonPairFactor roots i y) x := by
  unfold richardsonPairFactor
  have hfn :
      (fun y : ℂ =>
        ∏ j ∈ Finset.univ.filter (fun j : Fin m => j ≠ i), (y - roots j) ^ (2 : ℕ)) =
      ∏ j ∈ Finset.univ.filter (fun j : Fin m => j ≠ i),
        fun y : ℂ => (y - roots j) ^ (2 : ℕ) := by
    funext y
    simp only [Finset.prod_apply]
  rw [hfn]
  exact DifferentiableAt.finsetProd fun j _ =>
    have hlin : DifferentiableAt ℂ (fun y : ℂ => y - roots j) x := by fun_prop
    have hpow : DifferentiableAt ℂ (fun y : ℂ => y ^ (2 : ℕ)) (x - roots j) := by
      fun_prop
    by simpa only [Function.comp_def] using hpow.comp x hlin

private lemma richardsonPairFactor_logDeriv {m : ℕ} (roots : Fin m → ℂ)
    (i : Fin m) (x : ℂ) (hx : ∀ j, j ≠ i → x ≠ roots j) :
    logDeriv (fun y : ℂ =>
      ∏ j ∈ Finset.univ.filter (fun j : Fin m => j ≠ i),
        (y - roots j) ^ (2 : ℕ)) x =
        ∑ j ∈ Finset.univ.filter (fun j : Fin m => j ≠ i),
          (2 : ℂ) / (x - roots j) := by
  have hfn :
      (fun y : ℂ =>
        ∏ j ∈ Finset.univ.filter (fun j : Fin m => j ≠ i), (y - roots j) ^ (2 : ℕ)) =
        ∏ j ∈ Finset.univ.filter (fun j : Fin m => j ≠ i),
          (fun y : ℂ => (y - roots j) ^ (2 : ℕ)) := by
    funext y
    simp only [Finset.prod_apply]
  rw [hfn, logDeriv_prod
    (hf := by
      intro j hj
      exact pow_ne_zero _ (sub_ne_zero.mpr
        (hx j (Finset.mem_filter.mp hj).2)))
    (hd := by
      intro j hj
      have hlin : DifferentiableAt ℂ (fun y : ℂ => y - roots j) x := by fun_prop
      have hpow : DifferentiableAt ℂ (fun y : ℂ => y ^ (2 : ℕ)) (x - roots j) := by
        fun_prop
      simpa only [Function.comp_def] using hpow.comp x hlin)]
  apply Finset.sum_congr rfl
  intro j hj
  have hz2 : (fun y : ℂ => (y - roots j) ^ (2 : ℕ)) =
      (fun y : ℂ => (y - roots j) ^ (2 : ℤ)) := by
    funext y
    norm_cast
  rw [hz2, logDeriv_shift_zpow (roots j) x (2 : ℤ)]
  norm_num

private lemma richardsonExponential_logDeriv (G x : ℂ) :
    logDeriv (fun y : ℂ => Complex.exp ((2 / G) * y)) x = 2 / G := by
  rw [show (fun y : ℂ => Complex.exp ((2 / G) * y)) =
      Complex.exp ∘ (fun y : ℂ => (2 / G) * y) by rfl]
  rw [logDeriv_comp (by fun_prop) (by fun_prop)]
  simp [logDeriv_apply]

private lemma richardsonEquation_scale_identity {m r : ℕ} (G : ℂ)
    (energies : Fin r → ℂ) (degeneracies : Fin r → ℕ)
    (roots : Fin m → ℂ) (i : Fin m) (x : ℂ) :
    2 / G -
        ∑ a : Fin r, ((degeneracies a : ℂ) / (x - energies a)) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin m => j ≠ i),
          (2 : ℂ) / (x - roots j) =
      2 * richardsonBetheResidual G energies degeneracies roots i x := by
  have hEnergy :
      ∑ a : Fin r, ((-(degeneracies a : ℤ) : ℂ) / (x - energies a)) =
        -2 * ∑ a : Fin r, (((degeneracies a : ℂ) / 2) / (x - energies a)) := by
    calc
      ∑ a : Fin r, ((-(degeneracies a : ℤ) : ℂ) / (x - energies a)) =
          ∑ a : Fin r, (-2) * (((degeneracies a : ℂ) / 2) / (x - energies a)) := by
            apply Finset.sum_congr rfl
            intro a ha
            push_cast
            ring
      _ = (-2) * ∑ a : Fin r, (((degeneracies a : ℂ) / 2) / (x - energies a)) :=
            (Finset.mul_sum ..).symm
  have hRoots :
      ∑ j ∈ Finset.univ.filter (fun j : Fin m => j ≠ i),
          (2 : ℂ) / (x - roots j) =
        2 * ∑ j ∈ Finset.univ.filter (fun j : Fin m => j ≠ i),
          1 / (x - roots j) := by
    calc
      ∑ j ∈ Finset.univ.filter (fun j : Fin m => j ≠ i),
          (2 : ℂ) / (x - roots j) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin m => j ≠ i),
          2 * (1 / (x - roots j)) := by
            apply Finset.sum_congr rfl
            intro j hj
            ring
      _ = 2 * ∑ j ∈ Finset.univ.filter (fun j : Fin m => j ≠ i),
          1 / (x - roots j) := (Finset.mul_sum ..).symm
  have hEnergy' :
      -(∑ a : Fin r, ((degeneracies a : ℂ) / (x - energies a))) =
        -2 * ∑ a : Fin r, (((degeneracies a : ℂ) / 2) / (x - energies a)) := by
    calc
      -(∑ a : Fin r, ((degeneracies a : ℂ) / (x - energies a))) =
          ∑ a : Fin r, -((degeneracies a : ℂ) / (x - energies a)) := by
            rw [← Finset.sum_neg_distrib]
      _ = ∑ a : Fin r, ((-(degeneracies a : ℤ) : ℂ) / (x - energies a)) := by
            apply Finset.sum_congr rfl
            intro a ha
            push_cast
            ring
      _ = -2 * ∑ a : Fin r, (((degeneracies a : ℂ) / 2) / (x - energies a)) := hEnergy
  calc
    2 / G -
        ∑ a : Fin r, ((degeneracies a : ℂ) / (x - energies a)) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin m => j ≠ i),
          (2 : ℂ) / (x - roots j)
        = 2 / G + -(∑ a : Fin r,
              ((degeneracies a : ℂ) / (x - energies a))) +
            ∑ j ∈ Finset.univ.filter (fun j : Fin m => j ≠ i),
              (2 : ℂ) / (x - roots j) := by ring
    _ = 2 / G +
          (-2 * ∑ a : Fin r,
            (((degeneracies a : ℂ) / 2) / (x - energies a))) +
          ∑ j ∈ Finset.univ.filter (fun j : Fin m => j ≠ i),
            (2 : ℂ) / (x - roots j) := by rw [hEnergy']
    _ = 2 * richardsonBetheResidual G energies degeneracies roots i x := by
          rw [hRoots]
          unfold richardsonBetheResidual
          ring

/-- The logarithmic derivative of the confluent Richardson master factor is
twice the finite-coupling Bethe residual. Its zero set therefore gives exactly
the displayed Richardson equations on the regular configuration locus. -/
theorem richardsonRootFactor_logDeriv {m r : ℕ} (G : ℂ)
    (energies : Fin r → ℂ) (degeneracies : Fin r → ℕ)
    (roots : Fin m → ℂ) (i : Fin m) (x : ℂ)
    (hEnergy : ∀ a, x ≠ energies a)
    (hRoot : ∀ j, j ≠ i → x ≠ roots j) :
    logDeriv (richardsonRootFactor G energies degeneracies roots i) x =
      2 * richardsonBetheResidual G energies degeneracies roots i x := by
  have hExpNe : Complex.exp ((2 / G) * x) ≠ 0 := Complex.exp_ne_zero _
  have hExpDiff : DifferentiableAt ℂ (fun y : ℂ => Complex.exp ((2 / G) * y)) x := by
    fun_prop
  have hEnergyNe := richardsonEnergyFactor_ne_zero energies degeneracies x hEnergy
  have hEnergyDiff := richardsonEnergyFactor_differentiable energies degeneracies x hEnergy
  have hPairNe := richardsonPairFactor_ne_zero roots i x hRoot
  have hPairDiff := richardsonPairFactor_differentiable roots i x
  let f1 : ℂ → ℂ := fun y => Complex.exp ((2 / G) * y)
  let f2 : ℂ → ℂ := richardsonEnergyFactor energies degeneracies
  let f3 : ℂ → ℂ := richardsonPairFactor roots i
  have hroot : richardsonRootFactor G energies degeneracies roots i = (f1 * f2) * f3 := rfl
  rw [hroot,
      logDeriv_mul (f := f1 * f2) (g := f3) (x := x)
        (hf := mul_ne_zero hExpNe hEnergyNe) (hg := hPairNe)
        (hdf := hExpDiff.mul hEnergyDiff) (hdg := hPairDiff),
      logDeriv_mul (f := f1) (g := f2) (x := x)
        (hf := hExpNe) (hg := hEnergyNe)
        (hdf := hExpDiff) (hdg := hEnergyDiff)]
  dsimp only [f1, f2, f3]
  rw [richardsonExponential_logDeriv,
      show logDeriv (richardsonEnergyFactor energies degeneracies) x =
        logDeriv (fun y : ℂ => ∏ a : Fin r, (y - energies a) ^ (-(degeneracies a : ℤ))) x from rfl,
      richardsonEnergyFactor_logDeriv energies degeneracies x hEnergy,
      show logDeriv (richardsonPairFactor roots i) x =
        logDeriv (fun y : ℂ =>
          ∏ j ∈ Finset.univ.filter (fun j : Fin m => j ≠ i), (y - roots j) ^ (2 : ℕ)) x from rfl,
      richardsonPairFactor_logDeriv roots i x hRoot]
  simpa [sub_eq_add_neg, Finset.sum_neg_distrib, neg_div] using
    richardsonEquation_scale_identity G energies degeneracies roots i x

/-- Stationarity of the master factor is equivalent to the finite-coupling
Richardson equations, provided the spectral parameter avoids shell energies
and the other pair roots. -/
theorem richardsonRootFactor_stationary_iff {m r : ℕ} (G : ℂ)
    (energies : Fin r → ℂ) (degeneracies : Fin r → ℕ)
    (roots : Fin m → ℂ) (i : Fin m) (x : ℂ)
    (hEnergy : ∀ a, x ≠ energies a)
    (hRoot : ∀ j, j ≠ i → x ≠ roots j) :
    logDeriv (richardsonRootFactor G energies degeneracies roots i) x = 0 ↔
      richardsonBetheResidual G energies degeneracies roots i x = 0 := by
  rw [richardsonRootFactor_logDeriv G energies degeneracies roots i x hEnergy hRoot]
  constructor
  · intro h
    exact (mul_eq_zero.mp h).resolve_left (by norm_num : (2 : ℂ) ≠ 0)
  · intro h
    simp [h]

end FiniteCouplingRichardsonRoots

section MajoranaPolynomials

open Polynomial

/-- Maximal spin coupling `J = j₁ + j₂` corresponds to multiplying Majorana polynomials. -/
def majoranaCouplingMax (p₁ p₂ : Polynomial ℂ) : Polynomial ℂ := p₁ * p₂

theorem majoranaCouplingMax_natDegree {p₁ p₂ : Polynomial ℂ}
    (hp₁ : p₁ ≠ 0) (hp₂ : p₂ ≠ 0) :
    (majoranaCouplingMax p₁ p₂).natDegree = p₁.natDegree + p₂.natDegree :=
  Polynomial.natDegree_mul hp₁ hp₂

theorem majoranaCouplingMax_roots {p₁ p₂ : Polynomial ℂ}
    (h : majoranaCouplingMax p₁ p₂ ≠ 0) :
    (majoranaCouplingMax p₁ p₂).roots = p₁.roots + p₂.roots :=
  Polynomial.roots_mul h

/-- Cayley's 1st transvectant (Wronskian) extracting `J = j₁ + j₂ - 1` from two
    Majorana spin polynomials on `ℂℙ¹`. -/
def cayleyFirstTransvectant (p₁ p₂ : Polynomial ℂ) : Polynomial ℂ :=
  Polynomial.derivative p₁ * p₂ - p₁ * Polynomial.derivative p₂

theorem cayleyFirstTransvectant_antisymm (p₁ p₂ : Polynomial ℂ) :
    cayleyFirstTransvectant p₂ p₁ = -cayleyFirstTransvectant p₁ p₂ := by
  unfold cayleyFirstTransvectant
  ring

theorem cayleyFirstTransvectant_self (p : Polynomial ℂ) :
    cayleyFirstTransvectant p p = 0 := by
  unfold cayleyFirstTransvectant
  ring

theorem cayleyFirstTransvectant_mul_left (q p₁ p₂ : Polynomial ℂ) :
    cayleyFirstTransvectant (q * p₁) p₂ =
      q * cayleyFirstTransvectant p₁ p₂ +
        Polynomial.derivative q * (p₁ * p₂) := by
  unfold cayleyFirstTransvectant
  rw [Polynomial.derivative_mul]
  ring

end MajoranaPolynomials

section NonCommWitness

def mat3E01C : Matrix (Fin 3) (Fin 3) ℂ := !![0, 1, 0; 0, 0, 0; 0, 0, 0]
def mat3E10C : Matrix (Fin 3) (Fin 3) ℂ := !![0, 0, 0; 1, 0, 0; 0, 0, 0]

theorem mat3_bracket_noncomm : bracket mat3E01C mat3E10C ≠ 0 := by
  intro h
  have h00 := congr_fun (congr_fun h 0) 0
  simp only [bracket, mat3E01C, mat3E10C, Matrix.sub_apply, Matrix.mul_apply,
    Fin.sum_univ_three, Matrix.zero_apply] at h00
  norm_num at h00

end NonCommWitness

#print axioms partial_fraction_arnold
#print axioms gaudinHamiltonian_commute
#print axioms richardsonHamiltonian_commute
#print axioms majoranaCouplingMax_natDegree
#print axioms majoranaCouplingMax_roots
#print axioms cayleyFirstTransvectant_antisymm
#print axioms cayleyFirstTransvectant_self
#print axioms cayleyFirstTransvectant_mul_left
#print axioms mat3_bracket_noncomm

end InfoGeometry.Canonical.MajoranaGaudinArnoldBridge
