import Mathlib.Data.Nat.Factorization.Basic
import InfoGeometry.Algebra.FiniteSpinAlgebra
import Mathlib.Data.PNat.Basic
import InfoGeometry.Arithmetic.BostConnesSystem
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# Primon gas partition functions, Euler products, and Bost--Connes shift isometries

This file connects the squarefree primon index set `IsSquarefree` to:
* the bosonic primon gas partition function `ζ(s)` and its infinite Euler product
  for `1 < s.re` (`bosonicPrimon_eulerProduct_hasProd`, `bosonicPrimon_eulerProduct_tendsto`),
* infinite Boson × Möbius cancellation `ζ(s) * L(μ, s) = 1`,
* the fermionic (squarefree) primon partition function `ζ(s) / ζ(2s)` and its Euler product,
* the exact abscissa/phase-transition boundary at `Re(s) = 1`, and
* concrete multiplicative Bost--Connes / Cuntz-type shift isometries `S_m^* S_m = 1` on `ℕ+ → ℂ`.
-/

namespace InfoGeometry.Arithmetic.PrimonGasPartition

open BostConnesSystem

/- ## The Counting Functions -/

/-- Test if n is squarefree (no prime factor appears more than once). -/
def IsSquarefree (n : ℕ+) : Prop :=
  ∀ p : ℕ, Nat.Prime p → p^2 ∣ (n.val : ℕ) → False

/-- The set of squarefree positive integers. -/
def squarefreeSet : Set ℕ+ :=
  { n | IsSquarefree n }

/-
No bijection with an infinite Cantor boundary is constructed in this file.
-/

/- No partition functions or Euler products are defined or proved here.
-/

/- ## The Exact Cancellation — Bosonic × Möbius = 1 -/

/-
No arithmetic supersymmetry or zeta inverse theorem is proved here.
-/

/- ## Group-theoretic claims -/

/-
No idele-class, Cuntz-crossed-product, or KMS theorem is proved here.
-/

/- ## The Trifactor Geometry — Bosons × Fermions × Sign -/

/-
No trifactor, Hodge-decomposition, Pauli-exclusion, or Bost--Connes semigroup
identification is proved here.
-/

/-! ## Finite Euler-factor cancellation

The following theorem is the native finite mathlib core of the transferred
"bosonic × Möbius factor = 1" idea.  It is deliberately finite: no infinite
Euler product, zeta identity, Fock-space trace, or analytic continuation is
claimed here.
-/

open scoped BigOperators

section FiniteEulerProduct

variable {ι : Type*}

/-- Finite product of inverse local bosonic factors over an index set. -/
noncomputable def finiteBosonicEulerFactor (S : Finset ι) (w : ι → ℂ) : ℂ :=
  ∏ p ∈ S, (1 - w p)⁻¹

/-- Finite product of local Möbius-style complementary factors over an index set. -/
noncomputable def finiteMobiusEulerFactor (S : Finset ι) (w : ι → ℂ) : ℂ :=
  ∏ p ∈ S, (1 - w p)

/--
Finite cancellation of reciprocal Euler factors.

If every local factor `1 - w p` is nonzero on the finite set `S`, then the
finite bosonic inverse product times the finite Möbius-style product is `1`.
This is the theorem-safe finite algebraic core of the transferred partition
factor idea.
-/
theorem finiteBosonicEulerFactor_mul_finiteMobiusEulerFactor
    (S : Finset ι) (w : ι → ℂ)
    (hw : ∀ p ∈ S, 1 - w p ≠ 0) :
    finiteBosonicEulerFactor S w * finiteMobiusEulerFactor S w = 1 := by
  classical
  unfold finiteBosonicEulerFactor finiteMobiusEulerFactor
  rw [← Finset.prod_mul_distrib]
  trans ∏ p ∈ S, (1 : ℂ)
  · apply Finset.prod_congr rfl
    intro p hp
    exact inv_mul_cancel₀ (hw p hp)
  · simp

/-- Finite product of local squarefree/fermionic plus factors over an index set. -/
noncomputable def finiteFermionicEulerFactor (S : Finset ι) (w : ι → ℂ) : ℂ :=
  ∏ p ∈ S, (1 + w p)

/-- Finite product of inverse local Liouville-style plus factors over an index set. -/
noncomputable def finiteLiouvilleComplementFactor (S : Finset ι) (w : ι → ℂ) : ℂ :=
  ∏ p ∈ S, (1 + w p)⁻¹

/--
Finite cancellation of squarefree/fermionic plus factors with their reciprocal
Liouville-style complements.

This is a second finite theorem-safe product identity from the transferred
trifactor partition-language: it is only a finite product calculation.
-/
theorem finiteFermionicEulerFactor_mul_finiteLiouvilleComplementFactor
    (S : Finset ι) (w : ι → ℂ)
    (hw : ∀ p ∈ S, 1 + w p ≠ 0) :
    finiteFermionicEulerFactor S w * finiteLiouvilleComplementFactor S w = 1 := by
  classical
  unfold finiteFermionicEulerFactor finiteLiouvilleComplementFactor
  rw [← Finset.prod_mul_distrib]
  trans ∏ p ∈ S, (1 : ℂ)
  · apply Finset.prod_congr rfl
    intro p hp
    exact mul_inv_cancel₀ (hw p hp)
  · simp

/-- Empty finite bosonic/Möbius product readout. -/
theorem finiteBosonicMobiusEulerFactor_empty (w : ι → ℂ) :
    finiteBosonicEulerFactor (∅ : Finset ι) w = 1 ∧
      finiteMobiusEulerFactor (∅ : Finset ι) w = 1 := by
  simp [finiteBosonicEulerFactor, finiteMobiusEulerFactor]

/-- Empty finite fermionic/Liouville-complement product readout. -/
theorem finiteFermionicLiouvilleEulerFactor_empty (w : ι → ℂ) :
    finiteFermionicEulerFactor (∅ : Finset ι) w = 1 ∧
      finiteLiouvilleComplementFactor (∅ : Finset ι) w = 1 := by
  simp [finiteFermionicEulerFactor, finiteLiouvilleComplementFactor]

end FiniteEulerProduct

/-! ## Infinite Euler products, boson/fermion cancellation, phase transition, and Cuntz shifts -/

open scoped LSeries.notation

/-- Compatibility between `PrimonGasPartition.IsSquarefree` and Mathlib's `Squarefree`. -/
theorem isSquarefree_iff_nat (n : ℕ+) : IsSquarefree n ↔ Squarefree (n : ℕ) := by
  rw [Nat.squarefree_iff_prime_squarefree]
  constructor
  · intro h p hp hpp
    exact h p hp (by simpa [sq] using hpp)
  · intro h p hp hp2
    exact h p hp (by simpa [sq] using hp2)

/-- Bosonic primon gas partition function `Z_B(s) = ζ(s)`. -/
noncomputable def bosonicPrimonPartition (s : ℂ) : ℂ := riemannZeta s

/-- Fermionic (squarefree) primon gas partition function `Z_F(s) = ζ(s) / ζ(2s)`. -/
noncomputable def fermionicPrimonPartition (s : ℂ) : ℂ :=
  riemannZeta s / riemannZeta (2 * s)

theorem bosonicPrimon_eulerProduct_hasProd {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes => (1 - (p : ℂ) ^ (-s))⁻¹)
      (bosonicPrimonPartition s) :=
  riemannZeta_eulerProduct_hasProd hs

theorem bosonicPrimon_eulerProduct_tprod {s : ℂ} (hs : 1 < s.re) :
    ∏' p : Nat.Primes, (1 - (p : ℂ) ^ (-s))⁻¹ = bosonicPrimonPartition s :=
  riemannZeta_eulerProduct_tprod hs

/-- Convergence of the finite bosonic Euler factors `finiteBosonicEulerFactor`
to `Z_B(s) = ζ(s)` for `1 < s.re`. -/
theorem bosonicPrimon_eulerProduct_tendsto {s : ℂ} (hs : 1 < s.re) :
    Filter.Tendsto
      (fun n : ℕ => finiteBosonicEulerFactor (Nat.primesBelow n) (fun p => (p : ℂ) ^ (-s)))
      Filter.atTop (nhds (bosonicPrimonPartition s)) := by
  simpa [finiteBosonicEulerFactor, bosonicPrimonPartition] using riemannZeta_eulerProduct hs

/-- Infinite Boson × Möbius cancellation law: `ζ(s) * L(μ, s) = 1` for `1 < s.re`. -/
theorem bosonicPrimon_mul_moebius_LSeries {s : ℂ} (hs : 1 < s.re) :
    bosonicPrimonPartition s *
      LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) s = 1 := by
  have hz : LSeries (fun n => (ArithmeticFunction.zeta n : ℂ)) s = riemannZeta s := by
    simpa using ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs
  have hmul : LSeries (fun n => (ArithmeticFunction.zeta n : ℂ)) s *
      LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) s = 1 := by
    simpa [ArithmeticFunction.intCoe_apply] using
      ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius hs
  rw [bosonicPrimonPartition, ← hz]
  exact hmul

/-- Convergence of the finite fermionic `(1 + p⁻ˢ)` Euler factors to `Z_F(s) = ζ(s) / ζ(2s)`. -/
theorem fermionicPrimon_eulerProduct_tendsto {s : ℂ} (hs : 1 < s.re) :
    Filter.Tendsto
      (fun n : ℕ => finiteFermionicEulerFactor (Nat.primesBelow n) (fun p => (p : ℂ) ^ (-s)))
      Filter.atTop (nhds (fermionicPrimonPartition s)) := by
  have h2s : 1 < (2 * s).re := by
    simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
    linarith
  have h1 : Filter.Tendsto
      (fun n : ℕ => ∏ p ∈ Nat.primesBelow n, (1 - (p : ℂ) ^ (-s))⁻¹)
      Filter.atTop (nhds (riemannZeta s)) :=
    riemannZeta_eulerProduct hs
  have h2 : Filter.Tendsto
      (fun n : ℕ => ∏ p ∈ Nat.primesBelow n, (1 - (p : ℂ) ^ (-(2 * s)))⁻¹)
      Filter.atTop (nhds (riemannZeta (2 * s))) :=
    riemannZeta_eulerProduct h2s
  have hdiv : Filter.Tendsto
      (fun n : ℕ =>
        (∏ p ∈ Nat.primesBelow n, (1 - (p : ℂ) ^ (-s))⁻¹) /
          (∏ p ∈ Nat.primesBelow n, (1 - (p : ℂ) ^ (-(2 * s)))⁻¹))
      Filter.atTop (nhds (fermionicPrimonPartition s)) :=
    h1.div h2 (riemannZeta_ne_zero_of_one_lt_re h2s)
  refine hdiv.congr (fun n => ?_)
  unfold finiteFermionicEulerFactor
  rw [div_eq_mul_inv, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp_prime : Nat.Prime p := (Nat.mem_primesBelow.mp hp).2
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.one_lt
  have hnorm_lt : ‖(p : ℂ) ^ (-s)‖ < 1 := by
    rw [Complex.norm_natCast_cpow_of_pos hp_prime.pos, Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg hp_gt1 (by linarith)
  have hne : 1 - (p : ℂ) ^ (-s) ≠ 0 := by
    intro hzero
    have heq : (p : ℂ) ^ (-s) = 1 := (sub_eq_zero.mp hzero).symm
    rw [heq, norm_one] at hnorm_lt
    exact lt_irrefl 1 hnorm_lt
  have hsq : (p : ℂ) ^ (-(2 * s)) = ((p : ℂ) ^ (-s)) ^ 2 := by
    rw [show -(2 * s) = (-s) + (-s) by ring,
      Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hp_prime.ne_zero), ← sq]
  rw [inv_inv, hsq]
  have hdiff : 1 - ((p : ℂ) ^ (-s)) ^ 2 = (1 - (p : ℂ) ^ (-s)) * (1 + (p : ℂ) ^ (-s)) := by ring
  rw [hdiff]
  field_simp [hne]

/-- Exact convergence abscissa characterization for the alternating Möbius Dirichlet series. -/
theorem primon_abscissa_convergence_iff {s : ℂ} :
    LSeriesSummable (fun n => (ArithmeticFunction.moebius n : ℂ)) s ↔ 1 < s.re := by
  simpa [ArithmeticFunction.intCoe_apply] using
    (ArithmeticFunction.LSeriesSummable_moebius_iff (s := s))

/-- Phase transition boundary: Möbius/primon cancellation fails to be absolutely summable at `s = 1`. -/
theorem primon_phase_transition_boundary_divergence :
    ¬ LSeriesSummable (fun n => (ArithmeticFunction.moebius n : ℂ)) 1 := by
  simpa [ArithmeticFunction.intCoe_apply] using ArithmeticFunction.not_LSeriesSummable_moebius_at_one

/-- Concrete multiplicative Bost--Connes / Cuntz-type shift `S_m` on `ℕ+ → ℂ`. -/
def primonShift (m : ℕ+) (f : ℕ+ → ℂ) (k : ℕ+) : ℂ :=
  if h : (m : ℕ) ∣ (k : ℕ) then
    f ⟨(k : ℕ) / (m : ℕ), Nat.div_pos (Nat.le_of_dvd k.pos h) m.pos⟩
  else 0

/-- Adjoint shift `S_m^*` on `ℕ+ → ℂ`. -/
def primonShiftAdj (m : ℕ+) (f : ℕ+ → ℂ) (k : ℕ+) : ℂ :=
  f (m * k)

theorem primonShift_one (f : ℕ+ → ℂ) : primonShift 1 f = f := by
  funext k
  unfold primonShift
  rw [dif_pos (by simp)]
  refine congrArg f (PNat.eq ?_)
  exact Nat.div_one k

theorem primonShift_mul (m n : ℕ+) (f : ℕ+ → ℂ) :
    primonShift (m * n) f = primonShift m (primonShift n f) := by
  funext k
  by_cases hm : (m : ℕ) ∣ (k : ℕ)
  · obtain ⟨q, hq⟩ := hm
    have hm' : (m : ℕ) ∣ (k : ℕ) := ⟨q, hq⟩
    by_cases hn : (n : ℕ) ∣ q
    · have hmn : ((m * n : ℕ+) : ℕ) ∣ (k : ℕ) := by
        rcases hn with ⟨r, hr⟩
        refine ⟨r, ?_⟩
        calc (k : ℕ) = (m : ℕ) * q := hq
          _ = (m : ℕ) * ((n : ℕ) * r) := by rw [hr]
          _ = ((m * n : ℕ+) : ℕ) * r := by simp [mul_assoc]
      have hdiv_m : (k : ℕ) / (m : ℕ) = q := by
        rw [hq, Nat.mul_div_right _ m.pos]
      have hdiv_mn : (k : ℕ) / ((m * n : ℕ+) : ℕ) = q / (n : ℕ) := by
        simp [PNat.mul_coe, hq, Nat.mul_div_mul_left _ _ m.pos]
      have hnq : (n : ℕ) ∣ (k : ℕ) / (m : ℕ) := by simpa [hdiv_m] using hn
      simp only [primonShift, hmn, hm', PNat.mk_coe, hnq, ↓reduceDIte]
      refine congrArg f (PNat.eq ?_)
      change (k : ℕ) / ((m * n : ℕ+) : ℕ) = ((k : ℕ) / (m : ℕ)) / (n : ℕ)
      rw [hdiv_mn, hdiv_m]
    · have hmn : ¬ ((m * n : ℕ+) : ℕ) ∣ (k : ℕ) := by
        intro hdiv
        apply hn
        rcases hdiv with ⟨r, hr⟩
        refine ⟨r, ?_⟩
        have hmul : (m : ℕ) * q = (m : ℕ) * ((n : ℕ) * r) := by
          calc (m : ℕ) * q = (k : ℕ) := hq.symm
            _ = ((m * n : ℕ+) : ℕ) * r := hr
            _ = (m : ℕ) * ((n : ℕ) * r) := by simp [mul_assoc]
        exact mul_left_cancel₀ m.pos.ne' hmul
      have hdiv_m : (k : ℕ) / (m : ℕ) = q := by
        rw [hq, Nat.mul_div_right _ m.pos]
      have hnq : ¬ (n : ℕ) ∣ (k : ℕ) / (m : ℕ) := by simpa [hdiv_m] using hn
      simp only [primonShift, hmn, hm', PNat.mk_coe, hnq, ↓reduceDIte]
  · have hmn : ¬ ((m * n : ℕ+) : ℕ) ∣ (k : ℕ) := by
      intro hdiv
      apply hm
      exact dvd_trans (by simp [PNat.mul_coe]) hdiv
    simp only [primonShift, dif_neg hm, dif_neg hmn]

/-- Exact Cuntz-type isometry relation `S_m^* S_m = I` on `ℕ+ → ℂ`. -/
theorem primonShiftAdj_comp_primonShift (m : ℕ+) (f : ℕ+ → ℂ) :
    primonShiftAdj m (primonShift m f) = f := by
  funext k
  have hdiv : (m : ℕ) ∣ ((m * k : ℕ+) : ℕ) := by simp [PNat.mul_coe]
  simp only [primonShiftAdj, primonShift, dif_pos hdiv]
  refine congrArg f (PNat.eq ?_)
  simp [PNat.mul_coe, Nat.mul_div_right _ m.pos]

end InfoGeometry.Arithmetic.PrimonGasPartition
