/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Physics.DrazinCyclicModule
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.LocalRing.Defs
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Basic.Complex.Basic

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Physics.SpectralJetScheme

open InfoGeometry.Physics.DrazinCyclicModule
open Matrix Polynomial
open scoped BigOperators Function

section RealJet

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Non-reduced local jet algebra `ℝ[t] / (t^r)` representing the length-`r` fat point. -/
abbrev JetAlgebra (r : ℕ) := Polynomial ℝ ⧸ Ideal.span {(Polynomial.X : Polynomial ℝ) ^ r}

/-- Canonical nilpotent generator `t mod (t^r)` of the local jet algebra `JetAlgebra r`. -/
def jetGenerator (r : ℕ) : JetAlgebra r :=
  Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial ℝ) ^ r}) Polynomial.X

theorem jetGenerator_pow_eq_zero (r : ℕ) : (jetGenerator r) ^ r = 0 := by
  unfold jetGenerator
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Set.mem_singleton _)

theorem jetGenerator_pow_ne_zero (r : ℕ) {m : ℕ} (hm : m < r) : (jetGenerator r) ^ m ≠ 0 := by
  unfold jetGenerator
  rw [← map_pow, ne_eq, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  intro hdvd
  have hne : ((Polynomial.X : Polynomial ℝ) ^ m) ≠ 0 := pow_ne_zero m Polynomial.X_ne_zero
  have hdeg := Polynomial.natDegree_le_of_dvd hdvd hne
  rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X_pow] at hdeg
  exact absurd hdeg (not_le.mpr hm)

private theorem nontrivial_jetAlgebra (r : ℕ) (hr : 0 < r) : Nontrivial (JetAlgebra r) := by
  refine ⟨⟨1, 0, ?_⟩⟩
  change Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial ℝ) ^ r}) 1 ≠ 0
  rw [ne_eq, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  intro hdvd
  have hdeg := Polynomial.natDegree_le_of_dvd hdvd one_ne_zero
  rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_one] at hdeg
  exact absurd hdeg (not_le.mpr hr)

private theorem one_sub_mul_geom_sum {R : Type*} [CommRing R] (x : R) (r : ℕ) :
    (1 - x) * ∑ k ∈ Finset.range r, x ^ k = 1 - x ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

private theorem isUnit_mk_of_coeff_zero_ne_zero (r : ℕ) (p : Polynomial ℝ)
    (hp : p.coeff 0 ≠ 0) :
    IsUnit (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial ℝ) ^ r}) p) := by
  let I : Ideal (Polynomial ℝ) := Ideal.span {(Polynomial.X : Polynomial ℝ) ^ r}
  have hcoeff0 : (p - Polynomial.C (p.coeff 0)).coeff 0 = 0 := by simp
  obtain ⟨s, hs⟩ := Polynomial.X_dvd_iff.mpr hcoeff0
  have hp_eq : p = Polynomial.C (p.coeff 0) + Polynomial.X * s := by
    rw [← hs]
    simp [sub_eq_add_neg]
  let c : ℝ := p.coeff 0
  let u : JetAlgebra r := jetGenerator r * Ideal.Quotient.mk I s
  have hu_pow : u ^ r = 0 := by
    change (jetGenerator r * Ideal.Quotient.mk I s) ^ r = 0
    rw [mul_pow, jetGenerator_pow_eq_zero, zero_mul]
  let cInv : JetAlgebra r := Ideal.Quotient.mk I (Polynomial.C c⁻¹)
  let x : JetAlgebra r := -(cInv * u)
  have hx_pow : x ^ r = 0 := by
    have hx_eq : x = (-1 : JetAlgebra r) * (cInv * u) := by
      dsimp [x]
      ring
    rw [hx_eq, mul_pow, mul_pow, hu_pow, mul_zero, mul_zero]
  let w : JetAlgebra r := cInv * ∑ k ∈ Finset.range r, x ^ k
  have hmk_c : Ideal.Quotient.mk I (Polynomial.C c) * cInv = 1 := by
    rw [← map_mul]
    have hmul : Polynomial.C c * Polynomial.C c⁻¹ = (1 : Polynomial ℝ) := by
      rw [← map_mul, mul_inv_cancel₀ hp, map_one]
    rw [hmul, map_one]
  have hmk_p : Ideal.Quotient.mk I p = Ideal.Quotient.mk I (Polynomial.C c) * (1 - x) := by
    conv_lhs => rw [hp_eq]
    rw [map_add, map_mul]
    change Ideal.Quotient.mk I (Polynomial.C c) + u =
      Ideal.Quotient.mk I (Polynomial.C c) * (1 - -(cInv * u))
    rw [sub_neg_eq_add, mul_add, mul_one, ← mul_assoc, hmk_c, one_mul]
  refine IsUnit.of_mul_eq_one w ?_
  rw [hmk_p]
  dsimp [w]
  calc
    Ideal.Quotient.mk I (Polynomial.C c) * (1 - x) * (cInv * ∑ k ∈ Finset.range r, x ^ k)
      = (Ideal.Quotient.mk I (Polynomial.C c) * cInv) * ((1 - x) * ∑ k ∈ Finset.range r, x ^ k) := by
        ac_rfl
    _ = 1 * (1 - x ^ r) := by rw [hmk_c, one_sub_mul_geom_sum]
    _ = 1 := by rw [hx_pow, sub_zero, one_mul]

/-- When `0 < r`, `JetAlgebra r = ℝ[t] / (t^r)` is a local ring with unique maximal ideal `(t)`. -/
theorem isLocalRing_jetAlgebra (r : ℕ) (hr : 0 < r) : IsLocalRing (JetAlgebra r) := by
  have : Nontrivial (JetAlgebra r) := nontrivial_jetAlgebra r hr
  refine IsLocalRing.of_is_unit_or_is_unit_of_add_one fun {a b} hab => ?_
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective b
  have hmem : p + q - 1 ∈ Ideal.span {(Polynomial.X : Polynomial ℝ) ^ r} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_add, map_one, hab, sub_self]
  rw [Ideal.mem_span_singleton] at hmem
  have hXdvd : Polynomial.X ∣ p + q - 1 :=
    (dvd_pow_self Polynomial.X hr.ne').trans hmem
  have hcoeff : (p + q - 1).coeff 0 = 0 := Polynomial.X_dvd_iff.mp hXdvd
  have hsum : p.coeff 0 + q.coeff 0 = 1 := by
    simp only [Polynomial.coeff_sub, Polynomial.coeff_add, AddMonoidAlgebra.coeff_one_zero] at hcoeff
    exact sub_eq_zero.mp hcoeff
  by_cases hp0 : p.coeff 0 = 0
  · right
    have hq0 : q.coeff 0 ≠ 0 := by
      rw [hp0, zero_add] at hsum
      rw [hsum]
      exact one_ne_zero
    exact isUnit_mk_of_coeff_zero_ne_zero r q hq0
  · left
    exact isUnit_mk_of_coeff_zero_ne_zero r p hp0

/-- Truncated polynomial `∑_{j < r} v_j t^j` attached to a coefficient vector `v : Fin r → ℝ`. -/
def truncPoly (r : ℕ) : (Fin r → ℝ) →ₗ[ℝ] Polynomial ℝ where
  toFun v := ∑ j : Fin r, Polynomial.C (v j) * Polynomial.X ^ (j : ℕ)
  map_add' v w := by
    simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, map_mul, mul_assoc,
      Polynomial.smul_eq_C_mul, Finset.mul_sum]

private theorem truncPoly_coeff (r : ℕ) (v : Fin r → ℝ) (d : ℕ) :
    (truncPoly r v).coeff d = if hd : d < r then v ⟨d, hd⟩ else 0 := by
  have hsum : (truncPoly r v).coeff d =
      ∑ j : Fin r, (Polynomial.C (v j) * Polynomial.X ^ (j : ℕ)).coeff d := by
    unfold truncPoly
    change (Polynomial.lcoeff ℝ d) (∑ j : Fin r, Polynomial.C (v j) * Polynomial.X ^ (j : ℕ)) = _
    rw [map_sum]
    rfl
  rw [hsum]
  simp only [Polynomial.coeff_C_mul_X_pow]
  split_ifs with hd
  · rw [Finset.sum_eq_single (⟨d, hd⟩ : Fin r)]
    · simp
    · intro j _ hj
      have hj_ne : d ≠ (j : ℕ) := fun h => hj (Fin.ext h.symm)
      simp [hj_ne]
    · intro hmem
      exact absurd (Finset.mem_univ (⟨d, hd⟩ : Fin r)) hmem
  · apply Finset.sum_eq_zero
    intro j _
    have hj_ne : d ≠ (j : ℕ) := fun h => hd (h ▸ j.isLt)
    simp [hj_ne]

private theorem truncPoly_natDegree_lt {r : ℕ} (hr : 0 < r) (v : Fin r → ℝ) :
    (truncPoly r v).natDegree < r := by
  by_cases hv : truncPoly r v = 0
  · simp [hv, hr]
  · by_contra hle
    have hge : r ≤ (truncPoly r v).natDegree := Nat.le_of_not_lt hle
    have hzero : (truncPoly r v).coeff (truncPoly r v).natDegree = 0 := by
      rw [truncPoly_coeff]
      simp [Nat.not_lt.mpr hge]
    exact Polynomial.leadingCoeff_ne_zero.mpr hv hzero

/-- Linear isomorphism `JetAlgebra r ≃ₗ[ℝ] (Fin r → ℝ)` extracting coefficients `< r`. -/
def jetAlgebraEquivFin (r : ℕ) : JetAlgebra r ≃ₗ[ℝ] (Fin r → ℝ) where
  toFun x := Quotient.liftOn' x (fun p (j : Fin r) => p.coeff (j : ℕ)) (by
    intro p q hpq
    ext j
    have heq : Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial ℝ) ^ r}) p =
        Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial ℝ) ^ r}) q :=
      Quotient.sound hpq
    have hmem : p - q ∈ Ideal.span {(Polynomial.X : Polynomial ℝ) ^ r} := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, heq, sub_self]
    rw [Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff] at hmem
    have hsub : (p - q).coeff (j : ℕ) = 0 := hmem (j : ℕ) j.isLt
    rw [Polynomial.coeff_sub, sub_eq_zero] at hsub
    exact hsub)
  map_add' x y := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y
    ext j
    change (p + q).coeff (j : ℕ) = p.coeff (j : ℕ) + q.coeff (j : ℕ)
    exact Polynomial.coeff_add p q (j : ℕ)
  map_smul' c x := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hsmul : c • Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial ℝ) ^ r}) p =
        Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial ℝ) ^ r}) (c • p) :=
      (map_smul (Ideal.Quotient.mkₐ ℝ (Ideal.span {(Polynomial.X : Polynomial ℝ) ^ r})) c p).symm
    rw [hsmul]
    ext j
    change (c • p).coeff (j : ℕ) = c * p.coeff (j : ℕ)
    rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
  invFun v := Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial ℝ) ^ r}) (truncPoly r v)
  left_inv x := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial ℝ) ^ r})
        (truncPoly r (fun j : Fin r => p.coeff (j : ℕ))) =
      Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial ℝ) ^ r}) p
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff]
    intro d hd
    rw [Polynomial.coeff_sub, truncPoly_coeff]
    simp [hd]
  right_inv v := by
    ext j
    change (truncPoly r v).coeff (j : ℕ) = v j
    rw [truncPoly_coeff]
    simp [j.isLt]

/-- Truncated Krylov synthesis operator `S(v) = ∑_{j < r} v_j W N^j`. -/
def krylovSynthesis (W N : Matrix ι ι ℝ) (r : ℕ) : (Fin r → ℝ) →ₗ[ℝ] Matrix ι ι ℝ where
  toFun v := ∑ j : Fin r, v j • (W * N ^ (j : ℕ))
  map_add' v w := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, Finset.smul_sum]

theorem krylovSynthesis_eq_polyEval (W N : Matrix ι ι ℝ) (r : ℕ) (v : Fin r → ℝ) :
    krylovSynthesis W N r v = polyEval W N (truncPoly r v) := by
  unfold krylovSynthesis truncPoly
  simp only [LinearMap.coe_mk, AddHom.coe_mk, map_sum, polyEval_C_mul_X_pow]

/-- Every polynomial of degree `< r` is realized by `truncPoly r`. -/
theorem exists_truncPoly_of_natDegree_lt {r : ℕ} (p : Polynomial ℝ) (hp : p.natDegree < r) :
    ∃ v : Fin r → ℝ, truncPoly r v = p := by
  refine ⟨fun j => p.coeff (j : ℕ), ?_⟩
  unfold truncPoly
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [Fin.sum_univ_eq_sum_range (fun k => Polynomial.C (p.coeff k) * Polynomial.X ^ k) r]
  simpa only [Polynomial.C_mul_X_pow_eq_monomial] using (Polynomial.as_sum_range' p r hp).symm

/-- When `W * N^r = 0`, the truncated Krylov synthesis has the exact same range as full polynomial evaluation. -/
theorem range_krylovSynthesis_eq_range_polyEval (W N : Matrix ι ι ℝ) (r : ℕ)
    (hr : 0 < r) (hnil : W * N ^ r = 0) :
    LinearMap.range (krylovSynthesis W N r) = LinearMap.range (polyEval W N) := by
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    exact ⟨truncPoly r v, (krylovSynthesis_eq_polyEval W N r v).symm⟩
  · rintro _ ⟨p, rfl⟩
    have hmonic : (Polynomial.X ^ r : Polynomial ℝ).Monic := Polynomial.monic_X_pow r
    let q := p /ₘ (Polynomial.X ^ r)
    let rem := p %ₘ (Polynomial.X ^ r)
    have hdiv : rem + Polynomial.X ^ r * q = p := Polynomial.modByMonic_add_div p (Polynomial.X ^ r)
    have hdeg_rem : rem.natDegree < r := by
      by_cases hrem : rem = 0
      · simp [hrem, hr]
      · have hlt : rem.degree < (Polynomial.X ^ r : Polynomial ℝ).degree :=
          Polynomial.degree_modByMonic_lt p hmonic
        rw [Polynomial.degree_X_pow] at hlt
        exact (Polynomial.natDegree_lt_iff_degree_lt hrem).mpr hlt
    obtain ⟨v, hv⟩ := exists_truncPoly_of_natDegree_lt rem hdeg_rem
    refine ⟨v, ?_⟩
    rw [krylovSynthesis_eq_polyEval, hv, ← hdiv, map_add]
    have hkill : polyEval W N (Polynomial.X ^ r * q) = 0 := by
      change W * Polynomial.aeval N (Polynomial.X ^ r * q) = 0
      rw [map_mul, map_pow, aeval_X, ← mul_assoc, hnil, zero_mul]
    rw [hkill, add_zero]

/-- **Cyclic Scheme–Synthesis Isomorphism:**
when `W * N^r = 0` (`r > 0`), both the algebraic scheme quotient `ℝ[t] / Ann(W)` and the
coefficient quotient `ℝ^r / ker S` are linearly isomorphic to the realized observable space `im S`. -/
theorem cyclic_scheme_synthesis_iso (W N : Matrix ι ι ℝ) (r : ℕ)
    (hr : 0 < r) (hnil : W * N ^ r = 0) :
    Nonempty ((Polynomial ℝ ⧸ (relAnnihilator W N).restrictScalars ℝ) ≃ₗ[ℝ]
      LinearMap.range (krylovSynthesis W N r)) ∧
    Nonempty (((Fin r → ℝ) ⧸ LinearMap.ker (krylovSynthesis W N r)) ≃ₗ[ℝ]
      LinearMap.range (krylovSynthesis W N r)) := by
  have hrng := range_krylovSynthesis_eq_range_polyEval W N r hr hnil
  refine ⟨⟨(cyclicQuotientEquivRange W N).trans (LinearEquiv.ofEq _ _ hrng.symm)⟩,
          ⟨(krylovSynthesis W N r).quotKerEquivRange⟩⟩

/-- When `krylovSynthesis W N r` is injective (`ker S = ⊥`) and `W * N^r = 0`, the relative
annihilator ideal is precisely `(t^r)`, so `im S ≅ ℝ[t] / (t^r)`. -/
theorem relAnnihilator_eq_span_X_pow_of_injective (W N : Matrix ι ι ℝ) (r : ℕ)
    (hr : 0 < r) (hnil : W * N ^ r = 0)
    (hinj : LinearMap.ker (krylovSynthesis W N r) = ⊥) :
    relAnnihilator W N = Ideal.span {Polynomial.X ^ r} := by
  apply le_antisymm
  · intro p hp
    have hmonic : (Polynomial.X ^ r : Polynomial ℝ).Monic := Polynomial.monic_X_pow r
    let q := p /ₘ (Polynomial.X ^ r)
    let rem := p %ₘ (Polynomial.X ^ r)
    have hdiv : rem + Polynomial.X ^ r * q = p := Polynomial.modByMonic_add_div p (Polynomial.X ^ r)
    have hdeg_rem : rem.natDegree < r := by
      by_cases hrem : rem = 0
      · simp [hrem, hr]
      · have hlt : rem.degree < (Polynomial.X ^ r : Polynomial ℝ).degree :=
          Polynomial.degree_modByMonic_lt p hmonic
        rw [Polynomial.degree_X_pow] at hlt
        exact (Polynomial.natDegree_lt_iff_degree_lt hrem).mpr hlt
    obtain ⟨v, hv⟩ := exists_truncPoly_of_natDegree_lt rem hdeg_rem
    have hkv : krylovSynthesis W N r v = 0 := by
      rw [krylovSynthesis_eq_polyEval, hv]
      have h0 : polyEval W N p = 0 := hp
      rw [← hdiv, map_add] at h0
      have hkill : polyEval W N (Polynomial.X ^ r * q) = 0 := by
        change W * Polynomial.aeval N (Polynomial.X ^ r * q) = 0
        rw [map_mul, map_pow, aeval_X, ← mul_assoc, hnil, zero_mul]
      rw [hkill, add_zero] at h0
      exact h0
    have hv0 : v = 0 := by
      have : v ∈ LinearMap.ker (krylovSynthesis W N r) := hkv
      rwa [hinj, Submodule.mem_bot] at this
    have hrem0 : rem = 0 := by rw [← hv, hv0, map_zero]
    rw [← hdiv, hrem0, zero_add]
    exact Ideal.mul_mem_right q _ (Ideal.subset_span (Set.mem_singleton _))
  · exact span_X_pow_le_relAnnihilator W N r hnil

/-- Minimal annihilating order `r > 0` implies injectivity of `krylovSynthesis W N r`. -/
theorem krylovSynthesis_ker_eq_bot_of_minOrder (W N : Matrix ι ι ℝ) (r : ℕ)
    (hr : 0 < r) (hnil : W * N ^ r = 0) (hmin : ∀ m < r, W * N ^ m ≠ 0) :
    LinearMap.ker (krylovSynthesis W N r) = ⊥ := by
  rw [eq_bot_iff]
  intro v hv
  rw [LinearMap.mem_ker, krylovSynthesis_eq_polyEval] at hv
  rw [Submodule.mem_bot]
  by_contra hv0
  have hpoly0 : truncPoly r v ≠ 0 := by
    intro h0
    apply hv0
    ext j
    have hj := congr_arg (fun p : Polynomial ℝ => p.coeff (j : ℕ)) h0
    rw [truncPoly_coeff] at hj
    simp [j.isLt] at hj
    exact hj
  have hdeg : (truncPoly r v).natDegree < r := truncPoly_natDegree_lt hr v
  exact polyEval_ne_zero_of_natDegree_lt_minOrder W N r hr hnil hmin
    (truncPoly r v) hpoly0 hdeg hv

/-- Algebra isomorphism `(ℝ[t] / Ann(W)) ≃ₐ[ℝ] JetAlgebra r` when `Ann(W) = (t^r)`. -/
def relAnnihilatorAlgEquivJetAlgebra (W N : Matrix ι ι ℝ) (r : ℕ)
    (hann : relAnnihilator W N = Ideal.span {(Polynomial.X : Polynomial ℝ) ^ r}) :
    (Polynomial ℝ ⧸ relAnnihilator W N) ≃ₐ[ℝ] JetAlgebra r :=
  Ideal.quotientEquivAlgOfEq ℝ hann

end RealJet

section ComplexCRT

/-- Distinct linear factors `(t - a)` and `(t - b)` are coprime in `ℂ[t]`. -/
theorem pairwise_isCoprime_linear_sub_C {a b : ℂ} (hab : a ≠ b) :
    IsCoprime (Polynomial.X - Polynomial.C a) (Polynomial.X - Polynomial.C b) := by
  refine ⟨Polynomial.C (b - a)⁻¹, -Polynomial.C (b - a)⁻¹, ?_⟩
  have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  calc
    Polynomial.C (b - a)⁻¹ * (Polynomial.X - Polynomial.C a) +
        (-Polynomial.C (b - a)⁻¹) * (Polynomial.X - Polynomial.C b)
      = Polynomial.C (b - a)⁻¹ *
          ((Polynomial.X - Polynomial.C a) - (Polynomial.X - Polynomial.C b)) := by ring
    _ = Polynomial.C (b - a)⁻¹ * Polynomial.C (b - a) := by
      congr 1
      rw [sub_sub_sub_cancel_left, ← map_sub]
    _ = Polynomial.C ((b - a)⁻¹ * (b - a)) := (map_mul _ _ _).symm
    _ = 1 := by rw [inv_mul_cancel₀ hne, map_one]

theorem pairwise_ideal_coprime_linearPow {ι : Type*} (lam : ι → ℂ)
    (hlam : Function.Injective lam) (r : ι → ℕ) :
    Pairwise (IsCoprime on fun i : ι =>
      Ideal.span {(Polynomial.X - Polynomial.C (lam i)) ^ (r i)}) := by
  intro i j hij
  change IsCoprime (Ideal.span {(Polynomial.X - Polynomial.C (lam i)) ^ (r i)})
    (Ideal.span {(Polynomial.X - Polynomial.C (lam j)) ^ (r j)})
  rw [Ideal.isCoprime_span_singleton_iff]
  exact (pairwise_isCoprime_linear_sub_C (hlam.ne hij)).pow

theorem iInf_linearPow_eq_span_prod {ι : Type*} [Fintype ι] (lam : ι → ℂ)
    (hlam : Function.Injective lam) (r : ι → ℕ) :
    (⨅ i : ι, Ideal.span {(Polynomial.X - Polynomial.C (lam i)) ^ (r i)}) =
      Ideal.span {∏ i : ι, (Polynomial.X - Polynomial.C (lam i)) ^ (r i)} :=
  Ideal.iInf_span_singleton fun _ _ hij =>
    (pairwise_isCoprime_linear_sub_C (hlam.ne hij)).pow

/-- Chinese Remainder Theorem ring isomorphism for spectral jet quotients over `ℂ[t]`. -/
def crtComplexJetRingEquiv {ι : Type*} [Fintype ι] (lam : ι → ℂ)
    (hlam : Function.Injective lam) (r : ι → ℕ) :
    (Polynomial ℂ ⧸ Ideal.span {∏ i : ι, (Polynomial.X - Polynomial.C (lam i)) ^ (r i)}) ≃+*
      (∀ i : ι, Polynomial ℂ ⧸ Ideal.span {(Polynomial.X - Polynomial.C (lam i)) ^ (r i)}) :=
  (Ideal.quotEquivOfEq (iInf_linearPow_eq_span_prod lam hlam r).symm).trans
    (Ideal.quotientInfRingEquivPiQuotient _ (pairwise_ideal_coprime_linearPow lam hlam r))

/-- Chinese Remainder Theorem `ℂ`-algebra isomorphism
`ℂ[t] / (∏_i (t - λ_i)^{r_i}) ≃ₐ[ℂ] ∀ i, ℂ[t] / ((t - λ_i)^{r_i})`. -/
def crtComplexJetAlgEquiv {ι : Type*} [Fintype ι] (lam : ι → ℂ)
    (hlam : Function.Injective lam) (r : ι → ℕ) :
    (Polynomial ℂ ⧸ Ideal.span {∏ i : ι, (Polynomial.X - Polynomial.C (lam i)) ^ (r i)}) ≃ₐ[ℂ]
      (∀ i : ι, Polynomial ℂ ⧸ Ideal.span {(Polynomial.X - Polynomial.C (lam i)) ^ (r i)}) :=
  { crtComplexJetRingEquiv lam hlam r with
    commutes' := fun c => by
      change crtComplexJetRingEquiv lam hlam r (Ideal.Quotient.mk _ (Polynomial.C c)) =
        fun i => Ideal.Quotient.mk _ (Polynomial.C c)
      dsimp [crtComplexJetRingEquiv]
      rfl }

/-- Local shifted Drazin radical `(D - λ I) Q` at prescribed spectral value `λ : ℂ`. -/
def shiftedRadical {n : Type*} [Fintype n] [DecidableEq n]
    (D Q : Matrix n n ℂ) (lam : ℂ) : Matrix n n ℂ :=
  (D - lam • (1 : Matrix n n ℂ)) * Q

theorem shiftedRadical_pow_eq {n : Type*} [Fintype n] [DecidableEq n]
    (D Q : Matrix n n ℂ) (lam : ℂ) {r : ℕ} (hr : 0 < r)
    (hQ : Q * Q = Q) (hDQ : Commute D Q) :
    (shiftedRadical D Q lam) ^ r =
      Polynomial.aeval D ((Polynomial.X - Polynomial.C lam) ^ r) * Q := by
  have hcomm : Commute (D - lam • (1 : Matrix n n ℂ)) Q := by
    change (D - lam • (1 : Matrix n n ℂ)) * Q = Q * (D - lam • (1 : Matrix n n ℂ))
    rw [sub_mul, mul_sub, hDQ.eq, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one]
  have hpow : ∀ m : ℕ, 0 < m →
      (shiftedRadical D Q lam) ^ m = (D - lam • (1 : Matrix n n ℂ)) ^ m * Q := by
    intro m hm
    induction m with
    | zero => exact absurd hm (Nat.lt_irrefl 0)
    | succ m ih =>
      cases m with
      | zero => simp [shiftedRadical]
      | succ m =>
        rw [pow_succ, ih (Nat.succ_pos m)]
        change ((D - lam • (1 : Matrix n n ℂ)) ^ (m + 1) * Q) *
            ((D - lam • (1 : Matrix n n ℂ)) * Q) =
          (D - lam • (1 : Matrix n n ℂ)) ^ (m + 2) * Q
        calc
          ((D - lam • (1 : Matrix n n ℂ)) ^ (m + 1) * Q) *
              ((D - lam • (1 : Matrix n n ℂ)) * Q)
            = (D - lam • (1 : Matrix n n ℂ)) ^ (m + 1) *
                (Q * (D - lam • (1 : Matrix n n ℂ))) * Q := by
              simp only [Matrix.mul_assoc]
          _ = (D - lam • (1 : Matrix n n ℂ)) ^ (m + 1) *
                ((D - lam • (1 : Matrix n n ℂ)) * Q) * Q := by
              rw [hcomm.eq]
          _ = (D - lam • (1 : Matrix n n ℂ)) ^ (m + 2) * (Q * Q) := by
              have hp2 : (D - lam • (1 : Matrix n n ℂ)) ^ (m + 1) * (D - lam • (1 : Matrix n n ℂ)) =
                  (D - lam • (1 : Matrix n n ℂ)) ^ (m + 2) := (pow_succ _ (m + 1)).symm
              rw [← hp2]
              simp only [Matrix.mul_assoc]
          _ = (D - lam • (1 : Matrix n n ℂ)) ^ (m + 2) * Q := by rw [hQ]
  rw [hpow r hr, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
    Algebra.algebraMap_eq_smul_one]

/-- Ideal nilpotency bridge for the shifted radical `((D - λ I) Q)^r = 0`:
every polynomial in `Ideal.span {(X - C λ)^r}` annihilates `W * Q` under `aeval D`. -/
theorem shiftedRadical_nilpotent_ideal_mem {n : Type*} [Fintype n] [DecidableEq n]
    (W D Q : Matrix n n ℂ) (lam : ℂ) {r : ℕ} (hr : 0 < r)
    (hQ : Q * Q = Q) (hDQ : Commute D Q)
    (hnil : (shiftedRadical D Q lam) ^ r = 0)
    {p : Polynomial ℂ} (hp : p ∈ Ideal.span {(Polynomial.X - Polynomial.C lam) ^ r}) :
    (W * Q) * Polynomial.aeval D p = 0 := by
  rw [Ideal.mem_span_singleton] at hp
  obtain ⟨q, rfl⟩ := hp
  have hQ_aeval : Q * Polynomial.aeval D ((Polynomial.X - Polynomial.C lam) ^ r) = 0 := by
    have hcomm : Commute Q (Polynomial.aeval D ((Polynomial.X - Polynomial.C lam) ^ r)) := by
      rw [map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
      have h1 : Commute Q (D - lam • (1 : Matrix n n ℂ)) := by
        change Q * (D - lam • (1 : Matrix n n ℂ)) = (D - lam • (1 : Matrix n n ℂ)) * Q
        rw [mul_sub, sub_mul, hDQ.eq, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul]
      exact h1.pow_right r
    rw [hcomm.eq, ← shiftedRadical_pow_eq D Q lam hr hQ hDQ, hnil]
  rw [map_mul, ← Matrix.mul_assoc, Matrix.mul_assoc W Q _, hQ_aeval, mul_zero, zero_mul]

/-- Closed `2 × 2` complex matrix non-commutativity witness (Trap T16 compliance). -/
theorem complex_matrix_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A := by
  refine ⟨!![0, 1; 0, 0], !![0, 0; 1, 0], ?_⟩
  intro h
  have h00 := congr_fun (congr_fun h 0) 0
  simp [Matrix.mul_apply] at h00

end ComplexCRT

end InfoGeometry.Physics.SpectralJetScheme
