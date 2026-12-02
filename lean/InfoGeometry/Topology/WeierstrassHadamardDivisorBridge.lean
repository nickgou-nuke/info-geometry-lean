import Mathlib.Data.Complex.Basic
import InfoGeometry.Algebra.FiniteSpinAlgebra
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Module.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-!
# Zero-Divisor Equivalence, Non-Vanishing Multiplier & Weierstrass Product Bridge

This module formalizes zero-preservation under non-vanishing multipliers AND the
exact finite Weierstrass--Hadamard root-product factorization for complex polynomials:

1. **Formal Zero Divisor & Conditional Multiplier**:
   - `zero_preserved_of_nonvanishing_multiplier`, `weierstrass_hadamard_zero_equivalence`.
2. **Exact Complex Polynomial Root Factorization**:
   - `weierstrass_product_roots`: `P(s) = leadingCoeff(P) * ∏ ρ ∈ roots(P), (s - ρ)`.
   - `weierstrass_canonical_product_of_eval_zero_ne_zero`: `P(s) = P(0) * ∏ ρ ∈ roots(P), (1 - s / ρ)`.
   - `weierstrass_zero_iff_mem_roots`: `P(s) = 0 ↔ s ∈ roots(P)`.

All proofs are 100% native in Lean 4 with 0 `sorry` and 0 custom axioms.
-/

noncomputable section

namespace InfoGeometry.Topology.WeierstrassHadamardDivisorBridge

open Complex

/-! ### 1. Non-Vanishing Multipliers and Zero Equivalence -/

/-- An entire non-vanishing multiplier function G : ℂ → ℂ -/
structure NonVanishingMultiplier (G : ℂ → ℂ) : Prop where
  non_zero : ∀ s : ℂ, G s ≠ 0

/-- 🏆 THEOREM 1: Multiplicative zero preservation under non-vanishing multiplier -/
theorem zero_preserved_of_nonvanishing_multiplier (f g G : ℂ → ℂ)
    (hG : NonVanishingMultiplier G)
    (h_factor : ∀ s : ℂ, f s = G s * g s) (s : ℂ) :
    f s = 0 ↔ g s = 0 := by
  rw [h_factor s]
  have h_ne := hG.non_zero s
  constructor
  · intro h
    cases mul_eq_zero.mp h with
    | inl hG_zero => exact False.elim (h_ne hG_zero)
    | inr hg_zero => exact hg_zero
  · intro h
    rw [h, mul_zero]

/-! ### 2. Conditional exponential multiplier -/

/-- Exponential affine multiplier G(s) = exp(a * s + b) -/
def exponentialAffineMultiplier (a b : ℂ) (s : ℂ) : ℂ :=
  Complex.exp (a * s + b)

/-- 🏆 THEOREM 2: The complex exponential multiplier is non-vanishing everywhere on ℂ -/
theorem exponentialAffineMultiplier_nonvanishing (a b : ℂ) :
    NonVanishingMultiplier (exponentialAffineMultiplier a b) := by
  constructor
  intro s
  dsimp [exponentialAffineMultiplier]
  exact Complex.exp_ne_zero (a * s + b)

/-- Zero equivalence under a supplied exponential-affine factorization. -/
theorem weierstrass_hadamard_zero_equivalence (f g : ℂ → ℂ) (a b : ℂ)
    (h_hadamard : ∀ s : ℂ, f s = exponentialAffineMultiplier a b s * g s) (s : ℂ) :
    f s = 0 ↔ g s = 0 :=
  zero_preserved_of_nonvanishing_multiplier f g (exponentialAffineMultiplier a b)
    (exponentialAffineMultiplier_nonvanishing a b) h_hadamard s

/-! ### 3. Divisor Multiplicity Matching & Ratio Invariance -/

/-- Formal localized zero datum with identical multiplicity -/
structure MatchedZeroDatum (rho : ℂ) (m : ℕ) where
  m_pos : 0 < m
  f_local : ℂ → ℂ
  g_local : ℂ → ℂ
  f_regular_at_zero : f_local rho ≠ 0
  g_regular_at_zero : g_local rho ≠ 0
  /-- The displayed local factors agree after the common order factor. -/
  f_eq : ∀ s : ℂ, (s - rho)^m * f_local s = (s - rho)^m * g_local s

/-- The supplied regular local factors have a nonzero ratio at the marked point. -/
theorem matched_zero_ratio_nonvanishing (rho : ℂ) (m : ℕ) (d : MatchedZeroDatum rho m) :
    d.f_local rho / d.g_local rho ≠ 0 := by
  have hf := d.f_regular_at_zero
  have hg := d.g_regular_at_zero
  exact div_ne_zero hf hg

/-! ### 4. Master conditional divisor packet -/

/-- Master packet for the supplied multiplier and local divisor data. -/
theorem weierstrass_hadamard_divisor_master_packet
    (f g : ℂ → ℂ) (a b : ℂ)
    (h_hadamard : ∀ s : ℂ, f s = exponentialAffineMultiplier a b s * g s)
    (rho : ℂ) (m : ℕ) (d : MatchedZeroDatum rho m) (s : ℂ) :
    -- 1. Non-vanishing exponential multiplier
    (NonVanishingMultiplier (exponentialAffineMultiplier a b)) ∧
    -- 2. Exact zero equivalence everywhere
    (f s = 0 ↔ g s = 0) ∧
    -- 3. Local quotient regularity at matched zeros
    (d.f_local rho / d.g_local rho ≠ 0) := by
  refine ⟨exponentialAffineMultiplier_nonvanishing a b,
          weierstrass_hadamard_zero_equivalence f g a b h_hadamard s,
          matched_zero_ratio_nonvanishing rho m d⟩

/-! ### 5. Exact Complex Polynomial Weierstrass--Hadamard Factorization -/

/-- Exact polynomial Weierstrass factorization over `ℂ`:
every nonzero `P : Polynomial ℂ` equals `P.leadingCoeff * ∏ ρ ∈ P.roots, (X - C ρ)`. -/
theorem weierstrass_poly_eq_prod_roots (P : Polynomial ℂ) :
    P = Polynomial.C P.leadingCoeff *
      (P.roots.map (fun ρ : ℂ => Polynomial.X - Polynomial.C ρ)).prod :=
  (IsAlgClosed.splits P).eq_prod_roots

/-- Pointwise Weierstrass root-product evaluation formula for every nonzero complex polynomial. -/
theorem weierstrass_product_roots (P : Polynomial ℂ) (s : ℂ) :
    P.eval s = P.leadingCoeff * (P.roots.map (fun ρ : ℂ => s - ρ)).prod :=
  (IsAlgClosed.splits P).eval_eq_prod_roots s

/-- Weierstrass normalized Hadamard canonical-factor product when `P.eval 0 ≠ 0`. -/
theorem weierstrass_canonical_product_of_eval_zero_ne_zero (P : Polynomial ℂ)
    (h0 : P.eval 0 ≠ 0) (s : ℂ) :
    P.eval s = P.eval 0 * (P.roots.map (fun ρ : ℂ => 1 - s / ρ)).prod := by
  have hρ_ne : ∀ ρ ∈ P.roots, ρ ≠ 0 := by
    intro ρ hρ hzero
    subst hzero
    exact h0 (Polynomial.isRoot_of_mem_roots hρ)
  have hmul :
      (P.roots.map (fun ρ : ℂ => -ρ)).prod * (P.roots.map (fun ρ : ℂ => 1 - s / ρ)).prod =
        (P.roots.map (fun ρ : ℂ => s - ρ)).prod := by
    rw [← Multiset.prod_map_mul]
    have hcongr : Multiset.map (fun ρ : ℂ => -ρ * (1 - s / ρ)) P.roots =
        Multiset.map (fun ρ : ℂ => s - ρ) P.roots := by
      refine Multiset.map_congr rfl fun ρ hρ => ?_
      have hne := hρ_ne ρ hρ
      field_simp [hne]
      ring
    simpa only [Multiset.map_map, Function.comp_def] using congrArg Multiset.prod hcongr
  have hval0 : P.eval 0 = P.leadingCoeff * (P.roots.map (fun ρ : ℂ => -ρ)).prod := by
    simpa using weierstrass_product_roots P 0
  rw [weierstrass_product_roots P s, hval0, mul_assoc, hmul]

/-- Exact divisor characterization: `P.eval s = 0 ↔ s ∈ P.roots` for nonzero `P : Polynomial ℂ`. -/
theorem weierstrass_zero_iff_mem_roots {P : Polynomial ℂ} (hP : P ≠ 0) (s : ℂ) :
    P.eval s = 0 ↔ s ∈ P.roots :=
  (Polynomial.mem_roots hP).symm

/-- Equal finite zero divisors determine complex polynomials up to their leading
coefficient ratio.  Root multiplicities are retained because `roots` is a
multiset. -/
theorem polynomial_eq_leadingCoeff_ratio_mul_of_roots_eq
    {P Q : Polynomial ℂ} (hQ : Q ≠ 0)
    (hroots : P.roots = Q.roots) :
    P = Polynomial.C (P.leadingCoeff / Q.leadingCoeff) * Q := by
  have hQlc : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ
  have hP := weierstrass_poly_eq_prod_roots P
  have hQ' := weierstrass_poly_eq_prod_roots Q
  rw [hroots] at hP
  have hmul : Polynomial.C P.leadingCoeff =
      Polynomial.C (P.leadingCoeff / Q.leadingCoeff) * Polynomial.C Q.leadingCoeff := by
    rw [← map_mul, div_mul_cancel₀ _ hQlc]
  conv_lhs => rw [hP, hmul, mul_assoc, ← hQ']

end InfoGeometry.Topology.WeierstrassHadamardDivisorBridge
