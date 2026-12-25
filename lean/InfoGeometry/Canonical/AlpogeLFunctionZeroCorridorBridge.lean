/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.ActualEntireRiemannXiZeroFreeLocus
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.NumberTheory.NumberField.DedekindZeta

/-!
# Alpöge L-Function Zeros (ERH / Dedekind Quotient) ↔ `ActualEntireRiemannXiZeroFreeLocus` Bridge

Bridges the Extended Riemann Hypothesis statement format from
`AndrewVSutherland/alpoge-anon-claude` (`statements/ExtendedRiemannHypothesis.lean`,
adapted to Mathlib `v4.36.0`) into our `InfoGeometry.Canonical.ActualEntireRiemannXiZeroFreeLocus`
and `actualEntireCenteredXiZeroFreeLocus` corridor:

1. `ERHStatement`: exact formalization of entire continuation `(s - 1) * dedekindZeta F s` with
   right-half-plane zeros restricted to `s.re = 1 / 2`.
2. `erh_iff_offCritical_ne_zero`: exact contrapositive equivalence between critical-line zeros
   and off-critical nonvanishing.
3. `erh_dedekind_quotient_critical_line` and `erh_dedekind_quotient_zero_iff`: Artin/Dedekind
   quotient factorizations `Z_K = Q * Z_F` inherit the critical-line zero locus cleanly.
4. `erh_implies_rational_zeta_critical_line` & `entireRiemannXi_erh_iff_centered_imag`:
   specializes `ERHStatement` to `F = ℚ` and connects critical-strip zeros of `entireRiemannXi`
   to the purely imaginary axis `z.re = 0` of `actualEntireCenteredXiZeroFreeLocus`.
-/

namespace InfoGeometry.Canonical.AlpogeLFunctionZeroCorridorBridge

open Complex
open InfoGeometry.Arithmetic.ActualRiemannXiEntireBridge
open InfoGeometry.Canonical.ActualEntireCenteredXiBridge
open InfoGeometry.Canonical.ActualEntireRiemannXiZeroFreeLocus

noncomputable section

/-- Extended Riemann Hypothesis statement (aligned with `alpoge-anon-claude/statements/ExtendedRiemannHypothesis.lean`
against Mathlib `v4.36.0`): for every number field `F`, `(s - 1) * dedekindZeta F s` extends to
an entire function `Z` whose zeros with `0 < s.re` lie on `s.re = 1 / 2`. -/
def ERHStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F],
    ∃ Z : ℂ → ℂ, Differentiable ℂ Z ∧
      (∀ s : ℂ, 1 < s.re → Z s = (s - 1) * NumberField.dedekindZeta F s) ∧
      (∀ s : ℂ, 0 < s.re → Z s = 0 → s.re = 1 / 2)

/-- Equivalent zero-free formulation of the right-half-plane critical-line condition. -/
theorem erh_iff_offCritical_ne_zero (Z : ℂ → ℂ) :
    (∀ s : ℂ, 0 < s.re → Z s = 0 → s.re = 1 / 2) ↔
      (∀ s : ℂ, 0 < s.re → s.re ≠ 1 / 2 → Z s ≠ 0) := by
  constructor
  · intro h s hs hne hz
    exact hne (h s hs hz)
  · intro h s hs hz
    by_contra hne
    exact h s hs hne hz

/-- For any Dedekind quotient factorization `Z_K = Q * Z_F`, critical-line zero localization of
`Z_K` forces every right-half-plane zero of `Q` onto `s.re = 1 / 2`. -/
theorem erh_dedekind_quotient_critical_line {Z_K Q Z_F : ℂ → ℂ}
    (hfac : ∀ s : ℂ, Z_K s = Q s * Z_F s)
    (hK : ∀ s : ℂ, 0 < s.re → Z_K s = 0 → s.re = 1 / 2)
    (s : ℂ) (hs : 0 < s.re) (hQ : Q s = 0) :
    s.re = 1 / 2 := by
  apply hK s hs
  rw [hfac s, hQ, zero_mul]

/-- Away from zeros of `Z_F`, zeros of `Z_K = Q * Z_F` coincide with zeros of `Q`. -/
theorem erh_dedekind_quotient_zero_iff {Z_K Q Z_F : ℂ → ℂ}
    (hfac : ∀ s : ℂ, Z_K s = Q s * Z_F s)
    (s : ℂ) (hF : Z_F s ≠ 0) :
    Z_K s = 0 ↔ Q s = 0 := by
  rw [hfac s, mul_eq_zero]
  exact ⟨fun h => h.resolve_right hF, Or.inl⟩

/-- Specializing `ERHStatement` to `F = ℚ` produces the entire continuation of
`(s - 1) * NumberField.dedekindZeta ℚ s` with right-half-plane zeros on `s.re = 1 / 2`. -/
theorem erh_implies_rational_zeta_critical_line (hERH : ERHStatement) :
    ∃ Z : ℂ → ℂ, Differentiable ℂ Z ∧
      (∀ s : ℂ, 1 < s.re → Z s = (s - 1) * NumberField.dedekindZeta ℚ s) ∧
      (∀ s : ℂ, 0 < s.re → Z s = 0 → s.re = 1 / 2) :=
  hERH ℚ

/-- Centered-coordinate translation: if every right-half-plane zero of `entireRiemannXi` lies on
`s.re = 1 / 2`, then any zero `z ∉ actualEntireCenteredXiZeroFreeLocus` with `-(1/2) < z.re` lies on
the purely imaginary axis `z.re = 0`. -/
theorem entireRiemannXi_erh_centered_imag
    (hERH_xi : ∀ s : ℂ, 0 < s.re → entireRiemannXi s = 0 → s.re = 1 / 2)
    (z : ℂ) (hz_strip : -(1 / 2 : ℝ) < z.re)
    (hz_not_zf : z ∉ actualEntireCenteredXiZeroFreeLocus) :
    z.re = 0 := by
  have hz_zero : actualEntireCenteredXi z = 0 := by
    by_contra hne
    exact hz_not_zf hne
  have hs_re : 0 < ((1 / 2 : ℂ) + z).re := by
    simp only [add_re, div_ofNat_re, one_re]
    linarith
  have hxi_zero : entireRiemannXi ((1 / 2 : ℂ) + z) = 0 := by
    simpa [actualEntireCenteredXi] using hz_zero
  have hhalf := hERH_xi ((1 / 2 : ℂ) + z) hs_re hxi_zero
  have hadd : ((1 / 2 : ℂ) + z).re = (1 / 2 : ℝ) + z.re := by
    simp
  linarith

/-- Converse corridor bridge: nonvanishing of `actualEntireCenteredXi` off the imaginary axis
places all off-critical points `s.re ≠ 1 / 2` inside `entireRiemannXiZeroFreeLocus`. -/
theorem entireRiemannXiZeroFreeLocus_of_centered_imag
    (hcent : ∀ z : ℂ, z.re ≠ 0 → z ∈ actualEntireCenteredXiZeroFreeLocus)
    (s : ℂ) (hs : s.re ≠ 1 / 2) :
    s ∈ entireRiemannXiZeroFreeLocus := by
  have hz_re : (s - (1 / 2 : ℂ)).re ≠ 0 := by
    simp [sub_re]
    intro heq
    apply hs
    linarith
  have hmem := hcent (s - (1 / 2 : ℂ)) hz_re
  rw [mem_actualEntireCenteredXiZeroFreeLocus] at hmem
  have hxi : actualEntireCenteredXi (s - (1 / 2 : ℂ)) = entireRiemannXi s := by
    simp [actualEntireCenteredXi]
  rw [hxi] at hmem
  exact hmem

end

end InfoGeometry.Canonical.AlpogeLFunctionZeroCorridorBridge
