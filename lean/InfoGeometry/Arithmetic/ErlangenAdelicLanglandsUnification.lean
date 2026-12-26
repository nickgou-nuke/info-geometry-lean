/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Arithmetic.AdelicFrobeniusBerezinianBridge
import InfoGeometry.Arithmetic.WeilPurityAdelicDrazinBridge
import InfoGeometry.Arithmetic.SmithAdelicSynthesisHeight
import InfoGeometry.Physics.AdelicDrazinKuboBerezinian
import InfoGeometry.NumberTheory.WeilWeightSubspaceRestriction
import InfoGeometry.Arithmetic.HeckeSatakeLSeriesEulerBridge
import InfoGeometry.Arithmetic.AdelicTensorMeasurement
import InfoGeometry.Arithmetic.TensorCutCapacityBridge
import InfoGeometry.NumberTheory.CyclotomicDirichletCompletedLBridge

/-!
# Erlangen 2.0 Adelic–Langlands–Weil–Drazin Unification

Cross-lane unification theorems connecting:
1. **Weil-Pure Subspace Drazin Radical Vanishing (`weil_pure_subspace_drazin_radical_zero`)**:
   Combines `WeilWeightSubspaceRestriction` (`restrictedMetric_posDef`, `restrictedMetric_scaled`)
   with `WeilPurityAdelicDrazinBridge.purity_drazin_radical_zero`.
2. **Graded Integral Weil–Adelic–Berezinian Balance (`graded_integral_weil_purity_adelic_balance`)**:
   Combines `WeilPurityAdelicDrazinBridge.integral_weil_weight_adelic_height` and
   `graded_weil_weight_logBer`.
3. **Tempered $\mathrm{GL}_2$ Satake Euler Factor + Critical-Line Weight (`tempered_satake_criticalLine_character`)**:
   Combines `AdelicHeckeSatake.ramanujan_petersson_bound`,
   `HeckeSatakeLSeriesEulerBridge.LSeries_localHeckeFactor_eq_and_ne_zero`, and
   `AdelicFrobeniusBerezinianBridge.weilWeightChar_critical_line_iff`.
4. **Primitive Cyclotomic–Dirichlet Critical-Strip & Hardy-Z (`cyclotomic_dirichlet_criticalStrip_and_hardyZ`)**:
   Combines `CyclotomicDirichletCompletedLBridge.completedLFunction_zero_in_criticalStrip`,
   `dirichlet_completedL_zero_mirror`, and `dirichlet_hardyZ_real_on_criticalLine`.
-/

set_option autoImplicit false

noncomputable section

open Matrix Complex
open InfoGeometry.Arithmetic.AdelicHeckeSatake
open InfoGeometry.Arithmetic.HeckeSatakeLSeriesEulerBridge
open InfoGeometry.Arithmetic.AdelicFrobeniusBerezinianBridge
open InfoGeometry.Arithmetic.WeilPurityAdelicDrazinBridge
open InfoGeometry.Arithmetic.SmithAdelicSynthesisHeight
open InfoGeometry.Physics.AdelicDrazinKuboBerezinian
open InfoGeometry.NumberTheory.WeilWeightSubspaceRestriction
open InfoGeometry.NumberTheory.CyclotomicDirichletCompletedLBridge
open InfoGeometry.Canonical.DrazinPeirceSpectralResolvent
open GaloisGroupsAndRiemannHypotheses
open scoped ComplexOrder

namespace InfoGeometry.Arithmetic.ErlangenAdelicLanglandsUnification

/-- **1. Weil-Pure Invariant Subspace Implies Drazin Radical Vanishing**:
any `F`-invariant subspace (`F * U = U * F_W`, `U` injective) of a Weil-pure operator
(`Fᴴ * H * F = (q ^ w : ℂ) • H`, `H.PosDef`, `0 < q`) inherits `D.stable = 1` and
`D.radical = 0` for every `DrazinWitness F_W`. -/
theorem weil_pure_subspace_drazin_radical_zero {d r : ℕ}
    (F H : Matrix (Fin d) (Fin d) ℂ) (hH : H.PosDef)
    (U : Matrix (Fin d) (Fin r) ℂ) (hU : ∀ x : Fin r → ℂ, U *ᵥ x = 0 → x = 0)
    (F_W : Matrix (Fin r) (Fin r) ℂ)
    {q w : ℝ} (hq : 0 < q)
    (hscale : Fᴴ * H * F = ((q ^ w : ℝ) : ℂ) • H)
    (hinv : F * U = U * F_W)
    (D : DrazinWitness F_W) :
    D.stable = 1 ∧ D.radical = 0 :=
  purity_drazin_radical_zero F_W (restrictedMetric H U)
    (restrictedMetric_posDef H hH U hU) hq
    (restrictedMetric_scaled F H U F_W hscale hinv) D

/-- **2. Graded Integral Weil–Adelic–Berezinian Balance**:
for integral graded matrices `(Ap, Am)` of common Weil weight `w` (`0 < q`),
the adelic prime-budget difference equals the graded log-Berezinian and both equal
`((d_pos : ℝ) - (d_neg : ℝ)) * (w / 2) * Real.log q`. -/
theorem graded_integral_weil_purity_adelic_balance {d_pos d_neg : ℕ}
    (Ap : Matrix (Fin d_pos) (Fin d_pos) ℤ) (Hp : Matrix (Fin d_pos) (Fin d_pos) ℂ)
    (hHp : Hp.PosDef)
    (Am : Matrix (Fin d_neg) (Fin d_neg) ℤ) (Hm : Matrix (Fin d_neg) (Fin d_neg) ℂ)
    (hHm : Hm.PosDef)
    {q w : ℝ} (hq : 0 < q)
    (hAp : (Ap.map (Int.castRingHom ℂ))ᴴ * Hp * (Ap.map (Int.castRingHom ℂ)) =
      ((q ^ w : ℝ) : ℂ) • Hp)
    (hAm : (Am.map (Int.castRingHom ℂ))ᴴ * Hm * (Am.map (Int.castRingHom ℂ)) =
      ((q ^ w : ℝ) : ℂ) • Hm) :
    primeBudget (detIndex Ap) - primeBudget (detIndex Am) =
        Real.log ‖(Ap.map (Int.castRingHom ℂ)).det‖ -
          Real.log ‖(Am.map (Int.castRingHom ℂ)).det‖ ∧
      Real.log ‖(Ap.map (Int.castRingHom ℂ)).det‖ -
          Real.log ‖(Am.map (Int.castRingHom ℂ)).det‖ =
        ((d_pos : ℝ) - (d_neg : ℝ)) * (w / 2) * Real.log q := by
  have hlog := graded_weil_weight_logBer
    (Ap.map (Int.castRingHom ℂ)) Hp hHp
    (Am.map (Int.castRingHom ℂ)) Hm hHm hq hAp hAm
  have hp := integral_weil_weight_adelic_height Ap Hp hHp hq hAp
  have hm := integral_weil_weight_adelic_height Am Hm hHm hq hAm
  refine ⟨?_, hlog⟩
  rw [hlog]
  linarith only [hp, hm]

/-- **3. Tempered $\mathrm{GL}_2$ Satake Euler Factor + Critical-Line Weight**:
for `‖α‖ = 1`, `‖β‖ = 1`, `satakeDet α β = 1`, `1 < p`, and `0 < s.re`:
- `‖satakeTrace α β‖ ≤ 2`,
- `LSeries ⇑(localHeckeFactor p α β) s = (1 - satakeTrace α β * (p : ℂ) ^ (-s) + (p : ℂ) ^ (-2 * s))⁻¹ ≠ 0`,
- `weilWeightChar (p : ℝ) ((p : ℂ) ^ (-s)) = -1 ↔ s.re = 1 / 2`. -/
theorem tempered_satake_criticalLine_character
    {p : ℕ} (hp : 1 < p) {α β s : ℂ}
    (hα : ‖α‖ = 1) (hβ : ‖β‖ = 1) (hdet : satakeDet α β = 1) (hs : 0 < s.re) :
    ‖satakeTrace α β‖ ≤ 2 ∧
      LSeries ⇑(localHeckeFactor p α β) s =
        (1 - satakeTrace α β * (p : ℂ) ^ (-s) + (p : ℂ) ^ (-2 * s))⁻¹ ∧
      LSeries ⇑(localHeckeFactor p α β) s ≠ 0 ∧
      (weilWeightChar (p : ℝ) ((p : ℂ) ^ (-s)) = -1 ↔ s.re = 1 / 2) := by
  have hL := LSeries_localHeckeFactor_eq_and_ne_zero hp hα.le hβ.le hdet hs
  have hp_real : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  exact ⟨ramanujan_petersson_bound α β hα hβ, hL.1, hL.2,
    weilWeightChar_critical_line_iff hp_real s⟩

/-- **4. Primitive Cyclotomic–Dirichlet Critical-Strip & Hardy-Z**:
for any primitive `DirichletCharacter ℂ N`:
- every zero `s` of `completedLFunction χ` (outside `s = 0, 1` when `N = 1`) satisfies
  `0 < s.re ∧ s.re < 1` and `symCompletedL χ (criticalMirror s) = 0`, and
- along `1 / 2 + t * I`, the rotated symmetric L-function is real for `exp (2 * θ * I) = rootNumber χ`. -/
theorem cyclotomic_dirichlet_criticalStrip_and_hardyZ
    {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) :
    (∀ s : ℂ, DirichletCharacter.completedLFunction χ s = 0 →
      (χ ≠ 1 ∨ s ≠ 1) → (χ ≠ 1 ∨ s ≠ 0) →
      (0 < s.re ∧ s.re < 1) ∧ symCompletedL χ (criticalMirror s) = 0) ∧
    (∀ (θ t : ℝ), Complex.exp (2 * (θ : ℂ) * Complex.I) =
        DirichletCharacter.rootNumber χ →
      (Complex.exp (-((θ : ℂ) * Complex.I)) *
        symCompletedL χ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)).im = 0) := by
  refine ⟨?_, fun θ t hphase => dirichlet_hardyZ_real_on_criticalLine hχ hphase t⟩
  intro s hz hs1 hs0
  refine ⟨completedLFunction_zero_in_criticalStrip hχ hz hs1 hs0, ?_⟩
  apply (dirichlet_completedL_zero_mirror hχ s).mp
  simp [symCompletedL, hz]

end InfoGeometry.Arithmetic.ErlangenAdelicLanglandsUnification
