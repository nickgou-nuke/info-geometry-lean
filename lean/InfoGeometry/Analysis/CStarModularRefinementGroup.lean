/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Analysis.DivisibilityExpLogCFCColimitBridge
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Bounded C*-Algebraic Modular Refinement, Operator-Order Monotonicity & Unitary Flow

Extends `InfoGeometry.Analysis.DivisibilityExpLogCFCColimitBridge` over any ordered C*-algebra
`A` (`[CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]`) for strictly positive elements
`Δ : A` (`IsStrictlyPositive Δ`):

1. **Exact Divisibility Refinement Factorization (`opModularApprox_sub_mul_eq`):**
   With `opModularApprox n Δ := -opRootDiff n (opNthRoot n Δ) = n • (1 - Δ^{1/n})`,
   for every `n k : PNatDiv`:
   `H_n(Δ) - H_{kn}(Δ) = n • ((1 - Δ^{1/(kn)}) * ∑ j < k, (Δ^{j/(kn)} - 1))`.
2. **Operator-Order Monotonicity & Upper Bound:**
   `n ≤ m` in `PNatDiv` (`n ∣ m`) implies `opModularApprox n Δ ≤ opModularApprox m Δ`, and
   every finite stage satisfies `opModularApprox n Δ ≤ -CFC.log Δ`, while `Δ^{1/n} → 1`.
3. **Bounded Unitary Modular Group:**
   `boundedModularUnitary Δ t := cfc (fun z : ℂ => Complex.exp (-(I * t * Real.log z.re))) Δ`
   forms a genuine 1-parameter unitary group in `unitary A` (`U_0 = 1`, `U_{s+t} = U_s * U_t`,
   `U_t⋆ = U_{-t}`, `U_t⋆ * U_t = 1`).
-/

namespace InfoGeometry.Analysis.CStarModularRefinement

open InfoGeometry.Analysis.NoncommutativeDivisibilityExpLogColimit
open InfoGeometry.Analysis.DivisibilityExpLogCFCColimitBridge

/-! ### 1. Exact Divisibility Refinement Factorization & Operator-Order Monotonicity -/

section OrderedCStarRefinement

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Finite-stage modular generator approximation `H_n(Δ) = n • (1 - Δ^{1/n})` for strictly
positive elements `Δ` in an ordered C*-algebra `A`. -/
noncomputable def opModularApprox (n : PNatDiv) (Δ : A) : A :=
  -opRootDiff n (opNthRoot n Δ)

theorem opModularApprox_eq (n : PNatDiv) (Δ : A) :
    opModularApprox n Δ = (n.val : ℝ) • (1 - opNthRoot n Δ) := by
  unfold opModularApprox opRootDiff
  rw [← smul_neg, neg_sub]

private theorem mul_one_sub_geom_sum {R : Type*} [Ring R] (x : R) (k : ℕ) :
    (1 - x) * ∑ j ∈ Finset.range k, x ^ j = 1 - x ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hPow : (1 - x) * x ^ k = x ^ k - x ^ (k + 1) := by
      rw [sub_mul, one_mul, pow_succ']
    rw [hPow]
    noncomm_ring

theorem opNthRoot_mul_pow (n k : PNatDiv) {Δ : A} (hΔ : IsStrictlyPositive Δ) :
    (opNthRoot ⟨k.val * n.val⟩ Δ) ^ (k.val : ℕ) = opNthRoot n Δ := by
  unfold opNthRoot
  have hk_ne : (k.val : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.val.pos.ne'
  have hn_ne : (n.val : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.val.pos.ne'
  have hNonneg : 0 ≤ Δ ^ (((⟨k.val * n.val⟩ : PNatDiv).val : ℝ)⁻¹) := CFC.rpow_nonneg
  rw [← CFC.rpow_natCast _ (k.val : ℕ) hNonneg]
  rw [CFC.rpow_rpow Δ (((⟨k.val * n.val⟩ : PNatDiv).val : ℝ)⁻¹) (k.val : ℝ)]
  congr 1
  change (((k.val : ℕ) * (n.val : ℕ) : ℕ) : ℝ)⁻¹ * (k.val : ℝ) = (n.val : ℝ)⁻¹
  push_cast
  field_simp [hk_ne, hn_ne]

/-- Exact finite-stage divisibility refinement factorization along `n ∣ k * n`:
`H_n(Δ) - H_{kn}(Δ) = n • ((1 - Δ^{1/(kn)}) * ∑ j < k, (Δ^{j/(kn)} - 1))`. -/
theorem opModularApprox_sub_mul_eq (n k : PNatDiv) {Δ : A} (hΔ : IsStrictlyPositive Δ) :
    opModularApprox n Δ - opModularApprox ⟨k.val * n.val⟩ Δ =
      (n.val : ℝ) • ((1 - opNthRoot ⟨k.val * n.val⟩ Δ) *
        ∑ j ∈ Finset.range k.val, (opNthRoot ⟨k.val * n.val⟩ Δ ^ j - 1)) := by
  let x : A := opNthRoot ⟨k.val * n.val⟩ Δ
  have hxPow : x ^ (k.val : ℕ) = opNthRoot n Δ := opNthRoot_mul_pow n k hΔ
  have hGeom : (1 - x) * ∑ j ∈ Finset.range k.val, (x ^ j - 1) =
      (1 - x ^ (k.val : ℕ)) - (k.val : ℕ) • (1 - x) := by
    calc
      (1 - x) * ∑ j ∈ Finset.range k.val, (x ^ j - 1)
          = (1 - x) * ((∑ j ∈ Finset.range k.val, x ^ j) - ∑ _j ∈ Finset.range k.val, (1 : A)) := by
            rw [Finset.sum_sub_distrib]
      _ = (1 - x) * ∑ j ∈ Finset.range k.val, x ^ j -
            (1 - x) * ∑ _j ∈ Finset.range k.val, (1 : A) := by
            rw [mul_sub]
      _ = (1 - x ^ (k.val : ℕ)) - (1 - x) * ((k.val : ℕ) • (1 : A)) := by
            rw [mul_one_sub_geom_sum x k.val, Finset.sum_const, Finset.card_range]
      _ = (1 - x ^ (k.val : ℕ)) - (k.val : ℕ) • (1 - x) := by
            rw [mul_smul_comm, mul_one]
  rw [hGeom, hxPow, opModularApprox_eq, opModularApprox_eq]
  have hKN : (((⟨k.val * n.val⟩ : PNatDiv).val : ℕ) : ℝ) = (n.val : ℝ) * (k.val : ℝ) := by
    change (((k.val : ℕ) * (n.val : ℕ) : ℕ) : ℝ) = (n.val : ℝ) * (k.val : ℝ)
    push_cast
    ring
  rw [hKN, mul_comm (n.val : ℝ) (k.val : ℝ), mul_smul]
  conv_rhs =>
    rw [smul_sub, ← Nat.cast_smul_eq_nsmul ℝ (k.val : ℕ), smul_smul,
      mul_comm (n.val : ℝ) (k.val : ℝ), mul_smul]

theorem opModularApprox_eq_cfc (n : PNatDiv) {Δ : A} (hΔ : IsStrictlyPositive Δ) :
    opModularApprox n Δ = cfc (fun lam : ℝ => -rootLog n lam) Δ := by
  have hCont : ContinuousOn (fun lam : ℝ => lam ^ ((n.val : ℝ)⁻¹)) (spectrum ℝ Δ) :=
    ContinuousOn.rpow_const continuousOn_id fun lam hlam => Or.inl (hΔ.spectrum_pos hlam).ne'
  have hSub :
      cfc (fun lam : ℝ => (1 : ℝ) - lam ^ ((n.val : ℝ)⁻¹)) Δ = 1 - opNthRoot n Δ := by
    rw [cfc_sub (fun _ => (1 : ℝ)) (fun lam : ℝ => lam ^ ((n.val : ℝ)⁻¹)) Δ
      continuousOn_const hCont, cfc_const_one ℝ Δ, ← CFC.rpow_eq_cfc_real hΔ.nonneg]
    rfl
  have hFun : (fun lam : ℝ => -rootLog n lam) =
      fun lam : ℝ => (n.val : ℝ) * (1 - lam ^ ((n.val : ℝ)⁻¹)) := by
    funext lam
    unfold rootLog
    ring
  rw [opModularApprox_eq, hFun,
    cfc_const_mul (n.val : ℝ) (fun lam : ℝ => (1 : ℝ) - lam ^ ((n.val : ℝ)⁻¹)) Δ, hSub]

/-- Operator-order monotonicity along divisibility:
if `n ∣ m` in `PNatDiv`, then `n • (1 - Δ^{1/n}) ≤ m • (1 - Δ^{1/m})`. -/
theorem opModularApprox_mono_of_dvd {n m : PNatDiv} (hnm : n ≤ m) {Δ : A}
    (hΔ : IsStrictlyPositive Δ) :
    opModularApprox n Δ ≤ opModularApprox m Δ := by
  rw [opModularApprox_eq_cfc n hΔ, opModularApprox_eq_cfc m hΔ]
  have hContN : ContinuousOn (fun lam : ℝ => -rootLog n lam) (spectrum ℝ Δ) := by
    refine ContinuousOn.neg ?_
    refine ContinuousOn.mul continuousOn_const ?_
    exact (ContinuousOn.rpow_const continuousOn_id
      (fun lam hlam => Or.inl (hΔ.spectrum_pos hlam).ne')).sub continuousOn_const
  have hContM : ContinuousOn (fun lam : ℝ => -rootLog m lam) (spectrum ℝ Δ) := by
    refine ContinuousOn.neg ?_
    refine ContinuousOn.mul continuousOn_const ?_
    exact (ContinuousOn.rpow_const continuousOn_id
      (fun lam hlam => Or.inl (hΔ.spectrum_pos hlam).ne')).sub continuousOn_const
  refine cfc_mono (fun lam hlam => ?_) hContN hContM
  exact neg_le_neg (rootLog_antitone (hΔ.spectrum_pos hlam) hnm)

/-- Operator-order upper bound by the negative logarithm:
`n • (1 - Δ^{1/n}) ≤ -CFC.log Δ` for every `n : PNatDiv`. -/
theorem opModularApprox_le_neg_cfc_log (n : PNatDiv) {Δ : A} (hΔ : IsStrictlyPositive Δ) :
    opModularApprox n Δ ≤ -CFC.log Δ := by
  rw [opModularApprox_eq_cfc n hΔ]
  unfold CFC.log
  rw [← cfc_neg]
  have hContN : ContinuousOn (fun lam : ℝ => -rootLog n lam) (spectrum ℝ Δ) := by
    refine ContinuousOn.neg ?_
    refine ContinuousOn.mul continuousOn_const ?_
    exact (ContinuousOn.rpow_const continuousOn_id
      (fun lam hlam => Or.inl (hΔ.spectrum_pos hlam).ne')).sub continuousOn_const
  have hContLog : ContinuousOn (fun lam : ℝ => -Real.log lam) (spectrum ℝ Δ) := by
    refine ContinuousOn.neg ?_
    exact Real.continuousOn_log.mono fun lam hlam => (hΔ.spectrum_pos hlam).ne'
  refine cfc_mono (fun lam hlam => ?_) hContN hContLog
  exact neg_le_neg ((le_log_iff_le_all_rootLog (hΔ.spectrum_pos hlam) (Real.log lam)).mp le_rfl n)

/-- Fractional-root convergence `Δ^{1/n} → 1` along divisibility `(ℕ+, ∣)`. -/
theorem tendsto_opNthRoot_one {Δ : A} (hΔ : IsStrictlyPositive Δ) :
    Filter.Tendsto (fun n : PNatDiv => opNthRoot n Δ) Filter.atTop (nhds 1) := by
  have hLog : Filter.Tendsto (fun n : PNatDiv => opRootDiff n (opNthRoot n Δ))
      Filter.atTop (nhds (CFC.log Δ)) := tendsto_opRootDiff_cfc_log hΔ
  have hScaled :
      Filter.Tendsto (fun n : PNatDiv => ((n.val : ℝ)⁻¹) • opRootDiff n (opNthRoot n Δ))
        Filter.atTop (nhds ((0 : ℝ) • CFC.log Δ)) :=
    pnatDiv_inv_tendsto.smul hLog
  rw [zero_smul] at hScaled
  have hDiff : Filter.Tendsto (fun n : PNatDiv => opNthRoot n Δ - 1) Filter.atTop (nhds 0) := by
    refine hScaled.congr fun n => ?_
    unfold opRootDiff
    rw [smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr n.val.pos.ne'), one_smul]
  have hLim : Filter.Tendsto (fun n : PNatDiv => (opNthRoot n Δ - 1) + 1)
      Filter.atTop (nhds (0 + 1)) := hDiff.add tendsto_const_nhds
  simpa [sub_add_cancel, zero_add] using hLim

end OrderedCStarRefinement

/-! ### 2. Bounded Unitary Modular Group `Uₜ(Δ) = Δ^{-it}` -/

section BoundedUnitaryModularGroup

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

private theorem spectrum_complex_re_pos {Δ : A} (hΔ : IsStrictlyPositive Δ) :
    ∀ z ∈ spectrum ℂ Δ, 0 < z.re := by
  intro z hz
  have hImg := (IsSelfAdjoint.of_nonneg hΔ.nonneg).spectrumRestricts.algebraMap_image
  rw [← hImg] at hz
  obtain ⟨r, hr, rfl⟩ := hz
  simpa using hΔ.spectrum_pos hr

private theorem continuousOn_modularPhase {Δ : A} (hΔ : IsStrictlyPositive Δ) (t : ℝ) :
    ContinuousOn (fun z : ℂ => Complex.exp (-(Complex.I * (t : ℂ) * (Real.log z.re : ℂ))))
      (spectrum ℂ Δ) := by
  refine ContinuousOn.cexp ?_
  refine ContinuousOn.neg ?_
  refine ContinuousOn.mul continuousOn_const ?_
  refine Continuous.comp_continuousOn Complex.continuous_ofReal ?_
  refine Real.continuousOn_log.comp Complex.continuous_re.continuousOn ?_
  intro z hz
  exact (spectrum_complex_re_pos hΔ z hz).ne'

/-- Bounded unitary modular group `Uₜ(Δ) = cfc (z ↦ exp(-i t log(Re z))) Δ` for strictly
positive `Δ : A` (`t : ℝ`). -/
noncomputable def boundedModularUnitary (Δ : A) (t : ℝ) : A :=
  cfc (fun z : ℂ => Complex.exp (-(Complex.I * (t : ℂ) * (Real.log z.re : ℂ)))) Δ

theorem boundedModularUnitary_zero {Δ : A} (hΔ : IsStrictlyPositive Δ) :
    boundedModularUnitary Δ 0 = 1 := by
  unfold boundedModularUnitary
  have hNorm : IsStarNormal Δ := hΔ.isSelfAdjoint.isStarNormal
  have hFun : (fun z : ℂ => Complex.exp (-(Complex.I * ((0 : ℝ) : ℂ) * (Real.log z.re : ℂ)))) =
      (1 : ℂ → ℂ) := by
    funext z
    simp
  rw [hFun, cfc_one ℂ Δ]

theorem boundedModularUnitary_add {Δ : A} (hΔ : IsStrictlyPositive Δ) (s t : ℝ) :
    boundedModularUnitary Δ (s + t) =
      boundedModularUnitary Δ s * boundedModularUnitary Δ t := by
  unfold boundedModularUnitary
  have hNorm : IsStarNormal Δ := hΔ.isSelfAdjoint.isStarNormal
  have hFun :
      (fun z : ℂ => Complex.exp (-(Complex.I * ((s + t : ℝ) : ℂ) * (Real.log z.re : ℂ)))) =
        fun z : ℂ =>
          Complex.exp (-(Complex.I * (s : ℂ) * (Real.log z.re : ℂ))) *
            Complex.exp (-(Complex.I * (t : ℂ) * (Real.log z.re : ℂ))) := by
    funext z
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hFun, cfc_mul _ _ Δ (continuousOn_modularPhase hΔ s) (continuousOn_modularPhase hΔ t)]

theorem boundedModularUnitary_star {Δ : A} (hΔ : IsStrictlyPositive Δ) (t : ℝ) :
    star (boundedModularUnitary Δ t) = boundedModularUnitary Δ (-t) := by
  unfold boundedModularUnitary
  have hNorm : IsStarNormal Δ := hΔ.isSelfAdjoint.isStarNormal
  rw [← cfc_star _ Δ]
  refine cfc_congr fun z _ => ?_
  change starRingEnd ℂ (Complex.exp (-(Complex.I * (t : ℂ) * (Real.log z.re : ℂ)))) =
    Complex.exp (-(Complex.I * ((-t : ℝ) : ℂ) * (Real.log z.re : ℂ)))
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  ring

theorem boundedModularUnitary_star_mul_self {Δ : A} (hΔ : IsStrictlyPositive Δ) (t : ℝ) :
    star (boundedModularUnitary Δ t) * boundedModularUnitary Δ t = 1 := by
  rw [boundedModularUnitary_star hΔ t, ← boundedModularUnitary_add hΔ (-t) t, neg_add_cancel,
    boundedModularUnitary_zero hΔ]

theorem boundedModularUnitary_mul_star_self {Δ : A} (hΔ : IsStrictlyPositive Δ) (t : ℝ) :
    boundedModularUnitary Δ t * star (boundedModularUnitary Δ t) = 1 := by
  rw [boundedModularUnitary_star hΔ t, ← boundedModularUnitary_add hΔ t (-t), add_neg_cancel,
    boundedModularUnitary_zero hΔ]

/-- `boundedModularUnitary Δ t` packaged as an element of `unitary A`. -/
noncomputable def boundedModularUnitaryElem (Δ : A) (hΔ : IsStrictlyPositive Δ) (t : ℝ) :
    unitary A :=
  ⟨boundedModularUnitary Δ t,
    ⟨boundedModularUnitary_star_mul_self hΔ t, boundedModularUnitary_mul_star_self hΔ t⟩⟩

end BoundedUnitaryModularGroup

end InfoGeometry.Analysis.CStarModularRefinement
