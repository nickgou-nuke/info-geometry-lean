/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Coupled Two-Sheet Bohm–Madelung System and Phase-Controlled Sheet Exchange

Implements the scalar matter equations, Bohm–Madelung decomposition, opposite-source
continuity laws, quantum Hamilton–Jacobi mixing/Bohm potentials, and relative-phase
`U(1) × U(1)` gauge invariance from Sections 1, 2, and 5A:

1. **Charge assignment:** `𝒜_+ = q A + g C`, `𝒜_- = q A - g C`.
2. **Opposite-source continuity & transfer rate `Γ`:**
   from the coupled two-sheet Schrödinger equations with off-diagonal link `κ`,
   `∂_t ρ_+ + ∇·j_+ = Γ` and `∂_t ρ_- + ∇·j_- = -Γ`, with
   `Γ = (2 / ℏ) * Im(κ * star ψ_+ * ψ_-)`.
3. **Polar exchange formula & zero-transfer nonzero-coupling witness:**
   `Γ = (2 |κ| / ℏ) * √(ρ_+ ρ_-) * sin(arg κ + (S_- - S_+)/ℏ)`
   and `nonzero_coupling_zero_exchange` showing `κ ≠ 0` can yield `Γ = 0`.
4. **Bohm potential & mixing energy without double-counting:**
   exact 2nd-derivative expansion `Re(ψ'' / ψ) = r'' / r - (S')² / ℏ²` for
   `ψ = r exp(i S / ℏ)`, automatically generating `Q_± = -(ℏ² / 2m)(Δ√ρ_± / √ρ_±)`
   and `U_mix,+ = Re(κ √(ρ_- / ρ_+) exp(i (S_- - S_+)/ℏ))`.
5. **Relative-phase `U(1) × U(1)` invariance:** `κ * star ψ_+ * ψ_-` and `Γ` are
   invariant under `ψ_± ↦ e^{i α_±} ψ_±`, `κ ↦ e^{i(α_+ - α_-)} κ`.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Canonical.CoupledBohmMadelungTwoSheet

/-! ## 1. Charge assignment & coupled-sheet probability transfer rate `Γ` -/

/-- Charge-weighted sheet vector potential `a_+ = q A + g C`. -/
def sheetPotentialPlus (q g : ℝ) (A C : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => q * A i + g * C i

/-- Charge-weighted sheet vector potential `a_- = q A - g C`. -/
def sheetPotentialMinus (q g : ℝ) (A C : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => q * A i - g * C i

theorem sheetPotential_sum_diff (q g : ℝ) (A C : Fin 3 → ℝ) (i : Fin 3) :
    sheetPotentialPlus q g A C i + sheetPotentialMinus q g A C i = 2 * q * A i ∧
    sheetPotentialPlus q g A C i - sheetPotentialMinus q g A C i = 2 * g * C i := by
  dsimp [sheetPotentialPlus, sheetPotentialMinus]
  constructor <;> ring

/-- Inter-sheet probability transfer rate `Γ = (2 / ℏ) * Im(κ * conj(ψ_+) * ψ_-)`. -/
def sheetTransferRate (hbar : ℝ) (κ ψp ψm : ℂ) : ℝ :=
  (2 / hbar) * (κ * starRingEnd ℂ ψp * ψm).im

/-- Opposite-sheet coupling term satisfies exact conjugate antisymmetry:
`Im(conj(κ) * conj(ψ_-) * ψ_+) = -Im(κ * conj(ψ_+) * ψ_-)`. -/
theorem crossTerm_im_antisym (κ ψp ψm : ℂ) :
    (starRingEnd ℂ κ * starRingEnd ℂ ψm * ψp).im =
      -(κ * starRingEnd ℂ ψp * ψm).im := by
  have hconj :
      starRingEnd ℂ κ * starRingEnd ℂ ψm * ψp =
        starRingEnd ℂ (κ * starRingEnd ℂ ψp * ψm) := by
    simp [map_mul]
    ring
  rw [hconj, Complex.conj_im]

/-- **Schrödinger Coupled-Sheet Continuity Law:**
given `i ℏ ∂_t ψ_+ = H_+ ψ_+ + κ ψ_-` and `i ℏ ∂_t ψ_- = conj(κ) ψ_+ + H_- ψ_-`
whose Hermitian diagonal Hamiltonians already satisfy `∂_t ρ_±_self = -∇·j_±`
(`2 Re(conj ψ_± * (H_± ψ_±) / (i ℏ)) = -div j_±`), the two sheet continuity equations
acquire exact opposite source terms `+Γ` and `-Γ`. -/
theorem coupled_schrodinger_opposite_exchange
    (hbar : ℝ) (hh : hbar ≠ 0) (κ ψp ψm dtψp dtψm Hψp Hψm : ℂ) (divJp divJm : ℝ)
    (hEqP : Complex.I * (hbar : ℂ) * dtψp = Hψp + κ * ψm)
    (hEqM : Complex.I * (hbar : ℂ) * dtψm = starRingEnd ℂ κ * ψp + Hψm)
    (hHermP : ((2 : ℂ) * (starRingEnd ℂ ψp * Hψp) / (Complex.I * (hbar : ℂ))).re = -divJp)
    (hHermM : ((2 : ℂ) * (starRingEnd ℂ ψm * Hψm) / (Complex.I * (hbar : ℂ))).re = -divJm) :
    (2 * (starRingEnd ℂ ψp * dtψp).re + divJp = sheetTransferRate hbar κ ψp ψm) ∧
    (2 * (starRingEnd ℂ ψm * dtψm).re + divJm = -sheetTransferRate hbar κ ψp ψm) := by
  have hih : Complex.I * (hbar : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hh)
  have hImDiv (z : ℂ) : (z / (Complex.I * (hbar : ℂ))).re = z.im / hbar := by
    have hmul : z / (Complex.I * (hbar : ℂ)) = -(Complex.I * (z / (hbar : ℂ))) := by
      field_simp [hih, Complex.ofReal_ne_zero.mpr hh]
      rw [Complex.I_sq]
      ring
    rw [hmul, Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      zero_mul, zero_sub, one_mul, Complex.div_ofReal_im, neg_neg]
  have hp_dt : dtψp = (Hψp + κ * ψm) / (Complex.I * (hbar : ℂ)) :=
    (eq_div_iff hih).mpr (by rw [mul_comm]; simpa [mul_comm] using hEqP)
  have hm_dt : dtψm = (starRingEnd ℂ κ * ψp + Hψm) / (Complex.I * (hbar : ℂ)) :=
    (eq_div_iff hih).mpr (by rw [mul_comm]; simpa [mul_comm] using hEqM)
  constructor
  · have hexp :
        2 * (starRingEnd ℂ ψp * dtψp).re =
          ((2 : ℂ) * (starRingEnd ℂ ψp * Hψp) / (Complex.I * (hbar : ℂ))).re +
            ((2 : ℂ) * (κ * starRingEnd ℂ ψp * ψm) / (Complex.I * (hbar : ℂ))).re := by
      rw [hp_dt]
      have hre : (2 * (starRingEnd ℂ ψp * ((Hψp + κ * ψm) / (Complex.I * (hbar : ℂ))))).re =
          2 * (starRingEnd ℂ ψp * ((Hψp + κ * ψm) / (Complex.I * (hbar : ℂ)))).re := by
        norm_num
      rw [← hre, ← Complex.add_re]
      congr 1
      ring
    rw [hexp, hHermP, hImDiv]
    unfold sheetTransferRate
    have him2 : ((2 : ℂ) * (κ * starRingEnd ℂ ψp * ψm)).im =
        2 * (κ * starRingEnd ℂ ψp * ψm).im := by
      norm_num
    rw [him2]
    ring
  · have hexp :
        2 * (starRingEnd ℂ ψm * dtψm).re =
          ((2 : ℂ) * (starRingEnd ℂ ψm * Hψm) / (Complex.I * (hbar : ℂ))).re +
            ((2 : ℂ) * (starRingEnd ℂ κ * starRingEnd ℂ ψm * ψp) / (Complex.I * (hbar : ℂ))).re := by
      rw [hm_dt]
      have hre : (2 * (starRingEnd ℂ ψm * ((starRingEnd ℂ κ * ψp + Hψm) / (Complex.I * (hbar : ℂ))))).re =
          2 * (starRingEnd ℂ ψm * ((starRingEnd ℂ κ * ψp + Hψm) / (Complex.I * (hbar : ℂ)))).re := by
        norm_num
      rw [← hre, ← Complex.add_re]
      congr 1
      ring
    rw [hexp, hHermM, hImDiv]
    unfold sheetTransferRate
    have him2 : ((2 : ℂ) * (starRingEnd ℂ κ * starRingEnd ℂ ψm * ψp)).im =
        2 * (starRingEnd ℂ κ * starRingEnd ℂ ψm * ψp).im := by
      norm_num
    rw [him2, crossTerm_im_antisym]
    ring

/-! ## 2. Polar decomposition of exchange & zero-transfer nonzero-coupling theorem -/

/-- Polar sheet wavefunction `ψ = √ρ · exp(i S / ℏ)`. -/
def polarWave (hbar ρ S : ℝ) : ℂ :=
  (Real.sqrt ρ : ℂ) * Complex.exp (Complex.I * ((S / hbar : ℝ) : ℂ))

/-- Polar transfer rate formula `(2 |κ| / ℏ) √(ρ_+ ρ_-) sin(α_κ + (S_- - S_+)/ℏ)`. -/
theorem sheetTransferRate_polar
    (hbar rK αK ρp ρm Sp Sm : ℝ) (hρp : 0 ≤ ρp) :
    let κ := (rK : ℂ) * Complex.exp (Complex.I * (αK : ℂ))
    sheetTransferRate hbar κ (polarWave hbar ρp Sp) (polarWave hbar ρm Sm) =
      (2 * rK / hbar) * Real.sqrt (ρp * ρm) *
        Real.sin (αK + (Sm - Sp) / hbar) := by
  intro κ
  unfold sheetTransferRate polarWave
  have hconj :
      starRingEnd ℂ ((Real.sqrt ρp : ℂ) * Complex.exp (Complex.I * ((Sp / hbar : ℝ) : ℂ))) =
        (Real.sqrt ρp : ℂ) * Complex.exp (-Complex.I * ((Sp / hbar : ℝ) : ℂ)) := by
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  have hexp :
      κ * starRingEnd ℂ ((Real.sqrt ρp : ℂ) * Complex.exp (Complex.I * ((Sp / hbar : ℝ) : ℂ))) *
          ((Real.sqrt ρm : ℂ) * Complex.exp (Complex.I * ((Sm / hbar : ℝ) : ℂ))) =
        ((rK * Real.sqrt (ρp * ρm) : ℝ) : ℂ) *
          Complex.exp (((αK + (Sm - Sp) / hbar : ℝ) : ℂ) * Complex.I) := by
    rw [hconj, Real.sqrt_mul hρp]
    have hmul_exp :
        Complex.exp (Complex.I * (αK : ℂ)) *
            Complex.exp (-Complex.I * ((Sp / hbar : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((Sm / hbar : ℝ) : ℂ)) =
          Complex.exp (((αK + (Sm - Sp) / hbar : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc
      ((rK : ℂ) * Complex.exp (Complex.I * (αK : ℂ))) *
          ((Real.sqrt ρp : ℂ) * Complex.exp (-Complex.I * ((Sp / hbar : ℝ) : ℂ))) *
          ((Real.sqrt ρm : ℂ) * Complex.exp (Complex.I * ((Sm / hbar : ℝ) : ℂ)))
          = ((rK : ℂ) * (Real.sqrt ρp : ℂ) * (Real.sqrt ρm : ℂ)) *
              (Complex.exp (Complex.I * (αK : ℂ)) *
                Complex.exp (-Complex.I * ((Sp / hbar : ℝ) : ℂ)) *
                Complex.exp (Complex.I * ((Sm / hbar : ℝ) : ℂ))) := by ring
      _ = ((rK * (Real.sqrt ρp * Real.sqrt ρm) : ℝ) : ℂ) *
            Complex.exp (((αK + (Sm - Sp) / hbar : ℝ) : ℂ) * Complex.I) := by
          rw [hmul_exp]
          push_cast; ring
  rw [hexp, Complex.exp_ofReal_mul_I]
  have him :
      (((rK * Real.sqrt (ρp * ρm) : ℝ) : ℂ) *
          ((Real.cos (αK + (Sm - Sp) / hbar) : ℂ) +
            (Real.sin (αK + (Sm - Sp) / hbar) : ℂ) * Complex.I)).im =
        rK * Real.sqrt (ρp * ρm) * Real.sin (αK + (Sm - Sp) / hbar) := by
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
      Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  rw [him]
  ring

/-- Real Hamilton–Jacobi mixing energy `U_mix,+ = Re(κ √(ρ_- / ρ_+) exp(i (S_- - S_+)/ℏ))`. -/
def mixingEnergyPlus (hbar rK αK ρp ρm Sp Sm : ℝ) : ℝ :=
  rK * Real.sqrt (ρm / ρp) * Real.cos (αK + (Sm - Sp) / hbar)

/-- **Zero Exchange Does Not Imply Zero Coupling:**
when `α_κ + (S_- - S_+)/ℏ = 0`, `Γ = 0` identically even while both `κ ≠ 0` and the
real mixing energy `U_mix,+ = rK √(ρ_- / ρ_+) > 0` remain strictly nonzero. -/
theorem nonzero_coupling_zero_exchange
    {hbar rK ρp ρm S : ℝ}
    (hrK : 0 < rK) (hρp : 0 < ρp) (hρm : 0 < ρm) :
    let κ := (rK : ℂ) * Complex.exp (Complex.I * (0 : ℝ))
    κ ≠ 0 ∧
    sheetTransferRate hbar κ (polarWave hbar ρp S) (polarWave hbar ρm S) = 0 ∧
    0 < mixingEnergyPlus hbar rK 0 ρp ρm S S := by
  intro κ
  refine ⟨?_, ?_, ?_⟩
  · exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hrK)) (Complex.exp_ne_zero _)
  · have hpol := sheetTransferRate_polar hbar rK 0 ρp ρm S S (le_of_lt hρp)
    simpa [κ] using hpol
  · unfold mixingEnergyPlus
    simp only [sub_self, zero_div, add_zero, Real.cos_zero, mul_one]
    exact mul_pos hrK (Real.sqrt_pos.mpr (div_pos hρm hρp))

/-! ## 3. Second-derivative Madelung curvature identity & Bohm potential -/

/-- **Bohm Curvature Identity (no double-counting):**
for `ψ(x) = r(x) exp(i S(x)/ℏ)` with positive real amplitude `r(x) > 0`, first
derivatives `(r', S')`, and second derivatives `(r'', S'')`, dividing `ψ''(x)` by `ψ(x)`
produces `Re(ψ''(x) / ψ(x)) = r''(x) / r(x) - (S'(x))² / ℏ²`.
Multiplying by `-ℏ² / (2m)` simultaneously yields the Bohm quantum potential
`Q = -(ℏ²/2m) r''/r` AND the classical Hamilton–Jacobi kinetic term `+(S')²/(2m)`. -/
theorem madelung_kinetic_curv_identity (hbar m : ℝ) (hh : hbar ≠ 0) (hm : m ≠ 0)
    (r r' r'' S S' S'' : ℝ) (hr : r ≠ 0) :
    let θ := S / hbar
    let expθ := Complex.exp (Complex.I * (θ : ℂ))
    let dψ := ((r' : ℂ) + (r : ℂ) * (Complex.I * ((S' / hbar : ℝ) : ℂ))) * expθ
    let ddψ := ((r'' : ℂ) + 2 * (r' : ℂ) * (Complex.I * ((S' / hbar : ℝ) : ℂ)) +
      (r : ℂ) * (Complex.I * ((S'' / hbar : ℝ) : ℂ) - (((S' / hbar : ℝ) : ℂ)) ^ 2)) * expθ
    let _ := dψ
    (-(hbar ^ 2 / (2 * m)) * (ddψ / ((r : ℂ) * expθ)).re) =
      S' ^ 2 / (2 * m) - (hbar ^ 2 / (2 * m)) * (r'' / r) := by
  intro θ expθ dψ ddψ
  have hexp_ne : expθ ≠ 0 := Complex.exp_ne_zero _
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hdiv :
      ddψ / ((r : ℂ) * expθ) =
        (((r'' / r - (S' / hbar) ^ 2 : ℝ) : ℂ) +
          (((2 * r' * S' / (r * hbar) + S'' / hbar : ℝ) : ℂ) * Complex.I)) := by
    dsimp [ddψ]
    rw [mul_comm (r : ℂ) expθ, ← mul_div_mul_right _ _ hexp_ne]
    push_cast
    field_simp [hr_ne, Complex.ofReal_ne_zero.mpr hh]
    ring
  rw [hdiv]
  have hre :
      ((((r'' / r - (S' / hbar) ^ 2 : ℝ) : ℂ) +
          (((2 * r' * S' / (r * hbar) + S'' / hbar : ℝ) : ℂ) * Complex.I))).re =
        r'' / r - (S' / hbar) ^ 2 := by
    rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [hre]
  field_simp [hh, hm]
  ring

/-! ## 4. Relative-phase `U(1) × U(1)` invariance of the inter-sheet link -/

/-- Under independent local sheet phase transformations `ψ_+ ↦ e^{i α_+} ψ_+`
and `ψ_- ↦ e^{i α_-} ψ_-`, transforming the off-diagonal link as
`κ ↦ e^{i(α_+ - α_-)} κ` leaves `κ * conj ψ_+ * ψ_-` and `Γ` identically invariant. -/
theorem u1_u1_link_and_exchange_invariant (hbar αp αm : ℝ) (κ ψp ψm : ℂ) :
    let ep := Complex.exp (Complex.I * (αp : ℂ))
    let em := Complex.exp (Complex.I * (αm : ℂ))
    let epm := Complex.exp (Complex.I * ((αp - αm : ℝ) : ℂ))
    (epm * κ) * starRingEnd ℂ (ep * ψp) * (em * ψm) = κ * starRingEnd ℂ ψp * ψm ∧
    sheetTransferRate hbar (epm * κ) (ep * ψp) (em * ψm) =
      sheetTransferRate hbar κ ψp ψm := by
  intro ep em epm
  have hinv : epm * starRingEnd ℂ ep * em = 1 := by
    dsimp [ep, em, epm]
    rw [← Complex.exp_conj]
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    rw [← Complex.exp_add, ← Complex.exp_add]
    have h0 : Complex.I * ((αp - αm : ℝ) : ℂ) + -Complex.I * (αp : ℂ) +
        Complex.I * (αm : ℂ) = 0 := by
      push_cast; ring
    rw [h0, Complex.exp_zero]
  have hprod : (epm * κ) * starRingEnd ℂ (ep * ψp) * (em * ψm) =
      κ * starRingEnd ℂ ψp * ψm := by
    rw [map_mul]
    calc
      (epm * κ) * (starRingEnd ℂ ep * starRingEnd ℂ ψp) * (em * ψm)
          = (epm * starRingEnd ℂ ep * em) * (κ * starRingEnd ℂ ψp * ψm) := by ring
      _ = 1 * (κ * starRingEnd ℂ ψp * ψm) := by rw [hinv]
      _ = κ * starRingEnd ℂ ψp * ψm := one_mul _
  refine ⟨hprod, ?_⟩
  unfold sheetTransferRate
  rw [hprod]

end InfoGeometry.Canonical.CoupledBohmMadelungTwoSheet
