/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Tactic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import InfoGeometry.Analysis.BipolarLogDifferential
import InfoGeometry.Arithmetic.PrimeParityLogit
import InfoGeometry.Quantum.MetaplecticWeil
import InfoGeometry.Weyl.WeylDisplacement
import InfoGeometry.Automorphic.SiegelWeilKudlaRallisBridge
import InfoGeometry.Clifford.RealDiracMassExtensions
import InfoGeometry.Clifford.LogCftMonodromy
import InfoGeometry.Dynamics.MonodromyTraceExamples

/-!
# Metaplectic–Weil, Bipolar Punctures, Bost Slopes, and Four-Organ Shtuka Audit

Formalizes the tractable operator-geometric, arithmetic-valuation, and
four-organ classification interfaces corresponding to Blocks 3 and 4 of the
December 2026 cyclic / shtuka / octonion epistemic compilation:

1. **Punctured `P¹(ℚ) \ {0, 1, ∞}` and Archimedean Blindness**
   (`[kernel_verified]`):
   Maps positive integer triples `a + b = c` to `p = a / c ∈ punctured01` with
   `logit (a / c) = log (a / b)` and proves scale invariance of both `abcCoord`
   and the logarithmic differential `dlog01`, paired with the explicit
   `padicValNat 5 3 = 0 ≠ 1 = padicValNat 5 15` witness showing that the
   archimedean ratio cannot detect non-archimedean prime radicals.
2. **Symplectic `SL(2, ℝ)` Invariance, Metaplectic–Weyl Covariance, and
   Erlangen-2 Commutants** (`[kernel_verified]` & `[accepted_limited_scope]`):
   Proves `Mᵀ * massJ * M = M.det • massJ` on `Mat2R`, proves general ring-level
   commutant preservation under invertible intertwiners `U * ρ₁ g = ρ₂ g * U`
   with a concrete non-commuting `Mat2R` intertwiner witness, bridges discrete
   `MetaplecticWeil` covariance and `WeylDisplacement.sylvesterD_mul`, bridges
   rank-2 `LogCftMonodromy` trace collapse vs. nilpotent winding readout, and
   re-exports the witness-gated Rallis identity (`[bucket_2_conditional]`).
3. **Bost Lattice Slope Algebra** (`[kernel_verified]` &
   `[accepted_limited_scope]`):
   Formalizes the mediant `min` / `max` bounds for direct-sum slopes
   `(d₁ + d₂) / (r₁ + r₂)`.
4. **Four-Organ Venn Filter (`B ∩ D ∩ G ∩ M`) and Carrier Audit**
   (`[accepted_limited_scope]`):
   Encodes the finite organ-profile taxonomy across published archetypes
   `A1..A7` and candidate common carriers `C1..C4`, proving that every
   published archetype lacks verified four-organ height closure and that the
   four-organ structural blueprint does not uniquely collapse `C1..C4`.

Global adelic theta-lift chains, Arakelov Hermitian vector bundle slope
inequalities, the withheld December 7 proof-stubbed archive, and all open Diophantine
conjectures remain strictly outside this module (`[bucket_3_open_debt]`).
-/

noncomputable section

namespace InfoGeometry.Canonical.MetaplecticShtukaFourOrganAudit

open Matrix
open InfoGeometry.Analysis.BipolarCrossRatioLog (punctured01)
open InfoGeometry.Analysis.BipolarLogDifferential
  (dlog01 dlog01_eq_one_div_mul dlog01_sub_origin_pole dlog01_sub_one_pole residuePair_sum_zero)
open InfoGeometry.Arithmetic.PrimeParityLogit (logit)
open InfoGeometry.Clifford.RealDiracMassExtensions
open InfoGeometry.Automorphic.SiegelWeilKudlaRallisBridge
open InfoGeometry.Clifford.LogCftMonodromy
open InfoGeometry.Dynamics.MonodromyTraceExamples

/-! ## 1. Punctured `P¹(ℚ) \ {0, 1, ∞}` and Archimedean Blindness -/

/-- Archimedean cross-ratio coordinate `a / c` associated with an integer triple
`a + b = c`. (`[kernel_verified]`) -/
def abcCoord (a c : ℤ) : ℝ :=
  (a : ℝ) / (c : ℝ)

/-- Any positive integer triple `a + b = c` maps `a / c` into the twice-punctured
complex plane `ℂ \ {0, 1}`. (`[kernel_verified]`) -/
theorem abcCoord_mem_punctured01 {a b c : ℤ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = c) :
    ((a : ℂ) / (c : ℂ)) ∈ punctured01 := by
  have hc : 0 < c := by omega
  have haC : (a : ℂ) ≠ 0 := Int.cast_ne_zero.mpr ha.ne'
  have hcC : (c : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hc.ne'
  refine ⟨div_ne_zero haC hcC, ?_⟩
  intro hdiv
  have hac : (a : ℂ) = (c : ℂ) := (div_eq_one_iff_eq hcC).mp hdiv
  have hacZ : a = c := Int.cast_injective hac
  omega

/-- On a positive triple `a + b = c`, the logit of `a / c` equals `log (a / b)`.
(`[kernel_verified]`) -/
theorem logit_abcCoord_eq {a b c : ℤ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = c) :
    logit (abcCoord a c) = Real.log ((a : ℝ) / (b : ℝ)) := by
  have hc : 0 < c := by omega
  have hbR : (b : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hb.ne'
  have hcR : (c : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hc.ne'
  have habR : (a : ℝ) + (b : ℝ) = (c : ℝ) := by exact_mod_cast hab
  have hsub : (c : ℝ) - (a : ℝ) = (b : ℝ) := by linarith
  have hratio : abcCoord a c / (1 - abcCoord a c) = (a : ℝ) / (b : ℝ) := by
    unfold abcCoord
    have hden : 1 - (a : ℝ) / (c : ℝ) = (b : ℝ) / (c : ℝ) := by
      rw [one_sub_div hcR, hsub]
    rw [hden, div_div_div_cancel_right₀ hcR]
  rw [logit, hratio]

/-- Positive/nonzero integer scaling `(k * a, k * b, k * c)` leaves the
archimedean coordinate `abcCoord` invariant. (`[kernel_verified]`) -/
theorem abcCoord_scale_invariant {k a c : ℤ} (hk : k ≠ 0) :
    abcCoord (k * a) (k * c) = abcCoord a c := by
  unfold abcCoord
  push_cast
  exact mul_div_mul_left (a : ℝ) (c : ℝ) (Int.cast_ne_zero.mpr hk)

/-- Scaling `(k * a, k * c)` by `k ≠ 0` leaves the complex logarithmic
differential `dlog01` invariant. (`[kernel_verified]`) -/
theorem dlog01_scale_invariant {k a c : ℤ} (hk : k ≠ 0) :
    dlog01 (((k * a : ℤ) : ℂ) / ((k * c : ℤ) : ℂ)) = dlog01 ((a : ℂ) / (c : ℂ)) := by
  have hkC : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
  have hdiv : ((k * a : ℤ) : ℂ) / ((k * c : ℤ) : ℂ) = (a : ℂ) / (c : ℂ) := by
    push_cast
    exact mul_div_mul_left (a : ℂ) (c : ℂ) hkC
  rw [hdiv]

/-- **Archimedean Blindness Witness** (`[kernel_verified]`):
The triples `(1, 2, 3)` and `(5, 10, 15)` have identical archimedean coordinate
`abcCoord = 1 / 3` and identical logarithmic differential `dlog01`, while their
5-adic valuations strictly separate (`padicValNat 5 3 = 0 ≠ 1 = padicValNat 5 15`). -/
theorem archimedean_blind_to_padic_witness :
    abcCoord 5 15 = abcCoord 1 3 ∧
    dlog01 ((5 : ℂ) / (15 : ℂ)) = dlog01 ((1 : ℂ) / (3 : ℂ)) ∧
    padicValNat 5 3 = 0 ∧
    padicValNat 5 15 = 1 ∧
    padicValNat 5 3 ≠ padicValNat 5 15 := by
  have hcoord : abcCoord 5 15 = abcCoord 1 3 := by
    simpa using (abcCoord_scale_invariant (k := 5) (a := 1) (c := 3) (by decide))
  have hdlog : dlog01 ((5 : ℂ) / (15 : ℂ)) = dlog01 ((1 : ℂ) / (3 : ℂ)) := by
    simpa using (dlog01_scale_invariant (k := 5) (a := 1) (c := 3) (by decide))
  have hm3 : multiplicity 5 3 = 0 :=
    multiplicity_eq_zero_of_not_dvd (by decide)
  have hv3 : padicValNat 5 3 = 0 := by
    rw [Nat.padicValNat_def]
    exact hm3
  have hv15 : padicValNat 5 15 = 1 := by
    have h5 : Nat.Prime 5 := by decide
    have hfin15 : FiniteMultiplicity 5 (5 * 3) :=
      Nat.finiteMultiplicity_iff.mpr ⟨h5.ne_one, by decide⟩
    have hfin3 : FiniteMultiplicity 5 3 :=
      Nat.finiteMultiplicity_iff.mpr ⟨h5.ne_one, by decide⟩
    have hem : emultiplicity 5 (5 * 3) = emultiplicity 5 5 + emultiplicity 5 3 :=
      h5.emultiplicity_mul
    rw [h5.emultiplicity_self, hfin15.emultiplicity_eq_multiplicity,
      hfin3.emultiplicity_eq_multiplicity] at hem
    have hm15 : multiplicity 5 15 = 1 := by
      have hm_mul : multiplicity 5 (5 * 3) = 1 + multiplicity 5 3 := by
        exact_mod_cast hem
      simpa [hm3] using hm_mul
    rw [Nat.padicValNat_def]
    exact hm15
  have hne : padicValNat 5 3 ≠ padicValNat 5 15 := by
    rw [hv3, hv15]
    decide
  exact ⟨hcoord, hdlog, hv3, hv15, hne⟩

/-! ## 2. Symplectic `SL(2, ℝ)`, Erlangen-2 Commutants, and Metaplectic Bridges -/

/-- Symplectic covariance identity on `M₂(ℝ)`: `Mᵀ * massJ * M = det(M) • massJ`.
In particular `Sp(2, ℝ) = SL(2, ℝ)`. (`[kernel_verified]`) -/
theorem mat2R_transpose_massJ_mul (M : Mat2R) :
    M.transpose * massJ * M = M.det • massJ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [massJ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply,
      Matrix.det_fin_two, Matrix.smul_apply, smul_eq_mul] <;>
    ring

/-- Corollary: every `M ∈ SL(2, ℝ)` preserves `massJ`. (`[kernel_verified]`) -/
theorem mat2R_symplectic_of_det_one (M : Mat2R) (hdet : M.det = 1) :
    M.transpose * massJ * M = massJ := by
  rw [mat2R_transpose_massJ_mul, hdet, one_smul]

/-- **Erlangen-2 Commutant Preservation** (`[kernel_verified]`):
Given an invertible intertwiner `U : Aˣ` satisfying `U * ρ₁ g = ρ₂ g * U` for
all `g : G`, conjugation `T ↦ U * T * U⁻¹` maps the commutant
`Set.centralizer (Set.range ρ₁)` into `Set.centralizer (Set.range ρ₂)`. -/
theorem commutant_intertwiner_preserves {G A : Type*} [Ring A]
    (ρ₁ ρ₂ : G → A) (U : Aˣ)
    (hInt : ∀ g : G, (U : A) * ρ₁ g = ρ₂ g * (U : A))
    {T : A} (hT : T ∈ Set.centralizer (Set.range ρ₁)) :
    (U : A) * T * ((U⁻¹ : Aˣ) : A) ∈ Set.centralizer (Set.range ρ₂) := by
  rw [Set.mem_centralizer_iff]
  rintro x ⟨g, rfl⟩
  have hT_g : ρ₁ g * T = T * ρ₁ g :=
    (Set.mem_centralizer_iff.mp hT) (ρ₁ g) ⟨g, rfl⟩
  have hInt_inv : ((U⁻¹ : Aˣ) : A) * ρ₂ g = ρ₁ g * ((U⁻¹ : Aˣ) : A) := by
    calc
      ((U⁻¹ : Aˣ) : A) * ρ₂ g
          = ((U⁻¹ : Aˣ) : A) * (ρ₂ g * ((U : A) * ((U⁻¹ : Aˣ) : A))) := by
              simp [Units.mul_inv]
      _ = ((U⁻¹ : Aˣ) : A) * ((ρ₂ g * (U : A)) * ((U⁻¹ : Aˣ) : A)) := by
              rw [mul_assoc (ρ₂ g) (U : A) ((U⁻¹ : Aˣ) : A)]
      _ = ((U⁻¹ : Aˣ) : A) * (((U : A) * ρ₁ g) * ((U⁻¹ : Aˣ) : A)) := by
              rw [← hInt g]
      _ = (((U⁻¹ : Aˣ) : A) * (U : A)) * (ρ₁ g * ((U⁻¹ : Aˣ) : A)) := by
              simp only [mul_assoc]
      _ = ρ₁ g * ((U⁻¹ : Aˣ) : A) := by
              simp [Units.inv_mul]
  calc
    ρ₂ g * ((U : A) * T * ((U⁻¹ : Aˣ) : A))
        = (ρ₂ g * (U : A)) * T * ((U⁻¹ : Aˣ) : A) := by
            simp only [mul_assoc]
    _ = ((U : A) * ρ₁ g) * T * ((U⁻¹ : Aˣ) : A) := by
            rw [← hInt g]
    _ = (U : A) * (ρ₁ g * T) * ((U⁻¹ : Aˣ) : A) := by
            simp only [mul_assoc]
    _ = (U : A) * (T * ρ₁ g) * ((U⁻¹ : Aˣ) : A) := by
            rw [hT_g]
    _ = (U : A) * T * (ρ₁ g * ((U⁻¹ : Aˣ) : A)) := by
            simp only [mul_assoc]
    _ = (U : A) * T * (((U⁻¹ : Aˣ) : A) * ρ₂ g) := by
            rw [← hInt_inv]
    _ = ((U : A) * T * ((U⁻¹ : Aˣ) : A)) * ρ₂ g := by
            simp only [mul_assoc]

/-- Concrete non-commuting `Mat2R` intertwiner witness for `commutant_intertwiner_preserves`
(`[kernel_verified]`): `U = sigmaX` intertwines `b ↦ if b then sigmaZ else 1` and
`b ↦ if b then -sigmaZ else 1`, fails to commute with `sigmaZ`, and conjugates the
commutant element `sigmaZ` to `-sigmaZ` in the target commutant. -/
theorem mat2R_noncommuting_intertwiner_witness :
    ∃ (U : Mat2Rˣ) (ρ₁ ρ₂ : Bool → Mat2R) (T : Mat2R),
      (∀ b : Bool, (U : Mat2R) * ρ₁ b = ρ₂ b * (U : Mat2R)) ∧
      (U : Mat2R) * ρ₁ true ≠ ρ₁ true * (U : Mat2R) ∧
      T ∈ Set.centralizer (Set.range ρ₁) ∧
      (U : Mat2R) * T * ((U⁻¹ : Mat2Rˣ) : Mat2R) ∈ Set.centralizer (Set.range ρ₂) ∧
      (U : Mat2R) * T * ((U⁻¹ : Mat2Rˣ) : Mat2R) = -sigmaZ := by
  rcases pauli_real_relations with ⟨_, _, _, _, hx2, _, hzx, _, _⟩
  let U : Mat2Rˣ := ⟨sigmaX, sigmaX, hx2, hx2⟩
  let ρ₁ : Bool → Mat2R := fun b => if b then sigmaZ else 1
  let ρ₂ : Bool → Mat2R := fun b => if b then -sigmaZ else 1
  have hxz : sigmaX * sigmaZ = -sigmaZ * sigmaX := by
    have h := eq_neg_of_add_eq_zero_right hzx
    simpa [neg_mul] using h
  have hInt : ∀ b : Bool, (U : Mat2R) * ρ₁ b = ρ₂ b * (U : Mat2R) := by
    intro b
    cases b
    · simp [U, ρ₁, ρ₂]
    · simp [U, ρ₁, ρ₂, hxz]
  have hNonComm : (U : Mat2R) * ρ₁ true ≠ ρ₁ true * (U : Mat2R) := by
    intro h
    have h01 := congrArg (fun M : Mat2R => M 0 1) h
    norm_num [U, ρ₁, sigmaX, sigmaZ, Matrix.mul_apply, Fin.sum_univ_two] at h01
  have hT_mem : sigmaZ ∈ Set.centralizer (Set.range ρ₁) := by
    rw [Set.mem_centralizer_iff]
    rintro x ⟨b, rfl⟩
    cases b <;> simp [ρ₁]
  have hConj_mem :
      (U : Mat2R) * sigmaZ * ((U⁻¹ : Mat2Rˣ) : Mat2R) ∈ Set.centralizer (Set.range ρ₂) :=
    commutant_intertwiner_preserves ρ₁ ρ₂ U hInt hT_mem
  have hConj_eq : (U : Mat2R) * sigmaZ * ((U⁻¹ : Mat2Rˣ) : Mat2R) = -sigmaZ := by
    change sigmaX * sigmaZ * sigmaX = -sigmaZ
    rw [hxz, mul_assoc, hx2, mul_one]
  exact ⟨U, ρ₁, ρ₂, sigmaZ, hInt, hNonComm, hT_mem, hConj_mem, hConj_eq⟩

/-- Discrete finite odd-`n` metaplectic-Weil covariance bridge
(`[kernel_verified]`, `[accepted_limited_scope]`):
re-exports `MetaplecticWeil.metaplectic_covariance_clock` and
`MetaplecticWeil.metaplectic_covariance_shift` on `Matrix (ZMod n) (ZMod n) R`.
This models the discrete finite-dimensional bosonic Weyl/chirp twin of `Spin`,
not global automorphic theta-lift chains. -/
theorem metaplectic_weil_covariance_pair {n : ℕ} [NeZero n] {R : Type*} [Ring R]
    (ω ω_inv : R) (hn : ω ^ n = 1) (h_inv : ω * ω_inv = 1)
    (k : ℕ) (hn_odd : n = 2 * k + 1) (κ : ℕ) :
    MetaplecticWeil.adjointAct
        (MetaplecticWeil.chirpMatrix (n := n) ω κ)
        (MetaplecticWeil.chirpMatrixInv (n := n) ω_inv κ)
        (MetaplecticWeil.clockMatrix (n := n) ω) =
      MetaplecticWeil.clockMatrix (n := n) ω ∧
    MetaplecticWeil.adjointAct
        (MetaplecticWeil.chirpMatrix (n := n) ω κ)
        (MetaplecticWeil.chirpMatrixInv (n := n) ω_inv κ)
        (MetaplecticWeil.shiftMatrix (n := n)) =
      MetaplecticWeil.shiftMatrix (n := n) *
        MetaplecticWeil.clockMatrixPow (n := n) ω κ :=
  ⟨MetaplecticWeil.metaplectic_covariance_clock (n := n) ω ω_inv h_inv κ,
   MetaplecticWeil.metaplectic_covariance_shift (n := n) ω ω_inv hn h_inv k hn_odd κ⟩

/-- Discrete Sylvester Heisenberg–Weyl projective cocycle bridge
(`[kernel_verified]`, `[accepted_limited_scope]`):
wraps `InfoGeometry.Weyl.sylvesterD_mul` on `Matrix (ZMod n) (ZMod n) R`. -/
theorem discrete_weyl_sylvester_cocycle {n : ℕ} [NeZero n]
    {R : Type*} [CommSemiring R]
    (shift clock : Matrix (ZMod n) (ZMod n) R) (ω : R)
    (h_braid : clock * shift = ω • (shift * clock)) (a b c d : ℕ) :
    InfoGeometry.Weyl.sylvesterD shift clock a b *
        InfoGeometry.Weyl.sylvesterD shift clock c d =
      (ω ^ (b * c)) • InfoGeometry.Weyl.sylvesterD shift clock (a + c) (b + d) :=
  InfoGeometry.Weyl.sylvesterD_mul shift clock ω h_braid a b c d

/-- Rank-2 parabolic monodromy trace-collapse vs. winding-readout contrast
(`[kernel_verified]`, `[accepted_limited_scope]`):
wraps `hadjiivanovMonodromy_pow_trace` and `hadjiivanovMonodromy_winding_readout`
to record that traces forget nilpotent winding `k` while the upper-right
logarithmic shear entry recovers `(k : ℂ)`. -/
theorem monodromy_trace_vs_nilpotent_winding (h : ℂ) (k : ℕ) :
    (hadjiivanovMonodromy h ^ k).trace = 2 * lcftPhase h ^ k ∧
    (hadjiivanovMonodromy h ^ k) 0 1 / (logShearBase * lcftPhase h ^ k) = (k : ℂ) :=
  ⟨hadjiivanovMonodromy_pow_trace h k, hadjiivanovMonodromy_winding_readout h k⟩

/-- Witness-gated Rallis / Rankin–Selberg special-value bridge
(`[bucket_2_conditional]`):
re-exports `RankinSelbergThetaIntegralWitness.standardL_eq_pairing_div_inner_bad`.
Note explicitly that `R : RankinSelbergThetaIntegralWitness Cusp` supplies the
automorphic integral representation `rankinSelberg_identity` as witness data
rather than constructing the global theta lift or verifying convergence. -/
theorem siegel_weil_rallis_conditional_L_value {Cusp : Type*}
    (R : RankinSelbergThetaIntegralWitness Cusp)
    (f₁ f₂ : Cusp) (s : ℂ)
    (hInner : R.innerProductH f₁ f₂ ≠ 0)
    (hBad : R.badFactor s ≠ 0) :
    R.standardL (s + (1 / 2 : ℂ)) =
      R.rankinSelbergPairing f₁ f₂ s / (R.innerProductH f₁ f₂ * R.badFactor s) :=
  R.standardL_eq_pairing_div_inner_bad f₁ f₂ s hInner hBad

/-! ## 3. Bost Lattice Slope Algebra -/

/-- Bost slope `μ = deg / rk` for a finite-rank Hermitian lattice datum.
(`[kernel_verified]`) -/
def bostSlope (deg : ℝ) (rk : ℕ) : ℝ :=
  deg / (rk : ℝ)

/-- Direct-sum slope mediant bounds (`[kernel_verified]`, `[accepted_limited_scope]`):
for positive ranks `r₁, r₂ > 0`, the direct-sum slope `(d₁ + d₂) / (r₁ + r₂)`
lies between `min (d₁ / r₁) (d₂ / r₂)` and `max (d₁ / r₁) (d₂ / r₂)`.
Arakelov Hermitian vector bundle slope inequalities over number fields remain
`[bucket_3_open_debt]`. -/
theorem bostSlope_directSum_bounds (d₁ d₂ : ℝ) {r₁ r₂ : ℕ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    min (bostSlope d₁ r₁) (bostSlope d₂ r₂) ≤ bostSlope (d₁ + d₂) (r₁ + r₂) ∧
    bostSlope (d₁ + d₂) (r₁ + r₂) ≤ max (bostSlope d₁ r₁) (bostSlope d₂ r₂) := by
  have hr₁R : (0 : ℝ) < (r₁ : ℝ) := Nat.cast_pos.mpr hr₁
  have hr₂R : (0 : ℝ) < (r₂ : ℝ) := Nat.cast_pos.mpr hr₂
  have hrSumR : (0 : ℝ) < ((r₁ + r₂ : ℕ) : ℝ) := by
    push_cast
    linarith
  unfold bostSlope
  set m : ℝ := min (d₁ / (r₁ : ℝ)) (d₂ / (r₂ : ℝ))
  set M : ℝ := max (d₁ / (r₁ : ℝ)) (d₂ / (r₂ : ℝ))
  have hm1 : m * (r₁ : ℝ) ≤ d₁ := (le_div_iff₀ hr₁R).mp (min_le_left _ _)
  have hm2 : m * (r₂ : ℝ) ≤ d₂ := (le_div_iff₀ hr₂R).mp (min_le_right _ _)
  have hM1 : d₁ ≤ M * (r₁ : ℝ) := (div_le_iff₀ hr₁R).mp (le_max_left _ _)
  have hM2 : d₂ ≤ M * (r₂ : ℝ) := (div_le_iff₀ hr₂R).mp (le_max_right _ _)
  constructor
  · rw [le_div_iff₀ hrSumR]
    push_cast
    nlinarith
  · rw [div_le_iff₀ hrSumR]
    push_cast
    nlinarith

/-! ## 4. Four-Organ Venn Filter (`B ∩ D ∩ G ∩ M`) and Carrier Audit -/

/-- The four structural organs required of a global arithmetic carrier over `Spec(ℤ)`:
- `B_base`: breaks diagonal collapse `ℤ ⊗[ℤ] ℤ = ℤ` (`Spec ℤ ×_? Spec ℤ ≠ Δ`),
- `D_diffKS`: non-vanishing intrinsic differentials / arithmetic Kodaira–Spencer class,
- `G_global`: simultaneous gluing of all finite primes `p` and the archimedean place `∞`,
- `M_positivity`: punctured leg modifications together with Diophantine height/slope positivity. -/
inductive Organ : Type
  | B_base
  | D_diffKS
  | G_global
  | M_positivity
  deriving DecidableEq, Repr

/-- The seven published/circulating mathematical archetypes audited against the
four-organ filter. -/
inductive Archetype : Type
  | A1_Drinfeld
  | A2_FarguesFontaine
  | A3_Habiro
  | A4_SphereTHH
  | A5_BuiumBost
  | A6_ConnesScalingP1
  | A7_External
  deriving DecidableEq, Repr

/-- The four distinct candidate common object carriers inhabiting the structural
four-organ Venn core `B ∩ D ∩ G ∩ M`. -/
inductive CandidateCarrier : Type
  | C1_Habiro
  | C2_SpectralTHH
  | C3_MetaplecticBost
  | C4_ScalingSiteP1
  deriving DecidableEq, Repr

/-- Audited organ-and-height profile for a mathematical archetype or carrier. -/
structure OrganProfile where
  hasOrgan : Organ → Bool
  hasVerifiedHeightClosure : Bool

/-- Structural organ audit table for the seven archetypes `A1..A7`
(`[accepted_limited_scope]`, encoding the published literature taxonomy as of
December 2026). None of `A1..A7` currently possesses a publicly verified proof
of the Diophantine Kodaira–Spencer height closure `h ≤ (1 + ε)(r + d) + C`. -/
def archetypeProfile : Archetype → OrganProfile
  | .A1_Drinfeld =>
      { hasOrgan := fun
          | .B_base => true
          | .D_diffKS => true
          | .G_global => false
          | .M_positivity => true
        hasVerifiedHeightClosure := false }
  | .A2_FarguesFontaine =>
      { hasOrgan := fun
          | .B_base => true
          | .D_diffKS => true
          | .G_global => false
          | .M_positivity => true
        hasVerifiedHeightClosure := false }
  | .A3_Habiro =>
      { hasOrgan := fun
          | .B_base => false
          | .D_diffKS => true
          | .G_global => true
          | .M_positivity => false
        hasVerifiedHeightClosure := false }
  | .A4_SphereTHH =>
      { hasOrgan := fun
          | .B_base => true
          | .D_diffKS => true
          | .G_global => true
          | .M_positivity => false
        hasVerifiedHeightClosure := false }
  | .A5_BuiumBost =>
      { hasOrgan := fun
          | .B_base => false
          | .D_diffKS => true
          | .G_global => true
          | .M_positivity => true
        hasVerifiedHeightClosure := false }
  | .A6_ConnesScalingP1 =>
      { hasOrgan := fun
          | .B_base => true
          | .D_diffKS => true
          | .G_global => true
          | .M_positivity => true
        hasVerifiedHeightClosure := false }
  | .A7_External =>
      { hasOrgan := fun _ => false
        hasVerifiedHeightClosure := false }

/-- Structural four-organ blueprint for the four candidate common carriers `C1..C4`:
all four occupy the structural Venn intersection `B ∩ D ∩ G ∩ M`, while
verified global height closure remains open (`[bucket_3_open_debt]`). -/
def carrierProfile : CandidateCarrier → OrganProfile
  | .C1_Habiro =>
      { hasOrgan := fun _ => true, hasVerifiedHeightClosure := false }
  | .C2_SpectralTHH =>
      { hasOrgan := fun _ => true, hasVerifiedHeightClosure := false }
  | .C3_MetaplecticBost =>
      { hasOrgan := fun _ => true, hasVerifiedHeightClosure := false }
  | .C4_ScalingSiteP1 =>
      { hasOrgan := fun _ => true, hasVerifiedHeightClosure := false }

/-- Every audited archetype `A1..A7` either fails at least one structural organ
or lacks verified Diophantine height closure (`[accepted_limited_scope]`). -/
theorem archetype_lacks_verified_four_organ_closure (a : Archetype) :
    (∃ o : Organ, (archetypeProfile a).hasOrgan o = false) ∨
    (archetypeProfile a).hasVerifiedHeightClosure = false := by
  cases a
  · left; exact ⟨.G_global, rfl⟩
  · left; exact ⟨.G_global, rfl⟩
  · left; exact ⟨.B_base, rfl⟩
  · left; exact ⟨.M_positivity, rfl⟩
  · left; exact ⟨.B_base, rfl⟩
  · right; rfl
  · left; exact ⟨.B_base, rfl⟩

/-- No audited archetype `A1..A7` simultaneously satisfies all four structural
organs with verified Diophantine height closure (`[accepted_limited_scope]`). -/
theorem not_archetype_verified_four_organ_closure (a : Archetype) :
    ¬ ((∀ o : Organ, (archetypeProfile a).hasOrgan o = true) ∧
       (archetypeProfile a).hasVerifiedHeightClosure = true) := by
  rintro ⟨hOrg, hHt⟩
  rcases archetype_lacks_verified_four_organ_closure a with ⟨o, ho⟩ | hfalse
  · have := hOrg o
    rw [ho] at this
    cases this
  · rw [hfalse] at hHt
    cases hHt

/-- **Four-Organ Underdetermination** (`[accepted_limited_scope]`):
Satisfying the structural four-organ Venn checklist `B ∩ D ∩ G ∩ M` does not
uniquely collapse the candidate carrier: `C1_Habiro ≠ C2_SpectralTHH` (and
likewise `C3_MetaplecticBost`, `C4_ScalingSiteP1`) all satisfy the structural
organ checklist while remaining distinct carriers. -/
theorem four_organ_core_underdetermined :
    CandidateCarrier.C1_Habiro ≠ CandidateCarrier.C2_SpectralTHH ∧
    CandidateCarrier.C2_SpectralTHH ≠ CandidateCarrier.C3_MetaplecticBost ∧
    CandidateCarrier.C3_MetaplecticBost ≠ CandidateCarrier.C4_ScalingSiteP1 ∧
    (∀ o : Organ, (carrierProfile CandidateCarrier.C1_Habiro).hasOrgan o = true) ∧
    (∀ o : Organ, (carrierProfile CandidateCarrier.C2_SpectralTHH).hasOrgan o = true) ∧
    (∀ o : Organ, (carrierProfile CandidateCarrier.C3_MetaplecticBost).hasOrgan o = true) ∧
    (∀ o : Organ, (carrierProfile CandidateCarrier.C4_ScalingSiteP1).hasOrgan o = true) := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_⟩
  all_goals intro o; cases o <;> rfl

end InfoGeometry.Canonical.MetaplecticShtukaFourOrganAudit
