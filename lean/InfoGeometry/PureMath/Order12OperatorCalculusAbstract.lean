/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Synthesis.DrazinModularDerivationFormalization
import InfoGeometry.Analysis.NoncommBanachLogFrechetHessian
import InfoGeometry.Analysis.QuantumInfoFrechetCalculus
import InfoGeometry.OperatorAlgebra.BanachFrechetMaurerCartan
import InfoGeometry.Clifford.NeutralCotangentHamiltonian
import InfoGeometry.Geometry.CotangentLieForm
import InfoGeometry.Algebraic.OperatorModularForms
import InfoGeometry.OperatorAlgebra.InfiniteModularTomitaCocycle
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Basic.Complex.Basic

/-!
# Abstract Order 1–2 Noncommutative Operator Calculus

Ring-theoretic and Banach-algebraic formalization of all five Order 1–2 operator calculus
topics, matching the noncommutative algebraic discipline of
`InfoGeometry.Synthesis.DrazinModularDerivationFormalization` and reusing existing
repository Banach/Lie/C*-owners:

1. **Fréchet `Log` and Kubo–Mori–Bogoliubov `ℒ_X⁻¹`:**
   - Over `[Ring A]` (finite-parameter algebra, with no transcendental logarithm):
     exact first-order resolvent perturbation `(X + s + N)⁻¹` (`N U N = 0`) and
     resolvent commutator identity `[X, R V R] = R [X, V] R`.
   - Over `[NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [NormOneClass A]`:
     `duhamelDerivative (NormedSpace.log ρ) ∘L logFDeriv ρ = id`,
     `ℒ_X([log X, B]) = [X, B]`, and `[X, ℒ_X⁻¹(V)] = ℒ_X⁻¹([X, V])` on `‖X - 1‖ < 1`.
2. **Maurer–Cartan Soldering Form:**
   - Explicit `NoncommDerivation A` over `[Ring A]` (distinct from Mathlib's commutative
     `Derivation R A A`), left/right soldering `mcLeft ∂ g = g⁻¹ * ∂ g`,
     `mcRight ∂ g = ∂ g * g⁻¹`, exact Maurer–Cartan structure equations with `[∂₁, ∂₂]`,
     and `[StarRing A]` Gram pullback `X = g * star g ⇒ X⁻¹ * ∂ X = (star g)⁻¹ * (mcLeft ∂ g + star (mcLeft ∂ g)) * star g`.
3. **Para-Kähler Cotangent Lift `T*(G/H)`:**
   - Homogeneous splitting `𝔤 = 𝔥 ⊕ 𝔪` over `[CommRing R]`, isotropy `H`-equivariant
     cotangent lift on `𝔪 × (𝔪 →ₗ[R] R)`, preserving `ω_can`, `g_Para`, `K² = +1`,
     bi-Lagrangian isotropic subspaces, and KKS moment map.
4. **Tube-Domain Wirtinger Calculus `∂∂̄Ψ`:**
   - Complexified Wirtinger split `(∂_V, ∂̄_W)` on `Y = opIm Z` over
     `[Ring A] [StarRing A] [Algebra ℂ A]`, algebraic second variation
     `(1/4) Y⁻¹ V Y⁻¹ (star W)`, and exact noncommutative Cayley pullback.
5. **Tomita–Takesaki Modular Triple `(Δ, J, τ)`:**
   - Algebraic modular triple over `[Ring A] [StarRing A]` with cyclic `τ`,
     `J Δ J = Δ⁻¹`, abstract KMS identity `τ(ρ a b) = τ(ρ b Δ(a))`,
     generator derivation `δ_K(a) = [K, a]`, and resolvent commutation.

## Epistemic Audit Policy (Bucket 1/2 vs. Bucket 3 Quarantine)
- Bucket 1 (textbook noncommutative operator calculus, Maurer–Cartan, Para-Kähler
  cotangent geometry, Wirtinger calculus, Tomita–Takesaki KMS identities) and
  Bucket 2 (Drazin index-2 perturbation, Schur–Sylvester/Ozaki-II, dual-number
  quasi-modular derivation) are kept strictly literal and kernel-checked.
- Bucket 3 overstated analogies are quarantined and NOT claimed: Ozaki-II CRT is
  not a Narain lattice or Cantor fractal; nilpotent `N_rad` is not Penrose's `I_{αβ}`
  and does not derive `ds²`, `c`, or particle masses; compact `su(3)` does not embed
  in `so(5,5)`; associative CAR/Clifford algebras suffice for `[g₁, g₁] = g₂`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter
open scoped Interval Topology

namespace InfoGeometry.PureMath.Order12OperatorCalculusAbstract

section Topic1RingResolvent

variable {A : Type*} [Ring A]

/-- Noncommutative first-order resolvent remainder for `(X + s + N)` given a two-sided
inverse `U` of `(X + s)`: `(U - U * N * U) * (X + s + N) = 1 - (U * N)^2`. -/
theorem noncomm_resolvent_perturb_remainder (X s N U : A)
    (hUL : U * (X + s) = 1) :
    (U - U * N * U) * (X + s + N) = 1 - (U * N) ^ 2 := by
  simpa only [one_mul, add_assoc] using
    InfoGeometry.Synthesis.DrazinModularDerivation.noncomm_first_order_inv_remainder
      (1 : A) s X N U (by simpa only [one_mul] using hUL)

/-- Exact first-order perturbed resolvent inverse on the left when `N * U * N = 0`. -/
theorem noncomm_resolvent_perturb_left (X s N U : A)
    (hUL : U * (X + s) = 1) (hNUN : N * U * N = 0) :
    (U - U * N * U) * (X + s + N) = 1 := by
  simpa only [one_mul, add_assoc] using
    InfoGeometry.Synthesis.DrazinModularDerivation.noncomm_first_order_inv_exact
      (1 : A) s X N U (by simpa only [one_mul] using hUL) hNUN (Commute.one_left N)

/-- Exact first-order perturbed resolvent inverse on the right when `N * U * N = 0`. -/
theorem noncomm_resolvent_perturb_right (X s N U : A)
    (hUR : (X + s) * U = 1) (hNUN : N * U * N = 0) :
    (X + s + N) * (U - U * N * U) = 1 := by
  have hsq : (N * U) ^ 2 = 0 := by
    calc
      (N * U) ^ 2 = (N * U) * (N * U) := sq (N * U)
      _ = (N * U * N) * U := by noncomm_ring
      _ = 0 := by rw [hNUN, zero_mul]
  calc
    (X + s + N) * (U - U * N * U)
        = (X + s) * U + N * U - ((X + s) * U) * (N * U) - (N * U) ^ 2 := by
          rw [sq]; noncomm_ring
    _ = 1 + N * U - 1 * (N * U) - 0 := by rw [hUR, hsq]
    _ = 1 := by noncomm_ring

/-- Any two-sided inverse `R` of `X + s` commutes with `X` whenever `s` commutes with `X`. -/
theorem commute_resolvent_of_commute (X s R : A)
    (hRL : R * (X + s) = 1) (hRR : (X + s) * R = 1) (hXs : Commute X s) :
    Commute X R := by
  have hCommAdd : Commute (X + s) X := (Commute.refl X).add_left hXs.symm
  change X * R = R * X
  calc
    X * R = (R * (X + s)) * (X * R) := by rw [hRL, one_mul]
    _ = R * ((X + s) * X) * R := by noncomm_ring
    _ = R * (X * (X + s)) * R := by rw [hCommAdd.eq]
    _ = R * X * ((X + s) * R) := by noncomm_ring
    _ = R * X := by rw [hRR, mul_one]

/-- **Ring-Theoretic Resolvent Commutator Identity:**
`[X, R V R] = R [X, V] R` whenever `R = (X + s)⁻¹` and `[X, s] = 0`. -/
theorem resolvent_commutator_identity (X s R V : A)
    (hRL : R * (X + s) = 1) (hRR : (X + s) * R = 1) (hXs : Commute X s) :
    X * (R * V * R) - (R * V * R) * X = R * (X * V - V * X) * R := by
  have hXR : Commute X R := commute_resolvent_of_commute X s R hRL hRR hXs
  calc
    X * (R * V * R) - (R * V * R) * X
        = (X * R) * V * R - R * V * (R * X) := by noncomm_ring
    _ = (R * X) * V * R - R * V * (X * R) := by rw [hXR.eq]
    _ = R * (X * V - V * X) * R := by noncomm_ring

/-- Central scalar specialization of `resolvent_commutator_identity` over `[Algebra R0 A]`. -/
theorem resolvent_commutator_algebra {R0 : Type*} [CommRing R0] [Algebra R0 A]
    (X R V : A) (r : R0)
    (hRL : R * (X + algebraMap R0 A r) = 1)
    (hRR : (X + algebraMap R0 A r) * R = 1) :
    X * (R * V * R) - (R * V * R) * X = R * (X * V - V * X) * R :=
  resolvent_commutator_identity X (algebraMap R0 A r) R V hRL hRR (Algebra.commute_algebraMap_right r X)

end Topic1RingResolvent

section Topic1BanachKuboMori

open InfoGeometry.Analysis.NoncommBanachLogFrechetHessian
open InfoGeometry.Analysis.QuantumInfoFrechetCalculus
open InfoGeometry.OperatorAlgebra

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [NormOneClass A]

/-- Right-inverse law `duhamelDerivative (log ρ) ∘L logFDeriv ρ = id` on `‖ρ - 1‖ < 1`. -/
theorem banach_duhamel_comp_logFDeriv_eq_id {ρ : A} (hρ : ‖ρ - 1‖ < 1) :
    (duhamelDerivative (NormedSpace.log ρ)).comp (logFDeriv ρ) = ContinuousLinearMap.id ℝ A :=
  duhamelDerivative_comp_logFDeriv hρ

omit [NormOneClass A] in
/-- **Duhamel Commutator Identity (`ℒ_{exp H}([H, B]) = [exp H, B]`):**
In any complete noncommutative real Banach algebra, integrating
`d/dt [exp((1 - t) H) B exp(t H)] = -exp((1 - t) H) [H, B] exp(t H)` yields
`duhamelDerivative H (H * B - B * H) = exp H * B - B * exp H`. -/
theorem duhamelDerivative_commutator (H B : A) :
    duhamelDerivative H (H * B - B * H) =
      NormedSpace.exp H * B - B * NormedSpace.exp H := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  let F : ℝ → A := fun t => NormedSpace.exp ((1 - t) • H) * B * NormedSpace.exp (t • H)
  have hF_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F
        (-(NormedSpace.exp ((1 - t) • H) * (H * B - B * H) * NormedSpace.exp (t • H))) t := by
    intro t _
    have hexp1 : HasDerivAt (fun s : ℝ => NormedSpace.exp ((1 - s) • H))
        (NormedSpace.exp ((1 - t) • H) * (-H)) t := by
      have hsub : HasDerivAt (fun s : ℝ => 1 - s) (-1 : ℝ) t := (hasDerivAt_id' t).const_sub 1
      have hcomp := ((hasStrictDerivAt_exp_smul_const H (1 - t)).hasDerivAt).scomp t hsub
      simpa [Function.comp_def, neg_one_smul, mul_neg] using hcomp
    have hexp2 : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • H))
        (NormedSpace.exp (t • H) * H) t :=
      (hasStrictDerivAt_exp_smul_const H t).hasDerivAt
    have hmul1 : HasDerivAt (fun s : ℝ => NormedSpace.exp ((1 - s) • H) * B)
        ((NormedSpace.exp ((1 - t) • H) * (-H)) * B) t :=
      hexp1.mul_const B
    have hmul2 : HasDerivAt F
        (((NormedSpace.exp ((1 - t) • H) * (-H)) * B) * NormedSpace.exp (t • H) +
          (NormedSpace.exp ((1 - t) • H) * B) * (NormedSpace.exp (t • H) * H)) t :=
      hmul1.mul hexp2
    have hcomm2 : Commute (NormedSpace.exp (t • H)) H :=
      ((Commute.refl H).smul_left t).exp_left
    refine hmul2.congr_deriv ?_
    calc
      ((NormedSpace.exp ((1 - t) • H) * (-H)) * B) * NormedSpace.exp (t • H) +
          (NormedSpace.exp ((1 - t) • H) * B) * (NormedSpace.exp (t • H) * H)
          = -NormedSpace.exp ((1 - t) • H) * H * B * NormedSpace.exp (t • H) +
              NormedSpace.exp ((1 - t) • H) * B * (H * NormedSpace.exp (t • H)) := by
            rw [← hcomm2.eq]; noncomm_ring
      _ = -(NormedSpace.exp ((1 - t) • H) * (H * B - B * H) * NormedSpace.exp (t • H)) := by
            noncomm_ring
  have hCont : Continuous (fun t : ℝ =>
      NormedSpace.exp ((1 - t) • H) * (H * B - B * H) * NormedSpace.exp (t • H)) := by
    fun_prop
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
    (hCont.neg.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_neg] at hFTC
  have hF0 : F 0 = NormedSpace.exp H * B := by
    simp [F, zero_smul, one_smul, NormedSpace.exp_zero]
  have hF1 : F 1 = B * NormedSpace.exp H := by
    simp [F, sub_self, zero_smul, one_smul, NormedSpace.exp_zero]
  rw [duhamelDerivative_apply_integral]
  have hneg := congrArg Neg.neg hFTC
  simp only [neg_neg, hF1, hF0] at hneg
  calc
    (∫ t in (0 : ℝ)..1, NormedSpace.exp ((1 - t) • H) * (H * B - B * H) * NormedSpace.exp (t • H))
        = -(B * NormedSpace.exp H - NormedSpace.exp H * B) := hneg
    _ = NormedSpace.exp H * B - B * NormedSpace.exp H := by noncomm_ring

omit [NormOneClass A] in
/-- **Banach Kubo–Mori Commutator Law (`ℒ_X([log X, B]) = [X, B]`):**
For every `X` in `‖X - 1‖ < 1` and every `B : A`,
`duhamelDerivative (NormedSpace.log X) [NormedSpace.log X, B] = [X, B]`. -/
theorem banach_kubo_mori_commutator {X : A} (hX : ‖X - 1‖ < 1) (B : A) :
    duhamelDerivative (NormedSpace.log X) (NormedSpace.log X * B - B * NormedSpace.log X) =
      X * B - B * X := by
  have hexp : NormedSpace.exp (NormedSpace.log X) = X := by
    simpa [add_sub_cancel] using InfoGeometry.Topology.NoncommBanachExpComponent.exp_log_one_add hX
  rw [duhamelDerivative_commutator (NormedSpace.log X) B, hexp]

omit [CompleteSpace A] [NormOneClass A] in
private lemma norm_smul_lt_one_uIcc_abs {x : A} (hx : ‖x‖ < 1) {t : ℝ}
    (ht : t ∈ Set.uIcc (0 : ℝ) 1) : ‖t • x‖ < 1 := by
  rw [Set.uIcc_of_le zero_le_one] at ht
  have ht_abs : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
  calc
    ‖t • x‖ = |t| * ‖x‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right ht_abs (norm_nonneg x)
    _ = ‖x‖ := one_mul _
    _ < 1 := hx

omit [NormOneClass A] in
private lemma continuousOn_ringInverse_ball_abs {x : A} (hx : ‖x‖ < 1) :
    ContinuousOn (fun t : ℝ => Ring.inverse (1 + t • x)) (Set.uIcc (0 : ℝ) 1) := by
  intro t ht
  have ht_norm : ‖t • x‖ < 1 := norm_smul_lt_one_uIcc_abs hx ht
  have hContInv : ContinuousAt Ring.inverse (1 + t • x) := by
    simpa [coe_unitOneAdd] using NormedRing.inverse_continuousAt (unitOneAdd ht_norm)
  have hContLine : ContinuousAt (fun s : ℝ => 1 + s • x) t :=
    continuousAt_const.add (continuousAt_id.smul continuousAt_const)
  exact (ContinuousAt.comp (g := Ring.inverse) (f := fun s : ℝ => 1 + s • x)
    hContInv hContLine).continuousWithinAt

omit [NormOneClass A] in
private lemma intervalIntegrable_logFDeriv_abs {a : A} (ha : ‖a - 1‖ < 1) :
    IntervalIntegrable
      (fun t : ℝ =>
        ContinuousLinearMap.mulLeftRight ℝ A
          (Ring.inverse (1 + t • (a - 1))) (Ring.inverse (1 + t • (a - 1))))
      volume 0 1 := by
  have hseg := continuousOn_ringInverse_ball_abs ha
  have hL : ContinuousOn
      (fun t : ℝ => ContinuousLinearMap.mulLeftRight ℝ A (Ring.inverse (1 + t • (a - 1))))
      (Set.uIcc (0 : ℝ) 1) :=
    (ContinuousLinearMap.mulLeftRight ℝ A).continuous.comp_continuousOn hseg
  exact (ContinuousOn.clm_apply hL hseg).intervalIntegrable

omit [NormOneClass A] in
private lemma intervalIntegrable_logFDeriv_apply_abs {a v : A} (ha : ‖a - 1‖ < 1) :
    IntervalIntegrable
      (fun t : ℝ => Ring.inverse (1 + t • (a - 1)) * v * Ring.inverse (1 + t • (a - 1)))
      volume 0 1 := by
  have hseg := continuousOn_ringInverse_ball_abs ha
  exact ((hseg.mul continuousOn_const).mul hseg).intervalIntegrable

omit [NormOneClass A] in
/-- **Banach `ℒ_X⁻¹` Commutator Equivariance (`[X, ℒ_X⁻¹(V)] = ℒ_X⁻¹([X, V])`):**
For every `X` in `‖X - 1‖ < 1` and every `V : A`,
`X * logFDeriv X V - logFDeriv X V * X = logFDeriv X (X * V - V * X)`. -/
theorem banach_logFDeriv_commutator {X : A} (hX : ‖X - 1‖ < 1) (V : A) :
    X * logFDeriv X V - logFDeriv X V * X = logFDeriv X (X * V - V * X) := by
  let L_X : A →L[ℝ] A := ContinuousLinearMap.mul ℝ A X
  let R_X : A →L[ℝ] A := (ContinuousLinearMap.mul ℝ A).flip X
  have hintV := intervalIntegrable_logFDeriv_apply_abs (v := V) hX
  have hL : X * logFDeriv X V =
      ∫ t in (0 : ℝ)..1,
        X * (Ring.inverse (1 + t • (X - 1)) * V * Ring.inverse (1 + t • (X - 1))) := by
    rw [logFDeriv, ContinuousLinearMap.intervalIntegral_apply (intervalIntegrable_logFDeriv_abs hX) V]
    simp only [ContinuousLinearMap.mulLeftRight_apply]
    change L_X (∫ t in (0 : ℝ)..1, _) = _
    exact (L_X.intervalIntegral_comp_comm hintV).symm
  have hR : logFDeriv X V * X =
      ∫ t in (0 : ℝ)..1,
        (Ring.inverse (1 + t • (X - 1)) * V * Ring.inverse (1 + t • (X - 1))) * X := by
    rw [logFDeriv, ContinuousLinearMap.intervalIntegral_apply (intervalIntegrable_logFDeriv_abs hX) V]
    simp only [ContinuousLinearMap.mulLeftRight_apply]
    change R_X (∫ t in (0 : ℝ)..1, _) = _
    exact (R_X.intervalIntegral_comp_comm hintV).symm
  have hsub_int : X * logFDeriv X V - logFDeriv X V * X =
      ∫ t in (0 : ℝ)..1,
        (X * (Ring.inverse (1 + t • (X - 1)) * V * Ring.inverse (1 + t • (X - 1))) -
         (Ring.inverse (1 + t • (X - 1)) * V * Ring.inverse (1 + t • (X - 1))) * X) := by
    have hseg := continuousOn_ringInverse_ball_abs hX
    have hcontV : ContinuousOn
        (fun t : ℝ => Ring.inverse (1 + t • (X - 1)) * V * Ring.inverse (1 + t • (X - 1)))
        (Set.uIcc (0 : ℝ) 1) :=
      (hseg.mul continuousOn_const).mul hseg
    have hL_int : IntervalIntegrable
        (fun t : ℝ => L_X (Ring.inverse (1 + t • (X - 1)) * V * Ring.inverse (1 + t • (X - 1))))
        volume 0 1 :=
      (L_X.continuous.comp_continuousOn hcontV).intervalIntegrable
    have hR_int : IntervalIntegrable
        (fun t : ℝ => R_X (Ring.inverse (1 + t • (X - 1)) * V * Ring.inverse (1 + t • (X - 1))))
        volume 0 1 :=
      (R_X.continuous.comp_continuousOn hcontV).intervalIntegrable
    rw [hL, hR]
    exact (intervalIntegral.integral_sub hL_int hR_int).symm
  rw [hsub_int, logFDeriv, ContinuousLinearMap.intervalIntegral_apply
    (intervalIntegrable_logFDeriv_abs hX) (X * V - V * X)]
  simp only [ContinuousLinearMap.mulLeftRight_apply]
  refine intervalIntegral.integral_congr fun t ht => ?_
  have ht_norm : ‖t • (X - 1)‖ < 1 := norm_smul_lt_one_uIcc_abs hX ht
  have hu : IsUnit (1 + t • (X - 1)) := isUnit_one_add_of_norm_lt_one ht_norm
  have hcomm_add : Commute X (1 + t • (X - 1)) :=
    (Commute.one_right X).add_right (((Commute.refl X).sub_right (Commute.one_right X)).smul_right t)
  have hcomm_inv : Commute X (Ring.inverse (1 + t • (X - 1))) := by
    have hL1 : Ring.inverse (1 + t • (X - 1)) * (1 + t • (X - 1)) = 1 :=
      Ring.inverse_mul_cancel _ hu
    have hR1 : (1 + t • (X - 1)) * Ring.inverse (1 + t • (X - 1)) = 1 :=
      Ring.mul_inverse_cancel _ hu
    change X * Ring.inverse (1 + t • (X - 1)) = Ring.inverse (1 + t • (X - 1)) * X
    calc
      X * Ring.inverse (1 + t • (X - 1))
          = (Ring.inverse (1 + t • (X - 1)) * (1 + t • (X - 1))) * X *
              Ring.inverse (1 + t • (X - 1)) := by rw [hL1, one_mul]
      _ = Ring.inverse (1 + t • (X - 1)) * ((1 + t • (X - 1)) * X) *
            Ring.inverse (1 + t • (X - 1)) := by noncomm_ring
      _ = Ring.inverse (1 + t • (X - 1)) * (X * (1 + t • (X - 1))) *
            Ring.inverse (1 + t • (X - 1)) := by rw [hcomm_add.eq]
      _ = Ring.inverse (1 + t • (X - 1)) * X *
            ((1 + t • (X - 1)) * Ring.inverse (1 + t • (X - 1))) := by noncomm_ring
      _ = Ring.inverse (1 + t • (X - 1)) * X := by rw [hR1, mul_one]
  calc
    X * (Ring.inverse (1 + t • (X - 1)) * V * Ring.inverse (1 + t • (X - 1))) -
        (Ring.inverse (1 + t • (X - 1)) * V * Ring.inverse (1 + t • (X - 1))) * X
        = (X * Ring.inverse (1 + t • (X - 1))) * V * Ring.inverse (1 + t • (X - 1)) -
          Ring.inverse (1 + t • (X - 1)) * V * (Ring.inverse (1 + t • (X - 1)) * X) := by
            noncomm_ring
    _ = (Ring.inverse (1 + t • (X - 1)) * X) * V * Ring.inverse (1 + t • (X - 1)) -
        Ring.inverse (1 + t • (X - 1)) * V * (X * Ring.inverse (1 + t • (X - 1))) := by
          rw [hcomm_inv.eq]
    _ = Ring.inverse (1 + t • (X - 1)) * (X * V - V * X) * Ring.inverse (1 + t • (X - 1)) := by
          noncomm_ring

/-- On `‖NormedSpace.log X‖ < Real.log 2` and `‖X - 1‖ < 1`, `logFDeriv X` maps `[X, B]`
back to `[log X, B]`. -/
theorem banach_logFDeriv_commutator_log {X : A} (hX : ‖X - 1‖ < 1)
    (hLog : ‖NormedSpace.log X‖ < Real.log 2) (B : A) :
    logFDeriv X (X * B - B * X) = NormedSpace.log X * B - B * NormedSpace.log X := by
  rw [← banach_kubo_mori_commutator hX B]
  have hcomp := logFDeriv_comp_duhamelDerivative hLog
  have hexp : NormedSpace.exp (NormedSpace.log X) = X := by
    simpa [add_sub_cancel] using InfoGeometry.Topology.NoncommBanachExpComponent.exp_log_one_add hX
  rw [hexp] at hcomp
  exact congrArg (fun T : A →L[ℝ] A => T (NormedSpace.log X * B - B * NormedSpace.log X)) hcomp

end Topic1BanachKuboMori

section Topic2MaurerCartanSoldering

/-- Explicit noncommutative ring derivation over `[Ring A]` (distinct from Mathlib's
commutative `Derivation R A A`): an additive map satisfying the Leibniz rule
`∂ (x * y) = ∂ x * y + x * ∂ y`. -/
structure NoncommDerivation (A : Type*) [Ring A] where
  toFun : A → A
  map_add' : ∀ x y : A, toFun (x + y) = toFun x + toFun y
  map_leibniz' : ∀ x y : A, toFun (x * y) = toFun x * y + x * toFun y

namespace NoncommDerivation

variable {A : Type*} [Ring A]

instance : CoeFun (NoncommDerivation A) (fun _ => A → A) where
  coe := NoncommDerivation.toFun

@[ext]
theorem ext {D₁ D₂ : NoncommDerivation A} (h : ∀ x : A, D₁ x = D₂ x) : D₁ = D₂ := by
  cases D₁; cases D₂; simp only [mk.injEq]; exact funext h

theorem map_add (D : NoncommDerivation A) (x y : A) : D (x + y) = D x + D y :=
  D.map_add' x y

theorem map_leibniz (D : NoncommDerivation A) (x y : A) : D (x * y) = D x * y + x * D y :=
  D.map_leibniz' x y

theorem map_zero (D : NoncommDerivation A) : D 0 = 0 := by
  have h := D.map_add 0 0
  rw [add_zero] at h
  have h' := congrArg (fun x => x - D 0) h
  simpa using h'.symm

theorem map_one (D : NoncommDerivation A) : D 1 = 0 := by
  have h := D.map_leibniz 1 1
  rw [one_mul, mul_one] at h
  have h' := congrArg (fun x => x - D 1) h
  simpa using h'.symm

theorem map_neg (D : NoncommDerivation A) (x : A) : D (-x) = -D x := by
  have h := D.map_add x (-x)
  rw [add_neg_cancel, D.map_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

theorem map_sub (D : NoncommDerivation A) (x y : A) : D (x - y) = D x - D y := by
  rw [sub_eq_add_neg, D.map_add, D.map_neg, ← sub_eq_add_neg]

/-- Derivative of a unit inverse: `D (g⁻¹) = -g⁻¹ * D g * g⁻¹`. -/
theorem map_inv_unit (D : NoncommDerivation A) (g : Aˣ) :
    D (↑g⁻¹ : A) = -(↑g⁻¹ : A) * D (g : A) * (↑g⁻¹ : A) := by
  have h := D.map_leibniz (↑g⁻¹ : A) (g : A)
  rw [Units.inv_mul, D.map_one] at h
  have h1 : D (↑g⁻¹ : A) * (g : A) = -(↑g⁻¹ : A) * D (g : A) := by
    have := eq_neg_of_add_eq_zero_left h.symm
    simpa [neg_mul] using this
  calc
    D (↑g⁻¹ : A) = D (↑g⁻¹ : A) * ((g : A) * (↑g⁻¹ : A)) := by rw [Units.mul_inv, mul_one]
    _ = (D (↑g⁻¹ : A) * (g : A)) * (↑g⁻¹ : A) := by noncomm_ring
    _ = -(↑g⁻¹ : A) * D (g : A) * (↑g⁻¹ : A) := by rw [h1]

/-- Lie commutator `[D₁, D₂](x) = D₁ (D₂ x) - D₂ (D₁ x)` of two noncommutative derivations. -/
def commutator (D₁ D₂ : NoncommDerivation A) : NoncommDerivation A where
  toFun x := D₁ (D₂ x) - D₂ (D₁ x)
  map_add' x y := by
    rw [D₂.map_add, D₁.map_add, D₁.map_add, D₂.map_add]
    abel
  map_leibniz' x y := by
    rw [D₂.map_leibniz, D₁.map_add, D₁.map_leibniz, D₁.map_leibniz]
    rw [D₁.map_leibniz, D₂.map_add, D₂.map_leibniz, D₂.map_leibniz]
    noncomm_ring

@[simp]
theorem commutator_apply (D₁ D₂ : NoncommDerivation A) (x : A) :
    commutator D₁ D₂ x = D₁ (D₂ x) - D₂ (D₁ x) := rfl

end NoncommDerivation

section SolderingAndStructureEq

variable {A : Type*} [Ring A]

/-- Left Maurer–Cartan soldering 1-form on `Aˣ`: `ω_L(D, g) = g⁻¹ * D g`. -/
def mcLeft (D : NoncommDerivation A) (g : Aˣ) : A :=
  (↑g⁻¹ : A) * D (g : A)

/-- Right Maurer–Cartan soldering 1-form on `Aˣ`: `ω_R(D, g) = D g * g⁻¹`. -/
def mcRight (D : NoncommDerivation A) (g : Aˣ) : A :=
  D (g : A) * (↑g⁻¹ : A)

/-- Cocycle product rule for `mcLeft D (h * g)`. -/
theorem mcLeft_mul (D : NoncommDerivation A) (h g : Aˣ) :
    mcLeft D (h * g) = (↑g⁻¹ : A) * mcLeft D h * (g : A) + mcLeft D g := by
  unfold mcLeft
  rw [mul_inv_rev, Units.val_mul, Units.val_mul, D.map_leibniz]
  calc
    ((↑g⁻¹ : A) * (↑h⁻¹ : A)) * (D (h : A) * (g : A) + (h : A) * D (g : A))
        = (↑g⁻¹ : A) * ((↑h⁻¹ : A) * D (h : A)) * (g : A) +
          (↑g⁻¹ : A) * ((↑h⁻¹ : A) * (h : A)) * D (g : A) := by noncomm_ring
    _ = (↑g⁻¹ : A) * ((↑h⁻¹ : A) * D (h : A)) * (g : A) + (↑g⁻¹ : A) * D (g : A) := by
          rw [Units.inv_mul, mul_one]

/-- Left-invariance of `mcLeft` under constant left translation (`D h = 0`). -/
theorem mcLeft_left_invariant (D : NoncommDerivation A) {h : Aˣ} (hh : D (h : A) = 0)
    (g : Aˣ) :
    mcLeft D (h * g) = mcLeft D g := by
  rw [mcLeft_mul]
  simp [mcLeft, hh]

/-- Cocycle product rule for `mcRight D (g * h)`. -/
theorem mcRight_mul (D : NoncommDerivation A) (g h : Aˣ) :
    mcRight D (g * h) = mcRight D g + (g : A) * mcRight D h * (↑g⁻¹ : A) := by
  unfold mcRight
  rw [mul_inv_rev, Units.val_mul, Units.val_mul, D.map_leibniz]
  calc
    (D (g : A) * (h : A) + (g : A) * D (h : A)) * ((↑h⁻¹ : A) * (↑g⁻¹ : A))
        = D (g : A) * ((h : A) * (↑h⁻¹ : A)) * (↑g⁻¹ : A) +
          (g : A) * (D (h : A) * (↑h⁻¹ : A)) * (↑g⁻¹ : A) := by noncomm_ring
    _ = D (g : A) * (↑g⁻¹ : A) + (g : A) * (D (h : A) * (↑h⁻¹ : A)) * (↑g⁻¹ : A) := by
          rw [Units.mul_inv, mul_one]

/-- Right-invariance of `mcRight` under constant right translation (`D h = 0`). -/
theorem mcRight_right_invariant (D : NoncommDerivation A) (g : Aˣ) {h : Aˣ}
    (hh : D (h : A) = 0) :
    mcRight D (g * h) = mcRight D g := by
  rw [mcRight_mul]
  simp [mcRight, hh]

/-- **Exact Noncommutative Left Maurer–Cartan Structure Equation:**
`D₁ (mcLeft D₂ g) - D₂ (mcLeft D₁ g) + [mcLeft D₁ g, mcLeft D₂ g] - mcLeft [D₁, D₂] g = 0`. -/
theorem mcLeft_maurerCartan_eq (D₁ D₂ : NoncommDerivation A) (g : Aˣ) :
    D₁ (mcLeft D₂ g) - D₂ (mcLeft D₁ g) +
        (mcLeft D₁ g * mcLeft D₂ g - mcLeft D₂ g * mcLeft D₁ g) -
        mcLeft (NoncommDerivation.commutator D₁ D₂) g = 0 := by
  unfold mcLeft
  rw [D₁.map_leibniz, D₂.map_leibniz, D₁.map_inv_unit, D₂.map_inv_unit,
      NoncommDerivation.commutator_apply]
  noncomm_ring

/-- **Exact Noncommutative Right Maurer–Cartan Structure Equation:**
`D₁ (mcRight D₂ g) - D₂ (mcRight D₁ g) - [mcRight D₁ g, mcRight D₂ g] - mcRight [D₁, D₂] g = 0`. -/
theorem mcRight_maurerCartan_eq (D₁ D₂ : NoncommDerivation A) (g : Aˣ) :
    D₁ (mcRight D₂ g) - D₂ (mcRight D₁ g) -
        (mcRight D₁ g * mcRight D₂ g - mcRight D₂ g * mcRight D₁ g) -
        mcRight (NoncommDerivation.commutator D₁ D₂) g = 0 := by
  unfold mcRight
  rw [D₁.map_leibniz, D₂.map_leibniz, D₁.map_inv_unit, D₂.map_inv_unit,
      NoncommDerivation.commutator_apply]
  noncomm_ring

end SolderingAndStructureEq

section StarGramPullback

variable {A : Type*} [Ring A] [StarRing A]

/-- Star of a unit `g : Aˣ` as a unit in `Aˣ`. -/
def starUnit (g : Aˣ) : Aˣ where
  val := star (g : A)
  inv := star (↑g⁻¹ : A)
  val_inv := by rw [← star_mul, Units.inv_mul, star_one]
  inv_val := by rw [← star_mul, Units.mul_inv, star_one]

@[simp]
lemma starUnit_val (g : Aˣ) : (starUnit g : A) = star (g : A) := rfl

@[simp]
lemma starUnit_inv (g : Aˣ) : (↑(starUnit g)⁻¹ : A) = star (↑g⁻¹ : A) := rfl

/-- **Quotient Gram Pullback Identity over `[Ring A] [StarRing A]`:**
For `X = g * star g` and a star-preserving derivation `D` (`D (star x) = star (D x)`),
`X⁻¹ * D X = (star g)⁻¹ * (mcLeft D g + star (mcLeft D g)) * star g`. -/
theorem mcLeft_gram_pullback (D : NoncommDerivation A)
    (hstar : ∀ x : A, D (star x) = star (D x)) (g : Aˣ) :
    mcLeft D (g * starUnit g) =
      (↑(starUnit g)⁻¹ : A) * (mcLeft D g + star (mcLeft D g)) * star (g : A) := by
  unfold mcLeft
  rw [mul_inv_rev, Units.val_mul, Units.val_mul, starUnit_val, starUnit_inv, D.map_leibniz, hstar]
  have hstar_mc : star ((↑g⁻¹ : A) * D (g : A)) = star (D (g : A)) * star (↑g⁻¹ : A) :=
    star_mul _ _
  have hmul : star (↑g⁻¹ : A) * star (g : A) = 1 := by
    rw [← star_mul, Units.mul_inv, star_one]
  calc
    (star (↑g⁻¹ : A) * (↑g⁻¹ : A)) * (D (g : A) * star (g : A) + (g : A) * star (D (g : A)))
        = star (↑g⁻¹ : A) * ((↑g⁻¹ : A) * D (g : A)) * star (g : A) +
          star (↑g⁻¹ : A) * ((↑g⁻¹ : A) * (g : A)) * star (D (g : A)) := by noncomm_ring
    _ = star (↑g⁻¹ : A) * ((↑g⁻¹ : A) * D (g : A)) * star (g : A) +
          star (↑g⁻¹ : A) * star (D (g : A)) * (star (↑g⁻¹ : A) * star (g : A)) := by
          rw [Units.inv_mul, mul_one, hmul, mul_one]
    _ = star (↑g⁻¹ : A) * ((↑g⁻¹ : A) * D (g : A) + star ((↑g⁻¹ : A) * D (g : A))) *
          star (g : A) := by
          rw [hstar_mc]; noncomm_ring

end StarGramPullback

section BanachMaurerCartanBridge

open InfoGeometry.OperatorAlgebra.BanachFrechetMaurerCartan

/-- Directional evaluation of `BanachFrechetMaurerCartan.maurerCartanForm` matches
the abstract structural equation `maurerCartan_structural_equation`. -/
theorem banach_maurerCartan_bridge {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (x : Aˣ) (u v : A) :
    maurerCartanExteriorDeriv x u v +
      (maurerCartanForm x u * maurerCartanForm x v -
       maurerCartanForm x v * maurerCartanForm x u) = 0 :=
  maurerCartan_structural_equation x u v

end BanachMaurerCartanBridge

end Topic2MaurerCartanSoldering

section Topic3ParaKahlerCotangentLift

/-- Algebraic homogeneous splitting `𝔤 = 𝔥 ⊕ 𝔪` over `[CommRing R]` via direct-sum
inclusions and projections. -/
structure HomogeneousSplitting (R 𝔤 𝔥 𝔪 : Type*) [CommRing R]
    [AddCommGroup 𝔤] [Module R 𝔤]
    [AddCommGroup 𝔥] [Module R 𝔥]
    [AddCommGroup 𝔪] [Module R 𝔪] where
  inclH : 𝔥 →ₗ[R] 𝔤
  inclM : 𝔪 →ₗ[R] 𝔤
  projH : 𝔤 →ₗ[R] 𝔥
  projM : 𝔤 →ₗ[R] 𝔪
  projH_inclH : ∀ ξ : 𝔥, projH (inclH ξ) = ξ
  projM_inclM : ∀ v : 𝔪, projM (inclM v) = v
  projH_inclM : ∀ v : 𝔪, projH (inclM v) = 0
  projM_inclH : ∀ ξ : 𝔥, projM (inclH ξ) = 0
  split_eq : ∀ x : 𝔤, inclH (projH x) + inclM (projM x) = x

/-- Cotangent bundle fiber `T*_x(G/H) ≅ 𝔪 × 𝔪*` over `[CommRing R]`. -/
abbrev CotangentCarrier (R 𝔪 : Type*) [CommRing R] [AddCommGroup 𝔪] [Module R 𝔪] : Type _ :=
  𝔪 × (𝔪 →ₗ[R] R)

section CotangentGeometry

variable {R 𝔪 : Type*} [CommRing R] [AddCommGroup 𝔪] [Module R 𝔪]

/-- Canonical symplectic form on `𝔪 × 𝔪*`: `ω_can((v₁, α₁), (v₂, α₂)) = α₂(v₁) - α₁(v₂)`. -/
def omegaCan (z w : CotangentCarrier R 𝔪) : R :=
  w.2 z.1 - z.2 w.1

/-- Canonical neutral Para-Kähler metric on `𝔪 × 𝔪*`: `g_Para((v₁, α₁), (v₂, α₂)) = α₂(v₁) + α₁(v₂)`. -/
def gPara (z w : CotangentCarrier R 𝔪) : R :=
  w.2 z.1 + z.2 w.1

/-- Para-complex involution `K(v, α) = (v, -α)` (`K² = +1`). -/
def paraInvolution (R 𝔪 : Type*) [CommRing R] [AddCommGroup 𝔪] [Module R 𝔪] :
    CotangentCarrier R 𝔪 →ₗ[R] CotangentCarrier R 𝔪 where
  toFun z := (z.1, -z.2)
  map_add' z w := Prod.ext rfl (by ext v; simp [add_comm])
  map_smul' r z := Prod.ext rfl (by ext v; simp)

@[simp]
lemma paraInvolution_apply (z : CotangentCarrier R 𝔪) :
    paraInvolution R 𝔪 z = (z.1, -z.2) := rfl

/-- Para-complex involutivity `K² = +id`. -/
theorem paraInvolution_sq (z : CotangentCarrier R 𝔪) :
    paraInvolution R 𝔪 (paraInvolution R 𝔪 z) = z :=
  Prod.ext rfl (neg_neg z.2)

/-- Para-Kähler compatibility triad on `CotangentCarrier R 𝔪`. -/
theorem paraKahler_cotangent_triad (z w : CotangentCarrier R 𝔪) :
    omegaCan z w = -omegaCan w z ∧
    gPara z w = gPara w z ∧
    gPara (paraInvolution R 𝔪 z) w = omegaCan z w ∧
    gPara (paraInvolution R 𝔪 z) w + gPara z (paraInvolution R 𝔪 w) = 0 ∧
    omegaCan (paraInvolution R 𝔪 z) (paraInvolution R 𝔪 w) = -omegaCan z w := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold omegaCan; ring
  · unfold gPara; ring
  · unfold gPara omegaCan; simp; ring
  · unfold gPara; simp; ring
  · unfold omegaCan; simp; ring

/-- Horizontal (`+1`-eigenspace `𝔪 × {0}`) and vertical (`-1`-eigenspace `{0} × 𝔪*`)
subspaces are bi-Lagrangian: both are `K`-eigenspaces and isotropic for both `ω_can` and `g_Para`. -/
theorem biLagrangian_isotropic (v₁ v₂ : 𝔪) (α₁ α₂ : 𝔪 →ₗ[R] R) :
    paraInvolution R 𝔪 (v₁, (0 : 𝔪 →ₗ[R] R)) = (v₁, 0) ∧
    paraInvolution R 𝔪 ((0 : 𝔪), α₁) = -(0, α₁) ∧
    omegaCan (v₁, (0 : 𝔪 →ₗ[R] R)) (v₂, 0) = 0 ∧
    gPara (v₁, (0 : 𝔪 →ₗ[R] R)) (v₂, 0) = 0 ∧
    omegaCan ((0 : 𝔪), α₁) (0, α₂) = 0 ∧
    gPara ((0 : 𝔪), α₁) (0, α₂) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext <;> simp
  · ext <;> simp
  · simp [omegaCan]
  · simp [gPara]
  · simp [omegaCan]
  · simp [gPara]

/-- Isotropy `H`-equivariant cotangent lift on `𝔪 × 𝔪*` induced by `ρ : H →* (𝔪 ≃ₗ[R] 𝔪)`:
`h • (v, α) = (ρ h v, α ∘ₗ (ρ h).symm)`. -/
def cotangentLiftH {H : Type*} [Group H] (ρ : H →* (𝔪 ≃ₗ[R] 𝔪)) (h : H) :
    CotangentCarrier R 𝔪 ≃ₗ[R] CotangentCarrier R 𝔪 where
  toFun z := (ρ h z.1, z.2.comp (ρ h).symm.toLinearMap)
  invFun z := ((ρ h).symm z.1, z.2.comp (ρ h).toLinearMap)
  left_inv z := Prod.ext ((ρ h).symm_apply_apply z.1) (by
    ext v; simp [LinearMap.comp_apply])
  right_inv z := Prod.ext ((ρ h).apply_symm_apply z.1) (by
    ext v; simp [LinearMap.comp_apply])
  map_add' z w := Prod.ext (map_add (ρ h) z.1 w.1) (by ext v; simp)
  map_smul' r z := Prod.ext (map_smul (ρ h) r z.1) (by ext v; simp)

@[simp]
lemma cotangentLiftH_apply {H : Type*} [Group H] (ρ : H →* (𝔪 ≃ₗ[R] 𝔪)) (h : H)
    (z : CotangentCarrier R 𝔪) :
    cotangentLiftH ρ h z = (ρ h z.1, z.2.comp (ρ h).symm.toLinearMap) := rfl

theorem cotangentLiftH_one {H : Type*} [Group H] (ρ : H →* (𝔪 ≃ₗ[R] 𝔪))
    (z : CotangentCarrier R 𝔪) :
    cotangentLiftH ρ 1 z = z := by
  apply Prod.ext
  · simp [cotangentLiftH]
  · ext v
    simp [cotangentLiftH]
    rfl

theorem cotangentLiftH_mul {H : Type*} [Group H] (ρ : H →* (𝔪 ≃ₗ[R] 𝔪)) (h₁ h₂ : H)
    (z : CotangentCarrier R 𝔪) :
    cotangentLiftH ρ (h₁ * h₂) z = cotangentLiftH ρ h₁ (cotangentLiftH ρ h₂ z) := by
  apply Prod.ext
  · simp [cotangentLiftH, map_mul]
  · ext v
    simp only [cotangentLiftH_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, map_mul]
    rfl

/-- Isotropy `H`-cotangent lift preserves `ω_can`, `g_Para`, commutes with `K`, and
preserves both horizontal and vertical Lagrangian summands. -/
theorem cotangentLiftH_preserves_paraKahler {H : Type*} [Group H] (ρ : H →* (𝔪 ≃ₗ[R] 𝔪))
    (h : H) (z w : CotangentCarrier R 𝔪) :
    omegaCan (cotangentLiftH ρ h z) (cotangentLiftH ρ h w) = omegaCan z w ∧
    gPara (cotangentLiftH ρ h z) (cotangentLiftH ρ h w) = gPara z w ∧
    cotangentLiftH ρ h (paraInvolution R 𝔪 z) = paraInvolution R 𝔪 (cotangentLiftH ρ h z) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [omegaCan, cotangentLiftH]
  · simp [gPara, cotangentLiftH]
  · apply Prod.ext rfl
    ext v
    simp [cotangentLiftH, paraInvolution]

/-- Infinitesimal endomorphism cotangent lift on `CotangentCarrier R 𝔪`:
`L_A(v, α) = (A v, -(α ∘ₗ A))`. -/
def infCotangentLift (A : Module.End R 𝔪) :
    Module.End R (CotangentCarrier R 𝔪) where
  toFun z := (A z.1, -(z.2.comp A))
  map_add' z w := Prod.ext (map_add A _ _) (by ext v; simp [add_comm])
  map_smul' r z := Prod.ext (map_smul A r _) (by ext v; simp)

/-- KKS moment map `μ(v, α) ∈ (Module.End R 𝔪)*` evaluated on `A : Module.End R 𝔪`:
`μ(v, α)(A) = α (A v)`. -/
def kksMomentMap (z : CotangentCarrier R 𝔪) : Module.Dual R (Module.End R 𝔪) where
  toFun A := z.2 (A z.1)
  map_add' A B := by simp
  map_smul' r A := by simp

@[simp]
lemma kksMomentMap_apply (z : CotangentCarrier R 𝔪) (A : Module.End R 𝔪) :
    kksMomentMap z A = z.2 (A z.1) := rfl

/-- Exact symplectic identity `2 * μ(z)(A) = ω_can(L_A z, z)` (without division by `2`,
valid over arbitrary `[CommRing R]`). -/
theorem two_mul_kksMomentMap_eq_omegaCan (z : CotangentCarrier R 𝔪) (A : Module.End R 𝔪) :
    2 * kksMomentMap z A = omegaCan (infCotangentLift A z) z := by
  simp only [kksMomentMap_apply, omegaCan, infCotangentLift, LinearMap.coe_mk,
    AddHom.coe_mk, LinearMap.neg_apply, LinearMap.comp_apply]
  rw [two_mul, sub_neg_eq_add]

/-- `H`-coadjoint equivariance of the KKS moment map:
`μ(h • z)(A) = μ(z)((ρ h)⁻¹ ∘ A ∘ ρ h)`. -/
theorem kksMomentMap_equivariant {H : Type*} [Group H] (ρ : H →* (𝔪 ≃ₗ[R] 𝔪))
    (h : H) (z : CotangentCarrier R 𝔪) (A : Module.End R 𝔪) :
    kksMomentMap (cotangentLiftH ρ h z) A =
      kksMomentMap z ((ρ h).symm.toLinearMap.comp (A.comp (ρ h).toLinearMap)) := by
  simp [kksMomentMap, cotangentLiftH]

/-- Lie-Poisson / KKS bracket relation `ω_can(L_A z, L_B z) = μ(z)([A, B])`
with ordered commutator `[A, B] = A ∘ B - B ∘ A`. -/
theorem omegaCan_infLift_eq_kksMomentMap_comm (z : CotangentCarrier R 𝔪)
    (A B : Module.End R 𝔪) :
    omegaCan (infCotangentLift A z) (infCotangentLift B z) =
      kksMomentMap z (A * B - B * A) := by
  simp only [omegaCan, infCotangentLift, kksMomentMap_apply, LinearMap.coe_mk,
    AddHom.coe_mk, LinearMap.neg_apply, LinearMap.comp_apply, LinearMap.sub_apply,
    mul_apply_eq_comp]
  rw [map_sub]
  simp only [sub_eq_add_neg, map_neg, neg_neg]
  abel

/-- Bridge from `CotangentCarrier ℝ 𝔪` to `NeutralCotangentHamiltonian` when `R = ℝ`. -/
theorem real_kksMoment_eq_neutral_moment {E : Type*} [AddCommGroup E] [Module ℝ E]
    (z : CotangentCarrier ℝ E) (A : Module.End ℝ E) :
    kksMomentMap z A = InfoGeometry.Clifford.NeutralCotangentHamiltonian.momentFunctional z A := rfl

end CotangentGeometry

end Topic3ParaKahlerCotangentLift

section Topic4TubeWirtingerAndCayley

open InfoGeometry.Algebraic.OperatorModularForms

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]

/-- Holomorphic Wirtinger variation of `opIm Z`: `∂_V (opIm Z) = -(i / 2) • V`. -/
def wirtingerDelOpIm (V : A) : A :=
  -(Complex.I / 2 : ℂ) • V

/-- Anti-holomorphic Wirtinger variation of `opIm Z`: `∂̄_W (opIm Z) = (i / 2) • star W`. -/
def wirtingerDelBarOpIm (W : A) : A :=
  (Complex.I / 2 : ℂ) • star W

omit [StarModule ℂ A] in
/-- Exact Wirtinger decomposition of the directional differential of `opIm`:
`∂_V (opIm Z) + ∂̄_V (opIm Z) = opIm V`. -/
theorem wirtinger_split_opIm (V : A) :
    wirtingerDelOpIm V + wirtingerDelBarOpIm V = opIm V := by
  unfold wirtingerDelOpIm wirtingerDelBarOpIm opIm opKernel
  rw [smul_sub, sub_eq_add_neg, ← neg_smul, neg_neg]

/-- Algebraic first variation of an inverse `Y⁻¹`: `δ_H(Y⁻¹) = -Y⁻¹ H Y⁻¹`. -/
def algInvFirstVar (Yinv H : A) : A :=
  -Yinv * H * Yinv

/-- Algebraic mixed Wirtinger second variation of the Koszul 1-form `-(Y⁻¹ * ∂̄_W Y)`:
`∂_V (-Y⁻¹ * ∂̄_W Y) = -(δ_{∂_V Y}(Y⁻¹) * ∂̄_W Y) = (1/4) • (Y⁻¹ * V * Y⁻¹ * star W)`. -/
def algWirtingerSecondVar (Yinv V W : A) : A :=
  -(algInvFirstVar Yinv (wirtingerDelOpIm V) * wirtingerDelBarOpIm W)

omit [StarModule ℂ A] in
/-- **Algebraic Wirtinger Second-Variation Identity:**
`algWirtingerSecondVar Yinv V W = (1 / 4 : ℂ) • (Yinv * V * Yinv * star W)`
over any noncommutative `[Ring A] [StarRing A] [Algebra ℂ A]`. -/
theorem alg_wirtinger_second_var_eq (Yinv V W : A) :
    algWirtingerSecondVar Yinv V W =
      (1 / 4 : ℂ) • (Yinv * V * Yinv * star W) := by
  unfold algWirtingerSecondVar algInvFirstVar wirtingerDelOpIm wirtingerDelBarOpIm
  have h1 : -Yinv * (-(Complex.I / 2 : ℂ) • V) * Yinv =
      (Complex.I / 2 : ℂ) • (Yinv * V * Yinv) := by
    rw [neg_mul, Algebra.mul_smul_comm, neg_smul, neg_neg, Algebra.smul_mul_assoc]
  rw [h1, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, ← neg_smul]
  congr 1
  calc
    -((Complex.I / 2 : ℂ) * (Complex.I / 2 : ℂ)) = -(Complex.I * Complex.I) / 4 := by ring
    _ = -(-1 : ℂ) / 4 := by rw [Complex.I_mul_I]
    _ = (1 / 4 : ℂ) := by ring

/-- **Noncommutative Cayley Pullback of the Tube Second Variation (Cartan Domain Bergman Metric):**
With `A_op = Z + i • 1`, `A_op * Ainv = 1`, `Ainv * A_op = 1`, `W = (Z - i • 1) * Ainv`,
`B₁ = 1 - star W * W = 4 • (star Ainv * opIm Z * Ainv)`,
`B₂ = 1 - W * star W = 4 • (Ainv * opIm Z * star Ainv)`,
their exact two-sided inverses `B₁inv = (1/4) • (A_op * Yinv * star A_op)` and
`B₂inv = (1/4) • (star A_op * Yinv * A_op)`, and Cayley differentials
`dW = 2i • (Ainv * V * Ainv)`, `dW' = 2i • (Ainv * V' * Ainv)`, we have:
`B₁inv * B₁ = 1`, `B₁ * B₁inv = 1`, `B₂inv * B₂ = 1`, `B₂ * B₂inv = 1`, and the exact pullback
`(star Ainv) * (B₂inv * dW * B₁inv * star dW') * star A_op = (1/4) • (Yinv * V * Yinv * star V')`. -/
theorem alg_cayley_second_var_pullback (Z Ainv Yinv V V' : A)
    (hAR : (Z + Complex.I • (1 : A)) * Ainv = 1)
    (hAL : Ainv * (Z + Complex.I • (1 : A)) = 1)
    (hYR : opIm Z * Yinv = 1) (hYL : Yinv * opIm Z = 1) :
    let Aop := Z + Complex.I • (1 : A)
    let W := (Z - Complex.I • (1 : A)) * Ainv
    let B₁ := (1 : A) - star W * W
    let B₂ := (1 : A) - W * star W
    let B₁inv := (1 / 4 : ℂ) • (Aop * Yinv * star Aop)
    let B₂inv := (1 / 4 : ℂ) • (star Aop * Yinv * Aop)
    let dW := (2 * Complex.I : ℂ) • (Ainv * V * Ainv)
    let dW' := (2 * Complex.I : ℂ) • (Ainv * V' * Ainv)
    B₁inv * B₁ = 1 ∧ B₁ * B₁inv = 1 ∧ B₂inv * B₂ = 1 ∧ B₂ * B₂inv = 1 ∧
      star Ainv * (B₂inv * dW * B₁inv * star dW') * star Aop =
        algWirtingerSecondVar Yinv V V' := by
  intro Aop W B₁ B₂ B₁inv B₂inv dW dW'
  have hB₁ : B₁ = (4 : ℂ) • (star Ainv * opIm Z * Ainv) :=
    cayley_one_sub_star_mul_eq Z Ainv hAR
  have hW_left : W = Ainv * (Z - Complex.I • (1 : A)) := by
    have hsplit : Z - Complex.I • (1 : A) = Aop - (2 * Complex.I : ℂ) • (1 : A) := by
      dsimp [Aop]
      rw [show (2 * Complex.I : ℂ) = Complex.I + Complex.I by ring, add_smul]
      abel
    have h1 : (Z - Complex.I • (1 : A)) * Ainv = 1 - (2 * Complex.I : ℂ) • Ainv := by
      rw [hsplit, sub_mul, hAR, Algebra.smul_mul_assoc, one_mul]
    have h2 : Ainv * (Z - Complex.I • (1 : A)) = 1 - (2 * Complex.I : ℂ) • Ainv := by
      rw [hsplit, mul_sub, hAL, Algebra.mul_smul_comm, mul_one]
    exact h1.trans h2.symm
  have hsAR : star Ainv * star Aop = 1 := by
    have h := congrArg star hAR
    simpa [Aop, star_mul, star_one] using h
  have hsAL : star Aop * star Ainv = 1 := by
    have h := congrArg star hAL
    simpa [Aop, star_mul, star_one] using h
  have hB₂ : B₂ = (4 : ℂ) • (Ainv * opIm Z * star Ainv) := by
    have hmid :
        Aop * star Aop - (Z - Complex.I • (1 : A)) * star (Z - Complex.I • (1 : A)) =
          (4 : ℂ) • opIm Z := by
      have hsAop : star Aop = star Z - Complex.I • (1 : A) := by
        dsimp [Aop]
        simp [star_add, star_smul, neg_smul, ← sub_eq_add_neg]
      have hsZm : star (Z - Complex.I • (1 : A)) = star Z + Complex.I • (1 : A) := by
        simp [star_sub, star_smul, neg_smul]
      rw [hsAop, hsZm]
      dsimp [Aop]
      unfold opIm opKernel
      rw [smul_smul, show (4 : ℂ) * -(Complex.I / 2 : ℂ) = -(2 * Complex.I) by ring,
          show (2 * Complex.I : ℂ) = Complex.I + Complex.I by ring]
      simp only [sub_mul, add_mul, mul_add, mul_sub, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
        one_mul, mul_one, smul_sub, smul_add, neg_smul, add_smul]
      abel
    have hWstar : star W = star (Z - Complex.I • (1 : A)) * star Ainv := by
      rw [hW_left, star_mul]
    calc
      B₂ = (1 : A) - W * star W := rfl
      _ = (Ainv * Aop) * (star Aop * star Ainv) -
            (Ainv * (Z - Complex.I • (1 : A))) * (star (Z - Complex.I • (1 : A)) * star Ainv) := by
          rw [hAL, hsAL, mul_one]; nth_rw 1 [hW_left]; rw [hWstar]
      _ = Ainv * (Aop * star Aop - (Z - Complex.I • (1 : A)) * star (Z - Complex.I • (1 : A))) *
            star Ainv := by noncomm_ring
      _ = Ainv * ((4 : ℂ) • opIm Z) * star Ainv := by rw [hmid]
      _ = (4 : ℂ) • (Ainv * opIm Z * star Ainv) := by
          rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
  have hB₁invL : B₁inv * B₁ = 1 := by
    rw [hB₁]
    dsimp [B₁inv]
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
      show (1 / 4 : ℂ) * 4 = 1 by norm_num, one_smul]
    calc
      (Aop * Yinv * star Aop) * (star Ainv * opIm Z * Ainv)
          = Aop * Yinv * (star Aop * star Ainv) * opIm Z * Ainv := by noncomm_ring
      _ = Aop * (Yinv * opIm Z) * Ainv := by rw [hsAL]; noncomm_ring
      _ = Aop * Ainv := by rw [hYL, mul_one]
      _ = 1 := hAR
  have hB₁invR : B₁ * B₁inv = 1 := by
    rw [hB₁]
    dsimp [B₁inv]
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
      show (4 : ℂ) * (1 / 4 : ℂ) = 1 by norm_num, one_smul]
    calc
      (star Ainv * opIm Z * Ainv) * (Aop * Yinv * star Aop)
          = star Ainv * opIm Z * (Ainv * Aop) * Yinv * star Aop := by noncomm_ring
      _ = star Ainv * (opIm Z * Yinv) * star Aop := by rw [hAL]; noncomm_ring
      _ = star Ainv * star Aop := by rw [hYR, mul_one]
      _ = 1 := hsAR
  have hB₂invL : B₂inv * B₂ = 1 := by
    rw [hB₂]
    dsimp [B₂inv]
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
      show (1 / 4 : ℂ) * 4 = 1 by norm_num, one_smul]
    calc
      (star Aop * Yinv * Aop) * (Ainv * opIm Z * star Ainv)
          = star Aop * Yinv * (Aop * Ainv) * opIm Z * star Ainv := by noncomm_ring
      _ = star Aop * (Yinv * opIm Z) * star Ainv := by rw [hAR]; noncomm_ring
      _ = star Aop * star Ainv := by rw [hYL, mul_one]
      _ = 1 := hsAL
  have hB₂invR : B₂ * B₂inv = 1 := by
    rw [hB₂]
    dsimp [B₂inv]
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
      show (4 : ℂ) * (1 / 4 : ℂ) = 1 by norm_num, one_smul]
    calc
      (Ainv * opIm Z * star Ainv) * (star Aop * Yinv * Aop)
          = Ainv * opIm Z * (star Ainv * star Aop) * Yinv * Aop := by noncomm_ring
      _ = Ainv * (opIm Z * Yinv) * Aop := by rw [hsAR]; noncomm_ring
      _ = Ainv * Aop := by rw [hYR, mul_one]
      _ = 1 := hAL
  refine ⟨hB₁invL, hB₁invR, hB₂invL, hB₂invR, ?_⟩
  rw [alg_wirtinger_second_var_eq]
  have hstardW' : star dW' = (-(2 * Complex.I : ℂ)) • (star Ainv * star V' * star Ainv) := by
    dsimp [dW']
    simp [star_smul, star_mul, mul_assoc, mul_comm Complex.I 2]
  dsimp [B₁inv, B₂inv, dW]
  rw [hstardW']
  simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
  have hprod :
      star Ainv * ((star Aop * Yinv * Aop) * (Ainv * V * Ainv) *
          (Aop * Yinv * star Aop) * (star Ainv * star V' * star Ainv)) * star Aop =
        Yinv * V * Yinv * star V' := by
    calc
      star Ainv * ((star Aop * Yinv * Aop) * (Ainv * V * Ainv) *
          (Aop * Yinv * star Aop) * (star Ainv * star V' * star Ainv)) * star Aop
          = (star Ainv * star Aop) * Yinv * (Aop * Ainv) * V * (Ainv * Aop) * Yinv *
              (star Aop * star Ainv) * star V' * (star Ainv * star Aop) := by simp only [mul_assoc]
      _ = Yinv * V * Yinv * star V' := by
            rw [hsAR, hAR, hAL, hsAL]
            simp only [mul_one, one_mul]
  rw [hprod]
  have hscalar :
      (-(2 * Complex.I) * ((1 / 4 : ℂ) * ((2 * Complex.I) * (1 / 4 : ℂ))) : ℂ) = (1 / 4 : ℂ) := by
    calc
      (-(2 * Complex.I) * ((1 / 4 : ℂ) * ((2 * Complex.I) * (1 / 4 : ℂ))) : ℂ)
          = -(Complex.I * Complex.I) / 4 := by ring
      _ = -(-1 : ℂ) / 4 := by rw [Complex.I_mul_I]
      _ = (1 / 4 : ℂ) := by ring
  exact congrArg (fun c : ℂ => c • (Yinv * V * Yinv * star V')) hscalar

end Topic4TubeWirtingerAndCayley

section Topic5TomitaTakesakiModular

/-- Algebraic Tomita–Takesaki modular triple `(Δ, J, τ)` over `[Ring A] [StarRing A]`
with cyclic additive functional `τ : A →+ R` and invertible self-adjoint state element `ρ`. -/
structure AbstractModularTriple (A R : Type*) [Ring A] [StarRing A] [AddCommGroup R] where
  rho : A
  rhoInv : A
  rho_star : star rho = rho
  rhoInv_star : star rhoInv = rhoInv
  rho_mul_inv : rho * rhoInv = 1
  inv_mul_rho : rhoInv * rho = 1
  tau : A →+ R
  tau_cyclic : ∀ x y : A, tau (x * y) = tau (y * x)

namespace AbstractModularTriple

variable {A R : Type*} [Ring A] [StarRing A] [AddCommGroup R]

/-- Modular operator `Δ(a) = ρ * a * ρ⁻¹`. -/
def delta (M : AbstractModularTriple A R) (a : A) : A :=
  M.rho * a * M.rhoInv

/-- Inverse modular operator `Δ⁻¹(a) = ρ⁻¹ * a * ρ`. -/
def deltaInv (M : AbstractModularTriple A R) (a : A) : A :=
  M.rhoInv * a * M.rho

/-- Tomita modular conjugation `J(a) = star a`. -/
def conjJ (_M : AbstractModularTriple A R) (a : A) : A :=
  star a

theorem conjJ_involutive (M : AbstractModularTriple A R) (a : A) :
    M.conjJ (M.conjJ a) = a :=
  star_star a

theorem delta_one (M : AbstractModularTriple A R) : M.delta 1 = 1 := by
  simp [delta, M.rho_mul_inv]

theorem delta_mul (M : AbstractModularTriple A R) (a b : A) :
    M.delta (a * b) = M.delta a * M.delta b := by
  unfold delta
  calc
    M.rho * (a * b) * M.rhoInv
        = M.rho * a * (M.rhoInv * M.rho) * b * M.rhoInv := by
          rw [M.inv_mul_rho]; noncomm_ring
    _ = (M.rho * a * M.rhoInv) * (M.rho * b * M.rhoInv) := by noncomm_ring

/-- Fundamental Tomita–Takesaki intertwining `J Δ J = Δ⁻¹`. -/
theorem conjJ_delta_conjJ (M : AbstractModularTriple A R) (a : A) :
    M.conjJ (M.delta (M.conjJ a)) = M.deltaInv a := by
  unfold conjJ delta deltaInv
  rw [star_mul, star_mul, star_star, M.rho_star, M.rhoInv_star]
  noncomm_ring

theorem delta_comp_deltaInv (M : AbstractModularTriple A R) (a : A) :
    M.delta (M.deltaInv a) = a := by
  unfold delta deltaInv
  calc
    M.rho * (M.rhoInv * a * M.rho) * M.rhoInv
        = (M.rho * M.rhoInv) * a * (M.rho * M.rhoInv) := by noncomm_ring
    _ = a := by rw [M.rho_mul_inv, one_mul, mul_one]

theorem deltaInv_comp_delta (M : AbstractModularTriple A R) (a : A) :
    M.deltaInv (M.delta a) = a := by
  unfold delta deltaInv
  calc
    M.rhoInv * (M.rho * a * M.rhoInv) * M.rho
        = (M.rhoInv * M.rho) * a * (M.rhoInv * M.rho) := by noncomm_ring
    _ = a := by rw [M.inv_mul_rho, one_mul, mul_one]

/-- **Abstract KMS Boundary Identity (`τ(ρ a b) = τ(ρ b Δ(a))`):**
Direct consequence of cyclicity of `τ` and `ρ⁻¹ ρ = 1`. -/
theorem kms_identity (M : AbstractModularTriple A R) (a b : A) :
    M.tau (M.rho * a * b) = M.tau (M.rho * b * M.delta a) := by
  unfold delta
  calc
    M.tau (M.rho * a * b)
        = M.tau ((M.rho * a) * b) := rfl
    _ = M.tau (b * (M.rho * a)) := M.tau_cyclic (M.rho * a) b
    _ = M.tau (b * M.rho * a) := by rw [← mul_assoc]
    _ = M.tau (b * M.rho * a * (M.rhoInv * M.rho)) := by rw [M.inv_mul_rho, mul_one]
    _ = M.tau ((b * (M.rho * a * M.rhoInv)) * M.rho) := by
          congr 1; noncomm_ring
    _ = M.tau (M.rho * (b * (M.rho * a * M.rhoInv))) := M.tau_cyclic _ M.rho
    _ = M.tau (M.rho * b * (M.rho * a * M.rhoInv)) := by
          congr 1; noncomm_ring

omit [StarRing A] in
/-- Inner modular generator derivation `δ_K(a) = [K, a]` as a `NoncommDerivation A`. -/
def generatorDeriv (K : A) : NoncommDerivation A where
  toFun a := K * a - a * K
  map_add' x y := by noncomm_ring
  map_leibniz' x y := by noncomm_ring

omit [StarRing A] in
@[simp]
theorem generatorDeriv_apply (K a : A) : generatorDeriv K a = K * a - a * K := rfl

/-- KMS stationarity of the modular generator (`[K, ρ] = 0 ⇒ τ(ρ δ_K(a)) = 0`). -/
theorem tau_rho_generatorDeriv_eq_zero (M : AbstractModularTriple A R) (K : A)
    (hK : Commute K M.rho) (a : A) :
    M.tau (M.rho * generatorDeriv K a) = 0 := by
  have hsub : M.rho * (K * a - a * K) = M.rho * K * a - (M.rho * a) * K := by noncomm_ring
  rw [generatorDeriv_apply, hsub, M.tau.map_sub, ← hK.eq, M.tau_cyclic (M.rho * a) K]
  have heq : K * (M.rho * a) = K * M.rho * a := by noncomm_ring
  rw [heq, sub_self]

/-- **Resolvent Commutation with `Δ` and `J`:**
If `R` is a self-adjoint two-sided inverse of `ρ + s` with `Commute M.rho s`, then
both `Δ` and `J` commute with `V ↦ R * V * R`. -/
theorem commutes_with_resolvent (M : AbstractModularTriple A R) (s R : A)
    (hRL : R * (M.rho + s) = 1) (hRR : (M.rho + s) * R = 1)
    (hR_star : star R = R) (hXs : Commute M.rho s) (V : A) :
    M.delta (R * V * R) = R * M.delta V * R ∧
    M.conjJ (R * V * R) = R * M.conjJ V * R := by
  have hCommRho : Commute M.rho R := commute_resolvent_of_commute M.rho s R hRL hRR hXs
  have hCommInv : Commute M.rhoInv R := by
    change M.rhoInv * R = R * M.rhoInv
    calc
      M.rhoInv * R
          = M.rhoInv * R * (M.rho * M.rhoInv) := by rw [M.rho_mul_inv, mul_one]
      _ = M.rhoInv * (R * M.rho) * M.rhoInv := by noncomm_ring
      _ = M.rhoInv * (M.rho * R) * M.rhoInv := by rw [← hCommRho.eq]
      _ = (M.rhoInv * M.rho) * R * M.rhoInv := by noncomm_ring
      _ = R * M.rhoInv := by rw [M.inv_mul_rho, one_mul]
  refine ⟨?_, ?_⟩
  · unfold delta
    calc
      M.rho * (R * V * R) * M.rhoInv
          = (M.rho * R) * V * (R * M.rhoInv) := by noncomm_ring
      _ = (R * M.rho) * V * (M.rhoInv * R) := by rw [hCommRho.eq, hCommInv.eq]
      _ = R * (M.rho * V * M.rhoInv) * R := by noncomm_ring
  · unfold conjJ
    rw [star_mul, star_mul, hR_star]
    noncomm_ring

end AbstractModularTriple

section CStarModularBridge

open InfoGeometry.OperatorAlgebra.InfiniteModularTomitaCocycle

/-- Re-export bridge to `InfiniteModularTomitaCocycle.cocycleTwist` for strongly
continuous 1-parameter `*`-automorphism groups `σ_t` over `[CStarAlgebra A]`. -/
def cstarCocycleTwist {A : Type*} [CStarAlgebra A] (σ : ModularGroup A)
    (u : ConnesCocycle σ) : ModularGroup A :=
  cocycleTwist σ u

end CStarModularBridge

end Topic5TomitaTakesakiModular

section TrapT16NoncommutativityWitnesses

/-- Explicit Trap T16 noncommutativity witness over `ℝ` (`Matrix (Fin 2) (Fin 2) ℝ`). -/
theorem trap_t16_real_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A :=
  ⟨!![0, 1; 0, 0], !![0, 0; 1, 0], by
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
    norm_num [Matrix.mul_apply, Fin.sum_univ_two] at h00⟩

/-- Explicit Trap T16 noncommutativity witness over `ℂ` (`Matrix (Fin 2) (Fin 2) ℂ`). -/
theorem trap_t16_complex_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A :=
  ⟨!![0, 1; 0, 0], !![0, 0; 1, 0], by
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h
    norm_num [Matrix.mul_apply, Fin.sum_univ_two] at h00⟩

end TrapT16NoncommutativityWitnesses

end InfoGeometry.PureMath.Order12OperatorCalculusAbstract

end
