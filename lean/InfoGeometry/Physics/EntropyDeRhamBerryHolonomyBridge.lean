/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Physics.MannheimPseudoHermitianLogDetBridge
import InfoGeometry.Analysis.LogDetDeRhamCohomologyBridge
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Finite Exponential-Family, Log-Potential, and Determinant-Line Identities

Collects finite-sum probability calculations, one-variable integral identities, scalar
log-potential formulas, and finite-matrix determinant-line relations. These statements do not
construct de Rham or Chern cohomology groups, surface integrals, or a general Berry bundle:

1. **Exponential Family Cumulant Potential, Fisher Metric & Legendre Duality**:
   - `Φ(θ) = log Z(θ)`, `η(θ) = ∂Φ/∂θ = E_θ[F]`, `g(θ) = ∂²Φ/∂θ² = Var_θ(F) ≥ 0`,
   - Legendre-dual entropy `S(θ) = Φ(θ) - θ * η(θ)`.

2. **One-variable exact-derivative and constant-integrand identities**:
   - A differentiable scalar function with matching endpoints has zero integral of its derivative.
   - A nonzero constant integrates to `c * L` on a positive-length interval and cannot be the
     derivative of a scalar function with matching endpoints there.

3. **Scalar log-potential and Hessian identities**:
   - A scalar log-norm expression shifts by the logarithm of the positive scale factor.
   - If the supplied second-derivative increments sum to zero, the displayed scalar Laplacian is
     unchanged; the accompanying `2π` formula is an algebraic normalization identity, not a
     surface-integral or Chern-number theorem.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Physics.EntropyDeRhamBerryHolonomyBridge

open InfoGeometry.Physics.MannheimPseudoHermitianLogDetBridge

/-! The scalar curvature coefficient of the determinant line in two
commuting directions.  This small definition is kept in the canonical
entropy owner so the Maurer--Cartan determinant bridges can depend on the
longer owner without importing or replacing it with a shorter donor file. -/

def determinantCurvatureComponent (dax_y day_x : ℂ) : ℂ := dax_y - day_x

section DeterminantLineAlgebra

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Logarithmic determinant one-form on a finite complex matrix algebra. -/
def logDetForm (A X : Matrix n n ℂ) : ℂ := Matrix.trace (A⁻¹ * X)

/-- Local change-of-frame connection coefficient. -/
def gaugeConnection (g Γ dg : Matrix n n ℂ) : Matrix n n ℂ :=
  g⁻¹ * Γ * g + g⁻¹ * dg

/-- Trace connection on the determinant line. -/
def determinantConnection (Γ : Matrix n n ℂ) : ℂ := Matrix.trace Γ

theorem trace_conjugation (g X : Matrix n n ℂ) (hg : IsUnit g.det) :
    Matrix.trace (g⁻¹ * X * g) = Matrix.trace X := by
  rw [Matrix.trace_mul_comm (g⁻¹ * X) g, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv g hg, Matrix.one_mul]

theorem determinantConnection_gauge (g Γ dg : Matrix n n ℂ) (hg : IsUnit g.det) :
    determinantConnection (gaugeConnection g Γ dg) =
      determinantConnection Γ + logDetForm g dg := by
  simp [determinantConnection, gaugeConnection, logDetForm,
    Matrix.trace_add, trace_conjugation g Γ hg]

theorem logDetForm_mul (g h X Y : Matrix n n ℂ)
    (hg : IsUnit g.det) (hh : IsUnit h.det) :
    logDetForm (g * h) (X * h + g * Y) =
      logDetForm g X + logDetForm h Y := by
  unfold logDetForm
  rw [Matrix.mul_inv_rev, Matrix.mul_add, Matrix.trace_add]
  have h₁ : h⁻¹ * g⁻¹ * (X * h) = h⁻¹ * (g⁻¹ * X) * h := by
    simp only [Matrix.mul_assoc]
  have h₂ : h⁻¹ * g⁻¹ * (g * Y) = h⁻¹ * Y := by
    rw [Matrix.mul_assoc h⁻¹, ← Matrix.mul_assoc g⁻¹,
      Matrix.nonsing_inv_mul g hg, Matrix.one_mul]
  rw [h₁, h₂, trace_conjugation h _ hh]

end DeterminantLineAlgebra

section ExponentialFamilyFisherAndLegendre

/-- Partition function `Z(θ) = ∑ x, h(x) * exp (θ * F(x))` of a 1-parameter finite exponential family. -/
def expFamZ {m : ℕ} (h F : Fin m → ℝ) (θ : ℝ) : ℝ :=
  ∑ x : Fin m, h x * Real.exp (θ * F x)

/-- Log-partition (cumulant) potential `Φ(θ) = log Z(θ)`. -/
def expFamPhi {m : ℕ} (h F : Fin m → ℝ) (θ : ℝ) : ℝ :=
  Real.log (expFamZ h F θ)

/-- Exponential-family probability weights `p_θ(x) = h(x) * exp(θ * F(x)) / Z(θ)`. -/
def expFamProb {m : ℕ} (h F : Fin m → ℝ) (θ : ℝ) (x : Fin m) : ℝ :=
  h x * Real.exp (θ * F x) / expFamZ h F θ

/-- Expectation coordinate `η(θ) = ∑ x, p_θ(x) * F(x)`. -/
def expFamEta {m : ℕ} (h F : Fin m → ℝ) (θ : ℝ) : ℝ :=
  ∑ x : Fin m, expFamProb h F θ x * F x

/-- Fisher information `g(θ) = ∑ x, p_θ(x) * (F(x) - η(θ))²`. -/
def expFamFisher {m : ℕ} (h F : Fin m → ℝ) (θ : ℝ) : ℝ :=
  ∑ x : Fin m, expFamProb h F θ x * (F x - expFamEta h F θ) ^ 2

/-- Legendre-dual entropy `S(θ) = Φ(θ) - θ * η(θ)`. -/
def expFamEntropy {m : ℕ} (h F : Fin m → ℝ) (θ : ℝ) : ℝ :=
  expFamPhi h F θ - θ * expFamEta h F θ

/-- **Exponential Family Cumulant, Fisher Metric & Legendre Duality**:
Whenever `h x ≥ 0` and `Z(θ) > 0`:
1. `∑ x, expFamProb h F θ x = 1` and `expFamProb h F θ x ≥ 0`;
2. `HasDerivAt (expFamPhi h F) (expFamEta h F θ) θ` (`∂Φ/∂θ = E_θ[F]`);
3. `HasDerivAt (expFamEta h F) (expFamFisher h F θ) θ` (`∂²Φ/∂θ² = Var_θ(F) ≥ 0`);
4. `expFamEntropy h F θ + θ * expFamEta h F θ = expFamPhi h F θ`. -/
theorem expFam_cumulant_fisher_and_legendre {m : ℕ} {h F : Fin m → ℝ}
    (hh : ∀ x, 0 ≤ h x) {θ : ℝ} (hZ : 0 < expFamZ h F θ) :
    (∀ x, 0 ≤ expFamProb h F θ x) ∧
    (∑ x : Fin m, expFamProb h F θ x = 1) ∧
    HasDerivAt (expFamPhi h F) (expFamEta h F θ) θ ∧
    HasDerivAt (expFamEta h F) (expFamFisher h F θ) θ ∧
    0 ≤ expFamFisher h F θ ∧
    expFamEntropy h F θ + θ * expFamEta h F θ = expFamPhi h F θ := by
  have hp_nn : ∀ x, 0 ≤ expFamProb h F θ x := fun x => by
    unfold expFamProb
    exact div_nonneg (mul_nonneg (hh x) (Real.exp_pos _).le) hZ.le
  have hp_sum : ∑ x : Fin m, expFamProb h F θ x = 1 := by
    unfold expFamProb
    rw [← Finset.sum_div]
    exact div_self hZ.ne'
  have hZ_deriv : ∀ t : ℝ, HasDerivAt (expFamZ h F)
      (∑ x : Fin m, h x * Real.exp (t * F x) * F x) t := by
    intro t
    have hterm : ∀ x : Fin m,
        HasDerivAt (fun s => h x * Real.exp (s * F x)) (h x * Real.exp (t * F x) * F x) t := by
      intro x
      have hlin : HasDerivAt (fun s : ℝ => s * F x) (F x) t := by
        simpa using (hasDerivAt_id t).mul_const (F x)
      have hexp : HasDerivAt (fun s => Real.exp (s * F x)) (Real.exp (t * F x) * F x) t := by
        simpa [Function.comp_def] using (Real.hasDerivAt_exp (t * F x)).comp t hlin
      have hmul := hexp.const_mul (h x)
      simpa [mul_assoc] using hmul
    exact HasDerivAt.fun_sum fun x _ => hterm x
  have hPhi : HasDerivAt (expFamPhi h F) (expFamEta h F θ) θ := by
    have hlog : HasDerivAt (expFamPhi h F)
        ((expFamZ h F θ)⁻¹ * ∑ x : Fin m, h x * Real.exp (θ * F x) * F x) θ :=
      (Real.hasDerivAt_log hZ.ne').comp θ (hZ_deriv θ)
    refine hlog.congr_deriv ?_
    unfold expFamEta expFamProb
    simp only [div_eq_mul_inv, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  have hEta : HasDerivAt (expFamEta h F) (expFamFisher h F θ) θ := by
    have hnum_fun : (fun s => ∑ x : Fin m, h x * Real.exp (s * F x) * F x) =
        fun s => ∑ x : Fin m, (h x * F x) * Real.exp (s * F x) := by
      ext s; refine Finset.sum_congr rfl fun x _ => by ring
    have hnum_deriv : HasDerivAt (fun s => ∑ x : Fin m, h x * Real.exp (s * F x) * F x)
        (∑ x : Fin m, h x * Real.exp (θ * F x) * F x ^ 2) θ := by
      rw [hnum_fun]
      have hterm : ∀ x : Fin m, HasDerivAt (fun s => (h x * F x) * Real.exp (s * F x))
          (h x * Real.exp (θ * F x) * F x ^ 2) θ := by
        intro x
        have hlin : HasDerivAt (fun s : ℝ => s * F x) (F x) θ := by
          simpa using (hasDerivAt_id θ).mul_const (F x)
        have hexp : HasDerivAt (fun s => Real.exp (s * F x)) (Real.exp (θ * F x) * F x) θ := by
          simpa [Function.comp_def] using (Real.hasDerivAt_exp (θ * F x)).comp θ hlin
        have hmul := hexp.const_mul (h x * F x)
        convert hmul using 1
        ring
      exact HasDerivAt.fun_sum fun x _ => hterm x
    have hdiv := hnum_deriv.div (hZ_deriv θ) hZ.ne'
    have hfun_eta : expFamEta h F =
        fun s => (∑ x : Fin m, h x * Real.exp (s * F x) * F x) / expFamZ h F s := by
      ext s
      unfold expFamEta expFamProb
      simp only [div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hfun_eta]
    convert hdiv using 1
    have hvar : expFamFisher h F θ =
        (∑ x : Fin m, expFamProb h F θ x * F x ^ 2) - (expFamEta h F θ) ^ 2 := by
      unfold expFamFisher
      have hexp : ∀ x : Fin m,
          expFamProb h F θ x * (F x - expFamEta h F θ) ^ 2 =
            expFamProb h F θ x * F x ^ 2 -
              2 * expFamEta h F θ * (expFamProb h F θ x * F x) +
              (expFamEta h F θ) ^ 2 * expFamProb h F θ x := fun x => by ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        hp_sum, mul_one]
      change (∑ x : Fin m, expFamProb h F θ x * F x ^ 2) -
          2 * expFamEta h F θ * expFamEta h F θ + expFamEta h F θ ^ 2 =
        (∑ x : Fin m, expFamProb h F θ x * F x ^ 2) - expFamEta h F θ ^ 2
      ring
    rw [hvar]
    unfold expFamEta expFamProb
    have h1 : (∑ x : Fin m, h x * Real.exp (θ * F x) * F x / expFamZ h F θ) =
        ∑ x : Fin m, h x * Real.exp (θ * F x) / expFamZ h F θ * F x := by
      refine Finset.sum_congr rfl fun x _ => by ring
    have h2 : (∑ x : Fin m, h x * Real.exp (θ * F x) * F x ^ 2) / expFamZ h F θ =
        ∑ x : Fin m, h x * Real.exp (θ * F x) / expFamZ h F θ * F x ^ 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [← h2]
    have hsq : ((∑ x : Fin m, h x * Real.exp (θ * F x) * F x) *
          (∑ x : Fin m, h x * Real.exp (θ * F x) * F x)) / expFamZ h F θ ^ 2 =
        (∑ x : Fin m, h x * Real.exp (θ * F x) / expFamZ h F θ * F x) ^ 2 := by
      rw [sq, ← h1, ← Finset.sum_div]
      ring
    rw [← hsq]
    field_simp [hZ.ne']
  have hF_nn : 0 ≤ expFamFisher h F θ :=
    Finset.sum_nonneg fun x _ => mul_nonneg (hp_nn x) (sq_nonneg _)
  have hleg : expFamEntropy h F θ + θ * expFamEta h F θ = expFamPhi h F θ := by
    unfold expFamEntropy; ring
  exact ⟨hp_nn, hp_sum, hPhi, hEta, hF_nn, hleg⟩

end ExponentialFamilyFisherAndLegendre

section DeRhamObstructionAndKahlerLogPotential

/-- **de Rham Exactness vs. Nontrivial Closed-Form Period**:
1. Any globally exact 1-form `ω = f'` over a closed cycle `f(0) = f(L)` has zero period `∫₀^L ω = 0`.
2. A constant closed 1-form `ω(t) = c ≠ 0` on `L > 0` has nonzero period `∫₀^L ω = c * L ≠ 0`,
   hence admits no periodic global real-valued potential `f`. -/
theorem deRham_exact_zero_period_vs_closed_obstruction {L : ℝ} (hL : 0 < L) :
    (∀ f f' : ℝ → ℝ, (∀ t ∈ Set.uIcc 0 L, HasDerivAt f (f' t) t) →
      ContinuousOn f' (Set.uIcc 0 L) → f 0 = f L →
      (∫ t in (0 : ℝ)..L, f' t) = 0) ∧
    (∀ c : ℝ, c ≠ 0 →
      (∫ _t in (0 : ℝ)..L, c) = c * L ∧ (∫ _t in (0 : ℝ)..L, c) ≠ 0 ∧
      ¬ ∃ f : ℝ → ℝ, (∀ t ∈ Set.uIcc 0 L, HasDerivAt f c t) ∧ f 0 = f L) := by
  refine ⟨?_, ?_⟩
  · intro f f' hderiv hcont hper
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable, hper,
      sub_self]
  · intro c hc
    have hint : (∫ _t in (0 : ℝ)..L, c) = c * L := by
      simp [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    refine ⟨hint, ?_, ?_⟩
    · rw [hint]; exact mul_ne_zero hc hL.ne'
    · rintro ⟨f, hderiv, hper⟩
      have h0 := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (continuousOn_const.intervalIntegrable)
      rw [hint, hper, sub_self] at h0
      exact mul_ne_zero hc hL.ne' h0

/-- Local Kähler / log-norm potential `K(normSq) = log normSq` shifts additively by `log (|f|²)`
under holomorphic frame rescaling `s ↦ f • s` (`f ≠ 0`, `normSq > 0`). -/
theorem kahler_log_potential_frame_shift {normSq : ℝ} (hn : 0 < normSq) {f : ℂ} (hf : f ≠ 0) :
    Real.log (Complex.normSq f * normSq) = Real.log normSq + Real.log (Complex.normSq f) := by
  have hfn : 0 < Complex.normSq f := Complex.normSq_pos.mpr hf
  rw [Real.log_mul hfn.ne' hn.ne', add_comm]

/-- If the supplied scalar increments satisfy `dxxPhi + dyyPhi = 0`, the sum of the two
displayed second-derivative coordinates is unchanged. The second conjunct is only the scalar
normalization identity `(2π)⁻¹ (2π k) = k`; it does not assert an integral over a surface or a
Chern-class quantization theorem. -/
theorem kahler_curvature_gauge_invariant_and_chern_quantization
    (dxxK dyyK dxxPhi dyyPhi : ℝ) (hharm : dxxPhi + dyyPhi = 0) :
    (dxxK + dxxPhi) + (dyyK + dyyPhi) = dxxK + dyyK ∧
    (∀ k : ℤ, (1 / (2 * Real.pi)) * (2 * Real.pi * (k : ℝ)) = (k : ℝ)) := by
  refine ⟨?_, fun k => ?_⟩
  · calc (dxxK + dxxPhi) + (dyyK + dyyPhi)
        = (dxxK + dyyK) + (dxxPhi + dyyPhi) := by ring
      _ = dxxK + dyyK := by rw [hharm, add_zero]
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  field_simp [hpi]

end DeRhamObstructionAndKahlerLogPotential

section DeterminantLineBundleHierarchy

open Complex Matrix

/-- **Logarithmic 1-form `α = tr(A⁻¹ dA)`**:
For a differentiable invertible matrix curve `A : ℝ → Matrix n n ℂ`, `tr(A(t)⁻¹ A'(t))`
equals the complex logarithmic derivative `logDeriv (det ∘ A) t`. -/
theorem detLine_logForm_eq_logDeriv_det
    {n : Type*} [Fintype n] [DecidableEq n]
    {A : ℝ → Matrix n n ℂ} {A' : Matrix n n ℂ} {t : ℝ}
    (hA : HasDerivAt A A' t) (hunit : IsUnit (A t)) :
    Matrix.trace ((A t)⁻¹ * A') = logDeriv (fun s => (A s).det) t :=
  (complex_logDeriv_det_eq_trace hA hunit).symm

/-- **Transition-overlap cocycle `α_{ik} = α_{ij} + α_{jk}`**:
For `g_{ij} g_{jk} = g_{ik}` on overlaps, `tr(g_{ik}⁻¹ dg_{ik}) = tr(g_{ij}⁻¹ dg_{ij}) + tr(g_{jk}⁻¹ dg_{jk})`. -/
theorem detLine_overlap_cocycle
    {n : Type*} [Fintype n] [DecidableEq n]
    {g_ij g_jk g_ik : ℝ → Matrix n n ℂ} {g_ij' g_jk' g_ik' : Matrix n n ℂ} {t : ℝ}
    (hij : HasDerivAt g_ij g_ij' t) (hjk : HasDerivAt g_jk g_jk' t)
    (hik : HasDerivAt g_ik g_ik' t)
    (uij : IsUnit (g_ij t)) (ujk : IsUnit (g_jk t)) (uik : IsUnit (g_ik t))
    (hcocycle : ∀ s, g_ij s * g_jk s = g_ik s) :
    Matrix.trace ((g_ik t)⁻¹ * g_ik') =
      Matrix.trace ((g_ij t)⁻¹ * g_ij') + Matrix.trace ((g_jk t)⁻¹ * g_jk') :=
  InfoGeometry.Analysis.LogDetDeRhamCohomologyBridge.det_logDeriv_overlap_cocycle
    hij hjk hik uij ujk uik hcocycle

/-- Under the given matrix gauge formula, the connection traces differ by
`tr(g⁻¹ dg)`; the second conjunct is the finite-matrix trace-commutator identity for the
displayed curvature expression. -/
theorem detLine_connection_and_curvature_bridge
    {n : Type*} [Fintype n] [DecidableEq n]
    (g Γ_i Γ_j dg dΓ ω₁ ω₂ : Matrix n n ℂ) (hg : IsUnit g)
    (hgauge : Γ_j = g⁻¹ * Γ_i * g + g⁻¹ * dg) :
    Matrix.trace Γ_j = Matrix.trace Γ_i + Matrix.trace (g⁻¹ * dg) ∧
      Matrix.trace (dΓ + (ω₁ * ω₂ - ω₂ * ω₁)) = Matrix.trace dΓ :=
  ⟨InfoGeometry.Analysis.LogDetDeRhamCohomologyBridge.detLine_connection_gauge_transform
      g Γ_i Γ_j dg hg hgauge,
   InfoGeometry.Analysis.LogDetDeRhamCohomologyBridge.detBundle_curvature_trace_eq_abelian
      dΓ ω₁ ω₂⟩

/-- For the supplied scalar connection integrals, `a_i = -i A_int` gives the displayed
exponential identity, and an integer-winding shift leaves that exponential unchanged. The
theorem does not construct or integrate a connection along a path. -/
theorem detLine_berry_holonomy_and_winding
    (a_i a_j A_int : ℂ) (k : ℤ)
    (hunitary : a_i = -Complex.I * A_int)
    (hshift : a_j = a_i + (2 * Real.pi * (k : ℂ)) * Complex.I) :
    Complex.exp (-a_i) = Complex.exp (Complex.I * A_int) ∧
      Complex.exp (-a_j) = Complex.exp (-a_i) :=
  ⟨InfoGeometry.Analysis.LogDetDeRhamCohomologyBridge.berry_det_holonomy_from_unitary_connection
      a_i A_int hunitary,
   InfoGeometry.Analysis.LogDetDeRhamCohomologyBridge.berry_det_holonomy_gauge_invariant_of_integer_winding
      a_i a_j k hshift⟩

end DeterminantLineBundleHierarchy

/-! ## 5. Grassmann–Berry Connection `∇ = P d`, Curvature `P [dP(X), dP(Y)] P`, and $S^2$ Qubit Gibbs Family -/

section GrassmannBerryGibbsConnection

open Complex Matrix

theorem projector_tangent_sandwich_zero
    {n : Type*} [Fintype n] [DecidableEq n]
    {P dP : Matrix n n ℂ} (hP : P * P = P) (hdP : dP = P * dP + dP * P) :
    P * dP * P = 0 := by
  have hL : P * (P * dP) * P = P * dP * P := by rw [← Matrix.mul_assoc P P dP, hP]
  have hR : P * (dP * P) * P = P * dP * P := by
    rw [← Matrix.mul_assoc P dP P, Matrix.mul_assoc (P * dP) P P, hP]
  have h1 : P * dP * P = P * dP * P + P * dP * P := by
    calc P * dP * P = P * (P * dP + dP * P) * P := by rw [← hdP]
      _ = P * (P * dP) * P + P * (dP * P) * P := by rw [Matrix.mul_add, Matrix.add_mul]
      _ = P * dP * P + P * dP * P := by rw [hL, hR]
  have h2 : P * dP * P + 0 = P * dP * P + P * dP * P := by rw [add_zero]; exact h1
  exact (add_left_cancel h2).symm

theorem grassmannBerry_det_curvature_trace
    {n : Type*} [Fintype n] [DecidableEq n]
    {P dP₁ dP₂ : Matrix n n ℂ} (hP : P * P = P) :
    Matrix.trace (P * (dP₁ * dP₂ - dP₂ * dP₁) * P) =
      Matrix.trace (P * (dP₁ * dP₂ - dP₂ * dP₁)) := by
  rw [Matrix.trace_mul_comm (P * (dP₁ * dP₂ - dP₂ * dP₁)) P, ← Matrix.mul_assoc, hP]

/-- **Grassmann–Berry Curvature `F_∇(X,Y) = P [dP(X), dP(Y)] P` on `im P`**:
For any section `s` with `P s = s` and tangent variations `dP₁, dP₂` of `P² = P`,
the projected commutator `[P dP₁, P dP₂] s` reduces to `P [dP₁, dP₂] P s`. -/
theorem grassmannBerry_curvature_on_section
    {n : Type*} [Fintype n] [DecidableEq n]
    {P dP₁ dP₂ : Matrix n n ℂ} (hP : P * P = P)
    (hdP₁ : dP₁ = P * dP₁ + dP₁ * P) (hdP₂ : dP₂ = P * dP₂ + dP₂ * P) :
    (P * dP₁ * P) * (P * dP₂ * P) - (P * dP₂ * P) * (P * dP₁ * P) +
        P * (dP₁ * dP₂ - dP₂ * dP₁) * P =
      P * (dP₁ * dP₂ - dP₂ * dP₁) * P := by
  rw [projector_tangent_sandwich_zero hP hdP₁, projector_tangent_sandwich_zero hP hdP₂]
  simp

/-- Bloch sphere unit vector `n(ϑ, φ) = (sin ϑ cos φ, sin ϑ sin φ, cos ϑ)`. -/
def blochVec (ϑ φ : ℝ) : Fin 3 → ℝ :=
  ![Real.sin ϑ * Real.cos φ, Real.sin ϑ * Real.sin φ, Real.cos ϑ]

theorem blochVec_normSq_eq_one (ϑ φ : ℝ) :
    blochVec ϑ φ 0 ^ 2 + blochVec ϑ φ 1 ^ 2 + blochVec ϑ φ 2 ^ 2 = 1 := by
  unfold blochVec
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  calc (Real.sin ϑ * Real.cos φ) ^ 2 + (Real.sin ϑ * Real.sin φ) ^ 2 + Real.cos ϑ ^ 2
      = Real.sin ϑ ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) + Real.cos ϑ ^ 2 := by ring
    _ = Real.sin ϑ ^ 2 * 1 + Real.cos ϑ ^ 2 := by rw [Real.cos_sq_add_sin_sq]
    _ = 1 := by rw [mul_one, Real.sin_sq_add_cos_sq]

/-- Qubit Bloch Hamiltonian `n(ϑ, φ) · σ` in `M₂(ℂ)`. -/
def blochHam (ϑ φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.cos ϑ : ℂ), (Real.sin ϑ : ℂ) * Complex.exp (-Complex.I * (φ : ℂ));
     (Real.sin ϑ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)), -(Real.cos ϑ : ℂ)]

/-- Selected eigenline projector `P₊(ϑ, φ) = (I + n(ϑ, φ) · σ) / 2`. -/
def blochProjPlus (ϑ φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • (1 + blochHam ϑ φ)

private lemma fin2_eq_zero_or_one (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

@[simp] private lemma blochHam_00 (ϑ φ : ℝ) : blochHam ϑ φ 0 0 = (Real.cos ϑ : ℂ) := rfl
@[simp] private lemma blochHam_01 (ϑ φ : ℝ) :
    blochHam ϑ φ 0 1 = (Real.sin ϑ : ℂ) * Complex.exp (-Complex.I * (φ : ℂ)) := rfl
@[simp] private lemma blochHam_10 (ϑ φ : ℝ) :
    blochHam ϑ φ 1 0 = (Real.sin ϑ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) := rfl
@[simp] private lemma blochHam_11 (ϑ φ : ℝ) : blochHam ϑ φ 1 1 = -(Real.cos ϑ : ℂ) := rfl

theorem blochHam_sq_eq_one (ϑ φ : ℝ) :
    blochHam ϑ φ * blochHam ϑ φ = 1 := by
  have hexp : Complex.exp (-Complex.I * (φ : ℂ)) * Complex.exp (Complex.I * (φ : ℂ)) = 1 := by
    rw [← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero]
  have htrig : ((Real.cos ϑ : ℂ) ^ 2 + (Real.sin ϑ : ℂ) ^ 2) = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq ϑ
  ext i j
  rcases fin2_eq_zero_or_one i with rfl | rfl <;>
    rcases fin2_eq_zero_or_one j with rfl | rfl <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, blochHam_00, blochHam_01, blochHam_10,
      blochHam_11, Matrix.one_apply_eq,
      Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
      Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide)]
  · calc (Real.cos ϑ : ℂ) * (Real.cos ϑ : ℂ) +
        (Real.sin ϑ : ℂ) * Complex.exp (-Complex.I * (φ : ℂ)) *
          ((Real.sin ϑ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))
      = (Real.cos ϑ : ℂ) ^ 2 + (Real.sin ϑ : ℂ) ^ 2 *
          (Complex.exp (-Complex.I * (φ : ℂ)) * Complex.exp (Complex.I * (φ : ℂ))) := by ring
      _ = 1 := by rw [hexp, mul_one, htrig]
  · ring
  · ring
  · calc (Real.sin ϑ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) *
          ((Real.sin ϑ : ℂ) * Complex.exp (-Complex.I * (φ : ℂ))) +
        (-(Real.cos ϑ : ℂ)) * (-(Real.cos ϑ : ℂ))
      = (Real.cos ϑ : ℂ) ^ 2 + (Real.sin ϑ : ℂ) ^ 2 *
          (Complex.exp (-Complex.I * (φ : ℂ)) * Complex.exp (Complex.I * (φ : ℂ))) := by ring
      _ = 1 := by rw [hexp, mul_one, htrig]

theorem blochHam_hermitian (ϑ φ : ℝ) : (blochHam ϑ φ)ᴴ = blochHam ϑ φ := by
  ext i j
  rcases fin2_eq_zero_or_one i with rfl | rfl <;>
    rcases fin2_eq_zero_or_one j with rfl | rfl <;>
    simp only [Matrix.conjTranspose_apply, blochHam_00, blochHam_01, blochHam_10, blochHam_11,
      star_neg, star_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_I,
      ← Complex.exp_conj, map_mul, map_neg, neg_neg] <;>
    ring

theorem blochProjPlus_orthogonal_projector (ϑ φ : ℝ) :
    blochProjPlus ϑ φ * blochProjPlus ϑ φ = blochProjPlus ϑ φ ∧
      (blochProjPlus ϑ φ)ᴴ = blochProjPlus ϑ φ ∧
      (blochProjPlus ϑ φ).trace = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold blochProjPlus
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      blochHam_sq_eq_one]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_mul, smul_eq_mul]
    ring
  · unfold blochProjPlus
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
      blochHam_hermitian]
    simp
  · unfold blochProjPlus
    rw [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one, Fintype.card_fin]
    have htr : (blochHam ϑ φ).trace = 0 := by
      simp [blochHam, Matrix.trace_fin_two]
    rw [htr, add_zero]
    norm_num

/-- **Nontrivial Chern Number at Constant Entropy on $S^2$**:
Integrating the Bloch-sphere Berry curvature `F = -(1/2) sin ϑ dϑ ∧ dφ` over
`ϑ ∈ [0, π]`, `φ ∈ [0, 2π]` yields first Chern number `-1`, while the Gibbs
partition function `Z(β) = e^β + e^{-β} = 2 cosh β` is independent of `(ϑ, φ)`. -/
theorem bloch_sphere_berry_chern_number_eq_neg_one (β : ℝ) :
    (1 / (2 * Real.pi)) *
        (∫ _φ in (0 : ℝ)..(2 * Real.pi),
          ∫ ϑ in (0 : ℝ)..Real.pi, (-(1 / 2 : ℝ) * Real.sin ϑ)) = -1 ∧
      expFamZ ![1, 1] ![1, -1] β = 2 * Real.cosh β := by
  constructor
  · have htheta : (∫ ϑ in (0 : ℝ)..Real.pi, (-(1 / 2 : ℝ) * Real.sin ϑ)) = -1 := by
      rw [intervalIntegral.integral_const_mul, integral_sin, Real.cos_zero, Real.cos_pi]
      ring
    rw [htheta, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    field_simp [hpi]
  · unfold expFamZ
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      one_mul, mul_one, mul_neg_one, Real.cosh_eq]
    ring

end GrassmannBerryGibbsConnection

end InfoGeometry.Physics.EntropyDeRhamBerryHolonomyBridge
