/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.WeylBerezinianCharacter
import InfoGeometry.Canonical.SouriauMetriplecticBracket
import Mathlib.Tactic.Abel

/-!
# Souriau–Weyl–Contact–Metriplectic Entropodynamics

Extends `SouriauWeylEntropodynamics` and `EntropodynamicThreeWaySplit` with:
1. **Part A — Compatible Poisson & Metric Brackets (`MetriplecticStructure` Realization)**:
   - The Souriau–Heisenberg Poisson bracket
     `souriauPoisson rho F G = Tr(ρ * (F * G - G * F))`,
     satisfying skew-symmetry, self-annihilation, modular-score Casimir degeneracy
     (`souriauPoisson rho (modularScore rho) F = 0`), and Weyl-centering invariance.
   - The `H`-projected symmetric positive-semidefinite Kubo–Mori metric bracket
     `kuboMetricBracket rho H γ F G`, instantiating
     `InfoGeometry.Geometry.MetriplecticStructure (Matrix n n ℝ) ℝ`
     (`souriauWeylMetriplecticSystem`) with `metric_H_casimir`, `poisson_S_casimir`,
     exact energy conservation `Ḣ = 0`, general entropy production
     `Ṡ = γ * densityMetric rho (Π_{H^⊥} Ξ_ρ) (Π_{H^⊥} Ξ_ρ) ≥ 0`, and the
     iso-entropic specialization `Ṡ = γ * densityMetric rho Ξ_ρ Ξ_ρ ≥ 0`
     (strictly positive iff `0 < γ ∧ ∃ i j, rho.eigenvalues i ≠ rho.eigenvalues j`).
2. **Part B — Dynamical 3-Way Metriplectic Decomposition**:
   For any trace-zero density velocity `ρ_dot` (`Tr(ρ_dot) = 0`), packages
   `A := orbitGenerator rho.eigenvalues ρ_dot`,
   `L_iso := inverseResponse rho (isoPart rho ρ_dot)`,
   `γ := radialCoefficient rho ρ_dot`, and `Ξ_ρ := entropyGradient rho`,
   proving `ρ_dot = [A, ρ] + K_ρ(L_iso) + γ • Ξ_ρ`, pairwise `densityMetric rho`-orthogonality,
   `entropyDifferential rho ρ_dot = γ * densityMetric rho Ξ_ρ Ξ_ρ`, strict positivity away
   from equilibrium for `0 < γ`, and equilibrium vanishing `γ • Ξ_ρ = 0`.
3. **Part C — Explicit Thermodynamic Contact Geometry**:
   `ThermodynamicContactSpace n := ℝ × Matrix n n ℝ`, Gibbs–Duhem contact 1-form
   `contactForm ρ (δz, δH) = δz - Tr(ρ * δH)`, Reeb vector `reebVector = (1, 0)`,
   presymplectic 2-form `contactDifferential rho u v = souriauPoisson rho u.2 v.2`,
   exact contact splitting `v = horizPart ρ v + contactForm ρ v • reebVector`, and
   Weyl-center / Weyl-shift kernel membership.
-/

set_option autoImplicit false

namespace InfoGeometry.Canonical.SouriauWeylContactMetriplectic

open KuboMoriBogoliubov
open InfoGeometry.Canonical
open InfoGeometry.Canonical.CoarseGrainedOrbitFibration
open InfoGeometry.Canonical.SouriauBKMPeirceReduction
open InfoGeometry.Canonical.SouriauWeylEntropodynamics
open InfoGeometry.Canonical.EntropodynamicThreeWaySplit
open InfoGeometry.Geometry

noncomputable section

private lemma scalar_sub_add_sub_comm (a b c d : ℝ) :
    (a - b) + (c - d) = (a + c) - (b + d) := by
  ring

private lemma scalar_mul_sub (r a b : ℝ) :
    r * (a - b) = r * a - r * b := by
  ring

private lemma scalar_eq_pos_of_mul_pos {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : 0 < a * b) : 0 < a ∧ 0 < b := by
  have ha_ne : a ≠ 0 := by
    intro h
    rw [h, zero_mul] at hab
    exact lt_irrefl 0 hab
  have hb_ne : b ≠ 0 := by
    intro h
    rw [h, mul_zero] at hab
    exact lt_irrefl 0 hab
  exact ⟨lt_of_le_of_ne ha ha_ne.symm, lt_of_le_of_ne hb hb_ne.symm⟩

section PartA_MetriplecticBrackets

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Souriau–Heisenberg Poisson Bracket** on matrix observables at a faithful density state
`ρ`: `{F, G}_ρ = Tr(ρ * (F * G - G * F))`. -/
def souriauPoisson (rho : FaithfulDensityState n) (F G : Matrix n n ℝ) : ℝ :=
  Matrix.trace (rho.densityMatrix * (F * G - G * F))

/-- Skew-symmetry of the Souriau–Heisenberg Poisson bracket: `{F, G}_ρ = -{G, F}_ρ`. -/
theorem souriauPoisson_skew (rho : FaithfulDensityState n) (F G : Matrix n n ℝ) :
    souriauPoisson rho F G = -souriauPoisson rho G F := by
  unfold souriauPoisson
  have hneg : F * G - G * F = -(G * F - F * G) := (neg_sub (G * F) (F * G)).symm
  rw [hneg, Matrix.mul_neg, Matrix.trace_neg]

/-- Self-annihilation of the Souriau–Heisenberg Poisson bracket: `{F, F}_ρ = 0`. -/
theorem souriauPoisson_self (rho : FaithfulDensityState n) (F : Matrix n n ℝ) :
    souriauPoisson rho F F = 0 := by
  unfold souriauPoisson
  rw [sub_self, Matrix.mul_zero, Matrix.trace_zero]

/-- Any observable commuting with `rho.densityMatrix` is a Casimir of `souriauPoisson rho`. -/
theorem souriauPoisson_eq_zero_of_commute (rho : FaithfulDensityState n)
    (S F : Matrix n n ℝ) (hcomm : Commute rho.densityMatrix S) :
    souriauPoisson rho S F = 0 := by
  unfold souriauPoisson
  rw [mul_sub, Matrix.trace_sub]
  have hcyc :
      Matrix.trace (rho.densityMatrix * (S * F)) =
        Matrix.trace (rho.densityMatrix * (F * S)) := by
    calc
      Matrix.trace (rho.densityMatrix * (S * F))
          = Matrix.trace ((rho.densityMatrix * S) * F) := by rw [mul_assoc]
      _ = Matrix.trace ((S * rho.densityMatrix) * F) := by rw [hcomm.eq]
      _ = Matrix.trace (S * (rho.densityMatrix * F)) := by rw [mul_assoc]
      _ = Matrix.trace ((rho.densityMatrix * F) * S) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace (rho.densityMatrix * (F * S)) := by rw [mul_assoc]
  rw [hcyc, sub_self]

/-- The density matrix `rho.densityMatrix` commutes with `modularScore rho`. -/
theorem commute_densityMatrix_modularScore (rho : FaithfulDensityState n) :
    Commute rho.densityMatrix (modularScore rho) := by
  change Matrix.diagonal rho.eigenvalues * modularScore rho =
    modularScore rho * Matrix.diagonal rho.eigenvalues
  ext i j
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases h : i = j
  · subst h
    rw [mul_comm]
  · simp [modularScore, h]

/-- **Modular-Score Casimir Degeneracy:** `{modularScore rho, F}_ρ = 0` for every `F`. -/
theorem souriauPoisson_modularScore_casimir (rho : FaithfulDensityState n)
    (F : Matrix n n ℝ) :
    souriauPoisson rho (modularScore rho) F = 0 :=
  souriauPoisson_eq_zero_of_commute rho (modularScore rho) F
    (commute_densityMatrix_modularScore rho)

/-- Shifting the left argument by a scalar multiple of the identity leaves
`souriauPoisson rho` invariant. -/
theorem souriauPoisson_add_smul_one_left (rho : FaithfulDensityState n)
    (F G : Matrix n n ℝ) (c : ℝ) :
    souriauPoisson rho (F + c • (1 : Matrix n n ℝ)) G = souriauPoisson rho F G := by
  unfold souriauPoisson
  have hcomm : (F + c • (1 : Matrix n n ℝ)) * G - G * (F + c • (1 : Matrix n n ℝ)) =
      F * G - G * F := by
    rw [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one]
    abel
  rw [hcomm]

/-- Shifting the right argument by a scalar multiple of the identity leaves
`souriauPoisson rho` invariant. -/
theorem souriauPoisson_add_smul_one_right (rho : FaithfulDensityState n)
    (F G : Matrix n n ℝ) (c : ℝ) :
    souriauPoisson rho F (G + c • (1 : Matrix n n ℝ)) = souriauPoisson rho F G := by
  rw [souriauPoisson_skew, souriauPoisson_add_smul_one_left, ← souriauPoisson_skew]

/-- **Weyl-Center Invariance of `souriauPoisson` (Left):**
replacing `F` with `weylCenter rho.densityMatrix F` preserves `souriauPoisson`. -/
theorem souriauPoisson_weylCenter_left (rho : FaithfulDensityState n)
    (F G : Matrix n n ℝ) :
    souriauPoisson rho (weylCenter rho.densityMatrix F) G = souriauPoisson rho F G := by
  unfold weylCenter
  rw [sub_eq_add_neg, ← neg_smul]
  exact souriauPoisson_add_smul_one_left rho F G (-Matrix.trace (rho.densityMatrix * F))

/-- **Weyl-Center Invariance of `souriauPoisson` (Right):**
replacing `G` with `weylCenter rho.densityMatrix G` preserves `souriauPoisson`. -/
theorem souriauPoisson_weylCenter_right (rho : FaithfulDensityState n)
    (F G : Matrix n n ℝ) :
    souriauPoisson rho F (weylCenter rho.densityMatrix G) = souriauPoisson rho F G := by
  rw [souriauPoisson_skew, souriauPoisson_weylCenter_left, ← souriauPoisson_skew]

/-- **Joint Weyl-Center Invariance of `souriauPoisson`:**
`{weylCenter ρ F, weylCenter ρ G}_ρ = {F, G}_ρ`. -/
theorem souriauPoisson_weylCenter_invariant (rho : FaithfulDensityState n)
    (F G : Matrix n n ℝ) :
    souriauPoisson rho (weylCenter rho.densityMatrix F) (weylCenter rho.densityMatrix G) =
      souriauPoisson rho F G := by
  rw [souriauPoisson_weylCenter_left, souriauPoisson_weylCenter_right]

/-- `densityMetric rho`-orthogonal projection `Π_{H^⊥}` onto the orthogonal complement of
the centered Hamiltonian response `kuboResponse rho (center rho H)`. -/
def energyOrthogProj (rho : FaithfulDensityState n) (H X : Matrix n n ℝ) : Matrix n n ℝ :=
  let v := kuboResponse rho (center rho H)
  if v = 0 then X else X - (densityMetric rho X v / densityMetric rho v v) • v

/-- `energyOrthogProj` annihilates the centered Hamiltonian response `kuboResponse rho (center rho H)`. -/
theorem energyOrthogProj_self_eq_zero (rho : FaithfulDensityState n) (H : Matrix n n ℝ) :
    energyOrthogProj rho H (kuboResponse rho (center rho H)) = 0 := by
  unfold energyOrthogProj
  dsimp only
  by_cases hv : kuboResponse rho (center rho H) = 0
  · simp [hv]
  · simp only [hv, ↓reduceIte]
    have hpos : densityMetric rho (kuboResponse rho (center rho H))
        (kuboResponse rho (center rho H)) ≠ 0 :=
      (densityMetric_strict rho _ hv).ne'
    rw [div_self hpos, one_smul, sub_self]

/-- `energyOrthogProj` is invariant under Weyl shifts `H ↦ H + c • 1`. -/
theorem energyOrthogProj_weyl_invariant (rho : FaithfulDensityState n)
    (H X : Matrix n n ℝ) (c : ℝ) :
    energyOrthogProj rho (H + c • (1 : Matrix n n ℝ)) X = energyOrthogProj rho H X := by
  simp only [energyOrthogProj, center_gauge_invariant]

/-- When `kuboResponse rho (center rho H)` is `densityMetric rho`-orthogonal to `X`,
`energyOrthogProj rho H X = X`. -/
theorem energyOrthogProj_eq_self_of_orthogonal (rho : FaithfulDensityState n)
    (H X : Matrix n n ℝ)
    (horth : densityMetric rho X (kuboResponse rho (center rho H)) = 0) :
    energyOrthogProj rho H X = X := by
  unfold energyOrthogProj
  dsimp only
  by_cases hv : kuboResponse rho (center rho H) = 0
  · simp [hv]
  · simp [hv, horth]

/-- **`H`-Projected Kubo–Mori Metric Bracket:**
`(F, G)_H = γ * g_ρ(Π_{H^⊥}(K_ρ(center ρ F)), Π_{H^⊥}(K_ρ(center ρ G)))`.
Automatically annihilates `H`, is symmetric, positive-semidefinite for `0 ≤ γ`, and
Weyl-gauge invariant in `H`, `F`, and `G`. -/
def kuboMetricBracket (rho : FaithfulDensityState n) (H : Matrix n n ℝ) (γ : ℝ)
    (F G : Matrix n n ℝ) : ℝ :=
  γ * densityMetric rho
    (energyOrthogProj rho H (kuboResponse rho (center rho F)))
    (energyOrthogProj rho H (kuboResponse rho (center rho G)))

/-- Symmetry of `kuboMetricBracket`. -/
theorem kuboMetricBracket_symm (rho : FaithfulDensityState n) (H : Matrix n n ℝ) (γ : ℝ)
    (F G : Matrix n n ℝ) :
    kuboMetricBracket rho H γ F G = kuboMetricBracket rho H γ G F := by
  unfold kuboMetricBracket
  rw [metric_symm]

/-- Energy-Casimir degeneracy of `kuboMetricBracket`: `(H, F)_H = 0` for every `F`. -/
theorem kuboMetricBracket_H_casimir (rho : FaithfulDensityState n) (H : Matrix n n ℝ) (γ : ℝ)
    (F : Matrix n n ℝ) :
    kuboMetricBracket rho H γ H F = 0 := by
  unfold kuboMetricBracket
  rw [energyOrthogProj_self_eq_zero, metric_symm, metric_zero_right, mul_zero]

/-- Positive semidefiniteness of `kuboMetricBracket` when `0 ≤ γ`. -/
theorem kuboMetricBracket_nonneg (rho : FaithfulDensityState n) (H : Matrix n n ℝ)
    (γ : ℝ) (hγ : 0 ≤ γ) (F : Matrix n n ℝ) :
    0 ≤ kuboMetricBracket rho H γ F F := by
  unfold kuboMetricBracket
  exact mul_nonneg hγ (densityMetric_nonnegative rho _)

/-- Exact Weyl-gauge invariance of `kuboMetricBracket` under independent shifts of `H, F, G`. -/
theorem kuboMetricBracket_weyl_invariant (rho : FaithfulDensityState n)
    (H F G : Matrix n n ℝ) (γ cH cF cG : ℝ) :
    kuboMetricBracket rho (H + cH • (1 : Matrix n n ℝ)) γ
        (F + cF • (1 : Matrix n n ℝ)) (G + cG • (1 : Matrix n n ℝ)) =
      kuboMetricBracket rho H γ F G := by
  unfold kuboMetricBracket
  simp only [energyOrthogProj_weyl_invariant, center_gauge_invariant]

/-- `center rho (modularScore rho) = modularScore rho`. -/
theorem center_modularScore (rho : FaithfulDensityState n) :
    center rho (modularScore rho) = modularScore rho := by
  rw [modularScore_is_centered, center_idempotent]

/-- Evaluation of `kuboMetricBracket` on `(modularScore rho, modularScore rho)` equals
`γ * densityMetric rho (Π_{H^⊥} Ξ_ρ) (Π_{H^⊥} Ξ_ρ)`. -/
theorem kuboMetricBracket_modularScore_self (rho : FaithfulDensityState n)
    (H : Matrix n n ℝ) (γ : ℝ) :
    kuboMetricBracket rho H γ (modularScore rho) (modularScore rho) =
      γ * densityMetric rho
        (energyOrthogProj rho H (entropyGradient rho))
        (energyOrthogProj rho H (entropyGradient rho)) := by
  unfold kuboMetricBracket
  rw [center_modularScore]
  rfl

/-- **Souriau–Weyl Metriplectic System (`MetriplecticStructure` Realization):**
Packages `(Matrix n n ℝ, H, modularScore rho, souriauPoisson rho, kuboMetricBracket rho H γ)`
as a genuine `InfoGeometry.Geometry.MetriplecticStructure (Matrix n n ℝ) ℝ`. -/
def souriauWeylMetriplecticSystem (rho : FaithfulDensityState n)
    (H : Matrix n n ℝ) (γ : ℝ) (hγ : 0 ≤ γ) :
    MetriplecticStructure (Matrix n n ℝ) ℝ where
  H := H
  S := modularScore rho
  poisson := souriauPoisson rho
  metric := kuboMetricBracket rho H γ
  poisson_skew := souriauPoisson_skew rho
  poisson_self := souriauPoisson_self rho
  metric_symm := kuboMetricBracket_symm rho H γ
  metric_H_casimir := kuboMetricBracket_H_casimir rho H γ
  poisson_S_casimir := souriauPoisson_modularScore_casimir rho
  metric_nonneg := kuboMetricBracket_nonneg rho H γ hγ

/-- **First Law (Energy Conservation):** `Ḣ = {H, H}_ρ + (H, S)_H = 0`. -/
theorem souriauWeylMetriplectic_energy_conservation (rho : FaithfulDensityState n)
    (H : Matrix n n ℝ) (γ : ℝ) (hγ : 0 ≤ γ) :
    (souriauWeylMetriplecticSystem rho H γ hγ).poisson H H +
      (souriauWeylMetriplecticSystem rho H γ hγ).metric H (modularScore rho) = 0 :=
  (souriauWeylMetriplecticSystem rho H γ hγ).energy_conservation

/-- **General Second Law (Projected Entropy Production):**
`Ṡ = γ * g_ρ(Π_{H^⊥} Ξ_ρ, Π_{H^⊥} Ξ_ρ) ≥ 0`. -/
theorem souriauWeylMetriplectic_entropy_production (rho : FaithfulDensityState n)
    (H : Matrix n n ℝ) (γ : ℝ) (hγ : 0 ≤ γ) :
    (souriauWeylMetriplecticSystem rho H γ hγ).poisson (modularScore rho) H +
        (souriauWeylMetriplecticSystem rho H γ hγ).metric (modularScore rho) (modularScore rho) =
      γ * densityMetric rho
        (energyOrthogProj rho H (entropyGradient rho))
        (energyOrthogProj rho H (entropyGradient rho)) ∧
    0 ≤ (souriauWeylMetriplecticSystem rho H γ hγ).poisson (modularScore rho) H +
        (souriauWeylMetriplecticSystem rho H γ hγ).metric (modularScore rho) (modularScore rho) := by
  let sys := souriauWeylMetriplecticSystem rho H γ hγ
  have heq : sys.poisson (modularScore rho) H +
      sys.metric (modularScore rho) (modularScore rho) =
      γ * densityMetric rho
        (energyOrthogProj rho H (entropyGradient rho))
        (energyOrthogProj rho H (entropyGradient rho)) := by
    change souriauPoisson rho (modularScore rho) H +
      kuboMetricBracket rho H γ (modularScore rho) (modularScore rho) = _
    rw [souriauPoisson_modularScore_casimir, zero_add, kuboMetricBracket_modularScore_self]
  exact ⟨heq, sys.entropy_total_evolution_nonnegative⟩

/-- Helper: trace of `kuboResponse rho X` equals `meanScore rho X`. -/
theorem trace_kuboResponse_eq_meanScore (rho : FaithfulDensityState n) (X : Matrix n n ℝ) :
    Matrix.trace (kuboResponse rho X) = meanScore rho X := by
  unfold meanScore
  rw [rho.bkmBilinForm_one_left]
  unfold Matrix.trace
  apply Finset.sum_congr rfl
  intro i _
  simp [Matrix.diag_apply, kuboResponse, FaithfulDensityState.bkmWeight]

/-- Helper: `entropyDifferential rho (kuboResponse rho (center rho H)) = 0` is equivalent to
`densityMetric rho (entropyGradient rho) (kuboResponse rho (center rho H)) = 0`. -/
theorem entropyDifferential_centered_eq_metric_gradient (rho : FaithfulDensityState n)
    (H : Matrix n n ℝ) :
    entropyDifferential rho (kuboResponse rho (center rho H)) =
      densityMetric rho (entropyGradient rho) (kuboResponse rho (center rho H)) := by
  rw [metric_symm, ← gradient_is_entropy_dual]
  rw [trace_kuboResponse_eq_meanScore, mean_center_zero]

/-- Helper: when `meanScore rho H = 0` and `entropyDifferential rho (kuboResponse rho H) = 0`,
`entropyDifferential rho (kuboResponse rho (center rho H)) = 0`. -/
theorem centered_iso_of_meanScore_zero (rho : FaithfulDensityState n) (H : Matrix n n ℝ)
    (hmean : meanScore rho H = 0)
    (hiso : entropyDifferential rho (kuboResponse rho H) = 0) :
    entropyDifferential rho (kuboResponse rho (center rho H)) = 0 := by
  have hcenter : center rho H = H := by
    change H - meanScore rho H • (1 : Matrix n n ℝ) = H
    rw [hmean, zero_smul, sub_zero]
  rw [hcenter, hiso]

/-- **Iso-Entropic Specialization (Centered Formulation):**
Whenever `entropyDifferential rho (kuboResponse rho (center rho H)) = 0`,
`Ṡ = γ * densityMetric rho Ξ_ρ Ξ_ρ ≥ 0`, and `Ṡ > 0 ↔ 0 < γ ∧ ∃ i j, rho.eigenvalues i ≠ rho.eigenvalues j`. -/
theorem souriauWeylMetriplectic_entropy_production_of_iso_centered
    (rho : FaithfulDensityState n) (H : Matrix n n ℝ) (γ : ℝ) (hγ : 0 ≤ γ)
    (hiso : entropyDifferential rho (kuboResponse rho (center rho H)) = 0) :
    (souriauWeylMetriplecticSystem rho H γ hγ).poisson (modularScore rho) H +
        (souriauWeylMetriplecticSystem rho H γ hγ).metric (modularScore rho) (modularScore rho) =
      γ * densityMetric rho (entropyGradient rho) (entropyGradient rho) ∧
    0 ≤ (souriauWeylMetriplecticSystem rho H γ hγ).poisson (modularScore rho) H +
        (souriauWeylMetriplecticSystem rho H γ hγ).metric (modularScore rho) (modularScore rho) ∧
    (0 < (souriauWeylMetriplecticSystem rho H γ hγ).poisson (modularScore rho) H +
        (souriauWeylMetriplecticSystem rho H γ hγ).metric (modularScore rho) (modularScore rho) ↔
      0 < γ ∧ ∃ i j, rho.eigenvalues i ≠ rho.eigenvalues j) := by
  have horth : densityMetric rho (entropyGradient rho) (kuboResponse rho (center rho H)) = 0 := by
    rw [← entropyDifferential_centered_eq_metric_gradient]
    exact hiso
  have hproj : energyOrthogProj rho H (entropyGradient rho) = entropyGradient rho :=
    energyOrthogProj_eq_self_of_orthogonal rho H (entropyGradient rho) horth
  obtain ⟨hprod, hnonneg⟩ := souriauWeylMetriplectic_entropy_production rho H γ hγ
  rw [hproj] at hprod
  refine ⟨hprod, hnonneg, ?_⟩
  rw [hprod]
  constructor
  · intro hpos
    obtain ⟨hγ_pos, hgrad_pos⟩ :=
      scalar_eq_pos_of_mul_pos hγ (densityMetric_nonnegative rho (entropyGradient rho)) hpos
    refine ⟨hγ_pos, ?_⟩
    by_contra hconst
    push Not at hconst
    have hgrad_zero : entropyGradient rho = 0 :=
      (gradient_zero_iff_constant rho).mpr hconst
    rw [hgrad_zero, metric_zero_right] at hgrad_pos
    exact lt_irrefl 0 hgrad_pos
  · rintro ⟨hγ_pos, i, j, hij⟩
    have hgrad_ne : entropyGradient rho ≠ 0 := by
      intro hzero
      exact hij ((gradient_zero_iff_constant rho).mp hzero i j)
    exact mul_pos hγ_pos (densityMetric_strict rho (entropyGradient rho) hgrad_ne)

/-- **Iso-Entropic Specialization (Zero-Mean Hamiltonian Formulation):**
When `meanScore rho H = 0` (`Tr(ρ H) = 0`) and `entropyDifferential rho (kuboResponse rho H) = 0`,
`Ṡ = γ * densityMetric rho Ξ_ρ Ξ_ρ ≥ 0`, strictly positive iff
`0 < γ ∧ ∃ i j, rho.eigenvalues i ≠ rho.eigenvalues j`. -/
theorem souriauWeylMetriplectic_entropy_production_of_iso
    (rho : FaithfulDensityState n) (H : Matrix n n ℝ) (γ : ℝ) (hγ : 0 ≤ γ)
    (hmean : meanScore rho H = 0)
    (hiso : entropyDifferential rho (kuboResponse rho H) = 0) :
    (souriauWeylMetriplecticSystem rho H γ hγ).poisson (modularScore rho) H +
        (souriauWeylMetriplecticSystem rho H γ hγ).metric (modularScore rho) (modularScore rho) =
      γ * densityMetric rho (entropyGradient rho) (entropyGradient rho) ∧
    0 ≤ (souriauWeylMetriplecticSystem rho H γ hγ).poisson (modularScore rho) H +
        (souriauWeylMetriplecticSystem rho H γ hγ).metric (modularScore rho) (modularScore rho) ∧
    (0 < (souriauWeylMetriplecticSystem rho H γ hγ).poisson (modularScore rho) H +
        (souriauWeylMetriplecticSystem rho H γ hγ).metric (modularScore rho) (modularScore rho) ↔
      0 < γ ∧ ∃ i j, rho.eigenvalues i ≠ rho.eigenvalues j) :=
  souriauWeylMetriplectic_entropy_production_of_iso_centered rho H γ hγ
    (centered_iso_of_meanScore_zero rho H hmean hiso)

end PartA_MetriplecticBrackets

section PartB_DynamicalThreeWaySplit

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Dynamical 3-Way Metriplectic Decomposition:**
For any trace-zero density tangent `ρ_dot` (`Tr(ρ_dot) = 0`), setting
- `A := orbitGenerator rho.eigenvalues ρ_dot`,
- `L_iso := inverseResponse rho (isoPart rho ρ_dot)`,
- `γ := radialCoefficient rho ρ_dot`,
- `Ξ_ρ := entropyGradient rho`,
establishes:
1. Exact 3-way decomposition `ρ_dot = (A * ρ - ρ * A) + K_ρ(L_iso) + γ • Ξ_ρ`,
2. Commutation `[ρ, L_iso] = 0`, `[ρ, K_ρ(L_iso)] = 0`, `[ρ, γ • Ξ_ρ] = 0`,
3. Pairwise `densityMetric rho`-orthogonality of all three summands,
4. Entropy production identity `entropyDifferential rho ρ_dot = γ * densityMetric rho Ξ_ρ Ξ_ρ`,
5. Strict positivity `0 < γ → (∃ i j, rho.eigenvalues i ≠ rho.eigenvalues j) → 0 < entropyDifferential rho ρ_dot`,
6. Equilibrium vanishing `(∀ i j, rho.eigenvalues i = rho.eigenvalues j) → γ • Ξ_ρ = 0`. -/
theorem dynamical_three_way_metriplectic_decomposition
    (rho : FaithfulDensityState n) (ρ_dot : Matrix n n ℝ)
    (hTr : Matrix.trace ρ_dot = 0) :
    let A := orbitGenerator rho.eigenvalues ρ_dot
    let L_iso := inverseResponse rho (isoPart rho ρ_dot)
    let γ := radialCoefficient rho ρ_dot
    let Ξ_ρ := entropyGradient rho
    ρ_dot = (A * rho.densityMatrix - rho.densityMatrix * A) +
        kuboResponse rho L_iso + γ • Ξ_ρ ∧
      Commute rho.densityMatrix L_iso ∧
      Commute rho.densityMatrix (kuboResponse rho L_iso) ∧
      Commute rho.densityMatrix (γ • Ξ_ρ) ∧
      densityMetric rho (A * rho.densityMatrix - rho.densityMatrix * A)
        (kuboResponse rho L_iso) = 0 ∧
      densityMetric rho (A * rho.densityMatrix - rho.densityMatrix * A)
        (γ • Ξ_ρ) = 0 ∧
      densityMetric rho (kuboResponse rho L_iso) (γ • Ξ_ρ) = 0 ∧
      entropyDifferential rho ρ_dot = γ * densityMetric rho Ξ_ρ Ξ_ρ ∧
      (0 < γ → (∃ i j, rho.eigenvalues i ≠ rho.eigenvalues j) →
        0 < entropyDifferential rho ρ_dot) ∧
      ((∀ i j, rho.eigenvalues i = rho.eigenvalues j) → γ • Ξ_ρ = 0) := by
  dsimp only
  have hsplit := entropodynamic_three_way rho ρ_dot hTr
  have hresp : kuboResponse rho (inverseResponse rho (isoPart rho ρ_dot)) = isoPart rho ρ_dot :=
    response_inverse rho (isoPart rho ρ_dot)
  have hcomm_Liso : Commute rho.densityMatrix (inverseResponse rho (isoPart rho ρ_dot)) := by
    change Matrix.diagonal rho.eigenvalues * inverseResponse rho (isoPart rho ρ_dot) =
      inverseResponse rho (isoPart rho ρ_dot) * Matrix.diagonal rho.eigenvalues
    ext i j
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases h : rho.eigenvalues i = rho.eigenvalues j
    · simp [inverseResponse, h, mul_comm]
    · simp [inverseResponse, iso_support rho ρ_dot i j h]
  have hcomm_Kiso : Commute rho.densityMatrix
      (kuboResponse rho (inverseResponse rho (isoPart rho ρ_dot))) := by
    rw [hresp]
    exact hsplit.2.1
  have hcomm_rad : Commute rho.densityMatrix
      (radialCoefficient rho ρ_dot • entropyGradient rho) :=
    hsplit.2.2.1
  have horth_12 :
      densityMetric rho
          (orbitGenerator rho.eigenvalues ρ_dot * rho.densityMatrix -
            rho.densityMatrix * orbitGenerator rho.eigenvalues ρ_dot)
          (kuboResponse rho (inverseResponse rho (isoPart rho ρ_dot))) = 0 := by
    rw [hresp]
    change densityMetric rho
      (orbitGenerator rho.eigenvalues ρ_dot * Matrix.diagonal rho.eigenvalues -
        Matrix.diagonal rho.eigenvalues * orbitGenerator rho.eigenvalues ρ_dot)
      (isoPart rho ρ_dot) = 0
    rw [← orbit_part_commutator]
    exact hsplit.2.2.2.1
  have horth_13 :
      densityMetric rho
          (orbitGenerator rho.eigenvalues ρ_dot * rho.densityMatrix -
            rho.densityMatrix * orbitGenerator rho.eigenvalues ρ_dot)
          (radialCoefficient rho ρ_dot • entropyGradient rho) = 0 := by
    change densityMetric rho
      (orbitGenerator rho.eigenvalues ρ_dot * Matrix.diagonal rho.eigenvalues -
        Matrix.diagonal rho.eigenvalues * orbitGenerator rho.eigenvalues ρ_dot)
      (radialPart rho ρ_dot) = 0
    rw [← orbit_part_commutator]
    exact hsplit.2.2.2.2.1
  have horth_23 :
      densityMetric rho
          (kuboResponse rho (inverseResponse rho (isoPart rho ρ_dot)))
          (radialCoefficient rho ρ_dot • entropyGradient rho) = 0 := by
    rw [hresp]
    exact hsplit.2.2.2.2.2.1
  have hent_prod : entropyDifferential rho ρ_dot =
      radialCoefficient rho ρ_dot * densityMetric rho (entropyGradient rho) (entropyGradient rho) := by
    calc
      entropyDifferential rho ρ_dot
          = entropyDifferential rho (radialPart rho ρ_dot) := hsplit.2.2.2.2.2.2.2.symm
      _ = densityMetric rho (radialPart rho ρ_dot) (entropyGradient rho) :=
            (gradient_is_entropy_dual rho _ (trace_radial rho ρ_dot)).symm
      _ = radialCoefficient rho ρ_dot *
            densityMetric rho (entropyGradient rho) (entropyGradient rho) := by
            unfold radialPart
            exact metric_smul_left rho _ _ _
  refine ⟨?_, hcomm_Liso, hcomm_Kiso, hcomm_rad, horth_12, horth_13, horth_23, hent_prod, ?_, ?_⟩
  · rw [hresp]
    exact hsplit.1
  · intro hγ_pos ⟨i, j, hij⟩
    rw [hent_prod]
    have hgrad_ne : entropyGradient rho ≠ 0 := by
      intro hzero
      exact hij ((gradient_zero_iff_constant rho).mp hzero i j)
    exact mul_pos hγ_pos (densityMetric_strict rho (entropyGradient rho) hgrad_ne)
  · intro hconst
    exact radial_zero_at_equilibrium rho hconst ρ_dot

/-- Compatibility between the dynamical 3-way decomposition and the `MetriplecticStructure`
entropy production rate when `0 ≤ radialCoefficient rho ρ_dot` and `H` is centered iso-entropic. -/
theorem dynamical_entropy_matches_metriplectic_of_iso
    (rho : FaithfulDensityState n) (H ρ_dot : Matrix n n ℝ)
    (hTr : Matrix.trace ρ_dot = 0)
    (hγ : 0 ≤ radialCoefficient rho ρ_dot)
    (hiso : entropyDifferential rho (kuboResponse rho (center rho H)) = 0) :
    entropyDifferential rho ρ_dot =
      (souriauWeylMetriplecticSystem rho H (radialCoefficient rho ρ_dot) hγ).poisson
          (modularScore rho) H +
        (souriauWeylMetriplecticSystem rho H (radialCoefficient rho ρ_dot) hγ).metric
          (modularScore rho) (modularScore rho) := by
  have hdyn := (dynamical_three_way_metriplectic_decomposition rho ρ_dot hTr).2.2.2.2.2.2.2.1
  have hmet := (souriauWeylMetriplectic_entropy_production_of_iso_centered rho H
    (radialCoefficient rho ρ_dot) hγ hiso).1
  rw [hdyn, ← hmet]

end PartB_DynamicalThreeWaySplit

section PartC_ThermodynamicContactGeometry

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Thermodynamic Contact Space** `ℝ × Matrix n n ℝ` with Massieu/action coordinate `δz`
and score/Hamiltonian tangent `δH`. -/
abbrev ThermodynamicContactSpace (n : Type*) := ℝ × Matrix n n ℝ

/-- **Gibbs–Duhem Contact 1-Form:** `α_ρ(δz, δH) = δz - Tr(ρ * δH)`. -/
def contactForm (ρ : Matrix n n ℝ) : ThermodynamicContactSpace n →ₗ[ℝ] ℝ where
  toFun v := v.1 - Matrix.trace (ρ * v.2)
  map_add' u v := by
    simp only [Prod.fst_add, Prod.snd_add, mul_add, Matrix.trace_add]
    exact (scalar_sub_add_sub_comm u.1 (Matrix.trace (ρ * u.2)) v.1 (Matrix.trace (ρ * v.2))).symm
  map_smul' r v := by
    change (r * v.1) - Matrix.trace (ρ * (r • v.2)) = r * (v.1 - Matrix.trace (ρ * v.2))
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    exact (scalar_mul_sub r v.1 (Matrix.trace (ρ * v.2))).symm

/-- **Reeb Vector Field** on the thermodynamic contact space: `R_α = (1, 0)`. -/
def reebVector : ThermodynamicContactSpace n := (1, 0)

/-- **Presymplectic / Souriau 2-Form on Contact Space:**
`dα_ρ((δz₁, δH₁), (δz₂, δH₂)) = {δH₁, δH₂}_ρ = Tr(ρ * (δH₁ * δH₂ - δH₂ * δH₁))`. -/
def contactDifferential (rho : FaithfulDensityState n)
    (u v : ThermodynamicContactSpace n) : ℝ :=
  souriauPoisson rho u.2 v.2

/-- Reeb normalization: `α_ρ(R_α) = 1`. -/
theorem contactForm_reeb (ρ : Matrix n n ℝ) :
    contactForm ρ (reebVector (n := n)) = 1 := by
  simp [contactForm, reebVector]

/-- Left contraction with the Reeb vector kills the contact 2-form: `dα_ρ(R_α, v) = 0`. -/
theorem contactDifferential_reeb_left (rho : FaithfulDensityState n)
    (v : ThermodynamicContactSpace n) :
    contactDifferential rho reebVector v = 0 := by
  unfold contactDifferential reebVector souriauPoisson
  simp

/-- Right contraction with the Reeb vector kills the contact 2-form: `dα_ρ(u, R_α) = 0`. -/
theorem contactDifferential_reeb_right (rho : FaithfulDensityState n)
    (u : ThermodynamicContactSpace n) :
    contactDifferential rho u reebVector = 0 := by
  unfold contactDifferential reebVector souriauPoisson
  simp

/-- Skew-symmetry of `contactDifferential`. -/
theorem contactDifferential_skew (rho : FaithfulDensityState n)
    (u v : ThermodynamicContactSpace n) :
    contactDifferential rho u v = -contactDifferential rho v u :=
  souriauPoisson_skew rho u.2 v.2

/-- Horizontal contact distribution projection onto `ker (contactForm ρ)`:
`horizPart ρ v = v - (contactForm ρ v) • reebVector`. -/
def horizPart (ρ : Matrix n n ℝ) (v : ThermodynamicContactSpace n) :
    ThermodynamicContactSpace n :=
  v - contactForm ρ v • reebVector

/-- `horizPart ρ v` lies in `ker (contactForm ρ)`. -/
theorem contactForm_horizPart (ρ : Matrix n n ℝ) (v : ThermodynamicContactSpace n) :
    contactForm ρ (horizPart ρ v) = 0 := by
  unfold horizPart
  rw [map_sub, map_smul, smul_eq_mul, contactForm_reeb, mul_one, sub_self]

/-- **Exact Contact Splitting:** every contact tangent decomposes as
`v = horizPart ρ v + (contactForm ρ v) • reebVector` with `contactForm ρ (horizPart ρ v) = 0`. -/
theorem contact_splitting (ρ : Matrix n n ℝ) (v : ThermodynamicContactSpace n) :
    v = horizPart ρ v + contactForm ρ v • reebVector ∧
      contactForm ρ (horizPart ρ v) = 0 := by
  refine ⟨?_, contactForm_horizPart ρ v⟩
  unfold horizPart
  exact (sub_add_cancel v (contactForm ρ v • reebVector)).symm

/-- `contactDifferential` depends only on the horizontal contact components. -/
theorem contactDifferential_horizPart (rho : FaithfulDensityState n)
    (u v : ThermodynamicContactSpace n) :
    contactDifferential rho (horizPart rho.densityMatrix u) (horizPart rho.densityMatrix v) =
      contactDifferential rho u v := by
  unfold contactDifferential horizPart reebVector souriauPoisson
  simp

/-- **Weyl-Center Kernel Membership:** for any trace-one state `ρ` and generator `H`,
`(0, weylCenter ρ H) ∈ ker (contactForm ρ)`. -/
theorem weylCenter_mem_ker_contactForm (ρ H : Matrix n n ℝ)
    (hρ : Matrix.trace ρ = 1) :
    contactForm ρ (0, weylCenter ρ H) = 0 := by
  simp [contactForm, trace_mul_weylCenter_eq_zero ρ H hρ]

/-- **Weyl-Shift Kernel Membership:** for any trace-one state `ρ` and scalar `c : ℝ`,
the central Weyl shift `(c, c • 1)` lies in `ker (contactForm ρ)`. -/
theorem weylShift_mem_ker_contactForm (ρ : Matrix n n ℝ)
    (hρ : Matrix.trace ρ = 1) (c : ℝ) :
    contactForm ρ (c, c • (1 : Matrix n n ℝ)) = 0 := by
  simp [contactForm, mul_one, Matrix.trace_smul, hρ]

end PartC_ThermodynamicContactGeometry

section PackageAndComplianceWitnesses

/-- **Packaged Souriau–Weyl Contact–Metriplectic Data:**
bundles a faithful density state `rho`, Hamiltonian observable `H`, and nonnegative dissipation
parameter `γ` together with the induced `MetriplecticStructure`. -/
structure SouriauWeylContactMetriplecticData
    (n : Type*) [Fintype n] [DecidableEq n] where
  rho : FaithfulDensityState n
  H : Matrix n n ℝ
  γ : ℝ
  hγ : 0 ≤ γ

namespace SouriauWeylContactMetriplecticData

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Induced `MetriplecticStructure` on `Matrix n n ℝ`. -/
def metriplecticSystem (D : SouriauWeylContactMetriplecticData n) :
    MetriplecticStructure (Matrix n n ℝ) ℝ :=
  souriauWeylMetriplecticSystem D.rho D.H D.γ D.hγ

/-- Induced Gibbs–Duhem contact 1-form at `D.rho.densityMatrix`. -/
def alpha (D : SouriauWeylContactMetriplecticData n) :
    ThermodynamicContactSpace n →ₗ[ℝ] ℝ :=
  contactForm D.rho.densityMatrix

end SouriauWeylContactMetriplecticData

/-- Constructive `Inhabited` witness for `SouriauWeylContactMetriplecticData (Fin 1)` (Trap T17). -/
instance : Inhabited (SouriauWeylContactMetriplecticData (Fin 1)) where
  default :=
    { rho := default
      H := 0
      γ := 0
      hγ := le_refl 0 }

/-- Closed `2 × 2` real matrix non-commutativity witness (Trap T16). -/
theorem souriauWeylContactMetriplectic_matrix2_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A := by
  refine ⟨!![0, 1; 1, 0], !![1, 1; 1, 0], ?_⟩
  intro h
  have h01 := congr_fun (congr_fun h 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h01

end PackageAndComplianceWitnesses

end

end InfoGeometry.Canonical.SouriauWeylContactMetriplectic
