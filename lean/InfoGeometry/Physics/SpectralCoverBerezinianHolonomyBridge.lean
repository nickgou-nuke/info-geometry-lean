/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.EquivariantSpectralCoverArtinMonodromy
import InfoGeometry.Canonical.BerezinianAnomalyCocycle
import InfoGeometry.Canonical.BerezinianBraidCharacter
import InfoGeometry.Canonical.DeterminantPeirceConnection
import InfoGeometry.Canonical.DeterminantBerezinianLineBundle
import Mathlib.Tactic.Ring

/-!
# Spectral Cover–Berezinian Holonomy Bridge

Connects the equivariant spectral cover, Artin braid writhe monodromy, Pin–Weyl anomaly
cocycles, projected Peirce curvature flatness, and BKM rank-wall non-degeneracy.
-/

set_option autoImplicit false

namespace InfoGeometry.Physics.SpectralCoverBerezinianHolonomyBridge

open Matrix
open InfoGeometry.Canonical
open InfoGeometry.Canonical.BerezinianAnomalyCocycle
open InfoGeometry.Canonical.BerezinianBraidCharacter
open InfoGeometry.Canonical.DeterminantPeirceConnection
open InfoGeometry.Canonical.DeterminantBerezinianLineBundle

noncomputable section

section MonodromyAnomalyBridge

variable {Loop : Type*} [Group Loop]
variable {p q : Type*} [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]

/-- **Combined Pin–Weyl–Monodromy Berezinian Holonomy Multiplier:**
Combines the real Weyl–Pin cocycle `weylPinBerezinianCocycle r z w` (cast to `ℂ`) with the
complex loop monodromy Berezinian `B.berezinianHolonomy γ = det(U₊(γ)) / det(U₋(γ))`. -/
def combinedMonodromyHolonomy
    (B : SpectralMonodromyBerezinianBridge Loop p q)
    (r : ℕ) (z w : ℝ) (γ : Loop) : ℂ :=
  (weylPinBerezinianCocycle r z w : ℂ) * B.berezinianHolonomy γ

/-- **Theorem 1 (Evaluation via Abelianized Braid Writhe Character):**
For any spectral monodromy bridge `B`, the combined Pin–Weyl–monodromy holonomy evaluates to
`z ^ r * exp(w * (r₊ - r₋)) * d ^ writhe(γ)`. -/
theorem combinedMonodromyHolonomy_eq_writhe_char
    (B : SpectralMonodromyBerezinianBridge Loop p q)
    (r : ℕ) (z w : ℝ) (γ : Loop) :
    combinedMonodromyHolonomy B r z w γ =
      (berezinianAnomalyCocycle r z : ℂ) *
        Complex.exp ((w * ((gradedEvenDim r : ℝ) - (gradedOddDim r : ℝ)) : ℝ) : ℂ) *
        B.d ^ (Multiplicative.toAdd (B.writheHom γ)) := by
  unfold combinedMonodromyHolonomy weylPinBerezinianCocycle
    SpectralMonodromyBerezinianBridge.berezinianHolonomy
  rw [B.berezinian_eq_writhe_pow γ, Complex.ofReal_mul, Complex.ofReal_exp]

/-- **Theorem 2 (Multiplicative Group Cocycle Law on `Loop`):**
Composing `(z₁, w₁, γ₁)` and `(z₂, w₂, γ₂)` multiplies `combinedMonodromyHolonomy` identically. -/
theorem combinedMonodromyHolonomy_mul
    (B : SpectralMonodromyBerezinianBridge Loop p q)
    (r : ℕ) (z₁ z₂ w₁ w₂ : ℝ) (γ₁ γ₂ : Loop) :
    combinedMonodromyHolonomy B r (z₁ * z₂) (w₁ + w₂) (γ₁ * γ₂) =
      combinedMonodromyHolonomy B r z₁ w₁ γ₁ *
      combinedMonodromyHolonomy B r z₂ w₂ γ₂ := by
  unfold combinedMonodromyHolonomy weylPinBerezinianCocycle
  rw [berezinianAnomalyCocycle_mul, B.berezinianHolonomy_mul]
  have hexp :
      Real.exp ((w₁ + w₂) * ((gradedEvenDim r : ℝ) - (gradedOddDim r : ℝ))) =
        Real.exp (w₁ * ((gradedEvenDim r : ℝ) - (gradedOddDim r : ℝ))) *
        Real.exp (w₂ * ((gradedEvenDim r : ℝ) - (gradedOddDim r : ℝ))) := by
    rw [add_mul, Real.exp_add]
  rw [hexp]
  push_cast
  ring

/-- **Theorem 3 (Vanishing Writhe on Commutator Loops `[π₁(M \ Σ), π₁(M \ Σ)]`):**
Because `Multiplicative ℤ` is commutative, every commutator loop `g * h * g⁻¹ * h⁻¹`
has zero writhe. -/
theorem spectralMonodromy_writhe_commutator_eq_zero
    (B : SpectralMonodromyBerezinianBridge Loop p q) (g h : Loop) :
    Multiplicative.toAdd (B.writheHom (g * h * g⁻¹ * h⁻¹)) = 0 := by
  have h1 : B.writheHom (g * h * g⁻¹ * h⁻¹) = 1 := by
    simp only [map_mul, map_inv]
    rw [mul_comm (B.writheHom g) (B.writheHom h), mul_assoc (B.writheHom h),
      mul_inv_cancel, mul_one, mul_inv_cancel]
  rw [h1]
  rfl

/-- **Theorem 4 (Total Anomaly Cancellation on Commutator Loops):**
On any commutator loop `g * h * g⁻¹ * h⁻¹`, if `r` is even (or `z = 1`) with `z ^ 2 = 1`
and zero Weyl scale `w = 0`, the combined Pin–Weyl–monodromy holonomy equals `1`,
even when the underlying non-Abelian braid matrices are nontrivial. -/
theorem spectralMonodromy_anomaly_free_of_commutator_loop
    (B : SpectralMonodromyBerezinianBridge Loop p q)
    (r : ℕ) (z : ℝ) (hz : z ^ 2 = 1) (heven : Even r ∨ z = 1) (g h : Loop) :
    combinedMonodromyHolonomy B r z 0 (g * h * g⁻¹ * h⁻¹) = 1 := by
  rw [combinedMonodromyHolonomy_eq_writhe_char,
    berezinianAnomalyCocycle_eq_one_of_anomaly_free r z hz heven,
    spectralMonodromy_writhe_commutator_eq_zero B g h]
  simp

/-- **Theorem 5 (Curved Superconnection Holonomy vs. Flat Monodromy Cocycle):**
If curved superconnection holonomy `(U₊^∇, U₋^∇)` differs from flat monodromy `B` by
the Chern–Weil phase `exp(-Φ_CW(γ))`, then twisting by `weylPinBerezinianCocycle r z w`
combines the Weyl anomaly and Chern–Weil phase into a single exponential factor. -/
theorem spectralMonodromy_curved_anomalyCocycle
    (B : SpectralMonodromyBerezinianBridge Loop p q)
    (Phi_CW : Loop → ℂ)
    (U_plus_nabla : Loop → Matrix p p ℂ)
    (U_minus_nabla : Loop → Matrix q q ℂ)
    (hcurved : ∀ γ : Loop,
      (U_plus_nabla γ).det / (U_minus_nabla γ).det =
        B.berezinianHolonomy γ * Complex.exp (-Phi_CW γ))
    (r : ℕ) (z w : ℝ) (γ : Loop) :
    (weylPinBerezinianCocycle r z w : ℂ) *
        ((U_plus_nabla γ).det / (U_minus_nabla γ).det) =
      (berezinianAnomalyCocycle r z : ℂ) *
        Complex.exp (((w * ((gradedEvenDim r : ℝ) - (gradedOddDim r : ℝ)) : ℝ) : ℂ) - Phi_CW γ) *
        B.d ^ (Multiplicative.toAdd (B.writheHom γ)) := by
  rw [B.berezinianHolonomy_curvature_comparison Phi_CW U_plus_nabla U_minus_nabla hcurved γ]
  unfold weylPinBerezinianCocycle
  rw [Complex.ofReal_mul, Complex.ofReal_exp,
    show ((w * ((gradedEvenDim r : ℝ) - (gradedOddDim r : ℝ)) : ℝ) : ℂ) - Phi_CW γ =
      ((w * ((gradedEvenDim r : ℝ) - (gradedOddDim r : ℝ)) : ℝ) : ℂ) + (-Phi_CW γ) from
      sub_eq_add_neg _ _,
    Complex.exp_add]
  ring

end MonodromyAnomalyBridge

section ArtinCurvaturePairing

variable {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- **Theorem 6 (Real Graded Artin Writhe Character Paired with Line Curvature Trace):**
Connects `BerezinianBraidCharacter.graded_artin_writhe` on a finite-dimensional graded
Artin representation with `DeterminantPeirceConnection.graded_line_curvature_trace`. -/
theorem artinWord_to_graded_berezinian_and_curvature {n : ℕ}
    (U : Fin (n + 1) → ((Matrix a a ℝ)ˣ × (Matrix b b ℝ)ˣ))
    (h : ArtinRelations U) (w : Word (n + 1))
    (A X dX dA : Matrix a a ℝ) (B Y dY dB : Matrix b b ℝ) :
    berezinianUnits (wordValue U w) = (berezinianUnits (U 0)) ^ writhe w ∧
    (connectionCurvature A X dX dA).trace - (connectionCurvature B Y dY dB).trace =
      (dX.trace - dA.trace) - (dY.trace - dB.trace) :=
  ⟨graded_artin_writhe U h w, graded_line_curvature_trace A X dX dA B Y dY dB⟩

end ArtinCurvaturePairing

section Section9HolonomyFlatnessAndWall

/-- **Theorem 6B (Flatness Reduction of Curved Superconnection Holonomy):**
When the Chern–Weil phase `Phi_CW γ` vanishes, the curved superconnection Berezinian
reduces identically to the flat Artin writhe character `B.d ^ writhe(γ)`. -/
theorem spectralMonodromy_flat_of_zero_curvature
    {Loop : Type*} [Group Loop]
    {p q : Type*} [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
    (B : SpectralMonodromyBerezinianBridge Loop p q)
    (Phi_CW : Loop → ℂ)
    (U_plus_nabla : Loop → Matrix p p ℂ)
    (U_minus_nabla : Loop → Matrix q q ℂ)
    (hcurved : ∀ γ : Loop,
      (U_plus_nabla γ).det / (U_minus_nabla γ).det =
        B.berezinianHolonomy γ * Complex.exp (-Phi_CW γ))
    (γ : Loop) (hflat : Phi_CW γ = 0) :
    (U_plus_nabla γ).det / (U_minus_nabla γ).det =
      B.d ^ (Multiplicative.toAdd (B.writheHom γ)) := by
  rw [B.berezinianHolonomy_curvature_comparison Phi_CW U_plus_nabla U_minus_nabla hcurved γ,
    hflat, neg_zero, Complex.exp_zero, mul_one]

/-- **Theorem 6C (Projected Maurer–Cartan Flatness Condition):**
On an idempotent projector `P`, the trace of the projected Peirce curvature vanishes
whenever `P * comm A B * P` has zero trace (e.g. commuting orbit directions on `P`). -/
theorem peirceCurvature_flat_of_commuting_on_projector
    {m : Type*} [Fintype m] [DecidableEq m]
    (P A B : Matrix m m ℝ) (hP : P * P = P)
    (hcomm : (P * ProjectorChernWeilBianchi.comm A B * P).trace = 0) :
    (SynthesisProjectorCurvature.projectorCurvature P A B).trace = 0 := by
  rw [determinant_peirce_curvature P A B hP, hcomm, neg_zero]

/-- **Theorem 6D (Joint BKM Rank-Wall and Spectral-Cover Non-Degeneracy):**
On `F.degeneracy (r + 1)`, the BKM determinant metric is strictly positive and the spectral
cover `lam x` is nondegenerate (in `UConf_k(ℂ)`) if and only if `x ∉ F.degeneracy r` and
`spectralDiscriminant (lam x) ≠ 0`. -/
theorem bkmWall_and_spectralCover_nondegenerate_iff
    {M : Type*} {n : Type*} [Fintype n] [DecidableEq n] {k : ℕ}
    (F : EquivariantSpectralJetBundleChernWeil.SpectralJetFamily M (Matrix n n ℝ))
    (rho : M → KuboMoriBogoliubov.FaithfulDensityState n)
    (lam : M → Fin k → ℂ) (x : M) (r : ℕ) (hx : x ∈ F.degeneracy (r + 1)) :
    (0 < bkmDeterminantMetric (rho x) (F.W x) (F.N x) (r + 1) ∧
      IsNonDegenerateSpectrum (lam x)) ↔
    (x ∉ F.degeneracy r ∧ spectralDiscriminant (lam x) ≠ 0) := by
  have hwall := bkm_determinant_wall_iff F rho x r hx
  have hdisc := isNonDegenerateSpectrum_iff_discriminant_ne_zero (lam x)
  have hnonneg :
      0 ≤ bkmDeterminantMetric (rho x) (F.W x) (F.N x) (r + 1) :=
    gram_det_nonneg (rho x).bkmBilinForm (rho x).bkmBilinForm_isSymm.eq
      (rho x).bkmBilinForm_pos _
  constructor
  · rintro ⟨hpos, hnd⟩
    exact ⟨fun hr => (ne_of_gt hpos) (hwall.mpr hr), hdisc.mp hnd⟩
  · rintro ⟨hnr, hdnz⟩
    have hne : bkmDeterminantMetric (rho x) (F.W x) (F.N x) (r + 1) ≠ 0 :=
      fun hz => hnr (hwall.mp hz)
    exact ⟨lt_of_le_of_ne hnonneg hne.symm, hdisc.mpr hdnz⟩

end Section9HolonomyFlatnessAndWall

section ConcreteWitness

/-- **Theorem 7 (Non-Vacuous `√2` Branch-Cover Monodromy–Pin Cancellation Witness):**
On the nondegenerate `√2` spectral cover `lam_sqrt2 1` (away from the `w = 0` branch point):
1. `lam_sqrt2 1` is genuinely nondegenerate;
2. A single loop (`writhe = 1`) with odd length `r = 3`, Pin sign `z = -1`, `w = 0` exhibits
   exact Pin–monodromy mutual cancellation (`(-1)^3 * 1 * (-1)^1 = 1`);
3. The same single loop with even length `r = 2`, `z = -1`, `w = 0` carries a nontrivial
   monodromy anomaly (`(-1)^2 * 1 * (-1)^1 = -1 ≠ 1`);
4. The double loop (`writhe = 2`) with `r = 2`, `z = -1`, `w = 0` cancels back to `1`. -/
theorem witness_sqrt2_monodromy_anomaly_contrast :
    IsNonDegenerateSpectrum (lam_sqrt2 1) ∧
    combinedMonodromyHolonomy witnessSpectralMonodromyBridge 3 (-1) 0
      (Multiplicative.ofAdd (1 : ℤ)) = 1 ∧
    combinedMonodromyHolonomy witnessSpectralMonodromyBridge 2 (-1) 0
      (Multiplicative.ofAdd (1 : ℤ)) = -1 ∧
    combinedMonodromyHolonomy witnessSpectralMonodromyBridge 2 (-1) 0
      (Multiplicative.ofAdd (1 : ℤ)) ≠ 1 ∧
    combinedMonodromyHolonomy witnessSpectralMonodromyBridge 2 (-1) 0
      (Multiplicative.ofAdd (2 : ℤ)) = 1 := by
  have hnd : IsNonDegenerateSpectrum (lam_sqrt2 1) :=
    (isNonDegenerateSpectrum_lam_sqrt2_iff 1).mpr (by norm_num)
  have h1 : combinedMonodromyHolonomy witnessSpectralMonodromyBridge 3 (-1) 0
      (Multiplicative.ofAdd (1 : ℤ)) = 1 := by
    rw [combinedMonodromyHolonomy_eq_writhe_char]
    simp [witnessSpectralMonodromyBridge, berezinianAnomalyCocycle]
    norm_num
  have h2 : combinedMonodromyHolonomy witnessSpectralMonodromyBridge 2 (-1) 0
      (Multiplicative.ofAdd (1 : ℤ)) = -1 := by
    rw [combinedMonodromyHolonomy_eq_writhe_char]
    simp [witnessSpectralMonodromyBridge, berezinianAnomalyCocycle]
  have h3 : combinedMonodromyHolonomy witnessSpectralMonodromyBridge 2 (-1) 0
      (Multiplicative.ofAdd (2 : ℤ)) = 1 := by
    rw [combinedMonodromyHolonomy_eq_writhe_char]
    simp [witnessSpectralMonodromyBridge, berezinianAnomalyCocycle]
  exact ⟨hnd, h1, h2, by rw [h2]; norm_num, h3⟩

end ConcreteWitness

end

end InfoGeometry.Physics.SpectralCoverBerezinianHolonomyBridge
