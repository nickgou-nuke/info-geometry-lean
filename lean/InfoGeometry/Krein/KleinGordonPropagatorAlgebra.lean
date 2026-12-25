/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
module

public import InfoGeometry.Krein.TwoStateInvolutionProjections
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Tactic.Abel

@[expose] public section

/-!
# Klein–Gordon Propagator Algebra and On-Shell Krein Kernel Bridge

This module formalizes the operator-algebraic propagator identities of
Jan Dereziński and Christian Gaß,
*Propagators in curved spacetimes from operator theory* (`arXiv:2409.03279v3`),
Sections 1.1–1.2 (including page 7), 2.2–2.6, and 2.9, connected to
Appendix A.3 via `TwoStateInvolutionProjections`.

Specifically, we formalize over an associative `ℂ`-algebra `A`:
* **Green functions & bisolutions** (eqs. 1.2–1.3): `IsGreenFunction P G` and
  `IsBisolution P B`, proving that differences of Green functions are
  bisolutions and Green functions are closed under adding bisolutions;
* **Explicit causal-kernel sign conventions**: the paper's
  `pauliJordan = Gret - Gadv` and the alternative
  `causalPropagator = Gadv - Gret` are related by a proved negation identity,
  with the corresponding Peierls sign translated;
* **Classical & two-state quantum propagators** (eqs. 1.4, 1.27, 2.24, 2.28–2.32,
  2.39a–d): `pauliJordan = Gret - Gadv`, `IsPeierlsPair` (`Gpos - Gneg = -i GPJ`),
  `feynman = i Gpos + Gadv`, `antiFeynman = -i Gpos + Gret`, and `symTwoPoint`;
* **Specialty condition & obstruction** (Def. 1.1, eq. 1.28): for mixed states,
  `feynman Gadv Gpos₁₂ + antiFeynman Gret Gpos₂₁ = (Gret + Gadv) + i (Gpos₁₂ - Gpos₂₁)`,
  reducing to `Gret + Gadv` iff `Gpos₁₂ = Gpos₂₁`;
* **On-shell Krein kernel bridge** (§2.6 & Prop. A.8): for any `ℂ`-linear
  Klein–Gordon kernel map `κ : R →ₗ[ℂ] A` sending `1 ↦ pauliJordan Gret Gadv`,
  the two-state two-point operators associated to `lambdaPos S₁ S₂` and
  `lambdaNeg S₁ S₂` automatically satisfy the Peierls relation, single-state
  `feynman - antiFeynman = κ S₁`, and the mixed in-out / out-in discrepancy
  `feynman₁₂ + antiFeynman₂₁ - (Gret + Gadv)` equals `κ (cayleyRel S₁ S₂)`.

Distributional Schwartz-kernel regularity, global hyperbolicity, essential
self-adjointness of `-□ + Y` on `L²(M, |g|^(1/2))`, and limiting absorption
`(-□ + Y ± i0)⁻¹` lie outside this algebraic layer.
-/

namespace InfoGeometry.Krein.KleinGordonPropagatorAlgebra

open InfoGeometry.Krein.TwoStateInvolutionProjections

section Propagators

section PureRing

variable {A : Type*} [Ring A]

/-! ### 1. Green functions and bisolutions (eqs. 1.2–1.3) -/

/-- A two-sided Green function (fundamental solution) of `P`: `P * G = 1 = G * P`. -/
def IsGreenFunction (P G : A) : Prop := P * G = 1 ∧ G * P = 1

/-- A bisolution of `P`: `P * B = 0 = B * P`. -/
def IsBisolution (P B : A) : Prop := P * B = 0 ∧ B * P = 0

theorem isBisolution_zero (P : A) : IsBisolution P 0 := by
  exact ⟨mul_zero P, zero_mul P⟩

theorem isBisolution_add {P B₁ B₂ : A}
    (h₁ : IsBisolution P B₁) (h₂ : IsBisolution P B₂) :
    IsBisolution P (B₁ + B₂) := by
  exact ⟨by rw [mul_add, h₁.1, h₂.1, add_zero],
    by rw [add_mul, h₁.2, h₂.2, add_zero]⟩

theorem isBisolution_sub {P B₁ B₂ : A}
    (h₁ : IsBisolution P B₁) (h₂ : IsBisolution P B₂) :
    IsBisolution P (B₁ - B₂) := by
  exact ⟨by rw [mul_sub, h₁.1, h₂.1, sub_zero],
    by rw [sub_mul, h₁.2, h₂.2, sub_zero]⟩

theorem isBisolution_sub_of_isGreenFunction {P G₁ G₂ : A}
    (h₁ : IsGreenFunction P G₁) (h₂ : IsGreenFunction P G₂) :
    IsBisolution P (G₁ - G₂) := by
  exact ⟨by rw [mul_sub, h₁.1, h₂.1, sub_self],
    by rw [sub_mul, h₁.2, h₂.2, sub_self]⟩

theorem isGreenFunction_add_isBisolution {P G B : A}
    (hG : IsGreenFunction P G) (hB : IsBisolution P B) :
    IsGreenFunction P (G + B) := by
  exact ⟨by rw [mul_add, hG.1, hB.1, add_zero],
    by rw [add_mul, hG.2, hB.2, add_zero]⟩

/-- The Pauli–Jordan (commutator) propagator `G_PJ = G^∨ - G^∧` (eq. 1.4). -/
def pauliJordan (Gret Gadv : A) : A := Gret - Gadv

theorem isBisolution_pauliJordan {P Gret Gadv : A}
    (hret : IsGreenFunction P Gret) (hadv : IsGreenFunction P Gadv) :
    IsBisolution P (pauliJordan Gret Gadv) :=
  isBisolution_sub_of_isGreenFunction hret hadv

/-- Alternative causal-propagator convention `E = Gadv - Gret`. The cited
paper's `pauliJordan` uses the opposite order `Gret - Gadv`. -/
def causalPropagator (Gret Gadv : A) : A := Gadv - Gret

theorem causalPropagator_eq_neg_pauliJordan (Gret Gadv : A) :
    causalPropagator Gret Gadv = -pauliJordan Gret Gadv := by
  dsimp [causalPropagator, pauliJordan]
  abel

/-- The alternative-sign causal propagator is also a bisolution. -/
theorem isBisolution_causalPropagator {P Gret Gadv : A}
    (hret : IsGreenFunction P Gret) (hadv : IsGreenFunction P Gadv) :
    IsBisolution P (causalPropagator Gret Gadv) :=
  isBisolution_sub_of_isGreenFunction hadv hret

end PureRing

variable {A : Type*} [Ring A] [Algebra ℂ A]

theorem isBisolution_smul (c : ℂ) {P B : A} (hB : IsBisolution P B) :
    IsBisolution P (c • B) := by
  exact ⟨by rw [mul_smul_comm, hB.1, smul_zero],
    by rw [smul_mul_assoc, hB.2, smul_zero]⟩

/-! ### 2. Classical and two-state quantum propagators (eqs. 1.4, 1.27, 2.24, 2.28–2.32, 2.39) -/

/-- Peierls/CCR relation for a pair of two-point operators `(G^(+), G^(-))`:
`G^(+) - G^(-) = -i G_PJ` (eqs. 1.27, 2.24, 2.39b). -/
def IsPeierlsPair (Gret Gadv Gpos Gneg : A) : Prop :=
  Gpos - Gneg = (-Complex.I) • pauliJordan Gret Gadv

private theorem i_smul_neg_i_smul (x : A) :
    Complex.I • ((-Complex.I) • x) = x := by
  rw [smul_smul]
  have h : Complex.I * (-Complex.I) = 1 := by
    rw [mul_neg, Complex.I_mul_I, neg_neg]
  rw [h, one_smul]

private theorem neg_i_smul_i_smul (x : A) :
    (-Complex.I) • (Complex.I • x) = x := by
  rw [smul_smul]
  have h : (-Complex.I) * Complex.I = 1 := by
    rw [neg_mul, Complex.I_mul_I, neg_neg]
  rw [h, one_smul]

private theorem neg_i_smul_neg_i_smul (x : A) :
    (-Complex.I) • ((-Complex.I) • x) = -x := by
  rw [smul_smul]
  have h : (-Complex.I) * (-Complex.I) = -1 := by
    rw [neg_mul_neg, Complex.I_mul_I]
  rw [h, neg_one_smul]

/-- Equivalence between `G^(+) - G^(-) = -i G_PJ` and `G_PJ = i (G^(+) - G^(-))` (eq. 1.27). -/
theorem isPeierlsPair_iff_pauliJordan (Gret Gadv Gpos Gneg : A) :
    IsPeierlsPair Gret Gadv Gpos Gneg ↔
      pauliJordan Gret Gadv = Complex.I • (Gpos - Gneg) := by
  dsimp [IsPeierlsPair]
  constructor
  · intro h
    rw [h, i_smul_neg_i_smul]
  · intro h
    rw [h, neg_i_smul_i_smul]

/-- Peierls relation under the alternative convention `E = Gadv - Gret`:
`Gpos - Gneg = i E`. -/
theorem isPeierlsPair_iff_causalPropagator (Gret Gadv Gpos Gneg : A) :
    IsPeierlsPair Gret Gadv Gpos Gneg ↔
      Gpos - Gneg = Complex.I • causalPropagator Gret Gadv := by
  change Gpos - Gneg = (-Complex.I) • pauliJordan Gret Gadv ↔
    Gpos - Gneg = Complex.I • causalPropagator Gret Gadv
  rw [causalPropagator_eq_neg_pauliJordan]
  have hsign : Complex.I • (-pauliJordan Gret Gadv) =
      (-Complex.I) • pauliJordan Gret Gadv := by
    simp only [smul_neg, neg_smul]
  constructor
  · intro h
    exact h.trans hsign.symm
  · intro h
    exact h.trans hsign

/-- Feynman propagator `G^F = i G^(+) + G^∧` (eq. 2.29). -/
def feynman (Gadv Gpos : A) : A := Complex.I • Gpos + Gadv

/-- Anti-Feynman propagator `G^{\bar F} = -i G^(+) + G^∨` (eq. 2.31). -/
def antiFeynman (Gret Gpos : A) : A := (-Complex.I) • Gpos + Gret

/-- Symmetric two-point function `G^sym = G^(+) + G^(-)` (eq. 2.28). -/
def symTwoPoint (Gpos Gneg : A) : A := Gpos + Gneg

/-- Alternative representation of Feynman propagator: `G^F = i G^(-) + G^∨` (eq. 2.30 / 2.39c). -/
theorem feynman_eq_neg {Gret Gadv Gpos Gneg : A}
    (hP : IsPeierlsPair Gret Gadv Gpos Gneg) :
    feynman Gadv Gpos = Complex.I • Gneg + Gret := by
  dsimp [feynman]
  have hpos : Gpos = Gneg + (-Complex.I) • pauliJordan Gret Gadv :=
    eq_add_of_sub_eq' hP
  rw [hpos, smul_add, i_smul_neg_i_smul]
  dsimp [pauliJordan]
  abel

/-- Alternative representation of anti-Feynman propagator:
`G^{\bar F} = -i G^(-) + G^∧` (eq. 2.32 / 2.39d). -/
theorem antiFeynman_eq_neg {Gret Gadv Gpos Gneg : A}
    (hP : IsPeierlsPair Gret Gadv Gpos Gneg) :
    antiFeynman Gret Gpos = (-Complex.I) • Gneg + Gadv := by
  dsimp [antiFeynman]
  have hpos : Gpos = Gneg + (-Complex.I) • pauliJordan Gret Gadv :=
    eq_add_of_sub_eq' hP
  rw [hpos, smul_add, neg_i_smul_neg_i_smul]
  dsimp [pauliJordan]
  abel

/-- Difference identity `G^F - G^{\bar F} = i (G^(+) + G^(-))` (eq. 2.39a). -/
theorem feynman_sub_antiFeynman {Gret Gadv Gpos Gneg : A}
    (hP : IsPeierlsPair Gret Gadv Gpos Gneg) :
    feynman Gadv Gpos - antiFeynman Gret Gpos = Complex.I • symTwoPoint Gpos Gneg := by
  rw [antiFeynman_eq_neg hP]
  dsimp [feynman, symTwoPoint]
  rw [neg_smul, smul_add]
  abel

/-- Same-state sum identity `G^F_α + G^{\bar F}_α = G^∨ + G^∧` (eq. 1.28). -/
theorem feynman_add_antiFeynman_same (Gret Gadv Gpos : A) :
    feynman Gadv Gpos + antiFeynman Gret Gpos = Gret + Gadv := by
  dsimp [feynman, antiFeynman]
  rw [neg_smul]
  abel

theorem isGreenFunction_feynman {P Gadv Gpos : A}
    (hadv : IsGreenFunction P Gadv) (hpos : IsBisolution P Gpos) :
    IsGreenFunction P (feynman Gadv Gpos) := by
  dsimp [feynman]
  have h := isGreenFunction_add_isBisolution hadv (isBisolution_smul Complex.I hpos)
  simpa [add_comm] using h

theorem isGreenFunction_feynman_of_neg {P Gret Gadv Gpos Gneg : A}
    (hret : IsGreenFunction P Gret) (hP : IsPeierlsPair Gret Gadv Gpos Gneg)
    (hneg : IsBisolution P Gneg) :
    IsGreenFunction P (feynman Gadv Gpos) := by
  rw [feynman_eq_neg hP]
  have h := isGreenFunction_add_isBisolution hret (isBisolution_smul Complex.I hneg)
  simpa [add_comm] using h

theorem isGreenFunction_antiFeynman {P Gret Gpos : A}
    (hret : IsGreenFunction P Gret) (hpos : IsBisolution P Gpos) :
    IsGreenFunction P (antiFeynman Gret Gpos) := by
  dsimp [antiFeynman]
  have h := isGreenFunction_add_isBisolution hret (isBisolution_smul (-Complex.I) hpos)
  simpa [add_comm] using h

theorem isGreenFunction_antiFeynman_of_neg {P Gret Gadv Gpos Gneg : A}
    (hadv : IsGreenFunction P Gadv) (hP : IsPeierlsPair Gret Gadv Gpos Gneg)
    (hneg : IsBisolution P Gneg) :
    IsGreenFunction P (antiFeynman Gret Gpos) := by
  rw [antiFeynman_eq_neg hP]
  have h := isGreenFunction_add_isBisolution hadv (isBisolution_smul (-Complex.I) hneg)
  simpa [add_comm] using h

/-! ### 3. In-out / out-in specialty condition and obstruction (Def. 1.1, eq. 1.28) -/

/-- Exact mixed-state sum defect:
`G^F_{12} + G^{\bar F}_{21} = (G^∨ + G^∧) + i (G^(+)_{12} - G^(+)_{21})`. -/
theorem feynman_add_antiFeynman_mixed (Gret Gadv Gpos₁₂ Gpos₂₁ : A) :
    feynman Gadv Gpos₁₂ + antiFeynman Gret Gpos₂₁ =
      (Gret + Gadv) + Complex.I • (Gpos₁₂ - Gpos₂₁) := by
  dsimp [feynman, antiFeynman]
  rw [neg_smul, smul_sub]
  abel

/-- The specialty identity `G^F_{12} + G^{\bar F}_{21} = G^∨ + G^∧` holds iff
the two mixed positive two-point operators coincide: `G^(+)_{12} = G^(+)_{21}`. -/
theorem specialty_iff_pos_eq (Gret Gadv Gpos₁₂ Gpos₂₁ : A) :
    feynman Gadv Gpos₁₂ + antiFeynman Gret Gpos₂₁ = Gret + Gadv ↔
      Gpos₁₂ = Gpos₂₁ := by
  rw [feynman_add_antiFeynman_mixed]
  constructor
  · intro h
    have hsmul : Complex.I • (Gpos₁₂ - Gpos₂₁) = 0 := by
      have h' := congrArg (fun x => x - (Gret + Gadv)) h
      simpa using h'
    have hzero : Gpos₁₂ - Gpos₂₁ = 0 := by
      have h' := congrArg (fun x => (-Complex.I) • x) hsmul
      simpa [neg_i_smul_i_smul] using h'
    exact sub_eq_zero.mp hzero
  · intro heq
    rw [heq, sub_self, smul_zero, add_zero]

/-! ### 4. On-shell Krein kernel bridge (§2.6 & Appendix A.3 Prop. A.8) -/

section KreinBridge

variable {R : Type*} [Ring R] [Invertible (2 : R)] [Module ℂ R]

/-- Two-state Wightman operator associated to `Λ₁₂⁺` via the `ℂ`-linear
Klein–Gordon kernel map `κ : R →ₗ[ℂ] A`: `G^(+)_{12} = -i κ(Λ₁₂⁺)`. -/
noncomputable def twoStatePos (κ : R →ₗ[ℂ] A) (S₁ S₂ : R) (hΥ : IsUnit (upsilon S₁ S₂)) : A :=
  (-Complex.I) • κ (lambdaPos S₁ S₂ hΥ)

/-- Two-state anti-Wightman operator associated to `Λ₁₂⁻` via `κ`:
`G^(-)_{12} = i κ(Λ₁₂⁻)`. -/
noncomputable def twoStateNeg (κ : R →ₗ[ℂ] A) (S₁ S₂ : R) (hΥ : IsUnit (upsilon S₁ S₂)) : A :=
  Complex.I • κ (lambdaNeg S₁ S₂ hΥ)

/-- Automatically satisfied Peierls relation for any two-state projection pair
when `κ 1 = G_PJ` (§2.6, eqs. 2.57–2.59). -/
theorem isPeierlsPair_twoState (κ : R →ₗ[ℂ] A) {Gret Gadv : A}
    (hκ : κ 1 = pauliJordan Gret Gadv)
    {S₁ S₂ : R} (h₁ : S₁ * S₁ = 1) (h₂ : S₂ * S₂ = 1)
    (hΥ : IsUnit (upsilon S₁ S₂)) :
    IsPeierlsPair Gret Gadv (twoStatePos κ S₁ S₂ hΥ) (twoStateNeg κ S₁ S₂ hΥ) := by
  dsimp [IsPeierlsPair, twoStatePos, twoStateNeg]
  calc
    (-Complex.I) • κ (lambdaPos S₁ S₂ hΥ) - Complex.I • κ (lambdaNeg S₁ S₂ hΥ)
        = (-Complex.I) • κ (lambdaPos S₁ S₂ hΥ) + (-Complex.I) • κ (lambdaNeg S₁ S₂ hΥ) := by
          rw [sub_eq_add_neg, ← neg_smul]
    _ = (-Complex.I) • (κ (lambdaPos S₁ S₂ hΥ) + κ (lambdaNeg S₁ S₂ hΥ)) := by
          rw [← smul_add]
    _ = (-Complex.I) • κ (lambdaPos S₁ S₂ hΥ + lambdaNeg S₁ S₂ hΥ) := by
          rw [← κ.map_add]
    _ = (-Complex.I) • κ 1 := by
          rw [lambdaPos_add_lambdaNeg h₁ h₂ hΥ]
    _ = (-Complex.I) • pauliJordan Gret Gadv := by
          rw [hκ]

/-- Single-state symmetric relation `G^F_α - G^{\bar F}_α = κ(S_α)` (§2.6 p. 22). -/
theorem feynman_sub_antiFeynman_single (κ : R →ₗ[ℂ] A) {Gret Gadv : A}
    (hκ : κ 1 = pauliJordan Gret Gadv)
    {S : R} (hS : S * S = 1) (hΥ : IsUnit (upsilon S S)) :
    feynman Gadv (twoStatePos κ S S hΥ) - antiFeynman Gret (twoStatePos κ S S hΥ) = κ S := by
  have hP := isPeierlsPair_twoState κ hκ hS hS hΥ
  rw [feynman_sub_antiFeynman hP]
  dsimp [symTwoPoint, twoStatePos, twoStateNeg]
  rw [lambdaPos_self hS hΥ, lambdaNeg_self hS hΥ]
  have hsum : (-Complex.I) • κ (projPos S) + Complex.I • κ (projNeg S) =
      (-Complex.I) • κ (projPos S - projNeg S) := by
    rw [κ.map_sub, smul_sub, neg_smul, neg_smul]
    abel
  rw [hsum, projPos_sub_projNeg, i_smul_neg_i_smul]

/-- **Main Bridge Theorem**: the exact defect in the mixed in-out / out-in
specialty relation `G^F_{12} + G^{\bar F}_{21} = (G^∨ + G^∧) + κ((1 - K)/(1 + K))`
is the Klein–Gordon kernel image of the relative Cayley transform of `K = S₂ S₁`. -/
theorem mixed_feynman_antiFeynman_eq_cayley (κ : R →ₗ[ℂ] A) (Gret Gadv : A)
    {S₁ S₂ : R} (h₁ : S₁ * S₁ = 1) (h₂ : S₂ * S₂ = 1)
    (hΥ : IsUnit (upsilon S₁ S₂)) (hΥ' : IsUnit (upsilon S₂ S₁))
    (hK : IsUnit (1 + relOp S₁ S₂)) :
    feynman Gadv (twoStatePos κ S₁ S₂ hΥ) +
        antiFeynman Gret (twoStatePos κ S₂ S₁ hΥ') =
      (Gret + Gadv) + κ (cayleyRel S₁ S₂ hK) := by
  rw [feynman_add_antiFeynman_mixed]
  dsimp [twoStatePos]
  rw [← smul_sub, i_smul_neg_i_smul, ← κ.map_sub,
    lambdaPos_sub_lambdaPos_swap h₁ h₂ hΥ hΥ' hK]

/-- Corollary: for a single fundamental decomposition (`S₁ = S₂`), the on-shell
Cayley obstruction vanishes and the specialty identity `G^F + G^{\bar F} = G^∨ + G^∧`
holds identically. -/
theorem single_state_specialty (κ : R →ₗ[ℂ] A) (Gret Gadv : A) (S : R)
    (hΥ : IsUnit (upsilon S S)) :
    feynman Gadv (twoStatePos κ S S hΥ) +
        antiFeynman Gret (twoStatePos κ S S hΥ) =
      Gret + Gadv :=
  feynman_add_antiFeynman_same Gret Gadv (twoStatePos κ S S hΥ)

end KreinBridge

end Propagators

end InfoGeometry.Krein.KleinGordonPropagatorAlgebra
