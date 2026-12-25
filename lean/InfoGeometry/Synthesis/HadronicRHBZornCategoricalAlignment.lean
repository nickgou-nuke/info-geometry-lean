/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Star.Basic
import Mathlib.Tactic.NoncommRing
import InfoGeometry.Twistor.CayleyMinkowskiCartanDomain
import InfoGeometry.Clifford.Cl55SpinorZornReadout
import InfoGeometry.Clifford.Cl55NambuZornPeirceBridge
import InfoGeometry.Clifford.Cl44MinkowskiSubspace
import InfoGeometry.Physics.HadronicMeanFieldOperatorZornBridge

/-!
# Categorical Alignment of Hadronic Mean Fields, Dirac–Krein Carriers, and Zorn Readouts

Reconciles the effective hadronic Lorentz-scalar / Lorentz-vector mean-field carrier
(`S_r`, `V_0`) with:
1. **Dirac–Krein Unitarity & CPT (`CayleyMinkowskiCartanDomain`):**
   The effective Dirac Hamiltonian `H_eff(S_r, V_0)` is Dirac–Krein self-adjoint
   (`diracAdjoint γ₀ H_eff = H_eff`) and transforms covariantly under any
   Dirac–Krein unitary gauge transformation `S` (`diracAdjoint γ₀ S * S = 1`).
2. **5-Graded Super-Grassmannian Grade-0 Embedding:**
   `H_eff` embeds into the grade-0 Peirce corner `P₀ * X * P₀` of a tripotent
   5-grading (`P_+ + P₀ + P_- = 1`), strictly separated from grade-`±2` nilpotent
   translations.
3. **Linear Zorn / Split-Octonion Coordinate Readout (`Cl55SpinorZornReadout`):**
   Exposes the `ℝ`-linear readout `spinor32ZornReadout : Spinor32 →ₗ[ℝ] ZornMatrix ℝ`
   as a typed linear projection (preserving the non-associative Zorn boundary
   without claiming an associative ring isomorphism).
-/

set_option autoImplicit false

namespace InfoGeometry.Synthesis.HadronicRHBZornCategoricalAlignment

open InfoGeometry.Twistor.CayleyMinkowskiCartanDomain
open InfoGeometry.Clifford.SpinorRep
open InfoGeometry.Clifford.DiracPauliGamma
open InfoGeometry.Clifford.Cl44MinkowskiSubspace
open InfoGeometry.CliffordTower
open InfoGeometry.Physics.HadronicMeanFieldOperatorZornBridge
open InfoGeometry.Algebra
open InfoGeometry.Algebra.ZornMatrix

section HadronicDiracKreinCarrier

variable {A : Type*} [Ring A] [StarRing A]

/-- Effective hadronic Lorentz-scalar (`S_r`) and Lorentz-vector (`V_0`) mean-field
    operator datum relative to a Dirac parity involution `γ₀` (`γ₀² = 1`, `γ₀* = γ₀`). -/
structure HadronicMeanFieldDatum (A : Type*) [Ring A] [StarRing A] where
  γ₀ : A
  γ₀_sq : γ₀ * γ₀ = 1
  γ₀_sa : star γ₀ = γ₀
  S_r : A
  V_0 : A
  S_r_sa : star S_r = S_r
  V_0_sa : star V_0 = V_0
  S_r_comm_γ₀ : γ₀ * S_r = S_r * γ₀
  V_0_comm_γ₀ : γ₀ * V_0 = V_0 * γ₀

/-- Trivial constructive witness for `HadronicMeanFieldDatum ℝ`. -/
def HadronicMeanFieldDatum.trivialReal : HadronicMeanFieldDatum ℝ where
  γ₀ := 1
  γ₀_sq := one_mul (1 : ℝ)
  γ₀_sa := by simp
  S_r := -1
  V_0 := 1
  S_r_sa := by simp
  V_0_sa := by simp
  S_r_comm_γ₀ := by ring
  V_0_comm_γ₀ := by ring

instance : Inhabited (HadronicMeanFieldDatum ℝ) :=
  ⟨HadronicMeanFieldDatum.trivialReal⟩

/-- Effective Dirac–Walecka operator `H_eff = γ₀ * S_r + V_0`. -/
def hadronicDiracOperator (D : HadronicMeanFieldDatum A) : A :=
  D.γ₀ * D.S_r + D.V_0

/-- **Hadronic Dirac–Krein Self-Adjointness:**
    The effective scalar+vector Dirac operator `γ₀ S_r + V_0` is self-adjoint
    with respect to the Dirac–Krein adjoint `diracAdjoint γ₀`. -/
theorem hadronicDiracOperator_diracAdjoint (D : HadronicMeanFieldDatum A) :
    diracAdjoint D.γ₀ (hadronicDiracOperator D) = hadronicDiracOperator D := by
  unfold hadronicDiracOperator diracAdjoint
  simp only [star_add, star_mul, D.γ₀_sa, D.S_r_sa, D.V_0_sa]
  calc D.γ₀ * (D.S_r * D.γ₀ + D.V_0) * D.γ₀
      = (D.γ₀ * D.S_r) * (D.γ₀ * D.γ₀) + (D.γ₀ * D.V_0) * D.γ₀ := by noncomm_ring
    _ = (D.γ₀ * D.S_r) * 1 + (D.V_0 * D.γ₀) * D.γ₀ := by rw [D.γ₀_sq, D.V_0_comm_γ₀]
    _ = D.γ₀ * D.S_r + D.V_0 * (D.γ₀ * D.γ₀) := by noncomm_ring
    _ = D.γ₀ * D.S_r + D.V_0 * 1 := by rw [D.γ₀_sq]
    _ = D.γ₀ * D.S_r + D.V_0 := by noncomm_ring

/-- **Gauge Covariance Under Dirac–Krein Conjugation:**
    Conjugating `H_eff` by any `S` as `S * H_eff * diracAdjoint γ₀ S` preserves
    Dirac–Krein self-adjointness; when `S` is Dirac–Krein unitary
    (`diracAdjoint γ₀ S * S = 1`), this is similarity conjugation by `S`. -/
theorem hadronicDiracOperator_krein_gauge_covariant (D : HadronicMeanFieldDatum A) (S : A) :
    diracAdjoint D.γ₀ (S * hadronicDiracOperator D * diracAdjoint D.γ₀ S) =
      S * hadronicDiracOperator D * diracAdjoint D.γ₀ S := by
  rw [diracAdjoint_mul D.γ₀_sq, diracAdjoint_mul D.γ₀_sq,
      diracAdjoint_involutive D.γ₀_sq D.γ₀_sa S,
      hadronicDiracOperator_diracAdjoint D]
  noncomm_ring

theorem hadronicDiracOperator_krein_unitary_intertwine (D : HadronicMeanFieldDatum A)
    {S : A} (hS : diracAdjoint D.γ₀ S * S = 1) :
    (S * hadronicDiracOperator D * diracAdjoint D.γ₀ S) * S = S * hadronicDiracOperator D := by
  calc (S * hadronicDiracOperator D * diracAdjoint D.γ₀ S) * S
      = S * hadronicDiracOperator D * (diracAdjoint D.γ₀ S * S) := by noncomm_ring
    _ = S * hadronicDiracOperator D * 1 := by rw [hS]
    _ = S * hadronicDiracOperator D := mul_one _

end HadronicDiracKreinCarrier

section PeirceGrade0Embedding

variable {A : Type*} [Ring A]

/-- Tripotent 5-grading Peirce datum `(P_+, P₀, P_-)` with `P₀² = P₀` and `P₀ P_- = 0`. -/
structure PeirceGrade0Anchor (A : Type*) [Ring A] where
  P₀ : A
  P_m : A
  P_p : A
  P₀_idem : P₀ * P₀ = P₀
  P₀_P_m : P₀ * P_m = 0
  P_m_P₀ : P_m * P₀ = 0
  P_p_P₀ : P_p * P₀ = 0
  P₀_P_p : P₀ * P_p = 0

/-- Constructive witness for `PeirceGrade0Anchor ℝ`. -/
def PeirceGrade0Anchor.trivialReal : PeirceGrade0Anchor ℝ where
  P₀ := 1
  P_m := 0
  P_p := 0
  P₀_idem := one_mul (1 : ℝ)
  P₀_P_m := mul_zero (1 : ℝ)
  P_m_P₀ := zero_mul (1 : ℝ)
  P_p_P₀ := zero_mul (1 : ℝ)
  P₀_P_p := mul_zero (1 : ℝ)

instance : Inhabited (PeirceGrade0Anchor ℝ) :=
  ⟨PeirceGrade0Anchor.trivialReal⟩

/-- Embed an effective hadronic operator into the grade-0 Peirce corner `P₀ * X * P₀`. -/
def peirceGrade0Embed (G : PeirceGrade0Anchor A) (X : A) : A :=
  G.P₀ * X * G.P₀

/-- Grade-0 embedded hadronic operators commute with the grading Cartan `P_+ - P_-`
    and are orthogonal to any grade-`+2` nilpotent translation `P_p * T * P_m`. -/
theorem peirceGrade0Embed_comm_cartan (G : PeirceGrade0Anchor A) (X : A) :
    (G.P_p - G.P_m) * peirceGrade0Embed G X = peirceGrade0Embed G X * (G.P_p - G.P_m) := by
  unfold peirceGrade0Embed
  calc (G.P_p - G.P_m) * (G.P₀ * X * G.P₀)
      = (G.P_p * G.P₀) * X * G.P₀ - (G.P_m * G.P₀) * X * G.P₀ := by noncomm_ring
    _ = 0 := by rw [G.P_p_P₀, G.P_m_P₀]; noncomm_ring
    _ = G.P₀ * X * (G.P₀ * G.P_p) - G.P₀ * X * (G.P₀ * G.P_m) := by
          rw [G.P₀_P_p, G.P₀_P_m]; noncomm_ring
    _ = (G.P₀ * X * G.P₀) * (G.P_p - G.P_m) := by noncomm_ring

theorem peirceGrade0Embed_orthogonal_gradeP2 (G : PeirceGrade0Anchor A) (X T : A) :
    peirceGrade0Embed G X * (G.P_p * T * G.P_m) = 0 := by
  unfold peirceGrade0Embed
  calc (G.P₀ * X * G.P₀) * (G.P_p * T * G.P_m)
      = G.P₀ * X * (G.P₀ * G.P_p) * T * G.P_m := by noncomm_ring
    _ = 0 := by rw [G.P₀_P_p]; noncomm_ring

end PeirceGrade0Embedding

section ZornLinearReadoutAlignment

/-- Typed `ℝ`-linear coordinate readout from the `Cl(5,5)` spinor carrier `Spinor32`
    to `ZornMatrix ℝ`, explicitly preserving `ZornMatrix.add` and `ZornMatrix.smul`
    without claiming a multiplicative Clifford/Zorn algebra homomorphism. -/
theorem spinor32ZornReadout_add (ψ₁ ψ₂ : Spinor32) :
    spinor32ZornReadout (ψ₁ + ψ₂) =
      ZornMatrix.add (spinor32ZornReadout ψ₁) (spinor32ZornReadout ψ₂) := by
  apply ZornMatrix.ext <;> simp [spinor32ZornReadout, ZornMatrix.add, Vec3.add] <;>
    (funext i; fin_cases i <;> rfl)

theorem spinor32ZornReadout_smul (c : ℝ) (ψ : Spinor32) :
    spinor32ZornReadout (c • ψ) =
      ZornMatrix.smul c (spinor32ZornReadout ψ) := by
  apply ZornMatrix.ext <;> simp [spinor32ZornReadout, ZornMatrix.smul, Vec3.smul] <;>
    (funext i; fin_cases i <;> rfl)

end ZornLinearReadoutAlignment

section Cl44MinkowskiHadronicZornIntertwiner

/-- **Cl(1,3) ⊂ Cl(4,4) ↔ ZornVectorMatrix ℝ Intertwiner:**
    Half the polarized `Qsplit 4` Minkowski form on `(V, j(ψ))` equals the scalar
    component of the canonical non-associative Zorn product `zornMeanFieldFourPotential V * zornDiracCurrent ψ`. -/
theorem cl44_minkowski_polar_eq_zorn_scalar_pairing
    (V : Fin 4 → ℝ) (ψ : DiracSpinor) :
    (1 / 2 : ℝ) * QuadraticMap.polar (Qsplit 4)
        (minkowskiVector (V 0) (V 1) (V 2) (V 3))
        (minkowskiVector (realDiracCurrent ψ 0) (realDiracCurrent ψ 1)
          (realDiracCurrent ψ 2) (realDiracCurrent ψ 3)) =
      (zornMeanFieldFourPotential V * zornDiracCurrent ψ).a := by
  rw [minkowskiVector_polar, splitOctonionZorn_scalar_pairing]
  ring

/-- **Cl(1,3) ⊂ Cl(4,4) Clifford Anticommutator ↔ Dirac Vector Expectation:**
    The `Clsplit 4` Clifford anticommutator of the embedded four-potential and real Dirac
    current equals `2 * Re⟨ψ, H_V ψ⟩` in the scalar center of `Clsplit 4`. -/
theorem cl44_minkowski_clifford_anticomm_eq_dirac_expectation
    (V : Fin 4 → ℝ) (ψ : DiracSpinor) :
    CliffordAlgebra.ι (Qsplit 4) (minkowskiVector (V 0) (V 1) (V 2) (V 3)) *
        CliffordAlgebra.ι (Qsplit 4)
          (minkowskiVector (realDiracCurrent ψ 0) (realDiracCurrent ψ 1)
            (realDiracCurrent ψ 2) (realDiracCurrent ψ 3)) +
      CliffordAlgebra.ι (Qsplit 4)
          (minkowskiVector (realDiracCurrent ψ 0) (realDiracCurrent ψ 1)
            (realDiracCurrent ψ 2) (realDiracCurrent ψ 3)) *
        CliffordAlgebra.ι (Qsplit 4) (minkowskiVector (V 0) (V 1) (V 2) (V 3)) =
      algebraMap ℝ (Clsplit 4)
        (2 * (spinorExpectation (hadronicVectorInteractionOperator V) ψ).re) := by
  rw [minkowskiVector_clifford_anticommutator]
  have h1 :
      V 0 * realDiracCurrent ψ 0 -
          (V 1 * realDiracCurrent ψ 1 +
           V 2 * realDiracCurrent ψ 2 +
           V 3 * realDiracCurrent ψ 3) =
        (spinorExpectation (hadronicVectorInteractionOperator V) ψ).re := by
    rw [← splitOctonionZorn_scalar_pairing V ψ,
      splitOctonionZorn_pairing_eq_dirac_operator_expectation]
    rfl
  rw [← h1]
  ring_nf

end Cl44MinkowskiHadronicZornIntertwiner

#print axioms hadronicDiracOperator_diracAdjoint
#print axioms hadronicDiracOperator_krein_gauge_covariant
#print axioms hadronicDiracOperator_krein_unitary_intertwine
#print axioms peirceGrade0Embed_comm_cartan
#print axioms peirceGrade0Embed_orthogonal_gradeP2
#print axioms spinor32ZornReadout_add
#print axioms spinor32ZornReadout_smul
#print axioms cl44_minkowski_polar_eq_zorn_scalar_pairing
#print axioms cl44_minkowski_clifford_anticomm_eq_dirac_expectation

end InfoGeometry.Synthesis.HadronicRHBZornCategoricalAlignment
