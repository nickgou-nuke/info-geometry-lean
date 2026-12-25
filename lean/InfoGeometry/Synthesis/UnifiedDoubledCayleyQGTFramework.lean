/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.OperatorAlgebra.TwinWavesLoxodromicBridge
import InfoGeometry.OperatorAlgebra.SymmetryAdaptedCayleyMetriplectic
import InfoGeometry.OperatorAlgebra.QGTMetricBerryUncertaintyBridge
import InfoGeometry.Singular.SchulzMoorePenroseDrazin
import InfoGeometry.Optimization.FiniteMaxCalExistence
import InfoGeometry.Canonical.SouriauKKSForm
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Tactic.NoncommRing

set_option autoImplicit false

/-!
# Unified Doubled-Real Cayley–Metriplectic, QGT, and Schulz Framework

Cross-lane synthesis reusing committed canonical owners (zero structures, zero wrappers,
zero duplicate definitions, zero custom axioms):

1. `doubledReal_cayley_preserves_symmetry_grassmannian_and_upsilon`:
   Connects `SymmetryAdaptedCayleyMetriplectic`, `QGTMetricBerryUncertaintyBridge`, and
   `TwinWavesLoxodromicBridge` to prove that skew-adjoint symmetry-commuting Cayley
   retractions preserve discrete symmetry sectors `S`, Grassmannian idempotency `ρ² = ρ`,
   Hermiticity `star ρ = ρ`, and the Halmos–Kato cross-twin identity
   `(2 * a - 1)² = 1 - 4 * (star b * b)`.
2. `doubledReal_cayley_dirac_sea_lock`:
   Connects symmetry-commuting Cayley evolution directly to Dirac-sea orthogonality
   `(C * Φ(a, b) * star C) * P_sea = 0`.
3. `doubledReal_cranking_qgt_uncertainty_bound`:
   Instantiates the mixed/abstract Robertson–Schrödinger QGT inequality onto cranked
   doubled-real Routhians and Hermitian observables `Φ(H₀, B_crank)`.
4. `doubledReal_projector_schulz_fixed`:
   Connects idempotent doubled-real states directly to `SchulzMoorePenroseDrazin.schulzStep`.
-/

namespace InfoGeometry.Synthesis.UnifiedDoubledCayleyQGTFramework

open InfoGeometry.OperatorAlgebra.TwinWavesLoxodromicBridge
open InfoGeometry.OperatorAlgebra.SymmetryAdaptedCayleyMetriplectic
open InfoGeometry.OperatorAlgebra.QGTMetricBerryUncertaintyBridge
open InfoGeometry.Singular.SchulzMoorePenroseDrazin
open InfoGeometry.Optimization
open SouriauKKS

/-- **Unified Cayley–Twin-Waves–Symmetry Theorem:**
For a doubled-real Grassmannian state `Φ(a, b)` (`star a = a`, `star b = -b`, `Φ(a, b)² = Φ(a, b)`),
any skew-adjoint generator `K` commuting with discrete symmetry `S` (`star S = S`) produces a
unitary Cayley retraction `C = cayleyTransform K inv1pK` such that the updated state
`ρ' = C * Φ(a, b) * star C`:
1. Remains inside the `S`-symmetry sector (eliminating inner-loop re-projection),
2. Remains an idempotent Grassmannian projector `ρ' * ρ' = ρ'`,
3. Remains self-adjoint `star ρ' = ρ'`,
4. Obeys the twin-wave Halmos–Kato identity `(2 * a - 1)² = 1 - 4 * (star b * b)`. -/
theorem doubledReal_cayley_preserves_symmetry_grassmannian_and_upsilon
    {A : Type*} [Ring A] [StarRing A]
    {a b : A} {S K inv1pK : Matrix (Fin 2) (Fin 2) A}
    (ha : star a = a) (hb : star b = -b)
    (hρidem : doubledReal a b * doubledReal a b = doubledReal a b)
    (hKstar : star K = -K)
    (hL : inv1pK * (1 + K) = 1) (hR : (1 + K) * inv1pK = 1)
    (hSstar : star S = S) (hSK : S * K = K * S)
    (hSρ : S * doubledReal a b = doubledReal a b * S) :
    let C := cayleyTransform K inv1pK
    let ρ' := C * doubledReal a b * star C
    S * ρ' = ρ' * S ∧
    ρ' * ρ' = ρ' ∧
    star ρ' = ρ' ∧
    (2 * a - 1) * (2 * a - 1) = 1 - 4 * (star b * b) := by
  have huC : star (cayleyTransform K inv1pK) * cayleyTransform K inv1pK = 1 :=
    (cayleyTransform_unitary hKstar hL hR).2
  have hSC : S * cayleyTransform K inv1pK = cayleyTransform K inv1pK * S :=
    cayleyTransform_comm_symmetry hSK hL hR
  have hρstar : star (doubledReal a b) = doubledReal a b :=
    (doubledReal_self_adjoint_iff a b).mpr ⟨ha, hb⟩
  have hconj :=
    cayley_conjugation_preserves_symmetry_and_grassmannian huC hSC hSstar hSρ hρidem hρstar
  have hupsilon : (2 * a - 1) * (2 * a - 1) = 1 - 4 * (star b * b) :=
    doubledReal_upsilon_eq_one_sub_four_BstarB hρidem hb
  exact ⟨hconj.1, hconj.2.1, hconj.2.2, hupsilon⟩

/-- **Topological Dirac-Sea Lock under Rational Cayley Flow:**
If the Cayley generator `K` commutes with the self-adjoint Dirac-sea projector `P_sea`, then
`doubledReal a b * P_sea = 0` is strictly invariant under `C * Φ(a, b) * star C`. -/
theorem doubledReal_cayley_dirac_sea_lock
    {A : Type*} [Ring A] [StarRing A]
    {a b : A} {P_sea K inv1pK : Matrix (Fin 2) (Fin 2) A}
    (hL : inv1pK * (1 + K) = 1) (hR : (1 + K) * inv1pK = 1)
    (hPstar : star P_sea = P_sea) (hPK : P_sea * K = K * P_sea)
    (h_orth : doubledReal a b * P_sea = 0) :
    (cayleyTransform K inv1pK * doubledReal a b * star (cayleyTransform K inv1pK)) * P_sea = 0 := by
  have hPC : P_sea * cayleyTransform K inv1pK = cayleyTransform K inv1pK * P_sea :=
    cayleyTransform_comm_symmetry hPK hL hR
  exact cayley_dirac_sea_orthogonality_lock hPC hPstar h_orth

/-- **Doubled-Real Cranking Quantum Geometric Tensor Uncertainty Bound:**
Instantiates `qgt_robertson_schrodinger_uncertainty` onto cranked doubled-real Routhians
`Φ(H₀, B_crank)` and Hermitian observables `Φ(X₀, X₁)`. -/
theorem doubledReal_cranking_qgt_uncertainty_bound
    {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    (τ : Matrix (Fin 2) (Fin 2) A →ₗ[ℂ] ℂ)
    (hpos : ∀ z : Matrix (Fin 2) (Fin 2) A, 0 ≤ (τ (star z * z)).re ∧ (τ (star z * z)).im = 0)
    (hstar : ∀ z : Matrix (Fin 2) (Fin 2) A, τ (star z) = star (τ z))
    {H₀ B_crank X₀ X₁ : A}
    (hH₀ : star H₀ = H₀) (hB : star B_crank = -B_crank)
    (hX₀ : star X₀ = X₀) (hX₁ : star X₁ = -X₁) :
    qgtMetric τ (doubledReal H₀ B_crank) (doubledReal X₀ X₁) ^ 2 +
        (1 / 4 : ℝ) * qgtBerry τ (doubledReal H₀ B_crank) (doubledReal X₀ X₁) ^ 2 ≤
      qgtMetric τ (doubledReal H₀ B_crank) (doubledReal H₀ B_crank) *
        qgtMetric τ (doubledReal X₀ X₁) (doubledReal X₀ X₁) := by
  have hH_sa : star (doubledReal H₀ B_crank) = doubledReal H₀ B_crank :=
    doubledReal_cranking_routhian_self_adjoint hH₀ hB
  have hX_sa : star (doubledReal X₀ X₁) = doubledReal X₀ X₁ :=
    (doubledReal_self_adjoint_iff X₀ X₁).mpr ⟨hX₀, hX₁⟩
  exact qgt_robertson_schrodinger_uncertainty τ hpos hstar hH_sa hX_sa

/-- Every idempotent doubled-real Grassmannian state `Φ(a, b)` is a fixed point of the
canonical Newton–Schulz step `schulzStep`. -/
theorem doubledReal_projector_schulz_fixed
    {A : Type*} [Ring A] {a b : A}
    (hρidem : doubledReal a b * doubledReal a b = doubledReal a b) :
    schulzStep (doubledReal a b) (doubledReal a b) = doubledReal a b := by
  have houter : doubledReal a b * doubledReal a b * doubledReal a b = doubledReal a b := by
    rw [hρidem, hρidem]
  exact schulzStep_fixed_of_outerInv houter

section QGTKKS
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-- **QGT Berry Curvature ↔ Souriau KKS 2-Form & Chevalley–Eilenberg Closure:**
For any complex-linear positive `*`-functional `τ : A →ₗ[ℂ] ℂ`, the antisymmetric QGT
curvature `qgtBerry τ X Y` equals `(kksForm τ X Y).im` and satisfies the Lie–Jacobi
cocycle identity via `SouriauKKS.kksForm_jacobi`. -/
theorem qgtBerry_eq_kksForm_im
    {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    (τ : A →ₗ[ℂ] ℂ) (X Y Z : A) :
    qgtBerry τ X Y = (kksForm τ X Y).im ∧
    qgtBerry τ X ⁅Y, Z⁆ + qgtBerry τ Y ⁅Z, X⁆ + qgtBerry τ Z ⁅X, Y⁆ = 0 := by
  have hbridge : ∀ U V : A, qgtBerry τ U V = (kksForm τ U V).im := by
    intro U V
    unfold qgtBerry kksForm
    rw [Ring.lie_def]
  refine ⟨hbridge X Y, ?_⟩
  rw [hbridge X ⁅Y, Z⁆, hbridge Y ⁅Z, X⁆, hbridge Z ⁅X, Y⁆,
    ← Complex.add_im, ← Complex.add_im, kksForm_jacobi τ X Y Z, Complex.zero_im]

end QGTKKS

/-- **MaxEnt + MaxCal + Eikonal-KKS Finite Path Variational Bridge:**
Reuses `FiniteMaxCalExistence.exists_maximizer_on_finite_feasible` to certify existence of
a feasible caliber-maximizing trajectory for `caliber p = eikonalKKS p - maxEntPotential p -
bkmDissipation p`, bounded above by the reversible Eikonal–MaxEnt functional whenever
`bkmDissipation ≥ 0`. -/
theorem exists_maxcal_maximizer_on_finite_caliber_action
    {Path : Type*} [DecidableEq Path]
    (candidates : Finset Path) (feasible : Path → Prop) [DecidablePred feasible]
    (eikonalKKS maxEntPotential bkmDissipation : Path → ℝ)
    (hfeasible : ∃ p ∈ candidates, feasible p)
    (hdiss : ∀ p ∈ candidates, 0 ≤ bkmDissipation p) :
    let caliber : Path → ℝ := fun p => eikonalKKS p - maxEntPotential p - bkmDissipation p
    ∃ p ∈ candidates, feasible p ∧
      (∀ q ∈ candidates, feasible q → caliber q ≤ caliber p) ∧
      caliber p ≤ eikonalKKS p - maxEntPotential p := by
  intro caliber
  obtain ⟨p, hp, hfp, hmax⟩ :=
    exists_maximizer_on_finite_feasible candidates feasible caliber hfeasible
  have hdp : 0 ≤ bkmDissipation p := hdiss p hp
  exact ⟨p, hp, hfp, hmax, by dsimp [caliber]; linarith⟩

end InfoGeometry.Synthesis.UnifiedDoubledCayleyQGTFramework
