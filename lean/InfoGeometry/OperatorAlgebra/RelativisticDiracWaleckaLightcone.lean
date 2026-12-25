/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.OperatorAlgebra.RelativisticPeirceCausalConeKeldysh
import InfoGeometry.OperatorAlgebra.TwinWavesLoxodromicKreinBridge
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Star.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Relativistic Equivariant Dirac–Walecka Equation, Spin–Orbit Commutator, and Chiral Lightcone

Formalizes the relativistic lifting of the FMD / Zorn-operator wavepacket formalism
(zero `sorry`, `admit`, or custom axioms):

1. **Noncommutative Walecka Scalar/Vector Dirac Reduction & Spin–Orbit Commutator (`[Ring A]`)**:
   - Scalar potential `S` and vector potential `V` combine additively in the binding channel
     `waleckaBinding V S = V + S`, constructively in the spin–orbit potential
     `waleckaSpinOrbitPot V S = V - S`, and shrink the Dirac effective mass
     `effectiveMass M S = M + S`.
   - Near the mass shell `E = M + V + S + δ`, the lower-component denominator
     `lowerDenom E M S V = E + M + S - V` cancels `V` identically, leaving `2 * effectiveMass M S + δ`.
   - Exact noncommutative Schur-complement elimination and exact spin–orbit commutator identity
     `Pi * D⁻¹ - D⁻¹ * Pi = D⁻¹ * (Pi * (V - S) - (V - S) * Pi) * D⁻¹`, together with the
     pseudospin-symmetry vanishing theorem (`V = S ⇒ [Pi, D⁻¹] = 0`).
2. **`SL(2, ℂ)` Chiral Dirac Equivariance & Krein `γ⁰`-Invariance (`Fin 2 ⊕ Fin 2`)**:
   - The bispinor boost `S(B) = diag(B, (B⁻¹)ᴴ)` preserves the off-diagonal Krein metric
     `γ⁰ = fromBlocks 0 1 1 0` identically: `S(B)ᴴ * γ⁰ * S(B) = γ⁰`.
   - The chiral Weyl–Dirac operator transforms covariantly into `(B P Bᴴ, (B⁻¹)ᴴ P̄ B⁻¹)`
     and squares to the Klein–Gordon invariant `c • 1` when `P * P̄ = P̄ * P = c • 1`.
3. **Circular Polarization Carried on the Chiral Lightcone Algebra**:
   - Diagonal lift `chiralDiagLift` commutes with `γ⁰`, yields an orthogonal Peirce
     resolution `chiralDiagLift P_up + chiralDiagLift P_down = 1` on `Fin 2 ⊕ Fin 2`, and
     projects `weylKinetic` directly onto the circular-polarization screen.
-/

namespace InfoGeometry.OperatorAlgebra.RelativisticDiracWaleckaLightcone

open RelativisticPeirceCausalConeKeldysh
open TwinWavesLoxodromicKreinBridge

/-! ## Part 1: Operator-Valued Walecka Potentials & Exact Spin–Orbit Commutator -/

section WaleckaOperatorDirac

variable {A : Type*} [Ring A]

/-- Walecka central binding combination `V + S` (attractive/repulsive near-cancellation). -/
def waleckaBinding (V S : A) : A := V + S

/-- Walecka spin–orbit driving combination `V - S` (constructive reinforcement). -/
def waleckaSpinOrbitPot (V S : A) : A := V - S

/-- Relativistic Dirac effective mass operator `M* = M + S`. -/
def effectiveMass (M S : A) : A := M + S

/-- Lower Dirac component denominator operator `D = E + M + S - V`. -/
def lowerDenom (E M S V : A) : A := E + M + S - V

/-- **Vector Cancellation in Lower Denominator**:
At `E = M + V + S + δ`, `lowerDenom E M S V = 2 * effectiveMass M S + δ` identically over `[Ring A]`. -/
theorem lowerDenom_near_mass_shell (M S V δ : A) :
    lowerDenom (M + V + S + δ) M S V = 2 * effectiveMass M S + δ := by
  dsimp only [lowerDenom, effectiveMass]
  noncomm_ring

/-- **Exact Noncommutative Schur-Complement Reduction**:
Eliminating the lower spinor `ψ_l` via `D * ψ_l = PiStar * ψ_u` and `D * Dinv = 1` inside
`(M + S + V) * ψ_u + Pi * ψ_l = E * ψ_u` yields the upper Walecka effective equation. -/
theorem walecka_lower_elim_upper_eq {E M S V Pi PiStar ψ_u ψ_l Dinv : A}
    (hD : Dinv * lowerDenom E M S V = 1)
    (hlow : lowerDenom E M S V * ψ_l = PiStar * ψ_u)
    (hup : (M + S + V) * ψ_u + Pi * ψ_l = E * ψ_u) :
    (M + waleckaBinding V S + Pi * Dinv * PiStar) * ψ_u = E * ψ_u := by
  have hψl : ψ_l = Dinv * (PiStar * ψ_u) := by
    calc
      ψ_l = (Dinv * lowerDenom E M S V) * ψ_l := by rw [hD, one_mul]
      _ = Dinv * (lowerDenom E M S V * ψ_l) := by rw [mul_assoc]
      _ = Dinv * (PiStar * ψ_u) := by rw [hlow]
  dsimp only [waleckaBinding]
  calc
    (M + (V + S) + Pi * Dinv * PiStar) * ψ_u
        = (M + S + V) * ψ_u + Pi * (Dinv * (PiStar * ψ_u)) := by noncomm_ring
    _ = (M + S + V) * ψ_u + Pi * ψ_l := by rw [← hψl]
    _ = E * ψ_u := hup

/-- **Exact Noncommutative Walecka Spin–Orbit Commutator Identity**:
Whenever `Pi` commutes with `E + M` (`Pi * (E + M) = (E + M) * Pi`) and `D = lowerDenom E M S V`
is invertible with inverse `Dinv`, the resolvent commutator equals
`Pi * D⁻¹ - D⁻¹ * Pi = D⁻¹ * [Pi, V - S] * D⁻¹` (yielding `∝ (2 M*)⁻² [σ·p, V - S]`). -/
theorem walecka_spinOrbit_commutator {E M S V Pi Dinv : A}
    (hDL : Dinv * lowerDenom E M S V = 1)
    (hDR : lowerDenom E M S V * Dinv = 1)
    (hEM : Pi * (E + M) = (E + M) * Pi) :
    Pi * Dinv - Dinv * Pi =
      Dinv * (Pi * waleckaSpinOrbitPot V S - waleckaSpinOrbitPot V S * Pi) * Dinv := by
  have hDdiff :
      lowerDenom E M S V * Pi - Pi * lowerDenom E M S V =
        Pi * waleckaSpinOrbitPot V S - waleckaSpinOrbitPot V S * Pi := by
    have hsplit : lowerDenom E M S V = (E + M) - waleckaSpinOrbitPot V S := by
      dsimp only [lowerDenom, waleckaSpinOrbitPot]
      noncomm_ring
    rw [hsplit]
    calc
      ((E + M) - waleckaSpinOrbitPot V S) * Pi - Pi * ((E + M) - waleckaSpinOrbitPot V S)
          = ((E + M) * Pi - Pi * (E + M)) +
              (Pi * waleckaSpinOrbitPot V S - waleckaSpinOrbitPot V S * Pi) := by noncomm_ring
      _ = Pi * waleckaSpinOrbitPot V S - waleckaSpinOrbitPot V S * Pi := by
            rw [← hEM, sub_self, zero_add]
  calc
    Pi * Dinv - Dinv * Pi
        = (Dinv * lowerDenom E M S V) * Pi * Dinv -
            Dinv * Pi * (lowerDenom E M S V * Dinv) := by rw [hDL, hDR, one_mul, mul_one]
    _ = Dinv * (lowerDenom E M S V * Pi - Pi * lowerDenom E M S V) * Dinv := by noncomm_ring
    _ = Dinv * (Pi * waleckaSpinOrbitPot V S - waleckaSpinOrbitPot V S * Pi) * Dinv := by
          rw [hDdiff]

/-- **Pseudospin Symmetry Limit (`V = S`)**: When vector and scalar potentials balance
(`V = S`), the spin–orbit commutator vanishes identically (`Pi * D⁻¹ = D⁻¹ * Pi`). -/
theorem walecka_pseudospin_comm_zero {E M V Pi Dinv : A}
    (hDL : Dinv * lowerDenom E M V V = 1)
    (hDR : lowerDenom E M V V * Dinv = 1)
    (hEM : Pi * (E + M) = (E + M) * Pi) :
    Pi * Dinv = Dinv * Pi := by
  have h := walecka_spinOrbit_commutator hDL hDR hEM
  have hw : waleckaSpinOrbitPot V V = 0 := by
    dsimp only [waleckaSpinOrbitPot]
    exact sub_self V
  rw [hw, mul_zero, zero_mul, sub_self, mul_zero, zero_mul] at h
  exact sub_eq_zero.mp h

end WaleckaOperatorDirac

/-! ## Part 2: `SL(2, ℂ)` Chiral Dirac Equivariance & Krein `γ⁰`-Invariance -/

section SL2CDiracEquivariance

open scoped Matrix

/-- Off-diagonal chiral Dirac / Krein fundamental metric `γ⁰ = [[0, I], [I, 0]]`. -/
def gamma0 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  Matrix.fromBlocks 0 1 1 0

/-- Chiral Dirac Lorentz boost representation `S(B) = diag(B, (B⁻¹)ᴴ)`. -/
def diracBoost (B Binv : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  Matrix.fromBlocks B 0 0 Binvᴴ

/-- Chiral Weyl kinetic operator `D_W(P, P̄) = [[0, P], [P̄, 0]]`. -/
def weylKinetic (P Pbar : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  Matrix.fromBlocks 0 P Pbar 0

theorem gamma0_sq : gamma0 * gamma0 = 1 := by
  dsimp only [gamma0]
  rw [Matrix.fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_one, add_zero, zero_add,
    Matrix.fromBlocks_one]

theorem gamma0_conjTranspose : gamma0ᴴ = gamma0 := by
  dsimp only [gamma0]
  rw [Matrix.fromBlocks_conjTranspose]
  simp only [Matrix.conjTranspose_zero, Matrix.conjTranspose_one]

/-- Explicit non-commutativity witness in the `2 × 2` spinor algebra. -/
theorem dirac2_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A :=
  ⟨RelativisticPeirceCausalConeKeldysh.P_up,
   RelativisticPeirceCausalConeKeldysh.sigmaPlus,
   RelativisticPeirceCausalConeKeldysh.peirce_noncomm_witness⟩

/-- Explicit non-commutativity witness in `M₂(A)` over any nontrivial ring `A`. -/
theorem dirac2_ring_noncomm_witness {A : Type*} [Ring A] [Nontrivial A] :
    ∃ X Y : Matrix (Fin 2) (Fin 2) A, X * Y ≠ Y * X := by
  refine ⟨!![0, 1; 0, 0], !![0, 0; 1, 0], ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) A => M 0 0) h
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00

/-- Explicit non-commutativity witness in the `4 × 4` chiral Dirac algebra:
`γ⁰` does not commute with the upper-right Weyl block `[[0, I], [0, 0]]`. -/
theorem gamma0_weyl_noncomm_witness :
    ∃ A B : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ, A * B ≠ B * A := by
  refine ⟨gamma0, weylKinetic 1 0, ?_⟩
  intro h
  have h11 := congrFun (congrFun h (Sum.inr 0)) (Sum.inr 0)
  dsimp only [gamma0, weylKinetic] at h11
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply] at h11
  simp at h11

/-- **`SL(2, ℂ)` Krein Metric Invariance (`S(B)ᴴ γ⁰ S(B) = γ⁰`)**:
Chiral Lorentz boosts preserve the indefinite Krein Dirac form `γ⁰` identically. -/
theorem diracBoost_krein_invariant (B Binv : Matrix (Fin 2) (Fin 2) ℂ) (hinv : Binv * B = 1) :
    (diracBoost B Binv)ᴴ * gamma0 * diracBoost B Binv = gamma0 := by
  have hct : Bᴴ * Binvᴴ = 1 := by
    have ht := congrArg Matrix.conjTranspose hinv
    simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_one] using ht
  dsimp only [diracBoost, gamma0]
  rw [Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero, Matrix.conjTranspose_conjTranspose,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_one, Matrix.one_mul, add_zero, zero_add,
    hinv, hct]

/-- **Relativistic Dirac–Weyl Boost Equivariance**:
Boosting both chiral spinor slots transforms `(P, P̄)` covariantly to `(B P Bᴴ, (B⁻¹)ᴴ P̄ B⁻¹)`. -/
theorem weylKinetic_boost_equivariant (B Binv P Pbar : Matrix (Fin 2) (Fin 2) ℂ) :
    diracBoost B Binv * weylKinetic P Pbar * Matrix.fromBlocks Binv 0 0 Bᴴ =
      weylKinetic (B * P * Bᴴ) (Binvᴴ * Pbar * Binv) := by
  dsimp only [diracBoost, weylKinetic]
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]

/-- **Klein–Gordon Mass-Shell Square**:
Whenever `P * P̄ = c • 1` and `P̄ * P = c • 1`, the chiral Weyl operator squares to `c • 1`. -/
theorem weylKinetic_sq_kleinGordon (P Pbar : Matrix (Fin 2) (Fin 2) ℂ) (c : ℂ)
    (h1 : P * Pbar = c • 1) (h2 : Pbar * P = c • 1) :
    weylKinetic P Pbar * weylKinetic P Pbar = c • 1 := by
  dsimp only [weylKinetic]
  rw [Matrix.fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, h1, h2]
  ext (i | i) (j | j) <;> simp [Matrix.one_apply]

/-- Mass-augmented chiral Dirac operator `D_D(P, P̄, M) = weylKinetic P P̄ - diag(M, M)`. -/
def chiralDiracOp (P Pbar M : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  Matrix.fromBlocks (-M) P Pbar (-M)

theorem chiralDiracOp_eq_split (P Pbar M : Matrix (Fin 2) (Fin 2) ℂ) :
    chiralDiracOp P Pbar M = weylKinetic P Pbar - Matrix.fromBlocks M 0 0 M := by
  ext (i | i) (j | j) <;> simp [chiralDiracOp, weylKinetic]

end SL2CDiracEquivariance

/-! ## Part 3: Circular Polarization Carried on the Chiral Lightcone Algebra -/

section CircularPolarizationLightcone

/-- Diagonal embedding of a `2 × 2` circular-polarization operator on both chiral Weyl sheets. -/
def chiralDiagLift (X : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  Matrix.fromBlocks X 0 0 X

/-- Circular-polarization operators commute identically with the Krein metric `γ⁰`. -/
theorem chiralDiagLift_comm_gamma0 (X : Matrix (Fin 2) (Fin 2) ℂ) :
    gamma0 * chiralDiagLift X = chiralDiagLift X * gamma0 := by
  dsimp only [gamma0, chiralDiagLift]
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_one, Matrix.one_mul, add_zero, zero_add]

theorem chiralLightcone_peirce_complete :
    chiralDiagLift P_up + chiralDiagLift P_down = 1 := by
  dsimp only [chiralDiagLift]
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [P_up, P_down, Matrix.one_apply]

theorem chiralLightcone_peirce_orthog :
    chiralDiagLift P_up * chiralDiagLift P_down = 0 := by
  have horth : P_up * P_down = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P_up, P_down, Matrix.mul_apply, Fin.sum_univ_two]
  dsimp only [chiralDiagLift]
  rw [Matrix.fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, horth]
  ext (i | i) (j | j) <;> simp

/-- Projecting the chiral Weyl–Dirac operator across the two circular lightcone rays
extracts the transverse circular-polarization block `P_↑ P P_↓`. -/
theorem chiralDiagLift_weyl_intertwine (P Pbar : Matrix (Fin 2) (Fin 2) ℂ) :
    chiralDiagLift P_up * weylKinetic P Pbar * chiralDiagLift P_down =
      weylKinetic (P_up * P * P_down) (P_up * Pbar * P_down) := by
  dsimp only [chiralDiagLift, weylKinetic]
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]

end CircularPolarizationLightcone

/-! ## Part 4: Relativistic Hartree–Bogoliubov `(++, --, +-, -+)` `(β, τ_z)` Peirce Partition -/

section RelativisticHartreeBogoliubovPeirce

open scoped Matrix

variable {A : Type*} [Ring A]

/-- **Walecka Charge-Conjugation Duality (Binding ↔ Spin–Orbit)**:
Flipping the Lorentz vector potential `V ↦ -V` while keeping scalar `S` fixed turns the
nucleon binding cancellation `V + S` into the negated spin–orbit combination `-(V - S)`. -/
theorem waleckaBinding_chargeConj (V S : A) :
    waleckaBinding (-V) S = -waleckaSpinOrbitPot V S := by
  dsimp only [waleckaBinding, waleckaSpinOrbitPot]
  noncomm_ring

/-- Flipping `V ↦ -V` turns the spin–orbit driving combination `V - S` into `-(V + S)`
(antinucleon spin symmetry in the `V + S ≈ 0` pseudospin limit). -/
theorem waleckaSpinOrbitPot_chargeConj (V S : A) :
    waleckaSpinOrbitPot (-V) S = -waleckaBinding V S := by
  dsimp only [waleckaBinding, waleckaSpinOrbitPot]
  noncomm_ring

/-- Dirac `2 × 2` `(upper, lower)` Walecka Hamiltonian block `[[M + S + V, Π], [Π*, -(M + S) + V]]`. -/
def diracWaleckaBlock (M S V Pi PiStar : A) : Matrix (Fin 2) (Fin 2) A :=
  !![M + S + V, Pi; PiStar, -(M + S) + V]

/-- Dirac `β = diag(1, -1)` involution block in `Fin 2`. -/
def diracBetaBlock : Matrix (Fin 2) (Fin 2) A :=
  !![(1 : A), 0; 0, -1]

theorem diracBetaBlock_sq :
    (diracBetaBlock : Matrix (Fin 2) (Fin 2) A) * diracBetaBlock = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diracBetaBlock, Matrix.mul_apply, Fin.sum_univ_two]

/-- **Standard Dirac Block Trace**:
Summing the upper and lower diagonal blocks isolates the pure vector potential `2 * V`. -/
theorem diracWaleckaBlock_diag_sum (M S V Pi PiStar : A) :
    diracWaleckaBlock M S V Pi PiStar 0 0 + diracWaleckaBlock M S V Pi PiStar 1 1 = 2 * V := by
  simp [diracWaleckaBlock]
  noncomm_ring

/-- **Krein-Twisted (`β`-Weighted) Dirac Trace**:
Weighting by `diracBetaBlock` cancels the vector field and isolates `2 * M* = 2 * (M + S)`. -/
theorem diracBeta_mul_diracWaleckaBlock_diag_sum (M S V Pi PiStar : A) :
    ((diracBetaBlock : Matrix (Fin 2) (Fin 2) A) * diracWaleckaBlock M S V Pi PiStar) 0 0 +
      ((diracBetaBlock : Matrix (Fin 2) (Fin 2) A) * diracWaleckaBlock M S V Pi PiStar) 1 1 =
      2 * effectiveMass M S := by
  simp [diracBetaBlock, diracWaleckaBlock, effectiveMass, Matrix.mul_apply, Fin.sum_univ_two]
  noncomm_ring

/-- Nambu particle–hole grading operator `τ_z = diag(1, -1)` on `Fin 2 ⊕ Fin 2`. -/
def rhbTauZ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) A :=
  Matrix.fromBlocks 1 0 0 (-1)

/-- Dirac upper–lower grading operator `β ⊕ β` on `Fin 2 ⊕ Fin 2`. -/
def rhbBeta : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) A :=
  Matrix.fromBlocks diracBetaBlock 0 0 diracBetaBlock

theorem rhbTauZ_sq : (rhbTauZ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) A) * rhbTauZ = 1 := by
  dsimp only [rhbTauZ]
  rw [Matrix.fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_one, Matrix.neg_mul, Matrix.mul_neg,
    neg_neg, neg_zero, add_zero, zero_add, Matrix.fromBlocks_one]

theorem rhbBeta_sq : (rhbBeta : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) A) * rhbBeta = 1 := by
  dsimp only [rhbBeta]
  rw [Matrix.fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, diracBetaBlock_sq,
    Matrix.fromBlocks_one]

/-- The Nambu charge grading `τ_z` and Dirac parity grading `β` commute identically. -/
theorem rhbTauZ_comm_rhbBeta :
    (rhbTauZ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) A) * rhbBeta = rhbBeta * rhbTauZ := by
  dsimp only [rhbTauZ, rhbBeta]
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul, Matrix.mul_one,
    Matrix.neg_mul, Matrix.mul_neg, neg_zero, add_zero, zero_add]

/-- Dirac upper projector `P_+ = !![1, 0; 0, 0]`. -/
def diracUpperProj : Matrix (Fin 2) (Fin 2) A := !![1, 0; 0, 0]

/-- Dirac lower projector `P_- = !![0, 0; 0, 1]`. -/
def diracLowerProj : Matrix (Fin 2) (Fin 2) A := !![0, 0; 0, 1]

private theorem diracUpperProj_idem :
    (diracUpperProj : Matrix (Fin 2) (Fin 2) A) * diracUpperProj = diracUpperProj := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [diracUpperProj, Matrix.mul_apply, Fin.sum_univ_two]

private theorem diracLowerProj_idem :
    (diracLowerProj : Matrix (Fin 2) (Fin 2) A) * diracLowerProj = diracLowerProj := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [diracLowerProj, Matrix.mul_apply, Fin.sum_univ_two]

private theorem diracUpper_mul_lower :
    (diracUpperProj : Matrix (Fin 2) (Fin 2) A) * diracLowerProj = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [diracUpperProj, diracLowerProj, Matrix.mul_apply, Fin.sum_univ_two]

private theorem diracLower_mul_upper :
    (diracLowerProj : Matrix (Fin 2) (Fin 2) A) * diracUpperProj = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [diracUpperProj, diracLowerProj, Matrix.mul_apply, Fin.sum_univ_two]

/-- RHB Peirce projector `(+, +)`: particle upper sector. -/
def rhbProjPP : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) A :=
  Matrix.fromBlocks diracUpperProj 0 0 0

/-- RHB Peirce projector `(+, -)`: particle lower sector. -/
def rhbProjPM : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) A :=
  Matrix.fromBlocks diracLowerProj 0 0 0

/-- RHB Peirce projector `(-, +)`: hole upper sector. -/
def rhbProjMP : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) A :=
  Matrix.fromBlocks 0 0 0 diracUpperProj

/-- RHB Peirce projector `(-, -)`: hole lower sector. -/
def rhbProjMM : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) A :=
  Matrix.fromBlocks 0 0 0 diracLowerProj

theorem rhbProjPP_idem : (rhbProjPP : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) A) * rhbProjPP = rhbProjPP := by
  dsimp only [rhbProjPP]; rw [Matrix.fromBlocks_multiply]; simp [diracUpperProj_idem]

theorem rhbProjPM_idem : (rhbProjPM : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) A) * rhbProjPM = rhbProjPM := by
  dsimp only [rhbProjPM]; rw [Matrix.fromBlocks_multiply]; simp [diracLowerProj_idem]

theorem rhbProjMP_idem : (rhbProjMP : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) A) * rhbProjMP = rhbProjMP := by
  dsimp only [rhbProjMP]; rw [Matrix.fromBlocks_multiply]; simp [diracUpperProj_idem]

theorem rhbProjMM_idem : (rhbProjMM : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) A) * rhbProjMM = rhbProjMM := by
  dsimp only [rhbProjMM]; rw [Matrix.fromBlocks_multiply]; simp [diracLowerProj_idem]

theorem rhbProjPP_mul_PM : (rhbProjPP : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) A) * rhbProjPM = 0 := by
  dsimp only [rhbProjPP, rhbProjPM]; rw [Matrix.fromBlocks_multiply]; simp [diracUpper_mul_lower]

theorem rhbProjPP_mul_MP : (rhbProjPP : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) A) * rhbProjMP = 0 := by
  dsimp only [rhbProjPP, rhbProjMP]; rw [Matrix.fromBlocks_multiply]; simp

theorem rhbProjPP_mul_MM : (rhbProjPP : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) A) * rhbProjMM = 0 := by
  dsimp only [rhbProjPP, rhbProjMM]; rw [Matrix.fromBlocks_multiply]; simp

theorem rhbProjPM_mul_MP : (rhbProjPM : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) A) * rhbProjMP = 0 := by
  dsimp only [rhbProjPM, rhbProjMP]; rw [Matrix.fromBlocks_multiply]; simp

theorem rhbProjPM_mul_MM : (rhbProjPM : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) A) * rhbProjMM = 0 := by
  dsimp only [rhbProjPM, rhbProjMM]; rw [Matrix.fromBlocks_multiply]; simp

theorem rhbProjMP_mul_MM : (rhbProjMP : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) A) * rhbProjMM = 0 := by
  dsimp only [rhbProjMP, rhbProjMM]; rw [Matrix.fromBlocks_multiply]; simp [diracUpper_mul_lower]

theorem rhbProj_complete :
    (rhbProjPP : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) A) + rhbProjPM + rhbProjMP + rhbProjMM = 1 := by
  dsimp only [rhbProjPP, rhbProjPM, rhbProjMP, rhbProjMM]
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [diracUpperProj, diracLowerProj, Matrix.one_apply]

/-- **Parity-Even RHB Pairing Selection Rule**:
A pairing block `Δ` commutes with `diracBetaBlock` iff its Dirac upper–lower off-diagonal blocks
`Δ 0 1` and `Δ 1 0` vanish (purely diagonal in `(++, --)`). -/
theorem rhbPairing_even_comm_beta_iff (Δ : Matrix (Fin 2) (Fin 2) A)
    (h2 : ∀ x : A, x + x = 0 → x = 0) :
    diracBetaBlock * Δ = Δ * diracBetaBlock ↔ Δ 0 1 = 0 ∧ Δ 1 0 = 0 := by
  constructor
  · intro h
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) A => M 0 1) h
    have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) A => M 1 0) h
    simp only [diracBetaBlock, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      one_mul, zero_mul, neg_mul, mul_one, mul_zero, mul_neg, add_zero, zero_add] at h01 h10
    constructor
    · exact h2 (Δ 0 1) (by
        calc
          Δ 0 1 + Δ 0 1 = Δ 0 1 - -(Δ 0 1) := (sub_neg_eq_add _ _).symm
          _ = 0 := sub_eq_zero.mpr h01)
    · exact h2 (Δ 1 0) (by
        calc
          Δ 1 0 + Δ 1 0 = -( -(Δ 1 0) - Δ 1 0 ) := by noncomm_ring
          _ = 0 := by rw [sub_eq_zero.mpr h10, neg_zero])
  · rintro ⟨h01, h10⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [diracBetaBlock, Matrix.mul_apply, Fin.sum_univ_two, h01, h10]

/-- **Parity-Odd RHB Pairing Selection Rule**:
A pairing block `Δ` anticommutes with `diracBetaBlock` iff its Dirac diagonal blocks
`Δ 0 0` and `Δ 1 1` vanish (purely off-diagonal in `(+- , -+)`). -/
theorem rhbPairing_odd_anticomm_beta_iff (Δ : Matrix (Fin 2) (Fin 2) A)
    (h2 : ∀ x : A, x + x = 0 → x = 0) :
    diracBetaBlock * Δ = -(Δ * diracBetaBlock) ↔ Δ 0 0 = 0 ∧ Δ 1 1 = 0 := by
  constructor
  · intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) A => M 0 0) h
    have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) A => M 1 1) h
    simp only [diracBetaBlock, Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      one_mul, zero_mul, neg_mul, mul_one, mul_zero, mul_neg, add_zero, zero_add] at h00 h11
    constructor
    · exact h2 (Δ 0 0) (eq_neg_iff_add_eq_zero.mp h00)
    · exact h2 (Δ 1 1) (by
        have h11' : -(Δ 1 1) = Δ 1 1 := by simpa using h11
        calc
          Δ 1 1 + Δ 1 1 = -(Δ 1 1) + Δ 1 1 := by rw [h11']
          _ = 0 := neg_add_cancel (Δ 1 1))
  · rintro ⟨h00, h11⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [diracBetaBlock, Matrix.mul_apply, Fin.sum_univ_two, h00, h11]

end RelativisticHartreeBogoliubovPeirce

end InfoGeometry.OperatorAlgebra.RelativisticDiracWaleckaLightcone
