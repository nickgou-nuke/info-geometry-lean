import Mathlib.Algebra.Ring.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import InfoGeometry.Algebra.FiniteSpinAlgebra
import InfoGeometry.Thermodynamics.TAPRepulsion

/-!
# Primon gas conserved-charge algebra and `2 × 2` GUE level repulsion

This module establishes:

* algebraic Lie-commutator identities (`commutator_self`, `commutator_skew`,
  `commutator_jacobi`) and conserved-charge vanishing (`trap_is_conserved_charge`);
* the Bost--Connes logarithmic primon energy map `primonEnergy p = Real.log p`
  and injectivity on distinct primes;
* `2 × 2` complex-Hermitian GUE level-pair Hamiltonians for primon energy pairs:
  Hermiticity, exact Vandermonde gap identity `(λ₊ - λ₋)² = (E_p - E_q)² + 4(b² + d²)`,
  codimension-3 crossing equivalence, and strict level repulsion for distinct primes.
-/

namespace InfoGeometry.Canonical.PrimonGasGUE

section ConservedChargeAlgebra

variable {H : Type*} [Ring H]

/- The total operator Hamiltonian of the 1D Boson-Fermion lattice. -/
variable (Hamiltonian : H)

/- The macroscopic domain wall projector of the Harmonic Trap. -/
variable (P_trap : H)

/-- The Lie bracket (commutator) of two operators. -/
def commutator (A B : H) : H := A * B - B * A

/-- If the Hamiltonian commutes with the trap element, their commutator is zero. -/
theorem trap_is_conserved_charge
    (trap_invariance : Hamiltonian * P_trap = P_trap * Hamiltonian) :
    commutator Hamiltonian P_trap = 0 := by
  unfold commutator
  rw [trap_invariance]
  exact sub_self (P_trap * Hamiltonian)

/-- Every operator has vanishing self-commutator. -/
theorem commutator_self (A : H) : commutator A A = 0 := by
  simp [commutator]

/-- Antisymmetry (skew-symmetry) of the operator commutator. -/
theorem commutator_skew (A B : H) : commutator A B = -commutator B A := by
  simp [commutator, neg_sub]

/-- Left additivity of the operator commutator. -/
theorem commutator_add_left (A B C : H) :
    commutator (A + B) C = commutator A C + commutator B C := by
  simp [commutator, add_mul, mul_add]
  abel

/-- Right additivity of the operator commutator. -/
theorem commutator_add_right (A B C : H) :
    commutator A (B + C) = commutator A B + commutator A C := by
  simp [commutator, add_mul, mul_add]
  abel

/-- Jacobi identity for the associative-ring commutator. -/
theorem commutator_jacobi (A B C : H) :
    commutator A (commutator B C) +
      commutator B (commutator C A) +
      commutator C (commutator A B) = 0 := by
  simp only [commutator, mul_sub, sub_mul, mul_assoc]
  abel

end ConservedChargeAlgebra

section PrimonPairGUE

open InfoGeometry.Thermodynamics

/-- Logarithmic primon single-particle energy `E_p = log p`. -/
noncomputable def primonEnergy (p : ℕ) : ℝ :=
  Real.log (p : ℝ)

/-- Primon energies are strictly increasing for positive integers `1 ≤ p < q`. -/
theorem primonEnergy_strictMono {p q : ℕ} (hp : 0 < p) (hpq : p < q) :
    primonEnergy p < primonEnergy q := by
  unfold primonEnergy
  apply Real.log_lt_log (Nat.cast_pos.mpr hp)
  exact Nat.cast_lt.mpr hpq

/-- Distinct primes carry distinct logarithmic primon energies. -/
theorem primonEnergy_ne_of_prime_ne {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hpq : p ≠ q) :
    primonEnergy p ≠ primonEnergy q := by
  rcases lt_or_gt_of_ne hpq with hlt | hgt
  · exact ne_of_lt (primonEnergy_strictMono hp.pos hlt)
  · exact ne_of_gt (primonEnergy_strictMono hq.pos hgt)

/-- Effective `2 × 2` complex-Hermitian GUE pair Hamiltonian on two primon levels `(p, q)`. -/
noncomputable def primonPairHamiltonian (p q : ℕ) (b d : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Hermitian2x2 (primonEnergy p) b d (primonEnergy q)

/-- The `2 × 2` primon-pair GUE Hamiltonian is complex Hermitian. -/
theorem primonPairHamiltonian_isHermitian (p q : ℕ) (b d : ℝ) :
    (primonPairHamiltonian p q b d).IsHermitian :=
  hermitian2x2_isHermitian (primonEnergy p) b d (primonEnergy q)

/-- Nonnegativity of the primon-pair GUE squared spectral gap. -/
theorem primonPair_gapSq_nonneg (p q : ℕ) (b d : ℝ) :
    0 ≤ gueGapSq (primonEnergy p) b d (primonEnergy q) :=
  gueGapSq_nonneg (primonEnergy p) b d (primonEnergy q)

/-- Exact Vandermonde GUE level-repulsion identity for a `2 × 2` primon-pair block. -/
theorem primonPair_vandermonde_repulsion (p q : ℕ) (b d : ℝ) :
    (gueEigPlus (primonEnergy p) b d (primonEnergy q) -
        gueEigMinus (primonEnergy p) b d (primonEnergy q)) ^ 2 =
      (primonEnergy p - primonEnergy q) ^ 2 + 4 * (b ^ 2 + d ^ 2) :=
  gue_vandermonde_repulsion (primonEnergy p) b d (primonEnergy q)

/-- Codimension-3 level crossing characterization for the `2 × 2` primon-pair GUE Hamiltonian. -/
theorem primonPair_level_crossing_codim3 (p q : ℕ) (b d : ℝ) :
    gueEigPlus (primonEnergy p) b d (primonEnergy q) =
        gueEigMinus (primonEnergy p) b d (primonEnergy q) ↔
      primonEnergy p = primonEnergy q ∧ b = 0 ∧ d = 0 := by
  rw [← sub_eq_zero]
  rw [← sq_eq_zero_iff (a := gueEigPlus (primonEnergy p) b d (primonEnergy q) -
    gueEigMinus (primonEnergy p) b d (primonEnergy q))]
  have hvan := primonPair_vandermonde_repulsion p q b d
  have hgap : (gueEigPlus (primonEnergy p) b d (primonEnergy q) -
        gueEigMinus (primonEnergy p) b d (primonEnergy q)) ^ 2 =
      gueGapSq (primonEnergy p) b d (primonEnergy q) := by
    rw [hvan]
    rfl
  rw [hgap]
  exact gue_level_crossing_codim3 (primonEnergy p) b d (primonEnergy q)

/-- Distinct primes produce a strictly positive GUE spectral gap regardless of coupling `(b, d)`. -/
theorem primonPair_distinct_primes_strict_repulsion {p q : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q) (b d : ℝ) :
    0 < (gueEigPlus (primonEnergy p) b d (primonEnergy q) -
          gueEigMinus (primonEnergy p) b d (primonEnergy q)) ^ 2 ∧
      gueEigPlus (primonEnergy p) b d (primonEnergy q) ≠
        gueEigMinus (primonEnergy p) b d (primonEnergy q) := by
  have hne : primonEnergy p ≠ primonEnergy q := primonEnergy_ne_of_prime_ne hp hq hpq
  have hpos :
      0 < (gueEigPlus (primonEnergy p) b d (primonEnergy q) -
            gueEigMinus (primonEnergy p) b d (primonEnergy q)) ^ 2 := by
    rw [primonPair_vandermonde_repulsion]
    have hdiff : 0 < (primonEnergy p - primonEnergy q) ^ 2 :=
      sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    nlinarith [sq_nonneg b, sq_nonneg d]
  refine ⟨hpos, ?_⟩
  intro heq
  rw [heq, sub_self, sq] at hpos
  linarith

end PrimonPairGUE

end InfoGeometry.Canonical.PrimonGasGUE
