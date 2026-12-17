module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Star.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Relativistic Equivariant Dirac–Walecka Chiral FMD Algebra

Authors: InfoGeometry Engine Contributors

Formalizes the algebraic and operator-lifted backbone for relativistic Dirac–Walecka nuclear
matter paired with circular-polarized chiral lightcone algebras and Zorn scalar/vector splits:

1. **Circular-Polarized Chiral Lightcone Algebra (`CircularLightconeAlgebra`)**:
   - Peirce lightcone idempotents `pUp`, `pDown` and nilpotent circular raising/lowering matrices
     `sigPlus`, `sigMinus` (`sigPlus^2 = 0`, `sigMinus^2 = 0`, `sigPlus * sigMinus = pUp`).
   - Exact Pauli lightcone determinant `det (pauliLightcone pPlus pMinus pPerp) = pPlus * pMinus - |pPerp|²`.
2. **Operator-Lifted Weyl ↔ Dirac Walecka Intertwiner (`WeylDiracWalecka`)**:
   - Over an arbitrary associative ring `[Ring A]`, establishes the exact algebraic equivalence
     between the chiral Weyl Hamiltonian `weylWalecka M S V sp` and the Dirac–Walecka Hamiltonian
     `diracWalecka M S V sp` via `weylToDiracUnscaled = !![1, 1; 1, -1]`, plus the exact unitary
     `1 / √2` intertwiner over `ℂ`.
3. **Walecka Lower-Component Schur Elimination & Effective-Mass Denominator (`WaleckaSchur`)**:
   - Exact denominator decomposition `E + M + S - V = (E - (M + S + V)) + 2 * (M + S)` showing how
     the scalar potential `S < 0` and vector potential `V > 0` cancel in `V + S` while shrinking
     the effective-mass denominator `2 * M^* = 2 * (M + S)` that drives nuclear spin–orbit splitting.
   - Exact operator-valued Schur complement reducing the coupled Dirac equation to the positive-energy
     upper-component equation.
4. **Zorn Diagonal Potential Lift (`ZornPotentialLift`)**:
   - `zornPotentialDiag S V = !![V + S, 0; 0, V - S]` separating the symmetric vector trace `2 * V`
     from the Krein-alternating scalar mass trace `2 * S`.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Physics.DiracWaleckaChiralFMD

open scoped Matrix

/-! ## Section 1: Circular-Polarized Chiral Lightcone Algebra -/

section CircularLightconeAlgebra

/-- Lightcone `p⁺` Peirce projector `!![1, 0; 0, 0]`. -/
def pUp : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]

/-- Lightcone `p⁻` Peirce projector `!![0, 0; 0, 1]`. -/
def pDown : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 0, 1]

/-- Right-circular null polarization generator `σ₊ = !![0, 1; 0, 0]`. -/
def sigPlus : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]

/-- Left-circular null polarization generator `σ₋ = !![0, 0; 1, 0]`. -/
def sigMinus : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]

/-- Circular-polarized soldered Pauli momentum matrix `p⁺ pUp + p⁻ pDown + p⊥ σ₊ + p̄⊥ σ₋`. -/
def pauliLightcone (pPlus pMinus : ℝ) (pPerp : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (pPlus : ℂ) • pUp + (pMinus : ℂ) • pDown + pPerp • sigPlus + star pPerp • sigMinus

@[simp] theorem pUp_add_pDown : pUp + pDown = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pUp, pDown]

@[simp] theorem sigPlus_sq : sigPlus * sigPlus = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sigPlus, Matrix.mul_apply, Fin.sum_univ_two]

@[simp] theorem sigMinus_sq : sigMinus * sigMinus = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sigMinus, Matrix.mul_apply, Fin.sum_univ_two]

@[simp] theorem sigPlus_mul_sigMinus : sigPlus * sigMinus = pUp := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sigPlus, sigMinus, pUp, Matrix.mul_apply, Fin.sum_univ_two]

@[simp] theorem sigMinus_mul_sigPlus : sigMinus * sigPlus = pDown := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sigPlus, sigMinus, pDown, Matrix.mul_apply, Fin.sum_univ_two]

theorem pauliLightcone_entries (pPlus pMinus : ℝ) (pPerp : ℂ) :
    pauliLightcone pPlus pMinus pPerp = !![(pPlus : ℂ), pPerp; star pPerp, (pMinus : ℂ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliLightcone, pUp, pDown, sigPlus, sigMinus]

theorem pauliLightcone_hermitian (pPlus pMinus : ℝ) (pPerp : ℂ) :
    (pauliLightcone pPlus pMinus pPerp)ᴴ = pauliLightcone pPlus pMinus pPerp := by
  rw [pauliLightcone_entries]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply, Complex.conj_ofReal]

/-- Exact Lorentz-invariant quadratic form `det (P) = p⁺ p⁻ - |p⊥|²`. -/
theorem det_pauliLightcone (pPlus pMinus : ℝ) (pPerp : ℂ) :
    (pauliLightcone pPlus pMinus pPerp).det =
      (pPlus : ℂ) * (pMinus : ℂ) - (Complex.normSq pPerp : ℂ) := by
  rw [pauliLightcone_entries, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  have hmul : pPerp * star pPerp = (Complex.normSq pPerp : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj]
  rw [hmul]

end CircularLightconeAlgebra

/-! ## Section 2: Operator-Lifted Weyl ↔ Dirac Walecka Intertwiner -/

section WeylDiracWalecka

/-- Dirac-basis operator-lifted Walecka Hamiltonian block:
`!![M + S + V, sp; sp, -(M + S) + V]`. -/
def diracWalecka {A : Type*} [Ring A] (M S V sp : A) : Matrix (Fin 2) (Fin 2) A :=
  !![M + S + V, sp; sp, -(M + S) + V]

/-- Chiral Weyl-basis operator-lifted Walecka Hamiltonian block:
`!![V + sp, M + S; M + S, V - sp]`, where mass `M + S` is purely off-diagonal cross-sheet. -/
def weylWalecka {A : Type*} [Ring A] (M S V sp : A) : Matrix (Fin 2) (Fin 2) A :=
  !![V + sp, M + S; M + S, V - sp]

/-- Unscaled Hadamard intertwiner `U_0 = !![1, 1; 1, -1]` valid over any ring `[Ring A]`. -/
def weylToDiracUnscaled {A : Type*} [Ring A] : Matrix (Fin 2) (Fin 2) A :=
  !![1, 1; 1, -1]

theorem weylToDiracUnscaled_sq {A : Type*} [Ring A] :
    (weylToDiracUnscaled : Matrix (Fin 2) (Fin 2) A) * weylToDiracUnscaled =
      !![(2 : A), 0; 0, (2 : A)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [weylToDiracUnscaled, Matrix.mul_apply, Fin.sum_univ_two, one_add_one_eq_two]

/-- Exact ring-level Weyl ↔ Dirac intertwiner identity without division or `√2`:
`U_0 * weylWalecka M S V sp * U_0 = (2 : ℤ) • diracWalecka M S V sp`. -/
theorem weylToDiracUnscaled_conj_weylWalecka {A : Type*} [Ring A] (M S V sp : A) :
    weylToDiracUnscaled * weylWalecka M S V sp * weylToDiracUnscaled =
      !![2 * (M + S + V), 2 * sp; 2 * sp, 2 * (-(M + S) + V)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [weylToDiracUnscaled, weylWalecka, Matrix.mul_apply, Fin.sum_univ_two] <;>
    · simp only [two_mul]; noncomm_ring

/-- Unitary complex Weyl ↔ Dirac intertwiner `U = (1 / √2) • !![1, 1; 1, -1]`. -/
def weylToDiracUnitary : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.sqrt 2 : ℂ)⁻¹) • !![(1 : ℂ), 1; 1, -1]

theorem weylToDiracUnitary_sq : weylToDiracUnitary * weylToDiracUnitary = 1 := by
  have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hinv : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (2 : ℂ)⁻¹ := by
    rw [inv_pow, hsq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [weylToDiracUnitary, Matrix.mul_apply, Fin.sum_univ_two] <;>
    · ring_nf; simp only [hinv]; field_simp

/-- Exact unitary equivalence `U * weylWalecka M S V sp * U = diracWalecka M S V sp` over `ℂ`. -/
theorem weylToDiracUnitary_conj_weylWalecka (M S V sp : ℂ) :
    weylToDiracUnitary * weylWalecka M S V sp * weylToDiracUnitary =
      diracWalecka M S V sp := by
  have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hinv : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (2 : ℂ)⁻¹ := by
    rw [inv_pow, hsq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [weylToDiracUnitary, weylWalecka, diracWalecka, Matrix.mul_apply, Fin.sum_univ_two] <;>
    · ring_nf; simp only [hinv]; field_simp

end WeylDiracWalecka

/-! ## Section 3: Exact Walecka Lower-Component Schur Elimination -/

section WaleckaSchur

/-- Exact Walecka denominator identity: around the non-relativistic threshold `E ≈ M + S + V`,
`E + M + S - V = (E - (M + S + V)) + 2 * (M + S)` shrinks to `2 * M^*` with `M^* = M + S`,
driving the large nuclear spin–orbit enhancement. -/
theorem walecka_lower_denom_identity {A : Type*} [Ring A] (E M S V : A) :
    E + M + S - V = (E - (M + S + V)) + (2 * (M + S)) := by
  noncomm_ring

/-- Operator-valued lower-component elimination and Schur-complement upper equation over an
arbitrary noncommutative ring `[Ring A]`: if `(M + S + V) * u + sp * l = E * u`,
`sp * u + (-(M + S) + V) * l = E * l`, and `Dinv` is a left inverse of `E + M + S - V`, then
`l = Dinv * (sp * u)` and `(M + S + V - E) * u + sp * (Dinv * (sp * u)) = 0`. -/
theorem walecka_schur_upper {A : Type*} [Ring A] {E M S V sp u l Dinv : A}
    (hup : (M + S + V) * u + sp * l = E * u)
    (hlo : sp * u + (-(M + S) + V) * l = E * l)
    (hinv : Dinv * (E + M + S - V) = 1) :
    l = Dinv * (sp * u) ∧
    (M + S + V - E) * u + sp * (Dinv * (sp * u)) = 0 := by
  have hsp : (E + M + S - V) * l = sp * u := by
    calc
      (E + M + S - V) * l = E * l - (-(M + S) + V) * l := by noncomm_ring
      _ = (sp * u + (-(M + S) + V) * l) - (-(M + S) + V) * l := by rw [← hlo]
      _ = sp * u := by noncomm_ring
  have hl : l = Dinv * (sp * u) := by
    calc
      l = 1 * l := (one_mul l).symm
      _ = (Dinv * (E + M + S - V)) * l := by rw [hinv]
      _ = Dinv * ((E + M + S - V) * l) := mul_assoc _ _ _
      _ = Dinv * (sp * u) := by rw [hsp]
  refine ⟨hl, ?_⟩
  calc
    (M + S + V - E) * u + sp * (Dinv * (sp * u))
        = (M + S + V) * u + sp * l - E * u := by rw [← hl]; noncomm_ring
    _ = E * u - E * u := by rw [hup]
    _ = 0 := sub_self (E * u)

end WaleckaSchur

/-! ## Section 4: Zorn Diagonal Potential Lift `(V + S, V - S)` -/

section ZornPotentialLift

/-- Diagonal Zorn-operator lift packaging the binding combination `V + S` and the spin–orbit
gradient combination `V - S`. -/
def zornPotentialDiag {A : Type*} [Ring A] (S V : A) : Matrix (Fin 2) (Fin 2) A :=
  !![V + S, 0; 0, V - S]

/-- Symmetric trace recovers the pure vector potential `2 * V`. -/
theorem zornPotential_trace_vector {A : Type*} [Ring A] (S V : A) :
    zornPotentialDiag S V 0 0 + zornPotentialDiag S V 1 1 = 2 * V := by
  simp [zornPotentialDiag]
  noncomm_ring

/-- Krein-alternating trace recovers the pure scalar mass shift `2 * S`. -/
theorem zornPotential_krein_scalar {A : Type*} [Ring A] (S V : A) :
    zornPotentialDiag S V 0 0 - zornPotentialDiag S V 1 1 = 2 * S := by
  simp [zornPotentialDiag]
  noncomm_ring

end ZornPotentialLift

end InfoGeometry.Physics.DiracWaleckaChiralFMD
