/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Clifford.DiracCl13KreinCayleyCPT
import InfoGeometry.Synthesis.HadronicRHBZornCategoricalAlignment
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# C1 -> C2: Associative Dirac-Walecka Mean-Field Carrier and Bilinears

Layer C2 effective relativistic mean-field (RMF) Dirac-Walecka potential carrier
built strictly on top of the associative `Cl(1,3)` Dirac-Krein carrier (`DiracMatrix`)
from Layer C1 (`DiracCl13KreinCayleyCPT`):

1. `DiracWaleckaPotential` with bare mass `M`, Lorentz-scalar potential `S`,
   timelike vector potential `V⁰`, and spatial vector current potential `V_vec`,
   with effective Dirac mass `effectiveMass p = M + S`.
2. Hermitian Dirac velocity matrices `alphaMatrix i = γ⁰ γ^{i+1}` (`α^i* = α^i`,
   `(α^i)² = 1`, `{α^i, α^j} = 2 δ^{ij} 1`) and the single-particle Dirac-Walecka
   Hamiltonian `waleckaHamiltonian p k`, proved Hermitian (`H_DW† = H_DW`).
3. Covariant mass/vector potential `covariantWaleckaPotential p`, proved `γ⁰`-Krein
   self-adjoint (`(covariantWaleckaPotential p)^# = covariantWaleckaPotential p`),
   satisfying the unconditional identity
   `gamma0 * covariantWaleckaPotential p = waleckaHamiltonian p 0`
   for all `p.vectorSpace`, and reducing to `HadronicRHBZornCategoricalAlignment.hadronicDiracOperator`
   when `p.vectorSpace = 0`.
4. Real-valued Dirac-conjugate bilinears (`scalarDensity`, `vectorDensity ≥ 0`,
   `spatialCurrent`) and exact expectation pairing `waleckaHamiltonian_expectation`.
5. Explicit `C1 -> C2` boundary record `RMFCouplingBoundarySpec` confirming the
   associative `Cl(1,3)` carrier while making no claim of deriving RMF NL3 couplings
   or massive meson fields from `G₂(2)`.
-/

noncomputable section

namespace InfoGeometry.Nuclear.DiracWaleckaMeanFieldCarrier

open scoped Matrix
open InfoGeometry.Clifford.DiracPauliGamma
open InfoGeometry.Clifford.DiracCl13KreinCayleyCPT
open InfoGeometry.Twistor.CayleyMinkowskiCartanDomain
open InfoGeometry.Synthesis.HadronicRHBZornCategoricalAlignment

/-! ## Section 1: Typed Associative Dirac-Walecka Mean-Field Potential Carrier -/

/-- Effective relativistic mean-field (RMF) Dirac-Walecka potential datum:
    bare nucleon mass `M`, scalar mean-field potential `S`, timelike vector potential `V⁰`,
    and spatial vector potential `V_vec : Fin 3 → ℝ`. -/
structure DiracWaleckaPotential where
  bareMass : ℝ
  scalarPotential : ℝ
  vectorTime : ℝ
  vectorSpace : Fin 3 → ℝ

/-- Constructive non-degenerate nuclear RMF witness for `DiracWaleckaPotential`. -/
def sampleWaleckaPotential : DiracWaleckaPotential where
  bareMass := 939
  scalarPotential := -350
  vectorTime := 280
  vectorSpace := ![10, 20, 30]

instance : Inhabited DiracWaleckaPotential :=
  ⟨sampleWaleckaPotential⟩

/-- Effective nucleon mass `M* = M + S`. -/
def DiracWaleckaPotential.effectiveMass (p : DiracWaleckaPotential) : ℝ :=
  p.bareMass + p.scalarPotential

/-- Alias for `DiracWaleckaPotential.effectiveMass`. -/
abbrev effectiveMass (p : DiracWaleckaPotential) : ℝ :=
  p.effectiveMass

/-- Dirac velocity matrix `α^i = γ⁰ γ^{i+1}` for spatial index `i : Fin 3`. -/
def alphaMatrix (i : Fin 3) : DiracMatrix :=
  gamma0 * gamma i.succ

private theorem gamma_succ_star (i : Fin 3) : star (gamma i.succ) = -gamma i.succ := by
  fin_cases i
  · exact star_gamma1
  · exact star_gamma2
  · exact star_gamma3

private theorem gamma_succ_mul_self (i : Fin 3) : gamma i.succ * gamma i.succ = -1 := by
  fin_cases i
  · exact gamma1_mul_self
  · exact gamma2_mul_self
  · exact gamma3_mul_self

private theorem gamma_succ_anticomm_gamma0 (i : Fin 3) :
    gamma i.succ * gamma0 = -(gamma0 * gamma i.succ) := by
  have h := gamma_anticomm 0 i.succ
  have hne : (0 : Fin 4) ≠ i.succ := Fin.succ_ne_zero i |>.symm
  simp [eta, hne, gamma] at h
  exact eq_neg_of_add_eq_zero_right h

/-- `α^i` is Hermitian: `(α^i)† = α^i`. -/
@[simp] theorem star_alphaMatrix (i : Fin 3) :
    star (alphaMatrix i) = alphaMatrix i := by
  unfold alphaMatrix
  rw [star_mul, star_gamma0, gamma_succ_star, neg_mul, gamma_succ_anticomm_gamma0, neg_neg]

/-- `(α^i)² = 1` for every spatial index `i : Fin 3`. -/
theorem alphaMatrix_sq (i : Fin 3) :
    alphaMatrix i * alphaMatrix i = 1 := by
  unfold alphaMatrix
  calc (gamma0 * gamma i.succ) * (gamma0 * gamma i.succ)
      = gamma0 * (gamma i.succ * gamma0) * gamma i.succ := by simp only [mul_assoc]
    _ = gamma0 * (-(gamma0 * gamma i.succ)) * gamma i.succ := by rw [gamma_succ_anticomm_gamma0]
    _ = -((gamma0 * gamma0) * (gamma i.succ * gamma i.succ)) := by
          simp only [mul_neg, neg_mul, mul_assoc]
    _ = -(1 * (-1)) := by rw [gamma0_mul_self, gamma_succ_mul_self]
    _ = 1 := by simp

/-- Distinct velocity matrices anticommute: `{α^i, α^j} = 0` for `i ≠ j`. -/
theorem alphaMatrix_anticomm {i j : Fin 3} (hne : i ≠ j) :
    alphaMatrix i * alphaMatrix j + alphaMatrix j * alphaMatrix i = 0 := by
  have hne' : i.succ ≠ j.succ := fun h => hne (Fin.succ_injective _ h)
  have hanti : gamma i.succ * gamma j.succ + gamma j.succ * gamma i.succ = 0 := by
    have h := gamma_anticomm i.succ j.succ
    simpa [eta, hne'] using h
  have hmul (a b : Fin 3) :
      alphaMatrix a * alphaMatrix b = -(gamma a.succ * gamma b.succ) := by
    unfold alphaMatrix
    calc (gamma0 * gamma a.succ) * (gamma0 * gamma b.succ)
        = gamma0 * (gamma a.succ * gamma0) * gamma b.succ := by simp only [mul_assoc]
      _ = gamma0 * (-(gamma0 * gamma a.succ)) * gamma b.succ := by rw [gamma_succ_anticomm_gamma0]
      _ = -((gamma0 * gamma0) * (gamma a.succ * gamma b.succ)) := by
            simp only [mul_neg, neg_mul, mul_assoc]
      _ = -(gamma a.succ * gamma b.succ) := by rw [gamma0_mul_self, one_mul]
  rw [hmul i j, hmul j i, ← neg_add, hanti, neg_zero]

/-- Full anticommutation relation `{α^i, α^j} = 2 δ^{ij} 1`. -/
theorem alphaMatrix_anticomm_kron (i j : Fin 3) :
    alphaMatrix i * alphaMatrix j + alphaMatrix j * alphaMatrix i =
      (if i = j then (2 : ℂ) else 0) • (1 : DiracMatrix) := by
  by_cases h : i = j
  · subst h
    simp only [↓reduceIte]
    rw [alphaMatrix_sq, ← two_smul ℂ (1 : DiracMatrix)]
  · simp only [h, ↓reduceIte, zero_smul]
    exact alphaMatrix_anticomm h

/-- Single-particle Dirac-Walecka Hamiltonian at spatial momentum `k : Fin 3 → ℝ`:
    `H_DW(k) = ∑ᵢ kᵢ α^i + M* γ⁰ + V⁰ 1 - ∑ᵢ V_vec,i α^i`. -/
def waleckaHamiltonian (p : DiracWaleckaPotential) (k : Fin 3 → ℝ) : DiracMatrix :=
  (∑ i : Fin 3, (k i : ℂ) • alphaMatrix i) +
    (p.effectiveMass : ℂ) • gamma0 +
    (p.vectorTime : ℂ) • (1 : DiracMatrix) -
    (∑ i : Fin 3, (p.vectorSpace i : ℂ) • alphaMatrix i)

/-- The Dirac-Walecka Hamiltonian is Hermitian: `H_DW(k)† = H_DW(k)`. -/
theorem waleckaHamiltonian_hermitian (p : DiracWaleckaPotential) (k : Fin 3 → ℝ) :
    star (waleckaHamiltonian p k) = waleckaHamiltonian p k := by
  unfold waleckaHamiltonian
  simp only [star_sub, star_add, star_sum, star_smul, Complex.star_def,
    Complex.conj_ofReal, star_alphaMatrix, star_gamma0, star_one]

/-- Covariant mass/vector operator `M* 1 + V⁰ γ⁰ - ∑ᵢ V_vec,i γ^{i+1}`. -/
def covariantWaleckaPotential (p : DiracWaleckaPotential) : DiracMatrix :=
  (p.effectiveMass : ℂ) • (1 : DiracMatrix) +
    (p.vectorTime : ℂ) • gamma0 -
    (∑ i : Fin 3, (p.vectorSpace i : ℂ) • gamma i.succ)

/-- Helper: `diracAdjoint gamma0` distributes over finite sums. -/
private theorem diracAdjoint_sum {ι : Type*} (s : Finset ι) (f : ι → DiracMatrix) :
    diracAdjoint gamma0 (∑ i ∈ s, f i) = ∑ i ∈ s, diracAdjoint gamma0 (f i) := by
  unfold diracAdjoint
  simp only [star_sum, Finset.mul_sum, Finset.sum_mul]

/-- The covariant Dirac-Walecka potential is `γ⁰`-Krein self-adjoint:
    `(M* 1 + V⁰ γ⁰ - ∑ᵢ V_vec,i γ^{i+1})^# = M* 1 + V⁰ γ⁰ - ∑ᵢ V_vec,i γ^{i+1}`. -/
theorem covariantWaleckaPotential_diracAdjoint (p : DiracWaleckaPotential) :
    diracAdjoint gamma0 (covariantWaleckaPotential p) = covariantWaleckaPotential p := by
  unfold covariantWaleckaPotential
  rw [diracAdjoint_sub, diracAdjoint_add, diracAdjoint_smul, diracAdjoint_smul,
    diracAdjoint_sum, diracAdjoint_one]
  have h0 : diracAdjoint gamma0 gamma0 = gamma0 := by
    simpa [gamma] using diracAdjoint_gamma 0
  rw [h0]
  simp only [diracAdjoint_smul, diracAdjoint_gamma, Complex.star_def, Complex.conj_ofReal]

/-- Unconditional Hamiltonian correspondence at zero kinetic momentum:
    `γ⁰ * covariantWaleckaPotential p = waleckaHamiltonian p 0` for all `p.vectorSpace`. -/
theorem gamma0_mul_covariantWaleckaPotential (p : DiracWaleckaPotential) :
    gamma0 * covariantWaleckaPotential p = waleckaHamiltonian p 0 := by
  unfold covariantWaleckaPotential waleckaHamiltonian
  rw [mul_sub, mul_add, mul_smul_comm, mul_one, mul_smul_comm, gamma0_mul_self,
    Finset.mul_sum]
  simp only [mul_smul_comm, Pi.zero_apply, Complex.ofReal_zero, zero_smul,
    Finset.sum_const_zero, zero_add]
  rfl

/-- Canonical embedding of the scalar/timelike-vector part of `DiracWaleckaPotential`
    into `HadronicRHBZornCategoricalAlignment.HadronicMeanFieldDatum DiracMatrix`. -/
def toHadronicMeanFieldDatum (p : DiracWaleckaPotential) :
    HadronicMeanFieldDatum DiracMatrix where
  γ₀ := gamma0
  γ₀_sq := gamma0_mul_self
  γ₀_sa := star_gamma0
  S_r := (p.effectiveMass : ℂ) • (1 : DiracMatrix)
  V_0 := (p.vectorTime : ℂ) • (1 : DiracMatrix)
  S_r_sa := by simp
  V_0_sa := by simp
  S_r_comm_γ₀ := by simp
  V_0_comm_γ₀ := by simp

/-- Exact compatibility with `HadronicRHBZornCategoricalAlignment.hadronicDiracOperator`:
    when `p.vectorSpace = 0`, `waleckaHamiltonian p 0` equals `hadronicDiracOperator`. -/
theorem waleckaHamiltonian_zero_eq_hadronicDiracOperator
    (p : DiracWaleckaPotential) (hV : p.vectorSpace = 0) :
    waleckaHamiltonian p 0 = hadronicDiracOperator (toHadronicMeanFieldDatum p) := by
  unfold waleckaHamiltonian hadronicDiracOperator toHadronicMeanFieldDatum
  simp only [hV, Pi.zero_apply, Complex.ofReal_zero, zero_smul, Finset.sum_const_zero,
    zero_add, sub_zero, mul_smul_comm, mul_one]

/-- Equivalent covariant compatibility when `p.vectorSpace = 0`. -/
theorem gamma0_mul_covariantWaleckaPotential_eq_hadronicDiracOperator
    (p : DiracWaleckaPotential) (hV : p.vectorSpace = 0) :
    gamma0 * covariantWaleckaPotential p = hadronicDiracOperator (toHadronicMeanFieldDatum p) := by
  rw [gamma0_mul_covariantWaleckaPotential, waleckaHamiltonian_zero_eq_hadronicDiracOperator p hV]

/-! ## Section 2: Dirac-Conjugate Bilinears & RMF Expectation Value -/

theorem dotProduct_star_mulVec_eq_spinorExpectation (A : DiracMatrix) (ψ : DiracSpinor) :
    star ψ ⬝ᵥ (A *ᵥ ψ) = spinorExpectation A ψ :=
  rfl

private theorem spinorExpectation_add (A B : DiracMatrix) (ψ : DiracSpinor) :
    spinorExpectation (A + B) ψ = spinorExpectation A ψ + spinorExpectation B ψ := by
  unfold spinorExpectation
  simp only [Matrix.add_mulVec, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private theorem spinorExpectation_sub (A B : DiracMatrix) (ψ : DiracSpinor) :
    spinorExpectation (A - B) ψ = spinorExpectation A ψ - spinorExpectation B ψ := by
  unfold spinorExpectation
  simp only [Matrix.sub_mulVec, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private theorem spinorExpectation_smul (c : ℂ) (A : DiracMatrix) (ψ : DiracSpinor) :
    spinorExpectation (c • A) ψ = c * spinorExpectation A ψ := by
  unfold spinorExpectation
  simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  ring

private theorem spinorExpectation_sum {ι : Type*} (s : Finset ι)
    (f : ι → DiracMatrix) (ψ : DiracSpinor) :
    spinorExpectation (∑ i ∈ s, f i) ψ = ∑ i ∈ s, spinorExpectation (f i) ψ := by
  unfold spinorExpectation
  simp only [Matrix.sum_mulVec, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

private theorem star_spinorExpectation (A : DiracMatrix) (ψ : DiracSpinor) :
    star (spinorExpectation A ψ) = spinorExpectation (star A) ψ := by
  unfold spinorExpectation
  simp only [Matrix.mulVec, dotProduct, star_sum, star_mul, star_star, Matrix.star_apply,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro j _
  refine Finset.sum_congr rfl ?_
  intro i _
  ring

private theorem spinorExpectation_im_eq_zero_of_hermitian {A : DiracMatrix}
    (hA : star A = A) (ψ : DiracSpinor) :
    (spinorExpectation A ψ).im = 0 := by
  have hstar : star (spinorExpectation A ψ) = spinorExpectation A ψ := by
    rw [star_spinorExpectation, hA]
  have him := congrArg Complex.im hstar
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

private theorem complex_coe_re_of_im_zero {z : ℂ} (hz : z.im = 0) :
    ((z.re : ℝ) : ℂ) = z :=
  Complex.ext rfl hz.symm

/-- Real-valued Dirac scalar density `ρ_s = ψ† γ⁰ ψ`. -/
def scalarDensity (ψ : DiracSpinor) : ℝ :=
  (scalarBilinear ψ).re

theorem scalarBilinear_im (ψ : DiracSpinor) :
    (scalarBilinear ψ).im = 0 :=
  spinorExpectation_im_eq_zero_of_hermitian star_gamma0 ψ

theorem scalarDensity_coe (ψ : DiracSpinor) :
    (scalarDensity ψ : ℂ) = scalarBilinear ψ :=
  complex_coe_re_of_im_zero (scalarBilinear_im ψ)

/-- Real-valued Dirac vector/baryon density `ρ_v = ψ† ψ`. -/
def vectorDensity (ψ : DiracSpinor) : ℝ :=
  (vectorBilinear 0 ψ).re

private theorem gamma0_mul_gamma_zero : gamma0 * gamma 0 = (1 : DiracMatrix) := by
  simpa [gamma] using gamma0_mul_self

theorem vectorBilinear_zero_eq_norm_sum (ψ : DiracSpinor) :
    vectorBilinear 0 ψ = spinorExpectation (1 : DiracMatrix) ψ := by
  unfold vectorBilinear
  rw [gamma0_mul_gamma_zero]

theorem vectorBilinear_zero_im (ψ : DiracSpinor) :
    (vectorBilinear 0 ψ).im = 0 := by
  rw [vectorBilinear_zero_eq_norm_sum]
  exact spinorExpectation_im_eq_zero_of_hermitian (by simp : star (1 : DiracMatrix) = 1) ψ

theorem vectorDensity_coe (ψ : DiracSpinor) :
    (vectorDensity ψ : ℂ) = vectorBilinear 0 ψ :=
  complex_coe_re_of_im_zero (vectorBilinear_zero_im ψ)

/-- Non-negativity of the baryon/vector density: `0 ≤ ψ† ψ`. -/
theorem vectorDensity_nonneg (ψ : DiracSpinor) :
    0 ≤ vectorDensity ψ := by
  unfold vectorDensity
  rw [vectorBilinear_zero_eq_norm_sum]
  unfold spinorExpectation
  simp only [Matrix.one_mulVec, Complex.re_sum]
  refine Finset.sum_nonneg ?_
  intro i _
  have hterm : (star (ψ i) * ψ i).re = (ψ i).re * (ψ i).re + (ψ i).im * (ψ i).im := by
    simp [Complex.mul_re]
  rw [hterm]
  exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

/-- Real-valued spatial Dirac current `j^i = ψ† α^i ψ = ψ† γ⁰ γ^{i+1} ψ`. -/
def spatialCurrent (ψ : DiracSpinor) (i : Fin 3) : ℝ :=
  (vectorBilinear i.succ ψ).re

theorem vectorBilinear_succ_eq_alpha (ψ : DiracSpinor) (i : Fin 3) :
    vectorBilinear i.succ ψ = spinorExpectation (alphaMatrix i) ψ :=
  rfl

theorem vectorBilinear_succ_im (ψ : DiracSpinor) (i : Fin 3) :
    (vectorBilinear i.succ ψ).im = 0 := by
  rw [vectorBilinear_succ_eq_alpha]
  exact spinorExpectation_im_eq_zero_of_hermitian (star_alphaMatrix i) ψ

theorem spatialCurrent_coe (ψ : DiracSpinor) (i : Fin 3) :
    (spatialCurrent ψ i : ℂ) = vectorBilinear i.succ ψ :=
  complex_coe_re_of_im_zero (vectorBilinear_succ_im ψ i)

/-- **Exact Dirac-Walecka Energy / Mean-Field Expectation Theorem**:
    `Re (ψ† H_DW(k) ψ) = ∑ᵢ kᵢ jⁱ + M* ρ_s + V⁰ ρ_v - ∑ᵢ V_vec,i jⁱ`. -/
theorem waleckaHamiltonian_expectation
    (p : DiracWaleckaPotential) (k : Fin 3 → ℝ) (ψ : DiracSpinor) :
    (star ψ ⬝ᵥ (waleckaHamiltonian p k *ᵥ ψ)).re =
      (∑ i : Fin 3, k i * spatialCurrent ψ i) +
        p.effectiveMass * scalarDensity ψ +
        p.vectorTime * vectorDensity ψ -
        ∑ i : Fin 3, p.vectorSpace i * spatialCurrent ψ i := by
  rw [dotProduct_star_mulVec_eq_spinorExpectation]
  unfold waleckaHamiltonian
  rw [spinorExpectation_sub, spinorExpectation_add, spinorExpectation_add,
    spinorExpectation_sum, spinorExpectation_sum]
  simp only [spinorExpectation_smul, Complex.sub_re, Complex.add_re, Complex.re_sum,
    Complex.re_ofReal_mul]
  have hρs : (spinorExpectation gamma0 ψ).re = scalarDensity ψ := rfl
  have hρv : (spinorExpectation (1 : DiracMatrix) ψ).re = vectorDensity ψ := by
    unfold vectorDensity
    rw [vectorBilinear_zero_eq_norm_sum]
  have hj (i : Fin 3) : (spinorExpectation (alphaMatrix i) ψ).re = spatialCurrent ψ i := rfl
  simp only [hρs, hρv, hj]

/-! ## Section 3: Explicit `C1 -> C2` Boundary & Non-Derivation Record -/

/-- Typed boundary specification separating the associative `Cl(1,3)` Dirac-Walecka
    carrier (Layer C1 -> C2) from `G₂(2)` / Zorn claims (Layer C0). -/
structure RMFCouplingBoundarySpec where
  usesAssociativeCl13Carrier : Prop
  claimsG2DerivationOfNL3Couplings : Prop := False
  identifiesMassiveMesonsWithG2Gauge : Prop := False

/-- Canonical `C1 -> C2` boundary specification for `DiracWaleckaPotential`. -/
def waleckaRMFBoundarySpec : RMFCouplingBoundarySpec where
  usesAssociativeCl13Carrier :=
    (∃ A B : DiracMatrix, A * B ≠ B * A) ∧
      ∀ (p : DiracWaleckaPotential) (k : Fin 3 → ℝ),
        star (waleckaHamiltonian p k) = waleckaHamiltonian p k ∧
          diracAdjoint gamma0 (covariantWaleckaPotential p) = covariantWaleckaPotential p
  claimsG2DerivationOfNL3Couplings := False
  identifiesMassiveMesonsWithG2Gauge := False

instance : Inhabited RMFCouplingBoundarySpec :=
  ⟨waleckaRMFBoundarySpec⟩

/-- No derivation of NL3 (or phenomenological RMF) couplings from `G₂(2)` is claimed. -/
theorem walecka_no_NL3_from_G2_claimed :
    ¬ waleckaRMFBoundarySpec.claimsG2DerivationOfNL3Couplings :=
  id

/-- Massive effective meson potentials `(S, V⁰, V_vec)` are not identified with `G₂(2)` gauge fields. -/
theorem walecka_no_G2_gauge_identification :
    ¬ waleckaRMFBoundarySpec.identifiesMassiveMesonsWithG2Gauge :=
  id

/-- The Dirac-Walecka carrier operates genuinely inside the associative non-commutative
    `Cl(1,3)` Dirac matrix algebra. -/
theorem walecka_carrier_associative :
    waleckaRMFBoundarySpec.usesAssociativeCl13Carrier := by
  refine ⟨diracMatrix_noncommutative, fun p k => ?_⟩
  exact ⟨waleckaHamiltonian_hermitian p k, covariantWaleckaPotential_diracAdjoint p⟩

/-! ## Section 4: OpenGauss T16 Non-Commutativity Witnesses -/

/-- Explicit non-commutativity witness among the Dirac velocity matrices `α^i`. -/
theorem alphaMatrix_noncommutative :
    ∃ i j : Fin 3, alphaMatrix i * alphaMatrix j ≠ alphaMatrix j * alphaMatrix i := by
  refine ⟨0, 1, ?_⟩
  intro h
  have hanti : alphaMatrix 0 * alphaMatrix 1 + alphaMatrix 1 * alphaMatrix 0 = 0 :=
    alphaMatrix_anticomm (by decide : (0 : Fin 3) ≠ 1)
  have hdouble : (2 : ℂ) • (alphaMatrix 0 * alphaMatrix 1) = 0 := by
    calc (2 : ℂ) • (alphaMatrix 0 * alphaMatrix 1)
        = alphaMatrix 0 * alphaMatrix 1 + alphaMatrix 0 * alphaMatrix 1 := two_smul ℂ _
      _ = alphaMatrix 0 * alphaMatrix 1 + alphaMatrix 1 * alphaMatrix 0 := by rw [h]
      _ = 0 := hanti
  have hprod_zero : alphaMatrix 0 * alphaMatrix 1 = 0 := by
    have h2ne : (2 : ℂ) ≠ 0 := by norm_num
    exact (smul_eq_zero.mp hdouble).resolve_left h2ne
  have hsq : (alphaMatrix 0 * alphaMatrix 1) * (alphaMatrix 1 * alphaMatrix 0) = 1 := by
    calc (alphaMatrix 0 * alphaMatrix 1) * (alphaMatrix 1 * alphaMatrix 0)
        = alphaMatrix 0 * (alphaMatrix 1 * alphaMatrix 1) * alphaMatrix 0 := by
            simp only [mul_assoc]
      _ = alphaMatrix 0 * 1 * alphaMatrix 0 := by rw [alphaMatrix_sq]
      _ = alphaMatrix 0 * alphaMatrix 0 := by rw [mul_one]
      _ = 1 := alphaMatrix_sq 0
  rw [hprod_zero, zero_mul] at hsq
  have h01 := congrArg (fun M : DiracMatrix => M 0 0) hsq
  simp at h01

/-- Explicit non-commutativity witness on `DiracMatrix := Matrix (Fin 4) (Fin 4) ℂ`. -/
theorem walecka_diracMatrix_noncommutative :
    ∃ A B : DiracMatrix, A * B ≠ B * A := by
  rcases alphaMatrix_noncommutative with ⟨i, j, hij⟩
  exact ⟨alphaMatrix i, alphaMatrix j, hij⟩

end InfoGeometry.Nuclear.DiracWaleckaMeanFieldCarrier
