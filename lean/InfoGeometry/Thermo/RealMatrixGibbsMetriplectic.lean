/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Thermo.RealMatrixGibbsOnsagerEntropy
import InfoGeometry.Physics.MatrixTraceBimodulePairingNative
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

/-! # Real Gibbs commutator and Onsager balances

The state is the existing full real matrix Gibbs density, and its entropy is
the existing CFC entropy. The reversible direction is an actual inner
derivation. The dissipative direction uses the already constructed
noncommutative Gibbs Onsager operator.

A skew-adjoint reversible generator and a self-adjoint commutator frame give
a self-adjoint, traceless tangent. Cyclic trace and same-state CFC commutation
remove the reversible contribution to the actual entropy derivative. When
the generator and frame commute with a specified self-adjoint Hamiltonian,
the actual Hamiltonian expectation has zero derivative. Helmholtz free energy
is then nonincreasing at every nonnegative fixed thermal energy scale.

The trajectory hypotheses below are derivative equations for the constructed
density. No entropy rate, conservation law, or positivity of a mobility is
supplied as a structure field. Existence of these trajectories, preservation
of positivity for an independently integrated vector field, and convergence
to a unique equilibrium remain separate questions.
-/

noncomputable section

namespace InfoGeometry.Thermo.RealMatrixGibbs

open scoped BigOperators Matrix MatrixOrder Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

local notation "Mat" => Matrix n n ℝ

local instance : NormedAlgebra ℚ Mat := NormedAlgebra.restrictScalars ℚ ℝ Mat

/-! ## Cyclic trace and the same-state surprisal -/

/-- The existing cyclic trace identity, evaluated on the native continuous
inner derivation. No adjoint or commutation hypothesis is needed. -/
theorem trace_mul_matrixCommutatorCLM (A Ω B : Mat) :
    Matrix.trace (A * matrixCommutatorCLM Ω B) =
      Matrix.trace (matrixCommutatorCLM A Ω * B) := by
  simpa only [matrixCommutatorCLM_apply] using
    InfoGeometry.Physics.matrix_trace_inner_derivation_cyclic A Ω B

/-- A conserved observable commutes with the generator; the evolving state
need not commute with either one. -/
theorem trace_mul_matrixCommutatorCLM_eq_zero_of_commute_generator
    (A Ω B : Mat) (hAΩ : Commute A Ω) :
    Matrix.trace (A * matrixCommutatorCLM Ω B) = 0 := by
  rw [trace_mul_matrixCommutatorCLM, matrixCommutatorCLM_apply,
    hAΩ.eq, sub_self, zero_mul, Matrix.trace_zero]

/-- A functional-calculus observable of the state pairs to zero with every
orbit direction, even when that direction is nonzero. -/
theorem trace_mul_matrixCommutatorCLM_eq_zero_of_commute_state
    (A Ω B : Mat) (hAB : Commute A B) :
    Matrix.trace (A * matrixCommutatorCLM Ω B) = 0 := by
  have hneg : matrixCommutatorCLM Ω B = -matrixCommutatorCLM B Ω := by
    simp only [matrixCommutatorCLM_apply]
    abel
  rw [hneg, mul_neg, Matrix.trace_neg,
    trace_mul_matrixCommutatorCLM_eq_zero_of_commute_generator A B Ω hAB,
    neg_zero]

/-- The native CFC logarithm commutes with the state from which it is
constructed. This is a same-state identity on the full real algebra. -/
theorem surprisal_commutes_density (K : Mat) :
    Commute (surprisal K) (density K) := by
  change Commute (-cfc Real.log (density K)) (density K)
  exact ((Commute.refl (density K)).cfc_real Real.log).neg_left

/-- Normalized exponentiation preserves and reflects the commutant of a
self-adjoint exponent. Reflection uses the actual CFC logarithm identity. -/
theorem density_commutes_iff [Nonempty n]
    (K A : Mat) (hK : IsSelfAdjoint K) :
    Commute (density K) A ↔ Commute K A := by
  constructor
  · intro hρ
    have hlog : Commute (CFC.log (density K)) A := hρ.cfc_real Real.log
    rw [log_density K hK] at hlog
    have hcentral : Commute (massieu K • (1 : Mat)) A :=
      (Commute.one_left A).smul_left (massieu K)
    simpa only [sub_add_cancel] using hlog.add_left hcentral
  · intro hKA
    change Commute ((partition K)⁻¹ • NormedSpace.exp K) A
    exact hKA.exp_left.smul_left (partition K)⁻¹

/-- The reversible inner derivation contributes zero to the actual entropy
differential. No commutation of the generator and density is assumed. -/
theorem trace_surprisal_matrixCommutatorCLM (K Ω : Mat) :
    Matrix.trace (surprisal K * matrixCommutatorCLM Ω (density K)) = 0 :=
  trace_mul_matrixCommutatorCLM_eq_zero_of_commute_state
    (surprisal K) Ω (density K) (surprisal_commutes_density K)

/-- A skew-adjoint generator sends a self-adjoint state to a self-adjoint
commutator tangent. -/
theorem matrixCommutatorCLM_isSelfAdjoint_of_skew
    (Ω R : Mat) (hΩ : star Ω = -Ω) (hR : IsSelfAdjoint R) :
    IsSelfAdjoint (matrixCommutatorCLM Ω R) := by
  change star (Ω * R - R * Ω) = Ω * R - R * Ω
  simp only [star_sub, star_mul, hΩ, hR.star_eq, mul_neg, neg_mul]
  abel

/-! ## Actual derivatives of expectation and free energy -/

/-- Differentiate the existing Hamiltonian expectation with respect to the
actual density tangent, retaining the ordered matrix trace pairing. -/
theorem hasDerivAt_expectation_curve
    (K : ℝ → Mat) (H R : Mat) (t : ℝ)
    (hR : HasDerivAt (fun s => density (K s)) R t) :
    HasDerivAt (fun s => expectation (K s) H) (Matrix.trace (H * R)) t := by
  have h : HasDerivAt (fun s => Matrix.trace (density (K s) * H))
      (Matrix.trace (R * H)) t := by
    simpa only [Function.comp_def, traceCLM_apply] using
      traceCLM.hasFDerivAt.comp_hasDerivAt t (hR.mul_const H)
  exact h.congr_deriv (Matrix.trace_mul_comm R H)

/-- Helmholtz free energy of the actual Gibbs density against a fixed
Hamiltonian. The exponent K and the Hamiltonian H are independent matrices. -/
def helmholtzFreeEnergy (K H : Mat) (ε : ℝ) : ℝ :=
  expectation K H - ε * entropy K

/-- The actual free-energy derivative pairs the density tangent with
H minus temperature times surprisal. The trace constraint has already been
derived by the entropy owner. -/
theorem hasDerivAt_helmholtzFreeEnergy_curve [Nonempty n]
    (K : ℝ → Mat) (H A R : Mat) (ε t : ℝ)
    (hself : ∀ s, IsSelfAdjoint (K s))
    (hK : HasDerivAt K A t)
    (hR : HasDerivAt (fun s => density (K s)) R t) :
    HasDerivAt (fun s => helmholtzFreeEnergy (K s) H ε)
      (Matrix.trace ((H - ε • surprisal (K t)) * R)) t := by
  have hE := hasDerivAt_expectation_curve K H R t hR
  have hS := hasDerivAt_entropy_curve_surprisal K A R t hself hK hR
  have hrate : Matrix.trace (H * R) -
      ε * Matrix.trace (surprisal (K t) * R) =
      Matrix.trace ((H - ε • surprisal (K t)) * R) := by
    rw [sub_mul, smul_mul_assoc, Matrix.trace_sub, Matrix.trace_smul]
    rfl
  exact (hE.sub (hS.const_mul ε)).congr_deriv hrate

/-- For an exponent curve following an inner derivation, normalization adds
no scalar correction: its density follows the same inner derivation. -/
theorem hasDerivAt_density_exponent_commutator
    (K : ℝ → Mat) (Ω : Mat) (t : ℝ)
    (hK : HasDerivAt K (matrixCommutatorCLM Ω (K t)) t)
    (hZ : partition (K t) ≠ 0) :
    HasDerivAt (fun s => density (K s))
      (matrixCommutatorCLM Ω (density (K t))) t := by
  have hmean : expectation (K t) (matrixCommutatorCLM Ω (K t)) = 0 := by
    rw [← trace_gibbsMobility, matrixCommutatorCLM_apply,
      gibbsMobility_left_commutator]
    exact trace_matrixCommutatorCLM Ω (density (K t))
  have hd := hasDerivAt_density_curve K
    (matrixCommutatorCLM Ω (K t)) t hK hZ
  rw [hmean, zero_smul, sub_zero] at hd
  simpa only [matrixCommutatorCLM_apply, gibbsMobility_left_commutator] using hd

/-- Actual entropy conservation for a self-adjoint exponent curve following
the reversible commutator equation. The density equation is derived internally. -/
theorem hasDerivAt_entropy_exponent_commutator [Nonempty n]
    (K : ℝ → Mat) (Ω : Mat) (t : ℝ)
    (hself : ∀ s, IsSelfAdjoint (K s))
    (hK : HasDerivAt K (matrixCommutatorCLM Ω (K t)) t) :
    HasDerivAt (fun s => entropy (K s)) 0 t := by
  have hR := hasDerivAt_density_exponent_commutator K Ω t hK
    (partition_pos (K t) (hself t)).ne'
  exact (hasDerivAt_entropy_curve_surprisal K
    (matrixCommutatorCLM Ω (K t))
    (matrixCommutatorCLM Ω (density (K t))) t hself hK hR).congr_deriv
      (trace_surprisal_matrixCommutatorCLM (K t) Ω)

/-! ## The constructed closed-system field -/

variable {α : Type*} [Fintype α]

/-- An observable commuting with every frame generator lies in the kernel
of the constructed Onsager map. -/
theorem gibbsOnsager_eq_zero_of_commute
    (K : Mat) (L : α → Mat) (H : Mat)
    (hLH : ∀ i, Commute (L i) H) :
    gibbsOnsager K L H = 0 := by
  rw [gibbsOnsager_apply]
  apply Finset.sum_eq_zero
  intro i _
  have hzero : matrixCommutatorCLM (L i) H = 0 := by
    change L i * H - H * L i = 0
    exact sub_eq_zero.mpr (hLH i).eq
  simp only [hzero, map_zero]

/-- Symmetry of the existing Onsager form turns its explicit kernel into
zero Hamiltonian pairing for every dissipative force. -/
theorem trace_mul_gibbsOnsager_eq_zero_of_commute
    (K : Mat) (L : α → Mat) (H A : Mat)
    (hK : IsSelfAdjoint K) (hH : IsSelfAdjoint H)
    (hLH : ∀ i, Commute (L i) H) :
    Matrix.trace (H * gibbsOnsager K L A) = 0 := by
  have h := trace_star_gibbsOnsager_symm K L H A hK
  rw [hH.star_eq, gibbsOnsager_eq_zero_of_commute K L H hLH,
    mul_zero, Matrix.trace_zero] at h
  exact h

/-- Reversible orbit motion plus the constructed surprisal-driven Onsager
direction on the full real matrix algebra. -/
def gibbsMetriplecticField (K Ω : Mat) (L : α → Mat) : Mat :=
  matrixCommutatorCLM Ω (density K) + gibbsOnsager K L (surprisal K)

/-- Trace conservation is an identity of the constructed field. -/
theorem trace_gibbsMetriplecticField (K Ω : Mat) (L : α → Mat) :
    Matrix.trace (gibbsMetriplecticField K Ω L) = 0 := by
  rw [gibbsMetriplecticField, Matrix.trace_add,
    trace_matrixCommutatorCLM, trace_gibbsOnsager, add_zero]

/-- A real skew generator and self-adjoint frame produce an admissible
self-adjoint density tangent, including noncommuting states and generators. -/
theorem gibbsMetriplecticField_isSelfAdjoint [Nonempty n]
    (K Ω : Mat) (L : α → Mat) (hK : IsSelfAdjoint K)
    (hΩ : star Ω = -Ω) (hL : ∀ i, IsSelfAdjoint (L i)) :
    IsSelfAdjoint (gibbsMetriplecticField K Ω L) := by
  exact (matrixCommutatorCLM_isSelfAdjoint_of_skew Ω (density K) hΩ
    (density_strictlyPositive K hK).isSelfAdjoint).add
      (gibbsOnsager_surprisal_isSelfAdjoint K L hK hL)

/-- The entropy pairing loses the entire reversible term by CFC
commutation, without requiring the orbit direction to vanish. -/
theorem trace_surprisal_gibbsMetriplecticField (K Ω : Mat) (L : α → Mat) :
    Matrix.trace (surprisal K * gibbsMetriplecticField K Ω L) =
      Matrix.trace (surprisal K * gibbsOnsager K L (surprisal K)) := by
  rw [gibbsMetriplecticField, mul_add, Matrix.trace_add,
    trace_surprisal_matrixCommutatorCLM, zero_add]

/-- The two explicit commutant conditions conserve a chosen Hamiltonian.
They do not require that the Hamiltonian commute with the density. -/
theorem trace_hamiltonian_gibbsMetriplecticField
    (K Ω : Mat) (L : α → Mat) (H : Mat)
    (hK : IsSelfAdjoint K) (hH : IsSelfAdjoint H)
    (hΩH : Commute Ω H) (hLH : ∀ i, Commute (L i) H) :
    Matrix.trace (H * gibbsMetriplecticField K Ω L) = 0 := by
  rw [gibbsMetriplecticField, mul_add, Matrix.trace_add,
    trace_mul_matrixCommutatorCLM_eq_zero_of_commute_generator
      H Ω (density K) hΩH.symm,
    trace_mul_gibbsOnsager_eq_zero_of_commute K L H (surprisal K) hK hH hLH,
    add_zero]

/-! ## First and second laws for actual density trajectories -/

/-- The existing entropy chain rule gives the actual production of the
combined density field. -/
theorem hasDerivAt_entropy_gibbsMetriplectic [Nonempty n]
    (K : ℝ → Mat) (A Ω : Mat) (L : α → Mat) (t : ℝ)
    (hself : ∀ s, IsSelfAdjoint (K s))
    (hK : HasDerivAt K A t)
    (hR : HasDerivAt (fun s => density (K s))
      (gibbsMetriplecticField (K t) Ω L) t) :
    HasDerivAt (fun s => entropy (K s))
      (Matrix.trace (surprisal (K t) *
        gibbsOnsager (K t) L (surprisal (K t)))) t := by
  exact (hasDerivAt_entropy_curve_surprisal K A
    (gibbsMetriplecticField (K t) Ω L) t hself hK hR).congr_deriv
      (trace_surprisal_gibbsMetriplecticField (K t) Ω L)

theorem deriv_entropy_gibbsMetriplectic_nonneg [Nonempty n]
    (K : ℝ → Mat) (A Ω : Mat) (L : α → Mat) (t : ℝ)
    (hself : ∀ s, IsSelfAdjoint (K s))
    (hK : HasDerivAt K A t)
    (hR : HasDerivAt (fun s => density (K s))
      (gibbsMetriplecticField (K t) Ω L) t) :
    0 ≤ deriv (fun s => entropy (K s)) t := by
  rw [(hasDerivAt_entropy_gibbsMetriplectic K A Ω L t hself hK hR).deriv]
  exact trace_mul_gibbsOnsager_nonneg (K t) L (surprisal (K t))
    (hself t) (surprisal_isSelfAdjoint (K t) (hself t))

/-- Actual energy conservation follows from the density derivative and the
proved commutant cancellation, rather than a supplied energy-rate equation. -/
theorem hasDerivAt_expectation_gibbsMetriplectic
    (K : ℝ → Mat) (Ω : Mat) (L : α → Mat) (H : Mat) (t : ℝ)
    (hKt : IsSelfAdjoint (K t)) (hH : IsSelfAdjoint H)
    (hΩH : Commute Ω H) (hLH : ∀ i, Commute (L i) H)
    (hR : HasDerivAt (fun s => density (K s))
      (gibbsMetriplecticField (K t) Ω L) t) :
    HasDerivAt (fun s => expectation (K s) H) 0 t := by
  exact (hasDerivAt_expectation_curve K H
    (gibbsMetriplecticField (K t) Ω L) t hR).congr_deriv
      (trace_hamiltonian_gibbsMetriplecticField (K t) Ω L H hKt hH hΩH hLH)

/-- At fixed temperature the closed-system free-energy derivative is minus
temperature times the actual Onsager entropy production. -/
theorem hasDerivAt_helmholtzFreeEnergy_gibbsMetriplectic [Nonempty n]
    (K : ℝ → Mat) (A Ω : Mat) (L : α → Mat) (H : Mat) (ε t : ℝ)
    (hself : ∀ s, IsSelfAdjoint (K s)) (hH : IsSelfAdjoint H)
    (hΩH : Commute Ω H) (hLH : ∀ i, Commute (L i) H)
    (hK : HasDerivAt K A t)
    (hR : HasDerivAt (fun s => density (K s))
      (gibbsMetriplecticField (K t) Ω L) t) :
    HasDerivAt (fun s => helmholtzFreeEnergy (K s) H ε)
      (-(ε * Matrix.trace (surprisal (K t) *
        gibbsOnsager (K t) L (surprisal (K t))))) t := by
  have hE := hasDerivAt_expectation_gibbsMetriplectic
    K Ω L H t (hself t) hH hΩH hLH hR
  have hS := hasDerivAt_entropy_gibbsMetriplectic K A Ω L t hself hK hR
  exact (hE.sub (hS.const_mul ε)).congr_deriv (zero_sub _)

theorem deriv_helmholtzFreeEnergy_gibbsMetriplectic_nonpos [Nonempty n]
    (K : ℝ → Mat) (A Ω : Mat) (L : α → Mat) (H : Mat) (ε t : ℝ)
    (hε : 0 ≤ ε)
    (hself : ∀ s, IsSelfAdjoint (K s)) (hH : IsSelfAdjoint H)
    (hΩH : Commute Ω H) (hLH : ∀ i, Commute (L i) H)
    (hK : HasDerivAt K A t)
    (hR : HasDerivAt (fun s => density (K s))
      (gibbsMetriplecticField (K t) Ω L) t) :
    deriv (fun s => helmholtzFreeEnergy (K s) H ε) t ≤ 0 := by
  rw [(hasDerivAt_helmholtzFreeEnergy_gibbsMetriplectic
    K A Ω L H ε t hself hH hΩH hLH hK hR).deriv]
  exact neg_nonpos.mpr (mul_nonneg hε
    (trace_mul_gibbsOnsager_nonneg (K t) L (surprisal (K t))
      (hself t) (surprisal_isSelfAdjoint (K t) (hself t))))

/-- The actual entropy is nondecreasing on every interval carrying a
solution of the combined real Gibbs density equation. -/
theorem monotoneOn_entropy_gibbsMetriplectic [Nonempty n]
    (K A : ℝ → Mat) (Ω : Mat) (L : α → Mat) (a b : ℝ)
    (hself : ∀ s, IsSelfAdjoint (K s))
    (hK : ∀ t ∈ Set.Icc a b, HasDerivAt K (A t) t)
    (hR : ∀ t ∈ Set.Icc a b, HasDerivAt (fun s => density (K s))
      (gibbsMetriplecticField (K t) Ω L) t) :
    MonotoneOn (fun s => entropy (K s)) (Set.Icc a b) := by
  have hS (t : ℝ) (ht : t ∈ Set.Icc a b) :=
    hasDerivAt_entropy_gibbsMetriplectic K (A t) Ω L t hself (hK t ht) (hR t ht)
  apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
  · intro t ht
    exact (hS t ht).continuousAt.continuousWithinAt
  · intro t ht
    exact (hS t (interior_subset ht)).differentiableAt.differentiableWithinAt
  · intro t ht
    exact deriv_entropy_gibbsMetriplectic_nonneg K (A t) Ω L t hself
      (hK t (interior_subset ht)) (hR t (interior_subset ht))

/-- Energy conservation and the constructed positive Onsager response make
the actual fixed-temperature free energy nonincreasing along the interval. -/
theorem antitoneOn_helmholtzFreeEnergy_gibbsMetriplectic [Nonempty n]
    (K A : ℝ → Mat) (Ω : Mat) (L : α → Mat) (H : Mat) (ε a b : ℝ)
    (hε : 0 ≤ ε)
    (hself : ∀ s, IsSelfAdjoint (K s)) (hH : IsSelfAdjoint H)
    (hΩH : Commute Ω H) (hLH : ∀ i, Commute (L i) H)
    (hK : ∀ t ∈ Set.Icc a b, HasDerivAt K (A t) t)
    (hR : ∀ t ∈ Set.Icc a b, HasDerivAt (fun s => density (K s))
      (gibbsMetriplecticField (K t) Ω L) t) :
    AntitoneOn (fun s => helmholtzFreeEnergy (K s) H ε) (Set.Icc a b) := by
  have hF (t : ℝ) (ht : t ∈ Set.Icc a b) :=
    hasDerivAt_helmholtzFreeEnergy_gibbsMetriplectic
      K (A t) Ω L H ε t hself hH hΩH hLH (hK t ht) (hR t ht)
  apply antitoneOn_of_deriv_nonpos (convex_Icc a b)
  · intro t ht
    exact (hF t ht).continuousAt.continuousWithinAt
  · intro t ht
    exact (hF t (interior_subset ht)).differentiableAt.differentiableWithinAt
  · intro t ht
    exact deriv_helmholtzFreeEnergy_gibbsMetriplectic_nonpos
      K (A t) Ω L H ε t hε hself hH hΩH hLH
      (hK t (interior_subset ht)) (hR t (interior_subset ht))

end InfoGeometry.Thermo.RealMatrixGibbs
