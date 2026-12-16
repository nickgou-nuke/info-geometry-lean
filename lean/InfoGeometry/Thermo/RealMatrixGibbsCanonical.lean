/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Thermo.RealMatrixGibbsMetriplectic
import Mathlib.Analysis.Calculus.Deriv.Star

/-! # Real Gibbs canonical flow and the Helmholtz differential

The fixed-temperature force is H minus thermal energy times the existing
CFC surprisal. Applying the constructed Onsager map with the descending sign
gives an actual free-energy dissipation identity. The reversible term is the
native inner derivation, whose generator commutes with H; the state and the
Onsager frame need not commute with H.

Star equivariance of the exponential differential follows from uniqueness
of its actual directional derivative. This proves self-adjoint tangency
without inferring it from positivity of a quadratic form.

The Clausius balance concerns the actual entropy and energy derivatives.
Here ε is thermal energy (k_B T when entropy is dimensionless). For ε ≠ 0,
the canonical Gibbs force is central, and the canonical density is stationary.
The exact free-energy gap is an ordered CFC logarithm trace expression.
This file does not establish a nonnegativity theorem for that expression,
existence of a density trajectory, or convergence to a unique equilibrium.
-/

noncomputable section

namespace InfoGeometry.Thermo.RealMatrixGibbs

open InfoGeometry.OperatorAlgebra
open scoped BigOperators Matrix MatrixOrder Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

local notation "Mat" => Matrix n n ℝ

local instance : NormedAlgebra ℚ Mat := NormedAlgebra.restrictScalars ℚ ℝ Mat

/-! ## Star equivariance of the actual Gibbs response -/

/-- At a self-adjoint exponent, the full noncommutative exponential
differential intertwines transpose. No commutation of K and A is assumed. -/
theorem star_exponentialDerivative_of_isSelfAdjoint
    (K A : Mat) (hK : IsSelfAdjoint K) :
    star (exponentialDerivative (𝕜 := ℝ) K A) =
      exponentialDerivative (𝕜 := ℝ) K (star A) := by
  have hexp (B : Mat) :
      HasDerivAt (fun s : ℝ => NormedSpace.exp (K + s • B))
        (exponentialDerivative (𝕜 := ℝ) K B) 0 := by
    simpa only [exponentialDerivative_apply_eq_duhamelDerivative] using
      hasDerivAt_exp_affine_duhamel K B
  have hstar :
      HasDerivAt (fun s : ℝ => NormedSpace.exp (K + s • star A))
        (star (exponentialDerivative (𝕜 := ℝ) K A)) 0 := by
    simpa only [NormedSpace.star_exp, star_add, star_smul,
      star_trivial, hK.star_eq] using (hexp A).star
  exact hstar.unique (hexp (star A))

/-- Scalar Gibbs normalization preserves star equivariance. -/
theorem star_gibbsMobility (K A : Mat) (hK : IsSelfAdjoint K) :
    star (gibbsMobility K A) = gibbsMobility K (star A) := by
  simp only [gibbsMobility_apply, star_smul, star_trivial,
    star_exponentialDerivative_of_isSelfAdjoint K A hK]

/-- The actual exponential differential preserves any common centralizer
of its exponent and direction, by differentiating the commuting affine curve. -/
theorem exponentialDerivative_commutes (K A J : Mat)
    (hJK : Commute J K) (hJA : Commute J A) :
    Commute J (exponentialDerivative (𝕜 := ℝ) K A) := by
  have hexp : HasDerivAt (fun s : ℝ => NormedSpace.exp (K + s • A))
      (exponentialDerivative (𝕜 := ℝ) K A) 0 := by
    simpa only [exponentialDerivative_apply_eq_duhamelDerivative] using
      hasDerivAt_exp_affine_duhamel K A
  have hcurve : (fun s : ℝ => J * NormedSpace.exp (K + s • A)) =
      (fun s : ℝ => NormedSpace.exp (K + s • A) * J) := by
    funext s
    exact ((hJK.add_right (hJA.smul_right s)).exp_right).eq
  have hleft := hexp.const_mul J
  rw [hcurve] at hleft
  exact hleft.unique (hexp.mul_const J)

/-- Real scalar Gibbs normalization also preserves the common centralizer. -/
theorem gibbsMobility_commutes (K A J : Mat)
    (hJK : Commute J K) (hJA : Commute J A) :
    Commute J (gibbsMobility K A) := by
  change Commute J ((partition K)⁻¹ • exponentialDerivative (𝕜 := ℝ) K A)
  exact (exponentialDerivative_commutes K A J hJK hJA).smul_right (partition K)⁻¹

/-- Taking adjoints reverses a native matrix commutator. -/
theorem star_matrixCommutatorCLM (L A : Mat) :
    star (matrixCommutatorCLM L A) =
      -(matrixCommutatorCLM (star L) (star A)) := by
  simp only [matrixCommutatorCLM_apply, star_sub, star_mul]
  abel

variable {α : Type*} [Fintype α]

/-- With a self-adjoint frame, the constructed Onsager operator preserves
the star operation on the full real matrix algebra. -/
theorem star_gibbsOnsager (K : Mat) (L : α → Mat) (A : Mat)
    (hK : IsSelfAdjoint K) (hL : ∀ i, IsSelfAdjoint (L i)) :
    star (gibbsOnsager K L A) = gibbsOnsager K L (star A) := by
  rw [gibbsOnsager_apply, star_sum, gibbsOnsager_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [star_matrixCommutatorCLM, star_gibbsMobility K _ hK,
    star_matrixCommutatorCLM]
  simp only [star_star, (hL i).star_eq, map_neg, neg_neg]

/-- Self-adjointness of the Onsager output follows from its proved star
equivariance, independently of the quadratic-form positivity theorem. -/
theorem gibbsOnsager_isSelfAdjoint (K : Mat) (L : α → Mat) (A : Mat)
    (hK : IsSelfAdjoint K) (hL : ∀ i, IsSelfAdjoint (L i))
    (hA : IsSelfAdjoint A) :
    IsSelfAdjoint (gibbsOnsager K L A) := by
  change star (gibbsOnsager K L A) = gibbsOnsager K L A
  rw [star_gibbsOnsager K L A hK hL, hA.star_eq]

/-- A self-adjoint frame in a fixed centralizer makes the actual Onsager
response preserve that centralizer. This includes noncommuting states
and forces within the sector. -/
theorem gibbsOnsager_commutes (K : Mat) (L : α → Mat) (A J : Mat)
    (hJK : Commute J K) (hJA : Commute J A)
    (hL : ∀ i, IsSelfAdjoint (L i)) (hJL : ∀ i, Commute J (L i)) :
    Commute J (gibbsOnsager K L A) := by
  rw [gibbsOnsager_apply]
  refine Commute.sum_right Finset.univ _ J ?_
  intro i _
  have hgrad : Commute J (matrixCommutatorCLM (L i) A) := by
    change Commute J (L i * A - A * L i)
    exact ((hJL i).mul_right hJA).sub_right (hJA.mul_right (hJL i))
  have hmob := gibbsMobility_commutes K (matrixCommutatorCLM (L i) A) J hJK hgrad
  simpa only [matrixCommutatorCLM_apply, (hL i).star_eq] using
    ((hJL i).mul_right hmob).sub_right (hmob.mul_right (hJL i))

/-! ## The canonical force and the constructed density field -/

/-- The trace-tangent representative of the actual Helmholtz differential.
An additive scalar multiple of the identity has no effect on the field. -/
def helmholtzForce (K H : Mat) (ε : ℝ) : Mat :=
  H - ε • surprisal K

/-- The force is self-adjoint for self-adjoint exponent and Hamiltonian. -/
theorem helmholtzForce_isSelfAdjoint [Nonempty n]
    (K H : Mat) (ε : ℝ) (hK : IsSelfAdjoint K) (hH : IsSelfAdjoint H) :
    IsSelfAdjoint (helmholtzForce K H ε) :=
  hH.sub ((IsSelfAdjoint.all ε).smul (surprisal_isSelfAdjoint K hK))

/-- The expectation of the trace-tangent force equals the actual
Helmholtz free energy. This uses the existing entropy-surprisal identity. -/
theorem helmholtzFreeEnergy_eq_expectation_force (K H : Mat) (ε : ℝ) :
    helmholtzFreeEnergy K H ε = expectation K (helmholtzForce K H ε) := by
  rw [helmholtzFreeEnergy, entropy_eq_expectation_surprisal]
  simp only [helmholtzForce, expectation, mul_sub, mul_smul_comm,
    Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]

/-- Reversible orbit motion and descending Helmholtz response, evaluated
on the existing full real matrix Gibbs density. -/
def gibbsCanonicalField (K Ω : Mat) (L : α → Mat) (H : Mat) (ε : ℝ) : Mat :=
  matrixCommutatorCLM Ω (density K) - gibbsOnsager K L (helmholtzForce K H ε)

/-- Linear response separates the energy force and the temperature-scaled
entropy force. This displays the relation between the two thermodynamic regimes. -/
theorem gibbsCanonicalField_split
    (K Ω : Mat) (L : α → Mat) (H : Mat) (ε : ℝ) :
    gibbsCanonicalField K Ω L H ε =
      matrixCommutatorCLM Ω (density K) - gibbsOnsager K L H +
        ε • gibbsOnsager K L (surprisal K) := by
  rw [gibbsCanonicalField, helmholtzForce, map_sub, map_smul]
  abel

/-- Dissipative energy degeneracy removes the energy force, leaving the
temperature-scaled entropy response. It does not impose stationarity. -/
theorem gibbsCanonicalField_of_energy_degeneracy
    (K Ω : Mat) (L : α → Mat) (H : Mat) (ε : ℝ)
    (hLH : ∀ i, Commute (L i) H) :
    gibbsCanonicalField K Ω L H ε =
      matrixCommutatorCLM Ω (density K) + ε • gibbsOnsager K L (surprisal K) := by
  rw [gibbsCanonicalField_split, gibbsOnsager_eq_zero_of_commute K L H hLH, sub_zero]

/-- At unit thermal scale, energy degeneracy identifies the canonical and
closed-system fields exactly. -/
theorem gibbsCanonicalField_one_eq_metriplectic
    (K Ω : Mat) (L : α → Mat) (H : Mat)
    (hLH : ∀ i, Commute (L i) H) :
    gibbsCanonicalField K Ω L H 1 = gibbsMetriplecticField K Ω L := by
  rw [gibbsCanonicalField_of_energy_degeneracy K Ω L H 1 hLH, one_smul]
  rfl

/-- The canonical field is traceless for every real frame. -/
theorem trace_gibbsCanonicalField
    (K Ω : Mat) (L : α → Mat) (H : Mat) (ε : ℝ) :
    Matrix.trace (gibbsCanonicalField K Ω L H ε) = 0 := by
  rw [gibbsCanonicalField, Matrix.trace_sub,
    trace_matrixCommutatorCLM, trace_gibbsOnsager, sub_self]

/-- A skew-adjoint reversible generator and self-adjoint frame give an
actual self-adjoint, traceless canonical density tangent. -/
theorem gibbsCanonicalField_isSelfAdjoint [Nonempty n]
    (K Ω : Mat) (L : α → Mat) (H : Mat) (ε : ℝ)
    (hK : IsSelfAdjoint K) (hH : IsSelfAdjoint H)
    (hΩ : star Ω = -Ω) (hL : ∀ i, IsSelfAdjoint (L i)) :
    IsSelfAdjoint (gibbsCanonicalField K Ω L H ε) := by
  exact (matrixCommutatorCLM_isSelfAdjoint_of_skew Ω (density K) hΩ
    (density_strictlyPositive K hK).isSelfAdjoint).sub
      (gibbsOnsager_isSelfAdjoint K L (helmholtzForce K H ε) hK hL
        (helmholtzForce_isSelfAdjoint K H ε hK hH))

/-- The entire reversible contribution to the Helmholtz differential
vanishes when the generator commutes with the Hamiltonian. -/
theorem trace_helmholtzForce_matrixCommutatorCLM
    (K H Ω : Mat) (ε : ℝ) (hΩH : Commute Ω H) :
    Matrix.trace (helmholtzForce K H ε *
      matrixCommutatorCLM Ω (density K)) = 0 := by
  rw [helmholtzForce, sub_mul, smul_mul_assoc, Matrix.trace_sub,
    Matrix.trace_smul,
    trace_mul_matrixCommutatorCLM_eq_zero_of_commute_generator
      H Ω (density K) hΩH.symm,
    trace_surprisal_matrixCommutatorCLM, smul_zero, sub_self]

/-- Exact algebraic dissipation pairing. No condition that the Onsager
operator annihilate H is imposed. -/
theorem trace_helmholtzForce_gibbsCanonicalField
    (K Ω : Mat) (L : α → Mat) (H : Mat) (ε : ℝ)
    (hΩH : Commute Ω H) :
    Matrix.trace (helmholtzForce K H ε * gibbsCanonicalField K Ω L H ε) =
      -Matrix.trace (helmholtzForce K H ε *
        gibbsOnsager K L (helmholtzForce K H ε)) := by
  rw [gibbsCanonicalField, mul_sub, Matrix.trace_sub,
    trace_helmholtzForce_matrixCommutatorCLM K H Ω ε hΩH, zero_sub]

/-! ## Actual free-energy and Clausius balances -/

/-- The derivative of the existing free-energy functional along the
actual canonical density equation is minus its Onsager quadratic form. -/
theorem hasDerivAt_helmholtzFreeEnergy_gibbsCanonical [Nonempty n]
    (K : ℝ → Mat) (A Ω : Mat) (L : α → Mat) (H : Mat) (ε t : ℝ)
    (hself : ∀ s, IsSelfAdjoint (K s)) (hΩH : Commute Ω H)
    (hK : HasDerivAt K A t)
    (hR : HasDerivAt (fun s => density (K s))
      (gibbsCanonicalField (K t) Ω L H ε) t) :
    HasDerivAt (fun s => helmholtzFreeEnergy (K s) H ε)
      (-Matrix.trace (helmholtzForce (K t) H ε *
        gibbsOnsager (K t) L (helmholtzForce (K t) H ε))) t := by
  exact (hasDerivAt_helmholtzFreeEnergy_curve K H A
    (gibbsCanonicalField (K t) Ω L H ε) ε t hself hK hR).congr_deriv
      (trace_helmholtzForce_gibbsCanonicalField (K t) Ω L H ε hΩH)

/-- The actual canonical free energy has a nonpositive derivative. This
algebraic descent theorem needs no sign restriction on the fixed ε. -/
theorem deriv_helmholtzFreeEnergy_gibbsCanonical_nonpos [Nonempty n]
    (K : ℝ → Mat) (A Ω : Mat) (L : α → Mat) (H : Mat) (ε t : ℝ)
    (hself : ∀ s, IsSelfAdjoint (K s)) (hH : IsSelfAdjoint H)
    (hΩH : Commute Ω H) (hK : HasDerivAt K A t)
    (hR : HasDerivAt (fun s => density (K s))
      (gibbsCanonicalField (K t) Ω L H ε) t) :
    deriv (fun s => helmholtzFreeEnergy (K s) H ε) t ≤ 0 := by
  rw [(hasDerivAt_helmholtzFreeEnergy_gibbsCanonical
    K A Ω L H ε t hself hΩH hK hR).deriv]
  exact neg_nonpos.mpr (trace_mul_gibbsOnsager_nonneg (K t) L
    (helmholtzForce (K t) H ε) (hself t)
    (helmholtzForce_isSelfAdjoint (K t) H ε (hself t) hH))

/-- The actual entropy-minus-energy-over-temperature potential has the
Clausius production derivative. The denominator is explicitly nonzero. -/
theorem hasDerivAt_clausius_gibbsCanonical [Nonempty n]
    (K : ℝ → Mat) (A Ω : Mat) (L : α → Mat) (H : Mat) (ε t : ℝ)
    (hε : ε ≠ 0) (hself : ∀ s, IsSelfAdjoint (K s))
    (hΩH : Commute Ω H) (hK : HasDerivAt K A t)
    (hR : HasDerivAt (fun s => density (K s))
      (gibbsCanonicalField (K t) Ω L H ε) t) :
    HasDerivAt (fun s => entropy (K s) - expectation (K s) H / ε)
      (Matrix.trace (helmholtzForce (K t) H ε *
        gibbsOnsager (K t) L (helmholtzForce (K t) H ε)) / ε) t := by
  let R := gibbsCanonicalField (K t) Ω L H ε
  let Q := Matrix.trace (helmholtzForce (K t) H ε *
    gibbsOnsager (K t) L (helmholtzForce (K t) H ε))
  have hS := hasDerivAt_entropy_curve_surprisal K A R t hself hK hR
  have hU := hasDerivAt_expectation_curve K H R t hR
  have hF := hasDerivAt_helmholtzFreeEnergy_gibbsCanonical
    K A Ω L H ε t hself hΩH hK hR
  have hbalance : Matrix.trace (H * R) -
      ε * Matrix.trace (surprisal (K t) * R) = -Q :=
    (hU.sub (hS.const_mul ε)).unique hF
  have hrate : Matrix.trace (surprisal (K t) * R) -
      Matrix.trace (H * R) / ε = Q / ε := by
    apply (eq_div_iff hε).2
    rw [sub_mul, div_mul_cancel₀ _ hε,
      mul_comm (Matrix.trace (surprisal (K t) * R)) ε]
    simpa only [neg_sub, neg_neg] using congrArg Neg.neg hbalance
  exact (hS.sub (hU.div_const ε)).congr_deriv hrate

/-- Clausius equality for the separate actual entropy and energy
derivatives. It does not assert entropy alone is nondecreasing. -/
theorem clausius_balance_gibbsCanonical [Nonempty n]
    (K : ℝ → Mat) (A Ω : Mat) (L : α → Mat) (H : Mat) (ε t : ℝ)
    (hε : ε ≠ 0) (hself : ∀ s, IsSelfAdjoint (K s))
    (hΩH : Commute Ω H) (hK : HasDerivAt K A t)
    (hR : HasDerivAt (fun s => density (K s))
      (gibbsCanonicalField (K t) Ω L H ε) t) :
    deriv (fun s => entropy (K s)) t -
        deriv (fun s => expectation (K s) H) t / ε =
      Matrix.trace (helmholtzForce (K t) H ε *
        gibbsOnsager (K t) L (helmholtzForce (K t) H ε)) / ε := by
  have hS := hasDerivAt_entropy_curve_surprisal K A
    (gibbsCanonicalField (K t) Ω L H ε) t hself hK hR
  have hU := hasDerivAt_expectation_curve K H
    (gibbsCanonicalField (K t) Ω L H ε) t hR
  rw [hS.deriv, hU.deriv]
  exact (hS.sub (hU.div_const ε)).unique
    (hasDerivAt_clausius_gibbsCanonical K A Ω L H ε t hε hself hΩH hK hR)

/-- Positive thermal energy turns the exact Clausius balance into the
nonnegative production inequality for the actual scalar derivatives. -/
theorem clausius_production_gibbsCanonical_nonneg [Nonempty n]
    (K : ℝ → Mat) (A Ω : Mat) (L : α → Mat) (H : Mat) (ε t : ℝ)
    (hε : 0 < ε) (hself : ∀ s, IsSelfAdjoint (K s))
    (hH : IsSelfAdjoint H) (hΩH : Commute Ω H)
    (hK : HasDerivAt K A t)
    (hR : HasDerivAt (fun s => density (K s))
      (gibbsCanonicalField (K t) Ω L H ε) t) :
    0 ≤ deriv (fun s => entropy (K s)) t -
      deriv (fun s => expectation (K s) H) t / ε := by
  rw [clausius_balance_gibbsCanonical K A Ω L H ε t hε.ne'
    hself hΩH hK hR]
  exact div_nonneg (trace_mul_gibbsOnsager_nonneg (K t) L
    (helmholtzForce (K t) H ε) (hself t)
    (helmholtzForce_isSelfAdjoint (K t) H ε (hself t) hH)) hε.le

/-- Actual canonical solutions have nonincreasing free energy on every
interval for which the density derivative equation is supplied. -/
theorem antitoneOn_helmholtzFreeEnergy_gibbsCanonical [Nonempty n]
    (K A : ℝ → Mat) (Ω : Mat) (L : α → Mat) (H : Mat) (ε a b : ℝ)
    (hself : ∀ s, IsSelfAdjoint (K s)) (hH : IsSelfAdjoint H)
    (hΩH : Commute Ω H)
    (hK : ∀ t ∈ Set.Icc a b, HasDerivAt K (A t) t)
    (hR : ∀ t ∈ Set.Icc a b, HasDerivAt (fun s => density (K s))
      (gibbsCanonicalField (K t) Ω L H ε) t) :
    AntitoneOn (fun s => helmholtzFreeEnergy (K s) H ε) (Set.Icc a b) := by
  have hF (t : ℝ) (ht : t ∈ Set.Icc a b) :=
    hasDerivAt_helmholtzFreeEnergy_gibbsCanonical
      K (A t) Ω L H ε t hself hΩH (hK t ht) (hR t ht)
  apply antitoneOn_of_deriv_nonpos (convex_Icc a b)
  · intro t ht
    exact (hF t ht).continuousAt.continuousWithinAt
  · intro t ht
    exact (hF t (interior_subset ht)).differentiableAt.differentiableWithinAt
  · intro t ht
    exact deriv_helmholtzFreeEnergy_gibbsCanonical_nonpos
      K (A t) Ω L H ε t hself hH hΩH
      (hK t (interior_subset ht)) (hR t (interior_subset ht))

/-! ## The canonical Gibbs point and its exact free-energy gap -/

/-- At the canonical exponent, the actual Helmholtz force is scalar.
The nonzero-temperature hypothesis prevents use of the total inverse at zero. -/
theorem helmholtzForce_gibbs [Nonempty n]
    (H : Mat) (ε : ℝ) (hH : IsSelfAdjoint H) (hε : ε ≠ 0) :
    helmholtzForce ((-ε⁻¹) • H) H ε =
      (-(ε * massieu ((-ε⁻¹) • H))) • (1 : Mat) := by
  let B : Mat := (-ε⁻¹) • H
  have hB : IsSelfAdjoint B := (IsSelfAdjoint.all (-ε⁻¹)).smul hH
  have hscale : ε • B = -H := by
    change ε • ((-ε⁻¹) • H) = -H
    rw [smul_smul, mul_neg, mul_inv_cancel₀ hε, neg_one_smul]
  change helmholtzForce B H ε = (-(ε * massieu B)) • (1 : Mat)
  calc
    helmholtzForce B H ε =
        H - ((ε * massieu B) • (1 : Mat) - -H) := by
      rw [helmholtzForce, surprisal_eq_massieu_smul_one_sub B hB,
        smul_sub, smul_smul ε (massieu B) (1 : Mat), hscale]
    _ = -((ε * massieu B) • (1 : Mat)) := by abel
    _ = (-(ε * massieu B)) • (1 : Mat) := (neg_smul _ _).symm

/-- The canonical free energy is minus thermal energy times the existing
Massieu logarithmic partition potential. -/
theorem helmholtzFreeEnergy_gibbs [Nonempty n]
    (H : Mat) (ε : ℝ) (hH : IsSelfAdjoint H) (hε : ε ≠ 0) :
    helmholtzFreeEnergy ((-ε⁻¹) • H) H ε =
      -(ε * massieu ((-ε⁻¹) • H)) := by
  have hB : IsSelfAdjoint ((-ε⁻¹) • H) :=
    (IsSelfAdjoint.all (-ε⁻¹)).smul hH
  rw [helmholtzFreeEnergy_eq_expectation_force,
    helmholtzForce_gibbs H ε hH hε]
  simp only [expectation, mul_smul_comm, mul_one, Matrix.trace_smul,
    trace_density ((-ε⁻¹) • H) (partition_pos _ hB).ne',
    smul_eq_mul, mul_one]

/-- Exact ordered CFC logarithm expression for the free-energy gap to the
canonical Gibbs state. K and H may fail to commute. Nonnegativity of the
right-hand side is a separate relative-entropy theorem. -/
theorem helmholtzFreeEnergy_gap_eq_log_density_trace [Nonempty n]
    (K H : Mat) (ε : ℝ) (hK : IsSelfAdjoint K)
    (hH : IsSelfAdjoint H) (hε : ε ≠ 0) :
    helmholtzFreeEnergy K H ε -
        helmholtzFreeEnergy ((-ε⁻¹) • H) H ε =
      ε * Matrix.trace (density K *
        (CFC.log (density K) - CFC.log (density ((-ε⁻¹) • H)))) := by
  let B : Mat := (-ε⁻¹) • H
  have hB : IsSelfAdjoint B := (IsSelfAdjoint.all (-ε⁻¹)).smul hH
  have hscale : ε • B = -H := by
    change ε • ((-ε⁻¹) • H) = -H
    rw [smul_smul, mul_neg, mul_inv_cancel₀ hε, neg_one_smul]
  have hmatrix : ε • (CFC.log (density K) - CFC.log (density B)) =
      helmholtzForce K H ε + (ε * massieu B) • (1 : Mat) := by
    rw [log_density B hB, smul_sub, smul_sub,
      smul_smul ε (massieu B) (1 : Mat), hscale,
      helmholtzForce, surprisal, smul_neg]
    abel
  have hFB : helmholtzFreeEnergy B H ε = -(ε * massieu B) :=
    helmholtzFreeEnergy_gibbs H ε hH hε
  change helmholtzFreeEnergy K H ε - helmholtzFreeEnergy B H ε =
    ε * Matrix.trace (density K * (CFC.log (density K) - CFC.log (density B)))
  rw [hFB, sub_neg_eq_add]
  symm
  calc
    ε * Matrix.trace (density K *
        (CFC.log (density K) - CFC.log (density B))) =
        Matrix.trace (density K *
          (ε • (CFC.log (density K) - CFC.log (density B)))) := by
      rw [mul_smul_comm, Matrix.trace_smul]
      rfl
    _ = Matrix.trace (density K *
        (helmholtzForce K H ε + (ε * massieu B) • (1 : Mat))) := by
      rw [hmatrix]
    _ = helmholtzFreeEnergy K H ε + ε * massieu B := by
      rw [mul_add, Matrix.trace_add, mul_smul_comm, mul_one,
        Matrix.trace_smul, trace_density K (partition_pos K hK).ne']
      change expectation K (helmholtzForce K H ε) + (ε * massieu B) * 1 =
        helmholtzFreeEnergy K H ε + ε * massieu B
      rw [← helmholtzFreeEnergy_eq_expectation_force, mul_one]

/-- The existing identity-kernel theorem annihilates the central canonical
Gibbs force for every frame, without requiring the frame to commute with H. -/
theorem gibbsOnsager_helmholtzForce_gibbs [Nonempty n]
    (L : α → Mat) (H : Mat) (ε : ℝ)
    (hH : IsSelfAdjoint H) (hε : ε ≠ 0) :
    gibbsOnsager ((-ε⁻¹) • H) L
      (helmholtzForce ((-ε⁻¹) • H) H ε) = 0 := by
  rw [helmholtzForce_gibbs H ε hH hε, map_smul,
    gibbsOnsager_one, smul_zero]

/-- The canonical density is stationary for the constructed field whenever
the reversible generator commutes with H. No uniqueness is asserted. -/
theorem gibbsCanonicalField_gibbs_eq_zero [Nonempty n]
    (Ω : Mat) (L : α → Mat) (H : Mat) (ε : ℝ)
    (hH : IsSelfAdjoint H) (hε : ε ≠ 0) (hΩH : Commute Ω H) :
    gibbsCanonicalField ((-ε⁻¹) • H) Ω L H ε = 0 := by
  have hB : IsSelfAdjoint ((-ε⁻¹) • H) :=
    (IsSelfAdjoint.all (-ε⁻¹)).smul hH
  have hBΩ : Commute ((-ε⁻¹) • H) Ω := hΩH.symm.smul_left (-ε⁻¹)
  have hρΩ : Commute (density ((-ε⁻¹) • H)) Ω :=
    (density_commutes_iff ((-ε⁻¹) • H) Ω hB).2 hBΩ
  rw [gibbsCanonicalField, gibbsOnsager_helmholtzForce_gibbs L H ε hH hε,
    sub_zero, matrixCommutatorCLM_apply, hρΩ.symm.eq, sub_self]

end InfoGeometry.Thermo.RealMatrixGibbs
