/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Tactic
import Mathlib.LinearAlgebra.CliffordAlgebra.Basic
import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import InfoGeometry.Algebra.CliffordGA
import InfoGeometry.Clifford.RealDiracMassExtensions
import InfoGeometry.Physics.HestenesKreinOperatorCalculus
import InfoGeometry.Algebra.GradedNullconeDaviauFierzBridge
import InfoGeometry.Canonical.MetriplecticCore
import InfoGeometry.Topology.Metriplectic
import InfoGeometry.Algebraic.JordanCliffordLieSplit
import InfoGeometry.Canonical.SU11MetriplecticCoadjointOrbit
import InfoGeometry.Clifford.OrderedPauliIndependence
import InfoGeometry.Clifford.PhaseBoostPrimeParity
import InfoGeometry.Arithmetic.PrimeParityLogit
import InfoGeometry.Canonical.LogitKZTransport
import InfoGeometry.Algebra.IdempotentProjector
import InfoGeometry.Algebra.GrassmannianCartanTower
import InfoGeometry.Canonical.FiniteMatrixTomitaPolar

/-!
# Clifford Quotient Split, Equivariant Spinor Momentum Maps, and Isoentropic/Isocasimir Leaves

This module formalizes Pillar 1 (R2) connecting quadratic forms to conservative vs.
leaf-crossing dynamics:

1. **Clifford Quotient Split (`[kernel_verified]`)**:
   Separates the symmetric anticommutator scalar metric
   `ι Q u * ι Q v + ι Q v * ι Q u = algebraMap R _ (QuadraticMap.polar Q u v)`
   from the antisymmetric bivector Lie algebra `wedgeBivector Q u v`, proves the
   infinitesimal orthogonal Lie-algebra action `[wedgeBivector Q u v, ι Q w]` and
   the orthogonal bivector commutator `[wedgeBivector Q u v, wedgeBivector Q v w]`,
   and exhibits noncommutativity in `Mat2R`.
2. **Spinor Bilinears as Equivariant Quadratic Momentum Maps (`[kernel_verified]`, `[accepted_limited_scope]`)**:
   Finite-dimensional `Fin n` complex spinor density projector `densityProj ψ = ψ ψᴴ`
   and bilinear momentum map `spinorMomentum Γ ψ`, proving `±1` sign and `U(1)` phase
   cancellation, `U(n)` coadjoint equivariance, Hermiticity, rank-1 idempotence, and
   compatibility with `GradedNullconeDaviauFierzBridge.ChiralDiracSpinor`.
   Infinite-dimensional spinor bundles remain `[bucket_3_open_debt]`.
3. **Lie–Poisson Foliation into Coadjoint / Isocasimir / Isoentropic Leaves
   (`[kernel_verified]`, `[accepted_limited_scope]`, `[bucket_3_open_debt]`)**:
   Unitary coadjoint invariance of `Tr(ρ^k)`, `det`, `charpoly`, permutation/orbit
   invariance and nonnegativity of `spectralVonNeumannEntropy`, Lie–Poisson bracket
   skew-symmetry, vanishing on Casimirs, and infinitesimal preservation of `Tr(ρ^k)`
   along commutator flows. Infinite-dimensional spectral/Type II–III entropy remains
   `[bucket_3_open_debt]`.
4. **Conservation vs. Leaf-Crossing Metriplectic / Clifford Split (`[kernel_verified]`)**:
   Skew generator `massJ^2 = -1` generates orthogonal trace-preserving flows
   `exp(t • massJ)`, whereas symmetric boost generator `sigmaZ^2 = 1` generates
   `boostState t` whose purity `(boostState t * boostState t).trace` strictly crosses
   from `1/2` at `t = 0` to `> 1/2` for `t ≠ 0`. Instantiates a nontrivial
   (`H ≠ 0`, `S ≠ 0`, `metric S S ≠ 0`) `MetriplecticSystem` and `MetriplecticStructure`
   on `Mat2R` without using `commutatorAnticommutatorSystem`.
-/

noncomputable section

namespace InfoGeometry.Clifford.CliffordQuadraticMomentumLeaves

open Matrix
open scoped BigOperators
open CliffordAlgebra
open InfoGeometry.Algebra.CliffordGA
open InfoGeometry.Clifford.RealDiracMassExtensions
open InfoGeometry.Physics.HestenesKreinOperatorCalculus
open InfoGeometry.Algebra.GradedNullconeDaviauFierzBridge
open InfoGeometry.Canonical.MetriplecticCore
open InfoGeometry.Topology.Metriplectic
open InfoGeometry.Algebraic
open InfoGeometry.Canonical.SU11MetriplecticCoadjointOrbit
open InfoGeometry.Clifford.OrderedPauliIndependence
open InfoGeometry.Clifford.PhaseBoostPrimeParity
open InfoGeometry.Arithmetic.PrimeParityLogit
open InfoGeometry.Canonical.LogitKZTransport
open InfoGeometry.GrassmannianTower
open InfoGeometry.Canonical.FiniteMatrixTomitaPolar

/-! ## Section 1: Clifford Quotient Split (`[kernel_verified]`) -/

section CliffordQuotientSplit

local instance instInvertibleTwoClifford {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (Q : QuadraticForm R M) [Invertible (2 : R)] :
    Invertible (2 : CliffordAlgebra Q) where
  invOf := algebraMap R (CliffordAlgebra Q) (⅟(2 : R))
  invOf_mul_self := by
    rw [← map_ofNat (algebraMap R (CliffordAlgebra Q)) 2, ← map_mul, invOf_mul_self, map_one]
  mul_invOf_self := by
    rw [← map_ofNat (algebraMap R (CliffordAlgebra Q)) 2, ← map_mul, mul_invOf_self, map_one]

/-- Symmetric anticommutator scalar metric relation in `CliffordAlgebra Q`:
`ι Q u * ι Q v + ι Q v * ι Q u = algebraMap R _ (QuadraticMap.polar Q u v)`. -/
theorem clifford_anticomm_polar {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (Q : QuadraticForm R M) (u v : M) :
    ι Q u * ι Q v + ι Q v * ι Q u =
      algebraMap R (CliffordAlgebra Q) (QuadraticMap.polar Q u v) :=
  CliffordAlgebra.ι_mul_ι_add_swap u v

/-- Antisymmetric Clifford bivector `u ∧ v = (1/2)(uv - vu)` defined via `CliffordGA.antiPart`. -/
def wedgeBivector {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (Q : QuadraticForm R M) [Invertible (2 : R)] (u v : M) : CliffordAlgebra Q :=
  antiPart (ι Q u) (ι Q v)

/-- Hestenes Clifford product split into symmetric metric part and antisymmetric bivector part,
with the symmetric part reducing to half the polar bilinear form. -/
theorem clifford_product_metric_bivector_split {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (Q : QuadraticForm R M) [Invertible (2 : R)] (u v : M) :
    ι Q u * ι Q v = symPart (ι Q u) (ι Q v) + wedgeBivector Q u v ∧
      symPart (ι Q u) (ι Q v) =
        ⅟(2 : CliffordAlgebra Q) *
          algebraMap R (CliffordAlgebra Q) (QuadraticMap.polar Q u v) := by
  refine ⟨hestenes_decomposition (ι Q u) (ι Q v), ?_⟩
  unfold symPart
  rw [clifford_anticomm_polar Q u v]

/-- Over `ℝ`, the Clifford symmetric/bivector split agrees with `JordanCliffordLieSplit`. -/
theorem clifford_product_jordan_lie_split {M : Type*} [AddCommGroup M] [Module ℝ M]
    (Q : QuadraticForm ℝ M) (u v : M) :
    symPart (ι Q u) (ι Q v) = jordanProduct (ι Q u) (ι Q v) ∧
      wedgeBivector Q u v = lieBracket (ι Q u) (ι Q v) := by
  have hinv : (⅟(2 : CliffordAlgebra Q)) = ((1 / 2 : ℝ) • (1 : CliffordAlgebra Q)) := by
    have h2 : (⅟(2 : ℝ)) = (1 / 2 : ℝ) := by norm_num
    change algebraMap ℝ (CliffordAlgebra Q) (⅟(2 : ℝ)) = _
    rw [h2, Algebra.algebraMap_eq_smul_one]
  refine ⟨?_, ?_⟩
  · unfold symPart jordanProduct
    rw [hinv, smul_mul_assoc, one_mul]
  · unfold wedgeBivector antiPart lieBracket
    rw [hinv, smul_mul_assoc, one_mul]

private lemma clifford_triple_commutator {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (Q : QuadraticForm R M) (u v w : M) :
    ι Q u * ι Q v * ι Q w - ι Q w * (ι Q u * ι Q v) =
      QuadraticMap.polar Q v w • ι Q u - QuadraticMap.polar Q u w • ι Q v := by
  have hvw : ι Q v * ι Q w =
      algebraMap R (CliffordAlgebra Q) (QuadraticMap.polar Q v w) - ι Q w * ι Q v := by
    have h := clifford_anticomm_polar Q v w
    exact eq_sub_of_add_eq h
  have huw : ι Q u * ι Q w =
      algebraMap R (CliffordAlgebra Q) (QuadraticMap.polar Q u w) - ι Q w * ι Q u := by
    have h := clifford_anticomm_polar Q u w
    exact eq_sub_of_add_eq h
  have h1 : ι Q u * (ι Q v * ι Q w) =
      QuadraticMap.polar Q v w • ι Q u -
        (QuadraticMap.polar Q u w • ι Q v - ι Q w * (ι Q u * ι Q v)) := by
    rw [hvw, mul_sub, ← Algebra.commutes, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    rw [← mul_assoc, huw, sub_mul, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      mul_assoc]
  calc
    ι Q u * ι Q v * ι Q w - ι Q w * (ι Q u * ι Q v)
        = ι Q u * (ι Q v * ι Q w) - ι Q w * (ι Q u * ι Q v) := by rw [mul_assoc]
    _ = QuadraticMap.polar Q v w • ι Q u -
          (QuadraticMap.polar Q u w • ι Q v - ι Q w * (ι Q u * ι Q v)) -
          ι Q w * (ι Q u * ι Q v) := by rw [h1]
    _ = QuadraticMap.polar Q v w • ι Q u - QuadraticMap.polar Q u w • ι Q v := by abel

/-- Infinitesimal Lie-algebra action of the Clifford bivector `u ∧ v` on a vector `w`
produces the infinitesimal orthogonal rotation `(polar Q v w) • u - (polar Q u w) • v`. -/
theorem bivector_vector_lie_action {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (Q : QuadraticForm R M) [Invertible (2 : R)] (u v w : M) :
    wedgeBivector Q u v * ι Q w - ι Q w * wedgeBivector Q u v =
      QuadraticMap.polar Q v w • ι Q u - QuadraticMap.polar Q u w • ι Q v := by
  unfold wedgeBivector antiPart
  have hcomm : ι Q w * ⅟(2 : CliffordAlgebra Q) = ⅟(2 : CliffordAlgebra Q) * ι Q w := by
    change ι Q w * algebraMap R (CliffordAlgebra Q) (⅟(2 : R)) =
      algebraMap R (CliffordAlgebra Q) (⅟(2 : R)) * ι Q w
    exact (Algebra.commutes (⅟(2 : R)) (ι Q w)).symm
  have h1 : ι Q u * ι Q v * ι Q w - ι Q w * (ι Q u * ι Q v) =
      QuadraticMap.polar Q v w • ι Q u - QuadraticMap.polar Q u w • ι Q v :=
    clifford_triple_commutator Q u v w
  have h2 : ι Q v * ι Q u * ι Q w - ι Q w * (ι Q v * ι Q u) =
      -(QuadraticMap.polar Q v w • ι Q u - QuadraticMap.polar Q u w • ι Q v) := by
    rw [clifford_triple_commutator Q v u w]
    abel
  have hmul2 :
      (⅟(2 : CliffordAlgebra Q) * (ι Q u * ι Q v - ι Q v * ι Q u)) * ι Q w -
        ι Q w * (⅟(2 : CliffordAlgebra Q) * (ι Q u * ι Q v - ι Q v * ι Q u)) =
      ⅟(2 : CliffordAlgebra Q) *
        ((ι Q u * ι Q v * ι Q w - ι Q w * (ι Q u * ι Q v)) -
          (ι Q v * ι Q u * ι Q w - ι Q w * (ι Q v * ι Q u))) := by
    rw [mul_assoc, ← mul_assoc (ι Q w) (⅟(2 : CliffordAlgebra Q)), hcomm, mul_assoc, ← mul_sub]
    congr 1
    noncomm_ring
  rw [hmul2, h1, h2, sub_neg_eq_add]
  have htwo : ∀ z : CliffordAlgebra Q,
      ⅟(2 : CliffordAlgebra Q) * (z + z) = z := by
    intro z
    rw [← two_mul, ← mul_assoc, invOf_mul_self, one_mul]
  exact htwo _

/-- Commutator of two orthogonal bivectors sharing a generator `v` yields the `Q v`-scaled
bivector Lie bracket `[u ∧ v, v ∧ w] = (2 * Q v) • (u ∧ w)`. -/
theorem bivector_commutator_orthogonal {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (Q : QuadraticForm R M) [Invertible (2 : R)] (u v w : M)
    (huv : QuadraticMap.polar Q u v = 0)
    (hvw : QuadraticMap.polar Q v w = 0)
    (huw : QuadraticMap.polar Q u w = 0) :
    wedgeBivector Q u v * wedgeBivector Q v w - wedgeBivector Q v w * wedgeBivector Q u v =
      (2 * Q v) • wedgeBivector Q u w := by
  have h_uv_anti : ι Q v * ι Q u = -(ι Q u * ι Q v) :=
    clifford_orthogonal_vectors_anticommute Q u v huv
  have h_vw_anti : ι Q w * ι Q v = -(ι Q v * ι Q w) :=
    clifford_orthogonal_vectors_anticommute Q v w hvw
  have h_uw_anti : ι Q w * ι Q u = -(ι Q u * ι Q w) :=
    clifford_orthogonal_vectors_anticommute Q u w huw
  have hBuv : wedgeBivector Q u v = ι Q u * ι Q v := by
    unfold wedgeBivector antiPart
    rw [h_uv_anti, sub_neg_eq_add, ← two_mul, ← mul_assoc, invOf_mul_self, one_mul]
  have hBvw : wedgeBivector Q v w = ι Q v * ι Q w := by
    unfold wedgeBivector antiPart
    rw [h_vw_anti, sub_neg_eq_add, ← two_mul, ← mul_assoc, invOf_mul_self, one_mul]
  have hBuw : wedgeBivector Q u w = ι Q u * ι Q w := by
    unfold wedgeBivector antiPart
    rw [h_uw_anti, sub_neg_eq_add, ← two_mul, ← mul_assoc, invOf_mul_self, one_mul]
  have hvsq : ι Q v * ι Q v = algebraMap R (CliffordAlgebra Q) (Q v) :=
    clifford_square_eq_quadratic_form Q v
  have hterm1 : (ι Q u * ι Q v) * (ι Q v * ι Q w) = Q v • (ι Q u * ι Q w) := by
    calc
      (ι Q u * ι Q v) * (ι Q v * ι Q w)
          = ι Q u * (ι Q v * ι Q v) * ι Q w := by noncomm_ring
      _ = ι Q u * algebraMap R (CliffordAlgebra Q) (Q v) * ι Q w := by rw [hvsq]
      _ = (algebraMap R (CliffordAlgebra Q) (Q v) * ι Q u) * ι Q w := by
            rw [← Algebra.commutes (Q v) (ι Q u)]
      _ = Q v • (ι Q u * ι Q w) := by
            rw [mul_assoc, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  have hterm2 : (ι Q v * ι Q w) * (ι Q u * ι Q v) = -(Q v • (ι Q u * ι Q w)) := by
    calc
      (ι Q v * ι Q w) * (ι Q u * ι Q v)
          = ι Q v * (ι Q w * ι Q u) * ι Q v := by noncomm_ring
      _ = ι Q v * (-(ι Q u * ι Q w)) * ι Q v := by rw [h_uw_anti]
      _ = -(ι Q v * ι Q u * (ι Q w * ι Q v)) := by noncomm_ring
      _ = -(ι Q v * ι Q u * (-(ι Q v * ι Q w))) := by rw [h_vw_anti]
      _ = (ι Q v * ι Q u) * (ι Q v * ι Q w) := by noncomm_ring
      _ = (-(ι Q u * ι Q v)) * (ι Q v * ι Q w) := by rw [h_uv_anti]
      _ = -((ι Q u * ι Q v) * (ι Q v * ι Q w)) := by noncomm_ring
      _ = -(Q v • (ι Q u * ι Q w)) := by rw [hterm1]
  rw [hBuv, hBvw, hBuw, hterm1, hterm2, sub_neg_eq_add, ← two_smul R, smul_smul]

/-- Explicit noncommutativity witness in `Mat2R` for the real Clifford/Pauli generators. -/
theorem mat2R_sigmaZ_sigmaX_noncomm : sigmaZ * sigmaX ≠ sigmaX * sigmaZ := by
  intro h
  have h01 := congrArg (fun M : Mat2R => M 0 1) h
  norm_num [sigmaZ, sigmaX, Matrix.mul_apply, Fin.sum_univ_two] at h01

/-- Spinor `2π` double-cover sign flip (`expRotor B (θ + 2π) = -expRotor B θ`) cancels
under the quadratic vector sandwich transformation. -/
theorem clifford_two_pi_spinor_sign_flip {V : Type*} [AddCommGroup V] [Module ℝ V]
    {Q : QuadraticForm ℝ V} (B x : CliffordAlgebra Q) (θ : ℝ) :
    expRotor B (θ + 2 * Real.pi) = -expRotor B θ ∧
      expRotor B (θ + 2 * Real.pi) * x *
          CliffordAlgebra.reverse (expRotor B (θ + 2 * Real.pi)) =
        expRotor B θ * x * CliffordAlgebra.reverse (expRotor B θ) :=
  ⟨expRotor_add_two_pi B θ, expRotor_add_two_pi_sandwich B x θ⟩

/-- Contrast with exterior algebra: decomposable exterior blades square to zero, whereas
Clifford orthogonal bivectors square to `-(Q u * Q v)`. -/
theorem exterior_blade_vs_clifford_bivector {V : Type*} [AddCommGroup V] [Module ℝ V]
    (Q : QuadraticForm ℝ V) (u v : V) (horth : QuadraticMap.polar Q u v = 0) :
    ExteriorAlgebra.ιMulti ℝ 2 ![u, v] * ExteriorAlgebra.ιMulti ℝ 2 ![u, v] = 0 ∧
      (ι Q u * ι Q v) ^ 2 = algebraMap ℝ (CliffordAlgebra Q) (-(Q u * Q v)) :=
  ⟨decomposable_exterior_blade_square_zero ℝ 1 ![u, v],
   clifford_product_sq_eq_neg_quadratic_product_of_orthogonal Q u v horth⟩

end CliffordQuotientSplit

/-! ## Section 2: Spinor Bilinears as Equivariant Quadratic Momentum Maps (`[kernel_verified]`, `[accepted_limited_scope]`) -/

section SpinorBilinearMomentum

/-- Rank-1 density projection `ψ ψᴴ` of a finite complex spinor `ψ : Fin n → ℂ`. -/
def densityProj {n : ℕ} (ψ : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => ψ i * star (ψ j)

/-- Spinor bilinear observable `⟨ψ, Γ ψ⟩ = ψᴴ Γ ψ`. -/
def spinorBilinear {n : ℕ} (Γ : Matrix (Fin n) (Fin n) ℂ) (ψ : Fin n → ℂ) : ℂ :=
  star ψ ⬝ᵥ (Γ *ᵥ ψ)

/-- Quadratic momentum map `J : ℂⁿ → ℂᵏ`, `J_a(ψ) = ⟨ψ, Γ_a ψ⟩`. -/
def spinorMomentum {k n : ℕ} (Γ : Fin k → Matrix (Fin n) (Fin n) ℂ) (ψ : Fin n → ℂ) :
    Fin k → ℂ :=
  fun a => spinorBilinear (Γ a) ψ

/-- `±1` spinor sign ambiguity cancels in the density projector `(-ψ)(-ψ)ᴴ = ψ ψᴴ`. -/
theorem densityProj_neg {n : ℕ} (ψ : Fin n → ℂ) :
    densityProj (-ψ) = densityProj ψ := by
  ext i j
  simp [densityProj]

/-- `±1` spinor sign ambiguity cancels in the quadratic momentum map `J(-ψ) = J(ψ)`. -/
theorem spinorMomentum_neg {k n : ℕ} (Γ : Fin k → Matrix (Fin n) (Fin n) ℂ) (ψ : Fin n → ℂ) :
    spinorMomentum Γ (-ψ) = spinorMomentum Γ ψ := by
  ext a
  simp [spinorMomentum, spinorBilinear, dotProduct, mulVec]

/-- Global `U(1)` phase invariance: `c * star c = 1` implies `densityProj (c • ψ) = densityProj ψ`. -/
theorem densityProj_u1_invariant {n : ℕ} {c : ℂ} (hc : star c * c = 1) (ψ : Fin n → ℂ) :
    densityProj (c • ψ) = densityProj ψ := by
  ext i j
  simp only [densityProj, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, star_mul']
  calc
    (c * ψ i) * (star c * star (ψ j)) = (star c * c) * (ψ i * star (ψ j)) := by ring
    _ = ψ i * star (ψ j) := by rw [hc, one_mul]

/-- Global `U(1)` phase invariance of `spinorMomentum`. -/
theorem spinorMomentum_u1_invariant {k n : ℕ} (Γ : Fin k → Matrix (Fin n) (Fin n) ℂ)
    {c : ℂ} (hc : star c * c = 1) (ψ : Fin n → ℂ) :
    spinorMomentum Γ (c • ψ) = spinorMomentum Γ ψ := by
  ext a
  simp only [spinorMomentum, spinorBilinear, dotProduct, mulVec, Pi.star_apply,
    Pi.smul_apply, smul_eq_mul, star_mul']
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  calc
    (star c * star (ψ i)) * (Γ a i j * (c * ψ j))
        = (star c * c) * (star (ψ i) * (Γ a i j * ψ j)) := by ring
    _ = star (ψ i) * (Γ a i j * ψ j) := by rw [hc, one_mul]

/-- Pairing identity `⟨ψ, Γ ψ⟩ = Tr(Γ · ψ ψᴴ)`. -/
theorem spinorBilinear_eq_trace_densityProj {n : ℕ}
    (Γ : Matrix (Fin n) (Fin n) ℂ) (ψ : Fin n → ℂ) :
    spinorBilinear Γ ψ = (Γ * densityProj ψ).trace := by
  simp only [spinorBilinear, densityProj, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    dotProduct, mulVec, Matrix.of_apply, Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- `GL(n, ℂ)` / `U(n)` equivariance of the rank-1 density projection:
`densityProj (U *ᵥ ψ) = U * densityProj ψ * Uᴴ`. -/
theorem densityProj_unitary_equivariant {n : ℕ}
    (U : Matrix (Fin n) (Fin n) ℂ) (ψ : Fin n → ℂ) :
    densityProj (U *ᵥ ψ) = U * densityProj ψ * Uᴴ := by
  ext i j
  simp only [densityProj, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    mulVec, dotProduct, star_sum, star_mul']
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  refine Finset.sum_congr rfl fun k _ => by ring

/-- `U(n)`-equivariance of the quadratic momentum map:
`J_a(U ψ) = Tr((Uᴴ Γ_a U) · ψ ψᴴ)`. -/
theorem spinorMomentum_unitary_equivariant {k n : ℕ}
    (Γ : Fin k → Matrix (Fin n) (Fin n) ℂ) (U : Matrix (Fin n) (Fin n) ℂ)
    (ψ : Fin n → ℂ) (a : Fin k) :
    spinorMomentum Γ (U *ᵥ ψ) a = ((Uᴴ * Γ a * U) * densityProj ψ).trace := by
  dsimp [spinorMomentum]
  rw [spinorBilinear_eq_trace_densityProj, densityProj_unitary_equivariant]
  calc
    (Γ a * (U * densityProj ψ * Uᴴ)).trace
        = ((Γ a * U) * (densityProj ψ * Uᴴ)).trace := by simp only [Matrix.mul_assoc]
    _ = ((densityProj ψ * Uᴴ) * (Γ a * U)).trace := Matrix.trace_mul_comm _ _
    _ = (densityProj ψ * (Uᴴ * Γ a * U)).trace := by simp only [Matrix.mul_assoc]
    _ = ((Uᴴ * Γ a * U) * densityProj ψ).trace := Matrix.trace_mul_comm _ _

/-- Hermiticity of `densityProj ψ`. -/
theorem densityProj_hermitian {n : ℕ} (ψ : Fin n → ℂ) :
    (densityProj ψ)ᴴ = densityProj ψ := by
  ext i j
  simp [densityProj, mul_comm]

/-- Rank-1 Fierz idempotence of normalized `densityProj ψ`: `ψᴴ ψ = 1 → (ψ ψᴴ)^2 = ψ ψᴴ`. -/
theorem densityProj_idem_of_norm_one {n : ℕ} {ψ : Fin n → ℂ} (hnorm : star ψ ⬝ᵥ ψ = 1) :
    densityProj ψ * densityProj ψ = densityProj ψ := by
  ext i j
  simp only [densityProj, Matrix.mul_apply, Matrix.of_apply]
  calc
    ∑ k, (ψ i * star (ψ k)) * (ψ k * star (ψ j))
        = (ψ i * star (ψ j)) * ∑ k, star (ψ k) * ψ k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
    _ = (ψ i * star (ψ j)) * (star ψ ⬝ᵥ ψ) := rfl
    _ = ψ i * star (ψ j) := by rw [hnorm, mul_one]

/-- Connection to `IdempotentProjector.IsIdempotent`. -/
theorem densityProj_isIdempotent_of_norm_one {n : ℕ} {ψ : Fin n → ℂ} (hnorm : star ψ ⬝ᵥ ψ = 1) :
    IsIdempotent (densityProj ψ) :=
  densityProj_idem_of_norm_one hnorm

/-- Bridge to `GradedNullconeDaviauFierzBridge`: both `(-1)` spinor sign flips and unitary
vector gauge actions preserve the Daviau–Fierz chiral bilinears. -/
theorem chiralSpinor_sign_flip_and_gauge_invariance
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : Uᴴ * U = 1) (ψ : ChiralDiracSpinor) :
    let negOne : Matrix (Fin 2) (Fin 2) ℂ := -(1 : Matrix (Fin 2) (Fin 2) ℂ)
    (fierzScalar (vectorGaugeAct negOne ψ) = fierzScalar ψ) ∧
      (fierzPseudoscalar (vectorGaugeAct negOne ψ) = fierzPseudoscalar ψ) ∧
      (kreinProbDensity (vectorGaugeAct negOne ψ) = kreinProbDensity ψ) ∧
      (chiralAxialDensity (vectorGaugeAct negOne ψ) = chiralAxialDensity ψ) ∧
      (fierzScalar (vectorGaugeAct U ψ) = fierzScalar ψ) ∧
      (fierzPseudoscalar (vectorGaugeAct U ψ) = fierzPseudoscalar ψ) ∧
      (kreinProbDensity (vectorGaugeAct U ψ) = kreinProbDensity ψ) ∧
      (chiralAxialDensity (vectorGaugeAct U ψ) = chiralAxialDensity ψ) := by
  intro negOne
  have hnegU : negOneᴴ * negOne = 1 := by
    simp [negOne]
  have h1 := daviau_vector_su2_preserves_chiral_pairing negOne hnegU ψ
  have h2 := daviau_vector_su2_preserves_chiral_pairing U hU ψ
  exact ⟨h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2, h2.2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2⟩

end SpinorBilinearMomentum

/-! ## Section 3: Lie–Poisson Foliation into Coadjoint / Isocasimir / Isoentropic Leaves
(`[kernel_verified]`, `[accepted_limited_scope]`, `[bucket_3_open_debt]`) -/

section LiePoissonFoliation

/-- Unitary coadjoint conjugation `Ad*_U ρ = U ρ Uᴴ`. -/
def unitaryConj {n : ℕ} (U ρ : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  U * ρ * Uᴴ

/-- Powers commute with unitary conjugation: `(U ρ Uᴴ)^k = U ρ^k Uᴴ` for `k ≥ 1`. -/
theorem unitaryConj_pow_succ {n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ} (hU : Uᴴ * U = 1)
    (ρ : Matrix (Fin n) (Fin n) ℂ) :
    ∀ k : ℕ, (unitaryConj U ρ) ^ (k + 1) = unitaryConj U (ρ ^ (k + 1))
  | 0 => by simp [unitaryConj]
  | k + 1 => by
      rw [pow_succ, unitaryConj_pow_succ hU ρ k]
      unfold unitaryConj
      calc
        (U * ρ ^ (k + 1) * Uᴴ) * (U * ρ * Uᴴ)
            = U * ρ ^ (k + 1) * (Uᴴ * U) * ρ * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = U * ρ ^ (k + 1) * 1 * ρ * Uᴴ := by rw [hU]
        _ = U * (ρ ^ (k + 1) * ρ) * Uᴴ := by simp only [Matrix.mul_one, Matrix.mul_assoc]
        _ = U * ρ ^ (k + 2) * Uᴴ := by rw [← pow_succ]

/-- Unitary coadjoint invariance of all trace Casimirs `Tr(ρ^k)`, determinant, and
characteristic polynomial (`[accepted_limited_scope]` for finite `Fin n` matrices). -/
theorem casimirTracePow_unitary_invariant {n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ}
    (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1) (ρ : Matrix (Fin n) (Fin n) ℂ) :
    (∀ k : ℕ, ((unitaryConj U ρ) ^ k).trace = (ρ ^ k).trace) ∧
      (unitaryConj U ρ).det = ρ.det ∧
      (unitaryConj U ρ).charpoly = ρ.charpoly := by
  refine ⟨?_, ?_, ?_⟩
  · intro k
    cases k with
    | zero => simp
    | succ m =>
        rw [unitaryConj_pow_succ hUl]
        unfold unitaryConj
        calc
          (U * ρ ^ (m + 1) * Uᴴ).trace
              = (Uᴴ * (U * ρ ^ (m + 1))).trace := Matrix.trace_mul_comm (U * ρ ^ (m + 1)) Uᴴ
          _ = ((Uᴴ * U) * ρ ^ (m + 1)).trace := by simp only [Matrix.mul_assoc]
          _ = (ρ ^ (m + 1)).trace := by rw [hUl, Matrix.one_mul]
  · unfold unitaryConj
    rw [Matrix.det_mul, Matrix.det_mul, mul_assoc, mul_comm ρ.det Uᴴ.det, ← mul_assoc,
      ← Matrix.det_mul, hUr, Matrix.det_one, one_mul]
  · unfold unitaryConj
    calc
      (U * ρ * Uᴴ).charpoly = (Uᴴ * (U * ρ)).charpoly := Matrix.charpoly_mul_comm _ _
      _ = ((Uᴴ * U) * ρ).charpoly := by simp only [Matrix.mul_assoc]
      _ = ρ.charpoly := by rw [hUl, Matrix.one_mul]

/-- Spectral von Neumann entropy `S(p) = - ∑ i, p_i log(p_i)` (with `0 * log 0 = 0`).
General operator-algebraic `Tr(ρ log ρ)` on Type II/III factors remains `[bucket_3_open_debt]`. -/
def spectralVonNeumannEntropy {n : ℕ} (p : Fin n → ℝ) : ℝ :=
  - ∑ i, p i * Real.log (p i)

/-- Spectral von Neumann entropy is invariant under eigenvalue permutations. -/
theorem spectralVonNeumannEntropy_perm_invariant {n : ℕ} (p : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) :
    spectralVonNeumannEntropy (p ∘ σ) = spectralVonNeumannEntropy p := by
  unfold spectralVonNeumannEntropy
  congr 1
  exact Equiv.sum_comp σ (fun i => p i * Real.log (p i))

/-- Nonnegativity of spectral von Neumann entropy for sub-stochastic weights `0 ≤ p i ≤ 1`. -/
theorem spectralVonNeumannEntropy_nonneg {n : ℕ} {p : Fin n → ℝ}
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) :
    0 ≤ spectralVonNeumannEntropy p := by
  unfold spectralVonNeumannEntropy
  rw [neg_nonneg]
  refine Finset.sum_nonpos fun i _ => ?_
  rcases hp i with ⟨h0, h1⟩
  rcases eq_or_lt_of_le h0 with hzero | hpos
  · rw [← hzero]
    simp
  · exact mul_nonpos_of_nonneg_of_nonpos h0 (Real.log_nonpos hpos.le h1)

/-- Spectral orbit invariance: if two real diagonal spectra `p, q : Fin n → ℝ` lie on the
same unitary coadjoint orbit (more generally, share the same characteristic polynomial on a
unitary orbit `ρ' = U diag(p) Uᴴ`), then all polynomial Casimirs `Tr(ρ'^k)` and
`spectralVonNeumannEntropy` are preserved. -/
theorem unitary_diag_orbit_entropy_invariant {n : ℕ} {U V : Matrix (Fin n) (Fin n) ℂ}
    (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1)
    (hVl : Vᴴ * V = 1) (hVr : V * Vᴴ = 1)
    (p q : Fin n → ℝ)
    (horbit : unitaryConj U (Matrix.diagonal (fun i => (p i : ℂ))) =
      unitaryConj V (Matrix.diagonal (fun i => (q i : ℂ)))) :
    (∀ k : ℕ,
      ((unitaryConj U (Matrix.diagonal (fun i => (p i : ℂ)))) ^ k).trace =
        ((Matrix.diagonal (fun i => (p i : ℂ))) ^ k).trace) ∧
      spectralVonNeumannEntropy q = spectralVonNeumannEntropy p := by
  refine ⟨(casimirTracePow_unitary_invariant hUl hUr _).1, ?_⟩
  have hchar :
      (Matrix.diagonal (fun i => (q i : ℂ))).charpoly =
        (Matrix.diagonal (fun i => (p i : ℂ))).charpoly := by
    have hUchar := (casimirTracePow_unitary_invariant hUl hUr
      (Matrix.diagonal (fun i => (p i : ℂ)))).2.2
    have hVchar := (casimirTracePow_unitary_invariant hVl hVr
      (Matrix.diagonal (fun i => (q i : ℂ)))).2.2
    rw [← hVchar, ← horbit, hUchar]
  rw [Matrix.charpoly_diagonal, Matrix.charpoly_diagonal] at hchar
  have hroots := congrArg Polynomial.roots hchar
  have hroots_fn : ∀ r : Fin n → ℝ,
      (∏ i : Fin n, (Polynomial.X - Polynomial.C (r i : ℂ))).roots =
        Multiset.map (fun i => (r i : ℂ)) Finset.univ.val := by
    intro r
    rw [Polynomial.roots_prod]
    · simp [Polynomial.roots_X_sub_C]
    · exact Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero (r i : ℂ)
  rw [hroots_fn q, hroots_fn p] at hroots
  have hmap_re := congrArg (Multiset.map Complex.re) hroots
  simp only [Multiset.map_map, Function.comp_def, Complex.ofReal_re] at hmap_re
  unfold spectralVonNeumannEntropy
  congr 1
  have hsum : ∀ r : Fin n → ℝ,
      (∑ i : Fin n, r i * Real.log (r i)) =
        (Multiset.map (fun x => x * Real.log x) (Multiset.map r Finset.univ.val)).sum := by
    intro r
    rw [Multiset.map_map]
    rfl
  rw [hsum q, hsum p, hmap_re]

/-- Linearized Lie–Poisson bracket `{F, G}(μ) = Tr(μ [dF, dG])` on `M_n(ℂ)`. -/
def liePoissonBracket {n : ℕ} (dF dG μ : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  (μ * (dF * dG - dG * dF)).trace

/-- Skew-symmetry of the Lie–Poisson bracket: `{F, G}(μ) = - {G, F}(μ)`. -/
theorem liePoissonBracket_skew {n : ℕ} (dF dG μ : Matrix (Fin n) (Fin n) ℂ) :
    liePoissonBracket dF dG μ = -liePoissonBracket dG dF μ := by
  unfold liePoissonBracket
  rw [← Matrix.trace_neg, ← Matrix.mul_neg]
  congr 2
  abel

/-- Any Casimir differential `dC` commuting with `μ` (`μ * dC = dC * μ`) lies in the
kernel of the Lie–Poisson bracket: `{C, G}(μ) = 0`. -/
theorem liePoissonBracket_casimir_zero {n : ℕ} {dC dG μ : Matrix (Fin n) (Fin n) ℂ}
    (hcomm : μ * dC = dC * μ) :
    liePoissonBracket dC dG μ = 0 := by
  unfold liePoissonBracket
  rw [Matrix.mul_sub, Matrix.trace_sub, ← Matrix.mul_assoc, hcomm]
  have hcyc : (dC * μ * dG).trace = (μ * (dG * dC)).trace := by
    calc
      (dC * μ * dG).trace = ((dC * μ) * dG).trace := rfl
      _ = (dG * (dC * μ)).trace := Matrix.trace_mul_comm _ _
      _ = ((dG * dC) * μ).trace := by simp only [Matrix.mul_assoc]
      _ = (μ * (dG * dC)).trace := Matrix.trace_mul_comm _ _
  rw [hcyc, sub_self]

/-- Polynomial trace Casimirs `C_k(μ) = Tr(μ^k)` have differential `k • μ^(k-1)` commuting
with `μ`, hence `{C_k, G}(μ) = 0`. -/
theorem liePoissonBracket_tracePow_casimir_zero {n : ℕ} (k m : ℕ)
    (dG μ : Matrix (Fin n) (Fin n) ℂ) :
    liePoissonBracket ((k : ℂ) • μ ^ m) dG μ = 0 := by
  refine liePoissonBracket_casimir_zero ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, ← pow_succ', ← pow_succ]

/-- Infinitesimal Heisenberg / Lie–Poisson commutator flow preserves all trace powers:
`Tr(ρ^m [H, ρ]) = 0`. -/
theorem commutator_flow_preserves_trace_pow {n : ℕ}
    (H ρ : Matrix (Fin n) (Fin n) ℂ) (m : ℕ) :
    (ρ ^ m * (H * ρ - ρ * H)).trace = 0 := by
  rw [Matrix.mul_sub, Matrix.trace_sub]
  have hcyc : (ρ ^ m * (H * ρ)).trace = (ρ ^ m * (ρ * H)).trace := by
    calc
      (ρ ^ m * (H * ρ)).trace = ((ρ ^ m * H) * ρ).trace := by simp only [Matrix.mul_assoc]
      _ = (ρ * (ρ ^ m * H)).trace := Matrix.trace_mul_comm _ _
      _ = ((ρ * ρ ^ m) * H).trace := by simp only [Matrix.mul_assoc]
      _ = ((ρ ^ m * ρ) * H).trace := by rw [← pow_succ, ← pow_succ']
      _ = (ρ ^ m * (ρ * H)).trace := by simp only [Matrix.mul_assoc]
  rw [hcyc, sub_self]

end LiePoissonFoliation

/-! ## Section 4: Conservation vs. Leaf-Crossing Metriplectic / Clifford Split (`[kernel_verified]`) -/

section MetriplecticCliffordSplit

open scoped Matrix.Norms.Operator

/-- Skew-symmetric generator `massJ` (`J^2 = -1`, `Jᵀ = -J`) vs. symmetric boost generator
`sigmaZ` (`Z^2 = +1`, `Zᵀ = Z`). -/
theorem skew_vs_symm_generator_squares :
    massJ * massJ = -(1 : Mat2R) ∧ massJᵀ = -massJ ∧
      sigmaZ * sigmaZ = (1 : Mat2R) ∧ sigmaZᵀ = sigmaZ := by
  rcases pauli_real_relations with ⟨hzT, _, hjT, hz2, _, hj2, _⟩
  exact ⟨hj2, hjT, hz2, hzT⟩

private lemma massJ_sq_eq_neg_one : massJ ^ 2 = -(1 : Mat2R) := by
  rw [sq]
  exact skew_vs_symm_generator_squares.1

/-- Closed-form orthogonal rotation `exp(t • massJ) = cos t • 1 + sin t • massJ` satisfies
`U * Uᵀ = 1` and `Uᵀ * U = 1` for all `t : ℝ`. -/
theorem exp_skew_massJ_orthogonal (t : ℝ) :
    let U := NormedSpace.exp (t • massJ)
    U * Uᵀ = 1 ∧ Uᵀ * U = 1 := by
  intro U
  have hU : U = Real.cos t • (1 : Mat2R) + Real.sin t • massJ :=
    exp_of_sq_eq_neg_one massJ massJ_sq_eq_neg_one t
  have hUT : Uᵀ = Real.cos t • (1 : Mat2R) - Real.sin t • massJ := by
    rw [hU, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul,
      Matrix.transpose_one, skew_vs_symm_generator_squares.2.1, smul_neg, sub_eq_add_neg]
  have hmul :
      (Real.cos t • (1 : Mat2R) + Real.sin t • massJ) *
          (Real.cos t • (1 : Mat2R) - Real.sin t • massJ) = 1 := by
    rw [add_mul, mul_sub, mul_sub]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul, Matrix.mul_one,
      skew_vs_symm_generator_squares.1, smul_neg]
    trans (Real.cos t ^ 2 + Real.sin t ^ 2) • (1 : Mat2R)
    · rw [mul_comm (Real.sin t) (Real.cos t), sq, sq]
      module
    · rw [Real.cos_sq_add_sin_sq, one_smul]
  have hmul' :
      (Real.cos t • (1 : Mat2R) - Real.sin t • massJ) *
          (Real.cos t • (1 : Mat2R) + Real.sin t • massJ) = 1 := by
    rw [sub_mul, mul_add, mul_add]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul, Matrix.mul_one,
      skew_vs_symm_generator_squares.1, smul_neg]
    trans (Real.cos t ^ 2 + Real.sin t ^ 2) • (1 : Mat2R)
    · rw [mul_comm (Real.sin t) (Real.cos t), sq, sq]
      module
    · rw [Real.cos_sq_add_sin_sq, one_smul]
  refine ⟨?_, ?_⟩
  · rw [hUT, hU]
    exact hmul
  · rw [hUT, hU]
    exact hmul'

/-- Orthogonal conservative flow generated by `massJ` preserves all trace powers `(ρ^k).trace`,
and in particular the purity `(ρ^2).trace`. -/
theorem orthogonal_flow_preserves_trace_pow (t : ℝ) (ρ : Mat2R) :
    let U := NormedSpace.exp (t • massJ)
    (∀ k : ℕ, ((U * ρ * Uᵀ) ^ k).trace = (ρ ^ k).trace) ∧
      ((U * ρ * Uᵀ) ^ 2).trace = (ρ ^ 2).trace := by
  intro U
  have hOT := (exp_skew_massJ_orthogonal t).2
  have hpow : ∀ k : ℕ, (U * ρ * Uᵀ) ^ (k + 1) = U * ρ ^ (k + 1) * Uᵀ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [pow_succ, ih]
        calc
          (U * ρ ^ (k + 1) * Uᵀ) * (U * ρ * Uᵀ)
              = U * ρ ^ (k + 1) * (Uᵀ * U) * ρ * Uᵀ := by simp only [Matrix.mul_assoc]
          _ = U * ρ ^ (k + 1) * 1 * ρ * Uᵀ := by rw [hOT]
          _ = U * (ρ ^ (k + 1) * ρ) * Uᵀ := by simp only [Matrix.mul_one, Matrix.mul_assoc]
          _ = U * ρ ^ (k + 2) * Uᵀ := by rw [← pow_succ]
  have hall : ∀ k : ℕ, ((U * ρ * Uᵀ) ^ k).trace = (ρ ^ k).trace := by
    intro k
    cases k with
    | zero => simp
    | succ m =>
        rw [hpow m]
        calc
          (U * ρ ^ (m + 1) * Uᵀ).trace
              = (Uᵀ * (U * ρ ^ (m + 1))).trace := Matrix.trace_mul_comm (U * ρ ^ (m + 1)) Uᵀ
          _ = ((Uᵀ * U) * ρ ^ (m + 1)).trace := by simp only [Matrix.mul_assoc]
          _ = (ρ ^ (m + 1)).trace := by rw [hOT, Matrix.one_mul]
  exact ⟨hall, hall 2⟩

/-- Conservative orthogonal flow preserves purity `Tr(ρ^2)` and coincides with
`FiniteMatrixTomitaPolar.expAdFlow massJ (-t) ρ`. -/
theorem orthogonal_flow_preserves_trace_sq (t : ℝ) (ρ : Mat2R) :
    let U := NormedSpace.exp (t • massJ)
    ((U * ρ * Uᵀ) ^ 2).trace = (ρ ^ 2).trace ∧
      U * ρ * Uᵀ = expAdFlow massJ (-t) ρ := by
  intro U
  refine ⟨(orthogonal_flow_preserves_trace_pow t ρ).2, ?_⟩
  have hU : U = Real.cos t • (1 : Mat2R) + Real.sin t • massJ :=
    exp_of_sq_eq_neg_one massJ massJ_sq_eq_neg_one t
  have hUT : Uᵀ = Real.cos t • (1 : Mat2R) - Real.sin t • massJ := by
    rw [hU, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul,
      Matrix.transpose_one, skew_vs_symm_generator_squares.2.1, smul_neg, sub_eq_add_neg]
  have hneg : NormedSpace.exp ((-t) • massJ) = Real.cos t • (1 : Mat2R) - Real.sin t • massJ := by
    have h := exp_of_sq_eq_neg_one massJ massJ_sq_eq_neg_one (-t)
    rw [Real.cos_neg, Real.sin_neg, neg_smul (Real.sin t) massJ, ← sub_eq_add_neg] at h
    exact h
  unfold expAdFlow
  rw [neg_neg]
  have hL : U * ρ * Uᵀ =
      (Real.cos t • (1 : Mat2R) + Real.sin t • massJ) * ρ *
        (Real.cos t • (1 : Mat2R) - Real.sin t • massJ) := by
    rw [hUT, hU]
  have hR : NormedSpace.exp (t • massJ) * ρ * NormedSpace.exp ((-t) • massJ) =
      (Real.cos t • (1 : Mat2R) + Real.sin t • massJ) * ρ *
        (Real.cos t • (1 : Mat2R) - Real.sin t • massJ) := by
    erw [show NormedSpace.exp (t • massJ) = U from rfl, hU, hneg]
  exact hL.trans hR.symm

/-- Exact closed-form purity of the normalized hyperbolic boost state `boostState t`
generated by the symmetric Clifford operator `sigmaZ`. -/
theorem boostState_purity (t : ℝ) :
    (boostState t * boostState t).trace =
      (Real.exp (2 * t) + Real.exp (-2 * t)) / (Real.exp t + Real.exp (-t)) ^ 2 := by
  have hden_pos : 0 < Real.exp t + Real.exp (-t) := by positivity
  have hden_ne : Real.exp t + Real.exp (-t) ≠ 0 := hden_pos.ne'
  rw [boostState, trace_exp_boost, exp_boost_matrix]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  have htr :
      (!![Real.exp t, 0; 0, Real.exp (-t)] * !![Real.exp t, 0; 0, Real.exp (-t)] : Mat2R).trace =
        Real.exp (2 * t) + Real.exp (-2 * t) := by
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.mul_apply,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    have h1 : Real.exp t * Real.exp t = Real.exp (2 * t) := by
      rw [← Real.exp_add, two_mul]
    have h2 : Real.exp (-t) * Real.exp (-t) = Real.exp (-2 * t) := by
      rw [← Real.exp_add]
      congr 1
      ring
    linarith [h1, h2]
  rw [htr]
  field_simp [hden_ne]

/-- At `t = 0`, `boostState 0` is the maximally mixed state with purity `1 / 2`. -/
theorem boostState_purity_zero :
    (boostState 0 * boostState 0).trace = 1 / 2 := by
  rw [boostState_purity]
  norm_num

/-- Strict isoentropic leaf crossing: for any `t ≠ 0`, the symmetric hyperbolic boost
generator `sigmaZ` strictly increases the purity `Tr((boostState t)^2)` above `1 / 2`. -/
theorem boostState_purity_strict_leaf_crossing {t : ℝ} (ht : t ≠ 0) :
    1 / 2 < (boostState t * boostState t).trace := by
  rw [boostState_purity]
  have hden_pos : 0 < Real.exp t + Real.exp (-t) := by positivity
  have hne : Real.exp t - Real.exp (-t) ≠ 0 := by
    intro h
    have heq : Real.exp t = Real.exp (-t) := sub_eq_zero.mp h
    have ht_eq : t = -t := Real.exp_injective heq
    exact ht (by linarith)
  have hsq_pos : 0 < (Real.exp t - Real.exp (-t)) ^ 2 := sq_pos_of_ne_zero hne
  have h1 : Real.exp (2 * t) = Real.exp t ^ 2 := by
    rw [sq, ← Real.exp_add, two_mul]
  have h2 : Real.exp (-2 * t) = Real.exp (-t) ^ 2 := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [h1, h2, lt_div_iff₀ (sq_pos_of_pos hden_pos)]
  linarith [hsq_pos]

/-- Bridge between `boostState t` and the logistic / hyperbolic tangent coordinates
from `PrimeParityLogit`. -/
theorem boostState_logistic_tanh_readout (t : ℝ) :
    boostState t 0 0 = logistic (2 * t) ∧
      2 * boostState t 0 0 - 1 = Real.tanh t := by
  refine ⟨boostState_00 t, ?_⟩
  rw [boostState_00 t, two_mul_logistic_sub_one]
  congr 1
  ring

/-- Orthogonal complement projection onto `(ℝ · massJ)^⊥` with respect to the
Hilbert–Schmidt inner product `FiniteMatrixTomitaPolar.hsInner`. -/
def perpMassJ (x : Mat2R) : Mat2R :=
  x - (hsInner massJ x / hsInner massJ massJ) • massJ

private theorem hsInner_massJ_massJ : hsInner massJ massJ = 2 := by
  rw [hsInner_self_eq_sum_sq]
  norm_num [massJ, Fin.sum_univ_two]

private theorem perpMassJ_massJ : perpMassJ massJ = 0 := by
  unfold perpMassJ
  rw [hsInner_massJ_massJ]
  simp

private theorem perpMassJ_one : perpMassJ (1 : Mat2R) = 1 := by
  unfold perpMassJ
  have h0 : hsInner massJ (1 : Mat2R) = 0 := by
    unfold hsInner
    norm_num [massJ, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  rw [h0, zero_div, zero_smul, sub_zero]

/-- Nontrivial symmetric metric bracket on `Mat2R`:
Jordan product of `massJ`-orthogonal projections `(x, y) ↦ jordanProduct (perpMassJ x) (perpMassJ y)`. -/
def cliffordMetric (x y : Mat2R) : Mat2R :=
  jordanProduct (perpMassJ x) (perpMassJ y)

theorem cliffordMetric_symm (x y : Mat2R) :
    cliffordMetric x y = cliffordMetric y x :=
  jordanProduct_comm (perpMassJ x) (perpMassJ y)

theorem cliffordMetric_massJ_right (x : Mat2R) :
    cliffordMetric x massJ = 0 := by
  unfold cliffordMetric
  rw [perpMassJ_massJ]
  simp [jordanProduct]

theorem cliffordMetric_massJ_left (x : Mat2R) :
    cliffordMetric massJ x = 0 := by
  rw [cliffordMetric_symm, cliffordMetric_massJ_right]

/-- Nontrivial `MetriplecticCore.MetriplecticSystem` on `Mat2R` with skew Hamiltonian `massJ ≠ 0`
and central Entropy `1 ≠ 0` (avoiding `commutatorAnticommutatorSystem`). -/
def cliffordMetriplecticSystem : MetriplecticSystem Mat2R where
  poisson := InfoGeometry.Canonical.MetriplecticCore.commutator
  poisson_skew := commutator_skew
  metric := cliffordMetric
  metric_symm := cliffordMetric_symm
  Hamiltonian := massJ
  Entropy := (1 : Mat2R)
  hamiltonian_conserved := cliffordMetric_massJ_right
  entropy_casimir := fun x => by
    unfold InfoGeometry.Canonical.MetriplecticCore.commutator
    simp

/-- Corresponding nontrivial `Topology.Metriplectic.MetriplecticStructure` on `Mat2R`. -/
def cliffordMetriplecticStructure : MetriplecticStructure Mat2R where
  poisson := InfoGeometry.Canonical.MetriplecticCore.commutator
  metric := cliffordMetric
  poisson_anti_symm := commutator_skew
  metric_symm := cliffordMetric_symm
  poisson_self_zero := fun f => by
    unfold InfoGeometry.Canonical.MetriplecticCore.commutator
    simp
  H := massJ
  S := (1 : Mat2R)
  metric_H_left_zero := cliffordMetric_massJ_left
  poisson_S_left_zero := fun f => by
    unfold InfoGeometry.Canonical.MetriplecticCore.commutator
    simp

/-- Full nontriviality and conservation vs. leaf-crossing separation theorem for
`cliffordMetriplecticSystem` and `cliffordMetriplecticStructure`:
- `H = massJ ≠ 0`, `S = 1 ≠ 0`, `H ≠ S`,
- conservative Poisson channel is nontrivial (`poisson sigmaX H = -2 • sigmaZ ≠ 0`),
- dissipative metric channel is strictly nonzero (`metric S S = 1 ≠ 0`),
- Hamiltonian evolution vanishes (`totalEvolution H = 0`, `leibniz H H = 0`),
- Entropy evolution is purely metric (`totalEvolution S = 1`, `leibniz S x = metric S x`). -/
theorem cliffordMetriplectic_nontrivial_split (x : Mat2R) :
    cliffordMetriplecticSystem.Hamiltonian ≠ 0 ∧
      cliffordMetriplecticSystem.Entropy ≠ 0 ∧
      cliffordMetriplecticSystem.Hamiltonian ≠ cliffordMetriplecticSystem.Entropy ∧
      cliffordMetriplecticSystem.poisson sigmaX cliffordMetriplecticSystem.Hamiltonian ≠ 0 ∧
      cliffordMetriplecticSystem.metric
        cliffordMetriplecticSystem.Entropy cliffordMetriplecticSystem.Entropy ≠ 0 ∧
      totalEvolution cliffordMetriplecticStructure cliffordMetriplecticStructure.H = 0 ∧
      totalEvolution cliffordMetriplecticStructure cliffordMetriplecticStructure.S = 1 ∧
      cliffordMetriplecticSystem.leibniz
        cliffordMetriplecticSystem.Hamiltonian cliffordMetriplecticSystem.Hamiltonian = 0 ∧
      cliffordMetriplecticSystem.leibniz cliffordMetriplecticSystem.Entropy x =
        cliffordMetriplecticSystem.metric cliffordMetriplecticSystem.Entropy x := by
  have hH0 : cliffordMetriplecticSystem.Hamiltonian ≠ 0 := by
    intro h
    have h01 := congrArg (fun M : Mat2R => M 0 1) h
    norm_num [cliffordMetriplecticSystem, massJ] at h01
  have hS0 : cliffordMetriplecticSystem.Entropy ≠ 0 := one_ne_zero
  have hHS : cliffordMetriplecticSystem.Hamiltonian ≠ cliffordMetriplecticSystem.Entropy := by
    intro h
    have h00 := congrArg (fun M : Mat2R => M 0 0) h
    norm_num [cliffordMetriplecticSystem, massJ] at h00
  have hPoiss : cliffordMetriplecticSystem.poisson sigmaX cliffordMetriplecticSystem.Hamiltonian ≠ 0 := by
    intro h
    have h00 := congrArg (fun M : Mat2R => M 0 0) h
    norm_num [cliffordMetriplecticSystem, InfoGeometry.Canonical.MetriplecticCore.commutator,
      sigmaX, massJ, Matrix.mul_apply, Fin.sum_univ_two] at h00
  have hMetSS : cliffordMetric (1 : Mat2R) (1 : Mat2R) = (1 : Mat2R) := by
    unfold cliffordMetric jordanProduct
    rw [perpMassJ_one]
    simp only [Matrix.one_mul]
    rw [← two_smul ℝ (1 : Mat2R), smul_smul]
    norm_num
  have hMetSS_ne :
      cliffordMetriplecticSystem.metric
        cliffordMetriplecticSystem.Entropy cliffordMetriplecticSystem.Entropy ≠ 0 := by
    change cliffordMetric (1 : Mat2R) (1 : Mat2R) ≠ 0
    rw [hMetSS]
    exact one_ne_zero
  have hEvH : totalEvolution cliffordMetriplecticStructure cliffordMetriplecticStructure.H = 0 :=
    energy_conservation cliffordMetriplecticStructure
  have hEvS : totalEvolution cliffordMetriplecticStructure cliffordMetriplecticStructure.S = 1 := by
    rw [entropy_evolution cliffordMetriplecticStructure]
    exact hMetSS
  have hLeibHH : cliffordMetriplecticSystem.leibniz
      cliffordMetriplecticSystem.Hamiltonian cliffordMetriplecticSystem.Hamiltonian = 0 :=
    MetriplecticSystem.leibniz_H_H_eq_zero cliffordMetriplecticSystem (by
      change InfoGeometry.Canonical.MetriplecticCore.commutator massJ massJ = 0
      unfold InfoGeometry.Canonical.MetriplecticCore.commutator
      simp)
  have hLeibSx : cliffordMetriplecticSystem.leibniz cliffordMetriplecticSystem.Entropy x =
      cliffordMetriplecticSystem.metric cliffordMetriplecticSystem.Entropy x :=
    MetriplecticSystem.leibniz_entropy_eq_metric_right cliffordMetriplecticSystem
      cliffordMetriplecticSystem.poisson_entropy_zero_right x
  exact ⟨hH0, hS0, hHS, hPoiss, hMetSS_ne, hEvH, hEvS, hLeibHH, hLeibSx⟩

/-- Bridge to `SU11MetriplecticCoadjointOrbit`: symplectic hyperboloid leaf invariant
and skew-symmetric Poincaré bracket on the disk leaf. -/
theorem su11_leaf_and_poincare_bridge (rho : ℝ) (z : ℂ) (hz : Complex.normSq z ≠ 1)
    (df_dz df_dzc dH_dz dH_dzc : ℂ) :
    (J1 rho z) ^ 2 - (J2 rho z) ^ 2 - (J3 rho z) ^ 2 = (rho : ℂ) ^ 2 ∧
      poincarePoissonBracket rho df_dz df_dzc dH_dz dH_dzc =
        -poincarePoissonBracket rho dH_dz dH_dzc df_dz df_dzc :=
  ⟨casimir_hyperboloid_identity rho z hz,
   poincarePoissonBracket_skew rho df_dz df_dzc dH_dz dH_dzc⟩

end MetriplecticCliffordSplit

end InfoGeometry.Clifford.CliffordQuadraticMomentumLeaves
