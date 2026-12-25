/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Algebraic.GoldstoneThoulessValatinDrazin
import InfoGeometry.Canonical.DrazinMoorePenrosePartition
import InfoGeometry.Synthesis.GoldstoneThoulessValatinBakamjianBridge
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import InfoGeometry.Quantum.RealJordanFlow
import InfoGeometry.Twistor.InfinityTwistor
import InfoGeometry.Twistor.RealInfinityTwistor
import InfoGeometry.Twistor.TwistorKinematicTensor
import InfoGeometry.Twistor.TwistorConstituentKinematics
import InfoGeometry.Twistor.TwoTwistorGramMass
import InfoGeometry.Twistor.RealInfinityMatrixPencil
import InfoGeometry.Twistor.RealInfinityMatrixPencilBridge
import InfoGeometry.Twistor.TwoTwistorInfinityBlocks
import InfoGeometry.Canonical.Cl55InfinityWittBoundary
import InfoGeometry.Clifford.Cl55Matrix32SpinLieEquiv
import InfoGeometry.Algebra.SquareZeroPairDeformation
import Mathlib.Algebra.Polynomial.AlgebraMap

set_option autoImplicit false

/-!
# Core–Radical Partition Bridge (Drazin vs. Moore–Penrose)

This module packages the abstract core/radical projector partition induced by an
`Index2Drazin` witness, connects it to symplectic orthogonality for
`SymplecticIndex2Drazin`, and records the explicit Moore–Penrose failure on a
canonical `2 × 2` Jordan block.

## Sharp Scope Boundary
The flat infinity twistor `I² = 0` (contrasting with the cosmological-constant
sector `Λ ≠ 0`, `I² = -(Λ/3) I`) and the nuclear QRPA nilpotent radical
`N_rad² = 0` share the same index-2 nilpotent algebraic class. This module does
**not** claim a literal physical isomorphism between spacetime infinity twistors
`I_{αβ}` and nuclear QRPA radical operators `N_rad` without an explicit
intertwiner map.
-/

namespace InfoGeometry.PartitionBridge

open scoped Matrix
open InfoGeometry.Algebraic.GoldstoneThoulessValatinDrazin

/-- Abstract commuting complementary core/radical partition of an endomorphism `M`. -/
structure CoreRadicalPartition (𝕜 : Type*) [CommRing 𝕜] (V : Type*)
    [AddCommGroup V] [Module 𝕜 V] where
  M : Module.End 𝕜 V
  P_core : Module.End 𝕜 V
  Q_rad : Module.End 𝕜 V
  sum_id : P_core + Q_rad = LinearMap.id
  disjoint : P_core.comp Q_rad = 0 ∧ Q_rad.comp P_core = 0
  comm_M : P_core.comp M = M.comp P_core ∧ Q_rad.comp M = M.comp Q_rad

namespace CoreRadicalPartition

variable {𝕜 : Type*} [CommRing 𝕜] {V : Type*} [AddCommGroup V] [Module 𝕜 V]

/-- Idempotency of the core projector derived from `P_core + Q_rad = id` and `P_core Q_rad = 0`. -/
lemma P_core_idem (P : CoreRadicalPartition 𝕜 V) : P.P_core.comp P.P_core = P.P_core := by
  calc P.P_core.comp P.P_core
      = P.P_core.comp P.P_core + P.P_core.comp P.Q_rad := by rw [P.disjoint.1, add_zero]
    _ = P.P_core.comp (P.P_core + P.Q_rad) := (LinearMap.comp_add _ _ _).symm
    _ = P.P_core.comp LinearMap.id := by rw [P.sum_id]
    _ = P.P_core := LinearMap.comp_id _

/-- Idempotency of the radical projector derived from `P_core + Q_rad = id` and `Q_rad P_core = 0`. -/
lemma Q_rad_idem (P : CoreRadicalPartition 𝕜 V) : P.Q_rad.comp P.Q_rad = P.Q_rad := by
  calc P.Q_rad.comp P.Q_rad
      = P.Q_rad.comp P.P_core + P.Q_rad.comp P.Q_rad := by rw [P.disjoint.2, zero_add]
    _ = P.Q_rad.comp (P.P_core + P.Q_rad) := (LinearMap.comp_add _ _ _).symm
    _ = P.Q_rad.comp LinearMap.id := by rw [P.sum_id]
    _ = P.Q_rad := LinearMap.comp_id _

/-- Canonical `CoreRadicalPartition` induced by an index-at-most-two Drazin package. -/
def ofIndex2Drazin (D : Index2Drazin 𝕜 V) : CoreRadicalPartition 𝕜 V where
  M := D.M
  P_core := D.Pcore
  Q_rad := D.Qrad
  sum_id := D.Pcore_add_Qrad
  disjoint := ⟨D.Pcore_comp_Qrad, D.Qrad_comp_Pcore⟩
  comm_M := ⟨D.Pcore_comp_M, D.Qrad_comp_M⟩

end CoreRadicalPartition

/-- Constructive Trap T17 witness for `CoreRadicalPartition ℝ ℝ`. -/
def CoreRadicalPartition.trivialReal : CoreRadicalPartition ℝ ℝ :=
  CoreRadicalPartition.ofIndex2Drazin Index2Drazin.trivialReal

/-- Symplectic orthogonality between the core and radical ranges of a partition. -/
def IsSymplecticallyOrthogonal {𝕜 : Type*} [CommRing 𝕜] {V : Type*}
    [AddCommGroup V] [Module 𝕜 V]
    (ω : V →ₗ[𝕜] V →ₗ[𝕜] 𝕜) (P : CoreRadicalPartition 𝕜 V) : Prop :=
  ∀ x y : V, ω (P.P_core x) (P.Q_rad y) = 0

/-- Every `SymplecticIndex2Drazin` induces a symplectically orthogonal core/radical partition. -/
theorem symplectic_orthogonality_bridge {𝕜 : Type*} [CommRing 𝕜] {V : Type*}
    [AddCommGroup V] [Module 𝕜 V] (S : SymplecticIndex2Drazin 𝕜 V) :
    IsSymplecticallyOrthogonal S.ω (CoreRadicalPartition.ofIndex2Drazin S.toIndex2Drazin) :=
  fun x y => S.ω_Pcore_Qrad x y

/-- Moore--Penrose range projection `J J⁺` is Hermitian and idempotent yet fails to
    commute with `J = jordan2 μ` whenever `μ ≠ 0`, so it does not induce a commuting
    core/radical partition. -/
theorem moorePenrose_partition_failure (μ : ℝ) (hμ : μ ≠ 0) :
    let J := jordan2 μ
    let P_mp := jordan2 μ * jordan2MP μ
    P_mp * P_mp = P_mp ∧ P_mpᴴ = P_mp ∧ J * P_mp ≠ P_mp * J := by
  intro J P_mp
  have hmp := jordan2_moorePenrose_witness μ hμ
  have hvs := jordan2_moorePenrose_vs_drazin μ hμ
  refine ⟨?_, ?_, hvs.2.2.2⟩
  · calc P_mp * P_mp
        = (jordan2 μ * jordan2MP μ) * (jordan2 μ * jordan2MP μ) := rfl
      _ = (jordan2 μ * jordan2MP μ * jordan2 μ) * jordan2MP μ := by noncomm_ring
      _ = jordan2 μ * jordan2MP μ := by rw [hmp.aba_eq_a]
  · exact hmp.ab_adj_eq

/-- Power commutation from commutation (wrapping `Commute.pow_left`). -/
theorem comm_pow_of_comm {M : Type*} [Monoid M] {x y : M}
    (hxy : x * y = y * x) (n : ℕ) :
    x ^ n * y = y * x ^ n :=
  (Commute.pow_left hxy n).eq

/-- Right power commutation from commutation (wrapping `Commute.pow_right`). -/
theorem comm_pow_right_of_comm {M : Type*} [Monoid M] {x y : M}
    (hxy : x * y = y * x) (n : ℕ) :
    x * y ^ n = y ^ n * x :=
  (Commute.pow_right hxy n).eq

/-- Any finite `𝕜`-linear combination of powers of `x` commutes with `y` whenever `x * y = y * x`. -/
theorem comm_finset_sum_pow_of_comm {𝕜 R : Type*} [CommSemiring 𝕜] [Semiring R]
    [Algebra 𝕜 R] {x y : R} (hxy : x * y = y * x) (s : Finset ℕ) (c : ℕ → 𝕜) :
    (∑ k ∈ s, c k • x ^ k) * y = y * (∑ k ∈ s, c k • x ^ k) := by
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, comm_pow_of_comm hxy k]

/-- Any polynomial `Polynomial.aeval x p` commutes with `y` whenever `x * y = y * x`. -/
theorem comm_aeval_of_comm {𝕜 R : Type*} [CommSemiring 𝕜] [Semiring R]
    [Algebra 𝕜 R] {x y : R} (hxy : x * y = y * x) (p : Polynomial 𝕜) :
    Polynomial.aeval x p * y = y * Polynomial.aeval x p := by
  rw [Polynomial.aeval_eq_sum_range]
  exact comm_finset_sum_pow_of_comm hxy (Finset.range (p.natDegree + 1)) (fun k => p.coeff k)

/-- Every finite truncation of the real exponential series of `t • x` commutes with `y`
whenever `x * y = y * x`. -/
theorem comm_exp_series_trunc_of_comm {R : Type*} [Ring R] [Algebra ℝ R]
    {x y : R} (hxy : x * y = y * x) (t : ℝ) (N : ℕ) :
    (∑ k ∈ Finset.range N, (Nat.factorial k : ℝ)⁻¹ • (t • x) ^ k) * y =
      y * (∑ k ∈ Finset.range N, (Nat.factorial k : ℝ)⁻¹ • (t • x) ^ k) := by
  have htx : (t • x) * y = y * (t • x) := by
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hxy]
  exact comm_finset_sum_pow_of_comm htx (Finset.range N) (fun k => (Nat.factorial k : ℝ)⁻¹)

/-- In a topological real algebra, `NormedSpace.exp (t • x)` commutes with `y`
whenever `x * y = y * x`. -/
theorem comm_exp_of_comm {R : Type*} [Ring R] [TopologicalSpace R]
    [IsTopologicalRing R] [T2Space R] [Algebra ℝ R]
    {x y : R} (hxy : x * y = y * x) (t : ℝ) :
    NormedSpace.exp (t • x) * y = y * NormedSpace.exp (t • x) :=
  (Commute.smul_left hxy t).exp_left.eq

private theorem drazin_comm_projection {R : Type*} [Ring R] {A D : R} {k : ℕ}
    (hD : InfoGeometry.Canonical.Drazin.IsDrazinInverse A D k) :
    A * (A * D) = (A * D) * A := by
  calc
    A * (A * D) = A * (D * A) := by rw [hD.comm]
    _ = (A * D) * A := by simp only [mul_assoc]

private theorem drazin_comm_complementaryProjection {R : Type*} [Ring R] {A D : R} {k : ℕ}
    (hD : InfoGeometry.Canonical.Drazin.IsDrazinInverse A D k) :
    A * InfoGeometry.Canonical.Drazin.IsDrazinInverse.complementaryProjection A D =
      InfoGeometry.Canonical.Drazin.IsDrazinInverse.complementaryProjection A D * A := by
  simp only [InfoGeometry.Canonical.Drazin.IsDrazinInverse.complementaryProjection,
    InfoGeometry.Canonical.Drazin.IsDrazinInverse.projection]
  rw [mul_sub, sub_mul, mul_one, one_mul, drazin_comm_projection hD]

/-- For any Drazin index `k`, powers `A ^ n` commute with the Drazin core projector `A * D`. -/
theorem drazin_projection_comm_pow {R : Type*} [Ring R] {A D : R} {k : ℕ}
    (hD : InfoGeometry.Canonical.Drazin.IsDrazinInverse A D k) (n : ℕ) :
    A ^ n * (A * D) = (A * D) * A ^ n :=
  comm_pow_of_comm (drazin_comm_projection hD) n

/-- For any Drazin index `k`, powers `A ^ n` commute with the complementary Drazin
projector `1 - A * D`. -/
theorem drazin_complementaryProjection_comm_pow {R : Type*} [Ring R] {A D : R} {k : ℕ}
    (hD : InfoGeometry.Canonical.Drazin.IsDrazinInverse A D k) (n : ℕ) :
    A ^ n * InfoGeometry.Canonical.Drazin.IsDrazinInverse.complementaryProjection A D =
      InfoGeometry.Canonical.Drazin.IsDrazinInverse.complementaryProjection A D * A ^ n :=
  comm_pow_of_comm (drazin_comm_complementaryProjection hD) n

/-- For any Drazin index `k`, every finite truncation of the exponential series of `t • A`
commutes with the Drazin core projector `A * D`. -/
theorem drazin_projection_comm_exp_series_trunc {R : Type*} [Ring R] [Algebra ℝ R]
    {A D : R} {k : ℕ}
    (hD : InfoGeometry.Canonical.Drazin.IsDrazinInverse A D k) (t : ℝ) (N : ℕ) :
    (∑ j ∈ Finset.range N, (Nat.factorial j : ℝ)⁻¹ • (t • A) ^ j) * (A * D) =
      (A * D) * (∑ j ∈ Finset.range N, (Nat.factorial j : ℝ)⁻¹ • (t • A) ^ j) :=
  comm_exp_series_trunc_of_comm (drazin_comm_projection hD) t N

/-- For any Drazin index `k`, every finite truncation of the exponential series of `t • A`
commutes with the complementary Drazin projector `1 - A * D`. -/
theorem drazin_complementaryProjection_comm_exp_series_trunc {R : Type*} [Ring R] [Algebra ℝ R]
    {A D : R} {k : ℕ}
    (hD : InfoGeometry.Canonical.Drazin.IsDrazinInverse A D k) (t : ℝ) (N : ℕ) :
    (∑ j ∈ Finset.range N, (Nat.factorial j : ℝ)⁻¹ • (t • A) ^ j) *
        InfoGeometry.Canonical.Drazin.IsDrazinInverse.complementaryProjection A D =
      InfoGeometry.Canonical.Drazin.IsDrazinInverse.complementaryProjection A D *
        (∑ j ∈ Finset.range N, (Nat.factorial j : ℝ)⁻¹ • (t • A) ^ j) :=
  comm_exp_series_trunc_of_comm (drazin_comm_complementaryProjection hD) t N

/-- For any Drazin index `k`, `NormedSpace.exp (t • A)` commutes with the Drazin core
projector `A * D` in any topological real algebra. -/
theorem drazin_projection_comm_exp {R : Type*} [Ring R] [TopologicalSpace R]
    [IsTopologicalRing R] [T2Space R] [Algebra ℝ R] {A D : R} {k : ℕ}
    (hD : InfoGeometry.Canonical.Drazin.IsDrazinInverse A D k) (t : ℝ) :
    NormedSpace.exp (t • A) * (A * D) = (A * D) * NormedSpace.exp (t • A) :=
  comm_exp_of_comm (drazin_comm_projection hD) t

/-- For any Drazin index `k`, `NormedSpace.exp (t • A)` commutes with the complementary
Drazin projector `1 - A * D` in any topological real algebra. -/
theorem drazin_complementaryProjection_comm_exp {R : Type*} [Ring R] [TopologicalSpace R]
    [IsTopologicalRing R] [T2Space R] [Algebra ℝ R] {A D : R} {k : ℕ}
    (hD : InfoGeometry.Canonical.Drazin.IsDrazinInverse A D k) (t : ℝ) :
    NormedSpace.exp (t • A) *
        InfoGeometry.Canonical.Drazin.IsDrazinInverse.complementaryProjection A D =
      InfoGeometry.Canonical.Drazin.IsDrazinInverse.complementaryProjection A D *
        NormedSpace.exp (t • A) :=
  comm_exp_of_comm (drazin_comm_complementaryProjection hD) t

/-- Powers of `P.M` commute with the core projector `P.P_core`. -/
theorem CoreRadicalPartition.M_pow_comm_P_core {𝕜 : Type*} [CommRing 𝕜] {V : Type*}
    [AddCommGroup V] [Module 𝕜 V] (P : CoreRadicalPartition 𝕜 V) (n : ℕ) :
    P.M ^ n * P.P_core = P.P_core * P.M ^ n :=
  comm_pow_of_comm P.comm_M.1.symm n

/-- Powers of `P.M` commute with the radical projector `P.Q_rad`. -/
theorem CoreRadicalPartition.M_pow_comm_Q_rad {𝕜 : Type*} [CommRing 𝕜] {V : Type*}
    [AddCommGroup V] [Module 𝕜 V] (P : CoreRadicalPartition 𝕜 V) (n : ℕ) :
    P.M ^ n * P.Q_rad = P.Q_rad * P.M ^ n :=
  comm_pow_of_comm P.comm_M.2.symm n

/-- Polynomials `Polynomial.aeval P.M p` commute with the core projector `P.P_core`. -/
theorem CoreRadicalPartition.aeval_comm_P_core {𝕜 : Type*} [CommRing 𝕜] {V : Type*}
    [AddCommGroup V] [Module 𝕜 V] (P : CoreRadicalPartition 𝕜 V) (p : Polynomial 𝕜) :
    Polynomial.aeval P.M p * P.P_core = P.P_core * Polynomial.aeval P.M p :=
  comm_aeval_of_comm P.comm_M.1.symm p

/-- Polynomials `Polynomial.aeval P.M p` commute with the radical projector `P.Q_rad`. -/
theorem CoreRadicalPartition.aeval_comm_Q_rad {𝕜 : Type*} [CommRing 𝕜] {V : Type*}
    [AddCommGroup V] [Module 𝕜 V] (P : CoreRadicalPartition 𝕜 V) (p : Polynomial 𝕜) :
    Polynomial.aeval P.M p * P.Q_rad = P.Q_rad * Polynomial.aeval P.M p :=
  comm_aeval_of_comm P.comm_M.2.symm p

/-- A Drazin core projector commutes with the generator, hence also with the
matrix exponential of every real multiple of that generator. The conclusion
uses the actual normed matrix exponential; the proof first derives commutation
of `A` with its Drazin projection `A * D`. -/
theorem matrix_drazin_core_projector_commutes_with_exp {n : ℕ}
    (A D : Matrix (Fin n) (Fin n) ℝ)
    (hD : InfoGeometry.Canonical.Drazin.IsDrazinInverse A D 2) (t : ℝ) :
    NormedSpace.exp (t • A) * (A * D) = (A * D) * NormedSpace.exp (t • A) := by
  have hcomm : Commute A (A * D) := by
    calc
      A * (A * D) = A * (D * A) := by rw [hD.comm]
      _ = (A * D) * A := by simp [mul_assoc]
  have hscaled : Commute (t • A) (A * D) := hcomm.smul_left t
  open scoped Matrix.Norms.Operator in
  exact hscaled.exp_left.eq

/-- Degree-one polynomial flow `I + tJ` for the square-zero Jordan witness.
This definition records the finite algebraic flow without asserting an
analytic matrix-exponential identity. -/
def jordan2LinearFlow (μ t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  1 + t • jordan2 μ

/-- The Moore--Penrose range projector for a nonzero length-two Jordan block
fails to commute with its exact degree-one nilpotent flow for every `t ≠ 0`. -/
theorem jordan2_mp_projector_fails_to_commute_with_flow
    (μ t : ℝ) (hμ : μ ≠ 0) (ht : t ≠ 0) :
    jordan2LinearFlow μ t * (jordan2 μ * jordan2MP μ) ≠
      (jordan2 μ * jordan2MP μ) * jordan2LinearFlow μ t := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [jordan2LinearFlow, jordan2, jordan2MP, Matrix.mul_apply,
    Fin.sum_univ_two, mul_inv_cancel₀ hμ] at h01
  rcases h01 with ht0 | hμ0
  · exact ht ht0
  · exact hμ hμ0

/-- The same Moore--Penrose failure holds for the analytic matrix exponential:
on this square-zero Jordan block, `exp(tJ) = I + tJ` exactly. -/
theorem jordan2_mp_projector_fails_to_commute_with_exp
    (μ t : ℝ) (hμ : μ ≠ 0) (ht : t ≠ 0) :
    NormedSpace.exp (t • jordan2 μ) * (jordan2 μ * jordan2MP μ) ≠
      (jordan2 μ * jordan2MP μ) * NormedSpace.exp (t • jordan2 μ) := by
  have hsq : jordan2 μ * jordan2 μ = 0 :=
    (jordan2_moorePenrose_vs_drazin μ hμ).1
  rw [InfoGeometry.Quantum.RealJordanFlow.exp_smul_of_sq_zero (jordan2 μ) hsq t]
  simpa [jordan2LinearFlow] using
    jordan2_mp_projector_fails_to_commute_with_flow μ t hμ ht

/-- In this Jordan witness, the Moore--Penrose range itself remains invariant:
the failure is that its orthogonal complement is not invariant, rather than
leakage out of `im(J)` from an initially projected state. -/
theorem jordan2_mp_projected_range_is_invariant (μ t : ℝ) (hμ : μ ≠ 0) :
    NormedSpace.exp (t • jordan2 μ) * (jordan2 μ * jordan2MP μ) =
      jordan2 μ * jordan2MP μ := by
  have hsq : jordan2 μ * jordan2 μ = 0 :=
    (jordan2_moorePenrose_vs_drazin μ hμ).1
  have hJP : jordan2 μ * (jordan2 μ * jordan2MP μ) = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [jordan2, jordan2MP, Matrix.mul_apply, Fin.sum_univ_two,
        mul_inv_cancel₀ hμ]
  rw [InfoGeometry.Quantum.RealJordanFlow.exp_smul_of_sq_zero (jordan2 μ) hsq t]
  rw [add_mul, one_mul, Matrix.smul_mul, hJP, smul_zero, add_zero]

/-- Explicit Trap T16 non-commutativity witness for `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem mat2_real_noncomm :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A :=
  ⟨jordan2 1, jordan2MP 1, jordan2_real_noncomm⟩

#print axioms CoreRadicalPartition.trivialReal
#print axioms CoreRadicalPartition.ofIndex2Drazin
#print axioms CoreRadicalPartition.P_core_idem
#print axioms CoreRadicalPartition.Q_rad_idem
#print axioms symplectic_orthogonality_bridge
#print axioms moorePenrose_partition_failure
#print axioms matrix_drazin_core_projector_commutes_with_exp
#print axioms jordan2_mp_projector_fails_to_commute_with_flow
#print axioms jordan2_mp_projector_fails_to_commute_with_exp
#print axioms jordan2_mp_projected_range_is_invariant
#print axioms mat2_real_noncomm
#print axioms comm_pow_of_comm
#print axioms comm_pow_right_of_comm
#print axioms comm_finset_sum_pow_of_comm
#print axioms comm_aeval_of_comm
#print axioms comm_exp_series_trunc_of_comm
#print axioms comm_exp_of_comm
#print axioms drazin_projection_comm_pow
#print axioms drazin_complementaryProjection_comm_pow
#print axioms drazin_projection_comm_exp_series_trunc
#print axioms drazin_complementaryProjection_comm_exp_series_trunc
#print axioms drazin_projection_comm_exp
#print axioms drazin_complementaryProjection_comm_exp
#print axioms CoreRadicalPartition.M_pow_comm_P_core
#print axioms CoreRadicalPartition.M_pow_comm_Q_rad
#print axioms CoreRadicalPartition.aeval_comm_P_core
#print axioms CoreRadicalPartition.aeval_comm_Q_rad

/-! ## Section 1: DMP Partition ↔ Index-2 Goldstone Radical Bridge -/

section DMPGoldstoneBridge

open InfoGeometry.Canonical.Drazin
open InfoGeometry.Canonical.DrazinMoorePenrosePartition
open InfoGeometry.Singular.MoorePenrose

/-- Ring/Matrix `[StarRing R]` DMP partition bridge: `dmpInverse A D m` recovers the
    Drazin core projector `P_core = A D` on the left, annihilates the nilpotent radical
    operator `N_rad = A Q_rad` on the right, and is annihilated by `Q_rad` on the left. -/
theorem matrix_dmp_annihilates_Nrad {R : Type*} [Ring R] [StarRing R]
    (A D m : R) (hd : IsDrazinInverse A D 2) (hm : IsMoorePenroseInverse A m) :
    dmpInverse A D m * A = IsDrazinInverse.projection A D ∧
    dmpInverse A D m * (A * IsDrazinInverse.complementaryProjection A D) = 0 ∧
    IsDrazinInverse.complementaryProjection A D * dmpInverse A D m = 0 :=
  ⟨dmp_mul_a_eq_projection hd hm,
   dmp_annihilates_radical_part hd hm,
   complementaryProjection_mul_dmp hd⟩

/-- Abstract `Module.End 𝕜 V` DMP operator `D ∘ M ∘ m` (without `StarRing`). -/
def endDmp {𝕜 : Type*} [CommRing 𝕜] {V : Type*} [AddCommGroup V] [Module 𝕜 V]
    (S : SymplecticIndex2Drazin 𝕜 V) (m : Module.End 𝕜 V) : Module.End 𝕜 V :=
  S.MD.comp (S.M.comp m)

/-- Under an explicit `{1}`-inverse hypothesis `M ∘ m ∘ M = M`, `endDmp S m` recovers
    `P_core` on `M`, annihilates `N_rad`, is killed by `Q_rad`, and is invariant under
    the parabolic Souriau flow `S.parabolicFlow t`. -/
theorem endDmp_properties {𝕜 : Type*} [CommRing 𝕜] {V : Type*} [AddCommGroup V] [Module 𝕜 V]
    (S : SymplecticIndex2Drazin 𝕜 V) (m : Module.End 𝕜 V)
    (hm : S.M.comp (m.comp S.M) = S.M) :
    (endDmp S m).comp S.M = S.Pcore ∧
    (endDmp S m).comp S.Nrad = 0 ∧
    S.Qrad.comp (endDmp S m) = 0 ∧
    ∀ t : 𝕜, (endDmp S m).comp (S.parabolicFlow t) = endDmp S m := by
  have hM : (endDmp S m).comp S.M = S.Pcore := by
    calc (endDmp S m).comp S.M
        = S.MD.comp (S.M.comp (m.comp S.M)) := by
            simp only [endDmp, LinearMap.comp_assoc]
      _ = S.MD.comp S.M := by rw [hm]
      _ = S.M.comp S.MD := S.comm.symm
      _ = S.Pcore := rfl
  have hNrad : (endDmp S m).comp S.Nrad = 0 := by
    calc (endDmp S m).comp S.Nrad
        = ((endDmp S m).comp S.M).comp S.Qrad := by
            change (endDmp S m).comp (S.M.comp S.Qrad) = _
            rw [← LinearMap.comp_assoc]
      _ = S.Pcore.comp S.Qrad := by rw [hM]
      _ = 0 := S.Pcore_comp_Qrad
  have hQrad : S.Qrad.comp (endDmp S m) = 0 := by
    have hQMD : S.Qrad.comp S.MD = 0 := by
      calc S.Qrad.comp S.MD
          = S.Qrad.comp (S.Pcore.comp S.MD) := by rw [S.Pcore_comp_MD]
        _ = (S.Qrad.comp S.Pcore).comp S.MD := (LinearMap.comp_assoc _ _ _).symm
        _ = 0 := by rw [S.Qrad_comp_Pcore, LinearMap.zero_comp]
    calc S.Qrad.comp (endDmp S m)
        = (S.Qrad.comp S.MD).comp (S.M.comp m) := by
            simp only [endDmp, LinearMap.comp_assoc]
      _ = 0 := by rw [hQMD, LinearMap.zero_comp]
  refine ⟨hM, hNrad, hQrad, fun t => ?_⟩
  have hflow : S.parabolicFlow t = LinearMap.id + t • S.Nrad := rfl
  rw [hflow, LinearMap.comp_add, LinearMap.comp_id, LinearMap.comp_smul, hNrad, smul_zero,
    add_zero]

end DMPGoldstoneBridge

/-! ## Section 2: `Λ ↔ Δ` Deformation Dichotomy & Symplectic Invariance -/

section LambdaDeltaDeformation

open InfoGeometry.Canonical.Drazin
open InfoGeometry.Synthesis.GoldstoneThoulessValatinBakamjianBridge
open InfoGeometry.Twistor.RealInfinityMatrixPencil
open InfoGeometry.Canonical.Cl55InfinityWittBoundary
open InfoGeometry.Clifford.Cl55Matrix32SpinLieEquiv
open InfoGeometry.Clifford.Clifford55
open InfoGeometry.Quantum.NeutralKreinMajoranaFrame
open InfoGeometry.Algebra.SquareZeroPairDeformation

/-- Deformed `2 × 2` Goldstone–QRPA block `[[0, κ], [δ, 0]]`, interpolating between the
    invertible/diagonalizable regime (`δ ≠ 0, κ ≠ 0`) and the index-2 nilpotent Goldstone
    limit (`δ = 0`). -/
def deformedGoldstoneBlock (κ δ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, κ; δ, 0]

private lemma isDrazinInverse_of_sq_smul_one {R : Type*} [Ring R] [Algebra ℝ R]
    (X : R) (c : ℝ) (hc : c ≠ 0) (hsq : X * X = c • (1 : R)) :
    IsDrazinInverse X (c⁻¹ • X) 0 := by
  refine IsDrazinInverse.mk ?_ ?_ ?_
  · rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
  · calc (c⁻¹ • X) * X * (c⁻¹ • X)
        = (c⁻¹ * c⁻¹) • ((X * X) * X) := by
            simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, mul_assoc]
      _ = (c⁻¹ * c⁻¹) • ((c • (1 : R)) * X) := by rw [hsq]
      _ = (c⁻¹ * c⁻¹ * c) • X := by
            simp only [Algebra.smul_mul_assoc, one_mul, smul_smul, mul_assoc]
      _ = c⁻¹ • X := by
            rw [mul_assoc, inv_mul_cancel₀ hc, mul_one]
  · rw [pow_zero, zero_add, pow_one, Algebra.mul_smul_comm, hsq, smul_smul,
      inv_mul_cancel₀ hc, one_smul]

/-- **Λ ↔ Δ Deformation Dichotomy**:
    Links the Goldstone block `deformedGoldstoneBlock κ δ`, the real `4 × 4` infinity pencil
    `raisedInfinityMatrix (Λ / 6)`, and the `Cl(5,5) ≃ M₃₂(ℝ)` deformed Witt generator
    `cl55EquivMat32 (deformedInfinityClifford55 δ)` across the nilpotent (`δ = 0`, `Λ = 0`)
    and invertible/Peirce-split (`δ ≠ 0, κ ≠ 0`, `Λ ≠ 0`) regimes. -/
theorem lambda_delta_deformation_dichotomy (κ δ Λ : ℝ) :
    -- (1) Nilpotent limit δ = 0 / Λ = 0
    (deformedGoldstoneBlock κ 0 = tvGoldstoneBlock κ ∧
      deformedGoldstoneBlock κ 0 * deformedGoldstoneBlock κ 0 = 0 ∧
      IsDrazinInverse (deformedGoldstoneBlock κ 0) 0 2 ∧
      raisedInfinityMatrix 0 * raisedInfinityMatrix 0 = 0 ∧
      raisedInfinityMatrix 0 ≠ 0 ∧
      IsDrazinInverse (raisedInfinityMatrix 0) 0 2 ∧
      cl55EquivMat32 (deformedInfinityClifford55 0) *
        cl55EquivMat32 (deformedInfinityClifford55 0) = 0 ∧
      cl55EquivMat32 (deformedInfinityClifford55 0) ≠ 0 ∧
      IsDrazinInverse (cl55EquivMat32 (deformedInfinityClifford55 0)) 0 2) ∧
    -- (2) Invertible / Peirce-split regime δ ≠ 0, κ ≠ 0 / Λ ≠ 0
    (deformedGoldstoneBlock κ δ * deformedGoldstoneBlock κ δ =
        (κ * δ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      (κ ≠ 0 → δ ≠ 0 →
        IsDrazinInverse (deformedGoldstoneBlock κ δ)
          ((κ * δ)⁻¹ • deformedGoldstoneBlock κ δ) 0) ∧
      (0 < κ * δ →
        ∃ P_plus P_minus : Matrix (Fin 2) (Fin 2) ℝ,
          P_plus + P_minus = 1 ∧ P_plus * P_minus = 0 ∧ P_minus * P_plus = 0 ∧
          P_plus * P_plus = P_plus ∧ P_minus * P_minus = P_minus ∧
          deformedGoldstoneBlock κ δ * P_plus = Real.sqrt (κ * δ) • P_plus ∧
          deformedGoldstoneBlock κ δ * P_minus = (-Real.sqrt (κ * δ)) • P_minus) ∧
      (Λ ≠ 0 →
        raisedInfinityMatrix (Λ / 6) * raisedInfinityMatrix (Λ / 6) =
          (-(Λ / 6)) • (1 : DoubledMat4R) ∧
        IsDrazinInverse (raisedInfinityMatrix (Λ / 6))
          ((-(Λ / 6))⁻¹ • raisedInfinityMatrix (Λ / 6)) 0) ∧
      (δ ≠ 0 →
        let X := cl55EquivMat32 (deformedInfinityClifford55 δ)
        X * X = δ • (1 : Matrix (Fin 32) (Fin 32) ℝ) ∧
        IsDrazinInverse X (δ⁻¹ • X) 0)) := by
  have hG0 : deformedGoldstoneBlock κ 0 = tvGoldstoneBlock κ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [deformedGoldstoneBlock, tvGoldstoneBlock]
  have hR0_sq : raisedInfinityMatrix 0 * raisedInfinityMatrix 0 = 0 := raisedInfinityMatrix_flat_sq
  have hR0_drazin : IsDrazinInverse (raisedInfinityMatrix 0) 0 2 := by
    refine IsDrazinInverse.mk (by simp) (by simp) ?_
    rw [show (2 + 1 : ℕ) = 3 by norm_num, pow_succ, pow_two, hR0_sq]
    simp
  have hCl0_sq_raw : infinityClifford55 * infinityClifford55 = 0 := infinityClifford55_sq_zero
  have hCl0_eq : deformedInfinityClifford55 0 = infinityClifford55 := by
    simp [deformedInfinityClifford55]
  have hCl0_mat_sq :
      cl55EquivMat32 (deformedInfinityClifford55 0) *
        cl55EquivMat32 (deformedInfinityClifford55 0) = 0 := by
    rw [hCl0_eq, ← map_mul, hCl0_sq_raw, map_zero]
  have hCl0_ne : cl55EquivMat32 (deformedInfinityClifford55 0) ≠ 0 := by
    intro h
    have hinf : infinityClifford55 = 0 := by
      rw [hCl0_eq] at h
      exact cl55EquivMat32.injective (h.trans (map_zero cl55EquivMat32).symm)
    have hcar := infinity_origin_CAR_clifford
    rw [hinf, zero_mul, mul_zero, add_zero] at hcar
    exact zero_ne_one hcar
  have hCl0_drazin : IsDrazinInverse (cl55EquivMat32 (deformedInfinityClifford55 0)) 0 2 := by
    refine IsDrazinInverse.mk (by simp) (by simp) ?_
    rw [show (2 + 1 : ℕ) = 3 by norm_num, pow_succ, pow_two, hCl0_mat_sq]
    simp
  have hG_sq :
      deformedGoldstoneBlock κ δ * deformedGoldstoneBlock κ δ =
        (κ * δ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [deformedGoldstoneBlock, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  refine ⟨⟨hG0, ?_, ?_, hR0_sq, raisedInfinityMatrix_ne_zero 0, hR0_drazin,
      hCl0_mat_sq, hCl0_ne, hCl0_drazin⟩, hG_sq, ?_, ?_, ?_, ?_⟩
  · rw [hG0]; exact tvGoldstoneBlock_sq_zero κ
  · rw [hG0]; exact tvGoldstoneBlock_drazin_zero κ
  · intro hκ hδ
    exact isDrazinInverse_of_sq_smul_one (deformedGoldstoneBlock κ δ) (κ * δ)
      (mul_ne_zero hκ hδ) hG_sq
  · intro hpos
    have hne : κ * δ ≠ 0 := ne_of_gt hpos
    have hκ : κ ≠ 0 := left_ne_zero_of_mul hne
    let t := Real.sqrt (κ * δ)
    have ht_pos : 0 < t := Real.sqrt_pos.mpr hpos
    have ht_ne : t ≠ 0 := ne_of_gt ht_pos
    have ht_sq : t ^ 2 = κ * δ := Real.sq_sqrt hpos.le
    let u : Matrix (Fin 2) (Fin 2) ℝ := !![0, κ; 0, 0]
    let v : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; κ⁻¹, 0]
    have hu : u * u = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [u, Matrix.mul_apply, Fin.sum_univ_two]
    have hv : v * v = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [v, Matrix.mul_apply, Fin.sum_univ_two]
    have huv : u * v + v * u = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [u, v, mul_inv_cancel₀ hκ, inv_mul_cancel₀ hκ]
    have hdef : deformation u v (t ^ 2) = deformedGoldstoneBlock κ δ := by
      rw [ht_sq]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [deformation, u, v, deformedGoldstoneBlock]
      field_simp [hκ]
    refine ⟨projectorPlus u v t, projectorMinus u v t,
      projectorPlus_add_projectorMinus u v t,
      projectorPlus_mul_projectorMinus u v hu hv huv ht_ne,
      projectorMinus_mul_projectorPlus u v hu hv huv ht_ne,
      projectorPlus_square u v hu hv huv ht_ne,
      projectorMinus_square u v hu hv huv ht_ne,
      ?_, ?_⟩
    · rw [← hdef]
      exact deformation_mul_projectorPlus u v hu hv huv ht_ne
    · rw [← hdef]
      exact deformation_mul_projectorMinus u v hu hv huv ht_ne
  · intro hΛ
    have hΛ6 : -(Λ / 6) ≠ 0 := fun h => hΛ (by linarith)
    have hsq := raisedInfinityMatrix_sq (Λ / 6)
    exact ⟨hsq, isDrazinInverse_of_sq_smul_one _ (-(Λ / 6)) hΛ6 hsq⟩
  · intro hδ X
    have hCl_sq : X * X = δ • (1 : Matrix (Fin 32) (Fin 32) ℝ) := by
      dsimp [X]
      rw [← map_mul, deformedInfinityClifford55_sq δ, AlgEquiv.commutes,
        Algebra.algebraMap_eq_smul_one]
    exact ⟨hCl_sq, isDrazinInverse_of_sq_smul_one X δ hδ hCl_sq⟩

/-- The symplectic form `tvSymplectic2 = !![0, 1; -1, 0]` makes `deformedGoldstoneBlock κ δ`
    infinitesimally symplectic for **every** `(κ, δ)`, and reads off the inverse inertia `κ`
    on `tvGoldstoneQ = ![0, 1]` independently of `δ`. -/
theorem deformedGoldstone_symplectic_pairing_invariant (κ δ : ℝ) :
    tvSymplectic2 * deformedGoldstoneBlock κ δ +
      (deformedGoldstoneBlock κ δ)ᵀ * tvSymplectic2 = 0 ∧
    dotProduct ((deformedGoldstoneBlock κ δ).mulVec tvGoldstoneQ)
      (tvSymplectic2.mulVec tvGoldstoneQ) = κ := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [tvSymplectic2, deformedGoldstoneBlock, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [deformedGoldstoneBlock, tvSymplectic2, tvGoldstoneQ, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]

end LambdaDeltaDeformation

/-! ## Section 3: Shared Index-2 Nilpotent Algebraic Class (`N_rad` and `I_{αβ}`) & T16/T17 Witnesses -/

section TwistorGoldstoneCorrespondence

open InfoGeometry.Canonical.Drazin
open InfoGeometry.Synthesis.GoldstoneThoulessValatinBakamjianBridge
open InfoGeometry.Twistor.RealInfinityMatrixPencil
open InfoGeometry.Twistor.RealInfinityMatrixPencilBridge
open InfoGeometry.Twistor.TwoTwistorInfinityBlocks
open InfoGeometry.Twistor.TwistorKinematicTensor
open InfoGeometry.Twistor.TwistorConstituentKinematics
open InfoGeometry.Twistor.TwoTwistorGramMass
open InfoGeometry.Canonical.Cl55InfinityWittBoundary
open InfoGeometry.Clifford.Cl55Matrix32SpinLieEquiv
open InfoGeometry.Clifford.Clifford55
open InfoGeometry.Quantum.NeutralKreinMajoranaFrame
open InfoGeometry.Twistor.RealTwistorBlockInversion
open InfoGeometry.Twistor.RealTwistorSoldering

/-- Parallel witness packaging representatives of the shared index-2 nilpotent
    algebraic class (`X² = 0`, `X ≠ 0`, `IsDrazinInverse X 0 2`) across:
    1. complex `4 × 4` raised infinity twistor `wittMatrix * infinityLower`,
    2. real `4 × 4` raised infinity twistor `raisedInfinityMatrix 0`,
    3. `Cl(5,5) ≃ M₃₂(ℝ)` infinity Witt generator `cl55EquivMat32 infinityClifford55`,
    4. `2 × 2` Goldstone radical block `tvGoldstoneBlock 1`.
    This records shared algebraic structure without asserting a literal physical
    isomorphism or intertwiner map between spacetime `I_{αβ}` and nuclear QRPA `N_rad`. -/
structure TwistorGoldstoneNilpotentCorrespondence where
  I_complex : Matrix (Fin 4) (Fin 4) ℂ
  I_complex_sq : I_complex * I_complex = 0
  I_complex_ne : I_complex ≠ 0
  I_complex_drazin : IsDrazinInverse I_complex 0 2
  I_real4 : DoubledMat4R
  I_real4_sq : I_real4 * I_real4 = 0
  I_real4_ne : I_real4 ≠ 0
  I_real4_drazin : IsDrazinInverse I_real4 0 2
  I_cl55_mat32 : Matrix (Fin 32) (Fin 32) ℝ
  I_cl55_mat32_sq : I_cl55_mat32 * I_cl55_mat32 = 0
  I_cl55_mat32_ne : I_cl55_mat32 ≠ 0
  I_cl55_mat32_drazin : IsDrazinInverse I_cl55_mat32 0 2
  N_goldstone : Matrix (Fin 2) (Fin 2) ℝ
  N_goldstone_sq : N_goldstone * N_goldstone = 0
  N_goldstone_ne : N_goldstone ≠ 0
  N_goldstone_drazin : IsDrazinInverse N_goldstone 0 2

/-- Constructive Trap T17 parameter-free inhabitant for `TwistorGoldstoneNilpotentCorrespondence`. -/
noncomputable def canonicalTwistorGoldstoneCorrespondence :
    TwistorGoldstoneNilpotentCorrespondence :=
  let Ic : Matrix (Fin 4) (Fin 4) ℂ := wittMatrix * infinityLower
  have hIc_sq : Ic * Ic = 0 := raised_infinity_square_zero
  have hIc_ne : Ic ≠ 0 := by
    intro h
    have h03 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M 0 3) h
    norm_num [Ic, wittMatrix, infinityLower, Matrix.mul_apply, Fin.sum_univ_four] at h03
  have hIc_dr : IsDrazinInverse Ic 0 2 := by
    refine IsDrazinInverse.mk (by simp) (by simp) ?_
    rw [show (2 + 1 : ℕ) = 3 by norm_num, pow_succ, pow_two, hIc_sq]
    simp
  let Ir := raisedInfinityMatrix 0
  have hIr_sq : Ir * Ir = 0 := raisedInfinityMatrix_flat_sq
  have hIr_dr : IsDrazinInverse Ir 0 2 := by
    refine IsDrazinInverse.mk (by simp) (by simp) ?_
    rw [show (2 + 1 : ℕ) = 3 by norm_num, pow_succ, pow_two, hIr_sq]
    simp
  let Icl := cl55EquivMat32 infinityClifford55
  have hIcl_sq : Icl * Icl = 0 := by
    dsimp [Icl]
    rw [← map_mul, infinityClifford55_sq_zero, map_zero]
  have hIcl_ne : Icl ≠ 0 := by
    intro h
    have hinf : infinityClifford55 = 0 :=
      cl55EquivMat32.injective (h.trans (map_zero cl55EquivMat32).symm)
    have hcar := infinity_origin_CAR_clifford
    rw [hinf, zero_mul, mul_zero, add_zero] at hcar
    exact zero_ne_one hcar
  have hIcl_dr : IsDrazinInverse Icl 0 2 := by
    refine IsDrazinInverse.mk (by simp) (by simp) ?_
    rw [show (2 + 1 : ℕ) = 3 by norm_num, pow_succ, pow_two, hIcl_sq]
    simp
  { I_complex := Ic
    I_complex_sq := hIc_sq
    I_complex_ne := hIc_ne
    I_complex_drazin := hIc_dr
    I_real4 := Ir
    I_real4_sq := hIr_sq
    I_real4_ne := raisedInfinityMatrix_ne_zero 0
    I_real4_drazin := hIr_dr
    I_cl55_mat32 := Icl
    I_cl55_mat32_sq := hIcl_sq
    I_cl55_mat32_ne := hIcl_ne
    I_cl55_mat32_drazin := hIcl_dr
    N_goldstone := tvGoldstoneBlock 1
    N_goldstone_sq := tvGoldstoneBlock_sq_zero 1
    N_goldstone_ne := (tvGoldstoneBlock_exact_index_two (κ := 1) one_ne_zero).2
    N_goldstone_drazin := tvGoldstoneBlock_drazin_zero 1 }

noncomputable instance : Inhabited TwistorGoldstoneNilpotentCorrespondence :=
  ⟨canonicalTwistorGoldstoneCorrespondence⟩

/-- **Parallel Inertia–Twistor Evaluation across the Shared Index-2 Nilpotent Class**:
    Packages parallel evaluations of `SymplecticIndex2Drazin` Thouless–Valatin
    inverse inertia `ω(N_rad p, p) = μ` (and its parabolic-flow invariance), the
    real `4 × 4` raised infinity twistor pairing `RealInfinityTwistor.infinityTwistor`,
    and the complex two-twistor invariant mass determinant `|I_{αβ} Z₁^α Z₂^β|² = det(P_{AA'})`
    without asserting a literal physical isomorphism or intertwiner map between
    spacetime `I_{αβ}` and nuclear QRPA `N_rad`. -/
theorem infinityTwistor_drazin_inertia_correspondence
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (S : SymplecticIndex2Drazin ℝ V)
    (q p : V) (μ t : ℝ)
    (hq : S.M q = 0) (hp : S.M p = μ • q) (hω : S.ω q p = 1)
    (z w : TwistorSpace)
    (Z : PairFrame) :
    (S.ω (S.Nrad p) p = μ ∧
      S.ω (S.Nrad (S.parabolicFlow t p)) (S.parabolicFlow t p) = μ) ∧
    (InfoGeometry.Twistor.RealInfinityTwistor.infinityTwistor z w =
        (twistorPlucker z w).p23 ∧
      InfoGeometry.Twistor.RealInfinityTwistor.infinityTwistor z w =
        dotProduct (Sum.elim z.1 z.2)
          (kreinMetric 2 *ᵥ (raisedInfinityMatrix 0 *ᵥ Sum.elim w.1 w.2))) ∧
    (pairMassSq (Z 0) (Z 1) =
        Complex.normSq (InfoGeometry.Twistor.InfinityTwistor.infinityTwistor (Z 0) (Z 1)) ∧
      paperMassSq Z =
        2 * Complex.normSq (InfoGeometry.Twistor.InfinityTwistor.infinityTwistor (Z 0) (Z 1)) ∧
      (paperMassSq Z : ℂ) = 2 * (momentum (Z 0) + momentum (Z 1)).det) := by
  have hS := S.invInertia_contaminated q p μ 0 0 hq hp hω
  have hp_read : S.ω (S.Nrad p) p = μ := by
    simpa using hS.2
  have hflow : S.ω (S.Nrad (S.parabolicFlow t p)) (S.parabolicFlow t p) = μ := by
    rw [S.parabolicFlow_preserves_inertia t p p, hp_read]
  have hR1 : InfoGeometry.Twistor.RealInfinityTwistor.infinityTwistor z w =
      (twistorPlucker z w).p23 :=
    InfoGeometry.Twistor.RealInfinityTwistor.infinityTwistor_eq_p23 z w
  have hR2 : InfoGeometry.Twistor.RealInfinityTwistor.infinityTwistor z w =
      dotProduct (Sum.elim z.1 z.2)
        (kreinMetric 2 *ᵥ (raisedInfinityMatrix 0 *ᵥ Sum.elim w.1 w.2)) := by
    have hp := raisedInfinityMatrix_pairing 0 z w
    simp only [zero_mul, add_zero] at hp
    exact hp.symm
  have hC1 : pairMassSq (Z 0) (Z 1) =
      Complex.normSq (InfoGeometry.Twistor.InfinityTwistor.infinityTwistor (Z 0) (Z 1)) := by
    simp [pairMassSq, spinorMinor, InfoGeometry.Twistor.InfinityTwistor.infinityTwistor]
  refine ⟨⟨hp_read, hflow⟩, ⟨hR1, hR2⟩,
    ⟨hC1, paperMassSq_eq_infinity_normSq Z, paperMassSq_eq_twice_momentum_det Z⟩⟩

/-- Trap T16 non-commutativity witness for `Matrix (Fin 4) (Fin 4) ℝ`. -/
theorem mat4_real_noncomm :
    ∃ A B : Matrix (Fin 4) (Fin 4) ℝ, A * B ≠ B * A :=
  ⟨InfoGeometry.Synthesis.CovariantSouriauBakamjianThomasBridge.mat4E01,
   InfoGeometry.Synthesis.CovariantSouriauBakamjianThomasBridge.mat4E10,
   InfoGeometry.Synthesis.CovariantSouriauBakamjianThomasBridge.mat4R_noncomm_witness⟩

/-- Trap T16 non-commutativity witness for `Matrix (Fin 4) (Fin 4) ℂ`. -/
theorem mat4_complex_noncomm :
    ∃ A B : Matrix (Fin 4) (Fin 4) ℂ, A * B ≠ B * A :=
  ⟨wittMatrix, infinityLower, witt_infinity_noncommuting⟩

/-- Trap T16 non-commutativity witness for `Matrix (Fin 32) (Fin 32) ℝ`. -/
theorem mat32_real_noncomm :
    ∃ A B : Matrix (Fin 32) (Fin 32) ℝ, A * B ≠ B * A :=
  ⟨cl55EquivMat32 (ι55 (e_pos 0)), cl55EquivMat32 (ι55 (e_pos 1)), mat32_noncomm_witness⟩

#print axioms matrix_dmp_annihilates_Nrad
#print axioms endDmp
#print axioms endDmp_properties
#print axioms lambda_delta_deformation_dichotomy
#print axioms deformedGoldstone_symplectic_pairing_invariant
#print axioms canonicalTwistorGoldstoneCorrespondence
#print axioms infinityTwistor_drazin_inertia_correspondence
#print axioms mat4_real_noncomm
#print axioms mat4_complex_noncomm
#print axioms mat32_real_noncomm

end TwistorGoldstoneCorrespondence

end InfoGeometry.PartitionBridge
