/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib
import InfoGeometry.IndexTheory.GradedFredholmWittenBridge
import InfoGeometry.Canonical.ChiralParitySuperalgebra
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.MeanValue
set_option autoImplicit false

noncomputable section

open InfoGeometry.Quantum.SUSYHilbertWittenIndex
open InfoGeometry.IndexTheory.GradedFredholmWittenBridge
open InfoGeometry.OperatorAlgebra.NoncommutativeGradedTrace

namespace InfoGeometry.Quantum.SUSYHilbertWittenIndex.SUSYQuantumSystem

variable {n : ℕ} {ℋ : Type*}
  [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]

/-- The grading subspaces of a finite-dimensional SUSY system form the
2-term Hilbert complex associated to any selected supercharge. -/
def toGradedFredholmComplex
    (sys : SUSYQuantumSystem n ℋ) (i : Fin n) [FiniteDimensional ℂ ℋ] :
    InfoGeometry.IndexTheory.GradedFredholmWittenBridge.GradedFredholmComplex
      sys.bosonicSubspace sys.fermionicSubspace where
  D_pos := sys.superchargeB i
  finDim_ker_pos := by infer_instance
  finDim_ker_neg := by infer_instance

@[simp]
theorem toGradedFredholmComplex_D_pos
    (sys : SUSYQuantumSystem n ℋ) (i : Fin n) [FiniteDimensional ℂ ℋ] :
    (sys.toGradedFredholmComplex i).D_pos = sys.superchargeB i := rfl

@[simp]
theorem toGradedFredholmComplex_D_neg
    (sys : SUSYQuantumSystem n ℋ) (i : Fin n) [FiniteDimensional ℂ ℋ] :
    (sys.toGradedFredholmComplex i).D_neg = sys.superchargeF i := by
  change (sys.superchargeB i).adjoint = sys.superchargeF i
  exact sys.adjoint_superchargeB_eq_superchargeF i

private theorem supercharge_eq_zero_of_hamiltonian_eq_zero
    (sys : SUSYQuantumSystem n ℋ) (i : Fin n) {x : ℋ}
    (hx : sys.H x = 0) : sys.Q i x = 0 := by
  have hnorm : ‖sys.Q i x‖ ^ 2 = 0 := by
    rw [← sys.re_inner_hamiltonian_eq_norm_sq i x, hx]
    simp
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)

private theorem hamiltonian_eq_zero_of_supercharge_eq_zero
    (sys : SUSYQuantumSystem n ℋ) (i : Fin n) {x : ℋ}
    (hx : sys.Q i x = 0) : sys.H x = 0 := by
  rw [sys.hamiltonian_eq_supercharge_sq i, ContinuousLinearMap.comp_apply, hx, map_zero]

/-- Zero-energy bosonic states are exactly the kernel of the restricted
supercharge `Q_i^B`. -/
def zeroBosonicEigenspaceEquivSuperchargeKernel
    (sys : SUSYQuantumSystem n ℋ) (i : Fin n) :
    sys.bosonicEigenspace 0 ≃ₗ[ℂ] LinearMap.ker
      (sys.superchargeB i : sys.bosonicSubspace →ₗ[ℂ] sys.fermionicSubspace) where
  toFun x := by
    let hx := sys.mem_bosonicEigenspace_iff.mp x.2
    refine ⟨⟨x.1, (sys.mem_bosonicSubspace_iff x.1).mpr hx.2⟩, ?_⟩
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    have hH : sys.H x.1 = 0 := by simpa using hx.1
    have hq := sys.supercharge_eq_zero_of_hamiltonian_eq_zero i hH
    simpa using hq
  invFun y := by
    have hyQ : sys.Q i (y.1 : ℋ) = 0 := by
      have hyker := LinearMap.mem_ker.mp y.2
      change sys.superchargeB i y.1 = 0 at hyker
      have hyval := congrArg (fun z : sys.fermionicSubspace => (z : ℋ)) hyker
      rw [sys.superchargeB_apply i y.1] at hyval
      exact hyval
    have hyH := sys.hamiltonian_eq_zero_of_supercharge_eq_zero i hyQ
    have hyK := (sys.mem_bosonicSubspace_iff (y.1 : ℋ)).mp y.1.2
    refine ⟨(y.1 : ℋ), ?_⟩
    rw [sys.mem_bosonicEigenspace_iff]
    constructor
    · simpa using hyH
    · exact hyK
  map_add' x y := by
    apply Subtype.ext
    rfl
  map_smul' c x := by
    apply Subtype.ext
    rfl
  left_inv x := by
    apply Subtype.ext
    rfl
  right_inv y := by
    apply Subtype.ext
    rfl

/-- Zero-energy fermionic states are exactly the kernel of the restricted
supercharge `Q_i^F`. -/
def zeroFermionicEigenspaceEquivSuperchargeKernel
    (sys : SUSYQuantumSystem n ℋ) (i : Fin n) :
    sys.fermionicEigenspace 0 ≃ₗ[ℂ] LinearMap.ker
      (sys.superchargeF i : sys.fermionicSubspace →ₗ[ℂ] sys.bosonicSubspace) where
  toFun x := by
    let hx := sys.mem_fermionicEigenspace_iff.mp x.2
    refine ⟨⟨x.1, (sys.mem_fermionicSubspace_iff x.1).mpr hx.2⟩, ?_⟩
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    have hH : sys.H x.1 = 0 := by simpa using hx.1
    have hq := sys.supercharge_eq_zero_of_hamiltonian_eq_zero i hH
    simpa using hq
  invFun y := by
    have hyQ : sys.Q i (y.1 : ℋ) = 0 := by
      have hyker := LinearMap.mem_ker.mp y.2
      change sys.superchargeF i y.1 = 0 at hyker
      have hyval := congrArg (fun z : sys.bosonicSubspace => (z : ℋ)) hyker
      rw [sys.superchargeF_apply i y.1] at hyval
      exact hyval
    have hyH := sys.hamiltonian_eq_zero_of_supercharge_eq_zero i hyQ
    have hyK := (sys.mem_fermionicSubspace_iff (y.1 : ℋ)).mp y.1.2
    refine ⟨(y.1 : ℋ), ?_⟩
    rw [sys.mem_fermionicEigenspace_iff]
    constructor
    · simpa using hyH
    · exact hyK
  map_add' x y := by
    apply Subtype.ext
    rfl
  map_smul' c x := by
    apply Subtype.ext
    rfl
  left_inv x := by
    apply Subtype.ext
    rfl
  right_inv y := by
    apply Subtype.ext
    rfl

/-- In a finite-dimensional SUSY system, the zero-mode Witten index equals
the Fredholm kernel index of its restricted supercharge. -/
theorem wittenIndex_eq_toGradedFredholmComplex_fredholmIndex
    (sys : SUSYQuantumSystem n ℋ) (i : Fin n) [FiniteDimensional ℂ ℋ] :
    sys.wittenIndex = (sys.toGradedFredholmComplex i).fredholmIndex := by
  change (Module.finrank ℂ (sys.bosonicEigenspace 0) : ℤ) -
      (Module.finrank ℂ (sys.fermionicEigenspace 0) : ℤ) =
    (Module.finrank ℂ (sys.toGradedFredholmComplex i).D_pos.ker : ℤ) -
      (Module.finrank ℂ (sys.toGradedFredholmComplex i).D_neg.ker : ℤ)
  rw [(sys.zeroBosonicEigenspaceEquivSuperchargeKernel i).finrank_eq,
    (sys.zeroFermionicEigenspaceEquivSuperchargeKernel i).finrank_eq,
    sys.toGradedFredholmComplex_D_pos, sys.toGradedFredholmComplex_D_neg]

/-- In finite dimensions the Witten index is the fixed grading-dimension difference. -/
theorem wittenIndex_eq_grading_dimension_difference
    (sys : SUSYQuantumSystem n ℋ) (i : Fin n) [FiniteDimensional ℂ ℋ] :
    sys.wittenIndex =
      (Module.finrank ℂ sys.bosonicSubspace : ℤ) -
        (Module.finrank ℂ sys.fermionicSubspace : ℤ) := by
  rw [sys.wittenIndex_eq_toGradedFredholmComplex_fredholmIndex i]
  exact (sys.toGradedFredholmComplex i).fredholmIndex_eq_finrank_sub

variable {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]

/-- Endomorphisms of a complex Hilbert space, with multiplication given by composition. -/
abbrev HilbertEnd (ℋ : Type*) [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    [CompleteSpace ℋ] := ℋ →L[ℂ] ℋ

/-- The grading involution determined by an orthogonal two-corner split. -/
def parityFromOrthogonalSplit (p₀ p₁ : HilbertEnd ℋ) : HilbertEnd ℋ := p₀ - p₁

/-- The self-adjoint completion of a bounded directed charge. -/
def hermitianCompletion (q : HilbertEnd ℋ) : HilbertEnd ℋ := q + star q

/-- The algebraic supersymmetric Hamiltonian `{q†, q}` of a bounded charge. -/
def directedChargeHamiltonian (q : HilbertEnd ℋ) : HilbertEnd ℋ :=
  NoncommutativeGeometry.directedHamiltonian q

/--
Realize a bounded, corner-directed nilpotent charge as an `N = 1` SUSY system.

The grading is `p₀ - p₁`, the self-adjoint supercharge is `q + q†`, and the
Hamiltonian is `{q†, q}`. This is an algebraic bounded-operator construction;
it makes no spectral-gap, heat-trace, or analytic Fredholm assertion.
-/
def ofDirectedCharge (p₀ p₁ q : HilbertEnd ℋ)
    (hs : NoncommutativeGeometry.IsOrthogonalParitySplit p₀ p₁)
    (hq : NoncommutativeGeometry.IsDirectedCharge p₀ p₁ q) :
    SUSYQuantumSystem 1 ℋ := by
  let Q : HilbertEnd ℋ := hermitianCompletion q
  have hQ_self : IsSelfAdjoint Q := by
    apply ContinuousLinearMap.isSelfAdjoint_iff'.mpr
    rw [← ContinuousLinearMap.star_eq_adjoint]
    change star (q + star q) = q + star q
    simp [add_comm]
  have hQ_odd : Q * (parityFromOrthogonalSplit p₀ p₁) =
      -((parityFromOrthogonalSplit p₀ p₁) * Q) := by
    change (q + star q) * (p₀ - p₁) = -((p₀ - p₁) * (q + star q))
    have hqCorners :=
      NoncommutativeGeometry.directed_charge_corner_laws p₀ p₁ q hs hq
    have hqdagEq := NoncommutativeGeometry.adjoint_mem_reverse_corner p₀ p₁ q hs hq
    have hs' : NoncommutativeGeometry.IsOrthogonalParitySplit p₁ p₀ := by
      rcases hs with ⟨hp₀₂, hp₁₂, hp₀₁, hp₁₀, hsum, hp₀star, hp₁star⟩
      refine ⟨hp₁₂, hp₀₂, hp₁₀, hp₀₁, ?_, hp₁star, hp₀star⟩
      rw [add_comm]
      exact hsum
    have hqdag : NoncommutativeGeometry.IsDirectedCharge p₁ p₀ (star q) := hqdagEq
    have hqdCorners :=
      NoncommutativeGeometry.directed_charge_corner_laws p₁ p₀ (star q) hs' hqdag
    rcases hqCorners with ⟨hp₀q, hqp₁, hp₁q, hqp₀⟩
    rcases hqdCorners with ⟨hp₁qd, hqdp₀, hp₀qd, hqdp₁⟩
    noncomm_ring [hp₀q, hqp₁, hp₁q, hqp₀, hp₁qd, hqdp₀, hp₀qd, hqdp₁]
  have hQ_sq : Q * Q = directedChargeHamiltonian q := by
    change (q + star q) * (q + star q) = star q * q + q * star q
    obtain ⟨hq2, hqd2⟩ :=
      NoncommutativeGeometry.directed_charge_squares_zero p₀ p₁ q hs hq
    noncomm_ring [hq2, hqd2]
  have hK_self : IsSelfAdjoint (parityFromOrthogonalSplit p₀ p₁) := by
    apply ContinuousLinearMap.isSelfAdjoint_iff'.mpr
    rw [← ContinuousLinearMap.star_eq_adjoint]
    change star (p₀ - p₁) = p₀ - p₁
    rcases hs with ⟨_, _, _, _, _, hp₀star, hp₁star⟩
    simp [hp₀star, hp₁star]
  have hK_sq : (parityFromOrthogonalSplit p₀ p₁) ∘L
      (parityFromOrthogonalSplit p₀ p₁) = ContinuousLinearMap.id ℂ ℋ := by
    change (p₀ - p₁) * (p₀ - p₁) = 1
    rcases hs with ⟨hp₀₂, hp₁₂, hp₀₁, hp₁₀, hsum, _, _⟩
    noncomm_ring [hp₀₂, hp₁₂, hp₀₁, hp₁₀, hsum]
  have hQ_star : star Q = Q := by
    have hQadj : Q.adjoint = Q := ContinuousLinearMap.isSelfAdjoint_iff'.mp hQ_self
    simpa only [← ContinuousLinearMap.star_eq_adjoint] using hQadj
  have hH_self : IsSelfAdjoint (directedChargeHamiltonian q) := by
    rw [← hQ_sq]
    apply ContinuousLinearMap.isSelfAdjoint_iff'.mpr
    rw [← ContinuousLinearMap.star_eq_adjoint]
    change star (Q * Q) = Q * Q
    rw [star_mul, hQ_star]
  have hH_even : directedChargeHamiltonian q ∘L parityFromOrthogonalSplit p₀ p₁ =
      parityFromOrthogonalSplit p₀ p₁ ∘L directedChargeHamiltonian q := by
    rw [← hQ_sq]
    change (Q * Q) * (parityFromOrthogonalSplit p₀ p₁) =
      (parityFromOrthogonalSplit p₀ p₁) * (Q * Q)
    calc
      (Q * Q) * (parityFromOrthogonalSplit p₀ p₁) =
          Q * (Q * (parityFromOrthogonalSplit p₀ p₁)) := by rw [mul_assoc]
      _ = Q * (-(parityFromOrthogonalSplit p₀ p₁ * Q)) := by rw [hQ_odd]
      _ = -((Q * parityFromOrthogonalSplit p₀ p₁) * Q) := by rw [mul_neg, mul_assoc]
      _ = -(-(parityFromOrthogonalSplit p₀ p₁ * Q) * Q) := by rw [hQ_odd]
      _ = (parityFromOrthogonalSplit p₀ p₁ * Q) * Q := by simp
      _ = parityFromOrthogonalSplit p₀ p₁ * (Q * Q) := by rw [mul_assoc]
  refine
    { K := parityFromOrthogonalSplit p₀ p₁
      K_selfAdjoint := hK_self
      K_involution := hK_sq
      H := directedChargeHamiltonian q
      H_selfAdjoint := hH_self
      H_even := hH_even
      Q := fun _ => Q
      Q_selfAdjoint := fun _ => hQ_self
      Q_odd := fun _ => by
        change Q * parityFromOrthogonalSplit p₀ p₁ =
          -(parityFromOrthogonalSplit p₀ p₁ * Q)
        exact hQ_odd
      superalgebra := ?_ }
  intro i j
  fin_cases i
  fin_cases j
  change Q * Q + Q * Q = (2 : ℂ) • directedChargeHamiltonian q
  rw [hQ_sq]
  simp only [two_smul, directedChargeHamiltonian,
    NoncommutativeGeometry.directedHamiltonian]

@[simp]
theorem ofDirectedCharge_K (p₀ p₁ q : HilbertEnd ℋ)
    (hs : NoncommutativeGeometry.IsOrthogonalParitySplit p₀ p₁)
    (hq : NoncommutativeGeometry.IsDirectedCharge p₀ p₁ q) :
    (ofDirectedCharge p₀ p₁ q hs hq).K = parityFromOrthogonalSplit p₀ p₁ := rfl

@[simp]
theorem ofDirectedCharge_H (p₀ p₁ q : HilbertEnd ℋ)
    (hs : NoncommutativeGeometry.IsOrthogonalParitySplit p₀ p₁)
    (hq : NoncommutativeGeometry.IsDirectedCharge p₀ p₁ q) :
    (ofDirectedCharge p₀ p₁ q hs hq).H = directedChargeHamiltonian q := rfl

@[simp]
theorem ofDirectedCharge_Q (p₀ p₁ q : HilbertEnd ℋ)
    (hs : NoncommutativeGeometry.IsOrthogonalParitySplit p₀ p₁)
    (hq : NoncommutativeGeometry.IsDirectedCharge p₀ p₁ q) :
    (ofDirectedCharge p₀ p₁ q hs hq).Q 0 = hermitianCompletion q := rfl

/-- The completed self-adjoint charge squares to the constructed Hamiltonian. -/
theorem ofDirectedCharge_Q_sq (p₀ p₁ q : HilbertEnd ℋ)
    (hs : NoncommutativeGeometry.IsOrthogonalParitySplit p₀ p₁)
    (hq : NoncommutativeGeometry.IsDirectedCharge p₀ p₁ q) :
    (ofDirectedCharge p₀ p₁ q hs hq).Q 0 ∘L
        (ofDirectedCharge p₀ p₁ q hs hq).Q 0 =
      (ofDirectedCharge p₀ p₁ q hs hq).H :=
  (ofDirectedCharge p₀ p₁ q hs hq).hamiltonian_eq_supercharge_sq 0 |>.symm

/-- The directed adjoint commutator is the Hamiltonian times the grading, with
the convention `[q†,q] = q†q - qq†` and `K=p₀-p₁`. -/
theorem ofDirectedCharge_adjoint_commutator (p₀ p₁ q : HilbertEnd ℋ)
    (hs : NoncommutativeGeometry.IsOrthogonalParitySplit p₀ p₁)
    (hq : NoncommutativeGeometry.IsDirectedCharge p₀ p₁ q) :
    star q * q - q * star q =
      (ofDirectedCharge p₀ p₁ q hs hq).H ∘L
        (ofDirectedCharge p₀ p₁ q hs hq).K := by
  change star q * q - q * star q =
    directedChargeHamiltonian q * parityFromOrthogonalSplit p₀ p₁
  exact NoncommutativeGeometry.directed_commutator_eq_hamiltonian_mul_parity
    p₀ p₁ q hs hq

/-- The Hamiltonian produced from a directed charge is positive. -/
theorem ofDirectedCharge_H_IsPositive (p₀ p₁ q : HilbertEnd ℋ)
    (hs : NoncommutativeGeometry.IsOrthogonalParitySplit p₀ p₁)
    (hq : NoncommutativeGeometry.IsDirectedCharge p₀ p₁ q) :
    (ofDirectedCharge p₀ p₁ q hs hq).H.IsPositive :=
  ((ofDirectedCharge p₀ p₁ q hs hq).hamiltonian_nonneg).2

/-- In finite dimensions the directed-charge construction reaches the existing
two-term kernel-index bridge without introducing another Hilbert carrier. -/
theorem ofDirectedCharge_wittenIndex_eq_fredholmIndex
    (p₀ p₁ q : HilbertEnd ℋ)
    (hs : NoncommutativeGeometry.IsOrthogonalParitySplit p₀ p₁)
    (hq : NoncommutativeGeometry.IsDirectedCharge p₀ p₁ q)
    [FiniteDimensional ℂ ℋ] :
    (ofDirectedCharge p₀ p₁ q hs hq).wittenIndex =
      ((ofDirectedCharge p₀ p₁ q hs hq).toGradedFredholmComplex 0).fredholmIndex :=
  (ofDirectedCharge p₀ p₁ q hs hq).wittenIndex_eq_toGradedFredholmComplex_fredholmIndex 0

/-- In finite dimensions the fixed-system Witten index is also the ordinary
trace of the grading involution. This identifies the zero-mode definition
with the finite-dimensional operator trace, without asserting a heat-trace
formula or an infinite-dimensional trace-class result. -/
theorem wittenIndex_eq_trace_grading
    (sys : SUSYQuantumSystem n ℋ) (i : Fin n) [FiniteDimensional ℂ ℋ] :
    (sys.wittenIndex : ℂ) =
      LinearMap.trace ℂ ℋ (sys.K : ℋ →ₗ[ℂ] ℋ) := by
  rw [sys.wittenIndex_eq_grading_dimension_difference i,
    sys.trace_grading_eq_finrank_sub]
  norm_cast

/-- For a finite-dimensional system with a discrete spectral model, its
spectral-dimension thermal supertrace equals the ordinary grading trace.
This does not identify that spectral sum with `Tr(K * exp(-βH))`. -/
theorem thermalSupertrace_eq_trace_grading
    {ι : Type*} (sys : SUSYQuantumSystem n ℋ) (i : Fin n)
    (spec : DiscreteSUSYSpectrum n ℋ ι sys) (β : ℝ)
    [FiniteDimensional ℂ ℋ] [NeZero n] :
    sys.thermalSupertrace spec β =
      Complex.re (LinearMap.trace ℂ ℋ (sys.K : ℋ →ₗ[ℂ] ℋ)) := by
  rw [sys.witten_index_eq_thermal_supertrace spec β,
    ← sys.wittenIndex_eq_trace_grading i]
  simp

/-- In finite dimensions, the graded trace of `H*T` vanishes whenever `T`
commutes with both the grading and one chosen supercharge. This is a bounded
algebraic cancellation lemma; specializing `T` to a heat operator requires a
separate construction of that operator and its commutation proofs. -/
theorem trace_grading_hamiltonian_mul_commuting_end_eq_zero
    (sys : SUSYQuantumSystem n ℋ) (i : Fin n) [FiniteDimensional ℂ ℋ]
    (T : HilbertEnd ℋ)
    (hKT : sys.K * T = T * sys.K)
    (hQT : sys.Q i * T = T * sys.Q i) :
    LinearMap.trace ℂ ℋ
      ((sys.K ∘L sys.H ∘L T : ℋ →L[ℂ] ℋ) : ℋ →ₗ[ℂ] ℋ) = 0 := by
  let τ : (ℋ →L[ℂ] ℋ) →+ ℂ :=
    (LinearMap.trace ℂ ℋ).toAddMonoidHom.comp
      (ContinuousLinearMap.coeLM ℂ : (ℋ →L[ℂ] ℋ) →ₗ[ℂ] ℋ →ₗ[ℂ] ℋ).toAddMonoidHom
  have hcyclic : IsCyclic τ := fun A B => by
    change LinearMap.trace ℂ ℋ ((A ∘L B : ℋ →L[ℂ] ℋ) : ℋ →ₗ[ℂ] ℋ) =
      LinearMap.trace ℂ ℋ ((B ∘L A : ℋ →L[ℂ] ℋ) : ℋ →ₗ[ℂ] ℋ)
    exact LinearMap.trace_mul_comm ℂ (A : ℋ →ₗ[ℂ] ℋ) (B : ℋ →ₗ[ℂ] ℋ)
  have hKQ : sys.K * sys.Q i = -(sys.Q i * sys.K) := by
    change sys.K ∘L sys.Q i = -(sys.Q i ∘L sys.K)
    rw [sys.Q_odd i, neg_neg]
  have hQK : sys.Q i * sys.K = -(sys.K * sys.Q i) := by
    have hneg := congrArg (fun X : HilbertEnd ℋ => -X) hKQ
    simpa using hneg.symm
  let A : HilbertEnd ℋ := sys.K * sys.Q i
  let B : HilbertEnd ℋ := sys.Q i * T
  have hBA : B * A = -(A * B) := by
    change (sys.Q i * T) * (sys.K * sys.Q i) =
      -((sys.K * sys.Q i) * (sys.Q i * T))
    calc
      (sys.Q i * T) * (sys.K * sys.Q i) =
          sys.Q i * (T * sys.K) * sys.Q i := by noncomm_ring
      _ = sys.Q i * (sys.K * T) * sys.Q i := by rw [hKT.symm]
      _ = (sys.Q i * sys.K) * (T * sys.Q i) := by noncomm_ring
      _ = (-(sys.K * sys.Q i)) * (T * sys.Q i) := by rw [hQK]
      _ = -((sys.K * sys.Q i) * (T * sys.Q i)) := by simp
      _ = -((sys.K * sys.Q i) * (sys.Q i * T)) := by rw [hQT.symm]
  have hcancel : τ (A * B) = -τ (A * B) := by
    calc
      τ (A * B) = τ (B * A) := hcyclic A B
      _ = τ (-(A * B)) := by rw [hBA]
      _ = -τ (A * B) := map_neg τ (A * B)
  have hzero : τ (A * B) = 0 := by
    have hdouble : τ (A * B) + τ (A * B) = 0 := by
      linear_combination hcancel
    linear_combination (1 / 2 : ℂ) * hdouble
  have hfactor : sys.K * sys.H * T = A * B := by
    rw [sys.hamiltonian_eq_supercharge_sq i]
    dsimp [A, B]
    noncomm_ring
  change τ (sys.K * sys.H * T) = 0
  rw [hfactor]
  exact hzero

/-- For the bounded operator exponential, the grading and selected
supercharge commute with `exp(-βH)`. Consequently its Hamiltonian-weighted
graded trace vanishes in finite dimensions. This is the derivative-cancellation
term only; it does not by itself identify `Tr(K exp(-βH))` with the Witten index. -/
theorem trace_grading_hamiltonian_mul_heat_exp_eq_zero
    (sys : SUSYQuantumSystem n ℋ) (i : Fin n) [FiniteDimensional ℂ ℋ] (β : ℝ) :
    LinearMap.trace ℂ ℋ
      ((sys.K ∘L sys.H ∘L
        NormedSpace.exp (((-β : ℝ) : ℂ) • sys.H) : ℋ →L[ℂ] ℋ) : ℋ →ₗ[ℂ] ℋ) = 0 := by
  let T : HilbertEnd ℋ := NormedSpace.exp (((-β : ℝ) : ℂ) • sys.H)
  have hKH : Commute sys.K sys.H := by
    change sys.K * sys.H = sys.H * sys.K
    exact sys.grading_commutes_hamiltonian i
  have hQH : Commute (sys.Q i) sys.H := by
    change sys.Q i * sys.H = sys.H * sys.Q i
    exact sys.hamiltonian_commutes_supercharge i
  have hKT : sys.K * T = T * sys.K :=
    (hKH.smul_right ((-β : ℝ) : ℂ)).exp_right |>.eq
  have hQT : sys.Q i * T = T * sys.Q i :=
    (hQH.smul_right ((-β : ℝ) : ℂ)).exp_right |>.eq
  exact sys.trace_grading_hamiltonian_mul_commuting_end_eq_zero i T hKT hQT

/-- The finite-dimensional operator heat supertrace has zero derivative in its
real inverse-temperature parameter. This is the derivative statement for the
actual bounded operator exponential; it is distinct from the spectral-dimension
`thermalSupertrace` model above. -/
theorem operatorHeatSupertrace_hasDerivAt_zero
    (sys : SUSYQuantumSystem n ℋ) (i : Fin n) [FiniteDimensional ℂ ℋ] (β : ℝ) :
    HasDerivAt
      (fun t : ℝ => LinearMap.trace ℂ ℋ
        ((sys.K ∘L NormedSpace.exp (((-t : ℝ) : ℂ) • sys.H) : ℋ →L[ℂ] ℋ) : ℋ →ₗ[ℂ] ℋ))
      0 β := by
  let A : Type _ := HilbertEnd ℋ
  let trKLinear : A →ₗ[ℂ] ℂ :=
    (LinearMap.trace ℂ ℋ).comp
      ((ContinuousLinearMap.coeLM ℂ).comp
        (LinearMap.mulLeft ℂ sys.K))
  let trK : A →L[ℂ] ℂ := LinearMap.toContinuousLinearMap trKLinear
  let trKR : A →L[ℝ] ℂ := trK.restrictScalars ℝ
  have htrK (X : A) : trKR X = LinearMap.trace ℂ ℋ
      ((sys.K ∘L X : ℋ →L[ℂ] ℋ) : ℋ →ₗ[ℂ] ℋ) := rfl
  let f : ℝ → ℂ := fun t => trKR (NormedSpace.exp (t • (-sys.H)))
  have hf : HasDerivAt f
      (trKR (NormedSpace.exp (β • (-sys.H)) * (-sys.H))) β := by
    have he := hasDerivAt_exp_smul_const (-sys.H) β
    exact trKR.hasFDerivAt.comp_hasDerivAt β he
  have hzero : trKR (NormedSpace.exp (β • (-sys.H)) * (-sys.H)) = 0 := by
    have harg : β • (-sys.H) = (((-β : ℝ) : ℂ) • sys.H) := by
      simp [smul_neg, neg_smul]
    rw [harg, htrK]
    let T : HilbertEnd ℋ := NormedSpace.exp (((-β : ℝ) : ℂ) • sys.H)
    have hcomm : Commute sys.H T := by
      have hscaled : Commute sys.H (((-β : ℝ) : ℂ) • sys.H) :=
        (Commute.refl sys.H).smul_right _
      exact hscaled.exp_right
    have hcommEq : T ∘L sys.H = sys.H ∘L T := by
      change T * sys.H = sys.H * T
      exact hcomm.eq.symm
    have hprod : T ∘L (-sys.H) = -(sys.H ∘L T) := by
      calc
        T ∘L (-sys.H) = -(T ∘L sys.H) := by simp
        _ = -(sys.H ∘L T) := by rw [hcommEq]
    change LinearMap.trace ℂ ℋ
      ((sys.K ∘L (T ∘L (-sys.H)) : ℋ →L[ℂ] ℋ) : ℋ →ₗ[ℂ] ℋ) = 0
    have hbase := sys.trace_grading_hamiltonian_mul_heat_exp_eq_zero i β
    calc
      LinearMap.trace ℂ ℋ
          ((sys.K ∘L (T ∘L (-sys.H)) : ℋ →L[ℂ] ℋ) : ℋ →ₗ[ℂ] ℋ) =
        -LinearMap.trace ℂ ℋ
          ((sys.K ∘L sys.H ∘L T : ℋ →L[ℂ] ℋ) : ℋ →ₗ[ℂ] ℋ) := by
            rw [hprod]
            simp
      _ = 0 := by rw [hbase]; simp
  have hfun : f = fun t : ℝ => LinearMap.trace ℂ ℋ
      ((sys.K ∘L NormedSpace.exp (((-t : ℝ) : ℂ) • sys.H) : ℋ →L[ℂ] ℋ) : ℋ →ₗ[ℂ] ℋ) := by
    funext t
    dsimp [f]
    rw [htrK]
    congr 2
    simp [smul_neg, neg_smul]
  rw [← hfun]
  exact hf.congr_deriv hzero

/-- In finite dimensions the operator heat supertrace is independent of its
real inverse-temperature parameter. -/
theorem operatorHeatSupertrace_const
    (sys : SUSYQuantumSystem n ℋ) (i : Fin n) [FiniteDimensional ℂ ℋ]
    (β γ : ℝ) :
    LinearMap.trace ℂ ℋ
        ((sys.K ∘L NormedSpace.exp (((-β : ℝ) : ℂ) • sys.H) : ℋ →L[ℂ] ℋ) : ℋ →ₗ[ℂ] ℋ) =
      LinearMap.trace ℂ ℋ
        ((sys.K ∘L NormedSpace.exp (((-γ : ℝ) : ℂ) • sys.H) : ℋ →L[ℂ] ℋ) : ℋ →ₗ[ℂ] ℋ) := by
  let f : ℝ → ℂ := fun t => LinearMap.trace ℂ ℋ
    ((sys.K ∘L NormedSpace.exp (((-t : ℝ) : ℂ) • sys.H) : ℋ →L[ℂ] ℋ) : ℋ →ₗ[ℂ] ℋ)
  have hf : Differentiable ℝ f := by
    intro t
    exact (sys.operatorHeatSupertrace_hasDerivAt_zero i t).differentiableAt
  have hf' : ∀ t, deriv f t = 0 := by
    intro t
    exact (sys.operatorHeatSupertrace_hasDerivAt_zero i t).deriv
  change f β = f γ
  exact is_const_of_deriv_eq_zero hf hf' β γ

/-- In finite dimensions the actual bounded-operator heat supertrace equals the
fixed zero-mode Witten index; this does not assert an infinite-dimensional
trace-class or Fredholm theorem. -/
theorem operatorHeatSupertrace_eq_wittenIndex
    (sys : SUSYQuantumSystem n ℋ) (i : Fin n) [FiniteDimensional ℂ ℋ]
    (β : ℝ) :
    LinearMap.trace ℂ ℋ
        ((sys.K ∘L NormedSpace.exp (((-β : ℝ) : ℂ) • sys.H) : ℋ →L[ℂ] ℋ) : ℋ →ₗ[ℂ] ℋ) =
      (sys.wittenIndex : ℂ) := by
  rw [sys.operatorHeatSupertrace_const i β 0]
  simp
  exact (sys.wittenIndex_eq_trace_grading i).symm

end InfoGeometry.Quantum.SUSYHilbertWittenIndex.SUSYQuantumSystem

end
