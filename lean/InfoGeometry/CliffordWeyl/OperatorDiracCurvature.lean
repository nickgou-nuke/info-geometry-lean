/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.CliffordWeyl.SpinorBilinearCovariantDerivative
import InfoGeometry.Optics.OperatorDerivationForms
set_option autoImplicit false

/-!
# Curvature of operator-valued spinor bilinears

The connection acts on operator fields by the adjoint action.  Its curvature
is therefore the commutator action of the noncommutative curvature operator.
The derivation bracket is the native bracket on continuous Leibniz derivations.
-/

noncomputable section

namespace InfoGeometry.CliffordWeyl.OperatorDiracCurvature

open Matrix
open InfoGeometry.Optics.OperatorDerivationForms

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

/-- The induced covariant derivative on operator-valued fields. -/
def covariantDerivative
    (ω : FrechetOperatorDerivation ℂ A →ₗ[ℂ] A)
    (D : FrechetOperatorDerivation ℂ A) (S : A) : A :=
  D S + ω D * S - S * ω D

/-- Commutator action preserves a Peirce corner when its idempotent
projections commute with the acting operator. -/
theorem operatorCommutator_preserves_corner
    (p q Ω S : A) (hS : p * S * q = S)
    (hp : Commute p Ω) (hq : Commute q Ω) :
    p * (Ω * S - S * Ω) * q = Ω * S - S * Ω := by
  calc
    p * (Ω * S - S * Ω) * q = p * Ω * S * q - p * S * Ω * q := by
      noncomm_ring
    _ = Ω * (p * S * q) - (p * S * q) * Ω := by
      have hleft : p * Ω * S * q = Ω * (p * S * q) := by
        rw [hp.eq]
        noncomm_ring
      have hright : p * S * Ω * q = (p * S * q) * Ω := by
        calc
          p * S * Ω * q = p * S * (Ω * q) := by noncomm_ring
          _ = p * S * (q * Ω) := by rw [← hq.eq]
          _ = (p * S * q) * Ω := by noncomm_ring
      rw [hleft, hright]
    _ = Ω * S - S * Ω := by rw [hS]

/-- Covariant differentiation preserves a Peirce corner when both the
derivation and the connection preserve its defining projections. -/
theorem covariantDerivative_preserves_corner
    (ω : FrechetOperatorDerivation ℂ A →ₗ[ℂ] A)
    (D : FrechetOperatorDerivation ℂ A) (p q S : A)
    (hS : p * S * q = S) (hp : D p = 0) (hq : D q = 0)
    (hpc : Commute p (ω D)) (hqc : Commute q (ω D)) :
    p * covariantDerivative ω D S * q = covariantDerivative ω D S := by
  have hDS : p * D S * q = D S := by
    have h := congrArg D.toContinuousLinearMap hS
    change D (p * S * q) = D S at h
    rw [D.leibniz, D.leibniz] at h
    rw [hp, hq] at h
    simp only [zero_mul, mul_zero, zero_add, add_zero] at h
    exact h
  have hcomm :
      p * ((ω D) * S - S * (ω D)) * q =
        (ω D) * S - S * (ω D) :=
    operatorCommutator_preserves_corner p q (ω D) S hS hpc hqc
  unfold covariantDerivative
  calc
    p * (D S + ω D * S - S * ω D) * q =
        p * D S * q + p * (ω D * S - S * ω D) * q := by noncomm_ring
    _ = D S + ω D * S - S * ω D := by rw [hDS, hcomm]; noncomm_ring

/-- The curvature of a one-form valued in the operator algebra. -/
def curvature
    (ω : FrechetOperatorDerivation ℂ A →ₗ[ℂ] A)
    (D E : FrechetOperatorDerivation ℂ A) : A :=
  D (ω E) - E (ω D) - ω (FrechetOperatorDerivation.commutator D E) +
    (ω D * ω E - ω E * ω D)

/-- The curvature commutator of the induced operator connection is the inner
action of its curvature.  This holds for noncommuting connection values and
for noncommuting derivations; the derivation bracket term is retained. -/
theorem covariantDerivative_commutator
    (ω : FrechetOperatorDerivation ℂ A →ₗ[ℂ] A)
    (D E : FrechetOperatorDerivation ℂ A) (S : A) :
    covariantDerivative ω D (covariantDerivative ω E S) -
        covariantDerivative ω E (covariantDerivative ω D S) -
        covariantDerivative ω (FrechetOperatorDerivation.commutator D E) S =
      curvature ω D E * S - S * curvature ω D E := by
  simp only [covariantDerivative, curvature,
    FrechetOperatorDerivation.commutator_apply,
    D.toContinuousLinearMap.map_add, D.toContinuousLinearMap.map_sub,
    E.toContinuousLinearMap.map_add, E.toContinuousLinearMap.map_sub,
    D.leibniz, E.leibniz]
  noncomm_ring

/-- The operator trace pairs the induced curvature with the commutator of
the observed operator and its dual readout. -/
theorem trace_covariantCurvature_readout
    {n : Type*} [Fintype n] [DecidableEq n]
    (F S Q : Matrix n n ℂ) :
    Matrix.trace ((F * S - S * F) * Q) =
      Matrix.trace (F * (S * Q - Q * S)) := by
  calc
    Matrix.trace ((F * S - S * F) * Q) =
        Matrix.trace ((F * S) * Q) - Matrix.trace ((S * F) * Q) := by
      rw [Matrix.sub_mul, Matrix.trace_sub]
    _ = Matrix.trace ((F * S) * Q) - Matrix.trace ((F * Q) * S) := by
      congr 1
      calc
        Matrix.trace ((S * F) * Q) = Matrix.trace ((Q * S) * F) :=
          Matrix.trace_mul_cycle S F Q
        _ = Matrix.trace ((F * Q) * S) := Matrix.trace_mul_cycle Q S F
    _ = Matrix.trace (F * (S * Q - Q * S)) := by
      rw [Matrix.mul_assoc F S Q, Matrix.mul_assoc F Q S]
      rw [Matrix.mul_sub, Matrix.trace_sub]

/-- A readout commuting with the observed operator annihilates the trace of
the induced curvature. -/
theorem trace_covariantCurvature_readout_eq_zero
    {n : Type*} [Fintype n] [DecidableEq n]
    (F S Q : Matrix n n ℂ) (hSQ : Commute S Q) :
    Matrix.trace ((F * S - S * F) * Q) = 0 := by
  rw [trace_covariantCurvature_readout]
  rw [hSQ.eq]
  simp

section MultiExpectationStress

open InfoGeometry.Canonical.OperatorFrechetForms
open InfoGeometry.CliffordWeyl.SpinorBilinearSoldering

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
variable {n : Type*} [Fintype n]

noncomputable local instance : DecidableEq n := Classical.decEq n

noncomputable local instance : NormedAddCommGroup (Matrix n n ℂ) :=
  Matrix.frobeniusNormedAddCommGroup

noncomputable local instance : NormedSpace ℂ (Matrix n n ℂ) :=
  Matrix.frobeniusNormedSpace

/-- The operator dual that combines a finite family of spinor readouts. -/
def expectationSolderSum (m : ℕ) (η : Matrix n n ℂ)
    (left right : Fin m → n → ℂ) : Matrix n n ℂ :=
  ∑ j : Fin m, solder η (right j) (left j)

/-- The sum of a family of dual solder operators remains in the same
left/right operator corner as every channel in the family. -/
theorem expectationSolderSum_supported_in_corner
    (m : ℕ) (p q η : Matrix n n ℂ)
    (left right : Fin m → n → ℂ)
    (hleft : ∀ j, p *ᵥ right j = right j)
    (hright : ∀ j, diracRow η (left j) ᵥ* q = diracRow η (left j)) :
    p * expectationSolderSum m η left right * q =
      expectationSolderSum m η left right := by
  unfold expectationSolderSum
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  exact solder_supported_in_corner p q η (right j) (left j)
    (hleft j) (hright j)

/-- Rank-two tensor obtained by applying every channel in a finite family of
spinor expectations to the operator-valued second Fréchet derivative. -/
def multiExpectationHessianTensor (m : ℕ)
    (f : A → Matrix n n ℂ) (η : Matrix n n ℂ)
    (left right : Fin m → n → ℂ) : A → A → A → ℂ :=
  fun x u v => Matrix.trace
    (operatorFrechetJet 2 f x ![u, v] * expectationSolderSum m η left right)

/-- The multi-channel Hessian tensor is symmetric in its two tangent slots
whenever the operator-valued map is twice continuously differentiable. -/
theorem multiExpectationHessianTensor_symmetric
    (m : ℕ) (f : A → Matrix n n ℂ) (η : Matrix n n ℂ)
    (left right : Fin m → n → ℂ) {x : A}
    (hf : ContDiffAt ℂ (minSmoothness ℂ 2) f x) (u v : A) :
    multiExpectationHessianTensor m f η left right x u v =
      multiExpectationHessianTensor m f η left right x v u := by
  unfold multiExpectationHessianTensor
  rw [operatorFrechetJet_two_symm hf le_rfl u v]

/-- Additivity in the first tangent argument of the rank-two readout. -/
theorem multiExpectationHessianTensor_add_left
    (m : ℕ) (f : A → Matrix n n ℂ) (η : Matrix n n ℂ)
    (left right : Fin m → n → ℂ) (x u v w : A) :
    multiExpectationHessianTensor m f η left right x (u + v) w =
      multiExpectationHessianTensor m f η left right x u w +
        multiExpectationHessianTensor m f η left right x v w := by
  unfold multiExpectationHessianTensor
  have hv : ![u + v, w] = Function.update (![u, w] : Fin 2 → A) 0 (u + v) := by
    ext i
    fin_cases i <;> simp
  have hu : Function.update (![u, w] : Fin 2 → A) 0 u = ![u, w] := by
    ext i
    fin_cases i <;> simp
  have hother : Function.update (![u, w] : Fin 2 → A) 0 v = ![v, w] := by
    ext i
    fin_cases i <;> simp
  rw [hv, (operatorFrechetJet 2 f x).map_update_add (![u, w]) 0 u v,
    hu, hother]
  simp [Matrix.add_mul]

/-- Additivity in the second tangent argument of the rank-two readout. -/
theorem multiExpectationHessianTensor_add_right
    (m : ℕ) (f : A → Matrix n n ℂ) (η : Matrix n n ℂ)
    (left right : Fin m → n → ℂ) (x u v w : A) :
    multiExpectationHessianTensor m f η left right x u (v + w) =
      multiExpectationHessianTensor m f η left right x u v +
        multiExpectationHessianTensor m f η left right x u w := by
  unfold multiExpectationHessianTensor
  have hv : ![u, v + w] = Function.update (![u, v] : Fin 2 → A) 1 (v + w) := by
    ext i
    fin_cases i <;> simp
  have hv' : Function.update (![u, v] : Fin 2 → A) 1 v = ![u, v] := by
    ext i
    fin_cases i <;> simp
  have hw : Function.update (![u, v] : Fin 2 → A) 1 w = ![u, w] := by
    ext i
    fin_cases i <;> simp
  rw [hv, (operatorFrechetJet 2 f x).map_update_add (![u, v]) 1 v w,
    hv', hw]
  simp [Matrix.add_mul]

/-- Scalar homogeneity in the first tangent argument of the rank-two readout. -/
theorem multiExpectationHessianTensor_smul_left
    (m : ℕ) (f : A → Matrix n n ℂ) (η : Matrix n n ℂ)
    (left right : Fin m → n → ℂ) (x : A) (c : ℂ) (u v : A) :
    multiExpectationHessianTensor m f η left right x (c • u) v =
      c • multiExpectationHessianTensor m f η left right x u v := by
  unfold multiExpectationHessianTensor
  have hv : ![c • u, v] = Function.update (![u, v] : Fin 2 → A) 0 (c • u) := by
    ext i
    fin_cases i <;> simp
  rw [hv, (operatorFrechetJet 2 f x).map_update_smul (![u, v]) 0 c u]
  have hu : Function.update (![u, v] : Fin 2 → A) 0 u = ![u, v] := by
    ext i
    fin_cases i <;> simp
  change Matrix.trace ((c • operatorFrechetJet 2 f x
      (Function.update (![u, v] : Fin 2 → A) 0 u)) * expectationSolderSum m η left right) =
    c • Matrix.trace (operatorFrechetJet 2 f x ![u, v] *
      expectationSolderSum m η left right)
  rw [hu]
  calc
    Matrix.trace ((c • operatorFrechetJet 2 f x ![u, v]) *
        expectationSolderSum m η left right) =
      Matrix.trace (c • (operatorFrechetJet 2 f x ![u, v] *
        expectationSolderSum m η left right)) := by rw [smul_mul_assoc]
    _ = c • Matrix.trace (operatorFrechetJet 2 f x ![u, v] *
        expectationSolderSum m η left right) := by
      exact Matrix.trace_smul c _

/-- Scalar homogeneity in the second tangent argument of the rank-two readout. -/
theorem multiExpectationHessianTensor_smul_right
    (m : ℕ) (f : A → Matrix n n ℂ) (η : Matrix n n ℂ)
    (left right : Fin m → n → ℂ) (x : A) (c : ℂ) (u v : A) :
    multiExpectationHessianTensor m f η left right x u (c • v) =
      c • multiExpectationHessianTensor m f η left right x u v := by
  unfold multiExpectationHessianTensor
  have hv : ![u, c • v] = Function.update (![u, v] : Fin 2 → A) 1 (c • v) := by
    ext i
    fin_cases i <;> simp
  rw [hv, (operatorFrechetJet 2 f x).map_update_smul (![u, v]) 1 c v]
  have hv' : Function.update (![u, v] : Fin 2 → A) 1 v = ![u, v] := by
    ext i
    fin_cases i <;> simp
  change Matrix.trace ((c • operatorFrechetJet 2 f x
      (Function.update (![u, v] : Fin 2 → A) 1 v)) * expectationSolderSum m η left right) =
    c • Matrix.trace (operatorFrechetJet 2 f x ![u, v] *
      expectationSolderSum m η left right)
  rw [hv']
  calc
    Matrix.trace ((c • operatorFrechetJet 2 f x ![u, v]) *
        expectationSolderSum m η left right) =
      Matrix.trace (c • (operatorFrechetJet 2 f x ![u, v] *
        expectationSolderSum m η left right)) := by rw [smul_mul_assoc]
    _ = c • Matrix.trace (operatorFrechetJet 2 f x ![u, v] *
        expectationSolderSum m η left right) := by
      exact Matrix.trace_smul c _

/-- The combined Hessian readout is the sum of the individual spinor
expectation values.  The dual operator is the sum of the corresponding
solder operators, so no single expectation is silently substituted for the
family. -/
theorem multiExpectationHessianTensor_eq_sum_expectations
    (m : ℕ) (f : A → Matrix n n ℂ) (η : Matrix n n ℂ)
    (left right : Fin m → n → ℂ) (x u v : A) :
    multiExpectationHessianTensor m f η left right x u v =
      ∑ j : Fin m, bilinear η (operatorFrechetJet 2 f x ![u, v])
        (left j) (right j) := by
  unfold multiExpectationHessianTensor expectationSolderSum
  rw [Matrix.mul_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro j hj
  exact solder_trace_readout η (operatorFrechetJet 2 f x ![u, v])
    (right j) (left j)

end MultiExpectationStress

end InfoGeometry.CliffordWeyl.OperatorDiracCurvature
