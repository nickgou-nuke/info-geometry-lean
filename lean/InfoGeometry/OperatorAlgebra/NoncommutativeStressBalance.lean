/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.OperatorAlgebra.MaurerCartanFrameTransport
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Noncommutative quadratic stress balance

For a finite family of algebra-valued components, the symmetric quadratic
stress has an exact divergence: a source term plus an ordered curl term.
All products remain in an arbitrary associative coefficient algebra.

Specializing the components to covariant derivatives of a potential exposes
both the frame-bracket term and the inner-curvature term. The contraction is
the finite Euclidean index contraction. The displayed divergence acts on the
algebra-valued entries; it has no connection terms on the two tensor indices.
In particular it is not automatically a spacetime tensor divergence in a
moving or noncoordinate frame. In a commutative specialization the stress is
the doubled Euclidean scalar-gradient stress. No Lorentz metric, spacetime
action, positivity, physical constitutive law, or quantum anomaly is asserted.

The connection and its curvature are the existing derivation-form owners.
Frame transport uses their certified unit and Maurer--Cartan construction.
An explicit potential-connection model chooses `Γ = dμ`; its curvature is
the commutator of the two potential derivatives. This is a chosen map from
potentials to connections, not a physical reconstruction or uniqueness law.
-/

noncomputable section

namespace InfoGeometry.OperatorAlgebra.NoncommutativeStressBalance

open scoped BigOperators
open InfoGeometry.Algebra
open InfoGeometry.OperatorAlgebra.DerivationDifferentialForms
open InfoGeometry.OperatorAlgebra.MaurerCartanFrameTransport

variable {R A I : Type*} [CommRing R] [Ring A] [Algebra R A]
variable [Fintype I] [DecidableEq I]

/-- The unnormalized symmetric product, retaining both multiplication orders. -/
def jordanProduct (a b : A) : A := a * b + b * a

/-- The finite Euclidean quadratic contraction of an algebra-valued one-form. -/
def quadraticEnergy (u : I → A) : A := ∑ k, u k * u k

/-- Twice the usual quadratic stress normalization, so no division is required. -/
def quadraticStress (u : I → A) (i j : I) : A :=
  jordanProduct (u i) (u j) - if i = j then quadraticEnergy u else 0

theorem quadraticStress_symmetric (u : I → A) (i j : I) :
    quadraticStress u i j = quadraticStress u j i := by
  simp [quadraticStress, jordanProduct, eq_comm, add_comm]

/-- Componentwise algebra-valued divergence, without tensor-index connection terms. -/
def tensorDivergence (D : I → Module.End R A) (T : I → I → A) (j : I) : A :=
  ∑ i, D i (T i j)

/-- The source of an algebra-valued one-form. -/
def oneFormDivergence (D : I → Module.End R A) (u : I → A) : A :=
  ∑ i, D i (u i)

/-- The ordered antisymmetric derivative of the component family. -/
def oneFormCurl (D : I → Module.End R A) (u : I → A) (i j : I) : A :=
  D i (u j) - D j (u i)

/-- Leibniz gives stress balance without commuting any coefficient operators. -/
theorem quadraticStress_divergence
    (D : I → Module.End R A)
    (hD : ∀ i a b, D i (a * b) = D i a * b + a * D i b)
    (u : I → A) (j : I) :
    tensorDivergence D (quadraticStress u) j =
      jordanProduct (oneFormDivergence D u) (u j) +
        ∑ i, jordanProduct (u i) (oneFormCurl D u i j) := by
  have hdiag :
      (∑ i, D i (if i = j then quadraticEnergy u else 0)) =
        D j (quadraticEnergy u) := by
    simp only [apply_ite, map_zero]
    simp
  simp only [tensorDivergence, quadraticStress, map_sub]
  rw [Finset.sum_sub_distrib, hdiag]
  simp only [jordanProduct, quadraticEnergy, oneFormDivergence, oneFormCurl,
    map_add, map_sum, hD, mul_sub, sub_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
  abel

/-- With zero ordered curl, only the explicitly retained source force remains. -/
theorem quadraticStress_divergence_of_curl_zero
    (D : I → Module.End R A)
    (hD : ∀ i a b, D i (a * b) = D i a * b + a * D i b)
    (u : I → A) (hcurl : ∀ i j, oneFormCurl D u i j = 0) (j : I) :
    tensorDivergence D (quadraticStress u) j =
      jordanProduct (oneFormDivergence D u) (u j) := by
  rw [quadraticStress_divergence D hD u j]
  simp [hcurl, jordanProduct]

/-- Vanishing source and ordered curl imply conservation of the quadratic stress. -/
theorem quadraticStress_divergence_eq_zero
    (D : I → Module.End R A)
    (hD : ∀ i a b, D i (a * b) = D i a * b + a * D i b)
    (u : I → A) (hsource : oneFormDivergence D u = 0)
    (hcurl : ∀ i j, oneFormCurl D u i j = 0) (j : I) :
    tensorDivergence D (quadraticStress u) j = 0 := by
  rw [quadraticStress_divergence D hD u j, hsource]
  simp [hcurl, jordanProduct]

section PotentialConnection

variable (K : DerivationLieLane R A)

/-- Choosing the exact one-form `dμ` as a connection leaves its noncommutative
quadratic curvature. Exterior exactness alone does not imply flatness. -/
theorem potentialConnection_curvature (μ : A) (x y : K.L) :
    connectionCurvature K (exteriorDerivativeZero K μ) x y =
      K.operatorAction x μ * K.operatorAction y μ -
        K.operatorAction y μ * K.operatorAction x μ := by
  rw [connectionCurvature, exteriorDerivativeOne_exteriorDerivativeZero,
    zero_add, connectionWedgeSquare_apply]
  rfl

/-- The same explicit connection choice acts on the potential by the base
derivative plus the ordered inner-derivation correction. -/
theorem potentialConnection_covariantDerivative (μ : A) (x : K.L) :
    covariantDerivative K (exteriorDerivativeZero K μ) x μ =
      K.operatorAction x μ +
        (K.operatorAction x μ * μ - μ * K.operatorAction x μ) := by
  simp only [covariantDerivative, exteriorDerivativeZero_apply, add_sub_assoc]

end PotentialConnection

section CovariantGradient

variable (K : DerivationLieLane R A)

/-- Bundle the existing connection-corrected derivative as a native endomorphism. -/
def covariantEndomorphism (Γ : OneForm K) (x : K.L) : Module.End R A where
  toFun := covariantDerivative K Γ x
  map_add' a b := by
    simp only [covariantDerivative, map_add, mul_add, add_mul]
    abel
  map_smul' c a := by
    simp only [covariantDerivative, map_smul, smul_mul_assoc,
      mul_smul_comm, smul_add, smul_sub, RingHom.id_apply]

@[simp] theorem covariantEndomorphism_apply
    (Γ : OneForm K) (x : K.L) (a : A) :
    covariantEndomorphism K Γ x a = covariantDerivative K Γ x a := rfl

theorem covariantEndomorphism_leibniz
    (Γ : OneForm K) (x : K.L) (a b : A) :
    covariantEndomorphism K Γ x (a * b) =
      covariantEndomorphism K Γ x a * b +
        a * covariantEndomorphism K Γ x b :=
  covariantDerivative_leibniz K Γ x a b

/-- Potential gradients along a supplied finite family of frame directions. -/
def covariantGradient (Γ : OneForm K) (e : I → K.L) (μ : A) (i : I) : A :=
  covariantDerivative K Γ (e i) μ

omit [Fintype I] [DecidableEq I] in
/-- A noncoordinate frame contributes its Lie bracket as well as curvature. -/
theorem covariantGradient_curl
    (Γ : OneForm K) (e : I → K.L) (μ : A) (i j : I) :
    oneFormCurl (fun k => covariantEndomorphism K Γ (e k))
        (covariantGradient K Γ e μ) i j =
      covariantDerivative K Γ ⁅e i, e j⁆ μ +
        (connectionCurvature K Γ (e i) (e j) * μ -
          μ * connectionCurvature K Γ (e i) (e j)) := by
  change covariantDerivative K Γ (e i) (covariantDerivative K Γ (e j) μ) -
      covariantDerivative K Γ (e j) (covariantDerivative K Γ (e i) μ) = _
  have h := covariantDerivative_commutator K Γ (e i) (e j) μ
  exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)

/-- Stress of a potential gradient records source, frame bracket and curvature. -/
theorem covariantGradient_stress_balance
    (Γ : OneForm K) (e : I → K.L) (μ : A) (j : I) :
    tensorDivergence (fun k => covariantEndomorphism K Γ (e k))
        (quadraticStress (covariantGradient K Γ e μ)) j =
      jordanProduct
          (oneFormDivergence (fun k => covariantEndomorphism K Γ (e k))
            (covariantGradient K Γ e μ))
          (covariantGradient K Γ e μ j) +
        ∑ i, jordanProduct (covariantGradient K Γ e μ i)
          (covariantDerivative K Γ ⁅e i, e j⁆ μ +
            (connectionCurvature K Γ (e i) (e j) * μ -
              μ * connectionCurvature K Γ (e i) (e j))) := by
  rw [quadraticStress_divergence
    (fun k => covariantEndomorphism K Γ (e k))
    (fun k a b => covariantEndomorphism_leibniz K Γ (e k) a b)]
  simp only [covariantGradient_curl]

/-- A flat connection, commuting frame directions and zero source suffice for
the finite Euclidean stress conservation law. -/
theorem covariantGradient_stress_conserved
    (Γ : OneForm K) (e : I → K.L) (μ : A)
    (hflat : connectionCurvature K Γ = 0)
    (hframe : ∀ i j, ⁅e i, e j⁆ = 0)
    (hsource : oneFormDivergence (fun k => covariantEndomorphism K Γ (e k))
      (covariantGradient K Γ e μ) = 0) (j : I) :
    tensorDivergence (fun k => covariantEndomorphism K Γ (e k))
        (quadraticStress (covariantGradient K Γ e μ)) j = 0 := by
  have hflat_apply (x y : K.L) : connectionCurvature K Γ x y = 0 :=
    congrArg (fun F : TwoForm K => F x y) hflat
  rw [covariantGradient_stress_balance, hsource]
  simp [hflat_apply, hframe, covariantDerivative, jordanProduct]

end CovariantGradient

section FrameTransport

/-- The existing unit-conjugation map, bundled for additive finite-sum transport. -/
def frameTransportAddHom (g : Aˣ) : A →+ A where
  toFun := frameTransport g
  map_zero' := by simp [frameTransport]
  map_add' a b := by simp [frameTransport, mul_add, add_mul]

@[simp] theorem frameTransportAddHom_apply (g : Aˣ) (a : A) :
    frameTransportAddHom g a = frameTransport g a := rfl

/-- Transporting every component conjugates the entire quadratic stress. -/
theorem quadraticStress_frameTransport (g : Aˣ) (u : I → A) (i j : I) :
    quadraticStress (fun k => frameTransport g (u k)) i j =
      frameTransport g (quadraticStress u i j) := by
  change quadraticStress (fun k => frameTransportAddHom g (u k)) i j =
    frameTransportAddHom g (quadraticStress u i j)
  have hmul (a b : A) :
      frameTransportAddHom g (a * b) =
        frameTransportAddHom g a * frameTransportAddHom g b :=
    frameTransport_mul g a b
  simp only [quadraticStress, jordanProduct]
  rw [map_sub, map_add, hmul, hmul]
  congr 1
  by_cases hij : i = j
  · simp only [ite_eq_left hij, quadraticEnergy]
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ => (hmul (u k) (u k)).symm
  · simp [hij, frameTransport]

/-- The Maurer--Cartan connection also transports the actual stress divergence. -/
theorem quadraticStress_divergence_frameTransport
    (K : DerivationLieLane R A) (g : Aˣ) (e : I → K.L) (u : I → A) (j : I) :
    tensorDivergence
        (fun k => covariantEndomorphism K (gaugeForm K g) (e k))
        (quadraticStress (fun k => frameTransport g (u k))) j =
      frameTransport g
        (tensorDivergence (fun k => K.operatorAction (e k)) (quadraticStress u) j) := by
  unfold tensorDivergence
  simp only [covariantEndomorphism_apply, quadraticStress_frameTransport,
    covariant_frameTransport]
  change (∑ i, frameTransportAddHom g
      (K.operatorAction (e i) (quadraticStress u i j))) =
    frameTransportAddHom g
      (∑ i, K.operatorAction (e i) (quadraticStress u i j))
  rw [map_sum]

end FrameTransport

section CyclicReadout

/-- A cyclic scalar readout kills an ordinary associative commutator. This
does not identify that commutator with a regularized quantum anomaly. -/
theorem cyclicReadout_commutator (τ : A →ₗ[R] R)
    (hcyclic : ∀ a b, τ (a * b) = τ (b * a)) (a b : A) :
    τ (a * b - b * a) = 0 := by
  rw [map_sub, hcyclic a b, sub_self]

/-- Cyclicity removes a bare commutator but does not remove its weighted
Jordan product: the curvature force is read through the potential-current
commutator. Both copies are kept, without dividing by two or commuting
coefficient operators. -/
theorem cyclicReadout_jordan_curvature_force (τ : A →ₗ[R] R)
    (hcyclic : ∀ a b, τ (a * b) = τ (b * a)) (u F μ : A) :
    τ (jordanProduct u (F * μ - μ * F)) =
      τ ((μ * u - u * μ) * F) + τ ((μ * u - u * μ) * F) := by
  have hfirst : τ (u * (F * μ)) = τ ((μ * u) * F) := by
    calc
      τ (u * (F * μ)) = τ ((u * F) * μ) :=
        congrArg τ (mul_assoc u F μ).symm
      _ = τ (μ * (u * F)) := hcyclic (u * F) μ
      _ = τ ((μ * u) * F) := congrArg τ (mul_assoc μ u F).symm
  have hsecond : τ (u * (μ * F)) = τ ((u * μ) * F) :=
    congrArg τ (mul_assoc u μ F).symm
  have hthird : τ ((F * μ) * u) = τ ((μ * u) * F) := by
    calc
      τ ((F * μ) * u) = τ (F * (μ * u)) :=
        congrArg τ (mul_assoc F μ u)
      _ = τ ((μ * u) * F) := hcyclic F (μ * u)
  have hfourth : τ ((μ * F) * u) = τ ((u * μ) * F) := by
    calc
      τ ((μ * F) * u) = τ (u * (μ * F)) := hcyclic (μ * F) u
      _ = τ ((u * μ) * F) := congrArg τ (mul_assoc u μ F).symm
  simp only [jordanProduct, mul_sub, sub_mul, map_add, map_sub]
  rw [hfirst, hsecond, hthird, hfourth]

/-- Commutation of the potential with the weighting component is a sufficient
condition for this traced curvature force to vanish. -/
theorem cyclicReadout_jordan_curvature_force_eq_zero_of_commute
    (τ : A →ₗ[R] R) (hcyclic : ∀ a b, τ (a * b) = τ (b * a))
    (u F μ : A) (hμu : μ * u = u * μ) :
    τ (jordanProduct u (F * μ - μ * F)) = 0 := by
  rw [cyclicReadout_jordan_curvature_force τ hcyclic u F μ]
  simp [hμu]

/-- Certified unit-conjugation preserves every cyclic scalar readout. -/
theorem cyclicReadout_frameTransport (τ : A →ₗ[R] R)
    (hcyclic : ∀ a b, τ (a * b) = τ (b * a)) (g : Aˣ) (a : A) :
    τ (frameTransport g a) = τ a := by
  unfold frameTransport
  rw [hcyclic ((↑g⁻¹ : A) * a) (↑g : A)]
  simp [← mul_assoc]

/-- The traced quadratic stress is frame invariant under the stated cyclicity. -/
theorem cyclicReadout_quadraticStress_frameTransport (τ : A →ₗ[R] R)
    (hcyclic : ∀ a b, τ (a * b) = τ (b * a))
    (g : Aˣ) (u : I → A) (i j : I) :
    τ (quadraticStress (fun k => frameTransport g (u k)) i j) =
      τ (quadraticStress u i j) := by
  rw [quadraticStress_frameTransport, cyclicReadout_frameTransport τ hcyclic]

end CyclicReadout

end InfoGeometry.OperatorAlgebra.NoncommutativeStressBalance
