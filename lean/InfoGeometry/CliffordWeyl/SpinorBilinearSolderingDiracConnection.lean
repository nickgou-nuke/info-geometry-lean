/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.CliffordWeyl.DiracSolderOperatorAction

set_option autoImplicit false

/-!
# Spinor soldering and the induced matrix connection

This focused owner contains the algebraic connection law for the existing
spinor-bilinear soldering operator.  It has no Fréchet-form dependency: a
metric-compatible connection on the two spinor slots induces its commutator
connection on their soldering matrix.
-/

namespace InfoGeometry.CliffordWeyl.SpinorBilinearSoldering

open Matrix

variable {R n : Type*} [CommRing R] [StarRing R] [Fintype n] [DecidableEq n]

/-- Column-spinor covariant derivative for a matrix-valued connection. -/
def spinorCovariantDerivative (Ω : Matrix n n R) (dψ ψ : n → R) : n → R :=
  dψ + Ω *ᵥ ψ

/-- Metric compatibility moves the connection through the Dirac row with the
sign required by the induced endomorphism commutator. -/
theorem diracRow_connection_eq_neg_rightMul
    (η Ω : Matrix n n R) (hΩ : Ω.conjTranspose * η = -(η * Ω)) (ψ : n → R) :
    diracRow η (Ω *ᵥ ψ) = -(diracRow η ψ ᵥ* Ω) := by
  simp only [diracRow, star_mulVec, vecMul_vecMul]
  rw [hΩ]
  simp [vecMul_neg]

/-- Right action of a metric-compatible connection on the second soldering
slot is right multiplication by the negative connection operator. -/
theorem solder_right_connection_action
    (η Ω : Matrix n n R) (hΩ : Ω.conjTranspose * η = -(η * Ω))
    (l r : n → R) :
    solder η l (Ω *ᵥ r) = -(solder η l r * Ω) := by
  unfold solder
  rw [diracRow_connection_eq_neg_rightMul η Ω hΩ r]
  simp only [vecMulVec_neg]
  rw [← vecMulVec_mul]

/-- A soldering operator whose spinors lie in specified left and right
projection sectors belongs to the corresponding operator corner. -/
theorem solder_supported_in_corner
    (p q η : Matrix n n R) (l r : n → R)
    (hl : p *ᵥ l = l)
    (hr : diracRow η r ᵥ* q = diracRow η r) :
    p * solder η l r * q = solder η l r := by
  calc
    p * solder η l r * q = solder η (p *ᵥ l) r * q := by
      rw [← solder_left_operator_action η p l r]
    _ = solder η l r * q := by rw [hl]
    _ = vecMulVec l (diracRow η r ᵥ* q) := by
      unfold solder
      exact vecMulVec_mul l (diracRow η r) q
    _ = solder η l r := by rw [hr]; rfl

/-- The commutator covariant derivative preserves an operator corner when its
connection commutes with the two corner projections. -/
theorem commutatorConnection_preserves_corner
    (p q Ω S : Matrix n n R)
    (hS : p * S * q = S)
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

/-- Differentiating both spinor legs of the soldering matrix produces the
ordinary derivative terms together with the left action of `Ω` and the
inverse-metric adjoint action on the right.  This is the induced connection
law before imposing metric compatibility; it applies to general frame changes
and does not identify the right action with `-Ω`. -/
theorem solder_covariantDerivative_product_rule_general
    (η ξ Ω : Matrix n n R) (hηξ : η * ξ = 1)
    (dl l dr r : n → R) :
    solder η (spinorCovariantDerivative Ω dl l) r +
        solder η l (spinorCovariantDerivative Ω dr r) =
      solder η dl r + solder η l dr +
        (Ω * solder η l r +
          solder η l r * (ξ * Ω.conjTranspose * η)) := by
  unfold spinorCovariantDerivative
  have hsplit :
      solder η (dl + Ω *ᵥ l) r + solder η l (dr + Ω *ᵥ r) =
        solder η dl r + solder η (Ω *ᵥ l) r +
          solder η l dr + solder η l (Ω *ᵥ r) := by
    change vecMulVec (dl + Ω *ᵥ l) (diracRow η r) +
        vecMulVec l (diracRow η (dr + Ω *ᵥ r)) =
      vecMulVec dl (diracRow η r) + vecMulVec (Ω *ᵥ l) (diracRow η r) +
        vecMulVec l (diracRow η dr) + vecMulVec l (diracRow η (Ω *ᵥ r))
    rw [add_vecMulVec]
    simp only [diracRow, star_add, add_vecMul]
    rw [vecMulVec_add]
    simp [add_assoc]
  rw [hsplit, solder_left_operator_action η Ω l r,
    solder_right_operator_action η ξ Ω hηξ l r]
  noncomm_ring

/-- Differentiating both spinor slots of a soldering operator is the ordinary
derivative plus the commutator action of the compatible connection. -/
theorem solder_covariantDerivative_product_rule
    (η Ω : Matrix n n R)
    (hΩ : Ω.conjTranspose * η = -(η * Ω))
    (dl l dr r : n → R) :
    solder η (spinorCovariantDerivative Ω dl l) r +
        solder η l (spinorCovariantDerivative Ω dr r) =
      solder η dl r + solder η l dr +
        (Ω * solder η l r - solder η l r * Ω) := by
  unfold spinorCovariantDerivative
  have hsplit :
      solder η (dl + Ω *ᵥ l) r + solder η l (dr + Ω *ᵥ r) =
        solder η dl r + solder η (Ω *ᵥ l) r +
          solder η l dr + solder η l (Ω *ᵥ r) := by
    change vecMulVec (dl + Ω *ᵥ l) (diracRow η r) +
        vecMulVec l (diracRow η (dr + Ω *ᵥ r)) =
      vecMulVec dl (diracRow η r) + vecMulVec (Ω *ᵥ l) (diracRow η r) +
        vecMulVec l (diracRow η dr) + vecMulVec l (diracRow η (Ω *ᵥ r))
    rw [add_vecMulVec]
    simp only [diracRow, star_add, add_vecMul]
    rw [vecMulVec_add]
    simp [add_assoc]
  rw [hsplit]
  rw [solder_left_operator_action η Ω l r,
    solder_right_connection_action η Ω hΩ l r]
  noncomm_ring

end InfoGeometry.CliffordWeyl.SpinorBilinearSoldering
