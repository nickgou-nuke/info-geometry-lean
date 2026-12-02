import InfoGeometry.Canonical.StandardFormNaturalConeBridge
import InfoGeometry.Algebra.FiniteSpinAlgebra
import InfoGeometry.Krein.HestenesKreinNaturalConeBridge
import InfoGeometry.Meta.Architecture

open scoped InnerProductSpace

noncomputable section

namespace InfoGeometry.Krein.HestenesStandardFormNaturalConeAdapter

open InfoGeometry.Canonical.StandardFormNaturalConeBridge
open InfoGeometry.Krein.HestenesKreinNaturalConeBridge

section Core

variable {H NormalPositive Op : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [KreinSpace H]

/--
Adapter from the Hestenes/Krein natural-cone carrier to the canonical
standard-form natural-cone interface.

This adapter realizes the canonical standard-form interface on any supplied
Hestenes/Krein carrier (`KreinSpace.kreinInner`, `KreinSpace.jCLM`, and
`A.naturalCone`) and establishes compatibility readbacks, leaving the analytic
uniqueness isomorphism `M_*^+ ≃ P` to dedicated standard-form owners.
-/
@[rep_depth krein]
abbrev Adapter :=
  _root_.InfoGeometry.Krein.HestenesKreinNaturalConeBridge.Bridge
    (H := H) (NormalPositive := NormalPositive) (Op := Op)

namespace Adapter

variable (A : Adapter (H := H)
  (NormalPositive := NormalPositive) (Op := Op))

/--
Canonical standard-form interface induced by the Hestenes/Krein carrier.

All states in `NormalPositive` are treated as already selected normal-positive
readouts because the Hestenes/Krein carrier itself is the supplied positive
state carrier.
-/
@[rep_depth krein]
def toCanonical :
    NaturalConeStandardFormInterface Op H NormalPositive where
  act := A.act
  J := KreinSpace.jCLM (H := H)
  cone := A.naturalCone
  isNormalPositive := fun ω => A.coneVector ω ∈ A.naturalCone
  coneVector := A.coneVector
  eval := A.eval
  innerReadout := KreinSpace.kreinInner (H := H)
  coneVector_mem := by
    intro ω hω
    exact hω
  eval_eq_vector_readout := by
    intro ω B _hω
    exact A.eval_eq_krein_vector_readout_law ω B
  J_fixes_cone := by
    intro ξ hξ
    exact A.J_fixes_cone_law ξ hξ


/-- Readback: every supplied Hestenes/Krein readout is normal-positive in the adapter. -/
@[rep_depth krein]
theorem toCanonical_isNormalPositive
    (ω : NormalPositive) :
    (A.toCanonical).isNormalPositive ω :=
  A.coneVector_mem_law ω

/--
Readback: the canonical standard-form vector expectation is the Krein vector
readout supplied by the Hestenes/Krein carrier.
-/
@[rep_depth krein]
theorem toCanonical_eval_eq_krein_readout
    (ω : NormalPositive) (B : Op) :
    (A.toCanonical).eval ω B =
      KreinSpace.kreinInner (H := H)
        (A.act B (A.coneVector ω))
        (A.coneVector ω) :=
  A.eval_eq_krein_vector_readout_law ω B

/-- Readback: canonical cone vectors are fixed by `KreinSpace.jCLM`. -/
@[rep_depth krein]
theorem toCanonical_J_fixes_coneVector
    (ω : NormalPositive) :
    (A.toCanonical).J ((A.toCanonical).coneVector ω) =
      (A.toCanonical).coneVector ω :=
  NaturalConeStandardFormInterface.J_fixes_coneVector
    A.toCanonical ω (A.toCanonical_isNormalPositive ω)

end Adapter

/--
Compatibility data for an already supplied canonical interface and an
already supplied Hestenes/Krein carrier.

Use this when the canonical carrier was constructed elsewhere and must be
recorded as realized by a Hestenes/Krein model without replacing it by
`toCanonical`.
-/
@[rep_depth krein]
structure CanonicalRealizedByHestenesKrein
    (S : NaturalConeStandardFormInterface Op H NormalPositive)
    (B : _root_.InfoGeometry.Krein.HestenesKreinNaturalConeBridge.Bridge
      (H := H) (NormalPositive := NormalPositive) (Op := Op)) where
  /-- The canonical action agrees pointwise with the Hestenes/Krein action. -/
  act_eq :
    ∀ (A : Op) (ξ : H), S.act A ξ = B.act A ξ

  /-- The canonical reflection is the Krein/Tomita reflection. -/
  J_eq :
    ∀ ξ : H, S.J ξ = KreinSpace.jCLM (H := H) ξ

  /-- The canonical cone is the supplied Hestenes/Krein natural cone. -/
  cone_iff :
    ∀ ξ : H, ξ ∈ S.cone ↔ ξ ∈ B.naturalCone

  /-- Canonical cone vectors agree with Hestenes/Krein cone vectors. -/
  coneVector_eq :
    ∀ ω : NormalPositive, S.coneVector ω = B.coneVector ω

  /-- Canonical evaluation agrees with Hestenes/Krein evaluation. -/
  eval_eq :
    ∀ (ω : NormalPositive) (A : Op), S.eval ω A = B.eval ω A

  /-- Canonical readout agrees with the Krein inner product. -/
  innerReadout_eq :
    ∀ ξ η : H, S.innerReadout ξ η = KreinSpace.kreinInner (H := H) ξ η

namespace CanonicalRealizedByHestenesKrein

variable {S : NaturalConeStandardFormInterface Op H NormalPositive}
variable {B : _root_.InfoGeometry.Krein.HestenesKreinNaturalConeBridge.Bridge
  (H := H) (NormalPositive := NormalPositive) (Op := Op)}

/-- Readback: canonical evaluation is realized by the Hestenes/Krein evaluation. -/
@[rep_depth krein]
theorem eval_realized
    (R : CanonicalRealizedByHestenesKrein (H := H)
      (NormalPositive := NormalPositive) (Op := Op) S B)
    (ω : NormalPositive) (A : Op) :
    S.eval ω A = B.eval ω A :=
  CanonicalRealizedByHestenesKrein.eval_eq R ω A

/-- Readback: canonical evaluation is the Hestenes/Krein Krein-vector readout. -/
@[rep_depth krein]
theorem eval_eq_krein_readout
    (R : CanonicalRealizedByHestenesKrein (H := H)
      (NormalPositive := NormalPositive) (Op := Op) S B)
    (ω : NormalPositive) (A : Op) :
    S.eval ω A =
      KreinSpace.kreinInner (H := H) (B.act A (B.coneVector ω)) (B.coneVector ω) := by
  rw [CanonicalRealizedByHestenesKrein.eval_eq R ω A]
  exact B.eval_eq_krein_vector_readout_law ω A

/-- Readback: canonical cone membership matches Hestenes/Krein cone membership. -/
@[rep_depth krein]
theorem cone_mem_iff
    (R : CanonicalRealizedByHestenesKrein (H := H)
      (NormalPositive := NormalPositive) (Op := Op) S B)
    (ξ : H) :
    ξ ∈ S.cone ↔ ξ ∈ B.naturalCone :=
  CanonicalRealizedByHestenesKrein.cone_iff R ξ

/-- Readback: canonical reflection is the Krein/Tomita reflection. -/
@[rep_depth krein]
theorem J_eq_jCLM
    (R : CanonicalRealizedByHestenesKrein (H := H)
      (NormalPositive := NormalPositive) (Op := Op) S B)
    (ξ : H) :
    S.J ξ = KreinSpace.jCLM (H := H) ξ :=
  CanonicalRealizedByHestenesKrein.J_eq R ξ

/-- Readback: under realization `R`, `S.eval ω A` matches `S.innerReadout` on the
canonically represented `A`-action and cone vector. -/
@[rep_depth krein]
theorem eval_eq_canonical_innerReadout
    (R : CanonicalRealizedByHestenesKrein (H := H)
      (NormalPositive := NormalPositive) (Op := Op) S B)
    (ω : NormalPositive) (A : Op) :
    S.eval ω A = S.innerReadout (S.act A (S.coneVector ω)) (S.coneVector ω) := by
  rw [R.eval_eq_krein_readout ω A, R.innerReadout_eq, R.coneVector_eq ω, R.act_eq A (B.coneVector ω)]

/-- Readback: every Hestenes/Krein natural cone vector is fixed by `S.J` under `R`. -/
@[rep_depth krein]
theorem J_fixes_realized_coneVector
    (R : CanonicalRealizedByHestenesKrein (H := H)
      (NormalPositive := NormalPositive) (Op := Op) S B)
    (ω : NormalPositive) :
    S.J (S.coneVector ω) = S.coneVector ω := by
  rw [R.J_eq, R.coneVector_eq]
  exact B.J_fixes_cone_law (B.coneVector ω) (B.coneVector_mem_law ω)

end CanonicalRealizedByHestenesKrein

end Core

end InfoGeometry.Krein.HestenesStandardFormNaturalConeAdapter
