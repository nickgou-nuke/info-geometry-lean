/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Statements.WeylHeisenbergPin55GeneratorsStatement
import InfoGeometry.Physics.FMDWeylHeisenbergSymplectic
import InfoGeometry.OperatorAlgebra.Cl55Pin55GeneratorRelations

/-!
# Verified Bridge: Weyl–Heisenberg & `O(5,5) / Spin(5,5) / Pin⁻(5,5)` Generators
-/

namespace InfoGeometry.Statements

open InfoGeometry.Physics.FMDWeylHeisenbergSymplectic
open InfoGeometry.OperatorAlgebra.Cl55Pin55GeneratorRelations

theorem weyl_heisenberg_pin55_generators_proved : WeylHeisenbergPin55GeneratorsClaim := by
  refine ⟨?_, ?_⟩
  · intro r₁ p₁ r₂ p₂ θ₁ θ₂ lam
    refine ⟨?_, ?_⟩
    · have hcomm := whComm_eq ⟨r₁, p₁, θ₁⟩ ⟨r₂, p₂, θ₂⟩
      have hr : (whComm ⟨r₁, p₁, θ₁⟩ ⟨r₂, p₂, θ₂⟩).r = 0 := congrArg WeylHeisenberg3D.r hcomm
      have hp : (whComm ⟨r₁, p₁, θ₁⟩ ⟨r₂, p₂, θ₂⟩).p = 0 := congrArg WeylHeisenberg3D.p hcomm
      have hθ : (whComm ⟨r₁, p₁, θ₁⟩ ⟨r₂, p₂, θ₂⟩).θ = symplecticOmega r₁ p₁ r₂ p₂ :=
        congrArg WeylHeisenberg3D.θ hcomm
      exact Prod.ext hr (Prod.ext hp hθ)
    · exact symplecticOmega_squeeze lam r₁ p₁ r₂ p₂
  · intro A _ c cdag hc2 hcd2 hc hcd hcc i j
    let S : CAR5System A :=
      { c := c
        cdag := cdag
        c_sq := hc2
        cdag_sq := hcd2
        c_anticomm := hc
        cdag_anticomm := hcd
        c_cdag_anticomm := hcc }
    refine ⟨S.γPlus_sq i, S.γMinus_sq i, S.pinMinus_refl_self i, ?_, ?_, ?_, ?_, ?_⟩
    · intro hij
      exact S.pinMinus_refl_other_minus hij
    · intro hij
      exact S.spin55_compact_bivector_comm_left hij
    · exact S.chiralOp_eq_neg_γPlus_γMinus i
    · exact S.chiralOp_sq i
    · exact S.chiralOp_anticomm_γPlus i

end InfoGeometry.Statements
