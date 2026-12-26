/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Physics.AdelicKleinPinWeilDescent

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Physics.AdelicSmithExamples
open InfoGeometry.Arithmetic.IntegralDeterminantalIdeal
open InfoGeometry.Arithmetic.SmithAdelicSynthesisHeight
open InfoGeometry.Physics.AdelicDrazinKuboBerezinian
open InfoGeometry.Canonical.DrazinPeirceSpectralResolvent

def exampleS : Matrix (Fin 2) (Fin 2) ℤ := !![2,0;0,6]

theorem example_det : exampleS.det=12 := by
  norm_num [exampleS,Matrix.det_fin_two]

theorem example_top_divisor : divisor exampleS 2=12 := by
  rw [divisor_top,example_det]
  decide

theorem example_first_divisor : divisor exampleS 1=2 := by
  have he : determinantalIdeal exampleS 1=Ideal.span ({(2:ℤ)} : Set ℤ) := by
    apply le_antisymm
    · apply (ideal_le_iff _ _ _).mpr
      intro r c
      rw [Matrix.det_unique,Ideal.mem_span_singleton]
      change (2 : ℤ) ∣ exampleS (r 0) (c 0)
      have hr : r 0=0 ∨ r 0=1 := by omega
      have hc : c 0=0 ∨ c 0=1 := by omega
      rcases hr with hr|hr <;> rcases hc with hc|hc <;> norm_num [exampleS,hr,hc]
    · apply Ideal.span_le.mpr
      intro x hx
      have hh : x=(2:ℤ) := by simpa using hx
      subst x
      have h := minor_mem exampleS 1 (fun _ => 0) (fun _ => 0)
      simpa [Matrix.det_unique,exampleS] using h
  rw [divisor,he,norm_span]
  decide

/-- Scalar two has trivial Drazin radical over ℚ, but its reduction in
characteristic two vanishes. Arithmetic valuation is not Drazin index. -/
def scalarTwoDrazin : DrazinWitness (2:ℚ) where
  inverse := 1/2
  index := 0
  commute := by norm_num
  reflexive := by norm_num
  power := by norm_num

theorem scalar_two_radical_zero : scalarTwoDrazin.radical=0 := by
  norm_num [DrazinWitness.radical,DrazinWitness.stable,scalarTwoDrazin]

theorem scalar_two_mod_two : (2 : ZMod 2)=0 := by decide

end InfoGeometry.Physics.AdelicSmithExamples
