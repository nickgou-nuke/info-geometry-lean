/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Twistor.FiniteAmbitwistorParaKahler
import InfoGeometry.OperatorAlgebra.RecursivePeirceTowerMartingale
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Real-linear form of the finite ambitwistor Peirce model

Restrict scalars on the repository's existing complex endomorphism carrier. This transports its
actual `(1,4,1)` Peirce partition and incidence commutator to real-linear endomorphisms. An
explicit product basis gives an algebra equivalence with `Matrix (Fin 12) (Fin 12) ℝ`. Its final
finite reindexing is noncanonical; compatibility with the existing `to_doubled_real` ordering
and a displayed `(2,8,2)` block form for the projectors remain separate theorems.
-/

namespace InfoGeometry.OperatorAlgebra.RealifiedFiniteAmbitwistorBridge

noncomputable section

open InfoGeometry.Twistor.FiniteAmbitwistorParaKahler
open InfoGeometry.OperatorAlgebra.RecursivePeirceTower

abbrev Carrier := PeirceHeisenbergCarrier

/-- The existing complex `(1,4,1)` carrier has real dimension twelve. This records its
real vector-space size without asserting a chosen matrix basis for its endomorphisms. -/
theorem carrier_finrank_real : Module.finrank ℝ Carrier = 12 := by
  simp [Carrier, PeirceHeisenbergCarrier,
    Module.finrank_prod, Module.finrank_pi_fintype, Complex.finrank_real_complex]

/-- Basis indices for a real form of the two-component spinor. -/
abbrev SpinorRealBasisIndex := (_ : Fin 2) × Fin 2

/-- Basis indices for the two-spinor twistor summand. -/
abbrev TwistorRealBasisIndex := SpinorRealBasisIndex ⊕ SpinorRealBasisIndex

/-- Basis indices retain the scalar, twistor, scalar Peirce order. -/
abbrev CarrierRealBasisIndex := Fin 2 ⊕ (TwistorRealBasisIndex ⊕ Fin 2)

theorem carrierRealBasisIndex_card : Fintype.card CarrierRealBasisIndex = 12 := by
  simp [CarrierRealBasisIndex, TwistorRealBasisIndex, SpinorRealBasisIndex,
    Fintype.card_sigma]

/-- Product basis built from `1,I` in each complex coordinate. Its index retains the three
Peirce summands before the final finite reindexing. -/
noncomputable def carrierRealBasis : Module.Basis CarrierRealBasisIndex ℝ Carrier :=
  Complex.basisOneI.prod
    (((Pi.basis fun _ : Fin 2 => Complex.basisOneI).prod
      (Pi.basis fun _ : Fin 2 => Complex.basisOneI)).prod Complex.basisOneI)

/-- Reindex the explicit real and imaginary coordinate basis by `Fin 12`. The enumeration is
the standard finite-equivalence choice; a separately stated coordinate theorem is required
before identifying it with any external `to_doubled_real` ordering. -/
noncomputable def carrierRealBasisFin12 : Module.Basis (Fin 12) ℝ Carrier :=
  carrierRealBasis.reindex (Fintype.equivFinOfCardEq carrierRealBasisIndex_card)

/-- The real-linear endomorphism algebra of the carrier is a concrete `12 × 12` real matrix
algebra in the explicit product basis. -/
noncomputable def carrierEndMatrixEquiv :
    Module.End ℝ Carrier ≃ₐ[ℝ] Matrix (Fin 12) (Fin 12) ℝ :=
  LinearMap.toMatrixAlgEquiv carrierRealBasisFin12

/-- The same complex-linear endomorphism, viewed as a real-linear endomorphism. -/
def toRealEnd : Module.End ℂ Carrier →+* Module.End ℝ Carrier where
  toFun f := f.restrictScalars ℝ
  map_one' := LinearMap.ext fun _ => rfl
  map_mul' _ _ := LinearMap.ext fun _ => rfl
  map_zero' := LinearMap.ext fun _ => rfl
  map_add' _ _ := LinearMap.ext fun _ => rfl

@[simp]
theorem toRealEnd_apply (f : Module.End ℂ Carrier) (x : Carrier) :
    toRealEnd f x = f x := rfl

theorem toRealEnd_injective : Function.Injective toRealEnd := by
  intro f g h
  exact LinearMap.ext fun x => congrArg (fun F : Module.End ℝ Carrier => F x) h

/-- The real-linear operator implementing multiplication by `i` on the carrier. -/
def complexStructure : Module.End ℝ Carrier where
  toFun x := Complex.I • x
  map_add' x y := by simp [smul_add]
  map_smul' r x := by
    change Complex.I • (r • x) = r • (Complex.I • x)
    exact smul_comm Complex.I r x

@[simp]
theorem complexStructure_apply (x : Carrier) : complexStructure x = Complex.I • x := rfl

/-- Complex scalar multiplication, split into the real and imaginary directions. -/
theorem complex_smul_parts (c : ℂ) (x : Carrier) :
    c • x = c.re • x + c.im • (Complex.I • x) := by
  have hc : c = (c.re : ℂ) + (c.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  conv_lhs => rw [hc]
  rw [add_smul, mul_smul]
  rfl

/-- A real-linear endomorphism commuting with the complex structure lifts uniquely to a
complex-linear endomorphism of the original carrier. -/
def complexLinearOfCommutingRealEnd (F : Module.End ℝ Carrier)
    (hF : Commute F complexStructure) : Module.End ℂ Carrier where
  toFun := F
  map_add' := F.map_add
  map_smul' := by
    intro c x
    have hI : F (Complex.I • x) = Complex.I • F x := by
      have h := congrArg (fun G : Module.End ℝ Carrier => G x) hF.eq
      simpa [complexStructure, Module.End.mul_apply] using h
    calc
      F (c • x) = F (c.re • x + c.im • (Complex.I • x)) := by
        rw [complex_smul_parts]
      _ = c.re • F x + c.im • (Complex.I • F x) := by
        rw [map_add, map_smul, map_smul, hI]
      _ = c • F x := (complex_smul_parts c (F x)).symm

@[simp]
theorem toRealEnd_complexLinearOfCommutingRealEnd (F : Module.End ℝ Carrier)
    (hF : Commute F complexStructure) :
    toRealEnd (complexLinearOfCommutingRealEnd F hF) = F :=
  LinearMap.ext fun _ => rfl

/-- The image of scalar restriction is exactly the commutant of multiplication by `i`.
This is the carrier-level counterpart of the matrix realification commutant theorem. -/
theorem toRealEnd_range_iff_commutes_complexStructure (F : Module.End ℝ Carrier) :
    F ∈ Set.range toRealEnd ↔ Commute F complexStructure := by
  constructor
  · rintro ⟨f, rfl⟩
    change toRealEnd f * complexStructure = complexStructure * toRealEnd f
    exact LinearMap.ext fun x => map_smul f Complex.I x
  · intro hF
    exact ⟨complexLinearOfCommutingRealEnd F hF,
      toRealEnd_complexLinearOfCommutingRealEnd F hF⟩

/-- Restriction of scalars transports the complete orthogonal Peirce partition. -/
def realAmbitwistorPeircePartition :
    PeircePartition (Module.End ℝ Carrier) (Fin 3) where
  proj i := toRealEnd (ambitwistorPeircePartition.proj i)
  idem i := by
    rw [← map_mul, ambitwistorPeircePartition.idem]
  orthog hij := by
    rw [← map_mul, ambitwistorPeircePartition.orthog hij, map_zero]
  complete := by
    rw [← map_sum, ambitwistorPeircePartition.complete, map_one]

/-- The real-linearized dual row remains in the first-to-middle Peirce corner. -/
theorem realifiedDualRow_is_peirceBlock (W : DualTwistor4) :
    realAmbitwistorPeircePartition.peirceBlock 0 1 (toRealEnd (ambitwistorDualRow W)) =
      toRealEnd (ambitwistorDualRow W) := by
  change toRealEnd
      (ambitwistorPeircePartition.peirceBlock 0 1 (ambitwistorDualRow W)) = _
  rw [ambitwistorDualRow_is_peirceBlock]

/-- The real-linearized primal column remains in the middle-to-last Peirce corner. -/
theorem realifiedPrimalColumn_is_peirceBlock (Z : InfoGeometry.Twistor.PenroseIncidence.Twistor4) :
    realAmbitwistorPeircePartition.peirceBlock 1 2 (toRealEnd (ambitwistorPrimalColumn Z)) =
      toRealEnd (ambitwistorPrimalColumn Z) := by
  change toRealEnd
      (ambitwistorPeircePartition.peirceBlock 1 2 (ambitwistorPrimalColumn Z)) = _
  rw [ambitwistorPrimalColumn_is_peirceBlock]

/-- The real-linearized center remains in the first-to-last Peirce corner. -/
theorem realifiedCenter_is_peirceBlock :
    realAmbitwistorPeircePartition.peirceBlock 0 2 (toRealEnd ambitwistorPeirceCenter) =
      toRealEnd ambitwistorPeirceCenter := by
  change toRealEnd
      (ambitwistorPeircePartition.peirceBlock 0 2 ambitwistorPeirceCenter) = _
  rw [ambitwistorPeirceCenter_is_peirceBlock]

/-- The real-linear row and column retain the same finite Peirce commutator coefficient. -/
theorem realified_ambitwistor_commutator (W : DualTwistor4)
    (Z : InfoGeometry.Twistor.PenroseIncidence.Twistor4) :
    toRealEnd (ambitwistorDualRow W) * toRealEnd (ambitwistorPrimalColumn Z) -
      toRealEnd (ambitwistorPrimalColumn Z) * toRealEnd (ambitwistorDualRow W) =
        toRealEnd (ambitwistorPairing W Z • ambitwistorPeirceCenter) := by
  calc
    _ = toRealEnd
          (ambitwistorDualRow W * ambitwistorPrimalColumn Z -
            ambitwistorPrimalColumn Z * ambitwistorDualRow W) := by
          simp only [map_sub, map_mul]
    _ = toRealEnd (ambitwistorPairing W Z • ambitwistorPeirceCenter) :=
          congrArg toRealEnd (ambitwistorPeirce_commutator W Z)

/-- Ambitwistor incidence is still exactly vanishing of the commutator after restricting
the existing endomorphisms to real scalars. -/
theorem isAmbitwistor_iff_realified_commutator_eq_zero
    (W : DualTwistor4) (Z : InfoGeometry.Twistor.PenroseIncidence.Twistor4) :
    IsAmbitwistor W Z ↔
      toRealEnd (ambitwistorDualRow W) * toRealEnd (ambitwistorPrimalColumn Z) -
        toRealEnd (ambitwistorPrimalColumn Z) * toRealEnd (ambitwistorDualRow W) = 0 := by
  rw [isAmbitwistor_iff_peirce_commutator_eq_zero]
  constructor
  · intro h
    simpa only [map_sub, map_mul, map_zero] using congrArg toRealEnd h
  · intro h
    apply toRealEnd_injective
    simpa only [map_sub, map_mul, map_zero] using h

/-- The central corner remains non-identity after restriction to real scalars. -/
theorem realAmbitwistorCenter_ne_one :
    toRealEnd ambitwistorPeirceCenter ≠ (1 : Module.End ℝ Carrier) := by
  intro h
  exact ambitwistorPeirceCenter_ne_one
    (toRealEnd_injective (by simpa using h))

#print axioms toRealEnd
#print axioms complexStructure
#print axioms complex_smul_parts
#print axioms complexLinearOfCommutingRealEnd
#print axioms toRealEnd_range_iff_commutes_complexStructure
#print axioms carrier_finrank_real
#print axioms carrierRealBasisIndex_card
#print axioms carrierRealBasis
#print axioms carrierEndMatrixEquiv
#print axioms realAmbitwistorPeircePartition
#print axioms realifiedDualRow_is_peirceBlock
#print axioms realifiedPrimalColumn_is_peirceBlock
#print axioms realifiedCenter_is_peirceBlock
#print axioms realified_ambitwistor_commutator
#print axioms isAmbitwistor_iff_realified_commutator_eq_zero
#print axioms realAmbitwistorCenter_ne_one

end

end InfoGeometry.OperatorAlgebra.RealifiedFiniteAmbitwistorBridge
