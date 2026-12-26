/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Physics.KreinFundamentalSymmetry
import InfoGeometry.Physics.ChiralHodgeDiracDrazinBerezinianBridge

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Physics.KreinHodgeDiracDrazin

open InfoGeometry.Canonical
open DrazinPeirceSpectralResolvent
open InfoGeometry.Physics.KreinFundamentalSymmetry
open InfoGeometry.Physics.ChiralHodgeDiracDrazinBerezinianBridge
open Matrix

/-- Uniqueness of the algebraic Drazin inverse in any associative ring. -/
theorem drazin_inverse_unique {R : Type*} [Ring R] {A : R}
    (C₁ C₂ : DrazinWitness A) : C₁.inverse = C₂.inverse := by
  have h12 : Commute C₁.inverse C₂.inverse := by
    have hA : Commute C₁.inverse A := C₁.commute.symm
    exact (drazin_commutant_inverse C₂ C₁.inverse hA)
  have hP12 : C₁.stable = C₂.stable := by
    have hA1 : Commute A C₁.inverse := C₁.commute
    have hA2 : Commute A C₂.inverse := C₂.commute
    let m := max C₁.index C₂.index
    have hm1 : C₁.index ≤ m := le_max_left _ _
    have hm2 : C₂.index ≤ m := le_max_right _ _
    have hpow1 : A ^ (m + 1) * C₁.inverse = A ^ m := drazin_power_cancel C₁ m hm1
    have hpow2 : A ^ (m + 1) * C₂.inverse = A ^ m := drazin_power_cancel C₂ m hm2
    have hP1eq : C₁.stable = A ^ (m + 1) * C₁.inverse ^ (m + 1) := (stable_power_factor C₁ m).symm
    have hP2eq : C₂.stable = A ^ (m + 1) * C₂.inverse ^ (m + 1) := (stable_power_factor C₂ m).symm
    have hleft : C₁.stable * C₂.stable = C₂.stable := by
      rw [hP2eq]
      calc
        C₁.stable * (A ^ (m + 1) * C₂.inverse ^ (m + 1))
          = (C₁.inverse * (A ^ (m + 1) * A)) * C₂.inverse ^ (m + 1) := by
            unfold DrazinWitness.stable
            rw [C₁.commute, mul_assoc C₁.inverse A _, ← mul_assoc A (A ^ (m + 1)) _,
                (Commute.pow_self A (m + 1)).eq.symm]
            noncomm_ring
        _ = (A ^ (m + 1) * C₁.inverse) * A * C₂.inverse ^ (m + 1) := by
            have hc : C₁.inverse * A ^ (m + 1) = A ^ (m + 1) * C₁.inverse :=
              ((show Commute C₁.inverse A from C₁.commute.symm).pow_right (m + 1)).eq
            rw [← mul_assoc C₁.inverse _ A, hc]
        _ = A ^ (m + 1) * C₂.inverse ^ (m + 1) := by
            rw [hpow1, ← pow_succ]
    have hright : C₂.stable * C₁.stable = C₁.stable := by
      rw [hP1eq]
      calc
        C₂.stable * (A ^ (m + 1) * C₁.inverse ^ (m + 1))
          = (C₂.inverse * (A ^ (m + 1) * A)) * C₁.inverse ^ (m + 1) := by
            unfold DrazinWitness.stable
            rw [C₂.commute, mul_assoc C₂.inverse A _, ← mul_assoc A (A ^ (m + 1)) _,
                (Commute.pow_self A (m + 1)).eq.symm]
            noncomm_ring
        _ = (A ^ (m + 1) * C₂.inverse) * A * C₁.inverse ^ (m + 1) := by
            have hc : C₂.inverse * A ^ (m + 1) = A ^ (m + 1) * C₂.inverse :=
              ((show Commute C₂.inverse A from C₂.commute.symm).pow_right (m + 1)).eq
            rw [← mul_assoc C₂.inverse _ A, hc]
        _ = A ^ (m + 1) * C₁.inverse ^ (m + 1) := by
            rw [hpow2, ← pow_succ]
    have hcommP : C₁.stable * C₂.stable = C₂.stable * C₁.stable := by
      exact (drazin_commutant_stable C₂ C₁.stable C₁.stable_commutes.symm).eq
    exact hright.symm.trans (hcommP.symm.trans hleft)
  calc
    C₁.inverse = C₁.inverse * C₁.stable := by
      unfold DrazinWitness.stable
      rw [← mul_assoc, C₁.reflexive]
    _ = C₁.inverse * C₂.stable := by rw [hP12]
    _ = C₁.inverse * (A * C₂.inverse) := rfl
    _ = C₁.stable * C₂.inverse := by
      unfold DrazinWitness.stable
      rw [← mul_assoc, ← C₁.commute]
    _ = C₂.stable * C₂.inverse := by rw [hP12]
    _ = C₂.inverse := C₂.inverse_support_left

/-- A Krein–Hodge–Dirac–Drazin triple: `δ = d♯` with respect to a fundamental symmetry `J`
commuting with chirality `Γ`. No positive-definiteness or semisimplicity is assumed. -/
structure KreinHodgeDrazinTriple (ι : Type*) [Fintype ι] [DecidableEq ι] where
  K : KreinSymmetry ι
  T : ChiralHodgeDrazinTriple ι
  δ_eq : T.δ = K.kreinAdjoint T.d
  J_comm_Γ : K.J * T.Γ = T.Γ * K.J

namespace KreinHodgeDrazinTriple

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (H : KreinHodgeDrazinTriple ι)

theorem D_kreinSelfAdjoint : H.K.IsKreinSelfAdjoint H.T.D := by
  unfold KreinSymmetry.IsKreinSelfAdjoint ChiralHodgeDrazinTriple.D
  rw [H.K.kreinAdjoint_add, ← H.δ_eq, H.δ_eq, H.K.kreinAdjoint_involutive, add_comm]

theorem laplacian_kreinSelfAdjoint :
    H.K.IsKreinSelfAdjoint (H.T.D * H.T.D) := by
  unfold KreinSymmetry.IsKreinSelfAdjoint
  rw [H.K.kreinAdjoint_mul, H.D_kreinSelfAdjoint]

/-- Transport a Drazin witness along the Krein adjoint for a Krein-self-adjoint operator. -/
def drazinWitnessAdjoint {A : Matrix ι ι ℝ} (hA : H.K.IsKreinSelfAdjoint A)
    (C : DrazinWitness A) : DrazinWitness A where
  inverse := H.K.kreinAdjoint C.inverse
  index := C.index
  commute := by
    calc
      A * H.K.kreinAdjoint C.inverse
        = H.K.kreinAdjoint A * H.K.kreinAdjoint C.inverse := by rw [hA]
      _ = H.K.kreinAdjoint (C.inverse * A) := (H.K.kreinAdjoint_mul C.inverse A).symm
      _ = H.K.kreinAdjoint (A * C.inverse) := by rw [C.commute]
      _ = H.K.kreinAdjoint C.inverse * H.K.kreinAdjoint A := H.K.kreinAdjoint_mul A C.inverse
      _ = H.K.kreinAdjoint C.inverse * A := by rw [hA]
  reflexive := by
    calc
      H.K.kreinAdjoint C.inverse * A * H.K.kreinAdjoint C.inverse
        = H.K.kreinAdjoint C.inverse * H.K.kreinAdjoint A * H.K.kreinAdjoint C.inverse := by
          rw [hA]
      _ = H.K.kreinAdjoint (C.inverse * A * C.inverse) := by
          rw [H.K.kreinAdjoint_mul, H.K.kreinAdjoint_mul, mul_assoc]
      _ = H.K.kreinAdjoint C.inverse := by rw [C.reflexive]
  power := by
    calc
      A ^ (C.index + 1) * H.K.kreinAdjoint C.inverse
        = H.K.kreinAdjoint (A ^ (C.index + 1)) * H.K.kreinAdjoint C.inverse := by
          rw [H.K.kreinAdjoint_pow, hA]
      _ = H.K.kreinAdjoint (C.inverse * A ^ (C.index + 1)) :=
          (H.K.kreinAdjoint_mul _ _).symm
      _ = H.K.kreinAdjoint (A ^ (C.index + 1) * C.inverse) := by
          rw [((show Commute A C.inverse from C.commute).pow_left (C.index + 1)).eq]
      _ = H.K.kreinAdjoint (A ^ C.index) := by rw [C.power]
      _ = A ^ C.index := by rw [H.K.kreinAdjoint_pow, hA]

theorem D_D_kreinSelfAdjoint : H.K.IsKreinSelfAdjoint H.T.D_D.inverse :=
  (drazin_inverse_unique (H.drazinWitnessAdjoint H.D_kreinSelfAdjoint H.T.D_D) H.T.D_D)

theorem P_kreinSelfAdjoint : H.K.IsKreinSelfAdjoint H.T.P := by
  unfold KreinSymmetry.IsKreinSelfAdjoint ChiralHodgeDrazinTriple.P DrazinWitness.stable
  rw [H.K.kreinAdjoint_mul, H.D_D_kreinSelfAdjoint, H.D_kreinSelfAdjoint, H.T.D_D.commute.symm]

theorem Q_kreinSelfAdjoint : H.K.IsKreinSelfAdjoint H.T.Q := by
  unfold KreinSymmetry.IsKreinSelfAdjoint ChiralHodgeDrazinTriple.Q DrazinWitness.radical
  rw [H.K.kreinAdjoint_sub, H.K.kreinAdjoint_one]
  exact congrArg (1 - ·) H.P_kreinSelfAdjoint

theorem N_kreinSelfAdjoint : H.K.IsKreinSelfAdjoint H.T.N := by
  unfold KreinSymmetry.IsKreinSelfAdjoint ChiralHodgeDrazinTriple.N
  rw [H.K.kreinAdjoint_mul, H.Q_kreinSelfAdjoint, H.D_kreinSelfAdjoint]
  exact (H.T.D_D.radical_commutes.symm).eq

/-- The Drazin active (`P`) and radical (`Q`) subspaces are Krein-orthogonal. -/
theorem krein_orthogonality_PQ (x y : ι → ℝ) :
    H.K.kreinInner (H.T.P.mulVec x) (H.T.Q.mulVec y) = 0 := by
  rw [H.K.kreinInner_selfAdjoint H.P_kreinSelfAdjoint, Matrix.mulVec_mulVec]
  have hPQ : H.T.P * H.T.Q = 0 := H.T.D_D.stable_radical_zero
  rw [hPQ, Matrix.zero_mulVec]
  simp [KreinSymmetry.kreinInner]

end KreinHodgeDrazinTriple

instance : Inhabited (KreinHodgeDrazinTriple (Fin 1)) where
  default :=
    { K :=
        { J := 1
          symm := Matrix.transpose_one
          sq := one_mul 1 }
      T :=
        { d := 0
          δ := 0
          Γ := 1
          d_sq := mul_zero 0
          δ_sq := mul_zero 0
          Γ_sq := one_mul 1
          Γ_d := by simp
          Γ_δ := by simp
          D_D :=
            { inverse := 0
              index := 1
              commute := by simp
              reflexive := by simp
              power := by simp } }
      δ_eq := by simp [KreinSymmetry.kreinAdjoint]
      J_comm_Γ := by simp }

end InfoGeometry.Physics.KreinHodgeDiracDrazin
