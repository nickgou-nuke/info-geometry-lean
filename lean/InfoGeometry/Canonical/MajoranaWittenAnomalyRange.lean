/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import InfoGeometry.Canonical.MajoranaWittenAnomaly

/-!
# Image and kernel at the exceptional Majorana parameters

The involution identities imply more than a nontrivial kernel at `v = ±i`:
the exceptional operators are square-zero and their image is exactly their
kernel. This file records that finite algebraic consequence on the concrete
Cantor function-space carrier used by `MajoranaWittenAnomaly`.
-/

noncomputable section

set_option autoImplicit false

namespace InfoGeometry.Canonical.MajoranaWittenAnomaly

open InfoGeometry.Canonical.OmegaBoundaryRepresentation
open InfoGeometry.Canonical.CantorChirality
open InfoGeometry.Canonical.CantorDiracPropagation

/-- Chiral spin-phase involution operator `K₃ = i D Γ`. -/
def K3Op : InfoGeometry.Canonical.OmegaBoundaryRepresentation.CantorOp :=
  Complex.I • (DiracOp * ChiralityOp)

private theorem K3Op_sq_eq_one : K3Op * K3Op = 1 := by
  have hGD : ∀ ψ : CantorSpace, ChiralityOp (DiracOp ψ) = -(DiracOp (ChiralityOp ψ)) := by
    intro ψ
    have h := congrArg (fun T : CantorOp => T ψ) DiracOp_anticommute_ChiralityOp
    have h' : DiracOp (ChiralityOp ψ) + ChiralityOp (DiracOp ψ) = 0 := by simpa using h
    exact eq_neg_of_add_eq_zero_right h'
  have hD2 : ∀ ψ : CantorSpace, DiracOp (DiracOp ψ) = ψ := fun ψ => by
    simpa using congrArg (fun T : CantorOp => T ψ) DiracOp_sq_eq_one
  have hC2 : ∀ ψ : CantorSpace, ChiralityOp (ChiralityOp ψ) = ψ := fun ψ => by
    simpa using congrArg (fun T : CantorOp => T ψ) ChiralityOp_sq_eq_one
  refine DFunLike.ext _ _ fun ψ => ?_
  change K3Op (K3Op ψ) = ψ
  simp only [K3Op, LinearMap.smul_apply, Module.End.mul_apply,
    map_smul, smul_smul, Complex.I_mul_I, hGD, map_neg, hD2, hC2, smul_neg, neg_smul,
    neg_neg, one_smul]

private theorem DiracOp_anticommute_K3 :
    DiracOp * K3Op + K3Op * DiracOp = 0 := by
  have hGD : ∀ ψ : CantorSpace, ChiralityOp (DiracOp ψ) = -(DiracOp (ChiralityOp ψ)) := by
    intro ψ
    have h := congrArg (fun T : CantorOp => T ψ) DiracOp_anticommute_ChiralityOp
    have h' : DiracOp (ChiralityOp ψ) + ChiralityOp (DiracOp ψ) = 0 := by simpa using h
    exact eq_neg_of_add_eq_zero_right h'
  have hD2 : ∀ ψ : CantorSpace, DiracOp (DiracOp ψ) = ψ := fun ψ => by
    simpa using congrArg (fun T : CantorOp => T ψ) DiracOp_sq_eq_one
  refine DFunLike.ext _ _ fun ψ => ?_
  change DiracOp (K3Op ψ) + K3Op (DiracOp ψ) = 0
  simp only [K3Op, LinearMap.smul_apply, Module.End.mul_apply,
    map_smul, hD2, hGD, map_neg, smul_neg, add_neg_cancel]

private theorem MassiveDiracOp_anticommute_K3 (v : ℂ) :
    MassiveDiracOp v * K3Op + K3Op * MassiveDiracOp v = 0 := by
  have hGD : ∀ ψ : CantorSpace, ChiralityOp (DiracOp ψ) = -(DiracOp (ChiralityOp ψ)) := by
    intro ψ
    have h := congrArg (fun T : CantorOp => T ψ) DiracOp_anticommute_ChiralityOp
    have h' : DiracOp (ChiralityOp ψ) + ChiralityOp (DiracOp ψ) = 0 := by simpa using h
    exact eq_neg_of_add_eq_zero_right h'
  have hD2 : ∀ ψ : CantorSpace, DiracOp (DiracOp ψ) = ψ := fun ψ => by
    simpa using congrArg (fun T : CantorOp => T ψ) DiracOp_sq_eq_one
  have hC2 : ∀ ψ : CantorSpace, ChiralityOp (ChiralityOp ψ) = ψ := fun ψ => by
    simpa using congrArg (fun T : CantorOp => T ψ) ChiralityOp_sq_eq_one
  refine DFunLike.ext _ _ fun ψ => ?_
  change (DiracOp + v • ChiralityOp) (K3Op ψ) + K3Op ((DiracOp + v • ChiralityOp) ψ) = 0
  simp only [LinearMap.add_apply, LinearMap.smul_apply,
    Module.End.mul_apply, K3Op, map_add, map_smul, hD2, hGD, hC2, map_neg,
    smul_neg, smul_add, smul_smul, neg_smul, one_smul]
  rw [mul_comm Complex.I v]
  abel

private theorem massive_dirac_kernel_at_i_iff (ψ : CantorSpace) :
    MassiveDiracOp Complex.I ψ = 0 ↔ K3Op ψ = -ψ := by
  have hmul : DiracOp * MassiveDiracOp Complex.I = 1 + K3Op := by
    unfold MassiveDiracOp K3Op
    rw [mul_add, DiracOp_sq_eq_one, mul_smul_comm]
  have hDK : DiracOp * K3Op = Complex.I • ChiralityOp := by
    unfold K3Op
    rw [mul_smul_comm, ← mul_assoc, DiracOp_sq_eq_one, one_mul]
  constructor
  · intro h
    have h1 := congrArg (fun x => DiracOp x) h
    have h2 : (DiracOp * MassiveDiracOp Complex.I) ψ = 0 := by simpa using h1
    rw [hmul] at h2
    have h3 : ψ + K3Op ψ = 0 := by simpa using h2
    exact eq_neg_of_add_eq_zero_right h3
  · intro h
    calc
      MassiveDiracOp Complex.I ψ = DiracOp ψ + (Complex.I • ChiralityOp) ψ := by
        simp [MassiveDiracOp]
      _ = DiracOp ψ + (DiracOp * K3Op) ψ := by rw [← hDK]
      _ = DiracOp ψ + DiracOp (K3Op ψ) := rfl
      _ = DiracOp ψ + DiracOp (-ψ) := by rw [h]
      _ = 0 := by rw [map_neg, add_neg_cancel]

private theorem massive_dirac_kernel_at_neg_i_iff (ψ : CantorSpace) :
    MassiveDiracOp (-Complex.I) ψ = 0 ↔ K3Op ψ = ψ := by
  have hmul : DiracOp * MassiveDiracOp (-Complex.I) = 1 - K3Op := by
    unfold MassiveDiracOp K3Op
    rw [mul_add, DiracOp_sq_eq_one, mul_smul_comm]
    refine DFunLike.ext _ _ fun ψ => ?_
    simp [sub_eq_add_neg]
  have hDK : DiracOp * K3Op = Complex.I • ChiralityOp := by
    unfold K3Op
    rw [mul_smul_comm, ← mul_assoc, DiracOp_sq_eq_one, one_mul]
  constructor
  · intro h
    have h1 := congrArg (fun x => DiracOp x) h
    have h2 : (DiracOp * MassiveDiracOp (-Complex.I)) ψ = 0 := by simpa using h1
    rw [hmul] at h2
    have h3 : ψ - K3Op ψ = 0 := by simpa using h2
    exact (sub_eq_zero.mp h3).symm
  · intro h
    calc
      MassiveDiracOp (-Complex.I) ψ = DiracOp ψ - (Complex.I • ChiralityOp) ψ := by
        simp [MassiveDiracOp, sub_eq_add_neg]
      _ = DiracOp ψ - (DiracOp * K3Op) ψ := by rw [← hDK]
      _ = DiracOp ψ - DiracOp (K3Op ψ) := rfl
      _ = DiracOp ψ - DiracOp ψ := by rw [h]
      _ = 0 := sub_self _

private theorem K3Op_apply_apply (f : CantorSpace) : K3Op (K3Op f) = f := by
  have h := congrArg (fun T : CantorOp => T f) K3Op_sq_eq_one
  simpa using h

private theorem K3Op_DiracOp (f : CantorSpace) : K3Op (DiracOp f) = -DiracOp (K3Op f) := by
  have h := congrArg (fun T : CantorOp => T f) DiracOp_anticommute_K3
  have h' : DiracOp (K3Op f) + K3Op (DiracOp f) = 0 := by simpa using h
  exact eq_neg_of_add_eq_zero_right h'

private theorem massive_dirac_kernel_at_i_nontrivial :
    ∃ ψ : CantorSpace, ψ ≠ 0 ∧ MassiveDiracOp Complex.I ψ = 0 := by
  let f : CantorSpace := fun _ => 1
  have hf : f ≠ 0 := by
    intro h
    have := congrFun h (fun _ => false)
    simp [f] at this
  by_cases hneg : f - K3Op f = 0
  · have hfix : K3Op f = f := (sub_eq_zero.mp hneg).symm
    refine ⟨DiracOp f, ?_, (massive_dirac_kernel_at_i_iff _).2 ?_⟩
    · intro h0
      apply hf
      calc
        f = DiracOp (DiracOp f) := (DiracOp_apply_apply f).symm
        _ = DiracOp 0 := by rw [h0]
        _ = 0 := map_zero _
    · rw [K3Op_DiracOp, hfix]
  · refine ⟨f - K3Op f, hneg, (massive_dirac_kernel_at_i_iff _).2 ?_⟩
    rw [map_sub, K3Op_apply_apply]
    abel

private theorem massive_dirac_kernel_at_neg_i_nontrivial :
    ∃ ψ : CantorSpace, ψ ≠ 0 ∧ MassiveDiracOp (-Complex.I) ψ = 0 := by
  let f : CantorSpace := fun _ => 1
  have hf : f ≠ 0 := by
    intro h
    have := congrFun h (fun _ => false)
    simp [f] at this
  by_cases hpos : f + K3Op f = 0
  · have hfix : K3Op f = -f := eq_neg_of_add_eq_zero_right hpos
    refine ⟨DiracOp f, ?_, (massive_dirac_kernel_at_neg_i_iff _).2 ?_⟩
    · intro h0
      apply hf
      calc
        f = DiracOp (DiracOp f) := (DiracOp_apply_apply f).symm
        _ = DiracOp 0 := by rw [h0]
        _ = 0 := map_zero _
    · rw [K3Op_DiracOp, hfix, map_neg, neg_neg]
  · refine ⟨f + K3Op f, hpos, (massive_dirac_kernel_at_neg_i_iff _).2 ?_⟩
    rw [map_add, K3Op_apply_apply]
    abel

/-- The operator product in the reverse order at `v = i`. -/
theorem MassiveDiracOp_mul_DiracOp_at_i :
    MassiveDiracOp Complex.I * DiracOp = 1 - K3Op := by
  have hGD : ChiralityOp * DiracOp = -(DiracOp * ChiralityOp) := by
    have h := DiracOp_anticommute_ChiralityOp
    rw [add_comm] at h
    exact eq_neg_of_add_eq_zero_left h
  calc
    MassiveDiracOp Complex.I * DiracOp =
        DiracOp * DiracOp + (Complex.I • ChiralityOp) * DiracOp := by
          rw [MassiveDiracOp, add_mul]
    _ = 1 + Complex.I • (ChiralityOp * DiracOp) := by
          rw [DiracOp_sq_eq_one, smul_mul_assoc]
    _ = 1 - Complex.I • (DiracOp * ChiralityOp) := by
          rw [hGD, smul_neg]
          congr 1
    _ = 1 - K3Op := by rfl

/-- The operator product in the reverse order at `v = -i`. -/
theorem MassiveDiracOp_mul_DiracOp_at_neg_i :
    MassiveDiracOp (-Complex.I) * DiracOp = 1 + K3Op := by
  have hGD : ChiralityOp * DiracOp = -(DiracOp * ChiralityOp) := by
    have h := DiracOp_anticommute_ChiralityOp
    rw [add_comm] at h
    exact eq_neg_of_add_eq_zero_left h
  calc
    MassiveDiracOp (-Complex.I) * DiracOp =
        DiracOp * DiracOp + ((-Complex.I) • ChiralityOp) * DiracOp := by
          rw [MassiveDiracOp, add_mul]
    _ = 1 + (-Complex.I) • (ChiralityOp * DiracOp) := by
          rw [DiracOp_sq_eq_one, smul_mul_assoc]
    _ = 1 + Complex.I • (DiracOp * ChiralityOp) := by
          rw [hGD, smul_neg]
          module
    _ = 1 + K3Op := by rfl

/-- The `v = i` operator acts only on the positive `K₃` sector. -/
theorem MassiveDiracOp_mul_K3_at_i :
    MassiveDiracOp Complex.I * K3Op = MassiveDiracOp Complex.I := by
  have hMD := MassiveDiracOp_mul_DiracOp_at_i
  have hKΓ : K3Op * ChiralityOp = Complex.I • DiracOp := by
    unfold K3Op
    rw [smul_mul_assoc, mul_assoc, ChiralityOp_sq_eq_one, mul_one]
  calc
    MassiveDiracOp Complex.I * K3Op =
        Complex.I • (MassiveDiracOp Complex.I * (DiracOp * ChiralityOp)) := by
          simp only [K3Op, mul_smul_comm]
    _ = Complex.I • ((MassiveDiracOp Complex.I * DiracOp) * ChiralityOp) := by
          rw [mul_assoc]
    _ = Complex.I • ((1 - K3Op) * ChiralityOp) := by rw [hMD]
    _ = Complex.I • ChiralityOp - Complex.I • (K3Op * ChiralityOp) := by
          rw [sub_mul, one_mul, smul_sub]
    _ = Complex.I • ChiralityOp - Complex.I • (Complex.I • DiracOp) := by
          rw [hKΓ]
    _ = MassiveDiracOp Complex.I := by
          simp [MassiveDiracOp, smul_smul, Complex.I_mul_I]
          module

/-- The `v = -i` operator acts only on the negative `K₃` sector. -/
theorem MassiveDiracOp_mul_K3_at_neg_i :
    MassiveDiracOp (-Complex.I) * K3Op = -MassiveDiracOp (-Complex.I) := by
  have hMD := MassiveDiracOp_mul_DiracOp_at_neg_i
  have hKΓ : K3Op * ChiralityOp = Complex.I • DiracOp := by
    unfold K3Op
    rw [smul_mul_assoc, mul_assoc, ChiralityOp_sq_eq_one, mul_one]
  calc
    MassiveDiracOp (-Complex.I) * K3Op =
        Complex.I • (MassiveDiracOp (-Complex.I) * (DiracOp * ChiralityOp)) := by
          simp only [K3Op, mul_smul_comm]
    _ = Complex.I • ((MassiveDiracOp (-Complex.I) * DiracOp) * ChiralityOp) := by
          rw [mul_assoc]
    _ = Complex.I • ((1 + K3Op) * ChiralityOp) := by rw [hMD]
    _ = Complex.I • ChiralityOp + Complex.I • (K3Op * ChiralityOp) := by
          rw [add_mul, one_mul, smul_add]
    _ = Complex.I • ChiralityOp + Complex.I • (Complex.I • DiracOp) := by
          rw [hKΓ]
    _ = -MassiveDiracOp (-Complex.I) := by
          simp [MassiveDiracOp, smul_smul, Complex.I_mul_I]
          module

/-- At `v = i` the massive operator is nilpotent of order at most two. -/
theorem massive_dirac_square_at_i :
    MassiveDiracOp Complex.I * MassiveDiracOp Complex.I = 0 := by
  rw [massive_dirac_sq]
  simp [Complex.I_sq]

/-- At `v = -i` the massive operator is nilpotent of order at most two. -/
theorem massive_dirac_square_at_neg_i :
    MassiveDiracOp (-Complex.I) * MassiveDiracOp (-Complex.I) = 0 := by
  rw [massive_dirac_sq]
  simp [Complex.I_sq]

/-- The range at `v = i` is precisely the negative eigenspace of `K₃`. -/
theorem massive_dirac_range_at_i_iff (ψ : CantorSpace) :
    ψ ∈ Set.range (MassiveDiracOp Complex.I) ↔ K3Op ψ = -ψ := by
  constructor
  · rintro ⟨x, rfl⟩
    have hanti := congrArg (fun T : CantorOp => T x)
      (MassiveDiracOp_anticommute_K3 Complex.I)
    have hright := congrArg (fun T : CantorOp => T x)
      MassiveDiracOp_mul_K3_at_i
    change MassiveDiracOp Complex.I (K3Op x) +
        K3Op (MassiveDiracOp Complex.I x) = 0 at hanti
    change MassiveDiracOp Complex.I (K3Op x) =
        MassiveDiracOp Complex.I x at hright
    rw [hright] at hanti
    exact eq_neg_of_add_eq_zero_right hanti
  · intro hψ
    refine ⟨(1 / 2 : ℂ) • DiracOp ψ, ?_⟩
    have hMD := congrArg (fun T : CantorOp => T ψ)
      MassiveDiracOp_mul_DiracOp_at_i
    change MassiveDiracOp Complex.I (DiracOp ψ) = ψ - K3Op ψ at hMD
    change MassiveDiracOp Complex.I ((1 / 2 : ℂ) • DiracOp ψ) = ψ
    rw [map_smul, hMD, hψ]
    module

/-- The range at `v = -i` is precisely the positive eigenspace of `K₃`. -/
theorem massive_dirac_range_at_neg_i_iff (ψ : CantorSpace) :
    ψ ∈ Set.range (MassiveDiracOp (-Complex.I)) ↔ K3Op ψ = ψ := by
  constructor
  · rintro ⟨x, rfl⟩
    have hanti := congrArg (fun T : CantorOp => T x)
      (MassiveDiracOp_anticommute_K3 (-Complex.I))
    have hright := congrArg (fun T : CantorOp => T x)
      MassiveDiracOp_mul_K3_at_neg_i
    change MassiveDiracOp (-Complex.I) (K3Op x) +
        K3Op (MassiveDiracOp (-Complex.I) x) = 0 at hanti
    change MassiveDiracOp (-Complex.I) (K3Op x) =
        -MassiveDiracOp (-Complex.I) x at hright
    rw [hright] at hanti
    have hneg : -(MassiveDiracOp (-Complex.I) x) =
        -(K3Op (MassiveDiracOp (-Complex.I) x)) :=
      eq_neg_of_add_eq_zero_left hanti
    exact (neg_injective hneg).symm
  · intro hψ
    refine ⟨(1 / 2 : ℂ) • DiracOp ψ, ?_⟩
    have hMD := congrArg (fun T : CantorOp => T ψ)
      MassiveDiracOp_mul_DiracOp_at_neg_i
    change MassiveDiracOp (-Complex.I) (DiracOp ψ) = ψ + K3Op ψ at hMD
    change MassiveDiracOp (-Complex.I) ((1 / 2 : ℂ) • DiracOp ψ) = ψ
    rw [map_smul, hMD, hψ]
    module

/-- At `v = i`, the range and kernel of the nilpotent operator coincide. -/
theorem massive_dirac_range_eq_kernel_at_i :
    Set.range (MassiveDiracOp Complex.I) =
      {ψ : CantorSpace | MassiveDiracOp Complex.I ψ = 0} := by
  ext ψ
  constructor
  · intro hψ
    exact (massive_dirac_kernel_at_i_iff ψ).2
      ((massive_dirac_range_at_i_iff ψ).1 hψ)
  · intro hψ
    exact (massive_dirac_range_at_i_iff ψ).2
      ((massive_dirac_kernel_at_i_iff ψ).1 hψ)

/-- At `v = -i`, the range and kernel of the nilpotent operator coincide. -/
theorem massive_dirac_range_eq_kernel_at_neg_i :
    Set.range (MassiveDiracOp (-Complex.I)) =
      {ψ : CantorSpace | MassiveDiracOp (-Complex.I) ψ = 0} := by
  ext ψ
  constructor
  · intro hψ
    exact (massive_dirac_kernel_at_neg_i_iff ψ).2
      ((massive_dirac_range_at_neg_i_iff ψ).1 hψ)
  · intro hψ
    exact (massive_dirac_range_at_neg_i_iff ψ).2
      ((massive_dirac_kernel_at_neg_i_iff ψ).1 hψ)

/-- The exceptional operator at `v = i` is nonzero, since its range contains
the already constructed nonzero negative `K₃` eigenvector. -/
theorem massive_dirac_at_i_ne_zero : MassiveDiracOp Complex.I ≠ 0 := by
  intro hzero
  obtain ⟨ψ, hψ, hker⟩ := massive_dirac_kernel_at_i_nontrivial
  have hrange : ψ ∈ Set.range (MassiveDiracOp Complex.I) := by
    exact (massive_dirac_range_at_i_iff ψ).2
      ((massive_dirac_kernel_at_i_iff ψ).1 hker)
  obtain ⟨x, hx⟩ := hrange
  have hψzero : ψ = 0 := by
    rw [← hx, hzero]
    rfl
  exact hψ hψzero

/-- The exceptional operator at `v = -i` is nonzero as well. -/
theorem massive_dirac_at_neg_i_ne_zero : MassiveDiracOp (-Complex.I) ≠ 0 := by
  intro hzero
  obtain ⟨ψ, hψ, hker⟩ := massive_dirac_kernel_at_neg_i_nontrivial
  have hrange : ψ ∈ Set.range (MassiveDiracOp (-Complex.I)) := by
    exact (massive_dirac_range_at_neg_i_iff ψ).2
      ((massive_dirac_kernel_at_neg_i_iff ψ).1 hker)
  obtain ⟨x, hx⟩ := hrange
  have hψzero : ψ = 0 := by
    rw [← hx, hzero]
    rfl
  exact hψ hψzero

#print axioms MassiveDiracOp_mul_DiracOp_at_i
#print axioms MassiveDiracOp_mul_DiracOp_at_neg_i
#print axioms MassiveDiracOp_mul_K3_at_i
#print axioms MassiveDiracOp_mul_K3_at_neg_i
#print axioms massive_dirac_square_at_i
#print axioms massive_dirac_square_at_neg_i
#print axioms massive_dirac_range_at_i_iff
#print axioms massive_dirac_range_at_neg_i_iff
#print axioms massive_dirac_range_eq_kernel_at_i
#print axioms massive_dirac_range_eq_kernel_at_neg_i
#print axioms massive_dirac_at_i_ne_zero
#print axioms massive_dirac_at_neg_i_ne_zero

end InfoGeometry.Canonical.MajoranaWittenAnomaly
