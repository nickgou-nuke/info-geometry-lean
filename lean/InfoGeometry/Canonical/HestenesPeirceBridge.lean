/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.HestenesCurrentAlgebra
import Mathlib.Algebra.Ring.Defs
set_option autoImplicit false

/-!
# Hestenes–Peirce Spine Bridge

This module proves the exact algebraic bridge between the Hestenes current
algebra in native `Cl_{1,3}(ℝ)` and the Peirce operator spine vocabulary.

For any even spinor `ψ ∈ Cl⁺_{1,3}(ℝ)` with non‑vanishing invariant

```
v = (scalarInvariant ψ)² + (pseudoscalarInvariant ψ)² ≠ 0,
```

the Hestenes polar and axial currents

```
J = diracCurrent ψ,    K = axialCurrent ψ
```

decompose into two opposite square‑zero currents

```
J₊ = ½ (J + K),    J₋ = ½ (J - K)
```

which satisfy the Peirce spine identities with idempotent
`P = J₊ J₋ / v`, grading involution `S = K J / v`,
Jordan mass `Φ = J`, and Peirce component `J_Peirce = K`.

All proofs use only the existing theorems in `HestenesCurrentAlgebra.lean`.
-/

open HestenesCl14 HestenesCurrentAlgebra

namespace InfoGeometry.OperatorAlgebra.PeirceSpine.HestenesPeirceBridge

/-- Invariant scalar `v = s² + p²` appearing in the Hestenes square identities:
    J² = v·1,  K² = -v·1,  {J, K} = 0. -/
noncomputable def Hestenes_v (ψ : ClPlus14) : ℝ :=
  (scalarInvariant ψ) ^ 2 + (pseudoscalarInvariant ψ) ^ 2

/-- The Hestenes polar (vector / Dirac) current. -/
noncomputable def J_polar (ψ : ClPlus14) : Cl14 := diracCurrent ψ

/-- The Hestenes axial (chiral) current. -/
noncomputable def J_axial (ψ : ClPlus14) : Cl14 := axialCurrent ψ

/-- The two opposite null (square‑zero) currents built from J and K. -/
noncomputable def J_plus (ψ : ClPlus14) : Cl14 := (1 / 2 : ℝ) • (J_polar ψ + J_axial ψ)
noncomputable def J_minus (ψ : ClPlus14) : Cl14 := (1 / 2 : ℝ) • (J_polar ψ - J_axial ψ)

/-- The Peirce idempotent `P = J₊ J₋ / v` (scalar‑multiplied even element). -/
noncomputable def Peirce_P {ψ : ClPlus14} (_hv : Hestenes_v ψ ≠ 0) : Cl14 :=
  (Hestenes_v ψ)⁻¹ • (J_plus ψ * J_minus ψ)

/-- The Peirce grading involution `S = K J / v`. -/
noncomputable def Peirce_S {ψ : ClPlus14} (_hv : Hestenes_v ψ ≠ 0) : Cl14 :=
  (Hestenes_v ψ)⁻¹ • (J_axial ψ * J_polar ψ)

section NullCurrentIdentities

theorem J_plus_sq_zero (ψ : ClPlus14) : J_plus ψ * J_plus ψ = 0 := by
  have hJ_sq : J_polar ψ * J_polar ψ = (Hestenes_v ψ : ℝ) • (1 : Cl14) :=
    diracCurrent_sq ψ
  have hK_sq : J_axial ψ * J_axial ψ = -((Hestenes_v ψ : ℝ) • (1 : Cl14)) :=
    axialCurrent_sq ψ
  have hJK_anticomm : J_polar ψ * J_axial ψ + J_axial ψ * J_polar ψ = 0 :=
    diracCurrent_axialCurrent_anticomm ψ
  have hsum : (J_polar ψ + J_axial ψ) * (J_polar ψ + J_axial ψ) = 0 := by
    calc
      (J_polar ψ + J_axial ψ) * (J_polar ψ + J_axial ψ)
          = J_polar ψ * J_polar ψ + (J_polar ψ * J_axial ψ + J_axial ψ * J_polar ψ) +
              J_axial ψ * J_axial ψ := by noncomm_ring
      _ = (Hestenes_v ψ : ℝ) • (1 : Cl14) + 0 + -((Hestenes_v ψ : ℝ) • (1 : Cl14)) := by
            rw [hJK_anticomm, hJ_sq, hK_sq]
      _ = 0 := by simp
  calc
    J_plus ψ * J_plus ψ
        = ((1 / 2 : ℝ) * (1 / 2 : ℝ)) • ((J_polar ψ + J_axial ψ) * (J_polar ψ + J_axial ψ)) := by
            dsimp [J_plus]
            rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
    _ = 0 := by rw [hsum, smul_zero]

theorem J_minus_sq_zero (ψ : ClPlus14) : J_minus ψ * J_minus ψ = 0 := by
  have hJ_sq : J_polar ψ * J_polar ψ = (Hestenes_v ψ : ℝ) • (1 : Cl14) :=
    diracCurrent_sq ψ
  have hK_sq : J_axial ψ * J_axial ψ = -((Hestenes_v ψ : ℝ) • (1 : Cl14)) :=
    axialCurrent_sq ψ
  have hJK_anticomm : J_polar ψ * J_axial ψ + J_axial ψ * J_polar ψ = 0 :=
    diracCurrent_axialCurrent_anticomm ψ
  have hsum : (J_polar ψ - J_axial ψ) * (J_polar ψ - J_axial ψ) = 0 := by
    calc
      (J_polar ψ - J_axial ψ) * (J_polar ψ - J_axial ψ)
          = J_polar ψ * J_polar ψ - (J_polar ψ * J_axial ψ + J_axial ψ * J_polar ψ) +
              J_axial ψ * J_axial ψ := by noncomm_ring
      _ = (Hestenes_v ψ : ℝ) • (1 : Cl14) - 0 + -((Hestenes_v ψ : ℝ) • (1 : Cl14)) := by
            rw [hJK_anticomm, hJ_sq, hK_sq]
      _ = 0 := by simp
  calc
    J_minus ψ * J_minus ψ
        = ((1 / 2 : ℝ) * (1 / 2 : ℝ)) • ((J_polar ψ - J_axial ψ) * (J_polar ψ - J_axial ψ)) := by
            dsimp [J_minus]
            rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
    _ = 0 := by rw [hsum, smul_zero]

/-- Anticommutator `{J₊, J₋} = J₊ J₋ + J₋ J₊ = v·1`. -/
theorem J_plus_J_minus_anticomm (ψ : ClPlus14) :
    J_plus ψ * J_minus ψ + J_minus ψ * J_plus ψ = (Hestenes_v ψ : ℝ) • (1 : Cl14) := by
  have hJ_sq : J_polar ψ * J_polar ψ = (Hestenes_v ψ : ℝ) • (1 : Cl14) :=
    diracCurrent_sq ψ
  have hK_sq : J_axial ψ * J_axial ψ = -((Hestenes_v ψ : ℝ) • (1 : Cl14)) :=
    axialCurrent_sq ψ
  have hdiff :
      (J_polar ψ + J_axial ψ) * (J_polar ψ - J_axial ψ) +
        (J_polar ψ - J_axial ψ) * (J_polar ψ + J_axial ψ) =
        (4 * Hestenes_v ψ) • (1 : Cl14) := by
    calc
      (J_polar ψ + J_axial ψ) * (J_polar ψ - J_axial ψ) +
          (J_polar ψ - J_axial ψ) * (J_polar ψ + J_axial ψ)
          = (J_polar ψ * J_polar ψ + J_polar ψ * J_polar ψ) -
              (J_axial ψ * J_axial ψ + J_axial ψ * J_axial ψ) := by noncomm_ring
      _ = ((Hestenes_v ψ : ℝ) • (1 : Cl14) + (Hestenes_v ψ : ℝ) • (1 : Cl14)) -
            (-((Hestenes_v ψ : ℝ) • (1 : Cl14)) + -((Hestenes_v ψ : ℝ) • (1 : Cl14))) := by
            rw [hJ_sq, hK_sq]
      _ = (4 * Hestenes_v ψ) • (1 : Cl14) := by
            rw [← add_smul, ← neg_smul, ← add_smul, ← sub_smul]
            congr 1
            ring
  calc
    J_plus ψ * J_minus ψ + J_minus ψ * J_plus ψ
        = ((1 / 2 : ℝ) * (1 / 2 : ℝ)) •
            ((J_polar ψ + J_axial ψ) * (J_polar ψ - J_axial ψ) +
              (J_polar ψ - J_axial ψ) * (J_polar ψ + J_axial ψ)) := by
            dsimp [J_plus, J_minus]
            rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
              Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, ← smul_add]
    _ = ((1 / 2 : ℝ) * (1 / 2 : ℝ)) • ((4 * Hestenes_v ψ) • (1 : Cl14)) := by rw [hdiff]
    _ = (Hestenes_v ψ : ℝ) • (1 : Cl14) := by
          rw [smul_smul]
          congr 1
          ring

/-- `J₊ + J₋ = J` (the original polar current). -/
theorem J_plus_plus_J_minus_eq_J_polar (ψ : ClPlus14) : J_plus ψ + J_minus ψ = J_polar ψ := by
  dsimp [J_plus, J_minus]
  rw [← smul_add]
  have hadd : (J_polar ψ + J_axial ψ) + (J_polar ψ - J_axial ψ) = (2 : ℝ) • J_polar ψ := by
    rw [two_smul]
    abel
  rw [hadd, smul_smul]
  norm_num

/-- `J₊ - J₋ = K` (the original axial current). -/
theorem J_plus_minus_J_minus_eq_J_axial (ψ : ClPlus14) : J_plus ψ - J_minus ψ = J_axial ψ := by
  dsimp [J_plus, J_minus]
  rw [← smul_sub]
  have hsub : (J_polar ψ + J_axial ψ) - (J_polar ψ - J_axial ψ) = (2 : ℝ) • J_axial ψ := by
    rw [two_smul]
    abel
  rw [hsub, smul_smul]
  norm_num

end NullCurrentIdentities

section PeirceSpineIdentities

variable {ψ : ClPlus14}
variable (hv : Hestenes_v ψ ≠ 0)

private theorem J_minus_mul_J_plus (ψ : ClPlus14) :
    J_minus ψ * J_plus ψ = (Hestenes_v ψ : ℝ) • (1 : Cl14) - J_plus ψ * J_minus ψ :=
  eq_sub_of_add_eq' (J_plus_J_minus_anticomm ψ)

/-- The Peirce idempotent is indeed idempotent: `P² = P`. -/
theorem Peirce_P_sq : Peirce_P hv * Peirce_P hv = Peirce_P hv := by
  have h₁ : J_plus ψ * J_plus ψ = 0 := J_plus_sq_zero ψ
  have h₂ : J_minus ψ * J_minus ψ = 0 := J_minus_sq_zero ψ
  have hprod :
      (J_plus ψ * J_minus ψ) * (J_plus ψ * J_minus ψ) =
        Hestenes_v ψ • (J_plus ψ * J_minus ψ) := by
    calc
      (J_plus ψ * J_minus ψ) * (J_plus ψ * J_minus ψ)
          = J_plus ψ * (J_minus ψ * J_plus ψ) * J_minus ψ := by noncomm_ring
      _ = J_plus ψ * ((Hestenes_v ψ : ℝ) • (1 : Cl14) - J_plus ψ * J_minus ψ) * J_minus ψ := by
            rw [J_minus_mul_J_plus ψ]
      _ = Hestenes_v ψ • (J_plus ψ * J_minus ψ) -
            (J_plus ψ * J_plus ψ) * (J_minus ψ * J_minus ψ) := by
            rw [mul_sub, sub_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one]
            congr 1
            noncomm_ring
      _ = Hestenes_v ψ • (J_plus ψ * J_minus ψ) := by rw [h₁, h₂, zero_mul, sub_zero]
  calc
    Peirce_P hv * Peirce_P hv
        = ((Hestenes_v ψ)⁻¹ * (Hestenes_v ψ)⁻¹) •
            ((J_plus ψ * J_minus ψ) * (J_plus ψ * J_minus ψ)) := by
            dsimp [Peirce_P]
            rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
    _ = ((Hestenes_v ψ)⁻¹ * (Hestenes_v ψ)⁻¹ * Hestenes_v ψ) • (J_plus ψ * J_minus ψ) := by
          rw [hprod, smul_smul]
    _ = Peirce_P hv := by
          dsimp [Peirce_P]
          congr 1
          field_simp [hv]

/-- The grading involution squares to one: `S² = 1`. -/
theorem Peirce_S_sq : Peirce_S hv * Peirce_S hv = (1 : Cl14) := by
  have h₁ : J_polar ψ * J_polar ψ = (Hestenes_v ψ : ℝ) • (1 : Cl14) :=
    diracCurrent_sq ψ
  have h₂ : J_axial ψ * J_axial ψ = -((Hestenes_v ψ : ℝ) • (1 : Cl14)) :=
    axialCurrent_sq ψ
  have hJK : J_polar ψ * J_axial ψ = -(J_axial ψ * J_polar ψ) :=
    eq_neg_of_add_eq_zero_left (diracCurrent_axialCurrent_anticomm ψ)
  have hprod :
      (J_axial ψ * J_polar ψ) * (J_axial ψ * J_polar ψ) =
        (Hestenes_v ψ * Hestenes_v ψ) • (1 : Cl14) := by
    calc
      (J_axial ψ * J_polar ψ) * (J_axial ψ * J_polar ψ)
          = J_axial ψ * (J_polar ψ * J_axial ψ) * J_polar ψ := by noncomm_ring
      _ = J_axial ψ * (-(J_axial ψ * J_polar ψ)) * J_polar ψ := by rw [hJK]
      _ = -((J_axial ψ * J_axial ψ) * (J_polar ψ * J_polar ψ)) := by noncomm_ring
      _ = -((-(Hestenes_v ψ • (1 : Cl14))) * (Hestenes_v ψ • (1 : Cl14))) := by rw [h₁, h₂]
      _ = (Hestenes_v ψ * Hestenes_v ψ) • (1 : Cl14) := by
            rw [neg_mul, neg_neg, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, mul_one,
              smul_smul]
  calc
    Peirce_S hv * Peirce_S hv
        = ((Hestenes_v ψ)⁻¹ * (Hestenes_v ψ)⁻¹) •
            ((J_axial ψ * J_polar ψ) * (J_axial ψ * J_polar ψ)) := by
            dsimp [Peirce_S]
            rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
    _ = ((Hestenes_v ψ)⁻¹ * (Hestenes_v ψ)⁻¹ * (Hestenes_v ψ * Hestenes_v ψ)) • (1 : Cl14) := by
          rw [hprod, smul_smul]
    _ = (1 : Cl14) := by
          have hscalar :
              (Hestenes_v ψ)⁻¹ * (Hestenes_v ψ)⁻¹ * (Hestenes_v ψ * Hestenes_v ψ) = 1 := by
            field_simp [hv]
          rw [hscalar, one_smul]

/-- Upper Peirce corner absorbs `J₊`: `P J₊ (1 - P) = J₊`. -/
theorem Peirce_upper_absorbs_plus :
    Peirce_P hv * J_plus ψ * ((1 : Cl14) - Peirce_P hv) = J_plus ψ := by
  have h₁ : J_plus ψ * J_plus ψ = 0 := J_plus_sq_zero ψ
  have hP_mul_Jplus : Peirce_P hv * J_plus ψ = J_plus ψ := by
    calc
      Peirce_P hv * J_plus ψ
          = (Hestenes_v ψ)⁻¹ • (J_plus ψ * (J_minus ψ * J_plus ψ)) := by
              dsimp [Peirce_P]
              rw [Algebra.smul_mul_assoc, mul_assoc]
      _ = (Hestenes_v ψ)⁻¹ •
            (J_plus ψ * ((Hestenes_v ψ : ℝ) • (1 : Cl14) - J_plus ψ * J_minus ψ)) := by
              rw [J_minus_mul_J_plus ψ]
      _ = (Hestenes_v ψ)⁻¹ •
            (Hestenes_v ψ • J_plus ψ - (J_plus ψ * J_plus ψ) * J_minus ψ) := by
              rw [mul_sub, Algebra.mul_smul_comm, mul_one, mul_assoc]
      _ = ((Hestenes_v ψ)⁻¹ * Hestenes_v ψ) • J_plus ψ := by
            rw [h₁, zero_mul, sub_zero, smul_smul]
      _ = J_plus ψ := by
            have hscalar : (Hestenes_v ψ)⁻¹ * Hestenes_v ψ = 1 := by field_simp [hv]
            rw [hscalar, one_smul]
  have hJplus_mul_P : J_plus ψ * Peirce_P hv = 0 := by
    dsimp [Peirce_P]
    rw [Algebra.mul_smul_comm, ← mul_assoc, h₁, zero_mul, smul_zero]
  calc
    Peirce_P hv * J_plus ψ * ((1 : Cl14) - Peirce_P hv)
        = J_plus ψ * ((1 : Cl14) - Peirce_P hv) := by rw [hP_mul_Jplus]
    _ = J_plus ψ * (1 : Cl14) - J_plus ψ * Peirce_P hv := by rw [mul_sub]
    _ = J_plus ψ := by rw [mul_one, hJplus_mul_P, sub_zero]

/-- Lower Peirce corner absorbs `J₋`: `(1 - P) J₋ P = J₋`. -/
theorem Peirce_lower_absorbs_minus :
    ((1 : Cl14) - Peirce_P hv) * J_minus ψ * Peirce_P hv = J_minus ψ := by
  have h₂ : J_minus ψ * J_minus ψ = 0 := J_minus_sq_zero ψ
  have hJminus_mul_P : J_minus ψ * Peirce_P hv = J_minus ψ := by
    calc
      J_minus ψ * Peirce_P hv
          = (Hestenes_v ψ)⁻¹ • ((J_minus ψ * J_plus ψ) * J_minus ψ) := by
              dsimp [Peirce_P]
              rw [Algebra.mul_smul_comm, mul_assoc]
      _ = (Hestenes_v ψ)⁻¹ •
            (((Hestenes_v ψ : ℝ) • (1 : Cl14) - J_plus ψ * J_minus ψ) * J_minus ψ) := by
              rw [J_minus_mul_J_plus ψ]
      _ = (Hestenes_v ψ)⁻¹ •
            (Hestenes_v ψ • J_minus ψ - J_plus ψ * (J_minus ψ * J_minus ψ)) := by
              rw [sub_mul, Algebra.smul_mul_assoc, one_mul, mul_assoc]
      _ = ((Hestenes_v ψ)⁻¹ * Hestenes_v ψ) • J_minus ψ := by
            rw [h₂, mul_zero, sub_zero, smul_smul]
      _ = J_minus ψ := by
            have hscalar : (Hestenes_v ψ)⁻¹ * Hestenes_v ψ = 1 := by field_simp [hv]
            rw [hscalar, one_smul]
  have hP_mul_Jminus : Peirce_P hv * J_minus ψ = 0 := by
    dsimp [Peirce_P]
    rw [Algebra.smul_mul_assoc, mul_assoc, h₂, mul_zero, smul_zero]
  calc
    ((1 : Cl14) - Peirce_P hv) * J_minus ψ * Peirce_P hv
        = ((1 : Cl14) * J_minus ψ - Peirce_P hv * J_minus ψ) * Peirce_P hv := by rw [sub_mul]
    _ = J_minus ψ := by rw [one_mul, hP_mul_Jminus, sub_zero, hJminus_mul_P]

/-- The grading commutator rotates the polar current into the axial current:
`S J - J S = 2K`. -/
theorem Peirce_S_J_commutator :
    Peirce_S hv * J_polar ψ - J_polar ψ * Peirce_S hv =
      (2 : ℝ) • J_axial ψ := by
  let v := Hestenes_v ψ
  have hv' : v ≠ 0 := hv
  have hJ2 : J_polar ψ * J_polar ψ = v • (1 : Cl14) :=
    diracCurrent_sq ψ
  have hanti : J_polar ψ * J_axial ψ + J_axial ψ * J_polar ψ = 0 :=
    diracCurrent_axialCurrent_anticomm ψ
  have hJK : J_polar ψ * J_axial ψ = -(J_axial ψ * J_polar ψ) :=
    eq_neg_of_add_eq_zero_left hanti
  have hfirst : J_axial ψ * J_polar ψ * J_polar ψ = v • J_axial ψ := by
    calc
      J_axial ψ * J_polar ψ * J_polar ψ =
          J_axial ψ * (J_polar ψ * J_polar ψ) := by noncomm_ring
      _ = J_axial ψ * (v • (1 : Cl14)) := by rw [hJ2]
      _ = v • J_axial ψ := by simp [Algebra.mul_smul_comm]
  have hsecond : J_polar ψ * (J_axial ψ * J_polar ψ) = -(v • J_axial ψ) := by
    calc
      J_polar ψ * (J_axial ψ * J_polar ψ) =
          (J_polar ψ * J_axial ψ) * J_polar ψ := by noncomm_ring
      _ = (-(J_axial ψ * J_polar ψ)) * J_polar ψ := by rw [hJK]
      _ = -(J_axial ψ * J_polar ψ * J_polar ψ) := by noncomm_ring
      _ = -(v • J_axial ψ) := by rw [hfirst]
  have hraw :
      J_axial ψ * J_polar ψ * J_polar ψ -
        J_polar ψ * (J_axial ψ * J_polar ψ) =
        (2 * v) • J_axial ψ := by
    rw [hfirst, hsecond, sub_neg_eq_add]
    calc
      (v • J_axial ψ) + (v • J_axial ψ) =
          (2 : ℝ) • (v • J_axial ψ) := (two_smul ℝ _).symm
      _ = (2 * v) • J_axial ψ := by rw [smul_smul]
  calc
    Peirce_S hv * J_polar ψ - J_polar ψ * Peirce_S hv =
        (v⁻¹) •
          (J_axial ψ * J_polar ψ * J_polar ψ -
            J_polar ψ * (J_axial ψ * J_polar ψ)) := by
          dsimp [Peirce_S, v]
          rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ← smul_sub]
    _ = (v⁻¹) • ((2 * v) • J_axial ψ) := by rw [hraw]
    _ = (2 : ℝ) • J_axial ψ := by
          rw [smul_smul]
          congr 1
          field_simp [hv']

/-- The grading commutator rotates the axial current into the polar current:
`S K - K S = 2J`. -/
theorem Peirce_S_K_commutator :
    Peirce_S hv * J_axial ψ - J_axial ψ * Peirce_S hv =
      (2 : ℝ) • J_polar ψ := by
  let v := Hestenes_v ψ
  have hv' : v ≠ 0 := hv
  have hK2 : J_axial ψ * J_axial ψ = (-v) • (1 : Cl14) := by
    rw [neg_smul]
    exact axialCurrent_sq ψ
  have hanti : J_polar ψ * J_axial ψ + J_axial ψ * J_polar ψ = 0 :=
    diracCurrent_axialCurrent_anticomm ψ
  have hJK : J_polar ψ * J_axial ψ = -(J_axial ψ * J_polar ψ) :=
    eq_neg_of_add_eq_zero_left hanti
  have hfirst : J_axial ψ * J_polar ψ * J_axial ψ = v • J_polar ψ := by
    calc
      J_axial ψ * J_polar ψ * J_axial ψ =
          J_axial ψ * (J_polar ψ * J_axial ψ) := by noncomm_ring
      _ = J_axial ψ * (-(J_axial ψ * J_polar ψ)) := by rw [hJK]
      _ = -(J_axial ψ * J_axial ψ * J_polar ψ) := by noncomm_ring
      _ = -(((-v) • (1 : Cl14)) * J_polar ψ) := by rw [hK2]
      _ = v • J_polar ψ := by simp [Algebra.smul_mul_assoc]
  have hsecond : J_axial ψ * (J_axial ψ * J_polar ψ) =
      (-v) • J_polar ψ := by
    calc
      J_axial ψ * (J_axial ψ * J_polar ψ) =
          (J_axial ψ * J_axial ψ) * J_polar ψ := by noncomm_ring
      _ = ((-v) • (1 : Cl14)) * J_polar ψ := by rw [hK2]
      _ = (-v) • J_polar ψ := by simp [Algebra.smul_mul_assoc]
  have hraw :
      J_axial ψ * J_polar ψ * J_axial ψ -
        J_axial ψ * (J_axial ψ * J_polar ψ) =
        (2 * v) • J_polar ψ := by
    rw [hfirst, hsecond, neg_smul, sub_neg_eq_add]
    calc
      (v • J_polar ψ) + (v • J_polar ψ) =
          (2 : ℝ) • (v • J_polar ψ) := (two_smul ℝ _).symm
      _ = (2 * v) • J_polar ψ := by rw [smul_smul]
  calc
    Peirce_S hv * J_axial ψ - J_axial ψ * Peirce_S hv =
        (v⁻¹) •
          (J_axial ψ * J_polar ψ * J_axial ψ -
            J_axial ψ * (J_axial ψ * J_polar ψ)) := by
          dsimp [Peirce_S, v]
          rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ← smul_sub]
    _ = (v⁻¹) • ((2 * v) • J_polar ψ) := by rw [hraw]
    _ = (2 : ℝ) • J_polar ψ := by
          rw [smul_smul]
          congr 1
          field_simp [hv']

end PeirceSpineIdentities

end InfoGeometry.OperatorAlgebra.PeirceSpine.HestenesPeirceBridge
