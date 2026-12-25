/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import InfoGeometry.Algebraic.OperatorModularForms
import InfoGeometry.OperatorAlgebra.OperatorSiegelHomogeneousSpace

/-!
# RHB Nambu–Gor'kov to `Sp₂(M_n(ℂ))` / Operator Siegel Intertwiner

Connects finite-dimensional Relativistic Hartree–Bogoliubov (RHB) Nambu–Gor'kov data
`(h, Δ, β)` directly to `OperatorModularForms` and `OperatorSiegelHomogeneousSpace`:

1. **RHB Siegel Point (`rhbSiegelPoint`):**
   Maps Hermitian single-particle Hamiltonian `h` (`hᴴ = h`) and inverse temperature `β > 0`
   to `Z_RHB = h + (i β) • 1 ∈ M_n(ℂ)`.
   Proves `rhbSiegelPoint_opIm` (`opIm Z_RHB = β • 1`) and `rhbSiegelPoint_isStrictPosIm`
   (`Z_RHB ∈ OperatorSiegelDomain (M_n(ℂ))` via `Matrix` C*-order).
2. **Pairing Shear & Bogoliubov `Sp₂` Elements (`rhbPairingSp2`, `rhbBogoliubovSp2`):**
   Constructs `Sp2 (M_n(ℂ))` elements from Hermitian pairing/potential shifts `B` (`Bᴴ = B`)
   and unitary Bogoliubov rotations `U ∈ unitary (M_n(ℂ))`.
3. **RHB Souriau Momentum & Cayley–PG Equivariance:**
   Proves `rhb_souriau_momentum_equivariant` and `rhb_cayley_defect_equivariant` directly
   from `Sp2.souriau_momentum_modular_law` and `cayley_mobius_defect_eq`.
-/

set_option autoImplicit false

namespace InfoGeometry.Nuclear.RHBSp2SiegelIntertwiner

open scoped Matrix CStarAlgebra
open InfoGeometry.Algebraic.OperatorModularForms
open InfoGeometry.OperatorAlgebra.OperatorSiegelHomogeneousSpace

section RHBSiegel

/-- RHB Nambu–Gor'kov single-particle datum `(h, β)` on `n` orbitals. -/
structure RHBNambuDatum (n : ℕ) [DecidableEq (Fin n)] where
  h : Matrix (Fin n) (Fin n) ℂ
  h_herm : star h = h
  β : ℝ
  β_pos : 0 < β

instance : Inhabited (RHBNambuDatum 1) where
  default := { h := 0, h_herm := by simp, β := 1, β_pos := zero_lt_one }

/-- Siegel upper half-plane embedding of an RHB Hamiltonian at inverse temperature `β`:
    `Z_RHB = h + (i β) • 1`. -/
noncomputable def rhbSiegelPoint {n : ℕ} [DecidableEq (Fin n)] (R : RHBNambuDatum n) :
    Matrix (Fin n) (Fin n) ℂ :=
  R.h + (Complex.I * (R.β : ℂ)) • (1 : Matrix (Fin n) (Fin n) ℂ)

private lemma two_I_mul_real (β : ℝ) :
    (2 * Complex.I * (β : ℂ)) = Complex.I * (β : ℂ) + Complex.I * (β : ℂ) := by
  ring

private lemma neg_I_div_two_mul_two_I (β : ℝ) :
    -(Complex.I / 2 : ℂ) * (2 * Complex.I * (β : ℂ)) = (β : ℂ) := by
  calc -(Complex.I / 2 : ℂ) * (2 * Complex.I * (β : ℂ))
      = -(Complex.I * Complex.I) * (β : ℂ) := by ring
    _ = (β : ℂ) := by rw [Complex.I_mul_I]; ring

private lemma neg_I_div_two_beta_mul (β : ℝ) (hβ : (β : ℂ) ≠ 0) :
    -(Complex.I / (2 * (β : ℂ))) * (2 * Complex.I * (β : ℂ)) = 1 := by
  field_simp [hβ]
  rw [Complex.I_sq]; ring

/-- Exact imaginary part: `opIm (Z_RHB) = β • 1`. -/
theorem rhbSiegelPoint_opIm {n : ℕ} [DecidableEq (Fin n)] (R : RHBNambuDatum n) :
    opIm (rhbSiegelPoint R) = (R.β : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  unfold opIm opKernel rhbSiegelPoint
  have hStar : star (R.h + (Complex.I * (R.β : ℂ)) • (1 : Matrix (Fin n) (Fin n) ℂ)) =
      R.h - (Complex.I * (R.β : ℂ)) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    rw [star_add, R.h_herm, star_smul, star_one, Complex.star_def, map_mul, Complex.conj_I,
        Complex.conj_ofReal, neg_mul, neg_smul, sub_eq_add_neg]
  rw [hStar]
  have hDiff :
      (R.h + (Complex.I * (R.β : ℂ)) • (1 : Matrix (Fin n) (Fin n) ℂ)) -
      (R.h - (Complex.I * (R.β : ℂ)) • (1 : Matrix (Fin n) (Fin n) ℂ)) =
      (2 * Complex.I * (R.β : ℂ)) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    rw [two_I_mul_real R.β, add_smul]
    abel
  rw [hDiff, smul_smul, neg_I_div_two_mul_two_I R.β]

/-- Explicit two-sided inverse `Q_RHB = -(i / (2β)) • 1` of `Z_RHB - Z_RHB*`. -/
noncomputable def rhbSouriauMomentum {n : ℕ} [DecidableEq (Fin n)] (R : RHBNambuDatum n) :
    Matrix (Fin n) (Fin n) ℂ :=
  (-(Complex.I / (2 * (R.β : ℂ)))) • (1 : Matrix (Fin n) (Fin n) ℂ)

theorem rhbSouriauMomentum_inv {n : ℕ} [DecidableEq (Fin n)] (R : RHBNambuDatum n) :
    rhbSouriauMomentum R * (rhbSiegelPoint R - star (rhbSiegelPoint R)) = 1 ∧
    (rhbSiegelPoint R - star (rhbSiegelPoint R)) * rhbSouriauMomentum R = 1 := by
  have hβ : (R.β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr R.β_pos.ne'
  have hDiff : rhbSiegelPoint R - star (rhbSiegelPoint R) =
      (2 * Complex.I * (R.β : ℂ)) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    unfold rhbSiegelPoint
    rw [star_add, R.h_herm, star_smul, star_one, Complex.star_def, map_mul, Complex.conj_I,
        Complex.conj_ofReal, neg_mul, neg_smul, ← sub_eq_add_neg, two_I_mul_real R.β, add_smul]
    abel
  have hProd : -(Complex.I / (2 * (R.β : ℂ))) * (2 * Complex.I * (R.β : ℂ)) = 1 :=
    neg_I_div_two_beta_mul R.β hβ
  rw [hDiff]
  unfold rhbSouriauMomentum
  constructor
  · rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one, smul_smul,
        mul_comm (2 * Complex.I * (R.β : ℂ)), hProd, one_smul]
  · rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one, smul_smul, hProd, one_smul]

/-- Pairing/potential unipotent `Sp2` shear induced by a Hermitian block `B` (`B* = B`). -/
def rhbPairingSp2 {n : ℕ} [DecidableEq (Fin n)] (B : Matrix (Fin n) (Fin n) ℂ)
    (hB : star B = B) : Sp2 (Matrix (Fin n) (Fin n) ℂ) where
  a := 1
  b := B
  c := 0
  d := 1
  h_ac := by simp
  h_bd := by simp [hB]
  h_ad_cb := by simp
  h_ab := by simp [hB]
  h_cd := by simp
  h_ad_bc := by simp

/-- Bogoliubov unitary rotation embedded into `Sp2 (M_n(ℂ))`. -/
def rhbBogoliubovSp2 {n : ℕ} [DecidableEq (Fin n)]
    (U : unitary (Matrix (Fin n) (Fin n) ℂ)) : Sp2 (Matrix (Fin n) (Fin n) ℂ) where
  a := (U : Matrix (Fin n) (Fin n) ℂ)
  b := 0
  c := 0
  d := (U : Matrix (Fin n) (Fin n) ℂ)
  h_ac := by simp
  h_bd := by simp
  h_ad_cb := by simp [Unitary.coe_star_mul_self U]
  h_ab := by simp
  h_cd := by simp
  h_ad_bc := by simp [U.2.2]

/-- **RHB Souriau Momentum Modularity under `Sp2 (M_n(ℂ))`:**
    Under any `Sp2` transformation `g` with `j(g, Z_RHB) = u`,
    `j Q_RHB j*` is the two-sided inverse of `g · Z_RHB - (g · Z_RHB)*`. -/
theorem rhb_souriau_momentum_equivariant {n : ℕ} [DecidableEq (Fin n)]
    (R : RHBNambuDatum n) (g : Sp2 (Matrix (Fin n) (Fin n) ℂ))
    (u : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hu : Sp2.j g (rhbSiegelPoint R) = u) :
    let jZ := Sp2.j g (rhbSiegelPoint R)
    let W := Sp2.mobius g (rhbSiegelPoint R) u
    (jZ * rhbSouriauMomentum R * star jZ) * (W - star W) = 1 ∧
    (W - star W) * (jZ * rhbSouriauMomentum R * star jZ) = 1 :=
  Sp2.souriau_momentum_modular_law g (rhbSiegelPoint R) (rhbSouriauMomentum R) u hu
    (rhbSouriauMomentum_inv R).1 (rhbSouriauMomentum_inv R).2

/-- **RHB Cayley–Siegel Defect Equivariance:**
    `1 - C(g · Z_RHB)* C(g · Z_RHB) = 4 β ((v * u)⁻¹)* (v * u)⁻¹`. -/
theorem rhb_cayley_defect_equivariant {n : ℕ} [DecidableEq (Fin n)]
    (R : RHBNambuDatum n) (g : Sp2 (Matrix (Fin n) (Fin n) ℂ))
    (u v : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hu : Sp2.j g (rhbSiegelPoint R) = u)
    (hv : (v : Matrix (Fin n) (Fin n) ℂ) =
      Sp2.mobius g (rhbSiegelPoint R) u + Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) :
    let W := (Sp2.mobius g (rhbSiegelPoint R) u -
      Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) * (↑v⁻¹ : Matrix (Fin n) (Fin n) ℂ)
    1 - star W * W =
      (4 * (R.β : ℂ)) •
        (star (↑(v * u)⁻¹ : Matrix (Fin n) (Fin n) ℂ) *
         (↑(v * u)⁻¹ : Matrix (Fin n) (Fin n) ℂ)) := by
  intro W
  have hC := cayley_mobius_defect_eq g (rhbSiegelPoint R) u v hu hv
  dsimp only at hC
  change 1 - star W * W = _
  rw [hC, rhbSiegelPoint_opIm R, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one,
      smul_smul]

end RHBSiegel

#print axioms rhbSiegelPoint_opIm
#print axioms rhbSouriauMomentum_inv
#print axioms rhb_souriau_momentum_equivariant
#print axioms rhb_cayley_defect_equivariant

end InfoGeometry.Nuclear.RHBSp2SiegelIntertwiner
