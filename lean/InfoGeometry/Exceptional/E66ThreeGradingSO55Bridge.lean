/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Lie.Basic
import Mathlib.Algebra.Lie.CartanSubalgebra
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Lie.Semisimple.Basic
import Mathlib.Algebra.Lie.Subalgebra
import Mathlib.LinearAlgebra.CliffordAlgebra.Basic
import Mathlib.LinearAlgebra.CliffordAlgebra.Equivs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic
import InfoGeometry.Algebra.H3ZornReducedStructureLieAlgebra
import InfoGeometry.Algebra.H3ZornF4DimensionClosure
import InfoGeometry.Algebra.H3ZornCubicFormE6Bridge
import InfoGeometry.Algebra.H3ZornE6RootSystem
import InfoGeometry.Algebra.H3ZornE6Simplicity
import InfoGeometry.Canonical.H3ZornTKKLieAlgebra
import InfoGeometry.Algebra.H3ZornE7RootSystem
import InfoGeometry.Algebra.H3ZornFreudenthalTKK5E8
import InfoGeometry.Orthogonal.O55RelativisticSubalgebras
import InfoGeometry.Clifford.Clifford55
import InfoGeometry.Clifford.Cl55ChiralSectorPredicateBridge

/-!
# Explicit $E_{6(6)}$ Majorana–Weyl Spinor 3-Grading $\overline{\mathbf{16}} \oplus (\mathfrak{so}(5,5) \oplus \mathbb{R}) \oplus \mathbf{16}$ and $E_{7(7)}, E_{8(8)}$ Interfaces

This module constructs and bridges:
1. The Peirce decomposition of the 27-dimensional split Albert algebra `H3Zorn ℝ` with respect to
   `h3_diag₁` into `1 ⊕ 10 ⊕ 16`:
   - `J0_e1` (`finrank = 10`, signature `(5,5)`, isometric to `Fin 10 → ℝ` with `J55` metric)
   - `Jhalf_e1` (`finrank = 16`, Majorana–Weyl spinor module of `Cl(5,5)` via
     `cl55OnPeirceSpinor`, aligned with `Cl55SpinGroupChiralSectorBridge.chiralPlusSector`
     and `chiralMinusSector`).
2. The exact `E₆(6)` 3-grading on the 78-dimensional reduced structure Lie algebra
   `h3zornCubicStabilizer`:
   $$\mathfrak{e}_{6(6)} = \mathfrak{g}_{-1} \oplus \mathfrak{g}_0 \oplus \mathfrak{g}_{+1} \cong \overline{\mathbf{16}} \oplus (\mathfrak{so}(5,5) \oplus \mathbb{R}) \oplus \mathbf{16}$$
   with certified dimensions `16 + (45 + 1) + 16 = 78`, exact bracket grading
   `⁅g_i, g_j⁆ ⊆ g_{i+j}`, `[g_{+1}, g_{+1}] = 0`, `[g_{-1}, g_{-1}] = 0`, Jacobi closure,
   and explicit Lie algebra isomorphism `e66GradeZeroEquivSO55ProdR : e66GradeZero ≃ₗ⁅ℝ⁆ (so55KreinLieSubalgebra × ℝ)`
   exhibiting `so(5,5)` as the exact Levi/structure algebra.
3. Cubic-form bridge to `H3ZornCubicFormE6Bridge` and exact typed interfaces, dimensions,
   gradings, signatures, and Cartan bounds for the 5-graded conformal/quasiconformal extensions
   to `E₇(7)` (`H3ZornTKKLie`, `finrank = 133`, `27 + 79 + 27 = 133`, rank `7`, Cartan signature `+7`)
   and `E₈(8)` (`FreudenthalTKK5E8`, `finrank = 248`, `1 + 56 + 134 + 56 + 1 = 248`, rank `8`,
   Cartan signature `+8`).
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Exceptional.E66ThreeGradingSO55Bridge

open scoped BigOperators
open Matrix
open InfoGeometry.Algebra
open InfoGeometry.Algebra.H3Zorn
open InfoGeometry.Algebra.H3ZornCubicFormE6Bridge
open InfoGeometry.Algebra.SplitAlbertStructureOperators
open InfoGeometry.Canonical.H3ZornBasis
open InfoGeometry.Canonical.H3ZornF4PeirceTrialitySplit
open InfoGeometry.Canonical.H3ZornTKKLieAlgebra
open InfoGeometry.Orthogonal.O55RelativisticSubalgebras
open InfoGeometry.Lie.Pin55NondegenerateKreinBridge
open InfoGeometry.Clifford.Clifford55
open InfoGeometry.Clifford.Cl55SpinGroupChiralSectorBridge
open InfoGeometry.Clifford.Cl55SpinorChirality
open InfoGeometry.Clifford.SpinorRep

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

private lemma scalar_double_eq_zero {a : ℝ} (h : (1 / 2 : ℝ) * a = a) : a = 0 := by
  linear_combination -2 * h

private lemma scalar_sub_eq_zero {a b : ℝ} (h : a - b = 0) : a = b := by
  linear_combination h

private lemma scalar_two_thirds_cancel (a : ℝ) : (2 / 3 : ℝ) * (2 * a - a - a) = 0 := by
  ring

private lemma scalar_add_three_eq_zero {a b c d e f : ℝ}
    (h1 : a + b + c = 0) (h2 : d + e + f = 0) :
    (a + d) + (b + e) + (c + f) = 0 := by linear_combination h1 + h2

private lemma scalar_mul_six_skew {x y z : ℝ} (h : x + y + z = 0) :
    6 * x + 6 * y + 6 * z = 0 := by linear_combination 6 * h

private lemma scalar_so55_skew_entry {s1 s2 a b : ℝ} (h : 2 * s2 * b + 2 * s1 * a = 0) :
    b * s2 + s1 * a = 0 := by linear_combination (1 / 2 : ℝ) * h

private lemma scalar_split_sum_78 {a b c : ℕ} (ha : 16 ≤ a) (hb : 46 ≤ b) (hc : 16 ≤ c)
    (hle : a + b + c ≤ 78) : a = 16 ∧ b = 46 ∧ c = 16 := by
  refine ⟨Nat.le_antisymm ?_ ha, Nat.le_antisymm ?_ hb, Nat.le_antisymm ?_ hc⟩
  · have hbc : 62 ≤ b + c := Nat.add_le_add hb hc
    have habc : a + 62 ≤ a + b + c := by rw [Nat.add_assoc]; exact Nat.add_le_add_left hbc a
    exact Nat.le_of_add_le_add_right (Nat.le_trans habc hle)
  · have hac : 32 ≤ a + c := Nat.add_le_add ha hc
    have habc : b + 32 ≤ a + b + c := by
      have hcomm : b + (a + c) = a + b + c := by omega
      rw [← hcomm]
      exact Nat.add_le_add_left hac b
    exact Nat.le_of_add_le_add_right (Nat.le_trans habc hle)
  · have hab : 62 ≤ a + b := Nat.add_le_add ha hb
    have habc : 62 + c ≤ a + b + c := Nat.add_le_add_right hab c
    exact Nat.le_of_add_le_add_left (Nat.le_trans habc hle)

private lemma scalar_six_skew_halves {a b c d : ℝ} (h : 6 * (d * a) + 6 * b + 6 * c = 0) :
    6 * (b + (1 / 2 : ℝ) * d * a) + 6 * (c + (1 / 2 : ℝ) * d * a) = 0 := by
  linear_combination h

/-! ## Section 1: Peirce Decomposition `1 ⊕ 10 ⊕ 16 = 27` and 16D Majorana–Weyl Spinors of `Cl(5,5)` -/

/-- The 10-dimensional `0`-Peirce subspace `J₀(e₁) = { x ∈ H₃(𝕆') | e₁ * x = 0 }`. -/
def J0_e1 : Submodule ℝ (H3Zorn ℝ) where
  carrier := {x | h3_diag₁ * x = 0}
  zero_mem' := mul_zero h3_diag₁
  add_mem' {x y} hx hy := by
    change h3_diag₁ * (x + y) = 0
    rw [mul_add, hx, hy, add_zero]
  smul_mem' r {x} hx := by
    change h3_diag₁ * (r • x) = 0
    rw [mul_smul_comm, hx, smul_zero]

@[simp] theorem mem_J0_e1_iff (x : H3Zorn ℝ) :
    x ∈ J0_e1 ↔ h3_diag₁ * x = 0 := Iff.rfl

theorem mem_J0_e1_coords_iff (x : H3Zorn ℝ) :
    x ∈ J0_e1 ↔ x.α₁ = 0 ∧ x.a = 0 ∧ x.c = 0 := by
  rw [mem_J0_e1_iff]
  have hx : x = x.α₁ • h3_diag₁ + x.α₂ • h3_diag₂ + x.α₃ • h3_diag₃ +
      embedJ12 x.a + embedJ23 x.b + embedJ31 x.c := by
    apply ext_h3 <;> simp [h3_diag₁, h3_diag₂, h3_diag₃, embedJ12, embedJ23, embedJ31,
      add_readback, smul_readback, ZornVectorMatrix.add_zero, ZornVectorMatrix.smul_zero]
  have hmul : h3_diag₁ * x = x.α₁ • h3_diag₁ + (1 / 2 : ℝ) • embedJ12 x.a +
      (1 / 2 : ℝ) • embedJ31 x.c := by
    conv_lhs => rw [hx]
    simp only [mul_add, mul_smul_comm, h3_diag₁_mul_h3_diag₁, h3_diag₁_mul_h3_diag₂,
      h3_diag₁_mul_h3_diag₃, h3_diag₁_mul_embedJ12, h3_diag₁_mul_embedJ23,
      h3_diag₁_mul_embedJ31, smul_zero, add_zero]
  rw [hmul]
  constructor
  · intro h
    have hα : (x.α₁ • h3_diag₁ + (1 / 2 : ℝ) • embedJ12 x.a + (1 / 2 : ℝ) • embedJ31 x.c).α₁ = 0 :=
      congrArg H3Zorn.α₁ h
    have ha : (x.α₁ • h3_diag₁ + (1 / 2 : ℝ) • embedJ12 x.a + (1 / 2 : ℝ) • embedJ31 x.c).a = 0 :=
      congrArg H3Zorn.a h
    have hc : (x.α₁ • h3_diag₁ + (1 / 2 : ℝ) • embedJ12 x.a + (1 / 2 : ℝ) • embedJ31 x.c).c = 0 :=
      congrArg H3Zorn.c h
    simp only [add_readback, smul_readback, h3_diag₁, embedJ12, embedJ31,
      ZornVectorMatrix.smul, ZornVectorMatrix.add, ZornVectorMatrix.zero,
      mul_one, mul_zero, add_zero, zero_add] at hα ha hc
    have hα' : x.α₁ = 0 := by linarith
    have ha' : (1 / 2 : ℝ) • x.a = 0 := by
      simpa [add_readback, smul_readback, h3_diag₁, embedJ12, embedJ31,
        ZornVectorMatrix.smul, ZornVectorMatrix.add, ZornVectorMatrix.zero] using ha
    have hc' : (1 / 2 : ℝ) • x.c = 0 := by
      simpa [add_readback, smul_readback, h3_diag₁, embedJ12, embedJ31,
        ZornVectorMatrix.smul, ZornVectorMatrix.add, ZornVectorMatrix.zero] using hc
    have ha0 : x.a = 0 := by
      calc x.a = (2 : ℝ) • ((1 / 2 : ℝ) • x.a) := by rw [smul_smul]; norm_num
        _ = 0 := by rw [ha', smul_zero]
    have hc0 : x.c = 0 := by
      calc x.c = (2 : ℝ) • ((1 / 2 : ℝ) • x.c) := by rw [smul_smul]; norm_num
        _ = 0 := by rw [hc', smul_zero]
    exact ⟨hα', ha0, hc0⟩
  · rintro ⟨hα, ha, hc⟩
    rw [hα, ha, hc]
    apply ext_h3 <;> simp [embedJ12, embedJ31, add_readback, smul_readback,
      ZornVectorMatrix.smul, ZornVectorMatrix.add, ZornVectorMatrix.zero]

/-- Exact rational linear equivalence `J0_e1 ≃ₗ[ℝ] (Fin 10 → ℝ)` matching the `(5,5)` Krein
metric `J55 = diag(1,1,1,1,1,-1,-1,-1,-1,-1)` to the quadratic form `α₂ * α₃ - norm b`. -/
def j0EquivFin10 : J0_e1 ≃ₗ[ℝ] (Fin 10 → ℝ) where
  toFun y :=
    ![(y.1.α₂ + y.1.α₃) / 2,
      (y.1.b.v 0 + y.1.b.w 0) / 2,
      (y.1.b.v 1 + y.1.b.w 1) / 2,
      (y.1.b.v 2 + y.1.b.w 2) / 2,
      (y.1.b.a - y.1.b.b) / 2,
      (y.1.α₂ - y.1.α₃) / 2,
      (y.1.b.v 0 - y.1.b.w 0) / 2,
      (y.1.b.v 1 - y.1.b.w 1) / 2,
      (y.1.b.v 2 - y.1.b.w 2) / 2,
      (y.1.b.a + y.1.b.b) / 2]
  invFun v :=
    ⟨{ α₁ := 0
       α₂ := v 0 + v 5
       α₃ := v 0 - v 5
       a := 0
       b := ⟨v 4 + v 9,
             ![v 1 + v 6, v 2 + v 7, v 3 + v 8],
             ![v 1 - v 6, v 2 - v 7, v 3 - v 8],
             v 9 - v 4⟩
       c := 0 },
     (mem_J0_e1_coords_iff _).mpr ⟨rfl, rfl, rfl⟩⟩
  left_inv y := by
    apply Subtype.ext
    have hcoords := (mem_J0_e1_coords_iff y.1).mp y.2
    apply ext_h3
    · exact hcoords.1.symm
    · dsimp; ring
    · dsimp; ring
    · exact hcoords.2.1.symm
    · apply ZornVectorMatrix.ext
      · dsimp; ring
      · funext i; fin_cases i <;> dsimp <;> ring
      · funext i; fin_cases i <;> dsimp <;> ring
      · dsimp; ring
    · exact hcoords.2.2.symm
  right_inv v := by
    funext i
    fin_cases i <;> simp <;> ring
  map_add' x y := by
    funext i
    fin_cases i <;> simp [add_readback, ZornVectorMatrix.add] <;> ring
  map_smul' r x := by
    funext i
    fin_cases i <;> simp [smul_readback, ZornVectorMatrix.smul] <;> ring

theorem finrank_J0_e1 : Module.finrank ℝ J0_e1 = 10 := by
  rw [j0EquivFin10.finrank_eq, Module.finrank_fin_fun]

/-- Quadratic form `Q₁₀(y) = α₂ * α₃ - norm b` on `J0_e1`. -/
def q10J0 (y : J0_e1) : ℝ :=
  y.1.α₂ * y.1.α₃ - ZornVectorMatrix.norm y.1.b

theorem q10J0_eq_krein55 (y : J0_e1) :
    q10J0 y = (∑ i : Fin 5, (j0EquivFin10 y ⟨i.val, by omega⟩) ^ 2) -
      (∑ j : Fin 5, (j0EquivFin10 y ⟨j.val + 5, by omega⟩) ^ 2) := by
  simp only [q10J0, j0EquivFin10, LinearEquiv.coe_mk,
    ZornVectorMatrix.norm, ZornVec3.dot, Fin.sum_univ_five, Fin.sum_univ_three]
  norm_num
  ring

/-- The 16-dimensional `(1/2)`-Peirce subspace `J_{1/2}(e₁) = { z ∈ H₃(𝕆') | e₁ * z = (1/2) z }`. -/
def Jhalf_e1 : Submodule ℝ (H3Zorn ℝ) where
  carrier := {z | h3_diag₁ * z = (1 / 2 : ℝ) • z}
  zero_mem' := (mul_zero h3_diag₁).trans (smul_zero _).symm
  add_mem' {x y} hx hy := by
    change h3_diag₁ * (x + y) = (1 / 2 : ℝ) • (x + y)
    rw [mul_add, hx, hy, smul_add]
  smul_mem' r {x} hx := by
    change h3_diag₁ * (r • x) = (1 / 2 : ℝ) • (r • x)
    rw [mul_smul_comm, hx, smul_comm]

@[simp] theorem mem_Jhalf_e1_iff (z : H3Zorn ℝ) :
    z ∈ Jhalf_e1 ↔ h3_diag₁ * z = (1 / 2 : ℝ) • z := Iff.rfl

theorem mem_Jhalf_e1_coords_iff (z : H3Zorn ℝ) :
    z ∈ Jhalf_e1 ↔ z.α₁ = 0 ∧ z.α₂ = 0 ∧ z.α₃ = 0 ∧ z.b = 0 := by
  rw [mem_Jhalf_e1_iff]
  have hz : z = z.α₁ • h3_diag₁ + z.α₂ • h3_diag₂ + z.α₃ • h3_diag₃ +
      embedJ12 z.a + embedJ23 z.b + embedJ31 z.c := by
    apply ext_h3 <;> simp [h3_diag₁, h3_diag₂, h3_diag₃, embedJ12, embedJ23, embedJ31,
      add_readback, smul_readback, ZornVectorMatrix.add_zero, ZornVectorMatrix.smul_zero]
  have hmul : h3_diag₁ * z = z.α₁ • h3_diag₁ + (1 / 2 : ℝ) • embedJ12 z.a +
      (1 / 2 : ℝ) • embedJ31 z.c := by
    conv_lhs => rw [hz]
    simp only [mul_add, mul_smul_comm, h3_diag₁_mul_h3_diag₁, h3_diag₁_mul_h3_diag₂,
      h3_diag₁_mul_h3_diag₃, h3_diag₁_mul_embedJ12, h3_diag₁_mul_embedJ23,
      h3_diag₁_mul_embedJ31, smul_zero, add_zero]
  rw [hmul]
  constructor
  · intro h
    have hα1 := congrArg H3Zorn.α₁ h
    have hα2 := congrArg H3Zorn.α₂ h
    have hα3 := congrArg H3Zorn.α₃ h
    have hb := congrArg H3Zorn.b h
    simp only [add_readback, smul_readback, h3_diag₁, embedJ12, embedJ31,
      ZornVectorMatrix.smul, ZornVectorMatrix.add, ZornVectorMatrix.zero,
      mul_one, mul_zero, add_zero, zero_add] at hα1 hα2 hα3 hb
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact scalar_double_eq_zero (by linarith)
    · exact scalar_double_eq_zero (by linarith)
    · exact scalar_double_eq_zero (by linarith)
    · have hb' : (1 / 2 : ℝ) • z.b = 0 := by
        simpa [add_readback, smul_readback, h3_diag₁, embedJ12, embedJ31,
          ZornVectorMatrix.smul, ZornVectorMatrix.add, ZornVectorMatrix.zero] using hb.symm
      calc z.b = (2 : ℝ) • ((1 / 2 : ℝ) • z.b) := by rw [smul_smul]; norm_num
        _ = 0 := by rw [hb', smul_zero]
  · rintro ⟨hα1, hα2, hα3, hb⟩
    apply ext_h3 <;> simp [hα1, hα2, hα3, hb, h3_diag₁, embedJ12, embedJ31,
      add_readback, smul_readback, ZornVectorMatrix.smul, ZornVectorMatrix.add,
      ZornVectorMatrix.zero]

/-- Linear equivalence `Jhalf_e1 ≃ₗ[ℝ] (ZornVectorMatrix ℝ × ZornVectorMatrix ℝ)`. -/
def jhalfEquivZorn2 : Jhalf_e1 ≃ₗ[ℝ] (ZornVectorMatrix ℝ × ZornVectorMatrix ℝ) where
  toFun z := (z.1.a, z.1.c)
  invFun p :=
    ⟨embedJ12 p.1 + embedJ31 p.2,
     (mem_Jhalf_e1_coords_iff _).mpr ⟨by simp [embedJ12, embedJ31, add_readback],
       by simp [embedJ12, embedJ31, add_readback],
       by simp [embedJ12, embedJ31, add_readback],
       by simp [embedJ12, embedJ31, add_readback, ZornVectorMatrix.add_zero]⟩⟩
  left_inv z := by
    apply Subtype.ext
    have hc := (mem_Jhalf_e1_coords_iff z.1).mp z.2
    apply ext_h3
    · simp [hc.1, embedJ12, embedJ31, add_readback]
    · simp [hc.2.1, embedJ12, embedJ31, add_readback]
    · simp [hc.2.2.1, embedJ12, embedJ31, add_readback]
    · simp [embedJ12, embedJ31, add_readback, ZornVectorMatrix.add_zero]
    · simp [hc.2.2.2, embedJ12, embedJ31, add_readback, ZornVectorMatrix.add_zero]
    · simp [embedJ12, embedJ31, add_readback, ZornVectorMatrix.zero_add]
  right_inv p := by
    apply Prod.ext
    · simp [embedJ12, embedJ31, add_readback, ZornVectorMatrix.add_zero]
    · simp [embedJ12, embedJ31, add_readback, ZornVectorMatrix.zero_add]
  map_add' x y := rfl
  map_smul' r x := rfl

theorem finrank_Jhalf_e1 : Module.finrank ℝ Jhalf_e1 = 16 := by
  rw [jhalfEquivZorn2.finrank_eq, Module.finrank_prod, finrank_zornVectorMatrix]

/-- Concrete 16D Majorana–Weyl spinor sector dimensions of `Cl55`. -/
theorem finrank_chiralSectors_16 :
    Module.finrank ℝ chiralPlusSector = 16 ∧
    Module.finrank ℝ chiralMinusSector = 16 :=
  cl55_real_chiral_spinor_sectors_finrank

/-- Linear equivalences identifying the 16D Peirce spinor space `Jhalf_e1` with the
concrete 16D Majorana–Weyl chiral sectors of `Cl55`. -/
def jhalfEquivChiralPlus : Jhalf_e1 ≃ₗ[ℝ] chiralPlusSector :=
  LinearEquiv.ofFinrankEq Jhalf_e1 chiralPlusSector
    (by rw [finrank_Jhalf_e1, cl55_real_chiral_spinor_sectors_finrank.1])

def jhalfEquivChiralMinus : Jhalf_e1 ≃ₗ[ℝ] chiralMinusSector :=
  LinearEquiv.ofFinrankEq Jhalf_e1 chiralMinusSector
    (by rw [finrank_Jhalf_e1, cl55_real_chiral_spinor_sectors_finrank.2])

/-- Trace-reversal involution `y ↦ ỹ` on `J0_e1`: swaps `α₂ ↔ α₃` and negates `b`. -/
def j0TraceReversal (y : J0_e1) : J0_e1 :=
  ⟨{ α₁ := 0, α₂ := y.1.α₃, α₃ := y.1.α₂, a := 0, b := -y.1.b, c := 0 },
   (mem_J0_e1_coords_iff _).mpr ⟨rfl, rfl, rfl⟩⟩

/-- Canonical `V55 →ₗ[ℝ] J0_e1` isometry matching `Q55` with `q10J0`. -/
def v55ToJ0 : V55 ≃ₗ[ℝ] J0_e1 :=
  ({ toFun := fun v i => if h : i.val < 5 then v.1 ⟨i.val, h⟩ else v.2 ⟨i.val - 5, by omega⟩
     invFun := fun x => (fun i => x ⟨i.val, by omega⟩, fun j => x ⟨j.val + 5, by omega⟩)
     left_inv := fun v => by
       apply Prod.ext <;> funext i <;> fin_cases i <;> simp
     right_inv := fun x => by
       funext i; fin_cases i <;> simp
     map_add' := fun u v => by
       funext i; by_cases h : i.val < 5 <;> simp [h]
     map_smul' := fun r v => by
       funext i; by_cases h : i.val < 5 <;> simp [h] } : V55 ≃ₗ[ℝ] (Fin 10 → ℝ)).trans
    j0EquivFin10.symm

theorem q10J0_v55ToJ0 (v : V55) : q10J0 (v55ToJ0 v) = Q55 v := by
  rw [q10J0_eq_krein55]
  simp only [v55ToJ0, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    Q55_apply, Fin.sum_univ_five]
  norm_num

private def twoLOnJhalf (y : J0_e1) : Jhalf_e1 →ₗ[ℝ] Jhalf_e1 where
  toFun z := ⟨(2 : ℝ) • (y.1 * z.1), by
    have hy := (mem_J0_e1_coords_iff y.1).mp y.2
    have hz := (mem_Jhalf_e1_coords_iff z.1).mp z.2
    rw [mem_Jhalf_e1_coords_iff]
    have hmul : y.1 * z.1 =
        (1 / 2 : ℝ) • embedJ12 (y.1.α₂ • z.1.a + ZornVectorMatrix.mul (ZornVectorMatrix.conj z.1.c) (ZornVectorMatrix.conj y.1.b)) +
        (1 / 2 : ℝ) • embedJ31 (y.1.α₃ • z.1.c + ZornVectorMatrix.mul (ZornVectorMatrix.conj y.1.b) (ZornVectorMatrix.conj z.1.a)) := by
      have hy' : y.1 = y.1.α₂ • h3_diag₂ + y.1.α₃ • h3_diag₃ + embedJ23 y.1.b := by
        apply ext_h3 <;> simp [hy.1, hy.2.1, hy.2.2, h3_diag₂, h3_diag₃, embedJ23,
          add_readback, smul_readback, ZornVectorMatrix.add_zero, ZornVectorMatrix.smul_zero]
      have hz' : z.1 = embedJ12 z.1.a + embedJ31 z.1.c := by
        apply ext_h3 <;> simp [hz.1, hz.2.1, hz.2.2.1, hz.2.2.2, embedJ12, embedJ31,
          add_readback, ZornVectorMatrix.add_zero]
      conv_lhs => rw [hy', hz']
      simp only [add_mul, mul_add, smul_mul_assoc,
        h3_diag₂_mul_embedJ12, h3_diag₂_mul_embedJ31,
        h3_diag₃_mul_embedJ12, h3_diag₃_mul_embedJ31,
        embedJ23_mul_embedJ31,
        show embedJ23 y.1.b * embedJ12 z.1.a = embedJ12 z.1.a * embedJ23 y.1.b from mul_comm _ _,
        embedJ12_mul_embedJ23, smul_zero, add_zero, zero_add]
      apply ext_h3
      · simp [embedJ12, embedJ31, add_readback, smul_readback]
      · simp [embedJ12, embedJ31, add_readback, smul_readback]
      · simp [embedJ12, embedJ31, add_readback, smul_readback]
      · apply ZornVectorMatrix.ext
        · simp [embedJ12, embedJ31, add_readback, smul_readback,
            ZornVectorMatrix.smul, ZornVectorMatrix.add, ZornVectorMatrix.zero]; ring
        · funext i; fin_cases i <;> simp [embedJ12, embedJ31, add_readback, smul_readback,
            ZornVectorMatrix.smul, ZornVectorMatrix.add, ZornVectorMatrix.zero] <;> ring
        · funext i; fin_cases i <;> simp [embedJ12, embedJ31, add_readback, smul_readback,
            ZornVectorMatrix.smul, ZornVectorMatrix.add, ZornVectorMatrix.zero] <;> ring
        · simp [embedJ12, embedJ31, add_readback, smul_readback,
            ZornVectorMatrix.smul, ZornVectorMatrix.add, ZornVectorMatrix.zero]; ring
      · simp [embedJ12, embedJ31, add_readback, smul_readback,
          ZornVectorMatrix.smul, ZornVectorMatrix.add, ZornVectorMatrix.zero]
      · apply ZornVectorMatrix.ext
        · simp [embedJ12, embedJ31, add_readback, smul_readback,
            ZornVectorMatrix.smul, ZornVectorMatrix.add, ZornVectorMatrix.zero]; ring
        · funext i; fin_cases i <;> simp [embedJ12, embedJ31, add_readback, smul_readback,
            ZornVectorMatrix.smul, ZornVectorMatrix.add, ZornVectorMatrix.zero] <;> ring
        · funext i; fin_cases i <;> simp [embedJ12, embedJ31, add_readback, smul_readback,
            ZornVectorMatrix.smul, ZornVectorMatrix.add, ZornVectorMatrix.zero] <;> ring
        · simp [embedJ12, embedJ31, add_readback, smul_readback,
            ZornVectorMatrix.smul, ZornVectorMatrix.add, ZornVectorMatrix.zero]; ring
    rw [hmul]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [embedJ12, embedJ31, add_readback, smul_readback]
    · simp [embedJ12, embedJ31, add_readback, smul_readback]
    · simp [embedJ12, embedJ31, add_readback, smul_readback]
    · simp only [embedJ12, embedJ31, add_readback, smul_readback]
      apply ZornVectorMatrix.ext <;>
        simp [ZornVectorMatrix.add, ZornVectorMatrix.smul, ZornVectorMatrix.zero]⟩
  map_add' z₁ z₂ := by
    apply Subtype.ext
    change (2 : ℝ) • (y.1 * (z₁.1 + z₂.1)) = (2 : ℝ) • (y.1 * z₁.1) + (2 : ℝ) • (y.1 * z₂.1)
    rw [mul_add, smul_add]
  map_smul' r z := by
    apply Subtype.ext
    change (2 : ℝ) • (y.1 * (r • z.1)) = r • ((2 : ℝ) • (y.1 * z.1))
    rw [mul_smul_comm, smul_comm]

private lemma zorn_jhalf_sq_fst (α₂ α₃ : ℝ) (b a c : ZornVectorMatrix ℝ) :
    α₂ • (α₃ • a + ZornVectorMatrix.mul (ZornVectorMatrix.conj c)
        (ZornVectorMatrix.conj (ZornVectorMatrix.neg b))) +
      ZornVectorMatrix.mul
        (ZornVectorMatrix.conj (α₂ • c + ZornVectorMatrix.mul
          (ZornVectorMatrix.conj (ZornVectorMatrix.neg b)) (ZornVectorMatrix.conj a)))
        (ZornVectorMatrix.conj b) =
      (α₂ * α₃ - ZornVectorMatrix.norm b) • a := by
  apply ZornVectorMatrix.ext
  · simp [ZornVectorMatrix.mul, ZornVectorMatrix.conj, ZornVectorMatrix.norm,
      ZornVectorMatrix.add, ZornVectorMatrix.neg, ZornVectorMatrix.smul, ZornVec3.dot,
      Fin.sum_univ_three]; ring
  · funext i; fin_cases i <;>
      simp [ZornVectorMatrix.mul, ZornVectorMatrix.conj, ZornVectorMatrix.norm,
        ZornVectorMatrix.add, ZornVectorMatrix.neg, ZornVectorMatrix.smul,
        ZornVec3.dot, ZornVec3.cross, Fin.sum_univ_three] <;> ring
  · funext i; fin_cases i <;>
      simp [ZornVectorMatrix.mul, ZornVectorMatrix.conj, ZornVectorMatrix.norm,
        ZornVectorMatrix.add, ZornVectorMatrix.neg, ZornVectorMatrix.smul,
        ZornVec3.dot, ZornVec3.cross, Fin.sum_univ_three] <;> ring
  · simp [ZornVectorMatrix.mul, ZornVectorMatrix.conj, ZornVectorMatrix.norm,
      ZornVectorMatrix.add, ZornVectorMatrix.neg, ZornVectorMatrix.smul, ZornVec3.dot,
      Fin.sum_univ_three]; ring

private lemma zorn_jhalf_sq_snd (α₂ α₃ : ℝ) (b a c : ZornVectorMatrix ℝ) :
    α₃ • (α₂ • c + ZornVectorMatrix.mul
        (ZornVectorMatrix.conj (ZornVectorMatrix.neg b)) (ZornVectorMatrix.conj a)) +
      ZornVectorMatrix.mul
        (ZornVectorMatrix.conj b)
        (ZornVectorMatrix.conj (α₃ • a + ZornVectorMatrix.mul
          (ZornVectorMatrix.conj c) (ZornVectorMatrix.conj (ZornVectorMatrix.neg b)))) =
      (α₂ * α₃ - ZornVectorMatrix.norm b) • c := by
  apply ZornVectorMatrix.ext
  · simp [ZornVectorMatrix.mul, ZornVectorMatrix.conj, ZornVectorMatrix.norm,
      ZornVectorMatrix.add, ZornVectorMatrix.neg, ZornVectorMatrix.smul, ZornVec3.dot,
      Fin.sum_univ_three]; ring
  · funext i; fin_cases i <;>
      simp [ZornVectorMatrix.mul, ZornVectorMatrix.conj, ZornVectorMatrix.norm,
        ZornVectorMatrix.add, ZornVectorMatrix.neg, ZornVectorMatrix.smul,
        ZornVec3.dot, ZornVec3.cross, Fin.sum_univ_three] <;> ring
  · funext i; fin_cases i <;>
      simp [ZornVectorMatrix.mul, ZornVectorMatrix.conj, ZornVectorMatrix.norm,
        ZornVectorMatrix.add, ZornVectorMatrix.neg, ZornVectorMatrix.smul,
        ZornVec3.dot, ZornVec3.cross, Fin.sum_univ_three] <;> ring
  · simp [ZornVectorMatrix.mul, ZornVectorMatrix.conj, ZornVectorMatrix.norm,
      ZornVectorMatrix.add, ZornVectorMatrix.neg, ZornVectorMatrix.smul, ZornVec3.dot,
      Fin.sum_univ_three]; ring

private lemma twoLOnJhalf_sq_traceReversal (y : J0_e1) (z : Jhalf_e1) :
    twoLOnJhalf y (twoLOnJhalf (j0TraceReversal y) z) = q10J0 y • z := by
  apply jhalfEquivZorn2.injective
  have h1 (w : J0_e1) (u : Jhalf_e1) :
      jhalfEquivZorn2 (twoLOnJhalf w u) =
        (w.1.α₂ • u.1.a + ZornVectorMatrix.mul (ZornVectorMatrix.conj u.1.c) (ZornVectorMatrix.conj w.1.b),
         w.1.α₃ • u.1.c + ZornVectorMatrix.mul (ZornVectorMatrix.conj w.1.b) (ZornVectorMatrix.conj u.1.a)) := by
    have hw := (mem_J0_e1_coords_iff w.1).mp w.2
    have hu := (mem_Jhalf_e1_coords_iff u.1).mp u.2
    have hw' : w.1 = w.1.α₂ • h3_diag₂ + w.1.α₃ • h3_diag₃ + embedJ23 w.1.b := by
      apply ext_h3 <;> simp [hw.1, hw.2.1, hw.2.2, h3_diag₂, h3_diag₃, embedJ23,
        add_readback, smul_readback, ZornVectorMatrix.add_zero, ZornVectorMatrix.smul_zero]
    have hu' : u.1 = embedJ12 u.1.a + embedJ31 u.1.c := by
      apply ext_h3 <;> simp [hu.1, hu.2.1, hu.2.2.1, hu.2.2.2, embedJ12, embedJ31,
        add_readback, ZornVectorMatrix.add_zero]
    change (((2 : ℝ) • (w.1 * u.1)).a, ((2 : ℝ) • (w.1 * u.1)).c) = _
    conv_lhs => rw [hw', hu']
    simp only [add_mul, mul_add, smul_mul_assoc]
    rw [h3_diag₂_mul_embedJ12, h3_diag₂_mul_embedJ31,
      h3_diag₃_mul_embedJ12, h3_diag₃_mul_embedJ31,
      embedJ23_mul_embedJ31,
      show embedJ23 w.1.b * embedJ12 u.1.a = embedJ12 u.1.a * embedJ23 w.1.b from mul_comm _ _,
      embedJ12_mul_embedJ23]
    simp only [smul_zero, add_zero, zero_add, smul_readback, add_readback,
      embedJ12, embedJ31, ZornVectorMatrix.add, ZornVectorMatrix.smul]
    apply Prod.ext <;> apply ZornVectorMatrix.ext
    · simp; ring
    · funext i; fin_cases i <;> simp <;> ring
    · funext i; fin_cases i <;> simp <;> ring
    · simp; ring
    · simp; ring
    · funext i; fin_cases i <;> simp <;> ring
    · funext i; fin_cases i <;> simp <;> ring
    · simp; ring
  have h2 := h1 (j0TraceReversal y) z
  have ha2 : (twoLOnJhalf (j0TraceReversal y) z).1.a =
      (j0TraceReversal y).1.α₂ • z.1.a +
        ZornVectorMatrix.mul (ZornVectorMatrix.conj z.1.c)
          (ZornVectorMatrix.conj (j0TraceReversal y).1.b) := congrArg Prod.fst h2
  have hc2 : (twoLOnJhalf (j0TraceReversal y) z).1.c =
      (j0TraceReversal y).1.α₃ • z.1.c +
        ZornVectorMatrix.mul (ZornVectorMatrix.conj (j0TraceReversal y).1.b)
          (ZornVectorMatrix.conj z.1.a) := congrArg Prod.snd h2
  rw [h1 y _, ha2, hc2]
  dsimp [j0TraceReversal, q10J0]
  rw [map_smul]
  dsimp [jhalfEquivZorn2]
  exact Prod.ext (zorn_jhalf_sq_fst y.1.α₂ y.1.α₃ y.1.b z.1.a z.1.c)
    (zorn_jhalf_sq_snd y.1.α₂ y.1.α₃ y.1.b z.1.a z.1.c)

private lemma twoLOnJhalf_traceReversal_sq (y : J0_e1) (z : Jhalf_e1) :
    twoLOnJhalf (j0TraceReversal y) (twoLOnJhalf y z) = q10J0 y • z := by
  have hy := (mem_J0_e1_coords_iff y.1).mp y.2
  have hrev : j0TraceReversal (j0TraceReversal y) = y := by
    apply Subtype.ext; apply ext_h3
    · exact hy.1.symm
    · rfl
    · rfl
    · exact hy.2.1.symm
    · apply ZornVectorMatrix.ext
      · simp [j0TraceReversal, ZornVectorMatrix.neg]
      · funext i; simp [j0TraceReversal, ZornVectorMatrix.neg]
      · funext i; simp [j0TraceReversal, ZornVectorMatrix.neg]
      · simp [j0TraceReversal, ZornVectorMatrix.neg]
    · exact hy.2.2.symm
  have hq : q10J0 (j0TraceReversal y) = q10J0 y := by
    simp [q10J0, j0TraceReversal, ZornVectorMatrix.norm, ZornVectorMatrix.neg, ZornVec3.dot]
    ring
  have h := twoLOnJhalf_sq_traceReversal (j0TraceReversal y) z
  rwa [hrev, hq] at h

private def peirceCliffordVec : V55 →ₗ[ℝ] Module.End ℝ (Jhalf_e1 × Jhalf_e1) where
  toFun v :=
    { toFun := fun ⟨z₁, z₂⟩ =>
        (twoLOnJhalf (v55ToJ0 v) z₂, twoLOnJhalf (j0TraceReversal (v55ToJ0 v)) z₁)
      map_add' := fun ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ => by
        apply Prod.ext <;> simp [map_add]
      map_smul' := fun r ⟨a₁, a₂⟩ => by
        apply Prod.ext <;> simp [map_smul] }
  map_add' u v := by
    apply LinearMap.ext; rintro ⟨z₁, z₂⟩
    have hadd2 : j0TraceReversal (v55ToJ0 (u + v)) =
        j0TraceReversal (v55ToJ0 u) + j0TraceReversal (v55ToJ0 v) := by
      apply Subtype.ext; apply ext_h3
      · simp [j0TraceReversal, add_readback]
      · exact congrArg H3Zorn.α₃ (congrArg Subtype.val (map_add v55ToJ0 u v))
      · exact congrArg H3Zorn.α₂ (congrArg Subtype.val (map_add v55ToJ0 u v))
      · simp [j0TraceReversal, add_readback, ZornVectorMatrix.add, ZornVectorMatrix.zero]
      · have hb := congrArg H3Zorn.b (congrArg Subtype.val (map_add v55ToJ0 u v))
        change -(v55ToJ0 (u + v)).1.b = (-(v55ToJ0 u).1.b).add (-(v55ToJ0 v).1.b)
        rw [show (v55ToJ0 (u + v)).1.b = (v55ToJ0 u).1.b.add (v55ToJ0 v).1.b from hb]
        apply ZornVectorMatrix.ext
        · simp [ZornVectorMatrix.neg, ZornVectorMatrix.add]; ring
        · funext i; simp [ZornVectorMatrix.neg, ZornVectorMatrix.add]; ring
        · funext i; simp [ZornVectorMatrix.neg, ZornVectorMatrix.add]; ring
        · simp [ZornVectorMatrix.neg, ZornVectorMatrix.add]; ring
      · simp [j0TraceReversal, add_readback, ZornVectorMatrix.add, ZornVectorMatrix.zero]
    apply Prod.ext
    · change twoLOnJhalf (v55ToJ0 (u + v)) z₂ =
        twoLOnJhalf (v55ToJ0 u) z₂ + twoLOnJhalf (v55ToJ0 v) z₂
      rw [map_add]
      apply Subtype.ext
      change (2 : ℝ) • (((v55ToJ0 u).1 + (v55ToJ0 v).1) * z₂.1) =
        (2 : ℝ) • ((v55ToJ0 u).1 * z₂.1) + (2 : ℝ) • ((v55ToJ0 v).1 * z₂.1)
      rw [add_mul, smul_add]
    · change twoLOnJhalf (j0TraceReversal (v55ToJ0 (u + v))) z₁ =
        twoLOnJhalf (j0TraceReversal (v55ToJ0 u)) z₁ +
        twoLOnJhalf (j0TraceReversal (v55ToJ0 v)) z₁
      rw [hadd2]
      apply Subtype.ext
      change (2 : ℝ) • (((j0TraceReversal (v55ToJ0 u)).1 +
          (j0TraceReversal (v55ToJ0 v)).1) * z₁.1) =
        (2 : ℝ) • ((j0TraceReversal (v55ToJ0 u)).1 * z₁.1) +
        (2 : ℝ) • ((j0TraceReversal (v55ToJ0 v)).1 * z₁.1)
      rw [add_mul, smul_add]
  map_smul' r v := by
    apply LinearMap.ext; rintro ⟨z₁, z₂⟩
    have hsmul2 : j0TraceReversal (v55ToJ0 (r • v)) =
        r • j0TraceReversal (v55ToJ0 v) := by
      apply Subtype.ext; apply ext_h3
      · simp [j0TraceReversal, smul_readback]
      · exact congrArg H3Zorn.α₃ (congrArg Subtype.val (map_smul v55ToJ0 r v))
      · exact congrArg H3Zorn.α₂ (congrArg Subtype.val (map_smul v55ToJ0 r v))
      · simp [j0TraceReversal, smul_readback, ZornVectorMatrix.smul, ZornVectorMatrix.zero]
      · have hb := congrArg H3Zorn.b (congrArg Subtype.val (map_smul v55ToJ0 r v))
        change -(v55ToJ0 (r • v)).1.b = (-(v55ToJ0 v).1.b).smul r
        rw [show (v55ToJ0 (r • v)).1.b = (v55ToJ0 v).1.b.smul r from hb]
        apply ZornVectorMatrix.ext
        · simp [ZornVectorMatrix.neg, ZornVectorMatrix.smul]
        · funext i; simp [ZornVectorMatrix.neg, ZornVectorMatrix.smul]
        · funext i; simp [ZornVectorMatrix.neg, ZornVectorMatrix.smul]
        · simp [ZornVectorMatrix.neg, ZornVectorMatrix.smul]
      · simp [j0TraceReversal, smul_readback, ZornVectorMatrix.smul, ZornVectorMatrix.zero]
    apply Prod.ext
    · change twoLOnJhalf (v55ToJ0 (r • v)) z₂ = r • twoLOnJhalf (v55ToJ0 v) z₂
      rw [map_smul]
      apply Subtype.ext
      change (2 : ℝ) • ((r • (v55ToJ0 v).1) * z₂.1) =
        r • ((2 : ℝ) • ((v55ToJ0 v).1 * z₂.1))
      rw [smul_mul_assoc, smul_comm]
    · change twoLOnJhalf (j0TraceReversal (v55ToJ0 (r • v))) z₁ =
        r • twoLOnJhalf (j0TraceReversal (v55ToJ0 v)) z₁
      rw [hsmul2]
      apply Subtype.ext
      change (2 : ℝ) • ((r • (j0TraceReversal (v55ToJ0 v)).1) * z₁.1) =
        r • ((2 : ℝ) • ((j0TraceReversal (v55ToJ0 v)).1 * z₁.1))
      rw [smul_mul_assoc, smul_comm]

private lemma peirceCliffordVec_sq (v : V55) :
    peirceCliffordVec v * peirceCliffordVec v =
      algebraMap ℝ (Module.End ℝ (Jhalf_e1 × Jhalf_e1)) (Q55 v) := by
  apply LinearMap.ext; rintro ⟨z₁, z₂⟩
  rw [mul_apply_eq_comp]
  change (twoLOnJhalf (v55ToJ0 v) (twoLOnJhalf (j0TraceReversal (v55ToJ0 v)) z₁),
      twoLOnJhalf (j0TraceReversal (v55ToJ0 v)) (twoLOnJhalf (v55ToJ0 v) z₂)) =
    Q55 v • (z₁, z₂)
  rw [twoLOnJhalf_sq_traceReversal, twoLOnJhalf_traceReversal_sq, q10J0_v55ToJ0]
  rfl

/-- Concrete 32D Clifford representation of `Cl55` on `Jhalf_e1 × Jhalf_e1` (`16 ⊕ 16`),
realizing `Jhalf_e1` as the 16D Majorana–Weyl spinor module of `Cl55` / `so(5,5)`. -/
def cl55OnPeirceSpinor : Cl55 →ₐ[ℝ] Module.End ℝ (Jhalf_e1 × Jhalf_e1) :=
  CliffordAlgebra.lift Q55 ⟨peirceCliffordVec, peirceCliffordVec_sq⟩

/-! ## Section 2: Exact `E₆(6)` 3-Grading `16̄ ⊕ (so(5,5) ⊕ ℝ) ⊕ 16` (`finrank = 78`) -/

private lemma linearTrace_e66GradeElem :
    linearTrace ((2 / 3 : ℝ) • ((2 : ℝ) • h3_diag₁ - h3_diag₂ - h3_diag₃)) = 0 := by
  simp [linearTrace, h3_diag₁, h3_diag₂, h3_diag₃, sub_readback, smul_readback]
  norm_num

/-- The 3-grading Cartan element `H_{e66} = L_{(2/3)(2e₁ - e₂ - e₃)} ∈ h3zornCubicStabilizer`. -/
def H_e66 : h3zornCubicStabilizer :=
  ⟨jordanLmulLinear ((2 / 3 : ℝ) • ((2 : ℝ) • h3_diag₁ - h3_diag₂ - h3_diag₃)),
   (jordanLmul_mem_h3zornCubicStabilizer_iff _).mpr linearTrace_e66GradeElem⟩

private lemma h3_diag₁_mul_eq (x : H3Zorn ℝ) :
    h3_diag₁ * x = x.α₁ • h3_diag₁ + (1 / 2 : ℝ) • embedJ12 x.a + (1 / 2 : ℝ) • embedJ31 x.c := by
  have hx : x = x.α₁ • h3_diag₁ + x.α₂ • h3_diag₂ + x.α₃ • h3_diag₃ +
      embedJ12 x.a + embedJ23 x.b + embedJ31 x.c := by
    apply ext_h3 <;> simp [h3_diag₁, h3_diag₂, h3_diag₃, embedJ12, embedJ23, embedJ31,
      add_readback, smul_readback, ZornVectorMatrix.add, ZornVectorMatrix.smul,
      ZornVectorMatrix.zero]
  conv_lhs => rw [hx]
  simp only [mul_add, mul_smul_comm, h3_diag₁_mul_h3_diag₁, h3_diag₁_mul_h3_diag₂,
    h3_diag₁_mul_h3_diag₃, h3_diag₁_mul_embedJ12, h3_diag₁_mul_embedJ23,
    h3_diag₁_mul_embedJ31, smul_zero, add_zero]

private lemma h3_diag₂_mul_eq (x : H3Zorn ℝ) :
    h3_diag₂ * x = x.α₂ • h3_diag₂ + (1 / 2 : ℝ) • embedJ12 x.a + (1 / 2 : ℝ) • embedJ23 x.b := by
  have hx : x = x.α₁ • h3_diag₁ + x.α₂ • h3_diag₂ + x.α₃ • h3_diag₃ +
      embedJ12 x.a + embedJ23 x.b + embedJ31 x.c := by
    apply ext_h3 <;> simp [h3_diag₁, h3_diag₂, h3_diag₃, embedJ12, embedJ23, embedJ31,
      add_readback, smul_readback, ZornVectorMatrix.add, ZornVectorMatrix.smul,
      ZornVectorMatrix.zero]
  conv_lhs => rw [hx]
  simp only [mul_add, mul_smul_comm, h3_diag₂_mul_h3_diag₂, h3_diag₂_mul_h3_diag₃,
    h3_diag₂_mul_embedJ12, h3_diag₂_mul_embedJ23, h3_diag₂_mul_embedJ31,
    show h3_diag₂ * h3_diag₁ = 0 from (mul_comm _ _).trans h3_diag₁_mul_h3_diag₂,
    smul_zero, add_zero, zero_add]

private lemma h3_diag₃_mul_eq (x : H3Zorn ℝ) :
    h3_diag₃ * x = x.α₃ • h3_diag₃ + (1 / 2 : ℝ) • embedJ23 x.b + (1 / 2 : ℝ) • embedJ31 x.c := by
  have hx : x = x.α₁ • h3_diag₁ + x.α₂ • h3_diag₂ + x.α₃ • h3_diag₃ +
      embedJ12 x.a + embedJ23 x.b + embedJ31 x.c := by
    apply ext_h3 <;> simp [h3_diag₁, h3_diag₂, h3_diag₃, embedJ12, embedJ23, embedJ31,
      add_readback, smul_readback, ZornVectorMatrix.add, ZornVectorMatrix.smul,
      ZornVectorMatrix.zero]
  conv_lhs => rw [hx]
  simp only [mul_add, mul_smul_comm, h3_diag₃_mul_h3_diag₃,
    h3_diag₃_mul_embedJ12, h3_diag₃_mul_embedJ23, h3_diag₃_mul_embedJ31,
    show h3_diag₃ * h3_diag₁ = 0 from (mul_comm _ _).trans h3_diag₁_mul_h3_diag₃,
    show h3_diag₃ * h3_diag₂ = 0 from (mul_comm _ _).trans h3_diag₂_mul_h3_diag₃,
    smul_zero, add_zero, zero_add]

private lemma h3_mul_one (x : H3Zorn ℝ) : x * (1 : H3Zorn ℝ) = x := by
  have hx : x = x.α₁ • h3_diag₁ + x.α₂ • h3_diag₂ + x.α₃ • h3_diag₃ +
      embedJ12 x.a + embedJ23 x.b + embedJ31 x.c := by
    apply ext_h3 <;> simp [h3_diag₁, h3_diag₂, h3_diag₃, embedJ12, embedJ23, embedJ31,
      add_readback, smul_readback, ZornVectorMatrix.add_zero, ZornVectorMatrix.smul_zero]
  have h1 : (1 : H3Zorn ℝ) = h3_diag₁ + h3_diag₂ + h3_diag₃ := by
    apply ext_h3 <;> simp [h3_diag₁, h3_diag₂, h3_diag₃, one_readback, add_readback,
      ZornVectorMatrix.add_zero]
  rw [h1, mul_add, mul_add, mul_comm x h3_diag₁, mul_comm x h3_diag₂, mul_comm x h3_diag₃,
    h3_diag₁_mul_eq, h3_diag₂_mul_eq, h3_diag₃_mul_eq]
  conv_rhs => rw [hx]
  module

private lemma h3_one_mul (x : H3Zorn ℝ) : (1 : H3Zorn ℝ) * x = x :=
  (mul_comm (1 : H3Zorn ℝ) x).trans (h3_mul_one x)

private lemma H_e66_apply (x : H3Zorn ℝ) :
    H_e66.1 x = (2 : ℝ) • (h3_diag₁ * x) - (2 / 3 : ℝ) • x := by
  have h1 : (2 / 3 : ℝ) • ((2 : ℝ) • h3_diag₁ - h3_diag₂ - h3_diag₃) =
      (2 : ℝ) • h3_diag₁ - (2 / 3 : ℝ) • (1 : H3Zorn ℝ) := by
    apply ext_h3 <;> simp [h3_diag₁, h3_diag₂, h3_diag₃, sub_readback, smul_readback,
      one_readback, ZornVectorMatrix.smul_zero, ZornVectorMatrix.sub_zero] <;> norm_num
  change ((2 / 3 : ℝ) • ((2 : ℝ) • h3_diag₁ - h3_diag₂ - h3_diag₃)) * x = _
  rw [h1, sub_mul, smul_mul_assoc, smul_mul_assoc, h3_one_mul]

/-- Grade `0` Lie subalgebra `g₀ = ker(ad H_{e66}) ≤ h3zornCubicStabilizer` (`45 + 1 = 46`). -/
def e66GradeZero : LieSubalgebra ℝ h3zornCubicStabilizer where
  carrier := {T | ⁅H_e66, T⁆ = 0}
  zero_mem' := by simp
  add_mem' {T U} hT hU := by
    change ⁅H_e66, T + U⁆ = 0
    rw [lie_add, hT, hU, add_zero]
  smul_mem' r {T} hT := by
    change ⁅H_e66, r • T⁆ = 0
    rw [lie_smul, hT, smul_zero]
  lie_mem' {T U} hT hU := by
    change ⁅H_e66, ⁅T, U⁆⁆ = 0
    rw [leibniz_lie, hT, hU, zero_lie, lie_zero, add_zero]

/-- Grade `+1` submodule `g₊₁ = ker(ad H_{e66} - id) ≤ h3zornCubicStabilizer` (`16`). -/
def e66GradePlus1 : Submodule ℝ h3zornCubicStabilizer :=
  LinearMap.ker (LieAlgebra.ad ℝ h3zornCubicStabilizer H_e66 - LinearMap.id)

/-- Grade `-1` submodule `g₋₁ = ker(ad H_{e66} + id) ≤ h3zornCubicStabilizer` (`16̄`). -/
def e66GradeMinus1 : Submodule ℝ h3zornCubicStabilizer :=
  LinearMap.ker (LieAlgebra.ad ℝ h3zornCubicStabilizer H_e66 +
    (LinearMap.id : Module.End ℝ h3zornCubicStabilizer))

@[simp] theorem mem_e66GradeZero_iff (T : h3zornCubicStabilizer) :
    T ∈ e66GradeZero ↔ ⁅H_e66, T⁆ = 0 := Iff.rfl

@[simp] theorem mem_e66GradePlus1_iff (T : h3zornCubicStabilizer) :
    T ∈ e66GradePlus1 ↔ ⁅H_e66, T⁆ = T := by
  change (LieAlgebra.ad ℝ h3zornCubicStabilizer H_e66 -
    (LinearMap.id : Module.End ℝ h3zornCubicStabilizer)) T = 0 ↔ _
  simp [sub_eq_zero]

@[simp] theorem mem_e66GradeMinus1_iff (T : h3zornCubicStabilizer) :
    T ∈ e66GradeMinus1 ↔ ⁅H_e66, T⁆ = -T := by
  change (LieAlgebra.ad ℝ h3zornCubicStabilizer H_e66 +
    (LinearMap.id : Module.End ℝ h3zornCubicStabilizer)) T = 0 ↔ _
  simp [add_eq_zero_iff_eq_neg]

/-- Graded bracket inclusions `[g₀, g₊₁] ⊆ g₊₁`, `[g₀, g₋₁] ⊆ g₋₁`, `[g₊₁, g₋₁] ⊆ g₀`. -/
theorem e66_bracket_zero_plus1 {T X : h3zornCubicStabilizer}
    (hT : T ∈ e66GradeZero) (hX : X ∈ e66GradePlus1) :
    ⁅T, X⁆ ∈ e66GradePlus1 := by
  rw [mem_e66GradePlus1_iff] at hX ⊢
  rw [mem_e66GradeZero_iff] at hT
  rw [leibniz_lie, hT, hX, zero_lie, zero_add]

theorem e66_bracket_zero_minus1 {T X : h3zornCubicStabilizer}
    (hT : T ∈ e66GradeZero) (hX : X ∈ e66GradeMinus1) :
    ⁅T, X⁆ ∈ e66GradeMinus1 := by
  rw [mem_e66GradeMinus1_iff] at hX ⊢
  rw [mem_e66GradeZero_iff] at hT
  rw [leibniz_lie, hT, hX, zero_lie, zero_add, lie_neg]

theorem e66_bracket_plus1_minus1 {X Y : h3zornCubicStabilizer}
    (hX : X ∈ e66GradePlus1) (hY : Y ∈ e66GradeMinus1) :
    ⁅X, Y⁆ ∈ e66GradeZero := by
  rw [mem_e66GradePlus1_iff] at hX
  rw [mem_e66GradeMinus1_iff] at hY
  rw [mem_e66GradeZero_iff, leibniz_lie, hX, hY, lie_neg, add_neg_cancel]

private lemma ad_Ldiag1_Jhalf (z : Jhalf_e1) :
    ⁅jordanLmulLinear h3_diag₁,
      (h3ZornJordanInnerDerivation h3_diag₁ z.1 : Module.End ℝ (H3Zorn ℝ))⁆ =
      (1 / 4 : ℝ) • jordanLmulLinear z.1 := by
  have hder : (h3ZornJordanInnerDerivation h3_diag₁ z.1 : Module.End ℝ (H3Zorn ℝ)) ∈
      H3ZornF4Derivations := h3ZornJordanInnerDerivation_mem_F4 h3_diag₁ z.1
  let D : H3ZornF4Derivations := ⟨_, hder⟩
  have hcomm : ⁅(D : Module.End ℝ (H3Zorn ℝ)), jordanLmulLinear h3_diag₁⁆ =
      jordanLmulLinear (D.1 h3_diag₁) := by
    apply LinearMap.ext; intro w
    change D.1 (h3_diag₁ * w) - h3_diag₁ * D.1 w = D.1 h3_diag₁ * w
    rw [D.2 h3_diag₁ w]
    abel
  have hDz : D.1 h3_diag₁ = -(1 / 4 : ℝ) • z.1 := by
    change h3_diag₁ * (z.1 * h3_diag₁) - z.1 * (h3_diag₁ * h3_diag₁) = _
    rw [h3_diag₁_mul_h3_diag₁, mul_comm z.1 h3_diag₁, z.2, mul_smul_comm, z.2]
    module
  rw [← lie_skew (jordanLmulLinear h3_diag₁) D.1, hcomm, hDz, neg_smul, map_neg, map_smul, neg_neg]

private lemma ad_He66_jordanLmul_Jhalf (z : Jhalf_e1) :
    ⁅H_e66.1, jordanLmulLinear z.1⁆ =
      (2 : ℝ) • (h3ZornJordanInnerDerivation h3_diag₁ z.1 : Module.End ℝ (H3Zorn ℝ)) := by
  apply LinearMap.ext; intro w
  rw [LieRing.of_associative_ring_bracket]
  change H_e66.1 (z.1 * w) - z.1 * H_e66.1 w =
    (2 : ℝ) • (h3_diag₁ * (z.1 * w) - z.1 * (h3_diag₁ * w))
  rw [H_e66_apply, H_e66_apply, mul_sub, mul_smul_comm, mul_smul_comm]
  module

private lemma ad_He66_inner_Jhalf (z : Jhalf_e1) :
    ⁅H_e66.1, (h3ZornJordanInnerDerivation h3_diag₁ z.1 : Module.End ℝ (H3Zorn ℝ))⁆ =
      (1 / 2 : ℝ) • jordanLmulLinear z.1 := by
  have hH : H_e66.1 = (2 : ℝ) • jordanLmulLinear h3_diag₁ - (2 / 3 : ℝ) • LinearMap.id := by
    apply LinearMap.ext; intro x; exact H_e66_apply x
  rw [hH, sub_lie, smul_lie]
  have hid : ⁅(2 / 3 : ℝ) • (LinearMap.id : Module.End ℝ (H3Zorn ℝ)),
      (h3ZornJordanInnerDerivation h3_diag₁ z.1 : Module.End ℝ (H3Zorn ℝ))⁆ = 0 := by
    apply LinearMap.ext; intro x
    rw [LieRing.of_associative_ring_bracket]
    change (2 / 3 : ℝ) • ((h3ZornJordanInnerDerivation h3_diag₁ z.1).1 x) -
      (h3ZornJordanInnerDerivation h3_diag₁ z.1).1 ((2 / 3 : ℝ) • x) = 0
    rw [LinearMap.map_smul, sub_self]
  rw [hid, sub_zero, ad_Ldiag1_Jhalf z, smul_smul]
  norm_num

private lemma Jhalf_trace_zero (z : Jhalf_e1) : linearTrace z.1 = 0 := by
  have hc := (mem_Jhalf_e1_coords_iff z.1).mp z.2
  change z.1.α₁ + z.1.α₂ + z.1.α₃ = 0
  rw [hc.1, hc.2.1, hc.2.2.1]
  norm_num

/-- Explicit 16D embedding of `Jhalf_e1` into `e66GradePlus1` (`16`). -/
def e66PlusLift : Jhalf_e1 →ₗ[ℝ] h3zornCubicStabilizer where
  toFun z :=
    ⟨(1 / 2 : ℝ) • jordanLmulLinear z.1 +
        (h3ZornJordanInnerDerivation h3_diag₁ z.1 : Module.End ℝ (H3Zorn ℝ)),
     h3zornCubicStabilizer.add_mem
       (h3zornCubicStabilizer.smul_mem _
         ((jordanLmul_mem_h3zornCubicStabilizer_iff z.1).mpr (Jhalf_trace_zero z)))
       (H3ZornF4Derivations_le_h3zornCubicStabilizer
         (h3ZornJordanInnerDerivation_mem_F4 h3_diag₁ z.1))⟩
  map_add' z₁ z₂ := by
    apply Subtype.ext; apply LinearMap.ext; intro w
    change (1 / 2 : ℝ) • ((z₁.1 + z₂.1) * w) +
        (h3_diag₁ * ((z₁.1 + z₂.1) * w) - (z₁.1 + z₂.1) * (h3_diag₁ * w)) =
      ((1 / 2 : ℝ) • (z₁.1 * w) + (h3_diag₁ * (z₁.1 * w) - z₁.1 * (h3_diag₁ * w))) +
        ((1 / 2 : ℝ) • (z₂.1 * w) + (h3_diag₁ * (z₂.1 * w) - z₂.1 * (h3_diag₁ * w)))
    rw [add_mul, mul_add, add_mul, smul_add]
    abel
  map_smul' r z := by
    apply Subtype.ext; apply LinearMap.ext; intro w
    change (1 / 2 : ℝ) • ((r • z.1) * w) +
        (h3_diag₁ * ((r • z.1) * w) - (r • z.1) * (h3_diag₁ * w)) =
      r • ((1 / 2 : ℝ) • (z.1 * w) + (h3_diag₁ * (z.1 * w) - z.1 * (h3_diag₁ * w)))
    rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc]
    module

/-- Explicit 16D embedding of `Jhalf_e1` into `e66GradeMinus1` (`16̄`). -/
def e66MinusLift : Jhalf_e1 →ₗ[ℝ] h3zornCubicStabilizer where
  toFun z :=
    ⟨(1 / 2 : ℝ) • jordanLmulLinear z.1 -
        (h3ZornJordanInnerDerivation h3_diag₁ z.1 : Module.End ℝ (H3Zorn ℝ)),
     h3zornCubicStabilizer.sub_mem
       (h3zornCubicStabilizer.smul_mem _
         ((jordanLmul_mem_h3zornCubicStabilizer_iff z.1).mpr (Jhalf_trace_zero z)))
       (H3ZornF4Derivations_le_h3zornCubicStabilizer
         (h3ZornJordanInnerDerivation_mem_F4 h3_diag₁ z.1))⟩
  map_add' z₁ z₂ := by
    apply Subtype.ext; apply LinearMap.ext; intro w
    change (1 / 2 : ℝ) • ((z₁.1 + z₂.1) * w) -
        (h3_diag₁ * ((z₁.1 + z₂.1) * w) - (z₁.1 + z₂.1) * (h3_diag₁ * w)) =
      ((1 / 2 : ℝ) • (z₁.1 * w) - (h3_diag₁ * (z₁.1 * w) - z₁.1 * (h3_diag₁ * w))) +
        ((1 / 2 : ℝ) • (z₂.1 * w) - (h3_diag₁ * (z₂.1 * w) - z₂.1 * (h3_diag₁ * w)))
    rw [add_mul, mul_add, add_mul, smul_add]
    abel
  map_smul' r z := by
    apply Subtype.ext; apply LinearMap.ext; intro w
    change (1 / 2 : ℝ) • ((r • z.1) * w) -
        (h3_diag₁ * ((r • z.1) * w) - (r • z.1) * (h3_diag₁ * w)) =
      r • ((1 / 2 : ℝ) • (z.1 * w) - (h3_diag₁ * (z.1 * w) - z.1 * (h3_diag₁ * w)))
    rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc]
    module

theorem e66PlusLift_mem (z : Jhalf_e1) : e66PlusLift z ∈ e66GradePlus1 := by
  rw [mem_e66GradePlus1_iff]
  apply Subtype.ext
  change ⁅H_e66.1, (e66PlusLift z).1⁆ = (e66PlusLift z).1
  dsimp [e66PlusLift]
  rw [lie_add, lie_smul, ad_He66_jordanLmul_Jhalf z, ad_He66_inner_Jhalf z]
  module

theorem e66MinusLift_mem (z : Jhalf_e1) : e66MinusLift z ∈ e66GradeMinus1 := by
  rw [mem_e66GradeMinus1_iff]
  apply Subtype.ext
  change ⁅H_e66.1, (e66MinusLift z).1⁆ = -(e66MinusLift z).1
  dsimp [e66MinusLift]
  rw [lie_sub, lie_smul, ad_He66_jordanLmul_Jhalf z, ad_He66_inner_Jhalf z]
  module

theorem e66PlusLift_injective : Function.Injective e66PlusLift := by
  intro z₁ z₂ h
  have h1 := congrArg (fun T : h3zornCubicStabilizer => T.1 (1 : H3Zorn ℝ)) h
  have heval (z : Jhalf_e1) : (e66PlusLift z).1 (1 : H3Zorn ℝ) = (1 / 2 : ℝ) • z.1 := by
    change (1 / 2 : ℝ) • (z.1 * 1) + (h3_diag₁ * (z.1 * 1) - z.1 * (h3_diag₁ * 1)) = _
    rw [h3_mul_one, h3_mul_one, mul_comm z.1 h3_diag₁, z.2, sub_self, add_zero]
  rw [heval z₁, heval z₂] at h1
  apply Subtype.ext
  calc z₁.1 = (2 : ℝ) • ((1 / 2 : ℝ) • z₁.1) := by rw [smul_smul]; norm_num
    _ = (2 : ℝ) • ((1 / 2 : ℝ) • z₂.1) := by rw [h1]
    _ = z₂.1 := by rw [smul_smul]; norm_num

theorem e66MinusLift_injective : Function.Injective e66MinusLift := by
  intro z₁ z₂ h
  have h1 := congrArg (fun T : h3zornCubicStabilizer => T.1 (1 : H3Zorn ℝ)) h
  have heval (z : Jhalf_e1) : (e66MinusLift z).1 (1 : H3Zorn ℝ) = (1 / 2 : ℝ) • z.1 := by
    change (1 / 2 : ℝ) • (z.1 * 1) - (h3_diag₁ * (z.1 * 1) - z.1 * (h3_diag₁ * 1)) = _
    rw [h3_mul_one, h3_mul_one, mul_comm z.1 h3_diag₁, z.2, sub_self, sub_zero]
  rw [heval z₁, heval z₂] at h1
  apply Subtype.ext
  calc z₁.1 = (2 : ℝ) • ((1 / 2 : ℝ) • z₁.1) := by rw [smul_smul]; norm_num
    _ = (2 : ℝ) • ((1 / 2 : ℝ) • z₂.1) := by rw [h1]
    _ = z₂.1 := by rw [smul_smul]; norm_num

theorem finrank_e66GradePlus1_ge : 16 ≤ Module.finrank ℝ e66GradePlus1 := by
  let f : Jhalf_e1 →ₗ[ℝ] e66GradePlus1 := e66PlusLift.codRestrict e66GradePlus1 e66PlusLift_mem
  have hf : Function.Injective f := fun z₁ z₂ h =>
    e66PlusLift_injective (congrArg Subtype.val h)
  have hle := LinearMap.finrank_le_finrank_of_injective hf
  rwa [finrank_Jhalf_e1] at hle

theorem finrank_e66GradeMinus1_ge : 16 ≤ Module.finrank ℝ e66GradeMinus1 := by
  let f : Jhalf_e1 →ₗ[ℝ] e66GradeMinus1 := e66MinusLift.codRestrict e66GradeMinus1 e66MinusLift_mem
  have hf : Function.Injective f := fun z₁ z₂ h =>
    e66MinusLift_injective (congrArg Subtype.val h)
  have hle := LinearMap.finrank_le_finrank_of_injective hf
  rwa [finrank_Jhalf_e1] at hle

/-! ### Grade `0` Identification `e66GradeZero ≃ₗ⁅ℝ⁆ (so55KreinLieSubalgebra × ℝ)` -/

private lemma e66GradeZero_comm_Ldiag1 {T : h3zornCubicStabilizer} (hT : T ∈ e66GradeZero)
    (x : H3Zorn ℝ) :
    h3_diag₁ * T.1 x = T.1 (h3_diag₁ * x) := by
  rw [mem_e66GradeZero_iff] at hT
  have hx := congrArg (fun S : h3zornCubicStabilizer => S.1 x) hT
  change H_e66.1 (T.1 x) - T.1 (H_e66.1 x) = 0 at hx
  rw [H_e66_apply, H_e66_apply, map_sub, map_smul, map_smul] at hx
  have hx2 : (2 : ℝ) • (h3_diag₁ * T.1 x - T.1 (h3_diag₁ * x)) = 0 := by
    calc (2 : ℝ) • (h3_diag₁ * T.1 x - T.1 (h3_diag₁ * x))
        = ((2 : ℝ) • (h3_diag₁ * T.1 x) - (2 / 3 : ℝ) • T.1 x) -
            ((2 : ℝ) • T.1 (h3_diag₁ * x) - (2 / 3 : ℝ) • T.1 x) := by module
      _ = 0 := hx
  have hz : h3_diag₁ * T.1 x - T.1 (h3_diag₁ * x) = 0 :=
    (smul_eq_zero.mp hx2).resolve_left two_ne_zero
  exact sub_eq_zero.mp hz

private lemma e66GradeZero_maps_J0 {T : h3zornCubicStabilizer} (hT : T ∈ e66GradeZero)
    {y : H3Zorn ℝ} (hy : y ∈ J0_e1) : T.1 y ∈ J0_e1 := by
  rw [mem_J0_e1_iff, e66GradeZero_comm_Ldiag1 hT y, hy, map_zero]

private lemma e66GradeZero_apply_diag1 {T : h3zornCubicStabilizer} (hT : T ∈ e66GradeZero) :
    T.1 h3_diag₁ = (T.1 h3_diag₁).α₁ • h3_diag₁ := by
  have he : h3_diag₁ * T.1 h3_diag₁ = T.1 h3_diag₁ := by
    rw [e66GradeZero_comm_Ldiag1 hT h3_diag₁, h3_diag₁_mul_h3_diag₁]
  have hw := h3_diag₁_mul_eq (T.1 h3_diag₁)
  rw [he] at hw
  have hα2 : (T.1 h3_diag₁).α₂ = 0 := by
    have h := congrArg H3Zorn.α₂ hw
    simp [add_readback, smul_readback, h3_diag₁, embedJ12, embedJ31] at h
    exact h
  have hα3 : (T.1 h3_diag₁).α₃ = 0 := by
    have h := congrArg H3Zorn.α₃ hw
    simp [add_readback, smul_readback, h3_diag₁, embedJ12, embedJ31] at h
    exact h
  have ha : (T.1 h3_diag₁).a = (1 / 2 : ℝ) • (T.1 h3_diag₁).a := by
    have h := congrArg H3Zorn.a hw
    simpa [add_readback, smul_readback, h3_diag₁, embedJ12, embedJ31,
      ZornVectorMatrix.smul_zero, ZornVectorMatrix.zero_add, ZornVectorMatrix.add_zero] using h
  have hb : (T.1 h3_diag₁).b = 0 := by
    have h := congrArg H3Zorn.b hw
    simpa [add_readback, smul_readback, h3_diag₁, embedJ12, embedJ31,
      ZornVectorMatrix.smul_zero, ZornVectorMatrix.zero_add, ZornVectorMatrix.add_zero] using h
  have hc : (T.1 h3_diag₁).c = (1 / 2 : ℝ) • (T.1 h3_diag₁).c := by
    have h := congrArg H3Zorn.c hw
    simpa [add_readback, smul_readback, h3_diag₁, embedJ12, embedJ31,
      ZornVectorMatrix.smul_zero, ZornVectorMatrix.zero_add, ZornVectorMatrix.add_zero] using h
  have ha0 : (T.1 h3_diag₁).a = 0 := by
    have ha2 : (1 / 2 : ℝ) • (T.1 h3_diag₁).a = 0 := by
      calc (1 / 2 : ℝ) • (T.1 h3_diag₁).a = (T.1 h3_diag₁).a - (1 / 2 : ℝ) • (T.1 h3_diag₁).a := by module
        _ = 0 := sub_eq_zero.mpr ha
    calc (T.1 h3_diag₁).a = (2 : ℝ) • ((1 / 2 : ℝ) • (T.1 h3_diag₁).a) := by rw [smul_smul]; norm_num
      _ = 0 := by rw [ha2, smul_zero]
  have hc0 : (T.1 h3_diag₁).c = 0 := by
    have hc2 : (1 / 2 : ℝ) • (T.1 h3_diag₁).c = 0 := by
      calc (1 / 2 : ℝ) • (T.1 h3_diag₁).c = (T.1 h3_diag₁).c - (1 / 2 : ℝ) • (T.1 h3_diag₁).c := by module
        _ = 0 := sub_eq_zero.mpr hc
    calc (T.1 h3_diag₁).c = (2 : ℝ) • ((1 / 2 : ℝ) • (T.1 h3_diag₁).c) := by rw [smul_smul]; norm_num
      _ = 0 := by rw [hc2, smul_zero]
  apply ext_h3
  · simp [h3_diag₁, smul_readback]
  · change (T.1 h3_diag₁).α₂ = (T.1 h3_diag₁).α₁ * h3_diag₁.α₂
    rw [hα2, h3_diag₁]; simp
  · change (T.1 h3_diag₁).α₃ = (T.1 h3_diag₁).α₁ * h3_diag₁.α₃
    rw [hα3, h3_diag₁]; simp
  · rw [ha0]; simp [h3_diag₁, smul_readback, ZornVectorMatrix.smul_zero]
  · rw [hb]; simp [h3_diag₁, smul_readback, ZornVectorMatrix.smul_zero]
  · rw [hc0]; simp [h3_diag₁, smul_readback, ZornVectorMatrix.smul_zero]

private lemma six_normTrilin_diag1_J0 (y z : J0_e1) :
    6 * h3zornNormTrilin h3_diag₁ y.1 z.1 =
      2 * (∑ i : Fin 10, sign55 i * j0EquivFin10 y i * j0EquivFin10 z i) := by
  have hy := (mem_J0_e1_coords_iff y.1).mp y.2
  have hz := (mem_J0_e1_coords_iff z.1).mp z.2
  rw [h3zornNormTrilin_apply, show (6 : ℝ) * ((1 / 6 : ℝ) * traceBilin h3_diag₁ (crossProduct y.1 z.1)) =
      traceBilin h3_diag₁ (crossProduct y.1 z.1) by ring]
  have htr : traceBilin h3_diag₁ (crossProduct y.1 z.1) =
      (crossProduct y.1 z.1).α₁ := by
    simp [traceBilin, h3_diag₁, ZornVectorMatrix.zero_mul,
      ZornVectorMatrix.trace_zero]
  rw [htr]
  have hcp : (crossProduct y.1 z.1).α₁ = y.1.α₂ * z.1.α₃ + z.1.α₂ * y.1.α₃ - zornBilin y.1.b z.1.b := by
    simp only [H3Zorn.crossProduct, adjointQuad, add_readback, sub_readback, zornBilin,
      ZornVectorMatrix.norm, ZornVectorMatrix.trace, ZornVectorMatrix.mul,
      ZornVectorMatrix.conj, ZornVectorMatrix.add, ZornVec3.dot, Fin.sum_univ_three]
    ring
  rw [hcp]
  simp only [j0EquivFin10, LinearEquiv.coe_mk, Fin.sum_univ_succ, Fin.val_succ,
    Fin.val_zero, sign55, zornBilin, ZornVectorMatrix.trace, ZornVectorMatrix.mul,
    ZornVectorMatrix.conj, ZornVec3.dot]
  norm_num
  ring

private def e66GradeZeroJ0Op (T : e66GradeZero) : Module.End ℝ (Fin 10 → ℝ) :=
  let lam : ℝ := (T.1.1 h3_diag₁).α₁
  let j0End : Module.End ℝ J0_e1 :=
    (T.1.1.comp J0_e1.subtype).codRestrict J0_e1 (fun y => e66GradeZero_maps_J0 T.2 y.2) +
      ((1 / 2 : ℝ) * lam) • LinearMap.id
  j0EquivFin10.toLinearMap.comp (j0End.comp j0EquivFin10.symm.toLinearMap)

private lemma e66GradeZeroJ0Op_mem_so55 (T : e66GradeZero) :
    LinearMap.toMatrixAlgEquiv (Pi.basisFun ℝ (Fin 10)) (e66GradeZeroJ0Op T) ∈
      so55KreinLieSubalgebra := by
  change IsSO55KreinMatrix _
  rw [isSO55KreinMatrix_iff_entry]
  intro i j
  let y : J0_e1 := j0EquivFin10.symm (Pi.single i (1 : ℝ))
  let z : J0_e1 := j0EquivFin10.symm (Pi.single j (1 : ℝ))
  have hC := T.1.2 h3_diag₁ y.1 z.1
  change h3zornNormTrilin (T.1.1 h3_diag₁) y.1 z.1 +
    h3zornNormTrilin h3_diag₁ (T.1.1 y.1) z.1 +
    h3zornNormTrilin h3_diag₁ y.1 (T.1.1 z.1) = 0 at hC
  rw [e66GradeZero_apply_diag1 T.2, map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
    smul_eq_mul] at hC
  have hC6 := scalar_mul_six_skew hC
  let lam := (T.1.1 h3_diag₁).α₁
  let Ty : J0_e1 := ⟨T.1.1 y.1, e66GradeZero_maps_J0 T.2 y.2⟩
  let Tz : J0_e1 := ⟨T.1.1 z.1, e66GradeZero_maps_J0 T.2 z.2⟩
  have heq : 6 * h3zornNormTrilin h3_diag₁ (Ty.1 + ((1 / 2 : ℝ) * lam) • y.1) z.1 +
      6 * h3zornNormTrilin h3_diag₁ y.1 (Tz.1 + ((1 / 2 : ℝ) * lam) • z.1) = 0 := by
    simp only [map_add, map_smul, smul_eq_mul]
    exact scalar_six_skew_halves hC6
  let Ty' : J0_e1 := ⟨Ty.1 + ((1 / 2 : ℝ) * lam) • y.1, J0_e1.add_mem Ty.2 (J0_e1.smul_mem _ y.2)⟩
  let Tz' : J0_e1 := ⟨Tz.1 + ((1 / 2 : ℝ) * lam) • z.1, J0_e1.add_mem Tz.2 (J0_e1.smul_mem _ z.2)⟩
  change 6 * h3zornNormTrilin h3_diag₁ Ty'.1 z.1 + 6 * h3zornNormTrilin h3_diag₁ y.1 Tz'.1 = 0 at heq
  rw [six_normTrilin_diag1_J0 Ty' z, six_normTrilin_diag1_J0 y Tz'] at heq
  have hy_eq : j0EquivFin10 y = Pi.single i (1 : ℝ) := j0EquivFin10.apply_symm_apply _
  have hz_eq : j0EquivFin10 z = Pi.single j (1 : ℝ) := j0EquivFin10.apply_symm_apply _
  have hTy_eq : j0EquivFin10 Ty' = (e66GradeZeroJ0Op T) (Pi.single i (1 : ℝ)) := rfl
  have hTz_eq : j0EquivFin10 Tz' = (e66GradeZeroJ0Op T) (Pi.single j (1 : ℝ)) := rfl
  rw [hy_eq, hz_eq, hTy_eq, hTz_eq] at heq
  have hs1 : (∑ k : Fin 10, sign55 k * (e66GradeZeroJ0Op T) (Pi.single i (1 : ℝ)) k *
        (Pi.single j (1 : ℝ) : Fin 10 → ℝ) k) =
      sign55 j * (LinearMap.toMatrixAlgEquiv (Pi.basisFun ℝ (Fin 10)) (e66GradeZeroJ0Op T)) j i := by
    rw [Finset.sum_eq_single j]
    · simp [LinearMap.toMatrixAlgEquiv_apply]
    · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  have hs2 : (∑ k : Fin 10, sign55 k * (Pi.single i (1 : ℝ) : Fin 10 → ℝ) k *
        (e66GradeZeroJ0Op T) (Pi.single j (1 : ℝ)) k) =
      sign55 i * (LinearMap.toMatrixAlgEquiv (Pi.basisFun ℝ (Fin 10)) (e66GradeZeroJ0Op T)) i j := by
    rw [Finset.sum_eq_single i]
    · simp [LinearMap.toMatrixAlgEquiv_apply]
    · intro k _ hki; simp [Pi.single_eq_of_ne hki]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  rw [hs1, hs2] at heq
  simp only [← mul_assoc] at heq
  exact scalar_so55_skew_entry heq

private lemma e66GradeZeroJ0Op_apply (T : e66GradeZero) (v : Fin 10 → ℝ) :
    (j0EquivFin10.symm ((e66GradeZeroJ0Op T) v)).1 =
      T.1.1 (j0EquivFin10.symm v).1 +
        ((1 / 2 : ℝ) * (T.1.1 h3_diag₁).α₁) • (j0EquivFin10.symm v).1 := by
  dsimp [e66GradeZeroJ0Op]
  rw [j0EquivFin10.symm_apply_apply]
  rfl

private lemma scalar_shift_commutator {M : Type*} [AddCommGroup M] [Module ℝ M]
    (f g : M →ₗ[ℝ] M) (a b : ℝ) (x : M) :
    (f (g x + b • x) + a • (g x + b • x)) - (g (f x + a • x) + b • (f x + a • x)) =
      f (g x) - g (f x) := by
  simp only [map_add, map_smul, smul_add, smul_smul, mul_comm a b]
  abel

/-- Lie algebra homomorphism `e66GradeZero →ₗ⁅ℝ⁆ (so55KreinLieSubalgebra × ℝ)` sending `T`
to `(T|_{J0} + (λ/2) I, λ)` where `T(e₁) = λ e₁`. -/
def e66GradeZeroToSO55ProdR :
    e66GradeZero →ₗ⁅ℝ⁆ (so55KreinLieSubalgebra × ℝ) where
  toFun T :=
    (⟨LinearMap.toMatrixAlgEquiv (Pi.basisFun ℝ (Fin 10)) (e66GradeZeroJ0Op T),
      e66GradeZeroJ0Op_mem_so55 T⟩,
     (T.1.1 h3_diag₁).α₁)
  map_add' T U := by
    apply Prod.ext
    · apply Subtype.ext
      change LinearMap.toMatrixAlgEquiv (Pi.basisFun ℝ (Fin 10)) (e66GradeZeroJ0Op (T + U)) =
        LinearMap.toMatrixAlgEquiv (Pi.basisFun ℝ (Fin 10)) (e66GradeZeroJ0Op T) +
        LinearMap.toMatrixAlgEquiv (Pi.basisFun ℝ (Fin 10)) (e66GradeZeroJ0Op U)
      rw [← map_add]
      congr 1
      apply LinearMap.ext; intro v
      apply j0EquivFin10.symm.injective
      rw [LinearMap.add_apply, map_add, Subtype.ext_iff, Submodule.coe_add,
        e66GradeZeroJ0Op_apply (T + U) v, e66GradeZeroJ0Op_apply T v, e66GradeZeroJ0Op_apply U v]
      have hadd_op : ((T + U).1.1 (j0EquivFin10.symm v).1 : H3Zorn ℝ) =
          T.1.1 (j0EquivFin10.symm v).1 + U.1.1 (j0EquivFin10.symm v).1 := rfl
      have hlam_add : ((T + U).1.1 h3_diag₁).α₁ = (T.1.1 h3_diag₁).α₁ + (U.1.1 h3_diag₁).α₁ := rfl
      rw [hadd_op, hlam_add, mul_add, add_smul]
      abel
    · change ((T.1.1 + U.1.1) h3_diag₁).α₁ = _
      simp [add_readback]
  map_smul' r T := by
    apply Prod.ext
    · apply Subtype.ext
      change LinearMap.toMatrixAlgEquiv (Pi.basisFun ℝ (Fin 10)) (e66GradeZeroJ0Op (r • T)) =
        r • LinearMap.toMatrixAlgEquiv (Pi.basisFun ℝ (Fin 10)) (e66GradeZeroJ0Op T)
      rw [← map_smul]
      congr 1
      apply LinearMap.ext; intro v
      apply j0EquivFin10.symm.injective
      rw [LinearMap.smul_apply, map_smul, Subtype.ext_iff, Submodule.coe_smul,
        e66GradeZeroJ0Op_apply (r • T) v, e66GradeZeroJ0Op_apply T v]
      have hsmul_op : ((r • T).1.1 (j0EquivFin10.symm v).1 : H3Zorn ℝ) =
          r • T.1.1 (j0EquivFin10.symm v).1 := rfl
      have hlam_smul : ((r • T).1.1 h3_diag₁).α₁ = r * (T.1.1 h3_diag₁).α₁ := rfl
      rw [hsmul_op, hlam_smul, smul_add, smul_smul, mul_left_comm]
    · change ((r • T.1.1) h3_diag₁).α₁ = _
      simp [smul_readback, smul_eq_mul]
  map_lie' {T U} := by
    have hlam : (⁅T, U⁆.1.1 h3_diag₁).α₁ = 0 := by
      change (T.1.1 (U.1.1 h3_diag₁) - U.1.1 (T.1.1 h3_diag₁)).α₁ = 0
      rw [e66GradeZero_apply_diag1 T.2, e66GradeZero_apply_diag1 U.2,
        map_smul, map_smul, e66GradeZero_apply_diag1 T.2, e66GradeZero_apply_diag1 U.2]
      simp [smul_readback, h3_diag₁, mul_comm]
    apply Prod.ext
    · apply Subtype.ext
      change LinearMap.toMatrixAlgEquiv (Pi.basisFun ℝ (Fin 10)) (e66GradeZeroJ0Op ⁅T, U⁆) =
        ⁅LinearMap.toMatrixAlgEquiv (Pi.basisFun ℝ (Fin 10)) (e66GradeZeroJ0Op T),
          LinearMap.toMatrixAlgEquiv (Pi.basisFun ℝ (Fin 10)) (e66GradeZeroJ0Op U)⁆
      rw [LieRing.of_associative_ring_bracket, ← map_mul, ← map_mul, ← map_sub]
      congr 1
      apply LinearMap.ext; intro v
      apply j0EquivFin10.symm.injective
      rw [LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
        map_sub, Subtype.ext_iff, Submodule.coe_sub,
        e66GradeZeroJ0Op_apply ⁅T, U⁆ v,
        e66GradeZeroJ0Op_apply T ((e66GradeZeroJ0Op U) v),
        e66GradeZeroJ0Op_apply U ((e66GradeZeroJ0Op T) v),
        e66GradeZeroJ0Op_apply U v,
        e66GradeZeroJ0Op_apply T v]
      have hTU_coe : (⁅T, U⁆.1.1 (j0EquivFin10.symm v).1 : H3Zorn ℝ) =
          T.1.1 (U.1.1 (j0EquivFin10.symm v).1) - U.1.1 (T.1.1 (j0EquivFin10.symm v).1) := rfl
      rw [hlam, mul_zero, zero_smul, add_zero, hTU_coe]
      exact (scalar_shift_commutator T.1.1 U.1.1
        ((1 / 2 : ℝ) * (T.1.1 h3_diag₁).α₁) ((1 / 2 : ℝ) * (U.1.1 h3_diag₁).α₁)
        (j0EquivFin10.symm v).1).symm
    · rw [hlam]
      change (0 : ℝ) = ⁅(T.1.1 h3_diag₁).α₁, (U.1.1 h3_diag₁).α₁⁆
      rw [LieRing.of_associative_ring_bracket, mul_comm, sub_self]

private lemma zorn_nucleus_trace_zero_eq_zero (u : ZornVectorMatrix ℝ)
    (htr : ZornVectorMatrix.trace u = 0)
    (hnuc : ∀ x y : ZornVectorMatrix ℝ,
      ZornVectorMatrix.mul x (ZornVectorMatrix.mul y u) =
        ZornVectorMatrix.mul (ZornVectorMatrix.mul x y) u) :
    u = 0 := by
  have hE11 (i : Fin 3) :
      ZornVectorMatrix.mul ZornVectorMatrix.E11 (ZornVectorMatrix.mul (ZornVectorMatrix.U i) u) =
        ZornVectorMatrix.mul (ZornVectorMatrix.mul ZornVectorMatrix.E11 (ZornVectorMatrix.U i)) u :=
    hnuc ZornVectorMatrix.E11 (ZornVectorMatrix.U i)
  have hE22 (i : Fin 3) :
      ZornVectorMatrix.mul ZornVectorMatrix.E22 (ZornVectorMatrix.mul (ZornVectorMatrix.V i) u) =
        ZornVectorMatrix.mul (ZornVectorMatrix.mul ZornVectorMatrix.E22 (ZornVectorMatrix.V i)) u :=
    hnuc ZornVectorMatrix.E22 (ZornVectorMatrix.V i)
  have hU01 := hnuc (ZornVectorMatrix.U 0) (ZornVectorMatrix.U 1)
  have hv0 : u.v 0 = 0 := by
    have h := congrFun (congrArg ZornVectorMatrix.w (hE11 1)) 2
    simp [ZornVectorMatrix.E11, ZornVectorMatrix.U, ZornVec3.basis, ZornVectorMatrix.mul,
      ZornVec3.dot, ZornVec3.cross, Fin.sum_univ_three] at h
    linarith
  have hv1 : u.v 1 = 0 := by
    have h := congrFun (congrArg ZornVectorMatrix.w (hE11 0)) 2
    simp [ZornVectorMatrix.E11, ZornVectorMatrix.U, ZornVec3.basis, ZornVectorMatrix.mul,
      ZornVec3.dot, ZornVec3.cross, Fin.sum_univ_three] at h
    linarith
  have hv2 : u.v 2 = 0 := by
    have h := congrFun (congrArg ZornVectorMatrix.w (hE11 0)) 1
    simp [ZornVectorMatrix.E11, ZornVectorMatrix.U, ZornVec3.basis, ZornVectorMatrix.mul,
      ZornVec3.dot, ZornVec3.cross, Fin.sum_univ_three] at h
    linarith
  have hw0 : u.w 0 = 0 := by
    have h := congrFun (congrArg ZornVectorMatrix.v (hE22 1)) 2
    simp [ZornVectorMatrix.E22, ZornVectorMatrix.V, ZornVec3.basis, ZornVectorMatrix.mul,
      ZornVec3.dot, ZornVec3.cross, Fin.sum_univ_three] at h
    linarith
  have hw1 : u.w 1 = 0 := by
    have h := congrFun (congrArg ZornVectorMatrix.v (hE22 0)) 2
    simp [ZornVectorMatrix.E22, ZornVectorMatrix.V, ZornVec3.basis, ZornVectorMatrix.mul,
      ZornVec3.dot, ZornVec3.cross, Fin.sum_univ_three] at h
    linarith
  have hw2 : u.w 2 = 0 := by
    have h := congrFun (congrArg ZornVectorMatrix.v (hE22 0)) 1
    simp [ZornVectorMatrix.E22, ZornVectorMatrix.V, ZornVec3.basis, ZornVectorMatrix.mul,
      ZornVec3.dot, ZornVec3.cross, Fin.sum_univ_three] at h
    linarith
  have hab : u.a = u.b := by
    have h := congrFun (congrArg ZornVectorMatrix.w hU01) 2
    simp [ZornVectorMatrix.U, ZornVec3.basis, ZornVectorMatrix.mul,
      ZornVec3.dot, ZornVec3.cross, Fin.sum_univ_three] at h
    linarith
  have htr' : u.a + u.b = 0 := htr
  apply ZornVectorMatrix.ext
  · change u.a = 0; linarith
  · funext i; fin_cases i <;> simp [hv0, hv1, hv2, ZornVectorMatrix.zero]
  · funext i; fin_cases i <;> simp [hw0, hw1, hw2, ZornVectorMatrix.zero]
  · change u.b = 0; linarith

theorem e66GradeZeroToSO55ProdR_injective :
    Function.Injective e66GradeZeroToSO55ProdR := by
  intro T₁ T₂ h
  rw [← sub_eq_zero]
  let T : e66GradeZero := T₁ - T₂
  have h0 : e66GradeZeroToSO55ProdR T = 0 := by rw [map_sub, h, sub_self]
  have hlam : (T.1.1 h3_diag₁).α₁ = 0 := congrArg Prod.snd h0
  have hj0op : e66GradeZeroJ0Op T = 0 :=
    (LinearMap.toMatrixAlgEquiv (Pi.basisFun ℝ (Fin 10))).injective (congrArg Subtype.val (congrArg Prod.fst h0))
  have hd1 : T.1.1 h3_diag₁ = 0 := by
    rw [e66GradeZero_apply_diag1 T.2, hlam, zero_smul]
  have hj0 : ∀ y ∈ J0_e1, T.1.1 y = 0 := by
    intro y hy
    have hv := congrArg (fun f : Module.End ℝ (Fin 10 → ℝ) => j0EquivFin10.symm (f (j0EquivFin10 ⟨y, hy⟩))) hj0op
    simp only [e66GradeZeroJ0Op, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply, LinearMap.zero_apply, map_zero, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.id_coe, id_eq, hlam, mul_zero, zero_smul, add_zero] at hv
    exact congrArg Subtype.val hv
  have hd2_mem : h3_diag₂ ∈ J0_e1 := (mem_J0_e1_coords_iff _).mpr ⟨rfl, rfl, rfl⟩
  have hd3_mem : h3_diag₃ ∈ J0_e1 := (mem_J0_e1_coords_iff _).mpr ⟨rfl, rfl, rfl⟩
  have hb_mem (b : ZornVectorMatrix ℝ) : embedJ23 b ∈ J0_e1 :=
    (mem_J0_e1_coords_iff _).mpr ⟨rfl, rfl, rfl⟩
  have hd2 : T.1.1 h3_diag₂ = 0 := hj0 h3_diag₂ hd2_mem
  have hd3 : T.1.1 h3_diag₃ = 0 := hj0 h3_diag₃ hd3_mem
  have hb0 (b : ZornVectorMatrix ℝ) : T.1.1 (embedJ23 b) = 0 := hj0 (embedJ23 b) (hb_mem b)
  have hone : T.1.1 (1 : H3Zorn ℝ) = 0 := by
    have hsum : (1 : H3Zorn ℝ) = h3_diag₁ + h3_diag₂ + h3_diag₃ := by
      apply ext_h3 <;> simp [h3_diag₁, h3_diag₂, h3_diag₃, one_readback, add_readback,
        ZornVectorMatrix.add_zero]
    rw [hsum, map_add, map_add, hd1, hd2, hd3, add_zero, add_zero]
  have hder : T.1.1 ∈ H3ZornF4Derivations := h3zorn_cubic_unit_stabilizer_le_F4 ⟨T.1.2, hone⟩
  have hisder : ∀ x y : H3Zorn ℝ, T.1.1 (x * y) = T.1.1 x * y + x * T.1.1 y := hder
  let da (a : ZornVectorMatrix ℝ) : ZornVectorMatrix ℝ := (T.1.1 (embedJ12 a)).a
  let dc (c : ZornVectorMatrix ℝ) : ZornVectorMatrix ℝ := (T.1.1 (embedJ31 c)).c
  have hda (a : ZornVectorMatrix ℝ) : T.1.1 (embedJ12 a) = embedJ12 (da a) := by
    have hcomm1 : h3_diag₁ * T.1.1 (embedJ12 a) = (1 / 2 : ℝ) • T.1.1 (embedJ12 a) := by
      rw [e66GradeZero_comm_Ldiag1 T.2 (embedJ12 a), h3_diag₁_mul_embedJ12, map_smul]
    have hmem : T.1.1 (embedJ12 a) ∈ Jhalf_e1 := hcomm1
    have hc3 := (mem_Jhalf_e1_coords_iff _).mp hmem
    have hcomm3 : h3_diag₃ * T.1.1 (embedJ12 a) = 0 := by
      have h := hisder h3_diag₃ (embedJ12 a)
      rw [hd3, zero_mul, zero_add, h3_diag₃_mul_embedJ12, map_zero] at h
      exact h.symm
    have hw3 := h3_diag₃_mul_eq (T.1.1 (embedJ12 a))
    rw [hcomm3] at hw3
    have hc0 : (T.1.1 (embedJ12 a)).c = 0 := by
      have hc' := congrArg H3Zorn.c hw3.symm
      simp [add_readback, smul_readback, h3_diag₃, embedJ23, embedJ31,
        ZornVectorMatrix.smul_zero, ZornVectorMatrix.add_zero, ZornVectorMatrix.zero_add] at hc'
      have hc0' : (1 / 2 : ℝ) • (T.1.1 (embedJ12 a)).c = 0 := by
        rw [one_div]; exact hc'
      calc (T.1.1 (embedJ12 a)).c = (2 : ℝ) • ((1 / 2 : ℝ) • (T.1.1 (embedJ12 a)).c) := by
            rw [smul_smul]; norm_num
        _ = 0 := by rw [hc0', smul_zero]
    apply ext_h3
    · exact hc3.1
    · exact hc3.2.1
    · exact hc3.2.2.1
    · rfl
    · exact hc3.2.2.2
    · exact hc0
  have hdc (c : ZornVectorMatrix ℝ) : T.1.1 (embedJ31 c) = embedJ31 (dc c) := by
    have hcomm1 : h3_diag₁ * T.1.1 (embedJ31 c) = (1 / 2 : ℝ) • T.1.1 (embedJ31 c) := by
      rw [e66GradeZero_comm_Ldiag1 T.2 (embedJ31 c), h3_diag₁_mul_embedJ31, map_smul]
    have hmem : T.1.1 (embedJ31 c) ∈ Jhalf_e1 := hcomm1
    have hc2 := (mem_Jhalf_e1_coords_iff _).mp hmem
    have hcomm2 : h3_diag₂ * T.1.1 (embedJ31 c) = 0 := by
      have h := hisder h3_diag₂ (embedJ31 c)
      rw [hd2, zero_mul, zero_add, h3_diag₂_mul_embedJ31, map_zero] at h
      exact h.symm
    have hw2 := h3_diag₂_mul_eq (T.1.1 (embedJ31 c))
    rw [hcomm2] at hw2
    have ha0 : (T.1.1 (embedJ31 c)).a = 0 := by
      have ha' := congrArg H3Zorn.a hw2.symm
      simp [add_readback, smul_readback, h3_diag₂, embedJ12, embedJ23,
        ZornVectorMatrix.smul_zero, ZornVectorMatrix.add_zero, ZornVectorMatrix.zero_add] at ha'
      have ha0' : (1 / 2 : ℝ) • (T.1.1 (embedJ31 c)).a = 0 := by
        rw [one_div]; exact ha'
      calc (T.1.1 (embedJ31 c)).a = (2 : ℝ) • ((1 / 2 : ℝ) • (T.1.1 (embedJ31 c)).a) := by
            rw [smul_smul]; norm_num
        _ = 0 := by rw [ha0', smul_zero]
    apply ext_h3
    · exact hc2.1
    · exact hc2.2.1
    · exact hc2.2.2.1
    · exact ha0
    · exact hc2.2.2.2
    · rfl
  have hconj_one : ZornVectorMatrix.conj (ZornVectorMatrix.one : ZornVectorMatrix ℝ) =
      ZornVectorMatrix.one := by
    apply ZornVectorMatrix.ext <;> simp [ZornVectorMatrix.conj, ZornVectorMatrix.one]
  let d₁ : ZornVectorMatrix ℝ := da ZornVectorMatrix.one
  have hdc_eq (c : ZornVectorMatrix ℝ) : dc c = ZornVectorMatrix.mul c d₁.conj := by
    have h := hisder (embedJ12 ZornVectorMatrix.one) (embedJ23 c.conj)
    rw [hb0 c.conj, mul_zero, add_zero, hda ZornVectorMatrix.one,
      embedJ12_mul_embedJ23, embedJ12_mul_embedJ23, ZornVectorMatrix.conj_conj,
      hconj_one, ZornVectorMatrix.mul_one, map_smul, hdc c] at h
    have hc := congrArg H3Zorn.c h
    simp [smul_readback, embedJ31] at hc
    have hc' : (1 / 2 : ℝ) • dc c = (1 / 2 : ℝ) • ZornVectorMatrix.mul c d₁.conj := by
      rw [one_div]; exact hc
    calc dc c = (2 : ℝ) • ((1 / 2 : ℝ) • dc c) := by rw [smul_smul]; norm_num
      _ = (2 : ℝ) • ((1 / 2 : ℝ) • ZornVectorMatrix.mul c d₁.conj) := by rw [hc']
      _ = ZornVectorMatrix.mul c d₁.conj := by rw [smul_smul]; norm_num
  have hda_eq (a : ZornVectorMatrix ℝ) : da a = ZornVectorMatrix.mul d₁ a := by
    have h := hisder (embedJ23 a.conj) (embedJ31 ZornVectorMatrix.one)
    rw [hb0 a.conj, zero_mul, zero_add, hdc ZornVectorMatrix.one, hdc_eq ZornVectorMatrix.one,
      ZornVectorMatrix.one_mul, embedJ23_mul_embedJ31, embedJ23_mul_embedJ31,
      ZornVectorMatrix.conj_conj, hconj_one, ZornVectorMatrix.one_mul,
      map_smul, hda a, ZornVectorMatrix.conj_conj] at h
    have ha := congrArg H3Zorn.a h
    simp [smul_readback, embedJ12] at ha
    have ha' : (1 / 2 : ℝ) • da a = (1 / 2 : ℝ) • ZornVectorMatrix.mul d₁ a := by
      rw [one_div]; exact ha
    calc da a = (2 : ℝ) • ((1 / 2 : ℝ) • da a) := by rw [smul_smul]; norm_num
      _ = (2 : ℝ) • ((1 / 2 : ℝ) • ZornVectorMatrix.mul d₁ a) := by rw [ha']
      _ = ZornVectorMatrix.mul d₁ a := by rw [smul_smul]; norm_num
  have hnuc : ∀ x y : ZornVectorMatrix ℝ,
      ZornVectorMatrix.mul x (ZornVectorMatrix.mul y d₁.conj) =
        ZornVectorMatrix.mul (ZornVectorMatrix.mul x y) d₁.conj := by
    intro x y
    have h := hisder (embedJ12 y.conj) (embedJ23 x.conj)
    rw [hb0 x.conj, mul_zero, add_zero, hda y.conj, hda_eq y.conj,
      embedJ12_mul_embedJ23, embedJ12_mul_embedJ23, ZornVectorMatrix.conj_conj,
      ZornVectorMatrix.conj_conj, ZornVectorMatrix.conj_mul, ZornVectorMatrix.conj_conj,
      map_smul, hdc _, hdc_eq _] at h
    have hc := congrArg H3Zorn.c h
    simp [smul_readback, embedJ31] at hc
    have hc' : (1 / 2 : ℝ) • ZornVectorMatrix.mul (ZornVectorMatrix.mul x y) d₁.conj =
        (1 / 2 : ℝ) • ZornVectorMatrix.mul x (ZornVectorMatrix.mul y d₁.conj) := by
      rw [one_div]; exact hc
    calc ZornVectorMatrix.mul x (ZornVectorMatrix.mul y d₁.conj)
        = (2 : ℝ) • ((1 / 2 : ℝ) • ZornVectorMatrix.mul x (ZornVectorMatrix.mul y d₁.conj)) := by
            rw [smul_smul]; norm_num
      _ = (2 : ℝ) • ((1 / 2 : ℝ) • ZornVectorMatrix.mul (ZornVectorMatrix.mul x y) d₁.conj) := by
            rw [← hc']
      _ = ZornVectorMatrix.mul (ZornVectorMatrix.mul x y) d₁.conj := by
            rw [smul_smul]; norm_num
  have hd1_tr : ZornVectorMatrix.trace d₁.conj = 0 := by
    have h := hisder (embedJ12 ZornVectorMatrix.one) (embedJ12 ZornVectorMatrix.one)
    rw [embedJ12_mul_embedJ12, map_smul, map_add, hd1, hd2, add_zero, smul_zero,
      hda ZornVectorMatrix.one, mul_comm (embedJ12 ZornVectorMatrix.one), embedJ12_mul_embedJ12] at h
    have hα1 := congrArg H3Zorn.α₁ h.symm
    have hzb : zornBilin (da ZornVectorMatrix.one) ZornVectorMatrix.one = ZornVectorMatrix.trace d₁ := by
      simp [zornBilin, hconj_one, ZornVectorMatrix.mul_one, d₁]
    rw [hzb] at hα1
    simp [add_readback, smul_readback, h3_diag₁, h3_diag₂] at hα1
    have htr_d1 : ZornVectorMatrix.trace d₁ = 0 := by linarith
    rw [ZornVectorMatrix.trace_conj]
    exact htr_d1
  have hu0 : d₁.conj = 0 := zorn_nucleus_trace_zero_eq_zero d₁.conj hd1_tr hnuc
  have hd1_zero : d₁ = 0 := by
    rw [← ZornVectorMatrix.conj_conj d₁, hu0]
    exact ZornVectorMatrix.conj_zero
  have hTzero : T.1.1 = 0 := by
    apply LinearMap.ext; intro x
    have hx : x = x.α₁ • h3_diag₁ + x.α₂ • h3_diag₂ + x.α₃ • h3_diag₃ +
        embedJ12 x.a + embedJ23 x.b + embedJ31 x.c := by
      apply ext_h3
      · simp [h3_diag₁, h3_diag₂, h3_diag₃, embedJ12, embedJ23, embedJ31,
          add_readback, smul_readback]
      · simp [h3_diag₁, h3_diag₂, h3_diag₃, embedJ12, embedJ23, embedJ31,
          add_readback, smul_readback]
      · simp [h3_diag₁, h3_diag₂, h3_diag₃, embedJ12, embedJ23, embedJ31,
          add_readback, smul_readback]
      · simp [h3_diag₁, h3_diag₂, h3_diag₃, embedJ12, embedJ23, embedJ31,
          add_readback, smul_readback, ZornVectorMatrix.smul_zero,
          ZornVectorMatrix.add_zero, ZornVectorMatrix.zero_add]
      · simp [h3_diag₁, h3_diag₂, h3_diag₃, embedJ12, embedJ23, embedJ31,
          add_readback, smul_readback, ZornVectorMatrix.smul_zero,
          ZornVectorMatrix.add_zero, ZornVectorMatrix.zero_add]
      · simp [h3_diag₁, h3_diag₂, h3_diag₃, embedJ12, embedJ23, embedJ31,
          add_readback, smul_readback, ZornVectorMatrix.smul_zero,
          ZornVectorMatrix.add_zero, ZornVectorMatrix.zero_add]
    have ha_zero : T.1.1 (embedJ12 x.a) = 0 := by
      rw [hda, hda_eq, hd1_zero]
      have hzm : ZornVectorMatrix.mul 0 x.a = 0 := by
        apply ZornVectorMatrix.ext <;>
          simp [ZornVectorMatrix.mul, ZornVec3.dot, ZornVec3.cross, ZornVectorMatrix.zero]
      rw [hzm]
      apply ext_h3 <;> first | exact rfl | (change (0 : ZornVectorMatrix ℝ) = 0; rfl)
    have hc_zero : T.1.1 (embedJ31 x.c) = 0 := by
      rw [hdc, hdc_eq, hu0]
      have hmz : ZornVectorMatrix.mul x.c 0 = 0 := by
        apply ZornVectorMatrix.ext <;>
          simp [ZornVectorMatrix.mul, ZornVec3.dot, ZornVec3.cross, ZornVectorMatrix.zero]
      rw [hmz]
      apply ext_h3 <;> first | exact rfl | (change (0 : ZornVectorMatrix ℝ) = 0; rfl)
    rw [hx, map_add, map_add, map_add, map_add, map_add,
      map_smul, map_smul, map_smul, hd1, hd2, hd3, hb0, ha_zero, hc_zero,
      smul_zero, smul_zero, smul_zero, add_zero, add_zero, add_zero, add_zero, add_zero,
      LinearMap.zero_apply]
  have hT0 : T = 0 := Subtype.ext (Subtype.ext hTzero)
  change T = 0 at hT0
  exact hT0

private lemma h3_comm_decomp (y x1 x0 xh : H3Zorn ℝ)
    (hy1 : y * x1 = 0) (hx1 : h3_diag₁ * x1 = x1)
    (h2 : h3_diag₁ * (y * x0) = 0) (h3 : h3_diag₁ * x0 = 0)
    (h4 : h3_diag₁ * (y * xh) = (1 / 2 : ℝ) • (y * xh))
    (h5 : h3_diag₁ * xh = (1 / 2 : ℝ) • xh) :
    h3_diag₁ * (y * (x1 + x0 + xh)) - y * (h3_diag₁ * (x1 + x0 + xh)) = 0 := by
  rw [mul_add, mul_add, mul_add, mul_add, mul_add, mul_add, mul_add, mul_add,
    hy1, mul_zero, zero_add, hx1, hy1, zero_add,
    h2, h3, mul_zero, zero_add, zero_add,
    h4, h5, mul_smul_comm, sub_self]

private lemma diag1_comm_jordanLmul_J0 {y : H3Zorn ℝ} (hy : y ∈ J0_e1) :
    ⁅jordanLmulLinear h3_diag₁, jordanLmulLinear y⁆ = 0 := by
  apply LinearMap.ext; intro x
  rw [LieRing.of_associative_ring_bracket]
  change h3_diag₁ * (y * x) - y * (h3_diag₁ * x) = 0
  have hyc := (mem_J0_e1_coords_iff y).mp hy
  have hy' : y = y.α₂ • h3_diag₂ + y.α₃ • h3_diag₃ + embedJ23 y.b := by
    apply ext_h3 <;> simp [hyc.1, hyc.2.1, hyc.2.2, h3_diag₂, h3_diag₃, embedJ23,
      add_readback, smul_readback, ZornVectorMatrix.add_zero, ZornVectorMatrix.smul_zero]
  let x0 : H3Zorn ℝ := x.α₂ • h3_diag₂ + x.α₃ • h3_diag₃ + embedJ23 x.b
  let xh : H3Zorn ℝ := embedJ12 x.a + embedJ31 x.c
  have hx : x = x.α₁ • h3_diag₁ + x0 + xh := by
    apply ext_h3 <;> simp [x0, xh, h3_diag₁, h3_diag₂, h3_diag₃, embedJ12, embedJ23, embedJ31,
      add_readback, smul_readback, ZornVectorMatrix.add_zero, ZornVectorMatrix.smul_zero]
  have hx0 : x0 ∈ J0_e1 :=
    (mem_J0_e1_coords_iff _).mpr ⟨by simp [x0, h3_diag₂, h3_diag₃, embedJ23, add_readback, smul_readback],
      by simp [x0, h3_diag₂, h3_diag₃, embedJ23, add_readback, smul_readback, ZornVectorMatrix.add_zero,
        ZornVectorMatrix.smul_zero],
      by simp [x0, h3_diag₂, h3_diag₃, embedJ23, add_readback, smul_readback, ZornVectorMatrix.add_zero,
        ZornVectorMatrix.smul_zero]⟩
  have hxh : xh ∈ Jhalf_e1 :=
    (mem_Jhalf_e1_coords_iff _).mpr ⟨by simp [xh, embedJ12, embedJ31, add_readback],
      by simp [xh, embedJ12, embedJ31, add_readback],
      by simp [xh, embedJ12, embedJ31, add_readback],
      by simp [xh, embedJ12, embedJ31, add_readback, ZornVectorMatrix.add_zero]⟩
  have hj0_mul : y * x0 ∈ J0_e1 := by
    dsimp [x0]
    rw [mem_J0_e1_coords_iff, hy']
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
      h3_diag₂_mul_h3_diag₂, h3_diag₂_mul_h3_diag₃, h3_diag₃_mul_h3_diag₃,
      h3_diag₂_mul_embedJ23, h3_diag₃_mul_embedJ23, embedJ23_mul_embedJ23,
      show h3_diag₃ * h3_diag₂ = 0 from (mul_comm _ _).trans h3_diag₂_mul_h3_diag₃,
      show embedJ23 y.b * h3_diag₂ = (1 / 2 : ℝ) • embedJ23 y.b from
        (mul_comm _ _).trans (h3_diag₂_mul_embedJ23 y.b),
      show embedJ23 y.b * h3_diag₃ = (1 / 2 : ℝ) • embedJ23 y.b from
        (mul_comm _ _).trans (h3_diag₃_mul_embedJ23 y.b),
      smul_zero, add_zero, zero_add]
    refine ⟨?_, ?_, ?_⟩
    · simp [add_readback, smul_readback, h3_diag₂, h3_diag₃, embedJ23]
    · simp [add_readback, smul_readback, h3_diag₂, h3_diag₃, embedJ23,
        ZornVectorMatrix.add_zero, ZornVectorMatrix.smul_zero]
    · simp [add_readback, smul_readback, h3_diag₂, h3_diag₃, embedJ23,
        ZornVectorMatrix.add_zero, ZornVectorMatrix.smul_zero]
  have hjhalf_mul : y * xh ∈ Jhalf_e1 := by
    have hm := (twoLOnJhalf ⟨y, hy⟩ ⟨xh, hxh⟩).2
    rw [mem_Jhalf_e1_iff] at hm ⊢
    have hm' : h3_diag₁ * ((2 : ℝ) • (y * xh)) = (1 / 2 : ℝ) • ((2 : ℝ) • (y * xh)) := hm
    rw [mul_smul_comm, smul_comm (1 / 2 : ℝ) (2 : ℝ)] at hm'
    have h2 := congrArg (fun z : H3Zorn ℝ => (1 / 2 : ℝ) • z) hm'
    simpa [smul_smul] using h2
  have h1 : y * (x.α₁ • h3_diag₁) = 0 := by
    rw [mul_smul_comm, show y * h3_diag₁ = 0 from by rw [mul_comm]; exact hy, smul_zero]
  have hx1 : h3_diag₁ * (x.α₁ • h3_diag₁) = x.α₁ • h3_diag₁ := by
    rw [mul_smul_comm, h3_diag₁_mul_h3_diag₁]
  have h2 : h3_diag₁ * (y * x0) = 0 := hj0_mul
  have h3 : h3_diag₁ * x0 = 0 := hx0
  have h4 : h3_diag₁ * (y * xh) = (1 / 2 : ℝ) • (y * xh) := hjhalf_mul
  have h5 : h3_diag₁ * xh = (1 / 2 : ℝ) • xh := hxh
  rw [hx]
  exact h3_comm_decomp y (x.α₁ • h3_diag₁) x0 xh h1 hx1 h2 h3 h4 h5

private lemma jordanLmul_diag1_comm_self :
    ⁅jordanLmulLinear h3_diag₁, jordanLmulLinear h3_diag₁⁆ = 0 := lie_self _

private def j10TraceZeroVec : Fin 10 → H3Zorn ℝ
  | 0 => (2 : ℝ) • h3_diag₁ - h3_diag₂ - h3_diag₃
  | 1 => h3_diag₂ - h3_diag₃
  | ⟨i + 2, hi⟩ => embedJ23 (zorn_basis ⟨i, Nat.lt_of_add_lt_add_right hi⟩)

private lemma j10TraceZeroVec_trace (j : Fin 10) : linearTrace (j10TraceZeroVec j) = 0 := by
  fin_cases j <;> simp [j10TraceZeroVec, linearTrace, h3_diag₁, h3_diag₂, h3_diag₃,
    embedJ23, sub_readback, smul_readback] <;> norm_num

private lemma j10TraceZeroVec_comm_He66 (j : Fin 10) :
    ⁅H_e66.1, jordanLmulLinear (j10TraceZeroVec j)⁆ = 0 := by
  have hH : H_e66.1 = (2 : ℝ) • jordanLmulLinear h3_diag₁ - (2 / 3 : ℝ) • LinearMap.id := by
    apply LinearMap.ext; intro x; exact H_e66_apply x
  rw [hH, sub_lie, smul_lie]
  have hid : ⁅(2 / 3 : ℝ) • (LinearMap.id : Module.End ℝ (H3Zorn ℝ)),
      jordanLmulLinear (j10TraceZeroVec j)⁆ = 0 := by
    apply LinearMap.ext; intro x
    rw [LieRing.of_associative_ring_bracket]
    change (2 / 3 : ℝ) • (j10TraceZeroVec j * x) -
      j10TraceZeroVec j * ((2 / 3 : ℝ) • x) = 0
    rw [mul_smul_comm, sub_self]
  rw [hid, sub_zero]
  rcases j with ⟨_ | _ | i, hi⟩
  · change (2 : ℝ) • ⁅jordanLmulLinear h3_diag₁,
      jordanLmulLinear ((2 : ℝ) • h3_diag₁ - h3_diag₂ - h3_diag₃)⁆ = 0
    have hsplit : jordanLmulLinear ((2 : ℝ) • h3_diag₁ - h3_diag₂ - h3_diag₃) =
        (2 : ℝ) • jordanLmulLinear h3_diag₁ - jordanLmulLinear h3_diag₂ - jordanLmulLinear h3_diag₃ := by
      rw [map_sub, map_sub, map_smul]
    have hc2 := diag1_comm_jordanLmul_J0 ((mem_J0_e1_coords_iff h3_diag₂).mpr ⟨rfl, rfl, rfl⟩)
    have hc3 := diag1_comm_jordanLmul_J0 ((mem_J0_e1_coords_iff h3_diag₃).mpr ⟨rfl, rfl, rfl⟩)
    rw [hsplit, lie_sub, lie_sub, lie_smul, jordanLmul_diag1_comm_self, hc2, hc3]
    simp
  · have hc2 := diag1_comm_jordanLmul_J0 ((mem_J0_e1_coords_iff h3_diag₂).mpr ⟨rfl, rfl, rfl⟩)
    have hc3 := diag1_comm_jordanLmul_J0 ((mem_J0_e1_coords_iff h3_diag₃).mpr ⟨rfl, rfl, rfl⟩)
    change (2 : ℝ) • ⁅jordanLmulLinear h3_diag₁, jordanLmulLinear (h3_diag₂ - h3_diag₃)⁆ = 0
    rw [map_sub, lie_sub, hc2, hc3, sub_self, smul_zero]
  · have hc := diag1_comm_jordanLmul_J0
      ((mem_J0_e1_coords_iff (embedJ23 (zorn_basis ⟨i, Nat.lt_of_add_lt_add_right hi⟩))).mpr
        ⟨rfl, rfl, rfl⟩)
    change (2 : ℝ) • ⁅jordanLmulLinear h3_diag₁,
      jordanLmulLinear (embedJ23 (zorn_basis ⟨i, Nat.lt_of_add_lt_add_right hi⟩))⁆ = 0
    rw [hc, smul_zero]

private lemma e66_trialityDerivation_mem_ker_peirceShiftEv (k : Fin 28) :
    (⟨trialityDerivation k, (f4Basis (trialityIndex k)).property⟩ : H3ZornF4Derivations) ∈
      LinearMap.ker peirceShiftEv := by
  rw [ker_peirceShiftEv_iff_diags_zero]
  change (trialityDerivation k) h3_diag₁ = 0 ∧
    (trialityDerivation k) h3_diag₂ = 0 ∧ (trialityDerivation k) h3_diag₃ = 0
  rw [trialityDerivation_eq_inner k]
  refine ⟨?_, ?_, ?_⟩ <;> simp only [h3ZornJordanInnerDerivation_apply]
  · rw [mul_comm (embedJ12 (zorn_basis (trialityPair k).2)) h3_diag₁,
      h3_diag₁_mul_embedJ12, mul_smul_comm, embedJ12_mul_embedJ12,
      mul_comm (embedJ12 (zorn_basis (trialityPair k).1)) h3_diag₁,
      h3_diag₁_mul_embedJ12, mul_smul_comm, embedJ12_mul_embedJ12,
      zornBilin_symm (zorn_basis (trialityPair k).1)]
    module
  · rw [mul_comm (embedJ12 (zorn_basis (trialityPair k).2)) h3_diag₂,
      h3_diag₂_mul_embedJ12, mul_smul_comm, embedJ12_mul_embedJ12,
      mul_comm (embedJ12 (zorn_basis (trialityPair k).1)) h3_diag₂,
      h3_diag₂_mul_embedJ12, mul_smul_comm, embedJ12_mul_embedJ12,
      zornBilin_symm (zorn_basis (trialityPair k).1)]
    module
  · rw [mul_comm (embedJ12 (zorn_basis (trialityPair k).2)) h3_diag₃,
      h3_diag₃_mul_embedJ12, mul_zero,
      mul_comm (embedJ12 (zorn_basis (trialityPair k).1)) h3_diag₃,
      h3_diag₃_mul_embedJ12, mul_zero, sub_self]

private lemma der_comm_He66_of_diag1_zero (D : H3ZornF4Derivations) (h1 : D.1 h3_diag₁ = 0) :
    (⟨D.1, H3ZornF4Derivations_le_h3zornCubicStabilizer D.2⟩ : h3zornCubicStabilizer) ∈
      e66GradeZero := by
  rw [mem_e66GradeZero_iff]
  apply Subtype.ext
  apply LinearMap.ext; intro x
  change H_e66.1 (D.1 x) - D.1 (H_e66.1 x) = 0
  rw [H_e66_apply, H_e66_apply, map_sub, map_smul, map_smul, D.2 h3_diag₁ x, h1,
    zero_mul, zero_add]
  abel

private noncomputable def e66GradeZeroBasisVec : Fin 28 ⊕ Fin 8 ⊕ Fin 10 → e66GradeZero
  | Sum.inl k =>
    ⟨⟨trialityDerivation k,
      H3ZornF4Derivations_le_h3zornCubicStabilizer (f4Basis (trialityIndex k)).property⟩,
     der_comm_He66_of_diag1_zero ⟨trialityDerivation k, (f4Basis (trialityIndex k)).property⟩
       ((ker_peirceShiftEv_iff_diags_zero ⟨trialityDerivation k,
         (f4Basis (trialityIndex k)).property⟩).mp (e66_trialityDerivation_mem_ker_peirceShiftEv k)).1⟩
  | Sum.inr (Sum.inl i) =>
    ⟨⟨(peirceShiftSection (0, zorn_basis i, 0)).1,
      H3ZornF4Derivations_le_h3zornCubicStabilizer (peirceShiftSection (0, zorn_basis i, 0)).2⟩,
     der_comm_He66_of_diag1_zero (peirceShiftSection (0, zorn_basis i, 0)) (by
       change (-4 : ℝ) • (h3ZornJordanInnerDerivation h3_diag₁ (embedJ12 0) : EndH3) h3_diag₁ +
         (-4 : ℝ) • (h3ZornJordanInnerDerivation h3_diag₂ (embedJ23 (zorn_basis i)) : EndH3) h3_diag₁ +
         (4 : ℝ) • (h3ZornJordanInnerDerivation h3_diag₁ (embedJ31 0) : EndH3) h3_diag₁ = 0
       have he12 : embedJ12 (0 : ZornVectorMatrix ℝ) = 0 := by apply ext_h3 <;> rfl
       have he31 : embedJ31 (0 : ZornVectorMatrix ℝ) = 0 := by apply ext_h3 <;> rfl
       rw [he12, he31, h3ZornJordanInnerDerivation_apply, h3ZornJordanInnerDerivation_apply,
         mul_comm (embedJ23 (zorn_basis i)) h3_diag₁, h3_diag₁_mul_embedJ23,
         mul_comm h3_diag₂ h3_diag₁, h3_diag₁_mul_h3_diag₂]
       simp only [mul_zero, zero_mul, sub_self, smul_zero, add_zero])⟩
  | Sum.inr (Sum.inr j) =>
    ⟨⟨jordanLmulLinear (j10TraceZeroVec j),
      (jordanLmul_mem_h3zornCubicStabilizer_iff _).mpr (j10TraceZeroVec_trace j)⟩,
     Subtype.ext (j10TraceZeroVec_comm_He66 j)⟩

private lemma j10TraceZeroVec_b_zero_0 : (j10TraceZeroVec 0).b = 0 := by
  simp [j10TraceZeroVec, h3_diag₁, h3_diag₂, h3_diag₃, sub_readback, smul_readback,
    ZornVectorMatrix.smul_zero]

private lemma j10TraceZeroVec_b_zero_1 : (j10TraceZeroVec 1).b = 0 := by
  simp [j10TraceZeroVec, h3_diag₂, h3_diag₃, sub_readback]

private lemma j10TraceZeroVec_b_succ_succ (i : Fin 8) :
    (j10TraceZeroVec i.succ.succ).b = zorn_basis i := rfl

private lemma j10TraceZeroVec_a1_0 : (j10TraceZeroVec 0).α₁ = 2 := by
  simp [j10TraceZeroVec, h3_diag₁, h3_diag₂, h3_diag₃, sub_readback, smul_readback]

private lemma j10TraceZeroVec_a1_1 : (j10TraceZeroVec 1).α₁ = 0 := by
  simp [j10TraceZeroVec, h3_diag₂, h3_diag₃, sub_readback]

private lemma j10TraceZeroVec_a1_succ_succ (i : Fin 8) :
    (j10TraceZeroVec i.succ.succ).α₁ = 0 := rfl

private lemma j10TraceZeroVec_a2_0 : (j10TraceZeroVec 0).α₂ = -1 := by
  simp [j10TraceZeroVec, h3_diag₁, h3_diag₂, h3_diag₃, sub_readback, smul_readback]

private lemma j10TraceZeroVec_a2_1 : (j10TraceZeroVec 1).α₂ = 1 := by
  simp [j10TraceZeroVec, h3_diag₂, h3_diag₃, sub_readback]

private lemma j10TraceZeroVec_a2_succ_succ (i : Fin 8) :
    (j10TraceZeroVec i.succ.succ).α₂ = 0 := rfl

theorem finrank_e66GradeZero_ge : 46 ≤ Module.finrank ℝ e66GradeZero := by
  have hli : LinearIndependent ℝ e66GradeZeroBasisVec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let toEnd : e66GradeZero →ₗ[ℝ] EndH3 :=
      { toFun := fun T => T.1.1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hEnd : (∑ x, c x • (e66GradeZeroBasisVec x).1.1) = 0 := by
      have h := congrArg toEnd hc
      rwa [map_sum, map_zero] at h
    have h1 : (∑ j : Fin 10, c (Sum.inr (Sum.inr j)) • j10TraceZeroVec j) = 0 := by
      have heval := congrArg (fun f : EndH3 => f (1 : H3Zorn ℝ)) hEnd
      have hder_one : ∀ D : H3ZornF4Derivations, D.1 (1 : H3Zorn ℝ) = 0 := by
        intro D
        have hsq := D.2 (1 : H3Zorn ℝ) (1 : H3Zorn ℝ)
        rw [h3_mul_one] at hsq
        have h0 : (0 : H3Zorn ℝ) = D.1 (1 : H3Zorn ℝ) := by
          calc (0 : H3Zorn ℝ) = D.1 (1 : H3Zorn ℝ) - D.1 (1 : H3Zorn ℝ) := (sub_self _).symm
            _ = (D.1 (1 : H3Zorn ℝ) * 1 + 1 * D.1 (1 : H3Zorn ℝ)) - D.1 (1 : H3Zorn ℝ) := by
                rw [← hsq]
            _ = (D.1 (1 : H3Zorn ℝ) + D.1 (1 : H3Zorn ℝ)) - D.1 (1 : H3Zorn ℝ) := by
                rw [h3_mul_one, h3_one_mul]
            _ = D.1 (1 : H3Zorn ℝ) := by abel
        exact h0.symm
      simp only [LinearMap.zero_apply, Fintype.sum_sum_type] at heval
      rw [LinearMap.add_apply, LinearMap.add_apply,
        LinearMap.sum_apply, LinearMap.sum_apply, LinearMap.sum_apply] at heval
      have htri0 : (∑ k : Fin 28, (c (Sum.inl k) • (e66GradeZeroBasisVec (Sum.inl k)).1.1) 1) = 0 :=
        Finset.sum_eq_zero fun k _ => by
          change c (Sum.inl k) •
            ((⟨trialityDerivation k, (f4Basis (trialityIndex k)).property⟩ : H3ZornF4Derivations).1 1) = 0
          rw [hder_one]; exact smul_zero _
      have hps0 : (∑ i : Fin 8, (c (Sum.inr (Sum.inl i)) •
          (e66GradeZeroBasisVec (Sum.inr (Sum.inl i))).1.1) 1) = 0 :=
        Finset.sum_eq_zero fun i _ => by
          change c (Sum.inr (Sum.inl i)) • ((peirceShiftSection (0, zorn_basis i, 0)).1 1) = 0
          rw [hder_one]; exact smul_zero _
      rw [htri0, hps0, zero_add, zero_add] at heval
      have hj : (∑ j : Fin 10, (c (Sum.inr (Sum.inr j)) •
          (e66GradeZeroBasisVec (Sum.inr (Sum.inr j))).1.1) (1 : H3Zorn ℝ)) =
          ∑ j : Fin 10, c (Sum.inr (Sum.inr j)) • j10TraceZeroVec j :=
        Finset.sum_congr rfl fun j _ => by
          change c (Sum.inr (Sum.inr j)) • (j10TraceZeroVec j * 1) = _
          rw [h3_mul_one]
      rw [← hj]
      exact heval
    have hc_inr_inr : ∀ j : Fin 10, c (Sum.inr (Sum.inr j)) = 0 := by
      let bMap : H3Zorn ℝ →ₗ[ℝ] ZornVectorMatrix ℝ :=
        { toFun := H3Zorn.b, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      let a1Map : H3Zorn ℝ →ₗ[ℝ] ℝ :=
        { toFun := H3Zorn.α₁, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      let a2Map : H3Zorn ℝ →ₗ[ℝ] ℝ :=
        { toFun := H3Zorn.α₂, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      have hb := congrArg bMap h1
      have hbi_eq : bMap (∑ j : Fin 10, c (Sum.inr (Sum.inr j)) • j10TraceZeroVec j) =
          ∑ i : Fin 8, c (Sum.inr (Sum.inr i.succ.succ)) • zorn_basis i := by
        rw [map_sum, Fin.sum_univ_succ, Fin.sum_univ_succ]
        have hz0 : bMap (c (Sum.inr (Sum.inr 0)) • j10TraceZeroVec 0) = 0 := by
          rw [map_smul]; change c (Sum.inr (Sum.inr 0)) • (j10TraceZeroVec 0).b = 0
          rw [j10TraceZeroVec_b_zero_0, smul_zero]
        have hz1 : bMap (c (Sum.inr (Sum.inr (Fin.succ 0))) • j10TraceZeroVec (Fin.succ 0)) = 0 := by
          rw [map_smul]; change c (Sum.inr (Sum.inr (Fin.succ 0))) • (j10TraceZeroVec 1).b = 0
          rw [j10TraceZeroVec_b_zero_1, smul_zero]
        rw [hz0, hz1, zero_add, zero_add]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul]
        change c (Sum.inr (Sum.inr i.succ.succ)) • (j10TraceZeroVec i.succ.succ).b = _
        rw [j10TraceZeroVec_b_succ_succ]
      rw [hbi_eq, map_zero] at hb
      have hbi : ∀ i : Fin 8, c (Sum.inr (Sum.inr i.succ.succ)) = 0 :=
        (Fintype.linearIndependent_iff.mp zorn_basis_linearIndependent) _ hb
      have ha1 := congrArg a1Map h1
      have ha1_eq : a1Map (∑ j : Fin 10, c (Sum.inr (Sum.inr j)) • j10TraceZeroVec j) =
          2 * c (Sum.inr (Sum.inr 0)) := by
        rw [map_sum, Fin.sum_univ_succ, Fin.sum_univ_succ]
        have hrest : (∑ i : Fin 8, a1Map (c (Sum.inr (Sum.inr i.succ.succ)) •
            j10TraceZeroVec i.succ.succ)) = 0 :=
          Finset.sum_eq_zero fun i _ => by
            rw [map_smul]
            change c (Sum.inr (Sum.inr i.succ.succ)) * (j10TraceZeroVec i.succ.succ).α₁ = 0
            rw [j10TraceZeroVec_a1_succ_succ, mul_zero]
        rw [hrest, add_zero, map_smul, map_smul]
        change c (Sum.inr (Sum.inr 0)) * (j10TraceZeroVec 0).α₁ +
          c (Sum.inr (Sum.inr 1)) * (j10TraceZeroVec 1).α₁ = _
        rw [j10TraceZeroVec_a1_0, j10TraceZeroVec_a1_1]
        ring
      rw [ha1_eq, map_zero] at ha1
      have hc0 : c (Sum.inr (Sum.inr 0)) = 0 := by linarith
      have ha2 := congrArg a2Map h1
      have ha2_eq : a2Map (∑ j : Fin 10, c (Sum.inr (Sum.inr j)) • j10TraceZeroVec j) =
          -c (Sum.inr (Sum.inr 0)) + c (Sum.inr (Sum.inr 1)) := by
        rw [map_sum, Fin.sum_univ_succ, Fin.sum_univ_succ]
        have hrest : (∑ i : Fin 8, a2Map (c (Sum.inr (Sum.inr i.succ.succ)) •
            j10TraceZeroVec i.succ.succ)) = 0 :=
          Finset.sum_eq_zero fun i _ => by
            rw [map_smul]
            change c (Sum.inr (Sum.inr i.succ.succ)) * (j10TraceZeroVec i.succ.succ).α₂ = 0
            rw [j10TraceZeroVec_a2_succ_succ, mul_zero]
        rw [hrest, add_zero, map_smul, map_smul]
        change c (Sum.inr (Sum.inr 0)) * (j10TraceZeroVec 0).α₂ +
          c (Sum.inr (Sum.inr 1)) * (j10TraceZeroVec 1).α₂ = _
        rw [j10TraceZeroVec_a2_0, j10TraceZeroVec_a2_1]
        ring
      rw [ha2_eq, map_zero] at ha2
      have hc1 : c (Sum.inr (Sum.inr 1)) = 0 := by linarith
      intro j
      fin_cases j
      · exact hc0
      · exact hc1
      · exact hbi 0
      · exact hbi 1
      · exact hbi 2
      · exact hbi 3
      · exact hbi 4
      · exact hbi 5
      · exact hbi 6
      · exact hbi 7
    have hF4 : (∑ k : Fin 28, c (Sum.inl k) •
          (⟨trialityDerivation k, (f4Basis (trialityIndex k)).property⟩ : H3ZornF4Derivations)) +
        (∑ i : Fin 8, c (Sum.inr (Sum.inl i)) • peirceShiftSection (0, zorn_basis i, 0)) = 0 := by
      let toF4End : H3ZornF4Derivations →ₗ[ℝ] EndH3 :=
        { toFun := fun D => D.1
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      apply Subtype.ext
      change (∑ k : Fin 28, c (Sum.inl k) • trialityDerivation k) +
        (∑ i : Fin 8, c (Sum.inr (Sum.inl i)) • (peirceShiftSection (0, zorn_basis i, 0)).1) = 0
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at hEnd
      have hzero : (∑ j : Fin 10, c (Sum.inr (Sum.inr j)) •
          (e66GradeZeroBasisVec (Sum.inr (Sum.inr j))).1.1) = 0 :=
        Finset.sum_eq_zero fun j _ => by rw [hc_inr_inr j, zero_smul]
      rw [hzero, add_zero] at hEnd
      exact hEnd
    have hps_ev := congrArg peirceShiftEv hF4
    rw [map_add, map_sum, map_sum, map_zero] at hps_ev
    have hker0 : (∑ k : Fin 28, peirceShiftEv (c (Sum.inl k) •
        (⟨trialityDerivation k, (f4Basis (trialityIndex k)).property⟩ : H3ZornF4Derivations))) = 0 :=
      Finset.sum_eq_zero fun k _ => by
        rw [map_smul, (e66_trialityDerivation_mem_ker_peirceShiftEv k), smul_zero]
    rw [hker0, zero_add] at hps_ev
    let midProj : ZornTriple →ₗ[ℝ] ZornVectorMatrix ℝ :=
      { toFun := fun p => p.2.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have hps2 : (∑ i : Fin 8, c (Sum.inr (Sum.inl i)) • zorn_basis i) = 0 := by
      have h := congrArg midProj hps_ev
      rw [map_sum, map_zero] at h
      have hsum : (∑ i : Fin 8, midProj (peirceShiftEv (c (Sum.inr (Sum.inl i)) •
          peirceShiftSection (0, zorn_basis i, 0)))) =
          ∑ i : Fin 8, c (Sum.inr (Sum.inl i)) • zorn_basis i :=
        Finset.sum_congr rfl fun i _ => by
          rw [LinearMap.map_smul, map_smul, peirceShiftEv_section]
          rfl
      rwa [hsum] at h
    have hc_inr_inl : ∀ i : Fin 8, c (Sum.inr (Sum.inl i)) = 0 :=
      (Fintype.linearIndependent_iff.mp zorn_basis_linearIndependent) _ hps2
    have htri_sum : (∑ k : Fin 28, c (Sum.inl k) • trialityDerivation k) = 0 := by
      have hps_sum : (∑ i : Fin 8, c (Sum.inr (Sum.inl i)) • peirceShiftSection (0, zorn_basis i, 0)) = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [hc_inr_inl i, zero_smul]
      rw [hps_sum, add_zero] at hF4
      let toEndF4 : H3ZornF4Derivations →ₗ[ℝ] EndH3 :=
        { toFun := fun D => D.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      have h := congrArg toEndF4 hF4
      rw [map_sum, map_zero] at h
      exact h
    have hc_inl : ∀ k : Fin 28, c (Sum.inl k) = 0 :=
      (Fintype.linearIndependent_iff.mp trialityDerivation_linearIndependent) _ htri_sum
    rintro (k | i | j)
    · exact hc_inl k
    · exact hc_inr_inl i
    · exact hc_inr_inr j
  have hle := hli.fintype_card_le_finrank
  simpa using hle

theorem finrank_e66GradeZero : Module.finrank ℝ e66GradeZero = 46 := by
  have hle : Module.finrank ℝ e66GradeZero ≤ 46 := by
    have h := LinearMap.finrank_le_finrank_of_injective e66GradeZeroToSO55ProdR_injective
    rwa [Module.finrank_prod, so55KreinLieSubalgebra_finrank, Module.finrank_self] at h
  exact le_antisymm hle finrank_e66GradeZero_ge

/-- Exact Lie algebra isomorphism `e66GradeZero ≃ₗ⁅ℝ⁆ (so55KreinLieSubalgebra × ℝ)`
identifying `so(5,5)` as the Levi/structure algebra of the `E₆(6)` 3-grading. -/
def e66GradeZeroEquivSO55ProdR :
    e66GradeZero ≃ₗ⁅ℝ⁆ (so55KreinLieSubalgebra × ℝ) :=
  LieEquiv.ofBijective e66GradeZeroToSO55ProdR
    ⟨e66GradeZeroToSO55ProdR_injective,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := e66GradeZeroToSO55ProdR.toLinearMap)
        (by rw [finrank_e66GradeZero, Module.finrank_prod, so55KreinLieSubalgebra_finrank,
          Module.finrank_self])).mp e66GradeZeroToSO55ProdR_injective⟩

theorem e66_three_grading_eigenspaces_independent :
    Disjoint e66GradeZero.toSubmodule e66GradePlus1 ∧
    Disjoint (e66GradeZero.toSubmodule ⊔ e66GradePlus1) e66GradeMinus1 := by
  constructor
  · rw [Submodule.disjoint_def]
    intro T hT0 hTp
    change T ∈ e66GradeZero at hT0
    rw [mem_e66GradeZero_iff] at hT0
    rw [mem_e66GradePlus1_iff] at hTp
    rw [hT0] at hTp
    exact hTp.symm
  · rw [Submodule.disjoint_def]
    intro T hT0p hTm
    rw [Submodule.mem_sup] at hT0p
    rcases hT0p with ⟨T₀, hT₀, T₁, hT₁, rfl⟩
    change T₀ ∈ e66GradeZero at hT₀
    rw [mem_e66GradeZero_iff] at hT₀
    rw [mem_e66GradePlus1_iff] at hT₁
    rw [mem_e66GradeMinus1_iff] at hTm
    rw [lie_add, hT₀, hT₁, zero_add] at hTm
    have h2 : (2 : ℝ) • T₁ = -T₀ := by
      apply eq_neg_of_add_eq_zero_left
      calc (2 : ℝ) • T₁ + T₀ = T₁ + (T₀ + T₁) := by module
        _ = -(T₀ + T₁) + (T₀ + T₁) := by rw [← hTm]
        _ = 0 := neg_add_cancel _
    have h_lie : ⁅H_e66, (2 : ℝ) • T₁⁆ = (2 : ℝ) • T₁ := by
      rw [lie_smul, hT₁]
    conv_lhs at h_lie => rw [h2]
    rw [lie_neg, hT₀, neg_zero] at h_lie
    have hT1_zero : T₁ = 0 := by
      have h' := congrArg (fun x : h3zornCubicStabilizer => (1 / 2 : ℝ) • x) h_lie.symm
      simpa [smul_smul] using h'
    rw [hT1_zero, add_zero] at hTm ⊢
    exact neg_eq_zero.mp hTm.symm

theorem e66_three_grading_finranks :
    Module.finrank ℝ e66GradeMinus1 = 16 ∧
    Module.finrank ℝ e66GradeZero = 46 ∧
    Module.finrank ℝ e66GradePlus1 = 16 ∧
    Module.finrank ℝ h3zornCubicStabilizer = 78 := by
  have h1 := e66_three_grading_eigenspaces_independent.1
  have h2 := e66_three_grading_eigenspaces_independent.2
  have hsup1 : Module.finrank ℝ ↥(e66GradeZero.toSubmodule ⊔ e66GradePlus1) =
      Module.finrank ℝ e66GradeZero + Module.finrank ℝ e66GradePlus1 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq e66GradeZero.toSubmodule e66GradePlus1
    rw [h1.eq_bot, finrank_bot, add_zero] at h
    exact h
  have hsup2 : Module.finrank ℝ ↥((e66GradeZero.toSubmodule ⊔ e66GradePlus1) ⊔ e66GradeMinus1) =
      Module.finrank ℝ ↥(e66GradeZero.toSubmodule ⊔ e66GradePlus1) +
        Module.finrank ℝ e66GradeMinus1 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq
      (e66GradeZero.toSubmodule ⊔ e66GradePlus1) e66GradeMinus1
    rw [h2.eq_bot, finrank_bot, add_zero] at h
    exact h
  have hle78 : Module.finrank ℝ e66GradeMinus1 + Module.finrank ℝ e66GradeZero +
      Module.finrank ℝ e66GradePlus1 ≤ 78 := by
    have hle := Submodule.finrank_le
      ((e66GradeZero.toSubmodule ⊔ e66GradePlus1) ⊔ e66GradeMinus1)
    rw [finrank_h3zornCubicStabilizer] at hle
    rw [hsup2, hsup1] at hle
    linarith
  obtain ⟨hm, hz, hp⟩ := scalar_split_sum_78 finrank_e66GradeMinus1_ge finrank_e66GradeZero_ge
    finrank_e66GradePlus1_ge hle78
  exact ⟨hm, hz, hp, finrank_h3zornCubicStabilizer⟩

theorem e66_three_grading_sup_eq_top :
    (e66GradeZero.toSubmodule ⊔ e66GradePlus1) ⊔ e66GradeMinus1 = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq e66GradeZero.toSubmodule e66GradePlus1
  rw [e66_three_grading_eigenspaces_independent.1.eq_bot, finrank_bot, add_zero] at h1
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq
    (e66GradeZero.toSubmodule ⊔ e66GradePlus1) e66GradeMinus1
  rw [e66_three_grading_eigenspaces_independent.2.eq_bot, finrank_bot, add_zero] at h2
  have hz : Module.finrank ℝ ↥e66GradeZero.toSubmodule = 46 := e66_three_grading_finranks.2.1
  rw [h2, h1, hz, e66_three_grading_finranks.2.2.1,
    e66_three_grading_finranks.1, finrank_h3zornCubicStabilizer]

theorem e66_bracket_plus1_plus1 {X Y : h3zornCubicStabilizer}
    (hX : X ∈ e66GradePlus1) (hY : Y ∈ e66GradePlus1) :
    ⁅X, Y⁆ = 0 := by
  have hmem : ⁅X, Y⁆ ∈
      (e66GradeZero.toSubmodule ⊔ e66GradePlus1) ⊔ e66GradeMinus1 := by
    rw [e66_three_grading_sup_eq_top]; trivial
  rw [Submodule.mem_sup] at hmem
  rcases hmem with ⟨Z01, hZ01, Zm, hZm, hEq⟩
  rw [Submodule.mem_sup] at hZ01
  rcases hZ01 with ⟨Z0, hZ0, Zp, hZp, rfl⟩
  change Z0 ∈ e66GradeZero.toSubmodule at hZ0
  have hX_lie : ⁅H_e66, X⁆ = X := (mem_e66GradePlus1_iff X).mp hX
  have hY_lie : ⁅H_e66, Y⁆ = Y := (mem_e66GradePlus1_iff Y).mp hY
  have hZ0_lie : ⁅H_e66, Z0⁆ = 0 := (mem_e66GradeZero_iff Z0).mp hZ0
  have hZp_lie : ⁅H_e66, Zp⁆ = Zp := (mem_e66GradePlus1_iff Zp).mp hZp
  have hZm_lie : ⁅H_e66, Zm⁆ = -Zm := (mem_e66GradeMinus1_iff Zm).mp hZm
  have had : ⁅H_e66, ⁅X, Y⁆⁆ = (2 : ℝ) • ⁅X, Y⁆ := by
    rw [leibniz_lie, hX_lie, hY_lie, two_smul]
  have had2 : ⁅H_e66, Z0 + Zp + Zm⁆ = Zp - Zm := by
    rw [lie_add, lie_add, hZ0_lie, hZp_lie, hZm_lie, zero_add, sub_eq_add_neg]
  rw [← hEq, had2] at had
  have h3m_add : (2 : ℝ) • Z0 + Zp + (3 : ℝ) • Zm = 0 := by
    have h0 : Zp - Zm - (2 : ℝ) • (Z0 + Zp + Zm) = 0 := sub_eq_zero.mpr had
    have h0' : -((2 : ℝ) • Z0 + Zp + (3 : ℝ) • Zm) = 0 := by
      calc -((2 : ℝ) • Z0 + Zp + (3 : ℝ) • Zm) = Zp - Zm - (2 : ℝ) • (Z0 + Zp + Zm) := by module
        _ = 0 := h0
    exact neg_eq_zero.mp h0'
  have hdisj := e66_three_grading_eigenspaces_independent
  have hZm_eq : (3 : ℝ) • Zm = -((2 : ℝ) • Z0 + Zp) := eq_neg_of_add_eq_zero_right h3m_add
  have hZm_in_01 : (3 : ℝ) • Zm ∈ e66GradeZero.toSubmodule ⊔ e66GradePlus1 := by
    rw [hZm_eq]
    exact Submodule.neg_mem _ (Submodule.add_mem _
      (Submodule.mem_sup_left (Submodule.smul_mem e66GradeZero.toSubmodule (2 : ℝ) hZ0))
      (Submodule.mem_sup_right hZp))
  have hZm_in_m : (3 : ℝ) • Zm ∈ e66GradeMinus1 := Submodule.smul_mem _ _ hZm
  have h3Zm0 : (3 : ℝ) • Zm = 0 := (Submodule.disjoint_def.mp hdisj.2) _ hZm_in_01 hZm_in_m
  have hZm0 : Zm = 0 := (smul_eq_zero.mp h3Zm0).resolve_left (by norm_num)
  rw [hZm0, smul_zero, add_zero] at h3m_add
  have hZp_eq : Zp = -((2 : ℝ) • Z0) := eq_neg_of_add_eq_zero_right h3m_add
  have hZp_in_0 : Zp ∈ e66GradeZero.toSubmodule := by
    rw [hZp_eq]; exact Submodule.neg_mem _ (Submodule.smul_mem _ _ hZ0)
  have hZp0 : Zp = 0 := (Submodule.disjoint_def.mp hdisj.1) _ hZp_in_0 hZp
  rw [hZp0, add_zero] at h3m_add
  have hZ00 : Z0 = 0 := (smul_eq_zero.mp h3m_add).resolve_left (by norm_num)
  rw [← hEq, hZ00, hZp0, hZm0, add_zero, add_zero]

theorem e66_bracket_minus1_minus1 {X Y : h3zornCubicStabilizer}
    (hX : X ∈ e66GradeMinus1) (hY : Y ∈ e66GradeMinus1) :
    ⁅X, Y⁆ = 0 := by
  have hmem : ⁅X, Y⁆ ∈
      (e66GradeZero.toSubmodule ⊔ e66GradePlus1) ⊔ e66GradeMinus1 := by
    rw [e66_three_grading_sup_eq_top]; trivial
  rw [Submodule.mem_sup] at hmem
  rcases hmem with ⟨Z01, hZ01, Zm, hZm, hEq⟩
  rw [Submodule.mem_sup] at hZ01
  rcases hZ01 with ⟨Z0, hZ0, Zp, hZp, rfl⟩
  change Z0 ∈ e66GradeZero.toSubmodule at hZ0
  have hX_lie : ⁅H_e66, X⁆ = -X := (mem_e66GradeMinus1_iff X).mp hX
  have hY_lie : ⁅H_e66, Y⁆ = -Y := (mem_e66GradeMinus1_iff Y).mp hY
  have hZ0_lie : ⁅H_e66, Z0⁆ = 0 := (mem_e66GradeZero_iff Z0).mp hZ0
  have hZp_lie : ⁅H_e66, Zp⁆ = Zp := (mem_e66GradePlus1_iff Zp).mp hZp
  have hZm_lie : ⁅H_e66, Zm⁆ = -Zm := (mem_e66GradeMinus1_iff Zm).mp hZm
  have had : ⁅H_e66, ⁅X, Y⁆⁆ = (-2 : ℝ) • ⁅X, Y⁆ := by
    rw [leibniz_lie, hX_lie, hY_lie, neg_lie, lie_neg]
    module
  have had2 : ⁅H_e66, Z0 + Zp + Zm⁆ = Zp - Zm := by
    rw [lie_add, lie_add, hZ0_lie, hZp_lie, hZm_lie, zero_add, sub_eq_add_neg]
  rw [← hEq, had2] at had
  have hsum : (2 : ℝ) • Z0 + (3 : ℝ) • Zp + Zm = 0 := by
    have h0 : Zp - Zm - (-2 : ℝ) • (Z0 + Zp + Zm) = 0 := sub_eq_zero.mpr had
    calc (2 : ℝ) • Z0 + (3 : ℝ) • Zp + Zm = Zp - Zm - (-2 : ℝ) • (Z0 + Zp + Zm) := by module
      _ = 0 := h0
  have hdisj := e66_three_grading_eigenspaces_independent
  have hZm_eq : Zm = -((2 : ℝ) • Z0 + (3 : ℝ) • Zp) := eq_neg_of_add_eq_zero_right hsum
  have hZm_in_01 : Zm ∈ e66GradeZero.toSubmodule ⊔ e66GradePlus1 := by
    rw [hZm_eq]
    exact Submodule.neg_mem _ (Submodule.add_mem _
      (Submodule.mem_sup_left (Submodule.smul_mem _ _ hZ0))
      (Submodule.mem_sup_right (Submodule.smul_mem _ _ hZp)))
  have hZm0 : Zm = 0 := (Submodule.disjoint_def.mp hdisj.2) _ hZm_in_01 hZm
  rw [hZm0, add_zero] at hsum
  have h3Zp_eq : (3 : ℝ) • Zp = -((2 : ℝ) • Z0) := eq_neg_of_add_eq_zero_right hsum
  have hZp_in_0 : (3 : ℝ) • Zp ∈ e66GradeZero.toSubmodule := by
    rw [h3Zp_eq]; exact Submodule.neg_mem _ (Submodule.smul_mem _ _ hZ0)
  have h3Zp0 : (3 : ℝ) • Zp = 0 :=
    (Submodule.disjoint_def.mp hdisj.1) _ hZp_in_0 (Submodule.smul_mem _ _ hZp)
  have hZp0 : Zp = 0 := (smul_eq_zero.mp h3Zp0).resolve_left (by norm_num)
  rw [hZp0, smul_zero, add_zero] at hsum
  have hZ00 : Z0 = 0 := (smul_eq_zero.mp hsum).resolve_left (by norm_num)
  rw [← hEq, hZ00, hZp0, hZm0, add_zero, add_zero]

private def so55InProdR : so55KreinLieSubalgebra →ₗ⁅ℝ⁆ (so55KreinLieSubalgebra × ℝ) where
  toFun A := (A, 0)
  map_add' _ _ := by
    apply Prod.ext
    · rfl
    · change (0 : ℝ) = (0 : ℝ) + (0 : ℝ); ring
  map_smul' r A := by
    apply Prod.ext
    · rfl
    · change (0 : ℝ) = (RingHom.id ℝ r) • (0 : ℝ)
      simp
  map_lie' {A B} := by
    apply Prod.ext
    · rfl
    · change (0 : ℝ) = ⁅(0 : ℝ), (0 : ℝ)⁆
      rw [LieRing.of_associative_ring_bracket, sub_self]

/-- Injective Lie algebra embedding `so(5,5) →ₗ⁅ℝ⁆ e₆(6)` (`so55KreinLieSubalgebra →ₗ⁅ℝ⁆ h3zornCubicStabilizer`)
exhibiting `so(5,5)` as the Levi factor of the 3-grading. -/
def so55InE66 : so55KreinLieSubalgebra →ₗ⁅ℝ⁆ h3zornCubicStabilizer :=
  e66GradeZero.incl.comp
    (e66GradeZeroEquivSO55ProdR.symm.toLieHom.comp so55InProdR)

theorem so55InE66_injective : Function.Injective so55InE66 := by
  intro A B h
  have h1 := Subtype.val_injective h
  have h2 := e66GradeZeroEquivSO55ProdR.symm.injective h1
  change (A, (0 : ℝ)) = (B, (0 : ℝ)) at h2
  exact congrArg Prod.fst h2

/-! ## Section 3: Cubic Form Bridge & `E₆(6) → E₇(7) → E₈(8)` Typed Interfaces and Bounds -/

/-- Canonical embedding of the 3D diagonal Jordan algebra `DiagonalH3Zorn ℝ` into `H3Zorn ℝ`. -/
def diagonalH3ZornEmbed (d : DiagonalH3Zorn ℝ) : H3Zorn ℝ :=
  d.d1 • h3_diag₁ + d.d2 • h3_diag₂ + d.d3 • h3_diag₃

theorem diagonalH3Zorn_normTrilin_eq_detCubic (d : DiagonalH3Zorn ℝ) :
    h3zornNormTrilin (diagonalH3ZornEmbed d) (diagonalH3ZornEmbed d) (diagonalH3ZornEmbed d) =
      d.detCubic := by
  have hd : diagonalH3ZornEmbed d =
      { α₁ := d.d1, α₂ := d.d2, α₃ := d.d3, a := 0, b := 0, c := 0 } := by
    apply ext_h3 <;> simp [diagonalH3ZornEmbed, h3_diag₁, h3_diag₂, h3_diag₃,
      add_readback, smul_readback, ZornVectorMatrix.add_zero, ZornVectorMatrix.smul_zero]
  rw [hd, h3zornNormTrilin_apply]
  have hadd0 : ZornVectorMatrix.add (0 : ZornVectorMatrix ℝ) 0 = 0 := by
    apply ZornVectorMatrix.ext <;> simp [ZornVectorMatrix.add, ZornVectorMatrix.zero]
  have hsub0 : ZornVectorMatrix.sub (0 : ZornVectorMatrix ℝ) 0 = 0 := by
    apply ZornVectorMatrix.ext <;> simp [ZornVectorMatrix.sub, ZornVectorMatrix.add,
      ZornVectorMatrix.neg, ZornVectorMatrix.zero]
  have hsmul0 (r : ℝ) : ZornVectorMatrix.smul r (0 : ZornVectorMatrix ℝ) = 0 := by
    apply ZornVectorMatrix.ext <;> simp [ZornVectorMatrix.smul, ZornVectorMatrix.zero]
  have hconj0 : ZornVectorMatrix.conj (0 : ZornVectorMatrix ℝ) = 0 := by
    apply ZornVectorMatrix.ext <;> simp [ZornVectorMatrix.conj, ZornVectorMatrix.zero]
  have hmul0 (x : ZornVectorMatrix ℝ) : ZornVectorMatrix.mul (0 : ZornVectorMatrix ℝ) x = 0 := by
    apply ZornVectorMatrix.ext <;> simp [ZornVectorMatrix.mul, ZornVec3.dot, ZornVec3.cross,
      ZornVectorMatrix.zero]
  have hnorm0 : ZornVectorMatrix.norm (0 : ZornVectorMatrix ℝ) = 0 := by
    simp [ZornVectorMatrix.norm, ZornVec3.dot, ZornVectorMatrix.zero]
  have htr0 : ZornVectorMatrix.trace (0 : ZornVectorMatrix ℝ) = 0 := by
    simp [ZornVectorMatrix.trace, ZornVectorMatrix.zero]
  simp only [DiagonalH3Zorn.detCubic, traceBilin, H3Zorn.crossProduct, adjointQuad,
    add_readback, sub_readback, hadd0, hsub0, hsmul0, hconj0, hmul0, hnorm0, htr0]
  ring

/-- Exact `E₆(6)` 3-grading summary and `E₆(6) → E₇(7) → E₈(8)` ladder interfaces & bounds. -/
structure ExceptionalLadderBounds where
  e6_dim : ℕ
  e6_grade_neg1_dim : ℕ
  e6_grade_zero_dim : ℕ
  e6_grade_pos1_dim : ℕ
  e6_levi_so55_dim : ℕ
  e6_cartan_rank : ℕ
  e7_dim : ℕ
  e7_cartan_rank : ℕ
  e7_cartan_sig : ℤ
  e8_dim : ℕ
  e8_cartan_rank : ℕ
  e8_cartan_sig : ℤ
  e6_sum : e6_grade_neg1_dim + e6_grade_zero_dim + e6_grade_pos1_dim = e6_dim
  e6_levi_sum : e6_levi_so55_dim + 1 = e6_grade_zero_dim
  ladder_strict : e6_dim < e7_dim ∧ e7_dim < e8_dim

instance : Inhabited ExceptionalLadderBounds :=
  ⟨{ e6_dim := 78
     e6_grade_neg1_dim := 16
     e6_grade_zero_dim := 46
     e6_grade_pos1_dim := 16
     e6_levi_so55_dim := 45
     e6_cartan_rank := 6
     e7_dim := 133
     e7_cartan_rank := 7
     e7_cartan_sig := 7
     e8_dim := 248
     e8_cartan_rank := 8
     e8_cartan_sig := 8
     e6_sum := rfl
     e6_levi_sum := rfl
     ladder_strict := by decide }⟩

/-- Canonical certified `ExceptionalLadderBounds` witness backed by `H3Zorn`, `H3ZornTKKLie`,
and `FreudenthalTKK5E8`. -/
def canonicalExceptionalLadderBounds : ExceptionalLadderBounds where
  e6_dim := Module.finrank ℝ h3zornCubicStabilizer
  e6_grade_neg1_dim := Module.finrank ℝ e66GradeMinus1
  e6_grade_zero_dim := Module.finrank ℝ e66GradeZero
  e6_grade_pos1_dim := Module.finrank ℝ e66GradePlus1
  e6_levi_so55_dim := Module.finrank ℝ so55KreinLieSubalgebra
  e6_cartan_rank := Module.finrank ℝ h3zornCartan
  e7_dim := Module.finrank ℝ H3ZornTKKLie
  e7_cartan_rank := Module.finrank ℝ h3zornE7Cartan
  e7_cartan_sig := (Module.finrank ℝ e7Noncompact : ℤ) - (Module.finrank ℝ e7Compact : ℤ)
  e8_dim := Module.finrank ℝ FreudenthalTKK5E8
  e8_cartan_rank := Module.finrank ℝ tkk5E8Cartan
  e8_cartan_sig := (Module.finrank ℝ tkk5E8CartanNoncompact : ℤ) -
    (Module.finrank ℝ tkk5E8CartanCompact : ℤ)
  e6_sum := by
    rw [e66_three_grading_finranks.1, e66_three_grading_finranks.2.1,
      e66_three_grading_finranks.2.2.1, finrank_h3zornCubicStabilizer]
  e6_levi_sum := by
    rw [so55KreinLieSubalgebra_finrank, finrank_e66GradeZero]
  ladder_strict := by
    rw [finrank_h3zornCubicStabilizer, finrank_H3ZornTKKLie, finrank_freudenthalTKK5E8]
    decide

theorem canonicalExceptionalLadder_summary :
    (Module.finrank ℝ h3zornCubicStabilizer = 78) ∧
    (Module.finrank ℝ h3zornCartan = 6) ∧
    (Module.finrank ℝ H3ZornTKKLie = 133) ∧
    (Module.finrank ℝ h3zornE7Cartan = 7) ∧
    ((Module.finrank ℝ e7Noncompact : ℤ) - (Module.finrank ℝ e7Compact : ℤ) = 7) ∧
    (Module.finrank ℝ FreudenthalTKK5E8 = 248) ∧
    (Module.finrank ℝ tkk5E8Cartan = 8) ∧
    ((Module.finrank ℝ tkk5E8CartanNoncompact : ℤ) -
      (Module.finrank ℝ tkk5E8CartanCompact : ℤ) = 8) ∧
    (Function.Injective h3zornCubicStabilizerToTKK) ∧
    (Function.Injective (zeroE7Hom : H3ZornTKKLie →ₗ⁅ℝ⁆ FreudenthalTKK5E8)) :=
  ⟨finrank_h3zornCubicStabilizer,
   finrank_h3zornCartan,
   finrank_H3ZornTKKLie,
   finrank_h3zornE7Cartan,
   by rw [finrank_e7Noncompact, finrank_e7Compact]; decide,
   finrank_freudenthalTKK5E8,
   finrank_tkk5E8Cartan,
   by rw [finrank_tkk5E8CartanNoncompact, finrank_tkk5E8CartanCompact]; decide,
   h3zornCubicStabilizerToTKK_injective,
   zeroE7Hom_injective⟩

private def e0Cl : Cl55 := ι55 (e_pos 0)
private def f0Cl : Cl55 := ι55 (f_neg 0)

/-- Explicit non-commutativity witness for `Cl55` inside the `E₆(6)` spinor module. -/
theorem cl55_noncomm_witness : e0Cl * f0Cl ≠ f0Cl * e0Cl := by
  intro h
  have hanti : e0Cl * f0Cl + f0Cl * e0Cl = 0 := orthogonal_anticomm 0 0
  rw [← h] at hanti
  have h2 : (2 : ℝ) • (e0Cl * f0Cl) = 0 := by
    rw [two_smul]; exact hanti
  have hz : e0Cl * f0Cl = 0 :=
    (smul_eq_zero.mp h2).resolve_left two_ne_zero
  have h1 : (1 : Cl55) = 0 := by
    calc (1 : Cl55) = (e0Cl * e0Cl) * (-(f0Cl * f0Cl)) := by
          change (1 : Cl55) = (ι55 (e_pos 0) * ι55 (e_pos 0)) * (-(ι55 (f_neg 0) * ι55 (f_neg 0)))
          rw [e_pos_mul_self 0, f_neg_mul_self 0]; simp
      _ = -(e0Cl * (e0Cl * f0Cl) * f0Cl) := by noncomm_ring
      _ = 0 := by rw [hz]; simp
  have hne : (1 : Cl55) ≠ 0 := by
    intro hc
    have h0 := congrArg (fun x : Cl55 => cl55OnPeirceSpinor x) hc
    rw [_root_.map_one, map_zero] at h0
    let z0 : Jhalf_e1 := ⟨embedJ12 ZornVectorMatrix.one,
      (mem_Jhalf_e1_coords_iff _).mpr ⟨rfl, rfl, rfl, rfl⟩⟩
    have hv := congrArg (fun f : Module.End ℝ (Jhalf_e1 × Jhalf_e1) => (f (z0, z0)).1) h0
    have hne_z : z0 ≠ 0 := by
      intro hzc
      have ha := congrArg (fun z : Jhalf_e1 => z.1.a.a) hzc
      simp [z0, embedJ12, ZornVectorMatrix.one] at ha
    exact hne_z hv
  exact hne h1

/-- Explicit T16 non-commutativity witnesses across `e₆(6)`, `e₇(7)`, `e₈(8)`, and `Cl55` Peirce spinors. -/
theorem noncommutativity_witnesses_e6_e7_e8 :
    (⁅H_e66, e66PlusLift ⟨embedJ12 ZornVectorMatrix.one,
      (mem_Jhalf_e1_coords_iff _).mpr ⟨rfl, rfl, rfl, rfl⟩⟩⁆ ≠ 0) ∧
    (⁅h3zornTKKGradeOp, posInj (1 : H3Zorn ℝ)⁆ ≠ 0) ∧
    (ι55 (e_pos 0) * ι55 (f_neg 0) ≠ ι55 (f_neg 0) * ι55 (e_pos 0)) := by
  refine ⟨?_, ?_, cl55_noncomm_witness⟩
  · have hm : e66PlusLift ⟨embedJ12 ZornVectorMatrix.one,
        (mem_Jhalf_e1_coords_iff _).mpr ⟨rfl, rfl, rfl, rfl⟩⟩ ∈ e66GradePlus1 :=
      e66PlusLift_mem _
    rw [mem_e66GradePlus1_iff] at hm
    rw [hm]
    intro h0
    have hne : (⟨embedJ12 ZornVectorMatrix.one,
        (mem_Jhalf_e1_coords_iff _).mpr ⟨rfl, rfl, rfl, rfl⟩⟩ : Jhalf_e1) ≠ 0 := by
      intro hc
      have ha := congrArg (fun z : Jhalf_e1 => z.1.a.a) hc
      simp [embedJ12, ZornVectorMatrix.one] at ha
    exact hne (e66PlusLift_injective (by rw [h0, map_zero]))
  · have h := h3zornTKKGradeOp_bracket_pos (1 : H3Zorn ℝ)
    rw [h]
    intro hc
    have hc' := congrArg (fun x : H3ZornTKKLie => x.pos) hc
    simp only [posInj, one_readback] at hc'
    have hα := congrArg H3Zorn.α₁ hc'
    change -(1 : ℝ) = 0 at hα
    exact one_ne_zero (neg_eq_zero.mp hα)

end InfoGeometry.Exceptional.E66ThreeGradingSO55Bridge

