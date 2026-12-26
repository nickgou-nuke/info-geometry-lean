/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.SouriauOneillGaussCodazziRicciBridge
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Warped Heisenberg–Solvable O'Neill Gauss–Codazzi–Ricci Example

Concrete 4D left-invariant Lie-algebra model `WarpedHeisenbergLie` on `Fin 4 → ℝ`
with `[e₀, e₁] = e₂`, `[e₀, e₃] = e₃`, `[e₁, e₃] = [e₂, e₃] = 0`, rank-2 orthogonal
projector `P = diag(1, 1, 0, 0)`, Euclidean metric, and Koszul Levi-Civita connection `D`.

Unlike `OneillHeisenbergExample` (`A ≠ 0`, `T = 0`) and `SolvableFiberLie` (`A = 0`, `T ≠ 0`),
this model simultaneously satisfies `A e₀ e₁ ≠ 0` (nonzero factor-3 horizontal Gauss defect)
and `T e₃ e₃ ≠ 0` (non-vanishing vertical shape operator, `T_symm`, `T_skew`, vertical Gauss,
and nonzero Codazzi and Ricci pairings).
-/

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Physics.WarpedOneillGaussCodazziRicciExample
open InfoGeometry.Canonical.CoarseGrainedOrbitFibration
open InfoGeometry.Canonical.OneillMetricReduction
open InfoGeometry.Canonical.OneillPeirceCurvature
open InfoGeometry.Canonical.SouriauOneillGaussCodazziRicciBridge

/-- 4D Lie-algebra carrier on `Fin 4 → ℝ` with `[e₀, e₁] = e₂`, `[e₀, e₃] = e₃`,
and all other basic brackets vanishing. -/
@[ext]
structure WarpedHeisenbergLie where
  coords : Fin 4 → ℝ

namespace WarpedHeisenbergLie

instance : Inhabited WarpedHeisenbergLie := ⟨⟨0⟩⟩

instance : AddCommGroup WarpedHeisenbergLie where
  add x y := ⟨x.coords + y.coords⟩
  zero := ⟨0⟩
  neg x := ⟨-x.coords⟩
  sub x y := ⟨x.coords - y.coords⟩
  nsmul n x := ⟨fun i => (n : ℝ) * x.coords i⟩
  zsmul n x := ⟨fun i => (n : ℝ) * x.coords i⟩
  add_assoc x y z := by ext i; exact add_assoc _ _ _
  zero_add x := by ext i; exact zero_add _
  add_zero x := by ext i; exact add_zero _
  nsmul_zero x := by ext i; change ((0 : ℕ) : ℝ) * x.coords i = 0; simp
  nsmul_succ n x := by
    ext i
    change ((n + 1 : ℕ) : ℝ) * x.coords i = (n : ℝ) * x.coords i + x.coords i
    push_cast
    ring
  zsmul_zero' x := by ext i; change ((0 : ℤ) : ℝ) * x.coords i = 0; simp
  zsmul_succ' n x := by
    ext i
    change ((Int.ofNat n.succ : ℤ) : ℝ) * x.coords i = ((n : ℤ) : ℝ) * x.coords i + x.coords i
    rw [Int.ofNat_eq_natCast]
    push_cast
    ring
  zsmul_neg' n x := by
    ext i
    change ((Int.negSucc n : ℤ) : ℝ) * x.coords i = -(((n.succ : ℤ) : ℝ) * x.coords i)
    push_cast
    ring
  sub_eq_add_neg x y := by ext i; exact sub_eq_add_neg _ _
  neg_add_cancel x := by ext i; exact neg_add_cancel _
  add_comm x y := by ext i; exact add_comm _ _

instance : Module ℝ WarpedHeisenbergLie where
  smul r x := ⟨fun i => r * x.coords i⟩
  one_smul x := by ext i; exact one_mul _
  mul_smul r s x := by ext i; exact mul_assoc _ _ _
  smul_zero r := by ext i; exact mul_zero _
  smul_add r x y := by ext i; exact mul_add _ _ _
  add_smul r s x := by ext i; exact add_mul _ _ _
  zero_smul x := by ext i; exact zero_mul _

@[simp] theorem add_coords (x y : WarpedHeisenbergLie) (i : Fin 4) :
    (x + y).coords i = x.coords i + y.coords i := rfl
@[simp] theorem zero_coords (i : Fin 4) : (0 : WarpedHeisenbergLie).coords i = 0 := rfl
@[simp] theorem neg_coords (x : WarpedHeisenbergLie) (i : Fin 4) :
    (-x).coords i = -x.coords i := rfl
@[simp] theorem sub_coords (x y : WarpedHeisenbergLie) (i : Fin 4) :
    (x - y).coords i = x.coords i - y.coords i := rfl
@[simp] theorem smul_coords (r : ℝ) (x : WarpedHeisenbergLie) (i : Fin 4) :
    (r • x).coords i = r * x.coords i := rfl

instance : LieRing WarpedHeisenbergLie where
  bracket x y := ⟨![0, 0,
    x.coords 0 * y.coords 1 - y.coords 0 * x.coords 1,
    x.coords 0 * y.coords 3 - y.coords 0 * x.coords 3]⟩
  add_lie x y z := by
    ext i
    fin_cases i <;> simp <;> ring
  lie_add x y z := by
    ext i
    fin_cases i <;> simp <;> ring
  lie_self x := by
    ext i
    fin_cases i; all_goals simp
  leibniz_lie x y z := by
    ext i
    fin_cases i <;> simp <;> ring

@[simp] theorem bracket_coords (x y : WarpedHeisenbergLie) (i : Fin 4) :
    ⁅x, y⁆.coords i = (![0, 0,
      x.coords 0 * y.coords 1 - y.coords 0 * x.coords 1,
      x.coords 0 * y.coords 3 - y.coords 0 * x.coords 3] : Fin 4 → ℝ) i := rfl

instance : LieAlgebra ℝ WarpedHeisenbergLie where
  lie_smul r x y := by
    ext i
    fin_cases i <;> simp <;> ring

def e0 : WarpedHeisenbergLie := ⟨![1, 0, 0, 0]⟩
def e1 : WarpedHeisenbergLie := ⟨![0, 1, 0, 0]⟩
def e2 : WarpedHeisenbergLie := ⟨![0, 0, 1, 0]⟩
def e3 : WarpedHeisenbergLie := ⟨![0, 0, 0, 1]⟩

@[simp] theorem e0_coords (i : Fin 4) : e0.coords i = (![1, 0, 0, 0] : Fin 4 → ℝ) i := rfl
@[simp] theorem e1_coords (i : Fin 4) : e1.coords i = (![0, 1, 0, 0] : Fin 4 → ℝ) i := rfl
@[simp] theorem e2_coords (i : Fin 4) : e2.coords i = (![0, 0, 1, 0] : Fin 4 → ℝ) i := rfl
@[simp] theorem e3_coords (i : Fin 4) : e3.coords i = (![0, 0, 0, 1] : Fin 4 → ℝ) i := rfl

theorem bracket_relations :
    ⁅e0, e1⁆ = e2 ∧ ⁅e0, e3⁆ = e3 ∧ ⁅e1, e3⁆ = 0 ∧ ⁅e2, e3⁆ = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;> simp

end WarpedHeisenbergLie

/-- Euclidean inner product bilinear form on `WarpedHeisenbergLie`. -/
def warpedBilin : LinearMap.BilinForm ℝ WarpedHeisenbergLie where
  toFun x :=
    { toFun := fun y => ∑ i : Fin 4, x.coords i * y.coords i
      map_add' := fun y z => by
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        show x.coords i * (y.coords i + z.coords i) =
          x.coords i * y.coords i + x.coords i * z.coords i
        exact mul_add _ _ _
      map_smul' := fun r y => by
        simp only [smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        show x.coords i * (r * y.coords i) = r * (x.coords i * y.coords i)
        exact mul_left_comm _ _ _ }
  map_add' x y := by
    ext z
    simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    show (x.coords i + y.coords i) * z.coords i =
      x.coords i * z.coords i + y.coords i * z.coords i
    exact add_mul _ _ _
  map_smul' r x := by
    ext z
    simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul,
      Finset.mul_sum, RingHom.id_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    show (r * x.coords i) * z.coords i = r * (x.coords i * z.coords i)
    exact mul_assoc _ _ _

/-- Rank-2 orthogonal coarse-graining projector `P = diag(1, 1, 0, 0)` on `WarpedHeisenbergLie`. -/
def warpedCoarseGraining : OrthogonalCoarseGraining warpedBilin where
  P :=
    { toFun := fun x => ⟨![x.coords 0, x.coords 1, 0, 0]⟩
      map_add' := fun x y => by
        ext i
        fin_cases i <;> simp
      map_smul' := fun r x => by
        ext i
        fin_cases i <;> simp }
  idempotent x := by
    ext i
    fin_cases i <;> rfl
  selfAdjoint x y := by
    show ∑ i : Fin 4, (![x.coords 0, x.coords 1, 0, 0] : Fin 4 → ℝ) i * y.coords i =
      ∑ i : Fin 4, x.coords i * (![y.coords 0, y.coords 1, 0, 0] : Fin 4 → ℝ) i
    simp [Fin.sum_univ_four]

/-- Koszul Levi-Civita connection `D` for the Euclidean metric on `WarpedHeisenbergLie`:
`2⟨D_x y, z⟩ = ⟨[x, y], z⟩ - ⟨[y, z], x⟩ + ⟨[z, x], y⟩`. -/
def warpedConnection :
    WarpedHeisenbergLie →ₗ[ℝ] WarpedHeisenbergLie →ₗ[ℝ] WarpedHeisenbergLie where
  toFun x :=
    { toFun := fun y =>
        ⟨![(1 / 2 : ℝ) * (x.coords 2 * y.coords 1 + x.coords 1 * y.coords 2) +
            x.coords 3 * y.coords 3,
          -(1 / 2 : ℝ) * (x.coords 2 * y.coords 0 + x.coords 0 * y.coords 2),
          (1 / 2 : ℝ) * (x.coords 0 * y.coords 1 - x.coords 1 * y.coords 0),
          -x.coords 3 * y.coords 0]⟩
      map_add' := fun y z => by
        ext i
        fin_cases i <;> simp <;> ring
      map_smul' := fun r y => by
        ext i
        fin_cases i <;> simp <;> ring }
  map_add' x y := by
    ext z i
    fin_cases i <;> simp <;> ring
  map_smul' r x := by
    ext z i
    fin_cases i <;> simp <;> ring

/-- Certified O'Neill metric reduction on `WarpedHeisenbergLie`. -/
def warpedReduction : Reduction warpedBilin warpedCoarseGraining where
  D := warpedConnection
  symmetric x y := by
    show ∑ i : Fin 4, x.coords i * y.coords i = ∑ i : Fin 4, y.coords i * x.coords i
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  positive x hx := by
    have hcoords : x.coords ≠ 0 := fun h => hx (WarpedHeisenbergLie.ext h)
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hcoords
    have hpos : 0 < x.coords i * x.coords i := mul_self_pos.mpr hi
    have hle : x.coords i * x.coords i ≤ ∑ j : Fin 4, x.coords j * x.coords j :=
      Finset.single_le_sum (fun j _ => mul_self_nonneg (x.coords j)) (Finset.mem_univ i)
    exact lt_of_lt_of_le hpos hle
  metric x y z := by
    show (∑ i : Fin 4, (warpedConnection x y).coords i * z.coords i) +
      (∑ i : Fin 4, y.coords i * (warpedConnection x z).coords i) = 0
    simp only [warpedConnection, LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_four,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  torsion x y := by
    ext i
    fin_cases i <;> simp [warpedConnection] <;> ring
  projectable x z hx hz := by
    ext i
    fin_cases i <;> rfl
  vertical_closed z w hz hw := by
    ext i
    fin_cases i <;> rfl

/-- Simultaneous non-vanishing of the horizontal O'Neill `A`-tensor (`A e₀ e₁ ≠ 0` and
factor-3 horizontal Gauss defect `3/4 ≠ 0`) on `warpedReduction`. -/
theorem warped_horizontal_A_nonvanishing :
    warpedReduction.A WarpedHeisenbergLie.e0 WarpedHeisenbergLie.e1 =
      (1 / 2 : ℝ) • WarpedHeisenbergLie.e2 ∧
    warpedReduction.A WarpedHeisenbergLie.e0 WarpedHeisenbergLie.e1 ≠ 0 ∧
    warpedBilin
        (grassmannCurvature warpedReduction WarpedHeisenbergLie.e0
          WarpedHeisenbergLie.e1 WarpedHeisenbergLie.e1)
        WarpedHeisenbergLie.e0 = 1 / 4 ∧
    warpedBilin
        (warpedReduction.horizontalCurvature WarpedHeisenbergLie.e0
          WarpedHeisenbergLie.e1 WarpedHeisenbergLie.e1)
        WarpedHeisenbergLie.e0 = 0 ∧
    warpedBilin
        (warpedReduction.fullCurvature WarpedHeisenbergLie.e0
          WarpedHeisenbergLie.e1 WarpedHeisenbergLie.e1)
        WarpedHeisenbergLie.e0 = -(3 / 4) ∧
    warpedBilin
        (warpedReduction.horizontalCurvature WarpedHeisenbergLie.e0
          WarpedHeisenbergLie.e1 WarpedHeisenbergLie.e1)
        WarpedHeisenbergLie.e0 =
      warpedBilin
          (warpedReduction.fullCurvature WarpedHeisenbergLie.e0
            WarpedHeisenbergLie.e1 WarpedHeisenbergLie.e1)
          WarpedHeisenbergLie.e0 +
        3 * warpedBilin
          (grassmannCurvature warpedReduction WarpedHeisenbergLie.e0
            WarpedHeisenbergLie.e1 WarpedHeisenbergLie.e1)
          WarpedHeisenbergLie.e0 := by
  have he0 : warpedCoarseGraining.P WarpedHeisenbergLie.e0 = WarpedHeisenbergLie.e0 := by
    ext i; fin_cases i <;> rfl
  have he1 : warpedCoarseGraining.P WarpedHeisenbergLie.e1 = WarpedHeisenbergLie.e1 := by
    ext i; fin_cases i <;> rfl
  have hA01 : warpedReduction.A WarpedHeisenbergLie.e0 WarpedHeisenbergLie.e1 =
      (1 / 2 : ℝ) • WarpedHeisenbergLie.e2 := by
    ext i
    fin_cases i <;>
      simp [Reduction.A, OrthogonalCoarseGraining.vertical, warpedReduction,
        warpedConnection, warpedCoarseGraining]
  have hA01_ne : warpedReduction.A WarpedHeisenbergLie.e0 WarpedHeisenbergLie.e1 ≠ 0 := by
    rw [hA01]
    intro h
    have h2 := congrArg (fun x : WarpedHeisenbergLie => x.coords 2) h
    norm_num at h2
  have hpeirce : warpedBilin
      (grassmannCurvature warpedReduction WarpedHeisenbergLie.e0
        WarpedHeisenbergLie.e1 WarpedHeisenbergLie.e1)
      WarpedHeisenbergLie.e0 = 1 / 4 := by
    rw [grassmann_sectional warpedReduction _ _ he0 he1, hA01]
    show ∑ i : Fin 4, ((1 / 2 : ℝ) • WarpedHeisenbergLie.e2).coords i *
      ((1 / 2 : ℝ) • WarpedHeisenbergLie.e2).coords i = 1 / 4
    simp [Fin.sum_univ_four]
    norm_num
  have hhoriz : warpedBilin
      (warpedReduction.horizontalCurvature WarpedHeisenbergLie.e0
        WarpedHeisenbergLie.e1 WarpedHeisenbergLie.e1)
      WarpedHeisenbergLie.e0 = 0 := by
    show ∑ i : Fin 4, (warpedReduction.horizontalCurvature WarpedHeisenbergLie.e0
      WarpedHeisenbergLie.e1 WarpedHeisenbergLie.e1).coords i *
      WarpedHeisenbergLie.e0.coords i = 0
    simp [Reduction.horizontalCurvature, warpedReduction, warpedConnection,
      warpedCoarseGraining, Fin.sum_univ_four]
  have hfull : warpedBilin
      (warpedReduction.fullCurvature WarpedHeisenbergLie.e0
        WarpedHeisenbergLie.e1 WarpedHeisenbergLie.e1)
      WarpedHeisenbergLie.e0 = -(3 / 4) := by
    show ∑ i : Fin 4, (warpedReduction.fullCurvature WarpedHeisenbergLie.e0
      WarpedHeisenbergLie.e1 WarpedHeisenbergLie.e1).coords i *
      WarpedHeisenbergLie.e0.coords i = -(3 / 4)
    simp [Reduction.fullCurvature, warpedReduction, warpedConnection, Fin.sum_univ_four]
    norm_num
  have hgauss := oneill_peirce_reduction_correspondence warpedReduction
    WarpedHeisenbergLie.e0 WarpedHeisenbergLie.e1 he0 he1
  exact ⟨hA01, hA01_ne, hpeirce, hhoriz, hfull, hgauss⟩

/-- Non-vanishing vertical O'Neill `T`-tensor (`T e₃ e₃ = e₀ ≠ 0`), `T_symm`, `T_skew`,
vertical Peirce Gauss equation, nonzero vertical Codazzi pairing (`-1/2 ≠ 0`), and
nonzero mixed Ricci pairing (`1 ≠ 0`) on `warpedReduction`. -/
theorem warped_vertical_T_and_gcr_nonvanishing :
    warpedReduction.T WarpedHeisenbergLie.e3 WarpedHeisenbergLie.e3 =
      WarpedHeisenbergLie.e0 ∧
    warpedReduction.T WarpedHeisenbergLie.e3 WarpedHeisenbergLie.e3 ≠ 0 ∧
    warpedBilin
        (warpedReduction.T WarpedHeisenbergLie.e3 WarpedHeisenbergLie.e3)
        (warpedReduction.T WarpedHeisenbergLie.e3 WarpedHeisenbergLie.e3) = 1 ∧
    warpedReduction.T WarpedHeisenbergLie.e3 WarpedHeisenbergLie.e0 =
      -WarpedHeisenbergLie.e3 ∧
    warpedReduction.T WarpedHeisenbergLie.e2 WarpedHeisenbergLie.e3 =
      warpedReduction.T WarpedHeisenbergLie.e3 WarpedHeisenbergLie.e2 ∧
    warpedBilin
        (warpedReduction.T WarpedHeisenbergLie.e3 WarpedHeisenbergLie.e3)
        WarpedHeisenbergLie.e0 +
      warpedBilin WarpedHeisenbergLie.e3
        (warpedReduction.T WarpedHeisenbergLie.e3 WarpedHeisenbergLie.e0) = 0 ∧
    warpedBilin
        (warpedReduction.verticalCurvature WarpedHeisenbergLie.e2
          WarpedHeisenbergLie.e3 WarpedHeisenbergLie.e3)
        WarpedHeisenbergLie.e2 =
      warpedBilin
          (warpedReduction.fullCurvature WarpedHeisenbergLie.e2
            WarpedHeisenbergLie.e3 WarpedHeisenbergLie.e3)
          WarpedHeisenbergLie.e2 +
        warpedBilin
          (verticalGrassmannCurvature warpedReduction WarpedHeisenbergLie.e2
            WarpedHeisenbergLie.e3 WarpedHeisenbergLie.e3)
          WarpedHeisenbergLie.e2 ∧
    warpedBilin
        (warpedReduction.fullCurvature WarpedHeisenbergLie.e2
          WarpedHeisenbergLie.e3 WarpedHeisenbergLie.e3)
        WarpedHeisenbergLie.e1 = -(1 / 2) ∧
    warpedBilin
        (warpedReduction.covDeriv WarpedHeisenbergLie.e2
          (fun a b => verticalShapeOperator warpedReduction a b)
          WarpedHeisenbergLie.e3 WarpedHeisenbergLie.e3 -
        warpedReduction.covDeriv WarpedHeisenbergLie.e3
          (fun a b => verticalShapeOperator warpedReduction a b)
          WarpedHeisenbergLie.e2 WarpedHeisenbergLie.e3)
        WarpedHeisenbergLie.e1 = -(1 / 2) ∧
    warpedBilin
        (warpedReduction.fullCurvature WarpedHeisenbergLie.e0
          WarpedHeisenbergLie.e3 WarpedHeisenbergLie.e0)
        WarpedHeisenbergLie.e3 = 1 ∧
    warpedBilin
        (warpedReduction.covDeriv WarpedHeisenbergLie.e0
          (fun a b => verticalShapeOperator warpedReduction a b)
          WarpedHeisenbergLie.e3 WarpedHeisenbergLie.e0 -
        warpedReduction.covDeriv WarpedHeisenbergLie.e3
          (fun a b => fullATensorOp warpedReduction a b)
          WarpedHeisenbergLie.e0 WarpedHeisenbergLie.e0)
        WarpedHeisenbergLie.e3 -
      warpedBilin
        (fullATensorOp warpedReduction WarpedHeisenbergLie.e0 WarpedHeisenbergLie.e3)
        (fullATensorOp warpedReduction WarpedHeisenbergLie.e0 WarpedHeisenbergLie.e3) +
      warpedBilin
        (verticalShapeOperator warpedReduction WarpedHeisenbergLie.e3
          WarpedHeisenbergLie.e0)
        (verticalShapeOperator warpedReduction WarpedHeisenbergLie.e3
          WarpedHeisenbergLie.e0) = 1 := by
  have he0 : warpedCoarseGraining.P WarpedHeisenbergLie.e0 = WarpedHeisenbergLie.e0 := by
    ext i; fin_cases i <;> rfl
  have he1 : warpedCoarseGraining.P WarpedHeisenbergLie.e1 = WarpedHeisenbergLie.e1 := by
    ext i; fin_cases i <;> rfl
  have he2 : warpedCoarseGraining.P WarpedHeisenbergLie.e2 = 0 := by
    ext i; fin_cases i <;> rfl
  have he3 : warpedCoarseGraining.P WarpedHeisenbergLie.e3 = 0 := by
    ext i; fin_cases i <;> rfl
  have hT33 : warpedReduction.T WarpedHeisenbergLie.e3 WarpedHeisenbergLie.e3 =
      WarpedHeisenbergLie.e0 := by
    ext i
    fin_cases i <;>
      simp [Reduction.T, OrthogonalCoarseGraining.vertical, warpedReduction,
        warpedConnection, warpedCoarseGraining]
  have hT33_ne : warpedReduction.T WarpedHeisenbergLie.e3 WarpedHeisenbergLie.e3 ≠ 0 := by
    rw [hT33]
    intro h
    have h0 := congrArg (fun x : WarpedHeisenbergLie => x.coords 0) h
    norm_num at h0
  have hT33_norm : warpedBilin
      (warpedReduction.T WarpedHeisenbergLie.e3 WarpedHeisenbergLie.e3)
      (warpedReduction.T WarpedHeisenbergLie.e3 WarpedHeisenbergLie.e3) = 1 := by
    rw [hT33]
    show ∑ i : Fin 4, WarpedHeisenbergLie.e0.coords i * WarpedHeisenbergLie.e0.coords i = 1
    simp [Fin.sum_univ_four]
  have hT30 : warpedReduction.T WarpedHeisenbergLie.e3 WarpedHeisenbergLie.e0 =
      -WarpedHeisenbergLie.e3 := by
    ext i
    fin_cases i <;>
      simp [Reduction.T, OrthogonalCoarseGraining.vertical, warpedReduction,
        warpedConnection, warpedCoarseGraining]
  have hTsym : warpedReduction.T WarpedHeisenbergLie.e2 WarpedHeisenbergLie.e3 =
      warpedReduction.T WarpedHeisenbergLie.e3 WarpedHeisenbergLie.e2 :=
    warpedReduction.T_symm WarpedHeisenbergLie.e2 WarpedHeisenbergLie.e3 he2 he3
  have hTskew : warpedBilin
      (warpedReduction.T WarpedHeisenbergLie.e3 WarpedHeisenbergLie.e3)
      WarpedHeisenbergLie.e0 +
    warpedBilin WarpedHeisenbergLie.e3
      (warpedReduction.T WarpedHeisenbergLie.e3 WarpedHeisenbergLie.e0) = 0 :=
    warpedReduction.T_skew WarpedHeisenbergLie.e3 WarpedHeisenbergLie.e3
      WarpedHeisenbergLie.e0 he3
  have hvgauss := oneill_peirce_gauss_vertical warpedReduction
    WarpedHeisenbergLie.e2 WarpedHeisenbergLie.e3 he2 he3
  have hcod_val : warpedBilin
      (warpedReduction.fullCurvature WarpedHeisenbergLie.e2
        WarpedHeisenbergLie.e3 WarpedHeisenbergLie.e3)
      WarpedHeisenbergLie.e1 = -(1 / 2) := by
    show ∑ i : Fin 4, (warpedReduction.fullCurvature WarpedHeisenbergLie.e2
      WarpedHeisenbergLie.e3 WarpedHeisenbergLie.e3).coords i *
      WarpedHeisenbergLie.e1.coords i = -(1 / 2)
    simp [Reduction.fullCurvature, warpedReduction, warpedConnection, Fin.sum_univ_four]
  have hcod_eq := oneill_peirce_codazzi_vertical warpedReduction
    WarpedHeisenbergLie.e2 WarpedHeisenbergLie.e3 WarpedHeisenbergLie.e3
    WarpedHeisenbergLie.e1 he2 he3 he3 he1
  have hric_val : warpedBilin
      (warpedReduction.fullCurvature WarpedHeisenbergLie.e0
        WarpedHeisenbergLie.e3 WarpedHeisenbergLie.e0)
      WarpedHeisenbergLie.e3 = 1 := by
    show ∑ i : Fin 4, (warpedReduction.fullCurvature WarpedHeisenbergLie.e0
      WarpedHeisenbergLie.e3 WarpedHeisenbergLie.e0).coords i *
      WarpedHeisenbergLie.e3.coords i = 1
    simp [Reduction.fullCurvature, warpedReduction, warpedConnection, Fin.sum_univ_four]
  have hric_eq := oneill_peirce_ricci warpedReduction
    WarpedHeisenbergLie.e0 WarpedHeisenbergLie.e0 WarpedHeisenbergLie.e3
    WarpedHeisenbergLie.e3 he0 he0 he3 he3
  refine ⟨hT33, hT33_ne, hT33_norm, hT30, hTsym, hTskew, hvgauss, hcod_val, ?_, hric_val, ?_⟩
  · rw [← hcod_eq]
    exact hcod_val
  · rw [← hric_eq]
    exact hric_val

/-- Simultaneous non-vanishing witness on `WarpedHeisenbergLie`: both `A e₀ e₁ ≠ 0`
(horizontal non-integrability) and `T e₃ e₃ ≠ 0` (extrinsic fiber bending), together with
nonzero horizontal Gauss defect, nonzero vertical Codazzi pairing, and nonzero mixed Ricci
pairing. -/
theorem warped_simultaneous_A_and_T_witness :
    warpedReduction.A WarpedHeisenbergLie.e0 WarpedHeisenbergLie.e1 ≠ 0 ∧
    warpedReduction.T WarpedHeisenbergLie.e3 WarpedHeisenbergLie.e3 ≠ 0 ∧
    warpedBilin
        (grassmannCurvature warpedReduction WarpedHeisenbergLie.e0
          WarpedHeisenbergLie.e1 WarpedHeisenbergLie.e1)
        WarpedHeisenbergLie.e0 ≠ 0 ∧
    warpedBilin
        (warpedReduction.T WarpedHeisenbergLie.e3 WarpedHeisenbergLie.e3)
        (warpedReduction.T WarpedHeisenbergLie.e3 WarpedHeisenbergLie.e3) ≠ 0 ∧
    warpedBilin
        (warpedReduction.fullCurvature WarpedHeisenbergLie.e2
          WarpedHeisenbergLie.e3 WarpedHeisenbergLie.e3)
        WarpedHeisenbergLie.e1 ≠ 0 ∧
    warpedBilin
        (warpedReduction.fullCurvature WarpedHeisenbergLie.e0
          WarpedHeisenbergLie.e3 WarpedHeisenbergLie.e0)
        WarpedHeisenbergLie.e3 ≠ 0 := by
  have hA := warped_horizontal_A_nonvanishing
  have hT := warped_vertical_T_and_gcr_nonvanishing
  refine ⟨hA.2.1, hT.2.1, ?_, ?_, ?_, ?_⟩
  · rw [hA.2.2.1]; norm_num
  · rw [hT.2.2.1]; norm_num
  · rw [hT.2.2.2.2.2.2.2.1]; norm_num
  · rw [hT.2.2.2.2.2.2.2.2.2.1]; norm_num

section NoncommutativityWitnesses

/-- Closed `2 × 2` real matrix non-commutativity witness (Trap T16). -/
theorem warped_matrix2_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A := by
  refine ⟨!![0, 1; 1, 0], !![1, 1; 1, 0], ?_⟩
  intro h
  have h01 := congr_fun (congr_fun h 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h01

/-- Closed `4 × 4` real matrix non-commutativity witness matching `Fin 4` dimension (Trap T16). -/
theorem warped_matrix4_noncomm_witness :
    ∃ A B : Matrix (Fin 4) (Fin 4) ℝ, A * B ≠ B * A := by
  refine ⟨!![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0],
    !![1, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0], ?_⟩
  intro h
  have h01 := congr_fun (congr_fun h 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_four] at h01

end NoncommutativityWitnesses

end InfoGeometry.Physics.WarpedOneillGaussCodazziRicciExample
