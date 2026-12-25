/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Tactic
import Mathlib.Data.Matrix.Basic

/-! # Plücker coordinates and square moves
The square move acts on five positive face variables. No tensor network
contraction or global graph equivalence is assumed.
-/
noncomputable section
namespace InfoGeometry.ChiralPlabic.Plabic
structure Plucker6 (R : Type*) where
  p01 : R
  p02 : R
  p03 : R
  p12 : R
  p13 : R
  p23 : R
  deriving DecidableEq

def concretePlucker6Witness : Plucker6 ℤ := ⟨0, 0, 0, 0, 0, 0⟩

def pluckerKlein {R : Type*} [CommRing R] (p : Plucker6 R) : R :=
  p.p01 * p.p23 - p.p02 * p.p13 + p.p03 * p.p12

def pluckerFromMat2x4 {R : Type*} [CommRing R] (W : Matrix (Fin 2) (Fin 4) R) : Plucker6 R where
  p01 := W 0 0 * W 1 1 - W 0 1 * W 1 0
  p02 := W 0 0 * W 1 2 - W 0 2 * W 1 0
  p03 := W 0 0 * W 1 3 - W 0 3 * W 1 0
  p12 := W 0 1 * W 1 2 - W 0 2 * W 1 1
  p13 := W 0 1 * W 1 3 - W 0 3 * W 1 1
  p23 := W 0 2 * W 1 3 - W 0 3 * W 1 2

theorem plucker_exchange_relation {R : Type*} [CommRing R] (W : Matrix (Fin 2) (Fin 4) R) :
    let p := pluckerFromMat2x4 W
    p.p02 * p.p13 = p.p01 * p.p23 + p.p03 * p.p12 ∧ pluckerKlein p = 0 := by
  intro p
  dsimp [p, pluckerFromMat2x4, pluckerKlein]
  refine ⟨?_, ?_⟩
  · simp only [mul_sub, sub_mul, mul_assoc, mul_left_comm, mul_comm]; abel
  · simp only [mul_sub, sub_mul, mul_assoc, mul_left_comm, mul_comm]; abel

def twistedCyclicShift {R : Type*} [CommRing R] (ε : R) (p : Plucker6 R) : Plucker6 R where
  p01 := p.p12
  p02 := p.p13
  p03 := ε * p.p01
  p12 := p.p23
  p13 := ε * p.p02
  p23 := ε * p.p03

def cyclicTwistHalfTurn {R : Type*} [CommRing R] (ε : R) (p : Plucker6 R) : Plucker6 R :=
  twistedCyclicShift ε (twistedCyclicShift ε p)


theorem klein_twisted_shift {R : Type*} [CommRing R] (ε : R) (p : Plucker6 R) :
    pluckerKlein (twistedCyclicShift ε p) = ε * pluckerKlein p := by
  unfold pluckerKlein twistedCyclicShift
  ring

theorem cyclicTwist_fourfold_id {R : Type*} [CommRing R]
    {ε : R} (hε : ε ^ 2 = 1) (p : Plucker6 R) :
    cyclicTwistHalfTurn ε (cyclicTwistHalfTurn ε p) = p := by
  have h (x : R) : ε * (ε * x) = x := by
    calc
      ε * (ε * x) = ε ^ 2 * x := by ring
      _ = x := by rw [hε, one_mul]
  cases p
  simp [cyclicTwistHalfTurn, twistedCyclicShift, h]

theorem twisted_plucker_exchange_and_cyclicTwist_involution {R : Type*} [CommRing R]
    {ε : R} (hε : ε ^ 2 = 1) (p : Plucker6 R) :
    pluckerKlein (twistedCyclicShift ε p) = ε * pluckerKlein p ∧
      pluckerKlein (cyclicTwistHalfTurn ε p) = pluckerKlein p ∧
      cyclicTwistHalfTurn ε (cyclicTwistHalfTurn ε p) = p := by
  refine ⟨klein_twisted_shift ε p, ?_, cyclicTwist_fourfold_id hε p⟩
  unfold cyclicTwistHalfTurn
  rw [klein_twisted_shift, klein_twisted_shift]
  calc
    ε * (ε * pluckerKlein p) = ε ^ 2 * pluckerKlein p := by ring
    _ = _ := by rw [hε, one_mul]

def clusterMutate (p : Plucker6 ℝ) : Plucker6 ℝ :=
  { p with p02 := (p.p01 * p.p23 + p.p03 * p.p12) / p.p02 }

theorem clusterMutate_properties {p : Plucker6 ℝ}
    (hp01 : 0 < p.p01) (hp02 : 0 < p.p02) (hp03 : 0 < p.p03)
    (hp12 : 0 < p.p12) (hp23 : 0 < p.p23) :
    0 < (clusterMutate p).p02 ∧
      clusterMutate (clusterMutate p) = p ∧
      pluckerKlein { p with p13 := (clusterMutate p).p02 } = 0 := by
  have hnum : 0 < p.p01 * p.p23 + p.p03 * p.p12 :=
    add_pos (mul_pos hp01 hp23) (mul_pos hp03 hp12)
  have hmut_pos : 0 < (clusterMutate p).p02 := div_pos hnum hp02
  refine ⟨hmut_pos, ?_, ?_⟩
  · cases p
    unfold clusterMutate
    congr 1
    dsimp at hp02 hnum ⊢
    field_simp [hp02.ne', hnum.ne']
  · unfold pluckerKlein clusterMutate
    dsimp
    field_simp [hp02.ne'] <;> ring

/-- Exchange the 02 coordinate while keeping 13 fixed. -/
def mutate02 (p : Plucker6 ℝ) : Plucker6 ℝ :=
  { p with p02 := (p.p01 * p.p23 + p.p03 * p.p12) / p.p13 }

theorem mutate02_klein {p : Plucker6 ℝ} (h : p.p13 ≠ 0) :
    pluckerKlein (mutate02 p) = 0 := by
  unfold pluckerKlein mutate02
  dsimp
  field_simp [h] <;> ring

theorem mutate02_involutive {p : Plucker6 ℝ} (h : p.p13 ≠ 0)
    (hn : p.p01 * p.p23 + p.p03 * p.p12 ≠ 0)
    (hk : pluckerKlein p = 0) : mutate02 (mutate02 p) = p := by
  have he : p.p01 * p.p23 + p.p03 * p.p12 = p.p02 * p.p13 := by
    unfold pluckerKlein at hk
    linarith
  cases p
  unfold mutate02
  dsimp at h hn he ⊢
  congr 1
  field_simp [h] <;> nlinarith only [he]

structure PlabicSquareFace where
  x0 : ℝ
  x1 : ℝ
  x2 : ℝ
  x3 : ℝ
  x4 : ℝ

instance : Inhabited PlabicSquareFace :=
  ⟨⟨1, 1, 1, 1, 1⟩⟩

def PlabicSquareFace.AllPos (F : PlabicSquareFace) : Prop :=
  0 < F.x0 ∧ 0 < F.x1 ∧ 0 < F.x2 ∧ 0 < F.x3 ∧ 0 < F.x4

def PlabicSquareFace.monodromyProd (F : PlabicSquareFace) : ℝ :=
  F.x0 * F.x1 * F.x2 * F.x3 * F.x4

def faceSquareMoveFwd (F : PlabicSquareFace) : PlabicSquareFace where
  x0 := F.x0⁻¹
  x1 := F.x1 * (1 + F.x0)
  x2 := F.x2 * (1 + F.x0⁻¹)⁻¹
  x3 := F.x3 * (1 + F.x0)
  x4 := F.x4 * (1 + F.x0⁻¹)⁻¹

def faceSquareMoveRev (F : PlabicSquareFace) : PlabicSquareFace where
  x0 := F.x0⁻¹
  x1 := F.x1 * (1 + F.x0⁻¹)⁻¹
  x2 := F.x2 * (1 + F.x0)
  x3 := F.x3 * (1 + F.x0⁻¹)⁻¹
  x4 := F.x4 * (1 + F.x0)

theorem faceSquareMove_urban_renewal {F : PlabicSquareFace} (hF : F.AllPos) :
    (faceSquareMoveFwd F).AllPos ∧
      faceSquareMoveRev (faceSquareMoveFwd F) = F ∧
      faceSquareMoveFwd (faceSquareMoveRev F) = F ∧
      (faceSquareMoveFwd F).monodromyProd = F.monodromyProd := by
  rcases hF with ⟨hx0, hx1, hx2, hx3, hx4⟩
  have h1x0 : 0 < 1 + F.x0 := by linarith
  have h1inv : 0 < 1 + F.x0⁻¹ := by positivity
  have hall : (faceSquareMoveFwd F).AllPos := by
    unfold PlabicSquareFace.AllPos faceSquareMoveFwd
    exact ⟨inv_pos.mpr hx0, mul_pos hx1 h1x0, mul_pos hx2 (inv_pos.mpr h1inv),
      mul_pos hx3 h1x0, mul_pos hx4 (inv_pos.mpr h1inv)⟩
  have hrev_fwd : faceSquareMoveRev (faceSquareMoveFwd F) = F := by
    cases F
    unfold faceSquareMoveRev faceSquareMoveFwd
    dsimp at hx0 h1x0 h1inv ⊢
    congr 1
    · exact inv_inv _
    · rw [inv_inv]; field_simp [h1x0.ne']
    · field_simp [hx0.ne', h1x0.ne', h1inv.ne'] <;> ring
    · rw [inv_inv]; field_simp [h1x0.ne']
    · field_simp [hx0.ne', h1x0.ne', h1inv.ne'] <;> ring
  have hfwd_rev : faceSquareMoveFwd (faceSquareMoveRev F) = F := by
    cases F
    unfold faceSquareMoveFwd faceSquareMoveRev
    dsimp at hx0 h1x0 h1inv ⊢
    congr 1
    · exact inv_inv _
    · field_simp [hx0.ne', h1x0.ne', h1inv.ne'] <;> ring
    · rw [inv_inv]; field_simp [h1x0.ne']
    · field_simp [hx0.ne', h1x0.ne', h1inv.ne'] <;> ring
    · rw [inv_inv]; field_simp [h1x0.ne']
  have hmon : (faceSquareMoveFwd F).monodromyProd = F.monodromyProd := by
    unfold PlabicSquareFace.monodromyProd faceSquareMoveFwd
    dsimp
    field_simp [hx0.ne', h1x0.ne', h1inv.ne'] <;> ring
  exact ⟨hall, hrev_fwd, hfwd_rev, hmon⟩

end InfoGeometry.ChiralPlabic.Plabic
