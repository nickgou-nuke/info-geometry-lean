/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Clifford.Cl44Witt
import InfoGeometry.Clifford.Cl44Spinors
import InfoGeometry.Clifford.Cl44Cl11Periodicity
import InfoGeometry.Algebra.Zorn.ConcreteComposition
import InfoGeometry.Quantum.SplitTrialityKernel

/-!
# Split `Cl(4,4)` Spinor Triality and Split-Octonion Realization

Connects the 8-dimensional split-octonion Zorn algebra (`ZornCell ℝ`), the
split `(4,4)` Clifford algebra (`Cl44 = CliffordAlgebra splitQ44` and `Clsplit 4`),
and the `Quantum.SplitTrialityKernel` architecture:

1. **Zorn split-octonion algebra & Moufang triality (`ZornCell ℝ`):**
   conjugation `conjZ`, determinant symmetry `detZ_conjZ`, inverse identity
   `mulZ_conjZ_right`, anti-automorphism `conjZ_mulZ`, alternativity
   (`left_alternativeZ`, `right_alternativeZ`), Moufang triality isotopy
   `moufang_triality_isotopy`, cyclic `C₃` trace invariance `trilinearZ_cycle`,
   polar identity `polarZ_eq_traceZ_mulZ_conjZ`, plus explicit non-commutativity
   (`exists_noncomm_zorn`) and non-associativity (`exists_nonassoc_zorn`) witnesses.
2. **Isometric embedding into `Cl44` and `Clsplit 4`:**
   exact isometries `zornToVec8` (`splitQ44 (zornToVec8 X) = detZ X`) and
   `splitQ44IsometryQsplit4 : splitQ44.IsometryEquiv (Qsplit 4)`, yielding
   `cl44EquivClsplit4 : Cl44 ≃ₐ[ℝ] Clsplit 4` and `(cl44OfZorn X)^2 = algebraMap ℝ Cl44 (detZ X)`.
3. **Semi-spinor `SplitTrialityKernel` realization (`Spinor16`):**
   for every unit-norm vector `V : ZornCell ℝ` (`detZ V = 1`), the chiral
   off-diagonal spinor action `gammaVec V` satisfies `(gammaVec V)^2 = detZ V • id`
   by Zorn alternativity and furnishes an explicit non-vacuous
   `cl44SplitTrialityKernel V hV : SplitTrialityKernel` over `S₊ ⊕ S₋`.
-/

noncomputable section

namespace InfoGeometry.Clifford.Cl44SpinTriality

open InfoGeometry.Algebra.Zorn.ConcreteComposition
open InfoGeometry.Algebra.Zorn.ConcreteComposition.ZornCell
open InfoGeometry.Clifford
open InfoGeometry.Clifford.Cl44Witt
open InfoGeometry.Clifford.Cl44Spinors
open InfoGeometry.Clifford.Cl44Cl11Periodicity
open InfoGeometry.CliffordTower
open InfoGeometry.Quantum
open InfoGeometry.Quantum.RealMajoranaCategory

section ZornSplitOctonionTriality

/-- Split-octonion multiplicative unit `1 = (1, 1, 0, 0, 0, 0, 0, 0)` in `ZornCell ℝ`. -/
def oneZ : ZornCell ℝ :=
  ⟨1, 1, 0, 0, 0, 0, 0, 0⟩

/-- Zero element of `ZornCell ℝ`. -/
def zeroZ : ZornCell ℝ :=
  ⟨0, 0, 0, 0, 0, 0, 0, 0⟩

/-- Componentwise scalar multiplication on `ZornCell ℝ`. -/
def smulZ (c : ℝ) (X : ZornCell ℝ) : ZornCell ℝ :=
  ⟨c * X.r, c * X.s, c * X.x1, c * X.x2, c * X.x3, c * X.y1, c * X.y2, c * X.y3⟩

/-- Split-octonion conjugation reversing the 6 vector-matrix off-diagonals and swapping `(r, s)`. -/
def conjZ (X : ZornCell ℝ) : ZornCell ℝ :=
  ⟨X.s, X.r, -X.x1, -X.x2, -X.x3, -X.y1, -X.y2, -X.y3⟩

/-- Split-octonion trace `X.r + X.s = X + conjZ X` (scalar part). -/
def traceZ (X : ZornCell ℝ) : ℝ :=
  X.r + X.s

/-- Triality trilinear form `T(X, Y, Z) = traceZ ((X * Y) * Z)`. -/
def trilinearZ (X Y Z : ZornCell ℝ) : ℝ :=
  traceZ (mulZ (mulZ X Y) Z)

@[ext]
theorem zornCell_ext {X Y : ZornCell ℝ}
    (hr : X.r = Y.r) (hs : X.s = Y.s)
    (hx1 : X.x1 = Y.x1) (hx2 : X.x2 = Y.x2) (hx3 : X.x3 = Y.x3)
    (hy1 : X.y1 = Y.y1) (hy2 : X.y2 = Y.y2) (hy3 : X.y3 = Y.y3) : X = Y := by
  cases X
  cases Y
  simp only at hr hs hx1 hx2 hx3 hy1 hy2 hy3
  subst hr hs hx1 hx2 hx3 hy1 hy2 hy3
  rfl

theorem detZ_oneZ : detZ oneZ = 1 := by
  norm_num [detZ, oneZ]

theorem detZ_smulZ (c : ℝ) (X : ZornCell ℝ) : detZ (smulZ c X) = c ^ 2 * detZ X := by
  rcases X with ⟨r, s, x1, x2, x3, y1, y2, y3⟩
  unfold detZ smulZ
  ring

theorem mulZ_oneZ (X : ZornCell ℝ) : mulZ X oneZ = X := by
  rcases X with ⟨r, s, x1, x2, x3, y1, y2, y3⟩
  unfold mulZ oneZ
  ext <;> simp

theorem oneZ_mulZ (X : ZornCell ℝ) : mulZ oneZ X = X := by
  rcases X with ⟨r, s, x1, x2, x3, y1, y2, y3⟩
  unfold mulZ oneZ
  ext <;> simp

theorem conjZ_conjZ (X : ZornCell ℝ) : conjZ (conjZ X) = X := by
  rcases X with ⟨r, s, x1, x2, x3, y1, y2, y3⟩
  unfold conjZ
  ext <;> simp

theorem detZ_conjZ (X : ZornCell ℝ) : detZ (conjZ X) = detZ X := by
  rcases X with ⟨r, s, x1, x2, x3, y1, y2, y3⟩
  unfold detZ conjZ
  ring

theorem addZ_conjZ_self (X : ZornCell ℝ) : addZ X (conjZ X) = smulZ (traceZ X) oneZ := by
  rcases X with ⟨r, s, x1, x2, x3, y1, y2, y3⟩
  unfold addZ conjZ smulZ traceZ oneZ
  ext <;> simp; all_goals ring

theorem mulZ_conjZ_right (X : ZornCell ℝ) : mulZ X (conjZ X) = smulZ (detZ X) oneZ := by
  rcases X with ⟨r, s, x1, x2, x3, y1, y2, y3⟩
  unfold mulZ conjZ smulZ detZ oneZ
  ext <;> simp <;> ring

theorem mulZ_conjZ_left (X : ZornCell ℝ) : mulZ (conjZ X) X = smulZ (detZ X) oneZ := by
  rcases X with ⟨r, s, x1, x2, x3, y1, y2, y3⟩
  unfold mulZ conjZ smulZ detZ oneZ
  ext <;> simp <;> ring

theorem conjZ_mulZ (X Y : ZornCell ℝ) : conjZ (mulZ X Y) = mulZ (conjZ Y) (conjZ X) := by
  rcases X with ⟨r, s, x1, x2, x3, y1, y2, y3⟩
  rcases Y with ⟨r', s', x1', x2', x3', y1', y2', y3'⟩
  unfold conjZ mulZ
  ext <;> simp <;> ring

/-- Left alternativity: `X * (X * Y) = (X * X) * Y`, equivalently `L_{X} ∘ L_{X} = L_{X^2}`. -/
theorem left_alternativeZ (X Y : ZornCell ℝ) : mulZ X (mulZ X Y) = mulZ (mulZ X X) Y := by
  rcases X with ⟨r, s, x1, x2, x3, y1, y2, y3⟩
  rcases Y with ⟨r', s', x1', x2', x3', y1', y2', y3'⟩
  unfold mulZ
  ext <;> simp <;> ring

/-- Right alternativity: `(Y * X) * X = Y * (X * X)`. -/
theorem right_alternativeZ (X Y : ZornCell ℝ) : mulZ (mulZ Y X) X = mulZ Y (mulZ X X) := by
  rcases X with ⟨r, s, x1, x2, x3, y1, y2, y3⟩
  rcases Y with ⟨r', s', x1', x2', x3', y1', y2', y3'⟩
  unfold mulZ
  ext <;> simp <;> ring

/-- Flexible cancellation with conjugation: `X * (conjZ X * Y) = detZ X • Y`. -/
theorem mulZ_left_conjZ_cancel (X Y : ZornCell ℝ) :
    mulZ X (mulZ (conjZ X) Y) = smulZ (detZ X) Y := by
  rcases X with ⟨r, s, x1, x2, x3, y1, y2, y3⟩
  rcases Y with ⟨r', s', x1', x2', x3', y1', y2', y3'⟩
  unfold mulZ conjZ smulZ detZ
  ext <;> simp <;> ring

/-- Dual cancellation with conjugation: `conjZ X * (X * Y) = detZ X • Y`. -/
theorem mulZ_conjZ_left_cancel (X Y : ZornCell ℝ) :
    mulZ (conjZ X) (mulZ X Y) = smulZ (detZ X) Y := by
  rcases X with ⟨r, s, x1, x2, x3, y1, y2, y3⟩
  rcases Y with ⟨r', s', x1', x2', x3', y1', y2', y3'⟩
  unfold mulZ conjZ smulZ detZ
  ext <;> simp <;> ring

/-- **Middle Moufang Triality Identity:** `(a * X) * (Y * a) = a * ((X * Y) * a)` for all
split octonions `a, X, Y : ZornCell ℝ`. -/
theorem moufang_middleZ (a X Y : ZornCell ℝ) :
    mulZ (mulZ a X) (mulZ Y a) = mulZ a (mulZ (mulZ X Y) a) := by
  rcases a with ⟨ar, as_, ax1, ax2, ax3, ay1, ay2, ay3⟩
  rcases X with ⟨xr, xs, xx1, xx2, xx3, xy1, xy2, xy3⟩
  rcases Y with ⟨yr, ys, yx1, yx2, yx3, yy1, yy2, yy3⟩
  unfold mulZ
  ext <;> simp <;> ring

/-- **Left Moufang Identity:** `(a * (X * a)) * Y = a * (X * (a * Y))`. -/
theorem moufang_leftZ (a X Y : ZornCell ℝ) :
    mulZ (mulZ a (mulZ X a)) Y = mulZ a (mulZ X (mulZ a Y)) := by
  rcases a with ⟨ar, as_, ax1, ax2, ax3, ay1, ay2, ay3⟩
  rcases X with ⟨xr, xs, xx1, xx2, xx3, xy1, xy2, xy3⟩
  rcases Y with ⟨yr, ys, yx1, yx2, yx3, yy1, yy2, yy3⟩
  unfold mulZ
  ext <;> simp <;> ring

/-- **Right Moufang Identity:** `X * ((a * Y) * a) = ((X * a) * Y) * a`. -/
theorem moufang_rightZ (a X Y : ZornCell ℝ) :
    mulZ X (mulZ (mulZ a Y) a) = mulZ (mulZ (mulZ X a) Y) a := by
  rcases a with ⟨ar, as_, ax1, ax2, ax3, ay1, ay2, ay3⟩
  rcases X with ⟨xr, xs, xx1, xx2, xx3, xy1, xy2, xy3⟩
  rcases Y with ⟨yr, ys, yx1, yx2, yx3, yy1, yy2, yy3⟩
  unfold mulZ
  ext <;> simp <;> ring

/-- The Zorn polar bilinear form equals the scalar product `traceZ (X * conjZ Y)`. -/
theorem polarZ_eq_traceZ_mulZ_conjZ (X Y : ZornCell ℝ) :
    polarZ X Y = traceZ (mulZ X (conjZ Y)) := by
  rcases X with ⟨r, s, x1, x2, x3, y1, y2, y3⟩
  rcases Y with ⟨r', s', x1', x2', x3', y1', y2', y3'⟩
  unfold polarZ addZ detZ traceZ mulZ conjZ
  ring

theorem traceZ_mulZ_comm (X Y : ZornCell ℝ) : traceZ (mulZ X Y) = traceZ (mulZ Y X) := by
  rcases X with ⟨r, s, x1, x2, x3, y1, y2, y3⟩
  rcases Y with ⟨r', s', x1', x2', x3', y1', y2', y3'⟩
  unfold traceZ mulZ
  ring

theorem traceZ_assoc (X Y Z : ZornCell ℝ) :
    traceZ (mulZ (mulZ X Y) Z) = traceZ (mulZ X (mulZ Y Z)) := by
  rcases X with ⟨r, s, x1, x2, x3, y1, y2, y3⟩
  rcases Y with ⟨r', s', x1', x2', x3', y1', y2', y3'⟩
  rcases Z with ⟨r'', s'', x1'', x2'', x3'', y1'', y2'', y3''⟩
  unfold traceZ mulZ
  ring

/-- **Cyclic `C₃` Triality Symmetry:** the trilinear form `T(X, Y, Z) = traceZ ((X * Y) * Z)` is
invariant under cyclic permutation of vector and both semi-spinor arguments. -/
theorem trilinearZ_cycle (X Y Z : ZornCell ℝ) : trilinearZ X Y Z = trilinearZ Y Z X := by
  unfold trilinearZ
  rw [traceZ_assoc, traceZ_mulZ_comm]

/-- Left, right, and bi-spinor multiplication operators associated to an element `a : ZornCell ℝ`. -/
def leftOpZ (a X : ZornCell ℝ) : ZornCell ℝ := mulZ a X
def rightOpZ (a Y : ZornCell ℝ) : ZornCell ℝ := mulZ Y a
def biOpZ (a Z : ZornCell ℝ) : ZornCell ℝ := mulZ a (mulZ Z a)

/-- **Spin(4,4) Principle of Triality (Finite Isotopy Theorem):**
For any unit-norm split octonion `a` (`detZ a = 1`), the triple `(L_a, R_a, B_a)` consists of
three `O(4,4)` norm-preserving transformations satisfying `L_a X * R_a Y = B_a (X * Y)`. -/
theorem normOne_triality_isotopy (a : ZornCell ℝ) (ha : detZ a = 1) (X Y : ZornCell ℝ) :
    detZ (leftOpZ a X) = detZ X ∧
      detZ (rightOpZ a Y) = detZ Y ∧
      detZ (biOpZ a (mulZ X Y)) = detZ (mulZ X Y) ∧
      mulZ (leftOpZ a X) (rightOpZ a Y) = biOpZ a (mulZ X Y) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change detZ (a * X) = detZ X
    rw [detZ_mul, ha, one_mul]
  · change detZ (Y * a) = detZ Y
    rw [detZ_mul, ha, mul_one]
  · change detZ (a * ((X * Y) * a)) = detZ (X * Y)
    rw [detZ_mul, detZ_mul, ha, one_mul, mul_one]
  · exact moufang_middleZ a X Y

/-- Explicit non-commutativity witness in `ZornCell ℝ`. -/
theorem exists_noncomm_zorn : ∃ X Y : ZornCell ℝ, mulZ X Y ≠ mulZ Y X := by
  refine ⟨⟨0, 0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0, 0⟩, fun h => ?_⟩
  have hy3 := congrArg ZornCell.y3 h
  norm_num [mulZ] at hy3

/-- Explicit non-associativity witness in `ZornCell ℝ` (nonvanishing octonion associator). -/
theorem exists_nonassoc_zorn :
    ∃ X Y Z : ZornCell ℝ, mulZ (mulZ X Y) Z ≠ mulZ X (mulZ Y Z) := by
  refine ⟨⟨0, 0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0, 0⟩, fun h => ?_⟩
  have hx2 := congrArg ZornCell.x2 h
  norm_num [mulZ] at hx2

end ZornSplitOctonionTriality

section Cl44AndSplitTowerIsometry

/-- Explicit coordinates mapping `ZornCell ℝ` into `Fin 8 → ℝ` so that `splitQ44 = detZ`. -/
def zornToVec8Fun (X : ZornCell ℝ) : Fin 8 → ℝ
  | ⟨0, _⟩ => (X.r + X.s) / 2
  | ⟨1, _⟩ => (X.y1 - X.x1) / 2
  | ⟨2, _⟩ => (X.y2 - X.x2) / 2
  | ⟨3, _⟩ => (X.y3 - X.x3) / 2
  | ⟨4, _⟩ => (X.r - X.s) / 2
  | ⟨5, _⟩ => (X.y1 + X.x1) / 2
  | ⟨6, _⟩ => (X.y2 + X.x2) / 2
  | ⟨7, _⟩ => (X.y3 + X.x3) / 2

/-- Inverse coordinate map `Fin 8 → ℝ` to `ZornCell ℝ`. -/
def vec8ToZornFun (v : Fin 8 → ℝ) : ZornCell ℝ where
  r := v 0 + v 4
  s := v 0 - v 4
  x1 := v 5 - v 1
  x2 := v 6 - v 2
  x3 := v 7 - v 3
  y1 := v 5 + v 1
  y2 := v 6 + v 2
  y3 := v 7 + v 3

theorem vec8ToZornFun_zornToVec8Fun (X : ZornCell ℝ) :
    vec8ToZornFun (zornToVec8Fun X) = X := by
  rcases X with ⟨r, s, x1, x2, x3, y1, y2, y3⟩
  unfold vec8ToZornFun zornToVec8Fun
  ext <;> simp <;> ring

theorem zornToVec8Fun_vec8ToZornFun (v : Fin 8 → ℝ) :
    zornToVec8Fun (vec8ToZornFun v) = v := by
  ext i
  fin_cases i <;> (simp [zornToVec8Fun, vec8ToZornFun]; try ring)

/-- Exact quadratic isometry: the `(4,4)` split form on `zornToVec8Fun X` equals `detZ X`. -/
theorem splitQ44_zornToVec8Fun (X : ZornCell ℝ) :
    splitQ44 (zornToVec8Fun X) = detZ X := by
  rcases X with ⟨r, s, x1, x2, x3, y1, y2, y3⟩
  rw [splitQ44_apply]
  simp only [zornToVec8Fun, detZ]
  ring

/-- The inverse coordinate map identifies `detZ (vec8ToZornFun v)` with `splitQ44 v`. -/
theorem detZ_vec8ToZornFun (v : Fin 8 → ℝ) :
    detZ (vec8ToZornFun v) = splitQ44 v := by
  rw [← splitQ44_zornToVec8Fun (vec8ToZornFun v), zornToVec8Fun_vec8ToZornFun]

/-- Canonical embedding of `ZornCell ℝ` into `Cl44 = CliffordAlgebra splitQ44`. -/
def cl44OfZorn (X : ZornCell ℝ) : Cl44 :=
  CliffordAlgebra.ι splitQ44 (zornToVec8Fun X)

theorem cl44OfZorn_sq (X : ZornCell ℝ) :
    cl44OfZorn X * cl44OfZorn X = algebraMap ℝ Cl44 (detZ X) := by
  unfold cl44OfZorn
  rw [CliffordAlgebra.ι_sq_scalar, splitQ44_zornToVec8Fun]

theorem cl44OfZorn_anticomm (X Y : ZornCell ℝ) :
    cl44OfZorn X * cl44OfZorn Y + cl44OfZorn Y * cl44OfZorn X =
      algebraMap ℝ Cl44 (polarZ X Y) := by
  unfold cl44OfZorn polarZ
  have hsq : ∀ v : Fin 8 → ℝ,
      CliffordAlgebra.ι splitQ44 v * CliffordAlgebra.ι splitQ44 v =
        algebraMap ℝ Cl44 (splitQ44 v) :=
    CliffordAlgebra.ι_sq_scalar splitQ44
  have hadd : zornToVec8Fun (addZ X Y) = zornToVec8Fun X + zornToVec8Fun Y := by
    ext i; fin_cases i <;> simp [zornToVec8Fun, addZ] <;> ring
  have hsum := hsq (zornToVec8Fun X + zornToVec8Fun Y)
  rw [map_add, add_mul, mul_add, mul_add, hsq, hsq, ← hadd, splitQ44_zornToVec8Fun,
    splitQ44_zornToVec8Fun, splitQ44_zornToVec8Fun] at hsum
  calc
    CliffordAlgebra.ι splitQ44 (zornToVec8Fun X) * CliffordAlgebra.ι splitQ44 (zornToVec8Fun Y) +
        CliffordAlgebra.ι splitQ44 (zornToVec8Fun Y) * CliffordAlgebra.ι splitQ44 (zornToVec8Fun X)
        = (algebraMap ℝ Cl44 (detZ X) +
            CliffordAlgebra.ι splitQ44 (zornToVec8Fun X) *
              CliffordAlgebra.ι splitQ44 (zornToVec8Fun Y) +
            (CliffordAlgebra.ι splitQ44 (zornToVec8Fun Y) *
              CliffordAlgebra.ι splitQ44 (zornToVec8Fun X) +
              algebraMap ℝ Cl44 (detZ Y))) -
          algebraMap ℝ Cl44 (detZ X) - algebraMap ℝ Cl44 (detZ Y) := by abel
    _ = algebraMap ℝ Cl44 (detZ (addZ X Y)) -
          algebraMap ℝ Cl44 (detZ X) - algebraMap ℝ Cl44 (detZ Y) := by rw [← hsum]
    _ = algebraMap ℝ Cl44 (detZ (addZ X Y) - detZ X - detZ Y) := by simp only [map_sub]

/-- Linear equivalence identifying `Fin 8 → ℝ` (`splitQ44`) with `SplitSpace 4` (`Qsplit 4`). -/
def vec8EquivSplitSpace4 : (Fin 8 → ℝ) ≃ₗ[ℝ] SplitSpace 4 where
  toFun v := ((v 0, v 4), (v 1, v 5), (v 2, v 6), (v 3, v 7), 0)
  invFun s := fun i => match i.val with
    | 0 => s.1.1
    | 1 => s.2.1.1
    | 2 => s.2.2.1.1
    | 3 => s.2.2.2.1.1
    | 4 => s.1.2
    | 5 => s.2.1.2
    | 6 => s.2.2.1.2
    | _ => s.2.2.2.1.2
  left_inv v := by
    ext i
    fin_cases i <;> rfl
  right_inv s := by
    rcases s with ⟨⟨a0, b0⟩, ⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, z⟩
    have hz : z = 0 := Subsingleton.elim z 0
    subst hz
    rfl
  map_add' v w := by
    dsimp
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · rfl
      · apply Prod.ext
        · rfl
        · apply Prod.ext
          · rfl
          · exact Subsingleton.elim _ _
  map_smul' c v := by
    dsimp
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · rfl
      · apply Prod.ext
        · rfl
        · apply Prod.ext
          · rfl
          · exact Subsingleton.elim _ _

/-- Exact quadratic isometry from `splitQ44` (`Cl44`) to `Qsplit 4` (`Clsplit 4`). -/
def splitQ44IsometryQsplit4 : splitQ44.IsometryEquiv (Qsplit 4) where
  toLinearEquiv := vec8EquivSplitSpace4
  map_app' v := by
    dsimp [vec8EquivSplitSpace4]
    rw [Qsplit_succ_apply 3, Qsplit_succ_apply 2, Qsplit_succ_apply 1, Qsplit_succ_apply 0,
      Qsplit_zero_apply, Q11_apply, Q11_apply, Q11_apply, Q11_apply, splitQ44_apply]
    ring

/-- Explicit algebra isomorphism `Cl44 ≃ₐ[ℝ] Clsplit 4` bridging Witt generators `Cl44Witt` to
the Bott-tower matrix model `cl44MatrixEquiv : Clsplit 4 ≃ₐ[ℝ] Mat(16, ℝ)`. -/
def cl44EquivClsplit4 : Cl44 ≃ₐ[ℝ] Clsplit 4 :=
  CliffordAlgebra.equivOfIsometry splitQ44IsometryQsplit4

theorem exists_noncomm_cl44 : ∃ a b : Cl44, a * b ≠ b * a := by
  refine ⟨e 0, f 0, fun h => ?_⟩
  have hsum : e 0 * f 0 + f 0 * e 0 = 0 := e_mul_f_add_swap 0 0
  have h2 : (2 : ℝ) • (e 0 * f 0) = 0 := by
    have hadd : e 0 * f 0 + e 0 * f 0 = 0 := by
      calc
        e 0 * f 0 + e 0 * f 0 = e 0 * f 0 + f 0 * e 0 := by rw [← h]
        _ = 0 := hsum
    simpa [two_smul] using hadd
  have hmul : e 0 * (e 0 * f 0) = f 0 := by
    rw [← mul_assoc, e_sq, one_mul]
  have hf0 : f 0 = 0 := by
    have hzero : e 0 * f 0 = 0 := (smul_eq_zero.mp h2).resolve_left (by norm_num)
    rw [← hmul, hzero, mul_zero]
  have hsq1 : (1 : Cl44) = 0 := by
    have h1 := f_sq (i := 0)
    rw [hf0, mul_zero] at h1
    simpa using h1.symm
  have hsq1 : (1 : Cl44) = 0 := by
    have h1 := f_sq (i := 0)
    rw [hf0, mul_zero] at h1
    simpa using h1.symm
  have hmat := congrArg (fun x : Cl44 => (cl44MatrixEquiv (cl44EquivClsplit4 x)) 0 0) hsq1
  simp at hmat

end Cl44AndSplitTowerIsometry

section SemiSpinorSplitTrialityKernel

/-- Sixteen-dimensional chiral semi-spinor carrier `Spinor16 = S₊ ⊕ S₋`, where each chirality
sector `Fin 8 → ℝ` carries the 8D split-octonion vector/spinor representation. -/
abbrev Spinor16 := (Fin 8 → ℝ) × (Fin 8 → ℝ)

private theorem vec8ToZornFun_add (u v : Fin 8 → ℝ) :
    vec8ToZornFun (u + v) = addZ (vec8ToZornFun u) (vec8ToZornFun v) := by
  unfold vec8ToZornFun addZ
  ext <;> simp <;> ring

private theorem vec8ToZornFun_smul (c : ℝ) (u : Fin 8 → ℝ) :
    vec8ToZornFun (c • u) = smulZ c (vec8ToZornFun u) := by
  unfold vec8ToZornFun smulZ
  ext <;> simp <;> ring

private theorem zornToVec8Fun_add (X Y : ZornCell ℝ) :
    zornToVec8Fun (addZ X Y) = zornToVec8Fun X + zornToVec8Fun Y := by
  ext i
  fin_cases i <;> simp [zornToVec8Fun, addZ] <;> ring

private theorem zornToVec8Fun_smul (c : ℝ) (X : ZornCell ℝ) :
    zornToVec8Fun (smulZ c X) = c • zornToVec8Fun X := by
  ext i
  fin_cases i <;> simp [zornToVec8Fun, smulZ] <;> ring

private theorem mulZ_add_right (V X Y : ZornCell ℝ) :
    mulZ V (addZ X Y) = addZ (mulZ V X) (mulZ V Y) := by
  rcases V with ⟨vr, vs, vx1, vx2, vx3, vy1, vy2, vy3⟩
  rcases X with ⟨xr, xs, xx1, xx2, xx3, xy1, xy2, xy3⟩
  rcases Y with ⟨yr, ys, yx1, yx2, yx3, yy1, yy2, yy3⟩
  unfold mulZ addZ
  ext <;> simp <;> ring

private theorem mulZ_smul_right (c : ℝ) (V X : ZornCell ℝ) :
    mulZ V (smulZ c X) = smulZ c (mulZ V X) := by
  rcases V with ⟨vr, vs, vx1, vx2, vx3, vy1, vy2, vy3⟩
  rcases X with ⟨xr, xs, xx1, xx2, xx3, xy1, xy2, xy3⟩
  unfold mulZ smulZ
  ext <;> simp <;> ring

/-- Linear left-multiplication operator `s ↦ V * s` on an 8D split-octonion spinor sector. -/
def leftMulMap (V : ZornCell ℝ) : (Fin 8 → ℝ) →ₗ[ℝ] (Fin 8 → ℝ) where
  toFun s := zornToVec8Fun (mulZ V (vec8ToZornFun s))
  map_add' s₁ s₂ := by
    simp only [vec8ToZornFun_add, mulZ_add_right, zornToVec8Fun_add]
  map_smul' c s := by
    simp only [vec8ToZornFun_smul, mulZ_smul_right, zornToVec8Fun_smul, RingHom.id_apply]

theorem leftMulMap_apply (V : ZornCell ℝ) (s : Fin 8 → ℝ) :
    leftMulMap V s = zornToVec8Fun (mulZ V (vec8ToZornFun s)) :=
  rfl

theorem leftMulMap_conjZ_comp (V : ZornCell ℝ) :
    (leftMulMap (conjZ V)).comp (leftMulMap V) = (detZ V) • (LinearMap.id : (Fin 8 → ℝ) →ₗ[ℝ] _) := by
  refine LinearMap.ext fun s => funext fun i => ?_
  simp only [LinearMap.comp_apply, leftMulMap_apply, vec8ToZornFun_zornToVec8Fun,
    mulZ_conjZ_left_cancel, zornToVec8Fun_smul, LinearMap.smul_apply, LinearMap.id_apply,
    Pi.smul_apply, smul_eq_mul, zornToVec8Fun_vec8ToZornFun]

theorem leftMulMap_comp_conjZ (V : ZornCell ℝ) :
    (leftMulMap V).comp (leftMulMap (conjZ V)) = (detZ V) • (LinearMap.id : (Fin 8 → ℝ) →ₗ[ℝ] _) := by
  refine LinearMap.ext fun s => funext fun i => ?_
  simp only [LinearMap.comp_apply, leftMulMap_apply, vec8ToZornFun_zornToVec8Fun,
    mulZ_left_conjZ_cancel, zornToVec8Fun_smul, LinearMap.smul_apply, LinearMap.id_apply,
    Pi.smul_apply, smul_eq_mul, zornToVec8Fun_vec8ToZornFun]

/-- Chiral grading involution `ε (s₊, s₋) = (s₊, -s₋)` on `Spinor16`. -/
def spinorChiralInvolution : Spinor16 →ₗ[ℝ] Spinor16 where
  toFun p := (p.1, -p.2)
  map_add' p q := by ext <;> simp [add_comm]
  map_smul' c p := by ext <;> simp

@[simp]
theorem spinorChiralInvolution_apply (p : Spinor16) :
    spinorChiralInvolution p = (p.1, -p.2) :=
  rfl

/-- Positive semi-spinor Peirce projector `P_+ (s₊, s₋) = (s₊, 0)`. -/
def spinorProjPlus : Spinor16 →ₗ[ℝ] Spinor16 where
  toFun p := (p.1, 0)
  map_add' p q := by ext <;> simp
  map_smul' c p := by ext <;> simp

@[simp]
theorem spinorProjPlus_apply (p : Spinor16) :
    spinorProjPlus p = (p.1, 0) :=
  rfl

/-- Negative semi-spinor Peirce projector `P_- (s₊, s₋) = (0, s₋)`. -/
def spinorProjMinus : Spinor16 →ₗ[ℝ] Spinor16 where
  toFun p := (0, p.2)
  map_add' p q := by ext <;> simp
  map_smul' c p := by ext <;> simp

@[simp]
theorem spinorProjMinus_apply (p : Spinor16) :
    spinorProjMinus p = (0, p.2) :=
  rfl

/-- Off-diagonal transfer `S₊ → S₋` (`vector` taking left-chiral spinor `+` into right `-`). -/
def cl44VectorToRight (V : ZornCell ℝ) : Spinor16 →ₗ[ℝ] Spinor16 where
  toFun p := (leftMulMap (conjZ V) p.2, 0)
  map_add' p q := by ext <;> simp [map_add]
  map_smul' c p := by ext <;> simp [map_smul]

@[simp]
theorem cl44VectorToRight_apply (V : ZornCell ℝ) (p : Spinor16) :
    cl44VectorToRight V p = (leftMulMap (conjZ V) p.2, 0) :=
  rfl

/-- Off-diagonal transfer `S₋ → S₊` (`vector` taking right-chiral spinor `-` into left `+`). -/
def cl44VectorToLeft (V : ZornCell ℝ) : Spinor16 →ₗ[ℝ] Spinor16 where
  toFun p := (0, leftMulMap V p.1)
  map_add' p q := by ext <;> simp [map_add]
  map_smul' c p := by ext <;> simp [map_smul]

@[simp]
theorem cl44VectorToLeft_apply (V : ZornCell ℝ) (p : Spinor16) :
    cl44VectorToLeft V p = (0, leftMulMap V p.1) :=
  rfl

/-- Full split-`Cl(4,4)` vector Dirac action `D_V = Q_L(V) + Q_R(V)` on `Spinor16`. -/
def cl44DiracOp (V : ZornCell ℝ) : Spinor16 →ₗ[ℝ] Spinor16 :=
  cl44VectorToLeft V + cl44VectorToRight V

@[simp]
theorem cl44DiracOp_apply (V : ZornCell ℝ) (p : Spinor16) :
    cl44DiracOp V p = (leftMulMap (conjZ V) p.2, leftMulMap V p.1) := by
  simp [cl44DiracOp]

theorem cl44VectorToLeft_nilpotent (V : ZornCell ℝ) :
    (cl44VectorToLeft V).comp (cl44VectorToLeft V) = 0 := by
  refine LinearMap.ext fun p => ?_
  simp

theorem cl44VectorToRight_nilpotent (V : ZornCell ℝ) :
    (cl44VectorToRight V).comp (cl44VectorToRight V) = 0 := by
  refine LinearMap.ext fun p => ?_
  simp

/-- **Split-Clifford Dirac Square Law on `Spinor16`:**
`cl44DiracOp V` satisfies `(D_V)² = detZ(V) • id = splitQ44(zornToVec8Fun V) • id` for every
8D Zorn vector `V`. -/
theorem cl44DiracOp_sq (V : ZornCell ℝ) :
    (cl44DiracOp V).comp (cl44DiracOp V) = detZ V • (LinearMap.id : Spinor16 →ₗ[ℝ] Spinor16) := by
  refine LinearMap.ext fun ⟨sp, sm⟩ => Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · have h1 := congrArg (fun f : (Fin 8 → ℝ) →ₗ[ℝ] (Fin 8 → ℝ) => f sp i)
      (leftMulMap_conjZ_comp V)
    simpa [LinearMap.comp_apply] using h1
  · have h2 := congrArg (fun f : (Fin 8 → ℝ) →ₗ[ℝ] (Fin 8 → ℝ) => f sm i)
      (leftMulMap_comp_conjZ V)
    simpa [LinearMap.comp_apply] using h2

theorem cl44DiracOp_anticomm_chiral (V : ZornCell ℝ) :
    (cl44DiracOp V).comp spinorChiralInvolution = -(spinorChiralInvolution.comp (cl44DiracOp V)) := by
  refine LinearMap.ext fun ⟨sp, sm⟩ => Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
    simp [LinearMap.comp_apply]

/-- Canonical `RealMajoranaCore` carried by `Spinor16 = S₊ ⊕ S₋` for any unit-norm vector
`detZ V = 1`. -/
def cl44SpinorCore (V : ZornCell ℝ) (hV : detZ V = 1) : RealMajoranaCore where
  V := Spinor16
  J := cl44DiracOp V
  eps := spinorChiralInvolution
  Pi := spinorChiralInvolution
  J_sq := by
    rw [cl44DiracOp_sq, hV, one_smul]
  eps_sq := by
    refine LinearMap.ext fun ⟨sp, sm⟩ => Prod.ext ?_ ?_ <;> simp
  Pi_sq := by
    refine LinearMap.ext fun ⟨sp, sm⟩ => Prod.ext ?_ ?_ <;> simp
  J_eps_anticomm := cl44DiracOp_anticomm_chiral V

private theorem spinorProjPlus_comp_self :
    spinorProjPlus.comp spinorProjPlus = spinorProjPlus := by
  refine LinearMap.ext fun ⟨sp, sm⟩ => Prod.ext ?_ ?_ <;> simp [LinearMap.comp_apply]

private theorem spinorProjMinus_comp_self :
    spinorProjMinus.comp spinorProjMinus = spinorProjMinus := by
  refine LinearMap.ext fun ⟨sp, sm⟩ => Prod.ext ?_ ?_ <;> simp [LinearMap.comp_apply]

private theorem spinorProjPlus_comp_minus :
    spinorProjPlus.comp spinorProjMinus = 0 := by
  refine LinearMap.ext fun ⟨sp, sm⟩ => Prod.ext ?_ ?_ <;>
    simp [LinearMap.comp_apply, LinearMap.zero_apply]

private theorem spinorProjMinus_comp_plus :
    spinorProjMinus.comp spinorProjPlus = 0 := by
  refine LinearMap.ext fun ⟨sp, sm⟩ => Prod.ext ?_ ?_ <;>
    simp [LinearMap.comp_apply, LinearMap.zero_apply]

private theorem spinorProjPlus_add_minus :
    spinorProjPlus + spinorProjMinus = (LinearMap.id : Spinor16 →ₗ[ℝ] Spinor16) := by
  refine LinearMap.ext fun ⟨sp, sm⟩ => Prod.ext ?_ ?_ <;>
    simp [LinearMap.add_apply, LinearMap.id_apply]

private theorem spinorProjPlus_comm_chiral :
    spinorProjPlus.comp spinorChiralInvolution = spinorChiralInvolution.comp spinorProjPlus := by
  refine LinearMap.ext fun ⟨sp, sm⟩ => Prod.ext ?_ ?_ <;> simp [LinearMap.comp_apply]

private theorem spinorProjMinus_comm_chiral :
    spinorProjMinus.comp spinorChiralInvolution = spinorChiralInvolution.comp spinorProjMinus := by
  refine LinearMap.ext fun ⟨sp, sm⟩ => Prod.ext ?_ ?_ <;> simp [LinearMap.comp_apply]

private theorem cl44VectorToRight_comp_left (V : ZornCell ℝ) (hV : detZ V = 1) :
    (cl44VectorToRight V).comp (cl44VectorToLeft V) = spinorProjPlus := by
  refine LinearMap.ext fun ⟨sp, sm⟩ => Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · have h := congrArg (fun f : (Fin 8 → ℝ) →ₗ[ℝ] (Fin 8 → ℝ) => f sp i)
      (leftMulMap_conjZ_comp V)
    simpa [LinearMap.comp_apply, hV] using h
  · simp [LinearMap.comp_apply]

private theorem cl44VectorToLeft_comp_right (V : ZornCell ℝ) (hV : detZ V = 1) :
    (cl44VectorToLeft V).comp (cl44VectorToRight V) = spinorProjMinus := by
  refine LinearMap.ext fun ⟨sp, sm⟩ => Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · simp [LinearMap.comp_apply]
  · have h := congrArg (fun f : (Fin 8 → ℝ) →ₗ[ℝ] (Fin 8 → ℝ) => f sm i)
      (leftMulMap_comp_conjZ V)
    simpa [LinearMap.comp_apply, hV] using h

/-- Split chiral semi-spinor `Polarization` on `cl44SpinorCore V hV`. -/
def cl44SpinorPolarization (V : ZornCell ℝ) (hV : detZ V = 1) :
    Polarization (cl44SpinorCore V hV) where
  Pplus := spinorProjPlus
  Pminus := spinorProjMinus
  plus_idem := spinorProjPlus_comp_self
  minus_idem := spinorProjMinus_comp_self
  cross₁ := spinorProjPlus_comp_minus
  cross₂ := spinorProjMinus_comp_plus
  sum_id := spinorProjPlus_add_minus
  comm_Pi_plus := spinorProjPlus_comm_chiral
  comm_Pi_minus := spinorProjMinus_comm_chiral

/-- **Concrete `Cl(4,4)` Semi-Spinor Triality Kernel:**
Realizes `Quantum.SplitTrialityKernel` on `Spinor16 = S₊ ⊕ S₋` with Zorn off-diagonal
vector–spinor transfer maps `cl44VectorToLeft V` and `cl44VectorToRight V`. -/
def cl44SplitTrialityKernel (V : ZornCell ℝ) (hV : detZ V = 1) : SplitTrialityKernel where
  core := cl44SpinorCore V hV
  polarization := cl44SpinorPolarization V hV
  vectorToLeftSpinor := cl44VectorToLeft V
  vectorToRightSpinor := cl44VectorToRight V
  left_nilpotent := cl44VectorToLeft_nilpotent V
  right_nilpotent := cl44VectorToRight_nilpotent V
  right_comp_left_eq_plus := cl44VectorToRight_comp_left V hV
  left_comp_right_eq_minus := cl44VectorToLeft_comp_right V hV

theorem cl44_trialitySupercharge_eq_dirac (V : ZornCell ℝ) (hV : detZ V = 1) :
    (cl44SplitTrialityKernel V hV).trialitySupercharge = cl44DiracOp V :=
  rfl

theorem cl44_diracSquare_eq_id (V : ZornCell ℝ) (hV : detZ V = 1) :
    (cl44SplitTrialityKernel V hV).informationalDiracSquare = LinearMap.id :=
  SplitTrialityKernel.informationalDiracSquare_eq_id (cl44SplitTrialityKernel V hV)

/-- Explicit non-commutativity witness in the `Spinor16` endomorphism ring (`ε` anticommutes
with `D_{oneZ}` and `D_{oneZ} ≠ 0`). -/
theorem exists_noncomm_spinor16 :
    ∃ A B : Spinor16 →ₗ[ℝ] Spinor16, A.comp B ≠ B.comp A := by
  refine ⟨cl44DiracOp oneZ, spinorChiralInvolution, fun h => ?_⟩
  let v0 : Spinor16 := (fun _ => 1, fun _ => 0)
  have hv := congrArg (fun f : Spinor16 →ₗ[ℝ] Spinor16 => (f v0).2 0) h
  have hr : ∀ X : ZornCell ℝ, mulZ oneZ X = X := oneZ_mulZ
  simp only [LinearMap.comp_apply, cl44DiracOp, cl44VectorToLeft, cl44VectorToRight,
    spinorChiralInvolution, LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk,
    leftMulMap_apply, hr, zornToVec8Fun_vec8ToZornFun, v0] at hv
  norm_num [map_zero] at hv

end SemiSpinorSplitTrialityKernel

end InfoGeometry.Clifford.Cl44SpinTriality
