/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Split-Signature Witt Quadratic Forms, Sheet Swaps, and Alternating Shears

Pure-mathematics formalization of:
1. The hyperbolic Witt quadratic form `wittQuad n w = ∑ r, n r * w r` and its
   associated symmetric bilinear form `wittBilin` over any commutative ring `R`,
   including `witt_bilin_self_eq_two_mul_quad` and `witt_bilin_symm`.
2. Orthogonal symmetries and single-axis updates: global sheet swap
   `witt_quad_sheet_swap`, single-axis swap `witt_quad_axis_swap`, single-axis
   translations `witt_quad_hop_n` / `witt_quad_hop_w` / `witt_quad_isotropic_hop_n`,
   and the split-signature `(d, d)` diagonal identity `witt_to_split_signature`.
3. Skew-symmetric / alternating matrix shears `(n, w) ↦ (n + B w, w)`:
   - over any commutative ring `R` assuming explicit alternating conditions
     `∀ i, B i i = 0` and `∀ i j, B j i = -B i j` (`witt_quad_b_shear_alternating`),
   - specialized to `ZMod m` (`witt_quad_b_shear_zmod`, covering even moduli where
     `k = -k` admits nonzero solutions) and to `ℤ` (`witt_quad_b_shear_int`),
   - together with the square-zero radical decomposition `shearRadical` / `wittShear`
     and modular quotient descent `witt_quad_b_shear_cast`.
-/

set_option autoImplicit false

namespace InfoGeometry.PureMath.NarainBitwordLattice

section WittForm

variable {R : Type*} [CommRing R] {d : ℕ}

/-- Witt quadratic form `Q(n, w) = ∑ r, n r * w r` on `R^d × R^d`. -/
def wittQuad (n w : Fin d → R) : R :=
  ∑ r : Fin d, n r * w r

/-- Associated symmetric bilinear form
    `B((n, w), (n', w')) = ∑ r, (n r * w' r + w r * n' r)`. -/
def wittBilin (n w n' w' : Fin d → R) : R :=
  ∑ r : Fin d, (n r * w' r + w r * n' r)

/-- Exact evenness identity `B(v, v) = 2 Q(v)` (over `ℤ`, every lattice norm is even). -/
theorem witt_bilin_self_eq_two_mul_quad (n w : Fin d → R) :
    wittBilin n w n w = 2 * wittQuad n w := by
  dsimp [wittBilin, wittQuad]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  ring

/-- Symmetry of the associated bilinear form. -/
theorem witt_bilin_symm (n w n' w' : Fin d → R) :
    wittBilin n w n' w' = wittBilin n' w' n w := by
  dsimp [wittBilin]
  refine Finset.sum_congr rfl fun r _ => ?_
  ring

/-- Global sheet-swap invariance `Q(w, n) = Q(n, w)` (exact `O(d, d; R)` involution). -/
theorem witt_quad_sheet_swap (n w : Fin d → R) :
    wittQuad w n = wittQuad n w := by
  dsimp [wittQuad]
  refine Finset.sum_congr rfl fun r _ => mul_comm _ _

/-- Single-axis swap `(n_r, w_r) ↦ (w_r, n_r)` on the first sheet. -/
def axisSwapN (r : Fin d) (n w : Fin d → R) : Fin d → R :=
  fun i => if i = r then w i else n i

/-- Single-axis swap `(n_r, w_r) ↦ (w_r, n_r)` on the second sheet. -/
def axisSwapW (r : Fin d) (n w : Fin d → R) : Fin d → R :=
  fun i => if i = r then n i else w i

/-- Single-axis swap preserves the Witt quadratic form. -/
theorem witt_quad_axis_swap (r : Fin d) (n w : Fin d → R) :
    wittQuad (axisSwapN r n w) (axisSwapW r n w) = wittQuad n w := by
  dsimp [wittQuad, axisSwapN, axisSwapW]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i = r
  · simp [hi, mul_comm]
  · simp [hi]

/-- Exact update of `Q` under a single-axis translation `n_r ↦ n_r + c`. -/
theorem witt_quad_hop_n (r : Fin d) (c : R) (n w : Fin d → R) :
    wittQuad (Function.update n r (n r + c)) w = wittQuad n w + c * w r := by
  dsimp [wittQuad]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
  have hrest : ∑ i ∈ Finset.univ.erase r, Function.update n r (n r + c) i * w i =
      ∑ i ∈ Finset.univ.erase r, n i * w i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [Function.update_self, hrest]
  ring

/-- Exact update of `Q` under a single-axis translation `w_r ↦ w_r + c`. -/
theorem witt_quad_hop_w (r : Fin d) (c : R) (n w : Fin d → R) :
    wittQuad n (Function.update w r (w r + c)) = wittQuad n w + c * n r := by
  rw [← witt_quad_sheet_swap, witt_quad_hop_n, witt_quad_sheet_swap]

/-- Isotropic translation: whenever `w r = 0`, any translation along `n r` preserves `Q`. -/
theorem witt_quad_isotropic_hop_n (r : Fin d) (c : R) (n w : Fin d → R) (hw : w r = 0) :
    wittQuad (Function.update n r (n r + c)) w = wittQuad n w := by
  rw [witt_quad_hop_n, hw, mul_zero, add_zero]

/-- Exact equivalence between the Witt form `n · w` and the split-signature `(d, d)`
    diagonal form `‖p₊‖² - ‖p₋‖²` under `(p₊, p₋) = (n + w, n - w)`. -/
theorem witt_to_split_signature (n w : Fin d → R) :
    (∑ r : Fin d, (n r + w r) ^ 2) - (∑ r : Fin d, (n r - w r) ^ 2) =
      4 * wittQuad n w := by
  dsimp [wittQuad]
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  ring

end WittForm

section AlternatingAndIntegerBShear

variable {d : ℕ}

/-- Exact `O(d, d; R)` invariance under any alternating matrix shear
    `(n, w) ↦ (n + B w, w)` over an arbitrary commutative ring `R`.
    Requires explicit diagonal vanishing `∀ i, B i i = 0` alongside
    `∀ i j, B j i = -B i j` (needed in characteristic 2 and even `ZMod m`). -/
theorem witt_quad_b_shear_alternating {R : Type*} [CommRing R]
    (B : Matrix (Fin d) (Fin d) R)
    (hdiag : ∀ i, B i i = 0) (hskew : ∀ i j, B j i = -B i j)
    (n w : Fin d → R) :
    wittQuad (n + B.mulVec w) w = wittQuad n w := by
  have hzero : ∑ i : Fin d, B.mulVec w i * w i = 0 := by
    have hexpand : ∑ i : Fin d, B.mulVec w i * w i =
        ∑ i : Fin d, ∑ j : Fin d, B i j * w j * w i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Matrix.mulVec, dotProduct, Finset.sum_mul]
    rw [hexpand]
    set f : Fin d → Fin d → R := fun i j => B i j * w j * w i
    have hf_diag : ∀ i, f i i = 0 := fun i => by simp [f, hdiag i]
    have hf_skew : ∀ i j, f j i = -f i j := fun i j => by
      dsimp [f]
      rw [hskew i j]
      ring
    have hsplit : ∑ i : Fin d, ∑ j : Fin d, f i j =
        (∑ i : Fin d, ∑ j : Fin d, if i < j then f i j else 0) +
          (∑ i : Fin d, ∑ j : Fin d, if j < i then f i j else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rcases lt_trichotomy i j with hij | rfl | hji
      · simp [hij, not_lt.mpr (le_of_lt hij)]
      · simp [hf_diag]
      · simp [hji, not_lt.mpr (le_of_lt hji)]
    have hneg : (∑ i : Fin d, ∑ j : Fin d, if j < i then f i j else 0) =
        -(∑ i : Fin d, ∑ j : Fin d, if i < j then f i j else 0) := by
      rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i < j
      · simp [hij, hf_skew i j]
      · simp [hij]
    rw [hsplit, hneg, add_neg_cancel]
  dsimp [wittQuad]
  calc ∑ r : Fin d, (n + B.mulVec w) r * w r
      = (∑ r : Fin d, n r * w r) + (∑ r : Fin d, B.mulVec w r * w r) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ => ?_
          simp [add_mul]
    _ = ∑ r : Fin d, n r * w r := by rw [hzero, add_zero]

/-- Modular quotient invariance over `ZMod m` for an explicitly alternating matrix `B`. -/
theorem witt_quad_b_shear_zmod (m : ℕ) (B : Matrix (Fin d) (Fin d) (ZMod m))
    (hdiag : ∀ i, B i i = 0) (hskew : ∀ i j, B j i = -B i j)
    (n w : Fin d → ZMod m) :
    wittQuad (n + B.mulVec w) w = wittQuad n w :=
  witt_quad_b_shear_alternating B hdiag hskew n w

/-- Exact `O(d, d; ℤ)` invariance under any skew-symmetric integer `B`-shear
    `(n, w) ↦ (n + B w, w)` (an index-2 unipotent transformation `I + N_B`, `N_B² = 0`). -/
theorem witt_quad_b_shear_int (B : Matrix (Fin d) (Fin d) ℤ)
    (hB : ∀ i j, B j i = -B i j) (n w : Fin d → ℤ) :
    wittQuad (n + B.mulVec w) w = wittQuad n w := by
  have hdiag : ∀ i, B i i = 0 := fun i => by
    have hii := hB i i
    omega
  exact witt_quad_b_shear_alternating B hdiag hB n w

end AlternatingAndIntegerBShear

section ShearOperator

variable {d : ℕ}

/-- The square-zero part of a Witt shear, acting on the product module. -/
def shearRadical (B : Matrix (Fin d) (Fin d) ℤ)
    (x : (Fin d → ℤ) × (Fin d → ℤ)) : (Fin d → ℤ) × (Fin d → ℤ) :=
  (B.mulVec x.2, 0)

/-- The linear shear `(n, w) ↦ (n + B w, w)`. -/
def wittShear (B : Matrix (Fin d) (Fin d) ℤ)
    (x : (Fin d → ℤ) × (Fin d → ℤ)) : (Fin d → ℤ) × (Fin d → ℤ) :=
  (x.1 + B.mulVec x.2, x.2)

/-- The shear radical is square-zero for every matrix `B`; skewness is not needed. -/
theorem shear_radical_sq (B : Matrix (Fin d) (Fin d) ℤ)
    (x : (Fin d → ℤ) × (Fin d → ℤ)) :
    shearRadical B (shearRadical B x) = (0, 0) := by
  rcases x with ⟨n, w⟩
  simp [shearRadical]

/-- The shear is the identity plus its square-zero radical. -/
theorem witt_shear_eq_id_add_radical (B : Matrix (Fin d) (Fin d) ℤ)
    (x : (Fin d → ℤ) × (Fin d → ℤ)) :
    wittShear B x = x + shearRadical B x := by
  rcases x with ⟨n, w⟩
  simp [wittShear, shearRadical]

/-- The integer Witt invariant descends to every modular quotient after an
    integer skew shear. -/
theorem witt_quad_b_shear_cast (m : ℕ) (B : Matrix (Fin d) (Fin d) ℤ)
    (hB : ∀ i j, B j i = -B i j) (n w : Fin d → ℤ) :
    ((wittQuad (n + B.mulVec w) w : ℤ) : ZMod m) = ((wittQuad n w : ℤ) : ZMod m) :=
  congrArg (fun z : ℤ => (z : ZMod m)) (witt_quad_b_shear_int B hB n w)

end ShearOperator

end InfoGeometry.PureMath.NarainBitwordLattice
