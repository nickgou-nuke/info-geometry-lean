/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
import InfoGeometry.Synthesis.CantorBitwordLattice
import InfoGeometry.PureMath.ProfiniteDyadicNarainCantorBridge

/-!
# Narain Bitword Lattice, Witt-Shear Matrices, and Profinite / 2-Adic Descent (Bridges A & C)

Synthesis owner module for `MathArchetypes.NarainBitwordLattice`:

## Epistemic Boundary (Bucket 1/2 vs. Bucket 3)
* **Bucket 1 (Kernel-Certified Mathematical Theorems):**
  1. Witt quadratic/bilinear forms over commutative rings, `O(d, d; ℤ)` skew-shear invariance,
     modular quotient descent (`wittQuad_Bshear_alternating`, `wittQuad_Bshear_zmod`), and
     the doubled 24D quadratic form `doubledLeechQuad`.
  2. Explicit `(d * 2) × (d * 2)` Witt-basis shear matrices `wittShearRadicalMat B` (`N^2 = 0`)
     and `wittBShearMat B = 1 + wittShearRadicalMat B ∈ SplitOrthogonalZ d`, modular square-zero
     descent `wittShearRadicalMat_mod_sq`, and profinite inverse-limit descent
     `wittBShear_descends_to_profinite`.
  3. Bridge C connection via `2 * d`-lane dilated arithmetic (`narainElementaryBShearWord`),
     exact `ZMod (2 ^ b)` Witt-form preservation, and `2`-adic prefix-truncation compatibility.
* **Bucket 2 (Finite-Precision / Fixed-Width Execution):**
  Signed two's-complement bitword packing and verified invariants in Julia (`NarainBitwordLattice.jl`).
* **Bucket 3 (Explicitly Excluded):**
  No physical claim of solving 4D LQCD sign problems, fermion doubling, QCD confinement,
  quantum gravity, infinite-dimensional CFT/string dualities, or unmeasured speedups.
-/

set_option autoImplicit false

namespace MathArchetypes.NarainBitwordLattice

open scoped BigOperators

section WittForm

variable {R : Type*} [CommRing R] {d : ℕ}

/-- Witt quadratic form `Q(n, w) = ∑ r, n r * w r` on `R^d × R^d`. -/
def wittQuad (n w : Fin d → R) : R :=
  ∑ r : Fin d, n r * w r

/-- Associated symmetric bilinear form `B((n,w), (n',w')) = ∑ r, (n r * w' r + w r * n' r)`. -/
def wittBilin (n w n' w' : Fin d → R) : R :=
  ∑ r : Fin d, (n r * w' r + w r * n' r)

/-- Exact evenness identity `B(v, v) = 2 Q(v)` (over `ℤ`, every lattice norm is even). -/
theorem wittBilin_self_eq_two_mul_quad (n w : Fin d → R) :
    wittBilin n w n w = 2 * wittQuad n w := by
  dsimp [wittBilin, wittQuad]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  ring

theorem wittBilin_symm (n w n' w' : Fin d → R) :
    wittBilin n w n' w' = wittBilin n' w' n w := by
  dsimp [wittBilin]
  refine Finset.sum_congr rfl fun r _ => ?_
  ring

/-- Global sheet-swap invariance `Q(w, n) = Q(n, w)` (exact `O(d, d; R)` involution). -/
theorem wittQuad_sheetSwap (n w : Fin d → R) :
    wittQuad w n = wittQuad n w := by
  dsimp [wittQuad]
  refine Finset.sum_congr rfl fun r _ => mul_comm _ _

/-- Single-axis swap `(n_r, w_r) ↦ (w_r, n_r)` generating `(ℤ/2ℤ)^d ⊂ O(d, d; R)`. -/
def axisSwapN (r : Fin d) (n w : Fin d → R) : Fin d → R :=
  fun i => if i = r then w i else n i

def axisSwapW (r : Fin d) (n w : Fin d → R) : Fin d → R :=
  fun i => if i = r then n i else w i

theorem wittQuad_axisSwap (r : Fin d) (n w : Fin d → R) :
    wittQuad (axisSwapN r n w) (axisSwapW r n w) = wittQuad n w := by
  dsimp [wittQuad, axisSwapN, axisSwapW]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i = r
  · simp [hi, mul_comm]
  · simp [hi]

/-- Exact update of `Q` under a single-axis hop `n_r ↦ n_r + c`. -/
theorem wittQuad_hop_n (r : Fin d) (c : R) (n w : Fin d → R) :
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

/-- Exact update of `Q` under a single-axis hop `w_r ↦ w_r + c`. -/
theorem wittQuad_hop_w (r : Fin d) (c : R) (n w : Fin d → R) :
    wittQuad n (Function.update w r (w r + c)) = wittQuad n w + c * n r := by
  rw [← wittQuad_sheetSwap, wittQuad_hop_n, wittQuad_sheetSwap]

/-- Isotropic hopping: whenever `w r = 0`, any hop along `n r` preserves `Q(n, w)`. -/
theorem wittQuad_isotropic_hop_n (r : Fin d) (c : R) (n w : Fin d → R) (hw : w r = 0) :
    wittQuad (Function.update n r (n r + c)) w = wittQuad n w := by
  rw [wittQuad_hop_n, hw, mul_zero, add_zero]

/-- Exact equivalence between the Witt form `n · w` and the split-signature `(d, d)`
    diagonal form `‖p_L‖² - ‖p_R‖²` under `(p_L, p_R) = (n + w, n - w)`. -/
theorem witt_to_split_signature (n w : Fin d → R) :
    (∑ r : Fin d, (n r + w r) ^ 2) - (∑ r : Fin d, (n r - w r) ^ 2) =
      4 * wittQuad n w := by
  dsimp [wittQuad]
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  ring

end WittForm

section IntegerBShear

variable {d : ℕ}

/-- Exact `O(d, d; ℤ)` invariance under any skew-symmetric integer `B`-shear
    `(n, w) ↦ (n + B w, w)` (an index-2 unipotent transformation `I + N_B`, `N_B² = 0`). -/
theorem wittQuad_Bshear_int (B : Matrix (Fin d) (Fin d) ℤ)
    (hB : ∀ i j, B j i = -B i j) (n w : Fin d → ℤ) :
    wittQuad (n + B.mulVec w) w = wittQuad n w := by
  have hzero : ∑ i : Fin d, B.mulVec w i * w i = 0 := by
    have hexpand : ∑ i : Fin d, B.mulVec w i * w i =
        ∑ i : Fin d, ∑ j : Fin d, B i j * w j * w i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Matrix.mulVec, dotProduct, Finset.sum_mul]
    have hswap : (∑ i : Fin d, ∑ j : Fin d, B i j * w j * w i) =
        -(∑ i : Fin d, ∑ j : Fin d, B i j * w j * w i) := by
      calc (∑ i : Fin d, ∑ j : Fin d, B i j * w j * w i)
          = ∑ j : Fin d, ∑ i : Fin d, B i j * w j * w i := Finset.sum_comm
        _ = ∑ j : Fin d, ∑ i : Fin d, (-B j i) * w j * w i := by
              refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
              rw [hB j i]
        _ = -(∑ j : Fin d, ∑ i : Fin d, B j i * w i * w j) := by
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun i _ => ?_
              ring
        _ = -(∑ i : Fin d, ∑ j : Fin d, B i j * w j * w i) := by
              rw [Finset.sum_comm]
    rw [hexpand]
    linarith
  dsimp [wittQuad]
  calc ∑ r : Fin d, (n + B.mulVec w) r * w r
      = (∑ r : Fin d, n r * w r) + (∑ r : Fin d, B.mulVec w r * w r) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ => ?_
          simp [add_mul]
    _ = ∑ r : Fin d, n r * w r := by rw [hzero, add_zero]

end IntegerBShear

section ShearOperator

variable {d : ℕ}

/-- The square-zero part of a Witt shear, acting on the product module. -/
def shearRadical (B : Matrix (Fin d) (Fin d) ℤ)
    (x : (Fin d → ℤ) × (Fin d → ℤ)) : (Fin d → ℤ) × (Fin d → ℤ) :=
  (B.mulVec x.2, 0)

/-- The linear shear `(n,w) ↦ (n + B w,w)`. -/
def wittShear (B : Matrix (Fin d) (Fin d) ℤ)
    (x : (Fin d → ℤ) × (Fin d → ℤ)) : (Fin d → ℤ) × (Fin d → ℤ) :=
  (x.1 + B.mulVec x.2, x.2)

/-- The shear radical is square-zero for every matrix `B`; skewness is not needed. -/
theorem shearRadical_sq (B : Matrix (Fin d) (Fin d) ℤ)
    (x : (Fin d → ℤ) × (Fin d → ℤ)) :
    shearRadical B (shearRadical B x) = (0, 0) := by
  rcases x with ⟨n, w⟩
  simp [shearRadical]

/-- The shear is the identity plus its square-zero radical. -/
theorem wittShear_eq_id_add_radical (B : Matrix (Fin d) (Fin d) ℤ)
    (x : (Fin d → ℤ) × (Fin d → ℤ)) :
    wittShear B x = x + shearRadical B x := by
  rcases x with ⟨n, w⟩
  simp [wittShear, shearRadical]

/-- The integer Witt invariant descends to every modular quotient after an
integer skew shear. This is the precise quotient statement relevant to
fixed-width lanes; it does not claim signed representatives preserve the
unbounded integer value across overflow. -/
theorem wittQuad_Bshear_cast (m : ℕ) (B : Matrix (Fin d) (Fin d) ℤ)
    (hB : ∀ i j, B j i = -B i j) (n w : Fin d → ℤ) :
    ((wittQuad (n + B.mulVec w) w : ℤ) : ZMod m) = ((wittQuad n w : ℤ) : ZMod m) := by
  exact congrArg (fun z : ℤ => (z : ZMod m)) (wittQuad_Bshear_int B hB n w)

end ShearOperator

section WittDoubledLeech

/-- Witt quadratic form on a doubled 24-dimensional lattice `Λ₂₄ ⊕ Λ₂₄*`
    with Gram matrix `L : Matrix (Fin 24) (Fin 24) ℤ`: `Q(n, w) = nᵀ L w`. -/
def doubledLeechQuad (L : Matrix (Fin 24) (Fin 24) ℤ) (n w : Fin 24 → ℤ) : ℤ :=
  ∑ i : Fin 24, ∑ j : Fin 24, n i * L i j * w j

/-- Associated symmetric bilinear form `B((n, w), (n', w')) = nᵀ L w' + wᵀ L n'`. -/
def doubledLeechBilin (L : Matrix (Fin 24) (Fin 24) ℤ) (n w n' w' : Fin 24 → ℤ) : ℤ :=
  doubledLeechQuad L n w' + doubledLeechQuad L n' w

/-- Evenness: `B(v, v) = 2 Q(v)` for any Gram matrix `L`. -/
theorem doubledLeech_is_even (L : Matrix (Fin 24) (Fin 24) ℤ) (n w : Fin 24 → ℤ) :
    doubledLeechBilin L n w n w = 2 * doubledLeechQuad L n w := by
  dsimp [doubledLeechBilin]
  exact (two_mul _).symm

/-- Sheet-swap symmetry: for symmetric `L`, swapping `n ↔ w` preserves `Q`. -/
theorem doubledLeech_sheetSwap (L : Matrix (Fin 24) (Fin 24) ℤ)
    (hL : ∀ i j, L j i = L i j) (n w : Fin 24 → ℤ) :
    doubledLeechQuad L w n = doubledLeechQuad L n w := by
  dsimp [doubledLeechQuad]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hL i j]
  ac_rfl

/-- Skew `B`-shear invariance: `(n, w) ↦ (n + B w, w)` preserves `Q` whenever `B w · L w = 0`. -/
theorem doubledLeech_Bshear (L B : Matrix (Fin 24) (Fin 24) ℤ)
    (h_skew : ∀ w : Fin 24 → ℤ, (∑ i : Fin 24, ∑ j : Fin 24, B.mulVec w i * L i j * w j) = 0)
    (n w : Fin 24 → ℤ) :
    doubledLeechQuad L (n + B.mulVec w) w = doubledLeechQuad L n w := by
  dsimp [doubledLeechQuad]
  calc (∑ i : Fin 24, ∑ j : Fin 24, (n + B.mulVec w) i * L i j * w j)
      = (∑ i : Fin 24, ∑ j : Fin 24, (n i * L i j * w j + B.mulVec w i * L i j * w j)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [Pi.add_apply, add_mul]
    _ = (∑ i : Fin 24, ∑ j : Fin 24, n i * L i j * w j) +
        (∑ i : Fin 24, ∑ j : Fin 24, B.mulVec w i * L i j * w j) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_add_distrib]
    _ = (∑ i : Fin 24, ∑ j : Fin 24, n i * L i j * w j) + 0 := by rw [h_skew w]
    _ = doubledLeechQuad L n w := by simp [doubledLeechQuad]

end WittDoubledLeech

section BridgeAWittShearMatrices

open Matrix

/-- General alternating `B`-shear invariance over any commutative ring `R`
    (valid in all characteristics, including characteristic `2`, via `hdiag`). -/
theorem wittQuad_Bshear_alternating {R : Type*} [CommRing R] {d : ℕ}
    (B : Matrix (Fin d) (Fin d) R)
    (hdiag : ∀ i, B i i = 0) (hskew : ∀ i j, B j i = -B i j)
    (n w : Fin d → R) :
    wittQuad (n + B.mulVec w) w = wittQuad n w := by
  have htri : ∀ i j : Fin d,
      B i j * w j * w i =
        (if i = j then B i i * w i * w i else 0) +
        (if i < j then B i j * w j * w i else 0) +
        (if j < i then B i j * w j * w i else 0) := by
    intro i j
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · have hne : i ≠ j := ne_of_lt hlt
      have hnot : ¬ (j < i) := not_lt.mpr (le_of_lt hlt)
      simp [hne, hlt, hnot]
    · simp
    · have hne : i ≠ j := ne_of_gt hgt
      have hnot : ¬ (i < j) := not_lt.mpr (le_of_lt hgt)
      simp [hne, hgt, hnot]
  have hswap :
      (∑ i : Fin d, ∑ j : Fin d, if j < i then B i j * w j * w i else 0) =
        -(∑ i : Fin d, ∑ j : Fin d, if i < j then B i j * w j * w i else 0) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hij : j < i
    · simp only [hij, ↓reduceIte]
      rw [hskew j i]
      simp only [neg_mul, mul_assoc, mul_comm (w j) (w i)]
    · simp [hij]
  have hzero : ∑ i : Fin d, B.mulVec w i * w i = 0 := by
    calc ∑ i : Fin d, B.mulVec w i * w i
        = ∑ i : Fin d, ∑ j : Fin d, B i j * w j * w i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [Matrix.mulVec, dotProduct, Finset.sum_mul]
      _ = ∑ i : Fin d, ∑ j : Fin d,
            ((if i = j then B i i * w i * w i else 0) +
             (if i < j then B i j * w j * w i else 0) +
             (if j < i then B i j * w j * w i else 0)) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => htri i j
      _ = (∑ i : Fin d, ∑ j : Fin d, if i = j then B i i * w i * w i else 0) +
          (∑ i : Fin d, ∑ j : Fin d, if i < j then B i j * w j * w i else 0) +
          (∑ i : Fin d, ∑ j : Fin d, if j < i then B i j * w j * w i else 0) := by
          simp_rw [Finset.sum_add_distrib]
      _ = 0 + (∑ i : Fin d, ∑ j : Fin d, if i < j then B i j * w j * w i else 0) +
          (-(∑ i : Fin d, ∑ j : Fin d, if i < j then B i j * w j * w i else 0)) := by
          congr 2
          refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
          by_cases hij : i = j
          · subst hij; simp [hdiag i]
          · simp [hij]
      _ = 0 := by rw [zero_add, add_neg_cancel]
  dsimp [wittQuad]
  calc ∑ r : Fin d, (n + B.mulVec w) r * w r
      = (∑ r : Fin d, n r * w r) + (∑ r : Fin d, B.mulVec w r * w r) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ => ?_
          simp [add_mul]
    _ = ∑ r : Fin d, n r * w r := by rw [hzero, add_zero]

/-- Modular alternating `B`-shear invariance in every residue channel `ZMod m`. -/
theorem wittQuad_Bshear_zmod (m : ℕ) {d : ℕ}
    (B : Matrix (Fin d) (Fin d) (ZMod m))
    (hdiag : ∀ i, B i i = 0) (hskew : ∀ i j, B j i = -B i j)
    (n w : Fin d → ZMod m) :
    wittQuad (n + B.mulVec w) w = wittQuad n w :=
  wittQuad_Bshear_alternating B hdiag hskew n w

/-- Interleave `(n, w) : (Fin d → R) × (Fin d → R)` into `Fin (d * 2) → R` matching
    `standardHyperbolicGram d` (sending `2 * k` to `n k` and `2 * k + 1` to `w k`). -/
def wittInterleaveVec {R : Type*} {d : ℕ} (n w : Fin d → R) : Fin (d * 2) → R :=
  fun u => if u.val % 2 = 0 then n ⟨u.val / 2, by omega⟩ else w ⟨u.val / 2, by omega⟩

/-- `(d * 2) × (d * 2)` index-2 nilpotent Witt-shear radical matrix with entries `B i j`
    at `(2 * i, 2 * j + 1)` and zero elsewhere. -/
def wittShearRadicalMat {d : ℕ} (B : Matrix (Fin d) (Fin d) ℤ) :
    Matrix (Fin (d * 2)) (Fin (d * 2)) ℤ :=
  Matrix.of fun u v =>
    if u.val % 2 = 0 ∧ v.val % 2 = 1 then
      B ⟨u.val / 2, by omega⟩ ⟨v.val / 2, by omega⟩
    else 0

/-- `(d * 2) × (d * 2)` Witt `B`-shear matrix `1 + wittShearRadicalMat B`. -/
def wittBShearMat {d : ℕ} (B : Matrix (Fin d) (Fin d) ℤ) :
    Matrix (Fin (d * 2)) (Fin (d * 2)) ℤ :=
  1 + wittShearRadicalMat B

/-- Every Witt shear radical matrix is square-zero (`N² = 0`) for arbitrary `B`. -/
theorem wittShearRadicalMat_sq {d : ℕ} (B : Matrix (Fin d) (Fin d) ℤ) :
    wittShearRadicalMat B * wittShearRadicalMat B = 0 := by
  ext u v
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  dsimp [wittShearRadicalMat]
  by_cases hk : k.val % 2 = 0
  · simp [hk]
  · simp [hk]

private lemma standardHyperbolicGram_entry {d : ℕ} (u v : Fin (d * 2)) :
    InfoGeometry.Algebraic.GeneralizedNarainLattice.standardHyperbolicGram d u v =
      if u.val / 2 = v.val / 2 ∧ u.val % 2 ≠ v.val % 2 then 1 else 0 := by
  unfold InfoGeometry.Algebraic.GeneralizedNarainLattice.standardHyperbolicGram
    InfoGeometry.Algebraic.GeneralizedNarainLattice.rank2rSuperGram
    InfoGeometry.Algebraic.GeneralizedNarainLattice.assembleBlockDiag
  rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  have hsymm : ∀ w : Fin (d * 2),
      (InfoGeometry.Algebraic.GeneralizedNarainLattice.blockFinEquiv d 2).symm w =
        (⟨w.val % 2, Nat.mod_lt _ (by omega)⟩, ⟨w.val / 2, by omega⟩) := by
    intro w
    apply (InfoGeometry.Algebraic.GeneralizedNarainLattice.blockFinEquiv d 2).injective
    rw [Equiv.apply_symm_apply]
    ext
    dsimp [InfoGeometry.Algebraic.GeneralizedNarainLattice.blockFinEquiv,
      Equiv.prodComm, finProdFinEquiv]
    omega
  rw [hsymm u, hsymm v]
  by_cases hdiv : u.val / 2 = v.val / 2
  · have hfin : (⟨u.val / 2, by omega⟩ : Fin d) = ⟨v.val / 2, by omega⟩ := Fin.ext hdiv
    rw [hfin, Matrix.blockDiagonal_apply_eq]
    have humod : u.val % 2 = 0 ∨ u.val % 2 = 1 := by omega
    have hvmod : v.val % 2 = 0 ∨ v.val % 2 = 1 := by omega
    rcases humod with hu | hu <;> rcases hvmod with hv | hv <;>
      simp [hu, hv, hdiv,
        InfoGeometry.Algebraic.SaidiSuperNarainOddReflectionBridge.sl21OddGram,
        InfoGeometry.Algebraic.SaidiSuperNarainOddReflectionBridge.gramC2]
  · have hne : (⟨u.val / 2, by omega⟩ : Fin d) ≠ ⟨v.val / 2, by omega⟩ :=
      fun h => hdiv (congrArg Fin.val h)
    rw [Matrix.blockDiagonal_apply_ne _ _ _ hne]
    simp [hdiv]

/-- Skewness of `B` implies `wittBShearMat B ∈ O(d, d; ℤ)` preserving `standardHyperbolicGram d`. -/
theorem wittBShearMat_mem_splitOrthogonalZ {d : ℕ} (B : Matrix (Fin d) (Fin d) ℤ)
    (hB : ∀ i j, B j i = -B i j) :
    (wittBShearMat B)ᵀ *
        InfoGeometry.Algebraic.GeneralizedNarainLattice.standardHyperbolicGram d *
        wittBShearMat B =
      InfoGeometry.Algebraic.GeneralizedNarainLattice.standardHyperbolicGram d := by
  set J := InfoGeometry.Algebraic.GeneralizedNarainLattice.standardHyperbolicGram d
  set N := wittShearRadicalMat B
  have hJN : ∀ u v : Fin (d * 2),
      (J * N) u v =
        if u.val % 2 = 1 ∧ v.val % 2 = 1 then
          B ⟨u.val / 2, by omega⟩ ⟨v.val / 2, by omega⟩
        else 0 := by
    intro u v
    rw [Matrix.mul_apply]
    by_cases huv : u.val % 2 = 1 ∧ v.val % 2 = 1
    · let k₀ : Fin (d * 2) := ⟨2 * (u.val / 2), by omega⟩
      rw [Finset.sum_eq_single k₀]
      · have hk0_div : k₀.val / 2 = u.val / 2 := by dsimp [k₀]; omega
        have hk0_mod : k₀.val % 2 = 0 := by dsimp [k₀]; omega
        have hJ_val : J u k₀ = 1 := by
          dsimp [J]
          rw [standardHyperbolicGram_entry]
          simp [hk0_div, hk0_mod, huv.1]
        have hN_val : N k₀ v = B ⟨u.val / 2, by omega⟩ ⟨v.val / 2, by omega⟩ := by
          dsimp [N, wittShearRadicalMat]
          simp [hk0_mod, hk0_div, huv.2]
        simp [huv, hJ_val, hN_val]
      · intro k _ hk
        have hJ_zero : J u k = 0 ∨ N k v = 0 := by
          by_cases hkmod : k.val % 2 = 0
          · by_cases hkdiv : k.val / 2 = u.val / 2
            · exfalso
              apply hk
              ext
              dsimp [k₀]
              omega
            · left
              dsimp [J]
              rw [standardHyperbolicGram_entry]
              have hne_div : u.val / 2 ≠ k.val / 2 := Ne.symm hkdiv
              simp [hne_div]
          · right
            dsimp [N, wittShearRadicalMat]
            simp [hkmod]
        rcases hJ_zero with h | h <;> simp [h]
      · intro hm
        exact (hm (Finset.mem_univ _)).elim
    · simp only [huv, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hkmod : k.val % 2 = 0
      · by_cases humod : u.val % 2 = 1
        · have hvmod : v.val % 2 ≠ 1 := fun h => huv ⟨humod, h⟩
          have hN0 : N k v = 0 := by
            dsimp [N, wittShearRadicalMat]
            simp [hvmod]
          simp [hN0]
        · have humod0 : u.val % 2 = 0 := by omega
          have hJ0 : J u k = 0 := by
            dsimp [J]
            rw [standardHyperbolicGram_entry]
            simp [hkmod, humod0]
          simp [hJ0]
      · have hN0 : N k v = 0 := by
          dsimp [N, wittShearRadicalMat]
          simp [hkmod]
        simp [hN0]
  have hNtJ : ∀ u v : Fin (d * 2),
      (Nᵀ * J) u v =
        if u.val % 2 = 1 ∧ v.val % 2 = 1 then
          B ⟨v.val / 2, by omega⟩ ⟨u.val / 2, by omega⟩
        else 0 := by
    intro u v
    have htr : (Nᵀ * J) u v = (J * N) v u := by
      have hJsymm : Jᵀ = J :=
        InfoGeometry.PureMath.InvolutiveDescentUnimodularLattice.standard_hyperbolic_gram_symm d
      have h1 := congrArg (fun M : Matrix (Fin (d * 2)) (Fin (d * 2)) ℤ => M v u)
        (Matrix.transpose_mul Nᵀ J)
      rw [Matrix.transpose_transpose, hJsymm] at h1
      exact h1
    rw [htr, hJN v u]
    by_cases huv : u.val % 2 = 1 ∧ v.val % 2 = 1
    · simp [huv]
    · have hvu : ¬ (v.val % 2 = 1 ∧ u.val % 2 = 1) := fun h => huv ⟨h.2, h.1⟩
      simp [huv, hvu]
  have hskew_mat : Nᵀ * J + J * N = 0 := by
    ext u v
    rw [Matrix.add_apply, Matrix.zero_apply, hNtJ u v, hJN u v]
    by_cases huv : u.val % 2 = 1 ∧ v.val % 2 = 1
    · simp only [huv, and_self, ↓reduceIte]
      rw [hB]
      exact neg_add_cancel (B ⟨u.val / 2, by omega⟩ ⟨v.val / 2, by omega⟩)
    · simp [huv]
  have hquad_mat : Nᵀ * J * N = 0 := by
    ext u v
    rw [Matrix.mul_assoc, Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [hJN k v]
    by_cases hk : k.val % 2 = 1
    · have hN0 : Nᵀ u k = 0 := by
        dsimp [N, wittShearRadicalMat, Matrix.transpose_apply]
        simp [hk]
      rw [hN0, zero_mul]
    · simp [hk]
  unfold wittBShearMat
  rw [Matrix.transpose_add, Matrix.transpose_one]
  calc (1 + Nᵀ) * J * (1 + N)
      = J + (Nᵀ * J + J * N) + Nᵀ * J * N := by noncomm_ring
    _ = J := by rw [hskew_mat, hquad_mat, add_zero, add_zero]

/-- Package `wittBShearMat B` as an element of `SplitOrthogonalZ d`. -/
noncomputable def wittBShearSplitOrthogonal {d : ℕ} (B : Matrix (Fin d) (Fin d) ℤ)
    (hB : ∀ i j, B j i = -B i j) :
    InfoGeometry.PureMath.InvolutiveDescentUnimodularLattice.SplitOrthogonalZ d :=
  ⟨wittBShearMat B, wittBShearMat_mem_splitOrthogonalZ B hB⟩

/-- Modular descent of square-zero Witt shear radical matrices to `ZMod m`. -/
theorem wittShearRadicalMat_mod_sq (m : ℕ) {d : ℕ} (B : Matrix (Fin d) (Fin d) ℤ) :
    (wittShearRadicalMat B).map (Int.castRingHom (ZMod m)) *
        (wittShearRadicalMat B).map (Int.castRingHom (ZMod m)) = 0 := by
  rw [← Matrix.map_mul, wittShearRadicalMat_sq]
  ext i j
  simp

/-- Profinite inverse-limit descent of `wittBShearSplitOrthogonal B hB`. -/
theorem wittBShear_descends_to_profinite {d : ℕ}
    (B : Matrix (Fin d) (Fin d) ℤ) (hB : ∀ i j, B j i = -B i j)
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (h : m ∣ n) :
    InfoGeometry.PureMath.ProfiniteDyadicNarainCantorBridge.projSplitOrthogonalZMod h
      ((InfoGeometry.PureMath.ProfiniteDyadicNarainCantorBridge.toProfiniteSplitOrthogonal d
        (wittBShearSplitOrthogonal B hB)).comp n hn) =
      InfoGeometry.PureMath.OrthogonalGrassmannianNarainCRT.reduceSplitOrthogonalZMod d m
        (wittBShearSplitOrthogonal B hB) :=
  (InfoGeometry.PureMath.ProfiniteDyadicNarainCantorBridge.toProfiniteSplitOrthogonal d
    (wittBShearSplitOrthogonal B hB)).compat hm hn h

/-- Explicit `2 × 2` integer matrix non-commutativity witness. -/
theorem mat2_int_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℤ, A * B ≠ B * A := by
  refine ⟨!![0, 1; 0, 0], !![0, 0; 1, 0], ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 0) h
  norm_num [Matrix.mul_apply, Fin.sum_univ_two] at h00

end BridgeAWittShearMatrices

section BridgeCNarainDilatedWords

/-- Even lane index `2 * i` holding `n_i` in a `2 * d`-lane Narain bitword. -/
def narainNLane {d : ℕ} (i : Fin d) : Fin (2 * d) :=
  ⟨2 * i.val, by omega⟩

/-- Odd lane index `2 * i + 1` holding `w_i` in a `2 * d`-lane Narain bitword. -/
def narainWLane {d : ℕ} (i : Fin d) : Fin (2 * d) :=
  ⟨2 * i.val + 1, by omega⟩

/-- Interleave `(n, w) : (Fin d → R) × (Fin d → R)` into a `Fin (2 * d) → R` lane vector. -/
def narainVecOfPairs {R : Type*} {d : ℕ} (n w : Fin d → R) : Fin (2 * d) → R :=
  fun r => if r.val % 2 = 0 then n ⟨r.val / 2, by omega⟩ else w ⟨r.val / 2, by omega⟩

/-- Pack `(n, w) : (Fin d → ℕ) × (Fin d → ℕ)` into a `2 * d`-lane Morton word at bit-depth `b`. -/
def packNarainWord (d b : ℕ) (n w : Fin d → ℕ) : ℕ :=
  MathArchetypes.CantorBitwordLattice.packMortonNat (2 * d) b (narainVecOfPairs n w)

/-- Elementary `B`-shear `(n_i, n_j) ↦ (n_i + w_j, n_j - w_i)` executed directly on a
    `2 * d`-lane Morton word via `CantorBitwordLattice.dilatedAddLaneWord`. -/
def narainElementaryBShearWord (d b : ℕ) (i j : Fin d) (word : ℕ) : ℕ :=
  let w1 := MathArchetypes.CantorBitwordLattice.dilatedAddLaneWord
    (2 * d) b (narainNLane i) (narainWLane j) true word
  MathArchetypes.CantorBitwordLattice.dilatedAddLaneWord
    (2 * d) b (narainNLane j) (narainWLane i) false w1

private lemma narainVecOfPairs_nLane {R : Type*} {d : ℕ} (n w : Fin d → R) (i : Fin d) :
    narainVecOfPairs n w (narainNLane i) = n i := by
  dsimp [narainVecOfPairs, narainNLane]
  have hmod : (2 * i.val) % 2 = 0 := by omega
  have hdiv_val : (2 * i.val) / 2 = i.val := by omega
  have hdiv : (⟨(2 * i.val) / 2, by omega⟩ : Fin d) = i := Fin.ext hdiv_val
  simp only [hmod, ↓reduceIte, hdiv]

private lemma narainVecOfPairs_wLane {R : Type*} {d : ℕ} (n w : Fin d → R) (i : Fin d) :
    narainVecOfPairs n w (narainWLane i) = w i := by
  dsimp [narainVecOfPairs, narainWLane]
  have hmod : ¬ (2 * i.val + 1) % 2 = 0 := by omega
  have hdiv_val : (2 * i.val + 1) / 2 = i.val := by omega
  have hdiv : (⟨(2 * i.val + 1) / 2, by omega⟩ : Fin d) = i := Fin.ext hdiv_val
  simp only [hmod, ↓reduceIte, hdiv]

private lemma narainNLane_ne_wLane {d : ℕ} (i j : Fin d) :
    narainNLane i ≠ narainWLane j := by
  intro h
  have hv := congrArg Fin.val h
  dsimp [narainNLane, narainWLane] at hv
  omega

private lemma narainNLane_injective {d : ℕ} : Function.Injective (@narainNLane d) := by
  intro i j h
  have hv := congrArg Fin.val h
  dsimp [narainNLane] at hv
  exact Fin.ext (by omega)

/-- Exact `2^b`-modular coordinate update of `narainElementaryBShearWord` on `packNarainWord`. -/
theorem narainElementaryBShearWord_packNarain (d b : ℕ) (i j : Fin d) (hij : i ≠ j)
    (n w : Fin d → ℕ) :
    let n' := Function.update
      (Function.update n i ((n i + w j) % 2 ^ b)) j ((n j + 2 ^ b - w i % 2 ^ b) % 2 ^ b)
    narainElementaryBShearWord d b i j (packNarainWord d b n w) =
      packNarainWord d b n' w := by
  intro n'
  unfold narainElementaryBShearWord packNarainWord
  dsimp only
  rw [MathArchetypes.CantorBitwordLattice.dilatedAddLaneWord_packMorton]
  rw [MathArchetypes.CantorBitwordLattice.dilatedAddLaneWord_packMorton]
  simp only [Bool.false_eq_true, ↓reduceIte]
  congr 1
  funext r
  have hij_n : narainNLane i ≠ narainNLane j := fun h => hij (narainNLane_injective h)
  rw [narainVecOfPairs_nLane, narainVecOfPairs_wLane]
  have h1_ni : Function.update (narainVecOfPairs n w) (narainNLane i)
      ((n i + w j) % 2 ^ b) (narainNLane j) = n j := by
    rw [Function.update_of_ne hij_n.symm, narainVecOfPairs_nLane]
  have h1_wi : Function.update (narainVecOfPairs n w) (narainNLane i)
      ((n i + w j) % 2 ^ b) (narainWLane i) = w i := by
    rw [Function.update_of_ne (narainNLane_ne_wLane i i).symm, narainVecOfPairs_wLane]
  by_cases hr_even : r.val % 2 = 0
  · set k : Fin d := ⟨r.val / 2, by omega⟩
    have hr_eq : r = narainNLane k := Fin.ext (by dsimp [narainNLane, k]; omega)
    rw [hr_eq, narainVecOfPairs_nLane]
    by_cases hkj : k = j
    · rw [hkj, Function.update_self, h1_ni, h1_wi]
      dsimp [n']
      simp
    · have hr_ne_j : narainNLane k ≠ narainNLane j := fun h => hkj (narainNLane_injective h)
      rw [Function.update_of_ne hr_ne_j]
      by_cases hki : k = i
      · rw [hki, Function.update_self]
        dsimp [n']
        rw [Function.update_of_ne hij, Function.update_self]
      · have hr_ne_i : narainNLane k ≠ narainNLane i := fun h => hki (narainNLane_injective h)
        rw [Function.update_of_ne hr_ne_i, narainVecOfPairs_nLane]
        dsimp [n']
        rw [Function.update_of_ne hkj, Function.update_of_ne hki]
  · set k : Fin d := ⟨r.val / 2, by omega⟩
    have hr_eq : r = narainWLane k := Fin.ext (by dsimp [narainWLane, k]; omega)
    rw [hr_eq, narainVecOfPairs_wLane,
        Function.update_of_ne (narainNLane_ne_wLane j k).symm,
        Function.update_of_ne (narainNLane_ne_wLane i k).symm,
        narainVecOfPairs_wLane]

/-- The `2^b`-modular elementary `B`-shear induced by `narainElementaryBShearWord` preserves
    `InfoGeometry.PureMath.OzakiNarainLeechCRT.wittQuadZMod (2 ^ b)`. -/
theorem narainElementaryBShearWord_preserves_wittQuadZMod (d b : ℕ) (i j : Fin d) (hij : i ≠ j)
    (n w : Fin d → ℕ) :
    let n' := Function.update
      (Function.update n i ((n i + w j) % 2 ^ b)) j ((n j + 2 ^ b - w i % 2 ^ b) % 2 ^ b)
    InfoGeometry.PureMath.OzakiNarainLeechCRT.wittQuadZMod (2 ^ b)
        (fun r => (n' r : ZMod (2 ^ b))) (fun r => (w r : ZMod (2 ^ b))) =
      InfoGeometry.PureMath.OzakiNarainLeechCRT.wittQuadZMod (2 ^ b)
        (fun r => (n r : ZMod (2 ^ b))) (fun r => (w r : ZMod (2 ^ b))) := by
  intro n'
  let n_m : Fin d → ZMod (2 ^ b) := fun r => (n r : ZMod (2 ^ b))
  let w_m : Fin d → ZMod (2 ^ b) := fun r => (w r : ZMod (2 ^ b))
  let B : Matrix (Fin d) (Fin d) (ZMod (2 ^ b)) :=
    Matrix.of fun r s =>
      if r = i ∧ s = j then (1 : ZMod (2 ^ b))
      else if r = j ∧ s = i then (-1 : ZMod (2 ^ b))
      else 0
  have hdiag : ∀ r, B r r = 0 := fun r => by
    dsimp [B]
    by_cases hri : r = i
    · subst hri; simp [hij]
    · by_cases hrj : r = j
      · subst hrj; simp [hij.symm]
      · simp [hri, hrj]
  have hskew : ∀ r s, B s r = -B r s := fun r s => by
    dsimp [B]
    by_cases h1 : r = i ∧ s = j
    · rcases h1 with ⟨rfl, rfl⟩
      simp [hij, hij.symm]
    · by_cases h2 : r = j ∧ s = i
      · rcases h2 with ⟨rfl, rfl⟩
        simp [hij, hij.symm]
      · have h1' : ¬ (s = i ∧ r = j) := fun ⟨hs, hr⟩ => h2 ⟨hr, hs⟩
        have h2' : ¬ (s = j ∧ r = i) := fun ⟨hs, hr⟩ => h1 ⟨hr, hs⟩
        simp [h1, h2, h1', h2']
  have hB_vec : (fun r => (n' r : ZMod (2 ^ b))) = n_m + B.mulVec w_m := by
    funext r
    have hmul : B.mulVec w_m r =
        if r = i then w_m j else if r = j then -w_m i else 0 := by
      rw [Matrix.mulVec, dotProduct]
      by_cases hri : r = i
      · subst hri
        rw [Finset.sum_eq_single j]
        · simp [B]
        · intro s _ hsj
          simp [B, hij, hsj]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · by_cases hrj : r = j
        · subst hrj
          rw [Finset.sum_eq_single i]
          · simp [B, hri]
          · intro s _ hsi
            simp [B, hij.symm, hsi]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        · simp only [hri, ↓reduceIte, hrj]
          exact Finset.sum_eq_zero fun s _ => by simp [B, hri, hrj]
    rw [Pi.add_apply, hmul]
    by_cases hrj : r = j
    · subst hrj
      dsimp [n', n_m, w_m]
      rw [Function.update_self]
      simp only [hij.symm, ↓reduceIte]
      have hlt : w i % 2 ^ b < 2 ^ b := Nat.mod_lt _ (Nat.two_pow_pos b)
      have hcast_mod : ((w i % 2 ^ b : ℕ) : ZMod (2 ^ b)) = (w i : ZMod (2 ^ b)) := by
        rw [← ZMod.natCast_mod]
        simp
      rw [← ZMod.natCast_mod, Nat.mod_mod, ZMod.natCast_mod, Nat.cast_sub (by omega),
          Nat.cast_add, ZMod.natCast_self, add_zero, hcast_mod, sub_eq_add_neg]
    · by_cases hri : r = i
      · subst hri
        dsimp [n', n_m, w_m]
        rw [Function.update_of_ne hrj, Function.update_self]
        simp only [↓reduceIte]
        rw [← ZMod.natCast_mod, Nat.mod_mod, ZMod.natCast_mod, Nat.cast_add]
      · dsimp [n', n_m, w_m]
        rw [Function.update_of_ne hrj, Function.update_of_ne hri]
        simp [hri, hrj]
  change wittQuad (fun r => (n' r : ZMod (2 ^ b))) w_m = wittQuad n_m w_m
  rw [hB_vec]
  exact wittQuad_Bshear_zmod (2 ^ b) B hdiag hskew n_m w_m

/-- 2-adic prefix-truncation compatibility of `narainElementaryBShearWord` at every depth `k ≤ b`. -/
theorem narainElementaryBShearWord_prefix_compat (d b k : ℕ) (hkb : k ≤ b)
    (i j : Fin d) (word : ℕ) :
    (narainElementaryBShearWord d b i j word) % 2 ^ (2 * d * k) =
      narainElementaryBShearWord d k i j (word % 2 ^ (2 * d * k)) := by
  unfold narainElementaryBShearWord
  dsimp only
  rw [MathArchetypes.CantorBitwordLattice.dilatedAddLaneWord_prefix_compat (2 * d) b k hkb,
      MathArchetypes.CantorBitwordLattice.dilatedAddLaneWord_prefix_compat (2 * d) b k hkb]

end BridgeCNarainDilatedWords

section AxiomAudit

#print axioms wittBilin_self_eq_two_mul_quad
#print axioms wittQuad_Bshear_int
#print axioms wittQuad_Bshear_cast
#print axioms wittQuad_Bshear_alternating
#print axioms wittQuad_Bshear_zmod
#print axioms wittShearRadicalMat_sq
#print axioms wittBShearMat_mem_splitOrthogonalZ
#print axioms wittBShearSplitOrthogonal
#print axioms wittShearRadicalMat_mod_sq
#print axioms wittBShear_descends_to_profinite
#print axioms mat2_int_noncomm_witness
#print axioms narainElementaryBShearWord_packNarain
#print axioms narainElementaryBShearWord_preserves_wittQuadZMod
#print axioms narainElementaryBShearWord_prefix_compat

end AxiomAudit

end MathArchetypes.NarainBitwordLattice
