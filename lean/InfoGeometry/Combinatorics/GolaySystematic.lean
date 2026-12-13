/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Combinatorics.ExtendedBinaryGolay
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic

/-!
# Systematic Golay Encoding and Parity-Check Syndrome

Derives the systematic generator `[I₁₂ | P]` and parity-check matrix `H = G`
for the extended binary Golay code `ExtendedBinaryGolay` by inverting the
lower-triangular cyclic prefix matrix (`g⁻¹ mod X¹² = 0xF25`).

Proves `P * Pᵀ = 1`, `Pᵀ * P = 1`, `syndrome r = 0 ↔ r ∈ codeSubmodule`,
change of basis with the polynomial encoder `encode`, weight `≤ 7` error
detection, and injectivity of `syndrome` on errors of Hamming weight `≤ 3`.
-/

namespace InfoGeometry.Combinatorics.GolaySystematic

open InfoGeometry.Combinatorics.ExtendedBinaryGolay
open scoped BigOperators
open Matrix

set_option autoImplicit false

/-- Coefficients of `g⁻¹ mod X¹² = 1 + X² + X⁵ + X⁸ + X⁹ + X¹⁰ + X¹¹` (`0xF25`). -/
def invGenCoeff (k : ℕ) : F₂ :=
  match k with
  | 0 | 2 | 5 | 8 | 9 | 10 | 11 => 1
  | _ => 0

/-- Lower-triangular `12 × 12` cyclic prefix matrix of `ExtendedBinaryGolay.encode`. -/
def prefixMatrix : Matrix (Fin 12) (Fin 12) F₂ :=
  fun j i => generatorCoefficient (j.val + 23 - i.val)

/-- Lower-triangular inverse `12 × 12` matrix corresponding to `g⁻¹ mod X¹²`. -/
def invPrefixMatrix : Matrix (Fin 12) (Fin 12) F₂ :=
  fun j i => if i.val ≤ j.val then invGenCoeff (j.val - i.val) else 0

theorem F₂_add_self (x : F₂) : x + x = 0 := by
  revert x
  decide

theorem F₂_neg_eq_self (x : F₂) : -x = x :=
  neg_eq_iff_add_eq_zero.mpr (F₂_add_self x)

theorem F₂_sub_eq_add (x y : F₂) : x - y = x + y := by
  rw [sub_eq_add_neg, F₂_neg_eq_self]

theorem word_add_self {n : ℕ} (w : Fin n → F₂) : w + w = 0 := by
  ext i
  exact F₂_add_self (w i)

theorem word_sub_eq_add {n : ℕ} (u v : Fin n → F₂) : u - v = u + v := by
  ext i
  exact F₂_sub_eq_add (u i) (v i)

theorem word24_add_self (w : Word24) : w + w = 0 :=
  word_add_self w

theorem word24_sub_eq_add (u v : Word24) : u - v = u + v :=
  word_sub_eq_add u v

theorem prefixMatrix_mul_invPrefixMatrix :
    prefixMatrix * invPrefixMatrix = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  split_ifs with hij
  · subst hij
    revert i
    decide +kernel
  · revert i j hij
    decide +kernel

theorem invPrefixMatrix_mul_prefixMatrix :
    invPrefixMatrix * prefixMatrix = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  split_ifs with hij
  · subst hij
    revert i
    decide +kernel
  · revert i j hij
    decide +kernel

/-- Convert a systematic 12-bit message to the polynomial encoder's coordinates. -/
def toPolyMsg (u : Message) : Message :=
  invPrefixMatrix.mulVec u

/-- Convert a polynomial-basis message to systematic coordinates. -/
def toSysMsg (m : Message) : Message :=
  prefixMatrix.mulVec m

theorem toSysMsg_toPolyMsg (u : Message) : toSysMsg (toPolyMsg u) = u := by
  simp [toSysMsg, toPolyMsg, Matrix.mulVec_mulVec, prefixMatrix_mul_invPrefixMatrix]

theorem toPolyMsg_toSysMsg (m : Message) : toPolyMsg (toSysMsg m) = m := by
  simp [toSysMsg, toPolyMsg, Matrix.mulVec_mulVec, invPrefixMatrix_mul_prefixMatrix]

/-- Native `F₂`-linear change-of-basis equivalence between systematic and polynomial messages. -/
def basisEquiv : Message ≃ₗ[F₂] Message where
  toFun := toPolyMsg
  invFun := toSysMsg
  left_inv := toSysMsg_toPolyMsg
  right_inv := toPolyMsg_toSysMsg
  map_add' u v := Matrix.mulVec_add invPrefixMatrix u v
  map_smul' a u := Matrix.mulVec_smul invPrefixMatrix a u

/-- Systematic extended binary Golay encoder `u ↦ (u, u P)`. -/
def sysEncode (u : Message) : Word24 :=
  encode (toPolyMsg u)

/-- Native `F₂`-linear systematic encoder. -/
def sysEncodeLinear : Message →ₗ[F₂] Word24 :=
  encodeLinear.comp basisEquiv.toLinearMap

@[simp]
theorem sysEncodeLinear_apply (u : Message) :
    sysEncodeLinear u = sysEncode u :=
  rfl

theorem sysEncode_zero : sysEncode 0 = 0 := by
  simp [sysEncode, toPolyMsg, encode_zero]

theorem sysEncode_add (u v : Message) :
    sysEncode (u + v) = sysEncode u + sysEncode v := by
  simp [sysEncode, toPolyMsg, Matrix.mulVec_add, encode_add]

theorem sysEncode_smul (a : F₂) (u : Message) :
    sysEncode (a • u) = a • sysEncode u := by
  simp [sysEncode, toPolyMsg, Matrix.mulVec_smul, encode_smul]

theorem change_of_basis_encode (m : Message) :
    encode m = sysEncode (toSysMsg m) := by
  rw [sysEncode, toPolyMsg_toSysMsg]

theorem change_of_basis_sysEncode (u : Message) :
    sysEncode u = encode (toPolyMsg u) :=
  rfl

/-- First 12 coordinates of a 24-bit word. -/
def leftHalf (w : Word24) : Message :=
  fun i => w ⟨i.val, by omega⟩

/-- Last 12 coordinates of a 24-bit word. -/
def rightHalf (w : Word24) : Message :=
  fun j => w ⟨12 + j.val, by omega⟩

/-- Concatenate two 12-bit halves into a 24-bit word. -/
def joinHalves (a b : Message) : Word24 :=
  fun k => if h : k.val < 12 then a ⟨k.val, h⟩ else b ⟨k.val - 12, by omega⟩

@[simp]
theorem leftHalf_joinHalves (a b : Message) : leftHalf (joinHalves a b) = a := by
  ext i
  simp [leftHalf, joinHalves, i.isLt]

@[simp]
theorem rightHalf_joinHalves (a b : Message) : rightHalf (joinHalves a b) = b := by
  ext j
  have hn : ¬ (12 + j.val < 12) := by omega
  simp [rightHalf, joinHalves, hn]

theorem joinHalves_leftHalf_rightHalf (w : Word24) :
    joinHalves (leftHalf w) (rightHalf w) = w := by
  ext k
  by_cases hk : k.val < 12
  · simp [joinHalves, leftHalf, hk]
  · have hsum : 12 + (k.val - 12) = k.val := by omega
    simp [joinHalves, rightHalf, hk, hsum]

@[simp]
theorem leftHalf_add (u v : Word24) :
    leftHalf (u + v) = leftHalf u + leftHalf v := by
  ext i; rfl

@[simp]
theorem rightHalf_add (u v : Word24) :
    rightHalf (u + v) = rightHalf u + rightHalf v := by
  ext j; rfl

@[simp]
theorem leftHalf_smul (a : F₂) (u : Word24) :
    leftHalf (a • u) = a • leftHalf u := by
  ext i; rfl

@[simp]
theorem rightHalf_smul (a : F₂) (u : Word24) :
    rightHalf (a • u) = a • rightHalf u := by
  ext j; rfl

theorem joinHalves_add (a₁ b₁ a₂ b₂ : Message) :
    joinHalves a₁ b₁ + joinHalves a₂ b₂ = joinHalves (a₁ + a₂) (b₁ + b₂) := by
  ext k
  by_cases hk : k.val < 12 <;> simp [joinHalves, hk]

theorem encode_prefix_eq_mulVec (m : Message) (j : Fin 12) :
    encode m ⟨j.val, by omega⟩ = prefixMatrix.mulVec m j := by
  have hj23 : j.val < 23 := by omega
  simp only [encode, hj23, ↓reduceDIte, cyclicGolayWord, prefixMatrix, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact mul_comm _ _

theorem sysEncode_leftHalf (u : Message) :
    leftHalf (sysEncode u) = u := by
  ext j
  change encode (toPolyMsg u) ⟨j.val, by omega⟩ = u j
  rw [encode_prefix_eq_mulVec]
  exact congrFun (toSysMsg_toPolyMsg u) j

/-- The `12 × 12` parity matrix `P` in the systematic generator `G = [I₁₂ | P]`. -/
def parityMatrix : Matrix (Fin 12) (Fin 12) F₂ :=
  fun i j => sysEncode (basisMessage i) ⟨12 + j.val, by omega⟩

theorem sysEncode_basisMessage_rightHalf (i : Fin 12) :
    rightHalf (sysEncode (basisMessage i)) = fun j => parityMatrix i j :=
  rfl

theorem sysEncode_sum {ι : Type*} (s : Finset ι) (f : ι → Message) :
    sysEncode (∑ i ∈ s, f i) = ∑ i ∈ s, sysEncode (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp [sysEncode_zero]
  | cons a s ha ih => simp [Finset.sum_cons, sysEncode_add, ih]

theorem sysEncode_rightHalf (u : Message) :
    rightHalf (sysEncode u) = parityMatrixᵀ.mulVec u := by
  have hsum_vec :
      sysEncode u = ∑ i : Fin 12, u i • sysEncode (basisMessage i) := by
    conv_lhs => rw [message_decomp u]
    rw [sysEncode_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact sysEncode_smul (u i) (basisMessage i)
  ext j
  rw [rightHalf, hsum_vec, Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    parityMatrix]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact mul_comm _ _

theorem sysEncode_eq_joinHalves (u : Message) :
    sysEncode u = joinHalves u (parityMatrixᵀ.mulVec u) := by
  calc
    sysEncode u = joinHalves (leftHalf (sysEncode u)) (rightHalf (sysEncode u)) :=
      (joinHalves_leftHalf_rightHalf (sysEncode u)).symm
    _ = joinHalves u (parityMatrixᵀ.mulVec u) := by
      rw [sysEncode_leftHalf, sysEncode_rightHalf]

theorem parityMatrix_mul_transpose :
    parityMatrix * parityMatrixᵀ = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  split_ifs with hij
  · subst hij
    revert i
    decide +kernel
  · revert i j hij
    decide +kernel

theorem transpose_mul_parityMatrix :
    parityMatrixᵀ * parityMatrix = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  split_ifs with hij
  · subst hij
    revert i
    decide +kernel
  · revert i j hij
    decide +kernel

/-- Systematic syndrome `s = a + b Pᵀ` (here `leftHalf r + parityMatrix *ᵥ rightHalf r`). -/
def syndrome (r : Word24) : Message :=
  leftHalf r + parityMatrix.mulVec (rightHalf r)

/-- Linear map version of `syndrome`. -/
def syndromeLin : Word24 →ₗ[F₂] Message where
  toFun := syndrome
  map_add' u v := by
    simp [syndrome, Matrix.mulVec_add, add_left_comm, add_assoc]
  map_smul' a u := by
    simp [syndrome, Matrix.mulVec_smul, smul_add]

@[simp]
theorem syndromeLin_apply (r : Word24) : syndromeLin r = syndrome r :=
  rfl

theorem syndrome_zero : syndrome 0 = 0 := by
  have hl : leftHalf 0 = 0 := rfl
  have hr : rightHalf 0 = 0 := rfl
  rw [syndrome, hl, hr, Matrix.mulVec_zero, add_zero]

theorem syndrome_add (u v : Word24) :
    syndrome (u + v) = syndrome u + syndrome v :=
  syndromeLin.map_add u v

theorem syndrome_smul (a : F₂) (u : Word24) :
    syndrome (a • u) = a • syndrome u :=
  syndromeLin.map_smul a u

theorem syndrome_sysEncode (u : Message) :
    syndrome (sysEncode u) = 0 := by
  rw [syndrome, sysEncode_leftHalf, sysEncode_rightHalf, Matrix.mulVec_mulVec,
    parityMatrix_mul_transpose, Matrix.one_mulVec]
  exact word_add_self u

theorem sysEncode_injective : Function.Injective sysEncode := by
  intro u v huv
  have := congrArg leftHalf huv
  simpa [sysEncode_leftHalf] using this

theorem mem_codeSubmodule_iff_exists_sysEncode (w : Word24) :
    w ∈ codeSubmodule ↔ ∃ u : Message, sysEncode u = w := by
  constructor
  · rintro ⟨m, rfl⟩
    exact ⟨toSysMsg m, (change_of_basis_encode m).symm⟩
  · rintro ⟨u, rfl⟩
    exact ⟨toPolyMsg u, rfl⟩

theorem mem_code_iff_exists_sysEncode (w : Word24) :
    w ∈ ExtendedBinaryGolay.code ↔ ∃ u : Message, sysEncode u = w := by
  rw [mem_code_iff_mem_codeSubmodule, mem_codeSubmodule_iff_exists_sysEncode]

theorem syndrome_eq_zero_iff (r : Word24) :
    syndrome r = 0 ↔ r ∈ codeSubmodule := by
  constructor
  · intro hr
    have hleft : leftHalf r = parityMatrix.mulVec (rightHalf r) := by
      have := congrArg (fun x => x + parityMatrix.mulVec (rightHalf r)) hr
      simpa [syndrome, add_assoc, word_add_self] using this
    let u : Message := parityMatrix.mulVec (rightHalf r)
    refine (mem_codeSubmodule_iff_exists_sysEncode r).mpr ⟨u, ?_⟩
    have hright : parityMatrixᵀ.mulVec u = rightHalf r := by
      dsimp [u]
      rw [Matrix.mulVec_mulVec, transpose_mul_parityMatrix, Matrix.one_mulVec]
    have hjoin : joinHalves u (parityMatrixᵀ.mulVec u) = joinHalves (leftHalf r) (rightHalf r) := by
      rw [hright]
      exact congrArg (fun a => joinHalves a (rightHalf r)) hleft.symm
    exact (sysEncode_eq_joinHalves u).trans (hjoin.trans (joinHalves_leftHalf_rightHalf r))
  · intro hr
    rcases (mem_codeSubmodule_iff_exists_sysEncode r).mp hr with ⟨u, rfl⟩
    exact syndrome_sysEncode u

theorem ker_syndromeLin :
    LinearMap.ker syndromeLin = codeSubmodule := by
  ext r
  rw [LinearMap.mem_ker, syndromeLin_apply, syndrome_eq_zero_iff]

@[simp]
theorem syndrome_joinHalves_zero (s : Message) :
    syndrome (joinHalves s 0) = s := by
  simp [syndrome]

theorem syndrome_surjective : Function.Surjective syndrome :=
  fun s => ⟨joinHalves s 0, syndrome_joinHalves_zero s⟩

theorem hammingWeight_add_le {n : ℕ} (u v : Fin n → F₂) :
    hammingWeight (u + v) ≤ hammingWeight u + hammingWeight v := by
  dsimp [hammingWeight]
  have hsub : (Finset.univ.filter fun i => (u + v) i ≠ 0) ⊆
      (Finset.univ.filter fun i => u i ≠ 0) ∪
        (Finset.univ.filter fun i => v i ≠ 0) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hi ⊢
    by_contra h
    push Not at h
    apply hi
    change u i + v i = 0
    rw [h.1, h.2, add_zero]
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

theorem syndrome_ne_zero_of_weight_le_seven {e : Word24}
    (hne : e ≠ 0) (hwt : hammingWeight e ≤ 7) :
    syndrome e ≠ 0 := by
  intro hs
  have he : e ∈ codeSubmodule := (syndrome_eq_zero_iff e).mp hs
  rcases he with ⟨m, hm⟩
  change encode m = e at hm
  have hmin := minimumWeight_encode_finite m (by rw [hm]; exact hne)
  rw [hm] at hmin
  omega

theorem syndrome_inj_on_weight_le_three {e₁ e₂ : Word24}
    (h1 : hammingWeight e₁ ≤ 3) (h2 : hammingWeight e₂ ≤ 3) (hne : e₁ ≠ e₂) :
    syndrome e₁ ≠ syndrome e₂ := by
  intro heq
  have hdiff_wt : hammingWeight (e₁ + e₂) ≤ 6 := by
    have hle := hammingWeight_add_le e₁ e₂
    omega
  have hne_diff : e₁ + e₂ ≠ 0 := by
    intro h0
    apply hne
    have := congrArg (fun x => x + e₂) h0
    simpa [add_assoc, word24_add_self] using this
  have hne_syn : syndrome (e₁ + e₂) ≠ 0 :=
    syndrome_ne_zero_of_weight_le_seven hne_diff (by omega)
  apply hne_syn
  rw [syndrome_add, heq, word_add_self]

private def mat12E01 : Matrix (Fin 12) (Fin 12) F₂ :=
  Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0

private def mat12E10 : Matrix (Fin 12) (Fin 12) F₂ :=
  Matrix.of fun i j => if i = 1 ∧ j = 0 then 1 else 0

theorem matrix12_noncomm_witness : mat12E01 * mat12E10 ≠ mat12E10 * mat12E01 := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  have hlhs : (mat12E01 * mat12E10) 0 0 = 1 := by
    simp only [Matrix.mul_apply, mat12E01, mat12E10, Matrix.of_apply]
    rw [Finset.sum_eq_single (1 : Fin 12)]
    · simp
    · intro k _ hk
      simp [hk]
    · simp
  have hrhs : (mat12E10 * mat12E01) 0 0 = 0 := by
    simp only [Matrix.mul_apply, mat12E01, mat12E10, Matrix.of_apply]
    exact Finset.sum_eq_zero fun k _ => by simp
  rw [hlhs, hrhs] at h00
  exact one_ne_zero h00

end InfoGeometry.Combinatorics.GolaySystematic
