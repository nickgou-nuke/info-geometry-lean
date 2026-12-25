/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import InfoGeometry.Algebraic.NarainOrthogonalCore
import InfoGeometry.Superalgebra.GLpqRootWeightLattices

/-!
# Stabilizer Codes, Construction A, and Noncommutative Pauli Realization

Epistemic compilation of Sections 3.1–3.2 of Dymarsky & Shapere,
*Quantum stabilizer codes, lattices, and CFTs* (`arXiv:2009.01244v1`),
reusing the repository's integral split charge lattice
(`InfoGeometry.Algebraic.SplitChargeLattice`), split quadratic form
(`InfoGeometry.Algebraic.SplitQuadraticForm`), and Narain symmetries
(`InfoGeometry.Algebraic.NarainOrthogonalCore`):

1. Binary symplectic/hyperbolic codewords `BinaryCodeword n = (Fin n → ZMod 2) × (Fin n → ZMod 2)`
   with `binaryHyperbolicPair`, `binaryRealWeight`, orthogonal dual `binaryOrthogonal`,
   `IsSelfOrthogonalCode`, `IsSelfDualCode`, and `IsRealStabilizerCode`.
2. Construction A `modTwoProj : SplitCharge n →+ BinaryCodeword n` lifting any
   `ZMod 2`-submodule `C` to `constructionALattice C : AddSubgroup (SplitCharge n)`:
   - integrality (`IsSelfOrthogonalCode C → 2 ∣ SplitCharge.hyperbolicPair q r`),
   - evenness (`IsRealStabilizerCode C → 4 ∣ SplitCharge.hyperbolicNorm q`, with converse on
     lifted generators),
   - exact dual lattice correspondence `constructionA_dual_eq_constructionA_perp` and
     self-duality equivalence `constructionA_selfDual_iff`,
   - Dymarsky–Shapere Eq. (3.38) diagonal split readout norm
     `splitQuadraticForm n (SplitCharge.toDiagonalSplitSpace q) = 2 * hyperbolicNorm q`,
   - exact covariance under Narain T-duality (`chargeSwapLinearEquiv`) and invariance
     under parity twist (`chargeParityTwistLinearEquiv`).
3. Genuine noncommutative Pauli matrix realization over `Matrix (Fin 2) (Fin 2) ℤ`
   (`pauliX * pauliZ = -(pauliZ * pauliX)`), proving for arbitrary `n : ℕ` that the product
   of per-site commutation signs equals `(-1)^(binaryHyperbolicPair c₁ c₂)` and the product
   of per-site transpose/reality signs equals `(-1)^(binaryRealWeight c)`.
4. Concrete kernel-verified witnesses: the 1-qubit real self-dual code `singleZCode` and the
   2-qubit Bell stabilizer code `bellCode2 = ⟨XX, ZZ⟩`.
-/

noncomputable section

open scoped BigOperators
open InfoGeometry.Algebraic.SplitSignature

namespace InfoGeometry.Algebraic.Split

/-- Binary Pauli exponent pair `(α, β) ∈ (ZMod 2)^n × (ZMod 2)^n`. -/
abbrev BinaryCodeword (n : ℕ) : Type :=
  (Fin n → ZMod 2) × (Fin n → ZMod 2)

/-- Binary hyperbolic/symplectic form corresponding to Eq. (3.15)–(3.17):
`g((α₁, β₁), (α₂, β₂)) = ∑ i, (α₁ i * β₂ i + β₁ i * α₂ i)` over `ZMod 2`. -/
def binaryHyperbolicPair {n : ℕ} (c₁ c₂ : BinaryCodeword n) : ZMod 2 :=
  ∑ i : Fin n, (c₁.1 i * c₂.2 i + c₁.2 i * c₂.1 i)

/-- Binary reality weight (mod 2 count of `σ_y` sites, where both `α i = 1` and `β i = 1`):
`w_y(α, β) mod 2 = ∑ i, α i * β i`. -/
def binaryRealWeight {n : ℕ} (c : BinaryCodeword n) : ZMod 2 :=
  ∑ i : Fin n, c.1 i * c.2 i

theorem binaryHyperbolicPair_symm {n : ℕ} (c₁ c₂ : BinaryCodeword n) :
    binaryHyperbolicPair c₁ c₂ = binaryHyperbolicPair c₂ c₁ := by
  unfold binaryHyperbolicPair
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem binaryHyperbolicPair_self {n : ℕ} (c : BinaryCodeword n) :
    binaryHyperbolicPair c c = 0 := by
  unfold binaryHyperbolicPair
  refine Finset.sum_eq_zero fun i _ => ?_
  calc
    c.1 i * c.2 i + c.2 i * c.1 i = c.1 i * c.2 i + c.1 i * c.2 i := by rw [mul_comm (c.2 i)]
    _ = 0 := CharTwo.add_self_eq_zero _

theorem binaryHyperbolicPair_add_left {n : ℕ} (c₁ c₂ d : BinaryCodeword n) :
    binaryHyperbolicPair (c₁ + c₂) d =
      binaryHyperbolicPair c₁ d + binaryHyperbolicPair c₂ d := by
  unfold binaryHyperbolicPair
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
  ring

theorem binaryHyperbolicPair_add_right {n : ℕ} (c d₁ d₂ : BinaryCodeword n) :
    binaryHyperbolicPair c (d₁ + d₂) =
      binaryHyperbolicPair c d₁ + binaryHyperbolicPair c d₂ := by
  rw [binaryHyperbolicPair_symm, binaryHyperbolicPair_add_left,
    binaryHyperbolicPair_symm d₁ c, binaryHyperbolicPair_symm d₂ c]

theorem binaryHyperbolicPair_smul_left {n : ℕ} (k : ZMod 2) (c d : BinaryCodeword n) :
    binaryHyperbolicPair (k • c) d = k * binaryHyperbolicPair c d := by
  unfold binaryHyperbolicPair
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
  ring

theorem binaryRealWeight_zero (n : ℕ) :
    binaryRealWeight (0 : BinaryCodeword n) = 0 := by
  simp [binaryRealWeight]

theorem binaryRealWeight_add {n : ℕ} (c₁ c₂ : BinaryCodeword n) :
    binaryRealWeight (c₁ + c₂) =
      binaryRealWeight c₁ + binaryRealWeight c₂ + binaryHyperbolicPair c₁ c₂ := by
  unfold binaryRealWeight binaryHyperbolicPair
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
  ring

/-- Symplectic/hyperbolic orthogonal complement `C⊥` of a linear binary code `C`. -/
def binaryOrthogonal {n : ℕ} (C : Submodule (ZMod 2) (BinaryCodeword n)) :
    Submodule (ZMod 2) (BinaryCodeword n) where
  carrier := {v | ∀ c ∈ C, binaryHyperbolicPair v c = 0}
  zero_mem' c _ := by
    change binaryHyperbolicPair (0 : BinaryCodeword n) c = 0
    simp [binaryHyperbolicPair]
  add_mem' {u v} hu hv c hc := by
    rw [binaryHyperbolicPair_add_left, hu c hc, hv c hc, add_zero]
  smul_mem' k {v} hv c hc := by
    rw [binaryHyperbolicPair_smul_left, hv c hc, mul_zero]

@[simp]
theorem mem_binaryOrthogonal {n : ℕ} (C : Submodule (ZMod 2) (BinaryCodeword n))
    (v : BinaryCodeword n) :
    v ∈ binaryOrthogonal C ↔ ∀ c ∈ C, binaryHyperbolicPair v c = 0 :=
  Iff.rfl

/-- A binary linear code is self-orthogonal (`C ≤ C⊥`) when all codewords commute under
`binaryHyperbolicPair`. -/
def IsSelfOrthogonalCode {n : ℕ} (C : Submodule (ZMod 2) (BinaryCodeword n)) : Prop :=
  C ≤ binaryOrthogonal C

/-- A binary linear code is self-dual when `C⊥ = C` (`[[n, 0, d]]` stabilizer code). -/
def IsSelfDualCode {n : ℕ} (C : Submodule (ZMod 2) (BinaryCodeword n)) : Prop :=
  binaryOrthogonal C = C

/-- A binary stabilizer code is real (`4H+R` in Section 3.1) when every codeword has even
`σ_y`-weight, equivalently `binaryRealWeight c = 0`. -/
def IsRealStabilizerCode {n : ℕ} (C : Submodule (ZMod 2) (BinaryCodeword n)) : Prop :=
  ∀ c ∈ C, binaryRealWeight c = 0

theorem isSelfOrthogonalCode_of_isSelfDualCode {n : ℕ}
    {C : Submodule (ZMod 2) (BinaryCodeword n)} (h : IsSelfDualCode C) :
    IsSelfOrthogonalCode C := by
  intro c hc
  rw [h]
  exact hc

theorem isSelfOrthogonalCode_of_isRealStabilizerCode {n : ℕ}
    {C : Submodule (ZMod 2) (BinaryCodeword n)} (hReal : IsRealStabilizerCode C) :
    IsSelfOrthogonalCode C := by
  intro u hu v hv
  have huv := hReal (u + v) (C.add_mem hu hv)
  rw [binaryRealWeight_add, hReal u hu, hReal v hv, zero_add, zero_add] at huv
  exact huv

/-- Componentwise mod-2 reduction from the integral split charge lattice `SplitCharge n`
onto `BinaryCodeword n`. -/
def modTwoProj (n : ℕ) : SplitCharge n →+ BinaryCodeword n where
  toFun q := (fun i => (q.1 i : ZMod 2), fun i => (q.2 i : ZMod 2))
  map_zero' := by
    ext i <;> rfl
  map_add' q r := by
    ext i <;> simp [Int.cast_add]

@[simp]
theorem modTwoProj_apply {n : ℕ} (q : SplitCharge n) :
    modTwoProj n q = (fun i => (q.1 i : ZMod 2), fun i => (q.2 i : ZMod 2)) :=
  rfl

theorem modTwoProj_surjective (n : ℕ) : Function.Surjective (modTwoProj n) := by
  intro c
  refine ⟨(fun i => ZMod.val (c.1 i), fun i => ZMod.val (c.2 i)), ?_⟩
  ext i <;> simp

/-- Construction A Lorentzian lattice in `SplitCharge n` associated to a binary code `C`:
all `(m, w) ∈ ℤ^n × ℤ^n` whose mod-2 reduction lies in `C` (equivalently `√2 · Λ(C)` in Eq. (3.35)). -/
def constructionALattice {n : ℕ} (C : Submodule (ZMod 2) (BinaryCodeword n)) :
    AddSubgroup (SplitCharge n) :=
  C.toAddSubgroup.comap (modTwoProj n)

@[simp]
theorem mem_constructionALattice {n : ℕ}
    (C : Submodule (ZMod 2) (BinaryCodeword n)) (q : SplitCharge n) :
    q ∈ constructionALattice C ↔ modTwoProj n q ∈ C :=
  Iff.rfl

theorem two_zmod_subsingleton_help (k : ℤ) :
    ((k : ZMod 2) = 0) ↔ (2 : ℤ) ∣ k := by
  simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd k 2)

theorem hyperbolicPair_modTwo {n : ℕ} (q r : SplitCharge n) :
    (SplitCharge.hyperbolicPair q r : ZMod 2) =
      binaryHyperbolicPair (modTwoProj n q) (modTwoProj n r) := by
  unfold SplitCharge.hyperbolicPair binaryHyperbolicPair
  push_cast
  rfl

theorem hyperbolicPair_two_dvd_iff {n : ℕ} (q r : SplitCharge n) :
    (2 : ℤ) ∣ SplitCharge.hyperbolicPair q r ↔
      binaryHyperbolicPair (modTwoProj n q) (modTwoProj n r) = 0 := by
  rw [← hyperbolicPair_modTwo, two_zmod_subsingleton_help]

theorem hyperbolicNorm_four_dvd_iff {n : ℕ} (q : SplitCharge n) :
    (4 : ℤ) ∣ SplitCharge.hyperbolicNorm q ↔
      binaryRealWeight (modTwoProj n q) = 0 := by
  have hnorm :
      SplitCharge.hyperbolicNorm q = 2 * ∑ i : Fin n, q.1 i * q.2 i := by
    unfold SplitCharge.hyperbolicNorm SplitCharge.hyperbolicPair SplitCharge.momentum
      SplitCharge.winding
    calc
      ∑ i : Fin n, (q.1 i * q.2 i + q.2 i * q.1 i)
          = ∑ i : Fin n, (2 * (q.1 i * q.2 i)) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              ring
      _ = 2 * ∑ i : Fin n, q.1 i * q.2 i := by rw [← Finset.mul_sum]
  have hdvd :
      (4 : ℤ) ∣ SplitCharge.hyperbolicNorm q ↔ (2 : ℤ) ∣ ∑ i : Fin n, q.1 i * q.2 i := by
    rw [hnorm]
    have h4 : (4 : ℤ) = 2 * 2 := by norm_num
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨k, by linarith⟩
    · rintro ⟨k, hk⟩
      exact ⟨k, by linarith⟩
  rw [hdvd, ← two_zmod_subsingleton_help]
  unfold binaryRealWeight
  push_cast
  rfl

/-- Integrality of Construction A: if `C` is self-orthogonal, then every pair of charges in
`constructionALattice C` has hyperbolic pairing divisible by `2` (so `(1/√2) Λ(C)` is integral). -/
theorem constructionA_integral_of_selfOrthogonal {n : ℕ}
    {C : Submodule (ZMod 2) (BinaryCodeword n)} (hOrth : IsSelfOrthogonalCode C)
    {q r : SplitCharge n} (hq : q ∈ constructionALattice C) (hr : r ∈ constructionALattice C) :
    (2 : ℤ) ∣ SplitCharge.hyperbolicPair q r := by
  rw [hyperbolicPair_two_dvd_iff]
  exact hOrth hq (modTwoProj n r) hr

/-- Evenness of Construction A: if `C` is a real stabilizer code, then every charge in
`constructionALattice C` satisfies `4 ∣ hyperbolicNorm q` (so `(1/√2) Λ(C)` is an even lattice). -/
theorem constructionA_even_of_realCode {n : ℕ}
    {C : Submodule (ZMod 2) (BinaryCodeword n)} (hReal : IsRealStabilizerCode C)
    {q : SplitCharge n} (hq : q ∈ constructionALattice C) :
    (4 : ℤ) ∣ SplitCharge.hyperbolicNorm q := by
  rw [hyperbolicNorm_four_dvd_iff]
  exact hReal (modTwoProj n q) hq

theorem isRealStabilizerCode_iff_constructionA_even {n : ℕ}
    (C : Submodule (ZMod 2) (BinaryCodeword n)) :
    IsRealStabilizerCode C ↔
      ∀ q ∈ constructionALattice C, (4 : ℤ) ∣ SplitCharge.hyperbolicNorm q := by
  constructor
  · intro hReal q hq
    exact constructionA_even_of_realCode hReal hq
  · intro hEven c hc
    obtain ⟨q, rfl⟩ := modTwoProj_surjective n c
    exact (hyperbolicNorm_four_dvd_iff q).mp (hEven q hc)

/-- Exact Construction A dual lattice identity (Section 3.2, Eq. (2.12)):
the integer dual `{r | ∀ q ∈ Λ(C), 2 ∣ ⟪q, r⟫}` equals `constructionALattice (binaryOrthogonal C)`. -/
theorem constructionA_dual_eq_constructionA_perp {n : ℕ}
    (C : Submodule (ZMod 2) (BinaryCodeword n)) :
    {r : SplitCharge n | ∀ q ∈ constructionALattice C, (2 : ℤ) ∣ SplitCharge.hyperbolicPair q r} =
      (constructionALattice (binaryOrthogonal C) : Set (SplitCharge n)) := by
  ext r
  simp only [Set.mem_ofPred_eq, SetLike.mem_coe, mem_constructionALattice, mem_binaryOrthogonal]
  constructor
  · intro hr c hc
    obtain ⟨q, rfl⟩ := modTwoProj_surjective n c
    rw [binaryHyperbolicPair_symm]
    exact (hyperbolicPair_two_dvd_iff q r).mp (hr q hc)
  · intro hr q hq
    rw [hyperbolicPair_two_dvd_iff, binaryHyperbolicPair_symm]
    exact hr (modTwoProj n q) hq

/-- A binary linear code is self-dual (`C⊥ = C`) if and only if its Construction A lattice
in `SplitCharge n` is self-dual with respect to `(2 : ℤ) ∣ ⟪·, ·⟫`. -/
theorem constructionA_selfDual_iff {n : ℕ}
    (C : Submodule (ZMod 2) (BinaryCodeword n)) :
    IsSelfDualCode C ↔
      ∀ r : SplitCharge n,
        (∀ q ∈ constructionALattice C, (2 : ℤ) ∣ SplitCharge.hyperbolicPair q r) ↔
          r ∈ constructionALattice C := by
  constructor
  · intro hSelfDual r
    have hSet := constructionA_dual_eq_constructionA_perp C
    rw [hSelfDual] at hSet
    have hr := Set.ext_iff.mp hSet r
    simpa [Set.mem_ofPred_eq, SetLike.mem_coe] using hr
  · intro hLat
    ext c
    obtain ⟨r, rfl⟩ := modTwoProj_surjective n c
    have hr := hLat r
    have hSet := Set.ext_iff.mp (constructionA_dual_eq_constructionA_perp C) r
    simp only [Set.mem_ofPred_eq, SetLike.mem_coe, mem_constructionALattice] at hSet hr
    exact hSet.symm.trans hr

/-- Dymarsky–Shapere Eq. (3.38) diagonal split readout:
`splitQuadraticForm n (toDiagonalSplitSpace q) = 2 * hyperbolicNorm q`,
matching `(k_L^2 - k_R^2)` at `k_L = (m + w)/√2`, `k_R = (m - w)/√2` up to the `2` normalization
of `SplitCharge`. -/
theorem splitQuadraticForm_toDiagonalSplitSpace_eq {n : ℕ} (q : SplitCharge n) :
    splitQuadraticForm n (SplitCharge.toDiagonalSplitSpace q) =
      (2 : ℝ) * (SplitCharge.hyperbolicNorm q : ℝ) := by
  rw [splitQuadraticForm_apply, Fintype.sum_sum_type]
  unfold SplitCharge.toDiagonalSplitSpace SplitCharge.hyperbolicNorm SplitCharge.hyperbolicPair
    SplitCharge.momentum SplitCharge.winding
  simp only [splitWeight_inl, splitWeight_inr, one_mul, neg_mul, ← Finset.sum_add_distrib]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Binary momentum-winding swap (T-duality on `(ZMod 2)^n × (ZMod 2)^n`). -/
def binarySwap {n : ℕ} (c : BinaryCodeword n) : BinaryCodeword n :=
  (c.2, c.1)

@[simp]
theorem binarySwap_apply {n : ℕ} (c : BinaryCodeword n) :
    binarySwap c = (c.2, c.1) :=
  rfl

theorem modTwoProj_chargeSwap (n : ℕ) (q : SplitCharge n) :
    modTwoProj n (chargeSwapLinearEquiv n q) = binarySwap (modTwoProj n q) :=
  rfl

theorem modTwoProj_chargeParityTwist (n : ℕ) (q : SplitCharge n) :
    modTwoProj n (chargeParityTwistLinearEquiv n q) = modTwoProj n q := by
  ext i <;>
    simp only [modTwoProj_apply, chargeParityTwistLinearEquiv_apply, Pi.neg_apply,
      Int.cast_neg, CharTwo.neg_eq]

/-- Covariance of Construction A under Narain T-duality (`chargeSwapLinearEquiv`):
`(chargeSwapLinearEquiv n q) ∈ Λ(C)` iff `(modTwoProj n q)` swaps into `C`. -/
theorem chargeSwap_mem_constructionALattice_iff {n : ℕ}
    (C : Submodule (ZMod 2) (BinaryCodeword n)) (q : SplitCharge n) :
    chargeSwapLinearEquiv n q ∈ constructionALattice C ↔
      binarySwap (modTwoProj n q) ∈ C :=
  Iff.rfl

/-- Exact invariance of every Construction A lattice under the Narain CPT parity twist
`chargeParityTwistLinearEquiv`. -/
theorem chargeParityTwist_mem_constructionALattice_iff {n : ℕ}
    (C : Submodule (ZMod 2) (BinaryCodeword n)) (q : SplitCharge n) :
    chargeParityTwistLinearEquiv n q ∈ constructionALattice C ↔
      q ∈ constructionALattice C := by
  simp only [mem_constructionALattice, modTwoProj_chargeParityTwist]

section NoncommutativePauli

/-- Concrete integer Pauli-X matrix in the noncommutative matrix ring `Matrix (Fin 2) (Fin 2) ℤ`. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℤ :=
  !![0, 1; 1, 0]

/-- Concrete integer Pauli-Z matrix in the noncommutative matrix ring `Matrix (Fin 2) (Fin 2) ℤ`. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℤ :=
  !![1, 0; 0, -1]

/-- Single-qubit integer Pauli word `X^a Z^b` for `(a, b) ∈ ZMod 2 × ZMod 2`. -/
def pauliWord (a b : ZMod 2) : Matrix (Fin 2) (Fin 2) ℤ :=
  (if a = 0 then 1 else pauliX) * (if b = 0 then 1 else pauliZ)

/-- Fundamental noncommutativity witness: `X Z = - Z X` in `Matrix (Fin 2) (Fin 2) ℤ`. -/
theorem pauliX_mul_pauliZ_eq_neg : pauliX * pauliZ = -(pauliZ * pauliX) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliX, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

theorem pauliX_mul_pauliZ_ne_comm : pauliX * pauliZ ≠ pauliZ * pauliX := by
  intro h
  have hEntry := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 1) h
  norm_num [pauliX, pauliZ, Matrix.mul_apply, Fin.sum_univ_two] at hEntry

/-- Per-qubit commutation sign `(-1)^(a₁ b₂ + b₁ a₂)` in `ℤ`. -/
def pauliSiteSign (a₁ b₁ a₂ b₂ : ZMod 2) : ℤ :=
  if a₁ * b₂ + b₁ * a₂ = 0 then 1 else -1

private theorem zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Exact single-qubit graded commutation law in `Matrix (Fin 2) (Fin 2) ℤ`:
`pauliWord a₁ b₁ * pauliWord a₂ b₂ = pauliSiteSign a₁ b₁ a₂ b₂ • (pauliWord a₂ b₂ * pauliWord a₁ b₁)`. -/
theorem pauliWord_comm_sign (a₁ b₁ a₂ b₂ : ZMod 2) :
    pauliWord a₁ b₁ * pauliWord a₂ b₂ =
      pauliSiteSign a₁ b₁ a₂ b₂ • (pauliWord a₂ b₂ * pauliWord a₁ b₁) := by
  rcases zmod2_cases a₁ with rfl | rfl <;>
    rcases zmod2_cases b₁ with rfl | rfl <;>
    rcases zmod2_cases a₂ with rfl | rfl <;>
    rcases zmod2_cases b₂ with rfl | rfl <;>
    ( ext i j
      fin_cases i <;> fin_cases j <;>
        simp [pauliWord, pauliSiteSign, pauliX, pauliZ, Matrix.mul_apply,
          Matrix.one_apply, Fin.sum_univ_two, CharTwo.add_self_eq_zero] )

/-- Per-qubit transpose/reality sign `(-1)^(a b)` in `ℤ`: `X^a Z^b` is symmetric when `a b = 0`
and skew-symmetric (`-i Y`) when `a b = 1`. -/
def pauliRealSign (a b : ZMod 2) : ℤ :=
  if a * b = 0 then 1 else -1

theorem pauliWord_transpose_sign (a b : ZMod 2) :
    Matrix.transpose (pauliWord a b) = pauliRealSign a b • pauliWord a b := by
  rcases zmod2_cases a with rfl | rfl <;>
    rcases zmod2_cases b with rfl | rfl <;>
    ( ext i j
      fin_cases i <;> fin_cases j <;>
        simp [pauliWord, pauliRealSign, pauliX, pauliZ, Matrix.transpose_apply] )

/-- Total tensor-product commutation sign `∏ i, (-1)^(α₁ i * β₂ i + β₁ i * α₂ i)` over `n` qubits. -/
def pauliTotalCommSign {n : ℕ} (c₁ c₂ : BinaryCodeword n) : ℤ :=
  ∏ i : Fin n, pauliSiteSign (c₁.1 i) (c₁.2 i) (c₂.1 i) (c₂.2 i)

/-- Total tensor-product reality/transpose sign `∏ i, (-1)^(α i * β i)` over `n` qubits. -/
def pauliTotalRealSign {n : ℕ} (c : BinaryCodeword n) : ℤ :=
  ∏ i : Fin n, pauliRealSign (c.1 i) (c.2 i)

private theorem prod_sign_eq_if_sum {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → ZMod 2) :
    (∏ i ∈ s, if f i = 0 then (1 : ℤ) else -1) =
      if (∑ i ∈ s, f i) = 0 then 1 else -1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih]
      rcases zmod2_cases (f a) with h0 | h1 <;>
        rcases zmod2_cases (∑ x ∈ s, f x) with hs0 | hs1 <;>
        simp [*, CharTwo.add_self_eq_zero]

theorem pauliTotalCommSign_eq {n : ℕ} (c₁ c₂ : BinaryCodeword n) :
    pauliTotalCommSign c₁ c₂ = if binaryHyperbolicPair c₁ c₂ = 0 then 1 else -1 := by
  dsimp only [pauliTotalCommSign, pauliSiteSign, binaryHyperbolicPair]
  exact prod_sign_eq_if_sum Finset.univ (fun i => c₁.1 i * c₂.2 i + c₁.2 i * c₂.1 i)

theorem pauliTotalRealSign_eq {n : ℕ} (c : BinaryCodeword n) :
    pauliTotalRealSign c = if binaryRealWeight c = 0 then 1 else -1 := by
  dsimp only [pauliTotalRealSign, pauliRealSign, binaryRealWeight]
  exact prod_sign_eq_if_sum Finset.univ (fun i => c.1 i * c.2 i)

/-- For every number of qubits `n : ℕ`, global Pauli operator commutativity (`pauliTotalCommSign = 1`)
is equivalent to `binaryHyperbolicPair = 0` and to `2 ∣ hyperbolicPair` for all Construction A lifts. -/
theorem pauliTotalCommSign_eq_one_iff_dvd {n : ℕ} (q r : SplitCharge n) :
    pauliTotalCommSign (modTwoProj n q) (modTwoProj n r) = 1 ↔
      (2 : ℤ) ∣ SplitCharge.hyperbolicPair q r := by
  rw [pauliTotalCommSign_eq, hyperbolicPair_two_dvd_iff]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact ⟨fun h1 => absurd h1 (by decide), fun h0 => absurd h0 h⟩

/-- For every number of qubits `n : ℕ`, global real/transpose symmetry (`pauliTotalRealSign = 1`)
is equivalent to `binaryRealWeight = 0` and to `4 ∣ hyperbolicNorm` (even Lorentzian lattice). -/
theorem pauliTotalRealSign_eq_one_iff_dvd {n : ℕ} (q : SplitCharge n) :
    pauliTotalRealSign (modTwoProj n q) = 1 ↔
      (4 : ℤ) ∣ SplitCharge.hyperbolicNorm q := by
  rw [pauliTotalRealSign_eq, hyperbolicNorm_four_dvd_iff]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact ⟨fun h1 => absurd h1 (by decide), fun h0 => absurd h0 h⟩

end NoncommutativePauli

section ConcreteSelfDualRealWitnesses

private theorem zmod2_add_eq_zero_imp_eq {a b : ZMod 2} (h : a + b = 0) : a = b := by
  calc
    a = a + 0 := (add_zero a).symm
    _ = a + (b + b) := by rw [CharTwo.add_self_eq_zero b]
    _ = (a + b) + b := (add_assoc a b b).symm
    _ = 0 + b := by rw [h]
    _ = b := zero_add b

/-- The 1-qubit real self-dual code `C_Z = {(0,0), (0,1)}` generated by single-qubit `Z`
(Dymarsky–Shapere Section 6.1, corresponding to the self-dual square lattice in `ℝ^{1,1}`). -/
def singleZCode : Submodule (ZMod 2) (BinaryCodeword 1) where
  carrier := {c | c.1 0 = 0}
  zero_mem' := rfl
  add_mem' {u v} hu hv := by
    change u.1 0 = 0 at hu
    change v.1 0 = 0 at hv
    change u.1 0 + v.1 0 = 0
    simp [hu, hv]
  smul_mem' k {v} hv := by
    change v.1 0 = 0 at hv
    change k * v.1 0 = 0
    simp [hv]

theorem singleZCode_isReal : IsRealStabilizerCode singleZCode := by
  intro c hc
  change c.1 0 = 0 at hc
  simp [binaryRealWeight, hc]

theorem singleZCode_isSelfDual : IsSelfDualCode singleZCode := by
  ext v
  simp only [mem_binaryOrthogonal]
  constructor
  · intro hv
    have hz : ((0, fun _ : Fin 1 => (1 : ZMod 2)) : BinaryCodeword 1) ∈ singleZCode := rfl
    have hPair := hv _ hz
    simpa [binaryHyperbolicPair, singleZCode] using hPair
  · intro hv c hc
    change v.1 0 = 0 at hv
    change c.1 0 = 0 at hc
    simp [binaryHyperbolicPair, hv, hc]

theorem singleZCode_lattice_even_and_selfDual :
    (∀ q ∈ constructionALattice singleZCode, (4 : ℤ) ∣ SplitCharge.hyperbolicNorm q) ∧
    (∀ r : SplitCharge 1,
      (∀ q ∈ constructionALattice singleZCode, (2 : ℤ) ∣ SplitCharge.hyperbolicPair q r) ↔
        r ∈ constructionALattice singleZCode) :=
  ⟨fun _ hq => constructionA_even_of_realCode singleZCode_isReal hq,
   (constructionA_selfDual_iff singleZCode).mp singleZCode_isSelfDual⟩

/-- The 2-qubit Bell stabilizer code `⟨X₁X₂, Z₁Z₂⟩` realized as the parity kernel
`{c | c.1 0 = c.1 1 ∧ c.2 0 = c.2 1}`. -/
def bellCode2 : Submodule (ZMod 2) (BinaryCodeword 2) where
  carrier := {c | c.1 0 = c.1 1 ∧ c.2 0 = c.2 1}
  zero_mem' := ⟨rfl, rfl⟩
  add_mem' {u v} hu hv :=
    ⟨by simp [hu.1, hv.1], by simp [hu.2, hv.2]⟩
  smul_mem' k {v} hv :=
    ⟨by simp [hv.1], by simp [hv.2]⟩

theorem bellCode2_isReal : IsRealStabilizerCode bellCode2 := by
  intro c hc
  rcases hc with ⟨h1, h2⟩
  simp only [binaryRealWeight, Fin.sum_univ_two, h1, h2]
  exact CharTwo.add_self_eq_zero _

theorem bellCode2_isSelfDual : IsSelfDualCode bellCode2 := by
  ext v
  simp only [mem_binaryOrthogonal]
  constructor
  · intro hv
    have hgX : ((fun _ : Fin 2 => (1 : ZMod 2)), (0 : Fin 2 → ZMod 2)) ∈ bellCode2 :=
      ⟨rfl, rfl⟩
    have hgZ : ((0 : Fin 2 → ZMod 2), (fun _ : Fin 2 => (1 : ZMod 2))) ∈ bellCode2 :=
      ⟨rfl, rfl⟩
    have hvX := hv _ hgX
    have hvZ := hv _ hgZ
    simp only [binaryHyperbolicPair, Fin.sum_univ_two, Pi.zero_apply, mul_zero, add_zero,
      mul_one, zero_add] at hvX hvZ
    have h2 : v.2 0 = v.2 1 := zmod2_add_eq_zero_imp_eq hvX
    have h1 : v.1 0 = v.1 1 := zmod2_add_eq_zero_imp_eq hvZ
    exact ⟨h1, h2⟩
  · rintro ⟨hv1, hv2⟩ c ⟨hc1, hc2⟩
    simp only [binaryHyperbolicPair, Fin.sum_univ_two, hv1, hv2, hc1, hc2]
    exact CharTwo.add_self_eq_zero _

theorem bellCode2_lattice_even_and_selfDual :
    (∀ q ∈ constructionALattice bellCode2, (4 : ℤ) ∣ SplitCharge.hyperbolicNorm q) ∧
    (∀ r : SplitCharge 2,
      (∀ q ∈ constructionALattice bellCode2, (2 : ℤ) ∣ SplitCharge.hyperbolicPair q r) ↔
        r ∈ constructionALattice bellCode2) :=
  ⟨fun _ hq => constructionA_even_of_realCode bellCode2_isReal hq,
   (constructionA_selfDual_iff bellCode2).mp bellCode2_isSelfDual⟩

end ConcreteSelfDualRealWitnesses

section SaidiSuperNarainCodeBridges

open Matrix
open InfoGeometry.Superalgebra.GLpqRootWeightLattices

/-- **Bridge 1 (Hyperbolic Cell `U` = Isotropic Odd Roots of `sl(2|1)`):**
The `SplitCharge 1` pairing coincides with the Model II `sl(2|1)` Cartan/Gram matrix
`!![0, 1; 1, 0]` (`sl21Cartan 1`) on the Krein lightcone. -/
theorem hyperbolicPair_eq_matrix_gramC2 (q r : SplitCharge 1) :
    SplitCharge.hyperbolicPair q r =
      dotProduct ![q.1 0, q.2 0]
        ((!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![r.1 0, r.2 0]) := by
  unfold SplitCharge.hyperbolicPair SplitCharge.momentum SplitCharge.winding
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]

theorem hyperbolicPair_eq_sl21Cartan_model2 (q r : SplitCharge 1) :
    SplitCharge.hyperbolicPair q r =
      dotProduct ![q.1 0, q.2 0] ((sl21Cartan 1) *ᵥ ![r.1 0, r.2 0]) := by
  simpa [sl21Cartan] using hyperbolicPair_eq_matrix_gramC2 q r

theorem hyperbolicNorm_eq_sl21_quadForm_model2 (q : SplitCharge 1) :
    SplitCharge.hyperbolicNorm q =
      dotProduct ![q.1 0, q.2 0] ((sl21Cartan 1) *ᵥ ![q.1 0, q.2 0]) :=
  hyperbolicPair_eq_sl21Cartan_model2 q q

/-- The two fundamental basis charges `e₁ = (1, 0)` and `e₂ = (0, 1)` of `SplitCharge 1`
are isotropic (`norm = 0`, Krein lightcone) with unit mutual pairing `1`. -/
theorem splitCharge1_isotropic_odd_basis :
    SplitCharge.hyperbolicNorm ((![1], ![0]) : SplitCharge 1) = 0 ∧
    SplitCharge.hyperbolicNorm ((![0], ![1]) : SplitCharge 1) = 0 ∧
    SplitCharge.hyperbolicPair ((![1], ![0]) : SplitCharge 1) ((![0], ![1]) : SplitCharge 1) = 1 := by
  simp [SplitCharge.hyperbolicNorm, SplitCharge.hyperbolicPair,
    SplitCharge.momentum, SplitCharge.winding]

private theorem four_dvd_two_mul_sq_sub_sq_iff (m w : ℤ) :
    (4 : ℤ) ∣ 2 * (m ^ 2 - w ^ 2) ↔ (m : ZMod 2) = (w : ZMod 2) := by
  have hdvd : (4 : ℤ) ∣ 2 * (m ^ 2 - w ^ 2) ↔ (2 : ℤ) ∣ (m ^ 2 - w ^ 2) := by
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨k, by linarith⟩
    · rintro ⟨k, hk⟩
      exact ⟨k, by linarith⟩
  rw [hdvd, ← two_zmod_subsingleton_help]
  have hsq : ∀ x : ZMod 2, x ^ 2 = x := by
    intro x
    fin_cases x <;> rfl
  push_cast
  rw [hsq (m : ZMod 2), hsq (w : ZMod 2), sub_eq_zero]

/-- **Bridge 3 (Index-2 Congruence `diag(2, -2)` & Construction-A Parity Grading):**
1. The index-2 congruence `W₁ = !![1, 1; 1, -1]` (`|det W₁| = 2`) maps `!![0, 1; 1, 0]` to
   `!![2, 0; 0, -2]` and lifts `![q.1 0, q.2 0]` to `splitChargeToHyperbolicGrid 1 q`.
2. Its quadratic form `2 * (q.1 0 ^ 2 - q.2 0 ^ 2)` is divisible by `4` iff `modTwoProj 1 q`
   lies in the diagonal parity-even subspace `(m mod 2) = (w mod 2)`.
3. Under the real readout `toDiagonalSplitSpace q`, `splitQuadraticForm 1` equals
   `(2 : ℝ) * (hyperbolicNorm q : ℝ)` and `(hyperbolicGridNorm (splitChargeToHyperbolicGrid 1 q) : ℝ)`,
   so for any `IsRealStabilizerCode C` (`C : Submodule (ZMod 2) (BinaryCodeword 1)`),
   every `q ∈ constructionALattice C` satisfies `4 ∣ hyperbolicNorm q` and
   `8 ∣ hyperbolicGridNorm (splitChargeToHyperbolicGrid 1 q)`. -/
theorem constructionA_diagTwoMinusTwo_index2
    (C : Submodule (ZMod 2) (BinaryCodeword 1)) (hReal : IsRealStabilizerCode C)
    (q : SplitCharge 1) :
    let W1 : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 1, -1]
    let D2 : Matrix (Fin 2) (Fin 2) ℤ := !![2, 0; 0, -2]
    (W1ᵀ * !![0, 1; 1, 0] * W1 = D2 ∧ W1.det = -2) ∧
    (dotProduct ![q.1 0, q.2 0] (D2 *ᵥ ![q.1 0, q.2 0]) = 2 * (q.1 0 ^ 2 - q.2 0 ^ 2)) ∧
    ((4 : ℤ) ∣ dotProduct ![q.1 0, q.2 0] (D2 *ᵥ ![q.1 0, q.2 0]) ↔
      (modTwoProj 1 q).1 0 = (modTwoProj 1 q).2 0) ∧
    (splitQuadraticForm 1 (SplitCharge.toDiagonalSplitSpace q) =
      (hyperbolicGridNorm (splitChargeToHyperbolicGrid 1 q) : ℝ)) ∧
    (q ∈ constructionALattice C →
      (4 : ℤ) ∣ SplitCharge.hyperbolicNorm q ∧
      (8 : ℤ) ∣ hyperbolicGridNorm (splitChargeToHyperbolicGrid 1 q)) := by
  intro W1 D2
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [W1, D2, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [W1, Matrix.det_fin_two]
  · simp [D2, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    ring
  · have hquad :
        dotProduct ![q.1 0, q.2 0] (D2 *ᵥ ![q.1 0, q.2 0]) =
          2 * (q.1 0 ^ 2 - q.2 0 ^ 2) := by
      simp [D2, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      ring
    rw [hquad]
    exact four_dvd_two_mul_sq_sub_sq_iff (q.1 0) (q.2 0)
  · rw [splitQuadraticForm_toDiagonalSplitSpace_eq, splitChargeToHyperbolicGrid_norm]
    push_cast
    rfl
  · intro hq
    have h4 : (4 : ℤ) ∣ SplitCharge.hyperbolicNorm q :=
      constructionA_even_of_realCode hReal hq
    refine ⟨h4, ?_⟩
    rw [splitChargeToHyperbolicGrid_norm]
    rcases h4 with ⟨k, hk⟩
    exact ⟨k, by linarith⟩

end SaidiSuperNarainCodeBridges

end InfoGeometry.Algebraic.Split
