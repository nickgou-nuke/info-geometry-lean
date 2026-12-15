/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.NoncommRing
import InfoGeometry.Algebraic.SouriauCharacterPeirceCentralizer

/-!
# Split Von Neumann Commutants, `ker P₂ / ker P₀ / ker P₁` Quotients, Equivariance & Invariants

Extends `InfoGeometry.Algebraic.SouriauCharacterPeirceCentralizer` with the full algebraic
commutant/bicommutant, split corner-ring, submodule kernel/quotient, unit-stabilizer
equivariance, and cyclic scalar-invariant architecture:

1. **Commutant, Bicommutant (`S''' = S'`), Star-Invariance & Center (`[Ring A]`, `[StarRing A]`):**
   - `commutant S : Subring A` with `subset_bicommutant`, `commutant_antitone`,
     and von Neumann's triple-commutant collapse `triple_commutant_eq : S''' = S'`.
   - `commutant_singleton_eq_peirceCentralizer`, `commutant_star_mem` (for self-adjoint `S`),
     and `center_le_commutant` / `center_mem_peirce_laws` showing all commuting scalar/central
     invariants lie inside every commutant and inside `ker P₁`.
2. **Split Corner-Ring Isomorphism (`peirceCentralizerSplitRingEquiv`):**
   - `CornerRing P hP` carries `P A P` as a genuine unital associative ring (`1 = P`).
   - Explicit `RingEquiv`: `peirceCentralizer P ≃+* CornerRing P hP × CornerRing (1 - P) hQ`.
3. **Exact `ker P₂ / ker P₀ / ker P₁ / ker E_P` Submodules & Quotient Equivalence (`[Algebra ℝ A]`):**
   - `ker (peirceP1Lin P) = peirceCentralizerSubalgebra P`,
     `ker (peirceExpLin P) = range (peirceP1Lin P)`,
     `ker P₂ ⊓ ker P₀ = range P₁`, `ker P₂ ⊓ ker P₁ = range P₀`,
     `ker P₀ ⊓ ker P₁ = range P₂`.
   - Explicit quotient isomorphism `(A ⧸ LinearMap.ker (peirceExpLin P)) ≃ₗ[ℝ] peirceCentralizerSubalgebra P`.
4. **Unit-Conjugation Stabilizer Equivariance & Cyclic Scalar Invariants:**
   - `unit_stabilizes_iff_mem_centralizer` (`u P u⁻¹ = P ↔ u ∈ {P}'`), projector
     equivariance under all stabilizing units `u : Aˣ`, invisibility of `peirceP1` and invariance
     of `peirceConditionalExpectation` under every cyclic linear functional `τ(XY) = τ(YX)`.
   - Concrete finite-dimensional von Neumann bicommutant `M'' = M` witness for `ℝ × ℝ ⊂ M₂(ℝ)`
     (`bicommutant_matProj0_eq_centralizer`) together with `Matrix.trace` invariance laws.
-/

noncomputable section

open InfoGeometry.Core.PeirceDecomposition

namespace InfoGeometry.Algebraic.SouriauPeirce

/-! ### 1. Commutants, Bicommutant Collapse `S''' = S'`, Star Stability & Center -/

section Commutants

variable {A : Type*} [Ring A]

/-- Noncommutative commutant (centralizer) subring `S' = {X ∈ A | ∀ s ∈ S, s * X = X * s}`. -/
def commutant (S : Set A) : Subring A where
  carrier := {X | ∀ s ∈ S, s * X = X * s}
  zero_mem' s _ := by simp
  one_mem' s _ := by simp
  add_mem' {x y} hx hy s hs := by
    change ∀ t ∈ S, t * x = x * t at hx
    change ∀ t ∈ S, t * y = y * t at hy
    change s * (x + y) = (x + y) * s
    rw [mul_add, add_mul, hx s hs, hy s hs]
  neg_mem' {x} hx s hs := by
    change ∀ t ∈ S, t * x = x * t at hx
    change s * (-x) = (-x) * s
    rw [mul_neg, neg_mul, hx s hs]
  mul_mem' {x y} hx hy s hs := by
    change ∀ t ∈ S, t * x = x * t at hx
    change ∀ t ∈ S, t * y = y * t at hy
    change s * (x * y) = (x * y) * s
    calc
      s * (x * y) = (s * x) * y := (mul_assoc _ _ _).symm
      _ = (x * s) * y := by rw [hx s hs]
      _ = x * (s * y) := mul_assoc _ _ _
      _ = x * (y * s) := by rw [hy s hs]
      _ = (x * y) * s := (mul_assoc _ _ _).symm

@[simp]
theorem mem_commutant (S : Set A) (X : A) :
    X ∈ commutant S ↔ ∀ s ∈ S, s * X = X * s :=
  Iff.rfl

/-- Bicommutant inclusion `S ⊆ S''`. -/
theorem subset_bicommutant (S : Set A) :
    S ⊆ (commutant (commutant S : Set A) : Set A) := by
  intro s hs x hx
  exact (hx s hs).symm

/-- Antitonicity of the commutant operation: `S₁ ⊆ S₂ → S₂' ≤ S₁'`. -/
theorem commutant_antitone {S₁ S₂ : Set A} (h : S₁ ⊆ S₂) :
    commutant S₂ ≤ commutant S₁ := by
  intro X hX s hs
  exact hX s (h hs)

/-- Von Neumann's triple-commutant theorem (algebraic form): `S''' = S'` for every `S : Set A`. -/
theorem triple_commutant_eq (S : Set A) :
    commutant (commutant (commutant S : Set A) : Set A) = commutant S := by
  apply le_antisymm
  · exact commutant_antitone (subset_bicommutant S)
  · intro X hX y hy
    exact (hy X hX).symm

theorem commutant_singleton_eq_peirceCentralizer (P : A) :
    commutant ({P} : Set A) = peirceCentralizer P := by
  ext X
  simp

/-- Self-adjoint stability: if `S` is closed under `star`, then `commutant S` is closed under `star`. -/
theorem commutant_star_mem [StarRing A] (S : Set A) (hS : ∀ s ∈ S, star s ∈ S)
    {X : A} (hX : X ∈ commutant S) :
    star X ∈ commutant S := by
  intro s hs
  have hStar := hX (star s) (hS s hs)
  have hApply := congr_arg star hStar
  simp only [star_mul, star_star] at hApply
  exact hApply.symm

/-- All central (commuting scalar) invariants lie inside every commutant `commutant S`. -/
theorem center_le_commutant (S : Set A) :
    Subring.center A ≤ commutant S := by
  intro z hz s _
  exact (hz.comm s).symm

theorem center_mem_peirce_laws (P : A) (hP : P * P = P) {z : A} (hz : z ∈ Subring.center A) :
    z ∈ peirceCentralizer P ∧
      peirceP1 P z = 0 ∧
      peirceP2 P z + peirceP0 P z = z := by
  have hzCent : z ∈ peirceCentralizer P := (hz.comm P).symm
  have hzP1 : peirceP1 P z = 0 := (mem_peirceCentralizer_iff_ker_peirceP1 P hP z).mp hzCent
  have hzSplit : z = peirceP2 P z + peirceP0 P z :=
    (mem_peirceCentralizer_iff_eq_P2_add_P0 P hP z).mp hzCent
  exact ⟨hzCent, hzP1, hzSplit.symm⟩

end Commutants

/-! ### 2. Split Corner-Ring Isomorphism `{P}' ≃+* CornerRing P × CornerRing Q` -/

section SplitCornerRing

variable {A : Type*} [Ring A]

/-- Corner subalgebra `P A P` of an idempotent `P : A` equipped with its genuine unital
associative ring structure (unit `1 = P`). -/
@[ext]
structure CornerRing {A : Type*} [Ring A] (P : A) (hP : P * P = P) where
  val : A
  prop : P * val * P = val

theorem corner_mul_mem {A : Type*} [Ring A] {P : A} (hP : P * P = P) {a b : A}
    (ha : P * a * P = a) (hb : P * b * P = b) :
    P * (a * b) * P = a * b := by
  calc
    P * (a * b) * P = P * ((P * a * P) * (P * b * P)) * P := by rw [ha, hb]
    _ = ((P * P) * a * P) * (P * b * (P * P)) := by simp only [mul_assoc]
    _ = (P * a * P) * (P * b * P) := by rw [hP]
    _ = a * b := by rw [ha, hb]

instance instZeroCornerRing {A : Type*} [Ring A] (P : A) (hP : P * P = P) :
    Zero (CornerRing P hP) where
  zero := ⟨0, by simp⟩

instance instOneCornerRing {A : Type*} [Ring A] (P : A) (hP : P * P = P) :
    One (CornerRing P hP) where
  one := ⟨P, by rw [hP, hP]⟩

instance instAddCornerRing {A : Type*} [Ring A] (P : A) (hP : P * P = P) :
    Add (CornerRing P hP) where
  add a b := ⟨a.val + b.val, by rw [mul_add, add_mul, a.prop, b.prop]⟩

instance instNegCornerRing {A : Type*} [Ring A] (P : A) (hP : P * P = P) :
    Neg (CornerRing P hP) where
  neg a := ⟨-a.val, by rw [mul_neg, neg_mul, a.prop]⟩

instance instMulCornerRing {A : Type*} [Ring A] (P : A) (hP : P * P = P) :
    Mul (CornerRing P hP) where
  mul a b := ⟨a.val * b.val, corner_mul_mem hP a.prop b.prop⟩

instance instRingCornerRing {A : Type*} [Ring A] (P : A) (hP : P * P = P) :
    Ring (CornerRing P hP) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  natCast n := ⟨n • P, by simp only [mul_smul_comm, smul_mul_assoc, hP]⟩
  intCast z := ⟨z • P, by simp only [mul_smul_comm, smul_mul_assoc, hP]⟩
  natCast_zero := by
    ext
    change (0 : ℕ) • P = (0 : A)
    simp
  natCast_succ n := by
    ext
    change (n + 1 : ℕ) • P = n • P + P
    rw [succ_nsmul]
  intCast_ofNat n := by
    ext
    change (n : ℤ) • P = n • P
    simp
  intCast_negSucc n := by
    ext
    change Int.negSucc n • P = -(↑(n + 1) • P)
    rw [negSucc_zsmul]
  npow := npowRec
  npow_zero _ := rfl
  npow_succ _ _ := rfl
  add_assoc a b c := by ext; exact add_assoc _ _ _
  zero_add a := by ext; exact zero_add _
  add_zero a := by ext; exact add_zero _
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  neg_add_cancel a := by ext; exact neg_add_cancel _
  add_comm a b := by ext; exact add_comm _ _
  left_distrib a b c := by ext; exact left_distrib _ _ _
  right_distrib a b c := by ext; exact right_distrib _ _ _
  zero_mul a := by ext; exact zero_mul _
  mul_zero a := by ext; exact mul_zero _
  mul_assoc a b c := by ext; exact mul_assoc _ _ _
  one_mul a := by
    ext
    change P * a.val = a.val
    calc
      P * a.val = P * (P * a.val * P) := by rw [a.prop]
      _ = (P * P) * a.val * P := by simp only [mul_assoc]
      _ = P * a.val * P := by rw [hP]
      _ = a.val := a.prop
  mul_one a := by
    ext
    change a.val * P = a.val
    calc
      a.val * P = (P * a.val * P) * P := by rw [a.prop]
      _ = P * a.val * (P * P) := by simp only [mul_assoc]
      _ = P * a.val * P := by rw [hP]
      _ = a.val := a.prop

private theorem peirceP2_prop {P : A} (hP : P * P = P) (X : A) :
    P * peirceP2 P X * P = peirceP2 P X :=
  peirceP2_idem P hP X

private theorem peirceP0_prop {P : A} (hP : P * P = P) (X : A) :
    complementIdempotent P * peirceP0 P X * complementIdempotent P = peirceP0 P X :=
  peirceP0_idem P hP X

private theorem corner_sum_mem_centralizer {P : A} (hP : P * P = P)
    (a : CornerRing P hP) (b : CornerRing (complementIdempotent P) (complementIdempotent_sq P hP)) :
    a.val + b.val ∈ peirceCentralizer P := by
  rw [mem_peirceCentralizer_iff_ker_peirceP1 P hP]
  unfold peirceP1
  calc
    P * (a.val + b.val) * complementIdempotent P +
        complementIdempotent P * (a.val + b.val) * P
        = P * (P * a.val * P) * complementIdempotent P +
            P * (complementIdempotent P * b.val * complementIdempotent P) * complementIdempotent P +
            complementIdempotent P * (P * a.val * P) * P +
            complementIdempotent P * (complementIdempotent P * b.val * complementIdempotent P) * P := by
          rw [a.prop, b.prop]
          noncomm_ring
    _ = 0 := by
          simp only [mul_assoc, idempotent_mul_complement P hP, complement_mul_idempotent P hP,
            idempotent_complement_nested P hP, complement_idempotent_nested P hP,
            mul_zero, zero_mul, add_zero]

/-- Explicit ring isomorphism splitting the commutant subring `{P}'` into the direct product of
its two orthogonal Peirce corner rings `CornerRing P × CornerRing (1 - P)`. -/
def peirceCentralizerSplitRingEquiv (P : A) (hP : P * P = P) :
    peirceCentralizer P ≃+*
      CornerRing P hP × CornerRing (complementIdempotent P) (complementIdempotent_sq P hP) where
  toFun X :=
    (⟨peirceP2 P X.1, peirceP2_prop hP X.1⟩, ⟨peirceP0 P X.1, peirceP0_prop hP X.1⟩)
  invFun ab :=
    ⟨ab.1.val + ab.2.val, corner_sum_mem_centralizer hP ab.1 ab.2⟩
  left_inv X := by
    ext
    exact ((mem_peirceCentralizer_iff_eq_P2_add_P0 P hP X.1).mp X.2).symm
  right_inv ab := by
    ext
    · change peirceP2 P (ab.1.val + ab.2.val) = ab.1.val
      unfold peirceP2
      calc
        P * (ab.1.val + ab.2.val) * P
            = P * ab.1.val * P + P * (complementIdempotent P * ab.2.val * complementIdempotent P) * P := by
              rw [ab.2.prop]; noncomm_ring
        _ = ab.1.val + 0 := by
              simp only [mul_assoc, idempotent_complement_nested P hP, zero_mul, ab.1.prop]
        _ = ab.1.val := add_zero _
    · change peirceP0 P (ab.1.val + ab.2.val) = ab.2.val
      unfold peirceP0
      calc
        complementIdempotent P * (ab.1.val + ab.2.val) * complementIdempotent P
            = complementIdempotent P * (P * ab.1.val * P) * complementIdempotent P +
                complementIdempotent P * ab.2.val * complementIdempotent P := by
              rw [ab.1.prop]; noncomm_ring
        _ = 0 + ab.2.val := by
              simp only [mul_assoc, complement_idempotent_nested P hP, zero_mul, ab.2.prop]
        _ = ab.2.val := zero_add _
  map_mul' X Y := by
    have hSplit := peirceCentralizer_mul_splits P hP Y.1 X.2
    ext
    · change peirceP2 P (X.1 * Y.1) = peirceP2 P X.1 * peirceP2 P Y.1
      exact hSplit.1
    · change peirceP0 P (X.1 * Y.1) = peirceP0 P X.1 * peirceP0 P Y.1
      exact hSplit.2
  map_add' X Y := by
    ext
    · change peirceP2 P (X.1 + Y.1) = peirceP2 P X.1 + peirceP2 P Y.1
      unfold peirceP2
      noncomm_ring
    · change peirceP0 P (X.1 + Y.1) = peirceP0 P X.1 + peirceP0 P Y.1
      unfold peirceP0
      noncomm_ring

end SplitCornerRing

/-! ### 3. `ker P₂ / ker P₀ / ker P₁` Submodules & Quotient Equivalence (`[Algebra ℝ A]`) -/

section QuotientStructure

variable {A : Type*} [Ring A] [Algebra ℝ A]

/-- Noncommutative centralizer `{P}'` bundled as an `ℝ`-subalgebra of `A`. -/
def peirceCentralizerSubalgebra (P : A) : Subalgebra ℝ A where
  carrier := (peirceCentralizer P : Set A)
  mul_mem' ha hb := (peirceCentralizer P).mul_mem ha hb
  one_mem' := (peirceCentralizer P).one_mem
  add_mem' ha hb := (peirceCentralizer P).add_mem ha hb
  zero_mem' := (peirceCentralizer P).zero_mem
  algebraMap_mem' r := by
    change P * algebraMap ℝ A r = algebraMap ℝ A r * P
    exact (Algebra.commutes r P).symm

@[simp]
theorem mem_peirceCentralizerSubalgebra (P X : A) :
    X ∈ peirceCentralizerSubalgebra P ↔ P * X = X * P :=
  Iff.rfl

/-- `ℝ`-linear projector `P₂(X) = P * X * P`. -/
def peirceP2Lin (P : A) : A →ₗ[ℝ] A where
  toFun := peirceP2 P
  map_add' X Y := by unfold peirceP2; noncomm_ring
  map_smul' r X := by simp [peirceP2]

/-- `ℝ`-linear projector `P₀(X) = Q * X * Q`. -/
def peirceP0Lin (P : A) : A →ₗ[ℝ] A where
  toFun := peirceP0 P
  map_add' X Y := by unfold peirceP0; noncomm_ring
  map_smul' r X := by simp [peirceP0]

/-- `ℝ`-linear odd projector `P₁(X) = P * X * Q + Q * X * P`. -/
def peirceP1Lin (P : A) : A →ₗ[ℝ] A where
  toFun := peirceP1 P
  map_add' X Y := by unfold peirceP1; noncomm_ring
  map_smul' r X := by simp [peirceP1, smul_add]

/-- `ℝ`-linear conditional expectation `E_P(X) = P₂(X) + P₀(X)`. -/
def peirceExpLin (P : A) : A →ₗ[ℝ] A where
  toFun := peirceConditionalExpectation P
  map_add' X Y := by unfold peirceConditionalExpectation peirceP2 peirceP0; noncomm_ring
  map_smul' r X := by simp [peirceConditionalExpectation, peirceP2, peirceP0, smul_add]

theorem ker_peirceP1Lin_eq_centralizer (P : A) (hP : P * P = P) :
    LinearMap.ker (peirceP1Lin P) = Subalgebra.toSubmodule (peirceCentralizerSubalgebra P) := by
  ext X
  rw [LinearMap.mem_ker]
  change peirceP1 P X = 0 ↔ P * X = X * P
  rw [← mem_peirceCentralizer, mem_peirceCentralizer_iff_ker_peirceP1 P hP]

theorem ker_peirceExpLin_eq_range_peirceP1Lin (P : A) (hP : P * P = P) :
    LinearMap.ker (peirceExpLin P) = LinearMap.range (peirceP1Lin P) := by
  ext X
  simp only [LinearMap.mem_ker, LinearMap.mem_range, peirceExpLin, peirceP1Lin,
    LinearMap.coe_mk, AddHom.coe_mk]
  rw [peirceConditionalExpectation_ker_eq_odd]
  constructor
  · intro hOdd
    exact ⟨X, hOdd.symm⟩
  · rintro ⟨Y, rfl⟩
    exact (peirceP1_idem P hP Y).symm

theorem ker_peirceP2_inf_ker_peirceP0_eq_range_peirceP1 (P : A) (hP : P * P = P) :
    LinearMap.ker (peirceP2Lin P) ⊓ LinearMap.ker (peirceP0Lin P) =
      LinearMap.range (peirceP1Lin P) := by
  ext X
  simp only [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_range, peirceP2Lin, peirceP0Lin,
    peirceP1Lin, LinearMap.coe_mk, AddHom.coe_mk]
  constructor
  · intro ⟨h2, h0⟩
    refine ⟨X, ?_⟩
    have hOdd : IsPeirceOdd P X := ⟨h2, h0⟩
    exact ((isPeirceOdd_iff_eq_peirceP1 P hP X).mp hOdd).symm
  · rintro ⟨Y, rfl⟩
    exact ⟨peirceP2_peirceP1 P hP Y, peirceP0_peirceP1 P hP Y⟩

theorem ker_peirceP2_inf_ker_peirceP1_eq_range_peirceP0 (P : A) (hP : P * P = P) :
    LinearMap.ker (peirceP2Lin P) ⊓ LinearMap.ker (peirceP1Lin P) =
      LinearMap.range (peirceP0Lin P) := by
  ext X
  simp only [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_range, peirceP2Lin, peirceP1Lin,
    peirceP0Lin, LinearMap.coe_mk, AddHom.coe_mk]
  constructor
  · intro ⟨h2, h1⟩
    change peirceP2 P X = 0 at h2
    change peirceP1 P X = 0 at h1
    refine ⟨X, ?_⟩
    have hRes := peirce_resolution P X
    rw [h2, h1, zero_add, zero_add] at hRes
    exact hRes
  · rintro ⟨Y, rfl⟩
    exact ⟨peirceP2_peirceP0 P hP Y, peirceP1_peirceP0 P hP Y⟩

theorem ker_peirceP0_inf_ker_peirceP1_eq_range_peirceP2 (P : A) (hP : P * P = P) :
    LinearMap.ker (peirceP0Lin P) ⊓ LinearMap.ker (peirceP1Lin P) =
      LinearMap.range (peirceP2Lin P) := by
  ext X
  simp only [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_range, peirceP0Lin, peirceP1Lin,
    peirceP2Lin, LinearMap.coe_mk, AddHom.coe_mk]
  constructor
  · intro ⟨h0, h1⟩
    change peirceP0 P X = 0 at h0
    change peirceP1 P X = 0 at h1
    refine ⟨X, ?_⟩
    have hRes := peirce_resolution P X
    rw [h0, h1, add_zero, add_zero] at hRes
    exact hRes
  · rintro ⟨Y, rfl⟩
    exact ⟨peirceP0_peirceP2 P hP Y, peirceP1_peirceP2 P hP Y⟩

/-- Explicit quotient linear equivalence identifying `A ⧸ ker E_P` (equivalently `A ⧸ range P₁`)
with the commutant subalgebra `{P}'`. -/
def peirceQuotientEquivCentralizer (P : A) (hP : P * P = P) :
    (A ⧸ LinearMap.ker (peirceExpLin P)) ≃ₗ[ℝ]
      Subalgebra.toSubmodule (peirceCentralizerSubalgebra P) :=
  let φ : A →ₗ[ℝ] Subalgebra.toSubmodule (peirceCentralizerSubalgebra P) :=
    (peirceExpLin P).codRestrict (Subalgebra.toSubmodule (peirceCentralizerSubalgebra P)) fun X =>
      (mem_peirceCentralizerSubalgebra P (peirceConditionalExpectation P X)).mpr
        ((mem_peirceCentralizer P (peirceConditionalExpectation P X)).mp
          (peirceConditionalExpectation_mem_centralizer P hP X))
  have hKer : LinearMap.ker φ = LinearMap.ker (peirceExpLin P) :=
    LinearMap.ker_codRestrict _ _ _
  have hSurj : Function.Surjective φ := by
    rintro ⟨X, hX⟩
    have hXC : X ∈ peirceCentralizer P :=
      (mem_peirceCentralizer P X).mpr ((mem_peirceCentralizerSubalgebra P X).mp hX)
    refine ⟨X, ?_⟩
    ext
    exact ((mem_peirceCentralizer_iff_eq_P2_add_P0 P hP X).mp hXC).symm
  (Submodule.quotEquivOfEq (LinearMap.ker (peirceExpLin P)) (LinearMap.ker φ) hKer.symm).trans
    (φ.quotKerEquivOfSurjective hSurj)

end QuotientStructure

/-! ### 4. Unit-Conjugation Stabilizer Equivariance, Cyclic Invariants & Finite Bicommutant -/

section EquivarianceAndInvariants

variable {A : Type*} [Ring A]

/-- Unit-conjugation stabilizer characterization: an invertible element `u : Aˣ` stabilizes `P`
(`u * P * u⁻¹ = P`) if and only if `u` lies in `peirceCentralizer P`. -/
theorem unit_stabilizes_iff_mem_centralizer (P : A) (u : Aˣ) :
    (u : A) * P * (u⁻¹ : Aˣ) = P ↔ (u : A) ∈ peirceCentralizer P := by
  rw [mem_peirceCentralizer]
  constructor
  · intro hStab
    calc
      P * (u : A) = ((u : A) * P * (u⁻¹ : Aˣ)) * (u : A) := by rw [hStab]
      _ = (u : A) * P * ((u⁻¹ : Aˣ) * (u : A)) := by simp only [mul_assoc]
      _ = (u : A) * P * 1 := by rw [Units.inv_mul]
      _ = (u : A) * P := mul_one _
  · intro hComm
    calc
      (u : A) * P * (u⁻¹ : Aˣ) = P * (u : A) * (u⁻¹ : Aˣ) := by rw [hComm]
      _ = P * ((u : A) * (u⁻¹ : Aˣ)) := by simp only [mul_assoc]
      _ = P * 1 := by rw [Units.mul_inv]
      _ = P := mul_one _

private theorem unit_stabilizes_complement (P : A) (u : Aˣ)
    (hu : (u : A) * P * (u⁻¹ : Aˣ) = P) :
    (u : A) * complementIdempotent P * (u⁻¹ : Aˣ) = complementIdempotent P := by
  unfold complementIdempotent
  calc
    (u : A) * (1 - P) * (u⁻¹ : Aˣ)
        = (u : A) * (u⁻¹ : Aˣ) - (u : A) * P * (u⁻¹ : Aˣ) := by noncomm_ring
    _ = 1 - P := by rw [Units.mul_inv, hu]

private theorem unit_inv_mul_conj (u : Aˣ) (X : A) :
    (u⁻¹ : Aˣ) * ((u : A) * X * (u⁻¹ : Aˣ)) = X * (u⁻¹ : Aˣ) := by
  calc
    (u⁻¹ : Aˣ) * ((u : A) * X * (u⁻¹ : Aˣ))
        = ((u⁻¹ : Aˣ) * (u : A)) * (X * (u⁻¹ : Aˣ)) := by simp only [mul_assoc]
    _ = X * (u⁻¹ : Aˣ) := by rw [Units.inv_mul, one_mul]

theorem peirceP2_unit_equivariant (P : A) (u : Aˣ)
    (hu : (u : A) * P * (u⁻¹ : Aˣ) = P) (X : A) :
    peirceP2 P ((u : A) * X * (u⁻¹ : Aˣ)) = (u : A) * peirceP2 P X * (u⁻¹ : Aˣ) := by
  have hComm := (unit_stabilizes_iff_mem_centralizer P u).mp hu
  rw [mem_peirceCentralizer] at hComm
  have huInv : (u⁻¹ : Aˣ) * P = P * (u⁻¹ : Aˣ) := by
    calc
      (u⁻¹ : Aˣ) * P = (u⁻¹ : Aˣ) * ((u : A) * P * (u⁻¹ : Aˣ)) := by
            conv_lhs => rw [← hu]
      _ = P * (u⁻¹ : Aˣ) := unit_inv_mul_conj u P
  unfold peirceP2
  calc
    P * ((u : A) * X * (u⁻¹ : Aˣ)) * P
        = (P * (u : A)) * X * ((u⁻¹ : Aˣ) * P) := by simp only [mul_assoc]
    _ = ((u : A) * P) * X * (P * (u⁻¹ : Aˣ)) := by rw [← hComm, huInv]
    _ = (u : A) * (P * X * P) * (u⁻¹ : Aˣ) := by simp only [mul_assoc]

theorem peirceP0_unit_equivariant (P : A) (u : Aˣ)
    (hu : (u : A) * P * (u⁻¹ : Aˣ) = P) (X : A) :
    peirceP0 P ((u : A) * X * (u⁻¹ : Aˣ)) = (u : A) * peirceP0 P X * (u⁻¹ : Aˣ) := by
  have huQ := unit_stabilizes_complement P u hu
  have hCommQ : complementIdempotent P * (u : A) = (u : A) * complementIdempotent P := by
    calc
      complementIdempotent P * (u : A)
          = ((u : A) * complementIdempotent P * (u⁻¹ : Aˣ)) * (u : A) := by
            conv_lhs => rw [← huQ]
      _ = (u : A) * complementIdempotent P * ((u⁻¹ : Aˣ) * (u : A)) := by simp only [mul_assoc]
      _ = (u : A) * complementIdempotent P := by rw [Units.inv_mul, mul_one]
  have huInvQ : (u⁻¹ : Aˣ) * complementIdempotent P = complementIdempotent P * (u⁻¹ : Aˣ) := by
    calc
      (u⁻¹ : Aˣ) * complementIdempotent P
          = (u⁻¹ : Aˣ) * ((u : A) * complementIdempotent P * (u⁻¹ : Aˣ)) := by
            conv_lhs => rw [← huQ]
      _ = complementIdempotent P * (u⁻¹ : Aˣ) := unit_inv_mul_conj u (complementIdempotent P)
  unfold peirceP0
  calc
    complementIdempotent P * ((u : A) * X * (u⁻¹ : Aˣ)) * complementIdempotent P
        = (complementIdempotent P * (u : A)) * X * ((u⁻¹ : Aˣ) * complementIdempotent P) := by
          simp only [mul_assoc]
    _ = ((u : A) * complementIdempotent P) * X * (complementIdempotent P * (u⁻¹ : Aˣ)) := by
          rw [hCommQ, huInvQ]
    _ = (u : A) * (complementIdempotent P * X * complementIdempotent P) * (u⁻¹ : Aˣ) := by
          simp only [mul_assoc]

theorem peirceP1_unit_equivariant (P : A) (u : Aˣ)
    (hu : (u : A) * P * (u⁻¹ : Aˣ) = P) (X : A) :
    peirceP1 P ((u : A) * X * (u⁻¹ : Aˣ)) = (u : A) * peirceP1 P X * (u⁻¹ : Aˣ) := by
  have hRes := peirce_resolution P ((u : A) * X * (u⁻¹ : Aˣ))
  have hResX := peirce_resolution P X
  have h2 := peirceP2_unit_equivariant P u hu X
  have h0 := peirceP0_unit_equivariant P u hu X
  have hSub :
      ((u : A) * X * (u⁻¹ : Aˣ)) -
          (peirceP2 P ((u : A) * X * (u⁻¹ : Aˣ)) +
            peirceP0 P ((u : A) * X * (u⁻¹ : Aˣ))) =
        peirceP1 P ((u : A) * X * (u⁻¹ : Aˣ)) := by
    calc
      ((u : A) * X * (u⁻¹ : Aˣ)) -
          (peirceP2 P ((u : A) * X * (u⁻¹ : Aˣ)) +
            peirceP0 P ((u : A) * X * (u⁻¹ : Aˣ)))
          = (peirceP2 P ((u : A) * X * (u⁻¹ : Aˣ)) +
              peirceP1 P ((u : A) * X * (u⁻¹ : Aˣ)) +
              peirceP0 P ((u : A) * X * (u⁻¹ : Aˣ))) -
            (peirceP2 P ((u : A) * X * (u⁻¹ : Aˣ)) +
              peirceP0 P ((u : A) * X * (u⁻¹ : Aˣ))) := by
            conv_lhs => arg 1; rw [← hRes]
      _ = peirceP1 P ((u : A) * X * (u⁻¹ : Aˣ)) := by abel
  calc
    peirceP1 P ((u : A) * X * (u⁻¹ : Aˣ))
        = ((u : A) * X * (u⁻¹ : Aˣ)) -
            (peirceP2 P ((u : A) * X * (u⁻¹ : Aˣ)) +
              peirceP0 P ((u : A) * X * (u⁻¹ : Aˣ))) := hSub.symm
    _ = (u : A) * (X - (peirceP2 P X + peirceP0 P X)) * (u⁻¹ : Aˣ) := by
          rw [h2, h0]; noncomm_ring
    _ = (u : A) * peirceP1 P X * (u⁻¹ : Aˣ) := by
          have hSubX : X - (peirceP2 P X + peirceP0 P X) = peirceP1 P X := by
            calc
              X - (peirceP2 P X + peirceP0 P X)
                  = (peirceP2 P X + peirceP1 P X + peirceP0 P X) -
                      (peirceP2 P X + peirceP0 P X) := by
                    conv_lhs => arg 1; rw [← hResX]
              _ = peirceP1 P X := by abel
          rw [hSubX]

theorem peirceExp_unit_equivariant {B : Type*} [Ring B] [Algebra ℝ B] (P : B) (u : Bˣ)
    (hu : (u : B) * P * (u⁻¹ : Bˣ) = P) (X : B) :
    peirceConditionalExpectation P ((u : B) * X * (u⁻¹ : Bˣ)) =
      (u : B) * peirceConditionalExpectation P X * (u⁻¹ : Bˣ) := by
  unfold peirceConditionalExpectation
  rw [peirceP2_unit_equivariant P u hu X, peirceP0_unit_equivariant P u hu X]
  noncomm_ring

/-- Every cyclic linear functional (`τ (X * Y) = τ (Y * X)`) annihilates the odd Peirce
sector `peirceP1 P X`. -/
theorem cyclic_invariant_peirceP1_eq_zero {B : Type*} [Ring B] [Algebra ℝ B]
    (τ : B →ₗ[ℝ] ℝ) (hCyc : ∀ X Y : B, τ (X * Y) = τ (Y * X))
    (P : B) (hP : P * P = P) (X : B) :
    τ (peirceP1 P X) = 0 := by
  unfold peirceP1
  rw [map_add]
  have h1 : τ (P * X * complementIdempotent P) = 0 := by
    rw [mul_assoc, hCyc P (X * complementIdempotent P), mul_assoc,
      complement_mul_idempotent P hP, mul_zero, map_zero]
  have h2 : τ (complementIdempotent P * X * P) = 0 := by
    rw [mul_assoc, hCyc (complementIdempotent P) (X * P), mul_assoc,
      idempotent_mul_complement P hP, mul_zero, map_zero]
  rw [h1, h2, add_zero]

/-- Every cyclic linear functional is invariant under the conditional expectation `E_P`. -/
theorem cyclic_invariant_peirceExp_eq {B : Type*} [Ring B] [Algebra ℝ B]
    (τ : B →ₗ[ℝ] ℝ) (hCyc : ∀ X Y : B, τ (X * Y) = τ (Y * X))
    (P : B) (hP : P * P = P) (X : B) :
    τ (peirceConditionalExpectation P X) = τ X := by
  have hRes := peirce_resolution P X
  have hSum : X = peirceConditionalExpectation P X + peirceP1 P X := by
    unfold peirceConditionalExpectation
    calc
      X = peirceP2 P X + peirceP1 P X + peirceP0 P X := hRes.symm
      _ = (peirceP2 P X + peirceP0 P X) + peirceP1 P X := by abel
  conv_rhs => rw [hSum, map_add, cyclic_invariant_peirceP1_eq_zero τ hCyc P hP X, add_zero]

/-- Unit-conjugation invariance of every cyclic linear functional. -/
theorem cyclic_invariant_unit_conj {B : Type*} [Ring B] [Algebra ℝ B]
    (τ : B →ₗ[ℝ] ℝ) (hCyc : ∀ X Y : B, τ (X * Y) = τ (Y * X))
    (u : Bˣ) (X : B) :
    τ ((u : B) * X * (u⁻¹ : Bˣ)) = τ X := by
  rw [mul_assoc, hCyc (u : B) (X * (u⁻¹ : Bˣ)), mul_assoc, Units.inv_mul, mul_one]

/-- Explicit finite-dimensional von Neumann bicommutant theorem (`M'' = M`) for the split
diagonal algebra `peirceCentralizer matProj0 ≃+* ℝ × ℝ` inside `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem bicommutant_matProj0_eq_centralizer :
    commutant (commutant ({matProj0} : Set (Matrix (Fin 2) (Fin 2) ℝ)) : Set _) =
      peirceCentralizer matProj0 := by
  rw [commutant_singleton_eq_peirceCentralizer]
  ext X
  rw [mem_commutant, mem_peirceCentralizer_matProj0_iff]
  constructor
  · intro hBic
    have hProj : matProj0 ∈ peirceCentralizer matProj0 := by
      rw [mem_peirceCentralizer]
    have hComm := hBic matProj0 hProj
    exact (mem_peirceCentralizer_matProj0_iff X).mp hComm
  · rintro ⟨h01, h10⟩ Y hY
    simp only [SetLike.mem_coe, mem_peirceCentralizer_matProj0_iff] at hY
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, h01, h10, hY.1, hY.2, mul_comm]

/-- Specialization to `Matrix.trace`: trace annihilates the odd Peirce sector `P₁` and is
preserved by `peirceConditionalExpectation matProj0`. -/
theorem trace_peirceP1_matProj0_eq_zero (X : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix.trace (peirceP1 matProj0 X) = 0 :=
  cyclic_invariant_peirceP1_eq_zero (Matrix.traceLinearMap (Fin 2) ℝ ℝ)
    (fun A B => Matrix.trace_mul_comm A B) matProj0 matProj0_idem X

theorem trace_peirceExp_matProj0_eq (X : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix.trace (peirceConditionalExpectation matProj0 X) = Matrix.trace X :=
  cyclic_invariant_peirceExp_eq (Matrix.traceLinearMap (Fin 2) ℝ ℝ)
    (fun A B => Matrix.trace_mul_comm A B) matProj0 matProj0_idem X

/-- Explicit non-commutativity witness carried locally for `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem matProj0_E01_noncomm_vn :
    matProj0 * matE01 ≠ matE01 * matProj0 :=
  matProj0_E01_noncomm

end EquivarianceAndInvariants

end InfoGeometry.Algebraic.SouriauPeirce
