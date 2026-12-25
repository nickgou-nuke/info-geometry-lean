/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Lie Superalgebra `gl(p|q)` Root/Weight Lattices & Indefinite Grids `ℤ^{p,q}`

Formalizes Sections 2–4 of El Hassan Saidi,
*From Lie Superalgebra Root Lattices to Generalized Narain-Chern-Simons Theory* (`arXiv:2612.05626v1`):
1. `GLpqSuperalgebra p q R`: block `(p | q)` supermatrix algebra with `glpqParity`, `supertrace`,
   `glpqEvenPart` / `glpqOddPart` decomposition, super-cyclicity on homogeneous blocks,
   explicit non-commutativity witness `glpq_mul_noncomm` (`p + q ≥ 2`), and the
   `gl(p|q) ≃ gl(1) ⊕ sl(p|q)` split `glpqSlSplit` for `p ≠ q`.
2. `HyperbolicGrid p q`: indefinite lattice `ℤ^{p,q}` with bilinear pairing `etaPQ`,
   `hyperbolicGridPair`, `hyperbolicGridNorm`, `signatureIndex`, and causal trichotomy
   (`IsTimeLike`, `IsLightLike`, `IsSpaceLike`).
3. Euclidean `ℤ²` (`gl(2)`) and `ℤ³` (`gl(3)`) root/weight lattices:
   - `gl2RootGram`, index-2 sublattice `z2Sublattice_index2`, 1D discriminant `ℤ₂`,
   - `gl3RootGram`, `sl3Cartan`, `sl3WeightMatrixQ`, `sl3Cartan_mul_weight_eq_one`,
   - `sl3CosetHom : (Fin 2 → ℤ) →+ ZMod 3` and `sl3WeightLattice ⧸ sl3RootSubgroup ≃+ ZMod 3`,
   - 3-coset honeycomb partition `honeycombUnion` and involutive point reflection,
   - `S₃` Weyl reflections `sl3WeylS1`, `sl3WeylS2` (`s² = 1`, `det = -1`, `sᵀ * K * s = K`).
4. Hyperbolic `ℤ^{1,1}` (`gl(1|1)`), `ℤ^{2,1}` (`gl(2|1)` Models I/II/III, plus even-root Weyl
   reflections `sl21Model1EvenWeyl`, `sl21Model3EvenWeyl`), and `ℤ^{1,2}` (`gl(1|2)`
   Realizations I/II/III with both `gl12GramNegCentral` and `gl12GramPosCentral`, plus
   Euclidean `sl30Cartan`, `sl03Cartan`).
-/

namespace InfoGeometry.Superalgebra.GLpqRootWeightLattices

open scoped BigOperators
open Matrix

section SuperalgebraCore

/-- Matrix realization of the Lie superalgebra `gl(p|q)` over a scalar ring `R`. -/
abbrev GLpqSuperalgebra (p q : ℕ) (R : Type*) : Type _ :=
  Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) R

/-- `ℤ₂` grading on basis indices: `0` on the `p` bosonic indices, `1` on the `q` fermionic indices. -/
def glpqParity {p q : ℕ} : Fin p ⊕ Fin q → ZMod 2
  | Sum.inl _ => 0
  | Sum.inr _ => 1

/-- Supertrace `str(X) = tr(X₀₀) - tr(X₁₁)` on `GLpqSuperalgebra p q R`. -/
def supertrace {p q : ℕ} {R : Type*} [Ring R] (X : GLpqSuperalgebra p q R) : R :=
  (∑ i : Fin p, X (Sum.inl i) (Sum.inl i)) - (∑ a : Fin q, X (Sum.inr a) (Sum.inr a))

/-- Even (bosonic-diagonal block) projection `gl(p|q)_{0̄} = gl(p) ⊕ gl(q)`. -/
def glpqEvenPart {p q : ℕ} {R : Type*} [Ring R]
    (X : GLpqSuperalgebra p q R) : GLpqSuperalgebra p q R :=
  Matrix.fromBlocks
    (Matrix.of fun i j => X (Sum.inl i) (Sum.inl j)) 0
    0 (Matrix.of fun a b => X (Sum.inr a) (Sum.inr b))

/-- Odd (off-diagonal fermionic block) projection `gl(p|q)_{1̄} = (p, q̄) ⊕ (p̄, q)`. -/
def glpqOddPart {p q : ℕ} {R : Type*} [Ring R]
    (X : GLpqSuperalgebra p q R) : GLpqSuperalgebra p q R :=
  Matrix.fromBlocks
    0 (Matrix.of fun i b => X (Sum.inl i) (Sum.inr b))
    (Matrix.of fun a j => X (Sum.inr a) (Sum.inl j)) 0

theorem glpqEvenPart_add_oddPart {p q : ℕ} {R : Type*} [Ring R]
    (X : GLpqSuperalgebra p q R) :
    glpqEvenPart X + glpqOddPart X = X := by
  ext u v
  rcases u with i | a <;> rcases v with j | b <;>
    simp [glpqEvenPart, glpqOddPart]

theorem supertrace_add {p q : ℕ} {R : Type*} [Ring R]
    (X Y : GLpqSuperalgebra p q R) :
    supertrace (X + Y) = supertrace X + supertrace Y := by
  simp only [supertrace, Matrix.add_apply, Finset.sum_add_distrib]
  abel

theorem supertrace_sub {p q : ℕ} {R : Type*} [Ring R]
    (X Y : GLpqSuperalgebra p q R) :
    supertrace (X - Y) = supertrace X - supertrace Y := by
  simp only [supertrace, Matrix.sub_apply, Finset.sum_sub_distrib]
  abel

theorem supertrace_smul {p q : ℕ} {R : Type*} [CommRing R]
    (c : R) (X : GLpqSuperalgebra p q R) :
    supertrace (c • X) = c * supertrace X := by
  simp only [supertrace, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_sub]

theorem supertrace_oddPart {p q : ℕ} {R : Type*} [Ring R]
    (X : GLpqSuperalgebra p q R) :
    supertrace (glpqOddPart X) = 0 := by
  simp [supertrace, glpqOddPart]

theorem supertrace_one {p q : ℕ} {R : Type*} [Ring R] :
    supertrace (1 : GLpqSuperalgebra p q R) = (p : R) - (q : R) := by
  simp [supertrace]

theorem supertrace_mul_even_even {p q : ℕ} {R : Type*} [CommRing R]
    (X Y : GLpqSuperalgebra p q R) :
    supertrace (glpqEvenPart X * glpqEvenPart Y) =
      supertrace (glpqEvenPart Y * glpqEvenPart X) := by
  simp only [supertrace, glpqEvenPart, Matrix.fromBlocks_multiply,
    Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₂₂]
  have h1 :
      (∑ i : Fin p,
        ((Matrix.of fun r s => X (Sum.inl r) (Sum.inl s)) *
          (Matrix.of fun r s => Y (Sum.inl r) (Sum.inl s))) i i) =
      (∑ i : Fin p,
        ((Matrix.of fun r s => Y (Sum.inl r) (Sum.inl s)) *
          (Matrix.of fun r s => X (Sum.inl r) (Sum.inl s))) i i) :=
    Matrix.trace_mul_comm
      (Matrix.of fun r s => X (Sum.inl r) (Sum.inl s))
      (Matrix.of fun r s => Y (Sum.inl r) (Sum.inl s))
  have h2 :
      (∑ a : Fin q,
        ((Matrix.of fun r s => X (Sum.inr r) (Sum.inr s)) *
          (Matrix.of fun r s => Y (Sum.inr r) (Sum.inr s))) a a) =
      (∑ a : Fin q,
        ((Matrix.of fun r s => Y (Sum.inr r) (Sum.inr s)) *
          (Matrix.of fun r s => X (Sum.inr r) (Sum.inr s))) a a) :=
    Matrix.trace_mul_comm
      (Matrix.of fun r s => X (Sum.inr r) (Sum.inr s))
      (Matrix.of fun r s => Y (Sum.inr r) (Sum.inr s))
  rw [h1, h2]

theorem supertrace_mul_odd_odd {p q : ℕ} {R : Type*} [CommRing R]
    (X Y : GLpqSuperalgebra p q R) :
    supertrace (glpqOddPart X * glpqOddPart Y) =
      -supertrace (glpqOddPart Y * glpqOddPart X) := by
  simp only [supertrace, glpqOddPart, Matrix.fromBlocks_multiply,
    Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₂₂]
  have h1 :
      (∑ i : Fin p,
        ((Matrix.of fun r s => X (Sum.inl r) (Sum.inr s)) *
          (Matrix.of fun r s => Y (Sum.inr r) (Sum.inl s))) i i) =
      (∑ a : Fin q,
        ((Matrix.of fun r s => Y (Sum.inr r) (Sum.inl s)) *
          (Matrix.of fun r s => X (Sum.inl r) (Sum.inr s))) a a) :=
    Matrix.trace_mul_comm
      (Matrix.of fun r s => X (Sum.inl r) (Sum.inr s))
      (Matrix.of fun r s => Y (Sum.inr r) (Sum.inl s))
  have h2 :
      (∑ a : Fin q,
        ((Matrix.of fun r s => X (Sum.inr r) (Sum.inl s)) *
          (Matrix.of fun r s => Y (Sum.inl r) (Sum.inr s))) a a) =
      (∑ i : Fin p,
        ((Matrix.of fun r s => Y (Sum.inl r) (Sum.inr s)) *
          (Matrix.of fun r s => X (Sum.inr r) (Sum.inl s))) i i) :=
    Matrix.trace_mul_comm
      (Matrix.of fun r s => X (Sum.inr r) (Sum.inl s))
      (Matrix.of fun r s => Y (Sum.inl r) (Sum.inr s))
  rw [h1, h2, neg_sub]

theorem supertrace_mul_even_odd {p q : ℕ} {R : Type*} [Ring R]
    (X Y : GLpqSuperalgebra p q R) :
    supertrace (glpqEvenPart X * glpqOddPart Y) = 0 := by
  simp [supertrace, glpqEvenPart, glpqOddPart, Matrix.fromBlocks_multiply]

theorem supertrace_mul_odd_even {p q : ℕ} {R : Type*} [Ring R]
    (X Y : GLpqSuperalgebra p q R) :
    supertrace (glpqOddPart X * glpqEvenPart Y) = 0 := by
  simp [supertrace, glpqEvenPart, glpqOddPart, Matrix.fromBlocks_multiply]

/-- Explicit non-commutativity witness for `GLpqSuperalgebra p q ℤ` whenever `p + q ≥ 2`. -/
theorem glpq_mul_noncomm {p q : ℕ} (hpq : 2 ≤ p + q) :
    ∃ A B : GLpqSuperalgebra p q ℤ, A * B ≠ B * A := by
  have hcard : 1 < Fintype.card (Fin p ⊕ Fin q) := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    linarith [hpq]
  obtain ⟨u, v, huv⟩ := Fintype.exists_pair_of_one_lt_card hcard
  let A : GLpqSuperalgebra p q ℤ := Matrix.single u v 1
  let B : GLpqSuperalgebra p q ℤ := Matrix.single v u 1
  refine ⟨A, B, ?_⟩
  intro hcomm
  have hentry := congrArg (fun M : GLpqSuperalgebra p q ℤ => M u u) hcomm
  have hAB : (A * B) u u = 1 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single v]
    · simp [A, B]
    · intro w _ hw
      simp [A, hw.symm]
    · intro hv
      exact (hv (Finset.mem_univ v)).elim
  have hBA : (B * A) u u = 0 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun w _ => ?_
    simp only [B, mul_eq_zero]
    left
    rw [Matrix.single_apply, if_neg]
    rintro ⟨hvu, _⟩
    exact huv hvu.symm
  rw [hAB, hBA] at hentry
  exact one_ne_zero hentry

/-- Decomposition `gl(p|q) ≃ gl(1) ⊕ sl(p|q)` when `p ≠ q` over a characteristic-zero field. -/
def glpqSlSplit {p q : ℕ} {R : Type*} [Field R] [CharZero R]
    (_hne : p ≠ q) (X : GLpqSuperalgebra p q R) : R × GLpqSuperalgebra p q R :=
  let c := supertrace X / ((p : R) - (q : R))
  (c, X - c • (1 : GLpqSuperalgebra p q R))

theorem glpqSlSplit_spec {p q : ℕ} {R : Type*} [Field R] [CharZero R]
    (hne : p ≠ q) (X : GLpqSuperalgebra p q R) :
    (glpqSlSplit hne X).1 • (1 : GLpqSuperalgebra p q R) + (glpqSlSplit hne X).2 = X ∧
    supertrace (glpqSlSplit hne X).2 = 0 := by
  have hden : (p : R) - (q : R) ≠ 0 := by
    intro h
    apply hne
    exact Nat.cast_injective (sub_eq_zero.mp h)
  constructor
  · simp [glpqSlSplit]
  · simp only [glpqSlSplit, supertrace_sub, supertrace_smul, supertrace_one]
    rw [div_mul_cancel₀ _ hden, sub_self]

/-- Root parity and isotropy classification (Eqs. 10–11). -/
inductive RootParity : Type
  | even
  | oddIsotropic
  | oddNonIsotropic
  deriving DecidableEq, Repr

/-- Classify a root from its `ℤ₂` parity and squared norm `⟨α, α⟩`. -/
def classifyRootNorm (parity : ZMod 2) (norm : ℤ) : RootParity :=
  if parity = 0 then RootParity.even
  else if norm = 0 then RootParity.oddIsotropic
  else RootParity.oddNonIsotropic

end SuperalgebraCore

section HyperbolicGridSection

/-- Hyperbolic-like integer lattice `ℤ^{p,q} = (⊕_{i=1}^p ℤ b_i) ⊕ (⊕_{a=1}^q ℤ f_a)`. -/
abbrev HyperbolicGrid (p q : ℕ) : Type :=
  (Fin p → ℤ) × (Fin q → ℤ)

/-- Signature matrix `η_{p,q} = diag(I_p, -I_q)` on `Fin p ⊕ Fin q`. -/
def etaPQ (p q : ℕ) : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℤ :=
  Matrix.fromBlocks 1 0 0 (-1)

/-- Bilinear pairing `⟨x, y⟩ = ∑ x_i y_i - ∑ x_a y_a` on `HyperbolicGrid p q`. -/
def hyperbolicGridPair {p q : ℕ} (x y : HyperbolicGrid p q) : ℤ :=
  (∑ i : Fin p, x.1 i * y.1 i) - (∑ a : Fin q, x.2 a * y.2 a)

/-- Quadratic norm `⟨x, x⟩` on `HyperbolicGrid p q`. -/
def hyperbolicGridNorm {p q : ℕ} (x : HyperbolicGrid p q) : ℤ :=
  hyperbolicGridPair x x

/-- Signature imbalance index `ν = p - q` (Eq. 1). -/
def signatureIndex (p q : ℕ) : ℤ :=
  (p : ℤ) - (q : ℤ)

theorem etaPQ_symm (p q : ℕ) : (etaPQ p q)ᵀ = etaPQ p q := by
  unfold etaPQ
  rw [Matrix.fromBlocks_transpose]
  simp

theorem hyperbolicGridPair_symm {p q : ℕ} (x y : HyperbolicGrid p q) :
    hyperbolicGridPair x y = hyperbolicGridPair y x := by
  unfold hyperbolicGridPair
  congr 1 <;> refine Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem hyperbolicGridPair_eq_etaPQ {p q : ℕ} (x y : HyperbolicGrid p q) :
    hyperbolicGridPair x y =
      dotProduct (Sum.elim x.1 x.2) ((etaPQ p q) *ᵥ (Sum.elim y.1 y.2)) := by
  simp only [hyperbolicGridPair, etaPQ, dotProduct, Fintype.sum_sum_type, Matrix.mulVec,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.one_apply, Matrix.zero_apply, Matrix.neg_apply,
    Sum.elim_inl, Sum.elim_inr]
  have h1 :
      (∑ i : Fin p, x.1 i * ((∑ j : Fin p, (if i = j then (1 : ℤ) else 0) * y.1 j) +
        ∑ b : Fin q, 0 * y.2 b)) = ∑ i : Fin p, x.1 i * y.1 i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  have h2 :
      (∑ a : Fin q, x.2 a * ((∑ j : Fin p, 0 * y.1 j) +
        ∑ b : Fin q, -(if a = b then (1 : ℤ) else 0) * y.2 b)) =
      -∑ a : Fin q, x.2 a * y.2 a := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp
  rw [h1, h2, sub_eq_add_neg]

/-- Time-like lattice vectors: `⟨x, x⟩ > 0`. -/
def IsTimeLike {p q : ℕ} (x : HyperbolicGrid p q) : Prop := 0 < hyperbolicGridNorm x
/-- Light-like (isotropic) lattice vectors: `⟨x, x⟩ = 0`. -/
def IsLightLike {p q : ℕ} (x : HyperbolicGrid p q) : Prop := hyperbolicGridNorm x = 0
/-- Space-like lattice vectors: `⟨x, x⟩ < 0`. -/
def IsSpaceLike {p q : ℕ} (x : HyperbolicGrid p q) : Prop := hyperbolicGridNorm x < 0

theorem hyperbolicGrid_causal_trichotomy {p q : ℕ} (x : HyperbolicGrid p q) :
    IsTimeLike x ∨ IsLightLike x ∨ IsSpaceLike x := by
  rcases lt_trichotomy (hyperbolicGridNorm x) 0 with h | h | h
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)
  · exact Or.inl h

end HyperbolicGridSection

section EuclideanZ2Z3

/-- Euclidean `gl(2)` root/central Gram matrix `diag(2, 2)` (Eq. 25). -/
def gl2RootGram : Matrix (Fin 2) (Fin 2) ℤ := !![2, 0; 0, 2]

/-- Change-of-basis matrix `(α₀, α₁) = (b₁ + b₂, b₁ - b₂)` inside `ℤ²` (Eq. 23). -/
def gl2RootBasisMatrix : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 1, -1]

theorem z2Sublattice_index2 :
    gl2RootBasisMatrixᵀ * gl2RootBasisMatrix = gl2RootGram ∧
    Int.natAbs gl2RootBasisMatrix.det = 2 := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [gl2RootBasisMatrix, gl2RootGram, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [gl2RootBasisMatrix, Matrix.det_fin_two]

/-- Quotients `ℤ / 2ℤ ≃+ ZMod 2` for the 1D `ℤ²` discriminant groups (Eq. 30). -/
def z2DiscriminantHom : ℤ →+ ZMod 2 := Int.castAddHom (ZMod 2)

theorem z2DiscriminantHom_ker :
    z2DiscriminantHom.ker = AddSubgroup.zmultiples (2 : ℤ) := by
  ext n
  simp only [AddMonoidHom.mem_ker, z2DiscriminantHom, Int.coe_castAddHom,
    ZMod.intCast_zmod_eq_zero_iff_dvd, AddSubgroup.mem_zmultiples_iff, smul_eq_mul]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, by norm_num at hk; linarith⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, by norm_num; linarith⟩

/-- Additive equivalence `(ℤ ⧸ AddSubgroup.zmultiples 2) ≃+ ZMod 2`. -/
noncomputable def z2DiscriminantEquiv :
    (ℤ ⧸ AddSubgroup.zmultiples (2 : ℤ)) ≃+ ZMod 2 :=
  (QuotientAddGroup.quotientAddEquivOfEq z2DiscriminantHom_ker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective z2DiscriminantHom
      (fun x => ⟨x.val, by simp [z2DiscriminantHom]⟩))

theorem z2Discriminant_card :
    Fintype.card (ZMod 2) = 2 :=
  ZMod.card 2

/-- Euclidean `gl(3) ≃ gl(1) ⊕ sl(3)` Gram matrix (Eq. 42). -/
def gl3RootGram : Matrix (Fin 3) (Fin 3) ℤ :=
  !![3, 0, 0; 0, 2, -1; 0, -1, 2]

/-- Cartan / Gram matrix of `sl(3)` (and `sl(3|0)`). -/
def sl3Cartan : Matrix (Fin 2) (Fin 2) ℤ := !![2, -1; -1, 2]

/-- Inverse weight Gram matrix `K_λ = K_α⁻¹` of `sl(3)` over `ℚ` (Eq. 43). -/
def sl3WeightMatrixQ : Matrix (Fin 2) (Fin 2) ℚ := !![2 / 3, 1 / 3; 1 / 3, 2 / 3]

theorem sl3Cartan_mul_weight_eq_one :
    sl3Cartan.map (Int.cast : ℤ → ℚ) * sl3WeightMatrixQ = 1 ∧
    sl3WeightMatrixQ * sl3Cartan.map (Int.cast : ℤ → ℚ) = 1 := by
  constructor <;>
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sl3Cartan, sl3WeightMatrixQ, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- `sl(3)` weight lattice `W_{sl3} = ℤ λ₁ ⊕ ℤ λ₂` in fundamental weight coordinates. -/
abbrev sl3WeightLattice : Type := Fin 2 → ℤ

/-- `sl(3)` root sublattice `R_{sl3} ⊂ W_{sl3}` generated by `α₁ = 2λ₁ - λ₂` and `α₂ = -λ₁ + 2λ₂`. -/
def sl3RootSubgroup : AddSubgroup sl3WeightLattice where
  carrier := { w | ∃ c₁ c₂ : ℤ, w = c₁ • ![2, -1] + c₂ • ![-1, 2] }
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by
    rintro x y ⟨a₁, a₂, rfl⟩ ⟨b₁, b₂, rfl⟩
    refine ⟨a₁ + b₁, a₂ + b₂, ?_⟩
    ext i; fin_cases i <;> simp <;> ring
  neg_mem' := by
    rintro x ⟨a₁, a₂, rfl⟩
    refine ⟨-a₁, -a₂, ?_⟩
    ext i; fin_cases i <;> simp <;> ring

/-- Coset homomorphism `W_{sl3} →+ ZMod 3`, `w ↦ w₀ - w₁ mod 3` (Eqs. 51–55). -/
def sl3CosetHom : sl3WeightLattice →+ ZMod 3 where
  toFun w := (w 0 : ZMod 3) - (w 1 : ZMod 3)
  map_zero' := by simp
  map_add' x y := by
    simp only [Pi.add_apply, Int.cast_add]
    ring

theorem sl3CosetHom_ker_eq_rootSubgroup :
    sl3CosetHom.ker = sl3RootSubgroup := by
  ext w
  simp only [AddMonoidHom.mem_ker, sl3CosetHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    sl3RootSubgroup, AddSubgroup.mem_mk]
  constructor
  · intro hw
    have hdvd : (3 : ℤ) ∣ w 0 - w 1 := by
      have hw' : ((w 0 - w 1 : ℤ) : ZMod 3) = 0 := by simpa [Int.cast_sub] using hw
      exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd (w 0 - w 1) 3).mp hw'
    rcases hdvd with ⟨k, hk⟩
    refine ⟨w 1 + 2 * k, w 1 + k, ?_⟩
    have hw0 : w 0 = w 1 + 3 * k := by linarith
    ext i
    fin_cases i
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      change w 0 = (w 1 + 2 * k) * 2 + (w 1 + k) * (-1)
      linarith
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      change w 1 = (w 1 + 2 * k) * (-1) + (w 1 + k) * 2
      linarith
  · rintro ⟨c₁, c₂, rfl⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    push_cast
    have h3 : ((3 : ℤ) : ZMod 3) = 0 := by decide
    calc
      ((c₁ : ZMod 3) * 2 + (c₂ : ZMod 3) * (-1)) -
          ((c₁ : ZMod 3) * (-1) + (c₂ : ZMod 3) * 2)
          = (c₁ - c₂ : ZMod 3) * ((3 : ℤ) : ZMod 3) := by ring
      _ = 0 := by rw [h3, mul_zero]

theorem sl3CosetHom_surjective : Function.Surjective sl3CosetHom := by
  intro z
  refine ⟨![z.val, 0], ?_⟩
  simp [sl3CosetHom]

/-- Discriminant group isomorphism `W_{sl3} / R_{sl3} ≃+ ZMod 3` (Eq. 52). -/
noncomputable def sl3DiscriminantEquivZMod3 :
    (sl3WeightLattice ⧸ sl3RootSubgroup) ≃+ ZMod 3 :=
  (QuotientAddGroup.quotientAddEquivOfEq sl3CosetHom_ker_eq_rootSubgroup.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective sl3CosetHom sl3CosetHom_surjective)

/-- Individual coset `R_{sl3}^{(c)}` in the 3-coset partition of `W_{sl3}` (Eqs. 56–57). -/
def sl3Coset (c : ZMod 3) : Set sl3WeightLattice :=
  { w | sl3CosetHom w = c }

theorem sl3Coset_partition :
    (Set.univ : Set sl3WeightLattice) = sl3Coset 0 ∪ sl3Coset 1 ∪ sl3Coset 2 := by
  ext w
  simp only [Set.mem_univ, Set.mem_union, sl3Coset, Set.mem_ofPred_eq, true_iff]
  generalize sl3CosetHom w = c
  fin_cases c
  · left; left; rfl
  · left; right; rfl
  · right; rfl

/-- 2D honeycomb lattice `H_{sl3}^{(c₁, c₂)} = A_{c₁} ∪ A_{c₂}` (Eq. 60). -/
def honeycombUnion (c₁ c₂ : ZMod 3) : Set sl3WeightLattice :=
  sl3Coset c₁ ∪ sl3Coset c₂

/-- `ℤ₂` honeycomb point reflection `x ↦ λ₂ - x` (Eq. 61 text). -/
def honeycombPointReflection (x : sl3WeightLattice) : sl3WeightLattice :=
  ![0, 1] - x

theorem honeycombPointReflection_involutive :
    Function.Involutive honeycombPointReflection := by
  intro x
  ext i
  fin_cases i <;> simp [honeycombPointReflection] <;> rfl

theorem honeycombPointReflection_preserves_H12 (x : sl3WeightLattice) :
    x ∈ honeycombUnion 0 2 ↔ honeycombPointReflection x ∈ honeycombUnion 0 2 := by
  have hcoset : sl3CosetHom (honeycombPointReflection x) = 2 - sl3CosetHom x := by
    simp only [honeycombPointReflection, sl3CosetHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_sub, Int.cast_zero,
      Int.cast_one]
    have h2 : (2 : ZMod 3) = 0 - 1 := by decide
    rw [h2]
    ring
  simp only [honeycombUnion, Set.mem_union, sl3Coset, Set.mem_ofPred_eq, hcoset]
  constructor
  · rintro (h | h)
    · right; rw [h, sub_zero]
    · left; rw [h, sub_self]
  · rintro (h | h)
    · right; exact (sub_eq_zero.mp h).symm
    · left; exact sub_eq_self.mp h

/-- Simple Weyl reflection `s₁` of `sl(3)` in the simple-root basis (`s₁(α₁) = -α₁, s₁(α₂) = α₁ + α₂`). -/
def sl3WeylS1 : Matrix (Fin 2) (Fin 2) ℤ := !![-1, 1; 0, 1]
/-- Simple Weyl reflection `s₂` of `sl(3)` in the simple-root basis (`s₂(α₁) = α₁ + α₂, s₂(α₂) = -α₂`). -/
def sl3WeylS2 : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 1, -1]

theorem sl3WeylS1_props :
    sl3WeylS1 * sl3WeylS1 = 1 ∧
    sl3WeylS1.det = -1 ∧
    sl3WeylS1ᵀ * sl3Cartan * sl3WeylS1 = sl3Cartan := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [sl3WeylS1, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [sl3WeylS1, Matrix.det_fin_two]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [sl3WeylS1, sl3Cartan, Matrix.mul_apply, Fin.sum_univ_two]

theorem sl3WeylS2_props :
    sl3WeylS2 * sl3WeylS2 = 1 ∧
    sl3WeylS2.det = -1 ∧
    sl3WeylS2ᵀ * sl3Cartan * sl3WeylS2 = sl3Cartan := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [sl3WeylS2, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [sl3WeylS2, Matrix.det_fin_two]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [sl3WeylS2, sl3Cartan, Matrix.mul_apply, Fin.sum_univ_two]

theorem sl3Weyl_braid_relation :
    (sl3WeylS1 * sl3WeylS2) * (sl3WeylS1 * sl3WeylS2) * (sl3WeylS1 * sl3WeylS2) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [sl3WeylS1, sl3WeylS2, Matrix.mul_apply, Fin.sum_univ_two]

/-- T16 non-commutativity witness for `Matrix (Fin 2) (Fin 2) ℤ`. -/
theorem sl3Weyl_mul_noncomm :
    sl3WeylS1 * sl3WeylS2 ≠ sl3WeylS2 * sl3WeylS1 := by
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 0) h
  simp [sl3WeylS1, sl3WeylS2, Matrix.mul_apply, Fin.sum_univ_two] at h00

end EuclideanZ2Z3

section HyperbolicZ11GL11

/-- `gl(1|1)` isotropic root Gram matrix `[[0, 2], [2, 0]]` in `ℤ^{1,1}` (Eq. 73). -/
def gl11RootGram : Matrix (Fin 2) (Fin 2) ℤ := !![0, 2; 2, 0]

theorem gl11RootGram_det : gl11RootGram.det = -4 := by
  simp [gl11RootGram, Matrix.det_fin_two]

/-- Dual weight Gram matrix `[[0, 1/2], [1/2, 0]]` of `gl(1|1)` over `ℚ` (Eq. 74). -/
def gl11DualGramQ : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1 / 2; 1 / 2, 0]

theorem gl11RootGram_mul_dual_eq_one :
    gl11RootGram.map (Int.cast : ℤ → ℚ) * gl11DualGramQ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [gl11RootGram, gl11DualGramQ, Matrix.mul_apply, Fin.sum_univ_two]

/-- Lightcone characterization in `ℤ^{1,1}`: `n² - m² = 0 ↔ n = m ∨ n = -m` (Eq. 77). -/
theorem z11_lightcone_iff (n m : ℤ) :
    n ^ 2 - m ^ 2 = 0 ↔ n = m ∨ n = -m := by
  have hfac : n ^ 2 - m ^ 2 = (n - m) * (n + m) := by ring
  rw [hfac, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]

/-- `gl(1|1)` isotropic basis vectors `α₀ = b + f` and `α₁ = b - f` in `HyperbolicGrid 1 1`. -/
def gl11Alpha0 : HyperbolicGrid 1 1 := (![1], ![1])
def gl11Alpha1 : HyperbolicGrid 1 1 := (![1], ![-1])

theorem gl11_basis_pairings :
    hyperbolicGridNorm gl11Alpha0 = 0 ∧
    hyperbolicGridNorm gl11Alpha1 = 0 ∧
    hyperbolicGridPair gl11Alpha0 gl11Alpha1 = 2 := by
  simp [hyperbolicGridNorm, hyperbolicGridPair, gl11Alpha0, gl11Alpha1]

/-- Root sublattice `R_{gl(1|1)} ⊂ ℤ^{1,1}` of index 2 (`n ≡ m mod 2` in `(b, f)` coordinates). -/
def gl11RootSubgroup : AddSubgroup (HyperbolicGrid 1 1) where
  carrier := { x | ∃ n m : ℤ, x = (n • gl11Alpha0 + m • gl11Alpha1) }
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by
    rintro x y ⟨n₁, m₁, rfl⟩ ⟨n₂, m₂, rfl⟩
    refine ⟨n₁ + n₂, m₁ + m₂, ?_⟩
    simp [add_smul]; abel
  neg_mem' := by
    rintro x ⟨n, m, rfl⟩
    refine ⟨-n, -m, ?_⟩
    simp [neg_smul]; abel

/-- Parity homomorphism `ℤ^{1,1} →+ ZMod 2` measuring `R_{gl(1|1)}` membership (Eqs. 78–85). -/
def gl11ParityHom : HyperbolicGrid 1 1 →+ ZMod 2 where
  toFun x := (x.1 0 : ZMod 2) - (x.2 0 : ZMod 2)
  map_zero' := by simp
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Int.cast_add]
    ring

theorem gl11ParityHom_ker_eq_rootSubgroup :
    gl11ParityHom.ker = gl11RootSubgroup := by
  ext x
  simp only [AddMonoidHom.mem_ker, gl11ParityHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    gl11RootSubgroup, AddSubgroup.mem_mk]
  constructor
  · intro hx
    have hdvd : (2 : ℤ) ∣ x.1 0 - x.2 0 := by
      have hx' : ((x.1 0 - x.2 0 : ℤ) : ZMod 2) = 0 := by simpa [Int.cast_sub] using hx
      exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd (x.1 0 - x.2 0) 2).mp hx'
    rcases hdvd with ⟨m, hm⟩
    refine ⟨x.2 0 + m, m, ?_⟩
    ext i
    · have hi : i = 0 := Fin.eq_zero i
      subst hi
      simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        gl11Alpha0, gl11Alpha1, Matrix.cons_val_zero]
      linarith
    · have hi : i = 0 := Fin.eq_zero i
      subst hi
      simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        gl11Alpha0, gl11Alpha1, Matrix.cons_val_zero]
      linarith
  · rintro ⟨n, m, rfl⟩
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, gl11Alpha0, gl11Alpha1, Matrix.cons_val_zero]
    push_cast
    have h2 : ((2 : ℤ) : ZMod 2) = 0 := by decide
    calc
      ((n : ZMod 2) * 1 + (m : ZMod 2) * 1) - ((n : ZMod 2) * 1 + (m : ZMod 2) * (-1))
          = (m : ZMod 2) * ((2 : ℤ) : ZMod 2) := by ring
      _ = 0 := by rw [h2, mul_zero]

/-- `ℤ^{1,1} / R_{gl(1|1)} ≃+ ZMod 2` index-two quotient (Eqs. 84–85). -/
noncomputable def gl11RootCosetEquiv :
    (HyperbolicGrid 1 1 ⧸ gl11RootSubgroup) ≃+ ZMod 2 :=
  (QuotientAddGroup.quotientAddEquivOfEq gl11ParityHom_ker_eq_rootSubgroup.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective gl11ParityHom
      (fun z => ⟨(![z.val], ![0]), by simp [gl11ParityHom]⟩))

end HyperbolicZ11GL11

section HyperbolicZ21GL21

/-- Three `sl(2|1)` Cartan/Gram matrices `C^{(1)}, C^{(2)}, C^{(3)}` (Eqs. 123, 137, 143). -/
def sl21Cartan : Fin 3 → Matrix (Fin 2) (Fin 2) ℤ
  | 0 => !![2, -1; -1, 0]
  | 1 => !![0, 1; 1, 0]
  | 2 => !![0, -1; -1, 2]

/-- Three `gl(2|1) ≃ gl(1) ⊕ sl(2|1)` rank-3 Gram matrices `diag(1) ⊕ C^{(a)}` (Eq. 298). -/
def gl21Gram : Fin 3 → Matrix (Fin 3) (Fin 3) ℤ
  | 0 => !![1, 0, 0; 0, 2, -1; 0, -1, 0]
  | 1 => !![1, 0, 0; 0, 0, 1; 0, 1, 0]
  | 2 => !![1, 0, 0; 0, 0, -1; 0, -1, 2]

theorem gl21Gram_det (a : Fin 3) : (gl21Gram a).det = -1 := by
  fin_cases a <;> simp [gl21Gram, Matrix.det_fin_three]

/-- Dual fundamental weight Gram matrices `(C^{(a)})⁻¹` for `sl(2|1)` (Eqs. 99, 141, 146). -/
def sl21DualWeightGram : Fin 3 → Matrix (Fin 2) (Fin 2) ℤ
  | 0 => !![0, -1; -1, -2]
  | 1 => !![0, 1; 1, 0]
  | 2 => !![-2, -1; -1, 0]

theorem sl21Cartan_mul_dual (a : Fin 3) :
    sl21Cartan a * sl21DualWeightGram a = 1 := by
  fin_cases a <;>
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [sl21Cartan, sl21DualWeightGram, Matrix.mul_apply, Fin.sum_univ_two]

theorem sl21_quadForm_model1 (n₁ n₂ : ℤ) :
    dotProduct ![n₁, n₂] ((sl21Cartan 0) *ᵥ ![n₁, n₂]) = 2 * n₁ * (n₁ - n₂) := by
  simp [sl21Cartan, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  ring

theorem sl21_quadForm_model2 (n₁ n₂ : ℤ) :
    dotProduct ![n₁, n₂] ((sl21Cartan 1) *ᵥ ![n₁, n₂]) = 2 * n₁ * n₂ := by
  simp [sl21Cartan, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  ring

theorem sl21_quadForm_model3 (n₁ n₂ : ℤ) :
    dotProduct ![n₁, n₂] ((sl21Cartan 2) *ᵥ ![n₁, n₂]) = 2 * n₂ * (n₂ - n₁) := by
  simp [sl21Cartan, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  ring

/-- Model I, II, III basis vectors `(α₀, α₁, α₂)` inside `ℤ^{2,1} = HyperbolicGrid 2 1`
(Eqs. 93, 135, 141, 146). -/
def gl21BasisVector : Fin 3 → Fin 3 → HyperbolicGrid 2 1
  | 0, 0 => (![1, 1], ![1])   -- α₀ = b₁ + b₂ - f
  | 0, 1 => (![1, -1], ![0])  -- α₁ = b₁ - b₂
  | 0, 2 => (![0, 1], ![1])   -- α₂ = b₂ - f
  | 1, 0 => (![1, 1], ![1])   -- α₀ = b₁ + b₂ - f
  | 1, 1 => (![1, 0], ![1])   -- α₁ = b₁ - f
  | 1, 2 => (![0, -1], ![-1]) -- α₂ = f - b₂
  | 2, 0 => (![1, 1], ![1])   -- α₀ = b₁ + b₂ - f
  | 2, 1 => (![-1, 0], ![-1]) -- α₁ = f - b₁
  | 2, 2 => (![1, -1], ![0])  -- α₂ = b₁ - b₂

theorem gl21BasisVector_gram (a : Fin 3) (i j : Fin 3) :
    hyperbolicGridPair (gl21BasisVector a i) (gl21BasisVector a j) = gl21Gram a i j := by
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    simp [hyperbolicGridPair, gl21BasisVector, gl21Gram, Fin.sum_univ_two]

/-- Even-root Weyl reflection preserving Model I `sl(2|1)` Gram matrix `C^{(1)}` (along `α₁`). -/
def sl21Model1EvenWeyl : Matrix (Fin 2) (Fin 2) ℤ := !![-1, 1; 0, 1]
/-- Even-root Weyl reflection preserving Model III `sl(2|1)` Gram matrix `C^{(3)}` (along `α₂`). -/
def sl21Model3EvenWeyl : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 1, -1]

theorem sl21Model1EvenWeyl_props :
    sl21Model1EvenWeyl * sl21Model1EvenWeyl = 1 ∧
    sl21Model1EvenWeyl.det = -1 ∧
    sl21Model1EvenWeylᵀ * sl21Cartan 0 * sl21Model1EvenWeyl = sl21Cartan 0 := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [sl21Model1EvenWeyl, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [sl21Model1EvenWeyl, Matrix.det_fin_two]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [sl21Model1EvenWeyl, sl21Cartan, Matrix.mul_apply, Fin.sum_univ_two]

theorem sl21Model3EvenWeyl_props :
    sl21Model3EvenWeyl * sl21Model3EvenWeyl = 1 ∧
    sl21Model3EvenWeyl.det = -1 ∧
    sl21Model3EvenWeylᵀ * sl21Cartan 2 * sl21Model3EvenWeyl = sl21Cartan 2 := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [sl21Model3EvenWeyl, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [sl21Model3EvenWeyl, Matrix.det_fin_two]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [sl21Model3EvenWeyl, sl21Cartan, Matrix.mul_apply, Fin.sum_univ_two]

/-- Contrast: an isotropic odd root (`⟨α, α⟩ = 0`) admits no coroot Weyl parameter `c * ⟨α, α⟩ = 2`. -/
theorem isotropic_odd_no_weyl_coroot {n : Type*} [Fintype n] {R : Type*} [Ring R] [Nontrivial R]
    (K : Matrix n n R) (α : n → R) (hiso : dotProduct α (K *ᵥ α) = 0)
    (h2 : (2 : R) ≠ 0) (c : R) :
    c * dotProduct α (K *ᵥ α) ≠ (2 : R) := by
  rw [hiso, mul_zero]
  exact h2.symm

end HyperbolicZ21GL21

section HyperbolicZ12GL12

/-- Three `sl(1|2)` Cartan/Gram matrices `C_{sl(1|2)}^{(1)}, C^{(2)}, C^{(3)}` (Eq. 125). -/
def sl12Cartan : Fin 3 → Matrix (Fin 2) (Fin 2) ℤ
  | 0 => !![0, 1; 1, -2]
  | 1 => !![0, -1; -1, 0]
  | 2 => !![-2, 1; 1, 0]

theorem sl12_det_neg_one (a : Fin 3) : (sl12Cartan a).det = -1 := by
  fin_cases a <;> simp [sl12Cartan, Matrix.det_fin_two]

/-- Relation between `sl(1|2)` and `sl(2|1)` Cartan matrices (Eqs. 123 vs 125, Eq. 220–221):
`sl12Cartan 0 = -sl21Cartan 2`, `sl12Cartan 1 = -sl21Cartan 1`, `sl12Cartan 2 = -sl21Cartan 0`. -/
theorem sl12Cartan_eq_neg_swap_sl21 :
    sl12Cartan 0 = -sl21Cartan 2 ∧
    sl12Cartan 1 = -sl21Cartan 1 ∧
    sl12Cartan 2 = -sl21Cartan 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · ext i j; fin_cases i <;> fin_cases j <;> simp [sl12Cartan, sl21Cartan]

/-- `gl(1|2)` Gram matrices with negative central norm `diag(-1) ⊕ C_{sl(1|2)}^{(a)}`
of signature `(1, 2)` and `det = +1` (§3.2.2 Eqs. 113, 117, 118). -/
def gl12GramNegCentral : Fin 3 → Matrix (Fin 3) (Fin 3) ℤ
  | 0 => !![-1, 0, 0; 0, 0, 1; 0, 1, -2]
  | 1 => !![-1, 0, 0; 0, 0, -1; 0, -1, 0]
  | 2 => !![-1, 0, 0; 0, -2, 1; 0, 1, 0]

/-- `gl(1|2)` Gram matrices with flipped central norm `diag(+1) ⊕ C_{sl(1|2)}^{(a)}`
of signature `(2, 1)` and `det = -1` (§6.1.B Eq. 308). -/
def gl12GramPosCentral : Fin 3 → Matrix (Fin 3) (Fin 3) ℤ
  | 0 => !![1, 0, 0; 0, 0, 1; 0, 1, -2]
  | 1 => !![1, 0, 0; 0, 0, -1; 0, -1, 0]
  | 2 => !![1, 0, 0; 0, -2, 1; 0, 1, 0]

theorem gl12GramNegCentral_det (a : Fin 3) : (gl12GramNegCentral a).det = 1 := by
  fin_cases a <;> simp [gl12GramNegCentral, Matrix.det_fin_three]

theorem gl12GramPosCentral_det (a : Fin 3) : (gl12GramPosCentral a).det = -1 := by
  fin_cases a <;> simp [gl12GramPosCentral, Matrix.det_fin_three]

/-- Realizations I, II, III of `(α₀, α₁, α₂)` in `ℤ^{1,2} = HyperbolicGrid 1 2`
(Eqs. 112, 117, 118). -/
def gl12BasisVector : Fin 3 → Fin 3 → HyperbolicGrid 1 2
  | 0, 0 => (![1], ![-1, -1]) -- α₀ = b - f₁ - f₂
  | 0, 1 => (![1], ![-1, 0])  -- α₁ = b - f₁
  | 0, 2 => (![0], ![1, -1])  -- α₂ = f₁ - f₂
  | 1, 0 => (![-1], ![1, 1])  -- α₀ = f₁ + f₂ - b (fixing the -f₂ sign typo in Eq. 117 so α₀ ⊥ α₁, α₂)
  | 1, 1 => (![-1], ![1, 0])  -- α₁ = f₁ - b
  | 1, 2 => (![1], ![0, -1])  -- α₂ = b - f₂
  | 2, 0 => (![-1], ![1, 1])  -- α₀ = f₁ + f₂ - b
  | 2, 1 => (![0], ![1, -1])  -- α₁ = f₁ - f₂
  | 2, 2 => (![-1], ![0, 1])  -- α₂ = f₂ - b

theorem gl12BasisVector_gram (a : Fin 3) (i j : Fin 3) :
    hyperbolicGridPair (gl12BasisVector a i) (gl12BasisVector a j) = gl12GramNegCentral a i j := by
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    simp [hyperbolicGridPair, gl12BasisVector, gl12GramNegCentral, Fin.sum_univ_two]

/-- Euclidean `sl(3|0)` and `sl(0|3)` Cartan matrices (Eq. 121). -/
def sl30Cartan : Matrix (Fin 2) (Fin 2) ℤ := !![2, -1; -1, 2]
def sl03Cartan : Matrix (Fin 2) (Fin 2) ℤ := !![-2, 1; 1, -2]

theorem sl30_sl03_props :
    sl03Cartan = -sl30Cartan ∧ sl30Cartan.det = 3 ∧ sl03Cartan.det = 3 := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [sl30Cartan, sl03Cartan]
  · simp [sl30Cartan, Matrix.det_fin_two]
  · simp [sl03Cartan, Matrix.det_fin_two]

end HyperbolicZ12GL12

section T16MatrixWitnesses

def mat2QA : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1; 0, 0]
def mat2QB : Matrix (Fin 2) (Fin 2) ℚ := !![0, 0; 1, 0]

/-- T16 non-commutativity witness for `Matrix (Fin 2) (Fin 2) ℚ`. -/
theorem mat2Q_mul_noncomm :
    mat2QA * mat2QB ≠ mat2QB * mat2QA := by
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ => M 0 0) h
  simp [mat2QA, mat2QB, Matrix.mul_apply, Fin.sum_univ_two] at h00

def mat3ZA : Matrix (Fin 3) (Fin 3) ℤ := !![0, 1, 0; 0, 0, 0; 0, 0, 0]
def mat3ZB : Matrix (Fin 3) (Fin 3) ℤ := !![0, 0, 0; 1, 0, 0; 0, 0, 0]

/-- T16 non-commutativity witness for `Matrix (Fin 3) (Fin 3) ℤ`. -/
theorem mat3Z_mul_noncomm :
    mat3ZA * mat3ZB ≠ mat3ZB * mat3ZA := by
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℤ => M 0 0) h
  simp [mat3ZA, mat3ZB, Matrix.mul_apply, Fin.sum_univ_three] at h00

end T16MatrixWitnesses

end InfoGeometry.Superalgebra.GLpqRootWeightLattices
