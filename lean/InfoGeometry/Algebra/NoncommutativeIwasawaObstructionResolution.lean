/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Algebra.NoncommutativeWeylCartanKANPolarEquivariance
import InfoGeometry.OperatorAlgebra.IwasawaWeylConePeirce
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing

/-!
# Resolution of Noncommutative Iwasawa `KAN` Obstructions and Critiques

This module complements `InfoGeometry.Algebra.NoncommutativeWeylCartanKANPolarEquivariance`
and `InfoGeometry.OperatorAlgebra.IwasawaWeylConePeirce` by constructively resolving five
standard obstructions to extending the Iwasawa `KAN` decomposition to arbitrary noncommutative
rings `[Ring B]` and `⋆`-rings `[Ring B] [StarRing B]`:

1. **Non-Abelian Bimodule Semidirect `AN` Law (`NonAbelianBimoduleSemidirectAN`)**:
   The diagonal torus `A(a₊, a₋)` acts on the nilpotent radical `N(n)` by the *bimodule*
   character `n ↦ a₊ * n * a₋⁻¹`, not the commutative ratio `a₊ * a₋⁻¹ * n`.
   Includes an explicit `Matrix (Fin 2) (Fin 2) ℤ` witness where `a₊ * n * a₋ ≠ a₊ * a₋ * n`.
2. **Diagonal Unitary Gauge Ambiguity & Uniqueness (`DiagonalUnitaryGaugeUniqueness`)**:
   Over `[Ring B] [StarRing B]`, `KAN` is unique strictly up to diagonal unitary gauge
   `(u₊, u₋) ∈ U(B) × U(B)` (`K₂ = K₁ * A(u₊, u₋)`, `A₂ = A(u₊* a₊, u₋* a₋)`), while the
   unipotent shear `n` and the positive Gram squares `a₊* a₊`, `a₋* a₋` are strictly unique.
   Strict uniqueness of `(K, A, N)` holds whenever `a₊, a₋, b₊, b₋` are self-adjoint elements
   admitting unique square roots.
3. **Constructive Cholesky Existence & Bruhat–Weyl Pivot Resolution (`CholeskyExistenceAndBruhatPivotResolution`)**:
   From `S := Mᴴ * M` with invertible pivot `S 0 0 = a₊* a₊` and Schur complement
   `S 1 1 - n* S 0 0 n = a₋* a₋`, explicitly constructs `n := a₊⁻¹ * (a₊*)⁻¹ * S 0 1` and
   `K := M * N(-n) * A(a₊⁻¹, a₋⁻¹)` satisfying `M = K * A * N` and `Kᴴ * K = 1`.
   When a pivot vanishes, right multiplication by the Weyl reflection `sigmaOp` swaps `(0,0)`
   and `(1,1)` Gram pivots.
4. **Schur Quasideterminant & Dieudonné `K₁` Invariance (`SchurQuasidetAndDieudonneK1Invariance`)**:
   Replaces the missing commutative determinant with the ordered Schur pivot pair
   `(schurPivot0 M, schurComplement1 M n)`. Both are invariant under left unitary `K` and right
   unipotent `N(y)`. Under fiber conjugation `g (·) g⁻¹`, any abelian character `φ : Bˣ →* C`
   (the Dieudonné / Whitehead `K₁` projection) renders the product `φ d₀ * φ d₁` gauge-invariant.
5. **Indefinite Krein `KAN` & Bruhat Horizon (`KreinIndefiniteKANAndBruhatHorizon`)**:
   For `J = gamma1Op = diag(1, -1)` and `Kᴴ * J * K = J`, derives the signed Gram reduction,
   signed Schur complement `-(a₋* a₋)`, and exact Bruhat horizon criterion
   `(Mᴴ * J * M) 1 1 = 0 ↔ n* (a₊* a₊) n = a₋* a₋`.
6. **5-Graded Peirce Horizon-Free Synthesis (`PeirceFiveGradedHorizonFreeSynthesis`)**:
   Packages the unipotent inverse law from `IwasawaWeylConePeirce` (`expNPlus_mul_expNPlus_neg`)
   alongside the noncommutative `KAN` semidirect inverse, gauge-uniqueness, and Krein-horizon
   theorems.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Algebra.NoncommutativeIwasawaObstructionResolution

open Matrix
open InfoGeometry.Algebra.NoncommutativeWeylCartanKANPolarEquivariance

private lemma mat2_eq_iff {B : Type*} {M N : Matrix (Fin 2) (Fin 2) B} :
    M = N ↔ M 0 0 = N 0 0 ∧ M 0 1 = N 0 1 ∧ M 1 0 = N 1 0 ∧ M 1 1 = N 1 1 :=
  ⟨fun h => h ▸ ⟨rfl, rfl, rfl, rfl⟩,
    fun ⟨h00, h01, h10, h11⟩ => ext_fin2 h00 h01 h10 h11⟩

private lemma iwasawaA_mul_inv {B : Type*} [Ring B] (a_plus a_minus : Bˣ) :
    iwasawaA (a_plus : B) (a_minus : B) * iwasawaA (↑a_plus⁻¹ : B) (↑a_minus⁻¹ : B) = 1 := by
  apply ext_fin2 <;> simp [iwasawaA, Matrix.mul_apply, Fin.sum_univ_two]

private lemma iwasawaA_inv_mul {B : Type*} [Ring B] (a_plus a_minus : Bˣ) :
    iwasawaA (↑a_plus⁻¹ : B) (↑a_minus⁻¹ : B) * iwasawaA (a_plus : B) (a_minus : B) = 1 := by
  apply ext_fin2 <;> simp [iwasawaA, Matrix.mul_apply, Fin.sum_univ_two]

private lemma iwasawaN_mul_eq {B : Type*} [Ring B] (n₁ n₂ : B) :
    iwasawaN n₁ * iwasawaN n₂ = iwasawaN (n₁ + n₂) := by
  apply ext_fin2 <;> simp [iwasawaN, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

private lemma iwasawaN_zero_eq_one {B : Type*} [Ring B] :
    iwasawaN (0 : B) = (1 : Matrix (Fin 2) (Fin 2) B) := by
  apply ext_fin2 <;> simp [iwasawaN]

private lemma iwasawaN_mul_neg {B : Type*} [Ring B] (n : B) :
    iwasawaN n * iwasawaN (-n) = (1 : Matrix (Fin 2) (Fin 2) B) := by
  rw [iwasawaN_mul_eq, add_neg_cancel, iwasawaN_zero_eq_one]

private lemma iwasawaN_neg_mul {B : Type*} [Ring B] (n : B) :
    iwasawaN (-n) * iwasawaN n = (1 : Matrix (Fin 2) (Fin 2) B) := by
  rw [iwasawaN_mul_eq, neg_add_cancel, iwasawaN_zero_eq_one]

private lemma iwasawaA_mul_iwasawaA {B : Type*} [Ring B] (a₁ b₁ a₂ b₂ : B) :
    iwasawaA a₁ b₁ * iwasawaA a₂ b₂ = iwasawaA (a₁ * a₂) (b₁ * b₂) := by
  apply ext_fin2 <;> simp [iwasawaA, Matrix.mul_apply, Fin.sum_univ_two]

private lemma iwasawaA_mul_iwasawaN_eq {B : Type*} [Ring B] (a_plus a_minus n : B) :
    iwasawaA a_plus a_minus * iwasawaN n = mat2 a_plus (a_plus * n) 0 a_minus := by
  apply ext_fin2 <;> simp [iwasawaA, iwasawaN, Matrix.mul_apply, Fin.sum_univ_two]

private lemma star_unit_mul_inv {B : Type*} [Ring B] [StarRing B] (u : Bˣ) :
    star (u : B) * star (↑u⁻¹ : B) = 1 := by
  rw [← star_mul, Units.inv_mul, star_one]

private lemma star_inv_mul_unit {B : Type*} [Ring B] [StarRing B] (u : Bˣ) :
    star (↑u⁻¹ : B) * star (u : B) = 1 := by
  rw [← star_mul, Units.mul_inv, star_one]

/-! ## Section 1: Non-Abelian Bimodule Semidirect `AN` Law -/

section NonAbelianBimoduleSemidirectAN

/-- Over any noncommutative ring `B`, conjugating the unipotent radical `N(n)` by the
diagonal torus `A(a₊, a₋)` acts by the bimodule twist `n ↦ a₊ * n * a₋⁻¹`. -/
theorem noncomm_iwasawa_A_conj_N {B : Type*} [Ring B]
    (a_plus a_minus : Bˣ) (n : B) :
    iwasawaA (a_plus : B) (a_minus : B) * iwasawaN n *
      iwasawaA (↑a_plus⁻¹ : B) (↑a_minus⁻¹ : B) =
    iwasawaN ((a_plus : B) * n * (↑a_minus⁻¹ : B)) := by
  apply ext_fin2 <;>
    simp [iwasawaA, iwasawaN, Matrix.mul_apply, Fin.sum_univ_two, mul_assoc]

/-- Exact semidirect multiplication law for the Borel subgroup `AN` over any noncommutative
ring `B`, resolving the failure of the commutative ratio `a₊ * a₋⁻¹ * n`. -/
theorem noncomm_iwasawa_AN_semidirect_mul {B : Type*} [Ring B]
    (a_plus a_minus b_plus b_minus : Bˣ) (n₁ n₂ : B) :
    (iwasawaA (a_plus : B) (a_minus : B) * iwasawaN n₁) *
      (iwasawaA (b_plus : B) (b_minus : B) * iwasawaN n₂) =
    iwasawaA ((a_plus : B) * (b_plus : B)) ((a_minus : B) * (b_minus : B)) *
      iwasawaN ((↑b_plus⁻¹ : B) * n₁ * (b_minus : B) + n₂) := by
  apply ext_fin2 <;>
    simp [iwasawaA, iwasawaN, Matrix.mul_apply, Fin.sum_univ_two]
  have hcancel : (b_plus : B) * ((↑b_plus⁻¹ : B) * n₁ * (b_minus : B)) = n₁ * (b_minus : B) := by
    rw [← mul_assoc (b_plus : B), ← mul_assoc (b_plus : B), Units.mul_inv, one_mul]
  rw [mul_add, mul_assoc (a_plus : B) (b_plus : B), hcancel]
  noncomm_ring

/-- Exact two-sided inverse law for `A(a₊, a₋) * N(n)` inside the noncommutative Borel group `AN`. -/
theorem noncomm_iwasawa_AN_inv {B : Type*} [Ring B]
    (a_plus a_minus : Bˣ) (n : B) :
    (iwasawaA (a_plus : B) (a_minus : B) * iwasawaN n) *
      (iwasawaN (-n) * iwasawaA (↑a_plus⁻¹ : B) (↑a_minus⁻¹ : B)) = 1 ∧
    (iwasawaN (-n) * iwasawaA (↑a_plus⁻¹ : B) (↑a_minus⁻¹ : B)) *
      (iwasawaA (a_plus : B) (a_minus : B) * iwasawaN n) = 1 := by
  constructor
  · calc
      (iwasawaA (a_plus : B) (a_minus : B) * iwasawaN n) *
          (iwasawaN (-n) * iwasawaA (↑a_plus⁻¹ : B) (↑a_minus⁻¹ : B))
        = iwasawaA (a_plus : B) (a_minus : B) * (iwasawaN n * iwasawaN (-n)) *
            iwasawaA (↑a_plus⁻¹ : B) (↑a_minus⁻¹ : B) := by simp only [Matrix.mul_assoc]
      _ = iwasawaA (a_plus : B) (a_minus : B) * iwasawaA (↑a_plus⁻¹ : B) (↑a_minus⁻¹ : B) := by
            rw [iwasawaN_mul_neg, Matrix.mul_one]
      _ = 1 := iwasawaA_mul_inv a_plus a_minus
  · calc
      (iwasawaN (-n) * iwasawaA (↑a_plus⁻¹ : B) (↑a_minus⁻¹ : B)) *
          (iwasawaA (a_plus : B) (a_minus : B) * iwasawaN n)
        = iwasawaN (-n) *
            (iwasawaA (↑a_plus⁻¹ : B) (↑a_minus⁻¹ : B) * iwasawaA (a_plus : B) (a_minus : B)) *
            iwasawaN n := by simp only [Matrix.mul_assoc]
      _ = iwasawaN (-n) * iwasawaN n := by rw [iwasawaA_inv_mul, Matrix.mul_one]
      _ = 1 := iwasawaN_neg_mul n

/-- Concrete noncommutative witness over `Matrix (Fin 2) (Fin 2) ℤ` showing that the
bimodule twist `a₊ * n * a₋⁻¹` strictly differs from the naive commutative product `a₊ * a₋⁻¹ * n`. -/
theorem noncomm_bimodule_root_witness :
    let a_plus : Matrix (Fin 2) (Fin 2) ℤ := 1
    let a_minus : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 1, 0]
    let n : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 0, 0]
    a_minus * a_minus = 1 ∧ a_plus * n * a_minus ≠ a_plus * a_minus * n := by
  intro a_plus a_minus n
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;> simp [a_minus, Matrix.mul_apply, Fin.sum_univ_two]
  · intro h
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 1) h
    norm_num [a_plus, a_minus, n, Matrix.mul_apply, Fin.sum_univ_two] at h01

end NonAbelianBimoduleSemidirectAN

/-! ## Section 2: Diagonal Unitary Gauge Ambiguity and Uniqueness -/

section DiagonalUnitaryGaugeUniqueness

/-- Left/right diagonal unitary gauge freedom `(u₊, u₋) ∈ U(B) × U(B)` leaves both the
reconstructed matrix `K * A * N` and the isometry condition `Kᴴ * K = 1` strictly invariant. -/
theorem noncomm_kan_diagonal_unitary_ambiguity {B : Type*} [Ring B] [StarRing B]
    {K : Matrix (Fin 2) (Fin 2) B} (hK : Kᴴ * K = 1)
    {u_plus u_minus : B}
    (hu_plus : star u_plus * u_plus = 1) (hu_plus_r : u_plus * star u_plus = 1)
    (hu_minus : star u_minus * u_minus = 1) (hu_minus_r : u_minus * star u_minus = 1)
    (a_plus a_minus n : B) :
    let K' := K * iwasawaA u_plus u_minus
    let A' := iwasawaA (star u_plus * a_plus) (star u_minus * a_minus)
    K'ᴴ * K' = 1 ∧ K' * A' * iwasawaN n = K * iwasawaA a_plus a_minus * iwasawaN n := by
  intro K' A'
  constructor
  · dsimp [K']
    calc
      (K * iwasawaA u_plus u_minus)ᴴ * (K * iwasawaA u_plus u_minus)
        = (iwasawaA u_plus u_minus)ᴴ * (Kᴴ * K) * iwasawaA u_plus u_minus := by
            simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = (iwasawaA u_plus u_minus)ᴴ * iwasawaA u_plus u_minus := by
            rw [hK, Matrix.mul_one]
      _ = 1 := by
            apply ext_fin2 <;>
              simp [iwasawaA, Matrix.mul_apply, Fin.sum_univ_two, hu_plus, hu_minus]
  · dsimp [K', A']
    have hAA : iwasawaA u_plus u_minus *
        iwasawaA (star u_plus * a_plus) (star u_minus * a_minus) =
        iwasawaA a_plus a_minus := by
      rw [iwasawaA_mul_iwasawaA, ← mul_assoc, hu_plus_r, one_mul,
        ← mul_assoc, hu_minus_r, one_mul]
    rw [Matrix.mul_assoc K, hAA]

/-- Over any `⋆`-ring `B`, two `KAN` factorizations with invertible diagonal factors
`a₊, a₋, b₊, b₋ ∈ Bˣ` and isometric `K₁, K₂` satisfy:
1. strict uniqueness of the unipotent shear `n₁ = n₂`;
2. strict uniqueness of the Gram squares `a₊* a₊ = b₊* b₊` and `a₋* a₋ = b₋* b₋`;
3. `u₊ := a₊ b₊⁻¹` and `u₋ := a₋ b₋⁻¹` are unitary elements of `B`;
4. `K₂ = K₁ * iwasawaA u₊ u₋` (uniqueness modulo `U(B) × U(B)`). -/
theorem noncomm_kan_uniqueness_up_to_diagonal_unitary {B : Type*} [Ring B] [StarRing B]
    {K₁ K₂ : Matrix (Fin 2) (Fin 2) B}
    (hK₁ : K₁ᴴ * K₁ = 1) (hK₂ : K₂ᴴ * K₂ = 1)
    (a_plus a_minus b_plus b_minus : Bˣ) (n₁ n₂ : B)
    (heq : K₁ * iwasawaA (a_plus : B) (a_minus : B) * iwasawaN n₁ =
           K₂ * iwasawaA (b_plus : B) (b_minus : B) * iwasawaN n₂) :
    let u_plus : B := (a_plus : B) * (↑b_plus⁻¹ : B)
    let u_minus : B := (a_minus : B) * (↑b_minus⁻¹ : B)
    n₁ = n₂ ∧
    star (a_plus : B) * (a_plus : B) = star (b_plus : B) * (b_plus : B) ∧
    star (a_minus : B) * (a_minus : B) = star (b_minus : B) * (b_minus : B) ∧
    (star u_plus * u_plus = 1 ∧ u_plus * star u_plus = 1) ∧
    (star u_minus * u_minus = 1 ∧ u_minus * star u_minus = 1) ∧
    K₂ = K₁ * iwasawaA u_plus u_minus := by
  intro u_plus u_minus
  have hG₁ := (iwasawa_kan_subgroups_and_polar_gram_reduction
    (1 : B) 1 1 1 (a_plus : B) (a_minus : B) 0 0 n₁ hK₁).2.2.2.2.1
  have hG₂ := (iwasawa_kan_subgroups_and_polar_gram_reduction
    (1 : B) 1 1 1 (b_plus : B) (b_minus : B) 0 0 n₂ hK₂).2.2.2.2.1
  have hgram_eq :
      (K₁ * iwasawaA (a_plus : B) (a_minus : B) * iwasawaN n₁)ᴴ *
      (K₁ * iwasawaA (a_plus : B) (a_minus : B) * iwasawaN n₁) =
      (K₂ * iwasawaA (b_plus : B) (b_minus : B) * iwasawaN n₂)ᴴ *
      (K₂ * iwasawaA (b_plus : B) (b_minus : B) * iwasawaN n₂) := by
    rw [heq]
  rw [hG₁, hG₂] at hgram_eq
  have h00 : star (a_plus : B) * (a_plus : B) = star (b_plus : B) * (b_plus : B) :=
    congrArg (fun M : Matrix (Fin 2) (Fin 2) B => M 0 0) hgram_eq
  have h01 : star (a_plus : B) * (a_plus : B) * n₁ = star (b_plus : B) * (b_plus : B) * n₂ :=
    congrArg (fun M : Matrix (Fin 2) (Fin 2) B => M 0 1) hgram_eq
  have h11 : star n₁ * (star (a_plus : B) * (a_plus : B)) * n₁ +
        star (a_minus : B) * (a_minus : B) =
      star n₂ * (star (b_plus : B) * (b_plus : B)) * n₂ +
        star (b_minus : B) * (b_minus : B) :=
    congrArg (fun M : Matrix (Fin 2) (Fin 2) B => M 1 1) hgram_eq
  have hn : n₁ = n₂ := by
    rw [h00] at h01
    have hmul := congrArg (fun x => (↑b_plus⁻¹ : B) * (star (↑b_plus⁻¹ : B) * x)) h01
    have hcancel : ∀ x : B,
        (↑b_plus⁻¹ : B) * (star (↑b_plus⁻¹ : B) * (star (b_plus : B) * (b_plus : B) * x)) = x := by
      intro x
      calc
        (↑b_plus⁻¹ : B) * (star (↑b_plus⁻¹ : B) * (star (b_plus : B) * (b_plus : B) * x))
          = (↑b_plus⁻¹ : B) * ((star (↑b_plus⁻¹ : B) * star (b_plus : B)) * ((b_plus : B) * x)) := by
              simp only [mul_assoc]
        _ = (↑b_plus⁻¹ : B) * ((b_plus : B) * x) := by rw [star_inv_mul_unit, one_mul]
        _ = ((↑b_plus⁻¹ : B) * (b_plus : B)) * x := by rw [mul_assoc]
        _ = x := by rw [Units.inv_mul, one_mul]
    rw [hcancel n₁, hcancel n₂] at hmul
    exact hmul
  have hm : star (a_minus : B) * (a_minus : B) = star (b_minus : B) * (b_minus : B) := by
    rw [h00, hn] at h11
    exact add_left_cancel h11
  have hunit_of_sq : ∀ (a b : Bˣ),
      star (a : B) * (a : B) = star (b : B) * (b : B) →
      star ((a : B) * (↑b⁻¹ : B)) * ((a : B) * (↑b⁻¹ : B)) = 1 ∧
      ((a : B) * (↑b⁻¹ : B)) * star ((a : B) * (↑b⁻¹ : B)) = 1 := by
    intro a b hab
    have hleft : star ((a : B) * (↑b⁻¹ : B)) * ((a : B) * (↑b⁻¹ : B)) = 1 := by
      rw [star_mul]
      calc
        star (↑b⁻¹ : B) * star (a : B) * ((a : B) * (↑b⁻¹ : B))
          = star (↑b⁻¹ : B) * (star (a : B) * (a : B)) * (↑b⁻¹ : B) := by noncomm_ring
        _ = star (↑b⁻¹ : B) * (star (b : B) * (b : B)) * (↑b⁻¹ : B) := by rw [hab]
        _ = (star (↑b⁻¹ : B) * star (b : B)) * ((b : B) * (↑b⁻¹ : B)) := by noncomm_ring
        _ = 1 := by rw [star_inv_mul_unit, Units.mul_inv, mul_one]
    have hright : ((a : B) * (↑b⁻¹ : B)) * star ((a : B) * (↑b⁻¹ : B)) = 1 := by
      have hba : (b : B) * (↑a⁻¹ : B) = star ((a : B) * (↑b⁻¹ : B)) := by
        have h1 : (star ((a : B) * (↑b⁻¹ : B)) * ((a : B) * (↑b⁻¹ : B))) *
            ((b : B) * (↑a⁻¹ : B)) = (b : B) * (↑a⁻¹ : B) := by rw [hleft, one_mul]
        rw [mul_assoc] at h1
        have h2 : ((a : B) * (↑b⁻¹ : B)) * ((b : B) * (↑a⁻¹ : B)) = 1 := by
          calc
            ((a : B) * (↑b⁻¹ : B)) * ((b : B) * (↑a⁻¹ : B))
              = (a : B) * ((↑b⁻¹ : B) * (b : B)) * (↑a⁻¹ : B) := by noncomm_ring
            _ = 1 := by rw [Units.inv_mul, mul_one, Units.mul_inv]
        rw [h2, mul_one] at h1
        exact h1.symm
      rw [← hba]
      calc
        ((a : B) * (↑b⁻¹ : B)) * ((b : B) * (↑a⁻¹ : B))
          = (a : B) * ((↑b⁻¹ : B) * (b : B)) * (↑a⁻¹ : B) := by noncomm_ring
        _ = 1 := by rw [Units.inv_mul, mul_one, Units.mul_inv]
    exact ⟨hleft, hright⟩
  have hK_eq : K₂ = K₁ * iwasawaA u_plus u_minus := by
    rw [hn] at heq
    have h1 := congrArg
      (fun M => M * iwasawaN (-n₂) * iwasawaA (↑b_plus⁻¹ : B) (↑b_minus⁻¹ : B)) heq
    have hrhs :
        K₂ * iwasawaA (b_plus : B) (b_minus : B) * iwasawaN n₂ *
          iwasawaN (-n₂) * iwasawaA (↑b_plus⁻¹ : B) (↑b_minus⁻¹ : B) = K₂ := by
      calc
        K₂ * iwasawaA (b_plus : B) (b_minus : B) * iwasawaN n₂ *
            iwasawaN (-n₂) * iwasawaA (↑b_plus⁻¹ : B) (↑b_minus⁻¹ : B)
          = K₂ * iwasawaA (b_plus : B) (b_minus : B) * (iwasawaN n₂ * iwasawaN (-n₂)) *
              iwasawaA (↑b_plus⁻¹ : B) (↑b_minus⁻¹ : B) := by simp only [Matrix.mul_assoc]
        _ = K₂ * (iwasawaA (b_plus : B) (b_minus : B) *
              iwasawaA (↑b_plus⁻¹ : B) (↑b_minus⁻¹ : B)) := by
              rw [iwasawaN_mul_neg, Matrix.mul_one, Matrix.mul_assoc]
        _ = K₂ := by rw [iwasawaA_mul_inv, Matrix.mul_one]
    have hlhs :
        K₁ * iwasawaA (a_plus : B) (a_minus : B) * iwasawaN n₂ *
          iwasawaN (-n₂) * iwasawaA (↑b_plus⁻¹ : B) (↑b_minus⁻¹ : B) =
        K₁ * iwasawaA u_plus u_minus := by
      calc
        K₁ * iwasawaA (a_plus : B) (a_minus : B) * iwasawaN n₂ *
            iwasawaN (-n₂) * iwasawaA (↑b_plus⁻¹ : B) (↑b_minus⁻¹ : B)
          = K₁ * iwasawaA (a_plus : B) (a_minus : B) * (iwasawaN n₂ * iwasawaN (-n₂)) *
              iwasawaA (↑b_plus⁻¹ : B) (↑b_minus⁻¹ : B) := by simp only [Matrix.mul_assoc]
        _ = K₁ * (iwasawaA (a_plus : B) (a_minus : B) *
              iwasawaA (↑b_plus⁻¹ : B) (↑b_minus⁻¹ : B)) := by
              rw [iwasawaN_mul_neg, Matrix.mul_one, Matrix.mul_assoc]
        _ = K₁ * iwasawaA u_plus u_minus := by rw [iwasawaA_mul_iwasawaA]
    rw [hlhs, hrhs] at h1
    exact h1.symm
  exact ⟨hn, h00, hm, hunit_of_sq a_plus b_plus h00, hunit_of_sq a_minus b_minus hm, hK_eq⟩

/-- Fixing the positive self-adjoint branch (unique square roots for `a₊, a₋, b₊, b₋`)
collapses the `U(B) × U(B)` gauge ambiguity to strict global uniqueness of `(K, A, N)`. -/
theorem noncomm_kan_strict_uniqueness_of_positive_roots {B : Type*} [Ring B] [StarRing B]
    {K₁ K₂ : Matrix (Fin 2) (Fin 2) B}
    (hK₁ : K₁ᴴ * K₁ = 1) (hK₂ : K₂ᴴ * K₂ = 1)
    (a_plus a_minus b_plus b_minus : Bˣ) (n₁ n₂ : B)
    (hsa_ap : star (a_plus : B) = a_plus) (hsa_am : star (a_minus : B) = a_minus)
    (hsa_bp : star (b_plus : B) = b_plus) (hsa_bm : star (b_minus : B) = b_minus)
    (huniq_p : (a_plus : B) * (a_plus : B) = (b_plus : B) * (b_plus : B) → (a_plus : B) = b_plus)
    (huniq_m : (a_minus : B) * (a_minus : B) = (b_minus : B) * (b_minus : B) →
      (a_minus : B) = b_minus)
    (heq : K₁ * iwasawaA (a_plus : B) (a_minus : B) * iwasawaN n₁ =
           K₂ * iwasawaA (b_plus : B) (b_minus : B) * iwasawaN n₂) :
    K₁ = K₂ ∧ (a_plus : B) = b_plus ∧ (a_minus : B) = b_minus ∧ n₁ = n₂ := by
  obtain ⟨hn, hp, hm, _, _, hK_eq⟩ :=
    noncomm_kan_uniqueness_up_to_diagonal_unitary hK₁ hK₂ a_plus a_minus b_plus b_minus n₁ n₂ heq
  rw [hsa_ap, hsa_bp] at hp
  rw [hsa_am, hsa_bm] at hm
  have hap : (a_plus : B) = b_plus := huniq_p hp
  have ham : (a_minus : B) = b_minus := huniq_m hm
  have hu1 : (a_plus : B) * (↑b_plus⁻¹ : B) = 1 := by rw [hap, Units.mul_inv]
  have hu2 : (a_minus : B) * (↑b_minus⁻¹ : B) = 1 := by rw [ham, Units.mul_inv]
  have hK : K₁ = K₂ := by
    rw [hu1, hu2] at hK_eq
    have hA1 : iwasawaA (1 : B) 1 = (1 : Matrix (Fin 2) (Fin 2) B) := by
      apply ext_fin2 <;> rfl
    rw [hA1, Matrix.mul_one] at hK_eq
    exact hK_eq.symm
  exact ⟨hK, hap, ham, hn⟩

end DiagonalUnitaryGaugeUniqueness

/-! ## Section 3: Constructive Cholesky Existence and Bruhat–Weyl Pivot Resolution -/

section CholeskyExistenceAndBruhatPivotResolution

/-- Explicit formula for the unique Cholesky shear `n` from an invertible `(0,0)` Gram pivot
`S 0 0 = a₊* a₊`. -/
theorem noncomm_cholesky_shear_explicit {B : Type*} [Ring B] [StarRing B]
    (M : Matrix (Fin 2) (Fin 2) B) (a_plus : Bˣ)
    (hpivot : (Mᴴ * M) 0 0 = star (a_plus : B) * (a_plus : B)) :
    let S := Mᴴ * M
    let n : B := (↑a_plus⁻¹ : B) * star (↑a_plus⁻¹ : B) * S 0 1
    S 0 0 * n = S 0 1 := by
  intro S n
  change (Mᴴ * M) 0 0 * ((↑a_plus⁻¹ : B) * star (↑a_plus⁻¹ : B) * (Mᴴ * M) 0 1) = (Mᴴ * M) 0 1
  rw [hpivot]
  calc
    star (a_plus : B) * (a_plus : B) * ((↑a_plus⁻¹ : B) * star (↑a_plus⁻¹ : B) * (Mᴴ * M) 0 1)
      = star (a_plus : B) * ((a_plus : B) * (↑a_plus⁻¹ : B)) * star (↑a_plus⁻¹ : B) *
          (Mᴴ * M) 0 1 := by noncomm_ring
    _ = (star (a_plus : B) * star (↑a_plus⁻¹ : B)) * (Mᴴ * M) 0 1 := by
          rw [Units.mul_inv, mul_one]
    _ = (Mᴴ * M) 0 1 := by rw [star_unit_mul_inv, one_mul]

/-- Constructive Cholesky-to-Iwasawa `KAN` existence theorem over any `⋆`-ring `B`. -/
theorem noncomm_cholesky_iwasawa_existence {B : Type*} [Ring B] [StarRing B]
    (M : Matrix (Fin 2) (Fin 2) B) (a_plus a_minus : Bˣ) (n : B)
    (h00 : (Mᴴ * M) 0 0 = star (a_plus : B) * (a_plus : B))
    (h01 : (Mᴴ * M) 0 1 = (Mᴴ * M) 0 0 * n)
    (h11 : (Mᴴ * M) 1 1 - star n * (Mᴴ * M) 0 0 * n = star (a_minus : B) * (a_minus : B)) :
    let K := M * iwasawaN (-n) * iwasawaA (↑a_plus⁻¹ : B) (↑a_minus⁻¹ : B)
    M = K * iwasawaA (a_plus : B) (a_minus : B) * iwasawaN n ∧ Kᴴ * K = 1 := by
  intro K
  have hreconstruct : M = K * iwasawaA (a_plus : B) (a_minus : B) * iwasawaN n := by
    dsimp only [K]
    calc
      M = M * 1 := (Matrix.mul_one M).symm
      _ = M * (iwasawaN (-n) * iwasawaN n) := by rw [iwasawaN_neg_mul]
      _ = M * (iwasawaN (-n) * 1 * iwasawaN n) := by rw [Matrix.mul_one]
      _ = M * (iwasawaN (-n) *
            (iwasawaA (↑a_plus⁻¹ : B) (↑a_minus⁻¹ : B) * iwasawaA (a_plus : B) (a_minus : B)) *
            iwasawaN n) := by rw [iwasawaA_inv_mul]
      _ = M * iwasawaN (-n) * iwasawaA (↑a_plus⁻¹ : B) (↑a_minus⁻¹ : B) *
            iwasawaA (a_plus : B) (a_minus : B) * iwasawaN n := by simp only [Matrix.mul_assoc]
  have hS_herm : (Mᴴ * M)ᴴ = Mᴴ * M := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose]
  have h10 : (Mᴴ * M) 1 0 = star n * (Mᴴ * M) 0 0 := by
    have h10_eq : (Mᴴ * M) 1 0 = star ((Mᴴ * M) 0 1) := by
      simp [Matrix.mul_apply, Fin.sum_univ_two, star_add, star_mul]
    have h00_sa : star ((Mᴴ * M) 0 0) = (Mᴴ * M) 0 0 := by
      simp [Matrix.mul_apply, Fin.sum_univ_two, star_add, star_mul]
    rw [h10_eq, h01, star_mul, h00_sa]
  have hN_gram : (iwasawaN (-n))ᴴ * (Mᴴ * M) * iwasawaN (-n) =
      iwasawaA (star (a_plus : B) * (a_plus : B)) (star (a_minus : B) * (a_minus : B)) := by
    have h11_eq : (Mᴴ * M) 1 1 =
        star n * (Mᴴ * M) 0 0 * n + star (a_minus : B) * (a_minus : B) :=
      eq_add_of_sub_eq' h11
    have hmul_entry : ∀ (S : Matrix (Fin 2) (Fin 2) B),
        S 0 0 = star (a_plus : B) * (a_plus : B) →
        S 0 1 = S 0 0 * n →
        S 1 0 = star n * S 0 0 →
        S 1 1 = star n * S 0 0 * n + star (a_minus : B) * (a_minus : B) →
        (iwasawaN (-n))ᴴ * S * iwasawaN (-n) =
          iwasawaA (star (a_plus : B) * (a_plus : B)) (star (a_minus : B) * (a_minus : B)) := by
      intro S hS00 hS01 hS10 hS11
      apply ext_fin2
      · simp [iwasawaA, mat2, iwasawaN, Matrix.mul_apply, Fin.sum_univ_two, hS00]
      · simp [iwasawaA, mat2, iwasawaN, Matrix.mul_apply, Fin.sum_univ_two, hS01]
      · simp [iwasawaA, mat2, iwasawaN, Matrix.mul_apply, Fin.sum_univ_two, hS10]
      · simp [iwasawaA, mat2, iwasawaN, Matrix.mul_apply, Fin.sum_univ_two, hS01, hS10, hS11]
        noncomm_ring
    exact hmul_entry (Mᴴ * M) h00 h01 h10 h11_eq
  have hK_unit : Kᴴ * K = 1 := by
    dsimp only [K]
    calc
      (M * iwasawaN (-n) * iwasawaA (↑a_plus⁻¹ : B) (↑a_minus⁻¹ : B))ᴴ *
          (M * iwasawaN (-n) * iwasawaA (↑a_plus⁻¹ : B) (↑a_minus⁻¹ : B))
        = (iwasawaA (↑a_plus⁻¹ : B) (↑a_minus⁻¹ : B))ᴴ *
            ((iwasawaN (-n))ᴴ * (Mᴴ * M) * iwasawaN (-n)) *
            iwasawaA (↑a_plus⁻¹ : B) (↑a_minus⁻¹ : B) := by
            simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = (iwasawaA (↑a_plus⁻¹ : B) (↑a_minus⁻¹ : B))ᴴ *
            iwasawaA (star (a_plus : B) * (a_plus : B)) (star (a_minus : B) * (a_minus : B)) *
            iwasawaA (↑a_plus⁻¹ : B) (↑a_minus⁻¹ : B) := by rw [hN_gram]
      _ = 1 := by
            apply ext_fin2
            · simp only [iwasawaA, mat2, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
                Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.cons_val_zero,
                Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.one_apply_eq,
                star_zero, mul_zero, zero_mul, add_zero]
              calc
                star (↑a_plus⁻¹ : B) * (star (a_plus : B) * (a_plus : B)) * (↑a_plus⁻¹ : B)
                  = (star (↑a_plus⁻¹ : B) * star (a_plus : B)) * ((a_plus : B) * (↑a_plus⁻¹ : B)) := by
                      noncomm_ring
                _ = 1 := by rw [star_inv_mul_unit, Units.mul_inv, mul_one]
            · simp [iwasawaA, mat2, Matrix.mul_apply, Fin.sum_univ_two]
            · simp [iwasawaA, mat2, Matrix.mul_apply, Fin.sum_univ_two]
            · simp only [iwasawaA, mat2, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
                Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.cons_val_zero,
                Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.one_apply_eq,
                star_zero, mul_zero, zero_mul, zero_add]
              calc
                star (↑a_minus⁻¹ : B) * (star (a_minus : B) * (a_minus : B)) * (↑a_minus⁻¹ : B)
                  = (star (↑a_minus⁻¹ : B) * star (a_minus : B)) *
                      ((a_minus : B) * (↑a_minus⁻¹ : B)) := by noncomm_ring
                _ = 1 := by rw [star_inv_mul_unit, Units.mul_inv, mul_one]
  exact ⟨hreconstruct, hK_unit⟩

/-- Right multiplication by the Weyl reflection `sigmaOp` is unitary and swaps the `(0,0)` and
`(1,1)` Gram pivots, resolving vanishing-pivot Bruhat chart degenerations. -/
theorem noncomm_bruhat_weyl_pivot_swap {B : Type*} [Ring B] [StarRing B]
    (M : Matrix (Fin 2) (Fin 2) B) :
    let σ : Matrix (Fin 2) (Fin 2) B := sigmaOp
    σᴴ * σ = 1 ∧
    ((M * σ)ᴴ * (M * σ)) 0 0 = (Mᴴ * M) 1 1 ∧
    ((M * σ)ᴴ * (M * σ)) 1 1 = (Mᴴ * M) 0 0 := by
  intro σ
  have hsig : σᴴ = σ := by
    apply ext_fin2 <;> simp [σ, sigmaOp]
  have hsig_sq : σ * σ = 1 := by
    apply ext_fin2 <;> simp [σ, sigmaOp, Matrix.mul_apply, Fin.sum_univ_two]
  have hconj : (M * σ)ᴴ * (M * σ) = σ * (Mᴴ * M) * σ := by
    simp only [conjTranspose_mul, hsig, Matrix.mul_assoc]
  refine ⟨by rw [hsig, hsig_sq], ?_, ?_⟩
  · rw [hconj]; simp [σ, sigmaOp, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [hconj]; simp [σ, sigmaOp, Matrix.mul_apply, Fin.sum_univ_two]

end CholeskyExistenceAndBruhatPivotResolution

/-! ## Section 4: Schur Quasideterminant and Dieudonné `K₁` Invariance -/

section SchurQuasidetAndDieudonneK1Invariance

/-- Leading noncommutative Gram pivot `(Mᴴ * M) 0 0`. -/
def schurPivot0 {B : Type*} [Ring B] [StarRing B] (M : Matrix (Fin 2) (Fin 2) B) : B :=
  (Mᴴ * M) 0 0

/-- Trailing noncommutative Schur complement `(Mᴴ * M) 1 1 - n* * (Mᴴ * M) 0 0 * n`. -/
def schurComplement1 {B : Type*} [Ring B] [StarRing B]
    (M : Matrix (Fin 2) (Fin 2) B) (n : B) : B :=
  (Mᴴ * M) 1 1 - star n * (Mᴴ * M) 0 0 * n

/-- Both ordered Schur quasideterminant pivots are strictly invariant under left unitary
factors `K` (`Kᴴ * K = 1`) and right unipotent shears `N(y)` (with `n ↦ n + y`). -/
theorem noncomm_schur_quasidet_unipotent_and_unitary_invariance {B : Type*} [Ring B] [StarRing B]
    {K : Matrix (Fin 2) (Fin 2) B} (hK : Kᴴ * K = 1)
    (a_plus a_minus n y : B) :
    let M := K * iwasawaA a_plus a_minus * iwasawaN n
    let My := M * iwasawaN y
    schurPivot0 M = star a_plus * a_plus ∧
    schurComplement1 M n = star a_minus * a_minus ∧
    schurPivot0 My = schurPivot0 M ∧
    schurComplement1 My (n + y) = schurComplement1 M n := by
  intro M My
  have hMy_eq : My = K * iwasawaA a_plus a_minus * iwasawaN (n + y) := by
    dsimp only [My, M]
    rw [Matrix.mul_assoc, iwasawaN_mul_eq]
  have hGM := (iwasawa_kan_subgroups_and_polar_gram_reduction
    (1 : B) 1 1 1 a_plus a_minus 0 0 n hK).2.2.2.2
  have hGMy := (iwasawa_kan_subgroups_and_polar_gram_reduction
    (1 : B) 1 1 1 a_plus a_minus 0 0 (n + y) hK).2.2.2.2
  have hp0 : schurPivot0 M = star a_plus * a_plus := by
    unfold schurPivot0
    dsimp only [M]
    rw [hGM.1]
    rfl
  have hs1 : schurComplement1 M n = star a_minus * a_minus := hGM.2
  have hp0y : schurPivot0 My = star a_plus * a_plus := by
    unfold schurPivot0
    rw [hMy_eq, hGMy.1]
    rfl
  have hs1y : schurComplement1 My (n + y) = star a_minus * a_minus := by
    unfold schurComplement1
    rw [hMy_eq]
    exact hGMy.2
  exact ⟨hp0, hs1, hp0y.trans hp0.symm, hs1y.trans hs1.symm⟩

/-- Dieudonné / Whitehead `K₁` gauge invariance: for any homomorphism `φ : Bˣ →* C` into a
commutative group `C`, the product of Schur pivot images is invariant under fiber conjugation
by any `g ∈ Bˣ`. -/
theorem noncomm_dieudonne_k1_gauge_invariance {B C : Type*} [Ring B] [CommGroup C]
    (φ : Bˣ →* C) (g d₀ d₁ : Bˣ) :
    φ (g * d₀ * g⁻¹) * φ (g * d₁ * g⁻¹) = φ d₀ * φ d₁ := by
  have hconj : ∀ d : Bˣ, φ (g * d * g⁻¹) = φ d := fun d => by
    rw [map_mul, map_mul, map_inv, mul_comm (φ g) (φ d), mul_assoc, mul_inv_cancel, mul_one]
  rw [hconj d₀, hconj d₁]

/-- Concrete witness over `Matrix (Fin 2) (Fin 2) ℤ` showing that the two positive Schur
pivots `a₊ᴴ a₊` and `a₋ᴴ a₋` fail to commute in general, confirming that the ordered pair
(or its abelianization in `K₁`) cannot be collapsed to a naive ring-valued determinant. -/
theorem noncomm_schur_pivots_noncomm_witness :
    let a_plus : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 0, 1]
    let a_minus : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 1, 1]
    (a_plusᴴ * a_plus) * (a_minusᴴ * a_minus) ≠ (a_minusᴴ * a_minus) * (a_plusᴴ * a_plus) := by
  intro a_plus a_minus h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 1) h
  norm_num [a_plus, a_minus, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] at h01

end SchurQuasidetAndDieudonneK1Invariance

/-! ## Section 5: Indefinite Krein `KAN` and Exact Bruhat Horizon Criterion -/

section KreinIndefiniteKANAndBruhatHorizon

/-- Signed Krein Gram reduction for `J = gamma1Op = diag(1, -1)` and `Kᴴ * J * K = J`,
together with the signed Schur complement and the exact Krein–Bruhat horizon equivalence. -/
theorem noncomm_krein_kan_gram_reduction_and_horizon {B : Type*} [Ring B] [StarRing B]
    {K : Matrix (Fin 2) (Fin 2) B}
    (hK : Kᴴ * (gamma1Op : Matrix (Fin 2) (Fin 2) B) * K = gamma1Op)
    (a_plus a_minus n : B) :
    let J : Matrix (Fin 2) (Fin 2) B := gamma1Op
    let M := K * iwasawaA a_plus a_minus * iwasawaN n
    let S := Mᴴ * J * M
    S = mat2 (star a_plus * a_plus) (star a_plus * a_plus * n)
             (star n * (star a_plus * a_plus))
             (star n * (star a_plus * a_plus) * n - star a_minus * a_minus) ∧
    S 1 1 - star n * S 0 0 * n = -(star a_minus * a_minus) ∧
    (S 1 1 = 0 ↔ star n * (star a_plus * a_plus) * n = star a_minus * a_minus) := by
  intro J M S
  have h_elim : S = (iwasawaA a_plus a_minus * iwasawaN n)ᴴ * J *
      (iwasawaA a_plus a_minus * iwasawaN n) := by
    dsimp only [S, M]
    calc
      (K * iwasawaA a_plus a_minus * iwasawaN n)ᴴ * J *
          (K * iwasawaA a_plus a_minus * iwasawaN n)
        = (iwasawaN n)ᴴ * (iwasawaA a_plus a_minus)ᴴ * (Kᴴ * J * K) *
            iwasawaA a_plus a_minus * iwasawaN n := by
            simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = (iwasawaN n)ᴴ * (iwasawaA a_plus a_minus)ᴴ * J *
            iwasawaA a_plus a_minus * iwasawaN n := by rw [hK]
      _ = (iwasawaA a_plus a_minus * iwasawaN n)ᴴ * J *
            (iwasawaA a_plus a_minus * iwasawaN n) := by
            simp only [conjTranspose_mul, Matrix.mul_assoc]
  have hS : S = mat2 (star a_plus * a_plus) (star a_plus * a_plus * n)
      (star n * (star a_plus * a_plus))
      (star n * (star a_plus * a_plus) * n - star a_minus * a_minus) := by
    rw [h_elim]
    apply ext_fin2 <;>
      simp [J, gamma1Op, iwasawaA, iwasawaN, Matrix.mul_apply, Fin.sum_univ_two]
    · noncomm_ring
    · noncomm_ring
    · noncomm_ring
  refine ⟨hS, ?_, ?_⟩
  · rw [hS]; simp [mul_assoc]
  · rw [hS]; exact sub_eq_zero

end KreinIndefiniteKANAndBruhatHorizon

/-! ## Section 6: 5-Graded Peirce Horizon-Free Synthesis -/

section PeirceFiveGradedHorizonFreeSynthesis

/-- Unified noncommutative Iwasawa obstruction-resolution synthesis bridging the exact
degree-2 unipotent exponential inverse from `IwasawaWeylConePeirce` with the noncommutative
`KAN` semidirect inverse, `U(B) × U(B)` uniqueness, and exact Krein–Bruhat horizon laws. -/
theorem noncomm_iwasawa_obstruction_resolution_synthesis
    {A : Type*} [Ring A] [Algebra ℝ A]
    (T : InfoGeometry.OperatorAlgebra.RecursivePeirceTowerFiveGrading.ThreePeircePartition A)
    (X : A)
    {B : Type*} [Ring B] [StarRing B]
    {K₁ K₂ : Matrix (Fin 2) (Fin 2) B}
    (hK₁ : K₁ᴴ * K₁ = 1) (hK₂ : K₂ᴴ * K₂ = 1)
    (a_plus a_minus b_plus b_minus : Bˣ) (n₁ n₂ : B)
    (heq : K₁ * iwasawaA (a_plus : B) (a_minus : B) * iwasawaN n₁ =
           K₂ * iwasawaA (b_plus : B) (b_minus : B) * iwasawaN n₂) :
    InfoGeometry.OperatorAlgebra.IwasawaWeylConePeirce.expNPlus T X *
      InfoGeometry.OperatorAlgebra.IwasawaWeylConePeirce.expNPlus T (-X) = 1 ∧
    ((iwasawaA (a_plus : B) (a_minus : B) * iwasawaN n₁) *
      (iwasawaN (-n₁) * iwasawaA (↑a_plus⁻¹ : B) (↑a_minus⁻¹ : B)) = 1) ∧
    n₁ = n₂ ∧
    K₂ = K₁ * iwasawaA ((a_plus : B) * (↑b_plus⁻¹ : B)) ((a_minus : B) * (↑b_minus⁻¹ : B)) := by
  have hexp := InfoGeometry.OperatorAlgebra.IwasawaWeylConePeirce.expNPlus_mul_expNPlus_neg T X
  have hinv := (noncomm_iwasawa_AN_inv a_plus a_minus n₁).1
  obtain ⟨hn, _, _, _, _, hK_eq⟩ :=
    noncomm_kan_uniqueness_up_to_diagonal_unitary hK₁ hK₂ a_plus a_minus b_plus b_minus n₁ n₂ heq
  exact ⟨hexp, hinv, hn, hK_eq⟩

/-- Concrete shear matrices over `ℤ` witnessing non-commutativity on `Matrix (Fin 2) (Fin 2) ℤ`. -/
def iwasawaWitnessA : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 0, 1]
def iwasawaWitnessB : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 1, 1]

/-- Concrete non-commutativity witness on `Matrix (Fin 2) (Fin 2) ℤ` for OpenGauss T16. -/
theorem noncomm_iwasawa_matrix_noncomm_witness :
    iwasawaWitnessA * iwasawaWitnessB ≠ iwasawaWitnessB * iwasawaWitnessA := by
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 0) h
  norm_num [iwasawaWitnessA, iwasawaWitnessB, Matrix.mul_apply, Fin.sum_univ_two] at h00

end PeirceFiveGradedHorizonFreeSynthesis

end InfoGeometry.Algebra.NoncommutativeIwasawaObstructionResolution
