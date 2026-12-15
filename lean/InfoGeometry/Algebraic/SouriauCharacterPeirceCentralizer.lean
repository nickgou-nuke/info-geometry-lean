/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.NoncommRing
import InfoGeometry.Core.PeirceDecomposition
import InfoGeometry.Algebraic.StabilizerCodeNarainLattice

/-!
# Finite Weighted Transforms, Peirce `P₂/P₁/P₀` Grading, and Split Centralizers

Connects the repository's finite partition sums, Pauli sign sums, noncommutative
Peirce `P₂/P₁/P₀` grading, an inner sign involution, and the algebraic projection
onto an idempotent's centralizer. No global, analytic, or von Neumann algebra
construction is asserted here.

1. **Finite weighted transform (`characterTransform`):** a sum
   `∑ s, χ s * w s` over a finite type. It has linearity, bijection equivariance,
   and product factorization, but the definition does not require `χ` to satisfy
   group-character laws. The Souriau/Laplace, parity-weighted, and Mellin entries
   are finite-sum or pointwise specializations; they do not prove an integral or
   contour transform.
2. **Pauli sign transform:** the code identifies the finite Pauli sign sum with
   `characterTransform` by `rfl`. This is a definitional identification, not an
   orthogonality, inversion, or Plancherel theorem.
3. **Peirce grading and centralizer (`[Ring A]`):** for an idempotent `P` and
   `Q = 1 - P`, it proves the `P₂/P₁/P₀` resolution, mutual orthogonality,
   involutive inner sign action, centralizer/kernel equivalence, and even/odd
   multiplication rules. “Cartan involution” here refers only to the sign element
   `Z_P = P - Q` and its conjugation in a unital associative ring; no star
   structure or positivity is assumed.
4. **Algebraic expectation:** `E(X) = P X P + Q X Q` is proved to map into the
   centralizer, satisfy its bimodule law, and have the odd sector as kernel. It is
   not a positive or contractive C-star/von Neumann conditional expectation. The
   corner lemma gives projection multiplicativity under a commuting-left-factor
   hypothesis; it does not construct an algebra equivalence with a product of
   corner rings.
5. **Concrete witness:** a noncommuting projector and off-diagonal matrix in
   `Matrix (Fin 2) (Fin 2) ℝ` exhibit the odd sector nontrivially.
-/

noncomputable section

open scoped BigOperators
open InfoGeometry.Core.PeirceDecomposition

namespace InfoGeometry.Algebraic.SouriauPeirce

/-! ### 1. General Finite Character Transforms: Laplace, Souriau, Mellin & Pauli Fourier -/

/-- General finite weighted sum pairing functions `χ,w : S → R`. No character laws are assumed. -/
def characterTransform {S R : Type*} [Fintype S] [CommSemiring R]
    (χ w : S → R) : R :=
  ∑ s : S, χ s * w s

theorem characterTransform_add_right {S R : Type*} [Fintype S] [CommSemiring R]
    (χ w₁ w₂ : S → R) :
    characterTransform χ (fun s => w₁ s + w₂ s) =
      characterTransform χ w₁ + characterTransform χ w₂ := by
  unfold characterTransform
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => mul_add (χ s) (w₁ s) (w₂ s)

theorem characterTransform_smul_right {S R : Type*} [Fintype S] [CommSemiring R]
    (χ w : S → R) (a : R) :
    characterTransform χ (fun s => a * w s) = a * characterTransform χ w := by
  unfold characterTransform
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => by ring

/-- Exact equivariance of `characterTransform` under any bijection `e : S ≃ S'`. -/
theorem characterTransform_equiv_comp {S S' R : Type*}
    [Fintype S] [Fintype S'] [CommSemiring R]
    (e : S ≃ S') (χ w : S' → R) :
    characterTransform (χ ∘ e) (w ∘ e) = characterTransform χ w := by
  unfold characterTransform
  exact Fintype.sum_equiv e (fun s => χ (e s) * w (e s)) (fun s' => χ s' * w s') fun _ => rfl

/-- Product factorization of character transforms on product state spaces `S₁ × S₂`. -/
theorem characterTransform_prod {S₁ S₂ R : Type*}
    [Fintype S₁] [Fintype S₂] [CommSemiring R]
    (χ₁ w₁ : S₁ → R) (χ₂ w₂ : S₂ → R) :
    characterTransform (fun p : S₁ × S₂ => χ₁ p.1 * χ₂ p.2)
        (fun p : S₁ × S₂ => w₁ p.1 * w₂ p.2) =
      characterTransform χ₁ w₁ * characterTransform χ₂ w₂ := by
  unfold characterTransform
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s₂ _ => by ring

/-- Souriau / Gibbs Laplace character `exp(-τ * E s)`. -/
def laplaceCharacter {S : Type*} (E : S → ℝ) (τ : ℝ) (s : S) : ℝ :=
  Real.exp (-(τ * E s))

/-- Super-parity graded Souriau / Gibbs character `parity s * exp(-τ * E s)`. -/
def gradedLaplaceCharacter {S : Type*} (parity : S → ℤ) (E : S → ℝ) (τ : ℝ) (s : S) : ℝ :=
  ((parity s : ℤ) : ℝ) * Real.exp (-(τ * E s))

/-- Mellin character `(λ s)^(-z)` written in additive log-scale form `exp(-z * log (λ s))`. -/
def mellinCharacter {S : Type*} (lam : S → ℝ) (z : ℝ) (s : S) : ℝ :=
  Real.exp (-(z * Real.log (lam s)))

theorem laplaceCharacter_partition {S : Type*} [Fintype S] (E : S → ℝ) (τ : ℝ) :
    characterTransform (laplaceCharacter E τ) (fun _ => 1) =
      ∑ s : S, Real.exp (-(τ * E s)) := by
  unfold characterTransform laplaceCharacter
  refine Finset.sum_congr rfl fun s _ => mul_one _

/-- Exact identification of the graded Souriau character transform with
`SplitCharge.finiteChargeSupertrace` from `InfoGeometry.Algebraic.SplitChargeLattice`. -/
theorem gradedLaplaceCharacter_eq_finiteChargeSupertrace {n : ℕ}
    (S : InfoGeometry.Algebraic.Split.SplitCharge.FiniteChargeSpectrum n)
    (E : InfoGeometry.Algebraic.Split.SplitCharge.ChargeFunctional n) (τ : ℝ) :
    characterTransform
        (gradedLaplaceCharacter S.parity (fun s => E.weight (S.charge s)) τ)
        (fun _ => 1) =
      InfoGeometry.Algebraic.Split.SplitCharge.finiteChargeSupertrace S E τ := by
  unfold characterTransform gradedLaplaceCharacter
    InfoGeometry.Algebraic.Split.SplitCharge.finiteChargeSupertrace
  refine Finset.sum_congr rfl fun s _ => mul_one _

/-- Exact log-coordinate identification between Mellin and Laplace characters. -/
theorem mellinCharacter_eq_laplaceCharacter_log {S : Type*} (lam : S → ℝ) (z : ℝ) :
    mellinCharacter lam z = laplaceCharacter (fun s => Real.log (lam s)) z :=
  rfl

theorem mellinCharacter_eq_rpow_of_pos {S : Type*} (lam : S → ℝ) (z : ℝ)
    {s : S} (hs : 0 < lam s) :
    mellinCharacter lam z s = (lam s) ^ (-z) := by
  unfold mellinCharacter
  rw [Real.rpow_def_of_pos hs, mul_comm (Real.log (lam s)) (-z), neg_mul]

/-- Sectorial parity split: combining the ungraded Souriau partition `Z₊` and graded supertrace
partition `Z₋` projects onto the even (`parity = +1`) and odd (`parity = -1`) energy sectors. -/
theorem sectorial_parity_split {S : Type*} [Fintype S]
    (parity : S → ℤ) (hParity : ∀ s : S, parity s = 1 ∨ parity s = -1)
    (E : S → ℝ) (τ : ℝ) :
    let Z_plus := characterTransform (laplaceCharacter E τ) (fun _ => 1)
    let Z_minus := characterTransform (gradedLaplaceCharacter parity E τ) (fun _ => 1)
    ((Z_plus + Z_minus) / 2 =
        ∑ s : S, if parity s = 1 then Real.exp (-(τ * E s)) else 0) ∧
    ((Z_plus - Z_minus) / 2 =
        ∑ s : S, if parity s = -1 then Real.exp (-(τ * E s)) else 0) := by
  classical
  intro Z_plus Z_minus
  have hPlus : Z_plus = ∑ s : S, Real.exp (-(τ * E s)) :=
    laplaceCharacter_partition E τ
  have hMinus : Z_minus = ∑ s : S, ((parity s : ℤ) : ℝ) * Real.exp (-(τ * E s)) := by
    unfold Z_minus characterTransform gradedLaplaceCharacter
    refine Finset.sum_congr rfl fun s _ => mul_one _
  constructor
  · rw [hPlus, hMinus, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ => ?_
    rcases hParity s with hs | hs
    · simp [hs]
    · simp [hs]
  · rw [hPlus, hMinus, ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ => ?_
    rcases hParity s with hs | hs
    · simp [hs]
    · simp [hs]

/-- Symplectic Fourier transform on binary stabilizer codewords `BinaryCodeword n` as a
`characterTransform` specialization. -/
theorem pauliFourier_as_characterTransform {n : ℕ} {R : Type*} [CommRing R]
    (d : InfoGeometry.Algebraic.Split.BinaryCodeword n)
    (w : InfoGeometry.Algebraic.Split.BinaryCodeword n → R) :
    characterTransform
        (fun c => (InfoGeometry.Algebraic.Split.pauliTotalCommSign c d : R)) w =
      ∑ c : InfoGeometry.Algebraic.Split.BinaryCodeword n,
        (InfoGeometry.Algebraic.Split.pauliTotalCommSign c d : R) * w c :=
  rfl

/-! ### 2. Noncommutative Peirce `P₂/P₁/P₀`, Cartan Involution, Supergrading & Centralizer -/

section PeirceSupergrading

variable {A : Type*} [Ring A]

/-- Inner sign element `Z_P = P - Q = 2P - 1` associated to an idempotent `P`.
Its conjugation is an involution; this definition alone is not a Lie-theoretic Cartan involution. -/
def cartanInvolution (P : A) : A :=
  P - complementIdempotent P

/-- Conjugation / adjoint action `Ad_{Z_P}(X) = Z_P * X * Z_P` on the noncommutative ring `A`. -/
def cartanAd (P X : A) : A :=
  cartanInvolution P * X * cartanInvolution P

/-- Grade `+2` / diagonal corner projector `P₂(X) = P * X * P`. -/
def peirceP2 (P X : A) : A :=
  P * X * P

/-- Grade `0` / complementary corner projector `P₀(X) = Q * X * Q`. -/
def peirceP0 (P X : A) : A :=
  complementIdempotent P * X * complementIdempotent P

/-- Odd off-diagonal Peirce projector `P₁(X) = P * X * Q + Q * X * P`. -/
def peirceP1 (P X : A) : A :=
  P * X * complementIdempotent P + complementIdempotent P * X * P

theorem cartanInvolution_eq_two_mul_sub_one (P : A) :
    cartanInvolution P = P + P - 1 := by
  unfold cartanInvolution complementIdempotent
  noncomm_ring

theorem cartanInvolution_sq (P : A) (hP : P * P = P) :
    cartanInvolution P * cartanInvolution P = 1 := by
  unfold cartanInvolution
  rw [sub_mul, mul_sub, mul_sub, hP, idempotent_mul_complement P hP,
    complement_mul_idempotent P hP, complementIdempotent_sq P hP]
  unfold complementIdempotent
  noncomm_ring

theorem cartanInvolution_mul_idem (P : A) (hP : P * P = P) :
    cartanInvolution P * P = P := by
  unfold cartanInvolution
  rw [sub_mul, hP, complement_mul_idempotent P hP, sub_zero]

theorem idem_mul_cartanInvolution (P : A) (hP : P * P = P) :
    P * cartanInvolution P = P := by
  unfold cartanInvolution
  rw [mul_sub, hP, idempotent_mul_complement P hP, sub_zero]

theorem cartanInvolution_mul_comp (P : A) (hP : P * P = P) :
    cartanInvolution P * complementIdempotent P = -complementIdempotent P := by
  unfold cartanInvolution
  rw [sub_mul, idempotent_mul_complement P hP, complementIdempotent_sq P hP, zero_sub]

theorem comp_mul_cartanInvolution (P : A) (hP : P * P = P) :
    complementIdempotent P * cartanInvolution P = -complementIdempotent P := by
  unfold cartanInvolution
  rw [mul_sub, complement_mul_idempotent P hP, complementIdempotent_sq P hP, zero_sub]

theorem cartanAd_involutive (P : A) (hP : P * P = P) (X : A) :
    cartanAd P (cartanAd P X) = X := by
  unfold cartanAd
  have hsq := cartanInvolution_sq P hP
  calc
    cartanInvolution P * (cartanInvolution P * X * cartanInvolution P) * cartanInvolution P
        = (cartanInvolution P * cartanInvolution P) * X *
            (cartanInvolution P * cartanInvolution P) := by
          simp only [mul_assoc]
    _ = 1 * X * 1 := by rw [hsq]
    _ = X := by rw [one_mul, mul_one]

theorem cartanAd_mul (P : A) (hP : P * P = P) (X Y : A) :
    cartanAd P (X * Y) = cartanAd P X * cartanAd P Y := by
  unfold cartanAd
  have hsq := cartanInvolution_sq P hP
  calc
    cartanInvolution P * (X * Y) * cartanInvolution P
        = cartanInvolution P * (X * (1 * Y)) * cartanInvolution P := by rw [one_mul]
    _ = (cartanInvolution P * X * cartanInvolution P) *
          (cartanInvolution P * Y * cartanInvolution P) := by
          rw [← hsq]
          simp only [mul_assoc]

theorem cartanAd_add (P X Y : A) :
    cartanAd P (X + Y) = cartanAd P X + cartanAd P Y := by
  unfold cartanAd
  noncomm_ring

theorem peirce_resolution (P X : A) :
    peirceP2 P X + peirceP1 P X + peirceP0 P X = X := by
  unfold peirceP2 peirceP1 peirceP0 complementIdempotent
  noncomm_ring

theorem peirceP2_idem (P : A) (hP : P * P = P) (X : A) :
    peirceP2 P (peirceP2 P X) = peirceP2 P X := by
  unfold peirceP2
  calc
    P * (P * X * P) * P = (P * P) * X * (P * P) := by simp only [mul_assoc]
    _ = P * X * P := by rw [hP]

theorem peirceP0_idem (P : A) (hP : P * P = P) (X : A) :
    peirceP0 P (peirceP0 P X) = peirceP0 P X := by
  unfold peirceP0
  have hQ := complementIdempotent_sq P hP
  calc
    complementIdempotent P * (complementIdempotent P * X * complementIdempotent P) *
        complementIdempotent P
        = (complementIdempotent P * complementIdempotent P) * X *
            (complementIdempotent P * complementIdempotent P) := by simp only [mul_assoc]
    _ = complementIdempotent P * X * complementIdempotent P := by rw [hQ]

theorem peirceP1_idem (P : A) (hP : P * P = P) (X : A) :
    peirceP1 P (peirceP1 P X) = peirceP1 P X := by
  unfold peirceP1
  simp only [mul_add, mul_assoc, hP, complementIdempotent_sq P hP,
    idempotent_mul_nested P hP, complement_mul_nested P hP,
    idempotent_complement_nested P hP, complement_idempotent_nested P hP,
    add_zero, zero_add]

theorem peirceP2_peirceP0 (P : A) (hP : P * P = P) (X : A) :
    peirceP2 P (peirceP0 P X) = 0 := by
  simp only [peirceP2, peirceP0, mul_assoc, idempotent_complement_nested P hP, zero_mul]

theorem peirceP0_peirceP2 (P : A) (hP : P * P = P) (X : A) :
    peirceP0 P (peirceP2 P X) = 0 := by
  simp only [peirceP0, peirceP2, mul_assoc, complement_idempotent_nested P hP, zero_mul]

theorem peirceP2_peirceP1 (P : A) (hP : P * P = P) (X : A) :
    peirceP2 P (peirceP1 P X) = 0 := by
  simp only [peirceP2, peirceP1, mul_add, mul_assoc,
    complement_mul_idempotent P hP, idempotent_complement_nested P hP,
    mul_zero, add_zero]

theorem peirceP1_peirceP2 (P : A) (hP : P * P = P) (X : A) :
    peirceP1 P (peirceP2 P X) = 0 := by
  simp only [peirceP1, peirceP2, mul_assoc,
    idempotent_mul_complement P hP, complement_idempotent_nested P hP,
    zero_mul, mul_zero, add_zero]

theorem peirceP0_peirceP1 (P : A) (hP : P * P = P) (X : A) :
    peirceP0 P (peirceP1 P X) = 0 := by
  simp only [peirceP0, peirceP1, mul_add, add_mul, mul_assoc,
    idempotent_mul_complement P hP, complement_idempotent_nested P hP,
    zero_mul, mul_zero, add_zero]

theorem peirceP1_peirceP0 (P : A) (hP : P * P = P) (X : A) :
    peirceP1 P (peirceP0 P X) = 0 := by
  simp only [peirceP1, peirceP0, mul_assoc,
    complement_mul_idempotent P hP, idempotent_complement_nested P hP,
    zero_mul, mul_zero, add_zero]

/-- Grade `+2` (`P₂`) is fixed (`+1` eigenspace) by the Cartan involution conjugation `Ad_{Z_P}`. -/
theorem cartanAd_peirceP2 (P : A) (hP : P * P = P) (X : A) :
    cartanAd P (peirceP2 P X) = peirceP2 P X := by
  unfold cartanAd peirceP2
  calc
    cartanInvolution P * (P * X * P) * cartanInvolution P
        = (cartanInvolution P * P) * X * (P * cartanInvolution P) := by
          simp only [mul_assoc]
    _ = P * X * P := by
          rw [cartanInvolution_mul_idem P hP, idem_mul_cartanInvolution P hP]

/-- Grade `0` (`P₀`) is fixed (`+1` eigenspace) by the Cartan involution conjugation `Ad_{Z_P}`. -/
theorem cartanAd_peirceP0 (P : A) (hP : P * P = P) (X : A) :
    cartanAd P (peirceP0 P X) = peirceP0 P X := by
  unfold cartanAd peirceP0
  calc
    cartanInvolution P * (complementIdempotent P * X * complementIdempotent P) *
        cartanInvolution P
        = (cartanInvolution P * complementIdempotent P) * X *
            (complementIdempotent P * cartanInvolution P) := by simp only [mul_assoc]
    _ = (-complementIdempotent P) * X * (-complementIdempotent P) := by
          rw [cartanInvolution_mul_comp P hP, comp_mul_cartanInvolution P hP]
    _ = complementIdempotent P * X * complementIdempotent P := by noncomm_ring

/-- Odd sector (`P₁`) is negated (`-1` eigenspace) by the Cartan involution conjugation `Ad_{Z_P}`. -/
theorem cartanAd_peirceP1 (P : A) (hP : P * P = P) (X : A) :
    cartanAd P (peirceP1 P X) = -peirceP1 P X := by
  unfold cartanAd peirceP1
  rw [mul_add, add_mul]
  have h1 :
      cartanInvolution P * (P * X * complementIdempotent P) * cartanInvolution P =
        -(P * X * complementIdempotent P) := by
    calc
      cartanInvolution P * (P * X * complementIdempotent P) * cartanInvolution P
          = (cartanInvolution P * P) * X * (complementIdempotent P * cartanInvolution P) := by
            simp only [mul_assoc]
      _ = P * X * (-complementIdempotent P) := by
            rw [cartanInvolution_mul_idem P hP, comp_mul_cartanInvolution P hP]
      _ = -(P * X * complementIdempotent P) := by noncomm_ring
  have h2 :
      cartanInvolution P * (complementIdempotent P * X * P) * cartanInvolution P =
        -(complementIdempotent P * X * P) := by
    calc
      cartanInvolution P * (complementIdempotent P * X * P) * cartanInvolution P
          = (cartanInvolution P * complementIdempotent P) * X * (P * cartanInvolution P) := by
            simp only [mul_assoc]
      _ = (-complementIdempotent P) * X * P := by
            rw [cartanInvolution_mul_comp P hP, idem_mul_cartanInvolution P hP]
      _ = -(complementIdempotent P * X * P) := by noncomm_ring
  rw [h1, h2]
  noncomm_ring

/-- Exact spectral decomposition of `cartanAd P X` into even minus odd Peirce sectors:
`Ad_{Z_P}(X) = P₂(X) + P₀(X) - P₁(X)`. -/
theorem cartanAd_eq_even_sub_odd (P : A) (hP : P * P = P) (X : A) :
    cartanAd P X = (peirceP2 P X + peirceP0 P X) - peirceP1 P X := by
  conv_lhs => rw [← peirce_resolution P X]
  rw [cartanAd_add, cartanAd_add, cartanAd_peirceP2 P hP,
    cartanAd_peirceP1 P hP, cartanAd_peirceP0 P hP]
  noncomm_ring

/-- Noncommutative centralizer (commutant `{P}'`) of `P` inside the associative ring `A`,
bundled as a genuine subring. -/
def peirceCentralizer (P : A) : Subring A where
  carrier := {X | P * X = X * P}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' {u v} hu hv := by
    change P * u = u * P at hu
    change P * v = v * P at hv
    change P * (u + v) = (u + v) * P
    rw [mul_add, add_mul, hu, hv]
  neg_mem' {u} hu := by
    change P * u = u * P at hu
    change P * (-u) = (-u) * P
    rw [mul_neg, neg_mul, hu]
  mul_mem' {u v} hu hv := by
    change P * u = u * P at hu
    change P * v = v * P at hv
    change P * (u * v) = (u * v) * P
    calc
      P * (u * v) = (P * u) * v := (mul_assoc _ _ _).symm
      _ = (u * P) * v := by rw [hu]
      _ = u * (P * v) := mul_assoc _ _ _
      _ = u * (v * P) := by rw [hv]
      _ = (u * v) * P := (mul_assoc _ _ _).symm

@[simp]
theorem mem_peirceCentralizer (P X : A) :
    X ∈ peirceCentralizer P ↔ P * X = X * P :=
  Iff.rfl

/-- Exact stabilizer / kernel identification (over any unital ring `A`, no characteristic
restriction): `X` belongs to the commutant `{P}'` iff `X ∈ ker(P₁)`. -/
theorem mem_peirceCentralizer_iff_ker_peirceP1 (P : A) (hP : P * P = P) (X : A) :
    X ∈ peirceCentralizer P ↔ peirceP1 P X = 0 := by
  constructor
  · intro hComm
    rw [mem_peirceCentralizer] at hComm
    unfold peirceP1
    have h1 : P * X * complementIdempotent P = 0 := by
      rw [hComm, mul_assoc, idempotent_mul_complement P hP, mul_zero]
    have h2 : complementIdempotent P * X * P = 0 := by
      rw [mul_assoc, ← hComm, ← mul_assoc, complement_mul_idempotent P hP, zero_mul]
    rw [h1, h2, add_zero]
  · intro hKer
    have hLeft : P * peirceP1 P X = 0 := by rw [hKer, mul_zero]
    have hRight : peirceP1 P X * P = 0 := by rw [hKer, zero_mul]
    unfold peirceP1 at hLeft hRight
    simp only [mul_add, add_mul, mul_assoc, hP, idempotent_mul_nested P hP,
      idempotent_complement_nested P hP, complement_mul_idempotent P hP,
      mul_zero, add_zero, zero_add] at hLeft hRight
    rw [← mul_assoc] at hLeft hRight
    have hPX : P * X = P * X * P := by
      have hsub : P * X - P * X * P = 0 := by
        calc
          P * X - P * X * P = P * X * (1 - P) := by noncomm_ring
          _ = P * X * complementIdempotent P := rfl
          _ = 0 := hLeft
      exact sub_eq_zero.mp hsub
    have hXP : X * P = P * X * P := by
      have hsub : X * P - P * X * P = 0 := by
        calc
          X * P - P * X * P = (1 - P) * X * P := by noncomm_ring
          _ = complementIdempotent P * X * P := rfl
          _ = 0 := hRight
      exact sub_eq_zero.mp hsub
    exact hPX.trans hXP.symm

/-- `X` commutes with `P` iff `X` equals its even Peirce projection `P₂(X) + P₀(X)`. -/
theorem mem_peirceCentralizer_iff_eq_P2_add_P0 (P : A) (hP : P * P = P) (X : A) :
    X ∈ peirceCentralizer P ↔ X = peirceP2 P X + peirceP0 P X := by
  rw [mem_peirceCentralizer_iff_ker_peirceP1 P hP]
  constructor
  · intro hKer
    have hRes := peirce_resolution P X
    rw [hKer, add_zero] at hRes
    exact hRes.symm
  · intro hEven
    have hRes := peirce_resolution P X
    calc
      peirceP1 P X = (peirceP2 P X + peirceP1 P X + peirceP0 P X) - (peirceP2 P X + peirceP0 P X) := by
            noncomm_ring
      _ = X - (peirceP2 P X + peirceP0 P X) := by rw [hRes]
      _ = 0 := by rw [← hEven, sub_self]

/-- Odd Peirce sector predicate `X ∈ ker(P₂) ∩ ker(P₀)`. -/
def IsPeirceOdd (P X : A) : Prop :=
  peirceP2 P X = 0 ∧ peirceP0 P X = 0

theorem isPeirceOdd_iff_eq_peirceP1 (P : A) (hP : P * P = P) (X : A) :
    IsPeirceOdd P X ↔ X = peirceP1 P X := by
  unfold IsPeirceOdd
  constructor
  · rintro ⟨h2, h0⟩
    have hRes := peirce_resolution P X
    rw [h2, h0, zero_add, add_zero] at hRes
    exact hRes.symm
  · intro hOdd
    rw [hOdd]
    exact ⟨peirceP2_peirceP1 P hP X, peirceP0_peirceP1 P hP X⟩

/-- Unconditional direction over `[Ring A]`: commuting with `P` implies commuting with `Z_P`. -/
theorem mem_peirceCentralizer_imp_comm_cartan (P X : A)
    (hX : X ∈ peirceCentralizer P) :
    cartanInvolution P * X = X * cartanInvolution P := by
  rw [cartanInvolution_eq_two_mul_sub_one]
  rw [mem_peirceCentralizer] at hX
  calc
    (P + P - 1) * X = P * X + P * X - X := by noncomm_ring
    _ = X * P + X * P - X := by rw [hX]
    _ = X * (P + P - 1) := by noncomm_ring

/-- Supergrading `even * odd ⊆ odd`: multiplying a commutant element by an odd element stays odd. -/
theorem even_mul_odd_mem_odd (P : A) {A₀ X : A}
    (hA : A₀ ∈ peirceCentralizer P) (hX : IsPeirceOdd P X) :
    IsPeirceOdd P (A₀ * X) := by
  rw [mem_peirceCentralizer] at hA
  have hQ : complementIdempotent P * A₀ = A₀ * complementIdempotent P := by
    unfold complementIdempotent
    calc
      (1 - P) * A₀ = A₀ - P * A₀ := by noncomm_ring
      _ = A₀ - A₀ * P := by rw [hA]
      _ = A₀ * (1 - P) := by noncomm_ring
  constructor
  · unfold peirceP2
    calc
      P * (A₀ * X) * P = (P * A₀) * X * P := by simp only [mul_assoc]
      _ = (A₀ * P) * X * P := by rw [hA]
      _ = A₀ * peirceP2 P X := by unfold peirceP2; simp only [mul_assoc]
      _ = 0 := by rw [hX.1, mul_zero]
  · unfold peirceP0
    calc
      complementIdempotent P * (A₀ * X) * complementIdempotent P
          = (complementIdempotent P * A₀) * X * complementIdempotent P := by
            simp only [mul_assoc]
      _ = (A₀ * complementIdempotent P) * X * complementIdempotent P := by rw [hQ]
      _ = A₀ * peirceP0 P X := by unfold peirceP0; simp only [mul_assoc]
      _ = 0 := by rw [hX.2, mul_zero]

/-- Supergrading `odd * even ⊆ odd`: multiplying an odd element by a commutant element stays odd. -/
theorem odd_mul_even_mem_odd (P : A) {X A₀ : A}
    (hX : IsPeirceOdd P X) (hA : A₀ ∈ peirceCentralizer P) :
    IsPeirceOdd P (X * A₀) := by
  rw [mem_peirceCentralizer] at hA
  have hQ : complementIdempotent P * A₀ = A₀ * complementIdempotent P := by
    unfold complementIdempotent
    calc
      (1 - P) * A₀ = A₀ - P * A₀ := by noncomm_ring
      _ = A₀ - A₀ * P := by rw [hA]
      _ = A₀ * (1 - P) := by noncomm_ring
  constructor
  · unfold peirceP2
    calc
      P * (X * A₀) * P = P * X * (A₀ * P) := by simp only [mul_assoc]
      _ = P * X * (P * A₀) := by rw [← hA]
      _ = peirceP2 P X * A₀ := by unfold peirceP2; simp only [mul_assoc]
      _ = 0 := by rw [hX.1, zero_mul]
  · unfold peirceP0
    calc
      complementIdempotent P * (X * A₀) * complementIdempotent P
          = complementIdempotent P * X * (A₀ * complementIdempotent P) := by
            simp only [mul_assoc]
      _ = complementIdempotent P * X * (complementIdempotent P * A₀) := by rw [← hQ]
      _ = peirceP0 P X * A₀ := by unfold peirceP0; simp only [mul_assoc]
      _ = 0 := by rw [hX.2, zero_mul]

/-- Supergrading `odd * odd ⊆ even`: the product of two odd Peirce operators lies in the
commutant `peirceCentralizer P` (diagonal corners `P A P ⊕ Q A Q`). -/
theorem odd_mul_odd_mem_even (P : A) (hP : P * P = P) {X Y : A}
    (hX : IsPeirceOdd P X) (hY : IsPeirceOdd P Y) :
    X * Y ∈ peirceCentralizer P := by
  rw [mem_peirceCentralizer_iff_ker_peirceP1 P hP]
  rw [isPeirceOdd_iff_eq_peirceP1 P hP] at hX hY
  rw [hX, hY]
  unfold peirceP1
  simp only [mul_add, add_mul, mul_assoc, idempotent_mul_complement P hP,
    complement_mul_idempotent P hP, idempotent_mul_nested P hP,
    complement_mul_nested P hP, idempotent_complement_nested P hP,
    complement_idempotent_nested P hP, mul_zero, add_zero, zero_add]

/-- Corner projection multiplicativity: if `X` commutes with `P`, then `P₂` and `P₀`
project `X * Y` multiplicatively onto the respective corners. This does not assert a
separate algebra equivalence with a product of corner rings. -/
theorem peirceCentralizer_mul_splits (P : A) (hP : P * P = P) {X : A} (Y : A)
    (hX : X ∈ peirceCentralizer P) :
    peirceP2 P (X * Y) = peirceP2 P X * peirceP2 P Y ∧
      peirceP0 P (X * Y) = peirceP0 P X * peirceP0 P Y := by
  rw [mem_peirceCentralizer] at hX
  have hQX : X * complementIdempotent P = complementIdempotent P * X := by
    unfold complementIdempotent
    calc
      X * (1 - P) = X - X * P := by noncomm_ring
      _ = X - P * X := by rw [hX]
      _ = (1 - P) * X := by noncomm_ring
  constructor
  · unfold peirceP2
    symm
    calc
      (P * X * P) * (P * Y * P) = P * (X * (P * P)) * Y * P := by simp only [mul_assoc]
      _ = P * (X * P) * Y * P := by rw [hP]
      _ = P * (P * X) * Y * P := by rw [hX]
      _ = (P * P) * (X * Y) * P := by simp only [mul_assoc]
      _ = P * (X * Y) * P := by rw [hP]
  · unfold peirceP0
    have hQ := complementIdempotent_sq P hP
    symm
    calc
      (complementIdempotent P * X * complementIdempotent P) *
          (complementIdempotent P * Y * complementIdempotent P)
          = complementIdempotent P * (X * (complementIdempotent P * complementIdempotent P)) *
              Y * complementIdempotent P := by simp only [mul_assoc]
      _ = complementIdempotent P * (X * complementIdempotent P) * Y * complementIdempotent P := by
            rw [hQ]
      _ = complementIdempotent P * (complementIdempotent P * X) * Y * complementIdempotent P := by
            rw [hQX]
      _ = (complementIdempotent P * complementIdempotent P) * (X * Y) * complementIdempotent P := by
            simp only [mul_assoc]
      _ = complementIdempotent P * (X * Y) * complementIdempotent P := by rw [hQ]

/-- Algebraic projection onto `{P}'` along the off-diagonal Peirce sector.
No positivity, norm contractivity, or C*-algebra/von Neumann structure is asserted. -/
def peirceConditionalExpectation (P X : A) : A :=
  peirceP2 P X + peirceP0 P X

private theorem peirceP1_add (P X Y : A) :
    peirceP1 P (X + Y) = peirceP1 P X + peirceP1 P Y := by
  unfold peirceP1
  noncomm_ring

theorem peirceConditionalExpectation_mem_centralizer (P : A) (hP : P * P = P) (X : A) :
    peirceConditionalExpectation P X ∈ peirceCentralizer P := by
  rw [mem_peirceCentralizer_iff_ker_peirceP1 P hP]
  unfold peirceConditionalExpectation
  rw [peirceP1_add, peirceP1_peirceP2 P hP, peirceP1_peirceP0 P hP, add_zero]

/-- Bimodule property of the noncommutative conditional expectation onto `{P}'`:
for `A₁, A₂ ∈ peirceCentralizer P` and any `X : A`, `E_P(A₁ * X * A₂) = A₁ * E_P(X) * A₂`. -/
theorem peirceConditionalExpectation_bimodule (P : A) {A₁ A₂ : A} (X : A)
    (h1 : A₁ ∈ peirceCentralizer P) (h2 : A₂ ∈ peirceCentralizer P) :
    peirceConditionalExpectation P (A₁ * X * A₂) =
      A₁ * peirceConditionalExpectation P X * A₂ := by
  rw [mem_peirceCentralizer] at h1 h2
  have hQ1 : A₁ * complementIdempotent P = complementIdempotent P * A₁ := by
    unfold complementIdempotent
    calc
      A₁ * (1 - P) = A₁ - A₁ * P := by noncomm_ring
      _ = A₁ - P * A₁ := by rw [h1]
      _ = (1 - P) * A₁ := by noncomm_ring
  have hQ2 : complementIdempotent P * A₂ = A₂ * complementIdempotent P := by
    unfold complementIdempotent
    calc
      (1 - P) * A₂ = A₂ - P * A₂ := by noncomm_ring
      _ = A₂ - A₂ * P := by rw [h2]
      _ = A₂ * (1 - P) := by noncomm_ring
  unfold peirceConditionalExpectation peirceP2 peirceP0
  calc
    P * (A₁ * X * A₂) * P +
        complementIdempotent P * (A₁ * X * A₂) * complementIdempotent P
        = (P * A₁) * X * (A₂ * P) +
            (complementIdempotent P * A₁) * X * (A₂ * complementIdempotent P) := by
          simp only [mul_assoc]
    _ = (A₁ * P) * X * (P * A₂) +
            (A₁ * complementIdempotent P) * X * (complementIdempotent P * A₂) := by
          rw [h1, ← h2, ← hQ1, ← hQ2]
    _ = A₁ * (P * X * P + complementIdempotent P * X * complementIdempotent P) * A₂ := by
          noncomm_ring

/-- Kernel-equals-odd characterization: `ker(E_P) = odd sector = {X | X = P₁(X)}`. -/
theorem peirceConditionalExpectation_ker_eq_odd (P : A) (X : A) :
    peirceConditionalExpectation P X = 0 ↔ X = peirceP1 P X := by
  unfold peirceConditionalExpectation
  have hRes := peirce_resolution P X
  constructor
  · intro hZero
    calc
      X = (peirceP2 P X + peirceP0 P X) + peirceP1 P X := by
            conv_lhs => rw [← hRes]
            abel
      _ = 0 + peirceP1 P X := by rw [hZero]
      _ = peirceP1 P X := zero_add _
  · intro hOdd
    calc
      peirceP2 P X + peirceP0 P X
          = (peirceP2 P X + peirceP1 P X + peirceP0 P X) - peirceP1 P X := by
            noncomm_ring
      _ = X - peirceP1 P X := by rw [hRes]
      _ = 0 := by rw [← hOdd, sub_self]

end PeirceSupergrading

/-! ### 3. Conditional Expectation Character Averages (`[Algebra ℝ A]`) -/

section ConditionalExpectation

variable {A : Type*} [Ring A] [Algebra ℝ A]

private theorem two_smul_inv_cancel (x : A) :
    (2 : ℝ)⁻¹ • (x + x) = x := by
  rw [← two_smul ℝ x, smul_smul]
  norm_num

/-- Character-average formula for the trivial `+1` character of the Cartan involution `Z/2`
group: `E_P(X) = (1/2) • (X + Ad_{Z_P}(X))`. -/
theorem peirceConditionalExpectation_eq_character_avg (P : A) (hP : P * P = P) (X : A) :
    peirceConditionalExpectation P X = (2 : ℝ)⁻¹ • (X + cartanAd P X) := by
  have hRes := peirce_resolution P X
  have hAd := cartanAd_eq_even_sub_odd P hP X
  have hSum : X + cartanAd P X =
      peirceConditionalExpectation P X + peirceConditionalExpectation P X := by
    unfold peirceConditionalExpectation
    calc
      X + cartanAd P X
          = (peirceP2 P X + peirceP1 P X + peirceP0 P X) +
              ((peirceP2 P X + peirceP0 P X) - peirceP1 P X) :=
            congrArg₂ (· + ·) hRes.symm hAd
      _ = (peirceP2 P X + peirceP0 P X) + (peirceP2 P X + peirceP0 P X) := by
            noncomm_ring
  rw [hSum, two_smul_inv_cancel]

/-- Character-average formula for the sign `-1` character: `P₁(X) = (1/2) • (X - Ad_{Z_P}(X))`. -/
theorem peirceP1_eq_sign_character_avg (P : A) (hP : P * P = P) (X : A) :
    peirceP1 P X = (2 : ℝ)⁻¹ • (X - cartanAd P X) := by
  have hRes := peirce_resolution P X
  have hAd := cartanAd_eq_even_sub_odd P hP X
  have hDiff : X - cartanAd P X = peirceP1 P X + peirceP1 P X := by
    calc
      X - cartanAd P X
          = (peirceP2 P X + peirceP1 P X + peirceP0 P X) -
              ((peirceP2 P X + peirceP0 P X) - peirceP1 P X) :=
            congrArg₂ (· - ·) hRes.symm hAd
      _ = peirceP1 P X + peirceP1 P X := by noncomm_ring
  rw [hDiff, two_smul_inv_cancel]

/-- Exact fixed-point characterization over `[Algebra ℝ A]`:
`X ∈ {P}' ↔ Ad_{Z_P}(X) = X`. -/
theorem mem_peirceCentralizer_iff_cartanAd_fixed (P : A) (hP : P * P = P) (X : A) :
    X ∈ peirceCentralizer P ↔ cartanAd P X = X := by
  rw [mem_peirceCentralizer_iff_ker_peirceP1 P hP]
  constructor
  · intro hKer
    have hAvg := peirceP1_eq_sign_character_avg P hP X
    rw [hKer] at hAvg
    have hMul := congr_arg (fun y : A => (2 : ℝ) • y) hAvg
    simp only [smul_zero, smul_smul] at hMul
    norm_num at hMul
    exact (sub_eq_zero.mp hMul.symm).symm
  · intro hFix
    rw [peirceP1_eq_sign_character_avg P hP X, hFix, sub_self, smul_zero]

end ConditionalExpectation

/-! ### 4. Concrete Noncommutative Matrix Witness (`Matrix (Fin 2) (Fin 2) ℝ`) -/

section ConcreteMatrixWitness

/-- Rank-1 diagonal projector `E₁₁ = !![1, 0; 0, 0]` in `Matrix (Fin 2) (Fin 2) ℝ`. -/
def matProj0 : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, 0; 0, 0]

theorem matProj0_idem : matProj0 * matProj0 = matProj0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matProj0, Matrix.mul_apply, Fin.sum_univ_two]

theorem cartanInvolution_matProj0 :
    cartanInvolution matProj0 = (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cartanInvolution, complementIdempotent, matProj0]

/-- In `Matrix (Fin 2) (Fin 2) ℝ`, the centralizer `{matProj0}'` consists precisely of the
diagonal matrices (`X 0 1 = 0 ∧ X 1 0 = 0`), splitting into `ℝ × ℝ`. -/
theorem mem_peirceCentralizer_matProj0_iff (X : Matrix (Fin 2) (Fin 2) ℝ) :
    X ∈ peirceCentralizer matProj0 ↔ X 0 1 = 0 ∧ X 1 0 = 0 := by
  rw [mem_peirceCentralizer]
  constructor
  · intro hComm
    have h01 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) hComm
    have h10 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 1 0) hComm
    simp [matProj0, Matrix.mul_apply, Fin.sum_univ_two] at h01 h10
    exact ⟨h01, h10.symm⟩
  · rintro ⟨h01, h10⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [matProj0, Matrix.mul_apply, Fin.sum_univ_two, h01, h10]

/-- Explicit upper-right elementary nilpotent matrix `E₀₁ = !![0, 1; 0, 0]` in `Matrix (Fin 2) (Fin 2) ℝ`. -/
def matE01 : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 1; 0, 0]

/-- Explicit non-zero odd off-diagonal matrix element in `ker(E_P) = range(P₁)`. -/
theorem peirceP1_matProj0_offdiag :
    peirceP1 matProj0 matE01 = matE01 ∧ matE01 ∉ peirceCentralizer matProj0 := by
  have hQ : complementIdempotent matProj0 = (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [complementIdempotent, matProj0]
  constructor
  · unfold peirceP1
    rw [hQ]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [matE01, matProj0]
  · rw [mem_peirceCentralizer_matProj0_iff]
    intro ⟨h01, _⟩
    norm_num [matE01] at h01

/-- Explicit non-commutativity witness for `matProj0` and `matE01` in `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem matProj0_E01_noncomm :
    matProj0 * matE01 ≠ matE01 * matProj0 :=
  peirceP1_matProj0_offdiag.2

end ConcreteMatrixWitness

end InfoGeometry.Algebraic.SouriauPeirce
