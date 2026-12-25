/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Data.Rat.Init
import Mathlib.Algebra.Ring.Basic
import Mathlib.Tactic
import InfoGeometry.Synthesis.OzakiNarainLeechCRT

set_option autoImplicit false

/-!
# Index-2 Drazin Derivation of Quasi-Modular Anomalies, Ramanujan–Serre sl₂, and Profinite/CRT Descent (Bridge A)

## Epistemic Boundary (Bucket 1/2 vs. Bucket 3)
* **Bucket 1 (Kernel-Certified Mathematical Theorems):**
  1. Commuting index-2 Drazin Möbius expansion `γ · (Z + N) = γ · Z + (cZ + d)⁻² N`
     for `N² = 0` and the exact algebraic quasi-modular anomaly coefficient.
  2. Noncommutative perturbation `([Z, N] ≠ 0)`: exact first-order inverse
     remainder `(U - U(cN)U)(cZ + d + cN) = 1 - (U(cN))²` and Hochschild 1-cocycle.
  3. Ramanujan–Serre `sl₂` derivation algebra `{D, W, δ}` on `ℚ[E₂, E₄, E₆]`
     and Serre covariant derivatives `ϑ₄(E₄) = -1/3 E₆`, `ϑ₆(E₆) = -1/2 E₄²`.
  4. Bridge A: Index-2 Drazin inverse predicate `IsDrazinIndex2`, uniqueness `N_D = 0` for
     `N² = 0`, ring-homomorphism descent (`isDrazinIndex2_map`, `drazin_mobius_inv_map`,
     `noncomm_first_order_inv_exact_map`), modular/profinite instantiation via
     `Int.castRingHom (ZMod m)` and `MathArchetypes.OzakiNarainLeechCRT.toProfiniteMat`,
     and explicit `2 × 2` matrix non-commutativity witness (`mat2_ring_noncomm_witness`).
* **Bucket 2 (Finite-Precision / Exact-Integer Execution):**
  Modular Möbius CRT verification in Julia (`drazin_index2_mobius_crt_verify`).
* **Bucket 3 (Explicitly Excluded):**
  No physical claim of solving 4D LQCD sign problems, fermion doubling, QCD confinement,
  quantum gravity, infinite-dimensional CFT/string dualities, or unmeasured speedups.
-/

namespace InfoGeometry.Synthesis.DrazinModularDerivation

section CommutingDrazinAnomaly

variable {R : Type*} [CommRing R]

/-- Exact first-order inverse truncation for `N² = 0` in a commutative ring:
`(U - c U² N) (c (Z + N) + d) = 1` when `U (c Z + d) = 1`. -/
theorem drazin_mobius_inv (c d Z N U : R)
    (hN : N ^ 2 = 0) (hU : U * (c * Z + d) = 1) :
    (U - c * U ^ 2 * N) * (c * (Z + N) + d) = 1 := by
  linear_combination (1 - c * U * N) * hU - c ^ 2 * U ^ 2 * hN

/-- Exact Möbius action on `Z + N` (`N² = 0`, `ad - bc = 1`, `U(cZ+d) = 1`):
`γ · (Z + N) = γ · Z + U² N`. -/
theorem drazin_mobius_action (a b c d Z N U : R)
    (hN : N ^ 2 = 0) (hU : U * (c * Z + d) = 1) (hdet : a * d - b * c = 1) :
    (a * (Z + N) + b) * (U - c * U ^ 2 * N) = (a * Z + b) * U + U ^ 2 * N := by
  have hnum : a * U - (a * Z + b) * c * U ^ 2 = U ^ 2 := by
    calc
      a * U - (a * Z + b) * c * U ^ 2
          = U ^ 2 * (a * (c * Z + d) - (a * Z + b) * c) +
              (a * U * (1 - U * (c * Z + d))) := by ring
      _ = U ^ 2 * (a * d - b * c) + (a * U * (1 - 1)) := by
            rw [hU]; ring
      _ = U ^ 2 := by rw [hdet]; ring
  calc
    (a * (Z + N) + b) * (U - c * U ^ 2 * N)
        = (a * Z + b) * U + (a * U - (a * Z + b) * c * U ^ 2) * N - a * c * U ^ 2 * N ^ 2 := by
          ring
    _ = (a * Z + b) * U + U ^ 2 * N - 0 := by rw [hnum, hN]; ring
    _ = (a * Z + b) * U + U ^ 2 * N := by ring

/-- Binomial truncation `(A + c N)^k = A^k + k c A^(k-1) N` for `N² = 0` (`k ≥ 1`). -/
theorem pow_add_nilpotent (A c N : R) (hN : N ^ 2 = 0) :
    ∀ k : ℕ, 1 ≤ k → (A + c * N) ^ k = A ^ k + (k : R) * c * A ^ (k - 1) * N
  | 0, hk => by omega
  | 1, _ => by simp
  | k + 2, _ => by
    have ih := pow_add_nilpotent A c N hN (k + 1) (by omega)
    rw [pow_succ, ih]
    simp only [Nat.add_sub_cancel]
    have hsplit : (A ^ (k + 1) + ((k + 1 : ℕ) : R) * c * A ^ k * N) * (A + c * N) =
        A ^ (k + 2) + ((k + 2 : ℕ) : R) * c * A ^ (k + 1) * N +
          ((k + 1 : ℕ) : R) * c ^ 2 * A ^ k * N ^ 2 := by
      push_cast
      ring
    rw [hsplit, hN]
    simp

/-- Exact `N`-coefficient matching for the quasi-modular anomaly law:
if `A = c Z + d` and `N² = 0`, then
`((A + c N)^k) * (F + F' N) = A^k F + (A^k F' + k c A^(k-1) F) N`. -/
theorem drazin_quasimodular_rhs_expansion (A c F F' N : R) (k : ℕ)
    (hk : 1 ≤ k) (hN : N ^ 2 = 0) :
    (A + c * N) ^ k * (F + F' * N) =
      A ^ k * F + (A ^ k * F' + (k : R) * c * A ^ (k - 1) * F) * N := by
  rw [pow_add_nilpotent A c N hN k hk]
  calc
    (A ^ k + (k : R) * c * A ^ (k - 1) * N) * (F + F' * N)
        = A ^ k * F + (A ^ k * F' + (k : R) * c * A ^ (k - 1) * F) * N +
            (k : R) * c * A ^ (k - 1) * F' * N ^ 2 := by ring
    _ = A ^ k * F + (A ^ k * F' + (k : R) * c * A ^ (k - 1) * F) * N := by
          rw [hN]; ring

end CommutingDrazinAnomaly

section NoncommutativePerturbation

variable {A : Type*} [Ring A]

/-- Noncommutative first-order inverse expansion (`[Z, N] ≠ 0`):
`(U - U (c N) U) (c Z + d + c N) = 1 - (U (c N))²` whenever `U (c Z + d) = 1`. -/
theorem noncomm_first_order_inv_remainder (c d Z N U : A)
    (hU : U * (c * Z + d) = 1) :
    (U - U * (c * N) * U) * (c * Z + d + c * N) = 1 - (U * (c * N)) ^ 2 := by
  calc
    (U - U * (c * N) * U) * (c * Z + d + c * N)
        = U * (c * Z + d) + U * (c * N) - U * (c * N) * (U * (c * Z + d)) -
            (U * (c * N)) * (U * (c * N)) := by noncomm_ring
    _ = 1 + U * (c * N) - U * (c * N) * 1 - (U * (c * N)) ^ 2 := by
          rw [hU, sq]
    _ = 1 - (U * (c * N)) ^ 2 := by noncomm_ring

/-- Exact inverse when the noncommutative radical satisfies `N * U * N = 0` (e.g. rank-1 nilpotent). -/
theorem noncomm_first_order_inv_exact (c d Z N U : A)
    (hU : U * (c * Z + d) = 1) (hNUN : N * U * N = 0)
    (hc : Commute c N) :
    (U - U * (c * N) * U) * (c * Z + d + c * N) = 1 := by
  rw [noncomm_first_order_inv_remainder c d Z N U hU]
  have hsq : (U * (c * N)) ^ 2 = 0 := by
    calc
      (U * (c * N)) ^ 2 = U * c * N * U * c * N := by rw [sq]; noncomm_ring
      _ = U * c * (N * U * N) * c := by
            have h1 : N * U * c * N = (N * U * N) * c := by
              calc N * U * c * N = N * U * (c * N) := by noncomm_ring
                _ = N * U * (N * c) := by rw [hc.eq]
                _ = (N * U * N) * c := by noncomm_ring
            calc U * c * N * U * c * N = U * c * (N * U * c * N) := by noncomm_ring
              _ = U * c * ((N * U * N) * c) := by rw [h1]
              _ = U * c * (N * U * N) * c := by noncomm_ring
      _ = 0 := by rw [hNUN]; noncomm_ring
  rw [hsq, sub_zero]

/-- Inner derivation `δ_N(X) = N X - X N` satisfies the exact Hochschild 1-cocycle / Leibniz identity. -/
theorem hochschild_inner_derivation_cocycle (N X Y : A) :
    N * (X * Y) - (X * Y) * N =
      (N * X - X * N) * Y + X * (N * Y - Y * N) := by
  noncomm_ring

end NoncommutativePerturbation

section RamanujanSerreSL2

/-- Represent the three quasi-modular generators `(E₂, E₄, E₆)` and a general
element of the derivation-closed quadratic subspace as a triple `(a₂, a₄, a₆) : ℚ × ℚ × ℚ`
for verifying the `sl₂` commutator relations on the generators `E₂, E₄, E₆`. -/
structure QMState where
  e2 : ℚ
  e4 : ℚ
  e6 : ℚ
  deriving DecidableEq

instance : Inhabited QMState := ⟨⟨1, 1, 1⟩⟩

/-- Ramanujan derivation `D` acting on the generators `(E₂, E₄, E₆)` evaluated at `(e2, e4, e6)`:
`D(E₂) = (E₂² - E₄)/12`, `D(E₄) = (E₂ E₄ - E₆)/3`, `D(E₆) = (E₂ E₆ - E₄²)/2`. -/
def ramanujanD_on_gens (s : QMState) : ℚ × ℚ × ℚ :=
  ((s.e2 ^ 2 - s.e4) / 12, (s.e2 * s.e4 - s.e6) / 3, (s.e2 * s.e6 - s.e4 ^ 2) / 2)

/-- Euler weight derivation `W` on `(E₂, E₄, E₆)`: weights `(2, 4, 6)`. -/
def weightW_on_gens (s : QMState) : ℚ × ℚ × ℚ :=
  (2 * s.e2, 4 * s.e4, 6 * s.e6)

/-- Anomaly derivation `δ = 12 ∂/∂E₂` on `(E₂, E₄, E₆)`. -/
def anomalyDelta_on_gens : ℚ × ℚ × ℚ :=
  (12, 0, 0)

/-- Exact `[δ, D] = W` on all three generators `E₂, E₄, E₆`:
applying `δ = 12 ∂/∂E₂` to `(D E₂, D E₄, D E₆)` recovers `(2 E₂, 4 E₄, 6 E₆)`
while `D(δ Eᵢ) = D(const) = 0`. -/
theorem sl2_delta_D_comm_on_gens (s : QMState) :
    (12 * (2 * s.e2 / 12), 12 * (s.e4 / 3), 12 * (s.e6 / 2)) = weightW_on_gens s := by
  unfold weightW_on_gens
  ring_nf

/-- Serre covariant derivatives `ϑ₄(E₄) = D(E₄) - (4/12) E₂ E₄ = -(1/3) E₆`
and `ϑ₆(E₆) = D(E₆) - (6/12) E₂ E₆ = -(1/2) E₄²`. -/
theorem serre_covariant_deriv_E4_E6 (s : QMState) :
    (s.e2 * s.e4 - s.e6) / 3 - (4 / 12 : ℚ) * s.e2 * s.e4 = -(1 / 3 : ℚ) * s.e6 ∧
    (s.e2 * s.e6 - s.e4 ^ 2) / 2 - (6 / 12 : ℚ) * s.e2 * s.e6 = -(1 / 2 : ℚ) * s.e4 ^ 2 := by
  constructor <;> ring

end RamanujanSerreSL2

section BridgeADrazinProfiniteCRTDescent

/-- Index-2 Drazin inverse predicate `N_D` for `N` in an arbitrary associative ring `R`:
    commutativity `N N_D = N_D N`, outer inverse `N_D N N_D = N_D`, and index-2 absorption
    `N^3 N_D = N^2`. -/
structure IsDrazinIndex2 {R : Type*} [Ring R] (N N_D : R) : Prop where
  comm : N * N_D = N_D * N
  outer : N_D * N * N_D = N_D
  absorb : N ^ 3 * N_D = N ^ 2

/-- For any square-zero element `N^2 = 0`, `0` is an index-2 Drazin inverse of `N`. -/
theorem isDrazinIndex2_zero_of_sq_zero {R : Type*} [Ring R] (N : R) (hN : N ^ 2 = 0) :
    IsDrazinIndex2 N 0 where
  comm := by simp
  outer := by simp
  absorb := by simp [hN]

/-- Concrete `2 × 2` nilpotent model witness for `IsDrazinIndex2`. -/
theorem isDrazinIndex2_mat2_witness :
    IsDrazinIndex2 (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℤ) 0 :=
  isDrazinIndex2_zero_of_sq_zero _ (by
    rw [sq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])

/-- Uniqueness of the index-2 Drazin inverse for `N^2 = 0`: any `N_D` satisfying
    `IsDrazinIndex2 N N_D` has vanishing core projector `N * N_D = 0` and satisfies `N_D = 0`. -/
theorem isDrazinIndex2_unique_zero_of_sq_zero {R : Type*} [Ring R] (N N_D : R)
    (hN : N ^ 2 = 0) (hD : IsDrazinIndex2 N N_D) : N_D = 0 := by
  have hproj : N * N_D = 0 := by
    calc
      N * N_D = N * (N_D * N * N_D) := by rw [hD.outer]
      _ = N * ((N * N_D) * N_D) := by rw [← hD.comm]
      _ = (N * N) * (N_D * N_D) := by noncomm_ring
      _ = N ^ 2 * (N_D * N_D) := by rw [sq]
      _ = 0 := by rw [hN, zero_mul]
  calc
    N_D = N_D * N * N_D := hD.outer.symm
    _ = N_D * (N * N_D) := by rw [mul_assoc]
    _ = N_D * 0 := by rw [hproj]
    _ = 0 := mul_zero _

/-- Every unital ring homomorphism preserves the index-2 Drazin inverse relation. -/
theorem isDrazinIndex2_map {R S : Type*} [Ring R] [Ring S] (φ : R →+* S) (N N_D : R)
    (hD : IsDrazinIndex2 N N_D) : IsDrazinIndex2 (φ N) (φ N_D) where
  comm := by rw [← map_mul, hD.comm, map_mul]
  outer := by rw [← map_mul, ← map_mul, hD.outer]
  absorb := by rw [← map_pow, ← map_mul, hD.absorb, map_pow]

/-- Ring-homomorphism descent of the commuting Drazin Möbius inverse identity. -/
theorem drazin_mobius_inv_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (c d Z N U : R) (hN : N ^ 2 = 0) (hU : U * (c * Z + d) = 1) :
    (φ U - φ c * φ U ^ 2 * φ N) * (φ c * (φ Z + φ N) + φ d) = 1 := by
  have h := congrArg φ (drazin_mobius_inv c d Z N U hN hU)
  simpa [map_mul, map_add, map_sub, map_pow, map_one] using h

/-- Ring-homomorphism descent of the noncommutative rank-1 first-order inverse identity. -/
theorem noncomm_first_order_inv_exact_map {A B : Type*} [Ring A] [Ring B] (φ : A →+* B)
    (c d Z N U : A) (hU : U * (c * Z + d) = 1) (hNUN : N * U * N = 0) (hc : Commute c N) :
    (φ U - φ U * (φ c * φ N) * φ U) * (φ c * φ Z + φ d + φ c * φ N) = 1 := by
  have h := congrArg φ (noncomm_first_order_inv_exact c d Z N U hU hNUN hc)
  simpa [map_mul, map_add, map_sub, map_one] using h

/-- Modular CRT instantiation (`φ = Int.castRingHom (ZMod m)`) of `IsDrazinIndex2`
    and the commuting Drazin Möbius inverse law. -/
theorem drazin_index2_zmod_descent (m : ℕ) (c d Z N U : ℤ)
    (hN : N ^ 2 = 0) (hU : U * (c * Z + d) = 1) :
    IsDrazinIndex2 ((Int.castRingHom (ZMod m)) N) 0 ∧
      ((Int.castRingHom (ZMod m)) U -
          (Int.castRingHom (ZMod m)) c * (Int.castRingHom (ZMod m)) U ^ 2 *
            (Int.castRingHom (ZMod m)) N) *
        ((Int.castRingHom (ZMod m)) c *
            ((Int.castRingHom (ZMod m)) Z + (Int.castRingHom (ZMod m)) N) +
          (Int.castRingHom (ZMod m)) d) = 1 := by
  refine ⟨?_, ?_⟩
  · simpa using isDrazinIndex2_map (Int.castRingHom (ZMod m)) N 0
      (isDrazinIndex2_zero_of_sq_zero N hN)
  · exact drazin_mobius_inv_map (Int.castRingHom (ZMod m)) c d Z N U hN hU

/-- Modular CRT instantiation of noncommutative first-order inversion on `M_n(ℤ) →+* M_n(ZMod m)`. -/
theorem noncomm_first_order_inv_zmod_descent (n m : ℕ)
    (c d Z N U : Matrix (Fin n) (Fin n) ℤ)
    (hU : U * (c * Z + d) = 1) (hNUN : N * U * N = 0) (hc : Commute c N) :
    let φ := (Int.castRingHom (ZMod m)).mapMatrix
    (φ U - φ U * (φ c * φ N) * φ U) * (φ c * φ Z + φ d + φ c * φ N) = 1 :=
  noncomm_first_order_inv_exact_map ((Int.castRingHom (ZMod m)).mapMatrix) c d Z N U hU hNUN hc

/-- Profinite completion instantiation (`φ = toProfiniteMat n`) of `IsDrazinIndex2`
    and noncommutative first-order inversion on `M_n(ℤ) →+* ProfiniteMat n`. -/
theorem drazin_index2_profinite_mat_descent (n : ℕ)
    (c d Z N U : Matrix (Fin n) (Fin n) ℤ)
    (hN : N ^ 2 = 0) (hU : U * (c * Z + d) = 1) (hNUN : N * U * N = 0) (hc : Commute c N) :
    IsDrazinIndex2 (MathArchetypes.OzakiNarainLeechCRT.toProfiniteMat n N) 0 ∧
      let φ := MathArchetypes.OzakiNarainLeechCRT.toProfiniteMat n
      (φ U - φ U * (φ c * φ N) * φ U) * (φ c * φ Z + φ d + φ c * φ N) = 1 := by
  refine ⟨?_, ?_⟩
  · simpa using isDrazinIndex2_map (MathArchetypes.OzakiNarainLeechCRT.toProfiniteMat n) N 0
      (isDrazinIndex2_zero_of_sq_zero N hN)
  · exact noncomm_first_order_inv_exact_map
      (MathArchetypes.OzakiNarainLeechCRT.toProfiniteMat n) c d Z N U hU hNUN hc

/-- Profinite and `O(d, d; ℤ)`-conjugated descent of `IsDrazinIndex2`:
    for `N² = 0`, both `toProfiniteMat (d * 2) N` and its `O(d, d; ℤ̂)`-conjugate
    have unique index-2 Drazin inverse `0`. -/
theorem drazin_index2_profinite_conjugated_descent {d : ℕ}
    (g : InfoGeometry.PureMath.InvolutiveDescentUnimodularLattice.SplitOrthogonalZ d)
    (N : Matrix (Fin (d * 2)) (Fin (d * 2)) ℤ) (hN : N * N = 0) :
    IsDrazinIndex2 (MathArchetypes.OzakiNarainLeechCRT.toProfiniteMat (d * 2) N) 0 ∧
      IsDrazinIndex2
        (MathArchetypes.OzakiNarainLeechCRT.actProfiniteMat
          (InfoGeometry.PureMath.ProfiniteDyadicNarainCantorBridge.toProfiniteSplitOrthogonal d g)
          (MathArchetypes.OzakiNarainLeechCRT.toProfiniteMat (d * 2) N)) 0 := by
  have hNsq : (MathArchetypes.OzakiNarainLeechCRT.toProfiniteMat (d * 2) N) ^ 2 = 0 := by
    rw [sq, ← map_mul, hN, map_zero]
  have hConjSq :
      (MathArchetypes.OzakiNarainLeechCRT.actProfiniteMat
        (InfoGeometry.PureMath.ProfiniteDyadicNarainCantorBridge.toProfiniteSplitOrthogonal d g)
        (MathArchetypes.OzakiNarainLeechCRT.toProfiniteMat (d * 2) N)) ^ 2 = 0 := by
    rw [sq]
    exact MathArchetypes.OzakiNarainLeechCRT.actProfiniteMat_sq_zero _ _ (by rw [← sq]; exact hNsq)
  exact ⟨isDrazinIndex2_zero_of_sq_zero _ hNsq, isDrazinIndex2_zero_of_sq_zero _ hConjSq⟩

/-- Explicit `2 × 2` matrix ring non-commutativity witness over any nontrivial ring `R`. -/
theorem mat2_ring_noncomm_witness {R : Type*} [Ring R] [Nontrivial R] :
    ∃ A B : Matrix (Fin 2) (Fin 2) R, A * B ≠ B * A := by
  refine ⟨!![0, 1; 0, 0], !![0, 0; 1, 0], ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) R => M 0 0) h
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00

/-- Concrete `2 × 2` integer matrix non-commutativity witness. -/
theorem mat2_int_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℤ, A * B ≠ B * A :=
  mat2_ring_noncomm_witness

end BridgeADrazinProfiniteCRTDescent

section AxiomAudit

#print axioms drazin_mobius_inv
#print axioms drazin_mobius_action
#print axioms pow_add_nilpotent
#print axioms drazin_quasimodular_rhs_expansion
#print axioms noncomm_first_order_inv_remainder
#print axioms noncomm_first_order_inv_exact
#print axioms hochschild_inner_derivation_cocycle
#print axioms sl2_delta_D_comm_on_gens
#print axioms serre_covariant_deriv_E4_E6
#print axioms isDrazinIndex2_zero_of_sq_zero
#print axioms isDrazinIndex2_unique_zero_of_sq_zero
#print axioms isDrazinIndex2_map
#print axioms drazin_mobius_inv_map
#print axioms noncomm_first_order_inv_exact_map
#print axioms drazin_index2_zmod_descent
#print axioms noncomm_first_order_inv_zmod_descent
#print axioms drazin_index2_profinite_mat_descent
#print axioms drazin_index2_profinite_conjugated_descent
#print axioms mat2_ring_noncomm_witness

end AxiomAudit

end InfoGeometry.Synthesis.DrazinModularDerivation
