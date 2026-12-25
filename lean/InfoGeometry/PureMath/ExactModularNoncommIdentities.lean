/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.OzakiIICRTExactness
import InfoGeometry.Singular.OzakiCrtDotProductExact
import InfoGeometry.Canonical.OzakiIIFP4FP6FP8CRTEmulation
import InfoGeometry.Algebra.ZModMatrixCRT
import InfoGeometry.Algebra.NoncommutativeCRT
import InfoGeometry.Nuclear.ATDHFAdiabaticNeumannBridge
import InfoGeometry.OperatorAlgebra.NewtonSchulzClineDrazinBridge
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing

/-!
# Exact Modular / Radix Arithmetic and Finite Noncommutative Matrix-Polynomial Identities

Pure-mathematics formalization for Archetype 8, reusing and extending:
* `InfoGeometry.Canonical.OzakiIICRTExactness` (`garnerReconstruct`, `symmetricCenter`,
  `ozaki_ii_crt_exact_recovery`, `ozaki_ii_garner_exact_recovery`),
* `InfoGeometry.Singular.OzakiCrtDotProductExact` (`ozaki_crt_dot_product_exact`,
  `ozaki_ii_dot_product_garner_exact`),
* `InfoGeometry.Canonical.OzakiIIFP4FP6FP8CRTEmulation` (`dyadic_ozaki_ii_exact_real_dot_product`,
  `ozaki_ii_matrix_gemm_exact_recovery`),
* `InfoGeometry.Algebra.ZModMatrixCRT` (`zmodMatrixCRT`, `zmodMatrixPiCRT`),
* `InfoGeometry.Algebra.NoncommutativeCRT` (`quotientEquiv`, `finiteQuotientEquiv`),
* `InfoGeometry.Nuclear.ATDHFAdiabaticNeumannBridge` (`finiteNeumannInverse`,
  `finiteNeumannInverse_residual`, `newtonSchulz_fixed_of_outer_inverse`,
  `projectedNewtonSchulz`, `projectedNewtonSchulz_residual`,
  `no_left_inverse_of_nonzero_kernel`, `no_right_inverse_of_nonzero_kernel`),
* `InfoGeometry.OperatorAlgebra.NewtonSchulzClineDrazinBridge` (`nsStep`, `nsIter`,
  `nsStep_residual_sq`, `nsIter_residual_pow`).

Main results:
1. **Rectangular & square CRT matrix GEMM equivalence** `zmodRectMatrixPiEquiv`:
   `Matrix (Fin p) (Fin q) (ZMod (∏ i, m i)) ≃+ (∀ i, Matrix (Fin p) (Fin q) (ZMod (m i)))`
   preserving matrix multiplication across channels and recovering exact integer GEMM
   entries via `symmetricCenter` whenever `2 * |(A * B) j l| < ∏ i, m i`, plus
   channelwise preservation of noncommutative matrix polynomials under `zmodMatrixPiCRT`.
2. **Hyperpower–Neumann unification** in any `[Ring R]`:
   `finite_neumann_inverse_two_eq_ns_step` (`G₂ = nsStep`), `hyperpower_iter_two_eq_ns_iter`,
   and the general factorization `finiteNeumannInverse A X₀ (p ^ m) = hyperpowerIter p A X₀ m`
   for all `p, m : ℕ`, together with iterated projected Newton–Schulz residual decay and
   finite-dimensional kernel obstructions.
3. **Explicit T16 non-commutativity witnesses** for `Matrix (Fin 2) (Fin 2) ℤ`,
   `Matrix (Fin 2) (Fin 2) (ZMod 2)`, and `Matrix (Fin 2) (Fin 2) (ZMod m)`.
-/

set_option autoImplicit false

namespace InfoGeometry.PureMath.ExactModularNoncommIdentities

open scoped BigOperators Function
open InfoGeometry.Canonical.OzakiIICRTExactness
open InfoGeometry.Singular.OzakiCrtDotProductExact
open InfoGeometry.Canonical.OzakiIIFP4FP6FP8CRTEmulation
open InfoGeometry.Algebra.ZModMatrixCRT
open InfoGeometry.Nuclear.ATDHFAdiabaticNeumannBridge
open InfoGeometry.OperatorAlgebra.NewtonSchulzClineDrazinBridge

section ModularMatrixCRT

/-- Additive CRT equivalence for rectangular `p × q` matrices over `ZMod (∏ i, m i)`. -/
noncomputable def zmodRectMatrixPiEquiv {p q : ℕ} {ι : Type*} [Fintype ι]
    (m : ι → ℕ) (hm : Pairwise (Nat.Coprime on m)) :
    Matrix (Fin p) (Fin q) (ZMod (∏ i, m i)) ≃+
      (∀ i, Matrix (Fin p) (Fin q) (ZMod (m i))) where
  toFun A i := A.map (fun x => ZMod.prodEquivPi m hm x i)
  invFun F := Matrix.of fun r c => (ZMod.prodEquivPi m hm).symm (fun i => F i r c)
  left_inv A := by
    ext r c
    change (ZMod.prodEquivPi m hm).symm
      (fun i => ZMod.prodEquivPi m hm (A r c) i) = A r c
    exact (ZMod.prodEquivPi m hm).symm_apply_apply (A r c)
  right_inv F := by
    funext i
    ext r c
    change ZMod.prodEquivPi m hm
      ((ZMod.prodEquivPi m hm).symm (fun j => F j r c)) i = F i r c
    exact congrFun ((ZMod.prodEquivPi m hm).apply_symm_apply (fun j => F j r c)) i
  map_add' A B := by
    funext i
    ext r c
    simp only [Matrix.add_apply, Matrix.map_apply, map_add, Pi.add_apply]

/-- CRT channel projection preserves rectangular matrix multiplication:
`(A * B) mod m_i = (A mod m_i) * (B mod m_i)`. -/
theorem zmod_rect_matrix_pi_equiv_mul {p k q : ℕ} {ι : Type*} [Fintype ι]
    (m : ι → ℕ) (hm : Pairwise (Nat.Coprime on m))
    (A : Matrix (Fin p) (Fin k) (ZMod (∏ i, m i)))
    (B : Matrix (Fin k) (Fin q) (ZMod (∏ i, m i))) (i : ι) :
    zmodRectMatrixPiEquiv m hm (A * B) i =
      zmodRectMatrixPiEquiv m hm A i * zmodRectMatrixPiEquiv m hm B i := by
  ext r c
  let φ : ZMod (∏ i, m i) →+* ZMod (m i) :=
    (Pi.evalRingHom (fun j => ZMod (m j)) i).comp (ZMod.prodEquivPi m hm).toRingHom
  change φ ((A * B) r c) =
    ∑ t : Fin k, φ (A r t) * φ (B t c)
  rw [Matrix.mul_apply, map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [map_mul]

/-- Exact integer rectangular GEMM recovery via `ZMod.prodEquivPi` and `symmetricCenter`:
if `2 * |(A * B) j l| < ∏ i, m i`, reconstructing from the per-modulus products
`((A mod m_i) * (B mod m_i))` via `(zmodRectMatrixPiEquiv m hm).symm` and applying
`symmetricCenter` recovers `(A * B) j l` identically over `ℤ`. -/
theorem zmod_pi_crt_exact_centered_gemm {p k q : ℕ} {ι : Type*} [Fintype ι]
    (m : ι → ℕ) (hmpos : ∀ i, 0 < m i) (hm : Pairwise (Nat.Coprime on m))
    (A : Matrix (Fin p) (Fin k) ℤ) (B : Matrix (Fin k) (Fin q) ℤ)
    (j : Fin p) (l : Fin q)
    (hbound : 2 * |(A * B) j l| < ((∏ i, m i : ℕ) : ℤ)) :
    let M : ℕ := ∏ i, m i
    let channels : ∀ i, Matrix (Fin p) (Fin q) (ZMod (m i)) := fun i =>
      A.map (Int.cast : ℤ → ZMod (m i)) * B.map (Int.cast : ℤ → ZMod (m i))
    symmetricCenter M ((((zmodRectMatrixPiEquiv m hm).symm channels j l).val : ℕ) : ℤ) =
      (A * B) j l := by
  intro M channels
  let A_Z : Matrix (Fin p) (Fin k) (ZMod M) := A.map (Int.cast : ℤ → ZMod M)
  let B_Z : Matrix (Fin k) (Fin q) (ZMod M) := B.map (Int.cast : ℤ → ZMod M)
  have hchan : channels = zmodRectMatrixPiEquiv m hm (A_Z * B_Z) := by
    funext i
    rw [zmod_rect_matrix_pi_equiv_mul m hm A_Z B_Z i]
    let φ : ZMod M →+* ZMod (m i) :=
      (Pi.evalRingHom (fun t => ZMod (m t)) i).comp (ZMod.prodEquivPi m hm).toRingHom
    have hcast : ∀ z : ℤ, φ (z : ZMod M) = (z : ZMod (m i)) := fun z =>
      map_intCast φ z
    have hL : A.map (Int.cast : ℤ → ZMod (m i)) = zmodRectMatrixPiEquiv m hm A_Z i := by
      ext r c
      exact (hcast (A r c)).symm
    have hR : B.map (Int.cast : ℤ → ZMod (m i)) = zmodRectMatrixPiEquiv m hm B_Z i := by
      ext r c
      exact (hcast (B r c)).symm
    dsimp [channels]
    rw [hL, hR]
  have hsymm_eq : (zmodRectMatrixPiEquiv m hm).symm channels = A_Z * B_Z := by
    rw [hchan]
    exact (zmodRectMatrixPiEquiv m hm).left_inv (A_Z * B_Z)
  have hentry : (zmodRectMatrixPiEquiv m hm).symm channels j l = (((A * B) j l : ℤ) : ZMod M) := by
    rw [hsymm_eq]
    change ∑ t : Fin k, (A j t : ZMod M) * (B t l : ZMod M) = (((∑ t : Fin k, A j t * B t l : ℤ) : ZMod M))
    push_cast
    rfl
  have hMpos : 0 < M := Finset.prod_pos fun i _ => hmpos i
  have : NeZero M := ⟨Nat.ne_of_gt hMpos⟩
  have hMposZ : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hMpos
  have hval_lt : (((zmodRectMatrixPiEquiv m hm).symm channels j l).val : ℤ) < (M : ℤ) := by
    exact_mod_cast ZMod.val_lt ((zmodRectMatrixPiEquiv m hm).symm channels j l)
  have hval_nonneg : 0 ≤ (((zmodRectMatrixPiEquiv m hm).symm channels j l).val : ℤ) := by positivity
  have hrange := symmetricCenter_range hval_nonneg hval_lt
  have hmod_val :
      ((((zmodRectMatrixPiEquiv m hm).symm channels j l).val : ℕ) : ℤ) ≡ (A * B) j l [ZMOD (M : ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, ZMod.natCast_zmod_val, hentry]
  have hcongr := (symmetricCenter_modEq M _).trans hmod_val
  exact ozaki_ii_crt_exact_recovery ((A * B) j l)
    (symmetricCenter M (((zmodRectMatrixPiEquiv m hm).symm channels j l).val : ℤ))
    (M : ℤ) hMposZ hbound hrange hcongr

/-- Combined dyadic-to-CRT recovery bridge: lifts `dyadic_ozaki_ii_exact_real_dot_product`
across any list `ms` whose elements are positive and pairwise coprime, connecting directly
with `zmodRectMatrixPiEquiv` channelwise modular arithmetic. -/
theorem dyadic_dot_product_crt_channel_exact {K : ℕ}
    (ms : List ℕ) (hpos : ∀ m ∈ ms, 0 < m) (hpair : ms.Pairwise Nat.Coprime)
    (a b : Fin K → ℤ × ℤ) (E_a E_b : ℤ)
    (ha : ∀ i, E_a ≤ (a i).2) (hb : ∀ i, E_b ≤ (b i).2)
    (hbound :
      2 * |∑ i : Fin K, DyadicFP.shiftedMant (a i) E_a *
        DyadicFP.shiftedMant (b i) E_b| < (ms.prod : ℤ)) :
    (2 : ℝ) ^ (E_a + E_b) *
        ((symmetricCenter ms.prod
          (garnerReconstruct ms
            (ms.map fun (m : ℕ) =>
              (∑ i : Fin K,
                (DyadicFP.shiftedMant (a i) E_a % (m : ℤ)) *
                  (DyadicFP.shiftedMant (b i) E_b % (m : ℤ))) % (m : ℤ))) : ℤ) : ℝ) =
      ∑ i : Fin K, DyadicFP.toReal (a i) * DyadicFP.toReal (b i) := by
  refine dyadic_ozaki_ii_exact_real_dot_product ms hpos hpair a b E_a E_b ha hb
    (fun m i => DyadicFP.shiftedMant (a i) E_a % (m : ℤ))
    (fun m i => DyadicFP.shiftedMant (b i) E_b % (m : ℤ)) ?_ ?_ hbound
  · intro m _ i; exact Int.mod_modEq _ _
  · intro m _ i; exact Int.mod_modEq _ _

end ModularMatrixCRT

section NoncommutativePolynomialUnification

variable {R : Type*} [Ring R]

/-- Hyperpower iteration of order `p` starting at `X₀`:
`hyperpowerIter p A X₀ 0 = X₀`, `hyperpowerIter p A X₀ (m + 1) = finiteNeumannInverse A (hyperpowerIter p A X₀ m) p`. -/
def hyperpowerIter (p : ℕ) (A X₀ : R) : ℕ → R
  | 0 => X₀
  | m + 1 => finiteNeumannInverse A (hyperpowerIter p A X₀ m) p

/-- Iterated projected Newton–Schulz step onto idempotent `P`. -/
def projectedNsIter (A X₀ P : R) : ℕ → R
  | 0 => X₀
  | m + 1 => projectedNewtonSchulz A (projectedNsIter A X₀ P m) P

/-- Order-2 finite Neumann inverse equals one Newton–Schulz step (`G₂(A, X) = nsStep A X`). -/
theorem finite_neumann_inverse_two_eq_ns_step (A X : R) :
    finiteNeumannInverse A X 2 = nsStep A X := by
  unfold finiteNeumannInverse nsStep
  rw [geometricPolynomial, geometricPolynomial, geometricPolynomial,
    zero_add, pow_zero, pow_one, ← one_add_one_eq_two]
  noncomm_ring

/-- Order-2 hyperpower iteration coincides with `nsIter` for every iteration depth `m`. -/
theorem hyperpower_iter_two_eq_ns_iter (A X₀ : R) :
    ∀ m : ℕ, hyperpowerIter 2 A X₀ m = nsIter A X₀ m
  | 0 => rfl
  | m + 1 => by
      rw [hyperpowerIter, nsIter, finite_neumann_inverse_two_eq_ns_step,
        hyperpower_iter_two_eq_ns_iter A X₀ m]

private lemma geometric_polynomial_shift_add (r : R) (k a : ℕ) :
    geometricPolynomial r k + geometricPolynomial r a * r ^ k =
      geometricPolynomial r (k + a) := by
  induction a with
  | zero => simp [geometricPolynomial]
  | succ a ih =>
      rw [geometricPolynomial, add_mul, ← add_assoc, ih, ← pow_add,
        show k + (a + 1) = (k + a) + 1 by omega, geometricPolynomial, Nat.add_comm a k]

/-- Multiplicative splitting of finite geometric polynomials:
`(∑_{i < a} r^i) * (∑_{j < b} (r^a)^j) = ∑_{k < a * b} r^k`. -/
theorem geometric_polynomial_mul_pow (r : R) (a b : ℕ) :
    geometricPolynomial r a * geometricPolynomial (r ^ a) b =
      geometricPolynomial r (a * b) := by
  induction b with
  | zero => simp [geometricPolynomial]
  | succ b ih =>
      rw [geometricPolynomial, mul_add, ih, ← pow_mul, geometric_polynomial_shift_add,
        Nat.mul_succ]

/-- **Hyperpower–Neumann Factorization Theorem**:
for all `p, m : ℕ`, `m` steps of `p`-th order hyperpower iteration equal the `(p ^ m)`-term
finite Neumann inverse polynomial `finiteNeumannInverse A X₀ (p ^ m)`. -/
theorem finite_neumann_inverse_pow_eq_hyperpower_iter (p : ℕ) (A X₀ : R) :
    ∀ m : ℕ, finiteNeumannInverse A X₀ (p ^ m) = hyperpowerIter p A X₀ m
  | 0 => by
      simp [pow_zero, hyperpowerIter, finiteNeumannInverse, geometricPolynomial]
  | m + 1 => by
      have ih := finite_neumann_inverse_pow_eq_hyperpower_iter p A X₀ m
      have hres : 1 - A * finiteNeumannInverse A X₀ (p ^ m) = (1 - A * X₀) ^ (p ^ m) :=
        finiteNeumannInverse_residual A X₀ (p ^ m)
      rw [hyperpowerIter, ← ih]
      change X₀ * geometricPolynomial (1 - A * X₀) (p ^ (m + 1)) =
        finiteNeumannInverse A X₀ (p ^ m) *
          geometricPolynomial (1 - A * finiteNeumannInverse A X₀ (p ^ m)) p
      rw [hres]
      unfold finiteNeumannInverse
      rw [mul_assoc, geometric_polynomial_mul_pow, ← pow_succ]

/-- Residual decay of `p`-th order hyperpower iteration:
`1 - A * hyperpowerIter p A X₀ m = (1 - A * X₀) ^ (p ^ m)`. -/
theorem hyperpower_iter_residual (p : ℕ) (A X₀ : R) (m : ℕ) :
    1 - A * hyperpowerIter p A X₀ m = (1 - A * X₀) ^ (p ^ m) := by
  rw [← finite_neumann_inverse_pow_eq_hyperpower_iter]
  exact finiteNeumannInverse_residual A X₀ (p ^ m)

/-- Iterated projected Newton–Schulz preserves two-sided support by `P` and decays
the projected residual quadratically: `P - A * X_m = (P - A * X₀) ^ (2 ^ m)`. -/
theorem projected_ns_iter_residual (A X₀ P : R)
    (hP : P * P = P) (hleft : P * (A * X₀) = A * X₀) (hright : (A * X₀) * P = A * X₀) :
    ∀ m : ℕ,
      P * (A * projectedNsIter A X₀ P m) = A * projectedNsIter A X₀ P m ∧
      (A * projectedNsIter A X₀ P m) * P = A * projectedNsIter A X₀ P m ∧
      P - A * projectedNsIter A X₀ P m = (P - A * X₀) ^ (2 ^ m)
  | 0 => by exact ⟨hleft, hright, by simp [projectedNsIter]⟩
  | m + 1 => by
      obtain ⟨hL_m, hR_m, hRes_m⟩ := projected_ns_iter_residual A X₀ P hP hleft hright m
      set Xm := projectedNsIter A X₀ P m
      have hres_step :
          P - A * projectedNewtonSchulz A Xm P = (P - A * Xm) ^ 2 :=
        projectedNewtonSchulz_residual A Xm P hP hL_m hR_m
      have hAX_next : A * projectedNewtonSchulz A Xm P =
          2 * (A * Xm) * P - (A * Xm) * (A * Xm) := by
        unfold projectedNewtonSchulz
        rw [← one_add_one_eq_two]
        noncomm_ring
      have hL_next : P * (A * projectedNewtonSchulz A Xm P) =
          A * projectedNewtonSchulz A Xm P := by
        rw [hAX_next, mul_sub, ← mul_assoc P (2 * (A * Xm)) P,
          show P * (2 * (A * Xm)) = 2 * (P * (A * Xm)) by
            rw [← one_add_one_eq_two]; noncomm_ring,
          hL_m, ← mul_assoc P (A * Xm) (A * Xm), hL_m]
      have hR_next : (A * projectedNewtonSchulz A Xm P) * P =
          A * projectedNewtonSchulz A Xm P := by
        rw [hAX_next, sub_mul, mul_assoc (2 * (A * Xm)) P P, hP, mul_assoc (A * Xm) (A * Xm) P, hR_m]
      refine ⟨hL_next, hR_next, ?_⟩
      change P - A * projectedNewtonSchulz A Xm P = (P - A * X₀) ^ (2 ^ (m + 1))
      rw [hres_step, hRes_m, ← pow_mul, Nat.pow_succ]

/-- Unified noncommutative residual & outer-inverse package combining `finiteNeumannInverse`,
`nsStep`, `newtonSchulz_fixed_of_outer_inverse`, `projectedNewtonSchulz`, and `hyperpowerIter`. -/
theorem unified_noncomm_polynomial_identities (A X P : R) (p m : ℕ)
    (hP : P * P = P) (hleft : P * (A * X) = A * X) (hright : (A * X) * P = A * X) :
    (1 - A * finiteNeumannInverse A X (p ^ m) = (1 - A * X) ^ (p ^ m)) ∧
    (finiteNeumannInverse A X 2 = nsStep A X) ∧
    (finiteNeumannInverse A X (p ^ m) = hyperpowerIter p A X m) ∧
    (1 - A * nsStep A X = (1 - A * X) ^ 2) ∧
    (P - A * projectedNewtonSchulz A X P = (P - A * X) ^ 2) :=
  ⟨finiteNeumannInverse_residual A X (p ^ m),
   finite_neumann_inverse_two_eq_ns_step A X,
   finite_neumann_inverse_pow_eq_hyperpower_iter p A X m,
   nsStep_residual_sq A X,
   projectedNewtonSchulz_residual A X P hP hleft hright⟩

section RingHomTransport

theorem map_geometric_polynomial {S : Type*} [Ring S] (f : R →+* S) (r : R) :
    ∀ n : ℕ, f (geometricPolynomial r n) = geometricPolynomial (f r) n
  | 0 => by simp [geometricPolynomial]
  | n + 1 => by
      simp [geometricPolynomial, map_add, map_pow, map_geometric_polynomial f r n]

theorem map_finite_neumann_inverse {S : Type*} [Ring S] (f : R →+* S) (A X : R) (n : ℕ) :
    f (finiteNeumannInverse A X n) = finiteNeumannInverse (f A) (f X) n := by
  unfold finiteNeumannInverse
  rw [map_mul, map_geometric_polynomial, map_sub, map_one, map_mul]

theorem map_hyperpower_iter {S : Type*} [Ring S] (f : R →+* S) (p : ℕ) (A X₀ : R) :
    ∀ m : ℕ, f (hyperpowerIter p A X₀ m) = hyperpowerIter p (f A) (f X₀) m
  | 0 => rfl
  | m + 1 => by
      rw [hyperpowerIter, map_finite_neumann_inverse, map_hyperpower_iter f p A X₀ m, hyperpowerIter]

theorem map_projected_newton_schulz {S : Type*} [Ring S] (f : R →+* S) (A X P : R) :
    f (projectedNewtonSchulz A X P) = projectedNewtonSchulz (f A) (f X) (f P) := by
  unfold projectedNewtonSchulz
  rw [map_mul, map_sub, map_mul, map_mul, map_ofNat]

end RingHomTransport

/-- Every square matrix CRT channel `i` under `zmodMatrixPiCRT` commutes with
`finiteNeumannInverse`, `nsStep`, `hyperpowerIter`, and `projectedNewtonSchulz`. -/
theorem zmod_matrix_pi_crt_preserves_noncomm_polynomials
    {n : ℕ} {ι : Type*} [Fintype ι] (a : ι → ℕ) (h : Pairwise (Nat.Coprime on a))
    (A X P : Matrix (Fin n) (Fin n) (ZMod (∏ i, a i))) (p m : ℕ) (i : ι) :
    zmodMatrixPiCRT a h (finiteNeumannInverse A X (p ^ m)) i =
        finiteNeumannInverse (zmodMatrixPiCRT a h A i) (zmodMatrixPiCRT a h X i) (p ^ m) ∧
      zmodMatrixPiCRT a h (hyperpowerIter p A X m) i =
        hyperpowerIter p (zmodMatrixPiCRT a h A i) (zmodMatrixPiCRT a h X i) m ∧
      zmodMatrixPiCRT a h (projectedNewtonSchulz A X P) i =
        projectedNewtonSchulz (zmodMatrixPiCRT a h A i) (zmodMatrixPiCRT a h X i)
          (zmodMatrixPiCRT a h P i) := by
  let φ : Matrix (Fin n) (Fin n) (ZMod (∏ j, a j)) →+* Matrix (Fin n) (Fin n) (ZMod (a i)) :=
    (Pi.evalRingHom (fun j => Matrix (Fin n) (Fin n) (ZMod (a j))) i).comp
      (zmodMatrixPiCRT a h).toRingHom
  exact ⟨map_finite_neumann_inverse φ A X (p ^ m),
    map_hyperpower_iter φ p A X m,
    map_projected_newton_schulz φ A X P⟩

end NoncommutativePolynomialUnification

section KernelObstructionAndWitnesses

/-- Combined finite-dimensional kernel obstruction and outer-inverse invariance:
a nonzero kernel vector prevents both left and right matrix inverses, while any outer
inverse `X * A * X = X` remains fixed under `newtonSchulz` and `nsStep`. -/
theorem finite_dim_kernel_obstruction_and_outer_fixed
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (A X : Module.End K V) (v : V) (hv : A v = 0) (hv0 : v ≠ 0) :
    X * A ≠ 1 ∧ A * X ≠ 1 ∧ (X * A * X = X → nsStep A X = X) := by
  refine ⟨no_left_inverse_of_nonzero_kernel A X v hv hv0,
    no_right_inverse_of_nonzero_kernel A X v hv hv0, ?_⟩
  intro hX
  exact newtonSchulz_fixed_of_outer_inverse A X hX

/-- Explicit T16 non-commutativity witness for `Matrix (Fin 2) (Fin 2) ℤ`. -/
theorem mat2_int_noncomm :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℤ, A * B ≠ B * A := by
  refine ⟨!![1, 1; 0, 1], !![1, 0; 1, 1], ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 0) h
  norm_num [Matrix.mul_apply, Fin.sum_univ_two] at h00

/-- Explicit T16 non-commutativity witness for `Matrix (Fin 2) (Fin 2) (ZMod 2)`. -/
theorem mat2_zmod2_noncomm :
    ∃ A B : Matrix (Fin 2) (Fin 2) (ZMod 2), A * B ≠ B * A := by
  refine ⟨!![1, 1; 0, 1], !![1, 0; 1, 1], ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 2) => M 0 0) h
  revert h00
  decide

/-- Explicit T16 non-commutativity witness for `Matrix (Fin 2) (Fin 2) (ZMod m)` (`m > 1`). -/
theorem mat2_zmod_noncomm (m : ℕ) [Fact (1 < m)] :
    ∃ A B : Matrix (Fin 2) (Fin 2) (ZMod m), A * B ≠ B * A := by
  have hm : 1 < m := Fact.out
  have : NeZero m := ⟨by omega⟩
  refine ⟨!![1, 1; 0, 1], !![1, 0; 1, 1], ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod m) => M 0 0) h
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one, mul_zero] at h00
  have h10 : (1 : ZMod m) = 0 := by
    have h2 : (1 : ZMod m) + 1 = 1 + 0 := h00
    simpa using add_left_cancel h2
  exact one_ne_zero h10

end KernelObstructionAndWitnesses

#print axioms zmod_rect_matrix_pi_equiv_mul
#print axioms zmod_pi_crt_exact_centered_gemm
#print axioms dyadic_dot_product_crt_channel_exact
#print axioms finite_neumann_inverse_two_eq_ns_step
#print axioms hyperpower_iter_two_eq_ns_iter
#print axioms geometric_polynomial_mul_pow
#print axioms finite_neumann_inverse_pow_eq_hyperpower_iter
#print axioms hyperpower_iter_residual
#print axioms projected_ns_iter_residual
#print axioms unified_noncomm_polynomial_identities
#print axioms zmod_matrix_pi_crt_preserves_noncomm_polynomials
#print axioms finite_dim_kernel_obstruction_and_outer_fixed
#print axioms mat2_int_noncomm
#print axioms mat2_zmod2_noncomm
#print axioms mat2_zmod_noncomm

end InfoGeometry.PureMath.ExactModularNoncommIdentities
