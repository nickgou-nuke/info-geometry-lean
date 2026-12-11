/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.ZMod.Basic
import InfoGeometry.Canonical.OzakiIICRTExactness
import InfoGeometry.Canonical.OzakiIICRTFiniteFourierConvolution

set_option autoImplicit false

/-!
# Finite CRT Matrix Algebra, Additive DFT, Heisenberg–Weyl Operators, & Multiplicative Gauss Sums

This module records separate exact finite-ring, Fourier-analytic, Heisenberg–Weyl, and
multiplicative-character results. Its explicit theorems give the maps between carriers; the common
subject matter and imports do not by themselves identify CRT reconstruction with Fourier analysis.

1. **CRT Matrix-Ring Isomorphism & Garner GEMM Recovery:**
   * `matrixProdEquiv` and `crtMatrixEquiv`: proves
     `M_n(ℤ/(m·k)ℤ) ≃+* M_n(ℤ/mℤ) × M_n(ℤ/kℤ)` whenever `Nat.Coprime m k`,
     showing `crtMatrixEquiv h (A * B) = crtMatrixEquiv h A * crtMatrixEquiv h B` preserves
     noncommutative matrix multiplication componentwise across coprime CRT moduli.
   * `crtIdempotentLeft`, `crtIdempotentRight`, `crtIdempotents_orthogonal`: orthogonal CRT
     idempotents `e₁² = e₁`, `e₂² = e₂`, `e₁ e₂ = 0`, `e₁ + e₂ = 1`.
   * `ozaki_matrix_entry_garner_recovery`: applies the existing Garner decoder to residues of the
     already-computed integer product entry `(A * B) i j`. It is not a theorem that computes the
     residue matrix products from separately reduced factors; the componentwise matrix-ring map
     above is a distinct result.
2. **Additive DFT Convolution Inversion & Good–Thomas CRT Factorization:**
   * `cyclicConvolution_eq_invDFT_mul`: `cyclicConvolution f g = 𝓕⁻ (𝓕 f * 𝓕 g)`.
   * `ruritanianEquiv` & `stdAddChar_ruritanianEquiv`: the Good–Thomas / Ruritanian map
     `(a, b) ↦ (chineseRemainder h).symm (k * a, m * b)` splits the standard additive character
     `stdAddChar (ruritanianEquiv h (a, b)) = stdAddChar a * stdAddChar b`, yielding exact
     CRT-tensor separability of `ZMod.dft` (`dft_crt_separable`).
3. **Finite Heisenberg–Weyl Clock & Shift Algebra (`Z X = ζ X Z`) & DFT Intertwinings:**
   * `hwShift` (`X`), `hwClock` (`Z`), and `dftMatrix` (`F`) over `Matrix (ZMod N) (ZMod N) ℂ`:
     proves `hwClock * hwShift = stdAddChar 1 • (hwShift * hwClock)`, unitarity, order `N`
     (`X^N = 1`, `Z^N = 1`), explicit noncommutativity for `2 ≤ N`, and the two finite DFT
     intertwining identities `F * Z = X * F` and `F * X = Zᴴ * F`. These identities do not
     construct a representation of a metaplectic or symplectic group.
4. **Multiplicative Dirichlet Characters, Gauss-Sum Intertwining, & Additive Separation:**
   * `dirichlet_mulUnitConvolution`: multiplicative Dirichlet characters `χ : DirichletCharacter ℂ N`
     diagonalize multiplicative unit convolution on `(ZMod N)ˣ`.
   * `dirichlet_dft_eq_inv_mul_gaussSum`: bridges Mathlib's Gauss-sum intertwiners
     `DirichletCharacter.IsPrimitive.fourierTransform_eq_inv_mul_gaussSum` and `gaussSum_mulShift_eq`.
   * `gauss_three_mul_complex`: states Gauss's three-product identity for complex multiplication
     as a real algebraic identity, separately from the cyclotomic character Gauss sums.
   * `dirichlet_ne_additive_diag_witness`: explicit `ZMod 3` witness proving multiplicative
     Dirichlet characters do not diagonalize additive cyclic convolution (`-1 ≠ 1`).
5. **Formal Refutations of False Unification Bridges:**
   * `thetaKernel_norm_decay_vs_explosion`: proves `‖exp(iπτ r)‖ < 1 < ‖exp(-iπτ r)‖` on
     `Im τ > 0, r > 0` (fixing the theta kernel sign).
   * `even_lattice_T_phase_trivial`: proves `exp(iπ (2m)) = 1` for all `m : ℤ` (`T` imparts
     zero chirp phase on any even lattice such as `Λ₂₄`).
   * `crt_matrix_noncomm_witness`: proves `M₂(ZMod M)` is noncommutative for every `M ≥ 2`.
   * `hwClock_hwShift_anticomm_iff`: proves `Z X = -X Z ↔ N = 2` (Sylvester clock–shift
     anticommutes in Clifford fashion only at `N = 2`, never for `N ≥ 3` or odd primes).
   * `two_lt_totient_mul_distinct_odd_primes`: proves only the numeric inequality
     `2 < φ(p q)` for distinct odd primes `p, q`. It does not construct a Galois group, identify
     its elements with CRT idempotents, or prove a general comparison for arbitrary `r` and `M`.
   * `sixteen_lt_product_of_local_factors`: proves `16 < ∏ᵢ (pᵢ - 1)` for sixteen indexed
     natural-number factors with `pᵢ ≥ 3`. If they are odd primes, these are local unit-group
     orders; the inequality alone asserts no CRT decomposition or Galois identification.

### Honest Scope & Open Closure Debt
* The Leech lattice theta identity and its analytic Poisson transformation, finite or continuous
  Weil/metaplectic group representations beyond the displayed DFT intertwinings,
  Kronecker–Weber cyclotomic Galois descent, scaled
  `√2 · E₈³ ⊂ Λ₂₄` lattice embeddings, and GPU kernel execution in `tools/fmd_proto/` remain
  outside this finite-ring Lean formalization.
* This module does not establish a minimum-norm obstruction to an isometric `E₈³` embedding.
  The separate `LeechE8NormGapBridge` proves only that no injective, zero-preserving
  norm-preserving map sends the explicit E₈ root set into nonzero points of the repository's
  constructed scaled numerator; it does not identify that carrier with standard `Λ₂₄`.
  This module also does not identify Gauss's three-multiplication complex product with a
  cyclotomic Gauss sum, or a five-grading by `ad_D` with characters of a finite unit group. Those
  are distinct structures; no map between them is asserted here.
-/

noncomputable section

namespace InfoGeometry.Canonical.OzakiCRTDFTHeisenbergGaussBridge

open scoped BigOperators
open Complex Matrix ZMod AddChar
open InfoGeometry.Canonical.OzakiIICRTExactness
open InfoGeometry.Canonical.OzakiIICRTFiniteFourierConvolution

/-! The concrete noncommutativity witness precedes the general matrix-ring equivalence:
that equivalence preserves ordered matrix multiplication, while this witness rules out
interpreting matrix multiplication itself as commutative scalar convolution. -/

/-- For matrix size at least two over a nontrivial coefficient ring, the matrix product is
noncommutative. The hypothesis is explicit because `matrixProdEquiv` also covers degenerate
sizes and trivial coefficient rings, where a noncommutativity witness need not exist. -/
theorem matrixProduct_noncomm_witness {n : ℕ} {R S : Type*}
    [NonAssocSemiring R] [NonAssocSemiring S] [Nontrivial (R × S)] (hn : 2 ≤ n) :
    ∃ A B : Matrix (Fin n) (Fin n) (R × S), A * B ≠ B * A := by
  have hn0 : 0 < n := lt_of_lt_of_le (by decide : 0 < 2) hn
  have hn1 : 1 < n := lt_of_lt_of_le (by decide : 1 < 2) hn
  let i₀ : Fin n := ⟨0, hn0⟩
  let i₁ : Fin n := ⟨1, hn1⟩
  have hi : i₀ ≠ i₁ := by
    intro h
    have := congrArg Fin.val h
    norm_num [i₀, i₁] at this
  let A : Matrix (Fin n) (Fin n) (R × S) :=
    fun i j => if i = i₀ ∧ j = i₁ then 1 else 0
  let B : Matrix (Fin n) (Fin n) (R × S) :=
    fun i j => if i = i₁ ∧ j = i₀ then 1 else 0
  have hAB : (A * B) i₀ i₀ = 1 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single i₁]
    · simp [A, B, i₀, i₁]
    · intro k _ hki
      simp [A, i₀, i₁, hki]
    · simp
  have hBA : (B * A) i₀ i₀ = 0 := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    simp [A, B, i₀, i₁, hi]
  refine ⟨A, B, ?_⟩
  intro h
  have hval := congrArg (fun C : Matrix (Fin n) (Fin n) (R × S) => C i₀ i₀) h
  rw [hAB, hBA] at hval
  exact one_ne_zero hval

/-- Matrix multiplication over `ZMod M` is noncommutative for every modulus `M ≥ 2`. -/
theorem crt_matrix_noncomm_witness (M : ℕ) [Fact (1 < M)] :
    ∃ A B : Matrix (Fin 2) (Fin 2) (ZMod M), A * B ≠ B * A := by
  let A : Matrix (Fin 2) (Fin 2) (ZMod M) := !![0, 1; 0, 0]
  let B : Matrix (Fin 2) (Fin 2) (ZMod M) := !![0, 0; 1, 0]
  refine ⟨A, B, ?_⟩
  intro h
  have h00 := congrArg (fun C : Matrix (Fin 2) (Fin 2) (ZMod M) => C 0 0) h
  simp [A, B, Matrix.mul_apply, Fin.sum_univ_two] at h00

/-! ## 1. CRT Matrix-Ring Isomorphism, Orthogonal Idempotents, & Garner GEMM Recovery -/

/-- Ring isomorphism between matrices over a product ring `R × S` and pairs of matrices
`Matrix (Fin n) (Fin n) R × Matrix (Fin n) (Fin n) S`. -/
def matrixProdEquiv {n : ℕ} {R S : Type*} [NonAssocSemiring R] [NonAssocSemiring S] :
    Matrix (Fin n) (Fin n) (R × S) ≃+*
      Matrix (Fin n) (Fin n) R × Matrix (Fin n) (Fin n) S where
  toFun M := (M.map Prod.fst, M.map Prod.snd)
  invFun P i j := (P.1 i j, P.2 i j)
  left_inv M := by
    ext i j <;> rfl
  right_inv P := by
    rcases P with ⟨M₁, M₂⟩
    ext i j <;> rfl
  map_mul' A B := by
    have hfst : ∀ (s : Finset (Fin n)) (f : Fin n → R × S),
        (∑ k ∈ s, f k).1 = ∑ k ∈ s, (f k).1 := fun s f => by
      induction s using Finset.induction with
      | empty => simp
      | @insert a s ha ih => simp [Finset.sum_insert ha, ih]
    have hsnd : ∀ (s : Finset (Fin n)) (f : Fin n → R × S),
        (∑ k ∈ s, f k).2 = ∑ k ∈ s, (f k).2 := fun s f => by
      induction s using Finset.induction with
      | empty => simp
      | @insert a s ha ih => simp [Finset.sum_insert ha, ih]
    ext i j
    · change (∑ k : Fin n, A i k * B k j).1 = ∑ k : Fin n, (A i k).1 * (B k j).1
      rw [hfst]
      rfl
    · change (∑ k : Fin n, A i k * B k j).2 = ∑ k : Fin n, (A i k).2 * (B k j).2
      rw [hsnd]
      rfl
  map_add' A B := by
    ext i j <;> rfl

/-- CRT matrix-ring isomorphism `M_n(ZMod (m * k)) ≃+* M_n(ZMod m) × M_n(ZMod k)` for coprime
moduli `m` and `k`. Preserves noncommutative matrix multiplication entrywise across CRT sectors. -/
def crtMatrixEquiv {n m k : ℕ} (h : m.Coprime k) :
    Matrix (Fin n) (Fin n) (ZMod (m * k)) ≃+*
      Matrix (Fin n) (Fin n) (ZMod m) × Matrix (Fin n) (Fin n) (ZMod k) :=
  (RingEquiv.mapMatrix (ZMod.chineseRemainder h)).trans matrixProdEquiv

theorem crtMatrixEquiv_mul {n m k : ℕ} (h : m.Coprime k)
    (A B : Matrix (Fin n) (Fin n) (ZMod (m * k))) :
    crtMatrixEquiv h (A * B) = crtMatrixEquiv h A * crtMatrixEquiv h B :=
  map_mul (crtMatrixEquiv h) A B

/-- Left CRT idempotent corresponding to `(1, 0) ∈ ZMod m × ZMod k`. -/
def crtIdempotentLeft {m k : ℕ} (h : m.Coprime k) : ZMod (m * k) :=
  (ZMod.chineseRemainder h).symm (1, 0)

/-- Right CRT idempotent corresponding to `(0, 1) ∈ ZMod m × ZMod k`. -/
def crtIdempotentRight {m k : ℕ} (h : m.Coprime k) : ZMod (m * k) :=
  (ZMod.chineseRemainder h).symm (0, 1)

/-- Orthogonal idempotent laws `e₁² = e₁`, `e₂² = e₂`, `e₁ e₂ = 0`, and `e₁ + e₂ = 1` in
`ZMod (m * k)`. -/
theorem crtIdempotents_orthogonal {m k : ℕ} (h : m.Coprime k) :
    let e₁ := crtIdempotentLeft h
    let e₂ := crtIdempotentRight h
    e₁ * e₁ = e₁ ∧ e₂ * e₂ = e₂ ∧ e₁ * e₂ = 0 ∧ e₁ + e₂ = 1 := by
  intro e₁ e₂
  let e := (ZMod.chineseRemainder h).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · change e (1, 0) * e (1, 0) = e (1, 0)
    rw [← map_mul]
    simp
  · change e (0, 1) * e (0, 1) = e (0, 1)
    rw [← map_mul]
    simp
  · change e (1, 0) * e (0, 1) = 0
    rw [← map_mul]
    simp
  · change e (1, 0) + e (0, 1) = 1
    rw [← map_add]
    simp

/-- Exact entrywise Garner CRT recovery for integer matrix multiplication `A * B`. -/
theorem ozaki_matrix_entry_garner_recovery {n : ℕ}
    (ms : List ℕ) (hpos : ∀ m ∈ ms, 0 < m) (hpair : ms.Pairwise Nat.Coprime)
    (A B : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n)
    (hbound : 2 * |(A * B) i j| < (ms.prod : ℤ)) :
    symmetricCenter ms.prod
        (garnerReconstruct ms (ms.map fun m => ((A * B) i j) % (m : ℤ))) =
      (A * B) i j :=
  ozaki_ii_garner_exact_recovery ms hpos hpair ((A * B) i j) hbound

/-! ## 2. Additive DFT Convolution Inversion & Good–Thomas / CRT DFT Factorization -/

/-- Inverse-DFT formulation of cyclic additive convolution on `ZMod N`:
`f ⋆ g = 𝓕⁻ (𝓕 f * 𝓕 g)`. -/
theorem cyclicConvolution_eq_invDFT_mul {N : ℕ} [NeZero N] (f g : ZMod N → ℂ) :
    cyclicConvolution f g = ZMod.dft.symm (fun k => ZMod.dft f k * ZMod.dft g k) := by
  rw [LinearEquiv.eq_symm_apply]
  ext k
  exact dft_cyclicConvolution f g k

/-- Good–Thomas / Ruritanian additive isomorphism `ZMod m × ZMod k ≃+ ZMod (m * k)` mapping
`(a, b)` to `(chineseRemainder h).symm (k * a, m * b)`. -/
def ruritanianEquiv {m k : ℕ} [NeZero m] [NeZero k] (h : m.Coprime k) :
    ZMod m × ZMod k ≃+ ZMod (m * k) :=
  let u₁ : (ZMod m)ˣ := ZMod.unitOfCoprime k h.symm
  let u₂ : (ZMod k)ˣ := ZMod.unitOfCoprime m h
  let scale : ZMod m × ZMod k ≃+ ZMod m × ZMod k :=
    { toFun := fun p => ((u₁ : ZMod m) * p.1, (u₂ : ZMod k) * p.2)
      invFun := fun p => ((u₁⁻¹ : ZMod m) * p.1, (u₂⁻¹ : ZMod k) * p.2)
      left_inv := fun p => by
        rcases p with ⟨a, b⟩
        ext <;> dsimp <;> rw [← mul_assoc] <;> simp
      right_inv := fun p => by
        rcases p with ⟨a, b⟩
        ext <;> dsimp <;> rw [← mul_assoc] <;> simp
      map_add' := fun p q => by
        rcases p with ⟨a₁, b₁⟩
        rcases q with ⟨a₂, b₂⟩
        ext <;> dsimp <;> ring }
  scale.trans (ZMod.chineseRemainder h).symm.toAddEquiv

/-- Explicit integer-cast formula `ruritanianEquiv h (a, b) = (k * a + m * b : ZMod (m * k))`. -/
theorem ruritanianEquiv_intCast {m k : ℕ} [NeZero m] [NeZero k] (h : m.Coprime k) (a b : ℤ) :
    ruritanianEquiv h ((a : ZMod m), (b : ZMod k)) =
      (((k : ℤ) * a + (m : ℤ) * b : ℤ) : ZMod (m * k)) := by
  apply (ZMod.chineseRemainder h).injective
  have hL : ZMod.chineseRemainder h (ruritanianEquiv h ((a : ZMod m), (b : ZMod k))) =
      ((k : ZMod m) * (a : ZMod m), (m : ZMod k) * (b : ZMod k)) := by
    simp [ruritanianEquiv, ZMod.coe_unitOfCoprime]
  have hR : ZMod.chineseRemainder h (((k : ℤ) * a + (m : ℤ) * b : ℤ) : ZMod (m * k)) =
      ((k : ZMod m) * (a : ZMod m), (m : ZMod k) * (b : ZMod k)) := by
    rw [map_intCast]
    ext <;> simp
  exact hL.trans hR.symm

/-- Factorization of the standard additive character along `ruritanianEquiv`:
`stdAddChar (ruritanianEquiv h (a, b)) = stdAddChar a * stdAddChar b`. -/
theorem stdAddChar_ruritanianEquiv {m k : ℕ} [NeZero m] [NeZero k] (h : m.Coprime k)
    (a : ZMod m) (b : ZMod k) :
    ZMod.stdAddChar (ruritanianEquiv h (a, b)) = ZMod.stdAddChar a * ZMod.stdAddChar b := by
  let : NeZero (m * k) := ⟨mul_ne_zero (NeZero.ne m) (NeZero.ne k)⟩
  let aZ : ℤ := (a.val : ℤ)
  let bZ : ℤ := (b.val : ℤ)
  have ha : (aZ : ZMod m) = a := by simp [aZ]
  have hb : (bZ : ZMod k) = b := by simp [bZ]
  rw [← ha, ← hb, ruritanianEquiv_intCast h aZ bZ,
    ZMod.stdAddChar_coe, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe, ← Complex.exp_add]
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  congr 1
  push_cast
  field_simp [hm0, hk0]

private lemma ruritanianEquiv_mul_right {m k : ℕ} [NeZero m] [NeZero k] (h : m.Coprime k)
    (a : ZMod m) (b : ZMod k) (y : ZMod (m * k)) :
    ruritanianEquiv h (a, b) * y =
      ruritanianEquiv h
        (a * ZMod.castHom (dvd_mul_right m k) (ZMod m) y,
          b * ZMod.castHom (dvd_mul_left k m) (ZMod k) y) := by
  apply (ZMod.chineseRemainder h).injective
  rw [map_mul]
  have h1 : ZMod.chineseRemainder h y =
      (ZMod.castHom (dvd_mul_right m k) (ZMod m) y,
        ZMod.castHom (dvd_mul_left k m) (ZMod k) y) := by
    rcases ZMod.intCast_surjective y with ⟨n, rfl⟩
    ext <;> simp
  have hL : ZMod.chineseRemainder h (ruritanianEquiv h (a, b)) =
      ((k : ZMod m) * a, (m : ZMod k) * b) := by
    simp [ruritanianEquiv, ZMod.coe_unitOfCoprime]
  have hR : ZMod.chineseRemainder h (ruritanianEquiv h
      (a * ZMod.castHom (dvd_mul_right m k) (ZMod m) y,
        b * ZMod.castHom (dvd_mul_left k m) (ZMod k) y)) =
      ((k : ZMod m) * (a * ZMod.castHom (dvd_mul_right m k) (ZMod m) y),
        (m : ZMod k) * (b * ZMod.castHom (dvd_mul_left k m) (ZMod k) y)) := by
    simp [ruritanianEquiv, ZMod.coe_unitOfCoprime]
  rw [hL, h1, hR]
  ext <;> dsimp <;> ring

/-- Exact Good–Thomas / CRT tensor factorization of the discrete Fourier transform on `ZMod (m * k)`:
evaluating `ZMod.dft` of a product `f ⊗ g` transported across `ruritanianEquiv h` splits as the
product of the `ZMod m` and `ZMod k` DFTs at the CRT frequency projections. -/
theorem dft_crt_separable {m k : ℕ} [NeZero m] [NeZero k] (h : m.Coprime k)
    (f : ZMod m → ℂ) (g : ZMod k → ℂ) (y : ZMod (m * k)) :
    letI : NeZero (m * k) := ⟨mul_ne_zero (NeZero.ne m) (NeZero.ne k)⟩
    let F : ZMod (m * k) → ℂ := fun x =>
      let p := (ruritanianEquiv h).symm x
      f p.1 * g p.2
    ZMod.dft F y =
      ZMod.dft f (ZMod.castHom (dvd_mul_right m k) (ZMod m) y) *
        ZMod.dft g (ZMod.castHom (dvd_mul_left k m) (ZMod k) y) := by
  let : NeZero (m * k) := ⟨mul_ne_zero (NeZero.ne m) (NeZero.ne k)⟩
  dsimp only
  let y₁ : ZMod m := ZMod.castHom (dvd_mul_right m k) (ZMod m) y
  let y₂ : ZMod k := ZMod.castHom (dvd_mul_left k m) (ZMod k) y
  simp only [ZMod.dft_apply, smul_eq_mul]
  rw [Fintype.sum_mul_sum, ← Fintype.sum_prod_type (f := fun p : ZMod m × ZMod k =>
    (ZMod.stdAddChar (-(p.1 * y₁)) * f p.1) * (ZMod.stdAddChar (-(p.2 * y₂)) * g p.2))]
  symm
  refine Fintype.sum_equiv (ruritanianEquiv h).toEquiv _ _ (fun p => ?_)
  rcases p with ⟨a, b⟩
  dsimp [AddEquiv.toEquiv]
  have hsymm : (ruritanianEquiv h).symm (ruritanianEquiv h (a, b)) = (a, b) :=
    (ruritanianEquiv h).symm_apply_apply (a, b)
  rw [hsymm]
  have hneg : -(ruritanianEquiv h (a, b) * y) = ruritanianEquiv h (-(a * y₁), -(b * y₂)) := by
    rw [ruritanianEquiv_mul_right h a b y, ← map_neg]
    rfl
  rw [hneg, stdAddChar_ruritanianEquiv h (-(a * y₁)) (-(b * y₂))]
  ring

/-! ## 3. Finite Heisenberg–Weyl Clock & Shift Algebra & DFT Intertwinings -/

/-- Finite Heisenberg–Weyl shift operator `X |j⟩ = |j + 1⟩` on `ZMod N`. -/
def hwShift (N : ℕ) : Matrix (ZMod N) (ZMod N) ℂ :=
  fun i j => if i = j + 1 then 1 else 0

/-- Finite Heisenberg–Weyl clock operator `Z |j⟩ = ζ_N^j |j⟩` on `ZMod N`. -/
def hwClock (N : ℕ) [NeZero N] : Matrix (ZMod N) (ZMod N) ℂ :=
  fun i j => if i = j then ZMod.stdAddChar i else 0

/-- Unnormalized DFT matrix `F_{k, j} = ζ_N^{-k j}` on `ZMod N`. -/
def dftMatrix (N : ℕ) [NeZero N] : Matrix (ZMod N) (ZMod N) ℂ :=
  fun i j => ZMod.stdAddChar (-(i * j))

theorem star_stdAddChar {N : ℕ} [NeZero N] (x : ZMod N) :
    star (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  let xZ : ℤ := (x.val : ℤ)
  have hx : (xZ : ZMod N) = x := by simp [xZ]
  rw [← hx, ZMod.stdAddChar_coe, ← Int.cast_neg, ZMod.stdAddChar_coe]
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    map_intCast, map_natCast]
  push_cast
  ring

/-- Fundamental Weyl commutation relation `Z * X = ζ_N • (X * Z)` over `ZMod N`. -/
theorem hwClock_mul_hwShift (N : ℕ) [NeZero N] :
    hwClock N * hwShift N = (ZMod.stdAddChar (1 : ZMod N) : ℂ) • (hwShift N * hwClock N) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, hwClock, hwShift]
  simp only [ite_mul, zero_mul, mul_ite, mul_zero, one_mul, mul_one,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  split_ifs with hij
  · subst hij
    rw [← AddChar.map_add_eq_mul]
    congr 1
    abel
  · simp

theorem hwShift_unitary (N : ℕ) [NeZero N] :
    (hwShift N)ᴴ * hwShift N = 1 ∧ hwShift N * (hwShift N)ᴴ = 1 := by
  constructor <;> ext i j <;>
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hwShift, Matrix.one_apply]
  · rw [Finset.sum_eq_single (i + 1)]
    · by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    · intro k _ hk
      have hki : ¬ k = i + 1 := hk
      simp [hki]
    · simp
  · by_cases hij : i = j
    · subst hij
      rw [Finset.sum_eq_single (i - 1)]
      · simp
      · intro k _ hk
        have : ¬ i = k + 1 := fun h => hk (eq_sub_of_add_eq h.symm)
        simp [this]
      · simp
    · simp only [hij, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro k _
      by_cases h1 : i = k + 1
      · have h2 : ¬ j = k + 1 := fun h => hij (h1.trans h.symm)
        simp [h1, h2]
      · simp [h1]

theorem hwClock_unitary (N : ℕ) [NeZero N] :
    (hwClock N)ᴴ * hwClock N = 1 ∧ hwClock N * (hwClock N)ᴴ = 1 := by
  constructor <;> ext i j <;>
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hwClock, Matrix.one_apply,
      ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  · by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, star_stdAddChar, ← AddChar.map_add_eq_mul, neg_add_cancel,
        AddChar.map_zero_eq_one]
    · have hji : j ≠ i := Ne.symm hij
      simp [hij, hji]
  · by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, star_stdAddChar, ← AddChar.map_add_eq_mul, add_neg_cancel,
        AddChar.map_zero_eq_one]
    · have hji : j ≠ i := Ne.symm hij
      simp [hij, hji]

private lemma hwClock_pow_entry (N : ℕ) [NeZero N] :
    ∀ k : ℕ, (hwClock N ^ k) = fun i j => if i = j then ZMod.stdAddChar ((k : ℤ) • i) else 0
  | 0 => by
      ext i j
      simp [Matrix.one_apply]
  | k + 1 => by
      ext i j
      rw [pow_succ, Matrix.mul_apply, hwClock_pow_entry N k]
      simp only [hwClock, ite_mul, zero_mul, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      split_ifs with hij
      · subst hij
        rw [← AddChar.map_add_eq_mul, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
      · rfl

private lemma hwShift_pow_entry (N : ℕ) [NeZero N] :
    ∀ k : ℕ, (hwShift N ^ k) = fun i j => if i = j + (k : ZMod N) then 1 else 0
  | 0 => by
      ext i j
      simp [Matrix.one_apply]
  | k + 1 => by
      ext i j
      rw [pow_succ, Matrix.mul_apply, hwShift_pow_entry N k]
      simp only [hwShift, mul_ite, mul_zero,
        mul_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      split_ifs with h1 h2 h2
      · rfl
      · exfalso
        apply h2
        rw [h1]
        push_cast
        ring
      · exfalso
        apply h1
        rw [h2]
        push_cast
        ring
      · rfl

theorem hwClock_pow_N (N : ℕ) [NeZero N] : hwClock N ^ N = 1 := by
  rw [hwClock_pow_entry]
  ext i j
  simp only [Matrix.one_apply]
  split_ifs with hij
  · subst hij
    have hz : ((N : ℤ) • i) = 0 := by simp
    rw [hz, AddChar.map_zero_eq_one]
  · rfl

theorem hwShift_pow_N (N : ℕ) [NeZero N] : hwShift N ^ N = 1 := by
  rw [hwShift_pow_entry]
  ext i j
  simp [Matrix.one_apply]

/-- Finite DFT intertwining of the Heisenberg–Weyl clock: `F * Z = X * F`.
This matrix identity alone does not construct a metaplectic representation. -/
theorem dftMatrix_intertwines_hwClock (N : ℕ) [NeZero N] :
    dftMatrix N * hwClock N = hwShift N * dftMatrix N := by
  ext i j
  simp only [Matrix.mul_apply, dftMatrix, hwClock, hwShift]
  simp only [mul_ite, mul_zero, ite_mul, zero_mul, one_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [Finset.sum_eq_single (i - 1)]
  · split_ifs with h
    · rw [← AddChar.map_add_eq_mul]
      congr 1
      ring
    · exfalso
      exact h (by ring)
  · intro k _ hk
    split_ifs with h
    · exfalso
      apply hk
      rw [h]
      ring
    · rfl
  · simp

/-- Finite DFT intertwining of the Heisenberg–Weyl shift: `F * X = Zᴴ * F`.
This matrix identity alone does not construct a metaplectic representation. -/
theorem dftMatrix_intertwines_hwShift (N : ℕ) [NeZero N] :
    dftMatrix N * hwShift N = (hwClock N)ᴴ * dftMatrix N := by
  ext i j
  simp only [Matrix.mul_apply, dftMatrix, hwShift, Matrix.conjTranspose_apply, hwClock]
  simp only [mul_ite, mul_one, mul_zero, apply_ite star, star_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [star_stdAddChar, ← AddChar.map_add_eq_mul]
  congr 1
  ring

/-- Genuine noncommutativity of the Heisenberg–Weyl clock and shift for every modulus `N ≥ 2`. -/
theorem hwClock_hwShift_noncomm (N : ℕ) [NeZero N] (hN : 2 ≤ N) :
    hwClock N * hwShift N ≠ hwShift N * hwClock N := by
  intro heq
  rw [hwClock_mul_hwShift N] at heq
  have h10 : (hwShift N * hwClock N) (1 : ZMod N) 0 = 1 := by
    simp [Matrix.mul_apply, hwShift, hwClock]
  have hconc := congrArg (fun M : Matrix (ZMod N) (ZMod N) ℂ => M 1 0) heq
  simp only [Matrix.smul_apply, smul_eq_mul, h10, mul_one] at hconc
  have h1eq0 : (1 : ZMod N) = 0 := by
    apply ZMod.injective_stdAddChar
    rw [hconc, AddChar.map_zero_eq_one]
  have hval := congrArg ZMod.val h1eq0
  have : Fact (1 < N) := ⟨lt_of_lt_of_le Nat.one_lt_two hN⟩
  simp at hval

/-! ## 4. Multiplicative Dirichlet Characters, Gauss Sums, & Additive Convolution Separation -/

/-- Multiplicative convolution on the unit group `(ZMod N)ˣ`. -/
def mulUnitConvolution {N : ℕ} [NeZero N] (f g : (ZMod N)ˣ → ℂ) (u : (ZMod N)ˣ) : ℂ :=
  ∑ v : (ZMod N)ˣ, f v * g (u * v⁻¹)

/-- Multiplicative Dirichlet characters diagonalize multiplicative unit convolution on `(ZMod N)ˣ`. -/
theorem dirichlet_mulUnitConvolution {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (f g : (ZMod N)ˣ → ℂ) :
    ∑ u : (ZMod N)ˣ, χ u * mulUnitConvolution f g u =
      (∑ u : (ZMod N)ˣ, χ u * f u) * (∑ v : (ZMod N)ˣ, χ v * g v) := by
  unfold mulUnitConvolution
  calc
    ∑ u : (ZMod N)ˣ, χ u * ∑ v : (ZMod N)ˣ, f v * g (u * v⁻¹)
        = ∑ p : (ZMod N)ˣ × (ZMod N)ˣ, χ p.1 * (f p.2 * g (p.1 * p.2⁻¹)) := by
          simp only [Fintype.sum_prod_type, Finset.mul_sum]
    _ = ∑ q : (ZMod N)ˣ × (ZMod N)ˣ, (χ q.1 * f q.1) * (χ q.2 * g q.2) := by
          let e : (ZMod N)ˣ × (ZMod N)ˣ ≃ (ZMod N)ˣ × (ZMod N)ˣ :=
            { toFun := fun p => (p.2, p.1 * p.2⁻¹)
              invFun := fun q => (q.2 * q.1, q.1)
              left_inv := fun p => by
                rcases p with ⟨u, v⟩
                ext <;> simp [mul_assoc]
              right_inv := fun q => by
                rcases q with ⟨v, w⟩
                ext <;> simp [mul_assoc] }
          refine Fintype.sum_equiv e _ _ (fun p => ?_)
          rcases p with ⟨u, v⟩
          have hχ : χ u = χ v * χ (u * v⁻¹) := by
            have hu : (u : ZMod N) = (v : ZMod N) * ((u * v⁻¹ : (ZMod N)ˣ) : ZMod N) := by
              have hu' : u = v * (u * v⁻¹) := by
                rw [mul_left_comm, mul_inv_cancel, mul_one]
              exact congrArg Units.val hu'
            conv_lhs => rw [hu]
            rw [map_mul, Units.val_mul]
          dsimp [e]
          rw [hχ]
          ring
    _ = (∑ u : (ZMod N)ˣ, χ u * f u) * (∑ v : (ZMod N)ˣ, χ v * g v) := by
          rw [Fintype.sum_prod_type, Fintype.sum_mul_sum]

/-- Gauss-sum intertwining exposing the primitive Dirichlet character Fourier relation and
general multiplicative shift formula. -/
theorem dirichlet_dft_eq_inv_mul_gaussSum {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) (k : ZMod N) :
    ZMod.dft (χ : ZMod N → ℂ) k = χ⁻¹ (-k) * gaussSum χ ZMod.stdAddChar :=
  DirichletCharacter.IsPrimitive.fourierTransform_eq_inv_mul_gaussSum hχ k

theorem dirichlet_gaussSum_mulShift {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (a : (ZMod N)ˣ) :
    gaussSum χ (ZMod.stdAddChar.mulShift a) = χ⁻¹ a * gaussSum χ ZMod.stdAddChar :=
  gaussSum_mulShift_eq χ ZMod.stdAddChar a

/-- Gauss's three-product identity for complex multiplication is a bilinear arithmetic identity.
It is independent of the cyclotomic Gauss sums for multiplicative characters below. -/
theorem gauss_three_mul_complex (a b c d : ℝ) :
    ((a : ℂ) + b * Complex.I) * ((c : ℂ) + d * Complex.I) =
      (a * c - b * d : ℂ) +
        ((a + b) * (c + d) - a * c - b * d) * Complex.I := by
  apply Complex.ext
  · simp [Complex.mul_re, Complex.mul_im]
  · simp [Complex.mul_re, Complex.mul_im]
    ring

/-- Concrete `ZMod 3` quadratic character `χ₃(0) = 0, χ₃(1) = 1, χ₃(2) = -1`. -/
def legendreMod3 : DirichletCharacter ℂ 3 where
  toFun x := if x = 0 then 0 else if x = 1 then 1 else -1
  map_one' := by simp
  map_mul' x y := by
    have hZ3 : ∀ z : ZMod 3, z = 0 ∨ z = 1 ∨ z = 2 := by decide
    have h10 : ((1 : ZMod 3) = 0) = False := eq_false (by decide)
    have h20 : ((2 : ZMod 3) = 0) = False := eq_false (by decide)
    have h21 : ((2 : ZMod 3) = 1) = False := eq_false (by decide)
    have h22 : (2 : ZMod 3) * 2 = 1 := rfl
    rcases hZ3 x with rfl | rfl | rfl <;> rcases hZ3 y with rfl | rfl | rfl
    all_goals
      try rw [zero_mul]
      try rw [mul_zero]
      try rw [one_mul]
      try rw [mul_one]
      try rw [h22]
      simp only [h10, h20, h21, ↓reduceIte]
      norm_num
  map_nonunit' x hx := by
    have hZ3 : ∀ z : ZMod 3, z = 0 ∨ z = 1 ∨ z = 2 := by decide
    rcases hZ3 x with rfl | rfl | rfl
    · simp
    · exfalso; exact hx isUnit_one
    · exfalso
      have h2 : IsUnit (2 : ZMod 3) := ⟨⟨2, 2, by decide, by decide⟩, rfl⟩
      exact hx h2

/-- Explicit `ZMod 3` counterexample showing multiplicative Dirichlet characters do not diagonalize
additive cyclic convolution: for `χ = legendreMod3` and `f = g = δ₁`, LHS is `-1` while RHS is `1`. -/
theorem dirichlet_ne_additive_diag_witness :
    let f : ZMod 3 → ℂ := fun x => if x = 1 then 1 else 0
    ∑ x : ZMod 3, legendreMod3 x * cyclicConvolution f f x ≠
      (∑ x : ZMod 3, legendreMod3 x * f x) * (∑ x : ZMod 3, legendreMod3 x * f x) := by
  intro f heq
  have h10 : (1 : ZMod 3) ≠ 0 := by decide
  have h20 : (2 : ZMod 3) ≠ 0 := by decide
  have h21 : (2 : ZMod 3) ≠ 1 := by decide
  have h01 : (0 : ZMod 3) ≠ 1 := by decide
  have huniv : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  have h02mem : (0 : ZMod 3) ∉ ({1, 2} : Finset (ZMod 3)) := by decide
  have h12mem : (1 : ZMod 3) ∉ ({2} : Finset (ZMod 3)) := by decide
  have hsum : ∀ φ : ZMod 3 → ℂ, ∑ x : ZMod 3, φ x = φ 0 + φ 1 + φ 2 := by
    intro φ
    rw [huniv, Finset.sum_insert h02mem, Finset.sum_insert h12mem, Finset.sum_singleton]
    ring
  have hf0 : f 0 = 0 := by simp [f, h01]
  have hf1 : f 1 = 1 := by simp [f]
  have hf2 : f 2 = 0 := by simp [f, h21]
  have hconv0 : cyclicConvolution f f 0 = 0 := by
    simp only [cyclicConvolution, hsum]
    rw [show (0 : ZMod 3) - 0 = 0 from rfl, show (0 : ZMod 3) - 1 = 2 from rfl,
      show (0 : ZMod 3) - 2 = 1 from rfl]
    simp [hf0, hf1, hf2]
  have hconv1 : cyclicConvolution f f 1 = 0 := by
    simp only [cyclicConvolution, hsum]
    rw [show (1 : ZMod 3) - 0 = 1 from rfl, show (1 : ZMod 3) - 1 = 0 from rfl,
      show (1 : ZMod 3) - 2 = 2 from rfl]
    simp [hf0, hf1, hf2]
  have hconv2 : cyclicConvolution f f 2 = 1 := by
    simp only [cyclicConvolution, hsum]
    rw [show (2 : ZMod 3) - 0 = 2 from rfl, show (2 : ZMod 3) - 1 = 1 from rfl,
      show (2 : ZMod 3) - 2 = 0 from rfl]
    simp [hf0, hf1, hf2]
  have hleg0 : legendreMod3 0 = 0 := by
    change (if (0 : ZMod 3) = 0 then (0 : ℂ) else if (0 : ZMod 3) = 1 then 1 else -1) = 0
    simp
  have hleg1 : legendreMod3 1 = 1 := by
    change (if (1 : ZMod 3) = 0 then (0 : ℂ) else if (1 : ZMod 3) = 1 then 1 else -1) = 1
    simp [h10]
  have hleg2 : legendreMod3 2 = -1 := by
    change (if (2 : ZMod 3) = 0 then (0 : ℂ) else if (2 : ZMod 3) = 1 then 1 else -1) = -1
    simp [h20, h21]
  rw [hsum, hsum] at heq
  rw [hleg0, hleg1, hleg2, hconv0, hconv1, hconv2, hf0, hf1, hf2] at heq
  norm_num at heq

/-! ## 5. Formal Refutations of False Unification Bridges -/

/-- Sign-stability separation for upper half-plane theta kernels (`Im τ > 0`, `r > 0`):
`exp (+i π τ r)` strictly decays (`‖·‖ < 1`), whereas `exp (-i π τ r)` strictly blows up
(`1 < ‖·‖`). -/
theorem thetaKernel_norm_decay_vs_explosion (τ : ℂ) (hτ : 0 < τ.im) (r : ℝ) (hr : 0 < r) :
    ‖Complex.exp (Complex.I * Real.pi * τ * r)‖ < 1 ∧
      1 < ‖Complex.exp (-Complex.I * Real.pi * τ * r)‖ := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpos : 0 < Real.pi * τ.im * r := mul_pos (mul_pos hpi hτ) hr
  have hre1 : (Complex.I * Real.pi * τ * r).re = -(Real.pi * τ.im * r) := by
    simp [Complex.mul_re]
  have hre2 : (-Complex.I * Real.pi * τ * r).re = Real.pi * τ.im * r := by
    simp [Complex.mul_re]
  rw [Complex.norm_exp, Complex.norm_exp, hre1, hre2, Real.exp_lt_one_iff, Real.one_lt_exp_iff]
  exact ⟨neg_lt_zero.mpr hpos, hpos⟩

/-- Even-lattice `T`-invariance triviality: on any even lattice (`‖x‖² = 2 m`), the modular
`T : τ ↦ τ + 1` factor `exp(i π ‖x‖²)` equals `1` identically, imparting zero chirp phase. -/
theorem even_lattice_T_phase_trivial (m : ℤ) :
    Complex.exp (Complex.I * Real.pi * ((2 * m : ℤ) : ℂ)) = 1 := by
  have harg : Complex.I * Real.pi * ((2 * m : ℤ) : ℂ) =
      (m : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [harg]
  exact Complex.exp_int_mul_two_pi_mul_I m

/-- Sylvester clock–shift algebra coincides with Clifford anticommutation `Z X = -X Z` if and
only if `N = 2` (never for `N ≥ 3` or any odd prime modulus). -/
theorem hwClock_hwShift_anticomm_iff (N : ℕ) [NeZero N] (hN : 2 ≤ N) :
    hwClock N * hwShift N = -(hwShift N * hwClock N) ↔ N = 2 := by
  constructor
  · intro heq
    rw [hwClock_mul_hwShift N] at heq
    have h10 : (hwShift N * hwClock N) (1 : ZMod N) 0 = 1 := by
      simp [Matrix.mul_apply, hwShift, hwClock]
    have hneg : (ZMod.stdAddChar (1 : ZMod N) : ℂ) = -1 := by
      have hconc := congrArg (fun M : Matrix (ZMod N) (ZMod N) ℂ => M 1 0) heq
      simpa [Matrix.smul_apply, smul_eq_mul, h10] using hconc
    have hsq : ZMod.stdAddChar (2 : ZMod N) = 1 := by
      rw [show (2 : ZMod N) = 1 + 1 by norm_num, AddChar.map_add_eq_mul, hneg]
      norm_num
    have h2 : (2 : ZMod N) = 0 := by
      apply ZMod.injective_stdAddChar
      rw [hsq, AddChar.map_zero_eq_one]
    have hdvd : N ∣ 2 := by
      have h2nat : ((2 : ℕ) : ZMod N) = 0 := by simpa using h2
      exact (ZMod.natCast_eq_zero_iff 2 N).mp h2nat
    have hle : N ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    exact Nat.le_antisymm hle hN
  · rintro rfl
    rw [hwClock_mul_hwShift 2]
    have hneg : (ZMod.stdAddChar (1 : ZMod 2) : ℂ) = -1 := by
      rw [show (1 : ZMod 2) = ((1 : ℤ) : ZMod 2) from rfl, ZMod.stdAddChar_coe,
        show (2 : ℂ) * Real.pi * Complex.I * ((1 : ℤ) : ℂ) / ((2 : ℕ) : ℂ) =
          Real.pi * Complex.I by push_cast; ring,
        Complex.exp_pi_mul_I]
    rw [hneg, neg_one_smul]

/-- Numeric totient inequality `2 < φ(p * q)` for distinct odd primes `p, q ≥ 3`.
This theorem proves only the inequality; it does not construct or count Galois automorphisms. -/
theorem two_lt_totient_mul_distinct_odd_primes {p q : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q) (hp3 : 3 ≤ p) (hq3 : 3 ≤ q) :
    2 < Nat.totient (p * q) := by
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
  rw [Nat.totient_mul hcop, Nat.totient_prime hp, Nat.totient_prime hq]
  have hp2 : 2 ≤ p - 1 := Nat.le_sub_one_of_lt
    (lt_of_lt_of_le (by decide : 2 < 3) hp3)
  have hq2 : 2 ≤ q - 1 := Nat.le_sub_one_of_lt
    (lt_of_lt_of_le (by decide : 2 < 3) hq3)
  nlinarith [hp2, hq2]

/-- For sixteen indexed natural-number factors each at least three, sixteen is
less than the product of the factors `pᵢ - 1`. For
odd prime moduli these factors are the local unit-group orders, but this
inequality alone asserts no CRT decomposition or Galois-group identification. -/
theorem sixteen_lt_product_of_local_factors
    (p : Fin 16 → ℕ) (hp3 : ∀ i, 3 ≤ p i) :
    16 < ∏ i : Fin 16, (p i - 1) := by
  have hconst : (∏ _i : Fin 16, (2 : ℕ)) = 2 ^ 16 := by simp
  calc
    16 < 2 ^ 16 := by norm_num
    _ = ∏ _i : Fin 16, (2 : ℕ) := hconst.symm
    _ ≤ ∏ i : Fin 16, (p i - 1) := by
      refine Finset.prod_le_prod (N := ℕ) ?_
      intro i _
      have hi := hp3 i
      omega

end InfoGeometry.Canonical.OzakiCRTDFTHeisenbergGaussBridge
