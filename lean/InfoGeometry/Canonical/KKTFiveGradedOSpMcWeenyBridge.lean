/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Algebra.Star.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic

set_option autoImplicit false

/-!
# 5-Graded KKT Para-Kähler Polarization, Peirce Double-Bracket Flow, and OSp/Cayley/McWeeny Compatibility

General, division-minimal, zero-`sorry` Lean 4 theorems formalizing:

1. **5-Graded KKT Para-Kähler Polarization:**
   For any `ad_H`-invariant bilinear pairing `B` over a ring with `NoZeroSMulDivisors ℤ K`:
   - Pairs with grade sum `i + j ≠ 0` vanish identically.
   - `g₋ = g₋₂ ⊕ g₋₁` and `g₊ = g₊₁ ⊕ g₊₂` are isotropic (bi-Lagrangian para-Kähler foliations).
   - The little group `g₀` is `B`-orthogonal to the tangent space `m = g₋ ⊕ g₊`.
   - For `Matrix n n K` with even grading involution `Γ` commuting with `H_gr`, the supertrace
     pairing `B X Y = tr (Γ * X * Y)` is `ad_{H_gr}`-invariant.

2. **Peirce `ad_P³ = ad_P` & Double-Bracket Transversality to Little Group `g₀`:**
   Over any associative ring `R` and any idempotent `P² = P`:
   - `[P, [P, X]] = P X (1 - P) + (1 - P) X P` (Peirce off-diagonal projector).
   - `[P, [P, [P, X]]] = [P, X]`.
   - `[P, X] = 0 ⟹ [P, [P, X]] = 0` (annihilates the little group / centralizer `g₀`).
   - On `m`, `ad_P² = id_m`.
   - `tr (Γ * Y * [P, [P, X]]) = 0` for all `Y` in the little group (`P Y = Y P`) and even `Γ`.

3. **Orthosymplectic / `J`-Metric Compatibility (any `StarRing R`, covering `U(p,q)`, `O(p,q)`, `Sp(2n)`, `OSp(2n|2m)`):**
   - `commutator_isJSkewAdjoint`: `J`-self-adjoint `P, H ⟹ Ω = [P, H]` is `J`-skew-adjoint.
   - `adSkew_preserves_isJAdjoint` & `adSkew_iter_preserves_isJAdjoint`: every nested BCH commutator
     `ad_Ω^k(P)` preserves `J`-self-adjointness.
   - `cayley_isJIsometry`: `U = (1 - Ω)⁻¹ (1 + Ω)` satisfies `star U * J * U = J`.
   - `cayley_conjugation_preserves_idempotent_and_JAdjoint`: `U P U⁻¹` preserves `P² = P` and `J`-self-adjointness.
   - `mcweeny_preserves_isJAdjoint`, `mcweeny_commutes_with_little_group`, and
     `mcweeny_quadratic_defect_identity`.

Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.
-/

namespace InfoGeometry.Canonical.KKTFiveGradedOSpMcWeenyBridge

/-! ## 1. 5-Graded KKT Para-Kähler Polarization -/

section FiveGraded

variable {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V] [NoZeroSMulDivisors ℤ K]

/-- Any `ad_H`-invariant bilinear pairing vanishes on weight pairs with `i + j ≠ 0`. -/
theorem fiveGraded_pairing_zero_of_sum_ne_zero
    (B : V →ₗ[K] V →ₗ[K] K) (adH : V →ₗ[K] V)
    (hinv : ∀ x y : V, B (adH x) y + B x (adH y) = 0)
    {x y : V} {i j : ℤ}
    (hx : adH x = (i : K) • x)
    (hy : adH y = (j : K) • y)
    (hne : i + j ≠ 0) :
    B x y = 0 := by
  have h := hinv x y
  rw [hx, hy, map_smul, LinearMap.smul_apply, map_smul] at h
  have hcomb : ((i + j : ℤ) : K) • B x y = 0 := by
    rw [Int.cast_add, add_smul]
    exact h
  have hcomb_z : (i + j) • B x y = 0 := by
    simpa [zsmul_eq_mul, smul_eq_mul] using hcomb
  exact (smul_eq_zero.mp hcomb_z).resolve_left hne

/-- Left-chiral / particle foliation `g₋ = g₋₂ ⊕ g₋₁` is `B`-isotropic (Lagrangian). -/
theorem kkt_paraKahler_gMinus_isotropic
    (B : V →ₗ[K] V →ₗ[K] K) (adH : V →ₗ[K] V)
    (hinv : ∀ x y : V, B (adH x) y + B x (adH y) = 0)
    {x2 x1 y2 y1 : V}
    (hx2 : adH x2 = ((-2 : ℤ) : K) • x2)
    (hx1 : adH x1 = ((-1 : ℤ) : K) • x1)
    (hy2 : adH y2 = ((-2 : ℤ) : K) • y2)
    (hy1 : adH y1 = ((-1 : ℤ) : K) • y1) :
    B (x2 + x1) (y2 + y1) = 0 := by
  have h22 := fiveGraded_pairing_zero_of_sum_ne_zero B adH hinv hx2 hy2 (by decide)
  have h21 := fiveGraded_pairing_zero_of_sum_ne_zero B adH hinv hx2 hy1 (by decide)
  have h12 := fiveGraded_pairing_zero_of_sum_ne_zero B adH hinv hx1 hy2 (by decide)
  have h11 := fiveGraded_pairing_zero_of_sum_ne_zero B adH hinv hx1 hy1 (by decide)
  simp [map_add, LinearMap.add_apply, h22, h21, h12, h11]

/-- Right-chiral / hole foliation `g₊ = g₊₁ ⊕ g₊₂` is `B`-isotropic (Lagrangian). -/
theorem kkt_paraKahler_gPlus_isotropic
    (B : V →ₗ[K] V →ₗ[K] K) (adH : V →ₗ[K] V)
    (hinv : ∀ x y : V, B (adH x) y + B x (adH y) = 0)
    {x1 x2 y1 y2 : V}
    (hx1 : adH x1 = ((1 : ℤ) : K) • x1)
    (hx2 : adH x2 = ((2 : ℤ) : K) • x2)
    (hy1 : adH y1 = ((1 : ℤ) : K) • y1)
    (hy2 : adH y2 = ((2 : ℤ) : K) • y2) :
    B (x1 + x2) (y1 + y2) = 0 := by
  have h11 := fiveGraded_pairing_zero_of_sum_ne_zero B adH hinv hx1 hy1 (by decide)
  have h12 := fiveGraded_pairing_zero_of_sum_ne_zero B adH hinv hx1 hy2 (by decide)
  have h21 := fiveGraded_pairing_zero_of_sum_ne_zero B adH hinv hx2 hy1 (by decide)
  have h22 := fiveGraded_pairing_zero_of_sum_ne_zero B adH hinv hx2 hy2 (by decide)
  simp [map_add, LinearMap.add_apply, h11, h12, h21, h22]

/-- The little group `g₀` is `B`-orthogonal to the para-Kähler tangent space `m = g₋ ⊕ g₊`. -/
theorem kkt_g0_orthogonal_m
    (B : V →ₗ[K] V →ₗ[K] K) (adH : V →ₗ[K] V)
    (hinv : ∀ x y : V, B (adH x) y + B x (adH y) = 0)
    {x0 ym2 ym1 yp1 yp2 : V}
    (hx0 : adH x0 = ((0 : ℤ) : K) • x0)
    (hym2 : adH ym2 = ((-2 : ℤ) : K) • ym2)
    (hym1 : adH ym1 = ((-1 : ℤ) : K) • ym1)
    (hyp1 : adH yp1 = ((1 : ℤ) : K) • yp1)
    (hyp2 : adH yp2 = ((2 : ℤ) : K) • yp2) :
    B x0 (ym2 + ym1 + yp1 + yp2) = 0 := by
  have hm2 := fiveGraded_pairing_zero_of_sum_ne_zero B adH hinv hx0 hym2 (by decide)
  have hm1 := fiveGraded_pairing_zero_of_sum_ne_zero B adH hinv hx0 hym1 (by decide)
  have hp1 := fiveGraded_pairing_zero_of_sum_ne_zero B adH hinv hx0 hyp1 (by decide)
  have hp2 := fiveGraded_pairing_zero_of_sum_ne_zero B adH hinv hx0 hyp2 (by decide)
  simp [map_add, hm2, hm1, hp1, hp2]

omit [NoZeroSMulDivisors ℤ K] in
/-- Supertrace pairing `tr (Γ * X * Y)` is `ad_{H_gr}`-invariant whenever `Γ` commutes with `H_gr`. -/
theorem supertrace_adH_invariant {n : Type*} [Fintype n]
    (Γ H_gr X Y : Matrix n n K) (hcomm : Γ * H_gr = H_gr * Γ) :
    Matrix.trace (Γ * (H_gr * X - X * H_gr) * Y) +
    Matrix.trace (Γ * X * (H_gr * Y - Y * H_gr)) = 0 := by
  rw [← Matrix.trace_add]
  have hrew :
      Γ * (H_gr * X - X * H_gr) * Y + Γ * X * (H_gr * Y - Y * H_gr) =
      H_gr * (Γ * X * Y) - (Γ * X * Y) * H_gr := by
    calc
      Γ * (H_gr * X - X * H_gr) * Y + Γ * X * (H_gr * Y - Y * H_gr)
          = (Γ * H_gr) * X * Y - Γ * X * (H_gr * Y) + Γ * X * (H_gr * Y) - (Γ * X * Y) * H_gr := by
              noncomm_ring
      _ = H_gr * (Γ * X * Y) - (Γ * X * Y) * H_gr := by
              rw [hcomm]; noncomm_ring
  rw [hrew, Matrix.trace_sub, Matrix.trace_mul_comm H_gr (Γ * X * Y), sub_self]

end FiveGraded

/-! ## 2. Peirce `ad_P³ = ad_P` & Double-Bracket Transversality to Little Group `g₀` -/

section PeirceDoubleBracket

variable {R : Type*} [Ring R]

/-- Commutator `[A, B] = A * B - B * A`. -/
def lieComm (A B : R) : R := A * B - B * A

/-- Double bracket `[P, [P, X]]` equals the Peirce off-diagonal projection `P X Q + Q X P`. -/
theorem doubleBracket_eq_peirce_offdiag {P : R} (hP : P * P = P) (X : R) :
    lieComm P (lieComm P X) = P * X * (1 - P) + (1 - P) * X * P := by
  unfold lieComm
  calc
    P * (P * X - X * P) - (P * X - X * P) * P
        = (P * P) * X - P * X * P - P * X * P + X * (P * P) := by noncomm_ring
    _ = P * X - P * X * P - P * X * P + X * P := by rw [hP]
    _ = P * X * (1 - P) + (1 - P) * X * P := by noncomm_ring

/-- Peirce cubic identity `ad_P³ = ad_P` for any idempotent `P² = P`. -/
theorem adP_cube_eq_adP {P : R} (hP : P * P = P) (X : R) :
    lieComm P (lieComm P (lieComm P X)) = lieComm P X := by
  rw [doubleBracket_eq_peirce_offdiag hP (lieComm P X)]
  unfold lieComm
  calc
    P * (P * X - X * P) * (1 - P) + (1 - P) * (P * X - X * P) * P
        = (P * P) * X - (P * P) * X * P - P * X * (P - P * P)
          + (P - P * P) * X * P - X * (P * P) + P * X * (P * P) := by noncomm_ring
    _ = P * X - P * X * P - 0 + 0 - X * P + P * X * P := by rw [hP]; noncomm_ring
    _ = P * X - X * P := by noncomm_ring

/-- Double-bracket flow annihilates every element of Wigner's little group (`[P, X] = 0`). -/
theorem doubleBracket_annihilates_little_group {P X : R} (hcomm : lieComm P X = 0) :
    lieComm P (lieComm P X) = 0 := by
  rw [hcomm]
  simp [lieComm]

/-- On the para-Kähler tangent space `m = {X | X = P X Q + Q X P}`, `ad_P² = id_m`. -/
theorem doubleBracket_id_on_tangent {P X : R} (hP : P * P = P)
    (htan : X = P * X * (1 - P) + (1 - P) * X * P) :
    lieComm P (lieComm P X) = X := by
  rw [doubleBracket_eq_peirce_offdiag hP X, ← htan]

/-- Double-bracket tangent is supertrace-orthogonal to every element `Y` of the little group `g₀`. -/
theorem doubleBracket_supertrace_orthogonal_little_group
    {n K : Type*} [Fintype n] [DecidableEq n] [CommRing K]
    {Γ P Y X : Matrix n n K}
    (hP : P * P = P) (hΓP : Γ * P = P * Γ) (hPY : P * Y = Y * P) :
    Matrix.trace (Γ * Y * lieComm P (lieComm P X)) = 0 := by
  rw [doubleBracket_eq_peirce_offdiag hP X]
  have h1 : Matrix.trace (Γ * Y * (P * X * (1 - P))) = 0 := by
    have hcyc := Matrix.trace_mul_comm (Γ * Y * P * X) (1 - P)
    calc
      Matrix.trace (Γ * Y * (P * X * (1 - P)))
          = Matrix.trace ((Γ * Y * P * X) * (1 - P)) := by congr 1; noncomm_ring
      _ = Matrix.trace ((1 - P) * (Γ * Y * P * X)) := hcyc
      _ = Matrix.trace (((1 - P) * Γ * Y * P) * X) := by congr 1; noncomm_ring
      _ = 0 := by
          have hz : (1 - P) * Γ * Y * P = 0 := by
            calc
              (1 - P) * Γ * Y * P = (Γ - P * Γ) * Y * P := by noncomm_ring
              _ = (Γ - Γ * P) * Y * P := by rw [← hΓP]
              _ = Γ * (1 - P) * Y * P := by noncomm_ring
              _ = Γ * (Y - P * Y) * P := by noncomm_ring
              _ = Γ * (Y - Y * P) * P := by rw [hPY]
              _ = Γ * (Y * (P - P * P)) := by noncomm_ring
              _ = 0 := by rw [hP, sub_self, mul_zero, mul_zero]
          rw [hz, zero_mul, Matrix.trace_zero]
  have h2 : Matrix.trace (Γ * Y * ((1 - P) * X * P)) = 0 := by
    have hcyc := Matrix.trace_mul_comm (Γ * Y * (1 - P) * X) P
    calc
      Matrix.trace (Γ * Y * ((1 - P) * X * P))
          = Matrix.trace ((Γ * Y * (1 - P) * X) * P) := by congr 1; noncomm_ring
      _ = Matrix.trace (P * (Γ * Y * (1 - P) * X)) := hcyc
      _ = Matrix.trace ((P * Γ * Y * (1 - P)) * X) := by congr 1; noncomm_ring
      _ = 0 := by
          have hz : P * Γ * Y * (1 - P) = 0 := by
            calc
              P * Γ * Y * (1 - P) = Γ * (P * Y) * (1 - P) := by rw [← hΓP]; noncomm_ring
              _ = Γ * (Y * P) * (1 - P) := by rw [hPY]
              _ = Γ * (Y * (P - P * P)) := by noncomm_ring
              _ = 0 := by rw [hP, sub_self, mul_zero, mul_zero]
          rw [hz, zero_mul, Matrix.trace_zero]
  rw [mul_add, Matrix.trace_add, h1, h2, add_zero]

end PeirceDoubleBracket

/-! ## 3. Orthosymplectic / `J`-Metric Compatibility of BCH, Cayley, and McWeeny -/

section OSpCompatibility

variable {R : Type*} [Ring R] [StarRing R]

/-- `X` is `J`-self-adjoint (e.g. Hermitian, symmetric, or `OSp` even observable): `J X = X⋆ J`. -/
def IsJAdjoint (J X : R) : Prop := J * X = star X * J

/-- `Ω` is `J`-skew-adjoint (in Lie superalgebra `u(p,q)`, `so(p,q)`, `sp(2n)`, or `osp(2n|2m)`): `J Ω = -Ω⋆ J`. -/
def IsJSkewAdjoint (J Ω : R) : Prop := J * Ω = -(star Ω) * J

/-- Commutator of two `J`-self-adjoint operators is `J`-skew-adjoint. -/
theorem commutator_isJSkewAdjoint {J P H : R}
    (hP : IsJAdjoint J P) (hH : IsJAdjoint J H) :
    IsJSkewAdjoint J (lieComm P H) := by
  unfold IsJSkewAdjoint lieComm
  simp only [star_sub, star_mul]
  have h1 : J * (P * H) = star P * star H * J := by
    calc
      J * (P * H) = (J * P) * H := by noncomm_ring
      _ = star P * (J * H) := by rw [hP]; noncomm_ring
      _ = star P * star H * J := by rw [hH]; noncomm_ring
  have h2 : J * (H * P) = star H * star P * J := by
    calc
      J * (H * P) = (J * H) * P := by noncomm_ring
      _ = star H * (J * P) := by rw [hH]; noncomm_ring
      _ = star H * star P * J := by rw [hP]; noncomm_ring
  rw [mul_sub, h1, h2]
  noncomm_ring

/-- Adjoint action of a `J`-skew-adjoint generator preserves `J`-self-adjointness. -/
theorem adSkew_preserves_isJAdjoint {J Ω X : R}
    (hΩ : IsJSkewAdjoint J Ω) (hX : IsJAdjoint J X) :
    IsJAdjoint J (lieComm Ω X) := by
  unfold IsJAdjoint lieComm
  simp only [star_sub, star_mul]
  have h1 : J * (Ω * X) = -(star Ω) * star X * J := by
    calc
      J * (Ω * X) = (J * Ω) * X := by noncomm_ring
      _ = -(star Ω) * (J * X) := by rw [hΩ]; noncomm_ring
      _ = -(star Ω) * star X * J := by rw [hX]; noncomm_ring
  have h2 : J * (X * Ω) = -(star X) * star Ω * J := by
    calc
      J * (X * Ω) = (J * X) * Ω := by noncomm_ring
      _ = star X * (J * Ω) := by rw [hX]; noncomm_ring
      _ = -(star X) * star Ω * J := by rw [hΩ]; noncomm_ring
  rw [mul_sub, h1, h2]
  noncomm_ring

/-- Every iterated nested BCH commutator `ad_Ω^k(X)` preserves `J`-self-adjointness. -/
theorem adSkew_iter_preserves_isJAdjoint {J Ω X : R}
    (hΩ : IsJSkewAdjoint J Ω) (hX : IsJAdjoint J X) (k : ℕ) :
    IsJAdjoint J ((lieComm Ω)^[k] X) := by
  induction k with
  | zero => exact hX
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact adSkew_preserves_isJAdjoint hΩ ih

/-- Exact KKT Cayley rational chart preserves the `J`-metric: `U⋆ J U = J` for `U = (1 - Ω)⁻¹ (1 + Ω)`. -/
theorem cayley_isJIsometry {J Ω invM : R}
    (hΩ : IsJSkewAdjoint J Ω)
    (hL : invM * (1 - Ω) = 1)
    (hR : (1 - Ω) * invM = 1) :
    let U := invM * (1 + Ω)
    star U * J * U = J := by
  intro U
  have hcomm_p : (1 - Ω) * (1 + Ω) = (1 + Ω) * (1 - Ω) := by noncomm_ring
  have hcomm_inv : invM * (1 + Ω) = (1 + Ω) * invM := by
    calc
      invM * (1 + Ω) = invM * (1 + Ω) * ((1 - Ω) * invM) := by rw [hR, mul_one]
      _ = invM * ((1 + Ω) * (1 - Ω)) * invM := by noncomm_ring
      _ = invM * ((1 - Ω) * (1 + Ω)) * invM := by rw [← hcomm_p]
      _ = (invM * (1 - Ω)) * (1 + Ω) * invM := by noncomm_ring
      _ = (1 + Ω) * invM := by rw [hL, one_mul]
  have hstar_m : star (1 - Ω) * J = J * (1 + Ω) := by
    simp only [star_sub, star_one]
    calc
      (1 - star Ω) * J = J + (-(star Ω) * J) := by noncomm_ring
      _ = J + J * Ω := by rw [← hΩ]
      _ = J * (1 + Ω) := by noncomm_ring
  have hstar_p : star (1 + Ω) * J = J * (1 - Ω) := by
    simp only [star_add, star_one]
    calc
      (1 + star Ω) * J = J - (-(star Ω) * J) := by noncomm_ring
      _ = J - J * Ω := by rw [← hΩ]
      _ = J * (1 - Ω) := by noncomm_ring
  have hbal : star (1 - Ω) * J * (1 - Ω) = star (1 + Ω) * J * (1 + Ω) := by
    calc
      star (1 - Ω) * J * (1 - Ω) = J * ((1 + Ω) * (1 - Ω)) := by rw [hstar_m]; noncomm_ring
      _ = J * ((1 - Ω) * (1 + Ω)) := by rw [← hcomm_p]
      _ = star (1 + Ω) * J * (1 + Ω) := by rw [hstar_p]; noncomm_ring
  have hstar_inv_L : star invM * star (1 - Ω) = 1 := by
    rw [← star_mul, hR, star_one]
  calc
    star U * J * U
        = star ((1 + Ω) * invM) * J * ((1 + Ω) * invM) := by simp only [U, hcomm_inv]
    _ = star invM * (star (1 + Ω) * J * (1 + Ω)) * invM := by
          simp only [star_mul]; noncomm_ring
    _ = star invM * (star (1 - Ω) * J * (1 - Ω)) * invM := by rw [← hbal]
    _ = (star invM * star (1 - Ω)) * J * ((1 - Ω) * invM) := by noncomm_ring
    _ = J := by rw [hstar_inv_L, hR, one_mul, mul_one]

/-- Conjugation by any invertible `J`-isometry (`U⋆ J U = J`) preserves both `P² = P` and `J`-self-adjointness. -/
theorem cayley_conjugation_preserves_idempotent_and_JAdjoint
    {J P U Uinv : R}
    (hP : P * P = P) (hJP : IsJAdjoint J P)
    (hU : star U * J * U = J)
    (hL : Uinv * U = 1) (hR : U * Uinv = 1) :
    let P' := U * P * Uinv
    P' * P' = P' ∧ IsJAdjoint J P' := by
  intro P'
  refine ⟨?_, ?_⟩
  · calc
      (U * P * Uinv) * (U * P * Uinv)
          = U * P * (Uinv * U) * P * Uinv := by noncomm_ring
      _ = U * (P * P) * Uinv := by rw [hL]; noncomm_ring
      _ = U * P * Uinv := by rw [hP]
  · unfold IsJAdjoint
    have hJU : J * U = star Uinv * J := by
      have h1 : star Uinv * (star U * J * U) = star Uinv * J := by rw [hU]
      have h2 : star Uinv * star U = 1 := by rw [← star_mul, hR, star_one]
      calc
        J * U = (star Uinv * star U) * (J * U) := by rw [h2, one_mul]
        _ = star Uinv * (star U * J * U) := by noncomm_ring
        _ = star Uinv * J := h1
    have hJUinv : J * Uinv = star U * J := by
      calc
        J * Uinv = (star U * J * U) * Uinv := by rw [hU]
        _ = star U * J * (U * Uinv) := by noncomm_ring
        _ = star U * J := by rw [hR, mul_one]
    calc
      J * (U * P * Uinv)
          = (J * U) * P * Uinv := by noncomm_ring
      _ = star Uinv * (J * P) * Uinv := by rw [hJU]; noncomm_ring
      _ = star Uinv * star P * (J * Uinv) := by rw [hJP]; noncomm_ring
      _ = star Uinv * star P * star U * J := by rw [hJUinv]; noncomm_ring
      _ = star (U * P * Uinv) * J := by simp only [star_mul]; noncomm_ring

/-- McWeeny Jordan cubic retraction `M(P) = 3 P² - 2 P³`. -/
def mcweenyPurify (P : R) : R := 3 * (P * P) - 2 * (P * P * P)

/-- McWeeny retraction preserves `J`-self-adjointness (`OSp` / `U(p,q)` / `O(p,q)` / `Sp(2n)`). -/
theorem mcweeny_preserves_isJAdjoint {J P : R} (hJP : IsJAdjoint J P) :
    IsJAdjoint J (mcweenyPurify P) := by
  unfold IsJAdjoint mcweenyPurify
  have hP2 : J * (P * P) = star (P * P) * J := by
    simp only [star_mul]
    rw [← mul_assoc, hJP, mul_assoc, hJP, ← mul_assoc]
  have hP3 : J * (P * P * P) = star (P * P * P) * J := by
    calc
      J * (P * P * P) = (J * (P * P)) * P := by rw [← mul_assoc]
      _ = (star P * star P) * (J * P) := by
          rw [hP2]; simp only [star_mul, mul_assoc]
      _ = star (P * P * P) * J := by
          rw [hJP]; simp only [star_mul, mul_assoc]
  have hs3 : star (3 : R) = 3 := by
    rw [show (3 : R) = 1 + 1 + 1 by norm_num, star_add, star_add, star_one]
  have hs2 : star (2 : R) = 2 := by
    rw [show (2 : R) = 1 + 1 by norm_num, star_add, star_one]
  have hJ3 : J * (3 : R) = 3 * J := (Nat.cast_comm 3 J).symm
  have hJ2 : J * (2 : R) = 2 * J := (Nat.cast_comm 2 J).symm
  have hA : J * (3 * (P * P)) = (star (P * P) * 3) * J := by
    have hc : (3 : R) * star (P * P) = star (P * P) * 3 := Nat.cast_comm 3 (star (P * P))
    calc
      J * (3 * (P * P)) = (J * 3) * (P * P) := by rw [← mul_assoc]
      _ = 3 * (J * (P * P)) := by rw [hJ3, mul_assoc]
      _ = (3 * star (P * P)) * J := by rw [hP2, ← mul_assoc]
      _ = (star (P * P) * 3) * J := by rw [hc]
  have hB : J * (2 * (P * P * P)) = (star (P * P * P) * 2) * J := by
    have hc : (2 : R) * star (P * P * P) = star (P * P * P) * 2 := Nat.cast_comm 2 (star (P * P * P))
    calc
      J * (2 * (P * P * P)) = (J * 2) * (P * P * P) := by rw [← mul_assoc]
      _ = 2 * (J * (P * P * P)) := by rw [hJ2, mul_assoc]
      _ = (2 * star (P * P * P)) * J := by rw [hP3, ← mul_assoc]
      _ = (star (P * P * P) * 2) * J := by rw [hc]
  simp only [star_sub, star_mul, hs3, hs2]
  rw [mul_sub, hA, hB, ← sub_mul]
  simp only [star_mul]

/-- McWeeny retraction is equivariant with respect to every symmetry commuting with `P`. -/
theorem mcweeny_commutes_with_little_group {g P : R} (hg : g * P = P * g) :
    g * mcweenyPurify P = mcweenyPurify P * g := by
  unfold mcweenyPurify
  have h2 : g * (P * P) = (P * P) * g := by
    rw [← mul_assoc, hg, mul_assoc, hg, ← mul_assoc]
  have h3 : g * (P * P * P) = (P * P * P) * g := by
    calc
      g * (P * P * P) = (g * (P * P)) * P := by rw [← mul_assoc]
      _ = (P * P) * (g * P) := by rw [h2, mul_assoc]
      _ = (P * P * P) * g := by rw [hg, ← mul_assoc]
  have hc3 : g * (3 : R) = 3 * g := (Nat.cast_comm 3 g).symm
  have hc2 : g * (2 : R) = 2 * g := (Nat.cast_comm 2 g).symm
  calc
    g * (3 * (P * P) - 2 * (P * P * P))
        = (g * 3) * (P * P) - (g * 2) * (P * P * P) := by
            rw [mul_sub, mul_assoc g 3, mul_assoc g 2]
    _ = 3 * (g * (P * P)) - 2 * (g * (P * P * P)) := by rw [hc3, hc2, mul_assoc, mul_assoc]
    _ = 3 * ((P * P) * g) - 2 * ((P * P * P) * g) := by rw [h2, h3]
    _ = (3 * (P * P) - 2 * (P * P * P)) * g := by
            rw [sub_mul, ← mul_assoc 3, ← mul_assoc 2]

omit [StarRing R] in
/-- Exact quadratic idempotent defect contraction of McWeeny purification. -/
theorem mcweeny_quadratic_defect_identity (P : R) :
    let M := mcweenyPurify P
    let d := P * P - P
    M * M - M = d * d * (4 * (P * P) - 4 * P - 3) := by
  intro M d
  unfold M mcweenyPurify d
  noncomm_ring

omit [StarRing R] in
/-- **Klein–Erlangen Linear Operator Factorizations of McWeeny Purification:**
Over any associative ring `R`, `mcweenyPurify P = 3 * P² - 2 * P³` factors into
first-order operator products exposing the occupied (`1`), unoccupied (`0`),
Fermi horizon (`1/2`), and basin-of-attraction (`-1/2`, `3/2`) roots:
1. `mcweenyPurify P = P ^ 2 * (3 - 2 * P)`,
2. `1 - mcweenyPurify P = (1 - P) ^ 2 * (1 + 2 * P)`,
3. `mcweenyPurify P - P = P * (1 - P) * (2 * P - 1)`. -/
theorem mcweeny_linear_factorizations (P : R) :
    mcweenyPurify P = P ^ 2 * (3 - 2 * P) ∧
    1 - mcweenyPurify P = (1 - P) ^ 2 * (1 + 2 * P) ∧
    mcweenyPurify P - P = P * (1 - P) * (2 * P - 1) := by
  unfold mcweenyPurify
  refine ⟨?_, ?_, ?_⟩ <;> noncomm_ring

omit [StarRing R] in
/-- **Particle–Hole `ℤ₂` Involution Equivariance `M(1 - P) = 1 - M(P)`:**
In Felix Klein's Erlangen geometry, McWeeny purification commutes with the
particle–hole reflection `P ↦ 1 - P` across the Fermi separatrix `P = 1/2`. -/
theorem mcweeny_particle_hole_equivariant (P : R) :
    mcweenyPurify (1 - P) = 1 - mcweenyPurify P := by
  unfold mcweenyPurify
  noncomm_ring

omit [StarRing R] in
/-- **Ising / Spin Variable `S = 2P - 1` Odd Cubic Form & Contraction:**
Transforming to the spin variable `S = 2 * P - 1` (`S² = 1` on projectors) puts
McWeeny purification into the `ℤ₂`-odd cubic form `2 * (2 * M(P) - 1) = 3 * S - S ^ 3`
with quadratic defect contraction `(3 * S - S ^ 3) ^ 2 - 4 = (S ^ 2 - 1) ^ 2 * (S ^ 2 - 4)`. -/
theorem mcweeny_ising_odd_cubic (P : R) :
    let S := 2 * P - 1
    2 * (2 * mcweenyPurify P - 1) = 3 * S - S ^ 3 ∧
    (3 * S - S ^ 3) ^ 2 - 4 = (S ^ 2 - 1) ^ 2 * (S ^ 2 - 4) := by
  intro S
  dsimp [S, mcweenyPurify]
  refine ⟨by noncomm_ring, ?_⟩
  noncomm_ring
  simp only [zsmul_eq_mul, Int.cast_ofNat, Int.cast_neg, Int.cast_one, mul_one, neg_mul, one_mul]
  abel

end OSpCompatibility

/-! ## 4. Riemann Critical-Line & Critical-Strip Polarization -/

section McWeenyRiemannCriticalLine

/-- **Complex Functional-Equation Reflection Symmetry `M(1 - s) = 1 - M(s)`:**
Over `ℂ`, McWeeny purification commutes with the Riemann functional-equation reflection
`s ↦ 1 - s` across the critical line `Re(s) = 1/2`. -/
theorem mcweeny_complex_reflection_symmetry (s : ℂ) :
    mcweenyPurify (1 - s) = 1 - mcweenyPurify s :=
  mcweeny_particle_hole_equivariant s

/-- **Riemann Critical-Line Invariance Identity:**
For any `t : ℝ` on the critical line `s = 1/2 + i * t`, McWeeny purification maps `s`
strictly back onto the critical line with imaginary coordinate expanded by `3/2 * t + 2 * t^3`. -/
theorem mcweeny_riemann_critical_line_invariance (t : ℝ) :
    mcweenyPurify ((1 / 2 : ℂ) + Complex.I * (t : ℂ)) =
      (1 / 2 : ℂ) + Complex.I * (((3 / 2 : ℝ) * t + 2 * t ^ 3 : ℝ) : ℂ) := by
  apply Complex.ext
  · simp [mcweenyPurify, pow_three]
    ring
  · simp [mcweenyPurify, pow_three]
    ring

/-- **Exact Critical-Line Real-Part Preservation & Imaginary Expansion:**
For `s = 1/2 + i * t`:
1. `(mcweenyPurify s).re = 1 / 2`,
2. `(mcweenyPurify s).im = (3 / 2) * t + 2 * t ^ 3`. -/
theorem mcweeny_riemann_critical_line_re_im (t : ℝ) :
    (mcweenyPurify ((1 / 2 : ℂ) + Complex.I * (t : ℂ))).re = 1 / 2 ∧
    (mcweenyPurify ((1 / 2 : ℂ) + Complex.I * (t : ℂ))).im = (3 / 2 : ℝ) * t + 2 * t ^ 3 := by
  rw [mcweeny_riemann_critical_line_invariance]
  simp [← Complex.ofReal_pow]

/-- **Off-Line Basin Polarization Identity:**
For any `s = σ + i * t` (`σ, t : ℝ`), the real-part displacement of `mcweenyPurify s`
from `Re(s) = 1/2` satisfies
`(mcweenyPurify (σ + i * t)).re - 1/2 = (σ - 1/2) * (3 / 2 + 6 * t ^ 2 - 2 * (σ - 1/2) ^ 2)`. -/
theorem mcweeny_offline_basin_polarization (σ t : ℝ) :
    (mcweenyPurify ((σ : ℂ) + Complex.I * (t : ℂ))).re - 1 / 2 =
      (σ - 1 / 2) * (3 / 2 + 6 * t ^ 2 - 2 * (σ - 1 / 2) ^ 2) := by
  simp [mcweenyPurify]
  ring

/-- **Critical-Strip Off-Line Repulsion & Polarization:**
For any `s = σ + i * t` inside the critical strip `0 ≤ σ ∧ σ ≤ 1`:
1. `1 ≤ 3 / 2 + 6 * t ^ 2 - 2 * (σ - 1 / 2) ^ 2`,
2. If `0 < σ < 1 / 2`, then `(mcweenyPurify s).re < σ`,
3. If `1 / 2 < σ < 1`, then `σ < (mcweenyPurify s).re`. -/
theorem mcweeny_critical_strip_polarization (σ t : ℝ) (h0 : 0 ≤ σ) (h1 : σ ≤ 1) :
    (1 : ℝ) ≤ 3 / 2 + 6 * t ^ 2 - 2 * (σ - 1 / 2) ^ 2 ∧
    (0 < σ → σ < 1 / 2 → (mcweenyPurify ((σ : ℂ) + Complex.I * (t : ℂ))).re < σ) ∧
    (1 / 2 < σ → σ < 1 → σ < (mcweenyPurify ((σ : ℂ) + Complex.I * (t : ℂ))).re) := by
  have hsq : (σ - 1 / 2) ^ 2 ≤ 1 / 4 := by nlinarith
  have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
  have hfac : (1 : ℝ) ≤ 3 / 2 + 6 * t ^ 2 - 2 * (σ - 1 / 2) ^ 2 := by linarith
  have hpol := mcweeny_offline_basin_polarization σ t
  refine ⟨hfac, ?_, ?_⟩
  · intro hpos hlt
    have hsq_lt : (σ - 1 / 2) ^ 2 < 1 / 4 := by nlinarith
    have hfac_gt : 1 < 3 / 2 + 6 * t ^ 2 - 2 * (σ - 1 / 2) ^ 2 := by linarith
    have hneg : σ - 1 / 2 < 0 := by linarith
    nlinarith
  · intro hgt hlt1
    have hsq_lt : (σ - 1 / 2) ^ 2 < 1 / 4 := by nlinarith
    have hfac_gt : 1 < 3 / 2 + 6 * t ^ 2 - 2 * (σ - 1 / 2) ^ 2 := by linarith
    have hpos : 0 < σ - 1 / 2 := by linarith
    nlinarith

/-- **Critical-Strip Sign-Separation & Conjugate-Pair Repulsion:**
For any `s = σ + i * t` in the critical strip `0 ≤ σ ∧ σ ≤ 1`:
1. Strict sign preservation across `Re(s) = 1/2` on the open critical strip `(0, 1)`,
2. Conjugate-pair separation non-contraction `|σ - (1 - σ)| ≤ |(mcweenyPurify s).re - (mcweenyPurify s').re|`. -/
theorem mcweeny_critical_strip_sign_separation (σ t : ℝ) (h0 : 0 ≤ σ) (h1 : σ ≤ 1) :
    ((0 < σ → σ < 1 / 2 →
        (mcweenyPurify ((σ : ℂ) + Complex.I * (t : ℂ))).re < σ ∧
        (mcweenyPurify ((σ : ℂ) + Complex.I * (t : ℂ))).re < 1 / 2) ∧
     (σ = 1 / 2 →
        (mcweenyPurify ((σ : ℂ) + Complex.I * (t : ℂ))).re = 1 / 2) ∧
     (1 / 2 < σ → σ < 1 →
        1 / 2 < (mcweenyPurify ((σ : ℂ) + Complex.I * (t : ℂ))).re ∧
        σ < (mcweenyPurify ((σ : ℂ) + Complex.I * (t : ℂ))).re)) ∧
    |σ - (1 - σ)| ≤
      |(mcweenyPurify ((σ : ℂ) + Complex.I * (t : ℂ))).re -
       (mcweenyPurify (((1 - σ : ℝ) : ℂ) + Complex.I * (t : ℂ))).re| := by
  have ⟨hfac, hleft, hright⟩ := mcweeny_critical_strip_polarization σ t h0 h1
  have hpol1 := mcweeny_offline_basin_polarization σ t
  have hpol2 := mcweeny_offline_basin_polarization (1 - σ) t
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro hpos hlt
    have h1' := hleft hpos hlt
    exact ⟨h1', lt_trans h1' hlt⟩
  · rintro rfl
    simpa using (mcweeny_riemann_critical_line_re_im t).1
  · intro hgt hlt1
    have h1' := hright hgt hlt1
    exact ⟨lt_trans hgt h1', h1'⟩
  · have hdiff_eq :
        (mcweenyPurify ((σ : ℂ) + Complex.I * (t : ℂ))).re -
        (mcweenyPurify (((1 - σ : ℝ) : ℂ) + Complex.I * (t : ℂ))).re =
          (σ - (1 - σ)) * (3 / 2 + 6 * t ^ 2 - 2 * (σ - 1 / 2) ^ 2) := by
      have hsq_symm : ((1 - σ) - 1 / 2) ^ 2 = (σ - 1 / 2) ^ 2 := by ring
      rw [hsq_symm] at hpol2
      linarith
    rw [hdiff_eq, abs_mul,
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ 3 / 2 + 6 * t ^ 2 - 2 * (σ - 1 / 2) ^ 2)]
    have habs_nonneg : 0 ≤ |σ - (1 - σ)| := abs_nonneg _
    nlinarith

end McWeenyRiemannCriticalLine

/-! ## 4. Master Bundle -/

/-- Unified 5-graded KKT / para-Kähler / Peirce / `OSp` / Cayley / McWeeny theorem bundle. -/
theorem kkt_five_graded_osp_mcweeny_bridge
    {R : Type*} [Ring R] [StarRing R]
    {J P H X Ω invM g : R}
    (hP : P * P = P)
    (hJP : IsJAdjoint J P)
    (hJH : IsJAdjoint J H)
    (hΩ : IsJSkewAdjoint J Ω)
    (hL : invM * (1 - Ω) = 1)
    (hR : (1 - Ω) * invM = 1)
    (hg : g * P = P * g) :
    lieComm P (lieComm P X) = P * X * (1 - P) + (1 - P) * X * P ∧
    lieComm P (lieComm P (lieComm P X)) = lieComm P X ∧
    IsJSkewAdjoint J (lieComm P H) ∧
    (∀ k : ℕ, IsJAdjoint J ((lieComm (lieComm P H))^[k] P)) ∧
    star (invM * (1 + Ω)) * J * (invM * (1 + Ω)) = J ∧
    IsJAdjoint J (mcweenyPurify P) ∧
    g * mcweenyPurify P = mcweenyPurify P * g ∧
    mcweenyPurify P * mcweenyPurify P - mcweenyPurify P =
      (P * P - P) * (P * P - P) * (4 * (P * P) - 4 * P - 3) := by
  have hskew : IsJSkewAdjoint J (lieComm P H) := commutator_isJSkewAdjoint hJP hJH
  exact ⟨
    doubleBracket_eq_peirce_offdiag hP X,
    adP_cube_eq_adP hP X,
    hskew,
    fun k => adSkew_iter_preserves_isJAdjoint hskew hJP k,
    cayley_isJIsometry hΩ hL hR,
    mcweeny_preserves_isJAdjoint hJP,
    mcweeny_commutes_with_little_group hg,
    mcweeny_quadratic_defect_identity P,
  ⟩

end InfoGeometry.Canonical.KKTFiveGradedOSpMcWeenyBridge
