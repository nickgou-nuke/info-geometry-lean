/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Arithmetic.IntegralDeterminantalIdeal
import Mathlib.LinearAlgebra.FreeModule.Int

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Arithmetic.SmithAdelicSynthesisHeight
open IntegralDeterminantalIdeal
open scoped BigOperators
variable {m n : Type*}

/-- Total logarithmic height of a nonzero natural index. Always pair
this with a nonzero certificate when interpreting it as information loss. -/
def height (d : ℕ) : ℝ := Real.log (d : ℝ)
def localLoss (d p : ℕ) : ℕ := d.factorization p
def primeBudget (d : ℕ) : ℝ :=
  d.factorization.sum fun p e => (e : ℝ)*Real.log (p : ℝ)

theorem height_primeBudget (d : ℕ) : height d=primeBudget d :=
  Real.log_nat_eq_sum_factorization d

theorem height_mul (a b : ℕ) (ha : a≠0) (hb : b≠0) :
    height (a*b)=height a+height b := by
  unfold height
  rw [Nat.cast_mul,Real.log_mul (by exact_mod_cast ha) (by exact_mod_cast hb)]

theorem localLoss_mul (a b p : ℕ) (ha : a≠0) (hb : b≠0) :
    localLoss (a*b) p=localLoss a p+localLoss b p := by
  simp [localLoss,Nat.factorization_mul ha hb]

theorem localLoss_prod {I : Type*} [Fintype I] (d : I → ℕ) (hd : ∀ i,d i≠0) (p : ℕ) :
    localLoss (∏ i,d i) p=∑ i,localLoss (d i) p := by
  classical
  unfold localLoss
  rw [Nat.factorization_prod (fun i _ => hd i)]
  simp

theorem height_nonnegative (d : ℕ) : 0≤height d := Real.log_natCast_nonneg d

def minorHeight (A : Matrix m n ℤ) (k : ℕ) : ℝ := height (divisor A k)
def minorLoss (A : Matrix m n ℤ) (k p : ℕ) : ℕ := localLoss (divisor A k) p

theorem minorHeight_primeBudget (A : Matrix m n ℤ) (k : ℕ) :
    minorHeight A k=primeBudget (divisor A k) := height_primeBudget _

theorem minorLoss_mono (A : Matrix m n ℤ) (k p : ℕ)
    (h₁ : divisor A k≠0) (h₂ : divisor A (k+1)≠0) :
    minorLoss A k p≤minorLoss A (k+1) p := by
  exact (Nat.factorization_le_iff_dvd h₁ h₂).mpr (divisor_chain A k) p

/-- The arithmetic loss is detectable directly by reduction of all
minors modulo the integer modulus. No rank theorem is assumed. -/
theorem minors_modulus_iff (A : Matrix m n ℤ) (k q : ℕ) :
    (∀ (r : Fin k → m) (c : Fin k → n),
      ((A.map (Int.castRingHom (ZMod q))).submatrix r c).det=0) ↔
      q ∣ divisor A k := by
  rw [all_minors_zero_iff_ideal_le_ker]
  let J := determinantalIdeal A k
  let g : ℤ := Submodule.IsPrincipal.generator J
  change J ≤ RingHom.ker (Int.castRingHom (ZMod q)) ↔ q ∣ g.natAbs
  rw [← Ideal.span_singleton_generator J,Ideal.span_le]
  constructor
  · intro h
    have hg : (g : ZMod q)=0 := h (by simp [g] : g ∈ ({Submodule.IsPrincipal.generator J} : Set ℤ))
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd g q).mp hg
    simpa using (Int.natAbs_dvd_natAbs.mpr hd)
  · intro h z hz
    have he : z=g := by simpa [g] using hz
    subst z
    change (g : ZMod q)=0
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd g q).mpr
    apply Int.natAbs_dvd_natAbs.mp
    simpa using h

/-- At every prime p, the valuation is the exact threshold for
vanishing of every k-minor modulo p^e, provided the divisor is nonzero. -/
theorem primePower_minor_threshold (A : Matrix m n ℤ) (k p e : ℕ)
    (hp : Nat.Prime p) (hD : divisor A k≠0) :
    (∀ (r : Fin k → m) (c : Fin k → n),
      ((A.map (Int.castRingHom (ZMod (p^e)))).submatrix r c).det=0) ↔
      e≤minorLoss A k p := by
  rw [minors_modulus_iff]
  exact hp.pow_dvd_iff_le_factorization hD

/-- Valuation increment of the successive quotient of nonzero
determinantal divisors, i.e. the Smith factor valuation. -/
def smithJump (A : Matrix m n ℤ) (k p : ℕ) : ℕ :=
  minorLoss A (k+1) p-minorLoss A k p

theorem smithJump_add (A : Matrix m n ℤ) (k p : ℕ)
    (h₁ : divisor A k≠0) (h₂ : divisor A (k+1)≠0) :
    minorLoss A k p+smithJump A k p=minorLoss A (k+1) p := by
  unfold smithJump
  have h := minorLoss_mono A k p h₁ h₂
  omega

theorem smith_factor_valuation (A : Matrix m n ℤ) (k p d : ℕ)
    (hd : d≠0) (h₁ : divisor A k≠0)
    (he : divisor A (k+1)=divisor A k*d) :
    smithJump A k p=localLoss d p := by
  unfold smithJump minorLoss
  rw [he,localLoss_mul _ _ _ h₁ hd]
  omega

theorem minorHeight_equiv [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℤ) (U U' : Matrix m m ℤ) (V V' : Matrix n n ℤ)
    (hU : U'*U=1) (hV : V*V'=1) (k : ℕ) :
    minorHeight (U*A*V) k=minorHeight A k := by
  unfold minorHeight divisor
  rw [ideal_right_equiv V V' hV,ideal_left_equiv U U' hU]

theorem minorLoss_equiv [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℤ) (U U' : Matrix m m ℤ) (V V' : Matrix n n ℤ)
    (hU : U'*U=1) (hV : V*V'=1) (k p : ℕ) :
    minorLoss (U*A*V) k p=minorLoss A k p := by
  unfold minorLoss divisor
  rw [ideal_right_equiv V V' hV,ideal_left_equiv U U' hU]

/-- Reuse the native Smith-form submodule and its finite-index theorem,
not a new axiom of Smith existence. The equality of ranks is explicit. -/
theorem native_smith_index {ι M : Type*} [Fintype ι] [AddCommGroup M]
    [Module ℤ M] {N : Submodule ℤ M} {r : ℕ}
    (S : Module.Basis.SmithNormalForm N ι r) (hr : r=Fintype.card ι) :
    N.toAddSubgroup.index =
      ∏ i : Fin r, (Ideal.span ({S.a i} : Set ℤ)).toAddSubgroup.index := by
  rw [S.toAddSubgroup_index_eq_ite,if_pos hr]

theorem native_smith_index_height {ι M : Type*} [Fintype ι] [AddCommGroup M]
    [Module ℤ M] {N : Submodule ℤ M} {r : ℕ}
    (S : Module.Basis.SmithNormalForm N ι r) (hr : r=Fintype.card ι) :
    height N.toAddSubgroup.index =
      primeBudget (∏ i : Fin r, (Ideal.span ({S.a i} : Set ℤ)).toAddSubgroup.index) := by
  rw [native_smith_index S hr,height_primeBudget]

end InfoGeometry.Arithmetic.SmithAdelicSynthesisHeight
