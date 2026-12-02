import InfoGeometry.Canonical.CurrentSugawaraBridge
import InfoGeometry.Canonical.SuperchargeCARCCRBridge
import InfoGeometry.External.Virasoro.CentralChargeCalc
import Mathlib.Tactic

/-!
# SUSY central-charge bookkeeping and `N = 1` super-Virasoro cocycle identities

This file provides:

* channel-counting central charges (`c = 4`, `c = 8`, `c = 12`) in integer `2c` units;
* finite-dimensional `N = 1` supersymmetric BPS positivity (`H = Qᴴ Q + Q Qᴴ ≥ 0`) and
  zero-energy saturation iff `Q ψ = 0 ∧ Qᴴ ψ = 0`;
* exact `N = 1` Neveu--Schwarz super-Virasoro central extension cocycles
  (`virasoroCentral`, `superVirasoroCentral`), skew-symmetry/symmetry, and the
  `(L, L, L)` and `(L, G, G)` central super-Jacobi compatibility identities.
-/

namespace VirasoroProject.Extensions.SUSYCentralChargeBridge

open Matrix

/-- Twice the central charge of `n` real chiral Majorana channels. -/
def twiceCentralMajorana (n : Nat) : Int :=
  Int.ofNat n

/-- Twice the central charge of `n` bosonic current/free-boson channels. -/
def twiceCentralBoson (n : Nat) : Int :=
  2 * Int.ofNat n

/-- Twice the central charge of `n` free `N = 1` boson-Majorana multiplets. -/
def twiceCentralN1Multiplet (n : Nat) : Int :=
  twiceCentralMajorana n + twiceCentralBoson n

/-- `8` Majoranas have `c = 4`, stored as `2c = 8`. -/
theorem c4_is_eight_majoranas :
    twiceCentralMajorana 8 = 8 := by
  norm_num [twiceCentralMajorana]

/-- `8` bosonic currents/free bosons have `c = 8`, stored as `2c = 16`. -/
theorem c8_is_eight_bosons :
    twiceCentralBoson 8 = 16 := by
  norm_num [twiceCentralBoson]

/-- `8` free `N = 1` multiplets have total `c = 12`, stored as `2c = 24`. -/
theorem eight_N1_multiplets_have_c12 :
    twiceCentralN1Multiplet 8 = 24 := by
  norm_num [twiceCentralN1Multiplet, twiceCentralMajorana, twiceCentralBoson]

/-- General channel count: `n` free `N = 1` multiplets contribute `2c = 3n`. -/
theorem twiceCentralN1Multiplet_eq_three_mul (n : Nat) :
    twiceCentralN1Multiplet n = 3 * Int.ofNat n := by
  simp [twiceCentralN1Multiplet, twiceCentralMajorana, twiceCentralBoson]
  ring

section SUSYPositivityAndBPS

/-- Finite-dimensional `N = 1` supersymmetric Hamiltonian `H = Qᴴ Q + Q Qᴴ = {Q, Qᴴ}`. -/
def susyHamiltonian {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Qᴴ * Q + Q * Qᴴ

/-- `susyHamiltonian Q` is Hermitian (`Hᴴ = H`). -/
theorem susyHamiltonian_isHermitian {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℂ) :
    (susyHamiltonian Q).IsHermitian := by
  unfold susyHamiltonian
  have h1 : (Qᴴ * Q).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self Q
  have h2 : (Q * Qᴴ).IsHermitian := by
    change (Q * Qᴴ)ᴴ = Q * Qᴴ
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  exact h1.add h2

private lemma dotProduct_star_self_re {n : ℕ} (v : Fin n → ℂ) :
    (dotProduct (star v) v).re = ∑ i : Fin n, Complex.normSq (v i) := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ((starRingEnd ℂ) (v i) * v i).re = Complex.normSq (v i)
  rw [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
  ring

private lemma dotProduct_star_self_re_nonneg {n : ℕ} (v : Fin n → ℂ) :
    0 ≤ (dotProduct (star v) v).re := by
  rw [dotProduct_star_self_re]
  exact Finset.sum_nonneg fun i _ => Complex.normSq_nonneg (v i)

private lemma dotProduct_star_self_re_eq_zero_iff {n : ℕ} (v : Fin n → ℂ) :
    (dotProduct (star v) v).re = 0 ↔ v = 0 := by
  rw [dotProduct_star_self_re,
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Complex.normSq_nonneg (v i))]
  constructor
  · intro h
    funext i
    exact Complex.normSq_eq_zero.mp (h i (Finset.mem_univ i))
  · intro hv i _
    rw [hv]
    simp

/-- **Exact SUSY Energy Identity**: `⟨ψ, {Q, Qᴴ} ψ⟩ = ‖Q ψ‖² + ‖Qᴴ ψ‖²`. -/
theorem susy_bps_energy_identity {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℂ) (ψ : Fin n → ℂ) :
    dotProduct (star ψ) ((susyHamiltonian Q).mulVec ψ) =
      dotProduct (star (Q.mulVec ψ)) (Q.mulVec ψ) +
        dotProduct (star (Qᴴ.mulVec ψ)) (Qᴴ.mulVec ψ) := by
  unfold susyHamiltonian
  rw [Matrix.add_mulVec, dotProduct_add]
  have hterm1 :
      dotProduct (star ψ) ((Qᴴ * Q).mulVec ψ) =
        dotProduct (star (Q.mulVec ψ)) (Q.mulVec ψ) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
  have hterm2 :
      dotProduct (star ψ) ((Q * Qᴴ).mulVec ψ) =
        dotProduct (star (Qᴴ.mulVec ψ)) (Qᴴ.mulVec ψ) := by
    have hst : star ψ ᵥ* Q = star (Qᴴ.mulVec ψ) := by
      rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hst]
  rw [hterm1, hterm2]

/-- **SUSY BPS Positivity Bound**: every state has nonnegative expected supersymmetric energy `⟨ψ, H ψ⟩.re ≥ 0`. -/
theorem susy_bps_nonneg {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℂ) (ψ : Fin n → ℂ) :
    0 ≤ (dotProduct (star ψ) ((susyHamiltonian Q).mulVec ψ)).re := by
  rw [susy_bps_energy_identity, Complex.add_re]
  exact add_nonneg (dotProduct_star_self_re_nonneg (Q.mulVec ψ))
    (dotProduct_star_self_re_nonneg (Qᴴ.mulVec ψ))

/-- **BPS Saturation Theorem**: `⟨ψ, {Q, Qᴴ} ψ⟩.re = 0` iff `ψ` is annihilated by both `Q` and `Qᴴ`. -/
theorem susy_bps_saturation_iff {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℂ) (ψ : Fin n → ℂ) :
    (dotProduct (star ψ) ((susyHamiltonian Q).mulVec ψ)).re = 0 ↔
      Q.mulVec ψ = 0 ∧ Qᴴ.mulVec ψ = 0 := by
  rw [susy_bps_energy_identity, Complex.add_re]
  have h1 := dotProduct_star_self_re_nonneg (Q.mulVec ψ)
  have h2 := dotProduct_star_self_re_nonneg (Qᴴ.mulVec ψ)
  constructor
  · intro hsum
    have hz1 : (dotProduct (star (Q.mulVec ψ)) (Q.mulVec ψ)).re = 0 := by linarith
    have hz2 : (dotProduct (star (Qᴴ.mulVec ψ)) (Qᴴ.mulVec ψ)).re = 0 := by linarith
    exact ⟨(dotProduct_star_self_re_eq_zero_iff _).mp hz1,
      (dotProduct_star_self_re_eq_zero_iff _).mp hz2⟩
  · rintro ⟨hq1, hq2⟩
    rw [hq1, hq2]
    simp

end SUSYPositivityAndBPS

section SuperVirasoroCocycle

/-- Virasoro central extension 2-cocycle `(c / 12) (m³ - m) δ_{m+n,0}`. -/
def virasoroCentral (c : ℚ) (m n : ℤ) : ℚ :=
  if m + n = 0 then (c / 12) * ((m : ℚ) ^ 3 - (m : ℚ)) else 0

/-- `N = 1` Neveu--Schwarz fermionic central term `(c / 3) (r² - 1/4) δ_{r+s,0}`. -/
def superVirasoroCentral (c : ℚ) (r s : ℚ) : ℚ :=
  if r + s = 0 then (c / 3) * (r ^ 2 - 1 / 4) else 0

theorem virasoroCentral_skew (c : ℚ) (m n : ℤ) :
    virasoroCentral c n m = -virasoroCentral c m n := by
  unfold virasoroCentral
  split_ifs with h1 h2
  · have hn : n = -m := by omega
    subst hn
    push_cast
    ring
  · omega
  · omega
  · ring

theorem superVirasoroCentral_symm (c : ℚ) (r s : ℚ) :
    superVirasoroCentral c s r = superVirasoroCentral c r s := by
  unfold superVirasoroCentral
  rw [add_comm s r]
  split_ifs with h1
  · have hs : s = -r := by linarith
    subst hs
    ring
  · ring

/-- **Virasoro 2-Cocycle Jacobi Identity (`(L_m, L_n, L_p)` sector)** over `ℚ`. -/
theorem superVirasoro_central_jacobi_LLL (c : ℚ) (m n p : ℤ) :
    ((m - n : ℤ) : ℚ) * virasoroCentral c (m + n) p +
      ((n - p : ℤ) : ℚ) * virasoroCentral c (n + p) m +
      ((p - m : ℤ) : ℚ) * virasoroCentral c (p + m) n = 0 := by
  unfold virasoroCentral
  rw [show n + p + m = m + n + p by omega, show p + m + n = m + n + p by omega]
  split_ifs with h1
  · have hp : p = -(m + n) := by omega
    subst hp
    push_cast
    ring
  · ring

/-- **Neveu--Schwarz Super-Virasoro Central Jacobi Identity (`[L_m, {G_r, G_s}] = {[L_m, G_r], G_s} + {G_r, [L_m, G_s]}`)** over `ℚ`. -/
theorem superVirasoro_central_jacobi_LGG (c : ℚ) (m : ℤ) (r s : ℚ) :
    (if (m : ℚ) + r + s = 0 then (c / 6) * ((m : ℚ) ^ 3 - (m : ℚ)) else 0) =
      ((m : ℚ) / 2 - r) * superVirasoroCentral c ((m : ℚ) + r) s +
        ((m : ℚ) / 2 - s) * superVirasoroCentral c ((m : ℚ) + s) r := by
  unfold superVirasoroCentral
  rw [show (m : ℚ) + s + r = (m : ℚ) + r + s by ring]
  split_ifs with h1
  · have hs : s = -(m : ℚ) - r := by linarith
    subst hs
    ring
  · ring

end SuperVirasoroCocycle

end VirasoroProject.Extensions.SUSYCentralChargeBridge
