import InfoGeometry.Canonical.CurrentSugawaraBridge
import InfoGeometry.Algebra.FiniteSpinAlgebra
import InfoGeometry.Canonical.SuperchargeCARCCRBridge
import InfoGeometry.External.Virasoro.CentralChargeCalc
import Mathlib.Tactic

/-!
# SUSY central-charge bookkeeping, BPS positivity, and super-Virasoro cocycle

This file establishes:

* channel-counting central charges (`c = 4`, `c = 8`, `c = 12`) in integer `2c` units;
* finite-dimensional supersymmetric Hamiltonian Hermiticity, exact energy identity
  `⟨ψ, {Q, Qᴴ} ψ⟩ = ‖Q ψ‖² + ‖Qᴴ ψ‖²`, BPS positivity (`≥ 0`), and BPS saturation;
* Virasoro and `N = 1` Neveu--Schwarz super-Virasoro 2-cocycle skew/symmetry and
  `(L_m, L_n, L_p)` / `(L_m, G_r, G_s)` Jacobi identities over `ℚ`, together with the
  exact bridge to `CurrentSugawaraBridge.sugawaraCentralScalar`.
-/

namespace InfoGeometry.Canonical.SUSYCentralChargeBridge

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

open scoped Matrix

/-- Finite-dimensional supersymmetric Hamiltonian `H = {Q, Qᴴ} = Qᴴ Q + Q Qᴴ`. -/
def susyHamiltonian {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Qᴴ * Q + Q * Qᴴ

/-- The supersymmetric anticommutator Hamiltonian `{Q, Qᴴ}` is Hermitian. -/
theorem susyHamiltonian_isHermitian {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℂ) :
    (susyHamiltonian Q).IsHermitian := by
  change (Qᴴ * Q + Q * Qᴴ)ᴴ = Qᴴ * Q + Q * Qᴴ
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]

private theorem dotProduct_star_self_re {n : ℕ} (v : Fin n → ℂ) :
    (dotProduct (star v) v).re = ∑ i : Fin n, Complex.normSq (v i) := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum, RCLike.star_def,
    Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private theorem dotProduct_star_self_re_nonneg {n : ℕ} (v : Fin n → ℂ) :
    0 ≤ (dotProduct (star v) v).re := by
  rw [dotProduct_star_self_re]
  exact Finset.sum_nonneg fun i _ => Complex.normSq_nonneg (v i)

private theorem dotProduct_star_self_re_eq_zero_iff {n : ℕ} (v : Fin n → ℂ) :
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

/-- Exact SUSY BPS energy identity: `⟨ψ, {Q, Qᴴ} ψ⟩ = ‖Q ψ‖² + ‖Qᴴ ψ‖²`. -/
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

/-- Every state has nonnegative expected supersymmetric energy `⟨ψ, {Q, Qᴴ} ψ⟩.re ≥ 0`. -/
theorem susy_bps_nonneg {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℂ) (ψ : Fin n → ℂ) :
    0 ≤ (dotProduct (star ψ) ((susyHamiltonian Q).mulVec ψ)).re := by
  rw [susy_bps_energy_identity, Complex.add_re]
  exact add_nonneg (dotProduct_star_self_re_nonneg (Q.mulVec ψ))
    (dotProduct_star_self_re_nonneg (Qᴴ.mulVec ψ))

/-- BPS saturation theorem: `⟨ψ, {Q, Qᴴ} ψ⟩.re = 0` iff `ψ ∈ ker Q ∩ ker Qᴴ`. -/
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

/-- Real part of the SUSY Hamiltonian trace equals twice the Frobenius norm squared of `Q`. -/
theorem susyHamiltonian_trace_re_eq_two_frobenius {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℂ) :
    (susyHamiltonian Q).trace.re = 2 * ∑ i : Fin n, ∑ j : Fin n, Complex.normSq (Q i j) := by
  unfold susyHamiltonian
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.add_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Complex.re_sum, Complex.add_re, RCLike.star_def,
    Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
  have h1 :
      (∑ i : Fin n, ∑ j : Fin n, ((Q j i).re * (Q j i).re - -(Q j i).im * (Q j i).im)) =
        ∑ i : Fin n, ∑ j : Fin n, ((Q i j).re * (Q i j).re + (Q i j).im * (Q i j).im) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have h2 :
      (∑ i : Fin n, ∑ j : Fin n, ((Q i j).re * (Q i j).re - (Q i j).im * -(Q i j).im)) =
        ∑ i : Fin n, ∑ j : Fin n, ((Q i j).re * (Q i j).re + (Q i j).im * (Q i j).im) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [Finset.sum_add_distrib, h1, h2]
  ring

/-- The trace of `{Q, Qᴴ}` has nonnegative real part. -/
theorem susyHamiltonian_trace_re_nonneg {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℂ) :
    0 ≤ (susyHamiltonian Q).trace.re := by
  rw [susyHamiltonian_trace_re_eq_two_frobenius]
  exact mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)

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

/-- Global Möbius conformal subalgebra modes `m ∈ {-1, 0, 1}` annihilate `virasoroCentral`. -/
theorem virasoroCentral_zero_of_global_mode (c : ℚ) {m n : ℤ}
    (hm : m = -1 ∨ m = 0 ∨ m = 1) :
    virasoroCentral c m n = 0 := by
  unfold virasoroCentral
  rcases hm with rfl | rfl | rfl <;> split_ifs <;> norm_num

/-- Bridge to `CurrentHeisenbergRep.sugawaraCentralScalar` at central charge `c = 1`. -/
theorem virasoroCentral_one_eq_sugawaraCentralScalar (m n : ℤ) :
    ((virasoroCentral 1 m n : ℚ) : ℝ) =
      InfoGeometry.Canonical.CurrentSugawaraBridge.CurrentHeisenbergRep.sugawaraCentralScalar
        (𝕜 := ℝ) m n := by
  unfold virasoroCentral
    InfoGeometry.Canonical.CurrentSugawaraBridge.CurrentHeisenbergRep.sugawaraCentralScalar
  split_ifs with hmn
  · push_cast
    ring
  · simp

/-- Channel-scaled bridge: `n` free `N = 1` multiplets give central charge `c = (3n : ℚ) / 2`. -/
theorem virasoroCentral_twiceN1Multiplet (k : ℕ) (m n : ℤ) :
    virasoroCentral ((twiceCentralN1Multiplet k : ℚ) / 2) m n =
      ((3 * (k : ℚ)) / 2) * virasoroCentral 1 m n := by
  unfold virasoroCentral twiceCentralN1Multiplet twiceCentralMajorana twiceCentralBoson
  split_ifs
  · simp only [Int.ofNat_eq_natCast]
    push_cast
    ring
  · ring

/-- Virasoro 2-cocycle Jacobi identity in the `(L_m, L_n, L_p)` sector over `ℚ`. -/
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

/-- Neveu--Schwarz Super-Virasoro central Jacobi identity in the `(L_m, G_r, G_s)` sector over `ℚ`. -/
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

end InfoGeometry.Canonical.SUSYCentralChargeBridge
