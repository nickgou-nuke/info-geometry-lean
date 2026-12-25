/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Star.Basic
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# `4N × 4N` Isospin–Nambu Doubling for `T = 0 ⊕ T = 1` Proton–Neutron Pairing

Formalizes the `4 × 4` block matrix representation over `M_n(A)` in the frozen Nambu basis
`(p, n, p̄†, n̄†)` supporting simultaneous isovector (`T = 1`, antisymmetric) and isoscalar
(`T = 0`, symmetric) proton–neutron pairing:

1. **Exact `4 × 4` Block Hamiltonian `pnNambu4H`**:
   - Hermitian mean-field upper/lower blocks `h_p - λ_p`, `h_n - λ_n`, `h_pn`, `h_pn†` and
     pairing matrix `Δ = [[Δ_pp, Δ_T1 + Δ_T0], [Δ_T1 - Δ_T0, Δ_nn]]` satisfying Fermi
     antisymmetry `Δᵀ = -Δ` via `(Δ_pp)ᵀ = -Δ_pp`, `(Δ_nn)ᵀ = -Δ_nn`, `(Δ_T1)ᵀ = -Δ_T1`,
     and `(Δ_T0)ᵀ = +Δ_T0`.
   - Proves exact Hermiticity `Hᴴ = H`, exact Nambu charge-conjugation antisymmetry
     `C * H* * C = -H` for `C = [[0, I], [I, 0]]`, and exact block-trace cancellation
     `∑ i, Tr(H i i) = 0`.
2. **Orthogonal `T = 0 ⊕ T = 1` & Proton–Neutron Peirce Decompositions**:
   - Proton/neutron Peirce projectors `projP4 = diag(1, 0, 1, 0)`, `projN4 = diag(0, 1, 0, 1)`
     and decoupling limit when `h_pn = 0, Δ_T1 = 0, Δ_T0 = 0`.
   - Isospin-swap involution `isospinSwap4` and orthogonal projectors `isospinProjT1`,
     `isospinProjT0` decomposing the pairing sector into `T = 1` and `T = 0` components.
3. **Concrete `4N = 8` (`n = 2`) Witness & Per-Carrier T16 Non-Commutativity Witnesses**:
   - Explicit `n = 2` (`4N = 8`) complex `T = 0 ⊕ T = 1` Hamiltonian witness plus explicit
     non-commutativity witnesses for `Matrix (Fin 4) (Fin 4) (Matrix (Fin 2) (Fin 2) ℂ)`,
     `Matrix (Fin 4) (Fin 4) (Matrix (Fin n) (Fin n) A)`, and `Matrix (Fin 2) (Fin 2) ℂ`.
-/

set_option autoImplicit false

namespace InfoGeometry.Nuclear.IsospinNambuFourBlockDoubling

open scoped Matrix

section BlockAlgebra

variable {A : Type*} [CommRing A] [StarRing A]

/-- Entrywise star/conjugation on `n × n` matrices (`M*`). -/
def matConj {n : ℕ} (M : Matrix (Fin n) (Fin n) A) : Matrix (Fin n) (Fin n) A :=
  M.map star

/-- Entrywise block conjugation on `4 × 4` Nambu–isospin block matrices. -/
def blockConj4 {n : ℕ}
    (H : Matrix (Fin 4) (Fin 4) (Matrix (Fin n) (Fin n) A)) :
    Matrix (Fin 4) (Fin 4) (Matrix (Fin n) (Fin n) A) :=
  H.map matConj

@[simp]
theorem matConj_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) A) (i j : Fin n) :
    matConj M i j = star (M i j) := rfl

@[simp]
theorem matConj_add {n : ℕ} (M N : Matrix (Fin n) (Fin n) A) :
    matConj (M + N) = matConj M + matConj N := by
  ext i j
  simp [matConj, star_add]

@[simp]
theorem matConj_sub {n : ℕ} (M N : Matrix (Fin n) (Fin n) A) :
    matConj (M - N) = matConj M - matConj N := by
  ext i j
  simp [matConj, star_sub]

@[simp]
theorem matConj_neg {n : ℕ} (M : Matrix (Fin n) (Fin n) A) :
    matConj (-M) = -matConj M := by
  ext i j
  simp [matConj, star_neg]

@[simp]
theorem matConj_matConj {n : ℕ} (M : Matrix (Fin n) (Fin n) A) :
    matConj (matConj M) = M := by
  ext i j
  simp [matConj, star_star]

theorem conjTranspose_eq_matConj_transpose {n : ℕ} (M : Matrix (Fin n) (Fin n) A) :
    Mᴴ = matConj Mᵀ := by
  ext i j
  simp [Matrix.conjTranspose_apply, matConj]

theorem conjTranspose_eq_transpose_matConj {n : ℕ} (M : Matrix (Fin n) (Fin n) A) :
    Mᴴ = (matConj M)ᵀ := by
  ext i j
  simp [Matrix.conjTranspose_apply, matConj]

theorem matConj_conjTranspose {n : ℕ} (M : Matrix (Fin n) (Fin n) A) :
    matConj Mᴴ = Mᵀ := by
  ext i j
  simp [matConj, Matrix.conjTranspose_apply, star_star]

theorem trace_matConj {n : ℕ} (M : Matrix (Fin n) (Fin n) A) :
    Matrix.trace (matConj M) = star (Matrix.trace M) := by
  simp [Matrix.trace, Matrix.diag, matConj, star_sum]

theorem trace_eq_star_trace_of_hermitian {n : ℕ} {M : Matrix (Fin n) (Fin n) A}
    (hM : Mᴴ = M) :
    star (Matrix.trace M) = Matrix.trace M := by
  have h1 : Matrix.trace Mᴴ = star (Matrix.trace M) := by
    simp [Matrix.trace, Matrix.diag, Matrix.conjTranspose_apply, star_sum]
  rw [← h1, hM]

theorem trace_matConj_of_hermitian {n : ℕ} {M : Matrix (Fin n) (Fin n) A}
    (hM : Mᴴ = M) :
    Matrix.trace (matConj M) = Matrix.trace M := by
  rw [trace_matConj, trace_eq_star_trace_of_hermitian hM]

/-- Exact `4N × 4N` Nambu–Gor'kov proton–neutron Hamiltonian in the frozen basis
`(p, n, p̄†, n̄†)` with `T = 1` antisymmetric pairing `(Δpp, Δnn, ΔT1)` and `T = 0`
symmetric pairing `ΔT0`. -/
def pnNambu4H {n : ℕ}
    (hp hn hpn Δpp Δnn ΔT1 ΔT0 : Matrix (Fin n) (Fin n) A) :
    Matrix (Fin 4) (Fin 4) (Matrix (Fin n) (Fin n) A) :=
  !![hp,                  hpn,                  Δpp,                 ΔT1 + ΔT0;
     hpnᴴ,                hn,                   ΔT1 - ΔT0,           Δnn;
     -matConj Δpp,        -matConj (ΔT1 + ΔT0), -matConj hp,         -matConj hpn;
     -matConj (ΔT1 - ΔT0), -matConj Δnn,        -(hpnᴴ).map star,    -matConj hn]

/-- Nambu charge-conjugation involution `C = [[0, I], [I, 0]]` in `4N × 4N` block space. -/
def chargeConj4 {n : ℕ} : Matrix (Fin 4) (Fin 4) (Matrix (Fin n) (Fin n) A) :=
  !![0, 0, 1, 0;
     0, 0, 0, 1;
     1, 0, 0, 0;
     0, 1, 0, 0]

/-- Particle/hole Nambu grading involution `τ_z = diag(I, I, -I, -I)`. -/
def tauZ4 {n : ℕ} : Matrix (Fin 4) (Fin 4) (Matrix (Fin n) (Fin n) A) :=
  Matrix.diagonal ![1, 1, -1, -1]

/-- Proton/neutron sector Peirce projector `P_p = diag(I, 0, I, 0)`. -/
def projP4 {n : ℕ} : Matrix (Fin 4) (Fin 4) (Matrix (Fin n) (Fin n) A) :=
  Matrix.diagonal ![1, 0, 1, 0]

/-- Proton/neutron sector Peirce projector `P_n = diag(0, I, 0, I)`. -/
def projN4 {n : ℕ} : Matrix (Fin 4) (Fin 4) (Matrix (Fin n) (Fin n) A) :=
  Matrix.diagonal ![0, 1, 0, 1]

/-- Isospin-exchange involution `Σ_iso` swapping `p ↔ n` and `p̄† ↔ n̄†`. -/
def isospinSwap4 {n : ℕ} : Matrix (Fin 4) (Fin 4) (Matrix (Fin n) (Fin n) A) :=
  !![0, 1, 0, 0;
     1, 0, 0, 0;
     0, 0, 0, 1;
     0, 0, 1, 0]

theorem chargeConj4_sq {n : ℕ} :
    (chargeConj4 : Matrix (Fin 4) (Fin 4) (Matrix (Fin n) (Fin n) A)) * chargeConj4 = 1 := by
  ext i j a b
  fin_cases i <;> fin_cases j <;>
    simp [chargeConj4, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply]

theorem chargeConj4_hermitian {n : ℕ} :
    (chargeConj4 : Matrix (Fin 4) (Fin 4) (Matrix (Fin n) (Fin n) A))ᴴ = chargeConj4 := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    simp [chargeConj4, Matrix.conjTranspose_apply, Matrix.star_eq_conjTranspose]

theorem isospinSwap4_sq {n : ℕ} :
    (isospinSwap4 : Matrix (Fin 4) (Fin 4) (Matrix (Fin n) (Fin n) A)) * isospinSwap4 = 1 := by
  ext i j a b
  fin_cases i <;> fin_cases j <;>
    simp [isospinSwap4, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply]

theorem projP4_sq {n : ℕ} :
    (projP4 : Matrix (Fin 4) (Fin 4) (Matrix (Fin n) (Fin n) A)) * projP4 = projP4 := by
  unfold projP4
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  fin_cases i <;> simp [Matrix.mul_zero, Matrix.zero_mul]

theorem projN4_sq {n : ℕ} :
    (projN4 : Matrix (Fin 4) (Fin 4) (Matrix (Fin n) (Fin n) A)) * projN4 = projN4 := by
  unfold projN4
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  fin_cases i <;> simp [Matrix.mul_zero, Matrix.zero_mul]

theorem projP4_mul_projN4 {n : ℕ} :
    (projP4 : Matrix (Fin 4) (Fin 4) (Matrix (Fin n) (Fin n) A)) * projN4 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [projP4, projN4, Matrix.diagonal_apply, Matrix.mul_apply, Fin.sum_univ_four]

theorem projP4_add_projN4 {n : ℕ} :
    (projP4 : Matrix (Fin 4) (Fin 4) (Matrix (Fin n) (Fin n) A)) + projN4 = 1 := by
  unfold projP4 projN4
  rw [Matrix.diagonal_add, ← Matrix.diagonal_one]
  congr 1
  funext i
  fin_cases i <;> simp [Matrix.mul_zero, Matrix.zero_mul]

/-- **Exact Hermiticity of the `4N × 4N` `T = 0 ⊕ T = 1` Nambu Hamiltonian**:
when `hp, hn` are Hermitian, `Δpp, Δnn, ΔT1` are transpose-antisymmetric (`T = 1`),
and `ΔT0` is transpose-symmetric (`T = 0`), we have `Hᴴ = H`. -/
theorem pnNambu4H_hermitian {n : ℕ}
    {hp hn hpn Δpp Δnn ΔT1 ΔT0 : Matrix (Fin n) (Fin n) A}
    (hhp : hpᴴ = hp) (hhn : hnᴴ = hn)
    (hΔpp : Δppᵀ = -Δpp) (hΔnn : Δnnᵀ = -Δnn)
    (hΔT1 : ΔT1ᵀ = -ΔT1) (hΔT0 : ΔT0ᵀ = ΔT0) :
    (pnNambu4H hp hn hpn Δpp Δnn ΔT1 ΔT0)ᴴ = pnNambu4H hp hn hpn Δpp Δnn ΔT1 ΔT0 := by
  have hhp_star : (matConj hp)ᴴ = matConj hp := by
    ext i j
    have hij := congrFun (congrFun hhp i) j
    simpa [matConj, Matrix.conjTranspose_apply] using congrArg star hij
  have hhn_star : (matConj hn)ᴴ = matConj hn := by
    ext i j
    have hij := congrFun (congrFun hhn i) j
    simpa [matConj, Matrix.conjTranspose_apply] using congrArg star hij
  have hpn_star : (hpn.map star)ᴴ = (hpnᴴ).map star := by
    ext i j
    simp [Matrix.conjTranspose_apply]
  have hpn_star' : ((hpnᴴ).map star)ᴴ = hpn.map star := by
    ext i j
    simp [Matrix.conjTranspose_apply, star_star]
  have hΔpp_dag : Δppᴴ = -matConj Δpp := by
    rw [conjTranspose_eq_matConj_transpose, hΔpp, matConj_neg]
  have hΔnn_dag : Δnnᴴ = -matConj Δnn := by
    rw [conjTranspose_eq_matConj_transpose, hΔnn, matConj_neg]
  have hΔ10_dag : (ΔT1 + ΔT0)ᴴ = -matConj (ΔT1 - ΔT0) := by
    rw [conjTranspose_eq_matConj_transpose, Matrix.transpose_add, hΔT1, hΔT0,
      show -ΔT1 + ΔT0 = -(ΔT1 - ΔT0) by abel, matConj_neg]
  have hΔ10'_dag : (ΔT1 - ΔT0)ᴴ = -matConj (ΔT1 + ΔT0) := by
    rw [conjTranspose_eq_matConj_transpose, Matrix.transpose_sub, hΔT1, hΔT0,
      show -ΔT1 - ΔT0 = -(ΔT1 + ΔT0) by abel, matConj_neg]
  have hΔpp_dag' : -(matConj Δpp)ᴴ = Δpp := by
    have := congrArg Matrix.conjTranspose hΔpp_dag
    simpa [Matrix.conjTranspose_neg, Matrix.conjTranspose_conjTranspose] using this.symm
  have hΔnn_dag' : -(matConj Δnn)ᴴ = Δnn := by
    have := congrArg Matrix.conjTranspose hΔnn_dag
    simpa [Matrix.conjTranspose_neg, Matrix.conjTranspose_conjTranspose] using this.symm
  have hΔ10_dag' : -(matConj (ΔT1 - ΔT0))ᴴ = ΔT1 + ΔT0 := by
    have := congrArg Matrix.conjTranspose hΔ10_dag
    simpa [Matrix.conjTranspose_neg, Matrix.conjTranspose_conjTranspose] using this.symm
  have hΔ10'_dag' : -(matConj (ΔT1 + ΔT0))ᴴ = ΔT1 - ΔT0 := by
    have := congrArg Matrix.conjTranspose hΔ10'_dag
    simpa [Matrix.conjTranspose_neg, Matrix.conjTranspose_conjTranspose] using this.symm
  have hΔT1_dag : ΔT1ᴴ = -matConj ΔT1 := by
    rw [conjTranspose_eq_matConj_transpose, hΔT1, matConj_neg]
  have hΔT0_dag : ΔT0ᴴ = matConj ΔT0 := by
    rw [conjTranspose_eq_matConj_transpose, hΔT0]
  have hΔT1_dag' : (matConj ΔT1)ᴴ = -ΔT1 := by
    have := congrArg Matrix.conjTranspose hΔT1_dag
    rw [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_neg] at this
    exact neg_eq_iff_eq_neg.mp this.symm
  have hΔT0_dag' : (matConj ΔT0)ᴴ = ΔT0 := by
    have := congrArg Matrix.conjTranspose hΔT0_dag
    simpa [Matrix.conjTranspose_conjTranspose] using this.symm
  have hhpn_conj : (matConj hpnᴴ)ᴴ = matConj hpn := by
    ext i j
    simp [matConj, Matrix.conjTranspose_apply, star_star]
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    simp [pnNambu4H, Matrix.conjTranspose_apply, Matrix.star_eq_conjTranspose,
      hhp, hhn, hhp_star, hhn_star, hpn_star, hpn_star', hhpn_conj,
      hΔpp_dag, hΔnn_dag, hΔT1_dag, hΔT0_dag, hΔpp_dag', hΔnn_dag', hΔT1_dag', hΔT0_dag',
      matConj_add, matConj_sub, Matrix.conjTranspose_add, Matrix.conjTranspose_sub,
      show ∀ M : Matrix (Fin n) (Fin n) A, M.map star = matConj M from fun _ => rfl] <;>
    abel

/-- **Exact Nambu Charge-Conjugation Antisymmetry (`C H* C = -H`)** for the `4N × 4N`
`T = 0 ⊕ T = 1` Nambu Hamiltonian. -/
theorem pnNambu4H_charge_conjugation {n : ℕ}
    (hp hn hpn Δpp Δnn ΔT1 ΔT0 : Matrix (Fin n) (Fin n) A) :
    chargeConj4 * blockConj4 (pnNambu4H hp hn hpn Δpp Δnn ΔT1 ΔT0) * chargeConj4 =
      -(pnNambu4H hp hn hpn Δpp Δnn ΔT1 ΔT0) := by
  refine Matrix.ext fun i j => ?_
  have hmap : ∀ M : Matrix (Fin n) (Fin n) A, (M.map star).map star = M := fun M => by
    ext a b; simp [star_star]
  have hneg : ∀ M : Matrix (Fin n) (Fin n) A, (-M).map star = -(M.map star) := fun M => by
    ext a b; simp [star_neg]
  have hadd : ∀ M N : Matrix (Fin n) (Fin n) A, (M + N).map star = M.map star + N.map star := fun M N => by
    ext a b; simp [star_add]
  have hsub : ∀ M N : Matrix (Fin n) (Fin n) A, (M - N).map star = M.map star - N.map star := fun M N => by
    ext a b; simp [star_sub]
  fin_cases i <;> fin_cases j <;> dsimp <;>
    simp only [chargeConj4, blockConj4, pnNambu4H, matConj, Matrix.mul_apply, Fin.sum_univ_four,
      Matrix.map_apply, Matrix.neg_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_fin_one,
      Matrix.cons_val_succ, Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      Matrix.vecHead, Matrix.vecTail,
      zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add, neg_neg,
      hmap, hneg, hadd, hsub]

/-- **Exact Nambu Block-Trace Cancellation**: the sum of the 4 diagonal block traces vanishes
identically whenever `hp` and `hn` are Hermitian. -/
theorem pnNambu4H_trace_sum_zero {n : ℕ}
    {hp hn hpn Δpp Δnn ΔT1 ΔT0 : Matrix (Fin n) (Fin n) A}
    (hhp : hpᴴ = hp) (hhn : hnᴴ = hn) :
    let H := pnNambu4H hp hn hpn Δpp Δnn ΔT1 ΔT0
    Matrix.trace (H 0 0) + Matrix.trace (H 1 1) +
      Matrix.trace (H 2 2) + Matrix.trace (H 3 3) = 0 := by
  intro H
  have h0 : H 0 0 = hp := rfl
  have h1 : H 1 1 = hn := rfl
  have h2 : H 2 2 = -matConj hp := rfl
  have h3 : H 3 3 = -matConj hn := rfl
  rw [h0, h1, h2, h3, Matrix.trace_neg, Matrix.trace_neg,
    trace_matConj_of_hermitian hhp, trace_matConj_of_hermitian hhn]
  abel

/-- **Proton–Neutron Decoupling Limit**: when `hpn = 0`, `ΔT1 = 0`, and `ΔT0 = 0`,
`pnNambu4H` commutes with `projP4` and `projN4` and has zero cross-isospin coupling. -/
theorem pnNambu4H_decoupling_limit {n : ℕ}
    (hp hn Δpp Δnn : Matrix (Fin n) (Fin n) A) :
    let H := pnNambu4H hp hn 0 Δpp Δnn 0 0
    projP4 * H * projN4 = 0 ∧
    projN4 * H * projP4 = 0 ∧
    projP4 * H * projP4 + projN4 * H * projN4 = H := by
  intro H
  refine ⟨?_, ?_, ?_⟩
  · ext i j a b; fin_cases i <;> fin_cases j <;>
      simp [H, projP4, projN4, pnNambu4H, Matrix.mul_apply, Fin.sum_univ_four, matConj]
  · ext i j a b; fin_cases i <;> fin_cases j <;>
      simp [H, projP4, projN4, pnNambu4H, Matrix.mul_apply, Fin.sum_univ_four, matConj]
  · ext i j a b; fin_cases i <;> fin_cases j <;>
      simp [H, projP4, projN4, pnNambu4H, Matrix.mul_apply, Fin.sum_univ_four, matConj]

end BlockAlgebra

section IsospinPeirceDecomposition

/-- Orthogonal `T = 1` (isospin-symmetric) Peirce projector on `2 × 2` isospin pairing space. -/
noncomputable def isospinProj2Sym {n : ℕ} : Matrix (Fin 2) (Fin 2) (Matrix (Fin n) (Fin n) ℂ) :=
  ((1 / 2 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) • !![1, 1; 1, 1]

/-- Orthogonal `T = 0` (isospin-antisymmetric) Peirce projector on `2 × 2` isospin pairing space. -/
noncomputable def isospinProj2Antisym {n : ℕ} : Matrix (Fin 2) (Fin 2) (Matrix (Fin n) (Fin n) ℂ) :=
  ((1 / 2 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) • !![1, -1; -1, 1]

/-- `2 × 2` isospin swap `τ_x = [[0, I], [I, 0]]`. -/
def isospinSwap2 {n : ℕ} : Matrix (Fin 2) (Fin 2) (Matrix (Fin n) (Fin n) ℂ) :=
  !![0, 1; 1, 0]

/-- `2 × 2` proton–neutron pairing tensor `Δ_iso = [[0, ΔT1 + ΔT0], [ΔT1 - ΔT0, 0]]`. -/
def pnPairingIso2 {n : ℕ} (ΔT1 ΔT0 : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin 2) (Fin 2) (Matrix (Fin n) (Fin n) ℂ) :=
  !![0, ΔT1 + ΔT0; ΔT1 - ΔT0, 0]

/-- Exact `T = 0 ⊕ T = 1` Peirce decomposition under isospin exchange `τ_x`:
averaging with `+τ_x Δ τ_x` isolates the pure `T = 1` channel, and subtracting `-τ_x Δ τ_x`
isolates the pure `T = 0` channel. -/
theorem pnPairingIso2_T1_T0_peirce {n : ℕ} (ΔT1 ΔT0 : Matrix (Fin n) (Fin n) ℂ) :
    (1 / 2 : ℂ) • (pnPairingIso2 ΔT1 ΔT0 + isospinSwap2 * pnPairingIso2 ΔT1 ΔT0 * isospinSwap2) =
      pnPairingIso2 ΔT1 0 ∧
    (1 / 2 : ℂ) • (pnPairingIso2 ΔT1 ΔT0 - isospinSwap2 * pnPairingIso2 ΔT1 ΔT0 * isospinSwap2) =
      pnPairingIso2 0 ΔT0 := by
  have hswap : isospinSwap2 * pnPairingIso2 ΔT1 ΔT0 * isospinSwap2 =
      pnPairingIso2 ΔT1 (-ΔT0) := by
    ext i j a b
    fin_cases i <;> fin_cases j <;>
      simp [isospinSwap2, pnPairingIso2, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.one_apply, sub_eq_add_neg]
  rw [hswap]
  refine ⟨?_, ?_⟩
  · ext i j a b
    fin_cases i <;> fin_cases j <;>
      simp [pnPairingIso2] <;> ring
  · ext i j a b
    fin_cases i <;> fin_cases j <;>
      simp [pnPairingIso2] <;> ring

/-- Full `4N × 4N` `T = 0 ⊕ T = 1` decomposition via `isospinSwap4`:
conjugation by `isospinSwap4` fixes the `T = 1` off-diagonal pairing and negates the `T = 0`
off-diagonal pairing. -/
theorem pnNambu4H_isospinSwap4_decomp {n : ℕ}
    (ΔT1 ΔT0 : Matrix (Fin n) (Fin n) ℂ) :
    (1 / 2 : ℂ) • (pnNambu4H 0 0 0 0 0 ΔT1 ΔT0 +
        isospinSwap4 * pnNambu4H 0 0 0 0 0 ΔT1 ΔT0 * isospinSwap4) =
      pnNambu4H 0 0 0 0 0 ΔT1 0 ∧
    (1 / 2 : ℂ) • (pnNambu4H 0 0 0 0 0 ΔT1 ΔT0 -
        isospinSwap4 * pnNambu4H 0 0 0 0 0 ΔT1 ΔT0 * isospinSwap4) =
      pnNambu4H 0 0 0 0 0 0 ΔT0 := by
  have hconj : isospinSwap4 * pnNambu4H 0 0 0 0 0 ΔT1 ΔT0 * isospinSwap4 =
      pnNambu4H 0 0 0 0 0 ΔT1 (-ΔT0) := by
    ext i j a b
    fin_cases i <;> fin_cases j <;>
      simp [isospinSwap4, pnNambu4H, Matrix.mul_apply, Fin.sum_univ_four,
        Matrix.one_apply, matConj, sub_eq_add_neg, add_comm]
  rw [hconj]
  refine ⟨?_, ?_⟩
  · ext i j a b
    fin_cases i <;> fin_cases j <;>
      simp [pnNambu4H, matConj] <;> ring
  · ext i j a b
    fin_cases i <;> fin_cases j <;>
      simp [pnNambu4H, matConj] <;> ring

end IsospinPeirceDecomposition

section Concrete4N8WitnessAndNonCommutativity

/-- Concrete `n = 2` (`4N = 8`) Hermitian single-particle block. -/
def concreteHp2 : Matrix (Fin 2) (Fin 2) ℂ :=
  !![-10, 1; 1, -8]

/-- Concrete `n = 2` (`4N = 8`) Hermitian neutron block. -/
def concreteHn2 : Matrix (Fin 2) (Fin 2) ℂ :=
  !![-11, 0; 0, -9]

/-- Concrete `n = 2` antisymmetric `T = 1` pairing block (`ΔT1ᵀ = -ΔT1`). -/
def concreteDeltaT1_2 : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 2; -2, 0]

/-- Concrete `n = 2` symmetric `T = 0` pairing block (`ΔT0ᵀ = ΔT0`). -/
def concreteDeltaT0_2 : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 0; 0, -1]

/-- Concrete `4N = 8` (`n = 2`) proton–neutron Nambu–Gor'kov Hamiltonian with simultaneous
`T = 1` and `T = 0` pairing. -/
def concretePnNambu4H_8 :
    Matrix (Fin 4) (Fin 4) (Matrix (Fin 2) (Fin 2) ℂ) :=
  pnNambu4H concreteHp2 concreteHn2 0
    concreteDeltaT1_2 concreteDeltaT1_2 concreteDeltaT1_2 concreteDeltaT0_2

theorem concretePnNambu4H_8_hermitian_and_chargeConj :
    concretePnNambu4H_8ᴴ = concretePnNambu4H_8 ∧
    chargeConj4 * blockConj4 concretePnNambu4H_8 * chargeConj4 = -concretePnNambu4H_8 := by
  refine ⟨?_, ?_⟩
  · refine pnNambu4H_hermitian ?_ ?_ ?_ ?_ ?_ ?_
    · ext i j; fin_cases i <;> fin_cases j <;> simp [concreteHp2, Matrix.conjTranspose_apply]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [concreteHn2, Matrix.conjTranspose_apply]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [concreteDeltaT1_2, Matrix.transpose_apply]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [concreteDeltaT1_2, Matrix.transpose_apply]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [concreteDeltaT1_2, Matrix.transpose_apply]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [concreteDeltaT0_2, Matrix.transpose_apply]
  · exact pnNambu4H_charge_conjugation concreteHp2 concreteHn2 0
      concreteDeltaT1_2 concreteDeltaT1_2 concreteDeltaT1_2 concreteDeltaT0_2

/-- Explicit T16 non-commutativity witness for `Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem mat2C_noncomm_witness :
    ∃ X Y : Matrix (Fin 2) (Fin 2) ℂ, X * Y ≠ Y * X := by
  refine ⟨!![0, 1; 0, 0], !![1, 0; 0, 0], ?_⟩
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h01

/-- Explicit T16 non-commutativity witness for `Matrix (Fin 2) (Fin 2) (Matrix (Fin n) (Fin n) ℂ)`. -/
theorem iso2BlockN_noncomm_witness {n : ℕ} [NeZero n] :
    ∃ X Y : Matrix (Fin 2) (Fin 2) (Matrix (Fin n) (Fin n) ℂ), X * Y ≠ Y * X := by
  refine ⟨!![0, 1; 0, 0], !![1, 0; 0, 0], ?_⟩
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (Matrix (Fin n) (Fin n) ℂ) => M 0 1) h
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h01

/-- Explicit T16 non-commutativity witness for `Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) ℂ)`. -/
theorem iso2Block_noncomm_witness :
    ∃ X Y : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) ℂ), X * Y ≠ Y * X := by
  refine ⟨!![0, 1; 0, 0], !![1, 0; 0, 0], ?_⟩
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) ℂ) => M 0 1) h
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h01

/-- Explicit T16 non-commutativity witness for `Matrix (Fin 4) (Fin 4) (Matrix (Fin 2) (Fin 2) ℂ)`. -/
theorem pn4Block2_noncomm_witness :
    ∃ X Y : Matrix (Fin 4) (Fin 4) (Matrix (Fin 2) (Fin 2) ℂ), X * Y ≠ Y * X := by
  refine ⟨!![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0],
          !![1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0], ?_⟩
  intro h
  have h01 := congrArg
    (fun M : Matrix (Fin 4) (Fin 4) (Matrix (Fin 2) (Fin 2) ℂ) => M 0 1) h
  simp [Matrix.mul_apply, Fin.sum_univ_four] at h01

/-- Explicit T16 non-commutativity witness for `Matrix (Fin 4) (Fin 4) (Matrix (Fin n) (Fin n) A)`. -/
theorem pn4Block_noncomm_witness {n : ℕ} [NeZero n] {A : Type*} [Ring A] [Nontrivial A] :
    ∃ X Y : Matrix (Fin 4) (Fin 4) (Matrix (Fin n) (Fin n) A), X * Y ≠ Y * X := by
  refine ⟨!![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0],
          !![1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0], ?_⟩
  intro h
  have h01 := congrArg
    (fun M : Matrix (Fin 4) (Fin 4) (Matrix (Fin n) (Fin n) A) => M 0 1) h
  simp [Matrix.mul_apply, Fin.sum_univ_four] at h01

end Concrete4N8WitnessAndNonCommutativity

end InfoGeometry.Nuclear.IsospinNambuFourBlockDoubling
