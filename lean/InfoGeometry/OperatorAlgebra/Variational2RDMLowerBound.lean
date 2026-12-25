/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Real.Star
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Set.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Variational 2-RDM Lower Bounds, CAR P/Q/G Maps, and Slater Positivity

This module formalizes the mathematical backbone of variational 2-electron reduced
density matrix (v2RDM) semidefinite-programming lower bounds:

1. **Convex-relaxation two-sided bracketing & PSD trace dual bounds**:
   - Under `Ansatz ⊆ Exact ⊆ Relaxed`, minimizing over a convex outer relaxation
     `Relaxed` yields a certified lower bound `E_sdp ≤ E_exact`, while any ansatz
     state yields an upper bound `E_exact ≤ E_var` (`v2rdm_bracketing_chain`).
   - Trace inner product of positive semidefinite matrices is nonnegative:
     `trace (A * (Xᴴ * X)) ≥ 0`, `trace ((Xᵀ * X) * (Yᵀ * Y)) ≥ 0`, and
     `trace (A * B) ≥ 0` for any `A, B : Matrix n n ℝ` with `A.PosSemidef` and
     `B.PosSemidef` via the spectral theorem (`trace_mul_nonneg_of_posSemidef`),
     yielding `sdp_dual_feasibility_lower_bound`.
2. **Exact finite-mode CAR `P / Q / G` maps, contractions, and Slater positivity**:
   - Explicit 2-RDM matrix `twoRDMMatrix` (`P`), 2-hole matrix `carQMatrix` (`Q`)
     and its antisymmetrized sibling `carQAntisymMatrix`, and particle-hole matrix
     `carGMatrix` (`G`).
   - Exact transpose symmetry under `IsHermitian2RDM`, Slater-determinant 2-RDM
     `slaterD2`, partial contractions (`slaterD2_contraction`, `carG_contraction`,
     `carQ_contraction`, `carQAntisym_contraction`), and positive semidefiniteness
     (`slaterP_posSemidef`, `slaterG_posSemidef`, `slaterQAntisym_posSemidef`, and
     `slaterQ_ordered_quadForm_nonneg` on ordered-pair vectors).
-/

namespace InfoGeometry.OperatorAlgebra.Variational2RDMLowerBound

open Matrix

/-! ### 1. Convex-relaxation bracketing & PSD trace duality -/

section Bracketing

/-- A lower bound over any outer relaxation `Relaxed ⊇ Exact` lower-bounds the
exact ground-state energy attained on `Exact`. -/
theorem v2rdm_sdp_le_exact {S : Type*} (E : S → ℝ) (Exact Relaxed : Set S)
    (hER : Exact ⊆ Relaxed) (E_sdp E_exact : ℝ) (e_opt : S)
    (hsdp : ∀ r ∈ Relaxed, E_sdp ≤ E r) (he : e_opt ∈ Exact) (hatt : E e_opt = E_exact) :
    E_sdp ≤ E_exact := by
  rw [← hatt]
  exact hsdp e_opt (hER he)

/-- Any state in a variational ansatz `Ansatz ⊆ Exact` upper-bounds the exact
ground-state energy. -/
theorem v2rdm_exact_le_var {S : Type*} (E : S → ℝ) (Ansatz Exact : Set S)
    (hAE : Ansatz ⊆ Exact) (E_exact E_var : ℝ) (v : S)
    (hexact : ∀ e ∈ Exact, E_exact ≤ E e) (hv : v ∈ Ansatz) (hvar : E_var = E v) :
    E_exact ≤ E_var := by
  rw [hvar]
  exact hexact v (hAE hv)

/-- Two-sided variational 2-RDM bracketing chain `E_sdp ≤ E_exact ∧ E_exact ≤ E_var`. -/
theorem v2rdm_bracketing_chain {S : Type*} (E : S → ℝ) (Ansatz Exact Relaxed : Set S)
    (hAE : Ansatz ⊆ Exact) (hER : Exact ⊆ Relaxed)
    (E_sdp E_exact E_var : ℝ) (e_opt v : S)
    (hsdp : ∀ r ∈ Relaxed, E_sdp ≤ E r) (he : e_opt ∈ Exact) (hatt : E e_opt = E_exact)
    (hexact : ∀ e ∈ Exact, E_exact ≤ E e) (hv : v ∈ Ansatz) (hvar : E_var = E v) :
    E_sdp ≤ E_exact ∧ E_exact ≤ E_var :=
  ⟨v2rdm_sdp_le_exact E Exact Relaxed hER E_sdp E_exact e_opt hsdp he hatt,
    v2rdm_exact_le_var E Ansatz Exact hAE E_exact E_var v hexact hv hvar⟩

/-- Corollary of `v2rdm_bracketing_chain`: `E_sdp ≤ E_var`. -/
theorem v2rdm_sdp_le_var {S : Type*} (E : S → ℝ) (Ansatz Exact Relaxed : Set S)
    (hAE : Ansatz ⊆ Exact) (hER : Exact ⊆ Relaxed)
    (E_sdp E_exact E_var : ℝ) (e_opt v : S)
    (hsdp : ∀ r ∈ Relaxed, E_sdp ≤ E r) (he : e_opt ∈ Exact) (hatt : E e_opt = E_exact)
    (hexact : ∀ e ∈ Exact, E_exact ≤ E e) (hv : v ∈ Ansatz) (hvar : E_var = E v) :
    E_sdp ≤ E_var := by
  have h := v2rdm_bracketing_chain E Ansatz Exact Relaxed hAE hER E_sdp E_exact E_var e_opt v
    hsdp he hatt hexact hv hvar
  exact le_trans h.1 h.2

end Bracketing

section TracePSD

/-- For any positive semidefinite matrix `A`, `trace (A * (Xᴴ * X)) ≥ 0`. -/
theorem trace_mul_conjTranspose_mul_self_nonneg {n m R : Type*} [Fintype n] [Fintype m]
    [CommRing R] [PartialOrder R] [StarRing R] [AddLeftMono R]
    {A : Matrix n n R} (hA : A.PosSemidef) (X : Matrix m n R) :
    0 ≤ Matrix.trace (A * (Xᴴ * X)) := by
  rw [Matrix.trace_mul_cycle' A Xᴴ X, ← Matrix.mul_assoc]
  exact (hA.mul_mul_conjTranspose_same X).trace_nonneg

/-- For any positive semidefinite matrix `A`, `trace (A * (X * Xᴴ)) ≥ 0`. -/
theorem trace_mul_self_mul_conjTranspose_nonneg {n m R : Type*} [Fintype n] [Fintype m]
    [CommRing R] [PartialOrder R] [StarRing R] [AddLeftMono R]
    {A : Matrix n n R} (hA : A.PosSemidef) (X : Matrix n m R) :
    0 ≤ Matrix.trace (A * (X * Xᴴ)) := by
  rw [Matrix.trace_mul_cycle' A X Xᴴ, ← Matrix.mul_assoc]
  exact (hA.conjTranspose_mul_mul_same X).trace_nonneg

/-- Real transpose version: `trace (A * (Xᵀ * X)) ≥ 0` when `A.PosSemidef`. -/
theorem trace_mul_transpose_mul_self_nonneg {n m R : Type*} [Fintype n] [Fintype m]
    [CommRing R] [PartialOrder R] [StarRing R] [TrivialStar R] [AddLeftMono R]
    {A : Matrix n n R} (hA : A.PosSemidef) (X : Matrix m n R) :
    0 ≤ Matrix.trace (A * (Xᵀ * X)) := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    trace_mul_conjTranspose_mul_self_nonneg hA X

/-- Real transpose version: `trace (A * (X * Xᵀ)) ≥ 0` when `A.PosSemidef`. -/
theorem trace_mul_self_mul_transpose_nonneg {n m R : Type*} [Fintype n] [Fintype m]
    [CommRing R] [PartialOrder R] [StarRing R] [TrivialStar R] [AddLeftMono R]
    {A : Matrix n n R} (hA : A.PosSemidef) (X : Matrix n m R) :
    0 ≤ Matrix.trace (A * (X * Xᵀ)) := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    trace_mul_self_mul_conjTranspose_nonneg hA X

/-- Factorized Gram trace nonnegativity: `0 ≤ trace ((Xᵀ * X) * (Yᵀ * Y))`. -/
theorem trace_mul_factorized_nonneg {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]
    (X : Matrix m n ℝ) (Y : Matrix k n ℝ) :
    0 ≤ Matrix.trace ((Xᵀ * X) * (Yᵀ * Y)) := by
  have hX : (Xᵀ * X).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self X
  exact trace_mul_transpose_mul_self_nonneg hX Y

/-- Trace inner product of two positive semidefinite real matrices is nonnegative. -/
theorem trace_mul_nonneg_of_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ Matrix.trace (A * B) := by
  have hB_spec := hB.isHermitian.spectral_theorem
  rw [hB_spec, Unitary.conjStarAlgAut_apply]
  set U : Matrix n n ℝ := (hB.isHermitian.eigenvectorUnitary : Matrix n n ℝ)
  set d : n → ℝ := hB.isHermitian.eigenvalues
  have hd_eq : RCLike.ofReal ∘ d = d := by
    ext i
    simp [RCLike.ofReal_real_eq_id]
  rw [hd_eq, Matrix.star_eq_conjTranspose,
    Matrix.trace_mul_cycle' A (U * diagonal d) Uᴴ,
    ← Matrix.mul_assoc A U (diagonal d),
    ← Matrix.mul_assoc Uᴴ (A * U) (diagonal d),
    ← Matrix.mul_assoc Uᴴ A U]
  have hUAU : (Uᴴ * A * U).PosSemidef := hA.conjTranspose_mul_mul_same U
  change 0 ≤ ∑ i : n, ((Uᴴ * A * U) * diagonal d) i i
  refine Finset.sum_nonneg fun i _ => ?_
  rw [Matrix.mul_diagonal]
  exact mul_nonneg hUAU.diag_nonneg (hB.eigenvalues_nonneg i)

/-- Dual-feasibility certificate: if `E r - E_sdp = trace (Dual r * Primal r)`
with both `Dual r` and `Primal r` positive semidefinite on `Relaxed`, then
`E_sdp ≤ E r` for all `r ∈ Relaxed`. -/
theorem sdp_dual_feasibility_lower_bound {S n : Type*} [Fintype n] [DecidableEq n]
    (E : S → ℝ) (Relaxed : Set S) (E_sdp : ℝ)
    (Dual Primal : S → Matrix n n ℝ)
    (hgap : ∀ r ∈ Relaxed, E r - E_sdp = Matrix.trace (Dual r * Primal r))
    (hDual : ∀ r ∈ Relaxed, (Dual r).PosSemidef)
    (hPrimal : ∀ r ∈ Relaxed, (Primal r).PosSemidef) :
    ∀ r ∈ Relaxed, E_sdp ≤ E r := by
  intro r hr
  have htr : 0 ≤ Matrix.trace (Dual r * Primal r) :=
    trace_mul_nonneg_of_posSemidef (hDual r hr) (hPrimal r hr)
  exact le_of_sub_nonneg (hgap r hr ▸ htr)

/-- End-to-end dual-feasible SDP lower and variational upper bracketing. -/
theorem v2rdm_sdp_dual_bracketing {S n : Type*} [Fintype n] [DecidableEq n]
    (E : S → ℝ) (Ansatz Exact Relaxed : Set S)
    (hAE : Ansatz ⊆ Exact) (hER : Exact ⊆ Relaxed)
    (E_sdp E_exact E_var : ℝ) (e_opt v : S)
    (Dual Primal : S → Matrix n n ℝ)
    (hgap : ∀ r ∈ Relaxed, E r - E_sdp = Matrix.trace (Dual r * Primal r))
    (hDual : ∀ r ∈ Relaxed, (Dual r).PosSemidef)
    (hPrimal : ∀ r ∈ Relaxed, (Primal r).PosSemidef)
    (he : e_opt ∈ Exact) (hatt : E e_opt = E_exact)
    (hexact : ∀ e ∈ Exact, E_exact ≤ E e) (hv : v ∈ Ansatz) (hvar : E_var = E v) :
    E_sdp ≤ E_exact ∧ E_exact ≤ E_var :=
  v2rdm_bracketing_chain E Ansatz Exact Relaxed hAE hER E_sdp E_exact E_var e_opt v
    (sdp_dual_feasibility_lower_bound E Relaxed E_sdp Dual Primal hgap hDual hPrimal)
    he hatt hexact hv hvar

end TracePSD

/-! ### 2. Finite-mode CAR P / Q / G maps, contractions, and Slater PSD -/

section CARMatrices

/-- The 2-RDM (`P`) matrix `P((p, q), (r, s)) = D2 p q r s`. -/
def twoRDMMatrix {ι R : Type*} (D2 : ι → ι → ι → ι → R) :
    Matrix (ι × ι) (ι × ι) R :=
  fun pq rs => D2 pq.1 pq.2 rs.1 rs.2

/-- The CAR 2-hole `Q` matrix without the `- δ_{ps} δ_{qr}` exchange delta:
`δ_{pr} δ_{qs} - δ_{pr} D1[q,s] - δ_{qs} D1[p,r] + δ_{ps} D1[q,r] + δ_{qr} D1[p,s] + D2[p,q,r,s]`. -/
def carQMatrix {ι R : Type*} [DecidableEq ι] [Ring R]
    (D1 : Matrix ι ι R) (D2 : ι → ι → ι → ι → R) :
    Matrix (ι × ι) (ι × ι) R :=
  fun ⟨p, q⟩ ⟨r, s⟩ =>
    (if p = r ∧ q = s then 1 else 0)
    - (if p = r then D1 q s else 0)
    - (if q = s then D1 p r else 0)
    + (if p = s then D1 q r else 0)
    + (if q = r then D1 p s else 0)
    + D2 p q r s

/-- The antisymmetrized CAR 2-hole `Q` matrix (`⟨a_p a_q a_s† a_r†⟩`):
`δ_{pr} δ_{qs} - δ_{ps} δ_{qr} - δ_{pr} D1[q,s] - δ_{qs} D1[p,r] + δ_{ps} D1[q,r] + δ_{qr} D1[p,s] + D2[p,q,r,s]`. -/
def carQAntisymMatrix {ι R : Type*} [DecidableEq ι] [Ring R]
    (D1 : Matrix ι ι R) (D2 : ι → ι → ι → ι → R) :
    Matrix (ι × ι) (ι × ι) R :=
  fun ⟨p, q⟩ ⟨r, s⟩ =>
    (if p = r ∧ q = s then 1 else 0)
    - (if p = s ∧ q = r then 1 else 0)
    - (if p = r then D1 q s else 0)
    - (if q = s then D1 p r else 0)
    + (if p = s then D1 q r else 0)
    + (if q = r then D1 p s else 0)
    + D2 p q r s

/-- The CAR particle-hole `G` matrix (`⟨a_p† a_q a_s† a_r⟩`):
`δ_{qs} D1[p,r] + D2[p,s,q,r]`. -/
def carGMatrix {ι R : Type*} [DecidableEq ι] [Zero R] [Add R]
    (D1 : Matrix ι ι R) (D2 : ι → ι → ι → ι → R) :
    Matrix (ι × ι) (ι × ι) R :=
  fun ⟨p, q⟩ ⟨r, s⟩ =>
    (if q = s then D1 p r else 0) + D2 p s q r

/-- The particle-hole `G` matrix in explicit operator-Gram order
`G((p,q),(r,s)) = ⟨(a_p† a_q)† (a_r† a_s)⟩`.

With the repository convention `D2[a,b,c,d] = ⟨a_a† a_b† a_d a_c⟩`, the CAR
identity gives `δ_pr D1[q,s] - D2[q,r,s,p]`.  This ordering is the simultaneous
pair-swap reindexing of `carGMatrix`; it makes the Gram convention explicit. -/
def carGGramMatrix {ι R : Type*} [DecidableEq ι] [CommRing R]
    (D1 : Matrix ι ι R) (D2 : ι → ι → ι → ι → R) :
    Matrix (ι × ι) (ι × ι) R :=
  fun ⟨p, q⟩ ⟨r, s⟩ =>
    (if p = r then D1 q s else 0) - D2 q r s p

/-- Symmetry and fermionic antisymmetry conditions for a real 1-RDM / 2-RDM pair. -/
structure IsHermitian2RDM {ι R : Type*} [Neg R]
    (D1 : Matrix ι ι R) (D2 : ι → ι → ι → ι → R) : Prop where
  d1_symm : D1ᵀ = D1
  d2_pair_symm : ∀ p q r s, D2 p q r s = D2 r s p q
  d2_antisymm_left : ∀ p q r s, D2 q p r s = -D2 p q r s
  d2_antisymm_right : ∀ p q r s, D2 p q s r = -D2 p q r s

/-- `twoRDMMatrix D2` is symmetric under `(p, q) ↔ (r, s)` when `D2` is pair-symmetric. -/
theorem twoRDMMatrix_transpose {ι R : Type*} {D2 : ι → ι → ι → ι → R}
    (h_pair : ∀ p q r s, D2 p q r s = D2 r s p q) :
    (twoRDMMatrix D2)ᵀ = twoRDMMatrix D2 := by
  ext ⟨p, q⟩ ⟨r, s⟩
  exact h_pair r s p q

/-- `carQMatrix D1 D2` is symmetric under `(p, q) ↔ (r, s)` when `D1` is symmetric and `D2` is
pair-symmetric. -/
theorem carQMatrix_transpose {ι R : Type*} [DecidableEq ι] [CommRing R]
    {D1 : Matrix ι ι R} {D2 : ι → ι → ι → ι → R}
    (h1 : D1ᵀ = D1) (h_pair : ∀ p q r s, D2 p q r s = D2 r s p q) :
    (carQMatrix D1 D2)ᵀ = carQMatrix D1 D2 := by
  ext ⟨p, q⟩ ⟨r, s⟩
  dsimp [carQMatrix, Matrix.transpose]
  have hsq : D1 s q = D1 q s := congr_fun (congr_fun h1 q) s
  have hrp : D1 r p = D1 p r := congr_fun (congr_fun h1 p) r
  have hsp : D1 s p = D1 p s := congr_fun (congr_fun h1 p) s
  have hrq : D1 r q = D1 q r := congr_fun (congr_fun h1 q) r
  rw [hsq, hrp, hsp, hrq, h_pair r s p q]
  simp only [eq_comm]
  ring

/-- `carQAntisymMatrix D1 D2` is symmetric under `(p, q) ↔ (r, s)` when `D1` is symmetric and
`D2` is pair-symmetric. -/
theorem carQAntisymMatrix_transpose {ι R : Type*} [DecidableEq ι] [CommRing R]
    {D1 : Matrix ι ι R} {D2 : ι → ι → ι → ι → R}
    (h1 : D1ᵀ = D1) (h_pair : ∀ p q r s, D2 p q r s = D2 r s p q) :
    (carQAntisymMatrix D1 D2)ᵀ = carQAntisymMatrix D1 D2 := by
  ext ⟨p, q⟩ ⟨r, s⟩
  dsimp [carQAntisymMatrix, Matrix.transpose]
  have hsq : D1 s q = D1 q s := congr_fun (congr_fun h1 q) s
  have hrp : D1 r p = D1 p r := congr_fun (congr_fun h1 p) r
  have hsp : D1 s p = D1 p s := congr_fun (congr_fun h1 p) s
  have hrq : D1 r q = D1 q r := congr_fun (congr_fun h1 q) r
  rw [hsq, hrp, hsp, hrq, h_pair r s p q]
  simp only [eq_comm, and_comm]
  ring

/-- `carGMatrix D1 D2` is symmetric under `(p, q) ↔ (r, s)` for any `IsHermitian2RDM D1 D2`. -/
theorem carGMatrix_transpose {ι R : Type*} [DecidableEq ι] [CommRing R]
    {D1 : Matrix ι ι R} {D2 : ι → ι → ι → ι → R}
    (h : IsHermitian2RDM D1 D2) :
    (carGMatrix D1 D2)ᵀ = carGMatrix D1 D2 := by
  ext ⟨p, q⟩ ⟨r, s⟩
  dsimp [carGMatrix, Matrix.transpose]
  have hrp : D1 r p = D1 p r := congr_fun (congr_fun h.d1_symm p) r
  have hd2 : D2 r q s p = D2 p s q r := by
    rw [h.d2_antisymm_left q r s p, h.d2_antisymm_right q r p s, neg_neg, h.d2_pair_symm q r p s]
  rw [hrp, hd2]
  simp only [eq_comm]

/-- The operator-Gram indexing equals the existing `G` matrix after swapping each
ordered pair.  The only density symmetry needed is antisymmetry in the last
two slots of `D2`. -/
theorem carGGramMatrix_eq_reindexed_carG {ι R : Type*} [DecidableEq ι] [CommRing R]
    (D1 : Matrix ι ι R) (D2 : ι → ι → ι → ι → R)
    (h_antisymm : ∀ p q r s, D2 p q s r = -D2 p q r s) :
    carGGramMatrix D1 D2 =
      (carGMatrix D1 D2).submatrix (Equiv.prodComm ι ι) (Equiv.prodComm ι ι) := by
  ext ⟨p, q⟩ ⟨r, s⟩
  dsimp [carGGramMatrix, carGMatrix, Matrix.submatrix]
  have h := h_antisymm q r p s
  rw [h]
  simp only [eq_comm]
  ring

/-- Reindexing the pair labels by `Equiv.prodComm` preserves positive
semidefiniteness, so the explicit operator-Gram convention inherits PSD from
the existing particle-hole matrix. -/
theorem carGGramMatrix_posSemidef_of_carG {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D1 : Matrix ι ι ℝ} {D2 : ι → ι → ι → ι → ℝ}
    (h_antisymm : ∀ p q r s, D2 p q s r = -D2 p q r s)
    (hG : (carGMatrix D1 D2).PosSemidef) :
    (carGGramMatrix D1 D2).PosSemidef := by
  rw [carGGramMatrix_eq_reindexed_carG D1 D2 h_antisymm]
  exact (Matrix.posSemidef_submatrix_equiv (Equiv.prodComm ι ι)).2 hG

/-! ### 2b. Antisymmetric two-body tensor normalization -/

/-- In a full ordered four-index sum, antisymmetry of both the coefficient
tensor and the fermionic monomial makes the four pair permutations equal.
Thus a `1/4` prefactor recovers one representative term (over a coefficient
field where `4` is invertible). -/
theorem antisym_pairing_four_permutations {ι R : Type*} [CommRing R]
    (V A : ι → ι → ι → ι → R) (p q r s : ι)
    (hVleft : ∀ p q r s, V q p r s = -V p q r s)
    (hVright : ∀ p q r s, V p q s r = -V p q r s)
    (hAleft : ∀ p q r s, A q p r s = -A p q r s)
    (hAright : ∀ p q r s, A p q s r = -A p q r s) :
    V p q r s * A p q r s + V q p r s * A q p r s +
      V p q s r * A p q s r + V q p s r * A q p s r =
        4 * (V p q r s * A p q r s) := by
  have hVboth : V q p s r = V p q r s := by
    calc
      V q p s r = -V q p r s := hVright q p r s
      _ = -(-V p q r s) := by rw [hVleft p q r s]
      _ = V p q r s := by ring
  have hAboth : A q p s r = A p q r s := by
    calc
      A q p s r = -A q p r s := hAright q p r s
      _ = -(-A p q r s) := by rw [hAleft p q r s]
      _ = A p q r s := by ring
  rw [hVleft p q r s, hAleft p q r s,
    hVright p q r s, hAright p q r s, hVboth, hAboth]
  ring

end CARMatrices

section SlaterContractions

/-- Slater-determinant (Hartree–Fock) 2-RDM built from a 1-RDM `D1`:
`D2[p, q, r, s] = D1[p, r] * D1[q, s] - D1[p, s] * D1[q, r]`. -/
def slaterD2 {ι R : Type*} [CommRing R] (D1 : Matrix ι ι R) (p q r s : ι) : R :=
  D1 p r * D1 q s - D1 p s * D1 q r

/-- Any symmetric 1-RDM induces a Hermitian/antisymmetric Slater 2-RDM. -/
theorem slaterD2_isHermitian2RDM {ι R : Type*} [CommRing R]
    {D1 : Matrix ι ι R} (h1 : D1ᵀ = D1) :
    IsHermitian2RDM D1 (slaterD2 D1) where
  d1_symm := h1
  d2_pair_symm p q r s := by
    dsimp [slaterD2]
    have hpr : D1 r p = D1 p r := congr_fun (congr_fun h1 p) r
    have hqs : D1 s q = D1 q s := congr_fun (congr_fun h1 q) s
    have hps : D1 s p = D1 p s := congr_fun (congr_fun h1 p) s
    have hqr : D1 r q = D1 q r := congr_fun (congr_fun h1 q) r
    rw [hpr, hqs, hps, hqr]
    rw [mul_comm (D1 p s) (D1 q r)]
  d2_antisymm_left p q r s := by
    dsimp [slaterD2]
    rw [← neg_sub, mul_comm (D1 q r) (D1 p s), mul_comm (D1 q s) (D1 p r)]
  d2_antisymm_right p q r s := by
    dsimp [slaterD2]
    rw [← neg_sub]

/-- Partial contraction of an idempotent Slater 2-RDM:
`∑ q, slaterD2 D1 p q r q = (D1.trace - 1) * D1 p r`. -/
theorem slaterD2_contraction {ι R : Type*} [Fintype ι] [CommRing R]
    (D1 : Matrix ι ι R) (h_idem : D1 * D1 = D1) (p r : ι) :
    (∑ q : ι, slaterD2 D1 p q r q) = (D1.trace - 1) * D1 p r := by
  dsimp [slaterD2]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hmul : (∑ q : ι, D1 p q * D1 q r) = D1 p r := by
    rw [← Matrix.mul_apply, h_idem]
  rw [hmul]
  change D1 p r * D1.trace - D1 p r = (D1.trace - 1) * D1 p r
  ring

/-- Total trace of an idempotent Slater 2-RDM:
`∑ p, ∑ q, slaterD2 D1 p q p q = D1.trace * (D1.trace - 1)`. -/
theorem slaterD2_trace_total {ι R : Type*} [Fintype ι] [CommRing R]
    (D1 : Matrix ι ι R) (h_idem : D1 * D1 = D1) :
    (∑ p : ι, ∑ q : ι, slaterD2 D1 p q p q) = D1.trace * (D1.trace - 1) := by
  simp_rw [slaterD2_contraction D1 h_idem]
  rw [← Finset.mul_sum]
  change (D1.trace - 1) * D1.trace = D1.trace * (D1.trace - 1)
  ring

/-- Partial contraction of the particle-hole `G`-matrix:
`∑ q, G((p, q), (r, q)) = (|ι| - N_e + 1) * D1[p, r]`. -/
theorem carG_contraction {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (D1 : Matrix ι ι R) (D2 : ι → ι → ι → ι → R) (N_e : R)
    (h_herm : IsHermitian2RDM D1 D2)
    (hD2 : ∀ p r, (∑ q : ι, D2 p q r q) = (N_e - 1) * D1 p r) (p r : ι) :
    (∑ q : ι, carGMatrix D1 D2 (p, q) (r, q)) =
      ((Fintype.card ι : R) - N_e + 1) * D1 p r := by
  have h0 : (∑ q : ι, carGMatrix D1 D2 (p, q) (r, q)) =
      (∑ _q : ι, D1 p r) + ∑ q : ι, D2 p q q r := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    change (if q = q then D1 p r else 0) + D2 p q q r = D1 p r + D2 p q q r
    simp
  have h1 : (∑ _q : ι, D1 p r) = (Fintype.card ι : R) * D1 p r := by
    simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h2 : (∑ q : ι, D2 p q q r) = -((N_e - 1) * D1 p r) := by
    have hneg : ∀ q : ι, D2 p q q r = -D2 p q r q := fun q => h_herm.d2_antisymm_right p q r q
    simp_rw [hneg, Finset.sum_neg_distrib, hD2 p r]
  rw [h0, h1, h2]
  simp only [sub_eq_add_neg, add_mul, mul_add, neg_mul, one_mul]
  abel

/-- Partial contraction of `carQMatrix`:
`∑ q, Q((p, q), (r, q)) = (|ι| - N_e) * δ_{pr} + (N_e + 1 - |ι|) * D1[p, r]`. -/
theorem carQ_contraction {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (D1 : Matrix ι ι R) (D2 : ι → ι → ι → ι → R) (N_e : R)
    (htr : D1.trace = N_e)
    (hD2 : ∀ p r, (∑ q : ι, D2 p q r q) = (N_e - 1) * D1 p r) (p r : ι) :
    (∑ q : ι, carQMatrix D1 D2 (p, q) (r, q)) =
      ((Fintype.card ι : R) - N_e) * (if p = r then 1 else 0) +
        (N_e + 1 - (Fintype.card ι : R)) * D1 p r := by
  have hsplit : (∑ q : ι, carQMatrix D1 D2 (p, q) (r, q)) =
      (((((∑ _q : ι, (if p = r then (1 : R) else 0)) -
          ∑ q : ι, (if p = r then D1 q q else 0)) -
          ∑ _q : ι, D1 p r) +
          ∑ q : ι, (if p = q then D1 q r else 0)) +
          ∑ q : ι, (if q = r then D1 p q else 0)) +
          ∑ q : ι, D2 p q r q := by
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    change ((if p = r ∧ q = q then (1 : R) else 0) - (if p = r then D1 q q else 0) -
        (if q = q then D1 p r else 0) + (if p = q then D1 q r else 0) +
        (if q = r then D1 p q else 0) + D2 p q r q) = _
    simp
  have h1 : (∑ _q : ι, (if p = r then (1 : R) else 0)) =
      (Fintype.card ι : R) * (if p = r then 1 else 0) := by
    simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h2 : (∑ q : ι, (if p = r then D1 q q else 0)) = N_e * (if p = r then 1 else 0) := by
    by_cases hpr : p = r
    · simp only [hpr, ↓reduceIte, mul_one]
      exact htr
    · simp [hpr]
  have h3 : (∑ _q : ι, D1 p r) = (Fintype.card ι : R) * D1 p r := by
    simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h4 : (∑ q : ι, (if p = q then D1 q r else 0)) = D1 p r :=
    Fintype.sum_ite_eq p (fun q => D1 q r)
  have h5 : (∑ q : ι, (if q = r then D1 p q else 0)) = D1 p r :=
    Fintype.sum_ite_eq' r (fun q => D1 p q)
  rw [hsplit, h1, h2, h3, h4, h5, hD2 p r]
  simp only [sub_eq_add_neg, add_mul, mul_add, neg_mul, one_mul]
  abel

/-- Partial contraction of `carQAntisymMatrix`:
`∑ q, Q_asym((p, q), (r, q)) = (|ι| - N_e - 1) * δ_{pr} + (N_e + 1 - |ι|) * D1[p, r]`. -/
theorem carQAntisym_contraction {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (D1 : Matrix ι ι R) (D2 : ι → ι → ι → ι → R) (N_e : R)
    (htr : D1.trace = N_e)
    (hD2 : ∀ p r, (∑ q : ι, D2 p q r q) = (N_e - 1) * D1 p r) (p r : ι) :
    (∑ q : ι, carQAntisymMatrix D1 D2 (p, q) (r, q)) =
      ((Fintype.card ι : R) - N_e - 1) * (if p = r then 1 else 0) +
        (N_e + 1 - (Fintype.card ι : R)) * D1 p r := by
  have hsplit :
      (∑ q : ι, carQAntisymMatrix D1 D2 (p, q) (r, q)) =
        (∑ q : ι, carQMatrix D1 D2 (p, q) (r, q)) -
          ∑ q : ι, (if p = q ∧ q = r then (1 : R) else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    dsimp [carQAntisymMatrix, carQMatrix]
    abel
  have hextra : (∑ q : ι, (if p = q ∧ q = r then (1 : R) else 0)) =
      (if p = r then 1 else 0) := by
    by_cases hpr : p = r
    · subst hpr
      have heq : ∀ q : ι, (if p = q ∧ q = p then (1 : R) else 0) = (if p = q then 1 else 0) := by
        intro q
        by_cases h : p = q <;> simp [h, eq_comm]
      simp_rw [heq]
      rw [Fintype.sum_ite_eq p (fun _ => (1 : R))]
      simp
    · have hzero : ∀ q : ι, (if p = q ∧ q = r then (1 : R) else 0) = 0 := by
        intro q
        by_cases h : p = q ∧ q = r
        · exact absurd (h.1.trans h.2) hpr
        · simp [h]
      simp [hzero, hpr]
  rw [hsplit, carQ_contraction D1 D2 N_e htr hD2 p r, hextra]
  simp only [sub_eq_add_neg, add_mul, mul_add, neg_mul, one_mul]
  abel

end SlaterContractions

section SlaterPositivity

/-- Bilinear factorization identity for Kronecker products of symmetric idempotent matrices. -/
private lemma sum_sum_kron_proj_mul {ι : Type*} [Fintype ι]
    {A B : Matrix ι ι ℝ}
    (hA_idem : A * A = A) (hA_symm : Aᵀ = A)
    (hB_idem : B * B = B) (hB_symm : Bᵀ = B)
    (u v : ι × ι → ℝ) :
    ∑ a : ι, ∑ b : ι,
      (∑ p : ι, ∑ q : ι, A a p * B b q * u (p, q)) *
      (∑ r : ι, ∑ s : ι, A a r * B b s * v (r, s)) =
    ∑ p : ι, ∑ q : ι, ∑ r : ι, ∑ s : ι,
      A p r * B q s * u (p, q) * v (r, s) := by
  have hA_col : ∀ p r : ι, ∑ a : ι, A a p * A a r = A p r := by
    intro p r
    calc
      ∑ a : ι, A a p * A a r = ∑ a : ι, A p a * A a r := by
        refine Finset.sum_congr rfl fun a _ => ?_
        have hsym : A a p = A p a := by
          calc
            A a p = Aᵀ p a := (Matrix.transpose_apply A p a).symm
            _ = A p a := by rw [hA_symm]
        rw [hsym]
      _ = (A * A) p r := (Matrix.mul_apply (M := A) (N := A) (i := p) (k := r)).symm
      _ = A p r := by rw [hA_idem]
  have hB_col : ∀ q s : ι, ∑ b : ι, B b q * B b s = B q s := by
    intro q s
    calc
      ∑ b : ι, B b q * B b s = ∑ b : ι, B q b * B b s := by
        refine Finset.sum_congr rfl fun b _ => ?_
        have hsym : B b q = B q b := by
          calc
            B b q = Bᵀ q b := (Matrix.transpose_apply B q b).symm
            _ = B q b := by rw [hB_symm]
        rw [hsym]
      _ = (B * B) q s := (Matrix.mul_apply (M := B) (N := B) (i := q) (k := s)).symm
      _ = B q s := by rw [hB_idem]
  calc
    ∑ a : ι, ∑ b : ι,
        (∑ p : ι, ∑ q : ι, A a p * B b q * u (p, q)) *
        (∑ r : ι, ∑ s : ι, A a r * B b s * v (r, s))
      = ∑ ab : ι × ι, ∑ pq : ι × ι, ∑ rs : ι × ι,
          (A ab.1 pq.1 * B ab.2 pq.2 * u pq) * (A ab.1 rs.1 * B ab.2 rs.2 * v rs) := by
        rw [← Fintype.sum_prod_type
          (fun ab : ι × ι =>
            (∑ p : ι, ∑ q : ι, A ab.1 p * B ab.2 q * u (p, q)) *
            (∑ r : ι, ∑ s : ι, A ab.1 r * B ab.2 s * v (r, s)))]
        refine Finset.sum_congr rfl fun ab _ => ?_
        rw [← Fintype.sum_prod_type (fun pq : ι × ι => A ab.1 pq.1 * B ab.2 pq.2 * u pq),
          ← Fintype.sum_prod_type (fun rs : ι × ι => A ab.1 rs.1 * B ab.2 rs.2 * v rs)]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun pq _ => ?_
        rw [Finset.mul_sum]
    _ = ∑ pq : ι × ι, ∑ rs : ι × ι, ∑ ab : ι × ι,
          (A ab.1 pq.1 * B ab.2 pq.2 * u pq) * (A ab.1 rs.1 * B ab.2 rs.2 * v rs) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun pq _ => Finset.sum_comm
    _ = ∑ pq : ι × ι, ∑ rs : ι × ι,
          (∑ a : ι, A a pq.1 * A a rs.1) * (∑ b : ι, B b pq.2 * B b rs.2) * u pq * v rs := by
        refine Finset.sum_congr rfl fun pq _ => Finset.sum_congr rfl fun rs _ => ?_
        have hrhs :
            (∑ a : ι, A a pq.1 * A a rs.1) * (∑ b : ι, B b pq.2 * B b rs.2) * u pq * v rs =
              ∑ a : ι, ∑ b : ι,
                (A a pq.1 * B b pq.2 * u pq) * (A a rs.1 * B b rs.2 * v rs) := by
          rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun b _ => ?_
          ac_rfl
        rw [Fintype.sum_prod_type
          (fun ab : ι × ι =>
            (A ab.1 pq.1 * B ab.2 pq.2 * u pq) * (A ab.1 rs.1 * B ab.2 rs.2 * v rs)),
          hrhs]
    _ = ∑ pq : ι × ι, ∑ rs : ι × ι, A pq.1 rs.1 * B pq.2 rs.2 * u pq * v rs := by
        refine Finset.sum_congr rfl fun pq _ => Finset.sum_congr rfl fun rs _ => ?_
        rw [hA_col pq.1 rs.1, hB_col pq.2 rs.2]
    _ = ∑ p : ι, ∑ q : ι, ∑ r : ι, ∑ s : ι,
          A p r * B q s * u (p, q) * v (r, s) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        exact Fintype.sum_prod_type _

/-- For any symmetric idempotent real 1-RDM `D1`, the Slater 2-RDM matrix
`twoRDMMatrix (slaterD2 D1)` is positive semidefinite. -/
theorem slaterP_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D1 : Matrix ι ι ℝ} (h_idem : D1 * D1 = D1) (h_symm : D1ᵀ = D1) :
    (twoRDMMatrix (slaterD2 D1)).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · rw [Matrix.isHermitian_iff_isSymm]
    exact twoRDMMatrix_transpose (slaterD2_isHermitian2RDM h_symm).d2_pair_symm
  let xSwap : ι × ι → ℝ := fun pq => x (pq.2, pq.1)
  have hquad :
      2 * (star x ⬝ᵥ (twoRDMMatrix (slaterD2 D1) *ᵥ x)) =
        ∑ a : ι, ∑ b : ι,
          (∑ p : ι, ∑ q : ι, D1 a p * D1 b q * (x (p, q) - x (q, p))) ^ 2 := by
    have hL : ∀ a b : ι,
        (∑ p : ι, ∑ q : ι, D1 a p * D1 b q * (x (p, q) - x (q, p))) =
          (∑ p : ι, ∑ q : ι, D1 a p * D1 b q * x (p, q)) -
            (∑ p : ι, ∑ q : ι, D1 a p * D1 b q * xSwap (p, q)) := by
      intro a b
      simp_rw [mul_sub, Finset.sum_sub_distrib, xSwap]
    have hR1 := sum_sum_kron_proj_mul h_idem h_symm h_idem h_symm x x
    have hR2 := sum_sum_kron_proj_mul h_idem h_symm h_idem h_symm x xSwap
    have hR4 := sum_sum_kron_proj_mul h_idem h_symm h_idem h_symm xSwap xSwap
    have hS2 :
        (∑ p : ι, ∑ q : ι, ∑ r : ι, ∑ s : ι,
            D1 p r * D1 q s * x (p, q) * xSwap (r, s)) =
          ∑ p : ι, ∑ q : ι, ∑ r : ι, ∑ s : ι,
            D1 p s * D1 q r * x (p, q) * x (r, s) := by
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_comm]
    have hS4 :
        (∑ p : ι, ∑ q : ι, ∑ r : ι, ∑ s : ι,
            D1 p r * D1 q s * xSwap (p, q) * xSwap (r, s)) =
          ∑ p : ι, ∑ q : ι, ∑ r : ι, ∑ s : ι,
            D1 p r * D1 q s * x (p, q) * x (r, s) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
      dsimp [xSwap]
      ac_rfl
    have hRHS :
        (∑ a : ι, ∑ b : ι,
            (∑ p : ι, ∑ q : ι, D1 a p * D1 b q * (x (p, q) - x (q, p))) ^ 2) =
          2 * ((∑ p : ι, ∑ q : ι, ∑ r : ι, ∑ s : ι,
              D1 p r * D1 q s * x (p, q) * x (r, s)) -
            (∑ p : ι, ∑ q : ι, ∑ r : ι, ∑ s : ι,
              D1 p s * D1 q r * x (p, q) * x (r, s))) := by
      simp_rw [hL, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, sq]
      have hmid :
          (∑ a : ι, ∑ b : ι,
              2 * (∑ p : ι, ∑ q : ι, D1 a p * D1 b q * x (p, q)) *
                (∑ p : ι, ∑ q : ι, D1 a p * D1 b q * xSwap (p, q))) =
            2 * ∑ a : ι, ∑ b : ι,
              (∑ p : ι, ∑ q : ι, D1 a p * D1 b q * x (p, q)) *
                (∑ p : ι, ∑ q : ι, D1 a p * D1 b q * xSwap (p, q)) := by
        simp_rw [mul_assoc, ← Finset.mul_sum]
      rw [hmid, hR1, hR2, hR4, hS2, hS4]
      rw [two_mul, two_mul]
      abel
    have hLHS :
        star x ⬝ᵥ (twoRDMMatrix (slaterD2 D1) *ᵥ x) =
          (∑ p : ι, ∑ q : ι, ∑ r : ι, ∑ s : ι,
              D1 p r * D1 q s * x (p, q) * x (r, s)) -
            (∑ p : ι, ∑ q : ι, ∑ r : ι, ∑ s : ι,
              D1 p s * D1 q r * x (p, q) * x (r, s)) := by
      simp only [dotProduct, Matrix.mulVec, star_trivial, twoRDMMatrix, slaterD2]
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, Finset.mul_sum]
      have hsplit : ∀ p q : ι,
          (∑ r : ι, ∑ s : ι, x (p, q) * ((D1 p r * D1 q s - D1 p s * D1 q r) * x (r, s))) =
            (∑ r : ι, ∑ s : ι, D1 p r * D1 q s * x (p, q) * x (r, s)) -
              (∑ r : ι, ∑ s : ι, D1 p s * D1 q r * x (p, q) * x (r, s)) := by
        intro p q
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        simp only [sub_mul, mul_sub]
        ac_rfl
      simp_rw [hsplit, Finset.sum_sub_distrib]
    rw [hLHS, hRHS]
  have hnonneg :
      0 ≤ ∑ a : ι, ∑ b : ι,
        (∑ p : ι, ∑ q : ι, D1 a p * D1 b q * (x (p, q) - x (q, p))) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact le_of_mul_le_mul_left (by rw [mul_zero, hquad]; exact hnonneg)
    (by norm_num : (0 : ℝ) < 2)

/-- For any symmetric idempotent real 1-RDM `D1`, the particle-hole matrix
`carGMatrix D1 (slaterD2 D1)` is positive semidefinite. -/
theorem slaterG_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D1 : Matrix ι ι ℝ} (h_idem : D1 * D1 = D1) (h_symm : D1ᵀ = D1) :
    (carGMatrix D1 (slaterD2 D1)).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · rw [Matrix.isHermitian_iff_isSymm]
    exact carGMatrix_transpose (slaterD2_isHermitian2RDM h_symm)
  let B : Matrix ι ι ℝ := 1 - D1
  have hB_idem : B * B = B := by
    dsimp [B]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one, h_idem,
      sub_self, sub_zero]
  have hB_symm : Bᵀ = B := by
    dsimp [B]
    rw [Matrix.transpose_sub, Matrix.transpose_one, h_symm]
  have hG_entry : ∀ p q r s : ι,
      carGMatrix D1 (slaterD2 D1) (p, q) (r, s) = D1 p r * B q s + D1 p q * D1 r s := by
    intro p q r s
    have hrs : D1 s r = D1 r s := congr_fun (congr_fun h_symm r) s
    have hqs : D1 s q = D1 q s := congr_fun (congr_fun h_symm q) s
    dsimp [carGMatrix, slaterD2, B]
    rw [Matrix.one_apply, hrs, hqs]
    by_cases h : q = s <;> simp [h, sub_eq_add_neg, mul_add, add_mul, mul_assoc] <;> abel
  have hquad :
      star x ⬝ᵥ (carGMatrix D1 (slaterD2 D1) *ᵥ x) =
        (∑ a : ι, ∑ b : ι, (∑ p : ι, ∑ q : ι, D1 a p * B b q * x (p, q)) ^ 2) +
          (∑ p : ι, ∑ q : ι, D1 p q * x (p, q)) ^ 2 := by
    have h1 := sum_sum_kron_proj_mul h_idem h_symm hB_idem hB_symm x x
    simp_rw [← sq] at h1
    have h2 :
        (∑ p : ι, ∑ q : ι, D1 p q * x (p, q)) ^ 2 =
          ∑ p : ι, ∑ q : ι, ∑ r : ι, ∑ s : ι,
            D1 p q * D1 r s * x (p, q) * x (r, s) := by
      rw [sq]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
        Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
      ac_rfl
    rw [h1, h2]
    simp only [dotProduct, Matrix.mulVec, star_trivial]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, hG_entry, Finset.mul_sum]
    have hsplit : ∀ p q : ι,
        (∑ r : ι, ∑ s : ι, x (p, q) * ((D1 p r * B q s + D1 p q * D1 r s) * x (r, s))) =
          (∑ r : ι, ∑ s : ι, D1 p r * B q s * x (p, q) * x (r, s)) +
            (∑ r : ι, ∑ s : ι, D1 p q * D1 r s * x (p, q) * x (r, s)) := by
      intro p q
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [add_mul, mul_add]
      ac_rfl
    simp_rw [hsplit, Finset.sum_add_distrib]
  rw [hquad]
  exact add_nonneg
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (sq_nonneg _)

/-- For any symmetric idempotent real 1-RDM `D1`, the antisymmetrized 2-hole matrix
`carQAntisymMatrix D1 (slaterD2 D1)` equals `twoRDMMatrix (slaterD2 (1 - D1))` and is
unconditionally positive semidefinite. -/
theorem slaterQAntisym_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D1 : Matrix ι ι ℝ} (h_idem : D1 * D1 = D1) (h_symm : D1ᵀ = D1) :
    (carQAntisymMatrix D1 (slaterD2 D1)).PosSemidef := by
  have hQ_eq : carQAntisymMatrix D1 (slaterD2 D1) = twoRDMMatrix (slaterD2 (1 - D1)) := by
    ext ⟨p, q⟩ ⟨r, s⟩
    change
      ((if p = r ∧ q = s then (1 : ℝ) else 0)
        - (if p = s ∧ q = r then 1 else 0)
        - (if p = r then D1 q s else 0)
        - (if q = s then D1 p r else 0)
        + (if p = s then D1 q r else 0)
        + (if q = r then D1 p s else 0)
        + (D1 p r * D1 q s - D1 p s * D1 q r)) =
      ((1 - D1) p r * (1 - D1) q s - (1 - D1) p s * (1 - D1) q r)
    simp only [Matrix.sub_apply, Matrix.one_apply]
    have h1 : (if p = r ∧ q = s then (1 : ℝ) else 0) =
        (if p = r then 1 else 0) * (if q = s then 1 else 0) := by
      by_cases a : p = r <;> by_cases b : q = s <;> simp [a, b]
    have h2 : (if p = s ∧ q = r then (1 : ℝ) else 0) =
        (if p = s then 1 else 0) * (if q = r then 1 else 0) := by
      by_cases a : p = s <;> by_cases b : q = r <;> simp [a, b]
    have h3 : (if p = r then D1 q s else 0) = (if p = r then (1 : ℝ) else 0) * D1 q s := by
      by_cases a : p = r <;> simp [a]
    have h4 : (if q = s then D1 p r else 0) = (if q = s then (1 : ℝ) else 0) * D1 p r := by
      by_cases a : q = s <;> simp [a]
    have h5 : (if p = s then D1 q r else 0) = (if p = s then (1 : ℝ) else 0) * D1 q r := by
      by_cases a : p = s <;> simp [a]
    have h6 : (if q = r then D1 p s else 0) = (if q = r then (1 : ℝ) else 0) * D1 p s := by
      by_cases a : q = r <;> simp [a]
    rw [h1, h2, h3, h4, h5, h6]
    ring
  rw [hQ_eq]
  have hB_idem : (1 - D1) * (1 - D1) = 1 - D1 := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one, h_idem,
      sub_self, sub_zero]
  have hB_symm : (1 - D1)ᵀ = 1 - D1 := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, h_symm]
  exact slaterP_posSemidef hB_idem hB_symm

/-- On any vector `x` supported on ordered pairs `p < q`, the quadratic form of
`carQMatrix D1 (slaterD2 D1)` agrees with that of `carQAntisymMatrix D1 (slaterD2 D1)`
and is therefore nonnegative. -/
theorem slaterQ_ordered_quadForm_nonneg {ι : Type*} [Fintype ι] [LinearOrder ι]
    {D1 : Matrix ι ι ℝ} (h_idem : D1 * D1 = D1) (h_symm : D1ᵀ = D1)
    {x : ι × ι → ℝ} (hx : ∀ p q, ¬ (p < q) → x (p, q) = 0) :
    0 ≤ star x ⬝ᵥ (carQMatrix D1 (slaterD2 D1) *ᵥ x) := by
  have hdecomp :
      star x ⬝ᵥ (carQMatrix D1 (slaterD2 D1) *ᵥ x) =
        star x ⬝ᵥ (carQAntisymMatrix D1 (slaterD2 D1) *ᵥ x) +
          ∑ p : ι, ∑ q : ι, x (p, q) * x (q, p) := by
    simp only [dotProduct, Matrix.mulVec, star_trivial]
    conv_lhs => rw [Fintype.sum_prod_type]
    conv_rhs => enter [1]; rw [Fintype.sum_prod_type]
    have hrow : ∀ p q : ι,
        x (p, q) * (∑ rs : ι × ι, carQMatrix D1 (slaterD2 D1) (p, q) rs * x rs) =
          x (p, q) * (∑ rs : ι × ι, carQAntisymMatrix D1 (slaterD2 D1) (p, q) rs * x rs) +
            x (p, q) * x (q, p) := by
      intro p q
      have hdiff : ∀ rs : ι × ι,
          carQMatrix D1 (slaterD2 D1) (p, q) rs * x rs =
            carQAntisymMatrix D1 (slaterD2 D1) (p, q) rs * x rs +
              (if p = rs.2 ∧ q = rs.1 then 1 else 0) * x rs := by
        intro ⟨r, s⟩
        dsimp [carQMatrix, carQAntisymMatrix]
        simp only [sub_mul, add_mul]
        abel
      simp_rw [hdiff, Finset.sum_add_distrib, mul_add]
      congr 1
      rw [Fintype.sum_prod_type]
      have hdelta :
          (∑ r : ι, ∑ s : ι, (if p = s ∧ q = r then (1 : ℝ) else 0) * x (r, s)) = x (q, p) := by
        have hrew : ∀ r s : ι,
            (if p = s ∧ q = r then (1 : ℝ) else 0) * x (r, s) =
              if q = r then (if p = s then x (r, s) else 0) else 0 := by
          intro r s
          by_cases h1 : p = s <;> by_cases h2 : q = r <;> simp [h1, h2]
        simp_rw [hrew]
        have hinner : ∀ r : ι,
            (∑ s : ι, if q = r then (if p = s then x (r, s) else 0) else 0) =
              if q = r then x (r, p) else 0 := by
          intro r
          by_cases h2 : q = r
          · simp only [h2, ↓reduceIte]
            exact Fintype.sum_ite_eq p (fun s => x (r, s))
          · simp [h2]
        simp_rw [hinner]
        exact Fintype.sum_ite_eq q (fun r => x (r, p))
      rw [hdelta]
    simp only [hrow, Finset.sum_add_distrib]
  have hzero : ∑ p : ι, ∑ q : ι, x (p, q) * x (q, p) = 0 := by
    refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
    by_cases hpq : p < q
    · rw [hx q p (lt_asymm hpq), mul_zero]
    · rw [hx p q hpq, zero_mul]
  rw [hdecomp, hzero, add_zero]
  exact (slaterQAntisym_posSemidef h_idem h_symm).dotProduct_mulVec_nonneg x

end SlaterPositivity

end InfoGeometry.OperatorAlgebra.Variational2RDMLowerBound

end
