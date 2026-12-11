/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import InfoGeometry.Thermo.CantorGibbsModularBridge

set_option autoImplicit false

/-!
# Twin-Sector Spin Algebra, Jordan–Wigner Thermofield Thermal Waves, and Aharonov Two-State Geometry

Owner: `InfoGeometry.Canonical.TwinSectorSpinFrames`.

1. Direct-sum sector-indexed `𝔰𝔲(2) ⊕ 𝔰𝔲(2)` spin vectors `spinVec s k` on `ℂ² ⊕ ℂ²`
   and sector-local CAR `{σ₊(s), σ₋(s)} = P_s`.
2. Explicit falsification of ungraded tensor CAR (`ungraded_tfd_breaks_fermionic_CAR`),
   replaced by Jordan–Wigner 2-mode fermionic CAR (`jw_two_mode_fermionic_CAR`),
   Bogoliubov thermal annihilation relations, strict entanglement of
   `thermalVacuum β ω`, exact Bogoliubov annihilation, and Fermi–Dirac occupancy
   `⟨Ω(β, ω) | jwNum .fwd | Ω(β, ω)⟩ = 1 / (exp(β ω) + 1)`.
3. Aharonov weak values (`weakValue_time_reversal`, diagonal spectral bound
   `diagonal_sigma3_bounded`, spectral/reality/product violations `weakValue_violations`),
   and twin-frame Lagrange duality `twin_frame_lagrange_duality`.
-/

namespace InfoGeometry.Canonical.TwinSectorSpinFrames

open Matrix

/-- Sector selector indexing forward (`fwd`) and backward (`bwd`) twin copies. -/
def Sector : Type := Bool

def Sector.fwd : Sector := true
def Sector.bwd : Sector := false

instance : DecidableEq Sector := inferInstanceAs (DecidableEq Bool)

/-- Base `2 × 2` Pauli vector `(σ₁, σ₂, σ₃)`, fermionic creation `cre : |0⟩ ↦ |1⟩`,
annihilation `ann : |1⟩ ↦ |0⟩`, and number operator `num = cre * ann = diag(0, 1)`. -/
def pauli3 : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => !![0, 1; 1, 0]
  | 1 => !![0, -Complex.I; Complex.I, 0]
  | 2 => !![1, 0; 0, -1]

/-- Fermionic creation matrix `|1⟩⟨0|` on `ℂ²`. -/
def cre : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]

/-- Fermionic annihilation matrix `|0⟩⟨1|` on `ℂ²`. -/
def ann : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]

/-- Fermionic number matrix `cre * ann = diag(0, 1)` on `ℂ²`. -/
def num : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 0, 1]

/-- Closed non-commutativity witness on `Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem cre_ann_noncomm : cre * ann ≠ ann * cre := by
  intro h
  have h11 := congrFun (congrFun h 1) 1
  simp [cre, ann, Matrix.mul_apply, Fin.sum_univ_two] at h11

/-- Closed non-commutativity witness on `pauli3`. -/
theorem pauli3_zero_two_noncomm : pauli3 0 * pauli3 2 ≠ pauli3 2 * pauli3 0 := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [pauli3, Matrix.mul_apply, Fin.sum_univ_two] at h01
  norm_num at h01

/-! ## Part 1: Direct-Sum Sector-Indexed Spin Vectors (`ℂ²_fwd ⊕ ℂ²_bwd`) -/

/-- Block-diagonal embedding into `ℂ²_fwd ⊕ ℂ²_bwd`. -/
def embedSector : Sector → Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ
  | true, A => Matrix.fromBlocks A 0 0 0
  | false, A => Matrix.fromBlocks 0 0 0 A

/-- Orthogonal sector projector onto `s`. -/
def sectorProj (s : Sector) := embedSector s 1

/-- Sector-embedded Pauli matrix `k` on sector `s`. -/
def spinVec (s : Sector) (k : Fin 3) := embedSector s (pauli3 k)

/-- Sector-embedded fermionic creation operator on sector `s`. -/
def spinCre (s : Sector) := embedSector s cre

/-- Sector-embedded fermionic annihilation operator on sector `s`. -/
def spinAnn (s : Sector) := embedSector s ann

lemma embedSector_mul_same (s : Sector) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    embedSector s A * embedSector s B = embedSector s (A * B) := by
  cases s <;> simp [embedSector, Matrix.fromBlocks_multiply]

lemma embedSector_add (s : Sector) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    embedSector s A + embedSector s B = embedSector s (A + B) := by
  cases s <;> simp [embedSector, Matrix.fromBlocks_add]

lemma embedSector_sub (s : Sector) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    embedSector s A - embedSector s B = embedSector s (A - B) := by
  cases s <;> ext i j <;> rcases i with i | i <;> rcases j with j | j <;> simp [embedSector]

lemma embedSector_smul (s : Sector) (c : ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    c • embedSector s A = embedSector s (c • A) := by
  cases s <;> simp [embedSector, Matrix.fromBlocks_smul]

private theorem spinVec_comm_eq (s : Sector) (a b c : Fin 3)
    (h : pauli3 a * pauli3 b - pauli3 b * pauli3 a = (2 * Complex.I) • pauli3 c) :
    spinVec s a * spinVec s b - spinVec s b * spinVec s a = (2 * Complex.I) • spinVec s c := by
  unfold spinVec
  rw [embedSector_mul_same, embedSector_mul_same, embedSector_sub, embedSector_smul, h]

/-- Closed non-commutativity witness on `Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ`. -/
theorem spinVec_fwd_noncomm :
    spinVec .fwd 0 * spinVec .fwd 2 ≠ spinVec .fwd 2 * spinVec .fwd 0 := by
  intro h
  have h01 := congrFun (congrFun h (Sum.inl 0)) (Sum.inl 1)
  simp [spinVec, Sector.fwd, embedSector, pauli3, Matrix.mul_apply, Fin.sum_univ_two] at h01
  norm_num at h01

/-- Direct-sum `𝔰𝔲(2) ⊕ 𝔰𝔲(2)` spin relations and sector-local CAR on `ℂ²_fwd ⊕ ℂ²_bwd`. -/
theorem directSum_twin_spin_algebra (s : Sector) :
    (∀ k : Fin 3, spinVec s k * spinVec s k = sectorProj s) ∧
    spinVec s 0 * spinVec s 1 - spinVec s 1 * spinVec s 0 = (2 * Complex.I) • spinVec s 2 ∧
    spinVec s 1 * spinVec s 2 - spinVec s 2 * spinVec s 1 = (2 * Complex.I) • spinVec s 0 ∧
    spinVec s 2 * spinVec s 0 - spinVec s 0 * spinVec s 2 = (2 * Complex.I) • spinVec s 1 ∧
    spinCre s * spinCre s = 0 ∧
    spinAnn s * spinAnn s = 0 ∧
    spinCre s * spinAnn s + spinAnn s * spinCre s = sectorProj s ∧
    spinVec s 2 * spinAnn s - spinAnn s * spinVec s 2 = (2 : ℂ) • spinAnn s ∧
    spinVec s 2 * spinCre s - spinCre s * spinVec s 2 = (-2 : ℂ) • spinCre s ∧
    (∀ a b : Fin 3, spinVec .fwd a * spinVec .bwd b = 0) ∧
    sectorProj .fwd + sectorProj .bwd = 1 := by
  refine ⟨fun k => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun a b => ?_, ?_⟩
  · unfold spinVec sectorProj; rw [embedSector_mul_same]; congr 1
    fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [pauli3, Matrix.mul_apply, Fin.sum_univ_two, Complex.I_mul_I]
  · refine spinVec_comm_eq s 0 1 2 ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauli3] <;> ring
  · refine spinVec_comm_eq s 1 2 0 ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauli3] <;> ring_nf <;> simp [Complex.I_sq]
  · refine spinVec_comm_eq s 2 0 1 ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauli3] <;> ring_nf <;> simp [Complex.I_sq]
  · unfold spinCre; rw [embedSector_mul_same]
    have h0 : cre * cre = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [cre]
    rw [h0]; cases s <;> simp [embedSector]
  · unfold spinAnn; rw [embedSector_mul_same]
    have h0 : ann * ann = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [ann]
    rw [h0]; cases s <;> simp [embedSector]
  · unfold spinCre spinAnn sectorProj
    rw [embedSector_mul_same, embedSector_mul_same, embedSector_add]; congr 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [cre, ann]
  · unfold spinVec spinAnn
    rw [embedSector_mul_same, embedSector_mul_same, embedSector_sub, embedSector_smul]; congr 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauli3, ann] <;> ring
  · unfold spinVec spinCre
    rw [embedSector_mul_same, embedSector_mul_same, embedSector_sub, embedSector_smul]; congr 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauli3, cre] <;> ring
  · dsimp [spinVec, Sector.fwd, Sector.bwd, embedSector]; rw [Matrix.fromBlocks_multiply]; simp
  · dsimp [sectorProj, Sector.fwd, Sector.bwd, embedSector]; rw [Matrix.fromBlocks_add]; simp

/-! ## Part 2: Jordan–Wigner Fermionic Thermofield Dynamics (`ℂ²_fwd ⊗ ℂ²_bwd`) -/

/-- Kronecker product of two `2 × 2` complex matrices on `Fin 2 × Fin 2`. -/
def kron (A B : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun p q => A p.1 q.1 * B p.2 q.2

lemma kron_mul (A B C D : Matrix (Fin 2) (Fin 2) ℂ) :
    kron A B * kron C D = kron (A * C) (B * D) := by
  ext ⟨i1, i2⟩ ⟨j1, j2⟩
  simp only [kron, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  ring

lemma kron_conjTranspose (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    (kron A B)ᴴ = kron Aᴴ Bᴴ := by
  ext ⟨i1, i2⟩ ⟨j1, j2⟩
  simp only [kron, Matrix.conjTranspose_apply, Matrix.of_apply, Complex.star_def, map_mul]

lemma kron_add_left (A₁ A₂ B : Matrix (Fin 2) (Fin 2) ℂ) :
    kron (A₁ + A₂) B = kron A₁ B + kron A₂ B := by
  ext ⟨i1, i2⟩ ⟨j1, j2⟩
  simp [kron, add_mul]

lemma kron_add_right (A B₁ B₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    kron A (B₁ + B₂) = kron A B₁ + kron A B₂ := by
  ext ⟨i1, i2⟩ ⟨j1, j2⟩
  simp [kron, mul_add]

lemma kron_zero_left (B : Matrix (Fin 2) (Fin 2) ℂ) : kron 0 B = 0 := by
  ext ⟨i1, i2⟩ ⟨j1, j2⟩; simp [kron]

lemma kron_zero_right (A : Matrix (Fin 2) (Fin 2) ℂ) : kron A 0 = 0 := by
  ext ⟨i1, i2⟩ ⟨j1, j2⟩; simp [kron]

lemma kron_one_one : kron (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 = 1 := by
  ext ⟨i1, i2⟩ ⟨j1, j2⟩
  by_cases h1 : i1 = j1 <;> by_cases h2 : i2 = j2 <;> simp [kron, Matrix.one_apply, h1, h2]

private lemma cre_conjTranspose : creᴴ = ann := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [cre, ann, Matrix.conjTranspose_apply]

private lemma pauli3_two_conjTranspose : (pauli3 2)ᴴ = pauli3 2 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauli3, Matrix.conjTranspose_apply]

private lemma cre_mul_cre : cre * cre = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [cre]

private lemma ann_mul_ann : ann * ann = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [ann]

private lemma cre_mul_ann_add : cre * ann + ann * cre = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [cre, ann]

private lemma pauli3_two_sq : pauli3 2 * pauli3 2 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauli3]

private lemma pauli3_two_anticomm_cre : pauli3 2 * cre + cre * pauli3 2 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauli3, cre]

private lemma pauli3_two_anticomm_ann : pauli3 2 * ann + ann * pauli3 2 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauli3, ann]

/-- **Falsification of Ungraded Tensor Modes for Fermions:**
`cre ⊗ 1` and `1 ⊗ cre` do NOT anticommute (`{cre ⊗ 1, 1 ⊗ cre} ≠ 0`). -/
theorem ungraded_tfd_breaks_fermionic_CAR :
    kron cre 1 * kron 1 cre + kron 1 cre * kron cre 1 ≠ 0 := by
  intro h
  rw [kron_mul, kron_mul, mul_one, one_mul] at h
  have h11 := congrFun (congrFun h (1, 1)) (0, 0)
  simp [kron, cre] at h11

/-- **Genuine Jordan–Wigner Graded 2-Mode Fermionic Creation Operators:**
`jwCre .fwd = cre ⊗ 1`, `jwCre .bwd = σ₃ ⊗ cre`. -/
def jwCre : Sector → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ
  | true => kron cre 1
  | false => kron (pauli3 2) cre

/-- **Genuine Jordan–Wigner Graded 2-Mode Fermionic Annihilation Operators:**
`jwAnn .fwd = ann ⊗ 1`, `jwAnn .bwd = σ₃ ⊗ ann`. -/
def jwAnn : Sector → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ
  | true => kron ann 1
  | false => kron (pauli3 2) ann

/-- Closed non-commutativity witness on `Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ`. -/
theorem jwCre_jwAnn_fwd_noncomm :
    jwCre .fwd * jwAnn .fwd ≠ jwAnn .fwd * jwCre .fwd := by
  intro h
  unfold jwCre jwAnn Sector.fwd at h
  rw [kron_mul, kron_mul, mul_one] at h
  have h11 := congrFun (congrFun h (1, 0)) (1, 0)
  simp [kron, cre, ann] at h11

/-- Fermionic number operator on sector `s`. -/
def jwNum (s : Sector) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := jwCre s * jwAnn s

/-- **Exact 2-Mode Fermionic CAR Algebra Across Both Sectors:**
`{c_s, c_t} = 0`, `{a_s, a_t} = 0`, `{c_s, a_t} = δ_{st} I₄`, and `jwAnn s = (jwCre s)ᴴ`. -/
theorem jw_two_mode_fermionic_CAR (s t : Sector) :
    jwAnn s = (jwCre s)ᴴ ∧
    jwCre s * jwCre t + jwCre t * jwCre s = 0 ∧
    jwAnn s * jwAnn t + jwAnn t * jwAnn s = 0 ∧
    jwCre s * jwAnn t + jwAnn t * jwCre s = (if s = t then 1 else 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases s <;>
      simp [jwAnn, jwCre, kron_conjTranspose, cre_conjTranspose, pauli3_two_conjTranspose]
  · cases s <;> cases t <;> simp only [jwCre, kron_mul, mul_one, one_mul]
    · rw [cre_mul_cre, kron_zero_right, add_zero]
    · rw [← kron_add_left, pauli3_two_anticomm_cre, kron_zero_left]
    · rw [← kron_add_left, add_comm (cre * pauli3 2), pauli3_two_anticomm_cre, kron_zero_left]
    · rw [cre_mul_cre, kron_zero_left, add_zero]
  · cases s <;> cases t <;> simp only [jwAnn, kron_mul, mul_one, one_mul]
    · rw [ann_mul_ann, kron_zero_right, add_zero]
    · rw [← kron_add_left, pauli3_two_anticomm_ann, kron_zero_left]
    · rw [← kron_add_left, add_comm (ann * pauli3 2), pauli3_two_anticomm_ann, kron_zero_left]
    · rw [ann_mul_ann, kron_zero_left, add_zero]
  · cases s <;> cases t <;> simp only [jwCre, jwAnn, kron_mul, mul_one, one_mul]
    · rw [pauli3_two_sq, ← kron_add_right, cre_mul_ann_add, kron_one_one]
      split_ifs with h <;> [rfl; exact absurd rfl h]
    · rw [← kron_add_left, pauli3_two_anticomm_ann, kron_zero_left]; rfl
    · rw [← kron_add_left, add_comm (cre * pauli3 2), pauli3_two_anticomm_cre, kron_zero_left]; rfl
    · rw [← kron_add_left, cre_mul_ann_add, kron_one_one]
      split_ifs with h <;> [rfl; exact absurd rfl h]

/-- Exact Thermofield Bogoliubov cosine coefficient `√(1 / (1 + exp(-β ω)))`. -/
noncomputable def tfdCos (β ω : ℝ) : ℝ := Real.sqrt (1 / (1 + Real.exp (-(β * ω))))

/-- Exact Thermofield Bogoliubov sine coefficient `√(exp(-β ω) / (1 + exp(-β ω)))`. -/
noncomputable def tfdSin (β ω : ℝ) : ℝ := Real.sqrt (Real.exp (-(β * ω)) / (1 + Real.exp (-(β * ω))))

/-- Thermal twin vacuum `|Ω(β, ω)⟩ = cos_β |0, 0⟩ + sin_β |1, 1⟩`. -/
noncomputable def thermalVacuum (β ω : ℝ) : Fin 2 × Fin 2 → ℂ
  | (0, 0) => (tfdCos β ω : ℂ)
  | (1, 1) => (tfdSin β ω : ℂ)
  | _      => 0

/-- Bogoliubov-rotated forward thermal annihilation operator `a(β)`. -/
noncomputable def bogAnnFwd (β ω : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (tfdCos β ω : ℂ) • jwAnn .fwd - (tfdSin β ω : ℂ) • jwCre .bwd

/-- Bogoliubov-rotated backward thermal annihilation operator `ã(β)`. -/
noncomputable def bogAnnBwd (β ω : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (tfdCos β ω : ℂ) • jwAnn .bwd + (tfdSin β ω : ℂ) • jwCre .fwd

/-- **Thermofield Twin Thermal Wave Theorem:**
For all real `β, ω`:
1. `‖Ω(β, ω)‖² = 1`.
2. Actual Fermi–Dirac occupancy: `⟨Ω(β, ω) | jwNum .fwd | Ω(β, ω)⟩ = 1 / (exp(β ω) + 1)`.
3. Exact thermal Bogoliubov annihilation: `a(β) |Ω(β, ω)⟩ = 0` and `ã(β) |Ω(β, ω)⟩ = 0`.
4. The two displayed Bogoliubov relations: `{a(β), a(β)ᴴ} = I₄` and `{a(β), ã(β)} = 0`.
5. Strict entanglement: `Ω(β, ω)` is never a separable product state `u ⊗ v`. -/
theorem thermalVacuum_complete_laws (β ω : ℝ) :
    (star (thermalVacuum β ω) ⬝ᵥ thermalVacuum β ω).re = 1 ∧
    (star (thermalVacuum β ω) ⬝ᵥ (jwNum .fwd).mulVec (thermalVacuum β ω)).re =
      1 / (Real.exp (β * ω) + 1) ∧
    (bogAnnFwd β ω).mulVec (thermalVacuum β ω) = 0 ∧
    (bogAnnBwd β ω).mulVec (thermalVacuum β ω) = 0 ∧
    bogAnnFwd β ω * (bogAnnFwd β ω)ᴴ + (bogAnnFwd β ω)ᴴ * bogAnnFwd β ω = 1 ∧
    bogAnnFwd β ω * bogAnnBwd β ω + bogAnnBwd β ω * bogAnnFwd β ω = 0 ∧
    ¬ ∃ (u v : Fin 2 → ℂ), thermalVacuum β ω = fun p => u p.1 * v p.2 := by
  have he_pos : 0 < Real.exp (-(β * ω)) := Real.exp_pos _
  have hd_pos : 0 < 1 + Real.exp (-(β * ω)) := by linarith
  have hc_pos : 0 < tfdCos β ω := Real.sqrt_pos.mpr (div_pos one_pos hd_pos)
  have hs_pos : 0 < tfdSin β ω := Real.sqrt_pos.mpr (div_pos he_pos hd_pos)
  have hc2 : tfdCos β ω ^ 2 = 1 / (1 + Real.exp (-(β * ω))) :=
    Real.sq_sqrt (le_of_lt (div_pos one_pos hd_pos))
  have hs2 : tfdSin β ω ^ 2 = Real.exp (-(β * ω)) / (1 + Real.exp (-(β * ω))) :=
    Real.sq_sqrt (le_of_lt (div_pos he_pos hd_pos))
  have hcs_sum : tfdCos β ω ^ 2 + tfdSin β ω ^ 2 = 1 := by
    rw [hc2, hs2, ← add_div, div_self (ne_of_gt hd_pos)]
  have hFD : tfdSin β ω ^ 2 = 1 / (Real.exp (β * ω) + 1) := by
    rw [hs2, Real.exp_neg]
    have hp : 0 < Real.exp (β * ω) := Real.exp_pos _
    have h1 : 1 + (Real.exp (β * ω))⁻¹ ≠ 0 := by linarith [inv_pos.mpr hp]
    have h2 : Real.exp (β * ω) + 1 ≠ 0 := by linarith
    field_simp [ne_of_gt hp, h1, h2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [dotProduct, Pi.star_apply, Complex.star_def, Fintype.sum_prod_type, Fin.sum_univ_two,
      thermalVacuum, map_zero, mul_zero, add_zero, zero_add, Complex.add_re, Complex.mul_re,
      Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
    rw [← sq, ← sq, hcs_sum]
  · simp only [jwNum, jwCre, jwAnn, Sector.fwd]
    rw [kron_mul, mul_one]
    simp [kron, cre, ann, thermalVacuum, dotProduct, Matrix.mulVec, Fintype.sum_prod_type,
      Fin.sum_univ_two]
    rw [← sq, hFD, one_div]
  · ext ⟨i1, i2⟩
    fin_cases i1 <;> fin_cases i2 <;>
      · simp [bogAnnFwd, jwAnn, jwCre, Sector.fwd, Sector.bwd, kron, ann, cre, pauli3,
          thermalVacuum, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
        try ring
  · ext ⟨i1, i2⟩
    fin_cases i1 <;> fin_cases i2 <;>
      · simp [bogAnnBwd, jwAnn, jwCre, Sector.fwd, Sector.bwd, kron, ann, cre, pauli3,
          thermalVacuum, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
        try ring
  · have hc2C : (tfdCos β ω : ℂ) ^ 2 + (tfdSin β ω : ℂ) ^ 2 = 1 := by
      exact_mod_cast hcs_sum
    have hcar_ff := jw_two_mode_fermionic_CAR .fwd .fwd
    have hcar_fb := jw_two_mode_fermionic_CAR .fwd .bwd
    have hcar_bf := jw_two_mode_fermionic_CAR .bwd .fwd
    have hcar_bb := jw_two_mode_fermionic_CAR .bwd .bwd
    have hAnnFwdH : (jwAnn .fwd)ᴴ = jwCre .fwd := by
      rw [hcar_ff.1, Matrix.conjTranspose_conjTranspose]
    have hCreBwdH : (jwCre .bwd)ᴴ = jwAnn .bwd := hcar_bb.1.symm
    have h1 : jwCre .fwd * jwAnn .fwd + jwAnn .fwd * jwCre .fwd = 1 := by
      simpa using hcar_ff.2.2.2
    have h2 : jwCre .bwd * jwAnn .bwd + jwAnn .bwd * jwCre .bwd = 1 := by
      simpa using hcar_bb.2.2.2
    have h3 : jwAnn .fwd * jwAnn .bwd + jwAnn .bwd * jwAnn .fwd = 0 := hcar_fb.2.2.1
    have h4 : jwCre .fwd * jwCre .bwd + jwCre .bwd * jwCre .fwd = 0 := hcar_fb.2.1
    let c : ℂ := (tfdCos β ω : ℂ)
    let s : ℂ := (tfdSin β ω : ℂ)
    have hconj : (bogAnnFwd β ω)ᴴ = c • jwCre .fwd - s • jwAnn .bwd := by
      simp [bogAnnFwd, c, s, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
        hAnnFwdH, hCreBwdH]
    rw [hconj, show bogAnnFwd β ω = c • jwAnn .fwd - s • jwCre .bwd from rfl]
    calc
      (c • jwAnn .fwd - s • jwCre .bwd) * (c • jwCre .fwd - s • jwAnn .bwd) +
          (c • jwCre .fwd - s • jwAnn .bwd) * (c • jwAnn .fwd - s • jwCre .bwd)
          = (c ^ 2) • (jwCre .fwd * jwAnn .fwd + jwAnn .fwd * jwCre .fwd) +
            (s ^ 2) • (jwCre .bwd * jwAnn .bwd + jwAnn .bwd * jwCre .bwd) -
            (c * s) • (jwAnn .fwd * jwAnn .bwd + jwAnn .bwd * jwAnn .fwd) -
            (c * s) • (jwCre .fwd * jwCre .bwd + jwCre .bwd * jwCre .fwd) := by
              simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
                sq, smul_add, smul_sub, mul_comm s c]
              abel
      _ = (c ^ 2 + s ^ 2) • 1 := by
            rw [h1, h2, h3, h4, smul_zero, sub_zero, sub_zero, add_smul]
      _ = 1 := by rw [hc2C, one_smul]
  · have hcar_fb := jw_two_mode_fermionic_CAR .fwd .bwd
    have hcar_bf := jw_two_mode_fermionic_CAR .bwd .fwd
    have hcar_ff := jw_two_mode_fermionic_CAR .fwd .fwd
    have hcar_bb := jw_two_mode_fermionic_CAR .bwd .bwd
    have h1 : jwAnn .fwd * jwAnn .bwd + jwAnn .bwd * jwAnn .fwd = 0 := hcar_fb.2.2.1
    have h2 : jwCre .bwd * jwCre .fwd + jwCre .fwd * jwCre .bwd = 0 := hcar_bf.2.1
    have h3 : jwAnn .fwd * jwCre .fwd + jwCre .fwd * jwAnn .fwd = 1 := by
      simpa [add_comm] using hcar_ff.2.2.2
    have h4 : jwCre .bwd * jwAnn .bwd + jwAnn .bwd * jwCre .bwd = 1 := by
      simpa using hcar_bb.2.2.2
    let c : ℂ := (tfdCos β ω : ℂ)
    let s : ℂ := (tfdSin β ω : ℂ)
    dsimp only [bogAnnFwd, bogAnnBwd]
    calc
      (c • jwAnn .fwd - s • jwCre .bwd) * (c • jwAnn .bwd + s • jwCre .fwd) +
          (c • jwAnn .bwd + s • jwCre .fwd) * (c • jwAnn .fwd - s • jwCre .bwd)
          = (c ^ 2) • (jwAnn .fwd * jwAnn .bwd + jwAnn .bwd * jwAnn .fwd) -
            (s ^ 2) • (jwCre .bwd * jwCre .fwd + jwCre .fwd * jwCre .bwd) +
            (c * s) • ((jwAnn .fwd * jwCre .fwd + jwCre .fwd * jwAnn .fwd) -
              (jwCre .bwd * jwAnn .bwd + jwAnn .bwd * jwCre .bwd)) := by
              simp only [sub_mul, add_mul, mul_add, mul_sub, Matrix.smul_mul, Matrix.mul_smul,
                smul_smul, sq, smul_add, smul_sub, mul_comm s c]
              abel
      _ = 0 := by
            rw [h1, h2, h3, h4, sub_self, smul_zero, smul_zero, smul_zero]; abel
  · rintro ⟨u, v, hsep⟩
    have h00 : (tfdCos β ω : ℂ) = u 0 * v 0 := congrFun hsep (0, 0)
    have h11 : (tfdSin β ω : ℂ) = u 1 * v 1 := congrFun hsep (1, 1)
    have h01 : (0 : ℂ) = u 0 * v 1 := congrFun hsep (0, 1)
    have h10 : (0 : ℂ) = u 1 * v 0 := congrFun hsep (1, 0)
    have hdet : (tfdCos β ω : ℂ) * (tfdSin β ω : ℂ) = 0 := by
      calc (tfdCos β ω : ℂ) * (tfdSin β ω : ℂ) = (u 0 * v 0) * (u 1 * v 1) := by rw [h00, h11]
        _ = (u 0 * v 1) * (u 1 * v 0) := by ring
        _ = 0 := by rw [← h01, ← h10, mul_zero]
    have hne : (tfdCos β ω : ℂ) * (tfdSin β ω : ℂ) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hc_pos))
        (Complex.ofReal_ne_zero.mpr (ne_of_gt hs_pos))
    exact hne hdet

/-! ## Part 2b: Thermofield entanglement and binary Fisher curvature

This is the finite two-state Bernoulli Gibbs curvature. The statement reuses
the repository's Gibbs-weight and binary Massieu owners; it does not identify
this diagonal model with a general noncommutative quantum BKM metric. -/

/-- The square of the thermofield coefficient determinant is the Fisher
curvature of the one-site Bernoulli Gibbs model, hence the second derivative
of its Massieu potential. Its strict positivity is equivalent to the
nonseparability already proved for the thermofield vector. -/
theorem thermofield_determinant_sq_eq_binary_fisher_curvature (β ω : ℝ) :
    let x := β * ω
    (tfdSin β ω) ^ 2 = 1 / (Real.exp x + 1) ∧
    (tfdCos β ω * tfdSin β ω) ^ 2 =
      InfoGeometry.Canonical.AmariBinarySimplexBridge.fisherExp x ∧
    (tfdCos β ω * tfdSin β ω) ^ 2 =
      deriv (fun y => deriv InfoGeometry.Canonical.AmariBinarySimplexBridge.massieu y) x ∧
    (0 < (tfdCos β ω * tfdSin β ω) ^ 2 ↔
      ¬ ∃ (u v : Fin 2 → ℂ), thermalVacuum β ω = fun p => u p.1 * v p.2) := by
  let x : ℝ := β * ω
  have he : 0 < Real.exp (-x) := Real.exp_pos _
  have hden : 0 < 1 + Real.exp (-x) := by positivity
  have hc2 : (tfdCos β ω) ^ 2 = 1 / (1 + Real.exp (-x)) := by
    unfold tfdCos
    exact Real.sq_sqrt (le_of_lt (div_pos one_pos hden))
  have hs2 : (tfdSin β ω) ^ 2 = Real.exp (-x) / (1 + Real.exp (-x)) := by
    unfold tfdSin
    exact Real.sq_sqrt (le_of_lt (div_pos he hden))
  have hcWeight : (tfdCos β ω) ^ 2 =
      InfoGeometry.Thermo.CantorGibbsModularBridge.localWeightPlus β ω := by
    rw [hc2]
    simpa [x] using
      (InfoGeometry.Thermo.CantorGibbsModularBridge.localWeightPlus_eq β ω).symm
  have hsWeight : (tfdSin β ω) ^ 2 =
      InfoGeometry.Thermo.CantorGibbsModularBridge.localWeightMinus β ω := by
    rw [hs2]
    simpa [x] using
      (InfoGeometry.Thermo.CantorGibbsModularBridge.localWeightMinus_eq β ω).symm
  have hFD : (tfdSin β ω) ^ 2 = 1 / (Real.exp x + 1) := by
    rw [hs2, Real.exp_neg]
    have hxpos : 0 < Real.exp x := Real.exp_pos _
    field_simp [ne_of_gt hxpos]
  have hmetric : (tfdCos β ω * tfdSin β ω) ^ 2 =
      InfoGeometry.Canonical.AmariBinarySimplexBridge.fisherExp x := by
    calc
      (tfdCos β ω * tfdSin β ω) ^ 2 =
          (tfdCos β ω) ^ 2 * (tfdSin β ω) ^ 2 := by ring
      _ = InfoGeometry.Thermo.CantorGibbsModularBridge.localWeightPlus β ω *
          InfoGeometry.Thermo.CantorGibbsModularBridge.localWeightMinus β ω := by
        rw [hcWeight, hsWeight]
      _ = InfoGeometry.Canonical.AmariBinarySimplexBridge.fisherExp x := by
        simpa [x] using
          (InfoGeometry.Thermo.CantorGibbsModularBridge.localWeight_variance_eq_fisherExp β ω)
  have hcurvature :
      InfoGeometry.Canonical.AmariBinarySimplexBridge.fisherExp x =
        deriv (fun y => deriv InfoGeometry.Canonical.AmariBinarySimplexBridge.massieu y) x :=
    (InfoGeometry.Canonical.AmariBinarySimplexBridge.deriv2_massieu x).symm
  have hmetricPos : 0 < (tfdCos β ω * tfdSin β ω) ^ 2 := by
    apply sq_pos_of_pos
    exact mul_pos
      (Real.sqrt_pos.mpr (div_pos one_pos hden))
      (Real.sqrt_pos.mpr (div_pos he hden))
  have hentangled :
      ¬ ∃ (u v : Fin 2 → ℂ), thermalVacuum β ω = fun p => u p.1 * v p.2 :=
    (thermalVacuum_complete_laws β ω).2.2.2.2.2.2
  refine ⟨hFD, hmetric, ?_, ?_⟩
  · exact hmetric.trans hcurvature
  · exact ⟨fun _ => hentangled, fun _ => hmetricPos⟩

/-! ## Part 3: Aharonov Weak Values (Diagonal Bound, Product Aporia) & Twin-Frame Lagrange Duality -/

/-- Aharonov weak value `⟨Φ | A | Ψ⟩ / ⟨Φ | Ψ⟩` on `ℂ²`. -/
noncomputable def weakValue (A : Matrix (Fin 2) (Fin 2) ℂ) (Φ Ψ : Fin 2 → ℂ) : ℂ :=
  (star Φ ⬝ᵥ A.mulVec Ψ) / (star Φ ⬝ᵥ Ψ)

/-- Time-reversal conjugation of weak values for Hermitian observables. -/
theorem weakValue_time_reversal (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : Aᴴ = A) (Φ Ψ : Fin 2 → ℂ) :
    weakValue A Ψ Φ = starRingEnd ℂ (weakValue A Φ Ψ) := by
  unfold weakValue; rw [map_div₀]
  have hden : star Ψ ⬝ᵥ Φ = starRingEnd ℂ (star Φ ⬝ᵥ Ψ) := by
    simp [dotProduct, Fin.sum_univ_two, mul_comm]
  have hnum : star Ψ ⬝ᵥ A.mulVec Φ = starRingEnd ℂ (star Φ ⬝ᵥ A.mulVec Ψ) := by
    have hA_ent : ∀ i j : Fin 2, starRingEnd ℂ (A j i) = A i j := fun i j => by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hA i) j
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, Complex.star_def,
      map_add, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, hA_ent]
    ring
  rw [hden, hnum]

/-- **Sharp Contrast (Diagonal Expectation Is Real & Bounded in `[-1, 1]`):**
When `Φ = Ψ ≠ 0`, `weakValue σ₃ Ψ Ψ` is purely real and lies in `[-1, 1]`. -/
theorem diagonal_sigma3_bounded (Ψ : Fin 2 → ℂ) (hΨ : Ψ ≠ 0) :
    (weakValue (pauli3 2) Ψ Ψ).im = 0 ∧
    -1 ≤ (weakValue (pauli3 2) Ψ Ψ).re ∧ (weakValue (pauli3 2) Ψ Ψ).re ≤ 1 := by
  have h0_nn := Complex.normSq_nonneg (Ψ 0)
  have h1_nn := Complex.normSq_nonneg (Ψ 1)
  have hden_pos : 0 < Complex.normSq (Ψ 0) + Complex.normSq (Ψ 1) := by
    have hex : Ψ 0 ≠ 0 ∨ Ψ 1 ≠ 0 := by
      by_contra h; push Not at h
      exact hΨ (funext fun i => by fin_cases i <;> [exact h.1; exact h.2])
    rcases hex with h0 | h1
    · linarith [Complex.normSq_pos.mpr h0]
    · linarith [Complex.normSq_pos.mpr h1]
  have hden : star Ψ ⬝ᵥ Ψ = ((Complex.normSq (Ψ 0) + Complex.normSq (Ψ 1) : ℝ) : ℂ) := by
    apply Complex.ext <;>
      simp [dotProduct, Fin.sum_univ_two, Complex.normSq_apply]; ring
  have hnum : star Ψ ⬝ᵥ (pauli3 2).mulVec Ψ =
      ((Complex.normSq (Ψ 0) - Complex.normSq (Ψ 1) : ℝ) : ℂ) := by
    apply Complex.ext <;>
      simp [pauli3, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Complex.normSq_apply] <;> ring
  have hval : weakValue (pauli3 2) Ψ Ψ =
      (((Complex.normSq (Ψ 0) - Complex.normSq (Ψ 1)) /
        (Complex.normSq (Ψ 0) + Complex.normSq (Ψ 1)) : ℝ) : ℂ) := by
    unfold weakValue; rw [hnum, hden]; push_cast; rfl
  rw [hval]
  refine ⟨Complex.ofReal_im _, ?_, ?_⟩
  · rw [Complex.ofReal_re, le_div_iff₀ hden_pos]; linarith
  · rw [Complex.ofReal_re, div_le_iff₀ hden_pos]; linarith

/-- **Weak-Value Spectral, Reality & Product-Law Violations:**
For `Φ ≠ Ψ`: `(σ₃)_w = 9` (outside `[-1, 1]`), `(σ₃)_w = i` (non-real), and
`(P * Q)_w = 0 ≠ 1/4 = P_w * Q_w` for orthogonal projectors `P = 1 - num`, `Q = num`. -/
theorem weakValue_violations :
    weakValue (pauli3 2) ![1, -(4 / 5 : ℂ)] ![1, 1] = 9 ∧
    weakValue (pauli3 2) ![1, Complex.I] ![1, 1] = Complex.I ∧
    weakValue ((1 - num) * num) ![1, 1] ![1, 1] ≠
      weakValue (1 - num) ![1, 1] ![1, 1] * weakValue num ![1, 1] ![1, 1] := by
  refine ⟨?_, ?_, ?_⟩
  · unfold weakValue
    have h1 : star ![1, -(4 / 5 : ℂ)] ⬝ᵥ (pauli3 2).mulVec ![1, 1] = (9 / 5 : ℂ) := by
      simp [pauli3, dotProduct, Matrix.mulVec, Fin.sum_univ_two, map_ofNat]
      norm_num
    have h2 : star ![1, -(4 / 5 : ℂ)] ⬝ᵥ ![1, 1] = (1 / 5 : ℂ) := by
      simp [dotProduct, Fin.sum_univ_two, map_ofNat]
      norm_num
    rw [h1, h2]; norm_num
  · unfold weakValue
    have h1 : star ![1, Complex.I] ⬝ᵥ (pauli3 2).mulVec ![1, 1] = 1 + Complex.I := by
      simp [pauli3, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    have h2 : star ![1, Complex.I] ⬝ᵥ ![1, 1] = 1 - Complex.I := by
      simp [dotProduct, Fin.sum_univ_two]; ring
    have hne : (1 : ℂ) - Complex.I ≠ 0 := fun h => by have := congrArg Complex.re h; norm_num at this
    rw [h1, h2, div_eq_iff hne]
    ring_nf
    rw [Complex.I_sq]
    ring
  · unfold weakValue
    have h0 : ((1 : Matrix (Fin 2) (Fin 2) ℂ) - num) * num = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [num, Matrix.mul_apply, Fin.sum_univ_two]
    rw [h0, Matrix.zero_mulVec, dotProduct_zero, zero_div]
    have hden : star (![1, 1] : Fin 2 → ℂ) ⬝ᵥ ![1, 1] = 2 := by
      simp [dotProduct, Fin.sum_univ_two]; norm_num
    have hP : star (![1, 1] : Fin 2 → ℂ) ⬝ᵥ (1 - num).mulVec ![1, 1] = 1 := by
      simp [num, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    have hQ : star (![1, 1] : Fin 2 → ℂ) ⬝ᵥ num.mulVec ![1, 1] = 1 := by
      simp [num, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    rw [hden, hP, hQ]; norm_num

/-- Forward Pauli four-vector basis `(I, σ₁, σ₂, σ₃)`. -/
def pauli4 : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => 1 | 1 => pauli3 0 | 2 => pauli3 1 | 3 => pauli3 2

/-- Parity-reversed Pauli four-vector basis `(I, -σ₁, -σ₂, -σ₃)`. -/
def pauli4Bar : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => 1 | 1 => -pauli3 0 | 2 => -pauli3 1 | 3 => -pauli3 2

/-- Forward null four-current associated to spinor `Ψ`. -/
def J_fwd (Ψ : Fin 2 → ℂ) (μ : Fin 4) : ℝ := (star Ψ ⬝ᵥ (pauli4 μ).mulVec Ψ).re

/-- Parity-reversed null four-current associated to spinor `Φ`. -/
def J_bwd (Φ : Fin 2 → ℂ) (μ : Fin 4) : ℝ := (star Φ ⬝ᵥ (pauli4Bar μ).mulVec Φ).re

/-- Minkowski `(+---)` inner product on `ℝ⁴`. -/
def minkDot (u v : Fin 4 → ℝ) : ℝ := u 0 * v 0 - u 1 * v 1 - u 2 * v 2 - u 3 * v 3

/-- **Complete Twin-Frame Lagrange Duality:**
1. Parity-inverted overlap: `η(J_bwd(Φ), J_fwd(Ψ)) = 2 |⟨Φ|Ψ⟩|²`.
2. Same-frame overlap: `η(J_fwd(Φ), J_fwd(Ψ)) = 2 |Φ₀ Ψ₁ - Φ₁ Ψ₀|²`.
3. Exact sum law: `η(J_bwd(Φ), J_fwd(Ψ)) + η(J_fwd(Φ), J_fwd(Ψ)) = 2 ‖Φ‖² ‖Ψ‖²`. -/
theorem twin_frame_lagrange_duality (Φ Ψ : Fin 2 → ℂ) :
    minkDot (J_bwd Φ) (J_fwd Ψ) = 2 * Complex.normSq (star Φ ⬝ᵥ Ψ) ∧
    minkDot (J_fwd Φ) (J_fwd Ψ) = 2 * Complex.normSq (Φ 0 * Ψ 1 - Φ 1 * Ψ 0) ∧
    minkDot (J_bwd Φ) (J_fwd Ψ) + minkDot (J_fwd Φ) (J_fwd Ψ) =
      2 * (Complex.normSq (Φ 0) + Complex.normSq (Φ 1)) *
          (Complex.normSq (Ψ 0) + Complex.normSq (Ψ 1)) := by
  have h1 : minkDot (J_bwd Φ) (J_fwd Ψ) = 2 * Complex.normSq (star Φ ⬝ᵥ Ψ) := by
    simp [minkDot, J_bwd, J_fwd, pauli4, pauli4Bar, pauli3, dotProduct, Matrix.mulVec,
      Fin.sum_univ_two, Complex.normSq_apply]
    ring
  have h2 : minkDot (J_fwd Φ) (J_fwd Ψ) = 2 * Complex.normSq (Φ 0 * Ψ 1 - Φ 1 * Ψ 0) := by
    simp [minkDot, J_fwd, pauli4, pauli3, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
      Complex.normSq_apply]
    ring
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  simp [dotProduct, Fin.sum_univ_two, Complex.normSq_apply]
  ring

/-! ## Part 4: Finite parity-restored current identities

These are identities for the explicit `Fin 2 → ℂ` Pauli-spinor current
carrier defined above. They do not construct a map to the repository's
`ClPlus14` carrier or identify these currents with the Hestenes current
algebra; that comparison remains open. -/

/-- Each forward Pauli-spinor current is null for `minkDot`. -/
lemma J_fwd_null (Ψ : Fin 2 → ℂ) : minkDot (J_fwd Ψ) (J_fwd Ψ) = 0 := by
  have h : minkDot (J_fwd Ψ) (J_fwd Ψ) =
      2 * Complex.normSq (Ψ 0 * Ψ 1 - Ψ 1 * Ψ 0) := by
    simp [minkDot, J_fwd, pauli4, pauli3, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
      Complex.normSq_apply]
    ring
  rw [h]
  have h₁ : Ψ 0 * Ψ 1 - Ψ 1 * Ψ 0 = 0 := by ring
  simp [h₁, Complex.normSq_zero]

/-- Each parity-reversed Pauli-spinor current is null for `minkDot`. -/
lemma J_bwd_null (Φ : Fin 2 → ℂ) : minkDot (J_bwd Φ) (J_bwd Φ) = 0 := by
  have h : minkDot (J_bwd Φ) (J_bwd Φ) =
      -2 * Complex.normSq (Φ 0 * Φ 1 - Φ 1 * Φ 0) := by
    simp [minkDot, J_bwd, pauli4Bar, pauli3, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
      Complex.normSq_apply]
    ring
  rw [h]
  have h₁ : Φ 0 * Φ 1 - Φ 1 * Φ 0 = 0 := by ring
  simp [h₁, Complex.normSq_zero]

/-- The parity-reversed/forward cross term is the spinor overlap norm square. -/
lemma J_bwd_J_fwd_cross (Φ Ψ : Fin 2 → ℂ) :
    minkDot (J_bwd Φ) (J_fwd Ψ) = 2 * Complex.normSq (star Φ ⬝ᵥ Ψ) :=
  (twin_frame_lagrange_duality Φ Ψ).1

/-- Symmetric forward/parity-reversed cross term. -/
lemma J_fwd_J_bwd_cross (Φ Ψ : Fin 2 → ℂ) :
    minkDot (J_fwd Ψ) (J_bwd Φ) = 2 * Complex.normSq (star Φ ⬝ᵥ Ψ) := by
  simp [minkDot, J_fwd, J_bwd, pauli4, pauli4Bar, pauli3, dotProduct, Matrix.mulVec,
    Fin.sum_univ_two, Complex.normSq_apply]
  ring

/-- Vector and axial combinations have opposite norm squares and are
orthogonal, on this finite Pauli-spinor carrier. -/
theorem twin_frame_chiral_currents (Φ Ψ : Fin 2 → ℂ) :
    minkDot (J_bwd Φ + J_fwd Ψ) (J_bwd Φ + J_fwd Ψ) =
        4 * Complex.normSq (star Φ ⬝ᵥ Ψ) ∧
    minkDot (J_fwd Ψ - J_bwd Φ) (J_fwd Ψ - J_bwd Φ) =
        -4 * Complex.normSq (star Φ ⬝ᵥ Ψ) ∧
    minkDot (J_bwd Φ + J_fwd Ψ) (J_fwd Ψ - J_bwd Φ) = 0 ∧
    minkDot (J_fwd Ψ - J_bwd Φ) (J_bwd Φ + J_fwd Ψ) = 0 := by
  have hcross := J_bwd_J_fwd_cross Φ Ψ
  have hcross' := J_fwd_J_bwd_cross Φ Ψ
  have hfwd := J_fwd_null Ψ
  have hbwd := J_bwd_null Φ
  have hdot_add (u v w : Fin 4 → ℝ) :
      minkDot (u + v) w = minkDot u w + minkDot v w := by
    simp only [minkDot, Pi.add_apply]; ring
  have hdot_sub (u v w : Fin 4 → ℝ) :
      minkDot (u - v) w = minkDot u w - minkDot v w := by
    simp only [minkDot, Pi.sub_apply]; ring
  have hdot_right_add (u v w : Fin 4 → ℝ) :
      minkDot u (v + w) = minkDot u v + minkDot u w := by
    simp only [minkDot, Pi.add_apply]; ring
  have hdot_right_sub (u v w : Fin 4 → ℝ) :
      minkDot u (v - w) = minkDot u v - minkDot u w := by
    simp only [minkDot, Pi.sub_apply]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hdot_add, hdot_right_add, hdot_right_add, hbwd, hfwd, hcross, hcross']
    ring
  · rw [hdot_sub, hdot_right_sub, hdot_right_sub, hfwd, hbwd, hcross, hcross']
    ring
  · rw [hdot_add, hdot_right_sub, hdot_right_sub, hfwd, hbwd, hcross, hcross']
    ring
  · rw [hdot_sub, hdot_right_add, hdot_right_add, hfwd, hbwd, hcross, hcross']
    ring

end InfoGeometry.Canonical.TwinSectorSpinFrames
