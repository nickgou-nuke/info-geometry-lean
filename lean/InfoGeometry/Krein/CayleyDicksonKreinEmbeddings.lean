/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Krein.DoubleRealKreinGrading
import InfoGeometry.Clifford.Clifford55
import InfoGeometry.Algebra.CliffordCl8SpinorTriality
import InfoGeometry.Algebra.CompactOctonion
import InfoGeometry.Algebra.ManivelG2SplitOctonions
import InfoGeometry.Algebra.ZornVectorMatrix
import InfoGeometry.Algebra.NoFaithfulAssociativeModel
import InfoGeometry.Algebra.OctonionMatrixObstruction
import InfoGeometry.Canonical.SplitOctonionJordanWignerIntertwiner
import InfoGeometry.Lie.KreinCl44TrialityBottCayleyClosure
import InfoGeometry.Algebra.BiquaternionSplitBiquaternionSignatures
import InfoGeometry.Algebra.PauliQuaternionSplitComparison

/-!
# Cayley–Dickson Embeddings and Non-Associative Obstructions in the `4N` Real Krein Algebra

This module formalizes the full associative vs non-associative Cayley–Dickson hierarchy
inside the `4N × 4N` double real Krein algebra `KreinMat4N (N + 1)` and `Cl(5, 5)`:

1. **Five Literal Injective Associative `AlgHom`s into `KreinMat4N (N + 1)`**:
   - `embedRealInKrein4N : ℝ →ₐ[ℝ] KreinMat4N (N + 1)`
   - `embedComplexInKrein4N : ℂ →ₐ[ℝ] KreinMat4N (N + 1)` (with Krein-unitarity on `S¹`)
   - `embedQuaternionInKrein4N : Quaternion ℝ →ₐ[ℝ] KreinMat4N (N + 1)` (`conj` ↔ transpose)
   - `embedSplitComplexInKrein4N : (ℝ × ℝ) →ₐ[ℝ] KreinMat4N (N + 1)` (with `K`-conjugation
     realizing the split involution `(a, b) ↦ (b, a)`)
   - `embedSplitQuaternionInKrein4N : Matrix (Fin 2) (Fin 2) ℝ →ₐ[ℝ] KreinMat4N (N + 1)`
     (with Krein-adjoint `K * Xᵀ * K` realizing `diag(1, -1) * Xᵀ * diag(1, -1)` and
     symplectic conjugation realizing `X.adjugate`).
2. **Compact Octonions `𝕆` (`CompactOctonion ℝ`)**:
   - Explicit non-associativity witness and non-embedding in `Cl55` via
     `NoFaithfulAssociativeModel.no_faithful_mul_rep_to_associative_of_nonassoc`.
   - Left/right multiplication operators generate `Cl(0, 7)` on the 8D carrier
     `CompactOctonion ℝ`, `Cl(7, 0)` on the 16D doubled carrier
     `CompactOctonion ℝ × CompactOctonion ℝ`, and `Cl(8, 0)` / `Spin(8)` triality via
     `CliffordCl8SpinorTriality.master_spin8_triality_chiral_parity`.
3. **Split Octonions `𝕆'` (`ZornVectorMatrix ℝ` & `ZornMatrix ℝ`)**:
   - Non-embedding in `Cl55` (`OctonionMatrixObstruction` + `ZornVectorMatrix` witness).
   - Split-octonion left multiplication generates an action of `Cl(3, 3)` on the
     8-dimensional spinor space (`SplitOctonionJordanWignerIntertwiner`), embedding into
     the 8D chiral spinor factor of `Cl(4, 4) ⊂ Cl(5, 5)` via
     `KreinCl44TrialityBottCayleyClosure.gamma44CommutantEquivProdMat8` and
     `Cl44Cl11Periodicity.cl44TensorCl11EquivCl55`.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Krein.CayleyDicksonKreinEmbeddings

open scoped Matrix TensorProduct
open Matrix
open InfoGeometry.Krein.DoubleRealKreinGrading
open InfoGeometry.Clifford.Clifford55
open InfoGeometry.Algebra.BrauerWallPeriodicity
open InfoGeometry.Clifford.Cl44Cl11Periodicity
open InfoGeometry.Canonical.CuntzO2SplitClifford55CARTower
open InfoGeometry.Algebra.CliffordCl8SpinorTriality
open InfoGeometry.Algebra
open InfoGeometry.Canonical.SplitOctonionJordanWignerIntertwiner
open InfoGeometry.Canonical.SplitOctonionClifford33Soldering
open InfoGeometry.Canonical.SplitOctonionParaKahlerNullCone
open InfoGeometry.Canonical.MajoranaEightByEightJW
open InfoGeometry.Lie.KreinCl44TrialityBottCayleyClosure
open InfoGeometry.Lie.KreinCl44SplitG2DerivationPosetSynthesis
open InfoGeometry.Algebra.BiquaternionSplitBiquaternionSignatures
open InfoGeometry.Algebra.PauliQuaternionSplitComparison

/-! ## Section 1: `4N × 4N` Real Krein Matrix Algebra and Kronecker `M₄(ℝ)` Embedding -/

/-- The `4N × 4N` real Krein matrix algebra. -/
abbrev KreinMat4N (N : ℕ) := Matrix (Fin (4 * N)) (Fin (4 * N)) ℝ

private def pair4Equiv : Fin 2 × Fin 2 ≃ Fin 4 :=
  finProdFinEquiv

/-- Index equivalence `Fin 4 × Fin (N + 1) ≃ Fin (4 * (N + 1))` aligned with
`DoubleRealKreinGrading.quadIndexEquiv (N + 1)`. -/
def fin4NEquiv (N : ℕ) : Fin 4 × Fin (N + 1) ≃ Fin (4 * (N + 1)) :=
  (Equiv.prodCongr pair4Equiv.symm (Equiv.refl (Fin (N + 1)))).trans
    (quadIndexEquiv (N + 1))

/-- Canonical injective `ℝ`-algebra embedding `M₄(ℝ) →ₐ[ℝ] KreinMat4N (N + 1)`
sending `M` to `M ⊗ I_{N + 1}`. -/
def kron4N (N : ℕ) : Matrix (Fin 4) (Fin 4) ℝ →ₐ[ℝ] KreinMat4N (N + 1) where
  toFun M :=
    Matrix.reindex (fin4NEquiv N) (fin4NEquiv N)
      (Matrix.of fun p q : Fin 4 × Fin (N + 1) =>
        if p.2 = q.2 then M p.1 q.1 else 0)
  map_one' := by
    ext i j
    obtain ⟨p, rfl⟩ := (fin4NEquiv N).surjective i
    obtain ⟨q, rfl⟩ := (fin4NEquiv N).surjective j
    by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2 <;>
      simp [Matrix.one_apply, Prod.ext_iff, h1, h2]
  map_mul' A B := by
    ext i j
    obtain ⟨⟨p1, p2⟩, rfl⟩ := (fin4NEquiv N).surjective i
    obtain ⟨⟨q1, q2⟩, rfl⟩ := (fin4NEquiv N).surjective j
    rw [Matrix.mul_apply, ← Equiv.sum_comp (fin4NEquiv N), Fintype.sum_prod_type]
    by_cases h2 : p2 = q2
    · subst h2
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
        Matrix.of_apply, ↓reduceIte, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single p2]
      · simp
      · intro r _ hr
        simp [hr.symm]
      · intro hp; exact absurd (Finset.mem_univ p2) hp
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
        Matrix.of_apply, h2, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun r _ => ?_
      by_cases hpr : p2 = r
      · subst hpr; simp [h2]
      · simp [hpr]
  map_zero' := by
    ext i j
    obtain ⟨p, rfl⟩ := (fin4NEquiv N).surjective i
    obtain ⟨q, rfl⟩ := (fin4NEquiv N).surjective j
    simp
  map_add' A B := by
    ext i j
    obtain ⟨p, rfl⟩ := (fin4NEquiv N).surjective i
    obtain ⟨q, rfl⟩ := (fin4NEquiv N).surjective j
    by_cases h2 : p.2 = q.2 <;> simp [h2]
  commutes' r := by
    ext i j
    obtain ⟨p, rfl⟩ := (fin4NEquiv N).surjective i
    obtain ⟨q, rfl⟩ := (fin4NEquiv N).surjective j
    by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2 <;>
      simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply, Prod.ext_iff, h1, h2]

theorem kron4N_injective (N : ℕ) : Function.Injective (kron4N N) := by
  intro A B h
  ext a b
  have h0 := congrFun (congrFun h (fin4NEquiv N (a, 0))) (fin4NEquiv N (b, 0))
  simpa [kron4N] using h0

theorem kron4N_transpose (N : ℕ) (M : Matrix (Fin 4) (Fin 4) ℝ) :
    (kron4N N M)ᵀ = kron4N N Mᵀ := by
  ext i j
  obtain ⟨p, rfl⟩ := (fin4NEquiv N).surjective i
  obtain ⟨q, rfl⟩ := (fin4NEquiv N).surjective j
  by_cases h2 : p.2 = q.2 <;> simp [kron4N, h2, eq_comm]

private def sigma3_4 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1]

private def tau3_4 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0]

private theorem kron4N_sigma3_eq (N : ℕ) : kron4N N sigma3_4 = sigma3Mat (N + 1) := by
  ext i j
  obtain ⟨⟨s, r⟩, rfl⟩ := (fin4NEquiv N).surjective i
  obtain ⟨⟨t, u⟩, rfl⟩ := (fin4NEquiv N).surjective j
  obtain ⟨⟨s1, s2⟩, rfl⟩ := pair4Equiv.surjective s
  obtain ⟨⟨t1, t2⟩, rfl⟩ := pair4Equiv.surjective t
  by_cases hru : r = u
  · subst hru
    fin_cases s1 <;> fin_cases s2 <;> fin_cases t1 <;> fin_cases t2 <;>
      simp [kron4N, fin4NEquiv, sigma3Mat, sigma3_4, pair4Equiv, finProdFinEquiv,
        Fin.divNat, Fin.modNat]
  · simp [kron4N, fin4NEquiv, sigma3Mat, hru]

private theorem kron4N_tau3_eq (N : ℕ) : kron4N N tau3_4 = tau3Mat (N + 1) := by
  ext i j
  obtain ⟨⟨s, r⟩, rfl⟩ := (fin4NEquiv N).surjective i
  obtain ⟨⟨t, u⟩, rfl⟩ := (fin4NEquiv N).surjective j
  obtain ⟨⟨s1, s2⟩, rfl⟩ := pair4Equiv.surjective s
  obtain ⟨⟨t1, t2⟩, rfl⟩ := pair4Equiv.surjective t
  by_cases hru : r = u
  · subst hru
    fin_cases s1 <;> fin_cases s2 <;> fin_cases t1 <;> fin_cases t2 <;>
      simp [kron4N, fin4NEquiv, tau3Mat, tau3_4, pair4Equiv, finProdFinEquiv,
        Fin.divNat, Fin.modNat]
  · simp [kron4N, fin4NEquiv, tau3Mat, hru]

/-! ## Section 2: Five Literal Injective Associative Embeddings into `KreinMat4N (N + 1)` -/

/-- 1. Literal injective associative embedding `ℝ →ₐ[ℝ] KreinMat4N (N + 1)`. -/
def embedRealInKrein4N (N : ℕ) : ℝ →ₐ[ℝ] KreinMat4N (N + 1) :=
  Algebra.ofId ℝ (KreinMat4N (N + 1))

theorem embedRealInKrein4N_injective (N : ℕ) :
    Function.Injective (embedRealInKrein4N N) := by
  intro r s hrs
  have h00 := congrFun (congrFun hrs 0) 0
  simpa [embedRealInKrein4N, Algebra.algebraMap_eq_smul_one] using h00

/-- 2. Literal injective associative embedding `ℂ →ₐ[ℝ] KreinMat4N (N + 1)` sending
`x + i y ↦ x • I + y • τ₃`. -/
def embedComplexInKrein4N (N : ℕ) : ℂ →ₐ[ℝ] KreinMat4N (N + 1) where
  toFun z := z.re • (1 : KreinMat4N (N + 1)) + z.im • tau3Mat (N + 1)
  map_one' := by simp
  map_mul' z w := by
    have hsq : tau3Mat (N + 1) * tau3Mat (N + 1) = -1 := tau3Mat_sq (N + 1)
    simp only [Complex.mul_re, Complex.mul_im, add_mul, mul_add, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, one_mul, mul_one, hsq, smul_neg, sub_smul, add_smul]
    module
  map_zero' := by simp
  map_add' z w := by
    simp only [Complex.add_re, Complex.add_im, add_smul]
    abel_nf
  commutes' r := by
    simp [Algebra.algebraMap_eq_smul_one]

theorem embedComplexInKrein4N_injective (N : ℕ) :
    Function.Injective (embedComplexInKrein4N N) := by
  intro z w hzw
  have hre : embedComplexInKrein4N N z =
      kron4N N (z.re • (1 : Matrix (Fin 4) (Fin 4) ℝ) + z.im • tau3_4) := by
    simp [embedComplexInKrein4N, kron4N_tau3_eq]
  have hw : embedComplexInKrein4N N w =
      kron4N N (w.re • (1 : Matrix (Fin 4) (Fin 4) ℝ) + w.im • tau3_4) := by
    simp [embedComplexInKrein4N, kron4N_tau3_eq]
  rw [hre, hw] at hzw
  have hm := kron4N_injective N hzw
  have h00 := congrFun (congrFun hm 0) 0
  have h10 := congrFun (congrFun hm 1) 0
  simp [tau3_4] at h00 h10
  exact Complex.ext h00 h10

/-- Complex unit circle `S¹` (`‖z‖² = 1`) embeds as Krein-unitary operators preserving
`sigma3Mat (N + 1)`. -/
theorem embedComplexInKrein4N_kreinUnitary (N : ℕ) {z : ℂ}
    (hz : z.re ^ 2 + z.im ^ 2 = 1) :
    (embedComplexInKrein4N N z)ᵀ * sigma3Mat (N + 1) * embedComplexInKrein4N N z =
      sigma3Mat (N + 1) := by
  have hcomm : tau3Mat (N + 1) * sigma3Mat (N + 1) = sigma3Mat (N + 1) * tau3Mat (N + 1) :=
    tau3Mat_comm_sigma3Mat (N + 1)
  have hsq : tau3Mat (N + 1) * tau3Mat (N + 1) = -1 := tau3Mat_sq (N + 1)
  have hT : (embedComplexInKrein4N N z)ᵀ =
      z.re • (1 : KreinMat4N (N + 1)) - z.im • tau3Mat (N + 1) := by
    dsimp [embedComplexInKrein4N]
    rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul,
      Matrix.transpose_one, tau3Mat_transpose, smul_neg, sub_eq_add_neg]
  rw [hT]
  dsimp [embedComplexInKrein4N]
  have htst : tau3Mat (N + 1) * sigma3Mat (N + 1) * tau3Mat (N + 1) = -sigma3Mat (N + 1) := by
    rw [Matrix.mul_assoc, ← hcomm, ← Matrix.mul_assoc, hsq, Matrix.neg_mul, Matrix.one_mul]
  calc (z.re • (1 : KreinMat4N (N + 1)) - z.im • tau3Mat (N + 1)) * sigma3Mat (N + 1) *
        (z.re • 1 + z.im • tau3Mat (N + 1))
      = (z.re ^ 2) • sigma3Mat (N + 1) -
          (z.im ^ 2) • (tau3Mat (N + 1) * sigma3Mat (N + 1) * tau3Mat (N + 1)) +
          (z.re * z.im) • (sigma3Mat (N + 1) * tau3Mat (N + 1) -
            tau3Mat (N + 1) * sigma3Mat (N + 1)) := by
          simp only [sub_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
            one_mul, mul_one, pow_two]
          module
    _ = (z.re ^ 2 + z.im ^ 2) • sigma3Mat (N + 1) := by
          rw [htst, hcomm, sub_self, smul_zero, add_zero, smul_neg,
            sub_neg_eq_add, ← add_smul]
    _ = sigma3Mat (N + 1) := by rw [hz, one_smul]

private def quatToMat4 : Quaternion ℝ →ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℝ where
  toFun q :=
    !![q.re, -q.imI, -q.imJ, -q.imK;
       q.imI, q.re, -q.imK, q.imJ;
       q.imJ, q.imK, q.re, -q.imI;
       q.imK, -q.imJ, q.imI, q.re]
  map_one' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_mul' p q := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four] <;> ring
  map_zero' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_add' p q := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  commutes' r := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Algebra.algebraMap_eq_smul_one]

private def sheetConj4 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, -1]

private theorem quatToMat4_eq_doubleRealKreinBlock (q : Quaternion ℝ) :
    sheetConj4 * quatToMat4 q * sheetConj4 =
      doubleRealKreinBlock
        (realifyMatrix (N := 1) !![q.re] !![q.imI])
        (realifyMatrix (N := 1) !![q.imJ] !![-q.imK]) := by
  ext i j
  obtain ⟨⟨p1, p2⟩, rfl⟩ := (doubleIndexEquiv 1).surjective i
  obtain ⟨⟨q1, q2⟩, rfl⟩ := (doubleIndexEquiv 1).surjective j
  obtain ⟨⟨p2a, p2b⟩, hp2⟩ := (realifyIndexEquiv 1).surjective p2
  obtain ⟨⟨q2a, q2b⟩, hq2⟩ := (realifyIndexEquiv 1).surjective q2
  subst hp2 hq2
  fin_cases p1 <;> fin_cases q1 <;> fin_cases p2a <;> fin_cases q2a <;>
    fin_cases p2b <;> fin_cases q2b <;>
    simp [sheetConj4, quatToMat4, doubleRealKreinBlock, realifyMatrix, doubleIndexEquiv,
      realifyIndexEquiv, finProdFinEquiv, Matrix.mul_apply, Fin.sum_univ_four,
      Fin.divNat, Fin.modNat]

/-- 3. Literal injective associative embedding `Quaternion ℝ →ₐ[ℝ] KreinMat4N (N + 1)`
via the Cayley–Dickson `doubleRealKreinBlock` construction. -/
def embedQuaternionInKrein4N (N : ℕ) : Quaternion ℝ →ₐ[ℝ] KreinMat4N (N + 1) :=
  (kron4N N).comp quatToMat4

theorem embedQuaternionInKrein4N_injective (N : ℕ) :
    Function.Injective (embedQuaternionInKrein4N N) := by
  intro p q hpq
  have hm := kron4N_injective N hpq
  have h00 := congrFun (congrFun hm 0) 0
  have h10 := congrFun (congrFun hm 1) 0
  have h20 := congrFun (congrFun hm 2) 0
  have h30 := congrFun (congrFun hm 3) 0
  simp [quatToMat4] at h00 h10 h20 h30
  exact QuaternionAlgebra.ext h00 h10 h20 h30

theorem embedQuaternionInKrein4N_conj (N : ℕ) (q : Quaternion ℝ) :
    (embedQuaternionInKrein4N N q)ᵀ = embedQuaternionInKrein4N N (star q) := by
  change (kron4N N (quatToMat4 q))ᵀ = kron4N N (quatToMat4 (star q))
  rw [kron4N_transpose]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quatToMat4]

private def sheetSwap4 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 1, 0;
     0, 0, 0, 1;
     1, 0, 0, 0;
     0, 1, 0, 0]

private theorem sheetSwap4_sq : sheetSwap4 * sheetSwap4 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sheetSwap4, Matrix.mul_apply, Fin.sum_univ_four]

private theorem sheetSwap4_transpose : sheetSwap4ᵀ = sheetSwap4 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sheetSwap4]

private theorem sigma3_4_mul_sheetSwap4_mul_sigma3_4 :
    sigma3_4 * sheetSwap4 * sigma3_4 = -sheetSwap4 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sigma3_4, sheetSwap4, Matrix.mul_apply, Fin.sum_univ_four]

private theorem sigma3_4_sq : sigma3_4 * sigma3_4 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sigma3_4, Matrix.mul_apply, Fin.sum_univ_four]

private def splitComplexToMat4 : (ℝ × ℝ) →ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℝ where
  toFun x := ((x.1 + x.2) / 2) • (1 : Matrix (Fin 4) (Fin 4) ℝ) +
    ((x.1 - x.2) / 2) • sheetSwap4
  map_one' := by
    simp
  map_mul' x y := by
    simp only [Prod.fst_mul, Prod.snd_mul, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, one_mul, mul_one, sheetSwap4_sq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sheetSwap4] <;> ring
  map_zero' := by simp
  map_add' x y := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sheetSwap4] <;> ring
  commutes' r := by
    simp [Algebra.algebraMap_eq_smul_one]

/-- 4. Literal injective associative embedding of split-complex numbers `(ℝ × ℝ) →ₐ[ℝ] KreinMat4N (N + 1)`,
sending `(a, b)` to `((a + b)/2) • I + ((a - b)/2) • (sheet swap)` and compatible with
`BiquaternionSplitBiquaternionSignatures.HyperbolicScalar`. -/
def embedSplitComplexInKrein4N (N : ℕ) : (ℝ × ℝ) →ₐ[ℝ] KreinMat4N (N + 1) :=
  (kron4N N).comp splitComplexToMat4

theorem embedSplitComplexInKrein4N_injective (N : ℕ) :
    Function.Injective (embedSplitComplexInKrein4N N) := by
  intro x y hxy
  have hm := kron4N_injective N hxy
  have h00 := congrFun (congrFun hm 0) 0
  have h02 := congrFun (congrFun hm 0) 2
  simp [splitComplexToMat4, sheetSwap4] at h00 h02
  ext <;> linarith

/-- `K`-compatibility for `split-ℂ`: conjugating by `K = sigma3Mat (N + 1)` implements the
split-complex involution `(a, b) ↦ (b, a)`. -/
theorem embedSplitComplexInKrein4N_K_conj (N : ℕ) (x : ℝ × ℝ) :
    sigma3Mat (N + 1) * embedSplitComplexInKrein4N N x * sigma3Mat (N + 1) =
      embedSplitComplexInKrein4N N (x.2, x.1) := by
  dsimp [embedSplitComplexInKrein4N]
  rw [← kron4N_sigma3_eq, ← map_mul, ← map_mul]
  congr 1
  dsimp [splitComplexToMat4]
  simp only [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one,
    sigma3_4_sq, sigma3_4_mul_sheetSwap4_mul_sigma3_4, smul_neg]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sheetSwap4] <;> ring

/-- The Krein adjoint `K * Mᵀ * K` of `embedSplitComplexInKrein4N N (a, b)` equals
`embedSplitComplexInKrein4N N (b, a)`. -/
theorem embedSplitComplexInKrein4N_kreinAdjoint (N : ℕ) (x : ℝ × ℝ) :
    sigma3Mat (N + 1) * (embedSplitComplexInKrein4N N x)ᵀ * sigma3Mat (N + 1) =
      embedSplitComplexInKrein4N N (x.2, x.1) := by
  have hT : (embedSplitComplexInKrein4N N x)ᵀ = embedSplitComplexInKrein4N N x := by
    change (kron4N N (splitComplexToMat4 x))ᵀ = kron4N N (splitComplexToMat4 x)
    rw [kron4N_transpose]
    congr 1
    dsimp [splitComplexToMat4]
    rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul,
      Matrix.transpose_one, sheetSwap4_transpose]
  rw [hT]
  exact embedSplitComplexInKrein4N_K_conj N x

/-- Agreement with `BiquaternionSplitBiquaternionSignatures.hMul`, `hOne`, `hL`. -/
theorem embedSplitComplexInKrein4N_hyperbolicScalar (N : ℕ) (x y : HyperbolicScalar) :
    embedSplitComplexInKrein4N N (hMul x y) =
      embedSplitComplexInKrein4N N x * embedSplitComplexInKrein4N N y ∧
    embedSplitComplexInKrein4N N hOne = 1 ∧
    embedSplitComplexInKrein4N N hL * embedSplitComplexInKrein4N N hL = 1 :=
  ⟨_root_.map_mul (embedSplitComplexInKrein4N N) x y,
   by unfold hOne; exact _root_.map_one (embedSplitComplexInKrein4N N),
   by
     rw [← _root_.map_mul, show hL * hL = hMul hL hL from rfl, hL_sq]
     unfold hOne; exact _root_.map_one (embedSplitComplexInKrein4N N)⟩

private def splitQuatToMat4 :
    Matrix (Fin 2) (Fin 2) ℝ →ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℝ where
  toFun X :=
    Matrix.reindex pair4Equiv pair4Equiv
      (Matrix.of fun p q : Fin 2 × Fin 2 => if p.2 = q.2 then X p.1 q.1 else 0)
  map_one' := by
    ext i j
    obtain ⟨⟨i1, i2⟩, rfl⟩ := pair4Equiv.surjective i
    obtain ⟨⟨j1, j2⟩, rfl⟩ := pair4Equiv.surjective j
    fin_cases i1 <;> fin_cases i2 <;> fin_cases j1 <;> fin_cases j2 <;>
      simp [pair4Equiv, finProdFinEquiv, Fin.divNat, Fin.modNat]
  map_mul' X Y := by
    ext i j
    obtain ⟨⟨i1, i2⟩, rfl⟩ := pair4Equiv.surjective i
    obtain ⟨⟨j1, j2⟩, rfl⟩ := pair4Equiv.surjective j
    rw [Matrix.mul_apply, ← Equiv.sum_comp pair4Equiv, Fintype.sum_prod_type]
    fin_cases i1 <;> fin_cases i2 <;> fin_cases j1 <;> fin_cases j2 <;>
      simp [Fin.sum_univ_two]
  map_zero' := by
    ext i j
    obtain ⟨⟨i1, i2⟩, rfl⟩ := pair4Equiv.surjective i
    obtain ⟨⟨j1, j2⟩, rfl⟩ := pair4Equiv.surjective j
    fin_cases i1 <;> fin_cases i2 <;> fin_cases j1 <;> fin_cases j2 <;> simp
  map_add' X Y := by
    ext i j
    obtain ⟨⟨i1, i2⟩, rfl⟩ := pair4Equiv.surjective i
    obtain ⟨⟨j1, j2⟩, rfl⟩ := pair4Equiv.surjective j
    fin_cases i1 <;> fin_cases i2 <;> fin_cases j1 <;> fin_cases j2 <;> simp
  commutes' r := by
    ext i j
    obtain ⟨⟨i1, i2⟩, rfl⟩ := pair4Equiv.surjective i
    obtain ⟨⟨j1, j2⟩, rfl⟩ := pair4Equiv.surjective j
    fin_cases i1 <;> fin_cases i2 <;> fin_cases j1 <;> fin_cases j2 <;>
      simp [pair4Equiv, finProdFinEquiv, Fin.divNat, Fin.modNat, Algebra.algebraMap_eq_smul_one]

/-- 5. Literal injective associative embedding of split-quaternions `ℍ' ≅ M₂(ℝ)` into
`KreinMat4N (N + 1)` (`X ↦ X ⊗ I₂ ⊗ I_{N + 1}`). -/
def embedSplitQuaternionInKrein4N (N : ℕ) :
    Matrix (Fin 2) (Fin 2) ℝ →ₐ[ℝ] KreinMat4N (N + 1) :=
  (kron4N N).comp splitQuatToMat4

theorem embedSplitQuaternionInKrein4N_injective (N : ℕ) :
    Function.Injective (embedSplitQuaternionInKrein4N N) := by
  intro X Y hXY
  have hm := kron4N_injective N hXY
  ext a b
  have hab := congrFun (congrFun hm (pair4Equiv (a, 0))) (pair4Equiv (b, 0))
  simpa [splitQuatToMat4] using hab

/-- `K`-compatibility for `ℍ' ≅ M₂(ℝ)`: the Krein adjoint `K * Mᵀ * K` implements the
split-quaternion transpose conjugation `sqK * Xᵀ * sqK = diag(1, -1) * Xᵀ * diag(1, -1)`. -/
theorem embedSplitQuaternionInKrein4N_kreinAdjoint (N : ℕ)
    (X : Matrix (Fin 2) (Fin 2) ℝ) :
    sigma3Mat (N + 1) * (embedSplitQuaternionInKrein4N N X)ᵀ * sigma3Mat (N + 1) =
      embedSplitQuaternionInKrein4N N
        (SplitQuaternionMatrices.sqK * Xᵀ * SplitQuaternionMatrices.sqK) := by
  have hK : sigma3Mat (N + 1) = embedSplitQuaternionInKrein4N N SplitQuaternionMatrices.sqK := by
    dsimp [embedSplitQuaternionInKrein4N]
    rw [← kron4N_sigma3_eq]
    congr 1
    ext i j
    obtain ⟨⟨i1, i2⟩, rfl⟩ := pair4Equiv.surjective i
    obtain ⟨⟨j1, j2⟩, rfl⟩ := pair4Equiv.surjective j
    fin_cases i1 <;> fin_cases i2 <;> fin_cases j1 <;> fin_cases j2 <;>
      simp [sigma3_4, splitQuatToMat4, SplitQuaternionMatrices.sqK, pair4Equiv, finProdFinEquiv,
        Fin.divNat, Fin.modNat]
  have hT : (embedSplitQuaternionInKrein4N N X)ᵀ = embedSplitQuaternionInKrein4N N Xᵀ := by
    dsimp [embedSplitQuaternionInKrein4N]
    rw [kron4N_transpose]
    congr 1
    ext i j
    obtain ⟨⟨i1, i2⟩, rfl⟩ := pair4Equiv.surjective i
    obtain ⟨⟨j1, j2⟩, rfl⟩ := pair4Equiv.surjective j
    fin_cases i1 <;> fin_cases i2 <;> fin_cases j1 <;> fin_cases j2 <;>
      simp [splitQuatToMat4]
  rw [hK, hT, ← _root_.map_mul, ← _root_.map_mul]

/-- Symplectic conjugation implements the exact split-quaternion bar / adjugate involution
`X.adjugate` inside `KreinMat4N (N + 1)`. -/
theorem embedSplitQuaternionInKrein4N_sympAdjugate (N : ℕ)
    (X : Matrix (Fin 2) (Fin 2) ℝ) :
    embedSplitQuaternionInKrein4N N SplitQuaternionMatrices.sqI *
        (embedSplitQuaternionInKrein4N N X)ᵀ *
        (-embedSplitQuaternionInKrein4N N SplitQuaternionMatrices.sqI) =
      embedSplitQuaternionInKrein4N N X.adjugate := by
  have hT : (embedSplitQuaternionInKrein4N N X)ᵀ = embedSplitQuaternionInKrein4N N Xᵀ := by
    dsimp [embedSplitQuaternionInKrein4N]
    rw [kron4N_transpose]
    congr 1
    ext i j
    obtain ⟨⟨i1, i2⟩, rfl⟩ := pair4Equiv.surjective i
    obtain ⟨⟨j1, j2⟩, rfl⟩ := pair4Equiv.surjective j
    fin_cases i1 <;> fin_cases i2 <;> fin_cases j1 <;> fin_cases j2 <;>
      simp [splitQuatToMat4]
  rw [hT, ← map_neg, ← _root_.map_mul, ← _root_.map_mul]
  congr 1
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two, SplitQuaternionMatrices.sqI,
    Matrix.adjugate_fin_two, Matrix.transpose_apply, Matrix.neg_apply]
  fin_cases i <;> fin_cases j <;> simp

/-- Comparison between compact quaternion generators (`quatI, quatJ, quatK`, all squaring to `-1`)
and split-quaternion generators (`sqI, sqJ, sqK` embedded in `KreinMat4N (N + 1)`, signature
`(-1, +1, +1)`). -/
theorem compact_vs_split_quaternion_in_krein4N (N : ℕ) :
    (embedQuaternionInKrein4N N ⟨0, 1, 0, 0⟩ ^ 2 = -1 ∧
     embedQuaternionInKrein4N N ⟨0, 0, 1, 0⟩ ^ 2 = -1 ∧
     embedQuaternionInKrein4N N ⟨0, 0, 0, 1⟩ ^ 2 = -1) ∧
    (embedSplitQuaternionInKrein4N N SplitQuaternionMatrices.sqI ^ 2 = -1 ∧
     embedSplitQuaternionInKrein4N N SplitQuaternionMatrices.sqJ ^ 2 = 1 ∧
     embedSplitQuaternionInKrein4N N SplitQuaternionMatrices.sqK ^ 2 = 1) ∧
    (quatI * quatI = -1 ∧ quatJ * quatJ = -1 ∧ quatK * quatK = -1) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, quatI_sq, quatJ_sq, quatK_sq⟩
  · rw [pow_two, ← _root_.map_mul]
    have hq : (⟨0, 1, 0, 0⟩ : Quaternion ℝ) * ⟨0, 1, 0, 0⟩ = -1 := by
      apply QuaternionAlgebra.ext <;> simp
    rw [hq, map_neg, _root_.map_one]
  · rw [pow_two, ← _root_.map_mul]
    have hq : (⟨0, 0, 1, 0⟩ : Quaternion ℝ) * ⟨0, 0, 1, 0⟩ = -1 := by
      apply QuaternionAlgebra.ext <;> simp
    rw [hq, map_neg, _root_.map_one]
  · rw [pow_two, ← _root_.map_mul]
    have hq : (⟨0, 0, 0, 1⟩ : Quaternion ℝ) * ⟨0, 0, 0, 1⟩ = -1 := by
      apply QuaternionAlgebra.ext <;> simp
    rw [hq, map_neg, _root_.map_one]
  · rw [pow_two, ← _root_.map_mul, SplitQuaternionMatrices.sqI_sq, map_neg, _root_.map_one]
  · rw [pow_two, ← _root_.map_mul, SplitQuaternionMatrices.sqJ_sq, _root_.map_one]
  · rw [pow_two, ← _root_.map_mul, SplitQuaternionMatrices.sqK_sq, _root_.map_one]

/-! ## Section 3: Non-Associative `𝕆` (`CompactOctonion ℝ`), `Cl(0, 7)`, `Cl(7, 0)`, & `Spin(8)` Triality -/

/-- Explicit non-associativity witness in `CompactOctonion ℝ`. -/
theorem compactOctonion_nonassociative_witness :
    ∃ x y z : CompactOctonion ℝ,
      CompactOctonion.mul (CompactOctonion.mul x y) z ≠
        CompactOctonion.mul x (CompactOctonion.mul y z) := by
  refine ⟨CompactOctonion.basisVec 1, CompactOctonion.basisVec 2,
    CompactOctonion.basisVec 3, ?_⟩
  intro h
  have h6 := congrArg CompactOctonion.e6 h
  simp [CompactOctonion.basisVec, CompactOctonion.mul] at h6
  norm_num at h6

/-- `CompactOctonion ℝ` cannot embed multiplicatively and injectively into `Cl55` (or any
associative algebra). -/
theorem no_associative_embedding_compactOctonion_cl55
    (f : CompactOctonion ℝ → Cl55)
    (hmul : ∀ x y : CompactOctonion ℝ, f (CompactOctonion.mul x y) = f x * f y) :
    ¬ Function.Injective f := by
  intro hinj
  let _ : Mul (CompactOctonion ℝ) := ⟨CompactOctonion.mul⟩
  exact no_faithful_mul_rep_to_associative_of_nonassoc (A := Cl55)
    compactOctonion_nonassociative_witness ⟨f, hmul, hinj⟩

/-- The seven imaginary octonion units `e₁, ..., e₇` in `CompactOctonion ℝ`. -/
def imagUnit (i : Fin 7) : CompactOctonion ℝ :=
  CompactOctonion.basisVec ⟨i.val + 1, by omega⟩

private theorem imagUnit_e0 (i : Fin 7) : (imagUnit i).e0 = 0 := by
  fin_cases i <;> rfl

private theorem imagUnit_conj (i : Fin 7) : CompactOctonion.conj (imagUnit i) = -imagUnit i := by
  fin_cases i <;> ext <;> simp [imagUnit, CompactOctonion.basisVec, CompactOctonion.conj]

private theorem imagUnit_norm (i : Fin 7) : CompactOctonion.norm (imagUnit i) = 1 := by
  fin_cases i <;> simp [imagUnit, CompactOctonion.basisVec, CompactOctonion.norm]

private theorem imagUnit_mul_self (i : Fin 7) :
    CompactOctonion.mul (imagUnit i) (imagUnit i) = -1 := by
  have h := CompactOctonion.mul_conj_self (imagUnit i)
  rw [imagUnit_conj, imagUnit_norm, one_smul, CompactOctonion.mul_neg] at h
  exact neg_eq_iff_eq_neg.mp h

private theorem imagUnit_anticomm {i j : Fin 7} (hij : i ≠ j) :
    CompactOctonion.mul (imagUnit i) (imagUnit j) +
      CompactOctonion.mul (imagUnit j) (imagUnit i) = 0 := by
  have h := CompactOctonion.mul_conj_add_conj_mul (imagUnit i) (imagUnit j)
  rw [imagUnit_conj j, imagUnit_conj i, CompactOctonion.mul_neg,
    CompactOctonion.mul_neg, ← neg_add] at h
  have hidx : (⟨i.val + 1, by omega⟩ : Fin 8) ≠ ⟨j.val + 1, by omega⟩ := by
    intro heq
    apply hij
    apply Fin.ext
    have hv := congrArg Fin.val heq
    dsimp at hv
    omega
  have hbil : CompactOctonion.bilin (imagUnit i) (imagUnit j) = 0 := by
    change CompactOctonion.bilin (CompactOctonion.basisVec ⟨i.val + 1, by omega⟩)
      (CompactOctonion.basisVec ⟨j.val + 1, by omega⟩) = 0
    rw [CompactOctonion.bilin_basis]
    simp [hidx]
  unfold CompactOctonion.bilin at hbil
  rw [imagUnit_conj j, CompactOctonion.mul_neg] at hbil
  rw [hbil, zero_smul, neg_eq_zero] at h
  exact h

private theorem add_four_cancel {α : Type*} [AddCommGroup α]
    {a b c d e f : α} (h : (a + b) + (c + d) = a + e + (f + d)) :
    b + c = e + f := by
  have hs : (b + c) - (e + f) = ((a + b) + (c + d)) - (a + e + (f + d)) := by abel
  rw [h, sub_self] at hs
  exact sub_eq_zero.mp hs

/-- Left multiplication operator `L_x : 𝕆 →ₗ[ℝ] 𝕆` on `CompactOctonion ℝ`. -/
def compactOctonionLeftMul (x : CompactOctonion ℝ) : Module.End ℝ (CompactOctonion ℝ) where
  toFun y := CompactOctonion.mul x y
  map_add' := CompactOctonion.mul_add x
  map_smul' c y := CompactOctonion.mul_smul c x y

/-- Right multiplication operator `R_x : 𝕆 →ₗ[ℝ] 𝕆` on `CompactOctonion ℝ`. -/
def compactOctonionRightMul (x : CompactOctonion ℝ) : Module.End ℝ (CompactOctonion ℝ) where
  toFun y := CompactOctonion.mul y x
  map_add' y z := CompactOctonion.add_mul y z x
  map_smul' c y := CompactOctonion.smul_mul c y x

theorem compactOctonionLeftMul_imag_sq (i : Fin 7) :
    compactOctonionLeftMul (imagUnit i) * compactOctonionLeftMul (imagUnit i) = -1 := by
  refine LinearMap.ext fun y => ?_
  change CompactOctonion.mul (imagUnit i) (CompactOctonion.mul (imagUnit i) y) = -y
  rw [← CompactOctonion.left_alternative, imagUnit_mul_self, CompactOctonion.neg_mul,
    CompactOctonion.one_mul]

theorem compactOctonionRightMul_imag_sq (i : Fin 7) :
    compactOctonionRightMul (imagUnit i) * compactOctonionRightMul (imagUnit i) = -1 := by
  refine LinearMap.ext fun y => ?_
  change CompactOctonion.mul (CompactOctonion.mul y (imagUnit i)) (imagUnit i) = -y
  rw [CompactOctonion.right_alternative, imagUnit_mul_self, CompactOctonion.mul_neg,
    CompactOctonion.mul_one]

theorem compactOctonionLeftMul_imag_anticomm :
    Pairwise fun i j : Fin 7 =>
      compactOctonionLeftMul (imagUnit i) * compactOctonionLeftMul (imagUnit j) +
        compactOctonionLeftMul (imagUnit j) * compactOctonionLeftMul (imagUnit i) = 0 := by
  intro i j hij
  refine LinearMap.ext fun y => ?_
  change CompactOctonion.mul (imagUnit i) (CompactOctonion.mul (imagUnit j) y) +
      CompactOctonion.mul (imagUnit j) (CompactOctonion.mul (imagUnit i) y) = 0
  have halt := CompactOctonion.left_alternative (imagUnit i + imagUnit j) y
  have hL : CompactOctonion.mul (CompactOctonion.mul (imagUnit i + imagUnit j)
      (imagUnit i + imagUnit j)) y =
      (CompactOctonion.mul (CompactOctonion.mul (imagUnit i) (imagUnit i)) y +
        CompactOctonion.mul (CompactOctonion.mul (imagUnit i) (imagUnit j)) y) +
      (CompactOctonion.mul (CompactOctonion.mul (imagUnit j) (imagUnit i)) y +
        CompactOctonion.mul (CompactOctonion.mul (imagUnit j) (imagUnit j)) y) := by
    rw [CompactOctonion.add_mul, CompactOctonion.mul_add, CompactOctonion.mul_add,
      CompactOctonion.add_mul, CompactOctonion.add_mul, CompactOctonion.add_mul]
  have hR : CompactOctonion.mul (imagUnit i + imagUnit j)
      (CompactOctonion.mul (imagUnit i + imagUnit j) y) =
      CompactOctonion.mul (imagUnit i) (CompactOctonion.mul (imagUnit i) y) +
        CompactOctonion.mul (imagUnit i) (CompactOctonion.mul (imagUnit j) y) +
      (CompactOctonion.mul (imagUnit j) (CompactOctonion.mul (imagUnit i) y) +
        CompactOctonion.mul (imagUnit j) (CompactOctonion.mul (imagUnit j) y)) := by
    rw [CompactOctonion.add_mul, CompactOctonion.add_mul, CompactOctonion.mul_add,
      CompactOctonion.mul_add]
  rw [hL, hR, CompactOctonion.left_alternative (imagUnit i) y,
    CompactOctonion.left_alternative (imagUnit j) y] at halt
  have hsum : CompactOctonion.mul (CompactOctonion.mul (imagUnit i) (imagUnit j) +
      CompactOctonion.mul (imagUnit j) (imagUnit i)) y =
      CompactOctonion.mul (imagUnit i) (CompactOctonion.mul (imagUnit j) y) +
      CompactOctonion.mul (imagUnit j) (CompactOctonion.mul (imagUnit i) y) := by
    rw [CompactOctonion.add_mul]
    exact add_four_cancel halt
  rw [← hsum, imagUnit_anticomm hij, CompactOctonion.zero_mul]

theorem compactOctonionRightMul_imag_anticomm :
    Pairwise fun i j : Fin 7 =>
      compactOctonionRightMul (imagUnit i) * compactOctonionRightMul (imagUnit j) +
        compactOctonionRightMul (imagUnit j) * compactOctonionRightMul (imagUnit i) = 0 := by
  intro i j hij
  refine LinearMap.ext fun y => ?_
  change CompactOctonion.mul (CompactOctonion.mul y (imagUnit j)) (imagUnit i) +
      CompactOctonion.mul (CompactOctonion.mul y (imagUnit i)) (imagUnit j) = 0
  have halt := CompactOctonion.right_alternative y (imagUnit i + imagUnit j)
  have hL : CompactOctonion.mul (CompactOctonion.mul y (imagUnit i + imagUnit j))
      (imagUnit i + imagUnit j) =
      (CompactOctonion.mul (CompactOctonion.mul y (imagUnit i)) (imagUnit i) +
        CompactOctonion.mul (CompactOctonion.mul y (imagUnit j)) (imagUnit i)) +
      (CompactOctonion.mul (CompactOctonion.mul y (imagUnit i)) (imagUnit j) +
        CompactOctonion.mul (CompactOctonion.mul y (imagUnit j)) (imagUnit j)) := by
    rw [CompactOctonion.mul_add, CompactOctonion.mul_add,
      CompactOctonion.add_mul, CompactOctonion.add_mul]
  have hR : CompactOctonion.mul y (CompactOctonion.mul (imagUnit i + imagUnit j)
      (imagUnit i + imagUnit j)) =
      CompactOctonion.mul y (CompactOctonion.mul (imagUnit i) (imagUnit i)) +
        CompactOctonion.mul y (CompactOctonion.mul (imagUnit i) (imagUnit j)) +
      (CompactOctonion.mul y (CompactOctonion.mul (imagUnit j) (imagUnit i)) +
        CompactOctonion.mul y (CompactOctonion.mul (imagUnit j) (imagUnit j))) := by
    rw [CompactOctonion.add_mul, CompactOctonion.mul_add, CompactOctonion.mul_add,
      CompactOctonion.mul_add, CompactOctonion.mul_add, CompactOctonion.mul_add]
  rw [hL, hR, ← CompactOctonion.right_alternative y (imagUnit i),
    ← CompactOctonion.right_alternative y (imagUnit j)] at halt
  have hsum : CompactOctonion.mul y (CompactOctonion.mul (imagUnit i) (imagUnit j) +
      CompactOctonion.mul (imagUnit j) (imagUnit i)) =
      CompactOctonion.mul (CompactOctonion.mul y (imagUnit j)) (imagUnit i) +
      CompactOctonion.mul (CompactOctonion.mul y (imagUnit i)) (imagUnit j) := by
    rw [CompactOctonion.mul_add]
    exact (add_four_cancel halt).symm
  rw [← hsum, imagUnit_anticomm hij, CompactOctonion.mul_zero]

/-- `Cl(0, 7) →ₐ[ℝ] Module.End ℝ (CompactOctonion ℝ)` generated by left octonion multiplication
operators on the 8-dimensional carrier `CompactOctonion ℝ`. -/
def cl07CompactOctonionLeftHom : ClPQ 0 7 →ₐ[ℝ] Module.End ℝ (CompactOctonion ℝ) :=
  cliffordPQLift Fin.elim0 (fun i => compactOctonionLeftMul (imagUnit i))
    (fun i => Fin.elim0 i) compactOctonionLeftMul_imag_sq
    (fun i => Fin.elim0 i) compactOctonionLeftMul_imag_anticomm (fun i => Fin.elim0 i)

/-- `Cl(0, 7) →ₐ[ℝ] Module.End ℝ (CompactOctonion ℝ)` generated by right octonion multiplication
operators on the 8-dimensional carrier `CompactOctonion ℝ`. -/
def cl07CompactOctonionRightHom : ClPQ 0 7 →ₐ[ℝ] Module.End ℝ (CompactOctonion ℝ) :=
  cliffordPQLift Fin.elim0 (fun i => compactOctonionRightMul (imagUnit i))
    (fun i => Fin.elim0 i) compactOctonionRightMul_imag_sq
    (fun i => Fin.elim0 i) compactOctonionRightMul_imag_anticomm (fun i => Fin.elim0 i)

/-- Doubled block-skew operator `[[0, T], [-T, 0]]` on `CompactOctonion ℝ × CompactOctonion ℝ`. -/
def doubledSkewEnd (T : Module.End ℝ (CompactOctonion ℝ)) :
    Module.End ℝ (CompactOctonion ℝ × CompactOctonion ℝ) where
  toFun p := (T p.2, -T p.1)
  map_add' p q := Prod.ext (by simp) (by simp; abel)
  map_smul' c p := Prod.ext (by simp) (by simp)

/-- Doubled swap operator `[[0, I], [I, 0]]` on `CompactOctonion ℝ × CompactOctonion ℝ`. -/
def doubledSwapEnd : Module.End ℝ (CompactOctonion ℝ × CompactOctonion ℝ) where
  toFun p := (p.2, p.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem doubledSkewEnd_mul (T₁ T₂ : Module.End ℝ (CompactOctonion ℝ)) :
    doubledSkewEnd T₁ * doubledSkewEnd T₂ =
      { toFun := fun p => (-(T₁ (T₂ p.1)), -(T₁ (T₂ p.2)))
        map_add' := fun p q => Prod.ext (by simp; abel) (by simp; abel)
        map_smul' := fun c p => Prod.ext (by simp) (by simp) } := by
  refine LinearMap.ext fun p => Prod.ext ?_ rfl
  change T₁ (-T₂ p.1) = -(T₁ (T₂ p.1))
  exact T₁.map_neg _

theorem doubledSkewEnd_sq_of_sq_neg_one {T : Module.End ℝ (CompactOctonion ℝ)}
    (hT : T * T = -1) : doubledSkewEnd T * doubledSkewEnd T = 1 := by
  refine LinearMap.ext fun p => Prod.ext ?_ ?_
  · change T (-T p.1) = p.1
    rw [T.map_neg]
    have h1 := LinearMap.congr_fun hT p.1
    change T (T p.1) = -p.1 at h1
    rw [h1, neg_neg]
  · change -(T (T p.2)) = p.2
    have h2 := LinearMap.congr_fun hT p.2
    change T (T p.2) = -p.2 at h2
    rw [h2, neg_neg]

theorem doubledSkewEnd_anticomm {T₁ T₂ : Module.End ℝ (CompactOctonion ℝ)}
    (hT : T₁ * T₂ + T₂ * T₁ = 0) :
    doubledSkewEnd T₁ * doubledSkewEnd T₂ + doubledSkewEnd T₂ * doubledSkewEnd T₁ = 0 := by
  refine LinearMap.ext fun p => Prod.ext ?_ ?_
  · change T₁ (-T₂ p.1) + T₂ (-T₁ p.1) = 0
    rw [T₁.map_neg, T₂.map_neg]
    have h1 := LinearMap.congr_fun hT p.1
    change T₁ (T₂ p.1) + T₂ (T₁ p.1) = 0 at h1
    rw [← neg_add, h1, neg_zero]
  · change -(T₁ (T₂ p.2)) + -(T₂ (T₁ p.2)) = 0
    have h2 := LinearMap.congr_fun hT p.2
    change T₁ (T₂ p.2) + T₂ (T₁ p.2) = 0 at h2
    rw [← neg_add, h2, neg_zero]

theorem doubledSwapEnd_sq : doubledSwapEnd * doubledSwapEnd = 1 := by
  refine LinearMap.ext fun _ => rfl

theorem doubledSkewEnd_anticomm_swap (T : Module.End ℝ (CompactOctonion ℝ)) :
    doubledSkewEnd T * doubledSwapEnd + doubledSwapEnd * doubledSkewEnd T = 0 := by
  refine LinearMap.ext fun p => Prod.ext ?_ ?_
  · change T p.1 + (-T p.1) = 0
    simp
  · change -T p.2 + T p.2 = 0
    simp

/-- `Cl(7, 0) →ₐ[ℝ] Module.End ℝ (CompactOctonion ℝ × CompactOctonion ℝ)` on the 16-dimensional
doubled carrier `CompactOctonion ℝ × CompactOctonion ℝ` generated by `[[0, L_{e_i}], [-L_{e_i}, 0]]`. -/
def cl70CompactOctonionDoubledHom :
    ClPQ 7 0 →ₐ[ℝ] Module.End ℝ (CompactOctonion ℝ × CompactOctonion ℝ) :=
  cliffordPQLift
    (fun i => doubledSkewEnd (compactOctonionLeftMul (imagUnit i))) Fin.elim0
    (fun i => doubledSkewEnd_sq_of_sq_neg_one (compactOctonionLeftMul_imag_sq i))
    (fun j => Fin.elim0 j)
    (fun _ _ h => doubledSkewEnd_anticomm (compactOctonionLeftMul_imag_anticomm h))
    (fun j => Fin.elim0 j)
    (fun _ j => Fin.elim0 j)

/-- Explicit `Cl(8, 0)` generator packet (`Clifford8Generators`) on the 16-dimensional doubled
octonion spinor carrier `CompactOctonion ℝ × CompactOctonion ℝ`, uniting `Cl(7, 0)` with
`doubledSwapEnd`. -/
def compactOctonionClifford8Generators :
    Clifford8Generators (Module.End ℝ (CompactOctonion ℝ × CompactOctonion ℝ)) where
  g1 := doubledSkewEnd (compactOctonionLeftMul (imagUnit 0))
  g2 := doubledSkewEnd (compactOctonionLeftMul (imagUnit 1))
  g3 := doubledSkewEnd (compactOctonionLeftMul (imagUnit 2))
  g4 := doubledSkewEnd (compactOctonionLeftMul (imagUnit 3))
  g5 := doubledSkewEnd (compactOctonionLeftMul (imagUnit 4))
  g6 := doubledSkewEnd (compactOctonionLeftMul (imagUnit 5))
  g7 := doubledSkewEnd (compactOctonionLeftMul (imagUnit 6))
  g8 := doubledSwapEnd
  g1_sq := doubledSkewEnd_sq_of_sq_neg_one (compactOctonionLeftMul_imag_sq 0)
  g2_sq := doubledSkewEnd_sq_of_sq_neg_one (compactOctonionLeftMul_imag_sq 1)
  g3_sq := doubledSkewEnd_sq_of_sq_neg_one (compactOctonionLeftMul_imag_sq 2)
  g4_sq := doubledSkewEnd_sq_of_sq_neg_one (compactOctonionLeftMul_imag_sq 3)
  g5_sq := doubledSkewEnd_sq_of_sq_neg_one (compactOctonionLeftMul_imag_sq 4)
  g6_sq := doubledSkewEnd_sq_of_sq_neg_one (compactOctonionLeftMul_imag_sq 5)
  g7_sq := doubledSkewEnd_sq_of_sq_neg_one (compactOctonionLeftMul_imag_sq 6)
  g8_sq := doubledSwapEnd_sq
  g12 := eq_neg_of_add_eq_zero_left (doubledSkewEnd_anticomm
    (compactOctonionLeftMul_imag_anticomm (by decide : (0 : Fin 7) ≠ 1)))
  g13 := eq_neg_of_add_eq_zero_left (doubledSkewEnd_anticomm
    (compactOctonionLeftMul_imag_anticomm (by decide : (0 : Fin 7) ≠ 2)))
  g14 := eq_neg_of_add_eq_zero_left (doubledSkewEnd_anticomm
    (compactOctonionLeftMul_imag_anticomm (by decide : (0 : Fin 7) ≠ 3)))
  g15 := eq_neg_of_add_eq_zero_left (doubledSkewEnd_anticomm
    (compactOctonionLeftMul_imag_anticomm (by decide : (0 : Fin 7) ≠ 4)))
  g16 := eq_neg_of_add_eq_zero_left (doubledSkewEnd_anticomm
    (compactOctonionLeftMul_imag_anticomm (by decide : (0 : Fin 7) ≠ 5)))
  g17 := eq_neg_of_add_eq_zero_left (doubledSkewEnd_anticomm
    (compactOctonionLeftMul_imag_anticomm (by decide : (0 : Fin 7) ≠ 6)))
  g18 := eq_neg_of_add_eq_zero_left (doubledSkewEnd_anticomm_swap _)
  g23 := eq_neg_of_add_eq_zero_left (doubledSkewEnd_anticomm
    (compactOctonionLeftMul_imag_anticomm (by decide : (1 : Fin 7) ≠ 2)))
  g24 := eq_neg_of_add_eq_zero_left (doubledSkewEnd_anticomm
    (compactOctonionLeftMul_imag_anticomm (by decide : (1 : Fin 7) ≠ 3)))
  g25 := eq_neg_of_add_eq_zero_left (doubledSkewEnd_anticomm
    (compactOctonionLeftMul_imag_anticomm (by decide : (1 : Fin 7) ≠ 4)))
  g26 := eq_neg_of_add_eq_zero_left (doubledSkewEnd_anticomm
    (compactOctonionLeftMul_imag_anticomm (by decide : (1 : Fin 7) ≠ 5)))
  g27 := eq_neg_of_add_eq_zero_left (doubledSkewEnd_anticomm
    (compactOctonionLeftMul_imag_anticomm (by decide : (1 : Fin 7) ≠ 6)))
  g28 := eq_neg_of_add_eq_zero_left (doubledSkewEnd_anticomm_swap _)
  g34 := eq_neg_of_add_eq_zero_left (doubledSkewEnd_anticomm
    (compactOctonionLeftMul_imag_anticomm (by decide : (2 : Fin 7) ≠ 3)))
  g35 := eq_neg_of_add_eq_zero_left (doubledSkewEnd_anticomm
    (compactOctonionLeftMul_imag_anticomm (by decide : (2 : Fin 7) ≠ 4)))
  g36 := eq_neg_of_add_eq_zero_left (doubledSkewEnd_anticomm
    (compactOctonionLeftMul_imag_anticomm (by decide : (2 : Fin 7) ≠ 5)))
  g37 := eq_neg_of_add_eq_zero_left (doubledSkewEnd_anticomm
    (compactOctonionLeftMul_imag_anticomm (by decide : (2 : Fin 7) ≠ 6)))
  g38 := eq_neg_of_add_eq_zero_left (doubledSkewEnd_anticomm_swap _)
  g45 := eq_neg_of_add_eq_zero_left (doubledSkewEnd_anticomm
    (compactOctonionLeftMul_imag_anticomm (by decide : (3 : Fin 7) ≠ 4)))
  g46 := eq_neg_of_add_eq_zero_left (doubledSkewEnd_anticomm
    (compactOctonionLeftMul_imag_anticomm (by decide : (3 : Fin 7) ≠ 5)))
  g47 := eq_neg_of_add_eq_zero_left (doubledSkewEnd_anticomm
    (compactOctonionLeftMul_imag_anticomm (by decide : (3 : Fin 7) ≠ 6)))
  g48 := eq_neg_of_add_eq_zero_left (doubledSkewEnd_anticomm_swap _)
  g56 := eq_neg_of_add_eq_zero_left (doubledSkewEnd_anticomm
    (compactOctonionLeftMul_imag_anticomm (by decide : (4 : Fin 7) ≠ 5)))
  g57 := eq_neg_of_add_eq_zero_left (doubledSkewEnd_anticomm
    (compactOctonionLeftMul_imag_anticomm (by decide : (4 : Fin 7) ≠ 6)))
  g58 := eq_neg_of_add_eq_zero_left (doubledSkewEnd_anticomm_swap _)
  g67 := eq_neg_of_add_eq_zero_left (doubledSkewEnd_anticomm
    (compactOctonionLeftMul_imag_anticomm (by decide : (5 : Fin 7) ≠ 6)))
  g68 := eq_neg_of_add_eq_zero_left (doubledSkewEnd_anticomm_swap _)
  g78 := eq_neg_of_add_eq_zero_left (doubledSkewEnd_anticomm_swap _)

/-- `Spin(8)` triality & Majorana–Weyl chiral parity (`P₊, P₋`) on `CompactOctonion ℝ × CompactOctonion ℝ`,
instantiating `CliffordCl8SpinorTriality.master_spin8_triality_chiral_parity`. -/
theorem compactOctonion_spin8_triality :
    let g := compactOctonionClifford8Generators
    (Gamma g * Gamma g = 1) ∧
    (Gamma g * g.g1 + g.g1 * Gamma g = 0) ∧
    (PPlus g + PMinus g = 1) ∧
    (PPlus g * PPlus g = PPlus g) ∧
    (PPlus g * PMinus g = 0) ∧
    (PPlus g * g.g1 = g.g1 * PMinus g) ∧
    Module.finrank ℝ (CompactOctonion ℝ) = 8 ∧
    Module.finrank ℝ (CompactOctonion ℝ × CompactOctonion ℝ) = 16 ∧
    Module.finrank ℝ (ClPQ 7 0) = 128 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, CompactOctonion.finrank_compactOctonion, ?_, ?_⟩
  · exact (master_spin8_triality_chiral_parity compactOctonionClifford8Generators).1
  · exact (master_spin8_triality_chiral_parity compactOctonionClifford8Generators).2.1
  · exact (master_spin8_triality_chiral_parity compactOctonionClifford8Generators).2.2.1
  · exact (master_spin8_triality_chiral_parity compactOctonionClifford8Generators).2.2.2.1
  · exact (master_spin8_triality_chiral_parity compactOctonionClifford8Generators).2.2.2.2.1
  · exact (master_spin8_triality_chiral_parity compactOctonionClifford8Generators).2.2.2.2.2
  · have : Module.Finite ℝ (CompactOctonion ℝ) :=
      Module.Finite.of_basis CompactOctonion.compactOctonionBasis
    rw [Module.finrank_prod, CompactOctonion.finrank_compactOctonion]
  · rw [(clPQ_finrank 7 0).2]; norm_num

/-! ## Section 4: Non-Associative `𝕆'` (`ZornVectorMatrix ℝ`) & `Cl(4, 4) ⊂ Cl(5, 5)` 8D Spinor Action -/

/-- Explicit non-associativity witness in `ZornVectorMatrix ℝ`. -/
theorem zornVectorMatrix_nonassociative_witness :
    ∃ x y z : ZornVectorMatrix ℝ,
      ZornVectorMatrix.mul (ZornVectorMatrix.mul x y) z ≠
        ZornVectorMatrix.mul x (ZornVectorMatrix.mul y z) := by
  refine ⟨ZornVectorMatrix.U 0, ZornVectorMatrix.U 1, ZornVectorMatrix.U 2, ?_⟩
  intro h
  have ha := congrArg ZornVectorMatrix.a h
  simp [ZornVectorMatrix.U, ZornVectorMatrix.mul, ZornVec3.dot, ZornVec3.cross,
    ZornVec3.basis] at ha

/-- `ZornVectorMatrix ℝ` cannot embed multiplicatively and injectively into `Cl55`. -/
theorem no_associative_embedding_zornVectorMatrix_cl55
    (f : ZornVectorMatrix ℝ → Cl55)
    (hmul : ∀ x y : ZornVectorMatrix ℝ, f (ZornVectorMatrix.mul x y) = f x * f y) :
    ¬ Function.Injective f := by
  intro hinj
  let _ : Mul (ZornVectorMatrix ℝ) := ⟨ZornVectorMatrix.mul⟩
  exact no_faithful_mul_rep_to_associative_of_nonassoc (A := Cl55)
    zornVectorMatrix_nonassociative_witness ⟨f, hmul, hinj⟩

/-- Isometry `V55 ≃ₗ[ℝ] SplitTower.SplitSpace 5` identifying `Q55` with `CliffordTower.Qsplit 5`. -/
private def q55ToQsplit5Iso : Q55.IsometryEquiv (InfoGeometry.CliffordTower.Qsplit 5) where
  toFun v :=
    ((v.1 0, v.2 0), ((v.1 1, v.2 1), ((v.1 2, v.2 2),
      ((v.1 3, v.2 3), ((v.1 4, v.2 4), Fin.elim0)))))
  invFun w :=
    (![w.1.1, w.2.1.1, w.2.2.1.1, w.2.2.2.1.1, w.2.2.2.2.1.1],
     ![w.1.2, w.2.1.2, w.2.2.1.2, w.2.2.2.1.2, w.2.2.2.2.1.2])
  left_inv v := by
    ext i <;> fin_cases i <;> rfl
  right_inv w := by
    rcases w with ⟨⟨_, _⟩, ⟨⟨_, _⟩, ⟨⟨_, _⟩, ⟨⟨_, _⟩, ⟨⟨_, _⟩, z⟩⟩⟩⟩⟩
    simp [Subsingleton.elim z Fin.elim0]
  map_add' _ _ := Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Subsingleton.elim _ _)))))
  map_smul' _ _ := Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Subsingleton.elim _ _)))))
  map_app' v := by
    rw [Q55_apply, Fin.sum_univ_five, Fin.sum_univ_five]
    repeat rw [InfoGeometry.CliffordTower.Qsplit_succ_apply]
    rw [InfoGeometry.CliffordTower.Qsplit_zero_apply]
    simp only [InfoGeometry.CliffordTower.Q11_apply]
    ring

/-- Algebra isomorphism `Cl55 ≃ₐ[ℝ] Matrix (Fin 32) (Fin 32) ℝ` bridging `Clifford55`
to `Cl44Cl11Periodicity.cl55MatrixEquiv`. -/
def cl55EquivMat32_bridge : Cl55 ≃ₐ[ℝ] Matrix (Fin 32) (Fin 32) ℝ :=
  (CliffordAlgebra.equivOfIsometry q55ToQsplit5Iso).trans cl55MatrixEquiv

/-- `ZornMatrix ℝ` cannot embed multiplicatively and injectively into `Cl55`, proved by
transporting `OctonionMatrixObstruction.no_injective_matrix_representation_of_zornMatrix`
along `cl55EquivMat32_bridge`. -/
theorem no_associative_embedding_splitOctonion_cl55 :
    ¬ ∃ φ : ZornMatrix ℝ → Cl55,
        Function.Injective φ ∧
        (∀ x y : ZornMatrix ℝ, φ (x * y) = φ x * φ y) := by
  rintro ⟨φ, hinj, hmul⟩
  exact no_injective_matrix_representation_of_zornMatrix (n := Fin 32) (α := ℝ)
    ⟨fun x => cl55EquivMat32_bridge (φ x),
     cl55EquivMat32_bridge.injective.comp hinj,
     fun x y => by dsimp only; rw [hmul, _root_.map_mul]⟩

/-- Isometry `(Fin 8 → ℝ) ≃ₗ[ℝ] SplitSpace 4` identifying `splitQ44` with `Qsplit 4`. -/
private def splitQ44ToQsplit4Iso :
    InfoGeometry.Clifford.splitQ44.IsometryEquiv (InfoGeometry.CliffordTower.Qsplit 4) where
  toFun v := ((v 0, v 4), ((v 1, v 5), ((v 2, v 6), ((v 3, v 7), Fin.elim0))))
  invFun w :=
    ![w.1.1, w.2.1.1, w.2.2.1.1, w.2.2.2.1.1,
      w.1.2, w.2.1.2, w.2.2.1.2, w.2.2.2.1.2]
  left_inv v := by
    ext i; fin_cases i <;> rfl
  right_inv w := by
    rcases w with ⟨⟨_, _⟩, ⟨⟨_, _⟩, ⟨⟨_, _⟩, ⟨⟨_, _⟩, z⟩⟩⟩⟩
    simp [Subsingleton.elim z Fin.elim0]
  map_add' _ _ := Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Subsingleton.elim _ _))))
  map_smul' _ _ := Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Subsingleton.elim _ _))))
  map_app' v := by
    rw [InfoGeometry.Clifford.splitQ44_apply]
    repeat rw [InfoGeometry.CliffordTower.Qsplit_succ_apply]
    rw [InfoGeometry.CliffordTower.Qsplit_zero_apply]
    simp only [InfoGeometry.CliffordTower.Q11_apply]
    ring

/-- The 6 split-octonion left multiplication generators `zornLeftActMatrix` satisfy the
`Cl(3, 3)` relations and therefore induce `ClPQ 3 3 →ₐ[ℝ] Matrix (Fin 8) (Fin 8) ℝ` on the
8-dimensional split-octonion spinor space. -/
def splitOctonionCl33SpinorHom : ClPQ 3 3 →ₐ[ℝ] Matrix (Fin 8) (Fin 8) ℝ :=
  cliffordPQLift
    (fun i => zornLeftActMatrix (embedVec (zornMajoranaVec (modeEvenIdx i))))
    (fun j => zornLeftActMatrix (embedVec (zornMajoranaVec (modeOddIdx j))))
    (fun i => by
      have h := zornLeftActMatrix_majorana_sq (modeEvenIdx i)
      rw [pow_two] at h
      rw [h]
      fin_cases i <;> simp [modeEvenIdx, majoranaSignatureR, majoranaSignatureZ])
    (fun j => by
      have h := zornLeftActMatrix_majorana_sq (modeOddIdx j)
      rw [pow_two] at h
      rw [h]
      fin_cases j <;> simp [modeOddIdx, majoranaSignatureR, majoranaSignatureZ])
    (fun i₁ i₂ h => by
      refine zornLeftActMatrix_majorana_anticomm (fun heq => h ?_)
      apply Fin.ext
      have hv := congrArg Fin.val heq
      simp [modeEvenIdx] at hv
      omega)
    (fun j₁ j₂ h => by
      refine zornLeftActMatrix_majorana_anticomm (fun heq => h ?_)
      apply Fin.ext
      have hv := congrArg Fin.val heq
      simp [modeOddIdx] at hv
      omega)
    (fun i j => by
      refine zornLeftActMatrix_majorana_anticomm (fun heq => ?_)
      have hv := congrArg Fin.val heq
      simp [modeEvenIdx, modeOddIdx] at hv
      omega)

private def toDiag8 :
    Matrix (Fin 8) (Fin 8) ℝ →ₐ[ℝ] Matrix (Fin 8) (Fin 8) ℝ × Matrix (Fin 8) (Fin 8) ℝ where
  toFun A := (A, A)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

@[simp] private theorem toDiag8_apply (A : Matrix (Fin 8) (Fin 8) ℝ) :
    toDiag8 A = (A, A) := rfl

/-- Embedding of `M₈(ℝ)` into the chiral even commutant `gamma44CommutantSubalgebra` of
`Cl(4, 4)` (`A ↦ (A, A)`) and onward into `Cl55` via `cl44TensorCl11EquivCl55`. -/
def mat8ToCl55ViaCl44 : Matrix (Fin 8) (Fin 8) ℝ →ₐ[ℝ] Cl55 :=
  let toComm : Matrix (Fin 8) (Fin 8) ℝ →ₐ[ℝ] gamma44CommutantSubalgebra :=
    gamma44CommutantEquivProdMat8.symm.toAlgHom.comp toDiag8
  let toCl44 : gamma44CommutantSubalgebra →ₐ[ℝ]
      CliffordAlgebra (InfoGeometry.CliffordTower.Qsplit 4) :=
    (CliffordAlgebra.equivOfIsometry splitQ44ToQsplit4Iso).toAlgHom.comp
      (cl44AlgEquivMat16.symm.toAlgHom.comp (Subalgebra.val gamma44CommutantSubalgebra))
  let toCl55Split : CliffordAlgebra (InfoGeometry.CliffordTower.Qsplit 4) →ₐ[ℝ]
      InfoGeometry.CliffordTower.Clsplit 5 :=
    cl44TensorCl11EquivCl55.toAlgHom.comp
      (GradedTensorProduct.includeLeft
        (CliffordAlgebra.evenOdd (InfoGeometry.CliffordTower.Qsplit 4))
        (CliffordAlgebra.evenOdd (InfoGeometry.CliffordTower.Qsplit 1)))
  (CliffordAlgebra.equivOfIsometry q55ToQsplit5Iso).symm.toAlgHom.comp
    (toCl55Split.comp (toCl44.comp toComm))

theorem mat8ToCl55ViaCl44_injective : Function.Injective mat8ToCl55ViaCl44 := by
  intro A B hAB
  dsimp [mat8ToCl55ViaCl44] at hAB
  have h1 := (CliffordAlgebra.equivOfIsometry q55ToQsplit5Iso).symm.injective hAB
  have h2 := cl44TensorCl11EquivCl55.injective h1
  let φ : InfoGeometry.CliffordTower.Clsplit 1 →ₗ[ℝ] ℝ :=
    ((1 / 2 : ℝ) • Matrix.traceLinearMap (Fin 2) ℝ ℝ).comp
      (InfoGeometry.Clifford.Cl11SplitTowerMatrixEquiv.splitTowerEquivMatrix 1).toLinearMap
  have hφ1 : φ 1 = 1 := by
    dsimp [φ]
    rw [_root_.map_one]
    change (1 / 2 : ℝ) * Matrix.trace (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1
    rw [Matrix.trace_one, Fintype.card_fin]
    norm_num
  have h3 : (CliffordAlgebra.equivOfIsometry splitQ44ToQsplit4Iso)
      (cl44AlgEquivMat16.symm (gamma44CommutantEquivProdMat8.symm (A, A)).1) =
      (CliffordAlgebra.equivOfIsometry splitQ44ToQsplit4Iso)
      (cl44AlgEquivMat16.symm (gamma44CommutantEquivProdMat8.symm (B, B)).1) := by
    have hincl := congrArg
      (GradedTensorProduct.of ℝ
        (CliffordAlgebra.evenOdd (InfoGeometry.CliffordTower.Qsplit 4))
        (CliffordAlgebra.evenOdd (InfoGeometry.CliffordTower.Qsplit 1))).symm h2
    have hproj := congrArg
      ((TensorProduct.rid ℝ (CliffordAlgebra (InfoGeometry.CliffordTower.Qsplit 4))).toLinearMap.comp
        (LinearMap.lTensor (CliffordAlgebra (InfoGeometry.CliffordTower.Qsplit 4)) φ)) hincl
    simpa [toDiag8_apply, GradedTensorProduct.includeLeft_apply,
      GradedTensorProduct.tmul, hφ1] using hproj
  have h4 := (CliffordAlgebra.equivOfIsometry splitQ44ToQsplit4Iso).injective h3
  have h5 := Subtype.val_injective (cl44AlgEquivMat16.symm.injective h4)
  have h6 := gamma44CommutantEquivProdMat8.symm.injective h5
  exact congrArg Prod.fst h6

/-- Split-octonion `Cl(3, 3)` spinor action composed into `Cl55` via `Cl(4, 4) ⊂ Cl(5, 5)`. -/
def splitOctonionCl33InCl55Hom : ClPQ 3 3 →ₐ[ℝ] Cl55 :=
  mat8ToCl55ViaCl44.comp splitOctonionCl33SpinorHom

/-- Combined theorem: `𝕆'` (`ZornVectorMatrix ℝ` / `ZornMatrix ℝ`) does not embed
associatively in `Cl(5, 5)`, while its left-multiplication operators realize `Cl(3, 3)` on
the 8-dimensional spinor space `M₈(ℝ)`, sitting inside the chiral even subalgebra
`gamma44CommutantSubalgebra ≃ₐ[ℝ] M₈(ℝ) × M₈(ℝ)` of `Cl(4, 4) ⊂ Cl(5, 5)`. -/
theorem splitOctonion_acts_on_cl44_8dim_spinor_in_cl55 :
    (¬ ∃ φ : ZornMatrix ℝ → Cl55,
      Function.Injective φ ∧ (∀ x y : ZornMatrix ℝ, φ (x * y) = φ x * φ y)) ∧
    Function.Injective mat8ToCl55ViaCl44 ∧
    Module.finrank ℝ gamma44CommutantSubalgebra = 128 ∧
    Module.finrank ℝ (Matrix (Fin 8) (Fin 8) ℝ) = 64 ∧
    (∀ a b : Fin 6,
      zornLeftActMatrix (embedVec (zornMajoranaVec a)) *
          zornLeftActMatrix (embedVec (zornMajoranaVec b)) +
        zornLeftActMatrix (embedVec (zornMajoranaVec b)) *
          zornLeftActMatrix (embedVec (zornMajoranaVec a)) =
        (if a = b then 2 * majoranaSignatureR a else 0) •
          (1 : Matrix (Fin 8) (Fin 8) ℝ)) :=
  ⟨no_associative_embedding_splitOctonion_cl55,
   mat8ToCl55ViaCl44_injective,
   gamma44_commutant_finrank,
   by rw [Module.finrank_matrix, Fintype.card_fin]; norm_num,
   zornLeftActMatrix_majorana_clifford33⟩

/-! ## Section 5: Closed Non-Commutativity Witnesses -/

/-- Closed non-commutativity witness in `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem mat2_splitQuat_noncommutative :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A := by
  refine ⟨SplitQuaternionMatrices.sqI, SplitQuaternionMatrices.sqJ, ?_⟩
  intro h
  rw [SplitQuaternionMatrices.sqI_mul_sqJ, SplitQuaternionMatrices.sqJ_mul_sqI] at h
  have h00 := congrFun (congrFun h 0) 0
  norm_num [SplitQuaternionMatrices.sqK] at h00

/-- Closed non-commutativity witness in `Matrix (Fin 4) (Fin 4) ℝ`. -/
theorem mat4_splitQuat_noncommutative :
    ∃ A B : Matrix (Fin 4) (Fin 4) ℝ, A * B ≠ B * A := by
  refine ⟨splitQuatToMat4 SplitQuaternionMatrices.sqI,
    splitQuatToMat4 SplitQuaternionMatrices.sqJ, ?_⟩
  intro h
  rw [← _root_.map_mul, ← _root_.map_mul] at h
  have h00 := congrFun (congrFun h (pair4Equiv (0, 0))) (pair4Equiv (0, 0))
  simp [splitQuatToMat4, SplitQuaternionMatrices.sqI_mul_sqJ,
    SplitQuaternionMatrices.sqJ_mul_sqI, SplitQuaternionMatrices.sqK] at h00
  norm_num at h00

/-- Closed non-commutativity witness in `Matrix (Fin 8) (Fin 8) ℝ`. -/
theorem mat8_zorn_noncommutative :
    ∃ A B : Matrix (Fin 8) (Fin 8) ℝ, A * B ≠ B * A := by
  refine ⟨zornLeftActMatrix (embedVec (zornMajoranaVec 0)),
    zornLeftActMatrix (embedVec (zornMajoranaVec 1)), ?_⟩
  intro h
  have ha := zornLeftActMatrix_majorana_anticomm (by decide : (0 : Fin 6) ≠ 1)
  rw [h, ← two_smul ℝ] at ha
  have hz : zornLeftActMatrix (embedVec (zornMajoranaVec 1)) *
      zornLeftActMatrix (embedVec (zornMajoranaVec 0)) = 0 :=
    (smul_eq_zero.mp ha).resolve_left (by norm_num)
  have hsq := congrArg (fun x =>
      zornLeftActMatrix (embedVec (zornMajoranaVec 1)) * x *
        zornLeftActMatrix (embedVec (zornMajoranaVec 0))) hz
  have h1sq : zornLeftActMatrix (embedVec (zornMajoranaVec 1)) *
      zornLeftActMatrix (embedVec (zornMajoranaVec 1)) = -1 := by
    have s1 := zornLeftActMatrix_majorana_sq 1
    rw [pow_two] at s1
    simpa [majoranaSignatureR, majoranaSignatureZ] using s1
  have h0sq : zornLeftActMatrix (embedVec (zornMajoranaVec 0)) *
      zornLeftActMatrix (embedVec (zornMajoranaVec 0)) = 1 := by
    have s0 := zornLeftActMatrix_majorana_sq 0
    rw [pow_two] at s0
    simpa [majoranaSignatureR, majoranaSignatureZ] using s0
  rw [Matrix.mul_zero, Matrix.zero_mul,
    show zornLeftActMatrix (embedVec (zornMajoranaVec 1)) *
        (zornLeftActMatrix (embedVec (zornMajoranaVec 1)) *
          zornLeftActMatrix (embedVec (zornMajoranaVec 0))) *
        zornLeftActMatrix (embedVec (zornMajoranaVec 0)) =
      (zornLeftActMatrix (embedVec (zornMajoranaVec 1)) *
        zornLeftActMatrix (embedVec (zornMajoranaVec 1))) *
      (zornLeftActMatrix (embedVec (zornMajoranaVec 0)) *
        zornLeftActMatrix (embedVec (zornMajoranaVec 0))) by noncomm_ring,
    h1sq, h0sq, Matrix.neg_mul, Matrix.one_mul, neg_eq_zero] at hsq
  have h00 := congrFun (congrFun hsq 0) 0
  norm_num at h00

/-- Closed non-commutativity witness in `Cl55`. -/
theorem cl55_noncommutative :
    ι55 (e_pos 0) * ι55 (f_neg 0) ≠ ι55 (f_neg 0) * ι55 (e_pos 0) := by
  intro h
  have ha := orthogonal_anticomm 0 0
  rw [h, ← two_smul ℝ] at ha
  have hz : ι55 (f_neg 0) * ι55 (e_pos 0) = 0 :=
    (smul_eq_zero.mp ha).resolve_left (by norm_num)
  have hsq := congrArg (fun x => ι55 (f_neg 0) * x * ι55 (e_pos 0)) hz
  rw [mul_zero, zero_mul,
    show ι55 (f_neg 0) * (ι55 (f_neg 0) * ι55 (e_pos 0)) * ι55 (e_pos 0) =
      (ι55 (f_neg 0) * ι55 (f_neg 0)) * (ι55 (e_pos 0) * ι55 (e_pos 0)) by noncomm_ring,
    f_neg_mul_self, e_pos_mul_self, neg_mul, one_mul, neg_eq_zero] at hsq
  have hmat := congrArg cl55EquivMat32_bridge hsq
  rw [_root_.map_one, map_zero] at hmat
  have h00 := congrFun (congrFun hmat 0) 0
  norm_num at h00

/-- Closed non-commutativity witness in `Matrix (Fin 32) (Fin 32) ℝ`. -/
theorem mat32_cl55_noncommutative :
    ∃ A B : Matrix (Fin 32) (Fin 32) ℝ, A * B ≠ B * A := by
  refine ⟨cl55EquivMat32_bridge (ι55 (e_pos 0)),
    cl55EquivMat32_bridge (ι55 (f_neg 0)), ?_⟩
  intro h
  rw [← _root_.map_mul cl55EquivMat32_bridge, ← _root_.map_mul cl55EquivMat32_bridge] at h
  exact cl55_noncommutative (cl55EquivMat32_bridge.injective h)

/-- Closed non-commutativity witness in `KreinMat4N (N + 1)` (`Quaternion ℝ` & `M₂(ℝ)`). -/
theorem cayleyDicksonKrein_noncommutative (N : ℕ) :
    (embedSplitQuaternionInKrein4N N SplitQuaternionMatrices.sqI *
      embedSplitQuaternionInKrein4N N SplitQuaternionMatrices.sqJ ≠
      embedSplitQuaternionInKrein4N N SplitQuaternionMatrices.sqJ *
      embedSplitQuaternionInKrein4N N SplitQuaternionMatrices.sqI) ∧
    ((⟨0, 1, 0, 0⟩ : Quaternion ℝ) * ⟨0, 0, 1, 0⟩ ≠
      (⟨0, 0, 1, 0⟩ : Quaternion ℝ) * ⟨0, 1, 0, 0⟩) := by
  refine ⟨?_, ?_⟩
  · intro h
    rw [← _root_.map_mul, ← _root_.map_mul] at h
    have hinj := embedSplitQuaternionInKrein4N_injective N h
    rw [SplitQuaternionMatrices.sqI_mul_sqJ, SplitQuaternionMatrices.sqJ_mul_sqI] at hinj
    have h00 := congrFun (congrFun hinj 0) 0
    norm_num [SplitQuaternionMatrices.sqK] at h00
  · intro h
    have hk := congrArg QuaternionAlgebra.imK h
    simp at hk
    norm_num at hk

end InfoGeometry.Krein.CayleyDicksonKreinEmbeddings
