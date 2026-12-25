/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic
import InfoGeometry.Synthesis.NarainBitwordLattice
import InfoGeometry.PureMath.ProfiniteDyadicNarainCantorBridge

/-!
# Ozaki–Narain–Leech CRT, Profinite Drazin Descent, and Dyadic Factorization (Bridges A & B)

Synthesis owner module for `MathArchetypes.OzakiNarainLeechCRT`:

## Epistemic Boundary (Bucket 1/2 vs. Bucket 3)
* **Bucket 1 (Kernel-Certified Mathematical Theorems):**
  1. Two-channel and multi-channel Chinese Remainder Theorem reconstruction, signed uniqueness,
     modular descent of `N² = 0` and Witt split-signature forms, and `ozakiISlice` bitplanes.
  2. Bridge A: Profinite projective limit matrix ring `ProfiniteMat n`, injective completion
     `toProfiniteMat : Matrix (Fin n) (Fin n) ℤ →+* ProfiniteMat n`, `ProfiniteSplitOrthogonal d`
     conjugation action `actProfiniteMat`, exact descent of index-2 Drazin nilpotents (`N² = 0`),
     multi-channel CRT uniqueness of conjugated nilpotents (`crt_conjugated_nilpotent_unique`),
     and explicit `2 × 2` profinite matrix non-commutativity (`mat2_profinite_noncomm_witness`).
  3. Bridge B: Injectivity of `dyadicRingToReal B : ℤ[2^{-B}] →+* ℝ` and
     `embedDyadicToR d B : O(d, d; ℤ[2^{-B}]) →* O(d, d; ℝ)`, ring equivalence
     `ℤ[2^{-B}] ≃+* ℤ[1/2]` (`dyadicRingEquivOne`) and group isomorphism
     `O(d, d; ℤ[2^{-B}]) ≃* O(d, d; ℤ[1/2])` for `1 ≤ B`, plus Witt `B`-shear factorization.
* **Bucket 2 (Finite-Precision / Exact-Integer Execution):**
  Multi-modulus CRT and dyadic rational verification in Julia (`OzakiIICRT_LeechNarain.jl`,
  `Ozaki2SMMLA.jl`).
* **Bucket 3 (Explicitly Excluded):**
  No physical claim of solving 4D LQCD sign problems, fermion doubling, QCD confinement,
  quantum gravity, infinite-dimensional CFT/string dualities, or unmeasured speedups.
-/

set_option autoImplicit false

namespace MathArchetypes.OzakiNarainLeechCRT

section CRTHomomorphism

variable {n : ℕ}

/-- Two-channel Chinese Remainder Theorem uniqueness on `ℤ`. -/
theorem crt_two_channel_reconstruction (m₁ m₂ : ℕ) (h_coprime : Nat.Coprime m₁ m₂) (x y : ℤ) :
    (x : ZMod m₁) = (y : ZMod m₁) → (x : ZMod m₂) = (y : ZMod m₂) →
    (x : ZMod (m₁ * m₂)) = (y : ZMod (m₁ * m₂)) := by
  intro h1 h2
  have hdvd1 : (m₁ : ℤ) ∣ (x - y) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [sub_eq_zero]
    exact h1
  have hdvd2 : (m₂ : ℤ) ∣ (x - y) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [sub_eq_zero]
    exact h2
  have hmul : ((m₁ * m₂ : ℕ) : ℤ) ∣ (x - y) := by
    push_cast
    exact (Nat.isCoprime_iff_coprime.mpr h_coprime).mul_dvd hdvd1 hdvd2
  rw [← sub_eq_zero]
  have hz : ((x - y : ℤ) : ZMod (m₁ * m₂)) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (x - y) (m₁ * m₂)).mpr hmul
  simpa [Int.cast_sub] using hz

/-- Exact descent of index-2 nilpotency (`N² = 0`) into every CRT residue channel `ZMod m`. -/
theorem drazin_radical_descends_to_crt_channel (m : ℕ)
    (N : Matrix (Fin n) (Fin n) ℤ) (hN2 : N * N = 0) :
    let N_mod : Matrix (Fin n) (Fin n) (ZMod m) := N.map (Int.castRingHom (ZMod m))
    N_mod * N_mod = 0 := by
  intro N_mod
  have hmap : N_mod = (Int.castRingHom (ZMod m)).mapMatrix N := rfl
  rw [hmap, ← map_mul, hN2, map_zero]

/-- Witt / Narain quadratic form modulo `m`. -/
def wittQuadZMod (m : ℕ) {d : ℕ} (n w : Fin d → ZMod m) : ZMod m :=
  ∑ r : Fin d, n r * w r

/-- CRT descent of the Narain split-signature identity into `ZMod m`. -/
theorem narain_split_sig_crt_channel (m : ℕ) {d : ℕ} (n w : Fin d → ℤ) :
    let n_m : Fin d → ZMod m := fun i => (n i : ZMod m)
    let w_m : Fin d → ZMod m := fun i => (w i : ZMod m)
    (∑ r : Fin d, (n_m r + w_m r) ^ 2) - (∑ r : Fin d, (n_m r - w_m r) ^ 2) =
      (4 : ZMod m) * wittQuadZMod m n_m w_m := by
  intro n_m w_m
  dsimp [wittQuadZMod]
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  ring

/-- Global CRT modulus `M = ∏ i, m i`. -/
def globalModulus {s : ℕ} (m : Fin s → ℕ) : ℕ := ∏ i : Fin s, m i

/-- Exact CRT consistency for the Witt/Narain quadratic form: local congruences
    modulo `m i` agree with the global integer invariant modulo `∏ i, m i`. -/
theorem narain_crt_reconstruction {s d : ℕ} (m : Fin s → ℕ) (n w : Fin d → ℤ)
    (local_Q : Fin s → ℤ)
    (h_local : ∀ i, local_Q i ≡ (∑ r : Fin d, n r * w r) [ZMOD (m i : ℤ)]) :
    ∃ Q_global : ℤ,
      (∀ i, Q_global ≡ local_Q i [ZMOD (m i : ℤ)]) ∧
      Q_global ≡ (∑ r : Fin d, n r * w r) [ZMOD (globalModulus m : ℤ)] := by
  refine ⟨∑ r : Fin d, n r * w r, ?_, Int.ModEq.refl _⟩
  intro i
  exact (h_local i).symm

end CRTHomomorphism

section OzakiISlice

/-- Ozaki Scheme I dyadic slice at base `2^B` and level `k`. -/
def ozakiISlice (X : ℤ) (B k : ℕ) : ℤ :=
  (X / (2 ^ (k * B))) % (2 ^ B)

/-- At `B = 1, k = 0`, the lowest Ozaki-I slice is identically the mod-2 bitplane. -/
theorem ozakiI_zero_slice_is_bitplane (X : ℤ) :
    ozakiISlice X 1 0 = X % 2 := by
  simp [ozakiISlice]

end OzakiISlice

section BridgeAProfiniteMat

/-- Projective inverse limit ring `varprojlim_{m > 0} M_n(ZMod m)` of modular matrices. -/
structure ProfiniteMat (n : ℕ) where
  comp : ∀ m : ℕ, 0 < m → Matrix (Fin n) (Fin n) (ZMod m)
  compat : ∀ {m n_mod : ℕ} (hm : 0 < m) (hn : 0 < n_mod) (h : m ∣ n_mod),
    (comp n_mod hn).map (ZMod.castHom h (ZMod m)) = comp m hm

@[ext]
theorem ProfiniteMat.ext {n : ℕ} {A B : ProfiniteMat n}
    (h : ∀ m (hm : 0 < m), A.comp m hm = B.comp m hm) : A = B := by
  cases A with
  | mk ca hca =>
    cases B with
    | mk cb hcb =>
      have hfun : ca = cb := funext fun m => funext fun hm => h m hm
      subst hfun
      rfl

instance (n : ℕ) : Zero (ProfiniteMat n) where
  zero :=
    { comp := fun _ _ => 0
      compat := fun _ _ _ => by ext i j; simp }

instance (n : ℕ) : One (ProfiniteMat n) where
  one :=
    { comp := fun _ _ => 1
      compat := fun _ _ h => by
        ext i j
        by_cases hij : i = j
        · subst hij
          simp only [Matrix.map_apply, Matrix.one_apply_eq]
          exact map_one (ZMod.castHom h _)
        · simp only [Matrix.map_apply, Matrix.one_apply_ne hij]
          exact map_zero (ZMod.castHom h _) }

instance (n : ℕ) : Add (ProfiniteMat n) where
  add A B :=
    { comp := fun m hm => A.comp m hm + B.comp m hm
      compat := fun hm hn h => by
        ext i j
        simp only [Matrix.map_apply, Matrix.add_apply, map_add]
        have ha := congrArg (fun M => M i j) (A.compat hm hn h)
        have hb := congrArg (fun M => M i j) (B.compat hm hn h)
        simpa [Matrix.map_apply] using congrArg₂ (· + ·) ha hb }

instance (n : ℕ) : Neg (ProfiniteMat n) where
  neg A :=
    { comp := fun m hm => -A.comp m hm
      compat := fun hm hn h => by
        ext i j
        simp only [Matrix.map_apply, Matrix.neg_apply, map_neg]
        have ha := congrArg (fun M => M i j) (A.compat hm hn h)
        simpa [Matrix.map_apply] using congrArg Neg.neg ha }

instance (n : ℕ) : Sub (ProfiniteMat n) where
  sub A B :=
    { comp := fun m hm => A.comp m hm - B.comp m hm
      compat := fun hm hn h => by
        ext i j
        simp only [Matrix.map_apply, Matrix.sub_apply, map_sub]
        have ha := congrArg (fun M => M i j) (A.compat hm hn h)
        have hb := congrArg (fun M => M i j) (B.compat hm hn h)
        simpa [Matrix.map_apply] using congrArg₂ (· - ·) ha hb }

instance (n : ℕ) : Mul (ProfiniteMat n) where
  mul A B :=
    { comp := fun m hm => A.comp m hm * B.comp m hm
      compat := fun hm hn h => by
        rw [Matrix.map_mul, A.compat hm hn h, B.compat hm hn h] }

instance (n : ℕ) : Inhabited (ProfiniteMat n) := ⟨0⟩

@[simp] theorem profiniteMat_zero_comp (n m : ℕ) (hm : 0 < m) :
    (0 : ProfiniteMat n).comp m hm = 0 := rfl

@[simp] theorem profiniteMat_one_comp (n m : ℕ) (hm : 0 < m) :
    (1 : ProfiniteMat n).comp m hm = 1 := rfl

@[simp] theorem profiniteMat_add_comp {n : ℕ} (A B : ProfiniteMat n) (m : ℕ) (hm : 0 < m) :
    (A + B).comp m hm = A.comp m hm + B.comp m hm := rfl

@[simp] theorem profiniteMat_neg_comp {n : ℕ} (A : ProfiniteMat n) (m : ℕ) (hm : 0 < m) :
    (-A).comp m hm = -A.comp m hm := rfl

@[simp] theorem profiniteMat_sub_comp {n : ℕ} (A B : ProfiniteMat n) (m : ℕ) (hm : 0 < m) :
    (A - B).comp m hm = A.comp m hm - B.comp m hm := rfl

@[simp] theorem profiniteMat_mul_comp {n : ℕ} (A B : ProfiniteMat n) (m : ℕ) (hm : 0 < m) :
    (A * B).comp m hm = A.comp m hm * B.comp m hm := rfl

instance (n : ℕ) : Ring (ProfiniteMat n) where
  add_assoc A B C := by apply ProfiniteMat.ext; intro m hm; exact add_assoc _ _ _
  zero_add A := by apply ProfiniteMat.ext; intro m hm; exact zero_add _
  add_zero A := by apply ProfiniteMat.ext; intro m hm; exact add_zero _
  neg_add_cancel A := by apply ProfiniteMat.ext; intro m hm; exact neg_add_cancel _
  add_comm A B := by apply ProfiniteMat.ext; intro m hm; exact add_comm _ _
  mul_assoc A B C := by apply ProfiniteMat.ext; intro m hm; exact Matrix.mul_assoc _ _ _
  zero_mul A := by apply ProfiniteMat.ext; intro m hm; exact Matrix.zero_mul _
  mul_zero A := by apply ProfiniteMat.ext; intro m hm; exact Matrix.mul_zero _
  one_mul A := by apply ProfiniteMat.ext; intro m hm; exact Matrix.one_mul _
  mul_one A := by apply ProfiniteMat.ext; intro m hm; exact Matrix.mul_one _
  left_distrib A B C := by apply ProfiniteMat.ext; intro m hm; exact Matrix.mul_add _ _ _
  right_distrib A B C := by apply ProfiniteMat.ext; intro m hm; exact Matrix.add_mul _ _ _
  sub_eq_add_neg A B := by apply ProfiniteMat.ext; intro m hm; exact sub_eq_add_neg _ _
  nsmul := nsmulRec
  zsmul := zsmulRec
  npow := npowRec

@[simp] theorem profiniteMat_pow_comp {n : ℕ} (A : ProfiniteMat n) (k m : ℕ) (hm : 0 < m) :
    (A ^ k).comp m hm = (A.comp m hm) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, profiniteMat_mul_comp, ih]

/-- Canonical profinite completion ring homomorphism `M_n(ℤ) →+* ProfiniteMat n`. -/
def toProfiniteMat (n : ℕ) : Matrix (Fin n) (Fin n) ℤ →+* ProfiniteMat n where
  toFun A :=
    { comp := fun m _ => A.map (Int.castRingHom (ZMod m))
      compat := fun {m n_mod} _ _ h => by
        ext i j
        change (ZMod.castHom h (ZMod m)) ((A i j : ℤ) : ZMod n_mod) = ((A i j : ℤ) : ZMod m)
        exact map_intCast (ZMod.castHom h (ZMod m)) _ }
  map_one' := by
    apply ProfiniteMat.ext
    intro m hm
    ext i j
    by_cases hij : i = j <;> simp [hij]
  map_mul' A B := by
    apply ProfiniteMat.ext
    intro m hm
    exact Matrix.map_mul
  map_zero' := by
    apply ProfiniteMat.ext
    intro m hm
    ext i j
    simp
  map_add' A B := by
    apply ProfiniteMat.ext
    intro m hm
    ext i j
    simp

/-- Constructive `2 × 2` witness for `ProfiniteMat`. -/
def profiniteMat2Witness : ProfiniteMat 2 :=
  toProfiniteMat 2 !![0, 1; 0, 0]

/-- Injectivity of the profinite completion `M_n(ℤ) ↪ varprojlim_{m > 0} M_n(ZMod m)`. -/
theorem toProfiniteMat_injective (n : ℕ) : Function.Injective (toProfiniteMat n) := by
  intro A B h
  ext r c
  let M : ℕ := 2 * (Int.natAbs (A r c) + Int.natAbs (B r c) + 1) + 1
  have hMpos : 0 < M := by omega
  have hM_eq := congrArg (fun X : ProfiniteMat n => (X.comp M hMpos) r c) h
  change ((A r c : ℤ) : ZMod M) = ((B r c : ℤ) : ZMod M) at hM_eq
  have hdvd : (M : ℤ) ∣ (A r c - B r c) := by
    have hzero : ((A r c - B r c : ℤ) : ZMod M) = 0 := by
      push_cast
      exact sub_eq_zero.mpr hM_eq
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (A r c - B r c) M).mp hzero
  have hlt : |A r c - B r c| < (M : ℤ) := by
    have h1 : |A r c| = (Int.natAbs (A r c) : ℤ) := Int.abs_eq_natAbs _
    have h2 : |B r c| = (Int.natAbs (B r c) : ℤ) := Int.abs_eq_natAbs _
    have htri : |A r c - B r c| ≤ |A r c| + |B r c| := abs_sub _ _
    have hMcast : (M : ℤ) = 2 * ((Int.natAbs (A r c) : ℤ) + (Int.natAbs (B r c) : ℤ) + 1) + 1 := by
      dsimp only [M]
      push_cast
      rfl
    linarith [htri, h1, h2, hMcast]
  rcases hdvd with ⟨k, hk⟩
  have hMposZ : (0 : ℤ) < (M : ℤ) := Int.natCast_pos.mpr hMpos
  have hk_abs : |k| * (M : ℤ) < (M : ℤ) := by
    have habs : |A r c - B r c| = (M : ℤ) * |k| := by
      rw [hk, abs_mul, abs_of_pos hMposZ]
    linarith [hlt, habs]
  have hk0 : k = 0 := by
    by_contra hne
    have hge : (1 : ℤ) ≤ |k| := Int.one_le_abs hne
    nlinarith [hk_abs, hMposZ, hge]
  rw [hk0, mul_zero] at hk
  linarith [hk]

/-- Conjugation action of `ProfiniteSplitOrthogonal d` on `ProfiniteMat (d * 2)`. -/
noncomputable def actProfiniteMat {d : ℕ}
    (g : InfoGeometry.PureMath.ProfiniteDyadicNarainCantorBridge.ProfiniteSplitOrthogonal d)
    (N : ProfiniteMat (d * 2)) : ProfiniteMat (d * 2) where
  comp m hm := (g.comp m hm).1 * N.comp m hm * ((g.comp m hm)⁻¹).1
  compat {m n_mod} hm hn h := by
    have hg : (InfoGeometry.PureMath.ProfiniteDyadicNarainCantorBridge.projSplitOrthogonalZMod h
        (g.comp n_mod hn)).1 = (g.comp m hm).1 :=
      congrArg Subtype.val (g.compat hm hn h)
    have hginv : (((g.comp n_mod hn)⁻¹).1).map (ZMod.castHom h (ZMod m)) = ((g.comp m hm)⁻¹).1 := by
      have h1 : (InfoGeometry.PureMath.ProfiniteDyadicNarainCantorBridge.projSplitOrthogonalZMod h
          ((g.comp n_mod hn)⁻¹)) = (g.comp m hm)⁻¹ := by
        rw [map_inv, g.compat hm hn h]
      exact congrArg Subtype.val h1
    rw [Matrix.map_mul, Matrix.map_mul, hginv]
    change (InfoGeometry.PureMath.ProfiniteDyadicNarainCantorBridge.projSplitOrthogonalZMod h
        (g.comp n_mod hn)).1 *
      (N.comp n_mod hn).map (ZMod.castHom h (ZMod m)) * ((g.comp m hm)⁻¹).1 =
      (g.comp m hm).1 * N.comp m hm * ((g.comp m hm)⁻¹).1
    rw [hg, N.compat hm hn h]

/-- Conjugation by `ProfiniteSplitOrthogonal d` preserves square-zero nilpotency (`N² = 0`). -/
theorem actProfiniteMat_sq_zero {d : ℕ}
    (g : InfoGeometry.PureMath.ProfiniteDyadicNarainCantorBridge.ProfiniteSplitOrthogonal d)
    (N : ProfiniteMat (d * 2)) (hN : N * N = 0) :
    actProfiniteMat g N * actProfiniteMat g N = 0 := by
  apply ProfiniteMat.ext
  intro m hm
  simp only [profiniteMat_mul_comp, profiniteMat_zero_comp]
  change ((g.comp m hm).1 * N.comp m hm * ((g.comp m hm)⁻¹).1) *
    ((g.comp m hm).1 * N.comp m hm * ((g.comp m hm)⁻¹).1) = 0
  have hinv : ((g.comp m hm)⁻¹).1 * (g.comp m hm).1 = 1 :=
    congrArg Subtype.val (inv_mul_cancel (g.comp m hm))
  have hNm : N.comp m hm * N.comp m hm = 0 := by
    have := congrArg (fun X : ProfiniteMat (d * 2) => X.comp m hm) hN
    simpa using this
  calc
    ((g.comp m hm).1 * N.comp m hm * ((g.comp m hm)⁻¹).1) *
        ((g.comp m hm).1 * N.comp m hm * ((g.comp m hm)⁻¹).1)
        = (g.comp m hm).1 * N.comp m hm * (((g.comp m hm)⁻¹).1 * (g.comp m hm).1) *
            N.comp m hm * ((g.comp m hm)⁻¹).1 := by
          simp only [Matrix.mul_assoc]
    _ = (g.comp m hm).1 * (N.comp m hm * N.comp m hm) * ((g.comp m hm)⁻¹).1 := by
          rw [hinv, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hNm, Matrix.mul_zero, Matrix.zero_mul]

/-- Equivariance of `toProfiniteMat` with respect to `O(d, d; ℤ)` conjugation. -/
theorem toProfiniteMat_act_comm {d : ℕ}
    (g : InfoGeometry.PureMath.InvolutiveDescentUnimodularLattice.SplitOrthogonalZ d)
    (N : Matrix (Fin (d * 2)) (Fin (d * 2)) ℤ) :
    toProfiniteMat (d * 2) (g.1 * N * (g⁻¹).1) =
      actProfiniteMat
        (InfoGeometry.PureMath.ProfiniteDyadicNarainCantorBridge.toProfiniteSplitOrthogonal d g)
        (toProfiniteMat (d * 2) N) := by
  apply ProfiniteMat.ext
  intro m hm
  change (g.1 * N * (g⁻¹).1).map (Int.castRingHom (ZMod m)) =
    (InfoGeometry.PureMath.OrthogonalGrassmannianNarainCRT.reduceSplitOrthogonalZMod d m g).1 *
      N.map (Int.castRingHom (ZMod m)) *
      ((InfoGeometry.PureMath.OrthogonalGrassmannianNarainCRT.reduceSplitOrthogonalZMod d m g)⁻¹).1
  have hinv :
      ((InfoGeometry.PureMath.OrthogonalGrassmannianNarainCRT.reduceSplitOrthogonalZMod d m g)⁻¹).1 =
        (g⁻¹).1.map (Int.castRingHom (ZMod m)) := by
    change
      ((InfoGeometry.PureMath.OrthogonalGrassmannianNarainCRT.reduceSplitOrthogonalZMod d m g)⁻¹).1 =
        (InfoGeometry.PureMath.OrthogonalGrassmannianNarainCRT.reduceSplitOrthogonalZMod d m g⁻¹).1
    rw [map_inv]
  rw [hinv, Matrix.map_mul, Matrix.map_mul]
  rfl

/-- Bridge A full descent theorem: `N² = 0` descends to `ProfiniteMat (d * 2)`,
    conjugation by `toProfiniteSplitOrthogonal d g` preserves `(·)² = 0`, and every CRT
    residue channel `m i` satisfies `(g_{m_i} N_{m_i} g_{m_i}⁻¹)² = 0`. -/
theorem profinite_drazin_nilpotent_descent {d s : ℕ}
    (g : InfoGeometry.PureMath.InvolutiveDescentUnimodularLattice.SplitOrthogonalZ d)
    (N : Matrix (Fin (d * 2)) (Fin (d * 2)) ℤ) (hN : N * N = 0) (m : Fin s → ℕ) :
    (toProfiniteMat (d * 2) N) ^ 2 = 0 ∧
      (actProfiniteMat
        (InfoGeometry.PureMath.ProfiniteDyadicNarainCantorBridge.toProfiniteSplitOrthogonal d g)
        (toProfiniteMat (d * 2) N)) ^ 2 = 0 ∧
      (∀ i : Fin s,
        let Nm := N.map (Int.castRingHom (ZMod (m i)))
        let gm := InfoGeometry.PureMath.OrthogonalGrassmannianNarainCRT.reduceSplitOrthogonalZMod d (m i) g
        (gm.1 * Nm * (gm⁻¹).1) ^ 2 = 0) := by
  have hNprof : toProfiniteMat (d * 2) N * toProfiniteMat (d * 2) N = 0 := by
    rw [← map_mul, hN, map_zero]
  refine ⟨?_, ?_, ?_⟩
  · rw [sq]
    exact hNprof
  · rw [sq]
    exact actProfiniteMat_sq_zero _ _ hNprof
  · intro i Nm gm
    rw [sq]
    exact InfoGeometry.PureMath.OrthogonalGrassmannianNarainCRT.reduce_nilpotent_conj_index_two
      g N hN

/-- CRT uniqueness for bounded conjugated index-2 nilpotents across pairwise coprime moduli. -/
theorem crt_conjugated_nilpotent_unique {d s : ℕ} (m : Fin s → ℕ)
    (hpos : ∀ i, 0 < m i)
    (hcop : Pairwise (fun i j => Nat.Coprime (m i) (m j)))
    (g : InfoGeometry.PureMath.InvolutiveDescentUnimodularLattice.SplitOrthogonalZ d)
    (N C : Matrix (Fin (d * 2)) (Fin (d * 2)) ℤ)
    (hN : N * N = 0)
    (hboundConj : ∀ r c, 2 * |(g.1 * N * (g⁻¹).1) r c| < (∏ i : Fin s, (m i : ℤ)))
    (hboundC : ∀ r c, 2 * |C r c| < (∏ i : Fin s, (m i : ℤ)))
    (hcong : ∀ i : Fin s,
      let Nm := N.map (Int.castRingHom (ZMod (m i)))
      let gm := InfoGeometry.PureMath.OrthogonalGrassmannianNarainCRT.reduceSplitOrthogonalZMod d (m i) g
      gm.1 * Nm * (gm⁻¹).1 = C.map (Int.castRingHom (ZMod (m i)))) :
    g.1 * N * (g⁻¹).1 = C ∧ C * C = 0 := by
  have hmod : ∀ i : Fin s,
      (g.1 * N * (g⁻¹).1).map (Int.castRingHom (ZMod (m i))) =
        C.map (Int.castRingHom (ZMod (m i))) := by
    intro i
    have hinv :
        ((InfoGeometry.PureMath.OrthogonalGrassmannianNarainCRT.reduceSplitOrthogonalZMod d (m i) g)⁻¹).1 =
          (g⁻¹).1.map (Int.castRingHom (ZMod (m i))) := by
      change
        ((InfoGeometry.PureMath.OrthogonalGrassmannianNarainCRT.reduceSplitOrthogonalZMod d (m i) g)⁻¹).1 =
          (InfoGeometry.PureMath.OrthogonalGrassmannianNarainCRT.reduceSplitOrthogonalZMod d (m i) g⁻¹).1
      rw [map_inv]
    have hi := hcong i
    dsimp only at hi
    rw [Matrix.map_mul, Matrix.map_mul]
    rw [← hinv]
    exact hi
  have heq : g.1 * N * (g⁻¹).1 = C :=
    InfoGeometry.PureMath.OrthogonalGrassmannianNarainCRT.crt_int_matrix_unique
      m hpos hcop (g.1 * N * (g⁻¹).1) C hboundConj hboundC hmod
  refine ⟨heq, ?_⟩
  rw [← heq]
  exact InfoGeometry.PureMath.OrthogonalGrassmannianNarainCRT.split_orthogonal_z_conj_nilpotent_index_two
    g N hN

/-- Explicit `2 × 2` profinite matrix non-commutativity witness. -/
theorem mat2_profinite_noncomm_witness :
    ∃ A B : ProfiniteMat 2, A * B ≠ B * A := by
  refine ⟨toProfiniteMat 2 !![0, 1; 0, 0], toProfiniteMat 2 !![0, 0; 1, 0], ?_⟩
  intro h
  have h00 := congrArg (fun X : ProfiniteMat 2 => (X.comp 2 (by omega)) 0 0) h
  norm_num [toProfiniteMat, Matrix.mul_apply, Fin.sum_univ_two] at h00

end BridgeAProfiniteMat

section BridgeBDyadicFactorization

/-- Injectivity of the dyadic embedding `ℤ[2^{-B}] →+* ℝ`. -/
theorem dyadicRingToReal_injective (B : ℕ) :
    Function.Injective (InfoGeometry.PureMath.ProfiniteDyadicNarainCantorBridge.dyadicRingToReal B) := by
  let φ := InfoGeometry.PureMath.ProfiniteDyadicNarainCantorBridge.dyadicRingToReal B
  have hinj_zero : ∀ z : InfoGeometry.PureMath.ProfiniteDyadicNarainCantorBridge.DyadicRing B,
      φ z = 0 → z = 0 := by
    intro z hz
    rcases IsLocalization.surj (Submonoid.powers ((2 ^ B : ℕ) : ℤ)) z with ⟨⟨a, s⟩, hzs⟩
    have hmap : φ z * ((s : ℤ) : ℝ) = (a : ℝ) := by
      have := congrArg φ hzs
      simpa [φ, map_mul, Algebra.smul_def, eq_intCast] using this
    rw [hz, zero_mul] at hmap
    have ha0 : a = 0 := by exact_mod_cast hmap.symm
    subst ha0
    have hzsm : z * ((s : ℤ) : InfoGeometry.PureMath.ProfiniteDyadicNarainCantorBridge.DyadicRing B) = 0 := by
      simpa [Algebra.smul_def, eq_intCast] using hzs
    have hunit : IsUnit ((s : ℤ) : InfoGeometry.PureMath.ProfiniteDyadicNarainCantorBridge.DyadicRing B) := by
      simpa [Algebra.algebraMap_eq_smul_one] using
        IsLocalization.map_units
          (InfoGeometry.PureMath.ProfiniteDyadicNarainCantorBridge.DyadicRing B) s
    exact hunit.mul_left_eq_zero.mp hzsm
  intro x y hxy
  have hdiff : φ (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  exact sub_eq_zero.mp (hinj_zero (x - y) hdiff)

/-- Injectivity of `O(d, d; ℤ[2^{-B}]) →* O(d, d; ℝ)`. -/
theorem embed_dyadic_to_r_injective (d B : ℕ) :
    Function.Injective (InfoGeometry.PureMath.ProfiniteDyadicNarainCantorBridge.embedDyadicToR d B) := by
  intro g₁ g₂ h
  apply InfoGeometry.PureMath.ProfiniteDyadicNarainCantorBridge.SplitOrthogonalDyadic.ext
  ext i j
  have hij := congrArg (fun g : InfoGeometry.PureMath.OrthogonalGrassmannianNarainCRT.SplitOrthogonalR d =>
    g.1 i j) h
  exact dyadicRingToReal_injective B hij

/-- Ring isomorphism `ℤ[2^{-B}] ≃+* ℤ[1/2]` for all `1 ≤ B`. -/
noncomputable def dyadicRingEquivOne (B : ℕ) (hB : 1 ≤ B) :
    InfoGeometry.PureMath.ProfiniteDyadicNarainCantorBridge.DyadicRing B ≃+*
      InfoGeometry.PureMath.ProfiniteDyadicNarainCantorBridge.DyadicRing 1 :=
  let s2 : Submonoid.powers ((2 ^ 1 : ℕ) : ℤ) :=
    ⟨((2 ^ 1 : ℕ) : ℤ), 1, by simp⟩
  let hunit2_1 : IsUnit (Int.castRingHom
      (InfoGeometry.PureMath.ProfiniteDyadicNarainCantorBridge.DyadicRing 1) ((2 ^ 1 : ℕ) : ℤ)) := by
    simpa [s2, Algebra.algebraMap_eq_smul_one, eq_intCast] using
      IsLocalization.map_units
        (InfoGeometry.PureMath.ProfiniteDyadicNarainCantorBridge.DyadicRing 1) s2
  let hunitB_1 : IsUnit (Int.castRingHom
      (InfoGeometry.PureMath.ProfiniteDyadicNarainCantorBridge.DyadicRing 1) ((2 ^ B : ℕ) : ℤ)) := by
    have hpow : (((2 ^ B : ℕ) : ℤ)) = (((2 ^ 1 : ℕ) : ℤ)) ^ B := by
      push_cast; simp
    rw [hpow, map_pow]
    exact hunit2_1.pow B
  let sB : Submonoid.powers ((2 ^ B : ℕ) : ℤ) :=
    ⟨((2 ^ B : ℕ) : ℤ), 1, by simp⟩
  let hunitB_B : IsUnit (Int.castRingHom
      (InfoGeometry.PureMath.ProfiniteDyadicNarainCantorBridge.DyadicRing B) ((2 ^ B : ℕ) : ℤ)) := by
    simpa [sB, Algebra.algebraMap_eq_smul_one, eq_intCast] using
      IsLocalization.map_units
        (InfoGeometry.PureMath.ProfiniteDyadicNarainCantorBridge.DyadicRing B) sB
  let hunit2_B : IsUnit (Int.castRingHom
      (InfoGeometry.PureMath.ProfiniteDyadicNarainCantorBridge.DyadicRing B) ((2 ^ 1 : ℕ) : ℤ)) := by
    have hsplit : ((2 ^ 1 : ℕ) : ℤ) * ((2 ^ (B - 1) : ℕ) : ℤ) = ((2 ^ B : ℕ) : ℤ) := by
      have hnat : 2 ^ 1 * 2 ^ (B - 1) = 2 ^ B := by
        rw [← pow_add, Nat.add_sub_cancel' hB]
      exact_mod_cast hnat
    have hmul :
        Int.castRingHom (InfoGeometry.PureMath.ProfiniteDyadicNarainCantorBridge.DyadicRing B)
            ((2 ^ 1 : ℕ) : ℤ) *
          Int.castRingHom (InfoGeometry.PureMath.ProfiniteDyadicNarainCantorBridge.DyadicRing B)
            ((2 ^ (B - 1) : ℕ) : ℤ) =
          Int.castRingHom (InfoGeometry.PureMath.ProfiniteDyadicNarainCantorBridge.DyadicRing B)
            ((2 ^ B : ℕ) : ℤ) := by
      rw [← map_mul, hsplit]
    exact isUnit_of_mul_isUnit_left (hmul.symm ▸ hunitB_B)
  let toFunHom :
      InfoGeometry.PureMath.ProfiniteDyadicNarainCantorBridge.DyadicRing B →+*
        InfoGeometry.PureMath.ProfiniteDyadicNarainCantorBridge.DyadicRing 1 :=
    IsLocalization.Away.lift ((2 ^ B : ℕ) : ℤ)
      (g := Int.castRingHom (InfoGeometry.PureMath.ProfiniteDyadicNarainCantorBridge.DyadicRing 1))
      hunitB_1
  let invFunHom :
      InfoGeometry.PureMath.ProfiniteDyadicNarainCantorBridge.DyadicRing 1 →+*
        InfoGeometry.PureMath.ProfiniteDyadicNarainCantorBridge.DyadicRing B :=
    IsLocalization.Away.lift ((2 ^ 1 : ℕ) : ℤ)
      (g := Int.castRingHom (InfoGeometry.PureMath.ProfiniteDyadicNarainCantorBridge.DyadicRing B))
      hunit2_B
  { toFun := toFunHom
    invFun := invFunHom
    left_inv := fun x => by
      have hid : invFunHom.comp toFunHom =
          RingHom.id (InfoGeometry.PureMath.ProfiniteDyadicNarainCantorBridge.DyadicRing B) := by
        apply IsLocalization.ringHom_ext (Submonoid.powers ((2 ^ B : ℕ) : ℤ))
        ext n
        simp [toFunHom, invFunHom, eq_intCast]
      exact congrArg (fun f => f x) hid
    right_inv := fun y => by
      have hid : toFunHom.comp invFunHom =
          RingHom.id (InfoGeometry.PureMath.ProfiniteDyadicNarainCantorBridge.DyadicRing 1) := by
        apply IsLocalization.ringHom_ext (Submonoid.powers ((2 ^ 1 : ℕ) : ℤ))
        ext n
        simp [toFunHom, invFunHom, eq_intCast]
      exact congrArg (fun f => f y) hid
    map_mul' := toFunHom.map_mul
    map_add' := toFunHom.map_add }

/-- Group isomorphism `O(d, d; ℤ[2^{-B}]) ≃* O(d, d; ℤ[1/2])` for all `1 ≤ B`. -/
noncomputable def splitOrthogonalDyadicEquivOne (d B : ℕ) (hB : 1 ≤ B) :
    InfoGeometry.PureMath.ProfiniteDyadicNarainCantorBridge.SplitOrthogonalDyadic d B ≃*
      InfoGeometry.PureMath.ProfiniteDyadicNarainCantorBridge.SplitOrthogonalDyadic d 1 :=
  let e := dyadicRingEquivOne B hB
  { toFun := fun g =>
      ⟨g.1.map e.toRingHom, by
        have hgram :
            (InfoGeometry.PureMath.ProfiniteDyadicNarainCantorBridge.standardHyperbolicGramDyadic d B).map
                e.toRingHom =
              InfoGeometry.PureMath.ProfiniteDyadicNarainCantorBridge.standardHyperbolicGramDyadic d 1 := by
          ext i j
          change e.toRingHom
            ((InfoGeometry.Algebraic.GeneralizedNarainLattice.standardHyperbolicGram d i j : ℤ) :
              InfoGeometry.PureMath.ProfiniteDyadicNarainCantorBridge.DyadicRing B) =
            ((InfoGeometry.Algebraic.GeneralizedNarainLattice.standardHyperbolicGram d i j : ℤ) :
              InfoGeometry.PureMath.ProfiniteDyadicNarainCantorBridge.DyadicRing 1)
          exact map_intCast e.toRingHom _
        have htr : Matrix.transpose (g.1.map e.toRingHom) = (Matrix.transpose g.1).map e.toRingHom := by
          ext i j; rfl
        rw [htr, ← hgram, ← Matrix.map_mul, ← Matrix.map_mul, g.2]⟩
    invFun := fun g =>
      ⟨g.1.map e.symm.toRingHom, by
        have hgram :
            (InfoGeometry.PureMath.ProfiniteDyadicNarainCantorBridge.standardHyperbolicGramDyadic d 1).map
                e.symm.toRingHom =
              InfoGeometry.PureMath.ProfiniteDyadicNarainCantorBridge.standardHyperbolicGramDyadic d B := by
          ext i j
          change e.symm.toRingHom
            ((InfoGeometry.Algebraic.GeneralizedNarainLattice.standardHyperbolicGram d i j : ℤ) :
              InfoGeometry.PureMath.ProfiniteDyadicNarainCantorBridge.DyadicRing 1) =
            ((InfoGeometry.Algebraic.GeneralizedNarainLattice.standardHyperbolicGram d i j : ℤ) :
              InfoGeometry.PureMath.ProfiniteDyadicNarainCantorBridge.DyadicRing B)
          exact map_intCast e.symm.toRingHom _
        have htr : Matrix.transpose (g.1.map e.symm.toRingHom) =
            (Matrix.transpose g.1).map e.symm.toRingHom := by
          ext i j; rfl
        rw [htr, ← hgram, ← Matrix.map_mul, ← Matrix.map_mul, g.2]⟩
    left_inv := fun g => by
      apply InfoGeometry.PureMath.ProfiniteDyadicNarainCantorBridge.SplitOrthogonalDyadic.ext
      ext i j
      exact e.left_inv (g.1 i j)
    right_inv := fun g => by
      apply InfoGeometry.PureMath.ProfiniteDyadicNarainCantorBridge.SplitOrthogonalDyadic.ext
      ext i j
      exact e.right_inv (g.1 i j)
    map_mul' := fun g₁ g₂ => by
      apply InfoGeometry.PureMath.ProfiniteDyadicNarainCantorBridge.SplitOrthogonalDyadic.ext
      exact Matrix.map_mul }

/-- Factorization of integer Witt `B`-shears through `O(d, d; ℤ[2^{-B}])` into `O(d, d; ℝ)`. -/
theorem wittBShear_factors_through_dyadic {d : ℕ} (B : ℕ)
    (Bmat : Matrix (Fin d) (Fin d) ℤ) (hB : ∀ i j, Bmat j i = -Bmat i j) :
    InfoGeometry.PureMath.ProfiniteDyadicNarainCantorBridge.embedDyadicToR d B
        (InfoGeometry.PureMath.ProfiniteDyadicNarainCantorBridge.embedZToDyadic d B
          (MathArchetypes.NarainBitwordLattice.wittBShearSplitOrthogonal Bmat hB)) =
      InfoGeometry.PureMath.OrthogonalGrassmannianNarainCRT.embedSplitOrthogonalZ d
        (MathArchetypes.NarainBitwordLattice.wittBShearSplitOrthogonal Bmat hB) :=
  InfoGeometry.PureMath.ProfiniteDyadicNarainCantorBridge.embed_split_orthogonal_factors_through_dyadic
    d B (MathArchetypes.NarainBitwordLattice.wittBShearSplitOrthogonal Bmat hB)

end BridgeBDyadicFactorization

section AxiomAudit

#print axioms crt_two_channel_reconstruction
#print axioms drazin_radical_descends_to_crt_channel
#print axioms narain_split_sig_crt_channel
#print axioms narain_crt_reconstruction
#print axioms ozakiI_zero_slice_is_bitplane
#print axioms toProfiniteMat_injective
#print axioms actProfiniteMat_sq_zero
#print axioms toProfiniteMat_act_comm
#print axioms profinite_drazin_nilpotent_descent
#print axioms crt_conjugated_nilpotent_unique
#print axioms mat2_profinite_noncomm_witness
#print axioms dyadicRingToReal_injective
#print axioms embed_dyadic_to_r_injective
#print axioms dyadicRingEquivOne
#print axioms splitOrthogonalDyadicEquivOne
#print axioms wittBShear_factors_through_dyadic

end AxiomAudit

end MathArchetypes.OzakiNarainLeechCRT
