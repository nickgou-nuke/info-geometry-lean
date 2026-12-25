/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.PureMath.SelfConcordantConeContraction
import InfoGeometry.Erlangen.BirkhoffHilbertConeMetric
import InfoGeometry.PureMath.SymmetricConeCayleyLegendre
import InfoGeometry.PureMath.TripotentCliffordKrein
import InfoGeometry.Synthesis.Tripotent5FrameTangentDrazin
import InfoGeometry.PureMath.OzakiIIModularGEMM
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Associator Towers, Halmos Unitary Dilations, Koszul Metrics, and Weyl–Dikin Cycles

Pure-mathematics formalization for Archetypes:
* **A05** (*Associator, Triple Brackets & Graded Maurer–Cartan Tower*),
* **A08** (*Symmetric Cones & Structure-Constant Koszul–Vinberg Metrics*),
* **A11** (*Sz.-Nagy / Halmos Unitary Dilation & Unipotent Monodromy Clock*),
* **A16** (*Coupled Four-Stroke Weyl–Dikin–Birkhoff Renormalization Cycle*),

reusing without duplication:
* `InfoGeometry.PureMath.SelfConcordantConeContraction` (`ProperCone`, `rayNormalize`,
  `tanh_half_lt_one`),
* `InfoGeometry.Erlangen.BirkhoffHilbertConeMetric` (`birkhoffHilbertMetric`,
  `birkhoffHilbertMetric_projective`, `birkhoff_contraction_theorem`),
* `InfoGeometry.PureMath.SymmetricConeCayleyLegendre` (`SymmMat`, `conePsi`),
* `InfoGeometry.PureMath.TripotentCliffordKrein` (`adProjP1`, `adProjP2`,
  `ad_proj_eigenvalues`, `ad_proj_p2_eq_grade_p2`),
* `InfoGeometry.Tripotent5FrameDynamics` (`ad`),
* `InfoGeometry.PureMath.OzakiIIModularGEMM` (`smod`, `smod_bounds`).

Main results:
1. **Associator & Graded Maurer–Cartan Tower (`A05`)**:
   Defines `associator`, proves commutator–anticommutator splitting `2AB = [A,B] + {A,B}`,
   explicit non-associative 3D vector cross-product witness and Jacobi identity,
   algebraic Bianchi identity `[A, F] = [A, dA]` for `F = dA + A²`, and general
   5-graded bracket closure `[g_1, g_1] ⊆ g_2` for any tripotent `T³ = T`.
2. **Halmos Unitary Dilation & Unipotent Monodromy Clock (`A11`)**:
   Constructs `halmosUnitaryDilation` over any `[Ring A] [StarRing A]` and proves
   exact unitarity `Uᴴ * U = 1 ∧ U * Uᴴ = 1`, together with an explicit `2 × 2` real
   contraction witness and non-periodic unipotent flow `(1 + N)^k = 1 + k N` (`N² = 0`).
3. **Structure-Constant Koszul–Vinberg Metrics (`A08`)**:
   Constructs `LieStructureConstants d`, `adMat`, `koszulBasisMat`, and `koszulBilinear`,
   proves Killing/Koszul symmetry `g_{ab} = g_{ba}`, and verifies `su(2)` yields
   `g_{ab} = -2 δ_{ab}` with a non-commuting adjoint witness.
4. **Weyl–Dikin–Birkhoff Renormalization Cycle (`A16`)**:
   Unifies projective ray-normalization invariance, Birkhoff–Hilbert projective metric
   invariance, strict `tanh(Δ/2) < 1` cone contraction, `conePsi` Weyl scaling, and
   Ozaki-II safe mantissa range bounds.
5. **Explicit Trap T16 Non-Commutativity Witnesses** for all concrete matrix carriers.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.PureMath.WeylDikinAnomalyClock

open scoped BigOperators Matrix
open InfoGeometry.Projective.GeneralHilbertConeMetric
open InfoGeometry.Erlangen.BirkhoffHilbertConeMetric
open InfoGeometry.PureMath.SelfConcordantConeContraction
open InfoGeometry.PureMath.SymmetricConeCayleyLegendre
open InfoGeometry.PureMath.TripotentCliffordKrein
open InfoGeometry.Tripotent5FrameDynamics
open InfoGeometry.PureMath.OzakiIIModularGEMM
open InfoGeometry.Jordan

section AssociatorAndMaurerCartan

/-- Algebraic associator `(a * b) * c - a * (b * c)`. -/
def associator {A : Type*} [Mul A] [Sub A] (a b c : A) : A :=
  (a * b) * c - a * (b * c)

/-- In any associative ring, `associator` vanishes identically. -/
theorem associator_eq_zero_of_ring {A : Type*} [Ring A] (a b c : A) :
    associator a b c = 0 := by
  simp [associator, mul_assoc]

/-- Commutator–anticommutator product decomposition `2 (a b) = [a, b] + {a, b}`. -/
theorem commutator_anticommutator_split {A : Type*} [Ring A] (a b : A) :
    2 * (a * b) = (a * b - b * a) + (a * b + b * a) := by
  noncomm_ring

/-- Standard 3D cross product on `Fin 3 → ℝ`, providing a concrete non-associative
binary operation. -/
def cross3 (u v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

/-- Explicit associator of `cross3`: `(a × b) × c - a × (b × c)`. -/
def crossAssociator (a b c : Fin 3 → ℝ) : Fin 3 → ℝ :=
  cross3 (cross3 a b) c - cross3 a (cross3 b c)

/-- Non-associativity witness for `cross3` together with the Jacobi identity and
`crossAssociator` contraction identity. -/
theorem cross3_nonassociative_and_jacobi :
    (∃ a b c : Fin 3 → ℝ, crossAssociator a b c ≠ 0) ∧
    (∀ a b c : Fin 3 → ℝ,
      cross3 a (cross3 b c) + cross3 b (cross3 c a) + cross3 c (cross3 a b) = 0) ∧
    (∀ a b c : Fin 3 → ℝ, crossAssociator a b c = -cross3 b (cross3 a c)) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨![1, 0, 0], ![1, 0, 0], ![0, 1, 0], ?_⟩
    intro h
    have h1 := congrFun h 1
    norm_num [crossAssociator, cross3] at h1
  · intro a b c
    ext i
    fin_cases i <;> simp [cross3] <;> ring
  · intro a b c
    ext i
    fin_cases i <;> simp [crossAssociator, cross3] <;> ring

/-- Algebraic Bianchi identity for Maurer–Cartan curvature `F = dA + A²`:
`[A, F] = [A, dA]` in any associative ring. -/
theorem maurer_cartan_curvature_identity {A : Type*} [Ring A] (Aconn dA F : A)
    (hF : F = dA + Aconn * Aconn) :
    ad Aconn F = ad Aconn dA := by
  rw [hF]
  dsimp [ad]
  noncomm_ring

/-- Leibniz derivation law for `ad T` in any ring. -/
lemma ad_leibniz {A : Type*} [Ring A] (T X Y : A) :
    ad T (ad X Y) = ad (ad T X) Y + ad X (ad T Y) := by
  dsimp [ad]
  noncomm_ring

private lemma ad_pow_two_eigen_p2 {A : Type*} [Ring A] [Algebra ℝ A]
    {T Z : A} (hZ : ad T Z = (2 : ℝ) • Z) :
    adProjP2 T Z = Z := by
  have hpow : ∀ k : ℕ, adPow T k Z = ((2 : ℝ) ^ k) • Z := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [ad_pow_succ, ih]
        change adOp T (((2 : ℝ) ^ k) • Z) = ((2 : ℝ) ^ (k + 1)) • Z
        rw [map_smul, ad_op_apply, hZ, smul_smul, ← pow_succ]
  unfold adProjP2
  rw [hpow 4, hpow 3, hpow 2, hZ, smul_smul, smul_smul,
    ← add_smul, ← sub_smul, ← sub_smul, smul_smul]
  norm_num

/-- **5-Graded Bracket Closure `[g_1, g_1] ⊆ g_2`**:
In any `ℝ`-algebra with tripotent `T³ = T`, the Lie commutator of two `+1`-grade
projections `adProjP1 T X` and `adProjP1 T Y` is an eigenvector of `ad T` with
eigenvalue `+2`, hence fixed by `adProjP2 T`. -/
theorem five_graded_bracket_p1_mem_p2 {A : Type*} [Ring A] [Algebra ℝ A]
    {T : A} (hT : T * T * T = T) (X Y : A) :
    let X1 := adProjP1 T X
    let Y1 := adProjP1 T Y
    ad T (ad X1 Y1) = (2 : ℝ) • ad X1 Y1 ∧
      adProjP2 T (ad X1 Y1) = ad X1 Y1 := by
  intro X1 Y1
  have hX1 : ad T X1 = X1 := (ad_proj_eigenvalues hT X).2.1
  have hY1 : ad T Y1 = Y1 := (ad_proj_eigenvalues hT Y).2.1
  have had : ad T (ad X1 Y1) = (2 : ℝ) • ad X1 Y1 := by
    rw [ad_leibniz, hX1, hY1, ← two_smul ℝ (ad X1 Y1)]
  exact ⟨had, ad_pow_two_eigen_p2 had⟩

/-- Concrete `3 × 3` matrix tripotent witness for `[g_1, g_1] ⊆ g_2` with
`T = diag(1, 0, -1)` and `ad (adProjP1 T E01) (adProjP1 T E12) = E02 ≠ 0`. -/
theorem mat3_tripotent_p1_bracket_witness :
    let T : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 0, 0; 0, 0, -1]
    let E01 : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 0, 0, 0; 0, 0, 0]
    let E12 : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 0; 0, 0, 1; 0, 0, 0]
    T * T * T = T ∧
      adProjP1 T E01 = E01 ∧
      adProjP1 T E12 = E12 ∧
      ad (adProjP1 T E01) (adProjP1 T E12) ≠ 0 ∧
      adProjP2 T (ad (adProjP1 T E01) (adProjP1 T E12)) =
        ad (adProjP1 T E01) (adProjP1 T E12) := by
  intro T E01 E12
  have hT3 : T * T * T = T := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [T, Matrix.mul_apply, Fin.sum_univ_three]
  have hE01_eig : ad T E01 = E01 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [ad, T, E01, Matrix.mul_apply, Fin.sum_univ_three]
  have hE12_eig : ad T E12 = E12 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [ad, T, E12, Matrix.mul_apply, Fin.sum_univ_three]
  have hpow_one : ∀ Z : Matrix (Fin 3) (Fin 3) ℝ, ad T Z = Z →
      ∀ k : ℕ, adPow T k Z = Z := by
    intro Z hZ k
    induction k with
    | zero => simp
    | succ k ih => rw [ad_pow_succ, ih, hZ]
  have hP1_E01 : adProjP1 T E01 = E01 := by
    unfold adProjP1
    rw [hpow_one E01 hE01_eig 4, hpow_one E01 hE01_eig 3, hpow_one E01 hE01_eig 2, hE01_eig]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  have hP1_E12 : adProjP1 T E12 = E12 := by
    unfold adProjP1
    rw [hpow_one E12 hE12_eig 4, hpow_one E12 hE12_eig 3, hpow_one E12 hE12_eig 2, hE12_eig]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  have hne : ad (adProjP1 T E01) (adProjP1 T E12) ≠ 0 := by
    rw [hP1_E01, hP1_E12]
    intro h
    have h02 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 2) h
    norm_num [ad, E01, E12, Matrix.mul_apply, Fin.sum_univ_three] at h02
  exact ⟨hT3, hP1_E01, hP1_E12, hne, (five_graded_bracket_p1_mem_p2 hT3 E01 E12).2⟩

end AssociatorAndMaurerCartan

section HalmosDilationAndUnipotentClock

/-- Halmos `2 × 2` block unitary dilation `U = [[T, D_{T*}], [D_T, -T*]]`. -/
def halmosUnitaryDilation {A : Type*} [Ring A] [StarRing A] (T D_T D_Ts : A) :
    Matrix (Fin 2) (Fin 2) A :=
  !![T, D_Ts; D_T, -star T]

/-- **Halmos Unitary Dilation Theorem**:
Given defect operators `D_T² = 1 - T* T`, `D_{T*}² = 1 - T T*`, self-adjointness
`D_T* = D_T`, `D_{T*}* = D_{T*}`, and intertwining `T D_T = D_{T*} T`, `T* D_{T*} = D_T T*`,
the `2 × 2` block matrix `U = halmosUnitaryDilation T D_T D_Ts` satisfies `Uᴴ * U = 1`
and `U * Uᴴ = 1`. -/
theorem halmos_dilation_unitary {A : Type*} [Ring A] [StarRing A]
    (T D_T D_Ts : A)
    (hDT : D_T * D_T = 1 - star T * T)
    (hDTs : D_Ts * D_Ts = 1 - T * star T)
    (hDT_sa : star D_T = D_T)
    (hDTs_sa : star D_Ts = D_Ts)
    (hinter : T * D_T = D_Ts * T)
    (hinter_star : star T * D_Ts = D_T * star T) :
    let U := halmosUnitaryDilation T D_T D_Ts
    Uᴴ * U = 1 ∧ U * Uᴴ = 1 := by
  intro U
  have hstar_inter : D_T * star T = star T * D_Ts := hinter_star.symm
  have hstar_inter2 : D_Ts * T = T * D_T := hinter.symm
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, halmosUnitaryDilation, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.conjTranspose_apply, hDT_sa, hDTs_sa]
    · rw [hDT, add_sub_cancel]
    · rw [hinter_star, add_neg_cancel]
    · rw [hstar_inter2, add_neg_cancel]
    · rw [hDTs, sub_add_cancel]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, halmosUnitaryDilation, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.conjTranspose_apply, hDT_sa, hDTs_sa]
    · rw [hDTs, add_sub_cancel]
    · rw [hinter, add_neg_cancel]
    · rw [hstar_inter, add_neg_cancel]
    · rw [hDT, sub_add_cancel]

/-- Concrete `Matrix (Fin 2) (Fin 2) ℝ` witness instantiating `halmos_dilation_unitary`
for the strict contraction `T = !![1/2, 0; 0, 0]`. -/
theorem mat2_halmos_dilation_witness :
    let T : Matrix (Fin 2) (Fin 2) ℝ := !![(1 / 2 : ℝ), 0; 0, 0]
    let D : Matrix (Fin 2) (Fin 2) ℝ := !![Real.sqrt 3 / 2, 0; 0, 1]
    let U := halmosUnitaryDilation T D D
    Uᴴ * U = 1 ∧ U * Uᴴ = 1 := by
  intro T D U
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hDD : D * D = 1 - star T * T := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [D, T, Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.one_apply,
        Matrix.star_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, star_trivial]
    · calc (Real.sqrt 3 / 2) * (Real.sqrt 3 / 2) + 0 * 0
          = (Real.sqrt 3 * Real.sqrt 3) / 4 := by ring
        _ = 3 / 4 := by rw [hsq3]
        _ = 1 - (1 / 2 * (1 / 2) + 0 * 0) := by norm_num
    · norm_num
    · norm_num
    · norm_num
  have hDDs : D * D = 1 - T * star T := by
    have hTsa : star T = T := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [T, Matrix.star_apply]
    simpa [hTsa] using hDD
  have hDsa : star D = D := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D, Matrix.star_apply]
  have hinter : T * D = D * T := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [T, D, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  have hinter_star : star T * D = D * star T := by
    have hTsa : star T = T := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [T, Matrix.star_apply]
    simpa [hTsa] using hinter
  exact halmos_dilation_unitary T D D hDD hDDs hDsa hDsa hinter hinter_star

/-- Unipotent monodromy clock step `(1 + N)^k`. -/
def unipotentClockStep {A : Type*} [Ring A] (N : A) (k : ℕ) : A :=
  (1 + N) ^ k

/-- Linear growth of the unipotent monodromy clock: `(1 + N)^k = 1 + k N` whenever `N² = 0`. -/
theorem unipotent_clock_pow_eq {A : Type*} [Ring A] (N : A) (hN2 : N * N = 0) :
    ∀ k : ℕ, unipotentClockStep N k = 1 + (k : A) * N
  | 0 => by simp [unipotentClockStep]
  | k + 1 => by
      rw [unipotentClockStep, pow_succ, ← unipotentClockStep, unipotent_clock_pow_eq N hN2 k]
      calc (1 + (k : A) * N) * (1 + N)
          = 1 + (k : A) * N + N + (k : A) * (N * N) := by noncomm_ring
        _ = 1 + ((k : A) + 1) * N := by rw [hN2, mul_zero, add_zero]; noncomm_ring
        _ = 1 + ((k + 1 : ℕ) : A) * N := by push_cast; rfl

/-- Additive 1-parameter flow law `(1 + t₁ • N) * (1 + t₂ • N) = 1 + (t₁ + t₂) • N`. -/
theorem unipotent_clock_add_flow {A : Type*} [Ring A] [Algebra ℝ A]
    (N : A) (hN2 : N * N = 0) (t₁ t₂ : ℝ) :
    (1 + t₁ • N) * (1 + t₂ • N) = 1 + (t₁ + t₂) • N := by
  simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc,
    Algebra.mul_smul_comm, hN2, smul_zero, add_zero]
  rw [add_smul]
  abel

/-- Non-periodicity of the unipotent monodromy clock: for `N ≠ 0` with `N² = 0` and
`k ≠ 0`, `unipotentClockStep N k = (1 + N)^k ≠ 1`. -/
theorem unipotent_clock_nonperiodic {A : Type*} [Ring A] [Algebra ℝ A]
    (N : A) (hN2 : N * N = 0) (hN0 : N ≠ 0) {k : ℕ} (hk : k ≠ 0) :
    unipotentClockStep N k ≠ 1 := by
  rw [unipotent_clock_pow_eq N hN2 k]
  intro h
  have hzero : (k : ℝ) • N = 0 := by
    have h1 := congrArg (fun x => x - 1) h
    have hcast : ((k : ℕ) : A) * N = (k : ℝ) • N := by
      rw [Algebra.smul_def, map_natCast]
    simpa [hcast] using h1
  have hkpos : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  exact hN0 ((smul_eq_zero.mp hzero).resolve_left hkpos)

end HalmosDilationAndUnipotentClock

section KoszulStructureConstants

/-- Skew-symmetric Lie-algebra structure constants `f a b c` on `Fin d`. -/
structure LieStructureConstants (d : ℕ) where
  f : Fin d → Fin d → Fin d → ℝ
  f_antisymm : ∀ a b c, f a b c = -f b a c

/-- Adjoint matrix `(ad_β)^c_b = ∑_a β^a f^c_{ab}` determined by `LieStructureConstants d`. -/
def adMat {d : ℕ} (L : LieStructureConstants d) (β : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun c b => ∑ a : Fin d, β a * L.f a b c

/-- Basis adjoint matrix `(f_a)^c_b = f^c_{ab}`. -/
def koszulBasisMat {d : ℕ} (L : LieStructureConstants d) (a : Fin d) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun c b => L.f a b c

/-- Koszul–Killing bilinear form `g_{ab} = Tr(f_a f_b)`. -/
def koszulBilinear {d : ℕ} (L : LieStructureConstants d) (a b : Fin d) : ℝ :=
  Matrix.trace (koszulBasisMat L a * koszulBasisMat L b)

theorem ad_mat_eq_sum_koszul_basis {d : ℕ} (L : LieStructureConstants d) (β : Fin d → ℝ) :
    adMat L β = ∑ a : Fin d, β a • koszulBasisMat L a := by
  ext c b
  simp [adMat, koszulBasisMat]

theorem koszul_bilinear_symm {d : ℕ} (L : LieStructureConstants d) (a b : Fin d) :
    koszulBilinear L a b = koszulBilinear L b a :=
  Matrix.trace_mul_comm (koszulBasisMat L a) (koszulBasisMat L b)

/-- Concrete `su(2)` Levi-Civita structure constants `f_{ijk} = ε_{ijk}` on `Fin 3`. -/
def su2StructureConstants : LieStructureConstants 3 where
  f a b c :=
    if (a = 0 ∧ b = 1 ∧ c = 2) ∨ (a = 1 ∧ b = 2 ∧ c = 0) ∨ (a = 2 ∧ b = 0 ∧ c = 1) then 1
    else if (a = 1 ∧ b = 0 ∧ c = 2) ∨ (a = 2 ∧ b = 1 ∧ c = 0) ∨ (a = 0 ∧ b = 2 ∧ c = 1) then -1
    else 0
  f_antisymm a b c := by
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp

instance : Inhabited (LieStructureConstants 3) := ⟨su2StructureConstants⟩

/-- The `su(2)` Koszul–Killing bilinear form equals `-2 δ_{ab}` and its adjoint matrices
do not commute. -/
theorem su2_koszul_bilinear_and_noncomm :
    (∀ a b : Fin 3, koszulBilinear su2StructureConstants a b = if a = b then -2 else 0) ∧
    (∃ α β : Fin 3 → ℝ,
      adMat su2StructureConstants α * adMat su2StructureConstants β ≠
        adMat su2StructureConstants β * adMat su2StructureConstants α) := by
  constructor
  · intro a b
    fin_cases a <;> fin_cases b <;>
      norm_num [koszulBilinear, koszulBasisMat, su2StructureConstants,
        Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three]
  · refine ⟨![1, 0, 0], ![0, 1, 0], ?_⟩
    intro h
    have h01 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 1) h
    norm_num [adMat, su2StructureConstants, Matrix.mul_apply, Fin.sum_univ_three] at h01

end KoszulStructureConstants

section WeylDikinBirkhoffCycle

/-- Rescaling an `SPD n` matrix by `c > 0` remains `SPD n`. -/
def smulSPD {n : ℕ} (c : ℝ) (hc : 0 < c) (X : SPD n) : SPD n where
  mat := c • X.mat
  symm := X.symm.smul c
  pos := X.pos.smul hc

/-- **Coupled Four-Stroke Weyl–Dikin–Birkhoff Renormalization Theorem**:
1. Positive Weyl rescaling `x ↦ c • x` (`c > 0`) leaves `rayNormalize φ` invariant;
2. `birkhoffHilbertMetric C` is projectively invariant under positive Weyl rescalings;
3. Every interior-mapping positive linear operator `T` with projective diameter `Δ ≥ 0`
   strictly contracts `birkhoffHilbertMetric` by `Real.tanh (Δ / 2) < 1`;
4. The symmetric-cone barrier scales logarithmically under `c • X` (`conePsi ν (c • X) =
   conePsi ν X - ν * n * log c`), compensated exactly by `c * c⁻¹ = 1` under
   Callan–Symanzik dual rescaling. -/
theorem weyl_dikin_projective_scale_invariance
    {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [Nontrivial E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [Nontrivial E₂]
    (C₁ : ProperCone ℝ E₁) (C₂ : ProperCone ℝ E₂)
    (hC₁ : C₁.toPointedCone.toConvexCone.Salient)
    (hC₂ : C₂.toPointedCone.toConvexCone.Salient)
    (φ : E₁ →ₗ[ℝ] ℝ) (T : E₁ →ₗ[ℝ] E₂)
    (hT_int : ∀ w : E₁, w ∈ C₁ → w ≠ 0 → T w ∈ interior (C₂ : Set E₂))
    {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hdiam : ∀ u v : E₁, u ∈ C₁ → u ≠ 0 → v ∈ C₁ → v ≠ 0 →
      birkhoffHilbertMetric C₂ (T u) (T v) ≤ Δ)
    {x y : E₁} (hx : x ∈ interior (C₁ : Set E₁)) (hy : y ∈ interior (C₁ : Set E₁))
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    {n : ℕ} (ν : ℝ) (X : SPD n) :
    rayNormalize φ (c₁ • x) = rayNormalize φ x ∧
      birkhoffHilbertMetric C₁ (c₁ • x) (c₂ • y) = birkhoffHilbertMetric C₁ x y ∧
      Real.tanh (Δ / 2) < 1 ∧
      birkhoffHilbertMetric C₂ (T (c₁ • x)) (T (c₂ • y)) ≤
        Real.tanh (Δ / 2) * birkhoffHilbertMetric C₁ x y ∧
      conePsi ν (smulSPD c₁ hc₁ X) = conePsi ν X - ν * (n : ℝ) * Real.log c₁ ∧
      c₁ * c₁⁻¹ = 1 := by
  have hray : rayNormalize φ (c₁ • x) = rayNormalize φ x := by
    unfold rayNormalize
    rw [map_smul, smul_eq_mul, smul_smul, mul_inv]
    field_simp [hc₁.ne']
  have hproj : birkhoffHilbertMetric C₁ (c₁ • x) (c₂ • y) = birkhoffHilbertMetric C₁ x y :=
    birkhoffHilbertMetric_projective C₁ c₁ c₂ hc₁ hc₂ x y
  have hcontr : birkhoffHilbertMetric C₂ (T (c₁ • x)) (T (c₂ • y)) ≤
      Real.tanh (Δ / 2) * birkhoffHilbertMetric C₁ x y := by
    rw [map_smul, map_smul, birkhoffHilbertMetric_projective C₂ c₁ c₂ hc₁ hc₂ (T x) (T y)]
    exact birkhoff_contraction_theorem C₁ C₂ hC₁ hC₂ T hT_int hΔ hdiam hx hy
  have hpsi : conePsi ν (smulSPD c₁ hc₁ X) = conePsi ν X - ν * (n : ℝ) * Real.log c₁ := by
    unfold conePsi logDetBarrier smulSPD
    simp only [Matrix.det_smul, Fintype.card_fin]
    rw [Real.log_mul (pow_ne_zero n hc₁.ne') X.det_ne_zero, Real.log_pow]
    ring
  exact ⟨hray, hproj, tanh_half_lt_one Δ, hcontr, hpsi, mul_inv_cancel₀ hc₁.ne'⟩

/-- Hardware-physics radix homology: for any shift `B ≥ 1` and modulus `m = 2 ^ B`,
Ozaki-II symmetric modulo `smod a (2 ^ B)` strictly satisfies `-2^B ≤ 2 * smod a (2^B) < 2^B`,
keeping rescaled mantissas inside the safe symmetric band. -/
theorem weyl_radixed_ozaki_safe_mantissa (a : ℤ) (B : ℕ) :
    -((2 ^ B : ℕ) : ℤ) ≤ 2 * smod a (2 ^ B) ∧
      2 * smod a (2 ^ B) < ((2 ^ B : ℕ) : ℤ) :=
  smod_bounds a (pow_pos (by decide : 0 < 2) B)

end WeylDikinBirkhoffCycle

section NoncommutativityWitnesses

/-- Explicit Trap T16 non-commutativity witness on `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem mat2_real_noncomm :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A := by
  refine ⟨!![0, 1; 0, 0], !![0, 0; 1, 0], ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
  norm_num [Matrix.mul_apply, Fin.sum_univ_two] at h00

/-- Explicit Trap T16 non-commutativity witness on `Matrix (Fin 3) (Fin 3) ℝ`. -/
theorem mat3_real_noncomm :
    ∃ A B : Matrix (Fin 3) (Fin 3) ℝ, A * B ≠ B * A := by
  refine ⟨!![0, 1, 0; 0, 0, 0; 0, 0, 0], !![0, 0, 0; 1, 0, 0; 0, 0, 0], ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 0) h
  norm_num [Matrix.mul_apply, Fin.sum_univ_three] at h00

end NoncommutativityWitnesses

end InfoGeometry.PureMath.WeylDikinAnomalyClock
