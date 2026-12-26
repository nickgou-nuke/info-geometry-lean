/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Arithmetic.IntegralDeterminantalIdeal
open Matrix
open scoped BigOperators

variable {R : Type*} [CommRing R]
variable {m n l : Type*}

/-- Repeated selections contribute zero; all genuine minors are included.
This formulation avoids choices of orderings of finite subsets. -/
def minorSet (A : Matrix m n R) (k : ℕ) : Set R :=
  {z | ∃ (r : Fin k → m) (c : Fin k → n), (A.submatrix r c).det=z}

def determinantalIdeal (A : Matrix m n R) (k : ℕ) : Ideal R :=
  Ideal.span (minorSet A k)

theorem minor_mem (A : Matrix m n R) (k : ℕ) (r : Fin k → m) (c : Fin k → n) :
    (A.submatrix r c).det ∈ determinantalIdeal A k :=
  Ideal.subset_span ⟨r,c,rfl⟩

theorem ideal_le_iff (A : Matrix m n R) (k : ℕ) (J : Ideal R) :
    determinantalIdeal A k ≤ J ↔
      ∀ (r : Fin k → m) (c : Fin k → n), (A.submatrix r c).det ∈ J := by
  constructor
  · intro h r c
    exact h (minor_mem A k r c)
  · intro h
    apply Ideal.span_le.mpr
    rintro z ⟨r,c,rfl⟩
    exact h r c

theorem ideal_zero (A : Matrix m n R) : determinantalIdeal A 0 = ⊤ := by
  have h := minor_mem A 0 (Fin.elim0 : Fin 0 → m) (Fin.elim0 : Fin 0 → n)
  have h1 : (1 : R) ∈ determinantalIdeal A 0 := by simpa using h
  exact Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one

/-- Laplace expansion gives the descending chain of determinantal ideals. -/
theorem ideal_succ_le (A : Matrix m n R) (k : ℕ) :
    determinantalIdeal A (k+1) ≤ determinantalIdeal A k := by
  apply (ideal_le_iff A (k+1) _).mpr
  intro r c
  rw [Matrix.det_succ_row_zero]
  apply Ideal.sum_mem
  intro j hj
  apply Ideal.mul_mem_left
  change (A.submatrix (r ∘ Fin.succ) (c ∘ j.succAbove)).det ∈ determinantalIdeal A k
  exact minor_mem A k _ _

theorem ideal_transpose (A : Matrix m n R) (k : ℕ) :
    determinantalIdeal A.transpose k = determinantalIdeal A k := by
  have h (B : Matrix m n R) : determinantalIdeal B.transpose k ≤ determinantalIdeal B k := by
    apply (ideal_le_iff _ _ _).mpr
    intro r c
    have e : B.transpose.submatrix r c = (B.submatrix c r).transpose := rfl
    rw [e,Matrix.det_transpose]
    exact minor_mem B k c r
  apply le_antisymm (h A)
  apply (ideal_le_iff _ _ _).mpr
  intro r c
  have e : A.submatrix r c = (A.transpose.submatrix c r).transpose := rfl
  rw [e,Matrix.det_transpose]
  exact minor_mem A.transpose k c r

/-- Multilinearity of the determinant expands every minor of LA into a
linear combination of minors of A. The sum is over all row selections,
so no combinatorial sorting convention is needed. -/
theorem ideal_left_mul_le [Fintype m] (L : Matrix l m R) (A : Matrix m n R) (k : ℕ) :
    determinantalIdeal (L*A) k ≤ determinantalIdeal A k := by
  classical
  apply (ideal_le_iff _ _ _).mpr
  intro r c
  let f := (Matrix.detRowAlternating : AlternatingMap R (Fin k → R) R (Fin k)).toMultilinearMap
  have hv : (L*A).submatrix r c =
      (fun i => ∑ a : m, L (r i) a • (fun j => A a (c j))) := by
    ext i j
    simp [Matrix.mul_apply, Matrix.submatrix, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  change f ((L*A).submatrix r c) ∈ determinantalIdeal A k
  rw [hv, f.map_sum]
  apply Ideal.sum_mem
  intro s hs
  rw [f.map_smul_univ]
  change (∏ i : Fin k, L (r i) (s i)) • (A.submatrix s c).det ∈ determinantalIdeal A k
  rw [smul_eq_mul]
  exact Ideal.mul_mem_left _ _ (minor_mem A k s c)

theorem ideal_right_mul_le [Fintype n] (A : Matrix m n R) (L : Matrix n l R) (k : ℕ) :
    determinantalIdeal (A*L) k ≤ determinantalIdeal A k := by
  rw [← ideal_transpose (A*L), Matrix.transpose_mul, ← ideal_transpose A]
  exact ideal_left_mul_le L.transpose A.transpose k

/-- Certified row changes preserve every determinantal ideal. -/
theorem ideal_left_equiv [Fintype m] [DecidableEq m]
    (U V : Matrix m m R) (h : V*U=1) (A : Matrix m n R) (k : ℕ) :
    determinantalIdeal (U*A) k = determinantalIdeal A k := by
  refine le_antisymm (ideal_left_mul_le U A k) ?_
  have hh := ideal_left_mul_le V (U*A) k
  rwa [← Matrix.mul_assoc, h, Matrix.one_mul] at hh

theorem ideal_right_equiv [Fintype n] [DecidableEq n]
    (U V : Matrix n n R) (h : U*V=1) (A : Matrix m n R) (k : ℕ) :
    determinantalIdeal (A*U) k = determinantalIdeal A k := by
  refine le_antisymm (ideal_right_mul_le A U k) ?_
  have hh := ideal_right_mul_le (A*U) V k
  rwa [Matrix.mul_assoc, h, Matrix.mul_one] at hh

/-- Specialization of minors through an arbitrary ring homomorphism. -/
theorem ideal_baseChange {S : Type*} [CommRing S] (f : R →+* S)
    (A : Matrix m n R) (k : ℕ) :
    Ideal.map f (determinantalIdeal A k) = determinantalIdeal (A.map f) k := by
  unfold determinantalIdeal
  rw [Ideal.map_span]
  congr 1
  ext z
  constructor
  · rintro ⟨w,⟨r,c,rfl⟩,rfl⟩
    exact ⟨r,c,(f.map_det (A.submatrix r c)).symm⟩
  · rintro ⟨r,c,rfl⟩
    exact ⟨(A.submatrix r c).det,⟨r,c,rfl⟩,f.map_det _⟩

/-- A square full-size ideal is generated by the determinant itself. -/
theorem top_ideal (N : ℕ) (A : Matrix (Fin N) (Fin N) R) :
    determinantalIdeal A N = Ideal.span ({A.det} : Set R) := by
  classical
  apply le_antisymm
  · apply (ideal_le_iff A N _).mpr
    intro r c
    let L : Matrix (Fin N) (Fin N) R := Matrix.of fun i j => if r i=j then 1 else 0
    let C : Matrix (Fin N) (Fin N) R := Matrix.of fun i j => if i=c j then 1 else 0
    have hL : (L*A) = A.submatrix r id := by
      ext i j
      simp [L,Matrix.mul_apply,Matrix.submatrix,ite_mul]
    have hC : (L*A)*C = A.submatrix r c := by
      rw [hL]
      ext i j
      simp [C,Matrix.mul_apply,Matrix.submatrix,mul_ite]
    rw [← hC, Matrix.det_mul,Matrix.det_mul,Ideal.mem_span_singleton]
    exact ⟨L.det*C.det,by ring⟩
  · apply Ideal.span_le.mpr
    intro x hx
    have he : x=A.det := by simpa using hx
    subst x
    simpa using minor_mem A N id id

/-- The ideal depends on the selected subspaces, not enumerations of
rows and columns. -/
theorem ideal_reindex {m' n' : Type*} (A : Matrix m n R)
    (e : m' ≃ m) (f : n' ≃ n) (k : ℕ) :
    determinantalIdeal (A.submatrix e f) k=determinantalIdeal A k := by
  apply le_antisymm
  · apply (ideal_le_iff _ _ _).mpr
    intro r c
    exact minor_mem A k (e ∘ r) (f ∘ c)
  · apply (ideal_le_iff _ _ _).mpr
    intro r c
    have h := minor_mem (A.submatrix e f) k (e.symm ∘ r) (f.symm ∘ c)
    have he : (A.submatrix e f).submatrix (e.symm ∘ r) (f.symm ∘ c) =
        A.submatrix r c := by
      ext i j
      simp [Matrix.submatrix,Function.comp_def]
    rwa [he] at h

theorem top_ideal_card [Fintype n] [DecidableEq n] (A : Matrix n n R) :
    determinantalIdeal A (Fintype.card n)=Ideal.span ({A.det} : Set R) := by
  let e : Fin (Fintype.card n) ≃ n := (Fintype.equivFin n).symm
  rw [← ideal_reindex A e e,top_ideal,Matrix.det_submatrix_equiv_self e]

/-- Canonical nonnegative generator of a principal ideal in ℤ. Zero
means the zero ideal, not a finite information-loss value. -/
def norm (J : Ideal ℤ) : ℕ :=
  (Submodule.IsPrincipal.generator J).natAbs

theorem norm_span (a : ℤ) : norm (Ideal.span ({a} : Set ℤ)) = a.natAbs := by
  let J : Ideal ℤ := Ideal.span {a}
  let g : ℤ := Submodule.IsPrincipal.generator J
  have hg : Ideal.span ({g} : Set ℤ)=Ideal.span {a} := Ideal.span_singleton_generator J
  have h₁ : a ∣ g := Ideal.span_singleton_le_span_singleton.mp hg.le
  have h₂ : g ∣ a := Ideal.span_singleton_le_span_singleton.mp hg.ge
  exact Nat.dvd_antisymm (Int.natAbs_dvd_natAbs.mpr h₂) (Int.natAbs_dvd_natAbs.mpr h₁)

theorem norm_dvd_of_le (I J : Ideal ℤ) (h : I ≤ J) : norm J ∣ norm I := by
  have hh : Ideal.span ({Submodule.IsPrincipal.generator I} : Set ℤ) ≤
      Ideal.span ({Submodule.IsPrincipal.generator J} : Set ℤ) := by simpa using h
  exact Int.natAbs_dvd_natAbs.mpr (Ideal.span_singleton_le_span_singleton.mp hh)

def divisor (A : Matrix m n ℤ) (k : ℕ) : ℕ := norm (determinantalIdeal A k)

theorem divisor_chain (A : Matrix m n ℤ) (k : ℕ) : divisor A k ∣ divisor A (k+1) :=
  norm_dvd_of_le _ _ (ideal_succ_le A k)

theorem divisor_top (N : ℕ) (A : Matrix (Fin N) (Fin N) ℤ) : divisor A N = A.det.natAbs := by
  rw [divisor,top_ideal,norm_span]

theorem divisor_top_card [Fintype n] [DecidableEq n] (A : Matrix n n ℤ) :
    divisor A (Fintype.card n)=A.det.natAbs := by
  rw [divisor,top_ideal_card,norm_span]

/-- At every modulus, all k-minors vanish exactly when the determinant
ideal is contained in the kernel of reduction. -/
theorem all_minors_zero_iff_ideal_le_ker {S : Type*} [CommRing S]
    (f : R →+* S) (A : Matrix m n R) (k : ℕ) :
    (∀ (r : Fin k → m) (c : Fin k → n), ((A.map f).submatrix r c).det=0) ↔
      determinantalIdeal A k ≤ RingHom.ker f := by
  rw [ideal_le_iff]
  constructor <;> intro h r c
  · change f (A.submatrix r c).det=0
    rw [f.map_det]
    exact h r c
  · have hh := h r c
    change f (A.submatrix r c).det=0 at hh
    rwa [f.map_det] at hh

end InfoGeometry.Arithmetic.IntegralDeterminantalIdeal
