/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Physics.GeneralizedWeilBilinear
import Mathlib.Analysis.Matrix.PosDef

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Physics.MatrixWeilPositiveSemidefinite
open InfoGeometry.Physics.GeneralizedWeilBilinear Matrix
open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I]

def matrixForm (K : Matrix I I ℝ) : Form (I → ℝ) where
  toFun x :=
    { toFun := fun y => ∑ i, ∑ j, x i*K i j*y j
      map_add' := by
        intro y z
        simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
      map_smul' := by
        intro a y
        change (∑ i, ∑ j, x i*K i j*(a*y j))=a*(∑ i,∑ j,x i*K i j*y j)
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        simp only [mul_assoc, mul_left_comm] }
  map_add' := by
    intro x y
    apply LinearMap.ext
    intro z
    change (∑ i,∑ j,(x i+y i)*K i j*z j)=
      (∑ i,∑ j,x i*K i j*z j)+(∑ i,∑ j,y i*K i j*z j)
    simp only [add_mul,Finset.sum_add_distrib]
  map_smul' := by
    intro a x
    apply LinearMap.ext
    intro z
    change (∑ i,∑ j,(a*x i)*K i j*z j)=a*(∑ i,∑ j,x i*K i j*z j)
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring

omit [DecidableEq I] in
theorem matrixForm_eval (K : Matrix I I ℝ) (x y : I → ℝ) :
    matrixForm K x y=x ⬝ᵥ (K*ᵥ y) := by
  change (∑ i,∑ j,x i*K i j*y j)=_
  simp only [dotProduct,Matrix.mulVec,Finset.mul_sum,mul_assoc]

omit [DecidableEq I] in
theorem matrixForm_symmetric (K : Matrix I I ℝ) (hK : Kᵀ=K)
    (x y : I → ℝ) : matrixForm K x y=matrixForm K y x := by
  change (∑ i,∑ j,x i*K i j*y j)=(∑ i,∑ j,y i*K i j*x j)
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have h := congrArg (fun M : Matrix I I ℝ => M i j) hK
  change K j i=K i j at h
  rw [h]
  simp only [mul_left_comm, mul_comm]

def matrixAction (S : Matrix I I ℝ) : (I → ℝ) →ₗ[ℝ] (I → ℝ) where
  toFun := fun v => S*ᵥv
  map_add' := by
    intro v w
    funext i
    simp only [Matrix.mulVec,dotProduct,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' := by
    intro a v
    funext i
    change (∑ j,S i j*(a*v j))=a*(∑ j,S i j*v j)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring

theorem matrixAction_involutive (S : Matrix I I ℝ) (hS : S*S=1) (v : I → ℝ) :
    matrixAction S (matrixAction S v)=v := by
  change S*ᵥ(S*ᵥv)=v
  rw [Matrix.mulVec_mulVec,hS,Matrix.one_mulVec]

def coord (i : I) : I → ℝ := fun j => if j=i then 1 else 0

theorem coord_dot (i : I) (v : I → ℝ) : coord i ⬝ᵥ v=v i := by
  unfold coord dotProduct
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

theorem mulVec_coord (M : Matrix I I ℝ) (i j : I) : (M*ᵥcoord j) i=M i j := by
  unfold Matrix.mulVec dotProduct coord
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    simp [hk]
  · simp

/-- Coordinate form of the PSD result. No requirement that S be symmetric
or commute with K. -/
theorem matrix_twisted_psd_iff (K S : Matrix I I ℝ)
    (hK : Kᵀ=K) (hp : ∀ v : I → ℝ, 0 ≤ v ⬝ᵥ (K*ᵥv))
    (hS : S*S=1) :
    (∀ v : I → ℝ, 0 ≤ v ⬝ᵥ ((K*S)*ᵥv)) ↔ K*S=K := by
  have hn : ∀ v, 0 ≤ matrixForm K v v := by
    intro v
    rw [matrixForm_eval]
    exact hp v
  constructor
  · intro h
    have hh : ∀ v, 0 ≤ twistForm (matrixForm K) (matrixAction S) v := by
      intro v
      unfold twistForm
      rw [matrixForm_eval]
      change 0 ≤ v ⬝ᵥ (K*ᵥ(S*ᵥv))
      rw [Matrix.mulVec_mulVec]
      exact h v
    have he := (twisted_psd_iff_pair_invariance (matrixForm K)
      (matrixForm_symmetric K hK) hn (matrixAction S) (matrixAction_involutive S hS)).mp hh
    ext i j
    have ht := he (coord i) (coord j)
    simp only [matrixForm_eval] at ht
    change coord i ⬝ᵥ (K*ᵥ(S*ᵥcoord j))=coord i ⬝ᵥ (K*ᵥcoord j) at ht
    rw [Matrix.mulVec_mulVec,coord_dot,coord_dot,mulVec_coord,mulVec_coord] at ht
    exact ht
  · intro h v
    rw [h]
    exact hp v

/-- Native Mathlib predicate wrapper; for real matrices conjugation is
trivial. -/
theorem matrix_PosSemidef_twisted_iff (K S : Matrix I I ℝ)
    (hK : K.PosSemidef) (hS : S*S=1) :
    (∀ v : I → ℝ, 0 ≤ v ⬝ᵥ ((K*S)*ᵥv)) ↔ K*S=K := by
  have hs : Kᵀ=K := by
    have h := hK.1
    change Kᴴ=K at h
    simpa only [conjTranspose_eq_transpose_of_trivial] using h
  apply matrix_twisted_psd_iff K S hs _ hS
  intro v
  simpa using hK.dotProduct_mulVec_nonneg v

/-- Strict positivity kills every negative eigenspace of the twist. -/
theorem matrix_twisted_pd_iff (K S : Matrix I I ℝ)
    (hK : Kᵀ=K) (hp : ∀ v : I → ℝ, v≠0 → 0 < v ⬝ᵥ (K*ᵥv))
    (hS : S*S=1) :
    (∀ v : I → ℝ, 0 ≤ v ⬝ᵥ ((K*S)*ᵥv)) ↔ S=1 := by
  constructor
  · intro h
    have hs : ∀ v, 0 ≤ twistForm (matrixForm K) (matrixAction S) v := by
      intro v
      unfold twistForm
      rw [matrixForm_eval]
      change 0 ≤ v ⬝ᵥ (K*ᵥ(S*ᵥv))
      rw [Matrix.mulVec_mulVec]
      exact h v
    have hn : ∀ v, v≠0 → 0 < matrixForm K v v := by
      intro v hv
      rw [matrixForm_eval]
      exact hp v hv
    have he := (twisted_pd_iff_identity (matrixForm K) (matrixForm_symmetric K hK)
      hn (matrixAction S) (matrixAction_involutive S hS)).mp hs
    ext i j
    have hh := congrFun (he (coord j)) i
    change (S*ᵥcoord j) i=(coord j) i at hh
    rw [mulVec_coord] at hh
    simpa [coord,Matrix.one_apply] using hh
  · intro h v
    rw [h,mul_one]
    by_cases hz : v=0
    · simp [hz]
    · exact (hp v hz).le

end InfoGeometry.Physics.MatrixWeilPositiveSemidefinite
