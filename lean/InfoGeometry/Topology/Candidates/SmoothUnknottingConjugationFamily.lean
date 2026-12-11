/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Topology.FigureEightCharacterVariety
import Mathlib.Analysis.Complex.Polynomial.Basic

set_option autoImplicit false

namespace InfoGeometry.Topology.Candidates.SmoothUnknottingConjugationFamily

open Matrix Polynomial

noncomputable section

variable {K : Type*} [Field K]

theorem complex_bending_parameter_exists :
    ∃ c : ℂ, c ^ 2 - c + 1 = 0 := by
  have hdegX : (X : ℂ[X]).degree = 1 := degree_X
  have hdegX2 : (X ^ 2 : ℂ[X]).degree = 2 := by simp
  have hdegsub : (X ^ 2 - X : ℂ[X]).degree = 2 := by
    rw [degree_sub_eq_left_of_degree_lt (by rw [hdegX, hdegX2]; norm_num)]
    exact hdegX2
  have hlt : (1 : ℂ[X]).degree < (X ^ 2 - X : ℂ[X]).degree := by
    rw [hdegsub]
    simp
  have hdeg : 0 < (X ^ 2 - X + 1 : ℂ[X]).degree := by
    rw [degree_add_eq_left_of_degree_lt
      (p := (X ^ 2 - X : ℂ[X])) (q := (1 : ℂ[X])) hlt, hdegsub]
    norm_num
  obtain ⟨c, hc⟩ := Complex.exists_root (f := X ^ 2 - X + 1) hdeg
  refine ⟨c, ?_⟩
  simpa [IsRoot, eval_add, eval_sub, eval_pow] using hc

abbrev Mat₂ (K : Type*) [CommRing K] := Matrix (Fin 2) (Fin 2) K[X]

def matrix2 {R : Type*} [Zero R] (a b c d : R) : Matrix (Fin 2) (Fin 2) R :=
  fun i j => if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d)

def meridianB : Mat₂ K := matrix2 1 1 0 1

def meridianD (c : K) : Mat₂ K := matrix2 1 0 (C c) 1

def conjugator : Mat₂ K := matrix2 1 X 0 1

def conjugatorInv : Mat₂ K := matrix2 1 (-X) 0 1

def bentMeridianD (c : K) : Mat₂ K :=
  conjugator * meridianD c * conjugatorInv

theorem conjugator_mul_inverse :
    conjugator (K := K) * conjugatorInv (K := K) = (1 : Mat₂ K) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [conjugator, conjugatorInv, matrix2, Matrix.mul_apply, Fin.sum_univ_two]

theorem inverse_mul_conjugator :
    conjugatorInv (K := K) * conjugator (K := K) = (1 : Mat₂ K) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [conjugator, conjugatorInv, matrix2, Matrix.mul_apply, Fin.sum_univ_two]

theorem bentMeridianD_entries (c : K) :
    bentMeridianD c = matrix2 (1 + C c * X) (-(C c * X ^ 2)) (C c) (1 - C c * X) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [bentMeridianD, meridianD, conjugator, conjugatorInv,
      matrix2, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem meridianB_det : (meridianB (K := K)).det = 1 := by
  simp [meridianB, matrix2, Matrix.det_fin_two]

theorem meridianD_det (c : K) : (meridianD c).det = 1 := by
  simp [meridianD, matrix2, Matrix.det_fin_two]

theorem conjugator_det : (conjugator (K := K)).det = 1 := by
  simp [conjugator, matrix2, Matrix.det_fin_two]

theorem bentMeridianD_det (c : K) : (bentMeridianD c).det = 1 := by
  rw [bentMeridianD_entries]
  simp [matrix2, Matrix.det_fin_two]
  ring

theorem meridianB_trace : meridianB.trace = (2 : K[X]) := by
  simp [meridianB, matrix2, Matrix.trace_fin_two]
  ring

theorem bentMeridianD_trace (c : K) : (bentMeridianD c).trace = (2 : K[X]) := by
  rw [bentMeridianD_entries]
  simp [matrix2, Matrix.trace_fin_two]
  ring

theorem meridian_product_trace (c : K) :
    (meridianB * bentMeridianD c).trace = C (2 + c) := by
  rw [bentMeridianD_entries]
  simp [meridianB, matrix2, Matrix.mul_apply, Matrix.trace_fin_two, Fin.sum_univ_two]
  rw [map_ofNat C 2]
  ring

theorem meridianB_ne_bentMeridianD (c : K) (hc : c ^ 2 - c + 1 = 0) :
    meridianB ≠ bentMeridianD c := by
  have hc0 : c ≠ 0 := by
    intro h
    subst c
    norm_num at hc
  intro h
  have hentry := congrArg (fun M : Mat₂ K => M 1 0) h
  rw [bentMeridianD_entries] at hentry
  simp [meridianB, matrix2] at hentry
  exact hc0 (C.injective (by simpa using hentry.symm))

theorem bentMeridianD_entry_not_constant (c : K) (hc : c ^ 2 - c + 1 = 0) :
    ∀ a : K, (bentMeridianD c) 0 0 ≠ C a := by
  have hc0 : c ≠ 0 := by
    intro h
    subst c
    norm_num at hc
  intro a h
  rw [bentMeridianD_entries] at h
  simp only [matrix2] at h
  have hzero := congrArg (fun p : K[X] => p.eval 0) h
  have hone : (1 : K) = a := by
    simpa using hzero
  have honec := congrArg (fun p : K[X] => p.eval 1) h
  have hca : 1 + c = a := by
    simpa using honec
  have hc' : c = 0 := by linear_combination hca - hone
  exact hc0 hc'

theorem bent_pair_satisfies_figureEight_relation (c : K)
    (hc : c ^ 2 - c + 1 = 0) :
    meridianB * ((bentMeridianD c)⁻¹ * meridianB * bentMeridianD c * meridianB⁻¹) =
      ((bentMeridianD c)⁻¹ * meridianB * bentMeridianD c * meridianB⁻¹) *
        bentMeridianD c := by
  have hfactor :
      (C (2 + c) : K[X]) ^ 2 - C (2 + c) - 1 +
          (2 - C (2 + c)) * (2 : K[X]) ^ 2 = 0 := by
    rw [map_add, map_ofNat]
    have hcX : (C c : K[X]) ^ 2 - C c + 1 = 0 := by
      simpa using congrArg (C : K →+* K[X]) hc
    linear_combination hcX
  have hcomm := FigureEightCharacterVariety.commutator_eq
    meridianB (bentMeridianD c) (2 : K[X]) (C (2 + c)) meridianB_det
    (bentMeridianD_det c) meridianB_trace (bentMeridianD_trace c)
    (meridian_product_trace c)
  rw [hfactor] at hcomm
  exact sub_eq_zero.mp hcomm

end

end InfoGeometry.Topology.Candidates.SmoothUnknottingConjugationFamily
