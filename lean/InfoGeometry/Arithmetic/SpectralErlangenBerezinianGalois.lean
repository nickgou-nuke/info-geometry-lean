/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Spectral Erlangen Program: Galois Cavities, Clifford Polarization, and Berezinian

Formalizes in four self-contained sections:

1. **Real Clifford Triad `(J, ε, K = Jε)` and Chiral Spectral Reflection**:
   `paraComplex_sq_eq_one`, `paraComplex_anticomm_J`, and `chiral_grading_neg_eigenvalue`.
2. **Certified Resolvent & Graded Spectral Berezinian Calculus**:
   `det_ne_zero_of_mul_eq_one`, `hasDerivAt_finset_prod`, `exists_ne_of_perm_ne_one`,
   `hasDerivAt_det_one_add_smul`, `hasDerivAt_det_resolvent`, `spectralBerezinian`,
   `supertrace`, `hasDerivAt_spectralBerezinian`, `logDeriv_spectralBerezinian`, and
   `hasDerivAt_real_log_spectralBerezinian` over arbitrary `NontriviallyNormedField`s.
3. **Galois–Frobenius Artin Euler Factors & Fabry–Pérot Cavity Echoes**:
   `primeEchoLength`, `primeEchoLength_add`, `artinChar`, `hasDerivAt_det_one_sub_smul`,
   and `frobenius_fabryPerot_echo_trace`.
4. **Blaschke Wigner–Smith = Dirichlet Image Field & Certified Hilbert–Pólya GRH Criterion**:
   `blaschkeComplex`, `dirichletImageField`, `blaschke_unitary_on_criticalAxis`,
   `hasDerivAt_blaschkeComplex`, `wignerSmith_eq_dirichletImageField`,
   `passive_functionalEq_pair_iff_criticalLine`, `isHermitian_eigenvalue_im_eq_zero`, and
   `hilbertPolya_berezinian_criticalLine`.
5. **OpenGauss T16 Non-Commutativity Witnesses** in `Mat₂(ℂ)` and `Mat₂(ℝ)`.
-/

set_option autoImplicit false

open scoped BigOperators Matrix

namespace InfoGeometry.SpectralErlangen

noncomputable section

private lemma scalar_pencil_entry {𝕜 : Type*} [CommRing 𝕜] (a z z₀ h : 𝕜) :
    z * a - h = (z₀ * a - h) + (z - z₀) * a := by ring

private lemma scalar_sub_entry {𝕜 : Type*} [CommRing 𝕜] (a α α₀ f : 𝕜) :
    a - α * f = (a - α₀ * f) + (α - α₀) * (-f) := by ring

private lemma scalar_ber_quot {𝕜 : Type*} [Field 𝕜] (a b c d : 𝕜) (hb : b ≠ 0) :
    a / b * (c - d) = (a * c * b - a * (b * d)) / b ^ 2 := by
  field_simp [hb]

private lemma scalar_det_sub_mul {𝕜 : Type*} [CommRing 𝕜] (a b : 𝕜) :
    a * -b = -(a * b) := by ring

private lemma scalar_conj_mul_re (a b : ℝ) :
    a * a - (-b) * b = a ^ 2 + b ^ 2 := by ring

private lemma scalar_conj_mul_self (a b : ℂ) :
    star a * (a * b) = a * (star a * b) := by ring

private lemma scalar_conj_mul_re_comm (a b c : ℂ) :
    a * (b * c) = c * (b * a) := by ring

private lemma scalar_half_of_neg_sub_eq_zero (x : ℝ) (h : 2⁻¹ - x = 0) :
    x = 1 / 2 := by linarith

/-! ## 1. Real Clifford Triad `(J, ε, K = Jε)` and Chiral Spectral Reflection -/

/-- A complex structure `J² = -1` anticommuting with a grading involution `ε² = 1`
    generates a para-complex polarization `K = J * ε` satisfying `K² = 1`. -/
theorem paraComplex_sq_eq_one {A : Type*} [Ring A] (J ε : A)
    (hJ : J * J = -1) (hε : ε * ε = 1) (hJε : J * ε = -(ε * J)) :
    (J * ε) * (J * ε) = 1 := by
  have hεJ : ε * J = -(J * ε) := by rw [hJε, neg_neg]
  calc
    (J * ε) * (J * ε) = J * (ε * J) * ε := by noncomm_ring
    _ = -(J * (J * ε) * ε) := by rw [hεJ]; noncomm_ring
    _ = -((J * J) * (ε * ε)) := by noncomm_ring
    _ = 1 := by rw [hJ, hε]; noncomm_ring

theorem paraComplex_anticomm_J {A : Type*} [Ring A] (J ε : A)
    (hJ : J * J = -1) (hJε : J * ε = -(ε * J)) :
    J * (J * ε) = -((J * ε) * J) := by
  have hεJ : ε * J = -(J * ε) := by rw [hJε, neg_neg]
  calc
    J * (J * ε) = (J * J) * ε := by noncomm_ring
    _ = -ε := by rw [hJ]; noncomm_ring
    _ = ((J * J) * ε) := by rw [hJ]; noncomm_ring
    _ = -(J * (-(J * ε))) := by noncomm_ring
    _ = -((J * ε) * J) := by rw [← hεJ]; noncomm_ring

/-- Chiral grading symmetry: `H * ε = -(ε * H)` pairs eigenvalue `λ` with `-λ`. -/
theorem chiral_grading_neg_eigenvalue {𝕜 n : Type*} [CommRing 𝕜]
    [Fintype n] [DecidableEq n]
    (H ε : Matrix n n 𝕜) (v : n → 𝕜) (lam : 𝕜)
    (hanti : H * ε = -(ε * H)) (hv : H.mulVec v = lam • v) :
    H.mulVec (ε.mulVec v) = (-lam) • (ε.mulVec v) := by
  rw [Matrix.mulVec_mulVec, hanti, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec,
      hv, Matrix.mulVec_smul, neg_smul]

/-! ## 2. Certified Resolvent & Graded Spectral Berezinian Calculus (§5 Target) -/

/-- A certified right inverse `A * R = 1` automatically certifies `det A ≠ 0`. -/
lemma det_ne_zero_of_mul_eq_one
    {𝕜 n : Type*} [CommRing 𝕜] [Nontrivial 𝕜] [Fintype n] [DecidableEq n]
    {A R : Matrix n n 𝕜} (hAR : A * R = 1) :
    Matrix.det A ≠ 0 := by
  intro hzero
  have hmul : Matrix.det A * Matrix.det R = 1 := by
    rw [← Matrix.det_mul, hAR, Matrix.det_one]
  rw [hzero, zero_mul] at hmul
  exact zero_ne_one hmul

/-- Product rule for finite products over any `NontriviallyNormedField`. -/
lemma hasDerivAt_finset_prod {𝕜 ι : Type*} [NontriviallyNormedField 𝕜] [DecidableEq ι]
    (s : Finset ι) (f : ι → 𝕜 → 𝕜) (f' : ι → 𝕜) (x₀ : 𝕜)
    (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) x₀) :
    HasDerivAt (fun x => ∏ i ∈ s, f i x)
      (∑ i ∈ s, f' i * ∏ j ∈ s.erase i, f j x₀) x₀ := by
  induction s using Finset.induction_on with
  | empty =>
    simpa using hasDerivAt_const x₀ (1 : 𝕜)
  | @insert a s ha ih =>
    have hfa : HasDerivAt (f a) (f' a) x₀ := hf a (Finset.mem_insert_self a s)
    have hfs := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hmul := hfa.mul hfs
    have hfun : (fun x => ∏ i ∈ insert a s, f i x) =
        (fun x => f a x * ∏ i ∈ s, f i x) := by
      ext x; exact Finset.prod_insert ha
    rw [hfun]
    convert hmul using 1
    have hsum :
        (∑ i ∈ s, f' i * ∏ j ∈ (insert a s).erase i, f j x₀) =
          f a x₀ * ∑ i ∈ s, f' i * ∏ j ∈ s.erase i, f j x₀ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hne : i ≠ a := ne_of_mem_of_not_mem hi ha
      have herase : (insert a s).erase i = insert a (s.erase i) := by
        ext x
        simp only [Finset.mem_erase, Finset.mem_insert]
        constructor
        · rintro ⟨hxi, rfl | hxs⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hxi, hxs⟩
        · rintro (rfl | ⟨hxi, hxs⟩)
          · exact ⟨hne.symm, Or.inl rfl⟩
          · exact ⟨hxi, Or.inr hxs⟩
      have hnotmem : a ∉ s.erase i := fun h => ha (Finset.mem_of_mem_erase h)
      rw [herase, Finset.prod_insert hnotmem]
      ring
    rw [Finset.sum_insert ha, Finset.erase_insert ha, hsum]

/-- Any non-identity permutation moves at least two points, hence moves some `j ≠ i`. -/
lemma exists_ne_of_perm_ne_one {n : Type*} [Fintype n] [DecidableEq n]
    {σ : Equiv.Perm n} (hσ : σ ≠ 1) (i : n) :
    ∃ j ∈ (Finset.univ : Finset n).erase i, σ j ≠ j := by
  by_contra h
  push Not at h
  apply hσ
  ext x
  simp only [Equiv.Perm.one_apply]
  by_cases hxi : x = i
  · subst hxi
    by_contra hne
    have hmem : σ x ∈ (Finset.univ : Finset n).erase x :=
      Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
    exact hne (σ.injective (h (σ x) hmem))
  · exact h x (Finset.mem_erase.mpr ⟨hxi, Finset.mem_univ _⟩)

/-- Derivative of `t ↦ det(I + t R)` at `t = 0` is `Tr(R)`. -/
theorem hasDerivAt_det_one_add_smul
    {𝕜 n : Type*} [NontriviallyNormedField 𝕜] [Fintype n] [DecidableEq n]
    (R : Matrix n n 𝕜) :
    HasDerivAt (fun t : 𝕜 => Matrix.det (1 + t • R)) (Matrix.trace R) 0 := by
  have hfun :
      (fun t : 𝕜 => Matrix.det (1 + t • R)) =
        fun t : 𝕜 => ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm n)),
          ((Equiv.Perm.sign σ : ℤ) : 𝕜) *
            ∏ i ∈ (Finset.univ : Finset n), ((1 : Matrix n n 𝕜) (σ i) i + t * R (σ i) i) := by
    ext t
    simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [hfun]
  have hterm :
      ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm n)),
        HasDerivAt
          (fun t : 𝕜 => ((Equiv.Perm.sign σ : ℤ) : 𝕜) *
            ∏ i ∈ (Finset.univ : Finset n), ((1 : Matrix n n 𝕜) (σ i) i + t * R (σ i) i))
          (((Equiv.Perm.sign σ : ℤ) : 𝕜) *
            ∑ i ∈ (Finset.univ : Finset n),
              R (σ i) i * ∏ j ∈ (Finset.univ : Finset n).erase i, (1 : Matrix n n 𝕜) (σ j) j)
          0 := by
    intro σ _
    refine HasDerivAt.const_mul _ ?_
    have hprod :=
      hasDerivAt_finset_prod (Finset.univ : Finset n)
        (fun i t => (1 : Matrix n n 𝕜) (σ i) i + t * R (σ i) i)
        (fun i => R (σ i) i) 0
        (fun i _ => by
          simpa using ((hasDerivAt_id (0 : 𝕜)).mul_const (R (σ i) i)).const_add
            ((1 : Matrix n n 𝕜) (σ i) i))
    simpa using hprod
  convert HasDerivAt.fun_sum hterm using 1
  rw [Finset.sum_eq_single (1 : Equiv.Perm n)]
  · simp only [map_one, Units.val_one, Int.cast_one, one_mul, Matrix.trace, Matrix.diag]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hp : (∏ j ∈ (Finset.univ : Finset n).erase i, (1 : Matrix n n 𝕜) ((1 : Equiv.Perm n) j) j) = 1 :=
      Finset.prod_eq_one fun j _ => Matrix.one_apply_eq j
    rw [hp, mul_one]
    rfl
  · intro σ _ hσ
    suffices hzero :
        (∑ i ∈ (Finset.univ : Finset n),
          R (σ i) i * ∏ j ∈ (Finset.univ : Finset n).erase i, (1 : Matrix n n 𝕜) (σ j) j) = 0 by
      rw [hzero, mul_zero]
    refine Finset.sum_eq_zero fun i _ => ?_
    obtain ⟨j, hjmem, hjne⟩ := exists_ne_of_perm_ne_one hσ i
    have hpzero :
        (∏ k ∈ (Finset.univ : Finset n).erase i, (1 : Matrix n n 𝕜) (σ k) k) = 0 :=
      Finset.prod_eq_zero hjmem (Matrix.one_apply_ne hjne)
    rw [hpzero, mul_zero]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ _))

/-- Certified Jacobi–Resolvent Theorem: if `(z₀ I - H) * R = I`, then
    `d/dz det(zI - H)|_{z₀} = det(z₀ I - H) * Tr(R)`. -/
theorem hasDerivAt_det_resolvent
    {𝕜 n : Type*} [NontriviallyNormedField 𝕜] [Fintype n] [DecidableEq n]
    (H R : Matrix n n 𝕜) (z₀ : 𝕜)
    (hR : (z₀ • (1 : Matrix n n 𝕜) - H) * R = 1) :
    HasDerivAt (fun z : 𝕜 => Matrix.det (z • (1 : Matrix n n 𝕜) - H))
      (Matrix.det (z₀ • (1 : Matrix n n 𝕜) - H) * Matrix.trace R) z₀ := by
  have hfac :
      (fun z : 𝕜 => Matrix.det (z • (1 : Matrix n n 𝕜) - H)) =
        fun z : 𝕜 => Matrix.det (z₀ • (1 : Matrix n n 𝕜) - H) *
          Matrix.det (1 + (z - z₀) • R) := by
    ext z
    rw [← Matrix.det_mul]
    congr 1
    rw [mul_add, mul_one, Matrix.mul_smul, hR]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    exact scalar_pencil_entry _ _ _ _
  rw [hfac]
  have hsub : HasDerivAt (fun z : 𝕜 => z - z₀) 1 z₀ := by
    simpa using (hasDerivAt_id z₀).sub_const z₀
  have hg : HasDerivAt (fun t : 𝕜 => Matrix.det (1 + t • R)) (Matrix.trace R) (z₀ - z₀) := by
    simpa [sub_self] using hasDerivAt_det_one_add_smul R
  have hcomp : HasDerivAt (fun z : 𝕜 => Matrix.det (1 + (z - z₀) • R)) (Matrix.trace R) z₀ := by
    have hc := (hasDerivAt_det_one_add_smul R).comp_of_eq z₀ (h := fun z : 𝕜 => z - z₀) hsub (sub_self z₀).symm
    exact hc.congr_deriv (mul_one _)
  exact hcomp.const_mul (Matrix.det (z₀ • (1 : Matrix n n 𝕜) - H))

/-- Spectral Berezinian `Ber(zI - H) = det(zI - H₀) / det(zI - H₁)`. -/
def spectralBerezinian {𝕜 n₀ n₁ : Type*} [Field 𝕜]
    [Fintype n₀] [DecidableEq n₀] [Fintype n₁] [DecidableEq n₁]
    (H₀ : Matrix n₀ n₀ 𝕜) (H₁ : Matrix n₁ n₁ 𝕜) (z : 𝕜) : 𝕜 :=
  Matrix.det (z • (1 : Matrix n₀ n₀ 𝕜) - H₀) /
    Matrix.det (z • (1 : Matrix n₁ n₁ 𝕜) - H₁)

/-- Graded supertrace `Str(R₀ ⊕ R₁) = Tr(R₀) - Tr(R₁)`. -/
def supertrace {𝕜 n₀ n₁ : Type*} [AddCommGroup 𝕜] [Fintype n₀] [Fintype n₁]
    (R₀ : Matrix n₀ n₀ 𝕜) (R₁ : Matrix n₁ n₁ 𝕜) : 𝕜 :=
  Matrix.trace R₀ - Matrix.trace R₁

/-- Graded Spectral Berezinian Derivative Theorem with certified sector resolvents. -/
theorem hasDerivAt_spectralBerezinian
    {𝕜 n₀ n₁ : Type*} [NontriviallyNormedField 𝕜]
    [Fintype n₀] [DecidableEq n₀] [Fintype n₁] [DecidableEq n₁]
    (H₀ R₀ : Matrix n₀ n₀ 𝕜) (H₁ R₁ : Matrix n₁ n₁ 𝕜) (z₀ : 𝕜)
    (hR₀ : (z₀ • (1 : Matrix n₀ n₀ 𝕜) - H₀) * R₀ = 1)
    (hR₁ : (z₀ • (1 : Matrix n₁ n₁ 𝕜) - H₁) * R₁ = 1) :
    HasDerivAt (spectralBerezinian H₀ H₁)
      (spectralBerezinian H₀ H₁ z₀ * supertrace R₀ R₁) z₀ := by
  have hd₀ := hasDerivAt_det_resolvent H₀ R₀ z₀ hR₀
  have hd₁ := hasDerivAt_det_resolvent H₁ R₁ z₀ hR₁
  have hne₁ : Matrix.det (z₀ • (1 : Matrix n₁ n₁ 𝕜) - H₁) ≠ 0 :=
    det_ne_zero_of_mul_eq_one hR₁
  have hdiv := hd₀.div hd₁ hne₁
  refine hdiv.congr_deriv ?_
  unfold spectralBerezinian supertrace
  exact (scalar_ber_quot _ _ _ _ hne₁).symm

/-- Branch-cut-free logarithmic derivative over `ℝ` and `ℂ`:
    `(d/dz Ber(zI - H)) / Ber(zI - H) = Str((zI - H)⁻¹)`. -/
theorem logDeriv_spectralBerezinian
    {𝕜 n₀ n₁ : Type*} [NontriviallyNormedField 𝕜]
    [Fintype n₀] [DecidableEq n₀] [Fintype n₁] [DecidableEq n₁]
    (H₀ R₀ : Matrix n₀ n₀ 𝕜) (H₁ R₁ : Matrix n₁ n₁ 𝕜) (z₀ : 𝕜)
    (hR₀ : (z₀ • (1 : Matrix n₀ n₀ 𝕜) - H₀) * R₀ = 1)
    (hR₁ : (z₀ • (1 : Matrix n₁ n₁ 𝕜) - H₁) * R₁ = 1) :
    deriv (spectralBerezinian H₀ H₁) z₀ / spectralBerezinian H₀ H₁ z₀ =
      supertrace R₀ R₁ := by
  have hBer_ne : spectralBerezinian H₀ H₁ z₀ ≠ 0 :=
    div_ne_zero (det_ne_zero_of_mul_eq_one hR₀) (det_ne_zero_of_mul_eq_one hR₁)
  rw [(hasDerivAt_spectralBerezinian H₀ R₀ H₁ R₁ z₀ hR₀ hR₁).deriv]
  exact mul_div_cancel_left₀ (supertrace R₀ R₁) hBer_ne

/-- Real logarithm form: `d/dx log |Ber(xI - H)| = Str((xI - H)⁻¹)`. -/
theorem hasDerivAt_real_log_spectralBerezinian
    {n₀ n₁ : Type*} [Fintype n₀] [DecidableEq n₀] [Fintype n₁] [DecidableEq n₁]
    (H₀ R₀ : Matrix n₀ n₀ ℝ) (H₁ R₁ : Matrix n₁ n₁ ℝ) (x₀ : ℝ)
    (hR₀ : (x₀ • (1 : Matrix n₀ n₀ ℝ) - H₀) * R₀ = 1)
    (hR₁ : (x₀ • (1 : Matrix n₁ n₁ ℝ) - H₁) * R₁ = 1) :
    HasDerivAt (fun x : ℝ => Real.log (spectralBerezinian H₀ H₁ x))
      (supertrace R₀ R₁) x₀ := by
  have hBer_ne : spectralBerezinian H₀ H₁ x₀ ≠ 0 :=
    div_ne_zero (det_ne_zero_of_mul_eq_one hR₀) (det_ne_zero_of_mul_eq_one hR₁)
  have hcomp :=
    (Real.hasDerivAt_log hBer_ne).comp x₀
      (hasDerivAt_spectralBerezinian H₀ R₀ H₁ R₁ x₀ hR₀ hR₁)
  exact hcomp.congr_deriv (inv_mul_cancel_left₀ hBer_ne (supertrace R₀ R₁))

/-! ## 3. Galois–Frobenius Artin Euler Factors & Fabry–Pérot Cavity Echoes -/

/-- Prime-power acoustic cavity length `ℓ_{p, m} = m log p`. -/
def primeEchoLength (p m : ℕ) : ℝ := (m : ℝ) * Real.log (p : ℝ)

theorem primeEchoLength_add (p m₁ m₂ : ℕ) :
    primeEchoLength p (m₁ + m₂) = primeEchoLength p m₁ + primeEchoLength p m₂ := by
  unfold primeEchoLength; push_cast; ring

/-- Artin character `χ_ρ(g) = Tr(ρ(g))` of a Galois representation `ρ : G →* Matrix d d 𝕜`. -/
def artinChar {G 𝕜 d : Type*} [Monoid G] [CommRing 𝕜] [Fintype d] [DecidableEq d]
    (ρ : G →* Matrix d d 𝕜) (g : G) : 𝕜 :=
  Matrix.trace (ρ g)

/-- Local Artin Euler-factor derivative: if `(I - α₀ F) * Q = I`, then
    `d/dα det(I - α F)|_{α₀} = -det(I - α₀ F) * Tr(F Q)`. -/
theorem hasDerivAt_det_one_sub_smul
    {𝕜 d : Type*} [NontriviallyNormedField 𝕜] [Fintype d] [DecidableEq d]
    (F Q : Matrix d d 𝕜) (α₀ : 𝕜)
    (hQ : ((1 : Matrix d d 𝕜) - α₀ • F) * Q = 1) :
    HasDerivAt (fun α : 𝕜 => Matrix.det ((1 : Matrix d d 𝕜) - α • F))
      (-Matrix.det ((1 : Matrix d d 𝕜) - α₀ • F) * Matrix.trace (F * Q)) α₀ := by
  have hcomm : ((1 : Matrix d d 𝕜) - α₀ • F) * F = F * ((1 : Matrix d d 𝕜) - α₀ • F) := by
    rw [sub_mul, one_mul, mul_sub, mul_one, Matrix.smul_mul, Matrix.mul_smul]
  have hFQ : ((1 : Matrix d d 𝕜) - α₀ • F) * (F * Q) = F := by
    rw [← mul_assoc, hcomm, mul_assoc, hQ, mul_one]
  have hfac :
      (fun α : 𝕜 => Matrix.det ((1 : Matrix d d 𝕜) - α • F)) =
        fun α : 𝕜 => Matrix.det ((1 : Matrix d d 𝕜) - α₀ • F) *
          Matrix.det (1 + (α - α₀) • (-(F * Q))) := by
    ext α
    rw [← Matrix.det_mul]
    congr 1
    rw [mul_add, mul_one, Matrix.mul_smul, mul_neg, hFQ]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply,
      smul_eq_mul]
    exact scalar_sub_entry _ _ _ _
  rw [hfac]
  have hsub : HasDerivAt (fun α : 𝕜 => α - α₀) 1 α₀ := by
    simpa using (hasDerivAt_id α₀).sub_const α₀
  have hg : HasDerivAt (fun t : 𝕜 => Matrix.det (1 + t • (-(F * Q))))
      (Matrix.trace (-(F * Q))) (α₀ - α₀) := by
    simpa [sub_self] using hasDerivAt_det_one_add_smul (-(F * Q))
  have hcomp :
      HasDerivAt (fun α : 𝕜 => Matrix.det (1 + (α - α₀) • (-(F * Q))))
        (-Matrix.trace (F * Q)) α₀ := by
    have hc := (hasDerivAt_det_one_add_smul (-(F * Q))).comp_of_eq α₀
      (h := fun α : 𝕜 => α - α₀) hsub (sub_self α₀).symm
    exact hc.congr_deriv (by rw [Matrix.trace_neg, mul_one])
  refine (hcomp.const_mul (Matrix.det ((1 : Matrix d d 𝕜) - α₀ • F))).congr_deriv ?_
  rw [neg_mul, mul_neg]

lemma geom_sum_mul_one_sub {R : Type*} [Ring R] (T : R) (M : ℕ) :
    (∑ m ∈ Finset.range M, T ^ m) * (1 - T) = 1 - T ^ M := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, add_mul, ih, mul_sub, mul_one, ← pow_succ]
    abel

lemma trace_finset_sum {𝕜 d ι : Type*} [AddCommMonoid 𝕜] [Fintype d] [DecidableEq ι]
    (s : Finset ι) (f : ι → Matrix d d 𝕜) :
    Matrix.trace (∑ m ∈ s, f m) = ∑ m ∈ s, Matrix.trace (f m) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Matrix.trace_add, ih, Finset.sum_insert ha]

lemma smul_matrix_pow {𝕜 d : Type*} [CommRing 𝕜] [Fintype d] [DecidableEq d]
    (α : 𝕜) (A : Matrix d d 𝕜) (k : ℕ) :
    (α • A) ^ k = (α ^ k) • (A ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, pow_succ, pow_succ, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

/-- Multi-channel Galois–Frobenius Fabry–Pérot Echo Expansion:
    for `T = α • ρ(Frob_p)` with certified cavity inverse `(I - T) Q = I`,
    `Tr(T Q)` decomposes into `M` Frobenius character echoes plus exact remainder. -/
theorem frobenius_fabryPerot_echo_trace
    {G 𝕜 d : Type*} [Monoid G] [CommRing 𝕜] [Fintype d] [DecidableEq d]
    (ρ : G →* Matrix d d 𝕜) (frob : G) (α : 𝕜) (Q : Matrix d d 𝕜)
    (hQ : ((1 : Matrix d d 𝕜) - α • ρ frob) * Q = 1) (M : ℕ) :
    Matrix.trace ((α • ρ frob) * Q) =
      (∑ m ∈ Finset.range M, α ^ (m + 1) * artinChar ρ (frob ^ (m + 1))) +
        Matrix.trace (((α • ρ frob) ^ (M + 1)) * Q) := by
  let T : Matrix d d 𝕜 := α • ρ frob
  have h1 : (∑ m ∈ Finset.range M, T ^ m) = (1 - T ^ M) * Q := by
    calc
      (∑ m ∈ Finset.range M, T ^ m)
          = (∑ m ∈ Finset.range M, T ^ m) * ((1 - T) * Q) := by rw [hQ, mul_one]
      _ = ((∑ m ∈ Finset.range M, T ^ m) * (1 - T)) * Q := by rw [mul_assoc]
      _ = (1 - T ^ M) * Q := by rw [geom_sum_mul_one_sub]
  have h2 : T * (∑ m ∈ Finset.range M, T ^ m) = ∑ m ∈ Finset.range M, T ^ (m + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => by rw [← pow_succ']
  have hgeom : T * Q = (∑ m ∈ Finset.range M, T ^ (m + 1)) + T ^ (M + 1) * Q := by
    calc
      T * Q = T * ((1 - T ^ M) * Q) + T ^ (M + 1) * Q := by
        rw [sub_mul, one_mul, mul_sub, pow_succ', mul_assoc]; abel
      _ = (∑ m ∈ Finset.range M, T ^ (m + 1)) + T ^ (M + 1) * Q := by rw [← h1, h2]
  change Matrix.trace (T * Q) = _ + Matrix.trace (T ^ (M + 1) * Q)
  rw [hgeom, Matrix.trace_add, trace_finset_sum]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  dsimp only [T]
  rw [smul_matrix_pow, ← map_pow ρ frob (m + 1), Matrix.trace_smul, smul_eq_mul]
  rfl

/-! ## 4. Blaschke Wigner–Smith = Dirichlet Image Field & Hilbert–Pólya GRH Criterion -/

/-- Single-resonance Blaschke reflection factor across the critical axis (`η₀ = σ₀ - 1/2`). -/
def blaschkeComplex (γ₀ η₀ : ℝ) (z : ℂ) : ℂ :=
  ((z - (γ₀ : ℂ)) - Complex.I * (η₀ : ℂ)) /
    ((z - (γ₀ : ℂ)) + Complex.I * (η₀ : ℂ))

/-- Perpendicular Dirichlet image-charge electric field / Wigner–Smith phase-delay density. -/
def dirichletImageField (γ₀ η₀ k : ℝ) : ℝ :=
  (2 * η₀) / ((k - γ₀) ^ 2 + η₀ ^ 2)

lemma blaschke_denom_ne_zero (γ₀ η₀ k : ℝ) (hη : η₀ ≠ 0) :
    ((k : ℂ) - (γ₀ : ℂ)) + Complex.I * (η₀ : ℂ) ≠ 0 := by
  intro h
  apply hη
  have him := congr_arg Complex.im h
  simpa using him

/-- Lossless total internal reflection `b*(k) b(k) = 1` along the critical axis `k ∈ ℝ`. -/
theorem blaschke_unitary_on_criticalAxis (γ₀ η₀ k : ℝ) (hη : η₀ ≠ 0) :
    star (blaschkeComplex γ₀ η₀ (k : ℂ)) * blaschkeComplex γ₀ η₀ (k : ℂ) = 1 := by
  have hpos := blaschke_denom_ne_zero γ₀ η₀ k hη
  have hneg : ((k : ℂ) - (γ₀ : ℂ)) - Complex.I * (η₀ : ℂ) ≠ 0 := by
    simpa [sub_eq_add_neg, mul_neg] using blaschke_denom_ne_zero γ₀ (-η₀) k (neg_ne_zero.mpr hη)
  unfold blaschkeComplex
  have hsn : star (((k : ℂ) - (γ₀ : ℂ)) - Complex.I * (η₀ : ℂ)) =
      ((k : ℂ) - (γ₀ : ℂ)) + Complex.I * (η₀ : ℂ) := by simp
  have hsd : star (((k : ℂ) - (γ₀ : ℂ)) + Complex.I * (η₀ : ℂ)) =
      ((k : ℂ) - (γ₀ : ℂ)) - Complex.I * (η₀ : ℂ) := by simp [sub_eq_add_neg]
  rw [star_div₀, hsn, hsd]
  field_simp [hpos, hneg]

theorem hasDerivAt_blaschkeComplex (γ₀ η₀ k : ℝ) (hη : η₀ ≠ 0) :
    HasDerivAt (blaschkeComplex γ₀ η₀)
      ((2 * Complex.I * (η₀ : ℂ)) / (((k : ℂ) - (γ₀ : ℂ)) + Complex.I * (η₀ : ℂ)) ^ 2)
      (k : ℂ) := by
  have hpos := blaschke_denom_ne_zero γ₀ η₀ k hη
  have hnum : HasDerivAt (fun z : ℂ => (z - (γ₀ : ℂ)) - Complex.I * (η₀ : ℂ)) 1 (k : ℂ) := by
    simpa using ((hasDerivAt_id (k : ℂ)).sub_const (γ₀ : ℂ)).sub_const (Complex.I * (η₀ : ℂ))
  have hden : HasDerivAt (fun z : ℂ => (z - (γ₀ : ℂ)) + Complex.I * (η₀ : ℂ)) 1 (k : ℂ) := by
    simpa using ((hasDerivAt_id (k : ℂ)).sub_const (γ₀ : ℂ)).add_const (Complex.I * (η₀ : ℂ))
  exact (hnum.div hden hpos).congr_deriv (by ring)

/-- Wigner–Smith time-delay density `-i b'(k)/b(k)` equals the Dirichlet image-charge field. -/
theorem wignerSmith_eq_dirichletImageField (γ₀ η₀ k : ℝ) (hη : η₀ ≠ 0) :
    -Complex.I * (deriv (blaschkeComplex γ₀ η₀) (k : ℂ) / blaschkeComplex γ₀ η₀ (k : ℂ)) =
      (dirichletImageField γ₀ η₀ k : ℂ) := by
  have hpos := blaschke_denom_ne_zero γ₀ η₀ k hη
  have hneg : ((k : ℂ) - (γ₀ : ℂ)) - Complex.I * (η₀ : ℂ) ≠ 0 := by
    simpa [sub_eq_add_neg, mul_neg] using blaschke_denom_ne_zero γ₀ (-η₀) k (neg_ne_zero.mpr hη)
  rw [(hasDerivAt_blaschkeComplex γ₀ η₀ k hη).deriv]
  unfold blaschkeComplex dirichletImageField
  push_cast
  have hfac :
      ((k : ℂ) - (γ₀ : ℂ)) ^ 2 + (η₀ : ℂ) ^ 2 =
        (((k : ℂ) - (γ₀ : ℂ)) + Complex.I * (η₀ : ℂ)) *
          (((k : ℂ) - (γ₀ : ℂ)) - Complex.I * (η₀ : ℂ)) := by
    calc
      ((k : ℂ) - (γ₀ : ℂ)) ^ 2 + (η₀ : ℂ) ^ 2
          = ((k : ℂ) - (γ₀ : ℂ)) ^ 2 - (Complex.I ^ 2) * (η₀ : ℂ) ^ 2 := by
            rw [Complex.I_sq]; ring
      _ = _ := by ring
  rw [hfac]
  field_simp [hpos, hneg]
  rw [Complex.I_sq]
  ring

/-- Causal Wigner–Smith passivity on a functional-equation zero pair `(σ₀, 1 - σ₀)`
    holds if and only if the zero lies on the critical line `σ₀ = 1/2`. -/
theorem passive_functionalEq_pair_iff_criticalLine (γ₀ σ₀ k : ℝ) :
    (0 ≤ dirichletImageField γ₀ (σ₀ - 1 / 2) k ∧
      0 ≤ dirichletImageField γ₀ ((1 - σ₀) - 1 / 2) k) ↔ σ₀ = 1 / 2 := by
  constructor
  · rintro ⟨h₁, h₂⟩
    by_contra hne
    have hη : σ₀ - 1 / 2 ≠ 0 := sub_ne_zero.mpr hne
    have hD : 0 < (k - γ₀) ^ 2 + (σ₀ - 1 / 2) ^ 2 :=
      add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hη)
    unfold dirichletImageField at h₁ h₂
    have hsym : (1 - σ₀) - 1 / 2 = -(σ₀ - 1 / 2) := by ring
    rw [hsym, neg_sq] at h₂
    have hp₁ : 0 ≤ 2 * (σ₀ - 1 / 2) := by
      have hm := mul_nonneg h₁ (le_of_lt hD)
      rwa [div_mul_cancel₀ _ (ne_of_gt hD)] at hm
    have hp₂ : 0 ≤ 2 * -(σ₀ - 1 / 2) := by
      have hm := mul_nonneg h₂ (le_of_lt hD)
      rwa [div_mul_cancel₀ _ (ne_of_gt hD)] at hm
    exact hη (by linarith)
  · rintro rfl
    unfold dirichletImageField
    norm_num

lemma complex_re_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℂ) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Complex.add_re, ih, Finset.sum_insert ha]

/-- Every eigenvalue of a Hermitian matrix `H = Hᴴ` is purely real (`z.im = 0`). -/
theorem isHermitian_eigenvalue_im_eq_zero
    {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian)
    {z : ℂ} {v : n → ℂ} (hv : v ≠ 0) (heig : H.mulVec v = z • v) :
    z.im = 0 := by
  let normSqV : ℂ := ∑ i : n, star (v i) * v i
  have hquad : ∑ i : n, star (v i) * (H.mulVec v) i = z * normSqV := by
    rw [heig]
    simp only [Pi.smul_apply, smul_eq_mul, normSqV, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm (star (v i)) z (v i)
  have hconj : star (∑ i : n, star (v i) * (H.mulVec v) i) =
      ∑ j : n, star (v j) * (H.mulVec v) j := by
    have hL : (∑ i : n, star (v i) * (H.mulVec v) i) =
        ∑ i : n, ∑ j : n, (starRingEnd ℂ) (v i) * (H i j * v j) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      change (starRingEnd ℂ) (v i) * (∑ j : n, H i j * v j) = _
      exact Finset.mul_sum _ _ _
    have hR : (∑ j : n, star (v j) * (H.mulVec v) j) =
        ∑ j : n, ∑ i : n, (starRingEnd ℂ) (v j) * (H j i * v i) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      change (starRingEnd ℂ) (v j) * (∑ i : n, H j i * v i) = _
      exact Finset.mul_sum _ _ _
    rw [hL]
    change (starRingEnd ℂ) (∑ i : n, ∑ j : n, (starRingEnd ℂ) (v i) * (H i j * v j)) = _
    simp only [map_sum, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    have hij : (starRingEnd ℂ) (H i j) = H j i := by
      simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hH.eq j) i
    rw [hij]
    exact scalar_conj_mul_re_comm _ _ _
  have hnorm_self : star normSqV = normSqV := by
    change (starRingEnd ℂ) (∑ i : n, (starRingEnd ℂ) (v i) * v i) =
      ∑ i : n, (starRingEnd ℂ) (v i) * v i
    simp only [map_sum, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hzz : star z * normSqV = z * normSqV := by
    calc
      star z * normSqV = star (z * normSqV) := by rw [star_mul, hnorm_self, mul_comm]
      _ = star (∑ i : n, star (v i) * (H.mulVec v) i) := by rw [hquad]
      _ = ∑ i : n, star (v i) * (H.mulVec v) i := hconj
      _ = z * normSqV := hquad
  have hnorm_ne : normSqV ≠ 0 := by
    obtain ⟨i₀, hi₀⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.mp hv
    intro hzero
    have hre : normSqV.re = 0 := by rw [hzero]; simp
    have hsum_re : normSqV.re = ∑ i : n, ((v i).re ^ 2 + (v i).im ^ 2) := by
      dsimp only [normSqV]
      rw [complex_re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      change ((starRingEnd ℂ) (v i) * v i).re = _
      rw [Complex.mul_re, Complex.conj_re, Complex.conj_im]
      exact scalar_conj_mul_re _ _
    have hnn : ∀ i ∈ (Finset.univ : Finset n), 0 ≤ (v i).re ^ 2 + (v i).im ^ 2 :=
      fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hi₀_zero : (v i₀).re ^ 2 + (v i₀).im ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hnn).mp (hsum_re.symm.trans hre) i₀ (Finset.mem_univ i₀)
    have hre0 : (v i₀).re = 0 := by nlinarith [sq_nonneg (v i₀).re, sq_nonneg (v i₀).im]
    have him0 : (v i₀).im = 0 := by nlinarith [sq_nonneg (v i₀).re, sq_nonneg (v i₀).im]
    exact hi₀ (Complex.ext hre0 him0)
  have hstar_eq : star z = z := mul_right_cancel₀ hnorm_ne hzz
  have him_eq : (star z).im = z.im := congr_arg Complex.im hstar_eq
  simp at him_eq
  linarith

/-- Certified Hilbert–Pólya Berezinian Criterion for RH / Artin GRH:
    if `H₀` is Hermitian and `R₁` is a certified odd-sector resolvent at `z(s) = -i(s - 1/2)`
    (excluding ghost pole cancellation), every zero of `Ber(z(s)I - H)` satisfies `Re(s) = 1/2`. -/
theorem hilbertPolya_berezinian_criticalLine
    {n₀ n₁ : Type*} [Fintype n₀] [DecidableEq n₀] [Fintype n₁] [DecidableEq n₁]
    {H₀ : Matrix n₀ n₀ ℂ} (hH₀ : H₀.IsHermitian)
    (H₁ R₁ : Matrix n₁ n₁ ℂ) (s : ℂ)
    (hR₁ : ((-Complex.I * (s - 1 / 2)) • (1 : Matrix n₁ n₁ ℂ) - H₁) * R₁ = 1)
    (hzero : spectralBerezinian H₀ H₁ (-Complex.I * (s - 1 / 2)) = 0) :
    s.re = 1 / 2 := by
  let z : ℂ := -Complex.I * (s - 1 / 2)
  have hne₁ : Matrix.det (z • (1 : Matrix n₁ n₁ ℂ) - H₁) ≠ 0 :=
    det_ne_zero_of_mul_eq_one hR₁
  have hdet₀ : Matrix.det (z • (1 : Matrix n₀ n₀ ℂ) - H₀) = 0 := by
    unfold spectralBerezinian at hzero
    exact (div_eq_zero_iff.mp hzero).resolve_right hne₁
  obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet₀
  have heig : H₀.mulVec v = z • v := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hv_ker
    exact (sub_eq_zero.mp hv_ker).symm
  have him : z.im = 0 := isHermitian_eigenvalue_im_eq_zero hH₀ hv_ne heig
  dsimp only [z] at him
  simp at him
  exact scalar_half_of_neg_sub_eq_zero s.re him

/-! ## 5. OpenGauss T16 Non-Commutativity Witnesses -/

/-- Concrete non-commuting witness in `Mat₂(ℂ)` (OpenGauss T16). -/
def sebgMatCE1 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]

/-- Concrete non-commuting witness in `Mat₂(ℂ)` (OpenGauss T16). -/
def sebgMatCE2 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]

theorem sebg_mat2C_noncomm_witness :
    sebgMatCE1 * sebgMatCE2 ≠ sebgMatCE2 * sebgMatCE1 := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [sebgMatCE1, sebgMatCE2, Matrix.mul_apply, Fin.sum_univ_two] at h01

/-- Concrete non-commuting witness in `Mat₂(ℝ)` (OpenGauss T16). -/
def sebgMatRE1 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]

/-- Concrete non-commuting witness in `Mat₂(ℝ)` (OpenGauss T16). -/
def sebgMatRE2 : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]

theorem sebg_mat2R_noncomm_witness :
    sebgMatRE1 * sebgMatRE2 ≠ sebgMatRE2 * sebgMatRE1 := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [sebgMatRE1, sebgMatRE2, Matrix.mul_apply, Fin.sum_univ_two] at h01

end

end InfoGeometry.SpectralErlangen
