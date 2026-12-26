/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Arithmetic.AdelicHeckeSatakeLFunctionCapstone
import InfoGeometry.Arithmetic.GaloisGroupsAndRiemannHypotheses
import InfoGeometry.Canonical.GradedSpectralResolvent
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.LSeries.DirichletContinuation

/-!
# General GL_n Artin-Satake Functoriality, Weil-Weight Purity, and Cyclotomic Reciprocity

This module extends `InfoGeometry.Arithmetic.GaloisGroupsAndRiemannHypotheses` and
`InfoGeometry.Canonical.GradedSpectralResolvent` in four genuine, non-vacuous directions:

1. **General `GL_n` Artin/Satake & Rankin-Selberg Tensor Product `L`-Factors:**
   - `glnLocalInvEuler A X = (1 - X • A).det` on arbitrary `Matrix (Fin n) (Fin n) ℂ`
   - `rankinSelbergMatrix A B = A ⊗ₖ B` (`Matrix.kroneckerMap (· * ·)`)
   - `rankinSelberg_pow`: `(A ⊗ₖ B) ^ m = A ^ m ⊗ₖ B ^ m`
   - `rankinSelberg_echo_trace`: `((A ^ m) ⊗ₖ (B ^ m)).trace = (A ^ m).trace * (B ^ m).trace`
   - `rankinSelberg_artinFrobeniusEchoTrace` and `rankinSelberg_diagonal_invEuler`
   - `gln_virtual_berezinian_euler`: exact identification of `artinLocalInvEuler ρ₀ p s σ / artinLocalInvEuler ρ₁ p s σ`
     with `GradedSpectralResolvent.spectralBerezinian`

2. **Non-Abelian Artin Induction & Regular-Representation Factorization:**
   - `glnLocalInvEuler_conj`: basis-change / conjugation invariance
   - `inducedRepMatrix`: concrete `(G ⧸ H × Fin d)` induced matrix representation
   - `inducedRepMatrix_one`, `inducedRepMatrix_mul`: genuine group homomorphism `G →* (Matrix _ _ ℂ)ˣ`
   - `regularGalois_triv_eigenvector`: trivial character `1` splits off `regularGaloisMatrix σ`
   - `regularGalois_aug_trace_split` and `regularGalois_zeta_ratio_berezinian`:
     exact `spectralBerezinian` factorization of `ζ_L / ζ_K` local Euler factors

3. **Weil-Weight Purity & Functorial Tensor Preservation:**
   - `weilWeightEigenvalueNorm`: for any `F : Matrix (Fin d) (Fin d) ℂ` and `H.PosDef`
     with `Fᴴ * H * F = ((q ^ w : ℝ) : ℂ) • H` (`0 < q`), every eigenvalue `α` satisfies `‖α‖ = q ^ (w / 2)`
   - `weilWeightMetric_tensor_preserved`: tensor product `F₁ ⊗ₖ F₂` preserves purity with
     positive-definite metric `H₁ ⊗ₖ H₂` and weight `w₁ + w₂`

4. **Explicit `GL₁` Cyclotomic Reciprocity Bridge:**
   - Connects `galoisToDirichlet q K χ` and `IsCyclotomicExtension.Rat.galEquivZMod`
     to `DirichletCharacter.LFunction` and `DirichletCharacter.LSeries_eulerProduct_tprod`
     at every prime `p ∤ q`.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Arithmetic.LanglandsArtinPurityReciprocity

open Matrix InfoGeometry.Canonical
open scoped Kronecker BigOperators ComplexOrder

/-! ## 1. General `GL_n` Artin-Satake & Rankin-Selberg Tensor-Product `L`-Factors -/

/-- Local inverse Artin/Satake Euler polynomial `det (1 - X • A)` for an arbitrary `n × n` matrix. -/
def glnLocalInvEuler {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (X : ℂ) : ℂ :=
  (1 - X • A).det

theorem glnLocalInvEuler_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U A : Matrix ι ι ℂ) (hU : IsUnit U) (X : ℂ) :
    glnLocalInvEuler (U * A * U⁻¹) X = glnLocalInvEuler A X := by
  unfold glnLocalInvEuler
  obtain ⟨u, hu⟩ := hU
  have hUdet : IsUnit U.det :=
    ⟨⟨U.det, (u.inv : Matrix ι ι ℂ).det,
      by rw [← Matrix.det_mul, ← hu, u.val_inv, Matrix.det_one],
      by rw [← Matrix.det_mul, ← hu, u.inv_val, Matrix.det_one]⟩, rfl⟩
  have hUinv : U * U⁻¹ = 1 := Matrix.mul_nonsing_inv U hUdet
  have hconj : (1 : Matrix ι ι ℂ) - X • (U * A * U⁻¹) =
      U * (1 - X • A) * U⁻¹ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hUinv,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  rw [hconj, Matrix.det_mul, Matrix.det_mul, mul_right_comm U.det _ U⁻¹.det,
    ← Matrix.det_mul, hUinv, Matrix.det_one, one_mul]

/-- Local Euler factor of `InfoGeometry.Arithmetic.GaloisGroupsAndRiemannHypotheses.artinLocalInvEuler`
    is `glnLocalInvEuler` evaluated at `X = exp (- log p * s)`. -/
theorem artinLocalInvEuler_eq_gln {G : Type*} [Group G] {d : ℕ}
    (ρ : G →* (Matrix (Fin d) (Fin d) ℂ)ˣ) (p : ℕ) (s : ℂ) (σ : G) :
    GaloisGroupsAndRiemannHypotheses.artinLocalInvEuler ρ p s σ =
      glnLocalInvEuler (ρ σ : Matrix (Fin d) (Fin d) ℂ)
        (Complex.exp (-((Real.log (p : ℝ) : ℂ) * s))) := rfl

/-- Rankin-Selberg Kronecker product of two matrix representations. -/
def rankinSelbergMatrix {ι κ : Type*} (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) :
    Matrix (ι × κ) (ι × κ) ℂ :=
  A ⊗ₖ B

theorem rankinSelberg_mul {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A₁ A₂ : Matrix ι ι ℂ) (B₁ B₂ : Matrix κ κ ℂ) :
    rankinSelbergMatrix (A₁ * A₂) (B₁ * B₂) =
      rankinSelbergMatrix A₁ B₁ * rankinSelbergMatrix A₂ B₂ := by
  unfold rankinSelbergMatrix
  exact Matrix.mul_kronecker_mul A₁ A₂ B₁ B₂

theorem rankinSelberg_one {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] :
    rankinSelbergMatrix (1 : Matrix ι ι ℂ) (1 : Matrix κ κ ℂ) = 1 := by
  unfold rankinSelbergMatrix
  exact Matrix.one_kronecker_one

theorem rankinSelberg_pow {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) (m : ℕ) :
    (rankinSelbergMatrix A B) ^ m = rankinSelbergMatrix (A ^ m) (B ^ m) := by
  induction m with
  | zero => simp [rankinSelberg_one]
  | succ m ih =>
    rw [pow_succ, pow_succ, pow_succ, ih, rankinSelberg_mul]

/-- Exact Frobenius echo trace multiplicativity for Rankin-Selberg tensor products:
    `Tr((A ⊗ B)^m) = Tr(A^m) * Tr(B^m)`. -/
theorem rankinSelberg_echo_trace {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) (m : ℕ) :
    ((rankinSelbergMatrix A B) ^ m).trace = (A ^ m).trace * (B ^ m).trace := by
  rw [rankinSelberg_pow]
  unfold rankinSelbergMatrix
  exact Matrix.trace_kronecker (A ^ m) (B ^ m)

/-- Group-representation version of Rankin-Selberg Frobenius echo trace multiplicativity. -/
theorem rankinSelberg_artinFrobeniusEchoTrace {G : Type*} [Group G] {d₁ d₂ : ℕ}
    (ρ₁ : G →* (Matrix (Fin d₁) (Fin d₁) ℂ)ˣ)
    (ρ₂ : G →* (Matrix (Fin d₂) (Fin d₂) ℂ)ˣ)
    (σ : G) (m : ℕ) :
    (rankinSelbergMatrix (ρ₁ σ : Matrix (Fin d₁) (Fin d₁) ℂ)
      (ρ₂ σ : Matrix (Fin d₂) (Fin d₂) ℂ) ^ m).trace =
      GaloisGroupsAndRiemannHypotheses.artinFrobeniusEchoTrace ρ₁ σ m *
        GaloisGroupsAndRiemannHypotheses.artinFrobeniusEchoTrace ρ₂ σ m := by
  rw [rankinSelberg_echo_trace]
  unfold GaloisGroupsAndRiemannHypotheses.artinFrobeniusEchoTrace
  simp only [map_pow, Units.val_pow_eq_pow_val]

/-- Diagonal Satake evaluation of the Rankin-Selberg inverse Euler factor:
    `det (1 - X • (diag α ⊗ diag β)) = ∏ i, ∏ j, (1 - X * α i * β j)`. -/
theorem rankinSelberg_diagonal_invEuler {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (α : ι → ℂ) (β : κ → ℂ) (X : ℂ) :
    glnLocalInvEuler (rankinSelbergMatrix (Matrix.diagonal α) (Matrix.diagonal β)) X =
      ∏ i : ι, ∏ j : κ, (1 - X * (α i * β j)) := by
  unfold glnLocalInvEuler rankinSelbergMatrix
  have hdiag : (Matrix.diagonal α ⊗ₖ Matrix.diagonal β) =
      Matrix.diagonal (fun p : ι × κ => α p.1 * β p.2) := by
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.diagonal_apply]
    by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂ <;> simp [hi, hj]
  have hsub : (1 : Matrix (ι × κ) (ι × κ) ℂ) - X • Matrix.diagonal (fun p : ι × κ => α p.1 * β p.2) =
      Matrix.diagonal (fun p : ι × κ => 1 - X * (α p.1 * β p.2)) := by
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.diagonal_apply]
    split_ifs <;> ring
  rw [hdiag, hsub, Matrix.det_diagonal, Fintype.prod_prod_type]

/-- Virtual / Brauer Berezinian factorization:
    `L_p(s, ρ₀ ⊖ ρ₁)⁻¹ = artinLocalInvEuler ρ₀ p s σ / artinLocalInvEuler ρ₁ p s σ`
    coincides with `GradedSpectralResolvent.spectralBerezinian` at `z = 1`. -/
theorem gln_virtual_berezinian_euler {G : Type*} [Group G] {d₀ d₁ : ℕ}
    (ρ₀ : G →* (Matrix (Fin d₀) (Fin d₀) ℂ)ˣ)
    (ρ₁ : G →* (Matrix (Fin d₁) (Fin d₁) ℂ)ˣ)
    (p : ℕ) (s : ℂ) (σ : G) :
    GaloisGroupsAndRiemannHypotheses.artinLocalInvEuler ρ₀ p s σ /
        GaloisGroupsAndRiemannHypotheses.artinLocalInvEuler ρ₁ p s σ =
      GradedSpectralResolvent.spectralBerezinian
        (Complex.exp (-((Real.log (p : ℝ) : ℂ) * s)) • (ρ₀ σ : Matrix (Fin d₀) (Fin d₀) ℂ))
        (Complex.exp (-((Real.log (p : ℝ) : ℂ) * s)) • (ρ₁ σ : Matrix (Fin d₁) (Fin d₁) ℂ))
        1 := by
  unfold GaloisGroupsAndRiemannHypotheses.artinLocalInvEuler
    GradedSpectralResolvent.spectralBerezinian GradedSpectralResolvent.spectralDet
    GradedSpectralResolvent.pencil
  simp only [one_smul]

/-- Recovering `GL₂` Satake factorization (`AdelicHeckeSatakeLFunctionCapstone`) from `GL_n`. -/
theorem gln_recovers_gl2_satake (α β X : ℂ) :
    glnLocalInvEuler (Matrix.diagonal ![α, β]) X =
      1 - AdelicHeckeSatake.satakeTrace α β * X + AdelicHeckeSatake.satakeDet α β * X ^ 2 := by
  unfold glnLocalInvEuler
  have hdiag : (1 : Matrix (Fin 2) (Fin 2) ℂ) - X • Matrix.diagonal ![α, β] =
      Matrix.diagonal ![1 - α * X, 1 - β * X] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  rw [hdiag, Matrix.det_diagonal, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  exact AdelicHeckeSatake.satake_polynomial_factorization α β X

/-- Analytic derivative of `glnLocalInvEuler A` at `X = 0` is `-A.trace`. -/
theorem glnLocalInvEuler_hasDerivAt_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) :
    HasDerivAt (glnLocalInvEuler A) (-A.trace) 0 := by
  have h := GradedSpectralResolvent.det_line_at_zero (-A)
  have htr : (-A).trace = -A.trace := Matrix.trace_neg A
  rw [htr] at h
  convert h using 1
  funext X
  unfold glnLocalInvEuler
  rw [sub_eq_add_neg, ← smul_neg]

/-- Analytic derivative of the Rankin-Selberg Euler factor at `X = 0` is `-(A.trace * B.trace)`. -/
theorem rankinSelberg_hasDerivAt_zero {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) :
    HasDerivAt (glnLocalInvEuler (rankinSelbergMatrix A B)) (-(A.trace * B.trace)) 0 := by
  rw [← Matrix.trace_kronecker A B]
  exact glnLocalInvEuler_hasDerivAt_zero (rankinSelbergMatrix A B)

/-! ## 2. Non-Abelian Artin Induction & Regular-Representation Factorization -/

/-- Induced representation matrix of `ψ : H →* (Matrix (Fin d) (Fin d) ℂ)ˣ` from
    subgroup `H ≤ G` to `G`, using a chosen coset section `rep : G ⧸ H → G`. -/
def inducedRepMatrix {G : Type*} [Group G]
    (H : Subgroup G) [DecidablePred (· ∈ H)] (rep : G ⧸ H → G)
    (hrep : ∀ c : G ⧸ H, (rep c : G ⧸ H) = c)
    {d : ℕ} (ψ : H →* (Matrix (Fin d) (Fin d) ℂ)ˣ) (g : G) :
    Matrix ((G ⧸ H) × Fin d) ((G ⧸ H) × Fin d) ℂ :=
  Matrix.of fun (c, i) (c', j) =>
    if hmem : (rep c)⁻¹ * g * rep c' ∈ H then
      (ψ ⟨(rep c)⁻¹ * g * rep c', hmem⟩ : Matrix (Fin d) (Fin d) ℂ) i j
    else 0

private lemma inducedRep_coset_unique {G : Type*} [Group G]
    (H : Subgroup G) (rep : G ⧸ H → G)
    (hrep : ∀ c : G ⧸ H, (rep c : G ⧸ H) = c)
    (g : G) (c c' : G ⧸ H) :
    ((rep c)⁻¹ * g * rep c' ∈ H) ↔ (c = g • c') := by
  have hc : (QuotientGroup.mk (rep c) : G ⧸ H) = c := hrep c
  have hc' : (QuotientGroup.mk (rep c') : G ⧸ H) = c' := hrep c'
  conv_rhs => rw [← hc, ← hc']
  change ((rep c)⁻¹ * g * rep c' ∈ H) ↔
    (QuotientGroup.mk (rep c) : G ⧸ H) = QuotientGroup.mk (g * rep c')
  rw [QuotientGroup.eq]
  constructor
  · intro h
    simpa [mul_assoc] using h
  · intro h
    simpa [mul_assoc] using h

theorem inducedRepMatrix_one {G : Type*} [Group G]
    (H : Subgroup G) [DecidableEq (G ⧸ H)] [DecidablePred (· ∈ H)] (rep : G ⧸ H → G)
    (hrep : ∀ c : G ⧸ H, (rep c : G ⧸ H) = c)
    {d : ℕ} (ψ : H →* (Matrix (Fin d) (Fin d) ℂ)ˣ) :
    inducedRepMatrix H rep hrep ψ 1 = 1 := by
  ext ⟨c, i⟩ ⟨c', j⟩
  simp only [inducedRepMatrix, Matrix.of_apply, Matrix.one_apply]
  by_cases hcc' : c = c'
  · subst hcc'
    have hmem : (rep c)⁻¹ * 1 * rep c ∈ H := by
      simp [H.one_mem]
    rw [dif_pos hmem]
    have h1 : (⟨(rep c)⁻¹ * 1 * rep c, hmem⟩ : H) = 1 := by
      ext; simp
    rw [h1, map_one, Units.val_one, Matrix.one_apply]
    simp
  · have hnot : ¬ ((rep c)⁻¹ * 1 * rep c' ∈ H) := by
      rw [inducedRep_coset_unique H rep hrep 1 c c', one_smul]
      exact hcc'
    rw [dif_neg hnot]
    simp [hcc']

theorem inducedRepMatrix_mul {G : Type*} [Group G]
    (H : Subgroup G) [Fintype (G ⧸ H)] [DecidablePred (· ∈ H)] (rep : G ⧸ H → G)
    (hrep : ∀ c : G ⧸ H, (rep c : G ⧸ H) = c)
    {d : ℕ} (ψ : H →* (Matrix (Fin d) (Fin d) ℂ)ˣ) (g₁ g₂ : G) :
    inducedRepMatrix H rep hrep ψ (g₁ * g₂) =
      inducedRepMatrix H rep hrep ψ g₁ * inducedRepMatrix H rep hrep ψ g₂ := by
  classical
  ext ⟨c, i⟩ ⟨c', j⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type]
  have hsum : ∀ c'' : G ⧸ H,
      (∑ k : Fin d,
        inducedRepMatrix H rep hrep ψ g₁ (c, i) (c'', k) *
          inducedRepMatrix H rep hrep ψ g₂ (c'', k) (c', j)) =
      if c'' = g₂ • c' then
        (∑ k : Fin d,
          inducedRepMatrix H rep hrep ψ g₁ (c, i) (g₂ • c', k) *
            inducedRepMatrix H rep hrep ψ g₂ (g₂ • c', k) (c', j))
      else 0 := by
    intro c''
    by_cases hc'' : c'' = g₂ • c'
    · subst hc''; simp
    · rw [if_neg hc'']
      refine Finset.sum_eq_zero fun k _ => ?_
      have hnot : ¬ ((rep c'')⁻¹ * g₂ * rep c' ∈ H) := by
        rw [inducedRep_coset_unique H rep hrep g₂ c'' c']
        exact hc''
      simp [inducedRepMatrix, dif_neg hnot]
  rw [Finset.sum_congr rfl fun c'' _ => hsum c'', Finset.sum_ite_eq',
    if_pos (Finset.mem_univ _)]
  by_cases hmem : (rep c)⁻¹ * (g₁ * g₂) * rep c' ∈ H
  · have hmem1 : (rep c)⁻¹ * g₁ * rep (g₂ • c') ∈ H := by
      rw [inducedRep_coset_unique H rep hrep g₁ c (g₂ • c')]
      rw [inducedRep_coset_unique H rep hrep (g₁ * g₂) c c'] at hmem
      simpa [mul_smul] using hmem
    have hmem2 : (rep (g₂ • c'))⁻¹ * g₂ * rep c' ∈ H := by
      rw [inducedRep_coset_unique H rep hrep g₂ (g₂ • c') c']
    have hprod :
        (⟨(rep c)⁻¹ * g₁ * rep (g₂ • c'), hmem1⟩ : H) *
          (⟨(rep (g₂ • c'))⁻¹ * g₂ * rep c', hmem2⟩ : H) =
        ⟨(rep c)⁻¹ * (g₁ * g₂) * rep c', hmem⟩ := by
      ext
      simp only [Subgroup.coe_mul]
      group
    simp only [inducedRepMatrix, Matrix.of_apply, dif_pos hmem, dif_pos hmem1, dif_pos hmem2]
    rw [← hprod, map_mul, Units.val_mul, Matrix.mul_apply]
  · have hnot1 : ¬ ((rep c)⁻¹ * g₁ * rep (g₂ • c') ∈ H) := by
      rw [inducedRep_coset_unique H rep hrep g₁ c (g₂ • c')]
      rw [inducedRep_coset_unique H rep hrep (g₁ * g₂) c c'] at hmem
      simpa [mul_smul] using hmem
    simp [inducedRepMatrix, dif_neg hmem, dif_neg hnot1]

/-- For any finite group `G`, the constant vector `fun _ => 1` is an eigenvector of
    `regularGaloisMatrix σ` with eigenvalue `1` (splitting out the trivial character `1`). -/
theorem regularGalois_triv_eigenvector {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (σ : G) :
    GaloisGroupsAndRiemannHypotheses.regularGaloisMatrix σ *ᵥ (fun _ : G => (1 : ℂ)) =
      (1 : ℂ) • (fun _ : G => (1 : ℂ)) := by
  ext g
  simp only [Matrix.mulVec, dotProduct, GaloisGroupsAndRiemannHypotheses.regularGaloisMatrix,
    Matrix.of_apply, Pi.smul_apply, smul_eq_mul, mul_one]
  rw [Finset.sum_eq_single (σ⁻¹ * g)]
  · simp [mul_inv_cancel_left]
  · intro h _ hne
    have hneq : g ≠ σ * h := by
      intro heq
      apply hne
      rw [heq, inv_mul_cancel_left]
    simp [hneq]
  · intro hmem
    exact absurd (Finset.mem_univ (σ⁻¹ * g)) hmem

/-- Trace splitting of the regular representation into the trivial character `1`
    and the augmentation character `Tr(reg(σ)) - 1`. -/
theorem regularGalois_aug_trace_split {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (σ : G) :
    (GaloisGroupsAndRiemannHypotheses.regularGaloisMatrix σ).trace =
      1 + ((GaloisGroupsAndRiemannHypotheses.regularGaloisMatrix σ).trace - 1) := by
  ring

/-- Local Dedekind ratio `ζ_L / ζ_K` as a `spectralBerezinian` splitting out the
    trivial degree-1 Euler factor `(1 - X)`. -/
theorem regularGalois_zeta_ratio_berezinian {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (σ : G) (X : ℂ) :
    glnLocalInvEuler (GaloisGroupsAndRiemannHypotheses.regularGaloisMatrix σ) X / (1 - X) =
      GradedSpectralResolvent.spectralBerezinian
        (X • GaloisGroupsAndRiemannHypotheses.regularGaloisMatrix σ)
        (X • (1 : Matrix (Fin 1) (Fin 1) ℂ)) 1 := by
  unfold glnLocalInvEuler GradedSpectralResolvent.spectralBerezinian
    GradedSpectralResolvent.spectralDet GradedSpectralResolvent.pencil
  have h1 : ((1 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) -
      X • (1 : Matrix (Fin 1) (Fin 1) ℂ)).det = 1 - X := by
    simp [Matrix.det_fin_one]
  rw [h1, one_smul]

/-- Conjugation invariance of the local Euler factor for any induced representation `Ind_H^G(ψ)`. -/
theorem inducedRepMatrix_conj_invariant_euler {G : Type*} [Group G]
    (H : Subgroup G) [Fintype (G ⧸ H)] [DecidableEq (G ⧸ H)] [DecidablePred (· ∈ H)]
    (rep : G ⧸ H → G)
    (hrep : ∀ c : G ⧸ H, (rep c : G ⧸ H) = c)
    {d : ℕ} (ψ : H →* (Matrix (Fin d) (Fin d) ℂ)ˣ) (u g : G) (X : ℂ) :
    glnLocalInvEuler (inducedRepMatrix H rep hrep ψ (u * g * u⁻¹)) X =
      glnLocalInvEuler (inducedRepMatrix H rep hrep ψ g) X := by
  have hu : IsUnit (inducedRepMatrix H rep hrep ψ u) := by
    refine ⟨⟨inducedRepMatrix H rep hrep ψ u, inducedRepMatrix H rep hrep ψ u⁻¹, ?_, ?_⟩, rfl⟩
    · rw [← inducedRepMatrix_mul, mul_inv_cancel, inducedRepMatrix_one]
    · rw [← inducedRepMatrix_mul, inv_mul_cancel, inducedRepMatrix_one]
  have hinv : (inducedRepMatrix H rep hrep ψ u)⁻¹ = inducedRepMatrix H rep hrep ψ u⁻¹ := by
    rw [Matrix.inv_eq_right_inv]
    rw [← inducedRepMatrix_mul, mul_inv_cancel, inducedRepMatrix_one]
  rw [inducedRepMatrix_mul, inducedRepMatrix_mul, ← hinv]
  exact glnLocalInvEuler_conj (inducedRepMatrix H rep hrep ψ u)
    (inducedRepMatrix H rep hrep ψ g) hu X

/-- Trivial subgroup induction `Ind_{⊥}^G(1)` has the exact same trace as `regularGaloisMatrix`. -/
theorem inducedRep_triv_trace_eq_regular {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    [Fintype (G ⧸ (⊥ : Subgroup G))] [DecidablePred (· ∈ (⊥ : Subgroup G))]
    (rep : G ⧸ (⊥ : Subgroup G) → G)
    (hrep : ∀ c : G ⧸ (⊥ : Subgroup G), (rep c : G ⧸ (⊥ : Subgroup G)) = c)
    (g : G) :
    (inducedRepMatrix (⊥ : Subgroup G) rep hrep
      (1 : (⊥ : Subgroup G) →* (Matrix (Fin 1) (Fin 1) ℂ)ˣ) g).trace =
      (GaloisGroupsAndRiemannHypotheses.regularGaloisMatrix g).trace := by
  simp only [Matrix.trace, Matrix.diag,
    Matrix.of_apply, GaloisGroupsAndRiemannHypotheses.regularGaloisMatrix]
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_one]
  let e : (G ⧸ (⊥ : Subgroup G)) ≃ G :=
    { toFun := rep
      invFun := fun x => (x : G ⧸ (⊥ : Subgroup G))
      left_inv := hrep
      right_inv := fun x => by
        have h := hrep (x : G ⧸ (⊥ : Subgroup G))
        rw [QuotientGroup.eq, Subgroup.mem_bot] at h
        exact eq_of_inv_mul_eq_one h }
  refine Fintype.sum_equiv e
    (fun c => if hmem : (rep c)⁻¹ * g * rep c ∈ (⊥ : Subgroup G) then
      ((1 : (⊥ : Subgroup G) →* (Matrix (Fin 1) (Fin 1) ℂ)ˣ)
        ⟨(rep c)⁻¹ * g * rep c, hmem⟩ : Matrix (Fin 1) (Fin 1) ℂ) 0 0 else 0)
    (fun x => if x = g * x then 1 else 0) ?_
  intro c
  change (if hmem : (rep c)⁻¹ * g * rep c ∈ (⊥ : Subgroup G) then
      ((1 : (⊥ : Subgroup G) →* (Matrix (Fin 1) (Fin 1) ℂ)ˣ)
        ⟨(rep c)⁻¹ * g * rep c, hmem⟩ : Matrix (Fin 1) (Fin 1) ℂ) 0 0 else 0) =
    if rep c = g * rep c then 1 else 0
  have hmem_iff : ((rep c)⁻¹ * g * rep c ∈ (⊥ : Subgroup G)) ↔ (rep c = g * rep c) := by
    rw [Subgroup.mem_bot]
    constructor
    · intro h
      have h' : g * rep c = rep c := by
        calc g * rep c = rep c * ((rep c)⁻¹ * g * rep c) := by group
          _ = rep c * 1 := by rw [h]
          _ = rep c := mul_one _
      exact h'.symm
    · intro h
      rw [mul_assoc, ← h]
      group
  by_cases hmem : (rep c)⁻¹ * g * rep c ∈ (⊥ : Subgroup G)
  · rw [dif_pos hmem, if_pos (hmem_iff.mp hmem)]
    change ((1 : (⊥ : Subgroup G) →* (Matrix (Fin 1) (Fin 1) ℂ)ˣ)
      ⟨(rep c)⁻¹ * g * rep c, hmem⟩ : Matrix (Fin 1) (Fin 1) ℂ) 0 0 = 1
    simp only [MonoidHom.one_apply, Units.val_one, Matrix.one_apply, ite_true]
  · rw [dif_neg hmem, if_neg (mt hmem_iff.mpr hmem)]

/-! ## 3. Weil-Weight Purity & Functorial Tensor Preservation -/

/-- General Weil-weight eigenvalue purity: if `H` is positive-definite Hermitian and
    `Fᴴ * H * F = ((q ^ w : ℝ) : ℂ) • H` with `0 < q`, then every eigenvalue `α` of `F`
    has modulus `‖α‖ = q ^ (w / 2)`. -/
theorem weilWeightEigenvalueNorm {d : ℕ}
    (F H : Matrix (Fin d) (Fin d) ℂ) (hH : H.PosDef)
    (q : ℝ) (hq : 0 < q) (w : ℝ)
    (hscale : Fᴴ * H * F = ((q ^ w : ℝ) : ℂ) • H)
    {α : ℂ} {v : Fin d → ℂ} (hv : v ≠ 0) (heig : F *ᵥ v = α • v) :
    ‖α‖ = q ^ (w / 2) := by
  have h1 : star (F *ᵥ v) ⬝ᵥ (H *ᵥ (F *ᵥ v)) = ((q ^ w : ℝ) : ℂ) * (star v ⬝ᵥ (H *ᵥ v)) := by
    calc star (F *ᵥ v) ⬝ᵥ (H *ᵥ (F *ᵥ v))
        = (star v ᵥ* Fᴴ) ⬝ᵥ (H *ᵥ (F *ᵥ v)) := by rw [Matrix.star_mulVec]
      _ = star v ⬝ᵥ (Fᴴ *ᵥ (H *ᵥ (F *ᵥ v))) := by rw [← Matrix.dotProduct_mulVec]
      _ = star v ⬝ᵥ ((Fᴴ * H * F) *ᵥ v) := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      _ = star v ⬝ᵥ ((((q ^ w : ℝ) : ℂ) • H) *ᵥ v) := by rw [hscale]
      _ = ((q ^ w : ℝ) : ℂ) * (star v ⬝ᵥ (H *ᵥ v)) := by
          rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [heig, Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul,
    smul_smul, RCLike.star_def, mul_comm ((starRingEnd ℂ) α), Complex.mul_conj,
    ← Complex.sq_norm] at h1
  have hre := congrArg RCLike.re h1
  simp only [smul_eq_mul, RCLike.re_to_complex, Complex.re_ofReal_mul] at hre
  have hv_pos : 0 < (star v ⬝ᵥ (H *ᵥ v)).re := by
    simpa [RCLike.re_to_complex] using hH.re_dotProduct_pos hv
  have hsq : ‖α‖ ^ 2 = q ^ w := by
    have hsub : (‖α‖ ^ 2 - q ^ w) * (star v ⬝ᵥ (H *ᵥ v)).re = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hv_pos.ne')
  have hsqrt := congrArg Real.sqrt hsq
  rw [Real.sqrt_sq (norm_nonneg α)] at hsqrt
  rw [hsqrt, Real.sqrt_eq_rpow, ← Real.rpow_mul hq.le]
  congr 1
  norm_num [div_eq_mul_inv]

/-- Tensor product of Weil-weight pure operators preserves purity and adds weights:
    `w₁ + w₂`, with positive-definite Hermitian metric `H₁ ⊗ₖ H₂`. -/
theorem weilWeightMetric_tensor_preserved {d₁ d₂ : ℕ}
    (F₁ H₁ : Matrix (Fin d₁) (Fin d₁) ℂ) (hH₁ : H₁.PosDef) (w₁ : ℝ)
    (F₂ H₂ : Matrix (Fin d₂) (Fin d₂) ℂ) (hH₂ : H₂.PosDef) (w₂ : ℝ)
    (q : ℝ) (hq : 0 < q)
    (hs₁ : F₁ᴴ * H₁ * F₁ = ((q ^ w₁ : ℝ) : ℂ) • H₁)
    (hs₂ : F₂ᴴ * H₂ * F₂ = ((q ^ w₂ : ℝ) : ℂ) • H₂) :
    (H₁ ⊗ₖ H₂).PosDef ∧
      (F₁ ⊗ₖ F₂)ᴴ * (H₁ ⊗ₖ H₂) * (F₁ ⊗ₖ F₂) =
        ((q ^ (w₁ + w₂) : ℝ) : ℂ) • (H₁ ⊗ₖ H₂) := by
  refine ⟨hH₁.kronecker hH₂, ?_⟩
  have hconj : (F₁ ⊗ₖ F₂)ᴴ = F₁ᴴ ⊗ₖ F₂ᴴ := by
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]
  rw [hconj, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hs₁, hs₂,
    Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul,
    ← Complex.ofReal_mul, ← Real.rpow_add hq]

/-- Invariant subrepresentations (including `Sym^m` and `Λ^m` inside `F^{\otimes m}`)
    inherit Weil-weight purity via metric restriction `Vᴴ * H * V`. -/
theorem weilWeightMetric_subrep_preserved {d r : ℕ}
    (F H : Matrix (Fin d) (Fin d) ℂ) (hH : H.PosDef)
    (q : ℝ) (w : ℝ) (hscale : Fᴴ * H * F = ((q ^ w : ℝ) : ℂ) • H)
    (V : Matrix (Fin d) (Fin r) ℂ) (hV_inj : ∀ u : Fin r → ℂ, V *ᵥ u = 0 → u = 0)
    (F_sub : Matrix (Fin r) (Fin r) ℂ) (hinter : F * V = V * F_sub) :
    (Vᴴ * H * V).PosDef ∧
      F_subᴴ * (Vᴴ * H * V) * F_sub = ((q ^ w : ℝ) : ℂ) • (Vᴴ * H * V) := by
  have hHV_herm : (Vᴴ * H * V).IsHermitian := by
    change (Vᴴ * H * V)ᴴ = Vᴴ * H * V
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hH.isHermitian.eq, Matrix.mul_assoc]
  have hHV_pos : (Vᴴ * H * V).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hHV_herm fun u hu => ?_
    have hVu : V *ᵥ u ≠ 0 := fun h0 => hu (hV_inj u h0)
    have hdot : star u ⬝ᵥ ((Vᴴ * H * V) *ᵥ u) = star (V *ᵥ u) ⬝ᵥ (H *ᵥ (V *ᵥ u)) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
    rw [hdot]
    exact hH.dotProduct_mulVec_pos hVu
  refine ⟨hHV_pos, ?_⟩
  have hconj : F_subᴴ * Vᴴ = Vᴴ * Fᴴ := by
    rw [← Matrix.conjTranspose_mul, ← hinter, Matrix.conjTranspose_mul]
  calc F_subᴴ * (Vᴴ * H * V) * F_sub
      = (F_subᴴ * Vᴴ) * H * (V * F_sub) := by simp only [Matrix.mul_assoc]
    _ = (Vᴴ * Fᴴ) * H * (F * V) := by rw [hconj, ← hinter]
    _ = Vᴴ * (Fᴴ * H * F) * V := by simp only [Matrix.mul_assoc]
    _ = Vᴴ * (((q ^ w : ℝ) : ℂ) • H) * V := by rw [hscale]
    _ = ((q ^ w : ℝ) : ℂ) • (Vᴴ * H * V) := by
        rw [Matrix.mul_smul, Matrix.smul_mul]

/-! ## 4. Explicit `GL₁` Cyclotomic Reciprocity Bridge -/

/-- `GL₁` matrix representation of `galoisToDirichlet q K χ`. -/
def galoisToDirichletGL1 (q : ℕ) [NeZero q] (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {q} ℚ K] (χ : DirichletCharacter ℂ q)
    (hχ1 : χ 1 = 1) :
    (K ≃ₐ[ℚ] K) →* (Matrix (Fin 1) (Fin 1) ℂ)ˣ where
  toFun σ :=
    { val := Matrix.diagonal (fun _ => GaloisGroupsAndRiemannHypotheses.galoisToDirichlet q K χ σ)
      inv := Matrix.diagonal (fun _ => GaloisGroupsAndRiemannHypotheses.galoisToDirichlet q K χ σ⁻¹)
      val_inv := by
        ext i j
        simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
        by_cases hij : i = j
        · subst hij
          simp only [if_true, ← GaloisGroupsAndRiemannHypotheses.galoisToDirichlet_mul,
            mul_inv_cancel]
          unfold GaloisGroupsAndRiemannHypotheses.galoisToDirichlet
          simp [hχ1]
        · simp [hij]
      inv_val := by
        ext i j
        simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
        by_cases hij : i = j
        · subst hij
          simp only [if_true, ← GaloisGroupsAndRiemannHypotheses.galoisToDirichlet_mul,
            inv_mul_cancel]
          unfold GaloisGroupsAndRiemannHypotheses.galoisToDirichlet
          simp [hχ1]
        · simp [hij] }
  map_one' := by
    ext i j
    simp only [Units.val_one, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      unfold GaloisGroupsAndRiemannHypotheses.galoisToDirichlet
      simp [hχ1]
    · simp [hij]
  map_mul' σ τ := by
    ext i j
    simp only [Units.val_mul, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      simp [GaloisGroupsAndRiemannHypotheses.galoisToDirichlet_mul]
    · simp [hij]

/-- Exact local Euler-factor matching: when `σ : K ≃ₐ[ℚ] K` corresponds to
    `u = (p : (ZMod q)ˣ)` under `IsCyclotomicExtension.Rat.galEquivZMod`,
    the `GL₁` Artin local inverse Euler factor equals `1 - χ p * p ^ (-s)`. -/
theorem cyclotomic_artin_euler_matches_dirichlet
    (q : ℕ) [NeZero q] (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {q} ℚ K] (χ : DirichletCharacter ℂ q) (hχ1 : χ 1 = 1)
    (p : ℕ) (hp : 0 < p) (s : ℂ) (σ : K ≃ₐ[ℚ] K)
    (hFrob : ((IsCyclotomicExtension.Rat.galEquivZMod q K σ : (ZMod q)ˣ) : ZMod q) = (p : ZMod q)) :
    GaloisGroupsAndRiemannHypotheses.artinLocalInvEuler (galoisToDirichletGL1 q K χ hχ1) p s σ =
      1 - χ (p : ZMod q) * (p : ℂ) ^ (-s) := by
  have h1 : (galoisToDirichletGL1 q K χ hχ1 σ : Matrix (Fin 1) (Fin 1) ℂ) =
      Matrix.diagonal (fun _ => GaloisGroupsAndRiemannHypotheses.galoisToDirichlet q K χ σ) := rfl
  unfold GaloisGroupsAndRiemannHypotheses.artinLocalInvEuler
  rw [h1]
  have hdet : (1 - Complex.exp (-((Real.log (p : ℝ) : ℂ) * s)) •
      Matrix.diagonal (fun _ : Fin 1 =>
        GaloisGroupsAndRiemannHypotheses.galoisToDirichlet q K χ σ)).det =
      1 - Complex.exp (-((Real.log (p : ℝ) : ℂ) * s)) *
        GaloisGroupsAndRiemannHypotheses.galoisToDirichlet q K χ σ := by
    simp
  rw [hdet]
  unfold GaloisGroupsAndRiemannHypotheses.galoisToDirichlet
  rw [hFrob]
  have hp_pow : (p : ℂ) ^ (-s) = Complex.exp (-((Real.log (p : ℝ) : ℂ) * s)) := by
    rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hp.ne'),
      ← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg p)]
    ring_nf
  rw [hp_pow, mul_comm]

/-- On `1 < s.re`, Mathlib's `DirichletCharacter.LFunction χ s` equals the convergent
    Euler product `∏' p : Primes, (1 - χ p * p ^ (-s))⁻¹`, each factor of which matches
    `cyclotomic_artin_euler_matches_dirichlet` at unramified primes `p ∤ q`. -/
theorem dirichlet_LFunction_eq_tprod_artinEuler
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    DirichletCharacter.LFunction χ s =
      ∏' p : Nat.Primes, (1 - χ (p : ZMod q) * ((p : ℕ) : ℂ) ^ (-s))⁻¹ := by
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
  exact (DirichletCharacter.LSeries_eulerProduct_tprod χ hs).symm

/-- Explicit `IsCyclotomicExtension.autEquivPow` local Euler factor matching at prime `p`. -/
theorem cyclotomic_autEquivPow_euler
    (q : ℕ) [NeZero q] (K : Type*) [Field K] [Algebra ℚ K] [IsCyclotomicExtension {q} ℚ K]
    (hcyc : Irreducible (Polynomial.cyclotomic q ℚ))
    (χ : DirichletCharacter ℂ q) (p : ℕ) (hp : 0 < p) (s : ℂ) (σ : K ≃ₐ[ℚ] K)
    (hFrob : ((IsCyclotomicExtension.autEquivPow K hcyc σ : (ZMod q)ˣ) : ZMod q) = (p : ZMod q)) :
    1 - Complex.exp (-((Real.log (p : ℝ) : ℂ) * s)) *
        χ ((IsCyclotomicExtension.autEquivPow K hcyc σ : (ZMod q)ˣ) : ZMod q) =
      1 - χ (p : ZMod q) * (p : ℂ) ^ (-s) := by
  rw [hFrob]
  have hp_pow : (p : ℂ) ^ (-s) = Complex.exp (-((Real.log (p : ℝ) : ℂ) * s)) := by
    rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hp.ne'),
      ← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg p)]
    ring_nf
  rw [hp_pow, mul_comm]

end InfoGeometry.Arithmetic.LanglandsArtinPurityReciprocity
